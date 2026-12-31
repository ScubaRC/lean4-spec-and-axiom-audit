/-
Copyright (c) 2026 Scuba Research Collective. All rights reserved.
Released under the MIT License as described in the file LICENSE.

LeanEnvAuditor.lean:
Kernel-level `.olean` environment and transitive constant-DAG auditor for Lean 4.
Inspects compiled `.olean` modules directly through `Lean.Environment` (`(env.setExporting false).checked.get`),
running per-root `Lean.collectAxioms` cross-checked fail-closed against an independent per-root
transitive `ConstantInfo` + `@[implemented_by]` DAG reachability walk to surface:
  1. `sorryAx` (incomplete proofs),
  2. non-standard or undisclosed `axiom` declarations,
  3. `Lean.ofReduceBool` / `Lean.trustCompiler` / `._native.native_decide.*` compiler-trust bypasses,
  4. `unsafe`, `opaque`, `@[implemented_by]`, and `@[extern]` overrides in the reachable cone,
  5. unresolved / unchecked constants (`UNRESOLVED_CONSTANT_IN_CONE`) and any discrepancy between
     `Lean.collectAxioms` and the independent constant-DAG walk (`AXIOM_COLLECTION_DISCREPANCY`),
  6. constructive-mathematics budget metrics (`Classical.choice`, `Ultrafilter`,
     `AlgebraicClosure`, `zorn`),
  7. deterministic pretty-printed and alpha-invariant kernel type signatures plus full transitive
     non-core (`Init.*`, `Std.*`, `Lean.*` excluded) specification dependency ASTs across all
     declaration kinds (`thm`, `defn`, `opaque`, `axiom`, `induct`, `ctor`, `quot`, `rec`).

DEFAULT ISOLATION REFUSAL & SCOPE DISCLOSURE:
`Lean.importModules (... loadExts := true)` memory-maps `.olean` files and executes compiled/interpreted
Lean `@[init]` initializers. By default, `LeanEnvAuditor.lean` refuses (`exit 1`,
`UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED`) BEFORE calling `Lean.enableInitializersExecution` or
`Lean.importModules` whenever any target module is outside core stdlib (`Init`, `Std`, `Lean`,
`Init.*`, `Std.*`, `Lean.*`) or resolves outside `<sysroot>/lib/lean`, unless
`--isolated-container-ack` (operator attestation only; NOT an enforced OS/container sandbox) or
`--allow-unisolated-trusted-local` is explicitly passed on the CLI. Never load pre-supplied
untrusted `.olean` binaries: delete all `.olean*` files and perform a clean cold build from
`.lean` source inside an actual disposable, network-disabled, secret-free container or VM.
-/
import Lean

open Lean Meta

namespace LeanEnvAuditor

structure AuditConfig where
  sysroot : String
  searchPaths : Array String := #[]
  modules : Array String := #[]
  roots : Array String := #[]
  allowedAxioms : Array String := #["propext", "Classical.choice", "Quot.sound"]
  trustedRuntimePrefixes : Array String := #["Init", "Std", "Lean"]
  constructiveBudget : Bool := true
  deriving Inhabited

private def coreStdlibPrefixes : Array String := #["Init", "Std", "Lean"]

def isCoreStdlibModuleStr (modStr : String) : Bool :=
  coreStdlibPrefixes.any fun p =>
    modStr == p || modStr.startsWith (p ++ ".")

private def moduleRelOleanPath (modStr : String) : System.FilePath :=
  let segs := (modStr.splitOn ".").filter (fun s => !s.isEmpty)
  let rel := segs.foldl (fun acc seg =>
    if acc.toString.isEmpty then System.FilePath.mk seg else acc / seg) (System.FilePath.mk "")
  rel.addExtension "olean"

/-- Checks on disk (strictly BEFORE `Lean.initSearchPath`, `Lean.enableInitializersExecution`,
    or `Lean.importModules`) whether any requested module is outside core stdlib by name OR
    resolves to a `.olean` file in a user search path outside `<sysroot>/lib/lean`. -/
def requiresNonStdlibIsolationAck (cfg : AuditConfig) : IO Bool := do
  if cfg.modules.any (fun m => !isCoreStdlibModuleStr m) then
    return true
  let stdlibDir ← try
      IO.FS.realPath ((System.FilePath.mk cfg.sysroot) / "lib" / "lean")
    catch _ =>
      pure ((System.FilePath.mk cfg.sysroot) / "lib" / "lean")
  for spRaw in cfg.searchPaths do
    let spDir ← try
        IO.FS.realPath (System.FilePath.mk spRaw)
      catch _ =>
        pure (System.FilePath.mk spRaw)
    if spDir != stdlibDir then
      for m in cfg.modules do
        let cand := spDir / (moduleRelOleanPath m)
        if ← cand.pathExists then
          return true
  return false

private def parseStringArrayField (j : Json) (field : String) (defaultVal : Array String := #[]) :
    Except String (Array String) := do
  match j.getObjVal? field with
  | .error _ => return defaultVal
  | .ok .null => return defaultVal
  | .ok arrJson =>
    let arr ← arrJson.getArr?
    arr.mapM (fun item => item.getStr?)

private def parseBoolField (j : Json) (field : String) (defaultVal : Bool := false) :
    Except String Bool := do
  match j.getObjVal? field with
  | .error _ => return defaultVal
  | .ok .null => return defaultVal
  | .ok bJson => bJson.getBool?

def parseConfig (raw : String) : Except String AuditConfig := do
  let j ← Json.parse raw
  let sysroot ← (j.getObjVal? "sysroot") >>= Json.getStr?
  let searchPaths ← parseStringArrayField j "search_paths" #[]
  let modules ← parseStringArrayField j "modules" #[]
  let roots ← parseStringArrayField j "roots" #[]
  let allowedAxioms ← parseStringArrayField j "allowed_axioms"
    #["propext", "Classical.choice", "Quot.sound"]
  let trustedRuntimePrefixes ← parseStringArrayField j "trusted_runtime_prefixes"
    #["Init", "Std", "Lean"]
  let constructiveBudget ← parseBoolField j "constructive_budget" true
  return {
    sysroot := sysroot
    searchPaths := searchPaths
    modules := modules
    roots := roots
    allowedAxioms := allowedAxioms
    trustedRuntimePrefixes := trustedRuntimePrefixes
    constructiveBudget := constructiveBudget
  }

private def strToName (s : String) : Name :=
  s.splitOn "." |>.foldl (fun acc seg =>
    if seg.isEmpty then acc else Name.str acc seg) Name.anonymous

private def hasModulePrefix (modName : Name) (prefixes : Array String) : Bool :=
  let modStr := modName.toString
  prefixes.any fun p =>
    modStr == p || modStr.startsWith (p ++ ".")

private def constKindTag (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "defn"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "rec"

private def quotKindTag : QuotKind → String
  | .type => "type"
  | .ctor => "mk"
  | .lift => "lift"
  | .ind  => "ind"

private def binderInfoTag : BinderInfo → String
  | .default        => "default"
  | .implicit       => "implicit"
  | .strictImplicit => "strictImplicit"
  | .instImplicit   => "instImplicit"

private partial def levelCanon (u : Level) : String :=
  match u with
  | .zero       => "0"
  | .succ l     => s!"(S {levelCanon l})"
  | .max l1 l2  => s!"(max {levelCanon l1} {levelCanon l2})"
  | .imax l1 l2 => s!"(imax {levelCanon l1} {levelCanon l2})"
  | .param n    => s!"(param {n})"
  | .mvar m     => s!"(mvar {m.name})"

/-- Binder-name-erased structural serializer for kernel `Expr` trees.
    Invariant under alpha-renaming of bound variables while sensitive to any
    change in constant names, universe levels, binder implicitness, literals,
    de Bruijn structure, or projections. -/
private partial def exprAlphaInvariant (e : Expr) : String :=
  match e with
  | .bvar idx => s!"(bvar {idx})"
  | .fvar fid => s!"(fvar {fid.name})"
  | .mvar mid => s!"(mvar {mid.name})"
  | .sort u => s!"(sort {levelCanon u})"
  | .const declName us =>
    let uStr := String.intercalate "," (us.map levelCanon)
    s!"(const {declName} [{uStr}])"
  | .app fn arg => s!"(app {exprAlphaInvariant fn} {exprAlphaInvariant arg})"
  | .lam _ binderType body bi =>
    s!"(lam {binderInfoTag bi} {exprAlphaInvariant binderType} {exprAlphaInvariant body})"
  | .forallE _ binderType body bi =>
    s!"(forall {binderInfoTag bi} {exprAlphaInvariant binderType} {exprAlphaInvariant body})"
  | .letE _ ty val body nonDep =>
    s!"(let {nonDep} {exprAlphaInvariant ty} {exprAlphaInvariant val} {exprAlphaInvariant body})"
  | .lit (.natVal n) => s!"(natLit {n})"
  | .lit (.strVal s) => s!"(strLit {Json.render (Json.str s)})"
  | .mdata _ inner => exprAlphaInvariant inner
  | .proj typeName idx structExpr =>
    s!"(proj {typeName} {idx} {exprAlphaInvariant structExpr})"

private def serializeConstantBodyAst (ker : Kernel.Environment) (c : ConstantInfo) : String :=
  match c with
  | .axiomInfo _ => "axiom"
  | .defnInfo dv => s!"defn:{dv.hints.isAbbrev}:{exprAlphaInvariant dv.value}"
  | .thmInfo tv => s!"thm:{exprAlphaInvariant tv.value}"
  | .opaqueInfo ov => s!"opaque:{ov.isUnsafe}:{exprAlphaInvariant ov.value}"
  | .quotInfo qv => s!"quot:{quotKindTag qv.kind}"
  | .inductInfo iv =>
    let allStr := String.intercalate "," (iv.all.map (·.toString))
    let ctorParts := iv.ctors.map fun ctorName =>
      match ker.find? ctorName with
      | some (.ctorInfo cv) =>
        let lps := String.intercalate "," (cv.levelParams.map (·.toString))
        s!"({ctorName}:[{lps}]:{cv.cidx}:{cv.numParams}:{cv.numFields}:{exprAlphaInvariant cv.type})"
      | some other =>
        s!"({ctorName}:other:{constKindTag other}:{exprAlphaInvariant other.type})"
      | none =>
        s!"({ctorName}:missing)"
    let ctorsStr := String.intercalate ";" ctorParts
    s!"induct:params={iv.numParams}:indices={iv.numIndices}:rec={iv.isRec}:refl={iv.isReflexive}:all=[{allStr}]:ctors=[{ctorsStr}]"
  | .ctorInfo cv =>
    s!"ctor:induct={cv.induct}:cidx={cv.cidx}:params={cv.numParams}:fields={cv.numFields}"
  | .recInfo rv =>
    let allStr := String.intercalate "," (rv.all.map (·.toString))
    let ruleParts := rv.rules.map fun r =>
      s!"({r.ctor}:{r.nfields}:{exprAlphaInvariant r.rhs})"
    let rulesStr := String.intercalate ";" ruleParts
    s!"rec:all=[{allStr}]:params={rv.numParams}:indices={rv.numIndices}:motives={rv.numMotives}:minors={rv.numMinors}:k={rv.k}:rules=[{rulesStr}]"

private def ppExprWithOpts (env : Environment) (opts : Options) (e : Expr) : IO String := do
  let coreCtx : Core.Context := {
    fileName := "<lean4-spec-and-axiom-audit>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := env }
  let (fmt, _) ← (MetaM.run' (ppExpr e)).toIO coreCtx coreState
  return (fmt.pretty 100000).trimAscii.toString

private def canonicalPpOptions : Options :=
  ({} : Options)
    |>.setBool `pp.explicit true
    |>.setBool `pp.fullNames true
    |>.setBool `pp.universes true
    |>.setBool `pp.notation false
    |>.setBool `pp.binderTypes true
    |>.setBool `pp.sanitizeNames false

private def displayPpOptions : Options :=
  ({} : Options)
    |>.setBool `pp.binderTypes true
    |>.setBool `pp.sanitizeNames false

private def ownerModuleOf (env : Environment) (decl : Name) : Name :=
  match env.getModuleIdxFor? decl with
  | some idx =>
    if h : idx.toNat < env.header.moduleNames.size then
      env.header.moduleNames[idx.toNat]
    else
      `unknown
  | none => `local

private def isCompilerTrustAxiom (ax : Name) : Bool :=
  let str := ax.toString
  ax == `Lean.ofReduceBool
    || ax == `Lean.trustCompiler
    || (str.splitOn "._native.").length > 1
    || (str.splitOn "native_decide").length > 1

private def containsCi (haystack needleLower : String) : Bool :=
  (haystack.toLower.splitOn needleLower).length > 1

private def sortNames (ns : NameSet) : Array Name :=
  let arr := ns.toList.toArray
  arr.qsort (fun a b => a.toString < b.toString)

private def nameArrayToJson (ns : Array Name) : Json :=
  Json.arr (ns.map (fun n => Json.str n.toString))

private structure RootDagResult where
  axioms : NameSet
  unresolved : Array (Name × String)

/-- Independent per-root transitive `ConstantInfo` + `@[implemented_by]` DAG walk.
    Fails closed on any constant referenced in `getUsedConstantsAsSet` that is missing
    from `ker` (`(env.setExporting false).checked.get`) or any `@[implemented_by]` target
    missing from both `ker` and `penv.constants`. -/
private def walkSingleRootDag (penv : Environment) (ker : Kernel.Environment)
    (auditedModSet : NameSet) (trustedPrefixes : Array String) (root : Name) : RootDagResult := Id.run do
  let mut visited : NameSet := {}
  let mut queue : List (Name × Bool) := [(root, false)]
  let mut dagAxioms : NameSet := {}
  let mut unresolved : Array (Name × String) := #[]
  let mut unresolvedSeen : NameSet := {}

  while let (n, viaImplBy) :: rest := queue do
    queue := rest
    if visited.contains n then
      continue
    visited := visited.insert n

    let ownerMod := ownerModuleOf penv n
    let isTrustedRuntime := hasModulePrefix ownerMod trustedPrefixes
      && !auditedModSet.contains ownerMod

    match ker.find? n with
    | some c =>
      if c matches .axiomInfo _ then
        dagAxioms := dagAxioms.insert n
      for child in c.getUsedConstantsAsSet do
        if (ker.find? child).isNone then
          unless unresolvedSeen.contains child do
            unresolvedSeen := unresolvedSeen.insert child
            unresolved := unresolved.push (child, s!"referenced_by_checked_constant:{n}")
        unless visited.contains child do
          queue := (child, false) :: queue
      if let some implTarget := Lean.Compiler.getImplementedBy? penv n then
        unless isTrustedRuntime do
          if (ker.find? implTarget).isNone && (penv.constants.find? implTarget).isNone then
            unless unresolvedSeen.contains implTarget do
              unresolvedSeen := unresolvedSeen.insert implTarget
              unresolved := unresolved.push (implTarget, s!"missing_implemented_by_target_of:{n}")
          unless visited.contains implTarget do
            queue := (implTarget, true) :: queue
    | none =>
      match penv.constants.find? n with
      | some uc =>
        if !viaImplBy && !uc.isUnsafe then
          unless unresolvedSeen.contains n do
            unresolvedSeen := unresolvedSeen.insert n
            unresolved := unresolved.push (n, "missing_from_checked_kernel_environment")
        for child in uc.getUsedConstantsAsSet do
          unless visited.contains child do
            queue := (child, viaImplBy) :: queue
      | none =>
        unless unresolvedSeen.contains n do
          unresolvedSeen := unresolvedSeen.insert n
          unresolved := unresolved.push (n, "unresolved_constant_missing_from_environment")

  return { axioms := dagAxioms, unresolved := unresolved }

/-- Collects ALL transitive non-core (`Init.*`, `Std.*`, `Lean.*` excluded) constants
    referenced in `rootType` AND inside the types, values, constructors, and recursors
    of those constants across module boundaries, so mutating an imported helper in
    `SpecDefs.lean` while keeping `Main.lean` byte-identical is caught deterministically. -/
private def collectTransitiveNonCoreSpecDeps (penv : Environment) (ker : Kernel.Environment)
    (auditedModSet : NameSet) (rootDecl : Name) (rootType : Expr) :
    (Array Json × Array (Name × String)) := Id.run do
  let mut visited : NameSet := ({} : NameSet).insert rootDecl
  let mut queue : List Name := rootType.getUsedConstantsAsSet.toList
  let mut specDeps : NameSet := {}
  let mut unresolved : Array (Name × String) := #[]
  let mut unresolvedSeen : NameSet := {}

  while let n :: rest := queue do
    queue := rest
    if visited.contains n then
      continue
    visited := visited.insert n

    let owner := ownerModuleOf penv n
    let isCoreStdlib := hasModulePrefix owner coreStdlibPrefixes && !auditedModSet.contains owner
    if isCoreStdlib then
      continue

    specDeps := specDeps.insert n
    match ker.find? n with
    | some c =>
      for child in c.getUsedConstantsAsSet do
        unless visited.contains child do
          queue := child :: queue
      if let some implTarget := Lean.Compiler.getImplementedBy? penv n then
        unless visited.contains implTarget do
          queue := implTarget :: queue
    | none =>
      match penv.constants.find? n with
      | some uc =>
        if !uc.isUnsafe then
          unless unresolvedSeen.contains n do
            unresolvedSeen := unresolvedSeen.insert n
            unresolved := unresolved.push (n, s!"spec_dep_missing_from_checked_kernel:{rootDecl}")
        for child in uc.getUsedConstantsAsSet do
          unless visited.contains child do
            queue := child :: queue
      | none =>
        unless unresolvedSeen.contains n do
          unresolvedSeen := unresolvedSeen.insert n
          unresolved := unresolved.push (n, s!"unresolved_spec_dependency_of:{rootDecl}")

  let sortedDeps := sortNames specDeps
  let mut out : Array Json := #[]
  for dep in sortedDeps do
    let ownerStr := (ownerModuleOf penv dep).toString
    let implStr := (Lean.Compiler.getImplementedBy? penv dep).map (·.toString) |>.getD ""
    let extFlag := Lean.isExtern penv dep
    match ker.find? dep with
    | some c =>
      out := out.push <| Json.mkObj [
        ("name", Json.str dep.toString),
        ("module", Json.str ownerStr),
        ("kind", Json.str (constKindTag c)),
        ("is_unsafe", Json.bool c.isUnsafe),
        ("implemented_by", Json.str implStr),
        ("is_extern", Json.bool extFlag),
        ("level_params", Json.arr (c.levelParams.toArray.map (fun (l : Name) => Json.str l.toString))),
        ("alpha_type", Json.str (exprAlphaInvariant c.type)),
        ("alpha_value", Json.str (serializeConstantBodyAst ker c))
      ]
    | none =>
      match penv.constants.find? dep with
      | some uc =>
        out := out.push <| Json.mkObj [
          ("name", Json.str dep.toString),
          ("module", Json.str ownerStr),
          ("kind", Json.str (constKindTag uc)),
          ("is_unsafe", Json.bool uc.isUnsafe),
          ("implemented_by", Json.str implStr),
          ("is_extern", Json.bool extFlag),
          ("level_params", Json.arr (uc.levelParams.toArray.map (fun (l : Name) => Json.str l.toString))),
          ("alpha_type", Json.str (exprAlphaInvariant uc.type)),
          ("alpha_value", Json.str (serializeConstantBodyAst ker uc))
        ]
      | none =>
        out := out.push <| Json.mkObj [
          ("name", Json.str dep.toString),
          ("module", Json.str ownerStr),
          ("kind", Json.str "unresolved"),
          ("is_unsafe", Json.bool false),
          ("implemented_by", Json.str implStr),
          ("is_extern", Json.bool extFlag),
          ("level_params", Json.arr #[]),
          ("alpha_type", Json.str "UNRESOLVED"),
          ("alpha_value", Json.str "UNRESOLVED")
        ]
  return (out, unresolved)

unsafe def runAudit (cfg : AuditConfig) : IO Json := do
  let sp : SearchPath := cfg.searchPaths.toList.map System.FilePath.mk
  Lean.initSearchPath (System.FilePath.mk cfg.sysroot) sp
  Lean.enableInitializersExecution

  let targetModNames : Array Name := cfg.modules.map strToName
  let imports : Array Import := targetModNames.map (fun m => { module := m, importAll := true })
  let env ← Lean.importModules imports {} 0 #[] false true
  let penv := env.setExporting false
  let ker := penv.checked.get

  let loadedModules : Array String := penv.header.moduleNames.map (·.toString)

  let allowedSet : NameSet := cfg.allowedAxioms.foldl
    (fun acc s => acc.insert (strToName s)) {}

  let mut auditedModSet : NameSet := {}
  let mut missingModules : Array String := #[]
  let mut moduleOwnedDecls : Array Name := #[]
  let mut moduleOwnedThms : Array Name := #[]
  let mut totalOwnedDecls : Nat := 0
  let mut totalOwnedThms : Nat := 0

  for m in targetModNames do
    auditedModSet := auditedModSet.insert m
    match penv.header.moduleNames.findIdx? (· == m) with
    | none =>
      missingModules := missingModules.push m.toString
    | some idx =>
      let mData := penv.header.moduleData[idx]!
      totalOwnedDecls := totalOwnedDecls + mData.constants.size
      for idxConst in [:mData.constants.size] do
        let cInfo := mData.constants[idxConst]!
        let cName := mData.constNames[idxConst]!
        moduleOwnedDecls := moduleOwnedDecls.push cName
        if cInfo matches .thmInfo _ then
          totalOwnedThms := totalOwnedThms + 1
          moduleOwnedThms := moduleOwnedThms.push cName

  let explicitRoots : Array Name := cfg.roots.map strToName
  let mut missingRoots : Array String := #[]
  let mut auditRoots : Array Name := #[]
  let mut signatureTargets : Array Name := #[]

  if explicitRoots.isEmpty then
    auditRoots := moduleOwnedDecls
    signatureTargets := moduleOwnedThms
  else
    for r in explicitRoots do
      if (ker.find? r).isSome || (penv.constants.find? r).isSome then
        auditRoots := auditRoots.push r
        signatureTargets := signatureTargets.push r
      else
        missingRoots := missingRoots.push r.toString

  let coreCtx : Core.Context := {
    fileName := "<lean4-spec-and-axiom-audit>"
    fileMap := default
    maxHeartbeats := 0
  }
  let coreState : Core.State := { env := penv }
  let mut rootAxiomSummaries : Array Json := #[]
  let mut axiomDiscrepancies : Array Json := #[]
  let mut unresolvedConstantsJson : Array Json := #[]
  let mut globalUnresolvedSeen : NameSet := {}

  let mut collectSorryRoots : NameSet := {}
  let mut collectCompilerTrustRoots : NameSet := {}
  let mut collectCustomAxiomRoots : NameSet := {}
  let mut classicalChoiceRoots : NameSet := {}

  for r in auditRoots do
    let (axs, _) ← ((Lean.collectAxioms r : CoreM (Array Name))).toIO coreCtx coreState
    let collectSet : NameSet := axs.foldl (fun acc a => acc.insert a) {}
    let sortedCollect := sortNames collectSet

    let dagRes := walkSingleRootDag penv ker auditedModSet cfg.trustedRuntimePrefixes r
    let sortedDag := sortNames dagRes.axioms

    for (uName, uReason) in dagRes.unresolved do
      unless globalUnresolvedSeen.contains uName do
        globalUnresolvedSeen := globalUnresolvedSeen.insert uName
      unresolvedConstantsJson := unresolvedConstantsJson.push <| Json.mkObj [
        ("root", Json.str r.toString),
        ("constant", Json.str uName.toString),
        ("reason", Json.str uReason)
      ]

    if sortedCollect != sortedDag then
      let onlyCollect := sortedCollect.filter (fun a => !dagRes.axioms.contains a)
      let onlyDag := sortedDag.filter (fun a => !collectSet.contains a)
      axiomDiscrepancies := axiomDiscrepancies.push <| Json.mkObj [
        ("root", Json.str r.toString),
        ("module", Json.str (ownerModuleOf penv r).toString),
        ("collect_axioms", nameArrayToJson sortedCollect),
        ("dag_axioms", nameArrayToJson sortedDag),
        ("only_in_collect_axioms", nameArrayToJson onlyCollect),
        ("only_in_dag_walk", nameArrayToJson onlyDag)
      ]

    let combinedRootAxs := sortNames (sortedDag.foldl (fun acc a => acc.insert a) collectSet)
    for ax in combinedRootAxs do
      if ax == `sorryAx then
        collectSorryRoots := collectSorryRoots.insert r
      else if isCompilerTrustAxiom ax then
        collectCompilerTrustRoots := collectCompilerTrustRoots.insert r
      else if !allowedSet.contains ax then
        collectCustomAxiomRoots := collectCustomAxiomRoots.insert r
      if ax == `Classical.choice then
        classicalChoiceRoots := classicalChoiceRoots.insert r

    let isThm := (ker.find? r |>.map (fun (c : ConstantInfo) => c matches ConstantInfo.thmInfo _) |>.getD false)
    if !explicitRoots.isEmpty || isThm || sortedCollect != sortedDag then
      rootAxiomSummaries := rootAxiomSummaries.push <| Json.mkObj [
        ("root", Json.str r.toString),
        ("module", Json.str (ownerModuleOf penv r).toString),
        ("collect_axioms", nameArrayToJson sortedCollect),
        ("dag_axioms", nameArrayToJson sortedDag),
        ("axioms_match", Json.bool (sortedCollect == sortedDag)),
        ("axioms", nameArrayToJson combinedRootAxs)
      ]

  let mut visited : NameSet := {}
  let mut queue : List Name := auditRoots.toList
  let mut reachableAxioms : NameSet := {}
  let mut sorryHits : NameSet := {}
  let mut compilerTrustHits : NameSet := {}
  let mut customAxiomHits : NameSet := {}
  let mut unsafeHits : Array Json := #[]
  let mut forbiddenOpaqueHits : Array Json := #[]
  let mut forbiddenImplByHits : Array Json := #[]
  let mut forbiddenExternHits : Array Json := #[]
  let mut stdlibRuntimeDisclosed : Array Json := #[]

  let mut ultrafilterDecls : NameSet := {}
  let mut algebraicClosureDecls : NameSet := {}
  let mut zornDecls : NameSet := {}

  while let n :: rest := queue do
    queue := rest
    if visited.contains n then
      continue
    visited := visited.insert n

    let nameStr := n.toString
    if cfg.constructiveBudget then
      if (nameStr.splitOn "Ultrafilter").length > 1 then
        ultrafilterDecls := ultrafilterDecls.insert n
      if (nameStr.splitOn "AlgebraicClosure").length > 1 then
        algebraicClosureDecls := algebraicClosureDecls.insert n
      if containsCi nameStr "zorn" then
        zornDecls := zornDecls.insert n

    let ownerMod := ownerModuleOf penv n
    let isTrustedRuntime := hasModulePrefix ownerMod cfg.trustedRuntimePrefixes
      && !auditedModSet.contains ownerMod

    let implTarget? := Lean.Compiler.getImplementedBy? penv n
    let isExt := Lean.isExtern penv n

    match ker.find? n with
    | none =>
      if let some uc := penv.constants.find? n then
        if uc.isUnsafe then
          unsafeHits := unsafeHits.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString),
            ("kind", Json.str (constKindTag uc))
          ]
        for child in uc.getUsedConstantsAsSet do
          unless visited.contains child do
            queue := child :: queue
    | some c =>
      if n == `sorryAx then
        sorryHits := sorryHits.insert n
      if c matches .axiomInfo _ then
        reachableAxioms := reachableAxioms.insert n
        if n == `sorryAx then
          sorryHits := sorryHits.insert n
        else if isCompilerTrustAxiom n then
          compilerTrustHits := compilerTrustHits.insert n
        else if !allowedSet.contains n then
          customAxiomHits := customAxiomHits.insert n

      if c.isUnsafe then
        unsafeHits := unsafeHits.push <| Json.mkObj [
          ("name", Json.str nameStr),
          ("module", Json.str ownerMod.toString),
          ("kind", Json.str (constKindTag c))
        ]

      let isOpaque := c matches .opaqueInfo _
      if isOpaque then
        if isTrustedRuntime then
          stdlibRuntimeDisclosed := stdlibRuntimeDisclosed.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString),
            ("mechanism", Json.str "opaque")
          ]
        else
          forbiddenOpaqueHits := forbiddenOpaqueHits.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString)
          ]

      if let some implTarget := implTarget? then
        if isTrustedRuntime then
          stdlibRuntimeDisclosed := stdlibRuntimeDisclosed.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString),
            ("mechanism", Json.str "implemented_by"),
            ("target", Json.str implTarget.toString)
          ]
        else
          forbiddenImplByHits := forbiddenImplByHits.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString),
            ("target", Json.str implTarget.toString)
          ]
        unless isTrustedRuntime || visited.contains implTarget do
          queue := implTarget :: queue

      if isExt then
        if isTrustedRuntime then
          stdlibRuntimeDisclosed := stdlibRuntimeDisclosed.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString),
            ("mechanism", Json.str "extern")
          ]
        else
          forbiddenExternHits := forbiddenExternHits.push <| Json.mkObj [
            ("name", Json.str nameStr),
            ("module", Json.str ownerMod.toString)
          ]

      for child in c.getUsedConstantsAsSet do
        unless visited.contains child do
          queue := child :: queue

  let sortedSigTargets := signatureTargets.qsort (fun a b => a.toString < b.toString)
  let mut signaturesJson : Array Json := #[]
  for sigName in sortedSigTargets do
    let cOpt := match ker.find? sigName with
      | some c => some c
      | none => penv.constants.find? sigName
    if let some c := cOpt then
      let ppDisp ← ppExprWithOpts penv displayPpOptions c.type
      let ppCanon ← ppExprWithOpts penv canonicalPpOptions c.type
      let alphaTy := exprAlphaInvariant c.type
      let (specDeps, specUnresolved) :=
        collectTransitiveNonCoreSpecDeps penv ker auditedModSet sigName c.type
      for (uName, uReason) in specUnresolved do
        unless globalUnresolvedSeen.contains uName do
          globalUnresolvedSeen := globalUnresolvedSeen.insert uName
        unresolvedConstantsJson := unresolvedConstantsJson.push <| Json.mkObj [
          ("root", Json.str sigName.toString),
          ("constant", Json.str uName.toString),
          ("reason", Json.str uReason)
        ]
      let (axs, _) ← ((Lean.collectAxioms sigName : CoreM (Array Name))).toIO coreCtx coreState
      let sortedAxs := axs.qsort (fun a b => a.toString < b.toString)
      signaturesJson := signaturesJson.push <| Json.mkObj [
        ("name", Json.str sigName.toString),
        ("module", Json.str (ownerModuleOf penv sigName).toString),
        ("kind", Json.str (constKindTag c)),
        ("is_unsafe", Json.bool c.isUnsafe),
        ("level_params", Json.arr (c.levelParams.toArray.map (fun (l : Name) => Json.str l.toString))),
        ("pp_display", Json.str ppDisp),
        ("pp_canonical", Json.str ppCanon),
        ("alpha_invariant_type", Json.str alphaTy),
        ("axioms", nameArrayToJson sortedAxs),
        ("spec_deps", Json.arr specDeps)
      ]

  let result := Json.mkObj [
    ("lean_version_string", Json.str Lean.versionString),
    ("audited_modules", Json.arr (targetModNames.map (fun m => Json.str m.toString))),
    ("loaded_modules", Json.arr (loadedModules.map Json.str)),
    ("missing_modules", Json.arr (missingModules.map Json.str)),
    ("missing_roots", Json.arr (missingRoots.map Json.str)),
    ("counts", Json.mkObj [
      ("modules_requested", Json.num targetModNames.size),
      ("loaded_modules_total", Json.num loadedModules.size),
      ("owned_declarations", Json.num totalOwnedDecls),
      ("owned_theorems", Json.num totalOwnedThms),
      ("audit_roots", Json.num auditRoots.size),
      ("signature_targets", Json.num sortedSigTargets.size),
      ("reachable_kernel_declarations", Json.num visited.size),
      ("unresolved_constants", Json.num unresolvedConstantsJson.size),
      ("axiom_collection_discrepancies", Json.num axiomDiscrepancies.size)
    ]),
    ("axiom_crosscheck", Json.mkObj [
      ("unresolved_constants", Json.arr unresolvedConstantsJson),
      ("discrepancies", Json.arr axiomDiscrepancies)
    ]),
    ("axioms", Json.mkObj [
      ("allowed_axioms", Json.arr (cfg.allowedAxioms.map Json.str)),
      ("reachable_axioms", nameArrayToJson (sortNames reachableAxioms)),
      ("sorry_ax_hits", nameArrayToJson (sortNames sorryHits)),
      ("sorry_roots", nameArrayToJson (sortNames collectSorryRoots)),
      ("compiler_trust_axioms", nameArrayToJson (sortNames compilerTrustHits)),
      ("compiler_trust_roots", nameArrayToJson (sortNames collectCompilerTrustRoots)),
      ("custom_axioms", nameArrayToJson (sortNames customAxiomHits)),
      ("custom_axiom_roots", nameArrayToJson (sortNames collectCustomAxiomRoots))
    ]),
    ("overrides", Json.mkObj [
      ("unsafe_constants", Json.arr unsafeHits),
      ("forbidden_opaque_constants", Json.arr forbiddenOpaqueHits),
      ("forbidden_implemented_by", Json.arr forbiddenImplByHits),
      ("forbidden_extern", Json.arr forbiddenExternHits),
      ("stdlib_runtime_bindings_disclosed", Json.arr stdlibRuntimeDisclosed)
    ]),
    ("constructive_budget", Json.mkObj [
      ("enabled", Json.bool cfg.constructiveBudget),
      ("classical_choice_in_cone", Json.bool (reachableAxioms.contains `Classical.choice)),
      ("classical_choice_root_count", Json.num classicalChoiceRoots.size),
      ("classical_choice_roots", nameArrayToJson (sortNames classicalChoiceRoots)),
      ("ultrafilter_count", Json.num ultrafilterDecls.size),
      ("ultrafilter_declarations", nameArrayToJson (sortNames ultrafilterDecls)),
      ("algebraic_closure_count", Json.num algebraicClosureDecls.size),
      ("algebraic_closure_declarations", nameArrayToJson (sortNames algebraicClosureDecls)),
      ("zorn_count", Json.num zornDecls.size),
      ("zorn_declarations", nameArrayToJson (sortNames zornDecls))
    ]),
    ("root_axiom_summaries", Json.arr rootAxiomSummaries),
    ("signatures", Json.arr signaturesJson)
  ]
  return result

end LeanEnvAuditor

private def printUsage (toErr : Bool := false) : IO Unit := do
  let msg :=
    "Usage: lean --run LeanEnvAuditor.lean [--isolated-container-ack | --allow-unisolated-trusted-local] <config.json> <output.json>\n" ++
    "ISOLATION REQUIREMENT: importModules memory-maps .olean files and executes @[init] initializers.\n" ++
    "Non-stdlib target modules are refused by default (UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED) before\n" ++
    "initializer execution unless --isolated-container-ack (operator attestation only, NOT an OS sandbox)\n" ++
    "or --allow-unisolated-trusted-local is explicitly passed."
  if toErr then
    IO.eprintln msg
  else
    IO.println msg

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    printUsage false
    return 0

  let mut isolatedAck := false
  let mut allowTrustedLocal := false
  let mut positional : Array String := #[]
  let mut unknownFlag : Option String := none

  for a in args do
    if a == "--isolated-container-ack" then
      isolatedAck := true
    else if a == "--allow-unisolated-trusted-local" then
      allowTrustedLocal := true
    else if a.startsWith "-" then
      if unknownFlag.isNone then
        unknownFlag := some a
    else
      positional := positional.push a

  if let some bad := unknownFlag then
    IO.eprintln s!"LeanEnvAuditor unknown option: {bad}"
    printUsage true
    return 2

  if isolatedAck && allowTrustedLocal then
    IO.eprintln "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED: --isolated-container-ack and --allow-unisolated-trusted-local are mutually exclusive."
    return 1

  match positional.toList with
  | [cfgPath, outPath] =>
    let raw ← IO.FS.readFile (System.FilePath.mk cfgPath)
    match LeanEnvAuditor.parseConfig raw with
    | .error err =>
      IO.eprintln s!"LeanEnvAuditor config error: {err}"
      return 2
    | .ok cfg =>
      if cfg.modules.isEmpty then
        IO.eprintln "LeanEnvAuditor config error: modules list must be non-empty."
        return 2
      -- Enforce isolation attestation gate strictly BEFORE `enableInitializersExecution` or `importModules`
      let needsIsoAck ← LeanEnvAuditor.requiresNonStdlibIsolationAck cfg
      if needsIsoAck && !isolatedAck && !allowTrustedLocal then
        IO.eprintln "UNTRUSTED_OLEAN_ISOLATION_ACK_REQUIRED: Refusing by default to load non-stdlib .olean module(s) before initializer execution without --isolated-container-ack (operator attestation only, not an OS sandbox) or --allow-unisolated-trusted-local."
        return 1
      try
        let reportJson ← LeanEnvAuditor.runAudit cfg
        IO.FS.writeFile (System.FilePath.mk outPath) (reportJson.pretty 2 ++ "\n")
        return 0
      catch e =>
        IO.eprintln s!"LeanEnvAuditor execution error: {e}"
        return 1
  | _ =>
    printUsage true
    return 2

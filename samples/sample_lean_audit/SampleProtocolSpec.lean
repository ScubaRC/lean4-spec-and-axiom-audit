namespace SampleProtocolSpec

def NonZeroModulus (q : Nat) : Prop := 0 < q

theorem modulus_succ_valid (k : Nat) : NonZeroModulus (k + 1) :=
  Nat.zero_lt_succ k

end SampleProtocolSpec

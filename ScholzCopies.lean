import ScholzSparse

namespace Scholz

theorem shifted_disjoint (a : Nat) (space : b<2^k) : (2^k*a) &&& b=0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases high : k≤i
  · have empty := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le space
        (Nat.pow_le_pow_right (by decide) high))
    simp [Nat.testBit_and,empty]
  · simp [Nat.testBit_and,Nat.testBit_two_pow_mul,high]

end Scholz

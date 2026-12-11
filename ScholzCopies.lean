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

def populationLower (n : Nat) := n.log2+Nat.clog 2 (digitValue 1 n)

theorem Chain.population_lower (c : Chain n xs) : populationLower n≤xs.length := by
  have log : n.log2≤xs.length := by
    have pos : 0<n := by cases c with | one => decide | add _ _ _ inc => omega
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
      (Nat.le_trans (Nat.log2_self_le (by omega)) c.growth)
  have ceil := (Nat.clog_le_iff_le_pow (by decide : 1<2)).2 c.population_bound
  unfold populationLower
  omega

end Scholz

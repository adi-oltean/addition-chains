import ScholzTightCarry

/-! Selected results on ordinary addition chains for Mersenne numbers. -/

namespace Scholz

/-- The carry construction at width 79 retains blocks of widths 19, 39 and 40. -/
theorem carry_seed_79 : Seed 79 87 [19, 39, 40] :=
  power_carry_seed 4 (by decide) 16 rfl

/-- The separated nine-bit family at k = 3. -/
theorem scholz_nine_bit_family (r : Nat) (hr : 6 ≤ r) : ScholzAt (34 * 2 ^ r + 127) := by
  have h := scholz_carry_suffix_separated r 3 (by omega) (by decide) (Or.inr (by omega))
  have hw : carrySuffixWidth r 3 = 34 * 2 ^ r + 127 := by unfold carrySuffixWidth; omega
  exact hw ▸ h

/-- An input chain beating the ordinary binary method throughout the nine-bit family. -/
theorem subbinary_nine_bit_family (r : Nat) (hr : 6 ≤ r) :
    let n := 34 * 2 ^ r + 127
    ∃ xs, Chain n xs ∧ xs.length ≤ r + 12 ∧
      xs.length < n.log2 + (digitValue 1 n - 1) := by
  dsimp only
  let startChain := [124,62,34,31,17,14,7,4,3,2,1]
  have base : Chain 127 startChain := checkChain_sound (by decide +kernel)
  obtain ⟨u, ys, chained, size, saved, shifts⟩ := base.insertRun (a := 34) (by decide) r
  obtain ⟨_, _, joined, _, size', _, hit⟩ := chained.insertSum (shifts r le_rfl) (saved 127 List.mem_cons_self)
  obtain ⟨zs, _, cut⟩ := joined.cut hit
  have len := cut.length
  have plen : startChain.length = 11 := rfl
  have hw : carrySuffixWidth r 3 = 34 * 2 ^ r + 127 := by unfold carrySuffixWidth; omega
  have weight := carry_suffix_weight r 3 (by omega) (by decide) (Or.inr (by omega))
  rw [hw] at weight
  have lower : 2^(r+5) ≤ 34 * 2^r + 127 := by rw [Nat.pow_add]; omega
  have log := (Nat.le_log2 (n := 34 * 2 ^ r + 127) (by omega)).2 lower
  refine ⟨zs, ?_, by omega, by omega⟩
  simpa only [Nat.mul_comm 34] using cut.start_chain

end Scholz

import Scholz

namespace Scholz

theorem Hansen.anchor_mem (h : Hansen m t xs) : m∈t::xs := by
  induction h with
  | one => simp
  | mark => simp
  | add _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The doubling chain retains every earlier power of two. -/
theorem hansen_powers (k : Nat) : ∃ xs, Hansen (2^k) (2^k) xs ∧ xs.length=k ∧
      ∀ i≤k, 2^i∈2^k::xs := by
  induction k with
  | zero =>
    refine ⟨[],.one,rfl,?_⟩
    intro i hi
    have eq : i=0 := by omega
    simp [eq]
  | succ k ih =>
    obtain ⟨xs,c,len,old⟩ := ih
    have p := Nat.two_pow_pos k
    have twice : 2^(k+1)=2^k+2^k := by rw [Nat.pow_succ,Nat.mul_two]
    refine ⟨2^k::xs,twice ▸ (c.add List.mem_cons_self (by omega)).mark,by simp [len],?_⟩
    intro i hi
    by_cases last : i=k+1
    · simp [last]
    · exact List.mem_cons_of_mem _ (old i (by omega))

end Scholz

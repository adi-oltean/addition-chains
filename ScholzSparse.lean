import ScholzPopulation

namespace Scholz

namespace Sparse

theorem _root_.Scholz.Star.hansen (s : Star n xs) : Hansen n n xs := by
  induction s with
  | one => exact .one
  | add _ hb pos ih => exact (ih.add hb (by omega)).mark

/-- Reading n in binary uses one doubling per bit after the leading bit
and one extra addition per remaining set bit. Every step uses the head. -/
theorem binary_star (n : Nat) (hn : 0<n) :
    ∃ xs, Star n xs ∧ xs.length+1=n.log2+digitValue 1 n := by
  by_cases end' : n=1
  · subst n; exact ⟨[],.one,by decide +kernel⟩
  · have gt : 2≤n := by omega
    have qpos : 0<n/2 := by omega
    obtain ⟨xs,h,len⟩ := binary_star (n/2) qpos
    have doubled := h.add List.mem_cons_self qpos
    have log : n.log2=(n/2).log2+1 := by rw [Nat.log2_def n,if_pos gt]
    have wt : digitValue 1 n=n%2+digitValue 1 (n/2) := by
      rw [digitValue]; simp [show n≠0 by omega]
    rcases Nat.mod_two_eq_zero_or_one n with even|odd
    · exact ⟨_,show Star n (n/2::xs) by
          rwa [show n/2+n/2=n by omega] at doubled,by simp; omega⟩
    · have next := doubled.add doubled.hansen.one_mem (by decide : 0<1)
      exact ⟨_,show Star n ((n/2+n/2)::n/2::xs) by
          rwa [show n/2+n/2+1=n by omega] at next,by simp; omega⟩
termination_by n
decreasing_by omega

theorem binary_hansen (n : Nat) (hn : 0<n) :
    ∃ xs, Hansen n n xs ∧ xs.length+1=n.log2+digitValue 1 n := by
  obtain ⟨xs,s,len⟩ := binary_star n hn
  exact ⟨xs,s.hansen,len⟩

end Sparse

end Scholz

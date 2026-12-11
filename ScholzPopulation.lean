import ScholzCarryFamily
import ScholzHansen
import KnuthStolarsky

namespace Scholz

private theorem Chain.indexed (c : Chain t xs) :
    ∃ f, KS.Endpoint.SiteChain t xs.length f ∧
      ∀ v∈t::xs, ∃ i≤xs.length, f i=v := by
  induction c with
  | one =>
    refine ⟨fun _ => 1,⟨rfl,rfl,fun i pos bound => by simp at bound; omega⟩,?_⟩
    intro v hv
    exact ⟨0,by decide,by simpa using (List.mem_singleton.mp hv).symm⟩
  | @add t xs a b _ ha hb _ ih =>
    obtain ⟨f,h,entries⟩ := ih
    let g := fun i => if i≤xs.length then f i else a+b
    have late : ¬xs.length+1≤xs.length := by omega
    refine ⟨g,⟨by simpa [g] using h.1,by simp [g,late],?_⟩,?_⟩
    · intro i pos cap
      by_cases old : i≤xs.length
      · obtain ⟨j,hj,k,hk,sum⟩ := h.2.2 i pos old
        exact ⟨j,hj,k,hk,by simpa [g,old,show j≤xs.length by omega,show k≤xs.length by omega] using sum⟩
      · obtain ⟨j,hj,ja⟩ := entries _ ha
        obtain ⟨k,hk,kb⟩ := entries _ hb
        exact ⟨j,by omega,k,by omega,by simp [g,old,hj,hk,ja,kb]⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl|past
      · exact ⟨xs.length+1,by simp,by simp [g,late]⟩
      · obtain ⟨i,hi,val⟩ := entries _ past
        exact ⟨i,Nat.le_trans hi (Nat.le_succ _),by simpa [g,hi] using val⟩

private theorem population_eq_weight (n : Nat) : KS.Propagation.population n=digitValue 1 n := by
  by_cases hn : n=0
  · subst n; exact (by decide +kernel)
  · have h := population_eq_weight (n/2)
    rw [KS.Propagation.population_step,digitValue]
    simp [hn,h,Nat.add_comm]
termination_by n
decreasing_by omega

/-- The binary weight of the endpoint is at most two raised to the
number of small steps in any input chain. -/
theorem Chain.population_bound (c : Chain n xs) :
    digitValue 1 n≤2^(xs.length-n.log2) := by
  obtain ⟨_,indexed,_⟩ := c.indexed
  simpa only [population_eq_weight] using KS.population_le_small_steps indexed

theorem Chain.nine_bits_lower (c : Chain n xs) (bits : 9≤digitValue 1 n) :
    n.log2+4≤xs.length := by
  have cap := c.population_bound
  by_cases few : xs.length-n.log2≤3
  · have := Nat.pow_le_pow_right (by decide : 0<2) few; omega
  · omega

/-- Scholz–Brauer on every separated pair of parameters. -/
theorem scholz_carry_suffix_separated (r k : Nat) (hr : 3≤r) (hk : 3≤k)
    (gap : r+1<k ∨ k+3<r+1) : ScholzAt (carrySuffixWidth r k) :=
  scholz_carry_suffix_of_thurber (fun c h => c.nine_bits_lower h) r k hr hk gap

/-- Counting the n set bits of M(n) gives a lower bound on the output
side of the conjecture for every positive exponent. -/
theorem mersenne_length_lower (hn : 0<n) (c : Chain (M n) xs) :
    n-1+Nat.clog 2 n≤xs.length := by
  cases n with
  | zero => omega
  | succ k =>
    have p := Nat.two_pow_pos k
    have m : M (k+1)=2^k*2-1 := by rw [M,Nat.pow_succ]
    have log : (M (k+1)).log2=k := (Nat.log2_eq_iff (by omega)).2
      ⟨by omega,by rw [Nat.pow_succ]; omega⟩
    obtain ⟨a,h,_⟩ := c.indexed
    have lower := KS.knuth_stolarsky (M (k+1)) (by omega) xs.length a h
    rw [← Nat.log2_eq_log_two,log,KS.Endpoint.digit_sum_eq_population,population_eq_weight,weight_mersenne] at lower
    exact lower

end Scholz

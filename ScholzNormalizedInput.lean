import ScholzDyadic

namespace Scholz.NormalizedInput

private theorem entry_pos (c : Chain n xs) (hx : x∈n::xs) : 0<x := by
  induction c with
  | one => rw [List.mem_singleton.mp hx]; decide
  | add _ _ _ larger ih =>
    rcases List.mem_cons.mp hx with rfl|old
    · omega
    · exact ih old

/-- A join adds an earlier value and an exactly discounted earlier value.
The summands differ because all equal-operand additions count as doublings. -/
def Move (vs : List Nat) (v : Nat) : Prop :=
  ∃ a b c d, a∈vs ∧ b∈vs ∧ b=2^d*c ∧ 0<c ∧ a≠c ∧ v=a+c

inductive Path : List Nat → Nat → List Nat → Prop where
  | nil : Path vs 0 vs
  | cons : Move vs v → Path (v::vs) r zs → Path vs (r+1) zs

theorem Path.snoc (h : Path vs r zs) (m : Move zs v) : Path vs (r+1) (v::zs) := by
  induction h with
  | nil => exact .cons m .nil
  | cons first _ ih => exact .cons first (ih m)

/-- At height d the normalized representative of x is 2^(Q-d) x. -/
theorem program (trace : OddSeed.Steps top xs i) (room : xs.length≤Q) :
    ∃ vs, Path [2^Q] i vs ∧ ∀ x∈top::xs,
      ∃ d, d+i≤xs.length ∧ 2^(Q-d)*x∈vs := by
  induction trace with
  | one =>
    refine ⟨[2^Q],.nil,?_⟩
    intro x mem
    simp only [List.mem_singleton] at mem
    subst x
    exact ⟨0,by simp,by simp⟩
  | @double top xs i a pre ha inc ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨vs,ok,reps⟩ := ih (by omega)
    refine ⟨vs,ok,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|old
    · obtain ⟨d,cap,mem⟩ := reps a ha
      refine ⟨d+1,by omega,?_⟩
      rw [←two_mul,←Nat.mul_assoc,←Nat.pow_succ,show (Q-(d+1)).succ=Q-d by omega]
      exact mem
    · obtain ⟨d,cap,mem⟩ := reps x old
      exact ⟨d,by omega,mem⟩
  | @join top xs i a b pre ha hb diff inc ih =>
    simp only [List.length_cons] at room ⊢
    obtain ⟨vs,ok,reps⟩ := ih (by omega)
    obtain ⟨e,he,ma⟩ := reps a ha
    obtain ⟨f,hf,mb⟩ := reps b hb
    let d := max e f
    have hd : d+i≤xs.length := by dsimp [d]; omega
    have scale {x h} (hh : h≤d) : 2^(Q-h)*x = 2^(d-h)*(2^(Q-d)*x) := by
      rw [show Q-h=(d-h)+(Q-d) by omega,Nat.pow_add,Nat.mul_assoc]
    let v := 2^(Q-d)*(a+b)
    have unequal : 2^(Q-d)*a≠2^(Q-d)*b := by
      intro eq; exact diff (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos _) eq)
    have move : Move vs v := by
      dsimp only [v]
      rw [Nat.mul_add]
      rcases le_total e f with le|le
      · have ed : d=f := Nat.max_eq_right le
        rw [Nat.add_comm (2^(Q-d)*a)]
        exact ⟨_,_,_,_,ed.symm ▸ mb,ma,scale (Nat.le_max_left ..),
          Nat.mul_pos (Nat.two_pow_pos _) (entry_pos pre.chain ha),unequal.symm,rfl⟩
      · have ed : d=e := Nat.max_eq_left le
        exact ⟨_,_,_,_,ed.symm ▸ ma,mb,scale (Nat.le_max_right ..),
          Nat.mul_pos (Nat.two_pow_pos _) (entry_pos pre.chain hb),unequal,rfl⟩
    refine ⟨v::vs,ok.snoc move,?_⟩
    intro x mem
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨d,by omega,List.mem_cons_self⟩
    · obtain ⟨z,bound,hz⟩ := reps _ old
      exact ⟨z,by omega,List.mem_cons_of_mem _ hz⟩

end Scholz.NormalizedInput

import ScholzCarryPair
import ScholzSmallStrict

namespace Scholz

namespace Residue

/-- Visit only ordered pairs that can reach the next lower bound. The
smaller operand is the one tested by the reduced-chain condition. -/
@[specialize] private def partners (a low : Nat) (accept : Nat → Bool) : List Nat → Bool
  | [] => false
  | b::bs => decide (low≤a+b) &&
      ((b%128!=0 && accept (a+b)) || partners a low accept bs)

end Residue

private def bitSum : List Nat → Nat
  | [] => 0
  | p::ps => 2^p+bitSum ps

private theorem descending_sum (ps : List Nat) (h : (top::ps).Pairwise (·>·)) :
    bitSum ps<2^top ∧ digitValue 1 (bitSum ps)=ps.length := by
  induction ps generalizing top with
  | nil => exact ⟨Nat.two_pow_pos _,by decide +kernel⟩
  | cons p ps ih =>
    have ord := List.pairwise_cons.mp h
    obtain ⟨low,weight⟩ := ih ord.2
    have pt : p<top := ord.1 _ List.mem_cons_self
    have cap := Nat.pow_le_pow_right (by decide : 0<2) (show p+1≤top by omega)
    rw [Nat.pow_succ] at cap
    have dis : 2^p &&& bitSum ps=0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases atP : p=i
      · subst i; simp [Nat.testBit_and,Nat.testBit_lt_two_pow low]
      · simp [Nat.testBit_and,atP]
    have one : digitValue 1 (2^p)=1 := by
      have := digitValue_weight_shift 1 p
      simpa [show digitValue 1 1=1 by decide +kernel] using this
    simp only [bitSum,List.length_cons,digitValue_join 1 _ _ dis,one,weight]
    omega

/-- Away from the four diagonals where r+1 falls inside k,...,k+3,
the exponent has exactly nine set bits. -/
theorem carry_suffix_weight (r k : Nat) (hr : 3≤r) (hk : 3≤k)
    (gap : r+1<k ∨ k+3<r+1) : digitValue 1 (carrySuffixWidth r k)=9 := by
  rcases gap with below|above
  · let ps := [r+k+2,k+3,k+2,k+1,k,r+1,2,1,0]
    have ord : ((r+k+3)::ps).Pairwise (·>·) := by
      simp [ps,List.pairwise_cons] <;> omega
    have eq : carrySuffixWidth r k=bitSum ps := by
      simp [ps,bitSum,carrySuffixWidth,Nat.pow_add]
      grind
    rw [eq]
    exact (descending_sum ps ord).2
  · let ps := [r+k+2,r+1,k+3,k+2,k+1,k,2,1,0]
    have ord : ((r+k+3)::ps).Pairwise (·>·) := by
      simp [ps,List.pairwise_cons] <;> omega
    have eq : carrySuffixWidth r k=bitSum ps := by
      simp [ps,bitSum,carrySuffixWidth,Nat.pow_add]
      grind
    rw [eq]
    exact (descending_sum ps ord).2

/-- Thurber's 1973 theorem gives the input bound in this two-parameter
family. Its statement is an explicit premise of this Lean reduction. -/
theorem scholz_carry_suffix_of_thurber
    (thurber : ∀ {t xs}, Chain t xs → 9≤digitValue 1 t → t.log2+4≤xs.length)
    (r k : Nat) (hr : 3≤r) (hk : 3≤k) (gap : r+1<k ∨ k+3<r+1) :
    ScholzAt (carrySuffixWidth r k) := by
  intro xs c
  have w := carry_suffix_weight r k hr hk gap
  have lower := thurber c (by omega)
  have expanded : carrySuffixWidth r k = 2^(r+k+2)+(2*2^r+15*2^k+7) := by
    simp [carrySuffixWidth,Nat.pow_add]
    grind
  have power := Nat.two_pow_pos (r+k+2)
  have log := (Nat.le_log2 (n:=carrySuffixWidth r k) (by omega)).2
    (show 2^(r+k+2)≤carrySuffixWidth r k by omega)
  obtain ⟨ys,cy,len⟩ := carry_suffix_bound r k hr (by omega)
  exact ⟨ys,cy,by omega⟩

end Scholz

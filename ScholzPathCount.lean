import ScholzShiftWidth
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs

namespace Scholz.FreeShift

open Polynomial

inductive Formal : Nat → List ℕ[X] → Prop where
  | start : Formal 0 [1]
  | join {j ps a b} (s t : Nat) : Formal j ps → a∈ps → b∈ps →
      Formal (j+1) ((X^s*a+X^t*b)::ps)

private theorem Formal.collect (pg : Formal j ps) :
    ∃ t xs, Chain t xs ∧ xs.length≤j ∧ ∀ p∈ps, p.eval 1∈t::xs := by
  induction pg with
  | start => exact ⟨1,[],.one,by simp,by simp⟩
  | join s t _ ha hb ih =>
    obtain ⟨v,xs,c,len,mem⟩ := ih
    obtain ⟨u,ys,cy,_,bound,keep,sum⟩ := c.insertSum (mem _ ha) (mem _ hb)
    refine ⟨u,ys,cy,by omega,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|old
    · simpa using sum
    · exact keep _ (mem _ old)

/-- Erasing shifts from the formal graph computes its path count with
at most one ordinary addition for every gate. -/
theorem Formal.mass_chain (pg : Formal j ps) (mem : p∈ps) :
    ∃ xs, Chain (p.eval 1) xs ∧ xs.length≤j := by
  obtain ⟨_,_,c,len,entries⟩ := pg.collect
  obtain ⟨xs,k,cut⟩ := c.cut (entries _ mem)
  exact ⟨_,cut.start_chain,by have := cut.length; omega⟩

noncomputable def ones : Nat → ℕ[X]
  | 0 => 0
  | n+1 => 1+X*ones n

@[simp] theorem ones_eval_one (n : Nat) : (ones n).eval 1=n := by
  induction n <;> simp_all [ones,Nat.add_comm]

@[simp] theorem ones_eval_two (n : Nat) : (ones n).eval 2=M n := by
  induction n with
  | zero => simp [ones,M]
  | succ n ih =>
    simp only [ones,eval_add,eval_one,eval_mul,eval_X,ih,M,Nat.pow_succ]
    have := Nat.two_pow_pos n
    omega

private theorem zero_at_pos (p : ℕ[X]) (pos : 0<b) (h : p.eval b=0) : p=0 := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [eval_add] at h
    simp [ihp (by omega),ihq (by omega)]
  | monomial n a =>
    rw [eval_monomial] at h
    have eq := (Nat.mul_eq_zero.mp h).resolve_right (Nat.ne_of_gt (Nat.pow_pos pos))
    simp [eq]

/-- The carries in a polynomial expansion for M(n) have nonnegative
coefficients. A carry at position i replaces two copies of X^i by one
copy of X^(i+1). The identity records all carries with multiplicity. -/
theorem carry_normal_form (p : ℕ[X]) (n : Nat) :
    p.eval 2=M n ↔ ∃ q : ℕ[X], p+X*q=ones n+2*q := by
  constructor
  · intro value
    induction n generalizing p with
    | zero =>
      have eq := zero_at_pos p (by decide : 0<2) value
      exact ⟨0,by simp [eq,ones]⟩
    | succ n ih =>
      let k := p.coeff 0 / 2
      have head := congrArg (eval 2) (p.X_mul_divX_add)
      simp only [eval_add,eval_mul,eval_X,eval_C,value] at head
      have pos := Nat.two_pow_pos n
      simp only [M,Nat.pow_succ] at head
      have coefficient : p.coeff 0=1+2*k := by dsimp [k]; omega
      have next : (p.divX+C k).eval 2=M n := by
        simp only [eval_add,eval_C,M]; omega
      obtain ⟨q,hq⟩ := ih _ next
      refine ⟨C k+X*q,?_⟩
      calc p+X*(C k+X*q)
          = (X*p.divX+C (p.coeff 0))+X*(C k+X*q) := by rw [p.X_mul_divX_add]
        _ = 1+2*C k+X*((p.divX+C k)+X*q) := by
          rw [coefficient,map_add,map_one,map_mul,C_ofNat]; ring
        _ = ones (n+1)+2*(C k+X*q) := by rw [hq,ones]; ring
  · rintro ⟨q,eq⟩
    have h := congrArg (eval 2) eq
    simp only [eval_add,eval_mul,eval_X,ones_eval_two,eval_ofNat] at h
    omega

/-- The number of unit carries is the excess of formal paths over the
number of output bits. It counts a carry in a reused row each time it
occurs in the expanded output. -/
theorem carry_mass {p q : ℕ[X]} (eq : p+X*q=ones n+2*q) :
    p.eval 1=n+q.eval 1 := by
  have h := congrArg (eval 1) eq
  simp only [eval_add,eval_mul,eval_X,ones_eval_one,eval_ofNat,one_mul] at h
  omega

/-- With degree capped at d, the least number of powers of two that
can sum to M(d+k) is d+M(k). Carrying at positions below d yields
one copy of each lower bit and M(k) copies at position d. -/
theorem capped_profile (p : ℕ[X]) (value : p.eval 2=M (d+k)) (cap : p.natDegree≤d) :
    d+M k≤p.eval 1 ∧ (p.eval 1=d+M k → p.coeff d=M k) := by
  induction d generalizing p with
  | zero =>
    have eq := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero cap)
    nth_rw 1 [eq] at value
    simp only [eval_C,Nat.zero_add] at value
    exact ⟨by nth_rw 1 [eq]; simp [value],fun _ => value⟩
  | succ d ih =>
    let c := p.coeff 0 / 2
    have atTwo := congrArg (eval 2) (p.X_mul_divX_add)
    have atOne := congrArg (eval 1) (p.X_mul_divX_add)
    simp only [eval_add,eval_mul,eval_X,eval_C,value,show d+1+k=(d+k)+1 by omega,M,
      Nat.pow_succ] at atTwo
    simp only [eval_add,eval_mul,eval_X,eval_C,one_mul] at atOne
    have pos := Nat.two_pow_pos (d+k)
    have hc : p.coeff 0=2*c+1 := by dsimp [c]; omega
    have ev : (p.divX+C c).eval 2=M (d+k) := by simp only [eval_add,eval_C,M]; omega
    have dc : (p.divX+C c).natDegree≤d := by
      apply (natDegree_add_le _ _).trans
      rw [natDegree_divX_eq_natDegree_tsub_one,natDegree_C]
      omega
    obtain ⟨prev,top⟩ := ih _ ev dc
    simp only [eval_add,eval_C] at prev top
    refine ⟨by omega,?_⟩
    intro tight
    have zero : c=0 := by omega
    have highest := top (by omega)
    simpa only [zero,C_0,add_zero,coeff_divX] using highest

theorem capped_mass (p : ℕ[X]) (value : p.eval 2=M (d+k)) (cap : p.natDegree≤d) :
    d+M k≤p.eval 1 := (capped_profile p value cap).1

theorem ones_coeff (n i : Nat) : (ones n).coeff i=if i<n then 1 else 0 := by
  induction n generalizing i with
  | zero => simp [ones]
  | succ n ih => cases i <;> simp [ones,coeff_X_mul,coeff_one,ih]

private def gapTest (n : Nat) := ((Tail.full n 6).earlier 4 256).excludes 19 23

private theorem gapTests : (List.range 13).all (fun i => gapTest (501203+i))=true := by
  decide +native

theorem chain_gap_501203 (lo : 501203≤m) (hi : m<501216) (c : Chain m xs) :
    23≤xs.length := by
  have check := (List.all_eq_true.mp gapTests) (m-501203) (List.mem_range.mpr (by omega))
  rw [show 501203+(m-501203)=m by omega] at check
  exact ((Tail.full m 6).earlier 4 256).lower (q:=18) c (by change 262144<m; omega)
    (by decide) check

/-- The first possible path count at or above 501203 with a 22-addition
chain is exactly 501216. This certifies a necessary condition on a
shifted-addition circuit, prior to assigning its edge shifts. -/
theorem mass_gap_501203 (pg : Formal j ps) (mem : p∈ps) (value : p.eval 2=M 501203)
    (few : j≤22) : 501216≤p.eval 1 := by
  obtain ⟨q,eq⟩ := (carry_normal_form p 501203).mp value
  have mass := carry_mass eq
  obtain ⟨xs,c,size⟩ := pg.mass_chain mem
  by_contra low
  have := chain_gap_501203 (by omega) (Nat.lt_of_not_ge low) c
  omega

end Scholz.FreeShift

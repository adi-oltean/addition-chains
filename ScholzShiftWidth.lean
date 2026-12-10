import ScholzFreeShift
import ScholzCopies

namespace Scholz.FreeShift

local notation "wt" => digitValue 1

/-- A positive multiple of 2^m-1 contains at least m ones. Fold the
high bits over the low m bits. The residue class is preserved and the
weight can only decrease. -/
theorem multiple_weight (hm : 0<m) (hx : 0<x) (div : M m∣x) : m≤wt x := by
  let b := 2^m
  have big : 1<b := Nat.one_lt_two_pow (by omega)
  have mval : M m+1=b := by change b-1+1=b; omega
  by_cases small : x<b
  · have lo := Nat.le_of_dvd hx div
    have eq : x=M m := by omega
    rw [eq,weight_mersenne]
  · let q := x/b
    let r := x%b
    have split : b*q+r=x := Nat.div_add_mod _ _
    have low : r<b := Nat.mod_lt _ (by omega)
    have qpos : 0<q := Nat.div_pos (by omega) (by omega)
    have eq : M m*q+(q+r)=x := by rw [←split,←mval,Nat.add_mul]; omega
    have dv : M m∣q+r := (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).2 (eq ▸ div)
    have w := multiple_weight hm (show 0<q+r by omega) dv
    have dots := shifted_disjoint q (show r<2^m from low)
    have hs : wt x=wt q+wt r := by rw [←split,digitValue_join _ _ _ dots,digitValue_weight_shift]
    have add := weight_add_le q r
    omega
termination_by x
decreasing_by
  change q+r<x
  have pos : 0<M m := by omega
  have := Nat.mul_pos pos qpos
  omega

private theorem binomials_coprime (hm : Odd m) (ds : List Nat) : (M m).Coprime (binomials ds) := by
  induction ds with
  | nil => simp [binomials]
  | cons d ds ih => exact (mersenne_coprime hm d).mul_right ih

/-- If the odd part exceeds a power of two by at least two, its
distance from that power still forces an extra gate after scaling. -/
theorem scaled_width (hm : Odd m) (above : 2^b+1<m)
    (pg : Program j vs) (mem : M (2^s*m)∈vs) : s+b+2≤j := by
  by_contra tooFew
  obtain ⟨ds,q,h,budget,factor,refined,ordinary⟩ := factor_weight pg mem
  have cop := binomials_coprime hm ds
  have dvd : M m∣M (2^s*m) :=
    Nat.pow_sub_one_dvd_pow_sub_one (x:=2) (Nat.dvd_mul_left _ _)
  rw [factor] at dvd
  have mpos : 0<m := Nat.zero_lt_of_lt above
  have pos : 0<M (2^s*m) := by
    unfold M
    have := Nat.one_lt_two_pow (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos s) mpos))
    omega
  have qpos : 0<q := by
    rcases Nat.eq_zero_or_pos q with eq|ok
    · rw [factor,eq,Nat.mul_zero] at pos
      exact False.elim (Nat.lt_irrefl _ pos)
    · exact ok
  have mq := multiple_weight mpos qpos (cop.dvd_of_dvd_mul_left dvd)
  have mass := weight_after_factors ds q
  rw [←factor,weight_mersenne] at mass
  by_cases large : s<ds.length
  · have := Nat.pow_le_pow_right (by decide : 0<2) (show h≤b by omega)
    omega
  · have coeff := Nat.pow_le_pow_right (by decide : 0<2) (show ds.length≤s by omega)
    have lo := Nat.mul_lt_mul_of_pos_left above (Nat.two_pow_pos s)
    cases h with
    | zero =>
      simp at ordinary
      have := Nat.two_pow_pos b
      omega
    | succ h =>
      simp only [Nat.add_sub_cancel] at refined
      have cap := Nat.mul_le_mul_left (2^ds.length) refined
      rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add] at cap
      have cmp := Nat.pow_le_pow_right (by decide : 0<2) (show ds.length+h≤s+b by omega)
      rw [Nat.mul_add,Nat.mul_one,←Nat.pow_add] at lo
      omega

private theorem splitOdd (hn : 0<n) : ∃ s m, Odd m ∧ n=2^s*m := by
  by_cases odd : n%2=1
  · exact ⟨0,n,⟨n/2,by omega⟩,by simp⟩
  · obtain ⟨s,m,hm,eq⟩ := splitOdd (n:=n/2) (by omega)
    exact ⟨s+1,m,hm,by rw [Nat.pow_succ,Nat.mul_right_comm,←eq]; omega⟩
termination_by n
decreasing_by omega

private theorem beyond_power (hn : 0<n) (bits : 3≤wt n) : 2^n.log2+1<n := by
  have lo := Nat.log2_self_le (Nat.ne_of_gt hn)
  by_contra small
  have one : wt 1=1 := by decide +kernel
  have power : wt (2^n.log2)=1 := by
    simpa only [Nat.mul_one,one] using digitValue_weight_shift 1 n.log2
  have plus := weight_add_le (2^n.log2) 1
  rcases show n=2^n.log2 ∨ n=2^n.log2+1 by omega with eq|eq
  · rw [eq] at bits; omega
  · rw [eq] at bits; omega

/-- All exponents with at least three set bits need at least
floor(log2 n)+2 shifted additions, counted independently of shifts. -/
theorem lower_of_three_bits (hn : 0<n) (bits : 3≤wt n)
    (pg : Program j vs) (mem : M n∈vs) : n.log2+2≤j := by
  obtain ⟨s,m,hm,rfl⟩ := splitOdd hn
  rw [digitValue_weight_shift] at bits
  have pos : 0<m := by obtain ⟨i,eq⟩ := hm; omega
  have lower := scaled_width hm (beyond_power pos bits) pg mem
  have log : (2^s*m).log2=s+m.log2 := by
    obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff (Nat.ne_of_gt pos)).1 (rfl : m.log2=m.log2)
    apply (Nat.log2_eq_iff (Nat.ne_of_gt hn)).2
    exact ⟨by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ lo,
      by rw [Nat.add_assoc,Nat.pow_add 2 s]; exact Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos s)⟩
  omega

/-- For every three-bit exponent, the binary method attains the lower
bound on gates. This includes all its powers-of-two multiples. -/
theorem exact_three_bits (hn : 0<n) (bits : wt n=3) :
    (∃ vs, Program (n.log2+2) vs ∧ M n∈vs) ∧
    ∀ {j vs}, Program j vs → M n∈vs → n.log2+2≤j := by
  obtain ⟨xs,h,cost⟩ := Sparse.binary_hansen n hn
  have eq : xs.length=n.log2+2 := by omega
  exact ⟨⟨M n :: xs.map M,eq ▸ of_hansen h,List.mem_cons_self⟩,
    fun pg mem => lower_of_three_bits hn (by omega) pg mem⟩

/-- In an ordinary chain, deleting the doublings leaves at least this
many unequal-operand additions, even if some of them involve carries. -/
theorem ordinary_joins (hn : 0<n) (bits : 3≤wt n) (trace : OddSeed.Steps (M n) xs j) :
    n.log2+2≤j := by
  obtain ⟨rows,runs,size,avail,_⟩ := trace.rows
  obtain ⟨vs,pg,values⟩ := of_runs runs
  obtain ⟨w,hw,s,eq⟩ := values _ ((avail _).2 List.mem_cons_self)
  rw [size,Nat.add_sub_cancel] at pg
  cases s with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at eq
    exact lower_of_three_bits hn bits pg (eq ▸ hw)
  | succ s =>
    rw [Nat.pow_succ,Nat.mul_right_comm] at eq
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    simp only [M,Nat.pow_succ] at eq
    have := Nat.two_pow_pos k
    omega

end Scholz.FreeShift

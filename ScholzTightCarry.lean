import ScholzPathCount
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.Polynomial.Monic

namespace Scholz.FreeShift

open Polynomial

local notation "wt" => digitValue 1

private theorem weight_le_self (a : Nat) : wt a≤a := by
  induction a with
  | zero => decide +kernel
  | succ a ih =>
    have := weight_add_le a 1
    have one : wt 1=1 := by decide +kernel
    omega

theorem polynomial_weight (p : ℕ[X]) : wt (p.eval 2)≤p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ih iq =>
    simpa only [eval_add] using (weight_add_le _ _).trans (Nat.add_le_add ih iq)
  | monomial i a =>
    simp only [eval_monomial,one_pow,Nat.mul_comm a,one_mul,digitValue_weight_shift]
    exact weight_le_self a

private theorem takeTerm (p : ℕ[X]) (h : 0<p.coeff i) : ∃ r, p=X^i+r := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [coeff_add] at h
    by_cases pos : 0<p.coeff i
    · obtain ⟨r,eq⟩ := hp pos
      exact ⟨r+q,by rw [eq,add_assoc]⟩
    · obtain ⟨r,eq⟩ := hq (by omega)
      exact ⟨p+r,by rw [eq]; ac_rfl⟩
  | monomial n a =>
    rw [coeff_monomial] at h
    split at h
    · rename_i eq
      subst n
      exact ⟨monomial i (a-1),by rw [X_pow_eq_monomial,←map_add]; congr 1; omega⟩
    · omega

theorem weight_lt_of_repeated (p : ℕ[X]) (repeatBit : 2≤p.coeff i) :
    wt (p.eval 2)<p.eval 1 := by
  obtain ⟨r,eq⟩ := takeTerm p (by omega : 0<p.coeff i)
  rw [eq,coeff_add,coeff_X_pow,if_pos rfl] at repeatBit
  obtain ⟨s,er⟩ := takeTerm r (by omega : 0<r.coeff i)
  rw [eq,er]
  simp only [eval_add,eval_X_pow,one_pow]
  rw [←Nat.add_assoc,show 2^i+2^i=2^(i+1) by rw [Nat.pow_succ]; omega]
  have := weight_add_power (s.eval 2) (i+1)
  rw [Nat.add_comm] at this
  have := polynomial_weight s
  omega

private theorem cut_loss (a b e : ℕ[X]) (rep : wt (a.eval 2)+k≤a.eval 1) :
    wt ((a*b+e).eval 2)+k*b.eval 1≤(a*b+e).eval 1 := by
  have prod := (wt_mul (a.eval 2) (b.eval 2)).trans
    (Nat.mul_le_mul_left _ (polynomial_weight b))
  have loss := Nat.mul_le_mul_right (b.eval 1) rep
  rw [Nat.add_mul] at loss
  have extra := polynomial_weight e
  have total := weight_add_le (a.eval 2*b.eval 2) (e.eval 2)
  simp only [eval_add,eval_mul]
  omega

private theorem cut_bound (a b e : ℕ[X]) (rep : wt (a.eval 2)<a.eval 1) :
    wt ((a*b+e).eval 2)+b.eval 1≤(a*b+e).eval 1 := by
  simpa only [one_mul] using cut_loss a b e (k:=1) rep

/-- At the top degree of a product, a coefficient above one requires a
repeated leading term in one factor. Every path in the other factor
then contributes at least one unit to the total carry count. -/
theorem cut_carry_bound (a b e : ℕ[X]) (top : 2≤(a*b).coeff (a.natDegree+b.natDegree)) :
    wt ((a*b+e).eval 2)+min (a.eval 1) (b.eval 1)≤(a*b+e).eval 1 := by
  rw [coeff_mul_degree_add_degree] at top
  by_cases hb : 2≤b.leadingCoeff
  · have bound := cut_bound b a e (weight_lt_of_repeated b (i:=b.natDegree) hb)
    rw [mul_comm b a] at bound
    exact (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans bound
  · have ha : 2≤a.leadingCoeff := by
      by_contra h
      have := Nat.mul_le_mul (show a.leadingCoeff≤1 by omega) (show b.leadingCoeff≤1 by omega)
      omega
    exact (Nat.add_le_add_left (Nat.min_le_right _ _) _).trans
      (cut_bound a b e (weight_lt_of_repeated a (i:=a.natDegree) ha))

private theorem three_coeffs (p : ℕ[X]) (d : Nat) :
    p.coeff d+p.coeff (d+1)+p.coeff (d+2)≤p.eval 1 := by
  induction p using Polynomial.induction_on' with
  | add p q ih iq => simp only [coeff_add,eval_add]; omega
  | monomial k a =>
    simp only [coeff_monomial,eval_monomial,one_pow,mul_one]
    split <;> split <;> split <;> omega

theorem next_of_three_carries (p : ℕ[X]) (v : p.eval 2=M (d+4))
    (cap : p.natDegree≤d+2) (few : p.eval 1≤d+7) (top : p.coeff (d+2)=1) :
    p.coeff (d+1)=5 := by
  obtain ⟨q,eq⟩ := (carry_normal_form p (d+4)).mp v
  have mass := carry_mass eq
  have bound := three_coeffs q d
  have atBit (i : Nat) (lt : i+1<d+4) :
      p.coeff (i+1)+q.coeff i=1+2*q.coeff (i+1) := by
    have h := congrArg (fun f : ℕ[X] => f.coeff (i+1)) eq
    rw [two_mul] at h ⊢
    simpa only [coeff_add,coeff_X_mul,ones_coeff,if_pos lt] using h
  have h := atBit (d+2) (by omega)
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree<d+2+1 by omega)] at h
  have m := atBit (d+1) (by omega)
  change p.coeff (d+2)+q.coeff (d+1)=1+2*q.coeff (d+2) at m
  have l := atBit d (by omega)
  omega

/-- Row i keeps the shifts from zero through cap i. Index zero is the
input. Each later index specifies the two earlier operands and shifts. -/
structure Layout where
  cap : Nat → Nat
  parent : Nat → Bool → Nat
  shift : Nat → Bool → Nat
  poly : Nat → ℕ[X]
  prior : ∀ i b, parent (i+1) b≤i

namespace Layout

open ShiftGraph (spend)

variable (g : Layout)

structure Valid (r : Nat) : Prop where
  start : g.poly 0=1
  fits : ∀ i<r, ∀ b, g.shift (i+1) b≤g.cap (g.parent (i+1) b)
  step : ∀ i<r, g.poly (i+1)=
    X^(g.shift (i+1) false)*g.poly (g.parent (i+1) false)+
    X^(g.shift (i+1) true)*g.poly (g.parent (i+1) true)

abbrev mass (i : Nat) := (g.poly i).eval 1

theorem mass_succ (ok : g.Valid r) (hi : i<r) :
    g.mass (i+1)=g.mass (g.parent (i+1) false)+g.mass (g.parent (i+1) true) := by
  simp only [mass,ok.step i hi,eval_add,eval_mul,eval_X_pow,one_pow,one_mul]

/-- The greatest number of repeated-parent gates on a path to i. -/
def repeats (g : Layout) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let a := g.parent (i+1) false
    let b := g.parent (i+1) true
    if a=b then g.repeats a+1 else max (g.repeats a) (g.repeats b)
termination_by i => i
decreasing_by all_goals apply Nat.lt_succ_of_le; exact g.prior _ _

private theorem fib_parents (ha : a≤i) (hb : b≤i) (ne : a≠b) :
    Nat.fib (a+1)+Nat.fib (b+1)≤Nat.fib (i+2) := by
  rw [Nat.fib_add_two]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · exact Nat.add_le_add (Nat.fib_mono (by omega)) (Nat.fib_mono (by omega))
  · rw [Nat.add_comm (Nat.fib i)]
    exact Nat.add_le_add (Nat.fib_mono (by omega)) (Nat.fib_mono (by omega))

/-- Distinct parents occupy different earlier indices. Fibonacci growth
bounds their contribution after charging a factor of two for each
repeated-parent gate along a single path. -/
theorem mass_bounds (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) :
    2^g.repeats i≤g.mass i ∧ g.mass i≤2^g.repeats i*Nat.fib (i+1) := by
  cases i with
  | zero => simp [mass,ok.start,repeats]
  | succ i =>
    let a := g.parent (i+1) false
    let b := g.parent (i+1) true
    have pa : a≤i := g.prior i false
    have pb : b≤i := g.prior i true
    obtain ⟨al,au⟩ := g.mass_bounds ok a (by omega)
    obtain ⟨bl,bu⟩ := g.mass_bounds ok b (by omega)
    have depthEq : g.repeats (i+1)=if a=b then g.repeats a+1 else max (g.repeats a) (g.repeats b) := by rw [repeats]
    have pair : g.mass (i+1)=g.mass a+g.mass b := g.mass_succ ok (by omega)
    rw [pair,depthEq]
    by_cases eq : a=b
    · simp only [eq,if_true,Nat.pow_succ]
      have cmp := Nat.mul_le_mul_left (2^g.repeats b)
        (Nat.fib_mono (show b+1≤i+1+1 by omega))
      change 2^g.repeats b*2≤g.mass b+g.mass b ∧
        g.mass b+g.mass b≤2^g.repeats b*2*Nat.fib (i+1+1)
      rw [Nat.mul_right_comm (2^g.repeats b) 2]
      omega
    · let count := max (g.repeats a) (g.repeats b)
      have ma : 2^g.repeats a≤2^count := Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)
      have mb : 2^g.repeats b≤2^count := Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)
      have sum := Nat.add_le_add (au.trans (Nat.mul_le_mul_right _ ma)) (bu.trans (Nat.mul_le_mul_right _ mb))
      rw [←Nat.mul_add] at sum
      have low : 2^count≤g.mass a+g.mass b := by
        rcases max_cases (g.repeats a) (g.repeats b) with h|h <;>
          rw [show count=_ from h.1] <;> omega
      simp only [if_neg eq]
      exact ⟨low,sum.trans (Nat.mul_le_mul_left _ (fib_parents pa pb eq))⟩
termination_by i
decreasing_by all_goals omega

private def envelope (i h : Nat) : ℚ := (13/8:ℚ)^i*(16/13:ℚ)^h

private theorem envelope_mono (ij : i≤j) (hk : h≤k) : envelope i h≤envelope j k := by
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤13/8) ij)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤16/13) hk) <;> positivity

/-- A repeated parent multiplies mass by two in one step. Distinct
parents are at least one and two indices back, and 1+8/13 ≤ 13/8. -/
theorem rational_mass_bound (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) :
    (g.mass i : ℚ)≤envelope i (g.repeats i) := by
  cases i with
  | zero => simp [mass,ok.start,envelope,repeats]
  | succ i =>
    let a := g.parent (i+1) false
    let b := g.parent (i+1) true
    have pa : a≤i := g.prior _ _
    have pb : b≤i := g.prior _ _
    have au := g.rational_mass_bound ok a (by omega)
    have bu := g.rational_mass_bound ok b (by omega)
    have pair : g.mass (i+1)=g.mass a+g.mass b := g.mass_succ ok (by omega)
    have depthEq : g.repeats (i+1)=if a=b then g.repeats a+1 else max (g.repeats a) (g.repeats b) := by rw [repeats]
    rw [pair,Nat.cast_add,depthEq]
    by_cases eq : a=b
    · simp only [eq,if_true]
      have prev := bu.trans (envelope_mono pb le_rfl)
      have h : envelope (i+1) (g.repeats b+1)=2*envelope i (g.repeats b) := by simp [envelope,pow_succ]; ring
      rw [h]; linarith
    · rw [if_neg eq]
      let h := max (g.repeats a) (g.repeats b)
      have addTwo (x y : Nat) (xl : x+1≤i) (yl : y≤i) (hx : g.repeats x≤h) (hy : g.repeats y≤h)
          (ux : (g.mass x : ℚ)≤envelope x (g.repeats x)) (uy : (g.mass y : ℚ)≤envelope y (g.repeats y)) :
          (g.mass x : ℚ)+g.mass y≤envelope (i+1) h := by
        have one := ux.trans (envelope_mono (Nat.le_refl x) hx)
        have low := envelope_mono (h:=h) xl le_rfl
        have up := uy.trans (envelope_mono yl hy)
        have step (j : Nat) : envelope (j+1) h=(13/8)*envelope j h := by simp [envelope,pow_succ]; ring
        rw [step] at low ⊢
        have pos : 0≤envelope i h := by unfold envelope; positivity
        linarith
      rcases Nat.lt_or_gt_of_ne eq with lt|gt
      · exact addTwo a b (by omega) pb (Nat.le_max_left ..) (Nat.le_max_right ..) au bu
      · rw [add_comm]
        exact addTwo b a (by omega) pa (Nat.le_max_right ..) (Nat.le_max_left ..) bu au
termination_by i
decreasing_by all_goals omega

noncomputable def cutValue (g : Layout) (v : Nat) (root mark : ℕ[X]) : Nat → ℕ[X]
  | 0 => if v=0 then mark else root
  | i+1 => if v=i+1 then mark else
      X^(g.shift (i+1) false)*cutValue g v root mark (g.parent (i+1) false)+
      X^(g.shift (i+1) true)*cutValue g v root mark (g.parent (i+1) true)
termination_by i => i
decreasing_by all_goals exact Nat.lt_succ_of_le (g.prior _ _)

noncomputable abbrev uses (v i : Nat) := g.cutValue v 0 1 i

noncomputable abbrev bypass (v i : Nat) := g.cutValue v 1 0 i

noncomputable abbrev paths (v i : Nat) := (g.uses v i).eval 1

theorem cut_self (v : Nat) (root mark : ℕ[X]) : g.cutValue v root mark v=mark := by
  cases v <;> simp [cutValue]

theorem paths_self (v : Nat) : g.paths v v=1 := by simp [paths,uses,g.cut_self]

theorem paths_succ (ne : v≠i+1) :
    g.paths v (i+1)=g.paths v (g.parent (i+1) false)+g.paths v (g.parent (i+1) true) := by
  simp only [paths,uses,cutValue.eq_2,if_neg ne,eval_add,eval_mul,eval_X_pow,one_pow,one_mul]

private theorem paths_before (g : Layout) (v i : Nat) (early : i<v) : g.paths v i=0 := by
  cases i with
  | zero => simp [paths,uses,cutValue,show v≠0 by omega]
  | succ i =>
    rw [g.paths_succ (by omega : v≠i+1)]
    rw [g.paths_before v _ (by have := g.prior i false; omega),
      g.paths_before v _ (by have := g.prior i true; omega),Nat.add_zero]
termination_by i
decreasing_by all_goals have := g.prior i false; have := g.prior i true; omega

private theorem paths_through (g : Layout) (a m i : Nat) (am : a≤m) :
    g.paths a m*g.paths m i≤g.paths a i := by
  by_cases early : i<m
  · simp [g.paths_before m i early]
  by_cases eq : i=m
  · subst i; simp [g.paths_self]
  cases i with
  | zero => omega
  | succ i =>
    have p := g.paths_through a m (g.parent (i+1) false) am
    have q := g.paths_through a m (g.parent (i+1) true) am
    rw [g.paths_succ (by omega : m≠i+1),g.paths_succ (by omega : a≠i+1),Nat.mul_add]
    omega
termination_by i
decreasing_by all_goals have := g.prior i false; have := g.prior i true; omega

theorem decompose (g : Layout) (ok : g.Valid r) (v i : Nat) (hi : i≤r) :
    g.poly i=g.poly v*g.uses v i+g.bypass v i := by
  by_cases eq : v=i
  · subst i; simp [uses,bypass,g.cut_self]
  cases i with
  | zero => simp [uses,bypass,cutValue,eq,ok.start]
  | succ i =>
    have left := decompose g ok v (g.parent (i+1) false) ((g.prior _ _).trans (by omega))
    have right := decompose g ok v (g.parent (i+1) true) ((g.prior _ _).trans (by omega))
    rw [ok.step i (by omega)]
    simp only [uses,bypass,cutValue.eq_2,if_neg eq] at *
    rw [left,right]; ring
termination_by i
decreasing_by all_goals have p := g.prior i false; have q := g.prior i true; omega

def skipCap (cap : Nat → Nat) (v i : Nat) := if i=v then 0 else cap i

private theorem spent_mono (cap : Nat → Nat) (le : a≤b) : spend cap a≤spend cap b := by
  induction le with
  | refl => rfl
  | step _ ih => simp only [spend]; omega

private theorem spent_skipCap (cap : Nat → Nat) (v i : Nat) :
    spend (skipCap cap v) i+(if v<i then cap v else 0)=spend cap i := by
  induction i with
  | zero => simp [spend]
  | succ i ih =>
    simp only [spend,skipCap]
    rcases lt_trichotomy v i with lt|eq|gt
    · simp [lt,ne_of_gt lt,show v<i+1 by omega] at ih ⊢; omega
    · subst v; simp_all
    · simp [Nat.not_lt_of_ge gt.le,ne_of_lt gt,show ¬v<i+1 by omega] at ih ⊢; omega

theorem bypass_degree (g : Layout) (ok : g.Valid r) (v i : Nat) (hi : i≤r) :
    (g.bypass v i).natDegree≤spend (skipCap g.cap v) i := by
  cases i with
  | zero => cases v <;> simp [bypass,cutValue,spend]
  | succ i =>
    by_cases eq : v=i+1
    · subst v; simp [bypass,g.cut_self]
    have edge (b : Bool) : (X^(g.shift (i+1) b)*g.bypass v (g.parent (i+1) b)).natDegree≤
        spend (skipCap g.cap v) (i+1) := by
      let u := g.parent (i+1) b
      have pu : u≤i := g.prior _ _
      by_cases hit : u=v
      · change (X^_ * g.bypass v u).natDegree≤_
        simp [hit,bypass,g.cut_self]
      have earlier := g.bypass_degree ok v u (by omega)
      have haveShift := ok.fits i (by omega) b
      have available := spent_mono (skipCap g.cap v) (show u+1≤i+1 by omega)
      change spend (skipCap g.cap v) u+skipCap g.cap v u≤_ at available
      rw [skipCap,if_neg hit] at available
      have degree := natDegree_mul_le (p:=(X:ℕ[X])^(g.shift (i+1) b)) (q:=g.bypass v u)
      rw [natDegree_X_pow] at degree
      change g.shift (i+1) b≤g.cap u at haveShift
      change (X^_ * g.bypass v u).natDegree≤_
      omega
    simp only [bypass,cutValue.eq_2,if_neg eq]
    exact (natDegree_add_le _ _).trans (max_le (edge false) (edge true))
termination_by i
decreasing_by all_goals omega

/-- If a row paid for a shift, every degree-D path visits it when D
equals the total shift budget. Two highest-degree paths then force a
loss of at least the smaller of the incoming and outgoing path counts. -/
theorem paid_cut (ok : g.Valid r) (hv : v<i) (hi : i≤r) (paid : 0<g.cap v)
    (deg : (g.poly i).natDegree=spend g.cap i)
    (top : 2≤(g.poly i).coeff (spend g.cap i)) :
    wt ((g.poly i).eval 2)+min (g.mass v) (g.paths v i)≤g.mass i := by
  let D := spend g.cap i
  let a := g.poly v
  let b := g.uses v i
  let e := g.bypass v i
  have split : g.poly i=a*b+e := g.decompose ok v i hi
  have budget := spent_skipCap g.cap v i
  rw [if_pos hv] at budget
  have small := g.bypass_degree ok v i hi
  have zero : e.coeff D=0 := coeff_eq_zero_of_natDegree_lt (by change (g.bypass v i).natDegree<spend g.cap i; omega)
  change 2≤(g.poly i).coeff D at top
  have full : 2≤(a*b).coeff D := by simpa only [split,coeff_add,zero,add_zero] using top
  have low := le_natDegree_of_ne_zero (by omega : (a*b).coeff D≠0)
  have high : (a*b).natDegree≤D := by
    by_contra bad
    have zeroAt := coeff_eq_zero_of_natDegree_lt (show (g.poly i).natDegree<(a*b).natDegree by change _=D at deg; omega)
    rw [split,coeff_add,coeff_natDegree] at zeroAt
    have : a*b≠0 := by rintro eq; simp [eq] at full
    have := leadingCoeff_ne_zero.mpr this
    omega
  have equal : (a*b).natDegree=D := by omega
  have nz : a*b≠0 := by rintro eq; simp [eq] at full
  rw [←equal,natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz)] at full
  simpa only [mass,paths,split] using cut_carry_bound a b e full

private theorem product_degree {a b e p : ℕ[X]} (split : p=a*b+e) (deg : p.natDegree=D)
    (nz : (a*b).coeff D≠0) : (a*b).natDegree=D := by
  have low := le_natDegree_of_ne_zero nz
  apply Nat.le_antisymm _ low
  by_contra high
  have vanish := coeff_eq_zero_of_natDegree_lt (show p.natDegree<(a*b).natDegree by omega)
  rw [split,coeff_add,coeff_natDegree] at vanish
  have ne : a*b≠0 := by rintro h; simp [h] at nz
  have := leadingCoeff_ne_zero.mpr ne
  omega

private theorem next_le (p : ℕ[X]) (thin : ∀ k, p.coeff k≤1) : p.nextCoeff≤1 := by
  unfold nextCoeff
  split <;> simp [thin]

/-- If a large row and its continuation each have more paths than
there are carries, their coefficients must be zero or one. When the
row pays two shifts, their product supplies both top coefficients. -/
theorem cap_at_most_one (ok : g.Valid r) (hv : v<i) (hi : i≤r) (total : spend g.cap i=d+1)
    (deg : (g.poly i).natDegree=d+1) (top : (g.poly i).coeff (d+1)=1)
    (peak : 2<(g.poly i).coeff d) (loss : g.mass i≤wt ((g.poly i).eval 2)+δ)
    (large : δ<g.mass v) (often : δ<g.paths v i) : g.cap v≤1 := by
  by_contra paid
  let a := g.poly v
  let b := g.uses v i
  let e := g.bypass v i
  have split : g.poly i=a*b+e := g.decompose ok v i hi
  have budget := spent_skipCap g.cap v i
  rw [if_pos hv,total] at budget
  have small := g.bypass_degree ok v i hi
  have below : e.natDegree<d := by change (g.bypass v i).natDegree<d; omega
  have z0 := coeff_eq_zero_of_natDegree_lt (show e.natDegree<d+1 by omega)
  have z1 := coeff_eq_zero_of_natDegree_lt below
  rw [split,coeff_add,z0,add_zero] at top
  rw [split,coeff_add,z1,add_zero] at peak
  have db := product_degree split deg (by omega : (a*b).coeff (d+1)≠0)
  have unit : a.leadingCoeff=1 ∧ b.leadingCoeff=1 := by
    rw [←db,coeff_natDegree,leadingCoeff_mul] at top
    exact ⟨Nat.eq_one_of_mul_eq_one_right top,Nat.eq_one_of_mul_eq_one_left top⟩
  have thinA (k : Nat) : a.coeff k≤1 := by
    by_contra h
    have count := cut_bound a b e (weight_lt_of_repeated a (i:=k) (by omega))
    rw [←split] at count
    change wt ((g.poly i).eval 2)+g.paths v i≤g.mass i at count
    omega
  have thinB (k : Nat) : b.coeff k≤1 := by
    by_contra h
    have count := cut_bound b a e (weight_lt_of_repeated b (i:=k) (by omega))
    rw [mul_comm b a,←split] at count
    change wt ((g.poly i).eval 2)+g.mass v≤g.mass i at count
    omega
  have next := Polynomial.Monic.nextCoeff_mul (show a.Monic from unit.1) (show b.Monic from unit.2)
  rw [nextCoeff_of_natDegree_pos (show 0<(a*b).natDegree by omega),db,Nat.add_sub_cancel] at next
  have := next_le a thinA
  have := next_le b thinB
  omega

private theorem center (g : Layout) (ok : g.Valid r) (k i : Nat) (hi : i≤r) (deep : k<g.repeats i) :
    ∃ u v, u<v ∧ v≤i ∧ g.parent v false=u ∧ g.parent v true=u ∧
      g.repeats u=k ∧ 2^k≤g.mass u ∧ 2^(g.repeats i-k)≤g.paths u i ∧ 0<g.paths v i := by
  cases i with
  | zero => simp [repeats] at deep
  | succ i =>
    let a := g.parent (i+1) false
    let b := g.parent (i+1) true
    have pa : a≤i := g.prior _ _
    have pb : b≤i := g.prior _ _
    have next : g.repeats (i+1)=if a=b then g.repeats a+1 else max (g.repeats a) (g.repeats b) := by rw [repeats]
    by_cases eq : a=b
    · rw [if_pos eq] at next
      by_cases atCut : g.repeats a=k
      · refine ⟨a,i+1,by omega,by omega,rfl,eq.symm,atCut,?_,?_,?_⟩
        · rw [←atCut]; exact (g.mass_bounds ok a (by omega)).1
        · rw [g.paths_succ (by omega : a≠i+1)]
          change 2^_≤g.paths a a+g.paths a b
          simp [←eq,g.paths_self,next,atCut]
        · simp [g.paths_self]
      · obtain ⟨u,v,uv,va,ep,eq',level,m,fromU,fromV⟩ := g.center ok k a (by omega) (by omega)
        refine ⟨u,v,uv,by omega,ep,eq',level,m,?_,?_⟩
        · rw [g.paths_succ (by omega : u≠i+1)]
          change 2^_≤g.paths u a+g.paths u b
          rw [←eq,show g.repeats (i+1)-k=(g.repeats a-k)+1 by omega,Nat.pow_succ]
          omega
        · rw [g.paths_succ (by omega : v≠i+1)]
          change 0<g.paths v a+g.paths v b
          omega
    · rw [if_neg eq] at next
      have extend (x : Nat) (branch : x=a ∨ x=b) (maximal : g.repeats x=g.repeats (i+1)) :
          ∃ u v, u<v ∧ v≤i+1 ∧ g.parent v false=u ∧ g.parent v true=u ∧
          g.repeats u=k ∧ 2^k≤g.mass u ∧ 2^(g.repeats (i+1)-k)≤g.paths u (i+1) ∧ 0<g.paths v (i+1) := by
        have small : x≤i := by rcases branch with h|h <;> omega
        obtain ⟨u,v,uv,vx,ep,eq',level,m,fromU,fromV⟩ := g.center ok k x (by omega) (by omega)
        refine ⟨u,v,uv,by omega,ep,eq',level,m,?_,?_⟩
        · rw [g.paths_succ (by omega : u≠i+1),←maximal]
          change 2^_≤g.paths u a+g.paths u b
          rcases branch with rfl|rfl <;> omega
        · rw [g.paths_succ (by omega : v≠i+1)]
          change 0<g.paths v a+g.paths v b
          rcases branch with rfl|rfl <;> omega
      rcases max_cases (g.repeats a) (g.repeats b) with h|h
      · exact extend a (Or.inl rfl) (by omega)
      · exact extend b (Or.inr rfl) (by omega)
termination_by i
decreasing_by all_goals omega

/-- If the entire shift budget is consumed along a highest path and its
coefficient exceeds one, an efficient high-mass circuit needs carries.
The bound only uses the join graph and permits arbitrary binary shifts. -/
theorem carries_of_deep (ok : g.Valid r) (hi : i≤r) (deep : k<g.repeats i)
    (deg : (g.poly i).natDegree=spend g.cap i) (top : 2≤(g.poly i).coeff (spend g.cap i)) :
    wt ((g.poly i).eval 2)+min (2^k) (2^(g.repeats i-k))≤g.mass i := by
  obtain ⟨u,v,uv,vi,left,right,_,m,paths,live⟩ := g.center ok k i hi deep
  by_cases paid : 0<g.cap u
  · exact (Nat.add_le_add_left (min_le_min m paths) _).trans (g.paid_cut ok (by omega) hi paid deg top)
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show v≠0 by omega)
  have lo := ok.fits h (by omega) false
  have ro := ok.fits h (by omega) true
  rw [left] at lo
  rw [right] at ro
  have twice := ok.step h (by omega)
  rw [left,right,show g.shift (h+1) false=0 by omega,show g.shift (h+1) true=0 by omega] at twice
  simp only [pow_zero,one_mul] at twice
  have loss : wt ((g.poly (h+1)).eval 2)+g.mass u≤g.mass (h+1) := by
    simp only [mass,twice,eval_add]
    rw [←Nat.two_mul,show 2=2^1 from rfl,digitValue_weight_shift]
    simp only [pow_one]
    have := polynomial_weight (g.poly u)
    omega
  have split := g.decompose ok (h+1) i hi
  have bound := cut_loss (g.poly (h+1)) (g.uses (h+1) i) (g.bypass (h+1) i) loss
  rw [←split] at bound
  have scale := Nat.mul_le_mul_left (g.mass u) live
  simp only [Nat.mul_one] at scale
  change _≤g.mass u*g.paths (h+1) i at scale
  change wt ((g.poly i).eval 2)+g.mass u*g.paths (h+1) i≤g.mass i at bound
  have := Nat.min_le_left (2^k) (2^(g.repeats i-k))
  omega

private noncomputable def binomial (s t : Nat) : ℕ[X] := X^s+X^t

private theorem short_product (s t u v : Nat) (hs : s≤1) (ht : t≤1) (hu : u≤1) (hv : v≤1) :
    wt (((binomial s t)*(binomial u v)).eval 2)+1≤((binomial s t)*(binomial u v)).eval 1 := by
  simp only [binomial,eval_mul,eval_add,eval_X_pow,one_pow]
  have choices (k : Nat) (h : k≤1) : k=0 ∨ k=1 := by omega
  rcases choices s hs with rfl|rfl <;> rcases choices t ht with rfl|rfl <;>
    rcases choices u hu with rfl|rfl <;> rcases choices v hv with rfl|rfl <;> decide +kernel

private theorem repeat_poly (ok : g.Valid r) (vpos : 0<v) (vr : v≤r)
    (left : g.parent v false=u) (right : g.parent v true=u) :
    g.poly v=binomial (g.shift v false) (g.shift v true)*g.poly u := by
  obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt vpos)
  rw [ok.step h (by omega),left,right,binomial,add_mul]

private theorem propagate_loss (ok : g.Valid r) (ir : i≤r) (live : 0<g.paths v i)
    (loss : wt ((g.poly v).eval 2)+L≤g.mass v) :
    wt ((g.poly i).eval 2)+L≤g.mass i := by
  have split := g.decompose ok v i ir
  have cost := cut_loss (g.poly v) (g.uses v i) (g.bypass v i) loss
  rw [←split] at cost
  have mul := Nat.mul_le_mul_left L live
  simp only [Nat.mul_one] at mul
  change wt ((g.poly i).eval 2)+L*g.paths v i≤g.mass i at cost
  omega

/-- Two repeated-parent gates with shifts of at most one along a path
force a carry for every input path reaching the first parent. -/
private theorem short_pair_loss (ok : g.Valid r) (iR : i≤r) (uU : u<U) (Vpos : 0<V)
    (uR : U≤r) (vR : V≤r) (midR : v≤r) (al : g.parent U false=u) (ar : g.parent U true=u)
    (bl : g.parent V false=v) (br : g.parent V true=v) (middle : 0<g.paths U v) (last : 0<g.paths V i)
    (smallU : g.cap u≤1) (smallV : g.cap v≤1) : wt ((g.poly i).eval 2)+g.mass u≤g.mass i := by
  let A := binomial (g.shift U false) (g.shift U true)
  let B := binomial (g.shift V false) (g.shift V true)
  have one : g.poly U=A*g.poly u := g.repeat_poly ok (by omega) uR al ar
  have two : g.poly V=B*g.poly v := g.repeat_poly ok Vpos vR bl br
  have shifts (w z : Nat) (wp : 0<w) (wr : w≤r) (sz : g.cap z≤1) (b : Bool) (eq : g.parent w b=z) :
      g.shift w b≤1 := by
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt wp)
    exact (ok.fits h (by omega) b).trans (eq ▸ sz)
  have loss : wt ((A*B).eval 2)+1≤(A*B).eval 1 := short_product _ _ _ _
    (shifts U u (by omega) uR smallU false al) (shifts U u (by omega) uR smallU true ar)
    (shifts V v Vpos vR smallV false bl) (shifts V v Vpos vR smallV true br)
  have middleEq := g.decompose ok U v midR
  have total : g.poly V=(A*B)*(g.poly u*g.uses U v)+B*g.bypass U v := by
    rw [two,middleEq,one]; ring
  have cost := cut_loss (A*B) (g.poly u*g.uses U v) (B*g.bypass U v) loss
  rw [←total,one_mul,eval_mul] at cost
  have enough := Nat.mul_le_mul_left (g.mass u) middle
  simp only [Nat.mul_one] at enough
  apply g.propagate_loss ok iR last
  change wt ((g.poly V).eval 2)+g.mass u*g.paths U v≤g.mass V at cost
  omega

/-- A monic leading column with more than two paths in the immediately
preceding column also forces carries. Two central repeated-parent gates
cannot both have shifts of at most one without a collision. -/
theorem carries_of_next_column (ok : g.Valid r) (hi : i≤r) (kp : 0<k)
    (deep : 2*k+1≤g.repeats i) (total : spend g.cap i=d+1) (deg : (g.poly i).natDegree=d+1)
    (top : (g.poly i).coeff (d+1)=1) (peak : 2<(g.poly i).coeff d) :
    wt ((g.poly i).eval 2)+2^k≤g.mass i := by
  by_contra no
  let δ := 2^k-1
  have pk := Nat.two_pow_pos k
  have loss : g.mass i≤wt ((g.poly i).eval 2)+δ := by dsimp [δ]; omega
  obtain ⟨v,V,vV,Vi,bl,br,depthV,massV,pathsV,live⟩ := g.center ok (k+1) i hi (by omega)
  obtain ⟨u,U,uU,Uv,al,ar,_,massU,pathsU,middle⟩ := g.center ok k v (by omega) (by omega)
  have enough := Nat.pow_le_pow_right (by decide : 0<2) (show k≤g.repeats i-(k+1) by omega)
  have vOften : 2^k≤g.paths v i := enough.trans pathsV
  have uUsed : 0<g.paths u v := (Nat.two_pow_pos _).trans_le pathsU
  have more := (Nat.mul_le_mul_right (g.paths v i) uUsed).trans (g.paths_through u v i (by omega))
  simp only [Nat.one_mul] at more
  have diff : δ<2^k := by dsimp [δ]; omega
  have smallU := g.cap_at_most_one ok (by omega : u<i) hi total deg top peak loss
    (diff.trans_le massU) (diff.trans_le (vOften.trans more))
  have bigV := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_succ k)
  have smallV := g.cap_at_most_one ok (by omega : v<i) hi total deg top peak loss
    (diff.trans_le (bigV.trans massV)) (diff.trans_le vOften)
  have c := g.short_pair_loss ok hi uU (by omega : 0<V) (by omega) (by omega) (by omega)
    al ar bl br middle live smallU smallV
  omega

theorem degree_budget (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) :
    (g.poly i).natDegree≤spend g.cap i := by
  cases i with
  | zero => simp [ok.start,spend]
  | succ i =>
    have edge (b : Bool) : (X^(g.shift (i+1) b)*g.poly (g.parent (i+1) b)).natDegree≤spend g.cap (i+1) := by
      let u := g.parent (i+1) b
      have pu : u≤i := g.prior _ _
      have prev := g.degree_budget ok u (by omega)
      have available := spent_mono g.cap (show u+1≤i+1 by omega)
      change spend g.cap u+g.cap u≤_ at available
      have fit : g.shift (i+1) b≤g.cap u := ok.fits i (by omega) b
      have degree := natDegree_mul_le (p:=(X:ℕ[X])^(g.shift (i+1) b)) (q:=g.poly u)
      rw [natDegree_X_pow] at degree
      change (X^_ * g.poly u).natDegree≤_
      omega
    rw [ok.step i (by omega)]
    exact (natDegree_add_le _ _).trans (max_le (edge false) (edge true))
termination_by i
decreasing_by all_goals omega

theorem formal (ok : g.Valid r) (hi : i≤r) :
    ∃ ps, Formal i ps ∧ ∀ k≤i, g.poly k∈ps := by
  induction i with
  | zero => exact ⟨[1],.start,by simp [ok.start]⟩
  | succ i ih =>
    obtain ⟨ps,h,mem⟩ := ih (by omega)
    have next := h.join (g.shift (i+1) false) (g.shift (i+1) true)
      (mem _ (g.prior i false)) (mem _ (g.prior i true))
    rw [←ok.step i (by omega)] at next
    refine ⟨_,next,?_⟩
    intro k le
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem _ (by omega))

/-- A sufficiently branched circuit falling short of the usual n−1
doublings spends at least four unit carries. This works for every
Mersenne width and does not require a search over exponent chains. -/
theorem four_carries (ok : g.Valid r) (hi : i≤r) (deep : 5≤g.repeats i)
    (v : (g.poly i).eval 2=M (d+4)) (budget : spend g.cap i≤d+2) : d+8≤g.mass i := by
  by_contra small
  have degree := g.degree_budget ok i hi
  have needed : d+2≤(g.poly i).natDegree := by
    by_contra no
    have cap := capped_mass (d:=d+1) (k:=3) (g.poly i) (by simpa only [Nat.add_assoc] using v) (by omega)
    change d+1+7≤g.mass i at cap
    omega
  have deg : (g.poly i).natDegree=d+2 := by omega
  have total : spend g.cap i=d+2 := by omega
  by_cases top : 2≤(g.poly i).coeff (d+2)
  · have b := g.carries_of_deep ok hi (by omega : 2<g.repeats i) (by omega) (by simpa only [total] using top)
    rw [v,weight_mersenne] at b
    have := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤g.repeats i-2 by omega)
    omega
  · have nz : g.poly i≠0 := by rintro eq; simp [eq] at deg
    have nzCoeff := leadingCoeff_ne_zero.mpr nz
    rw [←coeff_natDegree,deg] at nzCoeff
    have unit : (g.poly i).coeff (d+2)=1 := by omega
    have peak := next_of_three_carries (d:=d) (g.poly i) v (by omega) (show g.mass i≤d+7 by omega) unit
    have b := g.carries_of_next_column (d:=d+1) ok hi (by decide : 0<2) deep total deg unit (by omega)
    rw [v,weight_mersenne] at b
    omega

private theorem depth_of_many (ok : g.Valid r) (hi : i≤r) (cap : i≤J)
    (many : envelope J t<(g.mass i : ℚ)) : t<g.repeats i := by
  by_contra short
  have upper := (g.rational_mass_bound ok i hi).trans (envelope_mono cap (show g.repeats i≤t by omega))
  exact (not_lt_of_ge upper) many

private theorem width_exceeds_envelope (k : Nat) (h : 9≤k) : envelope (k+2) 4<(2:ℚ)^k := by
  induction k,h using Nat.le_induction with
  | base => norm_num [envelope]
  | succ k hk ih =>
    have step : envelope (k+1+2) 4=(13/8)*envelope (k+2) 4 := by
      rw [show k+1+2=(k+2)+1 by omega]
      simp [envelope,pow_succ]; ring
    rw [step,pow_succ]
    have pos : (0:ℚ)<2^k := by positivity
    linarith

/-- At a non-power-of-two width, n+floor(log2 n) is the population
lower bound on the total length. For widths with at least three ones
and floor(log2 n)≥9, reaching that length needs at least four carries. -/
theorem population_minimum_carries (ok : g.Valid r) (hi : i≤r) (wide : 9≤n.log2)
    (joins : n.log2+2≤j) (budget : j+spend g.cap i≤n+n.log2) (ij : i≤j)
    (v : (g.poly i).eval 2=M n) : n+4≤g.mass i := by
  by_contra small
  have npos : n≠0 := by rintro rfl; simp at wide
  have leading := Nat.log2_self_le npos
  have lim := Nat.pow_le_pow_right (by decide : 0<2) wide
  have four : 4≤n := by omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le four
  have nval : n=d+4 := by omega
  have need : d+2≤(g.poly i).natDegree := by
    by_contra no
    have cap := capped_mass (d:=d+1) (k:=3) (g.poly i) (by simpa only [nval,Nat.add_assoc] using v) (by omega)
    change d+1+7≤g.mass i at cap
    omega
  have degree := g.degree_budget ok i hi
  have count := polynomial_weight (g.poly i)
  rw [v,weight_mersenne] at count
  change n≤g.mass i at count
  have large := (width_exceeds_envelope n.log2 wide).trans_le
    (show (2:ℚ)^n.log2≤g.mass i by exact_mod_cast leading.trans count)
  have deep := g.depth_of_many ok hi (show i≤n.log2+2 by omega) large
  have lower := g.four_carries ok hi deep (show (g.poly i).eval 2=M (d+4) by rwa [←nval]) (by omega)
  omega

private theorem first_four (ok : g.Valid r) (hi : i≤r) (cost : i+spend g.cap i≤501224)
    (v : (g.poly i).eval 2=M 501203) : 501207≤g.mass i := by
  by_contra small
  have degree := g.degree_budget ok i hi
  obtain ⟨ps,pg,mem⟩ := g.formal ok hi
  have gap := mass_gap_501203 pg (mem i le_rfl) v
  change i≤22 → 501216≤g.mass i at gap
  have joins : 23≤i := by by_contra low; have := gap (by omega); omega
  have needed : 501201≤(g.poly i).natDegree := by
    by_contra no
    have cap := capped_mass (d:=501200) (k:=3) (g.poly i) v (by omega)
    change 501207≤g.mass i at cap
    omega
  have count := polynomial_weight (g.poly i)
  rw [v,weight_mersenne] at count
  change 501203≤g.mass i at count
  have large := (show envelope 23 4<(501203:ℚ) by norm_num [envelope]).trans_le
    (show (501203:ℚ)≤g.mass i by exact_mod_cast count)
  have deep := g.depth_of_many ok hi (show i≤23 by omega) large
  have lower := g.four_carries (d:=501199) ok hi deep v (by omega)
  omega

private theorem lower_501207 (c : Chain 501207 xs) : 24≤xs.length :=
  ((Tail.full 501207 6).earlier 4 256).lower (q:=18) c (by decide) (by decide) (by decide +native)

/-- A row layout for M(501203) with cost at most 501224 needs at
least five unit carries. At four carries the path count itself needs
24 gates, forcing the top coefficient of the expansion to be seven. -/
theorem factor501203_mass (ok : g.Valid r) (hi : i≤r) (cost : i+spend g.cap i≤501224)
    (v : (g.poly i).eval 2=M 501203) : 501208≤g.mass i := by
  by_contra small
  have prior := g.first_four ok hi cost v
  have mass : g.mass i=501207 := by omega
  obtain ⟨ps,pg,mem⟩ := g.formal ok hi
  obtain ⟨xs,c,size⟩ := pg.mass_chain (mem i le_rfl)
  change Chain (g.mass i) xs at c
  rw [mass] at c
  have lower := lower_501207 c
  have budget := g.degree_budget ok i hi
  obtain ⟨_,top⟩ := capped_profile (d:=501200) (k:=3) (g.poly i) v (by omega)
  have seven := top mass
  change (g.poly i).coeff 501200=7 at seven
  have needed := le_natDegree_of_ne_zero (by omega : (g.poly i).coeff 501200≠0)
  have total : spend g.cap i=501200 := by omega
  have many : envelope 24 5<(g.mass i : ℚ) := by rw [mass]; norm_num [envelope]
  have deep := g.depth_of_many ok hi (show i≤24 by omega) many
  have cut := g.carries_of_deep ok hi (by omega : 3<g.repeats i) (by omega) (by rw [total]; omega)
  rw [v,weight_mersenne,mass] at cut
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤g.repeats i-3 by omega)
  omega

private noncomputable def extend (k d : Nat) (p s : Bool → Nat) (old : ∀ b, p b≤k) : Layout where
  cap i := if i=k+1 then d else g.cap i
  parent i b := if i=k+1 then p b else g.parent i b
  shift i b := if i=k+1 then s b else g.shift i b
  poly i := if i=k+1 then X^(s false)*g.poly (p false)+X^(s true)*g.poly (p true) else g.poly i
  prior i b := by split <;> rename_i h
                  · exact (Nat.succ.inj h) ▸ old b
                  · exact g.prior i b

private theorem valid_extend (ok : g.Valid k) (old : ∀ b, p b≤k) (fit : ∀ b, s b≤g.cap (p b)) :
    (g.extend k d p s old).Valid (k+1) := by
  constructor
  · simpa [extend] using ok.start
  · intro i hi b
    by_cases last : i=k
    · subst i
      simp [extend,show p b≠k+1 by have := old b; omega,fit]
    · have prev := g.prior i b
      simpa [extend,last,show g.parent (i+1) b≠k+1 by omega] using ok.fits i (by omega) b
  · intro i hi
    by_cases last : i=k
    · subst i
      simp [extend,show p false≠k+1 by have := old false; omega,
        show p true≠k+1 by have := old true; omega]
    · have pa := g.prior i false
      have pb := g.prior i true
      simpa [extend,last,show g.parent (i+1) false≠k+1 by omega,
        show g.parent (i+1) true≠k+1 by omega] using ok.step i (by omega)

private theorem spent_extend (old : ∀ b, p b≤k) (hi : i≤k+1) :
    spend (g.extend k d p s old).cap i=spend g.cap i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [spend]
    rw [ih (by omega)]
    simp [extend,show i≠k+1 by omega]

theorem of_runs (c : CircuitRuns rows cost) :
    ∃ (k : Nat) (g : Layout), g.Valid k ∧ rows.length=k+1 ∧ spend g.cap (k+1)+k=cost ∧
      ∀ z∈rows, ∃ i≤k, (g.poly i).eval 2=z.base ∧ g.cap i=z.doubles := by
  induction c with
  | start d =>
    let g : Layout := ⟨fun _ => d,fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ _ => Nat.zero_le _⟩
    exact ⟨0,g,⟨rfl,by simp,by simp⟩,rfl,by simp [g,spend],by simp [g]⟩
  | @add rows cost a b d prev ha hb ih =>
    obtain ⟨k,g,ok,len,spent,vals⟩ := ih
    have read (x : Nat) (avail : Available rows x) :
        ∃ i≤k, ∃ s≤g.cap i, (X^s*g.poly i).eval 2=x := by
      obtain ⟨z,mz,s,cap,eq⟩ := avail
      obtain ⟨i,hi,ev,cp⟩ := vals _ mz
      exact ⟨i,hi,s,by omega,by simpa only [eval_mul,eval_X_pow,ev,Row.atShift] using eq⟩
    obtain ⟨u,hu,l,hl,left⟩ := read a ha
    obtain ⟨v,hv,t,ht,right⟩ := read b hb
    let p : Bool → Nat := fun b => if b then v else u
    let s : Bool → Nat := fun b => if b then t else l
    have old : ∀ b, p b≤k := by intro b; cases b <;> assumption
    have fit : ∀ b, s b≤g.cap (p b) := by intro b; cases b <;> assumption
    let layout := g.extend k d p s old
    refine ⟨k+1,layout,g.valid_extend ok old fit,by simp [len],?_,?_⟩
    · change spend layout.cap (k+1)+layout.cap (k+1)+(k+1)=cost+1+d
      rw [g.spent_extend old (Nat.le_refl _)]
      simp [layout,extend]; omega
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|mz
      · refine ⟨k+1,le_rfl,?_,by simp [layout,extend]⟩
        change (layout.poly (k+1)).eval 2=a+b
        simpa only [layout,extend,if_pos rfl,p,s,Bool.false_eq_true,if_false,if_true,eval_add]
          using congrArg₂ (·+·) left right
      · obtain ⟨i,le,ev,cp⟩ := vals _ mz
        exact ⟨i,by omega,by simpa [layout,extend,show i≠k+1 by omega] using ev,
          by simpa [layout,extend,show i≠k+1 by omega] using cp⟩

theorem of_steps (hn : 0<n) (trace : OddSeed.Steps (M n) xs j) :
    ∃ (g : Layout) (i : Nat), g.Valid j ∧ i≤j ∧ (g.poly i).eval 2=M n ∧
      spend g.cap (j+1)+j=xs.length := by
  obtain ⟨rows,c,len,available,_⟩ := trace.rows
  obtain ⟨k,g,ok,size,cost,reads⟩ := of_runs c
  obtain ⟨z,mz,s,_,ev⟩ := (available _).mpr List.mem_cons_self
  obtain ⟨i,hi,pi,_⟩ := reads _ mz
  have eq : k=j := by omega
  subst k
  change 2^s*z.base=M n at ev
  cases s with
  | zero => exact ⟨g,i,ok,hi,pi.trans (by simpa using ev),cost⟩
  | succ s =>
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Nat.pow_succ,Nat.mul_right_comm] at ev
    simp only [M,Nat.pow_succ] at ev
    have := Nat.two_pow_pos a
    omega

/-- Every ordinary trace for M(501203) of length at most 501224 admits
a formal expansion with at least 501208 terms, regardless of its join count. -/
theorem ordinary_501203 (trace : OddSeed.Steps (M 501203) xs j) (cap : xs.length≤501224) :
    ∃ ps, Formal j ps ∧ ∃ p∈ps, p.eval 2=M 501203 ∧ 501208≤p.eval 1 := by
  obtain ⟨g,i,ok,hi,value,cost⟩ := of_steps (by decide : 0<501203) trace
  obtain ⟨ps,pg,mem⟩ := g.formal ok (Nat.le_refl j)
  have cmp := spent_mono g.cap (show i≤j+1 by omega)
  exact ⟨ps,pg,g.poly i,mem _ hi,value,g.factor501203_mass ok hi (by omega) value⟩

/-- For every exponent at least 512 with at least three set bits, an
ordinary chain attaining the population lower bound needs at least
four unit carries in the expansion of its output. -/
theorem ordinary_population_minimum (wide : 512≤n) (bits : 3≤wt n)
    (trace : OddSeed.Steps (M n) xs j) (cap : xs.length≤n+n.log2) :
    ∃ ps, Formal j ps ∧ ∃ p∈ps, p.eval 2=M n ∧ n+4≤p.eval 1 := by
  have hn : 0<n := by omega
  have log : 9≤n.log2 := (Nat.le_log2 (Nat.ne_of_gt hn)).2 wide
  obtain ⟨g,i,ok,hi,value,cost⟩ := of_steps hn trace
  obtain ⟨ps,pg,mem⟩ := g.formal ok (Nat.le_refl j)
  have cmp := spent_mono g.cap (show i≤j+1 by omega)
  have joins := ordinary_joins hn bits trace
  exact ⟨ps,pg,g.poly i,mem _ hi,value,
    g.population_minimum_carries ok hi log joins (by omega) hi value⟩

private theorem ones_add (a b : Nat) : ones (a+b)=X^b*ones a+ones b := by
  induction b with
  | zero => simp [ones]
  | succ b ih =>
    rw [Nat.add_succ,ones,ih,ones,pow_succ]
    ring

/-- Each exponent in a star chain has a row consisting of a block of ones.
Its last row can be reserved for a subsequent consumer at any capacity. -/
theorem of_star (s : Star n xs) (lastCap : Nat) :
    ∃ g : Layout, g.Valid xs.length ∧ g.poly xs.length=ones n ∧
      spend g.cap xs.length+1=n ∧ g.cap xs.length=lastCap ∧
      ∀ w∈n::xs, ∃ i≤xs.length, g.poly i=ones w := by
  induction s generalizing lastCap with
  | one =>
    let g : Layout := ⟨fun _ => lastCap,fun _ _ => 0,fun _ _ => 0,fun _ => 1,fun _ _ => Nat.zero_le _⟩
    exact ⟨g,⟨rfl,by simp,by simp⟩,by simp [g,ones],rfl,rfl,by simp [g,ones]⟩
  | @add t xs b prev hb _ ih =>
    obtain ⟨g,ok,head,spent,cap,entries⟩ := ih b
    obtain ⟨v,hv,entry⟩ := entries _ hb
    let k := xs.length
    let p := fun b' : Bool => if b' then v else k
    let shift := fun b' : Bool => if b' then 0 else b
    have old : ∀ b', p b'≤k := by intro b'; cases b' <;> simp [p,k,hv]
    have fit : ∀ b', shift b'≤g.cap (p b') := by intro b'; cases b' <;> simp [shift,p,k,cap]
    let h := g.extend k lastCap p shift old
    have final : h.poly (k+1)=ones (t+b) := by
      simp [h,extend,p,shift,k,head,entry,ones_add]
    refine ⟨h,g.valid_extend ok old fit,final,?_,by simp [h,extend,k],?_⟩
    · change spend h.cap (k+1)+1=t+b
      rw [g.spent_extend old le_rfl,spend]
      change spend g.cap xs.length+g.cap xs.length+1=t+b
      omega
    · intro w hw
      rcases List.mem_cons.mp hw with rfl|mem
      · exact ⟨k+1,le_rfl,final⟩
      · obtain ⟨i,hi,val⟩ := entries _ mem
        exact ⟨i,Nat.le_succ_of_le hi,by simpa [h,extend,k,show i≠xs.length+1 by omega] using val⟩

/-- A layout of the indicated cost can be executed as an ordinary
addition chain. Each doubling in a row is paid for once. -/
theorem realize (ok : g.Valid r) :
    ∃ xs, Chain ((g.poly r).eval 2) xs ∧ xs.length≤r+spend g.cap r := by
  let a : ShiftGraph.Assembly r := {
    value := fun i => (g.poly i).eval 2
    parent := g.parent
    label := g.shift
    one := by simp [ok.start]
    previous := by
      intro i pos bound b
      cases i with
      | zero => omega
      | succ k => exact Nat.lt_succ_of_le (g.prior k b)
    sum := by
      intro i pos bound
      cases i with
      | zero => omega
      | succ k => simp only [ok.step k (by omega),eval_add,eval_mul,eval_X_pow] }
  apply a.realize (fun _ => 0) g.cap rfl rfl
  intro i pos bound b
  cases i with
  | zero => omega
  | succ k => simpa [a,ShiftGraph.Fits,ShiftGraph.Assembly.edge] using ok.fits k (by omega) b

/-- The paid polynomial layout is a complete certificate for any length
bound on an ordinary Mersenne chain. The auxiliary polynomial records
the number of binary carries out of each column. -/
theorem chain_iff_layout (pos : 0<n) :
    (∃ xs, Chain (M n) xs ∧ xs.length≤L) ↔
    ∃ (h : Layout) (j : Nat) (q : ℕ[X]), h.Valid j ∧
      h.poly j+X*q=ones n+2*q ∧ j+spend h.cap j≤L := by
  constructor
  · rintro ⟨xs,c,len⟩
    obtain ⟨k,steps⟩ := OddSeed.counted c
    obtain ⟨h,j,valid,early,value,cost⟩ := of_steps pos steps
    obtain ⟨q,eq⟩ := (carry_normal_form _ _).mp value
    have cmp := spent_mono h.cap (show j≤k+1 by omega)
    exact ⟨h,j,q,⟨valid.start,fun i hi => valid.fits i (hi.trans_le early),
      fun i hi => valid.step i (hi.trans_le early)⟩,eq,by omega⟩
  · rintro ⟨h,j,q,valid,eq,cost⟩
    obtain ⟨xs,c,len⟩ := h.realize valid
    rw [(carry_normal_form _ _).mpr ⟨q,eq⟩] at c
    exact ⟨xs,c,len.trans cost⟩

theorem scholz_iff_layout (pos : 0<n) : ScholzAt n ↔
    ∀ xs, Chain n xs → ∃ (h : Layout) (j : Nat) (q : ℕ[X]), h.Valid j ∧
      h.poly j+X*q=ones n+2*q ∧ j+spend h.cap j≤n-1+xs.length :=
  forall_congr' fun _ => imp_congr_right fun _ => chain_iff_layout pos

/-- The bit population lost to carries at one addition, counted before
later rows reuse the result. Shifting an operand preserves its weight. -/
noncomputable def gateCarries (g : Layout) : Nat → Nat
  | 0 => 0
  | i+1 => wt ((g.poly (g.parent (i+1) false)).eval 2) +
      wt ((g.poly (g.parent (i+1) true)).eval 2) - wt ((g.poly (i+1)).eval 2)

private theorem carry_sum_pad (h : i≤k) :
    ∑ v ∈ Finset.range (k+1), g.gateCarries v*g.paths v i =
    ∑ v ∈ Finset.range (i+1), g.gateCarries v*g.paths v i := by
  induction k with
  | zero =>
    obtain rfl : i=0 := by omega
    rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le h with rfl|lt
    · rfl
    · rw [Finset.sum_range_succ,g.paths_before (k+1) i lt,Nat.mul_zero,Nat.add_zero,ih (by omega)]

/-- Every local carry is counted once for each use on a path to the
output. This accounts for all expanded carries, including propagation
across several bits in a single addition. -/
theorem carry_accounting (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) :
    wt ((g.poly i).eval 2) + ∑ v ∈ Finset.range (i+1), g.gateCarries v*g.paths v i = g.mass i := by
  cases i with
  | zero => simp [gateCarries,mass,ok.start,show wt 1=1 by decide +kernel]
  | succ i =>
    let a := g.parent (i+1) false
    let b := g.parent (i+1) true
    have pa : a≤i := g.prior i false
    have pb : b≤i := g.prior i true
    have left := g.carry_accounting ok a (by omega)
    have right := g.carry_accounting ok b (by omega)
    rw [←g.carry_sum_pad pa] at left
    rw [←g.carry_sum_pad pb] at right
    have each (v : Nat) (hv : v∈Finset.range (i+1)) :
        g.gateCarries v*g.paths v (i+1)=g.gateCarries v*g.paths v a+g.gateCarries v*g.paths v b := by
      have := Finset.mem_range.mp hv
      rw [g.paths_succ (by omega : v≠i+1),Nat.mul_add]
    rw [Finset.sum_range_succ,g.paths_self,Nat.mul_one,Finset.sum_congr rfl each,Finset.sum_add_distrib,
      g.mass_succ ok (by omega)]
    have loss := weight_add_le
      (2^(g.shift (i+1) false)*(g.poly a).eval 2) (2^(g.shift (i+1) true)*(g.poly b).eval 2)
    simp only [digitValue_weight_shift] at loss
    have val := congrArg (eval 2) (ok.step i (by omega))
    simp only [eval_add,eval_mul,eval_X_pow] at val
    rw [←val] at loss
    rw [show g.gateCarries (i+1)=wt ((g.poly a).eval 2)+wt ((g.poly b).eval 2)-wt ((g.poly (i+1)).eval 2) from rfl]
    dsimp only [a,b] at *
    omega
termination_by i
decreasing_by all_goals have := g.prior i false; have := g.prior i true; omega

private theorem evaluate (pg : Formal j ps) : Program j (ps.map (eval 2)) := by
  induction pg with
  | start => simpa using Program.start
  | join s t _ ha hb ih =>
    simpa using ih.join s t (List.mem_map_of_mem (f:=eval 2) ha) (List.mem_map_of_mem (f:=eval 2) hb)

/-- For a three-bit exponent of at least 512, the ordinary cost of a
layout with at most three expanded unit carries has an exact minimum.
The upper witness has no carries at all. -/
theorem three_bits_few_carries (wide : 512≤n) (bits : wt n=3) :
    (∃ (h : Layout) (j : Nat), h.Valid j ∧ h.poly j=ones n ∧ j+spend h.cap j=n+n.log2+1) ∧
    ∀ (h : Layout) (j : Nat), h.Valid j → (h.poly j).eval 2=M n → h.mass j≤n+3 →
      n+n.log2+1≤j+spend h.cap j := by
  have pos : 0<n := by omega
  obtain ⟨xs,s,len⟩ := Sparse.binary_star n pos
  obtain ⟨h,ok,head,cost,_,_⟩ := of_star s 0
  refine ⟨⟨h,xs.length,ok,head,by omega⟩,?_⟩
  intro h j valid value small
  obtain ⟨ps,pg,mem⟩ := h.formal valid le_rfl
  have hit := List.mem_map_of_mem (f:=eval 2) (mem j le_rfl)
  rw [value] at hit
  have joins := lower_of_three_bits pos (by omega) (evaluate pg) hit
  by_contra low
  have log : 9≤n.log2 := (Nat.le_log2 (Nat.ne_of_gt pos)).2 wide
  have := h.population_minimum_carries valid le_rfl log joins (by omega) le_rfl value
  omega

/-- Clift's illustrated 99-path graph uses the star chain through 48
and 51. Its path polynomial has exactly one term in each position 0–98.
The 98 doublings and eight joins give the Scholz bound of 106. -/
theorem clift_99 :
    Shortest 99 8 ∧ ScholzAt 99 ∧
    ∃ h : Layout, h.Valid 8 ∧ h.poly 8=ones 99 ∧ spend h.cap 8=98 := by
  let xs := [51,48,24,12,6,3,2,1]
  have s : Star 99 xs := checkStar_sound (by decide +kernel)
  have len : xs.length=8 := rfl
  have chain : Chain 99 xs := checkChain_sound (by decide +kernel)
  have shortest : Shortest 99 8 := by
    refine ⟨⟨xs,chain,len⟩,?_⟩
    intro ys c
    have pop := c.population_bound
    rw [show wt 99=4 by decide +kernel,show Nat.log2 99=6 by decide +kernel] at pop
    by_contra small
    have bound := Nat.pow_le_pow_right (by decide : 0<2) (show ys.length-6≤1 by omega)
    omega
  obtain ⟨h,ok,head,cost,_,_⟩ := of_star s 0
  exact ⟨shortest,scholz_of_optimal_hansen s.hansen (len.symm ▸ shortest),
    h,ok,head,by rw [len] at cost; omega⟩

end Layout

end Scholz.FreeShift

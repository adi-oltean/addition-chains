import ScholzGap
import Mathlib.Data.Nat.Factorization.Basic
import ScholzPrimeLayout

namespace Scholz.Gap.Filter

open Polynomial FreeShift

open ShiftGraph (spend)

private def keep (g : Layout) (B n : Nat) (b : Bool) : Bool :=
  decide (spend g.cap n≤spend g.cap (g.parent n b)+g.shift n b+B)

private noncomputable def edge (keep : Bool) (s : Nat) (full : ℕ[X]) (z : ℕ[X]×ℕ[X]) :
    ℕ[X]×ℕ[X] :=
  if keep then (X^s*z.1,X^s*z.2) else (0,X^s*full)

private noncomputable def parts (g : Layout) (B : Nat) : Nat → ℕ[X]×ℕ[X]
  | 0 => (1,0)
  | i+1 =>
    let side := fun b => edge (keep g B (i+1) b) (g.shift (i+1) b) (g.poly (g.parent (i+1) b))
      (parts g B (g.parent (i+1) b))
    side false+side true
termination_by i => i
decreasing_by all_goals have := g.prior i b; omega

private theorem shifted_term (p : ℕ[X]) (h : 0<(X^s*p).coeff d) :
    ∃ e, d=e+s ∧ 0<p.coeff e := by
  rw [coeff_X_pow_mul'] at h
  split at h
  · exact ⟨d-s,by omega,h⟩
  · omega

private structure Spec (p : ℕ[X]) (z : ℕ[X]×ℕ[X]) (D A B : Nat) : Prop where
  total : z.1+z.2=p
  kept : ∀ d, 0<z.1.coeff d → D≤d+A
  lost : ∀ d, 0<z.2.coeff d → d+B<D

private theorem edge_spec {C : Nat} (prev : Spec p z D A B) (cap : D+s≤N)
    (deg : p.natDegree≤D) (room : A+B≤C) :
    Spec (X^s*p) (edge (decide (N≤D+s+B)) s p z) N C B := by
  by_cases ok : N≤D+s+B
  · simp only [ok,decide_true,edge,if_true]
    refine ⟨by simp [←mul_add,prev.total],?_,?_⟩
    · intro d h
      obtain ⟨e,rfl,hit⟩ := shifted_term _ h
      have := prev.kept _ hit
      omega
    · intro d h
      obtain ⟨e,rfl,hit⟩ := shifted_term _ h
      have := prev.lost _ hit
      omega
  · simp only [ok,decide_false,edge,Bool.false_eq_true,if_false]
    refine ⟨by simp,by simp,?_⟩
    intro d h
    obtain ⟨e,rfl,hit⟩ := shifted_term _ h
    have bound : e≤p.natDegree := le_natDegree_of_ne_zero (Nat.ne_of_gt hit)
    omega

private theorem add_spec (a : Spec p z D A B) (b : Spec q w D A B) :
    Spec (p+q) (z+w) D A B := by
  refine ⟨by rw [←a.total,←b.total]; change z.1+w.1+(z.2+w.2)=_; ac_rfl,?_,?_⟩
  · intro d h
    simp only [Prod.fst_add,coeff_add] at h
    rcases (show 0<z.1.coeff d ∨ 0<w.1.coeff d by omega) with h|h
    · exact a.kept _ h
    · exact b.kept _ h
  · intro d h
    simp only [Prod.snd_add,coeff_add] at h
    rcases (show 0<z.2.coeff d ∨ 0<w.2.coeff d by omega) with h|h
    · exact a.lost _ h
    · exact b.lost _ h

private theorem parts_spec (g : Layout) (ok : g.Valid r) (hi : i≤r) :
    Spec (g.poly i) (parts g B i) (spend g.cap i) (i*B) B := by
  cases i with
  | zero =>
    simp only [parts,ok.start,spend,Nat.zero_mul]
    exact ⟨by simp,by simp,by simp⟩
  | succ i =>
    have side (b : Bool) :=
      let p := g.parent (i+1) b
      have prior : p≤i := g.prior _ _
      have prev := parts_spec (B:=B) g ok (prior.trans (by omega))
      have avail := Dyadic.mono_spend g.cap (Nat.succ_le_succ prior)
      have fit := ok.fits i (by omega) b
      have cap : spend g.cap p+g.shift (i+1) b≤spend g.cap (i+1) :=
        (Nat.add_le_add_left fit _).trans avail
      edge_spec prev cap (g.degree_budget ok p (by omega))
        (show p*B+B≤(i+1)*B by rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right B prior) _)
    rw [parts,ok.step i (by omega)]
    exact add_spec (side false) (side true)
termination_by i
decreasing_by all_goals have := g.prior i b; omega

/-- A sufficient gap width depending only on the two blocks and the excess budget. -/
def threshold (u v L : Nat) :=
  let J := Dyadic.joinLimit u L
  let d := borrowSpan u L
  max (d-1) (J*(L+d)+v.log2)+1

private theorem shift_spec (z : Spec p w D A B) (s : Nat) :
    Spec (X^s*p) (X^s*w.1,X^s*w.2) (D+s) A B := by
  refine ⟨by simp [←mul_add,z.total],?_,?_⟩
  · intro d h
    obtain ⟨e,rfl,hit⟩ := shifted_term _ h
    have := z.kept _ hit
    omega
  · intro d h
    obtain ⟨e,rfl,hit⟩ := shifted_term _ h
    have := z.lost _ hit
    omega

private theorem divisible_eval (p : ℕ[X]) (support : ∀ d, 0<p.coeff d → t≤d) :
    2^t∣p.eval 2 := by
  rw [eval_eq_sum_range]
  apply Finset.dvd_sum
  intro d _
  by_cases pos : 0<p.coeff d
  · exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (support _ pos)) _
  · simp [show p.coeff d=0 by omega]

private theorem trace_high_chain (pg : Projection.Trace n e vs) (hit : (h,w)∈vs)
    (hp : 0<h) (wp : 0<w) : ∃ xs, Chain h xs ∧ xs.length<n := by
  have ne : e≠0 := fun eq => wp.ne' (pg.pristine eq _ hit).1
  obtain ⟨t,us,c,len,read⟩ := pg.realize
  obtain ⟨ys,r,seg⟩ := c.cut ((read _ hit).resolve_left hp.ne')
  exact ⟨_,seg.start_chain,by have := seg.length; omega⟩

private theorem recover (spec : Spec p z D A (L+(borrowSpan u L-1)))
    (hu : 0<u) (hv : 0<v) (value : p.eval 2=2^(j+k)*u+2^j*v)
    (mass : p.eval 1≤2^i) (room : D+i≤j+k+L) (reach : j+k≤D+i)
    (wide : A+i+v.log2+1≤k) (enough : borrowSpan u L≤k)
    (pg : Projection.Trace n e vs) (hit : (z.1.eval 2,z.2.eval 2)∈vs) (cost : n≤j+k+L) :
    z.1.eval 2=2^(j+k)*u ∧ z.2.eval 2=2^j*v := by
  let d := borrowSpan u L
  let T := j+(v.log2+1)
  have upper := ((Nat.log2_eq_iff hv.ne').mp (rfl : v.log2=v.log2)).2
  have smallV : 2^j*v<2^T := by
    dsimp only [T]; rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_left upper (Nat.two_pow_pos j)
  have div := divisible_eval z.1 (t:=T) (fun b hb => by have := spec.kept _ hb; dsimp [T]; omega)
  have val := (congrArg (Polynomial.eval 2) spec.total).trans value
  simp only [eval_add] at val
  apply recover_by_population hu (Nat.mul_pos (Nat.two_pow_pos j) hv) smallV div (by dsimp [T]; omega) val (trace_high_chain pg hit)
    cost d le_rfl (by dsimp only [d]; omega)
  by_cases zero : z.2=0
  · simp [zero]
  have nz := leadingCoeff_ne_zero.mpr zero
  change z.2.coeff z.2.natDegree≠0 at nz
  have degree := spec.lost _ (Nat.pos_of_ne_zero nz)
  have all := congrArg (Polynomial.eval 1) spec.total
  simp only [eval_add] at all
  have bound := (eval_bound z.2 (le_refl _)).trans
    (Nat.mul_le_mul_right _ (show z.2.eval 1≤2^i by omega))
  rw [←Nat.pow_add] at bound
  have dp : 0<d := le_max_left 1 _
  exact bound.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [d] at *; omega))

private theorem project_trace (g : Layout) (ok : g.Valid i) (count : i≤Dyadic.joinLimit u L)
    (hu : 0<u) (hv : 0<v) (value : 2^s*(g.poly i).eval 2=2^(j+k)*u+2^j*v)
    (room : i+spend g.cap i+s≤j+k+L) (late : threshold u v L≤k) :
    ∃ e vs, Projection.Trace (i+spend g.cap i+s) e vs ∧ (2^(j+k)*u,2^j*v)∈vs := by
  let J := Dyadic.joinLimit u L
  let d := borrowSpan u L
  have dp : 0<d := le_max_left 1 _
  let B := L+(d-1)
  let z := parts g B
  have spec := shift_spec (parts_spec (B:=B) g ok le_rfl) s
  have ev : (X^s*g.poly i).eval 2=2^(j+k)*u+2^j*v := by simpa using value
  have mass : (X^s*g.poly i).eval 1≤2^i := by
    simpa [Layout.mass] using Dyadic.mass_bound g ok le_rfl
  have reach : j+k≤spend g.cap i+s+i := by
    obtain ⟨xs,c,len⟩ := g.realize ok
    have upper := Nat.mul_le_mul_left (2^s) c.growth
    rw [value,←Nat.pow_add] at upper
    have lower : 2^(j+k)≤2^(j+k)*u := by simpa using Nat.mul_le_mul_left (2^(j+k)) hu
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^(j+k)≤2^(s+xs.length) by omega)
    omega
  change max (d-1) (J*(L+d)+v.log2)+1≤k at late
  rw [show L+d=B+1 by dsimp [B]; omega] at late
  have wide : i*B+i+v.log2+1≤k := by
    rw [Nat.mul_add,Nat.mul_one] at late
    change i≤J at count
    have := Nat.mul_le_mul_right B count
    omega
  let vals := fun n => ((z n).1.eval 2,(z n).2.eval 2)
  have total (n) (hn : n≤i) : (g.poly n).eval 2=(z n).1.eval 2+(z n).2.eval 2 := by
    rw [←(parts_spec (B:=B) g ok hn).total,eval_add]
  have step (n) (hn : n<i) :
      let arg := fun b => Projection.scale (g.shift (n+1) b) (vals (g.parent (n+1) b))
      Projection.RowStep (arg false) (arg true) (vals (n+1)) := by
    have evalRow := total (n+1) hn
    rw [ok.step n hn,eval_add,eval_mul,eval_mul,eval_X_pow,eval_X_pow,
      total _ ((g.prior n false).trans hn.le),total _ ((g.prior n true).trans hn.le)] at evalRow
    dsimp only [Projection.RowStep]
    cases a : keep g B (n+1) false <;> cases b : keep g B (n+1) true
    all_goals first
      | left; ext <;> simp [vals,Projection.scale,z,parts,edge,a,b] <;> done
      | right; constructor
        · simp [vals,Projection.scale,z,parts,edge,a,b]
        · simpa only [vals,Projection.scale,Nat.mul_add,Nat.add_assoc] using evalRow.symm
  obtain ⟨e,vs,pg,hit⟩ := Projection.of_layout g ok vals (by simp [vals,z,parts]) step s
  have pair : ((X^s*(z i).1).eval 2,(X^s*(z i).2).eval 2)∈vs := by
    simpa only [eval_mul,eval_X_pow,Projection.scale,vals] using hit
  obtain ⟨high,low⟩ := recover spec hu hv ev mass (by omega) reach wide (show d≤k by omega) pg pair room
  change (X^s*(z i).1).eval 2=_ at high
  change (X^s*(z i).2).eval 2=_ at low
  simp only [eval_mul,eval_X_pow] at high low
  exact ⟨e,vs,pg,by simpa only [Projection.scale,vals,high,low] using hit⟩

/-- The two output coordinates of the ordinary program are exactly the
high and low blocks of the exponent. -/
theorem separated_trace (hu : 0<u) (hv : 0<v) (c : Chain (2^j*(2^k*u+v)) xs)
    (cheap : xs.length≤j+k+L) (late : threshold u v L≤k) :
    ∃ n e vs, n≤xs.length ∧ Projection.Trace n e vs ∧ (2^(j+k)*u,2^j*v)∈vs := by
  have form : 2^j*(2^k*u+v)=2^(j+k)*u+2^j*v := by simp [Nat.mul_add,Nat.pow_add,Nat.mul_assoc]
  obtain ⟨t,steps⟩ := OddSeed.counted c
  have bound := Dyadic.joins_le_limit_of_lower (k:=j+k) hu steps (by rw [form]; omega) cheap
  obtain ⟨rows,runs,size,available,_⟩ := steps.rows
  obtain ⟨row,mem,s,hs,read⟩ := (available _).mpr List.mem_cons_self
  obtain ⟨z,g,ok,rl,cost,vals⟩ := Layout.of_runs runs
  obtain ⟨i,early,ev,cap⟩ := vals _ mem
  have value : 2^s*(g.poly i).eval 2=2^(j+k)*u+2^j*v := by rw [ev,←form]; exact read
  have spendBound := Dyadic.mono_spend g.cap (Nat.succ_le_succ early)
  change spend g.cap i+g.cap i≤spend g.cap (z+1) at spendBound
  have room : i+spend g.cap i+s≤xs.length := by omega
  have valid : g.Valid i := ⟨ok.start,fun n hn => ok.fits n (hn.trans_le early),fun n hn => ok.step n (hn.trans_le early)⟩
  obtain ⟨e,vs,pg,hit⟩ := project_trace g valid (show i≤Dyadic.joinLimit u L by omega)
    hu hv value (room.trans cheap) late
  exact ⟨_,_,_,room,pg,hit⟩

/-- Delete the low block in its entirety, even when both blocks are shifted
by an arbitrary common amount. The separation hypothesis is independent of j. -/
theorem delete_scaled_low_block (hu : 0<u) (hv : 0<v) (c : Chain (2^j*(2^k*u+v)) xs)
    (cheap : xs.length≤j+k+L) (late : threshold u v L≤k) :
    ∃ ys, Chain (2^(j+k)*u) ys ∧ ys.length+1≤xs.length := by
  obtain ⟨n,e,vs,room,pg,hit⟩ := separated_trace hu hv c cheap late
  obtain ⟨ys,cy,len⟩ := trace_high_chain pg hit (Nat.mul_pos (Nat.two_pow_pos _) hu)
    (Nat.mul_pos (Nat.two_pow_pos _) hv)
  exact ⟨ys,cy,by omega⟩

end Scholz.Gap.Filter

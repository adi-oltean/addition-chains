import ScholzDyadic
import ScholzTightCarry
import ScholzTranspose
import Mathlib.Data.Nat.Prime.Basic

namespace Scholz.Gap

open Polynomial FreeShift

open ShiftGraph (spend)

theorem eval_bound (p : ℕ[X]) (deg : p.natDegree≤b) :
    p.eval 2≤p.eval 1*2^b := by
  rw [eval_eq_sum_range 2,eval_eq_sum_range 1,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro d hd
  have lt := Finset.mem_range.mp hd
  simpa only [one_pow,Nat.mul_one] using Nat.mul_le_mul_left (p.coeff d)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : d≤b))

/-- If the low summand exceeds the prescribed suffix by at most 2^b, the
high summand borrows through a block of d bits. -/
private theorem borrow_weight (hu : 0<u) (sum : h+w=2^(b+d)*u+v)
    (vp : 0<v) (over : v<w) (small : w≤2^b) :
    digitValue 1 (u-1)+d<digitValue 1 h := by
  let r := 2^b+v-w
  have rp : r<2^b := by dsimp [r]; omega
  have pos := Nat.mul_pos (Nat.two_pow_pos d) hu
  have sub := congrArg (2^b*·) (show 2^d*u-1+1=2^d*u by omega)
  simp only [Nat.mul_add,Nat.mul_one] at sub
  rw [Nat.pow_add,Nat.mul_assoc] at sum
  have form : h=2^b*(2^d*u-1)+r := by dsimp [r]; omega
  rw [form,digitValue_join _ _ _ (shifted_disjoint _ rp),digitValue_weight_shift]
  have us := congrArg (2^d*·) (show u-1+1=u by omega)
  simp only [Nat.mul_add,Nat.mul_one] at us
  have ones : M d<2^d := by unfold M; have := Nat.two_pow_pos d; omega
  have form' : 2^d*u-1=2^d*(u-1)+M d := by unfold M; omega
  rw [form',digitValue_join _ _ _ (shifted_disjoint _ ones),digitValue_weight_shift,weight_mersenne]
  have := weight_pos (show 0<r by dsimp [r]; omega)
  omega

/-- Number of consecutive ones below a borrowed leading block sufficient
to exceed the population budget, counting the unchanged bits of u-1. -/
def borrowSpan (u L : Nat) := max 1 (2^(L-Nat.clog 2 u)-digitValue 1 (u-1))

/-- A drop in the high summand is impossible when it would create more
borrowed one-bits than its projected chain can supply. -/
theorem recover_by_population (hu : 0<u) (vp : 0<v) (hv : v<2^T) (div : 2^T∣h) (align : T≤k)
    (sum : h+w=2^k*u+v) (project : 0<h → 0<w → ∃ xs, Chain h xs ∧ xs.length<n)
    (room : n≤k+L)
    (d : Nat) (many : borrowSpan u L≤d) (fits : d≤k) (small : w≤2^(k-d)) :
    h=2^k*u ∧ w=v := by
  have period : 2^T∣2^k*u := dvd_mul_of_dvd_left (pow_dvd_pow _ align) _
  have mod := congrArg (· % (2^T)) sum
  simp only [Nat.add_mod h w,Nat.add_mod (2^k*u) v,Nat.mod_eq_zero_of_dvd div,
    Nat.mod_eq_zero_of_dvd period,Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hv] at mod
  have lo := mod ▸ Nat.mod_le w (2^T)
  suffices w≤v by omega
  by_contra! over
  have dk : 0<d := (le_max_left 1 _).trans many
  have half : 2*2^(k-d)≤2^k*u := by
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show k-d+1≤k by omega)
    rw [Nat.pow_succ'] at pow
    exact pow.trans (by simpa using Nat.mul_le_mul_left (2^k) hu)
  have hp : 0<h := by have := Nat.two_pow_pos (k-d); omega
  obtain ⟨xs,c,len⟩ := project hp (by omega)
  have log : k+Nat.clog 2 u≤h.log2+1 := by
    by_cases unit : u=1
    · subst u
      have pows : 2^k≤2*h := by simp only [Nat.mul_one] at sum half; omega
      have le := (Nat.le_log2 (show 2*h≠0 by omega)).mpr pows
      simpa [Nat.log2_two_mul hp.ne'] using le
    · have up : 0<u-1 := by omega
      have upper := ((Nat.log2_eq_iff up.ne').mp (rfl : (u-1).log2=(u-1).log2)).2
      have ceil := (Nat.clog_le_iff_le_pow (b:=2) (x:=u) (by decide)).mpr
        (show u≤2^((u-1).log2+1) by omega)
      have decomp := congrArg (2^k*·) (show u-1+1=u by omega)
      simp only [Nat.mul_add,Nat.mul_one] at decomp
      have sz := Nat.pow_le_pow_right (by decide : 0<2) (show k-d≤k by omega)
      have le := (Nat.le_log2 hp.ne').mpr (show 2^(k+(u-1).log2)≤h by
        rw [Nat.pow_add]
        exact (Nat.mul_le_mul_left _ (Nat.log2_self_le up.ne')).trans (by omega))
      omega
  have bound := c.population_bound.trans (Nat.pow_le_pow_right (by decide : 0<2)
    (show xs.length-h.log2≤L-Nat.clog 2 u by omega))
  have mass := borrow_weight (b:=k-d) (d:=d) hu (by simpa [Nat.sub_add_cancel fits] using sum) vp over small
  unfold borrowSpan at many
  omega

end Scholz.Gap

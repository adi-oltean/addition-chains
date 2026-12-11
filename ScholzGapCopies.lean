import ScholzGapFilter
import ScholzDyadic

namespace Scholz.Gap.Filter

open Scholz.Dyadic (minLength shortest_minLength)

private theorem shift_upper (hu : 0<u) (k : Nat) :
    minLength (2^k*u)≤k+minLength u := by
  obtain ⟨xs,c,len⟩ := (shortest_minLength hu).1
  obtain ⟨_,_,ct,budget,_,saved⟩ := c.insertRun List.mem_cons_self k
  obtain ⟨ys,_,cut⟩ := ct.cut (saved k le_rfl)
  have := (shortest_minLength (Nat.mul_pos (Nat.two_pow_pos k) hu)).2 ys cut.start_chain
  have := cut.length
  omega

/-- Minimum input length after the doubling costs have stabilized,
normalized by the number of doublings. -/
noncomputable def stableLength (u : Nat) :=
  let h := Dyadic.horizon u (minLength u)
  minLength (2^h*u)-h

theorem length_at_stable_shift (hu : 0<u) (late : Dyadic.horizon u (minLength u)≤j) :
    minLength (2^j*u)=j+stableLength u := by
  let h := Dyadic.horizon u (minLength u)
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le late
  change j=h+d at hd
  subst j
  induction d with
  | zero =>
    have pos := Nat.mul_pos (Nat.two_pow_pos h) hu
    obtain ⟨xs,c,len⟩ := (shortest_minLength pos).1
    have low := (Nat.le_mul_of_pos_right (2^h) hu).trans c.growth
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp low
    change minLength (2^(h+0)*u)=h+0+(minLength (2^h*u)-h)
    simp only [Nat.add_zero]; omega
  | succ d ih =>
    rw [show h+(d+1)=(h+d)+1 by omega,Dyadic.doubling_length_stable hu (show h≤h+d by omega)]
    have eq := ih (show h≤h+d by omega)
    omega

theorem stable_lower (hu : 0<u) (j : Nat) : j+stableLength u≤minLength (2^j*u) := by
  let h := Dyadic.horizon u (minLength u)
  have late := length_at_stable_shift hu (j:=h+j) (show h≤h+j by omega)
  have cap := shift_upper (Nat.mul_pos (Nat.two_pow_pos j) hu) h
  rw [←Nat.mul_assoc,←Nat.pow_add] at cap
  omega

private theorem copy_upper (hu : 0<u) (j k : Nat) :
    minLength (2^j*(2^k*u+u))≤minLength (2^j*u)+k+1 := by
  have pos := Nat.mul_pos (Nat.two_pow_pos j) hu
  obtain ⟨xs,c,len⟩ := (shortest_minLength pos).1
  obtain ⟨_,_,ct,budget,old,shifts⟩ := c.insertRun List.mem_cons_self k
  obtain ⟨_,_,cu,_,size,_,hit⟩ := ct.insertSum (shifts k le_rfl) (old _ List.mem_cons_self)
  have eq : 2^k*(2^j*u)+2^j*u=2^j*(2^k*u+u) := by ring
  obtain ⟨ys,_,cut⟩ := cu.cut (eq ▸ hit)
  have := (shortest_minLength (Nat.mul_pos (Nat.two_pow_pos j) (by omega : 0<2^k*u+u))).2 _ cut.start_chain
  have := cut.length
  omega

theorem separated_lower (hu : 0<u) (hv : 0<v) (wide : threshold u v H≤k)
    (floor : ∀ j, j+H≤minLength (2^j*u)) (j : Nat) :
    j+(H+(k+1))≤minLength (2^j*(2^k*u+v)) := by
  obtain ⟨xs,c,len⟩ := (shortest_minLength (Nat.mul_pos (Nat.two_pow_pos j)
    (by omega : 0<2^k*u+v))).1
  by_cases cheap : xs.length≤j+k+H
  · obtain ⟨ys,cy,short⟩ := delete_scaled_low_block hu hv c cheap wide
    have low := (floor (j+k)).trans ((shortest_minLength (Nat.mul_pos (Nat.two_pow_pos _) hu)).2 _ cy)
    omega
  · omega

/-- For every outer shift the only possible saving over the ordinary
copy construction comes from the base block's remaining doubling savings. -/
theorem separated_copy_bounds (hu : 0<u) (wide : threshold u u (stableLength u)≤k) :
    j+k+stableLength u+1≤minLength (2^j*(2^k*u+u)) ∧
    minLength (2^j*(2^k*u+u))≤minLength (2^j*u)+k+1 := by
  exact ⟨by have := separated_lower hu hu wide (stable_lower hu) j; omega,copy_upper hu j k⟩

theorem separated_copy_length (hu : 0<u) (wide : threshold u u (stableLength u)≤k)
    (settled : minLength (2^j*u)=j+stableLength u) :
    minLength (2^j*(2^k*u+u))=minLength (2^j*u)+k+1 := by
  obtain ⟨lo,hi⟩ := separated_copy_bounds (j:=j) hu wide
  omega

/-- An output witness within the normalized stable budget retains its
whole saving after copying. Here the base can already have an outer shift. -/
theorem copy_witness (hu : 0<u) (c : Chain (M (2^j*u)) xs) (k : Nat) :
    ∃ ys, Chain (M (2^j*(2^k*u+u))) ys ∧
      ys.length=xs.length+(2^j*(2^k*u+u)-2^j*u)+(k+1) := by
  obtain ⟨ps,powers,len,_⟩ := hansen_powers k
  have plus := (powers.add powers.one_mem (by omega)).mark
  have pos := Nat.mul_pos (Nat.two_pow_pos j) hu
  obtain ⟨ys,cy,size,_,_,_⟩ := hansenLiftFrom pos c plus
  have eq : 2^j*u*(2^k+1)=2^j*(2^k*u+u) := by ring
  rw [eq] at cy size
  exact ⟨ys,cy,by simpa [len] using size⟩

end Scholz.Gap.Filter

import Scholz

namespace Scholz.Milestones

def boundedLeg (g : Nat) (done_ : Nat → List Nat → Bool) :
    Nat → Nat → List Nat → Bool
  | 0 => fun x xs => x==g && done_ x xs
  | k+1 =>
    let next := boundedLeg g done_ k
    let low := (g-1)/2^k+1
    fun x xs => x<g && Tail.climb low (fun y ys => y≤g && next y ys) 1 x xs

theorem bounded_complete (h : Segment x xs g ys k) (pos : 0<g) (yes : done_ g ys=true) :
    boundedLeg g done_ k x xs=true := by
  induction k generalizing x xs with
  | zero => cases h; simpa [boundedLeg] using yes
  | succ k ih =>
    obtain ⟨v,vs,first,last⟩ := Tail.split (d:=1) (k:=k) (by simpa only [Nat.add_comm 1 k] using h)
    have hlt : x<v := by cases first with | step pre _ _ inc => cases pre; exact inc
    have hle : v≤g := last.chain.max_entry _ (last.retain _ List.mem_cons_self)
    have floor : (g-1)/2^k+1≤v := by
      apply Nat.succ_le_of_lt
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr
      have bound := last.growth
      rw [Nat.mul_comm] at bound
      omega
    simp only [boundedLeg,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨Nat.lt_of_lt_of_le hlt hle,Tail.climb_complete first floor (by
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨hle,ih last⟩)⟩

def fastLeg (g k : Nat) (after : Nat → List Nat → Bool) : Nat → List Nat → Bool :=
  if k≤6 then boundedLeg g after k else
    let cut := Tail.full g 5
    let last := boundedLeg g after 6
    Tail.climb cut.floor (fun v vs => cut.test v vs && last v vs) (k-6)

theorem fastLeg_complete (h : Segment x xs g ys k) (pos : 0<g) (yes : after g ys=true) :
    fastLeg g k after x xs=true := by
  unfold fastLeg
  split
  · exact bounded_complete h pos yes
  · rename_i big
    obtain ⟨v,vs,front,back⟩ := Tail.split (d:=k-6) (k:=6) (by simpa [show k-6+6=k by omega] using h)
    obtain ⟨floor,ok⟩ := (Tail.full g 5).complete pos back
    apply Tail.climb_complete front floor
    simp only [Bool.and_eq_true]
    exact ⟨ok,bounded_complete back pos yes⟩

end Scholz.Milestones

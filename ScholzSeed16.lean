import ScholzCopies
import ScholzLegSearch

namespace Scholz.Milestones

private def prefix16 := [13,9,8,4,2,1]

private def gap (a b : Nat) := Nat.clog 2 ((b+a-1)/a)

private theorem gap_le (p : 0<a) (seg : Segment a as b bs k) : gap a b≤k := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul p).mpr
  have := seg.growth
  rw [Nat.succ_mul]
  omega

/-- The three nested loops distribute at most 21 additions over the
legs. Population and growth bounds discard impossible distributions. -/
def three (a b : Nat) := (List.range 22).any fun i =>
  populationLower a≤i && (List.range (22-i)).any fun j =>
    gap a b≤j && (List.range (22-i-j)).any fun k =>
      gap b 65535≤k && fastLeg a i (fastLeg b j (boundedLeg 65535 (fun _ _ => true) k)) 1 []

private theorem three_complete (c : Chain 65535 ys) (short : ys.length≤21)
    (pa : 0<a) (ab : a<b) (bf : b<65535) (ma : a∈65535::ys) (mb : b∈65535::ys) : three a b=true := by
  obtain ⟨bs,k,back⟩ := c.cut mb
  obtain ⟨as,j,mid⟩ := back.start_chain.cut (back.earlier ab ma)
  have len1 := back.length
  have len2 := mid.length
  have endleg := bounded_complete (done_:=fun _ _ => true) back (by decide) rfl
  have pb : 0<b := by omega
  have second := fastLeg_complete (after:=boundedLeg 65535 (fun _ _ => true) k) mid pb (by simpa only [Nat.add_zero] using endleg)
  have first := fastLeg_complete mid.start_chain.full_segment pa second
  simp only [three,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.mem_range]
  exact ⟨as.length,by omega,mid.start_chain.population_lower,j,by omega,gap_le pa mid,k,by omega,gap_le pb back,first⟩

def checkPair (s t : Nat) := three (min (2^s*M 9) (2^t*M 13)) (max (2^s*M 9) (2^t*M 13))

private theorem shiftBounds {s t : Nat} (c : Chain (M 16) ys)
    (h9 : 2^s*M 9∈M 16::ys) (h13 : 2^t*M 13∈M 16::ys) : s≤7 ∧ t≤3 := by
  have h := c.max_entry _ h9
  have i := c.max_entry _ h13
  constructor
  · by_contra! bad
    have := Nat.mul_le_mul_right (M 9) (Nat.pow_le_pow_right (by decide : 0<2) (show 8≤s by omega))
    change 130816≤_ at this
    change _≤65535 at h
    omega
  · by_contra! bad
    have := Nat.mul_le_mul_right (M 13) (Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega))
    change 131056≤_ at this
    change _≤65535 at i
    omega

theorem seed16_check (h : Seed 16 21 [9,13]) :
    (List.range 8).any (fun s => (List.range 4).any (checkPair s))=true := by
  obtain ⟨ys,c,len,mem⟩ := h
  obtain ⟨s,_,h9⟩ := mem 9 (by decide)
  obtain ⟨t,_,h13⟩ := mem 13 (by decide)
  obtain ⟨hs,ht⟩ := shiftBounds c h9 h13
  apply List.any_eq_true.mpr
  refine ⟨s,List.mem_range.mpr (by omega),List.any_eq_true.mpr ⟨t,List.mem_range.mpr (by omega),?_⟩⟩
  have finite : ∀ s : Fin 8, ∀ t : Fin 4,
      0<2^s.val*M 9 ∧ 0<2^t.val*M 13 ∧ 2^s.val*M 9≠2^t.val*M 13 ∧
      2^s.val*M 9<65535 ∧ 2^t.val*M 13<65535 := by decide +kernel
  obtain ⟨p,q,ne,i,j⟩ := finite ⟨s,by omega⟩ ⟨t,by omega⟩
  unfold checkPair
  rcases lt_or_gt_of_ne ne with lt|gt
  · rw [min_eq_left lt.le,max_eq_right lt.le]
    exact three_complete c len p lt j h9 h13
  · rw [min_eq_right gt.le,max_eq_left gt.le]
    exact three_complete c len q gt i h13 h9

private def anyPair := (List.range 8).any (fun s => (List.range 4).any (checkPair s))

set_option maxHeartbeats 5000000 in
private theorem closedPairs : anyPair=false := by decide +native

/-- All 32 shift pairs are excluded by the ordinary-chain search.
A 22-addition witness with both blocks unshifted attains the bound. -/
theorem shifted_minimum_16 : (¬Seed 16 21 [9,13]) ∧ Seed 16 22 [9,13] := by
  constructor
  · intro h
    have accepted : anyPair=true := seed16_check h
    rw [closedPairs] at accepted
    contradiction
  · let ys := [65534,65528,32764,16382,8191,8176,4088,2044,1022,511,510,255,
        240,120,60,30,15,12,6,3,2,1]
    refine ⟨ys,checkChain_sound (by decide +kernel),by decide,?_⟩
    intro w hw
    refine ⟨0,by decide,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl <;> decide +kernel

/-- Requiring both auxiliary exponents still permits a six-addition
input, and each of the two required later entries costs at least one
addition beyond reaching 9. -/
theorem joint_input_minimum :
    (∃ xs, Chain 16 xs ∧ xs.length=6 ∧ 9∈16::xs ∧ 13∈16::xs) ∧
    (∀ xs, Chain 16 xs → 9∈16::xs → 13∈16::xs → 6≤xs.length) := by
  constructor
  · exact ⟨prefix16,checkChain_sound (by decide +kernel),rfl,by decide,by decide⟩
  · intro xs c m9 m13
    obtain ⟨as,k,back⟩ := c.cut m13
    obtain ⟨bs,j,mid⟩ := back.start_chain.cut (back.earlier (by decide : 9<13) m9)
    have four : 4≤bs.length := by
      by_contra! low
      have bound := Nat.pow_le_pow_right (by decide : 0<2) (show bs.length≤3 by omega)
      have := mid.start_chain.growth
      omega
    have hj : 0<j := by by_contra! z; have := mid.growth; simp [show j=0 by omega] at this
    have hk : 0<k := by by_contra! z; have := back.growth; simp [show k=0 by omega] at this
    have := back.length
    have := mid.length
    omega

/-- Two prescribed auxiliary exponents already prevent a uniform
shifted-block lift within the ordinary Scholz–Brauer budget. -/
theorem no_uniform_shifted_lift :
    ¬ (∀ {w : Nat} {xs : List Nat}, Chain w xs → ∀ blocks : List Nat,
      (∀ b ∈ blocks, b ∈ w::xs) → Seed w (w-1+xs.length) blocks) := by
  intro lift
  obtain ⟨xs,c,len,p,q⟩ := joint_input_minimum.1
  have h := lift c [9,13] (by
    intro b hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact p
    · exact q)
  rw [len] at h
  exact shifted_minimum_16.1 h

end Scholz.Milestones

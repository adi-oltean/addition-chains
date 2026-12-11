import ScholzGapFilter
import ScholzIntervalInput
import ScholzStableMersenne

namespace Scholz.Gap.Filter

open Scholz.Dyadic (minLength shortest_minLength)

private theorem shifted_factor (hp : Nat.Prime p) (product : 2^j*p=a*b) :
    (∃ i≤j, a=2^i*p) ∨ (∃ i≤j, b=2^i*p) := by
  have side {x y : Nat} (eq : 2^j*p=x*y) (dvd : p∣x) : ∃ i≤j, x=2^i*p := by
    obtain ⟨d,rfl⟩ := dvd
    have cancel : p*2^j=p*(d*y) := by calc
      _ = 2^j*p := Nat.mul_comm _ _
      _ = _ := eq.trans (Nat.mul_assoc _ _ _)
    have fac := Nat.eq_of_mul_eq_mul_left hp.pos cancel
    obtain ⟨i,le,ei⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show d∣2^j from ⟨y,fac⟩)
    exact ⟨_,le,by rw [ei,Nat.mul_comm]⟩
  have dvd : p∣a*b := product ▸ dvd_mul_left _ _
  rcases hp.dvd_mul.mp dvd with ha|hb
  · exact Or.inl (side product ha)
  · exact Or.inr (side (product.trans (Nat.mul_comm _ _)) hb)

/-- Deletion of a shifted prime block either saves two additions or
retains a possibly smaller shift of the prime in a shorter chain. -/
theorem delete_shifted_prime_block (hu : 0<u) (hp : Nat.Prime p) (small : p≤2^k*u)
    (c : Chain (2^j*(2^k*u+p)) xs) (cheap : xs.length≤j+k+L) (late : threshold u p L≤k) :
    ∃ ys, Chain (2^(j+k)*u) ys ∧ (ys.length+2≤xs.length ∨
      ys.length+1≤xs.length ∧ ∃ i≤j, 2^i*p∈2^(j+k)*u::ys) := by
  obtain ⟨n,e,vs,room,pg,hit⟩ := separated_trace hu hp.pos c cheap late
  let S := fun z => ∃ i≤j, z=2^i*p
  have bounded {z} (ok : S z) : z≤2^(j+k)*u := by
    obtain ⟨i,le,rfl⟩ := ok
    calc
      _ ≤ 2^j*p := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) le)
      _ ≤ 2^j*(2^k*u) := Nat.mul_le_mul_left _ small
      _ = _ := by rw [Nat.pow_add,Nat.mul_assoc]
  obtain ⟨ys,cy,h⟩ := pg.factor_loss hit (Nat.mul_pos (Nat.two_pow_pos j) hp.pos)
    (Nat.mul_pos (Nat.two_pow_pos _) hu) S (by
      intro a b eq
      exact (shifted_factor hp eq).imp (fun z => ⟨z,bounded z⟩) (fun z => ⟨z,bounded z⟩))
  refine ⟨_,cy,h.imp (fun l => l.trans room) ?_⟩
  rintro ⟨l,z,⟨i,le,rfl⟩,mem⟩
  exact ⟨l.trans room,_,le,mem⟩

private theorem checkpoint_71 (le : i≤k) (cy : Chain (2^k*143) ys) (hit : 2^i*71∈2^k*143::ys) :
    k+11≤ys.length := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨pre,j,cut⟩ := cy.cut hit
  have first := IntervalInput.stable_lower (by decide : 0<71)
    (by decide +kernel : IntervalInput.check 71 8=true) cut.start_chain
  have after : t+2≤j := by
    by_contra! short
    have growth : 2^i*(2^t*143)≤2^i*(2^j*71) := by
      simpa only [Nat.pow_add,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using cut.growth
    have bound := Nat.le_of_mul_le_mul_left growth (Nat.two_pow_pos i)
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (show j≤t+1 by omega)
    rw [Nat.pow_succ] at pow
    have := Nat.two_pow_pos t
    omega
  have := cut.length
  omega

private theorem floor_143 (c : Chain (2^k*143) xs) : k+10≤xs.length := by
  have lower := c.population_lower
  rw [populationLower,digitValue_weight_shift] at lower
  have log : 2^(k+7)≤2^k*143 := by rw [Nat.pow_add]; exact Nat.mul_le_mul_left _ (by decide)
  have lb := (Nat.le_log2 (n:=2^k*143) (Nat.ne_of_gt (Nat.mul_pos (Nat.two_pow_pos _) (by decide)))).mpr log
  have wt : Nat.clog 2 (digitValue 1 143)=3 := by decide +kernel
  omega

private theorem upper_143_71 (k : Nat) : ∃ ys, Chain (2^k*143+71) ys ∧ ys.length≤k+12 := by
  let base := [142,71,70,35,32,16,8,4,3,2,1]
  have c : Chain 143 base := checkChain_sound (by decide +kernel)
  obtain ⟨u,us,cu,run,old,sh⟩ := c.insertRun List.mem_cons_self k
  obtain ⟨v,vs,cv,_,len,_,hit⟩ := cu.insertSum (sh k le_rfl) (old 71 (by decide))
  obtain ⟨ys,r,seg⟩ := cv.cut hit
  exact ⟨_,seg.start_chain,by have := seg.length; have : base.length=11 := rfl; omega⟩

/-- Exact input length at every dyadic multiple of every member of the family. -/
theorem length_143_71 (wide : 187≤k) (j : Nat) : minLength (2^j*(2^k*143+71))=j+k+12 := by
  have pos := Nat.mul_pos (Nat.two_pow_pos j) (by omega : 0<2^k*143+71)
  obtain ⟨ys,cy,cap⟩ := upper_143_71 k
  obtain ⟨_,_,ct,len,_,sh⟩ := cy.insertRun List.mem_cons_self j
  obtain ⟨zs,_,seg⟩ := ct.cut (sh j le_rfl)
  apply Nat.le_antisymm (((shortest_minLength pos).2 _ seg.start_chain).trans (by have := seg.length; omega))
  obtain ⟨xs,c,len⟩ := (shortest_minLength pos).1
  by_contra! short
  have small : 71≤2^k*143 := by have := Nat.two_pow_pos k; omega
  obtain ⟨us,cu,save⟩ := delete_shifted_prime_block (by decide : 0<143) (by decide +kernel : Nat.Prime 71)
    small c (show xs.length≤j+k+11 by omega)
    ((by decide +kernel : threshold 143 71 11≤187).trans wide)
  rcases save with two|⟨one,i,le,hit⟩
  · have := floor_143 cu; omega
  · have := checkpoint_71 (le.trans (Nat.le_add_right _ _)) cu hit; omega

/-- Strict Scholz–Brauer inequality on the whole two-parameter family. -/
theorem strict_143_71 (wide : 187≤k) (j : Nat) :
    let n := 2^j*(2^k*143+71)
    minLength (M n)≤n-1+(j+k+11) ∧ minLength (M n)<n-1+minLength n := by
  let v := 2^k*143+71
  have pos : 0<v := by dsimp [v]; omega
  have mp : 0<M v := Nat.sub_pos_of_lt (by simpa only [Nat.pow_zero] using (Nat.pow_lt_pow_right (a:=2) (by decide) pos : 2^0<2^v))
  obtain ⟨xs,c,len⟩ := carry_suffix_bound 5 k (by decide) (by omega)
  change Chain (M v) xs at c
  change xs.length≤v+5+k+5 at len
  have cap := ((shortest_minLength mp).2 _ c).trans len
  have base := (Dyadic.outputCost_spec pos 0).1
  simp only [Nat.pow_zero,Nat.one_mul,Nat.add_zero] at base
  have bound := Dyadic.outputCost_antitone pos (Nat.zero_le j)
  have out := (Dyadic.outputCost_spec pos j).1
  have input := length_143_71 wide j
  change minLength (2^j*v)=j+k+12 at input
  change minLength (M (2^j*v))≤2^j*v-1+(j+k+11) ∧
    minLength (M (2^j*v))<2^j*v-1+minLength (2^j*v)
  omega

private theorem joined_log (hu : 0<u) (low : v<2^k) : (2^k*u+v).log2=k+u.log2 := by
  obtain ⟨lo,hi⟩ := (Nat.log2_eq_iff hu.ne').mp (rfl : u.log2=u.log2)
  have ub := Nat.mul_le_mul_left (2^k) hi
  rw [Nat.mul_add_one] at ub
  have pos := Nat.mul_pos (Nat.two_pow_pos k) hu
  apply (Nat.log2_eq_iff (by omega)).mpr
  constructor
  · rw [Nat.pow_add]; exact (Nat.mul_le_mul_left _ lo).trans (by omega)
  · rw [Nat.add_assoc,Nat.pow_add]; omega

private theorem joined_odd (hk : 0<k) (hv : Odd v) : Odd (2^k*u+v) := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨a,rfl⟩ := hv
  exact ⟨2^q*u+a,by rw [Nat.pow_succ]; ring⟩

/-- At each small-step count 5+r there are arbitrarily large odd exponents
with strict Scholz–Brauer inequality throughout their dyadic rays. The odd
exponents have exactly nine times two to the r set bits. -/
theorem strict_at_each_small_step (r bound : Nat) :
    ∃ n≥bound, Odd n ∧ digitValue 1 n=9*2^r ∧ ∀ j,
      minLength (2^j*n)=j+n.log2+5+r ∧
      minLength (M (2^j*n))<2^j*n-1+minLength (2^j*n) := by
  induction r with
  | zero =>
    let k := max 187 bound
    have wide : 187≤k := le_max_left ..
    have grow := Nat.lt_two_pow_self (n:=k)
    have low : 71<2^k := by omega
    refine ⟨2^k*143+71,by have : bound≤k := le_max_right ..; omega,
      joined_odd (by omega) (by decide : Odd 71),?_,?_⟩
    · rw [digitValue_join _ _ _ (shifted_disjoint _ low),digitValue_weight_shift]
      decide +kernel
    · intro j
      rw [joined_log (by decide : 0<143) low]
      exact ⟨by have := length_143_71 wide j; change _=j+(k+7)+5+0; omega,
        (strict_143_71 wide j).2⟩
  | succ r ih =>
    obtain ⟨u,large,odd,bits,result⟩ := ih
    have hu : 0<u := by obtain ⟨a,ha⟩ := odd; omega
    let t := max (u+1) (threshold u u (stableLength u))
    have wide : threshold u u (stableLength u)≤t := le_max_right ..
    have ht : u+1≤t := le_max_left ..
    have low : u<2^t := by have := Nat.lt_two_pow_self (n:=t); omega
    let v := 2^t*u+u
    refine ⟨v,by dsimp [v]; omega,joined_odd (by omega) odd,?_,?_⟩
    · dsimp [v]; rw [digitValue_join _ _ _ (shifted_disjoint _ low),digitValue_weight_shift,bits,Nat.pow_succ]
      ring
    · intro j
      let a := Dyadic.horizon u (minLength u)
      have stable := length_at_stable_shift hu (j:=a) le_rfl
      have atA := (result a).1
      have settled : minLength (2^j*u)=j+stableLength u := by have := (result j).1; omega
      have length := separated_copy_length hu wide settled
      change minLength (2^j*v)=_ at length
      have log : v.log2=t+u.log2 := joined_log hu low
      refine ⟨by rw [length,log,(result j).1]; omega,?_⟩
      have pu := Nat.mul_pos (Nat.two_pow_pos j) hu
      have pv := Nat.mul_pos (Nat.two_pow_pos j) (show 0<v by dsimp [v]; omega)
      have mers {x : Nat} (pos : 0<x) : 0<M x :=
        Nat.sub_pos_of_lt (by simpa only [Nat.pow_zero] using
          (Nat.pow_lt_pow_right (a:=2) (by decide) pos : 2^0<2^x))
      obtain ⟨xs,c,len⟩ := (shortest_minLength (mers pu)).1
      obtain ⟨ys,cy,cap⟩ := copy_witness hu c t
      change Chain (M (2^j*v)) ys at cy
      change ys.length=xs.length+(2^j*v-2^j*u)+(t+1) at cap
      have upper := (shortest_minLength (mers pv)).2 _ cy
      have grows := Nat.mul_le_mul_left (2^j) (show u≤v by dsimp [v]; omega)
      have := (result j).2
      omega

end Scholz.Gap.Filter

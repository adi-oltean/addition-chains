import ScholzNormalizedInput
import ScholzIntervalSearch

namespace Scholz.IntervalInput

open Scholz.NormalizedInput (Path Move)

private def Fits (E x : Nat) (w : Interval) := w.lo*E≤x ∧ x≤w.hi*E

private theorem half_fits (old : Fits E (2*x) w) : Fits E x (half w) := by
  obtain ⟨lo,hi⟩ := old
  have a := Nat.mul_le_mul_right E (show 2*(w.lo/2)≤w.lo by omega)
  have b := Nat.mul_le_mul_right E (show w.hi≤2*((w.hi+1)/2) by omega)
  simp only [Nat.mul_assoc] at a b
  exact ⟨by change (w.lo/2)*E≤x; omega,by change x≤((w.hi+1)/2)*E; omega⟩

private theorem allDiscounts_spec (ok : allDiscounts floor w accept=true)
    (old : Fits E (2^d*c) w) (enough : ∀ h, c≤h*E → floor≤h) :
    ∃ z, Fits E c z ∧ accept z=true := by
  induction d generalizing w with
  | zero =>
    have fit : Fits E c w := by simpa using old
    rw [allDiscounts,if_neg (by have := enough _ fit.2; omega),Bool.and_eq_true] at ok
    exact ⟨w,fit,ok.1⟩
  | succ d ih =>
    have le := Nat.le_mul_of_pos_left c (Nat.two_pow_pos (d+1))
    have keep := enough _ (le.trans old.2)
    rw [allDiscounts,if_neg (by omega),Bool.and_eq_true] at ok
    split at ok
    · rename_i h
      have cap := old.2.trans (Nat.mul_le_mul_right E h)
      exact ⟨⟨0,1⟩,⟨by simp,by simpa using le.trans cap⟩,ok.2⟩
    · exact ih ok.2 (half_fits (by simpa only [Nat.pow_succ',Nat.mul_assoc] using old))

private def Peak (E : Nat) (vs : List Nat) (M S : Nat) :=
  (∀ x∈vs, x≤M*E) ∧ ∀ x∈vs, ∀ y∈vs, x≠y → x+y≤(M+S)*E

private theorem grow {M S : Nat} (pk : Peak E vs M S) (bound : v≤h*E) :
    Peak E (v::vs) (max M h) (max S (min M h)) := by
  have a := Nat.mul_le_mul_right E (Nat.le_max_left M h)
  have b := Nat.mul_le_mul_right E (Nat.le_max_right M h)
  have old := Nat.mul_le_mul_right E (show M+S≤max M h+max S (min M h) by omega)
  have both := Nat.mul_le_mul_right E (show M+h≤max M h+max S (min M h) by omega)
  rw [Nat.add_mul M h] at both
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h₁
    · exact bound.trans b
    · exact (pk.1 _ h₁).trans a
  · intro x hx y hy ne
    rcases List.mem_cons.mp hx with rfl|h₁ <;> rcases List.mem_cons.mp hy with rfl|h₂
    · contradiction
    · have := pk.1 _ h₂; omega
    · have := pk.1 _ h₁; omega
    · exact (pk.2 _ h₁ _ h₂ ne).trans old

private theorem path_bound {M S : Nat} (h : Path vs r zs) (pk : Peak E vs M S)
    (halfCap : M≤2*S) (ord : S≤M) (hit : x∈zs) : x≤fibBound r M S*E := by
  induction h generalizing M S with
  | nil => exact pk.1 _ hit
  | @cons vs v r zs move _ ih =>
    obtain ⟨a,b,c,d,ha,hb,eq,hc,ne,rfl⟩ := move
    have upper : a+c≤(M+S)*E := by
      cases d with
      | zero =>
        simp only [Nat.pow_zero,Nat.one_mul] at eq
        exact pk.2 _ ha _ (eq ▸ hb) ne
      | succ d =>
        have bc := pk.1 _ hb
        rw [eq,Nat.pow_succ',Nat.mul_assoc] at bc
        have sc := Nat.mul_le_mul_right E halfCap
        rw [Nat.mul_assoc] at sc
        have pos := Nat.le_mul_of_pos_left c (Nat.two_pow_pos d)
        have ac := pk.1 _ ha
        rw [Nat.add_mul]; omega
    have next := grow pk upper
    rw [show max M (M+S)=M+S by omega,show min M (M+S)=M by omega,
      show max S M=M by omega] at next
    exact ih next (by omega) (by omega) hit

private theorem forecast {M S : Nat} (h : Path vs r zs) (pk : Peak E vs M S)
    (ord : S≤M) (hit : x∈zs) : x≤fibBound r M (peakSecond M S)*E := by
  have le : S≤peakSecond M S := Nat.le_max_left ..
  exact path_bound h ⟨pk.1,fun a ha b hb ne => (pk.2 a ha b hb ne).trans
    (Nat.mul_le_mul_right _ (Nat.add_le_add_left le _))⟩
    (by dsimp [peakSecond]; omega) (by dsimp [peakSecond]; omega) hit

private theorem linear (r a b : Nat) :
    fibBound r a b=(weights r).1*a+(weights r).2*b := by
  induction r generalizing a b with
  | zero => simp [fibBound,weights]
  | succ r ih => rw [fibBound,ih]; simp only [weights]; ring

private theorem below_ceil (h : x<(a+b-1)/b) : x*b<a := by
  by_cases bz : b=0
  · simp [bz] at h
  · have le := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero bz)).1 (show x+1≤(a+b-1)/b by omega)
    rw [Nat.add_mul,Nat.one_mul] at le; omega

private theorem cutoff (ord : s≤m) (cap : h≤2*m) (small : h<needed p q m s T) :
    p*max m h+q*peakSecond (max m h) (max s (min m h))<T := by
  unfold needed at small
  split at small
  · omega
  · rename_i below
    have halfCap : peakSecond m s≤m := by dsimp [peakSecond]; omega
    by_cases le : h≤m
    · rw [Nat.max_eq_left le,Nat.min_eq_right le]
      have eq : peakSecond m (max s h)=max (peakSecond m s) h := by dsimp [peakSecond]; omega
      rw [eq]
      rcases le_total h (peakSecond m s) with smallH|bigH
      · rw [Nat.max_eq_left smallH]; omega
      · rw [Nat.max_eq_right bigH]
        split at small
        · have low := below_ceil small; rw [Nat.mul_comm h q] at low; omega
        · have bound := Nat.mul_le_mul_left q le
          rename_i big
          rw [Nat.add_mul] at big; omega
    · have gt : m≤h := by omega
      rw [Nat.max_eq_right gt,Nat.min_eq_left gt,Nat.max_eq_right ord]
      rw [show peakSecond h m=m by dsimp [peakSecond]; omega]
      split at small
      · rename_i mid
        have low := below_ceil small
        have bound := Nat.mul_le_mul_right q gt
        rw [Nat.add_mul,Nat.mul_comm p m,Nat.mul_comm q m] at mid
        rw [Nat.mul_comm p m] at low
        omega
      · have low := below_ceil small
        rw [Nat.mul_comm h p] at low
        omega

private theorem final_sound {M S : Nat} (ok : last T M ws=true) (pk : Peak E vs M S) (pe : 0<E)
    (pt : 0<T) (cover : ∀ x∈vs, ∃ w∈ws, Fits E x w)
    (move : Move vs v) (hit : E*(T*q)∈v::vs) (pq : 0<q) : False := by
  obtain ⟨a,b,c,d,ha,hb,eq,hc,ne,rfl⟩ := move
  have ac := pk.1 a ha
  have bc := pk.1 b hb
  have cb : c≤b := eq ▸ Nat.le_mul_of_pos_left c (Nat.two_pow_pos d)
  have limit : E*(T*q)≤(2*M)*E := by
    rw [Nat.mul_assoc]
    rcases List.mem_cons.mp hit with same|old
    · omega
    · have := pk.1 _ old; omega
  rw [Nat.mul_comm E] at limit
  have cap := Nat.le_of_mul_le_mul_right limit pe
  rw [Nat.mul_comm T] at cap
  have idx := (Nat.le_div_iff_mul_le pt).2 cap
  have test := List.all_eq_true.mp ok (q-1) (List.mem_range.mpr (by omega))
  rw [show q-1+1=q by omega,Nat.mul_comm q T] at test
  rcases List.mem_cons.mp hit with same|old
  · obtain ⟨u,hu,au⟩ := cover _ ha
    obtain ⟨w,hw,bw⟩ := cover _ hb
    have first := List.all_eq_true.mp test _ hu
    have lower := au.1
    have notBelow : u.lo≤T*q := Nat.le_of_mul_le_mul_right
      (show u.lo*E≤(T*q)*E by rw [Nat.mul_comm (T*q) E,same]; omega) pe
    simp only [show ¬T*q<u.lo by omega,if_false,Bool.and_eq_true,decide_eq_true_eq] at first
    have second := List.all_eq_true.mp first.2 _ hw
    have ah := au.2
    have room : (T*q-u.hi)*E≤c := by rw [Nat.sub_mul,Nat.mul_comm (T*q) E]; omega
    have room' : c≤(T*q-u.lo)*E := by rw [Nat.sub_mul,Nat.mul_comm (T*q) E]; omega
    have bounds := bw
    rw [eq] at bounds
    obtain ⟨bl,bh⟩ := bounds
    have left := (Nat.mul_le_mul_left (2^d) room).trans bh
    have right := bl.trans (Nat.mul_le_mul_left (2^d) room')
    rw [←Nat.mul_assoc] at left right
    have div := (Nat.le_div_iff_mul_le (show 0<T*q-u.hi by omega)).2 (Nat.le_of_mul_le_mul_right left pe)
    have top := (Nat.le_log2 (by have := Nat.two_pow_pos d; omega)).2 div
    have raised := Nat.mul_le_mul_right (T*q-u.lo) (Nat.pow_le_pow_right (by decide : 0<2) top)
    have bound := (Nat.le_of_mul_le_mul_right right pe).trans raised
    rw [Nat.mul_comm _ (T*q-u.lo)] at bound
    have ge := (Nat.le_mul_of_pos_left (T*q-u.hi) (Nat.two_pow_pos d)).trans (Nat.le_of_mul_le_mul_right left pe)
    simp [show ¬w.hi<T*q-u.hi by omega,bound.not_gt] at second
  · obtain ⟨u,hu,lo,hi⟩ := cover _ old
    rw [Nat.mul_comm E] at lo hi
    have inside := And.intro (Nat.le_of_mul_le_mul_right lo pe) (Nat.le_of_mul_le_mul_right hi pe)
    have neg := List.all_eq_true.mp test _ hu
    simp [show ¬T*q<u.lo by omega,show ¬u.hi<T*q by omega] at neg

private theorem excludes_sound {M S : Nat} (path : Path vs r zs) (ok : excludes r T M S ws=true)
    (pk : Peak E vs M S) (ord : S≤M) (pe : 0<E) (pt : 0<T)
    (cover : ∀ x∈vs, ∃ w∈ws, Fits E x w)
    (hit : E*(T*q)∈zs) (pq : 0<q) : False := by
  induction path generalizing M S ws with
  | nil =>
    rw [excludes.eq_def] at ok
    split at ok
    · rename_i small
      have ub := forecast Path.nil pk ord hit
      have lb := Nat.le_mul_of_pos_right T pq
      rw [Nat.mul_comm E] at ub
      have := Nat.le_of_mul_le_mul_right ub pe
      omega
    · obtain ⟨w,hw,lo,hi⟩ := cover _ hit
      have neg := of_decide_eq_true (List.all_eq_true.mp ok _ hw)
      rw [Nat.mul_comm E] at lo hi
      have lb := Nat.le_of_mul_le_mul_right lo pe
      have ub := Nat.le_of_mul_le_mul_right hi pe
      rw [Nat.mul_comm T q] at ub lb
      have mult := Nat.mul_le_mul_right T ((Nat.le_div_iff_mul_le pt).2 ub)
      omega
  | @cons vs v r zs move tail ih =>
    rw [excludes.eq_def] at ok
    split at ok
    · rename_i small
      have ub := forecast (Path.cons move tail) pk ord hit
      rw [Nat.mul_comm E] at ub
      have high := Nat.le_of_mul_le_mul_right ub pe
      have low := Nat.le_mul_of_pos_right T pq
      omega
    · cases r with
      | zero =>
        cases tail
        exact final_sound ok pk pe pt cover move hit pq
      | succ r =>
        obtain ⟨a,b,c,d,ha,hb,eq,hc,ne,rfl⟩ := move
        obtain ⟨u,hu,au⟩ := cover _ ha
        obtain ⟨w,hw,bw⟩ := cover _ hb
        have test := List.all_eq_true.mp (List.all_eq_true.mp ok _ hu) _ hw
        have enough (m : Nat) (upper : c≤m*E) :
            needed (weights (r+1)).1 (weights (r+1)).2 M S T-u.hi≤m := by
          by_contra! small
          let h := min (2*M) (u.hi+m)
          have ub : a+c≤h*E := by
            dsimp [h]
            have aa := pk.1 a ha
            have bb := pk.1 b hb
            have cb : c≤b := eq ▸ Nat.le_mul_of_pos_left c (Nat.two_pow_pos d)
            have al := au.2
            rcases le_total (2*M) (u.hi+m) with le|le
            · rw [Nat.min_eq_left le,Nat.mul_assoc]; omega
            · rw [Nat.min_eq_right le,Nat.add_mul]; omega
          have cap := forecast tail (grow pk ub) (by omega) hit
          rw [linear,Nat.mul_comm E] at cap
          have hard := (Nat.le_mul_of_pos_right T pq).trans (Nat.le_of_mul_le_mul_right cap pe)
          have bad := cutoff ord (Nat.min_le_left _ _) (show h<needed (weights (r+1)).1 (weights (r+1)).2 M S T by dsimp [h]; omega)
          exact bad.not_ge hard
        obtain ⟨z,cz,safe⟩ := allDiscounts_spec test (eq ▸ bw) enough
        have exactNe : ¬(u.lo=u.hi ∧ z.lo=z.hi ∧ u.lo=z.lo) := by
          rintro ⟨h₁,h₂,h₃⟩
          obtain ⟨al,ah⟩ := au
          obtain ⟨cl,ch⟩ := cz
          rw [←h₁] at ah; rw [←h₂,←h₃] at ch; rw [←h₃] at cl
          omega
        simp only [exactNe,if_false] at safe
        have addFits : Fits E (a+c) (plus u z) := by
          change (u.lo+z.lo)*E≤a+c ∧ a+c≤(u.hi+z.hi)*E
          simpa only [Nat.add_mul] using And.intro (Nat.add_le_add au.1 cz.1) (Nat.add_le_add au.2 cz.2)
        apply ih safe (grow pk addFits.2) (by omega) _ hit
        intro x mem
        rcases List.mem_cons.mp mem with rfl|old
        · exact ⟨_,List.mem_cons_self,addFits⟩
        · obtain ⟨w,hw,h⟩ := cover _ old
          exact ⟨w,List.mem_cons_of_mem _ hw,h⟩

/-- Test every feasible join count, with precision chosen independently of
the outer shift. A successful check excludes the budget on the whole ray. -/
def check (n L : Nat) : Bool :=
  (List.range (Dyadic.joinLimit n L+1)).all fun i =>
    excludes i (2^i*n) (2^L) 0 [⟨2^L,2^L⟩]

/-- A check at one rank bounds every ordinary input chain with exactly
that many additions of unequal values, at every outer shift. -/
theorem rank_lower (hn : 0<n) (h : OddSeed.Steps (2^k*n) xs i)
    (test : excludes i (2^i*n) (2^L) 0 [⟨2^L,2^L⟩]=true) : k+L<xs.length := by
  by_contra! cap
  let Q := k+L+L
  let E := 2^(k+L)
  obtain ⟨vs,path,repr⟩ := NormalizedInput.program h (by dsimp [Q]; omega : xs.length≤Q)
  obtain ⟨d,bound,mem⟩ := repr _ List.mem_cons_self
  have start : 2^Q=2^L*E := by dsimp [Q,E]; rw [Nat.pow_add,Nat.mul_comm]
  have peak : Peak E [2^Q] (2^L) 0 := by
    constructor
    · intro x hx; simpa [List.mem_singleton.mp hx] using start.le
    · intro x hx y hy ne; rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy] at ne; contradiction
  have cover : ∀ x∈[2^Q], ∃ w∈[Interval.mk (2^L) (2^L)], Fits E x w := by
    intro x hx
    exact ⟨_,List.mem_cons_self,by simp only [Fits,List.mem_singleton.mp hx,start,le_refl,and_self]⟩
  let q := 2^(k+L-d-i)
  have target : 2^(Q-d)*(2^k*n)=E*((2^i*n)*q) := by
    dsimp [E,q]
    rw [show 2^(Q-d)*(2^k*n)=2^(Q-d+k)*n by rw [Nat.pow_add,Nat.mul_assoc]]
    rw [show Q-d+k=k+L+(i+(k+L-d-i)) by dsimp [Q]; omega,Nat.pow_add,Nat.pow_add]
    ring
  exact excludes_sound path test peak (Nat.zero_le _) (Nat.two_pow_pos _) (Nat.mul_pos (Nat.two_pow_pos _) hn)
    cover (target ▸ mem) (Nat.two_pow_pos _)

theorem stable_lower (hn : 0<n) (good : check n L=true) (c : Chain (2^k*n) xs) :
    k+L<xs.length := by
  by_contra! cap
  obtain ⟨i,h⟩ := OddSeed.counted c
  have rank := Dyadic.joins_le_limit_of_lower hn h le_rfl cap
  exact (rank_lower hn h (List.all_eq_true.mp good i (List.mem_range.mpr (by omega)))).not_ge cap

end Scholz.IntervalInput

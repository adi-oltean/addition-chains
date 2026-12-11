import ScholzBitPaths
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Nat.Prime.Basic

namespace Scholz

private theorem first_operands (h : Segment x xs u us (k+1)) :
    ∃ a∈x::xs, ∃ b∈x::xs, Segment (a+b) (x::xs) u us k := by
  obtain ⟨z,zs,first,rest⟩ := Tail.split (d:=1) (k:=k) (by simpa [Nat.add_comm 1 k] using h)
  cases first with
  | step prev ha hb _ => cases prev; exact ⟨_,ha,_,hb,rest⟩

/-- For a segment reaching 2^k B in k additions, the entries w with
x+w ≥ 2B cannot all be multiples of d unless the target is too. -/
theorem Segment.dvd_of_large_operands (seg : Segment x xs (2^k*B) ys k)
    (operands : ∀ w∈x::xs, x+w<2*B ∨ d∣w) : d∣2^k*B := by
  induction k generalizing B x xs with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul] at seg ⊢
    cases seg
    exact (operands _ List.mem_cons_self).resolve_left (by omega)
  | succ k ih =>
    obtain ⟨a,ha,b,hb,tail⟩ := first_operands seg
    have shape : 2^(k+1)*B=2^k*(2*B) := by rw [Nat.pow_succ,Nat.mul_assoc]
    rw [shape] at tail ⊢
    have growth := tail.growth
    have le := Nat.le_of_mul_le_mul_left growth (Nat.two_pow_pos k)
    have ca := seg.start_chain.max_entry _ ha
    have cb := seg.start_chain.max_entry _ hb
    have da := (operands _ ha).resolve_left (by omega)
    have db := (operands _ hb).resolve_left (by omega)
    apply ih tail
    intro w hw
    rcases List.mem_cons.mp hw with rfl|old
    · exact Or.inr (Nat.dvd_add da db)
    · exact (operands _ old).imp_left (by omega)

/-- Histories produced by successively doubling the head. -/
def doubleHistory : Nat → Nat → List Nat → List Nat
  | 0,_,xs => xs
  | k+1,x,xs => doubleHistory k (x+x) (x::xs)

private theorem saturated_history (seg : Segment x xs (2^k*x) ys k) :
    ys=doubleHistory k x xs := by
  induction k generalizing x xs with
  | zero => simp only [Nat.pow_zero,Nat.one_mul] at seg; cases seg; rfl
  | succ k ih =>
    obtain ⟨a,ha,b,hb,tail⟩ := first_operands seg
    have shape : 2^(k+1)*x=2^k*(x+x) := by rw [Nat.pow_succ,Nat.mul_assoc,Nat.two_mul]
    rw [shape] at tail
    have low := Nat.le_of_mul_le_mul_left tail.growth (Nat.two_pow_pos k)
    have ca := seg.start_chain.max_entry _ ha
    have cb := seg.start_chain.max_entry _ hb
    have eq : a+b=x+x := by omega
    rw [eq] at tail
    exact ih tail

namespace PowerCache

/-- Entries preceding M(32) in the 39-step chain. -/
private def jointHistory32 : List Nat := [
  4294967040,2147483520,1073741760,536870880,268435440,134217720,67108860,33554431,
  33554430,33553920,16776960,8388480,4194240,2097120,1048560,524280,
  262140,131071,131070,65535,65280,32640,16320,8160,
  4080,2040,1020,510,255,240,120,60,
  30,15,12,6,3,2,1]

private def prefix64 := [32,25,17,16,8,4,2,1]

private def oddDivisor (z : Nat) (zs : List Nat) : Bool :=
  (List.range 201).any fun d => 1<d && d%2==1 &&
    (z::zs).all fun w => z+w<128 || w%d==0

private def forbidden (z : Nat) (zs : List Nat) :=
  !(z==64 && zs==prefix64) && !oddDivisor z zs

private def violation (x : Nat) (xs : List Nat) :=
  x==25 && xs.contains 17 && Tail.climb 64 forbidden 2 x xs

private theorem checked : Tail.climb 25 violation 6 1 []=false := by decide +kernel

private theorem suffix64 (c : Chain 25 ws) (six : ws.length=6) (saved : 17∈25::ws)
    (front : Segment 25 ws z zs 2) (rest : Segment z zs (2^k*64) ys k) :
    z=64 ∧ zs=prefix64 := by
  have floor := Nat.le_of_mul_le_mul_left rest.growth (Nat.two_pow_pos k)
  have no : oddDivisor z zs=false := by
    by_contra! bad
    simp only [Bool.not_eq_false] at bad
    obtain ⟨d,_,test⟩ := List.any_eq_true.mp bad
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true] at test
    have div := rest.dvd_of_large_operands (d:=d) (by
      intro w hw
      have pass := test.2 w hw
      simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at pass
      rcases pass with small|multiple
      · exact Or.inl small
      · exact Or.inr (Nat.dvd_of_mod_eq_zero multiple))
    rw [show 64=2^6 by decide,←Nat.pow_add] at div
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp div
    cases i with
    | zero => simp at test
    | succ i => rw [Nat.pow_succ] at test; omega
  by_contra! other
  have wrong : forbidden z zs=true := by
    simp only [forbidden,no,Bool.not_false,Bool.and_true,Bool.not_eq_true']
    simpa [Bool.and_eq_true,beq_iff_eq] using other
  have at25 := Tail.climb_complete front floor wrong
  have endMem : 17∈ws := (List.mem_cons.mp saved).resolve_left (by decide)
  have hit : violation 25 ws=true := by simp [violation,endMem,at25]
  have whole := c.full_segment
  rw [six] at whole
  have := Tail.climb_complete whole le_rfl hit
  rw [checked] at this; contradiction

/-- At every power 2^(k+6) there is exactly one increasing chain within
k+8 additions that contains both 17 and 25. -/
theorem unique_history (c : Chain (2^k*64) xs) (room : xs.length≤k+8)
    (seventeen : 17∈2^k*64::xs) (twentyfive : 25∈2^k*64::xs) :
    xs=doubleHistory k 64 [32,25,17,16,8,4,2,1] := by
  obtain ⟨ws,q,tail⟩ := c.cut twentyfive
  have mem := tail.earlier (by decide : 17<25) seventeen
  obtain ⟨ps,t,bridge⟩ := tail.start_chain.cut mem
  have nonzero : 0<t := by cases t with
                           | zero => have := bridge.growth; simp at this
                           | succ => omega
  have five : 5≤ps.length := by
    by_contra! few
    exact (by decide : ¬(17≤2^4)) (bridge.start_chain.growth.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have needed : k+2≤q := by
    by_contra! short
    have le := Nat.mul_le_mul_right 25 (Nat.pow_le_pow_right (by decide : 0<2) (show q≤k+1 by omega))
    have less := Nat.mul_lt_mul_of_pos_left (by decide : 2*25<64) (Nat.two_pow_pos k)
    rw [Nat.pow_succ,Nat.mul_assoc] at le
    exact less.not_ge (tail.growth.trans le)
  have sizes := tail.length
  have prior := bridge.length
  have full : q=2+k := by omega
  rw [full] at tail
  obtain ⟨z,zs,front,rest⟩ := Tail.split tail
  obtain ⟨rfl,rfl⟩ := suffix64 tail.start_chain (by omega) mem front rest
  exact saturated_history rest

private theorem history_length (k x : Nat) (xs : List Nat) :
    (doubleHistory k x xs).length=k+xs.length := by
  induction k generalizing x xs with
  | zero => simp [doubleHistory]
  | succ k ih => simp [doubleHistory,ih]; omega

/-- The unique history is attained by doubling 64 after the displayed prefix. -/
theorem attain (k : Nat) : Chain (2^k*64) (doubleHistory k 64 [32,25,17,16,8,4,2,1]) := by
  have extend (p : Nat) {x xs} (c : Chain x xs) : Chain (2^p*x) (doubleHistory p x xs) := by
    induction p generalizing x xs with
    | zero => simpa [doubleHistory] using c
    | succ p ih =>
      have pos : 0<x := by cases c <;> omega
      simpa [doubleHistory,Nat.pow_succ,Nat.mul_assoc,Nat.two_mul] using
        ih (c.add List.mem_cons_self List.mem_cons_self (by omega))
  exact extend k (checkChain_sound (by decide +kernel))

/-- A unique scalar weight history at a tight two-block budget determines
all join-origin weights, including their multiplicities. -/
theorem origins_of_unique (c : CarryFree (M n) xs d j) (cost : xs.length≤n-1+budget)
    (hu : u<n) (hv : v<n) (mu : 2^s*M u∈M n::xs) (mv : 2^t*M v∈M n::xs)
    (hlen : history.length=budget)
    (classify : ∀ {ys}, Chain n ys → ys.length≤budget → u∈n::ys → v∈n::ys → ys=history) :
    d=n-1 ∧ j=budget ∧ ∃ os, Logged (M n) xs d j os ∧
      (os.map (digitValue 1)).Perm (n::history) := by
  have dn : n-1≤d := by
    have width := c.width _ List.mem_cons_self
    change 2^n-1<2^(d+1) at width
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^n≤2^(d+1) by omega)
    omega
  obtain ⟨os,log⟩ := c.log
  obtain ⟨trace,size⟩ := log.trace
  obtain ⟨a,as_,chain,len,support⟩ := Blocks.WeightTrace.sortedChain trace
  have found {z : Nat} (hz : z∈M n::xs) : digitValue 1 z∈a::as_ := (support _).mpr (log.weight_mem hz)
  have out : n∈a::as_ := by simpa only [weight_mersenne] using found (z:=M n) List.mem_cons_self
  obtain ⟨ws,q,seg⟩ := chain.cut out
  have wu := seg.earlier hu (by simpa only [digitValue_weight_shift,weight_mersenne] using found mu)
  have wv := seg.earlier hv (by simpa only [digitValue_weight_shift,weight_mersenne] using found mv)
  have length := c.length
  have sl := seg.length
  simp only [List.length_map] at len
  have canonical := classify seg.start_chain (by omega) wu wv
  have wl := (congrArg List.length canonical).trans hlen
  have zero : q=0 := by omega
  subst q
  cases seg with
  | start ch =>
    have ordered {m ps} (h : Chain m ps) : (m::ps).Nodup := by
      induction h with
      | one => simp
      | add old _ _ inc ih =>
        exact List.nodup_cons.mpr ⟨fun bad => inc.not_ge (old.max_entry _ bad),ih⟩
    have sub := List.subperm_of_subset (ordered ch) (fun {z} hz => (support z).mp hz)
    have perm := sub.perm_of_length_le (by simp only [List.length_map,List.length_cons,size]; omega)
    exact ⟨dn.antisymm' (by omega),by omega,os,log,canonical ▸ perm.symm⟩

/-- The weights of the distinct join origins form precisely this list up
to permutation, even when joins compute the weights in another order. -/
theorem carry_free_origins (c : CarryFree (M (2^k*64)) xs d j)
    (cost : xs.length≤2^k*64-1+(k+8))
    (mem17 : 2^s*M 17∈M (2^k*64)::xs) (mem25 : 2^t*M 25∈M (2^k*64)::xs) :
    d=2^k*64-1 ∧ j=k+8 ∧ ∃ os, Logged (M (2^k*64)) xs d j os ∧
      (os.map (digitValue 1)).Perm (2^k*64::doubleHistory k 64 [32,25,17,16,8,4,2,1]) := by
  have enough := Nat.one_le_two_pow (n:=k)
  apply origins_of_unique c cost (by omega) (by omega) mem17 mem25 _ (fun ch => unique_history ch)
  exact history_length k 64 [32,25,17,16,8,4,2,1]

private abbrev wt := digitValue 1
private def Allowed (w : Nat) := w=17 ∨ w=25 ∨ ∃ i : Nat, w=2^i

private theorem allowed_history {x : Nat} (hx : ∃ i : Nat, x=2^i)
    (hs : ∀ w∈xs, Allowed w) (k : Nat) : ∀ w∈doubleHistory k x xs, Allowed w := by
  induction k generalizing x xs with
  | zero => exact hs
  | succ k ih =>
    obtain ⟨i,rfl⟩ := hx
    apply ih (x:=2^i+2^i) ⟨i+1,by rw [Nat.pow_succ]; omega⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact Or.inr (Or.inr ⟨_,rfl⟩)
    · exact hs w hw

private theorem base_allowed : ∀ w∈[32,25,17,16,8,4,2,1], Allowed w := by
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
    exact Or.inr (Or.inr ⟨5,rfl⟩) | exact Or.inr (Or.inr ⟨4,rfl⟩) |
    exact Or.inr (Or.inr ⟨3,rfl⟩) | exact Or.inr (Or.inr ⟨2,rfl⟩) |
    exact Or.inr (Or.inr ⟨1,rfl⟩) | exact Or.inr (Or.inr ⟨0,rfl⟩)

private def smallWidths := [1,2,4,8,16,17,25,32]
private theorem small_mem (h : Allowed w) (lt : w<64) : w∈smallWidths := by
  rcases h with rfl|rfl|⟨i,rfl⟩
  · decide
  · decide
  have bound := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^i<2^6 from lt)
  have tab : ∀ p∈List.range 6, 2^p∈smallWidths := by decide +kernel
  exact tab i (List.mem_range.mpr bound)

private theorem power_parents (ha : Allowed a) (hb : Allowed b) (eq : a+b=2^(i+1)) :
    a=2^i ∧ b=2^i := by
  have pos {w} (h : Allowed w) : 0<w := by
    rcases h with rfl|rfl|⟨p,rfl⟩ <;> first | decide | exact Nat.two_pow_pos _
  have ap := pos ha
  have bp := pos hb
  by_cases low : i≤4
  · have bound := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤5 by omega)
    have ma := small_mem ha (by omega)
    have mb := small_mem hb (by omega)
    have tab : ∀ p∈List.range 5, ∀ x∈smallWidths, ∀ y∈smallWidths,
        x+y=2^(p+1) → x=2^p ∧ y=2^p := by decide +kernel
    exact tab i (List.mem_range.mpr (by omega)) a ma b mb eq
  have big := Nat.pow_le_pow_right (by decide : 0<2) (show 5≤i by omega)
  have lim {w} (h : Allowed w) (lt : w<2^(i+1)) : w≤2^i := by
    rcases h with rfl|rfl|⟨p,rfl⟩
    · omega
    · omega
    · have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp lt
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have aa := lim ha (by omega)
  have bb := lim hb (by omega)
  rw [Nat.pow_succ] at eq
  omega

private theorem power_path {gate : Nat → Nat → Prop} (path : Blocks.BitPath gate v ps)
    (each : ∀ z∈v::ps, Allowed (wt z)) (partner : ∀ a b, gate a b → Allowed (wt b))
    (reach : wt v=2^i) :
    (∀ z∈v::ps, ∃ p : Nat, wt z=2^p) ∧
    ∀ p≤i, ∃ z∈v::ps, wt z=2^p ∧ (z=1 ∨ ∃ a b, gate a b ∧ z=a+b) := by
  induction path generalizing i with
  | one =>
    have one : wt 1=1 := by decide +kernel
    have ei := Nat.pow_right_injective (by decide : 2≤2) (show 2^0=2^i from one.symm.trans reach)
    subst i
    constructor
    · intro z hz
      obtain rfl := List.mem_singleton.mp hz
      exact ⟨0,one⟩
    · intro p hp
      have eq : p=0 := by omega
      exact ⟨1,by simp,eq ▸ one,Or.inl rfl⟩
  | @double a ps prev ih =>
    have same : wt (a+a)=wt a := by simp [wt,digitValue_double]
    obtain ⟨all,get⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz)) (same ▸ reach)
    refine ⟨fun z hz => ?_,fun p hp => ?_⟩
    · rcases List.mem_cons.mp hz with rfl|old
      · exact ⟨_,reach⟩
      · exact all z old
    · obtain ⟨z,hz,eq,ok⟩ := get p hp
      exact ⟨z,List.mem_cons_of_mem _ hz,eq,ok⟩
  | @join a ps b prev dis ok ih =>
    have sum := (digitValue_join 1 _ _ dis).symm.trans reach
    cases i with
    | zero =>
      have pos {v} (h : Allowed v) : 0<v := by
        rcases h with rfl|rfl|⟨p,rfl⟩ <;> first | decide | exact Nat.two_pow_pos _
      have := pos (each a (by simp))
      have := pos (partner a b ok)
      change wt a+wt b=1 at sum
      omega
    | succ i =>
      have half := (power_parents (each a (by simp)) (partner a b ok) sum).1
      obtain ⟨all,get⟩ := ih (fun z hz => each z (List.mem_cons_of_mem _ hz)) half
      refine ⟨fun z hz => ?_,fun p hp => ?_⟩
      · rcases List.mem_cons.mp hz with rfl|old
        · exact ⟨_,reach⟩
        · exact all z old
      · by_cases prev : p≤i
        · obtain ⟨z,hz,eq,or⟩ := get p prev
          exact ⟨z,List.mem_cons_of_mem _ hz,eq,or⟩
        · have : p=i+1 := by omega
          subst p
          exact ⟨a+b,List.mem_cons_self,reach,Or.inr ⟨a,b,ok,rfl⟩⟩

private theorem origin_divides (log : Logged v xs d j os)
    (distinct : (os.map wt).Nodup) (allowed : ∀ z∈os, Allowed (wt z))
    (hx : x∈os) (wx : wt x=2^p) (hy : y∈os) (wy : wt y=2^i) (lt : p≤i) : x∣y := by
  induction i generalizing y with
  | zero =>
    have eq : p=0 := by omega
    exact (unique_weight distinct hx hy (wx.trans (eq ▸ wy.symm))) ▸ dvd_refl _
  | succ i ih =>
    by_cases lower : p≤i
    · obtain ⟨a,ha,b,hb,s,t,eq,_,sum,_⟩ := Blocks.Logged.origin log hy (by
        change 1<wt y; rw [wy]; exact Nat.one_lt_two_pow (by omega))
      have ⟨wa,wb⟩ := power_parents (allowed _ ha) (allowed _ hb) (sum.symm.trans wy)
      rw [eq]
      exact Nat.dvd_add ((ih ha wa lower).trans (Nat.dvd_mul_left a _)) ((ih hb wb lower).trans (Nat.dvd_mul_left b _))
    · have eq : p=i+1 := by omega
      exact (unique_weight distinct hx hy (wx.trans (eq ▸ wy.symm))) ▸ dvd_refl _

private theorem logged_one (log : Logged v xs d j os) : 1∈os := by
  induction log with
  | one => simp
  | double _ _ _ ih => exact ih
  | join _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

private theorem ordered_origins {n q : Nat} (log : Logged (M n) xs (n-1) j os)
    (distinct : (os.map wt).Nodup) (widths : ∀ z∈os, Allowed (wt z)) (eq : n=2^q) :
    ∃ g : Nat → Nat, (∀ p≤q, g p∈os ∧ wt (g p)=2^p ∧ g p%2=1) ∧
      (∀ p i, p<i → i≤q → ∀ z∈M n::xs, wt z=2^p → z≤g i) ∧
      (∀ z∈M n::xs, (¬∃ p : Nat, wt z=2^p) → z∈os) := by
  have pos : 0<n := eq ▸ Nat.two_pow_pos q
  have nform : n=(n-1)+1 := by omega
  have power : 2^(n-1)≤M n := by
    unfold M; rw [nform] at ⊢; simp only [Nat.add_sub_cancel,Nat.pow_succ]
    have := Nat.two_pow_pos (n-1); omega
  obtain ⟨ps,path,inside,all⟩ := Blocks.Logged.path log List.mem_cons_self power
  have anyWidth (z) (hz : z∈M n::xs) : Allowed (wt z) := by
    obtain ⟨a,ha,t,rfl⟩ := log.cover z hz
    simpa only [wt,digitValue_weight_shift] using widths a ha
  obtain ⟨pure,get⟩ := power_path path (fun z hz => anyWidth _ (inside hz))
    (fun a b ok => anyWidth _ ok.2) ((weight_mersenne n).trans eq)
  have get' (p : Nat) (le : p≤q) : ∃ z∈M n::ps, z∈os ∧ wt z=2^p := by
    obtain ⟨z,hz,wz,one|⟨a,b,ok,rfl⟩⟩ := get p le
    · exact ⟨z,hz,one ▸ logged_one log,wz⟩
    · exact ⟨a+b,hz,ok.1,wz⟩
  classical
  let g (p : Nat) := if le : p≤q then (get' p le).choose else 0
  have spec p (le : p≤q) : g p∈M n::ps ∧ g p∈os ∧ wt (g p)=2^p := by
    simpa only [g,dif_pos le] using (get' p le).choose_spec
  have odd : M n%2=1 := by
    unfold M; rw [nform,Nat.pow_succ]; have := Nat.two_pow_pos (n-1); omega
  obtain ⟨out,ho,t,ot⟩ := log.cover _ List.mem_cons_self
  have endOrigin : M n∈os := by
    cases t with
    | zero => simpa only [ot,Nat.pow_zero,Nat.one_mul] using ho
    | succ t => rw [ot,Nat.pow_succ,Nat.mul_right_comm] at odd; omega
  refine ⟨g,?_,?_,?_⟩
  · intro p le
    have sp := spec p le
    have div := origin_divides log distinct widths sp.2.1 sp.2.2 endOrigin ((weight_mersenne n).trans eq) le
    have gp : g p%2=1 := by
      obtain ⟨m,hm⟩ := div
      rw [hm,Nat.mul_mod] at odd
      by_contra! no
      have zero : g p%2=0 := by omega
      simp [zero] at odd
    exact ⟨sp.2.1,sp.2.2,gp⟩
  · intro p i less bound z hz wz
    have si := spec i bound
    apply path.ordered (y:=g i) _ si.1
    · rw [show digitValue 1 z=2^p from wz,show digitValue 1 (g i)=2^i from si.2.2]
      exact Nat.pow_lt_pow_right (by decide) less
    · rcases all z hz with org|onPath
      · have sp := spec p (by omega)
        exact unique_weight distinct org sp.2.1 (wz.trans sp.2.2.symm) ▸ sp.1
      · exact onPath
  · intro z hz no
    exact (all z hz).resolve_right (fun hz => no (pure z hz))

private theorem nopow (h : w=17 ∨ w=25) : ¬∃ p : Nat, w=2^p := by
  rintro ⟨p,rfl⟩
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (show 2^p<2^5 by rcases h with h|h <;> omega)
  have tab : ∀ p∈List.range 5, 2^p≠17 ∧ 2^p≠25 := by decide +kernel
  have := tab p (List.mem_range.mpr b)
  tauto

private theorem special_parents (log : Logged v xs d j os) (widths : ∀ z∈os, Allowed (wt z))
    (mem : z∈os) (w : wt z=17 ∨ wt z=25) :
    ∃ a∈os, ∃ b∈os, ∃ l m, z=2^l*a+2^m*b ∧ (2^l*a) &&& (2^m*b)=0 ∧
      2^l*a∈v::xs ∧ 2^m*b∈v::xs ∧
      (if wt z=17 then wt a=16 ∧ wt b=1 else wt a=17 ∧ wt b=8) := by
  obtain ⟨a,ha,b,hb,l,m,sum,dis,ws,ma,mb⟩ := Blocks.Logged.origin log mem (show 1<wt z by omega)
  change wt z=wt a+wt b at ws
  have wa := small_mem (widths a ha) (by omega)
  have wb := small_mem (widths b hb) (by omega)
  have table : ∀ x∈smallWidths, ∀ y∈smallWidths, y≤x →
      (x+y=17 → x=16 ∧ y=1) ∧ (x+y=25 → x=17 ∧ y=8) := by decide +kernel
  by_cases le : wt b≤wt a
  · obtain ⟨p,q⟩ := table _ wa _ wb le
    exact ⟨a,ha,b,hb,l,m,sum,dis,ma,mb,by split <;> first | exact p (by omega) | exact q (by omega)⟩
  · obtain ⟨p,q⟩ := table _ wb _ wa (by omega)
    exact ⟨b,hb,a,ha,m,l,by rwa [Nat.add_comm],by rwa [Nat.and_comm],mb,ma,
      by split <;> first | exact p (by omega) | exact q (by omega)⟩

private theorem floor_shift (sum : 2^s*B=x+2^i*a) (dis : x &&& (2^i*a)=0) (odd : a%2=1) :
    s≤i := by
  have bit : (2^i*a).testBit i=true := by simp [Nat.testBit_two_pow_mul,Nat.testBit_zero,odd]
  have out := bit_of_disjoint_sum dis bit
  rw [←sum,Nat.testBit_two_pow_mul] at out
  simp only [Bool.and_eq_true,decide_eq_true_eq] at out
  exact out.1

private theorem block_difference (eq : 2^t*M 25=2^s*M 17+z) (bound : z≤M 17) :
    s=t+8 ∧ z=2^t*255 := by
  change 2^t*33554431=2^s*131071+z at eq
  change z≤131071 at bound
  have pos := Nat.two_pow_pos t
  by_cases small : s≤t+7
  · have le := Nat.pow_le_pow_right (by decide : 0<2) small
    rw [Nat.pow_add] at le
    omega
  by_cases large : t+9≤s
  · have le := Nat.pow_le_pow_right (by decide : 0<2) large
    rw [Nat.pow_add] at le
    omega
  have e : s=t+8 := by omega
  rw [e,Nat.pow_add] at eq
  exact ⟨e,by omega⟩

/-- A carry-free chain for a power-of-two width retaining the two shifted
blocks needs more than n-1+k+8 additions at width n=64·2^k. -/
theorem requires_carry (c : CarryFree (M (2^k*64)) xs d j)
    (cost : xs.length≤2^k*64-1+(k+8))
    (mem17 : 2^s*M 17∈M (2^k*64)::xs) (mem25 : 2^t*M 25∈M (2^k*64)::xs) : False := by
  let n := 2^k*64
  have eq : n=2^(k+6) := by simp [n,Nat.pow_add]
  obtain ⟨rfl,_,os,log,perm⟩ := carry_free_origins c cost mem17 mem25
  have distinct : (os.map wt).Nodup := by
    have nd {w ys} (ch : Chain w ys) : (w::ys).Nodup := by
      induction ch with
      | one => simp
      | add old _ _ inc ih => exact List.nodup_cons.mpr ⟨fun h => inc.not_ge (old.max_entry _ h),ih⟩
    exact perm.nodup_iff.mpr (nd (attain k))
  have allowed : ∀ z∈os, Allowed (wt z) := by
    intro z hz
    have inHist := perm.subset (List.mem_map.mpr ⟨z,hz,rfl⟩)
    rcases List.mem_cons.mp inHist with top|old
    · exact Or.inr (Or.inr ⟨k+6,top.trans eq⟩)
    · exact allowed_history (x:=64) ⟨6,rfl⟩ base_allowed k _ old
  obtain ⟨g,gp,order,off⟩ := ordered_origins (n:=n) log distinct allowed eq
  have w17 : wt (2^s*M 17)=17 := by simp only [wt,digitValue_weight_shift,weight_mersenne]
  have w25 : wt (2^t*M 25)=25 := by simp only [wt,digitValue_weight_shift,weight_mersenne]
  have o17 := off _ mem17 (nopow (Or.inl w17))
  have o25 := off _ mem25 (nopow (Or.inr w25))
  obtain ⟨a,ha,b,hb,l,m,sum,dis,_,small,pair⟩ := special_parents log allowed o17 (Or.inl w17)
  simp only [w17,if_true] at pair
  obtain ⟨f,hf,h,hh,i,u,join,_,large,mid,other⟩ := special_parents log allowed o25 (Or.inr w25)
  simp only [w25,show ¬(25:Nat)=17 by decide,if_false] at other
  have s4 := gp 4 (by omega)
  have s3 := gp 3 (by omega)
  have s1 := gp 1 (by omega)
  have aa := unique_weight distinct ha s4.1 (pair.1.trans s4.2.1.symm)
  have aodd : a%2=1 := aa ▸ s4.2.2
  have fs := floor_shift (sum.trans (Nat.add_comm _ _)) (Nat.and_comm _ _ ▸ dis) aodd
  have aval : a≤M 17 := by
    have bound : 2^s*a≤2^s*M 17 := (Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide) fs)).trans (by omega)
    exact Nat.le_of_mul_le_mul_left bound (Nat.two_pow_pos s)
  have wm : wt (2^u*h)=2^3 := by change wt (2^u*h)=8; simpa only [wt,digitValue_weight_shift] using other.2
  have bound := order 3 4 (by decide) (by omega) _ mid wm
  have wl : wt (2^i*f)=17 := by simpa only [wt,digitValue_weight_shift] using other.1
  have same := unique_weight distinct (off _ large (nopow (Or.inl wl))) o17 (wl.trans w17.symm)
  rw [same] at join
  have ⟨shift,used⟩ := block_difference join (bound.trans (aa ▸ aval))
  have h3 := unique_weight distinct hh s3.1 (other.2.trans s3.2.1.symm)
  have oddh : h%2=1 := h3 ▸ s3.2.2
  have core := congrArg oddCore used
  simp only [oddCore_shift] at core
  have h255 : h=255 := by
    have oddEq : oddCore h=h := by rw [oddCore]; simp [oddh]
    simpa only [oddEq,show oddCore 255=255 by decide +kernel] using core
  have dv := origin_divides log distinct allowed s1.1 s1.2.1 hh (show wt h=2^3 from other.2) (by decide)
  rw [h255] at dv
  have size := Nat.le_of_dvd (by decide : 0<255) dv
  have bone : b=1 := unique_weight distinct hb (logged_one log) (pair.2.trans (by decide +kernel : 1=wt 1))
  have wb : wt (2^m*b)=2^0 := by change wt (2^m*b)=1; simpa only [wt,digitValue_weight_shift] using pair.2
  have lim := order 0 1 (by decide) (by omega) _ small wb
  have floor := floor_shift sum dis (show b%2=1 by rw [bone])
  rw [bone,Nat.mul_one] at lim
  have ge := Nat.pow_le_pow_right (by decide : 0<2) (show 8≤m by omega)
  omega

private theorem repeat_block (cf : CarryFree (M m) xs d j) (pos : 0<m) :
    ∃ ys, CarryFree (M (m+m)) ys (d+m) (j+1) ∧ ys.length=xs.length+m+1 ∧
      ∀ z∈M m::xs, z∈M (m+m)::ys := by
  have mp : 0<M m := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega : m≠0))
  obtain ⟨ys,shift,old⟩ := cf.doubleHead mp m
  have mixed : (2^m*M m) &&& M m=0 := by simp [M,Nat.and_two_pow_sub_one_eq_mod]
  have done := CarryFree.join shift List.mem_cons_self (old _ List.mem_cons_self)
    (show 2^m*M m<2^m*M m+M m by omega) mixed
  rw [←join] at done
  exact ⟨_,done,by have := done.length; have := cf.length; omega,
    fun z hz => List.mem_cons_of_mem _ (old _ hz)⟩

/-- Exact minimum with two retained blocks over all power-of-two widths
at least 32. The upper bound retains both blocks without shifts. -/
theorem carry_free_minimum (k : Nat) :
    let n := 2^k*32
    (∃ xs d j, CarryFree (M n) xs d j ∧ xs.length=n-1+k+8 ∧ M 17∈M n::xs ∧ M 25∈M n::xs) ∧
    (∀ xs d j s t, CarryFree (M n) xs d j → 2^s*M 17∈M n::xs →
      2^t*M 25∈M n::xs → n-1+k+8≤xs.length) := by
  constructor
  · induction k with
    | zero =>
      exact ⟨jointHistory32,31,8,carryCheck_sound (by decide +kernel),rfl,by decide,by decide⟩
    | succ k ih =>
      let m := 2^k*32
      have pos : 0<m := Nat.mul_pos (Nat.two_pow_pos k) (by decide)
      obtain ⟨xs,d,j,cf,cost,ma,mb⟩ := ih
      obtain ⟨ys,done,len,keep⟩ := repeat_block cf pos
      rw [show 2^(k+1)*32=m+m by simp [m,Nat.pow_succ]; omega]
      change xs.length=m-1+k+8 at cost
      exact ⟨ys,_,_,done,by omega,keep _ ma,keep _ mb⟩
  · intro xs d j s t cf ma mb
    by_contra! short
    let m := 2^k*32
    have pos : 0<m := Nat.mul_pos (Nat.two_pow_pos k) (by decide)
    obtain ⟨ys,done,len,keep⟩ := repeat_block cf pos
    have eq : m+m=2^k*64 := by dsimp [m]; omega
    rw [eq] at done keep
    change xs.length<m-1+k+8 at short
    exact requires_carry done (by omega) (keep _ ma) (keep _ mb)

private def plain17History : List Nat := [
  4294901760,2147450880,1073725440,536862720,268431360,134215680,67107840,33553920,
  16776960,8388480,4194240,2097120,1048560,524280,262140,131071,
  131070,65535,65280,32640,16320,8160,4080,2040,
  1020,510,255,240,120,60,30,15,
  12,6,3,2,1]

/-- With just one retained block, width 17 costs one extra addition and
width 25 costs two. Each minimum permits an arbitrary shift of the block. -/
theorem single_block_minimum (k : Nat) (which : (w=17 ∧ e=1) ∨ (w=25 ∧ e=2)) :
    let n := 2^k*32
    (∃ xs d j, CarryFree (M n) xs d j ∧ xs.length=n-1+(k+5)+e ∧ M w∈M n::xs) ∧
    (∀ xs d j s, CarryFree (M n) xs d j → 2^s*M w∈M n::xs → n-1+(k+5)+e≤xs.length) := by
  constructor
  · induction k with
    | zero =>
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · let xs := plain17History
        exact ⟨xs,31,6,carryCheck_sound (by decide +kernel),by decide +kernel,by decide +kernel⟩
      · let xs := jointHistory32.erase (M 17)
        exact ⟨xs,31,7,carryCheck_sound (by decide +kernel),by decide +kernel,by decide +kernel⟩
    | succ k ih =>
      let n := 2^k*32
      have pos : 0<n := Nat.mul_pos (Nat.two_pow_pos k) (by decide)
      obtain ⟨xs,d,j,cf,cost,mem⟩ := ih
      obtain ⟨ys,done,len,keep⟩ := repeat_block cf pos
      rw [show 2^(k+1)*32=n+n by simp [n,Nat.pow_succ]; omega]
      change xs.length=n-1+(k+5)+e at cost
      exact ⟨ys,_,_,done,by omega,keep _ mem⟩
  · intro xs d j s cf mem
    let n := 2^k*32
    have big : 32≤n := by dsimp [n]; have := Nat.one_le_two_pow (n:=k); omega
    have lt : w<n := by rcases which with h|h <;> omega
    obtain ⟨zs,ch,joins,found⟩ := cf.weightProfile
    obtain ⟨us,q,seg⟩ := ch.cut (found w lt s mem)
    have before : 4+e≤us.length := by
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (Tail.full 17 2).lower (q:=4) seg.start_chain (by decide) (by decide) (by decide +kernel)
      · by_contra! short
        have floor : 5≤us.length := by
          by_contra! tiny
          have cap := Nat.pow_le_pow_right (by decide : 0<2) (show us.length≤4 by omega)
          have := seg.start_chain.growth
          omega
        have len : us.length=5 := by omega
        have initial := seg.start_chain.full_segment
        rw [len] at initial
        have found := Tail.climb_complete (test:=fun z _ => z==25) initial (Nat.le_refl 25) rfl
        exact (by decide +kernel : Tail.climb 25 (fun z _ => z==25) 5 1 [] ≠ true) found
    have after : k+1≤q := by
      by_contra! short
      have mult := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by decide : 0<2) (show q≤k by omega))
      have lim := seg.growth.trans mult
      have strict := Nat.mul_lt_mul_of_pos_left (show w<32 by rcases which with h|h <;> omega) (Nat.two_pow_pos k)
      omega
    have width := cf.width _ List.mem_cons_self
    change 2^n-1<2^(d+1) at width
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (show 2^n≤2^(d+1) by omega)
    have := cf.length
    have := seg.length
    change n-1+(k+5)+e≤xs.length
    omega

end PowerCache
end Scholz

import ScholzCheckpoint

/-! Binary weights and paths of individual bits through a carry-free chain. -/
namespace Scholz

private abbrev wt := digitValue 1

private theorem weight_shift (v k : Nat) : wt (2^k*v)=wt v := by
  unfold wt
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*v=2^k*v+2^k*v by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul],
      digitValue_double, Nat.one_mul, ih]

inductive WeightTrace : List Nat → Prop where
  | one : WeightTrace [1]
  | add {ws a b} : WeightTrace ws → a∈ws → b∈ws → WeightTrace ((a+b)::ws)

/-- The join origins in most-recent-first order, including the initial 1. -/
inductive Logged : Nat → List Nat → Nat → Nat → List Nat → Prop where
  | one : Logged 1 [] 0 0 [1]
  | double {t xs d j os a} : Logged t xs d j os → a∈t::xs → t<a+a →
      Logged (a+a) (t::xs) (d+1) j os
  | join {t xs d j os a b} : Logged t xs d j os → a∈t::xs → b∈t::xs →
      t<a+b → a &&& b=0 → Logged (a+b) (t::xs) d (j+1) ((a+b)::os)

theorem CarryFree.log (c : CarryFree t xs d j) : ∃ os, Logged t xs d j os := by
  induction c with
  | one => exact ⟨_,.one⟩
  | double _ ha inc ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.double h ha inc⟩
  | join _ ha hb inc dis ih => obtain ⟨_,h⟩ := ih; exact ⟨_,.join h ha hb inc dis⟩

theorem Logged.cover (h : Logged t xs d j os) :
    ∀ v ∈ t::xs, ∃ o ∈ os, ∃ k, v=2^k*o := by
  induction h with
  | one =>
    intro v hv
    simp only [List.mem_singleton] at hv
    exact ⟨1,by simp,0,by simpa using hv⟩
  | double _ ha _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · obtain ⟨o,ho,k,eq⟩ := ih _ ha
      exact ⟨o,ho,k+1,by simp [eq,Nat.pow_succ,Nat.mul_two,Nat.add_mul]⟩
    · exact ih _ hv
  | join _ _ _ _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨_,List.mem_cons_self,0,by simp⟩
    · obtain ⟨o,ho,k,eq⟩ := ih _ hv
      exact ⟨o,List.mem_cons_of_mem _ ho,k,eq⟩

theorem Logged.weight_mem (h : Logged t xs d j os) (hv : v∈t::xs) : wt v ∈ os.map wt := by
  obtain ⟨o,ho,k,rfl⟩ := h.cover _ hv
  exact List.mem_map.mpr ⟨_,ho,(weight_shift o k).symm⟩

theorem Logged.trace (h : Logged t xs d j os) : WeightTrace (os.map wt) ∧ os.length=j+1 := by
  induction h with
  | one => exact ⟨by simpa [wt,digitValue] using WeightTrace.one,rfl⟩
  | double _ _ _ ih => exact ih
  | join prior ha hb _ dis ih =>
    have eq := digitValue_join 1 _ _ dis
    exact ⟨by simpa only [List.map_cons,←eq] using
      WeightTrace.add ih.1 (prior.weight_mem ha) (prior.weight_mem hb),by simp [ih.2]⟩

def oddCore (v : Nat) : Nat :=
  if v=0 ∨ v%2=1 then v else oddCore (v/2)
termination_by v
decreasing_by omega

theorem oddCore_shift (v k : Nat) : oddCore (2^k*v)=oddCore v := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hz : v=0
    · simp [hz]
    have hp := Nat.mul_pos (Nat.two_pow_pos k) (show 0<v by omega)
    rw [show 2^(k+1)*v=2^k*v+2^k*v by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul],oddCore]
    split
    · omega
    · rwa [show (2^k*v+2^k*v)/2=2^k*v by omega]

theorem unique_weight {os : List Nat} (distinct : (os.map wt).Nodup) (ha : a∈os) (hb : b∈os)
    (eq : wt a=wt b) : a=b := by
  induction os with
  | nil => simp_all
  | cons v vs ih =>
    simp only [List.map_cons,List.nodup_cons] at distinct
    rcases List.mem_cons.mp ha with ea | ina <;> rcases List.mem_cons.mp hb with eb | inb
    · exact ea.trans eb.symm
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,inb,eq.symm.trans (congrArg wt ea)⟩))
    · exact False.elim (distinct.1 (List.mem_map.mpr ⟨_,ina,eq.trans (congrArg wt eb)⟩))
    · exact ih distinct.2 ina inb

namespace Blocks

theorem WeightTrace.sortedChain (h : WeightTrace ws) :
    ∃ u ys, Chain u ys ∧ ys.length+1≤ws.length ∧ ∀ v, v∈u::ys ↔ v∈ws := by
  induction h with
  | one => exact ⟨_,_,.one,by decide,fun _ => Iff.rfl⟩
  | @add ws a b trace ha hb ih =>
    obtain ⟨u,ys,chain,len,support⟩ := ih
    obtain ⟨v,zs,cz,_,bl,sup⟩ := chain.insertSumExact ((support _).mpr ha) ((support _).mpr hb)
    exact ⟨v,zs,cz,by simp; omega,fun w => by rw [sup,support,List.mem_cons]⟩

/-- Follow a single set bit through the additions, with either input
allowed at a disjoint join. The list records its earlier numerical values. -/
inductive BitPath (gate : Nat → Nat → Prop) : Nat → List Nat → Prop where
  | one : BitPath gate 1 []
  | double : BitPath gate a ps → BitPath gate (a+a) (a::ps)
  | join : BitPath gate a ps → a &&& b=0 → gate a b → BitPath gate (a+b) (a::ps)

theorem BitPath.weaken (path : BitPath gate v ps) (f : ∀ a b, gate a b → gate' a b) :
    BitPath gate' v ps := by
  induction path with
  | one => exact .one
  | double _ ih => exact .double ih
  | join _ dis ok ih => exact .join ih dis (f _ _ ok)

theorem BitPath.upper (path : BitPath gate v ps) :
    ∀ z∈v::ps, z≤v ∧ digitValue 1 z≤digitValue 1 v := by
  induction path with
  | one => simp
  | double _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · have ⟨val,wt⟩ := ih _ hz
      rw [digitValue_double,Nat.one_mul]; omega
  | join _ dis _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · have ⟨val,wt⟩ := ih _ hz
      rw [digitValue_join _ _ _ dis]; omega

theorem BitPath.ordered (path : BitPath gate v ps) (hx : x∈v::ps) (hy : y∈v::ps)
    (lt : digitValue 1 x<digitValue 1 y) : x≤y := by
  induction path with
  | one => simp_all
  | double prev ih | join prev _ _ ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact (BitPath.upper (by constructor <;> assumption) x hx).1
    rcases List.mem_cons.mp hx with rfl|hx
    · have := (prev.upper _ hy).2
      first | rw [digitValue_double,Nat.one_mul] at lt; omega
            | rw [digitValue_join _ _ _ (by assumption)] at lt; omega
    · exact ih hx hy

private theorem Logged.carry (h : Logged t xs d j os) : CarryFree t xs d j := by
  induction h with
  | one => exact .one
  | double _ ha inc ih => exact .double ih ha inc
  | join _ ha hb inc dis ih => exact .join ih ha hb inc dis

/-- When the highest bit reaches the total number of doublings, its path
contains every doubled result. Only join origins can lie off the path. -/
theorem Logged.path (h : Logged t xs d j os) (mem : v∈t::xs) (high : 2^d≤v) :
    ∃ ps, BitPath (fun a b => a+b∈os ∧ b∈t::xs) v ps ∧
      (v::ps ⊆ t::xs) ∧ ∀ z∈t::xs, z∈os ∨ z∈v::ps := by
  induction h generalizing v with
  | one =>
    have := List.mem_singleton.mp mem; subst v
    exact ⟨[],.one,fun _ h => h,fun _ h => Or.inl h⟩
  | @double t xs d j os a prev ha inc ih =>
    have earlier := (Logged.carry prev).width
    have eq : v=a+a := (List.mem_cons.mp mem).resolve_right (fun old => by
      have := earlier _ old; rw [Nat.pow_succ] at high; omega)
    subst v
    obtain ⟨ps,path,inside,all⟩ := ih ha (by rw [Nat.pow_succ] at high; omega)
    refine ⟨a::ps,.double (path.weaken (fun _ _ ok => ⟨ok.1,List.mem_cons_of_mem _ ok.2⟩)),
      ?_,?_⟩
    · exact List.cons_subset_cons _ inside
    · intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inr List.mem_cons_self
      · exact (all _ hz).imp id (List.mem_cons_of_mem _)
  | @join t xs d j os a b prev ha hb inc dis ih =>
    let gate := fun u w : Nat => u+w∈(a+b)::os ∧ w∈(a+b)::t::xs
    have lift : ∀ u w, u+w∈os ∧ w∈t::xs → gate u w :=
      fun _ _ ok => ⟨List.mem_cons_of_mem _ ok.1,List.mem_cons_of_mem _ ok.2⟩
    have step {u w : Nat} (hu : u∈t::xs) (hw : w∈t::xs) (hi : 2^d≤u)
        (eq : u+w=a+b) (di : u &&& w=0) :
        ∃ ps, BitPath gate (a+b) ps ∧ ((a+b)::ps ⊆ (a+b)::t::xs) ∧
          ∀ z∈(a+b)::t::xs, z∈(a+b)::os ∨ z∈(a+b)::ps := by
      obtain ⟨ps,path,inside,all⟩ := ih hu hi
      refine ⟨u::ps,eq ▸ BitPath.join (path.weaken lift) di
        (show gate u w from ⟨eq ▸ List.mem_cons_self,List.mem_cons_of_mem _ hw⟩),
        List.cons_subset_cons _ inside,?_⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inl List.mem_cons_self
      · exact (all _ hz).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
    rcases List.mem_cons.mp mem with rfl|mem
    · by_cases h : 2^d≤a
      · exact step ha hb h rfl dis
      · have : 2^d≤b := by by_cases hb : b<2^d; have := disjoint_width d (by omega : a<2^d) hb dis; omega; omega
        exact step hb ha this (Nat.add_comm _ _) (by rwa [Nat.and_comm])
    · obtain ⟨ps,path,inside,all⟩ := ih mem high
      refine ⟨ps,path.weaken lift,fun z hz => List.mem_cons_of_mem _ (inside hz),?_⟩
      intro z hz; rcases List.mem_cons.mp hz with rfl|hz
      · exact Or.inl List.mem_cons_self
      · exact (all _ hz).imp (List.mem_cons_of_mem _) id

theorem Logged.origin (h : Logged t xs d j os) (member : o∈os)
    (large : 1<digitValue 1 o) :
    ∃ a∈os, ∃ b∈os, ∃ s u, o=2^s*a+2^u*b ∧ (2^s*a) &&& (2^u*b)=0 ∧
      digitValue 1 o=digitValue 1 a+digitValue 1 b ∧ 2^s*a∈t::xs ∧ 2^u*b∈t::xs := by
  induction h with
  | one =>
    have : o=1 := by simpa using member
    rw [this,show digitValue 1 1=1 by decide +kernel] at large; omega
  | double _ _ _ ih =>
    obtain ⟨a,ha,b,hb,s,u,eq,dis,wt,sa,sb⟩ := ih member
    exact ⟨a,ha,b,hb,s,u,eq,dis,wt,List.mem_cons_of_mem _ sa,List.mem_cons_of_mem _ sb⟩
  | @join t xs d j os a b prev ha hb _ dis ih =>
    rcases List.mem_cons.mp member with rfl|old
    · obtain ⟨v,hv,s,eq⟩ := prev.cover _ ha
      obtain ⟨w,hw,u,eq'⟩ := prev.cover _ hb
      subst a; subst b
      exact ⟨v,List.mem_cons_of_mem _ hv,w,List.mem_cons_of_mem _ hw,s,u,rfl,dis,
        by rw [digitValue_join 1 _ _ dis,digitValue_weight_shift,digitValue_weight_shift],List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb⟩
    · obtain ⟨v,hv,w,hw,s,u,eq,di,wt,sa,sb⟩ := ih old
      exact ⟨v,List.mem_cons_of_mem _ hv,w,List.mem_cons_of_mem _ hw,s,u,eq,di,wt,List.mem_cons_of_mem _ sa,List.mem_cons_of_mem _ sb⟩

end Blocks

end Scholz

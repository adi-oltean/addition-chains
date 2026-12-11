import ScholzTranspose
import Mathlib.Data.Nat.Prime.Basic

namespace Scholz.Projection

open Transpose

abbrev Row := Nat × Nat

inductive Trace : Nat → Nat → List Row → Prop where
  | start : Trace 0 0 [(1,0)]
  | add : Trace n e vs → a∈vs → b∈vs → Trace (n+1) e ((a+b)::vs)
  | drop : Trace n e vs → a∈vs → b∈vs → (h=a.1 ∨ h=b.1 ∨ h=0) →
      h+d=a.1+a.2+b.1+b.2 → Trace (n+1) (e+1) ((h,d)::vs)

/-- Each row with a deleted input saves one addition in the retained program. -/
theorem Trace.realize (pg : Trace n e vs) :
    ∃ t xs, Chain t xs ∧ xs.length+e≤n ∧ ∀ v∈vs, v.1=0 ∨ v.1∈t::xs := by
  induction pg with
  | start => exact ⟨1,[],.one,by decide,by simp⟩
  | @add n e vs a b _ ha hb ih =>
    obtain ⟨t,xs,c,len,old⟩ := ih
    have same (mem : (a+b).1=0 ∨ (a+b).1∈t::xs) :
        ∃ u ys, Chain u ys ∧ ys.length+e≤n+1 ∧
          ∀ v∈(a+b)::vs, v.1=0 ∨ v.1∈u::ys :=
      ⟨_,_,c,by omega,by intro v hv; rcases List.mem_cons.mp hv with rfl|hv; exact mem; exact old _ hv⟩
    rcases old a ha with za|ma
    · apply same; simpa [za] using old b hb
    rcases old b hb with zb|mb
    · apply same; simpa [zb] using old a ha
    obtain ⟨u,ys,cy,_,ly,ret,hit⟩ := c.insertSum ma mb
    refine ⟨_,_,cy,by omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact Or.inr hit
    · exact (old _ hv).imp_right (ret _)
  | @drop n e vs a b h d _ ha hb choice _ ih =>
    obtain ⟨t,xs,c,len,old⟩ := ih
    refine ⟨_,_,c,by omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · rcases choice with rfl|rfl|rfl
      · exact old a ha
      · exact old b hb
      · exact Or.inl rfl
    · exact old _ hv

theorem Trace.pristine (pg : Trace n e vs) (clean : e=0) (v) (hv : v∈vs) :
    v.2=0 ∧ 0<v.1 := by
  induction pg generalizing v with
  | start => obtain rfl := List.mem_singleton.mp hv; decide
  | add _ ha hb ih =>
    rcases List.mem_cons.mp hv with rfl|hv
    · obtain ⟨za,pa⟩ := ih clean _ ha
      obtain ⟨zb,pb⟩ := ih clean _ hb
      exact ⟨by simp [za,zb], by change 0<_+_; omega⟩
    · exact ih clean _ hv
  | drop => omega

private def cleanRows (t : Nat) (xs : List Nat) := (t::xs).map (fun x => (x,0))

/-- A single deletion leaves a program linear in the lost operand.
The extra coordinate counts uses of the altered row in every output. -/
private structure Single (n : Nat) (vs : List Row) : Prop where
  witness : ∃ t xs h d r ws, Chain t xs ∧ xs.length+1+r≤n ∧
    (h=0 ∨ h∈t::xs ∧ d∈t::xs) ∧
    Adds ((h,1)::cleanRows t xs) r ws ∧
    ∀ v∈vs, ∃ c, (v.1,c)∈ws ∧ v.2=c*d

private theorem single (pg : Trace n e vs) (one : e=1) : Single n vs := by
  induction pg with
  | start => omega
  | @add n e vs a b _ ha hb ih =>
    obtain ⟨t,xs,h,d,r,ws,c,len,mark,p,read⟩ := (ih one).witness
    obtain ⟨i,hi,ei⟩ := read _ ha
    obtain ⟨j,hj,ej⟩ := read _ hb
    refine ⟨_,_,_,_,_,_,c,by omega,mark,p.add hi hj,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨i+j,List.mem_cons_self,by simp [ei,ej,Nat.add_mul]⟩
    · obtain ⟨q,mem,eq⟩ := read _ hv
      exact ⟨_,List.mem_cons_of_mem _ mem,eq⟩
  | @drop n e vs a b h d prev ha hb choice eq _ =>
    have clean : e=0 := by omega
    obtain ⟨t,xs,c,len,read⟩ := prev.realize
    have avail (v) (hv : v∈vs) : v.1∈t::xs :=
      (read _ hv).resolve_left (prev.pristine clean _ hv).2.ne'
    have da := (prev.pristine clean _ ha).1
    have db := (prev.pristine clean _ hb).1
    have mark : h=0 ∨ h∈t::xs ∧ d∈t::xs := by
      rcases choice with rfl|rfl|z
      · exact Or.inr ⟨avail _ ha,(show d=b.1 by omega) ▸ avail _ hb⟩
      · exact Or.inr ⟨avail _ hb,(show d=a.1 by omega) ▸ avail _ ha⟩
      · exact Or.inl z
    refine ⟨_,_,_,_,0,_,c,by omega,mark,.start,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨1,List.mem_cons_self,by simp⟩
    · exact ⟨0,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,avail _ hv,rfl⟩),
        by simpa using (prev.pristine clean _ hv).1⟩

private abbrev Term := Row × Nat

private abbrev hiTerm (t : Term) := t.1.1*t.2

private abbrev loTerm (t : Term) := t.1.2*t.2

private theorem low_zero (rs : List Term) (reg : ∀ z∈rs, z.1.2=0) :
    (rs.map loTerm).sum=0 := by
  apply List.sum_eq_zero
  intro _ mem
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp mem
  simp [loTerm,reg _ hz]

/-- Two scalar chains and a dot product for the high value. The marked
term is h*m. Replacing h by h+d increases the dot product by exactly p.
The budget includes the marked term and the addition that changes it. -/
def Insertion (H p budget : Nat) : Prop :=
  ∃ a xs b ys h m d, ∃ ts : List Row, Chain a xs ∧ Chain b ys ∧
    h∈a::xs ∧ d∈a::xs ∧ m∈b::ys ∧
    (∀ z∈ts, z.1∈a::xs ∧ z.2∈b::ys) ∧
    h*m+(ts.map (fun z => z.1*z.2)).sum=H ∧ p=m*d ∧
    xs.length+ys.length+ts.length+1≤budget

private theorem Single.decompose (s : Single n vs) (target : (H,p)∈vs)
    (positive : 0<p) (pos : 0<H) :
    (∃ ys, Chain H ys ∧ ys.length+2≤n) ∨ Insertion H p n := by
  obtain ⟨t,xs,h,d,r,ws,c,len,mark,prog,read⟩ := s.witness
  obtain ⟨m,hm,loss⟩ := read _ target
  change p=m*d at loss
  have nz : m≠0 := by rintro rfl; simp at loss; exact positive.ne' loss
  obtain ⟨q,us,ds,rev,bound,uniq,ks,ws',score⟩ := transpose prog (B:=Nat)
    [((H,m),1)] (regs:=[1]) (by simpa) (by simp)
  obtain ⟨u,ys,cy,ly,keep⟩ := execute rev Chain.one (by simp)
  have high : (ds.map hiTerm).sum=H := by simpa [hiTerm,nsmul_eq_mul] using score (AddMonoidHom.fst Nat Nat)
  have low : (ds.map loTerm).sum=m := by simpa [loTerm,nsmul_eq_mul] using score (AddMonoidHom.snd Nat Nat)
  have normal (z : Term) (hz : z∈ds) (other : z.1≠(h,1)) :
      z.1.1∈t::xs ∧ z.1.2=0 := by
    have mem := (List.mem_cons.mp (ks _ hz)).resolve_left other
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    rw [←eq]; exact ⟨hx,rfl⟩
  obtain ⟨a,hit⟩ : ∃ a, ((h,1),a)∈ds := by
    by_contra! no
    apply nz
    rw [←low]
    apply low_zero
    intro z hz
    exact (normal z hz (by intro eq; exact no z.2 (eq ▸ hz : ((h,1),z.2)∈ds))).2
  let rest := ds.erase ((h,1),a)
  have perm : ds.Perm (((h,1),a)::rest) := List.perm_cons_erase hit
  have distinct := (perm.map Prod.fst).nodup_iff.mp uniq
  have clean (z : Term) (hz : z∈rest) := normal z (List.mem_of_mem_erase hz)
    (fun eq => (List.nodup_cons.mp distinct).1 (List.mem_map.mpr ⟨z,hz,eq⟩))
  have eq_a : m=a := by
    rw [←low,(perm.map loTerm).sum_eq,List.map_cons,List.sum_cons,low_zero rest (fun z hz => (clean z hz).2)]
    simp [loTerm]
  subst a
  let ts := rest.map (fun z => (z.1.1,z.2))
  have vals (x : Row) (hx : x∈ts) : x.1∈t::xs ∧ x.2∈u::ys := by
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact ⟨(clean z hz).1,keep _ (ws' _ (List.mem_of_mem_erase hz))⟩
  have total : h*m+(ts.map (fun z => z.1*z.2)).sum=H := by
    simpa [ts,Function.comp_def,hiTerm] using (perm.map hiTerm).sum_eq.symm.trans high
  have memM := keep _ (ws' _ hit)
  have room : xs.length+ys.length+ts.length+1≤n := by
    have := perm.length_eq
    simp only [List.length_cons,List.length_nil,List.length_map,ts] at *
    omega
  rcases mark with rfl|⟨hh,hd⟩
  · simp only [Nat.zero_mul,Nat.zero_add] at total
    obtain ⟨zs,cz,lz⟩ := dot_upper c cy ts (fun z hz => (vals z hz).1)
      (fun z hz => (vals z hz).2) total pos
    exact Or.inl ⟨_,cz,by omega⟩
  exact Or.inr ⟨_,_,_,_,_,_,_,_,c,cy,hh,hd,memM,vals,total,loss,room⟩

/-- Either the projected program saves two additions or a marked dot
product accounts for the entire change. -/
theorem Trace.decompose (pg : Trace n e vs) (target : (H,p)∈vs)
    (positive : 0<p) (pos : 0<H) :
    (∃ ys, Chain H ys ∧ ys.length+2≤n) ∨ Insertion H p n := by
  by_cases clean : e=0
  · exact False.elim (positive.ne' (pg.pristine clean _ target).1)
  by_cases one : e=1
  · exact (single pg one).decompose target positive pos
  obtain ⟨t,xs,c,len,read⟩ := pg.realize
  obtain ⟨ys,k,seg⟩ := c.cut ((read _ target).resolve_left pos.ne')
  exact Or.inl ⟨_,seg.start_chain,by have := seg.length; omega⟩

private theorem Insertion.checkpoint (ins : Insertion H p n) (pos : 0<H) (S : Nat → Prop)
    (factor : ∀ a b, p=a*b → (S a ∧ a≤H) ∨ (S b ∧ b≤H)) :
    ∃ ys, Chain H ys ∧ ys.length+1≤n ∧ ∃ z, S z ∧ z∈H::ys := by
  obtain ⟨t,xs,u,ys,h,m,d,ts,c,cy,hh,hd,memM,vals,total,loss,room⟩ := ins
  let all := (h,m)::ts
  have sum : (all.map (fun z => z.1*z.2)).sum=H := total
  have available (z : Row) (hz : z∈all) : z.1∈t::xs ∧ z.2∈u::ys := by
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ⟨hh,memM⟩
    · exact vals z hz
  have combine {v w z : Nat} {as bs : List Nat} (cv : Chain v as) (cw : Chain w bs)
      (terms : List Row) (cost : as.length+bs.length+terms.length≤n)
      (mem : ∀ z∈terms, z.1∈v::as ∧ z.2∈w::bs)
      (eq : (terms.map (fun z => z.1*z.2)).sum=H) (saved : z∈w::bs) (accept : S z) (small : z≤H) :
      ∃ zs, Chain H zs ∧ zs.length+1≤n ∧ ∃ x, S x ∧ x∈H::zs := by
    obtain ⟨zs,cz,lz,ret⟩ := dot_keep cv cw terms (fun z hz => (mem z hz).1)
      (fun z hz => (mem z hz).2) eq pos
    exact ⟨_,cz,by omega,_,accept,ret _ saved small⟩
  rcases factor m d loss with ⟨keepM,small⟩|⟨keepD,small⟩
  · exact combine c cy all (by simpa [all,Nat.add_assoc] using room) available sum memM keepM small
  · refine combine cy c (all.map Prod.swap) (by simpa [all,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using room)
      ?_ ?_ hd keepD small
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact ⟨(available y hy).2,(available y hy).1⟩
    · simpa [Function.comp_def,Nat.mul_comm] using sum

/-- In a single deletion the loss factors as the removed operand times its
multiplicity. The forward and transposed chains can retain either factor.
A predicate selecting a factor in each possible factorization therefore
gives a checkpoint in the retained chain. -/
theorem Trace.factor_loss (pg : Trace n e vs) (target : (H,p)∈vs)
    (positive : 0<p) (pos : 0<H) (S : Nat → Prop)
    (factor : ∀ a b, p=a*b → (S a ∧ a≤H) ∨ (S b ∧ b≤H)) :
    ∃ ys, Chain H ys ∧ (ys.length+2≤n ∨ ys.length+1≤n ∧ ∃ z, S z ∧ z∈H::ys) := by
  rcases pg.decompose target positive pos with ⟨ys,c,len⟩|ins
  · exact ⟨_,c,Or.inl len⟩
  · obtain ⟨ys,c,keep⟩ := ins.checkpoint pos S factor
    exact ⟨_,c,Or.inr keep⟩

end Scholz.Projection

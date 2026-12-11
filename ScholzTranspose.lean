import ScholzCircuit
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Perm.Subperm

/-! Transposition of addition programs in the sense of Jorge Olivos,
“On vectorial addition chains”, Journal of Algorithms 2 (1981), 13–21. -/
namespace Scholz.Transpose

/-- An addition program can use any initial registers and reuse any result. -/
inductive Adds {A : Type*} [Add A] (base : List A) : Nat → List A → Prop where
  | start : Adds base 0 base
  | add : Adds base r xs → a∈xs → b∈xs → Adds base (r+1) ((a+b)::xs)

theorem Adds.keeps [Add A] (p : Adds base r (xs : List A)) (h : a∈base) : a∈xs := by
  induction p with
  | start => exact h
  | add _ _ _ ih => exact List.mem_cons_of_mem _ ih

theorem Adds.thenAdd [Add A] (p : Adds base r (xs : List A)) (q : Adds xs k ys) :
    Adds base (r+k) ys := by
  induction q with
  | start => simpa using p
  | add _ a b ih => exact ih.add a b

theorem ofChain (c : Chain n xs) : Adds [1] xs.length (n::xs) := by
  induction c with
  | one => exact .start
  | add _ ha hb _ ih => exact ih.add ha hb

/-- Scalar programs can be executed in increasing order alongside an
existing ordinary chain, including when operands or sums coincide. -/
theorem execute (p : Adds base r vs) (c : Chain n xs) (ready : ∀ a∈base, a∈n::xs) :
    ∃ t ys, Chain t ys ∧ ys.length≤xs.length+r ∧ ∀ v∈vs, v∈t::ys := by
  induction p with
  | start => exact ⟨n,xs,c,by omega,ready⟩
  | add _ ha hb ih =>
    obtain ⟨t,zs,cz,len,old⟩ := ih
    obtain ⟨u,ys,cy,_,step,keep,new⟩ := cz.insertSum (old _ ha) (old _ hb)
    refine ⟨u,ys,cy,by omega,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact new
    · exact keep _ (old _ mem)

section Reverse

variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

private def weighted (f : A →+ Nat) : List (A×B) → B
  | [] => 0
  | (a,b)::ts => f a • b + weighted f ts

private def labels [DecidableEq A] (a : A) (ts : List (A×B)) :=
  (ts.filter (fun t => t.1=a)).map Prod.snd

private def rest [DecidableEq A] (a : A) (ts : List (A×B)) :=
  ts.filter (fun t => t.1≠a)

omit [AddCommMonoid A] [AddCommMonoid B] in
private theorem split_length [DecidableEq A] (a : A) (ts : List (A×B)) :
    (labels a ts).length+(rest a ts).length=ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.1=a <;> simp [labels,rest,h] at * <;> omega

private theorem split_weight [DecidableEq A] (f : A →+ Nat) (a : A) (ts : List (A×B)) :
    weighted f ts=f a • (labels a ts).sum+weighted f (rest a ts) := by
  induction ts with
  | nil => simp [weighted,labels,rest]
  | cons t ts ih =>
    obtain ⟨x,b⟩ := t
    by_cases h : x=a
    · subst x
      simpa [weighted,labels,rest,nsmul_add,add_assoc] using congrArg (f a • b + ·) ih
    · simp [weighted,labels,rest,h] at ih ⊢
      rw [ih]; ac_rfl

omit [AddCommMonoid A] [AddCommMonoid B] in
private theorem label_mem [DecidableEq A] {a : A} {ts : List (A×B)} (mem : b∈labels a ts) :
    (a,b)∈ts := by
  obtain ⟨⟨u,v⟩,hv,rfl⟩ := List.mem_map.mp mem
  obtain ⟨ht,eq⟩ := List.mem_filter.mp hv
  simpa using (show u=a from of_decide_eq_true eq) ▸ ht

private theorem combined (bs : List B) (used : bs≠[]) (ready : ∀ b∈bs, b∈regs) :
    ∃ q us, Adds regs q us ∧ bs.sum∈us ∧ q+1≤bs.length := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    by_cases empty : bs=[]
    · subst bs
      exact ⟨0,regs,.start,by simpa using ready b (by simp),by simp⟩
    · obtain ⟨q,us,p,sum,len⟩ := ih empty (fun v h => ready v (by simp [h]))
      exact ⟨q+1,_,p.add (p.keeps (ready b (by simp))) sum,by simp,by simp; omega⟩

/-- Pull a list of requested weighted outputs back to the inputs.
All weights are constructed from the supplied registers. -/
private theorem pull [DecidableEq A] (p : Adds base r (xs : List A)) (ts : List (A×B))
    (keys : ∀ t∈ts, t.1∈xs) (weights : ∀ t∈ts, t.2∈regs) :
    ∃ q us tasks, Adds regs q us ∧ q+tasks.length≤r+ts.length ∧
      (∀ t∈tasks, t.1∈base) ∧ (∀ t∈tasks, t.2∈us) ∧
      ∀ f : A →+ Nat, weighted f tasks=weighted f ts := by
  induction p generalizing ts regs with
  | start => exact ⟨0,regs,ts,.start,by omega,keys,weights,fun _ => rfl⟩
  | @add r xs a b p ha hb ih =>
    let other := rest (a+b) ts
    let bs := labels (a+b) ts
    have old (t : A×B) (h : t∈other) : t∈ts ∧ t.1≠a+b := by
      simpa [other,rest] using List.mem_filter.mp h
    have key (t : A×B) (h : t∈other) := (List.mem_cons.mp (keys t (old t h).1)).resolve_left (old t h).2
    have split := split_length (a+b) ts
    change bs.length+other.length=ts.length at split
    by_cases empty : bs=[]
    · obtain ⟨q,us,ds,prog,len,ks,ws,ev⟩ := ih other key (fun t h => weights t (old t h).1)
      refine ⟨q,us,ds,prog,by omega,ks,ws,?_⟩
      intro f
      have eq := split_weight f (a+b) ts
      change weighted f ts=f (a+b) • bs.sum+weighted f other at eq
      simpa [empty] using (ev f).trans (by simpa [empty] using eq.symm)
    · obtain ⟨v,vs,pre,total,paid⟩ := combined bs empty (fun x h => weights _ (label_mem h))
      let todo := (a,bs.sum)::(b,bs.sum)::other
      have keys' : ∀ t∈todo, t.1∈xs := by
        intro t h
        rcases List.mem_cons.mp h with rfl|h
        · exact ha
        rcases List.mem_cons.mp h with rfl|h
        · exact hb
        · exact key _ h
      have weights' : ∀ t∈todo, t.2∈vs := by
        intro t h
        rcases List.mem_cons.mp h with rfl|h
        · exact total
        rcases List.mem_cons.mp h with rfl|h
        · exact total
        · exact pre.keeps (weights _ (old _ h).1)
      obtain ⟨q,us,ds,prog,len,ks,ws,ev⟩ := ih todo keys' weights'
      refine ⟨v+q,us,ds,pre.thenAdd prog,by simp [todo] at len; omega,ks,ws,?_⟩
      intro f
      rw [ev f,split_weight f (a+b) ts]
      simp [todo,other,bs,weighted,add_nsmul,add_assoc]

/-- Combine the requests for each distinct root once. The addition count
is bounded by the reduction in the number of outstanding requests. -/
private theorem consolidate [DecidableEq A] (ts : List (A×B)) (weights : ∀ t∈ts, t.2∈regs) :
    ∃ q us, ∃ ds : List (A×B), Adds regs q us ∧ q+ds.length≤ts.length ∧ (ds.map Prod.fst).Nodup ∧
      (∀ t∈ds, t.1∈ts.map Prod.fst) ∧ (∀ t∈ds, t.2∈us) ∧
      ∀ f : A →+ Nat, weighted f ds=weighted f ts := by
  cases ts with
  | nil => exact ⟨0,regs,[],.start,by simp,by simp,by simp,by simp,fun _ => rfl⟩
  | cons t ts =>
    obtain ⟨a,b⟩ := t
    let other := rest a ts
    let bs := b::labels a ts
    have old {t : A×B} (h : t∈other) : t∈ts ∧ t.1≠a := by
      simpa [other,rest] using List.mem_filter.mp h
    have split := split_length a ts
    obtain ⟨v,vs,pre,one,size⟩ := combined bs (by simp [bs]) (by
      intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact weights (a,x) (by simp)
      · exact weights (a,x) (List.mem_cons_of_mem _ (label_mem h)))
    have less : other.length<((a,b)::ts).length := by change (rest a ts).length < ts.length+1; omega
    obtain ⟨q,us,ds,prog,len,unique,ks,ws,ev⟩ := consolidate other
      (fun t h => pre.keeps (weights t (List.mem_cons_of_mem _ (old h).1)))
    have back {t : A×B} (h : t∈ds) : t.1∈ts.map Prod.fst ∧ t.1≠a := by
      obtain ⟨u,hu,eq⟩ := List.mem_map.mp (ks t h)
      exact ⟨List.mem_map.mpr ⟨u,(old hu).1,eq⟩,eq ▸ (old hu).2⟩
    refine ⟨v+q,us,(a,bs.sum)::ds,pre.thenAdd prog,?_,?_,?_,?_,?_⟩
    · simp only [List.length_cons]
      change v+1≤(labels a ts).length+1 at size
      dsimp [other] at len
      omega
    · simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,unique⟩
      rintro h
      obtain ⟨t,mem,eq⟩ := List.mem_map.mp h
      exact (back mem).2 eq
    · intro t h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (back h).1
    · intro t h
      rcases List.mem_cons.mp h with rfl|h
      · exact prog.keeps one
      · exact ws _ h
    · intro f
      simp only [weighted,ev f,bs,List.sum_cons,nsmul_add]
      rw [split_weight f a ts,add_assoc]
termination_by ts.length

/-- Transpose a program with arbitrary input registers and weighted
outputs. Each used input receives one weight. Both programs give the
same linear combination for every additive evaluation of the inputs. -/
theorem transpose [DecidableEq A] (p : Adds base r (xs : List A)) (ts : List (A×B))
    (keys : ∀ t∈ts, t.1∈xs) (weights : ∀ t∈ts, t.2∈regs) :
    ∃ q us, ∃ ds : List (A×B), Adds regs q us ∧ q+ds.length≤r+ts.length ∧ (ds.map Prod.fst).Nodup ∧
      (∀ t∈ds, t.1∈base) ∧ (∀ t∈ds, t.2∈us) ∧
      ∀ f : A →+ Nat, (ds.map (fun t => f t.1 • t.2)).sum=(ts.map (fun t => f t.1 • t.2)).sum := by
  obtain ⟨q,vs,ks,pre,bound,baseKeys,kw,score⟩ := pull p ts keys weights
  obtain ⟨r,us,ds,prog,len,uniq,dk,dw,ev⟩ := consolidate ks kw
  have expand (f : A →+ Nat) (zs : List (A×B)) :
      (zs.map (fun t => f t.1 • t.2)).sum=weighted f zs := by
    induction zs with
    | nil => rfl
    | cons z zs ih => simp [weighted,ih]
  refine ⟨q+r,us,ds,pre.thenAdd prog,by omega,uniq,?_,dw,?_⟩
  · intro t h
    obtain ⟨u,hu,eq⟩ := List.mem_map.mp (dk t h)
    exact eq ▸ baseKeys u hu
  · intro f
    simpa only [expand] using (ev f).trans (score f)

end Reverse

/-- Build a weighted sum by reversing the scalar program that supplied
its coefficients. The other summands can belong to any commutative
additive monoid, including vectors. -/
theorem linear_form [AddCommMonoid B] (p : Adds [1] r xs) (ts : List (Nat×B))
    (keys : ∀ t∈ts, t.1∈xs) (weights : ∀ t∈ts, t.2∈regs)
    (positive : (ts.map (fun t => t.1 • t.2)).sum≠0) :
    ∃ q us, Adds regs q us ∧ q+1≤r+ts.length ∧ (ts.map (fun t => t.1 • t.2)).sum∈us := by
  obtain ⟨q,us,ds,prog,bound,uniq,ks,ws,ev⟩ := transpose p ts keys weights
  have score := ev (AddMonoidHom.id Nat)
  simp only [AddMonoidHom.id_apply] at score
  cases ds with
  | nil => simp at score; exact False.elim (positive score.symm)
  | cons t ds =>
    have one : t.1=1 := List.mem_singleton.mp (ks t List.mem_cons_self)
    have nil : ds=[] := by
      cases ds with
      | nil => rfl
      | cons u ds =>
        have eq : u.1=1 := List.mem_singleton.mp (ks u (by simp))
        simp [eq,one] at uniq
    subst ds
    simp [one,one_nsmul] at score
    exact ⟨q,us,prog,by simpa using bound,score ▸ ws t List.mem_cons_self⟩

theorem dot_keep (ca : Chain a xs) (cb : Chain b ys) (ts : List (Nat×Nat))
    (coeff : ∀ t∈ts, t.1∈a::xs) (values : ∀ t∈ts, t.2∈b::ys)
    (eq : (ts.map (fun t => t.1*t.2)).sum=n) (pos : 0<n) :
    ∃ zs, Chain n zs ∧ zs.length+1≤xs.length+ys.length+ts.length ∧
      ∀ v∈b::ys, v≤n → v∈n::zs := by
  have scalar (t : Nat×Nat) : t.1 • t.2=t.1*t.2 := rfl
  obtain ⟨q,us,p,bound,mem⟩ := linear_form (ofChain ca) ts coeff values (by simpa [scalar,eq] using Nat.ne_of_gt pos)
  simp only [scalar,eq] at mem
  obtain ⟨v,vs,c,len,keep⟩ := execute p cb (fun _ h => h)
  obtain ⟨zs,j,cut⟩ := c.cut (keep n mem)
  refine ⟨zs,cut.start_chain,by have := cut.length; omega,?_⟩
  intro u hu bound
  rcases lt_or_eq_of_le bound with small|rfl
  · exact cut.earlier small (keep _ (p.keeps hu))
  · exact List.mem_cons_self

/-- The simultaneous addition-sequence bound used in Clift's
factorization method. The scalar programs may repeat target entries. -/
theorem dot_upper (ca : Chain a xs) (cb : Chain b ys) (ts : List (Nat×Nat))
    (coeff : ∀ t∈ts, t.1∈a::xs) (values : ∀ t∈ts, t.2∈b::ys)
    (eq : (ts.map (fun t => t.1*t.2)).sum=n) (pos : 0<n) :
    ∃ zs, Chain n zs ∧ zs.length+1≤xs.length+ys.length+ts.length := by
  obtain ⟨zs,c,len,_⟩ := dot_keep ca cb ts coeff values eq pos
  exact ⟨zs,c,len⟩

end Scholz.Transpose

import ScholzDigits
import Scholz
import ScholzCircuit

namespace Scholz

namespace OddSeed

/-- The number of additions of unequal operands in a particular derivation. -/
inductive Steps : Nat → List Nat → Nat → Prop where
  | one : Steps 1 [] 0
  | double : Steps t xs j → a∈t::xs → t<a+a → Steps (a+a) (t::xs) j
  | join : Steps t xs j → a∈t::xs → b∈t::xs → a≠b → t<a+b → Steps (a+b) (t::xs) (j+1)

theorem Steps.chain (h : Steps t xs j) : Chain t xs := by
  induction h with
  | one => exact .one
  | double _ ha inc ih => exact .add ih ha ha inc
  | join _ ha hb _ inc ih => exact .add ih ha hb inc

theorem counted (h : Chain t xs) : ∃ j, Steps t xs j := by
  induction h with
  | one => exact ⟨_,.one⟩
  | @add t xs a b _ ha hb inc ih =>
    obtain ⟨j,h⟩ := ih
    by_cases eq : a=b
    · subst b; exact ⟨j,.double h ha inc⟩
    · exact ⟨j+1,.join h ha hb eq inc⟩

private theorem CircuitRuns.extendRow (prog : CircuitRuns rows cost) (mem : row∈rows) :
    ∃ next, CircuitRuns next (cost+1) ∧ next.map Row.base=rows.map Row.base ∧
      ∀ v, Available next v ↔ Available rows v ∨ v=row.top+row.top := by
  let more (r : Row) : Row := ⟨r.base,r.doubles+1⟩
  have extra (r : Row) : (more r).atShift (r.doubles+1)=r.top+r.top := by
    simp [more,Row.atShift,Row.top,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
  have cons (r : Row) (rs : List Row) (x : Nat) :
      Available (r::rs) x ↔ (∃ k≤r.doubles,r.atShift k=x) ∨ Available rs x := by
    constructor
    · rintro ⟨q,h,k,le,eq⟩
      rcases List.mem_cons.mp h with rfl|h
      · exact Or.inl ⟨k,le,eq⟩
      · exact Or.inr ⟨q,h,k,le,eq⟩
    · rintro (⟨k,le,eq⟩|⟨q,h,k,le,eq⟩)
      · exact ⟨r,List.mem_cons_self,k,le,eq⟩
      · exact ⟨q,List.mem_cons_of_mem _ h,k,le,eq⟩
  have increment (r : Row) (rs : List Row) (v : Nat) :
      Available (more r::rs) v ↔ Available (r::rs) v ∨ v=r.top+r.top := by
    rw [cons,cons]
    constructor
    · rintro (⟨k,le,eq⟩|old)
      · by_cases h : k≤r.doubles
        · exact Or.inl (.inl ⟨k,h,eq⟩)
        · change k≤r.doubles+1 at le
          rw [show k=r.doubles+1 by omega,extra] at eq; exact Or.inr eq.symm
      · exact Or.inl (.inr old)
    · rintro ((⟨k,le,eq⟩|old)|rfl)
      · exact Or.inl ⟨k,Nat.le_trans le (Nat.le_succ _),eq⟩
      · exact Or.inr old
      · exact Or.inl ⟨_,Nat.le_refl _,extra _⟩
  induction prog with
  | start d =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨_,.start (d+1),rfl,increment ⟨1,d⟩ []⟩
  | @add rows cost a b d prev ha hb ih =>
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨_,.add (d+1) prev ha hb,rfl,increment ⟨a+b,d⟩ rows⟩
    · obtain ⟨tail,new,base,keep⟩ := ih old
      refine ⟨_,show CircuitRuns (⟨a+b,d⟩::tail) (cost+1+d+1) from
        (by rw [show cost+1+d+1=cost+1+1+d by omega]
            exact .add d new ((keep _).mpr (.inl ha)) ((keep _).mpr (.inl hb))),
        by simp [base],?_⟩
      intro v; rw [cons,cons,keep]; grind

/-- Every ordinary derivation has an exact row representation. The row
bases are the initial 1 and the results of its unequal-operand additions. -/
theorem Steps.rows (h : Steps t xs j) :
    ∃ rows, CircuitRuns rows xs.length ∧ rows.length=j+1 ∧
      (∀ v, Available rows v ↔ v∈t::xs) ∧ (t%2=1 → (rows.map Row.base).head?=some t) := by
  induction h with
  | one =>
    refine ⟨[⟨1,0⟩],.start 0,rfl,?_,by simp⟩
    intro v
    constructor
    · rintro ⟨r,hr,k,h,eq⟩; obtain rfl := List.mem_singleton.mp hr
      change k≤0 at h; obtain rfl := Nat.eq_zero_of_le_zero h
      exact List.mem_singleton.mpr eq.symm
    · rintro h; obtain rfl := List.mem_singleton.mp h
      exact ⟨_,List.mem_cons_self,0,Nat.le_refl _,rfl⟩
  | @double t xs j a prev ha inc ih =>
    obtain ⟨rows,prog,len,mem,_⟩ := ih
    obtain ⟨row,hr,k,le,eq⟩ := (mem _).mpr ha
    have top : k=row.doubles := by
      by_cases small : k<row.doubles
      · have avail : Available rows (a+a) := ⟨row,hr,k+1,by omega,by
          rw [←eq]; simp [Row.atShift,Nat.pow_succ,Nat.mul_two,Nat.add_mul]⟩
        have := prev.chain.max_entry _ ((mem _).mp avail); omega
      · omega
    have atTop : row.top=a := by simpa [Row.top,top] using eq
    obtain ⟨next,pr,bases,sup⟩ := CircuitRuns.extendRow prog hr
    exact ⟨next,pr,by have := congrArg List.length bases; simp at this; omega,
      fun v => by rw [sup,mem,atTop]; simp only [List.mem_cons]; grind,by omega⟩
  | @join t xs j a b prev ha hb _ inc ih =>
    obtain ⟨rows,prog,len,mem,_⟩ := ih
    refine ⟨⟨a+b,0⟩::rows,.add 0 prog ((mem _).mpr ha) ((mem _).mpr hb),by simp [len],?_,by simp⟩
    intro z; constructor
    · rintro ⟨r,hr,k,le,eq⟩
      rcases List.mem_cons.mp hr with rfl|old
      · change k≤0 at le; obtain rfl := Nat.eq_zero_of_le_zero le
        exact List.mem_cons.mpr (.inl (by simpa [Row.atShift] using eq.symm))
      · exact List.mem_cons_of_mem _ ((mem _).mp ⟨r,old,k,le,eq⟩)
    · rintro h; rcases List.mem_cons.mp h with rfl|old
      · exact ⟨_,List.mem_cons_self,0,Nat.le_refl _,by simp [Row.atShift]⟩
      · obtain ⟨r,hr,k,le,eq⟩ := (mem _).mpr old
        exact ⟨r,List.mem_cons_of_mem _ hr,k,le,eq⟩

/-- Twice the growth bound for successive unequal additions. The entries
are consecutive Fibonacci numbers, starting at 2 and 1. -/
def fibPair : Nat → Nat × Nat
  | 0 => (2,1)
  | j+1 => let (x,y) := fibPair j; (x+y,x)

private theorem fibRatio (j : Nat) : (fibPair j).2≤(fibPair j).1 ∧
    (fibPair j).1≤(fibPair j).2+(fibPair j).2 := by
  induction j with
  | zero => decide
  | succ j ih => simp only [fibPair]; omega

private theorem before_max (h : Chain t xs) (mem : v∈xs) : v≤xs.headD 0 := by
  cases h with
  | one => simp at mem
  | add prev _ _ _ => exact prev.max_entry _ mem

/-- With d doublings and j unequal additions, twice the largest entry is
at most 2^d F(j+3). The second-largest entry has F(j+2) in this bound. -/
theorem Steps.growth (h : Steps t xs j) : j≤xs.length ∧
    2*t ≤ 2^(xs.length-j)*(fibPair j).1 ∧
    2*xs.headD 0 ≤ 2^(xs.length-j)*(fibPair j).2 := by
  induction h with
  | one => decide
  | @double t xs j a prev ha _ ih =>
    obtain ⟨count,head,_⟩ := ih
    have small := prev.chain.max_entry a ha
    have ratio := Nat.mul_le_mul_left (2^(xs.length-j)) (fibRatio j).2
    rw [Nat.mul_add] at ratio
    simp only [List.length_cons,List.headD_cons,show xs.length+1-j=xs.length-j+1 by omega,
      Nat.pow_succ,Nat.mul_right_comm (2^(xs.length-j)) 2]
    omega
  | @join t xs j a b prev ha hb different _ ih =>
    obtain ⟨count,head,second⟩ := ih
    have boundA := prev.chain.max_entry a ha
    have boundB := prev.chain.max_entry b hb
    have earlier : a∈xs ∨ b∈xs := by simp only [List.mem_cons] at ha hb; grind
    have cap : a+b≤t+xs.headD 0 := by
      rcases earlier with mem|mem <;> have := before_max prev.chain mem <;> omega
    simp only [List.length_cons,List.headD_cons,Nat.add_sub_add_right,fibPair,Nat.mul_add]
    omega

end OddSeed

end Scholz

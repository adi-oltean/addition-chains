import ScholzDigits

namespace Scholz

theorem Chain.insertRun (c : Chain t xs) (ha : a∈t::xs) (k : Nat) :
    ∃ u ys, Chain u ys ∧ ys.length≤xs.length+k ∧ (∀ v∈t::xs, v∈u::ys) ∧
      ∀ s≤k, 2^s*a∈u::ys := by
  induction k with
  | zero => exact ⟨_,_,c,by simp,fun _ h => h,by simpa only [Nat.le_zero,Nat.pow_zero,Nat.one_mul,forall_eq] using ha⟩
  | succ k ih =>
    obtain ⟨u,ys,cy,length,kept,shifts⟩ := ih
    obtain ⟨v,zs,cz,_,len,h,saved⟩ := cy.insertSum (shifts _ (Nat.le_refl k)) (shifts _ (Nat.le_refl k))
    refine ⟨_,_,cz,by omega,fun z hz => h z (kept z hz),?_⟩
    intro s hs
    by_cases eq : s=k+1
    · simpa [eq,Nat.pow_succ,Nat.mul_two,Nat.add_mul] using saved
    · exact h _ (shifts _ (by omega))

/-- Generate one row per join. The initial row contains the powers of two. -/
inductive CircuitRuns : List Row → Nat → Prop where
  | start (d : Nat) : CircuitRuns [⟨1,d⟩] d
  | add {rows cost a b} (d : Nat) : CircuitRuns rows cost →
      Available rows a → Available rows b → CircuitRuns (⟨a+b,d⟩::rows) (cost+1+d)

namespace ShiftGraph

/-- A chosen edge joins an earlier vertex to a later one with a binary shift. -/
structure Edge where
  src : Nat
  dst : Nat
  shift : Nat
  deriving DecidableEq, Repr

def spend (cap : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => spend cap n + cap n

/-- A potential p shifts the value computed at each vertex. An edge now uses
shift s+p(dst)-p(src). Feasibility permits all the operands to be read from
the rows with the supplied capacities. -/
def Fits (p cap : Nat → Nat) (e : Edge) : Prop :=
  p e.src ≤ e.shift+p e.dst ∧ e.shift+p e.dst ≤ p e.src+cap e.src

/-- An addition graph with an integer value at each vertex. Edge labels
specify shifts of the earlier operands before each addition. -/
structure Assembly (r : Nat) where
  value : Nat → Nat
  parent : Nat → Bool → Nat
  label : Nat → Bool → Nat
  one : value 0=1
  previous : ∀ j, 0<j → j≤r → ∀ b, parent j b<j
  sum : ∀ j, 0<j → j≤r →
    value j=2^(label j false)*value (parent j false)+2^(label j true)*value (parent j true)

def Assembly.edge (g : Assembly r) (j : Nat) (b : Bool) : Edge := ⟨g.parent j b,j,g.label j b⟩

/-- Feasible shift assignments produce genuine ordinary addition chains,
even for circuits with carries or rows generated out of numerical order. -/
theorem Assembly.realize (g : Assembly r) (p cap : Nat → Nat) (root : p 0=0) (final : p r=0)
    (fits : ∀ j, 0<j → j≤r → ∀ b, Fits p cap (g.edge j b)) :
    ∃ xs, Chain (g.value r) xs ∧ xs.length≤r+spend cap r := by
  let birth := fun i => 2^(p i)*g.value i
  have build (k : Nat) (bound : k≤r) : ∃ t xs, Chain t xs ∧ xs.length≤k+spend cap k ∧
      birth k∈t::xs ∧ ∀ i<k, ∀ s≤cap i, 2^s*birth i∈t::xs := by
    induction k with
    | zero => exact ⟨_,_,Chain.one,by simp [spend],by simp [birth,g.one,root],by simp⟩
    | succ k ih =>
      obtain ⟨t,xs,c,len,head,older⟩ := ih (by omega)
      obtain ⟨u,ys,cy,bound',keep,shifts⟩ := c.insertRun head (cap k)
      have avail : ∀ i<k+1, ∀ s≤cap i, 2^s*birth i∈u::ys := by
        intro i lt s hs
        by_cases eq : i=k
        · subst i; exact shifts s hs
        · exact keep _ (older i (by omega) s hs)
      let operand := fun b => 2^(g.label (k+1) b + p (k+1)) * g.value (g.parent (k+1) b)
      have read (b : Bool) : operand b∈u::ys := by
        let i := g.parent (k+1) b
        let s := g.label (k+1) b+p (k+1)
        have f := fits (k+1) (by omega) bound b
        change p i≤s ∧ s≤p i+cap i at f
        have mark := avail i (g.previous _ (by omega) bound b) (s-p i) (by omega)
        simpa only [birth,←Nat.mul_assoc,←Nat.pow_add,show s-p i+p i=s by omega] using mark
      obtain ⟨v,zs,cz,_,bl,preserve,save⟩ := cy.insertSum (read false) (read true)
      have eq : birth (k+1)=operand false+operand true := by
        simp only [birth,operand,g.sum (k+1) (by omega) bound,Nat.mul_add,Nat.pow_add,
          Nat.mul_assoc,Nat.mul_left_comm]
      exact ⟨_,_,cz,by simp only [spend]; omega,eq ▸ save,fun i hi s hs => preserve _ (avail i hi s hs)⟩
  obtain ⟨u,ys,cy,len,top,_⟩ := build r (Nat.le_refl _)
  have mem : g.value r∈u::ys := by simpa [birth,final] using top
  obtain ⟨xs,k,cut⟩ := cy.cut mem
  exact ⟨xs,cut.start_chain,by have := cut.length; omega⟩

end ShiftGraph

end Scholz

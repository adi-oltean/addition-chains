import ScholzPrimeProjection
import ScholzTightCarry

namespace Scholz.Projection

open FreeShift ShiftGraph

def scale (s : Nat) (v : Row) : Row := (2^s*v.1,2^s*v.2)

def RowStep (a b v : Row) : Prop :=
  v=a+b ∨ ((v.1=a.1 ∨ v.1=b.1 ∨ v.1=0) ∧ v.1+v.2=a.1+a.2+b.1+b.2)

private theorem run (pg : Trace n e vs) (hv : v∈vs) (s : Nat) :
    ∃ ws, Trace (n+s) e ws ∧ (∀ x∈vs, x∈ws) ∧ ∀ h≤s, scale h v∈ws := by
  induction s with
  | zero => exact ⟨_,pg,fun _ hx => hx,by simp [scale,hv]⟩
  | succ s ih =>
    obtain ⟨ws,p,old,sh⟩ := ih
    refine ⟨_,p.add (sh s le_rfl) (sh s le_rfl),fun x hx => List.mem_cons_of_mem _ (old _ hx),?_⟩
    intro h le
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · have eq : scale (s+1) v=scale s v+scale s v := by
        ext <;> simp [scale,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
      rw [eq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sh _ (by omega))

/-- Expand each row's paid doublings and both of its operand choices into an
ordinary program carrying the retained and lost values in separate coordinates. -/
theorem of_layout (g : Layout) (ok : g.Valid r) (v : Nat → Row) (root : v 0=(1,0))
    (steps : ∀ i<r, let arg := fun b => scale (g.shift (i+1) b) (v (g.parent (i+1) b))
      RowStep (arg false) (arg true) (v (i+1))) (s : Nat) :
    ∃ e vs, Trace (r+spend g.cap r+s) e vs ∧ scale s (v r)∈vs := by
  have build (k) (le : k≤r) : ∃ e vs, Trace (k+spend g.cap k) e vs ∧ v k∈vs ∧
      ∀ i<k, ∀ h≤g.cap i, scale h (v i)∈vs := by
    induction k with
    | zero => exact ⟨0,_,.start,by simp [root],by simp⟩
    | succ k ih =>
      obtain ⟨e,vs,p,head,old⟩ := ih (by omega)
      obtain ⟨ws,pr,keeps,sh⟩ := run p head (g.cap k)
      have ready (i) (hi : i<k+1) (h) (hh : h≤g.cap i) : scale h (v i)∈ws := by
        by_cases eq : i=k
        · subst i; exact sh _ hh
        · exact keeps _ (old i (by omega) h hh)
      have arg (b) := ready _ (Nat.lt_succ_of_le (g.prior k b)) _ (ok.fits k (by omega) b)
      have cost : k+spend g.cap k+g.cap k+1=k+1+spend g.cap (k+1) := by simp [spend]; omega
      rcases steps k (by omega) with eq|⟨choice,loss⟩
      · exact ⟨e,_,cost ▸ pr.add (arg false) (arg true),eq ▸ List.mem_cons_self,
          fun i hi h hh => List.mem_cons_of_mem _ (ready i hi h hh)⟩
      · exact ⟨e+1,_,cost ▸ pr.drop (arg false) (arg true) choice loss,List.mem_cons_self,
          fun i hi h hh => List.mem_cons_of_mem _ (ready i hi h hh)⟩
  obtain ⟨e,vs,p,head,_⟩ := build r le_rfl
  obtain ⟨ws,pr,_,sh⟩ := run p head s
  exact ⟨_,_,pr,sh s le_rfl⟩

end Scholz.Projection

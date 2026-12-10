import ScholzDigits
import Scholz
import ScholzCircuit

namespace Scholz

/-- A star chain with its complete history. -/
inductive Star : Nat → List Nat → Prop where
  | one : Star 1 []
  | add {t xs b} : Star t xs → b∈t::xs → 0<b → Star (t+b) (t::xs)

private theorem CarryFree.doubleHead (c : CarryFree t xs d j) (pos : 0<t) (k : Nat) :
    ∃ ys, CarryFree (2^k*t) ys (d+k) j ∧ ∀ w∈t::xs, w∈2^k*t::ys := by
  induction k with
  | zero => exact ⟨xs,by simpa,by simp⟩
  | succ k ih =>
    obtain ⟨ys,h,keep⟩ := ih
    have p := Nat.mul_pos (Nat.two_pow_pos k) pos
    have eq : 2^(k+1)*t = 2^k*t + 2^k*t := by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul]
    rw [eq]
    exact ⟨_,.double h List.mem_cons_self (by omega),fun w hw => List.mem_cons_of_mem _ (keep w hw)⟩

/-- A star exponent chain realizes the matching carry-free budget while
retaining an unshifted M(w) for every exponent w in the chain. -/
theorem Star.profile (s : Star n ws) :
    ∃ xs, CarryFree (M n) xs (n-1) ws.length ∧ ∀ w∈n::ws, M w∈M n::xs := by
  induction s with
  | one => exact ⟨[],.one,by simp⟩
  | @add t ws b prior hb pb ih =>
    obtain ⟨xs,cf,keep⟩ := ih
    have pt : 0<t := by cases prior <;> omega
    have mt : 0<M t := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    have mb : 0<M b := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
    obtain ⟨ys,h,old⟩ := cf.doubleHead mt b
    have dis : (2^b*M t) &&& M b=0 := by simp [M,Nat.and_two_pow_sub_one_eq_mod]
    have z := CarryFree.join h List.mem_cons_self (old _ (keep _ hb))
      (show 2^b*M t<2^b*M t+M b by omega) dis
    rw [← join,show t-1+b=t+b-1 by omega] at z
    refine ⟨_,z,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (old _ (keep _ mem))

def checkStar (t : Nat) : List Nat → Bool
  | [] => t==1
  | u::us => decide (u<t) && (u::us).contains (t-u) && checkStar u us

theorem checkStar_sound (h : checkStar t ws=true) : Star t ws := by
  induction ws generalizing t with
  | nil => simp only [checkStar,beq_iff_eq] at h; subst t; exact .one
  | cons u us ih =>
    simp only [checkStar,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at h
    have := Star.add (ih h.2) h.1.2 (show 0<t-u by omega)
    rwa [show u+(t-u)=t by omega] at this

end Scholz

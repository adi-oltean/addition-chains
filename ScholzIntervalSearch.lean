import Std

namespace Scholz.IntervalInput

structure Interval where
  lo : Nat
  hi : Nat

def half (w : Interval) : Interval := ⟨w.lo/2,(w.hi+1)/2⟩

def plus (a b : Interval) : Interval := ⟨a.lo+b.lo,a.hi+b.hi⟩

@[specialize] def allDiscounts (floor : Nat) (w : Interval) (accept : Interval → Bool) : Bool :=
  if w.hi<floor then true else
    accept w && (if w.hi≤1 then accept ⟨0,1⟩ else allDiscounts floor (half w) accept)
termination_by w.hi
decreasing_by simp only [half]; omega

def fibBound : Nat → Nat → Nat → Nat
  | 0,M,_ => M
  | r+1,M,S => fibBound r (M+S) M

def peakSecond (M S : Nat) := max S ((M+1)/2)

/-- Coefficients in the Fibonacci upper bound after r more joins. -/
def weights : Nat → Nat × Nat
  | 0 => (1,0)
  | r+1 => let (p,q) := weights r; (p+q,p)

/-- Smallest prospective upper endpoint worth exploring. -/
def needed (p q M S T : Nat) :=
  if T≤p*M+q*peakSecond M S then 0 else
  if T≤(p+q)*M then (T-p*M+q-1)/q else (T-q*M+p-1)/p

/-- At the last join the discount is a single power of two. Once the
unscaled operand lies below z, the largest possible discount divisor
suffices to test intersection with the other operand's interval. -/
def last (T M : Nat) (ws : List Interval) : Bool :=
  (List.range (2*M/T)).all fun i =>
    let z := (i+1)*T
    ws.all fun a =>
      if z<a.lo then true else decide (a.hi<z) && ws.all fun b =>
        if b.hi<z-a.hi then true else
        decide ((z-a.lo)*2^(b.hi/(z-a.hi)).log2<b.lo)

/-- Reject an exact join count. -/
def excludes (remaining T M S : Nat) (ws : List Interval) : Bool :=
  if fibBound remaining M (peakSecond M S)<T then true else
  match remaining with
  | 0 => ws.all fun w => decide (w.hi/T*T<w.lo)
  | 1 => last T M ws
  | r+2 =>
    let (p,q) := weights (r+1)
    let cut := needed p q M S T
    ws.all fun a => ws.all fun b => allDiscounts (cut-a.hi) b fun c =>
      if a.lo=a.hi ∧ c.lo=c.hi ∧ a.lo=c.lo then true else
      let v := plus a c
      excludes (r+1) T (max M v.hi) (max S (min M v.hi)) (v::ws)

end Scholz.IntervalInput

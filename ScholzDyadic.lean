import ScholzTightCarry

namespace Scholz.Dyadic

open FreeShift Polynomial

open ShiftGraph (spend)

theorem low_ones (n : Nat) (hn : 0<n) (k : Nat) :
    k≤digitValue 1 (2^k*n-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have pos := Nat.mul_pos (Nat.two_pow_pos k) hn
    rw [Nat.pow_succ,Nat.mul_right_comm (2^k) 2,digitValue,if_neg (show 2^k*n*2-1≠0 by omega)]
    simp only [Nat.one_mul]
    rw [show (2^k*n*2-1)%2=1 by omega,show (2^k*n*2-1)/2=2^k*n-1 by omega]
    omega

/-- A term too far below the lowest target bit would need more binary
carries than there are terms in the entire path expansion. -/
theorem term_floor {p : ℕ[X]} (hn : 0<n) (value : p.eval 2=2^k*n) (term : 0<p.coeff d) :
    k≤d+p.eval 1 := by
  by_cases le : k≤d
  · omega
  obtain ⟨r,eq⟩ := takeTerm p term
  rw [eq,eval_add,eval_X_pow] at value
  obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le (show d≤k by omega)
  have pos := Nat.mul_pos (Nat.two_pow_pos h) hn
  have form : r.eval 2=2^d*(2^h*n-1) := by
    rw [Nat.pow_add,Nat.mul_assoc] at value
    have ident := congrArg (fun x => 2^d*x) (show (2^h*n-1)+1=2^h*n by omega)
    simp only [Nat.mul_add,Nat.mul_one] at ident
    omega
  have wt := polynomial_weight r
  rw [form,digitValue_weight_shift] at wt
  have := low_ones n hn h
  rw [eq,eval_add,eval_X_pow,one_pow]
  omega

private theorem fib_order (j : Nat) : (OddSeed.fibPair j).2≤(OddSeed.fibPair j).1 := by
  cases j <;> simp [OddSeed.fibPair]

private theorem fib_bound (j : Nat) : (OddSeed.fibPair j).1≤2^(j+1-j/4) := by
  by_cases small : j<4
  · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 4≤j by omega)
  rw [Nat.add_comm 4 i]
  have ih := fib_bound i
  have order := fib_order i
  have step : (OddSeed.fibPair (i+4)).1≤8*(OddSeed.fibPair i).1 := by
    simp only [OddSeed.fibPair]; omega
  have budget : i+4+1-(i+4)/4=(i+1-i/4)+3 := by omega
  rw [budget,Nat.pow_add]
  omega
termination_by j
decreasing_by omega

/-- At a fixed excess over the binary logarithm, the number of unequal
additions is bounded independently of the power of two in the target. -/
theorem joins_bounded (hn : 0<n) (c : OddSeed.Steps (2^k*n) xs j)
    (cost : xs.length≤k+L) : j≤4*(L-n.log2)+3 := by
  obtain ⟨le,head,_⟩ := c.growth
  have p := (Nat.mul_le_mul_left (2^(xs.length-j)) (fib_bound j))
  rw [←Nat.pow_add] at p
  have low := Nat.mul_le_mul_left (2*2^k) (Nat.log2_self_le (Nat.ne_of_gt hn))
  rw [Nat.mul_assoc (2:Nat) (2^k) n] at low
  have comp := low.trans (head.trans p)
  rw [←Nat.pow_succ',←Nat.pow_add] at comp
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).1 comp
  omega

private noncomputable def advance (cut : Bool) (s : Nat) (z : ℕ[X] × ℕ[X]) : ℕ[X] × ℕ[X] :=
  if cut && 0<s then (0,X^(s-1)*(z.1+X*z.2)) else (X^s*z.1,X^s*z.2)

private noncomputable def parts (g : Layout) (v : Nat) : Nat → ℕ[X] × ℕ[X]
  | 0 => (1,0)
  | i+1 =>
    let edge := fun b => advance (decide (g.parent (i+1) b=v)) (g.shift (i+1) b)
      (parts g v (g.parent (i+1) b))
    edge false + edge true
termination_by i => i
decreasing_by exact Nat.lt_succ_of_le (g.prior i _)

private theorem advance_value (flag : Bool) (s : Nat) (z : ℕ[X] × ℕ[X]) :
    (advance flag s z).1+X*(advance flag s z).2=X^s*(z.1+X*z.2) := by
  cases flag <;> cases s <;> simp [advance,pow_succ] <;> ring

private theorem parts_value (g : Layout) (ok : g.Valid r) (v i : Nat) (hi : i≤r) :
    (parts g v i).1+X*(parts g v i).2=g.poly i := by
  cases i with
  | zero => simp [parts,ok.start]
  | succ i =>
    rw [parts]
    simp only [Prod.fst_add,Prod.snd_add,mul_add]
    rw [add_add_add_comm,advance_value,advance_value,parts_value g ok v _ ((g.prior i false).trans (by omega)),
        parts_value g ok v _ ((g.prior i true).trans (by omega)),←ok.step i (by omega)]
termination_by i
decreasing_by all_goals have := g.prior i true; have := g.prior i false; omega

private theorem before (g : Layout) (v i : Nat) (hi : i≤v) : (parts g v i).2=0 := by
  cases i with
  | zero => simp [parts]
  | succ i =>
    have one (b : Bool) :
        (advance (decide (g.parent (i+1) b=v)) (g.shift (i+1) b) (parts g v (g.parent (i+1) b))).2=0 := by
      have pre := g.prior i b
      simp [advance,show g.parent (i+1) b≠v by omega,before g v _ (by omega : g.parent (i+1) b≤v)]
    simp only [parts,Prod.snd_add,one,add_zero]
termination_by i
decreasing_by have := g.prior i b; omega

theorem mono_spend (cap : Nat → Nat) (h : i≤j) : spend cap i≤spend cap j := by
  induction h with
  | refl => rfl
  | step _ ih => simp only [spend]; omega

private def trimCap (cap : Nat → Nat) (v i : Nat) := if i=v then cap i-1 else cap i

private noncomputable def trim (g : Layout) (v : Nat) : Layout where
  cap := trimCap g.cap v
  parent := g.parent
  shift i b := if g.parent i b=v then g.shift i b-1 else g.shift i b
  poly i := (parts g v i).1+(parts g v i).2
  prior := g.prior

private theorem trim_valid (g : Layout) (v : Nat) (ok : g.Valid r) : (trim g v).Valid r := by
  constructor
  · simp [trim,parts]
  · intro i hi b
    have fit := ok.fits i hi b
    by_cases eq : g.parent (i+1) b=v <;> simp [trim,trimCap,eq] at * <;> omega
  · intro i hi
    have edge (b : Bool) :
        let u := g.parent (i+1) b
        let s := g.shift (i+1) b
        let z := advance (decide (u=v)) s (parts g v u)
        z.1+z.2=X^((trim g v).shift (i+1) b)*(trim g v).poly u := by
      dsimp only
      by_cases eq : g.parent (i+1) b=v
      · have empty := before g v v le_rfl
        cases e : g.shift (i+1) b <;> simp [advance,trim,eq,e,empty]
      · simp [advance,trim,eq,mul_add]
    change (parts g v (i+1)).1+(parts g v (i+1)).2=_
    rw [parts]
    simp only [Prod.fst_add,Prod.snd_add,add_add_add_comm,edge]
    rfl

private theorem spend_change (cap : Nat → Nat) (v i : Nat) :
    spend (trimCap cap v) i+(if v<i ∧ 0<cap v then 1 else 0)=spend cap i := by
  induction i with
  | zero => simp [spend]
  | succ i ih =>
    simp only [spend,trimCap]
    rcases lt_trichotomy v i with lt|eq|gt
    · simp [lt,ne_of_gt lt,show v<i+1 by omega] at ih ⊢; omega
    · subst v
      by_cases pos : 0<cap i
      · simp_all; omega
      · simp_all
    · simp [ne_of_lt gt,show ¬v<i by omega,show ¬v<i+1 by omega] at ih ⊢; omega

theorem mass_bound (g : Layout) (ok : g.Valid r) (hi : i≤r) : g.mass i≤2^i := by
  obtain ⟨ps,pg,mem⟩ := g.formal ok hi
  obtain ⟨xs,c,len⟩ := pg.mass_chain (mem i le_rfl)
  exact c.growth.trans (Nat.pow_le_pow_right (by decide) len)

private theorem halve_at (g : Layout) (ok : g.Valid i) (value : (g.poly i).eval 2=2^(k+1)*n)
    (hv : v<i) (paid : 0<g.cap v) (empty : (parts g v i).1=0) :
    ∃ xs, Chain (2^k*n) xs ∧ xs.length+1≤i+spend g.cap i := by
  have split := parts_value g ok v i le_rfl
  have cost := spend_change g.cap v i
  rw [if_pos ⟨hv,paid⟩] at cost
  obtain ⟨xs,c,len⟩ := (trim g v).realize (trim_valid g v ok)
  have curr : (trim g v).poly i=(parts g v i).2 := by change _+_=_; rw [empty,zero_add]
  rw [curr] at c
  rw [←split,empty,zero_add,eval_mul,eval_X,Nat.pow_succ',Nat.mul_assoc] at value
  exact ⟨xs,(Nat.eq_of_mul_eq_mul_left (by decide : 0<2) value) ▸ c,by change xs.length≤i+spend (trimCap g.cap v) i at len; omega⟩

/-- The smallest exponent in the path expansion of a row. -/
private def depth (g : Layout) : Nat → Nat
  | 0 => 0
  | i+1 => min (depth g (g.parent (i+1) false)+g.shift (i+1) false)
    (depth g (g.parent (i+1) true)+g.shift (i+1) true)
termination_by i => i
decreasing_by all_goals exact Nat.lt_succ_of_le (g.prior i _)

private theorem depth_term (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) :
    0<(g.poly i).coeff (depth g i) := by
  cases i with
  | zero => simp [depth,ok.start]
  | succ i =>
    have term (b : Bool) : 0<(X^(g.shift (i+1) b)*g.poly (g.parent (i+1) b)).coeff
        (depth g (g.parent (i+1) b)+g.shift (i+1) b) := by
      rw [coeff_X_pow_mul]
      exact depth_term g ok _ ((g.prior i b).trans (by omega))
    rw [depth,ok.step i (by omega),coeff_add]
    rcases le_total (depth g (g.parent (i+1) false)+g.shift (i+1) false)
       (depth g (g.parent (i+1) true)+g.shift (i+1) true) with le|le
    · rw [min_eq_left le]; have := term false; omega
    · rw [min_eq_right le]; have := term true; omega
termination_by i
decreasing_by have := g.prior i b; omega

private def covers (g : Layout) (i t : Nat) := (Finset.range i).filter fun u =>
  depth g u≤t ∧ t<depth g u+g.cap u

private theorem cover_sum (g : Layout) (i d : Nat) :
    ∑ t ∈ Finset.range d, (covers g i t).card ≤ spend g.cap i := by
  have total : ∑ u ∈ Finset.range i, g.cap u=spend g.cap i := by
    induction i with
    | zero => simp [spend]
    | succ i ih => rw [Finset.sum_range_succ,spend,ih]
  rw [←total]
  have count (t : Nat) : (covers g i t).card = ∑ u ∈ Finset.range i,
      if depth g u≤t ∧ t<depth g u+g.cap u then 1 else 0 := (Finset.sum_boole _ _ (R:=Nat)).symm
  simp_rw [count]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  rw [Finset.sum_boole]
  have sub : ((Finset.range d).filter (fun t => depth g u≤t ∧ t<depth g u+g.cap u)) ⊆
      Finset.Ico (depth g u) (depth g u+g.cap u) := by
    intro t ht
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
  simpa using Finset.card_le_card sub

private theorem hits (g : Layout) (ok : g.Valid r) (i : Nat) (hi : i≤r) (above : t<depth g i) :
    ∃ u<i, depth g u≤t ∧ t<depth g u+g.cap u := by
  cases i with
  | zero => simp [depth] at above
  | succ i =>
    let u := g.parent (i+1) false
    have prev : u≤i := g.prior i false
    have fits : g.shift (i+1) false≤g.cap u := ok.fits i (by omega) false
    rw [depth,lt_min_iff] at above
    by_cases low : depth g u≤t
    · exact ⟨u,by omega,low,by dsimp [u] at *; omega⟩
    obtain ⟨w,early,l,h⟩ := hits g ok u (by omega) (by omega : t<depth g u)
    exact ⟨w,by omega,l,h⟩
termination_by i
decreasing_by have := g.prior i false; omega

private theorem miss_at_level (g : Layout) (ok : g.Valid r)
    (only : ∀ u<r, depth g u≤t → t<depth g u+g.cap u → u=v)
    (i : Nat) (hi : i≤r) (above : t<depth g i) : (parts g v i).1=0 := by
  cases i with
  | zero => simp [depth] at above
  | succ i =>
    have edge (b : Bool) :
        (advance (decide (g.parent (i+1) b=v)) (g.shift (i+1) b) (parts g v (g.parent (i+1) b))).1=0 := by
      let u := g.parent (i+1) b
      let s := g.shift (i+1) b
      have prev : u≤i := g.prior i b
      have fits : s≤g.cap u := ok.fits i (by omega) b
      have top : t<depth g u+s := by
        rw [depth,lt_min_iff] at above
        cases b with
        | false => exact above.1
        | true => exact above.2
      change (advance (decide (u=v)) s (parts g v u)).1=0
      by_cases low : depth g u≤t
      · have eq := only u (by omega) low (by omega)
        simp [advance,eq,show 0<s by omega]
      · have z := miss_at_level g ok only u (by omega) (by omega : t<depth g u)
        unfold advance
        split <;> simp_all
    simp only [parts,Prod.fst_add,edge,zero_add]
termination_by i
decreasing_by have := g.prior i b; omega

/-- If the minimum path depth exceeds half the total number of paid
doublings, one level is crossed by exactly one row. Removing a doubling
from that row divides the whole output by two. -/
private theorem unique_crossing (g : Layout) (ok : g.Valid i)
    (few : spend g.cap i<2*depth g i) :
    ∃ v<i, 0<g.cap v ∧ (parts g v i).1=0 := by
  have sparse : ∃ t<depth g i, (covers g i t).card<2 := by
    by_contra! many
    have low := Finset.sum_le_sum (s:=Finset.range (depth g i))
      (fun t ht => many t (Finset.mem_range.mp ht))
    have high := cover_sum g i (depth g i)
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul] at low
    omega
  obtain ⟨t,ht,unique⟩ := sparse
  obtain ⟨v,hv,lo,up⟩ := hits g ok i le_rfl ht
  have member : v∈covers g i t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv,lo,up⟩
  have only (u : Nat) (early : u<i) (low : depth g u≤t) (high : t<depth g u+g.cap u) : u=v := by
    have mem : u∈covers g i t := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr early,low,high⟩
    exact Finset.card_le_one.mp (by omega : (covers g i t).card≤1) u mem v member
  exact ⟨v,hv,by omega,miss_at_level g ok only i le_rfl ht⟩

private def lastFeasible (n L : Nat) : Nat → Nat
  | 0 => 0
  | q+1 => if 2^(q+2)*n≤2^L*(OddSeed.fibPair (q+1)).1 then q+1 else lastFeasible n L q

private theorem below_last (le : j≤q) (fits : 2^(j+1)*n≤2^L*(OddSeed.fibPair j).1) :
    j≤lastFeasible n L q := by
  induction q with
  | zero => simpa [lastFeasible] using le
  | succ q ih =>
    rw [lastFeasible]
    split
    · omega
    · rename_i no
      by_cases eq : j=q+1
      · subst j; exact False.elim (no fits)
      · exact ih (by omega)

def joinLimit (n L : Nat) := lastFeasible n L (4*(L-n.log2)+3)

/-- The same join limit applies to any larger endpoint with the indicated
length budget. This permits a nonzero low block below the high term. -/
theorem joins_le_limit_of_lower (hn : 0<n) (steps : OddSeed.Steps m xs j)
    (minor : 2^k*n≤m) (budget : xs.length≤k+L) : j≤joinLimit n L := by
  have pm := Nat.mul_pos (Nat.two_pow_pos k) hn
  have log : k+n.log2≤m.log2 := by
    apply (Nat.le_log2 (n:=m) (by omega)).mpr
    rw [Nat.pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.log2_self_le (Nat.ne_of_gt hn))).trans minor
  have count := joins_bounded (n:=m) (k:=0) (L:=k+L) (by omega) (by simpa using steps) (by omega)
  obtain ⟨le,head,_⟩ := steps.growth
  apply below_last (by omega : j≤4*(L-n.log2)+3)
  apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos k)
  calc
    2^k*(2^(j+1)*n) = 2^j*(2*(2^k*n)) := by rw [Nat.pow_succ]; ring
    _ ≤ 2^j*(2*m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ minor)
    _ ≤ 2^j*(2^(xs.length-j)*(OddSeed.fibPair j).1) := Nat.mul_le_mul_left _ head
    _ = 2^xs.length*(OddSeed.fibPair j).1 := by
      rw [←Nat.mul_assoc,←Nat.pow_add,show j+(xs.length-j)=xs.length by omega]
    _ ≤ 2^(k+L)*(OddSeed.fibPair j).1 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) budget)
    _ = 2^k*(2^L*(OddSeed.fibPair j).1) := by rw [Nat.pow_add,Nat.mul_assoc]

private theorem within_joinLimit (hn : 0<n) (steps : OddSeed.Steps (2^k*n) xs j)
    (budget : xs.length≤k+L) : j≤joinLimit n L :=
  joins_le_limit_of_lower hn steps le_rfl budget

/-- A computable shift limit for an input chain of cost at most k+L.
The expression is deliberately elementary and can be large. -/
def horizon (n L : Nat) : Nat :=
  let j := joinLimit n L
  L+2*2^j

theorem shorten_chain (hn : 0<n) (c : Chain (2^(k+1)*n) xs) (budget : xs.length≤k+1+L)
    (late : horizon n L<k+1) : ∃ ys, Chain (2^k*n) ys ∧ ys.length+1≤xs.length := by
  obtain ⟨j,steps⟩ := OddSeed.counted c
  let J := joinLimit n L
  have count : j≤J := within_joinLimit hn steps budget
  obtain ⟨rows,runs,size,available,_⟩ := steps.rows
  obtain ⟨a,mem,s,hs,read⟩ := (available _).mpr List.mem_cons_self
  cases s with
  | succ s =>
    have prev := (available _).mp (show Available rows (a.atShift s) from ⟨a,mem,s,by omega,rfl⟩)
    change 2^(s+1)*a.base=2^(k+1)*n at read
    simp only [Nat.pow_succ',Nat.mul_assoc] at read
    have eq : a.atShift s=2^k*n := Nat.eq_of_mul_eq_mul_left (by decide : 0<2) read
    rw [eq] at prev
    obtain ⟨ys,t,seg⟩ := c.cut prev
    have len := seg.length
    have strict : 0<t := by
      cases t with
      | succ => omega
      | zero =>
        have grow := seg.growth
        simp only [Nat.pow_zero,Nat.pow_succ',Nat.mul_assoc] at grow
        have := Nat.mul_pos (Nat.two_pow_pos k) hn
        omega
    exact ⟨ys,seg.start_chain,by omega⟩
  | zero =>
    obtain ⟨z,g,ok,rl,cost,vals⟩ := Layout.of_runs runs
    obtain ⟨i,early,ev,cap⟩ := vals _ mem
    have value : (g.poly i).eval 2=2^(k+1)*n := ev.trans (by simpa [Row.atShift] using read)
    have valid : g.Valid i := ⟨ok.start,fun u hu => ok.fits u (hu.trans_le early),
      fun u hu => ok.step u (hu.trans_le early)⟩
    have cmp := mono_spend g.cap (show i≤z+1 by omega)
    have room : i+spend g.cap i≤xs.length := by omega
    have many := Nat.pow_le_pow_right (by decide : 0<2) (show i≤J by omega)
    have term := term_floor hn value (depth_term g valid i le_rfl)
    have mass := mass_bound g valid (le_refl i)
    change (g.poly i).eval 1≤2^i at mass
    change L+2*2^J<k+1 at late
    obtain ⟨v,hv,paid,empty⟩ := unique_crossing g valid (by omega)
    obtain ⟨ys,h,len⟩ := halve_at g valid value hv paid empty
    exact ⟨ys,h,by omega⟩

private theorem scale_input (hn : 0<n) (base : Chain n ws) (k : Nat) :
    ∃ xs, Chain (2^k*n) xs ∧ xs.length=ws.length+k := by
  induction k with
  | zero => exact ⟨ws,by simpa,by simp⟩
  | succ k ih =>
    obtain ⟨xs,c,size⟩ := ih
    have pos := Nat.mul_pos (Nat.two_pow_pos k) hn
    have next := c.add List.mem_cons_self List.mem_cons_self (by omega : 2^k*n<2^k*n+2^k*n)
    exact ⟨_,by simpa only [Nat.pow_succ',Nat.mul_assoc,Nat.two_mul,Nat.add_mul] using next,by simp [size]; omega⟩

def binaryLength (n : Nat) := n.log2+digitValue 1 n-1

theorem binary_input (hn : 0<n) : ∃ xs, Chain n xs ∧ xs.length=binaryLength n := by
  obtain ⟨xs,s,cost⟩ := Sparse.binary_star n hn
  have chain {m : Nat} {ys : List Nat} (a : Star m ys) : Chain m ys := by
    induction a with
    | one => exact .one
    | add _ hb pos ih => exact ih.add List.mem_cons_self hb (by omega)
  exact ⟨xs,chain s,by unfold binaryLength; omega⟩

/-- Conventional shortest addition-chain length. The theorems use this
function only for positive integers, where the minimum is attained. -/
noncomputable def minLength (n : Nat) : Nat :=
  sInf {r : Nat | ∃ xs, Chain n xs ∧ xs.length=r}

theorem shortest_minLength (hn : 0<n) : Shortest n (minLength n) := by
  obtain ⟨xs,c,_⟩ := binary_input hn
  exact ⟨Nat.sInf_mem (s:={r : Nat | ∃ zs, Chain n zs ∧ zs.length=r}) ⟨xs.length,xs,c,rfl⟩,fun ys cy =>
    Nat.sInf_le (s:={r : Nat | ∃ zs, Chain n zs ∧ zs.length=r}) ⟨ys,cy,rfl⟩⟩

/-- The explicit shift bound also gives the usual stabilization identity
for shortest ordinary chain lengths, independently of Scholz–Brauer. -/
theorem doubling_length_stable (hn : 0<n) (late : horizon n (minLength n)≤k) :
    minLength (2^(k+1)*n) = minLength (2^k*n)+1 := by
  have pos := Nat.mul_pos (Nat.two_pow_pos k) hn
  have prev := shortest_minLength pos
  have next := shortest_minLength (Nat.mul_pos (Nat.two_pow_pos (k+1)) hn)
  obtain ⟨xs,c,len⟩ := prev.1
  obtain ⟨ys,cy,step⟩ := scale_input pos c 1
  have eq : 2^1*(2^k*n)=2^(k+1)*n := by rw [Nat.pow_one,Nat.pow_succ',Nat.mul_assoc]
  have upper := next.2 ys (eq ▸ cy)
  obtain ⟨ws,cw,base⟩ := (shortest_minLength hn).1
  obtain ⟨zs,cz,budget⟩ := scale_input hn cw (k+1)
  obtain ⟨us,cu,best⟩ := next.1
  have cap := next.2 zs cz
  obtain ⟨vs,cv,half⟩ := shorten_chain hn cu (L:=minLength n) (by omega) (by omega)
  have := prev.2 vs cv
  omega

end Scholz.Dyadic

import Std

namespace Scholz

inductive Chain : Nat → List Nat → Prop where
  | one : Chain 1 []
  | add {t past a b} : Chain t past → a ∈ t :: past → b ∈ t :: past →
      t < a + b → Chain (a + b) (t :: past)

/-- A Hansen chain with current marked entry `anchor`. Marking the current
entry is optional. Every addition uses the current mark and one old entry. -/
inductive Hansen : Nat → Nat → List Nat → Prop where
  | one : Hansen 1 1 []
  | mark {a t past} : Hansen a t past → Hansen t t past
  | add {a t past b} : Hansen a t past → b ∈ t :: past → t < a + b →
      Hansen a (a + b) (t :: past)

theorem Hansen.bounds (h : Hansen a t past) :
    0 < a ∧ a ≤ t ∧ ∀ x ∈ t :: past, 0 < x := by
  induction h with
  | one => simp
  | mark _ ih => exact ⟨ih.2.2 _ (by simp), Nat.le_refl _, ih.2.2⟩
  | add _ hb hg ih =>
    refine ⟨ih.1, by omega, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih.2.2 _ hx

def M (n : Nat) : Nat := 2 ^ n - 1

theorem join (a b : Nat) : M (a + b) = 2 ^ b * M a + M b := by
  have := Nat.one_le_two_pow (n := b)
  have ha := Nat.one_le_two_pow (n := a)
  have hab := Nat.mul_le_mul_left (2 ^ b) ha
  simp only [Nat.mul_one] at hab
  simp only [M, Nat.pow_add, Nat.mul_sub, Nat.mul_one]
  rw [Nat.mul_comm (2 ^ a)]
  omega

private theorem mersenne_pos (ha : 0 < a) : 0 < M a := by
  have := Nat.pow_lt_pow_right (a := 2) (by decide) ha
  simp only [Nat.pow_zero] at this
  exact Nat.sub_pos_of_lt this

/-- Double a saved entry for a positive number of steps. The first
doubling must already exceed the head of the chain. -/
private theorem doubleRun {t x d : Nat} {past : List Nat}
    (c : Chain t past) (hx : x ∈ t :: past) (hg : t < x + x) (hd : 0 < d) :
    ∃ ys, Chain (2 ^ d * x) ys ∧ ys.length = past.length + d ∧
      ∀ v ∈ t :: past, v ∈ (2 ^ d * x) :: ys := by
  cases d with
  | zero => omega
  | succ k =>
    induction k with
    | zero =>
      simpa [Nat.succ_eq_add_one, Nat.mul_add, Nat.add_mul, Nat.two_mul] using
        (show ∃ ys, Chain (x+x) ys ∧ ys.length = past.length + 1 ∧
            ∀ v ∈ t :: past, v ∈ (x+x) :: ys from
          ⟨t :: past, .add c hx hx hg, rfl, fun _ h => List.mem_cons_of_mem _ h⟩)
    | succ k ih =>
      obtain ⟨ys, cy, hlen, keep⟩ := ih (by omega)
      let y := 2 ^ (k+1) * x
      have hy : 0 < y := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      have he : 2 ^ (k+1+1) * x = y + y := by
        simp [y, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
      rw [he]
      refine ⟨y :: ys, .add cy (by simp) (by simp) (by omega), ?_, ?_⟩
      · simp [hlen, Nat.add_assoc]
      · exact fun v hv => List.mem_cons_of_mem _ (keep v hv)

/-- Extend a marked block within the current output chain. -/
private theorem extendMark (ha : 0 < a) (hat : a ≤ t) (hb : 0 < b) (hg : t < a+b)
    (c : Chain (M t) ys) (saved : 2^(t-a)*M a ∈ M t::ys) (stored : M b ∈ M t::ys) :
    ∃ zs, Chain (M (a+b)) zs ∧ zs.length = ys.length + (a+b-t) + 1 ∧
      (∀ v ∈ M t::ys, v ∈ M (a+b)::zs) ∧ 2^b*M a ∈ M (a+b)::zs := by
  let old := t-a
  let extra := b-old
  let cursor := 2 ^ old * M a
  have expand : t = a+old := by dsimp [old]; omega
  have he : extra + old = b := by dsimp [extra, old]; omega
  have split : M t = cursor + M old := by
    simpa only [cursor, ← expand] using join a old
  have room : M old < cursor := by
    have hc := Nat.mul_le_mul_left (2 ^ old) (mersenne_pos ha)
    have := Nat.two_pow_pos old
    simp only [Nat.mul_one] at hc
    dsimp [cursor, M] at *
    omega
  obtain ⟨zs, cz, hlen, retained⟩ := doubleRun (x := cursor) (d := extra)
    c saved (by omega) (by dsimp [extra, old]; omega)
  have shift : 2 ^ extra * cursor = 2 ^ b * M a := by
    rw [show cursor = 2 ^ old * M a from rfl, ← Nat.mul_assoc, ← Nat.pow_add, he]
  rw [shift] at cz retained
  have mb := retained _ stored
  have pb := mersenne_pos hb
  refine ⟨(2 ^ b * M a) :: zs, ?_, ?_, ?_, ?_⟩
  · rw [join]
    exact .add cz (by simp) mb (by omega)
  · simp only [List.length_cons, hlen]
    dsimp [extra, old]
    omega
  · exact fun v hv => List.mem_cons_of_mem _ (retained _ hv)
  · simp

/-- Use a Hansen chain for the multiplier t starting from any existing
chain for M(seed). All entries of the starting chain remain available. -/
theorem hansenLiftFrom (seedPos : 0 < seed) (base : Chain (M seed) init) (h : Hansen a t past) :
    ∃ ys, Chain (M (seed*t)) ys ∧
      ys.length = init.length + (seed*t-seed) + past.length ∧
      (∀ z ∈ M seed :: init, z ∈ M (seed*t) :: ys) ∧
      (∀ s ∈ t :: past, M (seed*s) ∈ M (seed*t) :: ys) ∧
      2^(seed*t-seed*a)*M (seed*a) ∈ M (seed*t) :: ys := by
  induction h with
  | one => exact ⟨init,by simpa using base,by simp,by simp,by simp,by simp⟩
  | mark _ ih =>
    obtain ⟨ys,c,len,keep,cache,_⟩ := ih
    exact ⟨ys,c,len,keep,cache,by simp⟩
  | @add a t past b prev hb hg ih =>
    obtain ⟨ys,c,len,keep,cache,mark⟩ := ih
    obtain ⟨pa,hat,positive⟩ := prev.bounds
    have inc := Nat.mul_lt_mul_of_pos_left hg seedPos
    rw [Nat.mul_add] at inc
    obtain ⟨zs,cz,lz,retain,saved⟩ := extendMark (Nat.mul_pos seedPos pa)
      (Nat.mul_le_mul_left seed hat) (Nat.mul_pos seedPos (positive b hb)) inc c mark (cache b hb)
    rw [Nat.mul_add]
    refine ⟨zs,cz,?_,fun v hv => retain _ (keep v hv),?_,?_⟩
    · have lower := Nat.mul_le_mul_left seed (positive t (by simp))
      simp only [Nat.mul_one] at lower
      simp only [List.length_cons]
      omega
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | hs
      · simp [Nat.mul_add]
      · exact retain _ (cache s hs)
    · simpa using saved

/-- The construction keeps M(s) for every old exponent s. It also keeps
the shifted M(anchor) used for the most recent addition. -/
theorem hansenLift (h : Hansen a t past) :
    ∃ ys, Chain (M t) ys ∧ ys.length = t - 1 + past.length ∧
      (∀ s ∈ t :: past, M s ∈ M t :: ys) ∧
      2 ^ (t-a) * M a ∈ M t :: ys := by
  obtain ⟨ys,c,len,_,cache,mark⟩ := hansenLiftFrom (seed:=1) (by decide) (show Chain (M 1) [] from .one) h
  exact ⟨ys,by simpa using c,by simpa using len,by simpa using cache,by simpa using mark⟩

/-- Being shortest among all addition chains, expressed without computing a minimum. -/
def Shortest (n r : Nat) : Prop :=
  (∃ xs, Chain n xs ∧ xs.length = r) ∧ ∀ xs, Chain n xs → r ≤ xs.length

/-- Equivalent witness formulation: compare against every chain for n.
Taking a shortest input gives exactly the Scholz–Brauer inequality. -/
def ScholzAt (n : Nat) : Prop := ∀ xs, Chain n xs →
  ∃ ys, Chain (M n) ys ∧ ys.length ≤ n - 1 + xs.length

theorem scholz_of_optimal_hansen (h : Hansen a n past)
    (hr : Shortest n past.length) : ScholzAt n := by
  intro xs cx
  obtain ⟨ys, cy, hl, _, _⟩ := hansenLift h
  have := hr.2 xs cx
  exact ⟨ys, cy, by omega⟩

theorem Chain.max_entry (h : Chain n xs) : ∀ v ∈ n :: xs, v ≤ n := by
  induction h with
  | one => simp
  | add _ _ _ hg ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | h
    · exact Nat.le_refl _
    · have := ih _ h; omega

theorem Chain.growth (h : Chain n xs) : n ≤ 2^xs.length := by
  induction h with
  | one => decide
  | add prev ha hb _ ih =>
    have := prev.max_entry _ ha
    have := prev.max_entry _ hb
    simp only [List.length_cons, Nat.pow_succ, Nat.mul_two]
    omega

/-- A row stores its first value and all its successive doublings. -/
structure Row where
  base : Nat
  doubles : Nat
  deriving Repr

def Row.atShift (row : Row) (k : Nat) := 2^k * row.base

def Row.top (row : Row) := row.atShift row.doubles

def Available (rows : List Row) (x : Nat) : Prop :=
  ∃ row ∈ rows, ∃ k, k ≤ row.doubles ∧ row.atShift k = x

private theorem extendDoubles {x : Nat} {past : List Nat} (c : Chain x past) (pos : 0 < x)
    (d : Nat) : ∃ ys, Chain (2^d*x) ys ∧ ys.length = past.length + d ∧
      (∀ v ∈ x :: past, v ∈ (2^d*x) :: ys) ∧
      (∀ k, k ≤ d → 2^k*x ∈ (2^d*x) :: ys) := by
  induction d with
  | zero => exact ⟨past, by simpa, by simp, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨ys, cy, hl, keep, shifts⟩ := ih
    let y := 2^d*x
    have hy : 0 < y := Nat.mul_pos (Nat.two_pow_pos _) pos
    have he : 2^(d+1)*x = y+y := by simp [y, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
    rw [he]
    refine ⟨y :: ys, .add cy (by simp) (by simp) (by omega), by simp [hl, Nat.add_assoc], ?_, ?_⟩
    · exact fun v hv => List.mem_cons_of_mem _ (keep v hv)
    · intro k hk
      by_cases eq : k = d+1
      · simp [eq, he]
      · exact List.mem_cons_of_mem _ (shifts k (by omega))

/-- Reverse chronological order, always starting from 1. -/
inductive Runs : List Row → Nat → Prop where
  | start (d : Nat) : Runs [⟨1,d⟩] d
  | add {row older cost a b} (d : Nat) : Runs (row :: older) cost →
      Available (row :: older) a → Available (row :: older) b → row.top < a+b →
      Runs (⟨a+b,d⟩ :: row :: older) (cost+1+d)

theorem Runs.sound (h : Runs rows cost) :
    ∀ last rest, rows = last :: rest → ∃ ys, Chain last.top ys ∧ ys.length = cost ∧
      ∀ v, Available rows v → v ∈ last.top :: ys := by
  induction h with
  | start d =>
    intro row rest eq
    cases eq
    obtain ⟨ys, cy, hl, _, shifts⟩ := extendDoubles Chain.one (by decide) d
    refine ⟨ys, cy, by simpa using hl, ?_⟩
    rintro _ ⟨r, hr, k, hk, rfl⟩
    simp only [List.mem_singleton] at hr
    subst r
    exact shifts k hk
  | @add row older cost a b d _ ha hb hg ih =>
    intro last rest eq
    cases eq
    obtain ⟨ys, cy, hl, keep⟩ := ih _ _ rfl
    obtain ⟨zs, cz, hlen, retained, shifts⟩ := extendDoubles
      (Chain.add cy (keep _ ha) (keep _ hb) hg) (by omega) d
    refine ⟨zs, cz, by simpa [hl] using hlen, ?_⟩
    rintro _ ⟨r, hr, k, hk, rfl⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact shifts k hk
    · exact retained _ (List.mem_cons_of_mem _ (keep _ ⟨_, hr, _, hk, rfl⟩))

structure Ref where
  back : Nat
  shift : Nat

def fetch (rows : List Row) (ref : Ref) : Option Nat := do
  let row ← rows[ref.back]?
  if ref.shift ≤ row.doubles then return row.atShift ref.shift else none

theorem fetch_sound (h : fetch rows ref = some v) : Available rows v := by
  unfold fetch at h
  cases he : rows[ref.back]? with
  | none => simp [he] at h
  | some row =>
    by_cases hs : ref.shift ≤ row.doubles
    · simp [he, hs] at h
      exact ⟨row, List.mem_of_getElem? he, _, hs, h⟩
    · simp [he, hs] at h

structure Instruction where
  left : Ref
  right : Ref
  doubles : Nat

/-- Replay operand references and grow the chain by a whole row at once. -/
def replay (last : Row) (older : List Row) (cost : Nat) :
    List Instruction → Option (Nat × Nat)
  | [] => some (last.top, cost)
  | op :: tail => do
    let a ← fetch (last :: older) op.left
    let b ← fetch (last :: older) op.right
    if last.top < a + b then
      replay ⟨a+b,op.doubles⟩ (last :: older) (cost+1+op.doubles) tail
    else none

theorem replay_sound {ops : List Instruction} {n length : Nat} :
    ∀ last older cost, Runs (last :: older) cost →
      replay last older cost ops = some (n,length) → ∃ ys, Chain n ys ∧ ys.length = length := by
  induction ops with
  | nil =>
    intro last older cost h checked
    simp only [replay, Option.some.injEq, Prod.mk.injEq] at checked
    obtain ⟨ys, c, hl, _⟩ := h.sound _ _ rfl
    exact ⟨ys, checked.1 ▸ c, hl.trans checked.2⟩
  | cons op tail ih =>
    intro last older cost h checked
    simp only [replay] at checked
    cases ha : fetch (last :: older) op.left with
    | none => simp [ha] at checked
    | some a =>
      cases hb : fetch (last :: older) op.right with
      | none => simp [ha,hb] at checked
      | some b =>
        by_cases hg : last.top < a+b
        · exact ih _ _ _ (.add op.doubles h (fetch_sound ha) (fetch_sound hb) hg)
            (by simpa [ha,hb,hg] using checked)
        · simp [ha,hb,hg] at checked

/-- Search all strictly increasing extensions of exactly k additions. -/
def reaches (goal : Nat) : Nat → Nat → List Nat → Bool
  | 0, t, _ => t == goal
  | k+1, t, xs => decide (goal ≤ t * 2^(k+1)) &&
      (t :: xs).any fun a => (t :: xs).any fun b =>
        decide (t < a+b ∧ a+b ≤ goal) && reaches goal k (a+b) (t :: xs)

/-- A chain reaching a target while keeping all entries of an earlier chain.
The cost counts only the new entries. -/
def ExtendsTo (old : Nat) (xs : List Nat) (new cost : Nat) : Prop :=
  ∃ ys, Chain new ys ∧ ys.length = xs.length + cost ∧
    ∀ z ∈ old :: xs, z ∈ new :: ys

/-- Concatenate a high block already at the head and a saved low block.
The low block's initial shift becomes the shift of the result. -/
theorem appendShifted {t b u v : Nat} (ht : 0 < t) (hb : 0 < b)
    (c : Chain (2^u * M t) xs) (saved : 2^v * M b ∈ (2^u * M t) :: xs)
    (fits : u ≤ v+b) :
    ExtendsTo (2^u * M t) xs (2^v * M (t+b)) (v+b-u+1) := by
  let d := v+b-u
  have headPos := Nat.mul_pos (Nat.two_pow_pos u) (mersenne_pos ht)
  have lowPos := Nat.mul_pos (Nat.two_pow_pos v) (mersenne_pos hb)
  obtain ⟨ys, cy, len, keep, _⟩ := extendDoubles c headPos d
  have aligned : 2^d * (2^u * M t) = 2^v * (2^b * M t) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, show d+u=v+b by dsimp [d]; omega,
      Nat.pow_add, Nat.mul_assoc]
  have total : 2^v * M (t+b) = 2^d * (2^u * M t) + 2^v * M b := by
    rw [aligned, join, Nat.mul_add]
  refine ⟨(2^d * (2^u * M t))::ys, ?_, ?_, ?_⟩
  · rw [total]
    exact .add cy (by simp) (keep _ saved) (by omega)
  · simp only [List.length_cons, len, d]; omega
  · exact fun z hz => List.mem_cons_of_mem _ (keep _ hz)

/-- Insert a saved block between two copies of the current all-ones word.
Any shift up to the current width costs the same. The output is unshifted,
so insertions may be repeated in any order. -/
theorem insertShifted {t b s : Nat} (ht : 0 < t) (hb : 0 < b)
    (c : Chain (M t) xs) (saved : 2^s * M b ∈ M t :: xs) (hs : s ≤ t) :
    ExtendsTo (M t) xs (M (2*t+b)) (t+b+2) := by
  have h := appendShifted (u := 0) (v := s) ht hb (by simpa using c) (by simpa using saved) (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero] at h
  obtain ⟨ys, cy, len, keep⟩ := h
  have orig := keep (M t) (by simp)
  have h' := appendShifted (v := 0) (by omega : 0<t+b) ht cy (by simpa using orig)
    (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h'
  obtain ⟨zs, cz, len', keep'⟩ := h'
  rw [show 2*t+b=t+b+t by omega]
  exact ⟨zs,cz,by omega, fun z hz => keep' z (keep z hz)⟩

/-- Doubling the width consumes t doublings and one addition. -/
theorem doubleWidth (ht : 0 < t) (c : Chain (M t) xs) :
    ExtendsTo (M t) xs (M (2*t)) (t+1) := by
  have h := appendShifted (u := 0) (v := 0) ht ht (by simpa using c)
    (by simp) (by omega)
  simpa [Nat.two_mul] using h

/-- Suffix operations on an unshifted seed. A positive digit b represents
two exponent additions taking t to 2t+b. Zero represents one doubling. -/
def suffixWidth : Nat → List Nat → Nat
  | t, [] => t
  | t, b::bs => suffixWidth (2*t+b) bs

private theorem suffixWidth_ge (t : Nat) (digits : List Nat) : t ≤ suffixWidth t digits := by
  induction digits generalizing t with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [suffixWidth]
    have := ih (2*t+b)
    omega

def suffixCost : List Nat → Nat
  | [] => 0
  | b::bs => (if b=0 then 1 else 2) + suffixCost bs

/-- The seed can be built by arbitrary additions, including ones with carries.
Only the indicated shifted words must be saved. All shifts disappear from
the cost. No hypothesis about an exponent chain for the seed is required. -/
theorem suffixLift {seed : Nat} {digits : List Nat} (hs : 0 < seed)
    (c : Chain (M seed) xs)
    (cache : ∀ b ∈ digits, 0 < b → ∃ s ≤ seed, 2^s * M b ∈ M seed :: xs) :
    ExtendsTo (M seed) xs (M (suffixWidth seed digits))
      (suffixWidth seed digits - seed + suffixCost digits) := by
  induction digits generalizing seed xs with
  | nil => exact ⟨xs,c,by simp [suffixWidth,suffixCost],fun _ h => h⟩
  | cons b bs ih =>
    let next := 2*seed+b
    have high : seed ≤ next := by dsimp [next]; omega
    have step : ExtendsTo (M seed) xs (M next) (next-seed+(if b=0 then 1 else 2)) := by
      by_cases h : b = 0
      · subst b
        simpa [next, Nat.two_mul] using doubleWidth hs c
      · obtain ⟨s, bound, member⟩ := cache b (by simp) (by omega)
        have eq : next-seed+(if b=0 then 1 else 2) = seed+b+2 := by
          simp only [h, if_false, next]; omega
        rw [eq]
        exact insertShifted hs (by omega) c member bound
    obtain ⟨ys, cy, cost, keep⟩ := step
    have cache' : ∀ v ∈ bs, 0 < v → ∃ s ≤ next, 2^s * M v ∈ M next :: ys := by
      intro v hv pos
      obtain ⟨s, bound, member⟩ := cache v (List.mem_cons_of_mem _ hv) pos
      exact ⟨s,by omega,keep _ member⟩
    obtain ⟨zs,cz,len,keep'⟩ := ih (by omega : 0 < next) cy cache'
    have := suffixWidth_ge next bs
    refine ⟨zs,cz,?_,fun z hz => keep' z (keep z hz)⟩
    change zs.length = xs.length + (suffixWidth next bs - seed + ((if b=0 then 1 else 2) + suffixCost bs))
    omega

/-- A finite, independently checkable prefix obligation. -/
def Seed (width budget : Nat) (blocks : List Nat) : Prop :=
  ∃ xs, Chain (M width) xs ∧ xs.length ≤ budget ∧
    ∀ b ∈ blocks, ∃ shift ≤ width, 2^shift * M b ∈ M width :: xs

theorem seed_bound {width budget : Nat} {blocks digits : List Nat} (hw : 0 < width)
    (h : Seed width budget blocks) (digits_in : ∀ b ∈ digits, 0 < b → b ∈ blocks) :
    ∃ ys, Chain (M (suffixWidth width digits)) ys ∧
      ys.length ≤ budget + (suffixWidth width digits - width + suffixCost digits) := by
  obtain ⟨xs,c,under,cache⟩ := h
  obtain ⟨ys,cy,len,_⟩ := suffixLift hw c (fun b hb hp => cache b (digits_in b hb hp))
  exact ⟨ys,cy,by omega⟩

/-- Check each addition in a chain listed from its endpoint back to one. -/
def checkChain (top : Nat) : List Nat → Bool
  | [] => top == 1
  | t :: earlier => decide (t < top) && checkChain t earlier &&
      (t :: earlier).any fun a => (t :: earlier).any fun b => a+b == top

theorem checkChain_sound {xs : List Nat} (h : checkChain top xs = true) : Chain top xs := by
  induction xs generalizing top with
  | nil =>
    have eq : top = 1 := beq_iff_eq.mp h
    subst top
    exact .one
  | cons t xs ih =>
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨inc,pr⟩,a,ha,b,hb,rfl⟩ := h
    exact .add (ih pr) ha hb inc

/-- A contiguous portion of an ordinary chain with its number of additions.
The starting history remains available as an operand at every step. -/
inductive Segment (x : Nat) (xs : List Nat) : Nat → List Nat → Nat → Prop where
  | start : Chain x xs → Segment x xs x xs 0
  | step {u us a b k} : Segment x xs u us k → a ∈ u :: us → b ∈ u :: us →
      u < a+b → Segment x xs (a+b) (u :: us) (k+1)

namespace Segment

theorem chain (h : Segment x xs u us k) : Chain u us := by
  induction h with
  | start c => exact c
  | step _ ha hb inc ih => exact .add ih ha hb inc

theorem start_chain (h : Segment x xs u us k) : Chain x xs := by
  induction h with
  | start c => exact c
  | step _ _ _ _ ih => exact ih

theorem length (h : Segment x xs u us k) : us.length = xs.length + k := by
  induction h with
  | start => simp
  | step _ _ _ _ ih => simp [ih, Nat.add_assoc]

theorem growth (h : Segment x xs u us k) : u ≤ 2^k*x := by
  induction h with
  | start => simp
  | step prev ha hb _ ih =>
    have := prev.chain.max_entry _ ha
    have := prev.chain.max_entry _ hb
    rw [Nat.pow_succ,Nat.mul_two,Nat.add_mul]
    omega

end Segment

/-- Cut a chain at any saved entry. -/
theorem Chain.cut (c : Chain u us) (mem : x ∈ u :: us) :
    ∃ xs k, Segment x xs u us k := by
  induction c with
  | one =>
    simp only [List.mem_singleton] at mem
    subst x
    exact ⟨[],0,.start .one⟩
  | @add v vs a b pre ha hb inc ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨_,0,.start (.add pre ha hb inc)⟩
    · obtain ⟨xs,k,h⟩ := ih mem
      exact ⟨xs,k+1,.step h ha hb inc⟩

private theorem Segment.head_le (h : Segment x xs u us k) : x ≤ u := by
  induction h with
  | start => exact Nat.le_refl _
  | step _ _ _ inc ih => omega

theorem Segment.earlier (h : Segment x xs u us k) (small : v < x)
    (mem : v ∈ u :: us) : v ∈ x :: xs := by
  induction h with
  | start => exact mem
  | step pre _ _ inc ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · have := pre.head_le; omega
    · exact ih mem

private theorem Segment.uncons (h : Segment x xs u us (k+1)) :
    ∃ a ∈ x :: xs, ∃ b ∈ x :: xs, x < a+b ∧ Segment (a+b) (x :: xs) u us k := by
  induction k generalizing u us with
  | zero =>
    cases h with
    | step prev ha hb inc =>
      cases prev with
      | start c => exact ⟨_,ha,_,hb,inc,.start (.add c ha hb inc)⟩
  | succ k ih =>
    cases h with
    | step prev hp hq inc =>
      obtain ⟨a,ha,b,hb,hg,tail⟩ := ih prev
      exact ⟨a,ha,b,hb,hg,.step tail hp hq inc⟩

theorem Chain.full_segment (c : Chain u us) : Segment 1 [] u us us.length := by
  induction c with
  | one => exact .start .one
  | add _ ha hb inc ih => exact .step ih ha hb inc

theorem Hansen.one_mem (h : Hansen a t xs) : 1 ∈ t :: xs := by
  induction h with
  | one => simp
  | mark _ ih => exact ih
  | add _ _ _ ih => exact List.mem_cons_of_mem _ ih

namespace Tail

private def dot : List Nat → List Nat → Nat
  | w :: ws, v :: vs => w*v + dot ws vs
  | _, _ => 0

/-- A linear combination whose operands can be chosen from a saved prefix. -/
inductive Combination (base : List Nat) : List Nat → Nat → Prop where
  | nil : Combination base [] 0
  | cons {w v ws z} : v ∈ base → Combination base ws z → Combination base (w::ws) (w*v+z)

private theorem Combination.bound (h : Combination base ws z) (hm : ∀ v ∈ base, v ≤ x) :
    z ≤ ws.sum * x := by
  induction h with
  | nil => simp
  | @cons w v ws z hv _ ih =>
    have := Nat.mul_le_mul_left w (hm v hv)
    simp only [List.sum_cons,Nat.add_mul]; omega

private def common : List Nat → Nat
  | [] => 0
  | w::ws => Nat.gcd w (common ws)

private theorem Combination.divisor (h : Combination base ws z) : common ws ∣ z := by
  induction h with
  | nil => exact Nat.dvd_refl _
  | @cons w v ws z _ _ ih =>
    exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right w v))
      (Nat.dvd_trans (Nat.gcd_dvd_right _ _) ih)

private inductive Window (base : List Nat) : List Nat → Prop where
  | nil : Window base []
  | add {vs a b} : Window base vs → a ∈ vs ++ base → b ∈ vs ++ base → Window base ((a+b)::vs)

private theorem window (h : Segment x xs u us k) :
    ∃ vs, Window (x::xs) vs ∧ vs.length=k ∧ u::us=vs++(x::xs) := by
  induction h with
  | start => exact ⟨[],.nil,rfl,rfl⟩
  | @step v ps a b k _ ha hb _ ih =>
    obtain ⟨vs,win,len,eq⟩ := ih
    exact ⟨(a+b)::vs,.add win (eq ▸ ha) (eq ▸ hb),by simp [len],congrArg _ eq⟩

private abbrev Form := List Nat × List Nat

private def Valid (f : Form) (vs base : List Nat) (n : Nat) :=
  f.1.length = vs.length ∧ ∃ z, Combination base f.2 z ∧ dot f.1 vs + z = n

private def bumps (w : Nat) : List Nat → List (List Nat)
  | [] => []
  | a::as => ((a+w)::as) :: (bumps w as).map (a :: ·)

private theorem bump_mem {vs ws : List Nat} (len : ws.length=vs.length) (hv : v∈vs) :
    ∃ ps ∈ bumps w ws, ps.length=vs.length ∧ dot ps vs = w*v + dot ws vs := by
  induction vs generalizing ws with
  | nil => simp at hv
  | cons x xs ih =>
    cases ws with
    | nil => simp at len
    | cons a as =>
      have l : as.length=xs.length := by simpa using len
      rcases List.mem_cons.mp hv with eq | mem
      · subst v
        exact ⟨_,List.mem_cons_self,by simp [l],by simp [dot,Nat.add_mul]; omega⟩
      · obtain ⟨ps,hp,hl,hd⟩ := ih l mem
        refine ⟨a::ps,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ps,hp,rfl⟩),by simp [hl],?_⟩
        simp only [dot,hd]; omega

private theorem Combination.perm (h : Combination base ws n) (p : ws.Perm vs) :
    Combination base vs n := by
  induction p generalizing n with
  | nil => exact h
  | cons _ _ ih => cases h with | cons hv rest => exact .cons hv (ih rest)
  | swap =>
    cases h with
    | cons ha rest => cases rest with
      | cons hb tail => simpa only [Nat.add_left_comm] using Combination.cons hb (.cons ha tail)
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ h)

private def attach (w : Nat) (f : Form) : List Form :=
  (f.1,(w::f.2).mergeSort (· ≥ ·)) :: (bumps w f.1).map (fun ps => (ps,f.2))

private theorem attach_mem (h : Valid f vs base n) (hv : v ∈ vs ++ base) :
    ∃ p ∈ attach w f, Valid p vs base (w*v+n) := by
  obtain ⟨len,z,comb,eq⟩ := h
  rcases List.mem_append.mp hv with mem | mem
  · obtain ⟨ps,hp,hl,hd⟩ := bump_mem (w:=w) len mem
    exact ⟨(ps,f.2),List.mem_cons_of_mem _ (List.mem_map.mpr ⟨ps,hp,rfl⟩),
      hl,z,comb,by simpa only [hd,Nat.add_assoc] using congrArg (w*v+·) eq⟩
  · have placed : Combination base ((w::f.2).mergeSort (· ≥ ·)) (w*v+z) :=
      (Combination.cons mem comb).perm (List.mergeSort_perm _ _).symm
    exact ⟨_,List.mem_cons_self,len,w*v+z,placed,by dsimp; omega⟩

private def unwind : Form → List Form
  | ([],_) => []
  | (0::ws,cs) => [(ws,cs)]
  | ((w+1)::ws,cs) => (attach (w+1) (ws,cs)).flatMap (attach (w+1))

private theorem unwind_mem (h : Valid f ((a+b)::vs) base n)
    (ha : a ∈ vs ++ base) (hb : b ∈ vs ++ base) : ∃ p ∈ unwind f, Valid p vs base n := by
  rcases f with ⟨ws,cs⟩
  rcases ws with _ | ⟨w,ws⟩
  · have := h.1; simp at this
  obtain ⟨len,z,comb,eq⟩ := h
  have l : ws.length = vs.length := by simpa using len
  cases w with
  | zero =>
    exact ⟨(ws,cs),by simp [unwind],l,z,comb,by simpa [dot] using eq⟩
  | succ w =>
    have hv : Valid (ws,cs) vs base (dot ws vs + z) := ⟨l,z,comb,rfl⟩
    obtain ⟨p,hp,pv⟩ := attach_mem (w:=w+1) hv ha
    obtain ⟨q,hq,qv⟩ := attach_mem (w:=w+1) pv hb
    refine ⟨q,List.mem_flatMap.mpr ⟨p,hp,hq⟩,?_⟩
    have en : (w+1)*b+((w+1)*a+(dot ws vs + z))=n := by
      simpa only [dot,Nat.mul_add,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using eq
    exact en ▸ qv

/-- Upper bound on the pending part of a linear form, in units of the
largest value at the cut. Slot i steps after the cut is at most 2^i. -/
private def potential : List Nat → Nat
  | [] => 0
  | w::ws => w*2^(ws.length+1) + potential ws

private theorem Window.bound (h : Window base vs) (limit : ∀ b ∈ base, b ≤ x) :
    ∀ v ∈ vs ++ base, v ≤ 2^vs.length*x := by
  induction h with
  | nil => simpa
  | add pre ha hb ih =>
    have va := ih _ ha
    have vb := ih _ hb
    intro v hv
    simp only [List.cons_append,List.mem_cons] at hv
    simp only [List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
    rcases hv with rfl | hv
    · omega
    · have := ih _ hv; omega

private theorem weighted_bound (h : Window base vs) (limit : ∀ b ∈ base, b ≤ x)
    (len : ws.length = vs.length) : dot ws vs ≤ potential ws*x := by
  induction h generalizing ws with
  | nil => cases ws <;> simp_all [dot,potential]
  | @add vs a b pre ha hb ih =>
    cases ws with
    | nil => simp at len
    | cons w ws =>
      have l : ws.length = vs.length := by simpa using len
      have prev := ih l
      have head := (pre.add ha hb).bound limit (a+b) List.mem_cons_self
      have part := Nat.mul_le_mul_left w head
      simp only [List.length_cons] at part
      simpa only [dot,potential,Nat.add_mul,Nat.mul_assoc,l] using Nat.add_le_add part prev

private def mass (f : Form) := potential f.1 + f.2.sum

private theorem valid_bound (h : Window base vs) (limit : ∀ b ∈ base, b ≤ x)
    (vf : Valid f vs base n) : n ≤ mass f*x := by
  obtain ⟨len,z,comb,rfl⟩ := vf
  simpa only [mass,Nat.add_mul] using Nat.add_le_add (weighted_bound h limit len) (comb.bound limit)

private theorem dot_divisible (ws vs : List Nat) : common ws ∣ dot ws vs := by
  induction ws generalizing vs with
  | nil => exact Nat.dvd_refl _
  | cons w ws ih =>
    cases vs with
    | nil => exact Nat.dvd_zero _
    | cons v vs =>
      exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.dvd_mul_right w v))
        (Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih vs))

private def divisor (f : Form) := Nat.gcd (common f.1) (common f.2)

private theorem valid_divisible (vf : Valid f vs base n) : divisor f ∣ n := by
  obtain ⟨_,z,comb,rfl⟩ := vf
  exact Nat.dvd_add (Nat.dvd_trans (Nat.gcd_dvd_left _ _) (dot_divisible _ _))
    (Nat.dvd_trans (Nat.gcd_dvd_right _ _) comb.divisor)

private def runForms (goal minimum : Nat) : Nat → List Form → List Form
  | 0, fs => fs
  | k+1,fs =>
    let next := (fs.flatMap unwind).filter fun f => decide (minimum ≤ mass f) && decide (divisor f ∣ goal)
    runForms goal minimum k (Std.HashSet.ofList next).toList

private theorem run_complete (h : Window base vs) (limit : ∀ v ∈ base, v ≤ x)
    (required : ∀ m, n ≤ m*x → minimum ≤ m) (mem : f ∈ fs) (vf : Valid f vs base n) :
    ∃ p ∈ runForms n minimum vs.length fs, Valid p [] base n := by
  induction h generalizing fs f with
  | nil => exact ⟨f,mem,vf⟩
  | add pre ha hb ih =>
    obtain ⟨q,hq,qv⟩ := unwind_mem vf ha hb
    have keep := required _ (valid_bound pre limit qv)
    exact ih (Std.HashSet.mem_toList.mpr (Std.HashSet.mem_ofList.mpr
      (List.contains_iff_mem.mpr (List.mem_filter.mpr
        ⟨List.mem_flatMap.mpr ⟨f,mem,hq⟩,by simp [keep,valid_divisible qv]⟩)))) qv

/-- Coefficient lists for r+1 additions after a cut, with a lower cutoff
on the coefficient sum. Zero selects every possible sum. -/
def forms (goal r : Nat) (minimum : Nat := 0) : List (List Nat) :=
  (runForms goal minimum (r+1) [(1 :: List.replicate r 0, [])]).map Prod.snd

private theorem dot_zeros (vs : List Nat) : dot (List.replicate k 0) vs = 0 := by
  induction k generalizing vs with
  | zero => rfl
  | succ k ih => cases vs <;> simp [List.replicate_succ,dot,ih]

theorem forms_complete (h : Segment x xs u us (r+1)) (required : ∀ m, u ≤ m*x → minimum ≤ m) :
    ∃ cs ∈ forms u r minimum, Combination (x::xs) cs u := by
  obtain ⟨vs,win,len,eq⟩ := window h
  cases vs with
  | nil => simp at len
  | cons v vs =>
    have head : u = v := (List.cons.inj eq).1
    have vf : Valid (1 :: List.replicate r 0, []) (v::vs) (x::xs) u := by
      refine ⟨by simpa using len.symm,0,.nil,?_⟩
      simp [dot,dot_zeros,head]
    obtain ⟨p,hp,_,z,comb,eqz⟩ := run_complete win h.start_chain.max_entry required (List.mem_singleton_self _) vf
    rw [len] at hp
    have z_eq : z = u := by cases p.1 <;> simpa [dot] using eqz
    exact ⟨p.2,List.mem_map.mpr ⟨p,hp,rfl⟩,z_eq ▸ comb⟩

/-- Maximum total coefficient after discarding forms whose coefficients
have a common divisor incompatible with the target. -/
def cap (goal r : Nat) : Nat :=
  ((forms goal r).filterMap fun cs => if common cs ∣ goal then some cs.sum else none).foldr max 0

theorem cap_bound (h : Segment x xs goal us (r+1)) : goal ≤ cap goal r * x := by
  obtain ⟨cs,hm,comb⟩ := forms_complete h (minimum:=0) (fun _ _ => Nat.zero_le _)
  have within := comb.bound h.start_chain.max_entry
  have mem : cs.sum ∈ ((forms goal r).filterMap fun bs =>
      if common bs ∣ goal then some bs.sum else none) :=
    List.mem_filterMap.mpr ⟨cs,hm,by simp [comb.divisor]⟩
  have capge {z : Nat} {vs : List Nat} (hv : z ∈ vs) : z ≤ vs.foldr max 0 := by
    induction vs with
    | nil => simp at hv
    | cons v vs ih =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hv) (Nat.le_max_right _ _)
  exact Nat.le_trans within (Nat.mul_le_mul_right x (capge mem))

private def bySize (key : α → Nat) (xs : List α) :=
  xs.mergeSort (fun a b => decide (key b ≤ key a))

private theorem sorted_bySize (key : α → Nat) (xs : List α) :
    (bySize key xs).Pairwise (fun a b => key b ≤ key a) := by
  have trans (a b c : α) : decide (key b ≤ key a) = true → decide (key c ≤ key b) = true →
      decide (key c ≤ key a) = true := by simp; omega
  have total (a b : α) : (decide (key b ≤ key a) || decide (key a ≤ key b)) = true := by simp; omega
  simpa [bySize] using (List.pairwise_mergeSort (le := fun a b => decide (key b ≤ key a)) trans total xs)

@[specialize] private def untilSmall (key : α → Nat) (low : Nat) (accept : α → Bool) : List α → Bool
  | [] => false
  | x::xs => decide (low ≤ key x) && (accept x || untilSmall key low accept xs)

private theorem untilSmall_complete (ord : xs.Pairwise (fun a b => key b ≤ key a))
    (mem : v ∈ xs) (large : low ≤ key v) (ok : accept v = true) :
    untilSmall key low accept xs = true := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · simp [untilSmall,large,ok]
    · have bound := (List.pairwise_cons.mp ord).1 _ hm
      simp [untilSmall,show low ≤ key a by omega,ih (List.pairwise_cons.mp ord).2 hm]

private def fits (base : List Nat) (head : Nat) : List Nat → Nat → Bool
  | [], n => n == 0
  | [w], n => if w = 0 then n == 0 else n % w == 0 && base.contains (n/w)
  | w::v::ws, n =>
    untilSmall (w*·) (n-(v::ws).sum*head)
      (fun a => decide (w*a ≤ n) && fits base head (v::ws) (n-w*a)) base

private theorem fits_complete (h : Combination base ws n) (ord : base.Pairwise (· ≥ ·))
    (bound : ∀ a ∈ base, a ≤ head) : fits base head ws n = true := by
  induction h with
  | nil => rfl
  | @cons w a ws z ha rest ih =>
    cases ws with
    | nil =>
      cases rest
      by_cases e : w = 0
      · simp [fits,e]
      · simp [fits,e,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero e),ha]
    | cons v vs =>
      have b := rest.bound bound
      apply untilSmall_complete (ord.imp (fun hab => Nat.mul_le_mul_left w hab)) ha (by omega)
      simp [ih]

private abbrev Candidate := Nat × List Nat

private def candidates (n r : Nat) (minimum : Nat := 0) : List Candidate :=
  let polys := (forms n r minimum).filterMap fun cs =>
    if common cs ∣ n then some (cs.sum, bySize id cs) else none
  bySize Prod.fst (Std.HashSet.ofList polys).toList

private def accepts (cs : List Candidate) (n x : Nat) (xs : List Nat) :=
  untilSmall (fun c : Candidate => c.1*x) n (fun c => fits (x::xs) x c.2 n) cs

private theorem ordered (c : Chain x xs) : (x::xs).Pairwise (· ≥ ·) := by
  induction c with
  | one => simp
  | add pre _ _ inc ih =>
    exact List.pairwise_cons.mpr ⟨fun v hv => Nat.le_trans (pre.max_entry v hv) (Nat.le_of_lt inc),ih⟩

private theorem accepts_complete (h : Segment x xs n us (r+1)) (required : ∀ m, n ≤ m*x → minimum ≤ m) :
    accepts (candidates n r minimum) n x xs = true := by
  obtain ⟨cs,hm,comb⟩ := forms_complete h required
  have good := comb.divisor
  have mem : (cs.sum, bySize id cs) ∈ candidates n r minimum := by
    simp only [candidates,bySize,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
      List.contains_iff_mem,List.mem_filterMap]
    exact ⟨cs,hm,by simp [good]⟩
  have ord : (candidates n r minimum).Pairwise (fun a b => b.1 ≤ a.1) := sorted_bySize _ _
  apply untilSmall_complete (ord.imp (fun hab => Nat.mul_le_mul_right x hab)) mem
    (comb.bound h.start_chain.max_entry)
  exact fits_complete (comb.perm (List.mergeSort_perm _ _).symm) (ordered h.start_chain) h.start_chain.max_entry

@[specialize] private def pairTest (low : Nat) (accept : Nat → Bool) : List Nat → Bool
  | [] => false
  | a::as => decide (low ≤ a+a) &&
    (untilSmall (a+·) low (fun b => accept (a+b)) (a::as) || pairTest low accept as)

private theorem pairTest_complete (ord : vs.Pairwise (· ≥ ·)) (ha : a ∈ vs) (hb : b ∈ vs)
    (large : low ≤ a+b) (success : accept (a+b) = true) : pairTest low accept vs = true := by
  induction vs with
  | nil => simp at ha
  | cons v vs ih =>
    have first : ∀ z ∈ v::vs, z ≤ v := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | h
      · omega
      · exact (List.pairwise_cons.mp ord).1 _ h
    have := first _ ha
    have := first _ hb
    simp only [pairTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    refine ⟨by omega,?_⟩
    rcases List.mem_cons.mp ha with eq | h1
    · subst a
      exact Or.inl (untilSmall_complete (ord.imp (fun h => Nat.add_le_add_left h v)) hb large success)
    rcases List.mem_cons.mp hb with eq | h2
    · subst b
      rw [Nat.add_comm] at large success
      exact Or.inl (untilSmall_complete (ord.imp (fun h => Nat.add_le_add_left h v)) ha large success)
    exact Or.inr (ih (List.pairwise_cons.mp ord).2 h1 h2)

def climb (floor : Nat) (test : Nat → List Nat → Bool) : Nat → Nat → List Nat → Bool
  | 0,t,xs => test t xs
  | k+1,t,xs =>
    pairTest (max (t+1) ((floor-1)/2^k+1))
      (fun v => climb floor test k v (t::xs)) (t::xs)

theorem climb_complete (h : Segment x xs u us k) (large : floor ≤ u) (ok : test u us = true) :
    climb floor test k x xs = true := by
  induction k generalizing x xs with
  | zero => cases h; exact ok
  | succ k ih =>
    obtain ⟨a,ha,b,hb,inc,tail⟩ := h.uncons
    have p := Nat.two_pow_pos k
    have grow := tail.growth
    rw [Nat.mul_comm] at grow
    have pos := Nat.mul_pos (show 0 < a+b by omega) p
    have lower : (floor-1)/2^k < a+b := (Nat.div_lt_iff_lt_mul p).mpr (by omega)
    exact pairTest_complete (ordered h.start_chain) ha hb (by omega) (ih tail)

theorem split (h : Segment x xs u us (d+k)) :
    ∃ v vs, Segment x xs v vs d ∧ Segment v vs u us k := by
  induction k generalizing u us with
  | zero => exact ⟨_,_,h,.start h.chain⟩
  | succ k ih =>
    cases h with
    | step prev ha hb inc =>
      obtain ⟨v,vs,front,tail⟩ := ih prev
      exact ⟨v,vs,front,.step tail ha hb inc⟩

/-- A test at a cut with k additions remaining. The floor is a necessary
lower bound on the current head. A positive test keeps the prefix. -/
structure CutTest (goal k : Nat) where
  floor : Nat
  test : Nat → List Nat → Bool
  complete : ∀ {x xs us}, 0 < goal → Segment x xs goal us k → floor ≤ x ∧ test x xs = true

def full (n r : Nat) : CutTest n (r+1) where
  floor := (n-1)/cap n r+1
  test := accepts (candidates n r) n
  complete := by
    intro x xs us pos tail
    have capB := cap_bound tail
    have cp : 0 < cap n r := by
      by_cases e : cap n r = 0
      · simp [e] at capB; omega
      · omega
    have lower := (Nat.div_lt_iff_lt_mul cp).mpr
      (show n-1 < x*cap n r by rw [Nat.mul_comm] at capB; omega)
    exact ⟨lower,accepts_complete tail (fun _ _ => Nat.zero_le _)⟩

/-- Try a longer suffix whenever the current head forces the coefficient
sum past cutoff. Larger heads proceed forward to the shorter test. -/
def CutTest.earlier (short : CutTest n (r+1)) (extra cutoff : Nat) : CutTest n ((extra+r)+1) :=
  let high := accepts (candidates n (extra+r) (cutoff+1)) n
  { floor := (short.floor-1)/2^extra+1
    test := fun x xs => if cutoff*x < n then high x xs else climb short.floor short.test extra x xs
    complete := by
      intro x xs us pos tail
      obtain ⟨v,vs,mid,last⟩ := split (d:=extra) (k:=r+1) tail
      obtain ⟨large,accept⟩ := short.complete pos last
      have grow := mid.growth
      have xPos : 0 < x := by
        have c := mid.start_chain
        cases c with
        | one => decide
        | add _ _ _ inc => omega
      have pp := Nat.two_pow_pos extra
      have xp := Nat.mul_pos xPos pp
      rw [Nat.mul_comm] at grow
      have lower := (Nat.div_lt_iff_lt_mul pp).mpr (show short.floor-1 < x*2^extra by omega)
      refine ⟨lower,?_⟩
      split
      next small =>
        apply accepts_complete tail
        intro m bound
        by_cases low : m ≤ cutoff
        · have := Nat.mul_le_mul_right x low; omega
        · omega
      next => exact climb_complete mid large accept }

/-- Test every length in the half-open interval [lo,hi) using the same
precomputed coefficient lists. -/
def CutTest.excludes (cut : CutTest n k) (lo hi : Nat) : Bool :=
  (List.range (hi-lo)).all fun j => !(climb cut.floor cut.test (lo+j-k) 1 [])

theorem CutTest.lower (cut : CutTest n k) (c : Chain n xs) (size : 2^q < n) (room : k ≤ q+1)
    (checked : cut.excludes (q+1) hi = true) : hi ≤ xs.length := by
  have len : q+1 ≤ xs.length := by
    by_cases low : xs.length ≤ q
    · have := Nat.pow_le_pow_right (n := 2) (by decide) low
      have := c.growth
      omega
    · omega
  by_cases hit : xs.length < hi
  · let j := xs.length-(q+1)
    have mem : j ∈ List.range (hi-(q+1)) := List.mem_range.mpr (by dsimp [j]; omega)
    have neg := List.all_eq_true.mp checked j mem
    have whole := c.full_segment
    have decomp : xs.length = (q+1+j-k)+k := by dsimp [j]; omega
    rw [decomp] at whole
    obtain ⟨v,vs,front,tail⟩ := split whole
    have positive := Nat.two_pow_pos q
    obtain ⟨large,ok⟩ := cut.complete (by omega) tail
    have yes := climb_complete front large ok
    change (!(climb cut.floor cut.test (q+1+j-k) 1 [])) = true at neg
    simp [yes] at neg
  · omega

end Tail

/-- Inserting a saved block also produces a shifted block of width t+b.
Its shift is the shift of the saved operand, so it can be used again. -/
theorem insertShifted_keep_join {t b s : Nat} (ht : 0 < t) (hb : 0 < b)
    (c : Chain (M t) xs) (saved : 2^s * M b ∈ M t :: xs) (hs : s ≤ t) :
    ∃ zs, Chain (M (2*t+b)) zs ∧ zs.length=xs.length+(t+b+2) ∧
      2^s*M (t+b)∈M (2*t+b)::zs ∧ ∀ z∈M t::xs, z∈M (2*t+b)::zs := by
  have h := appendShifted (u := 0) (v := s) ht hb (by simpa using c) (by simpa using saved) (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.sub_zero] at h
  obtain ⟨ys, cy, len, keep⟩ := h
  have orig := keep (M t) (by simp)
  have h' := appendShifted (v := 0) (by omega : 0<t+b) ht cy (by simpa using orig)
    (by omega)
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add] at h'
  obtain ⟨zs, cz, len', keep'⟩ := h'
  rw [show 2*t+b=t+b+t by omega]
  exact ⟨zs,cz,by omega,keep' _ List.mem_cons_self,fun z hz => keep' z (keep z hz)⟩

namespace Segment

theorem retain (h : Segment x xs u us k) : ∀ v ∈ x :: xs, v ∈ u :: us := by
  induction h with
  | start => exact fun _ hv => hv
  | step _ _ _ _ ih => exact fun _ hv => List.mem_cons_of_mem _ (ih _ hv)

end Segment

end Scholz

import Scholz

namespace Scholz

private theorem Chain.entry_pos (c : Chain t xs) : ∀ v ∈ t::xs, 0 < v := by
  induction c with
  | one => simp
  | add _ ha _ _ ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · have := ih _ ha; omega
    · exact ih _ hv

/-- Insert the sum of two saved entries in numerical order. This also
works when a straight-line program computes a value that is already saved. -/
theorem Chain.insertSumExact (c : Chain t xs) (ha : a ∈ t::xs) (hb : b ∈ t::xs) :
    ∃ u ys, Chain u ys ∧ u = max t (a+b) ∧ ys.length ≤ xs.length+1 ∧
      ∀ v, v ∈ u::ys ↔ v = a+b ∨ v ∈ t::xs := by
  by_cases above : t < a+b
  · exact ⟨_,_,.add c ha hb above,by omega,by simp,fun _ => List.mem_cons⟩
  by_cases equal : t = a+b
  · exact ⟨_,_,c,by omega,by omega,fun v => by simp [equal]⟩
  have pa := c.entry_pos _ ha
  have pb := c.entry_pos _ hb
  cases c with
  | one => simp_all
  | @add p ps l r prior left right inc =>
    have inPrefix {z : Nat} (small : z < l+r) (mem : z ∈ (l+r)::p::ps) : z ∈ p::ps :=
      (List.mem_cons.mp mem).resolve_left (by omega)
    obtain ⟨u,ys,cy,head,len,support⟩ := prior.insertSumExact
      (inPrefix (z:=a) (by omega) ha) (inPrefix (z:=b) (by omega) hb)
    refine ⟨_,_,.add cy ((support _).mpr (.inr left)) ((support _).mpr (.inr right))
      (by omega),by omega,by simp; omega,?_⟩
    intro v
    simp only [List.mem_cons (b:=l+r),support]
    grind
termination_by xs.length

theorem Chain.insertSum (c : Chain t xs) (ha : a ∈ t::xs) (hb : b ∈ t::xs) :
    ∃ u ys, Chain u ys ∧ u = max t (a+b) ∧ ys.length ≤ xs.length+1 ∧
      (∀ v ∈ t::xs, v ∈ u::ys) ∧ a+b ∈ u::ys := by
  obtain ⟨u,ys,chain,head,len,support⟩ := c.insertSumExact ha hb
  exact ⟨u,ys,chain,head,len,fun v hv => (support v).mpr (.inr hv),(support _).mpr (.inl rfl)⟩

/-- Evaluate the binary digits of n at a new base. Base 1 counts its ones. -/
def digitValue (base n : Nat) : Nat :=
  if n=0 then 0 else n%2 + base * digitValue base (n/2)
termination_by n
decreasing_by omega

private theorem digitValue_step (base n : Nat) :
    digitValue base n = n%2 + base * digitValue base (n/2) := by
  by_cases h : n=0
  · subst n; simp [digitValue]
  · rw [digitValue]; simp [h]

theorem weight_pos {n : Nat} (pos : 0<n) : 0<digitValue 1 n := by
  by_cases last : n/2=0
  · have eq : n=1 := by omega
    rw [eq]; decide +kernel
  · have ih := weight_pos (n:=n/2) (by omega)
    rw [digitValue]
    simp [show n≠0 by omega]
    omega
termination_by n
decreasing_by omega

theorem digitValue_double (base a : Nat) :
    digitValue base (a+a) = base * digitValue base a := by
  rw [digitValue_step]
  have : (a+a)/2 = a := by omega
  simp [this, show (a+a)%2=0 by omega]

private theorem weight_succ (v : Nat) : digitValue 1 (v+1)≤digitValue 1 v+1 := by
  by_cases zero : v=0
  · simp [zero,digitValue]
  rw [digitValue_step 1 (v+1),digitValue_step 1 v]
  by_cases even : v%2=0
  · rw [show (v+1)/2=v/2 by omega]
    simp only [Nat.one_mul]; omega
  · have less := weight_succ (v/2)
    rw [show (v+1)/2=v/2+1 by omega]
    simp only [Nat.one_mul]; omega
termination_by v
decreasing_by omega

/-- Binary carries can only decrease the total number of set bits. -/
theorem weight_add_le (a b : Nat) :
    digitValue 1 (a+b)≤digitValue 1 a+digitValue 1 b := by
  by_cases zero : b=0
  · simp [zero,show digitValue 1 0=0 by decide +kernel]
  have ih := weight_add_le (a/2) (b/2)
  have carry := weight_succ (a/2+b/2)
  rw [digitValue_step 1 (a+b),digitValue_step 1 a,digitValue_step 1 b]
  simp only [Nat.one_mul]
  by_cases both : a%2=1 ∧ b%2=1
  · rw [show (a+b)/2=a/2+b/2+1 by omega]; omega
  · rw [show (a+b)/2=a/2+b/2 by omega]; omega
termination_by b

/-- Adding a single binary digit increases the weight by at most one. -/
theorem weight_add_power (v k : Nat) : digitValue 1 (v+2^k)≤digitValue 1 v+1 := by
  induction k generalizing v with
  | zero => simpa using weight_succ v
  | succ k ih =>
    rw [digitValue_step 1 (v+2^(k+1)),digitValue_step 1 v,Nat.pow_succ]
    rw [show (v+2^k*2)/2=v/2+2^k by omega,show (v+2^k*2)%2=v%2 by omega]
    simp only [Nat.one_mul]
    have := ih (v/2); omega

private theorem disjoint_parts (h : a &&& b = 0) :
    a%2 + b%2 ≤ 1 ∧ a/2 &&& (b/2) = 0 := by
  have bit := congrArg (fun n : Nat => n.testBit 0) h
  change (a &&& b).testBit 0 = (0:Nat).testBit 0 at bit
  rw [Nat.testBit_and,Nat.zero_testBit] at bit
  simp only [Nat.testBit_zero,Bool.and_eq_false_iff,decide_eq_false_iff_not] at bit
  have tail := congrArg (fun n : Nat => n >>> 1) h
  change (a &&& b) >>> 1 = 0 at tail
  rw [Nat.shiftRight_and_distrib] at tail
  exact ⟨by omega,by simpa [Nat.shiftRight_eq_div_pow] using tail⟩

theorem digitValue_join (base a b : Nat) (h : a &&& b = 0) :
    digitValue base (a+b) = digitValue base a + digitValue base b := by
  by_cases e : a=0
  · subst a; simp [show digitValue base 0=0 by rw [digitValue]; simp]
  have ⟨low,rest⟩ := disjoint_parts h
  have tail := digitValue_join base (a/2) (b/2) rest
  rw [digitValue_step base (a+b), digitValue_step base a, digitValue_step base b,
    show (a+b)/2 = a/2+b/2 by omega,tail,Nat.mul_add]
  omega
termination_by a
decreasing_by omega

theorem disjoint_width (k : Nat) (ha : a < 2^k) (hb : b < 2^k)
    (h : a &&& b = 0) : a+b < 2^k := by
  induction k generalizing a b with
  | zero => simp_all
  | succ k ih =>
    rw [Nat.pow_succ] at ha hb ⊢
    have ⟨low,rest⟩ := disjoint_parts h
    have := ih (a:=a/2) (b:=b/2) (by omega) (by omega) rest
    omega

private theorem mersenne_succ (n : Nat) : M (n+1) = M n + M n + 1 := by
  have := Nat.two_pow_pos n
  simp only [M,Nat.pow_succ]; omega

theorem weight_mersenne (n : Nat) : digitValue 1 (M n) = n := by
  induction n with
  | zero => simp [M, digitValue]
  | succ n ih =>
    rw [mersenne_succ,digitValue_step]
    rw [show (M n+M n+1)/2=M n by omega, ih]
    omega

/-- Equal operands give a binary shift. All other additions in this
derivation have disjoint binary supports. -/
inductive CarryFree : Nat → List Nat → Nat → Nat → Prop where
  | one : CarryFree 1 [] 0 0
  | double {t xs d j a} : CarryFree t xs d j → a∈t::xs → t<a+a →
      CarryFree (a+a) (t::xs) (d+1) j
  | join {t xs d j a b} : CarryFree t xs d j → a∈t::xs → b∈t::xs →
      t<a+b → a &&& b=0 → CarryFree (a+b) (t::xs) d (j+1)

theorem CarryFree.length (c : CarryFree t xs d j) : xs.length=d+j := by
  induction c <;> simp_all <;> omega

theorem CarryFree.toChain (c : CarryFree t xs d j) : Chain t xs := by
  induction c with
  | one => exact .one
  | double _ ha hg ih => exact .add ih ha ha hg
  | join _ ha hb hg _ ih => exact .add ih ha hb hg

theorem CarryFree.width (c : CarryFree t xs d j) : ∀ v ∈ t::xs, v < 2^(d+1) := by
  induction c with
  | one => simp
  | double _ ha _ ih =>
    intro v hv
    rw [Nat.pow_succ]
    rcases List.mem_cons.mp hv with rfl | hv
    · have := ih _ ha; omega
    · have := ih _ hv; omega
  | join _ ha hb _ dis ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact disjoint_width _ (ih _ ha) (ih _ hb) dis
    · exact ih _ hv

private theorem Chain.insertDoubles (c : Chain t xs) (ha : a ∈ t::xs) (k : Nat) :
    ∃ u ys, Chain u ys ∧ ys.length ≤ xs.length+k ∧
      (∀ v ∈ t::xs, v ∈ u::ys) ∧ 2^k*a ∈ u::ys := by
  induction k with
  | zero => exact ⟨_,_,c,by simp,fun _ hv => hv,by simpa only [Nat.pow_zero,Nat.one_mul] using ha⟩
  | succ k ih =>
    obtain ⟨u,ys,cy,len,keep,save⟩ := ih
    obtain ⟨w,zs,cz,_,bound,preserve,shift⟩ := cy.insertSum save save
    rw [show 2^(k+1)*a = 2^k*a + 2^k*a by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul]]
    exact ⟨_,_,cz,by omega,fun v hv => preserve _ (keep v hv),shift⟩

/-- Replace a set bit at position i by a copy of the starting value shifted
by width*i. A doubling then costs at most width additions. At width zero
doubling costs nothing, so only the disjoint joins are counted. -/
private theorem CarryFree.simulate (c : CarryFree t xs d j) (start : Chain s init) (width : Nat) :
    ∃ u ys, Chain u ys ∧ ys.length ≤ init.length + width*d+j ∧
      (∀ v ∈ s::init, v∈u::ys) ∧
      ∀ v ∈ t::xs, digitValue (2^width) v * s ∈ u::ys := by
  induction c with
  | one =>
    refine ⟨_,_,start,by simp,fun _ hv => hv,?_⟩
    intro v hv
    simp only [List.mem_singleton] at hv
    subst v; simp [digitValue]
  | @double t xs d j a _ ha _ ih =>
    obtain ⟨u,ys,cy,len,initial,marks⟩ := ih
    obtain ⟨w,zs,cz,bound,keep,shift⟩ := cy.insertDoubles (marks _ ha) width
    refine ⟨_,_,cz,by rw [Nat.mul_succ]; omega,fun _ hv => keep _ (initial _ hv),?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simpa [digitValue_double,Nat.mul_assoc] using shift
    · exact keep _ (marks _ hv)
  | @join t xs d j a b _ ha hb _ dis ih =>
    obtain ⟨u,ys,cy,len,initial,marks⟩ := ih
    obtain ⟨w,zs,cz,_,bound,keep,sum⟩ := cy.insertSum (marks _ ha) (marks _ hb)
    refine ⟨_,_,cz,by omega,fun _ hv => keep _ (initial _ hv),?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simpa [digitValue_join _ _ _ dis,Nat.add_mul] using sum
    · exact keep _ (marks _ hv)

theorem digitValue_weight_shift (v s : Nat) : digitValue 1 (2^s*v)=digitValue 1 v := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [show 2^(s+1)*v=2^s*v+2^s*v by simp [Nat.pow_succ,Nat.mul_two,Nat.add_mul],
      digitValue_double,Nat.one_mul,ih]

theorem digitValue_weight_le (h : v<2^n) : digitValue 1 v≤n := by
  induction n generalizing v with
  | zero =>
    have eq : v=0 := by simpa using h
    simp [eq,digitValue]
  | succ n ih =>
    rw [Nat.pow_succ] at h
    have := ih (v:=v/2) (by omega)
    rw [digitValue_step]
    simp only [Nat.one_mul]; omega

/-- Project every value to its number of set bits. One ordinary chain can
retain all the resulting weights, even when their original order decreases. -/
theorem CarryFree.allWeights (c : CarryFree (M n) xs d j) :
    ∃ zs, Chain n zs ∧ zs.length≤j ∧ ∀ v∈M n::xs, digitValue 1 v∈n::zs := by
  obtain ⟨u,ys,cy,len,_,marks⟩ := c.simulate Chain.one 0
  simp only [Nat.pow_zero,Nat.mul_one] at marks
  have finish := marks _ List.mem_cons_self
  rw [weight_mersenne] at finish
  obtain ⟨zs,k,cut⟩ := cy.cut finish
  have := cut.length
  simp only [List.length_nil,Nat.zero_mul,Nat.zero_add] at len
  refine ⟨_,cut.start_chain,by omega,?_⟩
  intro v mem
  have hi := c.toChain.max_entry v mem
  have positive := Nat.two_pow_pos n
  unfold M at hi
  have w := digitValue_weight_le (v:=v) (n:=n) (by omega)
  by_cases eq : digitValue 1 v=n
  · simp [eq]
  · exact cut.earlier (by omega) (marks _ mem)

/-- In particular all shifted all-ones blocks survive as their widths. -/
theorem CarryFree.weightProfile (c : CarryFree (M n) xs d j) :
    ∃ zs, Chain n zs ∧ zs.length≤j ∧ ∀ w<n, ∀ s,
      2^s*M w ∈ M n::xs → w ∈ n::zs := by
  obtain ⟨zs,chain,len,keep⟩ := c.allWeights
  exact ⟨zs,chain,len,fun w _ s mem => by
    simpa only [digitValue_weight_shift,weight_mersenne] using keep _ mem⟩


theorem bit_of_disjoint_sum (dis : a &&& b=0) (bit : b.testBit k=true) :
    (a+b).testBit k=true := by
  induction k generalizing a b with
  | zero =>
    have := (disjoint_parts dis).1
    simp only [Nat.testBit_zero,decide_eq_true_eq] at bit ⊢
    omega
  | succ k ih =>
    have ⟨lo,sub⟩ := disjoint_parts dis
    simp only [Nat.testBit_add_one] at bit ⊢
    exact (show (a+b)/2=a/2+b/2 by omega) ▸ ih sub bit

/-- Check proposed entries in decreasing order. Prefer a saved half for
even entries, otherwise look for a pair with disjoint supports. -/
def carryCheck (t : Nat) : List Nat → Option (Nat × Nat)
  | [] => if t=1 then some (0,0) else none
  | p::ps => do
    let (d,j) ← carryCheck p ps
    if p ≥ t then none
    else if ∃ a ∈ p::ps, t=a+a then some (d+1,j)
    else if ∃ a ∈ p::ps, ∃ b ∈ p::ps, t=a+b ∧ a &&& b=0 then some (d,j+1)
    else none

theorem carryCheck_sound (ok : carryCheck t xs = some (d,j)) : CarryFree t xs d j := by
  induction xs generalizing t d j with
  | nil =>
    simp only [carryCheck] at ok
    split at ok
    · rename_i ht
      subst t; cases ok; exact .one
    · contradiction
  | cons p ps ih =>
    simp only [carryCheck] at ok
    cases prev : carryCheck p ps with
    | none => simp [prev] at ok
    | some dj =>
      obtain ⟨pd,pj⟩ := dj
      simp only [prev] at ok
      split at ok
      · contradiction
      · rename_i inc
        split at ok
        · rename_i doubled
          obtain ⟨a,ha,rfl⟩ := doubled
          cases ok
          exact .double (ih prev) ha (by omega)
        · split at ok
          · rename_i joined
            obtain ⟨a,ha,b,hb,rfl,dis⟩ := joined
            cases ok
            exact .join (ih prev) ha hb (by omega) dis
          · contradiction

end Scholz

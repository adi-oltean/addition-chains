import ScholzTightCarry
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Reverse

/-! A bound on the number of carries limits the shifts at repeated
parents in the middle of a path. Several such additions compose to
give a polynomial of small degree with many terms. -/
namespace Scholz.FreeShift.Layout
open Polynomial
open ShiftGraph (spend)
variable {g : Layout}

-- These lemmas of the four-carry proof also apply to a window of arbitrary width.
open private cut_bound spent_skipCap center paths_through propagate_loss depth_of_many
  evaluate spent_mono from ScholzTightCarry

private theorem repeated_block (g : Layout) (ok : g.Valid r) (hi : i≤r)
    (level : g.repeats i=k+l)
    (short : ∀ u, u<i → 2^k≤g.mass u → 2≤g.paths u i → g.cap u≤K) :
    ∃ f a e : ℕ[X], g.poly i=f*a+e ∧ f.eval 1=2^l ∧ f.natDegree≤l*K ∧ 2^k≤a.eval 1 := by
  induction i using Nat.strong_induction_on generalizing l with
  | h i ih =>
    by_cases finished : l=0
    · subst l
      refine ⟨1,g.poly i,0,by simp,by simp,by simp,?_⟩
      simpa only [level,Nat.add_zero] using (g.mass_bounds ok i hi).1
    cases i with
    | zero => simp [repeats] at level; omega
    | succ t =>
      let a := g.parent (t+1) false
      let b := g.parent (t+1) true
      have pa : a≤t := g.prior t false
      have pb : b≤t := g.prior t true
      have next : g.repeats (t+1)=if a=b then g.repeats a+1 else max (g.repeats a) (g.repeats b) :=
        by rw [repeats]
      have along {u x : Nat} (early : u≤t) (side : x=a ∨ x=b) (used : 2≤g.paths u x) :
          2≤g.paths u (t+1) := by
        rw [g.paths_succ (by omega : u≠t+1)]
        change 2≤g.paths u a+g.paths u b
        rcases side with rfl|rfl <;> omega
      have keep {x : Nat} (side : x=a ∨ x=b) (hx : x≤t) (u : Nat) (ux : u<x)
          (big : 2^k≤g.mass u) (used : 2≤g.paths u x) : g.cap u≤K :=
        short u (by omega) big (along (by omega) side used)
      have row := ok.step t (by omega)
      change g.poly (t+1)=X^_ *g.poly a+X^_ *g.poly b at row
      rw [next] at level
      by_cases same : a=b
      · rw [if_pos same] at level
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero finished
        have smaller : g.repeats a=k+j := by omega
        obtain ⟨f,A,e,split,mass,deg,big⟩ := ih a (by omega) (by omega) smaller
          (keep (Or.inl rfl) pa)
        let F : ℕ[X] := X^(g.shift (t+1) false)+X^(g.shift (t+1) true)
        have heavy := (g.mass_bounds ok a (by omega)).1
        have used : 2≤g.paths a (t+1) := by
          rw [g.paths_succ (by omega : a≠t+1)]
          change 2≤g.paths a a+g.paths a b
          rw [←same,g.paths_self]
        have budget := short a (by omega) ((Nat.pow_le_pow_right (by decide : 0<2)
          (show k≤g.repeats a by omega)).trans heavy) used
        have fitL := ok.fits t (by omega) false
        have fitR := ok.fits t (by omega) true
        change _≤g.cap b at fitR
        rw [←same] at fitR
        have degF : F.natDegree≤K := (natDegree_add_le _ _).trans (max_le
          (by rw [natDegree_X_pow]; exact fitL.trans budget)
          (by rw [natDegree_X_pow]; exact fitR.trans budget))
        refine ⟨F*f,A,F*e,?_,?_,?_,big⟩
        · rw [row,←same,split]; dsimp [F]; ring
        · simp [F,mass,pow_succ,Nat.mul_comm]
        · have := natDegree_mul_le (p:=F) (q:=f)
          rw [Nat.succ_mul]; omega
      · rw [if_neg same] at level
        have extend (x : Nat) (side : x=a ∨ x=b) (hx : x≤t) (h : g.repeats x=k+l)
            (s : Nat) (p : ℕ[X]) (rowx : g.poly (t+1)=X^s*g.poly x+p) :
            ∃ f A e : ℕ[X], g.poly (t+1)=f*A+e ∧ f.eval 1=2^l ∧
              f.natDegree≤l*K ∧ 2^k≤A.eval 1 := by
          obtain ⟨f,A,e,split,mass,deg,big⟩ := ih x (by omega) (by omega) h (keep side hx)
          exact ⟨f,X^s*A,X^s*e+p,by rw [rowx,split]; ring,mass,deg,by simpa using big⟩
        by_cases le : g.repeats b≤g.repeats a
        · exact extend a (Or.inl rfl) pa (by omega) _ _ row
        · exact extend b (Or.inr rfl) pb (by omega) _ _ (row.trans (add_comm _ _))

private theorem thin_product_column (a b : ℕ[X]) (thinA : ∀ j, a.coeff j≤1)
    (thinB : ∀ j, b.coeff j≤1) (deg : (a*b).natDegree≤D) (j : Nat) :
    (a*b).coeff j≤D-j+1 := by
  by_cases outside : (a*b).natDegree<j
  · rw [coeff_eq_zero_of_natDegree_lt outside]; omega
  let t := (a*b).natDegree-j
  have ht : t≤(a*b).natDegree := Nat.sub_le _ _
  have back : (a*b).reverse.coeff t=(a*b).coeff j := by
    rw [coeff_reverse]
    congr 1
    change (if t≤(a*b).natDegree then (a*b).natDegree-t else t)=j
    rw [if_pos ht]
    dsimp [t]; omega
  rw [←back,reverse_mul_of_domain,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have bound (k : Nat) : a.reverse.coeff k*b.reverse.coeff (t-k)≤1 := by
    simp only [coeff_reverse]
    exact (Nat.mul_le_mul (thinA _) (thinB _)).trans (by decide)
  have cmp := Finset.sum_le_sum (s:=Finset.range (t+1)) (fun k _ => bound k)
  simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at cmp
  exact cmp.trans (by dsimp [t]; omega)

theorem coeff_sum_le (q : ℕ[X]) (s : Finset Nat) : ∑ j ∈ s, q.coeff j≤q.eval 1 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simpa only [coeff_add,eval_add,Finset.sum_add_distrib] using Nat.add_le_add hp hq
  | monomial j a =>
    simp only [coeff_monomial,eval_monomial,one_pow,mul_one,Finset.sum_ite_eq]
    split <;> omega

/-- If a thin product supplies the highest K+1 columns below an omitted
top bit, carries into these columns have multiplicities at least
1,2,...,K+2 in descending order. -/
theorem upper_window_carries (p : ℕ[X]) (v : p.eval 2=M (b+K+3))
    (deg : p.natDegree≤b+K+1)
    (window : ∀ j≤K, p.coeff (b+K+1-j)≤j+1) :
    b+K+3+(∑ j ∈ Finset.range (K+2), (j+1))≤p.eval 1 := by
  obtain ⟨q,eq⟩ := (carry_normal_form p _).mp v
  have mass := carry_mass eq
  have column {u : Nat} (h : u+1<b+K+3) :
      p.coeff (u+1)+q.coeff u=1+2*q.coeff (u+1) := by
    have c := congrArg (fun f : ℕ[X] => f.coeff (u+1)) eq
    rw [two_mul] at c ⊢
    simpa only [coeff_add,coeff_X_mul,ones_coeff,if_pos h] using c
  have descend (j : Nat) (hj : j≤K+1) : j+1≤q.coeff (b+K+1-j) := by
    induction j with
    | zero =>
      have c := column (u:=b+K+1) (by omega)
      rw [coeff_eq_zero_of_natDegree_lt (by omega)] at c
      simpa using (show 1≤q.coeff (b+K+1) by omega)
    | succ j ih =>
      have prev := ih (by omega)
      have thin := window j (by omega)
      have c := column (u:=b+K+1-(j+1)) (by omega)
      rw [show b+K+1-(j+1)+1=b+K+1-j by omega] at c
      omega
  let s := Finset.range (K+2)
  let f := fun j => b+K+1-j
  have inject : Set.InjOn f (s : Set Nat) := by
    intro a ha c hc same
    have ha' := Finset.mem_range.mp ha
    have hc' := Finset.mem_range.mp hc
    dsimp [f] at same; omega
  have cmp := Finset.sum_le_sum (s:=s) (fun j hj => descend j (by have := Finset.mem_range.mp hj; omega))
  have bound := coeff_sum_le q (s.image f)
  rw [Finset.sum_image inject] at bound
  exact mass ▸ Nat.add_le_add_left (cmp.trans bound) _

private theorem middle_cap (ok : g.Valid r) (hi : i≤r) (hv : v<i)
    (value : (g.poly i).eval 2=M (b+K+3)) (budget : spend g.cap i≤b+K+1)
    (loss : g.mass i≤b+K+3+c) (limit : c<∑ j ∈ Finset.range (K+2), (j+1))
    (heavy : c<g.mass v) (often : c<g.paths v i) : g.cap v≤K := by
  by_contra wide
  let a := g.poly v
  let B := g.uses v i
  let e := g.bypass v i
  have split : g.poly i=a*B+e := g.decompose ok v i hi
  have saving := spent_skipCap g.cap v i
  rw [if_pos hv] at saving
  have early := g.bypass_degree ok v i hi
  change e.natDegree≤_ at early
  have thinA (j : Nat) : a.coeff j≤1 := by
    by_contra h
    have cut := cut_bound a B e (weight_lt_of_repeated _ (i:=j) (by omega))
    rw [←split,value,weight_mersenne] at cut
    change b+K+3+g.paths v i≤g.mass i at cut
    omega
  have thinB (j : Nat) : B.coeff j≤1 := by
    by_contra h
    have cut := cut_bound B a e (weight_lt_of_repeated _ (i:=j) (by omega))
    rw [mul_comm B a,←split,value,weight_mersenne] at cut
    change b+K+3+g.mass v≤g.mass i at cut
    omega
  have deg := (g.degree_budget ok i hi).trans budget
  have prod : (a*B).natDegree≤b+K+1 := by
    by_contra high
    have absent := coeff_eq_zero_of_natDegree_lt (show (g.poly i).natDegree<(a*B).natDegree by omega)
    rw [split,coeff_add,coeff_natDegree] at absent
    have nonzero : a*B≠0 := by rintro eq; simp [eq] at high
    have := leadingCoeff_ne_zero.mpr nonzero
    omega
  have window (j : Nat) (hj : j≤K) : (g.poly i).coeff (b+K+1-j)≤j+1 := by
    have hit := thin_product_column a B thinA thinB prod (b+K+1-j)
    rw [split,coeff_add,coeff_eq_zero_of_natDegree_lt (show e.natDegree<b+K+1-j by omega),add_zero]
    omega
  have count := upper_window_carries _ value deg window
  change b+K+3+_≤g.mass i at count
  omega

/-- A carry budget bounds the shift at every row with many incoming
and outgoing paths. Repeated additions through enough such rows give
more terms than degree slots, and the collision is reused too often. -/
theorem carries_from_window (ok : g.Valid r) (hi : i≤r)
    (value : (g.poly i).eval 2=M (b+K+3)) (budget : spend g.cap i≤b+K+1)
    (limit : c<∑ j ∈ Finset.range (K+2), (j+1)) (copies : c<2^k) (pos : 0<k)
    (collision : l*K+1<2^l) (deep : 2*k+l≤g.repeats i+1) : b+K+3+c<g.mass i := by
  by_contra no
  have ancestor : ∃ v≤i, g.repeats v=k+l ∧ 2^k≤2*g.paths v i := by
    by_cases full : g.repeats i=k+l
    · refine ⟨i,le_rfl,full,?_⟩
      rw [g.paths_self,show k=1 by omega]; decide
    obtain ⟨v,V,vV,Vi,_,_,level,_,paths,_⟩ := center g ok (k+l) i hi (by omega)
    have enough := Nat.pow_le_pow_right (by decide : 0<2) (show k≤g.repeats i-(k+l)+1 by omega)
    rw [Nat.pow_succ] at enough
    exact ⟨v,by omega,level,by omega⟩
  obtain ⟨v,vi,level,many⟩ := ancestor
  have bounded (u : Nat) (uv : u<v) (heavy : 2^k≤g.mass u) (used : 2≤g.paths u v) :
      g.cap u≤K := by
    have through := paths_through g u v i uv.le
    have atLeast := Nat.mul_le_mul_right (g.paths v i) used
    exact middle_cap ok hi (by omega) value budget (by omega) limit (by omega) (by omega)
  obtain ⟨f,A,e,split,mass,degree,heavy⟩ := g.repeated_block ok (by omega : v≤r) level bounded
  have duplicate : ∃ j, 2≤f.coeff j := by
    by_contra! thin
    have bound := Finset.sum_le_sum (s:=Finset.range (f.natDegree+1))
      (fun j _ => show f.coeff j≤1 by have := thin j; omega)
    rw [←mass,eval_eq_sum_range] at collision
    simp only [one_pow,mul_one] at collision
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one] at bound
    omega
  obtain ⟨j,hj⟩ := duplicate
  have hit := cut_bound f A e (weight_lt_of_repeated f hj)
  rw [←split] at hit
  have out := propagate_loss g ok hi (by have := Nat.two_pow_pos k; omega) hit
  rw [value,weight_mersenne] at out
  omega

/-- For large enough binary length, the rational growth bound forces
many repeated parents among circuits with only a few extra joins. -/
private theorem growth_room (s t L : Nat) (positive : 0<s)
    (room : 3*s+t≤L) : (13/8:ℚ)^(L+s)*(16/13:ℚ)^t<2^L := by
  have strict := pow_lt_pow_left₀ (by norm_num : (13/8:ℚ)<(16/13:ℚ)^3)
    (by norm_num) positive.ne'
  rw [←pow_mul] at strict
  have more : (16/13:ℚ)^(3*s+t)≤(16/13:ℚ)^L := pow_le_pow_right₀ (by norm_num) room
  have gain := (mul_lt_mul_of_pos_right strict (by positivity : (0:ℚ)<(16/13:ℚ)^t)).trans_le
    (by rwa [←pow_add] : (16/13:ℚ)^(3*s)*(16/13:ℚ)^t≤(16/13:ℚ)^L)
  have scaled := mul_lt_mul_of_pos_left gain (by positivity : (0:ℚ)<(13/8:ℚ)^L)
  rwa [←mul_pow,show (13/8:ℚ)*(16/13:ℚ)=2 by norm_num,←mul_assoc,←pow_add] at scaled

/-- At a width with log₂ n ≥ 7k+8, every ordinary chain attaining
the population lower bound and having at least log₂ n+2 unequal additions
requires at least 2^k unit carries, for k positive. -/
theorem population_carry_growth (ok : g.Valid r) (hi : i≤r) (ij : i≤j)
    (hk : 0<k) (wide : 7*k+8≤n.log2) (joins : n.log2+2≤j)
    (cost : j+spend g.cap i≤n+n.log2) (value : (g.poly i).eval 2=M n) :
    n+2^k≤g.mass i := by
  by_contra few
  have pos : n≠0 := by rintro rfl; simp at wide
  have power := Nat.log2_self_le pos
  have linear := Nat.lt_two_pow_self (n:=k)
  have space := Nat.pow_le_pow_right (by decide : 0<2) (show k+2≤n.log2 by omega)
  rw [Nat.pow_add] at space
  have fit : 2^k+3≤n := by omega
  let b := n-(2^k+3)
  have width : n=b+2^k+3 := by dsimp [b]; omega
  have low : n-(k+2)≤(g.poly i).natDegree := by
    by_contra low
    have test := capped_mass (d:=n-(k+2)) (k:=k+2) (g.poly i)
      (show (g.poly i).eval 2=M (n-(k+2)+(k+2)) by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
    change n-(k+2)+(2^(k+2)-1)≤g.mass i at test
    rw [Nat.pow_add] at test
    omega
  have degree := g.degree_budget ok i hi
  have upper : i≤n.log2+(k+2) := by omega
  have weight := polynomial_weight (g.poly i)
  rw [value,weight_mersenne] at weight
  change n≤g.mass i at weight
  have threshold := growth_room (k+2) (4*k+2) n.log2 (by omega) (by omega)
  have many := threshold.trans_le (show (2:ℚ)^n.log2≤g.mass i by exact_mod_cast power.trans weight)
  have deep := depth_of_many g ok hi upper many
  have lim : 2^k-1<∑ u ∈ Finset.range (2^k+2), (u+1) := by
    have one := Finset.single_le_sum (s:=Finset.range (2^k+2)) (f:=fun u : Nat => u+1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : 2^k<2^k+2))
    omega
  have collision : (2*k+2)*2^k+1<2^(2*k+2) := by
    rw [show 2*k+2=k+(k+2) by omega,Nat.pow_add,Nat.pow_add]
    have gap : 2*k+4≤2^k*2^2 := by omega
    have mul := Nat.mul_le_mul_right (2^k) gap
    have pw := Nat.two_pow_pos k
    nlinarith
  have out := g.carries_from_window (k:=k) (l:=2*k+2) ok hi (width ▸ value)
    (by omega) lim (by have := Nat.two_pow_pos k; omega) hk collision (by omega)
  have pw := Nat.two_pow_pos k
  omega

/-- Every paid layout at the population minimum obeys the carry bound,
for every width with at least three set bits satisfying the threshold. -/
theorem layout_population_carry_growth (ok : g.Valid r) (hi : i≤r)
    (hk : 0<k) (wide : 7*k+8≤n.log2) (bits : 3≤digitValue 1 n)
    (cost : i+spend g.cap i≤n+n.log2) (value : (g.poly i).eval 2=M n) :
    n+2^k≤g.mass i := by
  have pos : 0<n := by by_contra h; rw [show n=0 by omega] at wide; simp at wide
  obtain ⟨ps,pg,mem⟩ := g.formal ok hi
  have hit := List.mem_map_of_mem (f:=eval 2) (mem i le_rfl)
  rw [value] at hit
  have joins := lower_of_three_bits pos bits (evaluate pg) hit
  exact g.population_carry_growth ok hi le_rfl hk wide joins cost value

theorem ordinary_population_carry_growth (hk : 0<k) (wide : 7*k+8≤n.log2)
    (bits : 3≤digitValue 1 n) (trace : OddSeed.Steps (M n) xs j)
    (cost : xs.length≤n+n.log2) :
    ∃ ps, Formal j ps ∧ ∃ p∈ps, p.eval 2=M n ∧ n+2^k≤p.eval 1 := by
  have pos : 0<n := by by_contra h; rw [show n=0 by omega] at wide; simp at wide
  obtain ⟨g,i,ok,ij,value,paid⟩ := of_steps pos trace
  have spent := spent_mono g.cap (show i≤j+1 by omega)
  obtain ⟨ps,pg,mem⟩ := g.formal ok le_rfl
  exact ⟨ps,pg,g.poly i,mem i ij,value,
    g.population_carry_growth ok ij ij hk wide (ordinary_joins pos bits trace) (by omega) value⟩

/-- For three-bit exponents the binary star construction has the exact
minimum cost among all layouts with strictly fewer than 2^k carries,
once the width passes the stated threshold. -/
theorem three_bits_carry_window (hk : 0<k) (wide : 7*k+8≤n.log2) (bits : digitValue 1 n=3) :
    (∃ (h : Layout) (j : Nat), h.Valid j ∧ h.poly j=ones n ∧ j+spend h.cap j=n+n.log2+1) ∧
    ∀ (h : Layout) (j : Nat), h.Valid j → (h.poly j).eval 2=M n → h.mass j<n+2^k →
      n+n.log2+1≤j+spend h.cap j := by
  have pos : 0<n := by by_contra h; rw [show n=0 by omega] at wide; simp at wide
  have enough : 512≤n := (Nat.le_log2 pos.ne').mp (show 9≤n.log2 by omega)
  refine ⟨(three_bits_few_carries enough bits).1,?_⟩
  intro h j ok value small
  by_contra cheap
  have bound := h.layout_population_carry_growth ok le_rfl hk wide (by omega) (by omega) value
  omega

end Scholz.FreeShift.Layout

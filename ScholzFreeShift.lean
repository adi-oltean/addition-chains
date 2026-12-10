import ScholzPopulation
import ScholzOdd
import ScholzHansen
import ScholzCircuit
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Scholz.FreeShift

inductive Program : Nat → List Nat → Prop where
  | start : Program 0 [1]
  | join {j vs a b} (s t : Nat) : Program j vs → a∈vs → b∈vs →
      Program (j+1) ((2^s*a+2^t*b)::vs)

local notation "wt" => digitValue 1

def NoBinomial (n : Nat) := ∀ d : Nat, ¬ (2^d+1)∣n

/-- Every binary binomial is coprime to an odd-width Mersenne number.
A common divisor divides both 2^(nd)-1 and 2^(nd)+1. -/
theorem mersenne_coprime (hn : Odd n) (d : Nat) : (M n).Coprime (2^d+1) := by
  let g := Nat.gcd (M n) (2^d+1)
  have left : g∣M n := Nat.gcd_dvd_left _ _
  have right : g∣2^d+1 := Nat.gcd_dvd_right _ _
  have u : g∣2^(n*d)-1 :=
    dvd_trans left (Nat.pow_sub_one_dvd_pow_sub_one (x:=2) (dvd_mul_right n d))
  have v : g∣2^(n*d)+1 := dvd_trans right (by
    simpa only [one_pow,←Nat.pow_mul,Nat.mul_comm d n] using
      (hn.nat_add_dvd_pow_add_pow (x:=2^d) (y:=1)))
  have di := Nat.dvd_sub v u
  have p := Nat.two_pow_pos (n*d)
  rw [show 2^(n*d)+1-(2^(n*d)-1)=2 by omega] at di
  change g=1
  have small := Nat.le_of_dvd (by decide : 0<2) di
  have nonzero : g≠0 := by rintro eq; simp [eq] at di
  rcases show g=1 ∨ g=2 by omega with h|h
  · exact h
  · have pos : 0<n := by obtain ⟨k,hk⟩ := hn; omega
    have even : 2∣2^n := dvd_pow_self 2 (by omega)
    change g∣2^n-1 at left
    rw [h] at left
    have := Nat.two_pow_pos n; omega

theorem odd_mersenne (hn : Odd n) : NoBinomial (M n) := by
  intro d divides
  have cop := mersenne_coprime hn d
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_eq_right divides] at cop
  have := Nat.two_pow_pos d
  omega

theorem wt_mul (a b : Nat) : wt (a*b)≤wt a*wt b := by
  by_cases zero : a=0
  · simp [zero,show wt 0=0 by decide +kernel]
  have smaller := wt_mul (a/2) b
  have val : a*b=2*((a/2)*b)+(a%2)*b := by
    rw [←Nat.mul_assoc,←Nat.add_mul, Nat.div_add_mod]
  have mass : wt a=a%2+wt (a/2) := by rw [digitValue]; simp [zero]
  rw [val,mass,Nat.add_mul]
  have join := weight_add_le (2*((a/2)*b)) ((a%2)*b)
  change wt (2*((a/2)*b)+(a%2)*b)≤wt (2^1*((a/2)*b))+wt ((a%2)*b) at join
  rw [digitValue_weight_shift] at join
  rcases show a%2=0 ∨ a%2=1 by omega with h|h <;> simp [h,show wt 0=0 by decide +kernel] at * <;> omega
termination_by a
decreasing_by omega

private abbrev Terms := List (Nat × Nat)

private def value (ts : Terms) := (ts.map fun z => z.2*z.1).sum

private def mass (ts : Terms) := (ts.map fun z => wt z.2).sum

private def weightSum (ts : Terms) := (ts.map Prod.snd).sum

private def Various (ts : Terms) := ∃ e∈ts, ∃ f∈ts, e.1≠f.1

private def Valid (ts : Terms) (vs : List Nat) := ∀ e∈ts, e.1∈vs ∧ 0<e.2

private theorem homogeneous {ts : Terms} (same : ∀ e∈ts, e.1=v) :
    value ts=weightSum ts*v ∧ wt (weightSum ts)≤mass ts := by
  induction ts with
  | nil => simp [value,weightSum,mass,show wt 0=0 by decide +kernel]
  | cons z ts ih =>
    have ⟨ev,wm⟩ := ih (fun e he => same e (List.mem_cons_of_mem _ he))
    have hz := same z List.mem_cons_self
    have cmp := weight_add_le z.2 (weightSum ts)
    change z.2*z.1+value ts=(z.2+weightSum ts)*v ∧ wt (z.2+weightSum ts)≤wt z.2+mass ts
    exact ⟨by rw [Nat.add_mul,hz,ev],by omega⟩

private def expand (v a b s t : Nat) (ts : Terms) : Terms :=
  ts.flatMap fun z => if z.1=v then [(a,2^s*z.2),(b,2^t*z.2)] else [z]

private theorem expand_spec {v a b s t : Nat} (vdef : v=2^s*a+2^t*b)
    (ha : a∈vs) (hb : b∈vs) (valid : Valid ts (v::vs)) :
    let es := expand v a b s t ts
    value es=value ts ∧ Valid es vs ∧ mass es≤2*mass ts ∧
      ((∃ z∈ts, z.1≠v) → mass es<2*mass ts) := by
  induction ts with
  | nil => simp [expand,value,Valid,mass]
  | cons z ts ih =>
    obtain ⟨vz,pz⟩ := valid z List.mem_cons_self
    obtain ⟨ev,ok,m1,m2⟩ := ih (fun e he => valid e (List.mem_cons_of_mem _ he))
    let es := expand v a b s t ts
    change value es=value ts at ev
    change Valid es vs at ok
    change mass es≤2*mass ts at m1
    change (∃ z∈ts, z.1≠v) → mass es<2*mass ts at m2
    by_cases eq : z.1=v
    · have ex : expand v a b s t (z::ts)=(a,2^s*z.2)::(b,2^t*z.2)::es := by simp [expand,eq,es]
      dsimp only; rw [ex]
      change (2^s*z.2)*a+((2^t*z.2)*b+value es)=z.2*z.1+value ts ∧ _ ∧
        wt (2^s*z.2)+(wt (2^t*z.2)+mass es)≤2*(wt z.2+mass ts) ∧ _
      refine ⟨by rw [ev,eq,vdef]; ring,?_,by rw [digitValue_weight_shift,digitValue_weight_shift]; omega,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|old
        · exact ⟨ha,Nat.mul_pos (Nat.two_pow_pos _) pz⟩
        rcases List.mem_cons.mp old with rfl|tail
        · exact ⟨hb,Nat.mul_pos (Nat.two_pow_pos _) pz⟩
        exact ok e tail
      · rintro ⟨e,he,ne⟩
        have := m2 ⟨e,(List.mem_cons.mp he).resolve_left (by rintro rfl; contradiction),ne⟩
        change wt (2^s*z.2)+(wt (2^t*z.2)+mass es)<2*(wt z.2+mass ts)
        rw [digitValue_weight_shift,digitValue_weight_shift]; omega
    · have ex : expand v a b s t (z::ts)=z::es := by simp [expand,eq,es]
      dsimp only; rw [ex]
      have pos := weight_pos pz
      refine ⟨by change _+value es=_+value ts; rw [ev],?_,?_,?_⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl|tail
        · exact ⟨(List.mem_cons.mp vz).resolve_left eq,pz⟩
        exact ok e tail
      · change wt z.2+mass es≤2*(wt z.2+mass ts); omega
      · intro _; change wt z.2+mass es<2*(wt z.2+mass ts); omega

private theorem mass_mem {e : Nat×Nat} (h : e∈ts) : wt e.2≤mass ts := by
  induction ts with
  | nil => contradiction
  | cons z ts ih =>
    change _≤wt z.2+mass ts
    rcases List.mem_cons.mp h with rfl|old
    · omega
    · have := ih old; omega

private theorem mass_two (valid : Valid ts vs) (mixed : Various ts) : 2≤mass ts := by
  obtain ⟨e,he,f,hf,ne⟩ := mixed
  induction ts with
  | nil => contradiction
  | cons z ts ih =>
    have pe := weight_pos (valid e he).2
    have pf := weight_pos (valid f hf).2
    change 2≤wt z.2+mass ts
    rcases List.mem_cons.mp he with rfl|old
    · have := mass_mem ((List.mem_cons.mp hf).resolve_left (by rintro rfl; contradiction))
      omega
    rcases List.mem_cons.mp hf with rfl|other
    · have := mass_mem old; omega
    · have := ih (fun b hb => valid b (List.mem_cons_of_mem _ hb)) old other
      omega

private def limit : Nat → Nat
  | 0 | 1 => 1
  | j+2 => 2^(j+1)+1

private theorem monotone (j : Nat) : limit j≤limit (j+1) := by
  cases j with
  | zero => decide
  | succ j => cases j <;> simp [limit,Nat.pow_succ]

private theorem single_after_merge (j S w : Nat) (low : 2≤S) (cap : w<2*S) :
    w*limit j≤2^(j+1)*(S-1)+1 := by
  cases j with
  | zero => simp [limit]; omega
  | succ j =>
    cases j with
    | zero => simp [limit]; omega
    | succ k =>
      let q := 2^(k+1)
      have q2 : 2≤q := by dsimp [q]; rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
      have hh := Nat.mul_le_mul_right (q+1) (show w≤2*S-1 by omega)
      change w*(q+1)≤2^((k+1)+1+1)*(S-1)+1
      rw [Nat.pow_succ, Nat.pow_succ 2 (k+1)]
      change w*(q+1)≤q*2*2*(S-1)+1
      apply Nat.le_trans hh
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le low
      obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le q2
      rw [hx,hy,show 2*(2+x)-1=3+2*x by omega,show 2+x-1=1+x by omega]
      nlinarith

/-- Product of the factors introduced by adding two shifts of one value. -/
def binomials : List Nat → Nat
  | [] => 1
  | d::ds => (2^d+1)*binomials ds

theorem weight_after_factors (ds : List Nat) (q : Nat) :
    wt (binomials ds*q)≤2^ds.length*wt q := by
  induction ds with
  | nil => simp [binomials]
  | cons d ds ih =>
    have bound := weight_add_le (2^d*(binomials ds*q)) (binomials ds*q)
    rw [digitValue_weight_shift] at bound
    simpa [binomials,Nat.add_mul,Nat.mul_assoc,Nat.pow_succ,Nat.mul_two,Nat.add_mul] using
      (Nat.le_trans bound (Nat.add_le_add ih ih))

private theorem same_factor (s t a : Nat) :
    ∃ d u, 2^s*a+2^t*a=(2^d+1)*(2^u*a) := by
  have ordered (i j : Nat) (h : i≤j) : 2^i*a+2^j*a=(2^(j-i)+1)*(2^i*a) := by
    rw [Nat.add_mul,Nat.one_mul,←Nat.mul_assoc,←Nat.pow_add,show j-i+i=j by omega]
    omega
  rcases Nat.le_total s t with h|h
  · exact ⟨_,_,ordered _ _ h⟩
  · exact ⟨_,_,(Nat.add_comm _ _).trans (ordered _ _ h)⟩

/-- Unwind a sum of different stored values with total coefficient
weight S. Substitution increases S to at most 2S-1 while another term
survives. When all terms refer to one value, extract its common factors.
A heterogeneous sum always has at least one gate outside those factors. -/
private theorem stats (pg : Program j vs) :
    (∀ v∈vs, ∃ ds q h, ds.length+h=j ∧ v=binomials ds*q ∧ wt q≤limit h) ∧
    (∀ ts, Valid ts vs → Various ts →
      ∃ ds q h, ds.length+h=j ∧ value ts=binomials ds*q ∧ 0<h ∧
        wt q≤2^h*(mass ts-1)+1) := by
  induction pg with
  | start =>
    constructor
    · intro v hv
      obtain rfl := List.mem_singleton.mp hv
      exact ⟨[],1,0,rfl,rfl,by decide +kernel⟩
    · intro ts valid mixed
      obtain ⟨e,he,f,hf,ne⟩ := mixed
      have a := List.mem_singleton.mp (valid e he).1
      have b := List.mem_singleton.mp (valid f hf).1
      omega
  | @join j vs a b s t prev ha hb ih =>
    let v := 2^s*a+2^t*b
    obtain ⟨single,comb⟩ := ih
    constructor
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|old
      · by_cases eq : a=b
        · subst b
          obtain ⟨ds,q,h,len,ev,bound⟩ := single _ ha
          obtain ⟨d,u,factor⟩ := same_factor s t a
          exact ⟨d::ds,2^u*q,h,by simp; omega,
            by rw [factor,ev,binomials]; ring,by simpa only [digitValue_weight_shift] using bound⟩
        let es : Terms := [(a,2^s),(b,2^t)]
        have ev : value es=v := by simp [value,es,v]
        have ok : Valid es vs := by simp [es,Valid,ha,hb]
        have mixed : Various es := ⟨(a,2^s),List.mem_cons_self,(b,2^t),by simp [es],eq⟩
        have weights (k : Nat) : wt (2^k)=1 := by
          simpa only [Nat.mul_one,show wt 1=1 by decide +kernel] using digitValue_weight_shift 1 k
        have mass2 : mass es=2 := by simp [mass,es,weights]
        obtain ⟨ds,q,h,len,factor,pos,bound⟩ := comb es ok mixed
        refine ⟨ds,q,h+1,by omega,ev.symm.trans factor,?_⟩
        cases h with
        | zero => omega
        | succ h => simpa [limit,mass2] using bound
      · obtain ⟨ds,q,h,len,ev,bound⟩ := single _ old
        exact ⟨ds,q,h+1,by omega,ev,Nat.le_trans bound (monotone _)⟩
    · intro ts valid mixed
      let es := expand v a b s t ts
      obtain ⟨ev,ok,_,slack⟩ := expand_spec (v:=v) rfl ha hb valid
      have strict : mass es<2*mass ts := by
        obtain ⟨e,he,f,hf,ne⟩ := mixed
        by_cases z : e.1=v
        · exact slack ⟨f,hf,by omega⟩
        · exact slack ⟨e,he,z⟩
      change value es=value ts at ev
      change Valid es vs at ok
      have full := mass_two valid mixed
      by_cases different : Various es
      · obtain ⟨ds,q,h,len,factor,_,bound⟩ := comb es ok different
        refine ⟨ds,q,h+1,by omega,ev ▸ factor,by omega,?_⟩
        have cap : mass es-1≤2*(mass ts-1) := by omega
        have scaled := Nat.mul_le_mul_left (2^h) cap
        rw [Nat.pow_succ,Nat.mul_assoc]
        omega
      · cases ex : es with
        | nil =>
          have empty : value ts=0 := by rw [←ev,ex]; rfl
          exact ⟨[],0,j+1,by simp,by simpa [binomials] using empty,by omega,
            by rw [show wt 0=0 by decide +kernel]; omega⟩
        | cons e rest =>
          have he : e∈es := ex ▸ List.mem_cons_self
          have same : ∀ z∈es,z.1=e.1 := by
            intro z hz; by_contra ne; exact different ⟨_,hz,_,he,ne⟩
          obtain ⟨factor,weight⟩ := homogeneous same
          obtain ⟨ds,q,h,len,split,bound⟩ := single _ (ok e he).1
          refine ⟨ds,weightSum es*q,h+1,by omega,?_,by omega,?_⟩
          · rw [←ev,factor,split]; ring
          · exact Nat.le_trans (wt_mul _ _) (Nat.le_trans (Nat.mul_le_mul weight bound)
              (single_after_merge h (mass ts) (mass es) full strict))

/-- Every shifted-addition circuit factors its output into k binomials
and a quotient with the weight bound for the remaining j-k gates. -/
theorem factor_weight (pg : Program j vs) (mem : v∈vs) :
    ∃ ds q h, ds.length+h=j ∧ v=binomials ds*q ∧ wt q≤2^(h-1)+1 ∧ wt q≤2^h := by
  obtain ⟨ds,q,h,len,eq,cap⟩ := (stats pg).1 _ mem
  refine ⟨ds,q,h,len,eq,?_⟩
  cases h with
  | zero => simp [limit] at *; omega
  | succ h =>
    cases h with
    | zero => simp [limit] at *; omega
    | succ k =>
      change wt q≤2^(k+1)+1 at cap
      have := Nat.two_pow_pos (k+1)
      simp only [Nat.add_sub_cancel,Nat.pow_succ 2 (k+1)]; omega

theorem weight_bound (pg : Program j vs) (mem : v∈vs) (clean : NoBinomial v) :
    wt v≤2^(j-1)+1 := by
  obtain ⟨ds,q,h,len,ev,bound,_⟩ := factor_weight pg mem
  cases ds with
  | nil => simp [binomials] at ev len; simpa [ev,←len] using bound
  | cons d ds =>
    exact False.elim (clean d ⟨binomials ds*q,by rw [ev,binomials,Nat.mul_assoc]⟩)

theorem mersenne_width (pg : Program j vs) (mem : M n∈vs) (odd : Odd n) :
    n≤2^(j-1)+1 := by
  simpa only [weight_mersenne] using weight_bound pg mem (odd_mersenne odd)

/-- An exponent addition costs one gate when binary shifts are free. -/
theorem of_hansen (h : Hansen m n xs) : Program xs.length (M n::xs.map M) := by
  induction h with
  | one => exact .start
  | mark _ ih => exact ih
  | @add a t xs b prev hb _ ih =>
    have mem {z} (hz : z∈t::xs) : M z∈M t::xs.map M := List.mem_map_of_mem hz
    have next := Program.join b 0 ih (mem prev.anchor_mem) (mem hb)
    simpa only [List.map_cons,List.length_cons,Nat.pow_zero,Nat.one_mul,←Scholz.join] using next

/-- Ignore all costs of a circuit's doubling rows. Every remaining join
is one gate in the free-shift model. -/
theorem of_runs (c : CircuitRuns rows cost) :
    ∃ vs, Program (rows.length-1) vs ∧
      ∀ v, Available rows v → ∃ w∈vs, ∃ s, v=2^s*w := by
  induction c with
  | start d =>
    refine ⟨[1],.start,?_⟩
    rintro v ⟨row,mem,s,_,eq⟩
    have := List.mem_singleton.mp mem
    subst row; exact ⟨1,List.mem_cons_self,s,eq.symm⟩
  | @add rows cost a b d prev ha hb ih =>
    obtain ⟨vs,pg,available⟩ := ih
    obtain ⟨u,mu,s,au⟩ := available _ ha
    obtain ⟨w,mw,t,bw⟩ := available _ hb
    have next := Program.join s t pg mu mw
    rw [←au,←bw] at next
    have pos : 0<rows.length := by cases prev <;> simp
    refine ⟨(a+b)::vs,by convert next using 1; simp; omega,?_⟩
    rintro v ⟨row,mem,k,cap,eq⟩
    rcases List.mem_cons.mp mem with rfl|old
    · exact ⟨_,List.mem_cons_self,k,eq.symm⟩
    obtain ⟨x,hx,l,ev⟩ := available _ ⟨_,old,k,cap,eq⟩
    exact ⟨x,List.mem_cons_of_mem _ hx,l,ev⟩

end Scholz.FreeShift

import ScholzCheckpoint

namespace Scholz

/-- Extend a prefix through the near-Mersenne pair. The five additions
outside the two doubling runs produce the shifted M(a), the near-Mersenne
value, M(y), the shifted M(b), and finally M(y+b). -/
theorem carryPair_seed {a h k x y b p q t : Nat} {xs : List Nat}
    (ha : 0<a) (hk : 2≤k) (hx : x=a+h) (hy : y=x+a) (hb : k+b=y+1) (cap : k≤y)
    (c : Chain t xs) (hp : p∈t::xs) (hq : q∈t::xs) (hc : 2^k-2∈t::xs)
    (pair : p+q=2^(h+1)*M a) (gap : p+M k=2^x) :
    Seed (y+b) (xs.length+(a-1)+(y-k)+5) [a,b,y] := by
  have pm (n : Nat) : M n+1=2^n := by unfold M; have := Nat.two_pow_pos n; omega
  have pow2 : 2≤2^k := Nat.le_trans (by decide : 2≤2^2) (Nat.pow_le_pow_right (by decide) hk)
  let e := 2^x*M a+p
  have high : 2^x*M a+2^x=2^y := by
    rw [←Nat.mul_add_one,pm,hy,Nat.pow_add]
  have near : e+M k=2^y := by dsimp [e]; omega
  have hl : e+(2^k-2)=M y := by have := pm k; have := pm y; omega
  have shifted : e+M y=2^k*M b := by
    have prod : 2^k*M b+2^k=2^(y+1) := by
      rw [←Nat.mul_add_one,pm,←Nat.pow_add,hb]
    rw [Nat.pow_succ] at prod
    have := pm y; have := pm k; omega
  have up₁ : 2^(a-1)*(2^(h+1)*M a)=2^x*M a := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show a-1+(h+1)=x by omega]
  have up₂ : 2^(y-k)*(2^k*M b)=2^y*M b := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show y-k+k=y by omega]
  obtain ⟨u,us,c₁,_,l₁,keep₁,first⟩ := c.insertSum hp hq
  rw [pair] at first
  obtain ⟨v,vs,c₂,l₂,keep₂,run₁⟩ := c₁.insertRun first (a-1)
  have left := run₁ _ (Nat.le_refl _)
  rw [up₁] at left
  obtain ⟨w,ws,c₃,_,l₃,keep₃,sum⟩ := c₂.insertSum left (keep₂ _ (keep₁ _ hp))
  change e∈w::ws at sum
  obtain ⟨z,zs,c₄,_,l₄,keep₄,full⟩ := c₃.insertSum sum (keep₃ _ (keep₂ _ (keep₁ _ hc)))
  rw [hl] at full
  obtain ⟨i,is,c₅,_,l₅,keep₅,second⟩ := c₄.insertSum (keep₄ _ sum) full
  rw [shifted] at second
  obtain ⟨j,js,c₆,l₆,keep₆,run₂⟩ := c₅.insertRun second (y-k)
  have left := run₂ _ (Nat.le_refl _)
  rw [up₂] at left
  obtain ⟨f,fs,cf,_,lf,keep,output⟩ := c₆.insertSum left (keep₆ _ (keep₅ _ full))
  have final : M (y+b)=2^y*M b+M y := by rw [Nat.add_comm y b,join]
  rw [←final] at output
  obtain ⟨hist,r,cut⟩ := cf.cut output
  have bpos : 0<M b := by
    have := Nat.pow_lt_pow_right (a:=2) (by decide) (show 0<b by omega)
    have := pm b; omega
  have ypos : 0<M y := by
    have := Nat.pow_lt_pow_right (a:=2) (by decide) (show 0<y by omega)
    have := pm y; omega
  have byBound := Nat.mul_le_mul_right (M b) (Nat.pow_le_pow_right (by decide : 0<2) cap)
  have ylt : M y<M (y+b) := by rw [final]; have := Nat.mul_pos (Nat.two_pow_pos y) bpos; omega
  have alt : 2^(h+1)*M a < M (y+b) := by
    have := Nat.mul_le_mul_right (M a)
      (Nat.pow_le_pow_right (by decide : 0<2) (show h+1≤x by omega))
    dsimp [e] at hl; omega
  refine ⟨hist,cut.start_chain,by have := cut.length; omega,?_⟩
  intro v hv
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl
  · exact ⟨h+1,by omega,cut.earlier alt (keep _ (keep₆ _ (keep₅ _ (keep₄ _ (keep₃ _ (keep₂ _ first))))))⟩
  · exact ⟨k,by omega,cut.earlier (by rw [final]; omega) (keep _ (keep₆ _ second))⟩
  · exact ⟨0,by omega,by simpa using cut.earlier ylt (keep _ (keep₆ _ (keep₅ _ full)))⟩

/-- The base chain for M(8) keeps 27. Doubling the width preserves it at
the usual cost, so the same constant is available for every later prefix. -/
private theorem powerBlock27 (r : Nat) (hr : 3≤r) :
    ∃ xs, Chain (M (2^r)) xs ∧ xs.length+1=2^r+r ∧
      27∈M (2^r)::xs ∧ 2∈M (2^r)::xs := by
  induction hr with
  | refl =>
    let xs := [153,102,51,27,24,12,6,3,2,1]
    exact ⟨xs,checkChain_sound (by decide +kernel),rfl,by decide,by decide⟩
  | @step r _ ih =>
    obtain ⟨xs,c,len,early,two⟩ := ih
    obtain ⟨ys,cy,ly,keep⟩ := doubleWidth (Nat.two_pow_pos _) c
    rw [Nat.pow_succ,Nat.mul_comm (2^r) 2]
    exact ⟨ys,cy,by omega,keep _ early,keep _ two⟩

/-- For every m=2^r with r≥3, width 4m+15 admits a seed keeping three
other Mersenne blocks. The setup 32 M(m)+27 equals 2^(m+5)-5. -/
theorem power_carry_seed (r : Nat) (hr : 3≤r) (m : Nat) (hm : m=2^r) :
    Seed (4*m+15) (4*m+15+r+4) [m+3,2*m+7,2*m+8] := by
  obtain ⟨xs,c,len,early,two⟩ := powerBlock27 r hr
  rw [←hm] at c len early two
  obtain ⟨u,us,c₁,l₁,keep₁,shifts⟩ := c.insertRun List.mem_cons_self 5
  have shifted := shifts 5 (by decide)
  obtain ⟨v,vs,c₂,_,l₂,keep₂,q⟩ := c₁.insertSum shifted (keep₁ _ early)
  obtain ⟨t,ts,c₃,_,l₃,keep₃,p⟩ := c₂.insertSum q (keep₂ _ (keep₁ _ two))
  have pm : M m+1=2^m := by unfold M; have := Nat.two_pow_pos m; omega
  have pm' : M (m+3)+1=2^m*8 := by
    unfold M; rw [Nat.pow_add]; have := Nat.two_pow_pos m; change 2^m*8-1+1=2^m*8; omega
  have result := carryPair_seed (a:=m+3) (h:=2) (k:=2) (x:=m+5) (y:=2*m+8) (b:=2*m+7)
    (by omega) (by decide) (by omega) (by omega) (by omega) (by omega)
    c₃ p (keep₃ _ q) (keep₃ _ (keep₂ _ (keep₁ _ two)))
    (by change 32*M m+27+2+(32*M m+27)=8*M (m+3); omega)
    (by rw [Nat.pow_add]; change 32*M m+27+2+3=2^m*32; omega)
  rw [show 2*m+8+(2*m+7)=4*m+15 by omega] at result
  obtain ⟨ys,cy,ly,cache⟩ := result
  exact ⟨ys,cy,by omega,cache⟩

/-- Two simultaneous bounds. The second bounds an even-plus-odd step.
Together they imply that after L≥1 additions any odd value is at most
2^(L-1)+1. -/
private theorem Chain.parity_bounds (c : Chain t xs) :
    (∀ o∈t::xs, o%2=1 → 2*o≤2^xs.length+2) ∧
    (∀ e∈t::xs, e%2=0 → ∀ o∈t::xs, o%2=1 → e+o≤2^xs.length+1) := by
  induction c with
  | one => decide
  | @add t xs a b prev ha hb _ ih =>
    obtain ⟨odd,mix⟩ := ih
    have mixed (p : (a+b)%2=1) : a+b≤2^xs.length+1 := by
      by_cases even : a%2=0
      · exact mix _ ha even _ hb (by omega)
      · have := mix _ hb (by omega) _ ha (by omega); omega
    have evenCap (o) (ho : o∈t::xs) (po : o%2=1) (pe : (a+b)%2=0) :
        a+b+o≤2*2^xs.length+1 := by
      by_cases ea : a%2=0
      · have := mix _ ha ea _ ho po
        have := mix _ hb (by omega) _ ho po; omega
      · have := odd _ ha (by omega); have := odd _ hb (by omega); have := odd _ ho po
        have := Nat.two_pow_pos xs.length
        by_cases large : 4≤2^xs.length <;> omega
    have maxOld (v) (hv : v∈t::xs) : v≤2^xs.length := Nat.le_trans (prev.max_entry _ hv) prev.growth
    simp only [List.length_cons,Nat.pow_succ]
    constructor
    · intro o ho po
      rcases List.mem_cons.mp ho with rfl|old
      · have := mixed po; omega
      · have := odd _ old po; omega
    · intro e he pe o ho po
      rcases List.mem_cons.mp he with rfl|he <;> rcases List.mem_cons.mp ho with rfl|ho
      · omega
      · have := evenCap _ ho po pe; omega
      · have := mixed po; have := maxOld _ he; omega
      · have := mix _ he pe _ ho po; omega

theorem Chain.odd_growth (c : Chain t xs) (odd : t%2=1) : 2*t≤2^xs.length+2 :=
  c.parity_bounds.1 _ List.mem_cons_self odd

/-- Reaching 2^r+3 needs at least r+2 additions for positive r. -/
theorem lower_pow_add_three (hr : 0<r) (c : Chain (2^r+3) xs) : r+2≤xs.length := by
  have ev : 2^r%2=0 := by cases r with
                           | zero => omega
                           | succ k => simp [Nat.pow_succ]
  have cap := c.odd_growth (by omega)
  by_cases short : xs.length≤r+1
  · have := Nat.pow_le_pow_right (by decide : 0<2) short
    rw [Nat.pow_succ] at this; omega
  · omega

/-- The exponent chain must take two additions from a to 2a+1, then
at least one more for each of 2a+2 and their sum. -/
private theorem marked_width_lower {a b y z l : Nat} (hb : b=2*a+1)
    (hy : y=b+1) (hz : z=y+b) (ca : Chain z ws)
    (ma : a∈z::ws) (mb : b∈z::ws) (my : y∈z::ws)
    (lower : ∀ as, Chain a as → l≤as.length) : l+4≤ws.length := by
  obtain ⟨ys,ky,toZ⟩ := ca.cut my
  obtain ⟨bs,kb,toY⟩ := toZ.start_chain.cut (toZ.earlier (by omega : b<y) mb)
  have am := toZ.earlier (by omega : a<y) ma
  obtain ⟨as,ka,toB⟩ := toY.start_chain.cut (toY.earlier (by omega : a<b) am)
  have ga := toB.growth
  have gb := toY.growth
  have gy := toZ.growth
  have skip : 2≤ka := by
    by_cases few : ka≤1
    · have := Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by decide : 0<2) few)
      simp only [Nat.pow_one] at this; omega
    · omega
  have bstep : kb≠0 := by rintro rfl; simp at gb; omega
  have ystep : ky≠0 := by rintro rfl; simp at gy; omega
  have := lower _ toB.start_chain
  have := toB.length; have := toY.length; have := toZ.length; omega

/-- Every carry-free derivation retaining the same blocks is at least one
addition longer than the constructive bound in power_carry_seed. -/
theorem power_carry_free_lower (r : Nat) (hr : 3≤r) (m : Nat) (hm : m=2^r)
    (c : CarryFree (M (4*m+15)) xs d j)
    (ma : 2^s*M (m+3)∈M (4*m+15)::xs) (mb : 2^t*M (2*m+7)∈M (4*m+15)::xs)
    (my : 2^u*M (2*m+8)∈M (4*m+15)::xs) : 4*m+15+r+5≤xs.length := by
  obtain ⟨ws,cw,lw,cache⟩ := c.weightProfile
  have joins := marked_width_lower (a:=m+3) (b:=2*m+7) (y:=2*m+8) (z:=4*m+15)
    (l:=r+2) (by omega) (by omega) (by omega) cw
    (cache _ (by omega) _ ma) (cache _ (by omega) _ mb) (cache _ (by omega) _ my)
    (fun as h => lower_pow_add_three (by omega) (hm ▸ h))
  have top := c.width _ List.mem_cons_self
  have powle : 2^(4*m+15)≤2^(d+1) := by unfold M at top; have := Nat.two_pow_pos (4*m+15); omega
  have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powle
  have := c.length; omega

/-- A star chain attains the carry-free lower bound, retaining all three
blocks unshifted. The exponent prefix 1,2,3,4,8,...,m keeps 3 for m+3. -/
theorem power_carry_free_attained (r : Nat) (hr : 3≤r) (m : Nat) (hm : m=2^r) :
    ∃ xs, CarryFree (M (4*m+15)) xs (4*m+14) (r+6) ∧ xs.length=4*m+15+r+5 ∧
      ∀ w∈[m+3,2*m+7,2*m+8], M w∈M (4*m+15)::xs := by
  have start (k : Nat) (hk : 2≤k) : ∃ ws, Star (2^k) ws ∧ ws.length=k+1 ∧ 1∈ws ∧ 3∈ws := by
    induction hk with
    | refl =>
      exact ⟨[3,2,1],((Star.one.add (b:=1) (by decide) (by decide)).add
        (b:=1) (by decide) (by decide)).add (b:=1) (by decide) (by decide),rfl,by decide,by decide⟩
    | @step k _ ih =>
      obtain ⟨ws,star,len,one,three⟩ := ih
      rw [Nat.pow_succ,Nat.mul_two]
      exact ⟨_,star.add List.mem_cons_self (Nat.two_pow_pos _),by simp [len],by simp [one],by simp [three]⟩
  obtain ⟨ws,base,len,one,three⟩ := start r (by omega)
  rw [←hm] at base
  let a := m+3
  have sa : Star a (m::ws) := base.add (List.mem_cons_of_mem _ three) (by decide)
  have twice := sa.add List.mem_cons_self (by dsimp [a]; omega)
  have sb := twice.add (b:=1) (by simp [one]) (by decide)
  have sy := sb.add (b:=1) (by simp [one]) (by decide)
  have sz := sy.add (b:=a+a+1) (by simp) (by dsimp [a]; omega)
  have ez : a+a+1+1+(a+a+1)=4*m+15 := by dsimp [a]; omega
  rw [ez] at sz
  obtain ⟨xs,c,keep⟩ := sz.profile
  simp only [List.length_cons,len] at c
  refine ⟨xs,c,by have := c.length; omega,?_⟩
  intro w hw
  apply keep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  simp only [List.mem_cons,a]
  omega

end Scholz

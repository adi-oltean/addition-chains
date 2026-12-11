import ScholzGapCopies

namespace Scholz.Dyadic

private theorem positive_output (hn : 0<n) : 0<M n := by
  exact Nat.sub_pos_of_lt (by simpa using Nat.pow_lt_pow_right (a:=2) (by decide) hn)

private theorem clog_shift (hn : 0<n) (k : Nat) : Nat.clog 2 (2^k*n)=k+Nat.clog 2 n := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w := 2^k*n
    have pos : 0<w := Nat.mul_pos (Nat.two_pow_pos _) hn
    have width : 2^(k+1)*n=w+w := by dsimp [w]; rw [Nat.pow_succ]; ring
    rw [width,Nat.clog_of_one_lt (by decide : 1<2) (show 1<w+w by omega),
      show (w+w+2-1)/2=w by omega]
    change Nat.clog 2 (2^k*n)+1=_
    omega

/-- The part of the optimal output length left after paying for the width
and the outer shift. -/
noncomputable def outputCost (n k : Nat) :=
  minLength (M (2^k*n)) - (2^k*n-1+k)

theorem outputCost_spec (hn : 0<n) (k : Nat) :
    minLength (M (2^k*n))=2^k*n-1+k+outputCost n k ∧ Nat.clog 2 n≤outputCost n k := by
  have pos := Nat.mul_pos (Nat.two_pow_pos k) hn
  obtain ⟨xs,c,len⟩ := (shortest_minLength (positive_output pos)).1
  have low := mersenne_length_lower pos c
  rw [clog_shift hn k,len] at low
  unfold outputCost
  omega

theorem outputCost_antitone (hn : 0<n) : Antitone (outputCost n) := by
  apply antitone_nat_of_succ_le
  intro k
  have pos := Nat.mul_pos (Nat.two_pow_pos k) hn
  obtain ⟨xs,c,len⟩ := (shortest_minLength (positive_output pos)).1
  obtain ⟨ys,cy,steps,_⟩ := doubleWidth pos c
  have width : 2^(k+1)*n=2*(2^k*n) := by rw [Nat.pow_succ]; ring
  have cap := (shortest_minLength (positive_output (Nat.mul_pos (by decide : 0<2) pos))).2 ys cy
  have old := (outputCost_spec hn k).1
  have next := (outputCost_spec hn (k+1)).1
  rw [width] at next
  omega

end Scholz.Dyadic

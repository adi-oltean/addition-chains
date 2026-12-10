import ScholzCarryPair

namespace Scholz

def carrySuffixWidth (r k : Nat) := 2^k*(4*2^r+15)+(2*2^r+7)

/-- After k width doublings, append the cached block of width 2m+7 to
the final doubling. The whole suffix costs k+1 beyond the width growth. -/
theorem carry_suffix_bound (r k : Nat) (hr : 3≤r) (hk : 0<k) :
    ∃ ys, Chain (M (carrySuffixWidth r k)) ys ∧ ys.length≤carrySuffixWidth r k+r+k+5 := by
  cases k with
  | zero => omega
  | succ j =>
    let b := 2*2^r+7
    let z := 4*2^r+15
    have pos : 0<b := by dsimp [b]; omega
    have width (q u : Nat) : suffixWidth u (List.replicate q 0 ++ [b])=2^(q+1)*u+b := by
      induction q generalizing u with
      | zero => simp [suffixWidth,Nat.two_mul]
      | succ q ih =>
        simp only [List.replicate_succ,List.cons_append,suffixWidth,Nat.add_zero,ih]
        rw [show 2^(q+1+1)=2^(q+1)*2 by rw [Nat.pow_succ],Nat.mul_assoc]
    have cost (q : Nat) : suffixCost (List.replicate q 0 ++ [b])=q+2 := by
      induction q with
      | zero => simp [suffixCost,show b≠0 by omega]
      | succ q ih => simp [List.replicate_succ,suffixCost,ih]; omega
    have hw : 0<z := by dsimp [z]; omega
    obtain ⟨ys,c,len⟩ := seed_bound (digits:=List.replicate j 0 ++ [b]) hw
      (power_carry_seed r hr _ rfl) (by
        intro v mem pv
        rcases List.mem_append.mp mem with old|last
        · have := List.eq_of_mem_replicate old; omega
        · have : v=b := by simpa using last
          simp [this,b])
    rw [width] at c len
    rw [cost] at len
    have cap : z≤2^(j+1)*z+b := by
      have := Nat.mul_le_mul_right z (Nat.two_pow_pos (j+1)); omega
    exact ⟨ys,c,by change ys.length≤2^(j+1)*z+b+r+(j+1)+5; dsimp [z] at *; omega⟩

/-- A row lists two operand references and the number of subsequent doublings.
The initial row consists of 1 and 2. -/
def smallStrictProgram : List Instruction := [
  ⟨⟨0,1⟩,⟨0,0⟩,3⟩, ⟨⟨0,3⟩,⟨0,0⟩,0⟩, ⟨⟨1,3⟩,⟨0,0⟩,1⟩,
  ⟨⟨0,1⟩,⟨0,0⟩,0⟩, ⟨⟨0,0⟩,⟨1,1⟩,8⟩, ⟨⟨0,8⟩,⟨0,0⟩,16⟩,
  ⟨⟨0,16⟩,⟨0,0⟩,32⟩, ⟨⟨0,32⟩,⟨0,0⟩,64⟩, ⟨⟨0,64⟩,⟨0,0⟩,128⟩,
  ⟨⟨0,128⟩,⟨0,0⟩,256⟩, ⟨⟨0,256⟩,⟨0,0⟩,512⟩, ⟨⟨0,512⟩,⟨0,0⟩,1024⟩,
  ⟨⟨0,1024⟩,⟨0,0⟩,5⟩, ⟨⟨0,5⟩,⟨11,0⟩,0⟩, ⟨⟨0,0⟩,⟨14,1⟩,0⟩,
  ⟨⟨1,0⟩,⟨0,0⟩,2050⟩, ⟨⟨0,2050⟩,⟨1,0⟩,0⟩, ⟨⟨0,0⟩,⟨17,1⟩,0⟩,
  ⟨⟨1,0⟩,⟨0,0⟩,4102⟩, ⟨⟨0,4102⟩,⟨1,0⟩,8207⟩, ⟨⟨0,8207⟩,⟨0,0⟩,16414⟩,
  ⟨⟨0,16414⟩,⟨0,0⟩,4105⟩, ⟨⟨0,4105⟩,⟨3,0⟩,32826⟩, ⟨⟨0,32826⟩,⟨1,0⟩,0⟩]

set_option exponentiation.threshold 70000 in
theorem witness_69759 : ∃ xs, Chain (M 69759) xs ∧ xs.length=69778 :=
  replay_sound ⟨1,1⟩ [] 1 (.start 1) (by decide +kernel :
    replay ⟨1,1⟩ [] 1 smallStrictProgram=some (M 69759,69778))

set_option maxHeartbeats 1000000 in
theorem shortest_69759 : Shortest 69759 21 := by
  let xs := [34880,34879,17441,17438,8719,4367,4352,2176,1088,544,272,136,68,34,17,15,9,6,3,2,1]
  refine ⟨⟨xs,checkChain_sound (by decide +kernel),rfl⟩,?_⟩
  intro ys c
  exact ((Tail.full 69759 5).earlier 3 128).lower (q:=16) c (by decide) (by decide) (by decide +native)

theorem strict_69759 (c : Chain 69759 xs) :
    ∃ ys, Chain (M 69759) ys ∧ ys.length<69759-1+xs.length := by
  obtain ⟨ys,cy,len⟩ := witness_69759
  exact ⟨ys,cy,by have := shortest_69759.2 _ c; omega⟩

end Scholz

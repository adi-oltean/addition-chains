import ScholzTightCarry.Window

open Scholz Scholz.FreeShift Scholz.FreeShift.Layout

#check three_bits_carry_window
#check layout_population_carry_growth
#check ordinary_population_carry_growth
#print axioms three_bits_carry_window
#print axioms layout_population_carry_growth
#print axioms ordinary_population_carry_growth
#print axioms carry_accounting

-- At n = 2^29 + 3 the eight-carry example in the paper is covered by the width bound.
example : (2^29+3 : Nat).log2 = 29 ∧ digitValue 1 (2^29+3) = 3 ∧
    7*3+8 ≤ (2^29+3 : Nat).log2 := by decide +kernel

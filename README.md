# Addition chains for Mersenne numbers

A chain for $2^{79}-1$ can retain blocks of widths 19, 39, and 40 in 87 additions. The shortest carry-free chain retaining those widths takes 88. The note proves this separation for an infinite family, gives a strict Scholz–Brauer inequality at $n=69{,}759$, and derives lower bounds for chains with a limited number of binary carries. [Paper (PDF)](paper/retained-blocks.pdf) · [Typst source](paper/retained-blocks.typ) · [Companion note](NOTE.md)

## Check the proofs

With `elan` and Git installed, run these commands from the repository root. The toolchain and dependency revisions are pinned. On a new machine the first build fetches dependencies and can take substantially longer than later builds.

```sh
lake build
lake env lean Audit.lean
```

The first command builds every result in the note. The second prints the axiom dependencies of the named theorems. The retained-block comparison, the nine-bit family, the graph equivalence and the three-bit optimum use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the output witness at 69,759 in its kernel. The lower bound on the input chain for that example and two finite searches in the 501,203 bound also rely on Lean’s native evaluator. [Axiom audit](Audit.lean)

To reproduce the PDF with Typst 0.14.2, run the following command from the repository root. The source uses the fonts bundled with Typst.

```sh
typst compile --ignore-system-fonts paper/retained-blocks.typ paper/retained-blocks.pdf
```

## Find a result

| Statement | Lean declaration | Source |
| --- | --- | --- |
| Carry construction and optimal carry-free cost with three retained blocks | `power_carry_seed`, `power_carry_free_lower`, `power_carry_free_attained` | [Retained blocks](ScholzCarryPair.lean) |
| Width 79 and the nine-bit family that beats the binary method on its input | `carry_seed_79`, `scholz_nine_bit_family`, `subbinary_nine_bit_family` | [Entry point](AdditionChains.lean) |
| Explicit output and strict inequality at 69,759 | `witness_69759`, `shortest_69759`, `strict_69759` | [Numerical witness](ScholzSmallStrict.lean) |
| Unequal-addition lower bound and exact three-bit cost with free shifts | `ordinary_joins`, `exact_three_bits` | [Counting additions](ScholzShiftWidth.lean) |
| Ordinary-chain and polynomial-layout equivalence, and Clift’s width-99 example | `chain_iff_layout`, `clift_99` | [Costed layouts](ScholzTightCarry.lean) |
| Exact three-bit cost with at most three expanded carries, and a five-carry lower bound at 501,203 | `three_bits_few_carries`, `ordinary_501203` | [Carry bounds](ScholzTightCarry.lean) |

The Lean dependency `ksformal` supplies Neill Clift’s Knuth–Stolarsky theorem. The note credits the constructions it builds on and distinguishes Clift’s examples from the results developed here. [Pinned upstream source](https://github.com/NeillClift/knuth-stolarsky/tree/96698ca37fde50361f8b6a0d3d070ed56fcccb8e)

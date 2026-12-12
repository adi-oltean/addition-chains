# Addition chains for Mersenne numbers

A chain for $2^{79}-1$ can retain blocks of widths 19, 39, and 40 in 87 additions. The shortest carry-free chain retaining those widths takes 88. The paper proves this separation for an infinite family. It then uses a retained block to prove strict Scholz–Brauer inequality for every $2^j(143\cdot2^k+71)$ with $k\ge187$ and $j\ge0$, and obtains arbitrarily large strict examples at every small-step count from five onward. [Paper (PDF)](paper/retained-blocks.pdf) · [Typst source](paper/retained-blocks.typ) · [Companion note](NOTE.md)

## Carry lower bounds for Mersenne addition chains

For an exponent $n$ with three set bits, write $L=\lfloor\log_2 n\rfloor$. If $k\ge1$ and $L\ge7k+8$, the minimum cost under fewer than $2^k$ expanded carries is exactly $n+L+1$. A carry-free construction attains it. For any exponent with at least three set bits under the same width hypothesis, a layout at cost $n+L$ would require at least $2^k$ expanded carries. [Second paper (PDF)](paper/carry-lower-bounds.pdf) · [Typst source](paper/carry-lower-bounds.typ) · [Lean proof](ScholzTightCarry/Window.lean)

To verify the second paper from the repository root, run:

```sh
lake build +ScholzTightCarry.Window
lake env lean paper/CarryAudit.lean
```

## Check the proofs

With `elan` and Git installed, run these commands from the repository root. The toolchain and dependency revisions are pinned. On a new machine the first build fetches dependencies and can take substantially longer than later builds.

```sh
lake build
lake env lean Audit.lean
```

The first command builds the proofs for the paper and the companion note. The second prints the axiom dependencies of the named theorems. The retained-block comparison, both infinite strictness theorems, the nine-bit family, the graph equivalence and the three-bit optimum use only `propext`, `Classical.choice` and `Quot.sound`. Lean checks the output witness at 69,759 in its kernel. The input lower bound for that example, the 21-step exclusion at width 16 and two finite searches in the 501,203 bound also rely on Lean’s native evaluator. [Axiom audit](Audit.lean)

To reproduce the PDF with Typst 0.14.2, run the following command from the repository root. The source uses the fonts bundled with Typst.

```sh
typst compile --ignore-system-fonts paper/retained-blocks.typ paper/retained-blocks.pdf
```

## Find a result

| Statement | Lean declaration | Source |
| --- | --- | --- |
| Carry construction and optimal carry-free cost with three retained blocks | `power_carry_seed`, `power_carry_free_lower`, `power_carry_free_attained` | [Retained blocks](ScholzCarryPair.lean) |
| Width 79 and the nine-bit family that beats the binary method on its input | `carry_seed_79`, `scholz_nine_bit_family`, `subbinary_nine_bit_family` | [Entry point](AdditionChains.lean) |
| Exact input lengths and strict inequality for the family with coefficients 143 and 71 | `length_143_71`, `strict_143_71` | [Strict family](ScholzPrimeGap.lean) |
| Arbitrarily large odd strict examples at every small-step count of at least five, including all their dyadic multiples | `strict_at_each_small_step` | [Separated copies and induction](ScholzPrimeGap.lean) |
| Strict saving on both the input binary method and the output allowance at every such count | `strict_subbinary_examples` | [Combined theorem](AdditionChains.lean) |
| Exact carry-free costs of retaining width 17, width 25, or both at every width $32\cdot2^k$ | `single_block_minimum`, `carry_free_minimum` | [One or two retained blocks](ScholzPowerCache.lean) |
| Exact 22-step minimum at width 16 retaining widths 9 and 13, with arbitrary shifts and carries | `shifted_minimum_16` | [Witness and finite exclusion](ScholzSeed16.lean) |
| Explicit output and strict inequality at 69,759 | `witness_69759`, `shortest_69759`, `strict_69759` | [Numerical witness](ScholzSmallStrict.lean) |
| Unequal-addition lower bound and exact three-bit cost with free shifts | `ordinary_joins`, `exact_three_bits` | [Counting additions](ScholzShiftWidth.lean) |
| Ordinary-chain and polynomial-layout equivalence, and Clift’s width-99 example | `chain_iff_layout`, `clift_99` | [Costed layouts](ScholzTightCarry.lean) |
| Exact three-bit cost with at most three expanded carries, and a five-carry lower bound at 501,203 | `three_bits_few_carries`, `ordinary_501203` | [Carry bounds](ScholzTightCarry.lean) |

The Lean dependency `ksformal` supplies Neill Clift’s 2026 proof of the Knuth–Stolarsky theorem. The note credits the constructions it builds on and distinguishes Clift’s examples from the results developed here. [Pinned upstream source](https://github.com/NeillClift/knuth-stolarsky/tree/96698ca37fde50361f8b6a0d3d070ed56fcccb8e)

# Carry savings and carry bounds for Mersenne addition chains

Write $M(n)=2^n-1$. An addition chain starts at 1 and obtains each new entry by adding two earlier entries, which may coincide. Its length counts additions. Write $\ell(n)$ for the least length of a chain ending at $n$. For a given exponent $n$, the Scholz–Brauer inequality is $\ell(M(n))\le n-1+\ell(n)$.

## Retaining three binary blocks

Suppose later steps need copies of three particular blocks. A chain *retains width* $w$ if one of its entries is $2^s M(w)$ for some $s\ge0$. A carry-free chain permits doublings and otherwise joins two entries whose sets of 1-bits are disjoint. Every doubling and every join costs one step in this section.

Let $m=2^r$, $r\ge3$, and $z=4m+15$. There is a chain for $M(z)$ of length **at most $z+r+4$** retaining widths $m+3$, $2m+7$ and $2m+8$. The **minimum carry-free length is $z+r+5$** with the same retention requirement. This builds on Clift’s use of intermediate Mersenne blocks in his 47-bit example. The exact minimum here is for the specified class of carry-free chains. [Lean proofs](ScholzCarryPair.lean) · [Clift’s note, p. 2](https://www.additionchains.com/ExactScholzBrauer.pdf#page=2)

The exponent $z=2^{r+2}+15$ has five set bits. The ordinary Scholz–Brauer inequality was already known for all exponents with at most five set bits. The theorem here compares the costs of constructing and retaining the specified intermediate blocks. [Bahig’s account of the five-bit result, p. 277](https://nntdm.net/papers/nntdm-28/NNTDM-28-2-276-280.pdf#page=2)

### The 87-step construction at width 79

Take $m=16$ and $r=4$. Start with the chain $1,2,3,6,12,24,27,51,102,153,255$. Eight doublings of 255 and one addition of 255 give $M(16)$ in 19 steps. The entries 2 and 27 are still available.

1. Double $M(16)$ five times. Add 27 to obtain $q=2^{21}-5$, then add 2 to obtain $p=2^{21}-3$.
2. Add $p+q$ to obtain $8M(19)$. Double that value 18 times and add $p$, obtaining $e=2^{40}-3$.
3. Add 2 to $e$ to obtain $M(40)$. Add $e$ again to obtain $4M(39)$. Double this value 38 times and add $M(40)$. The result is $2^{40}M(39)+M(40)=M(79)$.

This costs $19+7+20+41=87$ steps. The entries $8M(19)$, $4M(39)$ and $M(40)$ are the retained blocks. In a carry-free chain, the binary weights of entries yield an addition chain of widths after redundant values are removed. Reaching width 19 needs at least six width additions. Reaching 39 from 19 needs at least two, since a single addition can at most double the largest width. Widths 40 and 79 each require another addition. The carry-free chain therefore needs at least ten joins, together with at least 78 doublings to span 79 bit positions. A construction attains all 88 steps. The same argument at widths $m+3,2m+7,2m+8,z$ gives the family comparison. [Width profile](ScholzDigits.lean) · [Lower bound and attainment](ScholzCarryPair.lean)

## A nine-bit family and a strict instance

For $r\ge6$, put $n=34\cdot2^r+127$. The disjoint expression $2^{r+5}+2^{r+1}+127$ shows that $n$ has nine set bits. The carry construction, followed by a suffix that reuses its retained block, yields $\ell(M(n))\le n+r+8$. Clift’s 2026 formal proof of the Knuth–Stolarsky bound gives $\ell(n)\ge (r+5)+\lceil\log_2 9\rceil=r+9$. Together these prove the Scholz–Brauer inequality for this family. [Carry suffix](ScholzSmallStrict.lean) · [Application of the population bound](ScholzPopulation.lean) · [Clift’s proof](https://www.additionchains.com/KnuthStolarsky.html)

The binary method for the input takes $r+13$ additions. The 11-step chain `1, 2, 3, 4, 7, 14, 17, 31, 34, 62, 124, 127` retains 34 and 127. Interleave $r$ doublings of 34 in increasing order, then add 127. The resulting chain takes at most $r+12$ steps, saving at least one addition over the binary method for each exponent in the family. [Lean family statements](AdditionChains.lean)

At $r=11$ the input is 69,759. An explicit input chain and a finite exclusion prove $\ell(69{,}759)=21$. A compressed output witness certifies

$$\ell(2^{69759}-1)\le69{,}778<69{,}779=69{,}759-1+\ell(69{,}759).$$

The numerical claim about the output is an upper bound. Clift previously exhibited strict inequalities. The family theorem above asserts the weak inequality throughout the family. [Strict witness](ScholzSmallStrict.lean) · [Clift’s earlier strict example](https://www.additionchains.com/ExactScholz2.html)

## Strict inequality throughout an infinite family

For $k\ge187$ and $j\ge0$, let $n=2^j(143\cdot2^k+71)$. Its input length is exactly $j+k+12$. Reusing the 71-bit block from the width-143 construction gives $\ell(M(n))\le n-1+j+k+11$, at least one addition below the allowance. A sufficiently separated copy of an exponent preserves that saving and raises its small-step count $\ell(n)-\lfloor\log_2 n\rfloor$ by one. Iterating gives arbitrarily large odd strict examples at every count from five onward. The saving holds at every dyadic multiple of each example. [Family and induction](ScholzPrimeGap.lean) · [Separated-copy bounds](ScholzGapCopies.lean)

At width 16, the shortest ordinary chain retaining shifted copies of $M(9)$ and $M(13)$ takes 22 additions. A native finite check excludes all 32 pairs of allowed shifts at length at most 21. An explicit kernel-checked chain attains 22 with both blocks unshifted. [Certificate](ScholzSeed16.lean)

For $n=32\cdot2^k$ with $k\ge0$, the minimum carry-free length for $M(n)$ is $n+k+5$ when width 17 is required, $n+k+6$ when width 25 is required, and $n+k+7$ when both are required. The lower bounds allow independent shifts, and all three upper bounds retain the required blocks unshifted. At width 32 these costs are 37, 38 and 39 additions. [Exact minima](ScholzPowerCache.lean)

## What changes when shifts have a cost?

A shift-and-add graph starts at 1. A gate adds two earlier values, either of which may first be shifted left. With shifts free, the exact gate count for $M(n)$ is $\lfloor\log_2 n\rfloor+2$ whenever $n$ has exactly three set bits. In an ordinary chain for $M(n)$, the same expression is a lower bound on the number of unequal-operand additions whenever $n$ has at least three set bits. [Free-shift and ordinary-chain theorems](ScholzShiftWidth.lean)

For ordinary length, each row of a layout pays for the greatest shift it supplies, so its intermediate doublings can be reused. The formal equivalence works in both directions for any length budget. One illustration is Clift’s chain $1,2,3,6,12,24,48,51,99$. The identity $M(a+b)=2^b M(a)+M(b)$ lifts it to a chain with 98 doublings and eight joins, giving $\ell(M(99))\le106$. [Layout equivalence and the 99 example](ScholzTightCarry.lean) · [Clift’s explanation](https://www.additionchains.com/ScholzBrauer.html)

Expand a layout into a polynomial $P$ with nonnegative coefficients. Evaluating at 2 gives its integer output. Evaluating at 1 counts powers of two before binary normalization, including repetitions. When the output is $M(n)$, the final binary expansion has $n$ ones. Each unit carry merges two equal powers into one, so the number of expanded unit carries is $P(1)-n$. A reused gate can contribute several such carries. [Carry identity](ScholzPathCount.lean) · [Accounting for reuse](ScholzTightCarry.lean)

For every $n\ge512$ with exactly three set bits, the minimum ordinary layout cost among layouts with **at most three expanded unit carries** is $n+\lfloor\log_2 n\rfloor+1$. A zero-carry construction attains it. At $n=501{,}203$, a layout costing at most 501,224 must have $P(1)\ge501{,}208$ and therefore at least five expanded unit carries. [Cost theorems](ScholzTightCarry.lean)

The proof development and preparation of this draft used Codex. The axiom audit distinguishes kernel-checked witnesses from finite lower-bound checks evaluated natively. [Verification instructions](README.md) · [Axiom audit](Audit.lean)

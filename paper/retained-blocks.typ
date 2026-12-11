#let byline = "Adi Oltean with Codex/Astra"
#set document(title: "Retaining three blocks in Mersenne addition chains", author: byline, date: datetime(year: 2026, month: 12, day: 10))
#set page(paper: "a4", margin: (x: 28mm, top: 23mm, bottom: 24mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.5pt, lang: "en")
#set par(justify: true, leading: 0.65em)
#set heading(numbering: none)
#show link: set text(fill: rgb("#244d68"))
#let repo = "https://github.com/adi-oltean/addition-chains"
#let rev = "v0.3.0"
#let src(file, label) = link(repo + "/blob/" + rev + "/" + file, label)
#align(center)[
  #text(size: 21pt, weight: "bold")[Retaining three blocks in\ Mersenne addition chains]
  #v(4pt)
  #byline · 10 December 2026
]
#v(4pt)

*Abstract.* A chain for $2^79-1$ can retain shifted copies of the blocks of widths 19, 39 and 40 in 87 additions. Every carry-free chain retaining those widths takes at least 88, and 88 is attainable. We prove this separation for an infinite family. Reusing a retained block gives strict Scholz–Brauer inequality at 69,759 and for every exponent $2^j(143 dot 2^k+71)$ with $k>=187$. Copying sufficiently separated blocks gives arbitrarily large strict examples at each small-step count $s>=5$. Lean checks the constructions and lower bounds.

= 1. The example at width 79

Write $M(w)=2^w-1$. An addition chain starts at 1. Each new entry exceeds its predecessor and is a sum of two earlier entries, which may coincide. Write $ell(v)$ for the least number of additions needed to reach $v$. A chain _retains width_ $w$ if it contains $2^s M(w)$ for some integer $s>=0$. A _carry-free_ chain permits doublings and sums of operands whose sets of 1-bits are disjoint. Each costs one addition.

Start with $1,2,3,6,12,24,27,51,102,153,255$. Double 255 eight times and add 255. This reaches $M(16)$ in 19 additions, with 2 and 27 available. The following table gives the rest of the chain. The counts include the doublings.

#table(columns: (1fr,auto), align: (left,right), stroke: none, inset: (x: 4pt,y: 3pt),
 table.header([*Operations*],[*Steps*]), table.hline(stroke: 0.6pt),
 [Double $M(16)$ five times. Add 27 to get $q=2^21-5$, then add 2 to get $p=2^21-3$.],[7],
 [Form $p+q=8M(19)$. Double 18 times and add $p$ to get $e=2^40-3$.],[20],
 [Add 2 to $e$ to get $M(40)$. Add $e$ again to get $4M(39)$. Double 38 times and add $M(40)$ to get $M(79)$.],[41],
 table.hline(stroke: 0.4pt))
Thus $19+7+20+41=87$ suffices. The entries $8M(19), 4M(39), M(40)$ witness retention. Clift used the same three shifts at width 47 for blocks of widths 11, 23 and 24 #link("https://www.additionchains.com/ExactScholzBrauer.pdf#page=2")[[1, p. 2]]. These examples correspond to $r=4$ and $r=3$ in the theorem below.

#pagebreak()
= 2. A construction for every parameter

*Theorem.* Let $r>=3$ be an integer, put $m=2^r$, and set
$ a=m+3, quad b=2m+7, quad y=2m+8, quad z=4m+15. $
There exists an addition chain for $M(z)$ of length at most $z+r+4$ retaining widths $a,b,y$. Among carry-free chains satisfying the same retention condition the minimum length is exactly $z+r+5$.

*Construction.* First build $M(m)$ in $m+r-1$ steps while retaining 2 and 27. At $r=3$, the ten-step prefix on page 1 ends at $M(8)=255$. For the induction step, double $M(m)$ exactly $m$ times and add the saved $M(m)$. The result is $M(2m)$, and the length increases by $m+1$, as required.

Put $x=m+5=a+2$. Double $M(m)$ five times and use the old entries 27 and 2 in two consecutive additions to obtain
$ q=32M(m)+27=2^x-5, quad p=q+2=2^x-3. $
The identity $p+q=2^(x+1)-8=8M(a)$ supplies the first retained block. Double it $a-1$ times, yielding $2^x M(a)$. Adding $p$ now gives
$ e=2^x M(a)+p=2^(x+a)-3=2^y-3. $
Two additions produce the other retained blocks. First form $e+2=M(y)$, then $e+M(y)=2^(y+1)-4=4M(b)$, since $b=y-1$. Finally double $4M(b)$ exactly $y-2$ times and add $M(y)$. The result is $2^y M(b)+M(y)=M(z)$ since $z=b+y$.

After $M(m)$ the construction uses seven steps to obtain $p$, two runs of $a-1$ and $y-2$ doublings, and five other additions. Its total is
$ (m+r-1)+7+(a-1)+(y-2)+5=z+r+4. $
This proves the upper bound when carries are allowed. The retained entries occur in the explicit forms $8M(a),4M(b),M(y)$.

The exponent $z=2^(r+2)+15$ has five set bits. The ordinary Scholz–Brauer inequality for exponents of this weight was already known #link("https://nntdm.net/papers/nntdm-28/NNTDM-28-2-276-280.pdf#page=2")[[2, p. 277]]. Here the intermediate blocks are prescribed, and the comparison on the next page is sharp under that prescription.

#pagebreak()
= 3. The carry-free minimum

Write $nu(v)$ for the number of 1-bits in $v$. Suppose a carry-free construction uses $d$ doublings and $j$ other additions. No entry can have a bit in position greater than $d$, counting from zero. A doubling shifts the highest possible bit one place and a disjoint sum takes the union of the two supports. The top bit of $M(z)$ is in position $z-1$, so $d>=z-1$.

Next take the distinct weights of the entries, discard weights above $z$, and sort the rest. They form an addition chain ending at $z$ with at most $j$ steps. Indeed, a weight first appearing after the initial 1 cannot come from doubling. At a disjoint sum its weight is the sum of two positive, strictly smaller weights, both still present after sorting. This weight chain contains $a,b,y,z$ because shifting a block preserves its weight.

Getting to $a=2^r+3$ takes at least $r+2$ steps. Indeed, the Knuth–Stolarsky bound $ell(v)>=floor(log_2 v)+ceil(log_2 nu(v))$ applies with $floor(log_2 a)=r$ and $nu(a)=3$ #link("https://www.additionchains.com/KnuthStolarsky.html")[[3]]. The Lean proof uses an elementary odd-entry growth bound instead. From $a$ to $b=2a+1$ takes at least two more steps since the maximum can at most double at one step. There is a further step to $y=b+1$ and another to $z=b+y$. Hence $j>=r+6$ and
$ d+j >= (z-1)+(r+6)=z+r+5. $

*Attainment.* Take the width chain $1,2,3,4,8,dots,m$, retaining 3. Append $a=m+3$, $2a$, $b=2a+1$, $y=b+1$, and $z=y+b$. This gives $r+6$ width additions, each of the form $t+w$ with $t$ the current width and $w$ an earlier or current width. Lift each such addition by doubling $M(t)$ exactly $w$ times and adding the saved $M(w)$. The supports are disjoint, and the endpoint is $M(t+w)$. The doublings telescope to $z-1$ because each increment in width is $w$. The three requested blocks all occur unshifted. This completes the proof.

The theorem permits a different shift for each retained block, both in the unrestricted construction and in the carry-free lower bound. It determines the carry-free minimum. The unrestricted result is an upper bound.

#pagebreak()
= 4. A strict inequality at 69,759

Apply the construction at width $z$ and keep $4M(b)$. Twice double the _width_ by using $M(2w)=2^w M(w)+M(w)$. This reaches width $t=4z$ with $t-z$ doublings and two joins. Next double $M(t)$ exactly $b+2$ times and add $4M(b)$ to obtain $4M(t+b)$. Double this $t-2$ times and add $M(t)$. The final width is
$ n=2t+b=8z+b=34 dot 2^r+127. $
The last insertion costs $t+b$ doublings and two joins. All steps after width $z$ therefore cost $n-z+4$, proving $ell(M(n))<=n+r+8$.

For $r>=6$, the expression $n=2^(r+5)+2^(r+1)+127$ has nine set bits. The Knuth–Stolarsky bound gives $ell(n)>=r+5+ceil(log_2 9)=r+9$. Thus this construction meets the Scholz–Brauer bound $n-1+ell(n)$ throughout the nine-bit family.

At $r=11$, the construction gives $ell(M(69759))<=69778$. Here $ell(69759)=21$. An input chain of length 21 is
#align(center)[$1,2,3,6,9,15,17,34,68,136,272,544,1088,2176,$\
$4352,4367,8719,17438,17441,34879,34880,69759.$]
Sixteen additions reach at most $2^16<69759$. For each length from 17 through 20, the checker enumerates possible prefixes and tests a necessary condition on the remaining additions. Its completeness lemma shows that every chain of the specified length would pass. Native evaluation excludes all four lengths. This gives the strict inequality
$ ell(M(69759)) <= 69778 < 69779 = 69759-1+ell(69759). $
Clift previously gave strict instances [1]. The output certificate here establishes an upper bound on the minimum length.

#pagebreak()
= 5. Strict inequality on an infinite family

*Theorem.* For integers $k>=187$ and $j>=0$, let $v=143 dot 2^k+71$ and $n=2^j v$. Then
$ ell(n)=j+k+12, quad ell(M(n)) <= n-1+j+k+11. $
The binary method uses $j+k+15$ additions on the input because 143 has five set bits, 71 has four, and the leading bit of $n$ is in position $j+k+7$.

*The output construction.* Use §2 at $r=5$. It reaches $M(143)$ in 152 additions with $4M(71)$ available. Double the width $k-1$ times, then apply the final insertion from §4 at width $2^(k-1) dot 143$ with $b=71$. These steps add $v-143+k+1$ to the length, giving $v+k+10$ in total. Each further width doubling from $w$ to $2w$ costs $w+1$, so $j$ such doublings give the asserted upper bound at $n$.

*Why the input costs exactly this much.* The 11-step chain
$ 1,2,3,4,8,16,32,35,70,71,142,143 $
retains 71. Double 143 a total of $k$ times, add 71, then double $j$ times. This gives the upper bound $j+k+12$.

For the lower bound put $h=j+k$. We use the #src("ScholzPrimeGap.lean")[prime-block deletion lemma]. For a chain of length $L<=h+11$ at $n$, deleting the separated low block yields a chain at $2^h dot 143$. Either deletion saves at least two steps, or it saves at least one and leaves a copy $2^i dot 71$ with $i<=j$. The lemma follows by representing the chain as shifted sums and projecting onto the high block. The low block has value $2^j dot 71$. In any factorization of this value, the odd prime 71 occurs on just one side. The #src("ScholzGapFilter.lean")[projection] bounds the number of unequal additions by 12 and uses a borrow span of four bit positions. Its sufficient separation is $12(11+4)+floor(log_2 71)+1=187$. Its #src("ScholzPrimeProjection.lean")[factor argument] uses transposition of addition programs in the sense of Olivos [5].

In the first case the projected chain has length at most $h+9$. The Knuth–Stolarsky bound at $2^h dot 143$ gives at least $h+10$. In the second case, reaching $2^i dot 71$ costs at least $i+9$ by the #src("ScholzIntervalInput.lean")[checked input bound]. From there the chain needs at least $h-i+2$ more steps because $2 dot 71<143$ and each addition at most doubles its maximum. Hence even the projected chain needs $h+11$ steps, contradicting the saving. This establishes the exact input length.

#pagebreak()
= 6. Strict examples at every small-step count from five onward

Write $s(n)=ell(n)-floor(log_2 n)$. For every integer $r>=0$ there are arbitrarily large odd $u$ with $nu(u)=9 dot 2^r$ and $s(u)=5+r$. Every multiple $2^j u$, $j>=0$, has that same small-step count and satisfies strict Scholz–Brauer inequality. #src("ScholzPrimeGap.lean")[Lean theorem and induction.]

For $r=0$, take $u=143 dot 2^k+71$ from §5 and increase $k$ as needed. For the induction step, form $v=2^t u+u$ with the two copies far enough apart. The number of set bits doubles, and $floor(log_2 v)=t+floor(log_2 u)$.

To count input additions, write $ell_("st")(u)$ for the eventual value of $ell(2^j u)-j$, as in Altman's stable length [4]. The induction hypothesis makes this difference constant for every $j$. The #src("ScholzGapCopies.lean")[separated-copy lemma] then gives
$ ell(2^j v)=ell(2^j u)+t+1 $
for every $j$ once $t$ exceeds a computable bound depending only on $u$. Saving $2^j u$, doubling it $t$ times, and adding the saved value attains this cost. Projecting away the separated low copy gives the matching lower bound. Thus $s(2^j v)=s(2^j u)+1$.

For the output, set $a=2^j u$ and $b=2^j v=(2^t+1)a$. Starting at $M(a)$, double the width $t$ times and append the saved $a$-bit block. The width increments telescope to $b-a$ doublings and there are $t+1$ joins. Consequently
$ ell(M(b)) <= ell(M(a))+(b-a)+(t+1). $
The allowance $b-1+ell(b)$ grows by exactly this amount relative to the allowance at $a$. The strict saving at $a$ therefore persists at $b$, completing the induction.

The #src("AdditionChains.lean")[combined theorem] also shows that all these inputs beat the binary method. Its excess over $floor(log_2 n)$ is $nu(n)-1=9 dot 2^r-1$, which exceeds $5+r$ at every $r>=0$.

#pagebreak()
= 7. The cost of retaining one or two blocks

*Unrestricted minimum at width 16.* For $M(16)=65535$, retaining widths 9 and 13 takes at least *22 additions*, even with arbitrary shifts and carries. Both blocks occur unshifted in this 22-step chain.
#align(center)[$1,2,3,6,12,15,30,60,120,240,255,510,511,$\
$1022,2044,4088,8176,8191,16382,32764,65528,65534,65535.$]
The retained values are $511=M(9)$ and $8191=M(13)$.

The endpoint allows shifts 0 through 7 for $M(9)$ and 0 through 3 for $M(13)$. For each of the 32 pairs, sort the retained values and split the chain into three segments ending at these values and at $M(16)$. The checker tries segment lengths totaling at most 21, retains earlier entries across segments, and prunes sums too small to reach the next endpoint. The completeness lemma covers every candidate. Native evaluation excludes all 32 pairs. #src("ScholzSeed16.lean")[Lean certificate.]

The input chain $1,2,4,8,9,13,16$ contains both widths. Its lifting allowance, $16-1+6=21$, falls one short of the minimum with both blocks retained.

*Carry-free minima at power-of-two widths.* Let $n=32 dot 2^k$, $k>=0$. Each row gives the minimum length of a carry-free chain ending at $M(n)$ that retains the listed widths. The shifts may be chosen independently.

#table(columns: (1.35fr, 1fr, 1fr), align: (left,center,center), stroke: none, inset: (x: 4pt, y: 3pt),
 table.header([*Required widths*],[*At $n=32$*],[*At $n=32 dot 2^k$*]), table.hline(stroke: 0.6pt),
 [17],[37],[$n+k+5$], [25],[38],[$n+k+6$], [17 and 25],[39],[$n+k+7$], table.hline(stroke: 0.4pt))
The width-32 witnesses retain the required blocks unshifted. From $M(n)$, double $n$ times and add the saved $M(n)$ to reach $M(2n)$ in $n+1$ more steps. This gives all three upper bounds. Counting doublings and the additions needed to reach each required binary weight gives the individual lower bounds. For the joint bound, saving one step would force a unique sequence of weights at the doubled width. Tracking individual bits through its sums rules out retaining both blocks. #src("ScholzPowerCache.lean")[Witnesses and lower bounds.]

*Verification.* The carry-free minima and infinite strictness theorems use only standard Lean axioms. The input exclusion at 69,759 and the 21-step exclusion at width 16 use native evaluation. The kernel checks the explicit output witnesses. See the #src("README.md")[build commands] and #src("Audit.lean")[axiom audit]. The proof development and manuscript preparation used Codex.

*References*

[1] Neill Clift. #link("https://www.additionchains.com/ExactScholzBrauer.pdf")[A Short Note on Exact Equality for the Scholz–Brauer Conjecture]. 2024.

[2] Hatem M. Bahig. #link("https://doi.org/10.7546/nntdm.2022.28.2.276-280")[A note on the Aiello–Subbarao conjecture on addition chains]. _Notes on Number Theory and Discrete Mathematics_ 28(2), 276–280, 2022.

[3] Neill Clift. #link("https://www.additionchains.com/KnuthStolarsky.html")[The Knuth–Stolarsky Conjecture]. Statement and formal proof, 2026.

[4] Harry Altman. #link("https://arxiv.org/abs/1409.1627")[Internal structure of addition chains: well-ordering]. _Theoretical Computer Science_ 721, 54–69, 2018.

[5] Jorge Olivos. #link("https://doi.org/10.1016/0196-6774(81)90003-1")[On vectorial addition chains]. _Journal of Algorithms_ 2, 13–21, 1981.

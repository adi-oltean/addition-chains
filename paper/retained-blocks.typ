#let byline = "Adi Oltean with Codex and Astra"
#set document(title: "Retaining three blocks in Mersenne addition chains", author: byline, date: datetime(year: 2026, month: 12, day: 10))
#set page(paper: "a4", margin: (x: 28mm, top: 23mm, bottom: 24mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11.5pt, lang: "en")
#set par(justify: true, leading: 0.65em)
#set heading(numbering: none)
#show link: set text(fill: rgb("#244d68"))
#let repo = "https://github.com/adi-oltean/addition-chains"
#let rev = "cf7344de7f9e7733da765144532c20b7f72cdfd4"
#let src(file, label) = link(repo + "/blob/" + rev + "/" + file, label)
#align(center)[
  #text(size: 21pt, weight: "bold")[Retaining three blocks in\ Mersenne addition chains]
  #v(4pt)
  #byline · 10 December 2026
]
#v(4pt)

*Abstract.* A chain for $2^79-1$ can retain shifted copies of the blocks of widths 19, 39 and 40 in 87 additions. Every carry-free chain retaining those widths takes at least 88, and 88 is attainable. We prove this separation for an infinite family and use one retained block to obtain a strict Scholz–Brauer inequality at exponent 69,759. The constructions, lower bounds and numerical certificate have Lean formalizations.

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

*Verification.* The #src("ScholzCarryPair.lean")[retained-block proofs] use only standard Lean axioms. The #src("ScholzSmallStrict.lean")[numerical certificate] includes a second output witness replayed by the kernel. The finite input-length exclusion uses native evaluation. The #src("README.md")[build instructions] and #src("Audit.lean")[axiom audit] correspond to proof revision #raw("cf7344d"). The proof development and manuscript preparation used Codex.

*References*

[1] Neill Clift. #link("https://www.additionchains.com/ExactScholzBrauer.pdf")[A Short Note on Exact Equality for the Scholz–Brauer Conjecture]. 2024.

[2] Hatem M. Bahig. #link("https://doi.org/10.7546/nntdm.2022.28.2.276-280")[A note on the Aiello–Subbarao conjecture on addition chains]. _Notes on Number Theory and Discrete Mathematics_ 28(2), 276–280, 2022.

[3] Neill Clift. #link("https://www.additionchains.com/KnuthStolarsky.html")[The Knuth–Stolarsky Conjecture]. Statement and formal proof.

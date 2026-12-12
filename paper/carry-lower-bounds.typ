#let byline = "Adi Oltean with Codex/Astra"
#set document(title: "Carry lower bounds for Mersenne addition chains", author: byline, date: datetime(year: 2026, month: 12, day: 12))
#set page(paper: "a4", margin: (x: 25mm, top: 22mm, bottom: 21mm), numbering: "1")
#set text(font: "Libertinus Serif", size: 11pt, lang: "en")
#set par(justify: true, leading: 0.64em)
#set heading(numbering: none)
#show link: set text(fill: rgb("#244d68"))
#align(center)[#text(size: 22pt, weight: "bold")[Carry lower bounds for Mersenne addition chains]]
#align(center)[#byline · 12 December 2026]
#v(3pt)

*Abstract.* Let $M(n)=2^n-1$, let $L=floor(log_2 n)$, and suppose exactly three bits of $n$ are set. For each integer $k>=1$ with $L>=7k+8$, the minimum ordinary cost of a shift-and-add layout for $M(n)$ using fewer than $2^k$ expanded binary carries is exactly $n+L+1$. A carry-free construction attains this cost. The lower bound follows from a more general obstruction: for every exponent with at least three set bits, reaching the population lower bound $n+L$ requires at least $2^k$ expanded carries under the same width hypothesis. Expansion counts a carry in a reused intermediate value with its multiplicity at the output.

= The two bounds

An addition chain starts at 1. Each subsequent entry is the sum of two earlier entries, and its length is the number of additions. Write $nu(a)$ for the number of ones in the binary expansion of $a$. To account for reuse, record the operands and collect successive doublings into shifts. A _layout_ starts with $P_0=1$ and forms each new row by a join
$ P_i = X^s P_a + X^t P_b, quad a,b<i. $
All polynomials have nonnegative integer coefficients. Row $v$ pays a capacity $c_v$ sufficient for every shift read from it. A layout ending at row $j$ costs $j+sum_(v<j)c_v$ ordinary additions: each join costs one and each row's doublings are shared. With $P=P_j$ and $P(2)=M(n)$, define its _expanded carry count_ by $C=P(1)-n$. The paid layout model represents ordinary chains within the same length budget [1].

*Theorem 1 (attained three-bit optimum).* Suppose $nu(n)=3$, $k>=1$, and $L>=7k+8$. Among valid layouts for $M(n)$ with $C<2^k$, the minimum cost is $n+L+1$. A layout with $C=0$ attains the minimum.

*Theorem 2 (carry lower bound).* Suppose $nu(n)>=3$, $k>=1$, and $L>=7k+8$. Every valid layout for $M(n)$ of cost at most $n+L$ satisfies $C>=2^k$. In particular both theorems hold when $L>=20k+16$.

The population inequality for a target $m$ gives length at least $floor(log_2 m)+ceil(log_2 nu(m))$ [2]. Applied to $M(n)$ it gives $n-1+ceil(log_2 n)=n+L$ under these hypotheses. For a three-bit exponent the unrestricted minimum consequently has just two possible values, $n+L$ and $n+L+1$. Theorem 2 specifies what attaining the smaller value would require. Its attainment at a given width remains a separate question. For an ordinary chain trace at that budget, the formal result supplies an expansion of its output with the stated bound. The universal statement applies to each specified valid layout.

For example, $n=2^29+3$ has three set bits and $L=29$. Taking $k=3$, the minimum with at most seven expanded carries is $n+30=536870945$. A computation at $n+29$ would need eight or more. The earlier four-carry result applies down to $L=9$ [1]. In general, taking $k=floor((L-8)/7)$ gives a bound on carries directly in terms of the width whenever $L>=15$.

#pagebreak()
= Counting carries under reuse

A term $X^i$ represents one copy of $2^i$. A unit carry replaces two such terms by a single $X^(i+1)$. Each replacement reduces the number of terms by one and preserves the value at 2. Binary normalization of $P$ ends with $1+X+…+X^(n-1)$, so exactly $P(1)-n$ replacements occur. Doublings encoded as shifts preserve term count.

There is an equivalent count on the graph. The local carry count of a join with shifted integer operands $u,v$ is $nu(u)+nu(v)-nu(u+v)$, including propagation through consecutive columns [3]. Let $m_i$ be the number of directed paths from row $i$ to the output, with two edges when a join reads the same row twice. Substitution of the joins into the output shows that the expanded count is the sum of the local join counts weighted by $m_i$ [1]. For example, in $1,2,3,6,9,18,27,54,63$, take $9=6+3$, $27=18+9$ and $63=54+9$. Forming 9 produces two local carries. Its row occurs three times after expanding the output, once directly and twice through 27. The output polynomial is $(1+X+X^2)(1+X)^2$, of mass 12, giving $12-6=6$ expanded carries. All the other joins have local count zero.

*Proof of Theorem 1.* The binary method computes the three-bit exponent $n$ in $L$ doublings and two additions of 1. This is a star chain: a step from $a$ to $a+b$ uses a saved $b$. Lifting it by $M(a+b)=2^b M(a)+M(b)$ costs $b$ doublings and one join, with disjoint binary supports. Over the chain the increments sum to $n-1$. Its lifted layout therefore costs $n-1+(L+2)=n+L+1$ and has no expanded carries. A layout saving even one addition would have cost at most $n+L$, so Theorem 2 would force $C>=2^k$. #h(1fr) $square$

= Proof of the carry lower bound

Write $J$ for the joins and $D$ for the sum of the shift capacities. Each path uses at most $D$ shifts, so $deg P<=D$. Two earlier bounds for this graph model will be used [1]. First, forming $M(n)$ when $nu(n)>=3$ takes at least $L+2$ joins even if shifts are free. Second, if every input-to-output path encounters at most $t$ joins that use the same parent row twice, then
$ P(1) <= (13/8)^J (16/13)^t. $
The latter estimate counts paths; two shifted reads of the same row give distinct incoming edges. These inequalities hold for every valid layout.

Suppose that $J+D<=n+L$ and $C<K=2^k$. Then $D<=n-2$, so the coefficient in column $n-1$ is missing. We also have $deg P>=n-(k+2)$. Indeed, if all terms were confined to degrees at most $d=n-(k+2)$, their number would be at least $d+2^(k+2)-1$. To see this, normalize all columns below $d$; the low $d$ bits each require one term and the remaining value requires $2^(k+2)-1$ copies of $2^d$. This bound already exceeds $n+K-1$. Consequently $J<=L+k+2$.

#pagebreak()
*Many repeated parents.* Put $s=k+2$ and $t=4k+2$. Since $13/8<(16/13)^3$ and $L>=3s+t=7k+8$, we have
$ (13/8)^(L+s) (16/13)^t < (13/8)^L (16/13)^L = 2^L. $
But $P(1)>=n>=2^L$. The path-count estimate gives a path containing more than $4k+2$ repeated-parent joins.

*Large shifts at a reused row.* Cut the graph at a row to write $P=A B+E$. Here $A$ expands the input paths to the row, $B$ expands the suffix paths to the output, and $E$ accounts for bypassing paths. Suppose $A(1),B(1)>=K$. Both factors then have coefficients at most one. For example a duplicated coefficient of $A$ causes at least one carry in each of its $B(1)$ shifted copies; normalization of the other summands cannot recover the lost mass. The argument is symmetric in $A$ and $B$.

If this row paid capacity greater than $K$, each bypass path would have degree at most $D-(K+1)<=n-K-3$. The top $K+1$ columns starting at $n-2$ therefore come from $A B$ alone. At distance $h$ below $n-2$ their coefficients are at most $h+1$: there are at most that many pairs of degrees counted back from the leading terms of the two factors. Let $q_i$ count unit carries out of column $i$. Binary normalization gives $P_i+q_(i-1)=1+2q_i$ below width $n$, with $P_i$ the coefficient in column $i$. The absent top bit forces $q_(n-2)>=1$. Descending through the window gives $q_(n-2-h)>=h+1$ for $0<=h<=K+1$. Their sum alone exceeds the carry allowance. Every row with at least $K$ paths in each direction must therefore pay capacity at most $K$.

*Collision on the central part of the path.* Follow a path attaining maximum repeated-parent depth. Reserve $k$ repeats at either end and take $ell=2k+2$ consecutive repeats in the middle, allowing distinct-parent joins between them. Each middle repeated parent has at least $2^k$ incoming paths and $2^k$ outgoing paths, by independent choices at the reserved repeated edges. Its two shifts are thus at most $K$. Expanding along the selected branch gives a contribution $F A$ to the output, up to a monomial shift, with $A(1)>=2^k$. Each middle repeat multiplies $F$ by a binomial $X^a+X^b$; at a distinct-parent join the other branch contributes a nonnegative remainder and the selected monomial shift can be absorbed in $A$. Thus $F(1)=2^ell$ and $deg F<=ell K$. Since $2^(2k+2)>(2k+2)2^k+1$ for $k>=1$, some coefficient of $F$ is repeated. This collision costs at least $A(1)>=2^k$ unit carries. Further additions can only preserve or increase that loss in the output. This contradicts $C<2^k$ and proves Theorem 2. #h(1fr) $square$

#pagebreak()
= Prior results and formal verification

Thurber's binary digit identity gives the local summand in the path-weighted count [3]. Clift's derivative graphs identify paths with contributions to a bit position and share shifts at a reused vertex [4]. Agama uses “carry” for a nonzero remainder in a recursive factorization of $M(n)$, and obtains length upper bounds from a hypothesis on the number of such levels [5]. That degree is determined by the exponent. The expanded count used here depends on the chosen layout.

The earlier release [1] already contains the polynomial carry identity, the path-weighted accounting formula and the exact three-bit optimum for at most three carries when $n>=512$. Its carry-free witness also attains Theorem 1. The new step is the bound for a growing number of carries: a window of columns bounds the capacity of any sufficiently reused row, and repeated-parent joins force a collision within that capacity. Neither $7k+8$ nor $20k+16$ is claimed to be a necessary width threshold.

The Lean 4 module `ScholzTightCarry.Window` proves the two theorems as
`three_bits_carry_window` and
`layout_population_carry_growth` in
`Scholz.FreeShift.Layout`. The ordinary-trace version is
`ordinary_population_carry_growth`. The statements at $20k+16$ follow since $7k+8 <= 20k+16$ for $k>=1$. From the accompanying proof checkout, run

```sh
lake build +ScholzTightCarry.Window
lake env lean paper/CarryAudit.lean
```

The audit prints the theorem statements and dependencies. The three theorem declarations and the carry-accounting identity use only `propext`, `Classical.choice` and `Quot.sound`.

*References*

[1] Adi Oltean with Codex/Astra. _Retaining three blocks in Mersenne addition chains_, v0.3.0 (2026). #link("https://github.com/adi-oltean/addition-chains/blob/v0.3.0/NOTE.md")[Companion note] and #link("https://github.com/adi-oltean/addition-chains/blob/v0.3.0/ScholzTightCarry.lean")[costed layouts and carry bounds].

[2] Neill Clift. _The Knuth–Stolarsky conjecture_ (2026). #link("https://github.com/NeillClift/knuth-stolarsky/tree/96698ca37fde50361f8b6a0d3d070ed56fcccb8e")[Formal population bound].

[3] Edward G. Thurber. “The Scholz–Brauer problem on addition chains,” _Pacific J. Math._ 49 (1973), §1, p. 230, Lemma 1. #link("https://msp.org/pjm/1973/49-1/pjm-v49-n1-p25-p.pdf#page=3")[Article].

[4] Neill M. Clift. “Calculating optimal addition chains,” _Computing_ 91 (2011), 265–284, §3.1. #link("https://doi.org/10.1007/s00607-010-0118-8")[Article]. See also #link("https://www.additionchains.com/ScholzBrauer.html")[“Derivative Chains”] and #link("https://www.additionchains.com/ExactScholzBrauer.pdf")[“A Short Note on Exact Equality for the Scholz–Brauer Conjecture”] (2024).

[5] Theophilus Agama. “On the notion of carries of numbers $2^n-1$ and Scholz conjecture,” Cryptology ePrint 2023/1959, Definition 2.1 and Theorem 3.1. #link("https://opencryptology.org/2023/1959/versions/20240114T061341Z.pdf")[Preprint].

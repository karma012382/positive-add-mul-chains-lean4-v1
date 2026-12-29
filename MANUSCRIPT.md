# Counting additions in positive integer chains
KΛRMA Research

Release v1.0.3 | MIT License

## Abstract

Put $L(x)=\log x/\log\log x$. When multiplication is free, the minimum number of additions to reach $n$ is asymptotic to $\sqrt{8L(n)}$ for almost all $n$. For every large $n$ a single chain attains this count as an upper bound together with the leading term $L(n)$ of the total length, which Moreira [2] proved optimal for almost all $n$. We count the integers meeting two simultaneous budgets in a dyadic interval. The proof separates small and large generators in a counting argument, then shares products across digits in a construction. An affine version yields point configurations on a triangle with one exterior point whose collinearities cannot lift modulo the square of the characteristic.

## 1. Statements and conventions

A chain starts at $1$. Each operation appends the sum or product of two entries already present, allowing equal indices and unrestricted reuse. The last entry is the output. Write $a,m,t=a+m$ for its addition count, multiplication count and length. Choices made in designing a chain cost nothing. No other constants or instructions are allowed. Let $A(n)$ be the minimum of $a$ over chains for $n$. All logs are natural unless marked. Write $X=\log x$ and $L=X/\log X$ at the scale $x$ named in each statement. Almost all means relative density one in the indicated population up to the varying cutoff.

**Theorem 1 (addition count).** At scale $Y$, for fixed $c>0$,

```math
\#\{n\le Y:A(n)\le c\sqrt L\}\le Y^{c^2/8+o(1)}.
```

Consequently $A(n)\ge(\sqrt8-o(1))\sqrt{L(n)}$ for almost all integers and for $n=p-1$ for almost all primes $p$.

**Theorem 2 (simultaneous construction).** Every sufficiently large integer $n$ has one chain with

```math
a\le(\sqrt8+o(1))\sqrt{L(n)},\qquad t\le(1+o(1))L(n).
```

Both leading constants are necessary for almost all integers and for the shifted primes of Theorem 1.

**Theorem 3 (two budgets).** At scale $Y$, fix $c,b>0$. For either $v=m$ or $v=t$, the number of integers in $[Y,2Y]$ with a single chain satisfying $a\le c\sqrt L$ and $v\le bL$ is

```math
Y^{\min(1,c^2/8,b)+o(1)}.
```

**Theorem 4 (a geometric application).** At scale $p$ prime, there is an absolute $C$ such that for any integer sequence $C\sqrt L\le j=o(L)$ and all sufficiently large $p$, at most $(1+o(1))L$ distinct points in the projective plane over $\mathbf F_p$ suffice for the following properties. All lie on the sides of a triangle except one point $E$. Exactly $j$ lines through $E$ contain at least two other selected points. There is no choice of lifts to $\mathbf Z/p^2\mathbf Z$ preserving all collinear triples. Here a lift is a vector reducing to a representative of the prescribed point, taken up to a unit, and collinearity means vanishing determinant. The count includes $E$.

**Elementary prime estimates.** We record the needed bounds to avoid any dependence on precise prime asymptotics. The central binomial coefficient of order $2n$ is at least $4^n/(2n+1)$. For a prime $\ell$, its valuation in $\binom{2n}{n}$ is a sum of terms $\lfloor2n/\ell^i\rfloor-2\lfloor n/\ell^i\rfloor$ in $\{0,1\}$, so its prime power contribution is at most $2n$. Thus $\pi(2n)\log(2n)\ge 2n\log 2-\log(2n+1)$. Conversely all primes in $(n,2n]$ divide that coefficient, so summing on dyadic intervals gives $\sum_{\ell\le Q}\log\ell\le 2Q\log 2$ for dyadic $Q$, with sums here over primes. Splitting at $\sqrt Q$ gives $\pi(Q)\le\sqrt Q+4Q\log 2/\log Q$. Subtracting from the lower bound at $16Q$ gives $\gg Q/\log Q$ primes in $[Q,16Q]$. The lower bound also gives $\pi(y)\gg y/\log y$ by rounding down, hence the $k$th prime is $O(k\log(2k))$.

## 2. The cost of choosing generators

Delete all instructions unused by the output. Positivity implies that every remaining value is at most $Y$. As in Saranurak and Jindal [1, Fact 7], write each entry as a monomial in generators introduced at additions. Initially the monomial is empty. Multiplication adds exponent vectors. At addition $i$, remove the coordinatewise minimum of the two exponent vectors as a common factor. Their difference $v_i$ determines the new generator

```math
g_i=\prod_{j<i}g_j^{\max(v_{ij},0)}+\prod_{j<i}g_j^{\max(-v_{ij},0)}.
```

The entry is the removed monomial times $g_i$. Thus $2\le g_i\le Y$ and, since each summand is at most $g_i$,

```math
\sum_{j<i}|v_{ij}|\log g_j\le 2\log g_i.
```

The ordered rows and the final nonnegative exponent vector reconstruct the output. Uniqueness of that description is unnecessary.

Put $a_0=\lfloor c\sqrt L\rfloor$. Fix the number $u\le a_0$ of additions and the pattern of small generators ($\log g_i\le\sqrt X$). Let $s$ be their count. Integer vectors of dimension $d$ with sum of absolute values at most $T$ number at most $2^d\binom{\lfloor T\rfloor+d}{d}$ by signs and weak compositions. For $d>0$ its logarithm is at most $d\log(2e(1+T/d))$, by integrating $\log x$ to bound $\log(d!)$.

For a small row take $T=2\sqrt X/\log 2$. In a large row restrict first to large columns and take $T=2\sqrt X$. Pad either list with zeros to dimension $a_0$. Each log count is $O(a_0\log\log X)$ since $\sqrt X/a_0=O(\sqrt{\log X})$. For the $s_i$ earlier small columns of a large row use $T=2X/\log 2$. Their log count is at most

```math
s_i\log(C_0 X/s_i)\le \tfrac12s_i\log X+O(a_0\log\log X)
```

for an absolute $C_0$ and fixed $c$. Indeed $\log(X/a_0)=\tfrac12\log X+O(\log\log X)$ and $s_i\log(a_0/s_i)\le a_0/e$, with zero contribution at $s_i=0$. The last vector costs $O(a_0\log X)$ in log count since each coordinate is at most $X/\log 2$. There are at most $(a_0+1)2^{a_0}$ patterns. Summing $s_i$ over large rows counts at most $s(u-s)\le a_0^2/4$ ordered pairs. Thus the logarithm of the total count is at most

```math
\tfrac18a_0^2\log X+O(a_0^2\log\log X+a_0\log X).
```

This proves Theorem 1. For clarity the errors are uniform for $c$ in a compact subinterval of $(0,\infty)$. Taking $c=\sqrt8-1/\sqrt{\log X}$ gives an exceptional count $o(Y/\log Y)$. The threshold $c\sqrt L$ increases eventually with $Y$, so it also bounds exceptions at their own scales. Use the prime estimate and injectivity of $p\mapsto p-1$.

## 3. Two tools for constructing chains

**Small auxiliary integers.** Any $t$-bit positive integer costs $O(1+\sqrt t)$ additions and $O(t)$ operations. When the current integer $n$ has $v=\lfloor\log_2 n\rfloor\ge16$, take $w=\lfloor\sqrt v/2\rfloor$. Put $c=0$ for odd $n$ and $c=1$ otherwise. Start with $U=1$. For $i=1,\ldots,w-1$, multiply by $1+2^i$ if needed to match bit $i$ of $n-c$. Indeed $U$ is odd, so the increment is $2^i$ modulo $2^{i+1}$. Hence

```math
U<2^{w^2},\qquad n=2^w n'+U+c,\qquad 1\le n'<n/2^w.
```

The bound follows by multiplying the bounds $2^{i+1}$, and $w^2\le v/4$ ensures positivity. The new exponent is at most $v-w$. Since $w\ge\sqrt v/4$, its square root decreases by at least $1/8$. There are $O(\sqrt t)$ steps with sum of widths at most $t$. Share the powers of two and all factors up to the largest width using $O(\sqrt t)$ operations. Build the bounded tail by binary expansion and reverse the steps, omitting zero corrections. This proves both costs.

**Sharing table products.** Suppose $s=O(\sqrt L\log X)$ inputs are given, and $R=O(\sqrt L)$ requested products each select a subset of them, with $Rs\le X/\log 2$. Set

```math
r=\lfloor(\log_2 X)/2-3\log_2\log_2 X\rfloor,\quad T=\lceil s/r\rceil,\quad h=\lceil\log X\rceil.
```

Split inputs into $T$ consecutive blocks of length at most $r$. Form all subset products per block, each nonempty mask by appending one factor to a shorter mask. The number of entries $D\le T2^r=O(X/(\log X)^{7/2})$ satisfies $hD=o(L)$. The entry key includes the block and mask. Empty masks may be omitted.

Partition the outputs into $h$ groups as evenly as possible. Within each group pair users of each entry, leaving at most one unpaired user per entry. Accumulate all entries assigned to the same pair into one product. No block occurs twice in a given pair because each row uses at most one entry from it. The common products and the unpaired entries partition each row's factors exactly. Write $M$ for the sum of common product lengths in entries, $F$ for their number and $U$ for the number of unpaired uses. Then

```math
2M+U\le RT,\qquad U\le hD,\qquad 2F\le R(\lceil R/h\rceil-1)\le R^2/h.
```

Indeed the last count is at most the number of ordered distinct row pairs within groups. The costs after tabulation are $M-F$ multiplications for common products and at most $2F+U$ for row assembly. Empty rows give $1$. Consequently the total multiplication cost is at most

```math
M+o(L)\le X/(2r\log 2)+R/2+o(L)=(1+o(1))L.
```

This is the output grouping principle of [4,5] specialized to binary selections.

## 4. One addition per digit

Let $k=\lceil\sqrt{2L}\rceil$ at scale $n$ and put

```math
d=\lfloor(\log_2 X)/2-4\log_2\log_2 X\rfloor,\quad s=kd,\quad Q=2^s.
```

Take the first $k$ primes $z_i$ and let $P$ consist of all products with exponents in $[0,2^d)$. Unique factorization gives $|P|=Q$. For $P_*=\max P$,

```math
\log P_*=O(k2^d\log X)=O(X/(\log X)^{7/2})=o(L).
```

**Residue lemma.** For dyadic $Q$ of the form above, the following argument only needs $|P|=Q$, $\log P_*=o(X)$ and all prime factors below $Q$. Each nonzero difference between elements of $P$ has at most $\log P_*/\log Q$ prime divisors in $[Q,16Q]$. Averaging the ordered pairs with equal residue, including the diagonal, over these primes gives $O(Q(1+\log P_*))$. For a prime $q$ whose pair count is at or below this average, Cauchy–Schwarz on the sizes of the residue classes gives

```math
A=P\bmod q\subseteq G=\mathbf F_q^\times,\qquad |A|\gg Q/(1+\log P_*)\ge q/X^2
```

where the last lower bound holds even after the implied constant for large $X$.

For $C=G\setminus A$, counting ordered pairs gives $\sum_{u\in G}|C\cap uC|=|C|^2$. Hence some expansion $A\gets A\cup uA$ reduces the uncovered fraction to at most its square [3]. Choose the smallest nonnegative $m$ with $2^m>X^2\log |G|$. After $m=O(\log X)$ expansions the uncovered count is at most $|G|\exp(-2^m/X^2)<1$. Taking positive representatives $u_i<q$ yields for every nonzero residue $t$ a digit

```math
W_t=U_t\prod_{i\in S_t}u_i\equiv t\pmod q,\qquad U_t\in P.
```

All such digits are bounded by $H=P_*q^m$ with $\log H=o(L)$ because $\log q=O(\sqrt{X\log X})$.

Starting at $n$, whenever the current value $y>H$ has nonzero residue $t$, replace it by $(y-W_t)/q$. For zero residue take $y/q$. The replacements give positive integers, each at most $y/q$. There are

```math
R\le X/\log q\le X/(s\log 2)\le(\sqrt2+o(1))\sqrt L
```

steps. Only the reverse identities are executed in the chain.

Build each prime by adding one to its predecessor integer, which is a product of earlier primes with at most $\log_2 z_i$ factors counted with multiplicity. For $2$ the predecessor is $1$. This costs $k$ additions and $O(k\log k)=o(L)$ operations. The auxiliary lemma constructs $q$, the multipliers and the tail in $O((m+1)\sqrt{\log q}+\sqrt{\log H})=o(\sqrt L)$ additions and $O((m+1)\log q+\log H)=o(L)$ operations. Repeated squaring gives the $s$ inputs $z_i^{2^\ell}$ for $0\le\ell<d$ in $O(s)=o(L)$ operations. The required $U_t$ are known before assembly, so Section 3 applies. Attaching the multipliers and reversing the steps costs $O(R(m+1))=o(L)$ further operations with at most $R$ additions. Summing yields $a\le k+R+o(\sqrt L)$ and the length in Theorem 2.

## 5. Counting under two budgets

Here is a direct version of Moreira's length bound [2]. After pruning, traverse the operation graph from its output in depth first order, visiting the two inputs in their listed order. If there are $u>0$ operations, number them on first visit. Of the $2u$ input slots, exactly $u-1$ introduce new operations. A bit per slot records this event. Each of the remaining $u+1$ slots names a visited node or the initial constant. A bit per node records its operation. These instructions decode the graph recursively, and invalid strings only enlarge the count. Thus at most $2^{3u}(u+1)^{u+1}$ outputs occur. Including the constant and summing up to length $t$ gives log count at most $t\log t+O(t)$. At $t=(1-1/\sqrt{\log X})L$ this gives $o(Y/\log Y)$ outputs at scale $Y$, proving the necessity assertion of Theorem 2 by eventual monotonicity as before.

Under either budget of Theorem 3, length is at most $\lfloor c\sqrt L\rfloor+\lfloor bL\rfloor$. The log count is at most $(b+o(1))X$. Combine this with interval size and Theorem 1 applied at $2Y$ (whose scale changes by a factor $1+o(1)$). This proves the upper estimate.

Fix $0<\theta<\min(1,c^2/8,b)$. The ordered union of the numbers $2^i,3\cdot 2^i$ for $i\ge0$ has successive ratios at most $3/2$ from $2$ onward. Choose $M$ among them in $[Y,3Y/2]$. Build $2,3$ with two additions and use binary powering, requiring $O(\log X)$ multiplications. For each integer $z\in[Y^\theta/2,Y^\theta]$, Theorem 2 applies uniformly with $L(z)=(\theta+o(1))L$. Append one addition to produce $M+z$. These distinct outputs lie in $[Y,2Y]$ for large $Y$. They need at most $(\sqrt{8\theta}+o(1))\sqrt L$ additions and $(\theta+o(1))L$ total operations. The strict inequalities on $\theta$ absorb the errors. The lower limit of the log count divided by $X$ is at least every such $\theta$, proving Theorem 3.

## 6. A triangle and one exterior point

**Encoding.** Include the three coordinate vertices and $E=(1,-1,1)$. In any lift the vertex representatives form an invertible matrix. Choose their reductions equal to the coordinate vectors and apply its inverse, then a diagonal scaling fixing the vertices and restoring $E$. Both transformations reduce to the identity and preserve determinant zeros. Collinearity with two vertices fixes the side of each remaining point. For units use

```math
A_x=(1,-x,0),\qquad B_y=(0,1,-y),\qquad C_z=(-1,0,z).
```

Normalization by a unit makes these labels unique on each side. Direct expansion over either ring gives

```math
A_x,B_y,C_z\text{ collinear}\iff xy=z,\qquad
E,A_x,B_y\text{ collinear}\iff(1-x)y=1.
```

The lines from $E$ to the third, first and second vertices fix $A_1,B_1,C_{-1}$ respectively. The first equation now fixes $C_1$, then $A_{-1},B_{-1}$. Joining to a unit label $1$ copies a value through the third side. Fixing $C_1$ gives inversion from $A_x$ to $B_{1/x}$. Thus products, copies and quotients use a bounded number of points. For positive $u,v$ with $u+v<p$, construct $A_{-u/v}$, use $E$ to force $B_{v/(u+v)}$, then invert and multiply by $v$. This forces $A_{u+v}$. Every denominator is a unit. Merge equal points on each side modulo $p$. A lift must then satisfy both prescriptions at each merger, so a discrepancy already gives the desired impossibility. Extra collinearities cannot restore a lift.

**A set controlling the directions.** Let $S$ contain $A_u,C_u,B_u,B_{1/u}$ for positive odd $u<p^{1/3}$. No two distinct points of $S$ lie on a line through $E$ for large $p$. On a single side this is immediate. For $A_u,B_v$ and $A_u,B_{1/v}$ a vanishing determinant would require $(u-1)v+1$ or $u+v-1$ to vanish modulo $p$. For $A_u,C_w$ it would require $(u-1)w+u=0$ modulo $p$. All three expressions are positive and less than $p$. For $B_v,C_w$ the expression $w+1-v$ is odd of absolute value less than $p$. For $B_{1/v},C_w$ the expression $(w+1)v-1$ is positive and less than $p$. These follow by clearing the unit denominators. Thus the number of directions containing two other selected points is bounded by the number of selected points outside $S$ other than $E$.

**Affine digits.** Now set $X=\log p$, $k=\lceil\sqrt L\rceil$, $d=\lfloor(\log_2 X)/4\rfloor$, $s=kd$, $Q=2^s$. Use the first $k$ odd primes in $P$ instead of the list in Section 4. Then

```math
\log P_*=O(X^{3/4}\sqrt{\log X})=o(L).
```

The residue lemma gives $q\in[Q,16Q]$ and $|A|\ge q/X^2$. Put $h_B=\lfloor k/\log X\rfloor$ and take $B$ to be the squarefree products of the first $h_B$ primes on this odd list. They are distinct modulo $q$ since $\log\max B=O(k)=o(\log q)$.

For independent uniform $a,b\in\mathbf F_q$ and fixed $t$, let $Z$ count $v\in B$ with $t-av-b\in A$. For distinct $v,w$ the pair $(av+b,aw+b)$ is uniform by invertibility of the two by two coefficient matrix. Thus the indicators are pairwise independent. We have

```math
\mathbf E Z=2^{h_B}|A|/q,\qquad
\operatorname{Var}Z\le\mathbf E Z,\qquad
\Pr(Z=0)\le X^2/2^{h_B}\le 2^{-h_B/2}.
```

The probability inequality follows by bounding the squared deviation on $Z=0$. Take $m=\lceil4\log_2 q/h_B\rceil=O((\log X)^2)$ independent pairs. The probability any residue is missed is at most $q2^{-mh_B/2}\le1/q$. Fix a successful list, representing even zero coefficients by positive integers in $[1,q]$. Each residue including zero now has a representative $W_t=U+aV+b$ with $U\in P,V\in B$. The maximum $H$ of the chosen representatives satisfies $\log H=O(X^{3/4}\sqrt{\log X})$. Descend from $p-1$ as in Section 4, using these positive digits even at zero. Again $Rs\le X/\log 2$ and $R=O(\sqrt L)$. In reverse assembly all positive summands and partial sums are below $p$.

**Accounting for points.** Build the odd primes in $O(k)$ points. With $D_0=\lceil\sqrt{z_k}\rceil=o(k)$ first build integers up to $D_0$ by adding one. Express each larger prime as $aD_0+b$ with $a,b\le D_0$, omitting a zero remainder. Count all these points as exceptions to $S$.

For $q$, the $2m$ coefficients and the tail, apply the auxiliary construction of Section 3. For each $t$-bit input the shared powers of two, factors, copies and inverses, the bounded tail and the constant work per width use $O(1+\sqrt t)$ exceptional points. Within each width the successive products of selected odd factors stay below $2^{w^2}\le 2^{v/4}<p^{1/3}$. Start at $A_1$ and alternate $A_u\to C_{uf}$ using $B_f$ and $C_u\to A_{uf}$ using $B_{1/f}$. Each step adds at most one point and all these accumulations lie in $S$. Thus total auxiliary points are $O((m+1)\log q+\log H)=o(L)$ and exceptions are

```math
O((m+1)\sqrt{\log q}+\sqrt{\log H})=o(\sqrt L).
```

Indeed the terms are $O(X^{1/4}(\log X)^{9/4})$ and $O(X^{3/8}(\log X)^{1/4})$.

Use the table sharing of Section 3 for the $U$ products. The squares and subset tables cost $O(s+D)$ points, including both $B_f,B_{1/f}$ for every table factor. Use only $A_u,C_u,B_u,B_{1/u}$ for ordinary forward values and their needed inverses on side $B$. For instance from $A_u$ obtain $C_u$ with $B_1$, $B_u$ with $A_1$, and $B_{1/u}$ with $C_1$. All partial products are odd and at most $P_*<p^{1/3}$ since factors within a row come from disjoint bit positions. Alternating sides as above builds a common product of length $\ell$ in at most $\ell-1$ new points after copying its first factor. Copies, inverses of common products and final assembly take $O(F+U_{\rm lone}+R)=o(L)$ points, where $U_{\rm lone}$ denotes the unpaired uses in Section 3. All these points are in $S$. Each short $V$ uses at most $h_B$ factors, so the short products cost $O(Rh_B)=o(L)$ points also in $S$. The main cost remains at most $RT/2\le(1+o(1))L$. Each reverse step beyond these products uses only boundedly many additional points, giving $O(R)$ further exceptions.

The final $A_{p-1}$ is $A_{-1}$ over the field. In a lift its forced labels differ by $p$, nonzero modulo $p^2$. This proves impossibility. Initially there are at most $C\sqrt L$ qualifying directions for a sufficiently large absolute $C$. To reach exactly $j$, choose unused lines through $E$ containing no other point. There are $p+1-O(L)$ available and none passes through a vertex. On each new line add its intersections with two different sides. They are distinct, affect only that direction and cost at most $2j=o(L)$ points. This proves Theorem 4.

## 7. Finite certificates

The accompanying verifier replays two lists of nine chains. A triple $(e,i,j)$ appends an addition for $e=1$ and a product for $e=0$, with index zero denoting the initial one. Each list has 477 additions. Their lengths sum to 1552 and 1615 respectively.

For each of eight configurations the rows in the data give a sorted triple of point indices and a weight. Let $D$ be its determinant over the integers. A lift of every point vector $v_i$ has the form $v_i+p h_i$ after rescaling. Multilinearity would give

```math
D/p+\sum_i \nabla_i D\cdot h_i=0\pmod p
```

for each supplied triple, where the gradients are the cyclic cross products and vanish at unused indices. The checker requires $p\mid D$, zero weighted gradient at every coordinate and a nonzero weighted sum of $D/p$ modulo $p$. This subset of collinearities already rules out a lift. Primality in these finite checks uses the first thirteen prime bases below the strict threshold of [9]. Further finite tests check the residue covers, table grouping, affine maps, small determinant identities and rational inequalities. The option `--force-fail` plants 16 faults in copies of the data, and the verifier rejects all 16.

## 8. Attribution and questions

The mixed chain model appears in Bahig [6]. Saranurak and Jindal [1] compare lengths with and without subtraction and supply the generator normalization. For total length with operation sets such as $\{+,-,\cdot\}$, Moreira [2] proved in 1997 that $(1+o(1))L(n)$ operations are necessary for almost all $n$ and sufficient for all large $n$, improving de Melo and Svaiter [7]. The new theorems concern additions. The weighted row bound and the separation into two sizes determine the addition count for almost all $n$, and Theorem 2 attains the leading terms of the addition count and of the total length in one chain. The covering step uses the complement average of Erdős and Rényi [3]. Pippenger [4] and Bernstein [5] motivate grouping common factors. Tarek, Bahig and Anwar [8] study nonsquaring steps and a one-small-step classification. A nonsquaring step can itself be a multiplication. Rivest and Van de Wiele [10] proved by counting that for every $n>1$ some polynomial of degree $n$ with 0-1 coefficients needs at least order $(n/\log n)^{1/2}$ additions and subtractions over $\mathbf Z[x]$. Saranurak and Jindal [1, Theorems 11 and 14] show that $2^{2^n}-1$ needs more than three additions for infinitely many $n$. The four asymptotic theorems are proved analytically in Sections 1–6, and the finite core and the certificates are formalized in 21 axiom-free Lean 4.37.1 modules (26 December 2026).

Several questions remain open. The first is the analogous minimum number of additions and subtractions when subtraction is permitted, where intermediate magnitudes need no longer be bounded by the final value. Others are the exact minimum for individual integers, the efficient selection of the digit data, and matching lower bounds for general configurations, where the counting argument for integer chains has to be replaced by one for geometric realizations.

**Table 1. Finite core verified in Lean 4.37.1 (21 modules, no Mathlib, zero axiom dependencies)**

| Topic | Scope |
|---|---|
| Fact 7 | Generator representation, recovery and $4\prod_j g_j^{\vert v_j\vert }\le g_i^2$ for row $i$. |
| Chebyshev | For $B=\binom{2n}{n}$, $4^n\le (2n+1)B$ and $\prod_{n<p\le 2n,\,p\ {\rm prime}}p\le B\le 4^n$. |
| Double counting | $\sum_{u\in G}\vert C\cap uC\vert =\vert C\vert ^2$ in a finite group and the resulting cover step. |
| Pair counts | If $\sum\nu\le RT$, then $2M+U=\sum\nu\le RT$. Thus $2M+U\le R^2$ when $T\le R$. The group bounds give $2hF\le R^2$ separately. |
| Chains | 18 witnesses, 3,167 steps and 954 additions. Each uses only earlier values, uses every intermediate result and reaches its stated target. |
| Lifts | $\mathrm{no\_lift}$ allows unit scaling without assuming primality. All eight planes pass the certificate check, with 3,091 dual rows in total. |

**Table 2. Scope of the Formalization**

| Topic | Scope |
|---|---|
| Theorems 1–4 | Complete analytic proofs, including the passage to limits, in Sections 1–6. The Lean modules cover the finite statements of Table 1. |
| Integer replay | verify.py checks primality using [9], the line counts $j$, affine maps and three specific covers in exact arithmetic. |
| Chain lengths | The 18 chains are explicit upper-bound witnesses for their targets. |
| Kernel checks | Two builds from an empty directory agree byte for byte in all 21 object files. leanchecker and nanoda accept all 1476 safe declarations and their dependencies with no axioms permitted. |

## References

[1] T. Saranurak and G. Jindal. Subtraction makes computing integers faster. Preprint, 2012, Section 3.1, Fact 7.

[2] C. G. T. de A. Moreira. On asymptotic estimates for arithmetic cost functions. Proceedings of the AMS 125 (1997), 347–353. DOI 10.1090/S0002-9939-97-03583-1.

[3] P. Erdős and A. Rényi. Probabilistic methods in group theory. Journal d'Analyse Mathématique 14 (1965), 127–138, proof of Theorem 2.

[4] N. Pippenger. On the evaluation of powers and monomials. SIAM Journal on Computing 9 (1980), 230–250. DOI 10.1137/0209022.

[5] D. J. Bernstein. Pippenger's exponentiation algorithm. 2002, retypeset 2022, Section 6, Figure 9.

[6] H. M. Bahig. On a generalization of addition chains, addition–multiplication chains. Discrete Mathematics 308 (2008), 611–616. DOI 10.1016/j.disc.2007.04.015.

[7] W. de Melo and B. F. Svaiter. The cost of computing integers. Proceedings of the AMS 124 (1996), 1377–1378. DOI 10.1090/S0002-9939-96-03173-5.

[8] S. Tarek, H. M. Bahig and M. Anwar. Addition-multiplication chains with one small step. AIMS Mathematics 11 (2026), 16235–16263. DOI 10.3934/Math.2026667.

[9] J. Sorenson and J. Webster. Strong pseudoprimes to twelve prime bases. Preprint arXiv 1509.00864, Theorem 1.1.

[10] R. L. Rivest and J.-P. Van de Wiele. An $\Omega((n/\lg n)^{1/2})$ lower bound on the number of additions necessary to compute 0-1 polynomials over the ring of integer polynomials. Information Processing Letters 8 (1979), 178–180. DOI 10.1016/0020-0190(79)90018-8.

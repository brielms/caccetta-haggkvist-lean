# Consecutive shell cuts and signed successor squares

## Results

* For **every** finite sinkless $\mathrm{QFree}(q+1)$ graph and $3\le q\le10$, the bare $\Omega_{q+1}$ LP with $M=I+qA$ has $c^*\ge10001/10000$. The new cutoff is ten. At ten the key estimate uses the first time a walk from the last shell enters the part before the last two shells. The cost of reaching the intervening shell is bounded by the preceding cut.
* Under the hereditary width-three condition defined in §4 the bare optimum is **strictly greater than one for every $q\ge3$**. No uniform gap in $q$ is claimed.
* At $q=3,4$, MASTER-DNN closes whenever each out-neighborhood has a sink, with arbitrary arcs in the selected fibers. A mixed criterion also permits cyclic neighborhoods with no sink. For all $q\ge5$ there is a forward construction under a short-walk separation condition, in particular for underlying undirected girth $> \lceil q/2\rceil+2$, allowing sources. A second construction handles an arbitrary cycle cover with the stated short-walk disjointness.
* An all-$q$ family of dense strongly connected examples admits a quantitative bound on **every** PSD nonnegative dual, including nonconstant core blocks. On one version the optimum is exactly one and the optimizing dual is unique up to scale. A separate exact search over two-dimensional Gram representations found no separator.

The unrestricted bare statement above ten, unrestricted MASTER-DNN at three or four, and the general transitive-triangle-free case above four remain open here. I found no PSD nonnegative counterexample. The proofs concern finite graphs and real weights. The accompanying Python program checks the finite rational certificates and examples.

## 1. Definitions

Write $\mathrm{QFree}(l)$ for absence of directed cycles of lengths at most $l$, including loops and digons. It excludes all positive closed walks of those lengths by taking a shortest closed subwalk. Graphs are finite, nonempty and simple. Let $O(i)$ denote the successors, $I(i)$ the predecessors, $d$ directed distance, $A$ tail-row adjacency and $M=I+qA$. A transitive triangle consists of $i\to v\to j$ and $i\to j$.

At mask parameter $p$ take the Boolean union of $d(i,j)\le\lceil p/2\rceil$ and $d(j,i)\le\lfloor p/2\rfloor$. For the plus mask add common successors, and for twin also add common predecessors. Symmetrize **after** the union, writing $\operatorname{Sym}(B)=(B+B^\top)/2$. Denote the resulting matrix by $\Omega_p$ with a superscript when needed. A full pair has entry one. A level $c$ certificate is
$$
 Q\ge0,\qquad Q\mathbf1=c\mathbf1,\qquad
 \operatorname{Sym}(QM)+P\le\Omega_p. \tag{1}
$$
The displayed inequalities are entrywise. In the bare problem $p=q+1$ and $P=0$. In MASTER-DNN $p=q$, the mask is plus or twin, and $P$ is positive semidefinite with signed entries allowed. Write $c^*$ for the optimal level. All positive DNN results below use plus, so also apply to twin.

For symmetric $X\ge0$, let $y_i=\min_j(XM^\top)_{ij}$. Impose $X\succeq0$ additionally for DNN. Then (1) is feasible at $c\ge0$ exactly when
$$
 \langle X,\Omega_p\rangle\ge c\sum_i y_i \tag{2}
$$
for every such $X$. Indeed the difference equals the pairing with the entrywise residual plus $\langle X,P\rangle$ plus $\sum Q_{ij}((XM^\top)_{ij}-y_i)$. Conversely, separate a missing mask from the sum of the compact convex set of symmetrized products at that level, the symmetric nonnegative cone and the allowed penalty cone. The sum is closed since bounded diagonals of the cone sum bound the PSD entries by two-by-two minors, hence also the remaining entries. A separating functional bounded below on both cones is represented by an allowed $X$ (test squares for PSD). Minimizing over the rows gives (2).

## 2. Local induction for bare masks

These sections use $\mathrm{QFree}(q+1)$. Put
$$
 j=\lfloor(q+1)/2\rfloor,\quad r=\lceil(q+1)/2\rceil,\quad
 y=1/q,\quad \rho=1-y .
$$
The scalar $y$ is separate from the row minima in (2). At a root $o$ let $S_i$ be the exact distance-$i$ shell, $B_i=\bigcup_{k=1}^i S_k$, and for weights $x\ge0$ write $\sigma_i=x(S_i)$, $W_i=x(B_i)$ and $W_0=0$. Use
$$
 F_o=x_o+W_j+W_r .
$$
We induct on graph order at fixed $q$ to prove
$$
 (Mx)_v\ge D\quad (d(o,v)<r)\quad\Longrightarrow\quad F_o\ge D, \tag{3}
$$
with strictness for $D>0$ at nonsinks. For the finite range we prove the stronger factor $10001/10000$ at nonsinks and the partial bounds below. In §4 the induction is within the specified hereditary class.

For a symmetric matrix $X$, $\sum_o F_o(X_{o,:})=\langle X,\Omega_{q+1}^{\rm bare}\rangle$. The two opposite off-diagonal reach tests before symmetrizing cannot overlap since $j+r=q+1$. Interchange the indices in the backward sum. Thus (3) on smaller graphs implies weighted CH there, meaning $\min_v(Mx)_v\le\sum_i x_i$, by using $X=xx^\top$ and summing (3) against $x_o$. On sinkless graphs (3) gives the LP conclusion by (2). For pointwise strictness minimize each $F_o$ at local floor one. Clipping weights at one preserves the constraints, so the minimum is attained and exceeds one. Take the minimum over the finitely many roots.

A sink root or nonpositive demand is immediate for (3). Normalize a positive demand to one. Set the root weight to zero, adding its former weight divided by $q$ to any successor. This preserves the root score, cannot hurt another required score by girth, and cannot increase $F_o$. In the resulting problem
$$
 \sigma_1\ge y,\qquad W_i+q\sigma_{i+1}\ge1\quad(1\le i<r). \tag{4}
$$
Indeed apply weighted CH on the proper nonempty $B_i$ and charge exits to the next shell. No arc returns to $o$. The same proof applies up to any smaller horizon $s$ with demand only at depths $<s$.

### 2.1. Return incidences

For a cut $3\le t\le r$ write $P=B_{t-2}$, $L=S_{t-1}$, $U=P\cup L$. Here $P$ denotes a vertex set. In §4 intersect all three with a sink strongly connected component of the prefix $B_{t-1}$. Use
$$
 X=x(P),\quad V=x(L),\quad m=1-qV,\quad D=1-q\sigma_t .
$$
In $U$ the scores on $P$ are at least one and on $L$ at least $D$. For $a\in P$ let $H_n(a)$ be the mass of $b\in L$ reaching $a$ in at most $n$ steps in $U$. Write
$$
 R=\sum_{a\in P}x_a(H_j(a)+H_r(a)),\quad
 d_a=m+q(H_j(a)+H_r(a))/2 .
$$
Radii with the same value count twice. Use superscripts to indicate the induced graph for a ball.

For $V\le d\le D$, the following lower bound holds, with $c_0=\rho^{1-j}-1$,
$$
 R\ge V(d-V)+\min(V,c_0(d-V))(2y-d)_+. \tag{5}
$$
Indeed $\sum_{b\in L}x_b F_b^U\le V^2+R$ by complementary radii on pairs within $L$. Each row earns $d$ by induction. A center reaching $P$ by $j-1$ earns at least $2y$ because both balls contain a reached vertex and all its successors, of combined mass at least $y$, excluding the center by girth. If $b_l$ is the mass reaching $P$ by time $l$, then $b_0=0$. In the nonempty complement in $L$ no vertex points into $P$ or into the centers counted at $l-1$. Weighted CH gives $d\le V-b_l+q(b_l-b_{l-1})$. Iteration, stopping if the complement empties, gives $b_l\ge\min(V,(\rho^{-l}-1)(d-V))$. This proves (5).

For upper bounds,
$$
 \sum_{a\in P}x_a F_a^P\le X^2,\qquad
 F_a^P\ge d_a,\qquad
 R\le 2yX(X-m). \tag{6}
$$
The first is again complementary counting. At a vertex reached in $P$ from $a$ at depth $h-1$ the score inside $P$ is at least $m+qH_{q+1-h}(a)$, since an arc into the counted set closes a forbidden walk. For odd $q$ this suffices by induction. For even $q$, add one sink of mass $H_r-H_j$ to $P$, fed precisely from vertices at distance $j$ from $a$ in $P$. The new graph is smaller than the original when $L$ is nonempty, as both $o$ and $L$ were omitted. The floor is now at least $m+qH_r$ through depth $r-1$, and the extra mass costs at most once, at distance $r$. Thus $F_a^P\ge m+(q-1)H_r+H_j\ge d_a$. Summing proves the last bound. We use the cut with $V>0$.

### 2.2. Partial radii and an affine upper bound on returns

For the finite range put
$$
 l_0=0,\quad l_1=y,\quad l_2=2y-y^2,\quad l_3=3y-2y^2+y^3 .
$$
Only indices through $r$ are used. We prove $W_s\ge l_s$ for roots with weight zero and local demand one through depth $s-1$, for $s\le3$ and the extra partial thresholds in §3. With an arbitrary center of mass $x_a$ at positive demand $D$, its open ball of radius $s$ therefore has mass at least $l_sD-yx_a$ if it is a nonsink, by the transfer argument. In particular the center plus twice that ball costs at least $2l_sD$ when $2l_s\le1$, also true at a sink.

The first two bounds follow from (4). For $s=3$ take $q\ge4$ and suppose $W_3<l_3$. Put $X=W_1$, $u=W_2$, $V=u-X$, $d=1-q(l_3-u)$. Then $X\ge y$, $l_2\le u\le b=(ql_3-1)/(q-1)<1$, and $D>d\ge V>0$ by (4) and $d(l_2)=l_2-y$. By (5) and (6)
$$
 \phi=V(d-V)-2yX(X-1+qV)<0.
$$
But $\partial_X\phi=2y+(2-4y)X-d\ge2y+(2-4y)y-b\ge0$. At $X=y$, $\partial_u\phi=d+(q-2)V-2y\ge(q-1)(y-y^2)-2y\ge0$. At $(y,l_2)$ the value is zero. The two scalar signs are checked for $4\le q\le10$.

For $t\ge4$ set $s=t-2-i$ for $a\in S_i\cap P$. If $s\ge1$, inside $P$ the first $s$ demands are at least one. Write $\lambda_s=2-\rho^{j-s}-\rho^{r-s}$. For the parameters used below,
$$
 F_a^P\ge (2-\lambda_s)l_s+\lambda_s d_a,\qquad F_a^P\ge 2l_s . \tag{7}
$$
To see this at a nonsink, start with open mass $G_s\ge l_s-yx_a$. For $h>s$ apply weighted CH on the preceding nonempty open ball in $P$, giving
$$
 G_h\ge\rho G_{h-1}+y(m+qH_{q+1-h}(a)).
$$
All vertices in that preceding ball have the stated floor and none points back to the center. Summing the two iterates gives a nonnegative leftover center coefficient. For even $q$, the last $H_j$ at $h=r$ has coefficient one, compensated by the $H_r$ at $h=j$ with total coefficient $1+\rho$. All other indices give at least $H_r$. This proves (7), including the second bound by monotonicity of balls. At a sink $x_a\ge1$ suffices since $d_a\le1$ and $(2-\lambda_s)l_s+\lambda_s\le1$ for the indices used. In §4 only $s=1$ is needed, where this last expression is $2-\rho^j-\rho^r\le1$ for $q\ge11$ (see §4.2).

For a full prefix write $z_i=W_i$, $X=z_{t-2},u=z_{t-1},w=z_{t-3}$, $V=u-X$. Put $\lambda=1$ at $t=3$, otherwise $\lambda=\lambda_{t-3}$. For every $s\ge1$ in this cut we may replace $\lambda_s$ by $\lambda$ in (7) by interpolation. For $s=0$ use $F_a^P\ge m+\lambda(d_a-m)$. Consequently
$$
 R\le C_t(z):=\frac{2y}{\lambda}\left[
 X^2-(X-(1-\lambda)w)m
 -(2-\lambda)\sum_{i=1}^{t-3}(z_i-z_{i-1})l_{t-2-i}
 \right]. \tag{8}
$$
At three this is (6). The partial thresholds needed on the right of (7) are only through three. In the order induction, all calls on smaller graphs include the partial assertions at their own local horizons.

## 3. First entry into the earlier shells

Here are the extra thresholds. At $q=10$ the last number is used **only in the sum** $W_5+W_6$. The others are partial-radius bounds, with the same depth convention as §2.2.

| $q$ | $l_4$ | $l_5$ | $l_6$ |
|---|---:|---:|---:|
| 6 | $14/25$ | | |
| 7 | $101/200$ | | |
| 8 | $451/1000$ | $55/100$ | |
| 9 | $407/1000$ | $5001/10000$ | |
| 10 | $3705/10000$ | $4583/10000$ | $5418/10000$ |

### 3.1. The consecutive-cut inequality at ten

Take $q=10$, $(j,r)=(5,6)$ and $4\le t\le6$. Split $P=E\sqcup T$ into $E=B_{t-3}$ and $T=S_{t-2}$, and write $Z=x(T)=X-w$. Let $R_T$ be the part of $R$ with endpoints in $T$. Summing (6) just over centers in $T$ gives
$$
 Zm+qR_T/2\le Z^2+R_{\rm prev},\qquad
 R_T\le \mathcal B_t:=2y\big[Z(Z-m)+C_{t-1}(z)\big]. \tag{9}
$$
Indeed in $P$ the endpoints in $T$ consume at most $Z^2$, and the other endpoints give exactly the return incidence at the preceding cut. In particular the two cuts cannot choose their incidences independently.

For $0<d\le D$, $\tau\ge0$, define
$$
 H=\min\{2l_2,\ 2y+(1+\tau)2l_3d,\ y+(1+\tau)2l_4d,\ (1+2\tau l_5)d\}.
$$
Then
$$
 \boxed{R+(1+\tau)R_T\ \ge\ V[H-(1+\tau)V].} \tag{10}
$$
To prove it, fix $b\in L$ and split $F=F_b^U$ into $A_b,C_b,E_b$ by endpoints in $L,T,E$, respectively, counting the center in $A_b$. Let $k$ be its first distance to $E$ in $U$, infinity if absent. We show
$$
 F+\tau A_b+(1+\tau)C_b\ge H .
$$

* If $k\le3$, a reached vertex of $E$ and all its successors have score at least one inside $U$, since those successors are in $P$. The two-step closed ball there lies in both balls from $b$ and omits $b$ by girth. Its mass is at least $l_2$ by the partial bound with the center included (or by its own weight at a sink).
* For $k=4,5$, in the induced $L\cup T$ the floor through depth $k-2$ is at least $d$. An exit into $E$ there would contradict $k$. Thus $A_b+C_b\ge2l_{k-1}d$. The vertex reached in $E$ and its successors have combined mass at least $y$ entirely in $P$, counted in both radii at four, in at least one at five. Hence $F\ge A_b+2y$ or $A_b+y$, respectively.
* For $k\ge6$ the same truncation gives $A_b+C_b\ge2l_5d$, and $F\ge d$ by (3) in $U$.

The truncated estimates invoke the **smaller-order** assertions for $L\cup T$, even when the outer cut is only four. This is why use of $l_5$ is legitimate. Multiply by $x_b$ and sum. The $A_b$ terms cost at most $V^2$, the $C_b$ terms exactly $R_T$ before their coefficients, and $\sum x_b F\le V^2+R$. This proves (10).

### 3.2. Rational interval certificate

Proceed in increasing $t$ at the current order. Suppose $W_t\le l_t$, except that at ten and six suppose $W_5+W_6\le l_5+l_6$. In this case $W_6\le l_6$ also. From (4) we have the box
$$
 l_i\le z_i\le1-(1-l_t)\rho^{i-t}\quad(1\le i<t).
$$
Write $a=l_{t-1}$, $b=(ql_t-1)/(q-1)$ for the bounds on $u$. Use $d=1-q(l_t-u)$, adding $q(u-l_5)$ at ten and six. In the actual instance $D\ge d\ge V>0$ since already at $u=a$ the chosen $d$ is at least $a-l_{t-2}$, and $V>0$ by (4).

The following polynomials would have to satisfy the indicated tests.

1. Always $V(d-V)-C_t\le0$.
2. For $q<10$, $d\le2y$, at least one of $V(d-V)+A(2y-d)-C_t$ is nonpositive for $A=V,c_0(d-V)$ by (5).
3. At ten, for each $\tau$, at least one of
$$
 V(h-(1+\tau)V)-(1+\tau)\mathcal B_t-C_t
$$
is nonpositive as $h$ runs over the four entries defining $H$, by (8)–(10).

For $q<10$ split at $u=l_t-y(1-2y)$ clipped to $[a,b]$, using test 2 below and test 1 above. At ten take successive intervals of length $1/1000$ starting at $a$, with $100\tau$ in the following order, then test 1 on the remainder.

| $t$ | $100\tau$ |
|---|---|
| 4 | 265, 240, 210 |
| 5 | 218, 190, 165, 145, 130, 117, 105, 93, 85, 77, 67, 60 |
| 6 | 135, 106, 86, 70, 54, 40 |

Each polynomial on the specified box is strictly positive. For reproducibility, after affine substitution to a unit box write it as $c+\sum_i(a_i u_i+b_i u_i^2)+\sum_{i<k}c_{ik}u_i u_k$. For every vector $v$ with entries $0,1,2$, evaluate
$$
 c+\sum_i(a_i v_i/2+b_i[v_i=2])+\sum_{i<k}c_{ik}v_i v_k/4 .
$$
These are the degree-two tensor Bernstein coefficients by expanding the basis $(1-u)^2,2u(1-u),u^2$ on each axis. The basis is nonnegative and sums to one. The verifier obtains the polynomial from its value at the origin, the half and full axis steps and the pairs of half steps. The minimum over the 87 polynomials at ten is $4392087/24596000000$. For $6,7,8,9$ the minimum over all four cases is $297388397303/11532269700000000$. This contradicts the necessary tests. In particular the Wave 2 scalar profile $(0,1000,1900,2810,3704,4570,5400)/10000$ already fails the new test at four.

For $q=3$ use $2l_2$, and for $4,5$ use the first three partial bounds. In every case $l_j+l_r\ge10001/10000$. This completes the order induction and the unrestricted bare result through ten.

## 4. Width three at every cutoff

Require that in every induced subgraph, with distances recomputed, at each center and each nonempty $B_i$ for $1\le i<r$ there is a sink strongly connected component of that prefix which misses $S_i$ or is contained in its last three shells. A sink component has no arcs to another component within the prefix. This is hereditary and is preserved by adding a sink with arbitrary incoming arcs. If it occurs in a prefix, the new vertex alone qualifies. Otherwise the prefix is unchanged. Thus all smaller-graph calls in §2 are valid, including the extra sink for even $q$.

Only $q\ge11$ remains. Suppose a nonsink fails strictness in (3), so after transfer $W_j+W_r\le1$ and $W_{r-1}\le1/2$. Use $\sigma_i=0$ for $i\le0$, and put
$$
 b_i=\sigma_{i-1}+q\sigma_i-1,\quad e_i=(-b_i)_+,\quad B_i^+=(b_i)_+,\qquad B=\sum_{i<r,\ i\ge1}B_i^+ .
$$
Write $B_i^+=0$ at nonpositive indices. Set $c_{r+1}=0$, $c_i=y(2-[i=r,\ q\text{ even}]-c_{i+1})$. Thus $y\le c_i\le2y$ through $r$ and $c_i\ge2y\rho$ for $i<r$. Solving the recurrence at $b_i=0$ gives $\alpha_i=(1-(-y)^i)/(q+1)$, so by telescoping
$$
 W_j+W_r=1+\Delta+\sum_{i=1}^r c_i b_i,\qquad
 \Delta=\frac{2-(-y)^j-(-y)^r}{(q+1)^2}.
 \tag{11}
$$
In particular $\rho B+\Delta/(2y)\le\sum e_i$.

At a negative error $t$ we have $t\ge3$ by (4). Take the guaranteed component of $B_{t-1}$. It must meet $S_{t-1}$, since otherwise it has internal floor one and mass at most $1/2$, contradicting weighted CH. In the intersected cut write $S,T$ for its masses in shells $t-3,t-2$ (zero for absent shells), so $X=S+T$. Write $e=e_t$ and $b'=B_{t-1}^+$. The floor on $U$ is at least $D=\sigma_{t-1}+e$, hence $e\le X$ by weighted CH. In $P$ the floor is $m=1-qV\ge T-b'$, and $m\le X$ by weighted CH, so $V>0$. From (5),(6) with $d=V+e$,
$$
 e\le\frac{2X(X-m)}{1-m}\le\frac{2X(S+b')}{1-T+b'} . \tag{12}
$$
The last ratio uses monotonicity in $m$ since $X<1$.

### 4.1. Controlling positive errors

We have $\sum e_i\le2W_{r-2}\le\rho$, using $\sigma_{r-1}\ge y/2$ by (4). Thus $B\le1$. If $B\le b\le1$, then $\sigma_i\le(1+B_i^+)y$ for $i<r$, so $X\le(2+b)y$. Summing over negative errors gives
$$
 \sum XS\le y^2[2(r-3)+4b+b^2],\qquad
 \sum Xb'\le y(2B+B^2/2).
$$
For the first inequality $S=0$ at three, and otherwise expand $(1+B_{t-3}^+)(2+B_{t-3}^++B_{t-2}^+)$. For the second, each product of two distinct positive errors occurs at most once. Thus (12) yields
$$
 \left[\rho-\frac{(4+b)y}{1-(1+b)y}\right]B
 \le\frac{2y^2[2(r-3)+4b+b^2]}{1-(1+b)y}-\frac{\Delta}{2y}.
$$
At eleven and twelve, $b=1$ gives $B\le422759/1024870$ and $B\le4349407/12441600$, respectively. Hence use $b=1/2$ in these two cases and $b=1$ above them.

### 4.2. A sharper estimate per cut

Here $\lambda=2-\rho^{j-1}-\rho^{r-1}\ge3/4$ and $c_0\ge1/2$. Check $11\le q<40$ directly. For $q\ge40$, $\rho^{1-j}\ge\exp(19/40)>8/5$ by the cubic Taylor lower bound. Also $2-\rho^j-\rho^r<1$ for $q\ge11$, since $\rho^{q+1}\ge(10/11)^{12}>1/4$ by monotonicity of $(1-1/q)^q$ (differentiate its logarithm).

From (5),
$$
 qR\ge h_m(e):=e[(1-m)+(1+m-qe)_+/2].
$$
Indeed $1-m\ge1-X\ge7/10$. When the bonus is active $qe\le1+m\le13/10$, so $V\ge e/2$. Apply (7) with $s=1$ to $S$ and (6) with the return coefficient reduced to $\lambda$ on $T$. This gives
$$
 (\lambda S+T)m+(2-\lambda)y S+\lambda h_m(e)/2\le X^2.
$$
The left side is nondecreasing in $m$, with slope at least $\lambda S+T-\lambda e/2\ge0$. Replace $m$ by $T-b'$ and use $h_{T-b'}(e)\ge h_T(e)$. Rearranging,
$$
 \lambda h_T(e)/2\le S^2+(2-\lambda)S(T-y)+(\lambda S+T)b'.
$$
For $e\ge E=2y^2$, $h_T(e)\ge h_T(E)+(1-T-y)(e-E)$ by the chord from $E$ to the kink $(1+T)y$ on the concave piece and the linear tail. Also
$$
 \lambda h_T(E)/2=\lambda y^2(3/2-T/2-y)\ge y^2-\lambda y^3B_{t-2}^+/2
$$
since $(3/4)(3/2-3y/2)\ge1$. Substituting the shell bounds gives, also trivially for $e<E$,
$$
 e_t\le 2y^2+\frac{2}{\lambda[1-(2+b)y]}
 \left[(1+\lambda+b)yB_{t-1}^+
 +((2-\lambda)(1+b)+\lambda y/2)y^2B_{t-2}^+
 +(2+b)y^2B_{t-3}^+\right].
$$
The sum of the three coefficients is at most
$$
 K=\frac{8/3}{1-(2+b)y}
 \left[(7/4+b)y+\big((5/4)(1+b)+y/2+2+b\big)y^2\right],
$$
by using $\lambda\ge3/4$ after division. At $11,12,13$ this is $302/363,377/513,2147/2535$, respectively, less than $\rho$, and it decreases thereafter. In (11) the constant cost is at most $2y^2\sum_{t=3}^r c_t\le2y^2(1-3y)$ by the defining recursion. But $\Delta\ge2y^2(q-1)/(q+1)>2y^2(1-3y)$. All other costs total at most $2yKB$, covered by the positive terms $2y\rho B$. This contradiction proves strict closure.


## 5. A local DNN theorem with transitive triangles

Return to $\mathrm{QFree}(q)$ and $\Omega_q^+$. Take $q=3$ or $4$, and write $a=2/q$, $\gamma=1-a$, $\beta=2\gamma/q$. Partition the vertices into two kinds, as follows.

* At a vertex $i$ of the first kind choose any sink $f(i)$ of $D[O(i)]$. Thus $O(f(i))\cap O(i)=\varnothing$. Let $U_j$ consist of all first-kind vertices choosing $j$.
* At a vertex $i$ of the second kind require a probability $p_i$ on $O(i)$ and $\gamma\le b_i\le1$ such that
$$
 q(1-b_i)+b_i(p_i^\top M)_k\le2\quad(k\in O(i)),\qquad
 b_i p_i(I(k))\le\gamma\quad(k\notin O(i)\cup\{i\}).
$$

**Theorem.** These hypotheses suffice for level one. In particular every sinkless graph with acyclic out-neighborhoods is covered, and the first kind alone suffices whenever each neighborhood has even one sink. The fibers need no independence condition.

Keep the original penalty, writing $v^{\otimes2}=vv^\top$,
$$
 P=\frac\gamma2\sum_j(e_j-\mathbf1_{U_j})^{\otimes2}.
$$
Include empty fibers. At a first-kind vertex put $j=f(i)$ and $T_i=O(i)\cap U_j$. Use row $a e_i^\top+\gamma e_j^\top$ if $T_i$ is empty. Otherwise use
$$
 Q_{i,:}=(a-\beta)e_i^\top+\gamma e_j^\top+\beta p_i^\top,\qquad
 p_i^\top M_{T_i}\le(q/2)\mathbf1^\top , \tag{13}
$$
where $p_i$ is a probability on $T_i$ extended by zero, and $M_{T_i}$ denotes restriction to that set. Such a probability exists by finite minimax. For any probability $z$ on $T_i$,
$$
 \min_v(M_{T_i}z)_v\le z^\top M_{T_i}z
 \le q/2+(1-q/2)\|z\|^2\le q/2
$$
because each unordered pair carries at most one arc. The polytope has rational data, so a rational probability can be chosen. At a second-kind vertex use $(1-b_i)e_i^\top+b_i p_i^\top$.

Here is the complete check in doubled off-diagonal budget. Write $W=QM$. The rows are nonnegative with sum one. Diagonal hits come only from the self mass by girth, and the penalty diagonal is $\gamma$ on the first kind and $\gamma/2$ on the second. They fit. The doubled off-diagonal penalty is $-\gamma$ on a chosen arc, $+\gamma$ between two members of one fiber, zero otherwise.

On a first-kind chosen arc the hit is $2+\gamma$ since all of $T_i$ point to $j$. A direct arc into $T_i$ costs at most $q(a-\beta)+\beta q/2=2-\gamma$. On any other direct arc the hit is at most two since $j$ cannot point into $O(i)$. Second-kind direct hits are bounded by hypothesis. A reverse hit on a direct arc would close a walk of length at most three.

Off the diagonal and the arcs only two-step hits remain. For the first kind, $O(j)$ is disjoint from $O(v)$ for every $v\in T_i$ since $f(v)=j$ is a sink in $O(v)$. Hence each hit is at most $q\gamma$ in either kind. This costs one per direction at three, or two in at most one direction at four. Within a fiber $j$ cannot point to a member, so a nonarc hit is at most $q\beta=2\gamma$. Including the positive penalty, two directions at three cost at most $5\gamma\le2$, and one at four at most $3\gamma\le2$. The fiber is full by the common successor. This proves (1). In particular it is the row redistribution in (13) that repairs internal fiber arcs. Leaving the original row unaltered on such an arc would cost $2+\gamma$.

For a simple second-kind test take $b_i=2\gamma$ and choose $p_i$ with $(p_i^\top M)_k\le q/2$ on $O(i)$ and $p_i(I(k))\le1/2$ outside. Two nonadjacent successors with disjoint successor sets suffice by the uniform distribution. Larger supports can work even when no such pair is specified.

**Mixed example.** Use layers modulo three with hubs $h_{t,a}$ ($0\le a<3$) and ring vertices $v_{t,k}$ ($k$ modulo six). Every hub points to the six vertices of its ring. Each $v_{t,k}$ points to $v_{t,k+1}$ and $h_{t+1,\lfloor k/2\rfloor}$. All vertices communicate. Cycles within a layer take six steps and a cycle traversing layers needs at least six. The degrees are non-Eulerian. Hubs have no local sink and use uniform ring probabilities, with direct bound $(1+q)/6$ and external mass at most $2/6$. The ring vertices choose the indicated hub and each selected fiber contains an arc. All these checks persist upon replacing every vertex by $n$ independent copies and arcs by complete joins, using a fixed representative of each chosen hub and uniform probabilities on the enlarged rings. The number of transitive triangles is $\Theta(n^3)$ by the complete joins along each original transitive triangle.

## 6. Short walks at arbitrary cutoffs

Write $h=\lceil q/2\rceil$ and $\theta_k=2$ for $1\le k\le\lfloor q/2\rfloor$, with $\theta_h=1$ when $q$ is odd. Thus $\sum_{k=1}^h\theta_k=q$. A lone hit coming from a walk of length $k\le h$ is allowed doubled budget $\theta_k$. Opposite such walks require odd $q$ and both lengths $h$, in which case both orientations of the Boolean mask hold.

### 6.1. A branching criterion allowing sources

Suppose $q\ge5$, the graph is sinkless, and no arc has an alternative directed walk of length $2,\ldots,h+1$ with the same endpoints. At each vertex choose a walk $i=i_0,i_1,\ldots,i_{h-1}$. When $|O(i)|>1$ require also a second successor $v\ne i_1$ with
$$
 O(v)\cap\bigcup_{k=0}^{h-1}O(i_k)=\varnothing .
$$
These conditions suffice for level one. They hold in particular if the underlying undirected girth exceeds $h+2$. Indeed an alternative walk gives an undirected cycle of length at most $h+2$, and a common target of the two branches would do the same by the two paths starting along different edges. All relevant walks are simple by directed girth.

Put $w_h=0$, $w_{k-1}=(\theta_k-w_k)/q$ for $k=h,\ldots,2$, and
$$
 g=\sum_{k=1}^{h-1}w_k,\qquad b=1-g,\qquad
 \delta=b-2/q=(g-w_1)/q .
$$
The recursion gives $0<w_k\le2/q$ for $1\le k<h$, and $g\le(q-2)/q$ by summing $qw_{k-1}\le\theta_k$. The identity for $\delta$ follows by summing the hit equations. In particular $0<\delta$ and $w_1+\delta\le g$.

Use $Q_i=b e_i^\top+\sum_{k=1}^{h-1}w_k e_{i_k}^\top$ at outdegree one. At higher outdegree move $\delta$ from $i$ to $v$. Define a matrix $F$ by the rows
$$
 F_i=e_{i_1}^\top\quad\text{at outdegree one},\qquad
 F_i=(w_1e_{i_1}^\top+\delta e_v^\top)/g\quad\text{otherwise}.
$$
Use $P=(g/2)(I-F)(I-F)^\top$. Each row of $F$ has mass at most one, so its penalty diagonal is at most $g$. On a direct arc the hit at outdegree one is $qb+w_1=2+g$ and the excess at higher outdegree is precisely the extra direct mass $w_1$ or $\delta$ on the indicated edges, zero elsewhere. The terms $-g(F+F^\top)$ in $2P$ pay these excesses.

Indeed the sets $O(i_k)$ are pairwise disjoint, since a repeated target would shortcut a walk of length between two and $h$ (a return to an earlier walk vertex is excluded by girth). The extra branch is disjoint by assumption. Hence at lengths $2,\ldots,h$ the main hits are at most $\theta_k$, with the mass $w_k$ included at the next walk vertex. The extra branch costs only $q\delta<1$ on two-step hits. The preceding opposite-walk rule pays all such hits. Finally a positive off-diagonal entry of $FF^\top$ implies a common successor, so the pair is full. No walk of length at most $h$ connects it in either direction, since appending the common last edge gives an alternative walk to the shared target. Its doubled penalty is at most $g$. This proves the criterion.

### 6.2. Multiple fiber squares and their limitation

For all $q\ge3$ suppose one can choose successors $f(i)$ so the sets $O(f^k i)$, $0\le k<h$, are pairwise disjoint along each walk. Put $x_k=\theta_{k+1}/q$ for $0\le k<h$, and let $F_k$ have row $i$ equal to $e_{f^k i}^\top$. Use
$$
 Q=\sum_{k=0}^{h-1}x_k F_k,\qquad
 P=\frac12\sum_{k=1}^{h-1}x_k(I-F_k)(I-F_k)^\top . \tag{14}
$$
This works if $f$ is a permutation. More generally it works if each distinct pair colliding under any $f^k$, $1\le k<h$, is full and has no walk of length at most $h$ between it in either direction. Indeed the diagonal totals are one. Direct masses beyond the diagonal cancel against the negative terms. Each remaining adjacency hit has budget $\theta_{k+1}$ by disjointness, and the collision penalties cost at most $\sum_{k>0}x_k<1$ in doubled budget. This includes cycle covers even with arbitrary other arcs satisfying the disjointness condition.

There is a real obstruction to dropping the collision condition from this formula. Into vertex zero of a directed cycle longer than $q$ feed two disjoint paths $a\to u\to0$, $b\to v\to0$, with no other edges. All successor choices are forced, and the graph is free of transitive triangles and of short alternative paths. The pair $a,b$ is missing even in twin. For $q\ge5$ the $k=2$ square contributes $x_2>0$ in doubled budget and no negative term is available there. Thus (14) fails. The graph itself satisfies §6.1. This distinction is important for using longer fibers.


## 7. Dense cores and adversarial duals

### 7.1. A quantitative certificate for arbitrary core perturbations

Fix $q\ge3$, $d\ge1$, $N=qd+1$. The induced core on $\mathbb Z_N$ has steps $1,\ldots,d$. Partition the other vertices into groups $G_j$, possibly empty, with the following rules.

* Each member of $G_j$ points to $j$. All entrances from the core to that group must start at $z_j=j-2d$.
* Pairs across $G_i,G_{i+d}$ are full in the plus mask.
* All remaining arcs from outside the core are arbitrary subject to $\mathrm{QFree}(q)$ and the rules above.

Then $c^*\ge1$ for both masks. It is exactly one if every exterior vertex has at least $d+1$ core targets, and strictly larger otherwise. In the equality case the only nonzero symmetric PSD nonnegative matrices attaining equality in (2) at one are positive multiples of the padded all-ones core block.

Keep $x_k$ from (14) and write $\gamma=\sum_{k>0}x_k$, $p_j=j-d$. For core rows use $Q_i=\sum_{k=0}^{h-1}x_ke_{i+kd}^\top$. Each row of $G_j$ copies $Q_{p_j}$. On the core set
$$
 P_0=\tfrac12\sum_{i\in\mathbb Z_N}\sum_{k=1}^{h-1}x_k(e_i-e_{i+kd})^{\otimes2},\qquad
 D_j=\tfrac12\sum_{k>0}x_k(e_{p_j}-e_{p_j+kd}).
$$
Here and below $i$ runs over **all** core positions and $k>0$ means $1\le k<h$. Use $P_0$ as the core block, $D_j$ as each core-to-$G_j$ column, and all ones within each group, zero between different groups. For $X$ the Gram matrix of vectors $v_u$, write $D_jv=\sum_i(D_j)_i v_i$. Completing squares and applying weighted Cauchy–Schwarz gives
$$
 \langle P,X\rangle\ge
 \sum_j\left\|\sum_{g\in G_j}v_g+D_jv\right\|^2+
 \frac{1-\gamma/2}{2}\sum_{i\in\mathbb Z_N}\sum_{k=1}^{h-1}x_k\|v_i-v_{i+kd}\|^2 . \tag{15}
$$
Indeed $\sum_j\|D_jv\|^2\le(\gamma/2)\langle P_0,X_{CC}\rangle$ since $p_j$ runs through the core. In particular $P$ is PSD. The verifier uses the exact leftover variance as further squares.

**Entries.** In a core row $i$, adjacency hits on core offsets $kd+1,\ldots,(k+1)d$ have size $\theta_{k+1}$, witnessed by walks of length $k+1$. The direct extra masses at $kd$, $k>0$, cancel against $2P_0$. The diagonal costs $x_0+\gamma=1$. Opposite hits obey the rule at the start of §6.

For $g\in G_j$, the doubled correction $2D_j$ cancels the direct masses of its copied row except at $p_j$, where the total is $x_0+\gamma=1$. The interval $[p_j,j-1]$ is full against $g$ by the common target $j$. The other hits there are at most two. No core row from this interval can hit $g$, since its sampled positions $i+kd$ miss $z_j$. In coordinates relative to $j$, these positions range from $-d$ to $(h-1)d-1$, which excludes $-2d$ modulo $N$. The hit at $j$ is two by the direct edge. All remaining adjacency hits from $g$ into the core are witnessed by walks via $j$ of the indicated length. A core row can hit $g$ at most once through the single allowed entrance, also along a genuine walk. Opposing hits therefore fit.

Between exterior groups the sampled positions of a row in $G_i$ can hit a vertex in $G_j$ only via $z_j$. Positions with $k\ge1$ give genuine walks via $i$. The exceptional position $p_i=z_j$ requires $j=i+d$, and costs two on a full pair. There is no opposite hit since $p_j=i$ and $(i-2d)-i$ modulo $N$ equals $(q-2)d+1>(h-1)d$. Within $G_i$ the entrance $i-2d$ cannot occur among $p_i+kd$, so there are no hits and the unit square fits. This proves (1).

By (2), the objective gap $\langle X,\Omega\rangle-\sum y_i$ dominates the whole right side of (15). In particular the $k=1$ differences force all core vectors equal at equality, since $\gcd(d,N)=1$. Then each exterior group sums to zero and nonnegative inner products force its vectors individually zero. The core is a full clique since the two cyclic step distances in units of single positions sum to $qd+1$, so one is at most $\lfloor q/2\rfloor d$ or both are at most $hd$ in the odd case. For $X=\mathbf1_C\mathbf1_C^\top$ the core rows have floor the minimum of $N$ and all $q|O(g)\cap C|$ over exterior $g$. This yields exactly the equality criterion (with the empty exterior allowed). In the other case the gap has strictly positive minimum on the compact allowed set $\operatorname{tr}X=1$, while $\sum y_i$ is bounded there. Equation (2) then gives some level above one.

**Strong examples.** Take every $G_j$ a directed cycle of length $q+1$, all entrances $z_j\to G_j$, and all joins $G_j\to G_{j+a}$ for $1\le a\le d$. Use either all core targets $[j-d,j]$ for each member or just $j$. Label a core vertex by itself and $G_j$ by $j-d$ modulo $N$. Every arc advances by $0,\ldots,d$. A cycle of length at most $q$ would use only zero steps. The only cycles using zero steps are internal to groups, since no zero step goes from the core to a group. This proves girth, and communication follows via the core. Every out-neighborhood contains a directed cycle, including those of core vertices. In the full-target version the core indegree is $d+(d+1)(q+1)$ and outdegree $d+q+1$. For fixed $q$ and increasing $d$ the core alone contributes $\Theta(N^3)$ transitive triangles by ordered pairs of forward offsets, and the total order is $(q+2)N$. This gives dense non-Eulerian instances in the equality case.

A simple additional bound for the D83 type of hybrid is useful. Suppose the graph partitions into roots $R$ of size $n$, a private clique $D$, and two more cliques $E,C$, with all within-$R$ entries at least $1/2$. Assume each root points only into $D$ and every private vertex receives from at most one root. For $q=3$ use every row uniform on roots, scaled by $c=4n/25$. The unscaled column bounds on the four cells are $\beta=(1,3,0,0)/n$. Lift the cell matrix
$$
 \operatorname{diag}(a)-c\,\operatorname{Sym}(\mathbf1\beta^\top),
 \qquad a=(1/2,1,1,1),
$$
by duplicating its rows and columns as the penalty. This pays even with zero cross budgets. It is PSD since after diagonal scaling the subtracted operator has largest eigenvalue at most $c(5+\sqrt{55})/(2n)<1$. Indeed for $u_i=1/\sqrt{a_i}, v_i=\beta_i/\sqrt{a_i}$, the maximum of $(u^\top z)(v^\top z)$ on the unit sphere is at most $(u^\top v+\|u\|\|v\|)/2$ by expanding the square of the sum of the two normalized vectors. This application of the earlier block test tolerates arbitrary perturbations preserving the four cell conditions, including nonconstant dual entries throughout the core.

### 7.2. Exact search on twisted attachments

I also tested a restricted dual family directly. For $q=3,4$ use the core above with $d=2$. For marks $j=0,s$, $1\le s<N$, attach a directed ring of $q+1$ new vertices and a further vertex $t_j$. The core vertex $j-4$ points to the entire ring. Each ring member points to $j$, and in the wide variant also to $j-1,j-2$. Its first member points to $t_j$, whose targets are $j,j+1,j+2$. All indices on the core are cyclic. Both marks use the same variant. The verifier checks girth and strong connectivity for each graph. These vary the side attachment of the D84 construction, including an entrance to a cyclic neighborhood.

For each graph use
$$
 X(\xi)=bb^\top+\xi aa^\top,\qquad
 0\le\xi\le\min_{a_i a_k<0}\frac{-b_i b_k}{a_i a_k}.
$$
This is the whole entrywise nonnegative interval on this PSD ray. The values of $b$ on the core, rings and further vertices are $(u,v,1)$ for
$$
 (u,v)\in\{(1,1),(q,1),(q^2,1),(q^2,q),(q^5,1)\}.
$$
Use $a=q(e_k-e_{k+1})$ on the core for all cyclic $k$, and on each ring take $\epsilon(q,1,\ldots,1)$ with $-\epsilon$ on $t_j$, for both global signs $\epsilon=\pm1$. Thus positive parameters give genuinely nonconstant core blocks.

In each row the floor is the minimum of affine functions $b_i(Mb)_j+\xi a_i(Ma)_j$. The program tests the endpoints and every interior intersection of distinct nonparallel functions in the same row. Between them both cost and total floor are affine, so comparison at a fixed ratio follows throughout by linear interpolation. Across 2,280 rays and 22,216 endpoint or intersection evaluations the minimum plus-mask ratios with positive total floor were $975677/970137$ at three and $42575939/42522624$ at four. These bounds apply only to the displayed rays. The all-dual result in §7.1 uses the primal argument.

## 8. Reproduction and relation to earlier work

Run from this directory.

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error verify_astra_w3_4.py
~~~

The program uses integers and rational arithmetic. It verifies the interval proof, the width-three numerical inequalities, mixed fibers, branching walks, the failed grand-fiber construction, both strong core variants, and the stated continuous families of dual probes. The matrix checks form the doubled plus mask directly and check every entry after clearing denominators. The proofs establish the results for unbounded graph families and parameter ranges.

The local starting points were [Wave 2 #1](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md), especially the fiber squares, ball induction, return inequalities and width calculation, and [Astra U2](../astra_u2_allq_master_ccq_and_dnn/report.md) for signed core contrasts and the D84 separation. Sections 2 and 4 retain their conventions. Equations (9)–(10) supply the joint constraint missing from the scalar profile at ten. All conclusions here are mathematical arguments with exact Python checks.


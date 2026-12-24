# Closure Strike 2 · Positive kernels, parabolic envelopes, Abelian sumsets and power balls

## [OPEN] Scope and conventions

I do not have a proof or counterexample for unrestricted PKER at either target, for the strong statement on arbitrary posets, for the parabolic envelope on arbitrary QFree(3) or QFree(4) digraphs, or for PB($k$) on unrestricted graphs at all radii. In particular this report does **not** establish unrestricted CH(3), CH(4) or CH($q$). The conditional Lean implications still require their hypotheses.

| Status | Result | Scope |
|---|---|---|
| [PROVED] | C1-3(*) and the coefficient-two inequality (5) | All finite Abelian groups, including mixed nonperiodic inputs. The graph consequences are unweighted PKER for every $c>1/2$ and PE at orbit-constant weights for two-type Cayley graphs. See §4. |
| [PROVED] | Pure unweighted PB($k$) | Both degrees exactly three, every $k\ge2$. At least one qualifying root in each direction. See §5. |
| [PROVED] | StrongQuadSionPE | All finite interval orders, all crowns as defined in §2.4, and their substitution closure. This includes all Ferrers staircases and yields PE for every weighted tournament on at most six vertices. See §2. |
| [PROVED] | Kernel rigidity and PE transfer | Powers of cycles through a vertex of tight outdegree, and cyclic blocks under the actual two-ball hypotheses of §3. See §§1.1 and 3. |
| [OBSTRUCTION] | Affine degree tests | Three exact zero moments coexist with unequal degrees and nonzero residuals, even on strongly connected QFree(4) graphs at both parameters. See §1.2. |

[PROVED] here describes mathematical proofs or explicitly delimited finite calculations. The new arguments have not been formalized. Section 6 gives replay counts and the Lean interfaces.

[PROVED] Use finite loopless oriented graphs. QFree($Q$) means no directed cycle of length at most $Q$. Write $A$ for adjacency, $H$ for the zero-one relation of walks of length one or two, $N=H-A$, $U=A-A^\top$, $E=A+A^\top-(H+H^\top)/2$ and $M(c)=E+cU$. Write $p_i=d_i^+$, $q_i=d_i^-$, $s_i^\pm$ for the two degrees of $N$ and $t=2c$. The residual
\[
 R_i=s_i^++s_i^--(t+1)p_i+(t-1)q_i=-2(M(c){\bf1})_i
\]
has sum $2|H|-4|A|$. The pointwise equation is $R=0$. PE at weight $w\ge0$ means
\[
 \sum_i w_i |(Uw)_i+\theta(Ew)_i|\ \ge\ (1+\theta^2/4)w^\top Ew
 \qquad(-2\le\theta\le2).
\]
For $0<\theta<2$ put $c=1/\theta$ and $s=(2c+1)/(2c-1)$. With $r=M(c)w$ and $S_\pm=\sum_i w_i\max(\pm r_i,0)$ the inequality is equivalent to $S_+\le s^2 S_-$, since $w^\top Ew=S_+-S_-$ and the left side is $\theta(S_++S_-)$. Equivalently some $w\le y\le s^2w$ satisfies $y^\top r\le0$, by minimizing separately at each coordinate. Reverse arcs for negative $\theta$ and use continuity at the endpoints and zero. These are the conventions of the two supplied Lean modules.

## 1. Irregular positive kernels

### [PROVED] 1.1. A cycle power through a tight vertex isolates the whole power

Suppose $c>1/2$. Let $v_i$ be distinct vertices indexed cyclically modulo $h$, with all arcs $v_i\to v_{i+j}$ for $1\le j\le k$, where $k\ge1$. Allow arbitrary extra vertices and arcs. Suppose $R_i\le0$ on the cycle, and one cycle vertex has **total** outdegree $k$. Then the cycle is an isolated component and its only arcs are exactly the indicated power. This works already under QFree(2).

**Proof.** No digons gives $h>2k$. At any cycle vertex $v_i$ we have $q_i\ge k$ and $s_i^-\ge k$. For the latter, list the other cycle vertices starting just after $i$. The first one sending an arc to $v_i$ is at offset at least $k+1$. Its $k$ immediate predecessors in this list send arcs to it and none to $v_i$. At a vertex with $p_i=k$ the next $k$ vertices after its out-neighbors give $s_i^+\ge k$. Thus
\[
 2k\le s_i^++s_i^-\le(t+1)k-(t-1)q_i\le2k .
\]
It follows that $q_i=k$ and that the entire forward two-ball consists of offsets $1,\ldots,2k$. Every successor of $v_{i+k}$ lies in this ball. Offsets $1,\ldots,k-1$ would make digons and offset $k$ a loop. Hence $p_{i+k}=k$.

Call indices of outdegree $k$ low. The finite nonempty low set is invariant under both shifts $\pm k$. Every gap between consecutive low indices is at most $k$. If a non-low index exists, choose one, $j$, with least forward distance $d$ to the next low $b$, so $1\le d<k$. As $b-k$ is low, the out-neighbors of $v_j$ all lie in the window $b-k+1,\ldots,b+k$. Those before $j$ would make digons. An extra out-neighbor $u$ must therefore satisfy $j+k<u\le b+k$ in this window. It has indegree greater than $k$, hence is non-low. But $b+k$ is low and $b+k-u<d$, a contradiction. Now all vertices have both degrees $k$, exhausting their incident arcs. $\square$

[PROVED] In particular, if every out-neighborhood is a consecutive forward interval starting with the next vertex in one cyclic order, a kernel is regular after discarding isolated vertices. Indeed $p_i=0$ implies $q_i=0$ by the equation, and removing isolated vertices preserves the interval condition. Use $k=\min p_i$ on the remaining vertices. This also applies with arbitrary extra chords whenever the indicated cycle power is present through a vertex of outdegree $k$.

### [OBSTRUCTION] 1.2. Three simultaneous global moments cannot force Eulerianity

For **each** $t=2,3$ there are strongly connected QFree(4) graphs with
\[
 \sum R_i=\sum p_i R_i=\sum q_i R_i=0,\qquad p\ne q,\quad R\ne0 .
\]
Consequently every test with a single affine function of the two degrees vanishes, even simultaneously. This refutes only that weakening. The examples are not kernels.

**Construction and check.** A list of sizes denotes independent cells with complete joins to the next cell around the list. In a cell of size $n_i$ the degrees are $n_{i+1},n_{i-1}$ and the strict second degrees are $n_{i+2},n_{i-2}$. Use the four blocks
\[
 A=(2,144,2,156,3,144),\quad C=(2,2,2,3,3),\quad D=(2,3,2,2,2),\quad B=(50,51,50,50,50).
\]
Inside the first cell of $B$ put a cyclic list $(10,10,10,10,10)$. Its two internal degrees and two internal strict second degrees all equal 10. Mixed paths are already covered by the complete joins, so in that cell both degrees gain 10 and $R$ is unchanged. Direct summation gives the triples in the displayed order of moments.

| $t$ | $A$ | $C$ | $D$ | $B$ |
|---|---|---|---|---|
| 2 | $(127208,3756,552)$ | $(-2,-17,3)$ | $(0,-6,2)$ | $(0,-1650,-1450)$ |
| 3 | $(127208,5016,2832)$ | $(-2,-22,8)$ | $(0,-8,4)$ | $(0,-2200,-1900)$ |

Replace $A$ by $A'$ with every size multiplied by $S=2000$, scaling the triple by $S^2,S^3,S^3$ respectively. Take a disjoint union of $A',C,D,B$ with multiplicities
\[
 750(1,\ 63604 S^2,\ d S^2,\ b S^2),\qquad
 (d,b)=\begin{cases}
 (8985152/15,644698/375)&t=2,\\
 (1175801/10,874099/250)&t=3 .
 \end{cases}
\]
All multiplicities are integers. Substitution gives the zero triple. Use five copies of this union as cells of a directed 5-cycle with complete forward joins. If each union has $L$ vertices, $p,q,s^+,s^-$ each gain $L$, preserving $R$ and the zero moments. Every cycle either lies in one block or uses at least five forward steps. The joins give strong connectivity. The original unequal degrees and nonzero residuals persist. The orders are respectively $116758163302500000$ and $44013370822500000$. Adding the same number of isolated vertices to the unions before joining also makes all degree ratios as close to one as desired.

### [PROVED] 1.3. Arbitrarily many layers with independent, unbounded clone sizes

Take $h>Qd$ cyclic layers, with the same $n$ types in every layer. A triple $(i,j,u)$ installs a complete join from type $i$ to type $j$ at offset $u\in[0,d]$. Zero shifts strictly increase the type. Thus a short closed walk could use only zero shifts, which is impossible. Allow **independent** positive numbers $x_{i,l}$ of twins of type $i$ in layer $l$. The graph uses integers, and the weighted statement allows positive real total weights in the cells. For the three mask families in the table and the two requested pairs $(Q,c)$, every kernel of this form is Eulerian in the unweighted case and has zero skew image in the weighted case. Neither the layer count nor the ratios of cell sizes are bounded. The same conclusion holds at either $c$ for $h>2d$, with QFree($Q$) guaranteed when $h>Qd$. Masks count labeled arc choices.

| Types | $d$ | Zero-shift choices | Positive-shift choices | Masks |
|---|---|---|---|---:|
| 2 | 3 | any forward subset | all subsets | 8,192 |
| 3 | 1 | any forward subset | all subsets | 4,096 |
| 4 | 1 | fixed transitive tournament | all subsets | 65,536 |

Form $a_{ij}$ by counting shifts and $b_{ij}$ by counting the union of shifts and composable two-step sums, **deduplicated**. There is no wrap in these counts. Summing the kernel equations over the cyclic layer index for each type replaces every shifted cell weight by its total $x_i=\sum_l x_{i,l}>0$. For vectors constant across layers the same matrices give the entire test. The zero-frequency kernel and skew tests are
\[
 [2(a+a^\top)+t(a-a^\top)-b-b^\top]x=0,\qquad
 \text{zero total skew imbalance in each type}\ \Longleftrightarrow\ (a-a^\top)x=0 .
\]
For each singular matrix the verifier enumerates positive one-dimensional kernels on all nonempty column supports, extended by zero. This is complete. Normalize any nonnegative null vector to sum one. If its support has nullity greater than one, perturb in a nonzero zero-sum kernel direction to the two endpoints of nonnegativity. The original vector is a convex combination of these smaller-support points. Induction gives the stated generators. A strictly positive solution exists exactly when the supports cover all coordinates. The skew matrix annihilates every generator in each such case.

| $t$ | masks | singular | positive | with multiple rays | rays in positive cases | non-Eulerian |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 77,824 | 8,173 | 119 | 96 | 241 | 0 |
| 3 | 77,824 | 4,780 | 119 | 96 | 241 | 0 |

**All other frequencies.** Only the 119 positive masks per parameter can occur, even with unequal cell weights across layers. For such a mask let $a(z)_{ij}$ be the sum of $z^u$ over its shifts from $i$ to $j$ and $b(z)_{ij}$ the corresponding sum over the deduplicated two-ball. Use $a^*(z)=a(z^{-1})^\top$ and similarly for $b$. Define
\[
 D(z)=z^{2d}\big((2+t)a(z)+(2-t)a^*(z)-b(z)-b^*(z)\big),\qquad
 V(z)=z^{2d}(a(z)-a^*(z)).
\]
One may decrease $d$ here to the largest used shift, or zero for an empty mask. For $z^h=1$ take the vector $\widehat x_i(z)=\sum_l z^{-l}x_{i,l}$. A forward offset $u$ multiplies it by $z^u$, and an incoming offset by $z^{-u}$. Thus $D(z)\widehat x(z)=0$. It suffices to prove that the matrix obtained by stacking $V(z)$ below $D(z)$ has the same rank as $D(z)$, since it then has the same null space. This forces every frequency of the skew image to vanish. Inversion follows by summing $z^{l-j}$ over the $h$ distinct roots, which gives $h$ if $l=j$ modulo $h$ and zero otherwise by the geometric sum.

For each minor size $k=1,\ldots,n$, let $a_k$ be the polynomial gcd over the rationals of the $k$-minors of $D$, and $b_k$ the analogous gcd for the stack. The gcd is zero when all the minors vanish identically. Vanishing of a gcd at a point is equivalent to simultaneous vanishing of the corresponding minors, by the Euclidean algorithm. We need $a_k(z)=0\Rightarrow b_k(z)=0$ on the unit circle. For $a_k=0$ check $b_k=0$. Otherwise any such root also lies in the reversed polynomial of $a_k$, because conjugation sends $z$ to $1/z$. Compute $g$ as the gcd of $a_k$ and its reversal. A constant $g$ finishes the test. For nonconstant $g$, repeatedly divide it by $\gcd(g,b_k)$, requiring a positive degree drop until constant. This proves every possible root is shared, without needing an order bound on $z$.

For each parameter the verifier checks **291** mask and minor-size pairs. In 61 both gcds vanish identically, in 50 the reversal gcd is constant and in 180 all candidate roots pass the shared-root test. These exact polynomial checks work for the entire unit circle. The mask and ray counts above concern the zero frequency. No inference is made about masks outside these three lists.

## 2. The strong poset statement

### [PROVED] 2.1. Normalization and a repair of the unit-weight reduction

Write $x>y$ from top to bottom in a finite strict order $P$, and $i\parallel j$ for distinct incomparable vertices. Put $N_i=\{j:j\parallel i\}$. The cone $\mathcal R(P)$ consists of skew $C$ vanishing on comparisons with $C_{xz}\ge C_{yz}$ whenever $x>y$ and $z\in N_x\cap N_y$. Let $w_i>0$, $W=\sum_iw_i$, $s\ge1$, $L=1+s$ and $M\in[0,LW]$. The empty case uses the empty measure. Otherwise write $m_i=Lw_i p_i$, $r=1/L$ and $\mu=M/(LW)$. The requirements of **StrongQuadSionPE** are
\[
 0\le p_i\le1,\quad \sum_i w_i p_i=\mu W,\quad
 \sum_{i\in U} w_i(p_i-\mu)\le0\quad(U\text{ upward closed}),\qquad
 -m^\top Cw\ge0\quad(C\in\mathcal R(P)),
\]
and, writing $z=w-m$,
\[
 Q_P(m):=\sum_{x>y}(m_yw_x-sm_xw_y-w_xw_y)
 \ \ge\ \tfrac12\sum_i z_i^2-\tfrac12(M-W)^2.
\]
Subtracting the quadratic lower bound from $Q_P(m)$ gives
\[
 L^2\left[\sum_{\{i,j\}:\ i\parallel j}w_iw_j(p_i-r)(p_j-r)
 -\sum_{x>y}w_xw_y p_x(1-p_y)\right]. \tag{1}
\]
Indeed the square difference adds all unordered products $z_i z_j$ to $Q_P$, and each comparable term reduces to $m_x(m_y-Lw_y)$. Call $p$ efficient if $p_x(1-p_y)=0$ on every comparison.

**Unit weights suffice.** The independent-twin Cauchy–Schwarz step in Cycle 3, §1.2(3), only bounds the square of a sum divided by the clone count. This is insufficient for the required merged square. Instead, for $w_i=n_i/D$ replace $i$ by a **chain** of $n_i$ vertices of unit weight. Use total mass $DM$ and sum the resulting masses on each chain, dividing by $D$. The box and total pass directly. A union of full chains above an up-set is an up-set, and lifting $C$ constantly between chains and by zero inside preserves the cone inequalities. In (1) all external terms divide by $D^2$ and aggregate exactly by bilinearity. All internal terms are nonpositive comparison terms. Dropping them preserves the lower bound. For real $w$ approximate by positive rationals with $\mu$ fixed and take a convergent subsequence of the $p$ vectors in the unit cube. All inequalities pass to the limit for every fixed up-set and every fixed $C$, using the same subsequence. The converse is specialization.

### [PROVED] 2.2. A sufficient criterion on incomparable pairs

Suppose $p$ is efficient and has the prescribed mass and box. On incomparable pairs choose symmetric real numbers $\alpha_{ij}=\alpha_{ji}$. Assume for each $i$ that

* $\alpha_{ix}\le\alpha_{iy}$ whenever $x>y$ in $N_i$,
* $d_{ij}=w_j(p_j-\alpha_{ij})$ sums to zero on $N_i$ and has nonpositive sum on every up-set of $P|N_i$.

Then $p$ meets all the strong requirements. The incomparable sum in (1) is at least
\[
 \tfrac12\sum_i\sum_{j\in N_i}w_iw_j(\alpha_{ij}-r)^2 . \tag{2}
\]

**Proof.** A zero-total row with nonpositive up-set sums pairs nonnegatively with any function increasing downward. Subtract its minimum and express the rest as a nonnegative sum of nested down-set indicators using consecutive differences of sorted values. Apply this to $C_{ij}$ as a function of $j$, using skew-symmetry and the cone condition. Thus
\[
 -m^\top Cw/L=\sum_i w_i\sum_{j\in N_i}w_jp_j C_{ij}
             =\sum_i w_i\sum_{j\in N_i}d_{ij}C_{ij}\ge0,
\]
since the symmetric part cancels. For an up-set $U$, sum the row inequalities on $U\cap N_i$ with multipliers $w_i$. By symmetry and zero row sums the result is
\[
 \sum_{j\in U}\sum_{i\parallel j}w_jw_i(p_j-p_i)\le0 .
\]
Add comparable pairs. Internal pairs cancel and a comparison through the boundary has $j>i$, so $p_j\le p_i$ by efficiency. This gives $W\sum_{j\in U}w_j(p_j-\mu)\le0$. Finally, in twice the incomparable sum in (1) replace $p_j-r$ by $\alpha_{ij}-r$ using row totals. By symmetry replace the other factor $p_i-r$ by $\alpha_{ij}-r$ for a lower bound, using the down-set test with the function $\alpha_{ji}-r$ in row $j$. This proves (2). $\square$


### [PROVED] 2.3. All finite interval orders, including every Ferrers staircase

Represent vertex $i$ by a nonempty closed interval $I_i=[a_i,b_i]$ with integer endpoints in $[0,D]$, ordered by $x>y$ iff $a_x>b_y$. Relabel the finitely many distinct endpoints in order to get this normalization.

**Construction.** Fix any nonincreasing $g:\{0,\ldots,D\}\to[0,1]$. On a nonempty integer interval $J$ define $T_i J=J\cap I_i$ when nonempty, and $T_i J=J$ otherwise. If every update fixes $J$, set $H(J)=g(\min J)$. Otherwise set
\[
 H(J)=\frac{\sum_{i:T_i J\ne J} w_i H(T_iJ)}
              {\sum_{i:T_i J\ne J} w_i}.
 \tag{3}
\]
Every proper update reduces the number of integer points. Thus (3) is a finite recursion with $0\le H\le1$ and $TH=H$, where $Tf(J)=\sum_i w_i f(T_iJ)/W$. Use
\[
 p_i=H(I_i),\qquad \beta_{ij}=H(I_i\cap I_j),\qquad
 \alpha_{ij}=p_i+p_j-\beta_{ij}\quad(i\parallel j).
\]

**Monotonicity.** Order intervals by both endpoints coordinatewise. Each update preserves this order. When both meet the updating interval this follows from max and min. When only the left one meets it the right one lies to its right, and the other case is reversed. Thus $H$ is nonincreasing in this order. Formally, for $J\le K$ induct on $|J|+|K|$. If both are fixed use the boundary values. Otherwise average $H(T_iJ)-H(T_iK)$, cancelling indices fixing both, and use induction. If $x>y$ both meet $I_i$, intersecting $I_x$ with $I_i$ can only shorten its right end, and intersecting $I_y$ with $I_i$ can only raise its left end. Thus $\beta_{ix}\ge p_x$ and $\beta_{iy}\le p_y$, proving $\alpha_{ix}\le p_i\le\alpha_{iy}$.

**Every row cut.** At $J=I_i$, the harmonic equation cancels $i$ and the disjoint intervals, leaving $\sum_{j\in N_i} w_j(\beta_{ij}-p_i)=0$. For an up-set $U$ of $N_i$ put $B=N_i\setminus U$. On subintervals of $I_i$ use the weighted update operators $T_B,T_U$ normalized by their respective weight sums. Empty sides follow from the row total. There $H$ is harmonic for $T'=\lambda T_B+(1-\lambda)T_U$, $\lambda=w(B)/w(N_i)$, because all omitted indices are self-loops.

For $b\in B,u\in U$, applying $b$ first and then $u$ gives a state no further right than applying $u$ first and then $b$. If either is disjoint from the current interval it stays disjoint after shrinking. If both meet it and intersect each other, three pairwise intersecting intervals have a common point, so the updates commute. If both meet it and are disjoint from each other, $u>b$ by upward closure and the first update wins. Thus $T_B T_U H\ge T_U T_B H$, in the convention that the left operator acts first on the state. Consequently
\[
 T_B H=T_B T'H\ge T'T_B H .
\]
The function $T_B H-H$ is at least its $T'$ average and vanishes at states fixed by all updates. Induction on interval size after cancelling self-loops makes it nonnegative. At $I_i$ this says $\sum_{j\in B} w_j(\beta_{ij}-p_i)\ge0$. Since $\beta_{ij}-p_i=p_j-\alpha_{ij}$, the row conditions of §2.2 follow.

**Mass and efficiency.** Take $g$ equal to one below $k$, equal to $t\in[0,1]$ at $k$, and zero above $k$. Run $k=0,\ldots,D$ and $t$ from zero to one at each $k$. Consecutive pieces meet. The mass is affine nondecreasing on each piece by (3) and runs from zero to $W$ in normalized units. Choose a piece bracketing $\mu W$ and linearly interpolate, allowing either endpoint on a constant piece. If $x>y$, either $a_x>k$ so $p_x=0$, or $b_y<a_x\le k$ so $p_y=1$. This proves efficiency, and §2.2 finishes the proof. $\square$

[PROVED] For Ferrers-$n$ take $I(A_i)=[i,n]$, $I(B_j)=[0,j-1]$ for $1\le i,j\le n$. Then $A_i>B_j$ iff $i\ge j$ and there are no other comparisons. This includes the previously uncovered $F_3$.


### [PROVED] 2.4. All weighted crowns

Take $n\ge2$ with tops $A_i$, bottoms $B_i$ and $A_i>B_j$ iff $i\ne j$. Write $u_i,v_i$ for their weights and $d_i=u_i v_i$. Relabel an index maximizing $d_i$ as 0. Put
\[
 u=u_0,\ v=v_0,\ A=\sum_{i\ne0}u_i,\ B=\sum_{i\ne0}v_i,\quad
 a=uA,\ b=vB,\ c=uv,\ d=\sum_{i\ne0}d_i .
\]
Here $c$ is a product of weights. Use normalized values $(p,x,y,q)$ on the other tops, $A_0,B_0$, and other bottoms respectively. Interpolate linearly through the knots below. They are coordinatewise nondecreasing, cover the whole mass range, and each segment has $p\le x\le y\le q$ and is efficient. Write $C_i=C_{A_i B_i}$. For any $i\ne j$, $C_i\ge C_{A_i A_j}$ and $C_j\ge-C_{A_i A_j}$, so $C_i+C_j\ge0$.

**Balanced case $c\le d$.** Use $(0,0,0,0),(0,0,1,1),(1,1,1,1)$. The cone expression divided by $L$ is $(q-p)\sum_i d_i C_i\ge0$. Indeed at most one $C_i$ is negative and its weight is at most half the total. For an up-set containing no bottoms or all tops the dominance inequality follows by comparison with its complement. The only other up-set consists of all tops except $A_i$, together with $B_i$. Its mean is at most the complementary mean because
\[
 (\sum_{j\ne i}u_j)(\sum_{j\ne i}v_j)\ge\sum_{j\ne i}d_j\ge d_i .
\]
The incomparable quadratic is $U(p-r)^2+V(q-r)^2+(c+d)(p-r)(q-r)$ with $U=\sum_{i<j}u_i u_j$ and $V=\sum_{i<j}v_i v_j$. Since $\sum d_i^2\le(c+d)^2/2$, we have $UV\ge\sum_{i<j}d_i d_j\ge(c+d)^2/4$, which suffices.

**Heavy case $c>d$.** Use
\[
 (0,0,0,0),\quad (0,0,(b+d)/(b+c),1),\quad
 (0,(c-d)/(a+c),1,1),\quad (1,1,1,1).
\]
Each knot, hence each segment, satisfies
\[
 c(y-x)=a(x-p)+b(q-y)+d(q-p). \tag{4}
\]
For $j\ne0$, $C_0\ge C_{A_0 A_j}$ and $C_0\ge C_{B_j B_0}$ by isotonicity. The same-side contributions to $-m^\top Cw/L$ are therefore at least $-[a(x-p)+b(q-y)]C_0$. Adding the unmatched pairs and using (4) gives the lower bound $(q-p)\sum_{j\ne0}d_j(C_0+C_j)\ge0$.

For dominance, (4) implies $v(y-x)\ge A(x-p)$ and $u(y-x)\ge B(q-y)$, so $x\le\mu\le y$. As before only the exceptional up-sets $U_i$ need testing. Compare the normalized mass of the complement times $w(U_i)$ with the normalized mass of $U_i$ times the complementary weight. For $i=0$ their difference in that order is $(AB-d)(q-p)\ge0$ by (4). For $j\ne0$, with $N=A-u_j$ and $J=B-v_j$, the difference expands to
\[
 c(y-x)-u u_j(x-p)-v v_j(q-y)-d_j(q-p)
 +vN(y-p)+uJ(q-x)+NJ(q-p)\ge0
\]
by (4). Finally write $(P,X,Y,Q)=(p-r,x-r,y-r,q-r)$. Drop the nonnegative terms among other tops and among other bottoms. The remaining incomparable sum has the identity
\[
 (a+b+c+d)(aXP+bYQ+cXY+dPQ)
 =[(a+d)P+(b+c)Y]^2+(ab-cd)(q-x)(y-p).
\]
This follows on substituting $(a+c)X=(a+d)P+(b+c)Y-(b+d)Q$ from (4). Both terms are nonnegative since $ab-cd=uv(AB-d)\ge0$. This proves the strong inequality. $\square$


### [PROVED] 2.5. Substitution, actual digraphs and the six-vertex census

**Substitution.** If the quotient order and each nonempty substituted order have the strong property, so does the substitution in which each comparison of blocks is complete. Apply the quotient assertion to block weights $W_i$, giving masses $M_i$, then the internal assertions at these masses. For an up-set, its weight fractions in the blocks are increasing upward since a nonempty portion forces all higher blocks full. Apply internal dominance, then quotient dominance to those fractions by finite level sets. For the cone, diagonal blocks are handled internally. On an incomparable block pair the matrix is increasing upward in its first index. In $-m^\top Cw$ replacing the first mass in each such block by $(M_i/W_i)w$ can only decrease the expression by internal dominance. The resulting cross term is the quotient expression for the skew matrix with entries $w_i^\top C_{ij}w_j/(W_iW_j)$, using block vectors $w_i$. Averaging the cone inequalities puts this matrix in the quotient cone. Finally $Q$ splits into the quotient $Q$ and internal $Q$'s, and the squared block deviations $(M_i-W_i)^2/2$ cancel. Chains and antichains are interval orders, so this includes series and parallel compositions.

**From the strong statement to PE.** Suppose $E=(A_P+A_P^\top)/2$ and $U=A_P-A_P^\top+C$ with $C\in\mathcal R(P)$. At $M=W$ one has $Q_P(m)\ge0$. For $0<\theta<2$, put $y=w+(s-1)m$. Then $w\le y\le s^2w$, $\sum y=sW$, and direct expansion gives
\[
 y^\top M(c)w=-Q_P(m)+\tfrac{s+1}{2}m^\top Cw\le0 .
\]
For negative $\theta$ use the reversed order with $-C$. Interval orders and crowns are closed under reversal, as is their substitution closure. Pass to zero weights and boundary parameters by continuity of the absolute-value inequality. This is the input to the existing Lean lemma **strongQuadSionPE_implies_full_PE**.

Suppose every directed two-step walk has adjacent endpoints, allowing either orientation. This includes all tournaments. Define $i>j$ for the arcs $i\to j$ lying on no directed triangle. Such arcs satisfy $O(j)\subseteq O(i)$ and $I(i)\subseteq I(j)$ by the two-step assumption, and conversely these inclusions preclude triangles through the arc. They imply transitivity of this order and coordinatewise $U_{iz}\ge U_{jz}$. On triangle arcs the reverse two-step pair cancels the symmetric entry, on order arcs the symmetric entry is $1/2$, and elsewhere it is zero. Thus $E,U$ have the required form, since subtracting the order skew leaves the required inequalities on common incomparable vertices. This proves PE whenever that order lies in the class above.

**Finite classification.** For each labeled tournament on $n\le6$ compute its order by $i\to j$ and $O(j)\subseteq O(i)$. If its strict lower neighborhoods form an inclusion chain, it is an interval order. In detail, number the distinct rows increasingly by $0,\ldots,d$ and assign vertex $i$ left endpoint the number of its row and right endpoint the first row index containing $i$ minus one, or $d$ if absent. Looplessness orders the endpoints correctly and recovers every comparison. Otherwise find a proper module of size at least two by checking identical relations in both directions to each external vertex. Recurse on the module and on the quotient retaining one representative. Each split is justified by substitution. The exhaustive recursion in the verifier has no uncovered case.

| Order | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Labeled tournaments covered | 1 | 2 | 8 | 64 | 1,024 | 32,768 |
| Entire order is Ferrers-3 | 0 | 0 | 0 | 0 | 0 | 720 |

The Ferrers test requires nested rows, row and column degree multisets $0,0,0,1,2,3$ and disjoint positive row and column supports. These identify the staircase by sorting.

### [OPEN] 2.6. General prime posets

[PROVED] The verifier additionally constructs **60 individual rational witnesses**, covering 12 fence instances on 6–8 vertices, 24 instances on prime posets generated by transitive closure and 24 on prime two-level orders, with 7–12 vertices in the last two groups. Primeness is tested against all proper nontrivial modules. The four $(s,\mu)$ choices per order are $(1,1/2),(2,1/3),(3,1/4),(7,5/9)$. These finite checks have no universal quantifier over weights.

Here is the certificate algorithm. Start $x=m/L$ at $\mu w$ and allow nonnegative transfers down comparisons. This preserves the total and all up-set bounds. Impose the box, optimize the linear $Q$, then separate the cone on ordered incomparable pairs. Order pairs upward by increasing the first vertex or decreasing the second with the other fixed, staying in the domain. Test that every upper set $S$ has
\[
 \sum_{(i,j)\in S}(x_i w_j-x_j w_i)\le0 .
\]
These tests imply the skew inequality by decomposing the isotone function $C$ on this domain into a constant and nonnegative upper-set indicators, and using skew-symmetry. Conversely an upper-set indicator minus its transpose belongs to the cone. To maximize the displayed benefit, connect positive vertices to a source, negative ones to a sink with absolute capacities, and impose each upward implication by an arc of capacity larger than total absolute benefit. A finite minimum cut then chooses a maximum-benefit upper set. For completeness, augment source-to-sink paths in the residual network until none remains. Rational capacities have a common denominator, giving termination. The reachable side then saturates outward arcs and has zero inward flow, so its cut equals the flow and is minimal. Add a violating cut and repeat. The verifier uses 273 cuts in these runs and separately checks the nonlinear bound at the resulting witnesses. No assertion that a linear maximizer always works is needed.

[CONJECTURE] The strong property may hold for every finite poset. The interval proof uses a common point of three pairwise intersecting intervals and a total order of endpoints. Its proof of the row inequalities does not currently extend to arbitrary posets.


## 3. Using actual two-step reachability beyond the poset case

### [PROVED] 3.1. Deleting arcs while preserving the two-ball

Let $D$ be obtained by deleting arcs from $D_0$ with $H(D)=H(D_0)$. Put $F=A(D_0)-A(D)$ and $c>1/2$. Exactly
\[
 M_D(c)=M_{D_0}(c)-(1+c)F+(c-1)F^\top.
\]
For $w\le y\le s^2 w$ each deleted arc $i\to j$ changes $y^\top M w$ by at most
\[
 -\big(1+c-\max(c-1,0)s^2\big)w_iw_j .
\]
The parenthesis is positive, since for $c\ge1$ it equals $2/(2c-1)^2$. Thus PE passes from $D_0$ to $D$ by clipping and reversal. At positive weights even one deletion precludes $M_D(c)w\ge0$ if the parent satisfies clipping. For example, a DAG in which every reachable pair admits a walk of length at most two inherits PE from its transitive closure when the closure order is covered by §2.

### [PROVED] 3.2. Cyclic layers of arbitrary sizes

Take $h>Q\ge3$ nonempty blocks in cyclic order. Inside each put a QFree($Q$) graph $D_i$ satisfying PE. Between blocks allow arcs only to the next block, with arbitrary omissions. Require that **every** pair from block $i$ to block $i+1$ and to block $i+2$ belongs to the actual two-ball. In particular the latter requires a real two-step path through the intervening block. Any cycle leaving a block uses at least $h$ cross arcs.

1. At $c=1$, for arbitrary positive weights $w$, $M_D(c)w\ge0$ forces no omissions, equal total block weights and $M_{D_i}(c)w_i=0$ in every block.
2. For every $c>1/2$, the same conclusion holds under equal total block weights. In this equal-total case the entire graph satisfies PE at those weights, including when omissions are present.
3. Thus if each block has the corresponding weighted rigidity, so does the construction under these hypotheses. For example the blocks may be any interval orders, crowns or substitutions from §2 viewed as transitive digraphs. They have entrywise nonnegative symmetric core, strictly positive on any comparison, so a positive internal kernel forces no comparisons by multiplying on the left by the weights.

**Proof.** For complete joins the cross contribution is constant in block $i$, equal to
\[
 f_i=(c+\tfrac12)W_{i+1}-(c-\tfrac12)W_{i-1}
              -\tfrac12(W_{i+2}+W_{i-2}), \qquad W_i=\sum_{v\in D_i}w_v.
\]
Mixed internal and external two-step paths end at the next block and produce no extra pairs. Also $\sum_i f_i=0$. Choose clipping witnesses $y_i$ for the individual blocks. At $c=1$ divide each $y_i$ by its positive sum before testing the full matrix. The cross constants then sum to zero, internal terms are nonpositive, and every omission has strictly negative contribution because $c-1=0$. Thus under row nonnegativity there are no omissions, and the entire row vector vanishes since the test vector is strictly positive. Each block has internal row vector $-f_i{\bf1}$, and its test gives $f_i\ge0$, so all $f_i=0$.

In fact $f=0$ forces $W$ constant for any $c>0$. Multiply by $W_{i+1}-W_{i-1}$ and sum. The symmetric part, a sum of forward and backward shifts with equal coefficients, pairs to zero with the skew difference by shifting indices. Thus $c\sum_i(W_{i+1}-W_{i-1})^2=0$. For this period-two vector the equation becomes $W_{i+1}-W_i=0$.

With equal totals all $f_i$ are zero from the outset. Use the original unnormalized witnesses and §3.1 to get clipping, strictly if there is any omission. Reverse the graph for the other sign of $\theta$. Continuity gives the remaining parameters. Under nonnegative rows all blocks must again have zero rows and there can be no omissions. Finally complete joins between blocks of equal totals contribute zero skew imbalance, giving part 3. $\square$

[OPEN] In an arbitrary graph the cross two-balls may have holes. Missing two-ball entries have the opposite sign to the cost of an omitted arc in §3.1.


## 4. [PROVED] The two-type sumset target over all finite Abelian groups

### [PROVED] 4.1. Statement and preliminaries

Use additive notation. Write $\operatorname{per}(D)=\{g:g+D=D\}$. Let $A=\{0\}\cup S$ with $S\cap(-S)=\varnothing$, and let $B,C$ be nonempty with $0\notin B+C$. Define
\[
\begin{gathered}
 b=|B|,\quad c=|C|,\quad L=\operatorname{per}(B+C),\quad \ell=|L|,
 \quad D=|S\setminus L|,\quad T=2D+\ell,\\
 X=B+L,\quad Y=C+L,\quad n=|X|,\quad c'=|Y|,\quad
 \delta_B=n-b,\quad\delta_C=c'-c,\\
 P=|A+B|+2\delta_B,\qquad Q=|A+C|+2\delta_C,\qquad
 \beta=|A+B|-b,\quad\gamma=|A+C|-c.
\end{gathered}
\]
The letters $P,Q,c$ here denote numbers local to the sumset proof. We prove the stronger boxed assertion
\[
 \boxed{\quad \beta+\gamma<2\min(b,c)\quad\Longrightarrow\quad P+Q\ge2T .\quad} \tag{5}
\]
For $b\ge c$ the hypothesis is exactly $|A+B|+|A+C|<b+3c$. The symmetric form permits exchanging the inputs in the proof. Also $X$ and $-Y$ are disjoint, since $B+C+L=B+C$, so $n+c'\le |G|$.

We use Kneser's inequality for nonempty $U,V$ with $K=\operatorname{per}(U+V)$,
\[
 |U+V|\ge |U+K|+|V+K|-|K| . \tag{6}
\]
The local theorem `kneser_add` in `AllQComplementaryGames.lean` already supplies (6). For completeness the following argument uses the intersection method of [Matt DeVos, *A short proof of Kneser's addition theorem for abelian groups*](https://arxiv.org/pdf/1303.3539). Induct on $|U+V|+|U|$. A nontrivial period reduces to the quotient, multiplying the resulting inequality by $|K|$. Otherwise a singleton $U$ is immediate. Translate $V$ so $I=U\cap V$ is nonempty and proper in $U$, possible because a nonzero difference of two elements of $U$ cannot stabilize $V$. Put $J=U\cup V$. Among nonempty $Z\subseteq U+V$ with period $H$ and $|Z|+|H|\ge |I|+|J+H|$, minimize $|H|$. Induction supplies $I+J$. Trivial $H$ finishes. Otherwise some coset of $H$ partly occupied by $U+V$ contains a sum from cosets $a+H,b+H$ meeting $U,V$ respectively. It misses $Z$ entirely.

Write $U_1,V_1$ for those two slices and $U_2,V_2$ for the slices with cosets exchanged. For each nonempty pair let $K_i=\operatorname{per}(U_i+V_i)$. This is also the period of $Z\cup(U_i+V_i)$, since the newly occupied coset is its unique partial coset. Thus $K_i<H$. Minimality and induction on the slice pair give
\[
 |J+H|-|J+K_i|< |H|-|U_i+V_i|-|K_i|
 \le |H|-|U_i+K_i|-|V_i+K_i| .
\]
The induction parameter drops since the slice sum misses $Z$. If the two cosets coincide, or either exchanged slice is empty, counting the missing elements of $J+K_1$ in the corresponding coset contradicts this strict inequality. Hence both pairs are nonempty in distinct cosets. Divisibility now gives $|H|\ge |U_i|+|V_i|+|K_i|$. Let $e$ count points missing from $J$ in the two cosets together. Since $U+V$ has trivial period, it fails the defining bound for $Z$. Consequently
\[
 |H|\ge |I|+|J+H|-|Z|
 \ge e+|U|+|V|-|U+V|+|U_i+V_i|
 >e+|U_i|+|V_i|-|K_i|.
\]
Adding the two bounds for both indices gives $2|H|>e+\sum_i(|U_i|+|V_i|)$, impossible by counting the two cosets. This proves (6).

For any subgroup $H\ge L$ use bars for projection modulo $H$ and subscript $j$ for the slice in a coset $j$. Put
\[
 k=|H|,\quad r=|\bar A|,\quad R=(r-1)k,\quad p_0=(2r-1)k,\quad
 \eta=\sum_{g\in\bar A\setminus\{0\}}(k-|A_g|),\quad
 \eta_0=(k-\ell)/2-|S\cap(H\setminus L)|.
\]
The last number is nonnegative since $H\setminus L$ is closed under negation. We have
\[
 T=p_0-2(\eta+\eta_0),\qquad |(A\cap H)\cup L|=(k+\ell)/2-\eta_0 . \tag{7}
\]
We repeatedly use the elementary fact that two slices with sizes summing to more than $k$ fill their output coset, by intersecting one with the reflected translate of the other.

### [PROVED] 4.2. The periodic minimizer

Induct in (5) on $|G|$. If $S\subseteq L$, $P\ge n\ge\ell$ and $Q\ge c'\ge\ell$ suffice. For subsets of $X$ minimize
\[
 f(Z)=|A+Z|-2|Z|.
\]
The function is submodular, because addition preserves unions and sends intersections into intersections. The union of two minimizers is a minimizer, since the intersection also has value at least the minimum. All translates by $L$ preserve the domain and value. Taking their union gives an $L$-periodic minimizer. When the minimum is negative choose a smallest-cardinality **periodic** minimizer $Z$. Set $H=\operatorname{per}(A+Z)\ge L$, $m=|Z|$, $p=|A+Z|$, $s=|\bar Z|$. Then
\[
 P\ge p+2(n-m),\qquad (r+s-1)k\le p<2m\le2sk.
 \tag{8}
\]
The first inequality is $f(B)\ge f(Z)$, the second uses (6). Hence $s\ge r$, $P\ge p_0\ge T$ and $Z=X\cap(Z+H)$, since adding any omitted point there would decrease $f$.

This single-set argument applies with any subgroup $L$ and also inside a subgroup containing $L$. In particular for any nonempty input $V$ either $|A+V|+2(|V+L|-|V|)\ge T$ or $|A+V|\ge2|V|$. Applying it on both $X,Y$, two negative minima finish (5), and two zero minima contradict the hypothesis. In the remaining case exchange $B,C$ if needed so the minimum on $X$ is negative and every subset of $Y$ expands by at least two. Then
\[
 Q\ge2c',\qquad \gamma\ge c,\qquad \beta<\min(b,c),\qquad |A+B|<2b .
 \tag{9}
\]
Assume henceforth $P+Q<2T$.


### [PROVED] 4.3. Large projected support

We adapt the layer argument of Cycle 3, Theorem 3B-1, to the unfilled input $C$. We first prove a lemma for **any** $H>L$ with notation (7). If $\eta+\eta_0<k/4$, $c>R$ and $|\bar C|\ge r+1$, then
\[
 Q\ge p_0-4(\eta+\eta_0). \tag{10}
\]
Put $F=A\cup L$. Since $C\subseteq A+C$, $|F+C|\le|A+C|+\delta_C$. Its identity input slice $F_0$ has size $f_0=(k+\ell)/2-\eta_0\le3k/4$. All other occupied slices have size $>3k/4$. Thus $\bar A\setminus\{0\}$ is skew, since opposite slices of $S$ have sizes summing to at most $k$, including a self-opposite nonzero coset counted twice. For $r=1$, two translates of $F_0$ in distinct cosets suffice. Suppose $r\ge2$.

For $1\le t\le k$ let $D_t$ be the nonzero cosets where $|A_g|\ge t$, $C_t^*$ the cosets where $|C_g|\ge t$, and $S_t^*$ the cosets where $|(F+C)_g|\ge t$. Write $e_t=r-1-|D_t|$, so $\sum e_t=\eta$. We have $S_t^*\supseteq(D_t+\bar C)\cup C_t^*$ by translation, and for $t\le f_0$ also $S_t^*\supseteq\bar A+\bar C$.

A useful consequence of (6) is $|V+W|\ge2|V|-1$ when $V$ contains zero, $V\setminus\{0\}$ is skew and $|W|\ge|V|$. Indeed if the period has size $u$ and the respective coset counts are $a,b$, use $(a+b-1)u\ge2bu$ when $a>b$, and otherwise use $(2a-1)u\ge2|V|-1$ by counting the identity coset. Thus the bottom $f_0$ levels each have size at least $2r-1$.

Call an upper level bad when $|S_t^*|<2r-1-3e_t$. It must have $D_t\ne\varnothing$. With period $N$ of $D_t+\bar C$ of size $u$, let $a,b$ be the coset counts of $D_t,\bar C$ modulo $N$. Then $au\ge r-1-e_t$, $bu\ge r+1$.
* If $0\in D_t+N$, adjoining zero to $D_t$ does not change the sum, so the preceding consequence gives at least $2r-1-2e_t$.
* If $0\notin D_t+N$ and $\bar C\subseteq D_t+\bar C$, adjoining zero leaves the sum unchanged but increases its first input coset count by one, giving at least $(a+b)u\ge2r-e_t$.
* Otherwise an $N$-coset meeting $\bar C$ misses $D_t+\bar C$ entirely. Put $\Delta=r-1-(b-1)u$. The bound $(a+b-1)u\ge2r-2-e_t-\Delta$ rules out $\Delta<0$ or $e_t\ge\max(1,\Delta)$.

If there is no bad level, summing gives $|F+C|\ge p_0-3\eta$. Otherwise let $t$ be the last bad level and keep its parameters. Then $h=k-t\le\eta$, since $e_j=0$ through $k-\eta>f_0$ and the level sizes are nonincreasing. Let $J$ be the missed $N$-coset.
* If $\Delta=e_t=0$, then $|D_t+\bar C|\ge2r-2$ and $|J\cap\bar C|\ge2$. At levels through $f_0$ these extra two cosets also count, yielding at least $2r$ there, and all levels through $t$ have size at least $2r-2$. Summing and bounding later levels by their good bounds gives $|F+C|\ge p_0+2f_0-t-3\eta\ge p_0+\ell-2\eta_0-3\eta$.
* Otherwise $\Delta\ge1$ and $e_t<\Delta$, so $a\ge b$. Write $D'=u-\Delta\ge2$ using $bu\ge r+1$. Then $|D_t+\bar C|\ge(2b-1)u=2r-2-\Delta+D'$. Outside $J$ the occupied $N$-cosets of $\bar C$ hold at most $(r-1-\Delta)k$ elements of $C$. Hence $\sum_{j=1}^t|J\cap C_j^*|\ge\Delta k+1-hu$. These contributions are disjoint from $D_t+\bar C$ at every such level. Adding the later good bounds yields
\[
 |F+C|\ge p_0-3\eta+k(D'-1)-h(2D'-1)+1\ge p_0-3\eta,
\]
since $h<k/4$ and $D'\ge2$.

This proves (10), using only lower bounds from Kneser throughout.

### [PROVED] 4.4. The actual period and the minimizing period

Put $K=\operatorname{per}(A+B)$. First, if $K\ge L$, temporarily use (7) with $H=K$. Write $s_B=|\bar B|$, $\delta=s_B k-b$. By (6) and (9), $\beta\ge R+\delta$, $c>R+\delta$, $s_B\ge r$. For $s_B>r$, $P\ge2rk$ and $Q>2R$ suffice. Otherwise $s_B=r$ and $|A+B|=p_0$ by divisibility and $|A+B|<2b$. Failure implies $\eta+\eta_0<k/4$, since $Q>2R$. If $K=L$, $c'>R$ is a multiple of $k$ so $Q\ge2rk$. If $K>L$, take a partial $K$-coset of $B+C$ and a missing point there. In the $r$ cosets complementary to the $B$-cosets relative to that point, $C$ has total size at most $\delta$ by the slice pigeonhole bound. This portion is nonempty by partial occupancy. Outside it $C$ has more than $R$ points and thus at least $r$ further cosets. Now (10) proves $P+Q\ge2T$.

Return to $H=\operatorname{per}(A+Z)$ from (8). Thus $K\not\ge L$ and $H\not\le K$. Write $M_0=H+K$, $t=[H:H\cap K]\ge2$, $u=[K:H\cap K]$, and let $a$ count the $K$-cosets meeting $A$ in $M_0$. Let $g$ count its nonzero $H$-cosets there, and $D_M=|A\cap(M_0\setminus H)|$. By (6),
\[
 G_0:=\beta-R+2\eta\ \ge\ (a-1)uk/t-(2D_M-gk).
\]
Indeed outside $M_0$, $|A+K|$ counts at least the actual elements of $A$, while $R-\eta=|A\setminus H|$ and $\eta\ge gk-D_M$. Inside $M_0$ each $H$-slice has size at most $ak/t$. Opposite represented nonzero cosets together contribute at most zero to $2D_M-gk$ by skewness, and so does a self-opposite coset. At most $(u-1)/2$ unpaired cosets remain, hence
\[
 2D_M-gk\le(u-1)\max(0,2a-t)k/(2t).
\]
This implies $G_0\ge0$. By (8), $Q>2\beta$ and assumed failure, $p-p_0+2(G_0+2\eta_0+n-m)<k$. Divisibility forces
\[
 p=p_0,\qquad s=r,\qquad G_0+2\eta_0+n-m<k/2. \tag{11}
\]
If $K\not\le H$, then $u\ge2$. For $a>t/2$, $G_0\ge[(t-2)u+2a-t]k/(2t)\ge k/2$, impossible. Otherwise $G_0\ge(a-1)uk/t$. In $H$ there are at most $a$ available cosets of $H\cap K$ and in its identity coset skewness bounds the count outside $L$ by $(k/t-|K\cap L|)/2$. Hence
\[
 2\eta_0\ge k-\ell-(2a-1)k/t+|K\cap L|.
\]
Combining the bounds and $|K\cap L|\ge\ell/t$ gives $G_0+2\eta_0\ge(1-1/t)(k-\ell)$. By (11), $n-m<\ell/2$, so $X=Z$ by periodicity. But then $H=\operatorname{per}(A+B+L)\ge K$. This proves $K<H$.


### [PROVED] 4.5. The terminal case $H=G$

Here $Z=X$ by saturation in (8), so $n>|G|/2$ and $c'<|G|/2$.

**If $K\le L$**, put $N=[G:L]$, $x=n/\ell>N/2$, $y=c'/\ell<N/2$. By (6), $\beta\ge D$ since each occupied $K$-coset outside $L$ contributes fully. Put $\xi=y\ell-D>0$. Then $T=(2y+1)\ell-2\xi$, $P\ge(x+y)\ell-\xi+\delta_B$, $Q\ge2y\ell$. Failure implies $(x-y-2)\ell+3\xi+\delta_B<0$, forcing $x=y+1$, $N=2y+1$ and $3\xi+\delta_B<\ell$.

In $G/L$ assign two distinct output cosets to every occupied $C$-coset using shifts of $A$, all assignments disjoint. Indeed each subset of the input cosets has at least twice as many neighbors by expansion on $Y$, applied to the union of its cosets. Duplicate each input and match it into the output set. To justify matching, take a largest partial matching. From an unmatched input copy follow alternating paths using unused forward edges and matched backward edges. A free output would increase the matching, and otherwise all neighbors of reachable inputs match to reachable inputs, fewer than the number of those inputs since one was free. This contradicts the neighbor bound.

The assigned outputs contain at least $2c$ points of $A+C$. One further output would contribute at least $\ell-\delta_C$, impossible since
\[
 |A+C|-2c<c-\beta\le\xi-\delta_C .
\]
Thus the quotient sum has size $2y<N$ and $A$ meets at most $N-y=y+1$ cosets, by reflecting against a missing point. Since $D=y\ell-\xi$ with $\xi<\ell$, exactly $y$ nonzero cosets occur, with total holes $\xi$. Their sums with every $B$-slice are full. The quotient sum with $X$ covers everything since $(y+1)+x>N$. Missing points can occur only on direct zero shifts and total at most $\delta_B$. Consequently $\beta\ge|G|-\delta_B-b=y\ell\ge c$, impossible.

**If $K,L$ are incomparable**, write $h=|K\cap L|$, $j=|K|/h\ge2$, $v=\ell/h\ge2$, $t=[G:K]$, and let $a,q$ count occupied $K$-cosets of $A,B$. Set $d=t-2a$, $p_1=q-a$. By (6), (9) and $|A+B|<b+c\le|G|$, $0\le p_1\le d$. Let $a_0$ count the $K$-cosets of $A$ in $K+L$. Then
\[
 T/h-(2a-1)j\le\min\{v-2a_0+1,\ dj+1-(v-2a_0)(j-1)\}
 \le g:=\min(d+1,v-1).
\]
Indeed within $K+L$ we have at most $(a_0-1/2)(j-1)h$ elements of $S$ outside $L$ by skewness in $K\setminus L$. Outside $K+L$ use either $(a-a_0)jh$ or $(t-v)jh/2$ by skewness. The two displayed affine bounds as functions of $v-2a_0$ meet at $d$.

At least one $K+L$ coset has a nonempty proper subset of its $K$-rows meeting $B$, or else $B+K$ and hence $A+B$ would be $L$-periodic. If it meets $s$ rows and $z$ columns (cosets of $L$), then $1\le s<v$, $1\le z\le j$, and each intersection has $h$ elements. Therefore
\[
 (\delta_B+|B+K|-b)/h\ge sj+zv-2sz\ge j,
\]
by minimizing the affine expression in $z$ at an endpoint. Write $E_*=(P+Q)/h-2(2a-1)j$. With $c'>\beta\ge(a-1)jh+|B+K|-b$,
\[
 E_*\ge(p_1-1)j+2\delta_B/h+2(c'/h-(a-1)j)>(p_1+1)j .
\]
Also $n/h\ge tj/2+v/2$ since $n$ is a multiple of $\ell$, and $c'/h\ge(a-1)j+1$. Using $\delta_B\ge n-qjh$ yields $E_*\ge(d-p_1-1)j+v+2$. Averaging gives $E_*\ge(dj+v+2)/2\ge2g$ for $j\ge3$ by $d\ge g-1,v\ge g+1$. For $j=2$, $[G:L]=2[G:K+L]$ is even, so $n/h\ge tj/2+v$, giving $E_*\ge d+v+1\ge2g$. Both contradict failure.

### [PROVED] 4.6. Saturating the minimizing support when $H<G$

We know $K<H$. Put $h=|K|$, let $a$ be the number of $K$-cosets of $A$ in $H$, and put $e=(a-1)h$. By counting outside $H$ in (6), then counting in $K\setminus L$ by skewness,
\[
 \beta\ge R-\eta+e,\qquad
 e+\eta_0\ge (k-\ell-h+|K\cap L|)/2\ge(k-\ell)/4 .
\]
Here $|K\cap L|\ge\ell h/k$ and $h\le k/2$. Thus (11) gives
\[
 \eta+2\eta_0+e+n-m< k/2 . \tag{12}
\]
Write $B_{\rm in}=B\cap(Z+H)$ and $B_{\rm out}=B\setminus B_{\rm in}$. Then $B_{\rm in}+L=Z$ by (8), and $|B_{\rm out}|\le n-m$. The part of $A+B_{\rm out}$ outside $A+Z$ has size at least $2|B_{\rm out}|$ by minimality of $f(Z)$ against $Z\cup B_{\rm out}$.

Call an occupied $H$-slice of $B_{\rm in}$ bad if its size is at most $\eta$. The total number of holes $h_B=rk-|B_{\rm in}|$ satisfies $h_B<k+\eta-e+n-m$ since $b>\beta$. Two bad slices imply $2(k-\eta)\le h_B$, hence $3\eta>k+e-(n-m)$. Combining with (12) gives $4e+6\eta_0+2(n-m)<k/2$, forcing $\ell>k/2$ and therefore $\ell=k$.

When $\ell=k$, (12) forces $n=m=rk$. Every output with a nonzero shift from a good input is full by pigeonhole. Losses on outputs having a zero shift are at most $h_B$ in total. The other outputs can lose at most $\eta$ per bad input, by translating each nonzero $A$-slice by one element of that input. With $v\ge1$ bad inputs,
\[
 P\ge p+h_B-v\eta\ge p+v(k-2\eta)\ge p+k-2\eta,\qquad Q>2R-2\eta,
\]
contradicting failure by (7) and $p=p_0$. So in every case there is at most one bad slice.

Removing the entire bad $H$-slice from $Z$, if present, strictly increases $f$ by the choice of a smallest periodic minimizer. Since the removed size is at most $k$, fewer than $2k$ output points disappear, hence at most one projected output coset disappears. Every surviving coset is full from a good nonzero shift or has a good zero shift and loses at most that input's holes. A lost coset in the projection receives at least a translate of the bad input in the actual sum. Consequently
\[
 |A+B_{\rm in}|-|B_{\rm in}|\ge R,\quad \beta\ge R,\quad c>R,\quad
 (\beta-R)+(n-m)+2(\eta+\eta_0)<k/2 . \tag{13}
\]
The last inequality is (11). If $X\ne Z$, an output outside $A+Z$ is hit by $A+B_{\rm out}$, since otherwise adjoining an omitted point of $X=B+L$ would decrease $f$. That coset contains either a nonzero $A$-slice translate of size $\ge k-\eta$ or a zero shift $A_H+B_j$, where $A_H=A\cap H$. In the latter case adding $\delta_{\rm out}=n-m-|B_{\rm out}|$ to its size gives at least $|A_H\cup L|=(k+\ell)/2-\eta_0$, since adjoining $L$ to $A_H$ costs at most the missing points of $B_j+L$. By the internal growth bound in (13), $\beta-R+n-m$ is at least that outside size plus $\delta_{\rm out}$. This contradicts (13). Thus $X=Z$.


### [PROVED] 4.7. Descent to one exceptional pair

Now $X=Z$, $p=p_0<2m$, and $z=rk-m<k/2$. The $r$ occupied $B$-slices each have $L$-closure of size greater than $k/2$. There are at least $r$ occupied $C$-slices since $c>R$. If $H=L$, $Q\ge2rk$ suffices. Otherwise $H>L$, and (10) finishes unless $|\bar C|=r$. The projection $\bar A\setminus\{0\}$ is skew by (13), so $|\bar A+\bar C|\ge2r-1$ by the consequence of (6) in §4.3.

Since $B+C=X+Y$ is not $H$-periodic, a partial output has a representing pair $j,i$ with
\[
 y'=|C_i+L|\le k-|B_j+L|\le z<k/2 .
\]
There is only one such $i$, since $c>R$. Write $y=|C_i|$, $f_0=(k+\ell)/2-\eta_0$. Total holes of the other $C$-slices are $y-(c-R)<y$, and they each have size $>k/2$. Every nonzero shift from them is full. All nonzero shifts from $C_i$ together lose at most $\eta$ points by translation. A zero output from slice $C_h$ can be tested with $A_H\cup L$ in place of $A_H$ at cost at most $\delta_h=|C_h+L|-|C_h|$ in that output. Distinct zero shifts use disjoint outputs.

If $y\ge f_0$, at most one other $C$-slice has at least $f_0$ holes, since $f_0>k/4$ and $y<k/2$. All other zero outputs are full after this correction. Each of at most two exceptional zero outputs contributes at least $k-2\eta_0$ after its $2\delta_h$ correction, by the single-set bound of §4.2 inside $H$ with subgroup $L$, or its expansion alternative $2|C_h|\ge2f_0$. Here the internal target is $2|S\cap(H\setminus L)|+\ell=k-2\eta_0$. Thus $Q\ge p-4\eta_0-\eta$, contradicting failure. If $y<f_0$, all other zero outputs are full after correction and
\[
 Q\ge p-k+f_0-\eta,\qquad \eta+\eta_0<(k-\ell)/6 . \tag{14}
\]
The second assertion follows by inserting $P\ge p$ in the assumed strict failure.

Put $u=k-\ell>0$, so $z\le u/2$ since $z$ is a multiple of $\ell$ strictly below $k/2$. For nonempty $V\subseteq H$ with $A_H+V\ne H$, let its sum period have index $t\ge2$. Counting the identity coset by skewness as in §4.6, with this period in place of $K$, gives
\[
 |A_H+V|-|V|\ge (|\overline{A_H}|-1)k/t
 \ge(1-1/t)u/2-\eta_0
\]
where this bar is modulo the sum period. For $t\ge3$ this exceeds $u/6$. For $t=2$ one occupied coset would imply $\eta_0\ge u/4$ contrary to (14), so the first bound is at least $k/2$.

Here is the refined count on $B$. Among the $2r-1$ projected outputs, assign to each good input its own zero output. Any output outside those assigned slots is full from a good nonzero shift, except possibly the one lost by removing the bad input in §4.6. If a bad input exists, assign that lost slot to it when present, or any remaining full slot otherwise. Such a slot exists because $2r-1\ge r$. An assigned bad slot reached only by a nonzero shift from that input contains at least $k-\eta$ points. This would contribute at least $k-2\eta>u/2$ beyond its input, impossible since all other assigned slots contain at least their inputs, unused slots are full and
\[
 \beta-R<c-R\le y\le z\le u/2 .
\]
Therefore each assigned slot is full or contains the appropriate $A_H+B_j$. Subtracting the $r-1$ unused full slots gives
\[
 \beta-R\ \ge\ \sum_j (|A_H+B_j|-|B_j|)
 \ \ge\ \sum_j\min\{k-|B_j|,u/6\}. \tag{15}
\]

For any $j$ with $k-|B_j+L|\ge y'$, (15) gives at least $\min(y',u/6)$ from that slice. Since $\beta-R<y\le y'$, this forces $y>u/6>\eta$. Thus every nonzero shift of $C$ now fills its output. Two such indices $j$ would give $\beta-R\ge u/3$ and $y\le z/2\le u/4$, impossible. Fix the unique $j$.

For any other $B$-slice $B_h$ whose zero output is deficient, its holes $h_h=k-|B_h|$ satisfy $h_h\ge|A_H|>u/3$ by (14) and pigeonhole. Then (15), also using $j$, gives $\beta-R\ge u/3$, so $y>u/3$. Its closure holes $h'_h=k-|B_h+L|$ are at most $z-y<u/6$. The output loss after twice its own correction is at most $h_h-2(h_h-h'_h)<0$. All other $C$-slices have full zero outputs after their own corrections as proved before (14). Consequently, writing $\delta_j=|B_j+L|-|B_j|$ and $\delta_i=|C_i+L|-|C_i|$,
\[
\begin{aligned}
 P&\ge p-k+|A_H+B_j|+2\delta_j,&
 Q&\ge p-k+|A_H+C_i|+2\delta_i,\\
 \beta&\ge R+|A_H+B_j|-|B_j|,&
 \gamma&\ge R+|A_H+C_i|-|C_i|.
\end{aligned}
\]
For the last inequality use just the actual direct copies of every other $C$-slice and at least $r-1$ full nonzero outputs outside the zero slots.

Every partial $H$-coset of $B+C$ must come from this one pair. No other representing pair can occur there, since every other pair of $L$-closures fills its coset. It follows that $\operatorname{per}_H(B_j+C_i)=L$ after translating into $H$, as the remaining cosets are full or empty. Translate the two slices so their sum avoids zero, using a missing point of the partial coset. Since $\min(b,c)-R\le\min(|B_j|,|C_i|)$, the last two growth bounds give the symmetric hypothesis of (5) inside $H$. Now $H<G$, so induction gives the two corrected slice terms together at least $2(k-2\eta_0)$. Thus $P+Q\ge2p-4\eta_0\ge2T$, the final contradiction. This proves (5). $\square$

### [PROVED] 4.8. Target (*) and the orbit consequences

Put $d=|S|$, $d_L=|S\cap L|$ and $J=((A+A)\cup(B+C))\setminus\{0\}$. The set $B+C$ misses $L$ and has size at least $n+c'-\ell$ by (6). Inside $L$, $(A\cap L)+(A\cap L)$ has size at least $2d_L+1$ by the skew-set bound in §4.3. These contributions are disjoint. Using (5) gives precisely
\[
 |A+B|+|A+C|<b+3c,\quad b\ge c
 \quad\Longrightarrow\quad 2|J|+|A+B|+|A+C|\ge4d+2b+2c .
\]
This proves **C1-3(*)** without a restriction on the period, group order or periodicity of either input. No coefficient-one auxiliary estimate is assumed.

For a loopless oriented two-type Cayley graph over $G$ use within-type shifts $S_0,S_1$ and cross shifts $B,C$, so $(i,x)\to(j,x+a)$ for a shift $a$ of that type pair. In particular $S_i\cap(-S_i)=\varnothing$ and $0\notin B+C$. Write $b\ge c$ after exchange. Use $H_{ij}$ for the sets of one- or two-step shifts. On a vector constant on each type, sum each row over each target type. Translation invariance makes these two-by-two matrices well defined, and in quadratic tests the full sum acquires the common positive factor $|G|$. The orbit skew matrix has upper entry $u=b-c$ and the orbit symmetric matrix has diagonal $e_{ii}=2|S_i|-|H_{ii}|\le0$ by the same skew-set bound, and off-diagonal $e=b+c-(|H_{01}|+|H_{10}|)/2$. If $e>u/2$, the cross total is $<b+3c$. Both cross sets are then nonempty because the cross total is at least $b+c$. For each $i$, $A_i=\{0\}\cup S_i$ has $A_i+B\subseteq H_{01}$, $A_i+C\subseteq H_{10}$ and the corresponding $J=H_{ii}$. Target (*) implies $e\le\min(-e_{00},-e_{11})$. Since here $e>0$, the symmetric matrix is negative semidefinite. PE follows from nonpositive energy. A positive orbit kernel has zero energy, hence zero symmetric image by negative semidefiniteness and zero skew image at nonzero pencil parameter.

If $e\le u/2$, at pencil parameter $a>1/2$ the second row on positive orbit weights is strictly negative when $u>0$. When $u=0$ the orbit skew is zero. With $s=(2a+1)/(2a-1)$, testing against $(w_0,s^2w_1)$ gives nonpositive diagonal terms and cross coefficient at most $[(1+s^2)/2-(s^2-1)a]u=-su$. Reverse arcs and exchange types for the opposite sign. This gives PE for every nonnegative orbit weight and rigidity for positive orbit kernels at every $a>1/2$. In particular it proves unweighted PKER in this class. The same reasoning includes empty cross sets in the second branch.

[OPEN] The argument does not supply PE for arbitrary weights varying within an orbit. The stronger coefficient-one estimate from Cycle 3 is a separate question.


## 5. [PROVED] Unweighted PB($k$) for all 3-regular QFree($k$) digraphs, every $k\ge2$

Let $k\ge2$. Let $D$ be nonempty with every indegree and outdegree equal to three, and no directed cycle of length at most $k$. Write $B_j^+(u)$ for endpoints of walks of lengths $1,\ldots,j$, excluding the root. Then
\[
 \boxed{\quad \exists u,\quad |B_k^+(u)|\ge3k .\quad} \tag{16}
\]
Reversal gives some $v$ with $|B_k^-(v)|\ge3k=k d^+(v)$, precisely pure unweighted PB($k$) on this class. This is an existence theorem. It does not assert the bound at every root or the uniform weighted dual.

**Proof.** Work in a terminal strongly connected component. Its vertices retain all three out-arcs internally, so the internal indegree sum forces all three in-arcs at every vertex to be internal. The component is isolated. Hence assume strong connectivity.

For $S\subseteq V$ write $\partial S=O(S)\setminus S$ and $b(S)=|\partial S|$, where $O(S)$ is the union of its out-neighborhoods. The function $b$ is submodular,
\[
 b(S\cup F)+b(S\cap F)\le b(S)+b(F).
 \tag{17}
\]
Indeed $S\mapsto S\cup O(S)$ preserves unions and sends intersections into intersections, and we subtract the modular function $|S|$. Every proper nonempty set has positive boundary.

**Exterior size.** For $b(S)=a\in\{1,2\}$ let $T=V\setminus(S\cup\partial S)$ be nonempty. Then
\[
 |T|>2k-a . \tag{18}
\]
Only the $a$ boundary vertices can send arcs to $T$ from outside. Each vertex of $T$ has internal indegree at least $3-a\ge1$, and at most $3a$ arcs enter $T$. By degree balance at most $3a$ leave it. Choose a shortest cycle of length $g$ in $D[T]$. This exists by following predecessors and $g\ge k+1$. It is chordless since a chord would shortcut part of the cycle. Thus at least $4g-6a$ arcs run between the cycle and the rest of $T$, counting both directions.

Each vertex $x$ in that rest is incident with at most three of these arcs. If it sees the cycle only in one direction this is the degree bound. Otherwise, for every $i\to x\to j$ with endpoints on the cycle, $j$ is one of the next two cycle vertices after $i$. Indeed the path back from $j$ to $i$ gives a cycle through $x$ of length at least $g$. Each of the two incidence sets has size at most two, and two distinct $i$ cannot have the same two next vertices as an unordered set on a cycle of length $g\ge3$. So they cannot both have size two. It follows that
\[
 3|T|\ge7g-6a\ge7(k+1)-6a>3(2k-a),
\]
proving (18).

**The last small layer.** Suppose every vertex fails (16). For any root $u$, take the **last** layer $j$ of size less than three among the first $k$ layers of exact shortest distance. Such a layer exists by the cardinality assumption, and $2\le j\le k$. Put $F=B_{j-1}^+(u)$. This set misses $u$ and all three predecessors of $u$ by QFree($k$). Its boundary is exactly layer $j$. Every subsequent layer contributes at least three, so
\[
 1\le b(F)\le2,\qquad |F|+b(F)\le3k-1-3(k-j)=3j-1. \tag{19}
\]

If $S$ is a smallest nonempty set of boundary at most two within a given containing set, every proper nonempty subset of $S$ has boundary at least three. Each vertex of $S$ has at least one internal successor, so from any $u\in S$ a walk of length $j-1$ inside $S$ has $j-1$ distinct non-root endpoints along the walk by QFree($k$). Consequently
\[
 |F\cap S|\ge j-1,\quad u\notin F,\quad b(S\cup F)\le1,\quad
 |F\setminus S|\le 2j-1. \tag{20}
\]
The boundary assertion follows from (17) because $S\cap F$ is nonempty and proper in $S$. The last bound uses (19) and $b(F)\ge1$.

**Case 1.** A nonempty $W$ has $b(W)=1$ and nonempty exterior. Choose one of minimum size. The induced graph on $W$ is strongly connected, since a proper terminal component inside $W$ would have boundary at most one and nonempty exterior, contradicting minimality. Choose a smallest nonempty $S\subseteq W$ with $b(S)\le2$. It is proper since deleting any one vertex of $W$ leaves boundary at most two, and $|W|\ge3$ by the degree condition. Take an arc $z\to u$ inside $W$ from outside $S$ into $S$, possible by strong connectivity. Use the last small layer from this $u$, and set $U=S\cup F$. By (20), $b(U)\le1$. But $z\notin U$ by the predecessor exclusion. Hence $W\cap U$ is nonempty and proper in $W$, and $b(W\cap U)\ge2$ by minimality of $W$, since the exterior contains that of $W$ by monotonicity of closed neighborhoods. Equation (17) gives $b(W\cup U)=0$, hence $W\cup U=V$. So $F\setminus S$ contains the entire exterior of $W$, contradicting (18) and (20).

**Case 2.** There is no such $W$. Choose a globally smallest nonempty $S$ of boundary at most two. Since the ball prefix for any root omits at least four vertices, $|S|\le |V|-4$. Thus $b(S)=2$ with nonempty exterior. Take any $u\in S$ and apply (20). The union $S\cup F$ has boundary at most one, so it misses at most one vertex by the case assumption and strong connectivity. Therefore
\[
 |V\setminus S|\le |F\setminus S|+1\le2j,\qquad
 |V\setminus(S\cup\partial S)|\le2k-2,
\]
again contradicting (18). This proves (16) and the reversed PB assertion. $\square$

[OPEN] General PB($k$) remains unresolved. The proof uses both degree bounds in (18), and uses the common outdegree when deriving the small layer from failure at all roots.


## 6. Exact replay and formalization boundaries

### [PROVED] 6.1. Finite checks

From the repository root run

~~~sh
python3 -B -W error research/dag_ch/astra_c4_ch3_ch4_pker_pe_allq/verify_astra_c4_slot2.py
~~~

The verifier uses only the standard library. Numerical comparisons use integers or rational numbers. The poset sampler uses seed 314159. The tests have different quantifiers, so adding them into a single success count would be misleading.

| Check | Exact scope and outcome |
|---|---|
| Shift masks | 77,824 per parameter. At $2c=2,3$ respectively, 8,173 and 4,780 singular. Each parameter gives 119 positive masks, 96 with multiple rays, 241 rays checked in positive cases, 291 polynomial rank tests and zero non-Eulerian positive kernels. |
| Affine moments | Two compressed constructions. Both moment triples are $(0,0,0)$ with nonzero residuals. |
| Cycle powers | 1,116,370 pairs of a chord completion and a parameter, retaining a tight vertex. The $(h,k)$ pairs are $(5,1),(6,1),(7,2),(8,2),(9,3)$. Only the bare power passes all row inequalities. |
| Poset formulas | 840 interval checks including 300 Ferrers checks of orders 1 through 5, and 246 crown checks of sizes 3 through 5, split into 198 heavy and 48 balanced. |
| Tournament recognition | All $1,2,8,64,1024,32768$ tournaments at the respective orders $1,\ldots,6$ covered. Exactly 720 at order six have the full Ferrers-3 order. The proofs apply to all weights on each recognized order. |
| General poset samples | 60 rational witnesses with the entire cone checked by separation, using 273 cuts in total. These are sampled weights and masses. |
| Cyclic blocks | 448 graphs with transitive blocks in 5, 6 or 7 layers. All preserve the prescribed two-ball. 896 positive weight tests each exhibit a negative row at $c=1$, and 3,136 equal-total PE tests pass at $\theta=0,\pm2/3,\pm1,\pm2$. |
| Abelian groups | All 10 isomorphism types of orders 2 through 8. Of 168,299 admissible ordered triples with $b\ge c$, 31,611 satisfy the strict hypothesis. Of these, 6,370 have exactly one input doubling or more under addition of $A$, and 6,228 have at least one input not invariant under $L$. Both (5) and (*) pass throughout the hypothesis set. The two subcounts can overlap. |
| Mixed examples | 54 further examples over $\mathbb Z_\ell\times\mathbb Z_3\times\mathbb Z_v\times\mathbb Z_j$, with $\ell\in\{8,9,10,12,15,16\}$, $v\in\{4,5,7\}$ and $j\in\{1,2,3\}$. Here $\lvert L\rvert=\ell j$, both inputs are nonperiodic modulo $L$, $B$ occupies two $L$-cosets and $A$ three. The period of $A+B$ is trivial in 18 examples and nontrivial in 36. The symmetric hypothesis allows the input order used in these tests. |
| Power balls | 58 graphs, 116 directions, 7,782 root tests, 152 exterior checks. There is a qualifying root in each direction of every graph. Exactly 12 root tests fall short. |

[OBSTRUCTION] The 12 failures are to a **pointwise** strengthening of (16). For $k=2$ alternate a directed triangle and an independent pair three times around a cycle, with complete joins to the next block. This is 3-regular in both directions. Each of the six vertices in a pair sees three vertices in the next triangle and two in the following pair, so its two-ball has size five in either direction. The other 57 graphs are two copies of the circulant with steps $1,2,3$ modulo $3k+1$ for $2\le k\le20$, exchanging the heads between copies on one, two or three corresponding step-one arcs. Projection modulo $3k+1$ excludes short cycles.

### [OPEN] 6.2. Lean replay

The two artifacts are a mathematical report and an exact Python verifier. No Lean file was edited and no Lean, Lake or Colab job was run. The following are the proof interfaces for a future formalization.

* **Kernels and PE.** In ParabolicAndPKER.lean use PKER, WeightedPKER, ParabolicEnvelopeHolds and parabolicEnvelope_pointwise_iff_clipping. The polynomial calculation in §1.3 requires a separate finite certificate replay, or direct proofs about the shift masks. The analytic arguments of §§1.1 and 3 are independent of that computation.
* **Posets.** In IrregularPKERAndStrongPE.lean, (1) is strongQuadratic_universal_identity after rescaling. The new obligations are the row criterion for IsotoneSkewConeR, recursion on interval cardinality, the cut inequality for the two update operators, and the crown identities. Use StrongQuadSionPE on the order and its reverse with strongQuadSionPE_implies_full_PE, and strongQuadSionPE_modular_subst for substitution. The tournament census needs a finite recognition replay.
* **Abelian groups.** AllQComplementaryGames.lean supplies kneser_add for addFinset, addStab and cosetClos. Instantiate its induction bound with $|U+V|+|U|$. The main new proof is (5), by strong induction on group cardinality. Formalize (10) separately before the stabilizer comparison, then the case $H=G$, saturation, and the descent in §4.7. Clear all denominators before natural-number arithmetic, or use integer casts for signed differences.
* **Power balls.** Use the finite out-boundary with closed-neighborhood submodularity, then (18), (19) and (20). Reversal gives the target $k\,|D.\mathrm{outNbrs}(v)|\le |D.\mathrm{kInBall}(k,v)|$, matching the all-ones evaluation of pbkMat in AllQOAIAndL02.lean. The hypothesis of unweighted_pbK_implies_weighted_pbK in AllQPowerBall.lean ranges over every blowup. Arbitrary blowups need not remain 3-regular.

[OPEN] The restricted PKER results do not instantiate the unrestricted hypotheses of eqc2_and_pker_implies_literalCH3 or eqc2_and_pker_implies_literalCH4. The arbitrary-spread kernel question outside the stated classes, the threshold in $c$, the universal poset conjecture, Goal 13 for general QFree(3) and QFree(4) graphs and Goal 10 for unrestricted graphs all remain open here.


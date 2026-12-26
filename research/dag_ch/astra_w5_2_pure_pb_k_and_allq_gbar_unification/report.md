# Power balls at small cuts and rigidity of the pure skew pencil

## 1. Results and conventions

**The main power-ball result is unweighted PB for every doubly 4-regular graph at every radius allowed by the girth.** The new part covers the one-vertex cut at arbitrarily large radius. The previous [Lean results through radius five](../../../LeanCH/DATG/Capstone.lean) and the [all-radius order bound](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean) leave this ball-size question at $k\ge6$. At larger degrees the same method gives the following sufficient ranges. In each column the conclusion holds at every integer $k\ge k_0$, assuming $\mathrm{QFree}(k)$.

| degree $d$ | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $k_0$ | 2 | 6 | 10 | 14 | 20 | 27 | 42 | 67 | 116 | 266 |

**The main skew result excludes even a relaxation of SVB-3.** On every oriented graph of maximum outdegree at most three with no directed triangles, nonnegative scores at all vertices for $2M(c)\mathbf1$, $c>1$, force zero scores everywhere. Independently, the same rigidity holds in every strong graph with $d=\delta^+\ge2$, $\delta^-\ge d$ and $\mathrm{QFree}(d)$, with no upper degree bound. The latter proof uses a cycle of minimum-degree vertices, resolves overlaps by lifting occurrences, and splits the resulting layers inductively. It classifies the equality graphs as independent blow-ups of directed cycle powers. Neither statement assumes absence of transitive triangles.

Other all-order results include a common dual for both D84 families at every admissible radius, a weighted shell theorem for arbitrary consecutive outgoing intervals, a local parity criterion, a connectivity criterion with varying outdegrees, and an extension of the signed-energy bisection bound. [The exact replay](verify_astra_w5_2.py) gives finite checks separately. There is no counterexample to a stated gate here. The proofs are mathematical arguments without a Lean compilation or a claim of literature-wide priority.

### What the matrices count

All graphs are finite and nonempty. Doubly $d$-regular means that both degrees equal $d$ at every vertex. Write $A_{ij}=[i\to j]$, $O,I$ for open out- and in-neighborhoods, $H_k$ for Boolean reach at **positive lengths from 1 through $k$**, and $H=H_2$. The diagonal is zero under $\mathrm{QFree}(k)$, which excludes directed cycles through length $k$, equivalently positive closed walks through that length. We count ball endpoints once. Closed balls in the cut proof explicitly include the root.

The definitions in [HalfRadius.lean, Part A](../../../LeanCH/DATG/HalfRadius.lean), [MEQC2AndLinialShoshani.lean, Part 4](../../../LeanCH/DATG/MEQC2AndLinialShoshani.lean) and [SkewPencilAndDeletion.lean, Part 1](../../../LeanCH/DATG/SkewPencilAndDeletion.lean) give
$$
 P_k=kA-H_k^\top,\qquad U=A-A^\top,\qquad
 E=A+A^\top-\tfrac12(H+H^\top),\qquad M(c)=E+cU=E_c.
$$
In particular $H=A\vee[A^2>0]$. Write $N=H-A$ even when triangles are allowed. Then
$$
 2M(c)=(2+2c)A+(2-2c)A^\top-H-H^\top
       =(1+2c)A-(2c-1)A^\top-N-N^\top.
$$
On $\mathrm{QFree}(3)$ the strict second relation $N$ is supported on nonadjacent pairs and $M(3/2)$ is Lean's `mAvg3Mat`. With triangles, $N$ can contain reversed arcs and the Lean gap formula cannot simply be reused. The single-vertex equation is
$$
 2M(3/2)\mathbf1=5d^+-d^--H\mathbf1-H^\top\mathbf1=4e_r.
$$
On a directed cycle of length at least three, using only $[A^2>0]$ would give score two everywhere instead of zero.

We use $v(L)=\max_{x\in\Delta}\min_i(Lx)_i$. A dual is $y\ge0$, $y\ne0$, $y^\top L\le0$. Existence is equivalent to $v(L)\le0$ by minimax. Unweighted PB tests $P_k\mathbf1$ only. For the whole class its equivalence to weighted PB follows by perturbing a strict violation to positive rational weights, clearing denominators and replacing each vertex by independent clones with complete joins. All off-block reach entries lift and freeness precludes a short return to a block. **This operation need not preserve regularity or degree bounds.**

The bridges have different hypotheses.

* A PB witness in $\mathrm{QFree}(k)$ gives $kd^+(v)\le n-1$. In $\mathrm{QFree}(k+1)$ the same ball also misses $O(v)$, giving $(k+1)d^+(v)\le n-1$. See [AllQPowerBall.lean](../../../LeanCH/DATG/AllQPowerBall.lean).
* On $\mathrm{QFree}(3)$, $M(3/2)\ge I_{\rm mat}+3A-J$. The [single-root reduction, §4](../astra_ch_closure_ch3_ch4/report.md) equates **existence somewhere in a fixed freeness class** of a strict game violation with existence somewhere of the specified single-root equation. Its constructions can change the graph and the degrees. The reduction works separately for cutoff two or three. It does not identify these classes or give the converse of the implication to literal CH.
* On $\mathrm{QFree}(4)$, $H+H^\top\le J-I_{\rm mat}$, so $2M(1)=\overline G_4\ge I_{\rm mat}+4A-J$. At the half endpoint one gets $2M(1/2)\ge I_{\rm mat}+3A+A^\top-J$. This gives the fourfold coefficient on Eulerian weights, and only the threefold forward coefficient directly on arbitrary weights. More precisely, apply the universal half-parameter assertion on the support of a probability $w$ with $Aw=A^\top w$. This gives $w_i+4(Aw)_i\le1$ at some $i$ with $w_i>0$, as in `qfree4_eHalf_implies_ch4_and_ch3`. The [quadratic definition of `WeightedEulerianCH4`](../../../LeanCH/DATG/GeneralReductionsAndTransfer.lean) asks for $\sum w_i^2+4w^\top Aw\le1$. A single row bound does not prove that average. A lone arc has entry two in $2M(1/2)$ where $I_{\rm mat}+4A-J$ has three. This rules out that entrywise inference. It says nothing against a different implication. Here $I_{\rm mat}$ is the identity matrix and $J$ is all ones.

## 2. Exact adversarial search

The search used the cumulative matrices above. For a deliberate change of domain, on the directed triangle the proper backward ball has size two for every $k\ge2$. Thus **PB at radius $k\ge3$ fails on mere $\mathrm{QFree}(2)$**, with uniform margin $k-2$. More generally a directed $k$-cycle gives margin one for $k\ge3$ if the required cutoff is reduced by one. Neither is a gate counterexample.

For the in-domain test, every case in the next table had an integer dual for each of $P_k,2M(1/2),2M(1),2M(3/2)$. The script also directly tests the uniform SVB relaxation. Counts include repeated instances and do not measure isomorphism classes.

| construction | cases |
|---|---:|
| Graded staircases including D21 and the D42 parameters | 2,376 |
| Periodic funnels with partial joins and irregular chords | 1,650 |
| Perturbed powers with girth-safe long jumps | 132 |
| Sawtooth independent blow-ups and edge deletions | 33 |
| D84 outerplanar examples and variants with a return path | 22 |
| Dense asymmetric orientations and cone modifications | 384 |
| D87 weighted paths, closed paths and chorded cycles | 6 |
| **Total** | **4,603** |

There were 745 graphs of girth three, 382 of girth four and 3,476 with girth at least five, allowing infinite girth. The PB sample size was 767 at radius two, 386 each at seven and eight, and 383 at every other radius through twelve. Exactly 52 of the 4,603 had $2M(3/2)\mathbf1=0$. None had a nonnegative nonzero vector. A separate enumeration of all $3^{10}=59,049$ labeled oriented graphs on five vertices, with missing pairs allowed, found 99 zero vectors and no nonnegative nonzero vector.

The staircase links follow [the L02 construction](../neon_ch_closure_allq_l02_pb/report.md). The orbit calculation retains sets of (shift, target type) pairs, taking unions after every step. Period $k m+1$ exceeds the advance in $k$ steps, and zero-shift arcs increase the type. The action by layer translation has equal orbit sizes. A type dual repeated on each layer therefore has exactly the quotient column scores at **every** vertex, proving the assertion even against nonperiodic weights. For the three-type, maximum-shift-three staircases the replay also computes all full balls. The path weights at seven and eight come from [the complementary clipping obstruction, §2](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md). In addition to dual checks, both lists are multiplied directly into the four games on each corresponding variant. A DAG has a sink, so closing the paths and adding shortcuts provides the more informative test.

On [D83, §2, $g=4$](../astra_u1_pure_linear_masterq_closure/report.md) the script separately rebuilds the actual strong 1,106-vertex graph, including the arc $u_2\to c_{00}$ that breaks translation symmetry. Its girth is four. For $P_2,P_3,2M(1),2M(3/2)$ use the indicator of the roots. For $2M(1/2)$ give each root 51 and each $c_{i0}$ two, with all other coordinates zero. The verifier checks all 1,106 columns of each product. No symmetry assumption is needed. Affinity covers the interval $[1,3/2]$ with the root indicator.

A separate parity test gives 44 more PB duals. For each $2\le k\le12$ use a directed cycle of length $m=k+1$ or $k+2$, retaining its arc $0\to1$. Add a detour $0\to m\to m+1\to\cdots\to 2k+2\to1$ and a shortcut $0\to m+1$. The only cycle lengths are $m,2k+2,2k+3$. The script checks the diagonal of each exact walk relation through $2k$ and tests both orientations. Thus each short-cycle exclusion is tested in the presence of cycles forbidden by the other, and a pair of endpoints has walks of opposite parities through length two.

The small games use integer dictionary pivots for $\max\sum y_i$ subject to $(L+bJ)^\top y\le\mathbf1$, $y\ge0$, with $L+bJ>0$. Reaching $b\sum y_i\ge1$ suffices. Every returned integer vector is checked directly against the original columns. A pivot trace or a numerical tolerance is unnecessary for the conclusions. Including the 352 additional D84 checks below, the total is $4\cdot4603+5+44+352=18,813$ game instances with exact duals. The exhaustive five-vertex check concerns uniform scores only.

### A common dual for both D84 graphs at all radii

**Theorem.** Suppose a $\mathrm{QFree}(k)$ graph, $k\ge2$, contains an induced $p$th power of a directed cycle on $C$ of length $L>kp$, with steps $1,\ldots,p$ and $p\ge1$. For every $v\notin C$ assume
$$
 r_v=|I(v)\cap C|\le p,\qquad b_v=|O(v)\cap C|\ge r_v .
$$
Then $\mathbf1_C$ is a common dual for every $P_j$ with $2\le j\le k$ and every $M(c)$ with $c\ge1/2$. Arcs within the exterior are unrestricted subject to freeness.

*Proof.* Columns inside $C$ already have zero sums over the core when computed on the cycle power alone. Extra walks can only decrease those sums. For an outside column with $r=r_v=0$, the PB inequality is immediate. The skew column is nonpositive since the coefficient $2-2c$ of $A^\top$ in $2M(c)$ is at most one and the forward ball contains all $b=b_v$ outgoing neighbors in $C$.

Suppose $r>0$. A nonempty set of $s$ cycle positions, together with its translates by $1,\ldots,t$, covers at least $\min(L,s+t)$ positions. Each unit expansion increases the size until the cycle is full. The same holds backwards. Thus the forward $j$-ball from $v$ contains at least $\min(L,b+(j-1)p)\ge jr$ cycle positions. This proves the PB column bound. At radius two the forward and backward counts on the cycle are at least $b+r$ and $2r$, respectively, since $b+r\le L$ by orientation. The sum of column $v$ of $2M(c)$ over $C$ is at most
$$
 (2+2c)r+(2-2c)b-(b+3r)=(2c-1)(r-b)\le0 .
$$
This proves the theorem.

Apply it with $p=1$ to [D84, Eqs. (9)–(10)](../astra_u2_allq_master_ccq_and_dnn/report.md) for every $q\ge3$ and $k=q$. In $H_q$ no outside vertex receives from the cycle. In the original strong $H_q^\star$ the only one that does is $p_1$, receiving from 0 and sending to 1 and 2. The column of $t$ is strictly negative at $c=3/2$ in both graphs, since $t$ sends to 2 and 3 and receives nothing from $C$. Thus the sum of uniform scores over $C$ is strictly negative, also excluding the SVB relaxation. Independent blow-ups inherit the same dual by distributing each original coordinate among its clones. The positive column demand for PB is met entirely by walks along the cycle after the first step.

The replay reconstructs both original graphs at $q=46,126$, the two separation thresholds for the earlier LP. It checks girth, strong connectivity where claimed, and every column at all radii $2,\ldots,q$ and the three skew parameters in §2. These are additional to the short return-path variants in the main panel.

## 3. Two-sided growth at a minimum cut

**Theorem.** For each of the following pairs of degree and radius range, every nonempty doubly $d$-regular $\mathrm{QFree}(k)$ digraph has a vertex with at least $dk$ proper backward ball endpoints. The forward assertion holds too, possibly at a different vertex.

| $d$ | $k$ |
|---:|---:|
| 4 | all $k\ge2$ |
| 5 | $k\ge6$ |
| 6–13 | as in §1, by the potential estimate below |

This is an **unweighted existence** theorem. Pointwise growth and the statement for arbitrary weights on the same regular graph would each require an additional argument. The $d=4,k=2$ entry is the prior Hall-predecessor theorem [Wave 11, Theorem 5D](../wave11_slot6_walk_hypergraph_pbk/report.md). There the matching supplies four distinct strict second predecessors in addition to the four first predecessors. We prove the other entries below. For degrees 5 through 13 the table records the ranges proved by this argument without asserting sharpness.

It suffices to prove forward growth and reverse the arcs. Each strong component of a regular digraph is isolated by cut balance, so assume strong connectivity. Write $a$ for vertex connectivity, the minimum forward boundary over nonempty subsets whose closed expansion is proper. If $a\ge d-2$, the [bidirectional atom theorem](../wave13_s5_regular_kappaminus_jacobi/report.md) gives a vertex $v$ at which every set containing $v$ and missing its in-neighbors has forward boundary at least $d$. In particular this applies to the closed balls through radius $k-1$ by $\mathrm{QFree}(k)$. Summing the increments proves the claim. Put $h=d-3$. We henceforth have $1\le a\le h$.

### A bound for cyclic induced subgraphs

Write $e(U,W)$ for the number of arcs from $U$ to $W$. For an induced cyclic subgraph on $H$, let $z=e(H,V\setminus H)=e(V\setminus H,H)$ and let $g$ be the length of a shortest directed cycle within $H$. We strengthen the shortest-cycle count in [Wave 11, Theorem 6.0](../wave11_slot6_walk_hypergraph_pbk/report.md). For $d=4,5$ and $g\ge4$,
$$
 d^2 |H|\ \ge\ (5d^2-10d+6) g-2(2d-3)z. \tag{A}
$$

Let the cycle be $Z=(z_i)_{i\bmod g}$. It has no chord by minimality. A directed path in $H$ from $z_i$ to $z_j$ with internal vertices off $Z$ and length $l<g$ has $j-i\pmod g\in\{1,\ldots,l\}$, by closing along $Z$. Split $H\setminus Z$ into $A,B,J,K$ according as the only contacts with $Z$ are incoming from $Z$, only outgoing to $Z$, both, or neither. Each vertex of $J$ has at most three total contacts. Indeed every starting and ending index across that vertex must differ by one or two. With two starts the possible ends lie in the intersection of two distinct translates of $\{1,2\}$, of size at most one.

Set $P=\{x\in A: e(Z,\{x\})\ge4\}$, $K_P=K\cap O(P)$, where $O$ denotes out-image. Every successor of $P$ in $H$ lies in $A\cup K_P$. A successor sending to $Z$ would give a path of length three to one fixed end from at least four starts, impossible since $g\ge4$. For $w=e(Z,A)$ we have
$$
 w\le3|A|+(d-3)|P|,\qquad
 w+d|P|\le d(|A|+|K_P|)+e(P,V\setminus H).
$$
The second inequality counts distinct arcs in the incoming capacity of $A\cup K_P$. Multiply the first by $d$ and the second by $d-3$ to obtain
$$
 (2d-3) w\le d^2 |A|+d(d-3)|K_P|+(d-3)e(P,V\setminus H).
$$
Reverse the argument on $B$, writing $Q$ for vertices of $B$ sending at least four arcs to $Z$, and $K_Q=K\cap I(Q)$ for their predecessors in $K$.

For $d=4,5$ even counting $K$ twice costs at most $d^2|K|$, since $2d(d-3)\le d^2$.

Let $m$ count arcs in both directions between $Z$ and $V\setminus H$. There are $2(d-1)g-m$ contacts with $H\setminus Z$. The two outer losses from $P,Q$ total at most $2z-m$. Adding the two inequalities and the contribution from $J$, using $3(2d-3)\le d^2$, gives
$$
 (2d-3)(2(d-1)g-m)\le d^2(|H|-g)+(d-3)(2z-m).
$$
Now $m\le2z$ gives Eq. (A).

### Growing on both sides

Partition $V=S\sqcup C\sqcup T$ with $S,T\ne\varnothing$, no arcs from $S$ to $T$, and $|C|=a$. Choose $T$ of minimum size among such partitions. Its induced graph is strong, since otherwise a proper source component inside it could replace $T$, moving the remaining vertices to $S$. It has internal indegree at least $d-a\ge3$, so it is nontrivial and strong connectivity gives positive internal outdegree. The internal outdegree in $S$ is at least $d-a$. Every connector $t\in C$ receives from $S$ and sends into $T$, since otherwise it could be moved to $T$ or $S$, respectively, reducing the cut.

Fix $u\in S,t\in C$ with $u\to t$, write $r=|O(t)\cap T|\ge1$, and let $R=e(C,T)=e(T,V\setminus T)$. Thus $R-r\le d(h-1)$, counting the arcs into $T$ from the other connectors. Define $X_i$ to be the closed forward ball of radius $i$ from $u$ inside $S$. Let $Y_i$ be the closed forward expansion inside $T$ of radius $i$ from $O(t)\cap T$. Write $c$ for the number of vertices of $C$ reached from $u$ in at most $k$ steps in the full graph. Then $1\le c\le h$ and the proper forward ball has size at least
$$
                      |X_k|+|Y_{k-2}|+c-1. \tag{B}
$$

For the two sequences $X,Y$ use parameter pairs $(p,j)=(1,c),(0,h)$, respectively. Define integer thresholds and a nondecreasing map on all integers, including negative ones,
$$
 L_b(p,j)=p+\left\lceil
 \frac{(5d^2-10d+6)(k+1)-2(2d-3)(d(j+b)-p)}{d^2}
 \right\rceil,\qquad
 F_{p,j}(x)=x+\sum_{b=0}^{d-1}[x<L_b(p,j)].
$$
The thresholds decrease strictly in $b$, since their unrounded spacing is $2(2d-3)/d>1$. Thus each unit increase in $x$ loses at most one indicator.

Consider a prefix set $W=X_i$ for $0\le i<k$, or $W=Y_i$ for $0\le i<k-2$, and write $b$ for the size of its forward boundary within its own side. Its next size is $|W|+b$.

* **Cyclic prefix.** For $Y_i$ use $H=W$, with outgoing loss at most $R+db\le d(h+b)$. For $X_i$ use $H=W\setminus\{u\}$. No arc from $W$ enters $u$ by the girth assumption, so the cycle survives. The outgoing loss of $W$ is at most $d(c+b)$ since each arc from $W$ leaving $S$ hits one of the $c$ reached connectors. Removing $u$ lowers that loss by at least one via $u\to t$. Hence Eq. (A) gives $|W|\ge L_b(p,j)$ if $b<d$. The next size is at least $F_{p,j}(|W|)$, also immediate when $b\ge d$.
* **Acyclic prefix.** Take a sink of the induced DAG on $W$. It has a successor in its side, so it must belong to the newest layer. Otherwise that successor would already be in $W$. Thus these sinks are distinct at different stages. Each sends at least $(d-b)_+$ arcs outside its side. Summed over all such stages the deficits $(d-b)_+$ are at most $dc$ on $S$ and $R$ on $T$. In particular the growth through any initial run of $i$ acyclic prefixes is at least $di$ minus the corresponding budget.

Prefixes are nested, so all acyclic stages come first. Since $F(x)\le x+d$, after those initial stages each actual size dominates the corresponding iterate started at its initial size minus its entire budget. Monotonicity propagates the comparison for the remaining cyclic stages. Consequently
$$
 |X_k|\ge F_{1,c}^{\,k}(1-dc),\qquad
 |Y_{k-2}|\ge F_{0,h}^{\,k-2}(-d(h-1)). \tag{C}
$$

### Integer base cases and induction

In each row the list is the first bound in Eq. (C) plus $c-1$ for $c=1,\ldots,h$, in order. The next column is the second bound in Eq. (C).

| $d$ | $k$ | $S$ and reached connectors, excluding root | $T$ | minimum total |
|---:|---:|:---|---:|---:|
|4|3|8|4|12|
|4|4|11|8|19|
|5|6|20, 17|13|30|
|5|7|23, 21|17|38|

Each row is a finite integer computation from Eq. (C). To cover every larger radius write $F_k,L_{b,k}$ to display the radius dependence for either fixed parameter pair. Since $2(5d^2-10d+6)\ge d^3$ for $4\le d\le5$, we have $L_{b,k+2}\ge L_{b,k}+d$, hence $F_{k+2}(x+d)\ge F_k(x)+d$. For either starting value $s$ in Eq. (C), $F_{k+2}^2(s)\ge s+d$. Indeed $s<L_{d-1,k+2}$ already at the smaller base radius for every parameter pair and the threshold increases with $k$, giving a full first increment. Iterating the comparison by monotonicity shows that increasing $k$ by two adds at least $d$ to each bound in Eq. (C). This proves the inequality for both parities via Eq. (B). The transfer concerns scalar bounds only, so no comparison of balls in different graphs is needed.

### A potential on the complement of a shortest cycle

A second estimate extends the method to **every degree from six through thirteen** at explicit radii. Assume $6\le d\le13$ and $k\ge2d-2$, with $g,Z,H,z$ as in (A). Then
$$
 (d+25)|H|\ \ge\ (19d+7)g-18z. \tag{D}
$$

Put $U=H\setminus Z$. For $x\in U$ let $r_x$ count arcs into $x$ from $Z$ and let $s_x$ count arcs from $x$ into $Z$. If $x$ reaches $y$ within $U$ in $\ell$ steps, $r_xs_y>0$ and $\ell+2<g$, then
$$
                       r_x+s_y\le\ell+3. \tag{E}
$$
Indeed every one of the $r_x$ starts on $Z$ reaches every one of the $s_y$ ends by a walk of length $L=\ell+2$. For each start index $i$, the forbidden end indices form the cyclic interval $i+\{L+1,\ldots,g\}$ by minimality of $g$. The union of these intervals has size at least $\min(g,r_x+g-L-1)$, since adding a unit translate grows any nonempty proper cyclic subset by at least one. All end indices avoid that union. This works for walks as well as simple paths, since a shorter positive closed walk contains a shorter cycle. This proves (E), including $\ell=0$.

Let $a_x=\min(r_x,10)$ and $b_x=\min(s_x,10)$. On $U$ define $\phi(y)$ as the maximum of $-17/2$ and all quantities $a_x-3/2-\ell$ over walks from $x$ to $y$ within $U$ with $r_x>0$, allowing length zero. Only shortest paths matter. Then $|\phi|\le17/2$ and $\phi(x)-\phi(y)\le1$ on every arc within $U$, by extending a walk. Also
$$
 r_x>0\implies \phi(x)\ge a_x-3/2,\qquad
 s_y>0\implies \phi(y)\le 3/2-b_y.
$$
A violating walk in the second assertion would have $\ell\le a_x+b_y-4\le2d-4$, so $\ell+2<g$ and (E) excludes it.

Writing $t_x=r_x+s_x$, we obtain the pointwise bound
$$
 \phi(x)(r_x-s_x)+t_x/2\ \ge\ 9t_x-25.
$$
For one-sided contacts the left side is at least $t_x\min(t_x-1,9)$, and $t_x(t_x-1)-(9t_x-25)=(t_x-5)^2$. For two-sided contacts (E) gives $t_x\le3$. The lower bound $r_x(r_x-1)+s_x(s_x-1)$ suffices for the three possibilities $(1,1),(1,2),(2,1)$.

Let $m$ count the contacts between $Z$ and $V\setminus H$ in both directions. Thus $T_0=\sum_{x\in U}t_x=2(d-1)g-m$, and there are $2z-m$ contacts between $U$ and $V\setminus H$. Equal in- and outdegrees give
$$
 \sum_{x\in U}\phi(x)(r_x-s_x)
 \le\sum_{xy\in E(U)}(\phi(x)-\phi(y))+\tfrac{17}2(2z-m)
 \le e(U,U)+\tfrac{17}2(2z-m).
$$
Indeed the internal outdegree minus internal indegree at $x$ is $r_x-s_x$ plus the incoming minus outgoing contribution from $V\setminus H$. Since $e(U,U)=d|U|-(T_0+2z-m)/2$, summing the pointwise bound yields
$$
 (d+25)|U|\ge9T_0-8(2z-m)
 =18(d-1)g-16z-m\ge18(d-1)g-18z.
$$
Adding back $Z$ proves (D).

In (C) now use the thresholds
$$
 L_b(p,j)=p+\left\lceil\frac{(19d+7)(k+1)-18(d(j+b)-p)}{d+25}\right\rceil.
$$
The spacing $18d/(d+25)>1$ and the inequality $2(19d+7)\ge d(d+25)$ hold for $6\le d\le13$. The starting values in (C) are again below the last threshold at the first base radius for each degree. The same parity induction therefore proves unweighted PB at every $k\ge k_0$ in the table. All $k_0$ satisfy $k_0\ge2d-2$. The last two columns give the minima over $1\le c\le h$ of the sum of the two bounds in (C) plus $c-1$, at consecutive base radii.

| $d$ | $k_0$ | minimum at $k_0$ | minimum at $k_0+1$ |
|---:|---:|---:|---:|
|6|10|62|71|
|7|14|98|108|
|8|20|161|171|
|9|27|243|253|
|10|42|421|432|
|11|67|737|749|
|12|116|1392|1404|
|13|266|3458|3471|

## 4. Consecutive outgoing neighborhoods

**Theorem.** Suppose there is a cyclic ordering of the vertices in which each open outgoing neighborhood is an initial segment of the vertices strictly after its tail. Write its lift as
$$
 O(i)=(i,F(i)]\cap\mathbb Z,\qquad i\le F(i)<i+n,\qquad F(i+n)=F(i)+n .
$$
No monotonicity of $F$ is required. Let $w\ge0$, and put $d=\min_i w(O(i))$. On a $k$-free graph, **every shell** of shortest directed distance $t$, in either direction from any root, has weight at least $d$ for $1\le t\le k$.

*Proof.* The case $d=0$ is immediate. Extend the weights periodically and choose cumulative sums with $W_j-W_{j-1}=w_j$. For a target $j$, let $a(j)$ be the least integer $i\le j-1$ with $W_i>W_{j-1}-d$. It exists since the total weight per period is positive. Every $i\in[a(j),j)$ sends to $j$, since otherwise its outgoing interval has weight at most $W_{j-1}-W_i<d$. The block has weight $W_{j-1}-W_{a(j)-1}\ge d$.

Fix the lift $x$ of the root. For growth in reverse, take the least label $j$ of all vertices reaching $x$ in at most $t-1$ steps, representing each vertex in $(x-n,x]$ and including $x$. The block $[a(j),j)$ cannot reach or cross the label $x-n$, since otherwise the arc from that label to $j$ would give a positive closed walk through length $t$. Thus it contributes at least $d$ new weight. In the forward direction take the largest reached label $j$ in $[x,x+n)$, again including $x$. Its outgoing interval cannot reach or cross $x+n$ for the same reason. It contributes at least $d$ new weight. This proves the theorem.

Consequently **one and the same minimum-outweight vertex** satisfies weighted PB at every radius through $k$ and both forward and reverse ball lower bounds. At radius two write $N=H_2-A$. At this vertex the incoming weight and both strict second-shell weights are at least $d$. Hence for all $\lambda\ge1/2$ the score of
$$
 M(\lambda)=(\lambda+1/2)A-(\lambda-1/2)A^\top-(N+N^\top)/2
$$
is at most $(\lambda+1/2)d-(\lambda-1/2)d-d=0$. The radius-two assertion needs only orientation. The [earlier two-cap argument](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) assumes monotonicity for its general circular interval theorem and addresses a different objective.

## 5. A local parity condition and a sharp ball bound

Call a root $x$ **parity consistent through $k$** in a given direction if there is no vertex reached from it in that direction by both an odd and an even walk of positive length at most $k$. This permits coincidences of lengths of the same parity. The property is automatic on bipartite digraphs. Two paths of opposite parity need not close a directed walk, so a ban on short odd cycles alone does not give this condition.

**Theorem.** In a $k$-free graph with nonnegative weights and minimum outgoing weight $d$, every root $x$ satisfying this condition in the forward direction has
$$
 w(B_k^+(x)\setminus\{x\})\ge kd .
$$
Consequently if $\min_v w(I(v))\ge\min_v w(O(v))$, then weighted PB holds at any minimum-outweight vertex satisfying the condition in reverse. This includes every weighted Eulerian bipartite instance, and the unweighted conclusion holds on bipartite graphs with $\delta^-\ge\delta^+$. The unit-weight bound is attained on a directed even cycle of length greater than $k$.

*Stationary lemma.* A bipartite digraph of directed girth at least $2h$ and minimum outgoing weight at least $d>0$ has total weight at least $2hd$. Here is the short specialization of the [stationary recurrence](../astra_w2_2_even_return_stationary_allq_ch/report.md), which credits the bipartite argument to Bo Ning. Remove zero-weight vertices, preserving the outgoing weights of the others. Choose a stochastic matrix $P$ on arcs with $P_{xy}\le w_y/d$ by normalizing the outgoing weights. Let $\mu$ be a stationary probability and write $\Phi(R)=\sum_x\mu_x\mu(R(x))$, $\beta=d\sum_y\mu_y^2/w_y$. Write $U_j$ for reach at odd lengths from 1 through $2j-1$. For $1\le j<h$ and fixed $x,z$,
$$
 P_z(U_{j+1}(x))\ \ge \sum_{y:\,z\in U_j(y)} P_{xy}
 +\sum_y P_{xy}\frac{d P_{zy}}{w_y}.
$$
If the first term is positive, every successor of $z$ is in $U_{j+1}(x)$. The two sums use disjoint $y$'s by exclusion of closed walks through $2j$, and the right side is at most one by the cap. If the first term vanishes, the second is at most $P_z(O(x))$ by the cap on $P_{xy}$. Averaging against $\mu_x\mu_z$ gives $\Phi(U_{j+1})\ge\Phi(U_j)+\beta$. Also $\Phi(U_1)\ge\beta$ by the same cap and stationarity. Odd reach goes across the bipartition, so
$$
 \tfrac12\ge\Phi(U_h)\ge h\beta\ge hd/\sum_y w_y
$$
by Cauchy–Schwarz.

*Proof of the theorem.* Assume $d>0$. Let $L_i$ be the vertices of shortest forward distance $i$ from $x$. Retain $L_1,\ldots,L_k$, with every outgoing arc from levels below $k$. These arcs stay in the retained levels by freeness, advance at most one level and switch parity by hypothesis. Add a vertex $a$ of weight $d$ sending to all of $L_1$. For odd $k$, direct all of $L_k$ to $a$. For even $k$, add one more vertex $b$ of weight $d$ and direct $L_k$ to $b$ and $b$ to $a$. Include no other arcs. The result is bipartite with minimum outgoing weight at least $d$. Let $r$ be the number of added vertices. A cycle through an added vertex has length at least $k+r$, since going from $L_1$ to $L_k$ uses at least $k-1$ arcs. Every old cycle has length greater than $k$ and is even, hence also at least $k+r$. Apply the lemma with $2h=k+r$ and subtract the $rd$ added weight. This proves the bound.

The parity condition is local to the selected root. Neither a ban on odd cycles through $2k-1$ nor a ban on even cycles through $2k$ implies it. For example, adjoining a parallel two-step route through a new vertex to one arc of a directed cycle of length greater than $2k$ creates both parities between its endpoints and leaves all directed cycles longer than $2k$.

## 6. A connectivity criterion with unequal degrees

Suppose $\delta^+=d\ge2$, $\delta^-\ge d$ and vertex connectivity is at least $d-1$. If the vertices of outdegree greater than $d$ induce an acyclic graph, unweighted PB holds through every allowed radius. In particular, at most $k$ such vertices suffice under $\mathrm{QFree}(k)$. This only requires the degree floor on the incoming side. There is no upper degree hypothesis.

Here is the argument, adapting [the fragment intersection observation, §2.2](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md). For a set $X$ put $\Gamma X=X\cup O(X)$ and $b(X)=|\Gamma X|-|X|$. The boundary is submodular since $\Gamma$ preserves unions and $\Gamma(X\cap Y)\subseteq\Gamma X\cap\Gamma Y$. Call $X$ admissible at $v$ if it contains $v$ and misses $I(v)$. An admissible set of boundary below $d$ has proper expansion because $|I(v)|\ge d$. The minimum admissible boundary at $v$ is unchanged by reversal. Indeed $\{v\}\cup(V\setminus\Gamma X)$ is reverse admissible and its reverse boundary is contained in $\Gamma X\setminus X$. Apply this in both directions.

Connectivity at least $d$ settles every minimum-outdegree vertex by reverse expansion. Otherwise take a smallest nonempty set $F$ of boundary $d-1$ and proper expansion, minimizing size over both orientations. Work in its orientation. Its exterior is a reverse fragment of size at least $|F|$, by the reverse boundary inclusion for the exterior alone and connectivity. Each vertex of $F$ has an internal successor by the degree floor. It also has an internal predecessor, since otherwise deleting that vertex loses at least itself from the expansion, contradicting minimality. Singletons are excluded by the degree floor.

For $v\in F$ an admissible $X$ of boundary below $d$ would likewise be a fragment with exterior at least $|F|$. Thus $b(F\cup X)\ge d-1$, even for a full expansion, since $|V\setminus X|\ge |F|+d-1$. But $F\cap X$ contains $v$ and misses its internal predecessor, so submodularity gives a smaller fragment, impossible. All vertices of $F$ therefore have admissible boundary at least $d$ in both directions. The set contains a cycle and hence some vertex of original outdegree $d$. At that vertex the first $k$ reverse expansion increments are at least $d$, since the closed balls through radius $k-1$ are reverse admissible.

## 7. A degree-three theorem for the pure pencil

For a vertex write $a=d^+$, $b=d^-$, and let $s,t$ count strict second successors and strict second predecessors respectively. A strict second neighbor is in the cumulative ball but outside the corresponding first neighborhood. Put
$$
 R_c=2M(c)\mathbf1,\qquad R_c(v)=2a+\beta(a-b)-s-t,\qquad \beta=2c-1.
$$
At $c=3/2$ this is exactly the integer vector in SVB-3. The [earlier conservation and degree bounds](../wave14_s6_ch3_single_vertex_pe_ssg/report.md) and the [indegree bound at outdegree two, Theorem 5.2C](../wave15_s5_ch3_slot7c1_pe_and_svb3/report.md) motivate the local count below.

Summation gives $\sum_v R_c(v)=2(|A|-|N|)$, counting ordered pairs. In particular SVB-3 requires $|N|=|A|-2$. The [backward packing count, §1](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md) at cutoff three contains other terms even for constant outdegree. It adds the number of strict second pairs whose reverse is absent and the number of incomparable pairs sharing a predecessor or successor. A nonnegative total there need not give the required sign of $|N|-|A|$ by itself. We instead use the individual inequalities at vertices of small outdegree.

**Theorem.** For every $c>1$, in either of the following classes, $R_c\ge0$ forces $R_c=0$.

* Arbitrary QFree(3) graphs with $\Delta^+\le3$.
* Strongly connected QFree(2) graphs with $\delta^+=2$ and $\delta^-\ge2$, with no upper degree bound.

In the first class each nontrivial weak component under this hypothesis is strongly connected and regular of degree 1, 2 or 3. In the second class the graph is 2-regular. Thus both classes exclude even the relaxation of SVB-3 that allows arbitrary nonnegative scores with one or more strict rows. In particular the uniform input has a nonpositive row for every $c\ge1$, by continuity at 1. This last conclusion concerns a fixed input. Nonuniform blow-ups can destroy the degree hypotheses.

**Reduction.** In the first class it suffices to prove rigidity on strongly connected graphs. For a terminal strongly connected component the induced scores can only increase, strictly at the head of any arc entering from outside. Indeed $a,s$ stay fixed, $b,t$ can only decrease and $\beta>1$. Thus rigidity there makes the component isolated and induction applies to the rest. Singletons are immediate. In a nontrivial strongly connected graph $a,b,s,t\ge1$. For example if $s=0$, the nonempty proper out-neighborhood is forward closed by absence of digons. If $a=1$ then $b=s=t=1$, so the unique successor also has outdegree one. Strong connectivity forces a directed cycle with all scores zero. Henceforth $a\ge2$ everywhere.

Call a vertex with $a=2$ low. At a low vertex, a sink in its two-element out-neighborhood has all its successors among the strict second neighbors, so $s\ge2$. Thus $b\le2$, since $b\ge3$ would give $s+t\le4-\beta<3$.

**The case of minimum indegree at least two.** Suppose a low vertex exists. There $b=2$, so a source in its in-neighborhood gives $t\ge2$, forcing $s=t=2$. A sink in its out-neighborhood is therefore low, and the sink's out-neighborhood equals the whole strict second neighborhood of the original vertex. Iterate and take a periodic cycle of choices $x_i$, indexing cyclically. Write
$$
 L_i=O(x_i)=\{x_{i+1},u_i\},\qquad
 L_i\cap L_{i+1}=\varnothing,\qquad O(L_i)\subseteq L_i\cup L_{i+1}.
$$
Their union is forward closed, hence all vertices occur. If $z\in L_i$ has $a>2$, then $z=u_i$ and its only three possible successors are $x_{i+1}$ and both vertices of $L_{i+1}$. It sends to all three. Consequently $I(x_{i+1})=\{x_i,z\}$. The two vertices of $I(x_i)$ lie outside this pair and exhaust the strict second predecessors of $x_{i+1}$. Hence
$$
 I(z)\subseteq\{x_i\}\cup I(x_i).
$$
But $x_{i-1}\in I(x_i)$ cannot send to $z$ since $L_{i-1}\cap L_i=\varnothing$. Thus $b(z)\le2$. Now every vertex has $b\le2\le a$, and equality of the degree sums proves the second assertion.

**Removing the indegree floor for QFree(3) with $\Delta^+\le3$.** Call vertices with $a=3$ high. Their out-neighborhoods are acyclic, so $s\ge2$ there too. No high vertex $f$ can have $b\ge5$. Otherwise $s+t\le6-2\beta<4$, hence $s=2,t=1$ and $\beta\le3/2$. A sink $y$ in $O(f)$ must be low. For any arc $f\to y$,
$$
 t(y)\ge b(f)-b(y)+1
$$
by counting predecessors of $f$ outside $I(y)$. If $b(y)=2$ this gives $s(y)+t(y)\ge6>4$. If $b(y)=1$ it gives at least $7>4+\beta$.

Let $F$ be the high vertices of indegree four. Every low successor of a vertex of $F$ must have indegree one, by the same inequality. A low vertex $y$ sending to $f\in F$ must satisfy $s(y)\ge3$. Indeed if $s(y)=2$, then the other successor of $y$ must be a low sink in $O(y)$, and $f$ must send to it. This gives a low successor of $f$ with two predecessors.

At each $f\in F$ we have $s+t\le6-\beta<5$. Split $F$ into $F_2,F_3$ according as $s=2,3$. Put $B=\{y:b(y)=1\}$. Degree summation gives the exact identity
$$
 |F|=\sum_{y\in B}(a(y)-1)+|\{v:a(v)=3,\ b(v)=2\}|.
$$
Each $f\in F_2$ has three low successors in $B$. Indeed every sink in $O(f)$ is low and has no predecessor within $O(f)$, so acyclicity forces all three to be sinks. These triples are disjoint. If $\beta\ge3$, then $F_3=\varnothing$, and the degree identity already gives $|F|\ge3|F|$, hence $F=\varnothing$. For $1<\beta<3$, none of the vertices in these triples sends to $F$, because $t(y)=4$ gives $s(y)\le\beta<3$. We now handle this remaining parameter range.

For each $y\in B$ with any successors in $F_3$, distribute $a(y)-1$ equally among them. We prove that each $f\in F_3$ receives at least one unit. Write $A=I(f)$. Since $t(f)=1$, exactly one vertex $p$ outside $A$ sends into $A$. The four vertices of $A$ either induce an acyclic graph or form a directed four-cycle with no chord, by QFree(3). In the former case the first vertex in a topological order belongs to $B$. In the latter case some vertex belongs to $B$ since $p$ sends to at most three. If at least two belong to $B$, each contributes at least $1/2$. If there is just one such vertex $y$, it also sends to a vertex of indegree two. On the four-cycle this is its next vertex. In the acyclic case the second vertex in the order needs two predecessors, necessarily $y,p$. Thus $y$ sends to at most $a(y)-1$ members of $F_3$, proving the claim.

We obtain
$$
 |F|\ge\sum_{y\in B}(a(y)-1)\ge3|F_2|+|F_3|.
$$
Consequently $F_2=\varnothing$, every high vertex has indegree different from two, every $f\in F_3$ receives exactly one unit and every $y\in B$ distributes its full amount. In particular every $y\in B$ sends to at most one vertex outside $F$, since otherwise a single recipient would get more than one unit or some amount would be unused.

Suppose now $f\in F_3$, and keep $A,p$ as above.

* If at least two vertices of $A$ belong to $B$, there are exactly two, each low and sending only to $F$, by equality in the allocation. The four-cycle case is impossible since all its vertices have indegree at most two. In the acyclic case take the first vertex outside $B$ in the order. It can receive only from those two vertices and $p$, so has indegree at most three and lies outside $F$. Then it can receive only from $p$, a contradiction.
* If just one vertex belongs to $B$ and $A$ is acyclic, let $u,v$ be the first two vertices. Then $p\to u$, $I(v)=\{p,u\}$, and $b(v)=2$. On a four-cycle with just one vertex in $B$, take consecutive $u,v$ among the other three. Again $p\to u$, $I(v)=\{p,u\}$, and $b(v)=2$. In both cases $u,v\notin F$. Since no high vertex has indegree two, $v$ is low. It sends to $f$, so $s(v)\ge3$, giving $t(v)\le1$. Every predecessor of $p$ is a strict second predecessor of $v$, since $p\to u$ rules out $u\to p$. Thus $p\in B$, contradicting its two successors $u,v$ outside $F$.

This proves $F=\varnothing$, hence $a=b$ everywhere by degree summation. The preceding minimum-indegree argument applies if a low vertex exists. Otherwise both degrees are three everywhere, and a sink and a source in the respective neighborhoods give $s,t\ge3$, forcing $R_c=0$. This completes the proof.

## 8. Rigidity at an arbitrary minimum degree

**Theorem.** Let the graph be strongly connected, $d=\delta^+\ge2$, $\delta^-\ge d$ and $\mathrm{QFree}(d)$. If $2M(c)\mathbf1\ge0$ for any $c>1$, the graph is doubly $d$-regular and all its strict second neighborhoods in either direction have size $d$. In particular every uniform pencil score is zero for every parameter. This excludes SVB-3 without a maximum-degree assumption. By continuity the uniform input also has a nonpositive row at $c=1$.

Use $a,b,s,t,\beta$ from §7. At every vertex with $a=d$, a sink of the acyclic outgoing neighborhood gives $s\ge d$. Thus
$$
 t+\beta(b-d)\le d.
$$
Since $\beta>1$ and $b\ge d$, we have $b<2d$. Among the $b$ predecessors there is a vertex of internal indegree at most one. Otherwise the [minimum-degree-two order bound](../neon_closure_gate3_allq_pb_gbar/report.md), applied in reverse at cutoff $d$, gives at least $2d+1$ vertices. Equivalently one may use the [repository lemma `deltaOutGe2_pointwise_kBall_ge_two_k`](../../../LeanCH/DATG/ParabolicAndPKER.lean) on the reversed induced graph. It follows that $t\ge d-1$, forcing $b=d$. Now the incoming neighborhood is acyclic too. A source in it gives $t\ge d$, so
$$
                    a=d\ \Longrightarrow\ b=s=t=d.                 \tag{F}
$$

### Lifting a sequence of neighborhoods

From a vertex $x_i$ of outdegree $d$, choose a sink $x_{i+1}$ of its outgoing neighborhood $L_i=O(x_i)$. By (F), $O(x_{i+1})$ is the entire strict second neighborhood of $x_i$. The next vertex again has outdegree $d$. Take a periodic cycle of choices, of length $l\ge d+1$, indexing modulo $l$. Then
$$
 |L_i|=d,\qquad L_i\cap L_{i+1}=\varnothing,\qquad
 O(L_i)\subseteq L_i\cup L_{i+1}.
$$
The union is forward closed, hence all of $V$. The sets at nonconsecutive indices might overlap.

For $v\in V$ put $D_v=\{i:v\in L_i\}$. On any arc $u\to v$, each $i\in D_u$ maps to the unique member of $D_v$ in $\{i,i+1\}$. This map is injective because the pairs of positions associated to distinct occurrences of $u$ are disjoint. Thus $|D_u|\le|D_v|$. Strong connectivity makes every size the same $m$, and all maps are bijections preserving cyclic order. Replace vertices by their occurrences and lift each arc by this bijection. This preserves both degrees. The new layers are disjoint, and every arc stays in a layer or goes to the next.

**Two-step reach is also preserved locally.** Consider any two positive walks of length at most two with the same start and end. The induced maps on occurrences are cyclic order preserving bijections. Their relative permutation is a cyclic shift of the target order, so either they coincide or they differ everywhere. In the latter case each starting position $i$ maps to two distinct positions in $\{i,i+1,i+2\}$. Nonconsecutiveness forces these to be $i$ and $i+2$. Thus the set of terminal positions contains both $D_u$ and $D_u+2$, which by equal cardinalities are the same set. A nonempty set invariant under addition of two and without consecutive positions must be a parity class, of size $l/2$. But $nm=ld$ would now give $n=2d$, impossible by orientation and the two degree floors. Consequently all such maps coincide. Their inverses agree as well, proving bijectivity on the forward and backward balls at every occurrence. Freeness is inherited by projection.

Thus (F) still holds in the lifted graph. The following lemma applies with $D=d$, since each lifted layer has size $d$ and is acyclic. Regularity descends by the degree bijections, and (F) then finishes the theorem.

### Splitting a layer at its sinks

**Lemma.** Let $l\ge3$ disjoint cyclically indexed layers $B_i$ each have size $D\ge1$. Each layer induces a DAG. Arcs stay in the same layer or go to the next. Both minimum degrees are at least $D$. Suppose every vertex of outdegree $D$ has indegree $D$ and at most $D$ strict second predecessors in the whole graph. Then both degrees equal $D$ everywhere.

*Proof by induction on $D$.* Every layer sink sends to the entire next layer and so has outdegree $D$. Fix such a sink $y\in B_i$. Let $j$ be its internal indegree and let $P$ consist of the vertices in $B_{i-1}$ missing $y$. Then $|P|=j$. Choose a source $v$ of the nonempty induced graph on $B_{i-1}\setminus P$. Every predecessor of $v$ is a strict second predecessor of $y$, since it belongs to $P$ or to $B_{i-2}$. Therefore the set of strict second predecessors of $y$ is exactly $I(v)$ and has size $D$.

In particular there are no strict second predecessors inside $B_i$. The internal predecessors of $y$ are closed under taking internal predecessors, so if nonempty they contain a source of $B_i$. Every source receives from the whole preceding layer. Thus all of $P$ reach $y$ in two steps, also true when $P$ is empty. We have
$$
 I(v)\cap B_{i-1}=P,\qquad |I(v)\cap B_{i-2}|=D-j.
$$
For every $w\in B_{i-1}\setminus P$, all its predecessors in $B_{i-2}$ must belong to $I(v)$. In particular each layer sink in $B_{i-1}$ misses at least $j$ incoming arcs from $B_{i-2}$, so has internal indegree at least $j$.

Start with a sink of maximum internal indegree $j$ over all layers. Propagating the last assertion backwards around the ring shows that **every** layer sink has this same internal indegree. If $j=0$, the DAGs have no internal edges, so the conclusion follows, including the base $D=1$. Otherwise $1\le j<D$. In the last inclusion each preceding sink must have exactly the indicated $D-j$ incoming neighbors in $B_{i-2}$. Hence the sinks of each layer have a common missing set in the preceding layer. Write $P_i\subset B_i$ for the $j$ vertices missing the sinks of $B_{i+1}$ and put $W_i=B_i\setminus P_i$. Applying the inclusion to the sink of $B_{i+2}$ shows that
$$
                         e(P_i,W_{i+1})=0 .
$$
Indeed the vertices of $W_{i+1}$ have all their predecessors from layer $i$ among the same $D-j$ vertices as the sinks in layer $i+1$.

A sink of $P_i$ must send to **all** of $W_i\cup P_{i+1}$, its only $D$ possible targets. Every vertex of $P_i$ has a path within $P_i$ to such a sink, so an arc from $W_i$ to $P_i$ would create a cycle inside $B_i$. Thus the only arcs between the two families are from $P_i$ to $W_i$ or from $W_i$ to $P_{i+1}$.

In fact $W_i$ is independent. Every sink $y$ of $W_i$ is a sink of $B_i$ since there are no arcs from $W_i$ to $P_i$. Every sink of $P_i$ points to $y$. Internal predecessor closure at $y$ and the paths to those sinks imply that all of $P_i$ point to $y$. This accounts for all $j$ of its internal predecessors. Thus no sink of the DAG on $W_i$ has an incoming edge in that DAG, which excludes every edge there.

It follows that **all** vertices of $W_i$ are layer sinks, receive from all of $P_i$ and send to the entire next layer. Restrict to the $P_i$ alone. Each vertex loses precisely $D-j$ neighbors in each direction, namely its outgoing $W_i$ and incoming $W_{i-1}$. The restricted minimum degrees are at least $j$. A vertex of restricted outdegree $j$ had outdegree $D$, hence has restricted indegree $j$. All $D-j$ members of $W_{i-2}$ are strict second predecessors via $W_{i-1}$. These are distinct from every restricted strict second predecessor, which remains strict in the original graph. The restricted count is therefore at most $j$. Induction applies at width $j<D$. Restoring the complete links proves the lemma.

### The equality graphs and their games

In fact the argument **classifies** the graphs with nonnegative uniform scores under the theorem's hypotheses. They are independent blow-ups of powers of directed cycles, with a constant sum of sizes in every window of consecutive successor classes. Here is the descent from the lifted graph.

The induction in the lemma decomposes each layer into the same number $r$ of nonempty independent parts in a linear order. For $j=0$ use one part. At the recursive step take the decomposition of $P_i$ and append $W_i$ as the last part. Within a layer all arcs from earlier to later parts are present. From one layer to the next all arcs from part $a$ to part $b$ are present precisely when $b\le a$. Indeed this holds recursively inside the $P$ family, and the other joins follow from the conclusions about $W_i$. Thus on listing the $lr$ parts in cyclic order every part sends exactly to the next $r$ parts.

Let $S_i$ be the projection of part $i$ back to the original graph. All vertices in $S_i$ have the same outgoing neighborhood, the disjoint union of $S_{i+1},\ldots,S_{i+r}$, by the bijection on outgoing arcs. A part projects injectively because its occurrences have the same layer index. Each projected part is independent by looplessness and identical outgoing neighborhoods. Between the next $r$ parts every earlier part sends to every later one, with the reverse excluded by orientation. This ordered list of parts can therefore be recovered from the induced outgoing neighborhood alone. Nonadjacency, with equality included, recovers the parts and the arcs order them.

If $S_i\cap S_j\ne\varnothing$, the common vertex gives identical ordered lists, in particular $S_{i+1}=S_{j+1}$. Iterating around the circle gives equality at every shift, including the original pair. Taking the least period $L$ of the list now yields a partition into $L$ distinct parts. Each sends exactly to the next $r$ parts. Their sizes satisfy
$$
                    \sum_{a=1}^r |S_{i+a}|=d\qquad\text{for every }i.
$$
Conversely, such a blow-up with $L>dr$ has the required freeness and both degrees and both strict second sizes equal to $d$. Indeed freeness at any cutoff $k$ in a power of this form is equivalent to $L>kr$. A return must advance a positive multiple of $L$, and $L$ itself is a sum of $\lceil L/r\rceil$ jumps of sizes one through $r$. The parts are nonempty and there is no loop at the quotient level.

**All weights on the equality graphs.** For any allowed $k$ give each part total dual weight one, uniformly distributed inside the part. In a column, each orientation of the adjacency contributes $r$, and each orientation of $H_k$ contributes $kr$. Thus the same dual gives zero columns for every $P_k$ and every $M(c)$. It also gives zero rows when used as a primal. Both game values are exactly zero. This conclusion uses the nonnegative uniform score hypothesis through the classification. Merely satisfying the two degree floors and freeness does not establish these all-weight conclusions by this proof.

**Corollary for §7.** In the maximum-outdegree-three theorem the same classification applies separately to every nontrivial component with nonnegative scores. Indeed §7 makes each such component regular of degree $d\le3$, so $\mathrm{QFree}(3)$ implies $\mathrm{QFree}(d)$. For $d=1$ it is already a directed cycle. Together with isolated vertices this gives the entire list of equality graphs in that theorem, subject to its degree and freeness conditions. The games are block diagonal and the zero-score strategies above work component by component.

**Local version.** Rigidity and the same blow-up description (now with $L>2r$) hold already for $c>1/2$ if the girth assumption $\mathrm{QFree}(d)$ is replaced by orientation and acyclicity of *both* neighborhoods at every vertex of outdegree $d$. Indeed the sink and source immediately give $s,t\ge d$ there. Since $\beta>0$, this proves (F). Every lifted layer is a copy of such an outgoing neighborhood. An arc with both endpoints in $L_i$ must lift within layer $i$, since its target cannot also occur in $L_{i+1}$. Here $l\ge3$ follows from orientation and suffices for the argument. The rest is unchanged.

**Positive real weights.** In the local version take any strongly connected oriented graph with at least two vertices and weights $w_v>0$. Set $d=\min_v w(O(v))$ and assume $w(I(v))\ge d$ for all $v$, with both neighborhoods acyclic whenever $w(O(v))=d$. At each such minimizer $2(M(c)w)_v\le0$ for every $c\ge1/2$, by the same sink and source. If $M(c)w\ge0$ everywhere for some $c>1/2$, then the graph is again a blow-up of a cycle power. Each window of $r$ successor parts has weight $d$, and all four neighborhood weights $a,b,s,t$ equal $d$ everywhere.

Indeed (F) holds with weights, and every occurrence receives the positive weight of its underlying vertex. The occurrence argument still uses **counts of indices** in $D_v$. Its final contradiction now reads $m\sum_v w_v=ld$ with $m=l/2$, whereas $\sum_v w_v\ge2d+w_u$ at each $u$. In the splitting lemma interpret all neighborhood and layer sizes as weights. Strict positivity ensures that an inclusion with equal weights is equality and that missing any possible target costs positive weight. The common internal weight $j$ now satisfies $0\le j<D$, as the sink itself has positive weight. Induct on the total number of vertices in the layers, which decreases when the nonempty $W_i$ are removed. This proves the same splitting and the projection is unchanged.

## 9. Tournaments and a signed-energy cut with gaps

On **every tournament**, $v(M(c))=0$ for all $c\ge1/2$. The upper bound is the [double-domination theorem](../../../LeanCH/DATG/SkewPencilAndDeletion.lean) since every arc off directed triangles has $O(j)\subseteq O(i)$ and $I(i)\subseteq I(j)$ for its tail $i$ and head $j$. For the lower bound, $E\ge0$ entrywise on a tournament and the skew game $cU$ has value zero. One cannot assume that $H$ is full. On a transitive tournament it is just $A$.

Here is an extension of the [signed-energy cut on tournaments and orders](../neon_closure_gate2_ch3_ch4_unweighted/report.md) to the entire double-domination class, including graphs with strict two-step relations between nonneighbors. The proof uses the [weighted peeling inequality, Theorem A](../astra_wave10_v11_strategy/report.md) for the positive entries alone. Write
$$
 a_i=w_i(Uw)_i,\quad b_i=w_i(Ew)_i,\quad h=\sum b_i,\qquad w\ge0 .
$$
These letters are local to this section. For every arc $i\to j$ off directed triangles suppose the two inclusions above hold. Then for $h>0$ there is $f\in[0,1]^V$ with at most one fractional coordinate such that
$$
                    b^\top f=h/2,\qquad a^\top f\ge h/2.
$$
For example take two directed triangles sharing exactly one vertex, with no other edges between them, and add a universal sink. The only arcs off triangles point to the sink and have both inclusions. There are negative entries of $E$ between the two triangles and positive entries at the sink. This family of hypotheses permits both signs even in a connected graph.

To prove the claim put $B=\max(E,0)$ entrywise and $C=B-E\ge0$. The matrix $B$ has entries $1/2$ in both positions for each arc off triangles, zero elsewhere. The peeling inequality yields
$$
                   \sum_i x_i |(Ux)_i|\ge x^\top Bx\qquad(x\ge0).
$$
Indeed the two inclusions are precisely the comparison relation in that inequality, and a comparison cannot lie on a triangle. Write $b'_i=w_i(Bw)_i$, $h'=w^\top Bw$.

For completeness take $\tau>0$, $s=\tau+\sqrt{1+\tau^2}$, and use skew minimax on the box $[w,sw]$ to find $x$ in it with $y^\top Ux\ge0$ for all $y$ in that box. The value is zero by skew symmetry. Write $x=p+s q$, $p+q=w$, $p,q\ge0$. At a positive coordinate of $Ux$ the minimizing $x_i$ equals $w_i$, at a negative one it equals $sw_i$. Thus with $z_iw_i=p_i-q_i$, $|z_i|\le1$, we have
$$
 \sum_i x_i |(Ux)_i|=(p-sq)^\top U(p+sq)=s a^\top z.
$$
At zero weights set $z_i=0$. It follows that
$$
 \begin{aligned}
 \|a+\tau b'\|_1-h'
 &\ge s^{-1}x^\top Bx+\tau(p^\top Bp-q^\top Bq)-h'\\
 &=(\sqrt{1+\tau^2}-1)(p^\top Bp+q^\top Bq)\ge0 .
 \end{aligned}
$$
Reversal and continuity give the bound for every real $\tau$. Since $\|b'-b\|_1=w^\top Cw$, this proves the more precise estimate
$$
           \|a+\tau b\|_1\ge h+(1-|\tau|)w^\top Cw
                     \qquad(|\tau|\le1).
$$
For $|\tau|\ge1$, summing the coordinates inside the norm gives at least $|\tau|h$ in absolute value. Minimize the norm over $\tau$. At a minimum choose signs of its nonzero coordinates and values in $[-1,1]$ at zero coordinates so that $b^\top z=0$, possible by the two one-sided derivatives. Then $a^\top z\ge h$. Taking $f=(1+z)/2$ proves the cut, and an extreme maximizer on the sliced cube has at most one fractional coordinate. The [universal cut reduction, §5](../astra_ch_closure_ch3_ch4/report.md) uses the range $c\ge1$. The endpoint $1/2$ requires a separate argument, such as the tournament game bound above.

## 10. Replay and scope

Run from the repository root.

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w5_2_pure_pb_k_and_allq_gbar_unification/verify_astra_w5_2.py
~~~

The script uses Python integers and exact rational comparisons. For §3 it checks twenty base cases (two consecutive radii per degree) and the finite coefficient inequalities. It also checks thirty examples formed by swapping the heads of corresponding arcs between two disjoint cycle powers. It checks every shell in both directions on 132 weighted interval graphs and the pointwise bound in both directions on 132 weighted bipartite graphs.

The equality tests in §8 use powers $1\le r\le5$ with unit classes or repeating sizes $1,\ldots,r$, including overlapping occurrences and weights summing to 60 per class. For §9 the replay tests every labeled tournament on five vertices at weights $(1,2,5,9,19)$ and the two-triangle example with all 64 choices of weights in $\{1,3\}$. It checks the strengthened norm inequality at $-1,0,1$ and every rational breakpoint in the interval, sufficient by piecewise affinity. These graph samples illustrate the general arguments. Only the scalar bounds and base cases enter the regular proof.

The recorded run completed in 17.17 seconds with exit code 0, no warnings and peak resident size 126,316 KiB under GNU time. The verifier uses the standard library and writes no files.

**Open.** I do not settle PB under either short-cycle parity exclusion by itself. The [odd-return theorem](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md) and the [even-return recurrence](../astra_w2_2_even_return_stationary_allq_ch/report.md) give order or weighted CH bounds under their own hypotheses. The parity condition in §5 concerns paths to the same target, and the PB deduction there also compares the two degree floors. Neither follows in general from a ban on one parity of short directed cycles.

Unrestricted PB, unrestricted pure-skew nonpositivity and SVB-3 on arbitrary oriented or triangle-free inputs remain open here. The strongest uniform score results in §§7–8 do not by themselves establish game values on those degree classes. The all-weight assertions in §4 and on the equality graphs in §8, and the exact dual checks in §2, have their own stated domains. Neither unrestricted CH(3) nor unrestricted CH(4) is claimed.

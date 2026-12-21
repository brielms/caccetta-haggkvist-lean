# Turn 45 · Track A · Deletion, selector fibers, radius shipments and conditioning

**PROVED · Main result.** At a fixed cutoff, redistribution on proper deletions forces a strict asymptotic gap below \((q-2)/2\) for \(ne\) in Branch 1. At three the explicit bound is \(46080/92161\), improving to \(1/4\) when both equalizers approach uniform mass in total variation. The argument uses the absence of directed triangles. It allows oriented fractional incidence. See §4.6 for the bounds before optimizing out the density.

**PROVED · Conditioning.** At three, one original parallel round excludes strictness on every tight interval core with arbitrary legal exterior groups and arbitrary subsets of the permitted joins. In a separate infinite family of strict primes, no single forced equation works but two together exclude the weak system.

**KILLED · Three proposed shortcuts.** Triangle-free selector fibers can force arbitrarily large augmented cliques. Cyclic-interval projections fail even on strong graphs with acyclic outgoing neighborhoods admitting an explicit radius shipment. All signed reverse repairs and global forward optimality on one complementary matrix still allow failure of every joint input shift.

**OPEN · Scope.** These are conditional restrictions, class theorems and counterexamples to sufficient strategies. Neither CH at three nor CH for all cutoffs is proved here. The [executive report](turn45_trackA_report.md) separates the results by question. The [offline lab](dag_turn45_trackA_lab.py) checks the finite certificates and algebra used below.

## 1. PROVED · Conventions and implications

Let \(q\ge3,\ k=q-1,\ h=q-2\). A legal graph is finite, nonempty, loopless and oriented, with directed girth greater than \(q\). Use tail rows for adjacency \(A\), and let \(O_i,I_i,F_i\) denote the exits, predecessors and gaps at \(i\). Write \(1\) for the all-ones vector, \(J=11^T\), \(x(S)=\sum_{j\in S}x_j\), and \(e_i\) for a coordinate vector. Symbols local to different sections are independent. Put
\[
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad
 L=I+(q/h)F,\quad Q(z)=z^TLz .
\]
Then \(hL=qJ-B-B^T,\ k^2=1+qh\). Where fractional incidence is allowed, arc rates lie in \([0,1]\) and girth refers to the positive support. The algebraic separation of §5.1 explicitly relaxes orientation. A prime graph has no proper subset of at least two vertices to which every outside vertex has uniform incidence in each direction.

**PROVED · Threshold and game.** For \(x,b\ge0\), the threshold assertion is
\[
 V_A(x;b)=\|(b1-qAx)_+\|^2+(q/h)x^TFx\ge b^2 .
\]
It implies \(Q(z)\ge1\) for \(z\ge0,\ Bz\ge1\) since the clipped residual at one is bounded by \(z\). A cover of mass \(Z<1\) would satisfy \(hQ(z)\le qZ^2-2Z<h\). Thus a nonnegative strict witness \(Kx>0\) is impossible by scaling. In particular constant mass \(1/(1+qd)\) per label would contradict the cover assertion on any legal binary graph of minimum outdegree \(d\ge n/q\). This is the desired CH implication. The two-vector game seeks
\[
 M(t,z)^T>0,\quad t,z\ge0,\qquad
 M=\begin{pmatrix} I+A-J & kA \\ kA^T & I+A^T-J\end{pmatrix},
\]
where the arguments denote stacked columns. Its alternative by separation is a nonzero nonnegative pair with \(M^T(x,y)^T\le0\). The two orientations of the threshold assertion exclude this game by [A33](dag_turn33_trackA.md). A game obtained by substitution concerns the enlarged graph.

**PROVED · Minimal settings.** Branch 1 denotes equality of the first failing threshold and weighted CH orders, with a strict CH witness at that order. Both threshold assertions hold on every proper deletion. The inverse calculations use \(H=K^{-1}>0\) as in the question. In fact the nonnegative version follows by moving a strict witness to a first zero along a kernel direction or an inverse column with a negative entry. A zero in a nonnegative inverse column with positive diagonal is also impossible under proper thresholds. For \(r=He_j,\ \sigma=\sum r\) its full clipped threshold deficit at \(\sigma\) is \(\phi(H_{jj})\) of (B10). If \(H_{jj}>0\) this deals with the whole column. To avoid needing this extra strictness the deletion bounds in §4.6 use only the weak floors \(p_i,\lambda_i\ge e/k\), valid also for \(H\ge0\). The covering setting in §5 separately minimizes the order of a covering failure and then the cost across legal graphs at that order. Neither setting asserts existence.

**PROVED · Dependencies.** The references A39, A41, A43, C40 and C42 mean [A39](dag_turn39_trackA.md), [A41](dag_turn41_trackA.md), [A43](dag_turn43_trackA.md), [C40](dag_turn40_uhp_datg.md) and [C42](dag_turn42_uhp_datg.md). In particular C40 already proves weighted CH at three for acyclic outgoing neighborhoods. The selector question asks for a stronger linear certificate. The estimates using (H1)–(H2) of A43 use their proper packing hypothesis, supplied by proper thresholds. Section 7 uses the original weak system throughout the face tests. It never conditions a second face on the result of a first one.

## 2. PROVED / KILLED / OPEN · Selector packing and the size of the augmented cliques

### 2.1 PROVED · Two new fiber tests

At \(q=3\) suppose every \(O_i\) induces a DAG. Give each row its own topological order of its exits. In induced subgraphs select the last remaining exit, with a hold at an actual sink. Write \(\sigma i\) for the choice and \(P_{i,\sigma i}=1\) for its matrix. The packing in question is a probability \(p\) with
\[
                        3Ap+P^Tp\le1 .
\]
The reduction from [T43 §2](dag_turn43_trackA.md) is important here. If packing fails, take a smallest induced failure for the orders. For \(D=3A^T+P-J\) there is \(y\ge0\) with \(Dy>0\). A source component inherits strictness since the price lost on a row whose selected head disappears is bounded by the discarded mass. A singleton cannot fail. A zero coordinate can likewise be discarded, so the minimum is strong and all strict witnesses are positive. A nonzero kernel direction or a negative entry of an inverse column permits movement to a first zero preserving strictness. Thus \(D^{-1}\ge0\) exists. Normalize \(D^{-T}1\) to obtain
\[
             p>0,\quad \sum p=1,\quad 3Ap+w=(1+c)1,\quad
             w=P^Tp,\quad c>0 .
\]
The other normalization, of \(D^{-1}1\), shows that the predecessor sets of two members in a fiber cannot be nested, including equality since identical rows would result. Three members with pairwise disjoint predecessor sets are impossible by summing their strict inequalities, as the common selected head belongs to none of those sets.

For \(S=S_j=\sigma^{-1}(j)\) let
\[
 T_i=O_i\cap S,\quad m_i=p(T_i),\quad f_i=p(F_i\cap S),\quad
 e_i=p(F_i\setminus(S\cup O_j)).
\]
A terminal has \(T_i=\varnothing\). A selected label \(a\) has \(\sigma^{-1}(a)\ne\varnothing\). A choice \(i\to a\) internal to \(S\) is clean if no label selecting \(a\) hits \(i\). The exact T43 (S1) budget, writing \(I_S=\sum_{i\in S}p_i m_i\), becomes
\[
 \sum_S L_S=-3c,\qquad
 L_S=p(S)^2-6I_S+\sum_{i\in S}(3p_i e_i+w_i^2-2p_iw_i).
 \tag{S4}
\]
Indeed \(p(S)^2=\sum_{i\in S} p_i^2+\sum_{i\in S} p_i f_i+2I_S\) within a fiber. Also \(PA\le F\) by selection and triangle exclusion, \(p^T(F-PA)p=\sum_i p_i(e_i+f_i)\), and \(\|w\|^2=\sum_S p(S)^2\). Expanding \((2p+w)^T(3Ap+w-1)\) gives (S4).

For **every** internal \(i\to a\), put \(b_{ia}=p(S_a\cap I_i)\). The row charges are
\[
 3e_i\ge3(m_i-m_a)+w_i+2w_a-3b_{ia},\qquad
 e_a\ge\sum_{i\in S:i\to a} w_i.                              \tag{S5}
\]
For the first, subtract the equal scores. In the external part \(O_a\setminus O_i\) uses only gaps of \(i\) outside \(O_j\). Each label selecting \(a\) which misses \(i\) as an exit is outside \(S\cup O_j\), and contributes either an extra exit of \(i\) missed by \(a\) or an unused gap of \(i\) missed by \(a\). This gives the additional \(3(w_a-b_{ia})\) over the elementary difference. For the second, each label selecting \(i\) misses \(a\) by selection and is missed by \(a\) by triangle exclusion. It is also outside \(S\cup O_j\).

**PROVED · Theorem.** Packing holds hereditarily if on each nontrivial strongly connected induced subgraph either a predecessor obstruction above occurs or every fiber passes one of the following tests. Isolated labels in a fiber may be dropped from its tests since they contribute nonnegative terms in the original form \(\sum_{i\in S}[p_i f_i+3p_i e_i+(p_i-w_i)^2]-4I_S\).

* **Terminal test.** In the fiber the nonterminals induce an underlying triangle-free graph. Each nonterminal has at least one terminal successor and all its edges to terminals are clean. Terminals can be selected and shared freely.
* **Order test.** The fiber is a DAG with bipartite underlying graph. Its nonisolated members receive no selections. There is no bound on path length, branching, merging, or clique size after augmenting the relation as in T43.

These are sufficient tests, separately available in each fiber. On an underlying \(K_4\)-free graph every fiber is triangle-free by adjoining \(j\). Thus the first test removes the old restriction on selected terminals, and the second can be used even with arbitrarily large forced augmented cliques. For prescribed orders the tests concern the inherited choices on the possible minimal supports. Any sink may be put last in an individual row.

Packing gives the unsigned certificate with \(a=3P^Tp,\ b=3p\), because \(PA\le F\). For completeness, the unsigned conditions \(1^Ta=3,\ Fb\ge A^Ta,\ a/3+Ab\le1\) exclude \(3Ax+y\ge1,\ Fx\le A^Ty,\ \sum y<1\) by pairing with \(a/3\), and also exclude strict first rows at \(\sum y=1\). A strict game gives the latter system with \(x=(t+2z)/(3\sum t),\ y=t/\sum t\), using \(F(t+2z)+s+2s'=3A^Tt\) for its two scores. The total of \(t\) is positive since otherwise the second scores are nonpositive. For a first induced threshold failure minimize at threshold one. Capping coordinates at \(1/3\) preserves already clipped rows that see them and only reduces the gap term. A minimizer exists and is positive by deletion. Differentiation on the orthant gives \(Fx=A^Ty,\ y=(1-3Ax)_+\), and pairing with \(x\) gives \(V_A(x;1)=\sum y<1\). This proves the hereditary threshold implication. **OPEN** whether the packing or the unsigned certificate always exists on the whole class, even restricting to \(K_4\)-free graphs.

### 2.2 PROVED · Fractional terminal choices can pay selected terminals

Write \(U,Z\) for the nonterminals and terminals in a nontrivial fiber after dropping isolated labels. Put \(u=p(U),z=p(Z), r_i=p(T_i\cap Z)\) for \(i\in U\), and \(q_a=p(I_a\cap U)\) for \(a\in Z\). Let
\[
             D_*=\sum_{i\in U}p_i(z-r_i)=\sum_{a\in Z}p_a(u-q_a).
\]
The following proof even allows \(b_{ia}\le w_a/3\) on the terminal arcs at the putative minimum. This latter condition is a mass-dependent refinement, automatic for clean choices. For each \(i\in U\), **average** the first charge (S5) over \(a\in T_i\cap Z\) with weights \(p_a/r_i\). It gives
\[
            3e_i\ge3m_i+w_i+\sum_{a\in T_i\cap Z}p_aw_a/r_i .
\]
Use the second charge on \(Z\). Then \(L_S\) is at least
\[
 (u+z)^2-3I_S
 -\tfrac14\sum_{i\in U}(p_i-3r_i)_+^2
 -\sum_{a\in Z}p_a^2(1-q_a/(2z))_+^2 .                       \tag{S6}
\]
Indeed the coefficient of \(w_i\) besides its square on \(U\) is \(3r_i-p_i\), and that of \(w_a\) on \(Z\) is at least \(-2p_a+p_a q_a/z\). Minimize independently over nonnegative coordinates.

Triangle-freeness on \(U\) gives \(I_S\le u^2/4+uz-D_*\). For the internal edge sum, merge nonadjacent positive labels toward the one with larger weighted neighbor sum until a clique remains. Thus the first two terms in (S6) pay \((z-u/2)^2+3D_*\). The first loss is at most \((u-3z)_+^2/4+3D_*/2\), since increasing \(r_i\) to \(z\) decreases the unscaled square by at most \(6p_i(z-r_i)\). For the second loss use \(p_a^2\le zp_a\). The function \((1-v/(2z))_+^2\) has slope magnitude at most \(1/z\) on the nonnegative axis. Raising \(q_a\) to \(u\) therefore bounds this loss by \((z-u/2)_+^2+D_*\). The two positive-part squares are paid by \((z-u/2)^2\) since \(z\ge0\) and they cannot both be positive. This leaves at least \(D_*/2\). In particular there is no requirement that each row choose every selected terminal to which it sends.

### 2.3 PROVED · A prefix potential for bipartite DAGs

Here \(w_i=0\) on the retained fiber. Process its vertices in **reverse** topological order. Write \(X_s,Y_s\) for the cumulative masses in the two colors through position \(s\), starting at zero, and define
\[
 G_t=\max_{0\le s\le t}\min(Y_t-Y_s,X_s-Y_s),\qquad
 H_t=\max_{0\le s\le t}\min(X_t-X_s,Y_s-X_s).
\]
Both are nonnegative and nondecreasing. Let \(R_t\) sum the following products over the first \(t\) positions. For a new first-color mass \(x\) add \(xG_{t-1}\), and for a second-color mass \(y\) add \(yH_{t-1}\).

For a first-color label \(i\) next after prefix \(t\), choose its **first processed** successor \(a\) and let \(s\) be the prefix immediately before \(a\). Then \(m_i\le Y_t-Y_s,\ m_a\le X_s\). By (S5),
\[
 2m_i-e_i\le m_i+\min(m_i,m_a)\le Y_t+G_t.
\]
For the last inequality the excess over \(Y_t\) is at most \(\min(Y_t-2Y_s,X_s-Y_s)\). A terminal satisfies the bound directly. Reverse the colors for a second-color label. Summing shows \(2I_S-\sum p_i e_i\le XY+R\) for the final totals.

**PROVED · Prefix inequality.** At every prefix, suppressing its index,
\[
          R\le XG+YH-G^2-GH-H^2,\qquad X,Y\ge G+H.             \tag{S7}
\]
To see the latter bounds, take witnesses for the two positive maxima. If the \(G\)-witness occurs later, at that witness \(X_s\ge Y_s+G\) and \(Y_s\ge H\) by the earlier witness. Also \(Y_t\ge Y_s+G\). The other order interchanges colors. When a maximum vanishes the same conclusion follows from the one witness.

Induct on the prefix for the first inequality. Both maxima zero is immediate. Take the later of the witnesses for positive maxima, say the one for \(G>0\) at \(s<t\). At that time \(H_s=H\), since for the earlier \(H\)-witness \(l\), \(X_s\ge Y_s\ge Y_l\ge X_l+H\). This also holds if \(H=0\). Put \(g=G_s\). Then \(X_s\ge G+Y_s\ge G+g+H\). Apply induction at \(s\), bounding all later marginal gains by \(G,H\), respectively. The desired upper bound exceeds the inductive one plus these increments by precisely \((G-g)(X_s-G-g-H)\ge0\). This proves (S7).

Finally set \(A_*=2X-Y-3G,\ B_*=2Y-X-3H\). Then
\[
 3[(X+Y)^2-3(XY+R)]\ge A_*^2+A_*B_*+B_*^2\ge0.
\]
Consequently \(L_S\ge0\) from (S4). Both tests now contradict strict negativity when applied on every fiber. This proof retains the intermediate masses that clique compression can discard.

### 2.4 KILLED · Triangle-free fibers do not bound augmented cliques

Use \(r\ge4\) labels \(a_1,\ldots,a_r\) and \(r-1\) labels \(b_1,\ldots,b_{r-1}\), with exactly
\[
             a_i\to b_i,\qquad b_i\to a_j\quad(j>i).
\]
This is a bipartite DAG \(S\) with a directed spanning path. Each \(a_i\), \(i<r\), has just one internal successor. Therefore every T43 augmentation adding the exits of a chosen internal sink contains the transitive \(r\)-clique on the \(a\)'s. The same holds for fractional choices. On the indicator of these \(r\) labels the T43 (S3) budget **before** the subtracted squares is at most
\[
                  r^2-3\binom r2=r(3-r)/2<0.
\]
Even an internal directed square, with each choice forced, gives the two reciprocal diagonals in the augmentation and budget \(16-24=-8\). These are obstructions to that sufficient charge only.

**PROVED · Strong \(K_4\)-free realizations.** Give every member of \(S\) the extra exit 0 and select it. Include \(0\to1\to2\). Make one predecessor row for each color, hitting the entire color and selecting \(a_r,b_1\) respectively. Also make a row per pair \(a_i,b_i\), hitting both and selecting \(b_i\). Each predecessor row receives from its own private label, and 2 sends to those private labels. Use no other arcs. The private labels select their only exits and 2 selects any of them. All \(a_i\to b_i\) choices are unclean. The graph is strong, every cycle through 0 has length at least six, and the only other possible cycles are internal to \(S\). Every exit set is acyclic. A clique containing 0 or a predecessor row has at most three labels by bipartiteness, and a private label has only two neighbors. The same construction uses a directed square for \(S\) with the two colors opposite pairs, predecessor rows on all four directed edges selecting their heads, and the color rows selecting one label per color.

One can instead append a single label sending only to 0, hit and selected by every predecessor row. This extra member of the fiber of 0 is isolated there. All the nonisolated members are now unselected. For the ordered construction §2.3 applies to this whole fiber even though (S3) fails on it. All other fibers have no internal edges. These are statements about the displayed choices. The hereditary tests still require checking possible induced minima.

**PROVED · Prime realizations on the exact LP boundary.** A second family permits general acyclic outgoing neighborhoods. On \(C_{3d+1}^{1,\ldots,d}\), \(d\ge2\), replace position 0 by the ordered \(S\) above. Delete any **nonempty** subset of arcs from \(S\setminus\{a_r\}\) to positions \(1,\ldots,d-1\). All other prescribed joins are complete and there are no further arcs. Legality follows by projection and the ordering in a forward window makes the outgoing neighborhoods acyclic. Strong connectivity uses the surviving exits to position \(d\) and the in-joins. Every selector is forced. On a singleton row it projects to step \(d\), using \(a_r\) when landing in \(S\), and every member of \(S\) selects position \(d\). Indeed every nonterminal in the substituted cell has an internal successor and \(a_r\) keeps all forward exits. The incoming selection from position \(-d\) makes the internal choices \(b_i\to a_r\) unclean. The large augmented clique remains forced.

The uniform law on the quotient lifted to \(a_1\) passes \(3Ap+P^Tp\le1\). The uniform law lifted instead to \(a_r\) satisfies \(3A^Ty+Py=1\), since all incoming core masses are preserved and every chosen label carries one quotient atom. Thus the LP optimum is exactly one. In fact any packing must have all \(3d\) singleton coordinates positive. Indeed the second law forces equality in every singleton packing row. Those rows can be missing exit mass only on **outgoing** joins from \(S\), so the projected probability obeys tight quotient equations on all rows except possibly 0. Their sum on the quotient is fixed, so all equations are tight and invertibility modulo 3 forces uniformity.

To verify primeness, the interval itself is prime. Take two members of a module with forward distance at most half the circumference. Their first member's immediate successor must belong, since otherwise it distinguishes them. Consecutive members force the vertex \(d+1\) steps ahead of the first. Applying the first observation again propagates consecutive membership around the interval. The DAG \(S\) is also prime. A module meeting two positions of its directed spanning path must contain every intervening position, since a first outside path successor distinguishes the preceding member from a later one by acyclicity. An external path predecessor or successor of a nonsingleton consecutive interval would form an underlying triangle with its first or last pair. A proper module in the expanded graph cannot meet two singleton positions, since restriction to the intact core through \(a_r\) forces the whole core, and every remaining member of \(S\) receives from and sends to that core. A module wholly inside \(S\) is excluded by its primeness and by a deleted join distinguishing \(S\). If a proper module meets only one singleton and also meets \(S\), its intersection with \(S\) is a module there, and cannot contain \(a_r\) by the intact core. Thus it contains just one member of \(S\). This pair is impossible. The singleton has a different predecessor interval on the remaining singletons. More explicitly, if its position \(l\) belongs to the last \(d\) positions, removing it leaves only \(d-1\) singleton predecessors for the \(S\)-member and \(d\) for \(l\). If \(1\le l\le d\), \(a_r\) distinguishes them. In all other cases the two intervals of length \(d\) are distinct.

### 2.5 PROVED · Exact targeted searches, sampled scope

The first search starts from the square and ordered constructions with dirty choices, protecting the fiber and all selected exits. Two cooling streams add legal arcs while preserving selection and outgoing acyclicity, one also enforcing \(K_4\)-freeness. Previously added arcs may be dropped. The two LPs minimize \(\sum y\), respectively subject to \((3A^T+P)y\ge1\) and to \(3Ax+y\ge1,\ Fx\le A^Ty\), with all variables nonnegative. The score is the first minimum plus one tenth of the second. Values at least one certify the corresponding packing or unsigned certificate, by linear duality. Both optima have matching integer-scaled primal and dual witnesses.

All **208** distinct labeled trials were strong and prime. Every trial had a forced augmented four-clique or larger and an unclean choice. Exactly 106 were \(K_4\)-free. Neither predecessor obstruction applied in 187 trials, including 102 of the \(K_4\)-free ones. Both graph classes had minimum selector value \(13/12\). The smallest unsigned values were \(1036/561\) on the \(K_4\)-free trials and \(16/9\) on the others.

A separate interval search preserved the representative packing and forced augmented clique while deleting joins, sometimes also preserving the exact dual law above. Of 57 distinct cases, 54 were prime, 30 attained selector optimum one, and 27 had both properties. The least unsigned optimum was \(144300/143959\). These searches do not prove universal feasibility. **OPEN** in particular are cyclic fibers without the predecessor exclusions and uncontrolled overlap of incoming selections with terminal edges.

## 3. KILLED / PROVED · Interval projections fail at every cutoff from four on

### 3.1 PROVED · An obstruction independent of the host kernel

Use the flexible projection of [A43 §3](dag_turn43_trackA.md), with arbitrary stochastic root matrix \(D_0\), arbitrary retained roots \(R\), and disjoint nonempty landing sets. The only conditions needed for this obstruction are
\[
 O_w\subseteq R,\qquad A_{w,R}\le (A_DD_0^T)_{j,*}\quad(w\in L_j),\qquad
 F[R]-D_0F_DD_0^T\text{ copositive}.
\]
For every exit \(u\) of \(w\), **all** its image labels belong to \(O^D_j\), since the average of indicators is one. The gap condition says that images of equal or adjacent roots are pairwise equal or adjacent in the host. Indeed testing a basis vector and then a sum of two basis vectors gives this since the subtracted terms are nonnegative. In particular choosing a single label from each positive support cannot evade the obstruction.

Suppose \(D=C_N^{1,\ldots,d}\), \(N\ge qd+1,\ d\ge1\). Pick one landing at each of the \(q\) labels \(0,d,\ldots,(q-1)d\), in this cyclic order. Their actual exit sets must be **pairwise disjoint**, since the forward windows in \(D\) are. For nonconsecutive picked positions the exit sets must in addition have **no arc in either direction between them**. The two forward windows are separated by at least \(d+1\) in both directions. This argument does not prescribe a host kernel or use the size of a landing set. In particular if every pair of exit sets intersects or has an arc between the sets, all interval projections fail for \(q\ge4\).

### 3.2 KILLED · An infinite family with acyclic outgoing neighborhoods

For any \(q\ge4\), take \(q+1\le m<3q/2,\ s\ge q+1\) and vertices \((i,x)\in\mathbb Z_m\times\mathbb Z_s\). Use exactly
\[
 (i,x)\to(i,x+1),\qquad (i,x)\to(i+1,y)\quad(y\ne x).
 \tag{R3}
\]
The graph is strong. Its girth is \(\min(m,s)\). A cycle either winds in the first coordinate or stays within a layer, and a proper coloring of the \(m\)-cycle by three of the \(s\) labels gives a cycle of length \(m\). Each outgoing neighborhood consists of a broken cycle with an extra vertex sending to part of it. There are \(m\) disjoint directed cycles, so every feedback vertex set has size at least \(m\).

Two landings from one layer have a common exit. Landings in layers at distance one or two have an arc between their exit sets. At distance one, an exit in the earlier landing's next layer can hit one in the later landing's next layer. At distance two, use the later landing's internal successor and choose one of the earlier landing's next-layer exits with a different coordinate. Thus the \(q\) selected landings of §3.1 occupy distinct layers, and every three consecutive layers contain at most two of them, since three labels in cyclic order of length \(q\ge4\) cannot all be pairwise consecutive. Summing gives \(3q\le2m\), impossible. This kills **all** the indicated cyclic-interval projections. For \(q\ge5\) one may take \(m=q+2,\ s\ge m\), so the graph has no \((q+1)\)-cycle.

### 3.3 PROVED · A direct kernel nevertheless works on the whole family

Let \(P_0\) be the shift \((i,x)\mapsto(i+1,x-1)\) and \(P=h^{-1}\sum_{a=1}^h P_0^a\). Each summand is a reachable permutation. Its row of \(P_0^a A\) hits \((i+a,x-a+1)\) and all of layer \(i+a+1\) except \((i+a+1,x-a)\). For \(a=1\) the first target is the missing forward neighbor. For each subsequent \(a\) it fills exactly the previous omission. The layers through offset \(h+1=q-1\) do not reach the preceding layer. Hence \(hPA\le F\) entrywise.

More generally any doubly stochastic \(P\) supported within distance \(h\) with \(h(PA+A^TP^T)\le2F\) works as follows. For a probability \(x\), write \(g=x^TFx,\ l=1-\|x\|^2\). Hold when \(qg\ge hl\), giving cost \((l-g)/2\le l/q\). Otherwise ship by \(P\), giving cost at most \(g/h\) and squared marginal norm at most \(\|x\|^2\) by Jensen. In both cases the marginal \(p\) satisfies
\[
 qh(p^TAx)^2\le g(1-\|p\|^2).
\]
For any prices \(v\ge0\) the mean of the row minima of \(Ax+v\) is at most \(p^TAx+\|p\|\|v\|\le\sqrt{\|v\|^2+g/(qh)}\). This proves the actual \(D_{q,h}\ge0\), with the same implication to the threshold test as A43. The proof survives any arc deletions retaining the shift \(P_0\), since costs decrease and gaps increase. The interval obstruction on a deletion still requires the exit tests. The kernel proof itself works for all \(m,s\ge q+1\), with no upper bound on either parameter.

**PROVED · Independent high-girth control.** The circulant on \(\mathbb Z_{39}\) with steps \(1,11,20,24\) has girth six, acyclic outgoing neighborhoods, and a cycle avoiding each specified vertex by translation. Every entry of \(A(I+A+A^T)A^T\) is positive, excluding all interval projections at four and five. Equal shares on shifts \(1,11\) at four and \(1,11,12\) at five satisfy the symmetrized kernel inequality. The lab checks these integer identities, including reachability. Thus even at four the obstruction occurs strictly above the first allowed girth.

**PROVED · Sampled numerical questions with exact answers.** For the two cutoff choices on this circulant and two members of (R3), the lab computes twenty global shipment optima. Uniform data on each regular graph give constant cost and the uniform marginal has minimum squared norm. For the remaining skew inputs the A39 routine certifies a reachable convex combination by exact linear minimization against the objective gradient. In every case the optimum is at least as favorable as the explicit shipment. The all-input result above is independent of the samples. **OPEN** for arbitrary acyclic-outgoing graphs and arbitrary more general hosts.

## 4. PROVED · Redistribution after deletion and comparison

### 4.1 PROVED · What the signed aggregate measures

Work in Branch 1, so both threshold assertions hold on proper induced subgraphs. Take \(H=K^{-1}>0,\ e=(1+1^TH1)^{-1},\ p=eH1,\ \lambda=eH^T1,\ P=1-e\). Then \(Bp=B^T\lambda=1,\ \sum p=\sum\lambda=P\). The redistribution argument below only needs the indicated equalizers and proper tests. All degree sums allow rates in \([0,1]\) on oriented support unless binary incidence is specified.

For \(a,b\ge0,\ r=Ha,\ l=H^Tb\) of equal mass \(\sigma>0\), put \(t=(kl-r)/h,\ z=(kr-l)/h\). At deletion \(i\), A43 (H9) tests \(r_{-i}\) at threshold \(\sigma-t_i\) and \(l_{-i}\) at \(\sigma-z_i\) on reversal. Their nonnegativity follows from (H2), since the largest normalized atom is below \(h/k\). In fact the squared norm is strictly below \((k\tau-1)/(k-\tau)\) for \(\tau=(k/q)^h\), by multiplying (H1) on the left by \(H^T\) and pairing with \(a\), and similarly on reversal. The constant is \(1/4,11/39\) at three and four. From five on it is below \(\tau\le9/16\le h^2/k^2\) since \((q-2)\log(1-1/q)\) decreases.

There is a convenient exact optimization of the *individual threshold* before adding these tests. For each forward deletion write \(c_j=q(A_{j,*}r-A_{ji}r_i)\) on \(j\ne i\), and \(d=(q/h)r_{-i}^TF[-i]r_{-i}\). The excess at any \(u\ge0\) is
\[
                  E_i(u)=\sum_{j\ne i}(u-c_j)_+^2+d-u^2 .         \tag{B1}
\]
Its minimum is attained at a breakpoint including zero or at \(u=\sum_{\mathrm{active}} c_j/(m-1)\) in an interval with \(m>1\) active terms. The zero- and one-active pieces have a minimum at an endpoint. This proves the rule by differentiation. The same holds on reversal. Thus retaining the two individual minima gives a valid strengthening for **every** pair of inverse combinations, without assuming that either signed vector is nonnegative. For a fixed deletion, optimization over nonnegative \(a\) of mass-normalized \(Ha\) and bounded thresholds can also be done exactly by partitioning (B1) into its active polyhedra. A quadratic minimum on a compact polyhedron occurs at a stationary point on the affine hull of some face. In case of a singular restricted Hessian one can follow a null direction of a stationary minimum to a smaller face without change of value. Thresholds beyond the last breakpoint need only extend to the ordinary stationary value, so a uniform bound is \(q(n-1)/(n-2)\) for unit input mass. This gives a finite characterization, with no claim that any particular \(a,b\) maximize the joint contradiction.

**PROVED · Balanced law.** At \(a=b=e1,\ p=\lambda\), we have \(t=z=p\). For binary incidence the forward residual on \(j\ne i\) is \((p_j-e-p_i+q A_{ji}p_i)_+\). In particular the nonarc contribution in (H9) is nonnegative in this orientation. In the other orientation use the reversed incidence. For a general near-balanced pair the exact first residual is \((p_j-e-t_i+qA_{ji}p_i)_+\). At a nonarc its square is at most \(t_j^2\) precisely when \(p_j-e-t_i\le |t_j|\). Small total squared discrepancy alone does not supply these pointwise signs.


**PROVED · Exact finite aggregate.** Without optimizing, put
\(R_{ij}=(r_j-a_j-t_i+qA_{ji}r_i)_+\) and \(R'_{ij}=(l_j-b_j-z_i+q A_{ij}l_i)_+\). Substituting in (H9) and dividing by \(q\) gives
\[
 2(n-2)[r^Ta+l^Tb-(k/h)\|r-l\|^2]+
 h\sum_{i\ne j}(t_j^2+z_j^2-R_{ij}^2-(R'_{ij})^2)\le0 .
\]
This follows also by expanding the two deleted excesses in (B1) and summing, since each off-diagonal pairing survives \(n-2\) times. In the binary balanced case write \(d_i=|I_i|+|O_i|\) and \(\chi_{ij}=A_{ij}+A_{ji}\). The resulting necessary lower bound is
\[
\begin{split}
 &\sum_i d_i[(1+k^2)p_i^2-2qe p_i+e^2]
 +\frac{4k}{q}(P-\|p\|^2)+
 \sum_{i\ne j}(2-\chi_{ij})(p_j-e-p_i)_+^2\\
 &\hspace{20mm}\ge 2(n-1)\|p\|^2+4(n-2)eP/h .
\end{split}
\]
Indeed every actual incidence contributes the unclipped square \((p_j-e+kp_i)^2\) by the floor, and \(\sum_j\chi_{ij}p_j=2(1-p_i)/q\). This isolates the entire loss on actual arcs and the potentially active nonarc terms. The later redistribution tests exploit proper validity beyond this one aggregate.

**PROVED · Regular exclusion at three.** Even one regular direction suffices. If all outdegrees equal \(d\), then \(p=1/(1+qd)\) in each coordinate and \(e>0\) requires \(a=qd\ge n\) on binary data. Use the forward deletion test at the threshold for the uniform law of remaining mass, scaling the weights to one. This is the forward part of (H9) in the balanced case and a permissible independent threshold otherwise. Averaging gives
\[
 (n-1)^2\le (a/q)(q-1+n-a)_+^2+
                 (q/h)(n-2)(n-1-2a/q).                          \tag{B2}
\]
Indeed only a predecessor of the deleted vertex has positive residual, and each ordered gap survives \(n-2\) times. The right side is decreasing for \(a\ge n\) since \(n\ge q+1\) and \(q-1<2a\). At three the left side exceeds its value at \(a=n\) by \(5(n-3)/3>0\). Reversal handles indegree. At four the difference at this endpoint is negative, so this particular scalar estimate stops there. This is a Branch 1 result, conditional on proper thresholds.

### 4.2 PROVED · A joint deletion correction with zero total derivative

The signed aggregate suggests varying the surviving input as well as the threshold. For **any** nonnegative input \(x\) and threshold \(b\) on a deleted graph one may drop clipping and use the ordinary excess
\[
 F_0(x,b)=\|b1-qAx\|^2+(q/h)x^TFx-b^2 .
\]
Here we also use the full-size formula when the erased coordinate is zero. Proper validity implies nonnegativity after omitting the deleted row and clipping. Let \(r>0\), let \(b\ge0\) be fixed and redistribute the erased coordinate equally among the other labels:
\[
 d_i=(1-ne_i)/(n-1),\qquad x^{(i)}=r+r_i d_i .
\]
In this formula \(e_i\) is a basis vector. Each \(x^{(i)}_i=0\) and \(x^{(i)}\) preserves mass. Weight the deletion tests by \(1/r_i\). Because \(\sum_i d_i=0\), the entire linear variation of \(F_0\) cancels exactly. Write \(J_i\) for the square of the erased ordinary residual plus the sum of squares of the negative parts of all other residuals, computed at \(x^{(i)},b\). Then
\[
 \boxed{\quad
 -F_0(r,b)\sum_i1/r_i+\sum_i J_i/r_i
 \ \le\ \sum_i r_i\big[q^2\|A d_i\|^2+(q/h)d_i^TFd_i\big].\quad}       \tag{B3}
\]
This holds separately on both orientations. It can be used at every positive \(Ha\) and every \(b\), including the optimal common threshold. More generally replace \(d_i\) by any columns summing to zero with \((d_i)_i=-1,\ r+r_i d_i\ge0\). Independent threshold changes \(b+r_i c_i\ge0,\ \sum c_i=0\) replace \(q^2\|Ad_i\|^2\) by \(\|c_i1-qAd_i\|^2-c_i^2\), with corresponding changes in \(J_i\). These are additional deletion tests, not inferences from the scalar sign of (H9) alone.

### 4.3 PROVED · Removing the discrepancy term at all cutoffs

Use \(r=p,\ b=1\). Then \(F_0(p,1)=-\delta_p,\ \delta_p=e(1+qP/h)\). Put
\[
 C=P\sum_i(1/p_i)/n^2-1,\quad
 D_j=\frac{q}{n}\sum_i A_{ji},\quad m_j=(1-p_j)/P,\quad
 V_j=\sum_i(p_i/P)(q A_{ji}-m_j)^2,\quad
 U_j=C V_j-(D_j-m_j)^2.
\]
Each \(U_j\ge0\). Indeed \(D_j-m_j\) is the covariance of \(qA_{ji}\) and \(P/(np_i)\) under probabilities \(p_i/P\), and the second variable has variance \(C\). Let
\[
 G=\frac{q}{h(n-1)^2}\left(P1^TF1-2n1^TFp\right),\qquad c_n=n/(n-1).
\]
The exact finite consequence of (B3) is
\[
 \boxed{\quad
 \delta_p\, n^2(1+C)/P+\sum_i J_i/p_i+
 c_n^2 P\sum_j U_j
 \ \le\ c_n^2 P(1+C)\sum_j V_j+G .\quad}                       \tag{B4}
\]
Indeed \(q(Ad_i)_j=c_n(D_j-qA_{ji})\), and centering at \(m_j\) gives the variance plus the squared difference of means. The gap terms sum to \(G\) since \(F_{ii}=0\). Also
\[
 P\sum V_j\le q(n-P)-(n-2P+\|p\|^2)/P,\qquad
 G\le(q/h)P n/(n-1).
\]
The variance estimate uses \(A_{ji}^2\le A_{ji}\) and \(qAp=1-p\), with equality for binary incidence. Consequently
\[
 ne(1/P+q/h)\le c_n^2\left(q-\frac1P+
       \frac{2-qP-\|p\|^2/P}{n}\right)+\frac{qP}{h(n-1)(1+C)} .
 \tag{B5}
\]
This gives \(e=O_q(1/n)\) directly, and, at each fixed cutoff,
\[
                   \boxed{\limsup ne\le h/2.}                    \tag{B6}
\]
The right side at three is **\(1/2\) unconditionally in Branch 1**, improving the general \((3+\sqrt{21})/12\) of [C42 (22a)](dag_turn42_uhp_datg.md) to its former small-discrepancy value. The proof allows fractional incidence and does not need the discrepancy to vanish. It uses proper thresholds and the equalizer identities. In particular the row-mean correction absorbs the extra term of C42 (21) without a bound on \(\sum g_i\). The same estimates hold with \(\lambda\) on reversal. An endpoint sequence \(ne\to h/2\) forces \(\sum U_j/[n(1+C)]\to0\) and \(\sum J_i/p_i=o(n(1+C))\) by the nonnegative remainders.

**PROVED · Nonuniform erasures.** For any probability \(w\) with no unit atom replace the inputs by \(r+r_i(w-e_i)/(1-w_i)\) and weights by \(w_i(1-w_i)/r_i\). Again the total derivative vanishes. The right side of (B3) becomes
\(\sum_i w_i r_i [q^2\|A(w-e_i)\|^2+(q/h)(w-e_i)^TF(w-e_i)]/(1-w_i)\);
the left weights change as indicated. In particular, moving one whole coordinate to another in either direction and averaging gives
\[
 \delta_p\le p_i p_j\left(q^2\|A_{*i}-A_{*j}\|^2-(2q/h)F_{ij}\right)
 \qquad(i\ne j).                                                 \tag{B7}
\]
Optimizing the two thresholds with opposite changes along that line permits a further subtraction of the squared signed column-sum difference times \(q^2/(n-1)\) inside the parentheses whenever the optimizing thresholds stay nonnegative. In detail set \(d=e_j-e_i,\ c=q1^TAd/(n-1)\). Use \(1+p_i c\) and \(1-p_j c\), and minimize \(\|c1-qAd\|^2-c^2\). This proves the assertion. These are restrictions on near-coincident neighborhoods, independent of a bounded order search.

### 4.4 PROVED · Endpoint rigidity

Suppose a sequence at fixed \(q\) with positive \(H\) has \(ne\to h/2\). Then
\[
 P\sum_i(1/p_i)/n^2\to1,\qquad P\sum_i(1/\lambda_i)/n^2\to1 .
 \tag{B8}
\]
In particular \(\|p-\lambda\|_1=o(1)\) and both degree sequences divided by \(n\) converge in mean square to \(1/q\). Thus the old small-discrepancy hypothesis becomes a necessary consequence of reaching the new ceiling.

Here is a proof including the concentration issue. From A43 (H1) and its reversal, \(p_i,\lambda_i>e/k\). Hence \(C\) is bounded along this sequence and \(p_i/P\ge c/n\) for a fixed \(c>0\). Assume along a subsequence \(C\to C_0>0\). In the probability space of column indices with law \(\pi=p/P\), put
\[
 f_j=(P/(np_j)-1)/\sqrt C,\qquad b_i=(D_i-m_i)/\sqrt C .
\]
The vector \(f\) has mean zero and norm one. The row function \(q A_{i,*}\) has orthogonal projection \(m_i+b_i f\) onto their constant and centered span. Its squared error is \(U_i/C\). Also the average of the nonnegative variance defects \(m_i(q-m_i)-V_i\) tends to zero, by equality in the limit of (B4)–(B5). Since \(m_i=1+o(1)\) outside a vanishing fraction of indices, we have, uniformly on some set of \(n-o(n)\) rows,
\[
              m_i=1+o(1),\qquad b_i^2=k+o(1),\qquad U_i=o(1).
\]
This follows by discarding entries above the square root of the corresponding vanishing mean errors. Two such rows with opposite signs of \(b_i\) would have inner product \(1-k+o(1)<0\), impossible. Thus all typical rows approach the same function \(1\pm\sqrt k f\) in this norm. Because \(\pi_j\ge c/n\), this holds also in uniform mean square.

It follows that \(A\) differs by \(o(1)\) in normalized mean square from the matrix of identical rows of its column means \(v_j=n^{-1}\sum_i A_{ij}\). In fact column means are the best such approximation and the discarded rows are bounded. Since \(A_{ij}A_{ji}=0\), averaging
\[
 v_i v_j\le |v_i-A_{ji}|+|v_j-A_{ij}|
\]
gives \(n^{-1}\sum v_i=o(1)\). Hence \(D_i\to0\) in uniform mean, and \(D_i=m_i+\sqrt C b_i\) on typical rows forces \(C_0=1/k\).

One must still control the exceptional rows under \(p\). For any set \(E\) of \(o(n)\) rows,
\[
 p(\bar E)\ge |\bar E|^2/\sum_i(1/p_i)=P(1-o(1))/(1+C).
\]
Therefore \(p(E)\le1/q+o(1)\). Taking \(E\) to include the rows with \(D_i\) above the square root of its mean and using \(D_i\le q\) yields \(\sum p_iD_i\le1+o(1)\). But \(g=B^Tp-1\) has uniform mean \(y=\sum p_iD_i+P/n-1\), and C42 (21) gives
\[
                   ne(1+C)\le h/2+y+o(1).
\]
For clarity, this last bound follows even without optimizing the thresholds. In (B3)'s expansion erase \(p_i\) without redistribution, use threshold \(1-p_i\), and retain the linear term. The input half-gradient at \(p,1\) is \(-(qe1+kg)/h\) and the threshold half-gradient is \(-e\). The quadratic term summed with weights \(1/p_i\) is \((n-1)P-2(n-P)+q^2\sum p_i\sum_j A_{ji}^2\le (n-1)P+h(n-P)\). Divide by \(n\) and use bounded \(C\). This contradicts \(C_0=1/k\) and \(y\le o(1)\).

Thus \(C\to0\), and the proof applies on reversal. Cauchy gives \(\|p-P1/n\|_1\le P\sqrt C\), and the row covariance bound yields the degree conclusion. This proves (B8). Section 4.6 then rules out the endpoint altogether.

### 4.5 PROVED · Three independent comparison exclusions

Keep \(H>0\) and write \(x,z\) for probabilities with \(U=K^Tx,\ V=Kz,\ kU+V,U+kV\le0\). We ask when these comparison inequalities are impossible. The answers here are sufficient exclusions.

**PROVED · A quantitative imbalance.** Write \(a=U_+,\ b=V_+\). Then \(a,b\le1/k\) have disjoint supports, \(U\le a-kb,\ V\le b-ka\). Since \(p^TU=\lambda^TV=e\),
\[
 ke(1+t)\le\sum_i[(tp_i-k\lambda_i)_++(\lambda_i-ktp_i)_+]\quad(t\ge0),\qquad
 \boxed{\ \|p-\lambda\|_2^2>8h e^2.\ }                         \tag{B9}
\]
Indeed bound \(t p^TU+\lambda^TV\) above by \((tp-k\lambda)^Ta+(\lambda-ktp)^Tb\) and use the caps. The entire one-parameter test reduces to zero and the breakpoints \(k\lambda_i/p_i,\lambda_i/(kp_i)\), since the terminal slope after subtracting the left side is \(P-ke>0\) under comparison. Indeed \(e=p^TU<P/k\) since \(U\le1/k\) and \(V\) has a positive entry where \(U<0\). A nonpositive terminal slope therefore already excludes comparison. At \(t=1\) each summand is \((|p_i-\lambda_i|-h\min(p_i,\lambda_i))_+\), bounded by \((p_i-\lambda_i)^2/(4h\min(p_i,\lambda_i))\). Use the strict floors \(p_i,\lambda_i>e/k\). Keeping the actual minima sharpens the test. For example, before imposing the triangle test of §4.6, a hypothetical endpoint sequence admitting comparison would need \(\liminf n\|p-\lambda\|_2\ge h\sqrt{2h}\) despite (B8). This does not give a contradiction between the two scales.

**PROVED · A positive lower bound for every inverse entry.** Let
\[
 D_{il}=q^2\|A_{*i}-A_{*l}\|^2-(2q/h)F_{il},\qquad
 \phi(d)=2kd/h-1+(1-d)_+^2 .
\]
For every \(i\ne l\) and every column \(j\),
\[
             H_{ij}H_{lj}D_{il}\ge\phi(H_{jj})>0.                \tag{B10}
\]
In particular \(D_{ij}>0\) and \(H_{ij}\ge\phi(H_{jj})/(H_{jj}D_{ij})>2/(hD_{ij})\) for \(i\ne j\). Apply also to the transpose with row differences. For proof, \(r=He_j,\ \sigma=\sum r\) satisfy \(Br=\sigma1+e_j,\ hQ(r)=h\sigma^2-2r_j\). Thus the **clipped** threshold deficit at \((r,\sigma)\) is \(\phi(r_j)\). Along any line the clipped square lies below its tangent plus the ordinary squared increment, by the unit Lipschitz constant of the positive part. Move the entire mass at \(i\) to \(l\), and in the opposite direction the mass at \(l\) to \(i\). Both endpoints have nonnegative full clipped excess by proper validity. Averaging at the center cancels the tangent and proves (B10). For \(0<d\le1\), \(\phi(d)=2d/h+d^2\), and for \(d\ge1\) the quotient is \(2k/h-1/d\). The threshold improvement after (B7) applies with base threshold \(\sigma\).

Here is an explicit joint test. Put \(\tau=(k/q)^h,\ b_0=(k\tau-1)/(k-\tau)\), and use the capacity
\[
 C_{ij}=\frac{\min(p_i,\lambda_j)}{e}
 \min\left\{\frac{k\tau}{q-\tau},
             \frac{1+\sqrt{(n-1)(nb_0-1)}}{n}\right\}.
\]
This is (H1) and the column and row Cauchy bounds of (H2). Reduce it further by retaining incidence and ball charges. For \(L_{ij}\) use the maximum of the two (B10) lower bounds on \(H_{ij}\), the (H5) lower bounds, and \(\phi(H_{jj})/(C_{lj}D_{il})\) for every third label \(l\), including the reversed versions. If \(C_{ij}< k^2 L_{ji}\) for all distinct pairs, comparison is impossible. Indeed \(H^Ta\ge x+kH^Tb,\ Hb\ge z+kHa\) imply
\(a^T(H-k^2H^T)b\ge\max\{a^T(z+kx),b^T(x+kz)\}\)
by chaining first through \(a^THa\), then through \(b^THb\). Both \(a,b\) are nonzero. For a coarser criterion, with both sums of squared incident rates (incoming and outgoing separately) at most \(d\) and \(M=\max_i\max(p_i,\lambda_i)/e\), comparison requires
\[
                   h q^2 d\, M\sqrt{b_0}>k^2 .
\]
This uses \(D_{ij}\le2q^2d\) and \(C_{ij}\le M\sqrt{b_0}\). The pair test keeps much more information.

**PROVED · Signed spectral test.** Set \(N=-H^TK,\ N'=-HK^T=N^{-1}\). In addition to \(\rho(N_+N'_+)\ge k^2\) from (H6), for **every** \(c\ge0\)
\[
             \|N+cI\|_2\ \|N'+cI\|_2\ge k^2+c^2.               \tag{B11}
\]
Indeed \(Nz\ge kx,\ N'x\ge kz\). After adding \(cz,cx\), multiply the squared norm inequalities and use \((k^2u+c^2v)(k^2v+c^2u)\ge(k^2+c^2)^2uv\) with \(u=\|x\|^2,v=\|z\|^2\). At zero this is a condition-number exclusion. At one the factors use \((H-H^T)K\) and \((H^T-H)K^T\). Hence necessarily
\[
 k^2+1\le\|K\|_2^2\|H-H^T\|_2^2
 \le \|K\|_2^2\big(\|H\|_F^2-\operatorname{tr}(H^2)\big).
\]
The last step uses paired singular values of a real skew matrix. In the last parenthesis one may replace \(\|H\|_F^2\) by its upper bound
\[
 b_0\,\min(\|p\|^2,\|\lambda\|^2)/e^2
                 -(1+\tau)\operatorname{tr}(H)/(k-\tau)
\]
by summing the diagonal Gram bounds (H2) and retaining just the diagonal of the ball kernel. In particular small skew or a sufficiently small condition number excludes comparison without a positivity estimate for \(N\). These tests and (H6) can be intersected. A rational upper norm can be certified by positive semidefiniteness of the corresponding Gram difference.

**BARRIER · Controls.** The exact oriented six-label comparison of A39 §6.3 has a directed triangle. The lab replays the inverse, signed aggregate, deletion and comparison checks of A43, applies (B3)–(B4), (B9)–(B11) where their algebra permits, and separately checks the derivative and variance identities. The control fails the girth matrix inequality, so it supplies no legal positive-inverse example. **OPEN** whether a legal Branch 1 instance, balanced irregular or otherwise, exists. A comparison exclusion by itself does not prove the covering or threshold conjecture.

### 4.6 PROVED · Triangle exclusion gives a strict gap below the ceiling

We can now rule out the endpoint and improve the bound on near-uniform sequences. For each fixed \(q\), along Branch 1 sequences with oriented support of girth above \(q\),
\[
 \boxed{\displaystyle
 \limsup ne\le\frac{h/2}{1+h/(2560 k^2q^2)}<h/2 .
 }\qquad
 \boxed{\displaystyle
 \limsup ne\le\frac{h^2}{2k}\quad
 \text{if }\|p-P1/n\|_1+\|\lambda-P1/n\|_1=o(1).
 }                                                               \tag{B12}
\]
At three these give \(46080/92161\) in general and \(1/4\) in the indicated regime. The explicit general constant is conservative. The density-dependent inequalities below give a stronger test. No regularity, balance or integrality is assumed in the first bound.

**PROVED · Redistribution by singular directions.** Pass to a subsequence \(ne\to x>0\). Write \(Y=qA,\ \Pi=J/n,\ T=Y(I-\Pi),\ \rho_n=1^TY1/n^2\to\rho\). Pass further so \(1+C\to L_+\), with \(L_-\) defined using \(\lambda\) on reversal. These numbers are in \([1,k/x]\) by the floors. Write \(D=Y1/n\) in this paragraph. We will obtain numbers \(g_+,g_-\ge0\) with
\[
 \frac{2k}{h}xL_\pm+\frac{x}{k}g_\pm
     \ \le\ \min\{kL_\pm,\ q+h\rho\},\qquad
                 \max(g_+,g_-)\ge\rho^2/4 .                     \tag{B13}
\]

Here are the details, including the handling of large atoms. Fix \(\epsilon>0\). Let \(J_0\) project orthogonally onto the vectors supported on indices with \(p_i\le n^{-1/2}\) and of sum zero. At most \(\sqrt n\) labels are excluded. Let \(Q_0\) be the orthogonal projector onto the right singular vectors of \(T J_0\) of singular value at least \(\epsilon n\). They lie in the range of \(J_0\). Every column of \(T J_0\) has norm at most \(q\sqrt n\) by centering on the retained labels. Consequently
\[
 0\le (Q_0)_{ii}\le q^2/(\epsilon^2 n),\qquad
 |(Q_0)_{ij}|\le q^2/(\epsilon^2 n).
\]
The omitted part \(T(I-J_0)\) has Frobenius norm \(o(n)\). Indeed its omitted columns have squared norm sum \(O_q(n^{3/2})\), and the mean on the retained columns is the negative sum of omitted columns divided by the retained count. Hence
\[
 R_*=Y\Pi+TQ_0,\qquad \|Y-R_*\|_2\le\epsilon n+o(n),\qquad
 \|R_*\|_F\le\|Y\|_F .
\]

Use \(M=\Pi+Q_0,\ c_i=1-M_{ii}\) and erase by the direction \((M-I)_{*i}/c_i\) with weight \(c_i/p_i\). The first variations cancel because \(M1=1\). These are valid inputs for all sufficiently large \(n\) at fixed \(\epsilon\). Indeed \(c_i=1-O_{q,\epsilon}(1/n)\). On a large atom the column is uniform, and on every other column a negative change off the erased coordinate is at most \(O_{q,\epsilon}(n^{-3/2})\), less than the floor on \(p\). The gap term is \(O_{q,\epsilon}(1)\) after summation since the directions have bounded \(\ell_1\) norms. Dropping the nonnegative losses in (B3) and dividing by \(n\) gives
\[
 \frac{2k}{h}xL_+\ \le\
 \liminf \frac1n\sum_i p_i\|T(I-Q_0)e_i\|^2 .
\]
Here and below subsequences may be taken for the bounded scalar quantities. The baseline before inserting \(Q_0\) is
\[
 \frac{P}{n}\sum_j(V_j+(D_j-m_j)^2)
 \ \le\ \min(kL_+,\,q+h\rho)+o(1).
\]
The first bound follows from covariance. For the second, use \(m_j=1+o(1)\) in mean square and \(D_j^2\le qD_j\).

The projection gain is particularly useful because the weights need not be uniform. Set \(H_0=TQ_0,\ E_0=T(I-J_0)\). For each column,
\[
 \langle T e_i,H_0 e_i\rangle
      =\|H_0e_i\|^2+\langle E_0e_i,H_0e_i\rangle .
\]
This holds by orthogonality of the images of the two singular subspaces of \(TJ_0\). For excluded indices \(H_0e_i=0\), and elsewhere \(\|E_0e_i\|=O_q(1)\) by the retained mean estimate. Also \(\|H_0e_i\|\le q\sqrt n\) by the same orthogonality. Thus the gain after weighting and dividing by \(n\) is
\[
 \frac1n\sum_i p_i\|H_0e_i\|^2+o(1)
       \ \ge\ (x/k)\|H_0\|_F^2/n^2+o(1).
\]
Do the same on reversal. For a sequence of fixed positive \(\epsilon\) decreasing to zero take subsequential limits of the two normalized squared Frobenius norms, then a convergent subsequence of those limits, calling the results \(g_+,g_-\). This is an iterated limit. No uniform positivity estimate in \(\epsilon\) is needed. It proves the first part of (B13).

**PROVED · The triangle charge.** In the orthogonal decomposition beginning with \(1/\sqrt n\) times the all-ones vector, write
\[
       R_*/n=\begin{pmatrix}\rho_n&b^T\\ c&M_0\end{pmatrix}.
\]
Here \(\|b\|^2+\|M_0\|_F^2=\|TQ_0\|_F^2/n^2\). Also \(\|c\|\le \|H_0^{\rm rev}\|_F/n+\epsilon+o(1)\) by using the reversed approximation to \(Y^T\) and projecting off its constant columns. The trace of \((R_*/n)^3\) tends to zero in the iterated limit. Indeed \(\operatorname{tr}(Y^3)=0\) by girth, and telescoping the cubes bounds the normalized error by \(3q^2(\epsilon+o(1))\) using the operator norm on the difference and Frobenius norms on the other two factors. Write \(\beta,\chi,\nu\) for limiting norms of \(b,c,M_0\) (Frobenius on the last). The block expansion gives
\[
       \rho^3\le 3(\rho+\nu)\beta\chi+\nu^3,\qquad
       \beta^2+\nu^2=g_+,\quad \chi^2\le g_- .
\]
If \(\rho>0\) and both gains were at most \(\rho^2/4\), putting \(s=\nu/\rho\le1/2\) would give
\[
 1\le\tfrac34(1+s)\sqrt{1-4s^2}+s^3
 \le\tfrac34+\tfrac34s-\tfrac32s^2-\tfrac12s^3
 \le27/32 .
\]
This proves the second part of (B13), with the zero-density case immediate.

**PROVED · Controlling low density.** Two additional bounds for either \(L=L_\pm\) are
\[
 k(L-1)\ge(1-\rho)^2,\qquad
 xL\le h/2+k-\frac{(q-\rho)^2}{qL}.                             \tag{B14}
\]
The first is covariance and Jensen. For the second, the last erasure calculation in §4.4 gives \(xL\le h/2-1+\limsup\sum p_i D_i\). Apply Cauchy to \(p_i(1-D_i/q)\) and \((1-D_i/q)/p_i\), using \(\sum(1-D_i/q)/p_i\le\sum1/p_i\). This gives the displayed bound.

If \(x\ge(h/2)(1-1/(16q))\), then \(\rho>1/(8q)\). Indeed put \(r=1/(8q),\,d=1/(16q)\), and suppose \(\rho\le r\). Then (B13) gives \(L\le(q+hr)/(k(1-d))\). The lower and upper estimates for \(xL-h/2\) in (B14) give
\[
 \frac{h}{2k}(1-d)(1-r)^2-\frac{hd}2
 \le k-\frac{k(1-d)(1-r/q)^2}{1+hr/q}
 \le k(d+2r/q+hr/q)\le3/16 .
\]
The first expression is at least \((47/48)(23/24)^2/4-1/32>3/16\), impossible. In this high-\(x\) case \(L_\pm\le k/x\le5\), so on the side of larger gain (B13) implies the first inequality of (B12). Smaller \(x\) already satisfies it.

**PROVED · Near-uniform case.** If both equalizers approach uniform mass in \(\ell_1\), the floors imply \(L_\pm=1\) in the limit for \(x>0\). Indeed the reciprocal deviations are bounded by a fixed multiple of the relative deviations since \(np_i\) and \(n\lambda_i\) have positive lower bounds. The identity \(Yp=1-p\) then gives \(D\to1\) in mean square, and likewise for the column means. Thus \(\rho=1,\ \beta=\chi=0\), and the trace expansion forces \(\nu^2\ge1\). The weighted gain equals the unweighted normalized squared Frobenius norm up to \(o(1)\), since \(\|H_0e_i\|^2/n\le q^2\). Hence \(2kx/h\le k-1\), proving (B12). This argument also rules out the hypothetical endpoint of §4.4. **OPEN** whether the same near-uniform bound holds without its mass hypothesis.

## 5. KILLED / PROVED / OPEN · What reverse minimality can force

### 5.1 KILLED · All signed reverse repairs and even global forward optimality do not suffice algebraically

Use the complementary notation
\[
 Bz=1+s,\quad L=(qJ-B-B^T)/h,\quad B^T\mu=Lz,\quad
 z>0,\quad s,\mu\ge0,\quad s^T\mu=0,\quad m=Q(z)=1-\delta<1.
\]
Put \(U=B^{-1},\ T_B=U^TLU,\ T'=ULU^T,\ Z=1^Tz,\ \gamma=qZ-1,\ v=z+h\mu\).
Then \(B^Tv=\gamma1-s,\ Lv=qm1-B\mu,\ \gamma^2=1+qhm+2qz^Ts\). A repair \(B^Td\ge s\) gives a reversed cover at threshold \(\gamma\). For \(a=v+d\) write
\[
 \Delta=Q(a)-m\gamma^2,\qquad E=U(Ld-qm s).
\]
In A43 (P1), motion to \(a+\theta U^Te_j\) has excess
\(\Delta-2\theta(\mu_j-qmz_j-E_j)+\theta^2T'_{jj}\).

**KILLED · Implication from reverse minimality to successful shifting.** At three take this rational system, numbering from zero,
\[
 10B=\begin{pmatrix}10&27&20\\2&10&13\\6&11&10\end{pmatrix},\qquad
 24103z=(3615,11940,8800)^T,\quad 24103\mu=(0,3650,12665)^T.
\]
Directly
\[
 t=s_0=29350/24103,\quad s_1=s_2=0,\quad m=16315/24103,\quad
 C=(T_B)_{00}=120515/35344,\quad
 Ct^2=1076778125/212974108>\delta .
\]
Here \(Z>1,\ 3z_0<1,\ \mu<3z,\ t>2z_0\). The leading minors of \(L\) are \(1,99/100,259/500\). By positive definiteness and complementarity, \(z\) is the unique minimum over **all signed forward covers**. On reversal put
\[
 w=(1160,-70,355)^T/1359,\qquad \eta=(1295/1359)e_0 .
\]
Then \(B^Tw\ge1,\ Lw=B\eta,\ \eta^T(B^Tw-1)=0\). Expansion around \(w\) proves \(Q(w')\ge1295/1359>m\) for **every signed** \(B^Tw'\ge1\). Thus all repairs pass (P1) strictly, including all feasible subsequent signed motions. The scalar bound (P2) follows for upward directions by the discriminant on the whole ray.

In fact there is no weak joint solution even allowing arbitrary \(X\ge0\). In columns \((b,X,y)\ge0\), let \(\sigma=BX-b1,\ W=B^Ty-LX\), and stack the rows
\[
 R=(3X-y,\ b-1^Ty,\ \sigma,\ W-\sigma+2e_0(X_0-y_0),\ 3W_0-2y_0).
\]
With \(b=1\) the joint test requires all rows nonnegative and strict inequalities in the last two groups. But
\[
 (0,0,0,2781,0,1380,3990,1965,0,0,890)\,(10R)
             =-6240b-38560y_0-18540y_1 .
\]
This proves the (P6) obstruction even when the whole input is free. The lab also runs a seeded integer rate search using this separating row as a filter and reconstructs both convex optima.

**BARRIER · Scope.** This is complementary matrix data with opposing fractional arcs. The missing-pair matrix is entrywise nonnegative, but oriented girth, tight-predecessor bounds at the other coordinates, modular rigidity and minimality across rewirings are absent. The example separates the algebraic tests. It is not a legal graph or a failure of a graph conjecture.

### 5.2 PROVED · Collective return costs along the protected segment

Assume now a **genuine** first failing covering order and a minimum over all legal graphs there, with just \(s=t e_i\). The input is positive by deletion, the graph is strong by terminal restriction, and adding any legal arc would decrease the cost, so the graph is saturated. The complementarity equations follow by varying the slack coordinates. As in [A39 (6)–(8)](dag_turn39_trackA.md), reduction modulo \(q/\gcd(q,h)>1\) gives \(B,U,L,T_B\equiv I\), \(t\equiv-1,\ \mu_j,z_j\equiv1\) on tight labels. In particular weak price caps there are strict. Write
\[
 X=z_i,\quad u=Ue_i,\quad C=u^TLu>0,\quad D=Ct^2,\quad
 R=\sqrt{\delta/C},\qquad \ell=1^Tu .
\]
The free second variation is nonnegative and its residue is a unit. In the regime \(D\ge\delta\) we have
\[
 R\le t,\quad R|u_j|\le z_j,\quad hC=q\ell^2-2u_i,\quad
 t u_i=\gamma\ell-X,\quad qX<1,\quad Z>1 .                      \tag{P7}
\]
Indeed \(M=z+r u\) has cost \(m+Cr^2\) and covers until a possible first zero, impossible for \(|r|<R\). The identities follow by pairing \(hL=qJ-B-B^T\) with \(u,u\) and \(u,z\). Every predecessor is tight. For the last assertion use the reverse packing \(\eta\) of [A33 (12)–(14)](dag_turn33_trackA.md). Such a probability with \(B^T\eta\le1\) exists since otherwise strict separation gives a strict \(K\)-witness, which by first-zero minimality gives a positive equalizer of mass below one, contradicting \(Q(U1)=m+D\ge1\). Thus \(Z\ge1+t\eta_i\). Equality \(Z=1\) would imply \(B^T\eta=1,\ \eta_i=0\), impossible modulo \(q\).

For any exits \(P\subseteq O_i\) let \(D_P\) consist of labels of \(G-i\) outside \(I_i\) not reachable in at most \(h\) steps, including distance zero, from \(O_i\setminus P\) there. Put \(I^*=I_i\cup D_P\). Choose **any nonempty set** \(J_*\subseteq I_i\) with \(I_j\setminus J_*\subseteq I^*\) for all \(j\in J_*\). In particular take \(P\) containing the union of the first steps of all length-\(q\) paths from \(i\) to those predecessors. Indeed an omitted first step reaching a private predecessor of \(j\) within \(h\) steps would give either a shorter forbidden return through \(j\to i\) or another length-\(q\) path to \(j\). Every such tight arc \(j\to i\) lies on a shortest allowed cycle by saturation and A39 (7)–(8).

For **every** \(-R\le r\le R\) such that \(s'=t+r-qM(P)\ge0\), put
\[
 x=M_i,\quad b=M(J_*),\quad Y=x+b,\quad l=|J_*|,\quad
 w=\max\{Y/(l+1),\,x-s'\},\quad H_*=w^2+(Y-w)^2/l,
 \quad A_*=\sum_{j\in J_*}M_j M(I^*\setminus(J_*\cup I_j)).
\]
Then
\[
 \boxed{\quad hCr^2+2q x[M(P)-M(D_P)]\ \ge\
 2b s'-2xY+qY^2-hH_*+2q A_* .\quad}                             \tag{P8}
\]
This uses the same order and makes no prohibition on arcs within \(J_*\).

**Proof.** Remove the exits \(P\) and add \(D_P\to i\), preserving girth by the reach definition. Input \(M\) covers at the new slack \(s'\). Its cost increases by \(2qx[M(P)-M(D_P)]/h\). Delete \(J_*\) and substitute a transitive block of \(l+1\) copies for \(i\) with uniform external joins inherited from \(i\). Every remaining predecessor losing a target in \(J_*\) now sees all its mass, and the gain in the sum of mass times row score outside the block is exactly \(q A_*\). For the copies the common external score is \(1+s'-x\). It is necessary and sufficient that the last mass be at least \(x-s'\), since all earlier copies see it. With total \(Y\), the least sum of squares is precisely \(H_*\), by averaging the other copies and projecting the last coordinate onto its allowed interval. Thus the new block contributes \(Y(1+s'-x)+qY^2/2-hH_*/2\) in place of \(Y+xs'\), as all deleted predecessors were tight. The identity \(hQ=q(1^TM)^2-2M^TBM\) and global minimality give (P8).

**PROVED · Consequences.** At zero the weaker allocation leaving \(x=X\) last yields
\[
 qX[z(P)-z(D_P)]\ge b(kX+s')+
          (q-h/l)b^2/2+q A_*,\qquad b=z(J_*).                   \tag{P9}
\]
Hence affordable unions must pay **jointly** for all their predecessors. In particular \(t\ge k b+(q-h/l)b^2/(2X)\) for such a union. At \(l=1\) the optimal split in (P8) adds
\(h[(x-b)^2-(x-b-2s')_+^2]/2\)
to the right side relative to leaving \(x\) last. The test is exact for this family of transitive replacements. For a fixed pair of sets it suffices to minimize the difference in (P8) on the two quadratic pieces cut out by \(x-s'=Y/(l+1)\), intersected with the affine affordability condition and \([-R,R]\). Check endpoints and any interior minimum. This includes exits that become affordable only **after** movement.

### 5.3 PROVED · Reverse boundary bounds without the small-repair assumption

Here is a second use of the fixed order, now retaining the reverse diagonal \(T'_{jj}\). Take a nonnegative repair \(d\) with \(B^Td\ge s\), for example \(d=t\rho/q\) on predecessors of \(i\) for a probability \(\rho\). Write
\[
 \omega=v+d+\theta U^Te_j\ge0,\quad \theta>0,\qquad
 \xi=B^T\omega-\gamma1\ge0 .
\]
For any erased label \(l\) put
\[
 G_l=\omega_l^2+(2q/h)\omega_l(F\omega)_l,\quad
 \Gamma_l=\min_{a\ne l}[(B^T\omega)_a-q A_{la}\omega_l]\ge0 .
\]
For each \(a\ne l\) let \(c_{la}=\min\{\omega_a/2,(B^T\omega)_a-q A_{la}\omega_l-\Gamma_l\}\). Define
\[
 \mathcal B=\max\big\{0,\ \max_l(G_l+\Gamma_l^2-m\gamma^2),\
 \max_{l\ne a}[G_l+2c_{la}(\omega_a-c_{la})+m(\Gamma_l^2-\gamma^2)]\big\}.
\]
Then
\[
 \boxed{\quad \mu_j-qm z_j\le
 E_j+\frac{\Delta+\theta^2T'_{jj}-\mathcal B}{2\theta}.\quad}    \tag{P10}
\]
Delete \(l\) in reverse. Its exact cost contribution is \(G_l\), and the remaining graph covers at threshold \(\Gamma_l\), giving the second term in the maximum by proper validity. Alternatively restore the order by splitting \(a\) into two consecutive copies with earlier mass \(c_{la}\). Its slack pays for the split, saving the displayed quadratic amount. Now use global minimality. The zero term is (P1). Substituting the resulting lower bound on \(Q(\omega)-m\gamma^2\) proves (P10). At a first zero the bound automatically retains at least \(\delta\gamma^2\). No condition on \(\Delta\) relative to that number is necessary.

For \(d=t\rho/q\) the exact parameters are
\[
 \Delta=2t[m(1-qX)-\rho^TB\mu/q]+t^2Q(\rho)/q^2,\qquad
 E_j=t(UL\rho)_j/q-qmt u_j .
\]
Thus \(-qmt u_j\le qm z_j\sqrt{D/\delta}\) by (P7). A tight price is below its cap if the right side of (P10) is at most \(q\delta z_j\), using the residue. One can use the actual \(u_j\) and different repairs at different labels. Also \(I_i\subseteq I_a\) for any exit \(a\) of \(i\) on no shortest allowed cycle. Consequently \(\rho^TB\mu/q\) pays at least the sum of those prices plus \(\min_{l\in I_i}\mu_l/q\). This is the saturation improvement of A43 (P4). Equations (P7)–(P10) are simultaneous unconditional restrictions at the hypothesized minimum, including \(D\ge\delta\).

### 5.4 PROVED · A moving price on the shortening segment

There is an explicit one-parameter sufficient condition for escaping (P6), usable even if the price bound is first proved at a moved input. For \(0\le r\le t\) put
\[
 X'=z-ru>0,\qquad y'=\mu-r(T_B e_i-Ce_i),\qquad
 d'=\delta-r(1+t)C .
\]
Here \(y'_i=0,\ \sum y'=1-d'\) since \(1^TT_B e_i=-t C\), and
\(B^Ty'-LX'=r C B^Te_i\ge0\). It suffices to have
\[
 d'>0,\quad 0\le y'_W<qX'_W,\qquad
 t-r< kX'_i+h r C+qh\min\{d',\, (qX'-y')(I_i)\}.               \tag{P11}
\]
Indeed spend a strictly positive increment at every tight label, concentrating as much of the available mass as needed at predecessors within their caps. Every tight reverse row becomes strict and the marked row receives at least the indicated base payment plus \(q\) times the predecessor increment. The other marked inequality is then strict as well. These are exactly the joint rows of A43 §4.3 with the original marks, giving a strict game on a finite legal lift by A39. At zero this recovers direct propagation. All conditions separate into affine tests in \(r\), including the two branches of the minimum. In the large-\(D\) regime \(d'>0\) already forces \(r<\delta/((1+t)C)\le Rt/(1+t)<R\). Thus the test exposes the price cost of this specific direction, even with spare forward slack. **OPEN** whether every genuine minimum escapes via the full two-direction LP or a different game lift. The algebraic separation of §5.1 imposes no obstruction to using the genuinely graphical tests (P8)–(P10).

## 6. PROVED / OPEN · Opposite ends of the exterior in half-contact apexes

**PROVED · Scope.** Let \(q=3\), let \(O_i=C\) induce a directed cycle of length \(n=4\) or \(5\), and write \(I_*=I_i,\ D=F_i\). Index \(C\) cyclically from zero. The signature of \(f\in D\) is \(P_f=I_f\cap C\), of size at most two. We seek nonnegative \(x,z\) of positive combined mass with
\[
 x_j+x(I_j)+2z(O_j)\le X,\qquad z_j+2x(I_j)+z(O_j)\le Z,
 \qquad B[D]z_D\le z(D)\mathbf1,                         \tag{A1}
\]
where \(X=x(V), Z=z(V), B=I+3A\). The first two inequalities are the full game dual. Thus (A1) excludes a strict game. No packing on \(I_*\) is required.

**PROVED · Exterior theorem.** Suppose there are no \(I_*\to D\) arcs and every arc internal to \(D\) preserves the signature. Assume each nonempty signature class contains an initial and a terminal strongly connected component carrying, respectively, a probability packed by \(B\) and a probability packed by \(B^T\) on that component (upper bound \(\mathbf1\)). If the chosen components coincide require a common probability. Then (A1) holds. This includes arbitrary acyclic structures inside each signature and arbitrary arrangements there of strongly connected components with a common two-sided packing. For instance, uniform mass works on an in/out \(d\)-regular component of order at least \(3d+1\). There is no size, acyclicity or packing condition on \(I_*\), and all legal exits from \(D\) to \(C\cup I_*\) are permitted. Different classes need no joins whatsoever.

### 6.1 PROVED · Local hypotheses that suffice even with cross-signature arcs

Call a signature \(P_r\) marked when one can choose nonempty sets \(U_r,V_r\) of that signature in \(D\). There are no arcs to \(U_r\) from \(I_*\cup(D\setminus U_r)\), and none from \(V_r\) to \(D\setminus V_r\). The sets are disjoint or equal. We have probabilities \(\gamma_r,\alpha_r\) on them with
\[
 B[U_r]\gamma_r\le\mathbf1,\qquad B[V_r]^T\alpha_r\le\mathbf1 .
\]
Use a common probability if they coincide. Each set may be omitted when its assigned mass vanishes. In particular no domination by \(U_r\) is imposed. All other exterior arcs, including arcs from predecessors into unprotected parts of \(D\), may be arbitrary subject to legality and the given marks.

The following conditions each suffice for (A1).

* On a pentagon, one marked two-element signature suffices. On a square, two distinct marked two-element signatures suffice. Other signatures are unrestricted.
* On a square with only one distinct two-element signature, it suffices that this signature is consecutive and marked. If it is opposite, an initial packed set of a singleton signature suffices, with the same exclusion of incoming arcs as for \(U_r\).
* On either cycle an initial packed set with no cycle parents suffices. On a pentagon this extends to at most one parent per member, with varying signatures.
* When every signature has size at most one, or every signature is the same opposite pair on a square, no restrictions on \(D\) or its contacts with \(I_*\) are needed.

These alternatives prove the exterior theorem. Indeed each occurring signature admits the prescribed components there. In the sole opposite-pair case, distinguish the presence of singleton or empty signatures before applying the final alternative.

**PROVED · Derivation and certificate.** Define
\[
 Q(P)=\{j:j,j+1\notin P\}.
\]
Girth gives \(O_f\cap C\subseteq Q(P_f)\) and excludes \(C\to I_*\). Assign
\[
 x_C=u,\quad x_i=d,\quad x_{V_r}=a_r\alpha_r,\qquad
 z_C=v,\quad z_i=e,\quad z_{U_r}=b_r\gamma_r ,
\]
with all remaining entries zero. The final inequality of (A1) follows by extending each initial packing by zero. At \(i\) only \(d+2v(C)\le X\) needs checking. At \(j\in C\) bound the two incoming and outgoing masses by
\[
 U=d+u_{j-1}+\sum_{r:j\in Q(P_r)}a_r,\qquad
 W=v_{j+1}+\sum_{r:j\in P_r}b_r .
\]
Test \(u_j+U+2W\le X,\ v_j+2U+W\le Z\). At a predecessor with cycle exits \(H\subseteq C\), test \(U+2W\le X,\ 2U+W\le Z\) with
\[
 U=\sum_{r:H\cap P_r=\varnothing} a_r,\qquad W=e+v(H).
\]
Indeed an arc from \(V_r\) to that predecessor precludes every exit in \(P_r\) by triangle exclusion.

For each allowed signature \(P\) require
\[
 G_P=X-u(P)-2v(Q(P))\ge0,\qquad L_P=Z-2u(P)-v(Q(P))\ge0.
\]
These bounds cover all remaining vertices outside the priced sets. On the priced sets require also
\[
 G_{P_r}\ge a_r,\quad L_{P_r}\ge b_r,\quad
 3G_{P_r}\ge a_r+2b_r,\quad 3L_{P_r}\ge b_r+2a_r.           \tag{A2}
\]
Indeed internal contributions at a terminal set alone are bounded by \((a_r,2a_r/3)\), and on an initial set alone by \((2b_r/3,b_r)\). For coincident sets with local probability atom \(\rho\), the first contribution is bounded by
\(a_r\rho+(1-\rho)(a_r+2b_r)/3\) and the second by interchanging \(a_r,b_r\). The endpoint bounds give (A2). This is why the initial and terminal components can have unrelated orders.

Here are explicit nonnegative integral coefficients for the first two alternatives, encoded as digit strings in the order \((u,d,a\,;\,v,e,b)\) with commas between vectors below. Two digits in a signature denote its two labels. The pentagon choices for \(01,02\), respectively, are
\[
 (01111,0,1,\ 00000,2,2),\qquad (00010,0,1,\ 00100,0,1).
\]
For the square with two different pairs rotate the cycle and order the marks as follows.
\[
\begin{aligned}
 (01,12)\ \text{or}\ (01,13)&\quad (1111,0,11,\ 1100,1,11),\\
 (01,23)&\quad (3131,0,40,\ 2000,4,42),\\
 (01,02)&\quad (0220,0,04,\ 3010,0,22),\\
 (02,13)&\quad (1111,0,11,\ 0111,0,11).
\end{aligned}
\]
For the sole consecutive pair \(01\) use \((0121,0,1,\ 0000,2,2)\). For sole opposite pair \(02\) and a singleton \(0\) or \(1\) use respectively
\[
 (0110,0,00,\ 0000,1,01),\qquad (0011,0,00,\ 0000,1,01)
\]
in mark order pair then singleton. Rotation through two steps covers the other singletons. The zero entries mean that only the initial singleton set is needed. Substitution in the displayed inequalities uses every \(H\subseteq C\), and every permitted \(P\) of size at most two. The lab functions `ap_envelope` and `ap_theorem` perform this integer substitution and verify rotation coverage. The proof involves only the intrinsic cycle contacts, with no enumeration or cutoff on ambient graphs.

**PROVED · Remaining alternatives.** If every signature has at most one member, take \(x_C=\mathbf1,\ z_i=2\) and all other entries zero. For an initial parentless set take \(x_C=\mathbf1,\ z_U=4\gamma\). Here the internal first load on \(U\) is at most \(8/3\), its second at most 4, and the vertices off \(U\) see no \(z\)-mass in their exits.

For a pentagon initial set with at most one parent per member, assign each member its parent \(j\) or any index if parentless. Average the cyclic rotations starting at \(j\) of
\[
 u=(3,4,4,4,2),\quad d=3,\qquad v=(0,0,2,0,0),\quad e=8
\]
using the assignment distribution under \(\gamma\). Put \(z_U=6\gamma\), giving \(X=20,Z=16\). At \(C\) the price seen inside \(U\) is bounded by the average of \(6\mathbf1_{\ell=j}\) at \(\ell\), giving the two cycle tests above. At \(I_*\) the exit mass is at most 10. At \(U\) the first load is at most \(4+2(2+2)\), the second at most \(8+2+6\). Off \(U\) the two exterior tests follow from \(G_P,L_P\ge0\) for each rotation. The apex inequalities are immediate.

Finally suppose every exterior signature is \(02\) on a square. Let \(J_*\) be the predecessors sending to at least one of \(0,2\). No exterior vertex can send to \(J_*\) or \(C\). When \(J_*\ne\varnothing\) there is a probability \(\beta\) on it with \(A[J_*]\beta\le\mathbf1/2\). Indeed, for any row probability \(r\), the minimum entry of \(r^TA[J_*]\) is at most \(r^TA[J_*]r\le1/2\) by orientation, so minimax applies. Use
\[
 x_C=(3,5,3,5),\quad z_C=(2,0,2,0),\quad z_{J_*}=8\beta ,
\]
placing the last 8 at \(i\) if \(J_*\) is empty. Now \(X=16,Z=12\). Each predecessor sees at most \(4+4\) on \(J_*\) or at most 8 outside it, and receives no \(x\)-mass. The exterior loads are \(6,12\), and the cycle loads at most \(12,12\). This proves the assertion with arbitrary legal predecessor contacts.

### 6.2 PROVED · Engineered search, sample only

For the full unrestricted vectors use \(G=[M\mid R]\), where the extra columns are zero except for the second rows indexed by \(D\), on which they equal \(K_D^T=(B[D]-J)^T\). With \(s\) equal to one on game columns and zero on extra columns, solve
\[
 \max\{g: Gy\ge g\mathbf1,\ y\ge0,\ s^Ty=1\}
 =\min\{g:G^Tb\le gs,\ b\ge0,\ \mathbf1^Tb=1\}.
\]
At nonpositive value the right vector gives (A1). A positive left value excludes (A1) by pairing. The lab reconstructs both sides over the integers with a common denominator before ranking any candidate.

The stress generators use an exterior directed square of four cells with two opposite cells expanded to squares and an additional terminal square. In the first generator the four cells send completely to the terminal square. On their union \(E\) a common tight probability assigns mass \(1/4\) to each cell uniformly. Pairing the packing on \(E\) with that probability forces zero terminal price, then equality everywhere on \(E\). Invertibility of \(B[E]\) modulo three forces the prescribed ratios. The second generator retains only the two opposite expanded cells' joins to the terminal square. The third uses an acyclic chain of four independent layers sending to an independent terminal set. The search deletes and greedily completes cross contacts, retaining legality, half contact and strong connectivity, with occasional acceptance of inferior margins.

**PROVED · Sample only.** Across 324 distinct labeled strong outputs, 103 had arcs in both directions between \(I_*\) and \(D\) at the set level. The largest exactly certified optimum was \(-124403/1681645\). Thus every retained graph admitted a \(D\)-packed dual. The maxima concern this replay alone.

**OPEN.** The theorem permits arbitrary internal acyclic depth with signature preservation and also allows cross-signature edges under the local hypotheses. Existence of a \(D\)-packed dual on all half-contact apexes, including arbitrary acyclic exteriors without those hypotheses, remains unresolved.

## 7. PROVED / KILLED / OPEN · Parallel conditioning and compulsory joint use of faces

**PROVED.** At three the **entire** interval attachment construction of T43 §7 passes one original round. Occupancy is arbitrary, every subset of cross-group joins is allowed and the legal interiors need no testing hypothesis. The result also allows balanced substitutions in the core. A local linear identity independent of the order proves positivity of every exterior slack. For general cutoffs a separate argument handles an arbitrary number of groups with a common missing receiver.

**KILLED.** Among strict strong primes outside the balanced-core attachment construction, an individually conclusive forced equation need not exist. An infinite family needs exactly two forced equations to exclude even weak feasibility. The full first batch still works.

### 7.1 PROVED · Averaging inside an arbitrary exterior group

Here the original weak system is
\[
 0\le t\le1,\quad y\ge0,\quad \sum y\le1,\quad s=Bt-1\ge0,\quad Lt=B^Ty.
\]
Strict means \(\sum y<1\). Test \(s_i=0,y_i=0\) separately on the original **weak** system, forcing the partner zero whenever the tested face is empty. Impose all implications simultaneously before testing strictness.

Use a core with positive probability \(p\), \(Bp=B^Tp=1\). At each position \(i\) allow an arbitrary legal group \(E_i\), possibly empty. It receives exactly from the core predecessors of \(i\) and sends to \(i\) and all core successors of \(i\). Allow arbitrary subsets of the prescribed intergroup joins \(E_i\to E_j\) on core arcs. A cycle crossing positions projects after contraction to a nontrivial closed core walk. The core label cannot return to its own group within the position. Legality follows. A weak point is \(t=y=p\) on the core and zero elsewhere.

Write \(a,u\) for core inputs and prices, \(b,v\) for the corresponding group totals by position. Put
\[
 D=a+b,\quad Y=u+v,\quad X=\sum D,\quad W=D+hY,\quad
 e=BD-b-1,\quad f=e+b,\quad g=e+kb+hkv,\quad F_0=p^Tf,\quad G_0=p^Tg .
\]
Matrices in the next displays refer to the core. The core equations, grouping like terms in stationarity, are
\[
 e\ge0,\quad BD=1+f,\quad LD=B^TY+b+kv,\quad B^TW=(qX-1)1-g.
\]
Consequently \(F_0=X-1,\ G_0=qX-1-\sum W\) and
\[
 G_0-kF_0=h(1-\sum Y)=h\,p^T(kv-e)\ge0.                         \tag{C1}
\]
In particular \(v=0\) excludes strictness.

For \(x\in E_i\) let \(m_x^\pm\) count missed group input mass on allowed outgoing and incoming joins, respectively, and \(w_x^-\) missed incoming price. With \(I_x^0,O_x^0\) referring to the group interior, subtraction of stationarity gives
\[
 a_i-u_i=(L_{E_i}t_{E_i})_x+q v_i-y_x-qy(I_x^0)
       +(q/h)(m_x^++m_x^-)+q w_x^- .                            \tag{C2}
\]
In particular \(a_i\ge u_i+t_x+k y_x\). Eliminate \(m_x^+\) in \(s_x=e_i+ka_i+t_x+qt(O_x^0)-qm_x^+\) to obtain
\[
 s_x\ge e_i+a_i+kt_x+h(u_i+ky_x)+qt(O_x^0)+qm_x^-+qh w_x^- .
\]
Thus one zero exterior slack forces \(e_i=a_i=u_i=0\), then \(b_i=v_i=0\) by (C2) at all its members.

Averaging (C2) against the actual prices gives an unconditional bound. Indeed \(2\sum_{x\in E_i}y_x y(I_x^0)\le v_i^2-\|y_{E_i}\|^2\) by orientation, so
\[
 v_i(a_i-u_i)\ge(q/2)v_i^2+(h/2)\|y_{E_i}\|^2 .
\]
In particular **\(2a_i\ge q v_i\)** everywhere. The stronger \(a_i\ge b_i+u_i+kv_i\) holds on any nonempty group admitting a probability \(\beta\) with \(B_{E_i}\beta\le1,\ L_{E_i}\beta\ge1\), by averaging (C2) with that law. We call such a group tested. No such law is used in the next theorem at three.

### 7.2 PROVED · A translated window certificate for all orders

Let the core be \(C_N^{1,\ldots,d},\ N=qd+1,\ d\ge1\). For an arbitrary position \(i\), subscripts in this paragraph denote \(i+rd\bmod N\) for integer \(r\). Define
\[
 A_r=qD_r-\sum_{j=0}^{q-1}(a-e)_{r+j}-qF_0,\qquad
 C_r=qW_{r+k}-\sum_{j=0}^{q-1}(W+g)_{r+j}+qG_0.
\]
Both vanish. The outgoing windows at the \(q\) successive step positions partition the core except for the first position. Their incoming windows partition the core except for the last one. Sum \(a-e=1-qAD\) and \(W+g=(qX-1)1-qA^TW\) on these windows, using (C1). These equations are the local version of the forward and reverse shift inversions of T43 (7.6)–(7.7). They do not need an error estimate for the Fourier tail.

At \(q=3\) let the eight weights indexed from \(-8\) to \(-1\) be
\[
 \alpha=(1,-1,0,-5,-2,-22,-12,-172),\qquad
 \beta=(2,-2,6,-10,23,-42,88,-172).
\]
Give \(c_{-5},c_{-3},c_{-1},c_0\) the values \(4,19,84,172\) with all others zero. The coefficientwise inequality is
\[
 \sum_{r=-8}^{-1}(\alpha_r A_r+\beta_r C_r)
 +\sum_r c_r(2a_r-3v_r)+320(G_0-2F_0)+F_0+G_0
 \le876a_0+516b_0+348u_0 .                                      \tag{C3}
\]
For verification expand in the nonnegative variables \(a,b,u,v,e,F_0,G_0\). The lab checks the entire coefficient vector. Equivalently collect the two windows at index \(r\) with \(l_r=\alpha_r+\alpha_{r-1}+\alpha_{r-2}\), \(m_r=\beta_r+\beta_{r-1}+\beta_{r-2}\). Their variable part at \(r\) is \(3\alpha_rD_r-l_r(a_r-e_r)+3\beta_{r-2}W_r-m_r(W_r+g_r)\) with zero extension. Coincidences modulo \(N\) just add coefficients.

A zero exterior slack at position 0 would give \(F_0=G_0=0\) by (C3). But \(F_0=0\) gives \(f=0\) and \(D=p\), since \(\det B\equiv1\bmod q\). This contradicts \(D_0=0\). Thus **every exterior price is forced to zero**, and (C1) excludes strictness. There is no hypothesis on which positions are occupied or which joins are missing.

**PROVED · Balanced core extensions.** The proof applies when each core position is replaced by any balanced tight graph with complete joins along the core arcs. Attach the group before its entire block with uniform contacts to the other core blocks as above. Use totals for \(a,u\) and average the internal rows with the block's positive balanced probability. The identities \(B\beta=B^T\beta=L\beta=1\) inside that block give the same core equations with \(e\) the averaged slack. The individual exterior equations (C2) remain unchanged. More generally on an arbitrary balanced core, (C3) applies at any position with the following local certificate. Use probability columns \(\theta_r\) for \(-8\le r\le1\), \(\theta_0\) a point mass at that position, and impose
\[
 \theta_r+A^T\sum_{j=0}^2\theta_{r+j}=1,\qquad
 \theta_{r+2}+A\sum_{j=0}^2\theta_{r+j}=1 \quad(-8\le r\le-1).
\]
Read each subscript as averaging against \(\theta_r\). The same summations prove both window equations. Such certificates at all occupied positions suffice independently.

**PROVED · The all-cutoff test.** For any \(q\), the same translated window equations give a sufficient LP over indices \([-R,R]\), with no dependence on the graph order. Take nonnegative \(a,b,u,v,e,F_0,G_0\) with the two equations for all complete windows, \(G_0\ge kF_0,\ 2a\ge qv,\ a_0=b_0=u_0=v_0=e_0=0,\ F_0=1\). Infeasibility suffices since at a zero face \(F_0>0\) and one may scale. With tested groups one may impose \(a\ge b+kv\) everywhere. The lab reconstructs a rational exclusion in this last version at \((q,R)=(4,8),(5,15)\), proving the theorem over all widths and arbitrary partial occupancy and missing joins in both cases. The certificates use only translated identities, including when windows wind around the circle. **OPEN** whether analogous certificates always exist.

### 7.3 PROVED · A many-group test for every cutoff

Here is a sufficient condition on arbitrary balanced cores with arbitrary missing joins. Retain \(U=B^{-1},\ M=kU+U^T-qpp^T,\ P=k(U+U^T)-qpp^T\) from T43. From (C1),
\[
 h(D-Y)=M e+P b+hk U^Tv .
\]
Let \(J_{ij}=1\) for a **wholly missing** allowed intergroup join \(E_i\to E_j\) among occupied groups, and zero otherwise. Put \((\lambda_i,\nu_i)=(1,h/2)\) at occupied groups, improving to \((2,h)\) on tested groups. From (C2), keeping wholly missed terms when averaging, on occupied positions
\[
 h(D-Y)\ge h\operatorname{diag}(\lambda)b+h\operatorname{diag}(\nu)v
       +q(J+J^T)b+hqJ^Tv .
\]
If \(v_i=0\), use any member directly for the first version. For a nonnegative column \(r\) supported at occupied positions put \(\rho=\max(0,\max_l (r^TM)_l/p_l)\). To exclude any weak point with **nonzero** \(v\) supported in a proposed set \(H\), it suffices that
\[
 \begin{aligned}
 (P^Tr)_i&\le h\lambda_i r_i+q((J+J^T)r)_i &&\text{on all occupied positions},\\
 hk(Ur)_i+k\rho p_i&<h\nu_i r_i+hq(Jr)_i &&(i\in H).
 \end{aligned}                                                    \tag{C4}
\]
Indeed multiply the preceding inequalities by \(r\) and use \(p^Te\le kp^Tv\). This distinguishes the support to be ruled out from the positions that may fund the proof. When testing \(s_x=0\), remove its own group and any group with a wholly missed allowed join into \(x\) from \(H\). If (C4) works, \(v=0\), hence \(e=0\). For an interval core, subtracting the consecutive tight rows gives \(qD_{\ell+d}=k a_\ell+q b_\ell+a_{\ell-1}\) in ordinary circular order. One zero \(D_i=0\) would propagate backwards in steps of \(d\) through the entire circle. Thus the tested face was empty. For a general core replace this last step by checking \(D_i>0\) on \(D=a+b,\ BD=1+b,\ a,b\ge0\) restricted to the permitted \(b\)-support. In the simultaneous batch one can use (C4) with just the remaining possible price positions and no extra positivity condition. No iteration of face tests is involved.

**PROVED · A common receiver.** At every \(q\), on the interval core of any width \(d\ge2\), take any number of groups, one at \(j\) and all others at positions \(i\to j\), deleting their joins into \(E_j\) entirely. All other eligible joins may be arbitrary and the interiors need no testing laws. A zero slack in \(E_j\) forces all \(v=0\) directly, impossible by the tight recurrence. After forcing \(v_j=0\), use \(r=e_j^{\rm unit}\) in (C4). The needed inequalities are precisely
\[
 P_{jj}\le h,\quad P_{ji}\le q,\quad
 hk U_{ij}+k\max(0,\max_\ell M_{j\ell})<hq\quad(i\ne j\text{ occupied}).
\]
These hold simultaneously by the all-width Fourier bounds of [T43 §7.2](dag_turn43_trackA.md). This extends its two-group conclusion to unbounded occupancy. The same averaging allows arbitrary balanced core blocks. **OPEN** for general higher-cutoff partial occupancy without the additional conditions.

### 7.4 KILLED · One forced equation need not suffice, even outside balanced cores

At three use the following tail masks in zero-based order, with bit \(j\) denoting an arc to \(j\).
~~~text
34826 104860 637944 32784 557216 629185 769929 524544 526856 629785
784539 4104 41096 639385 1018299 65664 657536 792985 564159 2049
~~~
Call the graph \(G\). The permutation adding four modulo twenty is an automorphism. Replace labels \(0,1\) by any nonempty balanced tight blocks, keeping all quotient joins except that \(0\to1\) may be an **arbitrary bipartite subgraph**. These graphs obey all the following conclusions.

* They are legal and strong. There is a strict weak-system point with \(y_x=0\) separately for **every** vertex \(x\).
* The original faces \(s_2=0\) and \(s_6=0\) are empty, and \(y_2=y_6=0\) together exclude even weak feasibility. Thus there is no double-empty pair and no individually conclusive forced equation. The least size of a conclusive batch is exactly two.
* They cannot be balanced-core attachments of §7.1. Such attachments have a weak complementary point on the core, which would survive every implication.
* If the bipartite matrix has distinct rows and distinct columns, the graph is prime. For example take two intervals of the same order \(3d+1\) and delete a perfect matching. This gives strict noncore primes of unbounded order.

**Proof.** Legality follows by projecting crossing cycles. The lab checks legality of \(G\) and strong connectivity even after removing \(0\to1\). Thus quotient paths lift between arbitrary vertices, using a return walk for vertices of the same block. For primeness consider a module meeting two positions. Starting with any such pair, adjoin any position whose incidences to previously included positions differ, ignoring the ambiguous pair \(\{0,1\}\) in making the comparison. The lab verifies that every pair closes to all twenty positions. Each newly joined position must lie entirely inside the module since every one of its vertices distinguishes two members. After every position has a member, the same conclusion applies to both initial positions, each having mixed incidences away from the ambiguous pair. A module wholly within one expanded position cannot contain two labels since the opposite position distinguishes them by the row or column condition.

The strict inclusions have short exact verification. On \(G\) impose \(t_0=t_1=y_0=y_1=0\) and separately \(y_j=0\) for each \(j\). Integer witnesses of strictness are reconstructed by the lab. Each lifts with zeros throughout both substituted blocks. In both affected rows all internal and modified cross terms then vanish, while the other rows are unchanged. Thus every price face admits strictness.

For the exclusions average the two substituted blocks with their balanced probabilities. The aggregated inputs \(t\) and prices \(y\) are block **totals**. Omit input caps, and write the variable column as \((b,t,y)\ge0\), with the threshold \(b\) normalized to one for feasibility. Use the two endpoint adjacencies \(A_0=A(G)\), \(A_1=A_0-e_0 e_1^T\). In matrix notation let
\[
 L_j^*=\binom{(I+3A_j)t-b1}{b-\sum y},\qquad
 E_j^*=[I+3(J-I-A_j-A_j^T)]t-(I+3A_j^T)y .
\]
Here \(L_j^*,E_j^*\) denote coefficient matrices. Each aggregate column in the stack of inequalities and equations is a convex combination of the corresponding two endpoint columns. Indeed the \(t_0\) column changes only in the gap at 1, by the omitted fraction measured with the testing law at 1. The \(t_1\) column changes in coverage and gap at 0 by the same fraction measured at 0. The \(y_0\) column changes only in the reverse row at 1. Different individual vertices can have different fractions. Every other column is fixed. The test rows \(T=s_2,\ s_6,\ (y_2,y_6)\) are fixed as well, used as equations one test at a time.

For each test the lab reconstructs a common exact certificate
\[
 \alpha\ge0,\qquad
 \alpha^T L_j^*+\beta^T E_j^*+\gamma^T T\le-D e_b^T\quad(j=0,1),\qquad D>0 .
\]
It horizontally concatenates the endpoints before dual reconstruction, so the multipliers are identical. This proves the asserted exclusions on every partial join by the columnwise observation. The product of this test with the strict witnesses proves that two original forced equations are necessary and sufficient. The argument does not use the size of either substituted block.

### 7.5 PROVED · Targeted noncore search, sampled scope

A diagonal weak point \(t=y\) at three must satisfy \((I+A+2A^T-J)t=0\), by stationarity. Thus a nonzero integer determinant excludes the entire balanced-core presentation of §7.1, including balanced substitutions. This filter is stronger than merely avoiding an indicated seed. For the displayed seed the determinant is \(2772871\). The filter does not assert the absence of small balanced induced subsets, which could include any induced directed square.

The lab tests only strongly connected primes with positive degrees in both directions, girth above three and nonzero determinant. The search starts with the four-orbit graph above, Mirror14 and Relax14, tries their indicated single-arc deletions and two-, three- and four-orbit completions. Each strict starting state also seeds nine steps of annealing. Single and paired arc toggles are proposed in a seeded order. Each step takes the first strict candidate up to six admissible new tests, using at most 95 positions. At order \(n\) the score penalizes individually conclusive equations by \((2n+1)^2\) each, double-empty pairs by \(2n+1\) each and every forced equation by one. For positive increase \(\Delta\), the integer acceptance comparison uses a million-point uniform grid and threshold \(T/(T+\Delta)\), with \(T\) decreasing from nine to one.

Of 167 distinct labeled LP inputs, 23 were strict. All 23 failed one original round. Twenty had a double-empty pair. The other **three** had fifteen forced equations each, **none individually conclusive**. The lab checks every tested feasibility, impossibility and batch exclusion over integers with positive homogeneous scale or exact Farkas multipliers. There was no survivor requiring second-round or full-split testing. **OPEN** whether every strict prime collapses in one original round. The exact unbounded results above do not depend on this search count.

## 8. PROVED / OPEN · Verification and logical limits

**PROVED · Replay.** From this directory run

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn45_trackA_lab.py
~~~

The single entry point imports existing A39, A41 and A43 helpers read-only. It requires no downloaded data or auxiliary output files. Integer masks and adjacency products check the graph restrictions. Linear programs use numerical proposals followed by exact primal and dual tests. In particular an unsuccessful numerical solver is never an infeasibility proof. The weak-face oracle checks a positive homogeneous scale or reconstructs a Farkas inequality. The marginal programs verify a supporting functional at an exact shipment. The rate search for §5.1 uses a fixed nonnegative separating row to filter dense opposing rates on a tenths grid, then checks the two complementary optima by exact matrix arithmetic. It is a positive witness search, with no assertion of completeness.

The lab checks the symbolic cancellations in the prefix bound, erasure variance, cubic trace, block cost, moving price and group equations. For singular redistribution it also checks exact rational projectors with an omitted label, including a nonzero discarded singular mode. Universal inequalities, asymptotic passages, graph constructions and extension to all block sizes are proved in the text. Sample counts refer to distinct labeled trials within the respective stated searches. They make no claim of isomorphism enumeration or estimates of population frequencies.

**OPEN · Remaining questions.** The arguments do not settle selector packing on all acyclic-outgoing graphs, radius shipment on that entire class, unrestricted Branch 1, conversion of every genuine bad cover into a game, exterior packing for all half-contact apexes, or universal one-round exclusion. An obstruction to a specific projection, charge, or algebraic implication alone gives no counterexample to any of these graph assertions.

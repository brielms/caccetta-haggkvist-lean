# 109 · Inverse positivity and the allocation of column capacity

**Pure DATG · Direct all-\(q\) CH closure strike 21**

## Results and scope

There is a difficulty with using equal-share rigidity as a preliminary lemma for Caccetta–Häggkvist (CH). **Even the unsaturated, prime, connected case of that rigidity problem is equivalent to CH.** Here connected refers to the graph on tails that share a head. The reduction goes through the first crossing of a real arc coefficient. It rounds the crossing to a graph with constant indegree, a positive right equalizer and a missing safe arc. A local change makes the outdegree nonconstant. Section 4 proves this equivalence and gives a finite structural generation of all potential exceptions, including saturated graphs and disconnected tail systems. Whether the list ever produces a free exception is open.

The other main results are a simultaneous capacity test for the entire centered inverse, restrictions on every signed inverse column, a spectral interval common to all vertex deletions, and two arithmetic tests. One test uses primes of the centered determinant. The other uses the first two ordinary equations even when the first skew test has arbitrarily large nullity. The allocation results include an exact ascent algorithm with no optimal endpoint as input and two constructible sufficient tests with opposite strict separations at every cutoff.

The starting points are [104, I.1, B1, III.2 and (24)](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md), [106, §§4 and 6.2](../astra_datg106_deg5_counting_boundary_gate17_onearc_and_two_equit_d5_strike18_allq/report.md), [103, §§3–5](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md) and [93, §§1–4](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md). We also distinguish the deletion and correction methods of [70](../astra_datg70_deletion_loss_eta_and_simplex_strike4_allq/report.md), [74](../astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/report.md) and [83](../astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md). The proofs here are mathematical arguments. No Lean verification or priority beyond the inspected project is claimed.

## 1. Three levels of minimality

All graphs are finite, nonempty and simple. Fix an integer \(q\ge2\). Free means no closed directed walk of length \(1,\ldots,q\), equivalently no cycle of those lengths by taking a shortest closed subwalk. Put \(g=q+1\). Use tail rows, exits \(O_i\), entrances \(I_j\), degrees \(d_i,h_i\) respectively, order \(n\), and
\[
 M=I+qA,\quad J=\mathbf1\mathbf1^\top,\quad N=M-J,\quad H=M^{-1},
 \quad x=H\mathbf1,\quad y=H^\top\mathbf1,\quad W=\mathbf1^\top x.
\]
Here \(W=W_*\) is a signed mass. A law is a probability column. The game value is
\[
 v=\max_w\min_i(Mw)_i=\min_p\max_j(M^\top p)_j,\qquad
 1/v=\max_{t\ge0,\ M^\top t\le\mathbf1}\mathbf1^\top t
     =\min_{a\ge0,\ Ma\ge\mathbf1}\mathbf1^\top a.                 \tag{1}
\]
For minimax, separate the convex hull of the columns from the open orthant strictly above the first optimum. The separating normal facing the orthant is nonnegative by unboundedness and can be normalized. Pairing gives the reverse bound. The diagonal gives \(v\ge1/n\), so scaling gives the second display of optima. A packing of mass \(F>0\) gives the dual law \(t/F\) and \(v\le1/F\). Passage means \(v\le1\), or weighted CH for this graph. A positive tight pair has \(Mw=M^\top p=\mathbf1\) for positive laws. Each forces every optimum on the opposite side to bind everywhere. All principal submatrices of \(M\) are invertible modulo \(q\). Both unit solutions have every coordinate \(1\bmod q\), by the adjugate, so neither has any zero.

The signed correction in #104 follows by writing \(a=x+Hs,\ s\ge0\) in (1). Thus \(1/v=W+\min y^\top s\) subject to \(s\ge0,\ x+Hs\ge0\). When \(x,y>0\) the correction vanishes. In general even the sign of \(1-W\) does not decide the game.

**Lemma 1 (the exact obstruction).** The following existence statements at fixed \(q\) are equivalent.

1. Some free graph has \(v>1\).
2. Some free graph has \(T=N^{-1}\ge0\) entrywise.
3. Some free graph has \(q\min d_i\ge n\).

**Proof.** A failure has \(Na>0,\ a\ge0\). Take a minimal induced failure. Every such \(a\) is positive by restricting to its support. If \(Nz\ge0\) and some \(z_i<0\), move from \(a\) along \(z\) up to the first zero. The image is still strictly positive, impossible. Apply this to both signs of a kernel vector, then to the inverse columns. Conversely \(T\mathbf1>0\) has image \(\mathbf1\). Uniform play proves 3 implies 1. To go back, perturb a strict law to positive rational entries and clear denominators, getting \(Ma\ge(L+1)\mathbf1,\ L=\sum a_i\), with positive integers. Replace vertex \(i\) by an interval on \(qk a_i+1\) cyclic vertices with steps \(1,\ldots,k a_i\), joining children completely on old arcs. A short walk cannot wrap internally by total advance. A mixed closed walk projects after deleting internal steps. The resulting minimum outdegree is at least \(k(L+1)\) on \(qkL+n\) vertices. Take \(qk\ge n\). \(\square\)

At two the orientation inequality \(a^\top Ma\le(\sum a_i)^2\) for \(a\ge0\) already precludes a failure. We keep the endpoint in the constructions.

An **inverse candidate** need only have \(T\ge0\) and be free. An **induced minimum** is a failure with no failing proper induced subgraph. A **minimum** minimizes order among all free failures, then arc count. A safe arc is a missing nonloop arc whose insertion preserves freeness. Saturation means none exists. A module is a set with identical incidences in both directions to every outsider. A prime graph has no proper nonsingleton module.

For every inverse candidate the adjugate is \((1-n)I+J\bmod q\) by taking cofactors of \(I-J\). Hence \(T_{ij}>0\) off the diagonal, and a zero on the diagonal requires \(n\equiv2\bmod q\). Set \(X=T\mathbf1,\ Y=T^\top\mathbf1,\ L=\sum X\). Multiplication gives
\[
 x=X/(1+L),\quad y=Y/(1+L),\quad W=L/(1+L)<1,\quad
 \delta=1-W,\quad T=H+xy^\top/\delta .                            \tag{2}
\]
In particular \(x,y>0\). The rank-one formula follows by multiplication whenever \(W\ne1\), with \(\det N=\det M(1-W)\) by multilinearity. An induced minimum is strong since a proper terminal strong component would inherit strictness by restriction. Reversal preserves induced minimality. A smaller reversed failure could first be reduced to an induced minimum and transposed back by (2).

At a minimum \(qT_{ji}\ge1\) for every arc \(i\to j\), since otherwise deletion of this arc gives the nonnegative inverse \(T+qT_{:i}T_{j:}/(1-qT_{ji})\). These are the inherited mechanisms behind the stronger tests below.

## 2. Exact ascent and the simplex of excess loads

### 2.1. What the tight arcs determine

A sink gives a dual point law. On a sinkless graph give each nonempty entrance set nonnegative shares summing to one. Write
\[
 (\mathcal T_\theta t)_i=\min_{j\in O_i}\theta_{ij}(1-t_j)/q,\qquad
 t=t(\theta),\quad F=\sum t_i.
\]
The map preserves \([0,1/q]^V\) and is \(1/q\)-Lipschitz in the maximum norm, giving a unique fixed point by geometric iteration. For rational shares select one minimizing successor per row, solve the affine equations on its cycles and then backwards on its trees, and check all inequalities. One can enumerate the finite selections. The slope around a cycle of length \(l\) has modulus at most \(q^{-l}\).

For any \(b\ge0\) satisfying \(qb_i\le\theta_{ij}(1-b_j)\) on the arcs, fix a minimizing choice \(f(i)\) at \(t\). Then
\(q(b_i-t_i)_+\le\theta_{if(i)}(t_{f(i)}-b_{f(i)})_+\).
Summing by head gives
\[
 F-\sum b_i\ge (q-1)\|t-b\|_1/(q+1).                              \tag{3}
\]
Summing the arc inequalities at a head proves packing feasibility. At a source its own entry suffices. Conversely any packing is in the box by an exit and can be lifted to shares by assigning \(qb_i/(1-b_j)\) and distributing the residual. Thus \(\max F=1/v\).

Let \(G\) contain all arcs attaining the minimum, \(Z=\{i:t_i=0\}\), and \(C=\{j:(M^\top t)_j=1\}\). The slack at a nonsource is the sum over entering arcs of \(\theta_{ij}(1-t_j)-qt_i\). Consequently \(C\) consists exactly of nonsources with **every** entering arc in \(G\). A source has slack \(1-t_j>0\). Every row has a tight exit, but that exit may lead to a slack column.

**Theorem 2 (stationarity from incidence data).** Form the matrix \(D\) with columns \(M_{:j}\) for \(j\in C\) and \(-e_i\) for \(i\in Z\). The following are equivalent.

* The shares are locally maximal, or globally maximal.
* \(\mathbf1\) belongs to the nonnegative column cone of \(D\).
* There is \(a\ge0\) supported on \(C\) with \((Ma)_i=1\) off \(Z\) and \((Ma)_i\ge1\) on \(Z\).

Only the tight arcs into \(C\), the vertices of \(C\), and the zero set enter this decision. There is an exact ascent direction when the cone test fails. In particular, for **positive** \(t\) stationarity is equivalent to \(C=V,\ x>0\), and then \(t=y\).

**Proof and algorithm.** Project \(\mathbf1\) on the cone. Concretely, for each independent sublist \(B\) of columns, including the empty one, compute
\[
 \lambda=(B^\top B)^{-1}B^\top\mathbf1,\quad u=\mathbf1-B\lambda .
\]
Keep a list with \(\lambda\ge0,\ D^\top u\le0\). A nonnegative combination can be reduced to independent support by moving along a dependence until a coefficient disappears. The cone is therefore a finite union of closed simplicial cones. A nearest point exists by bounding the search by a ball. At a nearest point the residual pairs nonpositively with every generator by one-sided variation and vanishes against each generator used positively by two-sided variation. This proves existence of the stated list. Conversely the tests imply nearestness by expanding squared distances. For a nonzero residual
\[
 \sum u_i=\|u\|_2^2>0,\quad u_Z\ge0,\quad (M^\top u)_C\le0.       \tag{4}
\]
Take half the minimum of 1, the ratios \(t_i/(-u_i)\) where \(u_i<0\), and slack divided by \((M^\top u)_j\) where this last number is positive. The resulting step \(\eta>0\) makes \(b=t+\eta u\) a better packing.

Lift \(b\) to shares \(\phi\) by the explicit residual rule above. For \(z=(1-s)t+sb,\ 0\le s\le1\), use
\[
 \theta(s)_{ij}=\frac{(1-s)(1-t_j)\theta_{ij}+s(1-b_j)\phi_{ij}}{1-z_j}.
                                                                    \tag{5}
\]
The shares sum to one and admit \(z\) by addition of the inequalities. By (3) the gain is at least \(s\eta\|u\|^2\), positive even arbitrarily close to the start. With zero residual the cone identity is exactly the last assertion about \(a\). Pairing gives \(\sum t=\sum a\), proving optimality by (1). For positive \(t\) the only possible \(a\) is \(x\), with no zero entries. All columns must then bind. \(\square\)

Formula (5) is the interpolation of #104. With a fixed optimum as endpoint it contracts each nonempty upper level containing that optimum, since the fixed point varies continuously (subtract the contraction equations). The new algorithm computes a direction from the local active constraints alone. Its worst case is a cone feasibility problem.

**Shorter moves.** For positive \(t\), a slack column \(j\) gives \(u=\operatorname{sgn}(x_j)H^\top e_j\). If all columns bind and \(x_j<0\), use \(-H^\top e_j\). For arbitrary \(t\), if \(O_i\cap C=\varnothing\), use \(e_i\) when \(i\notin C\), and otherwise \(e_i-e_k/q\) for any \(k\in I_i\) of positive mass. Such a \(k\) exists since \(t_i<1\). The only active increase is the diagonal and it is paid exactly. Hence stationarity requires a successor in \(C\) from every vertex. Following such choices in \(C\) forces at least \(g\) tight columns in a free graph. In particular fewer than \(g\) tight columns guarantee an explicit improvement.

Here is a simultaneous version. Pick a nonempty set \(B\) to raise by one. For every \(j\in C\) with \(r_j=|I_j\cap B|+[j\in B]/q>0\) choose a positive predecessor \(k(j)\notin B\). Charge each chosen predecessor only the **maximum** \(r_j\) assigned to it. If total charge is below \(|B|\), subtract those charges from \(\mathbf1_B\) to get (4), with positive sum in place of the norm identity. Indeed a donor pays simultaneously in all its exit columns and its diagonal can only help. This allows arbitrary overlaps and uses no guessed optimum.

**Descent to the tight columns.** There is also an ascent move that uses freeness on a smaller graph and can jump straight to the threshold. Let \(F<1\) and \(C\ne\varnothing\). Any dual law \(p\) on \(D[C]\), extended by zero, gives \(u=p-t\) satisfying (4) with sum \(1-F\) in place of the norm identity. In fact the loads on \(C\) are at most one throughout the segment. Off \(C\), stop at the first new binding column or at the endpoint and lift by (5). No law on the full graph was assumed. With \(t>0\) one can instead use the one-column direction if the only available information is that \(C\) is proper.

This works constructively whenever a terminal strong component of \(D[C]\) has a vertex meeting all its cycles. For a singleton take its point law. Otherwise, inside the component let \(o\) meet every cycle. Order the remaining vertices topologically. Select \(o\), then the last nonroot vertex in the positive forward ball from \(o\) for each radius \(1,\ldots,q-1\), then the last vertex in the entire order. At radius \(j\) the selected row cannot enter \(o\) by girth, or enter the ball by the order. All its exits therefore lie in shell \(j+1\), and the row itself is in shell \(j\) by sinklessness. The final row exits only to \(o\) and is at distance at least \(q\). These \(g\) distinct rows have disjoint exit sets in \(C\). Their uniform law has every load at most \((1+q)/g\). This is the disjoint-exit argument of #103 applied **only to the currently binding columns**. The exterior of \(C\) can have arbitrary cycle overlap.

Conversely any stationary subunit point supplies by Theorem 2 a strict witness on \(D[C]\) upon normalizing \(a\). Each positive \(a_j\) is at most \(1/q\), since a tight head has a positive predecessor of \(t\), whose \(Ma\)-score is one. Thus every row has an exit in \(\operatorname{supp}a\). That support itself contains an induced minimum. This proves the precise limitation of descent. At the least failure order every subunit point with a proper nonempty tight set admits the move. For an empty tight set every coordinate can increase a little. At a full tight set the inverse signs decide whether ascent is possible.

### 2.2. The exact inverse at a subunit maximum

**Theorem 3 (all unit-mass overloads).** Suppose a positive fixed point is stationary and \(F<1\). Thus \(x,y>0,\ F=W\). For every \(c\ge0\) with \(x^\top c=\delta\) the unique signed unit-mass row deployment with load \(\mathbf1+c\) is
\[
 p(c)=y+H^\top c=T^\top c.
\]
Then \(T\ge0\) if and only if **every** such deployment is feasible. It suffices to check the \(n\) allocations \(c=\delta e_i/x_i\). At these vertices the exact laws are \(T_{i:}^\top/X_i\). Under inverse positivity the only possible missing mass coordinate there is \(i\), and it is missing precisely for \(T_{ii}=0\). The transposed assertion holds simultaneously.

**Proof.** Invert \(M^\top\) and sum. The mass condition is exactly the displayed budget. Equation (2) gives the second expression. The budget simplex has the indicated vertices and their images are positive multiples of inverse rows. Use the off-diagonal cofactors for the last assertion. \(\square\)

For a general maximum with zero entries the cone test remains exact. One cannot identify its active system with the full inverse. At an induced minimum the positive optimum exists by (2) and its optimal shares are unique, \(q y_i/(1-y_j)\) on every arc. All arcs bind. This explains why a proof using only the existence of a long tight cycle would have to work even when the policy contains the entire graph.

## 3. Inverse tests without a degree model

### 3.1. Singular blocks and deletion geometry

For a partition \(S,U\) with both parts nonempty, block elimination gives
\[
 \det T_{SS}=\det N_{UU}/\det N,\qquad
 (T_{SS})^{-1}=N_{SS}-N_{SU}N_{UU}^{-1}N_{US}                     \tag{6}
\]
with the second identity only when \(N_{UU}\) is invertible. Indeed eliminating \(N_{SU}\) gives an upper diagonal block equal to the Schur complement, and inversion gives \(T_{SS}\). The determinant identity extends to singular blocks by replacing \(N\) by \(N+sI\) and taking the limit. Thus invertibility is equivalent on the two sides. Taking \(U\) a singleton already makes \(N_{UU}=0\). There is no unconditional inverse in the second formula. Whenever defined the complement has nonnegative inverse.

Fix \(i\), let \(U=V-\{i\}\). For an inverse candidate the following dichotomy is exact.

* If \(T_{ii}=0\), restriction of the normalized inverse row and column at \(i\) gives positive tight laws on the deletion, by \(TN=NT=I\). Conversely such equality forces singularity and \(T_{ii}=0\).
* If \(T_{ii}>0\), the inverse on the deletion is \(B=T_{UU}-T_{Ui}T_{iU}/T_{ii}\), by applying (6) to \(T\). Write \(r_j=T_{jU}/T_{ji}\) for all \(j\). Deletion **passes** precisely when a convex combination of \(r_j,\ j\ne i\), lies componentwise below or equal to \(r_i\).

Indeed a strict witness on the deletion is exactly \(Bs\ge0\) for some \(s>0\), that is, \((r_j-r_i)s\ge0\) for all \(j\ne i\). No convex combination can equal \(r_i\) since the rows of \(B\) are independent. Thus a dominated combination precludes a witness. In its absence the compact convex hull of the differences is disjoint from the closed negative orthant. Strict separation gives a nonnegative functional strictly positive on the hull, which can be perturbed to be positive. This proves both directions. In particular a single negative entry of \(B\) only rules out inverse positivity on that deletion.

At an induced minimum the reverse deletion passes too. Consequently on **each** positive diagonal we must have
\[
 \max_{j\ne i} H_{ji}/x_j> H_{ii}/x_i,\qquad
 \max_{j\ne i} H_{ij}/y_j> H_{ii}/y_i.                           \tag{7}
\]
For example \(z=X-X_i T_{:i}/T_{ii}\) vanishes at \(i\), with image one on \(U\). Some other entry must be negative. Use (2) to cancel the common rank-one term and transpose for the other inequality. More generally the same proof works with \(X\) replaced by \(Ts\) for every \(s>0\), using the ratios of \(T\) before cancellation. This is a simultaneous test of exposed rows, independent of the size of any exceptional degree set. In fact **one** such weak diagonal maximum kills induced minimality. The column sum \(y_i>0\) (or row sum \(x_i>0\)) would make the diagonal strictly positive in \(H\), hence also in \(T\), contradicting (7). Equivalently (7) remains strict on zero diagonals too. On the other hand, if \(n\not\equiv2\bmod q\) or if no deletion is positive tight, every diagonal of a candidate is positive. At an induced minimum a nonsingular deletion must satisfy the convex domination test with at least one strict coordinate. On a singular deletion the convex test is omitted.

**Which vertices can vanish together?** At the least failure order form a set \(Z_0\) of vertices \(i\) satisfying both of the following tests.

* For every missing \(a\to b\) with \(a,b\ne i\), there is a return \(b\leadsto a\) of length at most \(q-1\) avoiding \(i\).
* \(H_{ii}<0\) and \(d_i+h_i\equiv e-(n-2)/q\bmod q\), where \(e\) counts arcs. Set \(Z_0=\varnothing\) unless \(q\mid n-2\).

Every zero diagonal lies in \(Z_0\). Indeed a positive tight deletion must be saturated, since a safe insertion overloads its unique dual and would give a smaller failure. The sign follows from (2). The mass of the right unit solution on the deletion is one, hence \(1\equiv n-1-q(e-d_i-h_i)\bmod q^2\) by (8). Thus one safe arc confines every zero to its endpoints, two vertex-disjoint safe arcs force strict positivity everywhere, and three zeros force saturation. Even on a saturated graph, any vertex through which all short returns for a single missing nonincident arc must pass is strictly positive. These are tests on named paths, without any degree-support assumption.

For a quantitative version fix a tail \(a\) and its set \(F_a\) of safe extra heads. At each \(i\),
\[
       q\sum_{b\in F_a}(T_{ia}T_{bi}-T_{ii}T_{ba})_+\le T_{ii}.
\]
Insert just the positive summands. They are jointly safe since a simple cycle uses only one exit at \(a\). The new graph still fails at least order and has nonnegative inverse. The rank-one inverse update with denominator \(1+q\sum_b T_{ba}\) gives the inequality on its \(i\)-th diagonal. This is the simultaneous diagonal specialization of the star calculus of #74. It applies in reverse as well.

### 3.2. Sign propagation and support

The real Neumann series for \(H\) is generally divergent, already on a circuit. We use the finite identity
\[
 H=\sum_{l=0}^{m-1}(-qA)^l+(-qA)^m H .                           \tag{8}
\]
Congruences of rationals below use denominators prime to the indicated primes. In particular \(H_{ii}\equiv1\bmod q^{q+1}\) and \(H_{ij}\equiv-q\bmod q^2\) on arcs. The first assertion uses only freeness.

**Theorem 4.** In any inverse candidate every row and column of \(H\) has at least \(q+2\) nonzeros, at least two of each sign. In a column \(c=H_{:i}\) with some nonzero on \(O_i\), each sign occurs at least \(\lfloor(q+1)/2\rfloor\) times. This latter hypothesis holds whenever \(H_{ii}\ne1\). If the graph is strong and this column has proper support \(S\), then, under the same hypothesis,
\[
                       2^{|S|-q-1}\ge q .                        \tag{9}
\]
There are identical reverse tests. In particular sparsity at **one** root can exclude the entire inverse candidate.

**Proof.** We can assume \(q\ge3\) by Lemma 1. Both unit solutions are positive of mass below one. Every vertex has an entrance and an exit since otherwise a unit solution has a coordinate one. The support \(S\) contains \(i\) by (8). On \(S\), \(c_S=M_{SS}^{-1}e_i\) has sum \(y_i\in(0,1)\). An acyclic support gives an integral inverse by nilpotence. Thus \(S\) contains a cycle. At size \(q+1\) it is a chordless spanning cycle by girth. The column entries are proportional to \(1,-q,\ldots,(-q)^q\), so no nonempty subset sums to zero by the largest power. An exterior entrance into \(S\) would require just such a sum in \(Mc=e_i\). With no exterior entrance the left equations on \(S\) force \(y_j=1/g\) throughout, impossible.

From a nonzero successor of \(i\), follow an exit of opposite sign until reaching \(i\) or repeating a vertex. Such an exit exists at every nonzero row other than \(i\). A repetition gives an alternating cycle. A first hit of \(i\) completes a cycle with the starting arc, alternating except possibly across that arc. Girth proves the sign counts. The row \(i\) equation gives the assertion about \(H_{ii}\).

If there is no active exit, \(c_i=1\). There must be a negative entry since \(\sum c=y_i<1\). If the only positive is \(i\), a negative at \(k\) must have \(i\) as successor and satisfies
\(-c_k=q\sum_{O_k} c_j\ge q(y_i-c_k)\), impossible. If the only negative is \(k\), every positive \(h\ne i\) enters \(k\). Thus \(k\) must enter \(i\), since it needs a positive exit and digons are forbidden. For such an \(h\), every predecessor \(r\) differs from \(i,k\) and must enter \(k\) by the equation at \(r\). Hence \(I_h\cup\{h\}\subseteq I_k\), and \(1=y_k+qy(I_k)>y_h+qy(I_h)=1\). This proves the unconditional counts.

For (9), every point of \(S\) reaches \(i\) internally. Otherwise the nonreaching points solve a homogeneous invertible principal system. Let \(D_l\) be the layers of internal distance to \(i\), with last index \(a\ge q\) by an active exit and girth. Strength supplies an exterior entrance from \(z\). Sum (8) on \(S\) over \(O_z\cap S\) through the minimum contact distance \(d\). Since the sum is zero, the number of shortest paths from those contacts at distance \(d\) to \(i\) is a positive multiple of \(q\). It is at most \(\prod_{l=0}^a|D_l|\le2^{|S|-a-1}\), proving (9). \(\square\)

### 3.3. A common real spectral interval

**Theorem 5.** At a minimum put \(\alpha=1/\rho(T)\), where \(\rho\) denotes spectral radius. Then \(0<\alpha<1\). The closest eigenvalue of \(N\) to zero is uniquely \(\alpha\) and it is simple. On \(0<s\le\alpha\) **all** polynomials \(\det(N_{-i,-i}-sI)\) are nonzero of sign \(\operatorname{sgn}\det N\). On \(0\le s\le\alpha\), \(M-sI\) is invertible and
\[
 W_s=\mathbf1^\top(M-sI)^{-1}\mathbf1
 \quad\text{increases strictly from }W\text{ to }1 .
\]
Hence no real adjacency eigenvalue belongs to \([-1/q,-(1-\alpha)/q]\). The endpoint is determined by the centered spectrum alone.

**Proof.** At the least failure order both open neighborhood families are antichains. If \(O_a\subseteq O_b\) at distinct vertices, insert \(b\to a\) if absent. A short return could start at \(b\) instead, so insertion is safe. The enlarged graph still fails and has positive equalizers by least order. Row \(b\) now strictly beats \(a\), impossible. Reverse for entrances. Consequently \(h_i=1,\ I_i=\{a\}\) implies \(O_a=\{i\}\).

The diagonal of \(TN=I\) gives \(X_i=T_{ii}+\sum_{j\in I_i}qT_{ij}-1>h_i-1\). Indeed equality would require \(n\equiv2\bmod q\) from a zero diagonal and \(q\mid\det N\) from an arc equality, incompatible. For \(h_i=1\) we also have \(X_a+qX_i=L+1\) and \(X_a<(L+1)/q\) by an entrance at \(a\). Thus every \(X_i>\min(1,c(L+1))\) with \(c=(q-1)/q^2\). The possibility \(c(L+1)\le1\) would give \(L/(L+1)>nc\ge(q+1)c=1-1/q^2\), whereas \(L/(L+1)\le1-c\). Thus every \(X_i>1\).

Since \(T^2>0\), the Perron root is simple, strictly dominant and has positive left and right vectors. For completeness, maximize \(\lambda\) with \(Tu\ge\lambda u\) over nonnegative unit-sum \(u\). This is attained by compactness and bounded by the largest column sum. A nonzero slack becomes strictly positive after applying \(T^2\), contradicting maximality at the normalized \(T^2u\). Thus \(u>0\) is an eigenvector. Conjugation by \(\operatorname{diag}(u)\) and division by \(\lambda\) gives a stochastic matrix whose square is positive. Equality in the maximum-modulus bound for its square forces a peripheral eigenvector to be constant. Bounded powers exclude a Jordan chain there. Transposition supplies the other vector. The row sums \(X_i>1\) give \(\rho(T)>1\).

For \(0\le s<\alpha\),
\[
 R_s=(N-sI)^{-1}=\sum_{k\ge0}s^k T^{k+1}.
\]
Convergence follows by the stochastic conjugation. Off zero every entry is positive. Applying (2) at \(s\) gives \(W_s=L_s/(1+L_s)\) for \(L_s=\mathbf1^\top R_s\mathbf1\), strictly increasing to one in the mass variable \(W_s\), since \(L_s\) diverges by the positive eigenvector. At \(\alpha\) the adjugate of \(N-\alpha I\) is a nonzero multiple of the positive right-left outer product by simplicity, so adding \(J\) gives nonzero determinant. Continuity gives the endpoint and the spectral exclusion. On the open interval each deletion determinant equals \(\det(N-sI)(R_s)_{ii}\), with strict sign retained at the endpoint by the adjugate. \(\square\)

In fact \(|\det(N-sI)|\) strictly decreases up to the root, by differentiating its logarithm to get \(-\operatorname{tr}R_s\) in the interior. A deletion root in this interval, an earlier uncentered root, or failure of the simple dominant reciprocal condition kills a proposed minimum. This is a test of the whole pencil even when the degree histograms have no repeated entries. Also \(q\min d_i\le n-1\), since otherwise \(N\mathbf1\ge\mathbf1\) would give \(X\le\mathbf1\). The same holds in reverse. A constant outdegree at a minimum is impossible since the uniform right law would give a constant score at most one, contradicting the positive left equalizer of score above one. Likewise for indegrees.

### 3.4. Primes of the centered determinant

Write \(D_M=\det M,\ D_N=\det N,\ a=\operatorname{adj}(M)\mathbf1,\ b=\operatorname{adj}(M)^\top\mathbf1\). Let \(P_+\) be the set of positive inverse diagonals.

**Theorem 6 (two modular supports).** For an inverse candidate suppose \(p^h\parallel D_N,\ p\nmid D_M\), with \(p\) prime. For \(1\le k\le h\) put
\[
 S_k=\{j:p^k\nmid a_j\},\qquad R_k=\{j:p^{h+1-k}\nmid b_j\}.
\]
Then \(S_k\cap R_k\subseteq P_+\). All maximal column minors of \(N[:,S_k]\) are divisible by \(p^k\), and the transposed statement holds for \(R_k\) at precision \(h+1-k\). Each exterior point sends an arc into \(S_k\), and receives one from \(R_k\). For a proper support \(S=S_k\) of size \(s\), every exterior \(j\) satisfies
\[
 p^k\mid \det(M_{SS}-q\mathbf1 A[j,S])\ne0,\qquad
 \begin{cases}
 p^k\le(q+1)^s& s\le q,\\
 p^{2k}\le(q^2s)^s&\text{always}.
 \end{cases}                                                       \tag{10}
\]

**Proof.** A zero diagonal gives \(a_i b_i=-D_N(\operatorname{adj}M)_{ii}\) by (2). On the intersection the product has valuation at most \(h-1\). Also \(x\) has sum one modulo \(p^k\), solves \(Nx=0\) there and is supported there on \(S\), with a unit coordinate. Restrict to any \(s\) rows and multiply by the adjugate to prove the minor condition. The exterior equation \(q A[j,S]x_S=1\) proves domination. Subtract it from each interior equation to obtain the determinant condition, using the same unit coordinate. The determinant is one modulo \(q\) and each entry has absolute value at most \(q\), giving the second bound by row norms. For \(s\le q\) the interior is acyclic, with determinant one for \(M_{SS}\). The corrected determinant is \(1-q A[j,S]M_{SS}^{-1}\mathbf1\). Expand in paths. A path on any given nonempty subset has just one possible order by a topological sorting, giving the binomial bound. Reverse all arguments for \(R_k\). \(\square\)

In particular, let \(m_c(k)\) be the smallest size of a nonempty column set satisfying the maximal minor, exterior and (10) tests at precision \(k\), and define \(m_r\) in reverse. Then
\[
 |P_+|\ge\max_{1\le k\le h}\big(m_c(k)+m_r(h+1-k)-n\big).
\]
The zero branch requires disjoint feasible sets at every split, with the column sets increasing and the row sets decreasing. Even a single forced intersection outside allowed positive diagonals is fatal. This test has no force if there is no eligible prime.

### 3.5. A second-order test for arbitrary skew nullity

Now suppose **all** inverse diagonals vanish. Let \(u=d-\min d,\ v'=h-\min h\) be degree excess columns, \(S=\operatorname{supp}(u+v')\) and \(U=V\setminus S\). Here \(d,h\) denote the two degree vectors. Assume only \(U\ne\varnothing\). Put
\[
 P=A[U,S],\quad R=A^\top[U,S],\quad C=A[U,U],\quad
 L_0=[P-R,\ -\mathbf1].
\]
Take any integer matrix \(B\) annihilating \(L_0\) on the left. In particular one may take all integral left relations, using a lattice basis. For \(p^a\parallel q\), work over \(\mathbb F_p\) on \(K=\ker L_0\). For \((b,z)\in K\) define
\[
 \mathcal L(b,z)=B((CP-C^\top R)b+z R\mathbf1),\qquad
 \mathcal Q(b,z)=BR(b\circ b).
\]

**Theorem 7.** If neither \(\mathcal L\) nor \(\mathcal L+\mathcal Q\) has a nonzero zero on \(K\), then
\[
                  p^{a(q-2)}\mid u_i,\ v'_i\quad\text{for all }i. \tag{11}
\]
If just the second map has this property and \(q\ge3\), both vectors vanish modulo \(p\). For \(K=0\) the first-order bound is \(p^{a(q-1)}\). These imply order exclusions immediately whenever a nonzero excess is less than the forced divisor. If the two vectors both vanish, regularity gives \(x=y=\mathbf1/(1+qd_1)\). In that case the divisibility conclusion alone is silent.

**Proof.** Put \(X'=Hu,\ Y'=H^\top v'\) and use entrywise products. By (2) and (8), \(x_i y_i=(W-1)H_{ii}\equiv W-1\bmod q^{q+1}\). Multiply by \((1+q\min d)(1+q\min h)\) and use \((1+q\min d)x=\mathbf1-qX'\) and its reverse. This gives the #103 constant
\[
 X'+Y'-qX'Y'\equiv\text{constant}\pmod{q^q}.
\]
The ordinary equations make this constant a multiple of \(q\), say \(-qz\). Set \(b=X'_S,\ c=Y'_S,\ D=(I+qC)^{-1}P,\ E=(I+qC^\top)^{-1}R\). Then
\[
 X'_U=-qDb,\quad Y'_U=-qEc,\quad
 c\equiv-b-q(z\mathbf1+b^2)/(1-qb)\pmod{q^q},
 \qquad Db+Ec+q^2(Db)(Ec)\equiv z\mathbf1\pmod{q^{q-1}}.           \tag{12}
\]
The divisions in the vector expression are coordinatewise. This eliminates both the unknown exceptional sum digits and the ordinary unknowns.

Let \(k\) be the minimum valuation of the entries of \((b,z)\) at \(p\), using any integral-at-\(p\) representatives. If \(k<a(q-1)\), divide the last congruence by \(p^k\) and reduce modulo \(p\). The nonzero leading pair \((b_0,z_0)\) lies in \(K\). If \(k<a(q-2)\), expand (12) one order further. Before division the left side minus the right side equals
\[
 L_0(b,z)^\top-q\{(CP-C^\top R)b+R(z\mathbf1+b^2)\}
                      \pmod {p^{\min(a(q-1),\,2a+k)}} ,
\]
where \(L_0(b,z)^\top\) means \(L_0\) applied to the stacked column. Multiply by \(B\) **before** dividing by \(qp^k\). The leading pair must kill \(\mathcal L+\mathcal Q\) at \(k=0\), or \(\mathcal L\) at \(k>0\). The claimed bounds on \(k\) follow. Transfer them to \(c,X'_U,Y'_U\) by (12) and then to the excesses by multiplication by \(M,M^\top\). This also proves the first-order assertion. \(\square\)

This includes mixed contacts \(Pb=Rb\ne0\) missed by the separate vanishing assumption (M1) of #106. It is independent of the rank-three enumeration there. Here is a family showing strict added information at the level of incidence arrays. Take a zero ordinary row and, per disjoint group of four columns, five ordinary rows. In the first three give \(P\) supports \(13,23,14\) and \(R\) empty. In the fourth give \(P\) support \(1\) and \(R\) support \(2\). Leave the fifth empty and put a single ordinary arc from the fifth to the fourth in each group. All other contacts vanish. The kernel has \(z=0\) and one independent vector \((1,1,-1,-1)\) per group over every prime. Subtracting the base row from each fifth row gives \(B\). Then \(\mathcal L\) reads the independent amplitudes and \(\mathcal Q=0\), while the fourth rows have equal, potentially nonzero, contacts. These are controls for the additional digit, with no assertion that the prescribed ordinary degrees can be completed.

**Changing the reference degrees.** In fact the entire argument works with *any* occupied pair \((d_0,h_0)\) in place of the two minima, with \(U\) that degree class and \(u=d-d_0\mathbf1,\ v'=h-h_0\mathbf1\) signed. The derivation uses only the vanishing of those differences on \(U\) and the two multiplication identities. Thus even when no vertex attains both minima one can apply the tests at every occupied pair and combine the prime powers. In particular, for each \(p^a\parallel q\) one successful class suffices to make **all pairwise degree differences** divisible by \(p^{a(q-2)}\) in both orientations. If successful classes exist for every such prime and \(n-1<q^{q-2}\), every zero-diagonal **minimum** is excluded at that order by Theorem 5. No single common reference class is required.

## 4. Equal-share rigidity

Let B denote the test \(F(\theta^{\rm eq})\ge1\), with shares \(1/h_j\). At a positive tight pair, B passes exactly when
\[
                 p_i=p_k\quad\text{if }O_i\cap O_k\ne\varnothing. \tag{13}
\]
Indeed a passing packing must be the unique \(p\) by (1). Every column binds, so all its entering inequalities bind. Conversely (13) and the unit equations give the equal-share fixed point. This is #104, III.2. An **exception** below is a strong nonsingleton free graph with a positive tight pair satisfying (13) and lacking constant equal in- and outdegrees.

### 4.1. The unsaturated case is exactly the original problem

**Theorem 8.** At each fixed cutoff the following are equivalent.

1. A free failure exists.
2. An unsaturated exception exists.
3. There exist arbitrarily large unsaturated exceptions that are prime, have connected common-successor graph, have constant indegree and have nonconstant outdegree.

In particular proving even the constant-indegree assertion in B1 would prove unrestricted CH at the same cutoff.

**Proof, easy direction.** Adding a safe arc to any positive tight graph gives a failure. A passing law afterwards would pass before, hence would be the old positive dual, and the new column overloads. This proves 2 implies 1, and 3 implies 2 is immediate.

**First crossing.** Start from an induced minimum on \(r\) vertices. For \(0\le c\le1\) let \(K(c)=I+qcA\). Its game value is continuous, since entrywise changes bound changes in the payoff uniformly. It starts at \(1/r\) and ends above one. At the first crossing \(c_0\in(0,1)\) every right optimum \(w\) is positive. A singleton support would require every other vertex to enter that point, impossible by orientation and strength. On a larger support every member needs an exit into it since its own mass is below one. Raising \(c\) to 1 would give strictness on that support, impossible for a proper support.

For \(c>c_0\) the same \(w\) now gives strictness at all vertices. Every strict witness there has full support by restriction and monotonicity up to 1. The cone proof of Lemma 1 therefore gives \((K(c)-J)^{-1}\ge0\), without needing any congruence at \(c\). Normalize **both** inverse sums along the same sequence decreasing to \(c_0\). They equalize at the game value above one by the constant-score calculation of (2). Their limits equalize at one and both are positive by the support argument, using reversal of induced minimality for the left law. Use these limits as \(w,p\). The matrix \(K(c_0)\) is invertible. A kernel vector has sum zero by \(p\), and moving \(w\) to a first zero would violate full support.

**Rounding with an interior margin.** Choose \(c_*=c_0+\epsilon<1\) arbitrarily close to \(c_0\). Take positive integers \(s_i\) with sum \(S\equiv1\bmod q\) such that \(s_i/S\) are sufficiently close to \(p_i\). This is possible by rounding and distributing the remainder for successive large \(S\). With \(b_j=\sum_{i\to j}s_i\) require
\[
 (S-s_j)/(q b_j)< c_0+\epsilon/2,\qquad
                  1-q c_* b_j/S>0.                              \tag{14}
\]
At \(p\) the first ratio is \(c_0\) and the second expression tends to \(p_j>0\) as \(\epsilon\to0\). For \(k\equiv1\bmod q\) large put
\[
 m=\lceil k c_*\rceil,\qquad d=(kS-1)/q,\qquad
 d_j=d-\sum_{i\to j}m_{ij}s_i
\]
where \(m_{ij}=m\) on old arcs. Also consider the variant increasing one chosen \(m_{ab}\) by 1 and recomputing \(d_b\). For both choices (14) gives \(2\le d_j\le(ks_j-1)/q\) and \(0<m_{ij}<k\) by taking \(k\) large.

Make cell \(j\) a cyclic interval of size \(ks_j\) with steps \(1,\ldots,d_j\). Divide it arbitrarily into \(k\) equal layers. Along \(i\to j\) send every vertex of layer \(l\) to all vertices of layers \(l,\ldots,l+m_{ij}-1\bmod k\) of cell \(j\). Each vertex has indegree \(d\). The graph is strong, and free by the same projection and total-advance argument as before. A missing edge of any such partial join can safely be inserted. A vertex of \(i\) has outdegree \(d_i+\sum_{i\to j}m_{ij}s_j\). The change increases that number on \(a\) by \(s_b\) and decreases it on \(b\) by \(s_a\). At most one choice can have constant outdegree.

On cell masses distributed uniformly inside cells the right score matrix has diagonal \((1+qd_j)/(ks_j)\) and off-diagonal \(q m_{ij}/k\) on old arcs, zero elsewhere. As \(\epsilon\to0,\ s/S\to p,\ k\to\infty\) in the indicated choices, it tends to \(K(c_0)\) since \(1-q c_0p(I_j)=p_j\). Invertibility and strict positivity of the unit solution are open by Cramer's rule. Thus both designs have positive right solutions for sufficiently close choices. The uniform left law has load one, forcing right mass one by pairing. Equal shares pass. The common-successor graph is connected inside each cell by the first two steps, and a cross arc shares its head with an internal predecessor.

Finally an interval of size \(l\ge2d'+1\) with steps \(1,\ldots,d'\), \(d'\ge1\), is prime. In a proper module choose a member \(i\) with immediate predecessor outside. This forces the module into \([i,i+d'-1]\). A later member sends to \(i+d'+1\) which \(i\) misses. A module of the design intersects each cell in at most one point or the full cell, by restriction. A singleton intersection in a mixed module has an internal predecessor and successor outside, forcing opposite cross directions to any member in a different cell. This is forbidden. A proper union of cells has a crossing entrance by strength and every tail on that join hits just a nonempty proper part of its target cell. This also rules out a single whole cell. Thus the graphs are prime. Increasing \(k\) gives unbounded order. \(\square\)

There is a second exact equivalence. **Absence of connected exceptions is equivalent to coincidence of the two laws at every strong free positive tight pair.** One direction follows from (13) and uniqueness. For the other, given a discrepant pair, take a common denominator \(L\) for \(p\) with \(L\equiv1\bmod q\), so every \(r_i=Lp_i\equiv1\bmod q\) by (8). For instance a sufficiently large positive multiple of \(|\det M|\) with the desired residue works. Replace each vertex by an interval of size \(r_i\) and degree \((r_i-1)/q\), taking complete joins. Choose the multiple large enough for all internal degrees to be at least two. Every indegree becomes \((L-1)/q\), the new right atom in cell \(i\) is \(w_i/r_i\), and the left law is uniform. The right law is nonuniform, hence outdegrees vary. Connectivity of common successors follows as above. In particular a discrepant exception with disconnected tail system would already force a connected one on another graph.

### 4.2. An exact generation of the exceptions

The following parametrization uses small sets of left labels and unweighted directed incidences. It includes a signed cycle-count filter. Its role is to give necessary **and sufficient** conditions with no unknown strategies and no iteration over allocations. It does not decide whether the saturated prime templates are empty.

For a square array \(B\) with positive diagonal and other entries either zero or \(q\), and a subset \(U\), let \(D_B(U)\) be the sum over all collections of vertex-disjoint directed cycles of length at least two in \(U\), including the empty collection. Multiply the diagonal entries of unused points, multiplying also by \((-1)^{l-1}q^l\) per cycle of length \(l\). Put \(D_B=D_B(V)\) and
\[
 C_i(B)=\sum_{\pi:i\leadsto *}(-q)^{|\pi|}
                    D_B(V\setminus V(\pi)),                       \tag{15}
\]
over all vertex-simple directed paths starting at \(i\), including the trivial one, with \(|\pi|\) the number of edges. The determinant expansion gives \(D_B=\det B\). Expanding a replacement of column \(i\) by ones, the permutation cycle through \(i\) opens at its last step into just such a path. Hence the right unit solution has entries \(C_i(B)/D_B\) when \(D_B\ne0\). Call the finite count test \(D_B C_i(B)>0\) for all \(i\).

**Theorem 9 (prime quotient and decorations).** Generate exceptions as follows, up to relabeling.

1. Take a strong prime free graph \(Q\) on at least two positions. At position \(i\) choose size \(m_i\ge1\) and an internal indegree \(r_i\) between 0 and \(m_i-1\). Use **any** free graph of that size with that constant indegree passing the count test on its \(I+qA_i\). A singleton is allowed. Write \(\lambda_i=(1+qr_i)/m_i\). Keep only quotients passing the count test on \(B=\operatorname{diag}(\lambda)+q A_Q\).
2. Assign a primitive positive integer label \(a_i\) to each position, constant per vertex inside that child. Put \(L=\sum m_i a_i\). For each target \(j\) all its predecessor positions must have one label \(b_j\). When \(r_j>0\) require \(a_j=b_j=1\). The scalar incidence rule is
\[
            (1+qr_j)a_j+q b_j\sum_{i\to j}m_i=L.                 \tag{16}
\]
   The bounded enumeration below generates the labels directly from the contacts. In particular no arbitrary integer search is needed.
3. Make all joins of \(Q\) complete. Discard the doubly regular outputs. Equivalently discard precisely the outputs with all labels one and all outdegrees \((L-1)/q\).

**Proof.** A strong graph has a partition into maximal proper modules. To justify this, two intersecting modules have modular union, by comparison through their intersection. If two incomparable ones cover the graph, the three nonempty parts consisting of the two differences and the intersection have uniform cross incidences. In fact from the first difference to the intersection, from there to the second difference and from the first to the second, all bits agree by the two module conditions, and so do all reverse bits. This is incompatible with strength in an oriented graph. Thus maximal proper modules are disjoint, cover by singletons if necessary, and the quotient is prime since a quotient module lifts to a module. Strength and freeness descend by projection and lifting.

In an exception each child has an exterior successor. All its members therefore carry the same left atom by (13). Clear denominators and divide by the gcd. Every common divisor of \(L\) and one label propagates to every successor by \(L-a_j=qh_j a_i\) on each arc. Strength makes \(\gcd(L,a_i)=1\). In particular adjacent labels are coprime, so equal adjacent labels must be 1. Thus internal edges require label 1 and force every exterior predecessor to have label 1 as well. Column equalization makes the internal indegree constant. This proves (16).

Exterior contributions are constant within a child. Conditional right and left laws equalize its two games at a common score by pairing. Its left law is uniform, hence that score is \(\lambda_i\), and the right unit solution is positive. The aggregate game on child masses is \(B\). Invertibility follows also by clearing column denominators, since \(B\operatorname{diag}(m)\equiv I\bmod q\). This proves the count conditions.

Conversely the prescribed left atom \(a_i/L\) gives unit loads by (16), with equal predecessors even at internal heads. The quotient left masses \(m_i a_i/L\) thus equalize \(B\). The count test gives a positive right unit solution, of mass one by pairing. Within a child the right unit solution has mass \(1/\lambda_i\) by pairing with the uniform law, so rescale it to a probability and multiply by the right quotient mass. This equalizes on the graph. The graph is strong even if an interior is disconnected, since an exterior lap joins arbitrary endpoints. Freeness follows by projection. This proves exactness, including the last discard rule by uniqueness. \(\square\)

**Bounded label generation.** One can generate the left side before testing any internal right counts. On the expanded vertex set choose one representative tail per distinct label. Their exit sets are disjoint by (13). The right equations give \(k-\sum_{\rm reps}w_i\le q\) for \(k\) labels. If \(k=q+1\) all vertices are representatives and each has exactly one exit. A strong circuit has uniform unit solutions, so in fact \(k\le q\). The same bound holds for the number of common-successor components except for the bare \(g\)-cycle, by using representatives of components.

Use at most \(q\) colors of positions and require each target vertex to have one predecessor color, counting internal contacts too. For each color \(a\) choose a representative **vertex** of that color, of indegree \(h_a\) and predecessor color \(f(a)\). The atom at that color satisfies \(t_a=1-qh_a t_{f(a)}\). Solve around the cycles of \(f\) and backwards along its trees. A cycle has slope of modulus at least \(q\), hence has a unique solution. Keep distinct positive atoms, total one, and check all other contacts. Equivalently clear to (16). By the determinant of the selected system the primitive total \(L\) is at most \((1+q(n-1))^k\), using the product of row sums of absolute values. Thus Theorem 9 is a finite generator at each order. In the single-color prime case it amounts to generating \(d\)-subsets at the heads at \(n=qd+1\), with the path and cycle signs (15) selecting the allowed irregular rows. There is no assertion that constant indegree alone guarantees the signs.

### 4.3. Which decorations can still matter if CH holds?

If any \(\lambda_i>1\), that child is already a failure. If all are at most one and some is smaller, replacing all by 1 gives quotient right scores at least one, some strictly larger, on the same positive mass. A passing dual would bind in every column by pairing and therefore be positive by the adjugate modulo \(q\). This contradicts a strict row. Hence this case too implies a failure. This argument reduces all remaining decorations under CH to **tight** children.

Here is a more economical exact description in that regime, also valid unconditionally for the \(\lambda_i=1\) part of the list. A nontrivial child has internal edges, label 1, and size \(1\bmod q\). The quotient is itself positive tight. Write its primitive left weights as \(A_i\), so \(m_i a_i=l A_i\) for a positive integer \(l\) by primitivity. With no expansions \(l=1\). With both expanded and unexpanded positions, some singleton enters an expansion by strength, so has weight one, forcing \(l=1\). With every position expanded the final left law is uniform. If the prime quotient or any child has discrepant laws, the product laws on the strong output differ by comparison of the totals or the conditionals. A connected exception is then available by §4.1. If all have common laws, each expanded child must be doubly regular by its uniform left law. Full expansion then gives a doubly regular graph.

Thus the residual **common-law** exceptions among tight decorations have the following exact finite test on a prime common-law template. Put \(H_0=\{i:A_i>1\}\). Retain a nonempty set \(R\subseteq H_0\) as heavy singletons, expanding the rest of \(H_0\) to doubly regular tight graphs of sizes \(A_i\). Sizes not \(1\bmod q\) must be retained. For every \(i\in R\) require
\[
 O_i\cap H_0\subseteq R,\qquad
             I_j\subseteq R\cap\{k:A_k=A_i\}\quad(j\in O_i).       \tag{17}
\]
Close the mandatory set plus one heavy seed under these implications, rejecting a required light or unequal predecessor. Try each heavy seed. A surviving closure suffices, since every head with no retained predecessor then receives only unit labels and every expansion has just such predecessors. Intervals supply every requested child. Necessity follows from (13) and from the internal predecessor at every expanded head. Product laws give sufficiency and nonuniformity. This reduces the extra disconnected case to a closure test on prime common-law templates. It leaves a genuine existence problem even after the reduction of Theorem 8.

**Corollary (two prime sources, with no CH assumption).** At a fixed cutoff B1 fails if and only if at least one of the following exists.

* A strong prime free positive tight graph with discrepant laws, with no equal-share hypothesis.
* A strong prime free positive tight graph with common law whose primitive weights admit a nonempty closure (17).

For the first source use the interval substitution of §4.1. For the second use (17). Conversely, in the absence of the first source, Theorem 8 implies CH, since its constructed exceptions have uniform left law and nonuniform right law. Under CH every strong positive tight graph has coincident laws in this situation. Indeed decompose a smallest discrepant one into maximal modules. Conditional laws on each child equalize at its value by constant exterior contributions, and quotient aggregation works with these values on the diagonal, even without (13). The argument at the start of §4.3 forces all values to be one. Every child is strong, since restricting a positive right law to a proper terminal component and normalizing would give a smaller failure. A discrepancy must survive on a child or on the prime quotient, contradicting minimality or absence of the first source. Therefore the common-law test is exhaustive for any remaining exception. This separates the prime discrepancy question from the additional effect of disconnected common-successor components. Neither prime source is asserted to exist.

### 4.4. A gap between distinct left atoms

For a B1 pass at positive equality with **nonuniform left law**,
\[
                          p_{\max}\ge(q+1)p_{\min}.               \tag{18}
\]
Indeed, if a level of mass \(a\) has successors of two distinct masses, those masses differ by at least \(qa\) by the column equations. If every level has a unique successor level, strength makes the levels cyclic classes of length \(b\ge2\). The following argument excludes that possibility and explains why disconnected tail components alone are too coarse.

We give the cyclic estimate from #103 §6.1. In a bipartite directed graph on \(X,Y\) with no closed walks of lengths \(2,\ldots,2(h-1)\), give each shore a positive law \(\lambda\) of mass one. Suppose every exit set in shore \(Y\) has mass at least \(\eta_Y>0\), and likewise into \(X\). Then \(h(\eta_X+\eta_Y)\le2\). To prove this normalize \(\lambda\) on each exit set to get a transition \(P\), and use a stationary measure \(\mu\) of mass one on each shore (average successive iterates and take a limit, then double). Let \(R_j(x)\) be the vertices reached at odd lengths through \(2j-1\). For \(x,z\in X,\ j<h\),
\[
 P_z(R_{j+1}(x))\ge\sum_{y:z\in R_j(y)}P_{xy}
       +\sum_y\eta_Y P_{xy}P_{zy}/\lambda_y .
\]
If the first sum is positive, \(z\) is reachable within \(2j\) steps and the left side is one. The two sums then use disjoint indices by girth and \(\eta_Y P_{zy}\le\lambda_y\). Otherwise use \(\eta_Y P_{xy}\le\lambda_y[x\to y]\). Average over independent \(\mu\) on \(X\). Writing \(F_j^X=\sum_{x\in X}\mu_x\mu(R_j(x))\), this gives \(F_{j+1}^X\ge F_j^Y+\eta_Y\sum_{y\in Y}\mu_y^2/\lambda_y\ge F_j^Y+\eta_Y\). The same entry bound gives \(F_1^X\ge\eta_Y\). Add the two recurrences and use the upper bound two.

In cyclic classes with every row seeing mass at least \(a>0\), take any two classes, with masses \(x,y\), and the cross relations at their complementary forward distances. The last step supplies the same mass floor. Each two steps of a cross walk consume \(b\) original steps. Thus \(h=\lfloor q/b\rfloor+1\) gives \(ha(1/x+1/y)\le2\) and \(x+y\ge2ha\). Summing gives total mass at least \(bha\).

Apply this to the transpose with law \(p\) and \(a=1/g\). Truncate atoms at \(a\). A row seeing a truncated atom meets the floor. Each remaining deficit is at most \((p_i-a)_+/q\), payable by adding it at one exit. The resulting mass is at most \(1-(1-1/q)\sum(p_i-a)_+\) and at least \(bha\ge1\). So all atoms are at most \(a\). A class of strictly smaller atoms would have all reversed rows seeing strictly more than \(a\). Decrease the mass on their target class slightly, preserving every floor since only these rows enter it. This contradicts the mass bound. This proves (18). At equality in (18) any splitting level must be the minimum and hit both extrema. Its primitive label is 1 by its internal edge, so only labels \(1,q+1\) occur by reduction modulo \(q\). No exclusion of this last pattern is implicit.

## 5. Two restricted allocation certificates

We now give parameter-free tests. Both output a law on the original graph and work for every \(q\ge2\). As usual a sink can be handled first. All optimizations mentioned here are finite rational constructions. On a compact polytope maximize a linear functional by taking square full-rank systems of binding constraints and testing feasibility. An optimal point of deficient binding rank can move along a common null direction until a new constraint binds, without changing the optimal objective. Iterating proves sufficiency of the enumeration.

### 5.1. Release of selected predecessors

For \(X\subseteq V\) let \(J_j=I_j\setminus X\). Allow arbitrary shares for tails in \(X\) and require **all the other shares in each column** to be equal. The maximum fixed-point sum \(F_X\) is exactly the maximum of \(\sum b_i\) over packings with
\[
 b_j+q b(I_j\cap X)+q|J_j| b_i\le1
                               \quad(i\in J_j).                  \tag{19}
\]
Use **R** for \(X=\{i:d_i=\max d\}\). Pass at \(F_X\ge1\).

Indeed an admissible share vector implies (19) by paying the released minima first. Conversely give released tails their minima \(qb_i/(1-b_j)\) and split the remainder equally on \(J_j\), or distribute it over released tails if the nonempty column has no unreleased ones. Inequality (3) proves exactness and gives a fixed-point implementation. The constraints are nested as the released set grows, directly by inclusion of allowed shares. Starting at B, at each release recompute the maximizing packing and shares. For a strict gain, (5) realizes it by arbitrarily small improvements as well. At \(X=V\) the unrestricted game has returned. R uses only one release. At a positive tight pair it passes exactly when
\[
                 p_i=p_k\qquad (i,k\in J_j,\ j\in V).            \tag{20}
\]
This follows by uniqueness and summing the binding shares. The first family below proves strict domination over B, even for the single release.

### 5.2. Simultaneous cancellation by rows of the centered inverse

Write \(E=\{i:d_i\in\{\min d,\max d\}\}\). The second rule **C** uses both extreme degrees. For invertible \(N\) form the following cone of load slacks
\[
 s\ge0,\qquad (T^\top s)_{V\setminus E}=0,\qquad
                              (T^\top s)_E\le0.                  \tag{21}
\]
Pass if a nonzero ray exists. A constructive test in slack coordinates is to impose \(\sum s_i=1\) and enumerate binding systems. A successful ray gives the law obtained by normalizing \(-T^\top s\). Thus this uses simultaneous cancellation at the middle degrees and sign control at the extreme degrees. It excludes \(T\ge0\) directly. Either sign of a **single** entry of \(T\) is insufficient for (21).

Here is the version using minors, including singular \(N\). For every nonempty \(R_0\subseteq E\) and equally large head set \(C_0\), take \(K=M[R_0,C_0]\) when invertible. Extend \(b_{R_0}=K^{-\top}\mathbf1\) by zero. Keep the largest mass among nonnegative packings so obtained. Pass at mass at least one. This computes exactly the best packing supported on \(E\). Indeed on the positive support of an optimal vertex, tight head columns must span that support space, or a small two-sided movement there preserves feasibility, contradicting extremality. Conversely any such packing of sufficient mass gives a law. For invertible \(N\) any such law gives \(s=-N^\top p\ne0\) as in (21), proving equivalence. This also gives an explicit test by signed minors on the original incidence matrix without constructing \(T\).

At a positive tight pair C passes exactly when there are at most two outdegree values, by uniqueness and positivity. For either R or C an intrinsic recognition test for positive equality among passes is that the returned normalized law has all loads one and \(x>0\). The loads force \(p=y\), which has no zeros, and pairing forces \(\sum x=1\). Conversely any positive tight pair forces those conditions. For arbitrary equality at one the complete test is a law \(w\) supported on unit-load columns, with \(Mw\ge\mathbf1\) and equality on the support of the returned law, by (1).

There is a structural strengthening for any selected set \(E\). Given an optimal packing on it, every omitted row whose exits avoid its tight columns can be added by the elementary move of §2.1. More generally the cone projection there with the additional constraints \(u_i=0\) outside the enlarged set decides whether releasing any specified set of rows allows improvement and supplies a direction if it does. This permits iterative use of C. The separation uses the stated fixed \(E\), since unrestricted release would erase a genuine distinction.

### 5.3. Two infinite separations with the same four failed comparisons

Choose \(k\ge5q,\ r=3q+7,\ m=k+r\). On the Hamiltonian circuit
\[
 x_0,\ldots,x_{q-1},a_1,\ldots,a_m,x_0
\]
give every \(a_i\) an exit to \(x_0\). Call \(a_{r+1},\ldots,a_m\) late. Give every late tail exits to all spine vertices \(x_j\) and to \(a_1\), and add \(a_m\to a_2\). Count repeated arcs once. This is \(D_R\). In \(D_C\) also put
\[
                         a_3\to a_5,\ldots,a_{q+6}.
\]
These are modifications of the basic fan of #104. The equalization of the last late degree and the location of the extra exits matter.

**Theorem 10.** Both families are strong, prime, irregular on both sides, nonnormal and free. The following inequalities are strict, including at \(q=2\). The signs compare each best packing mass to one. For A use best mass under every single deployment transposition at unit capacity.

| Graph | R | C | uniform | #104 A | #104 B | #100 W.1 |
|---|---|---|---|---|---|---|
| \(D_R\) | \(>\) | \(<\) | \(<\) | \(<\) | \(<\) | \(<\) |
| \(D_C\) | \(<\) | \(>\) | \(<\) | \(<\) | \(<\) | \(<\) |

**Graph proof.** A cycle using an extra late exit into the spine or \(a_1,a_2\) must get back to a late tail, which takes more than \(q\) steps even after the skip from \(a_3\). Without those shortcuts a cycle must traverse the full spine and at least one fan point. Strength follows from the circuit. The degrees at \(x_0\) are \(1,m\), so the two Gram matrices differ on the diagonal. The other spine indegrees are \(k+1\), and early ordinary tails have two exits.

A module contained among the fans is split by the circuit predecessor of its earliest member unless that predecessor is the augmented \(a_3\). In that case it lies in \(a_4,\ldots,a_{q+6}\), and the successor of the last member distinguishes it from the first. Here and below a split is needed only for a nonsingleton. A module meeting the spine must contain \(x_0\) by the single-exit predecessors. If \(a_1\) is outside, its two exits force the module to be \(\{x_0,a_2\}\), split by \(a_3\). Once \(a_1\) is inside the single-exit predecessors force the whole spine. Each next fan vertex is forced in turn because its circuit predecessor sends to it and \(x_0\) misses it. This proves primeness.

**The successful releases.** In \(D_R\) precisely the late tails have maximum degree \(q+2\). Set them to zero, give every early tail mass \(u\), and solve
\[
 q X_i+X_{i+1}=1\ (0\le i<q),\qquad X_q=u,\qquad q r u+X_0=1 .   \tag{22}
\]
The cyclic affine map is a contraction of the box \([0,1/q]^{q+1}\) and all coordinates are positive. At \(x_0\) the \(r\) unreleased tails agree. The other spine heads and \(a_1\) have one unreleased predecessor each. The remaining early columns have at most one unreleased predecessor, with \((q+1)u\le1\) since \(u\le1/(qr)\). The first late head also fits. This checks (19). Adding (22) gives \(gF=g+(r-1)u>g\) for this packing.

In \(D_C\) the unique maximum tail is \(a_3\) of degree \(q+4\). Use only it and the minimum-degree spine, with respective masses \(L,X_i\). Take
\[
 qX_{q-1}=1,\qquad qX_i+X_{i+1}=1\ (i<q-1),\qquad qL+X_0=1 .
\]
These are the square minor equations on the spine and \(a_1\), uniquely solved in the positive box by backwards substitution. Other loads are at most \(\max(L,qL)\) since \(a_3\) misses \(a_1\). Summation gives \(gF=g+L\). Both passes therefore prove strict weighted bounds.

**The opposite failures.** On \(D_R\), any packing on the extreme degrees has just the spine and late tails. Write \(L\) for their total late mass. Each spine exit column receives all late tails, so \(q(X_i+L)\le1\). Hence \(F\le1-(q-1)L\). Equality requires \(L=0\) and all spine masses \(1/q\), overloading \(x_1\). Compactness gives strict failure. On \(D_C\) the one released tail enters none of the spine exit columns \(x_1,\ldots,x_{q-1},a_1\). Each of those has \(k+1\) unreleased predecessors. Thus the total spine mass is at most \(1/(k+1)\), while the entire fan contributes at most \(1/q\) at \(x_0\). This sum is below one. The same estimate without release kills B on both graphs.

**The other comparisons.** Uniform loads fail at \(x_0\), since \(1+qm>q+m\). For A suppose a law survives every transposition. Let \(T_0\) be the fan mass, \(c\le T_0/m\) the smallest fan entry and \(b\) the largest spine entry. Interchange the latter two. The \(x_0\) load gives \(q(T_0+b-c)\le1\), even ignoring its diagonal. Thus
\[
 1\le T_0+qb\le1-(q-1-q/m)T_0.
\]
As above zero fan mass is impossible. Compactness proves strictness.

In [#100 W.1](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md) raise live rows together until a column binds, freeze all its live contributors, and repeat. The first level is \(h=1/(1+qm)\) since \(x_0\) has uniquely largest indegree. The whole fan and \(x_0\) freeze. Each other spine row shares its exit column with the \(k\) frozen late tails, so the final sum is at most
\[
 (m+1)h+(q-1)(1/q-kh)=1-\frac{(q-1)(qk-1)}{q(1+qm)}<1 .
\]
This proves the table. \(\square\)

**Mixed signs on both sides of the separation.** Choose \(k\) additionally so \(n\not\equiv1\bmod q\), possible infinitely often. Both centered inverses exist by the determinant residue and both have a negative entry by strict passage. Both also have a positive entry. Otherwise normalize \(-Te_j\) at any fan index \(j\) to a law \(z\). Then \(Nz\le0\) with equality on the spine. Write \(z_0,z_1,z_2\) for its masses on the first three circuit vertices, including \(a_1\) when \(q=2\). We have \(z_0+qz_1=z_1+qz_2=1\). Hence \(q(z_0+z_1+z_2)>1\), since either \(z_0>0\) or \(z_2>0\). Every late row sees all three vertices, a contradiction. Thus the cancellation condition (21) distinguishes graphs where simply seeing both signs cannot.

Both examples have minimum outdegree one. They demonstrate strict logical separation of the specified algorithms, without modeling the density of a possible least failure.

## 6. Blindness, the remaining minimum and falsifiable tests

### 6.1. What information suffices?

For \(x,y>0,\ W<1\), the exact answer to the inverse question is one maximum of **marked** ratios,
\[
        \max_{i,j}\frac{(-H_{ij})_+}{x_i y_j}\le\frac1{1-W}.       \tag{23}
\]
Every off-diagonal inequality must be strict on a pass. This is (2). Even the residues of labelled \(H\bmod q^2\) determine \(A\) by (8), so a claim of blindness for that whole data set would be wrong. There are three different losses of information.

**The sign of the mass gap on free graphs.** Take \(C_{q+2}\) and add \(0\to2\). Every cycle has length at least \(g\). The uniform law on all vertices except 1 passes, since the skip replaces the missing contribution into 2 and column 1 is slack. Yet \(W<1\). Indeed on the original circuit \(H^0_{20}=(-q)^q/(1-(-q)^{q+2})\) by the finite geometric identity. Updating the one row gives
\[
 W=\frac{q+2}{g}-\frac{q}{g^2(1+qH^0_{20})}<1 ,
\]
since \(1/g<-qH^0_{20}<1\). Thus one cannot omit the positive-cone checks even in a strong free example. The sign of \(1-W\) together with **both** positive unit solutions, on the other hand, settles strict failure by (1).

**Signs versus magnitudes outside the free class.** A pair separating actual inverse positivity inside the free class would already contain a CH counterexample. The following signed controls are expressly outside that class. At \(q=5\) take \(C_5\), then add \(2\to0\). Both unit solutions on each graph are positive and both masses are below one. The entire sign matrix of \(H\) agrees. For an explicit check the first adjugate is circulant with first row \((1,-5,25,-125,625)\), denominator 3126. After insertion the adjugate of \(M\) is
\[
 \begin{pmatrix}
 1&-5&25&-125&625\\650&1&-5&25&-125\\-130&650&1&-5&25\\
 25&-125&625&126&-630\\-5&25&-125&625&126
 \end{pmatrix}
\]
with denominator 3251, as multiplication checks. Their masses are \(5/6,2275/3251\). Formula (2) gives respective minima of \(T\) equal to \(66/521,-189/976\). Even the exact value of \(W\) alone can agree across opposite outcomes. At the same cutoff take \(C_3\) and the interval with steps \(1,2,3\) on eight vertices. Both have \(W=1/2\). The first inverse \(T\) is circulant with first row \((4,1,16)/63\). The second has first row \((-181,-429,771,-29,-789,1011,-189,611)/6208\), again by cyclic multiplication.

**A tight cycle versus the tight columns.** On \(2q+1\) points compare the circuit with the interval of steps \(1,2\). Both are free by total advance. On the circuit use its forced shares. On the interval allocate \(1/3\) to the unit-step predecessor and \(2/3\) to the other. Both tight-arc graphs are precisely the circuit. The first point is optimal by uniformity. The second has every atom \(1/(3q+1)\), hence is subunit and has no tight column. In contrast \((C,Z,G)\) suffices for the entire local decision by Theorem 2. This also specifies the limitation of the example. On a **known** underlying graph the full tight-arc graph recovers \(C\), and given shares on those arcs a zero atom is detected by a zero minimizing share. The single chosen minimizing policy can omit binding alternatives.

### 6.2. Exact stopping rule

The following decision map keeps the quantifiers separate.

| Object being examined | What ends that branch | What a survivor means |
|---|---|---|
| A particular allocation | Failed cone membership in Theorem 2 | Membership gives the global packing optimum. A subunit optimum is a genuine failure. |
| A particular graph | Either certificate R or C, or any unit packing | Failure of the two restricted rules leaves the full game undecided. |
| A proposed inverse candidate | Singular \(N\), failed signs in (2), a violation of Theorem 4 or a contradictory modular support | A full pass of (23) with the stated signs gives a strict witness. |
| An induced minimum | Any failing deletion, a violated ratio in (7), or failed convex domination at a positive diagonal | The convex tests decide the one-vertex deletions. Equation (24) treats arbitrary proper subsets. |
| A least-order failure | A zero outside \(Z_0\), incompatible safe additions or a smaller free failure anywhere | The safe-enlargement tests need this global order hypothesis. |
| A minimum with fewest arcs | Failed arc prices or any failure of the common spectral interval | At simultaneous zero the prime and degree-class tests apply jointly, without a fixed size of \(S\). |

The fourth row requires care. Restriction to a support is valid. Extension by zeros can lose strictness in the added rows. To decide induced minimality directly, check every proper subset, or equivalently use the following finite signed test. For each nonempty proper retained set \(U\), put \(S=V\setminus U\). A smaller failure on \(U\) is equivalent to the existence of \(s_U\ge\mathbf1,\ s_S\) unrestricted, with
\[
                   (Ts)_S=0,\qquad (Ts)_U\ge0.                  \tag{24}
\]
Indeed extend a witness by zero, apply \(N\) and scale its positive coordinates on \(U\) up to the floor. Conversely restrict \(Ts\). This formulation also covers every singular complementary block. The single-deletion convex condition is the one-missing-coordinate version. None of the negative tests on one graph automatically proves weighted passage on that graph.

Three further tests have clear positive and negative outcomes.

1. **Prime discrepancy.** Is every strong prime free graph with a positive tight pair forced to have coincident laws? An affirmative answer implies CH by Theorem 8. Any counterexample produces a connected B1 exception by uniformization. A saturated discrepant example alone would not certify strict failure. For the extra common-law branch test the forced closures (17), with no search over child graphs.
2. **The ordinary equations.** On a proposed simultaneous zero choose the reference degree class separately for each prime. After the skew kernel, compute the two induced maps of Theorem 7. A surviving vector at level zero must solve \(\mathcal L+\mathcal Q=0\). A surviving first digit higher up must solve \(\mathcal L=0\). A concrete next conjecture is that an irregular zero-diagonal minimum with \(n-1<q^{q-2}\) always has a successful reference class for each prime. The tests are incidence computations at the actual order. Arrays with large kernel alone neither prove nor refute the conjecture about minima.
3. **Ascent.** On a positive fixed point every slack column already yields ascent. On the boundary first test the induced tight set, then the cone of Theorem 2. The exact remaining universal assertion is that no free graph can have a cone representation there at subunit mass. On an induced minimum it suffices to exclude \(C=V,\ Z=\varnothing,\ x,y>0,\ W<1\) together with (23). This is equivalent to the original obstruction. A general ascent proof from short-return exclusion alone is missing.

## 7. Exact replay and closure scorecard

The [standalone verifier](verify_astra_datg109.py) imports only fractions and integer gcd/lcm from the standard library. It reads no data, runs no solver and makes no network calls. It uses rational elimination, fraction-free determinants, explicit path expansions, finite set operations and integer congruences. The independent finite checks have the following scopes.

| Check | Result |
|---|---|
| Labelled orientations with each unordered pair absent or directed either way, orders 3–5 | 59,805 graphs, 8,066 strong. For \(2\le q<n\), 8,420 strong free graph–cutoff pairs. The 56 positive B passes were all doubly regular. Counts at \((n,q)=(3,2),(4,3),(5,2),(5,4)\) were \(2,6,24,24\). |
| Structured equality controls | 66 free graphs at cutoffs 2–12, including unequal substitutions. Six rational quotient checks. Six **forbidden** rounded circuits check the algebra of the lift at cutoffs 4–9, with a direct module test on the first. |
| All sinkless free graph–cutoff pairs of orders 3–4, equal shares and a boundary choice | 130 pairs, 260 policies including 116 with a zero atom. Independent optimal minors agree with 82 stationary cases and 178 strict projected gains. All 94 subunit starts also admit a move supported by a law on the nonempty proper tight set. |
| Both separation families, \(2\le q\le14,\ k=5q,7q+3\) | 52 graphs, 4,602 vertices in total. Direct graph, module, packing, capacity and freezing checks. Ten smaller nonsingular cases also replay signed cancellation with the full inverse. The universal obstruction to all swaps is proved in §5.3. |
| Inverse controls | 890 complementary block identities, 173 singular complements. 44 overload vertices on forbidden circuits. The pencil samples there have endpoint 1 and test the identities, not the free minimum's strict bound. |
| Arithmetic | 10 prime-power splits and 144 maximal minors on free circuits with an extra source and mixed inverse signs. 36 basis vectors in arrays of nullities 1–8 and 99 second-order expansions. |
| Blindness | Two forbidden pairs for the matrix controls and seven free policy pairs. |

From the repository root run

~~~bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg109_inverse_positive_obstruction_and_allocation_ascent_strike21_allq/verify_astra_datg109.py
~~~

The final timed run exited **0** with **zero warnings**, **8.38 s** elapsed and **20,444 KiB** peak RSS. Timing and memory are external measurements. No bytecode cache was left in the deliverable directory.

| Objective | Status |
|---|---|
| Inverse positivity and the deletion dichotomy | Exact tests and new necessary conditions in §§2–3. No universal exclusion. |
| B1 | Exact generation, two prime sources, and equivalence of the unsaturated case to CH. The universal assertion and the existence of any free exception remain open. |
| Constructive ascent | Exact stationarity and explicit improvements off the cone, plus tight-set descent. Universal subunit ascent remains open. |
| Two weighted certificates | Proved with exact positive-equality conditions and opposite infinite separations at every cutoff. |
| Weighted and literal CH | Their equivalence to the inverse obstruction is retained. **Neither unrestricted conclusion is proved here.** |


# Eulerian QFree(4) — exact reductions and obstructions to closure

**[OPEN]** I did not prove weighted-Eulerian CH(4), either Hall conjecture, EQC(2), general 3A-C1c, or generic injectivity with arbitrary transitive triangles. I found no counterexample to those statements. The results below are paper proofs. The [verifier](verify_astra_c5_eulerian.py) checks finite instances independently.

| Status | Result |
|---|---|
| [PROVED] §1 | Full weighted-Eulerian CH(4) is equivalent to an asymptotic bound on **prime**, strongly connected Eulerian graphs. Only logarithmically many vertices may miss the target degree. Only logarithmically many unordered pairs may be missing from the two-ball, and a bounded vertex set must meet them all. Even a little-oh of log-squared additive error there suffices. |
| [PROVED] §2 | A second exact reduction removes balance entirely and replaces the girth test with compatibility of selected arcs on cyclic triangles of a tournament. |
| [OBSTRUCTION] §2 | Individually maximizing the compatible incoming and outgoing rectangles at each vertex loses a quadratic amount. The obstruction persists when the host relation already orients every pair. |
| [OBSTRUCTION] §3 | Even globally optimized scalar row priorities with arbitrary column-specific monotone responses fail. There is a quantitative gap on regular Eulerian QFree(4) graphs of unbounded degree. For half-Hall on irregular graphs the optimal worst inversion in the examples tends to \(1/2\). |
| [OBSTRUCTION] §§4–5 | For every \(L\ge2,\ r\ge1\), an Eulerian QFree(4) graph has **exactly** \(r^2\) positive local Smith exponents, all \(L+1\), in every characteristic, for both shared and independent arc parameters. Its minimum ordinary Hall cost in the corresponding direction is \((L+1)r^2\). Half-Hall costs \((2L+5)r^2\). The depth and the row-order obstruction coexist arbitrarily close to the CH(4) density. |

**[OBSTRUCTION] §6 — What breaks the Vandermonde lift.** On a regular family, preserving more than a sharp number of common left moments on one class forces a kernel, even with arbitrary opposite parameters. For every fixed fraction above \(4/5\) of the degree there are examples where that many moments fail. At the exact local threshold an explicit detuned specialization succeeds on the same graphs.

## [PROVED] Notation and scope

Write \(O_i,I_i\) for the out- and in-neighborhoods of a vertex, \(A\) for the arc relation or its zero-one matrix, \(m=|A|\), and \(H=A\cup A^2\) for Boolean reachability in one or two steps. Graphs are finite, loopless and oriented. QFree(\(q\)) excludes directed cycles of length at most \(q\), hence nonempty closed walks of those lengths by taking a shortest closed subwalk. Eulerian means \(d_i^+=d_i^-\) at each vertex. A transitive triangle (TT) has arcs \(i\to j\to k,\ i\to k\).

For QFree(4), \(H\cap H^\top=\varnothing\). Call an unordered pair a **hole** if neither direction belongs to \(H\). Write
\[
 E(D)=4m-n(n-1),\qquad g(D)=\binom n2-|H|.
\]
Then \(E(D)=2(2m-|H|-g(D))\). The target \(W\) says that for every such graph and probability vector \(x\ge0\) with \(Ax=A^\top x\),
\[
                    \|x\|_2^2+4x^\top A x\le1.
\]
Averaging \(x_i+4x(O_i)\) against \(x_i\) then gives a row of positive weight with value at most one. The definitions and implication from EQC(2) are in [HalfRadius.lean](../../../LeanCH/DATG/HalfRadius.lean#L228). This report uses neither a general SNC theorem nor a claim about the literature status of SNC.

## 1. [PROVED] Reduction to prime graphs with few exceptional vertices and pairs

**Theorem 1.** The following three assertions are equivalent.

1. \(W\).
2. For Eulerian QFree(4) graphs, \(4m\le n^2+o(n^2)\) uniformly as \(n\to\infty\).
3. For every fixed integer \(c\ge0\), the following restricted class satisfies
   \[
                     E(D)_+=o((\log_2 n)^2).
   \]
   Require a strongly connected prime Eulerian QFree(4) graph with \(n\equiv1\bmod4\), set \(d_0=(n-1)/4\), and impose all four bounds
   \[
   \begin{split}
     \#\{v:d_v\ne d_0\}&\le 4\log_2 n,\qquad
     \max_v|d_v-d_0|\le 4\log_2 n,\\
     g(D)&\le\log_2 n,\qquad
     \text{some set of at most }c\text{ vertices meets every hole}.
   \end{split}
   \]
   Here a module is a set to which each exterior vertex has one uniform relation (all out, all in, or all nonadjacent). Prime excludes modules of sizes \(2,\ldots,n-1\).

The little-oh in (3) is for each fixed \(c\) separately. For example, it suffices to prove \(2m-|H|\le o((\log n)^2)\) just on this class. It also suffices to bound the ordinary or half-Hall deficit, or the generic Sylvester nullity, by that error there. Indeed the full collection of copies has deficit \(2m-|H|\) and the operator has only \(|H|\) output cells. The unrestricted hypotheses in [BHallAndDetuning.lean](../../../LeanCH/DATG/BHallAndDetuning.lean#L148) use zero error.

### 1.1 [PROVED] Recovering the diagonal exactly in the limit

Clearly (1) implies (2) and (3) by uniform weights. Suppose (1) fails. Retain the positive support. The linear equalities defining normalized Eulerian masses have rational coefficients, so Gaussian elimination and rational approximation of free variables give a positive rational strict violation \(x_i=a_i/M\), \(M=\sum a_i\). This is also the density step of [HalfRadius](../../../LeanCH/DATG/HalfRadius.lean#L497).

For integers \(b>4d\), let \(J(b,d)\) have steps \(1,\ldots,d\) modulo \(b\). It is Eulerian and QFree(4), since a sum of one to four steps cannot wrap. Replace vertex \(i\) by \(J(4ka_i,ka_i-1)\) and each arc by a complete join. A short closed walk using any joins projects, after removing internal steps, to a forbidden walk. External degrees balance by the mass equations. For \(N=4kM\) the resulting graph satisfies
\[
             \frac{4m'}{N^2}=4x^\top A x+\sum_i x_i^2-\frac4N.
\]
Indeed each internal contribution to \(4m'\) is \((4ka_i)^2-4(4ka_i)\). This refutes (2) and gives a finite unweighted Eulerian graph of positive \(E\). Its strong components have no arcs between them, by applying cut balance to sources of the condensation successively. Some component \(D\) has \(E(D)>0\), since the cross terms in \(n(n-1)\) are nonnegative. Fix this \(D\), of order \(s\), for the rest of the proof.

### 1.2 [PROVED] Covering all old pairs with a bounded number of new vertices

Orient each of the \(f=g(D)\) holes arbitrarily, once. For each chosen \(i\rightsquigarrow j\) fix a simple directed path in \(D\) from \(i\) to \(j\). Let \(l_e\) count the paths using \(e\), and put \(R=\sum_e l_e\). Take \(k=4a+1\) with \(a>\max_e l_e\), tending to infinity. Use \(k\) clones at every old vertex, with complete arc joins and internal \(J(k,a)\).

* For each old arc \(e\) remove \(l_e\) disjoint perfect matchings of its join, available as different cyclic shifts.
* For each oriented hole add a private vertex \(z\) with all arcs from block \(i\) to \(z\) and from \(z\) to block \(j\).
* Add at most three isolated vertices to bring the order \(b=sk+c\) to \(1\bmod4\). Here \(c\le f+3\) is the number of added vertices, constant along this progression.

Each path removes one outgoing edge per source clone, one incoming per target clone and one of each at intermediate clones. Its new vertex restores exactly the endpoint losses and is balanced. A short closed walk using just one passage through a new vertex would need a return in at most two old steps, impossible for a hole. Two such passages in at most four steps would require oppositely oriented holes of the same pair. This proves QFree(4).

Every old unordered clone pair is now covered. Internally the steps through \(2a\) cover one direction of each pair. A deleted join edge is replaced in two steps via one of the \(a\) internal successors of its tail, since fewer than \(a\) sources miss its head. An old two-step path still has a middle clone because fewer than \(2a<k\) choices were lost. The private vertices cover the remaining pairs. Thus all holes meet the \(c\) new vertices and number at most \(cb\). Calling the graph \(B\), exact counting gives
\[
             E(B)= k^2 E(D)+4k(2f-R)-c(2sk+c-1).                 \tag{1}
\]
Before the changes the internal blocks contribute equality at order \(k\), and the external terms scale by \(k^2\). Consequently \(E(B)=\Theta(b^2)>0\) for large \(k\).

### 1.3 [PROVED] Making the graph prime without multiplying its holes

For any Eulerian QFree(4) input \(U\) of order \(b=4a+1\ge5\), use five equal blocks cyclically, one \(U\) and four \(J(b,a)\). Join each completely to the next. In each block mark \(t\) vertices, \(1\le t<b\), with distinct labels \(1,\dots,t\). From each join remove the matching of like labels. Denote the result by \(F_t(U)\).

Balance is preserved and every cross cycle needs at least five steps. Each pair two blocks apart has at least \(b-2\) middle choices. A missing join edge is filled through an internal successor of its tail or predecessor of its head, since at least one incident block is a regular filler with \(a\ge1\), and the missing join edges form a matching. No external two-step path returns to a block. Thus the holes are precisely those of \(U\). The complete two-step reach to the block two ahead also gives strong connectivity, since addition by two cycles through all five blocks. Direct counting gives
\[
 E(F_t(U))=E(U)-20t,\qquad d'_v-(5b-1)/4=d_v-(b-1)/4-\mathbf1_{\rm marked}(v),
                                                               \tag{2}
\]
where \(d_v\) is internal degree.

For primeness, \(J(4a+1,a)\) is prime. Any pair in a module can be translated to \(0,s'\) with \(1\le s'\le2a\), exchanging the pair if needed. For \(s'\ge2\), vertex 1 distinguishes them since \(0\to1\) and \(s'\not\to1\). Thus the module contains consecutive vertices. From \(0,1\) it must contain \(a+1\), then 2 (already present for \(a=1\), otherwise \(1\to2\to a+1\)). Iterate by translation. This includes the five-cycle.

A module meeting multiple blocks projects to a module of the five-cycle, since an unmarked vertex in each unrepresented block tests all represented blocks. It therefore meets every block. Every unmarked vertex must belong, since it distinguishes the next and the opposite blocks. Every marked vertex then belongs by the same comparison using unmarked targets. A module inside one block with at least two vertices cannot contain a mark, since its missing target distinguishes it from any other member. Hence \(F_{b-1}(U)\) is prime for arbitrary \(U\), and \(F_1(U)\) is prime when \(U\) is prime.

Apply \(F_{b-1}\) to \(B\), then \(q=(c+10)b\) successive \(F_1\)'s. The final order \(n=5^{q+1}b\) satisfies \(2q\le\log_2 n=O_c(b)\). The number of exceptional degrees is at most \(b+5(b-1)+5q\), their absolute deviations at most \(b+1+q\), and the at most \(cb\) holes retain their original cover. These meet all bounds in (3). By (1) and (2),
\[
                   E_{\rm final}=E(B)-20(b-1)-20q=\Theta_c(b^2)
\]
with positive leading coefficient for the fixed starting graph. This contradicts (3). The constants in the lower bound may depend on that graph. This completes Theorem 1.

**[OPEN]** No sub-log-squared estimate for the reduced class is asserted. The elementary exceptional-degree bounds themselves give only \(O((\log n)^2)\).

## 2. [PROVED] Removing balance and isolating the QFree(4) compatibility constraint

**Theorem 2.** \(W\) is equivalent to the following assertion. Take any tournament \(T\) and mark a subset \(A\) of its arcs, using at most one arc of each directed triangle. Compute in- and outdegrees using just the marks. Then
\[
                 2\sum_i\min(d_i^+,d_i^-)\le\binom n2.          \tag{3}
\]

First, the marking condition is exactly what permits \(A\cup A^2\subseteq T\). A marked two-path must point forward in \(T\) or it marks two sides of a directed triangle. Conversely that inclusion excludes such triangles with two marks. The inclusion excludes short cycles through length four. Every QFree(4) graph admits such a \(T\) by completing its oriented \(H\) arbitrarily.

For the balance step, write \(u_i=d_i^+-d_i^-\), \(M=1+\sum_i (u_i)_+\). Pair the positive units with the negative ones as \((i_s,j_s)\), \(1\le s<M\). Use \(h=4M+1\) copies of \(A\) as layers, with all joins of shifts \(1,\dots,M\) complete except that at shift \(s<M\) the single edge from type \(i_s\) to type \(j_s\) is missing in every layer. No positive shift can wrap in four steps. Each type has both degrees \(Mn+\min(d_i^+,d_i^-)\). Thus
\[
 E_{\rm lift}=h\left(4\sum_i\min(d_i^+,d_i^-)-n(n-1)\right).
\]
This is the cyclic balancing operation of [the earlier kernel transfer, §2.2](../astra_ch_closure_sylvester/report.md), used here with the order bound. Uniform weights in \(W\) give (3). In reverse, (3) on Eulerian graphs gives \(E\le0\), sufficient by §1.1.

### 2.1 [OBSTRUCTION] Independent local rectangles lose a quadratic amount

At vertex \(v\), selected predecessors \(X_v\) and successors \(Y_v\) obey \(X_v\to v\to Y_v\) and \(X_v\to Y_v\) in \(T\). For a local upper bound one could allow these choices independently at each vertex, with \(|X_v|=|Y_v|=k_v\). The following tournament has \(2\sum k_v=22>21\) under that relaxation. Entries in each list are vertex labels.

| \(v\) | \(O_T(v)\) | \(X_v\) | \(Y_v\) |
|---|---|---|---|
|0|6|1|6|
|1|0,6|3,5|0,6|
|2|0,1,3,4,5|6|4|
|3|0,1,5,6|2,4|0,1|
|4|0,1,3|2,5|0,1|
|5|0,1,4,6|2,3|0,1|
|6|2,4|5|4|

All required arcs can be read from the second column. In particular \(3\to5\to4\to3\) is a directed triangle whose three arcs appear in different incoming choices. They could not all be marked. The verifier maximizes the local sizes and enumerates all **58,624** compatible masks on this host. Their maximum semidegree sum is **7**.

For arbitrarily large degrees replace each point by a transitive tournament of odd order \(r\), keeping complete outer joins. At each clone retain every clone of the specified outer arms, and add equally many earlier and later internal vertices, as many as possible. Each required rectangle still points forward. The internal contributions per block sum to \((r-1)^2/4\). Hence
\[
 2\sum k'_v-\binom{7r}{2}
      =22r^2+7(r-1)^2/2-\binom{7r}{2}
      =r^2-\tfrac72 r+\tfrac72 .
\]
This obstruction concerns independent local choices. It gives no violation of (3). The step requiring a common set of marks is exactly where the consistency of the two-ball matters.

## 3. [OBSTRUCTION] Globally chosen row priorities can fail by a fixed amount

For \(i\to j\), its \(P\)-copy uses row \(i\) in columns \(\{j\}\cup O_j\). Its \(Q\)-copy uses column \(j\) in rows \(\{i\}\cup I_i\). Each copy needs one unit. Ordinary Hall gives each cell of \(H\) a shared unit. Half-Hall fixes a separate half per side on \(H\setminus A\). Equivalently, write \(c(u,v)\) for the row capacity and \(1-c(u,v)\) for the column capacity. Half-Hall prescribes \(c=1/2\) on non-arcs. Each row subset and column subset must have enough capacity in its union of stars. This is the split and hull formulation in [Cycle 3 Slot 1, §§0 and 6](../cycle3_slot1_combinatorial_bhall/report.md). An allocation gives a split by assigning unused capacity arbitrarily where permitted. For a split, the ordinary bipartite flow criterion on each row and column gives allocations. For real capacities, this follows by maximizing on the compact feasible flow polytope. At a maximum there is no augmenting path, and the residual reachable set gives a cut of the attained value.

Allow an arbitrary total order \(\preceq\) of rows, chosen after inspecting the entire graph or a flow. Allow a different weakly increasing function of this order at every column. More quantitatively put
\[
 \epsilon=\max\big(\{0\}\cup
  \{c(u,v)-c(w,v):u\preceq w,\ (u,v),(w,v)\in H\}\big).
\]
In half-Hall we can even restrict the comparisons to pairs of **arc** cells. An exact scalar row rule with column-dependent monotone response would give \(\epsilon=0\), including arbitrary ties refined to an order.

### 3.1 [PROVED] Exact separation under complete outer joins

Let \(h=4a+1\), \(a\ge1\). In \(J(h,a)\) substitute arbitrary QFree(4) blocks of the same order \(b\). Use complete outer joins. Call cells within a block internal. The external arcs are the first \(a\) shifts and the external two-ball consists of the first \(2a\) shifts. External copies have only external destinations. Their total demand \(2hab^2\) equals the whole external capacity. Thus in any solution they fill it exactly. Every internal copy must be served internally.

Conversely the exterior always has a solution. Assign half of each copy to its own arc. Send the remaining half of the \(P\)-copy to the same row with its head shifted forward by \(a\) blocks at unchanged within-block index. Send the remaining half of the \(Q\)-copy to the same column with its tail shifted back by \(a\) blocks. Each external non-arc receives half from each side. Consequently feasibility for either version is equivalent to feasibility in every block. In fact the maximum unsatisfied demand is the sum of the internal deficits. For the lower bound any external capacity spent internally leaves at least that much external demand unmet. The reverse bound uses the displayed exterior solution.

At any feasible split the exterior row capacities sum to \(ab\) in each row and \(ab\) in each column. The former is forced by the \(ab\) external row copies and the latter by the \(ab\) external column copies, with no slack overall. In half-Hall, restricting to external **arcs** gives \(ab/2\) in each row and column.

**Consequence.** If every block contains an internal row \(u\) with \(|H(u)|<2d_u^+\) computed internally, no exact scalar row rule works. In each source block the exterior destination set is the same for all rows. Under a common order their capacity vectors are comparable and have equal sums, so they are identical. For half-Hall this also works on arcs alone. Pick the block whose last row is earliest among the block maxima. For an internal cell \((u,v)\) there, every preceding source block reaching \(v\) externally has a last row at least as late as \(u\). Its capacity at \(v\) is at least \(c(u,v)\), and all rows in its block agree. The external column average \(1/2\) forces \(c(u,v)\le1/2\). For the half version use the arc blocks and the fixed halves. This contradicts the indicated row demand in the internal allocation.

### 3.2 [OBSTRUCTION] Quantitative gap, including regular graphs

Take \(a=1\) in §3.1. In each of the five blocks put a directed six-cycle of classes alternating sizes \(s<t\), with complete consecutive joins. Use either of the following interiors.

* In the irregular case all classes are independent.
* In the regular case \(s=4r,\ t=5r\), and each large class contains \(J(5r,r)\). The small classes are independent.

The common block order is \(b=3(s+t)\). Internal balance holds by alternation. In the regular case all internal degrees equal \(t\), and the final degree is \(b+t=32r\). A closed walk using a positive class shift must go all the way around that cycle. This and the internal step bounds prove QFree(4) at both levels. Complete outer joins and internal arcs give transitive triangles.

**Theorem 3.** For every feasible split and every order,
\[
 \epsilon \ \ge\
 \begin{cases}
 (t-s)/(2(s+t)) & \text{half-Hall, comparing arcs alone},\\
 (t-s)/(4(s+t)) & \text{ordinary Hall, comparing all cells}.
 \end{cases}                                                     \tag{4}
\]
Thus even in the regular case the lower bounds are \(1/18\) and \(1/36\).

**Proof.** Choose the block with earliest last row. In each of its three small classes choose one row \(u\). Its internal hull is the next large class and the small class after that, of total size \(s+t\), for demand \(t\). These three hulls are disjoint. In the half case keep just the large class, subtracting \(s/2\) from the required capacity. In either case, writing \(T\) for the union of retained targets and \(u(v)\) for their chosen row, we have
\[
                \sum_{v\in T}\big(c(u(v),v)-1/2\big)\ge3(t-s)/2.
\]
There are \(p=1\) preceding external arc blocks in the half case and \(p=2\) preceding external two-ball blocks in the ordinary case. For such a block \(j\), write \(z_j\) for its last row and \(\bar c_j(v)\) for the block mean. Throughout its \(pb\) exterior destinations,
\(c(z_j,v)-\bar c_j(v)\ge-\epsilon\), and those differences sum to zero by §3.1. Consequently their sum on \(T\) is at most \((pb-|T|)\epsilon\). Since \(u(v)\preceq z_j\),
\[
             \sum_{v\in T}\big(c(u(v),v)-\bar c_j(v)\big)\le pb\epsilon.
\]
Average over the \(p\) blocks. The column mean is \(1/2\), giving (4).

**[PROVED] Feasibility and sharp limiting half gap.** Put \(\lambda=s/(2t)\). Internally set \(c=1-\lambda\) from small to large, \(c=\lambda\) from large to small, and \(c=1/2\) elsewhere. Use the exterior solution of §3.1. A nonempty subset of \(k\) large heads in a small row has its own \(k\) cells plus all \(s\) next small vertices, worth at least \(k(1-\lambda)+s/2\ge k\). In a large row, \(k>0\) selected small heads give their \(k\) cells plus the next large class, worth \(k\lambda+t/2\ge k\) by \((t-s)^2\ge0\). For any \(l>0\) selected internal heads the largest selected offset \(j\ge l\) reaches \(j\) positions beyond offset \(r\). Together with the \(l\) internal heads these give at least \(2l\) fresh half cells. This argument also works with no small heads. Reversal interchanges row and column rules. Thus both Hall properties hold.

In the irregular case order all large-class rows first, then all small-class rows. Their respective internal arc prices are \(\lambda\) and \(1-\lambda\), and all external prices are \(1/2\). The maximum inversion is at most \(1/2-\lambda\). Together with (4) this squeezes the best possible half-Hall inversion to \(1/2\) as \(s/t\to0\). The result rules out one common row order, even with non-strict responses and arbitrary global preprocessing. Multiple incomparable row profiles or a separate variable for every cell remain available.

## 4. [OBSTRUCTION] Arbitrarily deep detuning with a fixed two-ball surplus

**Theorem 4.** Fix \(L\ge2,\ r\ge1\), set \(N=2L\), and use the following graph \(D_{L,r}\). Start with vertices \(p,y,v_0,\ldots,v_N\) and arcs
\[
 p\to y,v_0,v_1,\qquad y\to v_0,\qquad
 v_i\to v_{i+1},v_{i+2}\quad\text{whenever the target exists}.
\]
Add three disjoint returns \(z_i\to a_i\to b_i\to c_i\to p\), \(i=0,1,2\), with \(z_0=z_1=v_N,\ z_2=v_{N-1}\). Replace each vertex by \(r\) independent twins, each arc by the complete join. Below a vertex name denotes its whole block, and integer subscripts in block lists abbreviate the corresponding \(v\)'s.

The graph is Eulerian. The respective degrees at \(p,y,v_j\) and return interiors are \(3r,r,2r,r\). Every cycle uses a four-edge return and at least one other edge. There are transitive triangles throughout the forward chain. Its parameters are
\[
 n=(N+12)r,\qquad m=(2N+15)r^2,\qquad |H|=(4N+38)r^2=2m+8r^2.
\]
For the last count, the column block sizes of \(H\) in block units are \(6,4,5,6\) at \(p,y,0,1\), four at each \(2,\ldots,N\), and \(3,2,2\) on each return.

Let \(B\) be the generic arc matrix over any base field, and \(C=B\) or an independently generic arc matrix. Work over their rational function field \(K\). On arc-supported matrices consider
\[
              \Phi(t)(P,Q)=P(I+tC)+(I+B)Q .
\]
Over \(K[t]_{(t)}\), \(\Phi(t)\) has full column rank and its **only nonunit elementary factors** are \(r^2\) copies of \(t^{L+1}\), up to units. In particular
\[
 \dim_K\ker\big(\Phi\bmod t^{d+1}\big)=r^2\min(d+1,L+1).
                                                                    \tag{5}
\]
All \(r^2\) initial directions survive through order \(L\). None survives through order \(L+1\). This gives unbounded depth even at \(r=1\), where the surplus is exactly eight. Increasing \(r\) makes both the feasible initial ranks and the minimum degree unbounded. Both choices of \(C\) keep the right scalar \(t\) independent.

### 4.1 [PROVED] Constant equations

Put \(X=I+B\). Expand in powers of \(t\), with \(P_{-1}=0\). At order \(k\),
\[
                    P_k+XQ_k=-P_{k-1}C.                         \tag{6}
\]
At column block \(j\), let \(I_j\) denote its predecessor blocks. The exterior equations, on rows outside \(I_j\), use the matrix \(B[V\setminus I_j,I_j]\) on the allowed \(Q_k\) rows. Once these equations hold, the rows in \(I_j\) determine \(P_k\) uniquely. A generic arc block is invertible since its entries are distinct independent variables and the diagonal determinant monomial cannot cancel.

The table lists all nonzero exterior rows and, for each allowed input block, its exterior row neighbors. Write \(C_0'=\{c_0,c_1,c_2\}\) for the three return tails, unrelated to the matrix \(C\).

| Head | Allowed input blocks | Exterior neighbors in the same order |
|---|---|---|
| \(p\) | \(c_i\), \(0\le i\le2\) | \(\{b_i\}\) each |
| \(y\) | \(p\) | \(C_0'\) |
| \(0\) | \(p,y\) | \(C_0',\ \varnothing\) |
| \(1\) | \(p,0\) | \(C_0',\ \{y\}\) |
| \(2\) | \(0,1\) | \(\{p,y\},\ \{p\}\) |
| \(3\) | \(1,2\) | \(\{p,0\},\ \{0\}\) |
| \(4\le j\le N\) | \(j-2,j-1\) | \(\{j-4,j-3\},\ \{j-3\}\) |
| \(a_i\) | \(z_i\) | \(I_{z_i}\) |
| \(b_i,c_i\) | \(a_i,b_i\), respectively | \(\{z_i\},\{a_i\}\), respectively |

Thus every exterior map is injective except at 0. At order zero the only free block is \(Q_0[y,0]=U\), an arbitrary \(r\times r\) matrix. The corresponding \(P_0\) at head 0 on rows \(p,y\) is
\[
                          F_0U,\qquad F_0=-\binom{B[p,y]}{I_r}.
\]
Choosing \(U\) invertible gives initial rank \(r\).

### 4.2 [PROVED] Exact first failure of extension

Until the first return head is reached, the right-hand side in (6) moves only one or two places to the right on the forward chain. At head 1 the possible rows from head 0 are \(p,y\). Row \(p\) is an arc row and row \(y\) is solved by the invertible block \(B[y,0]\). At every head \(j\ge2\) in the chain the exterior rows are exactly \(I_{j-2}\), and the exterior square matrix
\[
                     D_j=B[I_{j-2},I_j]
\]
is invertible by the table. The contribution from head \(j-1\) has rows in \(I_{j-1}\subseteq I_j\cup I_{j-2}\), also for \(j=2,3\). This proves solvability at each order through \(L\), with the same free choice at head 0 on each occasion. Indeed the furthest possible head at order \(k\le L\) is \(2k\), and neither \(N-1\) nor \(N\) is reached before order \(L\).

At that furthest head only the jump from \(2k-2\) can contribute. On rows \(I_{2k}\) the block of \(P_k\) is exactly \(F_k U G_k\), where
\[
 G_0=I_r,\quad
 F_k=X[I_{2k},I_{2k}]D_{2k}^{-1}F_{k-1},\qquad
 G_k=G_{k-1} C[2k-2,2k].
\]
The two minus signs in solving (6) cancel, and \(I_{2k-2}\cap I_{2k}=\varnothing\). The left factor has column rank \(r\), since each \(X[I_j,I_j]\) is unit triangular. The right factor is invertible. Later free choices at head 0 cannot reach \(N\) by order \(L\).

At order \(L+1\), head \(a_0\) has just one predecessor \(N\). Its exterior equation on rows \(I_N\) requires
\[
             B[I_N,N]\, Q_{L+1}[N,a_0]=-F_L U G_L C[N,a_0].
\]
The \(2r\times2r\) concatenation \([F_L\mid B[I_N,N]]\) is invertible. In fact \(F_L\) uses no variables in the column block \(N\) of \(B\). A rank-\(r\) matrix can be completed to a basis, so the determinant in the independent last \(r\) columns is a nonzero polynomial. This argument does not require independence of \(G_L\) and the last columns. Consequently \(U=0\), even when \(C=B\).

For an order-\(d\) truncated solution, projection to the initial pair has kernel equal to the preceding truncated solution space times \(t\). Its image has dimension \(r^2\) through \(d=L\) and zero thereafter. This proves (5). A nonzero rational kernel vector could be cleared of denominators and divided by its common power of \(t\), contradicting the extension obstruction. For the Smith claim, an entry \(t^e\) times a unit contributes \(\min(e,d+1)\) to (5). First differences count the exponents at least \(d+1\), proving the stated list. This is the local interpretation of [Cycle 3 Slot 2, Theorem 7](../cycle3_slot2_detuning_ladder/report.md), with the entire sequence computed here.

**[OBSTRUCTION] Scope.** No graph-independent finite open depth can be used to infer generic noninjectivity from survival, even on Eulerian QFree(4) graphs. Conversely an argument demanding vanishing at a universal depth cannot prove injectivity on that class. The initial directions here die, so they give no polynomial kernel. In the shared case a constant \(Z\) as in 3A-C1c would give \(P=-(I+B)Z,\ Q=Z(I+tB)\) in the kernel. Thus the examples also separate long survival from failure of 3A-C1c.

## 5. [PROVED] The same obstruction as an exact Hall transport cost

Charge one per unit of a \(P\)-copy sent to a column different from its own head, zero for all other assignments. This is the exponent of \(t\) of the corresponding matrix entry in \(\Phi\). We allow fractional allocations. The minimum charges on \(D_{L,r}\) are
\[
             \boxed{\quad (L+1)r^2\ \text{ordinary},\qquad
                             (2L+5)r^2\ \text{half}.\quad}        \tag{7}
\]

### 5.1 [PROVED] Ordinary Hall

At head 0, its two \(P\) blocks and the \(Q[y,0]\) block compete for only two arc blocks unless some \(P\) mass leaves. At least \(r^2\) must leave. At head 1 all inflow from 0 uses rows \(p,y\). The two local \(P\) blocks and \(Q[0,1]\) already demand \(3r^2\) on rows \(p,0,y\) unless \(P\) mass leaves. Hence outflow at 1 is at least that inflow. At each head \(2,\ldots,N\), the four local copy blocks have demand \(4r^2\), exactly the entire local two-ball capacity. Again the outflow is at least the inflow.

Partition the heads after 0 into \(\{1,2\},\{3,4\},\ldots,\{N-1,N\}\). Each jump within the chain advances by at most two. The outflow from 0 enters the first pair. In each pair sum the two inequalities and cancel flows within the pair. At least that much leaves for the next pair, or for the return heads at the end. This charges at least \((L+1)r^2\), including departure from 0. Equivalently the flow of moved \(P\)-mass contains \(r^2\) units routed from head 0 to return heads, each over at least \(L+1\) changes of column. This is a statement about the aggregate flow on head blocks.

For the upper bound, the least \(t\)-valuation of a full column minor equals the sum of the local Smith exponents. Indeed invertible row and column operations over the local ring preserve the ideal generated by the maximal minors, by multilinearity in both directions. In Smith form the ideal is generated by the product of the diagonal entries. Thus a minor has a nonzero coefficient at exactly \((L+1)r^2\). At least one determinant term contributes there. It assigns distinct rows to all copy columns at exactly that cost, proving equality without any assumption that general minimum-cost terms avoid cancellation.

### 5.2 [PROVED] Half-Hall

Count in doubled units. Each source needs two, each non-arc side has one, each arc has two shared units. Whenever a \(Q\)-copy takes an arc unit, one unit of the \(P\)-copy native to that cell must move. The exterior-neighbor table gives the following lower bounds on \(Q\) arc usage in units of \(r^2\).

| Head | \(y\) | \(0\) | \(1\) | each \(2,\ldots,N\) | each \(a_i\) | each \(b_i,c_i\) | \(p\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Forced units | 0 | 2 | 1 | 2 | 0 | 1 | 3 |

At 0 use the empty exterior for \(Q[y,0]\), and at 1 the single exterior for \(Q[0,1]\). For the other heads subtract total available exterior units from demand, truncating at zero. The sum is \(2N+10\).

Here is a matching attaining the bound, first for singletons. An instruction to use a row for \(Q\) keeps the head fixed. An instruction to move \(P\) keeps the tail fixed. All remaining \(P\) units stay on their own arcs.

* At \(y,0,1\) each \(Q\) with tail \(p\) uses one unit each at rows \(c_0,c_1\). The copy \(Q[y,0]\) stays with both units. Send \(P[y,0]\) to heads 1 and 2, one each. The copy \(Q[0,1]\) stays with one and uses row \(y\) with one. Move one \(P[0,1]\) unit to head 3.
* At \(2\le j\le N\) each \(Q\) stays with one and uses one exterior unit, matching the two input blocks bijectively to \(I_{j-2}\) by the table. Each \(P\) moves one to \(j+2\), using \(a_2\) instead at \(N-1\) and \(a_0\) at \(N\).
* At each \(a_i\), the incoming \(Q\) uses both rows of \(I_{z_i}\), one each. At each \(b_i,c_i\) and on each arc into \(p\), the \(Q\) stays with one and uses its unique exterior predecessor with one. The corresponding \(P\) moves one to \(c_i,p,y\), respectively.

Every moved \(P\) uses a non-arc. For heads 2 and 3 the extra arrivals have rows \(y\) and 0 respectively. At each later chain head the arrivals come from the two distinct rows two heads back. The three return paths give distinct rows at \(p\) and \(y\). Thus the moved cells do not repeat on the same side, and on each arc the two native copies together use exactly two. For twins, carry the old within-block head index to the new head for a \(P\) move, or the old tail index to the new tail for a \(Q\) move. This replicates the assignment \(r^2\) times. Halving the cost gives \((N+5)r^2\).

### 5.3 [PROVED] Joint obstruction near the CH(4) threshold

Use the complete outer construction of §3.1 with every block \(D_{L,r}\), of size \(b=(2L+12)r\). The internal row at \(p\) has hull size \(5r<6r\), so §3.1 excludes the common row order. Both kinds of Hall are feasible by §5.2 and the external allocation. The ordinary cost is exactly \(h(L+1)r^2\). Internally this follows from separation, and the exterior has zero ordinary cost by leaving all \(P\) copies on their own arcs and using the backward shift by \(a\) for every \(Q\).

For detuning, order internal cells and copies first. The operator has block form
\[
                    \begin{pmatrix} M_{\rm int}&0\\ *&M_{\rm ext}\end{pmatrix}.
\]
The exterior block is square and invertible over the local ring. To see that its constant determinant is nonzero, evaluate only the exterior block at \(t=0\), keep identity matrices on the left shift-\(a\) joins and put all other left arc entries zero. The output shifts \(a+1,\ldots,2a\) then recover every external \(Q\) block, and the lower shifts recover all external \(P\) blocks. This is just a test of the exterior unit. The internal factors still require the full detuned calculation of §4. Column elimination using that unit removes the lower left block. The internal operator is a direct sum over the \(h\) blocks, so the exact nonunit list consists of \(hr^2\) copies of \(t^{L+1}\).

In particular the minimum degree is \(ab+r\) and the maximum is \(ab+3r\), on \(hb\) vertices. Their ratios to the order tend uniformly to \(1/4\) as \(a\to\infty\). For any fixed tolerance one may instead fix a sufficiently large \(a\) and take \(r=1,\ L\to\infty\). The depth then grows linearly with the order while the surplus \(|H|-2m=8h\) stays fixed. This construction and the prime reduction of §1 have different purposes. The complete substitutions here have modules.

**[OPEN]** The computations identify a common reason short arguments fail. A shortage at one column must travel across an arbitrarily long sequence of saturated column sets. A common scalar order also loses information when all exterior sums are pinned. Neither obstruction rules out a general joint flow with incomparable profiles, a global minor identity, or an invariant acting on the whole polynomial solution at once.

## 6. [OBSTRUCTION] An exact limit on one-sided Vandermonde preservation

The specialization in [Strike 1, Lemma 4](../astra_c4_bhall_detuning_ch4/report.md#31-proved-a-degree-bound-for-the-whole-chain) preserved moments on selected columns. The following result tests that invariant directly in the coupled problem. It allows different multipliers in different columns and an unrestricted opposite factor with the prescribed support.

### 6.1 [PROVED] A general rectangle test

Let \(S,T\) be disjoint nonempty sets with \(S\times T\subseteq A\). Put \(U_0=I(S)\setminus S,\ V_0=O(T)\setminus T\). Let \(X,Y\) be any matrices supported on the diagonal and arcs over a field. Suppose a \(p\)-row matrix \(C\) has rank \(p\) on the columns \(S\cup U_0\) and
\[
                 CXe_j=\lambda_j Ce_j\quad(j\in S).             \tag{8}
\]
For example, \(C\) may be full spark, meaning that any \(p\) of its columns are independent. If \(p>|U_0|\) and \(|T|>|V_0|\), then
\[
 \dim\ker\big((P,Q)\mapsto PY+XQ\big)
                 \ \ge\ (p-|U_0|)(|T|-|V_0|)                   \tag{9}
\]
on arc-supported inputs. The bound uses only inputs on \(S\times T\).

Indeed subtract the diagonal \(\lambda_j\) on \(S\) from \(X\). The resulting \(S\)-columns lie in the kernel of \(C\) on \(S\cup U_0\). Their rank is at most \(|S|+|U_0|-p\). Restriction to \(U_0\) did not change, so
\[
 U=\{u:\operatorname{supp}u\subseteq S,\ \operatorname{supp}Xu\subseteq S\}
\]
has dimension at least \(p-|U_0|\). Likewise
\(V=\{v:\operatorname{supp}v\subseteq T,\ \operatorname{supp}v^\top Y\subseteq T\}\)
has dimension at least \(|T|-|V_0|\) by counting exterior columns. On the \((\dim U)(\dim V)\)-dimensional span of \(Z=uv^\top\), take \(P=XZ,\ Q=-ZY\). If \(X\) is injective on \(U\), this proves (9). More generally let \(U'\) complement \(U\cap\ker X\) in \(U\). Use this construction on \(U'\otimes V\), then add the independent pairs \((0,uv^\top)\) for \(u\in U\cap\ker X,\ v\in V\). This covers singular factors as well.

In particular, for \(X=I+B_*,Y=I+tB_*\), a condition \(CB_*e_j=\mu_j Ce_j\) gives (8) with \(\lambda_j=1+\mu_j\). Every \(Z\) in the **original** tensor space has \(Z,B_*Z,ZB_*\) arc-supported, since \(t\ne0\). Thus the same lower bound holds for the specialized 3A-C1c kernel. It contains matrices of each rank through \(\min(\dim U,\dim V)\), by pairing independent vectors from the two spaces. All arguments work over extension fields. No hypothesis on the right moments was used.

### 6.2 [OBSTRUCTION] Sharp threshold on regular QFree(4) inputs

For integers \(k\ge2,\ r\ge1\), set
\[
              s=(4k+1)r,\quad b=(4k+2)r,\quad d=(5k+1)r .
\]
Use the six classes \(S_0,T_0,S_1,T_1,S_2,T_2\) in that cyclic order with complete consecutive joins, indices modulo three. On each \(S_i\) use \(J(s,d-b)\), on each \(T_i\) use \(J(b,d-s)\). This is \(d\)-regular in both directions and QFree(4) since \(4(d-b)<s,\ 4(d-s)<b\). The joins and internal arcs give transitive triangles. The internal degrees are distinct in the two kinds of class.

At \(S=S_i,\ T=T_i\), \(U_0=T_{i-1},\ V_0=S_{i+1}\). Thus preservation on even **one** \(S_i\) of \(p>b\) full-spark moments forces nullity at least \((p-b)(b-s)\), regardless of the opposite factor. For \(p=d\) this is \((k-1)r^2\) per class, with independent input rectangles for the three classes. For 3A-C1c the forced ranks include \(1,\ldots,r\). The full \(d\)-moment condition is realizable. Choose distinct labels over an extension field and use columns \((1,\alpha_j,\dots,\alpha_j^{d-1})^\top\). At every vertex the \(d\) predecessor columns are a basis, so interpolate \(Ce_j\) on them. The resulting \(B_*\) satisfies \(CB_*=C\) globally. For every fixed fraction greater than \(4/5\), taking \(k\) large makes \(b/d\) smaller than that fraction.

**[PROVED] Sharpness of the local premise.** With \(p=b\), even prescribing \(CB_*e_j=Ce_j\) on **all three small classes** allows full detuned rank for any given full-spark \(C\) of that height. This also proves that the generic coupled and 3A-C1c maps on the very same inputs are injective. Here is an explicit specialization. The boundary statement imposes no moments on the large classes.

Write \(R_W\) for the permutation matrix of the furthest internal step of class \(W\), with the row-to-column arc convention. Give \(B_*\) the internal blocks \(\eta R_W\), with \(\eta\) a fresh indeterminate. Set
\[
 B_*[T_{i-1},S_i]=D_i(\eta)=C_{T_{i-1}}^{-1}C_{S_i}(I-\eta R_{S_i}),
 \qquad B_*[S_{i-1},T_{i-1}]=L_i,\quad L_iD_i(0)=I_s .
\]
Here \(C_W\) selects columns. A left inverse exists since \(D_i(0)\) has independent columns. These are all the joins. The prescribed moments follow by multiplication.

First read the internal cells of \(P(I+tB_*)+(I+B_*)Q=0\). In any class of internal degree \(l\), products with the furthest step use offsets \(l+1,\ldots,2l\), disjoint from the arc offsets \(1,\ldots,l\). There is no two-join return. Thus \(Q=-P\) internally and \(R_W P=tP R_W\) there. Iterating to the finite order of \(R_W\) kills \(P\) since \(t\) is transcendental. This step uses the nonzero \(\eta\).

For the remaining cross inputs it suffices to check the restricted matrix at \(\eta=0\) by a nonzero minor. Let \(B_0=B_*(0)\). The one-class advances give \(Q=-P\) on joins, and two-class advances give \(B_0P=tPB_0\). By \(L_iD_i(0)=I_s\), \(B_0^6\) is the identity on small classes and a projection \(D_i(0)L_i\) on each corresponding large class. Thus \(B_0^6P=t^6 P B_0^6\) kills every join block. Explicitly, each block has one endpoint with the identity and the other with an idempotent, whose only possible eigenvalues are zero and one. Neither \(t^6\) nor \(t^{-6}\) is such an eigenvalue. This proves injectivity over \(K(\eta,t)\), hence generic injectivity by a maximal minor. It also proves 3A-C1c there by the constant-\(Z\) implication in §4.2.

The threshold \(p=b\) is sharp for preservation on the small classes. At smaller heights, a full-spark matrix can be extended to \(b\) rows over a rational function extension by appending generic rows. Every \(b\)-column determinant has a nonzero coefficient from an original full minor. Restricting back to the prescribed rows preserves the identities.

**[OPEN]** This excludes a specific high-dimensional common invariant as a universal specialization. Lower-dimensional invariants, different moment spaces on different supports, and specializations without (8) remain possible. A singular specialized map is no counterexample to generic injectivity.

## 7. [PROVED] Formalization plan for the paper results

No Lean file was written or checked. The following are mathematical dependencies for a future formalization.

* **Theorem 1.** Use [the rational density lemma](../../../LeanCH/DATG/HalfRadius.lean#L497) and the existing [two-ball characterization](../../../LeanCH/DATG/HalfRadius.lean#L106). Represent a substitution by a dependent sum of finite block types, then transport to a finite ordinal. For a path deletion record the multiplicity of each arc and delete residue differences below that multiplicity. Prove balance from the telescoping difference of source and target indicator functions on the path. For primeness define a module by equality of both adjacency bits to every exterior point. Formalize (1) and (2) over the integers to avoid truncated subtraction. An alternative to limits is the contrapositive sequence with a fixed positive lower bound for \(E/(\log_2 n)^2\), using \(2q\le\log_2 n\le 3(q+1)+b\).
* **Theorem 2 and §2.1.** Complete the two-ball by comparing vertex indices on holes. For the cyclic lift index the positive and negative imbalance units by two equally large finite sums and choose a bijection. Each missing join has a distinct shift. The seven-row certificate needs only finite set inclusions and arithmetic. The blowup uses the sum of the distances to the nearer end of a finite interval.
* **Theorem 3.** Use [the split criterion](../../../LeanCH/DATG/SixRegularCH4AndBHall.lean#L241) and [the half allocation predicate](../../../LeanCH/DATG/VertexTransitiveBHallAndCommutant.lean#L451). For the lower bound one can avoid real max-flow theory by first summing the exterior-only row and column subset constraints. Equality pins all exterior sums. Adjoin any internal row subset to all exterior row copies in that row and subtract the pinned sum. This gives the same internal inequality used in (4). For the positive direction the subset estimates allow ordinary finite Hall after clearing the denominators and duplicating capacities.
* **Theorem 4 and (7).** Work with finite sequences of coefficient pairs satisfying (6), using the [detuning identity](../../../LeanCH/DATG/BHallAndDetuning.lean#L1264) for the shared notation. The projection to the first pair and the shift isomorphism on its kernel give (5) by rank-nullity without Smith theory. The fresh-column concatenation can be proved by extending a basis over the smaller rational function field and substituting that completion into a determinant polynomial. To get the ordinary matching upper bound one may bypass Smith theory as well. At head 0 move \(P[y,0]\) to 2 and keep \(Q[y,0]\) on its arc. At even \(j=2,4,\ldots,N\) keep \(Q[j-2,j]\) on its arc, move \(P[j-2,j]\) to \(j+2\) (to \(a_0\) at \(N\)), and send \(Q[j-1,j]\) to the unused exterior row, namely \(p\) at 2 and \(j-3\) thereafter. At \(a_0\) use the other exterior row \(N-1\) for \(Q[N,a_0]\). All other \(P\)'s stay, and remaining \(Q\)'s match to the exterior rows in the table, with one choice of \(c_i\) for each copy with tail \(p\). Replicate by twin index. Separate the half-cost proof using doubled integer capacities.
* **Equation (9) and sharpness.** Use rank-nullity on submatrices, then products of independent column and row families as the basis of the rectangle input space. For the boundary specialization use polynomial entries in \(\eta\) over the field containing \(t\), applying the nonzero-minor argument only to the cross restriction after the internal unknowns vanish. The two steps use different minors. Specializing \(\eta\) to zero in the original full matrix would discard necessary equations.

## 8. [PROVED] Finite checks and reproducibility

Run from this directory with Python 3.12. The recorded run used Python 3.12.3, standard library only, and exited **0** with **zero warnings**.

~~~sh
python3 -B -W error verify_astra_c5_eulerian.py
~~~

### 8.1 [PROVED] Adversarial Hall checks

For each graph the verifier separately solves ordinary and half-Hall by integral residual flow in doubled units. The terminal cut is checked independently by recomputing the union of the selected row/column stars with the correct shared or split capacities. In anchored trials the two copies of one arc are forced onto the source side of the cut. This avoids scoring every feasible graph by the empty cut. The search favors a larger doubled deficit, breaking ties by larger selected sets. The mathematical deficit is **supermodular** in the chosen copies (modular demand minus submodular coverage). It is the negative deficit that is submodular.

| Suite | Distinct labeled Eulerian inputs | Arc occurrences | QFree(4) | Half failures | Ordinary failures |
|---|---:|---:|---:|---:|---:|
| Exhaustive on six labels | 7,839 | 70,560 | 265 | 0 | 0 |
| Seeded stress search | 1,940 | 211,399 | 872 | 0 | 0 |
| Total | **9,779** | **281,959** | **1,137** | **0** | **0** |

For six labels all \(3^{10}=59,049\) orientations with omissions on the first five labels were tried. Balance forces each edge or omission to the last vertex, and an absolute imbalance exceeding one makes completion impossible. The other suite has larger orders. Its generation seed is 572041. Counts after deduplication in generation order are 369 balanced subgraphs of skewed tournaments or partial tournaments, 80 regular samples in the oriented branch, 120 regular samples in the QFree(4) branch, 117 asymmetric block samples, 112 graphs from cycle grafts, and 1,142 new graphs from the search walk. The walk made **1,200** additional anchored half-Hall tests, all nonpositive. Each switch exchanges two targets within a cross-layer join, preserving balance. There were **20,758** flow calls including anchors. The seeded suite contains 593 irregular graphs, 1,342 regular graphs certified non-vertex-transitive by different rooted TT counts, and 1,920 graphs containing a TT. These are overlapping statistics. A label key is the tuple of outgoing bit masks. The tests exhaust neither unlabeled graphs beyond six vertices nor all masks on the larger samples by explicit enumeration. Each unanchored flow optimizes over all Hall cuts on its input.

### 8.2 [PROVED] Structural and algebraic checks

| Check | Exact result |
|---|---|
| Diagonal term, hole repair and primeness | 24 rational weighted fillings, 6 path-deletion bridge graphs, 21 prime tests by closure of each vertex pair under distinguishing vertices. All passed. |
| Balance removal and tournament compatibility | 72 semidegree lifts passed. Seven optimal local rectangles, 58,624 compatible masks on the displayed tournament, maximum semidegree sum 7. |
| Exterior saturation and price examples | 14 frames, 113,484 nonempty internal row/column subset inequalities with exact fractions, all passed. |
| Chains | 14 graphs, 28 optimal transport costs computed by shortest residual augmentations, all equal to (7). |
| Truncations | 264 coefficient matrices, 264 modular rank evaluations, all nullities equal to (5). |
| Moment preservation | 6 graph/prime cases, 9,402 scalar moment identities, 18 exterior rank inequalities, 20 full operator rank tests. The 4 expected deficient evaluations satisfy the nullity lower bound. The 16 expected injective evaluations have full column rank. |

The chain cost cases are \(L=2,\ldots,12\) with \(r=1\), plus \((L,r)=(2,2),(3,2),(2,3)\). The truncated rank cases use \(L\le6\) or \(L=12\) from this list, every \(0\le d\le L+2\), both shared and independent matrices, and primes 1009 and 1,000,003. The program constructs the entire coefficient matrix in \(P,Q\) without using the recurrence elimination of §4.2.

The moment cases use \((k,r)=(2,1),(3,1),(2,2)\) and both primes. All test full \(d\)-row interpolation and the exterior rank bounds. At \((2,1)\) the verifier additionally evaluates both full operators under the forced high-moment specialization and under the sharp boundary specialization with an actual left inverse. The six cases also test the unconstrained coordinate joins (inclusion and projection) with the same furthest internal steps. The full matrix evaluations use \(\eta=7,\ t=3\) where applicable. A full rank evaluation certifies a nonzero minor in that characteristic. Specialization can lower rank. The universal obstruction, exact depth and threshold use the proofs above.

**[OPEN] Final verdict.** This is an all-degree reduction and an obstruction result. No unproved assumption was used as a closure theorem. In particular (3) still needs a simultaneous selection bound, and general coupled detuning still needs control beyond a bounded number of coefficients or a common high-dimensional moment invariant. No Lean, Lake or Colab job was run.


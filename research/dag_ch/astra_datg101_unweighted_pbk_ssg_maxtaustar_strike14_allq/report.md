# Backward walk packings, strict image growth and directed Gibbs kernels

**DATG 101 · Closure strike 14 · Finite oriented graphs · All horizons \(k,q\ge2\)**

## Abstract

A deficient linkage into a root forces a small-boundary strongly connected subgraph inside its backward ball. A sharp arc bound for such a subgraph yields integral walk packing even when that ball contains cycles. This covers strong, non-vertex-transitive regular graphs of vertex connectivity one at every degree \(d\ge5\) and every horizon. A separate construction packs walks through sparse interfaces and gives an irregular power-ball theorem. For circular complete joins we give a packing by ordering the preceding vertices, and prove the directed Gibbs–Perron bound for period-\((h+1)\) sizes at every jump width \(h\). 

Strict subset growth would require a quadratic bound on the complement of **every** nonempty set in terms of its one-step expansion. We deduce minimum outdegree at least four, rising to five for \(k\ge9\). Finally, two weighted certificates charge continuations of walks using a quadratic-over-linear inequality. They have exact equality conditions and separate in both directions on strong prime irregular graphs at every cutoff. These are class theorems and necessary conditions. None of the three universal gates is claimed closed.

## 1. Interfaces and conventions

The reference is [Capstone §6B](../../../LeanCH/DATG/Capstone.lean#L1077). The requested filenames `PowerBallAndWalkHypergraphs.lean` and `DoublyRegularAllQAndNonEulCH4.lean` are absent in this checkout. The actual definitions and reductions used here are in [Core](../../../LeanCH/DATG/Core.lean#L113), [AllQTower](../../../LeanCH/DATG/AllQTower.lean#L59), [AllQOAIAndL02](../../../LeanCH/DATG/AllQOAIAndL02.lean#L105), [AllQPowerBall](../../../LeanCH/DATG/AllQPowerBall.lean#L129), [FourRegPBAndSharpWindowDAG](../../../LeanCH/DATG/FourRegPBAndSharpWindowDAG.lean#L69) and [StrongConnThresholdAndFourRegAllQ](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean#L1116). This is a paper proof with a [standalone exact replay](verify_astra_datg101.py). No new Lean declarations are asserted.

Write \(A_{uv}=[u\to v]\), \(O(v)=N^+(v)\), \(I(v)=N^-(v)\), \(N(S)=\bigcup_{v\in S}O(v)\), \(d^\pm(v)=|N^\pm(v)|\). All graphs are finite, oriented and nonempty. Freeness at \(k\) excludes positive closed walks of length at most \(k\), equivalently directed cycles of those lengths by taking a shortest closed subwalk. Unless expressly waived, each theorem assumes freeness at its stated horizon \(k\) or \(q\). Thus every walk of length at most \(k\) has distinct vertices. Use
\[
 B_j^+(S)=\bigcup_{a=1}^j N^a(S),\qquad
 C_k(S)=\bigcup_{a=2}^k N^a(S),\qquad H_j(u,v)=[v\in B_j^+(u)] . \tag{1}
\]
Singleton braces are suppressed. A minus sign reverses the graph. Neither ball includes a zero step. The set \(C_k\) can contain direct neighbors. **No subtraction of the first layer is made.** Let \(p(S)=\sum_{x\in S}p_x\) and \(\Delta\) be the probability simplex. Define
\[
 P_k=kA-H_k^\top,\qquad R_k=kA-H_k,\qquad
 M_q=I_n+qA,\qquad v_q=\max_{w\in\Delta}\min_i(M_qw)_i . \tag{2}
\]
Here are the exact distinctions used throughout.

| Predicate | Witness or requirement |
|---|---|
| Gate 4, graphwise unweighted PB | Some \(v\) has \(\lvert B_k^-(v)\rvert\ge k d^+(v)\) |
| Weighted PB or weighted OAI | For each input \(w\in\Delta\) some coordinate of \(P_kw\) or respectively \(R_kw\) is nonpositive |
| Gate 6, SSG | Every nonempty proper \(S\) has \(\mathcal M_k(S)=(k-1)\lvert S\rvert+\lvert C_k(S)\rvert-k\lvert N(S)\rvert<0\). The gate seeks a contradiction assuming positive indegrees |
| Gate 8 | In a doubly \(d\)-regular graph, some root has fractional transversal number at least \(d\) for the hypergraph below |

The constant input is just one input. The universal passage from unweighted to weighted PB uses changes of graph. Indeed, a strict positive violation survives a small perturbation to positive rational input, and replacing each vertex by an independent class of proportional integer size preserves freeness and multiplies the weighted row inequalities by the common denominator. Walks project and lift, and no short positive walk stays in its starting class. Conversely uniform input gives the unweighted assertion. Likewise the Lean SSG reduction uses minimization and blowups. We do not infer a graphwise equivalence between a particular subset witness and a matrix dual on the same graph.

For any given input, PB at \(k\) implies its CH inequality at \(k\), since \(B_k^-(v)\) omits \(v\). Under freeness at \(k+1\) it omits \(O(v)\) too, giving the CH inequality at \(k+1\). OAI gives CH at \(k\) by the forward ball. A nonzero \(p\ge0\) with \(P_k^\top p\le0\) or \(R_k^\top p\le0\) works for all inputs by averaging. In particular the respective column requirements are
\[
 k p(I(v))\le p(B_k^+(v)),\qquad k p(I(v))\le p(B_k^-(v)). \tag{3}
\]

## 2. A local obstruction to Gate 8 failure

The edges of \(\mathcal H_k^-(v)\) are the sets \(\{x_1,\ldots,x_k\}\) from \(v=x_0\leftarrow x_1\leftarrow\cdots\leftarrow x_k\). Write \(\nu\) for the largest number of disjoint edges and \(\tau^*\) for the infimum of \(w(B_k^-(v))\) over \(w\ge0\) with \(w(E)\ge1\) for every edge. Summing over disjoint edges and then using the transversal \(\mathbf1_{I(v)}\) gives
\[
 \nu\le\tau^*\le d^-(v),\qquad k\nu\le |B_k^-(v)|. \tag{4}
\]
The constant price \(1/k\) on the ball also gives \(k\tau^*\le |B_k^-(v)|\). At \(k=1\) all predecessors are singleton edges, which handles the extra horizon in the Lean predicate.

### Theorem 2.1. A cyclic component test

Fix \(v\), put \(U=B^-_{k-1}(v)\), and suppose every vertex of \(U\cup\{v\}\) has indegree at least \(a\ge1\). Let \(L\) be the sum of the largest \(a-1\) outdegrees in the graph, with empty sum zero. For each cyclic strongly connected component of \(D[U]\) let \(h\) be its order and \(g\) its girth. It suffices to check just two orders per component, \(c=g,h\). If in every such check
\[
            g+\frac{(c-g)(c-g+5)}2 < ac-L, \tag{5}
\]
then there are \(a\) disjoint hyperedges at \(v\). Thus \(a=d^+(v)\) proves the unweighted PB target there. For \(a=d^-(v)\) both numbers in (4) equal \(a\).

**Proof of the directed arc bound.** A strong \(c\)-vertex digraph of girth \(g\ge3\) has at most the left side of (5) arcs. Start with an induced shortest cycle, which has no chord since a chord would shorten it. From a strong induced set of size \(g+u\) choose a shortest walk leaving and reentering it, with \(m\ge1\) internal vertices, all outside. Such a walk exists by strength until the set is full. The internal vertices are distinct by shortening. Adjoining them preserves strength. Only the first can receive from the old set and only the last can send to it, by minimality. Let \(T,H\) be their respective sets of old tails and heads.

For \(m\le g-2\) the shortest old path from \(H\) to \(T\) has length at least \(g-m-1\) by closing along the walk. Hence \(H,T\) are disjoint and at least \(g-m-2\) internal points of that path lie outside both. Thus \(|T|+|H|\le u+m+2\le m(u+3)\). For \(m\ge g-1\) use \(2(g+u)\le m(u+3)\). At most \(\binom m2\) more arcs lie among the new points. The increment is bounded by \(F(u+m)-F(u)\) for \(F(u)=u(u+5)/2\), proving the bound. It is sharp. Replace one vertex of a \(g\)-cycle by a transitively ordered complete oriented graph of size \(c-g+1\), keeping all joins. A cycle must traverse the other \(g-1\) vertices, and can use just one new vertex. Counting the added internal and two incident joins gives \(g+F(c-g)\).

**Proof of the linkage.** Put \(T=V\setminus(U\cup\{v\})\). Send paths from \(T\) to \(v\) with capacity one at each non-root vertex, including the starts. Split each non-root vertex into entrance and exit with a unit arc, put capacity \(n+1\) on original arcs and on arcs from a new source to entrances in \(T\), and omit arcs leaving \(v\). Augment along residual paths by integral bottlenecks. Each augmentation increases the integral flow and the total is bounded by \(n\). At termination the residual reachable vertices form a cut of capacity equal to the flow, since forward crossing arcs are full and reverse crossing flow is zero. Following positive flow and erasing cycles extracts that many paths with disjoint non-root vertices. Every path costs at least \(k\) steps, so keeping its last \(k\) steps suffices.

If fewer than \(a\) paths are available, the cut gives a vertex set \(Z\) of size at most \(a-1\) blocking all such paths. Let \(R\) consist of all vertices reaching \(v\) in \(D-Z\), including \(v\). Then \(R\subseteq U\cup\{v\}\) and \(N^-(R)\setminus R\subseteq Z\). Each member of \(R\) has an internal predecessor. The root cannot send to a member of \(R\) by freeness. Thus \(R-\{v\}\) is nonempty, and a source strong component \(C\) there has positive internal indegrees and is cyclic. All its external predecessors are in \(Z\), giving
\[
 e(C)\ge a|C|-L. \tag{6}
\]
It lies in a component tested in (5). Its girth \(g'\ge g\) gives the arc upper bound with \(g'\), at most that with \(g\) since increasing \(g\) by one decreases the bound for fixed \(c\ge g+1\). The difference of the two sides of (5) is convex in \(c\), so negativity at the endpoints suffices throughout. This contradicts (6). \(\square\)

In particular an acyclic \(U\) always works. In a doubly \(d\)-regular graph set \(a=d,\ L=d(d-1)\). A component which is just a cycle of length \(g>d\) passes for \(d>1\), since \(d(g-d+1)-g=(d-1)(g-d)>0\). This permits arbitrarily many cyclic components. If the test works at every root, each packing supplies \(d\) disjoint suffixes at **every** length through \(k\).

### A strong family with a one-vertex cut

Take any \(k\ge2,\ d\ge5\), \(g=\max(k,d)+1,\ l=k+1\). Use two copies of \(l\) layers, with a directed \(g\)-cycle on the positions of each layer. From position \(t\) send to positions \(t+j\) in the next layer of the same copy for \(0\le j\le d-2\), cyclically in both indices. Exchange the heads of the two position-zero, shift-zero arcs from layer zero to layer one.

All degrees remain \(d\). A closed walk either stays on an internal cycle or makes at least \(l\) layer advances. Each copy is internally strong, since one can rotate to a surviving exit, and there is a single bridge in each direction. Deleting one bridge tail destroys strength. The graph is not vertex-transitive. At a switched tail the new cross successor is isolated among its successors, whereas the old successor had an arc to the next position in that set. All other arcs among those successors are unchanged. A vertex in a layer away from the switch has the original count. The backward and forward radius-\((k-1)\) balls miss a layer, so their cyclic components are whole internal cycles. Theorem 2.1 proves \(\nu=\tau^*=d\) everywhere in both orientations. This goes beyond the global \(d-2\) strong-connectivity hypothesis in [the earlier threshold theorem](../../../LeanCH/DATG/StrongConnThresholdAndFourRegAllQ.lean). It does not assert that every root fails every other connectivity test.

## 3. Transport between cells

### Theorem 3.1. Sparse interfaces

Let \(Q\) and the nonempty internal graphs \(D_i\) on cells \(V_i\) be free at \(k\). Suppose that at every root of each of these graphs there are disjoint backward \(k\)-walks using all immediate predecessors. Realize each quotient arc \(i\to j\) by any bipartite graph containing a bijection from \(V_i\) to \(V_j\). Allow no other intercell arcs. Then in the resulting \(D\)
\[
                  \nu(v)=\tau^*(v)=d^-(v)\quad\text{for all }v. \tag{7}
\]
In particular Gate 4 holds, and Gate 8 holds if \(D\) is doubly regular.

**Proof.** Projecting a short closed walk and suppressing internal steps either contradicts quotient freeness or puts it in one cell. At \(v\in V_j\) take the internal packing. For each \(i\to j\) use the quotient walk starting backwards with \(j,i\). Start one actual path with each predecessor of \(v\) in \(V_i\). Extend all of them along the remaining quotient walk by the inverse bijections. They stay distinct within each time by injectivity, and distinct times and distinct quotient walks use disjoint non-root cells. No external path reenters \(V_j\). This proves (7) by (4). Summing \(|B_k^-(v)|\ge k d^-(v)\) and using \(\sum d^-=\sum d^+\) proves PB. \(\square\)

There is also a fractional version. Suppose the hypotheses about disjoint walks are replaced by fractional packings of total mass the indegree with vertex loads at most one. Each first predecessor is used with mass one at the first step, by summation, and hence never later with positive mass. Split the mass over representative ordered walks. For each such quotient walk of mass \(f\), send mass \(f\) from each actual first predecessor in the indicated cell along its inverse bijections. Each vertex receives at most \(f\) from that walk, so summing gives load at most one. Together with the internal packing this has total mass \(d^-(v)\). Pairing with any transversal proves the same claim for \(\tau^*\).

**Example.** Take \(Q\) with jumps \(1,\ldots,h\) on \(\mathbb Z_l,\ l>kh\). The backward paths from \(j\) have successive positions \(j-b-th\) for \(1\le b\le h,\ 0\le t<k\), disjoint since the offsets partition \([1,kh]\). Use internal cycles of any common length \(m>k\). Choose arbitrary interface permutations and add any further allowed arcs. This includes graphs with both degree sequences varying, with internal cycles and shortcuts, and with no complete interface. The replay uses \(h=3,l=3k+2,m=k+3\), shifts \(t\mapsto t+i+b\bmod m\) on \(i\to i+b\) and one extra arc from \((0,0)\) to \((1,2)\).

### Theorem 3.2. Complete interfaces of unequal sizes

Use the same quotient with full joins, arbitrary sizes \(s_i>0\), and free interiors. Put
\[
 D_0=\min_j\sum_{b=1}^h s_{j-b}.
 \tag{8}
\]
In any minimizing cell an internal packing of size \(a\) at a root extends to one of size \(a+D_0\). In particular for a doubly regular graph it suffices that **one** minimizing cell have **one** root with full internal packing.

**Proof.** List the \(kh\) preceding cells in backward order, retaining \(\min(s_i,D_0)\) vertices of each. Every window of \(h\) cells retains at least \(D_0\) vertices. The first window retains all its vertices. For \(r=1,\ldots,D_0\) take positions \(r,r+D_0,\ldots,r+(k-1)D_0\) in the concatenated list, numbered from one. The list is long enough by the \(k\) disjoint windows. A jump must change cells, since no retained cell exceeds \(D_0\), and it skips at most \(h-1\) whole cells, since any \(h\) whole cells have at least \(D_0\) entries. These are legal backward walks, disjoint from one another and the internal packing. \(\square\)

This proves Gate 8 for all doubly regular examples with interiors of jumps \(1,\ldots,a_i\) on \(s_i\ge ka_i+1\) vertices, including zero jumps interpreted as empty interiors. No periodicity argument or equality of sizes is needed. More generally the proof only uses the specified segment of full joins.


## 4. Directed Gibbs–Perron

For a strong graph free at \(q\) write \(\partial(x,y)\) for directed distance, \(u=e^{-\beta}\in(0,1]\), and \(K_{xy}=u^{\partial(x,y)}\). The benchmark in [SinkhornMetricScalingAndRHP](../../../LeanCH/DATG/SinkhornMetricScalingAndRHP.lean#L179) is the logarithm of
\[
                     b=1+d\sum_{m=1}^q u^m . \tag{9}
\]
We prove the spectral form \(\rho(K)\ge b\). Taking the logarithm gives the requested inequality.

We record the elementary comparison used below. For a positive matrix \(B\) minimize \(\max_i (Bx)_i/x_i\) on the positive simplex. A minimum exists inside since a vanishing coordinate forces divergence. At the minimum \(Bx\le\lambda x\), and any strict coordinate would give \(B^2x<\lambda Bx\) throughout, contradicting minimality after normalizing \(Bx\). Thus \(Bx=\lambda x\). The norm \(\max_i |z_i|/x_i\) gives operator bound \(\lambda\), so \(\lambda=\rho(B)\). Apply the same argument to the transpose. In particular a positive test vector with \(Bx\ge b x\) gives \(\rho(B)\ge b\) by pairing with a positive left eigenvector, strictly if any coordinate is strict.

### Corollary 4.1. All-root packing

If a strong doubly \(d\)-regular graph has \(\tau^*(\mathcal H_q^-(v))=d\) at every root, then (9) holds as a lower bound for \(\rho(K)\). Indeed the suffixes of length \(j\le q\) of all the walks can be hit by charging \(1/j\) on \(B_j^-(v)\). Hence \(|B_j^-(v)|\ge jd\). Column \(v\) sums to
\[
 1+\sum_{j=1}^{q-1}(u^j-u^{j+1})|B_j^-(v)|
    +u^q|B_q^-(v)|+\sum_{\partial(x,v)>q}u^{\partial(x,v)} . \tag{10}
\]
The column bound follows by telescoping and gives the spectral assertion by comparison. For \(0<u<1\) equality requires and suffices that every column have no tail and all shells through \(q\) have size \(d\). For \(u=1\) the criterion is \(n=qd+1\). In particular the switched rings have strict inequality at every finite \(\beta\) since \(2(k+1)g>kd+1\) at \(q=k\). A single successful root alone does not justify (10) in every column.

### Theorem 4.2. A directed shell comparison without pointwise growth

Let \(h\ge1,\ t=h+1,\ t\mid l,\ l>qh\). Take full forward joins of widths \(1,\ldots,h\) on \(l\) cells, with positive sizes \(p_i\) of period \(t\), indexed by type \(i\bmod t\). Write \(P=\sum_{i=0}^{t-1}p_i\). Type \(i\) has a doubly \(a_i\)-regular free interior with
\[
             a_i=d-P+p_i,\qquad p_i\ge qa_i+1 . \tag{11}
\]
Suppose its forward distance shells \(1,\ldots,q\) each have at least \(a_i\) points at every root. Cyclic interiors with steps \(1,\ldots,a_i\) work since the cumulative positive offsets through \(m\) are \(1,\ldots,ma_i\). Assume the full graph is strong, automatic from the joins. Then \(\rho(K)\ge b\) for every \(\beta\ge0\), with equality precisely when \(p_i=p,\ a_i=a\) throughout, \(l=qh+1\), and \(p=qa+1\).

The earlier [Wave 14, slot 2, §4](../wave14_s2_doubly_reg_taustar_and_spectral/report.md) gives a symmetric shell comparison, individual special widths and the unit-width Gibbs result. The calculation here handles the **directed** Gibbs mixture at arbitrary width under (11).

**Proof.** Every window of \(h\) successors or predecessors has total size \(P-p_i\) at type \(i\), proving double regularity. No positive walk of length at most \(q\) using a join can return to its cell. In shell \(m\) the new external cells have offsets \((m-1)h+1,\ldots,mh\), since every such offset can be written as a sum of \(m\) steps from \(1,\ldots,h\). Modulo \(t\) this window misses precisely type \(i-(m-1)\). Write \(Z=\sum_{m=1}^q u^m\), and let \(T\) be the doubly stochastic average of shifts \(i\mapsto i-(m-1)\) with weights \(u^m/Z\). On positive type vectors the action of \(K\) is bounded below coordinatewise by
\[
 I+Z\big[B-(P-d)I\big],\qquad B=(J+I-T)\operatorname{diag}(p), \tag{12}
\]
where \(J\) is all ones. In fact the internal terms give \(a_i x_i\) after averaging and the external terms give \(\sum p_jx_j-(T\operatorname{diag}(p)x)_i\).

Both the identity and the unit shift occur in \(T\), so \(B\) is positive. Take \(Bx=\lambda x\) with \(x>0\), let \(s=\sum p_jx_j\) and \(z_i=p_ix_i/s\). Then \(\lambda x_i=s(1+z_i-(Tz)_i)\), and
\[
\begin{aligned}
 \frac P\lambda
 &=\sum_i\frac{z_i}{1+z_i-(Tz)_i}
 \le\sum_{ij}T_{ij}\frac{z_i}{1+z_i-z_j}\\
 &=1-\frac12\sum_{ij}T_{ij}
     \frac{(z_i-z_j)^2(1-z_i-z_j)}{1+z_i-z_j}\le1 . \tag{13}
\end{aligned}
\]
For the first inequality the reciprocal is convex on positive arguments, as follows by Cauchy–Schwarz. For the identity subtract each fraction from \(z_i\) and use
\(z_i(z_i-z_j)/(1+z_i-z_j)=(z_i^2-z_j^2)/2+(z_i-z_j)^2(1-z_i-z_j)/(2(1+z_i-z_j))\).
The first term sums to zero. Off the diagonal \(z_i+z_j\le1\), and the diagonal square vanishes. Thus \(\lambda\ge P\). Equality in the first comparison would require \(z_i=z_{i-1}\) for every \(i\) by strict convexity. Then the eigenvector equations make \(x\) constant and so are the \(p_i\). Lifting \(x\) in (12) proves the bound, strictly for nonconstant sizes.

For constant sizes every row has at least \(d\) entries in each shell. Since
\(n-qd-1=(l-qh-1)p+(p-qa-1)\),
all excess vertices make the bound strict for finite \(\beta\). If both summands vanish every row has exactly the benchmark sum. This proves the characterization. \(\square\)

**A family for which the ordinary row comparison fails.** For every \(h\ge2\) take \(l=(h+1)q,\ p_0=q+1,\ p_i=q\) otherwise. Place directed cycles within type zero and no other internal arcs. Here \(d=hq+1\). A type-one vertex has second shell \(d-1\) by the missing type calculation. At \(u=1/(2n)\) its full row sum is at most \(1+du+(d-1)u^2+nu^3<b\). Yet (13) proves strict spectral comparison. This example also explains why substituting minimum shell sizes loses information.

For an explicit rational test vector on this family, \(P>2\max p_i\). Solve
\[
             [(P I-\operatorname{diag}(p))+T\operatorname{diag}(p)]x=\mathbf1 . \tag{14}
\]
The iteration \(x_i\gets (1-\sum_jT_{ij}p_jx_j)/(P-p_i)\) maps the box \([0,1/(P-\max p)]^t\) into itself with a strictly positive lower bound. Its sup-norm contraction factor is at most \(\max p/(P-\max p)<1\). Geometric summation of the successive differences gives the unique positive solution. Now \(Bx=Px+(p^\top x-1)\mathbf1\), so (13) and positive left comparison force \(p^\top x>1\) for these nonconstant sizes. The replay solves (14) over the rationals and checks the full distance kernel directly.

## 5. Gate 6 and strict growth

### Theorem 5.1. A bound for every seed

Suppose all indegrees are positive and SSG holds. For every nonempty proper \(S\), writing \(x=|N(S)|-|S|\), one has
\[
 x\ge1,\qquad n-|S|\le T_k(x),\qquad T_k(x)=(k-1)x(x+1)/2. \tag{15}
\]
This statement needs no girth assumption. If either inequality fails, iterating the exact image from \(S\) produces a nonempty proper set with nonnegative margin.

**Proof.** There is no sink since it would itself witness failure, and \(N(V)=V\). Let \(S_i=N^i(S),\ b_i=|S_i|,\ x_i=b_{i+1}-b_i\). At each proper nonempty iterate the shell union contains \(S_{i+k}\), so integrality yields
\[
                 \sum_{j=1}^{k-1} x_{i+j}\le(k-1)x_i-1 . \tag{16}
\]
Some future increment is strictly smaller. Starting with a nonpositive one would hence produce an infinite sequence of strictly decreasing integers bounded below by \(-n\), since a negative increment cannot be at \(V\). All proper increments are positive. For the orbit assertion by itself, an empty image already gives a witness at its last nonempty predecessor.

Induct on \(r=x_i\), including value zero at \(V\). For \(r>0\) take \(1\le j\le k-1\) with \(h=x_{i+j}<r\). All increments are nonnegative, so (16) bounds \(b_{i+j}-b_i\) by \(kr-1-h\). The induction hypothesis gives
\[
 n-b_i\le T_k(h)+kr-1-h\le T_k(r-1)+kr-r=T_k(r).
\]
Here \(T_k(h)-h\) is nondecreasing on nonnegative integers. The argument only needed the strict inequalities along this orbit. \(\square\)

This quantifies the earlier [sliding-window concavity](../../../LeanCH/DATG/CayleyPBAndL03.lean#L1454). For example it excludes every graph with \(n>1+(k-1)\delta^+(\delta^+-1)/2\). It also gives a reverse constraint. For nonempty \(Y\) with \(N^-(Y)\ne V\) apply (15) to \(V\setminus N^-(Y)\), whose image avoids \(Y\). Thus \(r=|N^-(Y)|-|Y|\ge1\) and \(|N^-(Y)|\le T_k(r)\).

### Theorem 5.2. The outdegree floor

For a free graph satisfying the hypotheses of Theorem 5.1,
\[
                    \delta^+\ge4,\qquad k\ge9\ \Longrightarrow\ \delta^+\ge5 . \tag{17}
\]

**First bound.** At any root \(v\) let \(E_j=\{v\}\cup B_j^+(v)\) and \(y_j=|E_{j+1}|-|E_j|\) for \(0\le j<k\). Each \(E_j\) is proper since it misses a predecessor of \(v\), and its image is \(E_{j+1}\setminus\{v\}\). By (15), \(y_j\ge2\). Consequently \(n-|E_j|\ge2(k-j)\), so \(y_j\ge3\) whenever \(2(k-j)>k-1=T_k(1)\). In particular the outdegree is at least three. For \(k=2\) a vertex of degree three would give \(n\le1+T_k(2)=4\) but \(n\ge1+2k\).

For \(k>2\) the first two increments are at least three, so every \((k-1)\)-ball has size at least \(2k\). At a vertex \(v\) of degree three the singleton strict inequality forces \(|C_k(v)|\le 2k\). For each \(a\in O(v)\), \(B_{k-1}^+(a)\subseteq C_k(v)\), hence equality, \(a\notin C_k(v)\), and the first two increments at \(a\) are exactly three. Thus \(O(v)\) is independent and all its members have degree three. Applying this implication at \(a\) gives independence of \(O(a)\). By (15), \(|N(O(a))|>3\), disjoint from \(O(a)\). This contradicts \(|B_2^+(a)|=6\).

**A uniform growth lemma.** In any free graph of minimum outdegree at least four, independently of SSG, every root satisfies
\[
             |B_j^+(v)|\ge f(j)=\lfloor 7j/2\rfloor,\qquad 1\le j\le k. \tag{18}
\]
We give the details because the girth lost on contracting a vertex matters. The construction follows the first-layer contraction of [DATG 22, Lemma 2.4](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md). Here the new graph is controlled by a bound two horizons back.

Trim to four outgoing arcs everywhere, which can only decrease balls. Write \(X_j=B_j^+(v)\), \(A_1=O(v)\). The first bound is immediate. The two-step ball has size at least seven since some first neighbor sends to at most one of its three peers by oriented edge counting. More generally, under a cutoff at least three, a lower bound on outdegree of \(b\in\{2,3\}\) guarantees a two-step ball of size \(2b\) or larger. Choose \(b\) first neighbors. Their induced graph is acyclic by girth and has a sink, all of whose \(b\) exits avoid the chosen set and the root.

For the three-step bound at any cutoff at least three suppose \(|X_3|\le9\), and put \(t=|X_2|\ge7\). In \(X_2\) the minimum outdegree is at least \(4-(9-t)=t-5\), and the four first vertices retain four exits. Some indegree is at least three by summing degrees. That vertex, its predecessors and its internal two-step ball are disjoint by freeness, so \(t\ge1+3+4=8\). Now the internal minimum is at least three, yielding \(t\ge1+3+6=10\), impossible.

Induct on \(j\ge4\) simultaneously for all cutoffs at least \(j\). Suppose \(|X_j|\le f(j)-1\), and put \(F=X_{j-1},\ Z=X_j\setminus F\). Each \(b\in A_1\) reaches at least \(f(j-1)\) vertices in \(X_j\setminus\{b\}\) through \(j-1\) steps. It therefore misses at most \(f(j)-f(j-1)-2\le2\) other vertices. Among those missed are all its predecessors in \(F\), by girth.

Peel first-layer vertices having no predecessor in the remaining \(F\) until no such vertex remains. Write \(U\) for the peeled set. Any remaining first vertex misses every peeled point, because a path of length at most \(j-1\) from it stays in \(F\) before its final step and cannot first enter the peeled set. The same argument at the instant of the last removal shows that not all four can peel. The remaining first layer is acyclic since \(j\ge4\). Take a source \(a\) there. Its predecessors \(P\) in \(F-U\) are nonempty, outside \(A_1\), with \(|P|+|U|\le2\). Choose a source \(x\) of \(P\). No vertex of \(F-U-\{x\}\) sends to both \(x\) and \(a\), since it would itself be in \(P\).

On \(X_j-\{x\}\) redirect all arcs from \(F-U-\{x\}\) entering \(x\) into \(a\). This creates no collision or loop, and there were no arcs from there to \(U\). Give each peeled point four distinct successors in \((A_1\setminus U)\cup((X_2\setminus A_1)\setminus\{x\})\), possible since \(|U|\le1,\ |X_2|\ge7\). Give every point of \(Z\) precisely \(A_1\) as successors. The new minimum is at least four. By original distance labels a cycle through \(Z\) takes at least \(j\) steps, since it resets to label one and each other arc increases the label by at most one. A simple cycle avoiding \(Z\) avoids \(U\) and uses at most one redirection, because all enter \(a\). Expanding that arc adds one step at most. The new graph is therefore free at \(j-1\).

Its order is at most \(f(j)-2=f(j-2)+5\). The positive \((j-2)\)-ball at every vertex has size at least \(f(j-2)\) and avoids the root and its predecessors. Thus every indegree is at most four, forcing all indegrees to equal four and every such ball to exhaust everything except the root and its predecessors. Consequently \(|Z|\le1\), since distinct points of \(Z\) are nonadjacent and cannot reach one another within \(j-2\) steps by the layer labels. If \(U\) is nonempty its members can receive only from \(Z\), impossible. Otherwise a first-layer vertex other than \(a\) receives at most two old arcs and at most one from \(Z\), also impossible. This proves (18).

Finally at a vertex of degree four the singleton bound gives \(|C_k(v)|\le3k\), while it contains the \((k-1)\)-ball of any successor. For \(k\ge9\), \(\lfloor7(k-1)/2\rfloor>3k\). This proves (17). \(\square\)


### Theorem 5.3. A quotient obstruction with incomplete joins

Partition into at least two nonempty cells \(V_i\), and let \(Q\) record the intercell arcs. Suppose \(Q\) is free at \(k\), each cell has positive internal indegrees and every arc \(i\to j\) of \(Q\) gives every vertex of \(V_j\) at least one predecessor in \(V_i\). Let \(s_i=|V_i|\), \(U_S=\bigcup_{i\in S}V_i\). Then
\[
 \mathcal M_k(U_S)=
 s(B_{k,Q}^+(S)\setminus S)-k\,s(N_Q(S)\setminus S). \tag{19}
\]
Indeed one step gives exactly the cells of \(S\cup N_Q(S)\), and this operation is extensive. Its \(k\)-fold iterate is the shell union starting at step two. Substitution into the margin proves (19). Taking singleton cells, SSG would force the **strict** positive vector \(R_k(Q)s>0\). Thus a quotient satisfying weighted OAI excludes SSG on this host. In particular (7) on the quotient suffices by the uniform column test (3). This proves Gate 6 on the sparse examples of §3 even when cross edges fail to form modules.

Keep the free quotient on at least two cells, now permitting arbitrary free interiors. In each cell successively delete all current internal sources, stopping when the set stabilizes or becomes empty. Require every nonempty remaining set, including the initial one, to send onto every vertex of each target cell. Full joins suffice. Define
\[
 r_j=|B^-_{k,Q}(j)|-k d_Q^-(j),\qquad
 e_j=|\{i\to j:\ j\notin C_{k,Q}(i)\}| .
\]
If \(r_j\ge\max(0,e_j-(k-2))\) for every \(j\), then SSG fails.

**Proof.** In one cell let \(U_t\) be the remaining set, \(a_t=|U_t|-|U_{t+1}|\). Its internal image equals \(U_{t+1}\). Indeed no previously deleted source receives from a surviving vertex. The internal margin of \(U_t\) is therefore at least \((k-1)a_t-a_{t+1}\), using the second image. Some nonempty stage has margin at least \((k-2)a_0\). If \(a_0=0\) the initial set works. Otherwise take a stage with maximal \(a_t\), which is positive. Select such a set in every cell.

In its external margin a selected set in \(i\) gets all cells corresponding to quotient walks of lengths \(2,\ldots,k\). On an arc \(i\to j\) missing such a walk it still gets every nonsource of \(V_j\) by one external and one internal step. No external walk can return to \(i\). Thus the sum of the selected margins is at least
\[
             \sum_j\big[r_j s_j+(k-2-e_j)a_0(j)\big]\ge0 . \tag{20}
\]
Each selected set is nonempty and proper, proving the assertion. \(\square\)

For the quotient with steps \(1,\ldots,h\), \(l>kh\), one has \(r_j=0,\ e_j=1\) since offsets \(2,\ldots,kh\) admit lengths from two through \(k\). Thus (20) works for \(k\ge3\) even with this condition on the remaining sets. For \(k=2\) this particular use of (20) lacks the source credit. Formula (19) works at every cutoff for positive internal indegrees.


## 6. Two weighted certificates from walk continuations

We distinguish the capacity of a first neighbor from the amount routed through its continuations. The discrepancy has an exact quadratic cost. This allows some branches to carry less than their own mass. It also lets other branches pay for excess indegree in the forward test.

Use one strictly positive vector \(p\) on the graph, with total \(P\). At root \(v\) choose a direction and write \(S=I(v)\) in the **backward test** and \(S=O(v)\) in the **forward test**. Reserve the full capacities \(p_u\) of \(u\in S\). For each \(u\in S\) distribute positive total mass \(m_u\) on walks of the form
\[
              v,\ u,\ z_2,\ldots,z_q \tag{21}
\]
in the chosen direction. Require every \(z_i\) to lie outside \(S\). Charge the assigned mass at each of the \(q-1\) later vertices. Their combined charges over all branches at this root must be at most their respective \(p_z\). Capacities restart at each root. An empty \(S\) gives empty sums. Put \(s=p(S),\, m=\sum m_u,\, i=p(I(v))\). The two tests are as follows.

| Test | Orientation of (21) | Required at every root |
|---|---|---|
| **B** | Backward | \(\displaystyle H=\sum_{u\in S}p_u^2/m_u\le s\) |
| **F** | Forward | \(\displaystyle H\le s,\qquad s+(q-1)m\ge qi\) |

These are finite convex feasibility tests. Normalize \(P=1\). The first bound is equivalently the existence of \(h_u\ge0\) with \(p_u^2\le h_um_u\) and \(\sum h_u\le s\), by choosing \(h_u=p_u^2/m_u\). Convexity of the quadratic-over-linear expression follows by Cauchy–Schwarz applied to a convex combination. Positivity can be checked by maximizing a common lower bound on \(p\). One need only specify the initial branch amounts and flows between successive time layers respecting the listed restrictions. Conservation gives a walk distribution by successively extracting paths of positive flow and subtracting their minimum edge mass, removing at least one positive entry at each extraction. The vertex capacities are shared across **all** times. When \(m_u=p_u\), the backward construction is ordinary capacitated walk packing. [DATG 34, Theorem 6](../astra_datg34_directed_incidence_hopf_algebras_and_chromatic_symmetric_allq/report.md) uses prescribed first masses and shortest-rank chains. Here the first masses can change and there is no shortest-rank restriction.

### Theorem 6.1. Soundness and losses

Test B supplies a weighted OAI dual. Test F supplies a weighted PB dual, hence also unweighted PB. Either gives \(v_q\le1\), explicitly by the row law \(p/P\).

**Proof.** The fundamental identity at each root is
\[
           m-s=(s-H)+\sum_{u\in S}\frac{(m_u-p_u)^2}{m_u}\ge0. \tag{22}
\]
Let \(B(v)\) denote the corresponding positive \(q\)-ball and let \(U_v\) be its unused capacity, after the first reservations and continuation charges. All charged points lie there. Since no walk repeats a point,
\[
 p(B(v))=U_v+s+(q-1)m\ge qi,\qquad
 L_v=P-p_v-qi=p(V\setminus(\{v\}\cup B(v)))+U_v+s+(q-1)m-qi. \tag{23}
\]
For B the last difference is \((q-1)(m-s)\). For F it is the second test inequality. Thus (3) applies, and for all \(w\ge0\)
\[
             w(V)-\min_x(M_qw)_x\ \ge\ P^{-1}\sum_v L_v w_v. \tag{24}
\]
This follows by averaging over \(p/P\). \(\square\)

### Theorem 6.2. Exact positive equality

For a graph with either certificate, the following are equivalent.

1. \(v_q=1\).
2. Some strictly positive probability input attains minimum row score one.
3. Every \(L_v=0\).
4. At every root the branches have \(m_u=p_u\), all non-root capacity is exhausted, and every positive walk in (21) is geodesic and closes by one more arc in its own orientation.

In this case every distinct pair satisfies
\[
 \partial(x,y)+\partial(y,x)=q+1,\qquad
 p(I(v))=p(O(v))=(P-p_v)/q . \tag{25}
\]
The unique optimal probability on **both** sides is \(p/P\), and both tests then work. In particular the positive equality inputs without normalization are exactly the positive multiples of \(p\).

**Proof.** At value one choose an optimal probability \(w\) by compactness. The positive row law and (24) force every row to equal one. The integer matrix \(M_q\) is the identity modulo \(q\), so its determinant is one modulo \(q\) and every coordinate of \(\operatorname{adj}(M_q)\mathbf1\) is one modulo \(q\). Thus \(M_q^{-1}\mathbf1\) has no zero coordinate and \(w>0\). Now (24) forces all \(L_v=0\). A positive equality input also directly gives value one by soundness.

Assume all \(L_v=0\). Equation (23) gives exhaustion and full ball coverage. For B it gives \(m=s\) and (22) forces \(m_u=p_u\). For F it gives \(qi=s+(q-1)m\ge qs\), so \(i\ge s\) at every vertex. The identity \(\sum_v p_v p(I(v))=\sum_v p_v p(O(v))\), obtained by counting each arc with the product of its endpoint masses, gives equality everywhere. Again (22) gives the branch identities.

Thus every position \(1,\ldots,q\) carries the same total mass \(s\) at this root. In the test orientation let \(D_v(x)\) be distance from \(v\). Position \(j\) carries vertices at distance at most \(j\). Exhaustion therefore yields
\[
 \sum_{x\ne v}p_x D_v(x)\le s\,q(q+1)/2=(P-p_v)(q+1)/2 . \tag{26}
\]
Multiply by \(p_v\) and sum. The left side, paired over unordered pairs, is at least the summed right side since each round trip costs at least \(q+1\). Equality follows everywhere. Positive \(p\) forces every round trip to cost exactly \(q+1\), and all used walks realize every position at its actual distance. Their last vertices are exactly the opposite neighbors, using (25)'s distance identity and exhaustion. They have total mass \(s\) and close the walks. This proves (25) and condition 4.

Conversely condition 4 gives all \(q\) ranks with mass \(s\), and all last vertices send to the root in the test orientation. Any opposite neighbor has distance at least \(q\) by freeness, so it occurs only in the last rank. Thus (25) holds and \(M_qp=M_q^\top p=P\mathbf1\), proving equality. Any optimal input must then equalize all rows by positivity, and any optimal row law must equalize all columns by pairing with the positive input. Invertibility proves uniqueness. Finally traverse each completed circuit from the same root in the other test direction. The old last masses are the new first masses, and the remaining vertices have distance at least two in the new direction by the round-trip identity. This gives the other test. \(\square\)

**Attainment.** On the cycle power of order \(qd+1\) and steps \(1,\ldots,d\), take unit capacities and the paths of §3 with either sign. They exhaust all other vertices, and offset \((q-1)d+b\) returns by step \(d+1-b\). Each step number is the minimum possible because a step covers at most \(d\) units before wrapping. Theorem 6.2 applies.

### Why variable branch mass matters

Draw the graph in the direction of the walks, and take its reversal for test B. Use \(2q+3\) cyclic layers with nine lanes \(0,\ldots,8\). Include the lane-preserving arcs to the next layer, and make the interface leaving layer \(q+1\) complete. Add vertices \(u,v\) in layer one. The layer-zero lane-zero vertex \(x\) now sends to \(u,v\) and the four ordinary lanes \(0,1,2,3\) of layer one. Each of \(u,v\) sends only to lane eight in layer two. The four ordinary lanes \(j=0,\ldots,3\) in layer one also send to \(j+4\) in layer two. The graph is strong by the complete interface and is free by the layer count.

Use \(p=1\). At \(x\) prescribe \(m_u=m_v=1/2\) and mass two on each of the other four branches. The first two share lane eight and the other four each use their two exits with unit mass. Continue along the lanes. The cost is \(2\cdot2+4/2=6=s\). At all other roots use unit branch masses and preserve ordinary lanes after the first step. Only \(x\) can have either added vertex as first step. This proves B on the reversal, while prescribed unit first masses at \(x\) violate the single unit capacity at lane eight. The comparison is at the **same capacity vector**. The next separation excludes every positive capacity vector for the losing test.

## 7. Opposite strict separations on prime graphs

### Theorem 7.1

For each \(q\ge2\) there are infinitely many strong, prime, two-sided irregular, nonnormal free graphs passing F and failing B, and infinitely many passing B and failing F. On **each** graph the uniform CH dual and both uniform ball duals fail. Each winning certificate has strictly positive column slack.

**Construction.** Fix an even \(r\ge10\), let \(N=\binom r{r/2}\), and use \(l=2q+10\) cyclic layers of 17 lanes indexed modulo 17. Write \(t=q+5\). Initially a vertex \((i,j)\) sends into layer \(i+1\) with lane increments
\[
 J_i=\begin{cases}
 \{0,4,8\}&i=1,\\
 \{0,3,6\}&i=3,\\
 \{0,1,2\}&\text{otherwise}.
 \end{cases} \tag{27}
\]
Let \(y=(1,0),\ v=(2,0),\ X=\{(0,15),(0,16),(0,0)\}\). Add the three shortcuts \(X\to v\). In particular \(y\to v\) and \(I(y)=X\subset I(v)\).

Replace lanes zero and one in layer \(t\) each by \(N\) vertices indexed by the half-sets \(S\subseteq[r]\). Replace lanes zero and three in layer \(t+1\) each by \(r\) vertices indexed by \([r]\). Keep every old incidence complete between replacement classes except for this one prescription. A half-set vertex of either lane sends to all the ordinary targets in lanes one and two and precisely to
\[
                (t+1,0,j)\ \ (j\in S),\qquad
                (t+1,3,j)\ \ (j\notin S) . \tag{28}
\]
Call the result \(G\). Give each original lane total mass one, divided equally among its vertices. Then
\[
 n=17l-4+2r+2N,\qquad P=17l,\qquad
 p(I(w))=3+3[w=v],\quad p(O(w))=3+[w\in X]. \tag{29}
\]
Indeed each large source sends mass one to the labelled targets combined. Each labelled target receives half of each of two source masses, replacing one full source. Other altered incidences are complete, and the shortcuts give the displayed extras.

**Structure.** A walk of at most \(q\) steps advances between one and \(2q<l\) layers and cannot close. All vertices have an ordinary next and previous layer incidence. Away from the replacements there are at least two successive standard interfaces, and one can traverse a whole turn advancing lane by one at each standard interface and zero at each exceptional interface. At \(t\) this rule uses the untouched targets one and two from the large sources, while the two labelled targets are reached from ordinary sources. Thus every required lane transition in this rule is complete. Varying the increment at one untouched standard interface between zero and one changes the net shift by one. Repeating whole turns from a fixed ordinary layer realizes every residue modulo 17, since sums of 16 such binary choices cover all residues after a fixed translation. Every vertex can reach that layer and be reached from it by following or reversing ordinary incidences. This proves strength.

A proper nonempty module has an outside entrance and exit by strength. If it meets two layers, an outside vertex sending to both forces the pair of layers to be \(\{1,2\}\), whereas an outside vertex receiving from both forces \(\{0,1\}\). Hence the module lies in one independent layer and every pair of members must have identical in- and out-neighborhoods. Ordinary distinct lanes can be distinguished by their consecutive-layer incoming lane sets, which are translates of a proper nonempty set modulo the prime 17. This also distinguishes the two large source lanes. In the single layer \(t+1\) affected by (28), use outgoing lane sets instead. Within a large source lane distinct half-sets are distinguished by (28). Within either labelled target lane different indices are distinguished by a half-set containing exactly one. Thus no nontrivial proper module exists, exactly the [Lean prime condition](../../../LeanCH/DATG/OAIAndMinimalCE.lean#L1811).

A common immediate predecessor of the two large source lanes sends to at least \(2N\) vertices. A common target in lane one or two receives from at least \(2N\). Ordinary degrees elsewhere include three in each direction. An ordinary common target has outdegree three and indegree at least \(2N\), so the diagonals of \(AA^\top\) and \(A^\top A\) differ. Both degree sequences vary and normality fails. Furthermore
\[
                 q(2N)>n-1 . \tag{30}
\]
In fact \(2N(q-1)>34q+165+2r\) holds at \(q=2,r=10\), increases in slack with \(q\), and \(N\) more than doubles when \(r\) increases by two since the ratio is \(4(r+1)/(r+2)>2\). This proves (30). The uniform dual column load exceeds one in both orientations. Since the positive balls have at most \(n-1\) points, both uniform tests in (3) fail as well.

**The forward flow on \(G\).** At any root outside \(X\cup\{v\}\) put \(m_u=p_u\) on all first neighbors. From there follow the complete lane permutation described above, using increment one on standard interfaces and zero on the others. Distribute into each target lane proportionally to its vertex masses. Incoming lane mass never exceeds one by injectivity of the lane permutation, and times use distinct layers. Thus all capacities hold.

At \(x\in X\) there are three first branches in layer one and the branch \(v\) in layer two. Give each mass one. Send the layer-one branches by increment four into layer two. Their landing lanes belong to \(\{2,3,4,5,6\}\), all distinct and avoiding zero. Continue them and the \(v\)-branch along their own lanes by increment zero. They stay away from the replacement region for these \(q\) steps. Their layers can overlap in time, but their lane sets cannot. Here \(s=m=4,\ i=3\).

At \(v\) give each of its three first branches mass three. From lanes \(0,1,2\) in layer three, send one unit by each of \(0,3,6\), reaching nine different lanes. Continue by increment zero. These paths also avoid the replacements. The harmonic cost is one and \(s+(q-1)m=3+9(q-1)\ge6q=qi\). At every remaining root \(s=m=i=3\). This proves F. The same flows give B on \(G^{\rm rev}\), since their drawing direction is now backward. Formula (29) gives \(p_w+q\max(p(I(w)),p(O(w)))\le 1+6q<P\), so both winning CH bounds are strict even for inputs with zeros.

**Impossibility in the other direction.** At \(v\) in \(G\), a backward walk through \(y\) must next use \(X\subset I(v)\). That violates the reservation in (21), although \(p_y>0\) requires positive continuation mass. Thus B fails for every positive \(p\). The same obstruction excludes F on the reversed graph. Varying the even integer \(r\) gives unbounded orders. \(\square\)

| Graph | B | F | Uniform CH dual | Uniform PB and OAI duals |
|---|---|---|---|---|
| \(G\) | impossible | strict CH bound | fails | both fail |
| \(G^{\rm rev}\) | strict CH bound | impossible | fails | both fail |
| Tight interval power | equality | equality | equality | both tight |

Failure of a restricted certificate does not refute the corresponding unrestricted matrix inequality.


## 8. Exact replay and scope of the finite checks

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg101_unweighted_pbk_ssg_maxtaustar_strike14_allq/verify_astra_datg101.py
```

The literal command passed. A repeat timed with GNU `/usr/bin/time`, with the same environment and interpreter arguments, returned **exit 0, 0 warnings, 14.99 seconds elapsed, 21,004 KiB peak RSS**. No `__pycache__` directory existed in the output tree before or after verification. The code uses standard-library integer arithmetic and `fractions.Fraction`. Matrix elimination and the Gibbs normalization divide rationals. Spectral inequalities are checked by positive vectors, with no numerical eigensolver.

| Panel | Range and check | Observed |
|---|---|---:|
| Arc bound | \(3\le g\le14,\ 0\le c-g\le10\), girth and equality in the ear count | 132 graphs |
| Orbit descent | All three states of every unordered pair on four labels, positive indegrees, \(2\le k\le9\). No girth restriction in this lemma | 976 graph–horizon pairs, 9,100 triggered seeds |
| Source deletion | \(3\le k\le12,\ 1\le h\le4,\ l=kh+2\), complete interfaces, three types of interiors | 40 quotient graphs |
| Switched rings | \(2\le k\le8,\ d\in\{5,6,9\}\), each root in both directions | 4,168 reconstructed packings |
| Sparse interfaces | \(2\le k\le12\), direct walks at every root, PB and every single-cell SSG margin | 2,860 vertices |
| Circular joins | \(2\le k\le8,\ h\in\{2,3,5\}\), both size patterns, explicit packing and one subset witness each | 42 graphs |
| Directed Gibbs | Pure size pattern, \(u=1,1/2,1/(2n)\), rational positive-vector comparison and the deficient row at the last value | 63 comparisons |
| Prime separations | Every root, both directions as in §7, including the forbidden continuation | 6 pairs |
| Pooled and tight tests | \(2\le q\le15\), pooling and tight powers at \(d=1,2,5\) | 14 pooled, 42 tight |

For the source-deletion panel the three interiors repeat by index modulo three. The first is a chain of two vertices feeding a \((k+1)\)-cycle. The second has arcs from \(0,1,2\) to 3 and from \(3,4\) to 5. The third is a singleton. The script chooses a maximum-source stage separately in each cell and evaluates (20) from the exact images. For the circular-join panel the pure pattern is that of §4. The second uses
\[
 l=h(h+1)(\lfloor k/(h+1)\rfloor+1),\qquad
 s_i=k+[i\equiv0\bmod(h+1)]+[i\equiv0\bmod h].
\]
Internal cycles occur at indices divisible by \(h+1\). Each preceding or following \(h\)-window contains one extra unit from the period-\(h\) term, so double regularity persists with \(d=hk+2\). Cell zero minimizes both window sums and has an internal cycle. Its margin is nonnegative since it reaches itself and the first \(kh\) cells in the shell union, and each successive \(h\)-window has mass at least that of the first. The same reasoning applies to the pure pattern. No general mixed-period spectral claim is inferred. For the pure pattern, cyclic shifts by \(h+1\) cells and internal rotations preserve distances and the test vector, so one kernel row per type suffices.

| \(q\) | \(r\) | \(n\) | Maximum outdegree | Maximum indegree |
|---:|---:|---:|---:|---:|
| 2 | 10 | 758 | 505 | 505 |
| 5 | 10 | 860 | 505 | 505 |
| 8 | 10 | 962 | 505 | 505 |
| 12 | 10 | 1,098 | 505 | 505 |
| 20 | 10 | 1,370 | 505 | 505 |
| 2 | 12 | 2,106 | 1,849 | 1,849 |

The linkage replay uses unit arcs throughout, which suffice since no path can share a non-root vertex. It extracts the actual suffixes and checks every adjacency and every pairwise disjointness constraint by a common used-vertex set. The prime check uses the necessary layer-pair condition proved in §7 and distinct neighborhood pairs within layers. It checks the flow by conserving branch mass at each step and accumulating loads across times, then independently computes the ball inequalities by breadth-first search. These checks are finite reproducibility tests of the constructions. The unbounded conclusions come from the proofs.

## Final. Closure scorecard

| Target | Established here | Still open here |
|---|---|---|
| Gate 4 | Local cyclic-component criterion with variable degrees, arbitrary sparse interfaces as in §3, and weighted PB on test F | Unrestricted unweighted PB and the unrestricted additive game |
| Gate 6 | Orbit bound (15), minimum outdegree (17), incomplete interfaces and source deletion (19)–(20) | Excluding SSG for all positive-indegree free graphs |
| Gate 8 | Integral packing via (5), including connectivity-one families for every \(d\ge5\), sparse transfers, unequal complete circular joins, and fractional lifting | Every doubly regular graph, including arbitrary degree five |
| Doubly regular Gibbs–Perron | All-root fractional saturation and directed periodic shell mixtures of Theorem 4.2, with equality | General doubly regular graphs without these hypotheses |
| Weighted CH | Two explicit quadratic continuation tests, common equality characterization and strict two-way separation | Necessity of either sufficient test is neither used nor true, by §7 |

No counterexample to any of the three gates or to doubly regular Gibbs–Perron is claimed. The example with a deficient Gibbs row refutes a pointwise sufficient inequality only. No multiplicative PB result is used.

**One next falsifiable target.** In every graph of minimum outdegree at least five, free at \(K\ge5\), test whether
\[
              |B_j^+(v)|\ \ge\ \lfloor9j/2\rfloor
           \qquad (1\le j\le K,\ v\in V). \tag{31}
\]
A single rooted ball can refute (31). If true, it excludes SSG with minimum outdegree five for \(k\ge11\), since the successor ball would have size at least \(\lfloor9(k-1)/2\rfloor>4k\) and the singleton shell union at a degree-five vertex has size at most \(4k\). The exact obstruction to repeating (18) is that after one deletion the two-horizon difference nine allows indegree six in the contracted graph. Minimum outdegree five no longer forces equality of all indegrees.


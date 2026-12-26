# Small cuts, four-cycle opposites and weighted return probabilities

**Wave 4, Slot 4.** All graphs are finite, nonempty and oriented. Arcs are tail rows of \(A\). A \(q\)-free graph has no directed cycle of length at most \(q\), equivalently no positive closed walk that short. Write \(d=\delta^+\), \(n=|V|\), \(O(x),I(x)\) for the two open rows. Literal CH asks for \(n\ge qd+1\). The weighted inequality is \(t_q(w)=\min_x(w_x+q w(O(x)))\le W=\sum_xw_x\) for nonnegative weights.

## Results

* **At connectivity \(d-1\), the order \(5d\) is excluded without degree balance.** A small fragment forces a sink in each neutral vertex's internal row. A third-ball bound then makes every neutral vertex have more neutral predecessors than neutral successors.
* **At connectivity \(d-2\) and cutoff three**, a failure needs at least eight times as many high vertices as maximal cliques in the high subgraph. In particular clique number at most seven suffices.
* **At cutoff three without a connectivity assumption**, §3 gives two exact couplings with the backward packing, a signed average test on four-cycle opposites and a sufficient condition involving a path of length two in each sinkless row. At most three missing pairs per out-neighborhood suffice at every degree. A four-vertex count rejects the \(80/233\) relaxation even without testing for a sink.
* **For every \(q\ge3\)**, §4 extends the weighted pair test. Section 5 bounds the weighted minimum score directly by probabilities of repeated reaches. At four the odd-return test succeeds on a graph failing both the earlier odd-mass bound and the new pointwise test.

These are mathematical proofs, with finite checks in [verify_astra_w4_4.py](verify_astra_w4_4.py). We use [W3.1](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md), [W3.2](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md) and [W2.5, §§1–3](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md). The packing identity called Eq. (6) in the mission is W3.2 **(2)**. Its last summand \(L\) counts selected strict seconds. The transitive triangles rooted at \(x\) are the arcs of \(D[O(x)]\). In W3.2 itself (6) evaluates a construction. The small-degree theorems there use \(q=3,4\).

## 1. Excluding the last order at five

Put \(\Gamma X=X\cup O(X)\), \(\partial X=\Gamma X\setminus X\), \(b(X)=|\partial X|\), \(B_j(v)=\Gamma^j\{v\}\). Connectivity at least \(k\) means \(b(X)\ge k\) whenever \(X\ne\varnothing\) and \(\Gamma X\ne V\). This is invariant under reversal by exchanging the two sides of a separating cut. A fragment has equality and proper expansion. Its exterior \(V\setminus\Gamma X\) is a reverse fragment since its reverse boundary is contained in the same separator. Minimality means inclusion-minimality. We use
\[
 b(X\cap Y)+b(X\cup Y)\le b(X)+b(Y).                                      \tag{1}
\]
This follows by expanding the union and intersecting the expansions. Equality requires \(\Gamma(X\cap Y)=\Gamma X\cap\Gamma Y\). Even with full expanded union one can use \(b(X\cup Y)\ge k\) if the union itself misses at least \(k\) points. A nonsingleton minimal fragment has an internal predecessor at every vertex, by deleting a vertex without one. In a forward fragment at \(k<d\) everyone has an internal successor.

**Theorem 1.** If \(D\) is 5-free and \(\kappa(D)\ge d-1\), then \(n\ge5d+1\).

**Reduction to small fragments.** The cases \(d=0,1\) follow by nonemptiness and by following successors. Set \(k=d-1\). Use W3.1 Theorem 3 and §§3.3–3.4. Under failure they give \(n=5d\), every minimal forward fragment has size at least \(d+1\), and each two-ball has size at least \(2d+1\). In particular every indegree lies in \([d-1,d+1]\), since the next two increments are at least \(k\) and the fourth ball avoids the in-row. Call the three types low, neutral and high in increasing order. There is a high, since otherwise degree sums force both degrees \(d\) and W3.1 §3.4 applies. The number of lows is at most the number of highs.

For a high \(x\), counting the fourth ball and \(I(x)\) forces \(|B_2(x)|=2d+1\) and both remaining increments \(k\). Therefore \(A_x=B_2(x)\setminus\{x\}\) is a fragment of size \(2d\). Deleting \(x\) loses at least \(x\) in the expansion by girth, and the boundary cannot decrease. Assign \(x\) to a minimal fragment \(F\subseteq A_x\). Distinct assigned fragments are disjoint. Indeed for two intersecting ones the union has size at most \(4d-1\), so (1) forces fragment intersection and hence equality.

Write \(|F|=d+p\), \(1\le p\le d\), and let \(X_F\) be the highs assigned to it. We claim
\[
                         |X_F|\le d-p+2.                                  \tag{2}
\]
Indeed \(\Gamma^3F\) misses \(X_F\) since every assigning root reaches all of \(F\) in at most two steps. Three increments of at least \(k\) give \(d-p+3\). Equality would make \(X_F\) the full exterior of the fragment \(\Gamma^2F\). Take a minimal reverse fragment \(J\subseteq X_F\). In the reversed orientation every vertex there has outdegree \(d+1\) and indegree at least \(d\). Every such vertex has a predecessor outside \(\Gamma^- J\), since the total degree is at least \(2d+1\) and \(|\Gamma^-J|-1\le2d\). There is also an internal predecessor by minimality, as singletons cannot qualify. Intersect the reverse balls of radii zero through three at \(v\in J\) with \(J\). Each intersection is proper in \(J\) by the internal predecessor. Each expanded union misses the external predecessor. Thus (1) forces every increment at least \(d\), which together with the root and its reverse in-row exceeds \(5d\). This proves (2).

**The constraint within \(F\).** Fix one assigning root \(x\). For \(v\in F\) and \(0\le j\le2\), \(B_j(v)\cup F\subseteq B_4(x)\), missing \(I(x)\). The intersection misses an internal predecessor of \(v\) and contains \(v\), so its boundary is at least \(d\). By (1) the first three increments at \(v\) are at least \(d\). In particular \(F\) has no highs. If \(v\) is neutral the first three increments must be \(d\) and the fourth \(k\). More generally if the fourth is \(k\), then
\[
 |B_3(v)\cap F|\le
 \begin{cases}
 p-1 & v\text{ neutral},\\
 p & v\text{ low}.
 \end{cases}                                                              \tag{3}
\]
In fact \(B_3(v)\) and \(F\) are fragments whose intersection is proper in \(F\). Hence the union has boundary at most \(k-1\), full expansion and size at least \(4d+2\). The bounds follow from \(|B_3(v)|\le 5d-d^-(v)-k\). Any vertex of \(F\) with a predecessor outside \(\Gamma F\) has all four increments at least \(d\) by the same intersection argument with \(j=3\).

Call a nonempty proper subset of \(F\) tight if its boundary is \(d\). Write \(O_F(v)=O(v)\cap F\). Whenever \(b(B_1(v))=d\), (1) gives tightness of \(P_v=F\cap B_1(v)\), and deleting \(v\) gives tightness of \(O_F(v)\).

**Sink lemma.** Every tight set contained in \(O_F(v)\), \(v\in F\), has a sink.

Suppose otherwise and take a minimal sinkless tight set \(A\) there. Every \(u\in A\) has a predecessor in \(A\), since removing a source preserves sinklessness and cannot increase the boundary. We construct a proper tight subset \(P\) of \(A\) containing \(\{u\}\cup O_A(u)\).

* If \(b(B_1(u))=d\), intersect \(A\) with \(P_u\). Both are tight and their union misses \(v\) by no digons. Apply (1).
* Otherwise the second increment exceeds \(d\), so the fourth must be \(k\). Intersect \(A\) with \(B_3(u)\). The expanded union misses \(v\), since \(v\to u\) and \(v\) sends to all of \(A\). Apply (1) with the lower bound \(k\) for the union.

Both intersections miss the internal predecessor. Each resulting \(P=P(u)\) therefore has a sink by minimality of \(A\).

Choose \(u\) minimizing \(r=|O_A(u)|\) in \(A\). A sink \(z\) of \(P(u)\) has \(O(z)=\partial P(u)\) by the degree floor. Consequently \(O(u)\setminus A\subseteq O(z)\setminus A\). Minimality of \(r\) gives equality of these exterior rows, of size \(d-r\), and \(|O_A(z)|=r\). Repeat with \(z\). The union of the successive \(P(u)\)'s has boundary at most \(d-r\), since each step's successors outside its set are in the common exterior row or the next set. This nonempty union lies in \(A\subsetneq F\), contradicting the boundary floor \(d\) since \(r>0\). This proves the lemma.

**Finish.** By disjointness, (2) and degree sums, some assigned \(F\) has low count \(L_F\le d-p+2\). Let \(Z\) be its neutral set, \(T=\partial F\). For \(v\in Z\) all predecessors lie in \(\Gamma F\) by the observation after (3). Put \(\tau=|I(v)\cap T|\), \(r_v=|O_F(v)|\). The tight set \(O_F(v)\) has a sink \(y\). No successor of \(y\) belongs to \(I(v)\) by triangle exclusion, so \(|O_F(y)|\ge d-(d-1-\tau)=1+\tau\). These successors in \(F\) avoid \(P_v\). Hence
\[
  2+r_v+\tau\le |B_2(v)\cap F|\le p-1,\qquad
  d^-_Z(v)\ge d-\tau-L_F\ge p-2-\tau>r_v\ge d^+_Z(v).
\]
Summation forces \(Z=\varnothing\).

Now \(d+p=L_F\le d-p+2\), so \(p=1\). Every \(v\in F\) has an internal successor. Thus (3) excludes a fourth increment \(k\) at any of them. Counting forces all four increments exactly \(d\). Each \(P_v\) and \(O_F(v)\) is tight. Choose \(v\) minimizing \(r=|O_F(v)|\) and take a sink \(y\) of \(O_F(v)\). Its \(d\) successors avoid \(P_v\), so are exactly \(\partial P_v\). As in the sink lemma the exterior rows agree and the minimum repeats. The union of the successive \(P_v\)'s now has boundary at most \(d-r\), whence \(r=1\) by connectivity. We obtain a cycle of length at least six all sending to the same \(T\) of size \(d-1\). Then \(\Gamma^4T\) avoids the cycle and \(n\ge6+5(d-1)>5d\). \(\square\)

The neutral-set contradiction could alternatively use [Chang, Feng and Zhao, Theorem 1.2](https://arxiv.org/pdf/2612.38920), since the minimum total degree in \(Z\) would be at least \(d+1-L_F\ge p-1\) and every closed two-ball has size at most \(p-1\). The proof above needs no such external result. For \(q\ge6\) the W3.1 upper bound \((q-3)d\) no longer makes the assigned minimal fragments disjoint by this size argument.

## 2. Adjacent highs at three

**Theorem 2.** Suppose \(D\) is 3-free, \(\kappa(D)\ge d-2\), \(n\le3d\). Let \(H_+\) be the vertices of indegree greater than \(d\), and let \(c\) count the maximal cliques in their underlying graph. Then
\[
                       |H_+|\ge 8c>0.                                    \tag{4}
\]
In particular a transitive tournament of at least eight highs is necessary. No degree pruning is used here.

Use W3.1 §3.5 up to and including its pair counts, without independence. We recall the input. There must be highs by §3.4 and degree sums, \(n=3d\), and every high \(x\) has degrees \((d^+,d^-)=(d,d+1)\). At \(k=d-2\), \(O(x)\) is a fragment. Distinct nonadjacent highs share neither a successor nor a predecessor. Indeed, writing \(j,l\) for the sizes of these two intersections and \(e\) for adjacency, \(j>0\) gives \(l+e=j+2\) and \(l>0\) gives \(j+e=l\). These follow by intersecting the forward and reverse row fragments as in W3.1. For an arc of highs, \(j\ge2\) by the internal outdegree in the first high's row, so \(l=j+1\). In particular the high neighbors in either direction form a transitive tournament.

Fix a minimal fragment \(F\subseteq O(x)\), put \(T=\partial F\), and write \(r_y=|O_F(y)|\ge2\), \(i_y=|I(y)\cap T|\), \(\delta_y=d-d^-(y)\) for \(y\in F\). Every \(P_y=\{y\}\cup O_F(y)\) misses an internal predecessor. Since the expanded union of \(F\) and \(B_1(y)\) misses \(x\), (1) gives
\[
 d-1\le b(P_y)\le b(B_1(y))\le d-1+\delta_y-(d^+(y)-d).
\]
In particular \(0\le\delta_y\le2\). Vertices with \(\delta_y=0\) are neutral and those with positive deficit are low. For the number \(s_y\) of other vertices of \(F\) nonadjacent to \(y\), we have
\[
 s_y\le1+\delta_y+i_y\le r_y-1+\delta_y.                               \tag{5}
\]
Indeed \(\Gamma F\cup B_2(y)\) has size at least \(|F|+d^+(y)-r_y+k\) and misses \(I(y)\setminus\Gamma F\). Also \(i_y\le k-(d-r_y)=r_y-2\).

**Claim.** \(\sum_{y\in F}\delta_y\ge8\).

Suppose the sum is at most seven. First, \(F\) cannot have at most seven vertices. For any vertex with \(r_y\ge4\), its internal row has at most one nonneighbor of \(y\) available for exits, since \(y\) has an internal predecessor. Exits to predecessors are forbidden by triangles. If \(r_y=5\), the row must have minimum internal outdegree at least two on five points, forcing a tournament, impossible. If \(r_y=4\), the row must be sinkless, hence a chordless four-cycle. Each member must send to the single available nonneighbor. That nonneighbor cannot send to the cycle or to \(y\), leaving at most one target. Larger \(r_y\) are impossible by size. Thus every internal row has size at most three and has a sink, forcing \(s_y\ge2\). Summing the resulting bounds on internal total degrees gives \(|F|=7\) and all \(r_y=2\) if \(|F|\le7\). In that case all send to all of \(T\), so \(\Gamma T\) and \(\Gamma^- F\) are disjoint by girth. Their sizes give \(3d\ge |F|+3k\), or \(|F|\le6\), impossible.

Consequently \(F\) contains a neutral vertex. For every neutral \(f\), \(P_f\) and \(O_F(f)\) have boundary \(d-1\) by the displayed bounds and deletion. Choose a minimal nonempty set \(A\subseteq O_F(f)\) of boundary \(d-1\). All nonempty proper subsets of \(F\) have boundary at least \(d-1\). Each vertex of \(A\) has an internal successor and, by minimality, an internal predecessor. If a neutral \(u\) lay there, \(A\cap P_u\) would have boundary \(d-1\) by (1), since the union misses \(f\). The intersection misses an internal predecessor, a contradiction. Thus \(A\) is all low and has size at least four. Two such minimal sets from any neutral vertices are identical or disjoint by (1), since their union misses every neutral. With at most seven low vertices there is just one \(A\), and **every neutral sends to all of it**.

Some \(a\in A\) sends to a vertex \(t\in F\setminus A\), since \(b(A)>|T|\). Such \(t\) is low and cannot send to a neutral by triangles. Suppose first that there are at most six lows.

* If \(|A|=4\), it is a chordless cycle. All four vertices send to the whole boundary of \(A\), so \(t\) cannot send back to any of them. At most one low target remains, impossible.
* If \(|A|=5\), \(t\) is the only extra low and sends to at least two vertices of \(A\). The set \(S=\{a\in A:a\not\to t\}\) contains those vertices and their successors in \(A\) by triangle exclusion. Each vertex of \(S\) has at least two successors in \(A\) because it misses a boundary target. Two distinct such targets of \(t\) cannot both have two successors within three points. Hence \(|S|\ge4\), giving at least nine arcs inside \(A\). A shortest cycle there is chordless of length at least four, costing at least two of the ten pairs. Larger \(A\) leaves no room for \(t\).

There remain seven lows, each of deficit one. For \(a\in A\), \(b(P_a)\le d\). Intersect \(P_a\) with \(A\). Their union misses every neutral since all neutrals send to \(A\). Thus \(b(A\cap P_a)\le d\) by (1), with equality by minimality of \(A\). Deleting \(a\) gives the same boundary for \(O_A(a)\). The local acyclicity lemma of W3.1 §3.2 applies within \(A\) at boundary \(d\). Taking sinks and iterating the minimum internal degree argument at the end of §1 gives a nonempty subset of \(A\) with boundary at most \(d-r\), where \(r=\min_{a\in A}|O_A(a)|\). Hence \(r=1\) and the resulting cycle is all of \(A\) by minimality. All its vertices send to all of \(\partial A\).

Now \(t\) needs two low successors outside \(A\), forcing \(|A|=4\). Write \(y,z\) for the two remaining lows. Only \(t\) of these three lows can receive from \(A\), since two such receivers could each send to at most the third low. Hence \(t\) sends precisely to \(y,z\) inside \(F\), and (5) gives \(s_t\le2\). The vertex \(y\) misses all four vertices of \(A\) by triangles and the preceding description. Thus \(r_y\ge4\) by (5). At least three successors of \(y\) are neutral. None can send to \(t\) by \(t\to y\), and \(t\) sends to no neutral. This contradicts \(s_t\le2\), proving the claim.

**Counting the maximal cliques.** Order a maximal high clique transitively as \(x_1,\ldots,x_h\). Its common outgoing row contains a minimal fragment. Indeed successive intersections through the penultimate vertex contain \(x_h\). Each nonempty intersection is a fragment by (1), since the union of the two sets has size at most \(2d\). For the final intersection use the at least two internal successors of \(x_h\) in the previous fragment. For a singleton just use its row. Distinct maximal cliques cannot have any common target across their two intersections, since the union would then be a clique by the nonadjacent-high property. Their minimal fragments are therefore disjoint. The claim and
\(\sum_{\rm low}(d-d^-(y))\le |H_+|\)
give (4). \(\square\)

**One step lower.** At \(\kappa\ge d-3\) we get \(n\ge3d-1\), with the same obstruction (4) at equality. First exclude the regular case at \(n\le3d-1\). If connectivity is at least \(d-2\), use W3.1 §3.4. Otherwise take a fragment at \(k=d-3\). By passing to the reverse exterior if necessary and then minimizing, take \(|F|\le(n-k)/2\le d+1\). Every vertex there has an exterior predecessor since \(|\Gamma F|-1<2d\), and also an internal predecessor. The preceding intersection with \(B_1(y)\) now gives \(d-2\le b(P_y)\le b(B_1(y))\le d-2\) for every \(y\in F\). The minimal subset argument inside \(O_F(y)\) at boundary \(d-2\) forces an all-low set, impossible. Thus there is a high. Its two-ball gives \(n\ge1+d+(d-3)+(d+1)\). At equality the highs again have degrees \((d,d+1)\), with both row fragments as before. In detail put \(k=d-3\). We still have \(n-k=2d+2\), and unions of two like rows have size at most \(2d+2\). Thus (1) for any intersecting pair gives the same pair counts by taking exteriors, of sizes \(l+e\) forward and \(j+e\) backward. The neutral-row argument in \(F\) uses boundary \(k+1=d-2\) in place of \(d-1\), since \(n-1-2d=d-2\). It again excludes highs from \(F\). An all-low \(F\) has internal minimum outdegree three, hence size at least eight (seven would require a tournament). If it contains a neutral, every minimal set \(A\) selected as above is all low and has internal minimum outdegree two, hence size at least seven by the small-order argument above. Under a budget of seven lows all neutrals therefore send to the same \(A\), leaving no target for a required arc from \(A\) into \(F\setminus A\). This proves (4) at the lower order too. At \(n=3d\), an indegree \(d+1\) no longer forces the two row fragments at this connectivity.

## 3. Missing pairs and four-cycle opposites

Here the graph is 3-free, of exact outdegree \(d>0\). A successful pruning to exact degree suffices for an order theorem. Write
\[
 a_{xz}=|O(x)\cap O(z)|,\quad c_{xz}=|O(x)\cap I(z)|,\quad
 M_{xz}=a_{xz}+c_{xz}+c_{zx}.
\]
Let \(\mathcal N\) be the ordered distinct nonadjacent pairs, \(D_x=D[O(x)]\), \(m_x=\binom d2-|E(D_x)|\), \(r_x=\delta^+(D_x)\). Strict second neighbors are \(N_x=O(O(x))\setminus O(x)\), reciprocal ones \(Q_x=\{z\in N_x:x\in N_z\}\). Put \(\mathcal X=\{(x,z)\in\mathcal N:z\notin N_x,\ x\notin N_z\}\). For \(x\to w\) write
\[
 s_{xw}=d-1-a_{xw}-c_{xw},\quad e_{xw}=|N_x\setminus(O(w)\cup I(w))|,
 \quad \ell_{xw}=|N_x\setminus(Q_x\cup I(w))|.
\]
Inside \(D_x\) the degrees of \(w\) are \(a_{xw},c_{xw}\). Thus \(s_{xw}\) counts its nonneighbors there and \(\sum_{w\in O(x)}s_{xw}=2m_x\). In the notation of W3.2,
\[
 B_x=\sum_{w\in O(x)}(s_{xw}-a_{xw}+e_{xw}),\qquad L=\sum_{x\to w}\ell_{xw}.
\]

### 3.1 Two exact couplings

Put \(V_0=\sum_x(d^-(x)-d)^2\), \(g=n(n-3d-1)\). Then
\[
\begin{aligned}
 (d+1)g &= V_0+4\sum_xm_x+\sum_{\mathcal N}(d+1-M_{xz}),\\
 dg &= V_0+\sum_x B_x+L+\sum_{\mathcal X}(d-a_{xz}).                    \tag{6}
\end{aligned}
\]
For the first, the sum of \(a\) over all pairs is \(nd^2+V_0\), and each directed two-step sum is \(nd^2\). Remove the diagonal \(M=d\), then the two orders of each arc with \(M=d-1-s\). For the second, W3.2 (2) gives the first three terms as \(dU_3\). Incomparable pairs lacking any common neighbor also have \(a=0\), so including all of \(\mathcal X\) gives exactly the remaining deficit in the reach count. In particular elimination of \(g\) gives
\[
 d\sum_{\mathcal N}(M-d-1)=4d\sum m_x-V_0
 -(d+1)\left(\sum B_x+L+\sum_{\mathcal X}(d-a)\right).                  \tag{7}
\]

For a stationary probability \(\mu\) of the uniform successor walk, write \([f]_R=\sum_{(x,z)\in R}\mu_x\mu_z f_{xz}\), \(\sigma=\sum\mu_x^2\), \(g_\mu=1-(3d+1)\sigma\), and \(K_{xz}={\bf1}_{z\in N_x}(2-{\bf1}_{z\in Q_x})\). The corresponding pair-weighted identities, keeping intersection sizes in **vertices**, are
\[
\begin{aligned}
 (d+1)g_\mu&=2[s]_A+[d+1-M]_{\mathcal N},\\
 dg_\mu&=[s-a+e+\ell]_A+[d-a]_{\mathcal X}+\mathcal R,\\
 \mathcal R&=[c-a]_A+
 \sum_{x\to w}\mu_x\sum_{z\notin I(w)}K_{xz}(\mu_z-\mu_w).               \tag{8}
\end{aligned}
\]
The first is W3.1 (10). In particular \([s]_A\) counts each missing pair \(\{w,u\}\) in \(D_x\) with weight \(\mu_x(\mu_w+\mu_u)\). For the second, stationarity gives \([1]_A=d\sigma\) and the all-pair mean of \(a\) is \(d^2\sigma\). Hence \(dg_\mu=[d-a]_{\mathcal N}-d\sigma-2[a]_A\). On comparable nonedges replace the two orders by the multiplicity \(K\), valid by symmetry of \(a\). Expand \(d-a_{xz}=\sum_{w\in O(x)}{\bf1}_{z\notin I(w)}\). Replacing \(\mu_z\) by \(\mu_w\) leaves the displayed difference. The count for fixed \(x,w\) is
\[
 \sum_{z\notin I(w)}K_{xz}=|N_x\setminus I(w)|+\ell_{xw}
 =d-a_{xw}+e_{xw}+\ell_{xw}.
\]
Use \(d-1=s+a+c\) to obtain (8). Neither the sign of \(\mathcal R\) nor uniform stationarity is assumed. If one weights the intermediate vertices as well, the relevant packing is instead W3.2 (15).

For \(p_{xw}=\min\{a_{xu}:u\in\{w\}\cup O_{D_x}(w)\}\), we have \(a_{xw}-e_{xw}\le p_{xw}\). Indeed each such \(u\) sends to \(d-a_{xu}\) strict seconds of \(x\) that cannot send to \(w\), at most \(d-a_{xw}\) of them in \(O(w)\). In particular a sink \(w\) has \(a_{xw}=0\), \(c_{xw}=d-1-s_{xw}\), forces \(|N_x|\ge d\), and makes the subtraction nonpositive at itself and all its predecessors in \(D_x\). A sink at every root proves CH by summing the layer bounds. More generally (6) suffices if \(\sum p_{xw}\le 2\sum m_x+V_0+L+\sum_{\mathcal X}(d-a)\), and (8) has the analogous test with \([p]_A\le[s+\ell]_A+[d-a]_{\mathcal X}+\mathcal R\), by \(n\sigma\ge1\).

### 3.2 A path forcing extra second neighbors

**Theorem 3.** It suffices that every \(D_x\) either has a sink or contains \(y\to u\to z\) with all three vertices of outdegree one in \(D_x\). In particular it suffices that \(m_x\le3\) for every \(x\). There is no upper bound on \(d\) or on individual common-successor sizes.

Indeed \(|N_x|\ge d-r_x\) by taking the external targets of a minimum vertex. Under failure put \(h=3d+1-n\ge1\). Counting the two-ball and in-row yields
\[
                       r_x\ge d-|N_x|\ge h+d^-(x)-d.                    \tag{9}
\]
Under the path hypothesis \(r_x\le1\), so degree sums force \(h=1\), all indegrees \(d\), all \(r_x=1\), and all \(|N_x|=d-1\). Take a displayed path. The three rows have identical external part \(N_x\). In \(D_y\) the vertex \(u\) sends to the entire remaining set \(N_x\). A minimum vertex \(w\) of \(D_y\) therefore lies in \(N_x\) (here \(d\ge4\) since \(D_x\) is sinkless). Its \(d-1\) external targets exhaust \(N_y\). But \(z\in N_y\) via \(u\), and \(z\to w\). This is a digon, proving the result.

To see the numerical corollary, take a terminal strong component in a sinkless row. Its shortest cycle is chordless and thus a four-cycle \(C\), using two missing pairs. In a nontrivial 3-free strong component no vertex can be adjacent to everyone, since its outgoing side could not send to its incoming side. If all outsiders are fully adjacent to \(C\), each sends to all of \(C\) or receives from all, by going around the cycle. No receiving outsider can send to a sending one. Strong connectivity then leaves just \(C\). If one contact with \(C\) is missing, there can be only one outsider, since any other would be universal. It has mixed contacts. When it receives once, three consecutive cycle vertices still have outdegree one. When it receives twice, label its unique successor \(0\) in cyclic order. It must miss \(1\), so the outsider, \(0,1\) form the required path. Terminality preserves these outdegrees in the row.

This condition permits arbitrarily many missing pairs as well. For instance a terminal chordless cycle with no extra internal exits works regardless of the rest of that out-neighborhood. A transitive chain of \(d-4\) heads over a terminal four-cycle has negative local minimum \(-(d-4)\) in W3.2 §2. The path argument uses the **next** row to handle simultaneous occurrences.

### 3.3 A signed average threshold

Write \(\mathcal C=\{(x,z)\in\mathcal N:c_{xz}c_{zx}>0\}\), the ordered opposite pairs of directed four-cycles. Outside \(\mathcal C\) on nonedges, \(M\le d\) by disjointness within one row.

**Theorem 4.** A sufficient condition for literal CH at three is
\[
 \boxed{\quad\sum_{\mathcal C}(M_{xz}-d-1)
       \ \le\ n(d+9)+V_0+|\mathcal N\setminus\mathcal C|.\quad}           \tag{10}
\]
The test admits positive average excess and uses no pointwise cap. In fact under failure
\[
 \sum_{\mathcal N}(M-d-1)\ge V_0+n\{(d+1)h+4f(h)\},\qquad
 f(r)=\sum_{i=1}^r\max(2,\lceil(i+1)/2\rceil),                            \tag{11}
\]
with strict inequality at \(h=1\).

For any 3-free graph with minimum outdegree \(r\), the missing pair count is at least \(f(r)\). For \(r=1\) use a shortest cycle. For \(r\ge2\) choose a minimum vertex. Its \(r\) successors contain a vertex with at most \((r-1)/2\) internal successors. That vertex has at least \(\lceil(r+1)/2\rceil\) other targets, all nonadjacent to the minimum vertex. Delete the minimum vertex and induct. In fact the count exceeds \(2r\) at \(r\ge2\). For \(r=2\), equality would leave a sinkless graph with just two missing pairs after deletion. Its terminal component is a chordless four-cycle, and every other vertex sends to the whole cycle by full adjacency and terminality. Every cycle vertex would have to send to the deleted vertex, leaving it no possible target by triangle exclusion. Induct using the cost of at least two at each further deletion.

Apply this bound in each \(D_x\). By (9), \(\sum r_x\ge nh\), and discrete convexity gives \(\sum m_x\ge nf(h)\). Substitution into (6) proves (11). Equality at \(h=1\) would give \(r_x\le1\) everywhere by the strict \(2r\) bound, hence \(r_x=1\) and \(m_x=2\) everywhere, contradicting Theorem 3. This proves (10). As a quantitative version, a cap \(M\le d+1+b\), \(b\ge0\), on opposites requires \(b(d-h)\ge (d+1)h+4f(h)+V_0/n\) in a failure, since \(|\mathcal N|=n(d-h)\).

For scale, in \(C_4[C_4]\) with full joins between consecutive cells, \(d=5,n=16\), every row consists of one head above a four-cycle, \(m_x=2\). Thus (6) gives signed excess \(8n\) on all nonedges and the pointwise \(d+1\) cap fails. Every nonedge is opposite (within a cell or between opposite cells), so (10) passes. More generally \(C_4[P_3(r)]\) with \(P_3(r)\) the power on \(3r+1\) consecutive residues with steps \(1,\ldots,r\), has \(d=4r+1\), order \(3d+1\) and \(m_x=(3r+1)r/2\). All nonedges are opposite. Thus the signed excess can be quadratic per root even at equality. The threshold (10) is sufficient only.

### 3.4 A four-vertex obstruction to the pair relaxation

Within a row write \(t_w=a_{xw}\). Let \(F_x\) count unordered nonadjacent pairs of successors of a vertex of \(D_x\), counted once per such center. Let \(b_j\) count triples in \(D_x\) having exactly \(j\) missing pairs. Then
\[
 \sum_w\binom{t_w}2=b_0+F_x
 =\binom d3-(d-2)m_x+b_2+2b_3+F_x.                                      \tag{12}
\]
Every complete triple is transitive and contributes once. The second equality counts incidences of missing pairs with triples. Thus a row moment loss \(2\binom d3+\binom d2-\sum t_w^2\) is at most \((2d-3)m_x\). The reversed identity holds for the internal indegrees \(c_{xw}\) too. These are compatibility tests on four vertices including the root.

Take W3.1 §2.3's \(d=80,n=233\) relaxation. The 40 arcs of each type have \((a,c)=(53,26),(26,53)\), reversed on incoming arcs in the sense of swapping the two directed path counts. The 72 nonneighbors have \((a,c,c^\top)=(0,45,45)\). The diagonal has \(a=80\). The listed ordinary row sums and square sums of \(a,c\) agree at \(6400,285200\). The formal strict seconds are all reciprocal. A strict second and the root share no successor, forcing \(N_x\cap I(w)=\varnothing\) on each arc. Hence \(e=a-8\), \(L=0\), \(B_x=-640\), \(V_0=0\), and per root the two lines of (6) read \(-648=-72\cdot9\) and \(-640=-80\cdot8\). Even the scalar lower bound \(p_{xw}\ge26\) exceeds the required \(a-e=8\). Yet \(m_x=0\) while \(f(26)=196\), and (12) requires \(\sum t_w^2=\sum_{j=0}^{79}j^2=167480\) instead of \(139400\). Thus the two coupled aggregate equalities still allow this formal input, and either missing-pair compatibility test excludes it. The profile fails (12) and is unrealizable. We obtain no universal triangle density improvement over the [Hladký–Král’–Norin bound](https://arxiv.org/abs/0908.2791).

## 4. A weighted pair test at arbitrary cutoff

Work on the support of the weights (empty support is trivial), normalize \(W=1\), and assume at least two vertices. Restriction to the support can only increase the minimum score. If any remaining score is at most one the conclusion is immediate. Otherwise put \(s_x=w(O(x))\) and
\[
 Q_{xx}=w_x,\qquad Q_{xy}=(1-w_x)w_y/s_x\quad(x\to y),
 \qquad R=Q\,\mathrm{diag}(1/w)\,Q^\top,\quad S_i=Q^i\,\mathrm{diag}(1/w).
\]
All unspecified entries vanish. The row kernel is stochastic and \(Q_{xy}<qw_y\) on arcs. Let \(b=\lfloor q/2\rfloor+1\), \(\alpha_i=1\) for \(2\le i\le b\), except \(\alpha_2=1/2\) for even \(q\). Thus \(2\sum\alpha_i=q-1\). Define
\[
                 K=R+\sum_{i=2}^b\alpha_i(S_i+S_i^\top).
\]

**Theorem 5.** The following two tests suffice for \(t_q(w)\le1\). They may be checked with the larger matrix \(\widehat Q=(I+qA)\mathrm{diag}(w)\) in place of \(Q\), making them tests entirely in weights and walk counts.

1. For \(y\ne z\) with \(z\not\to y\), require \(\sum_i\alpha_i S_{i-1}(y,z)\le q\).
2. On distinct pairs admitting positive walks of length at most \(b\) **in both directions**, require \(K_{xz}\le q\).

Here and below a test based on \(Q\) only needs to be used when the displayed row kernel exists. The second test concerns nonedges on cycles of length \(q+1\) for odd \(q\), and \(q+1\) or \(q+2\) for even \(q\). Indeed the concatenation cannot split into two allowed cycles, and an arc would give a return of length at most \(1+b\le q\).

*Proof.* Let \(\lambda\) be any stationary law of \(Q\). Each of \(R,S_i,S_i^\top\) has \(\lambda_x\lambda_z\) mean \(\sum_y\lambda_y^2/w_y\ge1\) by Cauchy. Hence the mean of \(K\) is at least \(q\). Along the diagonal, \(S_i(x,x)=w_x^{i-1}\) by girth and \(R_{xx}<w_x+q(1-w_x)\) by the strict arc caps. Thus \(K_{xx}<q\).

At a pair with only one possible direction, orient it from \(x\) to \(z\). The relevant entry is
\[
 \sum_y Q_{xy}\left(Q_{zy}/w_y+\sum_i\alpha_i S_{i-1}(y,z)\right).
\]
For \(y=z\) the bracket is at most \(1+\sum\alpha_i\le q\). For \(z\to y\) the second part vanishes by girth. Otherwise use test 1. This also handles pairs with neither direction. Test 2 handles the rest. The strict diagonal contradicts the mean. Monotonicity of the matrix products proves the assertion about \(\widehat Q\). \(\square\)

At three, test 1 is automatic and the larger matrix in test 2 gives precisely \(3w(J_{xz})\le1\) of W3.1. At four the following simpler polynomial tests suffice. On arcs \(y\to z\) require
\[
                 w_y+w_z+4w(O(y)\cap I(z))\le1/2 .                        \tag{13}
\]
On the two-direction pairs through length three require
\[
 4w(O(x)\cap O(z))+
 \sum_{(u,v)=(x,z),(z,x)}
 \left[2w(O(u)\cap I(v))+
 4\sum_{u\to j\to v}w_j(w_u+w_j+w_v)+
 16\sum_{u\to j\to l\to v}w_jw_l\right]\le1.                            \tag{14}
\]
Indeed in test 1 a nonarc with \(y\ne z\) needs only \(S_2(y,z)\le4\), automatic for the stochastic \(Q\) by the column cap. On arcs use \(\widehat Q\) in \(S_1/2+S_2\). Equation (14) expands test 2 with \(\widehat Q\) and divides by four. The middle summation counts the three positions of a holding step.

**A family with many odd returns.** Use \(\mathbb Z_{47m}\), steps \(4m,\ldots,10m\), \(m\ge2\), uniform weights. Four steps cannot wrap. Put \(n=47m,d=6m+1\). In (13) there are at most \(2m+1\) two-step intermediates. Both displacements in (14) lie in \([17m,30m]\), so there are no common successors and at most one direction admits two steps. Each direction has at most \(d^2\) three-step representations. Thus (14) costs at most
\[
                  2d/n+12d/n^2+32d^2/n^2
             \le 13/47+(39+1352)/2209<1 .
\]
The tests persist under small nonuniform perturbations. All offsets \(17m,\ldots,20m\) close a two-step walk by a reverse three-step walk. With uniform stationarity this alone has mass \((3m+1)/n>(d-1)/(2n)\), above W3.1's literal odd threshold \((d-1)/(3n)\).

## 5. Counting odd returns by probability

We give a second test directly for given weights, without requiring a hereditary assumption. As before take positive weights on the support. A sink settles the inequality, so assume \(s_x=w(O(x))>0\), with arbitrary \(W\). Use the **nonholding** walk \(P_{xy}=A_{xy}w_y/s_x\) and any stationary probability \(\mu\). Use brackets as in (8), and write
\[
\begin{gathered}
 p=[1]_A,\quad \sigma=\sum\mu_x^2,\quad G=p-\sigma,\quad
 g_{xz}=P_x(O(z)),\quad G_A=[g+g^\top]_A,\quad
 \beta=\frac{2\min s_x}{\min s_x+\max s_x},\\
 C_*=\frac{2}{(q-1)(1+\sqrt{1+1/q})^2},\qquad h_i=P^{i-1}A .
\end{gathered}
\]
Here powers are ordinary products. Each \(h_i\) has mean \(p\) by stationarity and zero diagonal for \(1\le i\le q\). The mean of \(g\) is \(p\), with \(g_{xx}=1\), so \(G\) counts its off-diagonal part. At each ordered pair put \(f_i(x,z)=h_i(x,z)\) for even \(i\) and \(h_i(z,x)\) for odd \(i\). Define
\[
 T=\sum_{x,z}\mu_x\mu_z\left(\sum_{i=1}^q f_i(x,z)-\max_{1\le i\le q} f_i(x,z)\right).
\]
Write \(E_b\) for the analogous sum using only \(h_1,\ldots,h_b\) in the forward direction. Separating the two parity lists in \(T\) gives their two within-list repetition costs plus the mean of the **minimum of their maxima**. This last term is supported precisely on W3.1's odd-return relation \(H\) before removing zero stationary masses, and bounded by \(\Phi(H)\).

**Theorem 6.** With \(a=\lfloor q/2\rfloor,\ b=\lceil q/2\rceil\),
\[
 1-\frac{t_q(w)}W\ \ge\
 \max\left\{\beta(G-G_A/2)+[q\ {\rm even}]\sigma-T,\ 
              \beta(G-G_A)-E_a-E_b\right\}-C_*G .                        \tag{15}
\]
In particular a nonnegative right side suffices. At equal scores with the bounds of W3.1 (1), normalized to score one, one can include \(CG-\Phi(H)\) as a third entry of the maximum by W3.1 Theorem 1. For exact degree \(d\) and uniform input weights one may omit \(C_*G\) for the order test since \(p=d\sigma\) and \(n\sigma\ge1\).

**Pair accounting.** We have
\[
             1-\sigma-qp=\sum_{x\ne z}\mu_x\mu_z(1-\max_i f_i)-T .
\]
For \(i\ge2\), conditioning on the first step gives \(h_i(x,z)\le1-g_{xz}\), since any first step to a successor of \(z\) would need a forbidden return to \(z\). On \(x\to z\) we may subtract \(P_{xz}\) as well, since \(h_{i-1}(z,z)=0\). The common numerator \(w(O(x)\cap O(z))\) gives \(2\min(g_{xz},g_{zx})\ge\beta(g_{xz}+g_{zx})\). On a nonedge both orders contribute at least this minimum each. On an arc \(x\to z\), the order \((z,x)\) is occupied by \(f_1=1\), while the order \((x,z)\) still supplies the minimum. For even \(q\) all reverse lengths used are at most \(q-1\), hence impossible on this arc. We gain also \(P_{xz}\), whose arc mean is \(\sigma\). This proves the first pair bound.

For the second use the forward list through \(a\) and the reverse list through \(b\). Their supports at an ordered pair are disjoint by girth. The total repetition is \(E_a+E_b\) and both orders on a nonedge pay the same minimum as before. Discard the arc gains. It remains to prove the scalar inequality below.

### 5.1 Scalar comparison without equal scores

We extend W3.1 §1.3. Set \(c=C_*\), divide the weights by \(t_q(w)\), and denote the resulting coordinates by \(v_x\), outgoing sums by \(s'_x\), and \(\rho_x=\mu_x/v_x\). The walk is unchanged. For the stationary flow \(\pi_{xy}=\mu_xP_{xy}\),
\[
 \sigma+qp+cG
 =\mathbb E_\pi\rho_y\big((q+c)s'_x+(1-c)v_y\big)
 \ \ge\ t_q(w)/W .                                                       \tag{16}
\]
For the equality, sum over arcs and use stationarity for the \(v_y\) term. For the inequality, \(\mathbb E_\pi(1/\rho_y)\le W/t_q(w)\) on the positive support, so by Cauchy it suffices to lower bound by one the mean square root of the bracket. As \(s'_x\ge\max(v_y,(1-v_x)/q)\), it suffices to use the square root of
\[
               L(x,y)=(q+c)\max\{y,(1-x)/q\}+(1-c)y
\]
at consecutive coordinates. A circulation decomposes into directed cycles by subtracting the minimum flow on a positive cycle until no edges remain. We prove the bound on each cycle separately.

Clamp any coordinate greater than one to one. This leaves \(L\) unchanged in the first argument when that argument is clamped, and can only lower it in the second. Partition the unit cube on the cycle by the hyperplanes \(x+qy=1\) at consecutive positions. On each closed cell the sum of square roots is concave, so it suffices to check its vertices. The tight consecutive equalities there either go around the cycle, giving the constant \(u=1/(q+1)\), or form paths, including isolated coordinates. Each path must have an anchor at zero or one, else it can move both ways. A backward step from zero gives one and a backward step from one is impossible. Forward iteration of \((1-x)/q\) gives only
\[
                   \{0,1\}\ \cup\ [l,h],\qquad
                   l=(q-1)/q^2,\quad h=1/q .
\]

Use \(\phi(0)=0,\ \phi(1)=1\) and on \([l,h]\)
\[
 \phi(v)=(v-u)/2+3(v-u)^2/10+\mathrm{constant},\qquad
 \phi(h)=\sqrt{1+h}-1 .
\]
We show \(\sqrt{L(x,y)}\ge1+\phi(y)-\phi(x)\) on this set. On the interval \(0<\phi(v)\le h/2\), since \(h-l=1/q^2\), \(\phi(h)\ge h/3\) and \(0<\phi'\le 1/2+3/[5q(q+1)]\). For \(y=1\) use \(\sqrt{q+1}\ge2\). For \(x=1\) use \(\sqrt{(q+1)y}\ge\phi(y)\), immediate also at zero.

For \(x=0\) or \(x\in[l,h]\) and \(y\in[l,h]\), the minimum of \(\sqrt{L(x,y)}-\phi(y)\) is at \(y_0=(1-x)/q\), which belongs to the interval. Indeed on the right its derivative is positive since \(\sqrt{q+1}/(2\sqrt y)>\phi'(y)\). On the left use \(L\ge1-1/q^2\) (the minimum is at \(x=h,y=l\)). The derivative is at most
\[
 \frac{1-c}{2\sqrt{1-1/q^2}}-\frac12+\frac{3}{5q^2(q+1)}\le0 .
\]
For the last sign use \(c\ge72/[169(q-1)]\ge(1+6/[5(q+1)])/q^2\), from \(\sqrt{1+1/q}\le7/6\) and \(q^2/(q-1)\ge9/2\). At \(x=0,y_0=h\) there is equality. Otherwise put \(z=y_0-x\ge-1/q^2\). Then
\[
 \phi(y_0)-\phi(x)=z/2-\frac3{10}\frac{q-1}{q+1}z^2,\qquad
 \sqrt{1+z}=1+z/2-\frac{z^2}{2(1+\sqrt{1+z})^2}.
\]
The last coefficient is at most \(3/20\), giving the desired comparison.

For \(y=0,x=0\) the bound is immediate. For \(y=0,x\in[l,h]\), \(\sqrt{(1+c/q)(1-x)}+\phi(x)\) is nonincreasing since
\(\phi'(x)\le1/2+3/[5q(q+1)]\le1/2+l/4\le1/(2\sqrt{1-x})\).
Its value at \(h\) is one, by
\(\sqrt{1+1/q}+\sqrt{(1-1/q)(1+c/q)}=2\).
This proves the step inequality. Telescoping on each cycle gives (16), completing (15). \(\square\)

### 5.2 Scope and separations

If no two positive walks of different lengths through \(b=\lceil q/2\rceil\) have the same ordered endpoints, then \(E_a=E_b=G_A=0\). The last vanishing uses exclusion of transitive triangles. This hereditary condition suffices for **all weights**. Indeed in a violation choose a minimal induced graph supporting one and a positive equal-score optimizer as in W3.1 §1.1 (maximize the least score over the probability simplex and choose an extreme optimum). Zero coordinates would allow deletion and any slack row would leave a two-sided perturbation at an extreme optimum. Every vertex has a predecessor since deleting a source preserves all remaining scores. Scaling the common score to one gives \(0<w_x\le1/q\), so \(\beta\ge2(q-1)/(2q-1)>C_*\). Apply (15). For uniform outdegree the stronger literal conclusion is \(n\ge(q+1)d\), from \(1\ge\sigma+qp+G=(q+1)d\sigma\).

For a strict numerical separation at four, take \(\mathbb Z_{17}\) with steps \(1,2,3\). With unit weights the stationary law is uniform. The entries of \(h_i\) at displacement \(j\) are coefficients of \((X+X^2+X^3)^i\) modulo \(X^{17}-1\), divided by \(3^{i-1}\). They give
\[
             17(G,G_A,T,\Phi(H),2E_2)=(2,2,44/27,5,2).
\]
Here \(17\sigma=1\), \(\beta=1\). The first test in (15) passes strictly since \(44/27<2-2/6\) and \(C_*<1/6\). The second fails, as do the W3.1 odd thresholds. At step three (13) costs \(10/17>1/2\). Irreducibility makes the stationary law continuous in the positive weights (solve the stationary equations with normalization), so the strict first-test margin persists on a neighborhood of the uniform weights. This example separates sufficient criteria. Its order bound itself also follows by elementary means.

## 6. Audit and remaining questions

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w4_4_odd_return_kappa_d2_and_c4_opposite_ch/verify_astra_w4_4.py
~~~

The script is standalone. All mathematical comparisons use integers or rational numbers. For the irrational \(C_*\) it rationalizes the expression and compares squares only after separating signs. No search output is an input to a proof.

| Check | Exact scope |
|---|---|
| Cuts | All subsets of four examples of orders \(11,13,10,16\), with 221 minimum-boundary sets and their reverse exteriors. The 5,049 pairs \(2\le d\le100,\ 1\le p\le d\) check the arithmetic of (2)–(3) and the neutral degree contradiction. |
| Local obstructions | The \(233,80\) profile and all eight allowed labeled mixed single-gap attachments to the fixed directed square. |
| Couplings | 39 graphs, including interval powers, irregular rows, a tight substitution and examples with adjacent highs. Both equations in each of (6) and (8) are checked, with stationary probabilities solved by rational elimination. The verifier counts forks and complete triples independently. |
| Weighted returns | The 17-point example and 14 further inputs at \(3\le q\le9\), with uniform and varying weights. Checks include holding-kernel means, nonholding probability identities, (15) and (16). Equations (13)–(14) are tested at every displacement for \(m=2,3,5\) in §4. |

For the adjacent-high controls, take \(n=3d+4\) and steps \(1,\ldots,d+1\). Delete the longest step in each row except when it ends at \(0\) or \(1\), deleting step \(d-1\) there instead. For \(d\ge4\) no three steps wrap. The retained steps \(1,\ldots,d-2\) guarantee connectivity at least \(d-2\) by traversing the surviving cyclic order. Exactly \(0,1\) are high and \(0\to1\). Thus adjacency alone cannot be excluded using just girth and connectivity without the order assumption. The verifier uses \(d=4,7,12\).

**Limits.** The all-order connectivity conclusions are Theorem 1 at five, Theorem 2 under its clique restriction at three, and the lower-order corollary in §2. The unrestricted \(d-2\) question at three, the proposed \(d-3\) threshold for full CH, and \(d-1\) for \(q\ge6\) remain open here. The signed and weighted tests give sufficient conditions. The formal pair profile is not a digraph. No general density record, unrestricted CH proof or Lean verification is claimed.

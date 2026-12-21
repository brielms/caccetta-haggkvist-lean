# Turn 43 · Track A · Selectors, radius shipments, inverse bounds and conditioning

**PROVED.** The radius shipment works on cyclic intervals of arbitrary width and on graphs with multiple possible destinations at each position. Every one of the eleven earlier acyclic-outgoing raw failures admits a cycle projection. At three a new selector test handles internal triangles, long paths and selected terminals in the same fiber.

**PROVED.** A scalar price threshold uses the deficit, the cost of returning to the equalizer and the slack-weighted input. The two-direction game test has a finite dual. Girth bounds both normalized inverse Gram matrices and extends the aggregate deletion inequality to signed corrected inputs.

**KILLED.** Simultaneous predecessor and exterior CH packings fail even on an infinite family of strong square apexes. The tradeoff between their violations is sharp. The old complementary price barrier fails a genuine reverse-cover comparison.

**PROVED / OPEN.** An interval-core theorem at every cutoff includes infinitely many strict prime examples at three with no double-empty pair. The search found no first-round survivor. The unrestricted selector, exterior-only packing, common-zero contradiction and parallel-round conjectures remain open. This work does not resolve CH.

## 1. PROVED · Objects and logical scope

**PROVED · Reductions used below.** A legal graph is finite, nonempty, loopless and oriented with no directed cycle of length at most \(q\ge3\). Adjacency uses tail rows. Let \(O_i,I_i,F_i\) be the outgoing, incoming and nonadjacent distinct labels. Write \(1\) for the ones vector, \(J=11^T\), and \(x(S)=\sum_{i\in S}x_i\). With local variable names reset by section, set
\[
 k=q-1,\quad h=q-2,\quad F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J,\quad L=I+(q/h)F .
\]
Then \(hL=qJ-B-B^T,\ k^2=1+qh\). For nonnegative inputs the threshold inequality
\[
 V_A(x;b)=\|(b1-qAx)_+\|^2+(q/h)x^TFx\ge b^2
\]
implies \(Q(z)=z^TLz\ge1\) on covers \(Bz\ge1,\ z\ge0\), since at threshold one the residual is bounded by \(z\). A cover of mass \(Z<1\) would have \(hQ\le qZ^2-2Z<h\). This excludes a nonnegative \(Kx>0\) witness after scaling, and in particular minimum outdegree \(d\ge n/q\) by constant weight \(1/(1+qd)\).

The strict game asks whether
\[
 M\binom{t}{z}>0,\qquad t,z\ge0,\qquad
 M=\begin{pmatrix}I+A-J&kA\\kA^T&I+A^T-J\end{pmatrix}.
\]
The alternative is a nonzero nonnegative pair with \(M^T(x,y)^T\le0\), by separation. Two-sided threshold validity excludes the game by the pairing identity in §5.4 applied without deletion. A game on a legal substitution is a separate reduction, with no general game exclusion assumed here. Branch 1 means that the first threshold and weighted CH failures have the same finite order. In particular all proper threshold assertions hold in both directions there.

The earlier reductions are [T39](dag_turn39_trackA.md), [T40](dag_turn40_uhp_datg.md) and [T41](dag_turn41_trackA.md). The T40 full-sink repayment result settles weighted CH at three in the acyclic-outgoing setting. The new selector target asks for the stronger unsigned certificate there. [The lab](dag_turn43_trackA_lab.py) replays finite claims and algebraic checks offline. Universal arguments are given in the text.

## 2. PROVED / OPEN · The selector problem at three

### 2.1 PROVED · Reduction and a charge for selected successors

In each acyclic nonempty \(O_i\) take the last surviving exit in a fixed topological order, with a hold if empty. Write \(P_{i,\sigma i}=1\) for the resulting map. The orders can be chosen separately in different rows. In particular **any** particular sink can be made last. If \(3Ap+P^Tp\le1\) for a probability \(p\), then \(a=3P^Tp,\ b=3p\) satisfy
\[
 a,b\ge0,\quad {\bf1}^Ta=3,\quad Fb\ge A^Ta,\quad a/3+Ab\le1.
\]
Indeed \(PA\le F\) by the sink rule and triangle exclusion. This is the unsigned certificate. Its hereditary form implies hereditary threshold validity and exclusion of the direct game by [T41 §3](dag_turn41_trackA.md).

For the threshold implication, minimize a first failure at threshold one. Capping coordinates at \(1/3\) preserves already clipped rows that see them and can only reduce the gap cost. A zero would give a smaller failure. Differentiation at the positive minimizer gives \(Fx=A^Ty,\ y=(1-3Ax)_+\) and pairing yields \(V_A(x;1)=\sum y<1\), contradicting the unsigned test by T39 §4. For a direct game, \(u=t+2z\) and the scores \(s,s'\) satisfy \(Fu+s+2s'=3A^Tt\). Thus \(x=u/(3\sum t),\ y=t/\sum t\) give \(3Ax+y>1,\ Fx<A^Ty,\ \sum y=1\). Here \(\sum t>0\) since if \(t=0\) the second scores cannot be positive. Pairing the first inequality with \(a/3\) gives \(1<a^Ty/3+b^TFx\le\sum y\), impossible.

Take a smallest induced failure for the prescribed orders. Separation gives \(Dy>0\) with \(y\ge0,\ D=3A^T+P-J\). A source component inherits strictness, since lost selector price is bounded by discarded mass. No singleton is strict, so this graph is strong. Deleting a zero coordinate preserves strictness on the others by persistence of every surviving selection. Thus every nonnegative strict witness is positive. A nonzero kernel direction, or any inverse column with a negative entry, would let such a witness reach a first zero while preserving strictness. Hence \(D^{-1}\ge0\) exists. Normalizing \(D^{-T}{\bf1}\) gives \(p>0,\ \sum p_i=1\) with
\[
                       3Ap+w=(1+c){\bf1},\qquad w=P^Tp,\qquad c>0.
\]
The *constant* score is useful. Normalizing \(D^{-1}{\bf1}\) also shows that within a fiber \(S_j=\{i:\sigma i=j\}\) predecessor sets cannot be strictly nested. Equality of two such sets would already duplicate rows. Three members with pairwise disjoint predecessor sets are impossible by summing the three strict inequalities, since \(j\) belongs to none of those sets.

For \(i\in S=S_j\) let \(T_i=O_i\cap S,\ m_i=p(T_i),\ f_i=p(F_i\cap S)\) and \(e_i=p(F_i\setminus(S\cup O_j))\), using \(F_i\) also for its set of gaps. Put \(I_*=\sum p_i m_i,\ G=\sum p_i f_i,\ E=\sum p_i e_i\) over all fibers. Expanding \(p^T(F-PA)p=G+E\) and \(\|w\|^2=\|p\|^2+2I_*+G\) yields
\[
             3E+G+\|p-w\|^2-4I_*=-3c<0.                       \tag{S1}
\]
Every nonempty \(T_i\) has a sink \(a\) in \(T_i\). The choice need only be a sink **there**. Set \(b_{ia}=p(T_a)\), and call the choice clean if no \(\ell\) selecting \(a\) sends to \(i\). Write \(\lambda_{ia}=2\) for a clean choice and \(-1\) otherwise. We have the simultaneous bounds
\[
 3e_i\ge3m_i-3b_{ia}+w_i+\lambda_{ia}w_a,\qquad
 e_a\ge\sum_{i\in S:i\to a} w_i\quad(a\in S).                   \tag{S2}
\]
To prove the first, subtract the two equal scores. For **any** \(a\in T_i\), \(O_a\setminus O_i\) consists of gaps of \(i\) and misses \(O_j\) since \(a\) selects \(j\). Its internal part is \(T_a\setminus T_i\), and \(O_i\setminus O_a\) contains \(T_i\setminus T_a\). For each \(\ell\) selecting \(a\), we have \(\ell\notin S\cup O_j\) by selection and the triangle through \(a,j\). When \(\ell\not\to i\), it either contributes an extra exit of \(i\) missed by \(a\) or an external gap of \(i\) missed by \(a\). Thus the row subtraction gains an additional \(3p_\ell\) in either case. In fact the first bound holds even for nonsinks with \(b_{ia}=p(T_a)\), by cancellation of the common internal intersection. A sink ensures \(T_i\cap T_a=\varnothing\), needed for the simple graph test below. For the second bound, \(\sigma\ell=i\) precludes \(\ell\to a\) by selection and \(a\to\ell\) by triangle exclusion. Also \(\ell\notin S\cup O_j\). The preimage sets are disjoint.

### 2.2 PROVED · A concave reduction to cliques of a graph on each fiber

Choose one such sink \(a_i\) for each nonterminal \(i\), meaning \(T_i\ne\varnothing\). Form a relation \(R\) on each fiber by taking the original arcs and adding \(i\to b\) for all \(b\in T_{a_i}\). A terminal has no exits in \(R\). Label \(i\) selected when \(\sigma^{-1}i\ne\varnothing\). Write \(\alpha_i=1\) on nonterminals and zero otherwise. For a nonnegative vector \(x\) on the fiber let
\[
 d_i(x)=(1-\alpha_i/2)x_i
   -\frac12\sum_{\ell:a_\ell=i}\lambda_{\ell i} x_\ell
   -\frac32\sum_{b\in T_i:\,\alpha_b=0}x_b .
\]
Define
\[
 \mathcal L_S(x)=\left(\sum_{S}x_i\right)^2
       -3\sum_{(i,b)\in R}x_i x_b
       -\sum_{i\ {\rm selected}}(d_i(x)_+)^2 .                 \tag{S3}
\]
Both directions count if reciprocal. Summing (S2) with the first bound on nonterminals and the second on terminals shows that the left side of (S1) is at least \(\sum_S\mathcal L_S(p|_S)\). Indeed the ordinary gap sum on \(S\) plus \(\sum_S p_i^2\) is \(p(S)^2-2\sum_S p_i m_i\). The new exit terms then give exactly the middle term of (S3). The remaining terms are \(w_i^2-2w_i d_i(p|_S)\), minimized independently over \(w_i\ge0\) on selected labels and with \(w_i=0\) elsewhere.

It is enough to prove \(\mathcal L_S(x)\ge0\) on vectors supported on a clique of the underlying graph of \(R\). Move the combined mass of any nonadjacent positive pair along its segment. The first term is fixed, the second affine and the last concave. Some endpoint cannot increase the value. Iterate to a clique. This test applies to arbitrary fiber sizes and permits strategic choices of \(a_i\). A fractional variant averages the entire bounds for several choices before minimizing the squares, using the union of their relations in the same argument.


**PROVED · A combinatorial sufficient condition.** The following conditions on \(R\) imply (S3) is nonnegative on the whole fiber.

* All choices \(a_i\) are clean. The relation is oriented, with no underlying four-clique.
* Every edge entering a selected terminal \(b\) comes from a row \(i\) with \(a_i=b\).
* In every underlying triangle each selected nonterminal \(i\) either has some \(\ell\) in that triangle with \(a_\ell=i\), or sends an original arc to a terminal in that triangle.

For nonnegative masses on a clique, a label outside it has \(d_i\le0\). On one label the assertion follows from \(d_i\le x_i\). On two labels of masses \(x,y\) the budget is \(x^2+y^2-xy\). Without a selected terminal the loss is at most \((x^2+y^2)/4\). With selected terminal \(y\) it is at most \(x^2/4+(y-x)_+^2\), covered by the same budget by splitting at \(y=x\).

On a triangle of masses \(x,y,z\) the budget is half the sum of the three squared differences. Without a selected terminal, each selected nonterminal of mass \(x\) has loss bounded by \((x-y)_+^2/4\) for one of the other masses \(y\), by the third condition. Each unordered pair can be used at most twice. If the triangle has a selected terminal \(y\), both other vertices choose it. Their losses are at most \(((x-y)_+^2+(z-y)_+^2)/4\). For \(y\le x+z\) the terminal costs nothing. Otherwise the other losses vanish and the budget minus the possible terminal loss \((y-x-z)^2\) is
\[
                  (y-x-z)(x+z)+(x-z)^2+xz\ge0.
\]
This finishes the clique reduction.

**PROVED · Scope.** If on each nontrivial strong induced graph the inherited selector has one of the predecessor obstructions of §2.1 or passes (S3) on every fiber, the packing holds hereditarily. This follows by contradiction with (S1). T41 Test 3 is included by choosing actual terminal successors. They are unselected, no new edges arise, and every triangle contains a terminal. The new sufficient condition also handles arbitrarily deep paths by choosing the next vertex, so that the added edges join vertices two steps apart. A triangle of nonterminals with private terminal exits can be used by choosing the private exits and keeping its three nonterminals unselected. Incoming selections at the private exits are allowed under the clean condition. No common bound on depth or fiber size enters.

For an explicit simultaneous stress construction, start with \(0\to1\to2\). Take a transitive triangle with a private exit from each vertex and, disjointly, a path of arbitrary length at least three. Call this whole set \(S\). All its vertices and a new \(b\) send to 0. Vertex 2 sends to a common row \(g\) and a private row \(r_v\) for each \(v\in S\). Let \(g\) hit \(S\cup\{b\}\), each \(r_v\) hit \(v\) and a new \(u\), and \(u\) hit \(b\). Use exactly these arcs. The graph is strong, removing 0 leaves a DAG, and every return through 0 has length at least five. All successor sets are acyclic. Select 0 on \(S\cup\{b\}\), \(b\) at \(g,u\), and \(u\) on the private rows except that exactly one private row selects its private triangle exit. Select \(g\) at 2. The fiber of 0 contains the three phenomena simultaneously and passes the new test. The added edges on the path give its square, the private exits are chosen by their own triangle vertices, and the only selected private exit receives its selection from a row missing its triangle parent. All other fibers are independent. This describes the test on the displayed selector, without assuming its choices persist on every deletion.

### 2.3 PROVED · Projection and a prime reduction independent of fiber density

Suppose a graph has a partition into nonempty cells indexed by an auxiliary graph \(D\), with representative \(s_j\) in each cell. For every \(i\) in cell \(j\) assume \(A_{i,s_\ell}\le D_{j\ell}\) for all \(\ell\). Suppose the selected head of \(s_j\) lies in the cell of an eligible selected head \(\tau j\) of \(D\). Lift a packing for \((D,\tau)\) onto the representatives only. Every outgoing charge is then bounded by its quotient charge and the incoming selector mass at a single label is bounded by the entire incoming selector mass of its cell. This proves the packing upstairs.

In particular a **smallest failure among all selectors and all acyclic-out-neighborhood graphs** must be prime. Take a nontrivial proper homogeneous module in the strong minimum. It has an incoming outside vertex, hence is a DAG. Contract it and take a source of it as representative. Its representative's selected head is external because the module has a common nonempty exit set and every internal exit hits that whole set. In all rows the selected head projects to a sink of the quotient exit set by the complete joins. The quotient is induced on the representatives and smaller. Its packing for that projected selector lifts, a contradiction. This argument uses minimality over all choices of selector, whereas the fixed-order reduction above preserves the orders.

On \(C_{3d+1}^{1,\ldots,d}\) the uniform packing works for its unique selector of step \(d\). Thus arbitrary nonempty DAG cells with complete prescribed joins admit packing for every selector, without a clique restriction. More generally use arbitrary subsets of the prescribed joins whenever the representative selections still project to step \(d\). The unsigned certificate persists under further arc deletions since gap entries only increase and both incidence demands only decrease.

### 2.4 PROVED for the searches · OPEN in general

The lab compares the exact minimum of \(\sum y\) for \(3A^Ty+Py\ge1\) with that for \(3Ax+y\ge1,\ Fx\le A^Ty\), all variables nonnegative. Each optimum has a reconstructed matching primal and dual. It also checks the coefficient signs in (S2) for all internal arcs, the symmetric matrix identity of (S1), and the clique arithmetic.

The first search adds long joins to the stress construction, permits deletions of added arcs, enlarges transitive sets and deliberately permits shared predecessors of selected terminals. The cooling score is the selector optimum plus one tenth the unsigned optimum. At free rows it retargets to a local sink of largest exact price, with at most two updates after the initial choice. This gives 252 distinct labeled strong graphs and 410 graph-selector pairs. In 406 pairs the three violations of T41 Test 3 coexist. All pass, with selector minimum \(31/27\) and unsigned minimum \(2\) over the search.

A second search puts a transitive block followed by a chain in one cell of a cyclic interval. It deletes joins while preserving a representative core and designated exits. All 60 resulting graphs pass both tests, 51 are prime, and all 60 designated selectors have the three violations. Three designated optima attain one. The 54 different first-index alternatives also pass. Adding all internal arcs into the final terminal on the three original complete-join inputs gives simultaneous optima one for both tests. These counts are sample facts. **OPEN.** The clique charge does not establish that all prime minima are impossible, and neither a universal packing nor a universal unsigned certificate at three follows from the searches.

## 3. PROVED · Radius shipments through a stochastic projection

**PROVED · Criterion.** For a probability \(x\) set \(C_x=x^TFx/(qh)\). A shipment has row masses \(x\), moves distance at most \(h\) along the orientation (holds allowed), and has destination law \(p\). It suffices for **all** nonnegative prices \(v\) to find a shipment independent of \(v\) with
\[
 qh(p^TAx)^2\le x^TFx(1-\|p\|^2).
 \tag{R1}
\]
Indeed the mean of the row minima of \(Ax+v\), weighted by \(x\), is at most \(p^TAx+\|p\|\|v\|\le\sqrt{C_x+\|v\|^2}\). This is \(D_{q,h}\ge0\) in the normalization of [T41 §2](dag_turn41_trackA.md). Use \(v=(b1-qAx)_+/q\) and homogeneity to recover \(V_A\ge b^2\).

**PROVED · Two kernels suffice.** A host \(D\) with adjacency \(A_D\) may use any doubly stochastic kernel \(P\) on its radius-\(h\) moves satisfying
\[
                   h\,b^TPA_D b\le b^TF_D b\qquad(b\ge0).            \tag{R2}
\]
In particular an entrywise inequality or its symmetrization suffices. Write \(g=b^TF_D b,\ l=1-\|b\|^2\) for a probability \(b\). If \(qg\ge hl\), hold. The cost \((l-g)/2\) is at most \(l/q\), and \(qh(l/q)^2\le gl\). Otherwise use \(P\). Its cost is at most \(g/h\), and \(qh(g/h)^2\le gl\). Jensen and the column sums give \(\|P^Tb\|^2\le\|b\|^2\). This includes \(l=0\).

**PROVED · Flexible landings.** Let \(R\) be a nonempty set of roots in the actual graph. Specify a row-stochastic matrix \(D_0\) on \(R\) with columns indexed by host labels. For each label \(j\) specify a nonempty landing set \(L_j\) in the actual graph, the sets pairwise disjoint. Require the following conditions.

* For each \(w\in L_j\), \(A_{w,\bar R}=0\) and \(A_{w,R}\le (A_D D_0^T)_{j,*}\).
* \(F[R]-D_0F_D D_0^T\) is copositive, meaning its quadratic form is nonnegative on nonnegative vectors.
* Each root \(u\in R\) reaches some member of \(L_j\) within \(h\) whenever \((D_0)_{uj}+(D_0P)_{uj}>0\). Every root off \(R\) reaches some member of each landing set within \(h\).

For \(a=x(R)>0\), run the host rule on \(b=D_0^T x_R/a\). At each root in \(R\) sample its host label, then the selected host move, then any accessible landing in the indicated set. At each remaining root sample the host destination marginal directly. The totals by landing set are exactly the host marginal. Splitting among distinct destinations only decreases its squared norm, the cost is at most \(a\) times the host cost, and \(x^TFx\ge a^2g\). This proves (R1). At \(a=0\) all landing costs vanish. The same proof works for any specified family of successful host kernels with reachability restricted to the moves actually used. T41 (3) uses one representative per label, deterministic projection and the full host balls. Here the reachability and cost tests need only hold for the permitted landings. Copositivity can always be replaced by entrywise nonnegativity.

**PROVED · Intervals with missing arcs, arbitrary multiplicities and internal orders.** On a circle of \(N\ge qd+1\) positions, \(d\ge1\), take \(D=C_N^{1,\ldots,d}\). Let \(P\) be the uniform mixture of shifts by \(d,2d,\ldots,hd\). They are reachable and permutations. The windows of \(hPA_D\) run consecutively through offsets \(d+1,\ldots,(q-1)d\), all gaps. Equality holds in the entrywise test at \(N=qd+1\). Thus the entire family is available as a host at every cutoff.

More explicitly put any nonempty finite DAG at each position. Allow arbitrary arcs forward by \(1,\ldots,d\) positions and no other cross arcs. Use as landings the internal sinks. Require only that each vertex can reach a sink at its own position and a sink at each of the \(h\) shifted positions within \(h\) steps. For instance allow a direct move or hold to a local sink and a direct move from every vertex to some sink \(d\) positions forward. No completeness of the joins is required. The position projection satisfies the tests because sinks pay no same-position cost and different host gaps are actual gaps. Cycles using positive steps need a full wrap and hence more than \(q\) steps. Each outgoing neighborhood fits into a forward window with a topological ordering by position then internal order. This gives an unbounded acyclic-outgoing class. In particular the landing need not be the same vertex for two different roots.

**PROVED · The eleven failures revisited.** The lab regenerates the stream of T39 §9 and reconstructs the raw alternatives at \(q\ge4\). **All eleven** failures have a T41 (3) projection onto a directed \((q+1)\)-cycle. This proves the radius assertion on each of them for **every** input. The search enumerates directed cycles with smallest label first. Each cycle is induced by girth. Keep as roots its labels, their successors and every label missing at least one cycle destination in its ball. All other labels can be discarded from \(R\). Fix the cycle labels and filter possible images by outgoing costs, required balls and gaps against the cycle. Backtrack against gaps among the added roots. The lab rechecks the accepted maps with integer matrices.

**PROVED · Sampled stress tests.** Independently 67 input programs on 34 graphs, including the eleven and extra strong acyclic-outgoing samples at four and five, all have strictly positive optimal slack \(C_x-\min_p p^T[C_x I+(Ax)(Ax)^T]p\). Inputs include the raw separating vectors, their mixtures and skew integer draws. The T39 oracle reconstructs a convex combination of reachable deterministic assignments and checks the supporting linear functional by a cheapest head per row. This is global optimality for that input. Thirty additional explicit interval lifts check nonuniform multiplicities and missing arcs. **OPEN** for arbitrary acyclic outgoing sets. The finite projections are stronger evidence than the individual program values, but give no universal existence theorem for the projections.

## 4. PROVED / BARRIER · Price caps and simultaneous shifts

**PROVED · Conditional setting.** Take the first failing covering order, then the least cost over all legal graphs of that order, both orientations included. Write
\[
 Bz=1+s,\quad z>0,\quad s\ge0,\quad S=\operatorname{supp}s,\quad W=\bar S,\quad
 B^T\mu=Lz,\quad \mu\ge0,\quad\mu_S=0,\quad Q(z)=\sum\mu=m=1-\delta<1 .
\]
Use \(U=B^{-1},\,T_B=U^TLU,\,T'=ULU^T,\ Z=\sum z,\ \gamma=qZ-1,\ v=z+h\mu\).
As in [T39 §§2–3](dag_turn39_trackA.md), a zero in a cover of cost below one would give a smaller failure. Complementarity follows by varying the slack coordinates. The free block \(T_B[S]\) is positive semidefinite by local minimality and positive definite since every principal block reduces to identity modulo \(q/\gcd(q,h)>1\) with unit denominators. Solving the free equations gives \(\mu_W,z_W\equiv1\) there, so \(\mu_j=qz_j\) is impossible. Saturation follows by adding any legal missing arc. Every tight tail has a length-\(q\) return on each exit by T39 (7)–(8). The graph is strong by restriction to a terminal component.

### 4.1 PROVED · A cap bound without a coordinate stopping time

The reverse identities from T41 are
\[
 B^Tv=\gamma1-s,\quad Lv=qm1-B\mu,\quad
 \gamma^2=1+qh m+2qz^Ts,\qquad Q(v)=m(\gamma^2-2qz^Ts).
\]
Here \(\gamma>0\) follows from \(B^Tv>0\). For \(a=v+d>0,\ B^Td\ge s\) define
\[
 \Delta=Q(a)-m\gamma^2,\qquad E=U(Ld-qm s),\qquad g=\mu-qm z-E .
\]
For \(w\ge0\) and \(u\ge0\), the exact cost excess of \(a+uU^Tw\) above \(m\gamma^2\) is
\[
                   \Delta-2u g^Tw+u^2 w^TT'w.                   \tag{P1}
\]
It is nonnegative while the input is nonnegative, by division by \(\gamma\) and reversal. More generally a signed change \(U^Tr\) is allowed whenever the input is nonnegative and \(r\ge s-B^Td\).

If \(0\le\Delta\le\gamma^2\delta\), then **for every \(w\ge0\)**,
\[
             g^Tw\le\sqrt{\Delta\,(w^TT'w)_+}.                   \tag{P2}
\]
Indeed a violation gives strict initial descent to a negative excess, stopping at the scalar minimum for positive curvature. A first zero during this descent would be a proper cover of cost strictly below one. Thus it cannot interrupt the argument. This also works at \(\Delta=\gamma^2\delta\). For \(w=e_j\), the cap follows if
\[
               E_j+\sqrt{\Delta\,(T'_{jj})_+}\le q\delta z_j .
 \tag{P3}
\]
If the small-cost hypothesis fails, the original T41 (10) remains valid with its coordinate stopping time. Different repairs may be used for different labels.

**PROVED · Optimizing the rank-one repair.** For \(s=t e_i,\ X=z_i\), take \(d=t\rho/q\) for a probability on \(I_i\). Then
\[
 \Delta=2t[m(1-qX)-\rho^TB\mu/q]+t^2Q(\rho)/q^2
 \ \le\ D_*:=2tm(1-qX)+t^2/(qh).
\]
Here \(Q(\rho)\le q/h\), and \(qX<1\) by a tight predecessor. With \(D_*\le\gamma^2\delta\), minimize the following upper bound on \(\mu_j-qm z_j\) over \(u>0\) and \(\rho\),
\[
 -qm t U_{ji}+\frac{tm(1-qX)}u+\frac{u(T'_{jj})_+}2+
 \frac t q\left[(UL)_{j,*}\rho-\frac{\rho^TB\mu}{u}\right]
             +\frac{t^2}{2u q^2}Q(\rho).                        \tag{P4}
\]
This is (P2) and the arithmetic-geometric mean inequality. Without the hypothesis one can instead restrict \(u\) by \(v+uU^Te_j\ge0\) and use \(T'_{jj}\) itself. For fixed \(u\), a minimizing \(\rho\) can always be chosen on an underlying clique in \(I_i\). On a gap pair of positive coordinates a mass exchange has negative quadratic coefficient proportional to \(2-2q/h\), so move to an endpoint. On a clique the variable part is \(b^T\rho+c\|\rho\|^2\), \(c=t^2/(2u q^2)\). Use \(\rho_l=(\theta-b_l)_+/(2c)\), choosing \(\theta\) for total one. On fixed supports the remaining expression is of the form \(a/u+b+cu\), with endpoints from linear support tests after multiplying by \(u\). Endpoints, limits and interior stationary points suffice. The cutoff on \(u\) in the second version is independent of \(\rho\), hence conservative. For general slacks, sums of these repairs work in (P1)–(P3), retaining cross terms in \(Q(d)\).

**PROVED · Saturation.** Let \(J_*\) be the exits of the unique slack \(i\) on no shortest allowed cycle. Then \(I_i\subseteq I_j\) for all \(j\in J_*\), so \(\rho^TB\mu/q\ge\mu(J_*)+\min_{l\in I_i}\mu_l/q\). Subtract twice \(t\) times this lower bound from \(D_*\). Also, if \(j\) is overpriced then \(v_j>k^2z_j\), so each exit \(l\) satisfies \(qk^2z_j+v_l+qv(I_l\setminus\{j\})+s_l<\gamma\), with a private predecessor of \(j\) in \(F_l\) by the tight-tail return property.


### 4.2 PROVED · A scalar threshold for one or many slacks

Put \(D=s^TT_Bs,\ b=z^Ts\). For one slack these are **exactly \(Ct^2,tz_i\)** with \(C=(T_B)_{ii}\). The following test uses only \(q,D,b,\delta\), with an optional diagonal refinement. Suppose \(D<\delta\), and set
\[
 \gamma_0=\sqrt{1+qh(m+D)},\quad e=(k-\gamma_0)/q,\quad
 \gamma=\sqrt{1+qh m+2qb},\quad
 \omega=(\gamma-\gamma_0)/q,\quad J_0=\gamma_0\omega+hD,
\]
\[
 R_0=1+\sqrt{D/\delta},\qquad
 M_0=\frac{\sqrt D}{e}+
 \sqrt{\frac{D}{e^2}+\frac{q+2\gamma_0/e}{h}} .
\]
A universal sufficient threshold for **all** tight prices is
\[
 \boxed{\quad(\gamma+J_0/e)R_0(\gamma_0+h\sqrt D\,M_0)\le k^2 .\quad}      \tag{P5}
\]
For a particular \(j\), replace \(M_0\) if desired by
\(\min\{M_0,k\sqrt{(T'_{jj})_+}/e\}\) using §5, or by \(\sqrt{(T'_{jj})_+}/p_j\) using the equalizer below. This is a neighborhood of the all-tight limit for fixed positive deficit as \(D,b\to0\), since the left side tends to \(1+qh m<k^2\).

**Proof.** Write \(p=U1=z-Us,\ \lambda=U^T1\). Along \(z+aUs\) the cost is \(m+a^2D\). Travel to \(a=-1\) to get \(p>0\), and in the positive direction to \(\sqrt{\delta/D}\) to get \(p_j\le R_0 z_j\) by the first-zero rule. Use the evident limit for \(s=0\). The mass \(P=\sum p\) obeys \(qP^2-2P=h(m+D)\), hence \(P=1-e<1\). The strict \(K\)-witness \(p\) forces \(H=K^{-1}\ge0\). Indeed a kernel direction or a negative entry of an inverse column would permit a move to a first zero retaining strictly positive scores, contrary to proper validity. Thus \(p=eH1,\ \lambda=eH^T1>0,\ U=H-p\lambda^T/e\). Here \(H\) can have zeros. The weak floor \(p_j\ge e/k\) in §5 needs only nonnegativity of \(H\). The reverse equalizer has the same cost \(m+D\).

Apply the descent argument of (P2) directly to \(\lambda+uU^Te_j\) at threshold one, equivalently taking the signed change \(r=s-B^Td+\gamma u e_j\) in (P1). As \(hUL\lambda=\gamma_0p-\lambda\), it gives
\[
  \lambda_j\le\gamma_0 p_j+h\sqrt{D(T'_{jj})_+}.
\]
For \(M_j=\sqrt{(T'_{jj})_+}/p_j\), the identity \(hT'_{jj}=qp_j^2-2U_{jj}\) gives
\[
 hM_j^2\le q+2(\lambda_j/p_j)/e
 \le q+2(\gamma_0+h\sqrt D M_j)/e .
\]
Thus \(M_j\le M_0\). Now \(\lambda^Ts=\omega\) by the masses. Since \(hU^TLp=\gamma_0\lambda-p\) and \(s^T\mu=0\), we have \(p^Ts=J_0\). Finally
\[
 h\mu=\gamma\lambda-z-U^Ts=(\gamma+J_0/e)\lambda-z-H^Ts .
\]
Combine the bounds and \(1+qh=k^2\) to get \(\mu\le qz\), then strictness by residue.

**PROVED · Consequence for the game.** With strict caps, one singleton slack is handled whenever
\[
                 t<kz_i+qh\min\{\delta,(qz-\mu)(I_i)\}.
\]
Spend a positive increment at every tight price, concentrating the available budget at predecessors within their caps. The increments give strict reverse rows and pay the marked excess, as in T39 Theorem 2. Multiple slacks allow the same increments to pay every corresponding successor. The conclusion is a game on a finite legal substitution. **OPEN** whether all genuine minima satisfy these tests. In particular (P5) does not cover \(D\ge\delta\), where the all-tight equalizer can leave the positive orthant.


### 4.3 PROVED · Exact joint obstruction for two directions

Take \(X=z-Ur+\alpha v\) with \(r\ge0\) supported on \(S\), \(\alpha\ge0\), \(Ur-\alpha v\le z,\ r\le s+\alpha Bv\). The smaller version imposes \(r\le s\) instead. Keep the original marks. Write
\[
 \sigma=BX-1,\quad w=B^Ty-LX,\quad g=hw-\sigma+k(X-y)_S,\qquad f=(hw-ky/q)_S .
\]
Require \(0\le y\le qX,\ \sum y\le1,\ g>0,\ f|_S>0\), the T39 joint test with weak covering rows. At fixed prices the coefficient of \(\alpha\) in \(g\) is \(-(1+qh m)1-s+kv_S\) by \(hLv+Bv=q(\sum v)1-B^Tv\). The price caps simultaneously expand at rate \(qv\).

For \(b,c\ge0,\ \operatorname{supp}c\subseteq S,\ \sum(b+c)=1,\ \tau\ge0\), define
\[
 E=hB(b+c)-kb_S-(k/q)c,\qquad a=q(E-\tau1)_+-hL(b+c)-B^Tb+kb_S .
\]
**Failure is equivalent** to existence of these multipliers and \(\xi,\eta\ge0\), with \(\operatorname{supp}\eta\subseteq S\), satisfying
\[
 \begin{split}
 (U^T\xi+\eta)_S&\ge-(U^Ta)_S,\\
 -v^T\xi-(Bv)^T\eta&\ge v^Ta,\\
 \sum b+\tau+z^Ta+z^T\xi+s^T\eta&\le0 .
 \end{split}                                                       \tag{P6}
\]
Omit the \(Bv\) term in the second line for the smaller version. To prove this, maximize the common margin in \(g,f\). Dualize the row constraints with \(b,c\). The price budget costs \(\tau\), and the least admissible cap multiplier is \((E-\tau1)_+\) because \(X\ge0\). The remaining expression is \(\sum b+\tau+z^Ta-(U^Ta)^Tr+\alpha v^Ta\). Dualizing the two constraints on \(r,\alpha\) gives (P6) by LP duality. The primal is feasible for sufficiently negative margins. For signed \(r_S\) use equality in line one. Coverage off \(S\) forces \(\alpha\ge0\) since \(W\ne\varnothing,\ Bv>0\).

**PROVED · Simultaneous interpretation.** The fixed-input recovery T41 (12) is a subtest at \(r=\alpha=0\), so its failure follows from (P6). With \(l=(\mu-qz)_+\), \(c_*=(qz-\mu)_+1_W,\ d_*=(s-kz)_+/h\), there must be a probability \(u\) and \(\theta\ge0\) with
\[
 (\delta+\sum l)\theta+c_*^T(Bu-\theta1)_+\le u^Td_*+l^TBu .
\]
This follows by pricing the mass of the allowed increment on \(W\). At genuine global minima (P1) is automatic. Thus (P6) is an exact obstruction to this shift family there, including fixed-input repayment. For the full signed-input T41 (13) replace (P6) by \(a\le0,\ B^T\xi\le-a,\ \xi\ge0,\ \sum b+\tau\le\sum\xi\), the support dual on \(BX\ge1,\ X\ge0\). These feasibility descriptions are conditional on genuine minimality.

### 4.4 KILLED / PROVED · Two exact separations

**KILLED · The first T41 §4.3 barrier as global data.** For \(10B=((10,10,3),(14,10,17),(7,10,10))\), \(1769z=(280,1453,120)\), \(1769\mu=(773,0,884)\), already \(d=s\) gives \(\Delta=-1542446640/5535839609<0\). This violates (P1) at zero before imposing saturation.

**PROVED · The reverse direction adds power.** At three take the zero-based control
\[
 10B=\begin{pmatrix}10&3&11\\2&10&12\\17&16&10\end{pmatrix},\quad
 268544z=(34070,8830,210750)^T,\quad268544\mu=(75600,113475,0)^T.
\]
Here \(L=3J-B-B^T,\ s=14253e_2/268544,\ C=1342720/889249\). Complementarity holds and \(m<1\). Use variables \((1,y_0,y_1,y_2,r,\alpha,\epsilon)\) with \(X=z-rUe_2+\alpha v\). On the ordered rows
\[
       (3X-y,\ 1-\sum y,\ \sigma_2,\ g-\epsilon1,\ f_2-\epsilon)
\]
the weights \((33,46,0,36,0,0,10,0,60)\) sum the rows to
\[
 -32787/33568-(108920/943)r+(1974515/134272)\alpha-70\epsilon .
\]
For \(\alpha=0\) even zero margin is impossible with \(r\ge0\). Yet \((1000,497,228,275,1,96,1)/1000\) works with \(0<r<t,\ Cr^2<\delta\). **BARRIER.** The matrix has opposing positive entries. This separates LP implications only. No legal graph with a global covering failure is exhibited.

## 5. PROVED / OPEN · The positive inverse and the simultaneous game tests

### 5.1 PROVED · Two multiplications and the diagonal budget

Here \(0\le A_{ij}\le1\) can be fractional. Its support is oriented of girth \(>q\). Assume weighted CH on every proper induced set, in both orientations, and \(H=K^{-1}>0\). Put
\[
 e=(1+1^TH1)^{-1},\quad p=eH1,\quad \lambda=eH^T1,\quad P=1-e,\qquad
 a=k/q,\quad t=a^h .
\]
Then \(Bp=B^T\lambda=1,\ \sum p=\sum\lambda=P\). The support is strong by terminal restriction of \(H1\). Use the forward balls \(R_l(i)\) of distances \(1,\ldots,l\) without the root. In each row choose any probability \(\Theta_l(i,*)\) there with \(B[R_l(i)]^T\Theta_l(i,*)^T\le1\) on the ball, by proper CH and separation. Put \(T=tI+\sum_{l=1}^h a^{h-l}\Theta_l\), and \(T'\) for the reversal construction, unrelated to §4.

For clarity, for \(w\ge0\) of mass \(m\), \(c=Kw\), one has \(qw(R_1)\ge m-w_i+c_i\). Averaging \(Bw\) on \(R_l\) gives \(qw(R_{l+1})\ge k w(R_l)+m+(\Theta_l c)_i\) because the internal contribution costs at most \(w(R_l)\). Girth separates \(R_{q-1}\) from \(i\) and its predecessors. Iteration gives \(B^Tw+(k-t)w+Tc\le kt m1\). Equivalently \(B^T+(k-t)I+TB\le qJ\), since \(T1=(q-kt)1\). This recovers T41 (16).

Apply this directly to the inverse columns and transpose the reversed version to obtain
\[
 \boxed{(B^T+(k-t)I)H+T\le(kt/e)1\lambda^T,\qquad
 H(B+(k-t)I)+(T')^T\le(kt/e)p1^T.}                         \tag{H1}
\]
In particular
\[
 kt\lambda_j/e\ge t+(q-t)H_{jj}+q(A^TH)_{jj},\qquad
 kt p_j/e\ge t+(q-t)H_{jj}+q(HA)_{jj}.
\]
Thus \(p_j,\lambda_j>e/k,\ e<k/(n+k)\). The weak signs hold also for \(H\ge0\). More precisely with \(D_1=(q-t)\operatorname{tr}H+q\max\{\operatorname{tr}(A^TH),\operatorname{tr}(HA)\}\),
\[
                e\le kt/[kt+nt+D_1].
\]
In any column one can replace the diagonal lower bound by the maximum of the whole left column of (H1), and independently optimize the permitted ball probabilities. Every entry satisfies
\[
 eH_{ij}\le\frac{kt}{q-t}\min(p_i,\lambda_j) ,
\]
with the two nonnegative incidence and ball charges retained in (H1). At three the coefficient is \(4/7\).

**PROVED · Gram improvement.** Left multiply the first inequality by \(H^T\) and use \(BH=I+1\lambda^T/e\). This gives the entrywise inequality
\[
 (k-t)H^TH+H+H^TT\le (kt-1)\lambda\lambda^T/e^2 .           \tag{H2}
\]
The other one follows by \(H\mapsto H^T,\ \lambda\mapsto p,\ T\mapsto T'\). These are entrywise statements. For any \(c\ge0\) with \(r=Hc,\ \sigma=\sum r>0\),
\[
 (k-t)\|r\|^2+c^Tr+r^TTc\le(kt-1)\sigma^2 .
\]
Consequently \(W=H\operatorname{diag}(e/\lambda)\) is column stochastic and every column has squared norm strictly below \(b_0=(kt-1)/(k-t)\). The same holds for the reversed normalization. At three \(b_0=1/4\), so the coefficient \(4/7\) improves to **strictly below \(1/2\)**. For all \(q\), the largest atom is less than
\[
          [1+\sqrt{(n-1)(nb_0-1)}]/n
\]
by Cauchy on the rest. The operator norm of \(H\) is strictly below \(\sqrt{b_0}\min(\|p\|,\|\lambda\|)/e\), by applying the bound to absolute values, then Cauchy. For the normalized matrix \(W\), \(\|W-J/n\|_F^2<nb_0-1\). On zero-sum vectors \(W-J/n\) agrees with \(W\), giving a singular norm bound on that invariant subspace. There is no assertion that it is always a contraction in Euclidean norm.


### 5.2 PROVED · A reverse-entry cost for comparison

Let \(x,z\) be probabilities with \(U=K^Tx,\ V=Kz,\ U+kV\le0,\ kU+V\le0\), the T41 (15) obstruction. Put **disjoint** \(a=U_+,\ b=V_+\). Both are nonzero as \(p^TU=\lambda^TV=e\). We have \(U\le a-kb,\ V\le b-ka,\ a,b\le1/k\) since \(U,V\ge-1\). Hence
\[
 H^Ta\ge x+kH^Tb,\qquad Hb\ge z+kHa.                         \tag{H3}
\]
They retain \(p^Ta\ge e+kp^Tb,\ \lambda^Tb\ge e+k\lambda^Ta\) and the strict factor-\(k^2\) spread in \(p_i/\lambda_i\). In addition,
\[
 \boxed{a^T(H-k^2H^T)b\ \ge\
  \max\{a^T(z+kx),\, b^T(x+kz)\}.}                            \tag{H4}
\]
Indeed \(a^THb\ge a^Tz+k a^THa\ge a^T(z+kx)+k^2 b^THa\). Using \(b^THb\) instead gives the other bound. This also works with the original nondisjoint \(a=-(U+kV), b=-(kU+V)\), with the right side multiplied by \(qh\) and both chains equalities, because \(a-kb=qh\,U,\ b-ka=qh\,V\).

**PROVED · Exclusions.** Comparison is impossible if every opposite-entry ratio is strictly below \(k^2\), irrespective of the spread of the equalizers. Under the weak bound existence requires a whole rectangle \(\operatorname{supp}a\times\operatorname{supp}b\) of exact ratios \(k^2\) with \(x,z\) vanishing on the union of these supports. In fact equality also forces \(U=a-kb,\ V=b-ka\) by strict positivity of \(H\) in the two chains. For positive \(x,z\) a strict ratio is necessary somewhere. For the two-label obstruction \(a=\alpha e_r,\ b=\beta e_s\), (H3) demands \(H_{rs}\ge k\max\{\alpha H_{rr}/\beta,\beta H_{ss}/\alpha\}\) in addition to \(H_{rs}\ge k^2 H_{sr}\). Each right side must fit the minimum of both (H1) capacities and the atom bound of (H2). Upper bounds alone do not compare two entries with unknown lower bounds.

**PROVED · Lower bounds from proper thresholds.** Assume now proper threshold validity in both orientations. Let \(r=He_j,\ \sigma=\lambda_j/e,\ g=K^Tr,\ d_i=\sum_l A_{li}^2\). Erase coordinate \(i\) and test at threshold \(\sigma\). On the remaining rows the clipped residual is at most \(r_l+q A_{li}r_i\), since \(Br=\sigma1+e_j\). Using \(hQ(r)=h\sigma^2-2H_{jj}\) and \(hLr=h\sigma1-e_j-g\), expansion yields
\[
 2H_{jj}\le 2r_i[\,1_{i=j}+k g_i\,]+h(q^2d_i-1)r_i^2 .
\]
Apply (H1) to \(g_i\) to get
\[
 2H_{jj}\le 2r_i[1_{i=j}+k((kt-1)\sigma-T_{ij})]
     +[h(q^2d_i-1)-2k(k-t)]r_i^2 .                           \tag{H5}
\]
This holds for **every** admissible row choice and in reverse. It applies to fractional arcs with the squared column sum. Intersect the two scalar quadratic regions with the upper bounds to get genuine two-sided intervals. For example if \(L_{ji}\) is the least positive value allowed by these closed scalar inequalities for the reverse entry and \(C_{ij}\) the upper capacity, \(C_{ij}<k^2 L_{ji}\) at all distinct pairs excludes comparison by (H4). Existence of the lower endpoint follows from \(H_{ii}>0\). The off-diagonal inequalities can use stronger deletion thresholds by T40 (23).

**PROVED · A coupled spectral test and incidence refinement.** Write \(N=-H^TK,\ N'=-HK^T\). Multiplying the original comparison inequalities gives \(kx\le Nz,\ kz\le N'x\). Necessarily
\[
                         \rho(N_+N'_+)\ge k^2.                \tag{H6}
\]
Indeed the nonnegative product dominates \(k^2x\) on \(x\), and iteration gives the assertion. A strict positive supersolution \(N_+N'_+w<k^2w\) is an exact rational certificate of exclusion. One can bound the entries using the pre-substitution deletion inequality above, namely
\[
 N_{ji}=-g_i\le [\,2r_i1_{i=j}+h(q^2d_i-1)r_i^2-2H_{jj}\,]/(2kr_i).
\]
The same test works with any nonnegative upper envelopes of the positive parts. On a graph the comparison rows imply \(B^Tx,Bz\le(q/k)1\) and hence \(x_i,z_i\le1/k\) by strong connectivity. In particular \(k x_j\) is at most the average of the \(k\) largest entries of row \(j\) of \(N\), and similarly for \(z\). These give additional marginal caps.

For a direct implementation of T41 (17), take nonnegative \(c,d,\eta,\xi\) and put \(r=Hc-(T')^T\xi,\ l=H^Td-T^T\eta\), both nonnegative. Let \(P_+=(r-kl)_+,\ Q_+=(l-kr)_+\). Comparison requires
\[
\begin{split}
 k[x^Tc+z^Td-kt\sum(\eta+\xi)]
 &+z^T[B^TP_++k(B+(k-t)I)\eta]\\
 &+x^T[BQ_++k(B^T+(k-t)I)\xi]\le\sum(P_++Q_+).
\end{split}                                                    \tag{H7}
\]
Indeed \(k(r_iU_i+l_iV_i)\le-P_{+,i} V_i-Q_{+,i}U_i\) by splitting at the two ratios, and (H1)'s pre-multiplication version bounds \(TV,T'U\) above. The old scalar choices are constant \(c,d\). Minimize the two separate linear costs using the improved marginal caps above or impose the coupled signed inequalities in the LP. One violating choice suffices. For instance even with \(\eta=\xi=0,\ c=d=e1\), the right side is \(2D_0-\sum_i\min(|p_i-\lambda_i|,h\min(p_i,\lambda_i))\), where \(D_0=\|p-\lambda\|_1/2\). Thus \(2D_0\ge2ke+\sum_i\min(|p_i-\lambda_i|,he/k)\) before charging either incidence cost. **OPEN** whether (H1)–(H7) exclude comparison universally.

### 5.3 PROVED · An inverse-based transport cost on the full graph and deletions

Use a normalized game dual \((x,y)\), \(\sum(x+y)=1\), supported on the retained labels. Work on the full graph or erase one label \(i\). Define
\[
 R^*=(I+A^T)x-(I+A)y,\qquad
 g=K^Tx+Ky,\quad \eta=g_i=q(A^Tx+Ay)_i-1\quad\text{on an erasure}.
\]
The sum of the two game dual outputs is \(g\), hence \(g\le0\) on retained labels. More precisely \(g=\eta e_i-w\) with \(w\ge0,\ w_i=0\), omitting all \(i\)-terms on the full graph. Consequently
\[
 x+H^Tw=Ny+\eta H^Te_i,\qquad
 y+Hw=N'x+\eta He_i .                                         \tag{H8}
\]
In particular a full dual requires \(\rho(N_+N'_+)\ge1\). On deletion the additional entry in the first upper bound is at most \(\eta_+ C_{ij}\) at \(j\), and in the second at most \(\eta_+ C_{ji}\), with the capacities from (H1)–(H2). Use \(k C\) for a constant linear relaxation since \(\eta\le k\), or keep the exact signed column. Dropping the common \(w\) and using the two inequalities also gives a relaxation.

Here is one LP cost which avoids separate worst cases for every pair. Let \(\mathcal P\) consist of the nonnegative normalized pairs with the omitted coordinates zero, (H8), and the following valid local caps on the retained set. Put \(X=\sum x,\ Y=\sum y\). Then \((A^Tx)_j\le Y/k,\ (Ay)_j\le X/k\), and \(x_j\le Y/k\) if there is a retained unit exit, \(y_j\le X/k\) if there is a retained unit entrance. These follow by dropping nonnegative terms from the game dual. Add \(k(R^*_j-R^*_l)\le\mathcal C_{jl}\) whenever a T41 pair bound is valid on the retained graph. In particular the long-pair bound 2 needs the indicated individual caps. On fractional arcs or at sources or sinks one may always use the trivial  \(k\), since each of \(x_j+(A^Tx)_j,\ y_j+(Ay)_j\) is at most its corresponding total. The inequalities (H8) keep the sum of the dual rows, without requiring the two separate row signs.

For signed \(a,b,d\), let \(r=Ha,\ l=H^Tb,\ t_0=l-d\ge0,\ z_0=r+d\ge0\). Put
\[
 R=r-l-hd,\quad s_0=\sum(r-l+d),\quad
 U=a+s_0 1-kd,\quad V=b-s_0 1+kd .
\]
The two actual scores are \(U-(I+A)R,\ V+(I+A^T)R\). In the common-zero test take \(r_i=l_i=d_i=0\) and leave \(a_i,b_i\) free. Require \(U,V\ge1\) on retained labels. Split \(R=R_0+R_1\) there. Charge \(R_1\) by any valid T41 (18) decomposition of cost \(\mathcal T_1\), including zero. Set
\[
 \Psi(R_0)=\max_{(x,y)\in\mathcal P} k(R^*)^TR_0 .
\]
If the polytope is empty, the retained game is strict by separation. Otherwise **\(\Psi(R_0)+\mathcal T_1<k\)** suffices for a strict game. A dual would force \(1\le x^TU+y^TV\le(R^*)^TR\), a contradiction. For example \(R_1=\pi1-\pi^T1\) costs \(\langle\pi,\mathcal C\rangle\) for \(\pi\ge0\). The support function is implemented by LP duality. This includes the old sufficient bound and allows the same dual to limit all pairs in \(R_0\) simultaneously. In Branch 1 a strict deletion game contradicts proper thresholds. A strict full game has no such implication on its own.

### 5.4 PROVED · Signed extension of the aggregate deletion test

There is a direct way to charge **all** the corrected inputs even when the comparison ratios fail. In the notation of [T40 §4.2](dag_turn40_uhp_datg.md) let \(u=t_0+kz_0,\ v=z_0+kt_0\), with scores \(s,s'\) as above. Its (25) remains valid for signed \(t_0,z_0\) provided \(u,v\ge0\) and each deleted total of \(t_0,z_0\) is nonnegative. Indeed on each deletion test \(u/q,v/q\) with the respective deleted totals as thresholds. The two clipped excesses times \(-qh\) sum to
\[
 2(u_{-i}^Ts^{(i)}+v_{-i}^Ts'^{(i)})
 +qh\sum_{j\ne i}\{H_0(t_{0j},s^{(i)}_j)+H_0(z_{0j},s'^{(i)}_j)\},
 \qquad H_0(a,b)=a^2-(a-b)_+^2 .
\]
Here \(s^{(i)}_j=s_j+t_{0i}-A_{ji}u_i,\ s'^{(i)}_j=s'_j+z_{0i}-A_{ij}v_i\). Expansion uses no signs on the unclipped residuals. Every deleted excess is nonnegative in Branch 1, and each cross-label monomial in the pairing survives \(n-2\) times. Same-label terms vanish by looplessness.

Take **any** \(a,b\ge0\) with \(r=Ha,\ l=H^Tb\) of equal nonzero mass \(\sigma\). Choose \(d=(r-l)/h\), so \(R=0,\ u=qr,\ v=ql,\ t_0=(kl-r)/h,\ z_0=(kr-l)/h\). The deleted thresholds are automatically positive. Indeed (H2) gives \(\max(r_j,l_j)<(h/k)\sigma\), since \(b_0\le h^2/k^2\). At three this is equality of constants, at four \(b_0=11/39\), and for \(q\ge5\) use \(b_0<t\le9/16\le h^2/k^2\). To see the claimed monotonicity, \((q-2)\log(1-1/q)\) has negative derivative by \(\log(1-x)\le-x\).

Thus even noncomparable \(r,l\) must obey the following inequality.
\[
\begin{split}
 0\ge{}&2q(n-2)[r^Ta+l^Tb-(k/h)\|r-l\|^2]\\
 &+qh\sum_{i\ne j}\big[
 t_{0j}^2+z_{0j}^2
 -(r_j-a_j-t_{0i}+q A_{ji}r_i)_+^2
 -(l_j-b_j-z_{0i}+q A_{ij}l_i)_+^2\big].                     \tag{H9}
\end{split}
\]
For \(a=b=e1\) the leading bracket is \(2eP-(k/h)\|p-\lambda\|^2\). This gives an explicit discrepancy test with all lost rows included. It is a piecewise quadratic necessary condition, separate from the transport LP. In the balanced case \(p=\lambda\), direct erasure of the equalizer inputs cannot be strict on a binary graph since a predecessor loses \(kp_i>e\) by (H1). Reoptimization on a deletion remains permitted.

**PROVED · Calibration and scope.** On the T39 §6.3 fractional control, all normalized atoms are below \(1/3\) and both normalized squared norms are below \(1/4\) columnwise in the two orientations. The largest opposite-entry ratio is \(2473286858879/393847757096>6\). The control nevertheless violates **each of the six columns** of (H1) at row 2 with \(\Theta_1(2,*)=e_4^T\). This tests the added girth condition on a matrix known to have a triangle. It shows why merely dropping the incidence charges would lose information. **OPEN** whether the combined tests force a contradiction in general. No positive inverse of a legal CH counterexample is used as experimental data.


### 5.5 PROVED · Exactness of unrestricted correction and two controls

There is an exact converse for the **unrestricted signed** score variables in §5.3 and T41 (18). Given any strict game inputs \(t_0,z_0\) on the retained set, extend by zero and take
\[
 r=(t_0+kz_0)/q,\qquad l=(z_0+kt_0)/q,\qquad
 d=(z_0-t_0)/q,\qquad a=Kr,\quad b=K^Tl .
\]
Then \(R=0\), the corrected \(U,V\) are the true scores and scaling gives the required unit floors. All three omitted inputs vanish on deletion. Zero transport suffices. Thus the unrestricted LP is **equivalent** to the game. The utility of inverse and distance bounds is to certify particular restricted choices, for example nonnegative \(a,b\) or prescribed equalizers. No optimization over signed corrections can bypass a genuine deletion dual.

**PROVED · Exact stress controls outside girth.** In the old fractional control the LP succeeds on the full graph and fails on all six deletions, by a strict primal and six normalized duals in the lab. For a positive deletion control change just \(3000A_{05}\) from 1067 to 1076 and \(3000A_{45}\) from 600 to 2160. To specify the rest, the old rates scaled by 3000 were 2999 on \(0\to1\to2\to3\to0\), 3000 on \(4\to0,3\to4,5\to2,1\to5\), 1067 on \(4\to1,0\to5\), 1056 on \(2\to4,5\to3\), and 600 on \(4\to5\). All omitted rates are zero. The changed matrix still has \(H>0\) and admits
\[
 t_0=(828750,769165,821833,826720,0,57941),\quad
 z_0=(824933,824332,775271,828392,0,52910).
\]
Every score exceeds 99 even on the omitted label. This checks the common-zero construction with a strictly positive inverse. **BARRIER.** The control contains a triangle and necessarily fails a proper threshold assertion. The lab replays the exact witness from the rate search. No frequency estimate for that discovery search is used.

## 6. PROVED / KILLED / OPEN · Exterior prices for a half-contact apex

Use \(q=3,\ O_i=C,\ n=|C|\in\{4,5\}\), with \(C\) an induced directed cycle. Write \(I_*=I_i,\ D=F_i,\ b_f=|I_f\cap C|\le2\) for \(f\in D\). No arc goes from \(C\) to \(I_*\). A game dual is nonnegative \(x,z\), not both zero, with \(M^T(x,z)^T\le0\). Put \(X=\sum x,\ Z=\sum z\). For a block \(U\) the forward packing restriction is
\[
                    (I+3A[U])z_U\le z(U)\mathbf1.
\]
Zero block mass is permitted. We will distinguish packing on \(D\) alone from packing on both \(I_*\) and \(D\).

### 6.1 PROVED · Exterior envelope and uniform repairs of both Turn 41 examples

Use \(x=\mathbf1_C/n+d e_i,\ z_C=0\), allowing arbitrary nonnegative prices on the rest. Let \(W_j=z(O_j)\). Define
\[
 L_z=\max\{0,\ \max_{I_*}(2W_j-1),\
                 \max_D(b_f/n+2W_f-1)\},\qquad
 U_z=(Z-2/n-\max_C W_j)/2 .
\]
Empty maxima are ignored. This family works **exactly** when
\[
 L_z\le U_z,\qquad \max_C W_j\le 1/2-1/n,\qquad
              z_f+W_f+2b_f/n\le Z\quad(f\in D).
\]
Indeed the two tests at \(j\) are \(x_j+x(I_j)+2W_j\le X\) and \(z_j+W_j+2x(I_j)\le Z\). At \(i\) both hold automatically. At \(C\) they give the upper bound on \(W_j\) and \(d\le U_z\). At \(I_*\) only the first can bind and at \(D\) both can bind. Thus any \(d\in[L_z,U_z]\) works. The tests with either packing restriction are linear after expanding the maxima.

In the order of [T41 §7.2](dag_turn41_trackA.md), the old exterior vectors on \(u,D',r,s\) were \((0,0,0,0,0,30,30)\) and \((1,5,0,28,21,28,0,0)\). Both violate the forward packing on \(D\). On **both** graphs take instead
\[
                 x=(8/n)\mathbf1_C+2e_i,\qquad
                 z=5e_i+\mathbf1_D .
\]
No predecessor sees \(D\), each cycle vertex sees two of \(D\), and every vertex of \(D\) sees at most two of \(D\). Hence \(1+3d_D^+\le7\le |D|\). At \(C\) the two loads are \(16/n+2+4\) and \(16/n+4+2\), at most \(X=10\) and \(Z=5+|D|\). On \(D\) they are at most \(16/n+4,\ 3+32/n\). All other tests follow directly. This also proves the same repair on every half-contact graph with these upper bounds on contacts (at most two exits to \(D\) from each cycle or exterior vertex, none from \(I_*\), and \(|D|\ge7\)). More generally, \(\mathbf1_D\) can be any nonnegative vector \(w\) of mass at least seven with \((I+3A[D])w\le w(D)\mathbf1\), \(w_f\le1\), \(w(O_j)\le2\) on \(C\cup D\), and \(w(O_j)=0\) on \(I_*\).

### 6.2 PROVED · A dominating exterior set and a local predecessor packing

Let nonempty \(E\subseteq D\) have no parents in \(C\) and send completely to \(D\setminus E\). Define \(B_*=\{j\in I_*:O_j\cap E\ne\varnothing\}\). Assume a probability \(\gamma\) packed forward on \(E\). If \(B_*\ne\varnothing\), assume a probability \(\beta\) packed forward on \(B_*\) with
\[
                  3\beta(O_e)+2\gamma(O_e)\le3\quad(e\in E).
\]
In particular \(\beta(O_e)\le7/9\) suffices. No extra condition is needed if \(E\) is a singleton. Existence of each local packing alone follows by separation from proper weighted CH in the reversed orientation. We only use the displayed packing hypotheses.

Then a dual with \(D\) packed is
\[
             x=\mathbf1_C/n+e_i/5,\qquad z=(3\beta+2\gamma)/5 .
\]
Every \(f\in D\setminus E\) misses both supports in its exits. Indeed \(f\to j\to e\to f\) is forbidden whenever \(j\in B_*\) points to \(e\in E\). At such \(f\) the second load is at most \(4/n\). On \(E\) the stated inequality controls the first load and the second is automatic since \(x(I_e)=0\). At \(I_*\setminus B_*\) the exit mass is at most \(3/5\), and on \(B_*\) it is at most \((3/3+2)/5\). At \(C\) the second load is \(2/n+2/5\le1\). The remaining tests follow from §6.1. If \(B_*\) is empty use \(x=\mathbf1_C/n,\ z=\gamma\). Now \(W_j=0\) outside \(E\) and \(W_e\le1/3\) on it. In either case the packing extends by zero from \(E\) to all of \(D\). This permits arbitrary cycles on the predecessors, arbitrary legal \(D\to C\), and arbitrary internal structures subject to the hypotheses. It also works with incomplete joins from \(E\) if there are no arcs back into \(E\) or \(B_*\) from \(D\setminus E\).

### 6.3 KILLED · Two independent CH packings, with the exact tradeoff

There are infinite strong examples where a forward packing on **both** \(I_*\) and \(D\) is impossible even allowing all first-vector masses and arbitrary \(z_C,z_i\). They also kill the \(D\)-packed ansatz with \(z_{I_*}=0\). We give the sharp amount of mass that has to depart from one of these restrictions.

In block order \(C,P,b,i,F,s\), use squares \(C=(c_j)\) and \(F=(f_j)\), a legal in/out \(d\)-regular \(P\) of order \(m=3d+1\) (for instance the cyclic interval with steps \(1,\ldots,d\)), and three singletons. Use exactly the following extra arcs.
\[
 \begin{gathered}
 P\to\{b,i\},\quad b\to\{i,s\}\cup C,\quad i\to C,\qquad
 s\to C\cup F,\quad F\to P,\\
 c_j,c_{j+1}\to f_j,\qquad f_j\to c_{j+2}.
 \end{gathered}
\]
Indices are modulo four. The cycle \(P\to b\to s\to F\to P\) and the paths through \(i,C\) give strong connectivity. Any mixed cycle through \(P\) needs at least four edges, and the remaining blocks outside \(C\cup F\) are acyclic after removing \(P\) with no return from \(C\cup F\). In \(C\cup F\), the sole return \(f_j\to c_{j+2}\) neither reverses a parent nor returns to its immediate predecessor along \(C\). Also \(f_{j+1}\) returns to neither parent of \(f_j\). This excludes all digons and triangles. We have \(I_*=P\cup\{b\}, D=F\cup\{s\}\). Packing on \(I_*\), summed over \(P\), forces \(z_b=0\). Packing on \(D\) at \(s\) forces \(z(F)=0\).

**PROVED · Sharp inequality.** For every full game dual,
\[
 \boxed{920m\,z_b+(552m+48)z(F)\ \ge\ (12m+8)(X+Z).}
\]
Both axis intercepts after normalization \(X+Z=1\) are attained, as is their segment. At the endpoint \(z(F)=0\) the entire \(D\) packing holds. At \(z_b=0\) the entire \(I_*\) packing holds. Thus the individual restrictions are compatible with game exclusion on this family.

To prove the inequality take the following **per-vertex** game inputs in block order.
\[
 t=(0,0,520m,0,81m-6,0),\qquad
 p=(107m-2,120,128m+32,0,120m,0).
\]
All scores are at least \(\epsilon=12m+8\) except the second scores at \(b,F\), which equal \(\epsilon-920m,\epsilon-(552m+48)\), respectively. Pairing with the dual proves the claim. For the first endpoint take
\[
 \begin{split}
 x&=(116d+44,92,0,392d+136,102d+26,0),\\
 z&=(0,184,4(3m+2),0,0,632d+208).
 \end{split}
\]
For the other take
\[
 \begin{split}
 x&=(m(26+66d),4(17+45d),0,4m(21+57d),m(19+63d),0),\\
 z&=(0,4(29+81d),0,0,m(5+9d),4m(33+93d)).
 \end{split}
\]
Their masses are \(920m\) and \(m(552m+48)\). For an explicit substitution check, let \(R\) be the outgoing count matrix and \(S=\operatorname{diag}(a)^{-1}R^T\operatorname{diag}(a)\) for \(a=(4,m,1,1,4,1)\).
\[
 R=\begin{pmatrix}
 1&0&0&0&2&0\\0&d&1&1&0&0\\4&0&0&1&0&1\\
 4&0&0&0&0&0\\1&m&0&0&1&0\\4&0&0&0&4&0
 \end{pmatrix}.
\]
Substitution makes each coordinate of \(X\mathbf1-x-Sx-2Rz,\ Z\mathbf1-z-Rz-2Sx\) a polynomial in \(d\) with nonnegative coefficients in both cases. The lab expands every coefficient, and likewise checks the stated scores from \(t+R(t+2p)-\mathbf1 a^Tt,\ p+S(p+2t)-\mathbf1 a^Tp\). Convex combination after normalization proves the segment assertion. The two packing violations on this segment, measured by the maximum positive row excess on each block, are precisely \(2z_b\) and \(2z(F)\), by uniformity on \(P,F\). They are also lower bounds for every dual by averaging on \(P\) and testing \(s\).

**PROVED · Sample only.** A seeded deletion and greedy legal completion search from the two T41 examples and the \(d=1\) family member preserved the apex, cycle and half-contact constraints. All 196 distinct strong marked outputs admitted \(D\)-packed duals with unrestricted remaining coordinates. Every feasible vector is reconstructed and tested over the integers.

**OPEN.** A forward packing on \(D\) alone with arbitrary \(z_{I_*}\), and direct game exclusion for all half-contact apexes, remain unsettled. The obstruction above concerns the simultaneous block restrictions. The repair in §6.2 uses a predecessor packing on the vertices actually seeing \(E\), which can violate the global predecessor packing by a provably necessary amount.

### 6.4 PROVED · Two pentagon extensions

**PROVED · One parent per member.** Let \(n=5\), let \(E\subseteq D\) be nonempty and send completely to \(D\setminus E\), with a probability \(\gamma\) packed forward on \(E\). Suppose every member of \(E\) has at most one parent in \(C\). Use \(B_*\) as in §6.2, assume \(E\) sends no arcs to \(B_*\), and when \(B_*\) is nonempty take a forward packed probability \(\beta\) there. Let \(\theta_j\) be the \(\gamma\)-mass with parent \(c_j\), distributing the parentless mass arbitrarily among the five indices. Average the following vectors with probabilities \(\theta_j\), in cyclic order starting at \(c_j\),
\[
 x_C=(9,8,8,8,3),\quad z_C=2e_{j-1},\qquad
 x_i=8,\quad z_E=12\gamma,\quad z_{B_*}=20\beta .
\]
If \(B_*=\varnothing\) put the last 20 at \(i\). All unspecified entries vanish. The masses are \(X=44,Z=34\). At a cycle label \(c_l\), bound \(W_l\) by averaging \(z_{l+1}+12[\,l=j\,]\). Both loads are within \(44,34\) by the five cyclic entries. On \(I_*\), exit mass is at most 22 off \(B_*\), and at most \(2+12+20/3\) on it. The second row there is automatic. On \(E\), \(x(I_e)\le9,\ W_e\le2+12/3,\ z_e+W_e\le14\). At \(f\in D\setminus E\), there are no exits to either \(E\) or \(B_*\). In each component of the average put \(U=x_C(I_f),\ W=z_C(O_f)\). Then \(U\le17,\ W\le2\). Equality \(U=17\) requires \(c_j\to f\), forbidding \(f\to c_{j-1}\) by girth. Hence \(2U+W\le34,\ U+2W\le21\) componentwise. The rows at \(i\) also hold. The price on \(D\) is packed by extension by zero.

**PROVED · Two parents and common predecessors.** Now permit both parents at every \(e\in E\). Assume \(B_*\ne\varnothing\) and each of its members sends to **all** of \(E\). Let \(P\) consist of vertices of \(I_*\setminus B_*\) sending to some member of \(B_*\), and put \(J_*=P\cup B_*\). Assume the internal weighted CH minimum incoming-mass bound \(1/3\) on \(B_*\) and \(J_*\) for every probability, as follows from the proper weighted assertion on reversal. Retain a forward packed probability \(\gamma\) on \(E\).

There is a nonnegative \(w\) on \(J_*\) of mass 8 with \(w(P)\le3\), \(w(O_j)\le3\) on \(B_*\), and \(w(O_j)\le6\) on \(P\). By separation it suffices, for each probability \(p\) on \(J_*\), to attain \(p^TAw\le3b+6a\), where \(a=p(P),b=p(B_*)\). Let \(x\) be the smallest \(p(I_j)\) on \(B_*\). If \(x\le1/3\), put 8 there. Otherwise some label of \(P\) has incoming mass at most \(1/3\), and \(x\le a+b/3\) by the internal bound on \(B_*\) (trivial if \(b=0\)). Put 5 at a minimizer on \(B_*\) and 3 at the indicated label of \(P\). The cost is at most \(5(a+b/3)+1\le6a+3b\). This proves existence of a common \(w\).

Use \(x_C=2\mathbf1_C,\ x_i=2,\ z_E=3\gamma,\ z_{J_*}=w\), with other entries zero. Thus \(X=12,\ Z=11\). On \(C\) the loads are at most \(6+6,8+3\). On \(I_*\) the exit price is at most 6 since \(B_*\) pays at most \(3+3\), \(P\) misses \(E\), and other predecessors miss both \(E,B_*\). Members of \(E\) cannot hit \(B_*\) or \(P\) by digon and triangle exclusion. Thus \(z_e+W_e\le3\) and \(x(I_e)\le4\). On \(D\setminus E\), \(W_f\le3\) as exits miss \(B_*\cup E\), and \(x(I_f)\le4\). Both tests follow, including at \(i\). This handles in particular a dominating singleton with a nonempty predecessor block regardless of its two cycle parents. The argument uses the indicated smaller weighted hypotheses only. **OPEN** without the dominating structure or the smaller weighted hypotheses.

**PROVED · Additional targeted search.** A second independent stream used four exterior layers with complete cyclic joins, or a singleton sending to the entire remaining exterior with two parents in \(C\). It retained 120 and 94 distinct strong marked outputs respectively, all with rational \(D\)-packed duals. In the four-layer square case the positive vector \((4,4,4,1,1,1,1)/16\) is tight in both directions on \(D\). Pair any exterior packing with this vector to force equality everywhere, then use invertibility modulo three to get uniqueness after normalization. In the singleton case its packing row forces zero mass on the rest of \(D\). The lab checks the structural predicates and the full duals, permitting zero total exterior mass. These are separate streams, with no claim of disjointness from the 196 earlier outputs.

## 7. PROVED / OPEN · Parallel conditioning on balanced cores and new strict primes

Use the original weak system
\[
 0\le t\le1,\qquad y\ge0,\qquad {\bf1}^Ty\le1,\qquad s=Bt-1\ge0,\qquad Lt=B^Ty .
\]
Strict means \({\bf1}^Ty<1\). For each label test \(s_x=0\) and \(y_x=0\) separately on this **original weak** polytope. An empty face forces its partner to vanish. Test strictness after imposing all forced equations at once.

### 7.1 PROVED · A pointwise subtraction and a core inverse formula

Take any legal core with a positive probability \(p\) satisfying \(Bp=B^Tp=1\), hence \(Lp=1\). Attach possibly empty groups \(E_i\) at its positions. Each extra vertex at \(i\) receives from exactly the core predecessors of \(i\), sends to \(i\) and all its core successors, and has no other core contacts. Between groups allow arbitrary subsets of the joins induced by core arcs. Interiors are arbitrary legal graphs. A cycle using two positions projects after contracting stationary steps to a closed core walk. Within a position the core vertex has no edge back into its group. This proves legality. The uniform construction in T41 extends immediately to \(t=y=p\) on the core and zero outside. Each exterior price face and each core slack face is feasible, so no label has a double-empty pair.

Write \(a,u\) for the two core vectors, \(b,v\) for exterior totals by group, \(D=a+b,\ Y=u+v,\ X={\bf1}^TD\), and \(e\) for core slacks. Matrices in the following identities are on the core. Direct grouping gives
\[
 BD=1+e+b,\qquad LD=B^TY+b+kv,\qquad
 X-1=p^T(e+b),\qquad 1-{\bf1}^TY=p^T(kv-e).
 \tag{7.1}
\]
For \(x\in E_i\), let \(m^+,m^-\) be the input masses missed by \(x\) in the allowed successor and predecessor groups, and \(w^-\) the missed incoming price. Subtract the stationarity row at \(x\) from that at \(i\). The internal left side at \(x\) is at least \(t_x\), while the internal right side is at most \(qv_i-ky_x\). Thus
\[
 a_i\ge u_i+ky_x+t_x+(q/h)(m^++m^-)+qw^- .
\]
The slack difference gives \(s_x=e_i+ka_i+t_x+q\,t(O_x\cap E_i)-qm^+\). Eliminating the missing mass yields
\[
 s_x\ge e_i+a_i+kt_x+h(u_i+ky_x)+q\,t(O_x\cap E_i)+qm^-+qh w^-.
 \tag{7.2}
\]
In particular **one** zero exterior slack forces \(a_i=e_i=u_i=0\), hence \(b_i=v_i=0\) by the first inequality at *every* member of that group. All incident missed inputs and missed incoming prices vanish. This conclusion needs neither testing probabilities nor input caps.

Set \(U=B^{-1}\), which exists since \(\det B\equiv1\bmod q\). Using \(hL=qJ-B-B^T\) in (7.1) gives
\[
\begin{aligned}
 D&=p+U(e+b),\\
 h(D-Y)&=M e+P b+hk U^Tv,\\
 M&=kU+U^T-qpp^T,\qquad P=k(U+U^T)-qpp^T.
\end{aligned}\tag{7.3}
\]
Indeed \(B^T(D+hY)=(qX-1)1-e-kb-hkv\). These formulas retain arbitrary empty groups.

* With a single occupied position (7.2) would give \(v=0\), hence \(e=0\) by (7.1), and then \(b=0,\ D=p\), a contradiction. All exterior prices are forced to zero, excluding strictness.
* When a nonempty group has a probability \(\beta\) with \(B_{E_i}\beta\le1,\ L_{E_i}\beta\ge1\), averaging its stationarity rows before subtraction gives \(a_i\ge b_i+u_i+kv_i\). Thus \(D_i-Y_i\ge 2b_i+h v_i\). If every position of a nontrivial core is occupied and has this test, summing and using (7.1) gives \(2\sum b+h\sum v\le p^T(b+kv)\). Every \(p_i\le1/q\) by a preceding row of \(Bp=1\), since \(B^Tp=1\) precludes sources. This forces \(b=v=0\), so even the initial system excludes strictness.
* More generally take any nonzero \(z\ge0\) supported on tested positions and strictly positive at every occupied position. Put \(\rho=\max_i (z^TM)_i/p_i\), replaced by zero if negative. The following componentwise bounds on the occupied positions alone exclude strictness when \(\rho>0\),
\[
 (z^TP)_i\le2h z_i,\qquad hk(Uz)_i+k\rho p_i\le h^2z_i.
 \tag{7.4}
\]
Indeed apply \(z^T\) to (7.3) and use \(p^Te<kp^Tv\) under strictness. If \(\rho=0\) it suffices to require the second inequality strict, since strictness requires \(v\ne0\).

There is also an arbitrary-occupancy block extension of T41 §8.5. Use a \((q+1)\)-cycle of arbitrary balanced tight core blocks with complete successive joins. Attach \(E_i\) before the *whole* block \(i\), with its previous block sending to it, with all exits to blocks \(i,i+1\), and with arbitrary subsets of the consecutive exterior joins. Require the reverse test above at each nonempty group. Test each core block by its own balanced probability. Its internal input and price appear with coefficient one in the corresponding tested rows, since the internal \(B^T,B,L\) send that probability to \(1\). All outside terms are constant across that block. Hence the block totals obey exactly T41 (24) with indices shifted by one and with the identical tested group inequalities. Its proof of \(q(a_i+a_{i+1})>1\) at each occupied position and the ensuing first-round exclusion applies to these totals. The block sizes and balanced interiors are unrestricted.

### 7.2 PROVED · Interval cores, every cutoff, a deleted exterior join

Let the core be \(C_N^{1,\ldots,d}\), \(N=qd+1,\ d\ge2\), with two nonempty groups at **any** positions \(i\to j\). Delete their entire exterior join. There are no other groups. The interiors need no testing hypothesis. The original round forces every price in \(E_j\) to zero, and these equations alone exclude strictness.

In fact if a slack in \(E_j\) vanishes, (7.2) gives \(v_j=0\) and \(v_i=0\) from missed incoming prices. So \(e=0\) by (7.1). Subtract successive tight core rows to obtain
\[
 qD_{\ell+d}=k a_\ell+qb_\ell+a_{\ell-1}.
\]
The forced zero \(D_j=0\) propagates backwards in steps of \(d\) through the entire core, impossible since \(\gcd(d,N)=1\). After imposing \(v_j=0\), the pointwise estimate before (7.2) gives
\[
 h(D_j-Y_j)\ \ge\ h b_j+q b_i+hq v_i.
 \tag{7.5}
\]
Here \(p=1/N\) in every coordinate. If strict, \(v_i>0\) and \(\sum e<kv_i\). Comparing (7.5) with (7.3) suffices as soon as
\[
 P_{jj}\le h,\qquad P_{ji}\le q,\qquad
 k\max(0,\max_\ell M_{j\ell})+hk U_{ij}<hq .
 \tag{7.6}
\]

**PROVED · The required bounds on the interval inverse.** In each column of \(U\), take the source to be 0 and write \(u_l=U_{l0}\). Row subtraction yields
\[
 q u_{\ell+d}=k u_\ell+u_{\ell-1}+[\,\ell=0\,]-[\,\ell=1\,].
\]
A maximum propagates backwards by \(d\) unless at the positive source of this recurrence. Consequently \(\max u=u_d\le u_0+1/k\).

For a diagonal estimate let \(S\) denote the forward shift by \(d\), and define \(f(z)=(1-\sum_{a=1}^k z^a/k)^{-1}\). Away from constants the eigenvalue function of \(U\) is \(1-(q/k)f(z)\). Indeed, writing the ordinary forward shift as \(S^{-q}\), multiplication of \(B\) by \(1-S^q\) gives \(qS-k-S^q\). On constants \(U\) acts by \(1/N\). Write
\[
 f(z)=\frac{2/q}{1-z}+g(z),\qquad
 g(0)=1-2/q,\qquad g(1)=2h/(3q).
\]
The last value follows by expanding the denominator at 1. Let \(c_m=[z^m]f(z)\). Then \(c_0=1\), negative subscripts give zero and subsequent terms average their previous \(k\) terms. The window \(1,\ldots,k\) has values \((1+1/k)^{m-1}/k\) and oscillation less than \(7/(4k)\) since \(\exp(1)<11/4\). Each new disjoint window has oscillation at most \(\theta=h/(2k)\) times the previous one. Indeed row \(r\) of the averaging map includes old position \(l\) with weight at least \(l/k^2\). For \(l\ge r\) it enters directly, and for \(l<r\) it enters via each of the first \(l\) new terms. The common weights sum to \(1-\theta\). The nested intervals thus converge to a point, necessarily \(2/q\) by taking the limit of \((1-z)f(z)\) as \(z\uparrow1\). This last step follows by bounding the geometric weighted average beyond any fixed initial segment. In particular \(g\) has absolutely summable coefficients \(g_m=c_m-2/q\).

Averaging the eigenvalue function over the \(N\)-th roots, pairing the nontrivial roots in the pole term and retaining the constant eigenvalue separately, now gives
\[
 u_0=\frac1{N^2}-\frac h{3kN}-\frac qk\sum_{\ell\ge1} g_{\ell N}.
\]
Since \(N\ge2k+3\), the tail has absolute value at most \((7/(4k))\theta^2/(1-\theta^2)\). Set
\[
 C=1+\frac{7(k-1)^2}{4k(3k-1)}.
\]
Thus \(u_0\le1/N^2+(C-1)/k,\ \max U\le1/N^2+C/k\). For \(k\ge3\) the three left sides of (7.6) are at most
\[
 2(C-1)+h/N^2,\qquad 2C+h/N^2,\qquad 2kC+hk/N^2 .
\]
Subtract these from the respective right sides and replace \(N\) by \(2k+3\). All three differences have positive numerator with nonnegative coefficients in \(k-3\) after clearing positive denominators, checked symbolically in the lab.

At three use the exact row formula in step-\(d\) order,
\[
 U_{0,rd}=[r=0]-\tfrac12+(r-1/6)/N+1/N^2-R_r,\qquad
 R_r=\frac{(-1/2)^r}{2(1-(-1/2)^N)},\quad 0\le r<N.
 \tag{7.7}
\]
Indeed \(3/(2-z-z^2)=1/(1-z)+1/(2+z)\). The first inverse with constant eigenvalue set to zero has coefficients \((N-1-2r)/(2N)\) by differencing. The second has coefficients \(R_r\), and the constant component is corrected to \(1/N\). Since \(N\ge7\), \(U_{00}<1/40\) and \(\max U<21/40\). For \(r>0\),
\[
 M_{0,rd}=-1/2+(r-1/2)/N-2R_r-R_{N-r}<5/6.
\]
For \(r\le N/2\) bound the geometric terms by \((1/2+1/32)128/127\). Otherwise use \((1/16+1/4)128/127\) plus \(1/2\). The diagonal is smaller than \(5/6\) as well. Thus (7.6) follows from \(4/40<1,\ 4(21/40)<3,\ 2(5/6)+2(21/40)<3\). This finishes the proof for all cutoffs.

### 7.3 PROVED · Strict strong primes in this theorem, without double-empty pairs

At \(q=3\) take singletons at \(i=0,\ j=d-1\) and keep the missing join. This yields strict primes for **all sufficiently large** \(d\). The core is strong and each added vertex has both kinds of contacts. To see core primeness, any module containing two vertices with forward separation between 1 and \(N/2\) also contains the immediate successor of the first. Unless already present, it distinguishes them by receiving from the first and not the second. Two consecutive members force the vertex \(d+1\) ahead of the first, which receives from the second alone. Applying the first observation to the second and this new member propagates consecutive membership around the cycle. A module meeting the core twice must therefore contain the core, then both extras. A module meeting it just once and containing an extra at position \(l\) must meet it at \(l\). Indeed the extra has \(d+1\) core exits, so the matched vertex must be among them. The two core predecessor intervals must then coincide. The other extra distinguishes this pair by the deleted join. The two extras also differ on the core.

For the strict point take \(b=0,\ v=\epsilon e_j^{\rm unit}\), and set the core slacks equal to \(\epsilon(\xi e_{2d}^{\rm unit}+\eta e_{3d}^{\rm unit})\). Use (7.3) to define \(D,Y\), then take \(a=D,\ u=Y-v\). The exterior equations reduce exactly to
\[
 M_{\{0,j\},\{2d,3d\}}\binom{\xi}{\eta}
 =\binom{0}{1}-2\binom{U_{j0}}{U_{jj}} .
\]
The missed join contributes neither input nor incoming price. Since \(j=4d\bmod N\), (7.7) gives the respective limits
\[
 \begin{pmatrix}-3/4&-3/8\\3/8&3/4\end{pmatrix},\qquad
 \binom{-1}{1}.
\]
The limiting solution is \((8/9,8/9)\). The determinant stays nonzero, both coordinates remain positive, and their sum stays below 2 for all sufficiently large \(d\). For each such \(d\), sufficiently small positive \(\epsilon\) preserves core positivity and caps and both positive exterior slacks by continuity at the balanced point. Equation (7.1) gives strict deficit \(\epsilon(2-\xi-\eta)/N\). Thus the conditional exclusion of §7.2 applies nonvacuously to an infinite prime family.

### 7.4 PROVED · Arbitrarily many occupied and unoccupied positions

Use the interval core with \(r=q+1,\ d=1+lr,\ l\ge1\). Place tested nonempty groups at every multiple of \(r\) and nowhere else. Allow arbitrary subsets of all eligible joins, including empty joins. Here \(N=r(1+ql)\), so both the number of groups and the number of holes are unbounded. Already the original system has no strict column.

To check (7.4), take \(z\) to be the indicator of this residue class. On \(r\)-periodic vectors \(B\) acts by \(I+qS_1+qlJ_r\), with \(S_1\) the single shift on the \(r\) residues. Hence \(Uz,U^Tz\) are opposite shifts in order of the same coefficient list
\[
 c_a=\frac{(-q)^a}{1-(-q)^r},\quad 0\le a<r,
 \qquad\text{with }-1/r^2+1/(Nr)\text{ added to every entry}.
\]
At a group both values are \(c_0-1/r^2+1/(Nr)<0\). Indeed \(N\ge r^2,\ |c_0|\le1/(q^r-1)< (r-1)/r^3\). Thus the input bound in (7.4) holds. The maximum coefficient of \(z^TM\) is
\[
 m_*=\max_a(k c_a+c_{-a\bmod r})-q/r^2.
\]
Consequently the price test reduces to \(hk(c_0-1/r^2+1/(Nr))+k\max(0,m_*)<h^2\). For \(q\ge4\), use \(\max c_a\le1/k\) and \(q-kq/r^2<h^2\). At three, \(\max(2c_a+c_{-a})=57/80,\ c_0=-1/80,\ N\ge16\), giving a strict bound as well.

### 7.5 PROVED · Diverse prime search, sampled scope

The independent search used the T41 §8.1 five-pair seed, random saturations from a directed cycle, shifts with two or three orbits, random interval attachments and stars of deleted exterior joins. No seed came from the T41 §8.3 construction. Every LP input passed exact legality, strong connectivity, positive degrees and pair-closure primeness tests. The closure starts with a pair and repeatedly inserts every vertex distinguishing current members in either incidence direction. A proper terminal closure is a module, and every proper nonsingleton module contains such a closure.

The fixed seed is 431473. At each order 10 through 20 the search attempts six saturations, plus four orbit completions per available shift size. At orders at least 12 it tries up to 32 random attachments with \(d=\lfloor(n-3)/3\rfloor\), stopping after two strict starts. It also tries stars with two through four exterior labels. Annealing from the five-pair seed and strict random starts alternates arc toggles with a reattachment move on interval cores. Each step tries up to four new admissible LP states, subject to an 80-position proposal budget, stopping at a strict trial. Four steps use the integer score
\[
 (2n+1)^2\,\#\{\text{double-empty pairs}\}
 +(2n+1)\,\#\{\text{individually conclusive forced equations}\}
 +\#\{\text{forced equations}\}.
\]
Worse proposals with increase \(\Delta\) are accepted when a uniform million-grid fraction is below \(T/(T+\Delta)\), with \(T=4,3,2,1\). Each face test uses an exact feasible point or Farkas certificate. A point is reused wherever it already exhibits a zero. All individual and simultaneous strict exclusions are certified independently on the original weak system.

Of **264** distinct labeled LP inputs, **27** admitted strict columns, comprising eight random interval starts, five stars, one five-pair seed, one orbit completion and twelve edits. There were at least **17** nonisomorphic strict graphs by the sorted joint signatures of indegree, outdegree and the diagonal of \(A^4\). Only two strict graphs had a double-empty pair. The other 25 had at least 16 distinct signatures. All 13 strict interval and star starts forced precisely the exterior price equations among equations arising from empty slack faces. Across all strict trials there were 412 forced equations, every batch excluded strictness and every batch had at least one individually sufficient member. No survivor required second-round or full-split testing.

**OPEN.** Arbitrary partial occupancy and missing joins on every interval core, and the universal one-round assertion even just for primes, remain unsettled. The entire search is sampled. The proof of §7.2 concerns arbitrary group sizes and interiors and is independent of these trials.



## 8. PROVED · Verification scope and open boundaries

**PROVED · Replay protocol.** From this directory run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn43_trackA_lab.py
~~~

The lab imports the read-only T39 and T41 graph, reconstruction and QP routines. It uses no external data files. Integer masks and Boolean powers check graph predicates. HiGHS proposes LP points or supports. Integer homogeneous witnesses with positive scale certify feasible points. For \(Lw\ge0,\ Ew=0,\ w\ge0\), nonnegative \(\alpha\) and signed \(\beta\) satisfying \(\alpha^TL+\beta^TE\le-d^T\) exclude \(d^Tw>0\). A weak feasibility test uses the scale as \(d^Tw\). Exact matching primal and dual values certify optimum claims. The convex shipment programs use feasible rational mixtures and their global supporting gradients. SymPy and fractions check the displayed controls and polynomial identities. Search counts use fixed labeled streams, with no exhaustive claim across orders. Discovery controls are replayed by their exact data. The all-parameter arguments rely on the proofs above.

**OPEN.** No step here implies unrestricted CH or a general exclusion of the two-vector game. In particular there is no proof that all minimal selector fibers pass (S3), that a genuine global slack minimum always falls under (P5) or escapes (P6), that (H1) rules out every comparison, that exterior packing alone always suffices, or that every prime strict system dies in one parallel round.

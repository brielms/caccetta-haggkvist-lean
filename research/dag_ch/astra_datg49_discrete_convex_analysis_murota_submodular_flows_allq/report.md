# Integral boundary flows and the arithmetic of directed scores

**Directed Algebraic and Topological Graph Theory · Pillar 49**  
**For every integer \(q\ge2\)**

## Abstract

An integral flow can send a vertex budget to a choice of ancestors. A score charges the same row mass at every successor and also charges its own coordinate. We determine several consequences of this difference.

Contracting prescribed shores and eliminating the remaining vertices gives a family of submodular flows whose two-terminal capacities contain the entire two-sided return tower. We obtain integral prices, a substitution rule and a distance-dependent cost formula. For the score packing we characterize ordinary integrality, box integrality and the two discrete exchange properties separately. On \(I(qd+1,d)\) we compute the integer optimum and closest optimal rounding at every dilation. The maximum additive loss on substitution trees of height \(h\) is exactly \(h(q-1)\).

Two costs on disjoint shortest returns give explicit valuated matroids. Integer separation gives weighted girth criteria with prescribed choices of rows and head capacities. The criteria work at the least possible denominator on two families of irregular prime graphs. Finally two strong graphs agree on the entire directed unit cut energy, the labelled radius-\(q\) expansion rank and a family of circulation optima, although one attains equality in the weighted bound and the other has strict slack.

The unrestricted Caccetta–Häggkvist conjecture remains open here. The accompanying program checks finite instances of the formulas and certificates.

## 0. Conventions and inputs

Let \(D=(V,E)\) be finite, nonempty, simple and loopless, with adjacency \(A\) in tail rows. Write \(O(i),I(i)\) for open successors and predecessors, \(n=|V|\), \(M=I+qA\), and \(\Delta\) for the probability simplex. We assume **\(q\)-freeness**, the absence of a positive closed walk of length at most \(q\). For \(S\subseteq V\), \(C_r(S)\) is the outgoing ball of radius \(r\), including \(S\). A superscript minus reverses the graph. We abbreviate singleton arguments. Put \(x(S)=\sum_{i\in S}x_i\).

We use [Pillar 19, Proposition 1 and §3](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) in the notation
\[
 P=\{p\ge0:M^\top p\le\mathbf1\},\qquad
 \beta=\max_{p\in P}p(V)=\min_{x\ge0,\ Mx\ge\mathbf1}x(V),
 \qquad v_q=\max_{w\in\Delta}\min_i(Mw)_i=1/\beta .
\]
The weighted assertion is \(v_q\le1\), or \(P\cap\Delta\ne\varnothing\). Unit weights give the literal bound \(n\ge1+q\delta^+\). We use the finite shifted game throughout. The repository's soft-kernel predicate has a different domain. Every principal score matrix is invertible, being the identity modulo \(q\). A solution of \(M^\top p=\mathbf1\) has no zero coordinate by Cramer's rule modulo \(q\).

Write \(C_m\) for a directed cycle when no ball argument is present, and \(T_d=I(qd+1,d)\) for the circle with forward steps \(1,\ldots,d\), \(d\ge1\). An offset \(a\in[1,qd]\) has distance \(\lceil a/d\rceil\). The graph is free by the step sum. In \(G[H_i]\) all internal arcs remain and each base arc gives a complete join. A closed walk crossing blocks projects, after deleting stays, to a positive closed walk. We use nonempty free factors throughout. A module has identical incidences in both directions to every outsider. A prime graph has only singletons as nonempty proper modules.

### The discrete conventions

Write \(a_+=\max(a,0)\), \(\delta_X=0\) on \(X\) and \(+\infty\) elsewhere, and
\(f^\bullet(p)=\sup_{x\in\mathbb Z^V}\{p\cdot x-f(x)\}\) at integer \(p\).
The \(L^\natural\) inequality is
\[
 g(p)+g(p')\ge g\!\left(\left\lfloor(p+p')/2\right\rfloor\right)
                +g\!\left(\left\lceil(p+p')/2\right\rceil\right),
\]
with coordinatewise rounding. For \(M^\natural\), whenever \(x_i>y_i\) in the finite domain, there is a deficit index \(j\) with \(x_j<y_j\), or a formal dummy \(j=*\) with \(e_*=0\), such that
\[
 f(x)+f(y)\ \ge\
 f(x-e_i+e_j)+f(y+e_i-e_j).
 \tag{1}
\]
On a fixed total this is \(M\)-convexity. Set properties refer to indicators. We use the integer-valued conjugate pairs of [Murota, *Discrete Convex Analysis*, Ch. 8](https://epubs.siam.org/doi/10.1137/1.9780898718508.ch8) and the network viewpoint of [Murota, *On Basic Operations Related to Network Induction*](https://arxiv.org/abs/2001.03018). Proofs for the networks needed here follow below.

An integer conjugate alone cannot characterize an arbitrary extended function without biconjugacy. Deleting the middle lattice point of \([0,2]\) leaves its support function unchanged and destroys exchange. Also, cut energy is invariant under constant shifts, so strict midpoint convexity fails. For flows we use **outflow minus inflow**, \(\partial f(S)=f(\delta^+S)-f(\delta^-S)\).

## 1. A discrete price calculus

### Theorem 1. Three conjugate pairs and their envelopes

All costs, lengths, item multiplicities and finite bounds in discrete statements are integral unless specified otherwise. For a network with finite bounds \(l\le u\), set
\[
 F(z)=\min_{\partial f=z,\ l\le f\le u} c\cdot f,\qquad
 H(p)=\sum_{ij}\max_{l_{ij}\le a\le u_{ij}}a(p_i-p_j-c_{ij}).
 \tag{2}
\]
Use integer flows and the empty minimum convention. Then \(F\) is \(M\)-convex, \(H\) is \(L^\natural\)-convex and they are mutual discrete conjugates. In particular
\[
 g_D(p)=\sum_{ij\in E}u_{ij}(p_i-p_j)_+,\qquad
 g_D^\bullet=\delta_{\{z:\ z(V)=0,\ z(S)\le u(\delta^+ S)\ \forall S\}}
 \quad (u\ge0).
 \tag{3}
\]
The set on the right is read on the lattice. For nonnegative lengths the indicator of \(p_j-p_i\le\ell_{ij}\) has conjugate
\[
 \min\{\ell\cdot f:f\ge0,\ \partial f=-z\}
 =\min_{\pi}\sum_{a,b}d_\ell(a,b)\pi_{ab},                           \tag{4}
\]
where \(\pi\) transports \(z^-\) to \(z^+\), omitting unreachable pairs. This too is a mutual \(L^\natural,M\) pair.

Finally, for each item \(t\) place \(w_t\ge0\) identical units at recipients in a nonempty set \(P_t\), at tariffs \(a_{ti}\). Let \(K(x)\) be the minimum cost with receipt vector \(x\). Its conjugate is
\[
             K^\bullet(p)=\sum_t w_t\max_{i\in P_t}(p_i-a_{ti}).       \tag{5}
\]
Allowing discarded units at zero cost adds \(0\) inside each maximum and changes \(M\) to \(M^\natural\). Translating receipts by \(-w\) for items indexed by vertices subtracts \(p\cdot w\) in (5). All these formulas have zero integrality gap at integral data. The displayed potential formulas on real arguments, including the Bellman indicator, are exactly the lower convex envelopes of their lattice values.

**Proof.** We record the network facts used throughout. After subtracting lower bounds, prescribed divergence is feasible precisely when totals balance and each shore's required net outflow is at most its outgoing capacity. Add a supersource feeding the positive supplies and send the negative supplies to a supersink. A cut failing to saturate the supplies is exactly a violated shore. Path augmentation gives integral feasibility for integer data. With finite integral bounds and balances the full polytope is integral. At a fractional point, fractional arcs have no vertex of degree one by balance. Perturb around an undirected cycle of such arcs in both signs. A vertex therefore has no fractional arc.

The residual network has a forward arc of cost \(c\) for any available increase, and a reverse arc of cost \(-c\) for any available decrease. A negative residual cycle permits improvement. Conversely without one, shortest labels \(p\) from a new zero-cost source satisfy \(c_{ij}+p_i-p_j\ge0\) on forward residual arcs and the reverse inequality on arcs above their lower bounds. The labels are integral for integral costs. Each arc now minimizes its reduced cost. This proves optimality against real competitors and furnishes integral prices even for real bounds whenever an optimum exists.

Take optimal flows at \(x,y\), orient their difference positively by reversing negative entries, and start at a surplus \(i\). A deficit \(j\) is reachable, since otherwise the reachable set has positive divergence and no exit. Exchanging a unit on such a path preserves both boxes and combined cost. This proves (1), also with fixed balances at hidden nodes. An unobserved disposal node permits the dummy exchange. Independent maximization proves (2) in the forward direction. At an optimal flow the negative of the shortest labels supports the arc maxima in (2). For impossible balances an integer shore indicator scaled without bound, or a constant, separates. This gives the reverse conjugacy and (3).

For (4), unequal totals are separated by constants. For balanced totals, erase cycles and split into paths, obtaining a bounded search at fixed demand. Use unbounded forward residual arcs for the optimality test. The resulting labels are Bellman feasible, tight on used arcs. Infeasible balanced demands are separated by a closed outgoing shore with excess supply, using the negative of its indicator. Conversely a violated Bellman inequality is detected by arbitrarily many copies of one arc.

For (5) use a bipartite network from items to recipients with fixed item supplies, adding a dummy recipient for disposal. The same path proof, with receipt signs reversed, gives exchange. At optimality the shortest labels on recipients make every used choice maximize \(p_i-a_{ti}\), by the forward and backward residual inequalities. No upper bound on a choice arc is needed. Normalize the dummy label to zero. Infeasibility is separated by a supply cut, a negative coordinate or a total constraint. Thus (5) recovers the exact minimum by conjugating back.

A difference of two coordinates at the rounded midpoints gives the two nearest integers bracketing the average difference. Univariate convexity proves the assertion for (2) and the Bellman domain. For a maximum in (5) each rounded value is bounded by the corresponding rounding of the average of the two endpoint maxima. This uses integral tariffs. For the envelope, write a real vector as the mean of \(\lfloor p+\theta\mathbf1\rfloor\), \(0\le\theta<1\), with uniform \(\theta\). All differences stay within one unit cell, all integer difference constraints persist, and the maximum commutes with this common rounding, including a fixed zero option. Each indicated convex extension is therefore attained by a convex combination at its own height. This argument also works for their sums and intersections of the stated domains. \(\square\)

The Bellman projection from upper data \(h\) is the greatest feasible minorant \(p_v=\min_u(h_u+d_\ell(u,v))\), by path summation and the triangle inequalities. This particular min-plus operation preserves integral data. No closure of arbitrary infimal convolutions is needed.


## 2. Ball assignments, substitution and pinned flows

### Theorem 2. Substitution before and after conjugation

Use \(1\le r\le q\). Give target \(y\) supply \(w_y\) and use \(P_y=C_r^-(y)\). The maximum receipts in \(S\) are \(\rho_r(S)=w(C_r(S))\), a monotone submodular rank. With disposal the attainable vectors are exactly \(x\ge0,\ x(S)\le\rho_r(S)\). Without it impose \(x(V)=w(V)\). Thus \(b_r=\rho_r-w\) has the base of translated receipts of [Pillar 4, Theorem 1](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). In particular the zero-tariff translated indicator and the level extension
\(\widehat b_r(p)=\sum_y w_y(\max_{i\in P_y}p_i-p_y)\)
are mutual discrete conjugates by (5). The same construction with \(P_y=I(y)\) gives open out-neighborhood rank, with disposal for empty lists. The rank itself is a set function. Exchange concerns the receipt vectors.

For \(D=G[H_i]\), write \(S_i=S\cap V_i,\ J=\{i:S_i\ne\varnothing\}\), \(W_i=w(V_i)\), and \(U=\bigcup_{i\in J}(C_r^G(i)\setminus\{i\})\). Then
\[
 \rho_r^D(S)=W(U)+\sum_{i\notin U}w(C_r^{H_i}(S_i)).                 \tag{6}
\]
For the costed version suppose the external tariff for target \(y\in V_i\) and recipient in block \(j\) is \(a_{yj}\), constant within that recipient block. Write \(R_i=C_r^{G,-}(i)\setminus\{i\}\), \(p_j^*=\max_{v\in V_j}p_v\).
The local maximum for \(y\) in (5) becomes
\[
 \max\left\{\max_{v\in C_r^{H_i,-}(y)}(p_v-a_{yv}),\
                 \max_{j\in R_i}(p_j^*-a_{yj})\right\}.               \tag{7}
\]
On the receipt side choose nonnegative integral exports \(e_{yj}\) with \(\sum_j e_{yj}\le w_y\), and internal receipts \(0\le z_i\le x|_{V_i}\). The minimum cost is
\[
 \min\left\{\sum_{y,j}a_{yj}e_{yj}+
       \sum_i K_{H_i}^{\,w-e}(z_i):
       x(V_j)-z_j(V_j)=\sum_y e_{yj}\ \ \forall j\right\},           \tag{8}
\]
where \(w-e\) denotes remaining item supplies and exports only use \(j\in R_i\). The local functions use the same disposal convention as the original, inserting zero in (7) when appropriate. The real relaxation has the same minimum at integer data.

**Proof.** Each target contributes a weighted indicator that its list meets \(S\). The supply cuts in the network of (5) are precisely the rank inequalities, with total imposed when required. In \(r\) steps no walk can leave and reenter a block. Every different reachable block can be entered at any label. This proves (6) and (7). Separate each assignment by its destination block. Conversely all exports into one block can be distributed arbitrarily to its outstanding demands because every join is complete. This proves (8), including integrality by Theorem 1. General pair tariffs keep the individual external recipient variables. \(\square\)

On \(T_d\) take windows \(P_y=[y-rd,y]\) cyclically. For \(S\ne\varnothing\) and unit supplies, \(b_r(S)=\sum_g\min(g,rd)\) over the gaps of unselected labels following successive members of \(S\). Equation (7) uses sliding maxima. In (4) use \(\lceil ((b-a)\bmod n)/d\rceil\). For substituted unit lengths use base distances between different blocks, and within block \(i\) the minimum of internal distance and the shortest positive base return at \(i\) for distinct endpoints, by projection and lifting. For the unit arc energy, add the internal energies and
\(\sum_{i\to j}\sum_{u\in V_i,v\in V_j}(p_u-p_v)_+\).
Its conjugate cut bounds add the internal cuts and
\(\sum_{i\to j}|S_i|(|V_j|-|S_j|)\). On \(T_d\) these are sums over \(u\) and steps \(1,\ldots,d\).

There is a corresponding minimum-cost rule for prescribed divergence. Let \(J\) now denote the network of all joining arcs on the original labels, and use subscripts to restrict (2) to an arc set. Then
\[
 F_D(z)=\min_{\zeta\in\mathbb Z^V}
       \left[F_J(\zeta)+\sum_i F_{H_i}(z|_{V_i}-\zeta|_{V_i})\right].
\]
Restricting and assembling a flow gives the two inequalities, including the infeasible case. The conjugate is the sum of the respective \(H\)'s. This uses divergences at actual vertices. Merely keeping block totals could lose a bound at an individual tail. Both sides have the exchange property of Theorem 1 by their network realizations.

### Theorem 3. A terminal version of the return tower

Take disjoint nonempty groups \(A_t\subseteq V\) indexed by \(t\in L\). Other vertices are hidden. For \(T\subseteq L\) set
\[
 b(T)=\min\{b_r(F): A_t\subseteq F\ (t\in T),\
                              F\cap A_t=\varnothing\ (t\notin T)\}.  \tag{9}
\]
Use the whole family \(2^L\). On any network on \(L\), with finite arc bounds and linear costs, the submodular flow system
\[
 l\le f\le u,\qquad \partial f(T)\le b(T)\quad(T\subseteq L)          \tag{10}
\]
is feasible precisely when
\[
             l(\delta^+T)-u(\delta^-T)\le b(T)\quad(T\subseteq L).
 \tag{11}
\]
For rational data it is box-TDI, meaning that the system remains totally dual integral upon adding arbitrary rational coordinate bounds. Its minimum for integral costs, if feasible, is
\[
 \max_{p\in\mathbb Z^L}
 \left[\sum_{ij}\min_{l_{ij}\le a\le u_{ij}}a(c_{ij}+p_i-p_j)
                  -\widehat b(p)\right],\qquad
 \widehat b(p)=\sum_{k=\min p+1}^{\max p} b(\{t:p_t\ge k\}).          \tag{12}
\]
Integer data admit an integral optimum.

**Proof.** Unions and intersections of minimizers are eligible for the corresponding union and intersection of terminal sets. Submodularity gives the full submodular inequality, hence the crossing one. Both endpoint ranks are zero. For nested terminal sets, the least minimizing lifts are nested, by the same argument. Extend \(p\) to \(V\), constant on each terminal group, and minimize \(\widehat b_r\) over the hidden coordinates. Clipping to the terminal range cannot increase the sum of nonnegative level costs. Lift every upper level by its least minimizer. The levels nest, giving minimum \(\widehat b(p)\). This proves its \(L^\natural\) property by extending two prices optimally and rounding their midpoints. The real version, integrating the levels, has the same common-rounding envelope.

Identify the vertices in each group and keep all hidden vertices. Add a node for each target \(y\), a fixed arc of value \(w_y\) from its vertex to that node, and unbounded zero-cost arcs from the node to the images of \(P_y\). Require ordinary balance together with the external arcs. For a shore of vertex images lifting to \(F\), a target outside with a recipient inside gives infinite incoming capacity. To get the strongest lower bound on net outflow, every target meeting \(F\) must therefore be inside, and each other target may be outside. The fixed arcs then contribute \(-b_r(F)\). Consequently the circulation tests reduce to (11) after minimizing over \(F\). The same test with external arcs fixed proves exact projection onto (10). Unbounded choice arcs may in computation be capped strictly above their entire supplies. Integral lifting follows from §1.

At an optimum take shortest residual labels on the lift. External arcs minimize their reduced costs. Every target goes to maximizers of the extended vertex labels by the residual inequalities. Thus if \(z=\partial f\), its pairing with the terminal labels equals the sum (5) at zero tariffs minus the origin terms on the extended labels. This is at least \(\widehat b(p)\) by the extension formula and at most \(\widehat b(p)\) by (10) and level summation. Equality proves (12). In the original system put a unit multiplier on each indicated upper level, with repetitions, and use the positive and negative parts of the integral reduced costs on the appropriate bounds. These are integral LP dual multipliers. Further box constraints merely replace endpoints, and the bound multiplier can be placed on a defining tight endpoint. This proves box-TDI directly in the projected description. \(\square\)

For context see [Edmonds and Giles, *A min-max relation for submodular functions on graphs*](https://www.sciencedirect.com/science/article/pii/S0167506008707349) and [Frank, *An algorithm for submodular functions on graphs*](https://www.sciencedirect.com/science/article/pii/S0304020808724460). For any restricted family, feasibility is equivalent to
\[
 \sum_S\alpha_S b(S)\ \ge\ \min_{l\le f\le u}\left(\sum_S\alpha_S1_S\right)\cdot\partial f
                    \qquad(\alpha\ge0).
\] This follows by separating the compact image of the box from the coordinate lower orthant. A disjoint-union test alone can fail. On a directed cycle of length \(q+1\) use unit upper and zero lower bounds and take all complements of singletons, each with bound \(-1\). The family is crossing-closed vacuously, as crossing requires nonempty exterior. Every individual test passes and no two members are disjoint. Their inequalities sum to \(0\le-(q+1)\).

### Pins and explicit optima

Use \(r=1\), \(A_+=C_j(x)\), \(A_-=C_s^-(x)\setminus\{x\}\), \(j\ge0,\ s\ge1,\ j+s\le q\). These are disjoint by freeness. Then \(b(\{+\})=\lambda_{j,s}(x)\) of [Pillar 38, Theorems 6–7](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md). Including the root for free gives precisely its positive-length convention, since the cut misses all predecessors and already expands by \(O(x)\). An empty negative pin gives value zero and can be treated as an isolated dummy. In the two-terminal model the net flow from plus to minus ranges over \([-b(\{-\}),\lambda_{j,s}]\) before arc bounds. A single forward arc with reward one and capacity \(U\) has minimum cost \(-\min(U,\lambda_{j,s})\). For parallel arcs in either direction negate backward variables and their costs, start at all lower endpoints, fill the cheapest residual segments first to reach the required lower total, then take all negative-cost segments up to the upper total. Exchanging two out-of-order units proves this prescription.

On \(T_d\) with unit weights every forward pin has value \(d\). The complement of an eligible shore has size at least \(d\), so the gap formula gives the lower bound, attained by \(C_j(x)\). The reverse value is \(\min(d,1+jd)\), by the same gap bound and the shore \(V\setminus C_j(x)\). For general substitutions the **entire tower** satisfies the addition law
\[
 \lambda^D_{j,s}(x;w)=\lambda^{G}_{j,s}(i;W)+
                              \lambda^{H_i}_{j,s}(x;w|_{V_i}),\qquad x\in V_i. \tag{13}
\]
Indeed outside the root block both pins consist of whole blocks. Fill every touched nonroot block. This creates no new exterior target and can only lower the boundary. No touched outside block sends to \(i\), by the negative pin. Thus the costs separate by (6), and any two eligible choices combine. This extends the one-corner formula of [Pillar 4, §3.2](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). All reverse or multiterminal costs can be computed by (6), (9), (12). The price search is finite after normalization, since shortest labels on the lift have absolute value at most the number of lift nodes times \(\max_e|c_e|\).

There is also a closed formula on the original arcs. With singleton terminals, \(b=b_r\), bounds \([0,w(V)]\), reward \(K\ge0\) per unit of net outflow from \(S\), and transport cost one per arc, the minimum for \(K\le r+1\) is
\[
       -\sum_{y\in C_r(S)\setminus S} w_y(K-d(S,y))_+.                \tag{14}
\]
Decompose into paths from net sources to net sinks and cycles. The net demand at a vertex is at most \(w_y\) by the complement cut. A path earns positive profit only from \(S\) to its exterior within radius \(r\). Charge each such endpoint at its best possible profit. Conversely ship the full indicated profitable demands along shortest paths and assign each endpoint's item to the path origin, leaving all other items at home. This obeys every cut. On \(T_d\) with unit weights the answer is \(-\sum_g\sum_{a=1}^{\min(g,rd)}(K-\lceil a/d\rceil)_+\) for nonempty \(S\). Substitution uses the distances above. The upper limit on \(K\) avoids inferring a path-length constraint from a boundary constraint.


## 3. The score polytope and its integer trace

### Theorem 4. Four different integrality tests

Set \(Y=qP,\ X=Y\cap\mathbb Z^V\). Let \(S\) be the sinks and \(U=V\setminus S\). On \(U\) use the graphs \(H,H_0\) of intersecting closed footprints \(C_1(i)\), respectively intersecting open footprints \(O(i)\).

1. \(X\) is \(L^\natural\) exactly for an edgeless digraph. It is \(M^\natural\) exactly when no sink receives an arc and every component of \(H\) is a clique.
2. \(Y\) is box-integral exactly for an edgeless digraph. The displayed system for \(Y\) is box-TDI exactly in that case, and no alternative box-TDI description with integral right sides exists otherwise. As a real set it is closed under coordinatewise joins, or is a nonnegative polymatroid, only in that same case.
3. Ordinary integrality of \(Y\) has a less restrictive test. Every \(I(j)\cup\{j\}\), \(j\in U\), must be contained in some \(I(s)\), \(s\in S\). In the graph on \(U\) joining pairs in a common \(I(s)\), every clique must be contained in a single \(I(s)\), and this graph must be perfect. For \(U=\varnothing\) the test is vacuous.
4. The least \(L^\natural\) set containing \(X\) is the lattice box \([0,1]^U\times[0,q]^S\). For a graph with an arc there is no greatest unrestricted \(L^\natural\) function minorizing \(\delta_X\).

**Proof.** A nonsink coordinate in \(X\) is binary. Selected nonsinks must have disjoint closed footprints. Each uncovered sink can take any integer from zero to \(q\), and a covered sink must be zero. These conditions suffice by inspection of each column. For any arc \(i\to j\), \(e_i,e_j\) are feasible but their upper midpoint violates column \(j\). For \(i\to s\) with \(s\) a sink, \(q e_s,e_i\) violate (1) at \(s\), since both the transfer and the swap would leave a positive sink mass together with \(i\) in one vector. Otherwise an induced path \(i,j,k\) in \(H\) gives the failed exchange between \(e_i+e_k\) and \(e_j\) at \(i\). For clique components one simply has independent unit-capacity cells and isolated sink boxes. A deficit in the same full cell permits a swap, and a free cell permits a transfer.

If a sink receives an arc \(i\to s\), box-fix \(x_s=1\) and all other coordinates except \(i\) to zero. The upper endpoint \((q-1)/q\) is fractional. Otherwise take \(j\) of maximum indegree \(m>0\). All of \(T=I(j)\cup\{j\}\) are nonsinks, and \(x(T)\le1\) on \(X\). But \(\mathbf1_T/(m+1/q)\in Y\) violates it. Integral right sides and total dual integrality imply integrality for every integral box. Indeed every integral objective then has integral optimum on the bounded nonempty intersection. At any vertex take a large multiple of an integral objective uniquely exposing it and perturb by each coordinate unit while retaining that vertex. Subtraction shows its coordinates integral. The edgeless case is a box with unit normals.

The same unit pair obstructs real join closure. For the polymatroid assertion, a nonnegative polymatroid has only coordinate lower facets and subset-sum upper facets, since it is given by those inequalities. A column \(j\) of maximum positive indegree defines a facet with unequal positive coefficients. To see this, put \(x_j=t>0,\ x_i=(1-t/q)/m\) on its predecessors and all other entries initially zero. At \(t=0\), any column missing a predecessor has strict slack, since a possible diagonal term costs at most \(1/(qm)\) in normalized units. Any other column containing them all has exactly the same predecessors and has slack for small \(t>0\). Make the remaining zero entries sufficiently small and positive. Only \(j\) binds. This also excludes real generalized polymatroids, whose defining upper and lower inequalities are subset sums. The real Bellman type of difference-bound polyhedra is excluded by join failure.

For ordinary integrality suppose some \(j\in U\), \(N=I(j)\ne\varnothing\), has no column containing \(N\cup\{j\}\) in its open predecessors. The preceding small-\(t\) vector with \(m=|N|\) still works. Columns containing all of \(N\) cannot receive from \(j\) and their diagonal is zero except at \(j\). The violated inequality \(x(N)+x_j\le1\) is valid on the lattice. Thus under integrality we may move from every nonsink to a column with strictly larger predecessor set containing the old one and the old label. An empty predecessor set permits any successor. Iteration reaches a sink and proves the first condition of part 3.

Under that condition the nonsink columns are redundant. The projection on \(U\) is \(x\ge0,\ x(I(s))\le1\) for all sinks. Over this projection the remaining intervals are independently
\(0\le x_s\le q(1-x(I(s)))\). Vertices lie over projected vertices with endpoint choices, since the endpoints are affine, and each projected vertex lifts by setting all sink entries to zero. An uncovered clique of size \(a\ge2\) permits entries \(1/(a-1)\) there, violating its clique inequality. With all cliques covered we need just the integrality of the clique relaxation of stable sets.

Recall that a graph is perfect if each nonempty induced subgraph has chromatic number equal to clique number. Integrality of the clique relaxation passes to induced subgraphs by fixing zeros. On a nonempty induced graph of clique number \(\omega\), decompose the vector \(\mathbf1/\omega\) into stable sets. Each used set must hit all maximum cliques. Delete one such set and induct to color with \(\omega\) colors. Conversely in a perfect graph replicate vertex \(i\) as a clique of \(N x_i\) true twins for a rational feasible vector of denominator \(N\), deleting zeros. Replication preserves perfection. In an induced graph containing both copies of one duplicated vertex, remove one copy and call the old clique number \(a\). If the old vertex lies in a maximum clique, one additional color suffices and is necessary. Otherwise take its class in an \(a\)-coloring of the old graph. Removing this class from the enlarged graph leaves an induced copy of a subgraph of the old graph with clique number at most \(a-1\), since every old maximum clique missed that vertex and met its color class elsewhere. Recolor the remainder by perfection. This proves the replication claim by iteration. The replicated clique number is at most \(N\), so its colors express \(x\) as an average of \(N\) stable sets, allowing empty colors.

For part 4 take upper midpoints of disjoint binary unit supports, then repeatedly take the upper midpoint with the desired sink-only vector. Binary entries persist and every sink reaches its desired integer. The box itself is closed. In contrast, the zero function and every positive multiple of every affine constraint violation are \(L^\natural\) minorants. Any greatest one must therefore equal \(\delta_X\), impossible in the presence of an arc. \(\square\)

### How much enlargement does exchange require?

For a sinkless graph minimize, over down-closed nonnegative \(M^\natural\) lattice supersets \(R\supseteq X\), the distortion
\[
                  \max_{x\in R,j}\big[x(I(j))+x_j/q\big].
\]
One may restrict to binary sets by intersecting with the unit box, since a permitted exchange stays between the two endpoint coordinates. The answer is one for clique components of \(H\). Otherwise it is \(1+1/q\) if each component of \(H_0\) is a clique in \(H\), and at least two in every other case.

Indeed pairs excluded by \(R\) form a transitive conflict relation on distinct labels by the same three-point exchange proof. Below distortion two every \(H_0\) edge is excluded, and its transitive closure can only exclude \(H\) edges. Conversely one unit per \(H_0\) component gives the asserted upper bound when those components are \(H\)-cliques. Any new point costs at least \(1+1/q\). Dually the largest down-closed \(M^\natural\) subset of \(X\) retaining the units has one unit per \(H\)-component, by the same transitivity.

On \(T_d\), the two adjacency thresholds in cyclic distance are \(d,d-1\). Thus the exact distortion is
\[
 \begin{cases}
 1 & n=2d+1,\\
 1+1/q & n>2d+1,\ d=1,\\
 2 & n>2d+1,\ d\ge2 .
 \end{cases}                                                        \tag{15}
\]
In the last two lines \(0,d,d+1\) witness the obstruction. In the last line \(H_0\) is connected, and consecutive cells of lengths \(d+1,d,\ldots,d\) are \(H\)-cliques with every \(d+1\) window meeting at most two cells. This gives the matching upper bound.

## 4. Exact loss at every grade

### Theorem 5. Periodic rounding and the sharp price of depth

Write \(F_D(t)=\max\{x(V):x\in tP\cap\mathbb Z^V\}\), \(t\) a nonnegative integer. On \(T_d\) let \(n=qd+1,\ t=an+r,\ 0\le r<n,\ r=qk+b,\ 0\le b<q\). Then
\[
 F_{T_d}(t)=an+K,\qquad
 K=\begin{cases}qk& b>0,\\ \lfloor nk/(d+1)\rfloor & b=0.\end{cases} \tag{16}
\]
The unique real optimum is \((t/n)\mathbf1\). The minimum sup distance from it among integer optima is
\[
 \begin{cases}r/n & K=0,\\ \max(r/n,1-r/n)&K>0.\end{cases}            \tag{17}
\]
Over all grades, the objective loss has maximum \(q-1\) and least period \(n\). The maximum of the closest distances is \(1-1/n\).

For a substitution the exact recursion is
\[
 F_D(t)=\max_{s\in\mathbb Z_{\ge0}^{V(G)}}\left\{\sum_i s_i:
   t_i=t-q\sum_{j\to i}s_j\ge0,\quad s_i\le F_{H_i}(t_i)\right\}.       \tag{18}
\]
For a tree of tight intervals of height at most \(h\), with singletons at height zero,
\[
                       0\le t-F_D(t)\le h(q-1).                       \tag{19}
\]
The upper bound is sharp for every \(q,h\), even with identical children at each level.

**Proof.** The real assertion is the uniform saddle of Pillar 19 scaled by \(t\). Put \(y_i=x_i-a\) and extend periodically. Each length-\(d\) window of sum \(W\) followed by entry \(y_j\) satisfies \(qW+y_j\le qk+b\). If \(b>0\), take the window as a tile when \(W\le k\). Otherwise include its successor. The enlarged sum is at most \(k+b-(q-1)\le k\). Thus tile density is at most \(k/d\). Successive starts eventually repeat a residue, so whole turns have this bound, even when some \(y_i\) are negative. Since \(k<d\), the integral sum per turn is at most \(qk\). If \(b=0\), take the short tile when \(W\le k-1\), and include the successor otherwise. The long sum is at most \(k\), and \((k-1)/d\le k/(d+1)\) since \(k\le d\). This proves both upper bounds.

Use
\[
 y_i=\lfloor(i+1)K/n\rfloor-\lfloor iK/n\rfloor .
\]
This binary word has sum \(K\). In the first case each \(d\)-window has sum at most \(k\) and \(b\) pays for its successor. In the second case every \((d+1)\)-window has sum at most \(k\). This proves feasibility. Since \(K<n\) some entry of any optimum after subtraction is at most zero, and for \(K>0\) some entry is at least one. The word attains the resulting lower bound (17). The loss is \(b\) when \(b>0\) and \(\lceil(q-1)k/(d+1)\rceil\) otherwise. It vanishes exactly at multiples of \(n\), reaches \(q-1\) at \(r=q-1\), and (17) reaches its maximum at \(r=n-1\).

For (18) fix the block totals. Every internal column has precisely the displayed remaining budget. Downward closure realizes every smaller integer total in each block. The same argument works for the real optimum using real totals. In particular the trees have real optimum \(t\) by the tight substitution law. If child losses are bounded by \(L=(h-1)(q-1)\) and \(t\ge L\), take a base optimum at \(t-L\). Then \(t_i\ge s_i+L\), sufficient to lift. For \(t<L\) the zero vector suffices. This proves (19).

We prove sharpness in a stronger form. For any residue \(\eta\bmod q\), width \(W\) and lower threshold, one can choose a tree and an integer interval of length at least \(W\) above that threshold on which **every** grade congruent to \(\eta\) incurs full loss. Height zero is immediate. For the step choose \(n=qd+1>h(q-1)+W+q\), put \(H=h(q-1)\), and consider
\(t=An+r,\ H\le r\le H+W+q\), where \(A\equiv\eta-H\bmod q\).
For any optimal block totals in (18), with identical tight children, the slack vector
\(z=t\mathbf1-M_{T_d}^\top s\) is nonnegative and has sum at most \(nH\), by (19). Hence
\[
 s=A\mathbf1+(M_{T_d}^\top)^{-1}(r\mathbf1-z),\qquad t_i=s_i+z_i .
\]
There is a fixed integer \(C\), independent of the child and \(A\), bounding \(|t_i-A|\), for instance \(nH+\lceil\|(M_{T_d}^\top)^{-1}\|_\infty(n+nH)\rceil\) with the maximum absolute row-sum norm. Apply induction to a common child on an interval of width \(2C+2q\) arbitrarily far out. Choose \(A\) inside it with the prescribed residue and margins \(C\). For the grades of residue \(\eta\), all \(t_i\equiv\eta\), so each child loses \(L\). Thus \(s\) is feasible for the base at \(t-L\). Its grade residue modulo \(n\) is \(r-L\in[q-1,n-1]\), congruent to \(q-1\bmod q\). Equation (16) loses a further \(q-1\). This proves the strengthened induction. \(\square\)

For example \(C_{q+1}[T_3]\) at \(t=3q-1\) has loss \(2(q-1)\). Each nonnegative residual is congruent to \(q-1\) and below \(3q+1\), so each child loses \(q-1\). The contracted grade \(2q\) has optimum \(q+1\).

At grade \(q\) and with a sinkless base, at most one label per block can be selected, by a common exterior successor. Two different blocks conflict exactly when their closed base footprints meet. Thus integer optima lift maximum stable sets of the base conflict graph with arbitrary representatives. On \(T_d\) their size is \(\lfloor n/(d+1)\rfloor\). For this base \(T_d\) of order \(n\), if the children are tight intervals or singletons of sizes \(h_i\), the unique real optimum has entries \(p_{iv}=q/(nh_i)\) by the positive substituted saddle and invertibility. For a selected label set \(Z\) the exact distance is \(\max(1-\min_Z p,\max_{V\setminus Z}p)\). In particular the bound one in the sinkless unit box is a sharp supremum.

The denominator issue of [Pillar 37, Theorem 5](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md) concerns the **probability section** \(P\cap\Delta\). The origin belongs to \(P\) itself. The two prime towers there have least probability denominator \((q+1)^h\). Even a small additive packing loss cannot be silently rounded away at the required total.


## 5. Prices on disjoint shortest returns

### Theorem 6. Two valuations of the uniform matroid

Root \(T_d\) at zero. Select \(T=\{t_1<\cdots<t_k\}\subseteq[1,d]\). From each selected first neighbor route a shortest path back to zero. Require vertex disjointness except at zero. The initial arcs from zero are free in the secondary cost. This problem keeps the starts fixed and leaves all later labels free, unlike the deadline trees of [Pillar 30, §4](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md).

Every \(k\)-set is feasible and ordinary return length costs \(kq\). On a return step of size \(s\) write \(\delta=d-s\). Use either the square cost \(\delta^2\) everywhere, giving \(W_0\), or add \(2d\delta\) on all return steps after the first, giving \(W_1\). Both minimum costs are \(M\)-convex on \(k\)-set indicators, with
\[
 W_1(T)=\sum_{j=1}^k\big[(t_j-j)^2+2d(j-1)+(j-1)^2\big].            \tag{20}
\]
The \(W_1\) optimizer is unique. For \(L=q-1,\ m=Lu+r,\ 0\le r<L\), set \(h_L(m)=Lu^2+r(2u+1)\), \(A_j=t_j-j\). Then
\[
 W_0(T)=\min_{\substack{0\le x_1\le\cdots\le x_k\\x_j\le A_j,\ x_j\in\mathbb Z}}
            \sum_j\left[h_L(A_j-x_j)+(x_j+j-1)^2\right].             \tag{21}
\]
An explicit evaluation starts at \(x=0\) and adds, for \(p=1,\ldots,\max_j A_j\), the minimum over suffixes contained in \(\{j:A_j\ge p\}\), including the empty one, of the sum of
\[
        2(p+j-1)-1-h_L(A_j-p+1)+h_L(A_j-p).
\]
The empty packing costs zero.

For \(S\) of size \(k-2\) and \(a<b<c<e\) outside \(S\), denote the three sums of basis weights by \(D=W(Sab)+W(Sce)\), \(X=W(Sac)+W(Sbe)\), \(N=W(Sae)+W(Sbc)\), using juxtaposition for adjoining elements. The exact relations in the minimum convention are
\[
       X_0=\min(D_0,N_0),\qquad X_1=N_1=D_1-2(c-b).                  \tag{22}
\]
Thus the valuations satisfy the tropical Plücker relations of the Dressian. An arbitrary choice of secondary tolls is unnecessary for the unweighted problem, whose three sums coincide.

**Proof.** Starting at \(t\le d\) requires \(q\) steps and total deficit \(t-1\). After \(i\) steps the unwrapped label is \(id+r_i\), where
\(t=r_0\ge r_1\ge\cdots\ge r_q=1\).
Conversely all such sequences are paths, since consecutive deficits are between zero and \(d-1\). The layers before the sink are disjoint intervals. Distinct paths need distinct labels in each such layer. Taking \(r_i=j\) for path \(j\) in all intermediate layers proves feasibility.

Sort the labels at each layer and connect equal ranks. Sorted later labels are bounded by the corresponding earlier ones by counting. This pairing minimizes square cost by the rearrangement inequality, or by uncrossing two inverted pairs at saving twice the product of their positive gaps. The linear surcharge depends only on layer totals. After sorting, the first transition and the total surcharge cost
\((t_j-r_1)^2+2d(r_1-1)\), strictly increasing for \(1\le r_1\le t_j\). Thus \(r_1=j\) is best. The final squares sum to at least \(\sum_j(j-1)^2\), and all intervening squares are nonnegative. The constant intermediate labels attain all bounds. Strict rearrangement on distinct labels and equality in these bounds give uniqueness.

For the square-only case write the last distinct labels as \(j+x_j\). Over the preceding \(L\) steps the minimum for deficit \(A_j-x_j\) uses increments differing by at most one, since a larger difference admits a strict balancing move. Interpolate linearly from \(A_j\) to \(x_j\) in \(L\) steps, round down and add \(j\). This preserves the weak order before adding \(j\), and realizes those increments simultaneously. This proves (21). The displayed suffix costs are first differences in \(x_j\). They strictly increase with the height for each eligible \(j\). Minimizing suffixes at successive heights nest. Otherwise the added segment of a longer later suffix was eligible earlier and had nonnegative sum then, hence strictly positive sum now. Removing it improves the later suffix. This proves the evaluation rule.

For exchange split every layer vertex before the sink by a unit-capacity arc. The common sink receives \(k\) units. Two optimal packings on the layered network differ by an integral flow with surpluses and deficits at their starts. The proof of (1) exchanges a path of the difference, preserving combined cost. The resulting feasible integral flows decompose into the required paths by acyclicity. Applying exchange to each of the three basis pairs proves that the smallest sum occurs at least twice. For either noncrossed pairing, sort all \(2k\) paths together at each layer, allowing repetitions. Assign odd ranks to one packing and even ranks to the other. No label before the sink occurs more than twice, so both new packings are feasible. The common starts occur twice, and the four others alternate. Thus \(X\le D,N\), proving the first relation. Finally
\(\sum_{i<j}(t_j-t_i)=\sum_j(2j-k-1)t_j\).
Up to a rank constant and a modular term, (20) is the negative sum of pairwise gaps. Common terms cancel in the three sums, giving the second relation. \(\square\)

## 6. Two integral criteria for weighted CH

### Theorem 7. Head covers, integer separation and winding

Fix a positive integer \(B\), integer diagonal allowances \(0\le u_j\le B\), and nonnegative integer capacities. A **cover** of an incoming set \(I(j)\) is any collection of available cells whose union contains it, charged the sum of the cell capacities. Singletons of price \(u_i\) are always available. Require for each \(j\) a cover of cost at most
\[
                           k_j=\lfloor(B-u_j)/q\rfloor.               \tag{23}
\]
We give two tests using only the chosen data. They may be applied at different \(B\).

**Flow test.** On each of two sides use a supply network with one source and output ports indexed by \(V\). A port is a terminal with no outgoing arc before the two sides are joined. Use finite integral capacities and allow unused supply. In particular an item can feed any row of a prescribed return list, such as \(C_{q-1}(r)\), \(I(r)\), or
\[
 (C_{j+1}(r)\setminus\{r\})\cap(C_{q-j}^-(r)\setminus\{r\}),\qquad 1\le j<q.
\]
Freeness puts the latter rows at the exact indicated positions on a shortest return when the list is nonempty. Let \(r_a(S)\), \(a=1,2\), be the maximum delivery to \(S\) on side \(a\) with other ports closed. A cell \(S\) can be used at price \(r_a(S)\) or any proved upper bound. For example, a partition uses a single supply node per cell with its capacity, and a laminar family uses a tree of nested capacity arcs from large to small.

Under (23), weighted CH follows if
\[
 \min_{P,Q,R\ {\rm partition}\ V}
                 \big[r_1(P)+u(Q)+r_2(R)\big]\ \ge B,                \tag{24}
\]
where empty parts are allowed. Equivalently cap the first ports by \(u_i\), call the resulting rank \(r'_1\), and put \(f_a=\delta_{X_a}\) for the two integral output sets after this change. Then the **maximum common mass** is
\[
 \min_{p\in\mathbb Z^V}
       \{f_1^\bullet(p)+f_2^\bullet(\mathbf1-p)\}
     =\min_{P\subseteq V}\{r'_1(P)+r_2(V\setminus P)\}.              \tag{25}
\]
In particular a binary separating price is exact. For a target upper bound \(K\) on common mass, the affine function \(p\cdot x-f_1^\bullet(p)\) lies between \(\mathbf1\cdot x-K-f_2(x)\) and \(f_1(x)\) precisely when the sum in (25) at \(p\) is at most \(K\).

**Potential test.** Instead use any cyclic order of the rows and any collection of cyclic interval cells with integral capacities satisfying (23). Include singleton cells. On boundary positions modulo \(n\) draw a forward jump across each cell of length \(l\) and cost its capacity, and a backward unit step of cost zero at each position. Record signed displacement \(l\) or \(-1\), even at wraparound. Weighted CH follows if every directed circuit of positive winding \(w\) has cost at least \(Bw\). Here winding is total signed displacement divided by \(n\). It suffices to test simple circuits. This is equivalent to an integer Bellman feasibility problem.

**Rigidity.** In either test, if a positive law attains minimum score one, then every feasible placement of mass \(B\) equals \(u\), every entry of \(u\) is positive and congruent to \(B\bmod q\), and every chosen head cover has exact cost \(k_j\) and covers \(I(j)\) without overlap or extras. All used cells are tight. If \(u=\mathbf1\), this forces \(B=n\), constant indegree \((n-1)/q\) and a unique positive attaining law whenever one exists.

**Proof.** On one side the cut formula for \(r_a(S)\) minimizes outgoing capacity over source shores excluding all ports of \(S\). Union and intersection of shores prove submodularity, with the union excluding the intersection of the port sets. Arbitrary nonnegative demands \(x\) are attainable precisely when \(x(S)\le r_a(S)\) for all \(S\), by adding sink arcs of capacities \(x_i\) and requiring saturation. These are integral polymatroids. Their minimum cost delivery functions are \(M^\natural\) by the difference-path proof in §1, the source serving as dummy.

Join the two networks, reversing the second and connecting corresponding ports by arcs of capacities \(u_i\). For a source cut, ports excluded on the left cost at least their rank there, ports included on the right cost at least their rank there, and the remaining indices pay the connecting arcs. Assign doubly counted indices to just one side. Conversely take optimizing shores for \(P,R\) and join them, paying at most \(u(Q)\) on the connectors. This proves (24) by integral maximum flow. Closing the flow by a return arc gives a circulation. Equivalently impose the first rank on the second network's outputs by a submodular boundary constraint, using the source to balance the total. Specifically, reverse the second network. Its ports now have divergence \(x_i\). Include its sink \(o\) and take the base rank \(b(S)=r'_1(S)\) for \(S\subseteq V\) and \(b(S)=0\) when \(o\in S\). This is submodular by monotonicity and enforces \(x\ge0,\ x(S)\le r'_1(S)\) and divergence \(-x(V)\) at \(o\). Internal nodes have zero divergence. This is a Frank flow with an explicit network lift.

For the integral dual, the capped rank is \(\min_{U\subseteq S}[r_1(U)+u(S\setminus U)]\) by cutting the port arcs. Any price in (25) bounds common mass from above by pairing with a common vector. A minimizing set in the right side gives equality at its indicator by the cut proof. The affine separation assertion follows by taking the two suprema. More generally for integral port reward \(c\) the minimum of \(f_1^\bullet(p)+f_2^\bullet(c-p)\) equals maximum common reward. To see this, identify capped output ports with reversed input ports, close the circulation and charge \(-c_i\) on the last first-side arc to each port. Take shortest residual labels, with the two sources identified as a single node of price zero. If port labels are \(\pi_i\), summing the reduced costs over each side shows separate maximization of \((c+\pi)\cdot x\) and \(-\pi\cdot x\), giving \(p=c+\pi\). For a nonnegative integral price the support is the sum of ranks over its positive levels. Indeed cuts give the upper bound. Attain nested ranks successively by enabling ports in descending order, augmenting to maximum after each addition. Previously attained sink flows never decrease along a simple augmenting path. Negative prices can be set to zero by disposal. Thus level indicators and bound prices also certify the projected rank inequalities with integral multipliers. The same residual argument allows integral costs on the second network. At the identified source the two net totals cancel.

For the cyclic test introduce prefix labels \(p_{i+n}=p_i+B\), \(x_i=p_{i+1}-p_i\). The jumps impose \(p_{i+l}-p_i\le c\), and the backward arcs impose nonnegativity of \(x\). Reducing to one period subtracts \(B\) times the signed number of wraps from every arc cost. A negative circuit is exactly the forbidden winding inequality, since original costs are nonnegative. Otherwise shortest labels give an integral solution. Equivalently this is an \(L^\natural\) domain. Two real feasible prefix vectors may be averaged and rounded in both directions, since all adjusted bounds are integral. This exact rounding takes place in prefix coordinates.

Either test now gives integer \(0\le x\le u\) of total \(B\), trimming any excess in the flow test. Since \(x(I(j))\le k_j\), (23) gives \(M^\top x\le B\mathbf1\). Pair \(x/B\) with any positive attaining law. All column inequalities bind, so \(x=u\) by the reserves, and positivity of \(x\) follows by invertibility and the nonzero-coordinate observation in §0. The same equality forces every comparison in the cover bound to bind. A positive coordinate outside the target or counted twice would give strict slack. Here and below a positive attaining law means \(w\in\Delta\) with all coordinates positive and \(Mw\ge\mathbf1\). All row scores now bind as well, giving uniqueness of the attaining law. \(\square\)

This is a global reservation of the diagonal. It differs from [Pillar 4, §4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), where a separate packing must exist in every active root ball, and from [Pillar 30, (15)](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md), where the aggregate must induce a transition on root sets. No CH implication here treats a whole row as one divisible choice among its heads.

### A return obstruction seen by the separating price

Take \(m=q+1\) independent layers of size two with complete forward joins around a cycle. The graph is strong and free by projection. Each layer is an actual return list in the flow test, using \(j=1\) and a root two layers earlier. On each side put one unit of supply per list, with unit allowances. Each incoming set is a layer, of price one. At \(B=m\) all choices taking one row per layer work. Indeed the uniform game saddle has value \((1+2q)/(2m)<1\).

Now restrict the two supply networks at layer zero. The left unit can go only to \(a\) there and the right unit only to the other vertex \(b\). Every rank on the entire ground set still equals \(m\), but the maximum common mass is \(m-1\). Take price \(p=e_b\) in (25). Its left support is zero and the complementary right support is \(m-1\). Matching the other layers attains the bound. This separates failure of a prescribed return placement from failure of weighted CH.

### A structural consequence of the potential test

Suppose a family of cyclic intervals covers the rows, every incoming set is contained in a family member, and its covering number is greater than \(q\). Then there is an integer \(k\ge1\) and a set of \(qk+1\) rows meeting each interval at most \(k\) times. These rows give a uniform CH certificate. For actual incoming intervals in a sinkless graph the no-cover assumption is automatic. If heads cover all rows, every one of the heads sends to one of them and they contain a cycle.

To prove the claim take a maximum-total vertex \(z\) of \(z\ge0,\ z(J)\le1\) on the intervals. On the \(s\) positive coordinates there are \(s\) independent tight traces, each an interval in the induced order. They form an antichain by positivity. A full tight trace would force total one. But every interval is proper, so the constant vector \(1/(n-1)\) is feasible and has larger total. Hence each start occurs once. Lifting starts consecutively to the line, the exclusive ends must strictly increase to avoid containment and must increase by exactly \(s\) over one turn. Thus all the traces have one length \(k\). Their equations have the unique solution \(1/k\) on the support. To control gaps outside the support, consider the dual on all rows.

The dual fractional cover has cost \(s/k\) by LP duality. Order its positive intervals by start after transferring mass from contained intervals to containing ones. The intervals covering any fixed row are consecutive cyclically in this order, by increasing lifted ends. Lay out their weights around a circle of circumference \(s/k\). Each row sees length at least one, so \(\lceil s/k\rceil\) equally spaced points, shifted off endpoints, hit all rows. This contradicts the no-cover hypothesis if \(s\le qk\). Hence \(s\ge qk+1\). Take any \(qk+1\) support points, with allowances one and interval capacities \(k\). Their prefixes witness the potential test. This gives a discrete support conclusion alongside the circular nerve criterion of [Pillar 5, §4](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md).


### Exact application to two prime towers

Let \(m=q+1,\ h\ge2\). Use the graphs \(G_h,G'_h\) of [Pillar 37, §6](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md). Start with \(b\), or independent \(b,b'\), and nest \(h\) directed \(m\)-cycles, always putting the old graph in slot zero. From outside in, the singletons at level \(j\) are \(u_{ji}\), \(1\le i\le q\). Add \(b\to z,\ z\to u_{11},u_{12}\) and no other arcs at \(z\). We use the cited theorem for freeness, strength, primality and least denominator. These are irregular and nonnormal since the in- and outdegrees at \(z\) are one and two, giving different diagonal entries of \(A^\top A\) and \(AA^\top\).

Take \(B=m^h\), allowance \(a_j=m^{h-j}\) at level \(j\), and one at the bottom labels and \(z\). Use the following two supply partitions.

* Red has the whole outer slot zero together with \(z\), of capacity \(a_1\), and each outer singleton of capacity \(a_1\).
* Blue has the bottom set of capacity one, the pair \(z,u_{11}\) of capacity \(a_1\), and every remaining singleton at its allowance.

The red total is \(B\). Give the \(u_{ji}\) their allowances, assign zero to \(z\) and spend one unit at a single bottom label. Each nested slot zero at level \(j\) has mass \(a_j\) by equal subdivision. This is a common delivery of mass \(B\). Sending it through the red cells, the chosen rows and the reversed blue cells, then returning it to the source, gives an integral circulation. The red source cut has cost \(B\), and \(p=\mathbf1\) realizes the same upper bound in (25). Conversely all red cells must saturate, forcing \(u_{11}\) full and \(z=0\) by blue, and the remaining blue capacities then force all masses except the bottom choice. Both partitions are intervals in the order bottom, levels \(h\) down to 2 in natural slot order, \(z\), level 1. This also gives the prefix solution.

For (23), every level \(j\) singleton receives from the last singleton of each preceding level and from its predecessor slot at its own level. The two exceptional outer heads also receive from \(z\), already included in their respective red and blue cells. An inner predecessor slot zero is covered by the bottom cell and deeper singleton allowances. The total cost is \(\sum_{l=1}^j a_l=(B-a_j)/q\). Bottom columns cost \(\sum_{l=1}^h a_l\), and \(I(z)=\{b\}\) costs one. Thus the tests work at the exponentially large least grid. By contrast the sufficient scalar bound \(\sum_i(1-qw(O(i)))_+\ge1\) of Pillar 5 fails on both families. Give mass \(1/(qm)\) to \(b\), each level-2 singleton and \(u_{12}\), \(1/m\) to \(u_{11}\) and \(1/q\) to the other outer singletons, zero elsewhere. These masses sum to one. Each row except \(u_{11}\) sees at least \(1/q\), and its deficit alone is \(q/m\).

We can evaluate the strict game exactly. With \(\xi=(-1/q)^m\) and \(L=1+m^2\xi/(1-\xi)\),
\[
 v_q(G_h)=1,\qquad
 v_q(G'_h)=1-\left[2m^{2h}+L\,\frac{m^{2h}-1}{m^2-1}\right]^{-1}.   \tag{26}
\]
Indeed begin with a positive equalizing saddle of value \(c=1\) or \(1/2\) on the bottom. For a new cycle solve \(c t_0+qt_1=1,\ t_i+qt_{i+1}=1\) for \(1\le i\le q\), indices cyclic. The recurrence maps \([0,1/q]\) strictly above zero and into itself, with composite slope \(c\xi\). Its fixed point and the sum are
\[
 t_0=(1-\xi)/(m(1-c\xi)),\qquad Z=\sum_i t_i=1+(1-c)t_0/m .
\]
The first formula follows by iterating \(t\mapsto(1-t)/q\) starting at \(ct_0\), and the second by summation. Use \(t/Z\) as column masses and their reflection as row masses, distributing slot zero by the two old probability laws. All scores and loads equal \(1/Z\). At the final step use the unnormalized masses and give \(z\) zero on both sides. Its primal row is \(q(t_1+t_2)=2-ct_0-t_1>1\), since \(t_i<1/q\), and its dual column is at most \(qt_0<1\). Thus the value persists. For \(c<1\), the update of \(1/(1-c)\) is multiplication by \(m^2\) followed by addition of \(L\). Iterating from two proves (26). In particular the strict slack is of order \(m^{-2h}\) at fixed \(q\).

## 7. What the whole cut energy misses

### Theorem 8. Simultaneous blindness on labelled vertices

For each \(q\) there are strong free pairs of unbounded order with identical unit \(g_D\) at all potentials, identical labelled \(\rho_q\) and \(b_q\) for unit supplies, and identical minimum costs in (10) for a space of common costs. Their values are
\[
              1,\qquad
     \left(1+\frac{1-(-q)^{-m}}{m^2}\right)^{-1}<1,\qquad m=q+1 .      \tag{27}
\]
The basic pair is prime. The comparison of ranks uses the closed radius \(q\). It makes no identification of the one-step adjacency lists.

**Proof.** Start with the cycle \(0,1,\ldots,q,0\). Add an ear cycle
\(0,b_1,\ldots,b_{q-1},a,0\). Reverse exactly the ear cycle for the second graph. In both add \(b_i\to1,2\) for every \(i\) and \(a\to1\). The cycles ensure strength. A mixed excursion from zero to \(j=1,2\) uses at least \(j\) steps before the remaining \(m-j\) steps back to zero. Hence both graphs are free.

Each cycle is induced and prime, since two members of a module in a directed cycle force their successors and then the whole cycle. Thus the intersection of a module with each cycle is empty, a singleton, or full. A full core forces an ear label by its unequal incidences with the core, hence the full ear by the common zero. A full ear forces core label 2, which receives from \(b_1\) and does not receive from zero. In the only remaining nonsingleton possibility one nonzero vertex from each cycle is paired. The core vertex's core predecessor must send to both, so that vertex is 1 and the paired ear label is the first after zero. Its ear successor distinguishes the pair. This proves primality.

Reversing a cycle preserves the energy since the change is a telescoping sum of potential differences. More generally for unit capacities
\[
 2g_D(p)=\sum_{\{u,v\}\ {\rm adjacent}}|p_u-p_v|
                 +\sum_v(d^+(v)-d^-(v))p_v .
\]
The full energy remembers precisely the skeleton and imbalance. Recover the linear term by antisymmetry and each undirected edge from the singleton and pair cuts. Hence the conjugate boundary sets in (3) agree as well.

Every nonzero ear vertex reaches the whole ear and, via 1, the nonzero core in at most \(q\) steps. Zero reaches everything. A core label \(i>0\) reaches the core and exactly the first \(i-1\) ear labels in the chosen direction. The matrices of closed \(q\)-balls differ by a single permutation of the ear **columns**. Thus for the basic pair \(\rho_q(\varnothing)=0\), and for nonempty \(S\)
\[
 \rho_q(S)=
 \begin{cases}m+\max S-1 & S\subseteq\{1,\ldots,q\},\\
                2q+1 &\text{otherwise}.\end{cases}
\]
All compressed ranks (9) of this same radius consequently agree under common groups.

Use all singleton terminals and unit arc boxes in (10). For every ear arc \(e\) put \(f'_{\bar e}=1-f_e\) and leave other flows fixed. This affine involution preserves divergence because the added unit cycle has zero divergence. It therefore identifies the full feasible systems, including integer points. All costs vanishing on the ear have identical minima. More generally negate the costs on the reversed arcs and the new objective differs by the constant \(-\sum_{\rm ear}c_e\). For a common nontrivial example put cost \(-1\) on arcs entering 1 and zero elsewhere. The optimum on each basic graph is \(-2\), compared with \(-(q+1)\) in the box alone. The complement cut gives net inflow at 1 at most one, and its outdegree is one. Take \(0\to1,\ a\to1,\ 1\to2\) at one. The items of 1 and 2 can go to 0 and \(a\), respectively, and the others stay at home. This proves feasibility and tightness.

For (27) use the normalization \(Mx\ge\mathbf1,\ M^\top y\le\mathbf1,\ x(V)=y(V)=\beta\). In the first graph take both vectors uniform on the core, zero elsewhere. Every ear row sees two core vertices and every ear column receives at most one core contribution. For the second graph use the affine recurrence of [Pillar 30, §9.1](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md), here on a different ear. Starting with zero, apply \(T(t)=(1-t)/q\) repeatedly and place the successive values in order
\[
       x:\ 1,2,\ldots,q,0,\qquad y:\ q,q-1,\ldots,1,a .
\]
Other entries vanish. All values lie in \([0,1/q]\). Every nonzero core row binds, row zero sees \(x_1=1/q\), and each exterior row also sees it. All core columns bind, using \(y_a=T(y_1)\) at 1. The exterior loads are \(y_a\) at \(a\), \(qy_a\) at its successor and zero elsewhere. Sum \(T^j(0)=(1-(-1/q)^j)/m\) for \(1\le j\le m\) to obtain (27).

Finally replace label 1 in both graphs by \(T_d\) for any \(d\). The ear reversal and the column permutation still work, by (6) and the internal diameter \(q\). Uniformly splitting both masses at 1 preserves the saddle inequalities since the internal score row and column sums are the block size. This yields unbounded orders. \(\square\)

## 8. Verification and limits

[The standalone verifier](verify_astra_datg49.py) uses integer arithmetic and rational certificates. It compares enumerated flow and assignment tables with their conjugates, checks midpoint and simultaneous exchange moves, and checks original cut multipliers against feasible primal optima. It also compares the interval formulas with cyclic dynamic programming, the two valuations with enumerated shortest paths, and the game formulas with both sides of the game. Its finite ranges are regression tests. No sampling argument occurs in the proofs.

The tests include the following independent computations.

| Claim | Finite checks |
|---|---|
| (2)–(8) | Flow and assignment enumeration, integer supports in both directions, common rounding, and recombination of internal and external minimum-cost tables |
| (9)–(14) | Direct minimization over shores, projected primal and dual objectives for 89 feasible instances, failed cut tests and negative-cycle cancellation in the lifted network |
| (15)–(19) | Exact rational basis solves, exchange failures, \(2\le q\le9,\ 1\le d\le5,\ 0\le t<4(qd+1)\) for the word construction, and a separate cyclic optimum and distance computation for \(d\le3\) over respectively four, two and one full periods |
| (20)–(22) | 78,568 partial or complete families of paths, 6,876 exchanges and 341 four-label comparisons per toll |
| (23)–(27) | Feasible and obstructed return choices, interval potentials, module closures, both tower bottoms at heights 2, 3 and 5, and every labelled shore of the basic blindness pairs through \(q=7\) |

For the cyclic optimization the state stores the last \(d\) coordinates. Appending a coordinate checks its column, and the first \(d\) entries are retained to check wraparound. The comparison first maximizes total mass, then minimizes maximum absolute deviation multiplied by \(n\). For the LP checks a feasible point and a dual combination of equal objective bound **all real competitors**. Existence of integral duals for all costs is the argument of Theorem 3.

The price dual of (12) controls a prescribed submodular boundary. Recovering the score from that boundary would contradict Theorem 8 for the specified data. The criteria in §6 still require a head cover and a large enough common placement or a winding inequality. If arbitrary allowances may encode an already known integral certificate, taking its entries as allowances and using only singleton cells makes the tests automatic. Their useful content is a sufficient test from given lists, partitions or intervals, without enumerating laws. Establishing such data for arbitrary free graphs, or proving weighted CH by some other route, is left open.


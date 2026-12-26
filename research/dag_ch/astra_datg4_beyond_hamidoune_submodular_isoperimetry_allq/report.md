# Directed boundaries, fractional ball packings and the cuts of a twin class

**DATG · Pillar 4 · Integer cutoffs $q\ge2$**

## Abstract

The exterior vertex boundary has a particularly simple Lovász extension. Its support polytope assigns each target's budget to one of its possible ancestors. On a strong digraph the minimum extension per unit oscillation is just the lightest vertex weight. Pinning a source and forbidding its predecessors gives a more informative invariant, the maximum capacitated packing of returns through that source.

We use these two descriptions in different ways. First, every integral transversal of the outgoing rows with centers in a $(q-1)$-ball has at least $q$ vertices. Thus a failure of the corresponding fractional packing requires a specific integrality gap. We prove weighted Caccetta–Häggkvist (CH) for two classes defined by the traces of incoming sets on these balls, give a simultaneous cut test with prescribed stationary law, and exhibit a strong family where fractions are essential at a root. Second, the minimum return costs of all subfamilies of out-twins form one polymatroid. It recovers the nesting of the rooted minimum cuts and computes their change under **every acyclic internal insertion**. For two-sided twins even the full family of sets hitting returns through each vertex is unchanged.

At order $qD+1$, one safely insertable dominance arc forces a strict weighted failure on a **proper induced subgraph of the original graph**. Its vertices can be chosen pairwise incomparable in both neighborhood orders. A different reduction via walk-closed sets gives rigidity of all joins in a certified quotient. We finish with simultaneous forward and reverse cut inequalities on the whole positive inverse cone of a smallest obstruction.

**Status.** These are paper proofs and a separate finite exact regression suite. Unrestricted `LiteralAllQCH q` and `TightTwinFree q` for $q\ge3$ remain open here. Nothing below assumes a lower bound on strong vertex connectivity. No Lean verification or claim of historical priority is intended.

## 1. Statements and conventions

Let $G=(V,E)$ be finite and nonempty, with simple adjacency matrix $A$ in tail rows. Write $O(x),I(x)$ for open successors and predecessors, extend them by union, and set
$$
 \Gamma S=S\cup O(S),\quad B_j(S)=\Gamma^j S,\quad
 \partial_j S=B_j(S)\setminus S,\quad b_{j,w}(S)=w(\partial_j S).
$$
A negative superscript reverses the graph. We omit $j=1$, use counting measure if $w$ is omitted, and identify a root with its singleton. A graph is $q$-free if it has no positive closed walk of length at most $q$, equivalently no cycle that short by taking a shortest closed subwalk. In particular it is oriented. Let $n=|V|$ and write $C_m^{1,\dots,t}$ for the cyclic graph with forward steps $1,\dots,t$ modulo $m$, with $C_m$ the single-step cycle. Write $d=\delta^+$, $W=w(V)$, $M=I+qA$, $J=\mathbf1\mathbf1^\top$. The two inequalities are
$$
 |V|\ge qd+1,\qquad \min_x (Mw)_x=\min_x\{w_x+q\,w(O(x))\}\le W
 \quad (w\ge0).                                                    \tag{1}
$$
We call the second inequality **weighted CH on $G$**. Hereditary weighted CH means it also holds on every nonempty induced subgraph. These quantifiers matter. An exterior sink can make the whole-graph test trivial. The first assertion, universally quantified, is the contrapositive of [the repository's literal predicate](../../../LeanCH/DATG/Core.lean#L318). The shifted finite game here differs in notation and domain from the soft-kernel predicate in that file.

Unless otherwise specified, $G$ is $q$-free throughout. A **tight** graph has $n=qD+1$ and every outdegree equal to $D>0$. An out-twin class has common open $O$, an in-twin class common open $I$, and a two-sided class has both. Classes need not be maximal. [Wave 2, Corollary A′](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) states the one-sided reduction with *incoming* sets. Section 9 gives both versions. [Wave 4, §§1–2](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md) supplies the earlier insertion observation and a classification under a connectivity hypothesis. Our arguments use neither that classification nor a sequence of connectivity cases.

### How to use the criteria

| Data available | Conclusion |
|---|---|
| A laminar family of least rooted cuts at specified positive costs | Weighted inequality at those costs, §3 |
| Bipartite intersection graph of maximal incoming traces, or a nested elimination order, in every forward ball of radius $q-1$ | Weighted CH for all costs, §4 |
| A prescribed probability and disjoint maximal traces at active roots | Exact submodular inequalities for balanced packing, §4 |
| A twin class in a purported tight input | An integrality gap and a smaller induced weighted obstruction, plus a cyclic common part of the rooted cuts for out-twins, §§4–8 |
| A quotient and pieces all certified for weighted CH | All cross joins are complete at equality, and all pieces attain equality, §8 |

## 2. The continuous boundary and its base polytope

### 2.1 Exact support and coarea formulas

Fix $j\ge1$, $w\ge0$ and put $P_y=B_j^-(y)$. For arbitrary sets $U,Z$ the submodularity slack of $b=b_{j,w}$ is exactly
$$
 b(U)+b(Z)-b(U\cap Z)-b(U\cup Z)
 =w\big((B_j(U)\cap B_j(Z))\setminus B_j(U\cap Z)\big).           \tag{2}
$$
Indeed $B_j$ preserves unions and the subtracted term $w(S)$ is modular. Equality for positive weights is equality of the two expanded intersections. The formula holds in any digraph.

**Theorem 1.** With $\Delta(P)=\operatorname{conv}\{e_x:x\in P\}$, the normalized base polytope and the extension on all real potentials are
$$
\begin{aligned}
 \mathcal B(b)&=\{z:z(V)=0,\ z(S)\le b(S)\ \forall S\}
      =\sum_y w_y\Delta(P_y)-w,\\
 \widehat b(f)&=\max_{z\in\mathcal B(b)}z^\top f
      =\sum_y w_y\big(\max_{x\in P_y}f_x-f_y\big)\\
      &=\int_{\min f}^{\max f} b(\{f\ge t\})\,dt .                \tag{3}
\end{aligned}
$$
The subdifferential consists exactly of assignments supported on the maximizers in each $P_y$, followed by subtracting $w$. In particular the extension is convex, positively homogeneous, invariant under constant shifts, nonnegative, and zero exactly when $f_x\le f_y$ for each $y$ with $w_y>0$ and each $x\in P_y$.

*Proof.* Each assignment puts at most $w(B_j(S))$ on $S$ before subtraction. For a direction $f$, assigning each budget to a maximizing ancestor gives the displayed sum. The interval of levels where $P_y$ meets the upper set but $y$ is outside it has length $\max_{P_y} f-f_y$. Conversely for any base vector integrate the inequalities on those upper sets, using $z(V)=0$ to discard $\min f$. Thus the two compact convex sets have equal support in every direction and agree by separation. The maximizing face gives the subdifferential, including ties. The coarea integral is the usual sorted-level definition of the Lovász extension since $b(\varnothing)=b(V)=0$. $\square$

This also gives a concrete flow test for $z$. Target $y$ supplies $w_y$, its permitted recipients are $P_y$, and recipient $x$ requires $w_x+z_x$. Total demand must be $W$. The inequalities on $S$ are exactly the shared-capacity Hall inequalities. Nonnegative demands follow by testing the complement of each singleton. The classical frameworks are [Bach, *Learning with Submodular Functions*, Chapters 3–4](https://arxiv.org/abs/1111.6453) and [Fujishige on base faces and distributive lattices](https://orsj.org/wp-content/or-archives50/pdf/e_mag/Vol.27_02_112.pdf). Equation (3) proves the required representation directly.

### 2.2 What oscillation and symmetry measure

For $|V|\ge2$ the proposed quotient has the exact value
$$
 \min_{\operatorname{osc} f>0}\frac{\widehat b_{j,w}(f)}{\operatorname{osc} f}
 =\min_{\varnothing\ne S\subsetneq V}b_{j,w}(S)
 =\begin{cases}\min_y w_y& G\text{ strong},\\0&\text{otherwise}.\end{cases}       \tag{4}
$$
Coarea gives the lower bound, with equality precisely when every positive-width intermediate level is minimizing. Indicators attain it. In a strong graph every proper nonempty set has an exit and $V\setminus\{y\}$ exposes exactly $y$. Otherwise a proper terminal strong component has zero boundary. On one vertex there is no nonconstant test. Thus even very long powers give the same value. This is different from minimizing over sets with a nonempty *exterior* $V\setminus B_j(S)$.

For a strong graph of order at least two with positive costs, $\mathcal B(b_{1,w})=-\mathcal B(b_{1,w})$ holds precisely on a directed cycle with constant costs. Indeed (3) on indicators makes central symmetry about zero equivalent to $b(S)=b(V\setminus S)$. Singletons give $w(O(x))=w_x$, hence $\sum_y (d^-(y)-1)w_y=0$. All indegrees are at least one, so all are one. Strong connectivity gives a single cycle, and the equality propagates the weights. On a cycle entrances and exits of any set alternate. For $j\ge2$ on a strong oriented graph this symmetry is impossible since every vertex has at least two distinct other ancestors within two steps. This self-duality test is therefore quite restrictive.

### 2.3 Directed $k$-atoms with both shores accounted for

For integers $k,j\ge1$ require $|S|\ge k$ and $|V\setminus B_j(S)|\ge k$. When feasible let $\kappa_{k,j,w}$ be the minimum boundary on this domain, a fragment a minimizer and an atom a minimum-cardinality fragment. The parameter $k$ restricts the shores and $j$ controls the distance. As in [Hamidoune's isoperimetric method](https://arxiv.org/abs/0706.0635), reversal interchanges the two shores. More explicitly, if $T=V\setminus B_j(S)$ then $\partial_j^- T\subseteq\partial_j S$ and the reverse exterior contains $S$. Applying this twice gives equal minima for the two directions, and every fragment has a reverse-fragment exterior.

There is a continuous version with no relaxation gap. Minimize (3) over $0\le f\le1$ pinned to one on $P$ and zero on $B_j^-(Q)$, for two sets $P,Q$ of size $k$ with $P\cap B_j^-(Q)=\varnothing$. Then minimize over the pins. Every intermediate level is admissible and every admissible indicator admits such pins. For fixed pins the minimizers among sets form a distributive lattice by (2). The continuous minimizers have precisely minimizing intermediate levels. For two fragments with different pins, intersection and union are fragments if
$$
 |U\cap Z|\ge k,\qquad |(V\setminus B_j(U))\cap(V\setminus B_j(Z))|\ge k.
$$
Consequently distinct atoms with $k$ common vertices must have fewer than $k$ common exterior vertices. Neither inequality follows just from the other. This is the domain issue in the [earlier atom controls](../astra_c5_atoms_allq_pb_oai/report.md) and the indexed corpus's *Common-pool uncrossing and the atom-theorem interface*, §§2–4. We use fixed pins or prove feasibility when changing them.

## 3. Rooted cuts and capacitated returns

Call $X\ne\varnothing$ separated through $q$ if every positive walk from $X$ to $X$ has length greater than $q$. Singletons qualify in a $q$-free graph. Define
$$
 c_w(X)=\min_{X\subseteq S\subseteq V\setminus I(X)} b_w(S),
 \qquad K_w(X)=\bigcap_{\text{minimizing } S} S .                 \tag{5}
$$
Here $I(X)$ is the union of the open predecessor sets. The minimizing sets form a lattice on this fixed interval by (2), so $K_w(X)$ itself minimizes. For singletons we use $c_x,K_x$. These are rooted Moser sets and kernels in the terminology of [Hamidoune's extension theorem](https://arxiv.org/abs/0909.5664). His [sphere theorem](https://arxiv.org/abs/math/0603504) is an earlier route to the vertex-transitive case.

**Theorem 2 (return flow).** $c_w(X)$ equals the maximum mass of paths from $X$ back to $X$ with nonempty interior outside $X$, charging each interior vertex $y$ at most $w_y$ in total. In particular it is invariant under reversal. For $T=O(X)$, $P=I(X)$,
$$
 W\ \ge\ w(X)+w(T)+w(P)+(q-2)c_w(X)\ \ge\ w(X)+q c_w(X).          \tag{6}
$$

*Proof.* Identify the starting copies of $X$ with a source and ending copies with a sink. Split each exterior vertex into entrance and exit joined by an arc of capacity $w_y$, giving all graph arcs capacity $W+1$. Deleting $\partial S$ for any feasible $S$ blocks return. Conversely after deleting a set blocking all returns, the reachable set with $X$ included avoids $I(X)$ and has boundary in that deletion set. Max-flow/min-cut and path decomposition prove the formula, with integral optima at integral capacities. Equivalently for real capacities a maximum exists by compactness and the residual reachable set yields the min-cut equality. This specializes to the unweighted cycle packing in [the repository's Menger development](../../../LeanCH/DATG/MengerCycleFlowerAndRegularPB.lean).

The balls $B_i(X)$ for $0\le i<q$ avoid $I(X)$. The first shell is $T$, and $B_{q-1}(X)$ misses $P$. Count the first $q-1$ shells and then $P$. The cuts $X$ and, in reverse, $X$ give $c_w(X)\le\min(w(T),w(P))$. $\square$

For any optimal path packing with path masses $f_\gamma$, $W-w(X)-q c_w(X)$ is exactly its unused exterior capacity plus $\sum_\gamma f_\gamma(|E(\gamma)|-q-1)$. Equality forces shortest permissible returns covering all positive exterior capacity. For counting measure on a tight graph, $c_x=D$ gives $D$ cycles of length $q+1$ through $x$, otherwise vertex-disjoint, covering $V$. Every vertex $z\ne x$ then satisfies
$\operatorname{dist}(x,z)+\operatorname{dist}(z,x)=q+1$ by the cycle and the forbidden returns. Moreover every $S\ni x$ obeys
$$
 |S|\ge 1+q(D-b(S)).                                               \tag{7}
$$
Each escaping cycle uses a different boundary vertex, leaving at least $D-b(S)$ whole cycles inside. This local conclusion requires one packed root.

### 3.1 Where the symmetry proof spends symmetry

For $w>0$, if $c_x<w(O(x))$, some arc $x\to y$ has $y\in K_x$. Mark **all** such internal outgoing arcs at each root. For a marked arc either $x\in\partial K_y$ or $K_y\subsetneq K_x$. Indeed $x\notin K_y$. If $x\notin\partial K_y$ then $K_y$ misses $I(x)$, so the union is feasible for $x$ and intersection for $y$. Equality in (2) and leastness at $y$ prove the containment.

The unmarked successors of $y$ lie in $\partial K_y$. So do all marked incoming tails except possibly those on strict descents. These two sets are disjoint by orientation. Multiplying the resulting estimate by $w_y$ and summing gives
$$
 0\le\sum_y w_y(w(O(y))-c_y)
 \le\sum_{x\to y\ {\rm marked},\ K_y\subsetneq K_x}w_xw_y .       \tag{8}
$$
This is the charge argument of [Pillar 2, §2.1](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md). With uniform costs and vertex transitivity the kernel sizes are equal. The right side vanishes and (6) proves the order bound. Uniform averaging of (1) gives the weighted conclusion by indegree regularity. Unequal roles allow strict descents. Stationarity for the original arcs need not balance the marked ones.

**Corollary 3 (laminarity at incident roots).** For given positive costs it suffices for (1) that $K_x,K_y$ be comparable under inclusion whenever $x\to y$ and $y\in K_x$. Indeed such a pair must descend strictly since $x\notin K_y$. If every root is deficient, following marked arcs gives a cycle, impossible under strict descent. At a nondeficient root (6) proves (1). In particular a strict weighted failure requires a marked cycle of length at least $q+1$ with a crossing pair at every step leaving a minimum-size kernel on that cycle. Here crossing means nonempty intersection and neither set containing the other. For a graph-wide sufficient condition one may require the comparison for every positive cost vector, then pass to zeros by continuity.

A different sufficient condition is that every rooted feasible set at every root have a sink in its induced graph. At a maximum-weight root $x$, take such a sink $y$ in $K_x$. Then $w_y+q w(O(y))\le w_x+q c_x\le W$. This condition is equivalent to absence of any cycle reachable from $x$ inside $G-I(x)$ for each $x$ (take a path to a cycle, or follow internal successors). Requiring a sink only in each $B_i(x)$, $i<q$, also suffices by summing the disjoint shell bounds from those sinks.

### 3.2 Substitution is additive for rooted minimum cuts

Let $G=H[G_i]$ use complete joins and let $a_i=w(V_i)$ be the block masses. For $x\in V_i$,
$$
 c_w^G(x)=c_{w|V_i}^{G_i}(x)+c_a^H(i),\quad
 K_w^G(x)=K_{w|V_i}^{G_i}(x)\cup
       \bigcup_{j\in K_a^H(i)\setminus\{i\}}V_j .                \tag{9}
$$
The kernel identity assumes positive costs. To prove it, every point of a least minimizer must be internally reachable from the root, since discarding unreachable points cannot increase the boundary. Each touched exterior block receives a full join from a touched predecessor. Filling that block adds no new exterior blocks to the expansion and eliminates the cost of the omitted members. No touched exterior block can point to $i$ by the pins. Thus it is full at a minimum with positive weights. The boundary now splits into the inner boundary and the complete exterior blocks of the outer boundary. Conversely any two feasible choices combine in this manner. Independent minimization proves both assertions. The value formula extends to zero costs by continuity. Since outgoing costs split as well, the property “for every positive cost vector some root has $c_x=w(O(x))$” is closed under complete substitution. Choose the outer root first, then the inner one.

## 4. Packing outgoing rows in balls

Here is a second kind of packing, with a different dual. Assume no sink, since a sink settles (1). Fix $r$ and put
$$
 C_r=B_{q-1}(r),\qquad H_r=B_q(r)\setminus\{r\}.
$$
All $O(x)$ for $x\in C_r$ lie in $H_r$. Place nonnegative masses $\ell_x$ on these centers, charging **every** target of $x$ the same $\ell_x$. Write $\nu_r$ for the maximum total. By finite linear programming duality,
$$
 \nu_r=\max\{\ell(C_r):\ell(I(y)\cap C_r)\le1\ \forall y\}
 =\min\{t(H_r):t\ge0,\ t(O(x))\ge1\ \forall x\in C_r\}.           \tag{10}
$$
Here $\ell$ is nonnegative on $C_r$ and $t$ is nonnegative on $H_r$. Both are extended by zero elsewhere. Splitting a center's mass among its targets as in a transport problem would change this LP. Let $\tau_r$ be the minimum cardinality of a set of targets meeting every row.

**Theorem 4 (integral transversal and fractional criterion).**

1. $\tau_r\ge q$. Equality requires an induced directed path on the $q$ transversal vertices, reached successively at distances $1,\dots,q$ from $r$.
2. $\nu_r\ge q$ gives $|B_q(r)|\ge1+qd$. If $r$ lies in a separated class $X$, it gives $n\ge |X|+qd$.
3. If there is a nonempty $R\subseteq V$ such that each $r\in R$ admits total $q$ in (10) supported in $R\cap C_r$, then weighted CH holds on $G$. In particular all roots passing (10) suffices.

*Proof.* Starting at $r$, follow a successor in the transversal $q$ times. Each required center is in $C_r$, and a repeat gives a forbidden return. If the transversal has size $q$, the last vertex is outside $C_r$, since otherwise one more transversal step repeats a vertex within $q$ steps. Every prefix must therefore be geodesic. Forward skips contradict distance, and a backward arc inside the transversal closes a short walk. This proves part 1.

For part 2 sum loads, obtaining $d\sum\ell_x\le|H_r|$, and use $H_r\cap X=\varnothing$. For part 3 form the matrix $L$ with rows the chosen masses on $R$, extended by zero elsewhere. A stationary probability $p$ for $L_{RR}/q$, extended by zero, satisfies
$$
 p^\top L=q p^\top,\qquad q p^\top A=p^\top LA\le\mathbf1^\top-p^\top .
                                                                    \tag{11}
$$
Thus the $p$-average of the scores is at most $W$. $\square$

### 4.1 Two structural cut criteria

The **traces** at $r$ are the nonempty $I(y)\cap C_r$. They are recoverable from the individual target contributions to the boundary (include the singleton diagonal separately in (3)). Only distinct inclusion-maximal traces matter for (10) or for the minimum number of traces covering $C_r$.

**Theorem 5.** Each of the following hypotheses at a root gives $q$ integrally packed rows there. The alternative may vary by root. If they cover all roots, (1) holds for all weights.

* The intersection graph of the distinct maximal traces is bipartite.
* There is a linear order on the centers such that, after deleting each previous prefix, the remaining traces containing the next center are nested by inclusion.

*Proof for the first condition.* Color the maximal traces in two colors. Within each color they are disjoint. Complete each color to a partition $\mathcal P_i$ by adding singleton cells for uncovered points. A center is an edge between its two cells. A matching is exactly a set of pairwise disjoint outgoing rows. A cell cover of the edges is a trace cover of the centers after replacing artificial singletons by any actual trace containing their point. Conversely all maximal traces are cells. Hence by unit bipartite flow the maximum matching has size $\tau_r\ge q$.

In polymatroid notation put $a_i(S)=|\{P\in\mathcal P_i:P\cap S\ne\varnothing\}|$. The same maximum equals
$$
 \min_{S\subseteq C_r}\{a_1(S)+a_2(C_r\setminus S)\}.             \tag{12}
$$
Indeed cover $S$ on the left and the rest on the right. Conversely assign edges of a minimum cover to covering endpoints. This proves the needed partition-polymatroid intersection formula without an integrality assumption on the original LP.

*Proof for the second condition.* Take the first still uncovered center, choose a trace containing it with largest remaining suffix, and cover that trace. All later centers sharing any target with the chosen center are covered. Repeat. The chosen rows are disjoint and the chosen targets cover all centers, so the two counts agree and are at least $q$. $\square$

Intervals in a root-dependent linear order satisfy the second condition by deleting the left endpoint. For the power on $qd+1$ vertices with forward steps $1,\dots,d$, unwrap the ball from the root through offset $(q-1)d$. The traces are intervals and the centers at offsets $0,d,\dots,(q-1)d$ work. This shows sharpness for arbitrary degrees.

For a quantitative version let $h$ maximal traces suffice to make their intersection graph bipartite by deletion. Take an optimal fractional cover in (10), moving prices to dominating maximal traces, and let $a$ be its price on the deleted traces. Buying all $h$ and covering only the residual centers by the bipartite argument gives $q\le h+\nu_r-a$. Indeed restriction preserves disjointness within colors and the surviving fractional cover works on the residual centers. If $a<1$, discard the deleted traces and divide remaining prices by $1-a$. The same bipartite argument gives $q\le(\nu_r-a)/(1-a)$. Thus $\nu_r\ge q-(q-1)a$, also true for $a\ge1$ since $\nu_r\ge1$. Eliminating $a$ gives
$$
 \nu_r\ge q-(1-1/q)h,\qquad
 |X|-1\le D(1-1/q)h\quad\text{at tight order if }r\in X.         \tag{13}
$$
The second bound assumes $X$ is separated through $q$, as in Theorem 4. In particular every twin root at tight order needs an odd cycle of intersecting maximal traces, and cannot admit the nested order either.

### 4.2 Balancing all roots at once

For a prescribed probability $p$ seek $z_{rx}\ge0$, zero off $x\in C_r$, with
$$
 z_r(V)=q p_r,\qquad z_r(I(y))\le p_r\ \ (\forall y),\qquad
 \sum_r z_{rx}=q p_x .                                             \tag{14}
$$
Since $z_r(I(r))=0$, summing the capacity constraints over roots other than $y$ gives $q p(I(y))\le1-p_y$. This is a balanced fractional certificate for all weights. In full generality, let $P_r$ be the feasible rows in (10) of mass exactly $q$, extended by zeros. Each active $P_r$ must be nonempty. Then (14) is equivalent to
$$
 q p\in\sum_{r:p_r>0}p_r P_r
 \quad\Longleftrightarrow\quad
 q p^\top f\le\sum_{r:p_r>0}p_r\max_{\ell\in P_r}\ell^\top f
 \quad\text{for every real } f .                                  \tag{15}
$$
This is separation of compact convex sets. Without a prescribed law one can start with all roots and repeatedly delete roots unable to send $q$ to the remaining centers. A nonempty final set is necessary and sufficient by the support of (14) and Theorem 4. This is an exact test for this certificate, which is stronger than (1).

**Theorem 6 (submodular cut test).** Suppose at each active $r$ the maximal traces are disjoint, so they partition $C_r$ into cells $\mathcal P_r$. Put
$$
 \rho_r(S)=\min\{q,\ |\{P\in\mathcal P_r:P\cap S\ne\varnothing\}|\}.
$$
Then (14) holds exactly when
$$
               q p(S)\le\sum_{r:p_r>0}p_r\rho_r(S)
                    \qquad(S\subseteq V).                          \tag{16}
$$
The functions are monotone submodular by diminishing returns. Testing $V$ forces full rank $q$ for each active root. In that case $P_r$ is the base polytope of $\rho_r$ since the conditions are mass $q$, support on the cells and at most one per cell (nonnegativity follows from complement inequalities). Thus (16) replaces the directions in (15) by sets.

*Proof.* Necessity follows by adding local bounds. For sufficiency send capacity $q p_r$ from a source to $r$, then $p_r$ to each of its cells, then capacity $q+1$ from each cell to every center in it. Center $x$ sends $q p_x$ to the sink. For centers $S$ on the sink side, minimizing the cost at root $r$ pays $p_r\rho_r(S)$, by cutting either the root or the cells meeting $S$. Other centers cost $q p(V\setminus S)$. Requiring all cuts to cost at least $q$ gives exactly (16), and a flow of value $q$ saturates both margins. $\square$

This is a network realization of a special case of the [Edmonds–Giles submodular flow framework](https://www.sciencedirect.com/science/article/pii/S0167506008707349). General overlapping trace constraints need not define a polymatroid. For example, constraints on $\{a,b\},\{b,c\}$ of capacity one have attainable rank one on each and on their intersection but two on the union. This violates submodularity. There is no general permission to replace (15) by a set test of this kind.

**An irregular geometry at every degree.** Take independent-cell blowups of two directed cycles of lengths $q+1,q+2$, with each cell of size $D\ge2$ and full forward joins. Identify a single vertex $c$ of the two zero cells. Keep exactly $D$ of its outgoing arcs, at least one into each next cell. The graph is strong, has outdegree $D$, is aperiodic, and deletion of $c$ disconnects it. It is nontransitive, for instance by the indegree of $c$. A simple cycle belongs to a single arm. No arc has an alternate path of length $2,\dots,q$ by the cyclic coordinates. Along any $q$-step walk the first $q$ tails have disjoint outgoing rows, since a common head would give such an alternate path. Taking the expected visit counts from each root under any supported Markov chain supplies (14) for its stationary law. In fact the maximal traces are disjoint. The only possible incomparable overlap before restriction comes from the two zero cells meeting at $c$ (the incoming row of $c$ contains both last cells). A $(q-1)$-ball cannot meet nonshared members of both zero cells, since reaching the other arm through $c$ and returning to its zero layer takes at least $q+1$ steps from $c$. This proves (16) here even with an arbitrarily large gap between degree and connectivity.

### 4.3 Equality and two strict separations

**Theorem 7 (fractional rigidity).** Assume (14) and a strictly positive $w$ with $Mw\ge W\mathbf1$. Then all roots are active, $w$ is constant, $G$ is doubly regular of degree $D=(n-1)/q$, and $A$ is invertible. The unique normalized row matrix $L_{rx}=z_{rx}/p_r$ satisfies
$$
 LA=AL=J-I,\qquad L=J/D-A^{-1}\ge0,\qquad L\mathbf1=L^\top\mathbf1=q\mathbf1 .   \tag{17}
$$
In particular this rules out either kind of twin on tight inputs.

*Proof.* Pair with $p$. By positivity of $w$, $M^\top p=\mathbf1$. For any integer adjacency matrix $A$ we have $M=I+qA\equiv I\bmod q$, so both its determinant and the coordinates of $\operatorname{adj}(M^\top)\mathbf1$ are $1\bmod q$. Thus $M$ is invertible and $p>0$. Row slack in $LA\le J-I$ has zero $p$-average by (14), so it vanishes. The singleton case is excluded by the packing. Both factors are invertible, and $L\mathbf1=q\mathbf1$ forces $A\mathbf1=D\mathbf1$. Now
$AL=\mathbf1(D\mathbf1^\top A^{-1})-I$.
Its diagonal is zero since $L_{xi}A_{ix}=0$ for every $i,x$ (entry $(x,x)$ of $LA$). Hence $D\mathbf1^\top A^{-1}=\mathbf1^\top$, giving the remaining assertions on $A,L$. Finally $p>0$ forces $Mw=W\mathbf1$, uniquely solved by the constant vector of total $W$. $\square$

For integral rows the stronger interval-power classification is proved in [Pillar 3, §5.1](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md). We use only (17) for fractions. There is a useful intermediate conclusion. If the packing bound $\nu_{r,j}\ge j$ holds for every radius $1\le j\le q$ using $B_{j-1}(r)$, tight order forces
$|B_j^\pm(r)|=1+jD$ at every root. Indeed forward and reverse balls of complementary radii meet just at the root. Sum their upper bound over roots and use $\sum_r|B_i^-(r)|=\sum_r|B_i(r)|$. The two forward lower bounds sum to the upper bound, proving equality term by term. Both trace hypotheses of Theorem 5 pass to smaller center sets by restriction (keep the colors of parent maximal traces, deleting duplicates and dominated traces).

**Fractions can be necessary at a root.** Fix $q\ge3$. Make a chain $v_0\to\cdots\to v_{q-2}$, then send $v_{q-2}$ to every vertex of a directed $(q+1)$-cycle $C$. For each unordered pair of cycle vertices make one new target receiving from those two vertices. All targets send to the first of $q$ new path vertices $p_1,\dots,p_q$, with $p_q\to v_0$. There are no other arcs. The graph is strong and $q$-free since any cycle leaving $C$ traverses the return path. At $v_0$ the eligible centers are the chain and $C$. The rows of $\{v_{q-2}\}\cup C$ pairwise meet, hence the integral maximum is $q-1$. Instead take the first $q-2$ chain centers with unit mass and every cycle center with mass $2/(q+1)$. Pair targets receive at most $4/(q+1)\le1$.

At $v_i$ omit the first $i$ chain centers and add $i$ unit centers starting with a pair target and continuing along the return path. They lie within radius $q-1$ and have disjoint new targets. From a cycle vertex exit immediately to a pair target, and from any target or path vertex follow the path. The first $q$ centers have disjoint outgoing rows in each case. Thus the whole graph satisfies (14) for some law. The strict comparison concerns the *rooted* integral problem.

**The fractional criterion can also fail at equality.** Write $m=q+1$. In $C_m[C_m]$ with full joins, $D=m+1$ and $n=m^2=qD+1$. Projection proves freeness, and uniform averaging proves weighted CH. From a root in block 0 the eligible centers miss block $q$. Price each vertex in block 1 at $1/m$, those in blocks $2,\dots,q$ at $1/(m+1)$, and block 0 at zero. Every eligible row costs at least one, yet
$$
 \nu_r\le 1+(q-1)m/(m+1)=q-(q-1)/(q+2)<q\le\tau_r .            \tag{18}
$$
Thus even transitivity and sharpness do not close the fractional gap. This is also a reason to keep the additive rooted invariant (9).

### 4.4 Sharp price of a separated class

The bound $n\ge qd+|X|$ in Theorem 4 is sharp even for two-sided twins in a strongly connected regular graph. For any $b\ge2$ and $t\ge1$ replace every vertex of $C_{qt+1}^{1,\dots,t}$ by an independent block of size $b$, with full joins. Then $d=bt$ and $n=qd+b$. Fix the block $X$ at offset zero. One center in each of the blocks $0,t,\dots,(q-1)t$ covers exactly the complement of $X$ with disjoint rows. These centers are eligible from any specified root of $X$ by choosing that root first. Thus the coefficient of $|X|$ cannot be increased. Equation (6) is sharp here too. For $1\le j\le t$, follow the blocks
$$
        0,\ j,\ j+t,\ \dots,\ j+(q-1)t,\ 0 .
$$
Take the same copy index at every intermediate block and vary it over $1,\dots,b$. This gives $bt$ returns with disjoint interiors covering $V\setminus X$. The example attains the bound **above** tight order. It makes no claim that a twin can occur at tight order.

## 5. A polymatroid on the twins themselves

Let $X$ be a class of $b\ge2$ out-twins, $T$ their common row, $U=V\setminus X$. There are no internal arcs. A short positive walk between copies would close by changing its first tail. Hence $X$ is separated through $q$. Changing the last head proves the same for in-twins. Throughout this section use positive costs. For $F\subseteq U$ put
$$
 h(F)=w\big(((F\cup O(F)\cup T)\cap U)\setminus F\big),\quad
 r(Y)=\min_{F\subseteq U,\ F\cap I(Y)=\varnothing} h(F)
                   \qquad (Y\subseteq X).                         \tag{19}
$$
Let $F_Y$ be the least minimizing set. The letter $r$ here denotes a rank function.

**Theorem 8 (rank and rooted kernels).** $r$ is normalized, increasing and submodular, and $r(Y)=c_w(Y)$ for every nonempty $Y\subseteq X$. The least sets $F_Y$ are antitone in $Y$. For $z\in X\setminus Y$,
$$
 r(Y+z)=r(Y)\ \Longleftrightarrow\ F_Y\cap I(z)=\varnothing
 \quad\text{and in this case }F_{Y+z}=F_Y .
$$
For $Y\ne\varnothing$ the least rooted cut is
$$
 K_w(Y)=F_Y\cup Y\cup\{z\in X\setminus Y:r(Y+z)>r(Y)\}.           \tag{20}
$$

*Proof.* In (5) fix the exterior part $F=S\cap U$. Since some twin is present, inserting all other twins adds no exterior target. Each twin hit from $F$ must be included at a minimum, by positive costs, and all others outside $Y$ can be omitted. This gives (19) and the least choice above. The function $h$ is submodular by coverage with a fixed initial set $T$, minus the modular $w(F)$. Its minimizers on each interval are closed under meet and join. We have $r(\varnothing)=0$ by taking $U$, and monotonicity by restriction. For $Y,Z$, the intersection $F_Y\cap F_Z$ is feasible for $Y\cup Z$, the union for $Y\cap Z$. Submodularity gives the rank inequality. When $Y\subseteq Z$ equality is forced, so leastness gives $F_Z\subseteq F_Y$. Equality of ranks on adding $z$ makes $F_{Y+z}$ also optimal at $Y$ and hence equal to $F_Y$. The converse follows by feasibility. This proves (20). $\square$

Equivalently $r(Y)$ is the minimum exterior vertex capacity separating $T$ from $I(Y)$ in $G[U]$, allowing deletion of either endpoint. For a direct proof, separate those sets by deleting the external boundary in (19). Conversely take $F$ reachable from surviving $T$ after the deletion. This description avoids charging a twin for being a terminal.

Write $r_x=r(\{x\})$, $r_{xy}=r(\{x,y\})$. Then
$$
             K_x\subsetneq K_y\quad\Longleftrightarrow\quad
                         r_{xy}=r_x>r_y .                          \tag{21}
$$
Indeed inclusion forces $F_x$ to avoid $I(y)$, and $x\in K_y$ gives the strict comparison by (20). Conversely $F_x=F_{xy}\subseteq F_y$ and all copies hit from $F_x$ are hit from $F_y$. Also $x\in K_y$ and $y\notin K_x$. Equal-cost roots have incomparable kernels, even when their incoming sets differ.

### 5.1 Mandatory crossing at tight order

With counting measure, $s=|I(X)|$ and $|T|=D$, (6) gives
$$
 (q-2)(D-r(X))\ge b-1+s-D,\qquad
 (q-1)(D-r(X))\ge b-1 .                                            \tag{22}
$$
Here $s\ge r(X)$ by reverse feasibility. This refines the global boundary estimate of [Wave 4, (1)](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md) by using the actual cut between the two prescribed sides. For an in-twin class use (19) in reverse. Its reverse common row may have size different from $D$, but the opposite union has size at least $D$. Thus the second inequality still follows from (6).

In the out-twin case $r(X)<D=h(\varnothing)$, so $F_X$ is nonempty, contained in every $K_x$ for $x\in X$, and avoids all $I(X)$. At least $D-r(X)$ members of $T$ lie in $F_X$. Each $z\in F_X$ has at least $D-r(X)$ successors inside $F_X$, since no such vertex hits $X$. In particular
$$
 |F_X|\ge\max(q+1,\,2(D-r(X))+1).
$$
The bounds follow from a cycle in $F_X$ and the oriented edge count. This common part cannot be removed by using different least cuts at different copies.

**Corollary 9.** In a strong tight graph a laminar family of ordinary rooted kernels excludes two-sided twins. More generally it excludes any out-twin pair of equal return cost, and within any out-twin class on which the kernels are laminar,
$$
                  b\le r(X)\le D-\lceil(b-1)/(q-1)\rceil .
$$
Indeed (21) forces distinct positive integral ranks along a chain. For two-sided twins $I(Y)=I(X)$ for every nonempty $Y$, so the kernels are exactly $F_X\cup\{x\}$. For arbitrary out-twins one can instead pin the forbidden set to $I(X)$ for each single root. The least pinned kernels are again $F_X\cup\{x\}$ by (19). Thus pairwise laminarity of these pinned cuts excludes even unequal ranks. In the reverse argument for in-twins, if the reverse common row has size $r(X)$, then the empty $F$ can minimize. The crossing conclusion above uses the outdegree hypothesis in its stated direction.

## 6. What insertion changes in the cut lattice

Insert an acyclic digraph $L$ on the out-twins $X$, writing $G'=G+L$. A mixed closed walk has an exterior excursion between copies. Its length alone exceeds $q$, and an internal return is impossible. In particular a full transitive tournament is permitted. For $q\ge3$ a tournament with a directed triangle is forbidden, and a shortest cycle in any cyclic tournament is a triangle by the chord between its first and third vertices.

At a single arc $u\to v$ the exact jump is
$$
 b'_w(S)-b_w(S)=w_v[\,u\in S,\ v\notin\Gamma S\,],\quad
 \widehat b'_w(f)-\widehat b_w(f)
     =w_v\big(f_u-\max_{x\in B_1^-(v)} f_x\big)_+.                \tag{23}
$$
The target simplex for $v$ acquires $e_u$. For a general insertion the extra boundary is $O_L(S\cap X)\setminus\Gamma S$, with no repeated charge. In the extension take the additional incoming maximum separately at each target. More generally
$$
 B'_k(S)= B_k(S)\cup\{y\in X:\exists x\in X,\
      \operatorname{dist}_G(S,x)+\operatorname{dist}_L(x,y)\le k\}. \tag{24}
$$
Every internal run followed by an exterior exit can be removed by taking the exit from its first copy. Only a final run may remain. On a fixed lattice interval the old minimum survives precisely when some old minimizing set has zero extra cost, and then those sets are the entire new minimizing lattice. For integral unit costs a single arc can raise a fixed-domain minimum by at most one. The rooted domain itself changes at a new head, so this last observation alone does not compute (5).

**Theorem 10 (all rooted values after insertion).** Outside $X$ all $c_z$ stay fixed. For $x\in X$,
$$
 c'_x=\min_{x\in Y\subseteq X}\{r(Y)+w(I_L(Y)\setminus Y)\}.        \tag{25}
$$
For a single $u\to v$ only $c_v$ can change and
$$
 c'_v=\min\{r_{uv},\,r_v+w_u\}.
$$
In a transitive tournament indexed $1,\dots,b$ with earlier vertices sending to later ones,
$$
             c'_j=\min_{j\in Y\subseteq [j]}\{r(Y)+w([j]\setminus Y)\}.
$$

*Proof.* For a root outside $X$, every new simple cycle through it shortcuts to an old one using only its vertices. Thus the sets of exterior vertices hitting all such cycles are identical. For a root $x\in X$, a return can be shortened by starting at $x$ with the last departure from $X$, followed by a path in $U$ to an entering predecessor and then a final run in $L$ back to $x$. This uses a subset of the old interior vertices.

Delete a set blocking all such returns, keeping $x$. Let $Y$ consist of the surviving copies able to reach $x$ inside the remaining $L$, including $x$ itself. Every member of $I_L(Y)\setminus Y$ has been deleted. In $U$ one must also have cut all paths from $T$ to $I(Y)$, at cost at least $r(Y)$. Conversely those two deletions block every normalized return, proving (25). For a single arc use monotonicity of $r$. In the tournament discard all indices above $j$ from $Y$. This cannot increase either term. $\square$

In particular all $c'_x\le r(X)$ for $x\in X$, still strictly below $D$ in (22). For two-sided twins **every rooted value is unchanged for every capacity vector**. In fact for a root in $X$ shortcut the whole final run by changing the last exterior head to the root, using equality of incoming sets. Thus all vertex sets meeting every return off any given root are unchanged, including their inclusion-minimal members. This is an exact limitation of rooted return flows. Equation (23) can change at the same time, for example on $S=\{u\}$. For in-twins the return statements transfer by reversing both the graph and the insertion. The raw outgoing boundary update (23) needs no twin hypothesis.

## 7. Stationary measures and the shifted inverse

In this section $L$ denotes the internal adjacency matrix, extended by zero when acting on all vertices. For Markov formulas let $G$ be strong, $P$ its uniform outgoing transition matrix, and $\mu$ its stationary **row** probability. For out-twins write $D=|T|$ (other degrees need not be $D$), $t_i=d_L^+(i)$, $R_{ij}=L_{ij}/(D+t_i)$.

**Proposition 11.** The exact update is
$$
 I-P'=(I-R)(I-P),\qquad
 \mu'=\frac{\mu(I-R)^{-1}}{\mu(I-R)^{-1}\mathbf1}.                 \tag{26}
$$
Indeed all rows of $P$ on $X$ agree, so $RP$ is precisely the old transition mass diverted to inserted edges. The inverse is a finite sum of powers by acyclicity. A single $u\to v$ adds $\mu_u/(D+1)$ to the unnormalized mass of $v$ alone, then normalizes. For a transitive tournament on two-sided twins the old mass on each copy equals some $m$ by the stationary equation. With $\nu=\mu(I-R)^{-1}$,
$$
 \nu_i=\frac{m(D+b)}{D+b-i+1}\quad(1\le i\le b),\qquad
 \nu_z=\mu_z\quad(z\notin X).
$$
This follows from $\nu_1=m$, $\nu_{i+1}=\nu_i(1+1/(D+b-i))$. In contrast the degree increment is largest at the first copy. For in-twins alone the equal-row simplification is unavailable. The general formula with $Z=(I-P+\mathbf1\mu)^{-1}$ is
$\mu'=\mu(I-(P'-P)Z)^{-1}$.
Indeed the inverse factor before inversion is $(I-P'+\mathbf1\mu)Z$. Both fundamental matrices exist since a right null vector must, on pairing with the appropriate stationary law, have $\mu$-mean zero, then be harmonic and hence constant by strong connectivity.

### 7.1 Rank one and the whole tournament

Put $B=M^{-1}$. At a single arc, multiplication and the determinant lemma give
$$
 \frac{\det M'}{\det M}=1+qB_{vu},\qquad
 B'=B-\frac{q\,B e_u e_v^\top B}{1+qB_{vu}} .                   \tag{27}
$$
The denominator cannot vanish by reduction modulo $q$. At tight order $B\mathbf1=\mathbf1/n$, and $\pi^\top=\mathbf1^\top B$ is the signed row equalizer, of total one. Hence
$$
 B'\mathbf1=\frac1n\left(\mathbf1-\frac{q B e_u}{1+qB_{vu}}\right),
 \qquad
 \mathbf1^\top B'=\pi^\top-\frac{q\pi_u e_v^\top B}{1+qB_{vu}} .
$$
In particular $\mathbf1^\top B'\mathbf1=1-q\pi_u/[n(1+qB_{vu})]$. The sign of this difference is not decided by the congruence. The equalizer $\pi$ is generally different from the stationary law in (26).

Let $U_X$ have columns $e_i$ for the copies in order. Use the $b$-square version of $L$ below. For out-twins $e_i^\top B=e_i^\top-q\mathbf1_T^\top B$ by $MB=I$, so
$$
 U_X^\top B U_X=I+\mathbf1 a^\top,\quad
 a^\top=-q\mathbf1_T^\top B U_X .
$$
Define $K=I+qL$, $E=I-K^{-1}$, $z=E\mathbf1$, $\Delta=1+a^\top z$. Then
$$
\begin{aligned}
 \det M'/\det M&=\det K\cdot\Delta=\Delta,\\
 B'&=B-BU_X\left(E-\frac{za^\top E}{\Delta}\right)U_X^\top B,\\
 U_X^\top B'\mathbf1&=\frac{K^{-1}\mathbf1}{n\Delta}
                 \qquad\text{at tight order}.                    \tag{28}
\end{aligned}
$$
Indeed the small determinant is that of $I+qL(I+\mathbf1a^\top)=K(I+za^\top)$, by $\det(I+ST)=\det(I+TS)$. Acyclicity gives $\det K=1$. Invert the rank-one factor, multiply by $K^{-1}qL=E$, and substitute in the matrix inverse identity (or multiply back). Applying to $\mathbf1$ gives the last line.

For the transitive tournament, $(K^{-1}\mathbf1)_i=(1-q)^{b-i}$ by subtracting consecutive equations. Thus the updated right equalizer has both signs on $X$, irrespective of $\Delta$. For equal incoming columns the transposed computation applies to the left equalizer, with the old common entry $\pi_i$ replacing $1/n$ and the order reversed. The old entries agree by $M^\top\pi=\mathbf1$ and are nonzero by the cofactor congruence. Both effects occur for two-sided twins.

One can sharpen the determinant congruence. Work with rationals of denominator coprime to $q$. The finite geometric identity
$B=\sum_{j=0}^q(-qA)^j+(-qA)^{q+1}B$
and separation through $q$ give $U_X^\top BU_X\equiv I\bmod q^{q+1}$. Since $E$ is divisible by $q$, (28) gives $\Delta\equiv1\bmod q^{q+2}$. None of these signed identities forces an order contradiction by itself. In particular the extra arc raises the arc count to $nD+1$ but leaves minimum outdegree $D$.

## 8. Two reductions at exact order

### 8.1 From one slack row to a strict witness

For a graph on $m$ vertices write $N=M-J$. A strict violation means $Na>0$ for some $a\ge0$. This section uses ordinary real inequalities, with rational witnesses whenever the data are rational.

**Lemma 12 (strictification).** If $a>0$, $Ma\ge a(V)\mathbf1$ and there is a strict row $i$, there is a positive strict violation with the same total mass.

*Proof.* Put $p=M^{-\top}\mathbf1$, $g=\mathbf1-(\mathbf1^\top p/p_i)e_i$ and $h=M^{-1}g$. The denominator $p_i$ is nonzero by the cofactor congruence in Theorem 7. Then $\mathbf1^\top h=0$ and $Mh=g$ increases every row except possibly $i$. Take $a+\epsilon h$ for small positive $\epsilon$. For integral $a$ one may use
$\epsilon=(1+\|h\|_\infty+|g_i|)^{-1}$.
All positive coordinates and the positive slack are then preserved. $\square$

A second useful fact is that weighted CH holds on a fixed graph precisely when there is a probability $p$ with $M^\top p\le\mathbf1$. This is finite minimax applied to $M$, or separation of the convex hull of its columns from the open region above $\mathbf1$. On a tight graph summation forces equality throughout and the cofactor argument makes this $p$ strictly positive. If a positive weight attains equality in **every** row, the same conclusion follows by pairing with it.

### 8.2 An induced obstruction with two antichains

Call two vertices comparable if their open outgoing sets are comparable by inclusion, **or** their open incoming sets are. Equality counts. Write $F(G)$ for the ordinary undirected graph of these pairs.

**Lemma 13.** If $H$ violates weighted CH and no proper nonempty induced subgraph does, then $H$ is strong and
$$
 C=(M_H-J)^{-1}\ge0,\quad
 \delta=(\mathbf1^\top C\mathbf1)^{-1}>0,\quad
 w=\delta C\mathbf1,\quad p=\delta C^\top\mathbf1,\qquad
 M_H w=M_H^\top p=(1+\delta)\mathbf1 .                            \tag{29}
$$
Both probabilities are positive. Moreover $F(H)$ has no edges.

*Proof.* A strict witness $a$ is positive by restricting to its support. A proper terminal strong component would inherit strictness, so $H$ is strong. If $Nz\ge0$ and some $z_i<0$, increase $t$ until $a+tz$ first has a zero coordinate. Its image under $N$ stays positive, contradicting minimality on restriction. Thus $Nz\ge0$ implies $z\ge0$. Apply this to both signs of a kernel vector and to inverse columns. This proves (29), including positivity since no row or column of an inverse vanishes. This ray argument also appears in the [minimal-support sign lemma](../astra_full_ch_sovereign/report.md#11-proved-sign-lemma-for-real-matrices).

Suppose $O(x)\subseteq O(y)$ for distinct $x,y$. The arc $x\to y$ is impossible. If absent, insert $y\to x$. No short return is created, since a short path from $x$ to $y$ would close by changing its first tail to $y$. Strictness persists by monotonicity. In the resulting graph take an induced-minimal strict failure, so (29) holds there by the first paragraph. If $x,y$ both survive, the score at $y$ exceeds that at $x$ by at least $w_y+(q-1)w_x>0$. They cannot both survive. The smaller failure uses no inserted arc, contradicting original minimality. The argument also works if the arc was already present. For $I(x)\subseteq I(y)$ insert $x\to y$ and compare the **transpose** scores of the new minimal failure. This uses its dual in (29), without assuming that the original order problem is invariant under reversal. $\square$

**Theorem 14 (induced descent).** If a tight $q$-free $G$ has even one comparable pair, there is a proper induced strict weighted violation $G[S]$ with
$$
                   S\ \text{independent in } F(G),\qquad
                   |S|\le\alpha(F(G)).                            \tag{30}
$$
In particular every collection of twin classes, even overlapping classes of the two different types, is met at most once per class. No contraction or completion is needed in the output graph.

*Proof.* Orient the selected comparable pair as in Lemma 13. If the arc is new, the all-ones vector on the enlarged graph has all scores at least $n$ and one strict score. Lemma 12 gives a strict failure. If the arc is already there, weighted CH on the original tight graph would give a positive dual with $M^\top p=\mathbf1$. The incoming-containment case contradicts the strict transpose comparison. Outgoing containment with that arc already present is impossible at equal outdegrees.

In the enlarged graph an induced-minimal failure cannot contain both endpoints, by the same strict score comparison. Thus it is a proper induced failure in the original graph. Now take an induced-minimal such failure in $G$. Every inclusion in $G$ survives restriction when both endpoints survive. Lemma 13 proves (30). $\square$

For a transitive tournament inserted on an entire class, any surviving pair is strictly ordered in the relevant scores. The same proof works for simultaneous insertions in disjoint classes, since an internal edit does not change the rows or columns indexed by another class. The final antichain conclusion is stronger than disjoint-class accounting.

**Connectivity-free exclusion.** In particular a tight graph is twin-free if each strong induced subgraph on an independent set of $F(G)$ satisfies one of the weighted criteria above. For instance it suffices that in each such subgraph, at every root, the maximal traces have bipartite intersection graph or admit nested elimination. Another sufficient condition is that every such nontrivial strong induced subgraph has maximum outdegree one, since a strong graph with that property is a directed cycle. The tests can be restricted to proper induced sets when testing for twins. The descent is genuinely induced. An induced failure need not extend by zero weights to the whole graph, because rows outside its support remain constraints there.

### 8.3 The walk-closed lattice and quotient rigidity

Say $S$ is **$q$-convex** if every walk of length at most $q$ with both endpoints in $S$ stays inside $S$. Intersections preserve this property, so every pair generates a least such set by iteratively adjoining all intermediate vertices. Contract $S$ to a point, discard internal loops, and keep every external adjacency that occurs at least once. Then
$$
            G/S\ \text{is }q\text{-free}\quad\Longleftrightarrow\quad
                         S\ \text{is }q\text{-convex}.             \tag{31}
$$
An exterior excursion projects to a forbidden closed walk. Conversely a shortest forbidden quotient cycle must visit the new point and lifts to an exterior excursion with possibly different endpoints in $S$. In particular either type of twin class qualifies. For general partitions one must check the actual quotient, since successive contractions can shorten walks.

**Theorem 15 (rigidity of a certified quotient).** Let $\mathcal P=(V_i)$ be a partition, $H$ its loop-discarding existential quotient, $G_i=G[V_i]$. If $H$ and every $G_i$ satisfy weighted CH, so does $G$. If $G$ is tight, then every cross join present in $H$ is complete in $G$, and for $a_i=|V_i|$,
$$
 M_H a=n\mathbf1,\qquad d^+_{G_i}(x)=(a_i-1)/q\quad(x\in V_i).   \tag{32}
$$
In applications $H$ is $q$-free. This is automatic in (31).

*Proof.* Complete all cross joins. For arbitrary weights choose an outer row of score at most $W$ using the block masses, then an inner row of score at most its block mass. Adding the common external score proves (1) in the completion and hence in $G$. The completion on a tight input has all scores at least $n$ at unit costs. A missing join would supply strict slack, contradicting Lemma 12. Now the inner degrees are constant in each block, say $d_i$. The inner order bound gives $a_i\ge1+q d_i$, and $(M_Ha)_i=a_i+q(D-d_i)\ge n$. A strict row is again impossible by Lemma 12. $\square$

For a single twin class the quotient conclusion is particularly direct. Put mass $b$ on the contracted point, one elsewhere. Old external scores can only increase. The new point has score at least $b+qD=n+b-1$; for in-twins its outgoing set is the union. Thus **the smaller quotient itself strictly violates weighted CH** after Lemma 12. For an exterior row hitting $t>0$ copies the score gain is $q(b-t)$, while the unweighted degree loss is $t-1$. Losing the latter distinction would incorrectly give an ordinary induction on order. For two-sided twins the quotient is induced by keeping any representative. For general out-twins the quotient may collect arrivals to different copies. This explains the independent value of (30).

The conclusion propagates to nonuniform positive weights. Suppose $Mw=W\mathbf1$ with $w>0$ and use $a_i=w(V_i)$. Completing any missing join creates strict slack, impossible by Lemma 12 and the weighted inequality on the completion. With complete joins all internal scores in $V_i$ are the same number $s_i$, bounded above by $a_i$ by inner weighted CH. Each quotient score is $W+a_i-s_i\ge W$. Lemma 12 on the quotient forces equality, so every $s_i=a_i$.

A recursive certificate may split any proper $q$-convex block and certify both pieces, ending in the rooted or packing classes. This proves (1) for the entire recursive class. At tight order every split is a complete substitution of pieces attaining equality at their inherited positive weights. In particular there is no nontrivial independent block in such a split. Arbitrary arc deletions preserve the inequality by monotonicity, and (32) detects every deleted cross arc at equality when the original degree floor is retained.

**Nontransitive sharp family.** For $q\ge3$, $t\ge1$ put $h=qt+1$, $m=(q+1)h$, $d=h+t$. Use the two blocks
$$
 H=C_m^{1,\ldots,d},\qquad L=C_{q+1}[C_h^{1,\ldots,t}].
$$
Both have $m=qd+1$ vertices and degree $d$. The step-sum bound proves freeness of the powers. A mixed short closed walk in a substitution projects to a positive short closed walk, proving freeness throughout. Substitute $L$ at one vertex and $H$ at every other vertex of an outer $C_{q+1}$. The resulting degree is $m+d$ and order $(q+1)m=q(m+d)+1$. Each block and the outer cycle are certified by Theorem 5 and substitution. Compare a vertex in $L$ and a vertex in $H$ whose respective next blocks are both $H$. The induced outgoing row in the former has strictly more $(q+1)$-cycles. The next blocks contribute equally, the cross links are one-way, the internal $H$ row is acyclic and the internal $L$ row contains a full inner power with a $(q+1)$-cycle (steps $t$ repeated $q$ times, then $1$). Thus the graph is not vertex-transitive. Deleting one whole outer block separates it, so the degree minus connectivity is at least $d$, unbounded with $t$.

## 9. The exact residual obstruction

### 9.1 Fixed-cutoff equivalence

The universal order and weighted assertions in (1) are equivalent for each $q$. To see the nontrivial direction, preserve strict inequalities of a hypothetical weighted failure by perturbing to positive rational weights and scale to positive integers $a_i$. Replace $i$ by a cycle power on $qN a_i+1$ vertices with forward steps $1,\ldots,N a_i$, using complete joins. Projection and step sums prove freeness. Every degree in block $i$ is at least $N(Ma)_i$, whereas the order is $qN a(V)+|V|$. Choose $qN>|V|$.

By Theorem 14 a tight twin gives a weighted violation, hence an order violation somewhere. For completeness the converse construction of [Wave 2, §1.3](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) works simultaneously for all twin conventions. Prune a literal failure to degree $d>0$ and take a terminal strong component of order $m\le qd$. Fix an arc $u\to v$ there, put $a=qd-m$, $t=a+3$, $D=td$, $s=ta+1\le(t-1)^2$. Take independent blocks of size $t$ with complete joins. For $s$ distinct pairs $(i,j)$ of nonzero copy indices replace $u_i\to v_j$ by $u_i\to e_{ij}$, with the new vertex pointing to all copies of $O(v)$. The new graph projects homomorphically to the old one by sending the extras to $v$, has order $mt+s=qD+1$ and degree $D$. The zero-index copies form a strong core, reach every old vertex through unmodified predecessor rows, and reach every extra through its designated entrance. Each vertex has an exit to the core. Since $m\ge2d+1$, some old block different from $u,v$ consists of two-sided twins. Thus excluding even just two-sided twins on strong tight inputs is equivalent to the full assertion. At $q=2$ the order bound already follows by counting oriented edges.

### 9.2 A prime obstruction with two families of strict cuts

The following is a global reduction. It does not assume that a minimum-order *tight* twin graph is a minimum-order *weighted* failure. A tight twin graph $G$ of order $n$ with twin class of size $b$ would force the minimum weighted failure order to be at most $\min(\alpha(F(G)), n-b+1)$ by (30) and the quotient argument after (32).

**Theorem 16.** If there is a counterexample to (1) at a fixed cutoff, choose a weighted failure of smallest order $m$ among all $q$-free graphs, then maximize its number of arcs at that order. It satisfies (29) and all of the following.

1. It is strong, saturated under $q$-free arc addition, and has both neighborhood families antichains. The least $q$-convex set containing any two distinct vertices is the whole graph. In particular it is prime for modular decomposition.
2. Every off-diagonal entry of $C$ is strictly positive. For $t\ge0$ with $a=Ct>0$, $W=a(V)$, and every $2\le |S|<m$,
$$
            a(S)+q\,b_a(S)>W+\min_{i\in S}t_i .                    \tag{33}
$$
The same holds for $a=C^\top t>0$ with reverse boundary. At the probabilities $w,p$ in (29) the minimum of the respective tilted function $a(S)+q b_a^\pm(S)$ on nonempty proper sets is $1+\delta$, attained **exactly by the singletons**.
3. At every maximum-weight root for $w$ the cover in (10) has cost strictly less than $q$, whereas every integral cover costs at least $q$. The reverse graph has the same obstruction at the maxima of $p$. Both systems of least rooted kernels have marked cycles with crossings.

*Proof.* Saturation follows by monotonicity. Any proper nonsingleton $q$-convex subset would have both smaller pieces certified by minimality, contrary to Theorem 15. A module (identical exterior arrivals and exits) is $q$-convex, since an exterior excursion closes by changing its first tail. Conversely a $q$-convex subset in a saturated graph must be a module, since completing all its cross joins is safe by (31) and projection. In fact identical exterior **exits** already suffice for convexity, and likewise for arrivals.

For the inverse, $\operatorname{adj}(M-J)\equiv\operatorname{adj}(I-J)=(1-m)I+J\bmod q$. Hence every off-diagonal cofactor is nonzero, and (29) fixes its sign after division. Diagonal zeros are possible by this congruence only for $m\equiv2\bmod q$. The relation to the shifted inverse is
$$
       C=M^{-1}+\frac{w p^\top}{(1+\delta)\delta},
$$
by rank-one inversion. For (33) we have $Ma=W\mathbf1+t$. Inside $S$ each row has score
$$
      W+t_i-q\,a(O(i)\setminus S)\ \ge\ W+\min_S t-q b_a(S).
$$
If (33) failed, every inner score would be at least $a(S)$. Any strict row contradicts minimality by Lemma 12. Equality in all rows requires every member of $S$ to hit the entire boundary, by positivity. Identical exterior exits give a forbidden convex block. Reversal preserves $q$-freeness, the reverse graph violates (1) by (29), and minimality is global, so the same argument applies in reverse. For $t=\delta\mathbf1$ singleton equality is immediate. This extends the strict-cut argument of the [earlier saturation study, §§2.3–2.4](../astra_sat_closure/astra_sat_report.md) to all cutoffs and the inverse cone.

Finally if $w_r=\max_i w_i$, then all $w(O(i))\ge(1+\delta-w_r)/q$. Pricing $y\in H_r$ at $q w_y/(1+\delta-w_r)$ costs at most $q(1-w_r)/(1+\delta-w_r)<q$. Reverse with $p$. The marked-cycle conclusion follows from §3.1. $\square$

Here is a finite version of the inverse-cone test. Define the row
$g_S^\top=(\mathbf1_S+q\mathbf1_{\partial S}-\mathbf1)^\top C$.
Equation (33) requires $g_S^\top t>\min_S t$ for $t\ge0$ with $Ct>0$. Its exact finite test is

* $g_S\ge0$ and $g_S^\top\mathbf1_S>1$,
* at most one coordinate of $g_S$ is zero, and if that coordinate is $j$, then $C_{jj}=0$.

For necessity use coordinate rays by continuity, then use the indicator of $S$, whose image is positive by the off-diagonal condition. Any two zero coordinates also have a joint indicator with positive image, and a single zero with $C_{jj}>0$ has the same problem. For sufficiency subtract $(\min_S t)\mathbf1_S$ from $t$. The strict sum handles positive minima, and a vector supported on the possible lone zero has no strictly positive image. In fact a zero requires $m\equiv2\bmod q$ and also $|S|\equiv m\bmod q$ if $j\in S$, or $|S|\equiv1\bmod q$ otherwise. Multiply $g_S^\top$ by $\det(M-J)$ and use the adjugate congruence above. These tests use only rational arithmetic.

**What remains.** Excluding the simultaneous obstruction of Theorem 16 for every order is equivalent to (1). Necessity was proved above. Conversely any $q$-free graph with the indicated nonnegative inverse gives the strict witness $C\mathbf1$ immediately. The unresolved implication is that short-return exclusion prevents this inverse and cut structure from coexisting. In particular (33) is a *lower* bound on proper tilted cuts, while (10) needs a *lower* bound on a fractional cover price. The integer path argument cannot supply the latter, as (18) demonstrates. Nor does the jump in the number of arcs force a change in the rooted separators, as (25) demonstrates. Neither local obstruction is a counterexample to CH.

## 10. Exact finite verification and scope

The accompanying [standalone verifier](verify_astra_datg4.py) uses the Python standard library, integers and `fractions.Fraction`. It has no external input, random choices, numerical LP solver, network calls or generated data files. Run from the repository root with assertions enabled.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/verify_astra_datg4.py
```

The command completed with exit code 0, no warnings and no bytecode cache in the deliverable directory. A separate run of the same invocation under GNU time recorded 18,480 KiB maximum resident set size, below 600 MB. The resource measurement is specific to this environment. The script's mathematical checks are deterministic.

| Finite check | Coverage and independent comparison |
|---|---|
| Boundaries, pins and quotients | All $3^6=729$ labeled oriented graphs on four vertices, allowing absent edges. One nonuniform rational cost vector and a signed potential with a tie. For radii 1–3 check every Boolean square, greedy base feasibility, coarea and (4). Enumerated rooted minima agree with split-network flows and reverse minima. For cutoffs 2–6 the numbers passing freeness are $729,549,543,543,543$. On these inputs test (31), safe dominance insertion, and, where sinkless, the transversal bound and bipartite matching test when applicable. |
| Twin rank and insertion | For $2\le q\le7$ use three out-twins, a common chain of $q-1$ vertices and three final predecessors. Their rows on the twins are $\{0\},\{0,1,2\},\{2\}$ or all full. With unit costs on the predecessors and cost ten along the chain, singleton ranks are $(2,1,2)$ or $(3,3,3)$. Compare (19) with independently computed separator flows, check least sets and (21), then all eight subgraphs of one transitive order per instance. All 96 edits are checked by flow, with direct post-edit cut enumeration through cutoff five. For (24) the larger instances sample starting sets of size at most two. |
| Linear algebra | For 48 single-arc or full-tournament edits compare direct rational elimination with (26)–(28), the determinant congruence and the general stationary perturbation in both orientations. These graphs are not tight. The tournament ratio of adjacent updated row sums follows from the common old rows of the equalizer on the class, even when their value is not $1/n$. |
| Packing and equality | For $2\le q\le8$ check 28 interval powers including both products in (17), seven two-arm examples, the seven explicit covers (18), and 42 separated equality examples with $1\le t\le3$, $b=2,3$. The prescribed-law network is compared to all subset cuts on the small cycle instances, including infeasible laws. For $3\le q\le8$ check all fractional rows in §4.3 and the obstruction to an integral choice at the chain root. |
| Substitution | Six positive-weight instances of (9) validated against independent flows, with least kernels also enumerated through cutoff five. Six nontransitive towers from §8.3 at $t=1$ are checked by factor freeness, degree, order and the internal row distinction. |
| Algebraic controls outside the hypothesis | For $2\le q\le9$, use $C_{q+1}$ with the extra arc $0\to2$ for Lemma 12 and the forbidden $C_q$ for inverse and cone computations. At $q=2$ these controls include digons. They intentionally violate $q$-freeness and test algebra only. |

The verifier ends with `PASS (exact finite checks only)`. In particular it neither supplies a tight twin input nor certifies that no such input exists. The all-$q$ conclusions are the deductions in §§2–9. The unresolved problem is to exclude the simultaneous inverse and cut conditions in §9.2.


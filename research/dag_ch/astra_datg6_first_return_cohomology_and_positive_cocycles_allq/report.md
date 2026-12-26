# Shortcut orders, positive circulations and the topology of first returns

**Directed Algebraic and Topological Graph Theory · Pillar 6 · All integer cutoffs \(q\ge2\)**

## Abstract

A positive length satisfying every shortcut inequality exists exactly when a digraph on the arcs is acyclic. Keeping only the first arc in each comparison changes the answer. On a cycle coned to a sink, first-arc dominance holds, while even non-strict superadditivity with positive lengths fails. Allowing signed fillings changes the answer again. We give strong prime examples separating shortcut equalities, diamond equalities and superadditivity.

The minimum order of a **prime** obstruction to positive linear closure is \(q+2\) for \(q\ge3\) and five at \(q=2\). With strong connectivity imposed it is **\(q+3\) for every \(q\)**. At this latter order for \(q\ge3\) we characterize failure by two nonconsecutive contacts with a shortest cycle. The general obstruction is a positive dependence of directed cycle classes in a specified quotient of the incidence cycle space.

The weighted CH argument survives independent fractional choices of a row in each successive distance ball. At positive equality these choices become deterministic, form one path at each root and force the tight interval circulant. An even less restrictive one-step fractional certificate works on strong Cayley graphs on which **every two rows intersect**.

We compute the full rooted persistence module of independent blowups of a directed cycle. We construct a signed cyclic return complex, identify its vertex links and compute its stable rational homology. For abelian Cayley graphs with a unique shortest multiset of generators, the global first level is a quotient of a triangulated torus. Finally we sharpen the top-Betti CH criterion of [Pillar 1, (22)](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#93-a-ch-test-in-top-return-homology) using connected components, incoming ranks and a global incidence inequality. The improvement detects an infinite family at exact CH equality missed by (22).

**Scope.** These are paper proofs with [finite checks](verify_astra_datg6.py). The prime cochain question has a negative answer. Unrestricted weighted and ordinary CH remain open here. No Lean certification is asserted.

## 1. The two chain spaces and the target

Let \(D=(V,E)\) be finite, nonempty, simple and loopless, with adjacency matrix \(A\), order \(n\), out-sets \(O(x)\), in-sets \(I(x)\), minimum outdegree \(d\) and directed distance \(\delta\), possibly infinite. Write \(g=q+1\) for the **first permitted length**. Assume every directed cycle has length at least \(g\). Hence walks through length \(q\) have no repetition. A cycle of length \(g\) is induced, since a chord would shorten it. We seek, for every \(w\ge0\) of total \(W\),
\[
           \min_x(Mw)_x\le W,\qquad M=I+qA.                         \tag{1}
\]
Taking \(w=\mathbf1\) gives \(n\ge qd+1\). A sink settles (1). Arguments requiring outgoing choices assume a sinkless graph. A module is a subset seen uniformly in both directions by each outside vertex. Prime means no proper module of size at least two.

Use the arc incidence \(\partial [u,v]=[v]-[u]\). For each bypass \(P=(x_0,\ldots,x_j)\), \(2\le j\le q\), with shortcut \(e=(x_0,x_j)\), set
\[
                    c_P=\sum_{a\in P} [a]-[e].
\]
Let \(C\) have these columns. Let \(B\) also include all differences of two length-two paths with common endpoints. If the shortcut exists the latter differences are redundant. Otherwise they span the sum-zero middle-vertex fiber. This gives precisely the **image** of the enlarged boundary of [Pillar 1, §§7–10](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#7-the-harmonic-cone-and-a-spectral-sufficient-condition), independently of basis or metric. In particular \(B^*\alpha=0\) includes diamond equalities. Both matrices map into \(\ker\partial\). Use real coefficients for separation and rational chains for Betti numbers.

The other chain space records the order of returns, filtered by total directed length. At the first permitted level its facets are the cycles of length \(g\), either with a specified root deleted or taken up to rotation. A shortest cycle may be a boundary for \(B\) even when it supplies a facet of a return complex.

## 2. Two precedence digraphs and three alternatives

For each bypass put an edge \(a\prec e\) for **every** arc \(a\) of \(P\) in \(P_{\rm all}\), and only for its first arc in \(P_{\rm first}\). Acyclicity gives a partial order by transitive closure.

**Theorem 2.1.** The following conditions are equivalent.

1. \(P_{\rm all}\) is acyclic.
2. There is a positive field with \(\alpha_e>\max_{a\in P}\alpha_a\) for every bypass.
3. There is a positive field with \(C^*\alpha\le0\), equivalently \(\alpha_e\ge\sum_{a\in P}\alpha_a\).
4. There is no \(\lambda\ge0\) with \(0\ne C\lambda\ge0\).

In (3) the inequalities can even be made strict. For \(P_{\rm first}\), acyclicity is equivalent to strict first-arc dominance. Its blocks by tail are precisely the relations
\[
 u\longrightarrow v\quad\Longleftrightarrow\quad
 u,v\in O(x),\quad 1\le\delta(u,v)\le q-1.                         \tag{2}
\]
The distances are in all of \(D\).

**Proof.** Positive summands and at least two terms give strict maximum dominance. Strict increase excludes a directed comparison cycle. Given integer topological ranks \(r(a)\), take \((q+1)^{r(a)}\) for strict superadditivity. A comparison cycle \(e_0\prec e_1\prec\cdots\prec e_k=e_0\) supplies one bypass per edge. Summing their columns cancels the marked occurrences and leaves a nonempty sum of arcs. Pairing with a positive superadditive field rules out any such nonnegative image. For the last assertion concatenate the initial arc with a shortest path. Girth ensures simplicity. \(\square\)

The exact linear alternatives are
\[
\begin{array}{c|c}
\text{positive field required}&\text{excluded nonzero nonnegative vector}\\ \hline
B^*\alpha=0& Bz,\ z\text{ signed}\\
C^*\alpha=0& Cz,\ z\text{ signed}\\
C^*\alpha\le0& C\lambda,\ \lambda\ge0 .
\end{array}                                                        \tag{3}
\]
Indeed separate the simplex of nonnegative arc vectors of sum one from the indicated subspace or finitely generated closed cone. The separating functional is strictly positive on each coordinate and nonpositive on the cone, hence zero on its lineality space. This also treats mixed constraints by taking the sum of a subspace and a finitely generated cone. With no arcs the statements hold vacuously. All infeasibility witnesses may be taken rational and scaled to integers, by rational linear feasibility with sum one.

**The homological obstruction.** Put \(\mathcal H_B=\ker\partial/\operatorname{im}B\). Failure of positive closure is equivalent to
\[
                   0\in\operatorname{conv}\{[Z]\in\mathcal H_B:
                           Z\text{ a simple directed cycle}\}.       \tag{4}
\]
Use each cycle with unit edge coefficients. A nonzero nonnegative circulation decomposes by repeatedly subtracting its minimum flow on a positive simple cycle. Normalize the resulting coefficients. Conversely a convex combination representing zero gives a nonzero nonnegative boundary. A minimal dependence needs at most \(\dim\mathcal H_B+1\) cycles, by eliminating affine dependencies. This is a test on the marked cycle classes, valid also on primes. The vanishing of one class is sufficient. The criterion itself allows signed fillings and several classes.

**Which obstruction does a cone remove?** Let \(u_i\to u_{i+1}\) form a cycle of length at least \(g\), and add every \(u_i\to y\) to a sink. Lengths 1 on the rim and 2 on the spokes satisfy all first-arc comparisons. But superadditivity would give
\[
              \alpha_{u_i y}\ \ge\ \alpha_{u_i u_{i+1}}+
                                      \alpha_{u_{i+1}y}.
\]
Summing is impossible. Even strict maximum dominance fails on the last arc. Dually the sum of the triangle boundaries is the rim. Reversing all arcs gives failure already for first arcs, since (2) at the apex contains the rim.

## 3. Minimum prime obstructions

**Theorem 3.1 (order and contacts).** The following minimum orders of failure hold for each of positive \(B\)-closure, positive shortcut-only linear closure and positive superadditivity.

| Class | Minimum order |
|---|---:|
| Prime, \(q\ge3\) | \(g+1\) |
| Prime, \(q=2\) | \(5\) |
| Strong and prime, all \(q\ge2\) | \(g+2\) |

At order \(g+1\) all prime failures consist of a \(g\)-cycle and a pure source or sink with a proper contact set **not contained in a consecutive pair**. At order \(g+2\) in a strong graph, for \(g\ge4\), failure is equivalent to the existence of a \(g\)-cycle and an outside vertex sending to, or receiving from, two nonconsecutive cycle vertices. Primality is unnecessary for this last equivalence.

**Proof, the witnesses.** Between successive contacts with a sink let the forward cyclic gap be \(b\). If all \(b\le g-2\), use the bypass of \(b\) rim steps followed by the next spoke. Its length is at most \(q\). The sum of these columns is the whole rim. A gap of at least \(g-1\) occurs exactly when the contacts lie in a consecutive pair, for nonempty contacts. Reverse for a source. In particular any two nonconsecutive contacts suffice, even in a larger graph.

For a uniform strong witness take the rim \(0\to1\to\cdots\to g-1\to0\), and add exactly
\[
     i\to y\quad(i=g-3,g-2,g-1),\qquad y\to p\to0.                 \tag{5}
\]
The three gaps are \(1,1,g-2\). The shortest circuit through \(y\) has length \(3+(g-3)=g\). The graph is strong. For \(g\ge4\), deleting \(p\) gives the smaller prime sink witness. In a directed cycle any proper nonsingleton subset has an outside predecessor hitting just one member. Thus a module meets the rim in zero, one or all vertices. In (5), containing the rim forces \(p\) by its outgoing incidence and then \(y\) by its incidence with \(p\). With just one rim vertex \(i\), its predecessor forces any extra member to be \(y\), and \(i+1\) distinguishes \(i\) from \(y\). The pair \(y,p\) is distinguished by the rim. The sink version with any nonempty proper contact set is prime by the same argument, using nonuniformity for the whole rim.

**Lower bounds and the one-vertex classification.** An acyclic graph admits the positive gradient of a topological ordering. Up to order \(g\) a cyclic example can only be a bare cycle. At order \(g+1\) without a \(g\)-cycle the only cyclic possibility is again a bare cycle. For a \(g\)-cycle and one further vertex \(u\), write \(T=\{i:i\to u\}\), \(S=\{i:u\to i\}\). If just one side is nonempty and lies in a consecutive pair, there is at most one shortcut triangle and no independent diamond. Give the shortcut length two and all other arcs length one. Empty contacts or all contacts on one side make the rim a module.

If both sides are nonempty, the return along the rim shows that every forward displacement from \(T\) to \(S\) is 1 or 2. After a cyclic cut the contacts lie in \([0,2]\) with all \(T\) before all \(S\). Indeed one fixed outgoing contact confines \(T\) to its two predecessors, and if both occur only their common forward choice remains. Place \(u\) near phase 1 on the circle of circumference \(g\), just above 1 if \(1\in T\), just below if \(1\in S\), and at 1 otherwise. The cycle vertices have their integer phases. Every arc has positive forward length at most \(1+\varepsilon\), with \(q\varepsilon<1\). All walks of lengths \(1,\ldots,q\) have metric length strictly between 0 and \(g\). Equal endpoints imply equal length by reduction modulo \(g\), including the diamond equations. This proves the lower bounds, since on a triangle every proper contact set lies in a consecutive pair.

**Two exterior vertices, \(g\ge4\).** Suppose no stated two-contact obstruction occurs on any \(g\)-cycle. In the absence of a \(g\)-cycle apply the preceding strong argument at the actual girth, or use a bare cycle. Fix a \(g\)-cycle. If the outside vertices are nonadjacent, strength allows each to be placed independently as above. Otherwise write their arc \(y\to z\), and use \(T_y,S_y,T_z,S_z\) as before. Strength forces \(T_y,S_z\ne\varnothing\). Each contact set is a singleton, a consecutive pair or empty. For \(t\in T_y,s\in S_z\), equality \(t=s\) would close a triangle, and the forward displacement is at most 3. Rotate so that
\[
 T_y=[0,b],\quad S_z=[c,e],\qquad b\in\{0,1\},\quad b<c\le e\le3.
\]
Here intervals denote integer sets. Indeed \(S_z\subseteq\{1,2,3\}\) and avoids \(b\). The two-step detours similarly give \(S_y\subseteq[b+1,2]\), \(T_z\subseteq[e-2,c-1]\), using the lift \(-1\) if necessary.

Take \(0<\varepsilon<1/(2q)\). The following placements ensure \(y<z\) and all incident forward lengths in \((0,1+2\varepsilon]\). “Near” means within \(\varepsilon\).

* For \(e=3\) place \(y\) near 1, below if \(1\in S_y\) and above otherwise. Place \(z\) near 2, above if \(2\in T_z\) and below otherwise.
* For \(e=2\) place both near 1, both above if \(b=1\), both below if \(c=1\), and straddling 1 otherwise.
* For \(e=1\) we have \(T_y=\{0\}, S_z=\{1\}\). If \(2\in S_y\) and \(-1\in T_z\), the alternative \(g\)-cycle \(0,y,2,\ldots,g-1,0\) has nonconsecutive vertices \(y,g-1\) sending to \(z\), excluded by hypothesis. With \(-1\) absent put both just below 1. Otherwise put both just above 0.

Unique positive lifts of paths through length \(q\) again prove full linear closure. The converse follows from the gap filling. \(\square\)

The minimum is by vertex count. For \(g\ge4\) even the middle spoke of (5) can be dropped, as the remaining gaps are \(2,g-2\). The endpoint \(g=3\) uses all three spokes. These are obstructions to the method, with no violation of (1).

**What disappears in homology at the minimum.** For (5) with \(g\ge4\), even \(\mathcal H_B=0\). The incidence cycle space has dimension \((g+5)-(g+2)+1=4\). The three gap columns are independent by their disjoint, nonempty rim segments. The bypass \(g-1,y,p,0\) gives a fourth independent column by its use of \(p\). There are exactly two \(g\)-cycles, the rim and \(0,1,\ldots,g-3,y,p,0\). The latter is the sum of the long gap column and this fourth column. Thus both have nonnegative fillings. Below we will see that the global complex at \(g\) consists of their two simplices glued along the common face on \(0,\ldots,g-3\). It and all its vertex links are contractible in this range. A prime obstruction can occur even with this simple return topology.

## 4. Signed fillings can survive an acyclic precedence order

Here are strict separations for **every** \(q\). Indices are modulo \(g\). Start with the directed cycle on \(u_i\), vertices \(a_i\), a vertex \(y\), and arcs
\[
                 u_i\to a_i,\quad u_i\to a_{i+1},\quad a_i\to y .
\]
Optionally include vertices \(b_i\) and arcs \(u_i\to b_i,\ a_i\to b_i,\ a_{i+1}\to b_i,\ b_i\to y\). In both versions add a new path of length \(g\) from \(y\) back to \(u_0\), internally disjoint from everything. These graphs are strong and \(q\)-free. A short bypass cannot use the long path, whose internal vertices have a unique incoming and outgoing arc.

Without \(b_i\), take all lengths one except \(u_i\to a_{i+1}\) and \(a_i\to y\) of length two. This satisfies every shortcut equality. Full \(B\)-closure would also equate the two paths from \(u_i\) to \(y\) via \(a_i,a_{i+1}\). Writing \(p_i=\alpha_{u_i a_i}+\alpha_{a_i y}\) gives
\[
                         p_i=\alpha_{u_i u_{i+1}}+p_{i+1},           \tag{6}
\]
impossible on summation.

With \(b_i\), those two path sums are already equal under **shortcut-only** closure. Expand each \(a\to y\) via \(b_i\), then contract either route from \(u_i\) to \(b_i\). Equation (6) follows again. Yet superadditivity holds with lengths one except
\[
         \alpha_{u_i a_{i+1}}=2,\qquad \alpha_{u_i b_i}=3,\qquad
         \alpha_{a_i y}=2.
\]
The only bypass targets are these three types. To reach \(b_i\) along a detour one enters through \(a_i\) or \(a_{i+1}\), with preceding cost at most two. To reach \(a_{i+1}\) one can first traverse the rim edge, and the routes from \(a_i\) to \(y\) via a \(b\) cost two. A further turn of the rim is too long. Thus (6) is a signed filling of the rim where a nonnegative filling is impossible.

Both versions are prime. A module containing the rim absorbs all \(a_i,b_i\) by their incidence, then \(y\) and the return path. With just \(u_i\) from the rim, \(u_{i-1}\) restricts extra members to its exterior targets, none of which sends to \(u_{i+1}\). Outside the rim, incoming profiles from it distinguish the \(a_i\) and \(b_i\) individually. The remaining vertices induce a directed path, and \(a_0\) separates \(y\) from its interior. This proves strictness on strong primes. For first-arc dominance without superadditivity, use the sink cone of §2, or close it by a return path of length \(g\) to one rim vertex. No new short bypass appears.

## 5. How little of the greedy argument is needed?

Call a sequence of \(q\) consecutive walk vertices a good window when their \(q\) out-sets are pairwise disjoint. These sets miss the first vertex by girth. There is no need to choose the last outgoing arc. The following implications are for existence, with a separate choice allowed at each root in the last condition.
\[
\begin{aligned}
 B\text{-closed positive}&\ \Longrightarrow C\text{-closed positive}
 \Longrightarrow\text{superadditive positive}\\
 &\ \Longrightarrow P_{\rm first}\text{ acyclic}
 \Longrightarrow\text{a sink in every relation (2)}\\
 &\ \Longrightarrow\text{one successor map with all windows good}
 \Longrightarrow\text{a good window from every root}.
\end{aligned}                                                       \tag{7}
\]
For the sink step choose such a successor \(\sigma(x)\). If two tails at times \(i<j\) have a common head \(z\), the walk from \(\sigma(x_i)\) through \(x_j\) to \(z\) has length \(j-i\le q-1\). This contradicts the sink property. In particular a maximum in a first-arc field works. A chosen map can itself be encoded by putting a unique maximum on its selected arc at each vertex. Only comparisons along the selected prefixes ending in a common head matter. For good windows from each root, take a maximum-weight root. The \(q\) diagonal entries sum to at most \(q\max w\) and the \(q\) out-masses sum to at most \(W-\max w\), proving (1).

The local conditions in (7) differ even when the graph has no sinks.

* Give a new vertex arcs to every member of one bare \(g\)-cycle and to just one member of a disjoint second \(g\)-cycle. The latter member is a sink of (2) at that vertex, alongside a full precedence cycle.
* For \(q\ge3\) take \(x\to y_i\) for every \(i\bmod g\), a belt \(y_i\to m_i\to y_{i+1}\), and \(y_i\to t_1\to\cdots\to t_g\to x\) with a shared chain. No \(y_i\) is a sink of (2) at \(x\). Select \(y_0\) at \(x\), and \(t_1\) at every \(y_i\). A window sees at most one \(y_i\) and cannot contain both \(m_i\) and \(x\). All remaining heads are distinct, so every window is good.
* A common map can fail even with windows from every root. Take two disjoint directed \(g\)-cycles \(M_i=(m_{i,0},\ldots,m_{i,g-1})\), \(i=0,1\). Give \(x_i\) the out-set \(M_i\cup\{y\}\), put \(y\to a_0,a_1\) and \(a_i\to m_{i,0}\). Add both arcs \(m_{i,g-1}\to t_1\), a chain to \(t_g\), and \(t_g\to x_0,x_1\). From \(x_i\) a good window must take \(y\), since every marker has a successor in its own cycle. Its next choice must be \(a_{1-i}\), since \(m_{i,0}\in O(x_i)\). These choices conflict at \(y\). Separately they work, continuing along the chosen marker cycle. From a chain vertex use either corresponding continuation, from \(y\) either branch, and from a marker stay on its cycle. Within \(q\) tails the last marker cannot recur as a predecessor of the chosen entry. All sets are therefore disjoint.

In the last two examples any cycle outside the belt or marker cycles must traverse the long chain. At \(q=2\) a good pair is exactly a choice of a sink in (2), so the last two implications are equivalences. For the unordered integral criterion and an independent sufficient test using a periodic walk see [Pillar 3, §5](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#5-exterior-packing-equality-and-a-monomial-quotient).

### 5.1. Fractional capacity and exact duality

Let \(J\) be all ones. A row of a nonnegative matrix \(T\) places mass \(q\) on tails. Consider
\[
                   T\mathbf1=q\mathbf1,\qquad TA\le J-I.            \tag{8}
\]
An anchored random window gives \(T_{xy}=\sum_{i=0}^{q-1}\Pr_x(X_i=y)\), \(X_0=x\). Only the **expected** number of hits on each column is constrained. More generally use
\[
       T=\sum_{i=0}^{q-1}K_i,\qquad K_i\mathbf1=\mathbf1,\quad K_i\ge0,
       \qquad (K_i)_{xy}=0\text{ if }\delta(x,y)>i.                 \tag{9}
\]
There is no coupling requirement between these \(q\) laws. Equivalently each row places mass at least \(i+1\) in its closed ball of radius \(i\) for every \(0\le i<q\). Indeed fill unit slots successively from the nested balls, whose earlier slots have used exactly \(i\) units.

**Theorem 5.1.** Condition (8) alone proves (1). For every stationary row law \(\pi T=q\pi\),
\[
        W-\min_x(Mw)_x\ \ge\ \pi(J-I-TA)w\ \ge0.                   \tag{10}
\]
For prescribed sets of eligible tails \(U_i(x)\ne\varnothing\) for the slots, the exact test for the row at \(x\) is
\[
       \sum_i\min_{u\in U_i(x)} w(O(u))\ \le\ W-w_x
                         \quad\text{for all }w\ge0.                \tag{11}
\]
For coupled random walks replace the left side by the minimum sum along one eligible walk. A homogeneous Markov kernel \(P\) with \(T=\sum_{i<q}P^i\) satisfying (8) exists **if and only if** a deterministic successor map in (7) exists, with \(P\) supported on arcs.

**Proof.** Stationarity exists by Cesàro averaging for \(T/q\). Expand (10) using \(\pi M=\pi+\pi TA\). At one root the possible load vectors form the sum of convex hulls of eligible rows, or the convex hull of walk loads. Add the nonnegative orthant. If this closed convex set omits \(\mathbf1^\top-e_x^\top\), strict separation gives a nonnegative price vector because the set is upward closed. Minimizing its pairing gives precisely a violation of (11). For the Markov assertion the initial row already consumes capacity one at every \(z\in O(x)\). Every positive-probability continuation must avoid hits there at all subsequent times. Restart at any suffix, using homogeneity and the hypothesis at every root. Every deterministic selection from the support now has good windows. The reverse is immediate. \(\square\)

The completely unrestricted dual of (1) is the existence of one probability \(p\) with \(pM\le\mathbf1^\top\), by the same separation argument using the convex hull of the rows of \(M\). It needs no separate packing for each excluded root. This distinction will be strict even for strong primes.

### 5.2. Rigidity at equality despite independent randomization

**Theorem 5.2.** Assume \(n\ge2\) and (8)–(9). If some \(w>0\) has \(Mw\ge W\mathbf1\), then \(D\) is the interval circulant \(I(qd+1,d)\) with steps \(1,\ldots,d\). Every slot law is deterministic, following successive steps \(d\) in a suitable labelling. The law \(w\) is constant. Conversely these choices work. The conclusion applies in particular to ordinary equality \(n=qd+1\).

**Proof.** By (10) we have \(\pi M=\mathbf1^\top\). The integer matrix \(M\) is invertible since \(M\equiv I\bmod q\), and every entry of \(\mathbf1^\top\operatorname{adj}M\) is 1 modulo \(q\). Thus \(\pi\) has full support and \(TA=J-I\). Both factors are invertible. Applying this identity to \(\mathbf1\) gives \(A\mathbf1=d\mathbf1\), \(d=(n-1)/q>0\). Also
\[
 AT=\mathbf1 k^\top-I,\qquad k^\top=d\mathbf1^\top A^{-1}.
\]
Its nonnegative diagonal gives \(k_i\ge1\), and row sums give \(\sum k_i=n\). Thus \(AT=TA=J-I\), both in- and outdegrees equal \(d\), and \(T=J/d-A^{-1}\).

Only slot \(q-1\) can cover any vertex of \(I(x)\), since an earlier hit closes too short a walk. These \(d\) vertices each need unit coverage and every row has exactly \(d\) heads. Every last choice therefore has out-set \(I(x)\). Invertibility forces a unique such tail \(l(x)\), and distinct columns force \(l\) to be a permutation. With \(L_{x,l(x)}=1\) its permutation matrix,
\[
 A^\top=LA,\qquad LAL^\top=A,\qquad T^\top=T L^{-1},
 \qquad T_{xy}=T_{y,l(x)}.                                         \tag{12}
\]
The last tail has distance \(q-1\) from \(x\). Thus on the support of \(T\),
\(\delta(x,y)+\delta(y,l(x))\ge q-1\). Summing against \(T_{xy}\), the two distance sums agree by (12), and each is at most \(n\sum_{i<q}i=nq(q-1)/2\) by (9). Equality follows throughout. Every slot \(i\) uses distance **exactly** \(i\), and every supported \(y\) lies on a geodesic to \(l(x)\).

Now let \(y,u\) be possible choices in slots \(i<j\) of the same root. If they share a head \(z\), transport a path \(x\leadsto y\to z\) by the automorphism \(l\), follow \(l(z)\to u\) by (12), and then a geodesic \(u\leadsto l(x)\). The closed length is
\[
                  (i+1)+1+(q-1-j)=q+1+i-j\le q .
\]
Thus the unions of possible out-sets at different slots are disjoint. They miss \(x\) and each has at least \(d\) members. Their total size is at most \(qd\), so all choices within each slot have identical rows and hence coincide. This is the step that turns independent fractional laws into integral windows.

For completeness we finish the integral argument of [Pillar 3, Theorem 7](../astra_datg3_quiver_path_algebra_nullstellensatz_modq_allq/report.md#51-an-unordered-criterion-with-rigid-equality). In the selected set \(S_x\), every member except \(x\) has a unique parent by \(TA=J-I\). There is no cycle on \(q\) vertices. Hence the parents give a rooted tree, necessarily one path because \(l(x)\) is at distance \(q-1\). Denote its first successor by \(f(x)\). Every predecessor of \(f(x)\) other than \(x\) is in \(O(x)\), since coverage from any later tail closes a walk of length at most \(q\). Equal sizes give
\[
 O(l(f(x)))=I(f(x))=\{x\}\cup(O(x)\setminus\{f(x)\}).
\]
Two roots with the same first successor would give a digon, so \(f\) is a permutation. Comparing the two partitions of heads and using invertibility of \(A\) gives \(S_{f(x)}=S_x-\{x\}+\{l(f(x))\}\) as indicator vectors. The new last vertex is \(l(f(x))\), so the common suffix occurs in its old path order. Consequently the path is \(x,f(x),\ldots,f^{q-1}(x)\) and
\[
        \mathbf1_{O(f^q(x))}=\mathbf1_{O(x)}+e_x-e_{f(x)}.          \tag{13}
\]
Summing the partition rows over an \(f\)-orbit \(F\) gives \(\mathbf1_F^\top M=|F|\mathbf1^\top\). Reduction modulo \(q\) excludes a proper orbit. Label \(f^i(x)\) by \(id\bmod n\). Interval rows satisfy (13) since \(qd\equiv-1\bmod n\). Their difference from the given rows is constant along \(f^q\), which is transitive, and the diagonal fixes every coordinate at zero. Finally \(\pi>0\) forces \(Mw=W\mathbf1\), so invertibility gives the constant law. The interval partitions by steps \(d\) prove the converse. \(\square\)

## 6. Strictness and limits of randomized certificates

### 6.1. Time-dependent walks when no three tails work

For \(q\ge3\) put \(h=2q+1,\ N=2^h-1,\ k=4q,\ m=2k^2+1\). On \(\mathbb Z_N\times(\mathbb Z_m)^2\) use step set \(U\times S\), where
\[
 U=\{1,6,10\}\cup\{2^j:2\le j<h\},\quad
 T_0=\{(a,a^2):1\le a\le k\},\quad
 S=T_0\cup(\mathbb Z_m\times0)\cup(0\times\mathbb Z_m).
\]
The steps generate the group since \((1,0,0)\) and all axis choices are available. Each base step is the sum of at most two powers of two. A nonempty sum of at most \(q\) steps gives fewer than \(h\) tokens. Carry equal powers in pairs, wrapping \(2^h\) to 1. The number of tokens decreases, leaving a nonempty proper set of distinct powers with sum in \((0,N)\). This proves freeness. Compare the binary example of Pillar 3, §5.2.

Since \(S-S\) is the whole second group, two rows intersect exactly when their base displacement is in \(U-U\). All steps except 1 lie there, by doubling including the wrap and by \(6=10-4,\ 10=16-6\). A difference of 1 is impossible, and \(2=6-4\) is a difference. A good three-tail window would therefore need base steps 1,1, making its extreme rows intersect.

Take the first step \((1,t)\) uniformly for \(t\in T_0\) and all subsequent steps \((16,0)\). The later base positions \(1+16i,\ 0\le i\le q-2\), are below \(2^{h-1}\) and outside \(U-U\). Indeed wrapped negative differences are larger, and a positive odd difference would require an even step \(2+16i\), absent. Later rows miss the initial out-set and by girth miss the root. At any time a prescribed second coordinate is hit for at most four \(t\)'s. Each axis contributes at most one, and two parabola points with prescribed sum have prescribed sum and sum of squares of the parameters without wrap, hence at most two orders. The later expected load is at most \(4(q-1)/k<1\). This proves (8) by actual random walks. It separates time-dependent randomization from every per-root deterministic window test.

### 6.2. Removing the coupling, then the anchor

For strictness of (9) over random walks when \(q\ge3\), take a directed \(g\)-cycle \(m_0,\ldots,m_{g-1}\) and a chain \(s_1\to\cdots\to s_g\to x\). Add exactly
\[
 O(x)=\{y,m_0,\ldots,m_{g-1}\},\quad O(y)=\{z,t\},\quad
 O(z)=\{t,s_1\},\quad O(t)=\{m_0\},\quad m_{g-1}\to s_1.
\]
The graph is strong and every return outside the marker cycle traverses the chain. An anchored walk from \(x\) cannot use a marker at time one or \(t\) at time two because the initial row uses every marker column. It must start \(x,y,z\), hitting \(t\) twice. Yet for (9) take the tails \(x,y,s_1,s_2,\ldots\) through slot \(q-1\), since \(s_1\) is reachable in two steps via \(m_{g-1}\). Their out-sets are disjoint. For a chain root follow the chain to \(x\) and use this same list truncated to fit. The earlier chain heads are disjoint from the later ones by the chain length. From \(y,z\) take \(t\), from \(t\) enter the marker cycle, and on the cycle stay there. These are good windows, proving (9) at every root.

Even (9) can be too strong. We give a self-contained version of the [Haight–Ruzsa construction as developed by Nathanson](https://arxiv.org/abs/1604.03015). Choose a prime \(p>q\). Start with the trivial group \(G_0\) and zero map \(f_0\). At stage \(j=1,\ldots,q\), index new coordinates by pairs of nonnegative integer functions \(a,b\) on \(G_{j-1}\) with total sum in \([1,q]\) and joint support of size \(j\). Adjoin one \(\mathbb F_p\) per index and define
\[
 f_j(v,z)=\left(f_{j-1}(v),
        \left(-\frac{a(v)}{a(v)+b(v)}z_{ab}\right)_{ab}\right),
\]
using coefficient zero for a zero denominator. In every nonempty sum of at most \(q\) terms \(f_j(u)+u\) or \(f_j(u)\) using at most \(j\) distinct inputs, some coordinate vanishes. With fewer than \(j\) projected inputs this follows by induction. Otherwise each of the \(j\) projections has just one lift, and counting the two kinds of terms gives an index whose coordinate cancels. This also proves the initial step.

Translate \(\{f_q(u), f_q(u)+u:u\in G_q\}\) by the all-ones vector to form \(S\subset G=G_q\). Then \(S-S=G\) and \(0\notin iS\) for \(1\le i\le q\), since the indicated zero coordinate becomes \(i\). Write \(a=|S|\) and \(b=\max_z|S\cap(z-S)|<a\). Equality would give \(S=z-S\) and \(2S=z+S-S=G\). Choose \(r\) with \(q b^r\le a^r\). The Cayley graph on \(G^r\) with steps \(S^r\) is strong by the difference property and finiteness, and \(q\)-free by projection. **Every two rows intersect.** Still \(T=qA/a^r\) satisfies (8), since \(A^2\) has zero diagonal and entries at most \(b^r\). In (9) the first slot consumes the initial row and leaves no possible tail for the second. This is an existence construction, with no claim that its enormous graphs were enumerated.

### 6.3. A strong prime barrier to every packing (8)

Let \(H=C_g[C_g]\) have blocks \(B_i\), each a directed \(g\)-cycle, and complete forward joins from \(B_i\) to \(B_{i+1}\). Designate \(r_i\in B_i\). Add one marker \(p_i\) per block with out-set \(O_H(r_i)\) and sole incoming arc \(r_{i-1}\to p_i\). Projection of \(p_i\) to \(r_i\) preserves arcs. Thus the extension is \(q\)-free, and it is strong. Every arc has intersecting endpoint out-sets, already among old heads.

Here is a check of primality. The old part of a module is a module of \(H\). Within one block it is empty, a singleton or the block. If it meets several blocks its index set is a module of the base cycle, hence all indices. No old vertex can then be omitted, since it distinguishes its next and previous blocks. All old vertices together force every marker. An old part equal to \(B_i\) forces \(p_{i+1}\) by the nonuniform incidence from \(r_i\), but \(p_{i+1}\) sends to \(B_{i+2}\) and \(B_i\) does not. For an old singleton \(x\) and a marker \(p_i\) in the same module their old out-profiles must agree off \(x\), hence everywhere by equal size. This forces \(x=r_i\), distinguished by the other old vertices of \(B_{i-1}\). Distinct markers have distinct old profiles.

The uniform probability on the \(g^2\) old rows is a dual for (1). Old columns have score \((1+q(g+1))/g^2=1\) and marker columns \(q/g^2\). But for (11) at \(x\in B_0\) put mass \(g\) at \(x\), zero on the rest of \(B_0\) and all markers, \(1+1/g\) per vertex of \(B_1\), and one elsewhere. Every out-set has mass at least \(g+1\), since the unit gain in \(B_1\) covers the possible loss of the internal successor in \(B_0\). Yet
\[
                   W-w_x=q(g+1)-q+1<q(g+1).
\]
Thus even unrestricted row choices in (8) fail. This simultaneously shows why a prime reduction cannot by itself make the greedy proof universal.

## 7. Returns, persistence and a quantitative contraction

Use [Pillar 1, (20)](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#92-first-nonempty-level-and-the-return-order). The degree-\(p\) basis of \(\mathcal R_x(L)\) consists of words \((v_0,\ldots,v_p)\) avoiding \(x\), without consecutive equal letters, with
\[
       \delta(x,v_0)+\sum_{i<p}\delta(v_i,v_{i+1})+\delta(v_p,x)\le L.       \tag{14}
\]
Use alternating deletion modulo consecutive repetitions, with zero boundary on a single letter. For reduced homology include the empty word in degree \(-1\) with augmentation. The filtration maps are literal inclusions. The distances may pass through \(x\) internally. Substituting a first-hit metric changes later levels. For context see [Hepworth and Roff on reachability homology](https://arxiv.org/abs/2312.01378) and [their length filtration](https://arxiv.org/abs/2404.06689).

Let \(g_x\) be the shortest positive return length, infinite if absent. Nonempty levels start at \(g_x=\min_{v\ne x}(\delta(x,v)+\delta(v,x))\), detected by ordinary \(H_0\). At birth, expanding the jumps gives a simple shortest cycle, every proper segment geodesic. Each letter has its fixed rank \(i=\delta(x,v)\). The rank sets
\[
 V_i(x)=\{v:\delta(x,v)=i,\ \delta(v,x)=g_x-i\},\qquad 1\le i<g_x
\]
form an order by \(u<v\) when the positive rank difference equals \(\delta(u,v)\). Concatenating geodesics proves that the return complex is its order complex. In particular every face extends to one vertex per rank. This recovers the first level of Pillar 1 and explains the use of **ordinary** \(H_0\) in the freeness test.

**Theorem 7.1 (lifetime bound).** Let \(S\) be the strong component of a cyclic root \(x\). Put
\[
 \kappa_x^+=\min_{u\in O(x)\cap S}\ \max_{a\in O(x)\cap S}\delta(u,a),
 \qquad
 \kappa_x^-=\min_{u\in I(x)\cap S}\ \max_{a\in I(x)\cap S}\delta(a,u).
\]
Every reduced persistence map from \(L\ge g_x\) to \(L+\min(\kappa_x^+,\kappa_x^-)\) is zero. Each radius is at most \(g_x\). A universal source in the outgoing relation (2) restricted to \(S\) is exactly \(\kappa_x^+\le q-1\).

**Proof.** Prepend the minimizing \(u\) in the augmented normalized complex, using zero when this duplicates the first letter. For a nonempty word the cost increase is \(1+\delta(u,v_0)-\delta(x,v_0)\), at most \(\kappa_x^+\) by taking the first step \(a\) of a shortest path from \(x\) to \(v_0\). This includes the empty-word operation in the filtration bound, since a first step of a shortest return gives \(\delta(u,x)\le\kappa_x^++g_x-1\). Alternating deletion gives \(\partial H+H\partial=\) inclusion. Reverse words for the incoming version. Choosing \(u\) itself on a shortest return bounds the outgoing radius by \(g_x\) via \(x\), and similarly in reverse. \(\square\)

For \(I(n,d)\), \(n>2d\), the first step \(+1\) reaches each other step in one move. Every nonzero reduced bar therefore has length one. At \(n=qd+1\) precisely \(\binom{d-1}{q}\) top bars start at \(g\) and all end at \(g+1\), by [Pillar 1, Theorem 9.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#94-exact-first-return-homology-of-intervals-and-their-substitutions). For any root, ordinary \(H_0\) has one infinite bar from \(g_x\) when finite. All other classes eventually disappear.

### 7.1. The full barcode of independent cycle blowups

Replace the vertices of a directed \(h\)-cycle, \(h\ge3\), by independent classes of positive sizes \(m_0,\ldots,m_{h-1}\) with complete forward joins. Put \(x\) in class zero. Write
\[
 A_0=\prod_{i=1}^{h-1}(m_i-1),\qquad
 B_0=\begin{cases}m_0-2&m_0>1,\\1&m_0=1,\end{cases}
 \qquad N_k=k(h-1)+(k-1)\mathbf1_{m_0>1}.
\]
**Theorem 7.2.** Besides the ordinary infinite degree-zero bar from \(h\), the entire barcode consists of
\[
 \boxed{\quad [kh,(k+1)h)\ \text{in degree }N_k-1,\quad
                 A_0^k B_0^{k-1}\ \text{copies},\qquad k\ge1.\quad} \tag{15}
\]
Zero multiplicities are omitted and \(0^0=1\). In particular the universal lifetime bound \(g_x\) is sharp. The equal-class examples are circulants on \(\mathbb Z_{hm}\) with steps congruent to 1 modulo \(h\).

**Proof.** Distances between distinct letters are least strictly positive forward class gaps, including cost \(h\) inside a class. Define \(F_j\) on augmented interior words of prefix cost at most \(j\), starting at \(x\) but dropping the closing cost. A nonempty word closes at the next strictly larger multiple of \(h\). Thus throughout the interval in (15) the augmented complex is \(F_{kh-1}\).

For \(j\ge1\) the new words end in one of \(s_j=m_{j\bmod h}-\mathbf1_{h\mid j}\) available letters \(v\). Appending \(v\) to a word of \(F_{j-1}\) costs at most \(j\) in total, by the next occurrence of its residue. The kernel of this operation modulo old words is spanned by
\[
 \{\text{cost }\le j-h-1\}\ \cup\
 \{\text{cost }j-h\text{ ending in }v\}.                            \tag{16}
\]
Indeed the next occurrence is earlier than \(j\) exactly in the first range, with an adjacent duplicate also killed at cost \(j-h\). The empty word does not end in \(v\). Denote this subcomplex by \(D_v\). It is zero for \(j\le h\), and contractible afterward by signed append of \(v\). Deleting the last letter of a word in the second set lowers its cost, and all other faces still end in \(v\) or have lower cost. This proves closure. Append sends the first set into (16) and vanishes on the second, with the usual augmented contraction identity.

Removing the last letter from a new word now gives, up to the shift sign,
\[
          F_j/F_{j-1}\simeq\bigoplus_v (F_{j-1}/D_v)[1].
\]
This is an isomorphism of complexes, since the last deletion goes to an old word. In homology each summand identifies with the previous homology shifted by one. The connecting map is summation up to sign, as is seen by appending to a cycle and taking its last face. Whenever \(s_j>0\) it is onto. The long exact sequence kills the old homology under inclusion and gives the old vector spaces shifted up one with multiplicity \(s_j-1\). If \(s_j=0\) nothing changes. Start at \(F_0=\mathbb Q[-1]\) in the sense of a single generator in degree \(-1\). Counting the nonempty steps and multiplying their factors through \(kh-1\) proves (15). Between successive displayed levels at least one nonempty step occurs, so the reduced maps vanish. \(\square\)

### 7.2. Exact survival from a complete first level

Suppose \(g_x=g\) and the first complex is the full join of its \(q\) rank sets. On each \(V_i\) join \(u,v\) by an undirected edge if either directed distance is at most \(t\), and let \(c_i(t)\) be the component count. Then
\[
 \operatorname{rank}\big(H_{q-1}(\mathcal R_x(g))\to H_{q-1}(\mathcal R_x(g+t))\big)
                     \le\prod_i(c_i(t)-1).                         \tag{17}
\]
Equality holds if no new letters enter by \(g+t\).

Indeed top cycles of the join are the tensor product of the rank augmentation kernels, as follows by summing along each coordinate. A difference \(u-v\) in one factor with \(\delta(u,v)\le t\) dies by replacing it with the ordered pair \((u,v)\). The full join supplies the adjacent arcs, the cost increases by at most \(t\), and all faces in the other factors cancel. Such differences span the kernels of reduction to components. Conversely, without new letters project a word to the oriented simplex of its rank-component labels, zero for a duplicate. Two letters at the same rank in that order force cost at least \(g+\delta(u,v)\) by (14), so they have the same label. Thus the projection lands in the component join and commutes with boundary by alternating cancellation. At birth it surjects in top homology by choosing representatives. This proves equality.

## 8. Global cyclic returns

Use a generator \([v_0,\ldots,v_p]\) of degree \(p\) with cyclic perimeter \(\sum_i\delta(v_i,v_{i+1})\le L\) (indices cyclic). For \(p>0\) require cyclically consecutive letters distinct. A singleton \([v]\) is admitted from \(g_v\), not from zero. Impose the relation
\[
             [v_p,v_0,\ldots,v_{p-1}]=(-1)^p[v_0,\ldots,v_p].       \tag{18}
\]
Thus a sign-reversing stabilizer kills a word over \(\mathbb Q\). Let \(\mathcal R_{\rm cyc}(D;L)\) have alternating deletion, with repeated cyclic neighbors killed. This normalization matters even in the limit.

To verify the definition, first allow repetitions, charging a constant word on \(v\) the cost \(g_v\). Deletion cannot raise cost, since a nonconstant closed tour through \(v\) has length at least \(g_v\). Alternating deletion descends through (18) by moving the last deletion past the others. The words of length at least two with equal cyclic neighbors span a subcomplex. Rotate the pair into adjacent linear positions. Deleting either member cancels, and the other faces retain the pair. Quotienting gives the asserted differential with square zero.

### 8.1. At girth, links and incidence

Below \(2g\) a positive tour cannot repeat a letter cyclically, since it would split into two positive returns. At \(L=g\) the words are exactly cyclic subwords of \(g\)-cycles. A vertex set has at most one cyclic order there, since fixing a member orders all others by their distances from it. We therefore obtain an ordinary simplicial complex \(K\) of dimension \(g-1\) when nonempty. Its facets are unrooted directed \(g\)-cycles. Its link at \(x\) is \(\mathcal R_x(g)\) for active \(x\), meaning \(g_x=g\). In particular
\[
      (j+1)f_j(K)=\sum_{x:g_x=g} f_{j-1}(\mathcal R_x(g)),\qquad f_{-1}=1.
                                                                        \tag{19}
\]
At any \(g_x\le L<2g\), quotient by the subcomplex of words avoiding \(x\), **retaining ambient distances**. Rotate \(x\) first. Deleting it gives zero relatively and the remaining faces give minus the rooted differential with augmentation. Thus the relative complex is the suspension of the augmented \(\mathcal R_x(L)\), naturally in these levels. This gives a long exact sequence of persistence modules. At \(2g\) the unique marked occurrence argument can break down.

Write \(b_x=\beta_{q-1}(\mathcal R_x(g))\), zero at inactive roots, and \(b_{\rm cyc}=\beta_q(K)\). Then
\[
                          g\,b_{\rm cyc}\le\sum_x b_x .              \tag{20}
\]
Choose pivot facets for a reduced row-echelon basis of global top cycles. Projection to facets containing \(x\) sends cycles to link cycles by the relative description. The basis vectors with pivots there stay independent. Each pivot is counted \(g\) times. No top boundaries have to be factored out. For independent blowups of \(C_g\) the global complex is the join of **all** \(g\) classes, so \(b_{\rm cyc}=\prod_i(m_i-1)\). Equal large sizes show the coefficient \(g\) in (20) cannot be uniformly increased.

### 8.2. Stable cyclic homology

**Theorem 8.1.** Sum the following contributions over strong components \(S\) supporting a cycle. Put \(E_S=\ker(\mathbb Q^S\xrightarrow{\sum}\mathbb Q)\). For a fixed degree \(p\) the result stabilizes by \(L\ge(p+2)\max_S\operatorname{diam}S\), with an empty sum giving zero.
\[
 H_p(\mathcal R_{\rm cyc}(D;\infty))\ \cong\
 \bigoplus_S
 \begin{cases}
 \mathbb Q & p=0,\\
 E_S & p\ge3\ \text{odd},\\
 0 & \text{otherwise}.
 \end{cases}                                                       \tag{21}
\]
In contrast to the rooted case, the odd groups survive indefinitely. They depend on killing cyclic repetitions.

**Proof.** A finite tour stays in one such component. The stated bound includes all words through degree \(p+1\), including singletons since \(g_v\le 1+\operatorname{diam}S\). Work on one \(S\) at infinity. Write \(F\) for the full signed cyclic quotient with repetitions, and \(N\) for its subcomplex of repeated cyclic neighbors.

We include the bicomplex argument to fix signs, following the standard cyclic resolution in [Loday, *Cyclic Homology*, §2.1](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/loday-book.pdf#page=69). Put \(C_j=\mathbb Q[S^{j+1}]\), \(b\) all alternating deletions, \(b'\) omitting the last, \(t\) signed right rotation, \(\nu=1+t+\cdots+t^j\). Both boundaries are zero in degree zero. Moving a deletion past rotation and then summing the rotations gives
\[
                   b(1-t)=(1-t)b',\qquad b'\nu=\nu b.
\]
In columns \(0,1,\ldots\) place these \(C_j\) with vertical maps \(b,-b',b,-b',\ldots\). Horizontal maps to the left are \(1-t\) from odd columns and \(\nu\) from positive even columns. The identities give anticommuting squares. Row homology is just \(F\) in column zero by averaging a finite cyclic action. Vertically, prepending a fixed letter contracts augmented \(b\) and unaugmented \(b'\). Only one copy of \(\mathbb Q\) at height zero in each even column survives. The first-quadrant double complex therefore gives \(H_{2i}(F)=\mathbb Q,\ H_{2i+1}(F)=0\). Constant words of odd length represent the generators by projection to a one-letter set and its section.

Filter \(N\) by the number of cyclic runs of equal letters. The one-run part consists of constants of odd length at least three, with zero boundary. For \(r\ge2\) fix the cyclic pattern of \(r\) runs and start at a run boundary. On the associated graded only deletions inside nonsingleton runs remain. In length grading this is the tensor product of \(r\) copies of the complex with basis \(e_m,\ m\ge1\), and
\[
              d e_m=e_{m-1}\ \text{for odd }m\ge3,\qquad d e_m=0
                       \ \text{otherwise}.
\]
Keep only summands with some run longer than one, shift total length down by one, and take coinvariants under the pattern stabilizer. Indeed moving a block of size \(m\) past the other \(M-m\) letters gives sign \((-1)^{m(M-m)}\), as required. Split each factor as \(e_1\) plus contractible pairs. Every retained summand before coinvariants is acyclic, and finite coinvariants over \(\mathbb Q\) are exact. The filtration is finite in each degree. It follows that \(H_{2i}(N)=\mathbb Q^S\) for \(i\ge1\), generated by constants, with all other groups zero. Inclusion into \(F\) induces the sum map there. The exact sequence of \(N\to F\to F/N\) proves (21). \(\square\)

### 8.3. A weighted certificate on global facets

There is also a useful positive-cone test on the **facets** of \(K\). Choose a probability \(\lambda\) on them and set \(t_C(y)=|\{u\in C:u\to y\}|\). The law obtained by taking a uniform vertex of the sampled cycle proves (1) exactly when
\[
               \sum_{C\not\ni y}\lambda_C(qt_C(y)-g)\le0
                              \quad\text{for each }y.              \tag{22}
\]
Indeed a cycle containing \(y\) contributes \(1+q=g\) to the unnormalized column because it is induced. Every other cycle contributes \(qt_C(y)\). This gives the exact dual within mixtures of first-return facets. On \(C_g[C_g]\) take the internal cycles uniformly. For each \(y\) exactly one other cycle sends all \(g\) heads to \(y\), and the remaining \(g-2\) send none, giving equality. Here the internal cycles are precisely examples of positive \(B\)-boundaries by coning. Their classes vanish in (4) but their vertex occupations give a sharp weighted dual. This illustrates why signs, markings and the chosen chain space all matter.

## 9. Exact first levels beyond intervals

### 9.1. A shortest multiset gives a torus quotient

Let \(D=\operatorname{Cay}(G,S)\) be additive on a finite abelian group. Suppose no nonempty sum of fewer than \(g\) steps is zero and that there is exactly one **multiset** of \(g\) steps summing to zero. Write its distinct steps as \(s_1,\ldots,s_a\), multiplicities \(r_i\ge1\), \(\sum r_i=g\). Set \(H=\langle s_1,\ldots,s_a\rangle\), \(c=[G:H]\). Inactive generators are allowed.

**Theorem 9.1.** At each root the first complex is the order complex of the proper part of \(\prod_i[0,r_i]\). Its reduced homology is zero if any \(r_i>1\), and otherwise is one copy of \(\mathbb Q\) in degree \(g-2\). The **ordinary global** Betti polynomial is
\[
              \boxed{\ \sum_j \beta_j(K)t^j=c(1+t)^{a-1}.\ }        \tag{23}
\]
When all steps are active, the same hypothesis proves weighted CH.

**Proof of the rooted assertion.** Write \(\phi(b)=\sum b_i s_i\) for a submultiset. Two proper nonempty submultisets with the same value must have the same size, since replacing the larger in a return by the smaller would shorten it. Replacing one by the other at equal size forces equality by uniqueness. No proper nonempty part represents zero. The only collision on the full box is therefore its bottom and top. Any ordering of the multiset is allowed. Inclusion of submultisets is precisely return comparability, by extending chains to orderings and conversely expanding shortest returns.

For all \(r_i=1\) this is the subdivided boundary of a \((g-1)\)-simplex. If \(r_i>1\) the order map \(b\mapsto b\vee e_i\) stays in the proper part and retracts onto a poset with least element \(e_i\). The identity and this greater map induce homotopic maps by triangulating the order prism (use the old vertices up to a cut and the new vertices afterward). Thus the complex is contractible.

**Proof of (23).** Label the \(g\) occurrences separately by coordinates of \(\mathbb Z^g\), and let \(\psi:\mathbb Z^g\to H\) send each unit vector to its step. The diagonal \(\mathbb Z\mathbf1\) lies in the kernel. In \(U=\mathbb R^g/\mathbb R\mathbf1\) use the triangulation with maximal simplices
\[
     v,\quad v+e_{\sigma(1)},\quad \ldots,\quad
            v+\sum_{i=1}^{g-1}e_{\sigma(i)},\qquad
     v\in\mathbb Z^g/\mathbb Z\mathbf1,\quad \sigma\in\mathfrak S_g.
\]
To see the tiling, subtract the last coordinate, identify \(U\) with \(\mathbb R^{g-1}\), and rotate each list of increments to put the last coordinate step last, changing the starting vertex accordingly. This is the unit cube subdivision by ordering fractional parts. Common faces agree. Divide first by the full lattice \(\Lambda=\ker\psi/\mathbb Z\mathbf1\), obtaining a \((g-1)\)-torus with labelled simplices. Then divide by \(P=\prod_i\mathfrak S_{r_i}\) permuting occurrences of equal steps. It preserves the lattice and the triangulation.

The resulting faces are exactly those of the global complex on \(H\). A lifted face specifies a starting point and an ordered cyclic partition of the \(g\) occurrences into nonempty gaps. Its projected vertices are distinct by the shortest-sum hypothesis. Conversely the cyclic order of the vertices is fixed by distances. Each proper gap displacement specifies its multiset uniquely by the box injection, so any two lifts differ by a permutation of equal occurrences and a kernel translation, after aligning their starting points. For a singleton the only gap is the whole multiset. This proves the face identification including all attaching maps. In particular stabilizers fix faces pointwise. The remaining cosets give disjoint copies.

The rational chains of the quotient are the coinvariants of the torus chains, equivalently the invariants by averaging. The torus homology is the exterior algebra of \(\Lambda\otimes\mathbb Q\simeq\mathbb Q^g/\mathbb Q\mathbf1\), naturally for these lattice maps (take products of coordinate circles in a lattice basis). In \(\bigwedge^j\mathbb Q^g\) an invariant coefficient using two coordinates from one block vanishes by their transposition. For each choice of \(j\) distinct blocks there is one invariant sum, ordering factors by blocks. Hence the polynomial before removing the diagonal is \((1+t)^a\). Splitting off the invariant line multiplies the quotient polynomial by \(1+t\), proving (23).

Finally if all steps are active, \(d=a\) and the box injection gives
\[
       |G|\ge\prod_i(r_i+1)-1\ge 2^{a-1}(g-a+2)-1\ge (g-1)a+1 .
\]
Moving a unit from a smaller nonunit multiplicity to a larger one minimizes the product at a single large multiplicity. The last inequality is equality for \(a=1,2\). For \(a\ge3\) check \(2^a\ge a(a-1)+2\) by induction and then use \(2^{a-1}\ge a\) for the slope in \(g\). The uniform law is a dual for (1). \(\square\)

**Two families.** For steps \(1,d\) modulo \(qd+1\) with \(d\ge2\), only a sum of \(q\) copies of \(d\) and one copy of 1 returns at length \(g\). Indeed the maximum is \(gd<2(qd+1)\) and the deficit from that maximum must be \(d-1\). The rooted complex is contractible and the global polynomial is \(1+t\). For \(d=2\) this includes a tight interval.

For the \(g\) binary steps \(1,2,\ldots,2^{g-1}\) (powers of two only) modulo \(2^g-1\), carrying as in §6.1 shows that the only shortest multiset uses every step once. The global complex is a triangulated \(q\)-torus and every link a \((q-1)\)-sphere. **These graphs are prime.** All nonzero ordered step differences are distinct modulo the modulus, since positive differences are below half the modulus and their 2-adic valuation recovers the smaller exponent. Distinct rows therefore have at most one common head. A proper nonsingleton module has an outside successor by strength, hence at most \(g\) vertices by indegree and at least \(g-1\) internal outgoing arcs per vertex by the intersection bound. This is impossible in an oriented graph on at most \(g\) vertices. Yet every arc has a common successor at double its step. Thus the sphere links coexist with complete failure of even a good adjacent pair.

### 9.2. Noncommuting generators active at girth

Suppose a finite group of order \(n\) is generated by \(d\) elements \(s_i\) of order \(g\) and admits a homomorphism to \((\mathbb Z_g)^d\) sending them to the coordinate vectors. Use right multiplication by these generators. The image counts the letters of a positive word modulo \(g\), so the only shortest identity words are \(s_i^g\). Every arc is active. Two distinct cyclic subgroups here intersect trivially, as is seen in the image. Thus each rooted complex is \(d\) disjoint \((g-2)\)-simplices. Globally the simplices on cosets of these subgroups meet only at vertices. The complex is connected by generation, and
\[
             \beta_1(K)=1+n(d-1)-nd/g,\qquad \beta_j(K)=0\quad(j\ge2).
\]
Indeed there are \(nd/g\) simplices, and identifying their marked vertices reduces the Euler characteristic by \(n(d-1)\) without changing higher homology. The order bound \(n\ge g^d\ge 1+qd\) also gives the uniform weighted dual.

For every \(g=q+1\) take the Heisenberg group of upper unitriangular three-by-three matrices over \(\mathbb Z_g\), generated by \(I+E_{12}\) and \(I+E_{23}\). Their commutator supplies \(I+E_{13}\), and projection to the two first superdiagonal entries has the required property. The rooted Betti vector begins with 2 and has no higher terms. Globally \(\beta_1=g^3-2g^2+1\). This example requires no primality of the modulus.

### 9.3. Cartesian and lexicographic products

For a Cartesian product of \(q\)-free graphs, a \(g\)-return advances in exactly one coordinate. Each nonconstant coordinate projection needs at least \(g\) moves. At a root the first complex is therefore the **disjoint union** of the active factor complexes. Ordinary Betti numbers add, including degree zero. Globally the factor copies are glued at vertices. More explicitly, write \(K_\nu\) for all nonempty factor copies at fixed remaining coordinates and \(m_v\) for the number containing \(v\). In degrees \(j\ge2\) the global Betti numbers add. In degree one one must add to \(\sum_\nu\beta_1(K_\nu)\) the quantity
\[
 \sum_{v:m_v>0}(m_v-1)-\sum_\nu\beta_0(K_\nu)+\beta_0(K).
\]
Indeed chains in positive degrees are a direct sum and identifying the repeated vertices gives this Euler correction. As a nonabelian Cayley example take the Cartesian product of either preceding circulant with the Cayley graph of \(F\times\mathbb Z_m\), \(F\) any finite nonabelian group, with steps \(F\times\{1\}\) and \(m>g\). It is strong. At \(g\) the rooted answer is unchanged and there are \(m|F|\) disjoint copies globally.

For a lexicographic substitution \(D[H_v]\) with \(q\)-free base and fibers, a \(g\)-return is wholly internal or wholly external, by counting moves after projection. At a point over \(x\) the two rooted pieces are disjoint. The internal one is the fiber answer. The external one replaces each vertex \(v\) of the base link \(L_x=\mathcal R_x(g)\) by \(h_v=|H_v|\) independent copies. Here is a formula without any shellability assumption. For nonempty \(L_x\) its expanded complex \(L_x'\) satisfies
\[
 \widetilde\beta_j(L_x')=
 \sum_{\sigma\in L_x}\left(\prod_{v\in\sigma}(h_v-1)\right)
          \widetilde\beta_{j-|\sigma|}(\operatorname{lk}_{L_x}\sigma).
                                                                        \tag{24}
\]
Include the empty face, and give the link of a facet one reduced generator in degree \(-1\). To prove (24), split each color space into a preferred mass-one vector and its augmentation kernel. In the augmented simplicial differential a kernel factor cannot be deleted. Group terms by the fixed set \(\sigma\) of such factors and place them first in the orientation. The remaining complex is exactly the shifted augmented link. This proves the formula over any field. For the binary examples every link in the sphere is a sphere, so the expanded external homology is concentrated at the top with rank \(\sum_{\sigma}\prod_{v\in\sigma}(h_v-1)\). This also gives heterogeneous, generally nontransitive examples.

## 10. Stronger CH tests from return homology

This section concerns ordinary CH, except for the facet test (22) above. Assume \(d\ge2\). Define \(P_r(s)\) for integers \(r\ge1\) by zero for \(s<r\), and otherwise by
\[
 P_r(s)=a^{r-b}(a+1)^b,\qquad s=ar+b,\quad 0\le b<r.
\]
This is the largest product of \(r\) nonnegative integers of sum at most \(s\) when feasible, by balancing pairs. Write \(\Phi_r(B)=\min\{s\ge0:P_r(s)\ge B\}\), so \(\Phi_r(0)=0\). Use \(K_x=\mathcal R_x(g)\), and let \(c_x=\beta_0(K_x)\), zero for an empty complex. Write \(b_{x,j}\) for the top Betti numbers of its connected components, \(b_x=\sum_j b_{x,j}\).

### 10.1. Component costs and all roots

**Theorem 10.1.** Define
\[
             L_x=q c_x+\sum_{j=1}^{c_x}\Phi_q(b_{x,j}).
\]
Let \(U\) denote the number of unordered distinct pairs with \(\delta(x,y)+\delta(y,x)>g\), allowing infinity. The following inequalities are necessary for \(n\le qd\):
\[
 \begin{aligned}
 L_x &\le qd-1 \quad(\text{all }x),\\
 \sum_x L_x+2U &\le n(qd-1),\\
 g b_{\rm cyc}\le\sum_x b_x
      &\le\sum_{x:c_x>0}P_q(qd-1-qc_x-u_x),
 \end{aligned}                                                       \tag{25}
\]
where \(u_x\) is the number of the indicated missing partners of \(x\). In the middle inequality any certified subset of the missing pairs suffices, for instance those first appearing at given later levels. Violating any bound proves \(n\ge qd+1\).

**Proof.** A component contains every rank because every face extends to a facet. If it has \(l_i\) vertices of rank \(i\), its top cycles inject into the top cycles of the join of these ranks, of dimension \(\prod_i(l_i-1)\). Indeed there are no higher boundaries, and summing coefficients along each axis gives the join cycle equations. Thus the component uses at least \(q+\Phi_q(b_{x,j})\) vertices. A pair lies on a common \(g\)-cycle exactly when the two distances sum to \(g\). Consequently
\[
                L_x\le f_0(K_x)=n-1-u_x .
\]
Sum, using \(\sum_xu_x=2U\). For the final inequality, the sum of the component products is at most the product of the summed excesses in each rank by expansion. Their total excess is \(n-1-u_x-qc_x\). Apply balancing and (20). \(\square\)

The bounds can be used with incomplete information. In particular just knowing \(c_x\) and \(b_x\) gives the sufficient test \(b_x>P_q(qd-1-qc_x)\) at an active root. For one component this is exactly Pillar 1's \((d-2)(d-1)^{q-1}\). With all vertex counts known, the pair identity itself recovers \(n-1\) per root. The content of (25) is the lower cost from homology and partial incidence information, not a claim that summing copies of a maximum improves it automatically.

**Sharp gain at equality.** On \(C_g[C_g]\), \(d=g+1,\ n=g^2=qd+1\). Every root has an internal simplex and the join of \(q\) discrete sets of size \(g\). Thus \(c_x=2\), \(b_x=(g-1)^q\), and \(L_x=2q+q(g-1)=qd\). Both the rooted and summed tests certify the sharp bound. The old threshold \((g-1)g^{q-1}\) misses every root. Moreover \(K\) is the join of the \(g\) blocks with an extra simplex on each block attached along its discrete vertices. Hence \(b_{\rm cyc}=(g-1)^g\), \(\beta_1(K)=g(g-1)\) and all other positive Betti numbers below the top vanish. This follows from the relative sequence of the attached simplices since the join is connected and has no \(H_1\). In particular the same family displays both (22) and a strict improvement of the rooted test.

### 10.2. The last rank consumes outdegree

The component correction uses no adjacency information outside each link. A further loss is forced even for connected links. Put \(l=|V_q(x)|\) at an active root and \(r=q-1\). Under \(n\le qd\) define
\[
 D_q(d,l)=\sum_{i=2}^{l}
      P_r\!\left(\min\{q(d-1)-l,\ r(d-1)-1-\lfloor i/2\rfloor\}\right).
                                                                        \tag{26}
\]
**Theorem 10.2.** Under \(n\le qd\) one has \(b_x\le D_q(d,l)\). In particular, uniformly for \(d\ge3\),
\[
 \boxed{\qquad b_x\ \ge\ (d-2)(d-1)^{q-1}
                           \quad\Longrightarrow\quad n\ge qd+1 .\qquad} \tag{27}
\]
The weak comparison is intentional. A global test replaces the upper sum in (25) by the sum of the smaller of its term and (26) at each active root. If only \(d,q\) are desired one may maximize (26) over \(1\le l\le qd-q\).

**Proof.** Slice a top cycle array by fixing its last vertex \(v\in V_q(x)\). Each slice has sum zero in every remaining coordinate. Let \(A_i(v)\subset V_i(x)\) be the compatible ancestors for \(i<q\), and \(t_v=|V_q(x)\setminus(\{v\}\cup O(v))|\). No ancestor can be an out-neighbor of \(v\), since the segment to \(v\) and that arc would close in at most \(q\) steps. The \(t_v\) further omissions are disjoint from the ancestors, so
\[
          \sum_{i<q}|A_i(v)|\le n-1-d-t_v,\qquad
          \sum_{i<q}|A_i(v)|\le n-1-l.
\]
The slice lies in a tensor product of \(r\) augmentation kernels. Subtracting \(r\) from these two budgets and balancing bounds its dimension by \(P_r(\min\{q(d-1)-l,r(d-1)-1-t_v\})\). The sum of all last slices is zero, so we can omit any one. Sort \(t_1\le\cdots\le t_l\) and omit the first. Among the first \(i\) vertices at least \(\binom i2\) ordered adjacencies are missing by orientation, hence \(t_i\ge\lceil(i-1)/2\rceil=\lfloor i/2\rfloor\). This proves (26).

For \(l\le d-1\) the bound is at most \((d-2)^2(d-1)^{q-2}\), strictly below the old threshold. For \(l=d\) all retained slices have lost at least one more unit compared with \(P_r(r(d-1)-1)\), again giving strictness. For \(l\ge d+1\) even the full product of all rank excesses is strictly smaller than the old maximum. Its positive maximizers at budget \(q(d-1)-1\) have entries \(d-2,d-1,\ldots,d-1\) in some order, whereas \(l-1\ge d\). This proves (27). When \(d=2\) the old threshold is zero and only the strict test is retained. \(\square\)

**An all-root separation even with connected links.** Take a directed \(g\)-cycle of classes, two of size \(d-1\) and the rest of size \(d\), with \(d\ge g+2\). Use complete forward joins. Within each class immediately preceding a small class insert a directed cycle spanning that class. The minimum outdegree is \(d\), and no added cycle has length at most \(g\). A mixed return needs more than \(g\) steps. Every rooted complex is a connected join of the other classes. At roots in a small class the top Betti number equals the threshold in (27), and at all others it is smaller. Thus (27) proves CH where the strict test fails everywhere. This family has slack, whereas the component improvement above already works at equality.

## 11. What is resolved, and what remains

The two exact alternatives (3) and (4) answer different questions. A comparison cycle produces an unsigned sum of bypasses, whereas a homologically trivial positive circulation may require cancellations between bypasses or additional diamond cells. The strong prime examples of §§3–4 realize these distinctions. At the other end, the example in §6.3 fails even the unanchored fractional condition (8), despite possessing an explicit weighted dual. Neither primality nor randomization alone solves the problem.

A least-order strict weighted counterexample at fixed \(q\), if one exists, is strong and prime by [Pillar 1, §10.1](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md#101-what-a-counterexample-would-have-to-do). Indeed a terminal component inherits strict failure against its own total, and a module and the quotient on representatives compose their weighted certificates by taking fiber totals first. On such a counterexample (4) must hold. If there are \(g\)-cycles, (22) must fail for every facet mixture. Separating the convex hull of the column-excess vectors in (22) from the nonpositive orthant then supplies **one** nonnegative price vector \(w\) with
\[
             \sum_{y\notin C}w_y(qt_C(y)-g)>0
                     \quad\text{for every }g\text{-cycle }C.
\]
In fact any law strictly failing all rows has this property by summation on each cycle. It is still unknown here how to use the signed filling in (4) to rule out such a strict row failure. The homological bounds (25)–(27) use ordinary minimum degree. They cannot be applied to a nonuniform law merely by replacing cardinalities with masses. When the first permitted level is empty, those bounds give no contradiction.

**Why retain the ball hypothesis at equality?** The first paragraph of Theorem 5.2 gives an all-\(q\) inverse test without it. On a \(d\)-in/out-regular graph of order \(qd+1>1\), (8) is equivalent to invertibility and \(A^{-1}\le J/d\) entrywise. Necessity follows there with \(w=\mathbf1\), and \(T=J/d-A^{-1}\) proves sufficiency. Integrality is a separate restriction, as in Pillar 3, Corollary 8. Already the binary family at the endpoint \(q=2\) rules out a universal interval conclusion from this fractional test. Its seven-vertex member has \(AA^\top=2I+J\) since the six nonzero differences are all distinct. Thus \(T=(J-A^\top)/2\) has row sum two and \(TA=J-I\), but every adjacent pair of rows intersects, excluding the tight interval. This example also has the torus and sphere topology of §9.1.

Two focused questions remain open here. For \(q>2\), which noninterval equality graphs, if any, pass the real inverse test? Can the position of the bypass fillings bound lifetimes of global cyclic classes at intermediate levels beyond the rooted contractions and stable calculation (21)? Neither is assumed in the proofs.

## 12. Exact verification record

Run from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg6_first_return_cohomology_and_positive_cocycles_allq/verify_astra_datg6.py
```

The verifier is standalone Python using only the standard library. It uses integer counts, cleared rational denominators and sparse integer elimination with gcd reduction for ranks over \(\mathbb Q\). In particular there is no numerical tolerance or floating rank decision. It enforces a 560,000,000-byte address-space cap on Linux and checks peak resident size against 600,000,000 bytes.

For the persistence computation, bases come from directed distances. Rotations carry their actual signs, and a negative stabilizer kills its orbit. In each computed degree the incoming differential is included and consecutive boundary products are checked. If \(a\le L\) and \(P\) projects onto rows born after \(a\), the image rank used is
\[
 \dim C_p(a)-\operatorname{rank}\partial_p(a)
 -\operatorname{rank}\partial_{p+1}(L)+\operatorname{rank}(P\partial_{p+1}(L)).
\]
Indeed the difference of the last two ranks before applying its minus sign is the dimension of the later boundary space inside the earlier chain group. This intersection already lies in the earlier cycle space. Computing only the Betti numbers of the two levels would miss the map.

| Finite check | Scope |
|---|---|
| Positive cones and primes | 16 oriented obstruction witnesses and 8 strong prime separations. Direct signed or unsigned column sums recover the rim. Pair closure checks primality. |
| Contacts | All 1,176 strong admissible attachments to a fixed labelled six-cycle with two additional vertices, normalizing the exterior edge to \(y\to z\) when present. There are 1,056 integral phase lifts with shortcut and diamond checks and 120 explicit two-gap fillings. |
| Choices and weighted duals | 8 examples separating local sinks, successor maps and rooted windows, 15 tight intervals, 4 examples decoupling slots, 4 time-dependent product walks checked by factored convolutions and 5 strong prime marker graphs with opposing packing and weighted witnesses. |
| Persistence | 5 independent cycle blowups covering 10 positive rooted levels, their cyclic joins, 3 tight intervals, a component merger, two partial top-rank deaths, signed stabilizers and the stable cyclic groups and maps through degree five on a directed triangle. |
| Cayley and product topology | 9 rooted and global multiset examples, a prime 63-vertex sphere link, Heisenberg groups and Cartesian squares at cycle lengths 3 and 6, and all roots of a heterogeneous inflation of the seven-vertex binary graph. |
| CH inequalities | 160 integer optimizations of (26) and 356 rooted incidence calculations across the two separating families. Larger joins use their verified complete rank incidences. Small ones are also checked by direct boundary ranks. |

The finite families exercise identities and counterexamples. The minimum-order statements, the unbounded parameter families, the full barcode, stabilization and the equality theorem depend on the proofs. In particular the large difference-basis existence construction of §6.2 is proved by induction and is not materialized.

The recorded Linux run exited **0** with **zero warnings** and a peak resident size of **32,356 KiB**. The artifact directory contained no Python bytecode or cache directory.


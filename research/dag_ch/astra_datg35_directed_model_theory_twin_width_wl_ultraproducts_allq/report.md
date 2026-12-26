# Directed width, logical equivalence and the weighted girth game

**DATG · Pillar 35 · All integer cutoffs \(q\ge2\)**

## Abstract

The forward interval on \(qd+1\) vertices has directed twin-width \(\min(2,q-1)\) for every \(d\ge1\). Its substitution calculus leads to two different conclusions. Tight graphs occur already at very small width. Yet any induced-minimal weighted counterexample must reduce, after fewer than \(q\) contractions of a specified kind, to a strong digraph of minimum semidegree two. This proves weighted Caccetta–Häggkvist for several width classes, including orientations of partial 2-trees.

There is a distinction between identifying a graph and recovering the value of its game. Directed color refinement recovers the exact rational value. Pair refinement identifies every homogeneous interval tower. Among strong prime tight graphs the number of variables needed for identification is unbounded. Even on strong primes of bounded linear clique-width at fixed cutoff, no monadic second-order sentence with vertex sets recognizes equality. We also give a conditional characterization for the inequality itself. At each cutoff, its definability even with edge sets is equivalent to its universal truth.

The last two sections separate internal strict failure, failure with a standard margin, and failure after taking a Loeb essential infimum. They give a uniform finite density criterion and an explicit bound on the margin of any induced-minimal failure. **Unrestricted CH remains open in this paper.**

## 1. Conventions and inputs

Graphs are finite, nonempty, simple and loopless unless a different universe is specified. Write \(O(x),I(x)\) for the open out- and in-neighborhoods. With tail rows \(A_{xy}=[x\to y]\), put
\[
 M_D=I+qA_D,\qquad
 v_q(D)=\max_{w\in\Delta(V)}\min_x(M_Dw)_x
       =\min_{p\in\Delta(V)}\max_y(M_D^\top p)_y.                 \tag{1}
\]
Here \(\Delta\) is the probability simplex. The second equality is finite minimax. Both optima admit rational representatives. We call \(v_q=1\) **tight**, \(v_q<1\) **slack**. A *positive tight law* also has full support. The distinction matters in §§5–7. For in- and outdegree constantly \(d\) the two uniform strategies give \(v_q=(1+qd)/n\).

Write \(\mathcal Q_q\) for the finite graphs with no positive closed walk of length at most \(q\), equivalently with directed girth \(>q\). They are oriented. The literal bound is \(1+q\delta^+\le n\). The weighted bound is \(v_q\le1\). All statements fix an arbitrary cutoff throughout. Universal statements quantify over **all** graphs at that cutoff.

We use the following prior results with their indicated hypotheses.

* [Pillar 11, Theorems 3–6 and §4.2](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) gives the fixed-cutoff equivalences, including the repository's soft `WeightedAllQCH`, and the continuum identity \(\alpha_q=\sup_D\delta^+(D)/|D|=\sup_D v_q(D)/q\). The binary maximizer and minimal profile factor there are denoted \(U_0,U^\#\). Here we work directly with (1).
* [Pillar 15, Theorem 1 and (2)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) gives girth preservation and the exact diagonal game. In \(X=B[H_i]\) each nonempty block carries \(H_i\), and every base arc gives a complete directed join. Then
\[
 g(X)=\min(g(B),\min_i g(H_i)),\qquad
 v_q(X)=\Phi_B((v_q(H_i))_i),\quad
 \Phi_B(t)=v(\operatorname{diag}t+qA_B).                         \tag{2}
\]
The function is monotone and 1-Lipschitz in sup norm. We use the strict-to-literal interval substitution of that paper, §1, without repeating its proof.
* [Pillar 4, Lemma 13](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md#82-an-induced-obstruction-with-two-antichains) gives strength, positive optimal equalizers and both open-neighborhood antichains in every **induced-minimal** failure. The stronger joint conclusions of [Pillar 15, Theorem 5](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md#3-one-prime-obstruction-with-the-quantifiers-fixed) use global order minimization followed by arc minimization. We keep these operations separate.
* [Pillar 20, Theorem 9 and Corollaries 9.1–9.2](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md#61-the-lifting-theorem) supplies a different sufficient class, including acyclic universal directed covers or prefix cancellation. We do not assume either of these properties of low-width graphs. [Pillar 18, Theorem 7.2](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md#74-why-a-positive-expansion-threshold-would-solve-weighted-ch) gives a fixed expansion threshold reduction. Below the quantifiers for width are different.

Two elementary observations will be useful. The determinant of \(M_D\) is \(1\bmod q\). Thus when both optimal laws are positive, complementary slackness and invertibility make both unique. Also for a probability \(w\),
\[
 w^\top M_D w\le \sum_i w_i^2+\tfrac q2(1-\sum_i w_i^2).
                                                                    \tag{3}
\]
Consequently a strict failure requires \(q>2\), so in every failure a directed triangle is forbidden. No separate low-cutoff search is needed.

## 2. Width under substitution

Use the directed binary-relation convention of [Bonnet, Kim, Thomassé and Watrigant](https://arxiv.org/abs/2004.14789). In a partition two distinct parts are red neighbors if the ordered pair of arc bits is nonconstant across their rectangle. A contraction merges two parts. The maximum red degree along a sequence from singletons to one part is its width. Minimize to obtain \(\operatorname{tww}\). No self-contact contributes. Directed clique-width \(\operatorname{dcw}\) uses labeled singletons, disjoint union, relabeling and complete oriented joins between distinct labels. Linear expressions add one vertex at a time.

### Theorem 1. Exact interval and substitution formulas

Let \(I(n,d)\) have steps \(1,\ldots,d\) modulo \(n\), and write \(L_d=I(qd+1,d)\). For \(d\ge1\),
\[
 \operatorname{tww}(L_d)=\min(2,q-1),\qquad
 \operatorname{dtw}(L_d)=d,\qquad
 \operatorname{lcw}_{\rm dir}(L_d)\le 2q+2.                       \tag{4}
\]
For arbitrary nonempty factors and \(f=\operatorname{tww},\operatorname{dcw}\),
\[
             f(B[H_i])=\max\bigl(f(B),\max_i f(H_i)\bigr).        \tag{5}
\]
Directed treewidth has the exact composition rule below. For a directed cycle of length at least three with arbitrary acyclic children it is the **minimum child order**, even when all child treewidths are zero.

**Proof of the contraction statements.** Both parameters in (5) are induced-hereditary. Restrict each partition, suppressing repetitions, or delete irrelevant leaves of an expression. Representatives induce \(B\). Conversely contract internally first, since no such contraction makes a cross rectangle red. In a clique expression replace a leaf by an expression for its child ending with every label changed to the leaf label. Labels can be reused in separate subexpressions. This proves (5).

A first merge of \(x,y\) sees all outside vertices distinguishing them. For a nonadjacent pair the distinct equal-size outgoing intervals have differences in both directions. For \(x\to y\) equal degrees force an outside head of \(y\) missed by \(x\), and an outside predecessor of \(x\) missing \(y\). Coincidence forces a triangle. This proves the lower bound since \(qd<n\) excludes positive closed walks through length \(q\) by summing steps.

Partition the cyclic order at \(0,d,\ldots,(q-1)d\), with last sector of length \(d+1\). Grow a prefix in each sector, starting at size one. For \(k=1,\ldots,d-1\), extend each prefix to size \(k+1\) in decreasing sector order. Finally extend the last prefix to size \(d+1\). All unabsorbed vertices are singletons. Throughout,
\[
                 m_0\le\cdots\le m_{q-1}\le m_0+1.
\]
For a prefix \([a,a+m-1]\), every outside distinguisher lies in
\[
             [a+d+1,a+d+m-1]\ \cup\ [a-d,a-d+m-2]                \tag{6}
\]
modulo \(n\), with reversed intervals empty before reduction. Indeed compare consecutive rows and columns, dropping the two endpoints of each comparison. The forward interval has offsets \(1,\ldots,m-1\) in the next sector, or \(0,\ldots,m-2\) across the wrap. The backward interval has offsets \(0,\ldots,m-2\) in the previous sector, or \(1,\ldots,m-1\) across the wrap. Thus both lie in the respective prefixes. A nonconstant rectangle varies in at least one coordinate with the other fixed. Red contacts are therefore only between neighboring prefixes. At the end merge consecutive sectors, keeping a cyclic partition into whole-sector runs. Nonneighboring runs are anticomplete because an intervening sector has length at least \(d\) on each side. The number of distinct neighbors is at most \(\min(2,q-1)\).

For the linear expression put 0 aside and arrange \(1,\ldots,qd\) as \(q\) rows of length \(d\), vertex \(id+j\) in column \(1\le j\le d\). Within a row the order is transitive. From a row to the next, target column must be at most source column, strictly smaller on wrapping from the last to the first. Test the two cyclic directions separately. Vertex 0 sends to the first row and receives from the last. Add a column at a time, one label per old row and one per new row, joining according to these comparisons before merging corresponding labels. One extra label for 0 suffices. This description also works when the two neighboring rows coincide. \(\square\)

### The directed treewidth rule

Use a rooted out-tree \(T\), a partition into nonempty bags \(W_t\), and a guard \(S_e\) for each tree edge. The union \(U_e\) below the edge is disjoint from \(S_e\) and **normal** in \(D-S_e\), meaning that a walk between its vertices cannot leave it. Minimize
\[
       \max_t |W_t\cup\bigcup_{e\ni t} S_e|-1
\]
as in [Johnson, Robertson, Seymour and Thomas](https://thomas.math.gatech.edu/PAP/dirtree.pdf). With the same nonempty bags the rule below also works for the walk-hitting convention allowing guards inside the subtree, by dropping disjointness and replacing the protected set by \(U_e\setminus S_e\).

For each common tree \(T\) of at most \(\sum |H_i|\) nodes, tabulate separately in each child all bag assignments (empty local bags allowed) and local guards satisfying local disjointness and normality. Retain the bag nonemptiness bits, the above local node costs **before** subtracting one, and the following five bits at each edge. In the live graph \(R_i=H_i-S_{ie}\) write \(U_i\) for the local protected set.

| Bit | Meaning |
|---|---|
| live | \(R_i\ne\varnothing\) |
| occupied | \(U_i\ne\varnothing\) |
| outside | \(R_i\setminus U_i\ne\varnothing\) |
| exit | an arc from \(U_i\) to its live complement |
| entry | an arc from that complement to \(U_i\) |

Choose one record per child. Require every node covered by some bag. In the live induced base at each edge let \(F,P\) be respectively the indices reachable **by positive walks** from occupied indices and those reaching occupied indices by positive walks. Reject exactly when
\[
   (\mathrm{outside}\cap F\cap P)\ \cup\
   (\mathrm{exit}\cap P)\ \cup\ (\mathrm{entry}\cap F)
      \ne\varnothing .                                             \tag{7}
\]
Then \(\operatorname{dtw}(X)+1\) is the minimum, over trees and accepted choices, of the largest nodewise sum of child costs.

Indeed a walk confined to one block is handled locally. Compress every other walk into a positive base walk. An outside visit is in a strict interior run, follows a first exit in the initial run, or precedes a last entry in the final run. These give (7). Conversely concatenate the indicated positive walks and choose an outside vertex at the middle, or use the indicated internal arc at an endpoint. Complete joins realize all choices, even if the base walk repeats an index. Thus the tests are necessary and sufficient. Disjointness of the blocks adds the costs. Restriction and union of the assignments prove both inequalities in the formula. This is a finite composition algorithm, with no efficiency claim.

A useful lower bound follows if deletion of fewer than \(a\) vertices always leaves a strong graph and \(|V|>a\). In a decomposition of width \(<a\) all guards have size at most \(a\). If a guard has size \(a\), the nonempty child bag, disjoint from it, exceeds the node budget. Thus every guard has size \(<a\). All live vertices lie on one side of each tree edge by normality and strength. Orient the edge toward that side. At a sink node the bag and incident guards cover the graph, a contradiction. Conversely a feedback vertex set of size \(a\ge1\) gives width at most \(a\) by taking that root bag and singleton leaves guarded by it. In \(L_d\) fewer than \(d\) deletions preserve a cyclic tour and deleting \(d\) consecutive vertices leaves a DAG. In the cycle substitution fewer than the minimum child order leave all blocks live and the graph strong, while deleting a smallest block leaves a DAG. This proves the remaining claims of Theorem 1. In particular even the base and child widths together do not determine the answer.

For the Kelly and DAG conventions described in §3 the same two families have both widths exactly \(a+1\), where \(a=d\) for the interval and \(a=\min_i |H_i|\) for the cycle of acyclic blocks. Indeed the minimum outdegree is at least \(a\), so the first elimination costs at least \(a\), and against \(a\) cops a robber can stay or move one step to a vertex clear of the announced set. For the upper bound keep the feedback set. Eliminate sinks of the remaining DAG successively, creating shortcuts only into the feedback set, then eliminate that set. In the visible game hold the feedback set and use one more cop on the current robber vertex. Every escape moves strictly forward in the remaining DAG, so no vacated vertex is revisited and no new reachable region opens.


## 3. What width can certify

### Theorem 2. An induced obstruction and its short paths

Weighted CH holds on \(\mathcal Q_q\) if **any one** of the following bounds holds.

| Parameter | Sufficient bound |
|---|---|
| Directed twin-width | \(1\) |
| Maximum of the two directional binary cut ranks on a subcubic decomposition | \(1\) |
| Kelly-width or DAG-width, with one unit for a nonempty DAG | \(2\) |
| Directed treewidth | \(1\) |
| Treewidth of the underlying graph | \(2\) |
| Maximum degree of the underlying graph | \(3\) |

These classes may also be used as nodes in any finite substitution tree, with arbitrary arc deletions at the end. In particular the conclusion includes series-parallel orientations and oriented cographs. There is no uniform strict gap on the listed classes taken together, even for strong graphs of underlying treewidth two.

**Proof.** Pass to an induced-minimal failure \(H\). By §1 it is strong, has incomparable open neighborhoods in each direction, and has no triangle. For nonadjacent \(x,y\), outgoing incomparability forces two outside distinguishers. For \(x\to y\), outgoing and incoming incomparability give the two witnesses in the first-merge argument of §2. They are distinct. This rules out twin-width one, more generally any hereditary class in which each nonsingleton admits a pair with at most one outside distinguisher.

Mark \(u\to v\) when \(d^+(u)=1\). This is equivalent to \(d^-(v)=1\), since any other predecessor would have an outgoing superset, and dually for another successor. Let \(m\) be the number of marks. **At most \(q\) rows can have pairwise disjoint open out-neighborhoods.** Otherwise averaging any \(q+1\) such rows gives every column at most \((1+q)/(q+1)\), a dual certificate. A cycle alone has value \((q+1)/|H|\le1\). Therefore some row is unmarked, and its exits avoid every marked head. We have proved
\[
                              m\le q-1.                            \tag{8}
\]

The marked components are paths, allowing isolated vertices. A marked cycle would already be the whole strong graph. All entrances are at a path's first vertex, all exits at its last. There is no additional internal arc, since it would close a cycle of length at most \(m+1\). Contract the paths to obtain a loopless strong digraph \(K\) with both degrees at least two everywhere. No parallel arcs arise, by uniqueness of the ports. Write \(\ell_i\) for the number of marks in path \(i\). A cycle \(C\) of \(K\) lifts to length
\[
                       |C|+\sum_{i\in C}\ell_i.                    \tag{9}
\]
In fact \(m+b\le q\) whenever \(b\) rows of \(K\) have disjoint outgoing sets, by using the last vertices and all marked rows. The analogous incoming bound follows by summing the corresponding column scores of the positive row equalizer from §1. Thus \(q+1\) disjoint incoming sets would give a sum strictly greater than \(q+1\) and at most \(1+q\).

Here are the width consequences.

1. In the [Hunter–Kreutzer elimination characterization](https://www.cs.ox.ac.uk/people/stephan.kreutzer/Publications/07-tcs-kelly.pdf), Kelly-width is one plus the minimum possible maximum current outdegree at elimination. Removing \(u\) joins each predecessor to every distinct successor. Restricting an order to an induced subgraph cannot increase this maximum, since all shortcuts lift to walks with previously removed interiors. In \(H\) an elimination of outdegree at most one can only shorten a marked path. Its successor has no other entrance. No loop or duplicate can arise, and the same description with shorter paths holds. The process stops at \(K\).
2. In the [visible robber game for DAG-width](https://www.lsv.fr/~dwb/dagwidth.pdf) the robber may follow a path avoiding stationary cops, ending outside the new cop set. Two cops cannot catch a robber at the last vertex of a cop-free path block. Initially one exists since \(|K|\ge3\). Stay if the block remains clear. Otherwise at most one new cop is outside that block, so some successor block is clear. Move to its first vertex and traverse it. This strategy in \(H\) works in the ambient graph, even without a monotonicity restriction on the cops.
3. For directed treewidth use [Wiederrecht, Claim in the proof of Theorem 4.4 and Lemma 4.5](https://arxiv.org/pdf/1910.01826#page=16). A butterfly contraction identifies the ends of an arc that is the only exit of its tail or only entrance of its head. Each marked-path contraction is of this kind. The strong graph \(K\) has at least three vertices and no butterfly-contractible arc, so every vertex is butterfly dominating in the cited Claim. Thus \(K\) contains a bicycle or \(A_4\) as a butterfly minor. The ambient graph contains the same minor. Lemma 4.5 gives a haven of order three in it. This means a choice \(h(S)\) of a strong component after each deletion of at most two vertices, nested by reverse inclusion as \(S\) grows. In a width-one decomposition orient each tree edge toward the side containing \(h(S_e)\), which lies on one side by normality. At a sink \(t\) let \(Z\) be the bag and all incident guards together. Then \(h(Z)\) must lie on the sink side of every incident edge by nesting, hence inside the very bag it avoids. This contradiction uses no general monotonicity claim for butterfly contractions.
4. A digon in \(K\) needs **all** \(q-1\) marks on its two vertices, by (8)–(9). If any digon exists choose one fixed vertex with positive \(\ell_i\). Every digon contains it. A vertex of underlying degree two needs digons with both neighbors, so at most this one vertex can have degree at most two. With no digons all underlying degrees are at least four. But the underlying graph of \(K\) is a minor of the original one. Treewidth at most two survives deletion and contraction by deleting or identifying names in bags. Every such graph of order at least three has at least two vertices of degree at most two. Remove bags contained in neighboring bags, then take private vertices of two leaf bags, or use the single bag. This is a contradiction.
5. At maximum underlying degree three, a singleton path would already have two incoming and two outgoing arcs in \(H\). Thus every \(\ell_i\ge1\). Put \(r=|K|\). Some cycle has length \(c\le\lceil r/2\rceil\), by the degree-two girth bound. For clarity, a digon gives it directly, and otherwise the [pointwise degree-two theorem](../../../LeanCH/DATG/ParabolicAndPKER.lean#L2277) would give at least \(2\lceil r/2\rceil\) distinct other vertices from a root if there were no such cycle. Its lift has length at most \(c+m-(r-c)\le m+1\le q\), again impossible.

6. For the rank statement, take a tree with the vertices as leaves and internal degree three. At each edge cut \(X,Y\) require both \(A[X,Y]\) and \(A[Y,X]\) to have rank at most one over \(\mathbb F_2\). This is hereditary by pruning leaves and suppressing degree-two nodes. Consider two leaves at the same internal node, called a cherry. In a strong graph with both antichains, such a pair cannot be nonadjacent. The two nonzero outgoing rows toward the complement would be identical. If the only internal arc is \(u\to v\), the exterior row of \(v\) is nonzero. That of \(u\) must vanish, since equality would give \(O(v)\subseteq O(u)\). Thus the arc is marked.

   Contract any such one-way cherry, making its common tree node a leaf. All surviving cuts keep both bounds. The new row is the old row of \(v\) restricted to the outside, and the new column is that of \(u\). Each retained rectangle is obtained by deletion. Both antichains persist too. For outgoing sets we discard \(u\)'s row and rename \(u\) to the new vertex, since no other row used \(v\). For incoming sets discard \(v\)'s column and rename \(v\), since no other column used \(u\). These steps just shorten the original marked paths, so the current graph has at least \(|K|\ge3\) vertices and remains strong. Each current vertex represents a disjoint path of the original graph.

   If no one-way cherry remains, every cherry is a digon. A digon lifts to a cycle of length two plus the number of contractions in its two paths. Thus all \(q-1\) available marks have been contracted, and the two paths contain all of them. With four or more leaves a cubic tree has two disjoint cherries (use the ends of a longest leaf path), which is impossible since \(q-1>0\). With three leaves all three pairs are cherries, and no common path belongs to all three. This also contradicts the mark count. In particular this proves the bound for linear layouts with both directional ranks at most one, by using a caterpillar tree.

Equation (2) and entrywise monotonicity prove closure as stated. The cycle \(C_{q+1}\) attains equality. For twin-width alone there is additional rigidity when \(q>2\). A shortest directed cycle would be induced and have twin-width two by (4) applied with step bound one and cutoff its length minus one. Thus twin-width at most one then forces acyclicity. \(\square\)

**A further consequence for modular width.** If every prime quotient has at most \(q+2\) vertices, weighted CH holds. First suppose a graph of order at most \(q+2\) fails. In a strong induced-minimal failure inside it, a shortest cycle has length at least \(q+1\) and no chord (a chord shortens it). There is at most one exterior vertex. With none, the graph is a cycle, which is impossible. Write the cycle as \(c_0,\ldots,c_{g-1}\) and the exterior vertex as \(z\). If \(c_i\to z\) and \(z\to c_j\), the complementary cycle path has length at least \(g-2\), so \(j-i\bmod g\) is 1 or 2. With \(j\) fixed there are at most two possible \(i\). Moreover each \(c_i\to z\) gives a branching row and forces an additional predecessor of \(c_{i+1}\) by the marked-arc equivalence. Thus \(z\to c_{i+1}\). Two distinct such \(i\)'s would require both their positive cyclic differences plus one to belong to \(\{1,2\}\), impossible for \(g\ge3\). So there is just one entrance to \(z\), contradicting branching of its tail. This proves the order bound. Apply (2) recursively, splitting modules, independent unions and ordered sums as in Pillar 15, §1.1.

### Theorem 3. Fixed bounds and growing bounds

Let \(f(n)\to\infty\), with no rate assumption. The first two universal restrictions below are each equivalent to unrestricted weighted CH at the same cutoff. The third compares two restricted assertions.

* Weighted CH on all sufficiently large strong graphs on which twin-width, directed linear clique-width, both directional cut ranks along some linear layout, underlying treewidth, directed treewidth, Kelly-width and DAG-width are simultaneously at most \(f(n)\).
* Literal CH on all sufficiently large strong graphs with twin-width and directed clique-width both at most \(f(n)\).
* For every fixed \(t\ge\min(2,q-1)\), literal CH on all graphs of twin-width at most \(t\) is equivalent to weighted CH on that same class. The corresponding fixed directed clique-width result holds at \(t\ge2q+2\).

**Proof.** For the first assertion take a fixed strong induced-minimal failure \(H\) and \(u\to y\) in it. Add any number of independent vertices \(z\), with only \(u\to z\) entering each, and \(z\) sending to \(\{y\}\cup O_H(y)\). Replace each excursion by \(u\to y\) or \(u\to y\to v\). Thus the graph stays free and strong. Extend a strict law by zero. The new scores are at least the old score at \(y\). Keep \(H\) in a central bag with one leaf per new vertex, taking the entire old set as guard. This bounds both treewidths by \(|H|\). Eliminate the new vertices first for Kelly-width, or hold \(H\) and use one further cop for the visible robber. A linear expression keeps each old name and one new label, and (5) applied to the independent block bounds twin-width. Both cut ranks over \(\mathbb F_2\) are bounded by the number of labels since same-label vertices in a prefix agree toward all later vertices in both directions. All bounds are independent of the number added.

This also gives a bounded-expansion family for fixed \(H\), using expansion of the underlying undirected graph. Even after taking any minor, at most \(|H|\) disjoint branch sets meet the old vertices, and all the remaining branch sets are pairwise nonadjacent. Average degree is therefore bounded by \(2|H|\) at every shallow-minor depth. So a theorem valid for every bounded-expansion class, even just eventually on strong members of each class, would give unrestricted weighted CH. This argument fixes no universal expansion function.

For literal failure apply the interval substitution of Pillar 15, §1, with scale tending to infinity, starting from a positive integral strict witness on \(H\). Strength persists because the base is strong and nontrivial. Equations (4)–(5) bound both widths independently of scale and prove the stated fixed-width implications as well. Unit weights give the converses. \(\square\)

**Why this leaves a fixed-constant question.** A width bound depending on the original failure is not an absolute bound. No induced embedding reduction like the one in [Pillar 18, §7.4](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md#74-why-a-positive-expansion-threshold-would-solve-weighted-ch) can put *arbitrary* inputs into fixed twin- or clique-width. Here is a direct obstruction even among strong regular examples.

Take \(q+1\) cyclic layers, each indexed by the nonzero binary vectors of dimension \(k\ge2\), with consecutive arcs \(x\to y\) iff \(x\cdot y=1\) over \(\mathbb F_2\). The graph is free and strong. Any prescribed pair has a two-step link across two consecutive transitions by solving the two consistent equations, and lengths can be extended to reach any layer. It is regular of degree \(2^{k-1}\). A same-layer pair has \(2^{k-1}\) differences on each side, in distinct layers. Different-layer pairs have disjoint outgoing sets and disjoint incoming sets. For a pair of adjacent layers, after excluding the two endpoints the two other layers may coincide, but their union contributes at least \(2^{k-1}\), and the two endpoint layers contribute at least \(2^k-2\). For nonconsecutive layers the outgoing differences alone give \(2^k\). Thus the first-merge floor is exactly \(2^k\).

At any cut with both sides at least a third of the order, some layer has at least a third of its vertices on the left and the next has at least a third on the right. Otherwise starting with a left-heavy layer propagates strictly more than two thirds left all around. Both index sets span dimension at least \(k-1\) (a subspace of dimension \(k-2\) is too small). Their pairing matrix has rank at least \(k-2\) by the dimension formula. Every subcubic rank decomposition has such a cut, by moving toward a side of size \(>2n/3\) until no such move exists and using a largest incident side. The binary union tree of a clique expression gives the same cut, where equal labels imply identical exterior rows. This proves unbounded directed cut rank and clique-width. The underlying class also fails bounded expansion already at depth zero, by unbounded average degree. §4 strengthens the induced-embedding obstruction to value-preserving surjections.


## 4. Homomorphisms, duality and cores

Write \(D\to H\) for existence of an arc-preserving vertex map. A core has only automorphisms as endomorphisms. A smallest endomorphic image of a finite graph is a core and a retract. Indeed a suitable positive power of the map is idempotent on its eventual image, and any further collapse would contradict minimality. Two homomorphically equivalent finite cores are isomorphic by composing maps.

### Theorem 4. The exact image bound and the cores of interval substitutions

For \(f:D\to H\) put \(S=f(V)\), \(k_i=|f^{-1}(i)|\) for \(i\in S\), and \(K=H[S]\). Then
\[
       v_q(D)\le \Phi_K((1/k_i)_i)\le v_q(K).                    \tag{10}
\]
The first bound is attained for every prescribed fiber size vector. It is the exact criterion for **all** maps with that image and those sizes to force \(v_q(D)\le v_q(H)\), namely \(\Phi_K((1/k_i))\le v_q(H)\). Without size constraints the criterion is \(v_q(K)\le v_q(H)\). Every surjection satisfies monotonicity. If \(K\) has positive optimal laws on both sides, equality \(v_q(D)=v_q(K)\) requires \(D\cong K\) via \(f\), with a positive gap to all other possibilities for fixed \(K\).

If the map is locally onto on exits relative to \(K\), then
\[
 v\big((I+qA_K)\operatorname{diag}(1/k_i)\big)\le v_q(D).
                                                                    \tag{11}
\]
A two-sided \(s\)-sheeted cover has exactly \(v_q(D)=v_q(K)/s\).

Finally,
\[
       \operatorname{core}(L_d[H_i])
          \ \cong\ L_d[\operatorname{core}(H_i)]\qquad(d\ge1).      \tag{12}
\]
In particular \(L_d\) and all its iterated substitutions with core factors are cores.

**Proof of the bounds.** A fiber is independent. Push the column law to masses \(a_i\). The smallest score in fiber \(i\) is at most \(a_i/k_i+q(A_Ka)_i\), by using a lightest vertex. Dually lift any row law \(b_i\) uniformly. Column loads above \(j\) are at most \(b_j/k_j+q(A_K^\top b)_j\). Complete independent blow-ups attain (10) by (2) and lie in \(\mathcal Q_q\) whenever \(K\) does. This proves the universal criteria, including necessity. For (11) lift \(a_i\) uniformly and use at least one exit into every required fiber. Under a cover both uniform lifts divide the old scores and loads exactly by \(s\), since every base arc lifts to a matching. With unequal sheet numbers on disconnected components the same argument gives the matrix in (11) exactly, as sheet numbers agree along each arc.

Let \(v=v_q(K)\), and suppose both laws \(w,p\) on \(K\) are positive. Any maximizing law attaining \(v\) after the diagonal is decreased would be optimal for \(K\), hence be \(w\). Pairing with \(p\) makes every proper decrease strictly costly. The same reasoning applies to deletion of any arc. If a fiber has size at least two, bound its diagonal by \(1/2\), leaving all other diagonals at one. Otherwise a nonisomorphism misses an arc. The largest value of this finite list of single changes is strictly below \(v\). This proves the gap, including an explicit way to compute it. The regular layer examples of §3 therefore cannot even be approximated arbitrarily closely, target by target, by surjections of uniformly bounded width.

These criteria concern a specified family of maps, not a necessary condition on a single domain. For an individual map an exact test at \(c=v_q(H)\) is feasibility of the following fiber constraints. Choose row masses \(b_i\) and nonnegative allocations \(p_{ix}\) summing to \(b_i\) in each fiber, \(\sum b_i=1\). For every \(y\) above \(j\) require
\[
             p_{jy}+q\sum_{i\to j}\sum_{x\in f^{-1}(i),\ x\to y}p_{ix}\le c .
\]
This is the dual of (1). Missing joins can change its answer at fixed sizes.

**Both directions fail without surjectivity.** In particular a locally injective map can increase or decrease value. Embed \(C_{q+1}\) by multiples of \(d>1\) in \(I((q+1)d,d)\). The target has value \((1+qd)/((q+1)d)<1\). The reverse inequality is strict for any nontrivial connected covering cycle over \(C_{q+1}\). Taking independent blow-ups also gives homomorphic equivalence with unequal values, even on strong graphs. Thus the value does not descend to the homomorphism preorder modulo equivalence.

The cycle \(C_l\), \(l>q\), is a core of value \((q+1)/l\), since a homomorphism must follow successors. Even the previous failure of increasing monotonicity occurs between strong cores. Join \(C_{q+1}\) and \(C_{q+2}\) at one vertex \(o\). Every simple cycle is a petal. A closed walk of either petal length must be that petal, because two returns cost at least \(2(q+1)\). An endomorphism fixes the intersection and then every vertex. Average the rows of the longer petal except \(o\). These \(q+1\) rows have disjoint exits. Equality would force an optimal law onto columns of load one, in particular off \(o\). The last row before \(o\) would then need mass one on itself, leaving another row of the full graph with score zero. Hence this rigid core is slack and contains the tight cycle.

**Proof of (12).** First \(L_d\) has directed diameter \(q\), as a displacement \(h\) takes \(\lceil h/d\rceil\) forward steps for \(1\le h\le qd\). No endomorphism can identify two vertices, since this closes a short walk. Its automorphisms are rotations. On an arc of step \(s\) the number of common successors is \(d-s\), so the unit-step cycle is intrinsic.

For an endomorphism of \(X=L_d[H_i]\), restrict to one representative of each source block and project the images to base indices. The resulting map can collapse arcs, but otherwise preserves them. On a cycle of length \(q+1\) either all arcs collapse or none does, by compressing the projected walk. Use the cycles with one step 1 followed by \(q\) steps \(d\). If any step-\(d\) arc collapses, consecutive such arcs propagate collapse all around since \(\gcd(d,qd+1)=1\). If any unit arc collapses, so does a step-\(d\) arc. Every other step \(s\) occurs on a \((q+1)\)-cycle with a step-\(d\) arc, using steps \(s,d+1-s,d,\ldots,d\) with \(q-1\) final steps. Thus the projection is constant or an automorphism. This includes \(d=1\).

Transversals differing at one choice agree elsewhere under projection. A constant and a permutation cannot so agree, and two such permutations coincide. All transversals therefore give the same projection. A constant projection would send \(X\) into one child. A power would retract onto a nonempty subset of that child. A vertex of a predecessor block sees the entire subset, hence would send an arc to its own image fixed by the retraction, producing a loop. This is impossible. Every endomorphism thus permutes blocks by a rotation with internal homomorphisms above it. In an idempotent the rotation is trivial and the internal maps are retractions. Apply the internal core retractions independently. Any endomorphism of the resulting graph has a power preserving every block and thus bijective on every child. This proves (12). \(\square\)

### Relative preservation and the obstruction basis

In the loopless universe \(\mathcal Q_q=\operatorname{Forb}_{\to}(C_2,\ldots,C_q)\). Its irredundant cycle list is exactly
\[
                          \lfloor q/2\rfloor<l\le q .
\]
Indeed \(C_a\to C_b\) iff \(b\mid a\). Every smaller length has a multiple in the indicated range and these maximal lengths are incomparable. In the unrestricted relational universe include loops in the bad property, already detected by any cycle. There is no finite right dual, even a finite family of targets, since all transitive tournaments are free and maps out of a tournament into a loopless target are injective.

For a sentence \(\varphi\) preserved by homomorphisms **within** \(\mathcal Q_q\), form \(\varphi\vee\mathrm{Bad}_q\), where badness is the existential-positive finite disjunction of forbidden closed walks. This is homomorphism-preserved on all finite relational structures. The [finite homomorphism preservation theorem of Rossman](https://users.cs.duke.edu/~br148/hpt-jacm.pdf) yields an existential-positive equivalent, hence the same on our class. Allow truth and falsity constants, or handle the empty structure separately by taking the extended property false there. The converse is immediate. In particular, relative FO definability of \(D\to H\) is equivalent to a finite list of homomorphic obstructions **on this class**, by applying preservation to its complement and distributing conjunction over disjunction. Each conjunction is a finite canonical diagram after equality identifications.

There are genuine tree dualities. For the transitive tournament \(T_h\), mapping to \(T_h\) is equivalent to excluding the directed path of \(h\) arcs. Label by maximum arriving walk length plus one. More generally the [Nešetřil–Tardif finite duality theorem](https://www.sciencedirect.com/science/article/pii/S0095895600919701) gives the classical relational-tree framework. The cyclic targets in the question behave differently. **No finite loopless target containing a directed cycle admits even an infinite oriented-tree obstruction basis here, or a finite basis of arbitrary digraphs.** Every oriented forest maps to the cycle by assigning heights modulo its length along the unique tree paths. For the finite-basis assertion take \(s\ge3\) at least the largest obstruction order and \(h=|H|\). There is an undirected graph of girth \(>s\) and chromatic number \(>h\). For completeness, on \(N\) vertices choose edges independently with probability \(N^{-1+1/(2s)}\). The expected number of cycles through length \(s\) is at most \(s\sqrt N\). The expected number of independent sets of size \(b=\lceil N/(2h)\rceil\) is at most \(2^N\exp(-p\binom b2)=o(1)\). Delete one vertex per short cycle from a realization with fewer than \(N/2\) cycles and no such independent set. The remaining order exceeds \(h(b-1)\). Orient in a linear order. This DAG cannot map to \(H\), but any obstruction of order at most \(s\) mapping into it maps through an oriented forest and then to \(H\), impossible by testing the basis on \(H\) itself when \(H\in\mathcal Q_q\). For a target outside the class the same contradiction follows by testing on the image forest itself. This applies in particular to \(L_d\) and \(C_{q+1}\). Their relative homomorphism problems are not FO definable.


## 5. What counting sees

Use directed 1-WL with the old color and separate incoming and outgoing color multisets. In 2-WL initialize ordered pairs by equality and both arc bits, then append the multiset over \(z\) of **paired** colors \((c(x,z),c(z,y))\). Compare histograms using common color names, with witnesses in the respective graphs. We number dimensions starting at one. On oriented inputs these conventions correspond to \(C^2,C^3\) in counting logic. We use the counting correspondence and lower bound of [Cai, Fürer and Immerman](https://people.cs.umass.edu/~immerman/pub/opt.pdf). The results about the first two refinements are proved directly.

### Theorem 5. Exact recovery and identification

1. Stable directed 1-WL determines \(v_q\) for every \(q\), even without any girth assumption. The dimension needed to recover value is one. Plain order alone fails, even on strong free graphs.
2. Every homogeneous tower \(L_{d_1}[L_{d_2}[\cdots[L_{d_s}]\cdots]]\), with the same inner graph in every slot at each level, is identified up to isomorphism by 2-WL. For \(L_d\) and \(L_t[C_{q+1}]\) of matching order the exact distinguishing dimension is two. It is one for unequal orders or for either regular model against an irregular graph.
3. On strong, prime, irregular **tight** graphs at each fixed cutoff there is no bounded identification dimension. In fact the worst case grows linearly in the order along a sequence.

**Proof of 1.** Let the stable cells have sizes \(s_i\) and let \(a_{ij}\) count exits per vertex from cell \(i\) to cell \(j\). Every vertex of \(j\) receives exactly \(s_i a_{ij}/s_j\) such arcs. For a law with cell masses \(b_j\), the mean score in cell \(i\) is
\[
                      b_i/s_i+q\sum_j a_{ij} b_j/s_j .
\]
Averaging the law inside the cells realizes these means at every vertex. Thus no optimum is lost and the exact quotient is
\[
            v_q(D)=v\big((I+q(a_{ij}))\operatorname{diag}(1/s_j)\big).
                                                                    \tag{13}
\]
Matched stable histograms determine all these data. A cycle and \(L_d\) of the same order for \(d>1\) give different values. In particular there can be **no** 2-WL-equivalent or \(C^2\)-equivalent tight/slack pair. Determination by the full stable invariant is different from definition by one sentence with fixed counting constants.

**Proof of 2.** The stable pair indicators span a matrix algebra. Each product has coefficients given by the paired witness counts, transposition permutes the colors by induction, and entrywise products are available because the indicators partition the pairs. Matched final histograms yield the same multiplication table, transpose, identity, all-ones matrix and adjacency under color correspondence. Indeed one more stable round records every structure constant. Equality of expressions built using these operations transfers, including entry tests on a finite range by entrywise interpolation. Conversely any coherent partition refining the initial arc types refines each round, by its intersection numbers. This identifies the algebra with the coherent closure. Its diagonal is one class precisely in the homogeneous case of [Pillar 17, Theorems 4 and 5.1](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md#4-quantum-symmetries-of-classical-vertices). That paper gives the strict inclusion of quantum vertex transitivity in homogeneous coherent closure and the CH implication via pinned root transport. Formula (13) uses no homogeneity.

In \(L_d\) the arc relation of maximum common-successor count \(d-1\) is the unit-step permutation \(R\). This relation is available from \(A\) and \(AA^\top\). The identities
\[
  RR^\top=R^\top R=I,\qquad
  \sum_{j=0}^{n-1}R^j=J,\qquad A=\sum_{j=1}^d R^j
\]
identify the graph in every matched model. For a tower \(B[L_e]\) put \(m=qe+1\) and let \(b\) be the degree of \(B\). The largest count inside a block is \(bm+e-1\), precisely at the internal step 1. Across a base arc there are at most \((b-1)m+e\) common successors, since the target base vertex is missed by its own row. Therefore the maximum again gives a permutation \(R\), now with cycles of length \(m\). The equations \(R^m=I\) and the zero-one property of \(F=\sum_{j<m}R^j\) force these lengths in any matched graph. The internal adjacency is \(\sum_{j=1}^e R^j\). The remaining adjacency \(E\) satisfies \(FE=EF=mE\), so is constant across whole block rectangles.

For precision, quotient calculations with \(b_{ij}\) lifted to the constant \(m\)-square rectangles use identity \(F\), ordinary product divided by \(m\), and unchanged entrywise operations and transpose. The same equations therefore transfer recursively to the quotient, giving identification by induction. Matching order in the displayed comparison means \(d=t(q+1)+1\). Both graphs are then regular with the same degrees, so 1-WL fails. Their maximum-count permutations have different cycle lengths. In fact an arc with no common successor exists in the interval and none exists in the product, giving even a three-variable FO distinction. An irregular degree sequence is detected in the first vertex refinement.

**Proof of 3.** We give the interpretation because preserving primality in this statement is essential. First note that \(L_d\) is prime, meaning it has no proper module of size at least two. For a pair \(x,x+h\) of smaller circular separation \(h\), \(2\le h\le\lfloor n/2\rfloor\), the vertex \(x+1\) distinguishes the pair. It receives from \(x\) and cannot receive from \(x+h\). Hence a nonsingleton module contains a consecutive pair. That pair forces \(x-d\), which sends to \(x\) alone of the pair. Every intermediate point between \(x-d\) and \(x\) distinguishes the endpoints by opposite directions. Iterating forces the entire interval.

Given any nonempty simple undirected graph \(G\) of order \(N\), take a fixed \(L_3\), with the subscript denoting **step bound**. Add three independent sets \(a_i,b_i,c_i\) indexed by \(V(G)\). Insert
\[
      a_i\to b_i,\qquad b_i\to c_i,\qquad
      a_i\to c_j\quad(ij\in E(G)).
\]
Only 0 sends from the interval to the new vertices, and it sends to all. Vertices of the three types send respectively to the first 4, 5 and 6 positive positions. Each excursion from 0 to a positive position compresses to at most two interval steps, no longer than the excursion. The new part is acyclic. Thus the graph is free and strong. Uniform laws supported on the interval certify value one. New rows score at least \(4q/(3q+1)>1\), new columns receive \(q/(3q+1)<1\). Both degree sequences are irregular.

A module intersecting the interval does so in a module there. The entire interval forces every new vertex by the partial incoming pattern from it. A single old vertex cannot share a module with any new vertex when all other old vertices are outside, since their old predecessor counts differ. A wholly new module lies in one type by its old exits, and the matchings distinguish every pair in that type. This proves primality. The vertices of outdegree three are exactly the old vertices other than 0. Their common external pattern recovers 0 as the unique remaining vertex receiving from them. The exits to the old set now recover all three types, and the matchings recover the input graph.

A \(C^k\) sentence on the output translates to \(C^k\) on the input for \(k\ge2\). For each variable fix its tag among the three copies and the finitely many individual old names. Atomic formulas reduce to adjacency, equality or constants. A counting quantifier of threshold \(t\) is a disjunction over allocations of \(t\) among the disjoint tags, with counts for an old name zero or one. No extra variable is needed. We detail the uncolored input to the lower bound. Use the cubic bases in [Cai–Fürer–Immerman, Lemma 6.2, Theorem 6.4 and Corollary 6.5](https://people.cs.umass.edu/~immerman/pub/opt.pdf#page=17). Dropping colors preserves counting equivalence. In this construction each gadget is a once-subdivided \(K_4\), with opposite edge midpoints paired as ports. The four original vertices encode the four even bit strings of length three by choosing one neighbor in each port pair. All internal edges lie on 6-cycles. A simple cycle crossing between gadgets at least three times costs at least nine edges, since each crossing needs at least two internal edges before the next one. Crossing just twice in a simple base uses a paired set of ports at each end, at internal distance four, hence costs at least ten. Thus the internal edges and opposite pairs are recognizable without colors. Any gadget isomorphism permutes the three pairs and flips an even number of their bits, since it preserves the even strings. The parity of the total number of twisted connections is consequently invariant, so the two uncolored graphs remain nonisomorphic.

The linear lower bound from Cai–Fürer–Immerman thus transfers at order \(3N+3q+1\). The trivial linear upper bound names every vertex. This proves the asserted worst-case order of growth. \(\square\)

## 6. Locality and the equality threshold

An \(r\)-ball is rooted and induced, with distances measured in the undirected Gaifman graph and the full directed relation retained. Its exact Hanf histogram counts every rooted isomorphism type, without truncating multiplicities. We use MSO₁ for vertex-set quantification, MSO₂ for the incidence signature with vertex and edge sets, tail and head distinguished.

We recall the finite-type argument used below. With a fixed finite relational signature and fixed rank, there are finitely many game types even with element and monadic set moves. At rank zero use atomic diagrams of the marked elements and memberships. At the next rank append the sets of preceding types obtainable by one more element or set. Induction gives the back-and-forth strategy, and induction on formulas gives sentence agreement. Disjoint union respects equal types by playing componentwise, splitting each set move. Ordered word concatenation does too, since cross order depends only on the side. Thus the types of unary words are eventually periodic under concatenation by one letter. With only element moves, lengths at least \(2^m-1\) are equivalent for \(m\) moves. Keep corresponding gaps equal or both at least \(2^j-1\) with \(j\) moves left, matching small sides exactly when splitting a gap.

We also use fixed finite copies and specified singletons with relations defined by fixed FO formulas. Sentence agreement at sufficiently large input rank implies agreement at the desired output rank. Substitute the definitions at atoms, split element quantifiers over tags, and replace each set by one set per copy plus finitely many singleton bits. For edge-set quantification this argument requires an actual finite-copy presentation of **edges** too. We give one whenever we use it.

### Theorem 6. Equality, exact histograms and two different kinds of blindness

For each \(q\) and each rank \(m\) there are equal-order strong prime free digraphs, of bounded directed linear clique-width as a function of \(q\), agreeing through MSO₁ rank \(m\) with one tight and one slack. For every \(r,m\) there are also equal-order strong prime examples of maximum underlying degree three with the same exact \(r\)-histogram and the same MSO₂ rank-\(m\) type but different values. Both of the latter values are slack. For \(r\ge3q-1\) no connected tight/slack histogram pair is possible.

**The threshold construction.** Adjoin \(z\) to \(L_d\), \(d\ge2\), with only \(0\to z\) entering it and \(z\to T\) for a nonempty \(T\subseteq\{1,\ldots,2d\}\). As in the irregular extension of [Pillar 30, §7, “Irregular extensions”](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md), excursions compress to at most two steps. This gives strength and freeness. The module argument of §5 with one extra vertex proves primality. Uniform row mass on the old interval bounds the value by one, with strict column slack at \(z\). Any column law attaining one must therefore give \(z\) zero mass. The unique maximizing law on the old interval is uniform. Conversely extending it by zero works exactly when \(q|T|\ge qd+1\). Thus
\[
                       v_q=1\quad\Longleftrightarrow\quad |T|>d.    \tag{14}
\]

In the column presentation of §2 use a word \(A^a B^b\) of length \(d=a+b\). Select the first two row entries of every \(A\)-column, none of a \(B\)-column. Then (14) means \(a>b\). The ordered word defines adjacency by the fixed row tags, order, equality and the input letter. The linear expression only needs an extra label for \(z\), joining as the new entries are created. Take \((a,b)=(s+P,s)\) and \((s,s+P)\) for \(s\) past the two unary preperiods and \(P\) a common period at the translated rank. This proves MSO₁ agreement and gives the same order. For the FO game alone take \(P=1,\ s\ge2^m\), by the gap strategy with the same copied row on each move, matching 0 and \(z\) literally. The bit test also shows that this FO obstruction is a counting comparison on two long intervals.

**Why large balls detect equality.** For a maximizing probability with scores at least one, every closed undirected radius-one ball has mass at least \(1/q\). On a geodesic, centers three apart give disjoint such balls. A geodesic of length \(3q\) is impossible. Thus in a connected graph of value at least one every radius-\((3q-1)\) ball is the entire graph. Exact histogram agreement then gives an isomorphism, since the orders agree. This argument does not assume CH.

**Different exact values at identical local statistics.** Start with the directed \(n\)-cycle and add shortcuts \(0\to2\) and \(h\to h+2\), with both cyclic gaps \(h,n-h\) at least four. The girth is \(n-2\), by displacement or by taking both shortcuts. A proper nonsingleton module has an entering and a leaving cycle edge. Maximum outdegree two forces the module to be a pair of successors \(\{a+1,a+2\}\) of one shortcut tail \(a\). The common outside head of the pair would require a shortcut at \(a+1\), impossible. The graph is strong and prime.

Write \(u=-1/q\). For these graphs the exact formula is
\[
 \frac1{v_q}=\sum_{l\in\{h,n-h\}_{\rm mult}}\ \sum_{j=1}^{l-1}
                          \frac{1-u^j}{q+1}.                      \tag{15}
\]
To check it, for each gap \([a,b]\) in \([0,n]\) put \(x_{a+1}=0\) and \(x_{a+1+j}=c_j=(1-u^j)/(q+1)\) for \(1\le j<b-a\), reducing indices modulo \(n\). On the row side put \(p_a=0\) and \(p_{b-j}=c_j\). Both totals are the right side of (15). Since \(c_0=0\) and \(c_{j-1}+qc_j=1\), all nonspecial rows score one and all columns other than the two just after shortcut tails receive one. A shortcut row exceeds or equals the next row, and the exceptional columns receive only their diagonal term, at most one. Normalize both laws. This proves (15) without a numerical optimization.

For even \(n,h\), summing the geometric series makes (15) affine in \(q^{-h}+q^{-(n-h)}\) with coefficient \(1/((q+1)(1-u))\). This sum is strictly decreasing on the integers up to \(n/2\). In particular two distinct even \(h\le n/2\) give different values. Taking \(n\) sufficiently large makes both slack, since \(c_j\ge(1-q^{-2})/(q+1)\) for all \(j\ge1\).

Here are explicit spacing conditions. Take both gaps \(>4r+6\). A root within cyclic distance \(r\) of either endpoint of a shortcut sees a neighborhood determined by its offset from that shortcut alone. Indeed before using the first shortcut it can only travel along the cycle, and a shortest path using one shortcut gains at most one unit of displacement. Reaching the second is impossible. The two offset ranges are disjoint and identical in multiplicity between the graphs. Other roots see an ordinary directed path ball. This proves exact histogram equality, including induced arcs between boundary vertices.

Mark the two tails on a linear word of length \(n\). Vertices are positions, cycle edges are a second copy indexed by their tails, shortcuts a third copy restricted to marked positions. Cyclic successor and its square are FO definable. This is an incidence presentation, so we may use unary-word periodicity even for MSO₂. At a sufficient input rank take an even multiple \(P\) of the unary period, even \(h\) sufficiently large, and \(n=2h+4P\). Compare gaps \((h,h+4P)\) and \((h+P,h+3P)\), for which the intervening unmarked run lengths differ by \(P\). This proves the last existence assertion. \(\square\)


## 7. Monadic logic and the CH predicate

For a fixed cutoff, freeness itself is universal FO, by forbidding the finitely many closed walks. A homomorphism to a fixed finite target is MSO₁ by a partition into preimages. A directed cycle can be tested in MSO₁ by a nonempty vertex set in which every vertex has a successor. For a fixed number of vertex-disjoint cycles use disjoint such sets. In MSO₂ a selected edge set with one incoming and one outgoing edge at every vertex gives a spanning directed cycle packing. Requiring an edge across every nontrivial vertex cut makes it Hamiltonian. Hamiltonicity itself is not MSO₁ on \(\mathcal Q_q\). On a directed \((q+1)\)-cycle of independent blocks it says exactly that all sizes agree, by cyclic traversal. Large pure sets of consecutive sizes agree to each fixed monadic rank by the set-splitting game (with \(j\) moves left keep each unmarked membership class equal or both at least \(2^j\), splitting small sides exactly). The full joins are definable from the block tags.

The usual algorithmic consequences apply with the right signatures. For bounded underlying treewidth add incidence vertices in leaf bags attached at bags containing both ends, retaining bounded treewidth. For bounded directed clique-width use MSO₁ on supplied expressions, as in [Courcelle, Makowsky and Rotics](https://www.fceia.unr.edu.ar/~daniel/OC/Apuntes/COURCELLE.pdf). In either setting one can compute fixed-rank types bottom-up. On a tree decomposition the named intersection is a bounded interface, and the component strategies agree there by naming its vertices and recording their set memberships. On an expression, union uses disjoint composition, and joins and relabelings use quantifier-free substitutions. Finite type tables give linear time in the supplied construction for fixed formula and width. The directed predicates merely distinguish roles. For twin-width the [FO model-checking theorem](https://arxiv.org/abs/2004.14789) takes a contraction sequence. Independently of these results (1) is always decidable by rational linear programming.

### Theorem 7. Two monadic thresholds

For each fixed \(q\ge2\) the following are equivalent on \(\mathcal Q_q\).

1. Universal weighted CH holds.
2. The property \(v_q(D)\le1\) is FO definable.
3. It is MSO₁ definable.
4. It is MSO₂ definable, even if definability is required only on strong inputs.

For equality the answer is different. MSO₁ fails at every cutoff. MSO₂ defines \(v_q=1\) precisely at the endpoint \(q=2\). The negative MSO₂ equality examples can be chosen strong and of the same order at each fixed rank.

**Proof for the inequality.** Only \(4\Rightarrow1\) needs proof. Suppose a failure \(H^+\) exists. Equation (3) implies \(q>2\). Take \(H^-\) to be two independent vertices. The operation \(J(H)=C_{q+1}[H]\) with identical children sends a value \(b\) to \((q+b)/(q+1)\) by the two uniform base strategies in (2). Iteration gives attainable values
\[
             1+\alpha (q+1)^{-i},\qquad 1-\beta(q+1)^{-j},
 \quad \alpha=v_q(H^+)-1>0,\quad\beta=1/2 .
\]
Place these graphs in two nonadjacent slots of another \(C_{q+1}\), with singleton children elsewhere. All outputs are strong and free.

Put \(M=I+qA_{C_{q+1}}\). Near the all-ones diagonal both inverse equalizers stay positive by continuity. The game there equals
\[
       [\mathbf1^\top(M+\operatorname{diag}z)^{-1}\mathbf1]^{-1}
           =1+\frac{\sum z_l}{(q+1)^2}+O_q(\|z\|_\infty^2).        \tag{16}
\]
This follows by differentiation since \(M^{-1}\mathbf1=M^{-\top}\mathbf1=\mathbf1/(q+1)\). The sign is the sign of the larger perturbation when the other is at most half as large and both are sufficiently small.

At any proposed output rank the two variable blocks have a finite input rank sufficient for composition. Indeed there are no edges between them. Each edge to a fixed vertex can be represented by a tagged copy of its variable endpoint, internal incidence is retained, and the rest is fixed. Among the positive blocks choose infinitely many indices of one input type. Take two such indices \(i<i'\) sufficiently large and far apart, and choose \(j\) with
\[
             2\alpha(q+1)^{-i'} < \beta(q+1)^{-j}
                                < \alpha(q+1)^{-i}/2 .
\]
The geometric grid permits this for a sufficiently large separation. With the same negative block the two outputs agree at the required rank but lie on opposite sides of one by (16). This contradicts 4. If CH holds, a tautology suffices. This is a conditional nondefinability result and supplies no failure.

**Proof for equality when two nonadjacent slots exist.** Use \(L_2\), the interval of order \(2q+1\), and slots 1 and 4. They are nonadjacent when \(q>2\). Let \(T_h\) now denote a tower obtained from a singleton by nesting \(h\) cycles of length \(m=q+1\), always in the last slot, with all siblings singleton. It has \(1+qh\) vertices. Its positive optimal laws give mass \(m^{-j}\) to each sibling at level \(j\) and \(m^{-h}\) to the final singleton. This follows from (2) or by multiplying the two uniform laws along the branches and checking (1). Uniqueness follows from §1.

Put \(T_h,T_k\) in the two slots, singletons elsewhere. Adjoin \(z\) as in (14), entering from 0, sending to slots 2 and 3, one marked sibling at each level of slot 1, and the final singleton of slot 4. Excursions still compress through at most two base steps. The old optimal row law gives the new column load \(q/(2q+1)<1\). Thus tightness again requires the unique old column law extended by zero. Its new row condition is
\[
          2+\sum_{j=1}^h m^{-j}+m^{-k}\ \ge\ 2+1/q
         \quad\Longleftrightarrow\quad k\le h.                    \tag{17}
\]
Treat the distinguished subsets as unary marks. By the same finite-interface argument, infinitely many heights have a common pair of input types for the two marking conventions. Swap two distinct such heights. This preserves order and rank type and reverses the test. No edge between the variable slots was used.

**Proof for equality at the endpoint.** We include the bit bound, since allowing arbitrary edge sets does not by itself permit arbitrary numerical quantification. At \(q=2\), (3) forces the positive support \(S\) of any attaining law to induce a tournament, and every support score to equal one. Conversely it suffices to find a nonempty tournament \(S\) with
\[
      x=M_S^{-1}\mathbf1>0,\qquad
              2\sum_{i\in O(v)\cap S}x_i-1\ge0\quad(v\notin S).
                                                                    \tag{18}
\]
Indeed \(x^\top M_S x=(\sum x_i)^2=\sum x_i\) forces total one. We show these tests are MSO₂.

On \(s=|S|\) tournament vertices any binary table is represented by two edge subsets, for the two readings of each ordered pair, and a diagonal vertex set. Thus one can guess a linear order and arbitrary bit tables of size \(s\times s\). Consider separately each form \(L(x)\) in (18), including individual coordinates. Its true rational value is \(N/D\) with \(D=\det M_S\ne0\), and \(|N|,|D|<2^{s^2}\) for sufficiently large \(s\), by determinant expansion and Cramer's rule. Guess signed numerator \(a\) and positive denominator \(b\) within those bit limits with the desired sign for \(a\). Require for every integer \(2\le l<2^s\) for which \(M_S\) has trivial kernel modulo \(l\) that a residue vector \(y\) satisfies
\[
                 M_S y=\mathbf1,\qquad bL(y)=a\pmod l.
\]
The kernel test is universal over residue vectors. Trivial kernel gives bijectivity on the finite module, equivalently unit determinant. The true fraction passes. Conversely \(aD-bN\) is divisible by every tested modulus. For \(B=2^s-1\), \(\operatorname{lcm}(1,\ldots,B)\ge2^B/(B+1)\). Each binomial coefficient of order \(B\) divides this lcm because each prime-power term in the factorial valuation difference is at most one, and the largest coefficient is at least the average. Discarding prime powers of primes dividing \(D\) loses a factor at most \(2^{s^3}\), as there are at most \(s^2\) such primes. The remaining lcm exceeds \(2^{2s^2+1}\) for large \(s\). Hence \(aD=bN\).

Here are the logical storage details. Use unary sets for \(s\)-bit residues and a binary table for a vector of \(s\) residues. Ordered bit comparisons use the highest differing bit. Addition uses a unary carry with successor constraints, and modular addition of reduced numbers uses one extra carry bit and at most one subtraction. Multiplication modulo \(l\) scans bits by doubling and adding, recording the \(s\) successive residues in a binary table. A matrix row sum uses an analogous table of prefix sums quantified **inside** the row test. To read an \(s^2\)-bit scalar modulo \(l\), record residues after whole rows in one table and for each row existentially check the inner bit scan from the previous boundary to the next. The initial state is zero. Each recurrence is a fixed finite formula, with sign handled by modular negation. Finitely many smaller support orders can be tabulated, enumerating their tournaments and the allowed exterior neighbor subsets. This establishes (18) in MSO₂. Together with Theorem 6 this finishes the proof. \(\square\)


## 8. Internal games and Loeb limits

Fix a nonprincipal ultrafilter \(\mathcal U\) on the positive integers. Write
\[
    V^*=\prod_{\mathcal U} V_i,\quad E^*=[E_i],\quad N=[|V_i|],
    \qquad \mu_L([S_i])=\operatorname{st}[|S_i|/|V_i|].
\]
Square brackets mean ultraproduct classes and \(\operatorname{st}\) is standard part. Take the completion of the measure on the sigma field generated by internal sets, as in [Loeb's construction](https://doi.org/10.2307/1997222). Its restriction to graph-definable sets with parameters is the normalized counting Keisler measure. For any internal probability \(w=[w_i]\) also use its own Loeb measure \(\nu_w\), defined by standard parts of \(w(S)\). This measure can be singular to \(\mu_L\). On \(V^{*j}\) use the **joint** Loeb measure coming from \(w_i^{\otimes j}\).

To transfer optimization, expand the finite structures with sorts for subsets, functions, finite lists, arithmetic, ordered scalars and finite sums. One may equivalently take the corresponding ultrapowers of the finite set constructions and the real field. A quantified subset or function in this expansion ranges over internal objects. For fixed formulas Łoś's rule follows by induction. Atomic facts hold on a \(\mathcal U\)-large set by construction, Boolean steps use the ultrafilter, and existential witnesses can be chosen coordinatewise on that set. In particular the graph reduct sees all fixed forbidden walks. The expansion also transfers finite induction on an internal index interval, extrema, restricted games, and assertions about all internal induced subgraphs. It does not give induction for external subsets of the hyperintegers.

### Theorem 8. Transfer with the diagonal retained

The following universal assertions at the chosen cutoff are equivalent.

* The finite literal and weighted bounds hold.
* In every such free ultraproduct,
\[
    1+q\delta^{+*}\le N,\qquad
    v^*=[v_q(D_i)]=\max_{w\ {\rm internal}}\min_x
                \{w_x+q w(O(x))\}\le1.                            \tag{19}
\]
  Either internal inequality alone, universally quantified, suffices.
* In every free ultraproduct with \(N\) infinite, the counting Loeb degree has essential infimum at most \(1/q\).
* For every such product and every internal law,
\[
       \operatorname*{ess\,inf}_{x\sim\nu_w}
              \big(\nu_w(\{x\})+q\nu_w(O(x))\big)\le1.             \tag{20}
\]
  This includes atom-carrying laws. For counting measure the same assertion also holds for the open degrees with any probability density relative to counting Loeb measure, using the reweighted law for the essential infimum.

The supremum of counting Loeb essential minimum degrees over the infinite products is exactly \(\alpha_q\) of Pillar 11. In the last assertion the supremum of the credited expression is \(q\alpha_q\).

**Proof.** Equation (19), including equality with the optimum, transfers by the expansion. A constant sequence gives the finite converse. If only infinite orders are allowed, the interval substitution in Pillar 15, §1, turns any strict weighted failure into arbitrarily large literal failures with **standard positive** degree excess. Explicitly for its integral witness \(a\), total \(A\), and scale \(t\), the minimum degree divided by order is at least
\[
                   \frac{t(A+1)}{qtA+|D|}\longrightarrow
                               \frac{A+1}{qA}>1/q.                 \tag{21}
\]
The universal finite equivalences used here are those of Pillar 11, Theorem 3.

For each \(x=[x_i]\), the Loeb row score in (20) is the standard part of the internal score, including the singleton. Measurability follows by taking rational level cuts. If its essential infimum exceeds \(c\), choose a standard \(\eta>0\) with score at least \(c+2\eta\) almost everywhere. The internal bad set of scores below \(c+\eta\) has infinitesimal \(w\)-mass. Delete it and normalize the surviving law. Scores on the remaining induced graph lose at most \(q\) times that mass before normalization. Hence almost all factors in the ultrafilter sense contain finite free induced graphs of value \(>c\). Taking \(c=1\) proves (20) under CH. Taking \(c=q\alpha_q\) gives the general upper bound. An infinite counting product has zero singleton masses. Conversely choose finite graphs approaching the supremum of minimum degree ratios, making orders unbounded by equal independent blow-ups, which preserve the ratios. Every point of the product has degree at least the limiting ratio after standard part. This proves both supremum assertions and the converse via (21).

For a nonnegative density \(\rho\in L^1(\mu_L)\) of integral one, approximate in \(L^1\) by normalized nonnegative internal simple densities with standard coefficients up to normalization. This is possible by internal-set approximation of each level set, which follows from the generating algebra by a monotone class argument and completion. Their measures approach \(\rho\mu_L\) in total variation, so all open row masses converge uniformly. If the latter have essential floor \(>1/q+2\eta\) for some \(\eta>0\), the approximating laws give arbitrarily small mass to rows below \(1/q+\eta\). Delete rows below the internal threshold \(1/q+\eta/2\) in one sufficiently close approximation. The same restriction argument gives a finite failure. Here every open neighborhood is internal. The row functions for \(\rho\) are measurable as uniform limits. This proves the density assertion. \(\square\)

### What survives projection to a digraphon

The joint Loeb sigma field can strictly exceed the ordinary product of the one-point fields. See [Elek–Szegedy](https://arxiv.org/abs/0810.4062) for the ultraproduct approach to limits. In the present setting Fubini for a split of the coordinates follows first for internal indicators by finite summation and standard parts (approximate bounded section masses by a fixed fine grid). Close under monotone limits, then complete, since a jointly null set has null sections almost everywhere. This works also for arbitrary internal laws. In particular
\[
   \int\prod_{j=1}^l 1_{E^*}(x_j,x_{j+1})\,d\nu_w^{(l)}=0
           \quad(2\le l\le q,\ x_{l+1}=x_1)
\]
and the internal relation excludes the walks pointwise, even on null sets.

For infinite counting order let \(W\) be the conditional expectation of the edge indicator onto the ordinary product sigma field. The restriction of the joint measure to that field is the ordinary product, by rectangle agreement. Then \(0\le W\), \(W+W^\top\le1\) almost everywhere, and its row integral is the old Loeb degree almost everywhere, by testing against every measurable set of tails. Every directed simple pattern using each unordered pair at most once retains its density. Replace one edge factor at a time. With all other variables fixed the remaining factors separate as a function of each of its two endpoints times a constant, for almost every choice by Fubini. Conditional expectation therefore gives equal integrals. Consequently \(t_l(W)=0\) for \(3\le l\le q\). The reciprocal-pair test uses the same unordered pair twice and is **not** justified by this argument. This is exactly the distinction between the relaxed and strict kernel classes of [Pillar 11, §§1–3](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md).

To place \(W\) on a standard base, approximate it in product \(L^1\) by rectangle sums. The countably many one-point sets involved give a map to binary sequences under which a version of \(W\) factors, by taking an almost everywhere convergent subsequence. Add an independent uniform coordinate to the image law if needed to remove atoms. Pillar 11, Lemma 2 gives the degree-preserving phase lift. Its extremal theorems then allow the separate choice of \(U_0,U^\#\). They do not identify a given ultraproduct with either maximizer. A profile quotient retains measurable edge information but need not retain the expanded internal sorts, named rare vertices or a finite induction order.

For example add one isolated vertex to each \(L_d\) as \(d\to\infty\). The resulting Loeb essential degree floor stays \(1/q\), while the internal minimum is zero. Likewise a common cut limit cannot detect the FO sentence asserting an isolated vertex. Even without isolated vertices \(\operatorname{st}((N-1)/N)=1\) forgets the literal unit correction. The expansions, standard parts and almost-everywhere statements in Theorem 8 are three distinct operations.

## 9. Minimality, saturation and finite witnesses

### Theorem 9. Margins and local density

Let \(D\) be induced-minimal for \(v_q>1\), of order \(n\). Put \(\varepsilon=v_q(D)-1\). For every optimal column law \(w\),
\[
                 0<\varepsilon\le(q-1)\min_x w_x
                              \le (q-1)/n.                        \tag{22}
\]
The same inequality holds for the optimal row law. Every internally induced-minimal failure of infinite order therefore has standard value **one**. An internally globally minimum-order failure, if any, has standard finite order.

For any countable list of internal finite-test conditions and any bounded definable rooted frequency, the optimal asymptotic lower bound equals the minimum Loeb frequency over infinite products satisfying all tests, as made precise below. In contrast, a standard positive excess in Loeb outdegree forces a **positive proportion of bounded-size literal witnesses**, with the explicit estimate (24).

**Proof of the margin.** Remove \(x\) and keep the restricted weights unnormalized. At some remaining row the restricted score is at most \(1-w_x\). Its original score is at least \(1+\varepsilon\) and the loss is at most \(qw_x\), proving (22). For the row law use that reversal gives an induced-minimal failure in this particular situation. The positive equalizers of Pillar 4 give the same value on reversal. If a proper induced reversal failed, a smallest induced failure therein would also have positive equalizers and hence reverse back to a proper original failure. The same argument transfers internally. In particular infinite induced-minimal examples, if they exist, have infinitesimal excess even though their strict internal witnesses have full support. Equality after standard part supplies no contradiction.

If a free internal product fails, some finite factor fails, and there is a least ordinary order \(n_0\) of a failure. The fixed graph of that order is an internal competitor in the global minimization. By transfer nothing smaller qualifies. With subsequent arc minimization the full structural conclusions of Pillar 15, Theorem 5 apply, including primality, the two degree irregularities and the inverse inequalities. It would be incorrect to impose global minimization on an unbounded sequence and infer an infinite globally minimal object.

For literal induced minimality write \(d=\delta^+\). Deletion of one vertex gives \(n-1\ge1+q(d-1)\), so
\[
             qd-q+2\le n\le qd .
\]
For each deleted vertex \(x\) a surviving row must drop from \(d\) to \(d-1\), else the smaller graph still fails. Thus the minimum-degree vertices collectively send to every vertex. One can also retain exactly \(d\) exits per vertex to get an internally outregular literal failure, retaining all proper induced literal bounds by arc deletion. This operation need not preserve a given weighted equalizer. These are internal statements about all vertices and subsets. They extend to the ultraproduct in the indicated expansion, whereas a graph reduct need only retain each fixed FO consequence. In particular internal strength can use paths of nonstandard length.

**Sharp compactness statement.** Let \(\mathcal F_j\) be decreasing families of marked finite free structures specified by the first \(j\) tests. Tests may be FO in the expansion, including induced minimality, integer inequalities and internal rational certificates. Require arbitrarily large models after each finite list. For a fixed definable vertex predicate \(P\), possibly with marked parameters, set
\[
 b_j=\inf_{\substack{D\in\mathcal F_j\\ |D|\ge j}}
                 |P(D)|/|D|,\qquad
 \boxed{\ \lim_j b_j=\min_{\mathcal D^*}\mu_L(P)\ }.               \tag{23}
\]
The minimum ranges over infinite-order products meeting every test. In particular this applies to FO properties of a fixed-radius ball by relativizing the quantifiers to bounded undirected distance. It also works with an internal probability in place of counting and with any fixed rational linear combination of frequencies.

Each such product has frequency at least \(b_j\) after taking standard parts, for each standard \(j\). Conversely choose a model of order at least \(j\) in \(\mathcal F_j\) within \(1/j\) of its infimum. Its product attains the increasing limit. Thus strictly positive measure in **every** such product gives a common positive rational lower bound already at one finite stage. Conversely a lower bound \(c\) in every product gives all bounds \(c-\eta\) eventually for \(\eta>0\), without necessarily giving \(c\) finitely. For example nonisolated vertices on a growing directed cycle with one isolated vertex have limiting frequency one and never frequency one. If a finite stage has bounded orders there is no infinite product of the required kind.

The underlying countable saturation principle also works inside a fixed product. For a countable family of internal conditions on a tuple with parameters, suppose every finite initial part is realized. At factor \(i\) realize the largest feasible initial segment of length at most \(i\), using any tuple for length zero. For each standard \(j\), feasibility through \(j\) holds on a large set by transfer. The chosen tuple therefore realizes every condition in the product. In particular if countably many definable local predicates cover every internal vertex, finitely many already cover it, so one of those \(k\) predicates has frequency at least \(1/k\). The same finite subcover works eventually along the ultrafilter. This last pointwise hypothesis cannot be replaced by a conull cover for the pointwise conclusion.

**A quantitative witness bound.** Take a finite probability \(w\) and let \(\xi\) be the mass of vertices whose open out-mass is below \(1/q+\gamma\), with \(\gamma>0\). Draw \(s\ge2\) independent vertices with replacement and put an arc on the sampled indices whenever their labels form an arc. If \(a=(s-1)\gamma-1/q>0\), then
\[
 \Pr\{\delta^+_{\rm sample}>s/q\}\ \ge\
             1-s\xi-s\exp\!\left(-2a^2/(s-1)\right).               \tag{24}
\]
Indeed conditional on each good tail the count of exits among the other \(s-1\) trials is binomial with mean at least \(s/q+a\). For a Bernoulli variable the log moment generating function of its centered version has value and derivative zero at zero and second derivative at most \(1/4\), the variance under exponential tilting. Hence the log transform is at most \(t^2/8\). Exponential Markov with \(t=4a/(s-1)\) for the negative deviation gives the error term. Sum the tail bounds and bad-tail probabilities. Projection to the original graph excludes every forbidden closed walk, including for repeated samples.

If the Loeb essential open degree is \(>1/q+\gamma\), the internal bad mass is infinitesimal. Choose a standard \(s\) with \(a>0\) and \(s\exp(-2a^2/(s-1))<1/2\). The joint Loeb probability of a size-\(s\) witness is greater than \(1/2\). For the uniform counting law with \(N\) infinite, collisions have probability zero, so these are induced literal witnesses. The rooted predicate that a vertex lies in a radius-\((s-1)\) ball containing a connected induced literal witness of order at most \(s\) has positive counting density as well. Every successful distinct sample has a weak component of this kind (in fact every component qualifies), so its first vertex satisfies the predicate. In particular a sequence minimal for literal failure cannot have this standard degree excess. For atomic sampling the index graph instead gives a bounded independent blow-up, or a weighted witness on its distinct labels.

Finally, for a credited Loeb violation in (20) the deletion argument first yields a finite weighted failure, and (21) then supplies a product with a standard counting-degree excess. One must make this change of model before applying (24) if the self-mass is significant. \(\square\)


## 10. Scope and exact verification

The width implications of Theorem 2 are sufficient conditions. Theorem 3 does not settle any arbitrary prescribed larger twin-width or clique-width bound, and the gap following (10) concerns exact or sufficiently close value preservation for a fixed target. A transformation preserving only the sign of \(v_q-1\) could have different behavior. The rank convention in Theorem 2 is the maximum of two binary ranks. The argument does not identify all conventions for directed rank-width.

The logical distinctions are summarized below. The graph is unweighted in the signature. The weights are optimized internally in (1).

| Information | What it determines |
|---|---|
| Stable directed vertex refinement | Exact \(v_q\), including on irregular graphs |
| Stable pair refinement | Isomorphism type of homogeneous interval towers |
| Fixed FO or MSO₁ rank | Insufficient even for equality on strong primes |
| Exact fixed-radius histograms | Insufficient for the value, sufficient for recognizing equality on connected inputs once \(r\ge3q-1\) |
| One MSO₂ sentence for the inequality | Exists exactly if the universal inequality is true |
| Infinite counting Loeb limit | Recovers the universal extremal degree, can lose the finite minimum and the unit correction |

The irregular prime lower bound allows zero coordinates in an optimal law. It does not classify the positive-equalizer prime case. The compactness formula (23) gives a uniform bound from positivity in every relevant limit. It does not supply that positivity for an arbitrary proposed local property.

### Reproduction

From the project root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/verify_astra_datg35.py
```

The [standalone verifier](verify_astra_datg35.py) uses only the Python standard library. In the game calculation it maximizes \(\sum p_i\) subject to \(p\ge0,\ M^\top p\le\mathbf1\) by rational simplex with Bland pivot choices. The optimum is \(1/v_q\). The slack-column prices and the basic variables give the two laws after normalization. The checker separately evaluates every primal and dual inequality on the adjacency lists, including when explicit laws replace simplex. Wall time and Linux peak RSS are checked in integer units.

| Finite check | Coverage |
|---|---|
| Interval contractions | 30 sequences with every rectangle recomputed at every merge and all possible first merges tested. Five widths one and 25 widths two |
| Substitution | 11 complete traces with induced lower bounds, 29,403 guard assignments compared with direct normality |
| Maps and cores | 704 endomorphisms across eight heterogeneous substitutions, all idempotent ranks, eight covers, six slack cycles, six rigid bouquets and six extensions |
| Width and optimization | 115 elimination-class games, 12 rank-one decomposition certificates with games, 12 regular binary layer examples |
| Logic | Five matched-order interval/tower comparisons at both dimensions and ten relabeling controls. Thirty single probes, 15 two-slot probes and five prime encodings |
| Locality | Four pairs of exact rooted-ball histograms at radii one through four and 12 strict comparisons of rational values |

For the histogram the root is fixed and every permutation within each distance shell is tried. The least resulting adjacency encoding is a complete rooted invariant. For color refinement the paired graphs share a dictionary, and every witness count is taken inside the relevant graph. The finite checks do not establish the unbounded-rank, transfer or saturation theorems. Those are paper proofs.

The recorded run exited 0 with warnings treated as errors, no warnings and no `__pycache__` in the deliverable directory. It took 8,807 ms internally and reported 40,276 KiB peak RSS. No Lean verification of this chapter is claimed.


# A recursive theorem at minimum indegree one below the threshold

Fix $r>0$. In a nonempty finite 3-free digraph suppose every outdegree is at least $r$ and every indegree is at least $r-1$. Call a vertex tied if both bounds are equalities.

**Theorem.** The order is at least $3r+1$ whenever the induced graph on the tied vertices has the following recursive description.

* At a leaf, all incoming neighborhoods within the leaf are acyclic, or all outgoing neighborhoods within the leaf are tournaments. Different leaves may use different alternatives.
* At a split, partition the current set into $3d+1$ nonempty classes for any $d\ge1$. Join each class completely to the next $d$ classes in cyclic order, with no other crossing arcs. Describe each class recursively.

There is no depth bound. No condition on the placement of the remaining vertices or their arcs is part of the recursive description. [TiedNested.lean](DirectCH/TiedNested.lean) proves `order_of_nested` and the literal ceiling theorem `literal_CH3_of_nested_ties`. A single leaf recovers [the earlier result](TiedNeighborhoods.md). For example, the substitution of directed four-cycles into a directed four-cycle passes the recursive test. The outgoing neighborhoods in that graph contain nonadjacent pairs and the incoming neighborhoods contain a cycle.

## From positive prices to all the other vertices

Assume a counterexample. The [expanding probability](ExpandingProbability.md) $p$ has support $S$ inside the tied set and satisfies $p(I_t)=p(Z_t)$ for every vertex $t$, where $I_t,O_t,Z_t$ are its predecessors, successors and other distinct vertices. We use three consequences already proved in [TiedNeighborhoods.lean](DirectCH/TiedNeighborhoods.lean) and [TiedParents.lean](DirectCH/TiedParents.lean).

1. If $s\in S$ is nonadjacent to $t$, some $j\in S$ has $s\to j\to t$.
2. Two nonadjacent parents of any vertex have a common parent. Otherwise the two closed incoming neighborhoods and the head's closed outgoing neighborhood are disjoint and total at least $3r+1$.
3. A vertex $t$ cannot point to $s\in S$ and all the active successors of $s$. Every predecessor of $t$ would then point to $s$, giving too many predecessors there.

Start with an interval quotient on $S$. Use labels modulo $3d+1$. For any class $a$, its $d$ preceding classes have at least the mass of its $d$ nonadjacent classes. Indeed, inside the class weighted Seymour on the reverse orientation gives a member whose internal predecessor mass is at most its internal nonneighbor mass. Subtract these internal terms from the equality at that member.

For a vertex $t$ outside $S$, let $J_t$ be the labels of its active parents. They cannot all point to any one label $b$. If they did, each active member $u$ of $b$ and every active successor of $u$ would have to receive an arc from $t$ by the first property and triangle exclusion. This would contradict the third property.

## Two gaps cannot both be used

Suppose $t$ points to active vertices in two nonadjacent classes $a,b$. The two forward intervals of $d$ labels are unavailable to $J_t$ by triangle exclusion. [TiedGaps.lean](DirectCH/TiedGaps.lean) splits the remaining labels into two gaps ending at $a,b$. Within either gap the labels form a transitive tournament. Labels in different gaps are nonadjacent. All labels in the first gap point to $a+1$ and all in the second to $b+1$, so both gaps must be occupied by $J_t$.

Choose the first occupied labels $x,y$ of the two gaps. Their predecessor intervals are disjoint, and their vertices are all nonneighbors of $t$. A member of one of those intervals points to an active parent of $t$ and its label is absent from $J_t$. The classes nonadjacent to $x$ and those nonadjacent to $y$ are also disjoint. Together they contain every active parent of $t$ and at least one additional active vertex, a chosen successor of $t$. The class mass comparison would therefore give $p(Z_t)>p(I_t)$. This rules out the pair of successors.

By the common-parent property, the labels of the active parents of any head form a tournament. For an exterior head $t$, take its final label $b$. Then $J_t\subseteq[b-d,b]$ in cyclic order. It contains both endpoints, since omitting the first would put every label in the incoming interval of $b+1$. Assign $t$ to $b$. Every active vertex in the next $d$ classes receives an arc from $t$ by the two-step property. The two endpoints then rule out any crossing arc other than a forward interval arc. This proves the full projection in [TiedLift.lean](DirectCH/TiedLift.lean).

[TiedSpread.lean](DirectCH/TiedSpread.lean) also allows a prescribed set containing $S$, such as the tied vertices. A class without positive mass satisfies the class comparison by using any of its members. The mass of the predecessor interval at $a-d$ is at most that at $a$. Applying this shift three times advances by one, so all interval masses are equal. The mass left after removing the three intervals is constant and positive in every class. The two endpoints force the projection to retain the prescribed labels even on zero-price vertices.

## Descent

Write $L_a$ for the number of vertices in the next $d$ classes of the full projection. Inside class $a$ the outdegree is at least $r-L_a$ and the indegree at least $r-1-L_{a+2d}$. Applying weighted Seymour at unit prices in the class gives
$$
 |V_a|\ge 3r-2L_a-L_{a+2d}.
$$
But $|V_a|+L_a+L_{a+d}+L_{a+2d}\le3r$, so $L_{a+d}\le L_a$. At a minimum $L_a=L_{a+d}=L_{a+2d}$. Thus $s=r-L_a>0$, $|V_a|\le3s$ and the internal degrees meet the two bounds for $s$. Every vertex tied inside this class was tied in the parent graph, since even completing all permitted joins leaves no room to exceed a parent bound. [TiedPartition.lean](DirectCH/TiedPartition.lean) proves this step even for incomplete joins.

The class is a smaller counterexample and the corresponding subtree still covers its tied vertices. At a leaf the existing theorem gives the contradiction. In particular, in a least near-regular failure **even an interval quotient just on the positive support is impossible**. No proof that every such support admits a quotient is assumed here.

## What a general failure would give

[TiedPrime.lean](DirectCH/TiedPrime.lean) and [TiedQuotient.lean](DirectCH/TiedQuotient.lean) remove any requirement that the positive support itself be prime. `exceptional_of_near_regular` proves that a failure under the two degree bounds forces a finite graph $Q$ with all the following properties.

* $Q$ is strongly connected, 3-free and prime. Every ordered nonedge has a two-step path and every arc lies on a directed square.
* There is a strictly positive probability $w$ on all its vertices. At each $i$ one has $w(I_i)=w(Z_i)$, and $w(U)\le w(I(U)\setminus U)$ holds simultaneously for every $U\subseteq I_i$.
* $Q$ is not isomorphic to any $C_{3d+1}(1,\ldots,d)$ with $d\ge1$.

Indeed take a smallest quotient of the positive vertices with at least two classes and complete joins. A proper module would permit another contraction. Give each class its total probability. The expansion inequality on the quotient follows by applying expansion upstairs to all vertices of the chosen classes. In particular the incoming mass of a class is at most the nonneighbor mass. Reversed weighted Seymour inside the class gives a member whose internal incoming mass is at most its internal nonneighbor mass. The equality at that member gives the reverse inequality on exterior masses. Thus the quotient has exact balance even when the class sizes and the internal graphs vary.

The nonedge path property descends from active two-step paths. If $a\to b$ and all exits of $b$ were also exits of $a$, a representative of $a$ would cover a representative of $b$ and all of its active children. Hence there is an exit $b\to k$ with $k$ nonadjacent to $a$, and the two-step return to $a$ completes a square. A cyclic labelling of the quotient permits the preceding projection and descent. The theorem follows by strong induction.

The open classification question is whether such a noninterval prime graph exists. `literal_CH3_near_regular_of_prime_classification` gives the literal CH implication if there is none. Finding such a graph would refute the classification proposed here and would leave the original degree problem open.

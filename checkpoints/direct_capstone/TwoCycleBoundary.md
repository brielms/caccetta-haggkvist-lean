# Two shortest cycles at order $2q+2$

For $q\ge3$, [`frac_at_two_cycles`](DirectCH/DisjointClosure.lean) applies to any $q$-free digraph on $2q+2$ vertices satisfying at least one of the following conditions.

* Every vertex has outdegree at least two.
* Every vertex has indegree at least two.
* There are two disjoint directed cycles of length $q+1$.

The conclusion is $0\le\texttt{mSubMatForm}\ A\ q\ x$ for every matrix in the fractional box and every simplex vector. The graph need not be maximal. The [previous order bound](BoundaryChains.md) makes this a first failure if the inequality fails. [`maximal_core_extending`](DirectCH/CycleExterior.lean) keeps every original arc while passing to a maximal critical obstruction.

## Counting a disjoint pair

Two such cycles cover all the vertices. Incomparability of both types of neighborhoods now gives all the [local switches](CycleContacts.md). The cycles contribute $2q+2$ internal arcs. Each direction contributes at most $q+2$ additional arcs. The critical balances require at least $4q+5$ arcs in total, or $4q+6$ if there are no singleton rows. Thus at least one direction must attain $q+2$.

For $q\ge5$, [CycleEquality](DirectCH/CycleEquality.lean) and [CrossRigidity](DirectCH/CrossRigidity.lean) analyze the equality row after rotating both cycles. The incoming constraints also apply to the reversed pair. The two directions together contribute at most $2q+3$, with equality only if every row has a contact. Then every vertex has outdegree at least two, raising the required total to $4q+6$ and contradicting the upper bound $4q+5$. See [`no_disjoint_large`](DirectCH/CyclePair.lean).

For $q=3,4$, [SmallContacts](DirectCH/SmallContacts.lean) covers the possible normalized supports by seven pairs of tables at each size. Lean checks the finite split, checks integer prices for each covering pair by kernel reduction and uses monotonicity under removing contacts. Colab was used to find the tables and prices. [PairPrices](DirectCH/PairPrices.lean) places the row prices at the tails and the column prices at the heads, one position later. This gives a [paired certificate](PairedCuts.md) for the full graph.

## Why the degree hypotheses suffice

[`exists_tight_chain`](DirectCH/ExteriorBeyond.lean) counts exterior distance layers from a branching shortest cycle. A maximal critical obstruction has a vertex $s$ lying on a shortest cycle with each other vertex. A chain of $k$ singleton rows from $s$ ends in a row of degree $k+3$. All layers from $k+2$ through $q$ have size two.

With no singleton rows, $k=0$. At a degree-three row the last two layers force a pair of predecessor sets that permits a switch through the first layer. The two return paths cannot meet, since swapping their tails at a meeting point would close a walk of length at most $q$. This gives the disjoint cycles already excluded. Reversing the graph handles indegrees.

The remaining case at this order has singletons on both sides and pairwise intersecting shortest cycles. [TwoCycleCosts](DirectCH/TwoCycleCosts.lean) also gives stronger bounds when high degrees overlap or when excess degree can be matched along arcs. The unrestricted fractional inequality and literal CH at arbitrary orders remain open here.

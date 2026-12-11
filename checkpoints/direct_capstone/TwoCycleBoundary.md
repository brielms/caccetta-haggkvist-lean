# Fractional copositivity through order $2q+2$

**Theorem.** For every $q\ge3$ and $2\le m\le 2q+2$, [`mSubFracCopos_le_twice_add_two`](DirectCH/DoubleBoundary.lean) proves the fractional box inequality without assumptions on degrees or cycle intersections. In particular the [paired degree test](PairedCuts.md) holds and every positive weighting admits a vertex $i$ with

$$
w_i+q\,w(N^+(i))\le \sum_j w_j .
$$

The one-vertex case of the weighted statement is included. The [successor cover theorem](DirectCH/SuccessorCover.lean) therefore works for up to $2q+2$ types at arbitrary graph order.

## First reduction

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

## Intersecting cycles and the total count

Write $L$ for the singleton rows. Each points to a column with a unique predecessor, by incomparability. There are fewer than $q$ such rows since otherwise they give a certificate. Consequently they form disjoint chains ending at branching vertices. Write $k(x)$ for the length of the chain ending at a branching vertex $x$. The lengths sum to $|L|$. The [critical balances](BoundaryChains.md) require

$$
E=\sum_x\max(d^+(x)-2,0)>|L|.
$$

The exterior count gives $d^+(x)\le k(x)+3$. Equality forces the tight layer description above, with $x$ at layer $k$ and its $k+3$ successors forming the next layer.

**Positive length.** [PositiveChains](DirectCH/PositiveChains.lean) shows that equality with $k>0$ forces the excluded pair. A source among the $k+3$ successors has an extra predecessor in the last layer. From the source a shortest internal route to the other side of the next layer needs at least $k+1$ steps. Maximality and incomparability let one choose a route using $k+2$ of the successors, leaving one for the cycle through the singleton chain. Switching at any later meeting would give a short closed walk. At $q=3$, four successors might have no internal source. The resulting extra incidence contradicts the [transport bound](DirectCH/TwoCycleCosts.lean).

**Zero length.** The only possible excess over the chain length comes from a vertex $x$ with $k(x)=0$ and $d^+(x)=3$. [ForkShape](DirectCH/ForkShape.lean) forces its three successors into a path $h\to t\to j$, with $h\not\to j$. If the source pointed to both others, the disjoint cycles would reappear. The missing arc forces a short return from $j$ whose last edge comes from a vertex $b$ in layer $q-1$. The second layer consists of $A,B$, with $h,t\to A$ and $j$ pointing only to $B$. At the far end the penultimate and final layers are $\{p,b\}$ and $\{u,v\}$, with $u\to v$, $b\to u$, $p\to u,v$ and $v\to j$. At $q=3$, [ForkThree](DirectCH/ForkThree.lean) gives four row indicators and four column indicators satisfying the paired inequalities.

For $q\ge4$, follow a shortest route from $j$ through $B$ to $b$. Let $z$ be the first branching vertex along it, at distance $n$ from $j$. The chain ending at $z$ starts at $j$, so $k(z)=n$. [ForkSaving](DirectCH/ForkSaving.lean) gives $d^+(z)\le n+1$. Each layer from 2 through $n+1$ has one place occupied by the path to $z$, and in layer $n+2$ the path back through $v$ excludes one place. A successor in layer 1 is possible only at $z=b$. In that case $b$ must miss an entire layer among 2 and 3. Indeed, if $b\to A$, incomparability provides a successor of $A$ missed by $b$ in layer 3. The other position there is on the path to $b$.

Thus $z$ saves at least the one unit used by $x$. [ForkUnique](DirectCH/ForkUnique.lean) proves that $j$ determines $x$. An interior competing root would force two vertices into the one free position in a layer. A penultimate competing root would have at least three vertices in its third layer. [ChainCharge](DirectCH/ChainCharge.lean) now pairs every excess with a different saving and gives $E\le |L|$, the desired contradiction.

The argument uses the width-two layers at this order. It leaves open unrestricted fractional copositivity above $2q+2$ and literal CH in general.

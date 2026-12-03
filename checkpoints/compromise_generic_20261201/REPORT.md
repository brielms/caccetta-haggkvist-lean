# Generic compromise payment

The unrestricted proof search now has a [combined restart report](../triangle_arbitrary_20261202/REPORT.md). The [fixed-shortfall reduction and Hall alternatives](../triangle_arbitrary_20261202/Frontier.lean) isolate the remaining problem at exactly $n=3r-1$ in graphs with bounded additive indegree error. The full triangle remains open. The degree-18 result now covers every positive order through [53](../compromise_eighteen_20261202/et_Order53.lean).

## Verified triangle rungs

Degree seventeen is closed at every positive order through 51. The final unconditional theorem passed Lean 4.35.0 with zero diagnostics and the three standard axioms. Degree eighteen is now active, with target order 54. [Degree-17 theorem](../compromise_seventeen_20261202/sv_Triangle.lean) and [degree-18 report](../compromise_eighteen_20261202/REPORT.md).

Earlier on 2 December, the branch had unconditional triangle theorems at degrees [eleven](../compromise_eleven_20261201/el_Triangle.lean), [twelve](../compromise_twelve_20261202/tw_Triangle.lean), [thirteen](../compromise_thirteen_20261202/th_Triangle.lean), [fourteen](../compromise_fourteen_20261202/ft_Triangle.lean), [fifteen](../compromise_fifteen_20261202/ff_Triangle.lean) and [sixteen](../compromise_sixteen_20261202/sx_Triangle.lean). The degree-sixteen kernel checked the entire triangle range through 48. [The next rung](../compromise_seventeen_20261202/REPORT.md) was degree seventeen through 51.

Before the final ten replays, [the unconditional order theorem](../compromise_seventeen_20261202/sv_Order50.lean) covered every positive order through 50. The remaining order was 51. In the zero-return case the two-root partition gives six class sizes, and the number t of common heads satisfies 3(d−z) < t < d−3(d−z). At degree seventeen and maximum indegree eighteen this reduces the problem to four overlap sizes. [Partition](cg_PairedRoots.lean) and [general interval proof](cg_PairedInterval.lean).

## 2 December — common heads at two neutral vertices

The full counting criterion holds at every degree d ≥ 6 with order at most 3d and indegree ceiling d+1. Assume at most two maxima have zero returns, all neutral overlaps at a maximum are at most d−5, and each other maximum has one partner with at least d−4 paths and indegree at most d−4. Lean proves a contradiction. Independently, at a lone partner the number of its parents among the root's outgoing and neutral vertices is at most d−4. Equality forces one common head and order exactly 3d. If all d−4 are in the outgoing row, the common head's entire row is forced. [Counting criterion](cg_FirstCeilingPartners.lean), [profile bounds](cg_PartnerEnvelope.lean) and [equality case](cg_SaturatedPartner.lean).

For two roots sending at least k two-step paths to the same partner of indegree at most j, their row overlap is at least 2k−j. Thus an upper bound t on that overlap forces different partners whenever j+t < 2k. In an adjacent pair of roots returning to the same neutral, the upper bound comes from the row budget and depends only on the second root's neutral degree and the regular outdegree. Distinct partners of indegree at most j charge at least d−j units each against the exact global deficit at ceiling d+1. At degree 17 these statements give a graph contradiction as soon as all surviving partners have indegree at most 13 and receive at least 13 paths. [Injection](cg_PartnerInjection.lean), [deficit count](cg_PartnerDeficit.lean) and [order-51 application](../compromise_seventeen_20261202/sv_PathCounting.lean).

In a regular triangle- and digon-free graph of degree d on n vertices, suppose a parent p points to two incomparable vertices u and v. Their rows fit in the available part at p after omitting u and v. Thus 2d+3+indeg(p) ≤ n+|out(u)∩out(v)|. Two incomparable nonreturning neutral vertices of a root satisfy 3d+3 ≤ n+|out(u)∩out(v)|. On any independent triple, if the first member has at most one return and its neutral overlaps are bounded by s, the total of all three outdegrees plus three is at most n+s+t, where t is the overlap of the other two rows. [Carrier and triple bounds](cg_CommonParentBound.lean) and [return-sensitive triple bound](cg_IndependentOverlap.lean).

One can choose a regular orientation, a root of prescribed indegree and a returning partner to maximize first their common-head count and then the partner's indegree. At degree at least two this partner reaches every neutral of its own other than the root in two steps. When the shared count is below d, every head of the root neutral to the partner reaches the partner in two steps. Both conclusions follow from single outgoing-edge replacements. [Extremal choice and both reach statements](cg_ExtremalPartner.lean).

The interval-certificate replay accepts any source colour, target colour, arc direction and population bounds. Its graph interpretation covers the partner's total indegree, parents among the root's heads and common outgoing heads. The degree-17 application now proves the one-or-two common-head alternative. [Population soundness](cg_PortCounts.lean) and [degree-17 theorem](../compromise_seventeen_20261202/sv_SharedTwo.lean).

## 2 December — local restrictions on maximum vertices

Lean proved a rank bound for any class S in a digon- and triangle-free graph. Among vertices with at most one incomparable vertex in S, at most four can have the same number of heads in S. Along an arc between equal ranks, the target must point to every other head of the source in S. [Rank proof](cg_RankHoles.lean).

Among finite graphs of a fixed regular outdegree, choose one maximizing the sum of squared indegrees. If x points to b and t is neutral to x with indegree at least that of b, then t reaches x in two steps. Otherwise replacing x → b by x → t increases the potential. No order or degree is fixed. Colab found single-return certificates at degree 17 using this rule. [Extremal graph and exchange](cg_IndegreeSwitch.lean).

A regular subgraph can preserve all parents of a root and up to d chosen returning witnesses there. Thus a uniform bound of r < d on the number of returns transfers from every d-regular orientation to graphs of minimum outdegree d, at the same indegree. At ceiling d+1 the number of maximum vertices equals total indegree deficit below d plus total outdegree excess above d. Combining this with the deficit bound yields more than 2(3d+1−n) maxima of outdegree exactly d at n ≤ 3d. [Thinning proof](cg_ThinPreserving.lean) and [excess identity and graph bound](cg_ExcessMaxima.lean).

The paired-root exclusion allows other maxima in the graph to have positive returns. If a certificate covers the whole local overlap interval, zero-return maxima form an independent set whose closed outgoing neighbourhoods pack into the graph. [Local soundness](cg_PairedReplay.lean) and [packing for individual maxima](cg_PairedLocalInterval.lean).

## 2 December — bounded returns on independent sets and arcs

For an independent vertex family S with minimum outdegree d and at most r returning neutrals per member, order below (k+1)(d+1) forces |S| ≤ k(r+1). A greedy choice discards only a chosen vertex and its returns before packing its closed outgoing neighbourhood. In particular, four is the maximum size of an independent family at order 3d with at most one return per member. [General packing proof](cg_ReturnPacking.lean).

For any arc y → a with zero returns at its endpoints and fewer than d neutrals at y, Lean proves 5d+2 ≤ 3(z_y+z_a). The endpoints may have different indegrees. Thus vertices with zero returns and at most z neutrals, where 6z < 5d+2 and z < d, form an independent family whose closed outgoing neighbourhoods fit disjointly in the graph. For an arbitrary arc, the exact rank inequalities charge its missing comparisons and returning heads. [Arc inequalities](cg_ArcRanks.lean) and [zero-return density bound](cg_ZeroArcOrder.lean).

For a root with r returning neutrals, let B be its outgoing neighbours that have no head in the nonreturning neutrals. If B is nonempty, 2|B| < 3r. The counting lemma behind this keeps the cutoff q free. At r=1 a member of B has its entire outgoing set determined. The packing bound for a single witnessed nonreturning head counts its parents on the whole far side, including returning neutrals. [Row count](cg_MissingRows.lean) and [partial budget](cg_PartialBudget.lean).

## 2 December — asymptotic orders and independent closed neighbourhoods

Lean verified a reduction for every positive cycle cutoff q. Suppose for every positive integer K there is a degree D and an order shortfall e such that K(e+1) ≤ D, and the short-cycle theorem holds at the single order qD−e. Then it holds at every degree and every positive order up to qd. In particular, a proof at unbounded degrees may lose a sublinear number of vertices at their top orders. For one target degree d it suffices that (qd+1)(e+qd(q+1)) ≤ qD. The proof substitutes boundary circulants and pads to the verified order. Finding an unbounded sequence of sufficiently accurate order theorems remains open. [Quantitative bound](cg_SublinearOrders.lean) and [earlier asymptotic theorem](cg_AsymptoticOrders.lean)

[Order induction](cg_InductiveRungs.lean) now applies to any positive order N ≤ 3d. The smaller-rung input stops at floor((d−1)/3)+1. [Padded orders](cg_PaddedOrders.lean) turns a pooled exclusion for every maximum h ≥ b at any larger order M into a graph theorem through any m ≤ min(M,3d) with b ≤ d+1+M−m.

In an independent set of vertices, suppose at least one endpoint of every distinct pair has zero returning neutrals. Lean proved that the closed outgoing neighbourhoods of those vertices are pairwise disjoint and that their sizes sum to at most the graph order. For example, two such vertices in an independent triple of a d-outregular graph force at least 3d+3 vertices. At a zero-return root, an arc from a parent p to a neutral forces indegree(p)+d+2 ≤ number of neutrals + number of parents. These bounds use neither a fixed degree nor a degree-seventeen certificate. [Packing lemmas](cg_IndependentPacking.lean)

## 2 December — indegree shortfall at every degree

Let d be a positive lower bound on the outdegrees of a triangle-free oriented graph of order n ≤ 3d. Lean proves that the sum of max(d − indegree(v), 0) over all vertices is strictly greater than 2(3d + 1 − n). This also covers nonregular outdegrees. Equality in the two-vertex second-neighbourhood product would concentrate the entire shortfall on two vertices. The [three-row lemma](cg_SeymourThree.lean) rules this out using a balanced probability measure on the equality rows. In particular, an outregular graph on 3d vertices with indegree ceiling d+1 must have at least three vertices at that ceiling. [Indegree shortfall](cg_SeymourDeficit.lean) · [Maximum count and induced-subset root](cg_MaximumCount.lean)

Inside the head class of a zero-return maximum with z < d neutral vertices, each maximum-indegree head has a distinct internal outdegree of at least 3(d − z) + 1. Thus the root has at most max(d − 3(d − z) − 1, 0) such heads. The rank comparison only needs the first vertex of an arc to be comparable to the entire finite class. [Rank and multiplicity bounds](cg_TagRanks.lean)

A maximum root can be chosen to send fewer than one third of all maximum-indegree vertices an arc. Their outgoing neighbourhoods inside any subset of maxima form tournaments. Following two successive terminal heads packs three disjoint outgoing rows outside the first vertex. This argument applies even when the subset is too large for the lower-degree test. For a general cutoff q, q successive terminal heads suffice for the same packing bound qd < n. [Terminal-head packing](cg_RichRows.lean) · [Minimum root and rank bounds](cg_MinimumRoot.lean)

## 2 December — sampling vertices by their indegrees

The [four-label population identities](cg_TagPopulation.lean) turn arbitrary affine inequalities on three fixed labels and a fourth sampled vertex into a sum over unordered four-sets. Positive semidefinite terms may use any finite integer factor list and any indexing map. The [graph frame](cg_TagFrame.lean) retains the degree, indegree ceiling and neutral count as parameters. It records which of the three root classes a vertex belongs to and whether it attains the indegree ceiling. The [affine score identity](cg_TagBlend.lean) proves that for fixed weights and factors the exact uncharged score varies linearly on every line of frame sizes preserving the row-budget threshold. It applies once the indegree ceiling is positive and at least three nonroot labels are present. The order-48 comparison now has an exact integer certificate without the root-charge or reverse-neighbourhood inequalities. [Degree-sixteen replay and remaining obligation](../compromise_sixteen_20261202/REPORT.md)

## 2 December — weighted witnesses and the strict second neighbourhood

Lean proves that every finite oriented graph of positive minimum outdegree d has two distinct vertices a and v with |N²(a)|·|N²(v)| ≥ d². Here N² is the strict second neighbourhood. The proof allows arbitrary integral weights and arbitrary finite set systems. Reweight the first neighbourhood of a good vertex. If every other row violated the product bound, the new weighting would have no good vertex. [Product theorem and general partner lemma](cg_SeymourPartner.lean)

The [weighted witness](cg_WeightedSeymour.lean) retains positive support and extends from natural to nonnegative real weights. The natural-weight proof adapts NaturalWeightedSupport from the indexed CH corpus to the vendored Seymour theorem. The real-weight proof takes uniformly fine integer approximations on the finite support. This discharges the Seymour premise of the repository's minimax order estimate. Its deleted-graph and equalization hypotheses still apply. [The weighted tail theorem](cg_SeymourTails.lean) gives more than M−m mass to the vertices satisfying μ(v)+2 Oμ(v)+Iμ(v) ≤ M+(M−m), for every integer m from 1 through total mass M.

[The dual form](cg_SeymourDual.lean) supplies a single probability measure under which the incoming first-neighbour mass is bounded by the incoming strict-second-neighbour mass at every vertex. When all second-neighbourhood sizes are at most the first-neighbourhood sizes, every column has equality and the measure is supported on vertices with equal first and second sizes.

[Parent completion](cg_CompleteIndegree.lean) promotes every vertex outside the root and its first two neighbourhoods to a parent simultaneously. All outdegrees and every outgoing row in the first two neighbourhoods are preserved. Consequently an indegree ceiling h valid for the whole regular class implies |N²(v)| ≥ n−1−d−h at every vertex. Applying the existing indegree bound gives 5d < 7|N²(v)|+2 for 2≤d and n≤3d, assuming the triangle prefix through floor((d−1)/3)+1. [Relabelling the lower rungs](cg_UniversalSmall.lean) supplies the small-set test after each graph change.

[Single-row replacement](cg_RowReplacement.lean) forces each head of a universally zero-return maximum to reach every neutral in at most two steps. [Pair overlap](cg_DensePairs.lean) shows that any two neutral vertices at such a root share a head when n≤3d. A neutral which also has zero returns at its own root must therefore be adjacent to all other neutral vertices. The corresponding head-pair bound is |N⁺(u)∩N⁺(v)| ≥ 2d+1+h−n.

## 2 December — local inequalities from the degree-sixteen proof

[Source extension](cg_ParentExtension.lean) increases the order and the indegree of a prescribed vertex by k. Each of the k new sources sends to that vertex and d−1 other old vertices. A small induced set meeting the old vertices retains its old low-degree witness. Consequently the [top-order bound extends to every n ≤ 3d](cg_OrderIndegrees.lean) as 7h+12d+5 < 7n. At degree sixteen the same transfer raises an order-47 maximum from at least 17 to at least 18 and lets the verified order-48 upper cases close order 47.

[The common-head inequality](cg_CommonHeads.lean) applies to any source set S and any nonempty set Q of common heads of S. Let P consist of S and all parents of members of S. No head of a member of Q belongs to P, and P and Q are disjoint. A vertex with fewer than |Q|/q heads in Q gives q(|P|+d)+(q−1)|Q|+1 ≤ qn, provided the members of Q each have at least d outgoing arcs. The triangle-row small-set test supplies this witness for every |Q| ≤ d. No maximum root or prescribed number of sources is needed.

[The arc threshold inequality](cg_ArcThreshold.lean) counts actual arcs into a chosen class of heads. Along u → v, parents of u and heads of v inside any set C are disjoint and omit both endpoints. Thresholding the two counts bounds the number of arcs into high-count heads by those available from low-count tails. [The weighted tail inequality](cg_WeightedTails.lean) allows arbitrary nonnegative multiplicities. If m ≤ qt is covered at degree t, a weighting of mass M ≥ m puts at least M−m+1 units on vertices of weighted outdegree at most t−1+M−m. Both proofs passed Lean with the standard axioms.

[Root exchange](cg_RootExchange.lean) transposes the complete three-by-three neighbourhood incidence table when the two distinguished vertices exchange roles. The sum of any signed difference between the two orders vanishes across all ordered pairs of roots. At least one root has nonpositive total difference. Both statements hold for an arbitrary finite root set.

## 2 December — uniform maximum-indegree bound at n = 3d

[Lean proved](cg_NineSevenths.lean) that every indegree h satisfies 7h+5 < 9d, for d ≥ 2 at order 3d, under the same regularity, forbidden-cycle and small-set assumptions as [10h+9 < 13d](cg_ThirteenTenths.lean). A violation lies in the integer sector starting at (d,h) = (13,16) between directions (7,9) and (3,4). The 141-square certificate has minimum 9,288,785,096 across 4,287 patterns in the three checks. [Durable Colab verified the base and both directions](tri15-nineseven-receipt.log). The [rational interpolation lemma](cg_RationalSectors.lean) also permits directions whose positive multiple lies between previously checked steps.

A separate [limiting-direction search](direction_sdp.py) omitted the finite base point. The rounded SDP search found zero slack for [(1,1)](tri15-limit-1.log), [(4,5)](tri15-limit-4.log) and the combined [(11,14),(3,4)](tri15-limit-11.log). These numerical outcomes supply no obstruction to a graph and no universal certificate at those slopes.

## 2 December — a structural family at all cutoffs

[The parent-chain packing proof](cg_ParentPacking.lean) works for every cutoff q and minimum outdegree d. Suppose every vertex y has a parent p whose other out-neighbours all point to y. With no closed walk of length 1 through q, the out-neighbourhoods of q successive vertices on a backwards chain are disjoint and omit the last vertex of the chain. Even the sum of their actual degrees is strictly less than the order.

[Lean also proved](cg_CompleteParents.lean) that this parent property holds in every out-regular graph of positive degree with semicomplete in-neighbourhoods and no cycle of length at most q, for q ≥ 3. In each nonempty in-neighbourhood a dominant parent sends to every other member and to its common head, so its size is at most d. The sum of indegrees makes all these bounds equalities. Only the step finding a dominant parent uses the forbidden triangle. The finite-tournament observation also occurs in the indexed corpus as CH.Side.sc_no_triangle_tournament_has_dominant.

[The local counting consequence](cg_ReturningParents.lean) applies with just an upper degree bound d, looplessness and triangle-freeness. At every vertex of indegree h > d at least h−d+1 distinct parents must each have a returning neutral at their own root. Any remaining parents have a common head and are pairwise adjacent. Adjoining one arbitrary returning parent still gives a semicomplete subset, whose dominant member must send to every other member and to the head. All three files passed the standard Lean axiom guard.

[The path inequality](cg_ChainDeficit.lean) applies even when a parent has other heads. Count only those heads that coincide with, or send an arc to, the next vertex on the path. At the terminal vertex count all its heads. The selected sets still pack. For q = 3 and n ≤ 3d, every path a → b → c must contain an edge u → v on which another head of u is outside the in-neighbourhood of v.

The full minimum-outdegree theorem for locally in-tournament graphs appears as Theorem 3.6 in [Decomposing and colouring some locally semicomplete digraphs](https://arxiv.org/pdf/2103.07886). Its proof uses a decomposition into strong vertex sets and a weighted cyclic ordering on the quotient. The Lean proof above needs only a parent chain once regularity is available. Neither theorem covers a general digraph with nonadjacent parents.
## A tighter indegree bound and exact sampling of neighbourhood counts

[Lean verified the bound](cg_ThirteenTenths.lean) (10h+9<13d) for every vertex of indegree h in an out-regular, loopless digraph of order 3d with no digon or triangle. The assumptions are d ≥ 2 and the lower-degree small-set test. An upward-closed exclusion for maximum indegrees applies to every vertex. The [integer certificate](tri14-ratio-10-13.dual.json) covers the base (d,h) = (13,16) and directions (10,13) and (3,4). The [kernel receipt](tri15-sector-receipt.log) verifies all three tests. For any natural k the directions (3k+1,4k+1) and (3,4) have determinant one. The [coordinate lemma](cg_SectorCoordinates.lean) covers every lattice point in the intervening sector.

For any finite set and any list of colours, [Lean verified the number of occurrences in uniform subsets](cg_StarSampling.lean). The signed [neighbourhood polynomial transfer](cg_StarPopulation.lean) leaves the population, sample size, colours, vertex weights and polynomial free. These identities let the degree-fifteen calculation use the exact integer incidence counts of each vertex. The [consecutive-integer product](cg_IntegerMoments.lean) also applies to any integer threshold and any signed integer statistic on a finite population.

## Recovering an exact row from asymptotic single-order theorems

[Lean verified the asymptotic transfer](cg_AsymptoticOrders.lean) with the cutoff q free. Suppose that for each precision L and lower degree bound B there is a verified cycle theorem at one order N and degree D ≥ B with L·max(qD−N,0) ≤ D. Then the exact q-row holds at every degree. Thus an unbounded sequence of single orders with relative shortfall tending to zero suffices. A sequence satisfying the premise for the triangle row is still open.

For a putative failure at degree d, set a = dq+1 and t = floor((D−d)/a). Replace each vertex by the boundary circulant of order q(t+1)+1. At precision L = 2a and D ≥ d+a(2a+4), the amplified graph fits inside the proposed order N and has minimum outdegree at least D. Adding sources fills any remaining labels and reflects every short cycle back to the original graph. The [single-block transfer](cg_AsymptoticOrders.lean) states exactly the two size and degree inequalities used here.

## 2 December — a uniform indegree improvement at all top orders

[Lean verified the uniform bound](cg_UpperCone.lean) with zero warnings and the standard axiom guard. Let d ≥ 13, n = 3d, and let A be a loopless digraph of outdegree d at every vertex, with no digon or directed triangle. Assume every nonempty set S of at most d vertices has a member with at most floor((|S|−1)/3) outgoing neighbours in S. Then every indegree h satisfies

\[
3001h+3997 < 4001d.
\]

The preceding packing bound was 3h+4 ≤ 4d. Writing s = 4d−3h−4 and t = h−d−3−1000s, a maximum-indegree violation forces s,t ≥ 0 and its three colour sizes are exactly (13,9,16) + s(3001,2001,4001) + t(3,2,4), in row, neutral, parent order. The kernel checked positivity at (13,9,16) and in both directions. [The free two-direction theorem](cg_ParallelRays.lean) then excludes every such shape. The finite replays for [the first direction and base](../compromise_thirteen_20261202/tri13-exact-ray-receipt.log) and [the second direction](../compromise_thirteen_20261202/tri13-wedge-receipt.log) ran on durable Colab. The [original single-ray theorem](cg_UpperRay.lean) is also verified.

The bound leaves maximum indegrees closer to d. A two-direction search extending all the way to equal growth in degree and maximum indegree gave no positive exact common certificate. The weaker maximum-indegree range 1 < h/d < 4001/3001 remains the general obstruction at large degree.

## 2 December — a certificate on an infinite family of maximum-indegree cases

At n = 39+9t, d = 13+3t and maximum indegree h = 16+4t, the [integer table](../compromise_thirteen_20261202/tri13-sq-ray16strict.json) has minimum base score 9,148 and minimum forward difference 9,551 across 1,429 four-label patterns. The [Colab receipt](../compromise_thirteen_20261202/tri13-sq-ray16strict.log) records both exact minima. The 57 square factors come from ordered pairs of anchors. The [slope interval](../compromise_thirteen_20261202/tri13-cone.log) gives the exact range of ratios of parent growth to degree growth allowed by this particular table.

Lean has verified [affine interpolation of the complete score and its finite checks](cg_ScoreInterpolation.lean). It applies to arbitrary nondecreasing pooled colour sizes with at least four of each populated colour, initially more rows than neutrals, and row growth at least neutral growth. The two endpoint kernel replays for this table are running in `tri13-maxroot`, under `/content/tri13-ray-{checks,slope}.{log,rc}`. The graph-level upper-ray wrapper is `cg_UpperRay.lean`. Covering every admissible maximum indegree remains necessary for any whole rung.

[The inductive reduction](cg_InductiveRungs.lean) has passed Lean. For any degree d ≥ 2, the graph bridge needs the prior triangle results only through floor((d−1)/3)+1. Pooled certificates at order 3d for all h with d < h and 3h+5d+4 ≤ 9d suffice to close the full degree. This form has no numerical projection-floor restriction.

## 2 December — arbitrarily large degrees suffice at each fixed cutoff

[The cofinal-degree theorem](cg_CofinalDegrees.lean) passed the Lean kernel with no warnings and the standard axiom guard. Fix any positive cutoff q. If the full cycle statement holds for an unbounded set of degrees D, then it holds for every positive degree d. The premise concerns the entire order interval through qD at each selected degree.

For any s, replace each vertex by a copy of the boundary circulant of order k = qs+1, with all arcs between two blocks whenever their quotient vertices have an arc. A graph of order n and minimum degree d then yields a graph of order nk and minimum degree at least dk+s. Every short closed walk would project to a short closed walk in the quotient or stay in one circulant. Thus a failure at degree d propagates to each integer D between dk and dk+s. With s = floor((D−d)/(dq)), these intervals cover every D ≥ d+(dq)². This supplies the reduction to unbounded degrees. A proof that an unbounded set of full rungs actually closes remains open.

## 2 December — order restriction, growth and exact finite-population squares

[Order restriction](cg_OrderRestriction.lean) transfers a triangle theorem on smaller induced graphs after losing at most one outgoing neighbour per deleted vertex. [Confined growth](cg_ConfinedGrowth.lean) bounds incoming degree at the source of an arc using the number of target heads in the confining set. Both arguments keep the degree and the order free.

[The square identity](cg_PairMoment.lean) recovers the square of a signed sum by sampling two distinct members of an arbitrary finite set. The theorem `lift_two` sums any valid pair-of-extensions inequality over all four-subsets and all ordered choices of their two anchors. These are guarded Lean results. Used with coloured adjacency classes, they give an exact [pooled certificate for fourteen parents at order 39](../compromise_thirteen_20261202/tri13-plainpooled.dual.json). The order-specific certificate still requires its finite kernel check and graph bridge.

## 2 December — second group and witnessed inequalities

The [two-group budget](cg_SecondBudget.lean) applies at any degree d whenever all z neutral vertices have their heads among the neutrals and h parents and z < d. Every row then hits both the rows and the neutrals. Adding the two packing inequalities cancels its d outgoing arcs, giving 3 in(a) + 5d + 2 ≤ 6z + 3h. This permits integer rounding of individual row indegrees before summing. For d=12, z=10 and h=13 the row ceiling is twelve.

[Triple witnesses](cg_TripleWitness.lean) turn a canonical rooted pattern into an actual arc. The [generic affine exclusion](cg_BudgetReplay.lean) allows the signed test to depend on which arcs occur in that triple. The [two-group replay](cg_TwoGroupReplay.lean) uses these facts to verify the last degree-twelve certificate. The [unconditional degree-twelve theorem](../compromise_twelve_20261202/tw_Triangle.lean) passed local Lean with the standard axiom guard. A general certificate for every degree is still open.

## 2 December — max-indegree reduction and transfer of the top order

Lean checked [the maximum-root lemmas](cg_MaxRoot.lean). For every positive outdegree d, a vertex of maximum indegree h satisfies d ≤ h and 3h + 5d + 4 ≤ 3n under the small-set triangle test. If the root has d rows and h parents, all row heads belong to the remaining n−1−h labels. The free [budget theorem](cg_MaxRoot.lean) bounds parents there jointly with outgoing row arcs wherever a vertex hits a row, including parents outside this set. All ten return counts at order 33 and h=12 gave infeasible numerical four-label models in the [complete split log](maxroot11_split.log). The independent degree-eleven route now passed [branch CI](https://github.com/brielms/caccetta-haggkvist-lean/actions/runs/46828626468).

[Order extension](cg_OrderExtension.lean) also passed Lean. Adjoining sources with the same outgoing neighbours as label zero preserves the minimum outdegree and reflects every cycle into the original graph. Thus a cycle theorem at any one order implies its conclusion for all smaller positive orders, with degree and cycle-length bound free.

## Joint budget for parents in both root layers

Lean checked [row_parent_budget and frame_parent_budget](cg_NeighbourhoodBudget.lean). Let A be the rows of a root and B its rows and second neighbours together. Write t for the number of rows hit by a vertex u and p for its number of parents in B. At every vertex in B with t positive, 3p + 2t + 4 ≤ 3|B ∖ A|. This strengthens the previous row inequality by counting column parents too. The underlying packing statement applies to arbitrary sets, minimum degrees and small-set divisors. Choose a low-degree member of the rows hit by u. Its other heads, the parents of u, and the rows hit by u occupy disjoint parts of B with u removed.

Taking B to be the entire carrier gives 3 in(u) + 5d + 4 ≤ 3n. The Lean axiom guards passed. The [maximum-indegree experiment](root_budget_flags.py) applies the joint budget at a root of largest indegree h. A neutral label may be any label outside the root, its heads and its parents. At degree eleven and order 33 only h = 11, 12, 13 are possible. Four-label numerical relaxations without splitting the neutral class are infeasible at 11 and 13, and feasible at 12. See the [detached Colab log](maxroot11_four.log). These three solver statuses establish no new order theorem.

## 1 December — signed extension counting for any finite population

Lean checked [excludes_affine](cg_FlagExtension.lean). Let B be any finite population, k < |B|, and assign each rooted k-subset S a signed bias and one signed integer contribution per population member. If each rooted bias plus the full population contribution is nonpositive, the corresponding extensions cannot sum to a strictly positive score on every (k+1)-subset. Deleting a member of an enlarged sample and adjoining a fresh member to the smaller sample give inverse enumerations. The proof has no hypothesis about degree, cutoff, colours or graph structure. The multiplicity of each extension is |B| − k.

At degree eleven this specializes to a population of 32 and triples with 29 extensions. The [graph-to-certificate theorem](../compromise_eleven_20261201/el_FlagBridge.lean) checked locally. The finite certificate replay for each of the three remaining return counts and the unconditional axiom guard are still in progress. Applying the same identity at other degrees requires genuine incidence bounds and verified weights for their populations.

## 1 December — verification and free-degree counting

Two further free-parameter identities are now checked. The [cut identity](../compromise_eleven_20261201/el_FourReturns.lean) cancels crossing arcs between arbitrary disjoint sides and retains the internal arcs on each side. Equality of summed pointwise payments forces each individual payment to be exact. In the degree-eleven application these facts eliminate four returning columns even in an arbitrarily large graph.

The [parent threshold](../compromise_eleven_20261201/el_ParentThreshold.lean) also passed local Lean with the standard axioms. Every column entering a parent is missed by every row that parent hits. Counting the heads of a low-internal-degree parent gives a threshold bound for arbitrary row, column, parent and reserve sets, with the degree and all sizes free. Order 33 in the degree-eleven problem is the case where the reserve contains only the root.

The cyclic composition theorem passed the [public Lean build](https://github.com/brielms/caccetta-haggkvist-lean/actions/runs/46818075652). The degree-eleven work also produced three lemmas with the degree and induced sets free. The [counting file](../compromise_eleven_20261201/el_NineReturns.lean) bounds induced arcs by summing the local triangle inequality, bounds oriented arcs by unordered pairs, and counts row-column omissions from either end. The [transport consequence](../compromise_eleven_20261201/el_Remaining.lean) finds a root below the sharp payment for any outdegree at least two under global failure and a Seymour witness. Both files passed local guarded Lean checks. The arbitrary-graph payment law is open.

## 1 December 2026 — cyclic potential and the radius needed for payment

**Proved in Lean.** In a cyclic composition, let `Lᵢ` be the nonempty layers, with all arcs from each layer to the next and arbitrary arcs inside each layer. The successor may be any permutation with no orbit of length one or two. Write `sᵢ = |Lᵢ|` and `Pᵢ = sᵢ₊₁ − sᵢ − sᵢ₋₁`. For every vertex in layer i, its ambient compromise slack equals its internal slack plus `Pᵢ₊₁ − Pᵢ`. Here slack means `|N⁺⁺| + in − 2·out` in the indicated graph. If every layer contains a vertex with nonnegative internal slack, a layer minimizing P supplies an ambient witness. The proof identifies the actual first, second and incoming neighbourhoods. It allows unequal layers and unequal internal degrees. See [slack_step and exists_nonnegative](cg_CyclicPotential.lean).

**Refuted on paper.** No fixed radius R ≥ 1 suffices, uniformly in d, to pay a rich root from in-degree deficits in that radius under the assumption that the compromise fails throughout the radius. This holds for the underlying undirected ball, so it includes both directions of payment.

Take `m = 2R + 4` cyclic layers, `d = 1 + 7·2^(m−2)`, and `sᵢ = d − 2^i` for representatives `0 ≤ i < m`. Join layer i completely to layer i+1. Within i use the interval circulant with steps 1 through `tᵢ = d − sᵢ₊₁`, reading the next index cyclically. For i < m−1 we have `sᵢ ≥ 3tᵢ + 1` because `d ≥ 7·2^i + 1`. At the wrap, `tᵢ = 1`. Each circulant has internal in-degree, out-degree and strict second degree tᵢ. A walk of at most three steps that leaves a layer cannot return. The whole graph is loopless, has no digon or directed triangle, and has constant out-degree d.

For `1 ≤ i ≤ m−3`, every vertex has surplus `sᵢ₋₁ − sᵢ₊₁ = 3·2^(i−1)` and slack `sᵢ₋₁ + sᵢ₊₂ − 2sᵢ₊₁ = −2^(i−1)`. Center the ball in layer R+1. Each undirected step changes the layer index by at most one, so the whole ball lies in these layers. Its total available deficit is zero and the root has positive demand even at the sharp rate d−1. The compensation occurs outside the ball. This refutes a bounded-radius premise for payment. The global failure premise of the original payment law remains open.

**Direct graph checks on Colab.** At radius one the graph has order 615 and degree 113. At radius two it has order 3337 and degree 449. Bitset adjacency and two-step reach verified the stated surplus and slack on each layer orbit, and an undirected breadth-first search found zero deficit throughout each ball. See [probe](radius_tower.py) and [output](radius_tower.log).

**Next proof obligation.** For a general out-regular counterexample, identify a finite family of induced subgraphs, each with an internal witness, and a successor map with an integer potential P such that each state i supplies a vertex x with ambient slack at least its internal slack plus `P(successor i) − P(i)`. A minimum of P closes the argument. Cyclic compositions give such states and an explicit P. Constructing them, or a substitute for them, in an arbitrary digraph is open.

## Earlier checkpoints

**Proved in Lean according to the saved checks.** The mixed transport theorem turns a pointwise payment law on heads and parents into in-regularity. Its extension allows second in-neighbours. The frame capture and return-cost inequalities bound how deficits can be paid. See [mixed transport](cg_MixedTransport.lean), [its check](cg_MixedTransport.out), [frame inequalities](cg_Frame.lean) and [their check](cg_Frame.out).

**Solver status.** The earlier degree-11 real-graph search returned UNKNOWN at its 1505-second limit. See [log](rf_11_45_yAZ.log).

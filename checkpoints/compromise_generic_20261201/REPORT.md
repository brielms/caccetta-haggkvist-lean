# Generic compromise payment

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

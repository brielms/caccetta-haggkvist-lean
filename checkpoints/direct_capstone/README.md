# Direct Minimal Capstone for `CH.CaccettaHaggkvistConjecture`

[`DirectCHCapstone.lean`](DirectCHCapstone.lean) imports the [proof modules](DirectCH/) and checks their public results with `#print axioms`.

**[One-step transport and the shifted inverse](GramTransport.md).** [GramClash](DirectCH/GramClash.lean) excludes a first shifted failure if a scaled transport matrix exists in either direction. [GramKernel](DirectCH/GramKernel.lean) also bounds the shifted-ball slice through scale two. A completed prime on 128 vertices excludes every scale in both directions. It violates the positive flat-law condition on first failures. Existence under the remaining hypotheses is open.

**[Two bounds on local loads](LoadPrices.md).** [LoadCycles](DirectCH/LoadCycles.lean) proves $(1+3r)^2+2n+6e\le 3n^2$ on 3-free graphs admitting a recursive choice of groups. [LoadCut](DirectCH/LoadCut.lean) removes all one-way cuts from the local average problem. [LoadPrices](DirectCH/LoadPrices.lean) gives a sufficient price inequality for strongly connected induced sets using unit weights. Its general proof remains open.

**[Two bounds on one deletion](ThirdClash.md).** [ThirdPressure](DirectCH/ThirdPressure.lean) compares the exact load from the inverse with a cover on a smaller graph. [ThirdBounds](DirectCH/ThirdBounds.lean) rules out covers of the deleted vertex’s parents with cost at most $1+1/(w_k-P_{kk})$ on their surviving successors. The general upper bound remains open.

**[An exact degree inequality one order lower](DegreeThird.md).** For a set holding more than one third of the weight, let $h$ be the least shifted load on it and its successors, and $b$ the global minimum. [DegreeThirdExit](DirectCH/DegreeThirdExit.lean) proves that $b+2h\le3Z$ for total weight $Z$ on all such graphs is equivalent to literal CH(3). The universal inequality is open. [DegreeReserve](DirectCH/DegreeReserve.lean) applies the recurrence to any number of deletions.

**[Replacing one vertex at the first zero](VertexPivot.md).** [VertexExchange](DirectCH/VertexExchange.lean) characterizes all improvements by changing arcs incident to one vertex of a first shifted failure. [VertexPivot](DirectCH/VertexPivot.lean) constructs such an improvement from one subset. Finding a passing subset or a shared payment on every remaining asymmetric pair is open.

**[Mass-preserving routing](MassPrices.md).** [GapRoute](DirectCH/GapRoute.lean) and [GapRepair](DirectCH/GapRepair.lean) allow arbitrary payments along each two-step path on the second side of the reserve inequality. The loss is linearizable with one variable per ordered gap. Existence of a paying routing on first failures remains open.

**[Signed reserves and local degree three](GapBalance.md).** [GapLocal](DirectCH/GapLocal.lean) proves literal CH(3) if every nonempty subset of every outgoing neighborhood has a vertex of internal outdegree at most three. [GapMatching](DirectCH/GapMatching.lean) also allows one vertex unmatched on the smaller side at each row, with a maximum indegree bound at the exact order $3r$. The [weighted comparison](DirectCH/GapTarget.lean) applies on a minimal shifted failure. Full CH(3) remains open.

**[Expansion and one high indegree at cutoff three](FocusBounds.md).** [FocusLiteral](DirectCH/FocusLiteral.lean) gives the literal bound when $n\le3r$ and some indegree $h$ satisfies $400(h+1)+1267r\ge600n$. At $n=3r$ every $r$-set in a 3-free graph of minimum outdegree $r$ must have more than $0.6675r$ external successors. The proof uses [arc-specific prices](DirectCH/ArcLayers.lean) and the lower-tail theorem. Full CH(3) remains open.

**[Terminal classes and adaptive discounts](GroupExits.md).** [GroupTurns](DirectCH/GroupTurns.lean) proves the literal cycle bound at all orders for oriented class layouts with a last reachable class at every vertex and small internal outdegrees. Classes may contain cycles and the class graph may contain triangles. [PriceRelease](DirectCH/PriceRelease.lean) optimizes which vertices leave a fixed price assignment. [ReleaseRanks](DirectCH/ReleaseRanks.lean) allows larger internal outdegrees by checking the mean and the mass of cheaper rows. The universal step remains open.

**[Sharp weighted CH from a cyclic order](CyclicWidth.md).** [CyclicWidth](DirectCH/CyclicWidth.lean) proves the weighted bound at every order for 3-free graphs in which each arc advances at most `(n + 1) / 3` positions around the circle. [WindowBits](DirectCH/WindowBits.lean) verifies the local integer rule for the extra position at order `3r + 2`. [WindowFamily](DirectCH/WindowFamily.lean) allows repeatedly substituting graphs or choosing one row per block. The general problem of finding a suitable reduction remains open.

**[Restoring a lightest deletion](DonorPrices.md).** [SoleEscape](DirectCH/SoleEscape.lean) selects a minimum-weight vertex in any nonempty set while protecting the last missed successors of internal arcs. [LightChild](DirectCH/LightChild.lean) turns the restored column into a bound on average parent outdegree for exactly the weights minimized there. [DonorCover](DirectCH/DonorCover.lean) allows a separate adaptive choice of price and donor. [DonorExit](DirectCH/DonorExit.lean) gives the open alternative sufficient for literal CH(3).

**[Priority choices on short closed walks](RankedCorners.md).** [RankedLaw](DirectCH/RankedLaw.lean) gives linear certificates for fixed and adaptive orders. [RankedSullivan](DirectCH/RankedSullivan.lean) proves a weighted Sullivan inequality and sharp weighted CH at the same vertex. [RankedReturns](DirectCH/RankedReturns.lean) reduces the adaptive case to covering vertices by squares with one reply per incoming arc. Constructing a distribution of these replies for every remaining prime graph is open.

**[Graph-specific discounts](GraphDiscounts.md).** [HeadExit](DirectCH/HeadExit.lean) gives a cycle test on any spanning $r$-out-regular subgraph using two rounds of coverage prices. [HeadPrices](DirectCH/HeadPrices.lean) proves that on a minimal shifted failure every vertex retains more than two thirds of its forward weight. Bounding the total cost remains open.

**[CH at cutoff three through order 47](DegreeTail.md).** [RowOrders](DirectCH/RowOrders.lean) proves the literal cycle bound for every $n\le 3r$ through $n=47$, also through 83 for $n\equiv2\pmod3$ and 121 for $n\equiv1\pmod3$. [TailLiteral](DirectCH/TailLiteral.lean) gives a separate test on the degree list at arbitrary orders. It suffices that at least 85 percent of the vertices have outdegree at least $26r/25$. The general case remains open.

**[Induction on deletion count](DeletionSteps.md).** [DeletionExit](DirectCH/DeletionExit.lean) proves that literal CH(3) is equivalent to either a single-vertex inequality or a rule allowing deletion of any nonempty proper set. The price of a surviving row increases with every lost arc. Weighted Seymour gives the next deletion for a bounded range of outdegrees. The general step remains open.

**[Deleting one matching per join](MaskedArcs.md).** [MaskedExit](DirectCH/MaskedExit.lean) reduces CH(3) to the unweighted arc inequality on regular graphs of order $3d+1$ or $3d+2$. Every subset of every incoming or outgoing neighborhood has a weak degree bound, and common successor counts lie in two separated ranges. The restricted arc inequality remains open.

**[Using a step inside a block](Transit.md).** Two routes restore four links on substitutions of the 13-vertex obstruction. [TransitTen](DirectCH/TransitTen.lean) uses the ten-vertex stationary obstruction as the stepping block. [TransitExit](DirectCH/TransitExit.lean) proves that the internal edge test on $C_4[H]$ is exactly the sharp positive-weight degree bound on $H$. Establishing that test on the remaining class is open.

**[Sparse arc and walk certificates](ArcProjection.md).** [ArcPivot](DirectCH/ArcPivot.lean) reduces CH(3) to finding one cheaper arc against a price generated by at most $n$ independent tight arcs. [WalkSlack](DirectCH/WalkSlack.lean) counts both the walks and the strictly negative columns in a solution at any positive length. An [exact example](check_arc_projection.py) shows why four-step walks can require strict slack even when the unrestricted arc rows produce every unit column. The cheaper-arc assertion remains open.

**[Four open links and the arc dual](OpenLinks.md).** [FrameExit](DirectCH/FrameExit.lean) reduces CH(3) to the arc test on graphs whose nonnegative arc combinations produce every unit vector. Four links fail on a maximal graph of order 13 outside that class. [OpenTwentyEight](DirectCH/OpenTwentyEight.lean) gives a four-walk certificate where stationarity fails. [LinkClosure](DirectCH/LinkClosure.lean) proves a substitution rule for differing endpoint distributions. The universal step remains open.

**[Block scores and stationary walks at three](SquareLift.md).** [SquareExit](DirectCH/SquareExit.lean) proves the sharp weighted bound for any number of blocks with constant Seymour scores within each block and nonnegative scores into other blocks, with a separate error allowance. [PotentialTen](DirectCH/PotentialTen.lean) gives a maximal 3-free graph where the four-state arc dual is feasible and no stationary measure works. The [exact checker](check_square_lift.py) includes an unweighted example with no single-arc solution.

**[Unified `CH(q = 3)` Capstone: Minimal Anatomy, `SNC` Tail, 2-Subgraph Maximal Collapse of Razborov Theorem 3.1, Universal Cycle Identity, `Psi2Arc` / Automaton Dual, 2-Free `Forward-Sullivan`, `¬TC` Sink-in-`O_u`, and `√d`-Sullivan-2 Triangle-Free `CH(3)`](CH3Capstone.md).** [CH3Capstone](DirectCH/CH3Capstone.lean) targets literal `CaccettaHaggkvistFixedQ 3` directly: it reduces `CH(3)` to refuting `LeastLiteralCHCounterexample 3 r n` ($r \ge 9, n \ge 25$; `literal_CH3_of_no_least3`), proves unconditional 4-free `CH(3)` (`literal_CH3_of_fourFree`, `exists_fourCycle_of_least3`), proves global `SNC`-deletion stochastic dominance (`snc_deletion_tail_bound`, `low_indegree_tail_card`, `exists_inDeg_lt_r_of_least3`), establishes the exact universal 3-free 2-path and cycle `CH(3)` identities (`universal_twoPath_ch3_identity`, `universal_cycle_ch3_identity`), formalizes Razborov's Theorem 3.1 (`arXiv:1107.2247`) unconditionally in exact integer form (`exists_razborov_forbidden_of_least3`, `ch3_of_not_hasRazborovForbidden`, `literal_CH3_of_razborov_forbidden_free`), **collapses Razborov's 3-subgraph barrier on maximal 3-free digraphs via an elementary 7-vertex proof** (`not_inPendant_of_shortReturnComplete_not_tc_outPendant`, `not_outPendant_of_shortReturnComplete_not_tc_inPendant`, `ch3_of_shortReturnComplete_not_tc_outPendant`, `ch3_of_shortReturnComplete_not_tc_inPendant`, `literal_CH3_of_shortReturnComplete_not_tc_outPendant`, `literal_CH3_of_shortReturnComplete_not_tc_inPendant`, upgrading minimal counterexample anatomy to `TC ∨ (InPend ∧ OutPend)` via `exists_tc_or_both_pendants_of_least3`), proves the zero-forbidden-subgraph exact Razborov 2-path bound (`exact_razborov_twoPath_bound`), 2-step relay closure of `O_v` and `I_v` under `¬TC` (`relay_mem_outN_of_not_tc`, `relay_mem_inN_of_not_tc`), unconditional `CH(3)` for `¬TC` with a sink in every `O_u` (`ch3_of_not_tc_sink_in_outN`, `literal_CH3_of_not_tc_sink_in_outN`, `exists_tc_or_sinkless_outN_of_least3`), exact `√|I_x|`-weighted Sullivan-2 and unconditional `CH(3)` without transitive triangles (`sqrt_sullivan2_exact_identity`, `ch3_of_no_transitiveTriangle`, `literal_CH3_of_no_transitiveTriangle`), `¬OutPend` monotonicity (`outN_inter_nonN_mono_of_not_outPendant`), reduces full literal `CH(3)` via the $C_4[H]$ blowup to `Psi2ArcUnweighted` and its 4-state automaton dual (`literal_CH3_of_psi2Arc_unweighted`, `psi2Arc_of_automatonDual`, `literal_CH3_of_automatonDual`, closing Eulerian, sink-in-$O_u$, and factor-1 unconditionally), and bridges general 2-free `Forward-Sullivan` (`2 |O_v| ≤ |I_v| + |N^{++}_v|`) directly to full literal `CH(3)` (`ch3_of_forwardSullivan_threeFree`, `literal_CH3_of_forwardSullivan`, `secondOutN_eq_nonN_of_shortReturnComplete`), and completes the **unconditional Single-Forbidden-Subgraph Razborov Theorem** (`Maximal 3-free ∧ ¬TC ⟹ ¬OutPend ∧ ¬InPend ∧ CH(3)`) for all finite $n$ (`common_witness_in_outN`, `common_witness_in_inN`, `exists_inSplit_of_outPendant`, `no_twoVertex_inSplit_of_local_free`, `oneVertex_inSplit_of_hit_and_miss`, `oneVertex_outSplit_of_hit_and_miss`, `dominates_cycle_of_two_hits_adj`, `dominated_by_cycle_of_two_hits_adj`, `hasPiece4_of_oneVertex_inSplit`, `piece4_spawns_two_inSplits`, `exists_z_of_oneVertex_inSplit`, `no_piece4_of_local_free`, `not_pendants_of_shortReturnComplete_not_tc`, `ch3_of_shortReturnComplete_not_tc`, `literal_CH3_of_shortReturnComplete_not_tc`, `exists_tc_of_least3`), lifts these results via `C_{3L+1}(1..L)` substitution to the sharp real-weighted inequality $3\,w(O_v) + w_v \le W$ (`sharpWeighted_ch3_of_shortReturnComplete_not_tc`, `sharpWeighted_ch3_of_fourFree`, `sharpWeighted_ch3_of_no_transitiveTriangle`), exposes the **100% modularly prime extreme-point weighted target `LeastSharpWeightedCH3`** (`literal_CH3_of_no_leastSharpWeighted3`, `no_nontrivial_module`, `no_twins`, `tight_card_ge_n_sub_one`, `stronglyConnected`, `exists_tc`, `exists_fourCycle`, `exists_transitiveTriangle`, `exists_inLoad_lt_outLoad`, `anatomy_summary`, alongside the tight unweighted `anatomy_q3_of_least3` with $3r - 1 \le n \le 3r$, $n \ge 26$), and proves the **Prime Modular Dichotomy & 2-Subgraph Razborov Theorem WITHOUT `¬TC`** (`tc_witness_back`, `tc_tt_modularity`, `claimA1`, `claimA2`, `tc_tt_uniform_of_prime`, `tc_splitter_oneHop`, `tc_link1_propagate`, `prime_dichotomy_not_pendants`, `sharpWeighted_ch3_of_shortReturnComplete_not_pendants`, `ch3_of_shortReturnComplete_not_pendants`, `literal_CH3_of_shortReturnComplete_not_pendants`, upgrading both `LeastSharpWeightedCH3.exists_pendant` and `exists_pendant_of_least3` to force BOTH `TC` AND `InPend ∨ OutPend`). [The exact cycle sum](CH3Capstone.md#9-exact-cycle-sum-and-an-unweighted-maximal-obstruction) and [RazborovIncidence](DirectCH/RazborovIncidence.lean) refute the universal negative-cycle premise of `literal_CH3_of_razborov_neg_cycle`.

**[Continuous-price layer-cake credit, 4-free cheap core, and non-Eulerian `CH(3)`](PriceCore.md).** [PriceCore](DirectCH/PriceCore.lean) bridges [EchoLiteral](DirectCH/EchoLiteral.lean) with [MultiResidualBCCT](DirectCH/MultiResidualBCCT.lean): it proves the universal two-weight `EC/CE` layer-cake credit (`ec_layerCake_credit`, `ec_credit_global`) and continuous `K = ∅` lemma (`both_quote_gt_one_forces_ce`), proves that the cheap core $D_{<1} = \{h_{ij} g_{ji} < 1\}$ is unconditionally 4-free and inherits weighted 3-fold Seymour (`cheapCore_fourFree`, `cheapCore_threeFold_seymour`, `cheap_twoStep_disjoint_backHigh`), proves weighted and literal Eulerian `CH(3)` plus equitable 2-block non-Eulerian `CH(3)` via weighted `SNC` (`weighted_CH3_of_eulerian`, `literal_CH3_of_eulerian`, `weighted_CH3_of_equitable_twoBlock`), and constructs the unconditionally admissible harmonic-mean split `H = 2uw/(u+w)` (`harmonic_laws_exist`, `literal_CH3_of_harmonic_split`).

**[Independent prices on opposite paths](EchoMixed.md).** [EchoLiteral](DirectCH/EchoLiteral.lean) gives a signed score test for literal CH at $n\le3r$. A score above $-2n$ suffices on the input. A separate test for minimal shifted failures allows opposite changes in both weight vectors. The [exact checker](check_echo.py) exhibits two sign repairs. Existence of a suitable split in general remains open.

**[Square diagonals at cutoff three](DiagonalRepair.md).** [DiagonalLiteral](DirectCH/DiagonalLiteral.lean) proves the literal bound at $n\le3r$ if a single set of size at most $n/\sqrt8$ meets both diagonals of each directed square. A fractional cover of cost at most $207n/614$ also suffices. [DiagonalCore](DirectCH/DiagonalCore.lean) gives a separate three-fold Seymour test using balls in subgraphs, via a version of multi-residual BCCT that needs one fewer layer in the extension.

**[Explicit degree bound at cutoff three](DuplexDegree.md).** [DuplexDegree](DirectCH/DuplexDegree.lean) proves the literal cycle bound whenever $r>0.342699(n-1)$ and the corresponding weighted outdegree theorem. [DuplexRaise](DirectCH/DuplexRaise.lean) and [DuplexCap](DirectCH/DuplexCap.lean) limit every selected row by changing the prices on its well-covered exterior. There is no indegree assumption. The range down to $1/3$ remains open.

**[Independent triples at cutoff three](ForkLiteral.md).** [ForkLiteral](DirectCH/ForkLiteral.lean) proves the literal cycle bound for constant outdegree $r>0$, $0<n\le3r$ and independence number at most three. An irregular version tests indegrees only at vertices with outdegree above $r$. A quantitative form counts independent triples that extend to four-sets.

**[Overlapping independent four-sets](QuarterThree.md).** [QuarterThree](DirectCH/QuarterThree.lean) extends the constant-outdegree result to graphs where no two independent four-sets share a triple. No assumption on common nonneighborhoods is needed.

**[Common nonneighbors at cutoff three](PoolSides.md).** [PoolSides](DirectCH/PoolSides.lean) proves the literal bound for constant outdegree if, at each independent triple, the numbers $a,b,c$ of vertices adjacent to just one specified member satisfy $3a\le 2(b+c)+4$ in every order. The global version allows imbalances to offset each other and places no cap on the number of extensions.

**Uniform bound for all positive degrees.** [`girth_add_ten`](DirectCH/RadiusGirth.lean) proves a directed cycle of length at most $\lceil n/r\rceil+10$. The [proof guide](RadiusGirth.md) gives the weighted two-level outdegree bound and the estimate on the growth of every forward ball up to half the cutoff.

**[Local cycle conditions at cutoff three](WheelThree.md).** For $n\le 3r$, [WheelThree](DirectCH/WheelThree.lean) proves the literal cycle bound if deleting the same $k$ vertices from every outgoing neighborhood makes each acyclic and $k^2<n+2k$. It also gives a version requiring only short cycles to be hit, without an indegree assumption.

[WheelPair](DirectCH/WheelPair.lean) proves that any counterexample at three needs **two vertex-disjoint directed cycles**, each inside an outgoing neighborhood. In fact every shortest such cycle has a disjoint partner. [Proof](WheelThree.md#pairwise-intersection-is-enough).

[RimSquare](DirectCH/RimSquare.lean) forces **at least $k$ such disjoint cycles** for positive $k,b$ whenever $nk<2^b$ and $((30+488b)kb)^2\le n$. The [proof by averaging parent covers](RimSquare.md) gives growth $\Omega(\sqrt n/\log^2 n)$. The [fourth-root bound](RimGrowth.md) can have a lower threshold for small $k$ and also gives CH(3) tests using the actual shortfalls or a fractional cover of the cycles. [Overlapping rows](RimOverlap.md) can force an unbounded gap between integral and fractional discounts.

**[Sparse sets meeting cycles](RankThree.md).** [RankThree](DirectCH/RankThree.lean) proves the literal bound for $n\le3r$ when a set spanning at most $n^2/165$ arcs meets every directed cycle of length at most 82. An independent set need only meet the cycles of length at most 46.

**[Dense sets meeting cycles](DenseThree.md).** [DenseThree](DirectCH/DenseThree.lean) proves the literal bound for $n\le3r$ if a tournament meets every directed cycle. The quantitative bound also applies to sets with missing pairs and forces cycles among the external successors of a single center.

**[Two outgoing layers](LayerThree.md).** [LayerThree](DirectCH/LayerThree.lean) proves the literal bound for $n\le3r$ if some nonempty set $Y$ spans fewer than $|Y|$ arcs and the vertices reached from $Y$ in one or two steps outside $Y$ induce an acyclic graph. For strongly connected $Y$ of size at least two, fewer than $3|Y|/2$ arcs suffice.

**The one-unit indegree theorem at cutoff three is proved.** [`literal_CH3_near_regular`](DirectCH/ContactClosure.lean) gives a directed cycle of length at most $\lceil n/r\rceil$ whenever $n\le 3r$, $\delta^+\ge r$ and $\delta^-\ge r-1$ for positive $n,r$. [Proof guide](ContactClosure.md) includes the classification of prime expanding equality graphs and the argument excluding a least exception. The general conjecture remains open in this capstone.

[Independent positive prices](ContactClosure.md#independent-positive-prices-in-place-of-an-indegree-bound) suffice in place of the indegree requirement. [ContactWeighted](DirectCH/ContactWeighted.lean) gives the shifted inequality for every nonnegative test weighting. In particular, $2d^+(i)+d^-(i)\ge n-1$ at every vertex suffices.

[Equality and uniqueness](ContactRegular.md) classifies the extremal 3-free graphs at $n=3r+1$ with both minimum degrees at least $r$. They are exactly the recursive substitutions into tight intervals with equal class sizes. [ContactSaddle](DirectCH/ContactSaddle.lean) also proves uniqueness of both shifted probability solutions under the positive weak law.

[Allowing zero prices](ContactZeros.md) rules out a first shifted failure at cutoff three whenever a nonzero weak law exists on any support. [The literal bound](DirectCH/ContactZeros.lean) also follows directly when the unpriced successors of each priced vertex induce an acyclic graph.

[Pruning two families of paths](PathPrune.md) gives a weighted inequality for two compatible selections of ordered nonedges. At order $3r$ and constant outdegree $r$, a counterexample would have at least half a unit of total matching shortfall per low-indegree vertex. [PathFirst](DirectCH/PathFirst.lean) connects the open upper bound on the row deficits directly to cutoff three.

[The joint pruning inequality](PathContest.md) retains the excluded arcs and the disjointness of opposite targets at real vertex weights. On a completed prime graph at order eleven, each restriction alone lowers the certified cost from 2,536 to 2,272 against a maximum saving of 2,278. [PathContest](DirectCH/PathContest.lean) gives the corresponding sufficient condition for literal CH at three.

[Two prices on a path](PathCubic.md) prove an unconditional bound at cutoff three. In a 3-free digraph some vertex has outgoing weight at most $0.342702$ times the weight of all other vertices. [PathDegree](DirectCH/PathDegree.lean) gives the corresponding integer cubic test and the literal cycle bound for $r>0.342702(n-1)$, without any indegree hypothesis.

**[Uniform improvement over the cubic](CubicSeparation.md).** For the root $b$ of $2b^3-7b^2+8b-2=0$ in $[0.342,0.343]$, [CubicExclusion](DirectCH/CubicExclusion.lean) proves that some fixed $\eta>0$ gives the literal cycle conclusion for $r>(b-\eta)(n-1)$. It also proves the improved weighted bound. The proof uses two price changes and three disjoint sets of forbidden targets. The improvement is too small to change the displayed six-decimal threshold.

[Outgoing arcs on short cycles](ShortArc.md) transfers every degree coefficient $c$ to all loopless digraphs. In oriented graphs of minimum outdegree $r$, some vertex has at least $2(r-c(n-1))$ outgoing arcs on triangles. [ShortArcOriented](DirectCH/ShortArcOriented.lean) proves the weighted theorem and the equivalence at $c=1/3$ to literal CH at cutoff three.

[Matching positions on closed walks](CycleTransport.md) gives an all-cutoff test. The two marginal errors over all internal separations on $(q+1)$-walks must total at least $2n(1+qr-n)$ in any $q$-free graph of minimum outdegree $r$. [SquareClose](DirectCH/SquareClose.lean) proves the literal bound when a symmetric assignment to opposite arcs of squares has total squared error below $n$ at $n\le3r$.

[Cyclic lists](RankProfiles.md) give a sharp rank inequality for every prescribed walk length. [RankLiteral](DirectCH/RankLiteral.lean) proves literal CH under a bound on exits outside the next list, including cyclic classes assembled from ordered blocks. The lists may overlap.

[Nonedges linked by two steps](AdaptiveDensity.md) must number more than $5r^2/4$ unordered pairs in every 3-free digraph of minimum outdegree $r>0$. [AdaptiveDensity](DirectCH/AdaptiveDensity.lean) proves the weighted bound on every nonempty support. In particular the literal cycle conclusion follows whenever the number of arcs $m$ satisfies $4m+5r^2\ge2n(n-1)$.

The proof builds on two shorter bounds. [LinkedGaps](LinkedGaps.md) minimizes the price of linked pairs, and [GapDensity](GapDensity.md) combines the forward and reverse path estimates at a minimum for all nonedges.

[The prime-reduced deficit nonedge program](FracDomNonedge.md) lifts this fractional-domination nonedge bound to the exact all-cutoff threshold $q(q-2)$ (upgrading $5/2$ to $3$ at cutoff three) via the unconstrained $C^1$ functional $F_q(D,x)=x^\top E x + q(q-2)\sum_v(1-(A^\top x)_v)_+^2\ge q(q-2)$. [`FracDomNonedge`](DirectCH/FracDomNonedge.lean) proves direct implication to full literal `CH.CaccettaHaggkvistConjecture` (`literal_CH_of_deficitFDN`, `literal_CH_of_fracDomNonedge`), the sharp finite-$n$ bound $x^\top E x\ge q(q-2)n/(n-1)$ (`fracDomNonedge_sharp_of_deficitFDN`), exact modular substitution closure (`deficitFDN_subst`, reducing minimal counterexamples to prime graphs), arbitrary one-way cut closure, support minimality, Euler–Lagrange vertex-deletion cancellation (`deficitFDN_vertex_delete_cancel`), the 3-line `SEYMOUR-IN-U*(q)` KKT dual bridge (`fracDomNonedge_of_seymourDual`), the $z=x+\mu$ equalization bound (`fracDomNonedge_z_equalized_bound`), and an unconditional 6-line proof of sharpened `ONE-VEC-CH(3)` on every finite 4-free digraph (`fourFree_oneVecCH_q3_sharp`, `oneVecCH_q3_of_fourFree`). [Exact checks](check_frac_dom_nonedge.py)

**[All-$q$ quadratic-hinge framework, 1-vertex `LEVEL-BI-SEYMOUR(q)`, and exact LP Farkas dual](QuadHinge.md).** [`QuadHinge`](DirectCH/QuadHinge.lean) proves that the all-$\tau$ master inequality $q(q-2)\tau^2\le w^\top E w + q(q-2)\sum_v h(\tau; i_v, w_v)$ (equivalent to single-slice `HingeCH` at $\tau=W/q$ via one universal sink/source, `quadHinge_of_hingeCH`) implies `FracDomNonedge` and full literal `CH` (`literal_CH_of_quadHinge`), satisfies pure finite cut duality, modular substitution, one-way cuts, DAGs, and $q=2$, and reduces via zero-calculus KKT (`quadHinge_min_kkt`, `quadHinge_biSeymour_master_le`, `quadHinge_nonEdge_conservation`) to the 1-vertex Seymour inequality `LevelBiSeymour(q)` (`literal_CH_of_levelBiSeymour`, `literal_CH_of_levelBiSeymourStrict`), proved unconditionally for all DAGs across the exact $\alpha\ge(q-2)/(q-1)$ threshold (`levelBiSeymourAlpha_of_acyclic`) and for every `BiSeymourPack` graph (`levelBiSeymourStrict_of_biSeymourPack`). Via the uniform $V\times\mathrm{Bool}$ blowup (`levelBiSeymourAlpha_of_monotoneBiSeymour`), full literal `CH` reduces to the pure-matrix LP Farkas dual `MonotoneBiSeymourFarkasDual` on bipartitions $V=S\sqcup T$ (`literal_CH_of_farkasDual`).

**Realizability-free `CUT-FREE BI-SEYMOUR(q)`, unweighted 2-step `CH(3)` reduction, and all-$q$ `SubsetDeficit`.** [`BiSeymour3Free`](DirectCH/BiSeymour3Free.lean) sharpens `MonotoneBiSeymourFarkasDual` to the realizability-free all-$q$ target `CutFreeBiSeymourFarkasDual` ($0\le\lambda\le\frac{q-2}{q-1}p_S$, exact primal penalty $\frac{q(q-2)}{q-1}\mathbf{1}_{v\in S}((A^\top w)_v-\tau)_+$, `literal_CH_of_cutFreeBiSeymourFarkasDual`, `cutFreeBiSeymour_primal_of_farkasDual`), closing both one-way cut boundaries for all $q\ge3$ (`cutFreeBiSeymourFarkasDual_of_no_T_to_S`, `cutFreeBiSeymourFarkasDual_of_no_S_to_T`), singleton $S=\{s\}$ with $E_s=\emptyset$ (`cutFreeBiSeymourFarkasDual_q3_of_singleton_no_nonEdge`), and singleton $T=\{t\}$ with $E_t=\emptyset$ unconditionally for all $q\ge3$ (`cutFreeBiSeymourFarkasDual_of_singleton_T_no_nonEdge`). At $q=3$, independent-set blowup reduces full literal `CH(3)` (`CaccettaHaggkvistFixedQ 3`) to purely unweighted `w ≡ 1` 2-step `BiSeymour3FreeUnweighted` (`N^{++} ∪ N^{--}`, `literal_CH3_of_biSeymour3FreeUnweighted`), while for all $q\ge3$ it proves the exact `u`-eliminating collapse `levelBiSeymourStrict_collapse` and the `OAI`-style arc-deletion theorem `allQ_subsetDeficit_of_arcMinimal` for $(q-2)$-fold Seymour.

**Shadow-clone gadget bounds, `NO-O-TO-I SEYMOUR`, and unconditional singleton-$T$ closures.** [`NoOtoISeymour`](DirectCH/NoOtoISeymour.lean) lifts `OAI` to exact 2-step real-weighted Seymour and forward duals `𝒮⁺(D)` for arbitrary oriented graphs (`weighted_secondOutLoad_real`, `seymourForwardDual_oriented`), proves via a 1-vertex shadow-clone gadget that every subset `S ⊆ inN D x₀` admits `r ∈ 𝒮⁺(D)` with `r(S) ≤ r(I_D(S) \ S)` (`exists_seymourForwardDual_le_inN_of_commonOut`, yielding `r(b) ≤ r(I_D(b))` for every non-sink `b`), closes `NoOtoISeymourDual` unconditionally whenever `|E| = 1` with `x → O` (`noOtoISeymourDual_of_singleton_E_outToO`) or `r(I_x ∩ O) ≤ r(x)`, and reduces singleton $T=\{t\}$ (`CutFreeBiSeymourFarkasDual q D (· ≠ t)`) with arbitrary $E_t$ and zero `CH(q)` induction directly to `NoOtoI` on $D-\{t\}$ for all $q\ge3$ (`cutFreeBiSeymourFarkasDual_of_singleton_T_allQ_of_noOtoI`, `cutFreeBiSeymourFarkasDual_q3_of_singleton_T_of_noOtoI`, closing `|E_t| = 1` with `x → O_t` and sink non-neighbors unconditionally).

**Direct all-$q$ $k$-fold Seymour chain & unblown-up submodular $\Psi_q$ single-leaf closure.** [`AllQFoldSeymour`](DirectCH/AllQFoldSeymour.lean) establishes the direct 3-line bridge from `KFoldSeymour q` ($\exists v,\, q|N_1^+(v)|\le|R_{\le q}(v)|$ on $q$-free digraphs; unconditional at $q=2$ via `kFoldSeymour_q2` from `OAI`, and at $q=3$ reading $|N^{++}(v)\cup N^{+++}(v)|\ge 2|N^+(v)|$) to full literal `CH.CaccettaHaggkvistConjecture` (`literal_CH_fixedQ_of_allQFoldSeymour`, `literal_CH_of_allQFoldSeymour`), lifts unweighted `KFoldSeymour k` to arbitrary real weights $w\ge0$ via independent-set blowup (`kFoldSeymour_natWeighted_of_unweighted`, `kFoldSeymour_realWeighted_of_unweighted`), proves submodularity (`psiQ_submodular`) and the exact integer telescoping identity (`psiQ_step_identity`: $\Psi_k(X^+)+(k-1)|X^+\setminus X|=\Psi_k(X)+|X^{+k}\setminus X^+|$) for $\Psi_k(X)=\sum_{j=1}^{k-1}|X^{+j}\setminus X|$, generalizes `OAI`'s arc-deletion subset deficit to all $(q,k)$ (`kFold_subsetDeficit_of_arcMinimal`), and reduces full literal `CH` directly (without transitive blowups, `QuadHinge`, or bipartitions) to the single purely combinatorial submodular drop leaf `PsiQNoStrictDrop q q` (`kFoldSeymour_of_psiQNoStrictDrop`, `literal_CH_fixedQ_of_psiQNoStrictDrop`, `literal_CH_of_psiQNoStrictDrop`).

**All-$k$ Multi-Residual BCCT & unconditional $(2k-2)$-free $k$-fold Seymour.** [`MultiResidualBCCT`](DirectCH/MultiResidualBCCT.lean) generalizes the BCCT downward-induction proof of Seymour's Second Neighborhood Conjecture ($k=2$) to every $k\ge2$: for every saturated reflexive oriented extension $H\supseteq D^{\le k-1}$, the $k-1$ residuals $R^{(i)}_v=\bigcap_{w\in N_D^{\le i,-}[v]}H_w$ satisfy $\sum_{i=1}^{k-1}\Phi_{\Psi_k}(R^{(i)})\le(k-1)\Phi_{\Psi_k}(H)$ (`multiResidual_bcct`, via a single symmetric tournament pair injection `tournament_pair_bound` and $(k-1)$-fold Hall matching + `psiQ_submodular` in the induction step). For every $(2k-2)$-free digraph, $D^{\le k-1}$ is oriented (`closedExt_base_of_twoKSubTwoFree`) and every expanded residual $(R^{(i)})^{\le i}$ stays a valid extension (`residual_expand_closedExt`), closing `PsiQNoStrictDrop (2 * k - 2) k` unconditionally (`psiQNoStrictDrop_twoKSubTwoFree`). This proves `KFoldSeymour k` (`kFoldSeymour_of_twoKSubTwoFree`), real-weighted `k * outLoad D w v ≤ reachLeLoad D k w v` (`kFoldSeymour_realWeighted_of_twoKSubTwoFree`), and $n\ge k\delta^+(D)+1$ (`order_ge_of_twoKSubTwoFree`) for all $k\ge2$ — in particular closing full weighted 3-fold Seymour $|N^{++}(v)\cup N^{+++}(v)|\ge 2|N^+(v)|$ on every 4-free digraph and narrowing the literal `CH(3)` leaf `PsiQNoStrictDrop 3 3` to the single girth step from 4-free to 3-free.

- The module uses mathlib, `LeanCH.BR.CH.Conjecture`, the vendored OAI second-neighborhood theorem, the finite minimax theorem in `LeanCH.BR.BRFiniteDual`, and the weighted and two-vertex Seymour results in `checkpoints.shen_extension.TiedDual`.
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`-checked), 0 `sorry`, 0 `native_decide`, CI-strict clean.

## Local choices of shifted rows

[Selectors](Selectors.md) gives a common matrix certificate for the shifted inequalities. For each row allow a walk of at most $q-2$ steps. The sum of the minimum allowed scores on an entrywise nonnegative Gram matrix is nonpositive exactly when a single row-stochastic matrix works for all such tests. [SelectorRadius](DirectCH/SelectorRadius.lean) proves closure under complete substitutions and the implication to literal CH. The universal test remains open.

[SelectorFibers](DirectCH/SelectorFibers.lean) handles every 3-free graph with a sink in each nonempty outgoing neighborhood, including repeated choices. [SelectorPacking](DirectCH/SelectorPacking.lean) covers interval circulants of every order above $qr$. [SelectorBlocks](DirectCH/SelectorBlocks.lean) allows partial joins. The [six-cycle](DirectCH/SelectorSix.lean) separates immediate successors from the longer walk test at five. The [27-vertex integer certificate](check_selector27.py) works despite a cyclic outgoing neighborhood without a sink.

## Support of the correction in the shifted form

[Unit-capped nonedge thinning](NonedgeThinning.md) would imply literal CH if proved on every strongly connected $q$-free graph for $q\ge3$. [ThinningDual](DirectCH/ThinningDual.lean) proves the equivalence between a single matrix $0\le W\le E$ for all signed prices and the vector inequality with no sign restrictions. [VectorPacking](DirectCH/VectorPacking.lean) constructs this matrix on every interval circulant with $n\ge qr+1$. [BrownianThinning](DirectCH/BrownianThinning.lean) constructs it for every bipartite orientation at $q=3$.

[CriticalBCCT](DirectCH/CriticalBCCT.lean) proves girth preservation of the BCCT residual expansion and strict weighted non-saturation in both directions on a first fractional obstruction at three. [MixedExample](DirectCH/MixedExample.lean) refutes **both** unrestricted mixed-neighborhood hypotheses in that module. The example is 3-free, has 13 weighted vertices and lifts to 5,388 unweighted vertices. Its degrees vary. See [the restricted degree problem](NeighborhoodWeights.md).

[Comparing row shortfalls](EnergyDescent.md#an-obstruction-and-its-repair) repairs a sharp failure of plain signed descent. Lean proves both impossibility of the original direction and nonnegativity of the corrected scalar test on the same prime eleven-vertex graph. The vector result at three extends to [partitions with partial joins](EnergyDescent.md#a-partition-need-not-consist-of-modules).

[Signed descent and vector bounds](EnergyDescent.md) prove the nonedge-only slice at three for orientations of triangle-free graphs and for arbitrary modular substitutions with interval circulants. For the scalar problem a signed direction now permits elimination using only the children at its positive entries. This proves the corrected scalar test on the ten-vertex obstruction.

[Nonedge energy](NonedgeEnergy.md) gives a two-price sufficient condition for full CH. If $x,z\ge0$ and $Ax\ge(J-I)z$, ask that the sum of $x_i x_j$ over ordered nonedges be at least $q(q-2)((\sum z_i)^2-\sum z_i^2)$. Lean proves this on interval circulants of every order $n\ge qr+1$ and proves closure under arc deletion and modular substitution. A separate equivalence reduces the original fractional condition to signed tests on strongly connected graphs.

[Signed tests at proportional shifts](AlignedShifts.md) give an exact equivalence on initial segments of orders for every $q\ge3$. It suffices to use the binary adjacency, signed prices with nonnegative products on nonedges, and only shifts $t=\lambda W$ with $\lambda^2+1\le q\lambda$. The vector form holds for every oriented graph at both endpoints and throughout the interval if there is a sink or a universal source.

[A prime ten-vertex example](NonedgeSPN.md) rules out restricting the nonnegative part of the minimized shifted form to nonedges, even on maximal strongly connected 3-free graphs. [Lean](DirectCH/NonedgeSPN.lean) proves that under the unit cap exactly three adjacent pairs are necessary and sufficient on this graph. Ordinary SPN and the unit-cap question at $q\ge3$ remain open.

[One correction per orthant](NonedgeSPN.md#one-cut-per-orthant) settles the signed rank-one part of the unit-cap question exactly. On any fixed nonnegative matrix, these tests throughout its fractional box are equivalent to the nonnegative scalar tests there. [Lean](DirectCH/UnitCap.lean) also proves that on initial segments of orders at any cutoff $q\ge3$, it suffices to check strictly positive vectors on the binary adjacencies.

[An 8-vertex oriented refutation and the $t=W$ slice program](SliceNonedgeSPN.md) resolves the simultaneous unit-cap question negatively even at $q=2$: on a strongly connected 27-arc oriented graph (unique nonedge $\{1,2\}$), an exact integer rank-2 witness proves no single $0\le N\le J-I$ works across all orthants simultaneously (`exists_not_simultaneous_unitCap_q2_n8`). In contrast, nonedge-only SPN on the $t=W$ slice $M_{\Phi_q}(D)=(J-qA)^\top(J-qA)-I\in\mathrm{PSD}+\mathrm{NE}_{\ge0}$ remains unobstructed across all tested $q\in\{2,3,4,5\}$ and implies full literal CH (`literal_CH_of_sliceNonedgeSPN`). [Lean](DirectCH/SliceNonedgeSPN.lean) proves the exact all-$q$ rank-1-negative parametric identity $M_{\Phi_q}=(J-\lambda I-qA)^\top(J-\lambda I-qA)+\lambda q E+(\lambda q-1-\lambda^2)I-\lambda(q-2)J$, closing the mean-zero subspace $\mathbf1^\perp$ unconditionally with gap $q^2/4-1$, closing every oriented graph admitting a signed reverse equalizer $(\lambda I+qA^\top)a=c\mathbf1$ past the scalar gap (including all $r$-in-regular graphs with $(n-3r-1)^2\ge n-1$ at $q=3$), closing all oriented graphs at $q=2$, and proving pure PSD ($N=0$) on all transitive tournaments $T_n$ for all $q\ge2$. [Exact checks](check_slice_nonedge_spn.py)

## A binary matrix test for literal CH

The [least-support arguments](LeastSupport.md) retain both minimality assumptions at every order. Lowering the cutoff forces cycles through heavy sets. Lowering the order constrains signed changes of weights and forces $\det(-A)<0$, hence a strict excess of spanning covers with an odd number of directed cycles.

At cutoff three, [the heavy-pair and weighted Seymour arguments](LeastSupport.md#two-prices-at-cutoff-three) bound the number of vertices carrying a large price and quantify how far apart the two inverse price vectors must be.

For a [least strict shifted failure](ShiftedBanks.md), the inverse of $I+qA-J$ is nonnegative and strictly positive off the diagonal. At cutoff three, one distribution on nonadjacent pairs captures at least $1/3+1/(9m)$ of every inverse column in expectation on the intermediate vertices of opposite two-step paths.

[`literal_CH_iff_inverse_mass`](DirectCH/ExactSupport.lean) reduces the full conjecture to $\mathbf 1^{\mathsf T} A^{-1}\mathbf 1>q$ on maximal $q$-free graphs of order at least $2q+3$ with both minimum degrees at least two, invertible binary adjacency $A$ and strictly positive row and column sums of its inverse. The [proof](InverseMass.md) gives exact unit loads in both directions and forces heavy pairs onto common shortest cycles. The scalar inequality in general remains open.

[`literal_CH_of_small_principal_rank`](DirectCH/BlockCovers.lean) handles signed matrix bounds. In particular, literal CH holds at any graph order if every family of vertex-disjoint cycles covers at most $2q+2$ vertices.

## Weighted degree products at every cutoff

**Unconditional range.** [`mSubFracCopos_le_twice_add_two`](DirectCH/DoubleBoundary.lean) proves the full fractional matrix condition for every $q\ge3$ and $2\le m\le 2q+2$. The proof proceeds by [spacing through $2q$](CycleExterior.md), [degree excess at $2q+1$](BoundaryChains.md) and [two shortest cycles and singleton chains at $2q+2$](TwoCycleBoundary.md).

[`SharpTwo`](DirectCH/SharpTwo.lean) proves literal CH through degree two at all cutoffs and rigidity at the sharp order. [`literal_CH_of_successor_cover`](DirectCH/SuccessorCover.lean) handles arbitrary degree when at most $2q+2$ sets of $r$ successors suffice for all tails, with $q=\lceil n/r\rceil$.

[`ExteriorOrder`](DirectCH/ExteriorOrder.lean) proves endpoint degree estimates at arbitrary orders. At order $2q+3$ the full fractional inequality holds under minimum outdegree or indegree at least three. Every $q$-free graph at this order has a vertex of outdegree at most two and a vertex of indegree at most two.

[`frac_iff_degreeProduct`](DirectCH/PairedCuts.lean) proves that for each $q\ge3$, fractional copositivity through order $M$ is equivalent to the following test on every $q$-free graph of orders $2$ through $M$. For all positive vertex weights $w,r$, some $i,j$ satisfy

$$
q^2 w(N^+(i))\,r(N^-(j))\le (\sum r-r_i)(\sum w-w_j).
$$

A first critical obstruction violates this at every pair, yet each proper induced subgraph with at least two vertices passes. This forces a strict weighted bound on an individual vertex crossing every such cut. The universal case remains open. [Proof and linear alternatives](PairedCuts.md) · [Exact certificate checks](check_degree_product.py)

[`literal_CH_of_maximal_arcTest`](DirectCH/ArcCoupling.lean) gives a sufficient condition using the head and tail marginals of one distribution on arcs of a maximal $q$-free graph. Before completion the allowed pairs must account for graph distance. [Minimax, the packing construction and two exact controls](ArcCoupling.md)

## Shortest-cycle partitions

At cutoff three, [the square count](SquareFamily.md) forces more than $17nr^3/168$ directed four-step returns in a counterexample with $n\le3r$. [`literal_CH3_of_sparse_squares`](DirectCH/SquareReturns.lean) also handles any such order when iterated deletion of opposite pairs with at most $17r^2/168$ ordered rotations exhausts the pairs.

[`no_disjoint_cycles`](DirectCH/DisjointClosure.lean) excludes two disjoint directed $(q+1)$-cycles in a maximal critical obstruction of order $2q+2$. The [full proof at this order](TwoCycleBoundary.md) handles intersecting cycles by matching cubic vertices to distinct singleton chains.

[`literal_CH_of_cycle_partition`](DirectCH/CyclePartition.lean) proves literal CH for any number of cycles of length $q+1$ partitioning the vertices under three local conditions on contacts between distinct parts. At most $q+2$ arcs go from one part to another. [Conditions, the interval count and proof](CycleContacts.md)

## Indegree deficits and common successors

[Common-successor cuts](ArcBoundaries.md) give the triangle bound for every positive minimum outdegree, with no indegree assumption, if the minimum outdegrees inside the common successors of the two endpoints average at most one over the arcs. The [proof](DirectCH/ArcBoundary.lean) combines transitive-triple cancellation with the Seymour deficit theorem. It also gives a sufficient mean growth test at every cutoff.

[Tied neighborhoods](TiedNeighborhoods.md) give an all-orders case of literal CH at cutoff three. Suppose the outdegrees are at least $r$ and the indegrees at least $r-1$. Restrict to vertices with outdegree $r$ and indegree $r-1$. It suffices for every incoming neighborhood there to be acyclic, or for every outgoing neighborhood there to be a tournament. [Lean](DirectCH/TiedClosure.lean) uses the subset expansion law to force a uniform price and an incompatible count of all incoming loads.

[The recursive extension](TiedNested.md) allows arbitrary levels of substitution into tight interval circulants on that tied set. Only the leaves need one of the two neighborhood conditions. [TiedLift](DirectCH/TiedLift.lean) proves that the labels on positive-price vertices extend to an interval projection of the full graph. [TiedPartition](DirectCH/TiedPartition.lean) derives a smaller near-regular failure inside one class, and [TiedNested](DirectCH/TiedNested.lean) completes the induction.

[The prime reduction](TiedNested.md#what-a-general-failure-would-give) shows that a failure under the degree bounds alone would force a prime 3-free graph with a positive, exactly balanced expanding law and no tight interval labelling. [TiedQuotient](DirectCH/TiedQuotient.lean) proves preservation of equality and expansion on passing to the quotient. [ContactClosure](DirectCH/ContactClosure.lean) excludes every such exception.

[Two positive laws](Contact.md) shows that a least prime exception must have strictly positive expanding laws in both directions with simultaneous cut inequalities. A factor-two charge on missing two-step routes eliminates all interior gaps in an interval quotient of the reverse support. [ContactPrimitive](DirectCH/ContactPrimitive.lean) uses recursive lifting to exclude even one zero coordinate of the reverse law.

[Forced balance](ContactBalance.md) proves that the two laws coincide. Simultaneous arc deletion gives equal incoming, outgoing and missing mass at every vertex. [ContactSinks](DirectCH/ContactSinks.lean) then forces the tight interval whenever the graph contains a cycle of local sink choices.

[One expanding probability](ExpandingProbability.md) gives $p(S)\le p(N^-(S)\setminus S)$ simultaneously for all subsets of every incoming neighborhood of an oriented graph. At a first shifted failure with essential arcs at cutoff three, the same distribution sees more than a third of every nonzero mixture of forward and reverse weak loads on a vertex and its nonneighbors, in expectation.

[`literal_CH3_of_total_deficit`](DirectCH/SeymourReach.lean) proves the literal ceiling bound for every positive degree when \(n\le 3r\) and
\[
\sum_v \max(0,r-d^-(v)) < 4+2(3r-n).
\]
For a possible counterexample let \(L=\{v:d^-(v)<r\}\). [`extend_from_low`](DirectCH/SeymourExpansion.lean) proves that **every proper set containing \(L\)** has two distinct vertices with a common successor outside it. If all indegrees are at least \(r-1\), [`near_regular_structure`](DirectCH/SeymourSupport.lean) also forces \(n=3r\), at least five vertices in \(L\), and two distinct arcs from one member of \(L\) to other members. [Proof, walk projections and remaining cases](SeymourDeletion.md#total-indegree-deficit-and-common-successors)

Part 22 proves `SeymourDeletion.order_of_at_most_one_low_indegree`. Every 3-free graph of minimum outdegree at least \(r\ge1\) with at most one indegree below \(r\) has at least \(3r+1\) vertices. More generally, for \(F=I+2A+A^\top-J\), if a positive reverse price \(b\) gives every retained column margin at least \(b(K)\), a probability \(z\) supported outside the deleted set \(K\) satisfies \(Fz=\mathbf1_K\). [Proof and sharpness examples](SeymourDeletion.md)

## All-radius deletion and pruning

Part 11 proves `exists_strictBallSubsetGrowth_blowup`. If every vertex of a \(q\)-free graph violates \(q|N^+(v)|\le |B_q(v)|\), then a positive-indegree, \(q\)-free transitive blowup satisfies
\[
 (q-1)|S|+|B_{q-1}(N^+(S))|<q|N^+(S)|
\]
on every proper nonempty set. For a least literal counterexample, `BallReduction.least_completed_blowup_growth` also preserves maximality. Part 11 connects this case directly to the literal conjecture through `literal_CH_of_no_maximal_strictBallSubsetGrowth`. [Transitive-fiber calculation](BallBlowupEnvelope.md) · [Equivalent reverse cuts](BallErosion.md)

At an arc-minimal strong-ball failure, every choice of at most \(|B_q(v)|\) labelled slots among the \(q\) copies of each outgoing neighbor at \(v\) can be matched to distinct endpoints. [Neighborhood matching theorem](BallSlotRank.md)

Combining the reduction with Part 10 gives `exists_mixed_growth_window`. On its witness put \(d=|N^+(S)|-|S|\) and \(g=|B_{q-1}(N^+(S))|-|N^+(S)|\). Then \(0<d\le g<(q-1)d\). At \(q=3\) the interval \(d\le g\le2d-1\) remains. [Exact two-set optimizer](BallAsymmetricOptimizer.md) · [Cyclic-coordinate pruning](TriplePruning.md) · [Shortcut price certificates](PruningPrices.md)

## Direct Literal-`CH` Open Goals

1. **Quadratic Spectral/Dual Obstruction (`literal_CH_of_no_directCHObstruction`):**
   ```lean
   theorem literal_CH_of_no_directCHObstruction
       (hNoObst : ∀ q m : ℕ, ¬ Nonempty (DirectCHObstruction q m)) :
       CH.CaccettaHaggkvistConjecture
   ```
   A `DirectCHObstruction q m` (`3 ≤ q < m`) gives a minimum-order `q`-free digraph `adj` on `Fin m` with:
   - fractional hereditary induction `hIH_frac` on all `2 ≤ k < m`,
   - strict interior minimizer `x > 0`, `∑ x = 1`, `μ = mSubMatForm (adjMat adj) q x < 0`,
   - strict positive dual `g = G 1 - q A x > 0`, `∑ g = G > 1`, `G² ≥ 1 + (m/(m-1))(-μ)`, `‖g‖² ≥ ‖x‖² + (-μ)/(m-1)`,
   - coupled linear KKT: `q A x + g = G 1` and `q Aᵀ g + x = (1 - μ) 1`,
   - global primal PSD `K ⪰ 0` (`hPSD`) and global dual PSD `K^{rev} ⪰ 0` (`hKrev_PSD`),
   - strict invertibility `A v = 0 → v = 0` (`hA_inj`), no in-twins (`hno_in_twins`), no out-twins (`hno_out_twins`),
   - primal (`hdel_v`) and dual (`hdel_rev_v`) single-vertex deletion laws,
   - strict Turán violation `1 - ‖x‖² < q xᵀ A x` (`hturan`).

   Every ordered pair of vertices in this obstruction is joined by a directed walk of at most
   `q` steps (`DirectCHObstruction.exists_short_walk`). In particular, each arc has a return
   walk of exactly `q` steps (`arc_return`), and the positive-length ball of radius `q` about
   each vertex contains every other vertex (`outBall_eq_erase`).

   The graph also has no proper module with two or more vertices
   (`DirectCHObstruction.no_proper_module`). For every such set, an outside vertex
   distinguishes two members by an incoming or an outgoing arc. The proof applies the
   smaller-order inequality twice, once inside the set and once after replacing the set
   by a single representative carrying its total weight.

2. **`q`-th Neighborhood Law (`literal_CH_of_weighted_Tq`):**
   ```lean
   theorem literal_CH_of_weighted_Tq
       (hTq : ∀ q : ℕ, 2 ≤ q → WeightedTq q) :
       CH.CaccettaHaggkvistConjecture
   ```
   Proving `w(B_q(v) \ {v}) ≥ q · w(N⁺(v))` for some `v` in every `q`-free digraph immediately closes full literal `CH` for all `q ≥ 2, r ≥ 1`.

3. **Paired signed neighborhood bounds** (`literal_CH_of_paired_bounds`). For each
   $q$-free adjacency matrix $A$ with $3\le q<m$, find real vertex weights $p,r$
   with $R=\sum_i r_i>0$ and $P=\sum_i p_i$ satisfying the coordinatewise bounds

   $$
   r+qA^Tp\le R\mathbf1,\qquad p+qAr\le P\mathbf1.
   $$

   Such a pair excludes a direct obstruction. Write $x,g$ for its positive primal
   and dual weights and $\mu$ for its negative minimum. The exact identity checked by
   `DirectCHObstruction.paired_residual_identity` is

   $$
   x^T(R\mathbf1-r-qA^Tp)+g^T(P\mathbf1-p-qAr)=\mu R.
   $$

   The left side is nonnegative under the two bounds and the right side is strictly
   negative. Both weights $p,r$ may have signed coordinates and different total masses.

   Every smaller $q$-free graph with at least two vertices already has such a pair by
   `DirectCHObstruction.smaller_paired_bounds`. Take a simplex minimizer $r$ of its
   quadratic form, set $G=q\sum_i(Ar)_i/(m-1)$ at its own order $m$, and put
   $p=G\mathbf1-qAr$. The outgoing bound is equality. Varying $r$ toward each simplex
   vertex gives $r_j+q(A^Tp)_j\le1-\mu\le1$, where $\mu$ is the smaller minimum.

## Return-walk corrections in the paired LP

For a corrected matrix $W$, the simplex version asks for $u,v\in\Delta_m$ with
$W^Tu+v\le\mathbf1$ and $Wv+u\le\mathbf1$. On $q$-free supports, all corrections
$A_{ij}(A^k)_{ji}$ with $1\le k<q$ vanish. For $W=qA$, summing the first inequality gives
$q\sum_i u_i d^+(i)+1\le m$. Thus a universal feasibility theorem at cutoff $q$
would exclude a $q$-free graph of minimum outdegree $r$ with $qr\ge m$.

**An exact fractional counterexample at cutoff four.** Let $C$ be the permutation
matrix of the directed triangle and $A=3C/4$. With ordinary matrix powers and
entrywise multiplication $\odot$, the proposed correction gives

$$
W_4=4A-2A\odot(A^2)^T-A\odot(A^3)^T=\tfrac{69}{32}C.
$$

For any simplex pair, the three coordinates of $W_4^Tu+v$ sum to $101/32>3$.
Uniform weights attain the exact minimax value $101/96$. There is also a counterexample
with $m>q$. Take five equal triangles, retain $A$ within each, and put all nine
unit arcs from each triangle to the next cyclically. A closed walk using an
inter-triangle arc needs at least five steps. Each corrected row and column therefore
has sum $12+69/32$, and the exact LP value is $(1+12+69/32)/15=97/96$.

Ordinary powers count return walks with multiplicity even for binary inputs. For example,
give $i\to j$ two distinct returns $j\to k\to i$ and $j\to l\to i$. Its entry in
$3A-A\odot(A^2)^T$ is 1. Giving every triangular arc weight 2 would require counting
only the presence of a return.

**Sharp coefficient on a single directed cycle.** On a cycle of length $s\ge2$
with arc weights $a_i\in[0,1]$, consider corrected arc costs
$w_i=q a_i-c\prod_j a_j$, with $q\ge s$. The least $c$ giving simplex-pair feasibility
for every choice of the weights is $(q/s)^s$. Necessity follows by taking all
$a_i=s/q$ and summing the first LP inequality.

For sufficiency set $c=(q/s)^s$ and $P=\prod_j a_j$. If some $w_i\le0$, place all
of $u$ at its tail and all of $v$ at its head. Otherwise put $z_i=1/(1+w_i)$.
If $\sum_i z_i<1$, then for each $i$

$$
q a_i z_i > \sum_{j\ne i}z_j+cPz_i
\ \ge\ s\bigl(cP\prod_j z_j\bigr)^{1/s}
$$

by the arithmetic-geometric mean inequality. Multiplying the strict bounds gives
$q^s P\prod_j z_j>s^s cP\prod_j z_j$, a contradiction. Normalize $z$ to total one
and give the same normalized mass to tail $i$ in $u$ and its successor in $v$.
Both bounds follow. This recovers coefficient 1 on the triangle at $q=3$ and
gives $64/27$ at $q=4$. This suggests the all-cutoff polynomial

$$
W_q^{\rm poly}(A)=qA-\sum_{s=3}^{q}(q/s)^s A\odot(A^{s-1})^T
$$

for oriented supports. Each simple short cycle contributes at least its required
penalty to each of its arcs. Additional return walks only lower entries. At $q=4$
the square coefficient stays 1 and increasing the triangle coefficient from 2 to
$64/27$ preserves every previously feasible pair. The six-vertex example below
disproves universal feasibility of this polynomial already at cutoff three.

**The repaired costs also work across blocks.** Arrange $qd+1$ blocks cyclically,
and allow arcs from a block to any of the next $d$ blocks, with arbitrary costs at
most $q$. Within each block use any matrix admitting a simplex pair, for example
a directed cycle with the sharp product correction above. Divide each local pair
by $qd+1$ and concatenate. At each vertex the within-block inequality contributes
at most $1/(qd+1)$. Each of at most $d$ neighboring blocks contributes at most
$q/(qd+1)$ in either direction. This gives both bounds on the full graph for arbitrary
block sizes. A short closed walk cannot cross blocks, since its total forward
advance would be in $[1,qd]$. In particular, on the fifteen-vertex example the
repaired triangle costs are exactly 2, and uniform weights give equality at every vertex.

### The six-vertex test distinguishes one-sided and paired bounds

In SPN Architect's $A_6(t)$ the outgoing lists on vertices 0 through 5 are
$(1,3),(2,3),(4,5),(2,5),(0,1),(0,4)$. All arcs have weight one except
$3\to5$ and $4\to1$, which have weight $t\in[0,1]$. Its only triangles are
$0\to3\to5\to0$ and $1\to2\to4\to1$. They are vertex-disjoint.
Put $W_c=3A-cA\odot(A^2)^T$.

At $t=2/3,c=1$, the reported vectors $x=(103,82,103,65,65,82)$ and
$y=(103,65,103,82,82,65)$ each have total 500. Both $W_c x+y$ and $W_c^T y+x$
equal $(1502,1501,1502,1501,1501,1501)/3$. The exact simplex minimax value
is $1063/1062$. Take $u=(73,46,73,58,58,46)/354$ and
$v=(73,58,73,46,46,58)/354$. Both loads are identically $1063/1062$.
Testing any other pair's two inequalities against $v$ and $u$ and adding gives the
matching lower bound.

**Even signed pairs fail on this input.** With $W=W_1$ at $t=2/3$, take
$g=(153273,96573,153273,121800,121800,96573)$ and
$x=(153108,121626,153108,96489,96489,121626)$. Exact multiplication gives
$Wx+g=(\sum g)\mathbf1$ and $W^Tg+x=(\sum x+1399)\mathbf1$.
For any signed pair with totals $P=\sum p$ and $R=\sum r>0$, the two slacks
$R\mathbf1-r-W^Tp$ and $P\mathbf1-p-Wr$, tested against $x$ and $g$
respectively, sum to $-1399R$. Both test vectors are positive.

**One side at coefficient one works on the entire family.** Set $h=1-t$ and
$p=(1+h,1-h,1+h,1+h^2,1+h^2,1-h)$. The slack
$(\sum p)\mathbf1-(W_1^T+I)p$ is $(0,2h^3,0,0,0,2h^3)$, so normalizing
$p$ gives the required probability distribution for every $t$.

**The sharp paired coefficient for the entire family is**
$c_*=(15-3\sqrt7)/7\approx1.008963724$. To construct a pair, set $h=1-c_*t$,
$a=2(1+h)$, $b=2-h$, $d=2+h^2$. Take the common normalization of
$u=(a,b,a,d,d,b)$ and $v=(a,d,a,b,b,d)$. Before normalization the incoming
slack vanishes except at 1 and 5, and the outgoing slack vanishes except at 3
and 4. In each remaining coordinate the slack is

$$
2b+[1-(3-c_*)t]d-a
=\frac{324\sqrt7-162}{343}(t-t_0)^2(t_1-t),\qquad
t_0=\frac{7(\sqrt7-1)}{18},\quad t_1=\frac{7(\sqrt7+2)}{27}>1.
$$

At $t_0$ both inequalities are equality everywhere. Lowering the coefficient makes
every coordinate strictly larger because every row and column contains a triangle
arc and both vectors are positive. Testing against the swapped pair then rules out
feasibility. Larger coefficients preserve the displayed pair by entrywise monotonicity.
The sharpness claim here concerns the single family $A_6(t)$.

### The one-sided binary inequality is equivalent to CH at fixed cutoff

Fix $q\ge2$ and let $A$ range over nonempty binary $q$-free digraphs of every order.
The following two assertions are equivalent.

* Every such digraph has $q\delta^+<|V|$.
* Every such digraph admits $u\in\Delta$ with $u+qA^Tu\le\mathbf1$.

The forward implication uses the strict alternative for a finite matrix game. If the
one-sided LP fails, minimax for $I+qA$ gives $x\in\Delta$ with $(I+qA)x>\mathbf1$
in every coordinate. Approximate within the simplex by a rational vector. The
inequalities are strict and there are only finitely many. Clearing denominators
gives integer weights $a_i\ge0$ of total $S>0$ with $a_i+q(Aa)_i\ge S+1$.

Replace each vertex $i$ by a cyclic block of size $q a_i$, omitting empty blocks.
Inside the block, allow forward steps $1,\dots,a_i-1$. For each base arc $i\to j$
join all of block $i$ to all of block $j$. Every vertex of block $i$ has outdegree
$q(Aa)_i+a_i-1\ge S$. A closed walk crossing blocks projects, after deleting its
internal steps, to a nonempty closed base walk. A walk of at most $q$ internal
steps with positive length advances strictly between zero and $q a_i$. Thus the
lift is $q$-free on exactly $qS$ vertices, a counterexample to CH with $r=S$.

Conversely, summing the one-sided inequalities yields
$1+q\sum_i u_i d^+(i)\le |V|$, which implies $q\delta^+<|V|$.
The all-order quantifier matters because an integral lift can have more vertices
than its base. The continuous one-sided inequality for $q\,\mathrm{shortReturnTrim}$
is equivalent as well. Its entries are bounded by $q$ times the adjacency of its
$q$-free positive support, and trimming fixes every binary $q$-free input.

**The exact search can use a single rational linear system per support.**
Write $M=I+qA$. For integral $A$ and $q\ge2$, $\det M\equiv1\pmod q$, so
$z=M^{-1}\mathbf1$ exists over the rationals. At fixed cutoff, CH is equivalent
to the following condition over every nonempty binary $q$-free support:
\[
z>0 \quad\Longrightarrow\quad \mathbf1^T z\ge1 .
\]

Indeed, take a smallest induced support carrying an integer violation as above,
restricting the inequalities to vertices of positive weight. Scale the witness to
obtain $x\ge0$ with $Mx\ge\mathbf1$ and $\mathbf1^Tx<1$. Minimize $\mathbf1^Tx$
subject to $x\ge0$ and $Mx\ge\mathbf1$ and choose an optimal extreme point.
An optimum exists since the nonnegative sublevel set at the initial mass is compact.
A zero coordinate would give the same violation on the smaller positive support,
after clearing denominators at a rational extreme point. Thus all coordinates
are positive. At an extreme point there must be as many independent active
constraints as variables, which forces every row of $Mx\ge\mathbf1$ to be tight.
Hence $x=z$. Conversely, given such a positive $z$ of mass below one, choose a
common denominator $d$ and let $a=dz$. The cyclic lift above has **constant**
outdegree $d-1$ at every vertex and order $q\sum_i a_i\le q(d-1)$.

The Lean theorem `literal_CH_iff_oneSided_integer` proves both directions for the
integer formulation, including the transport back to the literal graph on natural
labels. The extreme-point reduction here gives the rational search criterion.

A related fractional-domination formulation uses independent vertex copies.
The cyclic blocks above realize the diagonal term $a_i$ to within exactly one
out-neighbour. [St-Louis, Gendron and Hertz, Theorem 6](https://www.gerad.ca/~alainh/Caccetta.pdf)

### A continuous correction with an exact binary reduction

For an edge $e$, let $b_e$ be the largest, over directed cycles of length at most
$q$ through $e$, of the smallest edge weight on that cycle. Use zero when the
family is empty. Set $B_e=A_e-b_e$ and use $W_q=qB$ in the simplex LP. This
correction is continuous, since $b_e$ is a finite maximum of finite minima.
In the maximum-entry norm the map $A\mapsto B$ is $2$-Lipschitz
(`shortReturnTrim_lipschitz`).

Each short cycle loses a lightest edge: at that edge $b_e=A_e$.
Consequently the positive support of $B$ is $q$-free. On a $q$-free positive
support the correction fixes every entry. These facts give an equivalence
at **every** order and cutoff, checked by `shortReturnTrim_paired_iff`:

* Every matrix $0\le A\le1$ admits simplex weights for $qB(A)$ if and only if
  every binary $q$-free adjacency matrix $D$ admits simplex weights for $qD$.

For the forward direction take $A=D$. For the reverse take $D$ to be the positive
support of $B$. Entrywise $0\le B\le D$, so the same nonnegative pair works for $B$.
This leaves only the binary $q$-free existence question, and
`literal_CH_of_shortReturnTrim_paired` connects that question to literal CH.
The continuous LP is unconditionally feasible when $1\le m\le q$
(`shortReturnTrim_paired_of_order_le`): the surviving graph is acyclic, so take $u$
at a sink and $v$ at a source. The same construction works at any order if the
original support has no simple directed cycle longer than $q$.

## An eight-vertex test for the two second-neighborhood signs

Consider the oriented graph with row masks `[44, 1, 24, 176, 130, 208, 6, 66]`,
where bit $j$ denotes an arc to vertex $j$, starting at vertex zero. It has girth four,
directed diameter three, and no proper module of size at least two. Write $A$ for its
adjacency matrix, $B_2$ for the indicator of directed distance exactly two, and $H=B_2-A$.
Take

$$
w=(9,12,1,3,10,2,1,1),\qquad v=(50,29,1,1,1,8,1,1).
$$

The two strict signs are $w^THw=-2$ and $v^THv=-1174$.
The same graph has an explicit weighted Seymour certificate. For
$p=(3,2,3,0,2,4,4,1)/19$, one has $19p^TH=(5,0,0,0,0,2,0,0)$.

The two test vectors also obey the forward pencil equation. Take $x=w/39$, $y=v/92$,
$t=273/92$, and $B=J-tA$, with $J$ the all-ones matrix. Then $2<t<3$ and $Bx=y$.
Both global bounds $B^TB\succeq I$ and $BB^T\succeq I$ hold strictly. The following
exact integer computation checks the first by Sylvester's criterion. The matrices
$B^TB$ and $BB^T$ have the same eigenvalues, the squared singular values of $B$.

```python
from sympy import Matrix, eye, ones

rows = [44, 1, 24, 176, 130, 208, 6, 66]
A = Matrix(8, 8, lambda i, j: (rows[i] >> j) & 1)
C = 92 * ones(8) - 273 * A
K = C.T * C - 92**2 * eye(8)
assert all(K[:j, :j].det() > 0 for j in range(1, 9))
```

In the capstone's normalization, $G=3\sum_i(Ax)_i/7=92/91$ and $g=Gy=v/91$.
The quadratic form at $x$ is **positive**, $M^{\rm sub}_3(A)[x]=1762/10647$.
The reverse pencil equation fails already at coordinate zero,
$(B^Ty-x)_0=-18281/110032$. Thus triangle-freeness, both strict signs, the forward
equation, both global pencil bounds, and the Seymour certificate can all hold together.
The missing equality in this example is the requirement that $x,y$ be a common singular
pair of singular value one.

The paired neighborhood bounds exclude this very graph. With the same vertex labels put
$p=(4,4,1,0,2,3,1,1)$ and $r=(4,4,1,1,3,2,1,0)$. Both totals equal 16. The two
left sides are $(16,16,16,16,15,14,13,15)$ and $(16,16,13,15,14,15,16,16)$.
The distinction between the weights is necessary even when signs are unrestricted.
Indeed, let $c=(0,5,14,0,0,8,0,8)$ and $d=(5,0,0,8,8,0,14,0)$. Direct multiplication
gives $(I+3A)c+(I+3A^T)d=71\mathbf1$, although $\sum(c+d)=70$. Weighting the two
bounds for a proposed common vector of positive mass $R$ by $c,d$ would give $71R\le70R$.

## Why a proof by vertex deletion must redistribute weight

On a digraph that is regular in both directions with degree $d$ and $qd=m-1$, the
uniform pair is the **only** solution of the paired bounds up to positive scaling.
Summing the two inequalities gives $P=R$ and forces equality in every coordinate.
Subtract the common uniform vector to obtain $u=-qAv$ and $v=-qA^Tu$. Thus
$(I-q^2A^TA)v=0$. This integer matrix has determinant congruent to 1 modulo $q^2$,
so $v=u=0$ for $q\ge2$.

In particular $C_{10}(1,2,3)$ needs nonzero weight at every vertex on both sides.
More generally, the circulant on $qd+1$ vertices with steps $1,\ldots,d$ is $q$-free:
in at most $q$ positive steps the total advance lies between 1 and $qd$.
Each of these examples rules out extending a smaller certificate by zero at a
restored vertex. The certificate for the full graph must redistribute mass.

One way to redistribute mass is to add certificates from different vertex deletions.
On the circulant above, delete vertex zero. Give $p$ weight one except on
$\{0,d,\ldots,(q-1)d\}$ and $r$ weight one except on
$\{0,d+1,2d+1,\ldots,(q-1)d+1\}$. Both totals are $m-q=q(d-1)+1$.
Each surviving vertex has at most $d-1$ out-neighbors of positive $r$-weight and
at most $d-1$ in-neighbors of positive $p$-weight. Indeed, each excluded set has
one cyclic gap of length $d+1$, and the only uncovered neighborhood in either
direction belongs to vertex zero. For $d=1$ the same sets leave one unit on each
side. Rotating the construction through all deletions and adding gives the uniform
pair on the full graph.

The eight-vertex example admits a decomposition with just two deletions. With $p,r$
as above, split $2(p,r)$ into $h$ and $2(p,r)-h$, where
$h=((4,4,2,0,1,2,1,2),(4,4,1,0,4,3,0,0))$. The first pair satisfies every
bound on the graph with vertex 3 deleted and the second does so with vertex 7
deleted. Each pair is extended by zero at its omitted vertex. Whether the smaller
certificates can always be chosen so their sum satisfies all restored bounds is open.

**Two deletions on every tight directed cycle.** Let $n=q+1$, $q\ge3$, and
orient the cycle by $i\to i+1$ modulo $n$. The parent pair $p=r=\mathbf1$ is tight.
Choose any two nonadjacent vertices $a,b$, and put $s=e_b-e_a$. On the child
omitting $a$ take
\[
p_i=(1+s_i-q s_{i+1})/2,\qquad r_i=(1+s_i-q s_{i-1})/2.
\]
Both weights vanish at $a$, both equal one at $b$, and their totals are $n/2$.
At each $i$ the incoming and outgoing slacks both equal $(q^2-1)s_i/2$.
The only negative slack is at the omitted vertex. On the child omitting $b$
use $(\mathbf1-p,\mathbf1-r)$, which has the opposite slacks. Their sum recovers
the tight parent pair exactly.

Signed weights are necessary for a two-deletion decomposition on these cycles.
Indeed, summing the two parent inequalities on the cycle forces equal totals
and equality at every coordinate. Substituting one equality into the other shows
that both parent vectors are constant, so scale them to one. Any two nonnegative
summands must then have all entries at most one. A child omitting $a$ has both
entries equal to one at the other hole $b$. If $b+1\ne a$, its incoming bound
at $b+1$ gives $r_{b+1}+q\le R\le q$, since only $q$ coordinates remain. This
forces $r_{b+1}=0$, while $R=q$ forces every retained entry to equal one.
If $b-1\ne a$, the outgoing bound at $b-1$ gives the same contradiction for $p$.
At least one of these neighbours is retained. This argument also covers $q=2$.

## The closed minimum-outdegree route at cutoff three

Let $A$ be the adjacency matrix of a nonempty oriented graph (rows point to heads), and put
$C=A^T+B_2$, where $B_2$ indicates directed distance exactly two. The proposed closed inequality
asks whether every pair of vectors $0\le z\le w$ with $Aw+z\ge\mathbf1$ satisfies
$\max_i(Cw+2z)_i\ge2$.

For a fixed graph, the exact LP dual asks for probability vectors $p,\lambda$ satisfying **both**

$$
C^T p\ge 2A^T\lambda,\qquad (C^T+2I)p\ge 2(A^T+I)\lambda .
$$

To see this, write $w=s+z$ and minimize $t$ subject to
$Cs+(C+2I)z\le t\mathbf1$, $As+(A+I)z\ge\mathbf1$, and $s,z\ge0$.
The two inequalities are the dual constraints for $s$ and $z$.
The dual multiplier of the first primal constraint has mass one. At a dual objective of at least
two the covering multiplier can be scaled down to mass two and written as $2\lambda$.
Conversely these multipliers certify a lower bound of two by summing the primal inequalities.

**An exact obstruction to reusing an arbitrary open-case certificate.** On the directed five-cycle
$0\to1\to2\to3\to4\to0$, take $p=e_0$ and $\lambda=(e_1+e_3)/2$.
The first dual inequality is equality in every coordinate. Set $w=(1,1,0,1,0)$ and
$z=(0,1,0,1,0)$. Every vertex has covering weight exactly one, while the five scores
$Cw+2z$ are $(0,4,1,3,2)$. The vertex selected by $p$ scores zero.
Even a positive closed lower bound is impossible with this $p$, for every choice of $\lambda$.

In fact, on every directed cycle of length at least four, summing the first dual inequality
forces coordinatewise equality (both sides have mass two). The second then gives
$p\ge\lambda$, hence $p=\lambda$. With cyclic indices the first equality now reads
$2p_i=p_{i+2}+p_{i-1}$. At a maximum, the predecessor must attain the same maximum, so
$p$ is uniform. Uniform weights do certify the closed bound on these cycles. The first dual
inequality alone remains sufficient for the CH application with $z=0$.

**Even choosing among all optimal open certificates can fail.** Take the directed six-cycle
$0\to1\to2\to3\to4\to5\to0$ and add $0\to3$. This graph is strongly connected and
triangle-free. Its optimal open bound is three: vertex $0$ counts the three heads of the
single outgoing arcs from $1,3,4$, so $(Cw)_0\ge3$ whenever $Aw\ge\mathbf1$.
For $u=(1,0,1,1,1,1)$ one has $Au=\mathbf1$ and $Cu=(3,2,1,3,2,2)$.
Thus every distribution $p$ certifying three must be supported on $\{0,3\}$.
Now take $w=(1,1,0,1,1,0)$ and $z=(0,1,0,0,1,0)$. The covering vector is
$(2,1,1,1,1,1)$ and the scores are $(1,4,2,1,4,3)$.
Every open optimizer gives the same closed score of one on this input.

## Tight two-step pruning fails at cutoff three

In the proposed two-step proof of the third-neighborhood law, write $FU=N^+(U)$
for the union of out-neighborhoods. Let $P,Q\subseteq V^2$ contain the diagonal.
Write $U_j$ for column $j$ of $P$ and $T_i$ for row $i$ of $Q$. The pair is
3-compatible if there is no $(i,j)$ with both $i\in F^a U_j$ and $j\in F^b T_i$
for positive $a,b$ with $a+b\le3$. On these pairs the proposed inequality is
$\max\mathrm{MIX}\le\max\Psi$, where
\[
\Psi=\sum_j(|U_j|-|FU_j|)+\sum_i(|T_i|-|FT_i|),\qquad
\mathrm{MIX}=\sum_j(|F^2U_j|-|F^3U_j|)+\sum_i(|FT_i|-|F^2T_i|).
\]

**A strongly connected 24-vertex counterexample has $\max\Psi=-78$ and
$\max\mathrm{MIX}=-73$.** It has directed girth four. Every vertex has
$|B_3(v)\setminus\{v\}|-3d^+(v)\le0$, and every nonempty proper $S$ satisfies
$|FS|>|S|$.

Use ten independent vertex classes of sizes $(2,2,1,1,4,4,4,1,1,4)$.
The outgoing type masks are $(928,96,74,66,66,896,33,284,28,28)$, with bit $j$
including the whole of class $j$. The ten vertex slacks in order are
$(-8,-2,-2,0,0,0,0,-2,0,0)$. For strict expansion it suffices to check
the 1,022 nonempty proper type masks. A set has the same image as the union of the
classes it meets. A set meeting every class has full image. The types
$0\to7\to2\to6\to0$ give a directed four-cycle.

**Upper bounds allowing arbitrary subsets of individual vertices.** For any vertex
$v$, compatibility with the two diagonals gives
$v\notin F^2U_v\cup F^3U_v\cup F^2T_v\cup F^3T_v$. For example, a walk of
length three from $U_v$ to $v$ would end with $i\to v$ for some $i\in F^2U_v$,
while $i\in T_i$ gives $v\in FT_i$. The length-two case uses the same last arc.
Compatibility at $(v,v)$ also forbids $v\in FU_v\cap FT_v$.
For the upper bounds replace each set by the union of the types it meets. All
its positive iterates are unchanged, and this increases or preserves its
contribution to $\Psi$. Maximizing each root's two contributions subject to
just these diagonal restrictions, then summing, gives $-78$ and $-73$ respectively.
Explicit compatible pairs attain both bounds.

The supplied $\Psi$-maximizer has positive total
$c_3(S)=2|S|+|F^3S|-3|FS|$ over its columns and rows (the total is $156$).
This leaves open the weaker proposal that some $\Psi$-maximizer has nonnegative
total $c_3$ on every strictly expanding, strongly connected tight graph.

**Tightness alone cannot repair even that weaker proposal.** Start from the
six-vertex seed with masks $(20,9,48,21,32,2)$ in the original two-step experiments.
Exhausting its 256 possible column families and optimizing the compatible rows
gives $\max\Psi=-6$, $\max\mathrm{MIX}=-5$, and maximum total $c_3=-2$ among
all $\Psi$-maximizers. Append a directed four-cycle $T$ and every arc from the
seed to $T$. The resulting ten-vertex graph is 3-free, has positive in- and
out-degrees, and has nonpositive vertex slack everywhere.

More generally, appending a terminal directed cycle of length $k\ge4$ this way
preserves both maxima and all $c_3$ totals of $\Psi$-maximizers. For an old
root, its column or row contains that root, so every positive iterate contains
all of $T$. Filling the column or row with $T$ preserves compatibility and all
positive iterates. It strictly improves $\Psi$ unless $T$ was already full.
After filling, the terminal contributions to each objective cancel. For a new
root $v$, its column and row lie entirely in $T$, since every old vertex
reaches $v$ in exactly two steps. All their increments vanish because the
successor on $T$ is a permutation. Conversely every old compatible pair
extends by filling its old columns and rows with $T$ and taking the diagonal
on $T$. Each old vertex loses $2k$ units of slack and each new one has slack
zero. Thus an arbitrarily large terminal cycle enforces the proposed vertex
condition on any 3-free seed while carrying its potential obstruction intact.

The integer computations for the 24-vertex witness also check in the Lean kernel.
[Lean certificate](TightTwoStepWitness.lean) · [Python verifier for both graphs](check_tight_two_step.py)

## Restoring earlier layers in the pruning inequality

Let $F$ be the open outgoing image. Set $R_q(U)=\bigcup_{j=1}^q F^jU$ and
\[
\Gamma_q(U)=(q-1)|U|-q|FU|+|R_q(U)|,\qquad
E_q(U)=\sum_{k=2}^q\left|FU\setminus\bigcup_{j=2}^k F^jU\right|.
\]
On the 24-vertex graph above, the published $\Psi$-maximizer has total
$c_3=156$. Retaining the vertices in $(FU\cup F^2U)\setminus F^3U$ adds
264, giving total $\Gamma_3=420$. On the ten-vertex graph the corresponding
totals are $-2+40=38$. All sums here count columns and rows with multiplicity.

The pair responsible for the original five-unit failure has MIX scores $-73$
and $-198$ in the two directions. Its earlier layers retain 309 vertices
counted with multiplicity. Thus its corrected symmetric score is
$-73-198-309=-580$, giving 424 units of slack against $2\max\Psi=-156$.
The exact verifier bounds this score by $-576$ on **every** compatible pair
in the 24-vertex graph, with equality on the displayed $\Psi$-maximizer.

**The two directions telescope for every cutoff.** Write $\mathcal K_j$ for the
pairs containing both diagonals and avoiding conflicts of positive lengths with
sum at most $j$. Put $A(P,Q)=\sum_U(|FU|-|U|)$, over the columns of $P$ and
rows of $Q$, and $L_j=\min_{\mathcal K_j} A$. For every $(P,Q)\in\mathcal K_q$,
\[
\boxed{\quad
\sum_U\Gamma_q(U)\ \ge\ \sum_U E_q(U)-(q-1)\big(A(P,Q)-L_2\big).
\quad}
\]

To see this, use the ordinary two-step pruning comparison. On a
$\mathcal K_2$ input it gives $L_2\le\sum_U(|F^2U|-|FU|)$. Indeed, the
two candidates have combined size $2n^2-\sum_U|F^2U|$. Their conflict
bound is at most the old uncovered count $n^2-\sum_U|FU|$. The deletion
bound is this conflict bound plus at most the new uncovered count.
Subtract the new image sizes to get the claimed comparison. The pruned
pair retains both diagonals.
[Pruning and diagonal retention](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/ExtremalCompatibility.lean) ·
[Counting bounds](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/ExtremalCounting.lean)

Write $H(U)=U\cup FU$. For $t=0,\ldots,q-2$, replace each column $U$ by
$H^tU$ and each row $T$ by $H^{q-2-t}T$. Both diagonals survive. Every
new two-step conflict would give an original conflict of total length at
most $q$, so each of the $q-1$ pairs is a legal two-step input.
For each original column or row the right sides of the comparisons add to
\[
\sum_{t=0}^{q-2}\big(|F^2H^tU|-|FH^tU|\big)
=|R_q(U)|-|FU|-E_q(U).
\]
In the $t$-th summand, adjoining $FU$ to $F^2H^tU$ produces $FH^{t+1}U$
and adds exactly $|FU\setminus\bigcup_{j=2}^{t+2} F^jU|$ vertices.
Summing the comparisons proves the boxed inequality. Lean checks the exact
per-line identity in [layer_prefix_accounting](DirectCHCapstone.lean).

**What would close CH.** For any retained pair add $\sum_U(n-|R_q(U)|)$
to both sides. It is sufficient to prove that some pair on each graph
arising from a counterexample satisfies
\[
 (q-1)\big(A(P,Q)-L_2\big)
 \ \le\ \sum_U\big(E_q(U)+n-|R_q(U)|\big).
\tag{1}
\]
This would produce a nonempty proper set $U$ with
$q|FU|\le n+(q-1)|U|$. The sets in a compatible pair contain their roots.
With positive indegrees they are proper, since $F^2V=V$ and the opposite
diagonal excludes the root from the second image. When a global two-step
minimizer is already $q$-compatible the left side of (1) is zero.

There is also a positive allowance for deleting entries of a two-step minimizer.
For a line rooted at $v$, the opposite diagonal excludes $v$ from
$F^2U,\ldots,F^qU$. The last summand of $E_q(U)$ together with $n-|R_q(U)|$
counts exactly the complement of $\bigcup_{j=2}^qF^jU$, including $v$.
Thus the right side of (1) is at least $2n$. In particular every graph
with $(q-1)(L_q-L_2)\le 2n$ satisfies (1).

More precisely, form the bipartite graph of conflicts of total length at
most $q$ between the entries of a two-step minimizer. Delete any vertex
cover avoiding the two diagonals. Such covers exist on a $q$-free graph
because two diagonal entries cannot conflict. Write $U'$ for each remaining
line. Its exact contribution to $A(P',Q')-L_2$ is
$|U\setminus U'|-|FU\setminus FU'|$, summed over the original lines.
Thus a cover meets (1) as soon as its net deletion cost, multiplied by
$q-1$, fits the computed right side on the retained lines. This test can
use the actual heads lost at each deletion.

Here is a direct reduction from literal CH to finding such a set. Fix $q\ge2$
and take a smallest $q$-free graph $D$ of order $m$ with $q\delta^+\ge m$.
Every nonempty proper $B$ contains a vertex $v$ with $q d^+_{D[B]}(v)<|B|$.
Consequently
\[
 |B|+q|F_D B\setminus B|\ \ge\ m+1 .
\]
In particular every vertex has positive indegree, by taking $B$ to be its
complement. Replace each vertex by a cyclic block of $b=qL$ vertices with
forward steps $1,\ldots,L-1$, using $L=2m+1$. Join successor blocks in
full. The existing cyclic-block lemma gives $q$-freeness.

For $s>0$ chosen vertices in a block, the internal image has size at least
$\min(b,s+L-2)$. Start with the one-step translate, then adjoin each
successive translate. Each enlargement adds a vertex until the block is
full, because the cyclic successor fixes no nonempty proper set. Thus the
internal image $I$ satisfies $q|I|-(q-1)s\ge b-(2q-1)$.

Now let $B$ be the projection of a nonempty proper set $U$ in the lift.
Each block in $F_DB$ is fully reached. Counting separately the blocks in
$F_DB\setminus B$, $F_DB\cap B$, and $B\setminus F_DB$ gives
\[
 q|FU|-(q-1)|U|\ \ge\
 b\big(|B|+q|F_DB\setminus B|\big)-(2q-1)|B\setminus F_DB|.
\]
For proper $B$ the right side exceeds $bm$ since $b>(2q-1)m$.
For $B=V(D)$ the image is the entire lift by positive indegree, and the
same strict conclusion follows because $U$ is proper.
Thus the lift contradicts the set supplied by (1). This deduction is a
paper proof. The general bound (1) remains a sufficient open step.

### Keeping the slack in each two-step comparison

For each of the $q-1$ expanded pairs, the ordinary two-step comparison has
slack $\sum_U(|F^2H^tU|-|FH^tU|)-L_2$, taking complementary exponents
on the row side. Adding these nonnegative slacks back makes the boxed
inequality an equality. After adding the complements of $R_q$, the exact
score of the original pair simplifies to
\[
 \sum_U \phi(U),\qquad \phi(U)=n+(q-1)|U|-q|FU|.
\]
Write $M_q(D)=\max_{\mathcal K_q}\sum_U\phi(U)$. Nonnegativity of $M_q$
on the lifted minimal counterexamples above would suffice for literal CH.
A positive score identifies an actual line to use in the lift argument.

**One integral minimum cut computes the optimum.** Represent both a column
and a row by their root $j$ and their selected tails. The diagonal forces
$j$ into each line. A further tail $u$ is eligible precisely when no walk
from $u$ to $j$ has length from 2 to $q$. Write $T$ for all eligible
root-tail entries, including the diagonals, and $e$ for the arc count.
Form the following capacitated bipartite graph.

* Each optional column entry is on the left and each optional row entry is
  on the right, with capacity $q-1$. Join them whenever the two entries
  conflict at a split of total length at most $q$.
* Each head outside the root's mandatory first neighborhood has a mark of
  capacity $q$, for each line. Put column marks on the right and row marks
  on the left. Join each optional entry to every such head it reaches.

A cover pays for discarding an optional entry or for reaching a marked head.
Conversely, the optional entries outside a cover give a compatible pair,
and the cover includes each newly reached head. Thus if $\nu$ is the
minimum weight of a vertex cover (equivalently the maximum integral flow with
these vertex capacities),
\[
 M_q(D)=2\big[n^2+(q-1)|T|-q e\big]-\nu.
\]
For the root-only lower bound in the table, keep just $F\{j\}$ in the
numerator of each first-layer credit $|FU\setminus\bigcup_{h=2}^kF^hU|$,
and discard the two-step comparison slacks. The resulting penalties are
again charges for reaching specified heads. Its margin is the right side
minus the left side of (1) with this smaller credit.

| Graph | $q$ | Optimal root-only margin | $M_q$ with all comparison slacks |
|---|---:|---:|---:|
| 24-vertex example | 3 | 556 | 664 |
| CE13 | 3 | 32 | 118 |
| CE14 | 4 | $-6$ | 114 |
| CE15 | 5 | $-24$ | 114 |

The verifier computes the optimal cut, recovers the two relations, and
independently checks all path splits and their score.
[Exact cut and witness verifier](check_paired_image_cut.py)

Two reductions restrict where a negative optimum could occur.

* Sort any compatible pair into its intersection on one side and its
  union on the other, line by line. The conflict relation is symmetric,
  so compatibility survives. For original lines $P_j,Q_j$ the gain is exactly
  $q\,|(FP_j\cap FQ_j)\setminus F(P_j\cap Q_j)|$. Thus some optimal pair
  is nested at every root, and in every optimal pair each common head has a
  supplier shared by the two lines.
  [Lean compatibility and image-count identities](DirectCHCapstone.lean)
* Order the strongly connected components topologically. Lift both lines
  at a root by adjoining all vertices in later components. An opposite pair
  of paths witnessing a conflict would have to stay in the root component.
  If the root component has size $n_i$, and $p_i$ vertices precede it, each
  lifted line gains at least $p_i$ in score. Hence
  $M_q(D)\ge\sum_i M_q(D_i)+n^2-\sum_i n_i^2$. In particular a failure
  forces a failure in a strongly connected component.

On the cyclic graph with $n=qd+1$ and steps $1,\ldots,d$, the exact optimum
is $2qn$ for every $q\ge2,d\ge1$. Every nonempty $U$ reaches at least
$\min(n,|U|+d-1)$ vertices by the successive-translate argument above.
If $FU$ is full then $\phi(U)\le0$. Otherwise $\phi(U)\le q+1-|U|\le q$.
The two diagonals attain $q$ on each line.

### The exact sign on cyclic-block lifts of bounded diameter

Let the $q$-free base have directed diameter at most $q$. Replace vertex $i$
by a block of size $b_i=qL_i$, with positive steps $1,\ldots,L_i-1$,
where $L_i\ge2$. Write $N=\sum_i b_i$. On this lift **the two diagonals
are optimal**. A root in block $i$ has optimal line score
\[
 d_i^*= N-b_i-q\sum_{i\to j} b_j+2q-1 .
\]
Indeed, from any foreign block there is a base path to the root of length
at most $q$. Complete joins allow arbitrary endpoints. A length-one path
can be preceded by an internal step, so in all cases a walk of length
from 2 to $q$ excludes that tail by the opposite diagonal. A remaining
line of size $s$ lies wholly in its own block. It reaches all successor
blocks and at least $\min(b_i,s+L_i-2)$ internal positions. If the
internal image is proper, its score is at most $d_i^*-(s-1)$. If it
is full, its score is at most $d_i^*-(2q-1)$. The singleton attains
$d_i^*$. Lean checks the confinement, cyclic interval expansion, and
line comparison in [cyclicBlock_line_le_singleton](DirectCHCapstone.lean).

In particular, for equal block sizes $b$ on a base with $m$ vertices and
$e$ arcs,
\[
 M_q=2b\,[\,b(m(m-1)-qe)+(2q-1)m\,].
\]
For $q=3$ take row masks
\[
 (242,244,248,113,288,320,384,272,512,15).
\]
This ten-vertex graph has 32 arcs, directed diameter three, girth four,
and no proper module with at least two vertices. With the prescribed
$L=2m+1=21$, its 630-vertex lift has $M_3=-41\,328$. The verifier
checks every individually eligible line. At $b=9$ it also checks the
independent minimum cut and obtains $-72$. The base has minimum
outdegree one. This rules out a sign proof from girth, diameter and
primeness alone. A proof using counterexample minimality would still
have to supply new information on the base.
[Exact rooted-line and cut checks](check_paired_image_cut.py)

There is a correction that works simultaneously for every choice of
block sizes on this prime base. Give block $i$ total root probability
$p_i$ and spread it uniformly among its copies. Swapping the two finite
sums gives the exact identity
\[
 \sum_i p_i d_i^* =
 2q-1+\sum_j b_j\left(1-p_j-q\sum_{i\to j}p_i\right).
\]
For the ten-vertex base take $16p=(1,1,1,1,1,1,1,1,4,4)$. Its ten incoming
loads, in sixteenths, are $(16,16,16,16,16,16,16,13,16,16)$. The signed
margin per sampled line is therefore $5+3b_7/16$.
The four consecutive classes of sizes $4,4,1,1$ receive a quarter of the
probability each. Inside each four-vertex class the arcs form a directed
four-cycle. All external parents of a head belong to the preceding class.

Conversely, if a fixed root distribution works for all $L_i\ge2$, making
one block arbitrarily large forces its incoming load to be at most one.
Thus a block-size-independent repair is exactly the capstone's
`OneSidedBounds` on diameter-bounded bases. The existence of these weights
for an arbitrary such base remains open.

This bounded-diameter target suffices for literal CH. If $v$ cannot reach
$u$ in at most $q$ steps, erase $u$ and redirect its incoming arcs to $v$.
Any new short cycle would yield a short walk from $v$ to $u$. Extend a
child probability vector by zero at $u$. At the restored head $u$ its
incoming mass is bounded by that of $v$ in the child. At every surviving
head its load can only decrease. Induction on order gives the strict Lean
theorem [literal_CH_of_diameter_oneSidedBounds](DirectCHCapstone.lean).

### Eliminate a restored-head deficit exactly

For a nonnegative integer row measure $p$ of positive mass, write
$s_j(p)=\sum_i p_i-p_j-q\sum_{i\to j}p_i$. Start with one candidate
$p^{(u)}$ per deleted vertex $u$, extended by zero. Its only possible
negative coordinate is $s_u(p^{(u)})$. If this coordinate is negative,
write $d=-s_u(p^{(u)})$. For every other candidate replace $p^{(v)}$ by
\[
 d\,p^{(v)}+s_u(p^{(v)})\,p^{(u)} .
\]
This is a nonnegative integer measure of positive mass. Its slack at $u$
is zero. At a third head $j$ it gains the term
$s_u(p^{(v)})s_j(p^{(u)})$ in addition to $d\,s_j(p^{(v)})$.
Iterate on the remaining heads.

If a candidate pays its last possible deficit, normalize it to obtain
the parent root probability. If the last remaining head has negative
slack, work backward. At a removed pivot $u$, the current measure $r$
has zero slack at $u$ and strictly negative integer slack on the
heads already handled. Take $Kr+p^{(u)}$, with
$K=1+\max(0,\max_j s_j(p^{(u)}))$ over those heads. This makes the
slack strictly negative at $u$ and preserves strict negativity on the others.
With all vertices initially active, this constructs integer weights
strictly overloading **every** head. On a $q$-free graph these same weights
produce a literal CH counterexample via the existing cyclic lift on the
reversed graph. Lean checks both outcomes in
[oneSided_or_not_literal_CH_of_deletions](DirectCHCapstone.lean).

On the eight-vertex prime graph above, take the candidates
$a=(1,1,0,0,0,1,0,1)$ omitting 6 and $b=(2,2,1,0,1,1,0,1)$ omitting 3.
At heads $(6,3)$ the two slack vectors give $(-2,1)$ and $(2,-1)$.
Equal probabilities for the two separately normalized candidates overload
head 6 by $1/8$. The pivot instead produces $(a+b)/12$, with slack
$(0,0,2,0,2,1,0,1)/12$. On the tight circulants $C_{qd+1}(1,\ldots,d)$
every candidate has total slack zero because every tail has outdegree $d$.
The pivot therefore succeeds for **any** valid choice of deletion measures:
a strictly negative vector cannot have sum zero. More generally this proof
works whenever the candidates all have nonnegative total slack. The same
argument applies to a positive weighted sum of slacks because every operation
uses nonnegative coefficients. For any nonempty set of active heads $S$,
Lean proves that it suffices to have positive integer prices $b_j$ on $S$
such that $\sum_{j\in S}b_j s_j(p^{(u)})\ge0$ for every $u\in S$, provided
each candidate pays every head other than its own.
[Positive integer budget theorem](DirectCHCapstone.lean)
[Integer algorithm and positive and negative controls](check_deletion_balance.py)

The same eight-vertex certificate can be found by changing one failed child.
Keep $a$ and start the other child at $(1,1,1,0,0,0,0,1)$.
Their slacks on $(6,3)$ are $(-2,1)$ and $(1,-2)$, so every nonzero
nonnegative combination fails at one of the heads. Move one unit from
vertex 7 to vertex 4 in the second child. Vertex 7 points to 6 and vertex
4 misses 6. This changes its two slacks to $(4,-2)$ and keeps every
inherited bound. Twice $a$ plus this changed child now meets every bound.
The head prices $b_6=1,\ b_3=2$ certify exact balance for both candidates.

The verifier's `from_graph(rows, q)` constructs its child measures recursively
from the arcs. A child overload extends by zero: every positive-weight
vertex keeps the same strict inequality. A positive child measure can be
returned immediately when its restored head is also covered. Otherwise the
elimination above combines the deletion candidates. On the eight-vertex
prime graph this gives $(9,9,3,0,3,6,2,4)$ directly. The same procedure
returns integer root measures on CE13 through CE16 at cutoffs 3 through 6.
Lean proves the graph-only alternative in `integer_root_or_supported_overload`
and the exact equivalence with literal CH in
[literal_CH_iff_diameter_integer_roots](DirectCHCapstone.lean).
The unrestricted sign question is whether a $q$-free input can give
strict overload on the positive support.

A base certificate also supplies actual head bounds on each of its cyclic
block lifts. For block sizes $b_i=qL_i$, take a common multiple $H$ of all
$b_i$ and give every copy of $i$ mass $Hp_i/b_i$. Each copy in block $j$
has $L_j-1$ internal parents and receives all copies of each external parent.
Its incoming slack is exactly
\[
 H\,s_j(p)+(q-1)Hp_j/b_j .
\]
On the 630-vertex negative-score example, set $H=63$. The certificate
generated from the base arcs gives positive slack at all 630 heads.
[Lifted head-by-head verification](check_paired_image_cut.py)

### A cut can also close a branch directly

On a weighted vertex set $V$ let $S$ be a nonempty proper child and let
$w$ denote mass. A child witness $i\in S$ survives on $V$ whenever
\[
 q\,w(N^+(i)\setminus S)\le w(V\setminus S).
\]
Under this condition for every retained vertex, recursion in $S$ preserves
the actual witness. A directed separator $S,Z,Y$ with no arc from $S$ into
$Y$ suffices when $w(Y)\ge(q-1)w(Z)$. Lean proves the cut equivalence for
literal CH in `literal_CH_iff_exitCuts` and the separator implication in
`literal_CH_of_weighted_separators`.

In the 24-vertex example take $S$ to consist of types 0 and 9. The
outside has mass 18 and the union of the two exit neighborhoods has mass 12.
Each retained type individually sends mass 6 outside, so both meet the
budget exactly at $q=3$. The child selects type 9 and the full one-sided
load at that type is $4+3\cdot6=22\le24$. Type 0 by itself has load 32.
This descent uses the separate exits of the two actual tails.

## Weighted second-neighborhood results

The [degree-window and substitution proofs](NeighborhoodWeights.md) give a restriction on the
weights needed for the out-regular vertex sum, an exact four-root certificate on a 30-vertex
example, and a translated quadratic inequality for tournaments whose triangle-free arcs
form a series-parallel order. The fixed-cutoff Lean bridge is
`short_cycle_of_degreeWindowNeighborhoodSum`.

The [completed-support reduction and square-root constructions](SquareRoots.md) identify
the all-cutoff neighborhood test on arc-maximal supports with literal CH in
`literal_CH_iff_shortReturnComplete_neighborhood`. At cutoff three the note proves
the square-diagonal certificate on strongly connected bipartite orientations and gives
the remaining price inequality on nonbipartite prime completions. It also applies
`weighted_layer_of_transport` to balanced weights and to substitutions where a
single transport on the full graph fails.

The [transfer audit](PrimeTransfers.md) gives the Hall condition for replay on all
principal lifts and reconstructs the original 1,440 graphs. The
[one-pivot theorem](TranslatedPivot.md) proves the translated inequality past the
four-element $N$, with extensions to oriented graphs. The
[pure-math prompt](PureMathPrompt.md) collects the exact targets for independent work.

## Quick Compile Check

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dweak.linter.style.whitespace=true -Dlinter.deprecated=true -DwarningAsError=true \
  checkpoints/direct_capstone/DirectCHCapstone.lean
```

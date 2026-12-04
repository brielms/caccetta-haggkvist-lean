# Weighted Seymour, the CH homotopy and locally out-tournament graphs

The order-nine local-tournament census, the missing-matching theorem and the full-interval deletion certificates are in the [subsequent reduction results](ReductionResults.md).

## The degree theorem

Every nonempty finite triangle-free oriented graph has a vertex $u$ with $1+2d^+(u)+d^-(u)\le n$. Thus $2\delta^++\delta^-<n$. If $n\le3r$ and every outdegree is at least $r$, some vertex has indegree below $r$. At unit weights the project's weighted Seymour theorem gives a vertex with at least as many exact second out-neighbors as first out-neighbors. Triangle-freeness makes both sets disjoint from its in-neighborhood. The Lean adapter returns the same vertex in the original CH finset. [Degree theorems](SeymourHomotopy.lean)

Write $I_z=p(N^-(z))$, $O_z=p(N^+(z))$ and $M_z$ for the mass of nonneighbors distinct from $z$. The mixed incoming cost is $C_t p(z)=p_z+(2+t)I_z+(1-t)O_z$. Its exact second-neighborhood column slack is $1-C_t p(z)-(M_z-p(N^{--}(z)))$. A feasible cost certificate implies $1+(2+t)\delta^++(1-t)\delta^-\le n$ for $0\le t\le1$. An all-host proof for $t>614/693$ would improve the published 0.3465 threshold. At $t=1$ the degree inequality gives full triangle CH. [Column and degree bridges](SeymourHomotopy.lean) · [Hladký, Král’ and Norin](https://arxiv.org/abs/0908.2791)

The Fisher losing condition on this branch is $I_z\le O_z$. Equality holds wherever $p_z>0$. Consequently every losing support equalizer of $C_t$ on a triangle-free graph has value at most one for every real $t$. To certify weighted Sullivan with a losing density, a sufficient Seymour condition is $p(N^{--}(z))\ge I_z$ at every column, including columns outside the support. [Equalizer theorem](SeymourHomotopy.lean) · [Common-density implication](FisherInduction.lean)

## Extremizers with small minimum indegree

For any integer $r\ge1$, take the circulant on $3r+1$ vertices with forward steps $1,\ldots,r$. Add a vertex $x$ whose sole parent is 0 and whose successors are $1,\ldots,2r$. Each successor avoids the predecessors of 0, which rules out a triangle through $x$. The core is strongly connected and has arcs to and from $x$. The new graph has minimum outdegree $r$ and minimum indegree 1.

Uniform probability on the old core certifies **cost exactly one for the entire interval** as both players' strategy. Both loads on each core vertex equal one. At $x$, the incoming load is $((2+t)+2r(1-t))/(3r+1)\le1$. The transposed load is $(2r(2+t)+(1-t))/(3r+1)\ge1$. Lean proves the extension and saddle inequalities under abstract balanced-core mass hypotheses, even for $t\ge0$. The degree and strong-connectivity statements here follow from the displayed arcs. [Core extension](ImbalancedCore.lean) · [Circulant and its girth](../../LeanCH/BR/BRClosedNeighborhoodRepair.lean)

## Exact Colab results

The 4,551 distinct labelled hosts comprise 1,936 saturated graphs in the archive, 2,600 other triangle-free graphs and 15 constructed examples. Among them, 616 have $\delta^-<\delta^+$, including 165 strongly connected hosts. **Every graph has a single density feasible at both cost endpoints**, hence at every real parameter between them. The table gives exact minimax results, with margin measured as one minus the cost. [Summary by cohort](homotopy_summary.json) · [Primal and opposing strategies](homotopy_cases.jsonl.gz)

| Parameter | Cost exactly one, all graphs | Cost exactly one, strongly connected and imbalanced | Median margin, all graphs |
| --- | ---: | ---: | ---: |
| 0 | 2,361 | 40 | 0 |
| 1/4 | 1,573 | 18 | 431/10112 |
| 1/2 | 1,573 | 18 | 25/444 |
| 3/4 | 1,573 | 18 | 29/489 |
| 9/10 | 1,573 | 18 | 1105/18828 |
| 1 | 1,573 | 18 | 5/86 |

On 1,686 graphs, requiring the density to **optimize** the initial cost rules out every density feasible at the final endpoint. On 453 graphs, including 120 saturated ones, no original losing Fisher density is feasible at the initial cost endpoint. The six-cycle with extra arc $5\to2$ has exact joint margin $-1/33$ for these constraints. [Intersection results](homotopy_faces.json) · [Separating strategies](homotopy_faces.jsonl.gz)

For the stronger exact-neighborhood law, 4,523 graphs admit a constant density on the whole interval. On the remaining 28, an opposing strategy rules out every constant density. All 28 admit continuous-parameter certificates using affine or quadratic density polynomials on a total of 39 closed rational intervals. Each interval is certified separately at its shared boundaries. Products of the density polynomial and the affine payoff have rational Bernstein coefficients that are nonnegative in every column. This verifies the mixed law at **every real parameter on every tested graph**. The smallest observed failure of a constant density has eight vertices and joint margin $-1/78$. [Polynomial certificates](mixed_law_covers.json) · [Lean criteria](MixedCertificates.lean)

### Where the vendored proof needs more

The vendored reduction deletes arcs from a set into its outer boundary, accumulates strict cardinal-potential increments and uses a transitive blow-up to reach strict subset growth. The final pruning contradiction uses that strict growth. For the affected tail the incoming mass survives deletion. The altered arithmetic yields $\Delta\Phi<(1+t)w(Q)$ when $Q$ heads are removed. The original unit-weight step needs $\Delta\Phi<|Q|$. [Arc deletion](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Deletion.lean) · [Reduction](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Reduction.lean) · [Pruning entry](../shen_extension/vendor/seymour/OAI/Combinatorics/SecondNeighborhood/Main.lean)

On the directed path $0\to1\to2$, take $S=\{0\}$ and delete $0\to1$. At vertex 0 the mixed slack changes from $-t$ to zero. Adding the sole head to the boundary selection increases the vendored potential by exactly one. Thus the local strict-increment inference fails for every positive $t$. The terminal vertex still satisfies the mixed law. [Actual potential and path calculation in Lean](FisherObstructions.lean)

## Locally out-tournament graphs with triangles

**Every missing-star NoOutFork graph has a clique-supported losing Fisher density.** This covers a tournament missing one edge under the NoOutFork hypothesis. The same density certifies weighted Seymour, weighted Sullivan and all nonnegative mixed-law parameters. The proof uses the two induced tournaments obtained by omitting the center or all its missing neighbors. [All-order theorem](ForkMissingStar.lean) · [Weighted consequence](FisherInduction.lean)

Let $a$ be the center, $L$ its missing neighbors and $K=A-A^\top$. For $b\in L$ and $x\notin L$, $K_{ax}+K_{bx}\ge0$. On the tournament omitting the leaves, a failed leaf forces positive response at the center and hence zero center mass. On the tournament omitting the center, a failed center forces zero total leaf mass by cancellation of the internal leaf skew sum. If both candidates need repair, their supports lie in the common tournament core. A convex combination with zero center response pays every leaf simultaneously. The direct construction passed on all 5,823 non-complete missing-star hosts in the census, including 1,224 with one missing edge. [Constructor](fork_star.py) · [Counts by star size](fork_star_summary.json)

The branch also proves two induction steps. An orbit of locally dominated heads supplies a common density on the whole host even if some other out-neighborhoods are cyclic. A deletion lifts every common child density when nonnegative combinations of child Fisher and Seymour columns pay the two new columns. Product densities preserve both constraints under arbitrary nonempty substitution. [Dominated orbit](LocalHeads.lean) · [Deletion and substitution](FisherInduction.lean)

All 45,571 NoOutFork isomorphism classes through order seven have a common density. On 27,200 some losing density fails a Seymour column. On the remaining 18,371 every losing density works. The unique maximum-entropy losing density on the three-vertex path is $(1/2,0,1/2)$ and its middle column has slack $-1/2$. On the directed four-cycle, $(3,1,3,1)/8$ fails a supported column by $1/4$. [Census](universal_fork_summary.json) · [Face certificates](universal_fork_cases.jsonl.gz) · [Lean obstructions](FisherObstructions.lean)

| First applicable reduction | Graphs |
| --- | ---: |
| Sink | 12,557 |
| Tournament | 455 |
| Every arc in a directed triangle | 11 |
| Orbit of locally dominated heads | 30,923 |
| Deletion lifting every common child density | 1,623 |
| Triangle block substituted into a directed cycle | 2 |

The final two graphs substitute a directed triangle at one vertex of $C_4$ or $C_5$. A seeded, nonexhaustive sample of 6,256 extensions reaching order 11 found a base case or valid deletion on every host. The open structural step is to handle an arbitrary prime NoOutFork host where these reductions are unavailable. Li and Liang’s local-tournament theorem assumes tournament neighborhoods in both directions and uses $d^{++}+d^+\ge2d^-$ for Sullivan-2. The project row here is $w(N^{++})+w(N^-)\ge2w(N^+)$. [Induction certificates](fork_induction_cases.jsonl.gz) · [Extension sample](fork_extension_summary.json) · [Li and Liang](https://arxiv.org/abs/1812.01800)

## The fork defect

For ordered out-fork and in-fork masses $F_+,F_-$, the exact signed difference is $\sum_z p_z(O_z-I_z)(p_z+O_z+I_z)$. Every losing density therefore has equal in- and out-fork mass. Transitive triples may occur in a triangle-free host, and their terms cancel on reversal. [Signed identity](ForkSupport.lean)

Set $e_z=(p_z+3I_z-1)_+$. On a triangle-free host, $e_z^2\le\mathrm{missingCut}(z)$. At any threshold $t\ge0$ the stronger bound is
$$
 t e_z^2\le F_+ + \sum_{(u,v)\in K_z}p_up_v\big(t-p(N^-(u)\cap N^-(v))\big)_+ .
$$
Here $K_z$ consists of missing pairs with $v\to z$ and with $u$ neither a first nor an exact second predecessor of $z$. The fork term in CH finset notation uses the same local fork set as the main branch’s quadratic neighborhood identity. On the four-cycle the full-support density above has zero fork mass in both directions and $e_1=1/4$. The uncovered term is necessary for an estimate valid at every losing density. [Cut bound](SeymourHomotopy.lean) · [Threshold inequality and CH fork-set formula](ForkQuantitative.lean) · [Four-cycle certificate](FisherObstructions.lean)

Run `python homotopy_replay.py` in this directory with NumPy. The replay checks the archived LP saddles, interval coefficients, every census classification and the deletion multipliers in integer and rational arithmetic. Lean checks the general theorems and the path and cycle examples. The finite censuses use the solver-free Python replay. [Replay script](homotopy_replay.py)

# Four-vertex indegree CDF and the triangle threshold

The strongest unconditional four-threshold certificate in this run gives
\(\delta^+(G)/|G|<173277/500000=0.346554\) for every nonempty finite triangle-free oriented graph. The reciprocal is \(500000/173277=2.8855531894\ldots\). The threshold improves \(17/49\) by \(0.0003847755\ldots\). Hladký, Král’ and Norin prove \(0.34650\). [Counting flags in triangle-free digraphs](https://arxiv.org/abs/0908.2791)

| Input to the finite four-vertex certificate | Certified threshold | Verification |
| --- | ---: | --- |
| Minimum outdegree and rooted subset cuts | \(34665421/10^8=0.34665421\) | [Lean](CdfDistFlag.lean) |
| Those cuts and the indegree CDF second moment | \(86659/250000=0.346636\) | [Lean](CdfVarianceFlag.lean) |
| Four nested low-indegree root submeasures | \(173277/500000=0.346554\) | [Exact rational replay](cdf_replay.py) |

The weighted CDF and the first two finite graph implications are kernel-checked with guarded axioms `[propext, Classical.choice, Quot.sound]`. The four-mark implication has a rational SDP certificate and the finite soundness argument below. Its graph-to-SDP implication has not been formalized in Lean. The best four-threshold placement here was selected from eight tested configurations. The exact optimizing placement is open.

## The original 1% marked witness

Write \(D=d_y^-(U)\) for \(U\) distributed according to \(y\), and \(Q\) for the normalized marked root. Direct sums of the existing rational four-vertex coordinates give the following moments. [Source witness](flag_support_data.json) · [Moment calculation](cdf_moments.py)

| Observable | Exact value | Decimal |
| --- | --- | ---: |
| \(\mathbb E_yD\) | \(34651/100000\) | \(0.3465100000\) |
| \(\mathbb E_yD^2\) | \(31450878944428674829461016061456004998451051783987/261860268507839194381871943157826530000000000000000\) | \(0.120105578153\) |
| \(\mathbb E_QD\) | \(24084069610216513457120405489565223322387/78558080552351758314561582947347959000000\) | \(0.306576604735\) |

The variance is \(0.00003639805298\ldots\), with standard deviation \(0.00603307989\ldots\). Any probability law realizing these moments has at most \(1.257\%\) of its mass above \(0.40\) by the one-sided second-moment inequality. The marked mean lies below \(1-2\rho=0.30698\). A moment vector need not come from a graph.

## How much mass the original four-cut model permits

Let \(e_*(r)\) be the maximum \(e\) for which the original outregular `flag_support_model.py` permits \(e\) of the ordinary root law at indegree at most \(1-2r\). Each lower endpoint below has a rational, strictly feasible tuple in the reduced flag bases. Each upper endpoint has a rational Farkas separation. The interval widths are \(10^{-12}\) in absolute share.

| \(r\) | \(10^{12}\) times a feasible share | \(10^{12}\) times an infeasible share | Tested vertex floor \((3r-1)/2\) |
| ---: | ---: | ---: | --- |
| \(693/2000=0.34650\) | \(19093367583\) | \(19093367584\) | \(79/4000=1.975\%\), infeasible |
| \(34651/100000=0.34651\) | \(17724731023\) | \(17724731024\) | \(3953/200000=1.9765\%\), infeasible |

For the two vertex floors the exact normalized dual upper bounds are respectively
\(-1135089666039599009860413/12500000000000000000000000000000\) and
\(-4663379777872022781030961/25000000000000000000000000000000\).
The feasible and infeasible shares, multipliers, SOS factors, shifts and marked moments are stored together. [Certificates](cdf_evidence.json.gz) · [High-precision discovery](cdf_precision_mp.py)

### Exact algebraic specification of both critical shares

The following polynomial root convention specifies each endpoint exactly, independently of floating-point bisection. The coefficient generator emits both rational pencils using `python cdf_share_boundary.py --emit pencils.json`. This representation uses the constant term of an algebraic germ. A univariate minimal polynomial for either number has not been computed. [Pencils](cdf_share_boundary.py)

Let \(a v=b\) be the 186 normalization and marginal rows on 137 coordinates. Write \(K_j(e)v\) for the 282 scalars and 12 symmetric blocks. The coefficient of \(v_l\) in each block is the integer matrix \(K_{jl}(e)=K^0_{jl}+eK^1_{jl}\). The generator constructs these from the quarter-share slice. Only the 116 scalar and four matrix blocks of the complementary root measure vary with \(e\). Their sizes are \(1\) and \(2,7,6,6\), respectively. Write \(m_j=1\) for a moving block and \(0\) otherwise.

For positive infinitesimal \(t\), take the unique real share coordinate \(e(t)\) between the two rational endpoints in the table in a solution of the following polynomial equations. All square factors are real and square of the corresponding block size.
\[
\begin{aligned}
a v &= b,\qquad z=-t(1-e),\\
\sum_l K_{jl}(e)v_l-m_j z I &= X_j X_j^\top,\\
(a^\top u)_l &= \sum_j \langle K_{jl}(e),Y_jY_j^\top\rangle,\\
\sum_j m_j\operatorname{tr}(Y_jY_j^\top)&=1,\qquad b^\top u=z .
\end{aligned}
\]
Then \(e_*(r)=\operatorname{ct}_{t=0^+} e(t)\). Uniqueness concerns \(e(t)\); square factors and multipliers can have many choices.

To check the root convention, keep the fixed blocks feasible. This leaves a compact set of normalized ordinary and marked laws. For fixed \(e\), the largest common unscaled lower eigenvalue of the moving blocks, optimized on that compact set, is a continuous function \(f(e)\). Each moving block is a positive constant times a linear flag functional of \(P^\bullet-eH\). The corresponding scalar or matrix functional of \(H\) is nonnegative or PSD by the fixed marked constraints, so \(f\) is nonincreasing. The strictly feasible lower witness gives Slater’s condition at every \(e\) for this auxiliary SDP by moving the common lower eigenvalue sufficiently far below zero. The displayed equations give primal and dual attainment with the same objective. Thus their share coordinate solves \(f(e)=-t(1-e)\). The right side is strictly increasing. The two rational certificates force opposite signs for all sufficiently small positive \(t\). The unique root tends to the largest \(e\) with \(f(e)\ge0\), including if \(f\) has a zero plateau. Semialgebraicity gives the real algebraic germ and its constant term.

## Finite four-mark certificate

For a probability weight \(y\), let \(D^+,D^-\) denote weighted degrees and let \(B_r(t)=\min(1,\max(0,2r+t-1,r+2t-1))\). If \(D^+\ge r\), the mass of \(D^-\le t\) is at least \(B_r(t)\). On the nonempty bad set, apply the restricted Seymour row and then its reversed version. Orientation bounds the sum of the two external neighbor masses by the total external mass. The empty bad set has good mass one. The Lean statement allows arbitrary total mass. [Weighted proof](CdfLaw.lean)

At \(r=173277/500000\), take four thresholds \(1-2r+j(3r-1)/5\) for \(j=1,2,3,4\). They are \(0.3148244,0.3227568,0.3306892,0.3386216\). Each successive mark has mass \(19831/2500000=0.0079324\). Choose fractional submeasures in increasing threshold order, taking any unused eligible mass. This enforces the four cumulative lower bounds even when a vertex straddles a quantile.

Take a smallest finite graph violating the claimed triangle bound. Its minimum outdegree is at least \(r n\). For every nonempty proper \(S\), the induced graph has a vertex with internal outdegree less than \(r|S|\), so \(|N^+(S)\setminus S|\ge r(n-|S|)\). This is also valid for \(S=V\). Sample four vertices with replacement. The ordinary table has 52 isomorphism types with collision labels. Four normalized marked-root tables and the ordinary table give 668 coordinates. The remaining submeasure is obtained by subtraction. In a marked table, only the first vertex has a changed distribution. The other three remain independent ordinary draws. This supplies the marginal and normalization equations.

Rooted degree and subset inequalities are valid conditional on the three sampled roots. For a subset cut the tagged roots force a realized vertex into \(S\). The successor mask contains its entire out-image. The 39 PSD and localizing blocks are conditional Gram matrices or Gram matrices multiplied by nonnegative degree slack or marked indegree slack. The tags include coincident vertices. These observations give 145 raw equalities and 5,903 linear inequalities. The rational dual, its SOS factors and normalization shift give a strictly negative upper bound for zero. The proof uses only a minimum outdegree and the proved CDF. [Finite model](cdf_finite_marks.py) · [Threshold search](cdf_mark_refine.py) · [Exact dual check](cdf_solve.py)

The smaller Lean certificate uses \(\mathbb E[(D^- -139/400)^2]\ge11033/500000000\) at \(r=86659/250000\). An 80-step lower sum of the CDF proves the moment. Both Lean flag certificates check 1,768 orbits representing 37,765 admissible ordered distance configurations, including collisions. [Moment proof](CdfMoment.lean) · [Moment-to-flag proof](CdfRoot.lean) · [Certificate generator](cdf_export.py)

## Why the tested CDF hierarchy stops above HKN

At each of \(0.34650\) and \(0.34651\), a single exact rational moment table satisfies the whole lower envelope. Eight intervals run from \(1-2r\) to \(r\), followed by caps at \(0.358\) and \(0.38\). Allocate \(B_r(t_{i+1})-B_r(t_i)\) to a group capped at \(t_i\). The last group caps all remaining mass at \(0.38\). Monotonicity covers every intermediate real threshold. Coarser nested marks can be formed by splitting and summing these groups. Transferring a group to a higher cap adds a nonnegative multiple of its Gram matrix to the cap localizer.

Each table has 1,082 coordinates, 1,176 raw equalities, 5,288 inequalities and 58 PSD blocks. Replay restores the exact-outdegree null directions before testing positive semidefiniteness. It also embeds each table in the collision-aware minimum-outdegree model with the requested threshold chain. The separate five-threshold runs enforce a \(1/1000\) share even at \(1-2r\), where the proved numerical CDF lower bound vanishes. [Nested models](cdf_universal.py) · [Rational witnesses](cdf_evidence.json.gz)

The distance relaxation admits all directed pairs in \(\{1,2,3,\ge4\}^2\) consistent with girth greater than three, plus equality. There are 13 distinct-vertex pair labels and 1,815 admissible ordered distance triples on distinct roots. Map a forward arc to \((1,3)\), a reverse arc to \((3,1)\), a nonedge to \((2,2)\), and equality to itself. Every allowed fine one-arc transition maps to an allowed coarse transition. The three coarse labels themselves form a valid face of the fine local metric constraints. A coarse witness extends by zero onto the other types. A fine subset cut restricted to this face still has its forced root and contains every coarse successor of its source. Every refined Gram block restricts to a coarse Gram block or zero.

The enumeration generates the whole family of one-step subset cuts with up to three fixed roots and a root forced into the source set, as in the Lean distance verifier. For each target mask it includes every usable source profile whose entire successor set lies in that target. Removing a positive term or adding a negative term strengthens the inequality. This leaves 130 different ordinary and 347 different marked rows in the atomless calculation. Global realization of positive distance-two witnesses, simultaneous marks on several distinct roots, and extra structural information about a particular finite host could give further inequalities. The feasible tables certify an obstruction for the specified relaxation.

## A finite minimal equalizer and the vertex-mass floor

There is a stronger conclusion for a vertex-minimal **coefficient-three** weighted counterexample. Assume both positive endpoint equalizers, feasible coefficient-three duals on every proper induced host, \(s<1\), \(\nu=y/s\) and \(\rho=1/(3s)\). Then
\[
             \rho<5414/15625=0.346496,\qquad s>15625/16242 .
\]
This statement uses the hypotheses of the minimal weighted endpoint. Full triangle CH would require \(s\ge1\). A minimal counterexample to a different ordinary outdegree threshold need not have feasible coefficient-three children. [Endpoint cuts](EndpointCuts.lean) · [Minimum-outdegree marked certificate](cdf_endpoint_share.py)

Here is the transfer from the finite diagonal to the flags. Deleting \(v\) in the external boundary inequality gives \(\nu_v\ge(3\rho-1)/2\). On the original host \(d_\nu^+(v)=\rho-\nu_v/3\). Choose the vertex \(u\) given by the diagonal Seymour row. Substituting this exact outdegree gives \(d_\nu^-(u)+\nu_u/3\le1-2\rho\). Every vertex has a predecessor because a source would have \(x_v=1>s\).

Replace each vertex \(i\) by the \(k\)-fold lexicographic power of a directed four-cycle and give each clone mass \(\nu_i/h\), where \(h=4^k\). The fibre has both degrees \((h-1)/3\). Its proper and full induced subgraphs have pointwise weighted CH at coefficient three. For one four-cycle, a proper induced subset has a sink, and on the complete four-cycle the mean of the four diagonal rows equals the total weight. For substitution, apply the row law first to the occupied fibres with their total weights and then inside the selected fibre. This proves the hereditary assertion by induction. The substitution remains triangle-free. Every clone has outdegree at least \(\rho-1/(3h)\), and every clone of \(u\) has indegree at most \(1-2\rho\).

For an arbitrary nonempty subset \(S\) of clones, let \(m_i\) be its mass in fibre \(i\), and \(m=\sum m_i\). If \(S\) occupies every fibre, its out-image covers the whole host because every base vertex has a predecessor. The external boundary then has mass \(1-m\ge\rho(1-m)\). If the occupied base set is proper, coefficient-three feasibility on the proper occupied base set supplies an occupied \(i\) with \(m_i+3\sum_{i\to j}m_j\le m\). The hereditary row inside the selected fibre supplies a point of \(S\) with internal out-neighbor mass at most \(m_i/3\) inside that fibre. In this case the external boundary has mass at least \(\rho-1/(3h)-m/3\ge \rho(1-m)-1/(3h)\). The common bound \(\rho(1-m)-1/(3h)\) holds on every rooted subset cut. [Stronger cuts and their scope](FiveResults.md)

If \(\rho\ge r_0=5414/15625\), choose a fractional mark of mass \((3r_0-1)/2=617/31250\) in the good fibre. All marked points have indegree at most \(1-2r_0\). Sample the four vertices independently using the clone weights, with the first point drawn from the mark for the marked table. Pass to a convergent subsequence of the finite list of bounded flag coordinates. The degree and boundary errors tend to zero, the marginal identities persist, and the Gram cones are closed. This gives a feasible point of the minimum-outdegree one-mark model at \(r_0\). Its rational certificate has strictly negative Farkas upper bound, a contradiction. The argument uses finite substitutions and the corresponding limit of finitely many moments. It has an exact Python replay and a written mathematical proof.

## Replay

From the repository root, run `python checkpoints/fisher_ssnc/cdf_replay.py` with NumPy, SciPy, SymPy and CVXPY installed. This validates the stored data with integer arithmetic and fraction-free PSD checks. Running `python checkpoints/fisher_ssnc/cdf_export.py` regenerates both ordinary and variance Lean data and kernel-reduction shards. Discovery used Clarabel and SDPA-GMP on a dedicated Colab CPU. Exact verification uses no floating-point solver decisions. [Replay program](cdf_replay.py)

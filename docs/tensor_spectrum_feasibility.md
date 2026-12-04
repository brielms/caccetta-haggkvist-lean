# Can Euclidean tensor prices detect the CH triangle threshold?

**Verdict.** A shared label on disjoint vertex sets gives $5R+3\le 2n$ in every nonempty oriented graph without a directed triangle and with minimum outdegree $R>0$. Iterating the same graph estimate recovers the classical $(3-\sqrt5)/2\approx0.381966$ threshold. A four-site walk also distinguishes graphs that the two-step tensor identifies. Reaching $0.3465$ or $1/3$ would require a stronger graph-dependent comparison. The exact deficit at a marked arc and the limitations of the tested networks are given below.

## A working comparison below one half

Choose a vertex $u$ of indegree at least its outdegree, which exists by summing degrees. Let $O=N^+(u)$ and $m=|O|\ge R$. Within the oriented graph induced by $O$, choose $v$ whose internal indegree is at least its internal outdegree $t$. The internal in- and out-neighbors of $v$ are disjoint and omit $v$, so $2t\le m-1$. Now use a single label ranging over the disjoint union

$$
\{u\}\ \sqcup\ N^-(u)\ \sqcup\ O\ \sqcup\ \bigl(N^+(v)\setminus O\bigr).
$$

The last set cannot meet $N^-(u)$ because any such vertex closes the walk $u\to v\to w$ to a triangle. It omits $u$ by digon exclusion. This gives an injection from the disjoint union, of size $M$, into $V$. At each of three sites project the basis of $V$ onto the retained labels and relabel them by their bank and vertex. These local maps take $\Delta_n$ to $\Delta_M$. Theorem 1.1 gives $h\log_2 M\le h\log_2 n$ at every triangle of positive width. The graph gives

$$
M\ge 1+R+m+(R-t),\qquad 2M\ge3+4R+m\ge3+5R.
$$

This is an unconditional improvement over the orientation bound. Here geometry reproduces the cardinality of an actual packing. The same positive factor $h$ multiplies both sides and cancels. The [Lean counting proof](../checkpoints/tensor_pricing/NeighbourBudget.lean) proves the finite inequality on `QFree D W 3`. In the pricing interface, `restrict_copyLabel` constructs the local projection matrices for any injection of labels, and `priced_two_fifths` checks the resulting spectral comparison for $5R+3$ labels versus $2n$ labels. The directed four-cycle attains equality in the finite inequality.

**A specific target for a stronger comparison.** On an exact-$R$ source let $s=d^-(u)-R\ge0$. The Lean lemma `arc_budget` keeps the specified arc in its conclusion. The packing above has *exactly* $M=3R+1+s-t$ labels. If $t\le s$, this one arc already proves $n>3R$. When $t>s$, the deficit is exactly $t-s$ additional labels. A four-site return test could help if it extracts that much extra label capacity while preserving the same $u,v$ and accounting for labels already spent. The 31-vertex price separation alone gives no such payment.

There is a useful baseline for a future genuinely geometric improvement. If all smaller triangle-free induced graphs have a vertex of outdegree at most $c$ times their order, choose $v$ with $t\le cm$. The same packing gives $n\ge1+2R+(1-c)m\ge1+(3-c)R$. Starting at $c=1/2$, a universal bound $c$ thus improves to $1/(3-c)$, and iteration tends to $(3-\sqrt5)/2$. Equivalently use strong induction with that fixed point for a strict finite bound. This is the classical Caccetta–Häggkvist argument in price notation. Hladký, Král’ and Norin obtain $0.3465$ by flag algebras. Their result supplies a comparison benchmark and does not establish a limitation on all three-site prices. [Historical bound and attribution][historical] · [Flag-algebra paper][hkn]

## Testing the endpoint non-edge and asymmetric placements

Let $N_{uw}=1-A_{wu}$, including the diagonal. Under No3 the coefficient identity $W_{uvw}=A_{uv}A_{vw}N_{uw}$ is exact. It yields an explicit local preparation from independent matrices on edges 12, 23 and 13. Each site equates its two incident labels and retains the common vertex. For $a=d_{12}, b=d_{23}, c=d_{31}$ the budget is

$$
(a+b)\log_2\operatorname{rank}A+c\log_2\operatorname{rank}N .
$$

This adds a nonnegative term to the unmasked preparation's budget. Starting with $N$ alone and a local middle-site vector also fails on $C_4$. The input has flattening rank one across the middle site, whereas $W$ has rank four there. A cheaper *joint* preparation would have to exploit dependence between the tests.

For a directed $\ell$-cycle and any positive independent clone sizes, the quotient adjacency is a cyclic permutation. Its complement-transpose quotient is $J-P^\top$, invertible over $\mathbb Q$ since the constant mode has eigenvalue $\ell-1$ and the zero-sum subspace sees $-P^\top$. Cloning preserves both matrix ranks. Thus $H(W)=h\log_2\ell$ while the masked preparation costs exactly $2h\log_2\ell$ for **every** shape. The probe confirmed ratio 2 on $C_4,C_5$, balanced and unbalanced clones, for all 174 side triples. The general two-step results below also cover full-rank near-threshold examples.

## Four sites recover edge count and reveal a symmetry

Put $U_{uvwx}=A_{uv}A_{vw}A_{wx}$. Identify sites 1 and 3 at one point and sites 2 and 4 at distance one from them. The price is then $\log_2\operatorname{rank}M$ for the matrix $M_{(u,w),(v,x)}=U_{uvwx}$. Writing $D_E=\operatorname{diag}_{(v,w)} A_{vw}$ gives an exact factorization,

$$
M=(A\otimes I)D_E(I\otimes A).
$$

If $A$ is invertible, $\operatorname{rank}M=|E(G)|$. The checked `walkCut_rank` proves this for the actual Boolean CH graph over $\mathbb Q$. The invertibility condition matters. An independent blow-up of $C_4$ retains cut rank four while its edge count grows quadratically.

For the 31-vertex examples below, the ranks are 310 and 341, and the unit-distance price gap is $\log_2(341/310)=0.137504$. There is also a gap at **four distinct sites**. Move one leg from each end of the unit segment a perpendicular distance $\varepsilon=0.001$ to make a thin rectangle. Moving an $n$-dimensional leg costs at most its displacement times $\log_2 n$ in either direction. Hence the price gap remains at least $0.137504-4\varepsilon\log_2 31>0.11768$. This uses the full paper's compatible placement and wire transport. On $C_\ell$ and its independent clones the tensor itself is equivalent to a shared $\ell$-label. For a unit square its price is $2\log_2\ell$, and for a regular unit tetrahedron it is $(3/\pi)\arccos(-1/3)\log_2\ell$ by the polyhedral mean-width formula (exterior dihedral angle counted on six edges). [Wire transport, `2][prices]

The two forbidden returns **both** act on this cut. Each forces zero rows or columns indexed by a reverse arc, and digon exclusion also removes equal endpoint pairs. Consequently $\operatorname{rank}M\le n(n-1)-|E(G)|$. Even with invertible adjacency the resulting bound is $2|E(G)|\le n(n-1)$, already true of every oriented graph. The measured gap between 310 and 341 therefore detects density, without certifying CH.

There is a stronger control for the choice of tensor. In an additive Cayley graph with step set $S$, changing $S$ to $S+c$ sends every open path $(z_0,\ldots,z_k)$ to $(z_0,z_1+c,\ldots,z_k+kc)$. These are independent permutations at the sites, invertible in the reverse direction. Thus **every open-walk tensor, of any length, has identical price under this change, at every placement**. On $\mathbb Z_{3r+1}$ for $r\ge2$, steps $1,\ldots,r$ are No3, while steps $2,\ldots,r+1$ have the triangle $r,r,r+1$. Both have degree $r$, approaching $n/3$ from below. On $\mathbb Z_7$ their rooted triangle counts are 0 and 21, yet the arrays agree after relabelling. The probe checks all $7^4$ four-site entries. Lean's `walkWord_translate` proves the underlying coefficient identity for arbitrary length. A next tensor could keep an endpoint return relation in the *same vertex labelling* as the walk. A closed walk tests precisely the endpoint identification that the position-dependent translations can change.

## Where the direct sunflower substitution breaks

In the sunflower proof the tensor of independent word labels and purchased tests restricts to a **nonzero common word diagonal** times a fixed returned resource. The first required map already fails on substitution. On a repeated vertex, $W_{uuu}=0$ because CH graphs are loopless. On a nonconstant two-walk, the reverse-nonedge filter returns one under No3, leaving that nonconstant tuple alive. The closed directed-triangle indicator kills both types. This failure precedes any choice of Hilbert geometry. Adding loops repairs the diagonal, but incurs the fitting-matrix obstruction proved below. The missing object is a test that kills the unwanted tuples, retains enough common labels and has a graph-dependent net cost. A different aspect ratio becomes relevant once such a resource comparison exists. [Sunflower comparison and local returns][words]

## Lean interface

[SpectralPrice.lean](../checkpoints/tensor_pricing/SpectralPrice.lean) defines finite coefficient arrays over $\mathbb Q$, block sum, grouped tensor product, and sitewise linear restriction. `SpectralPrice` takes an injective placement of a finite site type in $\mathbb R^d$ with positive full width. Its `value` is normalized at zero and one, additive, multiplicative and restriction-monotone. Its binary-diagonal field uses the Gaussian support-function width for each nonempty subset. `cost` takes the scaled logarithm, with zero sent to $-\infty$. This is a parameterized interface. A two-site instance in mathematics is ordinary matrix rank with nonzero price equal to distance times log-rank. Upstream supplies finite-dimensional existence. The CH file assumes an instance only in the two comparison theorems that use it. It does not postulate an existence axiom. The method `cycle_of_walk_price_gap` takes a price floor and an actual cheap masked preparation on `QFree` and returns `CH.HasDirectedCycleAtMost D n 3`. The rank, walk-translation and counting results are unconditional with respect to the price interface. [Upstream Lean scope][scope]

## The graph and the Lean obligation

Take a nonempty, finite, loopless **oriented** graph with $n$ vertices and minimum outdegree at least $R>0$. The desired implication is that $n\le 3R$ forces a directed triangle. In the public CH formulation a digon already pays for a cycle of length at most three. Work over $\mathbb Q$ for the computations. For a zero-one adjacency matrix $A$, its integer trace $\operatorname{tr}(A^3)$ counts rooted directed closed three-walks. Zero trace alone permits the complete bidirected bipartite graph on two equal parts, with degree $n/2$ and no triangle. Keeping digon exclusion is essential. Taking the trace in positive characteristic can also conceal a positive count. The historical formulation is L. Caccetta and R. Häggkvist, “On minimal digraphs with given girth,” Congressus Numerantium 21 (1978), 181–187.

**Public repository.** At commit `019854c3`, `LeanCH/BR/CH/Conjecture.lean` defines `CH.Digraph` as a Boolean relation on natural labels restricted to `range n`, with `MinOutdegreeAtLeast` and `HasDirectedCycleAtMost`. The capstone converts a putative failure to `BRq2.QFree D W q`, which excludes closed walks of lengths $1,\ldots,q$. The existing statement `LeanCH.BR.ExtRowInduction.CHdegAt 3 R` is exactly the desired strict order bound for every nonempty `W` with degree floor $R$ and `QFree D W 3`. On the reduced host, `ShenCycleSuccessor.from_candidate` also supplies exact row size `OutEq` and a source of order at most $n$. Thus a proof of $3R<|V(\mathrm{source})|$ would contradict its order budget directly. [CH definitions][chdef] · [Walks and QFree][qfree] · [Degree interface][degree] · [Source reduction][source]

**Current open goals.** The public capstone attempts `proof : CH.CaccettaHaggkvistConjecture`. Its remaining gap appears as unsolved goals, with no `sorry` in that file. I ran `python evidence/check_snapshot.py` on the pinned public checkout. It verified the saved replay's 16 contexts and eight obligations under the reporter's counting convention. The contexts retain symbolic $q$, $R\ge10$, and either a shared-parent or a missed-parent deletion bank, eight contexts each. Specializing to $q=3$ activates the corresponding bank refinement. A more local route is `ShenCycleSuccessor.order_of_payment`. For one cycle and one marked vertex on it, this lemma needs disjoint sets of reachable, eligible labels covering each repeated-parent demand. A bound on a sum across different choices of cycle or vertex would still leave this witness open. The audit used the saved diagnostic rather than compiling the full capstone. [Capstone triangle branch][cap] · [Replay evidence][evidence] · [Payment and strict order bound][payment]

**Archived Markov route.** The indexed Drive corpus has a separate `CH.No3` with explicit loop, digon and triangle fields. In `CH.MarkovTerminal.CompleteLaw`, a `States.State n R` chooses exactly $R$ legal heads at each tail. `Kernel.value t G J` is the rational probability of a row-refresh chain **on graph states**. The defect grade is $d=\sum_u |G(u)\setminus J(u)|$ relative to the seed $G$. The marked coefficient sums the kernel over bad endpoints $J$ that retain the seed row at the mark and have that grade. A graph contradiction for each positive summand would eliminate that support. More precisely, `PaperMarkedTerminalGradeTruncation.zero` at $n\le3R$, $R<n$, $q\ge3$ needs vanishing only at time $n-1$ and grades $d+R^2<nR$. The separate all-clocks argument retains the first live clock, least grade, and marked law. An unmarked vertex transition $P$ does not supply a row-refresh coefficient or preserve its mark. The indegree dispersion measured below is a different statistic from $d$. [Corpus strategy map][corpus]

There is a direct way to see what degree information a marked tensor would need. In `PaperMarkedCoefficientRootSupport.iff_exists`, positive coefficient at clock $s$ and grade $d$ is equivalent to a bad exact-$R$ graph with a root $v$ satisfying two conditions on that same graph. At least $n-s$ vertices have the same row as $v$, and $d+\sum_{p\in N^+(v)} d^-(p)=nR$. Summing the rooted score over $v$ gives $\sum_p d^-(p)^2=nR^2+\sum_p(d^-(p)-R)^2$. Thus dispersion controls the *average* score. The coefficient also fixes the root's score and its row class simultaneously. The last three rows of the three-site table vary this dispersion while keeping the entire walk tensor in the same local-equivalence class.

The corpus sources for this comparison are `CH/GraphCore.lean` in the 4 November audited tree, and `CH/MarkovTerminal/CompleteLaw/{States,Kernel,EdgeDefect,PaperMarkedCoefficientRootSupport,PaperMarkedTerminalGradeTruncation}.lean` plus `CH/AllGraphs/Capstone.lean` in the 11 November corpus. Its capstone explicitly leaves the original-weight reverse comparison or an actual marked-source contradiction open. Corpus index queries for Strassen and sunflower also lead to Hall transport and set-intersection arguments. Their hypotheses differ from the spectral-point comparison here.

## What Family 379 prices

Place the three tensor legs at sites $1,2,3$. Let $a=d_{12}$, $b=d_{23}$, $c=d_{31}$ and $h=(a+b+c)/2$. Use base-two logs. For positive diameter, Theorem 1.1 gives a compatible price $H(T)=h\log_2 F(T)$ at these sites. The spectral point $F$ adds on block direct sums, multiplies on tensor products, and is monotone under independent local linear maps. Consequently $H$ adds on products, $H(0)=-\infty$, a wire of dimension $m$ between sites 1 and 2 costs $a\log_2 m$, and a common diagonal $\Delta_m=\sum_{i=1}^m e_i^{\otimes3}$ costs $h\log_2m$. Collinear triangles obey the same formula. If all sites coincide, every nonzero price is zero. [Main paper, Theorem 1.1][pdf] · [Triangle example and source][geom] · [Price calculus, `2][prices] · [Strassen's asymptotic spectrum][strassen]

A network upper bound needs a restriction from its input resources to the output. For example, the product of three independent rank-$m$ edge wires costs $(a+b+c)\log_2m$. Local contraction can only lower this. An ordinary sum of coordinate terms is a restriction of their block direct sum, giving an **upper** bound. Counting the nonzero terms does not give a spectral lower bound. The theorem determines the price of shared labels and wires. Evaluating an arbitrary tensor still requires a restriction, an equivalence or additional information about $F$. [Network and sum comparison][geom]

**Sunflower comparison.** The companion converts a set family into words. For three words, each coordinate in a sunflower is constant or has three distinct symbols. In a sunflower-free word family, the only tuples admissible at every coordinate are three copies of one word. Controlled local filters kill a partial repetition and return a fixed nonzero auxiliary tensor on a constant column. If the width of the union exceeds the sum of the group widths by $\rho>0$, the surviving diagonal costs an additional $\rho\log_2|\mathcal W|$, bounded by the sum of the filters' *net* costs over the coordinates. The fixed-petal bound relies on controlling those costs uniformly in the alphabet. For CH, forbidding a cycle initially kills the entire closed-walk tensor. Encoding a surviving diagonal and paying for the adjacency tests are separate requirements. Candidate 3 does the former exactly. [Companion manuscript and result][sun] · [Independent-to-shared-label comparison and proof][words] · [Equality filter][filter] · [Family index][history]

**Lean reuse.** Upstream `SpectralPlacementPrices.flatDiagonalLaw_chart` identifies diagonal price with normalized mean width on a finite-dimensional convex Euclidean chart, under isometry on the chart and joint convexity of the diagonal price in the stated CAT(0) setting. `meanWidth_triangle` computes the half-perimeter, including repeated or collinear points. `diagonal_triangle_le_half_perimeter` by itself gives an upper bound. Finite-site tensor restrictions supply a language for the graph maps. The scope document records finite-dimensional Euclidean existence over every field and the fixed-base uniform-set sunflower theorem. The arbitrary Hilbert-space extension and the paper's quantitative sunflower base are outside that Lean scope. Three sites need at most a plane. Upstream pins Lean 4.34.1. The CH project pins 4.35.0 and its vendored `OAI` library contains Seymour combinatorics. Reuse would require porting the relevant dependency closure. None of these abstractions supplies a graph restriction using the degree hypothesis. [Formalization scope][scope] · [Chart law][chart] · [Triangle width][width] · [Triangle upper bound][semi] · [Site restriction bridge][bridge] · [Upstream toolchain][toolchain] · [CH Lake configuration][lake]

## Candidate 1. Two-step walks and vertex Markov weights

Set $W_{uvw}=A_{uv}A_{vw}$. Write $m=\operatorname{rank}A$. There are two explicit preparations,

$$
 W=\sum_v (Ae_v)\otimes e_v\otimes(A^\top e_v)
   =(A\otimes I\otimes A^\top)\Delta_n,\qquad
 H(W)\le\min\{h\log_2 n,\ (a+b)\log_2 m\}.
$$

For the second preparation, put one copy of the matrix $A$ on each of edges 12 and 23. Each is locally equivalent to a rank-$m$ wire. The middle site identifies its two vertex labels and retains the common value. If $P_{uv}=A_{uv}/d^+(u)$, the walk tensor built from $P$ is obtained by invertible diagonal scalings at sites 1 and 2. Exact outdegree $R$ just multiplies $W$ by $R^{-2}$.

For the lower bound, positive minimum degree gives a shortest directed cycle of length $g$. It is induced, since any extra arc on it shortens the cycle. Keeping only its vertices at all three sites gives the walk tensor of a cyclic permutation, locally equivalent to $\Delta_g$. Hence $h\log_2g\le H(W)$, with $g\ge3$ in an oriented graph and $g\ge4$ under No3. At degree density exactly $1/3$, balanced independent blow-ups of $C_3$ attain $h\log_2 3$ at arbitrarily large orders. A degree-only lower bound growing with $n$ cannot hold throughout this regime. Even though $\#\operatorname{supp}W=\sum_v d^-(v)d^+(v)\ge nR^2$ (equality at exact $R$), this does not manufacture that many independent labels. Under No3, $W_{uvw}$ vanishes whenever $A_{wu}=1$. This is a joint condition on the endpoint labels.

**Exact collision near the threshold.** Invertible $A$ makes $W$ locally equivalent to $\Delta_n$ in both directions. On $\mathbb Z_n$ put arcs of forward steps $1,\ldots,t$. This adjacency is invertible whenever $\gcd(n,t)=1$ and the field characteristic does not divide $t$. Indeed, if all cyclic sums of $t$ consecutive coordinates vanish, subtracting consecutive sums makes the vector $t$-periodic modulo $n$. It is constant, then zero. Over $\mathbb Q$, take any even $r\ge2$ and $n=3r+1$.

| Steps | Minimum outdegree | Directed cycles of length at most 3 | Exact walk price |
| --- | ---: | --- | --- |
| $1,\ldots,r$ | $r<n/3$ | None. A sum of at most three steps is between 1 and $3r<n$. | $h\log_2 n$ |
| $1,\ldots,r+1$ | $r+1=\lceil n/3\rceil$ | Steps $r,r,r+1$ close a triangle. | $h\log_2 n$ |

Both graphs are oriented and both adjacency matrices are invertible since $\gcd(n,r)=\gcd(n,r+1)=1$. This collision holds for **every** invariant monotone under local restriction on these tensors, including all Euclidean placements. The walk price allows independent changes of basis at its two endpoints. The condition that an endpoint arc closes the walk refers to those endpoints in the original vertex basis. Analogous collisions exist in each fixed positive characteristic. For odd prime $p$, take even $r\equiv1\bmod p$. For $p=2$, take odd multiples of five $r\ge5$ and use $t=r+2$ in the upper-density graph. Then $t$ is odd, $\gcd(n,r+2)=\gcd(5,r+2)=1$, and the same triangle survives.

## Candidate 2. Impose the closing arc

Set $C_{uvw}=A_{uv}A_{vw}A_{wu}$. Three rank-$m$ edge matrices and local equality of the two incident labels at each vertex give $H(C)\le(a+b+c)\log_2m$. A two-site mask depending on $(w,u)$ cannot simply be assumed to be a free product of endpoint maps. This construction explicitly pays for that mask.

Under No3, $C=0$ and the exact upper price is $-\infty$. If a directed triangle exists, projecting the three sites to its three vertices yields $\Delta_3$ up to local relabelling. Then $H(C)\ge h\log_2 3$. Even the weakest proposed degree-only lower bound, $H(C)>-\infty$, says exactly that there is a triangle. The trace or a count of open walks gives no independent proof of it. The statement concerns the actual support, so it also applies over fields where the trace count cancels.

## Candidate 3. Keep the diagonal and test the off-diagonal triples

Let $B=I+A$ and $D_{uvw}=B_{uv}B_{vw}B_{wu}$. On a loopless oriented graph a repeated pair of labels in a nonconstant surviving triple would give a digon. Three distinct surviving labels would give a triangle. Thus on No3, **$D=\Delta_n$**, giving exactly the output lower bound $h\log_2 n$. The three-edge preparation gives the input budget $(a+b+c)\log_2 k$ for $k=\operatorname{rank}B$. To get a contradiction from degree via this budget would require $k^2<n$.

There is an algebraic obstruction before the degree is used. With $\circ$ denoting entrywise product, $B\circ B^\top=I_n$ on **every** oriented graph. The entrywise product of two rank-one matrices has rank at most one. Expanding both factors in rank-one terms gives

$$
 n=\operatorname{rank}(B\circ B^\top)\le k^2 .
$$

Consequently the input budget always covers the diagonal. This is the fooling-set rank bound, here applied to the proposed CH filter. [Fooling sets and rank][fooling]

**Changing the triangle or the three fitting matrices cannot rescue this comparison.** Allow independent matrices $B_1,B_2,B_3$ on edges 12, 23, 31, with nonzero diagonals and off-diagonal support contained in the same directed edge set, written in cyclic orientation. This includes choosing arbitrary edge weights and deleting supported entries. Any two satisfy $B_i\circ B_j^\top$ diagonal of full rank. Write $L_i=\log_2\operatorname{rank}B_i$. Then $L_i+L_j\ge\log_2 n$ for each pair. Multiply these three bounds for pairs $12,23,31$ respectively by

$$
 (a+b-c)/2,\qquad (b+c-a)/2,\qquad(c+a-b)/2.
$$

All multipliers are nonnegative, and their sum is $h$. It follows that

$$
 \underbrace{aL_1+bL_2+cL_3}_{\text{three independent rank wires}}
 \ \ge\ h\log_2 n .
$$

Under No3 the output is a diagonal with nonzero coefficients, locally equivalent to $\Delta_n$. The inequality is valid over every field and for degenerate triangles as well. Degree-dependent fitting weights obey the same bound. A joint filter with a cheaper *net* cost, for example one that makes use of the actual marked return incidences, would require a different restriction and its own proof.

## Blow-ups and numerical checks

Independent clones and lexicographic powers have different effects. Replacing every vertex by $t$ independent clones scales both $n$ and $R$ by $t$. For $W$ (also for $C$), independent cloning with any positive class sizes replaces each basis vector by the sum of its clones at each site. Projection onto one representative per class reverses these maps, so the price is unchanged. In contrast, $I+A$ on the cloned graph retains a separate diagonal entry for **each clone**. This explains the different scaling of the two filters.

For the lexicographic product $G[H]$, inter-fibre edges follow $G$ and the graph inside a fibre is $H$. No3 persists when both factors are No3, by projecting a short cycle to the outer coordinates. The minimum outdegree is $|H|\delta^+(G)+\delta^+(H)$. Thus $C_4^{[k]}$ has $n=4^k$, $R=(4^k-1)/3$ and approaches $1/3$ strictly from below. This rules out a uniform positive *density gap* below $1/3$. It does not exclude a strict finite-order bound $n\ge3R+1$. The adjacency of $G[H]$ is $A_G\otimes J_{|H|}+I\otimes A_H$. Family 379 multiplies spectral values under the ordinary tensor product. The corresponding entrywise-coordinate graph product has adjacency $A_G\otimes A_H$ and multiplies degree densities. Lexicographic powers therefore need a separate transport argument.

The [Python probe](../tools/tensor_spectrum_probe.py) uses exact rational ranks via SymPy and checks the rooted cycle count against the matrix trace. It computes the walk price exactly by quotienting vertices with identical incoming **and** outgoing neighborhoods. Each quotient in the table has invertible adjacency, certified by its rank. Logs are rounded only for display. The following prices use $a=b=c=1$. The last column is the three-wire **upper budget** for $I+A$. Its exact output price on a zero-trace row is $1.5\log_2 n$.

| Graph | $n$ | $R/n$ | $\sum_v(d^-(v)-R)^2$ | $\operatorname{tr}(A^3)$ | $H(W)$ | $I+A$ wire budget |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| $C_3$ | 3 | 1/3 | 0 | 3 | 2.377 | 4.755 |
| $C_3$, four clones each | 12 | 1/3 | 0 | 192 | 2.377 | 10.755 |
| $C_4$ | 4 | 1/4 | 0 | 0 | 3.000 | 4.755 |
| $C_4$, three clones each | 12 | 1/4 | 0 | 0 | 3.000 | 10.755 |
| $C_4$, class sizes $(1,2,3,4)$ | 10 | 1/10 | 28 | 0 | 3.000 | 9.966 |
| $C_4^{[2]}$ | 16 | 5/16 | 0 | 0 | 6.000 | 10.755 |
| $C_4^{[3]}$ | 64 | 21/64 | 0 | 0 | 9.000 | 16.755 |
| $\mathbb Z_9$, steps $1,2$ | 9 | 2/9 | 0 | 0 | 4.755 | 8.422 |
| $\mathbb Z_9$, steps $1,2,4$ | 9 | 1/3 | 0 | 27 | 4.755 | 9.510 |
| $\mathbb Z_{31}$, steps $1,\ldots,10$ | 31 | 10/31 | 0 | 0 | 7.431 | 14.863 |
| $\mathbb Z_{31}$, steps $1,\ldots,11$ | 31 | 11/31 | 0 | 186 | 7.431 | 14.863 |
| $\mathbb Z_{31}$, nine heads, no edit | 31 | 9/31 | 0 | 0 | 7.431 | 14.863 |
| Same, edit tail 0 | 31 | 9/31 | 2 | 0 | 7.431 | 14.721 |
| Same, edit tails 0, 2, 4 | 31 | 9/31 | 6 | 0 | 7.431 | 14.422 |

Each edit replaces step 2 by step 10 at the named tail, retaining exact outdegree nine. Three steps sum to at most 30, so these are certified No3 controls even before counting. In the unbalanced $C_4$ row, $R$ means the minimum outdegree and the displayed sum is dispersion about $R$. In an exact-$R$ row it is $n$ times the indegree variance.

Reproduce with `python tools/tensor_spectrum_probe.py` from the repository root (Python 3 and SymPy). All 14 graphs passed across 174 ordered integer side triples in $\{0,\ldots,6\}^3$ with positive diameter satisfying the triangle inequalities. This includes coincident sites and collinear triples. The probe prints a price interval when only bounds are known for the closed tensor. The identities and inequalities above establish the conclusions for all real side lengths independently of the scan.

The marked route would additionally require a certificate eliminating positive terms at the actual clock and defect grade. An unmarked rank bound and an arbitrary vertex relabelling do not supply that transport.

[historical]: https://www.theoryofnumbers.com/melnathanson/pdfs/nath2009-128.pdf
[hkn]: https://arxiv.org/abs/0908.2791

[chdef]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/LeanCH/BR/CH/Conjecture.lean
[qfree]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/LeanCH/BR/BRq2Walk.lean#L20-L27
[degree]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/checkpoints/pair_count_20261130/ext_row_induction.lean#L9-L16
[source]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/checkpoints/shen_extension/TightCycleSuccessor.lean#L290-L298
[cap]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/checkpoints/shen_extension/Capstone.lean#L1264-L1271
[evidence]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/evidence/README.md
[payment]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/checkpoints/shen_extension/TightCycleSuccessor.lean#L300-L313
[corpus]: https://drive.google.com/file/d/1FBvQsFY-ZA0QougAbvb8SA5YViuTnh10/view
[pdf]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf
[geom]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/intro.tex
[prices]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/build/prices.tex
[strassen]: https://doi.org/10.1515/crll.1988.384.102
[sun]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf
[words]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/words.tex
[filter]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/An-exponential-bound-for-sunflowers-November-24-2026/build/plane.tex
[history]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/history.md
[scope]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/379.md
[chart]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L109
[width]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean#L51-L54
[semi]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/TriangleSemiperimeter.lean#L39-L44
[bridge]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/LinearAlgebra/SpectralBooks/SiteRestrictionBridge.lean#L87
[toolchain]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/lean-toolchain
[lake]: https://github.com/brielms/caccetta-haggkvist-lean/blob/019854c3d309b0488d5d19cb3d0f15789b9a0aaf/lakefile.toml
[fooling]: https://arxiv.org/abs/1208.2920

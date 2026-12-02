# Extremal indegrees and missing two-step paths

The degree-17 proof needed a ceiling of 18, at least 13 paths to a partner of indegree at most 13, and at most two exceptional maxima. Those path and degree estimates came from the order-51 tables. A single row replacement only bounds the rank of the head it removes.

[BundleSwitch.lean](BundleSwitch.lean) moves several arcs with one common head at once. In a regular triangle-free orientation maximizing the sum of squared indegrees, write \(I_b\) for the indegree of \(b\). Let \(U_y\) consist of the vertices nonadjacent to \(y\) which \(y\) cannot reach in two steps. For every \(b\),

\[
|N^-(b)\cap U_y|\le (I_b-I_y)_+.
\]

Every tail in the intersection can redirect its arc from \(b\) to \(y\) in the same graph. If the intersection has size \(k>0\), the change in the sum of squares is \(2k(I_y+k-I_b)\). Summing the bounds for all \(b\) gives \(r|U_y|\le\sum_b(I_b-I_y)_+\). Lean 4.35.0 checked the file with zero diagnostics and the standard axiom guard.

[RankSaturation.lean](RankSaturation.lean) passed Lean with zero diagnostics and the standard axiom guards. Among the regular orientations with a prescribed indegree ceiling \(H\), choose one maximizing the descending list of indegrees. For each root \(y\), every nonempty \(T\subseteq U_y\) with \(I_y+|T|\le H\) contains a vertex whose entire row has indegree at least \(I_y+|T|\). Otherwise each member of \(T\) can give up one arc to a head below that level. The switches produce a new column at the level and retain every previous column there or above it. In particular if \(I_y<H\) and \(1+r+H+|N^{++}(y)|\le n\), at least \(r\) vertices attain \(H\). The version without a ceiling says that when \(k=|U_y|>0\), at least \(r\) vertices have indegree at least \(I_y+k\).

[BandSaturation.lean](BandSaturation.lean) develops the corresponding statement with both a floor \(\ell\) and a ceiling \(H\). In the same switching argument, distinct donor columns strictly above the floor can each lose one arc. If \(T\) could lift \(y\) to level \(L=I_y+|T|\le H\), some subset of \(T\) has fewer eligible donor columns than tails, by Hall's theorem. Therefore \(\#\{b:I_b=\ell\text{ or } I_b\ge L\}\ge r+1-|T|\). Setting \(L=H\) gives a count on the two endpoints of the band. Lean 4.35.0 verified both the Hall obstruction and the endpoint count with zero diagnostics and the standard axiom guards.

The [CP-SAT probe](rank_boundary.py) tested the rank constraints just above the triangle boundary. At \(r=2,n=8,H=3\) the solver certified a maximizing graph with four indegree-1 vertices and four indegree-3 vertices. All eight vertices lie on the endpoints of the band despite regular outdegree and absence of short cycles. At \(r=1,n=5,H=2\) a root with two missed neutrals attains the rank bound with exactly one top column. These examples require an order-sensitive argument to improve the bounds. The run also reported an optimum at \((r,n,H)=(2,9,4)\) and a feasible graph with unproved optimality at \((3,11,4)\). The detached job on the shared durable Colab session `tri13-maxroot` ran as PID 276295 and exited zero. [Solver output](rank_boundary.log).

The reduction to the bounded-spread family keeps both bounds fixed relative to \(r\) while \(r\) grows. These switching results supply a constraint on that family. The remaining obligation is to rule out both possibilities at \(n=3r\). Every below-ceiling root could have more than \(n-1-r-H\) strict second neighbours, or the required endpoint population could exist. The inequalities allow \(U_y\) to be empty at every root. No new full triangle rung follows from these results alone.

## One vertex below the boundary

[OppositePaths.lean](OppositePaths.lean) counts two-step walks without losing the two root labels. Write \(P(u,v)=N^+(u)\cap N^-(v)\), let \(c(u,v)\) be the number of common parents, and let \(t(u,v)\) be the number of common heads. If every neutral pair satisfies \(|P(u,v)|+|P(v,u)|\le K+c(u,v)\), then

\[
d(d+1)\le K(n-1-2d).
\]

The two-step walks from each root either traverse an arc within its row or reach a neutral vertex. Every unordered nonadjacent pair within the row accounts for one missing internal arc. Summing these omissions across all rows counts the common parents of the neutral pairs. At \(n=3d-1\), taking \(K=d+3\) makes the right-hand side \(d(d+1)-6\).

Consequently some neutral pair has \(|P(u,v)|+|P(v,u)|\ge d+4+c(u,v)\). For these same two roots each directional set has at least \(4+c(u,v)\) vertices, \(2t(u,v)+c(u,v)+4\le d\), and every pair across the two sets is nonadjacent. Indeed both cross directions would close a triangle. The argument applies to the graph chosen by indegree maximization and uses no assumption about the sizes of its degree classes. When the preceding full rung is available, deleting the two roots forces a common parent and gives at least five vertices in each directional set. That induction hypothesis is additional in this last assertion.

Lean 4.35.0 verified the pair and its rectangle bounds with zero diagnostics and the standard axiom guards. The outstanding implication is to exclude the displayed rectangle at order \(3d-1\) in the band-extremal graph. The rectangle can occur just two vertices above that order for arbitrarily large degrees. For \(j\ge2\), substitute the interval circulant on \(3j+1\) vertices with steps \(1,\ldots,j\) into each vertex of a directed square. The result has order \(12j+4\), indegree and outdegree \(d=4j+1\), and no cycle of length at most three. Two vertices in opposite square blocks have \(3j+1\) intermediates in each direction and no common parents. This construction explains where the exact order still has to enter.

[OppositeCut.lean](OppositeCut.lean) retains a prescribed vertex set \(S\). Give each arc \(a\to b\) weight \(I_a+|N^+(a)\cap N^+(b)|\). If no heavy pair has its first root in \(S\), the outward flow across its cut minus the inward flow is at least

\[
6|S|+(d+4)\sum_{y\in S}(I_y-d).
\]

This holds at \(n=3d-1\), including when \(S\) is an indegree class of the selected extremal graph. The root identity used to prove it works for every order. Each directed edge internal to \(S\) contributes the same weight to both sides.

For any heavy pair put \(P=P(u,v)\), \(Q=P(v,u)\), and \(c=c(u,v)\). Every \(a\in P\) reaches all of \(Q\) in two steps and satisfies \(I_a+|N^0(a)\setminus Q|+c+6\le d+|P|\), where \(N^0(a)\) is its neutral set. Under the floor \(I_a\ge d-2\) for all \(a\in P\), both sizes \(4+c\) and \(5+c\) are impossible. At the first size all the vertices in \(P\) have precisely \(Q\) as their neutral set; two such vertices would be comparable and would have strictly different outgoing ranks. At the second size they each have at most one neutral outside \(Q\). They all have outgoing rank \(d\) outside \(Q\), so the equal-rank bound gives \(|P|\le4\). Thus both sides have at least \(6+c\) in the tight-floor branch. The deeper-indegree branch and the pairs with two larger sides remain open. Lean 4.35.0 checked the cut formula and the floor-side exclusion with zero diagnostics and the standard axiom guards.
## Degree 18 and the three-vertex constraints

Fix a pair of nonadjacent roots and classify every remaining vertex by its arc to or from each root. For the recorded profiles at order 54, each of the opposite path sets has 11 vertices. The [flag probe](rectangle_flags.py) chooses up to three further vertices without replacement. It enforces agreement of pair and triple frequencies, the absence of short cycles, the exact outgoing degree conditioned on a pair, and the incoming ceiling. For a vertex of each type it also requires the matrix of second moments of its neighbour counts to be positive semidefinite.

At order 53 the solver reported the sample profile infeasible with the moment constraints. At order 54 it reported both sample profiles feasible, one for ceiling 19 and one for ceiling 20. Repeatedly applying the proved lower rungs within a path set of current size $s$ gives a vertex with at most $\lfloor(s-1)/3\rfloor$ outgoing arcs to that set. Assigning a distinct type to each of the 11 successive witnesses on each side increases the model to 37,612 variables. HiGHS reached its 60-second LP limit on each profile. SCS returned `optimal` for both semidefinite problems, with reported primal residuals below $8\times10^{-8}$. The seven-vertex circulant passed as a positive control. These floating-point results give neither an exact feasibility certificate nor a digraph. A proof must rule out globally consistent adjacencies across the two sets and the rest of the graph.

The jobs ran detached on the named Colab CLI runtime `tri-rectangle-flags` and exited zero. Reproduce the variants with `--sdp`, `--rounds 15`, `--sdp --peel 2`, and `--limit 2 --sdp --peel 11`. [Moment results](rectangle_flags.log), [successive square cuts](rectangle_square_cuts.log), [two witnesses](rectangle_two_rows.log), [all 11 witnesses](rectangle_all_rows.log)

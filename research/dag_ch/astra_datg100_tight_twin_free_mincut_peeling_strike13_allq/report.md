# A single twin pair, minimum fragments and backward packing

**DATG 100 · All-cutoff strike 13 · Mathematical report**

## Results and scope

The two orders in this problem play different roles. At \(n\le qd\) we study a hypothetical literal failure by induction on smaller graphs. At \(n=qd+1\) we give a new reduction to **one** two-sided pair. The graph can have no other proper nonsingleton module, its quotient by the pair can be prime, and one arc replacement suffices to obtain a prime graph with both neighborhood maps injective. Both graphs have connectivity linear in their order along the construction. This is a conditional construction from a failure, with the converse proved below.

For unrestricted indegrees we prove the order bound for \(q\ge 2d-4\) and also when \(h=2d-q\ge5\) and \(40h^2\le d\). Every forward minimum fragment of a least literal failure has size at least \(2q+2\). The report gives stronger bounds at the first two connectivity deficits, a classification at deficit three with a specified fragment, and two weighted tests with opposite outcomes on infinite families.

All universal claims below are mathematical proofs. The [exact verifier](verify_astra_datg100.py) tests their finite ingredients and examples. **The unrestricted conjecture and Gate 17 remain open.** There is no claim of a new Lean build or of historical priority.

### Source audit

| Source | Point used or checked |
|---|---|
| [Core](../../../LeanCH/DATG/Core.lean), [OperadAndTightTwinEquiv](../../../LeanCH/DATG/OperadAndTightTwinEquiv.lean), [Capstone](../../../LeanCH/DATG/Capstone.lean) | Literal quantifiers, two-sided definition, stronger out-only proof obligation at gate 17 |
| [V97](../astra_w2_2_even_return_stationary_allq_ch/report.md), [V100](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) | Parity splitting, full connectivity, duplication and saturation |
| [V101](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md), [V105](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md), [Wave 5 §1](../astra_w5_1_twin_classification_kappa_d2_and_subquad_deficit/report.md) | At connectivity \(d-1\) the general nonregular order estimate in V101 is \(n\ge qd\). The tight classifications one and two below full connectivity use double regularity. |
| [V99](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md), [V102](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md) | The small-degree and half-codegree conclusions of V102 have a two-cutoff scope. Retaining the other radii is essential. |
| [P74](../astra_datg74_prime_positive_tight_rigidity_and_woodbury_strike5_allq/report.md), [P83](../astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md) | Minimal **weighted** failures, degree reduction, deletion actions and repaired profiles |
| [P4](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md), [P38](../astra_datg38_continuum_descent_poset_and_bilateral_moser_allq/report.md) | The two shores of a directed cut, rooted ball pins and fixed averaging |

The table identifies provenance and scope. The arguments below do not use the earlier classifications or a conjectural lower bound as a black box.

## 1. Quantifiers and the two minimality arguments

Fix an integer \(q\ge2\). Graphs are finite, nonempty and oriented, with tail-row adjacency \(A_G\), open successors \(O(x)\), open predecessors \(I(x)\), and \(d=\delta^+\). A bound stated for a degree floor allows \(d\le\delta^+\). Letters \(A,B\) also denote shores when there is no ambiguity. Freeness excludes positive closed walks of length at most \(q\). A shortest positive closed subwalk is a directed cycle. Write \(\Gamma X=X\cup O(X)\), \(\partial X=\Gamma X\setminus X\), \(B_j(x)=\Gamma^j\{x\}\) for **closed** balls unless explicitly qualified as positive, and \(L_j=B_j\setminus B_{j-1}\). A module is a set whose members have identical incidences in both directions with every outsider. Prime excludes proper nonsingleton modules. A one-sided twin pair has equal open rows in the indicated direction. A two-sided pair has both equalities.

The contrapositive of the literal Lean predicate is
\[
  {\cal L}_q:\qquad G\text{ free}\ \Longrightarrow\ n\ge qd+1.                 \tag{1}
\]
Here is the complete tight predicate from the Lean file.

~~~lean
def TightTwinFree (q : ℕ) : Prop :=
  ∀ (n d : ℕ), 0 < d → n = q * d + 1 → ∀ D : OrientedDigraph n,
    DATGStrong D → (¬ D.hasDirectedCycleLe q) → D.Outregular d →
      ¬ ∃ u v, u ≠ v ∧ D.outNbrs u = D.outNbrs v ∧ D.inNbrs u = D.inNbrs v

~~~

A witness **against** the predicate is strong, free and exactly outregular at the larger order, with a two-sided pair. The capstone clears the incoming equality as a possible strengthening. The interval \(I(qd+1,d)\) on a circle with steps \(1,\dots,d\) is strong by step one, free by the step sum, and twin-free on both sides since a proper consecutive interval has a unique initial point. At \(q=2\) orientation gives \(nd\le n(n-1)/2\), and at tight order all unordered pairs must be joined.

Put \(M=I+qA_G\), \(N=M-J\), with \(J\) all ones, and
\[
 v_q=\max_{w\in\Delta}\min_i(Mw)_i
     =\min_{p\in\Delta}\max_j(M^\top p)_j .                                  \tag{2}
\]
Indeed the right side bounds the left by pairing. If the convex hull of the rows misses the closed lower orthant with upper corner \(t\mathbf1\), take a shortest vector from the orthant to that hull. It exists by compactness of the hull, projecting onto the orthant coordinatewise. Differentiating squared distance along a segment in either set gives strict separation by this nonzero vector. Its coordinates are nonnegative by unboundedness below. Normalizing by their sum gives a column law with all scores above \(t\). This proves (2), with attainment by compactness. A dual is a probability \(p\) with \(M^\top p\le\mathbf1\). A positive tight pair consists of positive probabilities \(w,p\) equalizing both systems at one. Pairing forces every optimal opponent to equalize, and \(M\equiv I\bmod q\) makes each law unique. The adjugate numerators of either solution are \(1\bmod q\), so no entry of either equalizer can vanish.

**Lemma 1.1 (universal transfer and saturation).** At a fixed cutoff, (1) is equivalent to \(v_q\le1\) on every free graph. Under (1) every free graph with \(n=qd+1,\ \delta^+\ge d\) has exact outdegree \(d\), a positive tight pair with uniform \(w\), and no safely insertable missing arc.

**Proof.** Approximate a strict witness by positive rational masses and clear to positive integers \(a\) with \(Ma\ge(\sum a_i+1)\mathbf1\). Replace \(i\) by \(I(qLa_i+1,La_i)\), using complete joins along old arcs. A mixed return projects, after suppressing internal steps, to a positive base return no longer than itself. An internal return costs more than \(q\) steps. Every outdegree is at least \(L(1+\sum a_i)\), while the order is \(qL\sum a_i+n\). Take \(qL\ge n\). Conversely uniform input gives (1). At the larger order pair a dual with uniform input. Every load must be one, so the modular observation makes the dual positive and every outdegree exact. A safe insertion would contradict this same conclusion on the enlarged graph. \(\square\)

If \(O(u)=O(v)\) for distinct vertices the pair is nonadjacent and inserting \(v\to u\) is safe. A short new cycle would give a positive walk from \(u\) to \(v\) of length at most \(q-1\), closing upon changing the first tail to \(v\). Reverse the argument for equal incoming rows. This proves the forward implication of Gate 17. Section 2 proves the converse in a narrower class.


**Lemma 1.2 (literal minimum).** Suppose (1) fails and minimize order among literal failures. Write \(n=qd-r\). Then \(0\le r\le q-2\), the graph is strong, and **every** pruning to \(d\) exits per row is strong. Every nonempty proper induced set \(X\) has a row of internal degree at most \(\lfloor(|X|-1)/q\rfloor\), and separately a column with the same bound. Every vertex receives an arc from a vertex of outdegree exactly \(d\).

**Proof.** A proper terminal strong component, including one after pruning, contradicts smaller order. Apply (1) at smaller order, also to the reversed induced graph. Deleting one vertex leaves minimum degree at least \(d-1\), so \(n-1\ge q(d-1)+1\). If no tight row lost an exit, the remaining minimum would still be at least \(d\). \(\square\)

**Lemma 1.3 (weighted reduction).** Every literal failure contains an induced weighted failure minimal under induced restriction. There \(N^{-1}\) exists and is nonnegative. At minimum order among **all weighted failures**, both open neighborhood families are antichains, the graph is strong and prime, and any further safe insertion preserves these properties.

**Proof.** Uniform mass supplies strictness at a literal failure. At an induced weighted minimum every nonnegative \(x\) with \(Nx>0\) is positive, by restriction to its support. If \(Nz\ge0\) and \(z\) has a negative coordinate, moving from \(x\) along \(z\) to the first zero contradicts this. Apply to both signs of a null vector and then to inverse columns. Write \(T=N^{-1}\). The positive vectors \(T\mathbf1,T^\top\mathbf1\) have a common sum and give equalizers after normalization. This also shows that an induced minimum transposes to a failure. If its reverse contained a smaller failure one could minimize there and transpose back, a contradiction. A terminal component inherits strictness.

For a module at minimum order use a strict law \(x\) and select a member whose internal score is at most the module mass, by smaller weighted passage. Keep only that member and give it all the module mass. Its score cannot decrease, and exterior scores do not change. This contradicts minimality. If \(O(u)\subseteq O(v)\), the arc \(u\to v\) is impossible. Insert \(v\to u\) if necessary, safely by the first-tail argument. The graph remains a minimum weighted failure, yet row \(v\) now strictly beats \(u\) at its positive equalizer. Reverse for the other antichain. \(\square\)

These are the P74 hypotheses in their respective domains. A smaller weighted obstruction may have \(q\delta^+<n\). Contracting a literal module can lose many targets at an exterior row. We do not assume either antichain at a literal minimum. Maximizing arcs at its order and degree floor does give a saturated failure with **injective** open rows on each side by the same safe insertions, though pruning can destroy saturation. All arguments for arbitrary literal minima below allow this distinction.


## 2. An equivalent obstruction inside prime, open-twin-free tight graphs

**Theorem 2.1.** For every fixed \(q\ge2\) the following are equivalent. Here tight means strong, free, exactly \(D\)-outregular, on \(qD+1\) vertices for \(D>0\).

1. \({\cal L}_q\).
2. Lean's \( \mathrm{TightTwinFree}\ q\).
3. There is no tight graph whose only proper nonsingleton module is a two-sided twin pair, whose quotient by it is prime and whose only equal open rows in either direction are that pair.
4. In every **prime tight graph with both neighborhood maps injective**, the following configuration is absent for distinct \(x,y,z\) and some \(R\) disjoint from them.
\[
 x\to y,\qquad I(y)=I(x)\cup\{x\},\qquad
 O(x)=R\cup\{y\},\qquad O(y)=R\cup\{z\}.                         \tag{3}
\]

In conditions 3 and 4 it even suffices to exclude sequences of examples with \(D\to\infty\) and \(\liminf\kappa/n>0\), where the lower ratio may depend on the sequence. The two witnesses constructed below differ by **one replacement in one row**.

**Proof.** Lemma 1.1 gives \(1\Rightarrow2\), and \(2\Rightarrow3\) is immediate. In (3), if a positive walk goes from \(z\) to \(x\) in at most \(q-1\) steps, change its final head to \(y\) and close via \(y\to z\). Thus \(x\to z\) is safely insertable. This proves \(1\Rightarrow4\). In fact replacing \(x\to y\) by \(x\to z\) creates a two-sided pair.

Start from any literal failure. Retain \(d\) exits per row and pass to a terminal strong component. Its order is at most \(qd\), and \(d\ge2\) by following successors. Raise its order to exactly \(m=qd\) as follows. Choose a vertex \(v\) with two or more predecessors, by averaging. Add a copy with the same exits, redirecting just one incoming arc to the copy. The projection preserves every arc and the outdegrees. From any point an old path can be followed with either lift of \(v\) wherever forced. All vertices distinct from the two copies are therefore reachable, and their incoming arcs reach both copies. Repeat. Denote the resulting strong free \(d\)-outregular base by \(H\).

Take any integer \(t\ge\max(q+1,d+2,16)\). Replace each base point by a directed cycle on labels \(0,\ldots,t-1\). In one special fiber duplicate label zero as \(x,y\), both receiving from \(p=t-1\) and pointing to \(z=1\). Make all inter-fiber joins prescribed by \(H\) complete initially. In each row erase enough **external** heads to leave
\[
                              D=td,\qquad n=mt+1=qD+1 .          \tag{4}
\]
The number erased equals the internal outdegree plus the indicator that the special fiber is targeted. It is one or two since the special fiber cannot target itself. Index the \(d\) neighboring fibers of each base tail arbitrarily from zero. From the row with old label \(i\), erase in neighbor \(i\bmod d\) the label \(1+(i\bmod(t-1))\), and if needed the label \(1+((i+1)\bmod(t-1))\). Both copies use \(i=0\). Label zero is never erased. Thus \(x,y\) are two-sided twins. Suppressing internal steps proves freeness on mixed returns, and internal cycles cost at least \(t\) steps. The sibling graph replaces \(x\to z\) by \(x\to y\), giving (3). Its special interior is a cycle of length \(t+1\) with a single skip \(p\to y\), still of girth \(t\).

Between any prescribed adjacent pair of fibers a row misses at most two heads and a head is missed by at most six rows. Indeed only two residues modulo \(t-1\) can erase its label, each used at most three times. Every target fiber is distinguished internally by an outside row, since each incoming base neighbor erases in it at least once and always retains label zero. After fewer than \(t-8\) vertex deletions each fiber still has at least nine points. Along any base walk of length at least two any surviving starting point reaches any prescribed surviving endpoint. Follow arbitrary surviving exits until two steps remain and intersect the available intermediate sets there, losing at most eight points. Base walks can be lengthened by a positive return. Hence both connectivities are at least \(t-8\).

Within an ordinary cycle a proper module has an outside predecessor by strength, so has size at most one. In the special fiber the only other possibility is \(\{x,y\}\), since only \(p\) has two internal exits. In the sibling, \(z\) distinguishes this pair. If a module meets two fibers, its intersection with either must be the entire fiber. Indeed for a proper nonempty intersection, strong internal connectivity supplies both an entering and a leaving arc across that intersection. The outside endpoints would have to see the selected point in the other fiber in those same two directions, impossible between oriented base fibers. A proper union of whole fibers receives a base arc from outside and is split by an erased entry of that join. The same proof applies to the quotient identifying the pair, since the special interior becomes an ordinary cycle and the nonconstant joins remain nonconstant. Finally open rows are distinct across fibers since equality would require base arcs in both directions, using the internal successor in each fiber, or the internal predecessor for incoming rows. Inside each fiber inspect the cycle incidences, including the two branches at \(p\). Only the original pair repeats. This proves all claims. \(\square\)

Equivalently, for \(x\to y\) in the indicated prime class with \(I(y)=I(x)\cup\{x\}\), it suffices to show
\[
                         |O(x)\cap O(y)|\le D-2.                \tag{5}
\]
The overlap is always at most \(D-1\) since \(y\notin O(y)\). Equality supplies the unique \(z\) in (3), with \(z\ne x\) by orientation. The graph in (3) has a proper **incoming containment**, showing why replacing injectivity by incomparability would change this target.


**Local obstruction at every connectivity.** With (3) put \(P=I(x)\), \(T=O(y)\), and \(k=\kappa\). A walk from \(T\) to \(P\) costs at least \(q-1\) steps, by closing through \(y\). A walk from \(T\) to either of \(x,y\) costs at least \(q\) steps, changing the last head to \(y\) if necessary. Thus for every \(0\le i\le q-2\), the forward \(i\)-ball of \(T\), reverse \((q-2-i)\)-ball of \(P\) and \(\{x,y\}\) are pairwise disjoint. For the reverse ball use also \(O(x)\subseteq T\cup\{y\}\). Every increment is at least \(k\). Writing \(e_i\) for the total excess over \(k\) across those \(q-2\) increments yields
\[
              |P|-k+e_i\le(q-1)(D-k)-1.                        \tag{6}
\]
This follows by subtracting \(2+D+|P|+(q-2)k+e_i\) from \(qD+1\). In particular all these tests must hold on a prime witness. At equality the balls and the pair partition the graph. In contrast to a test on actual twins, (6) applies before any row replacement.

## C. Two-sided growth through a smallest boundary

In this section \(G\) has order \(n\), minimum outdegree at least \(d\), and no positive closed walk of length at most \(q\). The graph is oriented. Write \(O,I\) for the open rows, \(\Gamma X=X\cup O(X)\), \(b(X)=|\Gamma X|-|X|\), and \(B_i(x)=\Gamma^i\{x\}\) for a **closed** ball. In particular \(B_{q-1}(x)\) avoids \(I(x)\). For \(q=2\) summing the outdegrees gives \(nd\le n(n-1)/2\). At equality the graph is a regular tournament, with both neighborhood maps injective by adjacency. The arguments below for failures may therefore take \(q\ge3\).

For a strong graph of positive outdegree let \(k=\kappa\) be the minimum of \(b\) on nonempty sets with proper expansion. Deleting the boundary exhibits the separation, and a terminal component after a separating deletion proves the converse. Exchanging the sides with reversal gives the same \(k\), so both degree floors are at least \(k\). A **fragment** attains this minimum and an atom here is inclusion-minimal among fragments in the specified direction. Write \(F\) for a forward fragment, \(S=\partial F=\Gamma F\setminus F,\ B=V\setminus\Gamma F,\ f=|F|\). Its reverse exterior \(B\) is a reverse fragment since its reverse boundary lies in \(S\). An atom induces a strong graph, since a proper terminal component would itself be a fragment. For \(k=d-c,\ c\ge1\), the induced minimum outdegree on \(F\) is at least \(c\). A **full** vertex of \(F\) sends to all \(S\). This definition permits degrees above \(d\).

### Lemma C.1. Intrinsic balls at the first three degrees

For \(1\le c\le3,\ q\ge c\), every vertex of a free graph of minimum outdegree \(c\) or more has at least \(ci\) *positive* endpoints through each radius \(1\le i\le q\). At order \(h=qc+1\) both degrees equal \(c\). Here is a proof of the [Pillar 22](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) bound used in [Pillar 83, §3.1](../astra_datg83_prime_discrepant_tight_and_cover_bottleneck_strike7_allq/report.md).

Degree one follows by walking. For each successive \(c\), choose a least failing radius \(l\) across graphs free through at least \(\max(l,c)\), and trim the rows to \(c\). Put \(S_i\) equal to the exact layers from a failing root, \(X_j=\bigcup_{i=1}^j S_i\), \(W=X_{l-1}, Z=S_l\). The first layer is acyclic by size, so a sink in it forces \(|S_2|\ge c\). Thus \(l>2\).

For \(c=l=3\) put \(|S_2|=3+t\). Then \(0\le t\le2\), the induced \(X_2\) has minimum outdegree at least \(1+t\), and its first layer retains degree three. For \(t=1,2\) there is a point with at least three predecessors by averaging. Its positive two-ball, center and predecessors require at least \(2(1+t)+1+3>6+t\) points, by the two-step bound just proved, trimming inside the induced graph to the stated floor. For \(t=0\) the sinks in \(S_1\) hit all \(S_2\), and each sink in the acyclic \(S_2\) sends back to \(S_1\). A head of any back arc is at distance at least two in \(S_1\) from the nearest sink, by closing through its tail. The three vertices therefore form a path without a skip, and all back arcs enter its source \(a\). Now \(a\) hits at least two points in \(S_2\), each of which can reach a sink there. A shortest return through \(S_2\) uses at most two of its vertices since only the first can be a successor of \(a\), a contradiction.

Hence \(l>c\). Each \(a\in S_1\) reaches at least \(c(l-1)\) points in \(X_l\) other than itself, by minimality of \(l\). The walks remain in \(W\) before their last step, and miss all predecessors of \(a\) in \(W\). As \(|X_l|\le cl-1\), at most \(c-2\) other points are missed. Peel first-layer vertices with no incoming arc from the remaining \(W\). A surviving first-layer vertex cannot reach any peeled point within the allowed walks, since the first entry into the peeled set would contradict the peeling order. Likewise the last peeled vertex misses all earlier ones, so some vertex survives. A source in the remaining first layer has a predecessor in the remaining \(W\), contradicting the bound if \(c=2\). At \(c=3\) no vertex peeled and a source \(a\) has exactly one predecessor \(x\) in \(W\). Also \(Z\ne\varnothing\), since otherwise \(W\) retains minimum outdegree three and a vertex of indegree at least three together with its positive \((l-1)\)-ball and predecessors requires \(3l+1\) points.

On \(X_l\setminus\{x\}\) redirect exits to \(x\) from the remaining \(W\) into \(a\), and give every point of \(Z\) exits precisely \(S_1\). Uniqueness of the predecessor and orientation prevent duplicate exits or loops. A cycle meeting \(Z\) costs at least \(l\) steps by the layer labels. Any other simple cycle uses at most one redirected arc and expands by at most one step, so also has length at least \(l\). The graph is thus \((l-1)\)-free with order at most \(3l-2\). From a point of \(Z\) the positive \((l-1)\)-ball misses all \(Z\), giving \(|Z|\le1\) by minimality. The positive \((l-2)\)-ball bound at every vertex gives indegree at most three, hence exactly three by summation. But either other point of \(S_1\) has at most one old predecessor in \(W\), at most one from \(Z\), and no new redirection into it. This contradiction proves the ball bound. Finally at order \(h\) the radius \(q-1\) bound leaves room for at most \(c\) predecessors at each vertex. Summation gives the claimed rigidity.

### Lemma C.2. A predecessor outside the expansion

Suppose \(n\le qd,\ k=d-1>0\) and \(F\) is an atom. If \(x\in F\) has a predecessor in \(B\), then \(n=qd,\ d^-(x)=k\), and for \(0\le j\le q-2\), writing \(Z_j(x)\) for the closed intrinsic ball in \(G[F]\),
\[
 b(B_j(x))=b(F\cap B_j(x))=b(Z_j(x))=d,\qquad
 \Gamma(F\cap B_j(x))=\Gamma F\cap B_{j+1}(x).
 \tag{C1}
\]
All boundaries in this formula are ambient. Indeed \(F\cap B_j(x)\) misses an internal predecessor of \(x\), so has boundary at least \(k+1=d\). The expanded union misses the given outside predecessor. Apply
\[
 b(L\cap M)+b(L\cup M)\le b(L)+b(M),                       \tag{C2}
\]
which follows from preservation of unions and inclusion of the expansion of an intersection in the intersection of the expansions. This gives \(b(B_j(x))\ge d\). Counting \(B_{q-1}(x)\) and \(I(x)\) gives \(n\ge1+(q-1)d+k=qd\). Equality is necessary throughout and gives the expansion identity by (C2). Intersecting that identity with \(F\) inductively gives \(F\cap B_i(x)=Z_i(x)\) through \(i=q-1\). This also proves the relevant local assertion of [W3 #1, §3](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md).

### Theorem C.3. A stronger atom exclusion one below the degree

With the hypotheses of Lemma C.2 except for the outside predecessor, every forward atom satisfies
\[
 f\ \ge\ \begin{cases}
 k+q+1=d+q &\text{if some row is full},\\
 k+2q-1=d+2q-2 &\text{if no row is full}.
 \end{cases}                                                   \tag{C3}
\]
In the first case \(\Gamma^{q-1}F=V\), and every full vertex has all its predecessors in \(F\).

**Full rows.** If \(\Gamma^{q-1}F\) is proper, its exterior growth is at least \((q-1)k\), all visible within \(q-1\) steps from *any* full vertex \(v\), by replacing the first exit. Its intrinsic closed ball has at least \(q\) points. Adding \(I(v)\) therefore requires at least \((q-1)k+q+k=qd\) points. Thus every such intrinsic ball has exactly \(q\) points. Every intrinsic increment is positive through this radius since an internal predecessor is missed and \(F\) is strong. The first two increments are therefore one. The unique internal successor has only one internal successor too, by orientation, hence it is full by the outdegree floor. Iteration gives a cycle of full vertices with no other internal exits. Strength forces it to be \(F\). But then the ball of radius \(q-1\) from \(S\) misses \(F\), since any return closes by one arc. Consequently \(n\ge qk+|F|\ge qk+q+1\), impossible.

Thus \(\Gamma^{q-1}F=V\). Any full vertex reaches all of \(V\setminus F\) in \(q-1\) steps and has at least \(k\) predecessors in \(F\), disjoint from its intrinsic closed ball of size at least \(q\). If \(f=k+q\), equality at every full vertex again propagates full successors and gives the same contradiction.

**No full rows.** Here the intrinsic minimum outdegree is at least two. Suppose \(f\le k+2q-2\). For each \(x\in F\) put \(P_x=\{x\}\cup (O(x)\cap F)\). We prove \(b(P_x)=d\). If \(x\) has a predecessor in \(B\), use (C1). Otherwise put \(\tau=|I(x)\cap S|\). The intrinsic \(Z_{q-1}(x)\) has size at least \(2q-1\) by C.1, and misses at least \(k-\tau\) internal predecessors, forcing \(\tau\ge1\). Every \(Z_j(x),\ 0\le j\le q-2\), is proper in \(F\), of ambient boundary at least \(d\). At most \(k-\tau\) of its boundary points lie in \(S\), since using a predecessor there closes a forbidden walk. Hence
\[
 f\ge k-\tau+1+(q-1)(1+\tau)=k+q+(q-2)\tau.                 \tag{C4}
\]
Equality is necessary, giving \(b(Z_1(x))=d\) as required.

Here is the sink argument to finish, adapted from [W4 #4, §1](../astra_w4_4_odd_return_kappa_d2_and_c4_opposite_ch/report.md). Call a nonempty proper subset of \(F\) tight if its boundary is \(d\). Each \(O_F(x)=O(x)\cap F\) is tight by deleting \(x\) from \(P_x\), since the expansion loses at least \(x\). Each tight subset of \(O_F(x)\) has a sink. Otherwise take an inclusion-minimal sinkless such set \(H\). It has no source since deleting one preserves sinklessness and cannot increase boundary. For \(y\in H\), the union \(P_y\cup H\) misses \(x\) by orientation. Hence \(P_y\cap H\) is tight by (C2), and is proper in \(H\) as it misses a predecessor of \(y\) in \(H\). It has a sink \(z\). All successors of \(z\) are in the boundary of this intersection, so they exhaust it by the degree floor. In particular \(O(y)\setminus H\subseteq O(z)\setminus H\). Start with \(y\) of minimum internal outdegree \(r\) in \(H\). The inclusion forces the same degree \(r\) and identical exterior rows of size \(d-r\) at the next vertex. Iterate. The union of these intersections has boundary at most \(d-r\), since internal boundary points lie among the next vertex's internal successors and therefore inside the next intersection. This contradicts the boundary floor \(d\) inside \(H\).

Finally start at a point of minimum internal outdegree \(r\) in \(F\) and repeatedly choose a sink of its internal row. It is a sink of \(P_x\) too by orientation. The same exterior-row argument, now for the sets \(P_x\) and ambient subset \(F\), gives a nonempty union of boundary at most \(d-r\le d-2<k\). Its expansion is inside \(\Gamma F\), a contradiction. This proves (C3) without a degree-balance assumption.

### Proposition C.4. Which connectivity bounds are unconditional?

We give the underlying [bidirectional argument](../wave13_s5_regular_kappaminus_jacobi/report.md) and [W3 #1](../astra_w3_1_odd_even_return_and_connectivity_ch/report.md) reductions to distinguish the two degree hypotheses.

* If both minimum degrees are at least \(d\) and \(\kappa\ge d-2\), then \(n\ge qd+1\).
* For the outdegree floor alone, \(\kappa\ge d\) gives \(n\ge qd+1\) and \(\kappa\ge d-1\) gives \(n\ge qd\). In a failure with \(\kappa=d-1\), \(n=qd\), and if \(\Delta^-=d+s\) then \(s\ge1\) and some forward atom satisfies
\[
 d+q\le f\le(q-2-s)d,\qquad
 s\le q-3-\lceil q/d\rceil.                                  \tag{C5}
\]
If that atom has no full row, replace the lower bound by \(d+2q-2\) and \(q/d\) in the ceiling by \((2q-2)/d\).

For the first assertion, call a set admissible at \(v\) if it contains \(v\) and misses \(I(v)\). Minimize its boundary, writing \(b_v\) for the minimum and \(K_v\) for a least-size minimizer. The reverse minimum is the same since \(X\mapsto\{v\}\cup(V\setminus\Gamma X)\) takes admissible sets to reverse admissible sets of boundary at most \(b(X)\), in either direction. A single \(b_v\ge d\) suffices by summing the increments of \(B_0(v),\ldots,B_{q-1}(v)\). Otherwise every minimizer in either orientation has size at least two, and all have proper expansion since a full expansion would cost at least the entire opposite row of size at least \(d\). Choose \(K_x\) smallest across roots and orientations, working in the chosen direction. Pick \(y\in O(x)\cap K_x\) using \(d>b_x\). Then \(K_y\) misses \(x\), and the intersection is admissible at \(y\) and strictly smaller than \(K_y\), so has boundary at least \(b_y+1\). If the union were admissible at \(x\), (C2) would fail. Hence \(K_y\) meets \(I(x)\), and (C2) is strict since \(x\) belongs to both expansions but not the expansion of the intersection. Thus \(b(K_x\cup K_y)\le b_x-2<d-2\), forcing full expansion. Applying the reverse construction to \(K_y\) gives
\[
 |K_x|\le1+n-|K_y|-b_y\le |K_x|+b(K_x\cup K_y)-b_y .
\]
This contradicts \(b_y\ge d-2\).

For \(\kappa\ge d\) count \(B_{q-1}(v)\) against \(I(v)\) directly. At \(k=d-1\) take \(d\ge2\), since following successors handles \(d=1\). If \(n<qd\), every \(v\) has an increment \(k\) among \(B_0(v),\ldots,B_{q-2}(v)\) by the same count. Let \(J_v\subseteq B_{q-2}(v)\) be a least-size fragment containing \(v\) there. Take \(J_x\) smallest over roots and \(y\in J_x\cap O(x)\). Then \(x\notin J_y\) and the union lies in \(B_{q-1}(x)\), missing at least \(k\) points. Even with full expansion its boundary is at least \(k\). By (C2) the intersection is a smaller eligible fragment at \(y\), impossible.

At \(n=qd\) some indegree exceeds \(d\) by the first assertion and degree sums. From a vertex of indegree \(d+s\) there must be at least \(s+1\) increments of size \(k\) through \(B_{q-1}\). The first such boundary occurs at \(B_j,\ 1\le j\le q-2-s\). Removing the root loses at least that point from the expansion by girth and leaves a fragment. Its size is at most
\[
 qd-(d+s)-(q-1-j)(d-1)-1=jd+q-2-j-s\le(q-2-s)d .
\]
Take an atom inside and apply (C3). This proves (C5).

### Theorem C.5. A gap at deficits two and three

Set \(c=d-k\in\{1,2,3\}\), \(h=qc+1\), and \(n=qd-r,\ r\ge0\). Every forward fragment satisfies \(f\ge h+1\), without minimality. More precisely, if \(d^-(x)\ge d-a\) at every full vertex of \(F\), for some \(0\le a\le r\), then
\[
 f\ge h+k-a\quad\text{or}\quad \delta^+(G[F])\ge c+1.             \tag{C6}
\]
Consequently \(f\ge h+\min(k-a,q)\) under that indegree condition if \(G\) is a minimum-order literal failure, or unconditionally under that condition when \(c\le2\).

Indeed C.1 gives \(f\ge h\). At equality both internal degrees are \(c\), so all rows are full. The ball of radius \(q-1\) from \(S\) misses \(F\), whence \(n\ge f+qk\), impossible. Next if a full \(x\) exists and \(\Gamma^{q-1}F\ne V\), then \(x\) sees at least \((q-1)k\) exterior points and \(1+(q-1)c\) intrinsic points in \(q-1\) steps. With its predecessors these require at least \(1+qd-a>n\) points. Thus \(\Gamma^{q-1}F=V\) and \(I(x)\subseteq F\). Hence \(f\ge 1+(q-1)c+d-a=h+k-a\). The second alternative follows from the absence of full rows. In that case minimality on the smaller induced graph gives \(f\ge q(c+1)+1\), as does C.1 directly for \(c\le2\).

In particular a minimum-order literal failure with **both** degree floors \(d\) at \(\kappa=d-3\) must satisfy
\[
 2(3q+1+\min(k,q))+k\le n,\qquad
 (q-1)k\ge3q+2+r+2\min(k,q).                                  \tag{C7}
\]
Apply the preceding result in both orientations to \(F,B\), using smaller-order CH in either orientation. There is no assumption that the reversed graph was also minimized by number of arcs.

### Theorem C.6. Exact layers from a smallest feasible fragment

Assume \(q\ge3,\ n=qd+1,\ k=d-c>0,\ 1\le c\le3\), and suppose a forward fragment has \(f=h=qc+1\). Only the outdegree floor is required. Then
\[
 G[F]\cong I(h,c),\quad k\ge h,\qquad
 V=F\sqcup S_1\sqcup\cdots\sqcup S_q,\qquad |S_i|=k,           \tag{C8}
\]
where \(I(m,t)\) has steps \(1,\ldots,t\) on the cyclic group of order \(m\), and \(S_i\) is the exact distance-\(i\) layer from \(F\). Every vertex in \(F\) sends to all of \(S_1\). Only \(S_q\) can send back into \(F\). Under the additional indegree floor \(d\), all of \(S_q\) do so completely, making \(F\) a module. Even without that floor,
\[
 k=h\quad\Longrightarrow\quad G\cong C_{q+1}[I(h,c)].          \tag{C9}
\]
In particular this is an exact classification on the \(d-3\) slice with \(k=3q+1\) and a fragment of order \(3q+1\). Both open neighborhood maps are injective on the product. This does not presume that every atom at deficit three has order \(3q+1\).

**Internal classification.** C.1 makes \(G[F]\) doubly \(c\)-regular. In any such graph of order \(qc+1\) each component of the condensation is isolated by cut balance (a source has no exits, and one can repeat), and C.1 on each forces strength. Its connectivity is \(c\). Indeed at a cut of order \(a<c\) both sides have at least \(q(c-a)+1\) vertices by C.1 in the appropriate orientation, ruling out \(a=1\) when \(c=2,3\). It remains to exclude \(a=2,\ c=3\).

In this last situation take a smallest fragment \(L\) across both orientations, reversing if needed, of size \(l\le(3q-1)/2\). All boundary and ball notation in this paragraph is within the inner graph. For \(v\in L,\ 0\le j\le q-2\), \(B_j(v)\) cannot have boundary two. Otherwise its reverse exterior has size at least \(l\), so \(|L\cup B_j(v)|\le 3q+1-2\), forcing union boundary at least two. But the intersection is proper in \(L\) by an internal predecessor, contradicting (C2). Thus all these increments are at least three and exactly three by counting against \(I(v)\). At \(j=1\) the union size is at most \(l+2\le3q-1\), so (C2) gives \(b(P_v)=3\) for \(P_v=L\cap B_1(v)\). The sink argument in C.3, with \(L\) in place of \(F\), gives a succession of points of minimum internal degree \(r\) with common exterior row of size \(3-r\), and a union with boundary at most \(3-r\). Hence \(r=1\). This gives a cycle of length at least \(q+1\) all sending to the same two points, exceeding their indegree three.

For completeness the full-connectivity step works at arbitrary degree \(c\), as in [W2 #2, §5.2](../astra_w2_2_even_return_stationary_allq_ch/report.md). In a doubly \(c\)-regular free graph on \(qc+1\) vertices with connectivity \(c\), every rooted increment through radius \(q-1\) equals \(c\) by counting against the in-row. In particular \(P_x=\{x\}\cup O(x)\) and \(O(x)\) have boundary \(c\) by deletion of \(x\). The sink proof of C.3 gives a sink of \(O(x)\) here too. Indeed every nonempty subset of \(O(x)\) has proper expansion since it misses \(x\) after expansion. For \(H\subseteq O(x),\ y\in H\), even \(\Gamma(P_y\cup H)\) misses \(x\) by forbidding returns of lengths two and three. These are all boundary floors needed in the minimal sinkless-set proof. Choose a sink \(y\) at each \(x\). Then \(\partial P_x=O(y)\), since the latter has size \(c\) and misses \(P_x\).

Follow these choices around a periodic orbit \(x_i\) indexed modulo its length \(p\), and set \(T_i=O(x_i)\). Since \(\Gamma T_i=T_i\cup T_{i+1}\), the closed ball of radius \(j\) from \(x_i\) is the union of its center and \(T_i,\ldots,T_{i+j-1}\). The radius \(q-1\) ball misses exactly \(I(x_i)\). The next expansion fills the graph since if it were proper its increment would be at least \(c\), already filling the graph. Thus
\[
 V=\{x_i\}\sqcup\bigsqcup_{j=0}^{q-1}T_{i+j},\qquad
 \mathbf1_{T_{i+q}}-\mathbf1_{T_i}=\mathbf1_{\{x_i\}}-\mathbf1_{\{x_{i+1}\}} .
 \tag{C10}
\]
Summing the difference over indices divisible by \(\gcd(p,q)\) shows that gcd is one, since otherwise the right side is one at \(x_0\). A point outside the orbit would have constant membership in the \(T_i\) by the \(q\)-shift, impossible by the partition. Thus \(p=qc+1\). Each \(T_i\) contains \(x_{i+1+jq}\) for \(0\le j<c\), by starting from its membership in \(T_{i+jq}\) and tracing back by \(q\) in (C10), since \(1+jq<p\). This exhausts \(T_i\). Relabeling \(x_i\) by \(ci\bmod p\) turns these offsets into \(c-j\), proving the interval form.

**Propagation.** By C.1 all rows in \(F\) are full. As in C.5, \(\Gamma^{q-1} S\) misses \(F\), and its \(q-1\) increments must be exactly \(k\) by \(n=h+qk\). This proves the layer partition and return restriction. In particular, under the degree floor in reverse, the \(c\) internal predecessors of each vertex in \(F\) require all \(k\) further predecessors in \(S_q\). The first layer can send only inside itself and to \(S_2\). Thus its internal minimum outdegree is at least \(c\), implying \(k\ge h\) by C.1. If \(k=h\), the same lemma gives both internal degrees \(c\), forcing all exits to \(S_2\). Each following layer can send to no earlier layer among \(S_1,\ldots,S_q\) by these complete joins and freeness (a backward arc closes along the intervening layers in at most \(q\) steps). Its only possible exits go to the next layer, or from the last layer to \(F\). Repeating gives (C9) by the internal classification.

Conversely on the product in (C9) a walk returning within \(q\) steps cannot advance through any complete join, and within a block its positive step sum is at most \(qc<h\). Degrees are \(h+c\) in both directions. Deleting fewer than \(h\) vertices leaves all blocks present and hence strong connectivity, while one whole deleted block separates. The blocks are fragments. Within each block the cyclic intervals distinguish the rows in either orientation, and a nonempty proper internal row cannot coincide with a full or empty block from another row. This verifies sharpness at every cutoff in (C9).

## A. Fragment peeling, return matchings and alternating paths

Here \(G\) is a minimum-order **literal** failure for a fixed cutoff. Use \(d=\delta^+(G)\), \(k=\kappa(G)\), \(n=qd-r\). Counting oriented pairs settles \(q=2\). For larger cutoffs deleting one vertex leaves minimum outdegree at least \(d-1\), whence \(n-1\ge q(d-1)+1\) by minimality. Thus \(0\le r\le q-2\). A terminal component forces strength, and the ball bound at \(k=d\) forces \(1\le k<d\). All arguments here allow nonconstant outdegrees. They require neither an antichain nor passage for smaller weighted games.

### A.1. Applying induction on both sides

Let \(A\) be a forward fragment, \(S=\partial A\), \(B=V\setminus(A\cup S)\). Put \(a=|A|\), \(b=|B|\), \(h=d-k\). Every member of \(S\) sends into \(B\), since otherwise the reverse boundary of \(B\) would be smaller than \(k\). Each internal outdegree in \(A\) is at least \(h\), so
\[
 a=qh+t,\quad t\ge1,\qquad b=(q-1)k-t-r\ge1. \tag{A1}
\]
If \(A\) is inclusion-minimal it is strong, by taking a terminal component inside it. Each \(s\in S\) then receives at least twice from \(A\). A unique sender could be removed from \(A\) at the cost of at most one new boundary point while losing \(s\), contradicting minimality. In fact for each nonempty proper \(Y\subset A\),
\[
 |S\setminus O(A\setminus Y)|\ \le\
 |Y\cap O(A\setminus Y)|-1 .                                      \tag{A2}
\]
This is precisely \(b_G(A\setminus Y)\ge k+1\) after splitting the boundary.

For disjoint sets \(P,Q\) denote by \(e(P,Q)\) their arc count in that order. Define
\[
 L(m,c)=\sum_{j=0}^{m-1}\left(d-c-j-
                   \left\lfloor\frac{m-j-1}{q}\right\rfloor\right)_+ .
\]
For any nonempty proper \(U\) of size \(m\), peel a minimum internal outdegree vertex successively from the remaining induced graph. At step \(j\), starting at zero, this costs at most \(\lfloor(m-j-1)/q\rfloor\) successors still present by literal minimality, and at most \(j\) already peeled. Reserving up to \(c\) further exits per vertex to a specified set of \(c\) outside vertices leaves at least \(L(m,c)\) arcs to the rest. Applied to \(B\) and \(B\cup S\), this gives
\[
 e(B,A)\ge L(b,k),\qquad e(B,A)+e(S,A)\ge L(b+k,0).
                                                                    \tag{A3}
\]
In particular some outside row sends at least
\(h+\lfloor(t+r)/q\rfloor+1\) arcs into \(A\), by the first term for \(B\cup S\). Its first \(\min(b+k,h+1)\) peeled rows already give the corresponding initial sum of the descending sequence \(h+1,h,\ldots,1\) as a lower bound. The term for \(B\) alone may vanish. Its vertices may use exits to \(S\).

There is an additional cost to placing these arcs in \(S\). For an inclusion-minimal fragment let \(m_s=|A\setminus I(s)|\) and let
\[
 H(z)=z+\max\{1,h+1-\lfloor(z-1)/q\rfloor\},\qquad
 \gamma_s=\max\big(\{0\}\cup\{z\in[1,a]\cap\mathbb Z:
                                  H^{q-2}(z)\le m_s\}\big).
\]
Powers of nondecreasing maps here denote iteration. If \(s\) sends to \(z>0\) vertices of \(A\), their intrinsic closed ball in \(A\) through radius \(q-2\) avoids \(I(s)\). Every vertex of that ball has at least \(h+1\) internal successors because it misses \(s\). Each expansion before the specified radius therefore grows by at least one by strength and by at least \(h+1-\lfloor(u-1)/q\rfloor\) at size \(u\), by applying induction to this set of vertices. Thus \(z\le\gamma_s\). Writing \(\Delta_A=\sum_{x\in A}(d^+(x)-d^-(x))\), we obtain
\[
 e(B,A)\ \ge\ 
 \max\left\{ L(b,k),\ L(b+k,0)-\sum_s\gamma_s,\
             ak-\sum_s(m_s+\gamma_s)-\Delta_A\right\}.           \tag{A4}
\]
The last term uses the exact cut identity
\(e(B,A)=ak-\sum_s m_s-e(S,A)-\Delta_A\).
Since \(e(B,A)\le ab\), (A4) also gives rejection tests from a cut profile alone. If the original graph has no \(S\)-to-\(A\) arcs, replace each \(\gamma_s\) by zero.

### A.2. A matching of actual short returns

Join \(s\in S\) to \(x\in A\) in a bipartite graph when \(\operatorname{dist}_G(s,x)\le q-1\). This charges a genuinely missing arc \(x\not\to s\). Define
\[
 F(z)=z+\max\{k,d-\lfloor(z-1)/q\rfloor\},\qquad
 E=F^{q-1}(k)-qk\ge0 .
\]
**Theorem A.1.** There is a matching of at least
\[
                 \min\{k,\ t+r+E\}                                  \tag{A5}
\]
short returns. In particular at least this many distinct vertices of \(A\) have internal outdegree at least \(h+1\).

**Proof.** For every nonempty \(T\subseteq S\), if its \((q-1)\)-ball misses a point of \(A\), every preceding closed expansion is proper. Connectivity and the low internal row in each ball give size at least \(F^{q-1}(|T|)\) at the end. The increments \(F(z+1)-F(z)\) are zero or one. Hence, writing \(R(T)\) for the neighbors in the bipartite graph,
\[
 k-|T|+|R(T)|\ge F^{q-1}(k)-(n-a)=t+r+E.
\]
If all of \(A\) is reached the left side is at least \(a\). This suffices when \(a\ge k\). When \(k>a\), every increment of the iteration from \(k\) is exactly \(k\) since \(k>qh\). Then \(E=0\) and \(t+r\le a\) since \(r\le q-2<qh\). For \(T=\varnothing\) the left side is \(k\). To see the matching conclusion, take a maximum matching and start alternating paths at unmatched left vertices using unmatched edges to the right and matched edges back. No reached right vertex is free, since flipping a path would enlarge the matching. For the set \(T\) of reached left vertices all their neighbors are reached, and these neighbors match bijectively to the matched members of \(T\). Thus the matching size is \(k-|T|+|R(T)|\). Finally a matched \(x\) can use at most \(k-1\) external targets. \(\square\)

This proof works for arbitrary fragments. It uses the full graph for the distances. Requiring the paths to avoid all other cut vertices would need an additional argument.

### A.3. A stronger lower bound one below the degree

**Theorem A.2.** Here we may drop order minimality. Suppose \(n\le qd,\ k=d-1>0\). Every forward fragment has size at least
\[
 \boxed{\displaystyle
 \max\{\,q+k+1,\ \min(2q+k-2,\ q+1+\lfloor q^2/4\rfloor)\,\}.}          \tag{A6}
\]
Consequently **every** forward fragment in a minimum-order literal failure, at any connectivity, has at least \(2q+1\) vertices. For \(h\ge2\) this last assertion follows already from (A1). For \(h=1\), Lemma C.1 gives \(d\ge4\) and the bounds in C.3–C.4 force \(q\ge5\), so \(k\ge3\) and both entries of the minimum in (A6) are at least \(2q+1\).

**Proof.** Choose a forward fragment \(A\) of smallest cardinality. C.3 gives \(a\ge q+k+1\), in particular \(a>k\). For any \(x\in A\) receiving an arc from \(B\), put \(Z_j(x)=B_j^{G[A]}(x)\). The equalities of C.2 give, for \(0\le j\le q-2\),
\[
 b_G(A\cup B_j(x))=k,\quad b_G(Z_j(x))=d,\quad
 |Z_{j+1}(x)\setminus Z_j(x)|=1+|S\setminus O(Z_j(x))| .             \tag{A7}
\]
The last equality splits the boundary between \(A\) and \(S\).

Call \(s\in S\) active if it sends into \(A\). If the first ball from \(x\) meeting \(S\) has radius \(j\le q-2\), it lies in \(A\cup S\). With \(T=B_j(x)\cap S\ne\varnothing\), (A7) implies \(|O(T)\cap B|=|T|\) by expanding \(A\cup T\). If \(T\) contained no active vertex its own boundary would have size at most \(|S\setminus T|+|T|=k\), with expansion missing \(A\). This contradicts minimal size since \(|T|\le k<a\). Thus \(T\) contains an active vertex.

First suppose no vertex is active. By strength there is a vertex \(x\in A\) receiving from \(B\). By the preceding paragraph the ball \(B_{q-2}(x)\) stays in \(A\), so by C.2 it has \(1+(q-2)d\) vertices. There is at least one more point in \(Z_{q-1}(x)\) by (A7) and an internal predecessor of \(x\) outside it by freeness. Hence \(a\ge3+(q-2)d\ge2q+k-2\), since the difference is \((q-3)(d-2)\).

Next suppose an active target \(y\in A\) has no predecessor in \(B\). Put \(u=|I(y)\cap S|\ge1\). Its internal indegree is at least \(k-u\). Every \(Z_j(y)\) for \(0\le j\le q-2\) misses an internal predecessor, so has ambient boundary at least \(d\) by minimality of this fragment. At most \(k-u\) of the boundary vertices can belong to \(S\), since the ball cannot send to a cut predecessor of \(y\). As in (C4), counting the root, the \(q-1\) intrinsic increments and the internal predecessors gives
\[
 a\ \ge\ 1+(q-1)(1+u)+k-u
       =k+q+(q-2)u\ \ge\ k+2q-2.                                  \tag{A8}
\]

It remains that active vertices exist and every target they hit in \(A\) has a predecessor in \(B\). For each such target \(x\), an active predecessor \(s\) is missed by all the rows of \(Z_{q-2}(x)\), so every increment in (A7) is at least two. If \(O(x)\cap S=\varnothing\), the first increment is \(d\). Including \(x\) and an internal predecessor outside the ball gives \(a\ge 2q+d-2>2q+k-2\).

We may therefore assume that each active target sends into \(S\). The first-ball argument at radius one shows that it sends to another active vertex. We can continue indefinitely, alternately following an arc from an active vertex to a target in \(A\) and an arc from this target to an active vertex. End a sufficiently long initial segment at such a target \(x\). At odd distances \(1,3,\ldots,2\lfloor q/2\rfloor-1\) back along it the cut vertices are distinct by freeness. The one at distance \(2i-1\) cannot receive from \(Z_j(x)\) for \(0\le j\le q-2i\). Thus (A7), with the root and an intrinsic predecessor counted separately, gives
\[
 a\ge q+1+\sum_{i=1}^{\lfloor q/2\rfloor}(q-2i+1)
   =q+1+\lfloor q^2/4\rfloor .                                    \tag{A9}
\]
This proves (A6). \(\square\)

### A.4. What the antichain assumption buys

Suppose \(G\) has the two open antichains, or just use the indicated one. For an outregular graph distinct out-rows suffice on the outgoing side. Let \(Y\subseteq A\) be nonempty. Reserve a common set \(C\) of targets hit by every member, let \(U\) contain all remaining targets and be disjoint from \(C\), and put \(u=|U|\), \(\ell=(d-|C|)_+\). With binomial coefficients zero outside their usual range,
\[
 \sum_{x\in Y}\binom{u}{d^+(x)-|C|}^{-1}\le1,\qquad
 |Y|\le \binom{u}{\max(\ell,\lfloor u/2\rfloor)} .               \tag{A10}
\]
Indeed deleting a fixed common set preserves incomparability. For a uniform permutation of \(U\), the events that each remaining row is the initial set of its size are disjoint, with exactly the probabilities displayed. The ratio of successive binomials is \((u-j)/(j+1)\), proving the second bound. With injectivity alone use \(\sum_{j=\ell}^u\binom uj\) in place of the maximum, and at exact degree use just the coefficient at \(\ell\). The reverse versions hold on transposing.

For example, group tails having identical internal row \(J\) of size \(s\), take \(C=J\), and let \(U\) consist of cut vertices used in the group. Here \(s\ge h\), and \(u\le k\). When \(s=h\) every exit is forced and two such tails with the same \(J\) would be twins. At \(s=h+1\) there are at most \(k\) such tails under the antichain condition for \(k\ge2\), and at most one if \(k=1\). In an atom the cycle through any chosen point, shortest among those through it, has length at least \(q+1\). The intermediate points other than its first and last neighbors cannot be adjacent to the point, since either chord shortens that return. Hence \(d_A^+(x)+d_A^-(x)\le a-q+1\), giving
\[
                  |O(x)\cap S|\ge d-a+q-1+d_A^-(x).             \tag{A11}
\]
This improves the raw \(d-a+1\). One must group by internal incidences or use the entire target space in (A10). Equal exits into \(S\) alone do not give twins, as (C9) demonstrates.

### A.5. Combining the bounds

By (P1), proved next, a failure has \(d\ge\lfloor q/2\rfloor+3\). At \(k=d-1\) we have \(q\ge5\) by (C5). Now
\(\lfloor q^2/4\rfloor\ge q-1+\lfloor q/2\rfloor\) for \(q\ge5\) by expansion in the two parities. Thus (A6) gives \(a\ge2q+\lfloor q/2\rfloor\). For \(k=d-2\) use (C6)'s preceding strict size bound, and for larger deficits use (A1). In particular
\[
          \boxed{a\ge 2q+2\quad\text{for every forward fragment
                      at a minimum literal failure}.}             \tag{A12}
\]
At \(k=d-1\) the upper bound of (C5) and the maximum in (A6) must hold simultaneously for a smallest fragment. This is a numerical test even when the individual vertices of the fragment are unknown.


### A.6. A second peeling step at \(k=d-2\)

**Theorem A.3.** Let \(G\) be strong, free, \(q\ge3\), \(n=qd-r,\ r\ge0\), and \(1\le k=d-2\). For a smallest forward fragment of size \(a\) we have the following disjunction.
\[
 a\ge 3q-4\quad\text{or}\quad a\ge 2q+k-1\quad\text{or}\quad
                        (r=0\text{ or }1,\ a\le 2k+1).          \tag{A13}
\]
In particular, when \(k\le q\), **every** forward fragment has
\(a\ge\max(2q+2,\min(3q-4,2q+k-1))\). This conclusion does not require literal minimality or a lower bound on indegrees beyond connectivity.

**Proof.** Suppose both first alternatives fail. A full vertex \(x\in A\) exists, since otherwise the internal minimum is at least three, giving \(a\ge3q+1\) by C.1. If \(\Gamma^{q-1}A=V\), then \(x\) reaches every exterior point (including the cut) through radius \(q-1\). Counting its \(k\) or more internal predecessors and intrinsic ball gives \(a\ge k+1+2(q-1)\), excluded. Hence all \(q-1\) expansions of \(A\) have increments at least \(k\). Every point reached outside \(A\) is visible from \(x\) in the same budget, by replacing the first exit. The total excess \(e\) of those increments over \(k\) satisfies
\[
  qd-r\ge 1+2(q-1)+(q-1)k+e+k=qd-1+e.                           \tag{A14}
\]
Thus \(e\le1-r\).

There is no path of length one or two from \(S\) to \(A\). Otherwise let \(y\in A\) be reached from \(s\in S\) in at most two steps. Every vertex of the intrinsic \((q-3)\)-ball of \(y\) misses \(s\) as a target, hence has at least three internal successors. By C.1 the intrinsic \((q-2)\)-ball has size at least \(1+3(q-2)\). To apply the pointwise lemma, deficient vertices farther away can send to enough new disjoint copies of \(I(3q+1,3)\), with no edges back. This changes no tested path. Adding an internal predecessor of \(y\) outside that ball gives \(a\ge3q-4\), impossible.

It remains to consider \(a>2k+1\). The sets \(S,\Gamma S\) have proper expansion missing \(A\). The former has size below \(a\), so \(b(S)\ge k+1\). This is the second increment of \(A\), whence by (A14) it equals \(k+1\). Now \(|\Gamma S|=2k+1<a\), so \(b(\Gamma S)\ge k+1\) as well. This is the third increment of \(A\), contradicting (A14). Here \(q-1\ge3\) follows already from \(2q+2\le a<3q-4\). We have proved (A13). If \(k\le q\), C.5 excludes the last alternative. \(\square\)

## P. Complementary backward packing and the degree window

Throughout this section \(d\) denotes a positive lower bound on outdegree. The notation is local. The order conclusion is \(n\ge qd+1\). We prove it, with no restriction on indegrees, in either of the following ranges.
\[
 \boxed{\quad q\ge 2d-4\qquad\text{or}\qquad
 h=2d-q\ge5,\quad 40h^2\le d.\quad}                              \tag{P1}
\]
In particular one may take the largest integer \(d\) satisfying either test. Their union is an initial interval in degree, as is also clear from \(40h^2\le d\iff 80h^2-h\le q\) in the second range.

The first range extends [Shen’s girth bound](https://www.sciencedirect.com/science/article/pii/S0012365X99003234) in the form of the project’s [high-cutoff theorem](../../../LeanCH/BR/BRHalfBallWindow.lean). We adapt the [cumulative deficit argument](../../../checkpoints/shen_extension/CumulativeDeficit_Handoff_20261118.md), which uses \(35840(h+1)^2\le d\). The improvement in (P1) uses same-degree minimality with a second estimate of the order slack, integration of a local incomparability bound over all thresholds, and two different weighted counts of backward layers. This comparison concerns the stated variable window. The project also has [separate results for fixed small gaps](../../../checkpoints/shen_extension/README.md). No priority claim about the external literature or formal verification of the new constant is needed here.

### P.1. The exact variance identity at every cutoff

Retain exactly \(d\) arcs at each vertex. Every calculation applies to the retained graph, which need not be strong. Use \(H_j(x)\) for the vertices reached at positive lengths at most \(j\), and \(B_j(x)=H_j(x)\cup\{x\}\) for the closed ball. Superscript minus denotes reverse reach. Let \(i=\lfloor q/2\rfloor,\ l=q-i\). In sums the two radii are a **list**, so an equal pair is counted twice. Put
\[
 k_{xy}=|O(x)\cap O(y)|,\quad V=\sum_z(d^-(z)-d)^2,\quad
 M_x=\binom d2-|E(G[O(x)])|.
\]
Write \(G_0\) for the ordered pairs of distinct vertices with \(y\notin H_i(x),\ x\notin H_l(y)\). Set
\[
 U=\sum_x\big(|H_i(x)|+|H_l(x)|-qd\big)+
       \frac1d\sum_{(x,y)\in G_0} k_{xy}.
\]
Then
\[
 \begin{aligned}
 nd(n-1-qd)&=dU+\sum_{(x,y)\in G_0}(d-k_{xy}),\\
 dU&=V+2\sum_x M_x+
 \sum_{j\in(i,l)}\sum_x\sum_{y\in H_j(x)\setminus O(x)}(d-k_{xy})
       -(q-2)nd^2.                                               \tag{P2}
 \end{aligned}
\]
Indeed the two reach relations, the second transposed, are disjoint off the diagonal because concatenating the walks would close within \(q\). Each backward pair of tails with a common head is counted at that head. Thus
\[
 \sum_{x\ne y} k_{xy}=\sum_z d^-(z)(d^-(z)-1)=nd(d-1)+V,
 \qquad \sum_{x\to y} k_{xy}=n\binom d2-\sum_x M_x.
\]
Subtracting the two disjoint sets of comparable pairs, using symmetry of \(k\), gives both lines. This uses endpoints only once at each radius, even when several geodesics reach them. At odd cutoffs replacing both radii by the floor loses a whole degree term on the tight interval graph.

Here are explicit ways to use the identity.

* In a failure the sum of the three nonnegative terms on the second line, **plus** the gap sum on the first, is at most \((q-2)nd^2-nd\). This is an exact combined threshold. One may replace \(V\) anywhere in this lower-bound test by \(n\beta^2/(a(n-a))\) for any cut of size \(0<a<n\) and signed net incoming arc count \(\beta\). The two shores have imbalance sums \(\beta,-\beta\), so this follows by Cauchy–Schwarz on each.
* The average overlap on all distinct ordered pairs is \([nd(d-1)+V]/[n(n-1)]\). The arc average is \((d-1)/2-\sum M_x/(nd)\). For a bound \(K\) on all distinct overlaps, put \(R=\sum_{j\in(i,l)}\sum_x |H_j(x)\setminus O(x)|\). Thus \(V+2\sum M_x+(d-K)R>(q-2)nd^2-nd\) suffices. A bound on arc pairs alone may only be used in the arc average here.
* For a local test let an integer \(J\) bound overlaps on arcs, \(K\) bound them on distinct pairs, and \(u=d-J>0\). At every vertex the strict second layer has size at least
\[
 B=\left\lceil\frac{d u^2}{u+(d-1)K}\right\rceil .              \tag{P3}
\]
Indeed from each of \(d\) first neighbors keep \(u\) successors outside the first layer. None is the root. Column counts have sum \(du\) and sum of squares at most \(du+d(d-1)K\), proving (P3). More generally, for any vertex the union of the successors of \(m\) distinct centers has size at least \(F(m)=\lceil md^2/(d+(m-1)K)\rceil\) by the same argument. Take \(K\le d\) so \(F\) is nondecreasing. For \(2\le j\le q\), define \(b_1=d,\ b_2=\max(d+B,F(1+d))\) and \(b_j=\max(b_{j-1},F(1+b_{j-1}))\) thereafter. All \(|H_j(x)|\ge b_j\) by taking centers in the preceding closed ball. Consequently \(b_s+b_{q-s}\ge qd\) at any split with \(b_0=0\) proves the order conclusion by the disjoint pair count. These are graph-class criteria, valid with upper bounds from the untrimmed graph too. They do not transfer the [V99](../astra_w2_4_quadpe_all_s_and_global_bidir_ch3_ch4/report.md) and [V102](../astra_w3_2_uniform_backward_packing_eq6_closure/report.md) short-radius sign results unchanged to larger \(q\).


**Corollary P.1 (a local overlap cutoff).** It suffices, for each root separately, that every two distinct centers in its closed \((l-1)\)-ball have at most
\[
                              K_0=\left\lfloor\frac{d-1}{l}\right\rfloor        \tag{P3a}
\]
common successors. In fact it suffices at each stage \(2\le j\le l\) to have, inside the preceding ball, **some** \(m=1+(j-1)d\) centers with average pair overlap at most \((d-1)/j\). Indeed the column square-sum proof of \(F(m)\) uses only the average over the chosen distinct pairs. The inequality
\(md^2\ge jd(d+(m-1)K)\) reduces to \(jK\le d-1\) at that \(m\). Thus the required centers are available inductively under (P3a), each positive ball has size at least \(jd\) through \(l\), and the complementary count finishes. These local bounds allow arbitrary overlaps at pairs never tested. In particular a failure forces a specific ball in which **every** selection at the first deficient stage exceeds the average cutoff.


**Path multiplicities.** There is also a direct backward count before collapsing to endpoints. From a fixed root write \(p_t(y)\) for the number of length-\(t\) walks ending at \(y\), including the point mass at \(t=0\). For \(t\le q\) all are simple paths since repeated vertices would close a forbidden subwalk, and \(\sum_y p_t(y)=d^t\). With \(E_t=\sum_y p_t(y)^2\), splitting two paths at their last arcs gives
\[
 E_{t+1}=d E_t+\sum_{u\ne v}k_{uv}p_t(u)p_t(v),\qquad
 |\operatorname{supp}p_q|\ \ge\ \left\lceil d^{2q}/E_q\right\rceil.             \tag{P3b}
\]
The second inequality is Cauchy–Schwarz. More generally put any nonnegative coefficients on lengths \(0,\ldots,j-1\) and form the nonzero sum \(b=\sum_t c_t p_t\). Then
\[
 |H_j(x)|\ge
 \left\lceil\frac{d^2(\sum b_u)^2}
 {d\sum b_u^2+\sum_{u\ne v} k_{uv}b_ub_v}\right\rceil .                        \tag{P3c}
\]
Indeed \(\sum_{u\in I(y)}b_u\) is supported on that ball and has the indicated second moment. Equality before rounding requires constant positive incoming mass throughout the ball. Normalizing this incoming mass vector by its maximum gives a fractional packing with unit terminal capacities. At any complementary split, summing the two (P3c) bounds over roots to at least \(nqd\) suffices. One can also use upper bounds on the two quadratic collision totals instead of the exact counts. This distinguishes terminal capacity from a claim of internally vertex-disjoint paths.


### P.2. The cost of a thin layer

Write \(L_j=B_j\setminus B_{j-1}\) at a fixed root. Suppose \(2\le j\le q\), \(b=|L_j|<d\), \(c=|L_{j-1}|\), and put \(P=H_{j-1}\), \(a=|P|\). Only vertices in \(L_{j-1}\) can lose successors on restriction to \(P\). No arc from \(P\) goes to the root. All rows retain at least one successor. To complete the induced graph to minimum degree \(d'\le d\), choose for every deficient row one retained successor and add as many independent copies of that successor as the deficiency requires. Use complete joins along every induced arc between the resulting fibers. Each original row and all its copies meet the floor. Any short closed walk would project to one. Thus if \(N_{d'}\) is the minimum order of a free graph at floor \(d'\), we have
\[
 N_{d-1}\le a+c(b-1)_+\quad(d\ge2),\qquad
 N_d\le a+cb-M,\qquad M=cb-e(L_{j-1},L_j).                    \tag{P4}
\]
The second bound holds since the degree loss is at most the number of exits. In particular any distinct \(r\ge2\) rows of the penultimate layer with respective numbers of missing cells \(m_1,\ldots,m_r\) have at least \(b-\sum m_j\) common successors in the last layer. If a group shares a **retained** target, its copy bill in the construction may also be replaced by the maximum of its deficiencies, using that target simultaneously.

**The initial Shen window.** Induct on \(d\), starting with \(d=1\), where following successors gives a cycle. For \(q\ge2d-2\), a first \(j\le\lceil q/2\rceil\) at a root with \(|H_j|<jd\) would have \(j\ge2,\ b<d,\ c+b\le2d-1,\ a\le jd-1-b\). If \(b=0\), \(a\le q(d-1)\) since \((2j-1)(d-1)-jd+1=(j-1)(d-2)\ge0\). Otherwise
\[
 a+c(b-1)\le jd-2d+b(2d-1-b)\le jd+d^2-3d.
\]
For \(j\le d-1\) this is at most \((2d-2)(d-1)\), and for \(j\ge d\) its difference below \((2j-1)(d-1)\) is \((j-d)(d-2)+1\). Either way (P4) contradicts induction at \(d-1\). The two half radii now give the order bound.

**Two further units of slack in the cutoff.** We extend the first range to \(q\ge2d-4\) before considering the variable window. This gives a short alternative to the local [first and second strip arguments](../../../checkpoints/shen_extension/ShenSecondStrip.lean). It suffices to take \(h=2d-q\in\{3,4\}\). The orientation count settles \(q=2\), so take \(q\ge3\). In both parities \(l=q-d+2\) and the preceding range gives \(N_{d-1}\ge q(d-1)+1\). For a first deficient \(j\le l\) in **any** free graph with floor \(d\), write \(e=jd-|H_j|\ge1\). As before \(b=0\) is impossible, and \(c+b\le2d-e\). Thus
\[
 q(d-1)+1\le a+c(b-1)\le jd-2d+b(2d-e-b).
\]
For \(j\le l-1\) the right side is at most \((l-1)d-2d+d(d-1)=q(d-1)-h\). For \(j=l,\ e\ge2\) it is at most \(ld-2d+(d-1)^2=q(d-1)+1-h\). Hence only a unit deficiency at \(l\) is possible. Put \(\eta=[i=l]\). The complementary count gives order at least \(qd-\eta\) and at most \(n(n-qd+\eta)\) ordered gaps in \(G_0\) for any such graph.

If a deficient ball exists, apply the same-degree completion in (P4) at this ball. Its order \(N\) satisfies
\[
 qd-\eta\le N\le ld-1-b+b(2d-1-b)
              \le ld-1+(d-1)^2=qd.
\]
The number \(T=N-a\) of copies added is at least \((d-2)d+1+b-\eta>0\). They occur at at most \(c\le2d-1\) original targets. Within a single fiber, no one member reaches another in at most \(q\) steps by projection. For odd \(q\) already one ordered gap contradicts the zero allowance. For even \(q\), we have \(d\ge4\), hence \(T\ge d(d-2)>2d-1\). Writing \(t_y\) for the number added at \(y\), we get
\[
 \sum_y t_y(t_y+1)\ge T^2/c+T>2T\ge qd\ge N,
\]
exceeding the allowance of at most \(N\) ordered gaps. There is therefore no deficient ball even at \(l\). This proves the extended window.

### P.3. Record deficits and a second bound on the order slack

Suppose the second range of (P1) fails. Take a minimum-order free violation with floor at most the proposed degree and prune to degree \(d=\lceil n/q\rceil\). Decreasing the degree preserves the combined range. Indeed \(40h^2\le d\) is \(80h^2-h\le q\), increasing on positive integer \(h\). The first range is settled, so \(h\ge5\), \(d\ge40h^2\). Put
\[
 p=q-d=d-h,\quad r=qd-n\in[0,q-1],\quad N_d=n,\quad
 D_j(x)=jd-|H_j(x)|,\quad C_j(x)=\max_{0\le k\le j} D_k(x).
\]
Here \(N_d=n\) by the chosen minimality. This argument would also work for an initial violation with outdegrees larger than the specified floor. For \(j\le d\) consider a positive jump \(z=C_j-C_{j-1}\) at some root. Then \(j\ge2,\ D_j=C_j\ge z,\ b=d-v\) with \(v\ge z\), and \(c+b\le 2d-z\) by taking the difference from radius \(j-2\). Using \(a=(j-1)d+v-D_j\), (P4) gives
\[
 \begin{aligned}
 M &\le (j-p-1-z)d+r-D_j+(z+1)v-v^2,\\
 (p+1+z-j)d&\le r+(z+1)^2/4 .                                 \tag{P5}
 \end{aligned}
\]
First \(z\le h+1\). Otherwise the left side of the second inequality minus the square term, increasing for \(z\le d\), is at least \(3d-(h+3)^2/4>2d>r\). Therefore \(r+(z+1)^2/4<3d\), forcing \(z\le j-p+1\). There are no jumps below \(p\). Set \(t=l-p=\lceil h/2\rceil,\ s=i-p=\lfloor h/2\rfloor\). The complementary ordered-pair count gives
\[
 n(r+1)\le\sum_x(D_i(x)+D_l(x)),\qquad
 r+1\le\binom{t+2}{2}+\binom{s+2}{2}\le(h+3)^2/4.
\]
Now \(r+(z+1)^2/4<d\), so a second pass through (P5) gives \(z\le j-p-1\). Summing the jumps again yields
\[
 C_j\le\binom{(j-p)_+}{2},\qquad
 r+1\le\binom t2+\binom s2\le h^2/4.                           \tag{P6}
\]
The binomial is zero at 0 and 1. In particular, if the right side of the order-slack bound is too small, the contradiction is already complete.

Each positive jump has a dense rectangle of actual successive layers. In the first line of (P5) move \(z(d-v)\) together and use \(z\ge1,\ D_j\ge1\). This gives
\[
 M+(v-1)^2\le(h-2)d+r,\qquad c\ge d-h+1.                      \tag{P7}
\]
For the latter inequality, \(c(d-v)\ge(d-h+1)d-r-v+D_j\). Since \(v\ge1\), the difference of this lower bound from \((d-h+1)(d-v)\) is \((d-h)v-r+D_j>0\). The following bounds allow for integer rounding.
\[
 \frac{M+(v-1)^2}{d^2}\le\frac1{320}+\frac1{57600},
 \quad v\le d/16,\qquad c\ge(1-1/180)d.
\]
Indeed \(8(h-2)\le h^2\), \(d\ge360\), \(r\le d/160\), and \((h-1)/(40h^2)\le1/180\). Also \((1/16-1/360)^2>1/320+1/57600\). Keep the rows \(A\subseteq L_{j-1}\) missing at most \(d/24\) cells each. Then
\[
 |A|\ge c-24M/d\ge11d/12,\qquad
 |O(x)\cap O(y)\cap L_j|\ge b-d/12\quad(x,y\in A).             \tag{P8}
\]

### P.4. A weighted cost for every such rectangle

Define for every vertex
\[
 m_x=|\{y\ne x:y\notin B_l(x),\ x\notin B_l(y)\}|,\quad
 P_x=(-D_l(x))_+,\quad w_x=\min(d/24,m_x+P_x).
\]
We prove
\[
                     \sum_{x\in A}w_x\ge d^2/128.              \tag{P9}
\]
Fix \(x,y\in A\). The closed \((l-1)\)-balls from all their common successors in \(L_j\) lie in \(B_l(x)\cap B_l(y)\). Each has size at least \(1+(l-1)d-E\), where \(E=\binom{t-1}{2}\le h^2/8\le d/320\) by (P6). If there are \(f\) of these centers, the union has at least \((f-1)/2\) more points than this floor. In fact, on the centers themselves positive reach at radius \(l-1\) is oriented since \(2(l-1)\le q\). Some center misses at least \((f-1)/2\) others, all present in the union. Consequently
\[
 |B_l(x)\setminus B_l(y)|\le d+E-(b-d/12-1)/2+P_x
                         \le 7d/12+P_x.                       \tag{P10}
\]
Here \(v\le d/16\), \(d\ge360\).

For real \(0\le u<d/24\), let \(Y=\{x\in A:m_x+P_x\le u\}\). On \(Y\) draw \(x\to y\) for distinct vertices with \(y\in B_l(x)\). Every such path can be chosen of length at most \(5d/8\). Indeed in a shortest path of length \(a\le l\) the final \(\min(a,q-l)\) vertices **before** \(y\) are in \(B_l(x)\setminus B_l(y)\), since reaching one from \(y\) would close within \(q\). Use (P10) and \(q-l>5d/8\). As \(3(5d/8)\le q\), this new graph is oriented and triangle-free.

If \(Y\) is nonempty, choose \(x\) of maximum outdegree there. Let \(I\) be its predecessors in the new graph. Every \(z\in I\) misses as neighbors at most \(u\) vertices, and none of the outneighbors of \(x\) can point to \(z\) by triangle exclusion. Thus \(z\) points to at least \(d_Y^+(x)-u\) of those outneighbors, as well as to \(x\), leaving at most \(u-1\) successors in \(I\). If \(I\ne\varnothing\), the internal average outdegree is at least \((|I|-1-u)/2\), so \(|I|\le3u-1\). In all cases \(|I|\le3u\). Reversing this argument at a vertex \(y\) of maximum indegree gives \(d_Y^+(y)\le3u\). Subtract the counts of the **closed** reach rows restricted to \(Y\). Their difference is at least \(|Y|-1-6u-m_x\) and by (P10) at most \(7d/12+P_x\). Hence
\[
 |Y|\le 1+7d/12+7u .
\]
In fact (P10) can be sharpened by one uniformly. Its constant before \(P_x\) is at most \((1/2+1/32+1/24+1/320)d+1/2\le7d/12-1\) for \(d\ge360\). Thus \(|Y|\le7d/12+7u\) always. Integrating the finite step function \(|A|-|Y|\) for \(0\le u<d/24\) gives the sum of the clipped weights. Its lower bound
\[
 (11d/12-7d/12)d/24-7(d/24)^2/2=d^2/128
\]
proves (P9).

### P.5. Counting the same marked layers backwards

Write \(T_a=\sum_x C_{p+a}(x)\) for \(0\le a\le h\). The ordered pairs incomparable at radius \(l\) are a subset of \(G_0\), so the disjoint reach count implies
\[
 \sum_x w_x+n(r+1)\le\sum_x(D_i(x)+D_l(x)+P_x)\le 2T_t.          \tag{P11}
\]
In particular \(T_t>0\). For every \(2\le a\le h\), multiplying (P9) by the jump size and using \(z\le j-p-1\) gives
\[
 \frac{d^2}{128} T_a
 \le \sum_x w_x\sum_{b=1}^{a-1}b|L^-_{p+b}(x)|
 \le \binom a2 d\sum_x w_x + 3(a-1)\frac d{24}T_h.              \tag{P12}
\]
For the first inequality interchange the root and the marked endpoint in the layer count. For the second put \(F_k(x)=|H^-_k(x)|\). For \(p\le k\le d\),
\[
 F_k(x)\le n-1-|H_{q-k}(x)|\le kd+C_d(x),\qquad
 \sum_x(kd-F_k(x))_+\le2T_h.
\]
The last bound uses transposition, so the sum without positive parts equals \(\sum_x D_k(x)\le T_h\), while total excess is at most \(T_h\) by the pointwise inequality. Expand the inner sum in (P12) as
\(\sum_{j=0}^{a-2}(F_{p+a-1}(x)-F_{p+j}(x))\).
For each difference the linear parts contribute \((a-1-j)d\) and the two error sums cost at most \(3T_h\max w_x\). This proves (P12).

At \(a=h\), (P11)–(P12) give
\[
 \left(\frac1{128}-\frac{h-1}{8d}\right)T_h
      \le \frac{h(h-1)}d T_t,
\]
so \(T_h<4T_t\) since \((h-1)/d\le1/180\) and \(h^2/d\le1/40\). At \(a=t\), dividing by \(d^2T_t\) gives
\[
 \frac1{128}\le \frac{t(t-1)}d+\frac{t-1}{2d}
 \le\frac1{160}+\frac1{720}<\frac1{128}.
\]
Here \(t(t-1)\le h^2/4\) and \((t-1)/d\le1/360\). This contradiction proves (P1). In particular the new window is fully independent of any assumption of primeness, weighted minimality, saturation or regular indegrees. It grows like \(q/2+\sqrt{q/320}+O(1)\). No unrestricted all-cutoff bound \(d\le2q+1\) follows.

**Exact checks for this section.** The verifier evaluates the constant inequalities as rationals and the boundary parameters \(d=40h^2\) for \(3\le h\le1024\). It also checks the two prefix estimates on bounded integer ranges. Its graph panel consists of 55 tight intervals at \(2\le q\le12,\ 1\le d\le5\), the same 55 step systems at order \(q(d+1)+1\) with only the jump \(0\to d\) changed to \(0\to d+1\), and nine examples with a thin second layer. The first systems are free by the step sum, and in the modified ones the indegree variance is two since one target loses and one gains a predecessor. For the last examples take \(2\le q\le10,\ d=q+1\), a root pointing to a directed \(d\)-cycle, and every cycle vertex pointing to \(d-1\) common exits. Send the exits through \(q\) successive blocks of size \(d\) and then back to the \(d\)-cycle with complete joins, redirecting one final arc to the root. Every mixed cycle crosses the block chain, and the root has exactly \(2d-1\) positive endpoints through radius two. The verifier checks both degree completions at this prefix and independently computes forward and backward layers, (P2), cut variances, and the overlap bounds throughout the panel. The universal degree argument uses no enumeration.

### P.6. Returning to the P74 and P83 degree residue

For a minimum weighted failure minimize first order and then arc count, and use \(T=N^{-1}\) from Lemma 1.3. Put \(\delta=\delta^+\), \(z_i=d_i^+-\delta\), \(\rho=n-1-q\delta\), \(X=T\mathbf1\). In this paragraph the two orders and the two signs of the counting residue are especially important. Direct multiplication and arc minimality give
\[
 qTz=\mathbf1+\rho X,\qquad
                         qT_{ji}\ge1\quad (i\to j).             \tag{P13}
\]
Indeed \(N\mathbf1=qz-\rho\mathbf1\). If the second inequality failed, after deleting \(i\to j\) the nonnegative vector \(Te_i\) would still have strictly positive centered score at \(i\) and zero elsewhere. Adding sufficiently little positive \(X\) makes every score positive on the deletion, impossible.

For \(i\ne j\), \(T_{ij}>0\). In fact \(\operatorname{adj} N\equiv(1-n)I+J\bmod q\) since \(N\equiv I-J\). The adjugate of \(I-J\) is the displayed matrix by the eigenvalues \(1-n,1,\ldots,1\) and multiplication (here \(n>1\)). Thus every off-diagonal cofactor is nonzero. In particular \(z\ne0\) at \(\rho=0\). If two distinct rows \(i,k\) are high, choose \(j\in O(i)\setminus\{k\}\), possible since \(\delta\ge1\) by strength. Then \(q(Tz)_j\ge qT_{ji}+qT_{jk}>1\). Hence there is a unique high row, of excess one by (P13), and \(T e_i=\mathbf1/q\). By C.1 (or the orientation count for \(q=2\)) a graph at \(n=q\delta+1\) with \(\delta\le3\) would already be doubly regular, so \(\delta\ge4\). The same proof applies after reversal, which preserves both minima by Lemma 1.3 and minimization in a smaller alleged failure. This recovers the P83 residue restriction in its correct domain. At a literal minimum \(\rho=-1-r\), so it cannot be substituted for (P1).

## R. Odd returns, imbalance and a cut test

This gives a self-contained literal version of the parity mechanism of V97 and a cut-sensitive extension. Prune to any exact positive outdegree \(d\), set \(P=A_G/d\) for this section, and take a stationary probability \(\mu\). For existence, average the first \(N\) iterates of any probability. The difference from its translate tends to zero by telescoping, so a convergent subsequence gives stationarity. Write \(\sigma=\sum\mu_x^2,\ \Phi(R)=\sum_{(x,y)\in R}\mu_x\mu_y\). Let \(D^a\) mean exact length-\(a\) reach, with composition in walk order. All positive powers of \(P\) have entries at most \(1/d\) by averaging the final step.

For a relation \(R\), integer \(a\ge1\) and \(R'=D^a\cup D^a R D\), put \(T=P^a,\ U_z=\{y:(y,z)\in R\}\). If \(R\) contains no reversed arc, then
\[
 \Phi(R')\ge\Phi(R)+d\sigma,\qquad \Phi(D^a)\ge d\sigma .        \tag{R1}
\]
Indeed \(U_z\) and \(O(z)\) are disjoint. Pointwise,
\(P_z(R'(x))\ge T_x(U_z)+T_x(O(z))\).
If the first term is positive all of \(O(z)\) is reached. Otherwise use the entry cap of \(T\) on \(D^a(x)\cap O(z)\). Average with \(\mu_x\mu_z\), using stationarity at both ends and \(\sum_z\mu_z\mu(O(z))=d\sigma\). The initial bound follows by averaging \(1_{D^a(x)}(y)\ge dT_{xy}\) with \(\mu_x\mu_y\).

Let \(i=\lfloor q/2\rfloor,\ l=q-i\), \(U=\bigcup_{j=1}^lD^{2j-1}\), \(V_e=\bigcup_{j=1}^iD^{2j}\). Use \(a=1\) repeatedly for the odd union. For the even union build \(i-1\) odd lengths and use a final \(a=2\), starting with \(D^2\) if \(i=1\). Each intermediate \(R\) has lengths at most \(q-1\). Thus \(E=\Phi(U)+\Phi(V_e)-qd\sigma\ge0\). For \(H=V_e\cap U^\top\) and \(Z\) the off-diagonal complement of \(V_e\cup U^\top\), inclusion-exclusion gives
\[
                 1=(qd+1)\sigma+E+\Phi(Z)-\Phi(H).              \tag{R2}
\]
Each overlap closes an odd walk of length at most \(2q-1\), necessarily simple since two positive closed walks would cost at least \(2q+2\).

Here is a combined threshold that needs neither a positive stationary law nor its computation. For a proper nonempty shore \(X\) put \(a_x=d\,1_X(x)-|O(x)\cap X|\), \(\bar a=n^{-1}\sum_xa_x\), and
\[
 B_X=\frac{\bar a^2}{\sum_x(a_x-\bar a)^2}
 \quad(0/0=0),\qquad
 b=\max_y\big(|H(y)|+|H^\top(y)|\big).
\]
Since \(\mu\cdot a=0\), Cauchy–Schwarz gives \(\sigma\ge1/n+B_X\). The numerator is the square of the net arc imbalance divided by \(n^2\). The bound \(2\mu_x\mu_y\le\mu_x^2+\mu_y^2\) gives \(\Phi(H)\le b\sigma/2\). A necessary condition for a failure is therefore
\[
            b/2\ \ge\ qd+1-\frac{1}{1/n+B_X}
            \ \ge\ 1+\frac{n^2 B_X}{1+n B_X}.                   \tag{R3}
\]
In particular the absence of odd cycles through \(2q-1\) proves the order conclusion, as does \(b\le1\). If \(b=2\) and some cut is unbalanced, the conclusion still follows. All cuts balanced is equivalent to all indegrees \(d\), by singletons and summation. At \(b=2,\ n\le qd\) equality requires \(n=qd\), uniform stationarity, \(Z=\varnothing,\ E=0\), and every incident count exactly two. The formula with \(\Phi(H)\) retained is more discriminating on sparse exceptions. These statements impose no extra ban on even returns.

For clarity, the split into lengths loses information. In a pure disjointness proof with two positive-length lists of sizes \(s,t>0,\ s+t=q\), and gaps at least two within each list, the sum of the maxima is at least \(2q-2\). Equality forces an even sum, which exceeds \(q\) for \(q>2\). To exclude all cross sums solely by freeness and an initial odd-length exclusion one therefore needs the odd bound to reach at least \(2q-1\) for this argument. This is a limitation of the length lists alone.


**Rigidity at the last integral endpoint.** In fact \(b\le2\) always suffices. Suppose otherwise with \(b=2\), so that all the equalities above hold. We can take \(q>2\). In particular the stationary weights are all positive and every used nonnegative slack in (R1) vanishes.

If \(i=1\), the even union consists only of length two. Equality in the initial bound gives exactly \(d\) two-step targets per row. Thus all successors of a vertex have the same open row. If \(i\ge2\), we have \(q\ge4\) and the odd union includes the extension of length one to lengths one and three. At a two-step pair \(x\to u\to z\), equality of the pointwise bound gives
\[
                              O(x)\subseteq I(z)\cup O(z).      \tag{R4}
\]
In particular \(z\notin O(x)\), so every open row is independent. For \(u,w\in O(x)\) with unequal rows choose \(a\in O(u)\setminus O(w)\) and \(b'\in O(w)\setminus O(u)\). By (R4) we have \(a\to w,\ b'\to u\), producing a forbidden return \(u,a,w,b',u\). Hence again all successors of any one vertex have the same open row.

Starting at any vertex, the successive exact-length target sets therefore all have size \(d\) and every join to the next set is complete. Two such sets among the first \(q+1\) cannot meet, since an intersection gives a return of length their index difference by following the complete joins. Thus \(n\ge(q+1)d>qd\). This proves the claim. More quantitatively for \(q>2\), \(E\) includes at least
\[
 \frac1d\sum_{(x,z)\in D^2}\mu_x\mu_z
                   |O(x)\setminus(I(z)\cup O(z))|,             \tag{R5}
\]
the active slack of the same odd extension. It can be retained on the right of the first inequality of (R3) as an additional term divided by \(\sigma\). This counts actual offending incidences in the pruned graph.

## W. Two weighted tests

These tests take just the graph and the cutoff. The first peels the sets of rows competing for a column. The second packs the uniform laws of minimum vertex cuts, with a nested description for cuts separating a fixed ordered pair. They can be evaluated without a choice of deletion dual or quotient profile.

### W.1. Successive saturation of predecessor sets

For each column \(j\) form the weighted set \(C_j=I(j)\cup\{j\}\), with charges \(M_{ij}\) on its members. Start with all rows live and masses zero. At each step, for the live set \(L\), compute
\[
 \theta=\min_{j:C_j\cap L\ne\varnothing}
 \frac{1-\sum_{i\notin L}M_{ij}x_i}{\sum_{i\in L}M_{ij}}.       \tag{W1}
\]
Give each live row mass \(\theta\) and freeze the live rows of every minimizing column. On the live set a column with no larger residual capacity and entrywise larger coefficients dominates another in (W1). Group identical live coefficient vectors with the same residual capacity. One may minimize over the undominated antichain of these classes, recovering all ties before freezing. This uses the actual diagonals, which can distinguish even identical predecessor sets.

**Theorem W.1 (test F).** With \(X=\sum x_i\) at termination, \(v_q\le1/X\). Accept if \(X\ge1\). At a positive tight pair \(w,p\), F accepts exactly when
\[
 \forall i\ \exists j\in\{i\}\cup O(i),\qquad
                  p_i=\max_{a\in C_j}p_a.                     \tag{W2}
\]
In particular the smallest level of the dual must be a union of whole closed predecessor sets, and every one of its vertices has such a witness. All columns witnessing that level have maximum indegree.

**Proof.** The first level is \(1/(1+q\Delta^-)>0\). At each later step any column still meeting live rows had strict slack after the previous step, so levels strictly increase. Some live row freezes at each step by the diagonal, and all loads stay at most one. Thus \(x/X\) gives the bound. A frozen row has a witness column saturated when it froze, with no subsequent change in any contributing row.

At a positive tight pair, acceptance forces \(X=1,\ x=p\) by pairing and uniqueness, giving (W2). Conversely suppose (W2) holds. After any correct earlier freezes the ratio in (W1) is the weighted mean of the remaining \(p_i\) in that column, since all loads bind. A minimum remaining coordinate has a witnessing column containing no larger coordinate, so the next level is precisely that minimum and exactly the rows at that value freeze. Induction proves the converse. Columns attaining the first ratio have maximum indegree by its formula. \(\square\)

### W.2. Convex packing of minimum separators

Use a strong graph with a proper separating cut and \(k=\kappa>0\). For each forward fragment \(A\) form the incidence vector \(s_A=\mathbf1_{\partial A}\). Test S asks for the following finite system to be feasible.
\[
 \exists\lambda_A\ge0,\quad \sum_A\lambda_A=1,\qquad
 \sum_A\lambda_A\big(1_{j\in\partial A}+q|I(j)\cap\partial A|\big)\le k
 \quad(j\in V).                                                 \tag{W3}
\]
All minimum separators occur, by taking a terminal component after deletion. Repetitions need only one representative. The equivalent price test asks that for every nonnegative vector \(z\), some minimum cut satisfy
\[
                   \sum_{i\in\partial A}(Mz)_i\le k\sum_j z_j.
                                                                    \tag{W4}
\]
Indeed apply the closest-point separation argument of (2) to the convex hull of the rows \(s_A^\top M/k\). For a direct finite arithmetic implementation intersect the probability simplex with (W3) and test solutions of full-rank active linear systems. If a feasible point lacks full active rank, move along a common null direction until another independent inequality binds, possible by boundedness. This also proves that rational input admits rational certificates.

**Theorem W.2 (test S).** Acceptance implies \(v_q\le1\). In (W3) one may insist that fragments grouped by a common ordered anchor \(a\in A,\ b\notin\Gamma A\) form a chain for each anchor pair. At a positive tight pair S accepts exactly when
\[
 kp\in\operatorname{conv}\{s_A\},
 \quad\text{equivalently}\quad
 k\,p\cdot f\le\max_A f(\partial A)\quad\text{for all real }f.  \tag{W5}
\]
Here \(f(X)\) denotes a sum. In particular every vertex must lie on a minimum separator, \(p_j\le1/k\), and every successful representation saturates every column.

**Proof.** Take \(p_*=\sum\lambda_A s_A/k\). Its original loads are exactly those in (W3) divided by \(k\). For the chain assertion assign any permissible anchors to the finitely many pieces. Keep the vector sum and total mass for each anchor pair and maximize \(\sum_A\lambda_A |A|^2\) in that group, which is possible by compactness. For incomparable positive pieces \(A,B\) the union and intersection are admissible with the same anchors. By (C2) both are fragments and \(\Gamma(A\cap B)=\Gamma A\cap\Gamma B\). Hence \(s_A+s_B=s_{A\cup B}+s_{A\cap B}\) coordinatewise. Moving the smaller mass to the union and intersection increases the objective by that mass times \(2|A\setminus B||B\setminus A|\), impossible. At positive tightness \(p_*=p\) by uniqueness. Conversely representation of \(kp\) works. The support inequality characterizes the hull by separating an exterior point from its nearest point, as in (2). The remaining conclusions follow coordinatewise. \(\square\)

For either test, with a passing dual \(p_*\), equality \(v_q=1\) holds exactly when there is a probability \(w\) with \(Mw\ge\mathbf1\), binding on the positive rows of \(p_*\) and supported on its columns of load one. Necessity follows by pairing an optimizing \(w\), sufficiency from the inequalities. A **positive tight pair** occurs exactly when \(p_*>0\), all its loads bind, and \(M^{-1}\mathbf1>0\). In this last test the sum of the right solution is automatically one by pairing. Thus (W2) and (W5) describe the extra combinatorial restrictions at positive equality, while this inverse check recognizes it without a promised pair. On \(I(qd+1,d)\) both tests succeed with equality. Both degrees are \(d\), giving the uniform equalizers and the single freezing level. The \(d\) successors of any vertex form a separator, and deleting fewer than \(d\) points leaves the clockwise successor among surviving points at distance at most \(d\). Translating the separators averages to the uniform law.


## X. Strict separations and their quantifiers

For each \(q\ge2\) put \(r_0=2q+7\) and let \(m\ge8r_0\) be arbitrary. Use the following two families.

* **I.** Start with \(I(r_0,2)\). Add \(0\to a_1\to\cdots\to a_m\). Send every \(a_j\) to core vertex 1 as well.
* **II.** Start with the unit cycle on \(0,\ldots,m+q\), in this order. For \(0\le i<m\) add the heads \(m+j\) for \(0\le j\le\min(i,2)\). Take the union, counting a repeated head once.

| Family | F | S | Uniform dual | P38 first | P38 second | P83 selected roots below | P83 contraction class below |
|---|---|---|---|---|---|---|---|
| I | pass | fail | fail | fail | fail for \(q>2\) | fail | fail |
| II | fail | pass | fail | fail | fail for \(q>2\) | fail | fail |

Both have \(v_q<1\). F and S in the table are the complete graph tests. The two P38 columns allow arbitrary fixed averaging laws. The P83 columns specify the inputs, and the limitations of unrestricted comparisons are proved below.

### X.1. Geometry

In I the core already has girth greater than \(q+1\) by the step sum. A visit to the path replaces the single step \(0\to1\) by a longer route. In II every cycle uses the wrap. The shortest distance from zero to \(m+j\), \(0\le j\le2\), is \(j+1\). A jump into \(m+i\) requires reaching at least label \(i\) first, and subsequent steps are units. Thus the girth is \(q+2\). Both graphs are strong by their spanning unit routes (in I use the excursion in place of the core step). The vertices of indegree exceeding \((n-1)/q\), called hot here, are exactly 1 in I with \(m+2\) predecessors, and \(m,m+1,m+2\) in II with counts \(m,m,m-1\). The other indegrees are at most two. The outdegrees vary as well. Unequal incoming and outgoing counts at a hot vertex give different diagonals of \(A_G^\top A_G\) and \(A_GA_G^\top\), proving nonnormality and the stated uniform failures.

The core of I is prime. A proper nonsingleton module must fit in one row by taking an exterior predecessor. A consecutive pair is split by the second successor of its later member. In the whole graph any module meeting two core points contains the core by intersection. Each path vertex distinguishes core points. A module containing just one core point and some path points is split by a core predecessor of that point different from 0. A module inside the path is split by the predecessor of its earliest point. In II a proper module likewise lies in a row and has size at most four. A hot and a cold point have too many different incoming arcs to lie together, even after ignoring four possible internal predecessors. Each row contains at most one cold point. Among the hot points, row 0 separates the first from both others, and row 1 separates the last two. Thus both families are prime.

### X.2. Opposite outcomes

In I the first column to bind in F is 1. It freezes that vertex, its two core predecessors and all path vertices. Each of the remaining \(r_0-3\) coordinates reaches at least \(1/(2q+1)\) since every other column has total coefficient at most \(2q+1\) and the frozen value is smaller. Thus \(X>1\). The only singleton cuts are \(0,1,a_1,\ldots,a_{m-1}\). Removing either endpoint breaks access to or from the path, and removing a nonlast path point strands its successor. All other deletions leave the core connected by skipping one point and retain the necessary path routes. A dual supported on the cut vertices would satisfy \(p_1+q(1-p_1)\le1\), hence \(p_1=1\), impossible at an exit of 1. Thus S fails even with arbitrary mixtures.

In II the first level \(\theta=1/(1+qm)\) freezes all labels through \(m+1\), by the two maximum columns. At \(m+2\) the charge already committed by predecessors leaves at most \((q+1)\theta\) for that row. Each remaining row has an exit and therefore mass at most \(1/q\). Consequently
\[
 X\le (m+q+3)/(1+qm)+(q-2)/q<1,                                \tag{X1}
\]
by \(m\ge8r_0\). For S use the \(q+1\) singleton cuts at \(0,m+1,m+2,\ldots,m+q\). Vertex 1 has sole predecessor 0, vertex \(m\) has sole exit \(m+1\), and the remaining designated cut points are likewise sole exits of their unit predecessors. The selected rows have disjoint open exits, giving a dual at uniform mass on them since a column receives at most one diagonal and one predecessor contribution. Adjoining row \(m\) preserves disjointness, giving a strict dual at uniform mass \(1/(q+2)\) on this enlarged list, without any assertion that \(m\) is a cut.

### X.3. The fixed ball-pin averages of P38

At root \(x\) and \(1\le j<q\) use the positive forward ball \(H_j(x)\) and reverse ball \(H^-_{q-j}(x)\). Minimize the weight of \((O(x)\cup O(F))\setminus F\) on
\(H_j(x)\subseteq F\subseteq V\setminus(\{x\}\cup H^-_{q-j}(x))\).
For unit price at a column the minimum is zero on either family. Choosing the lower set gives a boundary inside \(H_{j+1}(x)\), choosing the upper gives one inside \(H^-_{q-j}(x)\) since no predecessor of \(x\) stays inside. The two balls are disjoint by girth. Unit prices are limits of positive prices, and minima of finite lists are continuous.

The first test asks for a fixed root probability \(\nu\) with the average sum of these minima at least \((q-1)\) times average outgoing weight for all prices. Summing the column conditions would give zero at least the positive average outdegree times \(q-1\). The second replaces the last minimum by incoming weight, giving exactly
\[
                    \nu(O(y))\ge(q-1)\nu(I(y))\quad(\forall y). \tag{X2}
\]
Necessity follows from unit prices and sufficiency from nonnegativity of the other minima. For \(q>2\), define \(z\) by mass 1 on core vertices in I or on labels \(0,m,\ldots,m+q\) in II, and \(1/(2m)\) elsewhere. In I at each core vertex the outgoing mass is at least two and incoming mass at most \(5/2\). On the path the outgoing mass is at least one and incoming at most one. In II every vertex sends to mass at least one and receives at most \(3/2\), by the listed incidences. Thus \((q-1)A_G z>A_G^\top z\) everywhere, contradicting (X2) after pairing. At \(q=2\) a skew matrix \(A_G-A_G^\top\) has game value zero by (2)'s separation argument and transposition with negation. Its maximizing law gives (X2), so strict separation from this second test is impossible there.


### X.4. Selected deletion actions and repaired contractions of P83

A deletion action at \(i\) is a probability omitting \(i\), with all other loads at most one. On the hot roots supply the following actions, one at each. Include every available hot-root action concentrated on a single predecessor. In I use the point at \(a_m\). In II use the point at \(m\) for \(m+1\) and the point at \(m+1\) for \(m+2\). For root \(m\) put
\[
 \alpha=(q-2)/(q(q-1)-1),\quad u_0=1/q,\quad u_2=(1-\alpha)/q,\quad
 u_j=\alpha\quad(m+2\le j\le m+q),                             \tag{X3}
\]
with zeros elsewhere. The sum is one, \(0\le\alpha<1/q\), and \((q+1)\alpha\le1\) by multiplication. At 0 the load is at most \(1/q+q\alpha\), at 1 it is one, at 2 and 3 at most one, and the unit suffix has loads at most one. The three hot loads are \(2-\alpha,1-\alpha,1\), respectively. Thus the centered hot blocks (action loads minus one) are
\[
        [q-1],\qquad
        \begin{pmatrix}
        1-\alpha&-\alpha&0\\
        0&q-1&-1\\
        -1&0&q-1
        \end{pmatrix}.                                            \tag{X4}
\]

To see precisely what is ruled out, P83 §8 uses \(r'=n-1-q\delta^+\), excess vector \(z'=d^+-\delta^+\mathbf1\), signed prices \(u\) with \((A_G+I/q)u\ge z'\), \(\sum u\le r'\), and actions on the positive coordinates of \(h=(\mathbf1-u)_+\). Indeed \(N(\mathbf1-u)\le0\) by expansion. Apply each required action to this inequality. Clipping negative components to zero can only decrease the pairing because all off-root centered loads are nonpositive. The result on those coordinates is \(C h\le0\), with \(C\) the centered action matrix. This is also the directly tested residual condition in the surplus variant. Extend \(h\) by zero to omitted hot roots, where the inequality holds automatically. It must be nonzero since \(r'<n\). Neither block (X4) admits such a vector. In the second, \(h_m\le\alpha h_{m+1}/(1-\alpha)\), \(h_{m+1}\le h_{m+2}/(q-1)\), \(h_{m+2}\le h_m/(q-1)\), forcing zero. This defeats all price choices and submenus on the supplied actions.

For completeness the residual condition with positive overloads indeed suffices. Restrict to the positive support of \(h\), write the block as \(\operatorname{diag}(t)-Z\) with \(Z\ge0\) off diagonal and zero diagonal. Then \(s_i=(Zh)_i\ge t_i h_i>0\). Use a stationary probability \(\pi\) for \(Z_{ij}h_j/s_i\). Mixing actions proportionally to \(\pi_i/s_i\) gives incoming slack \(\pi_j/h_j\) in the same unnormalized units, at least the overload \(t_j\pi_j/s_j\). Exterior loads already pass. A nonpositive overload is already a dual.

For P83 §9 allow **every** independent block \(K\) of size at least two, every quotient repair, every splitting and every supplied profile with exterior masses
\[
                    y_i\ge \frac{3}{4(n-|K|+1)}\quad(i\notin K). \tag{X5}
\]
This includes the uniform quotient profile, which is a repaired dual for example after erasing all arcs. A lift needs the original loads at most one, irrespective of how the middle network splits its mass. At least \(\lfloor m/2\rfloor\) fan tails remain outside \(K\) by consecutive adjacency. Call their number \(a\). All send to the same hot point (1 or \(m\)), and \(n-|K|+1\le a+r_0+1\). Already their load there is at least
\[
                    3qa/[4(a+r_0+1)]>1                         \tag{X6}
\]
since \(a\ge4r_0\) and \(q\ge2\). This holds even when the hot point is itself contracted. Thus no such lift exists even without the two-family network restriction. The class is nonempty within that restriction. For an independent pair the possible nonempty traces consist of its two singletons and the whole pair, partitionable into two internally disjoint families.

**Why the quantifiers cannot all be removed.** Any graph with a dual and an independent pair passes the unrestricted existential repaired-profile test. Aggregate the dual on that pair, erase all quotient arcs, and split it back. Explicitly the original load inequalities are just \(x_i\le1-qy(I(i))\) on the pair and \(x(I(j)\cap K)\le(1-y_j)/q-y(I(j))\) outside, where \(x\) is the split mass. These are the network capacities, and the two singleton flows realize the split through the whole-pair capacity when present. Every oriented graph other than a tournament has such a pair. Likewise the newly constructed sparse strict dual in II is itself a successful deletion action at any omitted vertex. In I one may use \(q+1\) disjoint two-step core rows by taking tails \(0,2,\ldots,2q\) and equal masses (the extra exit at 0 is private). Hence some other deletion actions succeed in both. A graph-level separation from arbitrary repaired profiles on these families would be false. The strict comparisons are (X4) and (X5), in addition to both directions between F and S.

## Verification and reproducibility

Run from the repository root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/verify_astra_datg100.py
~~~

**Measured run.** The command above exited with code 0 in 5.32 seconds of wall time. GNU time recorded peak RSS of 33,932 KiB. Standard error was empty, with zero warnings. The output directory contained no `__pycache__` directories or `.pyc` files.

The program uses Python integers, rational arithmetic and finite sets only. The following are regression tests. No finite sample is used to extrapolate a theorem.

| Part | Exact replay |
|---|---|
| §2 | Ten bases obtained by one redirection and duplication from \(I(qd+1,d)\), \(2\le q\le6,\ d=2,3\), then \(t=16\). Check the 20 graphs before and after the single row replacement, 10 prime quotients, incoming and outgoing equivalence classes, strength, join losses, degree, freeness and the extra safe insertion. |
| C | 27 intervals and 27 cyclic products, \(2\le q\le10,\ 1\le c\le3\), checking layer and block incidences, the sink orbit, degrees, freeness and both neighborhood maps. Endpoint controls do not extend the classification's hypotheses. |
| A, W | Growth recurrences through \(q=32,d=16\), additional peel and cut checks through \(q=49\), and 5,050 binary matrices with one to three left and one to four right points. Compare subset deficiencies to an independent matching recursion. Check 11,242 anchored pairs of fragments by enumerating proper shores in intervals with \(2\le q\le6,\ 1\le d\le3,\ qd+1\le13\). |
| P | The graph panel and parameter checks specified at the end of P.5. The path identities use up to three roots of each graph, every length through \(q\), and both single-length and cumulative prefix counts. Check the integer inversion of (P1) through \(q=100000\). |
| R | 64 controls over \(2\le q\le9,\ 1\le d\le3\). Use the intervals and complete equal-block blowups of a \((q+1)\)-cycle, plus the single-redirection duplication when \(d>1\). The regular controls have uniform stationary law. In the duplication split the original mass at zero in the ratio \(d-1:1\), since exactly one of its \(d\) incoming arcs was diverted and the two copies send to identical targets. Test both reach masses, (R2), (R5) when applicable and all nontrivial initial segment cuts. |
| W, X | 32 positive equality intervals over \(2\le q\le9,\ 1\le d\le4\), and both separating families for the same cutoffs at \(m=8r_0,8r_0+1\). Check all single-vertex cuts, primality, the complete freezing algorithm, passing or excluding cut supports, both extremal pin choices, all displayed residuals and the exterior obstruction over the entire admissible count range. |

The control bases in §2 have order \(qd+2\), so the lifts have order \(qD+1+2t\). They check the mechanics of the construction, **without** exhibiting a literal failure. The unique-pair and prime checks use the following exact procedure. In a strong graph every proper module has an outside predecessor. For a pair with a common predecessor, repeatedly adjoin every vertex distinguishing a current member from the first member, in either direction. Every module containing the pair must contain each addition. At termination the set is a module by the absence of distinguishers. Loss of all common predecessors rules out any proper extension. Every proper nonsingleton module would thus be detected on a pair, and any module larger than the exceptional pair would contain a different pair. This proves the search rule.

## Final. What remains

The following is the scope of these proofs. The table makes no assertion of optimality among other methods.

| Question | Conclusion here |
|---|---|
| Literal order with unrestricted indegrees | All \(d\) at \(q=2\). At any cutoff, \(d\le f(q)\) as below, or the local overlap, variance or return criteria of P and R. |
| Connectivity | Both degree floors \(d\) suffice at \(k\ge d-2\). With only the outdegree floor, \(k=d\) suffices and \(k=d-1\) leaves only \(n=qd\) with (C5), (A6) and the full-row restrictions. No general \(d-3\) closure follows. |
| Atoms | A literal order minimum has every forward fragment of size at least \(2q+2\). There are stronger tests (A6), (A13), the matching (A5) and the two-shore inequality (C7). |
| Tight graphs | A smallest possible fragment at deficit at most three gives (C8). Matching its size to the connectivity gives (C9), including the deficit-three classification on this slice. General injectivity is open. |
| Weighted passage | F and S have exact positive-pair criteria (W2), (W5), with strict separation on both sides. The P83 input restrictions in X.4 are essential. |

Explicitly put
\[
 g(q)=\left\lfloor\frac{1+\sqrt{1+320q}}{160}\right\rfloor,\qquad
 f(q)=\left\lfloor\frac{q+\max(4,g(q))}{2}\right\rfloor .         \tag{F1}
\]
This is (P1) solved for integral degree since \(80h^2-h\le q\) is exactly the variable-gap inequality at \(h=2d-q\). The floor on \(d\) handles the parity. For example the respective values at \(q=1995,7990,31980\) are \(1000,4000,16000\), by substituting \(h=5,10,20\) at equality. This grows as \(q/2+\sqrt{q/320}+O(1)\). Neither the uniform \(2q+1\) window nor the unrestricted arc-only half-degree overlap bound has been established by this argument.

**Surviving minimum.** At a least literal order we can retain exactly \(d\) exits. Then \(d>f(q)\), \(0\le qd-n\le q-2\), \(1\le k\le d-1\), and each proper induced graph obeys both order estimates. Every such pruning must have a first deficient half-ball at some root, with the overlap excess of (P3a), and a vertex with at least three incident parity-overlap pairs by R. A cut of minimum size has the matching and congestion costs in A. If both degree floors survive then \(k\le d-3\). Saturation is a different available choice, giving injective neighborhoods, while the prime antichain reduction of Lemma 1.3 is weighted. None of these distinctions can be suppressed in applying the next test.

**A falsifiable next step.** In a prime tight input with injective open maps, search at an arc \(x\to y\) satisfying \(I(y)=I(x)\cup\{x\}\) for **two distinct** exits of \(y\) outside \(O(x)\). One is automatic. Proving the existence of the second is exactly (5). A smaller intermediate target is to show that if there is only one, then for some split in (6)
\[
                  |P|-k+e_i\ge(q-1)(D-k)
\]
under the additional hypothesis \(k=D-2\), **without** an indegree floor. This asks for a single unit beyond the allowed total, on actual two-sided balls. It has an explicit negative witness format given by (3), both neighborhood tables and a minimum cut. The equivalence of the unrestricted target uses the one-row construction, so it is a genuine remaining CH problem.

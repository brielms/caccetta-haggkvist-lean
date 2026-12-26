# Two contractions, signed cuts and simultaneous tight deletions

**Pure DATG 103 · All-cutoff closure strike 16**

## Abstract

At every cutoff \(q\ge3\), a free graph of minimum outdegree at least four on at most \(4q+1\) vertices has exactly that order and both degrees four everywhere. Thus degree four is excluded from the counting-boundary failure problem before testing signs. The proof contracts two vertices using the first two predecessor layers. In general degree we give a signed packing test, an exclusion from two return shells, a bound after a sequence of exchanges, and a classification of the components with the smallest positive indegree variance.

For a zero-diagonal minimum, four exceptional vertices leave at most one rational direction uncontrolled by the exterior incidences. We give an explicit lift with a degree moment for that direction. With equal minimum degrees, the excess is at least \(3q\) for \(q\ge4\). At the remaining cutoff one degree profile survives at \(E=2q\), with two possible induced graphs on the exceptional set. At positive equality, three arbitrary weights on either side are impossible at order \(2q+1\), and a discrepant two-cell quotient requires \(d\ge5\) at order \(qd+1\). Two constructive weighted bounds separate in both directions for every \(q\ge2\).

The starting point is [Strike 9, P93](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md), especially Theorems 1.2, 2.1, 3.6, 4.1, 5.2, 5.3 and 6.2. We derive the facts we use. The general three-valued question, the full counting boundary and the zero-diagonal branch remain open. The [exact verifier](verify_astra_datg103.py) checks the finite parts of the proofs. All unbounded arguments are given below.

## 1. The minimum-order argument and sets with one common exterior neighborhood

Fix an integer \(q\ge2\). A graph is a finite nonempty simple digraph. It is **free** if it has no closed directed walk of positive length at most \(q\), equivalently no directed cycle of such length by taking a shortest closed subwalk. In particular there are no loops or digons. Put \(n=|V|\). Use tail rows \(A_{xy}=[x\to y]\), exit and entrance sets \(O_x,I_x\), degrees \(d^+_x,d^-_x\), and \(h_x=d^-_x\) when discussing indegrees. For either sign write
\[
 \delta^\pm=\min_x d_x^\pm,\quad z^\pm=d^\pm-\delta^\pm\mathbf1,\quad
 E^\pm=\sum_x z_x^\pm,\qquad r^\pm=n-1-q\delta^\pm.
\]
For a column \(w\) put \(w(S)=\sum_{x\in S}w_x\), and denote the probability simplex by \(\Delta\). Write \(J=\mathbf1\mathbf1^\top\) when denoting a matrix. The game and its centered matrix are
\[
 M=I+qA,\qquad N=M-J,\qquad
 v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j.                    \tag{1.1}
\]
Indeed the compact convex hull of the columns of \(M\) is disjoint from the open orthant strictly above the first optimum in every coordinate. A separating normal pointing toward that orthant is nonnegative by unboundedness and normalizes to a probability giving the upper bound. Pairing gives the other inequality. Compactness gives attainment. The argument also works for rectangular finite games.

Weighted CH is \(v_q(D)\le1\) for every free graph. A passing dual is a probability \(p\) with \(M^\top p\le\mathbf1\). Uniform input gives the ordinary conclusion \(q\delta^+\le n-1\). Failure is equivalent to \(Nx>0\) for some \(x\ge0\). At \(q=2\) orientation gives \(x^\top Mx\le x(V)^2\) by summing over unordered pairs, already excluding failure. A **positive tight pair** consists of strictly positive probabilities \(w,p\) with \(Mw=M^\top p=\mathbf1\). We call it discrepant if \(w\ne p\). Pairing with either positive law forces every constraint of any optimum on the other side to bind. All principal submatrices of \(M\) are invertible, being identity modulo \(q\). Both inverse images of ones, for the matrix or its transpose, have no zero coordinate, since each adjugate numerator and the determinant are one modulo \(q\). Thus the two optimal laws at a positive tight pair are unique, and \(n\equiv1\pmod q\) by summing one of them. Rational congruences use denominators coprime to the modulus.

A **minimum** is a free failure minimizing first the number of vertices at this cutoff, then the number of arcs. Statements about graphs at or below the least failure order use only that every smaller free graph passes. A graph is **strong** if every vertex reaches every other. A **module** has identical incidence to each outsider in both directions at all its members. A graph is **prime** if it has no proper nonsingleton module. Nonnormal means \(AA^\top\ne A^\top A\). The two open antichain conditions forbid inclusions of exit sets and inclusions of entrance sets between distinct vertices, including equality. A missing nonloop arc is legal if inserting it preserves freeness. Saturation means there are no legal additions.

**Lemma 1.1 (inverse and reversal).** In any failure at the least failure order, \(T=N^{-1}\) exists, is nonnegative and has strictly positive off-diagonal entries. If \(n\equiv1\pmod q\), all entries are positive. Both orientations admit strictly positive probability laws with a common constant score above one. Reversal preserves minimality and the graph is strong. At a minimum, every arc \(a\to b\) satisfies \(qT_{ba}\ge1\). In either case
\[
 qTz^+=\mathbf1+r^+T\mathbf1,\qquad
 qT^\top z^-=\mathbf1+r^-T^\top\mathbf1.                         \tag{1.2}
\]

**Proof.** A strict witness has full support, since restriction to its support would still be strict there. If \(Ny\ge0\) with some coordinate of \(y\) negative, add a positive multiple of \(y\) to a strict witness up to the first zero, a contradiction. Applying this to both signs of a null vector proves invertibility, and applying it to the inverse columns proves nonnegativity. Cofactors give
\[
                \operatorname{adj} N\equiv (1-n)I+J\pmod q.
\]
Indeed \(N\equiv I-J\), whose adjugate is the displayed matrix by its actions on constants and their orthogonal complement, or by direct cofactors. The off-diagonal numerators are nonzero, as are the diagonal ones when \(n\equiv1\pmod q\). There is no one-vertex failure. Thus \(X=T\mathbf1\) and \(Y=T^\top\mathbf1\) are positive and have the same total \(L>0\). The probabilities \(X/L,Y/L\) have constant score \(1+1/L\) for \(M,M^\top\), respectively. Reversal preserves order, arc count and freeness, proving the claim about minimality. Any proper terminal strong component would inherit a strict witness by restriction, proving strength.

If \(qT_{ba}<1\) then deleting \(a\to b\) gives centered inverse
\[
                    T+\frac{qT_{:a}T_{b:}}{1-qT_{ba}},
\]
as verified by multiplication. It is nonnegative and gives a strict witness upon application to ones, contradicting arc minimality. Finally \(N\mathbf1=qz^+-r^+\mathbf1\), and similarly in reverse, proving (1.2). \(\square\)

**Lemma 1.2 (one direction suffices).** In a positive tight graph at or below the least failure order, every proper nonsingleton \(S\) for which \(O_x\setminus S\) is independent of \(x\in S\) is a module. The same holds for common external entrances. Thus a prime graph in this range admits neither kind of set. In a failure at the least failure order neither kind can occur even without assuming primality.

**Proof.** Use a positive probability \(w\) with constant score \(c\ge1\), supplied in the failure case by Lemma 1.1. Suppose all external exits are the same set \(B\). The normalized restriction of \(w\) to \(S\) has constant internal score
\[
                    c_S=\frac{c-qw(B)}{w(S)}\le1
\]
by the smaller-order bound. Contract \(S\) to one point, retaining any exterior incidence that occurs at least once and dropping internal arcs. The quotient is free. A simple cycle through the point lifts at the member receiving its entering arc, since that same member has the prescribed exit. Aggregate \(w\) at the point. Its new score there is \(c+w(S)(1-c_S)\), and every exterior score is at least \(c\), strictly larger if the row hits some but not all of \(S\). For \(c>1\) this contradicts smaller order. At \(c=1\), pair the strictly positive aggregated law with any passing dual on the smaller quotient. Every dual constraint must bind, so this dual is positive by the adjugate observation. Hence every quotient score is exactly one. All exterior rows hit either none or all of \(S\), proving modularity. The same argument in reverse handles entrances. \(\square\)

**Proposition 1.3 (regular exchange component).** At a minimum with \(r^+=0\) write \(d=\delta^+\), so \(n=qd+1\). Exactly one row \(i\) has \(d+1\) exits and all other rows have \(d\). Removing any one exit at \(i\) gives a positive tight graph with uniform right law. In the component generated from it by legal single-head exchanges preserving all row sizes, every graph is positive tight, strong and prime, has both open antichains and diameter \(q\), and has a spare legal head. Every replacement of an entire row by a legal \(d\)-set belongs to the same component.

**Proof.** Strength gives \(d\ge1\). The excess \(z^+\) is nonzero since \(N\) is invertible. By (1.2), \(qTz^+=\mathbf1\). Take an excess vertex \(i\) and an exit \(j\). The term \(qT_{ji}z_i^+\) already contributes at least one by the arc bound. Since all entries of \(T\) are positive, \(z^+=e_i\). Thus \(T_{:i}=\mathbf1/q\). For any such \(j\), the positive row \(T_{j:}\) annihilates \(N-qe_i e_j^\top\) on the left. Normalize it to obtain the left equalizer after deletion. The uniform right probability equalizes by regularity.

Any legal addition to a positive tight graph gives a failure. A passing dual would also pass on the old graph and hence be its unique positive left law, which overloads the new column. Thus every smaller positive tight graph is saturated. At the order and arc count in the assertion, adding a spare head to a regular filling produces another minimum. Deleting an old head of that same tail then repeats the preceding argument. The deleted head is now spare. For a blanked tail \(i\), its legal heads are exactly
\[
        P_i=\{j\ne i:\operatorname{dist}(j,i)\ge q\},            \tag{1.3}
\]
including infinite distances. Paths stopping on first hitting \(i\) do not use its row. Every subset is legal simultaneously, since a simple cycle uses the row at most once. This proves the component and full replacement assertions.

For clarity, any unsaturated positive tight graph at the least failure order is strong and prime. A proper terminal component would give a smaller failure after restriction and renormalization of the positive right law. For a proper nonsingleton module, apply the contraction proof of Lemma 1.2 in both directions. The internal scores and quotient scores all equal one, so the conditional and aggregated pairs are positive tight. Both smaller graphs are saturated. A missing arc internal to the module has a short return there. Every other missing arc projects to a missing quotient arc, and a short return lifts by the common incidences, prescribing the module member at an endpoint when necessary. This contradicts unsaturation.

Finally every free enlargement of an unsaturated positive tight graph at this order, including the graph itself, has positive constant-score laws in both directions. Indeed a proper enlargement contains a legal addition, hence is a failure at that order. An inclusion \(O_x\subseteq O_y\) for \(x\ne y\) makes \(y\to x\) legal if absent, since a short return from \(x\) to \(y\) would close on replacing its first tail by \(y\). With this arc present, row \(y\) strictly outscores row \(x\) on every positive input, a contradiction. Reversal handles the other antichain. For distinct \(x,y\) with \(x\not\to y\), if every exit of \(x\) had distance at least \(q\) to \(y\), one could add all missing arcs from \(y\) to those exits simultaneously, contradicting the exit antichain in the enlargement. This gives a path from \(x\) to \(y\) of length at most \(q\). Freeness requires the return at every arc to take at least \(q\) steps, proving the diameter assertion. \(\square\)

## 2. A degree-four exclusion before the signed test

**Theorem 2.1.** Let \(Q\ge3\). In a graph free at cutoff \(Q\) of minimum outdegree at least four, write \(B_k(v)\) for the set reached by walks of lengths \(1,\ldots,k\), excluding the initial vertex. Then
\[
             |B_k(v)|\ge4k\qquad (1\le k\le Q-1)                 \tag{2.1}
\]
whenever \(Q\ge4\) or the order is at most \(13\). Consequently at **every** cutoff \(q\ge3\), minimum outdegree at least four and order at most \(4q+1\) force order exactly \(4q+1\) and both degrees identically four. There is no out-regular filling of a blank row with a spare head at \(d=4\), even without minimality, antichains or extremality.

The proof develops the contraction of [DATG 22, Lemma 2.4](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md) and the use of the ball two horizons back in [DATG 101, (18)](../astra_datg101_unweighted_pbk_ssg_maxtaustar_strike14_allq/report.md). The extra step of girth lets us count second predecessors among the missed vertices and pay for **two** contractions. The last radius \(Q\) is outside (2.1).

**Proof.** Trim to four exits per row, which can only shrink balls. Work by induction on the horizon \(k\), over all allowed cutoffs and orders simultaneously. The first horizon is immediate.

**The two-step estimate.** An acyclic first layer has a sink sending to four new points. If it has a cycle this must be a chordless cycle on all four, since loops, digons and triangles are forbidden. This alternative requires \(Q<4\), so the order bound in the theorem applies. We give the counting argument for this structural exception.

At every root the second layer has at least three points. Thus every indegree is at most \(13-1-7=5\), since predecessors avoid the positive two-ball. If a root has a two-ball of size seven, its four successors \(A_1\) form the cycle just described and all hit the same three points \(B\). Put \(C=V\setminus(A_1\cup B)\), of size at most six. Each \(b\in B\) receives four arcs from \(A_1\). If any receives a fifth, its own two-ball has size exactly seven, so its four exits form a cycle and all hit a common exterior triple. If these four exits miss \(B\), they lie in \(C\) by orientation. Their common triple misses \(A_1\) by triangle exclusion through \(b\), and misses \(B\) by the indegree cap since each point of \(B\) already has four predecessors in \(A_1\). Only two other points of \(C\) are available. Hence every such \(b\) hits another point of \(B\), itself now of indegree five. This would give a cycle on at most three points. Thus all entrances of \(B\) are from \(A_1\). A vertex of \(B\) sends to four points of \(C\), none of which can hit \(A_1\) by triangle exclusion, or \(B\) by its entrance description. This needs sixteen arcs in \(C\), exceeding \(\binom62=15\).

**The three-step estimate.** Write \(L=B_1(v)\), \(X_j=B_j(v)\), \(|X_2|=8+t\). At a failure \(0\le t\le3\). Inside \(X_2\) the degree floor is \(1+t\), and the four first vertices retain degree four. For \(t\ge1\) some indegree is at least three. A degree floor two gives six positive endpoints in three steps. Indeed for floor two induct on the radius \(j\) through the cutoff. In a deficient ball the two first neighbors each reach all other points of the ball within \(j-1\) steps by induction. A path from one to the other supplies a predecessor of the latter within the original positive \((j-1)\)-ball. It too is reachable from the latter within \(j-1\) steps, closing a forbidden walk. This proves the bound. With floor three at cutoff at least four, a positive three-ball has at least eight points. After trimming to three exits, a first-layer sink gives six points through two steps. If there were at most seven through three, the two-ball would retain degree at least two and have an indegree at least three by counting the first rows. Such a vertex, its three predecessors and four positive two-step endpoints need at least eight points. Now apply these bounds inside \(X_2\). Since \(Q\ge4\), a positive three-ball misses all predecessors. At \(t=1\) we need \(1+3+6>9\) points and at \(t\ge2\) we need \(1+3+8>11\).

If \(t=0\), each of \(L\) and \(X_2\setminus L\) is acyclic and every sink of \(L\) hits the whole second layer. A sink of the second layer must hit \(L\) by the internal floor. The head of any such back arc must have distance at least \(Q-1\) inside \(L\) to its nearest sink, or a return through that sink is too short. Thus the four points form a path without a skip, and the only possible head is its first vertex \(a\). This vertex hits at least three of the four second-layer points. Following that layer to a sink gives a return to \(a\). A shortest such return uses at most two second-layer points, since only one is outside \(O_a\). This is forbidden.

**The two deletions.** Suppose \(k\ge4\) is a first failing horizon. Set \(F=X_{k-1}\), \(Z=X_k\setminus F\), \(L=X_1\). No vertex of \(F\) sends to the root. If \(Z\) were empty, an indegree of at least four in \(F\) and the inductive \((k-1)\)-ball there would need \(4k+1\) points. For every \(a\in L\), its positive \((k-1)\)-ball lies in \(X_k\setminus\{a\}\). Thus
\[
   |X_k\setminus(\{a\}\cup B_{k-1}(a))|\le(4k-1)-1-4(k-1)=2.     \tag{2.2}
\]
These misses include **all** first and second predecessors in \(F\), since \((k-1)+2\le Q\). Any path counted from \(a\) stays in \(F\) before its last step.

Peel points of \(L\) having no predecessor in the remaining \(F\), and denote the peeled set by \(U\). No remaining point can enter \(U\). Each surviving first point misses \(U\), and the last point removed misses all earlier ones. Hence not all four peel. A source \(a\) in the acyclic \(L\setminus U\) has a predecessor \(x\) in \(F\setminus U\) outside \(L\). This gives \(|U|\le1\). If \(|U|=1\), \(x\) is the only remaining predecessor of \(a\), and \(x\) itself has no remaining predecessor by (2.2) and orientation. Any other surviving first point then misses \(U,x,a\), impossible. Thus \(U=\varnothing\). All of \(F\) has positive internal indegree, since higher layers already have predecessors along shortest paths.

For each \(a\in L\), two distinct predecessors in \(F\) would have to receive all their own internal entrances from one another, by (2.2) and orientation. This is impossible. Thus \(a\) has a unique predecessor \(x_a\) in \(F\), itself with a unique predecessor \(t_a\) there. For a source of \(L\), \(x_a\notin L\).

* If some source has \(t_a\notin L\), erase \(t_a,x_a\), redirecting every remaining arc of \(F\) entering \(t_a\) to \(a\). No remaining arc entered \(x_a\) or \(a\). A loop would have required a triangle.
* Otherwise every source has \(t_a\in L\). Two sources must have different \(x_a\). Indeed if all had the same predecessor, they would have the same \(t\in L\). Some source reaches \(t\) inside \(L\) in at most three steps, giving a closed walk of length at most five via the two final arcs, whereas \(Q\ge k+1\ge5\). Choose two sources with distinct \(x_a\), erase these two predecessors and redirect each entrance from \(F\) into the corresponding source. There are no collisions by uniqueness and no loops by orientation.

In both constructions discard the original root, keep the remaining vertices of \(X_k\), and give each vertex of \(Z\) exactly the four exits \(L\). The resulting graph has outdegree four and is free at cutoff \(k-1\). Indeed every nonreset arc increases original layer number by at most one. A cycle through \(Z\) needs at least \(k\) steps. A simple cycle avoiding \(Z\) expands to an original closed walk at a cost of at most two steps, since the redirected arcs enter one prescribed target in the first construction or two distinct targets in the second.

Its order is at most \(4k-3\). The induction hypothesis for radius \(k-2\) applies, since the new cutoff is \(k-1\), and if this cutoff is below four the new order is at most thirteen. Every indegree is therefore at most
\[
                         4k-3-1-4(k-2)=4.                        \tag{2.3}
\]
All are four by counting, and each positive \((k-2)\)-ball exhausts all points except its root and its predecessors. Distinct points of \(Z\) are nonadjacent and cannot reach one another that quickly by the layer labels. Thus \(|Z|=1\). An untargeted member of \(L\) has at most one old predecessor and one reset predecessor, a contradiction. This finishes the induction.

Finally apply (2.1) at radius \(q-1\) to the original graph. Each indegree is at most \(n-1-4(q-1)\le4\), proving the order and degree statements by counting. Installing a spare head on top of a regular filling violates the degree statement. \(\square\)

**Corollary 2.2.** The counting boundary of a minimum requires \(d\ge5\) in either orientation. Also a free positive tight graph at \(4q+1\) with a uniform law on either side is regular on both sides with both laws uniform.

**Proof.** For \(d=1\) a walk gives \(q-1\) endpoints. For \(d=2\) use the growth proof above. For clarity we include the degree-three argument. The two-step bound is six by the first-layer sink. The three-step bound is nine at cutoff at least three. Indeed if the positive two-ball has \(6+t\) points and the three-ball at most eight, its internal floor is \(1+t\). At \(t=1,2\) some indegree is at least three, and the two-step bounds four and six respectively give contradictions. At \(t=0\) the same two-layer sink argument above with three points per layer gives a path with no skip and a short return.

At a first failing horizon \(k>3\) for degree three, use \(F,Z,L\) as above. Each first vertex misses at most one other point of \(X_k\), including its predecessors in \(F\). The peeling argument through the choice of a surviving source shows no point peels and the source has a unique predecessor outside \(L\). Again \(Z\ne\varnothing\) by the indegree and ball count. Delete this predecessor, redirect into the source, and reset \(Z\) to \(L\). Expansion costs at most one, so even at original cutoff \(k\) the resulting graph is free at \(k-1\). Its order at most \(3k-2\) and radius \(k-2\) force indegrees exactly three and \(|Z|=1\) as in (2.3). The other first vertices have at most two predecessors, impossible. Thus all these degrees give \(|B_{q-1}|\ge d(q-1)\), excluding the extra arc of Proposition 1.3. A minimum is strong, hence has positive degree floor. For the last claim a uniform law forces degree four on the corresponding side by its equation. Use Theorem 2.1 and uniqueness. \(\square\)

## 3. The signed question and extremal rows

Fix \(q\ge3,\ n=qd+1\) and a free graph \(R\) of outdegree \(d\). Put \(h_y=|I_y|\), \(H=\max h\), \(P_i=\{y\ne i:\operatorname{dist}(y,i)\ge q\}\) and \(F_y=\{i:y\in P_i\setminus O_i\}\). Infinite distances count. A row is flexible if \(|P_i|>d\).

### 3.1. The integer thresholds

Let \(i\) be flexible. For disjoint \(X,Y\subset V\setminus\{i\}\), put \(f=\mathbf1_X-\mathbf1_Y\) and require \(X\cup Y\ne\varnothing\). P93 (10.1) is exactly
\[
 N' f\ge0\quad\text{for some filling }O_i'=J_i\in\binom{P_i}d.     \tag{3.1}
\]
Indeed the largest attainable row sum of \(f\) on its heads is
\(\min(d,|P_i\cap X|)-\max(0,d-|P_i|+|P_i\cap Y|)\)
by taking positives first and negatives last. A positive tight filling cannot allow (3.1). Pairing with its positive dual forces equality, and \(M'\mathbf1=n\mathbf1\) and invertibility force \(f\) constant, impossible since \(f_i=0\).

For comparison set \(U=V\setminus\{i\}\), \(B=N'[U,U]\). This is independent of the filling and invertible by \(\det B\equiv1-|U|\equiv1\bmod q\). Put \(p=(M')^{-\top}\mathbf1\). Then \(p(V)=1\), no coordinate vanishes, and
\[
       (p_U/p_i)^\top Bf_U=f(V)-q f(J_i) \quad(f_i=0).            \tag{3.2}
\]
This is the centered column equation. Thus positivity of \(p\) is equivalent to strict positivity of the right side for every nonzero real direction with \(Bf_U\ge0\), by testing the inverse images of the unit vectors. Positivity of all ratios suffices because the sum is one. This derives the P93 Theorem 2.1 alternative. For all fillings at once, maximize \(f(J_i)\) by sorting.

For a fixed filling write \(f(V)=qa+r\), \(0\le r<q\), and \(g_x=|O'_x\cap X|-|O'_x\cap Y|\). Taking ceilings in (3.1) gives

| Residue | Required lower bound for \(g_x\) |
|---|---|
| \(0\) | \(a+[x\in Y]\) |
| \(1\) | \(a+1-[x\in X]\) |
| \(2,\ldots,q-1\) | \(a+1\) |

At total \(-qt-1\), \(t\ge0\), the diagonal costs disappear exactly. This permits selecting part of a low-degree class.

**Theorem 3.1 (packing against high columns).** Choose \(X\subseteq U\), a pool \(L\subseteq U\setminus X\), and \(t\ge0\) integral. Define
\[
 c_x=t+|O_x\cap X|\quad(x\ne i),\qquad
 c_i=t+|P_i|-d+\min(d,|P_i\cap X|).                              \tag{3.3}
\]
Use for each \(y\in L\) the set \(D_y=I_y\setminus\{i\}\) with \(i\) adjoined exactly when \(y\in P_i\). Select as many sets as possible subject to at most \(c_x\) selections through \(x\), each label used once at most. If this maximum is at least \(|X|+qt+1\), (3.1) holds. For the specified \(X,L\) and total \(-qt-1\) this is also necessary.

**Proof.** Keep exactly \(|X|+qt+1\) selected labels as \(Y\). Away from \(i\) the required bound is \(g_x\ge-t\), exactly the capacity inequality. At \(i\) the sorted maximum is at least \(-t\) exactly when \(|P_i\cap Y|\le c_i\). This proves both directions. \(\square\)

**Corollary 3.2 (a cut and a return-shell exclusion).** Discard any set meeting a point of zero capacity. If all remaining sets have size two and form a bipartite multigraph on parts \(B_1,B_2\), the maximum is
\[
 \min_{U_1\subseteq B_1,\,U_2\subseteq B_2}
       c(U_1)+c(U_2)+e(B_1\setminus U_1,B_2\setminus U_2).        \tag{3.4}
\]
In a \(\Phi\)-maximizing state of the minimum component, take any two maximum columns \(a,b\ne i\). From the shell \(\{x:\operatorname{dist}(a,x)=q\}\) remove the corresponding shell of \(b\), and conversely, obtaining \(B_1,B_2\). Take **all** indegree-two columns other than \(i,a,b\) with one predecessor in each shore, excluding columns in \(P_i\setminus O_i\). Their predecessor pairs are covered by at most **two tails**. The conclusion holds for any two columns with \(F_a=F_b=\varnothing\) in any state of that component.

**Proof.** The network has arcs from a source to \(B_1\) with capacities \(c\), one unit arc per label across the parts, and arcs from \(B_2\) to a sink with capacities \(c\). An integral flow selects labels and conversely. Augment along residual paths by the minimum residual capacity. Integer increments and bounded value give termination. At that point the source-reachable side has saturated forward cut arcs and zero reverse flow, proving equality with the minimum cut. Putting \(U_1\) on the sink side and \(U_2\) on the source side gives (3.4).

For the second assertion the two full shells are exactly \(I_a,I_b\) by freeness, diameter and absence of missing entrances (proved below for maximum columns). Set \(X=\{a,b\},t=0\). With the specified exclusions \(D_y=I_y\). Every endpoint has capacity at least one, including \(i\) if present. A matching of size three therefore solves (3.1), impossible by Proposition 1.3. Apply (3.4) with unit vertex capacities. Each uncovered edge in a minimizing cut can be covered by adding one endpoint, proving the claim. \(\square\)

For any pool of this bipartite form the minimum component requires (3.4) to be at most \(|X|+qt\). Without the minimum hypothesis three disjoint crossing pairs already give an explicit witness for the two-column version. With one positive column and the actual filling, compensating even a single negative column row by row would violate the incoming antichain.

### 3.2. Simultaneous changes and loss of short returns

Use the connected component under single legal exchanges. In a nonsingleton component every state has a flexible row, by connectivity. Write \(\Phi=\sum h_y^2\).

**Theorem 3.3.** At a maximum of \(\Phi\), consider any list of replacements of old heads \(j_x\) by spare heads \(y_x\) at distinct tails. Draw an auxiliary arrow from change \(x\) to change \(v\), for \(x\ne v\), when \(\operatorname{dist}_R(y_x,v)\le q-2\). If this digraph is acyclic, then, with \(b_j\) the removal counts and \(a_j\) the addition counts,
\[
          2\sum_x(h_{j_x}-h_{y_x})\ \ge\ \sum_j(a_j-b_j)^2.       \tag{3.5}
\]
The same holds whenever the simultaneous additions alone are safe. Equality forces the whole new state to have all the extremal constraints again.

**Proof.** A shortest forbidden cycle in the supergraph would use at least two new arcs, and consecutive new arcs around it would give an auxiliary cycle. Thus every intermediate exchange is legal in any order. Expand \(\|h+a-b\|_2^2\) and apply maximality. Equality keeps the maximum. \(\square\)

For one head \(y\), all additions are safe together since a simple cycle enters \(y\) only once. At \(f\) tails (3.5) gives \(f^2+\sum b_j^2\ge f(f+1)\) on the right, recovering P93 (3.9). A single exchange forces \(h_{j_x}\ge h_y+1\), so rows select the unique top \(d\) heads, all maximum columns have \(F_y=\varnothing\), and \(|F_y|\le2(H-h_y)-1\) when nonempty. For several heads, summing the one-head inequalities need not give the right square in (3.5). In particular repeated donations from a single column to different heads contribute the square of their total. The next result also handles new legal options created by deletions.

**Theorem 3.4 (a bound after paying for an exchange).** From a \(\Phi\)-maximum, make any legal sequence ending at \(R'\) with indegrees \(h'\) and loss \(2c=\Phi(R)-\Phi(R')\). At a head \(z\), for any integer \(s\), count the missing legal tails of \(R'\) at which some installed exit has indegree at most \(h'_z+s\). Their number \(m\) satisfies
\[
                         m(m+1-2s)\le2c.                          \tag{3.6}
\]
If they can all donate the same head of degree at most \(h'_z+s\), then \(m(m-s)\le c\).

In particular blank row \(x\), choose a replacement \(j\mapsto y\) there and put \(c=h_j-h_y-1\). For a column \(z\) and a different tail \(v\ne z,x\) missing \(z\), let \(D_0\) be the blank graph and \(J_x=(O_x\setminus\{j\})\cup\{y\}\). If
\[
     \operatorname{dist}_{D_0}(z,v)>q-1,\qquad
     \operatorname{dist}_{D_0}(z,x)+1+\min_{u\in J_x}\operatorname{dist}_{D_0}(u,v)>q-1,
                                                                    \tag{3.7}
\]
then **every** exit of \(v\) has new degree at least \(h'_z+1-c\). The number of tails satisfying (3.7) with a donor of degree at most \(h'_z\) is at most the largest \(m\) with \(m(m+1)\le2c\). Thus cheap exchanges protect entire families of short returns even when the designated column itself was not maximized.

**Proof.** Add all \(m\) arcs at \(z\) and pay with the indicated exits. The gain from \(R'\) is at least \(m^2+m-2ms\), or \(2m^2-2ms\) with a common donor. It cannot exceed \(2c\). For one exchange the loss follows by expansion. A shortest path in the new graph either avoids the changed row or uses it once. In the latter case split at the chosen exit of that row. The second expression in (3.7) is a lower bound on its length. Under these conditions there is no return of length at most \(q-1\), so the one-tail gain bound and (3.6) apply. \(\square\)

**Corollary 3.5 (neutral exchanges).** Suppose \(x\ne v\) both point to \(j\) and have spare heads \(y,z\), respectively, with \(h_y=h_z=h_j-1\). Then \(y\ne z\) and
\[
                  \operatorname{dist}(y,v)+\operatorname{dist}(z,x)
                              \le q-2 .                          \tag{3.8}
\]
For any fixed \(j\), choose one such option at each eligible tail. These options have distinct heads and there are at most \(h_j\) of them. Every pair must have the returns in (3.8).

**Proof.** A single exchange has zero loss. If the additions together were safe, the second could now drop a column whose degree has fallen by one in favor of a column of at least that degree, violating maximality. Equal new heads are always safe together. Otherwise a shortest forbidden cycle in the union must use both additions, giving (3.8) by cutting out the two arcs. The eligible tails are in \(I_j\). \(\square\)

**Theorem 3.6 (lexicographic alternative).** In each nonsingleton component choose a state maximizing the nonincreasing list of indegrees lexicographically. At every \(y\) order the numbers \(\min_{j\in O_x}h_j\) for \(x\in F_y\) increasingly as \(a_1,\ldots,a_f\). Then
\[
       a_k\ge h_y+k\quad(1\le k\le f),\qquad
       |F_y|\le H-h_y,\qquad
       \sum_i(|P_i|-d)\le n(H-d).                               \tag{3.9}
\]
If a missing-head tail has a donor of degree \(h_y+1\), changing to \(y\) preserves this extremal property. Any sequence of such changes preserves the full histogram. In particular the pairwise return conclusion of Corollary 3.5 holds there too.

**Proof.** Move the first \(k\) tails to \(y\), each paying a minimum-degree exit. The moves are compatible since they enter the same column. If \(h_y+k>a_k\), the new column is above every changed old degree. The list strictly increases, impossible. This gives the first two bounds. Double counting missing incidences proves the third. A gap-one change merely interchanges two degrees. The proof of (3.8) then applies, since a transfer from a weakly smaller donor to a weakly larger recipient strictly increases the sorted list. \(\square\)

This extremization is separate from \(\Phi\)-maximization. In particular it is legitimate for the entire minimum component by Proposition 1.3. The bound on the number of missing entrances at a single column improves the quadratic estimate there, while (3.6) uses the numerical loss at a quadratic maximum.

### 3.3. Further exclusions from growth and signed sets

At a minimum, the following conditions hold for every filling in its component. The three-valued test is also useful with \(X=\varnothing\), but the next structural restriction exploits the *two-step* slack in §2. For a flexible \(i\) install all its heads, giving \(G\). Take a vertex \(y\) and consecutive forward balls \(W=\{y\}\cup B_{k-1}(y)\), \(W'=\{y\}\cup B_k(y)\) in \(G\), \(2\le k\le q-1\). Write \(b=|W'\setminus W|\). Then
\[
 \begin{split}
   b\le d-4&\ \Longrightarrow\ |W|\ge4q+2,\\
   b\le d-3&\ \Longrightarrow\ |W|\ge3q+2.                     \tag{3.10}
 \end{split}
\]
Indeed every regular filling restricts to degree floor \(d-b\) there. By §2 equality at \(4q+1\) or \(3q+1\) for the respective floor forces exact regularity, so all its vertices hit all boundary points. This contradicts Lemma 1.2 and Proposition 1.3. The same applies to arbitrary proper sets of at least two vertices with external boundary of size \(b\). In fact for any floor \(d-b\ge1\), the minimum-order argument in P93 gives \(|W|\ge q(d-b)+2\). Uniform input excludes smaller size than \(q(d-b)+1\). At equality pairing with a smaller-order dual forces that dual positive and all degrees exact, giving the same contradiction. The new unconditional part, independent of minimum order, is that even without any positive equalizers the first line still holds with \(4q+1\) in place of \(4q+2\), and at that endpoint all exits into the boundary are compulsory.


### 3.4. The first nonconstant indegree profile

**Theorem 3.7.** Write \(D_2(R)=\Phi(R)-nd^2=\sum_y(h_y-d)^2\). Suppose \(d\ge2\), and a nonsingleton component has maximum \(D_2=2\). Its graph of regular states and exchanges is exactly one of the following.

* A clique of size \(d+1\), with no balanced state.
* Cliques of size \(d+1\) meeting just at their common, unique balanced state. Each clique corresponds to one flexible row there. For two distinct such rows the spare arcs cannot be installed simultaneously. Their heads and opposite tails satisfy (3.8).

Here balanced means all indegrees \(d\). Every unbalanced state has **one** spare incidence. If its row is \(x\), let \(G\) install all \(d+1\) options there. Then \(G\) is saturated. For every missing nonloop arc of \(G\) with tail different from \(x\), the short returns in \(G\) have the following property. Any exit of \(x\) common to all short returns must be the one whose omission gives a balanced filling. Thus if no balanced filling exists, either some short return avoids the row or there are returns using two different exits.

**Proof.** The integer deviations sum to zero, so the only other profile is one column each of degrees \(d-1,d+1\). Every unbalanced state is a quadratic maximum. Its spare heads have to be below every donor degree. Since \(d\ge2\) and there is only one high column, the only possible spare is the unique low column. At each eligible tail there is a donor of degree at most \(d\). Apply (3.6) with \(c=0,s=1\) to obtain at most one such tail. Connectivity supplies it. The \(d+1\) choices of the omitted head form a clique. At most one can give balance since the other rows are fixed. Every unbalanced member has no neighbors outside this clique. At a balanced state each exchange gives an unbalanced state, so the same reasoning recovers the entire clique for each flexible row. Connectivity now gives the description and uniqueness. Two simultaneous safe additions in distinct rows there would leave the second addition available on moving along the first clique, impossible by the single spare. The same cycle argument as in (3.8) applies. In particular the spare heads at the balanced state must all be distinct.

The supergraph \(G\) of an unbalanced state has used its only spare. No other absent arc can have become legal by addition. For any omission still giving an unbalanced state, any missing arc at another tail remains illegal, since its unique spare is the omitted arc. Thus a short return avoiding that exit exists. This gives the asserted precise restriction. \(\square\)

More generally at a quadratic maximum with \(h\in\{d-1,d,d+1\}\) and \(b<d\) high columns there are also \(b\) low columns. All spares must be low and each low column is spare at most once, by the identical donor argument. Thus more than \(b\) spare incidences exclude this profile. These conclusions use only the component and the integer mean. They leave open whether any of the listed components can exist at the counting boundary.

## 4. Simultaneous critical deletions and a four-column lift

Assume throughout §§4–5 that \(q\ge3\), that \(D\) is a minimum and that \(T_{ii}=0\) for every \(i\). Put
\[
 u=z^+,\quad v=z^-,\quad S=\operatorname{supp}(u+v),\quad U=V\setminus S,
 \quad K=A-A^\top,\quad H=M^{-1}.
\]
All congruences of vectors are coordinatewise. We use \(ab\) for entrywise products of vectors wherever these occur in vector expansions.

### 4.1. What the deletions share

**Proposition 4.1.** Each deletion is strong, saturated and positive tight. Its left law, extended by zero, is \(p^i=T_{i:}^\top/X_i\), where \(X=T\mathbf1\). The right law is \(T_{:i}/Y_i\), where \(Y=T^\top\mathbf1\). At least \(n-1\) deletions have different left and right laws, all \(n\) for even \(q\). Each discrepant deletion has a strong prime nonnormal discrepant positive tight factor. In both orientations,
\[
 \delta^+\ge3,\qquad r^+\ge0,\qquad
 q(p^i)^\top u=r^++1/X_i,\qquad E^+\ge r^++\max u+1.           \tag{4.1}
\]
For any distinct \(x,y\) one has \(|O_x\setminus O_y|\ge2\) unless \(y\in O_x\), and the reversed assertion holds.

**Proof.** Multiplication by \(N\) gives the equalities on the deletion and strict overload \(1/X_i\) above one in the omitted column. Lemma 1.1 gives positivity. Strength follows by restriction to a proper terminal component if one exists, and saturation follows by the addition argument of Proposition 1.3. The antichain argument there applies to each deletion by saturation. Deleting the sole difference if it is a third vertex proves the last assertion. The original order is at least \(q+1\) by strength. No degree can be one since removing the only neighbor leaves an equation demanding all the mass at one point. If \(O_a=\{b,c\}\), deleting \(b\) makes \(c\) private to \(a\) by the antichain. Hence \(b\to c\) since indegrees are at least two. Interchanging \(b,c\) gives a digon. Apply reversal throughout. The diagonal of \(NT=I\) and the arc bound give \(Y_i\ge d_i^+-1\). A negative \(r^+\) in (1.2) would give \(X_i\le1\) for all \(i\), contradicting equal totals of \(X,Y\). The weighted identity in (4.1) is (1.2) divided by \(X_i\). Every positive deletion atom is strictly below \(1/q\) since it contributes at an exit surviving the deletion alongside a positive diagonal atom. Apply (4.1) at a largest \(u_i\) to obtain the integer bound. In particular each of \(u,v\) has support of size at least two.

For the arithmetic put \(x=H\mathbf1,\ y=H^\top\mathbf1,\ W=\mathbf1^\top x\). Since \(N\) is invertible, \(W\ne1\), and multiplication gives \(T=H+xy^\top/(1-W)\). Truncating \(H=\sum_{j=0}^{q}(-qA)^j\pmod{q^{q+1}}\) and using freeness on the diagonal yields
\[
 x_i y_i=(W-1)H_{ii}\equiv W-1\pmod{q^{q+1}}.                  \tag{4.2}
\]
Let \(e\) be the arc count and \(P=(d^+)^\top d^-\). Reduction modulo \(q\) gives \(n=qt+2\), and (4.1) gives \(t\ge\max\delta^\pm\). The next two consequences are
\[
 d_i^++d_i^-\equiv e-t\pmod q,\qquad q\mid2t,\qquad
 P\equiv 2t/q+t(t-e)\pmod q.                                    \tag{4.3}
\]
Indeed compare (4.2) modulo \(q^2\), sum over the vertices, then use
\(q^2P\equiv\sum_i(x_i-1)(y_i-1)\equiv(n-2)W\pmod{q^3}\).
If \(4\mid q\), then \(t\) is even and \(P\equiv\sum_i d_i^+(e-d_i^+)\equiv0\pmod2\). Thus \(2t/q\) is even. Consequently \(q\mid t\) unless \(q\equiv2\pmod4\), in which case \((q/2)\mid t\).

If the laws coincide on deleting \(i\), the two inverse expansions for that deletion modulo \(q^2\) give
\(d_j^+-d_j^-\equiv K_{ji}\pmod q\) for every \(j\ne i\). Two such roots would be externally identical since the three incidences are distinct modulo \(q\), contradicting Lemma 1.2. For even \(q\) the left side has constant parity by (4.3). On a shortest cycle through \(i\), the vertex two steps after \(i\) is nonadjacent to it by shortestness and triangle exclusion, whereas the first one is adjacent. This contradicts constant parity. Finally contract a proper nonsingleton module in a deletion, if present. The proof of Lemma 1.2 gives positive tight conditional and quotient pairs. The original laws are products of these, so some factor retains discrepancy. Descent terminates, and each factor is strong by the same terminal-component argument. Normality of such a factor would force equal degrees pointwise by the two Gram diagonals. Then \(K\mathbf1=0\) and \(K\) commutes with \(M^{-1}\), so \(K M^{-1}\mathbf1=0\), forcing equality of the laws. This distinction between the factor and the deletion matters because saturation alone does not justify assuming primality of every deletion. \(\square\)

### 4.2. Four exceptions and a single possible missing direction

The vector
\[
 F=Hu+H^\top v-q(Hu)(H^\top v)
       \quad\text{is constant modulo }q^q.                        \tag{4.4}
\]
Indeed \((1+q\delta^+)x=\mathbf1-qHu\) and similarly for \(y\). Multiply entrywise, use (4.2), subtract the constant term and divide by \(q\).

**Theorem 4.2 (four exceptions).** For \(q\ge8\), \(|S|=4\), the differences of the ordinary rows of \(K[U,S]\) have rational rank at least three. At rank four take \(L\) to be the absolute determinant of four independent differences from a common base row, so \(1\le L\le55\). At rank three let \(w\) be a primitive integral normal, \(K[U,S]w=c\mathbf1\), and put
\[
 B=(\delta^--\delta^+)\mathbf1^\top w-|U|c-\mathbf1^\top K[S,S]w
   =w^\top(u-v)_S.                                                \tag{4.5}
\]
Choose three independent differences from a common base and append \(2w^\top\). Their absolute determinant \(L\) is positive and at most **88**, at most **56** if an ordinary point misses \(S\). Put \(B=0\) at rank four.

For \(p^a\parallel q\) with \(a>\lambda=\operatorname{ord}_p L\), every entry of both excess vectors is divisible by
\[
 p^{\max\{0,\,\min(a(q-1),\operatorname{ord}_p B)-\lambda\}},
 \qquad \operatorname{ord}_p0=+\infty.                            \tag{4.6}
\]
In particular the full bounded-exponent lift holds whenever the moment (4.5) vanishes. At rank three with \(B\ne0\), the common valuation is also at most \(\operatorname{ord}_p B\). The moment is explicit even for unequal minima. The 51 possible rational hyperplanes below concern the necessary incidence conditions only.

**Proof.** Topologically order \(S\) using every path of length one or two between distinct exceptions. A cycle would close in at most eight steps. An ordinary row \(r\) has no \(+1\) before a \(-1\). Each sign absent in some column must be supplied at least three times internally, by the degree floor.

Here is the finite incidence calculation. Let \(\mathcal V\) be all 48 admissible rows, including zero. For a candidate collection \(R\subseteq\mathcal V\), try every subset of the six forward arcs in the order. Write \(J_i^+\) for the internal predecessors of \(i\), \(J_i^-\) for its internal successors. For both signs \(z\in\{1,-1\}\) require
\[
 \begin{aligned}
 |J_i^z|<3&\implies \exists r\in R:\ r_i=z,\\
 j\ne i,\ j\notin J_i^z,\ |J_i^z\setminus J_j^z|<2
 &\implies \exists r\in R:\ r_i=z,\ r_j\ne z .
 \end{aligned}                                                     \tag{4.7}
\]
These are necessary by Proposition 4.1, and persist on enlarging \(R\). The entrance tests at the first and exit tests at the last do not require knowing the internal arcs.

* For each noncollinear triple of admissible rows take \(R\) to be the admissible rows in their affine plane. To test membership, use two independent differences as rows, choose any two pivot columns with nonzero minor, and check both three-column determinants on appending the proposed difference. Only four generating triples pass (4.7), all giving the same set
\[
 (0,-1,0,-1),\ (0,0,-1,-1),\ (1,0,1,0),\ (1,1,0,0).
\]
  Any set of affine dimension at most two is contained in a plane tested this way since \(\mathcal V\) contains zero and the four unit vectors. In this surviving plane every ordinary vertex either enters the first exception or receives from the last. The first has no ordinary exit, hence sends to all three others, including the last. The last has no ordinary entrance, hence receives from all three others. The last must have an exit, necessarily of the second ordinary type (receiving from the last). No vertex of that type sends to the first type, since this would close a walk of length four via the first and last. None can send to an exception by the displayed rows. This contradicts strength.
* For each affinely independent four-element subset take the signed vector of three-column minors of its three differences. Divide by its content \(g\) and normalize its first nonzero sign to obtain \(w\). Set \(c\) equal to the common dot product. Keep the largest \(g\) per \((w,c)\). Intersect each resulting hyperplane with \(\mathcal V\) and apply (4.7). The determinant on appending \(2w^\top\) is \(2g\|w\|^2\) in absolute value, by cofactor expansion. The complete counts are

| Test | Hyperplanes | Maximum \(2g\lVert w\rVert^2\) |
|---|---:|---:|
| Before witnesses | 12,706 | — |
| Passing (4.7) | 51 | 88 |
| Passing with \(c=0\) | 5 | 56 |

This proves the rank and determinant assertions at rank three, with (4.5) following by summing the columns of \(K\) against \(w\). At rank four append a column of ones to the five original rows. Subtraction of the base leaves the same determinant up to sign. Its absolute value is at most \(5^{5/2}<56\) by the product of row norms, obtained for instance by orthogonalizing the rows.

For the lift assume both vectors divisible by \(p^b\), starting at zero exponent. Since \(H-I\) is divisible by \(p^a\), all ordinary entries of (4.4) vanish modulo \(p^{\min(aq,a+b)}\), hence so does \(u+v\) on all coordinates. On ordinary rows divide (4.4) by \(-q\). Modulo \(p^{\min(a(q-1),a+b)}\) only \(Au+A^\top v\) remains, and \(v\) can be replaced by \(-u\). Thus the row differences annihilate \(u_S\) to this precision. At rank three, \(2w^\top u_S\) equals \(B+w^\top(u+v)_S\). The adjugate of the chosen square matrix improves the common exponent to at least
\(\min(a(q-1),a+b,\operatorname{ord}_p B)-\lambda\)
whenever this exceeds \(b\). Iteration gives (4.6), and the upper bound follows directly from (4.5). \(\square\)

An exponent annihilating the entire exterior kernel cannot be deduced from (4.7) alone. With the four internal vertices independent, take all rows with exactly one entry in each of the pairs \(\{1,2\},\{3,4\}\) nonzero, both entries of the same sign, and add the zero row. Repeat rows three times to supply the multiplicities. Both signs distinguish every ordered pair, and the primitive vector \((1,1,-1,-1)\) is killed integrally. This example concerns only the incidence conditions. It explains why a moment term appears in the lift.

### 4.3. Compatibility across different deletions

**Proposition 4.3.** If \(W_0\) is a proper nonsingleton module of \(D-i\), then \(i\) sends into it, receives from it and misses some member in both directions. It contains at least one vertex of each of \(\operatorname{supp}u,\operatorname{supp}v\). More precisely the original outdegrees on \(W_0\) are nonconstant, as are the indegrees. The internal total degrees take exactly two consecutive residues modulo \(q\), and \(|W_0|\ge2q+1\). Two disjoint such modules in one deletion have distance \(q-1\) in both directions there. In particular, if either degree sequence is constant away from \(i\), the deletion is prime.

**Proof.** If either incidence to \(i\) is constant, Lemma 1.2 in the full failure is contradicted. Thus both directions occur. The conditional pair on \(W_0\) is positive tight by Proposition 4.1, hence its order is \(q m+1\) and it is strong. If every member were adjacent to \(i\), a path inside it from an exit of \(i\) to a predecessor of \(i\) would cross the two parts in a single step somewhere, closing a triangle. This proves the nonadjacency assertion. By (4.3), subtracting the common exterior degree in the deletion and the adjacency bit at \(i\) leaves exactly two consecutive residues. A strong graph of order \(q+1\) here must be a spanning cycle with no chord, so \(m\ge2\).

If the original outdegree were constant on \(W_0\), its internal outdegrees would be two consecutive integers, both attained. But the conditional left law takes their mean to the integer \(m\), by summing its equalizations. Strict positivity rules this out. The same argument works in reverse, proving the support assertion. For disjoint modules choose a shortest path in the deletion between them. It has no internal point in either module. By common incidences prescribe its first point to be an exit of \(i\) and its last point to enter \(i\). This gives length at least \(q-1\). In particular no direct arc joins them, in either direction. Saturation gives the reverse inequalities. \(\square\)

**Proposition 4.4 (the common inverse entries).** Any pair of distinct roots satisfies
\[
 X_i p^i_j=Y_j w^j_i,\qquad
 \frac{p^i_j}{w^j_i}\frac{p^k_l}{w^l_k}
   =\frac{p^i_l}{w^l_i}\frac{p^k_j}{w^j_k}                    \tag{4.8}
\]
in the second identity whenever the four denominators are off the diagonal. Here \(w^j\) is the right deletion law. Thus prescribed deletion pairs cannot have arbitrary relative scalings.

There is also a partition test that does not require knowing any of the laws. Call a partition equitable in both directions when the numbers of exits and entrances in each cell are constant within each source cell. For any such partition on \(D-i\), let \(g_i\) be the gcd of the cell sizes and \(b_i\) their number. Write \(W_l^i\) for the total number of length-\(l\) walks there. If \(l\) is the first mismatch with \((n-1)t^l\), then
\[
             l<b_i,\qquad qg_i\mid W_l^i-(n-1)t^l.             \tag{4.9}
\]
In particular \(g_i\) divides \((e-d_i^+-d_i^--(n-1)t)/q\), including when the numerator is zero. Under equal minima and (5.1), every such partition separates the surviving exceptional set from all ordinary points. Hence, **simultaneously at every deletion**,
\[
 g_i\ \mid\ \gcd\left(n-1,\ |S|-[i\in S],\
                (E-t)/q-k(n-2)/q-\ell_i\right),\qquad k=t-\delta .
                                                                    \tag{4.10}
\]

**Proof.** Both sides of the first equation are \(T_{ij}\), and the ratios factor as \(Y_j/X_i\). For the walk assertion write \(B_i\) for the exit count matrix on the cells, \(s\) for their sizes. The difference
\[
      s^\top(I-xB_i)^{-1}\mathbf1-\frac{n-1}{1-tx}
\]
has numerator of degree at most \(b_i\) over the product denominator, and power series with precisely the indicated coefficient differences. It vanishes at \(-q\) by the right deletion law, since the cell space is invariant and the denominators are units modulo \(q\). A first mismatch of order at least \(b_i\) would leave at most one nonzero monomial in the numerator, impossible. Reducing after division by \((-q)^l\) gives divisibility by \(q\). The cell sizes give divisibility by \(g_i\), coprime to \(q\) since \(n-1=qt+1\). This proves the P93 Theorem 6.1 restriction on the shared rows. The first walk count is \(e-d_i^+-d_i^-\). In a deletion the total degree of an ordinary point is at most \(2\delta\), that of a surviving exception at least \(2\delta+q-1\). These sets are unions of cells. Substitute \(e=n\delta+E\) and \(d_i^++d_i^-=2\delta+q\ell_i\) to get (4.10). \(\square\)

## 5. Equal minima and the next two excess bands

**Theorem 5.1.** At simultaneous zero diagonal and equal minima \(\delta\), set \(E=E^+=E^-\), \(k=t-\delta\). Then \(E\ge3q\) except possibly for the following profiles, up to reversal and relabeling. Each row has \(u_i+v_i=q\) at every exception. In particular **\(E\ge3q\) for every \(q\ge4\)**.

| \(q\) | \(E\) | \(u_S\) | \(k\) | Induced arcs on \(S\) | Order parameter \(t\) |
|---:|---:|---|---:|---|---|
| 3 | 6 | \((1,1,2,2)\) | 0 | None | \(12+27j\) |
| 3 | 6 | \((1,1,2,2)\) | 0 | Transitive triple and isolated point | \(30+27j\) |

Here \(j\) is a nonnegative integer. On the triple, the first and last points have equal \(u\), and the middle point has the opposite level. The table gives necessary conditions. No surviving entry is asserted realizable.

### 5.1. Reduction to a small exceptional set

Suppose \(E<3q\). Set \(s_i=u_i+v_i\). By (4.3), \(s_i\equiv E-t\pmod q\). First dispose of \(n\le2E\). Then \(3\le t\le5\), \(3\le q\le10\), \(\min s_i\le1\) since \(2E<2n\). For \(t=3\), necessarily \(\delta=3\) and the degree-three ball bound in Corollary 2.2 gives both maximum degrees at most four. Thus \(0\le s_i\le2<q\) and \(s_i=1\) throughout. The full finite arithmetic is as follows. Loop over these \((q,t)\) satisfying the divisibility after (4.3), and \(\lceil n/2\rceil\le E<3q\). Require \(a=(E-t)\bmod q\le1\), \(q\mid 2E-an\), and for \(t=3\) require \(a=1,\ 2E=n\). Only
\((q,t,E)=(4,4,9),(6,3,10),(10,5,26)\)
remain. All have \(s_i=1\) throughout. For each \(3\le\delta\le t\), substituting \(e=n\delta+E\), \(P=n\delta(\delta+1)\) in the last congruence of (4.3) fails.

Consequently \(n>2E\), some \(s_i=0\), and
\[
 E\equiv t\pmod q,\qquad \ell=(u+v)/q,\quad
 L_0=\sum\ell_i=2E/q,\qquad 2\le |S|\le L_0\le5.                \tag{5.1}
\]
Odd \(L_0\) requires \(q\equiv2\pmod4\). Write \(a=Au,\ b=A^\top v\), and
\[
 \begin{aligned}
 H_i'&=u_i v_i+a_i+b_i-\ell_i,\\
 G_i&=(A^2u)_i+((A^\top)^2v)_i+a_iv_i+b_i u_i,\\
 C_*&=(t-E)/q+\delta k+v^\top u-qv^\top Au .
 \end{aligned}
\]
The exact restrictions through the next digit are
\[
 H_i'-qG_i\equiv C_*\pmod{q^2},\qquad
 2E-q(2\delta E+3v^\top u)+q^2(2\delta^2E+2\delta v^\top u+4v^\top Au)
       +qn C_*\equiv0\pmod{q^3}.                                 \tag{5.2}
\]
Indeed \(F\equiv-qH'+q^2G\pmod{q^3}\). Setting \(g=1+q\delta\), use \(gx=\mathbf1-qHu\) and \(gy=\mathbf1-qH^\top v\) to get
\(g^2(W-1)=g(n-g)-qE+q^2v^\top Hu\).
Thus \(1-qF_i\equiv g^2(W-1)\equiv1+q^2 C_*\pmod{q^4}\) by (4.2). Summing the expansion of \(F\) gives the second congruence, since \(\mathbf1^\top A^2u=\delta^2E+\delta v^\top u+v^\top Au\), with the same total for the reversed term. In particular, for \(C=C_*\bmod q\),
\[
 Ku-u^2-\ell\equiv C\mathbf1,\qquad
 2C\equiv-3\sum u_i^2-L_0\pmod q .                               \tag{5.3}
\]
For the sum use \(\mathbf1^\top Ku=(v-u)^\top u\).

### 5.2. The large-cutoff reduction

For \(L_0\le4,\ q\ge11\), we first show \(C=0\). If \(C\ne0\), every ordinary vertex meets \(S\). For \(s=|S|\le3\), counting incidences gives \(qt+2-s\le6t+qL_0\), impossible since \(t\ge q\) for even \(L_0\) and \(t\ge q/2,\ q\ge14\) otherwise. At \(s=4\), \(L_0=4\), all exceptional \(\ell_i=1\). The coefficients \(u_i\) and \(q\) have common gcd one, by comparing (5.3) on and off \(S\). Let \(N_1\) count ordinary vertices meeting exactly one exception. If \(C\ne-C\) modulo \(q\), each exception can supply only one direction of singleton incidences, so \(N_1\le4t+4q\). If \(C=-C\), eligibility requires \(u_i=q/2\). Three such values force the fourth by the sum, violating the gcd, so \(N_1\le4t+2q\). Thus \(2(qt-2)\le12t+8q\), impossible for \(t\ge q\ge11\).

Order \(S\) by paths of lengths at most two as in §4. For \(s\le3\) and \(C=0\), every coefficient is killed by two modulo \(q\). For two exceptions the first has an ordinary predecessor missing the second by the antichain and order, and the last has the analogous successor. For three, if the first coefficient is nonzero, ordinary predecessors of the first separating it from each other index force both other coefficients to be its negative. The last gives the symmetric assertion. If both end coefficients vanish the middle vanishes by the degree floor. This proves the claim. Now \(\gcd(q,(u_i)_i)\ge q/2\) must divide every \(\ell_i\) by (5.3), impossible.

For four, the active coefficients (nonzero modulo \(q\)) sum to zero. Exactly three would include an active endpoint. Every ordinary predecessor of an active first, or successor of an active last, must see all three since no proper nonempty subsum vanishes. This violates the antichain. Zero or one is impossible by the gcd and sum. For two active coefficients \(a,-a\), an inactive equation gives \(ha=1\) modulo \(q\), \(0<|h|\le2\), and an active one gives \(-fa=1+a^2\), \(|f|\le1\). Thus \(q\mid h^2+fh+1\), an integer between one and seven.

With four active coefficients an ordinary predecessor of the first meets a zero-sum pair or the whole set. At least two different pairs are needed to distinguish the first, forcing two copies each of \(a,q-a\) with \(a\) a unit. Let \(\epsilon\) assign signs \(+1,-1\) respectively. Then \(K[U,S]\epsilon=0\) integrally by the bound four. All entries of \(K[S,S]\epsilon\) agree modulo \(q\), hence are the same integer \(h\), \(|h|\le3\). Absolute value three would require a complete orientation, whose first row against \(\epsilon\) has absolute value one. Summing gives \(4h=(v-u)^\top\epsilon=4(q-2a)\), extending \(\epsilon\) by zero. From \(ha\equiv1+a^2\) we obtain \(q\mid4+3h^2\). Only \(q=16, |h|=2\) remains in this range, but then \(a^2\equiv1\) and \(ha\equiv-2\), impossible.

For \(L_0=5\) it suffices in this subsection to take \(q\ge18\). Nonzero \(C\) would require \(qt-3\le10t+5q\), impossible for \(q\ge22\) using \(t\ge q/2\). In the remaining range \(q\equiv2\pmod4\) forces \(q=18\). Equation (5.3) modulo three gives \(C\ne-C\pmod q\), so \(N_1\le5t+5q\) as before and \(2(qt-3)\le15t+10q\), impossible for \(t\ge9\). Thus \(C=0\). No factor three can divide \(q\) by (5.3). Choose any odd prime \(p\mid q/2\), which exists here and is at least five.

### 5.3. A squarefree calculation covering arbitrarily large odd factors

Order the exceptions by paths of length at most two. Put \(B=K[S,S]\) in this subsection. Over \(\mathbb F_p\), the residue vector \(a=u_S\) must satisfy
\[
 a_i^2=(Ba)_i-\ell_i,\qquad \sum a_i=0,\qquad
              3\mathbf1^\top Ba-10=0 .                            \tag{5.4}
\]
The first two follow from (5.3) and \(E=5q/2\), and substitution in the scalar equation gives the third. We give a finite elimination with no a priori bound on \(p\).

For \(s=2,3,4,5\) use each ordered positive composition of five into \(s\) parts and every upper triangular binary arc choice, skew-completed below the diagonal. This gives respectively \(8,48,256,1024\) patterns. Index the \(2^s\) squarefree monomials by subsets, beginning with one at the empty set. To reduce the product of a monomial indexed by \(J\) and \(a_i\), simply adjoin \(i\) if absent. Otherwise multiply the monomial on \(J\setminus\{i\}\) by \(\sum B_{ij}a_j-\ell_i\), reducing recursively. The recursion decreases subset size and each reduction preserves evaluation at any solution.

For each \(w=0,1,-1,2,3\) take the square integer matrix whose rows are the reduced products of all squarefree monomials with
\(\sum a_i+w(3\mathbf1^\top Ba-10)\).
A solution would give a common null vector of evaluations with empty entry one. Thus \(p\) divides every determinant. Take the gcd of their absolute values, stripping factors two and three, stopping early at one. The gcd is always positive. For every remaining prime divisor, row-reduce the stacked matrices over that field. The table counts the resulting pattern-prime pairs by nullity.

| \(p\) | 0 | 1 | 2 |
|---:|---:|---:|---:|
| 5 | 0 | 167 | 142 |
| 7 | 1 | 53 | 6 |
| 11 | 0 | 20 | 1 |
| 13 | 0 | 14 | 7 |
| 17 | 0 | 24 | 0 |
| 19 | 0 | 1 | 0 |
| 29 | 0 | 42 | 0 |
| 43 | 0 | 2 | 0 |
| 79 | 0 | 2 | 0 |

Enumerate all assignments to the at most two free entries and back-substitute. Require empty entry one and check the quadratic equations on the singleton entries \(a\). Take all ordinary rows \(r\in\{-1,0,1\}^s\) with no plus before a minus and \(r\cdot a=0\) modulo \(p\). Require (4.7) for these rows and the specified internal arcs. Exactly 24 results survive, all at \(p=17\) with singleton multiset \(0,1,1,16,16\). Write \(w\) for their representatives in \(\{0,1,-1\}\). Then \(K[U,S]w=0\) integrally, since the absolute products are at most four. The interior entries of \(Bw\) are congruent to \(w_i^2+1\) by (5.4), and equal to these small integers by the same bound. Their sum is odd. But \(\mathbf1^\top K_{:S} w=(v-u)_S^\top w\) is even, since \(u+v=q\ell\) and \(q\) is even. This contradiction completes the large-cutoff argument.

### 5.4. One finite incidence and deletion test for the remaining bands

This calculation treats the remaining parameters by the same equations. The order \(n\) is unbounded in the test. In addition to (5.3), the crucial information is (5.2) at the exceptional coordinates and its sum over **all** vertices. The following specifies the full enumeration and the rejection certificates.

1. Use \(3\le q\le10\) and \(L_0=2,4\), adding \(L_0=3,5\) when \(q\equiv2\pmod4\). Include \((14,5)\). For each \(2\le s\le L_0\), sort the positive parts \(\ell_i\) of \(L_0\) and sort \(0\le u_i\le q\ell_i\) within equal parts. Require sum \(E=qL_0/2\), put \(v_i=q\ell_i-u_i\), and require \(\max(u_i,v_i)\le E-2\) for all \(i\) by (4.1). If all parts agree, keep only \(u\) lexicographically at most the reversal of \(v\), by reversing the graph. Try every residue \(C\) satisfying the scalar part of (5.3) and \(\sum_i u_i(u_i^2+\ell_i+C)\equiv0\), necessary by skew symmetry.
2. Try all skew matrices with upper entries \(-1,0,1\), testing the corresponding row of (5.3) as soon as it is complete. Discard cycles of length at most \(q\). Take the set \(R\) of all ordinary incidence rows with \(r\cdot u\equiv C\). Omit any row producing a closed walk of length at most \(q\) via an internal path of length at most \(q-2\). Test (4.7) with floor three increased by \(v_i\) for entrances and \(u_i\) for exits. When \(2s\le q\), also require that some internal topological order passes this test with rows restricted to no plus before a minus.
3. Try \(0\le k\le\lfloor(E-2-\max_i\{u_i,v_i\})/q\rfloor\), by (4.1). Equations (5.1) and \(C_*\equiv C\) determine a single residue of \(t\) modulo \(q^2\). Use its smallest representative \(t_0\) with \(t_0\ge3+k,\ qt_0+2>2E\). The code scans \(q^2+q\) consecutive integers starting at \(3+k\), sufficient since \(L_0\le5\). The true \(t\) is \(t_0+q^2j\), \(j\ge0\).
4. Introduce counts \(m_r\) of ordinary rows of each type. With \(D_i^+=v_i,\ D_i^-=u_i\), impose
\[
 \begin{split}
 \sum m_r&=qt+2-s,\qquad
 \sum_{r_i=z}m_r=t-k+D_i^z-|J_i^z|,\\
 \sum_{r_i=z,\,r_h\ne z}m_r&\ge2-|J_i^z\setminus J_h^z|
      \qquad (i\ne h,\ h\notin J_i^z)
 \end{split}                                                       \tag{5.5}
\]
for both signs. These are degree sums and the difference bound. For linear feasibility relax \(t-t_0\) and all counts to nonnegative rationals.
5. Separately impose the equalities of (5.5) modulo **\(q^3\)** with \(t=t_0+q^2j\), together with the following linear system modulo \(q\) in \((m_r,j)\). Evaluate the left side of the scalar congruence in (5.2) at \(t_0\), divide by \(q^2\), then add \(n j\) and require zero. For each exceptional \(i\) take \((H_i'-C_*(t_0))/q-G_i-j\equiv0\). These divisions are exact by (5.3) and \(C_*(t_0)\equiv C\). Indeed changing \(t\) by \(q^2j\) changes \(C_*\) by \(qj\bmod q^2\) and \(n\) by \(q^3j\). Only \(G_i\) needs ordinary incidence counts. In the two length-two terms add to the internal computation
\[
 \sum_{r\in R}m_r\left(
 [r_i=-1]\sum_{r_h=1}u_h+[r_i=1]\sum_{r_h=-1}v_h\right).          \tag{5.6}
\]
  This counts each walk by its middle vertex. Multiply the single-digit congruences by \(q^2\) to work modulo \(q^3\) throughout. Keeping the degree equations to this higher precision avoids losing restrictions when their coefficient matrix drops rank modulo a divisor of \(q\). Test solvability separately at every maximal prime power dividing \(q^3\). Eliminate unit pivots, reject a remaining right side indivisible by the prime, and otherwise divide the remaining equations and modulus by that prime and repeat. Unit pivots permit back-substitution, so these tests are exact. At a surviving leaf also find the least nonnegative feasible residue of each count by adding one coordinate equation at a time. Require (5.5) feasible over the rationals with these lower bounds.
6. Test joint freeness by adding all possible two-step transitions \(i\to h\) from types with \(r_i=-1,\ r_h=1\) at cost two, retaining internal arcs at cost one. For a simple cycle of cost at most \(q\), at least one cost-two transition must be absent, since even repeated intermediate vertices would give a forbidden closed walk. Branch over those transitions, deleting every type realizing the omitted one and repeating the feasibility checks. A cycle with no cost-two transition was already excluded. Otherwise each branch strictly reduces the type set. Only existence of a surviving branch is counted.
7. At a leaf, test the deletion equations in both orientations separately for each exceptional root. For the forward version use variables \(p_h\) on the surviving exceptions, total ordinary masses \(b_r\) by type, total mass \(P_0\), and overload \(h_0\). Set \(p_i=0\) at an exceptional root. Require nonnegative \(b_r\), strictly positive surviving \(p_h,P_0,h_0\), and
\[
 \begin{aligned}
 \sum p_h+\sum b_r&=P_0,\qquad qp_h<P_0,\\
 p_j+q\sum_{h\in J_j^+}p_h+q\sum_{r_j=1}b_r
   &=P_0+[j=i]h_0\quad(j\in S),\\
 q\sum p_hu_h&=(qk+1)P_0+h_0 .
 \end{aligned}                                                      \tag{5.7}
\]
  These are the original columns and (4.1), scaled by \(P_0\), with \(h_0=P_0/X_i\). Use \(v\), reverse the internal arcs and negate ordinary rows in the other direction. The strict constraints can have unit lower margins by homogeneous scaling. Allowing zero aggregate mass at unused or even available types is a relaxation.
8. Use the common exterior columns as well. In the forward test, every type \(r\) actually present satisfies
\[
                   q\sum_{h:r_h=-1}p_h<P_0 .                       \tag{5.8}
\]
  Indeed any ordinary vertex of this type survives the deletion, and its own positive atom still has to be paid in its column. Reverse the signs for the other orientation. For a fixed root and direction impose these capacities simultaneously for all available types with at least two relevant exceptional incidences. If infeasible, remove capacities one at a time whenever infeasibility persists, keeping the type mass variables unchanged. At least one type from the remaining infeasible list must be absent. Branch over deleting each such type, repeating the tests above. Both branching operations strictly reduce the available set, and a repeated set can be skipped. Every true realization survives in some branch by positivity and the shared incidences.

All rational feasibility tests use nonnegative variables, translating lower bounds and adding slacks. For \(Ax=b\) with row signs chosen so \(b\ge0\), start with artificial identity columns and minimize their sum. The implementation uses integer pivot numerators with a common denominator. Regardless of the pivot choices it rechecks every acceptance by a nonnegative scaled solution and every rejection by an integer \(y\) with \(y^\top A\le0,\ y^\top b>0\). Such a multiplier contradicts every nonnegative solution by direct multiplication. Thus neither floating feasibility tolerances nor an assumption about a solver is needed.

The table gives counts after step 1, after the internal equations and cycle test, after the incidence and optional order tests, and finally the number of surviving labeled internal data including \(k\). Repeated equal coefficients can account for multiple labeled versions.

| \(q\) | \(L_0\) | Profiles | Internal | Incidence | Order | Final |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 2 | 0 | 0 | 0 | 0 | 0 |
| 3 | 4 | 8 | 62 | 56 | 56 | 12 |
| 4 | 2 | 2 | 3 | 0 | 0 | 0 |
| 4 | 4 | 30 | 90 | 52 | 52 | 0 |
| 5 | 2 | 1 | 1 | 0 | 0 | 0 |
| 5 | 4 | 15 | 25 | 6 | 6 | 0 |
| 6 | 2 | 4 | 4 | 0 | 0 | 0 |
| 6 | 3 | 7 | 5 | 0 | 0 | 0 |
| 6 | 4 | 48 | 125 | 24 | 24 | 0 |
| 6 | 5 | 80 | 8483 | 101 | 101 | 0 |
| 7 | 2 | 2 | 1 | 0 | 0 | 0 |
| 7 | 4 | 24 | 55 | 14 | 14 | 0 |
| 8 | 2 | 6 | 4 | 0 | 0 | 0 |
| 8 | 4 | 76 | 89 | 4 | 3 | 0 |
| 9 | 2 | 3 | 2 | 0 | 0 | 0 |
| 9 | 4 | 35 | 41 | 1 | 1 | 0 |
| 10 | 2 | 8 | 5 | 0 | 0 | 0 |
| 10 | 3 | 9 | 0 | 0 | 0 | 0 |
| 10 | 4 | 88 | 63 | 0 | 0 | 0 |
| 10 | 5 | 165 | 330 | 9 | 0 | 0 |
| 14 | 5 | 242 | 146 | 0 | 0 | 0 |

The last column counts survivors of steps 1–8. All twelve have \(k=0,\ C=1\) and four parts equal to one. Three have \(u_S=(0,2,2,2),\ t_0=9\), and nine have \(u_S=(1,1,2,2),\ t_0=12\). Section 5.6 uses the ordinary coordinates of (5.2) to separate these profiles.

### 5.5. A joint feasibility check on the survivors

The two residual profiles pass the following extra relaxation of (4.8). This is a negative result about the strength of the relaxation. We give the precise scope since the ordinary-to-ordinary entries are absent.

In each surviving leaf partition the vertices into singletons in \(S\) and ordinary types \(R\). For any two blocks \(a,b\) with at least one exceptional singleton, write \(A_{ab}\) for their constant incidence, taking the diagonal of an exceptional singleton to be zero. Use variables \(Z_{ab}\) representing sums of \(T_{xy}\) over the two blocks, scaled by a common factor \(l>0\). Keep exactly these ordered pairs of blocks. Set \(Z_{ii}=0\) on \(S\). Put \(X'_i=\sum_b Z_{ib},\ Y'_i=\sum_b Z_{bi}\) there. Impose
\[
\begin{aligned}
 \sum_b Z_{ib}([b=j]+q A_{bj})&=X'_i+l[i=j],\\
 \sum_b ([b=j]+q A_{jb})Z_{bi}&=Y'_i+l[i=j],\\
 q\sum_{j\in S}Z_{ij}u_j&=(1+qk)X'_i+l,\\
 q\sum_{j\in S}Z_{ji}v_j&=(1+qk)Y'_i+l .                        \tag{5.9}
\end{aligned}
\]
The first two equations hold for \(i,j\in S\), the last two for \(i\in S\). They are the two inverse identities and (1.2). Require nonnegativity,
\(X'_i\ge l(t_0-k+v_i-1),\ Y'_i\ge l(t_0-k+u_i-1)\)
by the diagonal and arc bounds, and for distinct exceptions
\[
                 l A_{ji}<qZ_{ij}<\min(X'_i,Y'_j).
\]
The strict upper bounds follow from the two deletion atom bounds. At an arc the lower bound is strict since \(\det N\equiv 1-n\equiv-1\bmod q\), so no inverse entry can be \(1/q\). Otherwise it is off-diagonal positivity. Homogeneity lets us require \(l,X'_i,Y'_i\ge1\) and lower margins of one for strict inequalities. This uses the *same* \(Z_{ij}\) in the forward and reverse deletion equations. The integer pivot check of §5.4 finds and verifies feasible solutions for all twelve surviving labeled data sets, on the first surviving type list for each. It does not claim that the represented type counts, the individual ordinary entries, or the entire graph can be realized.

### 5.6. Pairing the ordinary equations against their exit sums

There is another compatibility condition in (5.2) that costs no variables for ordinary-to-ordinary arcs. Put \(B=A[U,U]\). For each type \(r\) define
\[
 \begin{aligned}
 \alpha_r&=\sum_{r_h=1}u_h,\qquad \beta_r=\sum_{r_h=-1}v_h,\\
 \gamma_r&=\frac{\alpha_r+\beta_r-C_*(t_0)}q
  -\sum_{r_h=1}a_h-\sum_{r_h=-1}b_h
  - C\bigl(t_0-k-\#\{h:r_h=-1\}\bigr).
 \end{aligned}
\]
Here \(a=Au,\ b=A^\top v\) as before, so their exceptional entries use only internal arcs. The division is exact by (5.3). Write \(t=t_0+q^2j\). Then
\[
 \boxed{\displaystyle
 \sum_r m_r\alpha_r\gamma_r\equiv
 j\big((t_0-k)E+v^\top u-\mathbf1^\top a_S\big)\pmod q .}          \tag{5.10}
\]

Indeed \(a_U,b_U\) have entries \(\alpha_r,\beta_r\), with \(b_U\equiv C\mathbf1-a_U\). At an ordinary vertex of type \(r\), the last two terms of \(G_i\) vanish. In its first two terms the exceptional intermediates give the two displayed sums in \(\gamma_r\), and the ordinary intermediates give
\[
 B a_U+B^\top b_U\equiv(B-B^\top)a_U+C B^\top\mathbf1 .
\]
The last indegree vector counts all entrances except those from \(S\). Thus (5.2), divided after subtracting \(C_*(t_0)\), yields \(((B-B^\top)a_U)_i\equiv\gamma_r-j\). Pair with \(a_U\) to cancel the skew part exactly. The coefficient of \(j\) is known since \(\mathbf1^\top a=\delta E+v^\top u\). This proves (5.10), also at even or composite cutoff. The use of the degree sum prevents a product of two unknown count variables.

For each of the twelve data sets add (5.10) to step 5. For rejection one may even restore **all** types satisfying the dot-product equation, dropping path restrictions. For surviving data check the same congruences with the type list retained in §5.5. The verifier checks both operations. The first profile \((0,2,2,2)\) loses all three labeled data sets. The second retains nine. One has no arc in \(S\), and eight have a transitive triple with equal \(u\) at the ends, the other value at its middle, and the remaining point isolated. In particular there is just one degree profile up to the stated symmetries.

To recover the order, substitute \(t_0+q^2j\), \(0\le j<q\), in the scalar equation of (5.2). For the surviving profile \(v^\top u=8,\ t_0=12,\ k=0\). The internal value \(v^\top Au\) is zero in the empty case and seven for the triple, from its three ordered edges. The equation gives \(j\equiv0\) and \(j\equiv2\) respectively modulo three. All conditions were necessary in the full graph. This proves Theorem 5.1. \(\square\)

## 6. Three arbitrary weights on either side at order \(2q+1\)

**Theorem 6.1.** Let \(q\ge3\). On a strong free graph of order \(2q+1\) with a positive tight pair, neither law can have exactly three distinct entries. No relation between the two laws or between the two gaps is assumed. In particular this excludes all triples \(b,b+qu,b+qv\) with \(0<u<v\) in primitive integral units, even without primality.

The proof has two ingredients. At this order the largest possible degree forces a substitution. Once it is excluded, degrees are constant within each weight class. A second ingredient concerns the number of vertices needed to avoid a common point on all cycles. It applies to return relations even when the original graph has no such common point.

### 6.1. Feedback vertices and cyclic classes

**Lemma 6.2.** Every directed graph of girth \(g\) and order strictly below \(3g/2\) has a vertex meeting every cycle. In a sinkless graph of girth at least \(G\ge2\) with such a vertex there are \(G\) rows with pairwise disjoint exit sets.

**Proof.** Fix a shortest cycle \(C\), indexed modulo \(g\), and let \(r<g/2\) be the number of remaining vertices. Every cycle meets \(C\), so work in its strong component. Give each vertex of \(C\) its own index. For \(x\notin C\), consider all paths from a vertex \(i\) of \(C\) to \(x\) of length \(d\) otherwise avoiding \(C\). The candidate indices are \(i+d\) modulo \(g\). For any path from \(x\) back to \(j\in C\) of length \(e\) otherwise disjoint from \(C\), the concatenations have length \(d+e\le r+1\). Indeed the exterior is acyclic. When \(r>0\) and \(g\ge3\) this length is less than \(g\), and \(r=0\) is immediate. The forward advance from \(i\) to \(j\) is between one and \(d+e\), since a larger advance shortens the cycle. Lift \(i\) behind \(j\) accordingly. All candidates now lie in
\[
                   [j-e,\ j+r-e].                              \tag{6.1}
\]
As this has length less than half a turn, the order of distinct candidates is independent of the return used to lift them. Give \(x\) the least candidate.

Along any excursion from \(C\) back to \(C\) lift the exterior indices using the successive suffixes of that excursion. Each step increases the assigned index by at most one. Indeed a path giving the minimum can be extended by the next edge, with compatible lifts since the concatenation has the same endpoint and starting label. At the first step use the starting vertex itself, and at the last step use the lower endpoint in (6.1). The total advance is positive. Edges within \(C\) are unit steps since it is shortest. Every directed cycle thus visits every index, by lifting its consecutive excursions around a positive whole number of turns. Some index has only its cycle vertex, proving the claim.

For the row assertion take such a vertex \(o\) and a topological order after deleting it. Select \(o\), then for each radius \(1,\ldots,G-2\) the last nonroot vertex in the forward ball, then the last vertex in the full order. At radius \(j\) the nonroot part is nonempty by sinklessness. No exit of its last vertex can be the root by girth, or lie in this part by the order. All exits therefore lie in shell \(j+1\). Since there is at least one exit, the chosen vertex lies in shell \(j\). The final vertex exits only to \(o\), so has distance at least \(G-1\) from it. These are the required rows. \(\square\)

Suppose all edges of a sinkless graph go to the next of \(b\ge2\) cyclic classes. Put \(g_b=\lfloor q/b\rfloor+1\). If one class has size less than \(3g_b/2\), its relation of walks of length \(b\) has girth at least \(g_b\) and a feedback vertex by Lemma 6.2. That vertex meets every cycle of the original graph. Apply the lemma with \(G=bg_b\). The selected rows include \(g_b\) from each class, since a shell has just one possible class and the final row precedes the root class. Thus a minimum of \(d_i\) exits per row from class \(i\) forces
\[
                         |V_{i+1}|\ge g_b d_i.                   \tag{6.2}
\]

We also need an open mass bound without the size hypothesis. We include the stationary argument underlying the cyclic bound of Pillar 71. In a sinkless bipartite graph with no return of length at most \(2(h-1)\), put positive probability laws on the two shores, denoted jointly by \(\lambda\). If every row entering shore \(Y\) has mass at least \(\eta_Y>0\) and likewise for \(X\), then
\[
                            h(\eta_X+\eta_Y)\le2.                \tag{6.3}
\]
Normalize the measures on each exit set to obtain a stochastic matrix \(P\), and double a stationary probability to give \(\mu\) of mass one on each shore. A stationary probability exists by taking a subsequential limit of Cesàro means of iterated probabilities. Let \(R_j(x)\) be the endpoints reached at odd lengths from one to \(2j-1\), and \(F_j^X=\sum_{x\in X}\mu_x\mu(R_j(x))\). Put \(c_Y=\eta_Y\sum_{y\in Y}\mu_y^2/\lambda_y\ge\eta_Y\) by Cauchy–Schwarz. The entry bound \(\eta_Y P_{xy}\le\lambda_y[x\to y]\) gives \(F_1^X\ge c_Y\). For \(x,z\in X,\ j<h\),
\[
 P_z(R_{j+1}(x))\ge\sum_{y:\,z\in R_j(y)}P_{xy}
                 +\sum_{y\in Y}\eta_Y P_{xy}P_{zy}/\lambda_y .
\]
If the first sum is positive the left side is one, and the two sums use disjoint indices by girth. Otherwise use the entry bound at \(x\). Average over independent \(x,z\) with law \(\mu|_X\) to obtain \(F_{j+1}^X\ge F_j^Y+c_Y\). Add the two recurrences and use the upper bound two. The same argument on a single set, with uniform \(\lambda\), one stationary probability and \(\eta=d/s\), gives \(s\ge hd\) for minimum outdegree \(d\) on \(s\) vertices with no return through \(2(h-1)\). Only even lengths were used for the return exclusions.

For cyclic classes and any positive measure giving every exit set mass at least \(a\), take any pair of classes and use the walks of their two complementary forward distances as cross relations. The last step gives at least \(a\) mass on each row, and a return in \(2j\) cross steps uses \(bj\) original steps. For the two class masses \(x,y\), (6.3) gives \(g_b a(1/x+1/y)\le2\), so \(x+y\ge2g_ba\). Sum over pairs to get total mass at least \(bg_ba\).

In particular a positive law with scores one on this graph has all atoms at most \(u_*=1/(q+1)\). Truncate it there. Any row meeting a truncated atom sees mass at least \(u_*\), and each other row has deficit at most \((w_x-u_*)_+/q\), which can be placed at one of its heads. The repaired mass is at most \(1-(1-1/q)\sum_x(w_x-u_*)_+\) and at least \(bg_b u_*\ge1\). Thus **a singleton row between distinct weights precludes cyclic classes** since \(w_x+qw_y=1\) would force both weights to equal \(u_*\).

### 6.2. Reduction to three fixed row profiles

We prove Theorem 6.1 for \(w\). Reversal gives the other side. Suppose there are exactly three entries. The outdegrees average to two under \(p\) by summing its equalities. They vary since otherwise the uniform law solves the right equations uniquely. Some row is a singleton.

Every outdegree is at most \(q+1\), since a path of \(q-1\) steps backwards omits the root and its exits. Suppose \(x\) has \(q+1\) exits \(Z\). The other \(q-1\) points must be the successive singletons \(y_1,\ldots,y_{q-1}\) at reverse distances \(1,\ldots,q-1\) from \(x\), since all those shells are nonempty by strength. The chain sends toward \(x\), with no other arcs on the chain including \(x\), by distance and girth. Exits from \(Z\) to the chain can only enter \(y_{q-1}\). If \(Z\) is acyclic this point meets every cycle. Lemma 6.2 gives \(q+1\) disjoint rows, impossible since their total score is at most \(q+w(\text{selected tails})<q+1\). Otherwise \(Z\) is a chordless \((q+1)\)-cycle. Since \(q w(Z)=1-w_x<1\), its internal scores are all below one, forcing every vertex there to hit \(y_{q-1}\). No \(y_j\) may now send to \(Z\), by girth. This is a cycle of \(q+1\) slots with \(Z\) as one expanded slot. Equal slot masses, uniform inside, solve the equations by direct substitution, contradicting three levels. Thus all degrees in the chosen direction are in \([1,q]\).

Clear denominators and divide by the gcd. Every weight is congruent modulo \(q\) to the primitive total, hence is a unit modulo \(q\). Denote the levels \(L,U,H\) by their weights
\[
                 b,\quad c=b+qu,\quad a=b+qv,\qquad 0<u<v .
\]
For indices \(j\in\{0,u,v\}\), index total \(T\), degree \(D_x\) and sum \(F_x\) of target indices,
\[
                  b(D_x-2)=T-j-qF_x .                          \tag{6.4}
\]
A singleton implies \(\gcd(u,v)\mid b\), so \(\gcd(u,v)=1\) by primitivity. Within a level the degrees agree modulo \(q\), thus agree exactly. In particular a singleton tail's entire class has singleton rows with the same target class. Once the number of high targets is fixed, the two remaining counts are determined. If two profiles in one class differ by one high target, their index sums give \(u\mid v\), so \(u=1\).

A singleton cannot target \(L\), since some row hits \(H\) by strength and the difference between any two exit sums is at most \(v<a-b\). Its tail and head classes differ, or a proper class would be closed.

**Singleton to the middle.** The tail class must be \(H\), since a singleton in \(L\) has the largest exit sum and misses the higher target. Rows in \(U\) have exit sum \(c+v-u<a\), so some low hits a high. The remaining mass in such a row is
\[
                      v-q(v-u)=u-(q-1)(v-u)\in[0,u).
\]
Thus \(u\ge q-1>1\) and the remaining targets are all low. The profile cannot vary, by (6.4). If it has low targets, their constant number is one by degree-two growth in §2, since the level has fewer than \(2q+1\) points. Now \(b<u\) and \(|L|\ge q+1\). The middles have fixed counts into \(L,U\), so none into \(U\) by girth. But \((c+v-u)/b>q\), impossible. Otherwise \(v=q(v-u)\) gives \(v-u=1\) by coprimality. A middle hitting a middle has just one extra low target of weight one, and all middles then have degree two. This contradicts the degree average with singleton rows elsewhere. The only remaining pattern is cyclic \(L\to H\to U\to L\), which was excluded in §6.1.

**Singleton to the high.** Write \(S\) for the singleton tail class and \(B_0\) for the other nonhigh class. High tails cannot hit highs, since their exit sum is strictly below \(a\). If \(S=L\), the same holds on \(B_0\). If \(S=U\), a low hitting a high has extra mass \(u<c\), all in lows. If all lows do this they contain a cycle and have size at least \(q+1\). Highs must then hit middles for strength, and do so throughout by the fixed high-row counts. Alternating walks in \(H,U\) force each size to be at least \(\lfloor q/2\rfloor+1\), a contradiction.

If only some lows do so, \(u=1\) by (6.4), hence \(b=1\). Each low hits a high and a low or two middles, with \(v=2\) by equal sums. Highs have exit sum \(2q\), so each hits one middle and \(q-1\) lows by the degree cap. Write \(l=|L|\). Alternation again gives \(q-1\le l\le q\). Each low reaches some high in at most two steps, so is missed by at least one high by girth. This requires \(l\le |H|(l-q+1)\), impossible since at \(l=q\) one has \(|H|\le q+1-(\lfloor q/2\rfloor+1)<q\).

Consequently only \(S\) sends to \(H\). All counts are fixed. Write sizes \((t,m,k)\) and per-vertex weights \((s,x,y)\) in the order \((S,B_0,H)\). The complete exit-count matrix and conditions are
\[
 \begin{pmatrix}0&0&1\\D&R&0\\K&J&0\end{pmatrix},\qquad
 J,D\ge1,\quad R\in\{0,1\},\quad R+[K>0]=1,\quad k\le t.       \tag{6.5}
\]
Strength gives the two positive counts and \(k\le t\). Degree-two growth gives \(R\le1\). Positive \(R,K\) together require \(m\ge q+1\) and \(k,t\ge\lfloor q/2\rfloor+1\), impossible. If both vanish the classes are cyclic.

### 6.3. An integer calculation covering every cutoff

Use the following necessary inequalities. Put \(g=\lfloor q/3\rfloor+1,\ f=\lfloor q/2\rfloor+1\). The three-step return relations around \(S,H,B_0\) have girth at least \(g\), and the alternating relations for \(K>0\) have girth at least \(f\). A final step with a fixed count supplies at least that many distinct endpoints. In particular
\[
 \min(m,t,k)\ge g,\quad k\le t,\quad k\le q,\quad m\ge R(q+1),
 \qquad K>0\ \Longrightarrow\ \min(t,k)\ge f .                 \tag{6.6}
\]
Here \(k\le q\) follows from \(k\le t\) and \(m\ge1\). For each triple
\((N,d,h)=(m,J,g),(t,D,g)\), also \((t,K,f)\) if \(K>0\), require
\[
 \begin{split}
 N&\ge d+h-1,\qquad N\ge d\big(\lfloor(h-1)/2\rfloor+1\big),\\
 d\ge2&\ \Longrightarrow\ N\ge2h-1,\qquad
 d\ge3\ \Longrightarrow\ N\ge3h-5.                              \tag{6.7}
 \end{split}
\]
For the first bound choose a vertex with at least \(d\) predecessors and a forward walk of length \(h-2\), disjoint from them. The second is the single-set version of (6.3). For the last two use the degree-two and degree-three growth bounds in §2. More explicitly, for \(d\ge2\) and \(h\ge3\) the positive ball through \(h-1\) gives \(2(h-1)\) points in addition to the root. At \(h=2\) use the degree. For \(d\ge3\) and \(h\ge4\) the corresponding bound gives even \(3h-2\), while \(N\ge4\) suffices for smaller \(h\). Finally (6.2), on just the cyclic edges indicated, gives
\[
 \begin{aligned}
 2\min(m,t,k)<3g&\ \Longrightarrow\ m\ge gJ,\quad t\ge gD,\\
 K>0,\quad 2\min(t,k)<3f&\ \Longrightarrow\ t\ge fK .             \tag{6.8}
 \end{aligned}
\]
In particular \(J,D\le11\) by (6.7), since \(2q+1<12(\lfloor q/6\rfloor+1)\).

The total weight is \(s+qy\). Comparing rows at \(B_0\) and \(H\) gives
\[
 (1+qR)x+(qD-1)s=qy,\qquad qJx+(qK-1)s=(q-1)y .
\]
With local abbreviations
\[
 A=J-R,\quad B=D-K,\quad C=DJ-RK,\qquad
 E=R+D-1,\quad F=J+K-1,
\]
elimination gives the proportions
\[
 s:x:y=(q^2A+q(R-1)+1):(q^2B-qD+1):(q^2C+q(R-K-J)+1).
                                                                    \tag{6.9}
\]
The first quantity is positive since \(J\ge1\) and \(R\in\{0,1\}\), so \(D>K\). In particular \(E>0\) by (6.5). Insert these quantities into \(m(x-s)+k(y-s)=q(y-2s)\), divide by \(q\), then reduce modulo \(q\). The resulting two equations for multiplicities are
\[
 \begin{split}
 Em+Fk&=1+qz,\\
 (B-A)m+(C-A)k&=q(C-2A)+2-K-J-R+z,
 \qquad 1\le z\le2\max(E,F).                                  \tag{6.10}
 \end{split}
\]
The limits follow from \(m\ge g\ge2\), \(F\ge0\) and \(m+k\le2q\).

Here is the full finite proof step. The tested determinant \(\Delta=E(C-A)-F(B-A)\) is positive throughout the indicated finite parameter box with the filters in (6.5) and \(D>K\). Thus both solutions have affine numerators and constant denominator \(\Delta\). Even the unbounded ranges in this calculation are tested exactly.

| Stage | Count |
|---|---:|
| Tuples \((R,J,D,K,z)\) | 13,662 |
| Tuples with one of twelve cutoff residues | 163,944 |
| Empty integer interval by (6.6)–(6.7) | 163,899 |
| Additional exclusions by (6.8) and integrality | 40 |
| Remaining tuple-residue pairs | 5 |

The following pseudocode specifies the table. All inequalities are affine in the integer \(a\) on each line \(q=r+12a\). For an inequality \(u+va\ge0\), intersect the current range with \(a\ge-\lfloor u/v\rfloor\) if \(v>0\), with \(a\le\lfloor u/(-v)\rfloor\) if \(v<0\), and require \(u\ge0\) otherwise.

~~~text
for R in 0..1, J,D in 1..11, K in 0..D-1
    require R + [K>0] = 1
    check Delta > 0
    for z in 1..2 max(E,F), r in 3..14
        solve (6.10) by the two-by-two determinant formula
        put t = 2q+1-m-k
        intersect a >= 0 with (6.6) and (6.7) using q = r + 12a
        if empty, count the first exclusion and continue
        for each choice of sides in the two disjunctions (6.8)
            intersect further with those sides, skipping the second when K=0
            from the lower endpoint test the first Delta consecutive integers
            stop at the upper endpoint if reached sooner
            retain just the integral m,k, recording whether each recurs
        count a tuple-residue pair once if any side retained an integer
~~~

Here each implication splits into failure of its strict size hypothesis or satisfaction of its conclusion. The divisibility tests repeat after \(\Delta\) steps, so this terminates without any upper cutoff assumption. The remaining data, with counts in order \((t,m,k)\), are

| \((R,J,D,K,z)\) | Representatives \(r\) | Necessary sizes and cutoff |
|---|---|---|
| \((0,2,2,1,2)\) | 5 | \((3,5,3)\), \(q=5\) only |
| \((1,3,1,0,2)\) | 5, 8, 11, 14 | \((g,4g-1,g)\), \(q=3g-1\) |

**Eliminating the profiles.** Whenever \(K>0\), \(k=t=f\), \(q=2f-1\) and \(D\ge2\), the map \(S\to H\) is bijective by strength. The two-step relation on \(H\) via \(S\) is a single directed \(f\)-cycle. Indeed it is sinkless on \(f\) vertices of girth at least \(f\), leaving no room for a chord. But from any high, a path through \(B_0,S\) reaches at least two highs. One is different from the cyclic successor and gives a return in at most \(3+2(f-2)\le q\) steps. This excludes the first row.

In the second row \(S\to H\) is again bijective. Three-step returns to \(H\) via \(B_0,S\) form a directed \(g\)-cycle by the same argument. Call its vertices \(H_j\) in order. Place each vertex of \(B_0\) in bin \(j\) when its unique step to \(S\), followed by the step to \(H\), ends at \(H_{j+1}\). All three exits of \(H_j\) are in bin \(j\). The internal successor of each of these three points must also lie there. Otherwise the four-step walk from \(H_j\) through these two points and \(S\) reaches a nonsuccessor, giving a return in at most \(4+3(g-2)\le q\) steps. Since there are \(4g-1\) points, some bin has just its three required points. Their internal successors stay there, contradicting girth. This proves Theorem 6.1. \(\square\)

**Corollary 6.3.** On a strong prime irregular positive tight graph at order \(2q+1\) both laws have at least four levels. In either orientation every degree is at most \(q\), is constant within each corresponding weight level, and some whole level has singleton rows. Each primitive range is at least \(3q\).

**Proof.** The degree cap proof applies to every prime graph here, since the only possible endpoint graph has \(Z\) as a module. Minimum degree at least two in either orientation forces both degrees to be two, by applying degree-two growth through radius \(q-1\) at every vertex and counting the omitted predecessors. Thus both laws vary. The congruence in (6.4), with arbitrary nonnegative level indices, still fixes the degree within each level. With two levels a singleton must hit the higher one by the exit-sum difference bound. Its tail must be low by strength, so all lows send only to highs. Highs cannot hit highs since their exit sum is strictly smaller. This is a cyclic partition into two classes with a singleton between distinct weights, excluded in §6.1. Theorem 6.1 excludes three. The range follows from congruence modulo \(q\). \(\square\)

### 6.4. Two equitable classes, including a uniform side

**Theorem 6.4.** Suppose \(q\ge3\), \(n=qd+1\), and a strong free graph with a discrepant positive tight pair has two classes equitable for both exits and entrances. Write their sizes \(at,bt\), with \(\gcd(a,b)=1\). Then
\[
             t<q\ \Longrightarrow\ \min(a,b)\ge3,\qquad
             d\ge5 .                                             \tag{6.11}
\]
At \(d=5\) one law must be uniform. After reversing if necessary to make it the right law, and labeling the cells appropriately, the only possible exit-count matrices are
\[
\begin{array}{c|c}
(a,b)&\text{exit counts}\\ \hline
(1,1)&\begin{pmatrix}5-c&c\\e&5-e\end{pmatrix}
\quad ((c,e)=(3,4),(3,5),(4,5))\\[2mm]
(1,2)&\begin{pmatrix}1&4\\3&2\end{pmatrix}.
\end{array}                                                     \tag{6.12}
\]
These are necessary profiles. No realization is asserted.

**Proof.** By double counting, the cross degrees are \(bc,ae\), where \(c,e\) are positive integers. The internal degrees are \(r_1,r_2\) in both directions. Reversal interchanges \(c,e\). The solutions are constant on each class by invariance of the class space and invertibility. If \(c=e\) the restricted operators coincide, impossible. Assume \(c<e\). Put \(L=\lfloor q/2\rfloor,\ f=L+1\). By (6.3),
\[
                     f(c+e)\le2t.                               \tag{6.13}
\]
The inequality is strict if \(f\ge3\). Indeed at equality use uniform shore laws. Uniform input maps to uniform output, so the recurrence in the proof of (6.3) binds pointwise. For any two-step path \(x\to y\to z\), the first recurrence at \(x,z\) forces every cross successor of \(x\) to be adjacent to \(z\) in one direction. If two successors \(y,y'\) had distinct cross rows, equal counts give \(z\) hit only by \(y\) of the two and \(z'\) hit only by \(y'\). The forced arcs \(z\to y', z'\to y\) close a forbidden four-cycle. Thus all cross successors of any vertex belong to one class of identical cross rows. These row classes map to one another with outdegree one and positive indegrees, hence in cycles. Consecutive joins are complete since every vertex has a cross predecessor. Each cycle uses at least \(f\) classes on either shore, so both densities are at most \(1/f\), contradicting inequality of the densities at sum equality.

Suppose \(t<q\). Then \(3(L+1)\le2t\le4L\), and strictness at \(L\ge2\) gives \(L\ge4\). On either shore of size \(ut\), \(u=a,b\), take the alternating two-step relation in the orientation making its final step have \(ue\) choices. Its cutoff is \(L\). For \(u=1\), degree-two growth gives \(t\ge2L+1\ge q\). For \(u=2\), Theorem 2.1 gives \(2t\ge4L+1\), also impossible. This proves the first assertion. In particular \(a+b\ge7\), so (6.13) gives \(n\ge21(q+1)/4\), implying \(d\ge6\).

It remains to consider \(d\le5\) and \(t>q\), since \(t\mid n\) rules out \(t=q\). The two equations in class coordinates and their transpose imply
\[
 (at-1-qr_1)(bt-1-qr_2)=ab(qc-t)(qe-t),                         \tag{6.14}
\]
with all four factors having the same sign. Indeed the centered matrix on per-vertex weights has diagonal entries the negatives of the two left factors, and off-diagonal entries \(b(qc-t),a(qe-t)\). Its right and left null vectors are positive, the latter given by the two class masses of the dual. Zero is impossible since \(q\nmid t\). Negative signs would require \(t>qe\ge2q\), hence \(a+b=2\) and \(d=5\), with both internal degrees at least three. Degree-three growth gives \(t\ge3q+1\), impossible. Thus \(e>c\ge2\). Consequently
\[
          (a+b)t=qd+1,\qquad t\ge5(q+1)/4 .
\]
For \(d\le5\) this forces \(a+b\le3\). If \(a+b=3\) and \(d\le4\), then \((4q+1)/3\ge5(q+1)/4\), giving \(q\ge11\). The smaller shore has a two-step relation with degree at least three, so \(t\ge3L+1\ge(3q-1)/2>(4q+1)/3\), impossible.

For \(a+b=3,d=5\), label the smaller cell first, maintaining \(c<e\) by reversal. If \(e\ge4\), then \(t\ge3f\) implies \(q\ge7\) with equality precluded by strictness in (6.13). Theorem 2.1 on the smaller shore gives \(t\ge4L+1\ge2q-1>(5q+1)/3\). Thus \((c,e)=(2,3)\). Positivity gives \(r_1\le1,r_2\le3\). Equation (6.14) becomes
\[
 (5q-2-3qr_1)(10q-1-3qr_2)=2(q-1)(4q-1).
\]
At \(r_1=0\) the required second factor lies strictly between \(q-1\) and \(4q-1\). Thus \(r_1=1,r_2=2\), giving the second line of (6.12).

Finally \(a+b=2\) forces \(d\) odd and \(d\ge3\) by the bound on \(t\). Write \(A_i=d-2r_i\), \(u=2c-d, v=2e-d\). These are positive odd integers, with \(A_i\le d\) and \(u<v\). We have
\[
              (qA_1-1)(qA_2-1)=(qu-1)(qv-1).
\]
By (6.13), \(c+e<2d\), so \(u+v\le2d-2\). For \(d=3\) this gives \((u,v)=(1,3)\). For \(d=5\) the only possibility with \(v>5\) is \((1,7)\), whose product lies strictly between \((q-1)(5q-1)\) and \((3q-1)^2\). No product of two elements of \(\{q-1,3q-1,5q-1\}\) lies in that gap. Their unordered products are all distinct by that same strict ordering. Thus \(\{A_1,A_2\}=\{u,v\}\) in both cases. This forces either all outdegrees or all indegrees to equal \(d\). At three, degree-three growth and predecessor counting force both, contradicting discrepancy. At five, orient and label to get precisely the first line of (6.12). \(\square\)

## 7. A signed transfer between indegree thresholds

We give two constructive sufficient conditions for weighted CH at **every** \(q\ge2\). Both use the actual graph, with no input menu. For the first we use the same three values as in the signed obstruction, now to move mass between **tails**. The second allows simultaneous deletions inside several outdegree classes. It has an atom bound with a consequence for the minimum-order problem.

Write \(h_j=|I_j|\). Order the distinct indegrees increasingly. Take \(X\) to be a union of initial classes, \(Y\) a disjoint union of final classes, with no splitting of ties. Allow either to be empty. Put \(f=\mathbf1_X-\mathbf1_Y\). Form the integers
\[
 a_j=1+qh_j-n,\qquad b_j=f_j+q\bigl(|I_j\cap X|-|I_j\cap Y|\bigr)-f(V).
 \tag{7.1}
\]
**Criterion C.** For at least one such pair require
\[
 \begin{split}
 a_j&\le0\qquad (b_j=0),\\
 \max\bigl(\{0\}\cup\{-a_j/b_j:b_j<0\}\bigr)
 &\le \min\bigl(\{1\}\cup\{-a_j/b_j:b_j>0\}\bigr).
 \end{split}                                                     \tag{7.2}
\]
Discard the vacuous transfer \(Y=V\). This is a test by counts and comparisons, including all pairs of an upper and a lower bound. It needs only quadratically many pairs of thresholds in the number of indegrees.

**Theorem 7.1.** C proves \(v_q\le1\). At an existing positive tight pair it passes exactly when the left law is constant on indegree classes, nonincreasing with indegree and has at most three values, in arithmetic progression if there are three.

**Proof.** Take any \(t\) between the two sides of (7.2) and use
\[
                   p=\frac{\mathbf1+t f}{n+t f(V)}.              \tag{7.3}
\]
The denominator is positive since \(Y\ne V\). The excess numerator of load \(j\) is precisely \(a_j+t b_j\), proving passage. Conversely (7.2) is exactly the interval test for these loads. At positive tightness any passing dual is unique by pairing with the strictly positive right equalizer and inverting \(M^\top\). Thus (7.3) implies the stated restrictions. For a nonconstant law satisfying them, take the highest and lowest weight sets for \(X,Y\) and put \(t=(p_{\max}-p_{\min})/(p_{\max}+p_{\min})\). The entries of the numerator are proportional to those of the law, including any middle level. A uniform law uses \(t=0\). \(\square\)

At a passing transfer giving a positive pair, all the affine functions in (7.2) must vanish at the **same** parameter. In particular all nonzero slopes give the same ratio. Having obtained a dual by this test or by §8, a complete check for positive equality is positivity of that dual, binding of every load and \(M^{-1}\mathbf1\) a positive probability. Necessity follows by pairing and uniqueness, and the converse follows by the two equalizations.

## 8. Simultaneous omissions in outdegree classes

Write \(H_1,\ldots,H_m\) for the classes of equal outdegree, in increasing order of that degree. Let
\[
 s_i=|H_i|,\quad k_i=s_i-\min(q,\lfloor s_i/2\rfloor),\qquad
 S_a=\sum_{i\le a}s_i.
\]
For a nonnegative price vector \(w\) of total one put \(z=Mw\) and sort the \(z\)'s in \(H_i\) increasingly as \(z_{i,1},\ldots,z_{i,s_i}\).

**Criterion D.** For every price vector require
\[
           \min_{1\le a\le m}
           \frac1{S_a}\sum_{i\le a}\frac{s_i}{k_i}
                          \sum_{j=1}^{k_i}z_{i,j}\ \le\ 1 .       \tag{8.1}
\]
This sorted obstruction admits a finite construction with just one variable per vertex and linear constraints, without enumerating orderings. The omission counts protect at least half of each class and remove at most the cutoff in each. The construction works with any prescribed \(1\le k_i\le s_i\). All comparisons below use the displayed rule.

**Theorem 8.1.** D proves \(v_q\le1\). It is equivalent to existence of a dual probability satisfying
\[
 \frac{p(H_1)}{s_1}\ge\cdots\ge\frac{p(H_m)}{s_m},\qquad
           k_i p_x\le p(H_i)\quad(x\in H_i).                     \tag{8.2}
\]
At a positive tight pair, D holds exactly when the unique left equalizer satisfies (8.2). In any decomposition of this equalizer into the omissions below, an atom attaining the upper bound in its class belongs to **every** retained set of that class used with positive mass. Every strict drop in class mean forces the corresponding prefix to occur with positive mass.

**Proof.** Select a prefix through \(a\), omit \(s_i-k_i\) arbitrary vertices simultaneously in each included class, and give each retained vertex there mass \(s_i/(k_i S_a)\). This redistributes the original uniform mass of the class. Against \(w\), the cheapest such law has exactly the price on the left of (8.1), by independent sorting. By finite minimax on these laws against the original columns, (8.1) is equivalent to a mixture of the laws passing all columns.

Each law satisfies (8.2). Conversely put \(c_i=p(H_i)/s_i,\ c_{m+1}=0\). The prefix probabilities have to be
\[
                       S_a(c_a-c_{a+1}).                         \tag{8.3}
\]
Indeed a prefix through \(a\) contributes mean \(1/S_a\) to all included classes. The proposed probabilities are nonnegative and sum to one by telescoping. In each positive class use the same conditional distribution in every prefix containing it. Its coordinates multiplied by \(k_i\) lie in \([0,1]\) and sum to \(k_i\). Such a vector is a convex combination of indicators of \(k_i\)-sets. If any entry is fractional at least two are, and moving equal amounts in opposite directions to the two endpoints of the feasible interval decomposes it into vectors with fewer fractional entries. Induct and use independent choices across classes. This realizes \(p\) exactly. An inclusion probability of one forces inclusion in every positive term, proving the assertion about the upper bound. Uniqueness at positive tightness proves the equality assertion.

For an explicit finite procedure impose (8.2), \(p\in\Delta\) and \(M^\top p\le\mathbf1\). Enumerate full-rank selections of binding constraints and test the resulting candidates. A nonempty feasible set contains a point of full active rank, since otherwise one can move from a point of maximal active rank in a nonzero direction preserving its tight constraints until another independent one binds, by boundedness. The same argument works for optimizing the maximum load by adjoining its upper bound as a variable in \([0,q]\) and moving on an optimal face. In particular a strict version of (8.1), with maximum over \(w\) below one, yields strict passage. \(\square\)

Both C and D are attained at positive equality on every interval power with steps \(1,\ldots,d\) on \(qd+1\) points. No walk of at most \(q\) steps advances a full turn, and both uniform laws give load one. D uses an average of omissions even though no single nonempty omission there can pass, by uniqueness.

### 8.1. An atom obstruction on the regular boundary

**Theorem 8.2.** In a strong prime positive tight graph at or below the least failure order, of outdegree \(d\) on \(n=qd+1\) vertices with \(d\ge2\), the left equalizer satisfies
\[
      p=\mathbf1/n\qquad\text{or}\qquad
                       \max_j p_j>\frac1{n-q}.                  \tag{8.4}
\]
In particular D on this boundary passes exactly in the uniform case. Even without primality or the order hypothesis, in a strong nonuniform example meeting the upper bound, the indegree spread is at least \(q\) and a proper set of more than \(q\) vertices has identical external exits.

**Proof.** Suppose \(g=n-q\) and \(p_j\le1/g\) everywhere. Put \(u=\mathbf1-gp\), \(S=\{j:u_j>0\}\), \(C_0=V\setminus S\). Then
\[
 0\le u_j<1,\quad u(V)=q,\qquad
               u_j+q u(I_j)=q(h_j-d+1).                         \tag{8.5}
\]
Thus \(|S|>q\) and \(h_j\ge d-1\). Unless all indegrees are \(d\), in which case uniqueness gives the uniform law, their mean forces a vertex of indegree \(d-1\). It belongs to \(C_0\) by (8.5), so this set is nonempty.

Now \(p_j\equiv1-qh_j\pmod{q^2}\) by multiplying the inverse series truncated after the linear term. All denominators are units since \(M\equiv I\pmod q\). On \(C_0\) the value \(1/g\) is \(1-q(d-1)\pmod{q^2}\). Therefore \(q\mid h_j-d+1\). By (8.5) the incoming deficit at each such vertex is either zero or all of \(q\). Consequently
\[
         O_x\setminus S=B:=\{j\in C_0:h_j=d+q-1\}
                                  \qquad (x\in S).               \tag{8.6}
\]
Strength gives \(B\ne\varnothing\), proving the spread assertion. Equation (8.6) contradicts Lemma 1.2 at the stated order. For regular outdegree there is one class in D with \(k_1=n-q\), so (8.2) gives exactly the bound used here. \(\square\)

In the exchange component of a minimum failure every irregular filling must therefore violate the atom bound. This is an obstruction to a family of possible equalizers. It does not assert that every unequal law is bounded by \(1/(n-q)\).

### 8.2. Both signs at the two extreme levels

**Theorem 8.3.** At or below the least failure order, let an outdegree-\(d\) positive tight graph on \(qd+1\) vertices have a nonuniform left law constant on indegree classes and nonincreasing in indegree. There are vertices \(u,v\) with
\[
     h_u<d<h_v,\qquad
     p_{\min}<p_v\le p_u<p_{\max}.                               \tag{8.7}
\]
In particular two levels are impossible. If C succeeds on this graph the middle level must contain two indegrees differing by at least \(q\), and the full spread must be at least \(q+2\).

**Proof.** The two nonnegative directions \(p-p_{\min}\mathbf1\) and \(p_{\max}\mathbf1-p\) are strictly positive on their respective proper supports. Their centered scores under \(N^\top\) are
\[
              q p_{\min}(d\mathbf1-h),\qquad
              q p_{\max}(h-d\mathbf1).                          \tag{8.8}
\]
On either support the score is the same after restriction to the induced reverse graph. It cannot be everywhere nonnegative and somewhere positive there. Indeed a dual exists by smaller order. Pairing would force every dual constraint to bind by positivity of the restricted input. The dual must then be positive by the cofactor congruence, making the strict score impossible. Neither vector of scores can vanish throughout its support. Otherwise the missing extreme class has indegrees all on one side of \(d\) by monotonicity, so their mean forces every indegree to be \(d\), contradicting nonuniformity by uniqueness. Thus in the first support some \(v\) has \(h_v>d\), and in the second some \(u\) has \(h_u<d\). Monotonicity gives (8.7). With at most three levels, both must lie at the middle level. Their distinct indegrees are congruent modulo \(q\) by the inverse expansion in Theorem 8.2. The two extreme levels contribute strictly smaller and strictly larger indegrees, proving the spread bound. \(\square\)

## 9. Strict separation on two infinite families

**Theorem 9.1.** For each \(q\ge2\) the following two families have unbounded order. They are strong, prime, free, irregular in both degrees and nonnormal.

| Family | C | D | Uniform dual | Pillar 93 A | Pillar 93 B |
|---|---|---|---|---|---|
| I | fails | strict | fails | fails | fails |
| II | strict | fails | fails | fails | fails |

The losing new test fails for **all** its choices. In I every law constant within outdegree classes fails, even with arbitrary class masses. In II every nonincreasing function of indegree with at most two values fails. The older tests use the menus stated below.

### 9.1. Family I requires omissions

Choose \(b\ge q+4,\ m\ge b+1\), put \(L=(q-1)b\), and take the cyclic order
\[
            x_1,\ldots,x_m,z_0,z_1,\ldots,z_{L-1}
\]
with all unit cycle arcs. Write \(t=z_0\). Give every \(x_i\) an arc to \(t\), counting an existing arc once. Add \(b\) vertices \(y_j\), with arcs \(x_{m-b+j}\to y_j\to t\) for \(1\le j\le b\). There are no other arcs.

The cycle and the detours give strength. Every cycle uses the entire \(z\)-segment, since removing its return to \(x_1\) leaves an acyclic graph and its interior has no other entrances. Thus the graph is free. Only \(t\) has indegree greater than one, namely \(m+b\), and it has outdegree one, whereas \(x_1\) has outdegree two. The Gram diagonals at \(t\) differ. For primality, a proper nonsingleton module in a strong graph lies in one row, by an entrance from outside. In an \(x_i\)-row the head \(t\) is distinguished from all other heads by \(z_1\). A remaining possible pair consists of \(x_{i+1}\) and \(y_j\). The first has an exit other than \(t\) outside this pair, whereas the second does not. No other row contains a pair.

Here \(n=m+b+L=m+qb\) and \(q(m+b)>n\). Any C law gives the same mass at least \(1/n\) to each vertex other than \(t\), so it overloads \(t\), as does the uniform law. The first outdegree class \(H\) consists of the \(z\)'s and the \(y\)'s and has size \(qb\). Its uniform law gives \(t\) load \((1+qb)/(qb)>1\). Every other class consists of tails pointing to \(t\), so every class-constant law fails. In D take just this first class and omit \(q\) of the \(y\)'s. The retained count is \(qb-q\), and the load numerators at \(t\) and elsewhere are at most \(1+q(b-q)\) and \(1+q\) respectively. Both are strictly below \(qb-q\), as \(q(q-1)>1\) and \(b\ge q+4\).

### 9.2. Family II requires three values

Take an integer \(r\ge16q^2\) and put
\[
 L=q+2,\quad k=r+L-1,\quad a=\lfloor k/q\rfloor+1,\quad
 b=\left\lfloor\frac{3k}{2(q-1)}\right\rfloor,\qquad N=8r.
 \tag{9.1}
\]
Use \(r\) vertices \(X=\mathbb Z/r\), two sets \(U,W\) of sizes \(N,b\), two vertices \(t',t\), and a string \(z_1,\ldots,z_L\). The following list specifies all arcs.

* Each vertex of \(U\) receives from one of the following subsets of \(X\), one vertex per displayed choice, with indices taken cyclically.
\[
        \{i,i+1,\ldots,i+a-2\}\cup\{i+a-1+j\},
             \qquad i\in X,\quad 0\le j\le7 .                    \tag{9.2}
\]
  Each vertex of \(W\) receives from a different pair of \(X\), using the first \(b\) pairs in lexicographic order.
* All of \(U\cup W\) send to \(t\), and \(U\) also sends to \(t'\). Give \(t'\) additional entrances from the first \(a\) elements of \(X\) and give it the exit \(t\).
* Add the path \(t\to z_1\to\cdots\to z_L\), the chord \(t\to z_2\), and all arcs from \(z_L\) to \(X\).

Here \(3\le a,\ a+7<r\) by (9.1), so (9.2) gives distinct sets. For \(j=0\) there is a single run of length \(a\), and otherwise the unique run of length \(a-1\) recovers the start and the isolated point recovers \(j\). Also \(b\le3r<\binom r2\) since \(k<2r\). Every element of \(X\) belongs to exactly \(8a\) of (9.2) by translation. All vertices reach \(t\), and from \(t\) the whole graph is accessible. Every cycle uses \(t\), goes through at least \(z_2,\ldots,z_L\) before reaching \(X\), and returns to \(t\), proving freeness.

For primality consider again a single row containing a putative module. The two heads of \(t\) are distinguished by \(z_3\), and the two heads of a \(U\)-row by \(z_1\). In the \(z_L\)-row distinct vertices of \(X\) are distinguished by cyclic intervals (9.2) with \(j=0\), since their sets of possible starts are distinct proper cyclic intervals. In an \(X\)-row, \(t'\) is distinguished from \(U\cup W\) by a vertex of \(U\) outside that row, which exists since \(8a<N\). Within \(U\cup W\) all incoming subsets of \(X\) are distinct. The remaining rows have at most one head. Both degrees vary and \(t\) has indegree \(N+b+1\) and outdegree two, also proving nonnormality.

The indegree classes, in order, are
\[
\begin{array}{c|ccccc}
 \text{indegree}&1&2&a&N+a&N+b+1\\ \hline
 \text{vertices}& X,\ z_i\ (i\ne2)&W,\ z_2&U&t'&t\\
 \text{size}&k&b+1&N&1&1 .
\end{array}                                                     \tag{9.3}
\]
Indeed \(b>a\) since \(3k/(2(q-1))-k/q>2\). We have \(b\ge24q-1\), \(k+1<(q-1)b\le3k/2\), and \(N>k+b+3\) by (9.1). Thus \(n=N+k+b+3<2N\), and both \(t',t\) overload at uniform mass.

Take the first class as positive and the last three classes as negative in C with \(t\) in (7.3) set to one. The unnormalized masses are \(2,1,0,0,0\) in order, totaling \(P=2k+b+1\). The following upper bounds on load numerators follow by the listed entrances.

| Column | Upper bound |
|---|---:|
| indegree one | \(2+2q\) |
| indegree two | \(1+4q\) |
| \(U\) or \(t'\) | \(2qa\le2k+2q\) |
| \(t\) | \(qb\le b+3k/2\) |

All are strictly below \(P\). In contrast every nonincreasing two-level law is a mixture of the uniform law and the uniform law on one proper initial union of classes, by subtracting the smaller atom. The first class alone overloads \(t'\) since \(qa>k\). The first two classes overload \(t\) since \(qb>k+b+1\). Every longer prefix overloads \(t\) since \(qN>n\). In each case the uniform law overloads the same column, ruling out every mixture of the stated kind.

For D, the first outdegree class consists of \(W,t'\) and \(z_1,\ldots,z_{L-1}\), and the second consists of \(U,t\). The vertex \(z_L\) has outdegree \(r\). The remaining vertices \(X\) have at least \(8a\) exits apiece. The first two classes together therefore get mass at least \(1-(r+1)/n\) by the ordering of means in (8.2). In the first class the fraction allowed outside \(W\) is at most \(L/(b+L-q)<1/4\). In the second the fraction allowed outside \(U\) is at most \(1/(N+1-q)<1/4\). These bounds use only the individual caps in (8.2). Consequently the mass on \(U\cup W\) is at least \((3/4)(1-(r+1)/n)>1/2\), overloading \(t\) for every \(q\ge2\).

### 9.3. The comparison menus

We recall the two feasibility questions used in the comparison. A asks, at each allowed filling, for a dual probability supported on \(K\), with all loads on \(K\) equal and every load at most one. B supplies probability profiles on repaired contractions, mixes the profiles and distributes the resulting mass of the contracted point over its original block. The exterior masses stay fixed after mixing, and the resulting law must pass on the original graph. It suffices to exclude these laws directly, regardless of how the feasibility questions are implemented.

For [Pillar 93](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md), Criterion A, take **full support** \(K=V\) and the actual row as a mandatory completion, for instance at \(t\). Even this single completion cannot have a dual flat on \(K\). Its common load would be positive by a diagonal contribution, so the law would be positive everywhere by the cofactor congruence modulo \(q\). In I take \((v,w)=(y_1,t)\), in II take \((v,w)=(z_1,z_2)\). In both, \(I_v\subseteq I_w\) and \(v\to w\). Thus the load at \(w\) exceeds that at \(v\) by at least \(p_w+(q-1)p_v>0\). This also excludes any universal A menu on full support containing the actual completion.

For Criterion B contract \(S=\{x_i\}_i\cup\{y_j\}_j\) in I and \(S=U\cup W\) in II by existential incidences and erase all exits of the contracted point. The repaired graph is free since every cycle avoids the new sink and is an original cycle. Use any finite menu of repaired duals giving the point at least its original uniform mass \(s=|S|/n\), with unrestricted mixtures and unrestricted splits. Such profiles exist even at exactly \(s\). In I give each exterior vertex \(1/n\). The point receives load \(s+q/n\le1\) and other loads are at most \((q+1)/n\). In II put the remaining mass uniformly on \(t',t,z_1,\ldots,z_L\). The point then receives no external mass, and every other load is at most \((2q+1)(1-s)/(L+2)<1\), since \(s>1/2\). In both cases \(qs>1\) and every member of \(S\) sends to \(t\). Thus any split overloads \(t\). This proves the comparison for the stated data only, leaving changes of support or block mass outside the claim. \(\square\)

## 10. Verification

The [standalone Python verifier](verify_astra_datg103.py) uses only standard-library imports, integers, finite containers and exact rational arithmetic. It reads no other file. Integer pivoting for the linear systems in §5 is checked against the input by a primal solution or a separating multiplier. For the determinant calculation, after processing a pivot the new trailing entry is the pivot times the old entry minus the two cross terms multiplied together, divided by the preceding pivot (initially one). These are the bordered minors of the processed leading block. Indeed eliminating that block over the rationals in a minor bordered by two rows and columns expresses it as the leading determinant times the determinant of the remaining two-by-two block, giving exactly this recurrence. Swap rows for a nonzero pivot, ignoring sign for the absolute determinant. A missing pivot gives determinant zero. The verifier checks the exact divisions.

| Part | Scope of computation |
|---|---|
| §2 | Interval powers of degree four for \(3\le q\le15\), every root, every layer through \(q\). Separately enumerate predecessor maps on four first-layer labels and four auxiliary labels. Assign one predecessor to each first point and each distinct exterior first predecessor, excluding pointer cycles of length at most five. There are 49,788 patterns using a two-vertex chain and 2,880 others allowing distinct first predecessors. This is a control on the local rule, with the proof for arbitrary ambient order in §2. |
| §3 | All three row values for \(-5\le a\le5,\ 0\le r<q,\ -6\le g_x\le6,\ 3\le q\le12\). Compare all fillings on 640 multiplicity profiles for \(4\le d<m\le9\) and all capacities \(0\le t\le d\). Compare (3.4) with all edge subsets for each of 6,561 choices of four multiplicities and four capacities in \(\{0,1,2\}\) on two-by-two shores. |
| §§4–5 | Plane and hyperplane enumeration, integral kernel control, all squarefree matrices, field tests, the complete 21-row table in §5.4, (5.9) on all twelve preliminary survivors and (5.10) with the order residues on the final nine. These are finite proof steps or stated relaxations, with no search over a bounded list of graph orders. |
| §6 | All 13,662 tuples and 163,944 tuple-residue pairs, including unbounded intervals and exact numerator identities. Check also the small coefficient-product lists in §6.4. |
| §§7–9 | For each \(2\le q\le6\), Family I at \((b,m)=(q+4,q+5),(2q+7,3q+11)\), Family II at \(r=16q^2\), and the interval equalities for \(2\le d\le4\). Check both directions of reachability, the shortest return via the acyclic complement of the distinguished point, pair distinctions outside each possible containing row, every threshold choice on the losing family, the strict successful laws, the price at \(t\) against every D prefix in II, the two-level obstruction, the repaired profiles and the full-support flatness obstruction. |

For an additional nonvacuous check of the signed and exchange formulas, take \(q+1\) cyclic phases of size seven for \(3\le q\le10\). From position \(j<6\) send to positions \(j\bmod2,\ 2+\lfloor j/2\rfloor,\ 5,6\) in the next phase, and from position six send to \(0,1,5,6\). The indegrees in order are \(4,4,2,2,2,7,7\). In one phase mark the first two points positive and the next three negative. Each negative column has two predecessors, one in each exclusive positive predecessor set, and these pairs are disjoint. Every row has nonnegative signed exit sum, so total \(-1\) works. In the first phase change the first \(s=1,\ldots,6\) tails by dropping position five in favor of the other parity target. Each of these 48 exchanges stays free since arcs still advance a phase. The verifier checks the full change of the sum of squares. These controls have order \(7(q+1)\), outside the counting boundary. They certify neither a gate instance nor maximality.

From the repository root the command is

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/verify_astra_datg103.py
~~~

The externally timed run exited **0** in **39.00 seconds**, with peak RSS **28,364 KiB**. Warnings were errors, stderr was empty and the output directory contained zero `__pycache__` directories or bytecode files. Timing is external to the exact computation. The proofs are mathematical arguments with reproducible finite checks. No Lean verification is claimed.

## Final. Closure scorecard

| Question | Established here | Remaining gap |
|---|---|---|
| P93 (10.1) | The premise is impossible at \(d=4\). At arbitrary \(d\), the exact packing at total \(-qt-1\), in particular three disjoint crossing pairs, supplies signed witnesses. | No universal witness or counterexample for \(d\ge5\). Failure of a restricted menu does not decide (3.2). |
| Minimum \(r^+=0\) or its reverse | \(d\ge5\). The whole component obeys the positive-law obstructions. A quadratic maximum obeys (3.5)–(3.8), a lexicographic maximum obeys (3.9), and the variance-two case has the clique structure of Theorem 3.7. | These conditions have not been shown inconsistent for all degrees. |
| \(T_{ii}=0\) throughout | At most one common-law deletion and none at even cutoff. Equations (4.8)–(4.10) couple deletions. The four-exception lift has \(L\le88\) with moment (4.5). Equal minima give \(E\ge3q\) for \(q\ge4\). | The nonzero moment can limit the lift. At \(q=3\) one \(E=6\) degree profile with two possible induced graphs survives in Theorem 5.1. Unequal minima and larger supports remain possible in the tests. Primality is guaranteed for factors, with extra restrictions on any deletion modules. |
| Positive tightness | Three levels on either side excluded at \(2q+1\). At two equitable cells, discrepancy requires \(d\ge5\), with four candidate matrices at five. | General discrepancy at \(2q+1\), arbitrary gaps at \(3q+1\), and realizability of the four matrices are unresolved. |
| Weighted CH | C and D give constructive duals, exact positive-equality tests and opposite strict successes for every \(q\ge2\). | The comparisons to P93 A and B are on the specified menus. Neither new test is proved universal. |

**One next falsifiable target.** In every graph free at cutoff \(q\ge3\), with minimum outdegree at least five and order at most \(5q+1\), does every vertex satisfy
\[
                        |B_{q-1}(x)|\ge5(q-1)?                 \tag{10.1}
\]
The interval power with steps one through five at order \(5q+1\) attains equality by summing jumps. A positive answer forces both degrees five by counting the root and its predecessors outside its ball. It thus excludes the next entire degree from the blank problem, independently of the indegree spread and the number of spare heads. A negative instance gives a concrete short ball. Only if its degrees allow a regular trimming with a spare at the counting order does it also supply a test input for §3. The precise limitation of the two-deletion proof is numerical. A first failed fivefold bound leaves up to three missed points per first neighbor. After two erasures the order bound is \(5k-3\), and even assuming growth \(5(k-2)\) at the shorter horizon gives an indegree cap of six. To force balance by that count one needs one more erasure without spending a third step of girth.

# Closure strike 1 — regular CH(4), Hall expansion and the scaled commutant

These are paper proofs and exact finite checks. No new Lean verification is claimed. The [standalone verifier](verify_astra_c4_slot1.py) reproduces the finite checks in §6.

| Status | Result |
|---|---|
| [PROVED] | For every nonempty doubly regular QFree(4) graph of degree 7 or 8, respectively, \(n\ge29\) or \(n\ge33\). The proof permits cycles in the second neighborhood. |
| [PROVED] | C3-NA in both product orders, more generally both local Hall predicates, the uniform half split and detuned injectivity on every finite vertex-transitive oriented graph. The expansion input is Hamidoune's theorem. |
| [PROVED] | S1-C1, including the uniform demands, on all transitive-triangle-free oriented graphs. |
| [PROVED] | 3A-C1b at **all ranks**, including independent matrices, over every characteristic on every Eulerian graph. This gives the full detuned and independent Sylvester conclusions when there are no transitive triangles. |
| [PROVED] | 3A-C1c for **every rank-two support** on Eulerian oriented graphs. The two occurrences of the same arc variable are accounted for. |
| [OBSTRUCTION] | C3-SS as stated for arbitrary digraphs fails already at \(L=2\), and by arbitrarily much on oriented graphs of arbitrarily large girth. Both parts of S1-C2 fail, including (I), (II) and the matching. |
| [OPEN] | General Eulerian QFree(4) BHall, all-degree regular CH(4), all-\(n\) weighted-Eulerian CH(4), general S1-C1 and universal M-EQC2. General 3A-C1c in ranks at least three and full 3A-C1a with transitive triangles also remain open here. |

## Conventions

Write \(A\) for the arcs, \(O_i,I_i\) for open out- and in-neighborhoods, \(d_i^\pm\) for their sizes, and \(O(S),I(S)\) for unions. Graphs are finite and loopless. Oriented means no opposite arcs. QFree(\(q\)) excludes directed cycles of lengths at most \(q\). It also excludes nonempty closed walks of these lengths, by taking a shortest closed subwalk. A transitive triangle consists of \(i\to j\to k\) and \(i\to k\). TT-free means there is no such triple. It is different from excluding directed triangles. Eulerian means \(d_i^+=d_i^-=d_i\) at every vertex. Doubly \(d\)-regular means both degrees equal \(d\) everywhere.

Put \(H_2=A\cup A^2\) for oriented graphs. Each arc \(i\to j\) has two copies. The \(P\)-copy can use any cell in \(\{i\}\times(\{j\}\cup O_j)\), the \(Q\)-copy any cell in \((\{i\}\cup I_i)\times\{j\}\). BHall requires that the union of the allowed cells of any collection of copies has size at least the collection size. Equivalently, for each cell set \(W\), the number of copies whose entire stars lie in \(W\) is at most \(|W|\). Each formulation gives the other by taking the union of stars or the collection contained in \(W\).

In the half version an arc cell has one shared unit, a non-arc has a separate half-unit per side. For uniform demands put \(m_i=\min(d_i^+,d_i^-)\), with demands \(m_i/d_i^+\) and \(m_j/d_j^-\) on the two copies of \(i\to j\). These bound the truncated BM demands because for \(0\le k\le d\) one has \(km/d\ge(k-(d-m))_+\) when \(d>0\). Empty groups cost zero. Eulerian uniform demands are one. At \(W=H_2\), BM gives M-EQC2, namely \(2\sum_i m_i\le |H_2|\).

## 1. [PROVED] The two next regular degrees

**Theorem 1.** Suppose \(d\in\{7,8\}\), \(n>0\), and the graph is doubly \(d\)-regular and QFree(4). Then \(n\ge4d+1\).

### 1.1 [PROVED] Two small induced-graph bounds

In this subsection degrees and balls are internal to the graph being discussed. Say *low* for outdegree one and *high* for outdegree at least two.

**Counting lemma.** In a nonempty QFree(4) graph of minimum outdegree at least one, there are at most two high vertices on at most six vertices, and at most four on seven vertices.

Follow outgoing edges to obtain a cycle. Choose a shortest one \(C\) of length \(c\ge5\), with indices modulo \(c\). A chord would shorten the cycle. For an exterior vertex \(t\), write \(P_t=I_t\cap C,\ Q_t=O_t\cap C\). If \(i\in P_t\), then \(Q_t\subseteq\{i+1,i+2\}\). Indeed, a jump of forward distance \(s\ge3\) gives a cycle of length \(2+c-s<c\), and a return to \(i\) is impossible. Similarly \(i\to x\to y\to j\) through two exterior vertices forces \(j\in\{i+1,i+2,i+3\}\).

Each high cycle vertex belongs to some \(P_t\). An exterior vertex \(t\) with no exterior successor has \(Q_t\ne\varnothing\) and
\[
 |P_t|+\mathbf1[t\text{ high}]\le2.
\]
One target allows at most two predecessors, two or more targets at most one. This settles zero or one exterior vertex and two with no edge. Otherwise \(c=5\) and the exterior edge is \(x\to y\). The bound applies to \(y\). To exceed four highs would require \(|P_x|+\mathbf1[x\text{ high}]\ge3\).

* If \(Q_x=\varnothing\), then \(x\) is low. The three-step rule forces \(Q_y=\{j\}\) and \(P_x=\{j-3,j-2,j-1\}\), so \(P_y\subseteq P_x\). There are at most four highs.
* Otherwise \(x\) is high, \(P_x=\{i,i+1\}\) and \(Q_y\subseteq\{i+2,i+3\}\). If \(y\) is high, \(P_y\subseteq\{i+1\}\). If it is low, \(P_y\subseteq\{i,i+1,i+2\}\). Again the total is at most four. This proves the lemma.

**Root lemma.** In a QFree(4) graph on at most eight vertices, if \(p\to x\), some vertex within forward distance three of \(x\) has outdegree at most one.

Otherwise retain just two outgoing arcs from each vertex of the original radius-three ball. The predecessor \(p\) is outside that ball. Let \(R_i\) denote the new closed forward balls about \(x\). Each vertex in \(R_3\) still has two outgoing arcs in the pruned graph. We have \(|R_1|=3,\ |R_2|\ge5,\ |R_3|\le7\). For the middle bound use a sink of the acyclic \(R_1\), whose two successors are outside \(R_1\). If \(|R_2|=6\), at most one successor of any member is outside \(R_2\), and the three vertices of \(R_1\) are high in \(R_2\), contradicting the counting lemma. If \(|R_2|=7\) all seven are high there. If \(|R_2|=5\), it is acyclic, since a cycle would be spanning and chordless whereas \(x\) has two successors there. A sink forces \(|R_3|=7\). In \(R_3\) every vertex has at least one successor and all five of \(R_2\) are high, again impossible.

Thus every nonempty induced graph on at most eight vertices has minimum outdegree at most one. If its minimum is one, it has at least two lows. Apply the root lemma to a low and its successor. The low reached cannot be the original one, by QFree(4).

### 1.2 [PROVED] Propagation of a small exterior neighborhood

Suppose for contradiction \(n\le4d\). Define \(s^+(v)=|O(O_v)\setminus O_v|\) and define \(s^-\) by reversal. A vertex of internal outdegree at most one in \(O_v\) gives \(s^+(v)\ge d-1\), and likewise \(s^-(v)\ge d-1\). The first and strict second neighborhoods in both directions are pairwise disjoint and avoid \(v\), by QFree(4). Therefore \(s^+(v)+s^-(v)\le 2d-1\), and both numbers lie in \(\{d-1,d\}\). Their sums over vertices agree by counting strict second pairs in the two orders. If all forward counts were \(d\), all backward counts would be \(d-1\), impossible. Choose \(u\) with \(s^+(u)=d-1\).

**Claim.** If \(0<|S|\le d\) and \(T=O(S)\setminus S\) has size \(d-1\), then \(K=O(T)\setminus T\) has size \(d-1\).

Every vertex of \(S\) has internal outdegree \(r_x=|O_x\cap S|\ge1\). Every low in \(S\) hits all of \(T\). Put \(U=K\cap S\). If \(y\in T\) sends an arc to \(x\in U\), all vertices of the internal radius-two ball \(F_x\) in \(S\) miss \(y\) by QFree(4). Thus all are high. There are at least five of them, since \(x\) has two successors and a sink of that pair has two successors outside the pair and different from \(x\). There are at most six highs in \(S\) by the root lemma. In particular \(U=\varnothing\) if \(|S|\le7\).

We need a bound when \(|S|=8\). For \(x\in U\) one has \(2\le r_x\le3\), and \(r_x=3\) implies \(|F_x|=6\). Indeed \(r_x\le5\). If there are five successors, some successor has at most one outgoing arc within those five, forcing a seventh member of \(F_x\). For at most four successors their induced graph is acyclic, and a sink gives \(|F_x|\ge1+r_x+2\).

**At most one vertex of \(T\) sends any arc into \(S\).** Otherwise let distinct \(y,y'\in T\) hit \(x,z\in U\), possibly \(x=z\). Every vertex of \(F_x\cap F_z\) misses both \(y,y'\), hence has internal degree at least three. If either ball has size six it contains every high. The other center then has degree three and its ball also has size six. Both balls equal the set of highs, and every member has degree at least three. But a sink among the three successors of \(x\) has at most two available targets in \(F_x\), which contains all its internal successors. If both balls have size five, both centers have degree two and are outside the intersection. The intersection has size at least four, so both successors of \(x\) lie in it. A sink of that pair has only two available targets in \(F_x\), again impossible.

A vertex of internal outdegree at most one in \(T\) gives \(|K|\ge d-1\). For any low \(v\in S\) let \(x\) be its unique internal successor. Since \(O_v=T\sqcup\{x\}\), taking the union of the successors of \(T\) and \(x\) gives exactly
\[
 d\ \ge s^+(v)=|K|-\mathbf1[x\in U]+|(O_x\cap S)\setminus U|.             \tag{1}
\]
If \(x\in U\), the root lemma at \(v\to x\) finds a low at distance exactly three from \(x\) since \(F_x\) is all high. The first step on that path lies outside \(U\). Hence (1) gives \(|K|\le d\) in every case.

Assume \(|K|=d\). If \(U\) is empty, (1) fails since \(r_x\ge1\). If \(U=\{z\}\), no low can have successor \(z\), as \(z\) has at least two internal successors outside \(U\). But then (1) forces every low's successor \(x\) to have \(O_x\cap S=\{z\}\), making \(x\) a low with successor \(z\). Thus \(|U|\ge2\), and necessarily \(|S|=d=8\).

Only one \(y\in T\) hits \(S\). Each of the six vertices in \(T\setminus\{y\}\) can send at most \(|K\setminus U|\le d-2\) arcs outside \(T\), so has at least two successors in \(T\), at least one among the six. By the counting lemma at least four have exactly one successor among the six. All four send an arc to \(y\). For \(y\to x\) with \(x\in U\), none of these four can be hit by \(x\), by exclusion of directed triangles. Yet \(x\) misses only \(r_x-1\le2\) members of \(T\). This contradiction proves the claim.

### 1.3 [PROVED] Completion of Theorem 1

Set \(S_0=O_u,\ S_{i+1}=O(S_i)\setminus S_i\). The claim gives \(|S_i|=d-1\) for all \(i\ge1\). Let \(e_i\) count internal arcs. For \(i\ge1\), counting arcs into \(S_{i+1}\) gives
\[
 d(d-1)-e_i+e_{i+1}\le d(d-1).
\]
Choose an index \(i\ge1\) minimizing \(e_i\). Equality holds from there on. All incoming arcs of each layer after that index come from itself or its predecessor. Each vertex has an internal predecessor since the previous layer has only \(d-1\) members. It also has an internal successor.

For any vertex \(x\) of such a layer choose three successive internal predecessors \(p_3\to p_2\to p_1\to x\). By QFree(4) the four vertices are distinct and none is an out-neighbor of \(x\). Thus \(x\) has at most \((d-1)-4=d-5\) internal successors. It therefore hits at least five members of the next layer, including a low by the counting lemma.

Five consecutive sufficiently late layers are pairwise disjoint. Consecutive ones are disjoint by definition. An overlap at distance \(k=2,3,4\) gives a closed walk of length \(k\), from the shared vertex to a low in the next layer, then through successive lows, and finally to the shared vertex. Thus \(n\ge5(d-1)>4d\), a contradiction. The bounds are sharp. On \(\mathbb Z/(4d+1)\) use steps \(1,\ldots,d\), whose sums in one through four steps are positive and at most \(4d\).

This argument uses the contradictory order bound to cap **every** \(s^+\). It does not prove EQC2 or BHall for these degrees at larger orders. **[OBSTRUCTION]** At degree nine the initial small-graph lemma cannot simply be extended. The step set \(\{1,2\}\) modulo nine has minimum outdegree two and girth five, since four steps sum to at most eight and \(2+2+2+2+1=9\).

## 2. [PROVED] Two uniform half-split results

### 2.1 [PROVED] C3-NA and vertex transitivity

The expansion argument below specializes [Hamidoune, Extensions of the Moser–Scherck–Kemperman–Wehn Theorem, §§4–5](https://arxiv.org/abs/0902.1680) to finite oriented graphs. The application to both local Hall tests requires no commutativity.

**Theorem 2.** Every finite vertex-transitive oriented graph satisfies
\[
 \forall S\subseteq O_x,\quad |O(S)\setminus O_x|\ge |S|,
 \qquad
 \forall T\subseteq I_x,\quad |I(T)\setminus I_x|\ge |T|.          \tag{2}
\]
It satisfies S1-C1 with capacity \(1/2\) on each side of every cell. On a finite group, for any \(D\cap D^{-1}=\varnothing\) and \(S\subseteq D\), both \(|DS\setminus D|\) and \(|SD\setminus D|\) are at least \(|S|\).

**Proof.** Write \(\Gamma(S)=S\cup O(S)\) and \(b(S)=|\Gamma(S)|-|S|\). This function is submodular since \(\Gamma\) preserves unions and \(\Gamma(X\cap Y)\subseteq\Gamma(X)\cap\Gamma(Y)\). An \(x\)-set contains \(x\) and avoids \(I_x\). The minimum of \(b\) on these sets is attained on a unique inclusion-smallest set \(K_x\), since intersecting two minimizers again gives a minimizer by submodularity. Automorphisms carry these smallest minimizers to one another, so their sizes agree.

Mark \(x\to y\) if \(y\in K_x\). For a marked \(y\to x\), suppose \(y\notin\Gamma(K_x)\). Then \(K_x\cup K_y\) is a \(y\)-set and \(K_x\cap K_y\) an \(x\)-set. Submodularity and minimality force equality in both minima, so \(K_x\subseteq K_y\). Equal sizes imply equality, impossible because \(y\in I_x\) and \(y\in K_y\). Thus every marked predecessor of \(x\) lies in \(\Gamma(K_x)\setminus K_x\) and outside \(O_x\). The unmarked successors also lie in that boundary. The marked relation is vertex-transitive, so its constant in- and outdegrees agree by counting arcs. Consequently \(b(K_x)\ge |O_x|\).

Take the \(x\)-set \(\{x\}\cup S\), using orientation. Its boundary has size \(|O_x|-|S|+|O(S)\setminus O_x|\). This proves (2) forward. Apply the proof to the reverse graph for the other direction. Since \(S\subseteq O_x\), we have \(|S\cup O(S)|\ge2|S|\), and likewise for columns. Thus the constant half split meets every row and column inequality. The demand of any collection is bounded by half the sum of its row and column hull sizes. Vertex transitivity implies double regularity.

For edges \(g\to gd\) with \(d\in D\), left translations act transitively. At the identity the forward test gives \(SD\). The backward test on \(S^{-1}\subseteq D^{-1}\), followed by inversion, gives \(DS\). The empty case is immediate.

**Algebraic and CH consequences.** Over any field let \(B\) have independent variables in arc positions and zeros elsewhere. For each \(j\), (2) gives a matching from \(I_j\) into its predecessors outside \(I_j\). Indeed, induct on the number of sources. Match a proper nonempty subset with exactly as many neighbors first, then delete its neighbors and apply the union inequality to the rest. If no such subset exists, match one source arbitrarily, since each nonempty proper subset had a unit of slack. The empty and singleton cases are immediate. Hence \(B[V\setminus I_j,I_j]\) has full column rank. The matched square minor has a monomial with coefficient \(1\) or \(-1\) that no other permutation uses. Thus arc-supported \(P,Q\) with \(P+(I+B)Q=0\) vanish, by reading column \(j\) outside \(I_j\). A nonzero maximal minor at \(t=0\) proves injectivity of \(P(I+tB)+(I+B)Q\) over the rational function field, and then of the independent-parameter operator by specialization. The column argument also kills 3A-C1c kernels in this class.

For QFree(4) the two balls in opposite directions are disjoint off the diagonal, so \(2nd\le |H_2|\le n(n-1)/2\). For \(n>0\) this gives \(4d+1\le n\). Averaging \(x_i+4x(O_i)\) over all vertices gives \((1+4d)/n\le1\) for every probability vector, in particular the positive-weight row conclusion. The quadratic conclusion at uniform weights is the same inequality. This does not establish the quadratic inequality at arbitrary subgraph-supported Eulerian weights.

### 2.2 [PROVED] S1-C1 for TT-free graphs without degree assumptions

**Theorem 3.** Every TT-free oriented graph admits the uniform-demand half-nonarc split.

For an arc \(i\to j\) put \(a=m_i/d_i^+\), \(b=m_j/d_j^-\). Send
\[
 p=\min(a,d_j^+/(2d_i^+)),\qquad q=\min(b,d_i^-/(2d_j^-))
\]
from its two copies uniformly to the cells through \(O_j\) and \(I_i\), respectively, and the remainders to the arc itself. An empty destination set receives zero. Every two-step cell is a non-arc. Each such cell in row \(i\) receives at most \(d_i^+\) contributions of at most \(1/(2d_i^+)\) from the row side, and dually for the column side. The two untruncated bounds sum to at least
\(\sqrt{d_j^+d_i^-/(d_i^+d_j^-)}\ge\sqrt{ab}\ge a+b-1\).
Here \(\sqrt{ab}\ge\min(a,b)\) and \(\max(a,b)\le1\). If either truncation binds, that term alone is at least \(a+b-1\). Hence \(a+b-p-q\le1\), as required.

## 3. [PROVED] All ranks for 3A-C1b

Write \(K=\mathbb k(B)\) with all arc entries algebraically independent over an arbitrary field \(\mathbb k\) and other entries zero. The coefficient field may be extended. This section does not require a Jordan form or a bound on the nilpotent index.

### 3.1 [PROVED] A degree bound for the whole chain

**Lemma 4.** Suppose \(u\ne0,\ B^k u=0\) for a positive integer \(k\). Put \(S=\operatorname{supp}u\) and \(W=\bigcup_{a=0}^{k-1}\operatorname{supp}(B^a u)\). Then some \(v\in W\) has \(d_v^-<|S|\).

**Proof.** The specialization adapts the evaluation method of [the earlier Sylvester report, §3.1](../astra_ch_closure_sylvester/report.md). Fix \(S,W,k\) and \(s=|S|>0\). With unknown \(z\) supported in \(S\), impose
\[
 (B^a z)_{V\setminus W}=0\quad(0\le a<k),\qquad B^k z=0.       \tag{3}
\]
This is a finite matrix with \(s\) columns and polynomial entries in the arc variables. Suppose all \(v\in W\) have at least \(s\) predecessors.

Take an \(s\times n\) matrix \(C\) whose every \(s\) columns are independent, for example \(C_{a i}=\alpha_i^a\) for \(0\le a<s\) over a field of distinct indeterminates. Any \(s\) selected columns are independent because a polynomial of degree less than \(s\) vanishing at those \(s\) points is zero. For each \(v\in W\) choose \(s\) predecessors \(J_v\), and specialize column \(v\) of \(B\) to zero outside \(J_v\) and to \(C_{:,J_v}^{-1}C_{:,v}\) there. Set other columns to zero. This single arc-supported matrix \(B_*\) satisfies
\[
       CB_*z'=Cz'\quad\text{for every }z'\text{ supported in }W.
\]
For any solution of (3) at this specialization, iteration gives \(Cz=CB_*^kz=0\), so \(z=0\) by independence on \(S\). Thus a maximal minor of (3) specializes to a nonzero value. This polynomial minor is nonzero generically in every base characteristic and stays nonzero under field extension. This contradicts the original solution \(u\). Only the coefficient matrix was specialized. No evaluation of a rationally varying kernel vector was assumed. ∎

### 3.2 [PROVED] The all-rank conclusion

**Theorem 5.** Let the graph be Eulerian, even allowing opposite arcs. For an indeterminate \(t\) over \(K\), the only arc-supported solution of \(BP=tPB\) is zero. The same holds for \(B_XP=PB_Y\) with independent generic arc matrices.

Work first over \(K(t)\). Clear denominators to obtain \(P(t)=\sum_{a=0}^h t^aP_a\). Comparing coefficients gives \(BP_a=P_{a-1}B\) with missing coefficients zero, including \(P_h B=0\). Iteration gives \(B^{h+1}P(t)=0\) and \(P(t)B^{h+1}=0\), the latter also following from the original equation and \(t\ne0\).

Suppose \(P(t)\ne0\). Among **all** its active rows and columns choose an index of smallest common degree \(d\). If this is a column \(j\), its vector \(u\) is supported on at most \(d\) predecessors. Every iterate \(B^a u\) is supported among active rows, since \(B^aP=t^aPB^a\). All these rows have indegree at least \(d\), contradicting Lemma 4. If the minimum occurs at a row, transpose and use \(B^\top P^\top=t^{-1}P^\top B^\top\) in the reversed graph. This proves the scaled assertion. A full-column-rank minor remains nonzero over any extension. In the independent system the specialization \(B_X=B,\ B_Y=tB\) gives the scaled system, so the same minor certifies the independent assertion.

**Corollary 5.1.** On every TT-free Eulerian oriented graph the operator
\[
        (P,Q)\longmapsto P(I+tB)+(I+B)Q
\]
is injective on arc-supported pairs, in every characteristic. On arc positions both two-step products vanish, so \(P+Q=0\). The remaining equation is Theorem 5. Injectivity with independent generic arc matrices follows by specialization. Independent generic diagonals may also be used since specializing them to one recovers this full minor.

This proves both all-rank commutant conclusions sought in B1 and B2 directly. It establishes no general dimension estimate for the proposed nilpotent-cone intersection. With transitive triangles the step \(Q=-P\) is unavailable, so the corollary is not the full unrestricted Sylvester assertion.

### 3.3 [OBSTRUCTION] Why the terminal-support conjecture cannot replace Lemma 4

For every \(L\ge2\) take core vertices \(0,\ldots,L-1\), a root \(r=L\) and vertices \(r+1,\ldots,r+L\). Use arcs
\[
 i\to (i+1)\bmod L,\quad i\to r\quad(0\le i<L),\qquad
 r+j\to r+j+1\quad(0\le j<L).
\]
The matrix convention is \(B_{ij}\) on \(i\to j\), acting on columns. Let \(\beta\) be the product of the core-cycle variables, \(\gamma\) the product of the tail variables, and \(z=Be_r\). On the core \(B^L=\beta I\), and \(B^L e_{r+L}=\gamma e_r\). Consequently
\[
 u=\gamma e_r-\beta e_{r+L},\qquad
 B^L u=\gamma(B^{L-1}z-\beta e_r),\qquad B^{L+1}u=0.
\]
The terminal support consists of the whole core and the root, with predecessor set exactly the core. Each core coordinate is one nonzero monomial. The claimed bound would give \(L\le2-1\). For \(L=2\) this is a five-vertex, six-arc example with a digon. For \(L\ge3\) it is oriented of girth \(L\), including QFree(4) for \(L\ge5\). These graphs are not Eulerian. They refute the arbitrary-digraph statement of C3-SS, leaving its Eulerian restriction undecided. Theorem 5 only needs a low-degree vertex somewhere in the entire chain.

## 4. [PROVED] 3A-C1c at rank two, with the same matrix on both sides

**Theorem 6.** On any Eulerian oriented graph let \(B\) be the generic arc matrix over any base field, as in §3. Suppose
\[
 \operatorname{supp}Z,\ \operatorname{supp}(BZ),\ \operatorname{supp}(ZB)
       \ \subseteq A .
\]
Then \(\operatorname{rank}Z\ne2\). The proof includes arbitrary nonrectangular rank-two supports.

The geometric count in §4.1 is the rank-two argument of [the earlier independent-matrix report, §§1.1–1.3](../astra_ch_closure_sylvester/report.md), reproduced for completeness. The issue for 3A-C1c is that the off-diagonal entries of the two matrices coincide. Sections 4.2–4.3 account for that dependence.

Assume rank two and factor \(Z=UV^\top\) with both factors of column rank two. Here \(V\) denotes a factor, and the vertex set is understood. Adjoin two diagonals \(D_1,D_2\) with fresh algebraically independent entries, also independent over the field of the solution. Put
\[
 X=D_1+B,\qquad Y=D_2+B,\qquad C=XU,\qquad D=Y^\top V.
\]
All principal submatrices of \(X,Y\) are invertible by the diagonal monomial. Both \(CV^\top\) and \(UD^\top\) are arc-supported, because diagonal multiplication preserves the support of \(Z\). Denote the nonzero row sets of \(U,V,C,D\) by \(I,J,R,S\), respectively. For \(U,C\) label each nonzero row by the line it spans. For \(V,D\) use the line annihilated by its row. The two sides of a pairing give zero exactly when their labels agree. Use \(\mathcal U,\mathcal V,\mathcal C,\mathcal D\) for the four sets of labels and \(K_0\) for the size of their union.

Let
\[
 L_X=\sum_i\operatorname{rank} U_{\{i\}\cup O_i},\qquad
 L_Y=\sum_j\operatorname{rank} V_{\{j\}\cup I_j},\qquad
 M=|I|+|J|+|R|+|S|.
\]
Matrix subscripts here select rows.

### 4.1 [PROVED] The line count

We prove
\[
               L_X+L_Y\ge M+K_0-4 .                               \tag{4}
\]
For any nonempty vertex set \(H\) sending all arcs to a set \(T\), these sets are disjoint by looplessness. Eulerianity gives
\[
 |H||T|\le e(H,\bar H)=e(\bar H,H)\le |H|\,|\partial^-H|,
 \qquad \partial^-H=I(H)\setminus H.                              \tag{5}
\]
Write \(i=|I|,\ s=|S|,\ k=|\mathcal U|,\ l=|\mathcal D|\), with \(k,l\ge2\). For a label \(a\) use \(I_a,S_a\) for the corresponding classes, empty if absent. Put \(F_0=\mathcal U\setminus(\mathcal C\cup\mathcal D)\) and \(u=|F_0|\). Each \(I_a\) sends all arcs to \(S\setminus S_a\) by the support of \(UD^\top\). On \(I\cap S\) the two labels of each vertex agree, and only one label occurs there, since different labels would give opposite arcs.

Call a vertex mixed if its closed out-neighborhood meets at least two \(I\)-classes. Let \(b=|\partial^-I|\), let \(e\) count mixed vertices outside \(I\), and let \(b_a\) count exterior predecessors meeting only class \(a\). Let \(c_a\) count mixed vertices in \(I_a\) and \(c=\sum c_a\). Ranks are zero, one or two, hence
\[
 b=e+\sum b_a,\quad L_X=i+b+e+c,\qquad \Delta_X:=L_X-i-s=b+e+c-s.
\]
For \(a\in F_0\) one has \(c_a\ge1\). Otherwise \(C_{I_a}=X[I_a,I_a]U_{I_a}\ne0\) by principal invertibility, and a nonzero row has label \(a\), impossible.

Each member of \(I\) hits at least \(l-2\) vertices of \(S\setminus I\), losing at most its own label and the overlap label. Some member hits at least \(l-1\), using a member of the overlap if it exists. Counting the cut gives \(bi\ge e(I,\bar I)>(l-2)i\), hence \(b\ge l-1\). Applying (5) to \(I_a\) yields
\[
 s-|S_a|\le|\partial^- I_a|\le e+b_a+c-c_a .
\]
Indeed a predecessor in another \(I\)-class is mixed. Summing these inequalities and using \(E_0=|S\setminus\bigcup_{a\in\mathcal U}S_a|\ge l-k+u\) gives
\[
 (k-1)\Delta_X\ge(k-2)b+E_0\ge(k-1)(l-2)+u.
\]
For \(u=0,1\), integrality gives \(\Delta_X\ge l-2+u\).

For \(u\ge2\), put \(x_a=|I_a|/i\). Every member of \(I_a\) for \(a\in F_0\) hits all of \(S\), hence at least \(l-1\) exterior vertices. On the incoming cut each of the \(b_a\) single-class predecessors misses \(i-|I_a|\) possible targets. Comparing cuts and dividing by \(i\) gives
\[
 b\ge l-2+\sum_{a\in F_0}(x_a+b_a(1-x_a)).
\]
For any nonempty \(G\subseteq F_0\), apply (5) to \(\bigcup_{a\in G}I_a\) sending to all of \(S\). Its exterior predecessors number at most \(e+\sum_{a\in G} b_a+c-\sum_{a\in G}c_a\), so
\[
 \Delta_X\ge b+\sum_{a\in G}(c_a-b_a).
\]
If any \(b_a=0\) on \(F_0\), take \(G\) to be all those labels. Each other label contributes at least one in the bound for \(b\), and each label in \(G\) contributes at least one in the second bound. Otherwise put \(p=\min_{a\in F_0}b_a\ge1\). Since \(\sum_{F_0}x_a\le1\), one has \(b\ge l-2+u+(p-1)(u-1)\). Taking a singleton attaining \(p\) gives \(\Delta_X\ge b+1-p\ge l-2+u\).

Repeat in the reverse graph with \(V,D\) in the roles of \(U,C\), and \(U,C\) in the roles of \(V,D\). The labels are transformed by the same annihilator bijection. Thus
\[
 \Delta_Y=L_Y-|J|-|R|\ge|\mathcal C|-2+
                 |\mathcal V\setminus(\mathcal C\cup\mathcal D)|.
\]
Adding gives (4), because \(|\mathcal C|+|\mathcal D|\) counts at least their union, and the two remaining terms cover all other labels.

### 4.2 [PROVED] The loss from sharing the off-diagonal variables

Make two independent rows of \(U\) equal to the coordinate vectors by a basis change \(U\mapsto UG,\ V\mapsto VG^{-\top}\), with \(C,D\) changed accordingly. Scale \(V,D\) together to fix one nonzero coordinate of \(V\) to one. This only scales the proposed solution. Let \(F=\mathbb k(U,V,C,D)\). Regard
\[
               XU=C,\qquad Y^\top V=D                            \tag{6}
\]
as affine linear equations with coefficients in \(F\) on the \(N=2n+|A|\) entry slots. Their actual values are algebraically independent over \(\mathbb k\) and may be dependent over \(F\). Separately their ranks are \(L_X,L_Y\) since each row uses a disjoint block within that system.

Form a bipartite graph with left copy \(J\) and right copy \(I\), joining \(i\) on the left to \(j\) on the right if \(i\to j\). Only its edges can have nonzero coefficients in both systems. For every edge, \(Z_{ji}=0\) by orientation, so \(V_i\) and \(U_j\) have the same label. Each component containing an edge is therefore monochromatic. Let \(h\) count such components having **no** left vertex in \(I\) and **no** right vertex in \(J\).

The intersection of the two coefficient row spaces has dimension at most \(h\). To see this, fix a component and representatives \(p,q\) of its primal and annihilating directions. Write \(U_j=u_jp,\ V_i=v_iq\) with \(u_j,v_i\ne0\). On its edges a common coefficient vector must have entries
\[
                \lambda_i u_j=\mu_j v_i ,
\]
because each linear combination at row \(i\) of the first system acts by one functional on all adjacent \(U_j\), and likewise at \(j\) on the other side. Thus \(\lambda_i/v_i=\mu_j/u_j\) is constant on the component. If \(i\) also belongs to \(I\), then \(U_i\) has this label by \(Z_{ii}=0\). The first functional must kill \(U_i\), because the first diagonal variable is absent from the second system. Hence \(\lambda_i=0\). A right vertex also in \(J\) gives the dual conclusion. Such a component contributes nothing. All other components contribute at most one dimension each, proving the bound.

The joint coefficient rank is at least \(L_X+L_Y-h\). Elimination in (6) now expresses that many pivot variables over \(F\) and the remaining variables. The \(N\) original variables are algebraically independent over \(\mathbb k\), so
\[
             \operatorname{trdeg}_{\mathbb k} F\ge L_X+L_Y-h .       \tag{7}
\]
This argument remains valid if the proposed solution is over a field extension.

### 4.3 [PROVED] Recovering one free parameter per component

In a component counted by \(h\), write \(L,H\) for its left and right vertex sets. There is no diagonal contribution to \(C_i\) for \(i\in L\) or \(D_j\) for \(j\in H\). Every relevant neighbor is already in this component. Therefore \(C_i=c_ip,\ D_j=d_jq\) there, allowing zero amplitudes. With \(T=B[L,H]\) this says
\[
 c=Tu,\qquad d=T^\top v,\qquad
                  \sum_{i\in L}v_ic_i=\sum_{j\in H}u_jd_j .        \tag{8}
\]
At least one of \(c,d\) is nonzero. Otherwise \(T\) has full-support right and left null vectors. Choose an edge \(ij\) in the component. The left relation allows deletion of row \(i\) without losing rank. The right relation still allows deletion of column \(j\) without losing rank. Border a remaining maximal nonzero minor (possibly the empty minor) by that row and column. The coefficient of the independent variable \(B_{ij}\) is the smaller determinant up to sign, so this larger determinant cannot vanish. This contradicts maximality.

The normalized factors need at most \(K_0-2\) parameters for their labels. Two are fixed, and any other line is represented by \((1,t)\) or \((0,1)\), with annihilator \((-t,1)\) or \((1,0)\). They need at most \(M-3\) amplitudes since the two \(U\)-rows and one \(V\)-coordinate were fixed. In each component choose one nonzero \(C\)- or \(D\)-amplitude and recover it using (8). Its coefficient is nonzero, and the equations for distinct components use disjoint such amplitudes. This saves \(h\) generators. Hence
\[
 \operatorname{trdeg}_{\mathbb k}F\le M+K_0-5-h
    < M+K_0-4-h\le L_X+L_Y-h ,
\]
contradicting (7). This proves Theorem 6. The argument uses the rank-two fact that annihilation determines a unique line. In higher rank a shared edge need not equate two labels.

### 4.4 [OPEN] Remaining detuning gap

Theorem 6 concerns an arc-supported \(Z\) with both products arc-supported. It does not apply to every coefficient of a positive-degree polynomial solution with \((I+B)Z(t)\) and \(Z(t)(I+tB)\) arc-supported. Interior coefficients need not even be arc-supported. No bound on the degree of such a solution or general vanishing theorem for it is claimed.

## 5. [OBSTRUCTION] Every proposed clause of S1-C2 fails

Weighted tournament M-EQC2 is already an inherited theorem, [weighted_meqc2_all_tournaments](../../../LeanCH/DATG/ClosureReductions.lean#L4761). An earlier [score-peeling report, §1](../astra_wave10_v11_strategy/report.md) even records a nine-vertex failure of the proposed contraction. The examples below also decide both split inequalities.

For odd \(s\) let \(R_s\) be the regular tournament on \(\mathbb Z/s\) with steps \(1,\ldots,(s-1)/2\). Use five pieces of sizes \(a,b,c,d,e\). Write
\[
 A_0=(R_a\to R_b),\qquad B_0=(R_c\to R_d),\qquad C_0=R_e,
 \qquad A_0\to B_0\to C_0\to A_0 ,
\]
where each arrow between blocks includes all arcs in that direction. Write \(x_i=d_i^+-d_i^-\), \(V_+=\{i:x_i\ge0\},\ V_-=\{i:x_i<0\},\ h=\sum_i(x_i)_+\). The dominance order \(P\) comprises the arcs \(i\to j\) with \(O_j\subseteq O_i\), equivalently those in no directed triangle.

There are exactly two complete joins in \(P\), from the first piece to the second and from the third to the fourth. Indeed an outer arc closes through the third outer block. Inside a regular tournament dominance is impossible because it would force a strict score gap. An internal join has no return in two steps because the pieces face the exterior identically and all join arcs point forward. Thus \(|P|=ab+cd,\ L_1(P)=2(ab+cd)\). The scores are
\[
 (b+c+d-e,\ -a+c+d-e,\ d+e-a-b,\ -c+e-a-b,\ a+b-c-d).
\]

| Sizes | Scores | \(L_1(P)\) | \(L_1(T)=2h\) | \(\lvert P_{\rm cross}\rvert\) | \(\lvert P_{++}\rvert+\lvert P_{--}\rvert\) |
|---|---|---:|---:|---:|---:|
| \(3,3,5,1,5\) | \(4,-2,0,-6,0\) | 28 | 24 | 14 | 0 |
| \(5,7,9,3,7\) | \(12,0,-2,-14,0\) | 124 | 120 | 0 | 62 |

The first has \(14>12=h\), refuting (I). It has 20 reverse cut arcs \(R\) and only 18 nondominating forward cut arcs \(N\). In fact \(|N|-|R|=h-|P_{\rm cross}|\) by summing scores on \(V_+\). Even a complete bipartite graph could not match \(R\) into \(N\). The second has \(62>60=h\), refuting (II). Both violate the contraction. Both obey the actual inequality \(|P|\le L_1(T)\), and both pass the stronger half-uniform flow test.

The gaps need not be small. For odd \(p\ge3,\ q=p^2\), use \((p,q,q,p,q+\delta)\) with \(\delta=2\) or \(-2\). The scores are \(p+q-\delta,-\delta,\delta,-(p+q-\delta),0\). All \(2pq\) dominance pairs cross for \(+2\) and all stay within a side for \(-2\). Since \(h=p(p+q-\delta)+2q\), the offending ratio \(2pq/h\) tends to two in either case.

## 6. [PROVED] Exact finite checks and scope

Run from this directory with Python 3.10 or newer, with assertions enabled.

~~~sh
python3 -B -W error verify_astra_c4_slot1.py
~~~

The run exited **0** with **zero warnings**. The script imports only the standard library. It uses integer residual capacities, exact fractions, formal integer monomials and prime-field elimination. Pseudorandom inputs are seeded. Counts below are per suite, with no claim of disjointness between suites.

### 6.1 [PROVED] Adversarial S1-C1 sweep

For each arc copy, the source capacity is its uniform demand, then that copy can send its entire demand to each allowed sink. Use one common sink per arc and two side-specific sinks per non-arc. Multiply by the least common multiple of 2 and all positive degrees. Saturating all source edges is exactly a feasible half-uniform allocation. This verifies the stronger demand variant on each tested graph. The flow routine is adapted from Cycle 3 Slot 1. Graph generation, scaling, tables and the checks below are local to this script.

| Graph family | Distinct labeled inputs in sweep | Unscaled demand | Failures |
|---|---:|---:|---:|
| Tournaments, 16 at each order 5 through 25 with four reversal biases | 336 | 53,020 | 0 |
| Dense tournament substitutions | 31 | 9,418 | 0 |
| Asymmetric five-block substitutions | 32 | 20,870 | 0 |
| Irregular Eulerian graphs of exact girth five, orders 14 through 35 | 64 | 5,748 | 0 |
| \(D21(2,9),D21(3,13),D21(4,17)\), all exact girth five | 3 | 7,672 | 0 |
| Lift TT with \((k,h)=(4,12),(5,15)\) | 2 | 4,320 | 0 |
| **Total** | **468** | **101,048** | **0** |

The 17- and 31-vertex counterexamples in §5 are two additional flow calls. Separately the script checks the explicit split of Theorem 3 on **9,735** TT-free graphs with **46,720** arc occurrences, filtering all \(3^{10}=59,049\) orientations with missing edges allowed on five labeled vertices.

### 6.2 [PROVED] Other exact checks

| Check | Count and verdict |
|---|---|
| Theorem 1, fixed shortest cycle and all possible exterior arcs | 1, 52 and 6,953 admissible configurations of orders 5, 6 and 7. Maximum high counts 0, 2 and 4. These are anchored configurations, not isomorphism counts. |
| Root lemma after pruning | 16 patterns through the edges leaving levels 0, 1, 2 up to naming newly discovered vertices. All use seven vertices and have at least five vertices through level two. |
| Regular sharpness | Both circulants at orders 29 and 33 have the claimed degrees and girth five. |
| C3-NA on \(S_4\) | 2,186 nonempty inverse-disjoint sets \(D\), of which 2,172 contain a noncommuting pair. All 75,938 nonempty \((D,S)\) choices with \(S\subseteq D\) pass in both orders, giving 151,876 inequalities. There are seven inverse pairs of distinct elements, giving \(3^7-1\) and \(5^7-3^7\) choices respectively. |
| Lemma 4 | 1,464 specialized columns verified by Lagrange interpolation modulo 1009, including reverse graphs. |
| C3-SS | 15 exact polynomial counterexamples for \(L=2,\ldots,16\), with surviving coefficients \(\pm1\). |
| Theorem 6 component calculation | All 511 nonempty bipartite masks on \(3+3\) labeled vertices. The local map \(T\mapsto(Tu,T^\top v)\) has rank equal to the number of incident vertices minus the number of nonempty components for the chosen nonzero amplitudes modulo 1009. Each component identity is also checked over the integers. |
| Four algebraic maps | 260 graph instances, 3,411 arc occurrences per prime. For each of 1009 and 1,000,003, all 1,040 graph/map pairs have full-column-rank certificates. There were 2,084 map evaluations to obtain 2,080 certificates. |

The algebraic list comprises 13 two-strand chains closing through a singleton, nine regular tournaments, three layered graphs, 17 generated Eulerian graphs and all 218 nonempty labeled Eulerian oriented graphs on five vertices. The four maps in order are \(BP-tPB\), \(B_XP-PB_Y\), the pair of off-arc restrictions of \(BZ,ZB\), and \(P(I+tB)+(I+B)Q\). **One first evaluation modulo 1009 had nullities \((1,0,0,1)\)**. A second deterministic evaluation on that same graph had full rank in all four maps. All first evaluations modulo 1,000,003 had full rank. A nonzero minor at one specialization proves generic nonvanishing for that graph and characteristic. A singular evaluation alone cannot refute it. No finite suite proves an unrestricted assertion.

## 7. Lean formalization and remaining frontier

* **[PROVED] Theorem 1** is a finite-set proof. In [SixRegularCH4AndBHall.lean](../../../LeanCH/DATG/SixRegularCH4AndBHall.lean#L2039) the degree-six theorem goes through EQC2. For degrees seven and eight use a direct contradiction from \(n\le4d\). Package the counting lemma on arbitrary subsets, the pruned root lemma, then the identity (1) and propagation. Define the layers by natural-number recursion, take a least attained internal arc count, and use disjointness for offsets one to four. The only small-cycle cases have at most two vertices outside a shortest cycle. No enumeration oracle is required.
* **[PROVED] Theorems 2 and 3** use the [capacity split](../../../LeanCH/DATG/SixRegularCH4AndBHall.lean#L241) and the [local predicates](../../../LeanCH/DATG/SixRegularCH4AndBHall.lean#L939). For Theorem 2 use automorphism transport of the finite intersection of minimizers. For Theorem 3 sum the displayed allocations over copies whose full stars lie in a given \(W\). Uniform bounds imply the truncated demands as in the conventions.
* **[PROVED] Theorem 5** needs a generic-rank specialization lemma for the stacked matrix (3), beyond the existing single-submatrix matching lemma. A matrix of independent variables can replace the Vandermonde matrix. Use injectivity on every \(s\)-column restriction, specialize once per fixed \(S,W,k\), then use the [TT-free reduction](../../../LeanCH/DATG/BHallAndDetuning.lean#L1275). No transcendence-degree or nilpotent-variety infrastructure is needed here.
* **[PROVED] Theorem 6** needs more infrastructure. Separate the finite label and cut count, the shared row-space intersection, the bordered minor and the field-generator bounds. The unknown amplitudes eliminated in (8) must be drawn from \(C,D\), leaving the normalizations in \(U,V\) intact.
* **[CONJECTURE]** General S1-C1 remains a conjecture. **[OPEN]** This report supplies neither the unrestricted Eulerian QFree(4) hypothesis of [the weighted bridge](../../../LeanCH/DATG/BHallAndDetuning.lean#L157) nor the unrestricted oriented-graph BM hypothesis of [the M-EQC2 bridge](../../../LeanCH/DATG/BHallAndDetuning.lean#L171). The regular argument stops before degree nine. Neither the nilpotent-cone dimension bound nor positive-degree detuning with arbitrary transitive triangles follows from the matrix proofs.

No Lean or Lake command was run. No Colab session was launched.

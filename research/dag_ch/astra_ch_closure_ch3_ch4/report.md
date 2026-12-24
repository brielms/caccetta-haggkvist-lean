# The midpoint intersection fails at arbitrarily large girth

**[OBSTRUCTION]** There is a 16-vertex graph of girth five on which PB(2) and \(M(c)\) have **no common dual for any real \(c\ge 1/2\)**. Each game separately has a strict dual throughout that range. At \(c=1\) every single-vertex deletion has a common dual. The obstruction lifts to arbitrarily large girth.

**[PROVED]** Failure of either universal pure game is equivalent to an **unweighted** example with \(M(c)\mathbf1=2e_r\) at a single vertex \(r\). At \(c=1\) require \(\det M(c)\ne0\) as well. At \(c=3/2\) no rank hypothesis is needed. Section 4 gives the reductions and §5 gives a simultaneous signed cut criterion.

**[CONJECTURE]** Unrestricted CH(3) and CH(4) remain unproved here. The obstruction concerns sharing a dual. Both pure games and both CH statements survive it.

[Exact verifier](verify_ch3_ch4.py) · [Wave 10, E–G](../astra_wave10_v11_strategy/report.md) · [Carbon, v11-T3](../carbon_wave10_v11_strategy/report.md) · [Gate A](../colab_ch_closure_gates/gate_a.log)

## 1. Notation and the two implications [PROVED]

All graphs are finite and nonempty. QFree(\(Q\)) excludes directed cycles of lengths \(1,\ldots,Q\). Write \(A_{ij}=[i\to j]\) and \(H\) for the Boolean union of the positive one- and two-step relations. On the oriented domain its diagonal vanishes. Set
\[
 U=A-A^\top,\qquad E=A+A^\top-(H+H^\top)/2,\qquad M(c)=E+cU,
 \qquad P=2A-H^\top .
\]
A dual of \(L\) is a nonzero \(y\ge0\) with \(y^\top L\le0\). Unless specified, vectors need not be normalized. Write \(v(L)=\max_{x\in\Delta}\min_i(Lx)_i\), so a dual exists exactly when \(v(L)\le0\). A common dual tests both matrices on the left.

Put \(K_3=M(3/2)\) and \(K_4=2M(1)\). In QFree(3), \(H-A=N\) is supported on nonadjacent pairs, so
\(K_3=2A-A^\top-(N+N^\top)/2\ge I+3A-J\).
In QFree(4), opposite positive walks of length at most two would close a walk of length at most four, so \(H+H^\top\le J-I\) and \(K_4\ge I+4A-J\).
Thus nonpositivity on the corresponding class would give, for every \(w\ge0\), some \(i\) with
\(w_i+q(Aw)_i\le\sum_jw_j\). For unit weights this gives \(qd_{\min}^+\le n-1\).

## 2. Exact separation [OBSTRUCTION]

### The graph and a short integer check

Use residues modulo 16. Include \(i\to i+s\) exactly for the following steps.

| \(i\) | Allowed \(s\) |
|---|---|
| 0, 1 | 2, 3, 4 |
| 2 through 7 | 1, 2, 3, 4 |
| 8 through 11 | 1, 2, 3 |
| 12, 13 | 1, 2 |
| 14, 15 | 1, 2, 3, 4 |

There are 54 arcs and 109 ordered ball pairs. A cycle of length at most four would have to take step 4 four times, impossible since every residue class modulo 4 meets \(8,\ldots,11\). The walk \(0,4,8,11,14,0\) gives girth five.

The useful search family came from deleting consecutive step-one arcs in cyclic intervals. The parent of this example has the cyclic interval of steps \(1,\ldots,6\) modulo 27, with only \(0\to1,1\to2,2\to3\) deleted. The three missing short steps have no two-step replacements. The verifier gives a separator there as well. Restricting to the following list in order and **recomputing** the balls gives the graph above.
\[
 (0,1,2,5,6,7,8,11,12,13,14,17,19,20,23,26).
\]

For a word of length 16 form \(L(c)\) by taking column \(j\) of \(2P\) at a letter p and of \(2M(c)\) at a letter m. Read left to right from vertex 0. For the word **ppmmmppmmppmmppm** take
\[
 b=(352,7,281,468,424,211,176,368,114,374,281,214,226,642,301,710)^\top .
\]
Direct multiplication gives
\[
 L(1)b=(1,2,2,1,1,3,1,3,3,1,1,1,1,1,1,3)^\top .
\]
Any common dual would give a nonpositive scalar on the left and a strictly positive one on the right. This answers the midpoint question without relying on a solver tolerance.

**Exact optimum.** The integer vectors \(X,Y\) at the top of the verifier are positive, each of mass \(24681231\), and satisfy
\[
 L(1)X=L(1)^\top Y=7480\,\mathbf1,\quad
 (2P)^\top Y,\ (2M(1))^\top Y\le7480\,\mathbf1 .
\]
Splitting \(X\) by the word and using \(Y\) for the reverse bound gives
\[
 v([P\ \ M(1)])=\frac{3740}{24681231}.
\]
The midpoint average \(M(1)=(P+2A-H)/2\) therefore does not preserve compatibility with \(P\).

### Two polynomial certificates for all real parameters

For a chosen word let \(f_0(c)=\det L(c)\) and let \(f_{j+1}(c)\) be the determinant after replacing column \(j\) by \(\mathbf1\). Each polynomial has degree at most the number \(d\) of letters m, by multilinearity. In the first row of the table test \((1+z)^d f_i((1/2+2z)/(1+z))\). In the second test \(f_i(2+z)\). The counts include all 17 polynomials, padded to degree \(d\).

| Range | Word | \(d\) | Constant of transformed \(f_0\) | Negative coefficients | Zero coefficients |
|---|---|---:|---:|---:|---:|
| \(1/2\le c<2\) | ppmmmppmmppmmppm | 8 | −38912 | 153 | 0 |
| \(2\le c\) | mmpmmppmmmppmmmm | 11 | −216394464 | 193 | 11 |

**Finite proof.** In each row all 17 constant coefficients are strictly negative and every other coefficient is nonpositive. The verifier obtains the coefficients as follows.

1. At integers \(z=0,\ldots,d\), keep the p columns. In the first row use the m columns of \((1+z)(4A-H-H^\top)+(2z-1)U\). A replaced m column becomes \((1+z)\mathbf1\). In the second row use \(4A-H-H^\top+(2+2z)U\) and no extra column scaling.
2. Compute the 17 determinants by fraction-free elimination with row swaps, checking every division. For each table of values \(g(0),\ldots,g(d)\) expand
\[
 \sum_{r=0}^d\frac{\Delta^r g(0)}{r!}\prod_{s=0}^{r-1}(z-s).
\]
This agrees at all \(d+1\) nodes, hence identically by the degree bound. The code checks every coefficient sign.

For \(z\ge0\) all transformed determinants are strictly negative. The parametrizations cover the stated intervals, so Cramer's rule gives \(L(c)^{-1}\mathbf1>0\) throughout. This is a strict separator for every \(c\) in the requested range.

### Each individual game has a strict dual [PROVED]

The verifier lists integer vectors PB_DUAL, D1, D2, W and U0. The maximum entry of \((2P)^\top\mathrm{PB\_DUAL}\) is \(-2\). Against \(2M(c)\) the maximum scores of D1 at \(1/2,3/2\) are \(-7,-5\), and of D2 at \(3/2,3\) are \(-1,-1\). Use columnwise affinity between endpoints.

For \(c\ge3\) let \(w=W/4999,\ u=U0/11\). The exact tests give \(w^\top M(3)<0,\ u^\top U\le0,\ u^\top E+3w^\top U<0\). The last test has maximum \(-83\) after multiplication by \(2\cdot4999\cdot11\). For \(y=(3/c)w+(1-3/c)u\),
\[
 y^\top M(c)=(3/c)w^\top M(3)+(1-3/c)(u^\top E+3w^\top U)+(c-3)u^\top U<0 .
\]
Thus both separate values are strictly negative even where the concatenation is strictly positive.

### Arbitrarily large girth [PROVED]

Repeat the step table modulo \(16h\), using the source index modulo 16. Every displacement of a positive walk of length at most two lies in \(1,\ldots,8\). Two such displacements agree modulo 16 only if equal. Each base walk lifts from a prescribed start, or backwards from a prescribed end. Consequently projection is a bijection on each in- and out-neighborhood and each in- and out-ball. Repeating the entries of each certificate preserves its unnormalized scores. A cycle of length at most \(4h\) would require only steps of size 4, already excluded. This proves separation on QFree(\(Q\)) for every fixed \(Q\ge2\) by choosing \(4h\ge Q\).

## 3. What deletion can certify

### Common restoration and a genuine spectral separation [PROVED]

Suppose every deletion \(D-j\) admits a common dual of \(P,M(1)\). Choose them arbitrarily, extend by zero at the omitted vertex, and put their transposes in the rows of \(Y_0\). For either game the restored products are nonpositive off the diagonal, since deleting a vertex can only shrink surviving balls.

**Claim.** For each choice of \(Y_0\), a common dual exists on \(D\) if and only if one exists in the nonnegative span of the rows of \(Y_0\).

The reverse implication is immediate. If no row mixture works, minimax applied to \(Y_0[P\ M(1)]\) gives \(a,b\ge0\) with \(Y_0(Pa+M(1)b)>0\). Every \(w_j=a_j+b_j\) is positive by the off-diagonal signs. Let \(F_j\) be the convex combination of the two columns with these weights divided by \(w_j\). Then \(Z=Y_0F\) has nonpositive off-diagonal entries and \(Zw>0\). Its diagonal \(B\) is positive. In \(Z=B(I-R)\) we have \(R\ge0\) and \(Rw<w\). The maximum ratio \((Rw)_i/w_i\) bounds the norm after diagonal rescaling, so \(Z^{-1}\ge0\) by the geometric series. Thus \(F^{-1}=Z^{-1}Y_0\ge0\), giving \(F(F^{-1}\mathbf1)>0\), impossible for a common dual. This proves the claim.

**[OBSTRUCTION]** On the 16-vertex graph the verifier constructs all 16 common deletion duals by rational simplex and checks their defining inequalities on the *induced* graphs. It also checks that all restored diagonal entries are positive for both pure matrices for these choices. For **any** choices with positive diagonals, write
\[
 Y_0B'=B(I-R),\qquad B=\operatorname{diag}(Y_0B'),\quad
 B'\in\{2P,2M(1),L(1)\}.
\]
For either pure choice \(\rho(R)>1\). Indeed \(\rho<1\) would give a nonnegative inverse as above, contradicting the strict dual. At \(\rho=1\) a nonzero nonnegative left Perron vector \(z\) gives \(z^\top B^{-1}Y_0 B'=0\), impossible since \(z^\top B^{-1}Y_0\ne0\) and the pure matrices are invertible, as checked by determinants. For the hybrid, \(Y_0L(1)X=7480Y_0\mathbf1>0\) forces positive diagonals and \(\rho(R)<1\) for **every** choice. In fact \(L(1)^{-1}\ge0\) with precisely seven zero entries, checked by cofactors. Separate spectral surpluses therefore need not give a common restoring mixture.

### The signed shortcut cost [PROVED]

Let \(M=M(c)(D)\), \(c\ge1\), and remove any arc set with indicator \(F\). Put \(M'=M(c)(D-F)\), \(\Delta H=H(D)-H(D-F)\). Exactly
\[
 M-M'=(c+1)F-C,\qquad
 C=(c-1)F^\top+(\Delta H+\Delta H^\top)/2\ge0 .
\]
If \(a^\top M'=-s^\top\le0\) and \(Mx=\delta\mathbf1\), then for normalized \(a\)
\[
 \delta=(c+1)a^\top Fx-a^\top Cx-s^\top x .
\]
This applies to the greedy TT-free core using [HR-T3](../neon_wave10_mavg3_pb2_ch3/report.md). For a deletion \(D-j\), apply the identity of matrices *inside that deletion*. A dual of the further arc deletion is admissible on the original vertex deletion precisely if
\((c+1)a^\top F\le s^\top+a^\top C\).
There is no automatic supply of additional deletion duals. In \(C_5-0\), remove \(2\to3\) from \(1\to2\to3\to4\). The sink dual \(e_2\) then works, but after restoring that arc the score at 3 is \(c+1/2>0\), even on the full cycle.

### Even a greedy TT-free core can have disjoint duals [OBSTRUCTION]

For \(q=3,4\), take \(n=3q+1\) and steps \(1,2,3\) modulo \(n\). The graph is QFree(\(q\)) by total displacement. The ball consists of steps 1 through 6 and \(K_q=I+qA-J\). For a probability dual, all scores must vanish since the row sums vanish. Thus \(y^\top(I+qA)=\mathbf1^\top\). The determinant is 1 modulo \(q\), so the uniform vector is the unique probability dual.

Always delete the lexicographically first arc \((i,j)\) that still has a two-step alternative, using residues \(0,\ldots,n-1\). The remainder is the step-one cycle plus \(n-1\to2\). Indeed every step 2 is deletable via two unit steps. At every tail \(i<n-1\), the step 3 remains deletable via the next tail's step 2, since the next tail has not yet been processed. This also covers wrapped heads. At the last tail the step 2 goes first, and the step 2 from 0 is already gone. No two-step alternative remains.

Relative to the unit cycle the extra chord adds incoming ball pairs at vertex 2 from \(n-1,n-2\), with no change to its outgoing ball. The column sum at 2 of the core's \(M(c)\) is therefore \((c+1)-2/2=c>0\). The unique original dual fails on the core. The verifier gives explicit integer core duals at both targets. Thus even allowing **every** dual of this greedy core cannot give coordinatewise restoration. The signed cost identity remains valid, and this example makes no claim about all possible deletion orders.

## 4. Reduction to one exceptional row [PROVED]

Fix \(Q\ge2\) and \(c\ge1\). The following are equivalent.

1. Some QFree(\(Q\)) graph has \(v(M(c))>0\).
2. Some such graph has a root \(r\), a **nonsingular** matrix \(M=M(c)\), and \(w>0\) with \(Mw=e_r\).
3. In item 2 one can require in addition \(M^\top p=e_r\) with \(p>0\), \(p_r=w_r>0\), and nonsingularity of the principal matrix obtained by striking out \(r\).

The graph may grow. The principal matrix keeps the original balls, including paths through the removed vertex. At rational \(c\) the witnesses are rational. The construction uses only a single kind of circulant block. It works at \(c=1\), where the exchange rate of Wave 10 degenerates.

**Proof.** Item 3 implies 2. For 2 implies 1, \(w+\epsilon M^{-1}\mathbf1\) is positive for sufficiently small \(\epsilon>0\), and its image is strictly positive.

Assume 1 and minimize the order. The graph is strongly connected, since restriction of a strict primal to a terminal strongly connected component preserves strictness. Indeed entries to the outside are nonpositive and the induced game only increases surviving entries. The restriction cannot vanish. A strict primal \(x\) has full support by the same induced-subgraph comparison. For each \(j\), take a dual on \(D-j\). Its restored score at \(j\) must be positive, since it pairs positively with \(Mx\). Stacking as in §3 gives \(Y_0M=B(I-R)\) with \(Rx<x\), so \(T=M^{-1}\ge0\). The support of \(T\) is strongly connected. Otherwise a simultaneous permutation would make \(T\) block triangular with a proper zero rectangle, hence its inverse as well. The positive entries of \(M\) include every arc since \(c\ge1\), a contradiction.

Choose any root \(r\). Let \(D_0\) be diagonal with a zero at \(r\) and ones elsewhere. Choose an odd integer \(s>\max(3Q,6,\|T\|_\infty)\), using the maximum absolute row sum norm. Then
\[
 S=(M-D_0/s)^{-1}=\sum_{k\ge0}s^{-k}(T D_0)^k T\ge0.
\]
Both \(Se_r\) and \(S^\top e_r\) are strictly positive. A simple positive-entry path to or from \(r\) contributes a positive term because none of its internal vertices is \(r\). For \(S_{rr}\) use a shortest nonempty return through the strongly connected support. The principal minor of \(M-D_0/s\) omitting \(r\) is therefore nonzero by the cofactor formula.

**Realize the diagonal change.** Keep \(r\) a singleton. Substitute the same circulant \(\Gamma=\mathbb Z_s^{\{1,3\}}\) for every other vertex, with complete joins along original arcs. A short cycle would project, after ignoring internal steps, to a short closed walk or stay inside a block. Both are impossible by QFree and \(s>3Q\). The internal ball steps are \(1,2,3,4,6\), so \(M_\Gamma\) has every row and column sum \(4-5=-1\). A two-step walk cannot leave a block and come back. Between distinct blocks all ball entries equal the original ones.

Distribute each entry of \(Se_r\) uniformly within its block as mass. Every member of block \(i\) gets score \(((M-D_0/s)Se_r)_i\). The same calculation with \(S^\top e_r\) works for the transpose. Both masses at the root equal \(S_{rr}\).

Finally decompose the space into block-constant vectors and the direct sum of within-block zero-sum spaces. On the first space the matrix in ordinary constant coordinates is \((M-D_0/s)\operatorname{diag}(s_i)\), where \(s_r=1\) and all other \(s_i=s\). It and its root-deleted principal matrix are nonsingular. On each zero-sum space the action is \(M_\Gamma\). Its symmetric and skew parts commute since they are circulant, whence
\(\|M_\Gamma v\|^2=\|E_\Gamma v\|^2+c^2\|U_\Gamma v\|^2\).
For the shift \(Z\),
\[
 U_\Gamma=Z^{-3}(Z^2+I)(Z^4-I).
\]
Odd \(s\) makes \(Z^2+I\) invertible, since \((Z^2)^s=I\). Also \(Z^4\) is a single cycle. Thus \(\ker U_\Gamma\) consists of constants. This proves the two nonsingularity statements and completes the equivalence.

### A sharper endpoint for CH(3)

For \(c>1\), item 1 is also equivalent to the existence of **any** \(w\ge0\) satisfying
\[
 M(c)w\ge0,\qquad w^\top M(c)w>0 .
\]
One may even require \(Mw=e_r,\ w_r>0\) without nonsingularity, by §4 and the next argument.

For clarity, here is the exchange argument used from [Wave 10, Theorem E](../astra_wave10_v11_strategy/report.md). For \(r=M(c)w\), universal nonpositivity is equivalent to
\[
 (c-1)\sum w_i r_i^+\le(c+1)\sum w_i r_i^- . \tag{1}
\]
A strict primal violates (1). Conversely, perturb a strict violation to positive rational weights, clear denominators and replace each vertex by independent clones. Balls on the support lift exactly. Now take unit weights. If some rows are nonpositive, choose rational transfers \(Z_{ij}\ge0\) from positive rows to nonpositive rows with
\((c+1)\sum_j Z_{ij}<r_i\) at each donor and \((c-1)\sum_i Z_{ij}>-r_j\) at each recipient. This is possible because total capacity strictly exceeds total demand, all donor-recipient pairs are available, and small strict margins fit before rational approximation.

Take \(k\ge1\) with \(Z_{ij}/k\le1/4\) and \(Qk+1\) cyclic layers. In each put \(N\) independent copies of each type with complete internal joins along the graph, clearing the denominators of \(Z_{ij}/k\). At each shift \(1,\ldots,k\) take complete cross joins except for regular bipartite holes of degree \(NZ_{ij}/k\) in the indicated blocks, using cyclic diagonals. No short cycle crosses a layer boundary. Two cross steps fill every shift \(2,\ldots,2k\) since both intermediate sets have size at least \(3N/4\) in any chosen type. A shift-one hole from a donor \(i\) is filled via an internal successor of \(i\), which exists by the positive row. Choose the intermediate clone outside the recipient's hole set, leaving at least \(3N/4\) choices. Thus the cross balls are complete. The complete cross baseline contributes zero. The new scores divided by \(N\) are
\[
 r_i-(c+1)\sum_j Z_{ij}+(c-1)\sum_j Z_{ji}>0.
\]
This proves (1). In particular a nonnegative image with positive pairing violates it.

At \(c=3/2\) an equivalent purely integer failure is therefore a QFree(3) graph with one independent class of identical clones where
\(5d^+-d^- -h^+-h^->0\), with equality everywhere else. Here \(h^\pm\) are the forward and backward ball sizes. Indeed clear the rational weights in item 3 and blow up, or apply (1) to the resulting unit weights. At \(c=1\) the rebate is zero. The nonsingularity condition in item 2 has not been dropped there.

### Stronger unweighted form at both targets [PROVED]

We can reduce the exceptional class to **one vertex**, with the score fixed in advance. In this subsection \(M\) denotes \(M(c)\) itself, with no factor of two. Fix rational \(c\ge1\) and \(Q\ge2\). Each of the following is equivalent to failure of universal nonpositivity on QFree(\(Q\)).

* There is an unweighted graph in the class with \(M\mathbf1=2\mathbf1\).
* There is an unweighted graph in the class with \(M\mathbf1=2e_r\). **Only when \(c=1\)** require also \(\det M\ne0\).
* There is an unweighted graph in the class with \(M\mathbf1=0\) admitting the following change of arcs. The new graph must stay in the class and have exactly the same \(H\).
  * For \(c>1\), replace a shortcut \(u\to t\) by two previously absent arcs \(u\to r,\ r\to t\) on three distinct vertices.
  * For \(c=1\), add one missing arc \(r\to t\), requiring the **old** matrix to have nonzero principal cofactor at \(r\).

Here is the proof, including the rank requirement at the endpoint.

**Make every row zero.** Start from the vertex-minimal counterexample used above, with \(T=M^{-1}\ge0\) irreducible. Since \(c\) is rational, choose \(k\ge2\) so \(n_i=2k(T\mathbf1)_i\) are integers at least two. Let \(B\) be the independent blow-up of \(D\) with these clone counts. Then \(M_B\mathbf1=2k\mathbf1\). No vertex is a sink.

Use \(h>Qk\) cyclic layers, each a copy of \(B\). Include all joins at shifts \(1,\ldots,k\) except the matching of each individual clone to **itself** in the target layer, at every shift. This is QFree(\(Q\)) even with the matchings restored. Every cross ball is complete at shifts \(1,\ldots,2k\). For shift 1 go through an internal successor to fill a missing pair. For shifts 2 through \(2k\), split the shift into two positive steps and choose a clone different from both endpoints. There are at least six clones since the original graph is strongly connected, oriented and has more than one vertex. No cross walk of length at most two returns to its layer.

The full joins contribute zero to the row sum. Each omitted matching decreases it by \((c+1)-(c-1)=2\) without changing the ball. Hence the resulting matrix \(F\) satisfies \(F\mathbf1=0\). Restoring the matching at shift 1 from every layer gives \(2\mathbf1\), proving the first assertion. This also proves a **rank-free equivalent at both parameters**. A counterexample exists if and only if some graph with \(M\mathbf1=0\) has a permutation \(\pi\) such that all arcs \(i\to\pi(i)\) are missing and their simultaneous insertion preserves \(H\) and QFree(\(Q\)). The reverse implication holds since the permutation raises both degrees by one at every vertex.

**For \(c>1\)** take the same clone in layers 0, 1, 2 as \(u,r,t\), respectively. Transpose two targets of the missing matching from layer 0 to layer 2, including \(t\) in the transposition. This keeps the degrees fixed and makes \(u\to t\) present while \(u\to r,r\to t\) remain absent. Now replace that shortcut by these two arcs. Before and after the replacement, the shift-one holes are a subset of the original ones. Each cross block has at most two missing entries per row and per column, including after deleting \(u\to t\). Thus at most four clones are excluded as intermediates for a given two-cross-step route. The balls are unchanged. The net changes to both outdegree and indegree are \(e_r\). Thus the change in \(M\mathbf1\) is \(2e_r\). Conversely \(M\mathbf1=2e_r\) violates (1) for every \(c>1\).

**For \(c=1\)** retain the original matching pattern and take \(h\) to be a sufficiently large prime. We show that \(F\) has rank \(h|B|-1\) and has strictly positive left and right null vectors. Then every cofactor is nonzero by the adjugate identities. Restoring any single omitted matching edge changes \(F\) by \(2e_r e_t^\top\) with \(r\) its tail, so the new determinant is nonzero and the new row sums are \(2e_r\). More generally for any graph in the third assertion at \(c=1\), the old right kernel is spanned by \(\mathbf1\) by the nonzero principal cofactor. The row-\(r\) cofactors are therefore constant across columns, proving the same determinant conclusion. The implication back to a strict primal follows by the perturbation in item 2 above, after dividing \(\mathbf1\) by two.

To prove the rank claim, work over \(\mathbb C\) and decompose into layer modes \(v_a=z^a v\) with \(z^h=1\), a basis decomposition by Vandermonde. Put \(S_b(z)=z+\cdots+z^b\). On each mode the matrix is
\[
 F(z)=M_B-2 S_k(z)I+g(z)J,\qquad
 g(z)=2S_k(z)-\tfrac12(S_{2k}(z)+S_{2k}(z^{-1})).
\]
On vectors of zero sum in each clone class this is \(-2S_k(z)I\), invertible because \(h>k\) is prime. On type-constant vectors it is
\[
 C-2S_k(z)I+g(z)\mathbf1 n^\top,\qquad C=M\operatorname{diag}(n_i).
\]
At \(z=1\) we have \(g(1)=0\), and \(2k C^{-1}\) is irreducible, nonnegative and row stochastic. Hence the type matrix has a one-dimensional kernel with strictly positive right and left vectors. To lift a left vector divide its type entries by \(n_i\) and repeat across layers.

For \(z\ne1\) the determinant of the type matrix is a fixed nonzero Laurent polynomial with rational coefficients, independent of \(h\). Indeed the rank-one determinant formula gives the coefficient of \(z^{-2k}\) as
\[
 -\tfrac12\det(C)\, n^\top C^{-1}\mathbf1
 =-\det(C)\frac{\sum n_i}{4k}\ne0 .
\]
The exponents lie between \(-2k\) and \((|V(D)|+1)k\) by expansion in columns, since at most one rank-one column can contribute. Choose a prime with \(h-1>(|V(D)|+3)k\) as well as \(h>Qk\). After multiplication by \(z^{2k}\) the degree is less than \(h-1\). A nontrivial \(h\)-th root has minimal polynomial \(1+z+\cdots+z^{h-1}\), irreducible by Eisenstein after translating by 1. It cannot be a root. This proves the rank claim.

**[CONJECTURE] Concrete remaining tests.** On QFree(3) with \(5d^+-d^-=h^++h^-\) at every vertex, exclude the stated replacement preserving the balls and girth bound. On QFree(4) with \(4d^+=h^++h^-\) at every vertex, exclude an insertion preserving the balls and girth bound at a tail with nonzero principal cofactor. These are exact equivalents of the respective universal game statements.

## 5. A signed cut criterion and the rank obstruction

### One cut for the full range [PROVED]

On a fixed QFree class, nonpositivity for **all** \(c\ge1\) is equivalent to the following statement on every graph and every \(w\ge0\). Put
\[
 a_i=w_i(Uw)_i,\qquad b_i=w_i(Ew)_i,\qquad h=\sum b_i .
\]
If \(h>0\), there is \(f\in[0,1]^V\), with at most one fractional coordinate, such that
\[
 \sum f_i b_i=h/2,\qquad \sum f_i a_i\ge h/2. \tag{2}
\]
The second sum is net outward arc weight for a fractional cut. The first bisects the signed energy. This is stronger in scope than the two particular parameters needed for CH.

Indeed (1) is exactly \(\|a+\theta b\|_1\ge h\) at \(\theta=1/c\), by \(\sum a_i=0\) and expansion of the two parts. Reversal negates \(a\) and preserves \(b\). Continuity gives the endpoints \(0,\pm1\), and for \(|\theta|\ge1\) the triangle inequality suffices. Conversely the inequalities at all \(\theta\) imply the game statements for \(c>1\) by (1), and then at \(c=1\) by continuity of the game (or persistence of a strict primal).

The minimum over real \(\theta\) is
\[
 \max\{a^\top z:\ |z_i|\le1,\ b^\top z=0\}.
\]
Every feasible \(z\) gives a lower bound. At a minimizing \(\theta\), choose the signs of the nonzero entries of \(a+\theta b\). At zero entries the choices in \([-1,1]\) make \(b^\top z\) range over the interval between the left and right derivatives, which contains zero. This attains the bound. The minimum exists by \(h>0\). Put \(z=2f-\mathbf1\). If two coordinates are fractional, vary them along a nonzero direction preserving \(b^\top f\), choosing the sign that does not decrease \(a^\top f\), until one reaches the boundary. Iteration proves (2).

For a purely unweighted test it suffices to allow a uniform \(R\)-fold independent blow-up with \(1\le R\le 2(n-1)\) of each graph of order \(n\) and \(h>0\). With unit weights the only fractional coordinate in (2) can be taken at a nonzero \(b_i\) and has denominator dividing \(|2b_i|\le2(n-1)\). Split its clones accordingly. Then for the resulting partition \(S,T\), using the **full** ball matrix on the blow-up,
\[
 \mathbf1_S^\top E\mathbf1_S=\mathbf1_T^\top E\mathbf1_T,\qquad
 2(e(S,T)-e(T,S))\ge\mathbf1^\top E\mathbf1 .
\]
The first identity follows by cancellation of the two cross terms by symmetry. Conversely a cut implies the absolute-value inequalities there. Arbitrary positive rational weights reduce to unit weights by a possibly nonuniform initial blow-up. Lifting a weight to identical independent clones multiplies the unnormalized integer tests by the corresponding scale factors, and continuity gives real nonnegative weights.

### Why simply changing the order of the rank tests fails [OBSTRUCTION]

Consider the rectangle proof in [Wave 10, Theorem B](../astra_wave10_v11_strategy/report.md). Allow any global interleaving of right and left Vandermonde tests. After \(i\) right and \(j\) left tests, an outgoing arm of size \(d\) and incoming arm of size \(l\) guarantee a gain for the last step when \(i\le d,\ j\le l\). For a right step use \(i\) outgoing columns and the new row plus \(j\) incoming rows to kill earlier tests. For a left step interchange rows and columns. The independent coordinates are obtained by the same Vandermonde minors. The cut telescope adds the two types of guaranteed gains. We test exactly this bound, without extra gains from the rest of the ball.

Take independent sets of sizes \(w=(3,1,7,1,6,6,3)\), indexed from 0. Use complete forward joins to the following target lists, with no other arcs.
\[
 (136,\ 236,\ 36,\ 4,\ 5,\ 6,\ \varnothing).
\]
Each digit denotes a separate target. The degrees are \(d=(5,11,4,6,6,3,0)\), \(l=(0,3,1,11,1,6,17)\). The 27-vertex DAG has 114 arcs and 225 ordered ball pairs. At the type level
\[
 2M(3/2)w=(7,32,5,-4,8,-1,-40).
\]
To maximize the guaranteed rank bound, start at \(F(0,0)=0\) and at every other lattice point put
\[
 F(i,j)=\sum_{v:d_v\ge i,\ l_v\ge j}w_v+
 \max\{F(i-1,j), F(i,j-1)\},
\]
omitting nonexistent predecessors. Every path to a nonzero lattice point ends with one of those two steps. No rewards occur outside the box. The exact maximum is \(F(11,17)=138\). Hence this bound alone gives only \(w^\top Ew\le228-138=90\), while the right side needed at \(c=3/2\) is \(266/3<90\). The actual energy is 3. The failure is in the rank estimate. It is not a violation of (1).

## 6. Two tests of the proposed spectral strategy

### Uniform row sums can fail for every choice at a vertex [OBSTRUCTION]

For \(q=3,4\), start with the cycle of order \(2q+1\) with steps 1 and 2. Remove \(0\to1\). All steps are positive and at most two, so this is QFree(\(q\)). For the corresponding \(K_q\),
\[
 K_q=I+qA-J+e_0e_1^\top+e_1e_0^\top,\qquad K_q\mathbf1=-(q-1)e_0+e_1.
\]
Indeed all displacements 2 through 4 remain reachable in at most two steps, and only the specified step 1 is lost. The indicator of the even vertices is a global dual, as the verifier checks on every column.

For any probability dual \(y\) of \(D-0\) extended by zero, put \(u_1=q-1,\ u_i=q\) at even \(i\ge4\), and zero elsewhere. Direct substitution gives, on **every** row except 0,
\[
 K_q u+(q^2-q+1)K_q\mathbf1\ge\mathbf1 .
\]
The restored scores off column 0 are nonpositive, so \(y^\top K_q u\le0\). Thus \(y^\top K_q\mathbf1\ge1/(q^2-q+1)>0\). In particular the restored diagonal is positive and this row of \(R\) has sum strictly below 1. Optimizing over all such deletion duals cannot establish \(R\mathbf1\ge\mathbf1\) here. This leaves general Perron weights available.

### The two directions need not give a nonpositive row [OBSTRUCTION]

Use the tight directed cycle \(C_{q+1}\), now with step 1 only. Then \(K=I+qA-J\) and both row and column sums vanish. Write \(y\) for any probability dual of \(D-0\), extended by zero. For \(q=3\), \(y=(0,a,b,d)\). The induced path gives \(2a\le d,\ 2b\le a/2\), hence \(d\ge8/13\). For \(q=4\), \(y=(0,a,b,c,d)\) satisfies
\[
 3a\le c+d,\qquad 3b\le a+d,\qquad 3c\le b.
\]
These imply \(a\le5d/13,\ b\le6d/13,\ c\le2d/13\). Thus \(d\ge1/2\) with all three interior entries positive at equality.

Let \(x\) be any reversed deletion dual omitting \(q\). Reflection gives the same lower bound on \(x_0\). The score satisfies
\[
 y^\top Kx=q\,y^\top Ax+y^\top x-1\ge qd x_0-1.
\]
For \(q=3\) this is strictly positive. For \(q=4\) equality in both mass bounds makes \(y^\top x>0\). Rotation therefore forces a strictly positive entry in **every** row and column of the bilateral product \(Y_0 K X_0\), where the columns of \(X_0\) are the reversed deletion duals. This holds even if the choices are adaptive. The verifier enumerates the extreme rays of the two path cones and obtains exact minimum predecessor scores \(79/169,74/169\), respectively.

In both cycles the restored diagonal at 0 is \(qd-1>0\), while the score at 1 is \(a-1<0\). Thus every restored \(R\) is stochastic and has the entire forward cycle in its support. No proper principal submatrix reaches spectral radius 1. Indeed from every retained vertex there is a positive-probability exit within \(q+1\) steps, so the corresponding power has maximum row sum below 1. A proof by restoration must allow full-size mixtures and equality.

## 7. Reproduction and remaining question

Run from the repository root.

~~~sh
python3 -B -W error research/dag_ch/astra_ch_closure_ch3_ch4/verify_ch3_ch4.py
~~~

The verifier needs only the Python standard library. It rebuilds the graphs, tests the certificates over integers and rationals, performs both polynomial sign checks, and checks finite instances of the substitution, deletion and rank formulas. The switching test compares changes in scores on an ordinary directed cycle inside each layer. A separate algebraic cofactor test uses a scaled permutation as a formal internal matrix, without assuming a pure-game counterexample. The polynomial coefficient tests are part of the all-parameter proof. The universal reductions are mathematical arguments, with no Lean check claimed.

**[CONJECTURE]** It remains to exclude the unweighted systems \(M\mathbf1=2e_r\) of §4 on QFree(3) at \(3/2\) or on QFree(4) at 1, retaining nonsingularity only for the latter. The 16-vertex obstruction shows why a proof must justify the use of one fixed pure matrix across all columns.

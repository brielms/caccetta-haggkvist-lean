# The triangle CH endpoint

The outdegree-only corollary holds for every finite digraph of directed girth greater than \(q\ge2\). Write \(m=\lfloor q/2\rfloor\), \(R=2^{1/m}/(2^{1/m}-1)\). There is a probability density bounding every column of \(I+RA\) by one. For minimum outdegree \(r>0\) this gives \(1+Rr\le n\) and \(1+(m/\log 2+1/2)r<n\). The proof uses the full radius \(2m\). At \(q=4\) the coefficient is \(2+\sqrt2\). [Lean proof](OutdegreeGrowth.lean)

## Simultaneous constraints on a minimal counterexample

Take \(A_{ij}=1\) for \(i\to j\), \(M=I+3A^\top\), \(B=M^{-1}\), \(x=B\mathbf1\), \(y=B^\top\mathbf1\), and \(s=\sum x=\sum y<1\), with \(x,y>0\). Suppose every proper induced host admits its endpoint density. The following consequences hold at every order.

- **All inverse entries obey one inequality.** For \(J=\mathbf1\mathbf1^\top\), the centered inverse is entrywise nonnegative. Equivalently, \((1-s)B_{ij}+x_i y_j\ge0\) for every ordered pair. To see the role of deletion, put \(C=M-J\). If \(C^\top z\ge0\) and the minimum \(a=\min_i z_i/y_i\) is negative, \(f=z-ay\) is nonnegative, vanishes at a minimizing vertex \(j\), and satisfies \(C^\top f>0\). A feasible density on the deletion of \(j\) pairs with \(f\) to give both a positive and a nonpositive payoff. This proves inverse positivity using all deletions and directly yields the entrywise bound on \(B\). [Inverse and cone proofs](EndpointCone.lean)
- **Every cut must expand.** For every proper nonempty \(S\), \(y(S)+3y(N^+(S)\setminus S)\ge1\). Apply this to \(N^+(u)\). The triangle condition places its external boundary among the vertices nonadjacent to \(u\). Thus \(9y(\mathrm{NonAdj}(u))\ge 2+y_u\) at every vertex with an outgoing arc. A strict positive equalizer has an outgoing arc at every vertex, since a sink would have \(y_u=1>s\). Summing against \(y_u\) gives \(9s^2\ge8s+4\sum y_i^2\). Reversing the graph gives the corresponding results for \(x\) when the reversed proper hosts admit their endpoint densities. The uniform directed four-cycle attains equality in both cut estimates. [Cut and quadratic proofs](EndpointCuts.lean)
- **One Seymour density gives both signs.** For any \(p\in\Delta\) with \((I+2A^\top+A)p\le\mathbf1\), the inequalities are \(2p^\top(A-A^\top)x\le s-1\) and \(p^\top(A-A^\top)y\ge1-s\). Transposition gives the reversed pair. [Pairing proof](EndpointCone.lean)

## A smallest obstruction to averaging adjacency

Keep one orientation per unordered pair. Allow a convex combination of triangle-free spanning subgraphs of that orientation and enforce the equalizer, principal-game and inverse tests on the averaged matrix. Four vertices suffice. With indices starting at zero, the exact matrix and its two inverse solutions are
\[
 A=\tfrac15\begin{pmatrix}0&4&2&0\\0&0&4&3\\0&0&0&5\\3&0&0&0\end{pmatrix},
 \quad x=\tfrac1{1981}(640,445,145,745)^\top,\quad
 y=\tfrac1{1981}(775,391,223,586)^\top.
\]
Its endpoint value is \(1981/1975\). Both mixed costs admit probability certificates on every induced set. Both endpoint directions admit certificates on every proper induced set. Every single-deletion Schur identity holds and the omitted columns of the displayed child certificates all exceed one. Even the centered inverse is strictly positive, with minimum entry \(13/6\). The three genuine triangle-free summands have probabilities \(1/5,2/5,2/5\). [Exact vectors, summands and child certificates](endpoint_probes.json)

**The separation occurs at the value-one boundary itself.** For \(C_t=I+(2+t)A^\top+(1-t)A\), put \(h=t(t+1)\). Positive primal and dual equalizers on the entire interval give the same value for this matrix and its transpose. They certify
\[
 \operatorname{val}(C_t)-1=\frac{h(23-4h)}{5(884h+207)}.
\]
In particular the boundary slope is \(1/45\), and the gap is strictly positive for every \(0<t\le1\). The reproducible symbolic check uses rational functions and polynomial positivity on the interval. [Verification script](endpoint_probes.py)

**Four is minimal for this relaxation.** An acyclic support has a sink. The only remaining support on three vertices is a directed triangle, with arc marginals \(a_i\) in cyclic order. Each triangle-free summand uses at most two of its arcs, so \(\sum a_i\le2\). A strict endpoint opponent would need \((3a_i-1)w_{i+1}>w_{i+2}\) at each vertex for normalized \(w\ge0\). This forces positive weights and \(\prod_i(3a_i-1)>1\), contradicting arithmetic–geometric mean.

**What averaging loses.** Each summand has zero directed-triangle indicator. The product computed from the averaged adjacency instead gives \((A^2)_{03}A_{30}=66/125\). Equalities imposed only in expectation also lose second-moment information. At vertex 1 the variance of the fixed-\(x\) incoming equalizer residual is \(589824/3924361\). If a nonnegative matrix satisfies the two *entrywise product equations* in the question exactly, its positive support is genuinely oriented and triangle-free. The hereditary mixed tests on pairs force entries at most one, so a CH density on that support also works on the fractional matrix. Thus a counterexample satisfying those exact equations would already yield a genuine CH counterexample. [Support and pair-cap proofs](EndpointCone.lean)

## The protected diagonal and the three-coordinate lift

The seed \(\Delta\cup L(\Delta)\) starts an admissible pair with \(\Delta\) on a triangle-free host. Every valid OAI candidate-pruning step preserves the complete left seed. Right protection has the transposed preservation law. Protecting both enlarged seeds initially is equivalent, on an oriented triangle-free host, to excluding directed four-step returns. The directed four-cycle supplies the first conflict. On a permutation digraph the objective is exactly \(|V|^2\) for every compatible pair, and the candidate set \(H\) equals the old uncovered set for every input pair. Thus the uncovered-set estimate can be tight even while the enlarged seed is protected. [Seed and counting proofs](PruningSeeds.lean)

For the three-coordinate test, each candidate advances one coordinate through an arc and fixes the other two. A joint head is covered in all three coordinates. A packing selects joint heads with distinct candidates on each axis. A cover deletes candidates meeting every joint head. The following nine heads form a cycle in the intersection graph of the candidate triples, in cyclic order:
\[
 002,\ 022,\ 122,\ 120,\ 110,\ 210,\ 211,\ 201,\ 202.
\]
These three-digit strings are coordinate triples. Exactly the consecutive cells share a candidate. The maximum integral packing is 4, the minimum integral cover is 5, and the fractional packing and cover both have value \(9/2\). All three axis flattenings have rank 6. Two coordinates' candidate lines determine at most one joint head, so the flattening pivots persist for any nonzero coefficients. The construction is realized on strong digraphs of girths 4 and 5 by substituting three independent heads for the second vertex of a directed cycle. This rules out the direct three-way packing/cover equality. More general tensor-rank or polymatroid approaches remain open. [Exact tensor certificate](endpoint_probes.json) · [Graph realization and rank checks](endpoint_probes.py)

The Colab probe also tested 253 distinct labelled strongly connected triangle-free hosts of orders 4–9. Fourteen had two strictly positive endpoint inverses, with minimum common sum 1 and zero sums below 1. For the one-sided seed, \(H\) equaled the uncovered set on 28 hosts, including 21 irregular hosts. These are seeded samples. Full triangle CH remains open. [Sample definition](endpoint_probes.py) · [Recorded counts](endpoint_probes.json)

## What the individual inverse rows detect

Set \(\alpha=1-s\), \(E=\alpha B+xy^\top\), \(w^i_j=E_{ij}/x_i\), and \(z^j_i=E_{ij}/y_j\). Under the minimal-counterexample hypotheses above all of these vectors are probabilities. Their loads are exactly
\[
 M^\top w^i=\mathbf1+(\alpha/x_i)e_i,\qquad Mz^j=\mathbf1+(\alpha/y_j)e_j .
\]
Every probability \(w\) with \(M^\top w\ge\mathbf1\) is a mixture of the \(w^i\). Its coefficients are uniquely determined by \(a_i=x_i((M^\top w)_i-1)/\alpha\). [Distributions and reconstruction](EndpointDistributions.lean) · [Mixture loads](EndpointMixtures.lean)

For \(w=\sum_i a_i w^i\) let \(r_i=\alpha a_i/x_i\). A proper nonempty child \(S\) supplies a **single vertex** \(v\in S\) with \(3w(N^+(v)\setminus S)\ge1+r_v-w(S)\). For \(S=N^+(u)\), this same \(v\) satisfies
\[
9w(N^+(v)\setminus N^+(u))\ge 2+w_u-r_u+3r_v,\qquad
9w(N^+(u)\cap N^+(v))+w_u+3w_v\le1+r_u .
\]
Triangle-freeness places every head in the first difference among the nonneighbors of \(u\). The resulting missing-neighbor cut holds even when \(u\) sends an arc to the exceptional vertex. The first two positive distance layers also form a proper child whose outgoing heads avoid the root. The proof retains the vertex paying the third-layer mass. [Vertex and layer proofs](EndpointLocalCuts.lean)

Summing the missing-neighbor inequality against \(w\) gives \(4\|w\|_2^2+5\sum_i w_i r_i\le1\). With \(N\) the symmetric Boolean matrix of distinct nonneighbors, the specialized row cuts give \(9EN\ge2x\mathbf1^\top+E-\alpha I\) entrywise. Testing all mixtures makes
\[
 xx^\top-4EE^\top-\tfrac52\alpha(E+E^\top)
\]
copositive, meaning its quadratic form is nonnegative on all nonnegative vectors. To see this, take any nonzero \(t\ge0\), use \(a_i=t_ix_i/(t^\top x)\) and multiply the mixture inequality by \((t^\top x)^2\). Applying the result to the reversed graph under its proper-child hypothesis gives \(9NE\ge2\mathbf1y^\top+E-\alpha I\) and the corresponding form with \(yy^\top-4E^\top E\). [All-mixtures theorem](EndpointMixtures.lean)

The child certificate on \(N^+(u)\) also gives a **single probability distribution \(P_{u\cdot}\) on its heads** that works for every marked row. With \(P_{ui}=0\) outside \(N^+(u)\), the entrywise bound becomes
\[
 9EN\ge 2x\mathbf1^\top+E-\alpha I+3\alpha P^\top.
\]
Before replacing the external heads by all missing neighbors, the certificate pays the boundary using the individual sets \(N^+(v)\setminus N^+(u)\) averaged against this same \(P_{uv}\). This keeps the choice of head coupled across rows. [Shared-child and shared-neighbor theorems](EndpointLocalCuts.lean)

### An exact separation on ten vertices

Replace vertex 0 of the seven-vertex circulant with steps 1 and 2 by the four-vertex fractional matrix above. Keep every inter-block arc of the circulant. Substitution in each of the three triangle-free summands gives the same triangle-free convex decomposition for this ten-vertex matrix. Its **averaged** endpoint value is \(4161331/4161073>1\).

| Exact test on the ten-vertex matrix | Result |
|---|---|
| Both mixed Seymour directions on all 1,023 nonempty induced sets | 2,046 feasible games |
| Both endpoint directions on each vertex deletion | 20 feasible games |
| Smallest entry of \(E\) | \(559/4161331>0\) |
| Smallest slack in the two Boolean missing-neighbor matrix cuts | \(18705/4161331\) and \(28767/4161331\) |
| Smallest entries of the two quadratic-form matrices | \(924779199/4161331^2\) and \(2184702591/4161331^2\), both positive |
| Endpoint feasibility on the first two positive layers combined | All ten roots in both directions |
| Inclusion-minimal endpoint failure in either direction | The four substituted vertices, uniquely |

The strict matrix margins certify the inequalities for the **entire** mixture simplex. Both missing-neighbor minima even exceed \(3\alpha=774/4161331\), so the strengthened missing-neighbor estimate holds for every stochastic choice of \(P\) on the heads. Restriction to the four-vertex child exposes the failure directly. For each of the six exterior marked vertices, in both directions, normalize its inverse distribution on that child. Every child load is then exactly \(1981/1975\). With the numbering in the probe, the outgoing one-hop child at vertex 8 and incoming one-hop child at vertex 5 also fail their respective pointwise laws. Directed triangles in the averaged positive support allow returns to the root from the first two layers at the four inserted vertices. On the genuine directed four-cycle, both matrix cuts and both quadratic forms attain equality. [Exact replay](endpoint_distribution_probes.py) · [Rational outputs](endpoint_distribution_probes.json)

### Arithmetic of the child slack

For the integral matrix \(T=I+qA^\top\), \(q\ge2\), put \(d=\det T\), \(K=d^2E\). Reducing the adjugate modulo \(q\) gives
\[
 K_{ij}\equiv 1+(1-|V|)\mathbf1_{i=j}\pmod q .
\]
Together with inverse nonnegativity this forces every off-diagonal entry to be strictly positive. Diagonal entries are also positive when \(|V|\not\equiv2\bmod q\). For any proper nonempty \(S\) avoiding the marked vertex \(i\), some \(v\in S\) satisfies
\[
 d^2\!\left(E_i(S)-E_{iv}-qE_i(N^+(v)\cap S)\right)
 \ \ge\ (|S|-1)\bmod q .
\]
Here the right side is the least nonnegative residue. Thus at \(q=3\) child slack is strictly positive whenever \(|S|\equiv0,2\bmod3\). The scale \(d^2\) depends on the host. The denominator-five fractional model also admits reduction of its entries modulo three. The real lower bound at this particular scale uses integrality of \(K\). The remaining full-CH problem is to force a violating proper child, or derive \(s\ge1\), on every genuine triangle-free endpoint obstruction with \(s<1\). [Congruence and strict-child theorems](EndpointArithmetic.lean)

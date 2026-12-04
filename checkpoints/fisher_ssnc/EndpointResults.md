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

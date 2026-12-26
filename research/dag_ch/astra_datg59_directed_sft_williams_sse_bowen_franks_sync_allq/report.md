# DATG 59. Directed shifts, state splittings and synchronization at arbitrary girth

## Abstract

Fix \(q\ge2\). The shortest reset of a tight interval with steps \(1,\ldots,d\) has length \(q+\lceil q/(d-1)\rceil\) for \(d\ge3\). Two letters introduce an arithmetic obstruction. We give an exact finite sum for the excess length, construct optimal colourings and characterize zero excess by doubling cycles. We also derive a substitution law for arbitrary colourings and a sharper bound for colourings respecting the children.

Three weighted Caccetta–Häggkvist criteria use a marked shift equivalence, bounded recovery of a periodic trajectory, and images of random words. A strong prime example admits the third certificate even though uniform and Parry weights both fail. Finally, at each cutoff there are pairs of mixing, prime, nonnormal presentations of **equal minimum order** in one strong shift equivalence class whose game values are \(1\) and a number tending to zero. Even complete knowledge of the shift up to conjugacy loses the distinction.

The nine theorems concern every cutoff. The finite calculations at the end play no part in their proofs.

## 1. The game on a presentation

Let \(D\) be a nonempty finite simple loopless digraph with \(A_{ij}=[i\to j]\). A shortest positive closed subwalk is a cycle. Thus \(\mathrm{QFree}(q)\), the absence of cycles of lengths \(1,\ldots,q\), is equivalent to vanishing of the first \(q\) power traces. Write \(g=q+1\), \(O(i)\) for successors, \(I(i)\) for predecessors and \(\Delta\) for a probability simplex. Define
\[
 M_A=I+qA,\qquad v_q(A)=\max_{w\in\Delta}\min_i(M_Aw)_i
                 =\min_{p\in\Delta}\max_j(M_A^\top p)_j.                  \tag{1}
\]
For the second equality let the first optimum be \(t\). The compact convex hull of the columns misses the open orthant \(x_i>t\). A separating normal pointing into this orthant is nonnegative by unboundedness in each positive direction. Normalizing it gives the required row law. For an elementary construction of the separator, take closest points of the column hull and the closed orthant \(x_i\ge t+\varepsilon\). A closest pair exists by compactness of the hull and restriction of the other set to a sufficiently large ball. The vector from the hull point to the orthant point separates them, by differentiating squared distance along segments in each set. Normalize to sum one and take a limit along \(\varepsilon\downarrow0\). The reverse inequality follows by averaging. At equality positive rows bind and columns of lower load have zero mass. Every principal score matrix is invertible since its determinant is \(1\bmod q\). Cramer's numerators for right hand side \({\bf1}\) are also \(1\bmod q\).

The uniform column law gives \(n\ge q\delta^++1\) whenever \(v_q\le1\), as in [the literal statement](../../../LeanCH/DATG/Core.lean#L318). Conversely a strict weighted violation admits positive rational masses \(m_i/N\) by continuity, scaled so that \(m_i+q\sum_{i\to j}m_j>N+q\) everywhere. Replace \(i\) by a circle of size \(m_i\) with steps \(1,\ldots,\lfloor(m_i-1)/q\rfloor\) and every arc by a complete join. All outdegrees exceed \(N/q\). No short closed walk can lie inside a circle by displacement, or cross circles by projection with stays erased. This proves equivalence of the *universal* assertions at each \(q\). The same projection and restriction show that a complete substitution \(B[H_1,\ldots,H_m]\) with nonempty children is free exactly when its base and children are free.

An essential graph has neither sources nor sinks. Its shift consists of bi-infinite consecutive edges with the left shift \(\sigma\). On a simple graph we also use the equivalent vertex sequences. All words on essential graphs extend both ways. The number of points fixed by \(\sigma^k\) is \(\operatorname{tr}A^k\), including shorter periods dividing \(k\). A graph is strong if every vertex reaches every other, and primitive if it is strong with cycle lengths of gcd one. The tight interval \(L_d=I(N,d)\) has \(N=qd+1\) vertices modulo \(N\) and steps \(1,\ldots,d\). Its girth is \(g\) by displacement and the steps \(d,\ldots,d,1\). Both uniform laws give value one.

### Theorem 1. Exact split tests and the cost of amalgamation

In an out-split partition each \(O(i)\) into \(k_i\) nonempty blocks \(E_{ia}\), and from \(ia\) draw arcs to **all** copies of every member of \(E_{ia}\). An in-split is the transpose construction with blocks \(F_{ia}\) of \(I(i)\). Unchanged vertices have one block, possibly empty. Put \(m=\sum_i k_i\), \(k=\max k_i\), \(n=|V|\), \(v=v_q(A)\). Both splits preserve all power traces. Their values satisfy
\[
 \frac{v}{1+(m-n)v}\le v_o\le v,\qquad v/k\le v_i\le v.                    \tag{2}
\]
The first test below holds iff \(v_o\ge t\), the second iff \(v_i\le t\), for \(t\ge0\).
\[
 \begin{aligned}
 &\exists x\in\Delta_n\quad
 \sum_a [\,t-qx(E_{ia})\,]_+\le x_i &&(\text{all }i),\\
 &\exists b\in\Delta_n\quad
 q b(F_{ia})\le t\quad(\text{all }i,a),\qquad
 b_i+q b(I(i))\le k_i t &&(\text{all }i).
 \end{aligned}                                                            \tag{3}
\]
In the first test take \(t=v\) for preservation. In the second, strict decrease is equivalent to simultaneous strict inequalities at \(t=v\). Any proper split strictly decreases the value of a graph with strictly positive optimal laws on both sides. Amalgamation reverses the comparisons when the specified partition is recovered.

**Proof.** Let \(R_{i,jb}=[i=j]\), \(S_{ia,j}=[j\in E_{ia}]\). Then \(A=RS\) and the split has matrix \(SR\). Transposing reverses the factors for in-splits. Cyclicity of trace proves the first assertion. Pushing any column law to its parent masses bounds every clone score above by the parent score. For an out-split the mass needed in clone \(ia\) is exactly the indicated positive part. Distribute any residual arbitrarily. Starting from an optimal old law, the sum of deficits at \(v\) is at most \(x_i+(k_i-1)v\), since the sum of the truncated contributions \(\min(v,qx(E_{ia}))\) is at least \(\min(v,qx(O(i)))\). Add the necessary mass before normalizing. Increasing head masses cannot lower scores. This proves (2) for out-splits.

For an in-split uniform division of each old mass gives at least \(1/k\) times every old score. A row law with parent masses \(b\) places load \(p_{ia}+qb(F_{ia})\) at \(ia\). The capacities \(t-qb(F_{ia})\) must be nonnegative and sum to at least \(b_i\). These conditions suffice by filling the capacities. Strictness follows by decreasing \(t\) slightly in finitely many strict inequalities.

Finally if both optimal laws are positive, every optimal column law solves \(M_Ax=v{\bf1}\), hence is unique and positive. A split law attaining \(v\) would push to this law. Every copy would need the entire positive diagonal mass of its parent to reach the binding parent score. This is impossible at a split vertex. \(\square\)

For example the proper in-split of the \(b\)'s in the three-type graph of [Pillar 58, Theorem 9](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md) preserves one. Its rows at phase \(i\bmod g\) are \(c_i\to c_{i+1},a_{i+1},b_{i+1}\), \(a_i\to c_i,c_{i+1},b_{i+1}\), \(b_i\to c_i,c_{i+1}\). Split the two entrances to each \(b\). Uniform centres still give both optimal laws. Every cycle needs \(g\) phase advances. For an out-split preserving value take a source pointing to two disjoint copies of \(L_1\), split by copies. The two copies have combined value \(1/2\) by equal mass division, preserved by the split since each source row scores at least \(q/2\). These tests refine the image bounds of [Pillar 35, Theorem 4](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md).


## 2. Lag and integral information

Use nonnegative integral matrices for equivalences. An elementary strong shift equivalence is \(A=RS,\ B=SR\). Strong shift equivalence (SSE) is generated by these steps. A shift equivalence (SE) of lag \(\ell\ge1\) satisfies
\[
 AR=RB,\qquad BS=SA,\qquad RS=A^\ell,\qquad SR=B^\ell.                    \tag{4}
\]
Products of forward matrices and reverse products of backward matrices compose lags additively, by substitution in (4). In an elementary step regard an \(A\)-edge as a choice of an \(R\)-edge followed by an \(S\)-edge, using bijections of the prescribed multiplicities. Regroup the alternating sequence one edge later. This is a conjugacy with a two-edge local rule and inverse given by the reverse regrouping. We need only this direction of Williams' correspondence. SE alone is a different equivalence relation, as shown by [Kim and Roush](https://annals.math.princeton.edu/articles/12529).

Set \(T=A^\top\). Use the Krieger triple with \(G_A=\varinjlim(\mathbb Z^n,T)\), positive cone from nonnegative vectors and \(\delta_A[x,j]=[Tx,j]\). Thus \([x,j]=[Tx,j+1]\) and \(\delta_A^{-1}\) raises the level. In this convention
\[
 {\cal B}_r(A)=G_A/(1-\delta_A^r)G_A
        \simeq \operatorname{coker}(I-T^r),\qquad {\rm BF}(A)={\cal B}_1(A).
                                                                            \tag{5}
\]
Indeed level zero generates the quotient since \(T^r=I\) there. The inverse takes \([x,j]\) to \(T^{-j}x\) modulo \(I-T^r\), with exponent read modulo \(r\). By (4), \(R^\top\) intertwines the triples and its inverse is \(S^\top\) followed by the inverse \(\ell\)-th shift. Both preserve positivity. Over \(\mathbb Q\) the maps restrict to isomorphisms of the stable images of the transposes since their composites there are invertible. The complementary generalized zero spaces have zero power traces. Hence every SE preserves all positive power traces, freeness and the nonzero characteristic roots with multiplicities.

### Theorem 2. Dimension lattices, two lags and the minimum order

For \(L_d\) and \(d>1\), in the ambient rational space,
\[
 G_A=\mathbb Z^N+\mathbb Z[1/d]{\bf1},\qquad
 G_A^+=\{0\}\cup\{x\in G_A:\textstyle\sum x_i>0\},\qquad \delta_A=T.
                                                                            \tag{6}
\]
For \(d=1\) take \(\mathbb Z^N\) with the coordinate cone and cyclic permutation. Let \(P e_i=e_{i+1}\), \(f(X)=\sum_{s=1}^d X^s\). The lag-one and lag-two actions are \(f(P)\) and \(\sum_{a,b=1}^d P^{a+b}\). For \(r=1,2\), or any \(r\ge1\), let \(C_r\) be multiplication by \(X\) in the power basis modulo the monic \(f(X)^r-1\). Then
\[
 {\cal B}_r(L_d)=\mathcal S(C_r^N-I),\qquad
 \mathcal S(U)=\mathbb Z^{a-s}\oplus
       \bigoplus_{j=1}^s\mathbb Z/(\Delta_j(U)/\Delta_{j-1}(U)).            \tag{7}
\]
Here \(a\) is the row count, \(s\) the rank, \(\Delta_0=1\) and \(\Delta_j\) the gcd of absolute \(j\)-minors. This gives all BF factors in size \(d\). For \(d>1\) BF is finite with the all-ones class of order \(d-1\). For \(d=1\), \(\mathcal B_r=\mathbb Z^{\gcd(N,r)}\). The minimum order in either the SE or SSE class of \(L_d\) is exactly \(N\).

**Proof.** On the nonidentity \(N\)-th roots of unity the product of the moduli of \(f(z)=z(1-z^d)/(1-z)\) is one since \((d,N)=1\). Fourier vectors diagonalize \(T\) by the geometric sum identity, so \(|\det T|=d\). Identify level \(j\) with \(T^{-j}\mathbb Z^N\). Its quotient by \(\mathbb Z^N\) has order \(d^j\) and contains \({\bf1}/d^j\) of order \(d^j\). This proves the lattice formula. For \(d>1\) every other Fourier mode has modulus strictly less than \(d\) by strict triangle inequality. An element of positive sum therefore becomes strictly positive under large powers. Nonzero positive elements must have positive sum since \(T\) scales sums by \(d\).

Equation (5) gives the additive group of \(\mathbb Z[X]/(X^N-1,f(X)^r-1)\). Imposing the second relation first gives (7). Integer row and column Euclidean reductions isolate a positive pivot with cleared row and column. If a remaining entry is indivisible by it, adding that row into the pivot row and dividing again strictly decreases the pivot. Recurse when it divides the remainder. This gives a divisibility diagonal, and minor ideals are unchanged by each operation and its inverse. Prefix products on the diagonal give exactly (7). For \(r=1\), \(f(z)=1\) implies \(2z-1=z^{d+1}\) away from \(1\), impossible on the circle by moduli. The unique rational preimage of \({\bf1}\) is \({\bf1}/(1-d)\) for \(d>1\). At \(d=1\) take permutation orbits. Finally the stable rank \(N\) bounds the size of every SE representative below. \(\square\)

The BF computation at lag one agrees with [Pillar 14, Theorem 2](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md), which also gives a size-\(q\) presentation.

**Substitution formulas.** Let \(U\) be the matrix of cell indicators, \(D=\bigoplus_i A_{H_i}^{\top}\), \(K=A_B^\top\), \(W=U^\top U=\operatorname{diag}(m_i)\), \(m_i=|H_i|\). For the substituted transpose,
\[
 \begin{aligned}
 T&=D+UKU^\top,\\
 T^2&=D^2+DUKU^\top+UKU^\top D+UKWKU^\top,\\
 {\rm BF}&=\mathcal S\begin{pmatrix}I-D&U\\ KU^\top&I\end{pmatrix},
 &{\cal B}_2&=\mathcal S(I-T^2).
 \end{aligned}                                                             \tag{8}
\]
These are exact gcd formulas in child and base entries. The first two follow by counting internal and crossing steps. The last identity block in the BF presentation clears its row and column by integral subtraction, leaving \(I-T\). This keeps integral extensions between children.

At total size \(a\) put \(V=\operatorname{im}_{\mathbb Q}T^a\), \(J=T|_V\), \(E=J^{-a}T^a\) with codomain \(V\). Even for singular substitutions,
\[
 G=\bigcup_{k\ge0}J^{-k}E\mathbb Z^a,\qquad
 G^+=\bigcup_{k\ge0}J^{-k}E\mathbb N^a,\qquad \delta=J.                   \tag{9}
\]
Ranks stabilize by step \(a\), so \(J\) is invertible, \(ET=JE\), and \(E\) kills exactly vectors that eventually vanish. Thus \([x,k]\mapsto J^{-k}Ex\) is a well-defined ordered isomorphism with (9), including \(V=0\). For out-regular children of degrees \(b_i\), use integral coordinates of differences \(e_u-e_{\mathrm{ref}(i)}\) and a reference vector per cell. Then \(T=\left(\begin{smallmatrix}X&Y\\0&Q\end{smallmatrix}\right)\), where \(X\) acts by child transposes on zero-sum lattices, \(Q=\operatorname{diag}(b_i)+WK\), and \(Y\) consists of the difference coordinates of the images of the reference vectors. The upper right block at lag two is \(XY+YQ\). Cell sums prove the formula. Nonsingular \(X,Q\) certify minimum order. For independent children \(T=UKU^\top\), the rectangular factors \(U,KU^\top\) give a lag-one reduction to \(KW\) over multigraphs. This last reduction need not be simple.

For a further simple minimum, \(C_g[E_m,\ldots,E_m]\) with independent children has minimum order \(gm\). Its traces vanish outside multiples of \(g\) and equal \(gm^k\) at multiples. In any SE representative each strong component with edges has all closed lengths divisible by \(g\), so lengths from a root modulo \(g\) partition it into \(g\) successive nonempty classes (append a common return to compare paths). For class sizes \(s_i\), the number of closed walks of length \(gt\) there is at most \(g(\prod s_i)^t\), by listing vertices. Comparing traces as \(t\) grows forces some product at least \(m^g\), hence order at least \(gm\) by arithmetic-geometric means.

**What minimum means in general.** In the simple category a lower bound is \(\max(\dim V,\text{girth})\) for a graph with a cycle. For fixed essential endpoints all lag-one and lag-two witnesses can be listed by (4) with every entry bounded by the largest entry of the two indicated powers. Each row of each opposite factor is nonzero, so every entry contributes at least itself to a product entry. This works at any fixed lag. More generally an exact descending formula for the SE minimum takes the smallest order among simple candidates of order at most the initial order passing (4) with lag and entries at most \(b\), including the original, and lets \(b\to\infty\). For SSE instead bound chain length, intermediate sizes and all entries by \(b\). The integer minima stabilize by existence of a finite witness for the true minimum. This gives no general stopping test for minimality. The attained minima above and in Theorem 9 require no such search.


## 3. Factor codes and finite windows

A sliding block code reads a fixed finite window at each position. Taking the allowed windows as vertices with the overlap and admissibility rule recovers the original shift by reading the appropriate coordinate, and makes the code one-block. A factor is an onto code. A conjugacy is a code with a code inverse. Entropy is the limiting logarithmic word growth per symbol. Submultiplicativity gives the limit as the infimum by dividing lengths into full blocks and a bounded remainder.

We recall two classical existence theorems as background. For strict entropy increase into a mixing shift of finite type (SFT), **Krieger's embedding theorem** gives an embedding exactly when the source count of points of each *least* period is at most the corresponding target count. For a sofic source of strictly larger entropy than a mixing SFT target, **Boyle's lower-entropy factor theorem** gives a factor exactly when each source least period is divisible by a target least period. See [Boyle, *Lower entropy factors of sofic systems*](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/lower-entropy-factors-of-sofic-systems/221E62C9939D2D6497AB21CA4FFAC1DA) and [the statement of Krieger's theorem](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/encoding-subshifts-through-sliding-block-codes/861CDCF1FD91F8CEFD86C9C8C3A448D8). These are external inputs only for interpreting the following periodic tests as general existence results.

### Theorem 3. Interval periodic tests, magic length and the Fischer cover

For \(d\ge2\), the fixed-point set of the \(k\)-th power on \(L_d\) is nonempty exactly for \(k\ge g\). Hence the lower-entropy factor test onto \(L_d\) is precisely freeness of the source under Boyle's entropy hypothesis. For an essential free source with matrix \(A\) of order \(a\) and entropy below \(\log d\), the embedding test into \(L_d\) has an explicit finite cutoff. Write \(K=\lceil(N-1)/(d-1)\rceil\), take \(r\ge1\) with \(D=\|A^r\|_\infty<d^r\) (maximum row sum), put \(C=\max_{0\le s<r}(\|A^s\|_\infty/d^s)\), and choose \(m\) with \(2a C d^K(D/d^r)^m<N\). Check only
\[
 g\le k<\max(2K+4,rm),\qquad
 P_k(A)\le P_k(L_d),\qquad P_k(A)=\operatorname{tr}A^k-
                    \sum_{j\mid k,\ j<k}P_j(A).                            \tag{10}
\]
When the source has maximum outdegree at most \(d\), \(C=1\).

For any one-block factor between essential vertex shifts, the following finite formula gives both the least possible lift count at a specified place in a word and the shortest magic length (minimum over places). For a target letter \(b\) start at its full fibre \(F_b\). Propagate sets forwards by \(S\mapsto O(S)\cap F_c\) on appending \(c\), and backwards by \(S\mapsto I(S)\cap F_c\) on prepending \(c\). Retain only nonempty sets, with shortest distances \(l(S),r(S)\) in the two searches from all full fibres. Then
\[
 \mu=\min_{S\cap T\ne\varnothing}|S\cap T|,\qquad
 L_{\rm mag}=1+\min_{|S\cap T|=\mu}\big(l(S)+r(T)\big),                     \tag{11}
\]
where \(S\) is forward and \(T\) backward. The right Fischer cover of a strong **vertex shift on its own alphabet** has precisely the distinct rows \(O(i)\) as states, with edge labelled \(j\) from \(O(i)\) to \(O(j)\) whenever \(j\in O(i)\). Its identity code has magic length one. For \(L_d\) all \(N\) states persist.

**Proof.** Step sums of length \(k\) fill \([k,kd]\) integrally by distributing increments of at most \(d-1\). It contains \(N\) for \(g\le k\le N\) and a multiple of \(N\) thereafter. For \(k\ge K\) every displacement occurs, proving mixing. There are \(Nd^s\) paths of length \(s\). Closing each path of length \(k-K\) in \(K\) steps gives at least \(Nd^{k-K}\) marked returns. Proper periods contribute at most \(N\sum_{j\le k/2}d^j\le 2Nd^{\lfloor k/2\rfloor}\), at most half the lower bound once \(k\ge2K+4\). Word growth gives the required \(r\), since the norm is at most the number of paths. Submultiplicativity at \(k=tr+s\) bounds the source trace by \(aD^t\|A^s\|_\infty\). This proves (10), including the remainder correction. Grouping by least period proves the recursion. Divisibility in Boyle's test is equivalent to existence of a fixed point of the corresponding power. Both periodic tests are empty through \(q\) for free graphs.

At the central position of any word the possible symbols are the intersection of the left and right propagation sets. Conversely any common symbol joins the two witnessing paths to a valid path, extendible to a point. Distances count edges from length one. This proves (11) by concatenating shortest witnesses. The searches have at most \(\sum_b(2^{|F_b|}-1)\) states each. For a general labelling the answer depends on that labelling.

The displayed Fischer graph is right-resolving (outgoing labels distinct), strong, presents precisely the given language and has distinct follower sets. For minimality, in any essential right-resolving presentation take a word with fewest nonzero terminal states. Extend it to end in each symbol \(i\) using strong connectivity of the language. Determinism and minimality preserve that count, even after any legal continuation. Every terminal state must therefore allow every continuation after \(i\), and can allow no others. Different \(O(i)\)'s require different states. This proves the claim, since each interval row has a unique first element after a gap. \(\square\)

**Resolving maps.** A right-resolving vertex code is injective on exits from each vertex. For a one-block factor from a strong vertex shift onto a one-step vertex shift this already implies local surjectivity. Choose a target word with a minimum positive number of terminal lift symbols. Every legal extension must preserve this count by right resolution and minimality. Thus every one of those terminal symbols can follow every legal continuation. The same is true after each extension, and every source vertex is reachable from one such terminal symbol. This proves local surjectivity. The left version follows by reversal.

In a right-covering vertex map every base edge \(b\to c\) induces a function \(F_b\to F_c\), one lift from each tail. All finite paths lift, and a diagonal subsequence of lifts on increasing intervals gives surjectivity. Every target point has at most \(\max|F_b|\) lifts, since any larger finite collection would already be distinct on a common finite interval, contradicting forward determinism. Backward sets in (11) are full. Thus \(\mu\) is the smallest rank of a path map, allowing paths of zero edges. Every point has at least \(\mu\) lifts by retaining \(\mu\) distinct symbols at time zero on arbitrarily long intervals and taking a diagonal subsequence. Points seeing a minimizing path arbitrarily far to the left have exactly \(\mu\), since only \(\mu\) forward continuations can emerge. In particular this is the degree on doubly transitive points, in the usual [magic-word convention](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/markov-capacity-for-factor-codes-with-an-unambiguous-symbol/13F1C1D685F90F14902E1A5C4DB8798C).

For the same map, constant degree \(\mu\) is equivalent to absence of a directed cycle in the graph of ordered \((\mu+1)\)-tuples of distinct symbols over one letter with simultaneous lifted transitions. A cycle gives distinct periodic lifts. Conversely distinct two-sided lifts must be pairwise distinct sufficiently far in the past, hence force a repeated tuple. For a bi-cover all maps are bijections and on a strong base the common sheet number \(s\) is the degree. Magic length is one and \(v_q\) divides by \(s\), since uniform division of both optimal laws divides every score and load by \(s\). For a right cover of \(L_d\), the uniform source column law gives \(N/|V|\), while pushing masses bounds the value above by one. If a fibre is nonsingleton, attaining one would force the pushed law to be uniform by (1), with every copy requiring the entire diagonal mass. Thus the upper bound is strict.

**Arbitrary delay in one conjugacy class.** For \(d\ge2\) present \(L_d\) by the paths of \(s\) edges as symbols, shifting the path by one and appending an exit. Projection to the last vertex is right-covering, with inverse reading \(s\) steps of past. A target word of \(t\) vertices leaves exactly \(d^{\max(s+1-t,0)}\) terminal paths, by choosing the unspecified past backwards. Thus its shortest magic length is \(s+1\), although the code has degree one. There are \(Nd^s\) states and both degrees are \(d\), so the value is exactly \(d^{-s}\). Passing to paths of one more edge is a complete out-split by individual exits. This proves SSE at every delay, as well as strictness of each step. Taking \(s=1,2\) gives concrete lag-one and lag-two witnesses by (4).

Finally a strong source factors onto a directed \(b\)-cycle iff \(b\) divides every closed length. Necessity follows by mapping periodic points. For sufficiency take distances along paths from a root modulo \(b\) as in §2. The factor is finite-to-one exactly when the source is itself a cycle. Indeed a branching state gives distinct first returns starting with different exits, whose concatenations produce infinitely many points.


## 4. Shortest resets on tight intervals

A road colouring assigns the \(d\) letters bijectively to the exits at every state of a \(d\)-out graph. The image of a set \(S\) after reading \(w\) is \(Sw\). Write \(\mathrm{rt}\) for the minimum length with \(|Vw|=1\), minimized over road colourings when the graph alone is specified, with empty minimum \(+\infty\). In a fixed colouring a reset is exactly a rank-one word for the edge-label code, with terminal **states** counted. The length here counts transitions. [Trahtman's road colouring theorem](https://arxiv.org/abs/0709.0099) supplies existence on a finite strong aperiodic constant-outdegree graph. Strong connectivity matters if one merely assumes a global gcd of one. Our length proofs are constructive and independent of that theorem.

### Theorem 4. The threshold and optimal colourings

Every positive reset length on a free graph is at least the girth, hence at least \(g\). The bound \(g\) is sharp even on simple primitive graphs. For the tight intervals,
\[
 \mathrm{rt}(L_1)=+\infty,\qquad
 \mathrm{rt}(L_d)=\left\lceil\frac{qd}{d-1}\right\rceil
                 =q+\left\lceil\frac q{d-1}\right\rceil\quad(d\ge3).        \tag{12}
\]
For \(d=2\) set \(n=2q+1\), \(H=q(n-1)\). The following explicit integer sum involves only endpoint walks and bipartiteness. For \(t=n-1+e\) sum over \(t\) ordered pairs \((a_i,b_i)\in\{1,2\}^2\). Start \(x_0=0,\ y_0=n-1\), and add \(a_i,b_i\) respectively. Let \(C_e\) count the strings with \(x_i<y_i\) for \(i<t\), \(x_t=y_t\), and bipartite graph on residues modulo \(n\) with undirected edges \(x_i y_i\) at the steps \((2,1)\) only. Loops obstruct bipartiteness. Then
\[
 \mathrm{rt}(L_2)=n-1+\sum_{e=0}^{H-1}
             [\,\textstyle\sum_{j=0}^e C_j=0\,].
 \quad
 \mathrm{rt}(L_2)=n-1\ \Longleftrightarrow\
 \text{all doubling cycles on nonzero residues are even}.                 \tag{13}
\]
Equivalently the multiplicative order of \(2\) modulo each prime divisor of \(n\) must be even. Formula (13) can be expensive. It does not enumerate road colourings. The proof constructs an optimal colouring from a first contributing string.

**Proof of the lower bounds.** A reset target itself returns along the word. On \(L_d\) a length \(t\) reset needs every displacement modulo \(N\) in \([t,td]\), giving \(t(d-1)\ge N-1\). The only letter on \(L_1\) is a permutation.

**Two letters.** Give each state a bit specifying the letter that moves two. Both letter maps lift to weakly increasing maps of \(\mathbb Z\) commuting with translation by \(n\), because neighbouring steps differ by at most one. For a shortest reset the composite lift has nonnegative consecutive differences divisible by \(n\) with sum \(n\) over a period. Cut after its unique jump, rotating the colouring, so that \(0,n-1\) coincide at the end. They could not meet earlier by monotonicity and minimality. Their actual steps give one of the strings, since shrinking forces opposite bits.

Conversely give the two parts of a bipartition opposite bits. At a shrink take the letter moving the left endpoint two. At \((1,1)\) give the right endpoint one, and at \((2,2)\) give the left endpoint two. At \((1,2)\) either letter works. Monotonicity gives containment of the true image in every prescribed interval. The final interval is a singleton. To bound the sum, use just one exceptional bit at zero. At unequal endpoint bits shrink, otherwise advance both by one or two toward the nearest next multiple of \(n\) of either endpoint, taking at most \(q\) steps until the bits differ. Positive width remains below \(n\). Thus at most \((q+1)(n-1)\) steps suffice, proving (13). For a string of defect \(e\), each neutral step costs one and each expansion costs two. Thus \(\#\mathrm{neutral}+2\#\mathrm{expansion}=e\). This permits sparse evaluation.

For zero defect the edges join \(2i\) to \(i-1\), \(0\le i<n-1\). Translation by two gives exactly the graph of doubling on nonzero residues. For a residue of additive order \(m\) its orbit length is the order of \(2\) modulo \(m\). This length is divisible by the order at every prime dividing \(m\), and each prime divisor of \(n\) occurs as such an \(m\). This proves both criteria.

**At least three letters.** Put \(h=\lceil q/(d-1)\rceil,\ L=q+h,\ s=h(d-1)-q\), so \(0\le s\le d-2\). We shall keep the lifted image at time \(i<L\) inside \([id,N-1+i]\), and at time \(L\) at \(N-1+L=Ld-s\). At a lifted state \(x\) in the current interval the time-\(i\) letter must take a step in
\[
 [1,d]\ \cap\ [(i+1)d-s[i=L-1]-x,\ N+i-x].                              \tag{14}
\]
We construct a graph on the times \(0,\ldots,L-1\). Join a parent to every child in the indicated inclusive ranges, discarding indices outside the time set.
\[
 \begin{array}{c|c}
  j,\quad0\le j<q &[jd+1,jd+d-1]\\
  q+j,\quad0\le j<h &[jd,jd+d-2-s[j=h-1]] .
 \end{array}                                                               \tag{15}
\]
There are no loops. In the second row \(q-(d-1)j\) exceeds the upper offset, using \(q=(d-1)h-s\). Use a proper colouring of the times as the word.

We first justify that such a colouring can be implemented by fixed permutations of exits. At a given state the nontrivial upper bounds (below \(d\)) are distinct, since their residues are \(i-x\bmod N\) and \(L<N\). Each time uses at most one lifted copy. Nontrivial lower bounds (above one) come from two possible lifts. For a first-row parent \(j\) they occur at \(v=jd+r,\ 0\le r\le d-2\), and equal \(d-r\). For a second-row parent \(q+j\) they occur at \(N+v\) with \(v=jd+r,\ -1\le r\le d-3-s[j=h-1]\), and equal \(d-1-r-s[j=h-1]\). Within each list the residue ranges are disjoint. On overlap the indices \(j\) agree and the bounds differ. The representative \(-1\) never occurs in the first list.

For the first list a cap at lift \(v\) is at least \(d+1-r\). For the second list, if \(v\ge0\), a cap at lift \(v\) is at least \(d\) since \(h\le q-1\). For \(v=-1\) only the lift \(N-1\) occurs. A conflicting cap at \(N+v\) therefore requires \(1\le i-v<\text{lower bound}\), exactly covered by (15). Thus for each letter the maximum lower bound is at most the minimum upper bound. Nontrivial extrema remain distinct within each kind. Place the letters in order of increasing upper bound in positions \(1,\ldots,d\). Distinct caps below \(d\) ensure feasibility for the upper bounds. Process lower bounds above one in decreasing order. If a letter occurs too early, move it to its lower bound, shifting intervening letters left. No earlier processed letter moves, since its position is strictly larger than that bound. All caps remain satisfied. The resulting positions are the desired step permutation at this state.

It remains to colour (15). Each child has at most two parents, one from each row. In any induced nonempty set the smallest time lacks a first-row parent. The number of undirected edges is thus strictly below twice the order. Repeated deletion of a vertex of degree at most three and reverse greedy insertion suffice for \(d\ge4\).

For \(d=3\) suppose an induced nonempty set \(U\) has minimum degree at least three. Count parent-to-child arcs even if both directions occur. Each vertex has at most two incoming and two outgoing arcs, so must have at least one of each. Thus all vertices lie in \([0,h-1]\cup[q,q+h-1]\). Call residues \(0,2\bmod3\) single and residue \(1\) double, according to possible parent counts. Every single vertex in \(U\) needs both its children in \(U\), one single and one double. Single children have unique parents, so these single-to-single arcs exhaust the single vertices of \(U\) as targets. Consequently each double vertex in \(U\) has only its double child available and needs both parents. Every vertex thus has its double child in \(U\). This child \(3j+1\) forces both \(j,q+j\) into \(U\) whenever either is in \(U\). Taking the parent of any \(x\in U\) now shows \(\lfloor x/3\rfloor\in U\), hence \(0\in U\).

Starting at zero, the sequences \(3^k-1\) and \((3^k-1)/2\) are forced until they leave \([0,h-1]\), by the single child \(3j+2\) of a single first-row parent and the double child \(3j+1\) of any first-row parent. Take the first \(m=3^k-1\ge h\). Then \(m\le3h-1\). If \(m<q\) it lies in the forbidden middle. Otherwise \(m\) is even, \(q\in\{2h-1,2h\}\), and \(h\le m/2<q\) (for \(h=1\), \(q\ge2\) gives the strict inequality directly). The second sequence then hits the forbidden middle. This contradiction permits deletion at degree at most two and three colours.

Equation (14) proves the reset by induction. Taking \(d\ge q+1\) gives length \(g\), proving sharpness. The constructive upper bounds in both alphabets are at most \((N-1)^2\). \(\square\)


## 5. Substituting automata

### Theorem 5. Exact substitution and the Černý bound

A road colouring of \(B[H_i]\) with \(D\) letters exists precisely when each \(H_i\) has constant outdegree \(b_i\) and \(b_i+\sum_{i\to j}m_j=D\) independently of \(i\). For every such colouring write \(P^a_{ij}\) for its partial map from child \(i\) to child \(j\) under letter \(a\). Its domain consists of those states sent to \(j\). On tuples of subsets of the children let
\[
 (\mathcal T_a S)_j=\bigcup_i P^a_{ij}(S_i\cap\operatorname{dom}P^a_{ij}),
 \qquad
 \mathrm{rt}=\min\{t\ge0:\ \sum_j|(\mathcal T_{a_t}\cdots
 \mathcal T_{a_1} V)_j|=1\text{ for some }a_1,\ldots,a_t\}.                \tag{16}
\]
Here \(V\) denotes the tuple of full sets. The exact language of reset words is given by the same test without minimization. To optimize over colourings take the minimum of (16) over local bijections from letters onto the disjoint union of internal exits and the target children of the base exits. For total size \(n\), testing through \(2^n-n-1\) steps suffices for \(n>1\). This is an exponential finite law. It also tests the Černý inequality by truncation at \((n-1)^2\).

There is a simpler exact law for a uniform substitution. Suppose the base has \(b>1\) states and a fixed road colouring, and children have common size \(m\) and common outdegree \(k\). Take \(k\) internal letters acting within children and external letters \((a,r)\), \(1\le r\le m\), moving child \(i\) to \(ia\). At each tail and each \(a\), use all \(m\) heads of \(ia\) bijectively as \(r\) varies. Write \(\rho_i\) for the shortest base reset ending at \(i\), \(\tau_i\) for the internal threshold of child \(i\) and \(\rho=\min_i\rho_i\). Then
\[
 \rho\le \mathrm{rt}\le\min_i(\rho_i+\tau_i).
 \quad\text{If }(a,r)\text{ always chooses head number }r,\quad
 \mathrm{rt}=\rho.                                                         \tag{17}
\]
In the latter case the entire reset language is the inverse image of the base reset language under deletion of internal letters and forgetting \(r\). In general if the base and all children obey their Černý bounds, so does this colouring, with bound \((b-1)^2+(m-1)^2\le(bm-1)^2\). The equality construction requires no synchronization inside the children.

**Proof.** The degree count gives necessity and permits the local bijections independently. Following a single letter proves (16), hence induction proves the language statement. Before the first singleton a shortest path cannot repeat a subset since the intervening word could be erased. There are \(2^n-n-1\) nonsingleton nonempty subsets. The same union formula composes at every level of a nested substitution, by associativity of relational composition and distribution over unions.

In (17) the occupied children are exactly the image under the projected word. This proves necessity. Lift a shortest base word ending at \(i\), then reset inside \(i\), proving the upper bound. When the external head is prescribed by \(r\), the last external letter of any word with resetting projection leaves a single state. Internal letters preserve singleton size. Finally apply the upper bound at a shortest base target, and expand the squares. \(\square\)

**A second exact law, with rotations.** Suppose all children are copies of the same coloured automaton on \(\mathbb Z/m\), and the external letter \((a,r)\) acts by \((i,x)\mapsto(ia,x+r)\), using every residue \(r\). In the child alphabet enlarged by all rotations, let \(s(w),t(w)\) count internal letters and rotations respectively. Then
\[
 \mathrm{rt}=\min_{w\ \mathrm{resetting\ the\ enlarged\ child}}
                  \big\{s(w)+\max(\rho,t(w))\big\}.                         \tag{17a}
\]
Indeed the image of the full product always remains a product. A reset word must reset both projections. Conversely insert zero rotations until the number of external places is at least \(\rho\), and fill these places with a shortest base reset followed by arbitrary base letters. This proves (17a), with the usual infinite convention. If the child is an optimally coloured \(L_e\), \(e\ge3\), the exact length is \(\rho+\lceil qe/(e-1)\rceil\). In a lifted coordinate the rotations contribute a common sum. The remaining displacement lies in \([s(w),es(w)]\), forcing \(s(w)(e-1)\ge qe\). Theorem 4 attains this with no rotations in the child word. Thus the additive bound in (17) is attained as well as its lower bound on the same uncoloured substitution.

Internal thresholds alone cannot determine the unrestricted answer. With independent equal children over \(L_d\), \(d\ge2\), use the same head-number construction with either an optimal base colouring of Theorem 4 or the constant step names. In the latter every projected letter is a permutation and the threshold is infinite. This also explains why a general bound for *every* synchronizing colouring cannot be inferred from the existence of good colourings.

## 6. Moving a weighted certificate through a shift equivalence

### Theorem 6. A marked Williams transfer

Take (4) with \(A\) certified by a row law \(p\), \(u=M_A^\top p\le{\bf1}\). The mark here is the actual nonnegative matrix \(R\) at level zero of the dimension groups. For each \(k\ge0\) define
\[
  R_k=A^k R,\quad z_k=R_k^\top p,\quad h_k={\bf1}^\top z_k,\quad
  e_k=R_k^\top u-h_k{\bf1}.                                               \tag{18}
\]
Any finite nonnegative combination \(\sum c_ke_k\le0\) with \(H=\sum c_kh_k>0\) proves \(v_q(B)\le1\). More precisely
\[
 v_q(B)\le 1+\frac{\max_j(\sum c_ke_k)_j}{H}.
                                                                            \tag{19}
\]
Equality in this last bound of value \(t\) holds exactly when a probability law supported on the maximizing columns scores \(t\) on every row in the support of \(\sum c_kz_k\) and at least \(t\) elsewhere. For a finite list with all \(h_k>0\), either the certificate works or some probability law \(w\) on target columns satisfies \(e_k^\top w>0\) for every listed \(k\).

**Proof.** Intertwining gives \(M_B^\top z_k=R_k^\top M_A^\top p\), so the indicated combination of \(z_k\)'s divided by \(H\) has exactly the loads in (19). Apply (1) including its equality conditions. If the convex hull of the \(e_k\)'s misses the closed negative orthant, compactness gives strict separation with a nonnegative normal by unboundedness of the orthant. Normalize it to obtain \(w\). Conversely such a \(w\) precludes the combination. \(\square\)

For an \(s\)-sheeted bi-cover, the base-by-lift incidence matrix \(R\) intertwines by unique incoming lifts. Equation (19) at \(k=0\) gives the divided upper bound, even without a reverse witness in (4). The point of the shift version is that one can move the mark through a recoding where **no vertex homomorphism to the certified graph exists**.

Here is an example on the phase set \(\mathbb Z/g\) from [Pillar 58, equation (44)](../astra_datg58_directed_rep_stability_fi_modules_config_spaces_allq/report.md). In the forward graph \(A\) and reflected opposite \(B\) the exits are
\[
 \begin{array}{c|cc}
      &c_i&a_i\\ \hline
 A&c_{i+1},a_{i+1}&c_i,c_{i+1}\\
 B&c_{i+1},a_i,a_{i+1}&c_{i+1}.
 \end{array}                                                               \tag{20}
\]
The centre cycle makes both strong. Every closed walk needs \(g\) advances. Uniform centres give value one in \(A\) on both sides. Out-split each \(a\) of \(A\) by its exit and in-split each \(a\) of \(B\) by its entrance. The same graph results, with one distinct middle vertex for each path \(c_i\to *\to c_{i+r}\), \(r=1,2\), plus the direct rim. Thus (4) holds at lag two. Its forward matrix \(R\) is the product of the two incidence matrices taking a vertex of \(A\) to its split copies and those copies to their parents in \(B\). For uniform centre rows, \(z_0\) is uniform on centres, overloading the \(a\)-columns by giving them \(2q/g>1\). The next mark \(z_1\) has masses \(1,2\) on the two types, uniform within each. After division by three the loads are
\[
                 (q+1/3)/g\quad\text{and}\quad 2/3.                        \tag{21}
\]
This is strict. In fact uniform centre columns and uniform \(a\)-rows give \(v_q(B)=q/g\).

To see why vertex descent misses (21), every rim edge of \(B\) has a two-edge bypass through \(a_i\). In \(A\) an edge ending at \(a_j\) cannot have such a bypass, because its head has a unique predecessor and there are no loops. Hence the rim must map entirely into centres, necessarily by rotation. The only bypass of a centre edge is through the corresponding \(a_{i+1}\). This forces the image of \(a_i\), contradicting \(c_{i-1}\to a_i\) in \(B\). In particular the improvement is over descent to this specified target. General image bounds and the marked transfer have different hypotheses.

## 7. Recovering the phase of an interval

### Theorem 7. A sharp recovery window

Suppose \(D\in\mathrm{QFree}(q)\) contains a copy of \(L_d\). Call the step \(d\) its reference transition. Require that after every exit \(i\to u\) from the interval to its exterior, some continuation returns to \(i+rd\) in a total of \(r\) steps, including the exit, where
\[
  r\le R=\left\lfloor\frac{N-\lfloor N/(d+1)\rfloor}{d}\right\rfloor .
                                                                            \tag{22}
\]
In particular it suffices that the deviating and reference states \(u,i+d\) can be merged by a common word of length \(r-1\) following the reference trajectory on the interval. Then
\[
 |I(u)\cap L_d|\le d\quad (u\notin L_d),\qquad v_q(D)\le1,
 \qquad v_q(D)=1\ \Longleftrightarrow\
 |O(u)\cap L_d|\ge d+1\quad\text{for every exterior }u.                     \tag{23}
\]
The window cannot be increased by one for the asserted entrance bound, even on strong graphs.

**Proof.** Any extra internal edge has clockwise displacement at least \(d+1\) and can return in at most \(q-1\) interval steps, impossible. Put \(k=\lfloor N/(d+1)\rfloor\). Among \(d+1\) distinct tails entering \(u\), two consecutive ones \(i,j\) have clockwise gap \(1\le\Delta\le k\). Follow \(i\to u\) and the continuation belonging to \(j\). The remaining distance \(N-\Delta-rd\) is nonnegative by (22) and at most \((q-r)d\). Close it in at most \(q-r\) steps, allowing zero. The resulting short closed walk is forbidden. Uniform interval rows now load the interval at one and the exterior at most \(qd/N<1\). Equality forces all column mass inside, all interval rows binding, and hence the uniform interval law by invertibility. Its exterior scores are \(q|O(u)\cap L_d|/N\), proving both directions.

For sharpness choose \(d+1\) tails with circular gaps \(k\) or \(k+1\), and add a common head \(u\). Put \(r=R+1\). From \(u\) make private paths of length \(r-1\) to each \(i+rd\) for the chosen tails \(i\). Here \(R\ge2\), since \(k\le q-1\) and \(qd+1-(q-1)\ge2d\). The graph is strong. A simple cycle through \(u\) makes just one such excursion. If \(r>q\) it is long enough. Otherwise, for entering tail \(j\) and branch \(i\), put \(\Delta=(i-j)\bmod N\). Either \(\Delta=0\) or \(\Delta\ge k>N-rd\). The clockwise return distance is \(N-rd\) in the first case and \(2N-\Delta-rd\) in the second, both at least \((q-r)d+1\). Thus the graph is free. Even common suffixes are possible in a partial deterministic labelling. Give each reference edge its own name and copy the corresponding suffix onto each branch. First names at \(u\) differ. This proves sharpness of the entrance conclusion, without asserting a violation of weighted CH. \(\square\)


## 8. A finite test using images of random words

### Theorem 8. Synchronization, stopping and weighted CH

On a strong free graph take a finite alphabet of deterministic maps supported on arcs, covering every arc. Repeated exits are allowed in this theorem, so irregular supports are included. Give the letters positive independent probabilities \(\lambda\), and suppose \(u\) resets. Let \(\pi\) be the stationary law of the resulting state chain. For a random word \(w\) of length \(t\) set
\[
 U_j(t)=\mathbb E\max_{x\in Vw}(M_A)_{xj},\qquad
 L_j(t)=\mathbb E\min_{x\in Vw}(M_A)_{xj},\qquad c=M_A^\top\pi .
                                                                            \tag{24}
\]
Then
\[
 \begin{aligned}
 v_q(A)&\le\max_j U_j(t),\qquad L_j(t)\nearrow c_j,\quad U_j(t)\searrow c_j,\\
 U_j(t)-L_j(t)&\le q(1-\lambda(u))^{\lfloor t/|u|\rfloor}.
 \end{aligned}                                                             \tag{25}
\]
Thus \(\max_j U_j(t)\le1\) is a finite weighted certificate. Such a time exists exactly when \(c\le{\bf1}\) and, for every \(j\) with \(c_j=1\), the following finite directed graph is acyclic. On unordered distinct pairs, draw simultaneous letter transitions that keep the pair distinct, retaining the pairs from which a pair with unequal entries in column \(j\) is reachable (zero steps allowed). Whenever the finite certificate succeeds, \(v_q<1\).

**Proof.** A stationary probability exists by taking a convergent subsequence of Cesàro means of iterated laws. It is positive by propagation along directed paths. Coupling any two starts by the same letters makes them agree on occurrence of \(u\). Independent disjoint blocks give the error in (25) and uniqueness. With stationary initial state independent of the word, the endpoint has law \(\pi\), so the extrema bracket \(c_j\). Prepending a letter can only shrink a word image. Once a reset occurs the two extrema coincide. These facts prove (25) by (1).

At a binding column \(U_j(t)=c_j\) requires constancy on every length-\(t\) image, by positivity of the letters and starting law. A failure is exactly a path of length \(t\) ending at a distinguished pair. Such paths have bounded length precisely in the stated acyclic case, since a cycle gives arbitrarily long paths and truncation from the left gives every shorter length. Strict columns eventually pass by (25). Finally if \(v_q=1\), positivity of \(\pi\) forces \(M_Aw={\bf1}\) at an optimum, hence every \(w_j>0\) by Cramer's rule and all columns bind. Constancy in every column forces each image to be a singleton, since the diagonal entry one distinguishes a row. Powers of a single letter always retain a cycle of length at least \(g\), a contradiction. \(\square\)

**A prime separation for every cutoff.** Put \(n=2q+2=2g\). Use steps one and two except that \(0\to2\) is replaced by \(0\to3\). A simple cycle of length at most \(q\) advances at most \(2q+1<n\). Cycles of lengths \(n,n-1\) exist by using only ones or one ordinary two. Their concatenations at zero realize all sufficiently large lengths (choose the multiple of \(n-1\) modulo \(n\) first), hence the shift mixes. The diagonal entries of \(AA^\top,A^\top A\) at 3 differ, proving nonnormality.

A module is a vertex set on which every exterior vertex has constant adjacency in each direction. Prime means no proper module with at least two members. By strong connectivity a proper nonempty module has an entering row, so here a nonsingleton one must equal a two-head row. Consecutive heads have different numbers of exits outside the pair, since they form an oriented edge. The exceptional pair \(\{1,3\}\) is distinguished by 2. Moreover any two vertices have a directed path of length at most \(q\) in one direction. Take the shorter displacement at most \(q+1\le2q-1\). Use twos on odd residues, with one initial or final unit step when needed, or both for an even-to-even displacement. In the last case the even displacement is at most \(2q-2\), so the step count is at most \(q\). Thus every homomorphism to a free graph is injective.

Uniform rows fail at column 3 of indegree three. For a constant-outdegree graph the Parry transition is uniform on exits (constant right eigenvector), so its vertex law is the normalized left eigenvector. Here put
\[
 e=2^{-(n-2)},\quad a=\frac{4-e}{4+e},\quad
 p_2=(3-a)/4,\qquad p_i=1+(-1/2)^{i-2}(p_2-1)\quad(2\le i\le n+1),
                                                                            \tag{26}
\]
reducing subscripts modulo \(n\). Then \(p_0=a,\ p_1=(3-a)/2,\ p_3=(9+a)/8\). For \(i\ge4\) in this indexing the recurrence \(2p_i=p_{i-1}+p_{i-2}\) is immediate. At 2 and 3 the right sides become \(p_1\) and \(p_0+p_1+p_2\), as required. Summing \(2p_i+p_{i-1}=3\) except for \(3-a\) at 2 gives total \(n-a/3\). Since \(a>3/5\), \((1+2q)p_3>(1+2q)6/5\ge n\). Thus even this stationary law fails.

We construct another letter law with a strict finite certificate. Write \(E_j=2j,\ O_j=2j+1\) modulo \(2g\), and use cycles as unit circulations. Let \(C\) be the odd step-two cycle. Let \(C_j\) insert \(E_j\) between \(O_{j-1},O_j\) and let \(K\) replace \(O_0,O_1,O_2\) on \(C\) by \(O_0,E_1,E_2,O_2\). Define
\[
 F=3q C+q K+(q-1)\sum_{j=2}^q C_j,\quad B=g^2,\quad
 S=gB+q^2-q+1 .                                                           \tag{27}
\]
Its visit counts are \(B-q[j=1]\) at odd vertices, and \(0,q,2q-1,q-1,\ldots,q-1\) at the evens in order. They sum to \(S\). At \(O_0\) the unnormalized load is \(gB\). At \(O_1\) it is \(B-q+q(B+q)\), at \(O_2\) it is \(B+q(B-q+2q-1)\), and at each later odd vertex it is \(B+q(B+q-1)\). These last three expressions equal \(S-1\). At even vertices it is at most \(qB+g(2q-1)=S-3\).

Add full support by taking \(F'=(6q+3)F+H+G\) where \(H\) uses all unit steps and \(G\) goes \(0\to3\to4\), then by twos to \(0\). The two added cycles cost at most \(2(1+3q)\) in any load, leaving positive integral slack. They cover all remaining arcs, since \(K\) covers \(2\to4\) and \(C\) covers odd twos. Divide each row by its visit count to obtain a stochastic kernel, whose stationary law is the normalized visits by flow conservation. Let a letter choose an exit independently at every vertex with those probabilities. This finite alphabet has all deterministic choices.

To see a reset directly, every start reaches 1 in exactly \(n-1\) steps. Choose the required displacement in \([n-1,2(n-1)]\). If only twos are needed the start is odd. Otherwise first use a unit step if the start is even, then all needed twos on odds, then the remaining ones. In the sets of states reaching 1 in exactly \(k\) steps choose one transition per state to the preceding set, for \(k=n-1,\ldots,1\). These choices give a single word \(u\). With \(S'\) the total visits of \(F'\), take \(m=\lceil qS'/\lambda(u)\rceil\). At \(t=m(n-1)\) the error in (25) is at most \(q/(1+m\lambda(u))<1/S'\) by the binomial inequality. This proves finite stopping with rational data. This alphabet uses repeated exits. Its role is to certify the game, independently of optimization over bijective road colourings.

**Separation from Theorem 7.** No \(L_d\) with \(d>2\) fits the outdegree, and an \(L_2\) would be a proper closed set in a strong graph. A \(g\)-cycle must advance exactly \(2g\) and hence either consists of odd twos or uses the exceptional three and one unit step. In the first case deviate at 1 by a unit step. In the second case deviate at 0 by a unit step. These deviations leave the rim. Indeed in the second case the rim skips 1 and 2. Through \(r\le\lceil g/2\rceil=R\) the deviating path cannot use a three and advances at most \(2r-1\). The reference advances \(2r\) in the first case and at least \(2r\) in the second, with both displacements below \(2g\). Thus no such rim passes (22). Conversely the graphs in Theorem 9 pass (22) on their centre rims in two steps, while equality rules out Theorem 8.

## 9. Conjugacy at minimum order can lose almost the entire value

### Theorem 9. Arbitrarily large separation in a prime SSE class

For every \(h\ge3\) there is a primitive prime free graph \(D_h\) such that \(D_h\) and its opposite are SSE, both nonnormal and irregular, and each has minimum possible order \((h+1)g\) even under SE. Put
\[
 a_0=0,\qquad a_j=(1-a_{j-1})/q=\frac{1-(-1/q)^j}{q+1},\qquad
 T_h=\left(\sum_{j=1}^h a_j\right)^{-1}.
\]
Then
\[
                v_q(D_h)=1,\qquad v_q(D_h^{\rm op})=T_h/g<1,
                \qquad \lim_{h\to\infty}T_h/g=0.                            \tag{28}
\]
They have the same ordered dimension triple, BF group, Parry entropy, zeta function and periodic orbit counts at *every* length. In vertex coordinates the shortest language window distinguishing them up to alphabet permutation has length two.

**Proof.** At every \(i\bmod g\) place a centre \(c_i\) and a private chain
\[
 c_i\to x_{i,1}\to\cdots\to x_{i,h}.
\]
Keep \(c_i\to c_{i+1}\). From every chain vertex add exits to \(c_{i+1},c_{i+2}\), and at the last add \(c_{i+4}\), interpreting the targets as a set. All vertices reach the rim and are reached from it. A first return to the centres advances by a positive integer at most its length, choosing a listed displacement when targets coincide. Every cycle visits a centre, so needs at least \(g\) steps. Both \(g\) and \(g+1\) occur by replacing a rim edge by a two-step path. As in §8 this gives mixing. Chain vertices have indegree one and outdegree at least two, so the matrices are nonnormal and the two degree lists are nonconstant.

A proper module is contained in one entering row, hence has at most one chain vertex. If it contains two centres, one of their private first exits lies outside and distinguishes them. For a mixed pair the centre has a predecessor outside the pair distinct from the unique predecessor of the chain vertex, since at least the rim predecessor and \(h\) chain vertices enter the centre. This proves primeness, invariant under reversal.

Out-split the last chain level into individual exits, then the preceding level into individual exits to centres or newly named states, and continue down to level one. Every internal vertex now specifies its remaining path to the next centre. Its past back to a centre is unique, since before splitting each chain vertex had only its private predecessor, and that predecessor now has exactly one copy using the given successor. The resulting graph has a distinct internally disjoint chain for **each** centre-to-centre first-return path, retaining direct edges. The opposite graph admits the transpose sequence of in-splits to the opposite of this expansion. Reflect the centre indices by \(i\mapsto-i\). The reverse of a length-\(r\) channel from \(i\) to \(i+s\) now runs from \(-i-s\) to \(-i\), with unchanged displacement. Translation invariance gives a bijection on channels of each length and displacement. This proves SSE by \(2h\) elementary steps up to relabelling. It gives an explicit forward-time conjugacy despite the use of reversal to specify the second graph.

Every private column forces its unique row in a determinant expansion. The remaining last-level rows and centre columns form the circulant with distinct shifts from \(\{1,2,4\}\). If a shift coincides with another then \(g\mid3\) and \(z+z^2\ne0\) on the \(g\)-th roots. Otherwise a zero of \(z+z^2+z^4\) on the unit circle forces \(|1+z|=1\), hence \(z^3=1,\ z\ne1\). But \(1+z+z^3=2+z\ne0\). Thus the determinant is nonzero, proving minimality by §2.

Uniform centre columns in \(D_h\) give scores one on the rim and at least \(2q/g\) elsewhere. Uniform centre rows give load one on the rim and at most \(q/g\) elsewhere. In the opposite graph specify total masses by level, spread uniformly over phases, with level zero the centres. Take column masses \(p_{h-j}=T_h a_j\) for \(0\le j\le h\) and row masses \(y_j=T_h a_j\). Both sum to one. At every positive level \(r\) the score is
\[
 (p_r+q p_{r-1})/g=T_h/g.
\]
A centre scores at least \(q/g\) since at least one member of every level enters it in the original. Here \(T_h<q\) since \(a_1=1/q\) and subsequent terms are positive. Dual loads at levels \(0\le r<h\) are \((y_r+q y_{r+1})/g=T_h/g\), and the last load is \(y_h/g\). This proves (28), including the limit by the displayed closed form.

One can also compute the common determinant polynomial on just the centres. Write \(P_{ij}=[j=i+1\bmod g]\) in row convention, with \(J\) the set of distinct residues of \(1,2,4\) modulo \(g\). Define
\[
 F(z)=zP+\left(\sum_{r=1}^{h-1}z^{r+1}\right)(P+P^2)
                      +z^{h+1}\sum_{s\in J}P^s,\qquad
 \det(I-zA)=\det(I_g-F(z)).                                               \tag{29}
\]
Indeed the internal adjacency \(D\) is strictly upper triangular in chain order, so \(I-zD\) has determinant one and polynomial inverse \(\sum_{r=0}^{h-1}z^rD^r\). Clearing the off-diagonal blocks by this inverse subtracts precisely the first returns in (29) from the centre identity. At \(z=1\) these are unimodular operations, giving \({\rm BF}(A)=\mathcal S(I_g-F(1)^\top)\). A formal verification of the zeta identity follows by differentiating the determinant one column at a time. Dividing by the determinant gives logarithmic derivative \(-\operatorname{tr}((I-zA)^{-1}A)\), so integration with constant term zero for the logarithm gives
\[
              \det(I-zA)^{-1}
                =\exp\left(\sum_{k\ge1}\operatorname{tr}(A^k)z^k/k\right). \tag{30}
\]

The invariants in (5) agree by the explicit chain. The conjugacy bijects marked periodic points and hence least-period orbits by (10). The Artin–Mazur series is also given by (29)–(30). Transposing bijects finite paths by reversal, so entropy agrees. For clarity, for positive Perron vectors \(Ar=\rho r,\ l^\top A=\rho l^\top,\ l^\top r=1\), the Parry probabilities \(l_i r_i\) and transitions \(A_{ij}r_j/(\rho r_i)\) are stationary by substitution. The mean negative log transition is \(\log\rho\) by cancellation of the stationary endpoint terms, unchanged on transposition. In this family existence can be seen directly. Give the centre right weight one and solve from the last level backwards using \(\rho r_h=|\{1,2,4\}\bmod g|\), \(\rho r_j=2+r_{j+1}\) for \(1\le j<h\). The centre equation \(\rho=1+r_1\) has a unique solution above one by continuity and strict decrease of the right side. Left weights proportional to \(\rho^{-j}\) satisfy the chain equations and then the centre equation by pairing with the right vector and using translation symmetry. Conjugating by the diagonal of the right vector makes all row sums \(\rho\), proving it is the spectral radius by the maximum norm.

Finally, one-symbol languages up to renaming record only the common order. In length two the bit “some symbol has just one successor” is false forward and true backward. This one bit is minimal for separating the pair. The full two-symbol relation recovers (1) on every essential simple presentation. No invariant under arbitrary conjugacy can effect the separation. \(\square\)


## 10. Open questions and exact verification

### Questions suggested by the proofs

1. **Marked descent.** For a primitive free graph with no smaller free homomorphic image, which splittings admit a certified law on the split graph whose marks (18) have convex hull meeting the nonpositive orthant on amalgamation? Can a bound on the number of shifts be obtained from the chain of split partitions? The separator in Theorem 6 gives a finite obstruction for each proposed list.
2. **Recovery away from intervals.** For a periodic reference path, varying the allowed recovery length by tail yields a family of forbidden pairs of entrances, by the closing argument of Theorem 7. Which nonuniform choices force the required weighted capacity for a general certified subgraph? The common-head construction rules out a uniform increase of (22) even on intervals.
3. **Which stationary laws suffice?** On a primitive prime free graph with \(v_q<1\), when does a positive circulation have normalized visits with all loads strictly below one? Theorem 8 then applies to a full-support random map law. Indeed sufficiently long walks from all vertices to a fixed target give a reset by the same backwards choice of layers. To see existence of a common length, closed lengths at the target have gcd one, since inserting any cycle in a round trip shows that this gcd divides the cycle length. Modulo any one closed length, residues of closed walks form an additive subgroup and therefore fill all residues. Take one representative each and pad by multiples of the chosen length. The remaining issue is the circulation constraint. On the equality boundary one must also allow smaller supports, as Theorem 9 illustrates.
4. **Binary arithmetic and minimum presentations.** How large can the defect in (13) be? It reaches at least two. Is there a shorter arithmetic formula using the cycles of doubling after the first defect? Separately, when does the stable rank in (9) give the minimum simple order for a singular substitution? The uniform independent cycle demonstrates that the gap can be arbitrarily large.

### Finite verification

The accompanying [standalone verifier](verify_astra_datg59.py) uses Python integers, rational numbers, Euclidean Smith reduction, fraction-free determinants, integer polynomials and finite sets of states. It has no third-party dependency. The main sample is \(q\in\{2,3,4,5,7\}\). In the table, every comparison concerns only the indicated finite instances.

| Results | Exact comparisons |
|---|---|
| Theorems 1–2 | For \(1\le d\le4\), interval game laws, power actions and their Smith factors, both coinvariants against the companion presentation, and the first fully positive power for \(d>1\). Proper splits, both preservation examples, the block formulas for two kinds of substitution, and the independent-cycle reduction are checked separately. |
| Theorem 3 | Least-period recursion, finite embedding comparison, identity, two-sheet and collapsing right covers, a cyclic factor and the two successive path presentations. The searches in (11) recover magic lengths one, two and three. |
| Theorem 4 | 192 interval colourings for \(2\le q\le24,\ 2\le d\le9\) and \(q\in\{31,45,46,63\},\ d\in\{2,3\}\). Every row is a permutation of the exits and each exhibited word resets. The binary defect search finds excesses zero, one and two, including length 92 at order 91. Independent breadth-first searches over all 1,360 binary colourings up to simultaneous renaming at orders 5, 7, 9 and 11 confirm the minima. |
| Theorem 5 | Direct state images against the child-set rule, projection and last-head law, rotating lifts and both thresholds on \(L_2[L_3,\ldots,L_3]\). Full subset searches on the two smallest products check the latter lengths independently. |
| Theorems 6–7 | The two factorizations and transported loads in (20)–(21), the unique bypass constraint, recovery with both equality outcomes and the first failing window for \(d\in\{1,2,3,5\}\). |
| Theorem 8 | Primeness by closure of every pair, all short distances, all candidate rims, both failed laws, exact circulation, a reset and the rational stopping bound. Direct counting of word images on the first three sample cutoffs compares (24)–(25) on a tight interval and a slack interval. |
| Theorem 9 | At \(h=3,4\) all elementary products, the expanded channels, reflection, the composite lag \(2h\), prime closure, nonzero determinant, Smith factors and matching game laws. Equality in (29) is checked at \(n+1\) integers. Both degrees are at most \(n=(h+1)g\), so interpolation checks the whole polynomial of each sampled pair. |

The command from the project root was

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg59_directed_sft_williams_sse_bowen_franks_sync_allq/verify_astra_datg59.py
```

The measured wall time was **5.31 seconds**, with **29,744 KiB** maximum resident set size, **exit status 0** and **zero warnings**. The directory contained no `__pycache__` or `.pyc` artifacts after the run. Finite verification does not establish the universal statements or the classical existence theorems recalled in §§3–4.

The results above certify specified families and give obstructions to forgetting the presentation. **Unrestricted all-\(q\) Caccetta–Häggkvist remains open**, as in the [recent literature on minimum outdegree and directed cycles](https://arxiv.org/abs/2611.22909).

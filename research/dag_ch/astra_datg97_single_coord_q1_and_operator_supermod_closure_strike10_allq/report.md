# Scalar-coordinate compression at twice the girth minus one

**Directed Algebraic and Topological Graph Theory · Pillar 97 · All-\(q\) closure strike 10**

## Abstract

Write \(g=q+1\). On **every** \(q\)-free digraph of order at most \(2g-1\), real and complex scalar-coordinate exponential compression satisfy the entropy lower bound \(\log q\). The combinatorial result is more precise. In that range a cover of all open rows of cost less than \(g\) having a unit price forces exactly a \(g\)-cycle with one position replaced by a \(g\)-cycle. Every other graph admits deletion packings. We handle the exception by a single-coordinate resolvent argument which also allows many separated substitutions, arbitrary independent cells and partial joins.

All cyclically layered digraphs, including all bipartite digraphs, satisfy the bound at the actual girth in every block dimension. A negative-penalty construction with a strict limiting breach needs at least \(q+3\) surviving dimensions. We give an exact differential formula for phase dependence, two incomparable tests using hollow matrix powers, and an equivalence explaining why separating from **existence** of the unrestricted supermodular certificate would require a weighted CH counterexample. Universal \(Q_1\) and weighted CH remain open in this work.

## 1. Conventions and preliminary lemmas

Use finite nonempty simple digraphs. Freeness means there is no positive closed directed walk of length at most the integer \(q\ge2\), equivalently no cycle of that length, since a shortest closed subwalk is a cycle. Put \(O_i=\{j:i\to j\}\), \(I_j=\{i:i\to j\}\), \(C_i=V\setminus\{i\}\), \(A_{ij}=[i\to j]\), \(I_T=\bigcap_{j\in T}I_j\), \(M=I+qA\). The simplex is \(\Delta\). Our games are
\[
 \begin{split}
 v_q&=\max_{w\in\Delta}\min_i(Mw)_i=\min_{p\in\Delta}\max_j(M^\top p)_j,\qquad W=[v_q\le1],\\
 Z_H(S)&=\operatorname{tr}\exp(H[S]),\qquad
 e^{\Gamma_a^{\mathbb F}}=\inf_{H=H^*}\max_i Z_H(C_i)/Z_H(O_i),\qquad
 Q_a^{\mathbb F}=[\Gamma_a^{\mathbb F}\ge\log q].
 \end{split}                                                        \tag{1.1}
\]
Here \(H[S]\) acts on the sum of the \(a\)-dimensional coordinate spaces at \(S\), over \(\mathbb R\) or \(\mathbb C\). The empty trace is zero. Ratios are for sinkless graphs. A sink settles the undivided inequality \(q Z_H(O_i)\le Z_H(C_i)\). A breach requires **all** strict reverses at one finite \(H\). We use the compression formulation of [Pillar 52, §7](../astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/report.md) as the definition throughout. Substituting \(H_{jj}=\log w_j\) on the diagonal for positive probabilities and passing to the closed simplex gives \(Q_1^\mathbb C\Rightarrow Q_1^\mathbb R\Rightarrow W\). Uniform column play gives \(1+q\delta^+\le n\) under \(W\).

For the minimax identity, separate the convex hull of the columns from the open orthant strictly above the left value in every component. The normal towards the orthant is nonnegative and normalizes to a probability, proving the upper bound. Averaging gives the reverse. This argument works for every finite real matrix. For completeness, separation here follows by taking closest points of the hull and the closed orthant moved up by \(\epsilon>0\). Their unit difference vector supports both sets by differentiating squared distance along line segments. Pass to a convergent subsequence as \(\epsilon\downarrow0\).

The distinction in [Pillar 60, §3, D95](../astra_datg60_grand_50pillar_synthesis_and_allq_strike3/report.md) matters. There a coherent block with **positive average** surplus is combined with an independent scalar correction on the same sites. To see the mechanism, let \(Mw=M^\top p=\mathbf1\) for strictly positive probabilities, \(s_i=qZ(O_i)-Z(C_i)\), \(\alpha=p^\top s>0\). Then \(u=M^{-1}(\alpha\mathbf1-s)\) has zero sum, since \(\mathbf1^\top=p^\top M\), and \(M\) is invertible by its determinant modulo \(q\). For sufficiently large \(t\), the second coordinate with exponential weights \(u+tw>0\) adds \(\alpha\mathbf1-s\) to the surplus. The resulting second-coordinate obstruction does not give a scalar-coordinate witness. Our proof locates the exact exception to a packing argument in a new order range and treats it at dimension one. We use the notation and comparison problems of [Pillar 69](../astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/report.md).

### 1.1. Compression and packing

For any nonnegative convex scalar function \(f\) on a spectral interval, put \(F(S)=\operatorname{tr} f(H[S])\). For \(S\subseteq B\),
\[
 F(S)\le\operatorname{tr}(\Pi_S f(H[B])) .                          \tag{1.2}
\]
Expand each unit eigenvector of the compression in an eigenbasis of \(H[B]\) and apply scalar Jensen with squared overlaps. For strict convexity, equality means each of those vectors belongs to an eigenspace, equivalently \(S\) reduces the larger compression. In particular \(F\) is increasing, and sets inside \(B\) with nonnegative coefficients of total load at most one per site have weighted trace at most \(F(B)\). This also proves the pinching inequality by summing over a partition.

Packing \(K\) means there are \(p\in\Delta,\lambda\ge0\) with
\[
 \lambda_{hi}=0\ (h\in O_i),\qquad
 \sum_{i:j\in O_i}\lambda_{hi}\le p_h,\qquad
 \sum_h\lambda_{hi}=q p_i .                                      \tag{1.3}
\]
Applying (1.2) inside \(C_h\) and summing gives \(q\sum_i p_i F(O_i)\le\sum_h p_h F(C_h)\). A stationary probability for any finite stochastic matrix exists by averaging the first \(N\) iterates of any probability and passing to a convergent subsequence, since the endpoint difference divided by \(N\) tends to zero.

### 1.2. The cyclic orders used in the proof

**Cyclic order lemma.** On the same finite set of \(m>1\) labels take two cyclic orders \(H,F\) with no common consecutive ordered pair and no four labels in reverse cyclic orders. Then \(m\) is odd and one order advances by two positions in the other.

**Proof.** We necessarily have \(m\ge3\). Fix a label \(a\) and let its successors be \(b\) in \(H\), \(c\) in \(F\). Write the orders as \(H=a\,b\,X\,c\,D\), \(F=a\,c\,Y\,b\,E\), where the capital letters after labels denote lists. A label in both \(X\) and \(Y\) would give a reversed quadruple with \(a,b,c\). Thus \(X\) occurs in \(E\) and \(Y\) in \(D\). Each occurrence preserves order, since a reversed pair from \(X\) gives a reversed quadruple with \(a,c\), and similarly for \(Y\) with \(a,b\).

Suppose \(X,Y\) are both nonempty. The first label \(d\) in \(E\) is outside \(X\), since otherwise both successors of \(b\) would coincide. Similarly the first label \(e\) in \(D\) lies outside \(Y\). Both therefore occur in both ending lists. In \(H\) the label \(d\) must follow all of \(Y\). Otherwise for \(x\in X\) and a later \(y\in Y\) the orders on four labels would be \(a,x,d,y\) and \(a,y,d,x\). Similarly \(e\) follows all of \(X\) in \(F\). In particular \(d\ne e\). Now \(H\) contains \(b,c,e,d\) and \(F\) contains \(b,d,e,c\), impossible. Hence at each label one order's successor advances two positions in the other.

For \(m>3\) these advances cannot both be two at one label. In that case the orders start \(a,b,c\) and \(a,c,b\). The remaining labels must occur in the same order since any inversion forms a reversed quadruple with \(b,c\). This forces a common adjacency. Number the positions of \(H\) cyclically, swapping the orders if necessary so that \(F(i)=i+2\) for some \(i\). If \(F(i+2)\ne i+4\), then \(z=F(i+2)\) has \(F(z)=i+3\). We have \(z\ne i+1\) by the exclusion of two simultaneous advances, \(z\ne i\) by cyclicity, and \(z\ne i+2,i+3\). Now \(H\) contains \(i,i+1,i+3,z\) and \(F\) contains \(i,z,i+3,i+1\). This contradiction propagates the step of two. Its orbit is the full set by cyclicity, forcing \(m\) odd. The claim for three labels is immediate. \(\square\)


## 2. The order threshold and the unique exceptional cover

An open cover is a vector \(x\ge0\) with \(x(O_i)\ge1\) at every vertex. Call it deficient at a root if
\[
                     x(V)<g,\qquad x_h=1
                     \quad\text{for some }h.                         \tag{2.1}
\]
Prices can be capped at one. Use \(D(C_g)\) for a directed \(g\)-cycle with one position replaced by a second directed \(g\)-cycle, using all joins from the preceding position and to the next position.

**Theorem 2.1.** At order \(n\le 2q+1\), the only \(q\)-free digraph admitting (2.1) is \(D(C_g)\). Every other sinkless free graph in this range admits, for every deletion \(h\), a fractional packing of \(q\) successor sets avoiding \(h\), with load at most one at each site. In particular these graphs satisfy \(K\) and pass the compression inequality for every nonnegative convex function and arbitrary block dimensions.

**From covers to packings.** Use the incidence matrix restricted to rows avoiding \(h\) and columns other than \(h\). By finite minimax the minimum over row mixtures of the largest load equals the maximum over unit prices of the smallest row price. Scaling shows that its reciprocal is both the maximum packing mass and the minimum cover cost on this matrix. The eligible family contains row \(h\), and in a sinkless graph the value is positive. Adjoining price one at \(h\) covers the other rows. Thus absence of (2.1) gives the asserted packings. Reduce each to mass \(q\), divide by \(q\), and take a stationary law \(p\) of the resulting stochastic matrix by a subsequential limit of Cesàro averages. Multiplying each mass-\(q\) packing by \(p_h\) gives \(K\).

On the exceptional graph denote the outer singletons following the rim by \(y_1,\ldots,y_q\). Put price \(1/g\) on every rim point, \(1-1/g\) on \(y_1\), and one on the remaining singletons. Every row gets one and the total is \(g-1/g\). We prove uniqueness next.

### 2.1. Reduction to a Hamiltonian cycle

Work at the smallest order admitting (2.1) at this cutoff. We will obtain order \(2g-1\), so this will classify every graph in the stated range. Keep a root fixed. Minimize the total over covers in the unit cube with this root price fixed, and choose an extreme minimizer. Such a point exists by compactness, for example by successively minimizing each coordinate on the optimal face. A segment through the resulting point would preserve every minimized quantity and hence both endpoints would coincide. Every coordinate is positive, since deleting a zero site preserves the conditions. No site is unseen. An unseen nonroot could be deleted, and if the root were unseen we could delete it and raise any remaining price to one, still below the budget. These arguments remain valid in any subgraph retaining the cover.

Whenever a row hits a unit price, retain just one such arc. Two distinct rows cannot be reduced to the same unit head. Indeed merge their tails, retaining the common exit, redirect all incoming arcs to the merged site and give it the sum of the old prices capped at one. Neither tail is that common head. All rows are still covered, and a merged root still costs one. A simple cycle through the merger lifts by choosing the old tail entered by its preceding edge, since both tails have the same exit. This contradicts minimality. Every unit is still seen, so there is now exactly one singleton row per unit. A singleton row cannot be covered by a fractional head.

Let \(f_0\) count the fractional prices. At the chosen extreme point, tight rows restricted to these columns span dimension \(f_0\), since otherwise a nonzero null direction permits both small perturbations. Tight rows meeting a unit have no fractional head by positivity. There are exactly \(f_0\) remaining rows. Thus they are all tight and their square incidence matrix is invertible. A fractional price cannot have only one predecessor. Its price could be transferred to another head of that tight row without exceeding one, and the zero site deleted. Including the unit rows yields an invertible adjacency matrix of the trimmed graph. A nonzero permutation term supplies a cycle cover. Two disjoint cycles would need at least \(2g\) vertices, so it is a Hamiltonian cycle \(H\).

Label sites in the order of \(H\), modulo \(n\), with ordinary edges \(i\to i+1\). Write \(z_i=x_{i+1}\). On these indices let \(T\) have edge \(i\to j\) for each extra arc \(i\to j+1\). Unit indices \(z_i=1\) are isolated in \(T\). Every other index has both an incoming and an outgoing edge by the preceding paragraph and tightness. In particular
\[
                       z_i+\sum_{i\to j\text{ in }T}z_j=1.        \tag{2.2}
\]
An edge of \(T\) corresponds to the closed cyclic interval \([i,j]\) in the order \(H\), saving the forward distance from \(i\) to \(j\) by using the shortcut. For any disjoint family of such intervals the total saving is at most \(n-g\), since all shortcuts can be taken on one circuit.

Choose at each site the farthest successor in the forward order of \(H\), and let \(F\) be a cycle of this map. Its length is \(k\ge g\). Each selected step covers an interval of target prices, from just after the tail through the head, of total at least one. On a full circuit of winding \(w\) these intervals cover each position exactly \(w\) times. Thus
\[
                           w x(V)\ge k,\qquad w\ge2.              \tag{2.3}
\]

### 2.2. The two cyclic orders

Use the order of \(H\) restricted to the \(k\) sites of \(F\), and the order along \(F\). They cannot contain a reversed cyclic quadruple. If \(a,b,c,d\) in the first occur as \(a,d,c,b\) in the second, concatenate the \(H\)-segment from \(a\) to \(c\) with the \(F\)-segment from \(c\) to \(a\). The site \(b\) splits this closed walk into two positive closed walks. The complementary two segments similarly split at \(d\). This gives \(n+k\ge4g\), impossible.

Group consecutive common sites into maximal runs where both restricted orders give the same next site. The two cyclic orders cannot coincide by (2.3), since then the winding would be one. Passing to runs retains the prohibition on reversed quadruples by choosing one representative in each of four runs. Let \(m\) count the runs. In each run take \(s_i\) internal \(F\)-steps, with \(U_i\) extra sites of \(H\) in the gaps of those steps. Set \(s=\sum s_i\), \(U=\sum U_i\), and let \(B\) count extra sites in gaps between runs along \(H\). Thus \(k=m+s\), \(n=m+s+U+B\). The disjoint internal target intervals cost at least \(s\) and save \(U\) sites. When \(U_i=0\) each internal target of run \(i\) is a unit, since the farthest edge is the ordinary edge. The winding of the two run orders is still \(w\), by counting crossings of any one boundary. For \(w\ge3\) the cyclic order lemma of §1 gives \(m=2w-1\) with \(H\) advancing by two in the run order of \(F\). Indeed if \(F\) advanced by two its winding would be two, whereas the inverse of the step by two has step and winding \((m+1)/2\).

For \(w=2\), each transition between runs advances at least two places in the restricted order of runs along \(H\), and their advances sum to \(2m\). Hence every transition advances exactly two places, and \(m\) is odd since the transitions form a single cycle.

We exclude \(w=2,m\ge5\) explicitly. Index the runs along \(H\), with gap sizes \(B_i\) after them. A transition out of run \(i\) jumps over the next run and both adjacent gaps, saving \(1+s_{i+1}+U_{i+1}+B_i+B_{i+1}\). Take any independent set of indices on the \(m\)-cycle. Its jumps have disjoint shortcut intervals, including when one ends at the start of the run whose end initiates the next jump, since the shortcut intervals omit their final target. Add internal shortcuts in all runs not jumped over. Their intervals are disjoint from the jump intervals. Consequently the weights
\[
                 c_i=1+s_{i+1}+B_i+B_{i+1}
\]
on any independent set sum to at most \(n-g-U\). Delete any index \(i\) and split the remaining path into two independent sets. Using \(\sum c_i=k+2B\) gives
\[
     c_i\ge 2g-k=\delta+B+U,\qquad
     s\ge m(\delta-1+U)+(m-2)B,\qquad \delta=2g-n\ge1.           \tag{2.4}
\]
At least \(m-U\) jumps cross a run with no extra internal site. Their rows have no unit target since their farthest edge is not ordinary. They are therefore supported on the two intervening gaps with the initial sites of the following runs included, omitting the forced internal targets. These sets use each site outside the internal intervals at most twice. Thus \(2x(V)\ge 2s+m-U\), at least \(2g\) if \(s\ge B+2U+\delta\). By (2.4) this follows unless \(\delta=1,U=B=0\). In that case \(s\ge1\) also suffices, and \(s=0\) would leave no unit index since all farthest arcs skip a site. This proves the exclusion.

We are left with \(m=2w-1\) runs in which the order of \(H\) advances by two in the order of \(F\). This includes \(w=2,m=3\). Continue to use \(\delta=2g-n\).

### 2.3. The cost of a jump

From here on index the runs along \(F\). Let \(B_i\) count extra sites on the \(H\)-path from the end of \(i\) to the start of \(i+2\). Write \(Y_j\) for the set consisting of the initial site of run \(j\) and the \(B_{j-2}\) sites preceding it in that gap. These sets and the internal target intervals partition the sites. Set
\[
 r_i=1+s_i,\quad R_i=r_i-B_{i-1},\quad
 R_i=a_{i-1}+a_i,\quad h_0=\delta+U.                              \tag{2.5}
\]
The equations for \(a\) have a unique real solution by alternation around an odd cycle.

Use the \(F\)-steps inside each visited run. A transition by two along \(H\) skips a run \(i\) at saving \(R_i\) relative to the \(F\)-cycle. Skipping any independent set \(J\) of runs therefore gives a cycle of length \(k-\sum_{i\in J}R_i\). If all transitions advance by two except one from \(i\) to \(i+1\), each edge of the run cycle touches exactly one skipped run except that edge. The length is \((k+B)/2+a_i\), so
\[
                a_i\ge h_0/2,\qquad s\ge m(h_0-1)+B.             \tag{2.6}
\]
The second bound uses \(2\sum a_i=k-B\).

By its farthest successor, the last row of run \(i\) can only hit sets \(Y\) with offsets \(2,4,\ldots,m-1,1\), or internal intervals met on the way. Call this row exceptional if it hits \(Y_{i+j}\) at an even offset \(j\ge4\). Follow that hit to the start of run \(i+j\) using at most \(B_{i+j-2}\) gap vertices, then return by transitions of two and a final single transition from \(i-1\) to \(i\), traversing the visited runs internally. Skipping the consecutive runs \(i+1,\ldots,i+j-1\) saves at least their total \(R\), since the deducted gap costs include \(B_{i+j-2}\). The remaining skips save their own \(R\). In summing the corresponding \(a\)'s the edge from \(i-1\) to \(i\) is missed and edges internal to the string of consecutive skips are counted twice. The length bound gives
\[
       g\le (k+B)/2+a_{i-1}-\sum_{l=i+1}^{i+j-2}a_l,
       \qquad a_{i-1}\ge 3h_0/2.                                  \tag{2.7}
\]
Hence the number \(E\) of exceptional rows satisfies
\[
                   2h_0 E\le s-m(h_0-1)-B.                        \tag{2.8}
\]

If \(h_0\ge3\), (2.6) implies \(s\ge m+B+h_0\), that is \(s\ge g\), already impossible. If \(h_0=2\), then \(s\ge m+B\), and parity gives either \(s\ge g\) or \(s=m+B\). In the latter case \(E=0\) and \(U\le1\). At most one run \(j\) contains a nonordinary internal step. The last row of run \(j-1\) cannot hit its internal intervals, since its farthest target is the start of \(j\). Choose any \(j\) if none is exceptional internally. All other internal targets are units and cannot be hit by this row. Thus the sets \(Y\) cost at least one more, giving \(x(V)\ge s+1=g\).

Now \(h_0=1\), so \(U=0,\delta=1\). Every nonexceptional last row has its targets in \(Y_{i+1}\cup Y_{i+2}\), since all internal targets are units. It follows that
\[
                      2x(V)\ge 2s+m-E=n+s-B-E.                     \tag{2.9}
\]
Here \(s-B\) is even, nonnegative by (2.6). If positive, (2.8) makes the right side at least \(n+1\). Consequently
\[
                s=B,\qquad a_i=1/2,\qquad s_i=B_{i-1},
                \qquad q=B+w-1.                                  \tag{2.10}
\]

### 2.4. Rigidity at the last order

Here \(E=0\). Every two consecutive sets \(Y\) cost at least one by the last row of the appropriate run. No \(Y\) can contain a unit. Otherwise pair off the other \(m-1\) sets consecutively, obtaining total cost at least \(s+w=g\) with the internal targets included. Thus the nonunit indices of \(T\) in (2.2) are exactly the consecutive lists \(P_i\) consisting of the end of run \(i\) and the \(B_i\) gap sites immediately following it. They occur in increments of two modulo \(m\). We have \(B=s>0\) since a unit exists.

The farthest edge at the end of run \(i\) gives a \(T\)-edge from the first point of \(P_i\) to the last of \(P_{i-1}\). The forward distance is \(q\). It includes \(w-1\) moves between lists, the \(B_j\) steps inside the \(w\) lists visited, and the intervening \(s_{j+2}=B_{j+1}\) internal steps after each visited list \(P_j\) except the last. The latter two contributions together sum to \(B\).

Every \(T\)-edge must advance exactly \(w-1\) lists. A longer jump, even from a last to a first point, crosses the intermediate lists and separators. For \(w\) advances starting in \(P_i\) the distance is at least
\[
     w+\sum_{r=1}^{w-1}B_{i+2r}+\sum_{r=0}^{w-1}B_{i+2r+1}
     =w+B>q.
\]
For fewer than \(w-1\) advances there remain at least \(w\) consecutive untouched lists, supporting a disjoint shortcut interval of saving \(q=n-g\). This too is impossible. Advances here are counted on an unwrapped circle, so a return within the starting list after going around is also excluded.

Choose two consecutive points at offsets \(t,t+1\) from the first in a list \(P_i\) of size at least two. There is an incoming edge from \(P_{i+1}\) to the first point of the pair and an outgoing edge from its second point to \(P_{i-1}\). Their intervals are disjoint since the two advances total \(2w-2=m-1\) and the shared list is split at the pair. By comparison to the full jumps of length \(q\) their savings sum to at least
\[
    2q-(B_{i+1}+B_i-t)-(t+1+B_{i-1})\ge2q-B-1.
\]
This exceeds \(q\) if \(w\ge3\). Hence \(w=2\), \(m=3\).

Name the lists \(A',B',C'\) in \(H\)-order, with sizes \(1+a,1+b,1+c\), and denote their total \(z\)-prices by \(\alpha,\beta,\gamma\). Only edges into the next list are possible. The separating gaps after the lists have sizes \(c,a,b\) respectively by (2.10), and \(q=1+a+b+c\). Equation (2.2) gives
\[
 \alpha/(1+a)+\beta\ge1,\quad
 \beta/(1+b)+\gamma\ge1,\quad
 \gamma/(1+c)+\alpha\ge1,\qquad \alpha+\beta+\gamma<2.            \tag{2.11}
\]
If all sizes were at least two, summing would contradict the last bound. Rotate to \(c=0\). Every point of \(B'\) sends to the sole point of \(C'\), which in turn sends to every point of \(A'\), by the two degree conditions on \(T\). Thus \(1-\gamma=\alpha\), every price in \(B'\) equals \(\alpha\), and \(\beta=(b+1)\alpha<1\).

Number points within a list from zero. If \(i<a\) then \(A'_i\to B'_j\) is impossible for \(j<b\). Together with \(B'_{j+1}\to C'_0\) it would save the distance from \(A'_i\) to \(C'_0\) minus one, namely \(q+a-i>q\). Thus every such \(A'_i\) has price \(1-\alpha\), giving \(\alpha\ge a/(1+a)\). If both \(a,b\) were positive this contradicts \((b+1)\alpha<1\). Exactly one list is nonsingleton since \(B>0\). Rotate so that it is \(A'\). The nonunit edges of \(T\) are now forced, all of \(A'\) to \(B'_0\), then to \(C'_0\), then to all of \(A'\).

In the original vertex labels the ordinary circuit runs along \(A'\), through \(B'_0\), through \(a\) unit indices and \(C'_0\), back to the beginning. Restoring the one-step shift in (2.2), the first \(a+2=g\) vertices form the rim with all exits to the first outer singleton, and the last singleton sends to the whole rim. This is \(D(C_g)\). No discarded arc can be restored while preserving freeness. A missing cross-position arc has a return path of length at most \(g-2\) by the joins, and the same is true inside the rim by its cycle. Thus the original graph is exactly the one asserted. \(\square\)

## 3. Closure by compression and by packing

### 3.1. A one-site estimate

We give the needed analytic argument from Pillar 69, (2.1), including its normalization. For a Hermitian \(B\) on \(U\cup\{y\}\) with \(y\) scalar, set
\[
 d=Z_B(U),\quad t=Z_B(U+y)-d,\qquad m=\max\{t,(d+t)/2\}.
\]
Write \(+y\) for adjoining \(y\). For every \(S\ni y\),
\[
 (e^{B[S]})_{yy}\le m\big((1+\log m)I-B\big)^{-1}_{yy}\le m .    \tag{3.1}
\]
Here \(m>0\) since \(t\ge e^{B_{yy}}\) by pinching. Put \(L=B-(\log m)I\). Then \(\operatorname{tr}e^L\le2\), so \(\lambda_{\max}(L)\le\log2<1\). The inequality \(e^x\le(1-x)^{-1}\) for \(x<1\) follows from \(\log(1-x)\le-x\). For \(K\succ0\), maximizing \(2\operatorname{Re}v^*u-u^*Ku\) over \(u\) gives \(v^*K^{-1}v\) by completing the square. Restricting the maximization to \(S\) for \(v=e_y\) proves the first inequality.

Write \(a_1\ge\cdots\ge a_N\) for the eigenvalues of \(e^L\), \(b_1\ge\cdots\ge b_{N-1}\) for those of \(e^{L[U]}\), and \(b_N=0\). Then \(a_i\ge b_i\ge a_{i+1}\) for \(i<N\). Indeed the \(i\)-th largest eigenvalue of a Hermitian form is the maximum over \(i\)-planes of the minimum unit Rayleigh quotient, by intersecting with the span from eigenvector \(i\) onwards and testing the top \(i\)-plane. Restricting to a hyperplane gives the upper inequality, and intersecting the top \((i+1)\)-plane with it gives the lower one. Exponentiation preserves this order. Thus the intervals \(E=\bigcup_i[b_i,a_i]\) have disjoint interiors, with total length \(t/m\). By the cofactor formula,
\[
 \log((I-L)^{-1}_{yy})
 =\int_0^2(\mathbf1_E-\mathbf1_{[0,1]})G(u)\,du,\qquad
 G(u)=\frac1{u(1-\log u)}.                                     \tag{3.2}
\]
The indicators cancel near zero. The primitive \(-\log(1-\log u)\) gives precisely the log complementary determinant minus the log full determinant.

If \(a_1\le1\), the result follows at once. Otherwise put \(a=a_1-1\), \(s=|E\cap(1,2]|\). For \(U\ne\varnothing\) we have \(a<1\) and only \(a_1\) exceeds one. Since \(a-s=(b_1-1)_+\le1-t/m\) by \(d+t\le2m\), the missing length below one is at least \(a\). There \(G\) decreases, so the loss is at least \(\int_{1-a}^1 G\), whereas the gain is at most \(\int_1^{1+a} G\). For \(0<x<1\),
\[
 (1+x)(1-\log(1+x))-(1-x)(1-\log(1-x))
 =\int_0^x-\log(1-r^2)\,dr>0.
\]
Thus the loss is larger. The empty \(U\) case is scalar. In particular when \(d=t\) equality at the extremes requires and suffices that \(e_y\) be an eigenvector with eigenvalue \(\log t\) for \(B\), by \(L\preceq0\) in the remaining equality case.

### 3.2. Several substitutions with a common successor at each

**Theorem 3.1.** Arrange \(g\) nonempty cells cyclically. Allow arbitrary arcs to the next cell. Some cells \(U\) may have internal arcs, provided their internal graphs satisfy (1.3) and each is followed by a single scalar vertex \(y\) in an independent cell. All other cells are independent, of unrestricted sizes. Then \(Q_1^\mathbb C\) holds, also for every spanning subgraph. If the internal graphs are \(q\)-free, so is the result. The theorem requires no packing on the full graph.

**Proof.** Complete the forward joins. Enlarging outputs preserves any strict breach by (1.2). A walk crossing cells must make at least \(g\) forward steps to close. Pinch into blocks \(U+y\) and the remaining individual cells. This preserves every outgoing trace and weakly decreases every deletion trace. Give \(U,y\) the respective prices \(d,t\) of (3.1) in their block, and each remaining cell its own exponential trace. Let \(z_i\) denote these prices in cyclic order and \(T=\sum z_i\), the total pinched trace.

At an independent cell \(i\), deleting a vertex retains trace at least \(T-z_i\), including when the vertex is the shared \(y\). The successor trace is \(z_{i+1}\), since the next cell cannot itself be a shared singleton. Thus breach requires \(z_i+qz_{i+1}>T\). At a decorated cell \(i\) we prove the sharper alternative comparison
\[
 T < d+t+(q-1)m
   = \max\{d+qt,\ g(d+t)/2\}.                                   \tag{3.3}
\]
In fact if \(T-d-t\ge(q-1)m\), put \(P(X)=Z_B(X+y)-m\) on \(U\). The strict interior constraints yield \(qP(O_j^U)>P(C_j^U)\), whence \(P(O_j^U)>0\) by monotonicity. For the internal packing let \(l_h=\sum_j\lambda_{hj}\). When \(l_h<p_h\), add \(p_h-l_h\) to \(\lambda_{hh}\). This respects all loads since each was at most \(l_h\). Column sums only increase. With updated \(l_h\ge p_h\), (1.2) inside \(C_h^U+y\) gives
\[
 \sum_j\lambda_{hj}P(O_j^U)
 \le p_h P(C_h^U)+(l_h-p_h)\big((e^{B[C_h^U+y]})_{yy}-m\big)
 \le p_h P(C_h^U)
\]
by (3.1). Summation contradicts the strict inequalities. This proves (3.3).

Now put \(b_i=z_i-T/g\). At every position we have either \(b_i+qb_{i+1}>0\) or \(b_i+b_{i+1}>0\). Every negative term has a **distinct positive predecessor of larger magnitude**. Therefore the sum is positive if there are negative terms, and if there are none the inequalities preclude all zeros. This contradicts \(\sum b_i=0\). The proof gives a constructive test using only the cell prices after (3.1), with no exterior recurrence to solve. \(\square\)

This is a nonlinear extension of the averaging method. The two slopes in (3.3) allow the chosen row to depend on \(H\). The comparison is sharp at the balanced point. For example decorate any nonempty collection of nonadjacent positions by directed \(g\)-cycles, use ordinary singletons elsewhere and complete the joins. Put exponential mass \(1/g\) per inner vertex and one on each singleton. These diagonal data give equality in every row. The internal packing uses every singleton output except the deleted point once at each deletion, with uniform law. No full \(K\) exists. Indeed for a cell \(B_i\), (1.3) implies \(p(B_i)+qp(B_{i-1})\le1\), since the outputs of the previous cell contain it. Summing forces equality, hence cell masses \(1/g\) by iterating the recurrence. All loads at every coordinate of a decorated cell are used at every exterior deletion by its preceding cell. Each decorated tail has an internal target, so all its flow must use internal deletions, yet its shared successor needs capacity \(q/g>1/g\). This is impossible.

**Corollary 3.2 (order exclusion).** For all \(q\ge2\),
\[
   n\le 2q+1,\quad D\in QFree(q)
    \quad\Longrightarrow\quad Q_1^\mathbb C,\ Q_1^\mathbb R,\ W .  \tag{3.4}
\]
Indeed Theorem 2.1 and (1.2) cover all cases except \(D(C_g)\), which is covered by Theorem 3.1. At that graph both entropy values equal \(\log q\). The boundary \(2q+1\) is the first possible failure of the open-cover packing argument and of \(K\). We do not claim it is sharp for the entropy assertion.

### 3.3. Periodic graphs and a sharp equality result

**Theorem 3.3.** Suppose a sinkless digraph has a partition into \(b\ge2\) nonempty layers and every arc goes to the next layer cyclically. Let \(G\) be its actual girth. For every block dimension and both fields,
\[
                e^{\Gamma_a}\ge G-1 .                             \tag{3.5}
\]
The undivided assertion applies to every nonnegative convex trace. A finite exponential Hamiltonian has maximum ratio \(G-1\) exactly on the directed \(G\)-cycle with diagonal vertex blocks of equal trace after exponentiation and all cross blocks zero. In particular the conclusion covers bipartite graphs with both orientations of cross edges allowed subject to freeness.

**Proof.** We reproduce the odd-reach estimate used in [Pillar 71, §2](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md) to keep the proof independent. For two independent shores with strictly positive probability laws \(\lambda\) separately on each, assume each row reaches target probability at least \(\eta_V>0\) on shore \(V\) or \(\eta_U>0\) on shore \(U\), respectively. Suppose every return needs at least \(2h\) steps. Normalize the target law on each successor set to get a transition \(P\) with \(P_{xy}\le\lambda_y/\eta_{S(y)}\) for target shore \(S(y)\). Double a stationary law to get a stationary measure \(\mu\) of mass one on each shore, since every step swaps shores.

Let \(R_j(x)\) consist of endpoints of walks of odd lengths at most \(2j-1\). Put \(F_j^U=\sum_{x\in U}\mu_x\mu(R_j(x))\) and \(c_V=\eta_V\sum_{y\in V}\mu_y^2/\lambda_y\), and interchange shores. The cap gives \(F_1^U\ge c_V\) by stationarity, and \(c_V\ge\eta_V\) by Cauchy–Schwarz. For \(x,z\in U,\ j<h\),
\[
 P_z(R_{j+1}(x))\ge
 \sum_{y:\,z\in R_j(y)}P_{xy}
  +\sum_{y\in V}\eta_V P_{xy}P_{zy}/\lambda_y .                  \tag{3.6}
\]
If the first sum is positive all exits of \(z\) are on the left. The sums use disjoint \(y\)'s by the return bound, and the second summands are at most \(P_{xy}\). Otherwise the second sum is at most \(P_z(O_x)\). Average in \(x,z\) against \(\mu_x\mu_z\). Stationarity gives \(F_{j+1}^U\ge F_j^V+c_V\). Summing over the two shores and iterating yields \(h(\eta_U+\eta_V)\le2\).

Now \(G=bh\). If nonnegative prices give all rows mass at least one, every layer has positive mass. Between any two layers at distances \(j,b-j\) form the two exact-length reach relations. From any starting point the target price reached is at least one by following a path to the penultimate vertex and taking all exits. Drop zero-price vertices after forming the relations. Returns take at least \(2h\) cross steps by lifting. For layer masses \(u,v\), the preceding result gives \(h(1/u+1/v)\le2\), hence \(u+v\ge2h\). Summing over pairs gives total cost at least \(G\).

Minimax now supplies a probability \(p\) with \(G p(I_j)\le1\) everywhere. For any deletion \(h'\), retain the coefficients \(G p_i\) on tails avoiding \(h'\). Their total is at least \(G-1\) and their loads at most one. This proves the claim by (1.2) at a minimum-trace deletion as in §2.

For finite equality, let \(L\) consist of all minimum-trace deletions, of value \(T>0\). Every row has outgoing trace at least \(T/(G-1)\). For each \(h'\in L\) all preceding bounds must bind. The retained mass is exactly \(G-1\), every retained positive tail lies in \(L\), and all other coordinate loads are one by positive definiteness. Thus any supported tail hitting \(h'\) hits only \(h'\), because it cannot contribute to any other load already saturated after its removal. Such a tail exists by \(G p(I_{h'})=1\). Also \(Gp_i\le1\) by sinklessness. Since \(G\ge3\), at least two retained tails lie in \(L\), so every supported tail avoids some member of \(L\) and belongs to \(L\). Each member needs a distinct supported singleton tail. Hence the support is exactly \(L\) and consists solely of these singleton tails. Saturation excludes any other vertex. The graph is a union of cycles of total size \(G\) since each singleton tail carries \(1/G\), hence one cycle. Every singleton reduces each deletion containing it by strict Jensen. Each pair survives some deletion, forcing block diagonality. Equal traces follow from constancy of the deletion values, and the converse follows by addition. \(\square\)


### 3.4. Rows of size two, with a local extension

The following proof applies the double-cover idea of [Pillar 9, §9](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) directly to deletion packings. For each \(h\) keep only tails avoiding \(h\). On this row set, discard empty incidence columns, identify duplicates and discard columns whose supports are strictly contained in another. If every row has at most two ones in this reduced matrix, for every \(h\), then \(K\) holds on a sinkless free graph. In particular the bound holds for **maximum outdegree at most two**, at arbitrary order and in every block dimension.

First prove by induction that minimum outdegree two and girth greater than \(k\) imply at least \(2k\) distinct positive endpoints within \(k\) steps from any root \(u\). The case \(k=1\) is immediate. Suppose the positive ball \(X_k\) has at most \(2k-1\) points. The preceding ball \(X_{k-1}\) has at least \(2k-2\). Each successor \(v\) of \(u\) reaches \(2k-2\) other points inside \(X_k\) by induction, so reaches all of \(X_k-\{v\}\) in at most \(k-1\) steps. Consequently \(v\) has no predecessor in \(X_k\), since an arc back would close a forbidden walk. But a different successor reaches \(v\) along such a path, whose penultimate vertex is in \(X_k\). This contradiction proves the bound.

If a deletion packing fails, the open cover on eligible rows off \(h\) has minimum cost below \(q\) by §2. Moving prices to dominating columns preserves this. An extreme minimizer with prices in \([0,1]\) has all prices in \(\{0,1/2,1\}\). Indeed all tight equations on fractional variables are \(z_i+z_j=1\). In a connected component they force one alternating value and its complement. Either an odd circuit forces \(1/2\), or the bipartition permits a small perturbation of both signs, impossible at a vertex. This includes isolated fractional variables. Restore prices on actual representative heads, zeros elsewhere, and give \(h\) price one. Duplicate each vertex into twice its price many independent copies, dropping zero-price sites and using complete joins for old arcs. Every row now has at least two exits by coverage. Projection preserves freeness. From either copy of \(h\) the positive \(q\)-ball misses both copies by projection, leaving fewer than \(2q\) available endpoints, a contradiction.


## 4. A rank obstruction for negative penalties

The dimension of the space left at finite energy can be much smaller than the number of interacting sites. We give a second obstruction in terms of this dimension. It applies to arbitrary complex subspaces, including those whose vectors have overlapping supports.

Let \(X\subseteq\mathbb F^V\) have dimension \(r\), let \(B=B^*\) act on \(X\), and for \(S\subseteq V\) put
\[
 X_S=X\cap\mathbb F^S,\qquad
 F(S)=\operatorname{tr}_{X_S}\exp(B|_{X_S}).
 \tag{4.1}
\]
Here and below vertical bars on operators denote orthogonal compression, and the empty subspace has trace zero. These are exactly the limiting traces for \(B\oplus(-P I_{X^\perp})\) as \(P\to\infty\), as quantified below.

**Theorem 4.1.** On any \(QFree(q)\) graph, if \(r\le q+2\), some row satisfies
\[
                         q F(O_i)\le F(C_i).
 \tag{4.2}
\]
No scalar hypothesis is needed. For nonzero \(X\), discard coordinates on which every vector of \(X\) vanishes. If all reverse weak inequalities hold on the remaining graph and all outgoing traces there are positive, then \(r\ge q+1\). At every minimum-trace deletion \(h\) of that graph there are \(q\) outgoing subspaces of disjoint coordinate supports forming a reducing orthogonal decomposition of \(B|_{X_{C_h}}\). Each has trace \(F(C_h)/q\). Their dimensions are all one if \(r=q+1\), and one plane and \(q-1\) lines if \(r=q+2\).

**Proof.** We can suppose \(X\ne0\) and work on its active coordinates. Restriction to these vertices leaves all outgoing and deletion traces unchanged at retained rows. If any outgoing trace vanishes, (4.2) follows at once. Suppose henceforth that all are positive and \(qF(O_i)\ge F(C_i)\) for all rows. Set
\[
 E_i=X_{O_i},\qquad Q_i=\bigcup_{x\in E_i}\operatorname{supp}x,
 \qquad T=F(C_h)=\min_j F(C_j)>0.
 \tag{4.3}
\]
Then \(Q_i\subseteq O_i\), \(X_{Q_i}=E_i\), and \(F(Q_i)\ge T/q\). The reduced digraph with exits \(Q_i\) is still free. Write \(X_0=X_{C_h}\), of dimension \(r-1\) since \(h\) is active. For mutually orthogonal subspaces \(Y_j\subseteq X_S\), scalar Jensen on each eigenvector of each compression, expanded in an eigenbasis of \(B|_{X_S}\), gives
\[
 \sum_j\operatorname{tr}_{Y_j}\exp(B|_{Y_j})
 \le \sum_j\operatorname{tr}(P_{Y_j}\exp(B|_{X_S}))\le F(S).
 \tag{4.4}
\]
The first equality condition is that all \(Y_j\) reduce this compression, since strict scalar convexity forces each tested vector into a single eigenspace. The second is exhaustion of \(X_S\), by positivity of the exponential.

Start with \(Q_h\). After choosing \(k<q\) disjoint outputs with union \(L\), add \(Q_u\) if there is a vertex \(u\in L\) with \(Q_u\cap L=\varnothing\). Each member of the union after \(k\) choices is reachable from \(h\) in at most \(k\) positive steps. Thus all chosen outputs avoid \(h\), and while \(k<q\) every \(Q_u\) for \(u\in L\) also avoids \(h\). Reaching \(q\) choices proves the claim. Indeed the \(q\) orthogonal subspaces in \(X_0\) have traces at least \(T/q\), so (4.4) forces all the asserted equalities and each chosen tail has deletion trace \(T\). The dimension counts follow from \(\dim X_0=r-1\).

Suppose the process stops with \(k<q\). In the reduced digraph induced on \(L\) every vertex has a successor. Take a shortest directed cycle \(C\) there, of length \(s\ge q+1\), indexed cyclically. For \(i\in C\), the sole coordinate of \(Q_i\) on \(C\) is \(i+1\), since another arc would shorten the cycle. The coordinate projection from \(X_0\) onto \(\mathbb F^C\) is surjective, because each \(E_i\subseteq X_0\) supplies the corresponding axis. Consequently
\[
                  q+1\le s\le r-1\le q+1.
 \tag{4.5}
\]
The projection is an isomorphism and every \(E_i\), \(i\in C\), is a line. Choose unit vectors \(x_i\) spanning them, of supports exactly \(Q_i\).

If \(v\in Q_i\cap Q_j\) for distinct cycle tails, then \(v\notin C\) and **\(h\in Q_v\)**. In fact otherwise \(0\ne E_v\subseteq X_0\), so \(Q_v\) meets \(C\). Each such cycle target must be within the next two positions from both \(i\) and \(j\), since returning along the cycle after two steps must take at least \(s=q+1\) steps in total. Hence, up to swapping the two tails, \(j=i+1\) and the only possible target is \(i+2\). Injectivity forces \(E_v=E_{i+1}\), which would give \(v\in Q_v\), impossible. If \(k\le q-2\), reaching an overlap via \(i\) and returning to \(h\) would take at most \(k+2\le q\) steps. Then all \(s\) supports are disjoint, impossible by (4.4) in \(X_0\) since \(sT/q>T\).

It remains that \(k=q-1\). No overlap belongs to \(L\), since every vertex there avoids \(h\) as a target. Thus the restrictions of the \(x_i\) to \(L\) are pairwise orthogonal and nonzero. On \(X_0\) form
\[
 d_i=\|P_{\mathbb F^L}x_i\|^2,\quad
 J=\sum_{i\in C} d_i^{-1},\quad
 A=\sum_{i\in C} d_i^{-1}x_ix_i^*,\quad
 \rho=\exp(B|_{X_0}).
 \tag{4.6}
\]
The Gram matrix of the \(x_i/\sqrt{d_i}\) is the identity plus the Gram matrix of their restrictions off \(L\). Their column matrix is invertible onto \(X_0\), so its two Gram matrices have the same spectrum. Hence \(A\succeq I\) and \(\operatorname{tr}(A-I)=J-s\). Moreover \(A\) is the identity on \(Y=X_L\). Indeed if \(y=\sum_i c_i x_i\) is supported in \(L\), taking inner products on \(L\) gives \(x_i^* y=d_i c_i\). Therefore \(0\preceq A-I\preceq(J-s)(I-P_Y)\). By (4.4) on \(Y\) and on the \(q-1\) chosen subspaces,
\(\operatorname{tr}(\rho P_Y)\ge F(L)\ge(q-1)T/q\). Applying (4.4) to each line separately now yields
\[
 \frac{JT}{q}\le\sum_i d_i^{-1}F(Q_i)
 \le\operatorname{tr}(\rho A)
 \le T+(J-s)\frac{T}{q}
 =\frac{(J-1)T}{q},
 \tag{4.7}
\]
a contradiction. This completes the proof. \(\square\)

**Proposition 4.2.** Extend \(B\) by zero off \(X\) and put \(H_P=B-P P_{X^\perp}\) with \(P\ge0\). Write \(b=\|B\|\), and let \(\sigma>0\) be the least positive eigenvalue among the compressions of \(P_{X^\perp}\) to the coordinate sets used, taking \(\sigma=1\) if none has a positive eigenvalue. For every such set and every \(\epsilon>0\),
\[
 F(S)\le Z_{H_P}(S)\le e^\epsilon F(S)
          +|S|\exp(b+b^2/\epsilon-P\sigma).
 \tag{4.8}
\]
Indeed the kernel of the compressed penalty is precisely \(X_S\), by its quadratic form. The lower bound follows by Jensen on this subspace. On its orthogonal complement inside \(\mathbb F^S\) the penalty is at least \(P\sigma I\), and the mixed term between the two spaces is bounded by \(\epsilon\|u\|^2+b^2\|v\|^2/\epsilon\). This bounds the quadratic form above by the direct sum of \(B|_{X_S}+\epsilon I\) and \((b+b^2/\epsilon-P\sigma)I\). Ordered eigenvalues respect this bound, since the span of the top \(j\) eigenvectors of the smaller form meets the span from index \(j\) down of the larger form nontrivially. Exponentiating the eigenvalues and summing proves (4.8).

Taking \(P\to\infty\) and then \(\epsilon\downarrow0\) proves the limit. For \(r\le q+2\), the row supplied by Theorem 4.1 satisfies at every finite penalty
\[
 q Z_{H_P}(O_i)\le e^\epsilon Z_{H_P}(C_i)
                  +q|O_i|\exp(b+b^2/\epsilon-P\sigma).
 \tag{4.9}
\]
Thus strict positive limiting surpluses everywhere require at least \(q+3\) finite-energy modes. The estimate allows positive surpluses tending to zero. Its angle parameter \(\sigma\) depends on the chosen subspace, so it gives no uniform conclusion for moving subspaces with degenerating angles.

### 4.1. A rank bound from the return distance

A strict breach of (4.2) at arbitrary rank admits a further reduction. Pass to a sink strongly connected component \(S\) of the reduced digraph (4.3), keeping only its vertices, replacing \(X\) by \(X_S\) and compressing \(B\) accordingly. Such a component exists by following arcs between components until none leaves. Every retained row keeps its entire outgoing subspace since \(Q_i\subseteq S\), whereas deletion traces can only decrease by (4.4). The strict inequalities therefore persist and the reduced graph on \(S\) is unchanged internally. It is sinkless by strictness, so each of its coordinates is active by strong connectivity. Use the notation above on this component, in particular \(r=\dim X_S\).

The greedy process must stop at \(k<q\), as reaching \(q\) outputs contradicts strictness in (4.4). Again take a shortest cycle \(C\) in the induced reduced graph on \(L\), of length \(s\). Let \(p\) count how many of the \(k\) chosen outputs meet \(C\) and let \(d\) be the shortest reduced distance from \(C\) to \(h\). Then
\[
 d\ge q+1-k,\qquad
 r\ge\max\{s+d-1,\ s+q-p+\mathbf1_{\{d>q+1-k\}}\}.
 \tag{4.10}
\]
In particular \(r\ge 2q\) if just one chosen output meets the cycle. The original rank is at least the reduced rank.

To prove this, every vertex of \(L\) is reached from \(h\) in at most \(k\) steps, so its distance back is at least \(q+1-k\). Take a shortest path \(v_0\in C,v_1,\ldots,v_d=h\). The distance from \(C\) to each \(v_j\) is exactly \(j\), by splicing any shorter prefix with the remaining suffix. Choose one vector from each cycle output subspace nonzero at the cycle successor. Their cycle projections are independent, and all vanish at \(v_2,\ldots,v_d\). For each \(2\le j\le d\), a vector in \(E_{v_{j-1}}\) nonzero at \(v_j\) vanishes on all later path vertices. This triangular array proves \(r\ge s+d-1\).

For the second bound adjoin to the cycle vectors one nonzero vector from each of the \(k-p\) chosen outputs missing \(C\). They are independent of one another by disjointness and of the cycle vectors by projecting onto \(C\). Keep only the path indices \(j\ge2\) with \(d-j<q+1-k\). These vertices cannot belong to \(L\), by the return bound, so the enlarged collection vanishes on them. The same triangular argument adds \(\min(d-1,q+1-k)\) independent directions. Summing gives (4.10). \(\square\)

## 5. Which phases can change the game?

### 5.1. A positive differential for each cycle

The matrix support is the **undirected** graph of nonzero off-diagonal entries. A diagonal unitary conjugation preserves all principal traces. Starting at a root in each component, choose successive phases along a spanning tree to make all tree entries positive real. The remaining edge arguments are then the arguments of the corresponding oriented cycle products, up to reversal. In particular a real representative exists exactly when every such product is real. On a triangle this product is the Bargmann invariant \(H_{ij}H_{jk}H_{ki}\). On a longer cycle use the product over all its edges. These statements follow by cancellation of the vertex phases around a cycle and the tree construction. If \(H\) is supported on the underlying graph of \(D\), even a transitive triangle can carry a phase. The directed girth restriction concerns only cycles oriented consistently in \(D\).

For an unoriented simple support cycle \(L\) of length \(\ell\ge3\), choose one traversal, and put \(p_L=\prod_{ij\in L}|H_{ij}|\), \(c_L=\cos\arg\prod_{ij\in L}H_{ij}\). In the characteristic determinant regard the \(c_L\)'s as formal independent variables, evaluating differentials at actual Hermitian data. Write \(P_S(z)=\det(zI-H[S])\). Expanding by permutations, a cycle of length at least three contributes \(-2p_L c_L\) on pairing the two orientations, a transposition contributes \(-|H_{ij}|^2\), and fixed points give \(z-H_{ii}\). Hence all principal traces are determined by these data, and
\[
 \partial_{c_L}P_S=-2p_L P_{S\setminus L}\quad (L\subseteq S).
                                                                    \tag{5.1}
\]
A missing cycle gives derivative zero. Here \(L\subseteq S\) refers to its vertex set.

**Theorem 5.1.** At every Hermitian point and for \(L\subseteq S\), if \(\alpha,\beta\) bound the eigenvalues of \(H[S]\), then
\[
 \frac{2p_L e^\alpha}{(\ell-1)!}
 \ \le\ \partial_{c_L}Z_H(S)\ \le\
 \frac{2p_L e^\beta}{(\ell-1)!}.                                 \tag{5.2}
\]
In particular the contribution of a consistently directed support cycle has factorial denominator at least \(q!\). The estimate concerns individual partials. Actual phase changes use their chain rule, because chords can make the formal variables dependent.

**Proof.** In Laurent series at infinity, \(\partial_z\log P_S\) is the sum of \((z-\lambda)^{-1}\) over eigenvalues with multiplicity. Thus \(Z_H(S)\) is the coefficient of \(z^{-1}\) in \(e^z P'_S/P_S\), with the coefficient sum absolutely convergent. Equivalently the coefficient functional is the average of \(z\) times the function over any sufficiently large circle, by integrating each Laurent monomial. On a fixed such circle the polynomial denominator stays uniformly away from zero in a neighborhood of its coefficient vector, so one may differentiate there. Since the derivative in \(z\) of a Laurent series has zero residue, (5.1) gives
\[
 \partial_{c_L}Z_H(S)=2p_L [z^{-1}]\, e^z P_{S\setminus L}(z)/P_S(z). \tag{5.3}
\]
Order the sites of \(L\) arbitrarily and delete them one at a time. The quotient telescopes into \(\ell\) diagonal resolvents of successive compressions, by cofactors. Each is a probability mixture of \((z-\lambda_j)^{-1}\) with \(\lambda_j\in[\alpha,\beta]\), by eigenvector expansion. For any such \(\ell\) numbers,
\[
 [z^{-1}]\,\frac{e^z}{\prod_j(z-\lambda_j)}
 =\int_{\substack{t_j\ge0,\ \sum_{j<\ell}t_j\le1\\ t_\ell=1-\sum_{j<\ell}t_j}}
        e^{\sum t_j\lambda_j}\,dt_1\cdots dt_{\ell-1}.             \tag{5.4}
\]
Indeed the geometric and exponential series on the left give coefficient \(1/(\ell-1+\sum k_j)!\) at \(\prod\lambda_j^{k_j}\). The integral of \(\prod t_j^{k_j}\) is \(\prod k_j!/(\ell-1+\sum k_j)!\), by integrating out the last two variables at fixed sum and induction. The one-dimensional identity \(\int_0^1 x^a(1-x)^b dx=a!b!/(a+b+1)!\) follows by integration by parts. The series converges uniformly on the simplex. Its volume is \(1/(\ell-1)!\), proving (5.2) after averaging. This also treats repeated eigenvalues. \(\square\)

For a differentiable phase path with fixed magnitudes, each derivative in a row surplus is exactly the sum of \(\dot c_L\) times \(q\) times (5.3) on \(O_i\) minus (5.3) on \(C_i\), using zero for absent cycles. In particular cycles using every vertex are invisible to the whole game. For a cycle supported on a proper set, at least one deletion sees it. The positive derivative on that deletion need not have the same sign as the derivative of a row surplus.

**Corollary 5.2.** If each support edge belongs to at most one simple cycle and no \(O_i\) contains a whole support cycle, then every complex breach on that support gives a real one with the same magnitudes and diagonal. Indeed change the argument of one edge per cycle, decreasing each \(c_L\) to \(-1\) separately. By (5.2) all deletion traces weakly decrease and outgoing traces remain fixed. The tree criterion gives a real representative. For a single cycle one can also compare the two end phases exactly by integrating (5.2) over \([-1,1]\). Thus a genuinely complex-only breach must evade this condition on any support remaining after admissible pinching.

### 5.2. Support obstructions under hereditary \(W\)

Here is the supermodular fact and its precise quantifier. A normalized function vanishes at the empty set. Supermodularity means \(h(X)+h(Y)\le h(X\cup Y)+h(X\cap Y)\). If \(W\) holds on every nonempty induced subgraph, then **one** law \(p\) satisfies
\[
 \sum_i p_i\{h(C_i)-q h(O_i)\}\ge0
 \quad\text{for every normalized increasing supermodular }h.
                                                                    \tag{5.5}
\]
In particular \(\ell_p(T)=1-p(T)-q p(I_T)\ge0\) for \(T\ne\varnothing\), by taking \(h(S)=[T\subseteq S]\).

To prove (5.5), first suppose some such \(h\) has every row strictly reversed, minimizing the order over induced failures with fresh functions allowed. Remove the singleton modular part \(\sum_{j\in S} h(\{j\})\). The remainder is supermodular, increasing by increasing marginal increments, and zero on singletons. Use this remainder if nonzero and all singleton indicators as generators. Among nonnegative combinations \(f\) minimize \(f(V)\) subject to \(q f(O_i)+f(V)-f(C_i)\ge1\). Scaling \(h\) gives cost below one. All generators have positive total, so a compact sublevel gives an optimum. An optimum with fewest positive coefficients has at most \(n\) of them. Otherwise a linear dependence among the constraint columns permits perturbing in both directions, with cost unchanged by optimality, up to a vanishing coefficient. If a singleton \(j\) is absent, \(f(S+j)\) on the smaller graph is normalized and admissible, with deletion values unchanged and outgoing values weakly larger. This is a smaller strict failure, impossible, and a one-site failure is impossible directly. Hence only the singleton generators occur, contradicting \(W\). To obtain a common law, normalize by \(h(V)=1\) and separate the compact convex set of resulting row-difference vectors from the strictly negative orthant as in §1. A zero function needs no normalization.

For clarity this is exactly the existence condition in Pillar 69 Theorem 4.1 with auxiliaries. Work in formal set coordinates \(e_S\) with \(e_\varnothing=0\). The cone generated by \(e_Y-e_X\) for \(X\subseteq Y\), and by \(e_{X\cup Y}+e_{X\cap Y}-e_X-e_Y\), has as dual precisely the functions in (5.5). This cone is closed. A conic combination can always be shortened to an independent subfamily by following a dependence to a zero coefficient, so it is a finite union of closed images of orthants under injective linear maps. Separating by the closest point of the cone gives membership of \(\sum_i p_i(e_{C_i}-q e_{O_i})\) exactly under (5.5). The joint system has rational coefficients. A real solution yields a rational one by fixing its zero entries and approximating the remaining positive solution in the rational affine space obtained by elimination. Clear denominators. Add all move inputs to both sides as a common reserve, execute the moves from that reserve, and pad with empty sets. The vector identity gives the desired multiset equality. Conversely each move increases the sum of every admissible function weakly.

Two useful consequences locate the matrix difficulty.

* On a connected matrix component meeting at most three sites the traces have a nonnegative indicator sum majorizing them, exact at its full set and all one-site deletions. On three sites write singleton values \(x_i\), pair values \(x_i+x_j+a_{ij}\) and full value \(\sum x_i+\sum a_{ij}-e\). By (1.2), \(a_{ij}\ge0\), \(e\) is bounded by the sum of any two \(a\)'s, and \(2e\le\sum a_{ij}\) by summing the three pair projections. Choose \(u_i\ge0\) with \(u_i+u_j\le a_{ij}\), \(\sum u_i\ge e\). If the \(a\)'s form triangle sides take \(u_i=(a_{ij}+a_{ik}-a_{jk})/2\). If one side dominates, put zero opposite it and the incident short sides at its ends. Use indicator coefficients \(x_i+u_i\) on singletons, \(a_{ij}-u_i-u_j\) on pairs and \(\sum u_i-e\) on the triple. Direct summation proves the claim. On fewer sites use the original singleton and pair coefficients. Thus if all components have size at most three, adding these comparisons and using (5.5) precludes a breach.
* A component all of whose simple cycle products have nonnegative real part already has a nonnegative indicator expansion. Shift the diagonal by a scalar to make it nonnegative, changing all traces by one common factor. In \(\det(I-zH[S])\), use loops, transpositions and unoriented longer simple cycles as objects with activities \(zH_{ii}, z^2|H_{ij}|^2, 2z^\ell p_L c_L\). Sum products of negative activities over pairwise disjoint objects, by the permutation formula. If \(P(R)\) denotes that sum for an object list \(R\) and \(N[i]\) the objects intersecting \(i\), then
\[
 \frac{P(R-i)}{P(R)}
 =\left(1-a_i P(R\setminus N[i])/P(R-i)\right)^{-1}.
\]
The inner quotient telescopes over smaller lists. Inductively all these ratios have nonnegative series coefficients in the activities by geometric expansion. Taking logs of the displayed ratios and telescoping gives the same for \(-\log P(R)\), since \(-\log(1-x)=\sum_{j\ge1}x^j/j\). Restriction sets absent activities to zero, so each monomial asks for inclusion of the union of its objects. Comparing the coefficient of \(z^j\) with \(\operatorname{tr}(H[S]^j)/j\), by eigenvalue expansion, proves the assertion on summing the exponential, whose constant term is modular. The sums converge on every set by the exponential series.

Consequently under hereditary \(W\) a breach needs **one component of at least four sites having a cycle of negative real product**. A component means connected support after ignoring the diagonal. One may first pinch across components of the graph joining pairs that occur together in some output. This preserves outputs and weakly decreases deletion traces. These are necessary conditions, not a four-site realization. Without hereditary \(W\) even diagonal witnesses would be possible if weighted CH fails. By (3.4) any actual finite breach has at least \(2q+2\) vertices.

### 5.3. A calibration showing the size of the phase effect

Take a real zero-diagonal triangle with entries \(H_{13}=H_{23}=L,\ H_{12}=1-L\), \(L>1\). The gain
\(Z(13)+Z(23)-Z(123)-Z(3)\), divided by \(e^L\), tends to
\[
                    2-e^{-1}-e^{1/3}>0.                          \tag{5.6}
\]
Both pair traces are \(e^L+e^{-L}\). The antisymmetric eigenvalue is \(L-1\), and the two others solve \(\lambda(\lambda+L-1)=2L^2\). The positive root \(L+t\) satisfies \(t(3L-1+t)=L\), so \(t\to1/3\), while the other root is negative. Finally \(e>5/2\) by the first four terms and \(e^{1/3}<3/2\) by geometric comparison. Thus the supermodular defect can be arbitrarily large compared with the shared singleton. Changing the negative sign to positive leaves all pair traces fixed and restores supermodularity by §5.2. This local obstruction alone cannot breach the game.


## 6. Two tests using only off-diagonal trace powers

### 6.1. A residue threshold and equality

Let \(M=I+qA\). The following tests, denoted by \(R_2,R_3\), use the same support condition. Choose a nonempty \(S\subseteq V\), solve on \(S\), and extend both vectors by zero.
\[
 x_S=M[S]^{-1}\mathbf1>0,\qquad y_S=M[S]^{-\top}\mathbf1>0,\qquad
 (Mx)_i>1>(M^\top y)_i\quad(i\notin S).
 \tag{6.1}
\]
Every principal determinant of \(M\) is one modulo \(q\). Write \(d\) for the least common denominator of \(y\), \(b=dy\), \(B=\sum b_i\), and \(r\in\{1,\ldots,q\}\) for the representative of \((1-|S|)d\bmod q\). For \(k=2,3\), put
\[
 c(T)=b(T)+q b(I_T),\qquad K_k=\max_{|T|=k} c(T).
 \tag{6.2}
\]
Require \(|V|\ge k\). Test \(R_k\) requires \(K_k>d-r\) and the following compression inequality for every real symmetric, entrywise nonnegative matrix \(H\) with zero diagonal.
\[
 \sum_i b_i\big(\operatorname{tr}H[C_i]^k-q\operatorname{tr}H[O_i]^k\big)\ge0.
 \tag{6.3}
\]
Here the power follows compression. These are the orders two and three of the exponential expansion with the diagonal switched off. The third-order test concerns the coefficient itself.

**Theorem 6.1.** Either test proves \(W\), with exact value \(d/B\). The matrix test (6.3) is finite, equivalent to \(B\ge K_k\). For a passing graph the only optimal primal and dual laws are \(dx/B,dy/B\). A strictly positive probability achieving minimum score one exists exactly when \(S=V\) and \(B=d\), and must equal \(x\).

**Proof.** A length-two closed walk goes out and back. A length-three one in a hollow matrix traverses a triangle. Thus the left side in (6.3) is respectively
\[
 2\sum_{a<b'} (B-c(\{a,b'\})) H_{ab'}^2,\qquad
 6\sum_{a<b'<j} (B-c(\{a,b',j\})) H_{ab'}H_{b'j}H_{ja}.
 \tag{6.4}
\]
One edge or one triangle isolates any coefficient. Equality for a given matrix holds precisely when every contributing edge or triangle has load \(B\). No singleton tests enter. On \(S\), \(b_i\equiv d\bmod q\) by (6.1). If \(B<d\), then \(d-B\equiv r\bmod q\) forces \(d-B\ge r\), contradicting \(B\ge K_k>d-r\).

Even before this residue argument, \(\sum x_i= y^\top Mx=\sum y_i=B/d\). The normalized vectors give matching bounds by (6.1). Any optimal primal has zero mass outside \(S\) by the strict exterior column inequalities and binds every row in \(S\) by averaging against the positive dual there. Invertibility fixes it. Transposing the argument fixes the dual. Thus any other support satisfying (6.1) would be the same support. This proves rigidity and also explains why a failed trace test cannot be repaired by changing supports. On the directed \(g=q+1\) cycle both tests allow positive equality, with \(x=y=\mathbf1/g\), \(d=B=g\), \(r=q\), \(K_k=k\). \(\square\)

The support equations already determine the scalar value by a linear solve. The point of (6.2)–(6.4) is a sufficient comparison using pure pair or triangle data and an integer gap. They are stronger requirements than merely comparing the scalar value with one.

### 6.2. Incomparability on strong primes at every cutoff

Take \(g\) ordinary cells \(B_0,\ldots,B_q\) with complete forward joins cyclically. Inside \(B_0\) take a directed \(g\)-cycle. All other cells are independent. For each ordinary \(a\in B_i\) with \(|B_i|>1\), add a private vertex \(z_a\) with exactly the incidences \(a\to z_a\to B_{i+1}\cup B_{i+2}\). The last arrow denotes all targets. There are no other arcs.

| Family | Sizes after \(B_0\) | Order | \(R_2\) | \(R_3\) | Uniform dual | Packing \(K\) |
|---|---|---:|---|---|---|---|
| A | \(3,\ldots,3\) | \(8q+2\) | yes | no | fails | fails |
| B | \(2,4g,1,\ldots,1\) | \(11g+1\) | no | yes | fails | fails |

**Theorem 6.2.** Both families are strong, prime, irregular on both sides, nonnormal and \(QFree(q)\). They have \(v<1\). The best scalar upper bound from a law satisfying Pillar 69, (1.5), is exactly one in each family.

**Graph proof.** A private passage advances one or two cells in two steps. Every closed walk crossing cells must advance at least \(g\), while a closed walk inside a cell needs at least \(g\) steps. The joins give strength. Private vertices have indegree one and outdegree at least two, hence the two Gram matrices of adjacency differ on the diagonal. Ordinary indegrees exceed one. In A the outdegrees in \(B_0,B_1\) are five and four. In B the outdegree in \(B_1\) exceeds that in \(B_0\). At \(B_1\) in A the indegree is \(2g+3\), and at \(B_{3\bmod g}\) in B it is at least \(8g+2\). In each case one plus \(q\) times this degree exceeds the graph order.

A module meeting two ordinary positions meets every ordinary position, since a missing successor position would distinguish two members. Any omitted ordinary vertex would receive from the preceding position and miss the next. All ordinary vertices force all private ones by their unique owners. Two ordinary members confined to one position force their private vertices, then the position two steps ahead distinguishes them from their private vertices. For a single ordinary member in \(B_i\) together with a private member, all of \(B_{i-1}\) would have to be the unique owner of that member, impossible because singletons have no private vertices. Two private vertices alone are distinguished by an owner. This proves primality.

**Values and trace tests.** Use the ordinary core as \(S\). Set \(m_i=|B_i|\), \(a_0=1\), \(a_i=1/m_i\) otherwise. The respective masses of \(y,x\) in a cell, spread evenly inside it, solve
\[
 q t_{i-1}+a_i t_i=1,\qquad q u_{i+1}+a_i u_i=1,
 \qquad (q-1)/q^2<t_i,u_i<1/q .
 \tag{6.5}
\]
Indeed each recurrence around the circle is an affine contraction taking \([0,1/q]\) into itself, hence has a unique fixed point there. Each step gives a positive lower bound, so the upper and then lower bounds are strict. Substitution gives the core equations. A private column costs \(q t_i/m_i<1\), its row scores \(q(u_{i+1}+u_{i+2})>1\). Summing (6.5) gives
\[
 L=B/d=\sum_i t_i=1+\Delta,\qquad
 \Delta=g^{-1}\sum_i(1-a_i)t_i>0.
 \tag{6.6}
\]
For a \(k\)-set in an independent cell \(i\),
\[
 c(T)/d=1+(k-1)t_i/m_i. \tag{6.7}
\]
In particular both calibrations hold in each family. Every remaining \(k\)-set has \(c(T)/d\le L\). This is immediate without a positive common predecessor, when only its own mass counts. A set inside \(B_0\) costs \(q t_q+k t_0/g\le1\). A mixed ordinary set with a positive common tail uses one internal successor and sites of \(B_1\), costing at most \((q+1)t_0/g+t_1<2/q\). A private target forces its owner as common tail, if any. For an owner in \(B_0\) the last estimate still works. Otherwise the cost is at most \(q t_i/m_i+t_{i+1}<1/2+1/q\).

In A put \(t_*=\max_{i>0} t_i\). All other masses exceed \(t_*/2\) by (6.5), giving \(g t_*<2\sum_{i>0}t_i<2g t_*\). Hence \(t_*/3<\Delta<2t_*/3\), which proves the two assertions by (6.7). In B set \(m=4g\). Since \(t_{3\bmod g}>t_2/m\), the recurrence gives \(t_1>t_2\), so
\[
 2t_2/m<t_1/(2g)<\Delta=\frac{t_1/2+(1-1/m)t_2}{g}
 <3t_1/(2g)\le t_1/2 .
 \tag{6.8}
\]
The pair in \(B_1\) fails and all triples pass.

**The two older certificates.** Any common supermodular law satisfies \(p(T)+q p(I_T)\le1\) by testing \([T\subseteq\cdot]\). The same follows from \(K\), since all flow to common tails uses a fixed coordinate of \(T\) and avoids deletions in \(T\). Denote ordinary and private masses at position \(i\) by \(P_i,Z_i\). Testing entire cells yields
\[
 P_i+q(P_{i-1}+Z_{i-1}+Z_{i-2})\le1 .
 \tag{6.9}
\]
Summing forces \((q-1)\sum Z_i\le0\), then all inequalities bind, and the cyclic recurrence gives \(P_i=1/g\). Averaging column scores in \(B_0\) gives \(qP_q+(q+1)P_0/g=1\). For \(K\), outputs from \(B_q\) consume \(q/g\) flow, saturating every \(B_0\) coordinate at all deletions outside \(B_0\). Each \(B_0\) tail has an internal target, so these tails must use only \(B_0\) deletions. Their common \(B_1\) target needs \(q/g>1/g\), impossible.

For existence of a supermodular law, take \(\pi\) uniform within each ordinary cell of mass \(1/g\), zero on private sites. First work on the ordinary graph. For normalized monotone supermodular \(h\), apply the internal inequality in cell \(i\) to \(h_i(X)=h(X\cup B_{i+1})-h(B_{i+1})\). With expectation over a uniform vertex \(a\in B_i\), it says \(q\mathbb E h_i(O_a\cap B_i)\le\mathbb E h_i(B_i-a)\). This is immediate for empty internal rows and follows for the cycle by summing the singleton lower bounds on each deletion, using disjoint superadditivity. Thus
\[
 q\mathbb E h(O_a)\le\mathbb E h((B_i-a)\cup B_{i+1})+(q-1)h(B_{i+1}).
 \tag{6.10}
\]
In \(h(C_a)\) the first term on the right is supplemented by at least \(\sum_{j\ne i,i+1} h(B_j)\) before averaging. On summing over \(i\) these additional terms cancel the second terms of (6.10). Now add private vertices one at a time. The new target \(z_a\) increases only its owner's outgoing term among tested rows. Every ordinary deletion indexed outside the owner's ordinary output contains that output, so its increment is at least the owner's increment by supermodularity. These deletions have mass at least \((g-2)/g\ge q/(2g)\ge q\pi_a\). This proves the claimed common inequality, and the scalar column maximum of \(\pi\) is one. \(\square\)

Thus the two tests separate on graphs in both directions, and each beats all common supermodular laws **in the scalar bound obtained** on its family. Each family still has a Pillar 69 Theorem 4.1 certificate at threshold one. These examples do not claim a separation from its existence.

### 6.3. Strict coefficient margins and an existence equivalence

In both families the law \(y/L\) continues to certify the scalar inequality with \(q\) increased to \(q+\epsilon\) for every \(0\le\epsilon\le q(L-1)\). Indeed \(y(I_j)\le1/q\) by (6.1), so the unnormalized column costs remain at most \(1+\epsilon/q\le L\). No common supermodular law exists at any such increased coefficient with \(\epsilon>0\). Summing (6.9) with that coefficient would require at least \(g+\epsilon\) on the left and only \(g\) on the right. This gives a strict separation even after optimizing the old law.

**Theorem 6.3.** At a fixed cutoff the following statements are equivalent.

1. Some free digraph fails \(W\).
2. Some strong prime free digraph with \(v_q<1\), both degree sequences nonconstant and nonnormal adjacency, admits no certificate of Pillar 69 Theorem 4.1 with auxiliaries.

**Proof.** The second statement implies the first by (5.5) on induced subgraphs. For the converse take a failing \(U\), put \(v=v_q(U)\) and \(\delta=1-v/q>0\). Indeed, at a maximum atom of any probability the score is at most \(q-(q-1)/|U|\). In the cyclic construction of §6.2 put \(U\) in \(B_0\) and \(m>\max(|U|,2q/\delta)\) independent points in each other cell. Give **all** ordinary vertices their private vertices as there. Cell advance and freeness of \(U\) give freeness. The same module argument works even with arbitrary internal arcs of \(U\). Explicitly, a module meeting several ordinary cells meets every cell by testing missing successors. An omitted ordinary vertex then distinguishes the previous and next cells. All ordinary points force all private points. Two ordinary points in one cell force their private vertices and then the cell two steps ahead distinguishes them. One ordinary point together with a private point is distinguished by some member of the preceding cell, which has at least two members since \(U\) fails \(W\). Private-only pairs have distinct owners. The complete joins give strength, a private point has indegree one and outdegree at least two, and ordinary indegrees exceed one. Private outdegrees include \(2m\) and \(m+|U|\). This proves the structural assertions.

Take mass \(a=(1-\delta/(2q))/q\) on each of \(B_0,\ldots,B_{q-1}\) and mass \(b=\delta/(2q)\) on \(B_q\), with zero on private sites. Use an optimal row law inside \(U\), uniform laws elsewhere. These masses sum to one. Columns in \(U\) cost at most \(av+qb\le1-\delta/2\). Other ordinary columns cost at most \(qa+1/m<1\), and private columns at most \(qa<1\). Thus the graph has strict scalar slack. Yet (6.9) would force all ordinary masses to \(1/g\) and private masses to zero. The singleton tests inside \(U\), after subtracting \(q/g\) for the preceding cell and multiplying by \(g\), give a dual for \(W(U)\), a contradiction. \(\square\)

Thus asking even for one **existential** separation on this class at the original coefficient already asks for a counterexample to weighted CH. No such example is claimed here. The distinction concerns the old certificate with arbitrary returned auxiliaries.

### 6.4. Optimizing the two trace inequalities without prescribed equalizers

There is also a version requiring just a linear program, without guessing \(S\) or imposing (6.1). For \(k=2,3\) define
\[
 V_k=\min_{p\in\Delta}\ \max_{\substack{T\subseteq V\\ |T|=1\ \mathrm{or}\ k}}
             \{p(T)+q p(I_T)\}.                                  \tag{6.11}
\]
This tests the sharp common constant \(c\) in
\[
 \sum_i p_i\big(F(C_i)-q F(O_i)\big)\ge (1-c) F(V)
\]
for the direct sum of arbitrary nonnegative diagonal \(k\)-th powers and the hollow \(k\)-th powers of (6.3), with \(F\) their sum of compressed traces. The expansion (6.4) and a one-site diagonal isolate every test, giving precisely (6.11). Equality for a given matrix requires and suffices that every positive singleton and every contributing edge or triangle have load \(c\), when all loads are bounded by \(c\). Thus \(v_q\le V_k\). For a passing law at \(c=1\), positive scalar equality requires every singleton load to be one and every positive-law row to bind, by averaging. These requirements with the remaining row scores at least one are also sufficient. If the law has full support the only possible positive equalizer is \(M^{-1}\mathbf1\), which suffices exactly when it is positive and sums to one.

The **strict** tests \(V_k<1\) separate in both directions even with the law completely free. In A, \(V_2=v_q<1=V_3\). For the reverse take family C, the same construction with **every** independent cell of size two. Then \(V_3=v_q<1=V_2\). To see this, C has order \(6q+2\), indegree \(2g+2\) in \(B_1\), outdegrees four in \(B_0\) and three in \(B_1\), and the strength, girth, module, nonnormality and packing proofs of §6.2 apply verbatim by their incidence descriptions. The indicated indegree defeats uniform play. Equations (6.5)–(6.6) again give \(L>1\), and every triple in C falls under the remaining-set estimates after (6.7), since no independent cell contains a triple. This proves both lower-valued equalities using \(p=y/L\) and the scalar optimum.

For the other order \(k\), each independent cell has size exactly \(k\). A putative law at \(c<1\) must satisfy (6.9) with \(c\) on the right at each independent cell. The same bound at \(B_0\) follows by averaging the singleton loads there. Indeed the internal cycle and the diagonal contribute \((q+1)P_0/g=P_0\) in total to this average, and all the preceding ordinary and indicated private contributions count in full. Summing gives \(g+(q-1)\sum Z_i\le gc\), impossible. The common law of §6.2 achieves one. This proves the claims. In these two strict tests the higher trace terms change the best achievable margin even after optimizing over all laws.


## 7. The first order beyond the exclusion

### 7.1. A prime family with a second shared coordinate at another vertex

Let \(J_q\) have the rim \(U=C_g\), outer vertices \(y_1,\ldots,y_q\) as in \(D(C_g)\), and one new vertex \(z\) with
\[
                 I_z=U\setminus\{0\},\qquad O_z=\{y_2\}.          \tag{7.1}
\]
Here \(0\) is a designated rim vertex. This has order \(2q+2\). The projection \(z\mapsto y_1\) preserves arcs, giving freeness. All vertices communicate by the joins. At \(z\) the degrees are \(g-1\) and one, giving nonnormality, and at \(y_1\) and the rim the degree lists vary. Uniform dual play fails since \(1+qg>2g\).

For primality, intersect a module with the original cyclic substitution. The intersection is a module there. A directed cycle has no proper nonsingleton module, since an external predecessor of such a module would have to hit all its members. A module of the core meeting two positions meets every position by testing any missing successor, then contains all their points by comparing incoming incidences from adjacent positions. The only proper nonsingleton core module is therefore \(U\). The vertex \(z\) distinguishes its members, and \(U\cup\{z\}\) is distinguished by \(y_2\). The whole core is distinguished by \(z\). For a single original point together with \(z\), a rim point has the distinguishing predecessor \(y_q\), the point \(y_1\) has the distinguishing predecessor \(0\), and \(y_j\), \(j\ge2\), has the distinguishing predecessor \(y_{j-1}\).

On the core use \(\pi\) uniform on the rim of total mass \(1/g\), and \(1/g\) on each other position. Both score vectors equal one by direct substitution. Extend the dual by zero on \(z\), or split the mass of \(y_1\) equally with \(z\). The first dual is feasible since \(q(g-1)/g^2<1\) at \(z\). In the split law all columns bind except \(y_1,z\), both strict, since the identical outgoing sets preserve all other costs. If the value were one, an optimal column law would vanish on these two sites, and every original row would bind. Its restriction solves the original equalizer equations with a zero at \(y_1\), impossible by invertibility and positivity of \(\pi\). Thus \(v_q(J_q)<1\).

**Packing boundary for this test.** In fact \(J_q\) fails \(K\) whenever \(q>2\). Suppose (1.3) holds. Use cell masses \(P_0=p(U), P_1=p(\{y_1,z\}), P_j=p_{y_j}\) for \(2\le j\le q\). The ordinary load bounds on \(U\) and the exterior singletons give
\[
 L=1-P_0-qP_q\ge0,\qquad L_j=1-P_j-qP_{j-1}\ge0\quad(2\le j\le q).
\]
For \(h\notin U\) put \(t_h=p_h-\lambda_{h,y_q}\ge0\). The row \(y_q\) outputs all of \(U\), so \(\sum_{h\notin U}t_h=L\). The \(U\)-tails all use \(y_1\). They cannot use deletion \(y_1\), and at deletion \(z\) only tail \(0\) can be used, with weight at most \(t_z\) since its rim target is also in \(O_{y_q}\). Hence
\[
 L+\sum_{j=2}^q L_j=qP_0+P_1-1\le\lambda_{z,0}\le t_z\le L .
\]
The identity uses \(\sum P_i=1\). All inequalities bind. Thus \(t_h=0\) at every other exterior deletion, leaving no capacity for a rim target there. But the first inequality was obtained by allowing full \(p_h\) flow from \(U\)-tails at every deletion outside \(\{y_1,z\}\). Equality forces \(P_2=\cdots=P_q=0\). For \(q>2\) this contradicts \(L_j=0\) at any \(3\le j\le q\).

At the lower endpoint \(q=2\), take \(p_0=p_1=1/4,\ p_z=1/2\), zero elsewhere. Put \(\lambda_{z,0}=1/2,\ \lambda_{0,1}=\lambda_{1,1}=1/4,\ \lambda_{h,z}=p_h\), zero otherwise. Indeed the last column uses only \(y_2\), the other two used columns avoid \(y_2\), and at their respective deletions the outputs avoid the deleted sites and have disjoint loads from the last column. The column sums are \(2p\). Thus this endpoint is already closed for \(J_q\).


There is an exact low-dimensional formulation of the test on \(J_q\). Pinch to the block on \(U+y_1+z\) and every remaining singleton separately. This preserves all outputs, so a strict breach exists exactly when it exists after pinching. In fact the two copies' identical outputs imply that after pinching the deletion inequalities at them can be replaced by the single harder one. With \(B=H[U+y_1+z]\), put
\[
 S=Z_B(U+y_1+z),\quad d=Z_B(U),\quad
 a=S-\max\{Z_B(U+y_1), Z_B(U+z)\},\quad
 b_j=e^{H_{y_j y_j}}\ (2\le j\le q),\quad R=\sum_{j=2}^q b_j .
\]
Put \(b_1=a,\ b_{q+1}=d\), \(T=S+R\). With \(L_i=\{i+1\bmod g,y_1\}\cup(\{z\}\ \text{if }i\ne0,\ \varnothing\ \text{otherwise})\), the test is feasibility of
\[
 \begin{split}
 q b_{j+1}+b_j&>T &&(1\le j\le q),\\
 R&<\min_{i\in U}\{qZ_B(L_i)-Z_B((U-i)+y_1+z)\},\qquad b_2,\ldots,b_q>0 .
 \end{split}                                                       \tag{7.2}
\]
These follow by adding the traces of intact blocks at every deletion and reading the stated outputs. Conversely any positive solution gives the required scalar entries by logarithms. In particular \(a\) is a minimum **single** loss. Replacing it by \(S-d\) would change the test.

### 7.2. Exact search and error control

The [standalone verifier](verify_astra_datg97.py) uses integers, pairs of integers and rational arithmetic. For the analytic assertions the proofs above cover arbitrary orders. We specify the separate finite work here.

**Dense blocks.** Use \(H=A/8\) with a Hermitian Gaussian-integer numerator, zero-based sites, size \(s\in\{4,5,6\}\), variants \(v=0,1,2,3\). Diagonal entries of \(A\) are zero for indices below three and \(((3i+v)\bmod9)-4\) thereafter. The lower entries on the first triangle in order \(10,20,21\) are \(-1,5,5\). For the other lower entries \(i>j\) use
\[
 r=((i+1)(j+5)+3v)\bmod7-3,\qquad
 t=\begin{cases}0&v<2,\\ (i+2j+v)\bmod5-2&v\ge2.\end{cases}
\]
Use \(r+\mathrm i t\), replacing zero by one. In the complex variants overwrite \(A_{30}=2,\ A_{31}=2\mathrm i\), so the triangle through \(0,1,3\) has nonreal product. Use conjugate symmetry. Every pair is coupled, so even the coordinate projections fail to commute with the relevant two-site Hamiltonians. Every variant violates supermodularity on the first triangle by more than \(1/1000\), tested as \(Z(02)+Z(12)-Z(012)-Z(2)\).

For each tested compression of size \(m\), let \(D\) be the largest absolute row sum of its numerator, bounding each entry in modulus by the sum of absolute real and imaginary parts. A largest component of an eigenvector gives \(|\lambda(H)|\le D/8\). For degree \(N=40\), the verifier uses
\[
 \left|Z_H-\sum_{j=0}^N\frac{\operatorname{tr} A^j}{8^j j!}\right|
 \le \frac{m(D/8)^{N+1}}{(N+1)!}\frac1{1-D/(8(N+2))}.           \tag{7.3}
\]
This follows termwise from the eigenvalue bound and the geometric tail ratio, checked below one. Powers are exact, with imaginary trace checked zero. The partial numerator over \(8^j j!\) is obtained by multiplying the previous numerator by \(8j\) and adding \(\operatorname{tr}A^j\). Empty traces are exact zeros.

**Arbitrary diagonal extensions.** For any ordered placement of a block on sites \(T_0\), use an upper bound on
\[
 \sum_i p_i\big(q Z_H(O_i\cap T_0)- Z_H(C_i\cap T_0)\big)          \tag{7.4}
\]
by taking upper endpoints on outputs and lower on deletions. A nonpositive result and \(M^\top p\le\mathbf1\) rule out **all** remaining isolated diagonal weights at once. Indeed a weight \(w_j\) adds \(w_j((M^\top p)_j-1)\) to this average. This also covers arbitrary common shifts of the block by scaling. Use the unsplit \(\pi\) on \(J_q\), and the cell-uniform \(\pi\) of §6 on families A and B.

For \(2\le q\le7\) the search on \(J_q\) takes all injections into \(U\cup\{y_1,z\}\), and into the whole graph at the smallest cutoff. Counts include all variants and repeated data when different parameters specify the same effective test. The table counts placements with multiplicity. All upper averages were strictly negative.

| Active size | Real | Complex with a nonreal cycle | Total |
|---:|---:|---:|---:|
| 4 | 22,608 | 22,608 | 45,216 |
| 5 | 112,080 | 112,080 | 224,160 |
| 6 | 476,640 | 476,640 | 953,280 |
| All | 611,328 | 611,328 | 1,222,656 |

On the twelve examples of §6.2 use a list \(P\) consisting of the first three rim vertices, the first two of \(B_1\) and the first of \(B_2\), in construction order. With \(z_0,z_1\) the first private vertices, use \(P\), \(P\) with its first entry dropped and \(z_0\) appended, and \((P_0,P_3,P_1,P_4,z_0,z_1)\). Take prefixes of length \(s\) of each of the six rotations. All 1,296 real and 1,296 complex trials pass (7.4). As a separate row check, for exterior weights \(\tau w_j\), \(\tau>0\), intersect the relaxed strict half-lines
\[
 q Z^{\rm up}(O_i\cap T_0)-Z^{\rm low}(C_i\cap T_0)
       +\tau\big((Mw)_i-\textstyle\sum_j w_j\big)>0,             \tag{7.5}
\]
where \(w\) vanishes on the block. Use the all-ones profile off the block, then the core \(x\) of (6.1) with private weights \(\min_{i\in S}x_i/8\), zeroing block entries last. Each positive slope gives a lower bound, a negative slope an upper bound, and a nonpositive constant with zero slope rejects. All 5,184 intersections were empty. In 320 real and 315 complex trials the computed upper endpoint was positive, requiring comparison with the lower endpoint. The averaged test is stronger in its range of exterior weights.

These are finite, noncommuting trials on strict-slack primes. They neither exhaust Hermitian blocks of these sizes nor establish a universal lower bound of seven on interacting support.


### 7.3. Independent finite checks

| Check | Range | Result |
|---|---|---|
| Cyclic order classification | \(3\le k\le9\), first label fixed | 46,232 cyclic orders, 256 without reversed quadruples at winding at least three |
| Hamiltonian shortcut enumeration | \(4\le n\le9,\ g=\lfloor n/2\rfloor+1\) | 232,677 free labeled choices, 216 with coincident extra tail and head supports in \(T\), 6 positive deficient solutions, all rims |
| Tests (6.1)–(6.11) | A, B, C, \(2\le q\le7\) | 18 strong primes, 19,750 pairs and 387,519 triples, plus six cycle calibrations |
| Substitution and layers | \(2\le q\le11\) | 20 decorated instances and 40 periodic instances |
| Phase comparison | \(3\le\ell\le10\) | Strict increase on the full cycle and identical deletion bounds for three phases |

For cyclic orders the verifier tests the four linear representatives of a reversed cyclic quadruple, contracts all common consecutive runs, and checks the two step descriptions in §2.2 when the winding is at least two. For the Hamiltonian check use a distinguished unit index zero. Every extra edge \(i\to j\) of \(T\) avoids zero at both ends and has forward distance in \(1,\ldots,n-g\). Enumerate increasing subsets of these choices, pruning as soon as a proposed arc has a return of length at most \(g-2\). This is exhaustive for the specified labeled inputs, since adding arcs cannot destroy a cycle. The support comparison is (2.2)'s necessary condition. Each retained adjacency is invertible because its permutation terms all represent Hamiltonian cycles, of identical sign, including the ordinary one. The program solves for the full tight prices by rational elimination. For every positive solution of cost below \(g\) it checks the rim, common exit and exterior path directly. These counts concern the reduced Hamiltonian model, not all labeled free graphs.

For (6.1) the program solves both cyclic affine recurrences by evaluating a circuit at zero and one, and checks the resulting full row and column equations. The hollow powers are also computed by direct matrix products and compared with (6.4). To check primality, start with each pair and repeatedly add every outside vertex distinguishing a pair already present in either direction. It suffices to compare with the first member, since identical incidence to it is transitive. Every module containing the pair must contain every addition, and at termination the set is a module. The tests for \(J_q\) use the same procedure.

In the decorated checks the substituted positions are either position zero or the even positions up to \(g-2\), including coincident choices at small order. The periodic checks take \(b=2,\ldots,5\), \(G=b(\lfloor q/b\rfloor+1)\) cyclic cells of three labels with joins to different labels only. Reducing cell indices modulo \(b\) gives the required layers. Closed walks have length divisible by \(G\), and a \(G\)-cycle exists by alternating two labels for even length, or alternating on the first \(G-1\) cells then using the third label for odd length. The tail weight \(1/3\) gives load \(2/3\) at each site and mass \(G\), hence the deletion bound directly. The phase check uses a zero-diagonal cycle with path numerators \(1,2,3,1,\ldots\) and closing numerator \(-3,3\mathrm i,3\), all divided by eight. Deleting any vertex leaves a forest. By the phase gauge its trace is unchanged, as also checked by (7.3).

From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg97_single_coord_q1_and_operator_supermod_closure_strike10_allq/verify_astra_datg97.py
```

The timed run exited **0** with **0 warnings**, **11.11 s** wall time and **17,952 KiB** peak RSS, measured by GNU time. No `__pycache__` directory was present before or after. The verifier uses only the Python standard library, with no floating-point or built-in complex numerical data. These finite checks complement the paper proofs. They do not constitute kernel verification.

## Final. Closure scorecard and the next test

| Question | Result |
|---|---|
| Real and complex scalar-coordinate entropy | Proved for all orders through \(2q+1\). The first possible order is now \(2q+2\). |
| Sharp combinatorial boundary | The sole deficient graph through \(2q+1\) is \(D(C_g)\), and it attains \(\log q\) over both fields. |
| Other orders | All cyclically layered graphs, maximum outdegree two and its local extension, and separated substitutions as in §3.2. The first two results allow all block dimensions. |
| Higher-order tests | Two incomparable hollow-power tests with positive-equality rigidity, and strict optimized margin separations in each direction. Existence separation at the original coefficient would require weighted CH to fail. |
| Negative-energy limits and phases | At least \(q+3\) finite-energy modes for a strict limiting breach. Under hereditary \(W\), at least four interacting sites in one component with a negative-real-part cycle product. The exact field implication in the reverse direction remains open. |
| Universal conclusion | No unrestricted proof or counterexample for \(Q_1^{\mathbb R}\), \(Q_1^{\mathbb C}\) or weighted CH. |

The next explicit test is **(7.2) on \(J_q\) for \(q>2\) with an unrestricted Hermitian block of size \(q+3\)**. The exterior variables enter linearly. For fixed \(B\), the inequalities can be eliminated one variable at a time by intersecting all lower and upper bounds, retaining the strict comparison for every lower–upper pair. A solution with positive margins over either field would settle that field negatively. One can seek rational real and imaginary entries because strict inequalities persist in a neighborhood by the locally uniformly convergent exponential series. Conversely a proof of infeasibility for all \(B\) here would handle a prime strict-slack family exactly at the new boundary. The unresolved issue is how two partially shared sites affect the minimum single-deletion loss while preserving large traces on the rim outputs.

# Directed free groups, folds and the weighted girth problem

**Directed Algebraic and Topological Graph Theory · Pillar 53 · All integers \(q\ge2\)**

## Abstract

A fold remembers which letters can be read at a state. It can forget how many tails above that state enter a given column. Keeping these multiplicities gives a weighted Caccetta–Häggkvist bound even when the folded graph has loops. A second bound comes from directed length ratios. We compute its exact behavior under substitution by varying the allowed Hall deficiency. On a strong prime graph of free rank nine, every individual simple directed cycle fails the test and a mixture of four succeeds. A third bound uses turns in iterated positive words. We characterize when a finite iterate works. The action of the first letter on classes of turns forces at least \(q\) strictly slack columns whenever it does.

For the free-group dynamics we give a positive automorphism retaining an arbitrary strong support as an induced subgraph, a fully irreducible family with an arithmetic criterion, and explicit geodesics and reverse stretches. Finally, on two strong prime graphs the local Whitehead graph is complete bipartite, the characteristic polynomials agree and reversal identifies all marked length spectra. Their game values are \(1\) and \(q/(q+1)\). A single bit of first-iterate data separates them.

## Conventions and elementary facts

Put \(g=q+1\). Graphs for the game are nonempty, finite, simple and loopless. Labels, folds and transition matrices can also give multigraphs. For the game use the binary support unless multiplicities are expressly specified. Write \(A_{ij}=[i\to j]\), \(O(S)=\bigcup_{i\in S}O(i)\), and \(g(D)\) for directed girth, infinite on acyclic graphs. A positive closed walk contains a simple directed cycle, by cutting at repetitions. Thus \(\mathrm{QFree}(q)\) means \(g(D)\ge g\). Use column probabilities in the appropriate simplex \(\Delta\), and write
\[
 M=I+qA,\quad J=\mathbf1\mathbf1^\top,\quad
 v(B)=\max_{w\in\Delta}\min_i(Bw)_i
     =\min_{p\in\Delta}\max_j(B^\top p)_j,\qquad v_q(D)=v(M).       \tag{1}
\]
For the equality, every weighted average bounds the minimum from above. For \(t\) greater than the left optimum, the compact convex hull of the columns of \(B\) and \(t\mathbf1+\mathbb R_{\ge0}^{\,\mathrm{rows}}\) are disjoint. The vector from a nearest point of the first to a nearest point of the second separates them strictly, by differentiating squared distance along segments. Its entries are nonnegative by the unbounded rays. Normalize to sum one and let \(t\) decrease to the optimum, using compactness. This proves (1), including attainment. A law \(p\) with \(M^\top p\le\mathbf1\) certifies all inputs. At value one every optimal \(w\) vanishes at strictly slack columns, and every row in the support of \(p\) binds.

The determinant of \(M\) and each coordinate of \(\operatorname{adj}(M)\mathbf1\) are \(1\bmod q\), also for the transpose. Hence neither inverse applied to \(\mathbf1\) has a zero entry. In particular if \(p>0\) certifies and \(v_q=1\), then \(w=M^{-1}\mathbf1>0\) and **all** columns bind.

The interval \(I(n,d)\) has steps \(1,\ldots,d\) modulo \(n>d\). Write \(L_d=I(qd+1,d)\). Its girth is \(g\), since sums through \(q\) steps are too small and \(q\) steps \(d\) followed by 1 close. Both uniform laws give value one. The unit input in (1) gives \(n\ge1+q\delta^+\) whenever \(v_q\le1\). Conversely, at fixed \(q\), a strict weighted failure can be perturbed and scaled to positive integer masses \(a_i\) with \(Ma\ge(\sum a_i+1)\mathbf1\). Substitute \(L_{Na_i}\) at \(i\) with complete joins along base arcs. Its order is \(qN\sum a_i+n\) and every outdegree is at least \(N(\sum a_i+1)\). Take \(qN>n\). Thus the weighted assertion and \(\mathrm{LiteralAllQCH}\ q\) are equivalent universally at fixed cutoff once we check freeness.

In the substitution \(D=B[H_i]\) a closed walk crossing cells projects, on suppressing stays, to a positive closed walk. Each base cycle lifts and each child embeds. At fixed cell masses the external score is constant within a cell, so internal minima can be optimized independently. Thus
\[
 g(D)=\min(g(B),\min_i g(H_i)),\qquad
 v_q(D)=v\big(\operatorname{diag}(v_q(H_i))+qA_B\big).              \tag{2}
\]
The first separating node determines each arc in an iterated substitution. This gives associativity and the singleton unit of \(\mathcal O_q\), as in [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). A **module** is a set seen uniformly in each direction by every outside vertex. A graph is prime if it has no proper module of size at least two.

## 1. Labeled graphs and the subgroup they carry

Give each directed edge a positive generator of \(F_k\). In the underlying graph it can also be read backwards with inverse label. The rose \(R_k\) has one loop for each generator. Throughout the subgroup statements a base vertex is fixed in the connected graph or component under consideration. A map to it is an immersion precisely when the incoming and outgoing lists separately have no repetitions. Outgoing determinism alone controls only positive continuation. For example take a \(2g\)-cycle with distinct labels and add \(g\to1\) with the label of \(0\to1\). This is outgoing deterministic and \(q\)-free, but the two incoming germs at 1 fold.

### Theorem 1. The obstruction to folding and the synchronous product

Form the least vertex equivalence \(E\) such that for equally labeled arrows \(x\to y,\ x'\to y'\),
\[
                    x E x'\ \Longleftrightarrow\ y E y'.             \tag{3}
\]
Identify equal labeled triples in the quotient. Every complete sequence of folds ends at this quotient. A complete sequence stays \(q\)-free precisely when there is no list of \(1\le t\le q\) original arrows \(x_i\to y_i\) with \(y_i E x_{i+1}\) cyclically. In that event every sequence stays free. In a currently free graph an individual fold identifying distinct vertices \(x,y\) is safe precisely when both directed distances in the graph immediately before that fold exceed \(q\). The same tests with cutoff \(g(D)-1\) preserve finite girth exactly.

For a connected input with \(m\) edges, \(n\) vertices and \(b\) elementary folds whose opposite endpoints already coincide, the image subgroup has rank \(m-n+1-b\). Its based core is the quotient with nonbase hanging trees pruned. If that core has \(N\) vertices, the subgroup index is \(N\) when all letters occur once in each direction at every vertex, and infinite otherwise. In the finite case its rank is \(1+N(k-1)\).

For two immersions on \(n_1,n_2\) states write \(P_{ia}\) for the partial permutation matrix of letter \(a\) on graph \(i\), and \(P_{iu}\) for the ordered product along the word \(u\). The pullback, including all components, has multiplicity adjacency and girth
\[
 T=\sum_a P_{1a}\otimes P_{2a},\qquad
 g(T)=\min\{|u|:\ |u|>0,\ u\text{ positive},\
    \operatorname{tr}P_{1u}\operatorname{tr}P_{2u}>0\}
 \ \ge\ \max(g_1,g_2).                                              \tag{4}
\]
The based component carries the subgroup intersection. For simple labeled factors with one label per arc, \(T\) is binary and
\[
 v_q(T)\le\min\{v_q(D_1)/n_2,\ v_q(D_2)/n_1\}.                     \tag{5}
\]
Equality holds in the first bound if the second factor has a full permutation for every letter used by the first. When the first game has a strictly positive minimizing law this condition is also necessary. In particular the product of step-labeled \(I(n,d),I(m,d)\), \(n,m>qd\), consists of \(\gcd(n,m)\) copies of \(I(\operatorname{lcm}(n,m),d)\). Its girth is \(\lceil\operatorname{lcm}(n,m)/d\rceil\), its value \((1+qd)/(nm)\).

**Proof.** An elementary fold identifies two edges with equally labeled incoming or outgoing germs at the same vertex, together with their other endpoints. Each identification is forced by (3). At termination both implications in (3) hold, proving minimality and order independence. A closed quotient walk is exactly a cyclic list as stated. Walks survive every further fold. For one identification a new simple cycle must visit the merged vertex once, so cutting it there gives a path from one old endpoint to the other. Conversely such a path closes. Parallel edge deletion alone has no effect on these tests.

Collapse a spanning tree to see the \(m-n+1\) free generators. A fold loses one edge and either one or zero vertices. It preserves the subgroup of based loop labels. Indeed a switch between identified endpoints lifts by a two-edge path with freely trivial label, using the folded edges, also at the basepoint. Conversely every old loop projects. On the folded graph a reduced path reads a reduced word, giving injectivity. Deleting a hanging tree away from the basepoint changes no reduced based loop. In particular a nontrivial strong input has no pruning after folding. The positive words in the subgroup are exactly the positive based returns of the folded graph. Membership uses reduced labels, so positivity need not lift to an entirely positive return before folding.

A full core acts transitively on its vertices by the letters, with the based subgroup as stabilizer. Otherwise complete each missing signed direction by an edge to a fresh vertex and continue on the resulting trees, filling every unused direction. This connected cover is infinite and adds no reduced based returns. The same stabilizer argument gives infinite index. Counting \(Nk\) edges gives the finite-index formula. This is the graph proof of Nielsen–Schreier in the case used here. See also [Kapovich and Myasnikov on subgroup foldings](https://arxiv.org/abs/math/0202285).

An edge of the product is a pair of edges with one common letter. A reduced word lifts to a based loop there exactly when it does so in both factors. Expanding \(T^t\) gives (4) by the tensor trace rule. Lift a minimizing law \(p\) from the first factor as \(p_x/n_2\) per pair. For each original incoming edge there is at most one matching predecessor in the second factor. This gives (5), including the divided diagonal. In a cover, uniform lifting of the maximizing law gives the reverse inequality because each outgoing letter is available. For necessity take \(p>0\) and suppose the lifted bound \(\alpha=v_q(D_1)/n_2\) is attained. All product rows bind by positivity. The optimizing law is therefore \(\alpha(I+qT)^{-1}\mathbf1\), with no zero coordinate by the same congruence as in (1). All column loads must be exact. If a used letter on \(x\to y\) misses a predecessor at a second state \(z\), the load at \((y,z)\) loses at least \(qp_x/n_2>0\) from its upper bound, a contradiction. A partial permutation with every predecessor present is a permutation.

For arbitrary products an exact value formula is (1) with \(I+qT\), or the reciprocal sum of reciprocal component values for weak components. Indeed the minimum at component masses \(a_i\) is optimally \(\min_i a_iv_i\), maximized by equalizing. A pair of cycles on disjoint alphabets has an edgeless product, of value exactly the reciprocal of its order, so availability matters.

For the intervals, each orbit of simultaneous step 1 has length \(\operatorname{lcm}(n,m)\). All steps stay in that orbit and the step-sum and regularity computations give the assertions. \(\square\)

**Exact cores in the two basic constructions.** The step labeling of \(L_d\) gives the kernel of \(F_d\to\mathbb Z_n\) sending letter \(s\) to \(s\), of index \(n=qd+1\) and rank \(1+n(d-1)\). More generally merge names by any partition of the steps. Let \(r\) be the gcd of \(n\) and all differences within name classes, and let \(k\) be the number of names used. Translation by 1 propagates every forced difference. Conversely congruence modulo \(r\) satisfies (3). The folded graph is the complete \(r\)-state cover with these residues, rank \(1+r(k-1)\), index \(r\) in \(F_k\). Any genuine merge gives \(r\le d-1\) and step \(r\) becomes a loop. In fact **any** identification of two interval vertices is fatal, since its diameter is \(q\).

For a strong base of order at least two put \(s_i=|H_i|\), \(m_i=|E(H_i)|\). Before folding the strong substitution has rank
\[
        1-\sum_i s_i+\sum_i m_i+\sum_{i\to j}s_i s_j.                \tag{6}
\]
A fresh name per edge gives this core and infinite index, since labels are missing at other vertices. Instead use one name per base arc throughout its join, and distinct private names per internal edge. The join folds force each cell to a point, and this partition satisfies (3). The core is the base plus \(\sum_i m_i\) named loops, of rank \(1-|B|+|E(B)|+\sum_i m_i\) and infinite index. It stays free exactly for independent children. If the base already has an immersion labeling, its names can be reused on the joins, giving the same state set and rank, with index \(|B|\) exactly for a full base cover with no internal edges, otherwise infinite. Thus a folded rank needs a labeling convention.

For a base of arbitrary connectivity, apply the rank count to each weak component containing a base edge. All its expanded vertices are weakly connected because the joins are complete. Every cell there is incident to a join, so the same private-name fold still collapses it. Prune the based core as above, which leaves the rank unchanged. Isolated base vertices simply contribute the connected components of their children. For an arbitrary labeling, (3) followed by the spanning-tree and completeness tests gives the rank and index on every based component.

## 2. Positive words under substitution

For a sinkless support put one generator \(x_i\) at each **vertex** and choose a nonempty positive word \(W_i=\phi(x_i)\) listing its successors, possibly with repetitions. In this section the rose rank is the number of vertices. It usually differs from (6). Set \(P_{ij}=|W_i|_{x_j}\) with **tail rows**. This convention makes \(P\ell\) the vector of image lengths. Every edge iterate is reduced, the train-track property used here. A positive endomorphism need not be invertible. We use the local Whitehead graph of turns taken by edge iterates, with all directions retained, as distinct from an ideal Whitehead graph of periodic directions. The classical automorphism setting is developed by [Bestvina and Handel](https://annals.math.princeton.edu/1991/135-1/p01).

### Theorem 2. Words, turns and the stretch of a substitution

Let \(F(i),L(i)\) denote first and last letters. Two different positive directions form an illegal turn exactly if their \(F^n\)-images coincide, and two negative ones exactly if their \(L^n\)-images coincide. Mixed turns are legal. Identifying an edge \(u^-\!-\!v^+\) with the pair \((u,v)\), the complete local Whitehead graph is
\[
 \mathcal T=\bigcup_{t\ge0}(L,F)^t
 \{(u,v):uv\text{ occurs consecutively in some }W_i\}.              \tag{7}
\]
On a strong support the map expands every edge exactly when some word has length at least two. The stretch is the positive eigenvalue \(\rho(P)\). For binary words of \(L_d\) in increasing step order it is \(d\). There are no illegal turns and for \(d>1\) the graph (7) consists of \(c=\gcd(n,d-1)\) copies of \(K_{n/c,n/c}\), with edges \(v-u\equiv1\bmod c\). For \(d=1\) there are no taken turns.

For binary substitution words use the following exact rule. Keep the internal successor list of a vertex and add the full ordered alphabet of every successor cell. In the global leaf order this means scanning the cells, inserting the internal list at its own cell. Alternatively one may specify ordered slots for these lists. A concatenation of two nonempty lists preserves their internal pairs and adds just the last-to-first boundary pair, with first and last inherited from the two ends. Empty lists act as units. Apply (7) after the lists are joined. In particular count matrices, initial turns and both end maps suffice given the ordered pieces and their boundaries. For the global leaf order the word construction commutes with flattening a substitution tree.

Write \(A_i=A(H_i)\), \(C=A(B)\), \(a_i(t)=\mathbf1^\top(tI-A_i)^{-1}\mathbf1\), \(P=A(B[H_i])\). Then
\[
 \det(tI-P)=\prod_i\det(tI-A_i)\,
          \det(I-\operatorname{diag}(a_i(t))C).                     \tag{8}
\]
For a strong base of order at least two the stretch is the largest positive root after cancellation. If the children are out-regular of degrees \(e_i\), it is the Perron root of \(\operatorname{diag}(e_i)+C\operatorname{diag}(s_i)\). Over a directed cycle it is the unique \(t>\max e_i\) satisfying \(\prod_i(t-e_i)=\prod_i s_i\). Over \(L_d\) with identical child \(L_e\) it is \(e+d(qe+1)\).

**Proof.** The derivative on directions is \(F\) and \(L\) on the two signs. After \(n\) steps each orbit is on a cycle, where further collisions cannot start. An iterate creates only internal pairs and images of previous boundaries, giving (7). In the interval the seeds are all translates of \((0,1)\) for \(d>1\), and each step changes the difference by \(1-d\). For powers, \(\operatorname{supp}(A^k)\) has a closed walk of length \(t\) exactly when \(A\) has one of length \(kt\). On the interval this says \([kt,kdt]\) contains a multiple of \(n\), since every intermediate sum is achievable. Freeness must be checked anew. The map \(\phi^k\) itself has matrix \(P^k\), stretch \(\rho(P)^k\) and end maps \(F^k,L^k\). On a strong support it has the same graph of taken turns. Indeed, any occurrence in an iterate of depth \(j\) persists inside one of depth \(j+r\) whenever its input letter occurs at depth \(r\) in some word. One may choose any \(r\ge0\) by walking backwards along incoming arrows, in particular one making \(j+r\) divisible by \(k\).

Here are the positive matrix facts needed below. For an irreducible nonnegative matrix with a positive circuit, take the series \(S(t)=\sum_{j\ge0}P^j\mathbf1/t^{j+1}\). Its convergence threshold \(r\) is positive by that circuit and finite by the maximum row sum. As \(t\downarrow r\) its norm tends to infinity. Otherwise the limit satisfies \(PS=rS-\mathbf1\le(r-\epsilon)S\) for some \(\epsilon>0\), implying convergence below \(r\) by comparison. Normalize \(S(t)\) by its sum and take a subsequence. The limit \(u\) satisfies \(Pu=ru\), and any zero propagates to all successors, so \(u>0\). Comparing a complex eigenvector at a maximum of \(|z_i|/u_i\) shows \(|\lambda|\le r\). Applying the argument to the transpose gives a positive left eigenvector \(p\). Two positive right eigenvectors are proportional by subtracting the largest fitting multiple and propagating a zero, likewise on the left. For primitive \(P\), meaning some power is strictly positive, \(K_{ij}=P_{ij}u_j/(ru_i)\) is stochastic and a power has all entries at least \(\eta>0\). That power contracts the range of each real column by at most \(1-n\eta\), by subtracting the common part of the rows. The invariant mean with weights \(p_i u_i/(p^\top u)\) then yields
\[
                   r^{-k}P^k\longrightarrow up^\top/(p^\top u).      \tag{9}
\]
Even without primitivity, comparison of \(\mathbf1\) to multiples of \(u\) gives growth of every \(P^k\mathbf1\) at rate \(r\). Pairing \(P\mathbf1\ge\mathbf1\) with \(p\) gives strict growth precisely in the stated case.

The leaf order lists precisely the heads determined at the first separating node. The boundary rule follows by inspection of a concatenation. If \(U\) has the cell indicators as columns then \(P=\bigoplus A_i+UCU^\top\). Factor the block diagonal resolvent and use \(\det(I-XY)=\det(I-YX)\), obtained by eliminating either diagonal identity block of \(\left(\begin{smallmatrix}I&X\\Y&I\end{smallmatrix}\right)\). This proves (8) first off the poles and then as a polynomial identity. A positive eigenvector of the smaller regular-cell matrix lifts by repetition. Multiplying the resulting cycle equations gives the product formula, strictly increasing above the largest degree. \(\square\)

## 3. Two marked constructions and their folding paths

A point of \(CV_r\) is a marked metric core graph of volume one, modulo marking-preserving isometry up to homotopy, with bivalent subdivisions suppressed. A marking is a homotopy equivalence from a fixed rank-\(r\) rose, so conjugacy classes can be followed between points. We write \(d(X,Y)\) for the log of the least Lipschitz constant of a change of marking from \(X\) to \(Y\). Every reduced cyclic loop gives a lower bound by its target-to-source length ratio, since tightening only decreases length. The classical Lipschitz distance is the logarithm of the maximum length ratio over a finite candidate list comprising circles, figure-eights and barbells, with the connecting segment traversed twice in a barbell. See [Francaviglia and Martino](https://arxiv.org/abs/0803.0640) and [Algom-Kfir and Bestvina](https://arxiv.org/abs/0910.5408). For all ordinary \(CV\) computations here we exhibit matching maps and loops directly. Rank one is interpreted as the normalized circle.

### Theorem 3. Subgroup metrics and an automorphism containing the full support

For an immersion word map, pull back a volume-one rose metric \(\ell\) to its marked subgroup core and normalize. Writing \(z=P\ell\), \(Z=\sum z_i\), its forward and reverse exponential distances from the original marked rose are
\[
                 \max_i z_i/(Z\ell_i),\qquad
                 \max_i Z\ell_i/z_i.                                \tag{10}
\]
For substitution, \(z_{ix}=(A_i\ell_i)_x+\sum_{i\to j}\|\ell_j\|_1\) in the binary case. If each child word has distinct prescribed first and last positions and each child has permutation end maps, insert all external lists between those positions to obtain an immersion. This applies in particular to children \(L_e,\ e\ge2\).

There is also a genuine automorphism for **every** nontrivial strong \(D\), including all strong substitutions. Fix \(h\ge g\), take letters \(x_{i,s}\) for \(0\le s<h\), and put \(y_i=x_{i,h-1}\). For any positive lists of Theorem 2 define
\[
 f(x_{i,s})=x_{i,s+1}\ (s<h-1),\qquad
 f(y_i)=x_{i,0}W_i(y).                                              \tag{11}
\]
Its support is strong of girth \(\min(h,g(D))\) and induces \(D\) on the \(y\)'s. Its characteristic polynomial, stretch and Perron lengths are
\[
 \det((t^h-1)I-t^{h-1}P),\qquad
 \lambda-\lambda^{1-h}=\rho(P),\qquad \ell_{i,s}=\lambda^s u_i,
 \quad Pu=\rho(P)u.                                                 \tag{12}
\]
Normalize the lengths by their sum. Use the convention that the forward marking change reads \(f\). For the resulting \(X\) and \(fX\),
\[
 \exp d(X,fX)=\lambda,\qquad
 \exp d(fX,X)=\lambda^{h-1}+\rho(P)\lambda^{h-2}.                    \tag{13}
\]
Thus (8), (12) and (13) give both distances and their ratio of logarithms under substitution. The derivative on positive directions rotates each private \(h\)-cycle. The last-direction map follows the chains and then \(L\) on the top letters. Negative directions at \((i,s),(j,t)\) are illegal exactly when distinct and \(L^{n+s}i=L^{n+t}j\). The seeds for (7) are the old pairs on top and \((x_{i,0},y_{F(i)})\). In particular the pairs with first endpoint below the top are precisely
\[
                  (x_{i,s}, x_{F(i),(s-1)\bmod h}),\quad s<h-1.      \tag{14}
\]

**Proof.** For an immersion the subdivided source rose is already folded, and its edge lengths are exactly \(z\). The linear map on each petal and the longest-ratio petal give matching bounds in either direction. Summing lists proves the block formula. For \(L_d\), \(|\det A|=d\). Indeed on the \(n\)-th roots of unity its eigenvalues are \(\sum_{s=1}^d\zeta^s\), by the geometric eigenvectors, independent by the Vandermonde determinant. The factor at 1 is \(d\) and the other absolute values multiply to one since \(\zeta\mapsto\zeta^d\) permutes the nonidentity roots. Thus for \(d>1\) the original interval endomorphism cannot act by re-marking, as its abelianization is not unimodular. More generally an immersion with some long petal cannot be onto. A length-one word would have to be read on a single whole short petal, and there are too few. Formula (10) compares two marked cores.

For (11) the inverse sends height \(s>0\) to its predecessor and sends \(x_{i,0}\) to
\(y_i W_i(x_{\bullet,h-2})^{-1}\). Substitution cancels the suffixes in both compositions. Every circuit leaving the top contains a full private lap or, after its removal, a top circuit. Eliminate the first \(h-1\) layers of \(tI-P_f\) for \(t\ne0\). They contribute \(t^{n(h-1)}\) and leave \((t-t^{1-h})I-P\), proving (12). The scalar function is strictly increasing on \(t>0\) and the displayed lengths satisfy the eigenvector equations. All forward petal images have ratio \(\lambda\). The inverse ratios are \(1/\lambda\) above the bottom and \(\lambda^{h-1}+\lambda^{h-2}(Pu)_i/u_i\) at the bottom. All individual images are cyclically reduced. Linear maps and the petal bounds prove (13). At time \(h-1+n\) every last direction is on a cycle with precisely the stated iterate. Tracking a boundary from height zero proves (14).

**A geodesic by folds.** Before normalizing, start with \(\lambda X\), the metric of the forward image words measured in \(X\). Fold the suffix of each long image from right to left against the singleton loop whose image is that suffix letter, one letter at a time. More explicitly, for a remaining loop of length \(c>b\) ending in the image of the singleton of length \(b\), identify terminal segments of length \(s\in[0,b]\). The residual edges of lengths \(c-s,b-s\) meet a common tail of length \(s\). At \(s=b\) suppress the zero edge. The long generator now reads the residual loop followed by the singleton, in front of suffixes already removed. Each step preserves rank and marking, since the two residual paths followed by the common tail give a basis, with an elementary basis multiplication at completion. The remaining prefix always contains the positive-length first letter. The final first-letter permutation identifies the target rose. Every intermediate quotient is nonexpanding in raw length and an untouched or folded-against singleton remains a reduced loop of constant raw length. Thus for any two ordered times the normalized distance is exactly \(\log(V_{\rm earlier}/V_{\rm later})\), where \(V\) is current volume. This gives a geodesic with parameter \(\log(\lambda/V)\). \(\square\)

### Theorem 4. A fully irreducible family with an exact converse

Choose \(1\le s<n,\ n-s\ge g,\ a\ge4n^2\) integral. On \(n\) letters take
\[
 f(x_i)=x_{i+1}\ (i<n-1),\qquad f(x_{n-1})=x_0x_s^a,\qquad
 \lambda^n=1+a\lambda^s.                                            \tag{15}
\]
The support has girth \(n-s\). It is contained in \(L_d\) when \(n=qd+1,\ s+1\le d\). The automorphism is fully irreducible if and only if \(c=\gcd(n,s)=1\). Here fully irreducible means that no positive power preserves the conjugacy class of a nontrivial proper free factor. With lengths proportional to \(\lambda^i\), the two exponential distances are \(\lambda\) and \(\lambda^{n-1}+a\lambda^{s-1}\). The illegal turns are the distinct negatives congruent modulo \(n-s\). The taken pairs are
\[
 \{(i,i+s\bmod n):0\le i<s\}\ \cup\
 \{(i,j):s\le i<n,\ 0\le j<n,\ j\equiv i\bmod c\}.                  \tag{16}
\]

**Proof.** The inverse sends \(x_0\) to \(x_{n-1}x_{s-1}^{-a}\) and other letters to their predecessors. The two return lengths are \(n,n-s\). The first map rotates, the last feeds the cycle \(s,\ldots,n-1\). Apply (7) to \((0,s),(s,s)\). On the cyclic part simultaneous advance has periods \(n-s,n\), giving exactly the compatible residues by the elementary simultaneous congruence rule. The same petal and terminal-fold arguments as in Theorem 3 apply. The unique positive root in (15) exceeds one, by strict increase of \(t^{n-s}-t^{-s}\).

If \(c>1\), every symbol advances one residue modulo \(c\). The \(c\)-th power preserves each corresponding coordinate factor, with equality since inverse words lower residues by one. For \(c=1\), abelianization has characteristic polynomial \(t^n-at^s-1\), since successive images of the first basis element give the full basis before the final relation. Put \(b=1-2/a\). Every root in the closed unit disk satisfies \(|z|^s\le2/a\), hence \(|z|^n\le2/a\), and
\[
 b/a\le |z|^s\le 1/(ab).
 \qquad\text{Outside the disk}\qquad
 ab\le |z|^{n-s}\le a/b.                                            \tag{17}
\]
The latter bounds follow from \(z^{n-s}=a+z^{-s}\). There is no unit root. A periodic free factor supplies a proper invariant rational subspace for some power on homology, since its basis extends to a free basis and conjugation acts trivially. The invariant lattice obtained by intersecting that subspace with \(\mathbb Z^n\) is carried onto itself by that power and has determinant of modulus one there. Consequently a nonempty proper submultiset of the original roots has product of modulus one, by triangularizing the power on the invariant subspace and quotient. With \(u\) inside and \(v\) outside, raise the product to \(s(n-s)\) in (17). It follows that
\[
 a^{|vs-u(n-s)|}\le b^{-[u(n-s)+vs]}\le b^{-n^2}\le2,               \tag{18}
\]
where \((1-2/a)^{n^2}\ge1-2n^2/a\). Thus \(vs=u(n-s)\). Coprimality gives \(n\mid u+v\), a contradiction. This proves the criterion without any presumption that a primitive transition matrix alone detects free factors. \(\square\)

## 4. The directed length cone

A directed marking records positive closed walks and concatenation. On a fixed strong support with at least one edge, take positive edge lengths with \(\ell(C)\ge g\) for each directed cycle. Identify lengths differing by a vertex gradient. For a metric section fix a strictly positive circulation \(b\) and \(\langle b,\ell\rangle=V\) at a feasible volume. Such a circulation exists by summing a circuit through each edge. Ordinary edge volume is an instance when the support is Eulerian. We also use the unnormalized stretch \(\Lambda\), which can be below one. These conventions keep directed length comparison separate from ordinary marked \(CV\), where inverse traversals are allowed.

### Theorem 5. Candidates, folds and cut distortion

For two length profiles \(X,Y\) on this support,
\[
 \Lambda(X,Y)=\sup_W\frac{Y(W)}{X(W)}
   =\max_{C\ {\rm simple}}\frac{Y(C)}{X(C)}
   =\min_{f:V(D)\to\mathbb R}\max_{e=ij}
                   \frac{Y_e+f_i-f_j}{X_e}.                         \tag{19}
\]
The supremum is over nonempty positive closed walks. On the section \(d_+=\log\Lambda\) is an asymmetric metric modulo gradients. Write \(R_+,R_-\) for the largest and smallest displayed cycle ratios. For distinct classes the asymmetry quotient and a forward geodesic are
\[
 \frac{d_+(X,Y)}{d_+(Y,X)}=\frac{\log R_+}{-\log R_-},\qquad
 X_t=(1-t)X+tY,\quad \tau(t)=\log(1-t+tR_+).                        \tag{20}
\]
For example on \(L_d,\ d>1\), set \(X_s=d+1,\ Y_s=2s\) on step \(s\). The stretches are \(2d/(d+1)\) and \((d+1)/2\).

For unit graph distance \(d_D\), set \(R_{ij}=d_D(j,i)\) on arcs, and let \(c_1\) be the least \(L\) for which a nonnegative combination of directed cuts \(f\) satisfies \(d_D\le f\le Ld_D\). Then
\[
       q\le\Lambda(\mathbf1,R)\le c_1(d_D)\le\operatorname{diam}D.     \tag{21}
\]
Equality throughout holds on \(L_d\). On \(C_g\) with every cell replaced by \(r\) independent points, the first stretch is still \(q\), while \(c_1=\max(q,g(1-1/r))\).

**Proof.** Split any positive closed walk at repeated vertices. Its ratio is a weighted mean of simple-cycle ratios. A gradient telescopes. For the converse put \(K=R_+\) and give each edge cost \(Y_e-KX_e\). There is no positive circuit. Maximum path costs from an extra zero source are finite since removing repeated portions never decreases cost. These costs \(f_j\) satisfy \(f_j\ge f_i+Y_e-KX_e\), as required. Products of stretches give the triangle inequality after taking logs. Every circulation decomposes into nonnegative multiples of simple cycles, by subtracting the least flow on a positive cycle until an edge vanishes and repeating. For strictly positive \(b\) any specified cycle can be used first. Thus equal volume implies \(R_-\le1\le R_+\), with either equality forcing all ratios one. A cochain with zero periods is a gradient, by integrating from a basepoint and closing alternative paths by the same return. For \(s<t\) the ratio \((1-t+tr)/(1-s+sr)\) increases with \(r>0\). This proves (20), with positivity and the systole floor preserved by convexity. Constant-step circuits at steps \(d,1\) attain the two edge bounds in the example.

There is also a directed fold with changing combinatorics. Begin with two oriented laps meeting at one point. At \(0\le t\le1\) identify their initial length \(t\), giving a common outgoing segment followed by two private returns. Give the full laps lengths \(a_t=g(2+t)\), \(b_t=g(3-t)\), subdividing each private part into \(g\) edges. At zero omit the common edge. The graphs are \(q\)-free and have fixed sum of marked lap lengths. Going from \(t\) to \(s>t\), map the common segment to the beginning of the new one with slope \(K=a_s/a_t\). This fits since \(Kt\le s\). Map each remaining path at constant speed to the remaining part of its lap. The slopes are at most \(K\), since \(b_s\le Kb_t\). The extra shared image is the fold. Every marked positive closed word splits at the common origin into laps. Therefore the stretches in the two directions are \(a_s/a_t,b_t/b_s\) in the directed length metric. The first is also achieved by the explicit directed map. Parameter \(\log(a_t/a_0)\) gives a geodesic. On the other hand folding alone with all marked periods unchanged is stationary in this quotient.

For a cut \([i\in S,j\notin S]\) the forward minus reverse cost is \(\mathbf1_S(i)-\mathbf1_S(j)\). Summing on any circuit equates the two totals. Domination on reverse arcs gives (21), using the singleton cuts for the constant upper bound. Each reverse distance is at least \(q\) by girth. The interval diameter is \(q\) by the formula \(\lceil j/d\rceil\) at offset \(j>0\).

In the enlarged cycle reverse arc distances are \(q\), within-cell distances off the diagonal are \(g\). For every cut, the mean symmetric cost between cells with selected fractions \(u,v\) exceeds the mean of their two within-cell expectations by \((u-v)^2/2\), sampling with replacement. Average over consecutive cells. The skew telescopes in expectation, giving the extra lower bound \(g(1-1/r)\). For the upper bound choose one point independently per cell, average its directed cut with weight \(gr\), and add whole-cell singleton cuts if needed. The first cost is \(g\) within and \(g(1-1/r)\) across, and the latter can be raised to \(q\) when smaller. This proves the comparison with [Pillar 42, Theorems 1–2 and (7)](../astra_datg42_directed_quasimetrics_cut_cones_flow_cut_allq/report.md). \(\square\)

## 5. A folding certificate with multiplicities

### Theorem 6. The information needed above a folded state

Let \(V_i\) be the fibers of the state map after any sequence of folds, \(s_i=|V_i|\). Loops and parallel letters in the folded target are allowed. Let \(b_{ij}\) bound the number of distinct tails from \(V_i\) entering any one vertex of \(V_j\), capped at \(s_i-[i=j]\). In particular one can sum the per-letter incoming caps on the folded arrows \(i\to j\) and then cap the sum. Put
\[
 K_{ij}=\frac{[i=j]+qb_{ij}}{s_i},\qquad
 U=\min_{a\in\Delta}\ \max_{j,\ y\in V_j}
      \left(\frac{a_j}{s_j}+q\sum_i\frac{a_i}{s_i}|I(y)\cap V_i|\right),
 \quad I(y)=\{x:x\to y\}.
                                                                         \tag{22}
\]
Then \(v_q(D)\le U\le v(K)\). Either upper bound at most one certifies weighted CH. The cap bound is exact on any realization with incoming counts \(b_{ij}\) everywhere and outgoing counts \(s_j b_{ij}/s_i\) everywhere on the corresponding rectangle. For the cap bound at an optimal \(a\), equality holds precisely when a law \(w\) has \(Mw\ge v(K)\mathbf1\) and is supported on columns \(y\in V_j\) with
\[
         (K^\top a)_j=v(K),\qquad
         |I(y)\cap V_i|=b_{ij}\quad\text{whenever }a_i>0.             \tag{23}
\]
All rows in positive-mass fibers must then bind.

A useful sharp special case is a fiber \(S\) inducing a two-sided \(d\)-regular graph on \(N=qd+1\) vertices. Suppose no outside column has more than \(d\) incoming tails from \(S\). Then
\[
 v_q(D)\le1,\qquad
 v_q(D)=1\ \Longleftrightarrow\
            |O(x)\cap S|\ge d+1\quad\text{for every }x\notin S.        \tag{24}
\]
The maximizing law at equality is unique and uniform on \(S\).

**Proof.** Spread \(a_i\) uniformly in each fiber. The exact load at \(y\) is the expression in (22), bounded by \((K^\top a)_j\). Equality of the averages in (1) gives precisely the support restriction (23) and binding rows. Conversely the row inequality supplies the matching lower bound. With the stated biregularity, spreading any column masses uniformly gives exactly the reduced row scores, proving sharpness. The caps are even realizable as simple rectangles whenever the displayed outgoing counts are integral, disregarding any extra girth or prescribed-label conditions. In a cross rectangle deal out \(b_{ij}\) consecutive cyclic source indices per target, continuing from the previous place. Within a cell use steps \(1,\ldots,b_{ii}\).

For a map to a loopless image, fill allowed rectangles to their largest caps. This recovers \(\operatorname{diag}(1/s_i)+qA_{\rm image}\) of [Pillar 35, Theorem 4](../astra_datg35_directed_model_theory_twin_width_wl_ultraproducts_allq/report.md). For a two-sided cover take one incoming lift per base arrow. Biregularity gives the exact divided value of [Pillar 8, Theorem 4](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md), including the analogous counting formula with multiplicities. [Pillar 9, §4](../astra_datg9_directed_sheaves_and_gammoids_allq/report.md) uses phases on the graph. No phase or deck action is required here.

For (24) use only \(S\). Its internal loads are one, its external loads at most \(qd/N<1\). At equality all column mass lies inside, and all rows there bind. Invertibility modulo \(q\) forces the uniform law. Each other row then requires at least \(\lceil N/q\rceil=d+1\) heads in \(S\). Conversely those heads suffice. \(\square\)

**A prime separation with the same folded core and caps.** Add \(z\) to \(S=L_2\), with sole entrance \(0\to z\) and exits \(X=\{1,2,3\}\) or \(X=\{1,3\}\). The graph is strong and any cycle through \(z\) has length at least \(2+\lceil(2q+1-3)/2\rceil=g\). It is nonnormal since in- and outdegrees at \(z\) differ, so the corresponding diagonals of \(A^\top A,AA^\top\) differ. Uniform row mass fails at 1. Keep the two step names, use one new name for the entrance and a fourth for all exits. Identifying 1 with 3 forces all old states together by translation, since \(2q+1\) is odd. The two-state result has two loops and the two crossing arrows. Its rank is three. Both cap matrices are
\[
                \begin{pmatrix}1&q/(2q+1)\\ q&1\end{pmatrix}.       \tag{25}
\]
They certify, but only the first graph is tight by (24). For the other there is also a strict dual construction. Put \(r=-qM_S^{-\top}\mathbf1_X\). Give the old vertices masses \(\mathbf1/N+\epsilon r\) and \(z\) mass \(\epsilon\). Old loads remain one, the last is below one for small positive \(\epsilon\), and the total is \(1+\epsilon(1-q|X|/N)>1\). Normalize.

For clarity, \(L_2\) is prime. In any nonsingleton module choose a pair \(x,x+h\) of smaller circular separation \(h\le q\). If \(h\ge2\), \(x+1\) distinguishes the pair. A consecutive pair \(x,x+1\) forces \(x-2\) by its outgoing distinction and then \(x-1\) by opposite orientations to \(x-2,x\). Repeat around the cycle. A module of the extension intersects the old graph in a module there. All old vertices force \(z\), and a pair consisting of \(z\) and one old vertex is distinguished by an old predecessor of the latter other than 0. This proves primality.

Moreover no homomorphism to **any** \(q\)-free target can identify a pair. Old pairs are separated by the diameter bound, \(0\to z\) separates that pair, and \(z\) reaches every other old vertex within \(q\) steps using 1 or 3 first. An identification closes a forbidden walk. Thus the compression in (25) genuinely goes beyond proper \(q\)-free image reductions. The two graphs also have no \(g\) disjoint open rows, since every row meets at least two of the \(2q+1\) old columns.

## 6. A game on directed candidates

For a probability \(p\) define its Hall deficiency and the best load at an allowed deficiency \(u\) by
\[
 \delta_D(p)=\max_{S\subseteq V}\{p(S)-p(O(S))\},\qquad
 H_D(u)=\min_{\delta_D(p)\le u}\|M^\top p\|_\infty,\quad 0\le u\le1.  \tag{26}
\]
An empty feasible set has value \(+\infty\). In particular \(H_D(1)=v_q(D)\). Write \(\beta_D=H_D(0)\).

### Theorem 7. Cycle mixtures, their composition and a prime optimum

On a strong nontrivial graph, for any \(\epsilon>0\) let \(Y_w(ij)=1+\epsilon(Mw)_i\) on arcs. Then
\[
 v_q(D)\le\beta_D
  =\max_{w\in\Delta}\min_C\frac{\sum_{i\in C}(Mw)_i}{|C|}
  =\max_w\frac{\Lambda(Y_w,\mathbf1)^{-1}-1}{\epsilon}.              \tag{27}
\]
Thus \(\beta_D\le1\) proves weighted CH. The minimum uses simple directed cycles and the formula uses raw lengths before normalization. If a minimizing mixture has value one, game equality holds exactly when there is a probability \(w\) supported on columns of load one with scores one on its positive rows and at least one elsewhere.

For \(D=B[H_i]\) the entire function in (26) composes. Choose masses \(a\in\Delta\), numbers \(0\le d_i\le1\) with \(H_{H_i}(d_i)\) finite on positive cells. For each \(J_0\subseteq V(B)\) put \(N=O_B(J_0)\). Then
\[
 \begin{split}
 H_D(u)&=\min_{a,d}\ \max_j
       \{ a_j H_{H_j}(d_j)+q(A_B^\top a)_j\},\\
 &\hspace{3mm}\sum_{i\in J_0\setminus N}a_i d_i-a(N\setminus J_0)
          \le u\qquad\text{for every }J_0 .
 \end{split}                                                        \tag{28}
\]
A zero-mass term is zero. In particular at \(u=1\) the rule reduces to (2).

**Proof.** A law has zero deficiency exactly when it is the vertex marginal of a nonnegative circulation of total edge mass one. Necessity follows by sending mass out of \(S\). For sufficiency put two copies of the vertex set between a source and a sink, with left and right capacities \(p_i\) at the ends and capacity two on every allowed middle arc. Maximize the transmitted flow on the compact feasible set. If its value is less than one, the sink is unreachable along residual edges since a residual path permits positive augmentation. The reachable left set \(S\) has reachable right set exactly \(O(S)\), because no middle edge saturates and a right vertex can first be reached only from the left. All edges out of the reachable cut saturate and all reverse crossings carry zero. Thus the flow equals \(1-p(S)+p(O(S))<1\), impossible. Identify the two copies to obtain the circulation.

Cycle subtraction as in Theorem 5 identifies the possible marginals with the convex hull of uniform vertex laws on simple directed cycles. Apply (1) to their averaged rows. Equation (19) on the raw profiles gives the last expression in (27). The equality criterion follows by pairing the laws. The original game can have strict slack even when the circulation optimum is one.

Disintegrate \(p\) into \(a_i p_i\). For a set meeting exactly the cells \(J_0\), the cells of \(N\) are covered entirely by its neighborhood. In \(J_0\cap N\) use the full cell to maximize the difference. In \(J_0\setminus N\) maximize the internal deficiency independently. A nonempty maximizer always exists since taking a full cell gives a nonnegative difference. Consequently the exact deficiency is the maximum of the left sides in (28) at \(d_i=\delta_{H_i}(p_i)\). The load in each cell is its scaled internal load plus the displayed external term. This proves one inequality. Conversely choose internal minimizing laws at the permitted \(d_i\). Their actual deficiencies can only decrease, proving the reverse inequality and attainment whenever feasible. \(\square\)

**The full curve for one enlarged phase.** Replace phase 0 of \(C_g\) by \(s\ge2\) independent points. Let \(P\) be the cyclic successor matrix, \(E=e_0e_0^\top\), \(T=I+qP-\gamma E\), \(\gamma=1-1/s\), and \(v=(\mathbf1^\top T^{-1}\mathbf1)^{-1}\). The whole interpolation is
\[
 H_D(u)=\max\{v,1-u/(g z_0)\},\qquad
 z_0=\frac{1-q^{-2\lfloor g/2\rfloor}}{(q-1)(1-(-1/q)^g)}.           \tag{28a}
\]
In particular \(H_D(0)=1>v_q(D)\).

**Proof.** With phase masses \(a\), the optimal internal distribution is uniform by the diagonal term. Neighborhoods depend only on the phases met. Taking all points of those phases gives
\(\delta=\sum_i(a_i-a_{i-1})_+=\tfrac12\sum_i|a_i-a_{i-1}|\).
The objective is \(\|T^\top a\|_\infty\). Write \(R=(I+qP)^{-1}\). Successive substitution gives
\[
 (Rf)_j=\frac{\sum_{l=1}^g(-1/q)^{l-1} f_{j-l}}{q(1-(-1/q)^g)}.
                                                                         \tag{28b}
\]
Thus \(|R_{ij}|\le4/7\), \(|R_{00}|\le1/7\). Solving the rank-one correction gives
\(T^{-1}\mathbf1=g^{-1}(\mathbf1+\gamma R e_0/(1-\gamma R_{00}))\),
and similarly with transposes. Both vectors are positive by the bounds, and both sums exceed one since the row and column sums of \(R\) are \(1/g\). After scaling by \(v\) they are matching laws, so \(v=v_q(D)<1\).

Put \(a^*=vT^{-\top}\mathbf1\). By (28b), \(a^*_{g-1}>v/g\) and the deviations from \(v/g\) alternate backwards, shrinking by \(1/q\) per step down to phase 0. Thus \(d_i=\operatorname{sgn}(a^*_i-a^*_{i-1})\) is \((-1)^{g-1-i}\) for \(1\le i<g\), with \(d_0=-1\). Set \(k_i=(d_i-d_{i+1})/2\). Then \(k^\top a\le\delta(a)\) with equality at \(a^*\). For \(z=Rk\), the entries \(k_{g-1},k_{g-2},\ldots,k_0\) alternate from 1 with a final zero in odd length. Hence every sign aligns in (28b) at \(j=0\), with any zero on the smallest weight. Summing gives (28a)'s \(z_0=\max_j z_j\). Also \(\sum z_j=0\). The probability \(w=(\mathbf1-z/z_0)/g\) has \(w_0=0\), so \(Tw=\mathbf1-k/(gz_0)\). Pairing gives the affine lower bound in (28a), tight at \(a^*\) and at uniform phase masses. Interpolating these masses gives the matching upper bound until \(\delta(a^*)\), and \(a^*\) works thereafter. \(\square\)

**A family requiring several candidates.** Put \(l=q-1\). Take three disjoint directed strings of \(l\) vertices, with starts \(s_i\), ends \(e_i\), indices modulo 3. Add \(o,z,t_0,t_1,t_2\) and precisely the additional arrows
\[
 o\to s_i,\quad e_i\to s_{i+1},t_i,z,\quad t_i\to o,\quad z\to o.
                                                                        \tag{29}
\]
The graph has order \(3q+2\), free rank nine, and girth \(g\). It is strong, prime, nonnormal, and
\[
                   v_q(D)<\beta_D=\frac{3q^2}{3q^2+q-2}\le1.         \tag{30}
\]
No single directed simple cycle certifies.

**Proof.** There are \(3q+10\) edges and all vertices communicate through \(o\). The degrees at \(z\) differ. A proper module must have an outside predecessor by strength, so a nonsingleton one is contained in a branching row. Distinct starts have private successors outside the set of starts, using \(t_i\) for a one-vertex string. In \(\{s_{i+1},t_i,z\}\), the outside point \(o\) distinguishes the start, and \(e_{i+1}\) distinguishes the two remaining points.

Avoiding \(o\) there is just the three-string circuit of length \(3l\). Through \(o\) there are three choices of initial string, \(k=1,2,3\) successive strings and two ways to leave, of length \(kl+2\). This lists 19 circuits and proves the girth claim. The long circuit avoiding \(o\) and the \(k=3\) circuits overload \(z\), since \(3q>3l+2\). With \(k=1\) the next start receives from \(o,e_i\), giving numerator \(2q>l+2\). With \(k=2\) the second start receives both contributions and its own unit, giving \(2q+1>2l+2\).

Average any circulation over rotation of the strings. Convexity cannot increase the maximum load. Write \(a\) for the marginal at \(o\), \(b\) for that at each string point, constant along the strings by conservation. The total at the three \(t_i\) and \(z\) is \(a\). Thus \(2a+3lb=1\). The \(z\) and start columns require at least \(\max(3qb,(q+1)b+qa)\). The first term decreases in \(a\), the second is nondecreasing since \(3q(q-1)-2(q+1)=(3q+1)(q-2)\). At their intersection, with \(K=3q^2+q-2\), take
\[
        a=(2q-1)/K,\qquad b=q/K,\qquad p_{t_i}=a/3,\quad p_z=0.     \tag{31}
\]
Use flow \(a/3\) around each one-string private circuit and \(b-a/3\) around the circuit avoiding \(o\). All flows are positive on these four circuits. The other column loads are \((q+1)a,\ a/3+qb,\ (q+1)b\), all strictly below \(3qb\) by substitution. This proves the optimum. A maximizing game input attaining it would be supported on \(z\) and the starts. Each \(t_i\) row would score zero, contradicting the positive optimum. The uniform law itself fails at \(o\) because its indegree is four. \(\square\)

## 7. Train-track frequencies and saturated turns

Use a primitive incidence matrix \(P\) with binary support \(A(D)\) and positive words \(W_i\) as in Theorem 2, where \(D\) is \(q\)-free. Regard (7) now as an oriented graph \(T\) on the letters by joining \(u\to v\) for each pair. It is an auxiliary graph and may have loops. Put \(B=M-J\), write \(b_j\) for its columns, and normalize the positive left Perron vector \(p\) to sum one. Define
\[
 \mathcal N_T=\{z:\ \sum_{i\in C}z_i=0\text{ on every simple cycle of }T\},
 \qquad
 R_k=\max_{j,C}\frac{\sum_{i\in C}(P^k M)_{ij}}
                         {\sum_{i\in C}(P^k\mathbf1)_i}.              \tag{32}
\]
These are directed candidate ratios on the graph of turns. If a numerator has zeros, add the denominator to that numerator and subtract one from the ratio. This realizes the same test with strictly positive lengths. Equivalently test whether the costs \((P^k b_j)_i\) on arrows out of \(i\) have any positive circuit.

### Theorem 8. Finite turn certificates and a boundary obstruction

For every \(k\ge0\),
\[
 v_q(D)\le\|M^\top p\|_\infty\le R_{k+1}\le R_k,\qquad
 \lim_{k\to\infty} R_k=\|M^\top p\|_\infty.                          \tag{33}
\]
A finite \(k\) with \(R_k\le1\) exists if and only if
\[
   M^\top p\le\mathbf1,\qquad
   P^n b_j\in\mathcal N_T\quad\text{for every }j
                  \text{ with }(M^\top p)_j=1.                      \tag{34}
\]
Here \(n=|D|\). The exponent \(n\) tests the saturated columns only. Any finite certificate forces **at least \(q\) strictly slack columns** in \(M^\top p\le\mathbf1\), and hence \(v_q(D)<1\), even for singular \(P\). In particular on the expanding \(L_d\) the canonical binary turn bounds decrease to one without ever reaching it.

Conversely for primitive support, \(v_q(D)<1\) if and only if there is a choice of positive integer multiplicities on exactly that support and a finite \(k\) with \(R_k<1\). Thus strict feasibility admits a finite word witness, although requiring binary multiplicities fixes its limiting law.

**Proof.** Primitivity on a loopless graph of order at least two implies expansion, since a single-successor strong graph is a cycle. Every letter occurs in every sufficiently high iterate. The same holds for every pair in (7), by putting the iterate producing the pair inside a higher one. One can find any two letters in either order using two consecutive long substituted blocks. Thus \(T\) is strong. In fact \(p\) is the marginal of a circulation positive on **every** arrow of \(T\). To see this, count adjacent pairs in an iterated word and divide by the word length. The two endpoint errors tend to zero and (9) gives letter frequencies \(p\). For each prescribed pair fix a common block depth at which every image contains the pair. Splitting later iterates into such blocks gives frequency at least the reciprocal of their maximum length. A convergent subsequence of pair counts proves the assertion.

The image of any cyclic \(T\)-word is again a cyclic \(T\)-word by (7), even if the original word never occurs as a whole. Therefore testing at level \(k+1\) is testing at level \(k\) on substituted cycles, which split into simple ones with positive denominator weights. This proves monotonicity. Formula (9) gives the limit uniformly over the finite list in (32). Equation (1) gives the left inequality.

At a saturated column \(j\) one has \(p^\top P^k b_j=0\). If every circuit sum is nonpositive, every one is zero, since a full-support circulation with marginal \(p\) can be decomposed beginning with any chosen cycle. Conversely zero sums suffice. The space \(\mathcal N_T\) is \(P\)-invariant by the same cyclic substitution argument. On the quotient the kernels of powers of the induced map stabilize by dimension \(n\), since equality at two successive powers persists. Hence eventual zero in the quotient is exactly the test in (34). All strictly slack columns pass at every sufficiently large depth by (9). This proves (34).

**How much rank the turns retain.** Write \(\pi:\mathbb R^n\to\mathbb R^n/\mathcal N_T\) for the projection and \(Q\) for the induced action of \(P\). We claim
\[
           \operatorname{rank}Q^k\ \ge\ \deg\det(I-zQ)\ \ge\ g
                          \qquad(k\ge0).                             \tag{35}
\]
The first bound follows by restricting to the stabilized image of \(Q\). There \(Q\) is invertible and the remaining quotient is nilpotent, so the degree equals the dimension of the stabilized image.

To prove the second bound identify any two heads of arrows with a common tail in \(T\), taking the equivalence generated by these pairs. Write \(\mathcal C\) for the classes. The elements of \(\mathcal N_T\) are precisely
\[
              z_i=f(v)-f(i)\quad(i\to v\text{ in }T),\qquad
                    f\in\mathbb R^{\mathcal C}.                      \tag{35a}
\]
Indeed, integrate the cost \(z_i\) on arrows out of \(i\) along paths from a root. Vanishing on closed walks and a common return path give independence of the path. The resulting potential is constant on common heads. Conversely such a potential gives well-defined costs and telescopes. Its only ambiguity is an additive constant by strength.

The first-letter map \(F\) descends to a function on \(\mathcal C\), since heads of \(i\) go to heads of \(L(i)\) by (7). Denote its pullback on class functions by \(U\). Summing (35a) along \(W_i\), with the final step to \(F(v)\), gives \((Pz)_i=f(F(v))-f(F(i))\). Thus \(P\) on \(\mathcal N_T\) acts exactly as \(U\) modulo constants. Each component of a finite function consists of a cycle with trees feeding into it. Ordering the transient points by distance to their cycles leaves a nilpotent transient block. If the cycle lengths are \(l_1,\ldots,l_s\), we obtain
\[
 \det(I-zQ)=\frac{(1-z)\det(I-zP)}{\prod_{\nu=1}^s(1-z^{l_\nu})},
 \qquad \prod_{\nu=1}^s(1-z^{l_\nu})^{-1}=\sum_{j\ge0}a_j z^j,
 \quad a_0=1,\ a_j\ge0.                                            \tag{35b}
\]
Every nonconstant permutation term in \(\det(I-zP)\) uses a directed circuit, whence that polynomial is \(1\bmod z^{q+1}\). If \(m=\deg\det(I-zQ)\le q\), its coefficients through degree \(m\) give the entire polynomial as
\[
                (1-z)\sum_{j=0}^{m-1}a_jz^j+a_mz^m.                 \tag{35c}
\]
It is positive at every \(0<z<1\). But the Perron vector \(u>0\) survives projection since it has positive cycle sums. Hence \(Q\) has eigenvalue \(\rho(P)>1\), contradicting (35c) at its reciprocal. This proves (35). In particular (35a) gives \(\dim\mathcal N_T=|\mathcal C|-1\), so the number of classes of heads is at most \(n-q\).

Now suppose \(R_k\le1\) and let \(r\) be the number of strict columns of \(M^\top p\le\mathbf1\). At every saturated column the vector \(\pi P^k M_{\bullet j}\) equals the **same** vector \(\pi P^k\mathbf1\), by the full-support argument above. Thus \(\pi P^kM\) has rank at most \(1+r\). Since \(M\) is invertible and \(\pi\) is onto, that rank equals \(\operatorname{rank}Q^k\). This proves \(r\ge g-1=q\). Since \(p>0\), game equality would force every column to bind, a contradiction. On \(L_d,\ d>1\), all sufficiently long step-sum intervals contain all residues, proving primitivity. Uniformity gives the claimed limit, and game equality excludes every finite certificate.

Finally, strict feasibility gives a strictly positive rational law \(r\) with \(M^\top r<\mathbf1\) by a small perturbation and approximation. For a common integer multiplier \(a\) clearing denominators set
\[
                  P_{ij}=[i\to j]\,\frac{a r_j}{|I(j)|r_i}.          \tag{36}
\]
Then \(r^\top P=a r^\top\). This preserves the primitive support, so (33) gives a finite strict certificate for any ordering. The converse follows directly from (33). This encoding starts from a strict dual law. The next family requires no such input. \(\square\)

**An unweighted train track on strong primes.** On the directed rim of length \(n=3q\) add \(n-3\to0,\ n-2\to0\). Its girth is \(n-2\), and its two consecutive return lengths \(n-2,n-1\) imply primitivity. Indeed all large integers are nonnegative sums of these two lengths, by taking a suitable residue modulo the smaller, and one can pad paths through 0. Only the two extra branching rows can contain a proper nonsingleton module by strong connectivity. Their two-point sets \(\{0,n-2\},\{0,n-1\}\) are distinguished by 1. The graph is nonnormal at 0 and the uniform load \((1+3q)/(3q)\) there fails.

For \(P=A\) the left Perron law is proportional to \(\lambda^{-i}\) by the unique entrances at \(i>0\), with
\[
    \lambda^{3q}=1+\lambda+\lambda^2,\qquad
    \|M^\top p\|_\infty
       =\frac{1+q\lambda}{\sum_{i=0}^{3q-1}\lambda^{-i}}<1.           \tag{37}
\]
The scalar equation has a unique root above one by division by \(\lambda^2\). At \(4/3\) even the sixth power exceeds the right side, so \(1<\lambda<4/3\). Summing the geometric progression, strictness is equivalent to
\(q(\lambda^3-1)<\lambda^{3q-1}-1=\lambda+1/\lambda\).
In fact
\[
 \lambda^{3q-1}=1+\lambda+1/\lambda<37/12
      < 4/\sqrt[3]{2}\le(1+2/q)^{q-1/3}.                            \tag{38}
\]
The middle inequality follows by cubing, and the last from the first three binomial terms \(1+2+2(q-1)/q\ge4\) and \(1+2/q\le2\). Hence \(q(\lambda^3-1)<2\), proving (37). The binary test certifies strict slack at finite depth for every ordering.

More generally, with binary \(P\) and strong support, the direct frequency test is \((1+q\rho)\max_i p_i\le1\). If it passes, equality of the game occurs precisely when \(p\) is uniform, \(n=1+q\rho\) and \(M^{-1}\mathbf1>0\). Necessity follows from full binding and \(M^\top p=(1+q\rho)p\). Conversely these conditions give a column law of sum one by pairing with \(p\). This rigidity statement does not require primitivity.

## 8. What the invariants cannot distinguish

### Theorem 9. Simultaneous blindness and a first-iterate distinction

For every cutoff there exist strong prime \(D_+,D_-\in\mathrm{QFree}(q)\) with the same order \(3g\), free graph rank \(6g+1\), adjacency characteristic polynomial, Bowen–Lanford polynomial \(\det(I-zA)\), and binary train-track stretch 3. Their binary word maps are immersions with identical complete bipartite local Whitehead graphs. Reversal identifies their underlying marked metric graphs and directed cycle spectra for **every** pair of transferred edge-length assignments. Their automorphisms (11) have equal forward and reverse Perron-metric displacements at every common delay \(h\ge g\). Nevertheless
\[
                         v_q(D_+)=1,\qquad v_q(D_-)=q/g.             \tag{39}
\]

**Construction.** Use \(g\) cyclic cells, each with center 0 and leaves 1, 2. From each cell to the next take all nine arrows except the two like-leaf arrows \(1\to1',2\to2'\). Inside each cell direct the two spokes towards 0 for \(+\) and away from 0 for \(-\). For words, digits \(0,1,2\) designate the current cell and \(3,4,5\) the next cell in the same order. Read the following lists in each cell.
\[
\begin{array}{c|ccc}
 &0&1&2\\ \hline
 +&534&305&430\\
 -&53421&35&43
\end{array}                                                         \tag{40}
\]

**Support, rank and games.** Every closed walk uses a positive multiple of \(g\) joins, and the center lap attains \(g\). Centers link all vertices, and there are \(9g\) edges. Two distinct vertices of a common cell have distinct join rows, forcing a module containing them to meet a second cell. Given two occupied cells \(i,j\), order them so \(i\ne j+1\), possible since \(g\ge3\). A point in \(j\) sees the next center, a point in \(i\) does not. This forces that center. Continuing with the two most recent occupied cells forces centers everywhere. Now each center sends to both next leaves, missed by the preceding center, forcing all leaves. This proves primality on both sides.

Let \(w\) be uniform on centers. On \(+\) it gives center score one and leaf score \(2q/g\). As a dual it gives center load one and leaf load \(q/g\). On \(-\) its leaf score is \(q/g\) and center score one. Uniform dual mass on leaves gives center load \(q/g\) and leaf load \((1+q)/(2g)\). This proves (39). The plus graph has outdegree three everywhere and indegree five at each center. On the minus graph every indegree is three and each center has outdegree five. Thus neither is normal.

**Spectra and turns.** The bijection \(R(i,a)=(-i,-a\bmod3)\) reverses every edge from the first graph to the second. It conjugates one adjacency to the transpose of the other. For the explicit polynomial take \(u^g=1\) and vectors with cell dependence \(u^i\). On the antisymmetric leaf line the plus operator acts by \(-u\), on \((a,b,b)\) it acts by \(\left(\begin{smallmatrix}u&2u\\1+u&u\end{smallmatrix}\right)\). The independent Fourier columns therefore give
\[
 \chi(t)=\prod_{u^g=1}(t+u)(t^2-2ut-2u-u^2),\qquad
                 \det(I-zA)=z^{3g}\chi(1/z).                        \tag{41}
\]
The plus row sums are three, giving the common Perron root and by (12)–(13) the common displacement pair.

Both \(F\) and \(L\) are permutations. The first letter moves one cell and subtracts 1 from the digit modulo 3. The last adds 1 and advances a cell except at digit 2 on \(+\), digit 0 on \(-\). Thus \(F^3,L^3\) move by three and two cells respectively. Under \(R\) each permutation becomes the inverse of its mate. There are no illegal turns. In (7) the sum of the two digits modulo 3 is invariant, and (40) supplies all three sums in every translated list of seeds. One application of \((L,F)\) advances the first digit and decreases the second, covering all digit pairs of a fixed sum in three steps. Three applications increase the relative cell offset by one. Simultaneous translation is free to choose, hence both graphs of turns are \(K_{3g,3g}\). These are proper injective endomorphisms by the immersion argument in Theorem 3.

The distinction can be made before closing under the derivative. In each cell the plus lists yield six adjacent occurrences with the pair \(30\) twice, giving five distinct pairs per translated cell. The minus lists give six distinct pairs, with no coincidence across translates. Equivalently a single bit records whether two first-iterate occurrences coincide. This is minimal in the sense that the common unrefined data cannot separate the two and a binary refinement can. It does not assert a universal minimal sufficient statistic for the game.

**Metric comparison.** Transport a length by \(R\), reversing the direction of the edge. Give the underlying graphs corresponding markings by this isometry. All unoriented reduced words, including circle, figure-eight and barbell candidates, have corresponding lengths for every profile. Directed closed walks correspond by reversing the traversal order as well. Thus all ratios, and consequently the diameters of any corresponding families of profiles, agree. No finite diameter of the whole of \(CV_r\) is being assumed.

Here is a nonconstant calculation. Take \(X=1\) per edge, \(Y=2\) on spokes and \(5/7\) on joins, both of volume \(9g\). For the directed systole floor scale both by \(7/5\), and for ordinary \(CV\) normalize by the volume. On the plus graph a common directed section is obtained by giving spokes weight one, center-to-center joins weight two, center-to-leaf joins \(3/2\), and every join from a leaf \(1/2\). Incoming and outgoing weights agree and the total join weight per cell is seven. Transfer it by reversal. The exact ratios are
\[
\begin{array}{c|cc|c}
 &X\to Y&Y\to X& d(X,Y)/d(Y,X)\\ \hline
 \text{directed lengths}&19/14&7/5&\log(19/14)/\log(7/5)\\
 \text{ordinary marked graphs}&11/7&7/5&\log(11/7)/\log(7/5)
\end{array}                                                         \tag{42}
\]
The first two numerical columns are stretches. A directed circuit uses at most one spoke between joins. A lap \(1,0,1',0',\ldots\) attains equality on \(+\). The center lap gives the reverse maximum. Unoriented reduced circuits use at most two spokes between joins, since the internal tree has diameter two. The lap through \(1,0,2\) in each cell, joining 2 to the next 1, is embedded and gives \(11/7\). For an upper map slide each leaf \(3/7\) towards its center in \(Y\), fix the centers and map joins via their original endpoints. Spokes now map to length \(11/7\) and joins to length at most \(5/7+6/7\). This map is homotopic to the marking change by sliding back. The reverse linear identity suffices.

One can see the ordinary geodesic explicitly. Put \(L=11/7,\ s=3/7,\ b=5/7\) and let \(h_e\) count leaf endpoints of a join. First interpolate linearly from \(X\) to spokes \(L\) and joins \(b+h_e s\). Then at time \(0\le t\le s\) take spokes \(L+t\), joins \(b+h_e(s-t)\). This folds the incident join germs together at each leaf, extending its spoke. The quotient maps in the second stage send old leaves to interior points on the longer spokes, tracing the extra shared ends on joins, so their raw Lipschitz constants are at most one. The embedded three-point lap has constant raw length in this stage. In the first stage each of its edges grows at the maximum ratio on every subinterval. It therefore witnesses equality for all ordered pairs of times, including pairs across stages by composition. After volume normalization the log of its length relative to its start is geodesic time. The reverse straight interpolation is sharp on the center lap. These folds concern ordinary markings, where incident join germs may have opposite directed signs. \(\square\)

## 9. Open questions and exact verification

### Questions left by the proofs

1. **A common circulation.** Must every nontrivial strong \(q\)-free graph satisfy \(H_D(0)\le1\)? Equivalently, for each column law must some directed simple cycle have mean score at most one? The distinction between one fixed cycle and a cycle chosen after the input is essential in (29). A positive answer would imply unrestricted weighted CH by using a sink component and extending its dual by zero. A singleton sink already supplies its own certificate. A negative answer could already occur with \(H_D(1)<1\).
2. **Compression at a prime obstruction.** On a strong prime graph where every pair is separated by a directed path of length at most \(q\) in some direction, find structural conditions ensuring a nontrivial fold with \(U\le1\) in (22). Every such fold has a short return. Can lifts of short return words bound the simultaneous incoming counts more sharply than separate letter caps?
3. **Rank and depth.** Can the lower bound \(q+1\) in (35) be attained by a primitive support, and can a finite turn certificate have exactly \(q\) strictly slack columns? Determine which cycle structures on the classes in (35b) are possible. For strict slack, bound the first successful depth using the support and the orderings of the words. The finite depths below do not give a general rate.
4. **Markings and free factors.** Determine the periodic free factors of (11) from the base word map. The arithmetic test of Theorem 4 deals with the companion family. It leaves the full delayed substitution family unclassified. On the original rose, which tight interval supports admit positive automorphisms after allowing multiplicities? Binary interval words of degree greater than one are excluded by the determinant.

### Finite verification

The proofs above apply to all integers \(q\ge2\). The [standalone program](verify_astra_datg53.py) checks finite instances with integers, fractions, polynomial identities and rational brackets. In particular, it compares stretches before taking logarithms. It neither decides full irreducibility by testing finitely many powers nor supplies the universal proofs.

| Results | Exact checks at each cutoff from 2 through 7 |
|---|---|
| Theorem 1 | Elementary fold histories in both orders, the two-distance prediction at each identification, ranks, letter completeness, cyclic congruences, signed return words and pullbacks. Three step bounds and three pairs of orders per bound. A missing transition is tested with a strictly improving rational dual. |
| Theorems 2–3 | Step powers, determinants, Whitehead closure, two substitution parenthesizations, anchored immersions, block lengths, heterogeneous characteristic polynomials at more points than their degree, Perron brackets and signed inverses. For delayed examples of matrix order at most 50 the characteristic polynomial is also expanded directly. |
| Theorems 4–5 | Three companion parameters per cutoff, both gcd outcomes, all possible root-count balances in (18), cancellation, illegal directions, partial terminal folds, candidate extrema, common-prefix folds, gradient invariance and the independent-cell cut construction. |
| Theorem 6 | Both prime extensions, all pair distances, the actual folded fibers and cap matrices, matching laws on the tight graph and the explicit strict perturbation on the other. |
| Theorem 7 | Direct subset maximization of Hall deficiency against the composition rule, the witnesses for (28a) at three cell sizes, and enumeration of all 19 cycles in (29). The upper mixture is paired with an independent lower law on the starts and \(z\), checked on every cycle. |
| Theorem 8 | The degree from (35b) against the rank computed by integrating path costs, on \(L_2,L_3\), the independent doubling of \(L_2\) with singular incidence, and the rim of (37). Exact brackets for (37), integer propagation of column defects, positive-cycle tests, the multiplicity identity (36), and failure through depth \(2q+2\) of the binary test on \(L_2\). |
| Theorem 9 | Closure of every vertex pair under outside distinguishers, reversal, spectra by integer traces and the independent product (41), all turns, the first-iterate collision bit, primal and dual laws, delayed lengths, the common circulation and extremal laps and maps of (42). |

For the fan in (37), order each successor list by increasing vertex number. Starting at depth zero, the following are the first successful depths. The second test asks for every entry of \(P^k(M-J)\) to be nonpositive. In these instances it first passes at the same time as strict entrywise negativity.

| \(q\) | All turn cycles | All individual rows |
|---:|---:|---:|
| 2 | 20 | 25 |
| 3 | 71 | 72 |
| 4 | 153 | 154 |
| 5 | 293 | 294 |
| 6 | 492 | 509 |
| 7 | 798 | 799 |

The cycle test uses maximum path costs from a zero source. Without a positive cycle every optimum uses at most \(n-1\) edges, while stabilization of the costs supplies the potentials in (19). The table gives finite separations of the tests. No extrapolation is needed in Theorem 8.

From the repository root the verification command is

```bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg53_stallings_foldings_train_tracks_outer_space_allq/verify_astra_datg53.py
```

The measured run passed all six cutoffs with exit status 0, zero warnings, 3.57 seconds elapsed and 25,500 KiB maximum resident memory. The directory contained zero `__pycache__` entries and zero `.pyc` files after the run.

The inequalities proved here are conditional or concern the displayed families. The separation in (39) distinguishes equality from strict slack. **Unrestricted weighted all-\(q\) Caccetta–Häggkvist and the equivalent universal \(\mathrm{LiteralAllQCH}\ q\) assertion remain open.**

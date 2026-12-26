# Two shared coordinates and a linear degree window for Caccetta–Häggkvist

**Directed Algebraic & Analytic Graph Theory · Pillar 107 · All-\(q\) closure strike 19**

## Abstract

Let \(q\ge2\) be an integer. In every nonempty digraph without a cycle of length at most \(q\), minimum outdegree at least \(d\ge1\) implies \(n\ge qd+1\) in the union of the following ranges, with **no indegree condition**.
\[
 \boxed{\quad q\ge 2d-7
 \quad\text{or}\quad 162q\ge277d-280
 \quad\text{or}\quad q\ge180,\ d\le q+3 .\quad}                    \tag{1}
\]
A separate comparison in the older quadratic normalization covers \(h=2d-q\ge5,\ 17h^2<81d\). The proof of the large-cutoff range first gives growth by \(jd\) distinct positive endpoints through half the cutoff for \(d\le q\). A pointwise obstruction occurs already at \(d=q+1\). Counting the roots that can incur losses at a given strongly connected set gives the three additional degrees. The main new operation is to sample vertices in one of the last two layers of a ball, retain short paths to repair the sample, and pay for lost exits by copies of surviving vertices.

For the exponential compression game we classify the graphs admitting a deficient rooted cover at order \(2q+2\) by three generators. The third uses a signed permutation test. We give a matrix bound for several shared coordinates, prove an excess-load criterion at arbitrary order, and exhibit an exact obstruction to a stronger trace bound. On the prime family \(J_q\) the entire exterior reduces to two scalar comparisons on a single Hermitian block. Any central block containing both shared sites and rim label 1, decoupled from the remaining sites, must contain a strict majority of the rim in a breach. We also give a coupling-rank obstruction and exact placement calculations. **The unrestricted \(J_q\) test for \(q>2\) remains open here.** The final section gives two constructive weighted tests with equality characterizations and opposite strict separations.

## Conventions and dependencies

Use finite nonempty simple loopless digraphs. Write \(g=q+1\). A graph is *free* or \(q\)-free when it has no positive closed directed walk of length at most \(q\). A shortest closed subwalk is a cycle, so this is equivalent to girth at least \(g\). A row is the open outneighborhood \(O_i\), and \(I_j\) is the set of predecessors of \(j\). Write \(A_{ij}=[i\to j]\), \(C_i=V\setminus\{i\}\), \(n=|V|\). Use \(+\) for disjoint union of sites or orthogonal sum of their coordinate spaces, and identify a single site with its singleton when convenient. A module is a set on which each outside vertex has constant adjacency in each direction separately. Prime means that every nonempty proper module is a singleton.

An open cover assigns \(x_j\ge0\) with \(x(O_i)\ge1\) at every row, where \(x(S)=\sum_{j\in S}x_j\). It is deficient at a root if \(x(V)<g\) and \(x_h=1\) for some \(h\). For one coordinate per vertex over \(\mathbb F=\mathbb R,\mathbb C\), write \(Z_B(S)=\operatorname{tr}\exp(B[S])\) for a principal compression of a self-adjoint matrix, using zero on the empty set. On a sinkless graph
\[
 \exp\Gamma_1^{\mathbb F}
   =\inf_{B=B^*}\max_i\frac{Z_B(C_i)}{Z_B(O_i)},\qquad
 Q_1^{\mathbb F}\ \Longleftrightarrow\ \Gamma_1^{\mathbb F}\ge\log q.
\]
Thus a breach means **all** inequalities \(qZ_B(O_i)>Z_B(C_i)\) hold at the same finite matrix. A sink settles the undivided assertion. For the probability simplex \(\Delta\) the weighted assertion is
\[
 W\ \Longleftrightarrow\ \forall w\in\Delta,\quad
       \min_i(w_i+q w(O_i))\le1 .
\]
Complex \(Q_1\) implies real \(Q_1\), which implies \(W\) by diagonal logarithms and continuity. Uniform \(w\) gives the order assertion. Sections B and B′ prove that order assertion directly and do not depend on A or C.

The references P69, P97, P100 and P103 denote the local reports [on coherent compression](../astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/report.md), [on the preceding order](../astra_datg97_single_coord_q1_and_operator_supermod_closure_strike10_allq/report.md), [on cumulative deficits](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md) and [on small-degree growth and weighted tests](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md). The [earlier strip overview](../../../checkpoints/shen_extension/README.md) and [mixed-clone handoff](../../../checkpoints/shen_extension/MixedClone_GlobalCount_Handoff_20261118.md) already include \(h\le5\), \(h=6\) for \(d\ge12\), \(h=7\) for \(d\ge59\) and \(h=8\) for \(d\ge8192\). Comparisons with P100 (P1) below are to its stated uniform and variable windows. We make no external priority claim.

## A. An exact generation theorem at order \(2g\)

Write \(g=q+1\). We use [P97, Theorem 2.1](../astra_datg97_single_coord_q1_and_operator_supermod_closure_strike10_allq/report.md) at the previous order. Denote its exceptional graph by \(D_g\). It consists of the rim \(U=C_g\), the path \(y_1,\ldots,y_q\), all arcs \(U\to y_1\), and all arcs \(y_q\to U\). It is saturated. In fact every missing nonloop arc has a return of length at most \(g-2\), by using the rim cycle or traversing exterior positions. Thus a free graph containing a copy of \(D_g\) contains it induced.

### A.1. The list

**Theorem A.1 (classification by generators).** The free graphs of order \(2g\) with a rooted open cover of cost below \(g\) are exactly the following graphs, up to relabeling. A root is required to have price one. The third class has a finite combinatorial parameterization for each \(g\). It can have repeated presentations. Its tests use paths, cycles and signed counts of permutations, with no unknown price variables.

1. Add a point \(z\) to \(D_g\), retaining freeness, with \(O_z\) containing at least one complete row of \(D_g\).
2. Use the same exterior path and joins with rim \(C_{g+1}\).
3. Use the following construction for \(3\le k\le g-1\). Take \(m=g+k-1\) points numbered \(1,\ldots,m\), with a Hamiltonian path in that order. Pick sets \(A,B\) of at least two points apiece, with \(1\in A, m\in B\). Form a strongly connected graph \(E\) on the points as a union of directed \(g\)-cycles and directed paths of length \(k-2\) from \(A\) to \(B\). Require girth at least \(g\), distance \(d_E(A,B)=k-2\), and
   \[
       d_E(A,v),\ d_E(v,B)\le k-2\qquad(v\in E).
   \]
   Require the union to include the stated Hamiltonian path. In particular a backward arc \(i\to j\) needs \(i-j\ge g-1\). Make the square zero-one array
   \[
           R=\begin{pmatrix}0&\mathbf1_A^\top\\ \mathbf1_B&A_E\end{pmatrix}
   \]
   with first index \(*\) and row-to-column adjacency \(A_E\). Let \(D=\det R\ne0\) and let \(c_j\) be the signed count of permutations after replacing column \(j\) by ones, multiplied by \(\operatorname{sgn}D\). Define \(b_i\) similarly by row replacement. Use these finite integer tests
   \[
      0<c_j,b_i\le |D|,\qquad \sum_j c_j<k|D|,\qquad
      c_*,b_*<|D|.                                                   \tag{A1}
   \]
   Insert a disjoint path from \(p\) to \(h\) of length \(u=g-k\), with \(u+1\) new points. Add exactly the joins \(B\to p\) and \(h\to A\). Finally allow arbitrary additions at **singleton rows** of this graph preserving freeness.

The last class is a path and cycle construction with a determinant filter. It does not give a bounded list of isomorphism types or a proof of the entropy assertion on every output. Both the orientation and the terminal row additions matter.

### A.2. Proof of the classification

First, in class 1 use price zero at \(z\), \(1/g\) on the rim, \(1-1/g\) at \(y_1\), and one elsewhere. In class 2 use the same formula with denominator \(g+1\). In class 3 any cycle using the path has length at least \(u+2+k-2=g\). By column expansion or Cramer's rule \(Rc=|D|\mathbf1\). Use \(c_*/|D|\) at \(p\), \(c_v/|D|\) on \(E\), and one at each of the other \(u\) points on the path. Every row is covered, and the total is less than \(u+k=g\).

**An induced copy.** Conversely, cap prices at one. If \(D_g\) is present, the extra row must contain a row of \(D_g\). Otherwise, apart from an empty row, one possibility is \(O_z=\{y_1\}\). Then \(x_{y_1}=1\), only \(y_q\) among exterior vertices can hit \(z\), and \(x(U)+x_z\ge1\), giving total at least \(g\). The other possibility is \(O_z=S\) for a nonempty proper subset of the rim. Only \(y_{q-1},y_q\) among exterior points can hit \(z\), by returning from \(S\). Hence
\[
 x_z+\sum_{j=2}^q x_{y_j}\ge q-1,\qquad x(U\setminus S)+x_{y_1}<1,
\]
where the latter bound uses \(x(S)\ge1\). Each missing rim point \(t\) therefore requires \(t-1\to z\). Returning round the rim gives \(S\subseteq\{t,t+1\}\), so \(S=\{t+1\}\) for every missing point. This is impossible since \(g\ge3\).

**Trimming.** Suppose no \(D_g\) occurs. Minimize price in the unit cube with one specified root fixed at one and choose an extreme minimizer. No zero price is possible, since deleting it gives \(D_g\) by P97. Whenever a row hits unit prices keep only one such arc. No point can be unseen in any such trimming. Deleting an unseen point preserves coverage at all remaining rows. If it was the root, raising any remaining price to one still gives cost below \(g\).

Two trimmed tails cannot share a singleton exit. Otherwise merge them, retaining the common exit, redirect incoming arcs, and sum their prices capped at one. A cycle through the merged point lifts via the old tail that was entered. Thus the merger gives \(D_g\) by P97. Its split point is some \(y_j\), \(j<q\), since it has one exit. If \(j>1\), keep a copy entered by \(y_{j-1}\) and delete the other, exhibiting \(D_g\) already. If \(j=1\), either some copy is entered by all rim points, with the same consequence, or two distinct rim rows hit only opposite copies in addition to their distinct rim successors. These rows have disjoint supports and cost at least two together, in addition to the \(q-1\) unit heads \(y_2,\ldots,y_q\). This is impossible.

Every unit head thus has exactly one predecessor and that predecessor has just one exit. The remaining rows and columns are equinumerous. Tight rows restricted to fractional columns must span the whole fractional column space, else a small two-sided perturbation preserves feasibility, contradicting extremality. A tight row meeting a unit has no fractional head by positivity. Hence every remaining row binds, and the trimmed adjacency \(L\) is invertible with \(Lx=\mathbf1\). A fractional column cannot have only one predecessor. Moving its price to another head of that tight row and deleting the emptied point would give a copy of \(D_g\).

In fact \(y=L^{-\top}\mathbf1\) is strictly positive. The isolated unit incidences give one on the corresponding tails. For any other row \(i\) with \(y_i\le0\), move \(x\) in direction \(L^{-1}e_i\) to the first box boundary on the fractional columns. This leaves every unit intact and costs no more. A coordinate reaching one forces a zero elsewhere, since it has at least two predecessors and a different predecessor is still tight with at least two exits. A zero again gives \(D_g\). This proves positivity. Consequently both the rows and the columns are antichains under inclusion, by the equal sums against positive prices and invertibility.

**Two-cycle covers.** A nonzero permutation term supplies a Hamiltonian cycle or two disjoint \(g\)-cycles. In the latter case label the matching permutation \(\sigma\), and put an arrow \(i\to j\) for each nonmatching arc \(i\to\sigma(j)\). All arrows cross the two cycles because an internal chord shortens one. The singleton indices are isolated, and every remaining index sends an arrow. There is at least one remaining index since the cost is below \(g\). A directed cycle of arrows has even length. Switching along it flips the sign of the permutation, so the new permutation must be Hamiltonian. This accounts for the extra cycle-cover possibility at precisely \(2g\).

**Large diameter.** Suppose \(d(v,u)\ge g\) for distinct points of the trimmed graph. Merge \(u,v\), retaining only the exits of \(v\) and redirecting all incoming arcs to the merger. A cycle through it traces either a cycle through \(v\) or a path from \(v\) to \(u\), so the merger is free. The same capped price rule gives \(D_g\). Call the merged point \(z\).

If \(u\to v\) was absent, the two nonempty entrance sets must be incomparable subsets of the predecessors of \(z\). This rules out \(z=y_j\) with \(j\ge2\). For \(z=y_1\), if neither copy receives from the full rim then two distinct rim rows see opposite single copies. This costs at least \(g\) as in the trimming argument, since \(v\to y_2\) forces the first of the exterior unit heads. A full copy violates incomparability. For a rim point \(z\) the only possible incomparable entrances split its two predecessors one apiece. Each would then have only one exit, impossible since both have at least two exits after contraction.

We may thus assume \(u\to v\). If \(z=y_j\), \(j\ge2\), the only possible predecessor of \(u\) is \(y_{j-1}\), which must then hit only \(u\). Hence \(v\) also has just one predecessor, and \(x_u=x_v=1\). The exterior heads replacing \(y_2,\ldots,y_q\) now cost \(q\), besides the rim of cost at least one. If \(z=y_1\), as above a copy receives from the entire rim. A full \(v\) exhibits \(D_g\) upon deletion of \(u\). A full \(u\) cannot hit the rim by orientation, cannot hit \(y_2\) without exhibiting \(D_g\), and cannot hit a later exterior point by girth. Hence \(x_v=1\), again impossible by the rim and the other exterior heads.

Finally suppose \(z\) is on the rim, between \(r\) and \(t\). Both \(r,y_q\) enter \(u\), since a unique predecessor would have only one exit. The entrances of \(v\) include \(u\), and cannot include both \(r,y_q\) by the column antichain. Put \(a=1-x_{y_1}\). All remaining rim points have price \(a\) by the rows of the rim other than \(r\), including the unchanged exits of \(v\). All heads \(y_2,\ldots,y_q\) have price one. Since \(u\) receives from \(r,y_q\), the only possible exits besides \(v\) are \(t,y_1\), by returning along the rim path or the exterior path. Both together cost one, and \(v\) cannot cost one in view of \(x(U\setminus\{z\})+x_u+x_v+x_{y_1}<2\). Thus exactly one of \(r,y_q\) enters \(v\), and \(x_v\in\{a,1-a\}\).

If only \(r\) of the two also enters \(v\), then \(x_u+x_v=a\) and \((g-1)a+x_u=1\). Thus \(x_v<a<1/(g-1)\), impossible. Otherwise \(x_u=a\), \(ga+x_v=1\), so \(x_v=a\) and \(u\) hits \(y_1\) besides \(v\). This is class 2. No extra arcs at its trimmed singleton tails are legal, by returning through the complete joins.

**Diameter \(g-1\).** In the remaining case every arc is on a directed \(g\)-cycle, by the reverse distance bound. Along a Hamiltonian cycle take a maximal path \(p\to\cdots\to h\) of successive singleton exits, of length \(u\ge1\). Each of its heads has that unique entrance. Thus \(p\) has at least two predecessors and \(h\) at least two successors. The only possible chord of the path is \(h\to p\), by the singleton incidences. If \(h\to p\) is present then \(u+1\ge g\). The \(u\) unit prices leave less than one for the row of \(h\), which has no unit head. Hence \(u\le g-2\) and no such chord occurs.

Let \(E\) be the remaining graph and \(A=O_h,B=I_p\). It has minimum indegree and outdegree at least one. For instance an exterior point sending only to \(p\) would force \(p\) to have indegree one. A point receiving only from \(h\) would force \(h\) to have outdegree one. Distinct initial and terminal strongly connected components would need at least \(2g\) points. Thus \(E\) is strong. The Hamiltonian cycle orders its points as in class 3. Put \(k=g-u\). Shortest paths from \(p\) to exterior points and from exterior points to \(h\) give the two distance bounds in the construction. A \(g\)-cycle using a path edge gives \(d_E(A,B)=k-2\) by girth, and every other arc also lies on a \(g\)-cycle, proving the union description.

If \(k=2\), then \(A=B=E\) and \(|E|=g+1\). Every arc of \(E\) must lie on a \(g\)-cycle inside \(E\). Take one such cycle. The extra point has both predecessors and successors on the cycle. It has at least two of each since its internal row and column are incomparable with each corresponding row and column of the cycle. Indeed the exterior incidences at \(p,h\) are identical throughout \(E\), and each cycle point already has an internal entrance and exit. For any predecessor \(i\) its successors must lie in \(\{i+1,i+2\}\) in cycle order, by girth. Two different predecessors restrict that intersection to size at most one. This rules out \(k=2\).

Finally delete the \(u\) singleton rows and their unique columns in \(L\). Up to permutations this leaves \(R\), with \(*\) corresponding to row \(h\) and column \(p\). Its invertibility, the two positive equalizers, their unit bounds and the cost limit give exactly (A1). The upper bounds on the dual entries use the nonempty columns in \(L^\top y=\mathbf1\). Strict bounds at the star follow from the two nonsingleton incidences and positivity. Restoring the discarded arcs is allowed by the final rule. This proves the theorem. \(\square\)

### A.3. Independent finite checks of the generators

The verifier enumerates the incidences to and from the new point in class 1 for \(3\le g\le6\), with three choices per old point. A pair of incidences making a cycle is tested using the shortest old return path. Of 7,216 free choices, 3,520 contain a full old row in the new row and pass the zero-price construction. For the others it checks the incidence obstructions used in the proof.

For the reduced model, fix a matching permutation consisting either of one cycle or two cycles, and require the edge from label zero to its matching head to be an isolated incidence in the row and column array. Every additional arc \(i\to\sigma(j)\) must avoid index zero at both ends. For one cycle the forward displacement to \(j\) is in \(1,\ldots,g\), and for two cycles the indices must be on different cycles. Enumerate subsets in increasing order, stopping an insertion whenever there is already a return of length at most \(g-2\). For equality of the extra tail and extra head index sets, solve the tight system by rational elimination. For an invertible positive deficient solution the code checks both antichains and dual positivity, then checks the longer rim directly or recovers the path, distances, arc conditions and signed counts (A1).

| Girth parameter | Matching | Free | Equal supports | Longer rim | Third generator |
|---:|:---|---:|---:|---:|---:|
| 3 | one | 1,728 | 137 | 1 | 0 |
| 3 | two | 1,728 | 162 | 0 | 0 |
| 4 | one | 178,929 | 1,828 | 2 | 10 |
| 4 | two | 133,650 | 2,490 | 0 | 4 |

These are labeled checks of the two reduced models, with no isomorphism deduplication. The last column shows why merely listing one-point extensions and longer rims would be insufficient.

### A.4. A multi-site compression inequality and its limit

Write \(Z(S)=\operatorname{tr}e^{B[S]}\) for compression to a subspace. For \(X\subseteq L\),
\[
 Z(X)\le\operatorname{tr}(P_Xe^{B[L]}).                         \tag{A2}
\]
Expand an orthonormal eigenbasis of the smaller compression in one of the larger and apply scalar Jensen. In particular strict inclusion increases trace, and pinching by orthogonal blocks can only decrease it.

Let the block be \(U\oplus Y\), both nonzero. Put \(d=Z(U), S=Z(U+Y), t=S-d,\ m=\max(t,S/2)\). For \(Y\subseteq L\subseteq U+Y\) set
\[
 D_L=P_Y e^{B[L]}|_Y,\qquad R=m\left[((1+\log m)I-B)^{-1}\right][Y].
\]
The brackets on the inverse mean compress after inversion. For every positive semidefinite \(W\) on \(Y\), with eigenvalues \(\omega_1\ge\omega_2\ge\cdots\) padded by zeros,
\[
 0\prec D_L\preceq R\preceq m I,\qquad
 \operatorname{tr}(WD_L)\le
 \min\{\operatorname{tr}(WR),\ m\omega_1+(S-m)\omega_2\}.          \tag{A3}
\]

**Proof.** Shift by \(-\log m\), writing \(K=B-(\log m)I\). The exponential trace is at most two, so \(K\prec I\). The inequality \(e^x\le(1-x)^{-1}\) for \(x<1\) and maximization of \(2\operatorname{Re}v^*u-u^*(I-K)u\) first on \(L\), then on the whole space, give the bound by \(R\).

For a unit vector \(v\in Y\), the complement \(v^\perp\) contains \(U\), hence its single loss is at most \(t\). Here is the scalar resolvent step of [P69, Theorem 2](../astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/report.md) at this common scale. Write \(a_i,b_i\) for the decreasing exponential eigenvalues of \(K,K[v^\perp]\), respectively, padding \(b\) by a final zero. Interlacing by the min-max principle gives \(a_i\ge b_i\ge a_{i+1}\). The union \(E\) of the intervals \([b_i,a_i]\) has length at most one. By the cofactor formula,
\[
 \log\langle v,(I-K)^{-1}v\rangle
 =\int_0^2(\mathbf1_E-\mathbf1_{[0,1]})\frac{du}{u(1-\log u)} .
\]
The indicators cancel near zero and the primitive is \(-\log(1-\log u)\). If \(a_1\le1\) the result follows directly. Otherwise let \(x=a_1-1\in(0,1)\). Only \(a_1\) exceeds one. The length missing below one is at least \(x\), because \(1-|E|\ge(b_1-1)_+\) by \(\sum a_i\le2\). The density decreases up to one and is larger at \(1-r\) than at \(1+r\) for \(0<r<1\), since the difference of the two denominators, right minus left, is \(\int_0^r-\log(1-u^2)\,du>0\). Thus the integral is nonpositive. Testing every \(v\) gives the matrix bound. Finally \(\operatorname{tr}D_L\le Z(L)\le S\le2m\). In the eigenbasis of \(W\) fill at most \(m\) per diagonal entry with total at most \(S\), giving the stated bound. This optimization is exact under those two constraints alone. It need not describe all attainable \(D_L\). The coefficient \(m\) in a single direction is sharp by diagonal examples. \(\square\)

**The stronger shared-trace assertion is false.** Even for two shared sites one cannot replace the last bound for \(W=I\) by \(m\) in general. Put \(c=11/10,\ k=1000,\ b=\sqrt{(k^2-1)/2}\) and on sites \(1,2,3,4\) use the four-site construction of [P69 (6.10)](../astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/report.md),
\[
 B_0=(\log c)
 \begin{pmatrix}
 1&b&b&-12b/(k+1)\\ b&0&-1&6\\ b&-1&0&6\\
 -12b/(k+1)&6&6&0
 \end{pmatrix}.
\]
Let \(d=Z(123)\), \(t_0=Z(1234)-d\). The antisymmetric difference on \(2,3\) has eigenvalue one in these units. On its complement in \(123\) the matrix has diagonal \(1,-1\) and off-diagonal \(\sqrt2 b\), with eigenvalues \(\pm k\). The top vector is proportional to \((1,b/(k+1),b/(k+1))\), orthogonal to the coupling to 4. The squared coupling to the remaining mode is \(144k/(k+1)\), so the last two eigenvalues in the full matrix are \(\rho,-k-\rho\) with \(\rho(k+\rho)=144k/(k+1)\). Therefore
\[
 d=c^k+c+c^{-k},\quad
 t_0=c^\rho+c^{-k-\rho}-c^{-k}<1+\frac{144}{10(k+1)}
 <\frac{c^6+c^{-6}}2 .
\]
Here \(0<\rho<144/(k+1)<1\) and convexity bounds \(c^\rho\) by its chord. Adjoin a decoupled fifth site of exponential weight \(d-t_0\), set \(U=123,\ Y=45\), and take \(L=245\). Now \(S=2d,\ m=t=d\), but
\[
              \operatorname{tr}D_L=d-t_0+(c^6+c^{-6})/2>m.       \tag{A4}
\]
The same example works when **only one ordinary site is deleted**. For \(L=2345\) the \(234\) eigenvalues are \(1,8,-9\), and the weight of site 4 on the eigenvalue 8 is \(9/17\), by its zero diagonal and orthogonality to the difference mode. Thus its diagonal exponential is \((9c^8+8c^{-9})/17>t_0\). Adding independent negative-energy sites to \(U\) leaves \(t\) fixed and increases \(m\) by arbitrarily little. This refutes one operator step. It does not refute the entropy game. The extra shared site's large surviving weight matters to the exterior constraints.

### A.5. The two largest excess loads

Recall the deletion packing \(K\) at cutoff \(q\). It consists of a probability \(p\) on tails and a nonnegative array \(\lambda_{hi}\) vanishing if \(h\in O_i\), with column sums \(q p_i\) and \(\sum_{i:j\in O_i}\lambda_{hi}\le p_h\) for every \(h,j\). Applying (A2) in each deletion and summing proves the entropy bound. In particular a graph with no deficient rooted cover passes. Indeed for each \(h\) the open rows avoiding it pack to mass \(q\) on the other coordinates by fractional packing-cover duality, since any cheaper cover extends by price one at \(h\). Normalize these packings to a transition matrix and use a stationary probability for \(p\), multiplying each original packing by \(p_h\). A sink settles the assertion directly. For generator 2 of Theorem A.1 the internal cycle admits \(K\) by uniformly packing singleton outputs, so [P97, Theorem 3.1](../astra_datg97_single_coord_q1_and_operator_supermod_closure_strike10_allq/report.md) applies.

**Theorem A.2.** Take \(g\) nonempty cells cyclically. Mark disjoint pairs of consecutive cells \(U,Y\). Allow internal arcs in \(U\), and let each \(i\in U\) have exits \(O_i^U\) within the cell and \(Y_i\subseteq Y\) in the next cell. At least one designated member of \(Y\) sends only to the next cell. The rows of its other members can be ignored. Every cell outside the pairs sends only to the next cell. Suppose each \(U\) has an internal packing \(K\), and write
\[
 e_{hy}=\left(\sum_{i:y\in Y_i}\lambda_{hi}-p_h\right)_+,
 \qquad e_{h(1)}\ge e_{h(2)}\ge\cdots
\]
for the excesses in descending order at each deletion, padded by zeros. Then complex and real \(Q_1\) hold if, separately in each pair,
\[
                    \sum_h(e_{h(1)}+e_{h(2)})\le q-1.             \tag{A5}
\]
In the families below the ignored rows also preserve freeness.

**Proof.** Pinch into blocks \(U+Y\) and the unpaired cells individually. Tested outputs are preserved, and deletion traces can only go down. Give the paired cells prices \(d,t\) from (A3) and the other cells their own traces. Write these prices as \(z_i\), their sum as \(T\). A strict breach requires \(z_i+qz_{i+1}>T\) at every ordinary or designated position. In fact deletion of a point of \(Y\) leaves at least \(d\) in its pair, and no such next cell is itself a second member of a pair.

In a pair, write \(L_h=(U-h)+Y\). By (A2), for each \(h\),
\[
 \sum_i\lambda_{hi} Z(O_i^U+Y_i)
 \le p_h Z(L_h)+\operatorname{tr}(\operatorname{diag}(e_{hy})D_{L_h}).
\]
The ordinary loads are bounded by \(p_h\), and dropping negative excesses can only enlarge the right side. Sum and apply (A3), (A5). The strict interior rows would give
\[
            T-S < (q-1)m,\qquad T<\max\{d+qt,\ g(d+t)/2\}.         \tag{A6}
\]
Thus after subtracting \(T/g\) at every cell, either its centered price plus \(q\) times the next one is positive or the sum of the two is positive. Every negative price has a distinct positive predecessor of strictly larger magnitude. This contradicts zero total, including the case with no negative prices since the inequalities preclude all zeros. \(\square\)

For a prescribed matrix it suffices that the sum of the exact trace payments in the proof be at most \((q-1)m\). One can also substitute the upper bounds of (A3) separately at each deletion. When each row hits at most one shared site and row masses are \(q p_h\), the total positive excess at \(h\) is at most \((q-1)p_h\). Condition (A5) also allows simultaneous hits on arbitrarily many heavily shared sites.

**Examples of common exits.** Take \(N=qb+1,\ b\ge1\), with internal steps \(1,\ldots,b\) cyclically in \(U\). At deletion \(h\), the \(q\) tails \(h,h+b,\ldots,h+(q-1)b\) tile the other points by their intervals. Use weight \(1/N\) per tile and uniform \(p\). At \(b=1\), let \(Y\) have a site for each subset of at most \(\lfloor g/2\rfloor\) rim points of positive size, with arbitrary multiplicities, entered exactly from that subset. Both top excesses are at most \((\lfloor g/2\rfloor-1)/g\) per deletion, so (A5) holds. Take the other cells singleton and all remaining joins complete. This gives genuinely overlapping choices of the two shared directions, and their number can be unbounded at fixed cutoff. The cell advance proves freeness.

Here is a second family with all the requested exclusions from the older structural classes. Use arbitrary \(b\), the full interval rim, ordinary path \(y_1,\ldots,y_q\), complete joins as for \(D_g\), and add any positive number of sites \(z\) in the cell of \(y_1\). Give each \(z\) the exits \(y_1,y_2\) and as predecessors a nonempty subset of a cyclic interval of \(b\) consecutive tails in \(U\). The designated member is \(y_1\). Tile starts in a single deletion have cyclic gaps \(b\) or \(b+1\), so each \(z\) has zero excess. Only \(y_1\) is overloaded and (A5) is exact. Internal walks in \(U\) advance by at most \(qb<N\) in \(q\) steps, and a cycle leaving \(U\) crosses all positions. The graph is strong and free.

On the old core use a probability with mass \(1/g\) per position, uniform in \(U\), and zero on additions. Every core score for \(I+qA\) is one, while every added row scores \(2q/g>1\). Any full-graph \(K\) gives a passing scalar dual by summing its loads, hence must put zero mass on all added rows. Restricting to the core gives a core packing. There every position mass \(P_i\) satisfies \(P_i+qP_{i-1}\le1\) by the full joins. Summation and cycling force all \(P_i=1/g\). The preceding singleton consumes all load on \(U\) at every exterior deletion, as its total flow is \(q/g\). Rim tails therefore have only rim deletions available. Yet all require \(y_1\), of capacity \(1/g\) at these deletions together, for flow \(q/g\). This excludes \(K\).

Nor can the graph be placed in P97 Theorem 3.1, even as a spanning subgraph. In such a placement every \(g\)-cycle lies in one cell or advances at every step. The cycles through a rim point and the outer path share path edges, so they all make the same choice. The cycles through a rim point, an added site and \(y_2,\ldots,y_q\) must also make that choice, by their common arc from \(y_q\) to that rim point. The stationary choice would put all points in one cell. In the advancing choice \(U\) is internal to one cell, immediately followed by the cell containing \(y_1\) and every added point. This violates the singleton condition. Maximum outdegree exceeds two, and the cycles of lengths \(g\) and \(g+1\) rule out any nontrivial cyclic layering. The one-extra-site, one-predecessor special case overlaps P69 §3. No separation from its full family of designated-row arguments is intended.

### A.6. Elimination of all exterior variables in P97 (7.2)

In \(J_q\) take \(U=C_g\) labeled from zero, \(Y=\{y_1,z\}\), and all forward joins in the cyclic list \(U,Y,y_2,\ldots,y_q\) except \(0\to z\). Thus \(J_q\) is in class 1 of A.1. Use an arbitrary Hermitian \(B\) on \(U+Y\) and put
\[
 \begin{split}
 S&=Z(U+Y),\quad d=Z(U),\quad t=S-d,\\
 a&=S-\max\{Z(U+y_1),Z(U+z)\},\quad \delta=t-a,\\
 L_i&=\{i+1\bmod g,y_1\}\cup(\{z\}\text{ if }i\ne0),\qquad
 E_i=(U-i)+Y,\\
 H_*&=\min_i\{qZ(L_i)-Z(E_i)\}.
 \end{split}                                                       \tag{A7}
\]
In particular \(\delta>0\), and the harder of the two identical-output rows uses \(a\). Pinching to this block and exterior singletons preserves outputs, making the existence test exact. Set
\[
 \rho=(-1/q)^q,\quad C_j=1-\rho+\frac{g}{q}(-1/q)^{q-j},
 \quad D=(q+\rho)(d-t)-C_1\delta,\quad
 R_*=(q-1)t+\delta+\frac{D}{C_q}.                                  \tag{A8}
\]

**Proposition A.3.** For this \(B\) there is a strict breach with some exterior diagonal if and only if
\[
                         D>0,\qquad H_*>R_* .                       \tag{A9}
\]
Thus after elimination the active test has only two strict comparisons and no free scalar weights. The coefficient of the single-loss correction in \(R_*\) is \(1-C_1/C_q\), strictly positive.

**Proof.** Let \(b_j>0\) be the exterior exponential weights for \(2\le j\le q\). Put \(R'=\sum_{j=2}^q b_j,\ T=S+R'\), and for the recurrence set \(b_1=t,\ b_{q+1}=d\). The actual exterior surpluses are
\[
 r_j=qb_{j+1}+b_j-T-\delta[j=1],\qquad
 k=R'-(q-1)t=\delta+\sum r_j.
\]
The correction on the first row is essential. Iterate
\(b_{j+1}-T/g=-(b_j-T/g)/q+(r_j+\delta[j=1])/q\).
Substituting \(T=d+qt+k\) gives
\[
                D=\sum_{j=1}^q C_j r_j .
\]
The largest coefficient is \(C_q\), strictly. All are nonnegative since \(1-\rho-g/q^2\ge1-(q+2)/q^2\ge0\). Positive surpluses therefore require \(D>0,\ R'>R_*\). The rim requires \(R'<H_*\).

Conversely choose positive proportions summing to one, arbitrarily concentrated at \(j=q\), and multiply by \(D\) divided by their \(C_j\)-weighted sum. This produces \(r_j>0\) with \(R'=(q-1)t+\delta+\sum r_j\) arbitrarily close to \(R_*\) from above. Choose it below \(H_*\). Generate \(b_j\) by the recurrence from \(t\). The identity for \(D\) gives the correct last endpoint by reversing the same algebra. Since \(0<r_j+\delta[j=1]\le k<T\) and \(0<t<T\), induction gives \(0<b_j<T\). Summation gives the prescribed \(R'\). Taking logarithms supplies the exterior diagonal. \(\square\)

**Necessary spectral restrictions.** Write \(M_*=R_* /(q-1)\). Under \(D>0\) we have \(d>t,\ M_*>S/2\). Indeed
\[
 \frac{q+\rho}{C_q}>\frac{q-1}{2}
\]
by \(g(1/q+\rho)>0\), and the coefficient of \(\delta\) is positive. By monotonicity every \(Z(L_i)>M_*\) is necessary. More strongly, writing \(u=\exp\lambda_{\min}(B)\), \(v=\exp\lambda_{\max}(B)\), we have
\[
      2v\ge Z(L_0)> M_*+\frac{q}{q-1}u,\qquad
      S\ge Z(L_0)+(q+1)u.
\]
The first strict inequality uses the \(q\) additional sites of \(E_0\) and (A2). Thus \(v/u>(q+1+2q/(q-1))/2\). Also at least one of the following local bounds must fail, and in fact the sum of their left sides must exceed \(g R_*\):
\[
 (q-1)(D_{E_h})_{y_1y_1}+(q-2+[h=1])(D_{E_h})_{zz}\le R_* .       \tag{A10}
\]
Indeed each of the \(q\) outputs avoiding \(h\) hits a different remaining rim point. All contain \(y_1\), and all but the output at tail zero contain \(z\). Sum the Jensen inequalities of A.2. This proves, for example, exclusion whenever the sum of the two largest exponential eigenvalues of \(B\) is at most \(M_*\), by interlacing and the rank-two projection bound. For \(q=2\) the full graph passes \(K\) as in P97 §7.1. At larger cutoffs (A5) does not pay the two excesses here.

**Even the corrected local bound can fail.** Use (A4), calling its old value of \(d\) now \(d_0\). Choose an integer \(q\ge1000d_0\), make the spectator site 5 have weight \(d_0-t_0-1/20\), and let \(y_1=5,\ z=4\). Put site 1 at rim label 1 and sites 2 and 3 at two other rim positions. Add \(q-2\) independent rim sites of total weight \(1/1000\). Then \(d=d_0+1/1000,\ t=d_0-1/20,\ 0<\delta<d_0\). Since \(C_1\le2,\ C_q\ge2\) we have \(D>0\) and
\[
 M_*<d_0-1/20+\frac{d_0+(q+1)51/2000}{q-1}<d_0.
\]
Yet at \(h=1\) the trace on \(Y\) exceeds \(d_0\), by \((9c^8+8c^{-9})/17>1+144/(10(k+1))+1/20\). Thus the individual inequality (A10) fails even when the exterior test is feasible. This is a genuine obstruction to enforcing that estimate at every deletion. It gives no simultaneous breach. Indeed any output into a new independent rim site has trace at most \(d_0-t_0-1/20+1+1/1000\le d_0-49/1000\), since \(t_0\ge1\) by pinching. This is below \(S/2=d_0-49/2000\), contradicting a necessary condition for (A9).

### A.7. An obstruction using the rank and the energy spread on the rim alone

There is a separate exclusion that permits an arbitrarily ill-conditioned shared block, two-way complex interference, and arbitrary coupling size. It applies even if **all** rim outputs include the entire following cell \(Y\), of any size. Take the remaining positions to be singletons, with the usual complete joins around the cycle, and the rim to be \(C_g\). The proof allows deletion of any arcs. We may first fill them back in and pinch as in A.6. Here the ordinary joins use nonempty independent \(Y\) and send every point of \(Y\) to \(y_2\). Write
\[
 B=\begin{pmatrix}A&V\\V^*&L\end{pmatrix},\quad
 a=\lambda_{\min}(A),\quad r=\operatorname{rank} V,\quad
 P=\text{orthogonal projection onto }\operatorname{ran}V,\quad
 \ell_i=P_{ii}.
\]

**Theorem A.4.** A strict breach requires
\[
 \boxed{\qquad
         \sum_{i\in U}\ell_i\exp(A_{ii}-a)>g .
       \qquad}                                                    \tag{A11}
\]
In particular it needs \(r>0\) and
\(\max_i A_{ii}-\lambda_{\min}(A)>\log(g/r)\). For \(J_q\) one can use \(r\le2\). Also no breach is possible with a diagonal rim, irrespective of its spread.

**Proof.** Write \(y=Z(Y)\), \(x_i=\exp A_{ii}\) and
\[
 E=S-d-y,\quad \beta_i=Z(Y+i)-y-x_i,\qquad
 \gamma_h=Z(Y+U-h)-y-\sum_{i\ne h}x_i .
\]
These quantities are nonnegative. Pinching gives \(\gamma_h\ge\beta_i\) for every \(i\ne h\), hence \(\sum_h\gamma_h\ge\sum_i\beta_i\) by averaging. In a breach the exterior scalar total \(R'\) exceeds \((q-1)t\). Indeed the exterior inequalities hold with the first price \(t\) by retaining at least \(d\) in a deletion in \(Y\), and summing gives this strict comparison. Sum the rim inequalities, first enlarging each output to its full pair \(Y+(i+1)\). The \(x_i\) terms cancel and yield
\[
        g(q-1)E < q\sum_i\beta_i-\sum_h\gamma_h
                    \le(q-1)\sum_i\beta_i.                      \tag{A12}
\]
For diagonal \(A\), pinching all but one rim site into separate singletons gives \(E\ge\beta_i\) for each \(i\), impossible.

In general \(E\) cannot increase upon replacing \(A\) by \(aI\). To see this, interpolate from \(aI\) to \(A\), keeping \(V,L\) fixed. In a common eigenbasis of the interpolated rim matrices the derivative of the interaction is
\(\sum_j(\lambda_j(A)-a)((e^{B_s})_{jj}-\exp((A_s)_{jj}))\ge0\)
by scalar Jensen. Here differentiation of the exponential trace follows from the absolutely convergent power series and cyclicity. Denote the interaction after replacement by \(E_0\).

For a single rim site of energy \(b\) and coupling row \(v\) to \(L\), denote its interaction by \(J(b,v)\). For \(b\ge a,\ 0\le s\le1\),
\[
                J(b,sv)\le e^{b-a}s^2 J(a,v).                    \tag{A13}
\]
Diagonalize \(L\) and rotate its eigenvectors so the entries of \(v\) are nonnegative real. Expand the exponential by successive off-diagonal insertions around the diagonal part. Explicitly the term of order \(k\) is the trace integral of
\(e^{t_0D}W e^{t_1D}\cdots W e^{t_kD}\)
over \(t_j\ge0,\ \sum t_j=1\), using \(dt_1\cdots dt_k\), where \(W\) is the off-diagonal part. This follows by expanding all factors, since the simplex integral of \(\prod t_j^{m_j}\) is \(\prod m_j!/(k+\sum m_j)!\) by iterated integration. The order zero term cancels in \(J\), every nonzero closed term has at least two insertions, and all integrands are nonnegative. Changing the energy multiplies each path weight by at most \(e^{b-a}\) and the couplings by at most \(s^2\). This proves (A13).

When \(\ell_i>0\) use the direction \(P e_i/\sqrt{\ell_i}\) in the scalar rim \(aI\). Its coupling is \(V_{i:}/\sqrt{\ell_i}\), and pinching off its orthogonal rim complement gives
\(E_0\ge J(a,V_{i:}/\sqrt{\ell_i})\).
Thus \(\beta_i\le e^{A_{ii}-a}\ell_i E\). A zero \(\ell_i\) gives a zero row and the same bound. Substitution in (A12) forces \(E>0\) and (A11). Finally \(\sum\ell_i=r\). \(\square\)

Consequently a fixed finite interacting block on the rim and shared sites, with arbitrary independent scalar fillers, cannot work along an unbounded sequence of cutoffs even if its shared energies and couplings vary while the spread of the interacting rim stays bounded and the coupling rank stays bounded. To apply the proof, first remove the decoupled rim fillers from the computation of \(E\) and \(\beta_i\), since their contributions cancel identically. Use the least eigenvalue on the remaining rim. The full factor \(g\) in (A12) is unchanged. The same observation removes a common additive shift. This argument leaves a moving, unbounded-spread regime.

### A.8. A strict majority of the rim is necessary on \(J_q\)

A separate count removes the energy restriction for small interacting supports. It uses both the missing join and the price correction in (A8).

**Theorem A.5.** In the pinched central block of any strict breach on \(J_q\), suppose \(R\subseteq U\) contains rim label 1 and \(Y+R\) reduces \(B\), meaning that the entries between it and \(U\setminus R\) vanish. Then
\[
                         |R|>g/2 .                                \tag{A14}
\]
The complementary block can be an arbitrary Hermitian matrix. In particular take the union of the connected components meeting \(Y\) in the graph of nonzero off-diagonal entries of \(B\), and include also the component of rim label 1. Their union contains a strict majority of the rim. A diagonal fill on all but \(b\) rim sites can never breach when \(q\ge2b+1\), even allowing the energies on the \(b\) sites and both shared sites to depend arbitrarily on \(q\).

**Proof.** Use the actual exterior variables in the proof of A.3 and write \(\kappa=R'-(q-1)t=\delta+\sum_j r_j\). Two elementary coefficient bounds are
\[
                 (q-1)C_1\le q+\rho,\qquad C_q\le q+\rho .
\]
Indeed the differences on subtracting the left sides are \(1+(q^2+q-1)\rho\) and \(q-2-1/q+2\rho\), nonnegative at \(q=2\) and positive for \(q\ge3\) by \(|\rho|=q^{-q}\). Thus the recurrence gives
\[
               d-t\le\delta/(q-1)+\sum_j r_j .
\]
Set \(\theta=Z(R)\). The row at zero has output \(\{1,y_1\}\), of trace at most \(Z(R+y_1)\le\theta+\delta\) by block additivity. Its deletion contains its output. Strictness gives \(\theta+\delta>R'/(q-1)=t+\kappa/(q-1)\). Consequently
\[
          \theta+\kappa>t+\kappa/(q-1)+\sum_j r_j\ge d .           \tag{A15}
\]

Put \(k=|R|,\ N=g-k\), and suppose \(N>0\). Set \(x_i=e^{A_{ii}}\) on the complement, \(X=\sum_{i\notin R}x_i\), \(y=Z(Y)\le t\). For each target \(i\notin R\) let \(h=i-1\bmod g\). Its output trace is \(y+x_i\). If \(h\in R\), its deletion retains at least \(y+X\). If \(h\notin R\), it retains at least \(y+X-x_h+\theta\), since the whole block \(Y+R\) remains. Let \(m\) count transitions from \(R\) into its complement, so \(m\le k\). Sum the \(N\) strict rows. Each predecessor is used at most once. Hence
\[
 qX>N\big(X+\kappa+(q-1)(t-y)\big)-X+(N-m)\theta,
 \qquad kX>N\kappa+(N-m)\theta .
\]
Now \(d\ge X+\theta\) by pinching. It follows that
\[
 kd>N\kappa+(g-m)\theta\ge N(\kappa+\theta)>Nd
\]
by (A15). This proves (A14). For the last assertion include site 1 even if it is an independent filler, giving \(k\le b+1\). \(\square\)

The proof is insensitive to a common spectral shift. It applies to a matrix on the original graph after pinching, so couplings to exterior singletons in the original matrix need no separate hypothesis. It gives no bound on the sizes of the nonzero couplings within a large connected component.

### A.9. Exact placement checks for every cutoff

A block may also occupy exterior sites. Use the unsplit dual of P97, with weights \(1,g,0\) on each rim point, each original exterior point and \(z\) respectively, all divided by \(g^2\). This is a dual since the old columns bind and \(z\) costs \(q(g-1)/g^2<1\). For a block on distinct labels, put \(R\) for the labels on the rim, \(E'\) for those at \(y_2,\ldots,y_q\), and \(y,z,u\) for the singleton label sets at \(y_1,z,1\) respectively, allowing emptiness. Let \(X\) be all block labels, \(Y=y\cup z\), \(F\) its compressed trace. The weighted surplus multiplied by \(g^2\) is
\[
\begin{aligned}
 P(q)={}&q\left(\sum_{j\in R} F(Y+j)+(g-|R|)F(Y)-F(Y+u)+F(y+u)\right)\\
 &-\sum_{j\in R}F(X-j)-(g-|R|)F(X)\\
 &+g\left(q\left(F(R)+\sum_{j\in E'}F(j)\right)-F(X-y)
       -\sum_{j\in E'}F(X-j)-(q-1-|E'|)F(X)\right).
\end{aligned}                                                     \tag{A16}
\]
The first line corrects the exceptional output into rim site 1. The last line uses the singleton outputs on the exterior path and its final output into the whole rim. This accounts for all placements irrespective of the order among the undistinguished sites. Nonpositivity rules out a breach with arbitrary diagonal fillers, even after a common shift of the active block, by linearity and the dual inequalities. Multiple disjoint passing blocks also add.

For each role assignment (A16) is quadratic for all integers
\(q\ge q_0=\max(2,|R|-|u|,1+|E'|)\). The verifier collects identical mask coefficients **before** enclosing the constant, first difference and second difference at \(q_0\). A negative constant and nonpositive differences suffice by the Newton expansion in \(q-q_0\). All three comparisons passed in every class below.

| Block size | 4 | 5 | 6 | 7 | 8 | Total |
|---|---:|---:|---:|---:|---:|---:|
| Classes including four variants | 1,216 | 3,968 | 12,160 | 35,456 | 99,328 | 152,128 |

Use the four real or complex numerator prescriptions of P97 §7.2, extended by the same formulas to the new sizes. They are reproduced in the verifier in the function named `template`. Each violates the exponential supermodular comparison on the first triangle by more than \(1/1000\), independently checked. For numerator \(M\) over eight, dimension \(s\), let \(b\) be the maximum absolute row sum using the sum of absolute real and imaginary parts. The trace Taylor remainder after degree \(k\) is bounded by
\[
 \frac{s(b/8)^{k+1}}{(k+1)!}\frac1{1-b/(8(k+2))}
\]
by the spectral norm bound and a geometric series. The positive denominator is checked. Use \(k=56\) for (A16). For the 96 full central blocks of sizes \(q+3\), \(2\le q\le9\), add \(0,16,-24\) to the two shared numerator diagonals and use \(k=68\) directly in (A9). In 32 cases \(D\le0\), and in 64 cases \(D>0\) but the interior comparison fails. These are explicit classes of Hamiltonians. Neither these checks nor (A11) handle all Hermitian blocks.

## B. Deleting a prefix of the penultimate layer

### B.1. A linear window, including seven full strips

**Theorem B.1.** Let a nonempty \(q\)-free graph have minimum outdegree at least \(d\). With unrestricted indegrees,
\[
 \boxed{\qquad q\ge 2d-7\quad\text{or}\quad 162q\ge277d-280
                 \qquad\Longrightarrow\qquad n\ge qd+1.\qquad}       \tag{B1}
\]
The second inequality allows \(h=2d-q\) up to \((47d+280)/162\). In particular it breaks the square-root restriction by a change in the completion itself. The proof also establishes \(|H_j(x)|\ge jd\) in every host and at every root through \(j=\lceil q/2\rceil\) under the second inequality for \(d\ge10\). Here \(H_j\) counts endpoints at positive lengths at most \(j\) and \(H_0=\varnothing\).

We use induction on the degree floor at fixed \(q\). Both ranges are downward closed. We take as inputs the order theorem through degree seven and the \(2d-4\) range of [DATG 100 §P.2](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md). Explicit references for the small degrees are [DATG 103 Theorem 2.1 and Corollary 2.2](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md) for degrees one to four, [BRq5All, ch_five_of_le](../../../LeanCH/BR/BRq5All.lean), [DotDegreeSix, ch_six](../../../checkpoints/shen_extension/dot_tensor_research/DotDegreeSixVerified_20261121.lean), and [DotDegreeSeven, ch_degree_seven](../../../checkpoints/shen_extension/dot_tensor_research/DegreeSevenVerified_20261121.lean). A cycle length bound of \(\lceil n/d\rceil\) applies whenever \(n\le qd\). These are prior inputs. The new proof below is on paper.

Assume \(d\ge8\). Prune to exactly \(d\) exits per vertex. This preserves freeness and can only shrink balls. Write \(i=\lfloor q/2\rfloor,\ l=\lceil q/2\rceil\). Distinct ordered pairs with \(y\in H_i(x)\) are disjoint from those with \(x\in H_l(y)\). Consequently
\[
 \sum_x(|H_i(x)|+|H_l(x)|)\le n(n-1).                            \tag{B2}
\]
This applies at *any* order, to every completion as well as the original graph. It suffices to prove the two ball inequalities, except where we use the exact slack in (B2).

In the new ranges \(q\ge d\). A first deficient horizon \(j\le l\) at a fixed root satisfies \(j\ge3\), since the first layer is acyclic and a sink there sends to \(d\) new points. Set \(L_j=H_j\setminus H_{j-1}\) and use the notation
\[
 F=H_{j-1},\quad A=L_{j-1},\quad C=L_{j-2},\quad
 a=|F|,\ c=|A|,\ m=|C|,\ b=|L_j|,\ e=jd-|H_j|.
\]
Thus
\[
 e\ge1,\quad b<d,\quad a=jd-e-b,\quad
 c+b\le2d-e,\quad m+c+b\le3d-e.                               \tag{B3}
\]
There is no arc back to the root from \(F\). Only \(A\) loses exits in \(F\), at most \(b\) per row. In particular every row retains a successor. If a row lacks \(s\) exits at a desired degree floor, adding \(s\) independent copies of any retained successor pays for that row. Take complete joins along all retained arcs between the corresponding fibers. Every copy has its original's outgoing row of fibers, and a short closed walk would project to one of the same length. At floor \(d-1\), induction therefore gives
\[
 q(d-1)+1\le a+c(b-1)_+.                                       \tag{B4}
\]
In particular \(b\ge2\), since \(q(d-1)\ge jd\) for the parameters under consideration. This is the single-layer bound of DATG 100 (P4).

### B.2. Two cuts with one shared recipient

Suppose \(c\le q\), so \(A\) admits a topological order. We delete an initial segment of \(A\) **before** adding copies. Every surviving member of \(A\) retains *all* its exits in \(F\), since it has no edge to that initial segment. The only other rows that can lose exits are those of \(C\), by layer distance. These still have at least one successor if we delete at most \(d-1\) points.

Write \(f=0\) or \(1\) for the degree reduction, so the target is \(d-f\). Take integers \(f<r\le u\le\min(c,d-1)\). Mix two constructions with relative weights \(u-r\) and \(r-f\).

* Delete the first \(r\) points. Choose a uniformly distributed recipient at a position from \(r+1\) through \(u\), and give it \(r-f\) extra copies. Every row of \(C\) hitting this recipient now meets the floor. Pay for the other rows privately as needed. Omit this construction if \(r=u\).
* Delete the first \(u\) points. Pay for every remaining deficiency privately.

In both constructions we pay at most \(b-f\) per surviving point of \(A\). For a row of \(C\) hitting \(t\) positions in the middle interval, its private cost in the first construction is at most \(r-f\) when the recipient is missed, zero otherwise. The second cost is at most \(r-f+t\). Its weighted sum of expected costs is at most
\[
       (u-r-t)(r-f)+(r-f)(r-f+t)=(u-f)(r-f).
\]
The argument is a finite average of integer constructions. In particular it needs no assumption of independence between rows. Put
\[
 K_1=a-r+(c-r)(b-f)+r-f,\qquad K_2=a-u+(c-u)(b-f).
\]
If \(N_1,N_2\) are respective order lower bounds on these completed hosts, then
\[
 (u-r)(N_1-K_1)+(r-f)(N_2-K_2)\le (u-f)m(r-f).                 \tag{B5}
\]
We may use \(N_1=N_2=q(d-1)+1\) at \(f=1\). At \(f=0\) we will obtain stronger, unequal bounds using the gaps contributed by actual copies.

### B.3. Optimizing the degree-\((d-1)\) bound

Write \(w=d-2\ge8,\ B=b-1\), and suppose \(162q\ge277d-280\), or \(q\ge277w/162+137/81\). Then
\[
 q(d-1)-jd\ge qw/2-d/2
 \ge \frac{277}{324}w^2+\frac{28}{81}w-1=:Q.                   \tag{B6}
\]
By (B4), \(cB-B-2>Q\). Hence \(B>w/2\), since otherwise
\(cB-B-2\le(2w+1-B)B-2\le3w^2/4+w/2-2<Q\).
Also \(c>4w/5\), since \(B\le w\). Thus \(c\le2w+2-B<3w/2+2\le q\).

Take \(u=\min(c,d-1)\), \(R\) a nearest integer to \(w/3\), \(r=R+1\), \(f=1\). Here \(R\le3w/8<u-1\). Expand (B5) using (B3) to obtain
\[
 q(d-1)+1-jd
 \le -1-2b+cB+(3d-1-b-c+1-2b)R+\frac{BR^2}{u-1}.             \tag{B7}
\]
Indeed the mean number erased is \(1+2R-R^2/(u-1)\) and the mean shared expense is \(R-R^2/(u-1)\).

Replacing \(c\) by \(c_*=2d-1-b\) and \(u-1\) by \(w\) can only increase this bound. For \(c\ge d-1\) this follows from \(B>R\). Otherwise the decrease from the last term is
\[
 (d-1-c)\frac{BR^2}{(c-1)w}
 \le (c_*-c)\frac{15B}{64}<(c_*-c)(B-R),
\]
using \(c-1\ge3w/5\) and \(R<3B/4\). The resulting bound is quadratic in \(b\). Completing the square gives
\[
 \begin{aligned}
 q(d-1)+1-jd
 &\le -2d+b(2d-2-b)+(d+1-2b)R+(b-1)R^2/w\\
 &\le -2d+(d+1)R-R^2/w+(d-1-R+R^2/(2w))^2\\
 &=\frac{277w^2}{324}+\left(\frac13+\frac{\rho}{81}\right)w
 -3+\frac{\rho}{3}+\frac{7\rho^2}{54}
 -\frac{2\rho^3}{81w}+\frac{\rho^4}{324w^2}<Q ,
 \end{aligned}                                                   \tag{B8}
\]
where \(\rho=3R-w\in\{-1,0,1\}\). This contradicts (B6). The explicit coefficient in (B1) uses this rational choice of the cut. No global optimality among completions is asserted.

### B.4. The finite arithmetic near the origin of the window

It remains to handle \(h=2d-q\in\{5,6,7\}\) for \(8\le d\le18\). Indeed \(47d+280\ge7\cdot162\) for \(d\ge19\). We give every bound in the small finite elimination, with reproducible integer loops in the verifier. These are scalar parameter boxes, with no enumeration of digraphs.

Use a pair \((J,E)\) to exclude first deficiencies at any \(j\le J\) with \(e\ge E\). For \(h=5,6\) use \((l,1)\). For \(h=7\) use both \((l-1,1)\) and \((l,2)\). Substituting \(a=Jd-E-b,\ m=3d-E-b-c\) in the upper bounds only relaxes them. Run the following elimination.

~~~text
for b = 1,...,d-1 and c = 1,...,2d-E-b
    discard if a+c(b-1) < q(d-1)+1
    when c ≤ q, set u=min(c,d-1)
        discard if (B5) fails for any r = 2,...,u
        using f=1 and N1=N2=q(d-1)+1
~~~

The first test always leaves \(u\ge2\) where needed. Of 10,296 boxes exactly two remain.

| \(d\) | \(q\) | \(J\) | \(E\) | \(b\) | \(c\) | Upper bound for \(a\) | Minimum degree in \(F\) |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 8 | 9 | 4 | 1 | 5 | 10 | 26 | 3 |
| 8 | 9 | 5 | 2 | 4 | 10 | 34 | 4 |

The order bounds at degrees three and four of DATG 103, applied inside \(F\), require 28 and 37 vertices respectively. This removes both. Thus \(h=5,6\) are done by (B2), and for \(h=7\) **every** free host of floor \(d\) has
\[
              |H_i|\ge id,\qquad |H_l|\ge ld-1.               \tag{B9}
\]
Here \(l=i+1\). The ordered gap allowance in (B2) for a host of order \(K\) is at most \(K(K-qd)\). A failure must therefore have \(n=qd\), and both bounds in (B9) are exact at every root. At \(j=l\) this forces
\[
             a=id,\quad b=d-1,\quad c\le d,\quad m\le2d-c .
\]
Repeat the displayed loop with these substitutions and \(1\le c\le d\). The only remaining \((d,c)\) are \((8,8),(9,9),(10,10)\).

Now apply (B5) at \(f=0,\ u=d-1,\ r=\lfloor d/2\rfloor\). For each cut of size \(s\), write \(t=r\) for the shared expense in the first cut and \(t=0\) in the second. A host of order \(K\ge qd\) must contain \(T=K-(a-s)-t\) private copies, each row's entire bill placed at a single target. There are at most \(g_s=2d-s\) private bills. All pairs of distinct labels over the same target are gaps by projection. Thus
\[
       T^2/g_s+T+t(t+1)\le K(K-qd).                           \tag{B10}
\]
Indeed a group of \(z\) copies together with its base label supplies \(z(z+1)\) ordered pairs. The pairs counted from separate groups are disjoint even when their base labels coincide. Apply Cauchy–Schwarz to the private groups. This use of (B9) at changed orders is essential.

Testing (B10) from \(qd\) upwards gives the following necessary lower bounds. The final column is the left side of (B5) minus its upper bound on the right using \(m\le d\).

| \(d\) | \(r\) | \(N_1\) | \(N_2\) | \(K_1\) | \(K_2\) | Difference |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 4 | 75 | 77 | 60 | 32 | 1 |
| 9 | 4 | 103 | 104 | 85 | 45 | 20 |
| 10 | 5 | 134 | 136 | 105 | 60 | 46 |

Every difference is positive. This finishes the induction and proves Theorem B.1. The complement count and copy penalties improve the fixed strip, while the linear term comes entirely from (B5). In particular there is no need to extrapolate the jump bounds in DATG 100 (P6) beyond their proved regime.

### B.5. A direct comparison with the quadratic window

**Corollary B.2.** For every cutoff and positive degree floor the order conclusion also follows from
\[
                h=2d-q\ge5,\qquad 17h^2<81d.                     \tag{B11}
\]
For example one can use the non-strict coefficient \(21/100\) in place of \(40\) in P100 (P1). This is a comparison in the same normalization. The linear theorem has a different asymptotic scale.

**Proof.** Theorem B.1 covers \(h\le7\). For \(h\ge15\), \(47\cdot17h^2-81(162h-280)\) is positive at 15 and increasing, so (B1) applies. For each remaining \(8\le h\le14\) we need exactly
\[
 \lfloor17h^2/81\rfloor+1\le d\le\lfloor(162h-281)/47\rfloor .
\]
Induct on degree at the fixed cutoff. Reducing the degree by one either reaches the fixed strip or preserves (B11), since \(17(h^2-(h-2)^2)>81\) here. Thus (B4) and the degree-reduced (B5) are available. In these ranges \(q\ge d\).

Run the B.4 loop at \((l-1,1),(l,2),(l,1)\). The first two leave nothing. Thus every root has full growth to \(l-1\), and at most a unit loss at \(l\). The last test leaves the following counts of pairs \((b,c)\), in ascending order of \(d\).

| \(h\) | Degrees | Counts |
|---:|---|---|
| 8 | 14–21 | 3, 2, 0, 0, 0, 0, 0, 0 |
| 9 | 18–25 | 8, 8, 6, 4, 3, 2, 0, 0 |
| 10 | 21–28 | 4, 3, 2, 0, 0, 0, 0, 0 |
| 11 | 26–31 | 10, 8, 5, 5, 3, 0 |
| 12 | 31–35 | 0, 0, 0, 0, 0 |
| 13 | 36–38 | 5, 3, 0 |
| 14 | 42 | 0 |

For odd \(h\), (B2) would force \(b=d-1\) as in (B9). None of the 70 odd boxes has this value. For even \(h\), every host of the given degree has order \(K\ge qd-1\) and at most \(K(K-qd+1)\) ordered gaps. All 14 even boxes have \(c\le q\). For each use \(a=ld-1-b,\ m=3d-1-b-c\) (an upper bound for the preceding layer), \(u=\min(c,d-1)\). Run \(r=1,\ldots,u\) at \(f=0\). For \((s,t)=(r,r),(u,0)\) take \(N_1,N_2\) respectively to be the first integer \(K\ge qd-1\) passing
\[
  T=K-a+s-t,\qquad
  T^2+(c-s+m)(T+t(t+1))\le(c-s+m)K(K-qd+1).
\]
This is precisely the private and shared copy count of (B10), allowing at most \(c-s+m\) private groups. Reject a box if
\[
 (u-r)(N_1-a-(c-r)b)+r(N_2-a+u-(c-u)b)>umr .
\]
This is (B5) with its two sides reversed strictly. Each even box is rejected for some \(r\). This completes the finite elimination, totaling 39 parameter pairs and 114,509 initial boxes over the three tests. \(\square\)

## B′. Selection in two preceding layers gives the full range through degree \(q\) for large cutoffs

**Theorem B′.1.** For every integer \(q\ge180\), for every \(1\le d\le q\) and every free digraph of minimum outdegree at least \(d\), **every** root has
\[
           |H_j|\ge jd\qquad(1\le j\le\lceil q/2\rceil).
                                                               \tag{B′1}
\]
Here \(H_j\) is the positive ball. In particular \(n\ge qd+1\). This doubles the leading degree coefficient in the window (P1) of [P100](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md). It treats the entire linear gap \(h=2d-q\le q\) at these cutoffs. There is no indegree hypothesis.

**Proof.** Induct on \(d\) for the fixed cutoff. We may start with the range \(q\ge2d-2\), whose ball proof is in P100 §P.2. Briefly, a first deficient positive ball of radius \(j\) has last two layer sizes \(b,c\), with \(b<d,\ c+b\le 2d-1\). On its punctured prefix of size \(a\le jd-1-b\), the last \(c\) rows keep at least one successor and all other rows retain the full degree. Restoring floor \(d-1\) by copying surviving heads costs at most \(c(b-1)_+\). If \(b>0\), the completed order is at most \(jd+d^2-3d\), by maximizing \(jd-2d+b(2d-1-b)\). For \(j\le d-1\) this is at most \((2d-2)(d-1)\), and for \(j\ge d\) it is at most \((2j-1)(d-1)\). If \(b=0\), use \(jd-1\le(2j-1)(d-1)\). Both contradict the previous order bound. Degree one starts by following a walk. At every induction step, summing the two positive ball floors at complementary radii over all roots counts disjoint ordered pairs after reversing one set, proving the order assertion.

Hence suppose \(q<2d-2\), so \(d\ge92\). Trim to exactly \(d\) exits. Take a first deficient \(j\le\lceil q/2\rceil\) at a root. We have \(j\ge3\), since the first layer of size \(d\le q\) is acyclic, and a sink there sends all its arcs into the second layer. Write
\[
 X=H_{j-1},\quad P=H_{j-2},\quad A=L_{j-1},\quad C=L_{j-2},\quad D=L_{j-3},
 \quad (a,b,c,e,f)=(|X|,|L_j|,|A|,|C|,|D|),
\]
where \(D=\varnothing\) at \(j=3\). The root is never a target of a row of \(X\). Set \(v=d-b\ge1\). By subtracting the earlier ball floors from \(|H_j|\le jd-1\),
\[
 a\le jd-1-b,\quad c\le d+v-1,\quad c+e\le2d+v-1,
 \qquad c+e+f\le3d+v-1.                                     \tag{B′2}
\]
The last bound also holds with the empty layer convention. Every row of \(A\) has at least \(v\) successors in \(X\), and every row of \(P\) has all \(d\) there. We will keep a nonempty subset of \(X\), and add copies over it by the complete-join rule of (P4). Even a bill restoring degree **\(d\)** must exceed
\[
 q(d-1)-a\ \ge\ d\lfloor q/2\rfloor-q+1+b
                    > d(q/2-5/2).                             \tag{B′3}
\]
Indeed any completed graph projects to the given graph, so the order theorem already available at degree \(d-1\) applies. All costs below count extra vertices. A deposit of \(d\) copies at a retained vertex pays every row hitting that vertex. If a retained row has at least one retained successor, its entire deficit can alternatively be paid at that successor. Separate deposits always add, even if their targets coincide. Clones of a paid row receive exactly the same exits as its original.

We prove the selection estimates under the slightly relaxed upper bound \(d\le q+3\), to make explicit which case later requires a separate argument. In using (B′3) we have \(d\ge92\). Necessarily \(b\ge1\), since otherwise \(X\) is already a host with the full degree. Also \(c>q/2-5/2\), since paying at most \(d\) privately for each of the \(c\) last rows would suffice without deleting anything.

**Sampling with descending repairs.** Suppose a layer \(Y\) has size at most \(2q\). Order its vertices by repeatedly removing a vertex with at most one exit in the remaining set, earliest removal first. The degree-two order bound guarantees this is possible at every stage. Retain a fixed set outside \(Y\). Suppose every row of \(Y\) with no exit in the fixed set has at least \(s\ge2\) exits in \(Y\). For each such row choose \(s-1\) earlier exits.

Sample the members of \(Y\) independently with probability \(1/t\), keeping and depositing \(d\) copies at each sampled vertex. Starting from each sampled vertex and each additional prescribed vertex of \(Y\), retain a chain as follows. Stop at a row hitting the fixed set or having a sampled point among its chosen exits. Otherwise continue at the **earliest** of the chosen exits. These continuations strictly decrease in the order. All retained rows now have a retained successor, and we budget at most \(d\) copies for each of them, separately from the initial deposits.

Set
\[
 u_t=1-1/t,\qquad G_{t,s}=\frac1{1-u_t^{s-1}},\qquad
 \alpha_{t,s}=\frac{1+G_{t,s}}t,\qquad K_t=t u_t^t.             \tag{B′4}
\]
The sets tested on successive continuations are disjoint, since each new test lies entirely before even the earliest site of the last test. The path followed on misses is predetermined. Thus from any fixed starting site the probability of at least \(a\) continuations is at most \(u_t^{(s-1)a}\), even conditional on that starting site being sampled. The expected number kept along its chain including the start is at most \(G_{t,s}\). If \(M\) additional starting sites were prescribed before sampling, the expected total cost divided by \(d\) is at most \(|Y|\alpha_{t,s}+M G_{t,s}\), allowing overcounted chains.

For a row of the preceding layer having \(k\) exits in \(Y\) and all its other exits retained, a hit on the sample covers its entire bill. A miss when \(k<d\) costs at most \(k\) private copies. A miss when \(k=d\) is treated by retaining the earliest of its \(d\) heads as a new starting point, depositing \(d\) there and following the chain rule. Conditional on this miss all later tests are still fresh, since they lie strictly before the earliest of the \(d\) sites. Thus the expected cost per preceding row is at most \(K_t\), since
\[
           k u_t^k\le K_t,\qquad d(1+G_{t,s})u_t^d\le K_t .
\]
The first estimate follows by consecutive ratios. For the second, the left side decreases from \(d=92\) onwards and the inequality holds there for each pair \((t,s)=(16,4),(16,10),(12,12)\) used below. Every chain is defined from its own start using the original sample. Linearity of expectation suffices even if the chains intersect.

**At least four retained heads.** For \(v\ge4\) keep \(P\), and apply the rule to \(Y=A\), of size \(c\le d+v-1\le2q+4\) since \(b\ge1\). Take \(t=16\), and \(s=4\) for \(4\le v\le9\), \(s=10\) for \(v\ge10\). If \(c>2q\), then \(v\ge2q+2-d\ge q-1\). In that case order \(A\) by repeatedly removing a vertex with at most **two** remaining exits, using the degree-three order bound and \(c\le3q\). Even then each row with no exit into \(P\) has at least \(v-2\ge9\) earlier exits, as needed at \(s=10\). Treat \(C\) as the preceding layer. With \(\alpha=\alpha_{16,s}\), the expected bill divided by \(d\) is at most
\[
 c\alpha+eK_{16}/d
 \le (d+v-1)\alpha+K_{16}
 \le\begin{cases}
 (q+11)\alpha_{16,4}+K_{16},&4\le v\le9,\\
 (2q+5)\alpha_{16,10}+K_{16},&v\ge10 .
 \end{cases}                                                \tag{B′5}
\]
The first inequality uses \(c+e\le2d+v-1\) and \(\alpha>K_{16}/92\). Both last bounds are below \(q/2-5/2\) at 180 with slope less than a half. Some realization therefore contradicts (B′3).

**Small guaranteed floor.** Let \(1\le v\le3\). Every point of \(A\) can reach \(P\) inside \(X\) unless \(v=1\) and a set of at least \(q+1\) members of \(A\) is trapped. Indeed the set unable to do so has intrinsic minimum outdegree at least \(v\). At \(v\ge2\) this would require \(2q+1>c\) points. At \(v=1\) it needs \(q+1\) points and \(c\le d\). The exception is absent for \(d\le q\).

Order \(A\) by increasing distance to \(P\) in \(X\). Keep just the first
\[
              m=(c-d+12)_+
\]
members, writing \(A'\) for them. Each has a chosen successor in \(P\cup A'\), by descent in distance. The number removed is at most \(d-12\), so all rows of \(C\) retain at least 12 possible heads before the next selection.

Keep \((P\setminus C)\cup A'\) and apply the chain rule to \(Y=C\), of size \(e\le2d+2-c<2q\), with \((t,s)=(12,12)\). Prescribe the chosen successors of \(A'\) lying in \(C\) as additional starts, at most \(m\) in number. Apply the preceding-layer estimate to \(D\). All earlier rows lose nothing. At \(j=3\), where \(P=C\), we have \(c\ge d\) by the preceding ball floor, so \(m>0\). Thus the completed graph is nonempty in all cases. Including at most \(d\) copies per row of \(A'\), with \(G=G_{12,12}\), \(\alpha=\alpha_{12,12}\), the expected bill divided by \(d\) is at most
\[
 (1+G)m+e\alpha+fK_{12}/d
 \le (1+G)(c-d+12)_++(2d+2-c)\alpha+(3d+2-c)K_{12}/d.         \tag{B′6}
\]
If \(c\le d-12\), use \(c>q/2-5/2\) and \(d\le q+3\). For \(c\ge d-12\) the affine bound has slope \(1+G-\alpha-K_{12}/d>0\), so we can use \(c=d+2\). These give respectively the two upper bounds
\[
       \frac{3q+21}{2}\alpha+(3+2/92)K_{12},\qquad
       14(1+G)+(q+3)\alpha+2K_{12}.
\]
Both are below \(q/2-5/2\) at 180 with slope less than a half. This contradicts (B′3) and proves the theorem. \(\square\)

The sample can also be chosen deterministically by conditional expectation. For each start, a chain-length upper bill is a sum of indicators specifying the start and successive misses on a predetermined path. The same holds for the additional starts supplied by the preceding layer. Each conditional probability is a product over the still unassigned sites after combining repeated conditions. Choose an outcome at each site which does not increase the conditional expected upper bill.

**What happened to the quadratic term.** The record payment (P12) counts one marked layer per jump with coefficients up to the entire available distance past the safe radius. Here the first deficient layer alone forces a smaller completed graph. A row with many heads in the sampled layer usually shares a deposit. A row with few such heads can be restored privately for at most the number lost. When the last layer leaves too few choices, passing one layer back creates twelve choices while retaining at most fourteen points at the front. No sum of possible jump sizes is needed.

The endpoint of (B′1) has a structural limitation. At \(d=q+1\), a root can send to a directed \(d\)-cycle whose vertices each send to their cycle successor and to the same \(d-1\) fresh points. From these points continue by complete joins through \(q\) further independent layers of size \(d\) and then back to the cycle. The root has no incoming arcs. Every row meets the degree floor, and every cycle either stays on the rim or crosses the long chain. The root has just \(2d-1\) positive endpoints through radius two. Thus the universal pointwise growth statement already fails one degree later, even for arbitrarily large cutoffs. This is no counterexample to the order bound.

### B′.2. Three degrees past the pointwise obstruction

**Theorem B′.2.** If \(q\ge180\) and \(1\le d\le q+3\), every free digraph of minimum outdegree at least \(d\) has \(n\ge qd+1\).

**Proof.** After Theorem B′.1 it suffices to treat \(d=q+1,q+2,q+3\) successively, using the order assertion at degree \(d-1\). Suppose \(n\le qd\) and trim to exactly \(d\) exits. Put \(g=q+1,\ i=\lfloor q/2\rfloor,\ l=q-i\), and count \(i,l\) with multiplicity.

Call a set \(T\) a *trap* if its induced graph is strong, \(g\le w_T=|T|\le d\), and the union \(B_T=O(T)\setminus T\) of its exterior exits has size \(d-1\). Here \(O(S)\) denotes the union of rows on \(S\). Write \(m_x=|B_T\setminus O_x|\) for \(x\in T\), \(M_T=\sum_{x\in T}m_x\). We have
\[
 m_x\le3,\qquad M_T\le11,\qquad M_T=0\ \text{if } w_T=g.        \tag{B′7}
\]
Take a shortest cycle of length \(a\) in \(T\). It has no chord. There are \(r=w_T-a\le2\) additional points. For each such point fix a shortest path back to the cycle. Its length is at most \(r\). For any entering arc from the cycle, following this path and returning around the cycle shows that its initial vertex is between one and \(a-g+1+r\le3\) positions before the path's endpoint. Coincidence with that endpoint would itself give a short cycle. Thus there are at most three entering arcs from the cycle per extra point, and likewise at most three exits to it by reversing this distance argument. There is at most one arc between extra points. The number of internal arcs is at most \(a+6r+1\), with maximum internal outdegree at most four. Since \(m_x\) equals the internal outdegree minus one, this proves (B′7), including the zero claim when the shortest cycle spans.

Every member of \(T\) reaches each \(b\in B_T\) in at most twelve steps. There are at most eleven tails in \(T\) missing \(b\), so a shortest internal path to a tail hitting it has length at most eleven. In particular
\[
        F_s(B_T)\cap T=\varnothing\quad(s+12\le q),\qquad
        F_s(B)=B\cup\bigcup_{b\in B}H_s(b).                       \tag{B′8}
\]
Distinct traps are disjoint. A proper inclusion would give an arc leaving the smaller trap inside the larger. Its head could return to the smaller trap in at most two steps by strength and the size difference. From there at most twelve steps reach the same head, impossible. For overlapping incomparable traps \(T,T'\), strength gives an arc from their intersection to some \(a\in T\setminus T'\) and another to some \(b\in T'\setminus T\). Then \(a\in B_{T'}\) and \(b\in B_T\). Each reaches the other in at most twelve steps, impossible.

**Record increments.** Consider increasing families \(W_j\) through \(j=l+1\), with \(W_0=\varnothing\). The ordinary family is \(W_j=H_j(x)\). For any seed \(B\) of size between \(d-4\) and \(d-1\), take \(W_j=F_{j-1}(B)\) for \(j\ge1\). In both cases \(W_{j+1}=W_j\cup O(W_j)\) for \(j\ge1\). Write \(L_j=W_j\setminus W_{j-1}\). Consider a strict record of \(D_j=jd-|W_j|\) at an index \(j\ge2\), meaning \(D_j>\max_{0\le s<j}D_s\). We claim that every such record raises the maximum by exactly one and \(L_{j-1}\) contains an entire trap.

At \(j=2\), if \(b=|L_2|<d\), all points of the first layer have at least \(v=d-b\) internal exits. Since its size is at most \(d<2q+1\), the degree-two order bound forces \(v=1\). A terminal strong component has at least \(g\) points and at least one member with only one internal exit, again by the degree-two bound. It is a trap with exterior set \(L_2\). In particular \(|L_2|\ge d-1\) always.

At \(j\ge3\) each difference \(|W_j|-|W_s|\) is at most \((j-s)d-1\) for \(0\le s<j\). Thus (B′2) holds with these layers. The prefix \(X=W_{j-1}\) has the retention properties of the selection proof, since all heads from \(W_t\) belong to \(W_{t+1}\). Even at the extra radius, the order bound at degree \(d-1\) gives the threshold of (B′3), since
\[
 q(d-1)-|X|\ge d(\lfloor q/2\rfloor-1)-q+1+b>d(q/2-5/2).
\]
At \(j=3\) the required nonempty set in the small-floor argument is ensured by \(c=|L_2|\ge d-1\), so \((c-d+12)_+>0\). The checks \(b\ge1\) and \(c>q/2-5/2\) follow from the same completion threshold. Apply (B′4)–(B′6), whose estimates allow \(d\le q+3\). The only remaining case is \(v=1\) with a nonempty set in \(A=L_{j-1}\) unable to reach \(P=W_{j-2}\) inside \(X\). This set has minimum internal outdegree at least one. A terminal strong component in it has no exits elsewhere in \(X\), has at least \(g\) members and is contained in \(A\) of size \(c\le d\). Some member has only one internal exit by the degree-two bound, so its exterior exit union is all of \(L_j\), of size \(d-1\). This is the required trap. Since \(D_j-D_{j-1}=v=1\), the record increment is one, proving the claim.

**Counting the lost units.** For each horizon \(j\) in the list \(i,l\), count the records at indices \(2,\ldots,j\) for root \(x\), calling their number \(N_j(x)\). Use the ordinary process off the traps. On \(x\in T\) use the seeded process starting at \(B=O_x\cap B_T\), of size \(d-1-m_x\). Every root in \(T\) has a walk for \(j\) steps within \(T\), with \(j\) distinct positive endpoints by freeness. It also reaches \(F_{j-1}(B)\), disjoint from \(T\) by (B′8). Hence
\[
 |H_j(x)|\ge jd-N_j(x)+
 \begin{cases}j-1-m_x,&x\in T,\\0,&x\text{ in no trap}.\end{cases}       \tag{B′9}
\]
Indeed in the seeded case the running deficit starts at \(1+m_x\). The gains summed over the two horizons on \(T\) are \(w_T(q-2)-2M_T\).

Charge each counted record to one trap in its preceding layer. No trap is charged twice by a fixed root at a fixed horizon, as these layers are disjoint. Each charge to \(T\) means the root reaches **every** member of \(T\) by time \(j-1\), including in the seeded case since the seed is reached at step one. The root is outside \(T\) by freeness and outside \(F_{q-j}(B_T)\). Indeed any return to the root from \(b\in B_T\) within \(q-j\) steps would close a walk via a member of \(T\) sending to \(b\), of length at most \((q-j)+(j-1)+1=q\). These two excluded sets are disjoint by (B′8). The seeded record bound, now applied at \(B_T\) itself, gives
\[
              |F_{q-j}(B_T)|\ge d-1+(q-j)d-(q-j),
\]
since there are at most \(q-j\) later record indices. Therefore the total charges to \(T\) over both horizons are at most
\[
        2n-2w_T-2(d-1)-qd+q\le qd-2w_T-2d+2+q .
\]
Subtracting this upper bound from the gains leaves at least
\[
               (w_T-d)q+2d-2-q-2M_T>-w_T .                      \tag{B′10}
\]
Indeed for \(w_T=g\) the smallest possible value is \(-q+4\) at \(d=q+3\), since \(M_T=0\). For \(w_T>g\) we have \(w_T-d\ge-1\) and the expression is at least \(-22\). The strict comparison with \(-w_T\) is the useful one here. The traps are disjoint, so summing (B′9) gives total positive ball size strictly greater than \(nqd-n\), also when there are no traps. This contradicts (B2) under \(n\le qd\). \(\square\)

**Sharpness of the charge accounting.** In a directed \(g\)-cycle of cells each inducing a directed \(g\)-cycle, with complete joins to the next cell, \(d=g+1=q+2\), \(n=g^2=qd+1\). Any return internal to a cell or traversing cells requires at least \(g\) steps. Each cell is a trap. At horizon \(j\le l\) each root reaches \(j\) entire following cells and \(j\) points in its own cell. The seeded process has \(j-1\) successive records after its first layer and the two terms in (B′9) beyond \(jd\) cancel exactly. The number of charging roots per trap is \(g(j-1)=n-g-(q-j+1)g\), attaining the exclusion count before replacing \(n\) by \(qd\).

## C. Two weighted tests from the two ends of an arc

This section concerns the **scalar** game. Put \(d_i=|O_i|,\ h_j=|I_j|,\ e_i=\max(1,d_i)\). Use \(M=I+qA\), with \(A\) in tail-row convention. The following two undirected graphs live on the same vertex set. Include isolated vertices as singleton components.

* In \(\mathcal H\), distinct **heads** are adjacent when they lie in the same output. Its adjacency support off the diagonal is that of \(A^\top A\).
* In \(\mathcal T\), distinct **tails** are adjacent when they share an exit. Its support off the diagonal is that of \(AA^\top\).

Write \(H(i),T(i)\) for components. For a probability \(p\), the load of column \(j\) is \(L_j(p)=p_j+q\sum_{i\in I_j}p_i\).

### C.1. Construction and rigidity

**Test P (output pinching).** Permit laws constant on each \(H\). **Test V (backward variance).** Permit laws for which \(p_i/e_i\) is constant on each \(T\). For each test separately, minimize \(\max_j L_j(p)\) over the permitted laws. Accept if the minimum is at most one. The graph and \(q\) are the only inputs.

Here is the derivation. The blocks \(H\) are the finest coordinate pinching preserving every outgoing exponential trace for every Hermitian matrix, exactly the operation used before compression. Every output lies in a block. Conversely, separating two members of an output changes its trace for the matrix with a unit off-diagonal edge on just that pair, replacing \(e+e^{-1}\) by two. Thus the diagonal densities central in the retained block algebra are exactly the laws of P. Equivalently set \(u_i=\mathbf1_{O_i}\), \(R_i=(I+u_i u_i^*)^{-1}\) and \(D_p=\operatorname{diag}(p)\). Multiplication gives \(R_i=I-u_i u_i^*/(1+d_i)\), whence
\[
 \tfrac12\sum_i(1+d_i)^2\|D_pR_i-R_iD_p\|_{\rm HS}^2
 =\sum_{j<k}|I_j\cap I_k|(p_j-p_k)^2.                         \tag{C1}
\]
Vanishing of this explicit resolvent cost is P's law constraint.

For V split mass equally among the exits of each nonsink, putting \(a_i=p_i/e_i\). At the last step into \(j\) the incoming contributions are \(a_i\), \(i\in I_j\). The weighted dispersion across these backward fibers has the same overlap coefficients as the collision count in [Pillar 100, (P2)–(P3c)](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md). Precisely,
\[
 \sum_j\bigg(h_j\sum_{i\in I_j}a_i^2-\Big(\sum_{i\in I_j}a_i\Big)^2\bigg)
 =\sum_{i<k}|O_i\cap O_k|(a_i-a_k)^2.                           \tag{C2}
\]
Expand at each head. Vanishing gives exactly V's constraint. It also characterizes the stationary laws of the walk which chooses an exit uniformly and then a predecessor there uniformly, fixing sinks. Indeed detailed balance holds for weights \(e_i\), since a pair of nonsinks contributes \(\sum_{j\in O_i\cap O_k}1/h_j\) in either direction after weighting. Stationarity of \(p\) makes \(a\) harmonic by this symmetry, hence constant on every component by propagation of a maximum. The converse follows by detailed balance.

**Theorem C.1.** Both tests construct weighted CH certificates. For P take one variable \(c_H\ge0\) per head component, with \(\sum_H |H|c_H=1\), and use loads
\[
                   c_{H(j)}+q\sum_H |I_j\cap H|c_H .
\]
For V take \(b_T\ge0\), \(\sum_T e(T)b_T=1\), with \(e(T)=\sum_{i\in T}e_i\). Each column has at most two variables, its load being
\[
             e_j b_{T(j)}+q\Big(\sum_{i\in I_j} e_i\Big)b_{T^-(j)}.   \tag{C3}
\]
Here \(T^-(j)\) contains all predecessors of \(j\). Omit that term for an empty fiber. The law is respectively \(p_i=c_{H(i)}\) or \(p_i=e_i b_{T(i)}\). These formulas give finite rational tests. Adjoin an objective bound in \([0,q]\), require all loads at most that bound and enumerate full-rank active systems, keeping the least feasible bound. On an optimal face, if the active rank is deficient, any direction preserving the active equations locally preserves the objective by optimality. Move to an endpoint to increase the rank, possible by boundedness.

To prove sufficiency, for every probability \(w\) average its row scores against the constructed law. This gives \(\min_i(Mw)_i\le\sum_j w_j L_j(p)\le\max_j L_j(p)\). For a passing law, equality at one requires and suffices that \(w\) be supported on unit loads, every positive-law row score one and every other row score at least one.

In particular a **strictly positive** \(w\) attaining one exists on a passing graph exactly when all loads bind and \(M^{-1}\mathbf1>0\). Then necessarily
\[
                     p=M^{-\top}\mathbf1>0,\qquad w=M^{-1}\mathbf1,
                                                                    \tag{C4}
\]
and both laws are unique. Indeed positive \(w\) forces all loads to bind. The determinant of \(M=I+qA\) and every entry of \(\operatorname{adj}(M^\top)\mathbf1\) are one modulo \(q\), excluding a zero entry of \(p\). All rows now bind, and conversely the inverse solution sums to one by pairing with \(p\). At a given positive tight pair, P succeeds exactly for vanishing (C1) and V exactly for vanishing (C2) **on the unique law**. In P this forces \(h_j\equiv h_k\pmod q\) throughout each head component, by \(p_j\equiv 1-qh_j\pmod {q^2}\) from the first two inverse terms. In V it forces \(e_i\equiv e_k\pmod q\) throughout each tail component, by \(p_i e_k=p_k e_i\) and \(p_i\equiv1\pmod q\). Denominators are units modulo \(q^2\). Both tests attain positive equality on the circulant of steps \(1,\ldots,d\) on \(qd+1\) vertices for every \(d\ge1\), by the step sum and the uniform laws.

### C.2. Opposite strict separations for every cutoff

**Theorem C.2.** For every \(q\ge2\) there are two infinite families of strong prime free graphs, both degree sequences nonconstant and adjacency nonnormal, with the following outcomes. Strict means a maximum column load below one. Failure means that the optimum in the indicated class exceeds one.

| Family | P | V | Uniform | Pillar 103 C | Pillar 103 D |
|---|---|---|---|---|---|
| I | fails | strict | fails | fails | fails |
| II | strict | fails | fails | fails | fails |

Use \(g=q+1,\ L=2g,\ k=2q+1,\ m\ge100g\). Both families have a common set \(F\) consisting of \(x_1,\ldots,x_m\), \(y_1,\ldots,y_m\) and \(w_1,\ldots,w_{m-1}\). All \(3m-1\) vertices of \(F\) point to \(t=z_0\). Include
\[
 x_i\to y_i,\qquad x_i\to x_{i+1},\qquad
 x_i\to w_i\gets x_{i+1}
\]
whenever the subscripts exist. The \(y,w\) rows have no further exits. Both families have \(z_0,\ldots,z_L\). Add only the arcs specified below.

**I.** Use the unit path from \(z_0\) to \(z_L=r_0\), and \(x_1\to z_j\) for \(1\le j\le L\). For \(0\le i<k\) give \(r_i\) exactly the three heads \(r_{i+1},u_i,v_i\), with
\[
     O_{u_i}=\{t,x_2\},\qquad O_{v_i}=\{t,x_3\},\qquad
     O_{r_k}=\{t,x_1\}.
\]
The \(k\) three-head sets are disjoint and each of their vertices has just its displayed predecessor. They are components of \(\mathcal H\), and the corresponding \(r_i\) are singleton components of \(\mathcal T\). The rest of \(\mathcal H\) is a single component, since each \(x_i\)-row contains \(t\), the first contains all \(z_j\), and the last \(r\)-row puts \(x_1\) together with \(t\). In each three-head component at least two thirds point to \(t\). In the remaining component more than half do, already from \(F\). Hence any P law overloads \(t\). In V give the \(k\) singleton tails mass \(1/k\) each. Disjointness gives maximum load at most \((q+1)/k<1\).

**II.** Put \(z_{L+1}=a\), add all forward steps one and two on \(z_0,\ldots,z_{L+1}\) without wrapping, and include \(x_1\to z_1\). Give \(a\) the \(k\) heads \(s_0,\ldots,s_{k-1}\). Put
\[
                O_{s_0}=\{t,x_1,\ldots,x_m\},\qquad
                O_{s_j}=\{x_j\}\quad(1\le j<k).
\]
The \(s\)'s form a head component. Its uniform law in P has maximum load at most \(2q/k<1\), since no selected head receives a selected arc and all other heads receive at most two. The tail components are \(\{a\}\) and its complement. In fact the \(x,y,w,s_0\) rows share \(t\), the other \(s\)-rows meet the output of \(s_0\), and the overlapping step rows link through \(z_1\) to \(x_1\).

Write \(D=\sum_{i\ne a}d_i\) and let \(E\) be the sum of those degrees on tails not pointing to \(t\), still excluding \(a\). Thus \(E=2L+1+k-1=2L+k\). Every V law puts mass \(b d_i\) off \(a\) and \(1-bD\) at \(a\). Testing \(t\) and \(s_0\) respectively would give
\[
       b(q(D-E)+2)\le1,\qquad b(qD-(m+1))\ge q-1 .
\]
These are incompatible since
\[
 (q-1)(q(D-E)+2)-(qD-(m+1))
     =q(q-2)(D-E)+m+1+2(q-1)-qE>0.
\]
For the last sign use \(D-E\ge m+1>E\), so the right side is at least \((q(q-2)+1)(m+1)+2(q-1)-qE\). Since \(m+1>2E\) and \(2(q-1)^2\ge q\), this is positive.

**Graph checks.** Every point reaches \(t\) and is reachable from it by the listed paths. In I, a cycle through \(t\) must traverse the initial unit path. A cycle avoiding \(t\) must use a return from \(x_1\) into the \(z\)-path, since removal of these arcs and \(t\) leaves a DAG. To return to \(x_1\) it must pass all \(k\) successive \(r\)-steps, since the side branches enter \(F\) strictly later. In II every cycle visits \(a\) and reaches it along the path starting at \(z_0\) or \(z_1\), needing at least \(\lceil L/2\rceil=g\) steps. In both graphs \(t\) has indegree at least \(3m-1\) and outdegree at most two. Together with the leaves and branching rows this proves both irregularities and, by the unequal Gram diagonals at \(t\), nonnormality.

A proper nonsingleton module in a strong graph lies in a single output by an entrance from outside. We exclude these row by row. In every row containing \(t\) it is separated from the other members by an exterior \(y\)-vertex pointing only to \(t\). In an \(x_i\)-row the possible \(x_{i+1}\) is distinguished by its own exterior exit \(y_{i+1}\). Among included \(z\)'s, the one of highest index has a distinguishing exterior exit to the next path point (to \(r_1\) at the end in I). Here the only \(z\) besides \(t\) in an \(x_i\)-row of II is \(z_1\). The remaining \(y,w\) have distinct predecessor sets outside any subset of these leaves. This exhausts the \(x\)-rows. In I each \(r_i\)-triple is separated by the exterior targets \(x_2,x_3\), and the remaining rows have at most one head after excluding \(t\). In II the \(s\)'s are distinguished by their distinct exterior outputs. In the \(s_0\)-row, any subset of at least two \(x\)'s is split by the predecessor of its earliest member in the \(x\)-chain, using \(s_1\) at \(x_1\). In the step rows a pair \(z_{i+1},z_{i+2}\) is split by \(z_{i-1}\) for \(i\ge1\), and by \(x_1\) for \(i=0\). This proves primality.

**Prior tests and quantifiers.** In either graph fewer than \(10g\) points lie outside \(F\), and \(n<3m+10g\). All indegree-nonincreasing laws constant on ties put at least \(m/(m+10g)>1/2\) on \(F\), since the \(m\) vertices \(y_i\) have minimum indegree one and thus maximum mass. This excludes uniform play and all [Pillar 103, §7](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md) transfers. For [its §8](../astra_datg103_signed_three_value_r0_and_phi_max_strike16_allq/report.md) omission test D, the outdegree-one class has size \(s\ge2m-1\), mass at least \(s/n\) by nonincreasing class means, and individual atoms at most \(1/(s-q)\) by its cap. Hence
\[
                p(F)\ge\frac{2m-1}{3m+10g}-\frac{10g}{2m-1-q}>1/2
\]
(the first term exceeds \(3/5\), the second is below \(1/10\)). Again \(t\) is overloaded. Even a flat full-support dual for the actual graph is impossible, excluding [Pillar 93, Criterion A](../astra_datg93_one_inverse_r0_obstruction_and_modq_zerodiag_strike9_allq/report.md) on full support with this mandatory completion. Its positive common load would make the law positive by the cofactor congruence. Yet \(I_{y_1}=\{x_1\}\subset I_t\) and \(y_1\to t\) give \(L_t-L_{y_1}\ge p_t+(q-1)p_{y_1}>0\).

These comparisons concern the two complete restricted games, both full Pillar 103 criteria and the specified flat completion. In fact both examples admit the older common supermodular inequality as well. Take the \(k\) selected \(r\)-rows in I or just the \(k-1\) rows \(s_j\) with \(j>0\) in II. Their outputs are disjoint. At every deletion at least \(q\) of them survive intact. Choose \(q\), transition uniformly to their tails and take a stationary law (a subsequential limit of Cesàro averages). Disjoint superadditivity and monotonicity inside each deletion, followed by stationarity, give the common inequality for every normalized increasing supermodular function. Thus the examples separate neither from arbitrary scalar dual existence nor from the auxiliary supermodular certificate of [Pillar 69, Theorem 4.1](../astra_datg69_single_coord_coherent_q1_and_operator_supermod_allq/report.md).

**Finite checks for C.** At \(2\le q\le10\) and \(m=100(q+1)\), the verifier constructs both graphs directly (18 graphs, 38,529 vertices in aggregate), checks reachability, absence of short returns, degree and Gram diagonals, all witness loads and the obstructions above. For primality it starts with each nonsingleton output and partitions the current set by incoming and outgoing incidence outside it. A contained module must survive in a single class. Recursing on nonsingleton classes, a stable nonsingleton would itself be a proper module. This is exhaustive by the exterior entrance argument. The two energy identities are checked on 45 equality circulants (\(2\le q\le10,\ 1\le d\le5\)) with both uniform and distinct prices, and on all 64 loopless three-vertex incidence patterns with three price profiles each. The latter identity checks need no freeness assumption.

## D. Consequences, verification and closure scorecard

### D.1. A usable bound in the direction of P100 (F1)

For each \(q\ge2\), one may take the maximum of the following integer degree floors, omitting the last term when \(q<180\).
\[
 7,\qquad \left\lfloor\frac{q+7}2\right\rfloor,\qquad
 \left\lfloor\frac{162q+280}{277}\right\rfloor,\qquad
 q+3\quad(q\ge180).
\]
Also include every \(d\) passing (B11). In that test the integer inversion is \(h>0,\ 34h^2-81h<81q,\ h\equiv q\bmod 2,\ d=(q+h)/2\), with \(h<5\) already covered. For \(q\ge180\) the displayed maximum equals \(q+3\). The three examples \(q=1995,7990,31980\) from P100 (F1) give respective floors \(1998,7993,31983\). Equivalently the proved large-cutoff range reaches \(h=q+6\). This linear growth bypasses the sum of jumps in P100 (P12). We have no lower bound on the best constant attainable by that specific inequality system.

### D.2. Reproduction and scope of the calculations

Run [the standalone verifier](verify_astra_datg107.py) from the repository root.

~~~sh
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg107_single_coord_q1_order_2q2_and_shen_subquadratic_window_strike19_allq/verify_astra_datg107.py
~~~

The verifier uses the Python standard library and exact integers or rational numbers. Gaussian integer pairs represent complex entries. Trace checks use enclosing intervals including the series tail. It does not call a numerical eigensolver, optimize a rounded objective, import a neighboring verifier or consult a stored result table to decide feasibility.

* **Covers and compression.** The labeled enumeration and its completeness limits are specified in A.3. The verifier also checks 50 matrix comparisons in (A3) after realification, positive rational elimination and an operator-norm Taylor remainder, 84 interval tilings and 12 complete subset families. It checks the strict obstruction signs in (A4) and (A10), and recovers 378 exact exterior recurrences. The 16 rank-one coupling examples with \(3\le g\le10\) check all 104 individual arm estimates from the proof of (A11) using the all-ones rim matrix divided by eight. The transition and label counts in (A14) are tested on 65,532 subsets through \(g=16\). The 96 full blocks in A.9 test the eliminated inequalities. The 152,128 placement classes use polynomial coefficient bounds for unbounded integer cutoffs. None is a discretization argument for the full space of matrices.
* **Degree.** The finite eliminations in B.4 and B.5 are parts of the proof. The verifier additionally checks 101,620 individual cut inequalities and the three degree-four polynomial identities of (B8) at five arguments each. For the descending repairs, the four margins at 180 multiplied by 100 and rounded down are \(204,721,1341,231\). The code checks their positive slopes exactly and tests all 26,112 samples in six small ordered systems. It checks 152,763 two-horizon budgets through \(q=4096\), 3,917 equality calibrations and 13 explicit joins of cycles. The polynomial, slope and trap arguments in the text supply the unbounded ranges.
* **Weighted games.** The tests in C verify explicit laws and analytic lower bounds on the other restricted optimum, as well as primality and the equality identities. The strict separations do not require a floating-point linear program.

### D.3. Closure scorecard

| Question | Outcome |
|---|---|
| Classify deficient rooted covers at \(2q+2\) | Exact graph generation theorem A.1, with an integer determinant filter and possible multiple presentations. |
| Decide P97 (7.2) | The prior endpoint \(q=2\) passes. Exact elimination (A9), rank and energy exclusion (A11), the strict majority obstruction (A14) and the tested block classes go further. Arbitrary real symmetric and Hermitian blocks at \(q>2\) remain unresolved. No finite breach was found. |
| Raise the universal \(Q_1\) order bound | Still \(2q+1\). At the next order the complement of A.1, generator 2 and the applicable subclasses of A.2 pass. No general result on all of generators 1 and 3. |
| Several shared sites | Matrix inequality (A3), sharp two-load optimization under its stated constraints, and new arbitrary-order graph families. The stronger trace cap fails exactly. Optimality among all possible operator bounds is open. |
| Fixed and variable degree windows | Equation (1) and (B11) hold with unrestricted indegrees. Full positive-ball growth through the half radius is sharp at \(d=q\) for \(q\ge180\). The order bound goes three degrees farther. No optimal fixed strip or universal window \(d\le2q+1\) is claimed. |
| Constructive weighted certificates | P and V have exact positive equality tests and opposite strict separations for all \(q\) from one another, uniform play and both specified P103 tests. The older unrestricted existential tests are not separated. |
| Overall status | No unrestricted all-\(q\) CH theorem, weighted CH theorem, universal \(Q_1\) theorem or disproof. The new arguments are mathematical proofs with exact finite checks. No new Lean formalization is claimed. |

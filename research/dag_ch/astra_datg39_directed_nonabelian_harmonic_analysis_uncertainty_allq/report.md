# Directed Fourier analysis and the first defect of transitive digraphs

*DATG 39 · Finite actions, homogeneous kernels and short return exclusion*

## Abstract

Short return exclusion forces many distinct nonzero eigenvalues even for a weighted step distribution. At the sharp order it forces **every** Fourier block of a Cayley adjacency to be invertible. We prove the latter by classifying finite vertex-transitive digraphs up to the first possible departure from an interval tower. The threshold for positive degree and cutoff \(q>2\) is exactly \(q-2\) units of order defect. The proof uses two intersection arguments and works without commutativity. It gives an exact fourth-moment recurrence with a change of extremal direction.

For several orbits the trivial isotypic space carries an exact rational game. We give product-set and operator criteria for this game, including the two-orbit theorem for Abelian actions and a two-orbit theorem on connected compact groups. We construct, for each cutoff, strong free non-Abelian actions for which even simultaneous orthogonal equivalence on every Fourier block fails to determine the value. General weighted Caccetta–Häggkvist remains open.

## 1. Conventions and inputs

Fix an integer \(q\ge2\). A tight graph has constant positive outdegree \(d\) and order \(qd+1\). Finite digraphs have positive order, binary adjacency \(A_{xy}=1_{x\to y}\) and no loops. Write \(O(x),I(x)\) for the open successor and predecessor sets. The condition **QFree(\(q\))** excludes positive closed walks of lengths at most \(q\), equivalently cycles in this range by taking a shortest closed subwalk. Put
\[
 M=I+qA,\qquad
 v_q=\max_{w\in\Delta}\min_x(Mw)_x
     =\min_{p\in\Delta}\max_y(M^\top p)_y .
\]
Here \(\Delta\) is the probability simplex and we use finite minimax. Weighted CH on this graph means \(v_q\le1\). Uniform \(w\) then gives the literal bound \(n\ge1+q\delta^+\). A cover \(Mx\ge\mathbf1\) and a packing \(M^\top y\le\mathbf1\), both nonnegative of the same mass \(b>0\), certify value \(1/b\).

Write \(I(m,r)\) for the graph on \(C_m=\mathbb Z/m\mathbb Z\) with increments \(1,\ldots,r\). In \(D[F]\) replace every vertex by \(F\) and every arc by the complete directed join. Write \(E_t\) for \(t\) independent vertices. A walk using a join projects, on deleting stationary steps, to a walk in \(D\). This proves preservation of short return exclusion. For a group we use right steps, so a Cayley mask \(S\) is admissible precisely when \(1\notin S^j\) for \(1\le j\le q\).

We use three established inputs.

* In a transitive admissible graph of degree \(d\), every successive closed ball through radius \(q\) gains at least \(d\) points. This is [Pillar 2, Theorem 3](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md), also covered by the stronger symmetries in [Pillar 17, §4](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md). Both degrees equal \(d\), so \(v_q=(1+qd)/n\).
* If \(1\) has just one expression in a product \(UV\) of finite sets then \(|UV|\ge |U|+|V|-1\). We use the [Scherk–Kemperman inequality](https://arxiv.org/abs/math/0603469) as in [Pillar 8, §4](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). A frequent application adjoins the identity to each factor. A second expression would concatenate to a forbidden return.
* For an invariant homogeneous kernel with values in \([0,1]\) and vanishing cycle integrals through \(q\) starting at length two, the support density is at most \(1/q\) by [Pillar 26, Theorem 2](../astra_datg26_continuum_extremizer_u0_and_variational_allq_strike/report.md). We leave its connected stability theorem unchanged.

The finite Abelian tight classification for \(q>2\) was given in [Wave 10, Theorem 3.1](../neon_wave10_abelian_l02_allq/report.md). We start with an inverse theorem on arbitrary transitive actions. It supplies the spectral data for the rest of the paper.

## 2. The first defect

**Theorem 1 (transitive inverse theorem).** Let \(D\) be vertex-transitive, admissible, of positive degree \(d\), and put \(\delta=n-qd-1\). At \(q=2,\delta=0\) the graphs are exactly the vertex-transitive tournaments. For \(q>2\) and \(0\le\delta<q-2\) the exact list, up to isomorphism, is
\[
 I(qr_1+1,r_1)[\,\cdots[\,I(qr_s+c,r_s)[E_t]\,]\cdots\,],
 \qquad s\ge1,\quad r_i,c,t\ge1,\quad ct=1+\delta.                 \tag{1}
\]
At zero defect all layers are tight intervals. The decomposition can be taken invariant under any prescribed transitive action, with cyclic rotation action on each interval in its respective setwise stabilizer.

**Proof.** At \(q=2\), orientation and the edge count suffice. Assume \(q>2\). Use induction on order. A terminal strong component has size at least \(1+qd\), since each component is transitive under its stabilizer and all vertices have degree \(d\). All components are translates. Hence there is only one since \(n<2(1+qd)\). Degree one gives a single cycle.

Let \(\Gamma U=U\cup O(U)\), \(\partial U=\Gamma U\setminus U\). Minimize \(b(U)=|\partial U|\) over nonempty sets with \(\Gamma U\ne V\), writing \(\kappa\) for the minimum and calling minimizers fragments. Reversal gives the same minimum, since \(V\setminus\Gamma U\) has reverse boundary contained in \(\partial U\) and reverse exterior containing \(U\). A fragment's exterior is thus a reverse fragment. The same argument works requiring both shores to have size at least two. We use
\[
 b(U\cup Z)+b(U\cap Z)\le b(U)+b(Z),                              \tag{2}
\]
immediate from preservation of unions. These are the two-shore conventions of [Pillar 4, §2.3](../astra_datg4_beyond_hamidoune_submodular_isoperimetry_allq/report.md). Singletons give \(\kappa\le d\). Reversal is harmless since negating each cyclic coordinate reverses the resulting tower.

**A small cut.** If \(\kappa<d\), take a smallest fragment over both directions, in the forward direction after reversal if needed. Its order \(h\) satisfies \(2h+\kappa\le n\), and \(h>1\). Its translates by the prescribed group are equal or disjoint. Indeed a nonempty intersection expands by at least \(\kappa\), leaving the expanded union of size at most \(2h+\kappa-1<n\). Now (2) forces the intersection to be a fragment. Minimality proves the assertion.

The translates partition \(V\) into cells. Every vertex is in the same number of cell boundaries, namely \((n/h)\kappa/n\). Thus \(\kappa=kh\). The cell stabilizer acts transitively within its cell, so the internal degree \(a\) satisfies \(qa+1\le h\). A vertex misses \(e=kh-(d-a)\) of its cell's boundary points. Hence \(0\le e<a\), \(h\ge q+1\), and
\[
 h\ \big|\ q(a-e)+1+\delta,\qquad 0<q(a-e)+1+\delta\le h+\delta<2h .
\]
Consequently \(h=q(a-e)+1+\delta\) and \(qe\le\delta\), so \(e=0\).

Join two cells in the quotient when any corresponding arc exists. All vertices of the first cell reach the same external targets. A cycle in the quotient lifts by choosing, in each cell, any head reached from the preceding cell. Thus the quotient is admissible and transitive. Its order is \(qk+1\) and its degree at least \(k\). The transitive bound forces degree \(k\), so all joins are complete. Strong connectivity gives \(k>0\). The quotient is tight and the cell has defect \(\delta\). Induction on both proves (1) in this case.

**Full connectivity.** Suppose \(\kappa=d\), \(d\ge2\). In the \(q\) ball increments the total excess over \(d\) is at most \(\delta\). Some increment from \(F_j(u)=\Gamma^j\{u\}\) to \(F_{j+1}(u)\), \(1\le j\le q-2\), is exactly \(d\). Ball sizes are the same at every root and in reverse, by counting ordered pairs within distance \(j\). The exterior of \(F_j(u)\) contains \(I(u)\), so has size at least two. We have a fragment with both shores of size at least two.

Choose a smallest such fragment \(U\) over both orientations, of order \(b\), and orient forward accordingly. Then \(b\le n-|F_j(u)|-d\) by the exterior observation. If \(b\ge3\), deleting any vertex leaves the expanded set unchanged. Otherwise its boundary would be at most \(d\), giving a smaller fragment with both shores large. Thus every vertex of \(U\) has an internal predecessor. Choose an internal arc \(u\to v\). Now \(F=F_j(u)\) meets \(U\) in at least two vertices and
\[
 |\Gamma(U\cup F)|\le b+|F|+d-2\le n-2
\]
by expanding the intersection. Equation (2) and minimality give \(U\subseteq F\). This is impossible since \(F\) avoids \(I(u)\). Hence \(b=2\).

A nonadjacent fragment pair has identical open successor sets. If there is such a pair, partition into classes of out-twins of size \(t>1\). They are independent and have identical external lists in each class. As above the nonempty-join quotient is transitive and admissible, of degree \(l\ge d/t\). Then
\[
 1+\delta=n-qd\ge t+q(tl-d).
\]
Thus \(tl=d\), every join is complete, and the quotient has defect \((1+\delta)/t-1\). Induction gives (1), multiplying the bottom independent size by \(t\).

Otherwise there is an adjacent fragment pair. Mark every arc \(u\to v\) whose pair has boundary \(d\). Equivalently \(O(u)\subseteq\Gamma\{v\}\), since the closed rows have union of size \(d+2\) and \(u\notin\Gamma\{v\}\). Two marked successors would point to each other. Transitivity therefore gives one marked successor and one marked predecessor at every vertex. The marked cycles form invariant cells. Along each cycle the lists of targets outside the cycle increase by inclusion, hence coincide. If a cycle has length \(h<n\), its exterior after expansion is nonempty since \(h\le n/2\) and \(d<n/2\). Its boundary is at most \(d-1\), a contradiction. There is a single cycle. In its cyclic order the inclusion forces every offset \(i>1\) in a row to give offset \(i-1\) in the next row. Transitivity preserves the marked successor and acts by all rotations. Thus the offsets form the prefix \(1,\ldots,d\).

In an interval the first successor is intrinsic by this same inclusion (or by degree one), so its automorphisms are rotations. Pull back invariant partitions from the quotient and transport invariant cell partitions by translates. This is well defined because the cell stabilizer preserves them. Conversely the towers are transitive by rotations and independent permutations, and admissible by step sums and projection. The order minus \(q\) times the degree stays unchanged under adding a tight outer layer and equals \(ct\) at the bottom. \(\square\)

**Labelled classification.** In a Cayley graph the cell containing the identity is a subgroup, because every translate by a member stabilizes the cell. At the outer interval the action on cells is by rotations and is transitive, so the cell is the kernel of a surjection to the cyclic rotation group. Repeat inside that subgroup. Thus in (1) there is a chain
\[
 G=G_0\triangleright G_1\triangleright\cdots\triangleright G_s,\qquad |G_s|=t
\]
with each quotient cyclic of the indicated order, and \(S\) is the union of the inverse images of the prefixes under the respective maps on \(G_{i-1}\). Only consecutive normality is needed. Conversely these masks give (1) by taking coset coordinates recursively. In particular every tight group at \(q>2\) is solvable. At \(q=2\) tightness says exactly that the group has odd order and the mask chooses one element of each nonidentity inverse pair.

**Sharpness.** For prime order there is no proper layer, and below threshold the set is a dilated prefix. At
\[
 n=q(d+1)-1,\qquad S=\{1,\ldots,d-1,d+1\}\subset C_n,\quad d\ge2,\quad q>2,
\]
the greatest padded \(q\)-sum is \(n+1\) and a drop by one is impossible. The second closed ball has size \(2d+2\), since the sums cover \(0,\ldots,2d+2\) except \(2d+1\). Every tower of the indicated type has second ball size \(1+2d\), by counting the \(2r\) whole external cells and then the internal ball. This proves sharpness, also whenever \(n\) is prime. Non-Abelian examples at the threshold arise by putting this example inside a tight outer interval on a semidirect product. Take \(b=q+1\), and choose the cyclic inner modulus \(n=q(d+1)-1\) with a prime divisor \(\ell\equiv1\bmod b\) coprime to \(q\) and \(\ell^2\nmid n\). For example, take a prime divisor of the cyclotomic value \(\Phi_b(bq)\). It is coprime to \(bq\) since \(\Phi_b(0)=1\), and \(bq\) has order \(b\) modulo that prime because \(X^b-1\) has no repeated roots there. Now arrange \(q(d+1)-1\equiv\ell\pmod{\ell^2}\). Act by an order-\(b\) unit on the \(\ell\) factor and trivially on the rest. The excess in the second ball persists.

### 2.1. What survives on a disconnected compact group

Here is an exact consequence at finite quotient scales. Let \(K\) be an open normal subgroup of index \(b>1\) in a compact group. Let \(S\) be an admissible Haar support, in the cycle-integral sense of §1. Use normalized conditional Haar masses in the fibers over \(G/K\). Write \(U\) for the full fibers (mass one) and \(R\) for the remaining occupied fibers (masses \(a_z\) strictly between zero and one). Then
\[
 b(1-qm(S))=b-1-q|U|+1-q\sum_{z\in R}a_z .                      \tag{2a}
\]
The quotient full-fiber mask is admissible. Indeed a quotient return of length at least two using full fibers lifts with positive cycle integral by choosing the increments conditionally uniformly subject to the product constraint. Each individual increment is uniform in its prescribed fiber. A full identity fiber is already impossible by the reciprocal test. The same reasoning excludes a quotient return of length at least two using just one partially occupied letter and otherwise full letters.

Suppose \(b=q|U|+1\). Every occupied nonfull fiber lies over the identity. To prove this, the transitive ball bound and avoidance give
\[
            (\{1\}\cup U)^{q-1}=(G/K)\setminus U^{-1}.
\]
For any nonidentity \(z\notin U\) this represents \(z^{-1}\) by a positive word of length at most \(q-1\) in full letters, which proves the claim. Thus the only remaining support is an admissible support in \(K\), and (2a) becomes
\[
                    1-qm_G(S)=(1-qm_K(S\cap K))/b .
\]
The converse follows by projecting a cycle using external letters and deleting pauses. A mask pulled back wholly from a finite quotient has gap at least \(1/b\) in this normalization. In particular it cannot realize continuum equality.

This gives a classification on any prescribed descending chain of open subgroups, each normal in its predecessor, along which the full fibers are tight at every step and the indices have divergent product. Up to null sets the support reads the first nonidentity digit, with an arbitrary labelled tight finite mask at that digit as in Theorem 1. Necessity follows by recursion, since the residual intersection has measure zero. Conversely any positive-length cycle of at most \(q\) steps with some increment exiting the residual group fails at its first nontrivial quotient, and the telescoping densities give \(m(S)=1/q\). The same statements concern an extremal \([0,1]\)-valued kernel because equality of integral and support mass forces its indicator. We do not assume that an arbitrary disconnected extremizer has such a chain.

## 3. Fourier operators and the order on the trivial summand

**Theorem 2 (homogeneous blocks and the game).** Write the orbits of a finite automorphism group as \(G/H_i\), with basepoints \(o_i\), sizes \(n_i=N/h_i\), where \(N=|G|\) and \(h_i=|H_i|\). Put
\[
 S_{ij}=\{s:o_i\to so_j\},\quad H_iS_{ij}H_j=S_{ij},\quad
 a_{ij}=|S_{ij}|/h_j,\quad \alpha_{ij}=a_{ij}/n_j .
\]
Every such bi-invariant mask array defines an invariant relation. Simplicity requires \(S_{ii}\cap H_i=\varnothing\). For each unitary irrep \(\pi\) of degree \(d_\pi\), set \(V_i=V_\pi^{H_i}\). On \(\bigoplus_i V_i\) form
\[
 B_{\pi,ij}=(h_i h_j)^{-1/2}\sum_{s\in S_{ij}}\pi(s)|_{V_j}.
\]
Then
\[
 A\simeq\bigoplus_\pi I_{d_\pi}\otimes B_\pi,\quad
 M\simeq\bigoplus_\pi I_{d_\pi}\otimes(I+qB_\pi),\quad
 \det(zI-M)=\prod_\pi\det((z-1)I-qB_\pi)^{d_\pi},
 \qquad \operatorname{tr}A^j=\sum_\pi d_\pi\operatorname{tr} B_\pi^j. \tag{3}
\]
The equivalences are unitary. Admissibility is precisely vanishing of the last sums for \(1\le j\le q\). Equivalently every mask product along a closed orbit word of these lengths misses the identity.

The exact quotient game is
\[
 Q_{ij}=\delta_{ij}/n_j+q\alpha_{ij},\qquad v_q(D)=v(Q).
                                                                    \tag{4}
\]
Here \(v(Q)\) uses the same row-minimizing convention. With \(L=\operatorname{diag}(\sqrt{n_i})\), \(Q=L^{-1}(I+qB_{\rm triv})L^{-1}\).

**Proof.** A matrix coefficient on cell \(i\) has form
\(\sqrt{d_\pi/n_i}\langle u,\pi(g)v_i\rangle\) at \(go_i\), with the inner product linear in its second variable. Schur orthogonality and the regular representation decomposition give an orthonormal basis by taking orthonormal \(u\)'s and fixed vectors \(v_i\). Equivalently average the right coordinate of Peter–Weyl over \(H_i\). Summing targets divides the mask sum by \(h_j\). The basis normalization contributes \(\sqrt{n_i/n_j}\), giving the claimed block. Left invariance ensures its range lies in \(V_i\). This proves (3), including all shifts and all adjoint words. A trace counts walks without signs. A product returning to \(H_i\) can be adjusted to the identity using right invariance of its last mask.

Average any column law over the action. Each orbit total stays fixed and the least score cannot decrease. The averaged law is uniform in each cell, giving (4). The row statement follows by averaging as well. Rational coefficients give rational optimal laws by finite linear programming. For one regular orbit (3) is the usual \(\sum_s\pi(s)\) formula. With several free orbits it specializes to the voltage blocks of [Pillar 8, §2](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). \(\square\)

**Which compressions preserve value?** An arbitrary partition with averaging projection \(P\) gives a game by restricting both players to cellwise uniform laws. It always preserves value if \(PM=MP\), equivalently all row and column sums within each rectangular block are constant. In fact \(\min MPw=\min PMw\ge\min Mw\), and similarly for rows. For any partition and compressed value \(b\), exact equality of values is equivalent to feasibility of
\[
 Mw\ge b\mathbf1,\qquad M^\top p\le b\mathbf1,\qquad w,p\in\Delta .
\]
A sharper test for the existence of **a lift on both sides** is feasibility with \(Pw=w,Pp=p\). For a given compressed optimal pair the two uncompressed residuals must have the indicated signs for that pair to lift. In particular on a cell with binding average they must vanish pointwise. This detects precisely the information lost by averaging there. Even coarsening to one cell can err in either direction. A single arc has value one and average \((q+2)/4\), above one for \(q>2\). A graph with one sink and \(m\) sources each hitting just that sink has value one and average \((m+1+qm)/(m+1)^2<1\) for \(m>q\). At \(q=2\) no one-cell average can exceed one by orientation.

A generator-labelled Schreier operator needs a convention. On \(G/H\) the operator \(\sum c_s f(s^{-1}x)\) acts on the representation coordinate, giving the matrices \(\sum c_s\pi(s)\) with multiplicities \(\dim V_\pi^H\) in the permutation representation. This follows by decomposing that representation, with duals reindexed if necessary. Coincident edges count with multiplicity. Erasing repetitions can change the operator. Such a generator sum need not commute with the group, so (4) requires a separate symmetry or partition check.

**Compact version.** On finitely many compact homogeneous spaces take Haar probabilities within the cells, and pay kernel \(q f_{ij}(g^{-1}h)\) for \(0\le f_{ij}\le1\) bi-invariant under the respective stabilizers. One may add a payoff of one at a coincident point. Against probability densities the essential lower score has exactly the game (4), with \(\alpha_{ij}=\int f_{ij}\) and \(1/n_i=0\) on infinite orbits. Integrating scores in a cell gives an upper bound and constant densities attain it. Haar averaging is valid also for the dual. On the direct sum of cell \(L^2\)'s the integral operator has blocks \(\int f_{ij}(s)\pi(s)\,ds\) on fixed vectors, by the same coefficient calculation. The kernel part is Hilbert–Schmidt, so the trace formula holds for powers \(j\ge2\) by Hilbert–Schmidt approximation and trace-norm convergence of products. An ordinary infinite determinant or a trace at length one is not implied. The finite game is rational for finite binary inputs. Haar densities can be irrational.

There is nevertheless a canonical regularized shift. Let \(T\) denote the integral operator, \(B_\pi\) its Haar blocks. For the operator shift \(I+qT\), with \(z\ne1\) and \(t=q/(z-1)\), remove the scalar \((z-1)I\) from the pencil and use
\[
 \det{}_2(I-tT)=\prod_\pi\big[\det(I-tB_\pi)
                      \exp(t\operatorname{tr}B_\pi)\big]^{d_\pi}.
\]
Indeed the squared moduli of all eigenvalues of the finite blocks with repetitions sum to at most \(\|T\|_{\rm HS}^2\). The factors \((1-t\lambda)e^{t\lambda}\) thus converge as a product uniformly on compact \(t\)-sets after discarding zero eigenvalues. Near zero its logarithm is \(-\sum_{j\ge2}t^j\operatorname{tr}(T^j)/j\), by absolute convergence. This analytic identity concerns the identity **operator**. The point-coincidence kernel contributes zero on an infinite orbit in the game.

## 4. Two orbits and product growth

Call \(i\to j\), \(i\ne j\), **heavy** if \(q\alpha_{ij}>1\). Diagonal entries in (4) are at most one by transitivity. With two cells let \(D_i=1-Q_{ii}\), \(u=Q_{12}-1,\ v=Q_{21}-1\). Failure is exactly
\[
 u,v>0,\qquad uv>D_1D_2.                                         \tag{5}
\]
Indeed both strict row inequalities require positive cell masses and say \(uw_2>D_1w_1,\ vw_1>D_2w_2\). The open interval for their ratio is nonempty exactly under (5), including zero deficits by continuity or direct inspection.

**Theorem 3 (a two-orbit product criterion).** Every finite admissible graph with two orbits of an Abelian automorphism group satisfies weighted CH. More generally this holds for an arbitrary group when just the two cross masks factor through a common Abelian quotient. There is no such restriction on the internal masks. In both cases, if both directions are heavy,
\[
                     D_1,D_2\ \ge\ (u+v)/2 .                    \tag{6}
\]
It is enough, separately at each of the two cells, that the following test hold, stated at cell 1. Write \(A_0=S_{11}\), \(X=S_{12}\), \(Y=S_{21}\), \(L=H_1\), and \(a,x,y,l\) for their sizes. There must be a nonempty \(B\subseteq XY\), \(LBL=B\), and subgroup \(H\) with \(BH=B\), such that, writing \(h=|H|,\ N/h=n=qm+t,\ 0\le t<q,\ |B|=ph\),
\[
           (p+1)h\ge x+y,\qquad p\ge2m+1.                       \tag{7}
\]
The left-periodic version follows by reversing the relation and inverting the masks. At cell 2 interchange \(X,Y\) and use the corresponding internal data.

**Proof.** Only the heavy case matters. At \(q=2\) it is impossible since \(X\cap Y^{-1}=\varnothing\). Let \(q=2r+\epsilon\), \(\epsilon\in\{0,1\}\), \(q>2\). A letter from \(B\) costs two, a letter from \(A_0\) costs one and a letter from \(L\) is a pause. Nonempty positive-cost words of total cost at most \(q\) avoid \(L\), since stabilizer factors may be absorbed in the neighboring letters. Set
\[
 F=L\cup A_0,\qquad T=(F^2\cup B)\setminus L .
\]
When two padded sets \(U,V\) contain \(L\) and \(U\cap V^{-1}=L\), Scherk–Kemperman applied after removing \(L\setminus\{1\}\) from \(U\) gives \(|UV|\ge |U|+|V|-l\). Iteration thus gives
\[
 N\ge l+r|T|+\epsilon a,\qquad ND_1=N-l-qa\ge r(|T|-2a).         \tag{8}
\]

Here is the key growth estimate. Let \(J\supseteq B\) be bi-\(L\)-invariant, with \(FJ\cap L=\varnothing\), and put \(g=|FJ|-|J|\). Apply the padded inequality first to \(F,L\cup J\), then to \(F,F\cup J\). Its hypothesis holds by the avoidance just stated and orientation. This yields
\[
 |A_0\cap FJ|\le g,\qquad
 |F^2\cup FJ|\ge l+2a+|J|-|A_0\cap J|.
\]
As \(B\subseteq FJ\) we obtain
\[
 |T|\ge ph+|F^2\setminus(FJ\cup L)|\ge ph+2a-2g.                 \tag{9}
\]
In particular this argument needs no normality of the period.

Take \(J_i=F^i B\), \(0\le i\le q-2\). They are nested and right \(H\)-periodic. All avoid the identity, hence miss \(H\). Some increment is at most \(mh\), since otherwise
\[
 n-1\ge p+(q-2)(m+1)\ge qm+q-1>n-1 .
\]
Equations (8)–(9) give \(ND_1\ge rh(p-2m)\). For even \(q\), iteration on \(L\cup B\) gives \(rp\le n-1\) because the positive part is right periodic and misses \(H\). Thus \(p=2m+1,\ t\ge r+1\), and
\[
 N(u+v)/2\le h(q(p+1)/2-n)=h(q-t)\le rh.
\]
For odd \(q\) also take \(J=\bigcup_{i=1}^r B^i\). Then \(|J|\ge rph\) by the padded inequality, and \(FJ\) still misses \(H\), so \(g\le h(n-1-rp)\). Put \(w=qp-2n\). Applying (9) again gives
\[
 ND_1\ge rh\max(1,w+2)\ge h(w+q)/2\ge N(u+v)/2 .
\]
The middle inequality follows on the two sides of \(w=-1\) since \(q=2r+1\). This proves (6) and excludes (5).

Finally, in an Abelian quotient take the full period of the sum of the two projected masks, pull it back to \(H\), and take \(B=XY\). The [Kneser inequality](https://arxiv.org/abs/1303.3539) gives \(p\ge |XH|/h+|YH|/h-1\). Both terms before subtraction are at least \(m+1\) by heaviness. This proves (7) and works in reverse order as well. \(\square\)

**Two further non-Abelian applications.** The choice \(H=\{1\}\) works whenever each of \(XY,YX\) has size at least \(x+y-1\). Indeed heaviness gives \(x,y\ge\lfloor N/q\rfloor+1\). There is also a reduction using element orders. Suppose a proper Abelian subgroup \(K\le G\) contains every element of order greater than \(\lfloor q/2\rfloor\). Then weighted CH holds for two orbits without any hypothesis on the two cross masks. The following slightly more general proof clarifies why.

Assume both masks nonempty, since otherwise (5) suffices. Rechoose the second basepoint to make \(1\in X\). Every letter of \(S_{11}\) or \(S_{22}\) has order greater than \(q\), and every letter of \(XY\) or \(YX\) has order greater than \(\lfloor q/2\rfloor\), by repeating its witnessing walk. It suffices that these four sets be contained in an Abelian subgroup \(K\) in the new coordinates. Indeed \(Y\subset XY\subset K\), and multiplication by any fixed element of \(Y\) shows \(X\subset K\). Also both stabilizers lie in \(K\) by invariance of \(X\) and \(1\in X\). The graph splits over left cosets of \(K\) into copies of an admissible two-orbit graph for \(K\). Apply Theorem 3 in each copy, using its own weight total. This includes generalized dihedral actions as soon as the order test excludes involutions outside the Abelian part.

**Sharpness.** On \(C_{\lfloor q/2\rfloor+1}\times C_{q+1}\) in each cell use the internal step \((0,1)\), and take the two cross masks to be full fibers over \(0,1\) respectively. A walk using cross steps must use at least \(2(\lfloor q/2\rfloor+1)\) of them to return. Internal returns take \(q+1\) steps. The value by (4) is \((q+1)/(2(\lfloor q/2\rfloor+1))\), and (6) binds with both directions heavy for odd \(q\). At every cutoff two orbits also allow equality. Take two directed \(q+1\)-cycles and all arcs from the first to the second. Uniform play in the second cycle certifies value one on both sides.

## 5. Compact actions and many orbits

**Theorem 4.** In the compact game of §3 assume the support has zero cycle integrals through \(q\) from length two, and finite cells have no loops. The two-orbit conclusion holds on compact Abelian groups and on connected compact groups. For a connected compact group it holds for any \(2\le k\le q\) satisfying
\[
 (k-1)\max_{2\le j\le k}\frac{q\bmod j}{j\lfloor q/j\rfloor}\le1, \tag{10}
\]
in particular for \(q\ge k(k-1)\), \(k\ge2\). The connected proof also applies to larger systems whenever every simple heavy cycle has length at most \(q\) and the corresponding cycle test below holds.

**Proof.** Work with binary supports by monotonicity, lifting all masks to \(G\). The integral for a cyclic list of masks \(S_1,\ldots,S_j\) is the convolution of their indicators at the identity, by successive changes of variables. We explain the passage from essential avoidance to pointwise avoidance. On a compact group there are arbitrarily small symmetric conjugation-invariant open neighborhoods of the identity, by uniform continuity of conjugation on the compact parameter space. Averages over these neighborhoods converge to the identity in \(L^1\) by continuity of translations. Choose a sequence with summable errors simultaneously for the finitely many masks. For each mask retain its points at which these averages converge to one. This removes only null sets, by summability. The sets can be taken bi-invariant under the corresponding stabilizers, since the averaging preserves this invariance.

No retained word around a cycle of length at least two has product one. Indeed, if \(a,b\) are its last two letters, the convolution of their masks is positive at \(ab\). On \(aU\) the two membership tests at \(x,x^{-1}ab\) both have relative mass tending to one, by invariance and symmetry of \(U\). The convolution is continuous by \(L^2\) translation continuity. Every neighborhood of each preceding retained letter has positive mask mass, so integrating over small neighborhoods gives a positive cycle integral. The identity itself cannot be retained in a diagonal mask by the same argument with two copies. By inner regularity take compact subsets of the retained sets of arbitrarily close measure, saturating under the two stabilizers. Completed Haar measurable sets may first be replaced by Borel representatives on the orbit pairs. The argument uses only finitely many \(L^1\) functions and applies without a countable base.

For compact Abelian \(G\), separate the finitely many compact forbidden product sets from the identity by a finite list of continuous characters. This is possible by character separation and compactness. Include coordinates realizing all finite orbit quotients, using their characters. The image \(K\) is a closed subgroup of a finite torus and hence a finite Abelian group times a torus, by the structure theorem for compact Abelian Lie groups. The image masks have measure at least their original measure by Haar pushforward. Enlarge them to open neighborhoods preserving all finitely many avoidances, by compactness and continuity. They can be kept invariant under the image stabilizers by first choosing neighborhoods of the compact saturated sets and then using the quotient topology. In particular finite orbit cells retain their quotient maps.

The finite subgroups given by the finite factor times equal grids of increasing mesh resolution on the torus converge in uniform law to Haar, by Riemann sums. Open masks therefore have limiting lower densities at least their Haar masses. Take the finite orbit spaces of each grid group modulo the intersections with the image stabilizers. The finite-index quotients are fully reached eventually since each of their open fibers has positive mass. For an infinite original orbit the desired diagonal correction is zero, so any extra finite diagonal only helps the upper bound. Theorem 3 now applies. Monotonicity and continuity of the finite game, followed by letting the compact approximation errors tend to zero, give the claim.

For connected \(G\) the only finite orbits are singletons. A singleton has no internal steps and cannot occur on any heavy cycle of length \(\le q\), since either incident nonempty cross mask there is all of \(G\), forcing a positive return. For infinite cells write \(D_i=1-q\alpha_{ii}\ge0\). We use [Kemperman's connected product inequality](https://arxiv.org/abs/2307.03066), \(m(UV)\ge\min(1,m(U)+m(V))\) for nonempty compact sets. A list of at least two such sets missing the identity in its product has total mass at most one when each has positive measure. Multiply all but the last and use disjointness from its inverse. Pass to the support by the compact approximation above.

Let \(C\) be a simple heavy cycle of length \(j\le q\). Write \(q=rj+s,\ 0\le s<j\), and \(u_{ij}=q\alpha_{ij}-1\) on its edges. Repeat \(C\) exactly \(r\) times and insert \(s\) internal steps at any vertex \(i\) with positive internal density. For zero density omit the insertions. The preceding mass inequality gives
\[
                 r\sum_{e\in C}u_e\le s\min_{i\in C}D_i.          \tag{11}
\]
Thus all deficits on such a cycle are positive. If every row beats one at a probability vector, we may perturb to a positive vector \(w\). Dropping nonpositive off-diagonal terms gives \(\sum_{j:\,i\to j\ {\rm heavy}} u_{ij} w_j>D_iw_i\). Follow a largest summand in each row until a cycle forms. If \(b_i\) counts heavy successors, multiplication on the cycle gives \(\prod_{i\to j} u_{ij}/D_i>1/\prod_i b_i\). By (11) and arithmetic–geometric means the left side is at most \((s/(rj))^j\). Hence it suffices on each cycle that \((\prod b_i)^{1/j}s\le rj\). This proves (10), including the two-orbit case. \(\square\)

**Arbitrary finite orbit counts.** Two complementary criteria make the role of nontrivial modes explicit.

1. For any number of orbits, suppose the graph on cells recording nonempty **external** joins is admissible and has weighted CH. Then \(Q\) is dominated by its game matrix. In particular one may take any transitive admissible pattern, or one of its substitutions with certified pieces, and choose arbitrary invariant subrelations on its joins. More generally refine into normal-subgroup orbits. If the nonempty external joins of these finer cells form a certified admissible pattern the same argument works, since the interiors are transitive. This permits unrelated masks within allowed joins.
2. On cell probabilities let \(T_{ij}\) be the integral operator of a binary cross block (matrix \(A_{ij}/n_j\) on values in the finite case). Remove its constant mode to give \(C_{ij}\) and put \(\rho_{ij}=\|C_{ij}\|_{\rm op}\), \(h_{ij}=\|C_{ij}\|_{\rm HS}=\sqrt{\alpha_{ij}(1-\alpha_{ij})}\). On a simple cycle of length \(j\), put \(r=\lfloor q/j\rfloor\). If \(rj\ge2\), let \(W\) be the repeated word. For any two distinct **positions** \(a,b\) of \(W\) one necessarily has
\[
               \prod_{e\in W}\alpha_e
             \le h_a h_b\prod_{e\in W\setminus\{a,b\}}\rho_e .    \tag{12}
\]
Indeed the product trace is zero, its constant term is the left side and the remaining trace is bounded by splitting at two Hilbert–Schmidt factors and applying Cauchy–Schwarz. All cross maps reduce the constants and their orthogonal complements by biregularity. In particular if every potential heavy cycle has length at most \(q\) and would violate (12), the heavy graph is acyclic. A terminal row has entries at most one, proving weighted CH. The test also works with an a priori bound \(\rho_e\le h_e/\sqrt{D}\) if every common nonconstant representation present on the two cells has dimension at least \(D\). Indeed a maximizing singular value is repeated at least \(D\) times by (3). For example, for \(k\le q\) it suffices that \(D^{rj-2}\ge(q-1)^{rj}\) at every possible cycle length \(2\le j\le k\), since \(h_e/\alpha_e<\sqrt{q-1}\) on heavy edges. No independence assumption on different joins enters this argument.

A useful distinction is that (12) quantifies the obstruction to a short cycle of dense joins, whereas (11) estimates how much of the diagonal budget can coexist with such a cycle. Neither inference licenses deleting long directed cycles from an arbitrary quotient.

## 6. Directed uncertainty

Normalize a nonzero nonnegative step function to a probability \(\mu\) on a finite group of order \(N\). Its support of size \(s\) must be admissible. Put \(T=\sum_g\mu(g)R_g\), \(R_g f(x)=f(xg)\), and \(F_\pi=\sum_g\mu(g)\pi(g)\). Let \(\sigma_i\) be the positive singular values of \(T\), with repetitions, and set
\[
 R=\sum_\pi d_\pi\operatorname{rank}F_\pi,\qquad
 E_p=\sum_\pi d_\pi\|F_\pi\|_{S_p}^p=\sum_{i=1}^R\sigma_i^p,\qquad
 L=E_2=N\sum_g\mu(g)^2 .
\]
For \(0<p<1\) the notation means the power sum. The unnormalized indicator has the same rank and its \(p\)-sum is \(s^p E_p\).

**Theorem 5 (support, phase and equality).** There are at least \(q+1\) distinct nonzero eigenvalues. If \(\mathcal A=\{\pi:F_\pi\ne0\}\), then
\[
 \sum_{\pi\in\mathcal A}d_\pi\ \ge\
 \sum_\pi\operatorname{rank}F_\pi\ \ge q+1,\qquad
 R\ge L\ge N/s>q .                                                \tag{13}
\]
In particular the number of active irreps is at least one plus the least \(k\) for which the \(k\) largest nontrivial degrees sum to at least \(q\) **and** their squares sum to at least \(L-1\). For a central kernel at least \(q+1\) irreps are active. This last bound is sharp even on non-Abelian groups.

Equality \(R=q+1\) holds exactly for uniform mass on the inverse image of a generator under a surjection \(G\to C_{q+1}\). For \(0<p\le2\), writing \(a=\lfloor L\rfloor\), and for \(p\ge2\), respectively,
\[
 E_p\ge a+(L-a)^{p/2},\qquad
 E_p\ge 1+\frac{(L-1)^{p/2}}{(R-1)^{p/2-1}} .                    \tag{14}
\]
In addition \(E_p\ge2\) for \(0<p\le q\). If \(\rho\) is the largest nonconstant eigenvalue modulus, then
\[
 1\le (L-1)\rho^{q-2}.
\]
The bounds in (14) are attained simultaneously on the rank extremizers. They are sharp given the singular cap, energy, rank where used, and constant singular direction. We do not assert that these scalar constraints describe the feasible spectra of all groups.

**Proof.** We have a contraction with the constant singular value one. The trace identities give \(\sum_{\lambda\ne0}m_\lambda\lambda^j=0\), \(1\le j\le q\), with distinct bases and positive integral multiplicities. If their number were \(b\le q\), the first \(b\) equations would have invertible coefficient matrix (Vandermonde times a nonsingular diagonal). Each block contributes at most its rank in distinct nonzero eigenvalues. Central blocks are scalar by Schur's lemma. This gives the first assertions. Counting squared row norms proves the identity for \(L\), and the cap, Cauchy–Schwarz and the transitive order bound give (13). The example \(G=C_{q+1}\times K\) with arbitrary non-Abelian \(K\) and a full generator fiber realizes the central bound.

If \(R=q+1\), there are exactly \(q+1\) nonzero eigenvalues with algebraic multiplicities, since the algebraic multiplicity of zero is at least its nullity. Newton identities annul the first \(q\) elementary symmetric functions. Since one is an eigenvalue, the nonzero polynomial is \(z^{q+1}-1\). All \(q+1\) singular values are one, by Schur triangularization and the cap, and equality of squared eigenvalue and singular sums gives normality. The one-eigenspace is simple, so the support generates \(G\) (otherwise coset indicators would be fixed).

Let \(H=\langle st^{-1}:s,t\in\operatorname{supp}\mu\rangle\). The projection \(TT^*\) is an average of right translations by these differences, with strictly positive weights on all of them. Its fixed vectors are exactly the right \(H\)-invariant functions, by equality in the convex norm bound. Hence \([G:H]=R\). The support lies in \(Hg\) for any one supported \(g\), and \(\sum\mu^2=R/N=1/|H|\) forces uniformity there. The projection \(T^*T\) similarly corresponds to \(g^{-1}Hg\). Equality of projections gives equality of subgroups by testing the identity coset. As the support generates, \(H\) is normal and \(G/H\) is cyclic generated by \(gH\). Conversely a uniform generator fiber averages onto the quotient and rotates its \(q+1\) coordinates.

For (14) apply concavity to the variables \(\sigma_i^2\in[0,1]\), moving mass to the endpoints until at most one fractional coordinate remains. For the second inequality use Jensen after removing one unit coordinate. The first bound for \(p<2\) is an infimum if an exact larger positive rank is prescribed. Finally remove one constant eigenvalue in the \(q\)-th trace. The remaining \(q\)-th powers sum to \(-1\). Their absolute sum is at most \((L-1)\rho^{q-2}\) by Schur triangularization and at most \(E_q-1\) by Schatten Hölder on the centered operator. Monotonicity in the exponent gives the stated bounds. \(\square\)

**A phase identity.** Write \(b\) for the algebraic count of nonzero modes, and let \(m\) count eigenvalues equal to one. For each nonzero eigenvalue \(z\) on the unit circle take point mass there, and for \(|z|<1\) take its Poisson probability with density \((1-|z|^2)/|\zeta-z|^2\) against normalized circle measure. Their moments are \(z^j\), by geometric series. Deleting the \(m\) copies of one gives a measure \(\nu\) with
\[
 \int \left|\sum_{j=0}^q c_j\zeta^j\right|^2\,d\nu
       = b\sum |c_j|^2-m\left|\sum c_j\right|^2 .                 \tag{15}
\]
Thus \(b\ge(q+1)m\). The slack is exactly a Fejér integral on taking all coefficients one. Zero slack precludes any interior nonzero mode and restricts the remaining support to the other \((q+1)\)-st roots, each with multiplicity \(m\) by Fourier inversion. This uses only active eigenvalues, in contrast to the fixed-order radius problem in [Pillar 18, Theorem 2.1](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md).

**Entropy.** Put \(P_g=\mu(g)^2/\sum\mu^2\), \(Q_i=\sigma_i^2/L\), using every representation repetition. Then
\[
 H(P)+H(Q)\ge\log N,\qquad H(Q)\ge H_\infty(Q)=\log L>\log q .
\]
Here \(H\) is Shannon entropy with natural logs, \(H_\infty=-\log\max\). To see the first inequality, choose singular bases separately in every block and map a function \(f\) to the diagonal entries of its Fourier matrices in these two bases, repeated \(d_\pi\) times and divided by \(\sqrt N\). This fixed linear map has \(2\to2\) norm at most one by Plancherel and \(1\to\infty\) norm at most \(N^{-1/2}\) by unitarity. Interpolation gives \(p\to p/(p-1)\) norm at most \(N^{1/2-1/p}\) on \(1<p\le2\). For \(f=\mu/\|\mu\|_2\) equality holds at two. Taking left derivatives of logarithms there, using \((\log\|z\|_p)'_{p=2}=-H(|z|^2)/4\) for a unit vector, gives the claim. The cap gives the second claim. Both are equalities at the cyclic-fiber examples except for the strict comparison with \(\log q\).

**Prime and composite refinements.** For Abelian \(G\) of order \(N\), [Meshulam's inequality](https://arxiv.org/abs/math/0312407) gives \(R\ge N(d_1+d_2-s)/(d_1d_2)\) for consecutive divisors bracketing \(s\). At prime order \(p\), [Tao's Chebotarëv theorem](https://arxiv.org/abs/math/0308286) gives \(R\ge p+1-s\). For nonnegative admissible weights the **exact** minimum at each allowed size \(1\le s\le(p-1)/q\) is the next odd integer at least \(p+1-s\). Indeed \(p\) is odd and the nonconstant modes come in conjugate pairs. Set \(k=\lfloor(s-1)/2\rfloor\). Choose \(k\) distinct conjugate pairs of \(p\)-th roots with negative real part, available among the exponents strictly between \(p/4\) and \(3p/4\). Multiply their real quadratic factors \(z^2-2\Re(\zeta)z+1\), multiply also by \(1+z\) if \(s\) is even, and shift by \(z\). All coefficients on \(1,\ldots,s\) are positive. These steps are admissible, and the polynomial has exactly \(2k\) zeros among the \(p\)-th roots. Normalize at one. For the unweighted indicator all modes are active because a nonempty proper binary mask polynomial of degree below \(p\) cannot be a multiple of \(1+z+\cdots+z^{p-1}\).

### Spectral rigidity at small defect

**Theorem 6.** Every tight vertex-transitive adjacency is normal and has least singular value at least \(1/q\). The constant is the best uniform bound. In particular every irrep is active with full matrix rank on a tight Cayley graph. In (1), let \(m=qr_s+c\) and \(b_0=n/(mt)\). The exact nullity is
\[
              b_0\big(m(t-1)+\gcd(m,r_s)-1\big).                 \tag{16}
\]

**Proof.** At the tournament endpoint \(A+A^*=J-I\) and \(AJ=JA\), so the nonconstant spectrum has real part \(-1/2\). For an interval of order \(m\) over a regular child of order \(b\) and degree \(s\), the reducing space of cell constants has matrix \(sI+bI(m,r)\) where the second term uses adjacency. Its complement carries \(m\) copies of the centered child. This proves normality inductively and gives every Schatten sum by summing powers of the following moduli. A nonconstant outer mode at \(z^m=1\) has eigenvalue
\[
                s+b\sum_{j=1}^r z^j .
\]
For \(m=qr+1\), put \(u=z^r\ne1\), so \(z=u^{-q}\) and the sum is \(-1/(1+u+\cdots+u^{q-1})\). Its modulus is strictly larger than \(1/q\). Thus the eigenvalue modulus exceeds \(b/q-s\ge1/q\), since the child obeys \(b\ge qs+1\). With \(b=1,s=0\) take \(u=\exp(2\pi i/m)\) and let \(r\) grow to see sharpness. At the bottom of (1) there are \(m(t-1)\) centered independent directions and exactly \(\gcd(m,r_s)-1\) nonconstant zeros of the geometric sum. These zeros are repeated as in (16). The degree mode is nonzero. Finally (3) transfers invertibility to every block. \(\square\)

Thus if a transitive adjacency is singular at \(q>2\), it must pay the first defect or have the precise terminal divisibility obstruction (16). In the tight Cayley case the raw Schatten \(p\)-sum is at least \(d^p+(N-1)q^{-p}\) for every \(p>0\). The exact recursive spectrum is usually more informative.

## 7. Positivity with the diagonal score retained

The following test uses the zero-return diagonal before taking a trace. It treats a nonsymmetric operator and allows a different polynomial at every vertex. Write \(\operatorname{Herm} Z=(Z+Z^*)/2\).

**Theorem 7 (operator certificate).** On a nonempty union of orbits restrict \(M\) to the principal submatrix, still denoted \(M\), and solve \(Mx=\mathbf1\). Skip the set unless \(x>0\). Write
\[
 W=\sum x_i,\quad e_i=\sqrt{x_i/W},\quad E=ee^*,\quad
 P=\operatorname{diag}(\sqrt x)M\operatorname{diag}(\sqrt x),\quad C=P-E .
\]
Here \(e_i\) denotes a coordinate of a unit vector. One certificate is the existence of \(0\le\lambda\le1\) and complex diagonal \(D_j\), \(2\le j\le q\), with
\[
 \Re D_j\ge0,\qquad \sum_j\Re D_j=(q-1)I,\qquad
 \lambda C^*C+(1-\lambda)CC^*
       +\operatorname{Herm}\sum_{j=2}^q D_j(P^j-E)\succeq0.         \tag{17}
\]
A second certificate replaces the last summand by
\(\operatorname{Herm}\sum_{j=2}^q c_j U_j C^j U_j^*\)
with unitaries \(U_j\), \(\Re c_j\ge0,\ \sum \Re c_j=q-1\).
Either certificate implies \(W\ge1\). If every retained union passes either test, the graph has weighted CH. With constant row and column degrees it suffices to test the whole graph. More generally this suffices if both full equalizers \(M^{-1}\mathbf1,M^{-\top}\mathbf1\) are positive.

**Proof.** The inverse exists since the determinant is one modulo \(q\). Also \(0<x_i\le1\), \(Pe=e\), and
\[
 (P^j)_{ii}=x_i^j\quad(1\le j\le q),\quad
 \|C\|_{\rm HS}^2=\|P\|_{\rm HS}^2-1
       =qW-(q-1)\sum_i x_i^2-1 .
\]
Only holds can contribute to these diagonal entries. The squared norm uses \(M_{ij}^2=qM_{ij}-(q-1)\delta_{ij}\) and \(Mx=\mathbf1\). The trace of the last term in (17) is at most \((q-1)(\sum_i x_i^2-1)\). The other version has the same bound since in a basis beginning with \(e\) the matrices \(P,C\) are upper triangular by blocks with identical lower blocks and first entries one and zero. Thus positive semidefiniteness gives \(0\le q(W-1)\).

For the support assertion suppose the game fails. Minimize total mass of an invariant nonnegative cover with \(Mz\ge\mathbf1\), obtaining mass below one by (4). Take a failing union of orbits minimal under deletion, and there choose an extreme minimizing cover. It must use every cell, since removing zero cells preserves the other inequalities. With \(k\) variables there are only \(k\) row inequalities after compression. All must bind since the nonnegativity constraints are inactive. Its lift is exactly the tested \(x\), a contradiction. In the full equalizer case the primal and dual masses agree by pairing, so the full test suffices. \(\square\)

For (17) the data may be made invariant by group averaging because \(x\) is invariant by uniqueness and the inequality is affine in the multipliers. The finite Bochner test for this invariant Hermitian matrix is precisely positivity on each multiplicity space in (3), including the orbit-constant block. This follows by testing vectors supported in one summand. A useful norm version of the second certificate takes \(\lambda=1/2,\ U_j=I\). It suffices that
\[
                    \sum_{j=2}^q |c_j|\,\|C^{j-2}\|_{\rm op}\le1 .
\]
Indeed \(|\langle v,C^jv\rangle|\le\|C^*v\|\|Cv\|\|C^{j-2}\|\). One may use \(c_q=q-1\) alone, or directly test (17) to retain phase cancellation. These are sufficient tests. Solving all the equalizers is already an exponential decision procedure, so (17) is of interest for uniform analytic certificates on families.

**Relation to the symmetric gap test.** [Pillar 11, Theorems 9–10](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) treat a spectral polynomial and conditional positivity of the symmetric gap. There is also a support version of the latter test with complex phases. Suppose a Hermitian zero-diagonal matrix \(K\) is zero on nonedges in both directions, \(\Re K_{ij}>0\) on adjacent pairs, and \(-K\) is positive semidefinite on contrasts. Nonadjacency is an equivalence relation. In fact for a missing pair \(i,j\), the contrast \(e_i-e_j\) has zero energy. Testing against \(e_k-e_j\) gives \(K_{ik}=K_{jk}\). Conversely for a complete multipartite support the binary symmetric adjacency works, since its negative form on contrasts is the sum of squares of part totals. Equivalently for the real part the entrywise matrices \((\exp(-t\Re K_{ij}))\) are positive semidefinite for every \(t>0\). To see this, center squared distances at one point by the Gram matrix \((D_{io}+D_{jo}-D_{ij})/2\), \(D=\Re K\). It is positive semidefinite by the contrast test. Exponentiate its entries via the nonnegative power series and Schur products, then apply the two diagonal factors. Differentiating on contrasts at zero proves the converse for \(D\). This equivalence concerns the real part alone.

For clarity the finite **weighted** conclusion for that support has the following argument. Work in a sink strong component and normalize its mass to one, the zero-mass case being immediate. A singleton suffices. The endpoint \(q=2\) follows on every orientation by \(w^\top Mw\le1\). If triangles are forbidden, the multipartite argument in [Pillar 11, Theorem 10](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) gives that a nonsingleton sink component is a bipartite tournament with a four-cycle. Thus \(q\le3\). It suffices by monotonicity to bound scores with coefficient three. Let the part masses be \(a,b\), with largest individual masses \(x,y\). If every score exceeded \(a+b\), a predecessor of the first maximum and one of the second would give
\[
 3x<2a-b+y,\qquad 3y<2b-a+x .
\]
Consequently \(8x<5a-b,\ 8y<5b-a\), and
\[
 w^\top(I+3A)w\le ax+by+3ab
 <\tfrac58(a^2+b^2)+\tfrac{22}8ab\le(a+b)^2 .
\]
This contradicts strict improvement. The same support test can be applied on quotient patterns with arbitrary certified children, by §5. Complex phases in the support test alone leave the multipartite restriction in place. The moment test (17) needs no such restriction.

For an example beyond multipartite support take the primitive quadratic walks of [Pillar 18, Theorem 2.5](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md). For fixed prime \(p>q\) and \(d=p^m,\ m>2(q-1)\), that theorem gives centered walk norm at most \(p^{q-1}/\sqrt d\). Thus the full equalizer has
\(\|C\|\le(1+q p^{q-1}\sqrt d)/(1+qd)\).
For \(q>2\) the norm test holds for all sufficiently large \(m\), even with any fixed imaginary part added to \(c_q=q-1\). At the endpoint use \(c_2=1\). These graphs have \(d^{q+1}\) vertices and undirected degree \(2d\), too small for a nonempty regular complete multipartite graph, whose degree is at least half its order. This illustrates the extra class, independently of the transitive proof of CH.

## 8. Uniformity and the information lost by singular values

### 8.1. The fourth moment across tight towers

For the regular adjacency \(A\) of a Cayley set \(S\) of size \(d\) in a group of order \(n\), put
\[
 E(A)=\frac1n\operatorname{tr}((AA^*)^2)=
 \sum_{g\in G}|S\cap gS|^2,\qquad E_0(d)=\frac{2d^3+d}{3}.
\]
The second identity follows by grouping row pairs by their relative displacement. The centered fourth box moment is \(E(A)/n^3-(d/n)^4\), since centering deletes precisely the degree on the constant vector. For \(I(qd+1,d)\) the autocorrelations are \(d\) at zero and \(d-j\) at the two shifts \(\pm j\), \(1\le j<d\), with all other terms zero. This gives \(E_0(d)\).

**Theorem 8 (fourth-moment extremum).** Among tight Cayley sets of a fixed order, the cyclic interval maximizes the centered fourth box moment for \(2\le q<5\) and minimizes it for \(q\ge5\). In the latter range every genuine multilayer tower gives strict inequality. More precisely, in a tight tower the excess \(\Delta=E-E_0\) obeys
\[
 \Delta_{\rm parent}=\Delta_{\rm child}
 +\frac{rbs}{3}\big((q^2-6q+6)s+2(q-3)\big)
\]
for outer interval degree \(r\), child degree \(s\), and child order \(b=qs+1\). Thus equality with the interval in the tower case holds exactly when every added term vanishes.

*Proof.* The outer order is \(m=qr+1\), and the parent degree is \(br+s\). On functions constant on each child the parent adjacency is convolution by \(w=s\delta_0+b1_{[1,r]}\) on \(C_m\). Its orthogonal complement carries \(m\) copies of the child's restriction to functions of mean zero. Both spaces reduce the adjacency, by regularity in both directions. Writing \(E(w)\) for the sum of squared autocorrelations, this gives
\[
 E_{\rm parent}=E_{\rm child}+\frac{E(w)-s^4}{b},\qquad
 E(w)=(s^2+rb^2)^2+2\sum_{j=1}^r\big(bs+(r-j)b^2\big)^2.
\]
Indeed the possible displacements are zero and \(\pm1,\ldots,\pm r\), with no collision modulo \(m\). Expanding the sum of squares and subtracting \(E_0(br+s)-E_0(s)\) yields the recurrence. For \(2\le q<5\) the coefficient of \(s\) in parentheses is negative, and at \(s=1\) the bracket equals \(q(q-4)\le0\). For \(q\ge5\) both coefficients are positive. Iteration proves the assertion in the tower case.

The cutoff allowing every regular tournament needs a separate structural argument. At a vertex \(u\) write \(O,I\) for its out- and in-neighbors. For \(v\in O\), the common outdegree of \(u,v\) is the outdegree of \(v\) in \(O\). For \(v\in I\), the common outdegree equals the common indegree, by regularity, so it equals the indegree of \(v\) in \(I\). For any tournament on \(d\) vertices the sum of squared outdegrees is at most \(\sum_{j=0}^{d-1}j^2\). Indeed the sum of their second binomial coefficients counts transitive triples, with equality in the bound precisely for a transitive tournament. The reversed argument applies to indegrees. Adding the diagonal term gives \(E\le d^2+2\sum_{j<d}j^2=E_0(d)\).

At equality write the two transitive orders as \(a_1,\ldots,a_d\) and \(b_1,\ldots,b_d\). Regularity gives row sums \(i\) and column sums \(d-j+1\) in the incidence matrix of arcs from the first order to the second. These force exactly the entries \(j\le i\), by deleting the full first column and then the empty first row repeatedly. Thus \(u,a_1,\ldots,a_d,b_1,\ldots,b_d\) exhibits the cyclic interval. Any automorphism fixing \(u\) fixes both transitive orders pointwise, so the regular group is cyclic. \(\square\)

### 8.2. All cube orders and a comparison with quadratic steps

For a bipartite array \(C\) the fourth box moment is the average of \(C(x,y)\overline{C(x',y)}C(x',y')\overline{C(x,y')}\). For convolution on any finite group the normalized trace in §8.1 is its value on a centered mask. On an Abelian group this is also \(U^2(f)^4\) for the centered step function. For \(k\ge2\) we use the additive \(U^k\) convention
\[
 \|f\|_{U^k}^{2^k}
   =\mathbb E_{x,h_1,\ldots,h_k}\prod_{\omega\in\{0,1\}^k}
                                   f(x+\omega\cdot h)
\]
for real functions. A matrix alone has two independent arguments. We specify the additive cube on increments for higher orders, avoiding an implicit choice of a higher-arity lift of the matrix.

Here are exact formulas. Let \(S=[1,d]\) in \(C_N,\ N=qd+1\). Alternatively take \(G=C_{q+1}\times\mathbb F_p^2\) with \(p\) any odd prime, \(N=(q+1)p^2\), and \(S=\{(1,t,t^2):t\in\mathbb F_p\}\). The latter example is admissible by the first coordinate and strong since differences span the last two coordinates and the zero parameter supplies the first. Its value is \((1+qp)/N\). In these two cases respectively,
\[
 N^{k+1}\|1_S\|_{U^k}^{2^k}
   =\sum_{j=0}^k {k\choose j}2^j{d\choose j+1},
 \qquad
 N^{k+1}\|1_S\|_{U^k}^{2^k}=p(1+k(p-1)).                         \tag{18}
\]
For the first identity every parallel cube edge has the same signed representative in \([1-d,d-1]\) since \(2d-2<N\). Thus the cube lifts to the integer interval. For given signed increments the available starts number \((d-\sum|h_i|)_+\). Choose the nonzero positions and signs and sum over positive sizes. With \(j\) such positions the number is \({d\choose j+1}\) by adding a positive slack for the start and summing compositions. For the parabola a cube starts at parameter \(t\), and a step has the form \((0,u,2tu+u^2)\). Every two-face forces \(2u_i u_j=0\). At most one increment can be nonzero, which is also sufficient. This proves (18).

The quadratic mask has nonconstant frequency magnitudes \(p\) on pure nontrivial clock characters, zero when the quadratic coefficient vanishes and the linear one does not, and \(\sqrt p\) otherwise. For the last claim square the character sum and group the terms by the difference of their parameters. Every nonzero difference gives a vanishing linear sum. Thus the clock prevents global mixing, even though the other modes have square-root size. The count on the right of (18) works also for the primitive family of Pillar 18 used in §7, with \(p\) there replaced in (18) by \(d\) and \(N=d^{q+1}\). Indeed its first two coordinates are \(x,x^2+1\) over the odd field of size \(d\). The same two-face argument forces at most one parameter change, and identical parameters force identical steps in all other coordinates.

**Exact centered evaluation at any order.** Write \(\alpha=|S|/N,\ b=2^{k-1}\), \(F(j)=(1-\alpha)^j(-\alpha)^{b-j}\). For each list \(h\) of \(k-1\) increments let \(r_T\) be the multiplicity of each distinct translate \(T=S-\omega\cdot h\). Then
\[
 N^{k+1}\|1_S-\alpha\|_{U^k}^{2^k}
 =\sum_h L(h)^2,\qquad L(h)=\sum_x F\left(\sum_{T\ni x}r_T\right). \tag{19}
\]
Indeed averaging the last increment makes the starting points of the two opposite faces independent. For intervals, sort all starts and one-past-ends modulo \(N\) with \(0,N\) as additional cuts. Each successive gap of length \(l\) contributes \(lF(j)\) with the coverage \(j\) at its left endpoint. For either quadratic family start with
\[
 NF(0)+|S|\sum_T(F(r_T)-F(0)).
\]
At each distinct pairwise intersection point \(x\), add
\[
 F\left(\sum_{T\ni x}r_T\right)-F(0)
                   -\sum_{T\ni x}(F(r_T)-F(0)).
\]
There are at most \({b\choose2}\) such points. Distinct translates meet in at most one point, since a nonzero first parameter displacement determines the parameter by a linear equation in the square coordinate, and zero displacement forces identical translates if they meet. This proves the finite evaluation without summing over all starting points. For \(k=2\) simply subtract \(\alpha^4\) from the uncentered power in (18). At higher orders that subtraction alone is invalid.

For the ordinary octahedral box norm of the additive \(k\)-argument kernel \(K(x_1,\ldots,x_k)=f(x_1+\cdots+x_k)\), (18)–(19) apply verbatim. Indeed the base sum and all differences between the two choices of each argument are independent uniform variables. Replacing a plus by a minus only changes the names of variables.

### 8.3. A switch invisible on every representation

For a finite digraph write \(J\) for the all-ones matrix of the relevant size.

**Theorem 9 (equivariant blindness).** For each \(q\ge2\) there are two strong \(q\)-free digraphs with free action of the same non-Abelian group, having different values
\[
             1,\qquad 1-\frac{1-\beta_q}{(q+1)^3}
             \quad (0<\beta_q<1).
\]
Their group-ring adjacencies are conjugate by a rational orthogonal matrix fixing the all-ones vector. At least one higher-dimensional block involves a nonscalar group Fourier coefficient. For each irrep separately the two adjacencies have the same shifted singular values at every complex shift and the same traces of all words in adjacency and its adjoint. The centered fourth box moments agree as well.

*Proof.* First recall the source switch of [Pillar 33, Theorem 8](../astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/report.md). We give the certificates for the part we use. Start with \(B=I(n,2)\), \(n=2q+1\). Add four sources \(s_0,\ldots,s_3\), all hitting 1 and 2, together with the following optional arcs. At heads \(0,3,4\), respectively, the sets of incoming sources are \(\{s_0,s_i\}\), \(i=1,2,3\). The switch replaces each pair by its complement. Write \(H_0,H_1\) for the resulting unswitched and switched adjacencies. No source belongs to an internal cycle. The involution \(U=I_n\oplus(J_4/2-I_4)\) interchanges these matrices by conjugation and fixes the constants.

In the first child, the uniform probability on the core is optimal on both sides with value one. In the switched child set
\[
 R=(I+qB)^{-1},\quad b=q(e_1+e_2),\quad
 a^\top=b^\top R=e_0^\top-e_0^\top R,\quad
 h=\max_i a_i,\quad t=(nh)^{-1},\quad \beta_q=(1+t/n)^{-1}.
\]
The inverse exists since the determinant is one modulo \(q\). The equation \(a^\top(I+qB)=b^\top\) gives \(h\ge q/n\) by the column sums. Take \(a_j=h\). A cover and a packing at unit score are
\[
 x=\mathbf1/n+t R e_j,\qquad y=\mathbf1/n-t a
\]
on the core. Extend \(x\) by zeros and \(y\) by mass \(t\) on \(s_0\) only. Every entry of \(R\) is at least \(-h\) by cyclic symmetry and the formula for \(a\), so both strategies are nonnegative. The core cover scores are \(\mathbf1+t e_j\), and \(b^\top x=2q/n+th=1\) covers all sources. Core packing loads are exactly one since \((I+qB)^\top y+tb=\mathbf1\), and source loads are at most \(t\le1/q\). The common mass is \(1+t/n\), proving the child value \(\beta_q\).

Now put \(m=q+1\), and take the Heisenberg group \(G\) of triples over \(\mathbb Z/m\) with product
\[
       (x,y,z)(a,b,c)=(x+a,y+b,z+c+xb).
\]
Let \(S\) consist of triples whose first nonzero coordinate in the order \((x,z,y)\) equals one. In vertex coordinates \((x,z-xy,y)\), the rule \(g^{-1}h\in S\) advances the first differing coordinate by one and allows arbitrary later coordinates. This follows by computing the third coordinate of \(g^{-1}h\) when the first coordinates agree. The base is therefore the threefold lexicographic power of the directed \(m\)-cycle. It is strong, \(q\)-free, and regular of degree \(d=m^2+m+1\), with \(qd+1=m^3\). Its mask is noncentral. Conjugating \((0,1,0)\) by \((2,0,0)\) gives \((0,1,2)\notin S\). By Fourier inversion some \(\sum_{s\in S}\pi(s)\) is nonscalar.

Replace every base vertex by the same \(H_i\), adding complete joins along base arcs. Any closed walk using a join projects, after removing stationary steps, to a closed base walk. The complete joins give strength. Left translation on the base gives a free action. For each irrep the block is, up to tensor order,
\[
 I_{d_\pi}\otimes H_i+
       \left(\sum_{s\in S}\pi(s)\right)\otimes J_{n+4}.
\]
Conjugation by \(I_{d_\pi}\otimes U\) works simultaneously on both terms. Indeed it works coefficient by coefficient over the rational group ring. This proves the spectral claims since centering also commutes with this conjugation, and the normalized fourth box moment of a real \(N\)-square matrix \(C\) is \(N^{-4}\operatorname{tr}((CC^\top)^2)\).

Finally distribute optimal child probabilities equally over the \(m^3\) children. The complete joins contribute \(qd/m^3\) to every row and column score. The upper and lower certificates agree at \((qd+v_q(H_i))/m^3\), proving the values. \(\square\)

An analogous separation on one transitive Cayley orbit is impossible. Its trivial block specifies the degree and the value is \((1+qd)/|G|\). In the examples the matrix on the trivial isotypic space has multiplicity greater than one. The orthogonal conjugacy loses the positive coordinate cone already there.

## 9. Scope and exact verification

**Scope.** The inverse theorem covers all finite transitive inputs in the stated defect range, including non-Cayley actions. At larger defect the sharpness family already leaves the tower class. The subgroup-chain assertion for infinite groups requires tight full fibers at every selected scale. Theorem 3 gives a sufficient non-Abelian product test. We have no proof that every heavy non-Abelian pair supplies (7). The [general non-Abelian Kneser theorem of DeVos, Corollaries 1.3–1.4](https://arxiv.org/pdf/1301.0096#page=5) allows the conjugate of the subgroup to vary with the product element. It does not supply the common one-sided period used to round the increments in (9). Theorem 4 and (12) impose conditions on the orbit pattern or operators. An unrestricted orbit theorem with arbitrary multiplicity would include the original problem by the trivial action. Even a prescribed nontrivial free group allows replacing each original vertex by an independent regular orbit, although that replacement changes the diagonal payoff.

The rank \(R\), the number of distinct eigenvalues and the number of active irreps measure different things. Theorem 5 gives a group-dependent degree bound in the noncentral case and exact minima in the classes specified there. We do not obtain a formula for the minimum unweighted count of irreps for every fixed non-Abelian group and support size, or an optimizer of every Schatten power at every order. The two-graph obstruction concerns multi-orbit operators. A single-orbit pair with the specified full data cannot exhibit it.

### 9.1. Rational model with different stabilizers

A worked example for (3)–(4) uses \(q+1\) cyclic layers and \(G=S_3\) acting on \(\{0,1,2\}\). The first two layers are regular. Each later layer \(i\) has stabilizer fixing \(k_i=i\bmod3\), and put \(k_0=k_1=0\). The mask from layer zero to layer one is \(\{1,(12),(012)\}\). On every other step require \(g(k_i)\ne h(k_{i+1})\) for the tail and head representatives, with cyclic indices. All walks advance the layer, and the graph is strong. Indeed two consecutive unequal-color transitions allow all target colors, and at a regular head both permutations of an allowed color occur. After a full choice of one layer, every following layer is reached in full, since all columns have positive degree.

The quotient has diagonal \(a_i=1/n_i\), with \(n_i=6,6,3,\ldots,3\), and next entry \(b_0=q/2,\ b_i=2q/3\) otherwise. The unit cover is given exactly by the cyclic solution
\[
                         z_{i+1}=(1-a_i z_i)/b_i .
\]
Each map contracts \([0,1]\) into itself and avoids zero. The reverse equations for the unit packing have the same properties. The two sums agree by pairing, and their common value is greater than one since every column sum is at most \(1/3+2q/3<q+1\). Its reciprocal gives \(v_q\). In the verifier the standard representation uses the integral basis \(e_0-e_2,e_1-e_2\), with fixed lines spanned by \(3e_{k_i}-\mathbf1\). The change of basis from (3) uses the unnormalized coefficient vectors and hence divides the mask sum by \(h_j\). Similarity suffices for traces and determinants. The tests of singular moments use the original orthonormal vertex coordinates.

For a separate two-orbit test, extend the sharpness model of §4 by an \(S_3\) coordinate. Put \(r=\lfloor q/2\rfloor+1,\ h=6(q+1)\), and use the group \(C_r\times C_{q+1}\times S_3\) on a regular first cell and a second cell modulo the \(S_3\) factor. Use internal step \((0,1,\tau)\) in the first for a transposition \(\tau\), and step \((0,1)\) in the second. Keep the complete clock fibers on the joins. The same clock count excludes short returns. The quotient, multiplied by \(rh\), has diagonal \(1+q,6(1+q)\) and off-diagonal \(qh\). On the clock coordinates the two cross operators compose to the cyclic shift divided by \(r^2\). Their centered product cancels the constant trace at every short repetition.

### 9.2. Reproduction

Run [the verifier](verify_astra_datg39.py) from the project root.

~~~bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/verify_astra_datg39.py
~~~

It uses only the Python standard library. Decisions use integers, rational numbers and exact coefficient arrays. The tests are finite checks of the proofs, without any extrapolation from samples.

| Family | What is checked |
|---|---|
| \(S_3\) layers, \(q=2,3,5,7,10\) | Full-rank matrix-coefficient basis, all intertwiners, ordinary powers through \(2(q+1)\), three determinant shifts, lifted positive equalizers |
| Cyclic cells of size 3 through 8 | All heavy \(X,Y\) at cutoffs \(2\le q<2n\) surviving the alternating return test, and the largest compatible internal size using the two costs. There are 2,392 ordered triples of cutoff and masks across these orders, with 222 equalities in (6) at that size |
| Weighted \(C_{q+1}\times S_3\) | Full uniform fiber, nonsymmetric weighted three-point fiber and point mass. Exact ranks and even Schatten powers by Gram multiplication, \(2\le q\le9\) |
| Prime and interval tests | 74 weighted prime mode counts by reduction modulo the cyclotomic polynomial, leading minors of \(q^2AA^*-I\) on intervals, terminal ranks, and the arithmetic of the non-Abelian first-defect construction |
| Fourth moments and cubes | 330 two-layer recurrences, 510 cyclic tournament masks, centered and uncentered interval and quadratic cubes. The primitive quadratic example uses the cited theorem and an integer check of the norm estimate |
| Equivariant switches | Seven Heisenberg group rings, exact inverse-row certificates, noncentrality, integer intertwining and centered fourth moments. The two smallest pairs are also expanded on 243 and 704 vertices and checked directly for strength, short walks and both game inequalities |

For the census, a label is a pair \((q,S)\) on one specified multiplication table. No quotient by automorphisms is taken. For \(q>2\) the search enumerates subsets of elements of order greater than \(q\) at the specified sizes, excludes inverse pairs and builds all positive balls. Independently it generates all subgroup chains with cyclic successive quotients and compares the resulting **sets** of masks. For \(q=2\) it enumerates all inverse-pair choices at tight order. It also compares the two Gram kernels, checks the fourth moment by the two-step convolution and tests tight determinants by fraction-free elimination.

| Multiplication tables | Tight at the tournament endpoint | Other tight | \(0<\delta<q-2\) |
|---|---:|---:|---:|
| \(C_2,\ldots,C_{21}\) | 2,046 | 348 | 938 |
| Eight noncyclic Abelian tables | 16 | 28 | 54 |
| Eight non-Abelian semidirect products | 1,024 | 8 | 2 |
| **Total** | **3,086** | **384** | **994** |

The exact tables appear as triples \((a,b,u)\) in the routine **check_inverse**, meaning \(C_a\rtimes C_b\) with the second generator acting by multiplication by \(u\). The non-Abelian tight examples beyond tournaments in this census occur on \(C_4\rtimes_{-1} C_4\). The Heisenberg construction supplies non-Abelian tight masks for every cutoff independently of the census.

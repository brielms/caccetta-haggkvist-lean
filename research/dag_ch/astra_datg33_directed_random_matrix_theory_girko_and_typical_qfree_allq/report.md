# Random directed graphs without short returns

## Singular edges, logarithmic potentials and the weighted Caccetta–Häggkvist game

**DATG 33**

### Abstract

A uniform permutation cover divides the weighted game value by its number of sheets. Deleting a Poisson number of edges from a random cycle cover changes the reciprocal value by order one, can move a positive fraction of the eigenvalues to zero and can make the score matrix exponentially ill-conditioned. We compute the joint limit. For regular bases we determine the limiting least singular value at every shift of the new part of a random cover. For independent Bernoulli blocks we obtain an uncentered circular law, separated quotient eigenvalues and a different limiting singular edge. A sparse conditioning argument gives a game law even when the expected degree grows too slowly for uniform relative degree concentration.

Two finite constructions delimit these results. Random circulant blocks give prime irregular expanders of prescribed minimum degree with an exact minimax solution. A switching construction gives strongly connected graphs in the same orthogonal similarity class even with the constant vector marked. One game value equals one and the other is strictly smaller. Neither is a violation of weighted CH.

## 1. Normalizations, projection and phase

Fix any integer \(q\ge2\). Graphs are finite, nonempty, simple and loopless. Adjacency uses tail rows. Write \(D\in\mathrm{QFree}(q)\) if there is no directed cycle of length at most \(q\), equivalently no positive closed walk of such length. We use \(I(b,d)\) for the graph on \(\mathbb Z_b\) with steps \(1,\ldots,d\), usually \(b=qd+1\). At this order the sum of at most \(q\) steps is strictly between zero and \(b\).

Let \(\mathbf1\) denote a column of ones, \(J=\mathbf1\mathbf1^\top\) with dimensions understood, and \(\Delta_n\) the probability simplex. Write
\[
 M=I+qA,\qquad v_q(D)=V(M)=\max_{x\in\Delta_n}\min_i(Mx)_i
       =\min_{y\in\Delta_n}\max_j(M^\top y)_j .
\]
The last equality is finite minimax. Scaling the two strategies gives
\[
 T(D)=1/v_q(D)
 =\min_{x\ge0,\ Mx\ge\mathbf1}\mathbf1^\top x
 =\max_{y\ge0,\ M^\top y\le\mathbf1}\mathbf1^\top y .                 \tag{1}
\]
Call these a cover and a packing. In particular \(T\) adds over disjoint components. Adding arcs increases \(v_q\) weakly. Changing the outgoing set at one vertex changes \(T\) by at most one, by adding one unit there to repair a cover in either direction. The uniform strategies give
\[
 (1+q\delta^+)/n\ \le v_q\le\ (1+q\Delta^-)/n.                     \tag{2}
\]
Thus weighted CH implies literal CH on the same graph. On a graph regular on both sides of degree \(d\) the value is \((1+qd)/n\). The all-graph assertions remain conjectural here.

For a square matrix \(X\), write \(\mu_X\) for its empirical eigenvalue distribution with algebraic multiplicities, \(\nu_{X,z}\) for the empirical singular values of \(zI-X\), and
\[
 f_X(z)=s_{\min}(zI-X),\qquad \Lambda_\varepsilon(X)=\{z:f_X(z)\le\varepsilon\}.
\]
Eigenvalues are ordered by decreasing modulus. All operator norms are Euclidean unless a stationary measure is specified. Hermitizing \(C\) means forming \(\mathcal H(C)=\left(\begin{smallmatrix}0&C\\ C^*&0\end{smallmatrix}\right)\), with eigenvalues the signed singular values. In particular \(s_{\min}(M)=q f_A(-1/q)\). For the normalized matrix trace the Brown measure is \(\mu_X\), and
\[
 -U_{\mu_X}(z)=n^{-1}\log|\det(zI-X)|=\int\log t\,d\nu_{X,z}(t).     \tag{3}
\]
We allow \(-\infty\). A weak limit on the right need not preserve this integral. All asymptotics fix \(q\) and any base graph unless a different order of limits is specified. A theorem for each fixed \(q\) makes no uniform rate claim for growing \(q\).

**Relation to earlier work.** We use [DATG 2, Theorems 3, 10 and 13](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) for root transport, the interval spectrum and positivity at minimal obstructions. [DATG 10, §§2–5](../astra_datg10_directed_quantum_walks_and_nonhermitian_topology_allq/report.md) distinguishes point gaps from boundary singular modes. [DATG 14, §§6–9](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) supplies the determinant and free laws used below. The random cover question concerns finite approximation of those laws. The expansion equivalence in [DATG 18, §7](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) concerns the uniform walk, whereas [DATG 25, §7](../astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/report.md) keeps the proposed score law in its path masses. Our last two sections specify information about the positive cone which even very detailed unmarked spectral data can lose.

### Theorem 1. Fiber masses and degree bounds

Suppose all arcs between independent nonempty cells \(F_i\) project to arcs of \(B\). Let \(m_i=|F_i|\). In the block \(i\to j\) let \(l_{ij}\) be the minimum row sum divided by \(m_j\) and \(u_{ij}\) the maximum column sum divided by \(m_i\). Put zeros on absent blocks and \(D_0=\operatorname{diag}(1/m_i)\). Then
\[
 V(D_0+q l)\le v_q(D)\le V(D_0+q u)\le v_q(B).                        \tag{4}
\]
The first two bounds coincide for biregular blocks. More generally the same bounds hold for nonnegative blocks, with the last inequality requiring entries at most one. If every cell has size \(m\) and every arc block has all row and column sums \(k\), then
\[
                    m v_q(D)=V(I+qk A_B).                              \tag{5}
\]
In particular an \(m\)-sheet permutation lift of **any** base has \(v_q(B)/m\). This includes all voltage covers by regular group actions and arbitrary dependence of the permutations. Deleting edges of a cover can only lower this value. Projection preserves short-return exclusion.

*Proof.* Spread a column law of masses \(x_i\) uniformly in each cell. Each row in cell \(i\) scores at least \(((D_0+ql)x)_i\). Spreading a row law uniformly instead bounds each column by the corresponding entry of \((D_0+qu)^\top y\). Entrywise comparison gives the last inequality. A biregular rectangle has both normalized sums equal to its density. Finally a closed walk projects to a closed walk of the same length. \(\square\)

These estimates have three useful refinements.

* If each normalized block sum differs from a prescribed density \(p_{ij}\) by at most \(\eta\), then \(|v_q-V(D_0+qp)|\le q\eta\), since \(V\) is 1-Lipschitz in the largest entry. For independent Bernoulli blocks of common size \(m\) the failure probability is at most \(4|E(B)|m e^{-2m\eta^2}\) by the bounded-sum inequality. Internal acyclic arcs of maximum row and column degree \(a\) preserve the gap by erasing internal steps, and increase the upper estimate by at most \(qa/m\).
* On equal cyclic cells with probabilities \(p_i>0\) the limiting value is \(q/\sum_i p_i^{-1}\). Indeed the limiting payoff has just \(qp_i\) in position \((i,i+1)\). Inverse weights equalize all scores on either side. On a doubly regular base with common \(p\) the finite comparison value is \((1/m+qdp)/b\), \(b=|B|\). For the tight interval or cycle base even the full independent-cell blow-up has value \((1/m+qd)/b\le1\). Thus the deterministic CH guarantee holds throughout these deletion ensembles.
* A block with one 1 per row and no column control can concentrate all rows on a single label. Over \(C_{q+1}\) doing this everywhere gives value at least \(q/(q+1)\) by putting equal mass on the designated labels. Hence preservation of the sheet-rescaled value requires hypotheses. For arbitrary fiber-respecting subgraphs there is still no amplification above the original value. For nonnegative doubly stochastic blocks (5) applies with \(k=1\). A unitary block is admissible for the order argument only if nonnegative, in which case orthogonality makes it a permutation. Complex unitary twists give a separate spectral model.

**Exact loss of tightness.** Let the base have \(b\) vertices and be regular of degree \(d\) on both sides, and let \(A\) be any \(m\)-sheet permutation lift on \(n=bm\) vertices. Put \(\lambda=1+qd,\ s=s_{\min}(I+qA)>0\). If at least one lifted arc is deleted and \(v'\) is the new value, then
\[
 \delta=\lambda/n-v'\ \ge
 \frac{q}{n(n+q\sqrt{n(n-1)}/s)} .
\]
Indeed for an optimal post-deletion probability \(x\), the nonnegative vector \(Mx-v'\mathbf1\) has mass \(n\delta\), and is at least \(qx_j\) at the tail of any deleted arc into \(j\). Its distance from its mean vector is at most \(\delta\sqrt{n(n-1)}\), by maximizing the squared norm at a simplex vertex. Inverting \(M\) yields \(x_j\ge1/n-\delta\sqrt{n(n-1)}/s\). Combining proves the estimate. Independent retention therefore preserves the rescaled value exactly with probability \(p^{nd}\). For the unlifted tight interval this is precisely \(\Pr(v_q=1)\), with the same event for \(n=q\delta^++1\). The window is \(nd(1-p)\) of order one, giving the limit \(e^{-\lambda_0}\) if \(nd\to\infty\) and \(nd(1-p)\to\lambda_0<\infty\). Above that scale equality disappears in probability. On the interval the inequality \(v_q\le1\) itself holds throughout by domination.

**Random unitary blocks.** On \(C_L,\ L>q\), arbitrary unitary \(m\times m\) arc blocks make a unitary operator. Block diagonal unitary changes of coordinates trivialize the first \(L-1\) blocks, leaving their ordered holonomy product including the last block at the seam. Thus the spectrum consists of the \(L\)-th roots of the product eigenvalues, and \(f\) is exactly distance to this multiset. For independent Haar unitary blocks the product is Haar by invariance. Its expected normalized ESD is uniform on the circle by scalar rotation invariance, and so is the expected root measure. At the score shift the singular floor is at least \(q-1\), by the reverse triangle inequality. For doubly stochastic nonnegative blocks on a graph, averaging over block randomness preserves (5) both before and after taking the value, because the two marginal identities hold at every realization. This observation needs no convexity assumption on \(V\).

### What phase is forced?

For every \(q\)-free adjacency, \(\int z^j\,d\mu_A=0\) for \(1\le j\le q\) by counting closed walks. Equivalently the first \(q\) nonconstant coefficients of \(\det(I-tA)\) vanish by Newton's identities. Consequently for \(|z|>\rho(A)>0\)
\[
 |U_{\mu_A}(z)+\log|z||\le
 \frac{(\rho(A)/|z|)^{q+1}}{(q+1)(1-\rho(A)/|z|)} .
\]
This follows from the logarithm series, and the nilpotent case has zero error. On a circle of a single positive radius these are vanishing angular Fourier coefficients. With several radii they are radially weighted constraints.

An \(L\)-grading sending every edge one step forward gives unitary conjugacy to \(\omega A\), \(\omega=e^{2\pi i/L}\), by the diagonal phases \(\omega^i\). This rotates both the ESD and every singular level set. On a strong graph containing a cycle the full group of spectral rotations has order the gcd of closed-walk lengths. Indeed any rotation preserving the ESD must fix each nonzero power trace, and path lengths from a fixed root modulo the gcd are well-defined by appending a common return. In particular \(I(2q+1,2)\) has walks of lengths \(q+1,q+2\) summing to \(2q+1\), hence trivial rotation group. Disjoint repetitions give the same obstruction for weak limits. The disk laws below come from additional randomness.

## 2. Permutation covers and the singular edge

### Theorem 2. The new part of a cover

Let \(B\) be \(q\)-free and \(d\)-regular on both sides, \(d\ge2\). Independently replace each arc by a uniform permutation of \(m\) labels. Fiber constants and their orthogonal complement reduce the resulting matrix \(A_m\). Denote the restriction to the latter by \(X_m\). Then, locally uniformly in \(z\), in probability,
\[
 f_{X_m}(z)\longrightarrow F_d(|z|),\qquad
 f_{A_m}(z)\longrightarrow \min(f_B(z),F_d(|z|)),
\]
where \(f_B\) uses the adjacency of \(B\), and
\[
 F_d(r)=0\quad(0\le r\le\sqrt d),\qquad
 F_d(r)^2=\max_{1/r^2<w<1/d}
 \frac{(1-dw)^2(r^2w-1)}{w(1-w)}\quad(r>\sqrt d).                  \tag{6}
\]
The maximum is unique. Writing \(w\) for its location gives the rational parametrization
\[
 r^2=\frac{1+(d-2)w}{w^2(2d-1-dw)},\qquad
 F_d(r)^2=\frac{(1-dw)^3}{w^2(2d-1-dw)}.                            \tag{7}
\]
In particular for every fixed \(\varepsilon>0\) the radius of \(\Lambda_\varepsilon(X_m)\) converges to \(F_d^{-1}(\varepsilon)\) on the increasing branch. The same holds for its rightmost real part. The new eigenvalues lie in \(|z|\le\sqrt d+o_{\mathbb P}(1)\), and \(s_{\min}(I+qA_m)\to0\) in probability although (5) is exact. If the second base modulus exceeds \(\sqrt d\), the second full modulus equals it with probability tending to one.

*Proof.* The decomposition is exact since all arc blocks and their adjoints preserve constants. On centered labels apply [Bordenave–Collins, Theorem 2 and §6](https://arxiv.org/pdf/1801.00876) to the fixed matrix coefficients \(E_{ij}\) and the independent permutations, one per arc. In particular the self-adjoint linear pencil \(\mathcal H(zI-X_m)\) converges spectrally in Hausdorff distance in probability to the pencil for
\[
                        X=\sum_{i\to j} E_{ij}\otimes u_{ij}
\]
with independent free group generators. The singular laws also converge weakly in probability. To see the trace assertion directly, in a nonempty reduced word of bounded length reveal the permutation walk from a fixed label. Before the first repeated label, the next image or preimage is unexposed since immediate reversal was canceled. The chance of a repeat is \(O(1/m)\) by sampling without replacement. This bounds the expected normalized fixed-point count. Removing constants costs \(O(1/m)\). Expand each fixed trace and use compact support. The 1-Lipschitz property of \(f\) and finite nets give the local uniform assertion once the limiting edge is identified.

Color the base arcs by a decomposition into perfect matchings in the incidence bipartite graph, available by regularity and Hall's theorem. Each color sum in \(X\) is unitary. A reduced word in colors cannot cancel adjacent group letters on any lifted path, since a reverse traversal of the same arc has the same color. Thus the color sums are free Haar unitaries in the normalized faithful trace. This connects the independent-arc model to [DATG 14, §9.3](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). In particular the free Brown radial CDF is
\[
 H_d(r)=\frac{(d-1)r^2}{d^2-r^2}\quad(0\le r\le\sqrt d),\qquad
 H_d(r)=1\quad(r\ge\sqrt d).                                         \tag{8}
\]
Its support lies in the spectrum, giving the zero branch. In the faithful finite tracial algebra a positive singular floor implies invertibility, by polar decomposition.

For the other branch realize the same law on the free group on \(d\) letters. The Hermitization is adjacency on a bipartite tree with one edge of modulus \(r\) and \(d\) unit edges per vertex. Indeed a nonbacktracking walk alternates letters and inverse letters with the identity for the \(r\)-edge. Removing identities cannot create cancellation since a single intervening identity makes the signs equal and consecutive identities would backtrack. Edge phases can be removed from a tree. All vertices have the same rooted measure, whose support is the spectrum by faithfulness.

At upper half-plane spectral argument \(s\), let \(a,b\) be the diagonal resolvents \((sI-\mathcal H)^{-1}\) in the branches after deleting the parent edge of weight \(r,1\) respectively. Root Schur complementation gives
\[
 a=(s-db)^{-1},\qquad b=(s-(d-1)b-r^2 a)^{-1},\qquad
 g=(s-db-r^2a)^{-1}.
\]
Set \(t=s-db\). Then \(g=t/(t^2-r^2)\) and \(b^2+(t-r^2/t)b-1=0\).
At \(s=i\eta\) put \(b=-iB_0,\ t=iT_0\) with \(B_0>0,\ T_0=\eta+dB_0\) by symmetry. Since \(1=B_0(T_0-B_0+r^2/T_0)\), one has \(T_0\le\eta/(1-d/r^2)\). Thus the branch at zero has \(b=-t/r^2+O(t^3)\), analytic by the implicit function theorem after multiplication by \(t\). On the positive real continuation put \(w=-b/t\). Then
\[
                t^2=\frac{r^2w-1}{w(1-w)},\qquad s=t(1-dw).
\]
Here \(t\) increases from zero up to \(w=1/d\), since the derivative of \(t^2\) has numerator \(1-2w+r^2w^2>0\). The logarithm of \(s^2\) is strictly concave on the indicated interval. Its second derivative is
\[
 -2d^2/(1-dw)^2-1/(w-r^{-2})^2+1/w^2+1/(1-w)^2<0 .
\]
Both endpoint values of \(s^2\) are zero. Differentiation at the maximum gives (7), hence \(t_*^2/r^2=(1-dw_*)/(1+(d-2)w_*)<1\). There is no pole before the first critical point.

For clarity, the inverse \(t(s)\) is analytic at zero with positive derivative and continues across each real point before the maximum. It agrees with the upper half-plane branch first on the imaginary axis near zero and then by analytic continuation. Real analytic continuation with real values excludes spectral mass there by Stieltjes inversion. At the maximum \(dt/ds\) diverges and \(dg/dt=-(t^2+r^2)/(t^2-r^2)^2\ne0\), so the endpoint is in the support. This proves (6).

The variational formula is strictly increasing outside the disk by testing the previous maximizer, and unbounded by fixing an interior \(w\) as \(r\to\infty\). Local uniform convergence and \(\|X_m\|\le d\) now give the radius, abscissa and eigenvalue assertions by enclosing the level sets between disks with radii arbitrarily close to the stated one. The old block is unchanged. \(\square\)

**Scope of the bulk statement.** Equation (8) is the Brown law of the limit. For the finite covers, (3) and weak convergence of singular laws give it as an ESD limit if for almost every \(z\) the integrals of \(|\log t|\) over \(0\le t<\eta\) vanish in probability in the iterated limit \(m\to\infty,\eta\downarrow0\). Indeed truncation gives convergence of potentials, and their local \(L^2\) norms are bounded by Jensen applied to the logarithms of eigenvalue distances, using \(\|X_m\|\le d\). Integrate against a test Laplacian by truncation and Fubini. The upper edge bound alone does not supply this hypothesis. Section 4 exhibits the failure mechanism with a single missing edge.

### Regular graphs conditioned on the girth constraint

For fixed \(d\ge2\) take a uniform loopless simple directed graph on \(N\) vertices with in- and outdegrees \(d\), conditioned to be \(q\)-free. Then
\[
 \mu_A\ \longrightarrow\ H_d\text{ with uniform angle},\qquad
 |\lambda_2|\longrightarrow\sqrt d,\qquad s_{\min}(M)\longrightarrow0,\qquad
 N^{-1}\log s_{\min}(M)\longrightarrow0
\]
in probability, and \(v_q=(1+qd)/N\) identically. This comparison uses the fixed-degree ESD and small-ball theorems of the [He–Huang preprint, version 2, Theorems 1.2–1.3](https://arxiv.org/pdf/2609.05297v2), with shift \(-1/q\in\mathbb Q(i)\setminus\{0,d\}\), and the spectral upper bound of [Coste, Theorem 1 and Corollary 1.2](https://arxiv.org/pdf/1708.00530#page=4) for the directed configuration model, multiplied by \(d\).

To justify transfer, match \(Nd\) outgoing to \(Nd\) incoming stubs uniformly. Count loops, unordered pairs of parallel arcs between distinct vertices, and simple directed cycles of lengths \(2,\ldots,q\) up to cyclic rotation, all with stubs specified. Their limiting means are \(d,(d-1)^2/2,d^j/j\), respectively. A specified compatible set of \(e\) matches has probability \(1/(Nd)_e\), using falling factorials. For example the parallel count has numerator \(N(N-1)2\binom d2^2\), and a \(j\)-cycle has numerator \((N)_j d^{2j}/j\). In every fixed mixed factorial moment vertex-disjoint choices give the product of the limiting means. Overlapping distinct compatible patterns have a union component with two distinct undirected cycles counting edges with multiplicity, hence more edges than vertices and total contribution \(O(1/N)\). This proves independent Poisson limits by factorial moments. Each simple graph has the same \((d!)^{2N}\) representations. Conditional on simplicity the additional event has limiting probability \(\exp(-\sum_{j=2}^q d^j/j)>0\). All high-probability conclusions therefore transfer. Positive limiting mass near the outer edge and near \(-1/q\) gives the matching lower bound on the second modulus and the vanishing singular floor. This comparison does not identify the law of a fixed-base cover.

These conditioned graphs are also prime with high probability. A module is a set seen uniformly in both directions by every outside vertex. Prime means that only singletons, the empty set and the whole set are modules. Balance and \(|\lambda_2|<d\) imply strength, since a terminal component has no incoming arcs and a second component would repeat \(d\). A proper module of size \(h\ge2\) must then be entered, so \(h\le d\). Its induced in- and outdegrees are constant by the module property and agree by counting, say \(k\). The module and its two external neighbor sets have \(O_d(N^{h+2(d-k)})\) choices, including the bounded number of internal patterns. They prescribe \(2hd-hk\) arcs of joint probability \(O_d(N^{-2hd+hk})\) by the stub count. The net exponent \(h-2d(h-1)+k(h-2)\le-h(d-1)\) is negative.

### Two cover models of the same interval

For \(b=qd+1,\ d\ge2\), write \(\lambda_a=\sum_{j=1}^d e^{2\pi i aj/b}\). The second old modulus is
\[
                      L_{b,d}=\sin(\pi d/b)/\sin(\pi/b)>\sqrt d.       \tag{9}
\]
Indeed on \(0<x<\pi/d\) the sine ratio decreases because \(x\cot x\) decreases, and subsequent lobes folded into \(x\le\pi/2\) have modulus at most \(1/\sin(\pi/d)\le d/2\). The first mode is at least the ratio at \(x=\pi/(2d+1)\), equal to \(1/(2\sin(\pi/(4d+2)))>(2d+1)/\pi>\max(d/2,\sqrt d)\). Thus (9) is the **exact** second modulus with probability tending to one for the independent permutation model.

Instead take \(m\) prime and assign a common uniform voltage \(g_j\in\mathbb Z_m\) to all step-\(j\) arcs, independently over steps. The resulting Cayley adjacency is normal. Its eigenvalues are
\[
                   \sum_{j=1}^d e^{2\pi i(aj/b+k g_j/m)} .
\]
Its ESD converges in probability to the law of a sum of \(d\) independent uniform unit phases. Indeed the \(k\)-average of the Fourier character with fixed nonzero frequency vector \(h\in\mathbb Z^d\) is \(\mathbf1_{\{h\cdot g=0\bmod m\}}\), of mean \(1/m\) eventually. Approximate continuous functions by trigonometric polynomials. The even radial moment of order \(2l\) is \(\sum_{\sum n_j=l}\binom{l}{n_1,\ldots,n_d}^2\) by character orthogonality. The support is the closed radius-\(d\) disk by adding unit circles successively. Normality and a finite cover by positive-mass balls give \(f_{A_m}(z)\to(|z|-d)_+\) locally uniformly in probability.

In fact \(d-|\lambda_2|=\Theta_{\mathbb P}(m^{-2/(d-1)})\), meaning tight upper and lower bounds up to constants with arbitrarily high probability. For phases \(x_j\) modulo one, the deficit is comparable at fixed \(d\) to \(\max_{j>1}\|x_j-x_1\|_{\mathbb R/\mathbb Z}^2\), by summing squared chord lengths over pairs to obtain \(d^2-|\sum e^{2\pi i x_j}|^2\). Partition the \((d-1)\)-torus into fewer than \(m\) congruent cubes of side \(O(m^{-1/(d-1)})\) and difference two of the \(m\) points \(k(g_j-g_1)/m\) in one cube. This gives the upper bound at \(a=0\). For \(k\ne0\) the differences are independent translated uniform grids. A union bound for maximum distance \(\le h\) costs \(bm(2h+1/m)^{d-1}\). For \(h\ge1/(bm)\) take \(h=\delta m^{-1/(d-1)}\) and use \(2h+1/m\le(b+2)h\). Below \(1/(bm)\) all differences must vanish, forcing \(a=0\) by coprimality and all \(g_j\) equal, of probability \(m^{1-d}\). The old nonconstant modes have a fixed gap. This proves the assertion by taking \(\delta\downarrow0\). The games in the two models agree for every realization.

### Conditioned random circulants and thinned bands

Fix \(d\ge2\). On \(\mathbb Z_N\), \(N\to\infty\) prime, take a uniform \(d\)-subset of nonzero steps conditioned on \(\mathrm{QFree}(q)\). Then \(v_q=(1+qd)/N\) exactly and the ESD has the same planar random-walk limit as the voltage model. The floor converges to \((|z|-d)_+\) locally uniformly in probability and \(d-|\lambda_2|=\Theta_{\mathbb P}(N^{-2/(d-1)})\).

Indeed start with \(d\) uniform independent residues \(g_j\). The exclusions are zero, a collision, or \(\sum_j a_jg_j=0\) for a nonnegative integer vector with \(1\le\sum_j a_j\le q\). The latter encodes every possible short closed walk including repeated steps. Each forbidden equation has probability \(1/N\) for \(N>q\), so the whole conditioning costs \(O_{d,q}(1/N)\) in total variation. The Fourier and pigeonhole arguments above apply with just the index \(k\), omitting the \(a\)-offsets. For each finite admissible set the weighted bound follows also from the Cayley root transport theorem of DATG 2. With random step count the conditional value given that count is still exact.

For a dense comparison, retain the steps \(1,\ldots,d\) independently with fixed probability \(0<p<1\) in \(\mathbb Z_{qd+1}\), now with \(d\to\infty\). This support already enforces the conditioning. If \(K\) steps remain, then \(K\sim{\rm Bin}(d,p)\), \(v_q=(1+qK)/(qd+1)\to p\), and the second modulus is
\[
             p L_{qd+1,d}+O_{\mathbb P}(\sqrt{d\log d}).
\]
Indeed the Fourier coefficients differ from their means by this much simultaneously by bounded-sum concentration over characters, and the constant mode is Perron. In contrast to Theorem 3, at scale \(\sqrt{dp(1-p)}\) the ESD converges weakly in probability to the standard complex Gaussian with independent real and imaginary parts of variance \(1/2\).

Here are details for this last assertion. Choose two independent uniform frequencies \(a,b\) modulo \(n=qd+1\), independently of the edge bits. With probability tending to one every frequency among \(a,b,2a,2b,a+b,a-b\) has distance at least \(n^{3/4}\) from zero modulo \(n\), by counting preimages. At these frequencies the geometric sums over the first \(d\) steps are \(O(n^{1/4})\). Hence the rescaled deterministic means at \(a,b\) vanish and the covariance matrix of the four centered real and imaginary coordinates tends uniformly to \(I_4/2\) by the sine and cosine product rules. Each independent step contributes \(O(d^{-1/2})\) in norm with a deterministic constant for fixed \(p\). The bounded triangular-array central limit theorem applied to every linear functional gives two independent complex Gaussians in the limit, uniformly over the good pairs (otherwise take a contradicting sequence). For every bounded continuous real test function the one-frequency and two-frequency expectations are the first and second moments of its ESD integral. Thus the variance tends to zero and the limiting mean is the Gaussian integral. A countable convergence-determining family yields the claimed weak convergence.

## 3. Independent dense blocks

### Theorem 3. The uncentered disk and the separated eigenvalues

Let \(B\) be a fixed \(b\)-vertex \(q\)-free base, regular on both sides of degree \(d\ge1\), with **invertible normal** adjacency, also denoted \(B\). Both \(I(qd+1,d)\) and \(C_L,\ L>q\), qualify. For the interval, \(\gcd(b,d)=1\) excludes a zero Fourier sum. In each permitted \(m\times m\) block include the entries independently with common probability \(0<p<1\). One may also put acyclic graphs inside the cells, independently of the cross arcs, with maximum in- and outdegrees bounded by a constant. Set
\[
 \sigma^2=p(1-p),\qquad H=A/(\sigma\sqrt{dm}),\qquad
 t_m=pm/(\sigma\sqrt{dm}).
\]
Almost surely as \(m\to\infty\) the following statements hold.

1. The ESD of \(H\) tends to uniform area on the unit disk. For each fixed \(z\) the singular law converges to that of \(z-c\) for a standard circular element \(c\), and the normalized log determinant converges to \((|z|^2-1)/2\) inside the disk and \(\log|z|\) outside. The fixed-\(z\) logarithm assertion has its own probability-one event.
2. There are \(b\) eigenvalues \(t_m\lambda_j(B)+o(1)\), with multiplicities. The largest remaining modulus tends to one. For \(C_L\) without internal edges the first \(L\) eigenvalues form a regular polygon of radius \(\rho(H)=t_m+o(1)\), so \(|\lambda_2(H)|=\rho(H)\). For the interval with \(d\ge2\) the second modulus is \(t_m L_{b,d}+o(1)\).
3. Locally uniformly in \(z\), \(f_H(z)\to F_\circ(|z|)\), where
\[
 F_\circ(r)=0\ (r\le1),\qquad
 F_\circ(r)^2=\frac{(a-1)^3}{2a},\quad a=\frac{\sqrt{1+8r^2}-1}{2}\quad(r>1).
                                                                        \tag{10}
\]
At each distinct spike center \(t_m\lambda\), \(f_H(t_m\lambda+z)\to |z|\) locally uniformly. For fixed \(\varepsilon>0\) the Hausdorff distance of \(\Lambda_\varepsilon(H)\) from the union of the disk of radius \(F_\circ^{-1}(\varepsilon)\) about zero and the radius-\(\varepsilon\) disks about the centers tends to zero.
4. The game satisfies \(v_q=(1/m+qdp)/b+O(\sqrt{\log m/m})\). In particular a cyclic model gives \(qp/L\) in the limit while the interval gives \(qdp/(qd+1)\).

#### Proof of the singular comparison

Write \(U\) for the isometry of normalized cell indicators and \(P=I-UU^*\). Decompose
\[
                       H=t_m UBU^*+Y+E .
\]
Here \(Y\) is the centered cross noise and \(\|E\|=O(m^{-1/2})\) by the two degree bounds. We give details of the random-matrix inputs since both the zeros in the variance profile and the diverging means matter.

For \(W=Y\) or \(PYP|_{\operatorname{ran}P}\), apply Hermitization to \(zI-W\). Put \(P_0=I\) or \(P\), respectively, and use coordinates on its range. The independent standardized real atoms have rectangular coefficients \(C_{uv}=P_0 e_u e_v^*P_0/\sqrt{dm}\) on allowed pairs. They satisfy
\[
 \sum C_{uv} C_{uv}^*=\sum C_{uv}^* C_{uv}=\gamma I,\qquad
 \sum C_{uv}^2=0,\qquad \gamma=1\ \text{or}\ 1-1/m.
\]
Indeed all projected coordinate squared norms are \(\gamma\), the degrees of the support are \(dm\), and \(u,v\) are in different cells. Replace the atoms by free standard semicircular variables. In a mixed word of coefficients and adjoints the innermost free Wick pairs sum to \(\gamma I\) for opposite orientations and zero otherwise. Iterating from the inside out proves precisely the scalar \(*\)-law of \(\sqrt\gamma\,c\). The trace is faithful, so the Hermitized free spectrum is the support of its scalar distribution.

Here are the comparison estimates used. In dimension \(D\le2bm\) the operator variance parameter is \(\sqrt\gamma\), the maximum summand norm \(R=O_{p,d}(m^{-1/2})\) with deterministic constant depending on \(p,d\), and the covariance norm square root \(v\le\sqrt{2/(dm)}\). The last bound follows by testing against a Hilbert–Schmidt unit matrix, summing the squared entries of the two off-diagonal blocks and using contractivity of compression. The weak variance parameter is at most \(v\). By [Brailovskaya–van Handel, Theorems 2.6 and 2.16](https://arxiv.org/pdf/2201.05142#page=14) the random spectrum is contained in the free spectrum enlarged by
\[
 O\big(v^{1/2}\log^{3/4} D+v\sqrt{u}+R^{1/3}u^{2/3}+Ru\big)
\]
except with probability \(2D e^{-u}\), taking \(u=5\log D\). This is a summable error probability and a vanishing enlargement. In particular \(\|Y\|=O(1)\) almost surely eventually.

For the reverse inclusion in the limit we need mass near the edge. For \(Y\), at argument \(\zeta\) of imaginary part \(\eta>0\), the expected normalized Hermitized resolvent trace differs from its free counterpart by at most
\[
                  C\left(m^{-1/2}\eta^{-4}+m^{-1}\eta^{-5}\right).     \tag{11}
\]
Indeed [Brailovskaya–van Handel, Theorem 2.10](https://arxiv.org/pdf/2201.05142#page=12) compares to the matched Gaussian with numerator \(O(R\gamma+R^3\log D)\). [Bandeira–Boedihardjo–van Handel, Theorem 2.8](https://arxiv.org/pdf/2108.06312#page=11) compares that Gaussian to the free model with numerator \(v^2\gamma\). Both bounds hold in operator norm before taking the normalized trace. Resampling a row changes the singular CDF by at most \(1/(bm)\) by the min-max principle. Integration by parts therefore gives bounded differences \(O(1/(bm\eta))\) for the resolvent trace. Concentration on a countable dense set of arguments, followed by Stieltjes inversion, gives almost sure weak convergence. Compression removes only \(b\) dimensions and changes the extended matrix by rank at most \(2b\), giving the same weak limit. Every neighborhood of each support point now has positive limiting mass. Together with the inclusion this proves convergence of the least singular value of both centered matrices. Scaling \(\sqrt\gamma\to1\) costs \(o(1)\) in the free pencil.

For completeness compute this edge. If \(g(s)\) is the scalar Cauchy transform of \(\mathcal H(z-c)\) and \(r=|z|\), then
\[
                 g=\frac{s-g}{(s-g)^2-r^2}.
\]
Indeed in the \(2\times2\) resolvent series, pairing the first random letter with its partner encloses a full resolvent and leaves a full resolvent on the right. The covariance map sends a matrix to its two diagonal entries interchanged on the diagonal. These entries of the expected resolvent agree by traciality of the squared singular moments. Thus the expected resolvent is \(((s-g)I-\mathcal H(z))^{-1}\), first at infinity and then by analyticity. At \(s=i\eta\), \(g=-i b_0\) with \(b_0=(\eta+b_0)/((\eta+b_0)^2+r^2)\le1\). For \(r<1\), \(b_0\to\sqrt{1-r^2}\) since the denominator exceeds one. For \(r>1\), \(b_0\le\eta/(r^2-1)\). In the latter case the inverse branch at zero is
\[
                   s=y+y/(y^2-r^2),\qquad y=s-g .
\]
The first critical point has \(y^2=r^2-a=a(a-1)/2\) since \((y^2-r^2)^2=y^2+r^2\). It precedes the pole. The real continuation and derivative argument of Theorem 2 gives (10), with \(r=1\) by continuity. Lipschitz nets give simultaneous local uniform convergence.

#### Removing the means from the bounded window

In the decomposition \(U\oplus P\) the first diagonal block of \(zI-H\) has inverse \(O(1/t_m)\) on each fixed compact set by invertibility of \(B\). The off-diagonal blocks have bounded norm. Block Gaussian elimination by left and right factors \(I+O(1/t_m)\) gives the other block \(zI-PYP|_P+O(1/t_m)\). Such factors change the least singular value multiplicatively by \(1+O(1/t_m)\) in either direction, and the smaller floor comes from the bounded block. This proves the claimed limit for \(H\).

For large eigenvalues the normal mean and the bounded noise confine the spectrum to fixed-radius disks about zero and the centers, with counts given by homotopy on separating circles. On the \(U\) space, \(U^*YU=o(1)\) almost surely entrywise by bounded-sum concentration (each entry has variance \(O(1/m)\)). At a bounded offset from a spike, eliminate its orthogonal complement, whose inverse is \(O(1/t_m)\) by normality and fixed separation. The remaining pencil is the offset times the identity plus \(o(1)\), even for a repeated center. This proves the spike conclusions. The same normal comparison confines the \(\varepsilon\)-level sets to these windows enlarged by a fixed constant, and strict radial increase above zero gives the Hausdorff assertion. The grading and Perron theorem give the polygon. The value estimate follows from Theorem 1 and summable tails. It remains to prove that the disk is filled by eigenvalues.

#### Control of the logarithm

For any fixed \(z\), the normalized count of singular values below \(\eta\) for \(zI-Y\) has expectation at most \(C\eta\) when \(m^{-1/20}\le\eta\le1\). Indeed it is bounded by \(2\eta\) times the absolute imaginary part of the normalized Hermitized trace at \(i\eta\), and (11) and \(b_0\le1\) apply. Bounded differences over independent rows give the bound \(C'\eta\) almost surely eventually at all dyadic scales in this range, by summing \(O(\log m)\) tails of size \(2\exp(-c m^{9/10})\). Monotonicity covers intermediate scales up to an absolute factor. For \(zI-H\) add the rank fraction \(1/m\) for the mean and shift the argument by \(\|E\|\). Thus the count below the cutoff is \(O(m^{-1/20})\) as well.

There is also an almost sure eventual floor \(m^{-C_z}\). To prove it, permute entire block columns of \(H-zI\) by a perfect matching of the regular incidence graph so all diagonal blocks contain fresh independent iid arrays. Condition on the internal graphs and on the other blocks. Expose diagonal blocks successively. At each step the pivot is a fresh iid Bernoulli array after multiplication by \(\sigma\sqrt{dm}\), plus a matrix determined by the exposed data. The extra matrix has polynomial norm whenever the preceding leading inverse does, by the Schur formula and the deterministic polynomial bounds on the entries. Apply [Tao–Vu, Theorem 2.1](https://arxiv.org/pdf/0708.2895#page=6) to this pivot with failure probability \(O(m^{-3})\). The atom has positive finite variance, and the theorem is uniform in the deterministic complex shift of the prescribed polynomial norm. The block inverse formula propagates a polynomial bound. There are only \(b\) steps, so deterministic exponents can be chosen successively and the failure probabilities are summable. This step would be unjustified for a number of blocks growing without control.

Consequently the bottom tail below the cutoff costs \(O(m^{-1/20}\log m)\) in the normalized logarithm. Dyadic summation above it to \(\eta\) costs \(O(\eta(1+|\log\eta|))\). The upper log tail is uniformly integrable since \(\|H-zI\|_F^2/(bm)=O_z(1)\). The weak singular limit is unchanged by the rank and norm perturbations. Equation (3) therefore gives the circular log determinant from [DATG 14, §9.1](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). By Fubini, almost surely the limit holds for area-almost every \(z\). On any compact disk Jensen bounds the squared \(L^2\) norm of the potential by the mean of the integrals of \(\log^2|z-\lambda_j|\), at most \(C(1+\sum_j|\lambda_j|^2/(bm))=O(1)\) by Schur triangularization. Hence convergence holds in local \(L^1\). Taking the distributional Laplacian divided by \(2\pi\) of the log determinant yields the claimed disk law. The disk has positive mass arbitrarily close to its boundary, giving the lower bound for the largest remaining modulus. \(\square\)

### How the two singular edges meet

There is a direct relation between (6) and (10), with the order of limits specified. First take the cover limit at fixed \(d\). Then as \(d\to\infty\),
\[
                d^{-1/2}F_d(\sqrt d\,r)\ \longrightarrow\ F_\circ(r)
\]
locally uniformly. Indeed set \(x=1-dw\) in (7) and scale both squared coordinates by \(d\). The resulting parametrization is
\[
 \left(\frac{2d-2-(d-2)x}{(1-x)^2(2d-2+x)},
       \frac{d x^3}{(1-x)^2(2d-2+x)}\right),\qquad 0<x<1.
\]
Its limit is \(((2-x)/(2(1-x)^2),x^3/(2(1-x)^2))\), precisely (10) with \(a=(1-x)^{-1}\). The first limiting coordinate increases from one to infinity. On bounded radial intervals \(x\) stays away from one, so subsequence inversion gives pointwise convergence and the common 1-Lipschitz bound gives uniformity. The Brown CDFs in (8) at \(\sqrt d\,r\) converge to \(r^2\) on the unit interval as well. At fixed \(d\) the unscaled inner edge obeys
\[
 F_d(r)^2\sim\frac{4(r^2-d)^3}{27d(d-1)}\quad(r\downarrow\sqrt d),\qquad
 F_\circ(r)^2\sim\frac{4(r^2-1)^3}{27}\quad(r\downarrow1).
\]
Both follow by expansion at \(x=0\), where the first scaled coordinate is \(1+3x/2+O(x^2)\). The outward movement of the positive-\(\varepsilon\) level is consequently of order \(\varepsilon^{2/3}\) in these limits, compared with order \(\varepsilon\) for a normal disk.

The free cumulants give a second explanation of the scaling. By the Haar \(R\)-diagonality used in DATG 14, only alternating even cumulants survive. For one Haar unitary let \(C(u)=\sum_{j\ge1}\kappa_{2j}^{\rm alt}u^j\). In the alternating moment series \(M(z)=1/(1-z)\), the block of a noncrossing partition containing the first letter leaves \(2j\) alternating even intervals including the terminal interval. Hence \(M=1+C(zM^2)\), or \(C(u)=(\sqrt{1+4u}-1)/2\). For the normalized sum the determining series is \(d C(u/d)\), tending coefficientwise to \(u\), the circular series. On the multiplicative side, [DATG 14, §§9.1–9.3](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) gives \(S_{X^*X}(w)=(d+w)/(d^2(1+w))\) for the unscaled Haar sum and \(S_{P^*P}(w)=(1+w)^{-L}\) for a product of \(L\) free circulars. In the latter case the inverse of the positive moment series without constant term is \(w/(1+w)^{L+1}\), giving \( \binom{(L+1)j}{j}/(Lj+1)\) by Lagrange inversion. The block root rule there explains the uniform disk in the equal-variance cyclic model. The bottom-tail argument above is what justifies the finite approximation.

### Equal variance profiles and spike locations with different games

For cyclic blocks with fixed probabilities \(p_i\in(0,1)\) and no internal edges put \(\sigma_i^2=p_i(1-p_i)\) and use \(H=A/(\sqrt m\,\sigma_g)\), with subscript \(g\) denoting the geometric mean over layers. Conjugate by a positive cell diagonal \(D\) with \(D_{i+1}/D_i=\sigma_g/\sigma_i\), using \(D^{-1}HD\). Its centered blocks now have variance \(1/m\). The preceding proof of the ESD applies to the finitely many different bounded standardized atoms and pivots. The quotient is \(\sqrt m\) times the cyclic shift with weights \(p_i/\sigma_i\). This fixed weighted shift is diagonally similar to \((p_g/\sigma_g)C_L\) by the same telescoping construction. In those coordinates the noise is still bounded and its constant compression tends to zero, so the spike proof gives centers \(\sqrt m(p_g/\sigma_g)\omega^j\) with errors \(o(1)\). Bounded similarity preserves the eigenvalue assertions. We do not transfer (10) through a nonunitary similarity.

Take \(L=3k>q\) with \(k\) even. Repeat \((2/3,2/3,1/5)\) in order \(k\) times and couple a second graph by complementing every allowed block. The products of the probabilities and of their complements agree. The centered matrices are negatives of one another and are unitarily conjugate by alternating layer signs. After that conjugation the two full matrices differ by rank at most \(L\). Thus **all** shifted singular CDFs differ by at most \(1/m\) simultaneously, and the disk and asymptotic spike locations agree. Yet the limiting values are \(q/(8k)\) and \(4q/(29k)\) by Theorem 1. Taking the least such even \(k\) keeps the separation bounded away from zero as \(q\) grows.

## 4. Random cuts and reversals

### Theorem 4. Joint transition for a thinned cycle lift

Fix \(L>q\), put \(N=Lm\), take a uniform independent permutation lift of \(C_L\), and retain each lifted arc independently with probability \(p\). Put
\[
              r=-1/q,\quad c_q=(1-r)^{-2},\quad R(h)=c_q(1-r^h).
\]
A gap of size \(h\) is a path of \(h\) vertices between successive deleted arcs in a permutation cycle. A lone deletion on a cycle makes one gap of the full cycle length. Exactly,
\[
                T=N/(q+1)+\sum_{\rm gaps}R(h).                         \tag{12}
\]
Thus the probability of retaining the original lifted value is \(p^N\).

For fixed \(0<p<1\) one has
\[
 \frac TN\longrightarrow \theta=\frac{q-(q-1)p}{q+p},\qquad
 Nv_q\longrightarrow\theta^{-1},\qquad
 \frac{T-N\theta}{\sqrt N}\ \Rightarrow
 {\cal N}\left(0,(1-p)\mathbb E[(R(H)-aH)^2]\right),                 \tag{13}
\]
where \(H\) is geometric on the positive integers with success probability \(1-p\), \(a=(1-p)\mathbb E R(H)\). Limits without a distribution symbol here are in probability. The eigenvalue law tends to \(\delta_0\), and
\[
 \nu_{A,z}\longrightarrow
 \sum_{h\ge1} h(1-p)^2p^{h-1}\nu_{J_h,z},\qquad
 \frac{-\log s_{\min}(M)}{\log N}\longrightarrow\frac{\log q}{\log(1/p)},    \tag{14}
\]
where \(J_h\) here denotes the nilpotent path shift.

In the critical window \(N(1-p)\to\lambda\in[0,\infty)\), let \(K\) have Poisson law of mean \(\lambda\). Given \(K=k\), let \((X_0,\ldots,X_k)\) be uniform on the probability simplex (take \(X_0=1\) for \(k=0\)). With \(\mathfrak h\) uniform measure on the unit circle, jointly
\[
 \left(T-N/(q+1),\ \mu_A,\ -N^{-1}\log s_{\min}(M)\right)
 \ \Rightarrow
 \left(c_q K,\ X_0\mathfrak h+(1-X_0)\delta_0,
       \log q\,\max_{1\le j\le K}X_j\right),                            \tag{15}
\]
with empty maximum zero. Despite this randomness the shifted singular laws converge in probability at every fixed \(z\) to the law of \(|z-U|\), \(U\sim\mathfrak h\). For a fixed cut count we use a uniformly chosen subset of deleted tails, also defining this law when the count has probability zero. For a fixed positive count the limiting positive-\(\varepsilon\) pseudospectrum is the disk of radius \(1+\varepsilon\). With no cuts it is the closed \(\varepsilon\)-neighborhood of the circle. These limits are in Hausdorff distance in probability.

*Proof.* On a cycle the uniform solution in (1) costs \(h/(q+1)\). On a path with vertices \(1,\ldots,h\), \(h\ge2\), put \(x_1=0,\ x_{i+1}=(1-x_i)/q\) through \(i=h-2\), and \(x_h=1\). Put \(y_h=1,\ y_{h-1}=0,\ y_i=(1-y_{i+1})/q\) going backwards from \(h-2\) to one. These are feasible in (1) and have the same mass by reversal of the interior recurrence. Summing the geometric progression gives \(h/(q+1)+R(h)\), also one for \(h=1\). Additivity proves (12).

Relabel successively around the layers to make all but the last matching identities. The remaining permutation is uniform on \(m\) labels, each label standing for a chain of \(L\) vertices. The expected number of cycles on \(j\) labels is \(1/j\), by choosing the labels and their cyclic order. On any cycle of length \(l\), writing \(t=1-p\), a given cut position starts a gap of length \(h<l\) with probability \(t^2p^{h-1}\), or of length \(l\) with probability \(tp^{l-1}\). Replacing this last term by the infinite geometric tail in the expected reward changes it by at most \(2c_q tp^{l-1}|r|^l\) per position since the constant parts cancel. The expected total absolute error is bounded by \(2c_q L\sum_{j\ge1}|r|^{Lj}\). Moreover, conditional on the lift,
\[
                  \Pr(|T-\mathbb E[T\mid A_{\rm lift}]|>s\mid A_{\rm lift})
                  \le 2e^{-2s^2/N} .                                  \tag{16}
\]
This is the independent bounded differences inequality using (1). The drift is \(1/(q+1)+tc_q(1-tr/(1-pr))=\theta\).

For the fluctuation, break one edge in each unthinned cycle and concatenate into a line, coupling the original edge bits to the consecutive positions. This costs at most twice the cycle count in \(T\), which is \(O_{\mathbb P}(\log m)\) by the mean just computed. On a line the complete gaps are iid geometric waiting times until the terminal truncation. More precisely take iid \(H_j\) and the last index \(J\) with \(\sum_{j\le J}H_j\le N\), treating a final gap of length zero as absent. The remaining length is \(O_{\mathbb P}(1)\) by the geometric run tail. After subtracting \(N\theta\) the error from replacing the reward sum by \(\sum_{j\le J}(R(H_j)-aH_j)\) is \(O_{\mathbb P}(1)\). The law of large numbers gives \(J/N\to t\). On a window of length \(\delta N\) on each side of \(\lfloor tN\rfloor\), Kolmogorov's maximal inequality for the centered increments bounds the probability of discrepancies above \(\epsilon\sqrt N\) by \(O(\delta/\epsilon^2)\). Send \(\delta\) to zero and use the ordinary iid central limit theorem. The variance is positive because \(R(h)/h\) is nonconstant.

For fixed \(h\) its gap count divided by \(N\) tends to \(t^2p^{h-1}\) by the exact probabilities, negligible short cycles and bounded differences (one edit changes at most three gap indicators in the count). The limiting vertex fractions sum to one. This proves the two weak laws in (14) and the text preceding it by truncation, since a path has only zero eigenvalues. The longest gap \(h_{\max}\) satisfies \(h_{\max}/\log N\to1/\log(1/p)\). The upper bound is a union bound over the \(N\) starting points for \(h-1\) consecutive retained edges on cycles of length at least \(h\). For the lower bound take \(h\) just below the asserted scale, discard cycles shorter than \(2h\) (expected vertex cost \(O(h)\)), and use \(\gg N/h\) disjoint trials of \(h-1\) successes followed by a cut. Each trial has probability \(p^{h-1}t\). Finally
\[
       q^{h-1}\le\|(I+qJ_h)^{-1}\|\le(q^h-1)/(q-1)
\]
by the corner entry and geometric series. Intact cycles have score floor at least \(q-1\), proving the last part of (14).

In the critical window the binomial number of deletions converges to \(K\). Condition on \(k\) deleted tails. They fall in distinct chains with probability tending to one for fixed \(k\). Relabel these as marks \(1,\ldots,k\). Write \(x_i\) for the number of unmarked labels after mark \(i\) before the next mark and \(x_0\) for labels in cycles without marks. For each weak composition of \(m-k\) into these \(k+1\) counts there are \(k!(m-k)!\) permutations. Choose the permutation induced on marks, ordered lists for the gaps, then a permutation of the unused labels. Thus \(x/m\) converges to uniform simplex measure by Riemann sums. Physical gap lengths are \(L(1+x_i)\) up to differences of the two cut offsets, bounded by \(L\). Intact cycles have total fraction \(x_0/m\), and cycles of bounded length carry vanishing fraction by the cycle count. Their root-of-unity grids converge to \(\mathfrak h\) on long cycles. Equation (12) and the inverse estimates now give (15), first for fixed \(k\), then by tightness. This also covers the unthinned \(d=1\) cycle cover, whose eigenvalues all have modulus one.

A bounded number of cuts changes each singular CDF by \(O(1/N)\), proving its deterministic limit. If a path has length \(h\), the test vector \((1,z,\ldots,z^{h-1})\) for \(|z|\le1\) gives a residual ratio at most \(1/\sqrt h\). For \(|z|\ge1\) use the same vector with \(z/|z|\) and the triangle inequality. The lower bound \((|z|-1)_+\) follows from the contraction norm. This proves the disk assertion since a path length diverges whenever \(k>0\) is fixed, and also for fixed \(0<p<1\). Without cuts the operator is normal and the largest cycle diverges. \(\square\)

**The logarithmic defect.** In (15), for \(0<|z|<1\) the log determinant per vertex converges in distribution to \((1-X_0)\log|z|\). Each path contributes its length times \(\log|z|\), and an intact cycle of length \(l\) contributes \(\log|1-z^l|\), negligible in aggregate after division by \(N\). The integral of the log against the limiting singular law is zero by the angular mean. Thus even convergence of every shifted singular law together with bounded operator norm leaves a random term in Girko's formula. The no-cut threshold is sharp since \(p^N\to1,e^{-\lambda},0\) in the respective regimes \(N(1-p)\to0,\lambda\in(0,\infty),\infty\).

### Independent reversals

On an undirected cycle of length \(n>q\) orient edges forward independently with probability \(p\in(0,1)\), backward otherwise. Every orientation is \(q\)-free. A mixed orientation is acyclic, so its ESD is \(\delta_0\). Nevertheless if \(u=p(1-p)\), then
\[
 \frac{T}{n}\longrightarrow
 \frac{u^2 r^3+u^2 r^2+2ur-r+u}{1-r+ur+u^2r^3}                         \tag{17}
\]
in probability. In particular the reciprocal of this expression is the limiting \(nv_q\). A single reversal changes \(T\) by at most one since both possible graphs lie within one unit below the cost of the common deletion.

To prove (17), split a mixed orientation into directed arms from sources to sinks. An arm of \(h\) edges lists the \(h\) vertices after its source. Put \(g(h)=h/(q+1)+R(h)-1\) and \(\alpha(h)=(1-r^{h-1})/(1-r)\). Exactly,
\[
 T=\#\{\text{sinks}\}+\sum_{\text{arms}} g(h)
                 +q^{-1}\sum_{\text{sources}}\min(\alpha(h_1),\alpha(h_2)).
\]
Use \(x=y=1\) at each sink, the path solution on the interiors and \(x=0\) at each source. To cover the source when neither arm has length one, change the first mass of a cheaper arm from zero to \(1/q\) and propagate the recurrence to the penultimate site. The cost increases by \(\alpha(h)/q\). An adjacent sink suffices for free. In the packing, the residual capacity at the first arm vertex before charging the source is \(1-y_1=\alpha(h)\) by the backward recurrence, including zero for an adjacent sink. Thus \(y_{\rm source}=\min\alpha/q\) is feasible and gives equality.

The density of sources and of sinks tends to \(u\). Successive pairs of opposite runs in an infinite iid string have independent lengths \(H_p,H_{1-p}\), where the subscript denotes geometric success probability. Choose the pairing across sources. Closing the string changes at most the boundary runs and their adjacent source terms, of total size \(O_{\mathbb P}(1)\) by geometric tails. The renewal law of large numbers thus gives rate \(u(1+\mathbb E g(H_p)+\mathbb E g(H_{1-p})+\mathbb E\min\alpha/q)\). For the last expectation let \(B_+,B_-\) be the expected maximum and minimum of \(r^{H_p-1},r^{H_{1-p}-1}\). Conditioning on whether either exponent is zero and using the sign of \(r\) gives
\[
 B_+=1-u+ur B_-,\qquad
 B_-=u\big((1-pr)^{-1}+(1-(1-p)r)^{-1}-1\big)+ur B_+ .
\]
Then \(\mathbb E\min\alpha=(1-B_+)/(1-r)\). Substitution and the geometric series for \(\mathbb E R(H_s)\) give (17). The cycle support is essential to the safety argument. On an arbitrary initially \(q\)-free graph, a proposed reversal of \(u\to v\) is safe exactly when removing this arc leaves no \(u\)-to-\(v\) path of length at most \(q-1\), since any new short cycle must use the reversed arc.

## 5. Sparse conditioning and simultaneous alteration

### Theorem 5. The game below the uniform degree concentration scale

In the loopless independent directed graph on \(N\) vertices with arc probability \(p\), put \(d=(N-1)p\to\infty\).

* Under conditioning on \(\mathrm{QFree}(q)\), if \(d^{q-1}=o(N)\) then \(Nv_q/(1+qd)\to1\) in probability.
* In the **unconditioned** graph simultaneously erase every arc lying on any cycle of length at most \(q\). If \(d^{q-1}=O(N)\) and \(p\le1-\epsilon\) for fixed \(\epsilon>0\), put \(D=d(1-p)^{d^{q-2}}\). Then \(Nv_q/(1+qD)\to1\) in probability.
* On an arbitrary deterministic \(q\)-free support regular of degree \(s\) on both sides, independent retention with \(d=sp\to\infty\) gives \(Nv_q/(1+qd)\to1\) in probability without a relation between \(d^{q-1}\) and \(N\).

In the common subcritical range \(D/d\to1\). At the boundary the alteration factor need not tend to one. These are asymptotic equivalents, including when the minimum degree is a poor estimator of the value.

*Proof.* First consider a template for any of these models with effective degree \(D\to\infty\). Fix \(0<\eta<1\). Suppose uniformly at every vertex the lower outdegree tail below \((1-\eta)D\) has probability \(o(1/D)\), and
\[
 \mathbb E\left[(1+d^-)\mathbf1_{\{d^->(1+\eta)D\}}\right]=o(1).
                                                                         \tag{18}
\]
For a cover put mass \(1/(1+q(1-\eta)D)\) everywhere and add one at each deficient vertex. The extra mass is \(o_{\mathbb P}(N/D)\) by Markov's inequality. For a packing start at \(1/(1+q(1+\eta)D)\) everywhere and erase the mass at every excessive indegree vertex and at all its predecessors. This zeros the offending columns and cannot increase any other score. By (18) only \(o_{\mathbb P}(N)\) vertices are lost. Apply (1), then let \(\eta\downarrow0\). The third assertion follows at once by binomial Chernoff bounds and Cauchy–Schwarz using the second moment \(O(d^2)\).

For conditioning, an increasing event has conditional probability at most its original probability. Indeed two increasing functions on a Bernoulli product have nonnegative covariance by conditioning on the last bit and induction, with final bit contribution \(p(1-p)\) times a product of nonnegative mean increments. Apply this to the complement of the decreasing conditioning event. This also bounds expectations of increasing nonnegative functions, proving (18) with \(D=d\).

For the lower tail fix \(i\) and reveal all arcs except those out of \(i\). In a feasible remainder exactly the targets \(j\ne i\) with **no** path \(j\to i\) of length at most \(q-1\) are allowed. A simple cycle through \(i\) uses a single outgoing arc there. Thus the allowed bits remain independent Bernoulli and the others are forced absent. Except on an increasing event of probability \(O_q((1+d^{q-2})e^{-c d})\), the forbidden set has size at most \(\sum_{h=1}^{q-1}(2d)^h\). Indeed a larger backward ball requires a vertex of indegree above \(2d\) at distance at most \(q-2\) from \(i\). Sum over simple paths of length \(h=0,\ldots,q-2\) ending at \(i\). The incoming arcs at the starting vertex are independent of the specified path in the original product, giving the bound by \(\sum_h N^hp^h e^{-c d}\). One can use the same event in the remainder, with the unrevealed row set to zero, so it is measurable and the monotonicity estimate applies. The forbidden set is \(o(N)\) on the good event. The resulting binomial lower tail proves the first assertion. This argument avoids dividing a small unconditional error by a potentially very small conditioning probability.

For simultaneous deletion the very same allowed targets determine the surviving row, using the **original** remainder even when it contains short cycles elsewhere. Run backward breadth-first exploration from \(i\), excluding \(i\) as a possible new predecessor. Write \(F_0=1\) for the first frontier size and \(U_0=N-1\) for the unseen count. At each step
\[
 F_{j+1}\mid\text{past}\sim{\rm Bin}(U_j,1-(1-p)^{F_j}),\qquad
 U_{j+1}=U_j-F_{j+1}.
\]
Indeed each unseen vertex tests fresh bits into the new frontier. The final retained outdegree given the exploration is \({\rm Bin}(U_{q-1},p)\).

For every fixed tolerance, \(F_j/d^j\) is within that tolerance of one through \(j=q-2\) except with probability \(O(e^{-c_\eta d})\). Inductively \(U_{j-1}/(N-1)=1-o(1)\) and \(pF_{j-1}=o(1)\) on the preceding good events because \(d^{q-2}=o(N)\). The conditional mean is therefore \(d F_{j-1}(1+o(1))\). Taking successively slightly wider fixed tolerances and applying the binomial tail proves the claim over the fixed number of stages. Now \(U_{q-1}\) is conditionally binomial with mean \(U_{q-2}(1-p)^{F_{q-2}}\). Since \(d^{q-2}|\log(1-p)|=O(1)\), the survival factor is bounded below and the relative error in this mean against \((N-1)(1-p)^{d^{q-2}}\) can be made arbitrarily small with exponentially small failure. Two more binomial estimates give both relative outdegree tails around \(D\) with probability \(O(e^{-c_\eta d})\). Transposition gives the indegree estimate, and domination by the original indegree gives the second moment bound for (18). The same argument includes an empty range of intermediate exploration stages. \(\square\)

For comparison, if \(d\) stays bounded then for \(p=d/(N-1)\) the number of sinks before conditioning has binomial law with success probability \((1-p)^{N-1}\), bounded below away from zero. A lower deviation of the sink count is increasing in the arcs, so conditioning cannot increase its probability. Deletion cannot reduce the count. Each sink costs at least one in (1), so \(v_q=O_{\mathbb P}(1/N)\) in both cases. The results provide high-probability CH in the sparse regimes where the displayed equivalents tend to zero. They do not extrapolate a threshold at linear degree from a sublinear asymptotic.

### An exact series at bounded mean degree

In the independent graph take \(p=c/N\), \(0<c\le1/2\). After either conditioning or simultaneous alteration,
\[
 Nv_q\ \longrightarrow
 \left(\sum_{\mathcal T}
 \frac{T(\mathcal T)c^{|\mathcal T|-1}e^{-2c|\mathcal T|}}
      {|\operatorname{Aut}\mathcal T|}\right)^{-1}
 \quad\text{in probability},\qquad \mu_A\longrightarrow\delta_0.
\]
The sum uses one representative of every finite tree with one orientation per edge, including the isolated vertex. It is absolutely convergent and computable by (1) with a tail bound from the omitted vertex mass.

Indeed for a fixed oriented tree on \(j\) vertices the expected count of weak components of this type in the original graph is
\[
 \frac{(N)_j}{|\operatorname{Aut}\mathcal T|}
 p^{j-1}(1-p)^{2j(N-j)+j(j-1)-(j-1)} .
\]
Dividing by \(N\) gives the stated weight in the limit. In the second factorial moment distinct components must be disjoint, and the disjoint contribution is asymptotic to the square of the mean since only a fixed number of absent arcs between the components are double-counted. Thus each normalized count concentrates. The total limiting mass of vertices in these components equals
\[
 \sum_{j\ge1}\frac{j^{j-1}(2c)^{j-1}e^{-2cj}}{j!}=1 .
\]
Indeed there are \(2^{j-1}j^{j-2}\) labeled oriented trees by the Prüfer code, with the singleton counted once. The rooted series \(R(x)=\sum j^{j-1}x^j/j!\) solves \(R=xe^R\) by Lagrange inversion. Its increasing branch satisfies \(R(te^{-t})=t\) for \(0<t<1\), and monotone convergence includes \(t=1\). Truncate at any fixed size and use \(0<T(\mathcal T)\le|\mathcal T|\) on the rest, including all non-tree components with the analogous order bound. This proves the first limit by additivity, and the second since every oriented tree is nilpotent. Alteration preserves these entire components. Conditioning has limiting probability \(\exp(-\sum_{j=2}^q c^j/j)>0\), by the same factorial moment count as in §2 with disjoint cycles contributing \(c^j/j\) and overlapping cycles costing \(O(1/N)\). Hence convergence in probability survives conditioning as well.

## 6. Prime irregular expanders with exact game and resolvent bounds

### Theorem 6. Two degrees in every cell

Let \(b=qd+1,\ d\ge2\), let \(m\) be prime, and choose \(1\le k<h<m\). Replace each vertex of \(B=I(b,d)\) by two types, each with labels in \(\mathbb Z_m\). For every base arc \(i\to j\) and ordered pair of types \(a,c\), choose a set \(S_{ia,jc}\subset\mathbb Z_m\) of size \(k_a\), where \(k_1=k,\ k_2=h\). Put arcs
\[
               (i,a,x)\longrightarrow(j,c,x+s),\qquad s\in S_{ia,jc}.
\]
Every choice is \(q\)-free, strongly connected and prime. Exactly half the vertices have each of the two outdegrees \(2dk,2dh\), every indegree is \(d(k+h)\), and
\[
       n=2bm,\qquad \delta^+/n=\frac{dk}{bm},\qquad
       v_q=\frac{1+qdk}{bm}<1 .                                       \tag{19}
\]

Write \(\widehat S(l)=\sum_{s\in S}e^{2\pi i ls/m}\),
\(K=\max_{S,l\ne0}|\widehat S(l)|/|S|\), and \(P_D\) for the uniform outgoing walk. Its stationary law is uniform and
\[
 \frac{L_{b,d}}d\le\sigma_2(P_D)\le\max\{L_{b,d}/d,K\}.                  \tag{20}
\]
For independent uniform subsets of the prescribed sizes and every \(u\ge0\),
\[
                         \Pr(K>u)\le16bd(m-1)e^{-ku^2/4}.              \tag{21}
\]
In particular for fixed \(q,d\) and \(k/\log m\to\infty\) both the second singular value and second eigenvalue modulus equal \(L_{b,d}/d<1\) with probability tending to one.

There is also a finite pseudospectral formula. Put \(Z=A/(d(k+h))\), \(R_0=(k,h)^\top(1,1)/(k+h)\), \(C_\alpha=(\lambda_\alpha/d) R_0\), and \(\beta=\sqrt{2(k^2+h^2)}/(k+h)\). With \(g(z)=\min_\alpha s_{\min}(zI_2-C_\alpha)\),
\[
 \min\{g(z),(|z|-\beta K)_+\}\le f_Z(z)\le \min\{g(z),|z|+\beta K\}.   \tag{22}
\]
The two-dimensional floors are explicit. For \(c=\lambda_\alpha/d\) put \(F=2|z|^2-2\operatorname{Re}(\bar z c)+|c|^2\beta^2\). The squared floor is \((F-\sqrt{F^2-4|z(z-c)|^2})/2\). The top eigenvalue of \(Z\) is one, and its second modulus is \(L_{b,d}/d\) whenever \(\beta K<L_{b,d}/d\).

*Proof.* Projection gives the gap. Counting gives the degrees. Use the same probability on both sides of the game, uniform on the \(bm\) low vertices. Low rows score \((1+qdk)/(bm)\) and high rows score \(qdh/(bm)\), at least as much. Low columns against that row law score the first quantity, and high columns score \(qdk/(bm)\). This proves (19).

For strength, follow step one around the base in high type. At a given high cell one circuit admits two different total increments since \(h\ge2\). At least one is nonzero and generates \(\mathbb Z_m\). Directed repetitions reach every label. Paths to and from this cell exist at type level, and each fixed sequence of increments acts bijectively on labels. This proves strength.

A pair in the same base cell has distinct outgoing sets, by different degrees for different types and by absence of a nonzero period of a proper nonempty subset of \(\mathbb Z_m\) within a type. A module containing such a pair therefore meets another base cell. The projection of a module meeting at least two cells is a module of \(B\). Indeed a base vertex outside the projection distinguishing two projected vertices forces a distinguishing outside label, since all permitted type blocks have positive row and column sums. To see directly that \(B\) is prime, orient a pair in the module as \(i,i+r\) with \(1\le r\le\lfloor b/2\rfloor\). The successor \(i+1\) belongs to the module since it is hit by \(i\) and missed by \(i+r\) (\(r+d<b\)), or is already in the pair. An adjacent pair \(i,i+1\) forces \(i+d+1\), hit only by the latter. The pair \(i+1,i+d+1\) then forces \(i+2\) by the first argument. Iteration covers the base. Once all cells meet the module, any outside vertex sees a nonneighbor in its own cell and hence can have no edge either way to the module. Strength rules this out. Thus the construction admits no nontrivial substitution decomposition.

Fourier transformation of the labels reduces the adjacency to matrices with entries \(\widehat S_{ia,jc}(l)\) on allowed type pairs. At zero frequency the block is \(B\otimes (k,h)^\top(1,1)\), and the corresponding walk block is \((B/d)\otimes J_2/2\), with \(J_2\) here the all-ones matrix. Each incoming type contributes \(1/2\) to the full walk column sum, proving double stochasticity. The entrywise moduli of all other walk blocks are bounded by \(K\) times this nonnegative zero block. Taking absolute values of test vectors gives operator norm at most \(K\). For \(Z\) the corresponding bound is \(\beta K\). The zero block of \(Z\) splits by base Fourier modes into the \(C_\alpha\). Taking minima over this orthogonal sum proves (20), (22) and the eigenvalue assertions. Trace and determinant of the two-dimensional Gram matrix give the floor formula. For the entire profile at any \(m\) one can take the minimum including the explicit nonzero Fourier blocks.

For (21), the population of real or imaginary parts of a nontrivial character has mean zero and lies in \([-1,1]\). The moment generating function of a sum sampled without replacement is at most that for independent draws, by the elementary symmetric mean inequality applied to the exponentials. The usual bounded-sum bound is \(2\exp(-k_a v^2/2)\) at relative deviation \(v\). Take \(v=u/\sqrt2\) and sum over the two parts, \(4bd\) blocks and \(m-1\) frequencies. \(\square\)

**Density and expansion.** For \(k/m\to p_1,\ h/m\to p_2\) with \(0<p_1<p_2<1\), the degree difference is a positive fraction of the order, while the limiting density and value are \(p_1 d/(qd+1)\) and \(p_1 qd/(qd+1)\). For any set of uniform mass \(s\) the outgoing stationary flow satisfies \(Q(S,S^c)\ge(1-\sigma_2)s(1-s)\), by centering its indicator. Thus these are expanders. Sending \(d\to\infty\) after the sheet limit gives \(\sigma_2\to q\sin(\pi/q)/\pi<1\). Taking \(p_1\) arbitrarily close to one then brings density arbitrarily close to \(1/q\). The relative degree spread necessarily shrinks in this last prescription. The two parameters in (19) quantify the tradeoff.

For an explicit alternative take any prime \(m\ge5\), \(k=m-2,\ h=m-1\) and omit the first two or first one residues respectively in every mask. Then \(K\le2/(m-2)\) by complementation. For a deterministic choice with fixed positive relative spread one may enumerate masks until (20) is certified with \(K\) below any fixed target in \((0,L_{b,d}/d)\), guaranteed eventually by (21). A purely rational sufficient test uses \(\sum_{l\ne0}|\widehat S(l)|^{2j}=m\sum_x (1_S^{*j}(x))^2-|S|^{2j}\) by Parseval, where \(*\) denotes cyclic convolution. A single mask with this quantity below \((u|S|)^{2j}\) has every ratio below \(u\). Enumeration with increasing \(j\) succeeds whenever a strictly better mask exists.

For context [Shen's additive girth bound](https://doi.org/10.1007/s003730200048) gives \(g\le n/\delta^++73\) for positive minimum degree. Thus when \(q+1>73\) it gives the upper envelope \(1/(q+1-73)\) on \(\delta^+/n\). Formula (19) approaches the conjectured smaller envelope from below. [Hamburger–Haxell–Kostochka](https://doi.org/10.37236/1020) give directed-triangle forcing bounds above the reciprocal triangle length, with separate degree hypotheses. Those are fixed-length upper benchmarks and do not yield an all-\(q\) comparison curve. None of these constructions improves a universal upper bound.

## 7. What a singular-value test must retain

For a nonnegative matrix \(X\) the unstructured pseudospectral abscissa and radius coincide for every \(\varepsilon>0\). They equal the unique \(r>\rho(X)\) with \(f_X(r)=\varepsilon\). Indeed outside the Perron circle the Neumann expansion gives \(|(zI-X)^{-1}|\le(|z|I-X)^{-1}\) entrywise. The positive-real resolvent norm decreases strictly from infinity to zero, since increasing the argument from \(r\) to \(s\) bounds each term by \(r/s\) times its previous size. In particular for \(\rho(X)\le1\) the discrete Kreiss constant is \(\sup_{r>1}(r-1)/f_X(r)\). This reduction uses positivity, but extremizing the resolvent discards the signs relevant at the negative score shift.

### Theorem 7. A certified truncation of the Hermitized inverse

The score matrix is invertible because its determinant is \(1\bmod q\). Let \(M=\sum_{i=1}^n s_i l_i r_i^\top\) be a real singular decomposition with \(s_i\) **increasing**. Retain any initial segment \(i\le k\), and write \(P_l,P_r\) for the orthogonal projections onto the remaining left and right spaces. Define
\[
 y_0=\sum_{i\le k}\frac{r_i^\top\mathbf1}{s_i}l_i,\qquad
 e=\frac{\|P_r\mathbf1\|}{s_{k+1}}\quad(k<n),\qquad e=0\quad(k=n).
\]
Weighted CH holds whenever both bounds below are satisfied.
\[
 (y_0)_j\ge e\|P_l e_j\|\quad(1\le j\le n),\qquad
 \mathbf1^\top y_0\ge1+e\|P_l\mathbf1\|.                              \tag{23}
\]
Here \(e_j\) is a coordinate vector. A version requiring just a floor and a proposed vector \(y\) uses
\[
 \min_j y_j\ge b_0,\qquad \mathbf1^\top y\ge1+\sqrt n\, b_0,\qquad
 b_0=\frac{\|\mathbf1-M^\top y\|}{q f_A(-1/q)} .                       \tag{24}
\]
One may replace either singular denominator by a certified positive lower bound. More generally, for a reference score matrix \(M_0\) with floor \(s_0\) and \(\|M-M_0\|\le\delta<s_0\), use
\[
           b_0=\frac{\|\mathbf1-M_0^\top y\|+\delta\|y\|}{s_0-\delta}.
\]
This works simultaneously on every such perturbation, including a random one on a norm event.

*Proof.* The two diagonal blocks of the squared Hermitization are \(MM^\top,M^\top M\). The missing term of \(M^{-\top}\mathbf1\) lies in \(\operatorname{ran}P_l\) and has norm at most \(e\). Pair against the projections of the indicated test vectors. Under (23) the full inverse vector is a packing of mass at least one. The residual estimate (24) follows from \(\|M^{-\top}\|=1/s_{\min}(M)\), and the perturbation version by the triangle inequality. Apply (1). The margins \(e\|P_l v\|\) are exact worst-case errors against a single test vector \(v\) given only the subspace and radius of the missing term, by choosing a parallel error. \(\square\)

There is also a centered test which does not require a provisional strategy. In \(u=\mathbf1/\sqrt n\) and \(u^\perp\) coordinates write
\[
                 M=\begin{pmatrix}\alpha&b^\top\\ c&F\end{pmatrix}.
\]
For \(n>1\) suppose \(s=s_{\min}(F)>0\). Then
\[
        s\ge\sqrt{n-1}\|b\|,\qquad \alpha+\|b\|\|c\|/s\le n             \tag{25}
\]
suffice. In fact \(g=F^{-\top}b\) has \(|g_j|\le\sqrt{1-1/n}\|b\|/s\) in the original vertex coordinates. The probability \((u-g)/\sqrt n\) has all dual scores \((\alpha-c^\top g)/n\). This proves (25) and identifies the correction lost in the norm bound. Here \(s/q\) is the floor at \(-1/q\) of the compression of \(A\) to \(u^\perp\). The game uses the two couplings to constants as well as that compressed pencil.

For an application where the uniform dual fails, use a completely joined cyclic sequence of \(q+1\) independent cells of arbitrary positive sizes \(m_i\). The equalizing cover totals satisfy \(x_{i+1}=(1-x_i/m_i)/q\), and the packing totals satisfy the backward analogue. These recursions are contractions around the cycle on \([0,1/q]\), with image in \([(q-1)/q^2,1/q]\). Spreading uniformly inside cells gives the two full inverse vectors. Their common sum is at least one by summing the equations, strictly larger if any \(m_i>1\). Hence the full test (23) succeeds, with strict margins in the latter case. One arbitrarily large cell and the rest singletons make \((1+q\Delta^-)/n>1\). In fact (23) allows any selection of pairs if the denominator is the least omitted singular value. In this example the cell constants reduce both \(M\) and its transpose. Retaining just the \(q+1\) singular pairs of that restriction gives \(P_r\mathbf1=0\), so all the other modes may be discarded.

**Exact hereditary criterion.** For a fixed graph, every nonempty induced subgraph satisfies weighted CH if and only if there is no induced score matrix \(M_S\) with
\[
 M_S^{-1}\mathbf1>0,\quad M_S^{-\top}\mathbf1>0,\qquad
 \mathbf1^\top M_S^{-1}\mathbf1<1.                                    \tag{26}
\]
Indeed the two vectors in (26) are equal-mass optimal solutions of (1). Conversely take a least-order induced failure and use the positivity conclusion of [DATG 2, Theorem 13](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md). This is a test for the hereditary assertion. Failure on an induced graph alone does not assert failure on its supergraph. On the positive locus the last quantity in (26) is also the unique coefficient \(w\) in \(\det(M_S-tJ)=\det M_S(1-tw)\). The distinction between knowing this coefficient and knowing the signs of the inverse vectors matters even with the entire shifted singular family.

## 8. Switching, positivity and loss of logarithmic mass

### Theorem 8. A random game with deterministic orthogonal similarity class

For every \(q\) and \(L\ge q+1\) there are \(2^L\) labeled choices of a strong \(q\)-free graph of the same order, related by orthogonal conjugacies fixing \(\mathbf1\). Thus every shifted singular list, ESD, pseudospectrum, and trace or constant-vector matrix element of every \(*\)-polynomial is common to them. There is a number \(0<\beta_q<1\), explicit below, for which the two constant choices have values \((q+1)/L\) and \((q+\beta_q)/L\). With switches independently made with probability \(p\), equality at \(L=q+1\) has probability \((1-p)^{q+1}\). For fixed \(q\) as \(L\to\infty\),
\[
                        Lv_q\longrightarrow q+1-p(1-\beta_q)          \tag{27}
\]
in probability, with exponential concentration at each fixed tolerance. The graphs can be built with arbitrarily small \(s_{\min}(I+qA)\) at every choice without changing their values.

#### The child and its exact certificates

Put \(n_0=2q+1\), use the core \(B=I(n_0,2)\), and let \(M_B=I+qB,\ R=M_B^{-1}\). Add four sources \(s_0,s_1,s_2,s_3\) pointing to both 1 and 2. In the three additional head columns \(0,3,4\), respectively, use source supports \(\{s_0,s_i\}\) for \(i=1,2,3\). A switch complements these three supports within the sources. The reflection \(J_4/2-I_4\) on the sources, identity elsewhere, fixes the constants and implements the switch by conjugation. There are no incoming arcs to the sources in this child. Both versions remain \(q\)-free.

In the original child, the uniform core cover and packing extended by zero have mass one. Each source hits at least three core sites. In the switched child \(s_0\) hits only 1 and 2. Set
\[
 b=q(e_1+e_2),\qquad a^\top=b^\top R=e_0^\top-e_0^\top R,\qquad
 h=\max_j a_j,\quad t=1/(n_0h),\quad \beta_q=(1+t/n_0)^{-1}.
\]
Since \(a^\top M_B=b^\top\) and each column sum is \(n_0\), \(h\ge q/n_0\), so \(0<t\le1/q\). Choose \(j\) attaining the maximum. The switched cover and packing on the core are
\[
 x=\mathbf1/n_0+t R e_j,\qquad y=\mathbf1/n_0-t a .
\]
Extend the cover by zero, the packing by \(t\) at \(s_0\) and zero elsewhere. The definition of \(h\) gives \(y\ge0\). Since \(R\) is circulant, every entry is at least \(-h\) by the displayed formula for \(a\), proving \(x\ge0\). Now \(M_Bx=\mathbf1+t e_j\) and \(b^\top x=2q/n_0+th=1\). Every source is covered by the common heads alone. Also \(M_B^\top y+tb=\mathbf1\), and source packing constraints hold as \(t\le1\). The common mass is \(1+t/n_0\), since \(R\mathbf1=R^\top\mathbf1=\mathbf1/n_0\). This proves the stated child values \(1,\beta_q\).

One may append any fixed number \(s\ge2\) of disjoint parallel paths of length \(r\) in **vertices** to each child, all oriented from first to last. Every path vertex also points to all core vertices. There are no other new arcs inside a child. The extended certificates with zeros on the paths remain feasible since the core cover mass is at least one. The same orthogonal conjugacy works.

#### Joining and randomizing

Place the children in \(L\) slots and add all arcs from each slot to the next cyclically. This gives strength, and any closed walk using a join must use at least \(L\) joins. Independent slot conjugacies preserve all the all-ones blocks. If the child values are \(\alpha_i\in\{1,\beta_q\}\), the quotient game has diagonal \(\alpha_i\) and cyclic superdiagonal \(q\). Indeed for prescribed column totals the worst row in each slot gets at most the child value times its total plus the common external term, attained simultaneously by scaled child optimizers. The row version follows identically.

Let \(z_i\) solve \(qz_{i+1}=1-\alpha_i z_i\). The cyclic contraction as in §7 gives unique positive cover totals, and the reverse recursion gives positive packing totals with the same sum by pairing. Hence
\[
               v_q=1/\sum_i z_i,\qquad
               Lv_q=q+\sum_i\alpha_i z_i/\sum_i z_i .
\]
This proves both constant cases and the equality probability. Unroll the recursion for \(L\) steps. The products of fewer than \(L\) consecutive coefficients have means \((\mathbb E\alpha)^j\) by independence, and the final remainder has modulus at most \(q^{-L}/q\). Thus \(\mathbb E z_i=1/(q+\mathbb E\alpha)+O(q^{-L})\). Changing one coefficient changes \(\sum_i z_i\) by at most \((1-\beta_q)/(q(q-1))\), by summing the absolute differences in the recurrence and using \(z_i\le1/q\). The bounded differences inequality proves (27), since the average of the \(z_i\) is bounded away from zero at fixed \(q\).

On two paths of a single slot use opposite copies of \((1,z,\ldots,z^{r-1})\) with zero elsewhere. Their total is zero so all joins annihilate the vector. Consequently
\[
 f_A(z)\le\frac{|z|^r}{(\sum_{i=0}^{r-1}|z|^{2i})^{1/2}},
 \qquad s_{\min}(M)\le\left(\sum_{i=0}^{r-1}q^{2i}\right)^{-1/2}.       \tag{28}
\]
This holds even in the strong equality examples. \(\square\)

### The limiting ESD of the same strong graphs

There is a further distinction between this failure of positive reconstruction and the failure of logarithmic convergence. Fix \(L,q,s\) and let \(r\to\infty\). For **every** switching pattern,
\[
          \mu_A\longrightarrow(1-1/s)\delta_0+s^{-1}\mathfrak h,\qquad
          \nu_{A,z}\longrightarrow\operatorname{Law}(|z-U|),\quad
          U\sim\mathfrak h .                                           \tag{29}
\]
Thus \(s\) tunes the first limit without affecting the second or the values.

*Proof.* By conjugation take all children unswitched. For singular laws, compare to disjoint cyclic shifts on the paths and a zero matrix on the fixed vertices. The path closures, connections into the fixed cores, the fixed children and the joins together have bounded rank at fixed \(L,q,s\), so the singular CDF difference tends to zero.

For eigenvalues let \(F\) be the child before paths, of order \(f=n_0+4\), and put \(D(z)=\det(zI-F),\ W(z)=\mathbf1^\top(zI-F)^{-1}\mathbf1\). For the child \(G\) with paths the outer Fourier blocks are \(G+\omega J\) with \(\omega^L=1\). On the core the resolvent applied to ones is constant \(1/(z-2)\). This gives
\[
 W(z)=\frac{n_0}{z-2}+\frac4z+\frac{14}{z(z-2)},\qquad
 \phi(z)=1+\frac{n_0}{z-2}.
\]
Here 14 counts the source arcs. Solving backwards along a path contributes \(\phi(z)\sum_{j=1}^r(r-j+1)z^{-j}\) to the total response. The determinant lemma gives the polynomial identity
\[
 \det(zI-G-\omega J)=z^{(s-1)r}
 \left[z^r D(z)(1-\omega W(z))
      -\omega s D(z)\phi(z)\sum_{j=1}^r(r-j+1)z^{r-j}\right].           \tag{30}
\]
The apparent poles cancel. The bracket is monic of degree \(r+f\), its coefficient \(\ell^1\) norm is \(O(r^2)\), and for large \(r\) its lowest nonzero coefficient is fixed and nonzero, from the lowest term of \(-\omega sD\phi\). Strip this fixed power of zero.

Here is a short equidistribution argument for the remaining monic polynomial \(P\) with roots \(a_j\). Jensen's angular mean gives \(\int\log|P|=\sum\log^+|a_j|\) on the normalized unit circle. The positive part of the integrand is bounded by \(O(\log r)\) by the coefficient sum. Hence its absolute integral is \(O(\log r)\) and \(\sum|\log|a_j||=O(\log r)\) using the constant term. For any fixed positive integer \(k\), integration against \(e^{ik\theta}\) gives
\[
 -\frac1{2k}\sum_j e^{ik\arg a_j}\exp(-k|\log|a_j||)
\]
by the logarithm series, with unit roots obtained by radial \(L^1\) convergence (the singularity is bounded in absolute value by a constant plus \(|\log|\theta||\) near the root). Removing the exponential weights costs at most \(k\sum|\log|a_j||\) in the sum. Thus all nonconstant angular averages tend to zero and all but a vanishing fraction of radii approach one. This proves (29) by (30). In \(0<|z|<1\) away from the finitely many zeros of \(D\phi\), the bracket tends to \(-\omega sD(z)\phi(z)/(1-z)^2\). The normalized log determinant tends to \((1-1/s)\log|z|\) while the limiting singular log integral is zero. \(\square\)

The finite conjugacy is stronger than agreement of limiting Brown measures. It even preserves the eigenvalue law of \(\mathcal H(I+qA)\) after adding an independent unitarily invariant Hermitian perturbation, by conjugating both registers. The inverse-positivity question still uses the vertex cone, which the reflection does not preserve. These examples rule out recovering the value or testing equality from the stated spectral data. They cannot rule out a universal one-sided inequality, which would hold on both members of every pair.

## 9. Conclusions and exact checks

The effect of the sampling rule can be seen at a fixed interval base \(I(b,d)\), \(b=qd+1,\ d\ge2\). In the table \(m\) is the number of labels per base vertex, and the spectral scale is indicated in each row.

| Sampling rule | Spectral conclusion | Game |
| --- | --- | --- |
| Independent permutations per arc | New singular edge (6), second modulus \(L_{b,d}\) with high probability | \(m v_q=1\) exactly |
| Common cyclic voltage per step, prime \(m\) | Normal, planar random-walk law, second modulus tending to \(d\) | \(m v_q=1\) exactly |
| Independent Bernoulli entries in allowed blocks | Unit disk after division by \(\sqrt{dmp(1-p)}\), plus \(b\) escaping modes | \(v_q\to qdp/b\) |
| All allowed entries present | Quotient \(mB\) and zero on centered labels | \(v_q=(1/m+qd)/b\) |

Equations (15) and (29) separate weak singular convergence from logarithmic convergence. Theorem 8 separates even exact finite orthogonal data from positivity. Theorem 7 shows how to restore a sufficient test using oriented singular vectors and the vertex coordinates. The general weighted CH inequality remains open here. In particular this paper does not establish logarithmic uniform integrability for independent per-arc permutation covers of every regular base, or a general typical-value law under dense short-cycle conditioning.

### Reproduction

Run the [standalone Python verifier](verify_astra_datg33.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg33_directed_random_matrix_theory_girko_and_typical_qfree_allq/verify_astra_datg33.py
```

The script uses integer and rational arithmetic. It reads no data files. Integer streams select reproducible points of finite sample spaces. No test infers a probability bound or an asymptotic from a simulated frequency.

* **Linear algebra and games.** Newton power sums yield the full characteristic polynomial on the audited matrices. Fraction-free pivoted determinants independently test evaluations, the score determinant, its squared Gram determinant, and on selected examples the full identity \(\chi_{\mathcal H(M)}(z)=\chi_{MM^\top}(z^2)\). The simplex implementation starts at the slack basis of (1), uses Bland's rule and verifies the packing and the cover extracted from the final tableau. Other tests bypass optimization by checking both sets of inequalities and equal masses.
* **Lifts and random supports.** The suite tests 14 two-sheet decompositions including irregular bases, seven voltage covers, 720 conditioned circulant candidates, 192 interval masks, 12 finite character averages, six unitary and stochastic products and 12 strict deletion losses. For two sheets it compares determinant and shifted Gram factorizations in the symmetric and antisymmetric spaces. Dense tests include 12 pairs of quotient bounds, projected covariance sums and complementary blocks. The cyclic product check compares whole characteristic polynomials.
* **Free and probabilistic identities.** The script compares 3,060 signed-word traces obtained by free reduction to noncrossing cumulant sums, checks 17 inverse moment series through order nine and 100 rational edge parameters. It covers 1,848 cut patterns with the mixed orientations also tested, 46,232 marked permutation instances, 1,008 row experiments for conditioning and simultaneous deletion, and 143 labeled oriented trees of orders one through four. The row tests compare exact Bernoulli integer weights with the predicted binomial weights.
* **Extremal tests.** In six irregular graphs on \(14(2q+1)\) vertices, every pair is closed under distinguishing outside vertices. The least module containing a pair is obtained this way since uniformity against one fixed member entails uniformity against every member. The Fourier checks use the integer convolution budget in §6 with \(m=7,k=3,h=5\) and ratio \(2/3\). Here \(\beta(2/3)<3/4<\cos(\pi/(2q+1))=L_{2q+1,2}/2\). Seven unequal-cell examples certify a positive rational floor by leading principal minors of a shifted Gram matrix and then check (24) with a nonzero residual. The switching tests include 26 certificates, exact orthogonal intertwining after clearing denominators, the antisymmetric path residual and nine evaluations of (30) after multiplying over the outer phases.

The finite checks are regression tests for the stated identities. The all-\(q\) implications and probability limits use the arguments above and the cited external theorems. No Lean formalization or literature-wide priority claim is made.


# Directed return clocks, harmonic capacity and the modulus of a cycle

**Directed Algebraic & Topological Graph Theory · Pillar 41 · Every integer \(q\ge2\)**

## Abstract

A forbidden return bounds the duration of each excursion and restricts the words that can carry a circulation. We use both facts. The excess of Kemeny's constant over its fixed-order minimum is half a sum of squared coefficients of variation of return times. A second visit to a predecessor set converts this excess into a sufficient condition for weighted Caccetta–Häggkvist. A separate certificate uses the sites of last exits between electrodes. It is exact on irregular graphs where both uniform and stationary averaging fail.

On the tight interval of order \(qd+1\), the optimal arc density for cycle modulus is affine in the step. Its intercept stays zero up to a critical exponent and then becomes positive. We construct matching distributions on one-turn cycles, including when two different lengths are required. We give substitution rules for modulus and a resolvent reduction allowing state-dependent exits and arbitrary entrance laws. We compare resistance conventions and compute the entire capacity response to scaling the stationary current. Partial reversals can preserve the labeled commute matrix and the diagonal Green function while destroying equality in the weighted game. Global reversal can preserve even every two-set capacity. Unrestricted CH remains open.

## 1. Setting and dependencies

Write \(g=q+1\). Graphs are finite, nonempty, simple and loopless, with adjacency \(A\), order \(n\), open predecessor sets \(I_y\) and successor sets \(O_y\). The condition \(\mathrm{QFree}(q)\) excludes directed cycles of lengths at most \(q\), equivalently positive closed walks of these lengths. A kernel \(P\prec A\) is row stochastic and zero off arcs. **Full support** means positive on every arc. Walks are irreducible unless specified, so the walk results concern nonsingleton strong graphs. Periodicity is allowed.

Laws act on the left and functions on the right. Put \(M=I+qA\). By finite minimax on the probability simplex,
\[
 v_q=\max_{w\in\Delta}\min_x(Mw)_x
     =\min_{\mu\in\Delta}\max_y\{\mu_y+q\mu(I_y)\}.                 \tag{1}
\]
A row law with all loads at most one certifies weighted CH. Uniform input then gives \(n\ge1+q\delta^+\). A law on a terminal component extends by zero, and a singleton sink suffices. At value one a strictly positive feasible row law forces every optimal input to solve \(Mw=\mathbf1\). Since \(\det M\equiv1\bmod q\), that solution is unique. The transposed observation holds for positive optimal inputs.

We build on the following results.

* [Pillar 12, §6.1](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) uses the killed degree Laplacian and traversal costs \(1/d_x^+\). Here the clock counts transitions. We need its variance and signed differences of starting laws.
* [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) gives \(v_q(B[H_i])=v(\operatorname{diag}(v_q(H_i))+qA_B)\) and preservation of freeness. All indicated cross joins are complete. Prescribing total input mass per cell leaves independent child games for the internal scores.
* [Pillar 18, §§3 and 7](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) gives short-walk tests and the obstruction to a universal positive mixing threshold. Our clock test keeps the location of a second predecessor visit.
* [Pillar 28, Theorems 4 and 8](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) treats round trips and reversals for transport and matrix scaling. We use its source-decorated cycle in §9. Harmonic capacity here is a boundary flux.
* The stationary-resampling decomposition of [Pillar 29, Theorem 4](../astra_datg29_directed_markov_semigroups_bakry_emery_mlsi_allq/report.md) is a special case of §5. Arbitrary entrances can destroy that orthogonal decomposition.

Classical ingredients include [Pitman–Tang on first passages](https://arxiv.org/abs/1603.09017), the fixed-order Kemeny bound and rigidity reviewed by [Kirkland](https://arxiv.org/abs/2308.10259), the [Gaudillière–Landim principle](https://arxiv.org/abs/1111.2445), Slowik's Thomson principle as presented in [Seo, §5](https://arxiv.org/abs/1801.05934), and [blocking duality of Albin and collaborators](https://arxiv.org/abs/1612.00435). We give finite proofs in the normalizations used here. The eight theorems combine classical identities and consequences for the directed girth problem. No claim of priority is intended for the background identities.

## 2. Return-time budgets

Write \(\pi P=\pi\), \(D_\pi=\operatorname{diag}(\pi)\), \(\Pi=\mathbf1\pi\), \(L=P-I\), \(T=-L\). Then
\[
 Z=(T+\Pi)^{-1},\qquad G=Z-\Pi=T^\# .
\]
Thus \(Z\) is the fundamental matrix and \(G\) the group inverse. Use \(\tau_B=\inf\{t\ge0:X_t\in B\}\), with superscript \(+\) starting the search at time one. Put \(H(x,y)=E_x\tau_y\), \(C=H+H^\top\), \(T_x=\tau_x^+\) under \(P_x\). All hitting times have geometric tails on a suitable block scale by finiteness and irreducibility.

### Theorem 1. Sharp lower bounds and the exact defect

For all vertices, with algebraic multiplicities in the spectral sum,
\[
\begin{aligned}
 E_xT_x&=1/\pi_x\ge g,& H(x,y)&=(G_{yy}-G_{xy})/\pi_y,\\
 K&=\sum_y\pi_y H(x,y)=\operatorname{tr}Z-1
   =\sum_{\lambda\in\operatorname{spec}P,\ \lambda\ne1}(1-\lambda)^{-1},\\
 2G_{xx}&=1-\pi_x+\pi_x^2\operatorname{Var}_x T_x,&
 2K&=n-1+\sum_x\pi_x^2\operatorname{Var}_x T_x .
\end{aligned}\tag{2}
\]
In particular \(K\ge(n-1)/2\ge q/2\). The fixed-order equality kernels are deterministic tours. The all-order infimum is a minimum, \(q/2\), and forces the graph itself to be \(C_g\).

For every graph arc \(x\to y\), including unused arcs,
\[
 H(y,x)\ge q,\qquad Z_{xx}-Z_{yx}\ge q\pi_x,\qquad
 \sum_{i,j}\pi_i P_{ij}H(j,i)=n-1 .                              \tag{3}
\]
Equality on the specified arc holds exactly when every supported first passage from \(y\) to \(x\) has length \(q\). For \(x\ne y\), \(C(x,y)\ge g\). All these universal bounds are sharp.

**Proof.** Constants and \(\ker\pi\) are invariant and \(T\) is invertible on the latter. Thus \(TG=GT=I-\Pi\), \(G\mathbf1=0\), \(\pi G=0\). The proposed hitting column vanishes at its target and its image under \(T\) equals one elsewhere. Transience of the killed chain gives uniqueness by first-step recursion. At the target the same equation gives \(1+\sum_yP_{xy}H(y,x)=1/\pi_x\). Summing the hitting identity against \(\pi_y\) gives the trace. Triangularization on \(\ker\pi\) gives the spectral expression.

For the diagonal let \(F_x(z)=E_x z^{T_x}\). First-return decomposition gives
\[
 [(I-zP)^{-1}]_{xx}=(1-F_x(z))^{-1}
   =\frac{\pi_x}{1-z}+\frac{\pi_x^2}{2}E_x[T_x(T_x-1)]+O(1-z).
\]
The constant term on the left is \(G_{xx}\) by the invariant splitting. This proves (2). If the variance sum vanishes, all nontrivial eigenvalues have modulus one, since
\(2\Re(1-\lambda)^{-1}-1=(1-|\lambda|^2)/|1-\lambda|^2\).
Thus \(|\det P|=1\). Hadamard's inequality and the stochastic row norms force point masses in every row, hence a single tour. The converse follows from deterministic returns. Any supported cycle has length at least \(g\), so \(n\ge g\). At \(n=g\) every additional chord of a tour shortens a cycle.

Closing a passage by the specified arc gives the pointwise bound and its equality rule. Summing the target equations gives (3), and concatenating the two passages gives the commute bound. A directed \(g\)-cycle attains all universal minima. \(\square\)

There is also local rigidity. If \(\pi_x=1/g\), every return to \(x\) takes \(g\) steps. The supported graph outside \(x\) is acyclic, since any cycle could be repeated during a return. All supported paths from \(x\) to a given \(u\ne x\) without revisiting \(x\) have the same length by appending a fixed path back. These lengths give consecutive layers, every supported edge advancing one layer modulo \(g\), with zero layer \(\{x\}\). Conversely such a layering forces \(\pi_x=1/g\).

## 3. Boundary flux and currents

For disjoint nonempty electrodes \(U,V\), write \(W=(U\cup V)^c\), \(P^*=D_\pi^{-1}P^\top D_\pi\). Put \(h=P_\cdot(\tau_U<\tau_V)\) and let \(h^*\) use \(P^*\). Both are one on \(U\), zero on \(V\). The forward interior column is
\[
 h_W=(I-P_{WW})^{-1}P_{WU}\mathbf1.                              \tag{4}
\]
Let \(B=D_\pi T\), \(S=(B+B^\top)/2,\ J=(B-B^\top)/2\), so \(J=-D_\pi(L-L^*)/2\). With \(c_{ij}=\pi_i P_{ij}\) and \(s_{ij}=(c_{ij}+c_{ji})/2\), write \(\mathcal E(f)=f^\top S f=\sum_{i<j}s_{ij}(f_i-f_j)^2\). Then
\[
 c=\operatorname{Cap}(U,V)=\sum_{i\in U}\pi_i P_i(\tau_V<\tau_U^+)
  =\mathbf1_U^\top Bh=(h^*)^\top Bh=h^\top Bh=\mathcal E(h).
                                                                    \tag{5}
\]
Indeed \(Bh\) is supported on the electrodes and has total zero. Transposing the mixed expression gives the adjoint capacity, and complementing \(h\) gives the capacity with exchanged electrodes. In particular \(\mathcal E(h^*)=c\). If \(E=U\cup V\), eliminating the interior gives the boundary matrix \(B_{EE}-B_{EW}B_{WW}^{-1}B_{WE}\), to be paired on both sides with \(\mathbf1_U|_E\). Empty interiors contribute no correction.

### Theorem 2. Two variational principles and the full skew response

On edges with \(s_{ij}>0\) use antisymmetric flows, divergence \((\operatorname{div}\phi)_i=\sum_j\phi_{ij}\), squared norm \(\sum_{i<j}\phi_{ij}^2/s_{ij}\), gradient \((\nabla f)_{ij}=s_{ij}(f_i-f_j)\) and current
\(\Phi(f)_{ij}=c_{ij} f_i-c_{ji}f_j\).
Let \(\mathcal F_a\) have divergence zero on \(W\) and total divergence \(a\) on \(U\), with arbitrary distribution inside either electrode. Write \(\mathcal H_b\) for functions equal to \(b,0\) on \(U,V\). Then
\[
 c=\min_{f\in\mathcal H_1,\ \phi\in\mathcal F_0}\|\Phi(f)-\phi\|^2,
 \qquad
 c^{-1}=\min_{f\in\mathcal H_0,\ \phi\in\mathcal F_1}\|\Phi(f)-\phi\|^2. \tag{6}
\]
For the first minimum the inner optimization also equals
\(\sup_u\{2u^\top B^\top f-\mathcal E(u)\}\), with \(u\) constant on each electrode.

Let \(c(t)\) use \(S+tJ\), \(|t|\le1\), and let \(h_0\) minimize \(\mathcal E\) on \(\mathcal H_1\). Put \(R=S_{WW}\),
\(b=R^{-1/2}(Jh_0)_W\), \(N=R^{-1/2}J_{WW}R^{-1/2}\).
Then
\[
 c(t)=c(0)+t^2 b^\top(I+t^2 N^\top N)^{-1}b,\qquad
 c(0)\le c(t)\le (1+t^2\sigma^2)c(0),                              \tag{7}
\]
where \(\sigma=\|S^{-1/2}JS^{-1/2}\|_2\) on \(\mathbf1^\perp\). The response is nondecreasing and concave in \(t^2\), strictly increasing unless \((Jh_0)_W=0\), in which case it is constant. Empty interior means zero defect.

**Proof.** Summation by parts gives \((\nabla u,\phi)=u^\top\operatorname{div}\phi\) and \(\operatorname{div}\Phi(f)=B^\top f\). The orthogonal complement of \(\mathcal F_0\) comprises gradients of functions constant on each electrode, by taking the transpose of its divergence constraints. Orthogonal projection and completing the square give the supremum. Pairing \(\Phi(f)-\phi\) with \(\nabla h\) gives \(bc-a\) for boundary parameters \(b,a\). Cauchy–Schwarz gives both lower bounds. For the first take \(f=(h+h^*)/2\), \(\phi=\Phi(f)-\nabla h\). Its divergence is \((B^\top h^*-Bh)/2\). For the second take \(f=(h^*-h)/(2c)\), \(\phi=\Phi(f)+\nabla h/c\), with divergence \((B^\top h^*+Bh)/(2c)\). Both attain equality.

The interpolation mixes \(P,P^*\) with weights \((1+t)/2,(1-t)/2\). The interior equation gives
\(R^{1/2}(h_t-h_0)_W=-t(I+tN)^{-1}b\).
The reversible minimizer is energy-orthogonal to zero boundary data. Squaring and using \(N^\top=-N\) proves the identity. Diagonalize \(N^\top N\) and use \(z/(1+\lambda z)\) for each eigenvalue. Finally
\(\|b\|=\sup_{u\in\mathcal H_0,\ \mathcal E(u)\le1}|u^\top Jh_0|\le\sigma\sqrt{c(0)}\)
by centering, proving the sector bound. \(\square\)

On a \(q\)-free graph \(\sum_{i<j}|c_{ij}-c_{ji}|=1\), since reciprocal arcs are forbidden. This current decomposes into positive multiples of cycles of length at least \(g\) by following positive edges and subtracting the minimum flow on a cycle. No positive inflation is forced for every electrode pair. For \(V=O_x,\ U=\{x\}\), \(c=\pi_x\) by the first step. On a deterministic tour of length \(n\ge g\), two points at separation \(k\) have \(c=1/n\) and \(c(0)=(1/k+1/(n-k))/(2n)\), by linear interpolation on both strings. The ratio \(2k(n-k)/n\) is unbounded, whereas complementary electrodes always have ratio one.

## 4. Resistance conventions and tight intervals

Use \(F=I-\mathbf1\mathbf1^\top/n\), \(u_{xy}=e_x-e_y\). A Kirchhoff index sums a symmetric resistance over unordered pairs. For an ordered convention take half the ordered sum. We distinguish the following matrices.

1. For the clock Laplacian \(T\) take [Choi’s group-inverse resistance](https://arxiv.org/abs/1902.09078) \(R_G(x,y)=u_{xy}^\top G u_{xy}=\pi_yH(x,y)+\pi_xH(y,x)\), the last equality by (2). For unbalanced \(T\) this is a group-inverse quadratic **form** with no metric assumption. For the balanced flux Laplacian \(B\) take \(D=B^\#=B^\dagger\). The [Balaji–Bapat–Goel](https://arxiv.org/abs/1906.01165) ordered convention is \(D_{xx}+D_{yy}-2D_{xy}\). Its average with the reverse is \(R_B=u_{xy}^\top D u_{xy}\). The ordered expression can also be used for balanced \(T\) with \(G\) in place of \(D\). We distinguish these from the Markov group-inverse formula for \(H\) in (2).
2. For [Young–Scardovi–Leonard](https://arxiv.org/abs/1310.5163) use the clock Laplacian. Set \(W_0=FTF+I-F\). The centered solution \(X\) of
\[
               W_0X+XW_0^\top=2F                                      \tag{8}
\]
gives \(R_Y=u_{xy}^\top X u_{xy}\). Indeed, restricting to orthonormal coordinates on \(\mathbf1^\perp\) gives twice the reduced Lyapunov covariance. The nonconstant eigenvalues of \(T\) have positive real part, so this solution exists uniquely. Replacing \(T\) throughout (8) by \(B\) gives the flux version.

### Theorem 3. Exact kernels, indices and strict comparison

For every walk in the setting of §1,
\[
 D=FGD_\pi^{-1}F,\quad R_B=C=1/\operatorname{Cap}(x,y)\quad(x\ne y),
 \qquad
 \mathcal K_B=n\operatorname{tr}D,\quad
 \mathcal K_G=nK,\quad \mathcal K_Y=n\operatorname{tr}X>nK .           \tag{9}
\]
Moreover \(K=\sum_{x<y}\pi_x\pi_y C(x,y)\).

For \(I(n,d)\), with \(n=qd+1\), step set \(1,\ldots,d\) modulo \(n\), use probabilities \(a_j\) independent of position, in particular \(a_j=1/d\) for the ordinary walk. Assume irreducibility. Put
\[
 \zeta=e^{2\pi i/n},\quad \lambda_k=\sum_{j=1}^d a_j\zeta^{jk},\quad
 z_l=\frac1n\sum_{k=1}^{qd}\frac{\zeta^{-kl}}{1-\lambda_k}.
\]
For \(l=y-x\bmod n\) the following finite sums are closed formulas in the parameters.
\[
\begin{aligned}
 Z_{xy}&=1/n+z_l,& H(x,y)&=n(z_0-z_l),& K&=nz_0,\\
 C(x,y)&=n(2z_0-z_l-z_{-l}),& R_G&=C/n,& D&=nG,\\
 R_Y(x,y)&=\frac2n\sum_{k=1}^{qd}\frac{1-\cos(2\pi kl/n)}{1-\Re\lambda_k},
 &\mathcal K_Y&=n\sum_{k=1}^{qd}\frac1{1-\Re\lambda_k},&
 \mathcal K_B&=n^2K .
\end{aligned}\tag{10}
\]
The ordered flux resistance is \(2H(x,y)\). For the combinatorial Laplacian \(dI-A\) of the ordinary walk, divide clock resistances and indices by \(d\). For a nonconstant speed matrix \(D_v=\operatorname{diag}(v_x)>0\), including the outdegree speeds for the ordinary walk, replace \(T\) by \(D_vT\) and \(\pi\) by the normalization of \((\pi_x/v_x)_x\) in the inverse and Lyapunov formulas. This follows by direct multiplication for stationarity and the same invariant splitting. General nonhomogeneous walks on the same support need extra parameters. The finite coefficient formula of §5 works for them as well, taking singleton cells if needed.

**Proof.** Both products of \(B\) with \(FGD_\pi^{-1}F\) equal \(F\) by (2), and the proposed inverse has zero sums in both directions. This proves the group and Moore–Penrose assertions. Expanding the quadratic form gives \(C\). For two points \(Bh=c u_{xy}\), so \(1=u_{xy}^\top h=c R_B\). This also gives \(h(z)=((D_{zx}-D_{zy})-(D_{yx}-D_{yy}))/C(x,y)\). Sum \(u_{xy}u_{xy}^\top\) over pairs to get \(nF\), and average the Kemeny identity with starting law \(\pi\).

Let \(T_0\) denote the orthogonal compression to \(\mathbf1^\perp\). In a basis starting with constants, \(T\) is block upper triangular with diagonal blocks \(0,T_0\). Thus
\[
 \operatorname{tr}X=2\int_0^\infty\|\exp(-tT_0)\|_F^2\,dt
 \ \ge\sum_{\lambda\ne1}\frac1{1-\Re\lambda}
 \ \ge\sum_{\lambda\ne1}\Re\frac1{1-\lambda}=K .
\]
The integral solves (8) by differentiation and the first bound retains the triangular diagonal in unitary Schur form. Some eigenvalue must be nonreal, since \(\operatorname{tr}P^2=0\) and \(1\) occurs. Thus the second inequality is strict. Finally on the interval a walk of at most \(q\) steps advances between \(1\) and \(qd\), and \(q\) copies of \(d\) followed by \(1\) form a cycle. The stationary law is uniform. The characters \(\zeta^{kx}\) diagonalize \(P\) with eigenvalues \(\lambda_k\), and (8) has nonconstant diagonal entries \(1/(1-\Re\lambda_k)\) in that basis. Inversion gives (10). \(\square\)

**A formula of degree independent of the cutoff.** For the ordinary walk only, take the \(d-1\) roots \(\xi\) of \(R(X)=\sum_{j=0}^{d-1}(j+1)X^j\), an empty list for \(d=1\). With \(0\le l<n\),
\[
 H(0,l)=\frac{2l+n\sum_\xi (1-\xi^l)/(1-\xi^n)}{d+1},\qquad
 K=\frac{n-1+n\sum_\xi(1-\xi^n)^{-1}-2(d-1)/3}{d+1}.
\]
In particular \(Z_{0l}=(1+K-H(0,l))/n\). To prove the reduction set \(f(z)=1-\sum_{j=1}^d z^j/d\). The polynomial \(d(1-z)f(z)=d-(d+1)z+z^{d+1}\) has only one multiple root, \(1\), by differentiation. Thus \(f\) has simple roots. Every root other than \(1\) has modulus greater than one by the triangle inequality with equality condition. Their reciprocals are the roots of \(R\), by multiplying \(f(1/X)\) by \(dX^d\) and dividing by \(X-1\). For a root \(r\ne1\), differentiation gives \(f'(r)=-(d+1)/r\). Comparing simple poles, including \(f'(1)=-(d+1)/2\), gives
\[
 \frac{d+1}{f(z)}=\frac2{1-z}+\sum_\xi\frac1{1-\xi z}.
\]
The term \(1/(1-z)\) contributes the deterministic tour hitting time \(l\) and trace \((n-1)/2\) before its coefficient. For the other terms the geometric series averaged over all \(n\)-th roots with Fourier weight \(z^{-l}\) gives \(\xi^l/(1-\xi^n)\). The omitted frequency cancels in hitting differences. In the trace it subtracts \(\sum_\xi(1-\xi)^{-1}=R'(1)/R(1)=2(d-1)/3\). This proves both formulas.

**Balls.** Closed balls \(B_r^+(x),B_s^-(x)\) both contain \(x\). The two Dirichlet data conflict, so their standard two-electrode capacity is undefined. For the natural punctured convention remove the center from both. On the interval, positive radii give disjoint nonempty sets exactly for \(r+s\le q\). Their offsets are \([1,rd]\) and \([n-sd,n-1]\) then, since all intermediate sums are attainable. For these electrodes
\[
        \operatorname{Cap}(B_r^+(x)\setminus\{x\},B_s^-(x)\setminus\{x\})
          =\frac{\sum_j j a_j}{n}=\frac{d+1}{2n}
             \quad\text{in the last equality for uniform steps}.      \tag{11}
\]
Indeed after a forward exit from the first interval the second cannot be jumped over. Exactly \(j\) sites can exit by step \(j\). For overlapping punctured sets the same data conflict persists. For other disjoint balls, including distinct centers, (4)–(5) or the boundary reduction below apply.

## 5. Heterogeneous substitution

### Theorem 4. Resolvent and boundary reduction without stationary entrances

Partition a strong substitution into \(m\ge2\) cells. Write
\(P=K_0+UV\), with \(K_0=\operatorname{diag}(K_i)\) the within-cell substochastic blocks. Columns of \(U\) give the probabilities of choosing exit channels, whose landing laws are the rows of \(V\). Each channel lands in one cell and is used only from cells joined to it in the base. For a common entrance law in each destination, \(U_{xj}\) can be any exit probability into \(j\), and \(V_{jy}=\nu_j(y)\) there. More channels allow arbitrary source dependence, up to a separate channel per landing site. Discard unused channels. No common internal rate, internal irreducibility or full support is required.

Set \(D(s)=\operatorname{diag}(((1+s)I-K_i)^{-1})\), \(E(s)=I-VD(s)U\). With \([s^k]\) denoting Laurent coefficient at zero, define
\[
 \mathcal R(s)=D(s)+D(s)UE(s)^{-1}VD(s),\qquad
 f(s)=\det E(s)\prod_i\det((1+s)I-K_i).
\]
Then
\[
 \Pi=[s^{-1}]\mathcal R,\quad G=[s^0]\mathcal R,\quad
 Z=\Pi+G,\quad K=\frac{f''(0)}{2 f'(0)} .                           \tag{12}
\]
In particular if \(N(s)=f(s)\mathcal R(s)\), then
\(G=N'(0)/f'(0)-K\Pi\). For entries in any cells \(i,j\) the answer for \(H\) is
\[
 H(x,y)=\frac{N'_{yy}(0)-N'_{xy}(0)}{N_{yy}(0)},\qquad
 C(x,y)=H(x,y)+H(y,x).
\]
One can also take \(\pi=\eta VD(0)/(\eta VD(0)\mathbf1)\), where \(\eta\) is stationary for \(VD(0)U\).

For arbitrary disjoint electrodes, use the very same formula for \(\mathcal R\) with \(K_i\) restricted to interior sites, \(U\) restricted to interior rows and \(V\) to interior columns, without renormalizing. Its value at zero is the inverse in (4). Multiply by \(P_{WU}\mathbf1\) there (here the subscript \(U\) denotes the first electrode), then take (5). This computes all punctured ball capacities on substitutions. In forming balls, cross-cell distances are base distances and within-cell distances are the minimum of the internal distance and the shortest positive base return at that cell. Indeed any path using a join projects, after suppressing internal steps, to the corresponding base walk, and complete joins realize the projected length.

Equations (9) and (12) give the ordered and symmetric group-inverse resistances and indices. A finite formula for the Lyapunov quantities also uses only the reduced resolvent. Expand
\[
 F\mathcal R(s)F=\sum_{\alpha}\sum_{j=1}^{m_\alpha}
                 \frac{A_{\alpha j}}{(s+\alpha)^j},
 \qquad
 X=2\sum_{\alpha,j,\beta,k}
 \binom{j+k-2}{j-1}\frac{A_{\alpha j} A_{\beta k}^\top}
 {(\alpha+\beta)^{j+k-1}} .                                        \tag{13}
\]
The first sum ranges over the poles \(-\alpha\) and positive orders through their multiplicities \(m_\alpha\). Thus complex conjugate poles are both included, using transpose in the product. Alternatively (8) is an exact rational linear system.

**Proof.** Each block is transient because the walk almost surely leaves its cell. Multiplication gives \(\mathcal R(s)=(sI+T)^{-1}\) wherever the factors are invertible. Block elimination, or \(\det(I-XY)=\det(I-YX)\), gives \(f(s)=\det(sI+T)\). Its zero at zero is simple, and \(\mathcal R=\Pi/s+G+O(s)\). Factoring \(f\) into \(s\) times the nonconstant factors gives the trace quotient. Also \(D(0)U\mathbf1=\mathbf1\), and multiplying \(\eta VD(0)\) by \(I-P\) gives zero, proving the stationary formula. Restriction works since killing on the electrodes makes the entire interior transient. Finally the Laplace transform of \(F e^{-tT}F\) is \(F\mathcal R(s)F\), with the stationary pole removed. Each summand inverts to \(A_{\alpha j}e^{-\alpha t}t^{j-1}/(j-1)!\). Integrate twice the product with its transpose as in (8) to obtain (13). This proof includes defective matrices. \(\square\)

For stationary entrances one gets shorter expressions. Let the probability of staying in cell \(i\) be \(a_i<1\), using \(R_i\) with stationary law \(\nu_i\). Exits use base law \(Q_i\) and fresh \(\nu_j\). Write \(Q'= \operatorname{diag}(a_i)+\operatorname{diag}(1-a_i)Q\), with stationary law \(\omega\), and let
\[
 D_i'=(I-a_iR_i)^{-1}(I-\mathbf1\nu_i).
\]
On the spaces in Pillar 29, Theorem 4, invert on the centered components to get
\[
 \pi_{iu}=\omega_i\nu_i(u),\quad
 G_{iu,jv}=G^{Q'}_{ij}\nu_j(v)+[i=j](D_i')_{uv},\quad
 K=K(Q')+\sum_i\operatorname{tr}D_i',
\]
\[
 H(iu,jv)=H_{Q'}(i,j)+
 \frac{(D_j')_{vv}-[i=j](D_j')_{uv}}{\omega_j\nu_j(v)} .           \tag{14}
\]
This follows since the constants on cells carry \(Q'\), and on each individual centered cell the operator is \(a_iR_i\). Whole-cell electrode capacities equal the \(Q'\) capacities by lifting the base potentials. For arbitrary entrances the coefficient formulas avoid any such invariance assumption.

## 6. Cycle, return and escape modulus

For a finite family \(\Gamma\) use the usage vector \(N_\gamma\) of arc counts or vertex counts. Closed walks count each departure once, including the initial departure and excluding the repeated terminal occurrence. For open paths count all visited vertices unless a departure convention is specified. Use the simple directed cycles \(\mathcal C\), first returns \(\mathcal R_x\) to \(x\), or all \(q\)-step walks \(\mathcal E_q\) from a prescribed set of starts. Every such escape has distinct vertices. Erasing internal loops reduces the return constraints to simple cycles through \(x\), and every positive closed walk contains a simple cycle.

For positive costs \(w_i\), let
\[
 \mathcal A=\{\rho\ge0:N_\gamma\cdot\rho\ge1\ \text{for all }\gamma\},
 \quad M_p=\operatorname{Mod}_{p,w}(\Gamma)=\min_{\rho\in\mathcal A}\sum_i w_i\rho_i^p,
 \quad m_p=M_p^{1/p}.
\]
Use \(m_\infty=M_\infty=\min\|\rho\|_\infty\). Empty families have modulus zero. Otherwise assume all usages are nonzero. For unit costs the squared extremal length convention here is
\(1/M_2=\sup_{\rho\ne0,\rho\ge0}(\min_\gamma N_\gamma\cdot\rho)^2/\sum\rho_i^2\).

### Theorem 5. Blocking duality, endpoint rigidity and substitution

For nonempty families and \(1<p<\infty\), \(r=p/(p-1)\),
\[
 m_p^{-1}=\min_{\ell\in\operatorname{conv}\{N_\gamma\}}
          \left(\sum_i w_i^{1-r}\ell_i^r\right)^{1/r}.
                                                                    \tag{15}
\]
At \(p=1\) the right side is \(\min\max_i\ell_i/w_i\), at \(p=\infty\) it is \(\min\sum_i\ell_i\). Thus \(M_1\) is the maximum total mass of a fractional packing of objects with coordinate capacities \(w_i\), and \(M_\infty=1/L_{\min}\) for shortest usage length \(L_{\min}\). For cycles, arc loads are circulations and vertex loads their outgoing masses. The objective at \(p=1\) counts packed cycles, so a circulation must retain its cycle decomposition.

**Proof.** For unit costs, or after scaling coordinates by \(w_i^{1/p}\), maximize the minimum pairing on the nonnegative unit \(p\)-ball. Homogeneity gives \(1/m_p\). Minimax over probability mixtures of usages followed by Hölder gives (15), including endpoints. Equivalently the blocker of \(\mathcal A\), meaning nonnegative vectors pairing to at least one with all of \(\mathcal A\), is the convex hull of usages plus the positive orthant. Indeed a separating functional from this upper closed polyhedron must be nonnegative and can be scaled to separate by the threshold one. Taking the upward closure leaves the norm minimum unchanged. This proves Fulkerson duality, including the reciprocal modulus of the blocking family. Rescale a probability mixture by its largest feasible packing mass for the endpoint claim. In particular the fractional feedback optimum need not equal an integral feedback size.

An exact certificate for finite \(p>1\) is an admissible \(\rho\) and nonnegative multipliers on tight objects satisfying
\[
             w_i\rho_i^{p-1}=\sum_\gamma b_\gamma N_{\gamma i}.       \tag{16}
\]
Their sum is \(M_p\) by pairing with \(\rho\). Necessity follows from equality in (15) and Hölder, and sufficiency follows from the supporting hyperplane of the energy. At \(p=1\) replace equality by \(\le w_i\) for the packed loads, tight on positive density coordinates. This is the equality condition in the packing bound.

For unit costs \(m_p\) decreases and \(m_p/N^{1/p}\) increases weakly with \(p\), where \(N\) counts resources, by the two norm comparisons before taking minima. These inequalities imply continuity, including the endpoint limit. Equality in the second comparison between distinct finite exponents requires a constant optimum at the higher exponent that also optimizes the lower, by strictness of the power-mean inequality. Equality in the first requires a lower-exponent optimum supported on one resource that also optimizes the higher. Also the finite-exponent energies \(M_p\) decrease weakly for integral usages because one may cap every coordinate at one. A \(q\)-free graph has \(M_p(\mathcal C)\le N/g^p\) for finite \(p\). When its girth equals \(g\), equality for any finite \(p\) holds precisely when shortest cycles have a mixture with uniform usage, by (16) and the positive constant trial density. The same statement applies to return and escape families with their own shortest lengths. \(\square\)

**Directed path resistance.** For all directed paths from \(U\) to \(V\) with arc costs and \(1\le p<\infty\) the modulus equals
\(\min_{f\in\mathcal H_1}\sum_{ij}w_{ij}(f_i-f_j)_+^p\).
Positive drops telescope to at least one. Conversely take \(f_i\) equal to the distance to \(V\) in the admissible lengths capped at one, including at unreachable sites. Its positive drops are bounded by the lengths. For \(p=2\) the reciprocal is the minimum of \(\sum \ell_{ij}^2/w_{ij}\) over nonnegative unit directed flows, by (15) and discarding cycles in a flow decomposition. Split the return root into source and sink to obtain this formula for rooted arc returns. With both orientations of every edge and equal conductances the potential energy is the usual reversible one. For a one-way cycle of length \(n\) with unit arc costs the rooted resistance is \(n\), whereas using costs \(\pi_iP_{ij}=1/n\) gives \(n^2\). Thus directed path modulus and (5) require separate normalizations.

**Return modulus detects deterministic clocks.** Assume full support. Use stationary resource costs \(w_i=\pi_i\) on vertices or \(w_{ij}=c_{ij}\) on arcs. For each root and every finite exponent,
\[
 M_{p,w}(\mathcal R_x)\ge\pi_x^p .
\]
Equality always holds at one. For any \(1<p<\infty\), equality holds exactly when \(2G_{xx}=1-\pi_x\). More quantitatively, with \(T_x\) as in (2),
\[
 M_{2,w}(\mathcal R_x)\ge\pi_x^2+
          \pi_x E_x\frac{(1-\pi_x T_x)_+^2}{T_x}.
\]
Indeed expected counts up to return are \(w/\pi_x\), since the expected occupation row is invariant by exchanging the starting and terminal visit, and each departure follows \(P\). Hence \(w\cdot\rho\ge\pi_x\) and Jensen applies. Charging the root, or all its outgoing arcs, gives equality at one. For larger finite exponents equality requires the constant density \(\pi_x\). It is admissible exactly when every return takes at least \(1/\pi_x\) steps, hence exactly the mean by full support and Kac's identity. Apply (2). For the quantitative bound expand the energy around \(\pi_x\). The linear remainder is nonnegative. The quadratic remainder is \(\pi_x\) times the expected sum of squared deviations over a return. Pathwise Cauchy–Schwarz bounds this sum below by \((1-\pi_x T_x)_+^2/T_x\).

For example, join tours of lengths \(g,2g\) at a single root and choose each with probability \(1/2\) there. The two simple root paths are arc-disjoint, each used arc has cost \(1/(3g)\), and the exact arc energy is
\((g^{1-p}+(2g)^{1-p})/(3g)\) by constant densities on the two tours. The root has mean \(3g/2\) and variance \(g^2/4\), giving strictness for \(p>1\).

For all-start escapes the stationary law on trajectories gives mean counts \(gw\) on vertices or \(qw\) on arcs. The same Jensen argument is sharp by constant densities, with energies \(g^{-p}\) and \(q^{-p}\) respectively. In particular on the ordinary interval the **unit-cost** escape energies are \(n/g^p\) and \(nd/q^p\). The corresponding sup norms are \(1/g,1/q\).

**Substitution laws.** For unit costs, \(X=B_0[H_i]\), \(n_i=|H_i|\), the arc formula is
\[
 M_p^E(X)=\sum_i M_p^E(H_i)+
       \operatorname{Mod}_{p,(n_i n_j)_{ij}}^E(\mathcal C(B_0)).       \tag{17}
\]
Indeed average each cross rectangle. Every base cycle lifted by independent uniform representatives has mean length at least one, so these averages are admissible. Jensen gives the lower bound. Conversely lift constants on rectangles and take internal optima. Every mixed cycle projects to a positive closed walk after internal steps are removed. For vertex resources define
\(F_i(t)=\min_{\rho\in\mathcal A(\mathcal C(H_i)),\ \rho\ge t\mathbf1}\sum\rho^p\).
Then
\[
 M_p^V(X)=\min_{t\in\mathcal A(\mathcal C(B_0))}\sum_i F_i(t_i).       \tag{18}
\]
Take the minimum density in each cell and lift cycles through minimizers for necessity. Projection proves sufficiency. For vertex-transitive children of girth \(g_i\), averaging gives \(F_i(t)=n_i\max(t,1/g_i)^p\), with \(1/\infty=0\). At infinity take maxima in place of outer sums and sup norms for costs.

For completeness an exact finite rule also covers rooted and escape constraints with nonconstant cross densities. In each child form the matrix of least internal costs between ordered sites for each number \(k\) of steps up to the length budget, by starting with the zero-length identity (infinite off diagonal) and minimizing over the last step. Use departure costs for vertices. Concatenate these matrices with the single-join cost matrices along every base walk, minimizing over matched sites and adding costs. Retain total step counts \(1,\ldots,|X|\) and the root-to-root entry for returns, or count \(q\) and allowed starts for escapes, adding the terminal charge for open vertex usage. Impose that each retained minimum is at least one and minimize the original resource energy. Every walk has exactly this decomposition, and a short closed walk at the root contains a first return. Longer first returns impose no additional constraints by erasure. This gives a substitution rule without assuming interchangeability of marked sites.

## 7. The exact interval modulus curve

### Theorem 6. A single change of the active cycle lengths

Let \(n=qd+1\). For \(1\le p<\infty\),
\[
 M_p^V(I(n,d))=\frac n{g^p},\qquad
 M_p^E(I(n,d))=n\sum_{j=1}^d\left(\frac{j+b}{n+gb}\right)^p.          \tag{19}
\]
Both sup-norm values are \(1/g\). For \(d=1\) take \(b=0\). Otherwise define
\[
       \mu_p(b)=\frac{\sum_{j=1}^d j(j+b)^{p-1}}{\sum_{j=1}^d(j+b)^{p-1}},
       \qquad \mu_{p_*}(0)=n/g .
\]
There is one such \(p_*\), with \(2\le p_*\le q\) and \(p_*\to q\) for fixed \(q\) as \(d\to\infty\). For \(p\le p_*\) take \(b=0\). For \(p>p_*\) take the unique positive root \(\mu_p(b)=n/g\). The step density \((j+b)/(n+gb)\) in (19) is optimal and is unique for \(1<p<\infty\). In the first regime all one-turn cycles bind. In the second exactly the shortest cycles bind. In particular \(M_1^E=d(d+1)/2\) and \(M_2^E=d(d+1)(2d+1)/(6n)\).

The main issue is that a real-valued constraint on mean step size need not by itself produce a distribution of integer cycle words. We prove the required coupling facts first.

#### A constant-sum lemma

Write \(U_a\) for the uniform law on \(0,\ldots,a\). Several \(U_{a_i}\) can be coupled to have sum \(U_{\sum a_i}\). Conditional on a common uniform point \(u\) of \([0,1]\), use independent binomials with counts \(a_i\) and success probability \(u\). The unconditional uniformity follows by integration or the uniform rank of \(u\) among independent uniform points. Such a merged variable can always be split again by conditioning on its sum.

We use the following three-variable lemma of [Pebody, Theorem 4](https://arxiv.org/abs/1608.05740). Three weakly decreasing probability masses on \(0,\ldots,D\) with means summing to \(D\) admit a coupling of constant sum \(D\). Here is a finite proof following his argument.

Induct from \(D=0\). Suppose first that the second and third masses \(y,z\) vanish at \(D\), writing \(x\) for the first. For a decreasing law \(Y\) and \(0\le u<D\),
\(2EY\le u+(D+1)\Pr(Y>u)\), by bounding the two conditional means by the midpoints. At the crossing of \(y_j\) and \(z_{D-j}\), choose \(t\) with \(y_j>z_{D-j}\) through \(t\) and the opposite weak inequality thereafter. The sum of the minima is \(\Pr(Y>t)+\Pr(Z>D-1-t)\). Applying the mean bound with thresholds \(0,t,D-1-t\) shows this sum is at least \(x_0\). Choose \(a\ge0\) so \(f_j=\min(y_j,z_{D-j},a)\) sums to \(x_0\). Assign mass \(f_j\) to \((0,j,D-j)\). The remaining second mass is decreasing since it equals \(\max(0,y_j-z_{D-j},y_j-a)\), and likewise the third. Subtract one from the remaining first variable. If any mass remains, normalization gives the induction problem at \(D-1\), since the removed triples all sum to \(D\).

Every decreasing law is a mixture of \(U_i\), with weights \((i+1)(p_i-p_{i+1})\) for masses \(p_i\) padded by zero. The three mixing laws have three normalization constraints and one total endpoint-mean constraint \(2D\). At a vertex of this polytope at most four entries are positive, by linear dependence on any larger support. Couplings mix, so only two pure uniforms and a third mixture of at most two uniforms need consideration. Unless the preceding induction applies, at least two laws reach \(D\). Thus the triple is \(U_D,U_i,V\) with \(V\) a mixture of \(U_j,U_D\) of doubled mean \(D-i\), \(i+j\le D\). This includes the pure case \(i+j=D\).

Choose \(S'\) uniform on \(0,\ldots,D\) and the first variable \(D-S'\). On \(S'\le i+j\), split \(S'\) into \(Y,Z\) with laws \(U_i,U_j\) as above. On \(S'>i+j\), couple \(S'-i-j-1\) and \(i-Y\) as uniforms of endpoints \(D-i-j-1,i\) whose sum is uniform of endpoint \(D-j-1\). Set \(Z=S'-Y\). Thus \(Y\) is uniform in either branch and \(Z\) has constant mass on each of \(0,\ldots,j\) and \(j+1,\ldots,D\). Its mean and normalization uniquely determine those levels, giving \(V\). An empty second branch is omitted. This proves the lemma.

**Equal marginals of arbitrary multiplicity.** If a decreasing law on \(0,\ldots,D\) has mean \(D/m\), \(m\ge3\), it admits \(m\) copies summing to \(D\). To prove this, the single endpoint mixing law now has two constraints, so reduce to a mixture of \(U_a,U_b\), \(a\le b\). Take \(h\) copies of \(U_b\), \(l=m-1-h\) copies of \(U_a\), and one mixture \(V\) with doubled mean \(t\in[a,b]\) so
\[
                         hb+la+t=2D .
\]
Take \(h\) by rounding the desired number of \(b\)'s down, capped at \(m-1\), with the remainder in \(V\). The displayed equality makes \(t\) an integer. For a pure uniform take \(a=b,\ h=0\). Randomly permuting the positions after coupling recovers the desired marginals.

When \(h\) is even, divide the ordinary uniforms into two groups with equally many \(b\)'s and as equal numbers of \(a\)'s as possible. The endpoint sums differ by at most \(a\le t\), so neither exceeds \(D\). When \(h=1\), start with \(b\) in one group and repeatedly add \(a\) to the lighter group. Either the original group remains largest with sum \(b\le D\), or the discrepancy becomes and stays at most \(a\). Merge each group into one uniform and apply the three-variable result with \(V\).

For odd \(h\ge3\), form one group of endpoint \(w=b+(l\bmod 2)a\) and two equal groups of endpoint \(x=(2D-w-t)/2\). Here \(t\le w\le D\), the upper bound following from \(h\ge3,\ t\ge a\) and the displayed sum. Couple \(U_w,V,U_{w-t}\) to sum \(w\), and \(U_x,U_x,U_{w-t}\) to sum \(D-t\). The latter endpoints fit since \(t\le w\le D\). Glue the two auxiliary uniforms by reflection so their values sum to \(w-t\), using conditional distributions for the other variables. Deleting them leaves sum \(D\). Splitting the merged groups completes the proof.

#### From a monotone marginal to one-turn words

We claim that any **increasing** (weakly nondecreasing) law \(\nu\) on \(1,\ldots,d\) of mean \(\mu\le n/g\) is proportional to expected step counts of words summing to \(n\). More precisely the counts are \((n/\mu)\nu\). For boundary mean \(n/g\), apply the equal-marginal lemma to the deficits \(d-j\), with \(m=g,\ D=gd-n=d-1\). These words have exactly \(g\) letters.

The increasing laws form the simplex of mixtures of uniform suffixes. Intersect with the mean half-space. Every extreme point is on its boundary or is a surviving original vertex. It suffices to realize the suffixes, since mixtures of *count* vectors give the desired law by choosing component probabilities proportional to the desired mixture coefficients times the component means.

For a surviving uniform suffix \(i,\ldots,d\), put \(L=d-i,\ \mu=(d+i)/2,\ c=n/\mu,\ k=\lfloor c\rfloor,\ \delta=c-k\). We have \(k\ge g\). If \(\delta=0\), use \(k\) copies of the uniform deficit with sum \(kd-n\ge d-1\ge L\), padding the law by zeros. Otherwise use lengths \(k,k+1\) with probabilities \(1-\delta,\delta\). Their fractions of expected occurrences are \(\alpha=k(1-\delta)/c\) and \(1-\alpha\). The required mean steps \(n/k,n/(k+1)\) differ by
\[
          \Delta=n/(k(k+1))<\mu/k\le L/2 ,
\]
since \(kL>2(kd-n)\ge2(d-1)\), hence \(kL\ge2d-1\ge d+i\) (a nonintegral case here requires \(i<d\)).

Let \(J'=i+\operatorname{Bin}(L,u)\) with \(u\) uniform as above. Condition on \(u>1-\alpha\) and its complement. The first conditional mass is increasing and the second decreasing. Indeed given \(J'=i+j\), the rank construction gives \(u\) the law of the \((j+1)\)-st order statistic of \(L+1\) uniform points. The two means differ by \(L/2\) since \(E[J'|u]=i+Lu\). Mix each conditional law with the original uniform suffix, keeping fraction \(2\Delta/L\) of the conditional law. The aggregate stays uniform and the difference becomes \(\Delta\), so the two means are exactly the required ones. For length \(k\) use the decreasing deficits \(d-J'\) with sum \(kd-n\ge L\). For length \(k+1\) use the decreasing excesses \(J'-i\) with sum \(n-(k+1)i>kL/2-i>L-1\), hence at least \(L\). The equal-marginal lemma applies in both cases. This proves the claim.

#### Proof of the curve

Translation of a shortest cycle gives uniform vertex usage, proving the vertex formula. For \(d>1\), \(\mu_p(0)\) increases strictly from \((d+1)/2<n/g\) to \(d\), by the positive covariance of \(j\) and \(\log j\) under the tilted masses. For \(p>1\), increasing \(b\) strictly decreases \(\mu_p(b)\) toward \((d+1)/2\), by the negative covariance with \(1/(j+b)\). This proves existence and uniqueness.

Any cycle has step sum \(an\) with integer \(a\ge1\), and length \(l\ge g\). Its proposed cost is \((an+lb)/(n+gb)\), giving feasibility and the claimed tightness (a length-\(g\) cycle has step sum \(<2n\)). Apply the word claim to \(\nu_j\) proportional to \((j+b)^{p-1}\). Every word summing to \(n\) is a simple cycle since its proper partial sums are strictly between zero and \(n\). For \(b>0\) the construction uses only length \(g\). Translate the words uniformly. The load on each arc of step \(j\) is proportional to the required power of its density. Scale the mixture to give (16), also at \(p=1\). Strict convexity gives uniqueness for \(p>1\). For \(d=1\) there is one cycle. The sup-norm assertions follow from girth.

Finally \(\mu_2(0)=(2d+1)/3\le n/g\). For the other endpoint set
\(F_d=\sum_{j=1}^d((q+1)j-qd-1)j^{q-1}\). Then \(F_1=0\) and
\[
 F_d-F_{d-1}=(d-1)d^{q-1}-q\sum_{j<d}j^{q-1}\ge0 .
\]
Indeed with uniform \(u\) and \(J''=\operatorname{Bin}(d-2,u)\), \(J''\) is uniform and \(E[u|J'']=(J''+1)/d\) by the same rank argument. Conditional Jensen for \(u^{q-1}\) gives the inequality. Hence \(p_*\le q\). For fixed \(p\), Riemann sums give \(\mu_p(0)/d\to p/(p+1)\), proving the asserted limit by monotonicity. \(\square\)

## 8. Three ways to certify the weighted inequality

### Theorem 7. Return variance, last exits and extremal cycle loads

Each of the following tests is sufficient for \(v_q\le1\). Only the first uses a scalar Kemeny budget.

#### 8.1. A second predecessor visit and a Green correction

In a first return to \(y\) count the visits to \(I_y\) before the return. Let \(D_y\) be one plus the shortest supported prefix length to a second such visit without returning to \(y\), infinity if impossible. For full support this is exactly the minimum return length with at least two visits, by appending the arc to \(y\). It is a shortest-path calculation with a visit count capped at two. Put
\[
 m_y=1/\pi_y,\quad b_y=(m_y-g)/q,\quad a_y=m_y-D_y+1,\quad
 V_y=(2G_{yy}-1+\pi_y)/\pi_y^2.
\]
For every \(y\) with finite threshold require
\[
            b_y\ge a_y,\qquad V_y\le4b_y(b_y-a_y).                  \tag{20}
\]
One may replace \(V_y\) by \((2K-n+1)/\pi_y^2\). One may exempt \(y\) if consecutive visits to \(I_y\) avoiding \(y\) are always at least \(q\) steps apart.

**Proof.** The expected occupation row up to but excluding the first return equals \(\pi/\pi_y\). Indeed evolving the row one step exchanges the initial and terminal visits at \(y\), so it is invariant and has \(y\)-entry one. Write \(N_y\) for the visit count. It is at least one. After the second visit each additional visit needs at least one more step, so \(N_y-1\le(T_y-D_y+1)_+\). Thus
\[
 E_y(N_y-1)\le \tfrac12(a_y+\sqrt{a_y^2+V_y})\le b_y
\]
by Cauchy–Schwarz, (2) and (20). With the spacing exemption \(T_y\ge g+q(N_y-1)\) directly since the first visit occurs at time at least \(q\). For infinite threshold the count is one. Consequently \(1+qE_y N_y\le m_y\), precisely the column inequality for \(\pi\). The scalar replacement follows by summing nonnegative defects in (2). \(\square\)

For an example using that replacement, take a tour of length \(n=3g\), adding the shortcut \(0\to2\) of probability \(\epsilon=1/n^2\) at \(0\). The shortest cycle has length \(n-1\). Except at target \(2\) the sole predecessor can repeat only after at least \(n-1\) steps. At \(2\) the predecessors are \(0,1\), \(D_2=n\), \(m_2=n-\epsilon\), \(a_2=1-\epsilon\), \(b_2>2\). At mandatory vertices the return is \(n\) minus a Bernoulli variable of mean \(\epsilon\). At vertex \(1\) it is \(n+(n-1)J'\) with \(\Pr(J'=j)=(1-\epsilon)\epsilon^j\). Hence \(2K-n+1=\epsilon(n-1)/(n-\epsilon)\), and the replacement variance at \(2\) is \(\epsilon(n-1)(n-\epsilon)<1\).

There is a separate one-parameter test when stationary averaging fails. Choose distinct \(s,t\) and set
\[
 d_x=G_{sx}-G_{tx}=\pi_x(H(t,x)-H(s,x)),\qquad
 A_y=\pi_y+q\pi(I_y),\quad B_y=d_y+q\sum_{x\in I_y}d_x .
\]
Intersect \([0,1/H(s,t)]\) with \(A_y+zB_y\le1\) for every \(y\). A nonempty intersection suffices. Indeed \(\mu=\pi+zd\) has mass one and is nonnegative on exactly that interval for \(z\ge0\), by the hitting triangle inequality through \(t\) and equality at \(x=t\). Its loads are the stated affine functions. At the far endpoint it is the normalized occupation before hitting \(t\) from \(s\), since that occupation row has mass \(H(s,t)\) and its product with \(T\) equals \(e_s^\top-e_t^\top\). Thus two Green rows test a whole segment of stopping laws.

#### 8.2. Last exits certified by boundary flux

Take electrode pairs \((U_i,V_i)\) and mixing weights \(\lambda_i\ge0\) summing to one. For one pair let \(c=\operatorname{Cap}(U,V)\) and \(\alpha_x=[x\in U](Bh)_x/c\). For \(S'\subseteq U\) put \(J_{U,V}(\varnothing)=0\) and otherwise set
\[
 J_{U,V}(S')=\operatorname{Cap}(S',V)
   -\sum_{x\in S',\,z\in U\setminus S'}c_{xz}(1-h_{S',V}(z)).
\]
A sufficient condition is
\[
 \sum_i\frac{\lambda_i}{c_i}
  \big[J_{U_i,V_i}(\{y\}\cap U_i)+qJ_{U_i,V_i}(I_y\cap U_i)\big]\le1
                    \quad\text{for every }y .                       \tag{21}
\]
Upper bounds from the first part of (6) can replace numerator capacities. Feasible unit flows and zero-boundary potentials in the second part give lower bounds on denominators by reciprocation.

**Proof.** By (5) the last-exit distribution \(\alpha\) is a law. Starting in \(S'\), success before returning to \(U\) implies success before returning to \(S'\). The subtracted term counts exactly the latter successes whose first step goes to \(U\setminus S'\). Hence \(c\alpha(S')\le J_{U,V}(S')\). The residual difference counts successes for \(S'\) whose first step leaves \(U\) but which visit \(U\setminus S'\) before \(V\). This gives an exact path criterion for equality. Apply (1) with \(\mu=\sum_i\lambda_i\alpha_i\). A positive input attaining one requires every column tight, hence every positively weighted residual in (21) must vanish. If \(\mu>0\), equality at value one is equivalent to \(M^{-1}\mathbf1\) being a nonnegative law. Positive equality requires it to be positive. \(\square\)

**One irregular equality family for both tests.** On a base \(C_g\) replace position zero by a cycle with sites \(x_0,\ldots,x_{g-1}\), leaving singletons \(1,\ldots,q\). Denote the cells by \(U_i\). Choose \(0<r_0<1\) and set
\[
 r_j=\frac{r_{j-1}^2}{1+r_{j-1}}\quad(1\le j<g),\quad
 a_j=\frac{r_j}{1+r_j},\quad \nu_j=\frac{1+r_j-r_{j-1}}g ,
\]
using cyclic subscripts in the entrance law \(\nu\) only. At \(x_j\) advance internally with probability \(a_j\), otherwise exit to \(1\). The predecessor \(q\) enters with law \(\nu\), positive and summing to one. All other singleton transitions follow the base. The walk has full support and is nonnormal even in \(L^2(\pi)\). The rows at singleton \(q\) and any \(x_j\) share a successor and have disjoint predecessor sets, so \(PP^*\ne P^*P\). The graph is irregular and strong.

Give each cell mass \(1/g\), uniform within it, to obtain \(\mu\). Since \(r_j=r_{j-1}-a_{j-1}\) for \(j>0\), the only sites of nonzero divergence are \(1,x_0\). Direct multiplication gives
\[
 \mu T=z(e_1^\top-e_{x_0}^\top),\qquad
 z=\frac{\sum_j a_j}{g^2},\qquad
 \mu=\pi+z(G_{1,\cdot}-G_{x_0,\cdot}).
\]
Thus the two-row test applies. Both \(M\mu^\top=\mathbf1\) and \(\mu M=\mathbf1^\top\), since the internal score is \(1/g\) in every cell and the neighboring cell contributes \(q/g\). These positive strategies are unique. The stationary law differs by the displayed divergence, so fails as a row law, as does uniform averaging.

For (21) take \(V_i=U_{i+2\bmod g}\), \(\lambda_i=1/g\). Stationary masses in common units are \(1\) per singleton and \((1+r_j)/g\) at \(x_j\), by adding entrance and internal inflow. A first exit reaches its target before returning. All residuals vanish, all capacities equal the common intercell flux \(c=(g+\sum_j r_j/g)^{-1}\), and the outgoing flux at \(x_j\) is \(c/g\). Hence the last-exit mixture is exactly \(\mu\) and (21) is tight.

Deleting any nonempty collection of arcs strictly lowers the value below one. Otherwise an optimal input for the deletion would give scores at least one in the parent. Its positive row law forces all parent scores equal to one and hence the unique positive input. A deleted arc then strictly lowers its row, a contradiction. This classifies equality throughout the spanning subgraphs of the family.

#### 8.3. A threshold for directed cycle modulus

For vertex cycle modulus with unit costs and \(1<p<\infty\), use the row law proportional to \(\rho^{p-1}\) at the optimum. By (16) this is the normalized visit law of an optimal cycle packing. For \(p=1\) use normalized optimal packing loads. A sufficient condition, allowing some cycles to overcharge a column, is
\[
 \sum_\gamma b_\gamma
   \big(q|\gamma\cap I_y|+ [y\in\gamma]-|\gamma|\big)\le0
                         \quad\text{for all }y .                    \tag{22}
\]
This is (1) summed against the packing. The choice of extremal measure matters.

Take disjoint directed cycles \(U,V\) of lengths \(m>g\), \(n'>m\), indexed from zero. Add \(v\to u_0\) from every \(v\in V\), and \(u_{m-1}\to v_0\). The graph is strong and free since every mixed simple cycle contains all of \(U\). The two pure cycles therefore determine the vertex constraints. Optimal densities are \(1/m,1/n'\) on the respective cycles by Jensen, giving \(M_p=m^{1-p}+(n')^{1-p}\). At \(p=1\) **every** optimal packing saturates every vertex. Indeed one can place mass one on each pure cycle. To reach total two, mass one must use \(U\) and the remaining mass one must use the pure \(V\) cycle, excluding mixed usage.

For \(p>1\) write \(a=m^{1-p}, b=(n')^{1-p}\) for the two loads, and take \(a=b=1\) at the endpoint. All columns other than \(u_0\) satisfy the strict bound against \(ma+n'b\), including \(v_0\) with load \(gb+qa\). The column \(u_0\) has load \(ga+qn'b\). Thus (22) passes exactly when
\[
        (q-1)(n'/m)^{2-p}\le (m-g)/m .                             \tag{23}
\]
Take \(m=2q+1,\ n'=3(q-1)m\). The tests at one and two fail and the test at three succeeds strictly. Even replacing every arc by a reversible pair and computing the vertex cycle quadratic optimum there gives a failing row law for the original graph. The two-cycles along each old ring force average density at least \(1/2\) on each. The constant \(1/2\) is feasible, hence uniquely optimal. Its uniform load fails at \(u_0\). This compares specific certificates without asserting failure of every reversible argument.

The exact game value for all indicated lengths is
\[
       v_q=1/W,\qquad
       W=\sum_{i=0}^{m-1}\frac{1-(-1/q)^{i+1}}{q+1}.
\]
For a covering column take \(w_{u_0}=1/q,\ w_{u_{i+1}}=(1-w_{u_i})/q\) and zero on \(V\). Then \(Mw\ge\mathbf1\), slack only at \(u_{m-1}\). For a row take \(r_{u_{m-1}}=0,\ r_{u_i}=(1-r_{u_{i+1}})/q\) backwards, and \(r_v=(1-r_{u_0})/(qn')\) on \(V\). All \(U\) columns are tight and \(V\) columns strict in \(rM\le\mathbf1^\top\). Pairing gives equal masses \(r\mathbf1=\mathbf1^\top w=W\). Normalization proves the formula independently of the modulus test. This completes Theorem 7.

## 9. What the symmetric measurements lose

### Theorem 8. Independent reversals, complete two-set blindness and recovery

For every cutoff there are full-support doubly stochastic walks on strong free graphs with identical labeled \(C\), pair capacities, \(\pi\), diagonal \(Z\), \(K\) and symmetric group-inverse resistances, but different \(v_q\). The graphs need not be related by global reversal. Another choice preserves **all** disjoint-set capacities, the Lyapunov Kirchhoff index and every diagonal return probability, while still changing \(v_q\). The examples distinguish equality from strict inequality.

**Proof.** Use the child from Pillar 28, Theorem 8. It consists of a directed \(C_g\) with \(k\ge2\) independent sources sending to every cycle vertex. Call it \(H\), of order \(h=g+k\). Its game value is one (uniform core strategies) and the reversed child has value \(1/k\) (uniform strategies on the new sinks). On a base \(C_g\) put independently \(H\) or \(H^\top\) in each cell. The resulting graphs are strong and free. For child values \(t_i\) the compressed game has diagonal \(t_i\) and forward entries \(q\). Its value is \(1/\sum_i z_i\), where
\[
                  z_{i+1}=(1-t_i z_i)/q .                          \tag{24}
\]
Indeed the maps preserve \([0,1/q]\), map it away from zero and compose to a strict contraction. The reverse recursion for the transpose also has a positive solution of unit right hand side, and pairing shows equal sums. Normalizing yields optimal strategies by the substitution rule. The value increases strictly in each \(t_i\). Pair the optimal row at the larger diagonal with the optimal column at the smaller one. The two matrices give their respective values because these strategies equalize every coordinate, and the difference is strictly positive. In particular the all-forward graph has value one, the all-reversed graph value \((q+1/k)/g\), and a single reversed cell gives a value strictly between. Global reversal of the first has the last uniform type after relabeling the base, so the intermediate graph is neither that reversal nor the original.

Here is the walk construction. Give every internal arc the same weight \(\epsilon=1/(2h)\), obtaining substochastic blocks \(K_i\). Let
\[
 b_i=(I-K_i)\mathbf1,\quad a_i^\top=\mathbf1^\top(I-K_i),\quad
 r=\mathbf1^\top b_i=a_i^\top\mathbf1 .
\]
These residuals are strictly positive and the total \(r\) is common. Put \(P_{i,i+1}=b_i a_{i+1}^\top/r\) on the complete joins. Both row and column sums are one and all arcs are used.

Write \(D_i=(I-K_i)^{-1}\). To compute \(Gf\) for a globally centered column \(f\), let \(u=Gf\) and \(m_i=a_i^\top u_i/r\). The Poisson equation gives
\[
 u_i=D_i f_i+\mathbf1 m_{i+1},\qquad
 m_i-m_{i+1}=\mathbf1^\top f_i/r,                                  \tag{25}
\]
since \(D_i b_i=\mathbf1\) and \(a_i^\top D_i=\mathbf1^\top\). Solve the second equation up to a constant and center the first globally. Under transposition of any subset of the blocks, the second equation is unchanged. Consequently
\[
         G'-G=F\,\operatorname{diag}(D_i'-D_i)\,F .
\]
The middle matrix is skew-symmetric. Thus the diagonal and symmetric part agree. This proves the first set of claims by (2) and (9).

For the all-reversed comparison take \(P^\top\) on the original vertex labels, reversing the base too. Now (5) gives equality on every disjoint pair of sets, and \((P^j)_{xx}\) is unchanged at every time. The Lyapunov trace integral in §4 is invariant under transposition. These facts do not assert equality of the entire Lyapunov matrix. Discarding the direction also preserves the cycle modulus for each resource convention after reversing arc labels. \(\square\)

**How much marking recovers the walk?** The full \(Z\) gives \(T+\Pi=Z^{-1}\). Its diagonal is \(1+\pi_x\) by looplessness, so it recovers \(P\). Even the directed hitting matrix alone suffices. Indeed \(H\pi^\top=K\mathbf1\) and \(K>0\). If \(Hz=0\), then \(TH=\mathbf1\mathbf1^\top-D_\pi^{-1}\) gives \(z=\pi^\top\sum z_i\), whence \(z=0\). Thus normalize \(H^{-1}\mathbf1\) to recover \(\pi\), then multiply \(TH\) by \(H^{-1}\). One direction per unordered pair plus \(C\) suffices by subtraction. Another option uses only forward potentials. For every \(x\ne y\), take electrodes \(\{y\},V(D)\setminus\{x,y\}\). Their value at the sole interior point \(x\) equals \(P_{xy}\) by looplessness. With full support these reconstructions give the graph and the exact game (1).

**Recovery with fewer directed measurements.** Fix a root \(o\). For each unordered pair off the root choose one order \(i,j\) and measure the difference of oriented passage sums
\[
 Q_{ij}=H(o,i)+H(i,j)+H(j,o)-H(o,j)-H(j,i)-H(i,o).
\]
These are triangles of measurements, with no requirement that the three arcs exist. Extend \(Q\) skew-symmetrically with zero root row. Then the labeled pair capacities and these \(\binom{n-1}{2}\) numbers determine \(P\), without supplying \(\pi\). In fact \(C\) is the entrywise reciprocal off the diagonal by (9). With \(A'=H-H^\top\), \(Q_{ij}=A'_{ij}+A'_{oi}-A'_{oj}\), so \(FQF=FA'F\). By (2), \(D=-FHF\) since the common rows vanish under centering. Thus
\[
 D=-\tfrac12F(C+Q)F,\qquad B=(D+I-F)^{-1}-(I-F),\qquad
 \pi_i=B_{ii},\quad P=I-D_\pi^{-1}B .
\]
The middle inversion acts separately on constants and their orthogonal complement. The count of directed measurements equals the dimension of skew forms on \(\mathbf1^\perp\). Indeed the centered map on skew arrays with zero root row is injective, since a skew array killed by double centering is a difference of site potentials and the root row forces them constant. This is a linear dimension statement. The sign and sparsity constraints on a particular graph may allow fewer measurements.

Without the support mark even full walk data can fail. On \(I(qd+1,d)\), \(d>1\), take the deterministic step-one tour. The tour graph alone has value \(g/(qd+1)\), the interval has value one, both by uniform strategies. The very same walk is supported by both. None of the separations exhibits a violation of CH.

## 10. Reproduction and limits

Run the [standalone verifier](./verify_astra_datg41.py) from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/verify_astra_datg41.py
```

Only integers and rational numbers enter the mathematical checks. The script uses no external packages or input files. It prints elapsed milliseconds and the Linux process high-water mark in KiB. The proof of each universal assertion is in the text. The following finite tests are independent checks on the formulas and constructions.

* The main examples use \(q\in\{2,3,5,7\}\). The interval suite takes \(d=1,2,3\). It evaluates Fourier sums by inversion modulo \(1+X+\cdots+X^{n-1}\) and the shorter root sums by traces of multiplication in the degree-\((d-1)\) quotient. It checks hitting and return moments against killed linear systems on the smaller instances, including periodic walks.
* Both equilibrium potentials, the two attaining flows, the energy increment under skew interpolation, punctured balls and the point resistance identities are checked exactly. Lyapunov calculations use (8), with the commuting solution checked directly on intervals. The interpolated chains in (7) are auxiliary comparison chains. They can have reciprocal arcs even when the original graph is free.
* Heterogeneous tests include source-dependent choices between different landing channels, a transient child with a one-way internal edge, and cells completely removed by killing. Polynomial interpolation of \(f\) and \(f\mathcal R\) from positive integer arguments checks the coefficients in (12). Separate tests check (14) and whole-cell capacities. The complex pole expression (13) is derived analytically. The verifier solves its equivalent Lyapunov equation.
* Rational packing and covering witnesses certify the interval arc laws. Besides the linear regime, the test \(d=23,\ q=2,\ p=3\) has positive intercept \(b=10\) and a rational tight packing. For binary steps at \(p=2q+1\) the ratio \(t\) of step densities satisfies \(t^{2q}=q\) and \(1<t<2\). The verifier clears the common denominator, checks the required powers and checks the linear inequalities at both endpoints. It never rounds the root. Small integer-word couplings are also checked by exact linear programming. Simple cycles are enumerated on a substitution to test (17)–(18), including mixed cycles using internal steps. A two-tour example tests rooted returns and stationary escapes.
* The game checks use explicit matching strategies or a rational simplex calculation checked by both inequalities. They cover the clock bound, the irregular last-exit law and Green correction, every single-arc deletion in that family, and the strict modulus separation. Reversal examples use \(k=2\) and \(q\in\{2,3,5\}\). The verifier compares whole labeled commute matrices, checks the skew difference (25), tests selected set capacities and checks the adjoint matrix identity underlying all sets. It also recovers walks from \(Z\), from \(H\), from pair data with oriented triangle sums, and from one-interior-site potentials.

The CH tests select particular row laws. Failure of any one test leaves the value undecided. A general proof would need to supply a feasible law on every free graph or a different argument yielding (1). The reversal examples show why even complete symmetric capacity data cannot in general determine the value or detect equality. They leave open the possibility of universal inequalities using such data. These are mathematical proofs with finite arithmetic checks, with no claim of Lean verification.


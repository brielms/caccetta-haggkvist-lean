# Directed Lorentzian Polynomials, Hyperbolicity Cones, and Alexandrov–Fenchel Certificates on \(\mathrm{QFree}(q)\)

**Pure Sovereign DATG • Pillar Neon-4 • Every integer \(q\ge 2\)**

**Scope.** Finite nonempty simple digraphs, all integer cutoffs \(q\ge 2\). Every theorem below is proved uniformly in \(q\ge 2\) by self-contained algebraic and combinatorial arguments; [verify_neon4.py](./verify_neon4.py) supplies an independent exact rational replay (`int`, `fractions.Fraction`, `math` only — zero floats, zero external solvers, zero bytecode cache). No Lean theorem is asserted. Unrestricted all-\(q\) Caccetta–Häggkvist remains open.

---

## Abstract

We found a Sovereign DATG pillar built natively on Brändén–Huh **Lorentzian polynomials**, **Gårding hyperbolicity cones**, **denormalized log-concavity**, and **Alexandrov–Fenchel inequalities** attached directly to the score operator \(M = I + qA\) and to directed arborescence and walk-profile enumerators on \(\mathrm{QFree}(q)\) (\(\forall q\ge 2\)).

First, we establish the exact Hessian and cone geometry of the \(M\)-linearized score-product polynomial \(\mathcal{P}_D(x)=\prod_{i=1}^n(Mx)_i\) and its elementary directional polarizations \(\mathcal{E}_{D,k}(x)=e_k(Mx)\). Every \(\mathcal{E}_{D,k}\) (\(2\le k\le n\)) is real-stable and Lorentzian with **nonsingular Hessian of exact signature \((1,n-1)\)** at every interior point of the Gårding hyperbolicity cone \(\Lambda_+(\mathcal{P}_D)=M^{-1}\mathbb R_{>0}^n\), yielding a nested hyperbolicity-cone tower and exact permanent polarization \(\operatorname{Pol}_n(\mathcal{P}_D)(x_1,\dots,x_n)=\frac{1}{n!}\operatorname{perm}(MX)\). By Boolean Möbius inversion, the M-convex support polymatroid \(\operatorname{supp}(\mathcal{P}_D)\) is determined up to isomorphism precisely by the row-and-column permutation class of \(I+A\).

Second, we prove an **exact three-tier Lorentzianity classification** for directed spanning-arborescence, rooted out-forest, and short-path polynomials on \(\mathrm{QFree}(q)\): (i) **Tier 1 (Real-Stable & Lorentzian)** holds for the vertex-weighted Kirchhoff out-arborescence polynomial \(\mathcal{T}_r^{\mathrm{vtx}}(D;x)\) whenever \(D-r\) is acyclic and on every cyclic blowup \(C_g[\overline{K}_{n_0},\dots,\overline{K}_{n_{g-1}}]\); (ii) **Tier 2 (M-Convex & Denormalized-Lorentzian, Strictly Non-Lorentzian)** holds for every cycle rooted-forest polynomial \(Q_{C_g}(y;t)=\det(L_{\mathrm{in}}(C_g;y)+tI)/t\) (\(\forall g=q+1\ge 3\)), whose top coordinate Hessian has exact signature \((2,g-1,0)\) before denormalization and \((1,g,0)\) after denormalization; (iii) **Tier 3 (Non-M-Convex)** captures where directed orientation destroys matroid exchange altogether — including the unrooted arborescence polynomial of \(C_g\) (\(\forall q\ge 2\)), the arc-variable polynomial \(T_0^{\mathrm{arc}}(I(qd+1,d);y)\) (\(\forall q\ge 2,d\ge 2\)), and the vertex-variable Kirchhoff polynomial \(\mathcal{T}_0^{\mathrm{vtx}}(I(2q+1,2);x)\) (\(\forall q\ge 2\), via an exact odd-parity obstruction). We also prove the sharp Lorentzian threshold for \(W_{I(qd+1,d),1}(x)\) (Lorentzian iff \(q=2\) or \((q,d)=(3,1)\)), the covariance identity \(W_1^2-W_0W_2=-n^2\operatorname{Cov}_U(h,d^+)\) for the bivariate walk-profile polynomial \(\mathcal{B}_D(s,t)=\mathbf 1^\top(sI+tA)^{q+1}\mathbf 1\), vertexwise log-concavity rigidity (forcing in-regularity on strong digraphs), and exact heterogeneous substitution laws for \(\mathcal{P}_D\), \(\Lambda_+(\mathcal{P}_D)\), \(\gamma_{\mathrm{Lor}}\), and multivariate \(\mathcal{T}_r^{\mathrm{vtx}}\) under \(B[H_1,\dots,H_m]\).

Third, we introduce and prove **two mutually incomparable, parameter-free, constructive all-\(q\) weighted CH criteria** — **Criterion L1** (the Gårding hyperbolic-cone / Alexandrov–Fenchel geometric-mean criterion \(\gamma_{\mathrm{Lor}}(D)\le 1\), equivalent to the homogeneous rational polynomial test \((\max_j(M^\top w)_j)^n\le n^n\prod_i w_i\), embedded inside the Maclaurin–Lorentzian hierarchy \(v_q\le\gamma_{\mathrm{Lor}}=\gamma_{\mathrm{AF},n}\le\dots\le\gamma_{\mathrm{AF},2}\le\gamma_{\mathrm{AM}}\) with exact degree-2 conic duality) and **Criterion L2** (the log-concave horizon-\(q\) walk-profile criterion requiring Lorentzian \(\mathcal{B}_D(s,t)\) and \(\Lambda_q(D)\le 1\)) — together with **exact positive-equality rigidity characterizations** for both and **strict bidirectional separations** on two explicit infinite families of strong, prime, two-sided irregular, nonnormal \(\mathrm{QFree}(q)\) digraphs (\(\forall q\ge 2\)), both defeating uniform duals and benchmarked against Pillars #12, #19, #28, and #104.

Finally, calibrated by [Pillar 104, Theorem I.1](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md) (\(v_q^{-1}=B+C\)), we prove a **two-axis sharp Lorentzian / hyperbolicity-cone blindness and exact recovery theorem** (\(\forall q\ge 2\)): an explicit all-\(q\) Godsil–McKay orthogonal-switching pair \((D_1^{\mathrm{GM}}(q),D_2^{\mathrm{GM}}(q))\) of non-isomorphic, non-opposite strong \(\mathrm{QFree}(q)\) digraphs matches all degree-\(k\) polarized Hessian spectra \(\operatorname{spec}(\nabla^2\mathcal{E}_{D,k}(\mathbf 1))\) (\(2\le k\le n\)), degree-2/3 M-convex supports, both full arborescence polynomials \(\det(L_{\mathrm{in}}+tI)/t\) and \(\det(L_{\mathrm{out}}+tI)/t\), every vertexwise count \(\kappa_r^\pm\), and signed mass \(B\) (\(\Delta B=0\)), yet strictly separates exact \(v_q(D)\) (\(\Delta C\neq 0\)) via an exact factored closed form; a complementary polymatroid axis holds \(\operatorname{supp}(\mathcal{P}_D)\) fixed at \(C=0\) while separating \(B\); and the exact recovery threshold is attained precisely by the \(S_n\)-orbit of the Gårding hyperbolicity cone \(\Lambda_+(\mathcal{P}_D)\subset\mathbb R^n\).

---

## 1. Conventions, Scope, and Zero-Rediscovery Benchmark

Throughout, \(q\ge 2\) is an integer and \(g:=q+1\). A digraph \(D=(V,E)\) is finite, nonempty, simple, and loopless of order \(n=|V|\), with adjacency matrix \(A_{ij}=[i\to j]\) (tails on rows), open out- and in-neighborhoods \(O_i=\{j:i\to j\}\) and \(I_j=\{i:i\to j\}\), degrees \(d_i^+=|O_i|\) and \(h_j=|I_j|\), and closed out-/in-neighborhoods \(C_i=\{i\}\cup O_i\), \(K_j=\{j\}\cup I_j\). The class \(\mathrm{QFree}(q)\) excludes positive closed walks of length at most \(q\) (equivalently directed girth \(\ge g\), allowing \(\infty\)); every \(D\in\mathrm{QFree}(q)\) is oriented and every directed walk of length \(\le q\) is simple.

Write \(M:=I+qA\), \(J:=\mathbf 1\mathbf 1^\top\), \(\Delta_V:=\{x\in\mathbb R_{\ge 0}^V:\mathbf 1^\top x=1\}\), and \(\Delta_V^\circ:=\Delta_V\cap\mathbb R_{>0}^V\). By finite minimax,
\[
 v_q(D)
 :=\max_{w\in\Delta_V}\min_{i\in V}(Mw)_i
  =\min_{p\in\Delta_V}\max_{j\in V}(M^\top p)_j,
 \qquad
 \frac{1}{v_q(D)}=\min_{a\ge 0,\,Ma\ge\mathbf 1}\mathbf 1^\top a
                =\max_{b\ge 0,\,M^\top b\le\mathbf 1}\mathbf 1^\top b. \tag{1.1}
\]
Weighted Caccetta–Häggkvist asks for \(v_q(D)\le 1\); uniform input \(w=\mathbf 1/n\) yields the literal bound \(n\ge 1+q\delta^+\), and uniform dual \(p=\mathbf 1/n\) yields the first-moment upper bound \(\gamma_{\mathrm{AM}}(D):=\max_j(1+qh_j)/n\). Because \(M\equiv I\pmod q\), \(\det M\equiv 1\pmod q\), so \(M\) is invertible on every digraph and no entry of \(M^{-1}\mathbf 1\) or \(M^{-\top}\mathbf 1\) vanishes. Call \(D\) **positive tight** when \(v_q(D)=1\) and there exist strictly positive laws \(w,p\in\Delta_V^\circ\) with \(Mw=M^\top p=\mathbf 1\) (necessarily unique by invertibility). A **module** \(U\subseteq V\) has identical incidences to and from every \(x\notin U\); \(D\) is **prime** if it has no proper nonsingleton module (\(2\le|U|\le n-1\)). We use tight intervals \(I_d=I(qd+1,d)\) (steps \(1,\dots,d\pmod{qd+1}\)), directed cycles \(C_g=I(g,1)\), and heterogeneous substitutions \(B[H_1,\dots,H_m]\) (each base arc \(a\to b\) is a complete join from \(V(H_a)\) to \(V(H_b)\)).

Following Brändén and Huh (*Lorentzian polynomials*, Ann. of Math. 192 (2020), 821–891), a homogeneous polynomial \(f\in\mathbb R_{\ge 0}[x_1,\dots,x_n]_d\) is **Lorentzian** if either \(f\equiv 0\), or \(d\le 1\), or \(d\ge 2\) and (i) \(\operatorname{supp}(f)\subset\mathbb N^n\) is **M-convex** (for all \(\alpha,\beta\in\operatorname{supp}(f)\) and every \(i\) with \(\alpha_i>\beta_i\), there exists \(j\) with \(\alpha_j<\beta_j\) such that \(\alpha-e_i+e_j\in\operatorname{supp}(f)\)), and (ii) for every \(\alpha\in\mathbb N^n\) with \(|\alpha|=d-2\), the symmetric Hessian \(\nabla^2(\partial^\alpha f)\) has **at most one positive eigenvalue**. The **denormalization** operator sends \(N(\sum_\alpha c_\alpha x^\alpha):=\sum_\alpha \frac{c_\alpha}{\alpha!}x^\alpha\) (\(\alpha!=\prod_i\alpha_i!\)); \(f\) is **denormalized-Lorentzian** if \(N(f)\) is Lorentzian. For a bivariate homogeneous polynomial \(\sum_{k=0}^d\binom dk c_k s^{d-k}t^k\) with \(c_k\ge 0\), Lorentzianity is equivalent to \((c_0,\dots,c_d)\) having no internal zeros and being **log-concave** (\(c_k^2\ge c_{k-1}c_{k+1}\)); for \(\sum_{k=0}^d a_k s^{d-k}t^k\), Lorentzianity is equivalent to **ultra-log-concavity** of order \(d\), while denormalized-Lorentzianity is equivalent to ordinary log-concavity of \((a_0,\dots,a_d)\).

| Archive pillar | What it establishes | Exact distinction and advance in Pillar Neon-4 |
|---|---|---|
| [Pillar 19, §§7–8](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md) | Undirected Postnikov mixed volume \(V_S(x)\) of closed balls \(B_r^+(i)\) (oblivious to the \(1\)-vs-\(q\) weights of \(M\)); star-forest criterion (Thm 19, failing even on \(T_2=C_g[C_g]\)). | Works natively with the \(q\)-weighted Lorentzian polynomials \(\mathcal P_D,\mathcal E_{D,k}\), Gårding hyperbolicity cones \(\Lambda_+(\mathcal E_{D,k})\), directed arborescence/forest polynomials, and walk-profile polynomials; both L1 and L2 pass \(T_2\) with exact equality \(1\). |
| [Pillar 12, §6.1](../astra_datg12_tropical_geometry_chip_firing_and_directed_sandpiles_allq/report.md) | Stationary Laplacian period \(\pi\) satisfying \(M^\top\pi=((1+qd_v^+)\pi_v)_v\) and firing repair criteria. | Neither L1 nor L2 uses the stationary period \(\pi\); L1 strictly passes on \(G_1(q,4)\) (\(q=2,3,4\)) where \(\pi/P\) strictly fails. |
| [Pillar 28, §4](../astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/report.md) | Sinkhorn capacity \(\operatorname{cap}M=\inf_{x>0}\prod_i(Mx)_i/x_i\) (coordinatewise normalization) and DS-scaling test \(L_-\ge 1\); notes \(v\le\sup_{\Delta}(\prod(Mx)_i)^{1/n}\) in passing in (15). | Develops the full Lorentzian/hyperbolic-cone theory of \(\mathcal P_D,\mathcal E_{D,k}\): exact degree-\(k\) Maclaurin hierarchy, degree-2 rational SOCP duality, exact polynomial dual \((\max_j(M^\top w)_j)^n\le n^n\prod w_i\) (zero roots/Sinkhorn), exact rigidity, substitution law, and strong-prime separations. |
| [Pillar 30, §2](../astra_datg30_directed_greedoids_arborescences_oriented_matroids_allq/report.md) | Scalar rooted out-tree counts \(\kappa_r\) and deadline-\(q\) branching greedoids. | Lifts scalar Eq. (7) to the full multivariate Kirchhoff substitution factorization \(\mathcal T_r^{\mathrm{vtx}}(B[H_a];x)\) and proves the exact three-tier Lorentzian / denormalized-Lorentzian / non-M-convex classification on \(\mathrm{QFree}(q)\). |
| [Pillar 86](../astra_datg86_directed_hecke_kazhdan_lusztig_soergel_allq/report.md) & [Pillar 104](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md) | Clock KLS/Hecke criteria (#86); \(v_q^{-1}=B+C\) blindness taxonomy and A1/B1 criteria (#104). | Calibrates our two-axis blindness theorems directly in #104 Thm I.1 coordinates (\(\Delta B=0,\Delta C\neq 0\) on Axis 1; \(\Delta C=0,\Delta B\neq 0\) on Axis 2); L2 strictly passes on #104's \(D_A(q,5q+7)\) where B1 fails. |

---

## 2. The \(M\)-Linearized Score-Product Polynomial, Exact Hessian Signatures, and Nested Gårding Cones

For any digraph \(D=(V,E)\) and integer \(q\ge 2\), define the **score-product polynomial**, the **bi-homogeneous score-characteristic polynomial**, and the **\(k\)-th elementary score polynomials** (\(0\le k\le n\)):
\[
 \mathcal P_D(x):=\prod_{i=1}^n(Mx)_i,\qquad
 \Phi_D(t;x):=\prod_{i=1}^n\big(t+(Mx)_i\big)=\sum_{k=0}^n\mathcal E_{D,k}(x)\,t^{n-k},\qquad
 \mathcal E_{D,k}(x):=e_k\big((Mx)_1,\dots,(Mx)_n\big). \tag{2.1}
\]
Here \(\mathcal E_{D,0}\equiv 1\), \(\mathcal E_{D,1}(x)=\mathbf 1^\top Mx\), \(\mathcal E_{D,2}(x)=\frac{1}{2}x^\top M^\top(J-I)Mx\), and \(\mathcal E_{D,n}(x)=\mathcal P_D(x)\). Let \(\Lambda_+(\mathcal E_{D,k})\) denote the **Gårding hyperbolicity cone** of \(\mathcal E_{D,k}\) containing \(\mathbf 1\) (the connected component of \(\{x\in\mathbb R^n:\mathcal E_{D,k}(x)\neq 0\}\) containing \(\mathbf 1\)). Let \(\mathcal L_n^+:=\{s\in\mathbb R^n:\mathbf 1^\top s>\|s\|_2\}\) be the standard second-order Lorentz cone around \(\mathbf 1\).

### Theorem 1 (Universal Real-Stability, Exact Signature-\((1,n-1)\) Hessians, and Cone Tower)

For every digraph \(D\) of order \(n\ge 2\) and every integer \(q\ge 2\):

1. **Real-stability and polarization.** \(\Phi_D(t;x)\), \(\mathcal P_D(x)\), and every \(\mathcal E_{D,k}(x)\) (\(1\le k\le n\)) are real-stable, Lorentzian, and denormalized-Lorentzian. The symmetric \(n\)-linear polarization of \(\mathcal P_D\) is the normalized permanent
   \[
    \operatorname{Pol}_n(\mathcal P_D)(x_1,\dots,x_n)
    =\frac{1}{n!}\partial_{x_1}\cdots\partial_{x_n}\mathcal P_D
    =\frac{1}{n!}\operatorname{perm}\big([Mx_1\mid\cdots\mid Mx_n]\big), \tag{2.2}
   \]
   and polarizing along the canonical hyperbolic axis \(z_0:=M^{-1}\mathbf 1\in\Lambda_+(\mathcal P_D)\) recovers every elementary score polynomial:
   \[
    \frac{\mathcal E_{D,k}(x)}{\binom nk}
    =\operatorname{Pol}_n(\mathcal P_D)\big(\underbrace{x,\dots,x}_k,\underbrace{z_0,\dots,z_0}_{n-k}\big)
    \qquad(0\le k\le n). \tag{2.3}
   \]
   In particular, for every \(x\in\mathbb R^n\) and every \(z\in\Lambda_+(\mathcal P_D)\), the univariate slice \(\mathcal P_D(sx+tz)=\sum_{k=0}^n\binom nk c_k(x,z)s^kt^{n-k}\) is real-rooted and satisfies the Alexandrov–Fenchel / Newton inequalities \(c_k(x,z)^2\ge c_{k-1}(x,z)c_{k+1}(x,z)\) (\(1\le k\le n-1\)).
2. **Nondegenerate exact Hessian signature \((1,n-1)\).** Let \(S_x:=\operatorname{diag}((Mx)_1,\dots,(Mx)_n)\) and \(H^{(k)}(s)\) be the \(n\times n\) symmetric matrix with zero diagonal and off-diagonal entries \(H^{(k)}(s)_{ij}=e_{k-2}^{(-i,-j)}(s)\) (\(i\neq j\)), where the superscript omits indices \(i,j\). For **every** \(x\in\Lambda_+(\mathcal P_D)=M^{-1}\mathbb R_{>0}^n\) (including signed vectors \(x\notin\mathbb R_{\ge 0}^n\)) and **every** \(2\le k\le n\),
   \[
    \nabla^2\mathcal E_{D,k}(x)=M^\top H^{(k)}(Mx)M,
    \qquad
    \nabla^2\mathcal P_D(x)=\mathcal P_D(x)\,M^\top S_x^{-1}(J-I)S_x^{-1}M, \tag{2.4}
   \]
   is **nonsingular with exact inertia \((1,n-1,0)\)** (one positive eigenvalue, \(n-1\) negative eigenvalues, zero nullity).
3. **Nested Gårding cone tower.** The hyperbolicity cones satisfy the exact strict chain
   \[
    \mathbb R_{>0}^n\subseteq M^{-1}\mathbb R_{>0}^n=\Lambda_+(\mathcal P_D)=\Lambda_+(\mathcal E_{D,n})
    \subsetneq \Lambda_+(\mathcal E_{D,n-1})\subsetneq\cdots\subsetneq
    \Lambda_+(\mathcal E_{D,2})=M^{-1}\mathcal L_n^+\subsetneq
    \Lambda_+(\mathcal E_{D,1})=\{x:\mathbf 1^\top Mx>0\}, \tag{2.5}
   \]
   with \(\mathbb R_{>0}^n\subsetneq M^{-1}\mathbb R_{>0}^n\) whenever \(E(D)\neq\varnothing\).
4. **Permanent congruence and M-convex support characterization.** On \(D\in\mathrm{QFree}(q)\), the multi-affine coefficient satisfies
   \[
    [x_1\cdots x_n]\mathcal P_D(x)=\operatorname{perm}(M)\equiv 1\pmod{q^{q+1}}. \tag{2.6}
   \]
   The support \(\operatorname{supp}(\mathcal P_D)\subset\mathbb N^n\) is the transversal M-convex polymatroid
   \[
    \operatorname{supp}(\mathcal P_D)
    =\Big\{\alpha\in\mathbb N^n:|\alpha|=n\text{ and }\sum_{j\in R}\alpha_j\le|R\cup I(R)|\text{ for all }R\subseteq V\Big\}, \tag{2.7}
   \]
   and two digraphs \(D_1,D_2\) have isomorphic M-convex support polymatroids \(\operatorname{supp}(\mathcal P_{D_1})\cong\operatorname{supp}(\mathcal P_{D_2})\) **if and only if** there exist permutations \(\tau,\sigma\in S_V\) such that \(I+A_2=P_\tau(I+A_1)P_\sigma^{-1}\).

**Proof.**
*(1)* Each factor \(t+(Mx)_i\) is a linear form with nonnegative real coefficients and positive \(t\)-coefficient, hence has no zeros when \(\operatorname{Im}(t)>0,\operatorname{Im}(x_j)>0\). Products and partial derivatives with respect to \(t\) preserve real-stability, so \(\Phi_D\) and \(\mathcal E_{D,k}=\frac{1}{(n-k)!}\partial_t^{n-k}\Phi_D|_{t=0}\) are real-stable, hence Lorentzian and denormalized-Lorentzian (Brändén–Huh, Thm. 2.10 & Cor. 3.7). Applying \(\partial_{x_1}\cdots\partial_{x_n}\) to \(\prod_{i=1}^n(Mx)_i\) by Leibniz's rule sums \(\prod_{i=1}^n(Mx_{\pi(i)})_i\) over all \(\pi\in S_n\), proving (2.2). Since \(Mz_0=\mathbf 1\), \(\mathcal P_D(x+tz_0)=\prod_i((Mx)_i+t)=\Phi_D(t;x)\); comparing coefficients of \(t^{n-k}\) yields (2.3). Real-rootedness of \(\mathcal P_D(sx+tz)\) follows from hyperbolicity along \(z\in\Lambda_+(\mathcal P_D)\), and Newton's inequalities follow by Rolle's theorem.

*(2)* Differentiating \(\mathcal E_{D,k}(x)=e_k(Mx)\) by the chain rule gives \(\nabla^2\mathcal E_{D,k}(x)=M^\top H^{(k)}(s)M\) at \(s=Mx\in\mathbb R_{>0}^n\); at \(k=n\), \(e_{n-2}^{(-i,-j)}(s)=\mathcal P_D(x)/(s_is_j)\), giving the second formula in (2.4). Since \(\det M\equiv 1\pmod q\neq 0\), by Sylvester's law of inertia it suffices to prove that \(H^{(k)}(s)\) is nonsingular of inertia \((1,n-1,0)\) for every \(n\ge 2\), every \(2\le k\le n\), and every \(s\in\mathbb R_{>0}^n\).

We proceed by induction on \(k\ge 2\). For \(k=2\) and any \(n\ge 2\), \(H^{(2)}(s)=J-I\) has eigenvalues \(n-1\) (multiplicity \(1\)) and \(-1\) (multiplicity \(n-1\)), so its inertia is \((1,n-1,0)\). Now let \(3\le k\le n\) and assume the claim holds for \((k-1)\) on \(n-1\ge 2\) positive variables. For each \(r\in\{1,\dots,n\}\), let \(\widetilde H^{(k-1,-r)}(s)\) be the \(n\times n\) matrix supported on \(V\setminus\{r\}\) equal to \(H^{(k-1)}(s_{-r})\) there and zero on row and column \(r\). Comparing diagonal entries (zero) and off-diagonal entries \(i\neq j\) gives the exact decomposition
\[
 (k-2)H^{(k)}(s)=\sum_{r=1}^n s_r\,\widetilde H^{(k-1,-r)}(s), \tag{2.8}
\]
because \(\sum_{r\notin\{i,j\}}s_r e_{k-3}^{(-i,-j,-r)}(s)=(k-2)e_{k-2}^{(-i,-j)}(s)\) (each \((k-2)\)-subset of \(V\setminus\{i,j\}\) is counted once per member \(r\)). By the induction hypothesis, \(H^{(k-1)}(s_{-r})\) has exact inertia \((1,n-2,0)\), and \(s_{-r}^\top H^{(k-1)}(s_{-r})s_{-r}=(k-1)(k-2)e_{k-1}(s_{-r})>0\). Subtracting the orthogonal projection along \(s_{-r}\) kills the unique positive eigenvalue and leaves a quadratic form negative definite on \(s_{-r}^\perp\subset\mathbb R^{n-1}\). Hence for every \(v\in\mathbb R^n\),
\[
 v^\top\widetilde H^{(k-1,-r)}(s)v
 \le \frac{\big(s^\top\widetilde H^{(k-1,-r)}(s)v\big)^2}{s^\top\widetilde H^{(k-1,-r)}(s)s}
 =\frac{k-2}{k-1}\cdot\frac{\big(\nabla e_{k-1}^{(-r)}(s)^\top v\big)^2}{e_{k-1}^{(-r)}(s)},
\]
with equality **if and only if** \(v_{-r}\in\mathbb R s_{-r}\). Observe that for every \(r\),
\[
 \nabla e_{k-1}^{(-r)}(s)^\top v
 =\sum_{a\neq r}v_a e_{k-2}^{(-r,-a)}(s)
 =\big(H^{(k)}(s)v\big)_r.
\]
Therefore, if \(v\in\ker H^{(k)}(s)\), then \(\nabla e_{k-1}^{(-r)}(s)^\top v=0\) for all \(r\), so every summand \(v^\top\widetilde H^{(k-1,-r)}(s)v\le 0\), while their positive-weighted sum (2.8) is \((k-2)v^\top H^{(k)}(s)v=0\). Hence every summand vanishes, forcing \(v_{-r}\in\mathbb R s_{-r}\) for every \(r\in\{1,\dots,n\}\). Since \(n\ge k\ge 3\), overlapping \((n-1)\)-subsets force \(v=cs\) for a single scalar \(c\in\mathbb R\). Then \(0=s^\top H^{(k)}(s)v=c\,k(k-1)e_k(s)\) forces \(c=0\), so \(v=0\). Thus \(H^{(k)}(s)\) is nonsingular everywhere on the connected domain \(\mathbb R_{>0}^n\); evaluating at \(s=\mathbf 1\) gives \(H^{(k)}(\mathbf 1)=\binom{n-2}{k-2}(J-I)\) of inertia \((1,n-1,0)\), fixing the inertia on all of \(\mathbb R_{>0}^n\).

*(3)* By Rolle's theorem on \(\Phi_D(t;x)\) (Gårding's directional-derivative cone inclusion), \(\Lambda_+(\mathcal E_{D,k})\subseteq\Lambda_+(\mathcal E_{D,k-1})\). Strictness at step \(k\) is witnessed by \(s=M x\) having \(n-k+1\) equal large positive coordinates and \(k-1\) tiny negative coordinates so that \(e_{k-1}(s)>0\) while \(e_k(s)<0\) (for \(k=2\), \(s=(n-1,-1,0,\dots,0)\) has \(\mathbf 1^\top s=n-2>0\) and \(e_2(s)=-(n-1)<0\)). At \(k=2\), \(2\mathcal E_{D,2}(x)=(\mathbf 1^\top Mx)^2-\|Mx\|_2^2>0\) with \(\mathbf 1^\top Mx>0\) is literally \(Mx\in\mathcal L_n^+\). If \(u\to v\in E\), then \(M^{-1}(e_u+c\sum_{w\neq u}e_w)\) has a negative \(u\)-coordinate for large \(c\), showing \(\mathbb R_{>0}^n\subsetneq M^{-1}\mathbb R_{>0}^n\).

*(4)* In \(\operatorname{perm}(I+qA)=\sum_{\pi\in S_n}\prod_i M_{i,\pi(i)}\), every non-identity permutation decomposes into vertex-disjoint directed cycles of lengths \(\ge q+1\), contributing multiples of \(q^{q+1}\), proving (2.6). A monomial \(x^\alpha\) occurs in \(\mathcal P_D(x)=\prod_i(x_i+q\sum_{j\in O_i}x_j)\) iff there is a map \(f:V\to V\) with \(f(i)\in C_i\) and \(|f^{-1}(j)|=\alpha_j\) for all \(j\); Hall's theorem gives (2.7) because \(\{i:C_i\cap R\neq\varnothing\}=R\cup I(R)=\bigcup_{j\in R}K_j\). For the isomorphism characterization, the rank function \(r(R):=\max\{\sum_{j\in R}\alpha_j:\alpha\in\operatorname{supp}(\mathcal P_D)\}\) equals \(|\bigcup_{j\in R}K_j|\) (since \(r(R)\le|\bigcup_{j\in R}K_j|\), and picking any \(f\) mapping each \(i\in\bigcup_{j\in R}K_j\) into \(C_i\cap R\) attains equality). By Boolean Möbius inversion,
\[
 \#\big\{i\in V:C_i=T\big\}
 =\sum_{S\subseteq T}(-1)^{|T|-|S|}\big(n-r(V\setminus S)\big)
 \qquad(\forall T\subseteq V),
\]
so an isomorphism \(\sigma\) of M-convex supports determines the exact multiset of closed out-neighborhoods \(\{C_i\}_{i\in V}\) up to the column relabeling \(\sigma\) and an arbitrary row relabeling \(\tau\), i.e., \(I+A_2=P_\tau(I+A_1)P_\sigma^{-1}\). The converse is immediate. \(\square\)

---

## 3. Three-Tier Lorentzianity Classification of Arborescence and Walk-Profile Polynomials

We next determine precisely which directed combinatorial generating polynomials on \(\mathrm{QFree}(q)\) remain Lorentzian, which drop to denormalized-Lorentzian, and where directed orientation destroys M-convexity altogether.

For a root \(r\in V\), let \(\mathcal A_r^+(D)\) be the set of spanning out-arborescences rooted at \(r\). Define:
- the **arc-variable arborescence polynomial** \(T_r^{\mathrm{arc}}(D;y):=\sum_{T\in\mathcal A_r^+(D)}\prod_{e\in E(T)}y_e\),
- the **vertex-variable Kirchhoff out-arborescence polynomial**
  \[
   \mathcal T_r^{\mathrm{vtx}}(D;x):=\sum_{T\in\mathcal A_r^+(D)}\prod_{v\in V}x_v^{d_T^+(v)}
   =\det\big(L_{\mathrm{in}}(D;x)_{\widehat r,\widehat r}\big), \tag{3.1}
  \]
  where \(L_{\mathrm{in}}(D;x)_{vv}=\sum_{u\in I_v}x_u\) and \(L_{\mathrm{in}}(D;x)_{vu}=-x_u\) for \(u\to v\),
- the **unrooted arborescence polynomial** \(\mathcal T^{\mathrm{unroot}}(D;x):=\sum_{r\in V}x_r\,\mathcal T_r^{\mathrm{vtx}}(D;x)\), and
- the **rooted out-forest polynomial** \(Q_D(x;t):=\det(L_{\mathrm{in}}(D;x)+tI)/t\).

### Theorem 2 (Exact Three-Tier Arborescence and Rooted-Forest Classification, \(\forall q\ge 2\))

For every integer \(q\ge 2\) (\(g=q+1\)):

1. **Tier 1 (Real-Stable & Lorentzian).**
   - Whenever \(D-r\) is acyclic (i.e., \(r\) is a feedback vertex of \(D\)), every independent parent choice for \(v\neq r\) is automatically acyclic, so \(\mathcal T_r^{\mathrm{vtx}}(D;x)=\prod_{v\neq r}\big(\sum_{u\in I_v}x_u\big)\) is real-stable and Lorentzian.
   - For every cyclic blowup \(D=C_g[\overline{K}_{n_0},\dots,\overline{K}_{n_{g-1}}]\) with block sums \(X_k:=\sum_{u\in V_k}x_u\) and root \(r\in V_0\),
     \[
      \mathcal T_r^{\mathrm{vtx}}\big(C_g[\overline{K}_{n_0},\dots,\overline{K}_{n_{g-1}}];\,x\big)
      =x_r\cdot X_0^{n_1-1}\cdot X_1^{n_2}\cdots X_{g-2}^{n_{g-1}}\cdot X_{g-1}^{n_0-1}, \tag{3.2}
     \]
     which is real-stable and Lorentzian.
2. **Tier 2 (M-Convex & Denormalized-Lorentzian, Strictly Non-Lorentzian).**
   For the directed \(g\)-cycle \(C_g\), the rooted out-forest polynomial
   \[
    Q_{C_g}(y;t)=\frac{\prod_{a=0}^{g-1}(y_a+t)-\prod_{a=0}^{g-1}y_a}{t}
    =\sum_{j=0}^{g-1}e_j(y_0,\dots,y_{g-1})\,t^{g-1-j} \tag{3.3}
   \]
   has M-convex support, **fails Lorentzianity** for every \(g=q+1\ge 3\) with exact Hessian inertia \((2,g-1,0)\) at \(\partial_t^{g-3}Q_{C_g}\), and yet its denormalization \(N(Q_{C_g})(y;t)\) is **strictly Lorentzian** for every \(g\ge 3\) (top coordinate derivative inertia \((1,g,0)\)). Moreover, \(Q_{C_g}\) appears directly as the internal block factor of every cyclic tower \(T_2=C_g[C_g,\dots,C_g]\) by Theorem 4(4).
3. **Tier 3 (Non-M-Convex — Directed Orientation Breaks Matroid Exchange).**
   - The unrooted arborescence polynomial \(\mathcal T^{\mathrm{unroot}}(C_g;x)=\sum_{r=0}^{g-1}x_r^2\prod_{j\notin\{r,r-1\}}x_j\) **fails M-convexity** for every \(q\ge 2\) (contrast the undirected Kirchhoff polynomial \((\prod_i x_i)(\sum_i x_i)\), which is Lorentzian).
   - The arc-variable polynomial \(T_0^{\mathrm{arc}}(I(qd+1,d);y)\) **fails M-convexity** for every \(q\ge 2\) and every \(d\ge 2\).
   - The vertex-variable Kirchhoff polynomial \(\mathcal T_0^{\mathrm{vtx}}(I(2q+1,2);x)\) **fails M-convexity** for every \(q\ge 2\).

**Proof.**
*(1)* When \(D-r\) is a DAG, no directed cycle avoids \(r\), so Tutte's Matrix-Tree Theorem expands \(\det L_{\mathrm{in}}(D;x)_{\widehat r,\widehat r}=\prod_{v\neq r}(\sum_{u\in I_v}x_u)\) (a product of nonnegative linear forms). Equation (3.2) is the specialization of Theorem 4(4) below to \(B=C_g\) and edgeless children \(H_k=\overline{K}_{n_k}\) (where \(L_k=0\), \(\det(C_k I_{n_k})/C_k=C_k^{n_k-1}=X_{k-1}^{n_k-1}\), and the root-block determinant is \(x_r X_{g-1}^{n_0-1}\)).

*(2)* Because \(L_{\mathrm{in}}(C_g;y)+tI\) is cyclic bidiagonal with diagonal \(y_{a-1}+t\) and subdiagonal \(-y_{a-1}\), expanding its determinant along the two cyclic diagonals yields \(\prod_a(y_a+t)-\prod_a y_a\), giving (3.3). Its support consists of all \((\alpha,m)\in\{0,1\}^g\times\mathbb N\) with \(|\alpha|+m=g-1\) and \(m\ge 0\) (omitting only \((\mathbf 1,0)\)), which is the truncation of the M-convex support of \((t+y_0)\cdots(t+y_{g-1})\) obtained by deleting one boundary vertex \((\mathbf 1,0)\): symmetric exchange still holds since any move from \(\alpha\) toward \(\beta\) at \(t\) or \(y_i\) stays within \(|\alpha|\le g-1\). Differentiating \(g-3\) times in \(t\) yields
\[
 \frac{1}{(g-3)!}\partial_t^{g-3}Q_{C_g}(y;t)
 =\binom{g-1}{2}t^2+(g-2)t\,e_1(y)+e_2(y).
\]
Its \((g+1)\times(g+1)\) Hessian in \((t,y_0,\dots,y_{g-1})\) is
\[
 H_{\mathrm{raw}}
 =\begin{pmatrix}(g-1)(g-2) & (g-2)\mathbf 1^\top\\ (g-2)\mathbf 1 & J_g-I_g\end{pmatrix}.
\]
Eliminating the positive pivot \((g-1)(g-2)>0\) produces the Schur complement
\[
 (J_g-I_g)-\frac{g-2}{g-1}J_g=\frac{1}{g-1}J_g-I_g,
\]
whose eigenvalues are \(\frac{g}{g-1}-1=\frac{1}{g-1}>0\) (multiplicity \(1\)) and \(-1\) (multiplicity \(g-1\)). Hence \(H_{\mathrm{raw}}\) has exact inertia \((2,g-1,0)\), refuting Lorentzianity for every \(g\ge 3\). After denormalization, \(N(Q_{C_g})(y;t)=\sum_{j=0}^{g-1}\frac{t^{g-1-j}}{(g-1-j)!}e_j(y)\). Any coordinate derivative of order \(g-3\) differentiates \(r\) distinct \(y\)-variables and \(g-3-r\) times in \(t\) (if \(r\le g-3\)), producing \(\frac{1}{2}t^2+te_1(y_{\mathrm{rem}})+e_2(y_{\mathrm{rem}})\) on \(m=g-r\ge 3\) remaining \(y\)-variables, whose Hessian \(\left(\begin{smallmatrix}1 & \mathbf 1^\top\\ \mathbf 1 & J_m-I_m\end{smallmatrix}\right)\) has Schur complement \(-I_m\prec 0\) and exact inertia \((1,m,0)\); if \(r=g-2\), the remaining derivative is \(te_1(y_{\mathrm{rem}})+e_2(y_{\mathrm{rem}})\) on \(m=2\) variables, whose Hessian \(\left(\begin{smallmatrix}0&1&1\\1&0&1\\1&1&0\end{smallmatrix}\right)=J_3-I_3\) has inertia \((1,2,0)\); if \(r=g-1\), the remaining quadratic is \(0\). Thus \(N(Q_{C_g})\) is Lorentzian for every \(g\ge 3\).

*(3)* On \(C_g\), \(\alpha=(2,1,\dots,1,0)\) (root \(0\)) and \(\beta=(0,2,1,\dots,1)\) (root \(1\)) lie in \(\operatorname{supp}(\mathcal T^{\mathrm{unroot}}(C_g))\). Decreasing coordinate \(0\) from \(\alpha\) allows increasing only coordinate \(1\) or \(g-1\), yielding \((1,2,1,\dots,1,0)\) or \((1,1,\dots,1)\), neither of which has its unique \(2\) immediately after its unique \(0\).

For \(T_0^{\mathrm{arc}}(I(n,d);y)\) with \(n=qd+1\) and \(d\ge 2\), both \(T_1=\{(0,2),(2,3),\dots,(n-2,n-1),(n-1,1)\}\) (valid since \((n-1)\to 1\) has step \(2\le d\)) and \(T_2=\{(0,1),(1,2),\dots,(n-2,n-1)\}\) are spanning out-arborescences rooted at \(0\). To exchange \(e=(0,2)\in T_1\setminus T_2\) for some \(f\in T_2\setminus T_1\), the indegree-\(1\) condition at vertex \(2\) forces \(f=(1,2)\). Yet \(T_1-e+f=\{(1,2),(2,3),\dots,(n-1,1)\}\) is a directed \((n-1)\)-cycle isolated from \(0\), refuting M-convexity.

For \(\mathcal T_0^{\mathrm{vtx}}(I(n,2);x)\) with \(n=2q+1\ge 5\), exhibit two spanning out-arborescences rooted at \(0\):
- \(T_a\): the step-\(2\) Hamiltonian path \(0\to 2\to 4\to\dots\to(n-1)\to 1\to 3\to\dots\to(n-2)\), with out-degree vector \(\alpha=\mathbf 1-e_{n-2}\);
- \(T_b\): \(0\to 1,0\to 2\), \(k\to k+2\) for \(1\le k\le n-4\), and \((n-2)\to(n-1)\), all forward in \(\{0,\dots,n-1\}\), with out-degree vector \(\beta=\mathbf 1+e_0-e_{n-3}-e_{n-1}\).

At \(i=n-3\) we have \(\alpha_i=1>0=\beta_i\), and the only coordinates \(j\) with \(\alpha_j<\beta_j\) are \(j=0\) and \(j=n-2\), yielding candidates \(\gamma^{(1)}=\mathbf 1+e_0-e_{n-3}-e_{n-2}\) and \(\gamma^{(2)}=\mathbf 1-e_{n-3}\). Candidate \(\gamma^{(1)}\) has \(d^+(n-3)=d^+(n-2)=0\), leaving vertex \(n-1\) with zero indegree since \(I(n-1)=\{n-3,n-2\}\). Candidate \(\gamma^{(2)}\) forces a Hamiltonian path from \(0\) to \(n-3\). Since \(O(n-1)=\{0,1\}\) and \(0\) is the root, \((n-1)\to 1\) is forced, whence \(0\to 2\) is forced (as \(1\) already has parent \(n-1\)), and \((n-2)\to(n-1)\) is forced (as \(n-3\) is the leaf). Deleting \((n-2)\to(n-1)\to 1\) splits the path into two vertex-disjoint monotone paths inside \(\{1,\dots,n-2\}\) with steps in \(\{1,2\}\): \(P_1\) from \(2\) to \(n-2\) and \(P_2\) from \(1\) to \(n-3\) partitioning \(\{1,\dots,n-2\}\). Because no step exceeds \(2\), alternation forces \(P_2=\{1,3,5,\dots\}\) (odd) and \(P_1=\{2,4,6,\dots\}\) (even), contradicting \(n-2=2q-1\) being odd. \(\square\)

Next we classify the \(1\)-path quadratic polynomial \(W_{D,1}(x):=\sum_{u\to v}x_ux_v=\frac{1}{2}x^\top(A+A^\top)x\) and the **horizon-\((q+1)\) bivariate walk-profile polynomials**
\[
 \mathcal B_{D,j}(s,t):=\big((sI+tA^\top)^{q+1}\mathbf 1\big)_j=\sum_{k=0}^{q+1}\binom{q+1}{k}b_k(j)\,s^{q+1-k}t^k,
 \qquad
 \mathcal B_D(s,t):=\sum_{j\in V}\mathcal B_{D,j}(s,t)=\sum_{k=0}^{q+1}\binom{q+1}{k}W_k(D)\,s^{q+1-k}t^k, \tag{3.4}
\]
where \(b_k(j):=((A^\top)^k\mathbf 1)_j\) counts directed \(k\)-walks ending at \(j\) (all simple directed \(k\)-paths for \(0\le k\le q\) by \(\mathrm{QFree}(q)\)) and \(W_k(D):=\mathbf 1^\top A^k\mathbf 1\). Define also the **\(M\)-walk binomial transform** \(\mathcal M_D(s,u):=\mathbf 1^\top(sI+uM)^{q+1}\mathbf 1=\sum_{r=0}^{q+1}\binom{q+1}{r}S_r(D)s^{q+1-r}u^r\), \(S_r(D):=\mathbf 1^\top M^r\mathbf 1\).

### Theorem 3 (Path & Walk-Profile Lorentzianity Thresholds, Covariance Law, and Rigidity)

1. **Sharp threshold for \(W_{I(qd+1,d),1}(x)\).** For integers \(q\ge 2\) and \(d\ge 1\), the quadratic \(1\)-path polynomial \(W_{I(qd+1,d),1}(x)\) is Lorentzian (equivalently M-convex) **if and only if** \(q=2\) (any \(d\ge 1\)) or \((q,d)=(3,1)\).
2. **Covariance law for \(\mathcal B_D(s,t)\).** \(\mathcal B_D(s,t)\) is Lorentzian if and only if \((W_0,\dots,W_{q+1})\) has no internal zeros and is log-concave (\(W_k^2\ge W_{k-1}W_{k+1}\) for \(1\le k\le q\)). Its degree-1 log-concavity defect is the exact covariance identity
   \[
    W_1(D)^2-W_0(D)W_2(D)=-n^2\operatorname{Cov}_U(h,d^+)
    =|E|^2-n\sum_{v\in V}h_vd_v^+. \tag{3.5}
   \]
   In particular, any \(\mathrm{QFree}(q)\) digraph with \(\operatorname{Cov}_U(h,d^+)>0\) has non-Lorentzian \(\mathcal B_D(s,t)\).
3. **Vertexwise log-concavity rigidity.** If \(D\) is strongly connected and every vertex polynomial \(\mathcal B_{D,j}(s,t)\) (\(j\in V\)) is Lorentzian — even solely at index \(k=1\) (\(b_1(j)^2\ge b_0(j)b_2(j)\)) — then \(D\) is **in-regular** (\(h_j\) constant).
4. **Brändén–Huh binomial preservation and average-load contraction.** Whenever \(\mathcal B_D(s,t)\) is Lorentzian with \(W_q(D)>0\), the \(M\)-walk polynomial \(\mathcal M_D(s,u)=\mathcal B_D(s+u,qu)\) is also Lorentzian (so \((S_0,\dots,S_{q+1})\) is log-concave), and both the average walk-profile loads \(\overline\Lambda_k(D):=\frac{1}{n}(1+qW_{k+1}/W_k)\) and the \(M\)-walk ratios \(S_{k+1}/S_k\) decrease monotonically in \(k\in\{0,\dots,q\}\).

**Proof.**
*(1)* The Hessian of \(W_{D,1}\) is the symmetric adjacency matrix \(A+A^\top\) of the underlying undirected graph \(G\), which has at most one positive eigenvalue iff \(G\) is complete multipartite (plus isolates), equivalently iff its complement \(\overline G\) is a disjoint union of cliques (no induced \(P_3\)). On \(I(qd+1,d)\), if \(q=2\), every pair of vertices has cyclic distance \(\le d\), so \(G=K_{2d+1}\) (Lorentzian). If \((q,d)=(3,1)\), \(G=C_4=K_{2,2}\) (Lorentzian). Otherwise either \(q=3,d\ge 2\) or \(q\ge 4,d\ge 1\). In both cases \(n=qd+1\ge 2d+3\); vertex \(0\) is non-adjacent in \(G\) to both \(d+1\) and \(d+2\) (since \(d+2\le n-d-1\iff 2d+3\le qd+1\iff (q-2)d\ge 2\)), whereas \(d+1\) and \(d+2\) are adjacent in \(G\) (step \(1\le d\)). Thus \((d+1)-0-(d+2)\) is an induced \(P_3\) in \(\overline G\), so \(W_{I(qd+1,d),1}\) is neither M-convex nor Lorentzian.

*(2)* \(W_0=n\), \(W_1=\sum_v h_v=\sum_v d_v^+=|E|\), and \(W_2=\sum_{u\to v\to w}1=\sum_v h_v d_v^+\), giving (3.5).

*(3)* Since \(b_0(j)=1\), \(b_1(j)=h_j\ge 1\) (by strong connectivity), and \(b_2(j)=\sum_{i\in I_j}h_i\), the condition \(b_1(j)^2\ge b_0(j)b_2(j)\) reads \(h_j\ge\frac{1}{h_j}\sum_{i\in I_j}h_i\). Let \(h_{\min}:=\min_{j\in V}h_j\) and choose \(j_0\) with \(h_{j_0}=h_{\min}\). Averaging forces \(h_i=h_{\min}\) for every \(i\in I_{j_0}\). Propagating backwards along directed paths reaches all of \(V\) by strong connectivity, forcing \(h_v=h_{\min}\) everywhere.

*(4)* The matrix \(\left(\begin{smallmatrix}1&1\\0&q\end{smallmatrix}\right)\) has nonnegative entries and maps \((s,u)\mapsto(s+u,qu)\), taking \(\mathcal B_D(s,t)\) to \(\mathbf 1^\top((s+u)I+quA)^{q+1}\mathbf 1=\mathcal M_D(s,u)\). By Brändén–Huh Theorem 2.10, nonnegative linear changes of variables preserve Lorentzianity. Log-concavity of \((W_k)\) and \((S_k)\) immediately gives monotonicity of \(W_{k+1}/W_k\) and \(S_{k+1}/S_k\). \(\square\)

---

## 4. Exact Heterogeneous Substitution Calculus for Lorentzian Forms, Cones, and Arborescences

Let \(D=B[H_1,\dots,H_m]\) with child orders \(n_a=|V(H_a)|\), total order \(N=\sum_{a=1}^m n_a\), block vectors \(x^{(a)}\in\mathbb R^{n_a}\), block sums \(s_a:=\mathbf 1^\top x^{(a)}\), and external outgoing-to-block sums \(E_a(s):=q\sum_{b\in O_B(a)}s_b\). Define the **shifted Lorentzian geometric mean** of a child \(H_a\) for \(t\ge 0\):
\[
 f_{H_a}(t):=\max_{u\in\Delta_{H_a}}\Phi_{H_a}(t;u)^{1/n_a}
            =\max_{u\in\Delta_{H_a}}\Big(\prod_{v\in H_a}\big(t+(M_{H_a}u)_v\big)\Big)^{1/n_a}. \tag{4.1}
\]
Also set \(\gamma_{\mathrm{Lor}}(D):=\max_{x\in\Delta_V}\mathcal P_D(x)^{1/N}\) (analyzed in §5).

### Theorem 4 (Exact Heterogeneous Substitution Laws)

For every base digraph \(B\) of order \(m\) and arbitrary nonempty children \(H_1,\dots,H_m\):

1. **Score-product factorization.**
   \[
    \mathcal P_{B[H_1,\dots,H_m]}(x)
    =\prod_{a=1}^m\Phi_{H_a}\!\big(E_a(s);\,x^{(a)}\big)
    =\prod_{a=1}^m\sum_{r=0}^{n_a}\mathcal E_{H_a,r}(x^{(a)})\,E_a(s)^{n_a-r}. \tag{4.2}
   \]
   In particular, substitution preserves real-stability and Lorentzianity of \(\mathcal P_D\) and \(\mathcal E_{D,k}\).
2. **Shifted Gårding hyperbolicity cone.**
   \[
    x=(x^{(1)},\dots,x^{(m)})\in\Lambda_+(\mathcal P_{B[H_1,\dots,H_m]})
    \;\Longleftrightarrow\;
    x^{(a)}+E_a(s)\,M_{H_a}^{-1}\mathbf 1_{n_a}\in\Lambda_+(\mathcal P_{H_a})
    \quad(\forall\,a=1,\dots,m). \tag{4.3}
   \]
   Consequently, an internal block vector \(x^{(a)}\) may lie strictly outside \(\Lambda_+(\mathcal P_{H_a})\) while \(x\in\Lambda_+(\mathcal P_D)\), because the external join shifts each child cone outward along its canonical hyperbolic axis \(M_{H_a}^{-1}\mathbf 1_{n_a}\).
3. **Exact \(\gamma_{\mathrm{Lor}}\) substitution law and tight-tower dichotomy.**
   \[
    \gamma_{\mathrm{Lor}}\big(B[H_1,\dots,H_m]\big)
    =\max_{s\in\Delta_m}\prod_{a=1}^m\Big(s_a\,f_{H_a}\big(E_a(s)/s_a\big)\Big)^{n_a/N}, \tag{4.4}
   \]
   with the continuous limit \(s_a f_{H_a}(E_a(s)/s_a)\to E_a(s)\) as \(s_a\downarrow 0\). Whenever every child \(H_a\) is doubly \(d_a\)-regular of order \(n_a\) with \(\lambda_a:=(1+qd_a)/n_a\), we have \(f_{H_a}(t)=t+\lambda_a\) identically, so
   \[
    \gamma_{\mathrm{Lor}}\big(B[H_1,\dots,H_m]\big)
    =\max_{s\in\Delta_m}\prod_{a=1}^m\Big(\lambda_a s_a+q\sum_{b\in O_B(a)}s_b\Big)^{n_a/N}. \tag{4.5}
   \]
   In particular, for tight cyclic towers \(C_g[H_0,\dots,H_{g-1}]\) with \(H_a=I(qd_a+1,d_a)\) (\(\lambda_a=1\)), \(\gamma_{\mathrm{Lor}}=1\) **if and only if all child orders \(n_a\) are equal**; any unequal-size tight cyclic tower has \(v_q=1<\gamma_{\mathrm{Lor}}\) strictly.
4. **Multivariate Kirchhoff out-arborescence factorization.** For any root \(r\in V(H_k)\), let \(X_a:=\sum_{u\in V(H_a)}x_u\) and \(C_a:=\sum_{b\in I_B(a)}X_b\). Writing \(L_a:=L_{\mathrm{in}}(H_a;x_{H_a})\),
   \[
    \mathcal T_r^{\mathrm{vtx}}\big(B[H_1,\dots,H_m];\,x\big)
    =\frac{\mathcal T_k^{\mathrm{vtx}}(B;X_1,\dots,X_m)}{X_k}
     \cdot\Big(x_{H_k}^\top\operatorname{adj}(L_k+C_k I_{n_k})\Big)_r
     \cdot\prod_{a\neq k}\frac{\det(L_a+C_a I_{n_a})}{C_a}, \tag{4.6}
   \]
   understood as an identity of polynomials (canceling \(X_k\) and \(C_a\) formally before specialization; for \(r\in V(H_k)\), \((x_{H_k}^\top\operatorname{adj}(L_k+C_k I))_r\) is the determinant of \(L_k+C_k I\) with row \(r\) replaced by \(x_{H_k}^\top\)).
5. **Mixed-discriminant bound.** For any \(X=[x_1\mid\cdots\mid x_N]\) with columns \(x_r\in\Delta_V\), Alexandrov–Fenchel log-concavity gives
   \[
    \operatorname{perm}(M_D X)\ge N!\prod_{r=1}^N\mathcal P_D(x_r)^{1/N}
    =N!\prod_{r=1}^N\prod_{a=1}^m\Phi_{H_a}\big(E_a(s^{(r)});x_r^{(a)}\big)^{1/N}. \tag{4.7}
   \]

**Proof.**
*(1)–(2)* For \(v\in V(H_a)\), \((M_D x)_{a,v}=(M_{H_a}x^{(a)})_v+E_a(s)=(M_{H_a}(x^{(a)}+E_a(s)M_{H_a}^{-1}\mathbf 1_{n_a}))_v\). Multiplying over all \((a,v)\) yields (4.2), and requiring every coordinate strictly positive yields (4.3).

*(3)* Decomposing \(x\in\Delta_V\) into block totals \(s\in\Delta_m\) and conditional laws \(u^{(a)}=x^{(a)}/s_a\in\Delta_{H_a}\) (when \(s_a>0\)) makes the factors \(\Phi_{H_a}(E_a(s);s_a u^{(a)})=s_a^{n_a}\Phi_{H_a}(E_a(s)/s_a;u^{(a)})\) optimize independently across blocks \(a\), proving (4.4). If \(H_a\) is doubly \(d_a\)-regular, AM–GM gives \(\Phi_{H_a}(t;u)^{1/n_a}\le t+\frac{1}{n_a}\mathbf 1^\top M_{H_a}u=t+\lambda_a\), attained at \(u=\mathbf 1/n_a\), yielding (4.5). For \(B=C_g\) and \(\lambda_a=1\): if all \(n_a\) are equal, AM–GM gives \(\prod_a(s_a+qs_{a+1})^{1/g}\le\frac{1}{g}\sum_a(s_a+qs_{a+1})=1\), attained at \(s=\mathbf 1/g\). If the \(n_a\) are not all equal, the gradient of \(\sum_a n_a\log(s_a+qs_{a+1})\) at \(s=\mathbf 1/g\) has \(a\)-th coordinate \(g(n_a+qn_{a-1})\); since \(I+qP_{C_g}^\top\) is invertible, this vector is nonconstant, so moving along a zero-sum ascent direction from \(\mathbf 1/g\) strictly increases the product above \(1\).

*(4)* Work over the polynomial ring \(\mathbb Q[x_1,\dots,x_N]\) (where \(X_a,C_a\) are nonzero linear forms). In \(L_{\mathrm{in}}(D;x)\), diagonal block \(a\) is \(D_a:=L_a+C_a I_{n_a}\) with \(D_a\mathbf 1_{n_a}=C_a\mathbf 1_{n_a}\), and off-diagonal block \((a,b)\) for \(b\to a\) in \(B\) is \(-\mathbf 1_{n_a}x_{H_b}^\top\). For every \(a\neq k\), perform a change of basis on block \(a\) whose first basis vector is \(\mathbf 1_{n_a}\) and whose remaining \(n_a-1\) vectors satisfy \(x_{H_a}^\top w=0\) (valid over the fraction field \(\mathbb Q(x)\)). Since \(D_a\mathbf 1_{n_a}=C_a\mathbf 1_{n_a}\) and every off-diagonal block from \(b\to a\) has image inside \(\mathbb Q(x)\mathbf 1_{n_a}\) and kernel containing \(x_{H_a}^\perp\), block \(a\) splits into its \((n_a-1)\)-dimensional internal quotient of determinant \(\det(D_a)/C_a\) and a \(1\)-dimensional scalar coordinate on \(\mathbf 1_{n_a}\) whose diagonal entry is \(C_a\) and whose off-diagonal entry from \(b\to a\) is \(-X_b\) (for \(b\neq k\)) or \(-x_{H_k\setminus\{r\}}^\top\) (for \(b=k\)). Taking the Schur complement of the \((m-1)\times(m-1)\) base matrix \(L_{\mathrm{in}}(B;X)_{\widehat k,\widehat k}\) (whose determinant is \(\mathcal T_k^{\mathrm{vtx}}(B;X)\) and whose \((b,a)\) block couples into \(H_k\setminus\{r\}\) with total weight \(\sum_{b\to k}X_b\cdot\text{return}=C_k\) — specifically, because every row sum of \(L_{\mathrm{in}}(B;X)\) is zero, \(L_{\mathrm{in}}(B;X)_{\widehat k,\widehat k}^{-1}(X_k\mathbf 1_{O_B(k)})=\mathbf 1_{B\setminus\{k\}}\) when \(B\) has a spanning out-arborescence from \(k\), so the feedback Schur complement into \(H_k\setminus\{r\}\) is exactly \(-\frac{C_k}{X_k}\mathbf 1_{n_k-1}x_{H_k\setminus\{r\}}^\top\)!). Thus
\[
 \det L_{\mathrm{in}}(D;x)_{\widehat r,\widehat r}
 =\mathcal T_k^{\mathrm{vtx}}(B;X)\Big(\prod_{a\neq k}\frac{\det D_a}{C_a}\Big)
  \det\!\Big((D_k)_{\widehat r,\widehat r}-\frac{C_k}{X_k}\mathbf 1_{n_k-1}x_{H_k\setminus\{r\}}^\top\Big).
\]
Using the bordered determinant identity
\[
 X_k\det\!\Big((D_k)_{\widehat r,\widehat r}-\frac{C_k}{X_k}\mathbf 1_{n_k-1}x_{H_k\setminus\{r\}}^\top\Big)
 =\det\begin{pmatrix}X_k & x_{H_k\setminus\{r\}}^\top\\ C_k\mathbf 1_{n_k-1} & (D_k)_{\widehat r,\widehat r}\end{pmatrix},
\]
and subtracting the sum of all columns \(v\in H_k\setminus\{r\}\) from column \(0\) changes the top entry to \(X_k-\sum_{v\neq r}x_v=x_r\) and entry \(w\neq r\) to \(C_k-\sum_{v\neq r}(D_k)_{wv}=(D_k)_{wr}\) (since \(D_k\mathbf 1=C_k\mathbf 1\)). The resulting matrix is literally \(D_k\) with row \(r\) replaced by \(x_{H_k}^\top\), whose determinant is \((x_{H_k}^\top\operatorname{adj}D_k)_r\). Multiplying through proves (4.6).

*(5)* Immediate from (2.2), (4.2), and the Alexandrov–Fenchel / Gårding mixed-volume inequality \(\operatorname{Pol}_N(\mathcal P_D)(x_1,\dots,x_N)\ge\prod_{r=1}^N\mathcal P_D(x_r)^{1/N}\) for any hyperbolic polynomial \(\mathcal P_D\) and \(x_r\in\overline{\Lambda_+(\mathcal P_D)}\). \(\square\)

---

## 5. Two Brand-New Constructive Lorentzian All-\(q\) CH Criteria and Exact Rigidity

### 5.1. Criterion L1: Hyperbolic-Cone / Alexandrov–Fenchel Geometric-Mean Criterion

For \(1\le k\le n\), define the **\(k\)-th Maclaurin–Lorentzian functional**
\[
 \gamma_{\mathrm{AF},k}(D)
 :=\max_{x\in\Delta_V}\left(\frac{\mathcal E_{D,k}(x)}{\binom nk}\right)^{1/k},
 \qquad
 \gamma_{\mathrm{Lor}}(D):=\gamma_{\mathrm{AF},n}(D)=\max_{x\in\Delta_V}\mathcal P_D(x)^{1/n}. \tag{5.1}
\]
Note \(\gamma_{\mathrm{AF},1}(D)=\max_{j\in V}\frac{1+qh_j}{n}=\gamma_{\mathrm{AM}}(D)\) is the uniform-dual first-moment bound.

**Definition (Criterion L1).** A digraph \(D\) **passes Criterion L1** if \(\gamma_{\mathrm{Lor}}(D)\le 1\).

### Theorem 5 (Maclaurin–Lorentzian Tower, Exact Conic & Polynomial Dualities, and L1 Rigidity)

For every digraph \(D\) of order \(n\ge 2\) and every integer \(q\ge 2\):

1. **Monotone Alexandrov–Fenchel hierarchy.**
   \[
    v_q(D)\le \gamma_{\mathrm{Lor}}(D)=\gamma_{\mathrm{AF},n}(D)
    \le \gamma_{\mathrm{AF},n-1}(D)\le\cdots\le\gamma_{\mathrm{AF},2}(D)
    \le \gamma_{\mathrm{AF},1}(D)=\gamma_{\mathrm{AM}}(D). \tag{5.2}
   \]
2. **Exact rational degree-2 hyperbolic-cone duality.** With \(H_2=\nabla^2\mathcal E_{D,2}=M^\top(J-I)M\), the square \(\gamma_{\mathrm{AF},2}(D)^2=\frac{1}{n(n-1)}\max_{x\in\Delta_V}x^\top H_2 x\) is **exact rational**, attained at a **unique rational maximizer** \(x_2^*\in\Delta_V\cap\mathbb Q^n\) solving the nonsingular linear KKT system \((H_2)_{S,S}(x_2^*)_S=\lambda\mathbf 1_S\) on \(S=\operatorname{supp}(x_2^*)\). Moreover, strong second-order cone duality holds over the dual hyperbolicity cone \((J-I)\mathcal L_n^+\cap\Delta_V=\{p\in\Delta_V:\|p\|_2^2<\frac{1}{n-1}\}\):
   \[
    \gamma_{\mathrm{AF},2}(D)
    =\min_{\substack{p\in\Delta_V\\ \|p\|_2^2<\frac{1}{n-1}}}
     \frac{\max_{j\in V}(M^\top p)_j}{\sqrt{n\big(1-(n-1)\|p\|_2^2\big)}}, \tag{5.3}
   \]
   attained at the strictly positive rational Gårding-polar dual \(p^{\mathrm{AF2}}:=\frac{(J-I)Mx_2^*}{(n-1)\mathbf 1^\top Mx_2^*}\in\Delta_V^\circ\cap\mathbb Q^n\). Setting \(\mu_{\mathrm{AF},2}(D):=\max_j(M^\top p^{\mathrm{AF2}})_j\), \(\alpha:=\frac{1}{n}\mathbf 1^\top Mx_2^*\), and \(\sigma^2:=\frac{1}{n}\|Mx_2^*-\alpha\mathbf 1\|_2^2\), we have the exact variance identities
   \[
    \gamma_{\mathrm{AF},2}(D)^2=\alpha^2-\frac{\sigma^2}{n-1},
    \qquad
    \mu_{\mathrm{AF},2}(D)=\alpha-\frac{\sigma^2}{(n-1)\alpha}=\frac{\gamma_{\mathrm{AF},2}(D)^2}{\alpha},
    \qquad
    v_q(D)\le \mu_{\mathrm{AF},2}(D)\le \gamma_{\mathrm{AF},2}(D). \tag{5.4}
   \]
3. **Exact Gårding-cone & polynomial duality for Criterion L1 (zero roots, exact rational certification).**
   \[
    \gamma_{\mathrm{Lor}}(D)
    =\inf_{z\in\Lambda_+(\mathcal P_D)}\mathcal P_D(z)^{1/n}\frac{\max_{j\in V}(\nabla\log\mathcal P_D(z))_j}{n}
    =\min_{p\in\Delta_V^\circ}\frac{\max_{j\in V}(M^\top p)_j}{n\big(\prod_{i=1}^n p_i\big)^{1/n}}
    =\min_{p\in\Delta_V^\circ}e^{D_{\mathrm{KL}}(u\|p)}\max_{j\in V}(M^\top p)_j, \tag{5.5}
   \]
   where \(u=\mathbf 1/n\). Consequently, **Criterion L1 passes (\(\gamma_{\mathrm{Lor}}(D)\le 1\)) if and only if** there exists \(w\in\mathbb R_{>0}^n\) satisfying the scale-invariant degree-\(n\) polynomial inequality
   \[
    \Big(\max_{j\in V}(M^\top w)_j\Big)^n\le n^n\prod_{i=1}^n w_i. \tag{5.6}
   \]
   Every such \(w\) directly constructs a strictly positive weighted-CH dual law \(p:=w/(\mathbf 1^\top w)\in\Delta_V^\circ\) with \(\max_j(M^\top p)_j\le(\prod_i(np_i))^{1/n}\le 1\), certifying \(v_q(D)\le 1\). Strict passage (\(\gamma_{\mathrm{Lor}}(D)<1\)) is certified in exact rational arithmetic by a single rational vector \(w\in\mathbb Q_{>0}^n\) strictly satisfying (5.6). By contrast, replacing the geometric-mean denominator \(n/\mathcal P_D(z)^{1/n}\) in (5.5) by the harmonic-mean denominator \(\sum_{i=1}^n(Mz)_i^{-1}\) recovers the exact game value over the Gårding cone:
   \[
    v_q(D)=\inf_{z\in\Lambda_+(\mathcal P_D)}\frac{\max_{j\in V}(\nabla\log\mathcal P_D(z))_j}{\sum_{i=1}^n(Mz)_i^{-1}}. \tag{5.7}
   \]
4. **Exact positive-equality rigidity of L1.** Among all digraphs passing Criterion L1 (\(\gamma_{\mathrm{Lor}}(D)\le 1\)), game equality \(v_q(D)=1\) is **automatically positive** and holds **if and only if**
   \[
    1+qh_j=n\quad(\forall\,j\in V)\qquad\text{and}\qquad M^{-1}\mathbf 1>0. \tag{5.8}
   \]

**Proof.**
*(1)* For any \(x\in\Delta_V\), \(Mx\in\mathbb R_{\ge 0}^n\), so Maclaurin's inequalities (equivalently Theorem 1(1) along \(z_0=M^{-1}\mathbf 1\)) give \(\min_i(Mx)_i\le\mathcal P_D(x)^{1/n}\le\dots\le(\mathcal E_{D,k}(x)/\binom nk)^{1/k}\le\frac{1}{n}\mathbf 1^\top Mx\). Taking \(\max_{x\in\Delta_V}\) yields (5.2).

*(2)* Because \(H_2=M^\top(J-I)M\) has exact inertia \((1,n-1,0)\) (Theorem 1(2)) and \(x^\top H_2x>0\) on \(\Delta_V^\circ\), \(\sqrt{x^\top H_2x}\) is concave on \(\Delta_V\), so KKT conditions are necessary and sufficient for global maximization of \(x^\top H_2x\) on \(\Delta_V\): \((H_2x_2^*)_j=\lambda\) on \(S=\operatorname{supp}(x_2^*)\) and \((H_2x_2^*)_j\le\lambda\) off \(S\), with \(\lambda=(x_2^*)^\top H_2x_2^*>0\). Any \(v\in\ker(H_2)_{S,S}\) lies in \((H_2x_2^*)^\perp\), on which \(H_2\) is strictly negative definite (since its sole positive eigenvalue is exhausted by \(x_2^*\)), forcing \(v=0\); thus \((H_2)_{S,S}\) is nonsingular and \(x_2^*\in\Delta_V\cap\mathbb Q^n\) is unique and rational. For any \(p\in\Delta_V\) with \(\|p\|_2^2<\frac{1}{n-1}\), set \(s:=(J-I)^{-1}p=\frac{1}{n-1}\mathbf 1-p\); then \(\mathbf 1^\top s=\frac{1}{n-1}>0\) and \(s^\top(J-I)s=p^\top(J-I)^{-1}p=\frac{1}{n-1}-\|p\|_2^2>0\), so \(s\in\mathcal L_n^+\). For every \(x\in\Delta_V\), \(Mx\in\overline{\mathcal L_n^+}\), and the reverse Cauchy–Schwarz / Alexandrov–Fenchel inequality on signature \((1,n-1)\) gives
\[
 \sqrt{x^\top H_2x}\sqrt{s^\top(J-I)s}\le(Mx)^\top(J-I)s=p^\top Mx\le\max_j(M^\top p)_j.
\]
Dividing by \(\sqrt{n(n-1)s^\top(J-I)s}=\sqrt{n(1-(n-1)\|p\|_2^2)}\) proves \(\le\) in (5.3). Since \(Mx_2^*\in\mathcal L_n^+\), every coordinate of \((J-I)Mx_2^*=(\mathbf 1^\top Mx_2^*)\mathbf 1-Mx_2^*\) is strictly positive, so \(p^{\mathrm{AF2}}\in\Delta_V^\circ\cap\mathbb Q^n\), with \(\max_j(M^\top p^{\mathrm{AF2}})_j=\frac{\lambda}{(n-1)\mathbf 1^\top Mx_2^*}\) and \((p^{\mathrm{AF2}})^\top(J-I)^{-1}p^{\mathrm{AF2}}=\frac{\lambda}{(n-1)^2(\mathbf 1^\top Mx_2^*)^2}\), attaining equality in (5.3). Expanding \(\lambda=(\mathbf 1^\top Mx_2^*)^2-\|Mx_2^*\|_2^2=n(n-1)\alpha^2-n\sigma^2\) yields (5.4).

*(3)* Since \(M\) is invertible, \(z\mapsto s=Mz\) maps \(\Lambda_+(\mathcal P_D)\) bijectively onto \(\mathbb R_{>0}^n\), and normalizing \(p_i:=(Mz)_i^{-1}/\sum_r(Mz)_r^{-1}\) maps \(\Lambda_+(\mathcal P_D)\) onto \(\Delta_V^\circ\) with \(\nabla\log\mathcal P_D(z)=M^\top((Mz)_i^{-1})_i\), immediately proving the equivalence of the middle two expressions in (5.5) and also (5.7) (since \(\inf_{p\in\Delta_V^\circ}\max_j(M^\top p)_j=v_q(D)\)). For any \(x\in\Delta_V\) and \(p\in\Delta_V^\circ\), weighted AM–GM yields
\[
 \Big(\prod_{i=1}^n p_i(Mx)_i\Big)^{1/n}\le\frac{1}{n}\sum_{i=1}^n p_i(Mx)_i=\frac{1}{n}p^\top Mx\le\frac{1}{n}\max_{j\in V}(M^\top p)_j,
\]
proving \(\gamma_{\mathrm{Lor}}(D)\le\text{RHS}\) of (5.5). Conversely, because \(-\nabla^2\log\mathcal P_D(x)=M^\top S_x^{-2}M\succ 0\), \(\log\mathcal P_D\) is strictly concave on \(\Delta_V\) and attains its global maximum at a unique \(x^*\in\Delta_V\) with \(Mx^*>0\). KKT optimality gives \((\nabla\log\mathcal P_D(x^*))_j\le\lambda\) with equality on \(\operatorname{supp}(x^*)\); pairing with \(x^*\) yields \(\lambda=\langle\nabla\log\mathcal P_D(x^*),x^*\rangle=n\). Setting \(z=x^*\) attains equality in (5.5). Canceling \((\mathbf 1^\top w)^n\) in \(p=w/(\mathbf 1^\top w)\) proves the equivalence with (5.6); by AM–GM \(n^n\prod p_i\le(\sum p_i)^n=1\), so \(\max_j(M^\top p)_j\le 1\).

*(4)* Suppose \(\gamma_{\mathrm{Lor}}(D)\le 1\) and \(v_q(D)=1\), and pick any optimal right law \(w\in\Delta_V\) (\(Mw\ge\mathbf 1\)). Then \(1\le\prod_i(Mw)_i=\mathcal P_D(w)\le\gamma_{\mathrm{Lor}}(D)^n\le 1\), forcing \((Mw)_i=1\) for all \(i\), so \(w=M^{-1}\mathbf 1\). Since \((\operatorname{adj}M\mathbf 1)_i\equiv 1\pmod q\), no coordinate of \(w\) vanishes, hence \(w>0\) automatically. Thus \(w\) is an interior global maximizer of \(\log\mathcal P_D\) on \(\Delta_V\), so KKT gives \(\nabla\log\mathcal P_D(w)=n\mathbf 1\); because \(Mw=\mathbf 1\), \(\nabla\log\mathcal P_D(w)=M^\top\mathbf 1\), proving \(1+qh_j=n\) for all \(j\). Conversely, (5.8) implies \(w:=M^{-1}\mathbf 1>0\) has mass \(\mathbf 1^\top w=\frac{1}{n}\mathbf 1^\top M w=1\), so \(w\in\Delta_V^\circ\), \(Mw=\mathbf 1\), and testing \(w=\mathbf 1\) in (5.6) gives \(\gamma_{\mathrm{Lor}}(D)=1=v_q(D)\). \(\square\)

---

### 5.2. Criterion L2: Log-Concave Horizon-\(q\) Walk-Profile Criterion

Recall the bivariate walk-profile polynomials \(\mathcal B_D(s,t)\) and \(\mathcal B_{D,j}(s,t)\) from (3.4), where \(b_k=(A^\top)^k\mathbf 1\) and \(W_k=\mathbf 1^\top A^k\mathbf 1\). Because \(D\in\mathrm{QFree}(q)\), \(k=q\) is the exact maximum horizon at which every walk counted by \(b_k\) is guaranteed to be a simple directed path (linear out-arborescence of depth \(k\)).

**Definition (Criterion L2).** A digraph \(D\) **passes Criterion L2** if:
1. \(W_q(D)>0\) and \(\mathcal B_D(s,t)=\mathbf 1^\top(sI+tA)^{q+1}\mathbf 1\) is **Lorentzian** (equivalently \(W_k(D)^2\ge W_{k-1}(D)W_{k+1}(D)\) for all \(1\le k\le q\), with no internal zeros), and
2. the horizon-\(q\) polarized walk-profile load satisfies
   \[
    \Lambda_q(D)
    :=\max_{j\in V}\frac{(\partial_s+q\partial_t)\partial_t^q\mathcal B_{D,j}}{\partial_s\partial_t^q\mathcal B_D}
    =\max_{j\in V}\frac{b_q(j)+q\,b_{q+1}(j)}{W_q(D)}\le 1. \tag{5.9}
   \]

### Theorem 6 (Soundness, Contraction, and Exact Positive-Equality Rigidity of Criterion L2)

For every digraph \(D\) and every integer \(q\ge 2\):

1. **Constructive weighted CH certification.** If \(D\) passes Criterion L2, then the empirical terminal law of a uniformly random simple directed \(q\)-path,
   \[
    p^{(q)}:=\frac{b_q}{W_q(D)}=\frac{(A^\top)^q\mathbf 1}{\mathbf 1^\top A^q\mathbf 1}\in\Delta_V\cap\mathbb Q_{\ge 0}^n, \tag{5.10}
   \]
   satisfies \(\max_{j\in V}(M^\top p^{(q)})_j=\Lambda_q(D)\le 1\), constructively certifying \(v_q(D)\le\Lambda_q(D)\le 1\). Moreover, Lorentzianity of \(\mathcal B_D(s,t)\) guarantees monotone contraction of the average walk-profile loads \(\overline\Lambda_0(D)\ge\overline\Lambda_1(D)\ge\cdots\ge\overline\Lambda_q(D)\) (Theorem 3(4)).
2. **Exact positive-equality rigidity of L2.** On any digraph \(D\) with minimum indegree \(\delta^-(D)\ge 1\) (in particular on every strongly connected digraph), among graphs passing Criterion L2, game equality \(v_q(D)=1\) is **automatically positive** and holds **if and only if**
   \[
    M^{-1}\mathbf 1>0,\qquad
    b_q+q\,b_{q+1}=W_q(D)\mathbf 1,\qquad\text{and}\qquad
    \mathcal B_D(s,t)\text{ is Lorentzian.} \tag{5.11}
   \]

**Proof.**
*(1)* Direct matrix multiplication gives \((M^\top b_q)_j=b_q(j)+q(A^\top b_q)_j=b_q(j)+q b_{q+1}(j)\). Dividing by \(W_q(D)=\mathbf 1^\top b_q>0\) gives \((M^\top p^{(q)})_j=(b_q(j)+qb_{q+1}(j))/W_q(D)\le\Lambda_q(D)\le 1\), proving \(v_q(D)\le\Lambda_q(D)\le 1\) by (1.1).

*(2)* Because \(\delta^-(D)\ge 1\), every vertex \(j\in V\) has a backward walk of length \(q\), so \(b_q(j)\ge 1\) and \(p^{(q)}\in\Delta_V^\circ\) is strictly positive. Suppose Criterion L2 passes and \(v_q(D)=1\), and let \(w\in\Delta_V\) be any optimal right law (\(Mw\ge\mathbf 1\)). Then \(1\le (p^{(q)})^\top Mw=(M^\top p^{(q)})^\top w\le 1\). Strict positivity of \(p^{(q)}\) forces \(Mw=\mathbf 1\), so \(w=M^{-1}\mathbf 1\), which has no zero entries modulo \(q\) and is hence strictly positive (\(w>0\)). Strict positivity of \(w\) then forces \(M^\top p^{(q)}=\mathbf 1\), i.e., \(b_q+qb_{q+1}=W_q\mathbf 1\). Conversely, (5.11) gives \(M^\top p^{(q)}=\mathbf 1\) (so L2 passes and \(v_q\le 1\)) and \(w=M^{-1}\mathbf 1>0\) satisfies \(\mathbf 1^\top w=(p^{(q)})^\top Mw=1\) (so \(v_q\ge 1\)), yielding a positive tight pair. \(\square\)

---

## 6. Strict Bidirectional Separations on Strong, Prime, Two-Sided Irregular, Nonnormal \(\mathrm{QFree}(q)\) Families

Define two explicit infinite families for all integers \(q\ge 2\):

1. **Family \(G_1(q,d)\) (\(q\ge 2,\ d\ge 3\)):** Order \(n=qd+4\). Start with the circulant interval \(I(qd+4,d)\) on \(\mathbb Z/n\mathbb Z\) (steps \(1,\dots,d\)) and add the two arcs \(0\to d+2\) and \(1\to d+2\).
2. **Family \(D_B^+(q,m)\) (\(q\ge 2,\ m\ge 4(q+1)\)):** Order \(n=q+1+m\). Start with the directed Hamiltonian circuit
   \[
    x_0\to x_1\to\cdots\to x_q\to a_1\to a_2\to\cdots\to a_m\to x_0
   \]
   (spine length \(L=q+1\)) and add all fan arcs \(a_i\to x_0\) for \(1\le i\le m-1\).

### Proposition 7 (Structural Classification of Both Families)

For every \(q\ge 2\), every \(d\ge 3\), and every \(m\ge 4(q+1)\), both \(G_1(q,d)\) and \(D_B^+(q,m)\) are **strong, prime, two-sided irregular, nonnormal, and \(\mathrm{QFree}(q)\)**.

**Proof.**
*On \(G_1(q,d)\):* The spanning cycle \(i\to i+1\) proves strong connectivity. Any simple directed cycle uses at most one of the two added arcs \(0\to d+2,1\to d+2\) (they share head \(d+2\)); its maximum cyclic step is \(d+2\), and all other steps are at most \(d\), so any \(q\)-step walk advances at most \((d+2)+(q-1)d=qd+2<qd+4=n\), proving \(\mathrm{QFree}(q)\). Outdegrees are \(d\) and \(d+1\) (at \(0,1\)), indegrees are \(d\) and \(d+2\) (at \(d+2\)), and \((A^\top A)_{d+2,d+2}=d+2\neq d=(AA^\top)_{d+2,d+2}\), proving two-sided irregularity and nonnormality.

For primality, let \(U\subsetneq V\) be a proper module with \(|U|\ge 2\). Choose \(u\in U\) with \(x:=u-1\notin U\). Since \(x\to u\), modularity forces \(U\subseteq O(x)\). Pick \(v\in U\setminus\{u\}\subseteq O(x)\setminus\{u\}\).
- If \(x\neq 0\) and \(v=u+t\) with \(1\le t\le d-1\): let \(w:=u+d+1\pmod n\). Because \(x\neq 0\) and \(n=qd+4\ge 2d+4>d+2\), \(w\notin O(x)\), so \(w\notin U\). Now \(v\to w\) (step \(d+1-t\in[2,d]\)), whereas \(u\to w\) has step \(d+1\) and \(u\neq 1\) (since \(x\neq 0\)), so \(u\not\to w\), contradicting modularity.
- If \(x\in\{0,1\}\) and \(v=d+2\) (so \(u\in\{1,2\}\)): let \(y:=n-1\notin O(x)\), so \(y\notin U\). Since \(d\ge 3\), \(y\to u\) (step \(2\) or \(3\le d\)), whereas \(y\to d+2\) has step \(d+3\in[d+3,n-1]\) and \(y\notin\{0,1\}\), so \(y\not\to d+2\), a contradiction.
- If \(x=0\) (so \(u=1\)) and \(v\in\{2,\dots,d\}\): let \(y:=n-d+1=(q-1)d+5\ge d+5>d+2\), so \(y\notin O(0)\) and \(y\notin U\). Then \(y\to 1\) (step \(d\)), whereas \(y\to v\) has step \(d+v-1\in[d+1,2d-1]\subset(d,n)\) and \(y\notin\{0,1\}\), so \(y\not\to v\), a contradiction.

Thus no proper nonsingleton module exists.

*On \(D_B^+(q,m)\):* Strength follows from the Hamiltonian circuit. Deleting \(x_0\) leaves an acyclic path \(x_1\to\dots\to x_q\to a_1\to\dots\to a_m\); every cycle uses \(x_0\) and must traverse the \(q+1\) spine steps \(x_0\to\dots\to x_q\to a_1\) before any return arc \(a_i\to x_0\), so girth is \(q+2>q\), proving \(\mathrm{QFree}(q)\). Indegrees are \(1\) and \(m\) (at \(x_0\)); outdegrees are \(1\) (at spine and \(a_m\)) and \(2\) (at \(a_1,\dots,a_{m-1}\)); \((A^\top A)_{x_0,x_0}=m\neq 1=(AA^\top)_{x_0,x_0}\), proving two-sided irregularity and nonnormality. For primality, let \(U\subsetneq V\) be a module with \(|U|\ge 2\). If \(U\subseteq\{a_1,\dots,a_m\}\), the unique circuit predecessor of its earliest member \(a_r\) sends to \(a_r\) and misses all later \(a_s\in U\). Thus \(U\) meets the spine \(\{x_0,\dots,x_q\}\). Stepping backwards along single-exit spine predecessors forces \(x_0\in U\). If \(a_1\notin U\), then \(a_1\) sends only to \(x_0\) and \(a_2\), forcing \(U=\{x_0,a_2\}\), contradicted by \(a_3\) which sends to \(x_0\) and misses \(a_2\). Hence \(a_1\in U\), whose single-exit spine chain forces all of \(\{x_0,\dots,x_q\}\subseteq U\). Finally for \(i\ge 2\), the sole predecessor of \(a_i\) is \(a_{i-1}\); once \(a_{i-1},x_0\in U\), \(a_i\) cannot stay outside because it receives from \(a_{i-1}\) and not \(x_0\), so induction forces \(U=V\), contradiction. \(\square\)

### Theorem 8 (Strict Bidirectional Separation Between L1 and L2, and Defeat of Linear First-Moment Bounds, \(\forall q\ge 2\))

For every integer \(q\ge 2\), every \(d\ge 3\), and every \(m\ge 4(q+1)\):
\[
 \begin{array}{c|ccc}
  \text{Family} & \text{Uniform dual } \gamma_{\mathrm{AM}} & \text{Criterion L1 }(\gamma_{\mathrm{Lor}}) & \text{Criterion L2 }(\Lambda_q\text{ with }\mathcal B_D\text{ Lor.}) \\ \hline
  G_1(q,d) & \dfrac{qd+2q+1}{qd+4} > 1\;\;(\text{FAIL}) & < 1\;\;(\textbf{PASS}) & \ge 1+\dfrac{(2q-3)(d-1)-1}{(qd+4)d+2q} > 1\;\;(\text{FAIL}) \\[10pt]
  D_B^+(q,m) & \dfrac{1+qm}{q+1+m} > 1\;\;(\text{FAIL}) & > 1\;\;(\text{FAIL}) & \dfrac{(q+1)m}{(q+1)m+1} < 1\;\;(\textbf{PASS})
 \end{array} \tag{6.1}
\]

**Proof.**
*On \(G_1(q,d)\):* Vertex \(d+2\) has indegree \(d+2\), so \(\gamma_{\mathrm{AM}}=\frac{1+q(d+2)}{qd+4}=\frac{qd+2q+1}{qd+4}>1\) for every \(q\ge 2\).

For **Criterion L1 (PASS)**, test the explicit two-value rational witness \(w\in\mathbb Q_{>0}^n\) given by
\[
 w_i:=\begin{cases}\dfrac{d}{d+2} & i\in I(d+2)=\{0,1,\dots,d+1\},\\[6pt] 1 & \text{otherwise.}\end{cases}
\]
At column \(j=d+2\), \((M^\top w)_{d+2}=1+q(d+2)\frac{d}{d+2}=1+qd=n-3\). Every other column \(j\neq d+2\) has indegree \(d\) and weights \(\le 1\), so \((M^\top w)_j\le 1+qd=n-3\). Hence \(\max_j(M^\top w)_j=n-3\). Substituting into the exact L1 polynomial test (5.6),
\[
 \frac{\big(\max_j(M^\top w)_j\big)^n}{n^n\prod_{i=1}^n w_i}
 =\frac{\left(1-\dfrac{3}{n}\right)^n}{\left(1-\dfrac{2}{d+2}\right)^{d+2}}.
\]
For every \(t>3\), \(t\mapsto(1-3/t)^t\) increases strictly to \(e^{-3}\), while for \(t\ge 4\), \(t\mapsto(1-2/t)^t\) increases strictly from \((1-2/4)^4=1/16\). Since \(e^3>1+3+\frac{9}{2}+\frac{27}{6}+\frac{81}{24}=\frac{131}{8}>16\), we obtain for **every** \(q\ge 2\) and \(d\ge 2\) (in particular \(d\ge 3\)):
\[
 \left(1-\frac{3}{n}\right)^n < e^{-3} < \frac{1}{16} < \left(\frac{3}{5}\right)^5 \le \left(1-\frac{2}{d+2}\right)^{d+2},
\]
proving \(\gamma_{\mathrm{Lor}}(G_1(q,d))<1\) strictly!

For **Criterion L2 (FAIL)**, write \(A=A_0+E\) where \(A_0\) is the adjacency of \(I(n,d)\) and \(E=E_{0,d+2}+E_{1,d+2}\). From \(d+2\), reaching \(\{0,1\}\) in cyclic steps of size \(\le d\) requires cyclic advance at least \((qd+4)-(d+2)=(q-1)d+2>(q-1)d\), hence at least \(q\) steps. Consequently no directed walk of length \(k\le q+1\) can traverse \(E\) more than once. Thus for every \(0\le k\le q+1\),
\[
 A^k=A_0^k+\sum_{r=0}^{k-1}A_0^rEA_0^{k-1-r},
 \qquad
 b_k=d^k\mathbf 1+2\sum_{r=0}^{k-1}d^r(A_0^\top)^{k-1-r}e_{d+2},
 \qquad
 W_k=d^{k-1}(nd+2k)\;\;(k\ge 1).
\]
(Note \(W_k^2-W_{k-1}W_{k+1}=4d^{2k-2}>0\), so \(\mathcal B_{G_1}(s,t)\) is strictly Lorentzian.) At \(j=d+2\), since \(I(n,d)\in\mathrm{QFree}(q)\), \((A_0^\top)^m_{d+2,d+2}=0\) for \(1\le m\le q\); only the \(r=k-1\) term survives, yielding \(b_k(d+2)=(d+2)d^{k-1}\) for all \(1\le k\le q+1\). Therefore
\[
 \Lambda_q\big(G_1(q,d)\big)
 \ge \frac{b_q(d+2)+q\,b_{q+1}(d+2)}{W_q}
 =\frac{(d+2)(1+qd)}{nd+2q}
 =1+\frac{(2q-3)(d-1)-1}{(qd+4)d+2q}>1
\]
for every \(q\ge 2\) and every \(d\ge 3\) (since \((2q-3)(d-1)-1\ge 1\cdot 2-1=1>0\)).

*On \(D_B^+(q,m)\):* At \(x_0\), \(h_{x_0}=m\), so \(\gamma_{\mathrm{AM}}=\frac{1+qm}{q+1+m}>1\) because \((q-1)m>q\).

For **Criterion L1 (FAIL)**, evaluate \(\mathcal P_{D_B^+}(x)\) at the explicit rational probability law \(x\in\Delta_V\) assigning \(x_{x_0}=\frac{3}{4}\), \(x_{x_1}=\dots=x_{x_q}=x_{a_1}=\frac{1}{4(q+1)}\), and \(x_{a_i}=0\) (\(2\le i\le m\)). Clearly \(\sum x_v=1\), and every row score satisfies \((Mx)_{x_0}\ge\frac{3}{4}\), \((Mx)_{x_r}=\frac{1+q}{4(q+1)}=\frac{1}{4}\) (\(1\le r\le q\)), and \((Mx)_{a_i}\ge q x_{x_0}=\frac{3q}{4}\ge\frac{3}{2}\) (\(1\le i\le m\)). Multiplying over all \(n=q+1+m\) rows yields, for every \(m\ge 4(q+1)\) and \(q\ge 2\),
\[
 \gamma_{\mathrm{Lor}}\big(D_B^+(q,m)\big)^n
 \ge\mathcal P_{D_B^+}(x)
 \ge\frac{3}{4^{q+1}}\left(\frac{3q}{4}\right)^m
 \ge\frac{3}{4^{q+1}}\left(\frac{3}{2}\right)^{4(q+1)}
 =3\left(\frac{81}{64}\right)^{q+1}>1,
\]
proving strict failure of Criterion L1.

For **Criterion L2 (PASS)**, induction on \(k\in\{0,1,\dots,q+1\}\) gives \(b_k(x_r)=m\) for \(0\le r<k\) and \(b_k(v)=1\) for all remaining vertices (since \(h_{x_0}=m\) and every other vertex has indegree \(1\), and \(a_1,\dots,a_m\) each have \(b_k(a_i)=1\) throughout \(k\le q+1\) because \(L=q+1\) keeps the wave of \(m\) paths inside the spine through step \(q+1\)). Hence \(W_k=(k+1)m+(q+1-k)=m+q+1+k(m-1)\) for all \(0\le k\le q+1\). Thus
\[
 W_k^2-W_{k-1}W_{k+1}=(m-1)^2>0 \qquad(1\le k\le q),
\]
so \(\mathcal B_{D_B^+}(s,t)\) is strictly Lorentzian. At \(k=q\), \(W_q=(q+1)m+1\), while \(b_q(j)+qb_{q+1}(j)\) equals \((q+1)m\) at \(x_0,\dots,x_{q-1}\), \(1+qm\) at \(x_q\), and \(1+q\) at \(a_1,\dots,a_m\). Therefore
\[
 \Lambda_q\big(D_B^+(q,m)\big)=\frac{(q+1)m}{(q+1)m+1}<1
 \qquad(\forall\,q\ge 2,\ \forall\,m\ge 1). \quad\square
\]

**Cross-pillar separations (verified in `verify_neon4.py`).**
- *Beyond \(\gamma_{\mathrm{AF},2}\) and Pillar 12 §6.1:* On \(G_1(2,3)\), \(\gamma_{\mathrm{AF},2}>1\) while L1 strictly passes; on \(G_1(q,4)\) (\(q=2,3,4\)), Pillar 12's stationary period \(\pi/P\) strictly fails (\(\max_v(1+qd_v^+)\pi_v/P>1\)) while L1 strictly passes. Conversely, on \(I(12,2)+(0\to 3)\) at \(q=4\), even the degree-2 conic criterion \(\gamma_{\mathrm{AF},2}<1\) strictly beats \(\gamma_{\mathrm{AM}}=13/12>1\).
- *Beyond Pillar 19 Thm 19:* On the tight cyclic tower \(T_2=C_g[C_g,\dots,C_g]\), every arc \(u\to v\) has a common out-neighbor, destroying star forests so Pillar 19 Thm 19 fails, whereas **both L1 and L2 pass with exact equality \(1\)**.
- *Beyond Pillar 104 B1:* On Pillar 104's strong prime family \(D_A(q,5q+7)\) (\(q=2,3,4\)), Pillar 104's equal-share criterion B1 fails (\(F(\theta^{\mathrm{eq}})\le\frac{1}{q}+\frac{2q+2}{q(2q+4)}<1\)), whereas **Criterion L2 strictly passes** (\(\Lambda_2\approx 0.685\), \(\Lambda_3\approx 0.803\), \(\Lambda_4\approx 0.928\)).

---

## 7. Two-Axis Sharp Simultaneous Lorentzian Blindness and Exact Recovery Threshold

We now calibrate the exact information loss of Lorentzian / hyperbolicity-cone invariants in the two-term decomposition \(v_q(D)^{-1}=B(D)+C(D)\) of [Pillar 104, Theorem I.1](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md), where \(B(D):=\mathbf 1^\top M^{-1}\mathbf 1\) is the signed unit mass and \(C(D):=\min_{s\ge 0,\,x+M^{-1}s\ge 0}y^\top s\) is the positive-cone feasibility correction.

### 7.1. Axis 1: Simultaneous Polarized-Hessian, Degree-2/3 M-Convex, and Arborescence Blindness (\(\Delta B=0,\ \Delta C\neq 0\))

For every integer \(q\ge 2\), construct two digraphs \(D_1^{\mathrm{GM}}(q)\) and \(D_2^{\mathrm{GM}}(q)\) on \(n=2q+9\) vertices partitioned into:
- a \(4\)-vertex independent switching block \(S=\{0,1,2,3\}=S_0\sqcup\{s_3\}\) with \(S_0=\{0,1,2\}\) and \(s_3=3\);
- six intermediate vertices \(U=U_A\sqcup U_B\), with \(U_A=\{4,5,6\}\) and \(U_B=\{7,8,9\}\);
- a short chain \(a_1\to a_2\to\dots\to a_{q-1}\) (\(q-1\) vertices, indices \(10,\dots,q+8\)) with \(u\to a_1\) for all \(u\in U_A\) and \(a_{q-1}\to s\) for all \(s\in S\);
- a long chain \(b_1\to b_2\to\dots\to b_q\) (\(q\) vertices, indices \(q+9,\dots,2q+8\)) with \(u\to b_1\) for all \(u\in U_B\) and \(b_q\to s\) for all \(s\in S\).

The only difference between \(D_1^{\mathrm{GM}}(q)\) and \(D_2^{\mathrm{GM}}(q)\) is the bipartite join \(S\to U\):
- In \(D_1^{\mathrm{GM}}(q)\), the three vertices of \(U_A\) receive from the **triangle** of pairs \(\{0,1\},\{1,2\},\{0,2\}\) (missing \(3\)), and the three vertices of \(U_B\) receive from the **star** of pairs \(\{0,3\},\{1,3\},\{2,3\}\) (all hitting \(3\)).
- In \(D_2^{\mathrm{GM}}(q)\), the assignments complement inside \(S\): \(U_A\) receives from \(\{2,3\},\{0,3\},\{1,3\}\) (star at \(3\)) and \(U_B\) receives from \(\{1,2\},\{0,2\},\{0,1\}\) (triangle missing \(3\)).

Equivalently, with the symmetric orthogonal Godsil–McKay switching matrix \(Q:=(\frac{1}{2}J_4-I_4)\oplus I_{2q+5}\),
\[
 Q^\top=Q,\qquad Q^2=I_n,\qquad Q\mathbf 1=\mathbf 1,\qquad A_2=QA_1Q^\top,\qquad M_2=QM_1Q^\top. \tag{7.1}
\]

### Theorem 9 (Axis 1 — Simultaneous Polarized-Hessian & Arborescence Blindness, \(\forall q\ge 2\))

For every integer \(q\ge 2\), \(D_1^{\mathrm{GM}}(q)\) and \(D_2^{\mathrm{GM}}(q)\) are **strong, \(\mathrm{QFree}(q)\), non-isomorphic, and non-opposite**, and they match **simultaneously**:
1. the exact characteristic polynomial (spectrum) of \(\nabla^2\mathcal E_{D,k}(\mathbf 1)\) for **every** \(2\le k\le n\) (including degree-2 \(\nabla^2\mathcal E_{D,2}\), degree-3 \(\nabla^2\mathcal E_{D,3}(\mathbf 1)\), and full \(\nabla^2\mathcal P_D(\mathbf 1)\));
2. the exact degree-2 and degree-3 M-convex supports \(\operatorname{supp}(\mathcal E_{D,2}),\operatorname{supp}(\mathcal E_{D,3})\) (both primal and dual), all vertex outdegrees and indegrees \((d_v^+,h_v)\), and the exact signed unit mass \(B(D_1^{\mathrm{GM}})=B(D_2^{\mathrm{GM}})\) (\(\Delta B=0\));
3. both full arborescence-count polynomials \(\det(L_{\mathrm{in}}+tI)/t\) and \(\det(L_{\mathrm{out}}+tI)/t\) **and** every individual vertex's spanning out- and in-arborescence counts \(\kappa_r^+(D_1^{\mathrm{GM}})=\kappa_r^+(D_2^{\mathrm{GM}})\) and \(\kappa_r^-(D_1^{\mathrm{GM}})=\kappa_r^-(D_2^{\mathrm{GM}})\) (\(\forall r\in V\)).

Yet their exact game values are **strictly separated for every \(q\ge 2\)** (\(\Delta C\neq 0\)): letting \(\ell_1\in\{q,q-1\}\) be even, \(\ell_2\in\{q-1,q\}\) be odd, \(\rho:=q^{-\ell_1}>0\), \(\sigma:=-q^{-\ell_2}<0\), and \(F:=(6q^2-\rho)(-\sigma)-(3q-2)\rho\),
\[
 (-1)^q\!\left(\frac{1}{v_q(D_2^{\mathrm{GM}}(q))}-\frac{1}{v_q(D_1^{\mathrm{GM}}(q))}\right)
 =\frac{\big(3q^2+(2q-1)\rho\big)\,F}{6q(q+1)^2(3q^2-\rho)(6q^2-\rho)}>0. \tag{7.2}
\]

**Proof.**
*Strength, \(\mathrm{QFree}(q)\), non-opposite.* Every directed cycle passes through \(S\) and traverses either \(S\to U_A\to a_1\to\dots\to a_{q-1}\to S\) (length \(q+1\)) or \(S\to U_B\to b_1\to\dots\to b_q\to S\) (length \(q+2\)), proving \(\mathrm{QFree}(q)\) and strong connectivity. Because \(\max_v d_v^+=4\) (at \(a_{q-1},b_q\)) while \(\max_v h_v=3\) (at \(a_1,b_1\)), \(D_1^{\mathrm{GM}}\not\cong(D_2^{\mathrm{GM}})^{\mathrm{op}}\); non-isomorphism follows from (7.2).

*Simultaneous invariants.* Every vertex in \(S\) has outdegree \(3\) and indegree \(2\) in both graphs, so \(Q\) commutes with \(\operatorname{diag}(d^+)\), \(\operatorname{diag}(h)\), and \(\operatorname{diag}(M\mathbf 1)\). On \(\mathbb R^S\), \(H^{(k)}(M\mathbf 1)\) has constant diagonal \(0\), constant off-diagonal inside \(S\), and constant rows to each \(v\notin S\), so \(Q\) commutes with \(H^{(k)}(M\mathbf 1)\) for every \(2\le k\le n\). Thus by (2.4) and (7.1),
\[
 \nabla^2\mathcal E_{D_2,k}(\mathbf 1)=Q\,\nabla^2\mathcal E_{D_1,k}(\mathbf 1)\,Q^\top\quad(2\le k\le n),
 \qquad
 L_{\mathrm{in}}(D_2)=QL_{\mathrm{in}}(D_1)Q^\top,
 \qquad
 L_{\mathrm{out}}(D_2)=QL_{\mathrm{out}}(D_1)Q^\top,
\]
proving (1), the characteristic-polynomial half of (3), and \(B_2=\mathbf 1^\top QM_1^{-1}Q^\top\mathbf 1=B_1\). On a strong graph \(\operatorname{supp}(\mathcal E_{D,2})\) is the full degree-2 simplex and \(\operatorname{supp}(\mathcal E_{D,3})\) is determined solely by \(\{j:h_j\ge 2\}\) (dual by \(\{i:d_i^+\ge 2\}\)), proving (2). For vertexwise arborescence counts in (3), observe that inside \(D_1^{\mathrm{GM}}\), every vertex \(s\in S\) has the same out-arborescence count \(\kappa_s^+\) and in-arborescence count \(\kappa_s^-\): indeed, every spanning out-arborescence rooted at \(s\in S\) chooses one arc from \(a_{q-1}\) or \(b_q\) into each \(s'\in S\setminus\{s\}\), one arc from \(S\) into each \(u\in U\), and one arc from \(U_A\to a_1\) and \(U_B\to b_1\), and by Theorem 4(4) / direct expansion the total number of choices depends only on the two chains' lengths and the uniform degrees \(d_s^+=3,h_s=2\) (more algebraically, because \(S\) is an independent set with constant incoming vectors from \(a_{q-1},b_q\) and constant row sums of \(A_1[S,U]\) and constant column sums of \(A_1[S,U]\), the stationary left/right null vectors of \(L_{\mathrm{in}}\) and \(L_{\mathrm{out}}\) are constant on \(S\) — check: on \(L_{\mathrm{in}}(D_1)\), setting \(v_S=c_S,v_{U_A}=c_A,v_{U_B}=c_B\) satisfies \(v^\top L_{\mathrm{in}}=0\) iff \(c_A=c_B=\frac{2}{3}c_S\), independently of which pairs are chosen in \(U_A,U_B\); on \(L_{\mathrm{out}}(D_1)\), setting \(w_S=c_S,w_{U_A}=w_{U_B}=2c_S\) satisfies \(w^\top L_{\mathrm{out}}=0\) identically!). Since \(\operatorname{adj}L_{\mathrm{in}}(D_1)=\mathbf 1(\kappa^+)^\top\) and \(\kappa^+(D_1)\) is constant on \(S\), \(Q\kappa^+(D_1)=\kappa^+(D_1)\), whence \(\operatorname{adj}L_{\mathrm{in}}(D_2)=Q\operatorname{adj}L_{\mathrm{in}}(D_1)Q^\top=\mathbf 1\kappa^+(D_1)^\top\), giving \(\kappa_r^+(D_2)=\kappa_r^+(D_1)\) for every \(r\in V\); the identical argument on \(L_{\mathrm{out}}\) gives \(\kappa_r^-(D_2)=\kappa_r^-(D_1)\) for every \(r\in V\).

*Exact closed-form primal–dual proof of (7.2).* Let \(D_{\mathrm{tri}}\) denote the graph in which \(s_3\) sends \(3\) arcs to the active even-length chain (\(\ell_1\)) and \(0\) to the slack odd-length chain (\(\ell_2\)) — so \((D_{\mathrm{tri}},D_{\mathrm{star}})=(D_1^{\mathrm{GM}},D_2^{\mathrm{GM}})\) for even \(q\) and \((D_2^{\mathrm{GM}},D_1^{\mathrm{GM}})\) for odd \(q\). Write \(\alpha:=\frac{1-\rho}{g}\), \(\beta:=\frac{1-\sigma}{g}=\frac{1+q^{-\ell_2}}{g}\). Define \(S_3\)-invariant primal vectors \(a\ge 0\) (with \(a_{S_0}=0\) on \(D_{\mathrm{tri}}\), \(a_{s_3}=0\) on \(D_{\mathrm{star}}\), and forward chain propagation \(z_j=\frac{1}{g}+(-1/q)^j(z_0-\frac{1}{g})\) along both chains):
- On \(D_{\mathrm{tri}}\): \(x_1:=a_{U_{\mathrm{act}}}=\frac{q^2-\rho}{g(3q^2-\rho)}\), \(x_2:=a_{U_{\mathrm{sl}}}=\frac{1/q-x_1}{2}\), \(a_{s_3}=1-3qx_1=\frac{3q^2+(2q-1)\rho}{g(3q^2-\rho)}\).
- On \(D_{\mathrm{star}}\): \(y_1:=a_{U_{\mathrm{act}}}=\frac{2q^2+q-\rho}{g(6q^2-\rho)}\), \(y_2:=a_{U_{\mathrm{sl}}}=\frac{1}{3q}\), \(a_{S_0}=\frac{2}{3}-2qy_1=\frac{2(3q^2+(2q-1)\rho)}{3g(6q^2-\rho)}\).

Every parameter \(x_1,x_2,y_1,y_2\) lies strictly in \((0,1/g)\) (since \(1/(2q)<1/g\) for \(q\ge 2\)), so every chain coordinate \(z_j=\frac{1}{g}+(-1/q)^j(z_0-\frac{1}{g})>0\), and \(a_{s_3}>\frac{1}{g}\), \(3a_{S_0}>\frac{1}{g}\). By construction \((Ma)_i=1\) on every row except the final vertex of the odd-length slack chain, where \(z_{\ell_2}=\frac{1}{g}+q^{-\ell_2}(\frac{1}{g}-z_0)>\frac{1}{g}\), giving strict primal feasibility \(z_{\ell_2}+qa_{s_3}>1\) (on \(D_{\mathrm{tri}}\)) and \(z_{\ell_2}+3qa_{S_0}>1\) (on \(D_{\mathrm{star}}\)).

Dually, define \(S_3\)-invariant vectors \(b\ge 0\) with \(b=0\) at the end of the slack chain, backward propagation \(b_{\mathrm{sl},\ell_2-k}=\frac{1-(-1/q)^k}{g}\) (\(0\le k\le\ell_2-1\)), \(b_{U_{\mathrm{sl}}}=\beta/3\), and active-chain endpoint \(z\) propagating backwards via \(b_{\mathrm{act},\ell_1-k}=\frac{1}{g}+(-1/q)^k(z-\frac{1}{g})\) with \(b_{U_{\mathrm{act}}}=(\alpha+\rho z)/3\):
- On \(D_{\mathrm{tri}}\): \(b_{S_0}=\frac{1-\beta/3}{2q}\), \(z_1=\frac{3q-3+3qb_{S_0}+\alpha}{3q^2-\rho}\), \(b_{s_3}=1-qz_1\);
- On \(D_{\mathrm{star}}\): \(z_2=\frac{6q-3+\alpha}{6q^2-\rho}\), \(b_{S_0}=1-qz_2\), \(b_{s_3}=\frac{1-\beta/3}{q}-b_{S_0}\).

Every column equation \((M^\top b)_j=1\) holds identically except the single column \(S_0\) (on \(D_{\mathrm{tri}}\)) or \(s_3\) (on \(D_{\mathrm{star}}\)), whose exact dual slacks simplify to
\[
 1-(b_{S_0}+qz_1)=b_{s_3}-b_{S_0}=\frac{F}{6qg(3q^2-\rho)},
 \qquad
 1-(b_{s_3}+qz_2)=b_{S_0}-b_{s_3}=\frac{F}{3qg(6q^2-\rho)}.
\]
Observe that \(F>0\) for all \(q\ge 2\): if \(q\) is even then \(-\sigma=q\rho\) and \(F=\rho(6q^3-3q+2-q\rho)>0\); if \(q\) is odd then \(-\sigma=\rho/q\) and \(F=\frac{\rho}{q}(3q^2+2q-\rho)>0\). This immediately gives strict dual slack on both graphs, together with \(b_{s_3}>b_{S_0}>\frac{1}{4q}>0\) on \(D_{\mathrm{tri}}\) and \(b_{S_0}=\frac{3q^2+2q-\rho}{g(6q^2-\rho)}\in(0,\frac{1-\beta/3}{q})\) on \(D_{\mathrm{star}}\), hence \(z_1,z_2\in(0,1/q)\) and all chain entries positive. Complementary slackness holds at every coordinate, so \(\mathbf 1^\top a=\mathbf 1^\top b=v_q^{-1}\) on both graphs. Summing the chain geometric series gives \(T_{\mathrm{tri}}=C_0+1+(3-3q-\alpha)x_1+(3-\beta)x_2\) and \(T_{\mathrm{star}}=C_0+2+(3-6q-\alpha)y_1+(3-\beta)y_2\) (same constant \(C_0\)); subtracting and factoring yields (7.2). \(\square\)

### 7.2. Axis 2 (Full Degree-\(n\) M-Convex Support Polymatroid Blindness) and Exact Recovery Threshold

### Theorem 10 (Axis 2 — Full Polymatroid Blindness, \(\Delta C=0,\ \Delta B\neq 0\))

For every integer \(q\ge 2\), let \(n=4q+3\), \(k=2q+1\), and compare \(D_1^{\mathrm{Pol}}(q):=C_n^{\mathrm{fwd}}+(0\to k)\) against \(D_2^{\mathrm{Pol}}(q):=C_n^{\mathrm{bwd}}+(1\to k)\) (the rematched-chord family of [Pillar 19, §8.D](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md)). Both graphs are strong, \(\mathrm{QFree}(q)\), non-isomorphic, and non-opposite, and satisfy \(I+A_2=S(I+A_1)\) for the cyclic shift \(S\). By Theorem 1(4), they share the **exact same full degree-\(n\) M-convex support polymatroid** \(\operatorname{supp}(\mathcal P_{D_1^{\mathrm{Pol}}})=\operatorname{supp}(\mathcal P_{D_2^{\mathrm{Pol}}})\) on the identical vertex labels. Yet both have strictly positive unit solutions (\(C=0\)) and strictly separated signed masses \(B_1\neq B_2\), separating \(v_q(D_1^{\mathrm{Pol}})\neq v_q(D_2^{\mathrm{Pol}})\). (By the expansion \(H_2(D_2)-H_2(D_1)=q(q-1)((A_2+A_2^\top)-(A_1+A_1^\top))\) when \(I+A_2=P(I+A_1)\), Axis 2 breaks degree-2 Hessian isospectrality while preserving the full polymatroid.)

### Theorem 11 (Exact Recovery Threshold of the Gårding Hyperbolicity Cone)

For every integer \(q\ge 2\), the \(S_n\)-orbit (unlabeled up to coordinate permutation) of the Gårding hyperbolicity cone \(\Lambda_+(\mathcal P_D)=M^{-1}\mathbb R_{>0}^n\subset\mathbb R^n\) — equivalently the unlabeled score-product polynomial \(\mathcal P_D(x)\) up to variable permutation — **uniquely recovers the digraph \(D\) up to isomorphism, and hence recovers \(v_q(D)\) exactly**. By contrast:
- weakening the \(S_n\)-orbit of \(\Lambda_+(\mathcal P_D)\) to its **orthogonal isometry class fixing \(\mathbf 1\)** (\(M_2=QM_1Q^\top\)) destroys recovery via \(\Delta C\neq 0\) (Theorem 9, Axis 1);
- weakening \(\mathcal P_D(x)\) to its **full M-convex support polymatroid \(\operatorname{supp}(\mathcal P_D)\)** destroys recovery via \(\Delta B\neq 0\) (Theorem 10, Axis 2).

**Proof.** The polyhedral cone \(\overline{\Lambda_+(\mathcal P_D)}=\{x\in\mathbb R^n:Mx\ge 0\}\) is pointed (since \(M\) is invertible) and has exactly \(n\) facets, whose inward facet normals are the \(n\) rows \(M_{i:}\) up to arbitrary positive scalars \(c_i>0\). Given the unordered multiset of scaled facet normals \(\{c_i M_{i:}\}_{i\in V}\) (for any fixed coordinate labeling): if a scaled normal has a single positive coordinate \(j\), then \(j\) is a sink (\(O_j=\varnothing\)); otherwise, because \(q\ge 2\), every off-diagonal positive entry equals \(q\) times the unique diagonal entry, so the **unique** coordinate \(i\) attaining the strictly smallest positive entry \(\mu_i=c_i>0\) identifies the tail vertex \(i\), and \(\{j\neq i:(c_i M_{i:})_j=q\mu_i\}\) recovers \(O_i\). Thus \(\Lambda_+(\mathcal P_D)\) uniquely determines the labeled digraph \(D\); passing to the \(S_n\)-orbit of coordinate permutations recovers \(D\) up to digraph isomorphism and hence recovers \(v_q(D)\). The unique-factorization statement for \(\mathcal P_D(x)\in\mathbb R[x_1,\dots,x_n]\) follows identically from its \(n\) linear factors. \(\square\)

---

## 8. Exact Finite Replay and Closure Scorecard

Run from the repository root via WSL Ubuntu:

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/neon4_directed_lorentzian_polynomials_alexandrov_fenchel_allq/verify_neon4.py
```

The recorded verification run exited **0**, with **0 warnings**, **0 floats**, **0 `__pycache__`**, **244 exact rational \(LDL^\top\) Sylvester-congruence signature checks**, **2.87 s** elapsed wall time, and **26,576 KiB** (~26 MB) maximum resident set size.

### Exact Blindness Calibration Sample (`verify_neon4.py`)

| \(q\) | \(n=2q+9\) | Common \(B(D_1^{\mathrm{GM}})=B(D_2^{\mathrm{GM}})\) | \(v_q(D_1^{\mathrm{GM}})^{-1}\) | \(v_q(D_2^{\mathrm{GM}})^{-1}\) | Exact \(\Delta(v_q^{-1}) = v_q(D_2)^{-1}-v_q(D_1)^{-1}\) |
|---:|---:|---:|---:|---:|---:|
| \(2\) | \(13\) | \(109/47\) | \(901/376\) | \(2737/1140\) | \(+493/107160\) |
| \(3\) | \(15\) | \(306/139\) | \(259252/117855\) | \(21559/9801\) | \(-1147/14260455\) |
| \(4\) | \(17\) | \(39131/18431\) | \(13359969/6290944\) | \(40082017/18873600\) | \(+11771233/463799846400\) |
| \(5\) | \(19\) | \(781604/375001\) | \(9159278906/4394484375\) | \(763265039/366203125\) | \(-17296289/102993530296875\) |

### Closure Scorecard & Honest Scope Boundaries

| Deliverable / Objective | Status | Theorem(s) & Exact Verification |
|---|---|---|
| \(M\)-linearized Lorentzian forms \(\mathcal P_D,\mathcal E_{D,k}\), exact signature \((1,n-1)\), cone tower, permanent polarization, M-convex support characterization | **PROVED (\(\forall q\ge 2\))** | Thm 1; 75 full-Hessian \(LDL^\top\) checks (incl. signed points in \(\Lambda_+\setminus\mathbb R_{\ge 0}^n\)), Ryser permanent AF & mod-\(q^{q+1}\) checks, all deg-2 coordinate Hessians. |
| Exact three-tier arborescence/forest Lorentzianity & path/walk-profile thresholds on \(\mathrm{QFree}(q)\) | **PROVED (\(\forall q\ge 2\))** | Thms 2–3; Tier 1 (DAG, cyclic blowups), Tier 2 (\(Q_{C_g}\) exact \((2,g-1,0)\) vs denormalized \((1,g,0)\)), Tier 3 (unrooted \(C_g\), \(T_0^{\mathrm{arc}}(I_{d})\), \(\mathcal T_0^{\mathrm{vtx}}(I_2)\)), sharp \(W_{I_d,1}\) threshold, covariance & vertexwise rigidity. |
| Exact heterogeneous substitution calculus under \(B[H_1,\dots,H_m]\) | **PROVED (\(\forall q\ge 2\))** | Thm 4; exact \(\mathcal P_D\) factorization, shifted cones, \(\gamma_{\mathrm{Lor}}\) formula + unequal tight-tower failure, multivariate Kirchhoff factorization verified on cyclic & non-cyclic bases. |
| Criterion L1 (Hyperbolic-Cone / Alexandrov–Fenchel) + degree-2 conic duality + exact positive-equality rigidity | **PROVED (\(\forall q\ge 2\))** | Thm 5; exact rational KKT degree-2 SOCP duality, zero-root polynomial test (5.6), exact rigidity (5.8), exact harmonic-mean recovery (5.7). |
| Criterion L2 (Log-Concave Horizon-\(q\) Walk-Profile) + exact positive-equality rigidity | **PROVED (\(\forall q\ge 2\))** | Thm 6; constructive \(q\)-path dual \(p^{(q)}\), monotone load contraction, exact rigidity (5.11). |
| Strict bidirectional L1 \(\leftrightarrow\) L2 separation on strong, prime, two-sided irregular, nonnormal \(\mathrm{QFree}(q)\) families + cross-pillar benchmarks | **PROVED (\(\forall q\ge 2\))** | Prop 7, Thm 8; \(G_1(q,d)\) (\(q\ge 2,d\ge 3\)) & \(D_B^+(q,m)\) (\(q\ge 2,m\ge 4(q+1)\)), plus benchmarks vs Pillars #12, #19, #104. |
| Two-axis sharp blindness (Godsil–McKay + Polymatroid) & exact Gårding-cone recovery threshold | **PROVED (\(\forall q\ge 2\))** | Thms 9–11; exact closed-form primal–dual proof (7.2) + simplex verification \(q=2..5\) + closed-form \(q=2..7\) + cone-normal reconstruction. |
| Unrestricted all-\(q\) Caccetta–Häggkvist (\(v_q(D)\le 1\) on all \(\mathrm{QFree}(q)\)) | **OPEN** | Neither L1 nor L2 is universal (e.g., unequal tight cyclic towers fail both at \(v_q=1\)); bridging the gap from \(\gamma_{\mathrm{Lor}}(D)\) to \(v_q(D)\) requires replacing the uniform-weight geometric mean in (5.5) by an adaptive hyperbolic barrier anchored to short-return exclusion. |

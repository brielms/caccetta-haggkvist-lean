# Directed walks above the girth threshold

**Directed Algebraic & Topological Graph Theory · Pillar 63 · All integers \(q\ge2\)**

*Return spectra, Martin kernels, entropy and two boundary certificates for the weighted Caccetta–Häggkvist inequality*

## Abstract

A directed walk can lose every return on passage to a cover, even with an Abelian deck group. We distinguish its return radius, operator radius and entropy by voltage, first passage and disintegration over ends. On strong regular lifts a logarithmic averaging argument identifies the return radius for amenable deck groups. On the maximal Abelian graph cover the character surface is noncompact and the walk is acyclic. We describe the difference between global solutions and the rooted Martin problem, compute critical kernels on nilpotent and tree covers, and give a substitution law that retains escape inside a cell.

Two sufficient tests for the weighted inequality use the last minimum of an integer walk and the change of harmonic measure under deletion and insertion of reduced letters. Both are sharp on rigid prime examples with unequal internal intervals. There every full-support stationary law fails and an optimum can require as many finite last-exit distributions as it has positive coordinates. A pair of binary walks shows how forgetting the projection of the boundary erases strict inequality.

## 1. Definitions and scope

Write \(g=q+1\). A base \(D=(V,E)\) is finite, nonempty, simple and has no positive closed directed walk of length at most \(q\). Write \(A_{ij}=[i\to j]\), \(O_i=\{j:i\to j\}\), \(I_j=\{i:i\to j\}\), and use natural logarithms. Laws are rows except for the input column \(w\). Finite minimax gives
\[
 M=I+qA,\qquad v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
 =\min_{p\in\Delta_V}\max_j\{p_j+q p(I_j)\}.
 \tag{1.1}
\]
Indeed if the compact convex set of row mixtures misses the closed lower orthant with ceiling \(a\), a separating normal has nonnegative coordinates and can be normalized to an input giving every row more than \(a\). The reverse inequality follows by pairing. A feasible row law at ceiling one proves weighted CH and, by uniform input, \(|V|\ge1+q\delta^+\), the assertion \(\mathrm{LiteralAllQCH}\ q\) on this graph. A sink certifies the bound, and a law on a terminal strong component extends by zero. Walk calculations take a strong nonsingleton base and a kernel \(P\) positive exactly on its arcs unless specifically restricted. Its stationary probability is \(\pi>0\).

A graph cover lifts both stars bijectively. For a sheet set and bijections \(a_{ij}\) its transition is
\[
 (i,s)\longmapsto(j,s a_{ij})\quad\text{with probability }P_{ij}.
 \tag{1.2}
\]
In a regular cover sheets form a group \(\Gamma\) with deck translations on the left. Right actions on cosets give Schreier covers. These graphs are locally finite and retain the forbidden lengths by projection. We take the universal cover of the graph as a one-complex. Attaching shortcut disks as in [Pillar 20, §§1,5](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) imposes additional relations. Identify sheets along spanning tree paths and label remaining arcs by free generators. Signed paths lift uniquely by reading inverse letters backwards. Reduced signed paths from a root form a tree, since cancellation removes exactly immediate reversals. This constructs the universal cover and its quotient by any specified transports. There are \(b=|E|-|V|+1\) generators. Abelianization gives the maximal Abelian graph cover.

A **strong lift** is irreducible on all states. The **forward domain** consists of states reachable from \(o\), and is closed under forward steps. A **global** solution includes inaccessible states. There is no Green quotient based at \(o\) for inaccessible targets. Even a strong base requires these distinctions.

Classical background includes the [nonsymmetric Kesten criterion of Dougall and Sharp](https://arxiv.org/abs/2309.01766), [Richter's nilpotent graph theorem](https://arxiv.org/abs/2305.01354), [Gouëzel and Lalley's hyperbolic Martin theory](https://smf.emath.fr/system/files/2017-08/ens_ann-sc_46_129-173.pdf) and [Gouëzel's critical local limit theorem](https://arxiv.org/abs/1209.3217). We use basic finite Perron–Frobenius theory, real and complex analysis, compactness of probabilities on compact metric spaces, and standard laws of large numbers and conditional expectation. The CH tests are in §§9–11. Section 12 concerns loss of markings.

## 2. Spectra and the cost of a finite set

Write \(T=\widetilde P\), \(m(i,s)=\pi_i\), invariant by incoming bijections. On a strong lift put
\[
 \rho=\limsup_n (T^n(x,x))^{1/n},\quad R=1/\rho,\qquad
 r_2=\lim_n\|T^n\|_{2,m}^{1/n},\qquad G_z(x,y)=\sum_{n\ge0}z^nT^n(x,y).
 \tag{2.1}
\]
The spectral radius on bounded functions is one by preservation of constants. On a nonstrong lift use pointwise diagonal return rates with \(1/0=\infty\). Concatenating paths in both directions on a strong lift shows that all entries have the same convergence parameter. Here \(0<\rho\le r_2\le1\) by the matrix coefficient bound and Jensen's inequality.

For a finite nonempty set \(B\) write \(B_i\) for its sheet slices. Define \(\Phi(s)\) as the infimum of the following ratios over \(m(B)\le s\), and \(\Phi\) without this restriction.
\[
 \frac{Q(B,B^c)}{m(B)}
 =\frac{\sum_{ij}\pi_i P_{ij}|B_i a_{ij}\mathbin{\triangle} B_j|}
        {2\sum_i\pi_i |B_i|},\qquad Q(x,y)=m(x)T(x,y).
 \tag{2.2}
\]
Outgoing and incoming fluxes coincide by invariance. With \(\mathcal E(f)=\frac12\sum Q(x,y)|f(x)-f(y)|^2\) and \(\lambda_0(s)\) the infimum of \(\mathcal E(f)/\|f\|^2\) for nonzero functions supported on sets of mass at most \(s\),
\[
 \tfrac12\Phi(s)^2\le\lambda_0(s)\le\Phi(s).
 \tag{2.3}
\]
Test indicators for the upper bound. Replace \(f\) by \(|f|\) and integrate the cut inequalities for \(\{f^2>t\}\) to get \(2\Phi(s)\|f\|^2\le\sum Q|f(x)^2-f(y)^2|\). Cauchy–Schwarz bounds the right side by \(\sqrt{2\mathcal E(f)}\,2\|f\|\).

**Theorem 2.1.** On any such cover \(r_2=1\) exactly when \(\Phi=0\), with \(r_2\le1-\Phi^2/2\). For a connected regular cover this is the Følner criterion for amenability of \(\Gamma\). On a strong regular lift
\[
 \begin{split}
 \Gamma\text{ amenable}&\quad\Longrightarrow\quad
 \rho=\min_{\chi:\Gamma\to(\mathbb R,+)}
 r_{\rm PF}\big((P_{ij}e^{\chi(a_{ij})})_{ij}\big),\\
 \rho=1&\quad\Longleftrightarrow\quad
 \Gamma\text{ amenable and }\sum_{ij}\pi_iP_{ij}\chi(a_{ij})=0
 \text{ for every such character}.
 \end{split} \tag{2.4}
\]
On a nonamenable strong regular lift the return rate is strictly smaller than this minimum.

**Proof.** Approximate invariant unit vectors follow from normalized indicators with small flux since \(\|(I-T)f\|^2\le2\mathcal E(f)\). Conversely \(|\langle Tf,f\rangle|\le\langle T|f|,|f|\rangle\le(1-\Phi^2/2)\|f\|^2\) by density and (2.3). Outside this disk the shifted operator and its adjoint are bounded below by the distance to the disk, so the range is closed and dense. Apply the spectral radius formula.

In tree gauge let \(S\) consist of the nonidentity voltages and their inverses. Write \(\psi(k)=\inf_{0<|F|\le k}\max_{a\in S}|Fa\triangle F|/|F|\) on sheets, zero for empty \(S\). Taking equal slices gives \(\Phi(k)\le\psi(k)/2\). Conversely take a largest slice \(F\). Each tree edge has slice difference at most \(2Q(B,B^c)/c\), where \(c=\min_{i\to j}\pi_iP_{ij}>0\). Following tree paths to the ends of a chord gives
\[
 \psi(s/\min\pi)\le 2(2|V|-1)\Phi(s)/c.
 \tag{2.5}
\]
Indeed \(m(B)\le|F|\le s/\min\pi\), and inversion preserves the difference. This also compares Schreier profiles. Connectedness in the regular case makes \(S\) generate \(\Gamma\). We use the finite-set definition of amenability.

For the return identity take the positive solution \(Th=\rho h\) constructed independently in §3. For fixed types and increment the ratios \(h(j,ga)/h(i,g)\) are uniformly bounded above and away from zero by translating two fixed paths and iterating. Average logarithms over a right Følner sequence, taking a common subsequence for countably many ratios. Relative to one type \(r\), let \(b_i\) be the limiting mean of \(\log(h(i,g)/h(r,g))\) and \(\chi(a)\) that of \(\log(h(r,ga)/h(r,g))\). Translation changes the mean of each fixed bounded function by a quantity tending to zero. Telescoping proves additivity and gives mean \(b_j-b_i+\chi(a)\) for the general log ratio. Jensen yields \(\sum_j P_{ij} e^{\chi(a_{ij})+b_j-b_i}\le\rho\). Conversely every character with a positive Perron vector gives a positive eigenfunction upstairs, hence an upper bound on returns by iteration.

The log Perron root is convex by Hölder applied to path sums and passage to exponential growth rates. Its derivative at zero is the stated drift by differentiation against \(\pi\). Its minimum is attained since paths to translates by signed generators bound it below by each signed character coordinate divided by a fixed path length plus a constant. Tilt using the minimizing character and Perron vector and divide by the eigenvalue. The resulting stochastic lift has the same support. Its return rate is the old rate divided by the minimum by telescoping. Nonamenability gives a strict gap by the first part. \(\square\)

**Interval lift.** On \(I(N,d)\), \(N=qd+1\), the arcs are advances \(1,\ldots,d\) modulo \(N\). Lift to the integer line with jumps of probabilities \(p_s>0\). Then \(\rho=0,\ r_2=1\) and
\[
 G_z(a,b)=[u^{b-a}](1-z\textstyle\sum_s p_s u^s)^{-1},\qquad
 1/k\le\Phi(k/N)\le\frac{\sum_s p_s\min(s,k)}k .
 \tag{2.6}
\]
Each positive translation loses at least one point. Consecutive intervals give the upper bound, exact for nonincreasing probabilities. Indeed points of ranks \(i<j\) have distance at least \(j-i\), so compression increases internal weight, and the interval ratio decreases with size. For arbitrary probabilities an exact finite minimization in (2.2) suffices since gaps greater than \(d\) can be shortened to \(d\) without losing internal arcs. The Green formula sums compositions. Let \(u>0\) solve \(z\sum p_su^s=1\). After tilting to probabilities \(zp_su^s\), the coefficient sequence tends to the reciprocal tilted mean. The tilted denominator has only the simple root 1 in the closed unit disk by the presence of step 1. Subtracting the pole leaves an analytic function on a larger disk. Thus the forward Martin end has kernel \(u^{a-o}\). This line is a quotient of the maximal Abelian lift.

There is an exact expression for the operator radius as well. For \(A_n=(T^*)^n T^n\), where the adjoint uses \(m\),
\[
 r_2=\inf_{n\ge1}\ \sup_{k\ge1}
       \left(\sup_x A_n^k(x,x)\right)^{1/(2nk)} .
 \tag{2.7}
\]
On regular lifts the inner supremum over \(x\) uses only one representative of each type. Thus the expression involves finite weighted counts of alternating forward and reversed path segments. To prove it, bound the diagonal entries by \(\|A_n\|^k\) in the normalized point basis. Conversely take a finitely supported unit vector \(f\). For \(k\) a power of two, repeated Cauchy–Schwarz gives \(\langle f,A_nf\rangle^k\le\langle f,A_n^kf\rangle\). On its support the latter is at most the trace of the positive compression, at most \(|\operatorname{supp}f|\sup_x A_n^k(x,x)\). Take roots, let \(k\) increase, then use density and \(\|A_n\|=\|T^n\|^2\). Submultiplicativity gives (2.7).

## 3. Green kernels, escape and substitution

### 3.1. Minimal functions from finite sets

For \(z>0\) let \(F_z(x,y)\) sum weights \(z^n\Pr(\text{path})\) to the first hit of \(y\), allowing time zero. When Green entries are finite, splitting at the first hit gives
\[
 G_z(x,y)=F_z(x,y)G_z(y,y),\qquad K_z(x,y)=\frac{G_z(x,y)}{G_z(o,y)}=\frac{F_z(x,y)}{F_z(o,y)}.
 \tag{3.1}
\]
The Green entry is the coefficient at the required transport in \(\sum_{n\ge0}z^n(P_{ij}a_{ij})^n\) over the group algebra, or the sum over all transports between the specified sheets. Multiplication is in path order. This is a formal identity and a nonnegative series identity.

**Theorem 3.1.** On an infinite strong lift a positive solution of \(h=zTh\) exists exactly for \(0<z\le R\). At every Green-finite parameter every normalized nonnegative solution is a barycenter of escaping limits of \(K_z\), and every minimal solution is such a limit. These last two claims also hold on a forward domain with finite Green entries.

**Proof.** Iteration bounds \(z^nT^n(x,x)\) by one. The supremum of the Perron roots on finite strongly connected induced sets equals \(\rho\). One direction follows by comparison of returns. Every positive return coefficient at time \(n\) is realized on a finite such set and repetition gives the lower bound \((T^n(x,x))^{1/n}\) there. For \(z<R\), normalize Green columns at targets tending to infinity. Each coordinate is bounded by the reciprocal weight of a fixed path from the root. A diagonal limit satisfies the equation by finite outdegree and is strictly positive by irreducibility. Taking \(z\uparrow R\) uses the same bounds locally uniformly.

Compactify by closing the normalized columns in the product of these coordinate intervals. Ordinary columns are isolated by the positive defect at their target in \((I-zT)K_z\), and escaping limits are harmonic. For a normalized solution \(h\), on its positive support use the stochastic transform \(T^h(x,y)=zT(x,y)h(y)/h(x)\). It is transient by telescoping on returns. For a growing finite set \(B\) containing the root, last visits to \(B\) give
\[
 h(x)\Pr_x^h(\text{hit }B)=
 \sum_{y\in B}G_z(x,y)h(y)\Pr_y^h(\text{no later visit to }B).
 \tag{3.2}
\]
Interpret terms at zero coordinates as zero, which can never lead to positive ones. At the root this gives the coefficients of a probability mixture of normalized columns. Its mass escapes since every fixed vertex eventually has all successors inside. Taking a weak limit proves the barycenter assertion. A probability representing an extreme point must be concentrated there, since otherwise splitting at the mean of a nonconstant coordinate gives a nontrivial convex decomposition. This proves the minimal-limit principle. A candidate boundary function \(h\) is minimal precisely when bounded harmonic functions of \(T^h\) on its support are constant, by dividing dominated solutions by \(h\). \(\square\)

The last test uses only finite path sums. For \(L=(I+T^h)/2\) require \(\|L^n(x,\cdot)-L^n(x',\cdot)\|_1\to0\) for all pairs in the support. This implies constancy. Conversely if distances stay positive choose sign functions attaining them, and extract a coordinate limit of their \(L^n\)-images. It is harmonic since \(\|L^{n+1}-L^n\|_{\infty\to\infty}\to0\) by unimodality and the vanishing maximal atom of binomial weights. The two coordinates differ. This gives a general limiting criterion for the minimal part even without geometric identification.

**Recurrence at the endpoint.** If \(G_R(o,o)=\infty\), the critical transform is recurrent by geometric summation of first returns. Nonnegative harmonic functions of an irreducible recurrent chain are constant, by stopping at another point and interchanging the points. Thus the normalized critical solution is unique. As \(z\uparrow R\), (3.1) tends at each fixed target to this solution, since transformed hitting probabilities are one. An infinite-over-infinite quotient at \(R\) is undefined. On a regular lift uniqueness makes every deck translate a scalar multiple, so the critical transform descends to the finite base. Nonamenability precludes its recurrence by Theorem 2.1. Thus every strong nonamenable regular lift has finite critical Green entries.

### 3.2. What the universal graph cover sees

Every directed path on the universal tree is reduced. On its forward domain there is one path to each vertex, with probability \(p(x)\) from the root and length \(d_x\). Thus \(\rho=0\), and
\[
 G_z(x,y)=[x\preceq y]z^{d_y-d_x}p(y)/p(x),\qquad
 K_z(x,\xi)=\frac{[x\preceq\xi]}{z^{d_x}p(x)} .
 \tag{3.3}
\]
For a normalized harmonic function the quantities \(z^{d_x}p(x)h(x)\) are consistent cylinder masses, and conversely. This identifies all minimal functions with rays and the representing measure of 1 at \(z=1\) with path law. A bounded harmonic function is the conditional average of its martingale limit on rays. The graph distance drift is one. For translation-invariant interval steps the end law is Bernoulli with entropy per step \(-\sum p_s\log p_s\). Formula (3.3) is rooted since the full tree has additional incoming stars.

### 3.3. Exact substitution, including escape inside a fiber

In \(B[H_i]\) retain internal arcs and use all joins from a cell to each successor cell. A closed walk is internal or projects, after deleting internal steps, to a positive closed walk. Hence freeness is preserved. Allow arbitrary supported probabilities and sheet bijections. On lifted states let \(U\) be the internal part of \(zT\), \(E\) its external part and write
\[
 C=\sum_{k\ge0}U^k,\quad L=CE,\qquad
 G_z=\sum_{j\ge0}L^j C,\qquad K_z(x,y)=\frac{\sum_{j\ge0}(L^j C)(x,y)}{\sum_{j\ge0}(L^j C)(o,y)}.
 \tag{3.4}
\]
This is the unique decomposition into runs with a last unfinished run. It is associative under nested substitutions by uniqueness of parsing and nonnegative summation. The supremum of \(z\) with a finite diagonal sum gives the radius on a strong lift.

**Theorem 3.2.** At finite Green entries every nonnegative finite harmonic function splits uniquely as
\[
 h=H+\sum_{k\ge0}L^k b,\qquad LH=H,\qquad Ub=b,\qquad b=\lim_n U^nh .
 \tag{3.5}
\]
Conversely any such finite sum gives a solution. The minimal rays consist of minimal \(L\)-harmonics and the sums generated by minimal \(U\)-harmonics for which the sum is finite.

**Proof.** Iterate \(h=Uh+Eh\) to get \(h=b+Lh\) by monotone summation and finite rows. Then \(L^n h\downarrow H\) and dominated summation gives \(LH=H\). Telescoping gives (3.5). Conversely \(h=b+CEh\) implies \(h=Uh+Eh\) by splitting off the first term. A finite potential \(CEh\) satisfies \(U^nCEh\to0\) by summability, which recovers \(b\). The two recovered parts depend positively and additively on \(h\), and finiteness of the sum is inherited under domination. These facts give exactly the stated extreme rays. \(\square\)

For an explicit Martin law suppose internal transports are trivial, each cross step uses a common sheet transport per pair of cells, and after choosing the next cell its entry law is \(\nu_j\). Use \(J\) for averaging within the containing cell with that law, and \(D'\) for discounted exits to cell sheets before choosing an entry site. Thus \(E=D'J\). With \(B'=JCD'\),
\[
 G_z=C+CD'\Big(\sum_{k\ge0}(B')^k\Big)JC .
 \tag{3.6}
\]
For accessible targets leaving finite sets the first term eventually vanishes at each fixed source. The terminal factor in the second term is a scalar times the unit column at the target cell sheet. It cancels in the quotient. A reduced kernel limit \(k\) therefore lifts to \(CD'k/(CD'k)(o)\) when the reduced chain is irreducible and every state can exit. Conversely \(J\) recovers the reduced function up to normalization since \(JCD'k=k\). Internal cells are finite on each sheet so finite internal Green sums imply \(b=0\). This proves the homeomorphism on the minimal parts without assuming stationary entrance distributions. Equations (3.4)–(3.5) retain arbitrary voltages and states of entry.

### 3.4. A boundary computation by finite exits, also at criticality

This version uses finite matrices and a vanishing variance test. It gives intrinsic coordinates for the minimal boundary even in the absence of a description by geodesics. On an infinite strong lift let \(B_n\) be the ball of directed radius \(n\) about \(o\), \(S_n=B_n\setminus B_{n-1}\), \(S_0=\{o\}\). Use \(0<z\le R\). Form
\[
 E_n=(I-zT_{B_n,B_n})^{-1}zT_{B_n,S_{n+1}},\qquad
 a_0(o)=1,\quad a_{n+1}(y)=E_n(o,y).
 \tag{3.7}
\]
Each inverse exists. Conjugate by any positive solution from Theorem 3.1. The killed transform leaves a finite ball with probability bounded below in a common bounded time from every site, hence has a convergent geometric series. Thus \(E_n\) counts discounted first exits. Every \(a_n\) is positive on its sphere by shortest paths. The walk cannot skip an outward sphere, so the following matrices have column sums one.
\[
 B^{\leftarrow}_n(x,y)=
 \frac{a_n(x)E_n(x,y)}{a_{n+1}(y)}\qquad(x\in S_n,\ y\in S_{n+1}).
 \tag{3.8}
\]
Let \(B^{\leftarrow}_{k,n}\) be their ordered product from \(k\) to \(n-1\).

**Theorem 3.3.** The normalized nonnegative harmonic functions correspond bijectively to probability columns \(p_n\) on \(S_n\) satisfying \(p_n=B^{\leftarrow}_n p_{n+1}\). The kernel in these coordinates is \(h(x)=p_n(x)/a_n(x)\) for \(x\in S_n\). Its minimal part consists exactly of the sequences satisfying, for every fixed \(k\),
\[
 \lim_{n\to\infty}\sum_{y\in S_n}p_n(y)
       \big\| B^{\leftarrow}_{k,n}(\cdot,y)-p_k\big\|_2^2=0 .
 \tag{3.9}
\]
At Green-finite parameters these coordinates, with the product topology, compute \(\partial_M^{\min}\) and its kernel. The construction requires no estimate on bridges. At a recurrent endpoint it returns the single normalized harmonic function.

**Proof.** A solution equals its discounted exit averages, by solving the killed finite equations. Hence \(p_n=a_n h|_{S_n}\) has the indicated consistency and mass. Conversely extend the prescribed values on \(S_{n+1}\) inside by \(E_n\). They agree on \(S_n\) by consistency and then on all lower spheres by successive uniqueness of the killed equations. This proves the affine correspondence, continuous in both directions for the product topologies.

If \(p=\alpha u+(1-\alpha)v\) is a nontrivial convex decomposition with \(0<\alpha<1\), choose \(k\) with \(u_k\ne p_k\). The variance in (3.9) is at least \(\alpha\|u_k-p_k\|^2\) by Jensen. Conversely if a variance stays bounded away from zero along a subsequence, draw \(y\) with law \(p_n\) and consider the random list of columns \(B^{\leftarrow}_{j,n}(\cdot,y)\) for \(j<n\), completed arbitrarily at higher levels. A weak subsequential limit on the compact product satisfies every consistency equation almost surely, has coordinate means \(p_j\), and has nonzero variance at level \(k\). Splitting at a nonconstant coordinate gives a nontrivial decomposition. This proves (3.9). Theorem 3.1 identifies these extreme functions with minimal Martin limits when the Green quotient exists. \(\square\)

The proof also applies on an infinite forward domain whenever the Green entries are finite. In that case each killed series converges by comparison, so no positive global solution is needed to construct \(E_n\). This includes acyclic quotients of the universal tree by terms of the lower central series, since they still project onto (5.4). For these nilpotent covers the matrices have an especially simple form. Each surviving step increases height by one, so \(E_n|_{S_n}=zT_{S_n,S_{n+1}}\) and \(a_n(y)=z^n T^n(o,y)\). For a target \(y\) of height \(n\) and a source \(x\) of height \(k\le n\), the kernel is \(z^{-k}T^{n-k}(x,y)/T^n(o,y)\). The variance test distinguishes the extremal coherent endpoint laws, including those supported on proper subgraphs.

In particular every irreducible directed hyperbolic lift at \(R\) has the explicit description (3.7)–(3.9), with \(R\) the reciprocal supremum of finite killed roots from §3.1. The identification of these coordinates with the *geometric* boundary is a further question addressed in §6.

## 4. Characters, criticality and directed nilpotent covers

Take a strong nonsingleton base with a full-support transition matrix \(P\). We first impose **irreducibility of the lift**. This hypothesis will be removed for Abelian deck groups in §5. Write \(o=(r,1)\), with voltages acting on the right, and let \(\Gamma\) be an infinite finitely generated nilpotent deck group. Write \(g\mapsto\bar g\in\mathbb Z^b\) for its Abelianization modulo torsion, in an integral basis. Put
\[
 L_\theta(i,j)=P_{ij}\exp\langle\theta,\bar a_{ij}\rangle,\qquad
 \lambda(\theta)=r_{\rm PF}(L_\theta),\qquad F(\theta)=\log\lambda(\theta),
 \qquad \Lambda_D(z)=\{\theta:F(\theta)\le-\log z\}.
 \tag{4.1}
\]
The cover and kernel in the subscript are implicit. Use the positive Perron vector \(u_\theta\) with \(u_\theta(r)=1\). A normalized harmonic function has value one at \(o\). Minimal means that its ray is extreme in the nonnegative harmonic cone. The underlying nilpotent character principle is classical. See [Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*](https://arxiv.org/abs/2305.01354) for a general graph formulation. We give the arguments for this walk, including the distinction at the convergence endpoint.

### 4.1. Pressure and the surface of minimal functions

**Theorem 4.1.** The function \(F\) is proper with positive definite Hessian and has a unique minimizer \(\theta_*\). For the return radius and every real \(0<z\le R\),
\[
 \rho=\lambda(\theta_*),\qquad R=1/\rho,\qquad
 H_\theta(i,g)=e^{\langle\theta,\bar g\rangle}u_\theta(i),
 \qquad \theta\in S_z=\{F=-\log z\}.
 \tag{4.2}
\]
The functions displayed are exactly the normalized minimal solutions of \(h=z\widetilde P h\). Every normalized solution is a unique probability mixture over \(S_z\). At all Green-finite parameters this identifies the minimal Martin boundary with \(S_z\) topologically, with boundary kernel \(H_\theta\). For \(z<R\) it is a sphere of dimension \(b-1\), and at \(R\) the positive cone has one ray. At a recurrent endpoint the ray describes the harmonic cone while the raw Green quotient is undefined. In particular, \(\rho=1\) exactly at zero stationary Abelian drift. Bounded harmonic functions at \(z=1\) are constant even when the sphere is nontrivial.

**Proof.** Analyticity follows by solving the finite eigenvector equation with the indicated normalization at a simple eigenvalue. Set
\[
 Q_\theta(i,j)=\frac{L_\theta(i,j)u_\theta(j)}
                         {\lambda(\theta)u_\theta(i)},\qquad
 \pi_\theta Q_\theta=\pi_\theta,\quad \pi_\theta\mathbf1=1.
 \tag{4.3}
\]
For a direction \(v\), let \(f_{ij}=\langle v,\bar a_{ij}\rangle\), \(w_i=\partial_v\log u_\theta(i)\), and \(\alpha=\partial_v F\). Differentiate the row sums of (4.3) once and twice and average with \(\pi_\theta\) at the parameter in question. The differences of the first and second derivatives of \(\log u\) cancel on averaging. This gives
\[
 \alpha=\sum_{ij}\pi_\theta(i)Q_\theta(i,j)f_{ij},\qquad
 \partial_v^2 F=\sum_{ij}\pi_\theta(i)Q_\theta(i,j)
                (f_{ij}+w_j-w_i-\alpha)^2.
 \tag{4.4}
\]
Vanishing would make every loop sum of \(f\) equal its length times \(\alpha\). A positive-length directed return to \(o\) gives \(\alpha=0\), and based walks to every translate then give \(v=0\). For each signed basis vector choose a based loop realizing it in the free quotient. A loop of length \(m\), label \(c\) and positive probability \(p\) gives \(mF(\theta)\ge\log p+\langle\theta,c\rangle\) by the Perron equation. These finitely many bounds prove coercivity. Consequently the regular levels above the minimum are spheres by radial projection from \(\theta_*\).

We prove the character assertion. For a central element \(c\), the translate \(T_c h(i,g)=h(i,cg)\) is harmonic. For each \(i\) fix a path from \((i,1)\) to \((i,c)\). Its left translates end at \((i,cg)\) from \((i,g)\), so iteration of the harmonic equation gives \(T_c h\le C_c h\) with a finite constant independent of \(i,g\). On a minimal ray \(T_c h=\chi(c)h\) with \(\chi(c)>0\), multiplicatively in \(c\).

Write \(\Gamma_1=\Gamma\), \(\Gamma_{k+1}=[\Gamma,\Gamma_k]\). At the last nontrivial level \(s\ge2\), any commutator \(c=[a,b']\) with \(b'\in\Gamma_{s-1}\) is central, so \(c^{m^2}=[a^m,(b')^m]\). Based directed paths realizing the four signed letters give paths for this power and its inverse of length \(O(m)\) and probability at least \(\exp(-O(m))\). Thus \(\chi(c)^{\pm m^2}\le\exp(O(m))\), forcing \(\chi(c)=1\). These commutators generate \(\Gamma_s\). The function descends to the quotient and remains minimal since any dominated quotient harmonic function lifts. Induction gives invariance under the commutator subgroup. On the Abelian quotient all translates act by positive scalars. Torsion acts trivially, yielding a real exponential, and the finite eigenvector equation gives (4.2).

For clarity, the passage from extreme rays to the full cone can be made by compactness alone. Iterating along paths from \(o\) bounds each coordinate of normalized solutions, and finite rows give closedness. Every nonempty compact face has an extreme point by successively maximizing the coordinates in an enumeration and intersecting the nested maximizing faces. If the closed convex hull of the extreme points missed a solution, separation in a finite coordinate projection followed by this face argument would give a contradiction. Hence every solution is a limit of finite mixtures of the characters just obtained. The parameter level is compact, so weak subsequential limits give representing probabilities. Their moments at all \((r,g)\) determine them uniquely, since the polynomials in the coordinates \(e^{\theta_k}\) approximate continuous functions on a containing box by multivariate Bernstein approximation. In particular each displayed character is itself extreme. A continuous injection of this compact level into the Hausdorff space of Martin functions is a homeomorphism onto its image, and the minimal-limit principle of §3 identifies the image whenever the Green kernel is finite.

A positive solution requires \(z\le R\) by iteration on returns. Conversely at \(R\) there is a positive solution by exhaustion, so (4.2) at \(R\) gives \(1/R\ge\min\lambda\). The character at the minimum gives the reverse inequality. Equation (4.4) at zero and \(F(0)=0\) give the drift test. A bounded nonnegative solution at one has mixing measure concentrated at zero by testing arbitrarily large positive and negative powers of every coordinate generator. Adding a constant treats signed bounded functions. This proves the theorem. \(\square\)

### 4.2. Does the critical kernel exist?

**Theorem 4.2.** For the irreducible nilpotent lift the Green function at \(R\) diverges exactly when \([\Gamma,\Gamma]\) is finite and \(b\le2\).

**Proof.** The critical change of measure is the lift of \(Q_{\theta_*}\). Every path of length \(m\) acquires the factor \(R^m H_{\theta_*}(y)/H_{\theta_*}(x)\) between endpoints \(x,y\), so we need ordinary recurrence of this centered walk.

First project to \(\mathbb Z^b\). Let \(C(t)_{ij}=Q_{\theta_*}(i,j)e^{\mathrm i\langle t,\bar a_{ij}\rangle}\). For \(0<s<1\), the sum over base states of the discounted diagonal Green entries at displacement zero is
\[
 (2\pi)^{-b}\int_{[-\pi,\pi]^b}\operatorname{tr}(I-sC(t))^{-1}\,dt .
 \tag{4.5}
\]
This follows by termwise Fourier inversion of a convergent geometric series. If \(C(t)u=u\ne0\), equality at a coordinate of maximum modulus propagates through every arc, giving \(e^{\mathrm i\langle t,\bar a_{ij}\rangle}u_j=u_i\) everywhere. Based loop displacements generate the lattice, so the only such torus point is zero. There the simple eigenvalue near one is \(\exp(F(\theta_*+\mathrm i t)-F(\theta_*))\) by diagonal similarity and analytic continuation. Its expansion is \(1-t^\top F''(\theta_*)t/2+O(|t|^3)\). The other terms of the trace stay bounded locally even in the periodic case. Near zero, for \(s\) close to one, the real part of the singular term is bounded above and below by positive constants times \((1-s+|t|^2)^{-1}\). Radial integration gives divergence exactly for \(b\le2\). A finite kernel of projection preserves recurrence. Indeed infinitely many visits to a finite fiber force infinitely many visits to some member, which is impossible for a transient irreducible chain. Finiteness of the kernel is equivalent to finiteness of the commutator subgroup since the Abelianization is finitely generated.

For the remaining case we supply a direct transience proof. The word balls of \(\Gamma\) have size at least \(c m^3\) at radius \(m\) if the commutator subgroup is infinite. Here are details of the elementary group argument. Each \(\Gamma_k/\Gamma_{k+1}\) is generated by finitely many iterated commutators of generators. Indeed modulo \(\Gamma_{k+1}\), commutators of an element of \(\Gamma\) with one of \(\Gamma_{k-1}\) are central, so expanding products makes the commutator additive in each slot and kills \(\Gamma_k\) in the second. This proves the assertion inductively. If the Abelianization were finite then all successive factors would be finite by the same additivity, contradicting infinitude. For some \(k\ge2\) a commutator \(c_0=[a,b']\), \(b'\in\Gamma_{k-1}\), has infinite order modulo \(\Gamma_{k+1}\). For \(0\le i,j<m\) the words \([a^m,(b')^i]c_0^j\) have distinct images \(c_0^{mi+j}\) there. Multiplying by \(m\) different powers of an element of infinite Abelian image distinguishes \(m^3\) elements in word length \(O(m)\).

Use the vertices \((r,g)\) and fix paths for right multiplication by each generator and inverse. Starting with \(g=1\), at stage \(j\ge0\) multiply by an independent uniform element of the ball of radius \(2^j\), following a fixed word and its lifted paths. The law at the beginning of a stage \(j\ge1\) has maximum atom \(O(2^{-3j})\) by convolution with the previous uniform increment. Conditional on the new increment, the expected traversal counts of any one prescribed path step over all its translates have \(\ell^2\) norm \(O(2^{-3j/2})\), since the left action is free. Summing over \(O(2^j)\) steps and averaging gives a summable bound. The total expected arc counts \(J\) are therefore square summable, with divergence \(\delta_o\) by telescoping and escape of the endpoint laws from finite sets.

Write \(T\) for the critically tilted transition matrix on the cover and \(m_x=\pi_{\theta_*}(i)\) for its invariant vertex weights. For the Green column \(f\) at \(o\) killed outside a finite set containing \(o\), extended by zero, stationarity gives
\[
 \tfrac12\sum_{x,y}m_xT_{xy}(f(x)-f(y))^2
 =\langle f,(I-T)f\rangle_m=m_o f(o).
 \tag{4.6}
\]
The positive arc weights have a common lower bound. Cauchy–Schwarz in \(f(o)=\sum J_{xy}(f(x)-f(y))\) bounds \(f(o)\) uniformly, proving transience by exhaustion. \(\square\)

### 4.3. A Heisenberg lift of a tight interval

Let \(I(n,d)\) have the steps \(1,\ldots,d\) on \(\mathbb Z/n\), with \(n=qd+1\). A walk of one through \(q\) steps advances between one and \(n-1\) in the integer lift. For \(d=5\) use the integral Heisenberg group with law
\[
 (x,y,c)(x',y',c')=(x+x',y+y',c+c'+xy').
 \tag{4.7}
\]
The labels in step order are \(1,a,a^{-1},b', (b')^{-1}\), where \(a=(1,0,0)\), \(b'=(0,1,0)\). The first step adjusts the base location freely and the others generate the group as a semigroup. With positive step probabilities \(p_s\), the constant Perron vector gives
\[
 \lambda(u,v)=p_1+p_2e^u+p_3e^{-u}+p_4e^v+p_5e^{-v},
 \qquad \rho=p_1+2\sqrt{p_2p_3}+2\sqrt{p_4p_5}.
 \tag{4.8}
\]
Thus the minimal boundary at one is a circle unless both pairs balance, in which case it is a point. The critical boundary is always one point with finite critical Green entries. The Abelian quotient has the same pressure and diverges at criticality. For the actual Green series from \((i,1)\) to \((j,(x,y,c))\), sum \(z^m\prod_{k=1}^m p_{s_k}\) over step words with \(\sum s_k\equiv j-i\pmod n\), horizontal sum \((x,y)\) and \(\sum_{k<l}x_k y_l=c\), using horizontal letter coordinates \((x_k,y_k)\). This ordered area constraint follows by induction from (4.7). Dividing two such sums, after left translating each start to group identity, gives the finite-target kernel. Passing to minimal limits erases the area coordinate.

## 5. The maximal Abelian cover and its two harmonic cones

For a connected regular Abelian cover the base can be strong even if no vertex of the lift returns to itself. We distinguish functions on the entire lift from functions on the states reachable from one root. The former see invertible translations, the latter see only feasible continuations.

### 5.1. A moment argument on the entire cover

**Theorem 5.1.** Let the underlying undirected lift be connected, its deck group Abelian, the base strong and \(P\) of full support. For each finite \(z>0\) all global nonnegative solutions are exactly
\[
 h(i,g)=\int_{S_z} e^{\langle\theta,\bar g\rangle}u_\theta(i)\,d\nu(\theta),
 \tag{5.1}
\]
where \(\nu\) is a unique finite positive measure for which all the displayed integrals are finite. There is no compactness assumption on \(S_z\). The extreme rays are its point masses.

**Proof.** We use additive notation for the deck group. A positive integral circulation on every arc exists by summing directed cycles through the arcs. Its support is connected. Large multiples of this circulation and their perturbations by members of an integral cycle basis give finitely many strictly positive integral circulations whose differences generate the integral cycle lattice. For example a spanning tree gives a basis by adding one chord at a time and taking the signed fundamental cycle. The lattice maps onto the deck group since a path in the underlying undirected lift from \((r,0)\) to any translate projects to a signed cycle. Thus the chosen circulations have images \(d_1,\ldots,d_k\) generating the deck group. Each can be traversed by a directed Euler tour starting at *any* vertex. Following unused arcs until closure and splicing further closed tours at visited vertices proves this by balance and connectedness.

Write \(T_d h(i,g)=h(i,g+d)\). For each tour choose \(c_l>0\) equal to \(z\) to the tour length times its transition probability product. Then \(U_l=c_l T_{d_l}\) and \(I-U_l\) both preserve the cone of nonnegative harmonic functions by the path bound. All these operators commute. At each state \(x\) there is a unique positive measure \(m_x\) on the unit cube with moments
\[
 \int t^a\,dm_x(t)=(U_1^{a_1}\cdots U_k^{a_k}h)(x),\qquad a\in\mathbb N^k.
 \tag{5.2}
\]
Indeed put mass \(\big(\prod_l\binom{N}{j_l}U_l^{j_l}(I-U_l)^{N-j_l}h\big)(x)\) at \(j/N\) for \(0\le j_l\le N\), interpreting the product as operators applied to \(h\). The masses are nonnegative with sum \(h(x)\). Their moments in \(\prod_l(j_l)_{a_l}/(N)_{a_l}\), using falling factorials for \(N\ge\max a_l\), are the right side of (5.2) by the binomial identity. These test functions approach ordinary monomials uniformly. Weak compactness on the cube gives existence, and polynomial approximation gives uniqueness.

By the moments,
\[
 m_{x+d_l}=(t_l/c_l)m_x,\qquad m_x=z\sum_y\widetilde P_{xy}m_y .
 \tag{5.3}
\]
The first identity applied also at \(x-d_l\) rules out mass on \(t_l=0\). Thus the reverse translations use reciprocal factors. Every integral relation among the generators forces the corresponding product of factors to be one almost everywhere. Outside a common null set the factors form a positive character of the deck group, hence are \(e^{\langle\theta,\bar d_l\rangle}\) for a unique \(\theta\). This is a measurable change of coordinates by taking logarithms and solving a finite linear system. In particular \(t\) is determined by \(\theta\).

The second identity of (5.3), iterated on base paths and using equivalence of translated measures, makes all state measures mutually absolutely continuous unless they all vanish. Take densities of \(m_{(i,0)}\) relative to \(m_{(r,0)}\). They give a positive finite vector \(u\) with \(u(r)=1\) almost everywhere, satisfying \(u=zL_\theta u\). This forces \(\theta\in S_z\) and \(u=u_\theta\). Taking total masses gives (5.1). Conversely each character solves the equation, and for any such character the tour bound puts its \(t_l=c_l e^{\langle\theta,\bar d_l\rangle}\) in the unit cube. Consequently any representing measure gives the same moments (5.2) at the root, proving uniqueness. Splitting a measure on two disjoint sets of positive mass proves the assertion on extreme rays. \(\square\)

### 5.2. Rooted kernels and all minimal limits

Let \(\partial e_{ij}=e_j-e_i\) denote signed incidence. In the maximal Abelian cover the states are
\[
 (i,c),\qquad c\in\mathbb Z^E,\quad \partial c=e_i-e_r,
 \qquad (i,c)\longrightarrow(j,c+e_{ij}).
 \tag{5.4}
\]
Here \(e_{ij}\) is the coordinate vector of an arc. The deck lattice is \(\ker\partial\) of rank \(|E|-|V|+1\). A spanning tree identifies (5.4) with vertex and deck coordinates. The height \(|c|=\sum_e c_e\) increases by one even away from the root. Thus \(\rho=0\) and \(R=\infty\). There is no finite critical Martin kernel. A single root denominator only covers the forward states. For \(d\in\mathbb Z^E\) let \(N_{ij}(d)\) count directed trails from \(i\) to \(j\) with the prescribed multiplicities, copies of each arc indistinguishable. The count is zero for negative entries or incorrect balance, and the empty trail contributes one for \(i=j\). For nonzero admissible counts put \(d_v=\sum_w d_{vw}\). On the vertices used by the edges together with \(i,j\), let \(t_j(d)\) count in-arborescences toward \(j\), with each tree weighted by the product of its arc multiplicities. Then
\[
 N_{ij}(d)=t_j(d)\frac{\prod_v(d_v-1+\mathbf1_{v=j})!}{\prod_e d_e!}.
 \tag{5.5}
\]
If no tree exists set the expression to zero. To prove this, first distinguish every copy. The last exits at all vertices except the endpoint must lead to the endpoint without a cycle, since their exit times increase until it is reached. Conversely reserve these exits along a tree and order the remaining outgoing copies arbitrarily. Reading the lists until stuck stops at \(j\) by balance. Any remaining arcs form a balanced system, so a vertex with unused exits would lead along reserved edges to an unused exit at \(j\), impossible. Divide the resulting count by the permutations of the copies.

With \(P^d_{\rm prod}=\prod_e P_e^{d_e}\), for \(x=(i,c)\), \(y=(j,d)\) and reachable \(y\), this gives
\[
 G(x,y\mid z)=N_{ij}(d-c)z^{|d|-|c|}P^{d-c}_{\rm prod},\qquad
 K_z(x,y)=\frac{N_{ij}(d-c)}{N_{rj}(d)z^{|c|}P^c_{\rm prod}} .
 \tag{5.6}
\]
All paths between the two states have the same length and product. The rooted compactification is the pointwise closure of these explicit columns on reachable \(x\), with escaping targets satisfying \(|d|\to\infty\).

**Theorem 5.2.** For every finite \(z>0\) the rooted minimal Martin boundary has the following complete parametrization.

* Choose a nonempty set \(S\) bearing an irreducible stochastic matrix \(Q\) supported on the arcs of \(D[S]\). Zero entries on allowed arcs are permitted.
* Choose a finite feasible count vector \(b_0\) of a path from \(r\) into \(S\) meeting \(S\) only at its endpoint \(s\). If \(r\in S\) this is the empty path.
* Draw uniformly one of the \(N_{rs}(b_0)\) prefixes with these counts, then run \(Q\) from \(s\). Denote this path law by \(\mathcal L\).

For any path \(\gamma\) from the root with last state \((i,c)\), the boundary kernel is
\[
 K_z((i,c),\mathcal L)=\frac{\mathcal L[\gamma]}{z^{|c|}P^c_{\rm prod}} .
 \tag{5.7}
\]
All normalized rooted harmonic functions are unique probability mixtures of these kernels. The global extreme rays of Theorem 5.1 restrict exactly to the part with \(S=V\) and full-support \(Q\). In particular, at one the original path law is extreme, so bounded rooted harmonic functions are constant.

**Proof.** This is the finite-state partial exchangeability mechanism of [Diaconis and Freedman, *de Finetti's Theorem for Markov Chains*](https://doi.org/10.1214/aop/1176994828), in edge-count coordinates. We prove the needed form. The assignment \(\Pr[\gamma]=z^{|c|}P^c_{\rm prod}h(i,c)\) is an affine bijection of normalized nonnegative solutions with path laws giving equal probabilities to prefixes with equal counts. Indeed the harmonic equation is precisely consistency on summing one-step extensions. Such a law is invariant under a swap of two equal-count prefixes keeping the infinite continuation fixed, by applying the same rule on longer cylinders.

Let \(S\) be the set of vertices visited infinitely often, nonempty by finiteness. Almost surely no vertex in \(S\) ever sends the walk outside \(S\). To see this, condition on a specified \(S\) of positive probability and consider the successive complete excursions from any \(i\in S\) after its first visit. Finite permutations preserve their law by prefix swaps, partitioning by the finite words involved. Only finitely many excursions can visit the complement of \(S\). Their empirical fraction tends to zero, so bounded convergence and equal probabilities give zero probability for any particular excursion to do so. Thus there is a finite initial part with counts \(b_0\) as stated. Conditional on these counts and \(S\), prefix swaps give a uniform initial path independent of the subsequent law, which again has equal probabilities for equal counts and visits every member of \(S\) infinitely often.

In that subsequent law condition on the counts of its first \(n\) steps. The finite trail is uniform. By the proof of (5.5), after distinguishing copies uniformly and conditioning further on the last-exit tree, all nonreserved lists are independently uniform. For a fixed prefix length \(l\), when every outgoing count exceeds \(l+1\), the first \(l\) draws in each list can be coupled to draws with replacement from its whole row except on a collision or a draw of the reserved copy. The error is at most \(|S|(l^2+l)/\min_v d_v\) by the union bound. This tends to zero almost surely. Take a weak subsequential limit of the laws of the empirical row matrices \((d_{ij}/d_i)\), filling unused rows arbitrarily on allowed arcs. Every fixed cylinder therefore has the probability of a mixture of Markov laws with this mixing measure. Almost every component visits every state infinitely often, since this holds with probability one for the mixture. Such components are irreducible, because returning infinitely often to all states requires directed paths between each ordered pair. The mixing measure is unique. In each component independent lists of successive draws from each row generate its Markov law, and the strong law on those lists recovers \(Q\) from the empirical rows.

Conversely the specified laws have equal probabilities for equal counts. Before entry to \(S\) this follows by counting completions with the remaining prescribed multiplicities. After entry the counts separate into the transient prefix and the product of the \(Q\) entries, as there are no exits from \(S\). The random data \((S,b_0,Q)\) are recovered almost surely, so precisely the single-parameter laws are extreme. They are Martin limits directly. For one such law take counts along a typical path after entry. Its uniform finite bridges have the same uniform initial part, and the preceding coupling gives convergence of all fixed prefix probabilities to the Markov law. By (5.6) this is convergence to (5.7). Conversely any minimal limit yields an extreme law by the affine bijection. The parametrization by full-support rows follows from (4.3) and §5.3 below. At one a bounded nonnegative harmonic function is dominated by a multiple of the constant solution, whose path law has full support and is irreducible, proving the last assertion after shifting signed functions. \(\square\)

### 5.3. Exact Legendre geometry

Represent a real character parameter on the maximal cover by edge weights \(f\in\mathbb R^E\) modulo gradients \(u_j-u_i\). Pairing against cycles identifies this quotient with the real dual of the deck lattice by the spanning-tree basis. Write \(F(f)=\log r_{\rm PF}((P_{ij}e^{f_{ij}}))\). Adding a gradient is a diagonal similarity. Define the compact polytope \(\mathcal C\) of nonnegative balanced arc flows \(m\) of total mass one, with \(m_i=\sum_jm_{ij}\). Then
\[
 F(f)=\max_{m\in\mathcal C}\{\langle f,m\rangle-I_P(m)\},\qquad
 F^*(m)=I_P(m)=\sum_{ij}m_{ij}\log\frac{m_{ij}}{m_iP_{ij}}
 \quad(m\in\mathcal C),
 \tag{5.8}
\]
with zero terms omitted and \(F^*=+\infty\) off \(\mathcal C\) in the dual space. Indeed subtracting the optimized expression from \(F(f)\) gives the sum of row relative entropies against the tilted rows (4.3), weighted by \(m_i\). It is nonnegative by \(\log t\le t-1\), and zero exactly at the stationary flow of those rows by irreducibility. Conversely for strictly positive \(m\) take \(f_{ij}=\log(m_{ij}/(m_iP_{ij}))\). The pressure is zero and equality holds. For a flow with zeros use the same test with \(m\) replaced inside the logarithm by its mixture with a positive stationary flow and let the added mass tend to zero. Separation from the compact convex polytope and scaling the separating functional gives infinity outside, using \(I_P\ge0\).

In particular the sublevel \(\Lambda_D(z)\) is the intersection of the half-spaces \(\langle f,m\rangle\le I_P(m)-\log z\). Its recession cone consists exactly of classes with nonpositive sum on every directed cycle. Indeed every balanced flow decomposes by successively subtracting the least edge mass on a positive directed cycle until the support empties. Write \(\mathbf e\) for the all-one edge field. Then
\[
 F(f+t\mathbf e)=F(f)+t,\qquad
 S_z=\left\{\left[\log\frac{Q_{ij}}{zP_{ij}}\right] :
       Q\text{ has full support and row sums one}\right\}.
 \tag{5.9}
\]
The second formula is a bijection from a product of open row simplices, with analytic inverse (4.3). Its verification follows by taking the indicated representative, for which the Perron vector is constant, and absorbing any Perron correction into a gradient. Formula (4.4) shows that the only null direction of the Hessian on the quotient is \([\mathbf e]\). Thus on any linear complement the pressure is strictly convex, and the level is the graph \(t=-\log z-F(f)\) above that complement, with the sublevel below it. The gradient identifies the quotient by both gradients and constants with the relative interior of \(\mathcal C\). Its inverse is the logarithmic row formula in (5.8). For an Abelian quotient, pull the pressure back to the corresponding subspace. Its conjugate is the minimum of \(I_P\) at the specified projected flow, with empty minimum infinite. In fact this minimum is lower semicontinuous by compactness and convex by the log-sum inequality applied to each row, so separation of its epigraph and (5.8) give the assertion.

### 5.4. Intervals and substitution

For \(I(qd+1,d)\) the deck rank is \(n(d-1)+1\), the level has dimension \(n(d-1)\) and (5.9) uses \(n\) open simplices of dimension \(d-1\). The full half-space description (5.8) uses exactly
\[
 m_{is}\ge0,\quad \sum_{i,s}m_{is}=1,\quad
 \sum_s m_{is}=\sum_s m_{i-s,s},\qquad
 i\in\mathbb Z/n,\quad 1\le s\le d,
 \tag{5.10}
\]
where \(s\) indexes a step. With homogeneous probabilities \(p_s\), the homogeneous slice has \(F(f)=\log\sum_s p_se^{f_s}\) by constant row sums. For the ordinary integer lift with displacement \(s\), the finite Green function from \(x\) to \(y\) is
\[
 [X^{y-x}]\frac{1}{1-z\sum_s p_s X^s},
 \tag{5.11}
\]
zero for negative displacement, by word expansion. Its unique positive root parameter \(a\) solves \(z\sum_s p_s a^s=1\). The pole argument of §2 gives the precise constant. Thus for \(k\to\infty\) the coefficient is asymptotic to \(a^{-k}/(z\sum_s s p_s a^s)\), and the sole rooted Martin limit from zero is \(a^x\). This quotient is much smaller than (5.4).

For a strong substitution \(B[H_i]\) with at least two cells, let \(n_i=|H_i|\), \(e_i=|E(H_i)|\), and take an arbitrary positive kernel on its arcs. The rank and pressure are given by
\[
 b=1+\sum_i(e_i-n_i)+\sum_{i\to j\ \mathrm{in}\ B}n_i n_j,
 \qquad L_f=U+W,
 \tag{5.12}
\]
where \(U\) consists of the tilted internal blocks and \(W\) the tilted cross blocks. In these coordinates the complete test is
\[
 [f]\in\Lambda_D(z)
 \quad\Longleftrightarrow\quad
 z r_{\rm PF}(U)<1,\qquad
 r_{\rm PF}\big((I-zU)^{-1}zW\big)\le1 .
 \tag{5.13}
\]
Equality in the second condition gives exactly the harmonic surface, with the same right vector for eigenvalue one of the transfer matrix and of \(zL_f\). Indeed a positive Perron vector of \(zL_f\) witnesses a strict row inequality against \(zU\) everywhere because each vertex can leave its cell. When \(z r_{\rm PF}(U)<1\), multiplication of \((I-zL_f)u=(1-z\lambda)u\) by \((I-zU)^{-1}\) shows that the transfer matrix sends \(u\) strictly below, exactly to, or strictly above itself according to the sign of \(1-z\lambda\). Bounding by coordinate ratios proves (5.13). The rank follows by counting all cross arcs. Each vertex in cell \(i\) contributes an open simplex of dimension \(d^+_{H_i}(x)+\sum_{i\to j}n_j-1\) in (5.9). In (5.8) the flows satisfy internal divergence plus outgoing cross mass minus incoming cross mass zero at each vertex. This keeps the independent cross-edge parameters of the maximal cover, including those invisible to a single voltage for a whole join.

## 6. Hyperbolic decks and the critical boundary of virtually free lifts

Here the **lift** is irreducible. A finite-state regular lift projects to the Cayley graph \(T\) of its deck group with steps of length at most \(J\ge1\). Vertices over sites at distance \(k\) can be joined in either direction by paths of length at most \(C(k+1)\), with every transition at least \(\epsilon>0\). Choose paths for the finitely many types of moves within one fiber and to a neighboring fiber, then translate and concatenate. Write \(d\) for projected distance and use the same notation for a projected point and a chosen lift when taking distances.

The geometry is classical. See [Picardello and Woess on trees](https://doi.org/10.1090/S0002-9947-1987-0887505-2), [Gouëzel on the symmetric critical case](https://arxiv.org/abs/1209.3217) and [Bispo and Stadlbauer on group extensions](https://arxiv.org/abs/2005.03723). We give the bridge argument to specify exactly which estimates work for a directed periodic kernel. The letter \(T\) in this section denotes the geometric graph. We write \(\widetilde P\) for the transition operator.

**Theorem 6.1.** Suppose geodesic triangles of \(T\) are \(\delta\)-thin, with \(\delta\ge1\). For \(0<z<R\) the entire Martin boundary is the geometric boundary of \(T\), and every point is minimal. For a ray \(\xi\) from the projection of \(o\), choose arbitrary lifts \(y_k\) of its successive vertices. With \(G_z=G_{\widetilde P}(\cdot,\cdot\mid z)\) the kernel and oriented additive cocycle are
\[
 K_z(x,\xi)=\lim_k\frac{G_z(x,y_k)}{G_z(o,y_k)},\qquad
 b_z(x,x',\xi)=\log\frac{K_z(x',\xi)}{K_z(x,\xi)}.                 \tag{6.1}
\]
Every positive solution is a unique integral of these kernels against a finite positive measure. At \(z=1<R\) the representing probability for \(1\) is the hitting law on the geometric boundary, which realizes the Poisson boundary. For every non-elementary virtually free deck the assertions on the Martin boundary and positive solutions also hold at \(R\), with finite Green function. In this case one can take \(T\) to be the tree of a finite-index free subgroup.

The cocycle adds under concatenation of ordered pairs and is invariant under simultaneous deck translation of its three arguments by translating Green paths and cancelling the normalization. In the virtually free statement we pass to a free subgroup of finite index and rank at least two, changing only the finite state set. The regular tree of degree \(m\ge3\) has at least \((m-2)|U|\) edges leaving any nonempty finite vertex set \(U\), by counting internal forest edges. Thus §3 applies to give \(1<R\) and finite \(G_R\).

For example, a free product of at least two nontrivial finite groups has such a subgroup except for two factors of order two. Join each group element to the cosets of its factors containing it. The resulting bipartite graph is a tree by reduced words. The kernel of the homomorphism to the direct product acts freely on it, since a coset stabilizer is conjugate to a factor. The quotient is finite and the group is free on the edges outside a spanning tree of the quotient, by lifting the corresponding loops. All degrees are at least two and some exceed two in the indicated cases, giving rank greater than one.

### Proof by bridges

A \(z\)-bridge from \(x\) to \(y\) gives every finite path between them probability equal to its transition product times \(z^{\mathrm{length}}/G_z(x,y)\). The path may hit \(y\) before its final time. For \(c\) on a projected geodesic \([x,y]\) and \(B(c,L)\) including all fibers over the ball, we need
\[
 \Pr_{x,y}^{z}\{\text{avoid }B(c,L)\}\le E(L),\qquad
 \lim_{L\to\infty}e^{aL}E(L)=0\quad(a>0).                          \tag{6.2}
\]
On a tree this holds with \(E(L)=0\) for \(L\ge J\) whenever the Green function is finite, since the interpolated walk crosses \(c\).

We prove (6.2) in general when \(z<R\). On a path of \(n\ge1\) jumps of size at most \(J\), any ordered list of points on the geodesic between its endpoints can be matched in order, allowing repetitions, to path vertices within \(4\delta\lceil\log_2 n\rceil+J\). Indeed bisect the path in number of jumps. In the triangle formed by the two half-path chords and the original geodesic let their lengths be \(a,b,d_0\), respectively. A point at distance \(s\) from the first endpoint on the original side lying within \(\delta\) of the second chord satisfies \(2s\ge d_0+a-b-2\delta\) by the triangle inequality. Thus up to parameter \((d_0+a-b)/2\) one can match by equal distance from the first endpoint on the first chord with error at most \(4\delta\), moving back at most \(\delta\) first if needed and using thinness and continuity. The other half matches from the opposite endpoint. Iteration proves the assertion.

Take large integral \(l\) and scales \(r=2^k l\), \(k\ge0\). On each side of \(c\) mark the point of \([x,y]\) at distance \(r\), or the corresponding endpoint if closer. At this scale require an ordered pair of path visits within \(r/16\) of the two marks, prescribing the initial or terminal time on any side of length at most \(r\). This holds at sufficiently large scales. A path missing \(B(c,2l)\) fails at scale \(l\). Hence at some \(r\) it succeeds at \(2r\) and fails at \(r\). Let \(u,v\) be its two visits at \(2r\). Attach geodesic connectors from the outer marks to those visits, each of length at most \(r/8\). Ordered matching between the outer marks shows that the part from \(u\) to \(v\) has at least \(\exp(c_0r)\) steps for some fixed \(c_0>0\) and large \(r\). Indeed for fewer steps the matching error, including the connectors subdivided into unit steps, is below \(r/16\). Each nonempty connector is at distance at least \(7r/8\) from either inner mark. An inner mark prescribed at an endpoint uses the actual endpoint. This would give success at \(r\).

There are at most \(\exp(C_1r)\) pairs \(u,v\), at distance \(O(r)\) from each other. Fix \(z<z'<R\). The fraction of the Green series between these two sites contributed by lengths at least \(N\) is at most
\[
 (z/z')^N G_{z'}(u,v)/G_z(u,v)\le (z/z')^N\exp(C_2r).               \tag{6.3}
\]
A prescribed directed path bounds the denominator below. A prescribed continuation back to \(u\) bounds the numerator's Green factor by an exponential times a diagonal entry, uniformly bounded by the finite number of types. Marking both visits overcounts the event by summing all decompositions. Its probability for this pair is bounded by (6.3) times
\[
 \frac{G_z(x,u)G_z(u,v)G_z(v,y)}{G_z(x,y)}
 \le G_z(u,u)G_z(v,v). \tag{6.3a}
\]
For the inequality concatenate first hits of \(u\), then \(v\), with an unrestricted path to \(y\). Summing over pairs and dyadic scales proves (6.2).

**From visits to ratios.** Changing a Green argument by distance \(k\) multiplies its value by factors in \([e^{-C_3(k+1)},e^{C_3(k+1)}]\), by adjoining paths in both directions. The same holds for positive harmonic functions in their spatial variable. Summing the weights of paths marked at a visit to a fixed ball, then comparing with a chosen lift \(v\) of its center, gives
\[
 G_z(x,y)\asymp G_z(x,v)G_z(v,y)                                  \tag{6.4}
\]
whenever \(v\) is a bounded distance from \([x,y]\). Use (6.2) with a fixed radius giving at least half the bridge mass. The reverse bound follows from first hitting \(v\). Constants may depend on that bounded distance and \(z\).

Geometric boundary points are unit geodesic rays from the root modulo bounded synchronous distance. Equivalent rays are within \(2\delta\) at every time. Indeed compare the segments to distant endpoints joined by a bounded chord and apply thinness at each fixed time, then match distances from the root. By local finiteness each escaping sequence has a subsequence whose root geodesics stabilize on successive finite segments. Rays obtained from different geodesics to the same targets are equivalent by thinness. The ray space is compact by the same diagonal argument, and equivalence is closed by the \(2\delta\) bound. Use the quotient topology. In particular points a fixed distance from a ray at times tending to infinity have only its class as limit.

Fix \(x\) and set \(r(y)=G_z(x,y)/G_z(o,y)\), a bounded function by path comparison. Let \(m_0,M_0\) be the smallest and largest subsequential limits along targets going to the same boundary point \(\xi\). These extrema are attained by diagonal extraction, since the possible limiting rays in the class form a compact set. From two sequences realizing the extremes choose a common sequence of centers \(c_i\) on \(\xi\), going to infinity sufficiently slowly that both root geodesics pass within \(2\delta\) of \(c_i\). For fixed \(L\) every value of \(r\) in a ball of radius \(O(L+1)\) about \(c_i\) belongs to \([m_0-o(1),M_0+o(1)]\).

Read an \(o\)-to-\(y\) bridge backwards. At \(w\) it steps to \(u\) with weight \(z\widetilde P(u,w)G_z(o,u)/G_z(o,w)\), with the residual stopping probability at \(o\). This follows by summing over the unobserved initial part of the path. The ratio \(r\) is harmonic for this rule away from \(o,x\). Stop on entering \(B(c_i,L+2\delta)\) or reaching \(o,x\). The probability of reaching \(o,x\) first is at most \(C_x E(L-O_x(1))\), taking \(E\) decreasing. Indeed sum all decompositions at \(w\in\{o,x\}\) with an avoiding suffix. The factor \(G_z(o,w)G_z(w,y)/G_z(o,y)\) costs at most \(G_z(w,w)\) by first entrance, and the suffix geodesic from \(w\) passes near \(c_i\) by thinness. Thus bounded optional averaging, obtained by first stopping after at most \(n\) steps and letting \(n\) increase, expresses \(r(y)\) up to this bounded error by its entrance values.

From every such entrance there is a prescribed reverse path to the same chosen lift \(v_i\) of \(c_i\) with probability at least \(\alpha_L=\exp(-C_4(L+1))\), using path comparison and the telescoping Green factors. Its length is \(O(L+1)\). Average \(r\) for this many steps, with the length chosen separately at each entrance. All outcomes stay in the enlarged ball. Each entrance average therefore contains a common summand \(\alpha_L r(v_i)\) and the remaining mass uses values between the two local extremes. Taking \(i\) to infinity gives
\[
 M_0-m_0\le (1-\alpha_L)(M_0-m_0)+O_x(E(L-O_x(1))). \tag{6.4a}
\]
By (6.2) the extremes coincide. This proves (6.1) and continuity by the same diagonal argument. Finite range gives harmonicity of the limit.

**Separation and minimality.** For inequivalent rays \(\xi,\eta\), geodesics joining points on the two rays pass within bounded distance of \(o\). Otherwise thinness would place every fixed initial segment of one ray within \(2\delta\) synchronously of the other. For \(v\) tending out along \(\xi\), (6.4) now gives \(K_z(v,\xi)\gtrsim 1/G_z(o,v)\) and \(K_z(v,\eta)\lesssim G_z(v,o)\). But
\[
 G_z(o,v)G_z(v,o)\le G_z(v,v)
      \sum_{n\ge d(o,v)/J}z^n\widetilde P^n(o,o)\longrightarrow0,    \tag{6.5}
\]
by first hitting \(v\). This separates all rays. Compactness and the subsequence argument identify the two compactifications at infinity.

Write \(k=K_z(\cdot,\xi)\). Under the stochastic transform \(z\widetilde P(u,v)k(v)/k(u)\), from any fixed start the probability of hitting a ball of radius \(L+O(\delta)\) about a sufficiently distant point on \(\xi\) is at least \(1-E(L)\). For a finite target farther along the ray decompose its bridge at first entrance. There are finitely many entrance sites and their first-hit series are finite, so passing to the limit proves the assertion, using thinness to allow for the starting point. If \(0\le f\le k\) is harmonic at \(z\), then \(f/k\) is bounded harmonic for the transform. From any two starts use the same distant ball and take \(L\) fixed with \(E(L)<1/2\). After entrance, prescribed paths to its center put mass at least \(\alpha>0\) on one common value, uniformly by harmonic path comparison. Truncate the entrance time, average, and let the truncation grow. The difference of the starting values is at most \((1-\alpha/2)\) times the global oscillation. Taking the supremum proves constancy and hence minimality.

**Representing measures.** When \(z<R\), the \(k\)-transform tends almost surely to \(\xi\). Indeed, for each fixed \(B\), the sites \(u\) whose geodesics to arbitrarily far points on \(\xi\) pass within \(B\) of \(o\) have \(k(u)\le C_B G_z(u,o)\) by (6.4). The expected total number of visits to these sites starting at \(o\) is finite since
\[
 \sum_u G_z(o,u)G_z(u,o)=\sum_{n\ge0}(n+1)z^n\widetilde P^n(o,o)<\infty. \tag{6.5a}
\]
The transform is transient by its finite diagonal Green function. Any subsequence escaping toward a different ray would lie, after extraction, in one of the indicated sets for a fixed integer \(B\), by the same thin-triangle separation argument. On the tree at \(R\) use instead transience and bounded jumps, which imply convergence to an end since each fixed finite ball is eventually avoided. The transform hits the \(J\)-balls along \(\xi\) beyond the starting branch almost surely, by the exact tree barrier. Its end must be \(\xi\).

By the general Martin representation, a normalized positive solution \(h\) is an integral of the kernels. The path law of its transform from \(o\) is the corresponding mixture of the \(k\)-transforms, by telescoping on every cylinder. Hence the representing measure is uniquely recovered as the limit distribution. At \(z=1\), write \(\nu\) for this distribution for \(h=1\). The same mixture starting at \(x\) has density \(K_1(x,\xi)\) against \(\nu\). Every \(0\le h\le1\) harmonic at \(1\) has representing measure dominated by \(\nu\), by adding the representation of \(1-h\). It is therefore the expectation of a bounded boundary function, and conversely all such expectations are harmonic by the Markov property. Shifting and scaling gives the assertion for all bounded real functions. \(\square\)

The ratio and minimality proof also works at a finite Green endpoint on a general hyperbolic deck if (6.2) holds there. Without (6.2) the critical minimal functions are still given by (3.7)–(3.9). The use of \(z'>z\) in (6.3) prevents inferring that endpoint estimate from thin triangles alone by this proof.

### A finite calculation for non-elementary virtually free lifts

The tree in Theorem 6.1 also gives a radius formula without either an exhaustion or a symmetry assumption. Express each voltage in the free subgroup coordinates, with the coset index included in the finite state. Subdivide a reduced voltage word into unit moves using new private intermediate states for that transition. Give its first move weight \(zP_{ij}\) and all remaining moves weight one. An empty word gives one stationary move in the projected tree, with weight \(zP_{ij}\). This is a weighted calculation on an auxiliary graph. The Green sums at original sites are unchanged by the unique subdivision of each path, and finiteness there implies finiteness at every intermediate site by adjoining fixed paths. Let \(B_a=B_a(z)\) be the resulting finite matrix of weights for letter \(a\), and \(B_0\) that for stationary moves. For any tuple of nonnegative square matrices of this size define
\[
 \mathcal T_a(X)=B_a+B_0X_a+\sum_{b\ne a} B_b X_{\bar b} X_a,
 \qquad C(X)=B_0+\sum_b B_bX_{\bar b},                               \tag{6.6}
\]
where sums run over letters, \(\bar b=b^{-1}\). Then
\[
 R=\max\{z>0:\ \exists X\ge0,\ w>0,\quad
             \mathcal T(X)\le X,\quad C(X)w<w\}.                    \tag{6.7}
\]
At any admissible \(z\) let \(F=\lim_{n\to\infty}\mathcal T^n(0)\). For a reduced word \(g^{-1}h=a_1\cdots a_k\) the full Green block is
\[
 G_z(g,h)=F_{a_1}\cdots F_{a_k}(I-C(F))^{-1}.                         \tag{6.8}
\]
Taking original entries recovers the desired kernel. Ratios along ray prefixes compute (6.1) by finite matrix products and a limit.

Indeed \(F_a\) enumerates first hits of the neighboring fiber in direction \(a\). A first step in a different direction \(b\) must be followed by a first passage back to the starting fiber before reaching the target. A stationary move leaves just the original task. This is (6.6), and iteration from zero enumerates exactly the paths whose recursive decompositions have bounded depth. Every finite path enters after finitely many iterations. The sum of first positive returns to the starting fiber is \(C(F)\). Passage through the successive fibers on the unique geodesic followed by any number of returns proves (6.8) with the inverse interpreted first as a geometric series. A supersolution bounds the iterates, and the strict vector inequality bounds the return series by geometric decay in the norm \(\max_i |v_i|/w_i\). Conversely if the Green series is finite, first hits are finite and the finite vector \(w=\sum_{j\ge0} C(F)^j\mathbf1\) satisfies the strict inequality. Critical finiteness in Theorem 6.1 gives the maximum in (6.7).

## 7. A directed realization of anisotropic walks on regular trees

Take \(r,s\ge0\), \(m=2r+s\ge3\), and let \(S\) consist of mutually inverse letters for \(r\) free generators and \(s\) self-inverse letters. Write \(\bar a=a^{-1}\). The group \(F_r*(C_2)^{*s}\) has the \(m\)-regular tree as Cayley graph by reduction of words. Prescribe any probabilities \(p_a>0\) on \(S\). In the finite base take one hub and \(m\) otherwise disjoint directed cycles through it, of common length \(L=q+1\). At each hub departure choose the petal \(a\) with probability \(p_a\), then move deterministically. Give only the last arc of each petal the possibly nonidentity voltage \(a\). The graph is simple, strong and \(\mathrm{QFree}(q)\) since every positive closed walk contains a full turn, up to cyclic shift. The lift is strong since every inverse letter is available. Denote its hubs by \(g\) and intermediate sites by \((g,a,i)\) for \(1\le i<L\).

### Theorem 7.1. Radius, Green function and Busemann cocycle

Define
\[
 D_a(u)=\sqrt{u^2+4p_a p_{\bar a}},\quad
 \Psi(u)=u+\tfrac12\sum_a(D_a(u)-u),\quad
 f_a(u)=\frac{2p_a}{u+D_a(u)}.                                     \tag{7.1}
\]
Then
\[
 \rho^L=\min_{u\ge0}\Psi(u),\qquad
 t=z^L,\qquad u=\max\{v\ge0:\Psi(v)=1/t\}\quad(0<z\le R).
                                                                        \tag{7.2}
\]
For a reduced word \(g^{-1}h=a_1\cdots a_j\) let \(F(g,h)=\prod_i f_{a_i}(u)\). With empty product one,
\[
\begin{aligned}
 G_z(g,h)&=\frac{F(g,h)}{tu},\\
 G_z((g,a,i),h)&=z^{L-i}G_z(ga,h),\\
 G_z(x,(h,a,j))&=\sum_{i=1}^{j}\mathbf1_{\{x=(h,a,i)\}}z^{j-i}
                         +z^j p_a G_z(x,h).
\end{aligned}                                                        \tag{7.3}
\]
Take \(o=e\) at the identity hub. For the longest common prefix \(c\) of \(g\) and the infinite reduced word \(\xi\),
\[
 K_z(g,\xi)=\frac{F(g,c)}{F(e,c)},\qquad
 K_z((g,a,i),\xi)=z^{L-i}K_z(ga,\xi).                               \tag{7.4}
\]
Across a hub edge \(g\) to \(ga\), the increment in (6.1) is \(-\log f_a\) toward the end, and \(\log f_{\bar a}\) otherwise. These are increments of an oriented Green potential even when an individual \(f_a\) exceeds one.

**Proof.** Observe the walk at hub times. It has independent right increments with law \(p\), and a step now contributes the factor \(t\). When its Green series is finite let \(f_a\) be the generating function of first hitting \(a\) from \(e\), and let \(T_0=\sum_b p_b f_{\bar b}\). A first return to \(e\) has series \(tT_0<1\). By the tree separation property,
\[
 f_a=t p_a+t\sum_{b\ne a}p_b f_{\bar b} f_a,\qquad
 u=t^{-1}-T_0>0,\qquad u f_a=p_a(1-f_a f_{\bar a}).                 \tag{7.5}
\]
The two equations for opposite letters give \(f_a/p_a=f_{\bar a}/p_{\bar a}\). Solving the quadratic gives (7.1), including self-inverse letters, and substituting in \(u+T_0=1/t\) gives (7.2).

Conversely any positive root gives a positive solution of (7.5) with \(tT_0<1\). The actual first-hit series are bounded by this solution. Indeed induct on the maximum length allowed for a first hit, splitting after a wrong first step at the first return to the initial site. Both remaining pieces have smaller length. Summing the resulting geometric renewal bound proves finiteness. The actual \(u\) is therefore at least as large as any positive root. Each \(D_a\) is strictly convex, \(\Psi'(0)=1-m/2<0\), and \(\Psi'(\infty)=1\). The unique minimizer is positive, and the minimum is strictly below \(\Psi(0)=\sum_a\sqrt{p_a p_{\bar a}}\le1\). This proves the radius formula and finiteness there.

The diagonal at a hub equals \(1/(1-tT_0)=1/(tu)\). First hits along the unique geodesic multiply, and the deterministic paths to and from hubs give the remaining identities in (7.3), including the initial incomplete petal. Cancelling the common suffix in the Green ratio proves (7.4) and the increment formulas. Theorem 6.1 proves exhaustiveness and minimality, also at the critical parameter. \(\square\)

For \(p_a=1/m\), the answers simplify to
\[
 \rho^L=\frac{2\sqrt{m-1}}{m},\qquad
 f_a\big|_{z=1}=\frac1{m-1},\quad f_a\big|_{z=R}=\frac1{\sqrt{m-1}},
 \qquad G_1(e,e)=\frac{m-1}{m-2},\quad G_R(e,e)=\frac{2(m-1)}{m-2}.    \tag{7.6}
\]
Indeed \(f=t/m+t(m-1)f^2/m\) takes its smaller root, with equality of the roots at criticality. In this case \(\log K_z(g,\xi)=(-\log f)(2|c|-|g|)\) is the tree Busemann function with sign positive toward \(\xi\), multiplied by a factor which halves from \(1\) to \(R\).

### Theorem 7.2. Harmonic measure, exact speed and equality in the volume bound

Here take \(z=1\), abbreviate \(f_a=f_a(u)\), and measure distance in deck letters. For the limiting end let \(A_a\) be the probability of first letter \(a\), and \(Q_{ab}\) the transition matrix of successive letters. Then
\[
 A_a=\frac{f_a(1-f_{\bar a})}{1-f_a f_{\bar a}},\qquad
 Q_{ab}=\frac{\mathbf1_{\{b\ne\bar a\}} A_b}{1-A_{\bar a}},\qquad
 \pi_a=\frac{A_a(1-A_{\bar a})}{W},\quad
 W=\sum_b A_b(1-A_{\bar b}).                                         \tag{7.7}
\]
The end law is Markov with initial vector \(A\), and \(\pi\) is the stationary vector of \(Q\). With \(H\) the Shannon entropy in natural units, speed and Avez entropy per original step are
\[
 \ell=\frac{uW}{L},\qquad
 h=\ell\sum_a\pi_a H(Q_{a\cdot})\le\ell\log(m-1).                     \tag{7.8}
\]
Equality holds exactly for the uniform petal law. Then \(\ell=(m-2)/(mL)\). In the underlying undirected graph distance of the lift the speed is \(L\ell\) and the growth exponent is \(\log(m-1)/L\), so the same equality holds. For related traffic equations on free products see [Mairesse and Mathéus](https://arxiv.org/abs/math/0509211).

**Proof.** Transience implies escape to an end. All first-hit probabilities satisfy \(0<f_a<1\). If one were one then (7.5) at \(t=1\) forces \(f_{\bar b}=1\) for every \(b\ne a\), so at least two equal one. Applying the same implication to both forces every first hit to be certain, contradicting \(T_0<1\). For a nonempty reduced word \(w\) ending in \(a\), its boundary cylinder has probability
\[
 \nu([w])=F(e,w)(1-A_{\bar a}).                                     \tag{7.9}
\]
To end there one must first visit \(w\), then converge in a direction excluding the parent. For one letter this gives \(A_a=f_a(1-A_{\bar a})\), hence (7.7) by solving two linear equations. Quotients of cylinder probabilities give \(Q\). Detailed balance follows from the symmetry of \(A_a A_b\mathbf1_{\{b\ne\bar a\}}\). The chain is irreducible since at most two letters are forbidden as an intermediate letter.

Let \(Y_n\) be the reduced position after \(n\) complete petals. The probability of its last letter being \(a\) tends to \(A_a\). Indeed reversal of a word without inverting the letters commutes with free reduction and preserves the law of an independent word. The first letter converges almost surely to the initial letter of the end. Thus the expected increment in the number of surviving copies of \(a\) tends to
\[
 p_a(1-A_{\bar a})-p_{\bar a}A_a
 =\frac{uA_a(1-f_{\bar a})}{1-f_a f_{\bar a}}
 =uA_a(1-A_{\bar a}).                                                \tag{7.10}
\]
The first term counts appending \(a\), the second cancelling it. Summation and Cesàro averaging give the expected speed.

The same speed holds almost surely. Write \(b_\xi(g)=2|g\wedge\xi|-|g|\) using longest common prefix and let \(f_* =\max_a f_a<1\). Conditional on the past at time \(n\), the probability that \(|Y_n|-b_\xi(Y_n)\ge2k\) is at most \(f_*^k\), since at least \(k\) edges toward the root must be retraced. Thus this difference is sublinear almost surely and bounded in expectation. The increments of \(b_\xi\) are bounded by one in modulus and form a stationary sequence. The increment at time \(i\) is positive precisely when the next step agrees with the first letter of the end of the walk of future increments starting at \(i\). Approximating that end by its position after \(j\) steps has exponentially small error for this decision. Indeed choose \(t>1\) close enough to one that all \(f_a(u(t))<1\) by (7.1)–(7.2). Equation (7.3) gives \(\Pr(Y_j=w)\le C t^{-j}\), so positions within distance \(c j\) have exponentially small total mass for sufficiently small \(c>0\). Beyond that distance changing the first letter requires returning to the origin, of probability at most \(f_*^{cj}\) under the original law. The approximation uses only the next \(j\) steps and is independent of the increment at time \(i+j\). The covariances therefore decay exponentially, giving variance \(O(n)\) for the sum. Chebyshev's inequality and summation over square times give almost sure convergence of the averages there, and bounded increments fill the gaps. Their limiting mean equals the expected speed just calculated.

For any \(w\), \(\Pr(Y_n=w)\le F(e,w)\). Thus \(H(Y_n)\ge\mathbb E[-\log F(e,Y_n)]\). Conversely, conditional on word length \(j\), use the cross entropy with the probability vector of all length-\(j\) cylinders of \(\nu\), taking the empty cylinder to have mass one. Nonnegativity of relative entropy, (7.9), and the at most \(n+1\) possible lengths imply
\[
 0\le H(Y_n)-\mathbb E[-\log F(e,Y_n)]
       \le\log(n+1)+\max_a[-\log(1-A_a)].                            \tag{7.11}
\]
The middle expectation counts letters with costs \(-\log f_a\). Applying (7.10) gives limiting entropy per petal \(uW\sum_a\pi_a(-\log f_a)\). On allowed pairs,
\(\log Q_{ab}=\log f_b+\log(1-A_{\bar b})-\log(1-A_{\bar a})\).
The last two terms cancel under the stationary law, proving (7.8). At any intermediate time the position records the previous hub and the next letter, adding at most \(\log m\) to entropy and a bounded amount to distance. Hub-to-hub distance in the undirected lift is exactly \(L\) times tree distance. The tree sphere of positive radius \(j\) has \(m(m-1)^{j-1}\) sites and the intermediate fibers have bounded multiplicity, proving the growth claim.

Each row of \(Q\) has \(m-1\) positive entries. Equality requires each row to be uniform since all \(\pi_a>0\). Any two letters can occur in the same row, so all \(A_a\) coincide, hence all \(f_a\) and then all \(p_a\) coincide by (7.5). The converse and the uniform speed follow by substitution. \(\square\)

There is an exact inverse as well. A strictly positive probability \(A\) on \(S\) occurs precisely when \(A_a+A_{\bar a}<1\) for every letter. For distinct inverse letters this is automatic, while a self-inverse letter must have mass below one half. Necessity follows from \(f_a<1\). Conversely set
\[
 f_a=\frac{A_a}{1-A_{\bar a}},\qquad
 u=\left(\sum_b\frac{f_b}{1-f_b f_{\bar b}}\right)^{-1},
 \qquad p_a=\frac{u f_a}{1-f_a f_{\bar a}}.                         \tag{7.12}
\]
All \(f_a<1\), and these formulas solve (7.5) at \(t=1\). Since \(\Psi(0)\le1\) and \(\Psi'(0)<0\), strict convexity gives exactly one positive root of \(\Psi(u)=1\). Thus (7.12) is the unique transition law with the given first-cone probabilities. In particular rational hitting probabilities give rational transition probabilities and rational speed, even for unequal inverse directions.

## 8. Escape, information and the channel constant

### 8.1. Entropy with a finite internal state

Let \(X_n\) be the lift, \(i_n\) its base coordinate. Use left-invariant word distance in deck coordinates, the underlying undirected graph distance, or directed shortest-path distance in the order of travel. In the last case use only forward balls. Write \(v\) for the upper exponential volume rate of these balls, maximized over the finitely many starting types. For deck distance include the finite set of types. In this section \(v\) without a subscript always denotes growth. The exit or Poisson–Furstenberg boundary is the path information invariant under deletion of any finite initial segment, with its laws from all starting states. Bounded harmonic functions and bounded invariant variables correspond by taking the limit of the bounded martingale \(f(X_n)\) and, in reverse, taking expectations from each start. Indeed for an invariant variable the conditional expectations given the first \(n\) steps are exactly those expectations at \(X_n\), and converge to the variable. This is the convention of [Kaimanovich and Vershik](https://doi.org/10.1214/aop/1176993497).

**Theorem 8.1.** For a connected regular graph cover over a strong base, including one with nonstrong lift, the following limits exist and are independent of the initial type. The distance limit holds also almost surely.
\[
 h=\lim_n H_x(X_n)/n,\qquad \ell=\lim_n\mathbb E_x d(X_0,X_n)/n,
 \qquad -\log r_2\le h\le v\ell .
 \tag{8.1}
\]
Let \(\nu_x\) be the boundary law from \(x\). Using a common realization for all starting points, one has
\[
 h=\sum_i\pi_i\sum_{y}T((i,1),y)
       D_{\rm KL}(\nu_y\Vert\nu_{(i,1)}).
 \tag{8.2}
\]
In particular \(h=0\) exactly when all bounded harmonic functions are constant. Positive speed alone does not imply positive entropy.

**Proof.** By translation the conditional entropy \(H_i(n)\) of the endpoint starting in type \(i\) is independent of the sheet. The chain rule gives
\[
 H_i(n)=\sum_jP_{ij}H_j(n-1)+I_i(X_1;X_n).
 \tag{8.3}
\]
The information term decreases by data processing. Iterating and using the finite Cesàro limit of \(P^k\) shows that the entropy rate exists and is the \(\pi\)-average of the limiting terms. Indeed replacing terms by their limits has total error \(o(n)\), uniformly in the powers multiplying them. The Cesàro limit follows from stationarity of every cluster row and uniqueness of \(\pi\). For the lower bound each atom is at most \(C\|T^n\|_{2,m}\) by testing two point masses, since \(m\) has finitely many values. Entropy is at least minus the log of the largest atom.

For distance, start the base with \(\pi\) and the sheet at identity. The cost of any segment is a function of its base path by left invariance, is subadditive under concatenation and lies between zero and \(C n\) for length \(n\). Here is a short proof of convergence. The stationary finite irreducible path shift is ergodic and bounded functions of fixed finite windows satisfy the frequency law. The latter follows by returns to a fixed state of the finite window chain, with independent excursions of geometric tail on a block scale. Ergodicity follows by approximating invariant events in probability by finite windows and averaging translates, using the frequency law in \(L^1\). The lower limiting average \(a\) of the costs is at most its shift by the triangle inequality. Equal distributions imply equality almost surely, so \(a\) is constant. Given \(\eta>0\), a start is good if some initial length at most \(K\) costs at most \((a+\eta)\) times its length. The probability of a bad start tends to zero as \(K\) increases. Parse greedily into good segments, single steps at bad starts, and at most \(K\) leftover steps. The upper limit is at most \(a+\eta+C\Pr(\text{bad})\) by the window frequency law. This proves convergence, also in expectation by boundedness, and conditioning on the first type gives the claim. Finally the radius has at most \(Cn+1\) possible integral values. Conditioning on it gives
\(H_i(n)\le\log(Cn+1)+C_\eta+(v+\eta)\mathbb E_i d(X_0,X_n)\)
by the ball count. Let \(\eta\downarrow0\).

To compute the boundary information remove the possibility of a deterministic period by the analytic device \(L=(I+T)/2\). Holds are auxiliary coin tosses and do not alter the graph. The lazy rate is \(h/2\) by conditioning on the binomial number of true steps, which costs at most \(\log(n+1)\) entropy. For the lazy chain the limiting information in (8.3) is that of its first step against the tail sigma field. Indeed, given the state at time \(n\), the later path gives no further information about the first step. Conditional probabilities of its finitely many values converge along these decreasing future fields by reverse martingale convergence, and entropy is bounded and continuous on this finite simplex.

Here the tail coincides with invariant information modulo null sets. For a bounded tail variable write the conditional expectation on the first \(n\) steps as \(f_n(X_n)\), using a future version at time \(n\). One can use a starting distribution positive on every state, so the relation \(f_n=L^k f_{n+k}\) holds everywhere. The binomial norm estimate of §3 gives \(f_n=f_{n+1}\) by comparing with \(L^{k-1}f_{n+k}\). Hence the variable is a martingale limit of a single bounded harmonic function. All such functions are also \(T\)-harmonic, and inserting or removing holds leaves their limits unchanged. This identifies the boundary laws for \(L,T\) simultaneously at every start. One may use a countable generating collection of invariant events modulo null sets, by separability of the path probability algebra with the full-support starting law. Thus ordinary joint laws suffice.

Given the first step to \(y\), the invariant information has law \(\nu_y\). Its mutual information is the average relative entropy against the initial law, by the definition of conditional information. Holds contribute zero, and halving the other probabilities exactly cancels the halving of the rate. This proves (8.2). Zero means equal boundary laws along every outgoing edge from every representative and hence by translation along every edge. Connectedness implies constancy of bounded harmonic functions. The converse follows from the martingale correspondence. The line in (2.6) has positive speed and zero entropy. \(\square\)

On a strong lift the Radon–Nikodym derivatives \(d\nu_x/d\nu_o\) are positive and bounded for each fixed \(x\) by comparison along paths in both directions. In §6 they are the ordinary Martin kernels. Thus (8.2) is an exact expected log cocycle, with the orientation fixed by (6.1). On the maximal Abelian cover the endpoint count is polynomial in time by (5.4), even though its number of histories can be exponential. Its directed distance speed is one, and in the \(\ell^1\) norm of edge counts it is also one. On a general Abelian quotient deck speed in any vector norm is the norm of the stationary mean increment by the frequency law. On strong nilpotent lifts the bounded-function conclusion of §4 gives \(h=0\). Every nonamenable regular lift has positive entropy by (2.3) and (8.1).

**Two limits of the criterion.** Amenability alone does not give Liouville. For example let the sheets be pairs \((f,k)\) with \(k\in\mathbb Z\) and \(f\) a finitely supported binary function on \(\mathbb Z\), with product \((f,k)(f',k')=(f+f'(\cdot-k),k+k')\) modulo two in the first coordinate. Take hub petals as in §7 with labels right, left and flip at the current position of probabilities \(1/2,1/4,1/4\). These moves generate as a semigroup. Sets with position and support in \([-n,n]\) are Følner since only endpoint moves leave. Positive position drift makes the eventual lamp at zero invariant. It is random since either no flip or one flip followed by a right move and no return has positive probability, the probability of ever reaching zero from one being \(1/2\) by the bounded stopped exponential \(2^{-k}\) up to hitting zero. Thus \(h>0\).

For general Schreier covers even the implication from zero entropy to Liouville fails. Use two copies of \(\mathbb Z^3\), six simultaneous translations by signed coordinate vectors and one permutation interchanging the two origins only. Give each permutation one equiprobable length-\(g\) petal. This is a strong cover with polynomial ball growth, so its entropy rate is zero. The projected walk at hubs is lazy simple walk in dimension three, transient by the Fourier integral in (4.5), or directly by integrability of \(|t|^{-2}\) near zero. There is an eventual copy. Starting at either origin, positive probability of no further origin visit after a departure and the possibility of an initial interchange give both outcomes positive probability. This invariant variable gives a nonconstant bounded harmonic function. In particular regularity in the general dichotomy cannot simply be discarded.

### 8.2. Exact comparison with the channel problem

For an arc channel \(P\) allowing zeros write \(h_\mu(P)=\sum_i\mu_i H(P_i)\). To avoid confusion with the Avez rate, form an auxiliary simple graph with vertices a root, input sites \(i\), output sites \(j'\), and a common return path. Take one step to \(i\) with law \(\mu\), one to \(j'\) according to \(P_i\), then \(g-2\) deterministic steps back to the root, using a common suffix of \(g-3\) fresh vertices. Keep only used sites and arcs. Every tour has length \(g\) and all assumptions on the finite graph hold. On the universal forward domain the successive pairs are independent and the one-tour cylinders have hitting masses \(\mu_iP_{ij}\). Write \(h^\uparrow(\mu,P)\) for its rate. On any regular quotient of this graph write \(h^\downarrow(\mu,P)\) for the rate and \(c(\mu,P)\) for the information lost per step about completed tours given the endpoint. Then
\[
 g h^\uparrow(\mu,P)=H(\mu)+h_\mu(P),\quad
 c(\mu,P)=\lim_{k\to\infty}\frac{H((i_l,j_l)_{l=1}^k\mid X_{kg})}{kg}
 = h^\uparrow(\mu,P)-h^\downarrow(\mu,P).
 \tag{8.4}
\]
The first identity counts complete tours with at most one incomplete tour. The second follows by the chain rule since the endpoint is determined by the tour list. In particular the asymptotic rate lost on an Abelian quotient is the entire right side of the first identity divided by \(g\).

For \(D\) sinkless put \(C_{ij}=[i\ne j]\), and let \(P\prec A,\ Q\prec C\) mean stochastic channels on the respective supports. Define
\[
 \begin{aligned}
 \mathcal R(D)&=\inf_{P\prec A}\ 
  \max_{\mu,\ Q\prec C:\,\mu Q=\mu P}
    g\big(h^\uparrow(\mu,Q)-h^\uparrow(\mu,P)\big)\\
 &=\inf_{w>0}\max_i\log\frac{\sum_j w_j-w_i}{w(O_i)} .
 \end{aligned}\tag{8.5}
\]
Consequently weighted CH is exactly \(\mathcal R(D)\ge\log q\). On arbitrary regular quotients the same difference uses \(h^\downarrow+c\) on each side. The marginal constraint means precisely that the hitting distributions on the **output** sites agree after forgetting the initial input site.

**Proof.** By (8.4) the inner maximum is the conditional entropy gain in [Pillar 8, Theorem 11](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). For completeness, for fixed \(P\) form the hypograph of the gain paired with residual \(\mu Q-\mu P\). Use joint tables with row sums \(\mu\), supported off the diagonal. Conditional entropy is continuous and concave there by the perspective formula, so this set is closed convex and downward unbounded. Separating a point above its maximum at residual zero gives a positive coefficient on the gain since residual zero is attainable. Normalizing it to one, then maximizing over rows and the input law, shows that this maximum is the infimum over \(u\in\mathbb R^V\) of
\[
 \max_i\{\log\sum_{j\ne i}e^{u_j}-P_i\cdot u-H(P_i)\}.
 \tag{8.6}
\]
Indeed \(H(b)+b\cdot u\) on a permitted row is maximized by normalizing \(e^u\), with loss the relative entropy from that row law. This also gives the reverse bound for every multiplier. Both remaining operations are infima, so optimize \(P\) first at fixed \(u\). Its simultaneous optimal rows normalize \(w=e^u\) on \(O_i\). This proves (8.5). The threshold follows by multiplying out the positive denominators and extending to zero coordinates by continuity. \(\square\)

This calculation keeps the free input even on a periodic lift. Replacing it by a stationary input for the original channel drops part of the optimization. Observing only an unlabeled end law drops the output marginal constraint. Section 12 quantifies the latter loss.


## 9. A certificate from the descending Martin character

The first test uses a one-dimensional covering and a scalar hitting problem. Its random time looks into the infinite future. The key examples use **uniform** choices of all positive launch marks. Only the jump heights distinguish them.

### 9.1. The step out of the last minimum

Fix a recurrent base site \(a\) and mark its successive first-return excursions. Suppose their integer voltage totals are \(0,-1\), or \(k_x\ge1\) with a recorded vertex \(x\in S\subseteq V\) in the positive case. The mark is read from the excursion, with no dependence on the starting sheet. Denote the negative probability by \(b_->0\) and the positive probabilities by \(b_x>0\), with any remaining probability assigned to zero. Require \(\sum b_x k_x>b_-\). These are data of a fixed walk, such as the exits in §10.3. For \(k\ge1\) let \([k]_t=1+\cdots+t^{k-1}\). Define
\[
 B(t)=\sum_{x\in S}b_x[k_x]_t,\qquad
 r B(r)=b_-,\quad 0<r<1,\qquad
 C_j=\{x\in S:k_x>j\}.
 \tag{9.1}
\]
There is exactly one such root by strict monotonicity and the drift inequality. Successive excursions are independent with identical distribution by the strong Markov property, which here follows by factoring finite paths at their first return. In particular their sums give a skip-free descending walk \(Z_l\), started at zero.

**Theorem 9.1.** The following test suffices for \(v_q(D)\le1\). Form the polynomials using only the nested sets of launch marks, their unconditioned probabilities, and incidence.
\[
 D_y(t)=\sum_{j\ge0}t^j\big(b(C_j)-b_y[y\in C_j]-q b(C_j\cap I_y)\big).
 \qquad \text{Require }\ D_y(r)\ge0\quad(y\in V).
 \tag{9.2}
\]
Here \(b\) is extended by zero. The exact certified upper bound is \(1-\min_y D_y(r)/B(r)\). The row law is the mark of the step immediately after the **last visit to the global minimum** of \(Z\). In particular a positive value of \(D_y(r)\) rules out that target in any input attaining one.

**Proof.** The exponential \(r^{Z_l}\) is harmonic since
\(b_-(r^{-1}-1)=\sum b_x(1-r^{k_x})\).
At the embedded chain \(r\) is the nonconstant character on the level \(z=1\). The walk tends to \(+\infty\) by the strong law. Starting at \(k>0\) stop the bounded stopped martingale at level zero or time \(l\). Downward steps have size one so passage below must hit zero. Bounded convergence gives probability \(r^k\) of ever hitting zero. In particular the Martin quotient for targets tending to \(-\infty\) equals \(r^k\) from height \(k\) relative to zero, by first passage. On the original lift the same function extends by expectation until the next visit of the base type \(a\). For a fixed finite graph with these bounded excursion totals, partial totals on paths from any fixed type to its first hit of \(a\) are bounded at that hit, by prepending a fixed path from \(a\) avoiding intermediate \(a\). This gives finite expectations. First-step conditioning proves the harmonic equation including at \(a\).

For time \(l\) to be the last minimum, it must be a weak running minimum through that time and every later height must be strictly larger. Conditional on the past and the first positive jump of mark \(x\) immediately at that time, the latter chance is \(1-r^{k_x}\). Zero and negative jumps are impossible there. Summing over \(l\ge0\), the common running-minimum factor cancels in normalization since there is almost surely exactly one last minimum. Hence
\[
 p_x=\frac{b_x(1-r^{k_x})}{\sum_u b_u(1-r^{k_u})}
     =\frac{b_x[k_x]_r}{B(r)} .
 \tag{9.3}
\]
Expansion of these geometric sums gives \(1-(pM)_y=D_y(r)/B(r)\). Apply (1.1) and complementary slackness. \(\square\)

**A test with just two unweighted counts.** Let all \(b_x\) coincide and let heights be one or two, with \(U\subseteq S\) the height-two set. Write
\[
 d_y(C)=|C|-[y\in C]-q|I_y\cap C|,\qquad
 L=\max_{d_y(U)>0}\frac{-d_y(S)}{d_y(U)},\qquad
 H=\min_{d_y(U)<0}\frac{d_y(S)}{-d_y(U)} .
 \tag{9.4}
\]
Use infinities for empty extrema. It suffices that the interval \([L,H]\) meet \((0,1)\), and that \(d_y(S)\ge0\) whenever \(d_y(U)=0\), provided the indicated launches can be made with \(b_-/b_x=r(|S|+r|U|)\) for a point of the intersection. This follows by solving \(d_y(S)+r d_y(U)\ge0\). It gives all admissible negative odds, including endpoint equality. Intersections containing only an irrational point cannot occur in this two-height case. With more heights (9.1)–(9.2) are still one-variable tests. For example if \(t\) is bracketed in \([l,u]\subset[0,1]\) by \(lB(l)\le b_-\le uB(u)\), then nonnegative coefficients of \((1+s)^kD_y((l+us)/(1+s))\), \(k\ge\deg D_y\), suffice. This follows by substituting \(s\ge0\) and continuity at \(u\). If \(l<r<u\), any nonzero polynomial passing this test is strictly positive there.

### 9.2. Exact equality test, including zero coordinates

The following statement applies to both boundary constructions. It also gives a purely arithmetic way to check rigidity after the boundary has been determined.

**Lemma 9.2.** For a certified row \(p\) let \(S=\operatorname{supp}p\), \(J=\{y:(pM)_y=1\}\). Equality \(v_q=1\) holds exactly when
\[
 w_{J^c}=0,\qquad w_J\ge0,\qquad M_{S,J}w_J=\mathbf1,\qquad
 M_{S^c,J}w_J\ge\mathbf1 .
 \tag{9.5}
\]
Here and below existence of such a vector is intended. These are all optimal inputs in the equality case. If \(J=S\) there is only one candidate, \(w_S=M_{S,S}^{-1}\mathbf1\). If it is positive and the outside inequalities are strict then the certified row is also unique. Deleting any arc within \(S\) then makes the value strictly smaller than one.

**Proof.** Pair the inequalities with \(p\). At equality every positive row binds and every column used binds. Conversely (9.5) already implies \(\sum w_j=pMw=1\). Every principal determinant is one modulo \(q\). The stated strictness forces any other feasible row to vanish outside \(S\) and bind on every column there, determining it by the transposed inverse. An input still attaining one after deletion would be the original unique input. Its score at the tail of a deleted internal arc has decreased strictly below one. \(\square\)

In (9.2) the set \(J\) is exactly the set of vanishing polynomials at the selected character. For example if two distinct parameters in (9.4) certify the same graph, all columns used at equality must have both counts zero. If \(J=S\) and the strictness hypotheses hold at either parameter, uniqueness then forces \(U=\varnothing\) or \(U=S\), since (9.3) otherwise varies injectively. This is a rigidity statement for the covering parameter as well as for the game.

## 10. A certificate from harmonic measure on a product of trees

Here the data are sets and maps on ends. All comparisons can be performed with reduced letters in the examples. There is no return-time optimization and no input vector in the test.

### 10.1. Change of boundary measure

Let \((\Omega,\nu)\) carry an equivariant boundary law, or a measurable factor of the exit boundary of a lift. Take a measurable partition into \(C_x\), allowing null parts. For each arc \(x\to y\) use an injective measurable transformation \(F_{xy}\) on \(C_x\) with measurable images and image Jacobian \(J_{xy}\), meaning \(\nu(F_{xy}B)=\int_B J_{xy}\,d\nu\) for \(B\subseteq C_x\). For a deck translation \(a\), equivariance gives \(J=d\nu_{a^{-1}o}/d\nu_o\), equal to \(K_1(a^{-1}o,\xi)\) in the setting of §6. On pieces these transformations can be composed with measure-preserving color permutations, multiplying the Jacobians at successive images.

**Theorem 10.1.** Suppose for each \(y\) the images from its predecessors are pairwise disjoint modulo null sets and avoid \(C_y\). Suppose each satisfies \(\int_{C_x}(J_{xy}-q)\,d\nu\ge0\). Then \(v_q(D)\le1\). For equality set \(S=\{x:\nu(C_x)>0\}\). In (9.5) use for \(J\) exactly those columns whose images tile the complement of \(C_y\) and for which every integrated Jacobian bound is exact. In particular if \(J_{xy}\ge q\) almost everywhere, equality at a used column forces \(J_{xy}=q\) almost everywhere on every incoming part. If \(J=S\) the inverse and deletion conclusions of Lemma 9.2 hold under its stated positivity and slack hypotheses.

**Proof.** For \(p_x=\nu(C_x)\), disjointness gives the exact decomposition
\[
 1-(pM)_y=
 \nu\left(\Omega\setminus\left(C_y\cup\bigcup_{x\in I_y}F_{xy}C_x\right)\right)
    +\sum_{x\in I_y}\int_{C_x}(J_{xy}-q)\,d\nu .
 \tag{10.1}
\]
Every term is nonnegative. The vanishing criterion follows by addition and the almost-everywhere assertion by integration of nonnegative functions. Apply (1.1) and (9.5). \(\square\)

A concrete restricted version uses only uniform walks on free products of involutions. Write \(\Omega_m\) for infinite reduced strings on \(m\ge3\) letters with the uniform law of (7.7), first letter uniform and successive letters uniform among those different from the preceding one. On the cylinder with first letter \(a\), deleting that letter is a bijection onto strings not starting with \(a\). The Jacobian is \(m-1\) by cylinder ratios, or the Busemann increment in (7.6). Any permutation of the alphabet preserves the law. On a second factor \(\Omega_{d+1}\), \(d\ge2\), the insertion
\[
 I_s(b\,\omega)=(b+s)\,b\,\omega,\qquad 1\le s\le d
 \quad(\text{letters modulo }d+1)
 \tag{10.2}
\]
has Jacobian \(1/d\). Indeed each first-letter part is the inverse of deletion on an indicated subcylinder. The \(d\) images partition the whole factor by the difference of its first two letters. These identities hold on arbitrary measurable subsets by cylinder approximation. Deletion from a fixed first-letter cylinder of \(\Omega_{qd+1}\) and simultaneous insertion in \(\Omega_{d+1}\) therefore have exact Jacobian \(q\). At \(d=1\) omit the insertion and its factor. In this restricted test, once the letter maps have been specified one checks only disjointness and avoidance. No numerical comparison of dual loads is required.

### 10.2. A uniform family of exact tilings

For clarity we give the placement for any list of positive integers \(d_i\) with \(i\in\mathbb Z/g\). Use the core \(S=C_g[I(qd_i+1,d_i)]\), with full cross joins, and allow extra vertices. Assume each extra target receives at most one arc from \(S\). Write \(n_i=qd_i+1\). On a product of independent end spaces use an outer \(\Omega_g\), an inner \(\Omega_{qd+1}\) for each distinct \(d\), and a separate insertion space for each \(d\ge2\). Give vertex \((i,j)\) the cylinder of outer first letter \(i\) and corresponding inner first letter \(j\). Give all extras empty parts.

* For cross arcs from cell \(i\) delete the outer letter and rotate the entire remaining outer alphabet by \(+1\). At a fixed target in cell \(i+1\) these images partition all strings with outer first letter different from \(i+1\), since the sources partition the original outer cylinder and deletion there is injective.
* For internal arcs \(j\to j+s\) in cell \(i\) delete the corresponding inner first letter, rotate that inner alphabet by \(+s\), and use (10.2) in its insertion factor when \(d_i\ge2\). At a fixed target \(j'\), each predecessor covers the full inner complement of \(j'\) with one of the \(d_i\) disjoint insertion images, and keeps outer first letter \(i\). Together these fill the remaining complement.
* For an arc from \(S\) to an extra target use just the outer deletion. Its sole image has mass \(q/(g n_i)<1\). A source with empty part requires no map on a positive set.

All maps have Jacobian \(q\). The tilings prove weighted CH for this class, even after arbitrary deletions. In the undeleted core the equality set is exactly \(S\). Its candidate from (9.5) has coordinates \(1/(g n_i)\), since each internal row contributes \(1/g\) and each next cell \(q/g\). Thus equality is equivalent to the outside vertices each sending to core mass at least \(1/q\). Under strict inequality there the strategies are unique and internal deletions strictly lower the value. This is a structural equality classification for the specified placement.

### 10.3. Both certificates on the same full-support walk

We now realize the end spaces by actual voltage covers of the prime graphs of §11. Take (11.1)–(11.2) with both values of \(d_i\). For example one can put the sole larger interval at index zero, or the sole smaller interval there. In either family the number of vertices of each private path can vary independently subject to the distinctness requirement. Use \(P=(1-\delta)P_0+\delta Q\) of (11.6)–(11.7), with \(Q\) specified here. In particular \(P_0\) follows every private path deterministically up to its terminal site. We prescribe \(Q\) only on disjoint designated rows and use uniform exits elsewhere.

For the product cover take four different penultimate sites, each with all of \(S\) and one private successor as heads. Assign them respectively to the outer, the two inner and the insertion factors, of valences \(g,g,2q+1,3\). At each such site send half the \(Q\)-mass to its private successor. Partition the \(m\) core heads into as many nonempty classes as the assigned valence, giving equal total \(Q\)-mass to each class and uniform law inside each class. Give each class a different generating involution in that factor. All remaining voltages are identity. Each firing, meaning a departure into \(S\) at this site, supplies one independent uniform letter. Indeed preassign independent infinite sequences of letters for the four sites, choosing whether to fire before reading the next unused letter and drawing its head inside the chosen class. Each site fires infinitely often almost surely by finite irreducibility and positive firing probability. Thus the four projected walks converge to independent ends with exactly the laws used above, regardless of the dependence of their clocks on earlier letters. The end tuple is invariant under discarding a finite prefix of the lifted path, so it is an exit-boundary factor. From the core one can reach each gate by neutral arcs and return to the core with any assigned letter. This realizes all products and gives a strong lift. No independent external randomization of the boundary is needed.

For the integer cover choose a fifth penultimate site \(a\) on a leaf block (index different from zero in §11), and denote its terminal successor by \(a'\). Take
\[
 U=\bigcup_{d_i=1}H_i,\qquad k_x=1+[x\in U],\qquad
 r=\frac q{q+1},\qquad B_0=m+r|U|,\qquad \beta=1/4 .
 \tag{10.3}
\]
At \(a\) give total \(Q\)-mass \(\beta\) uniformly to \(S\), the rest to \(a'\). Give \(a\to x\) voltage \(k_x\) for \(x\in S\), and \(a'\to x_1\) voltage \(-1\). All others have voltage zero. Set
\[
 Q(a',x_1)=\frac{r\beta B_0}{m(1-\delta\beta)}
 \tag{10.4}
\]
and share the rest equally between the other core heads. The fraction is in \((0,1)\) since \(B_0<2m\) and \(\delta<1\). These rows do not affect the other four gates. Every excursion from \(a\) either goes directly to a core mark or first takes the private successor, which has no other predecessor. Under \(P_0\) that successor goes to \(x_0\). Hence the positive masses are all \(b_x=\delta\beta/m\), and the negative mass is \((1-\delta\beta)\delta Q(a',x_1)=rB_0 b_x\). This proves (9.1) with (10.3) and positive drift since \(r<1\). Both unit signs occur on return loops, so this lift is strong as well.

Now \(1+r=(2q+1)/(q+1)\). Consequently \(n_i[k_x]_r=2q+1\) in every cell. The mass in (9.3) is exactly (11.3). In (9.2) all core columns bind and every other column is strict, as is also seen by summing the internal and previous-cell contributions. The outside scores are strictly above one by construction. By uniqueness this is the **only** parameter in \((0,1)\) passing (9.4). In particular the unconditioned uniform positive marks fail, and replacing the actual hitting character by either endpoint \(0\) or \(1\) fails as well. A single scalar is forced by the graph.

The two tests use different processes over the same \(D,P\). The first lift has zero Avez entropy by §4 and a nonconstant positive minimal character. The product lift has positive entropy by its nonconstant bounded end events and Theorem 8.1. The next section shows why neither full-support stationary averaging nor a bounded number of finite electrode pairs can replace these constructions on this walk.

## 11. Prime equality examples and the number of electrodes

### 11.1. A family with a unique pair of optimal laws

Fix \(g=q+1\), choose \(d_i\in\{1,2\}\) for \(i\in\mathbb Z/g\), using both values in any order, and form
\[
 n_i=qd_i+1,\qquad H_i=I(n_i,d_i),\qquad
 S=C_g[H_0,\ldots,H_{g-1}],\qquad m=|S|=\sum_i n_i .
 \tag{11.1}
\]
Here an interval has the steps \(1,\ldots,d_i\) modulo \(n_i\). We use \(S\) also for its vertex set. The only cross arcs are the full joins to the next cell. For every \(x\in H_i\) choose a distinct integer \(L_x\ge q+1\) and adjoin the private path
\[
 x\longrightarrow c(x,1)\longrightarrow\cdots\longrightarrow c(x,L_x).
 \tag{11.2}
\]
From \(c(x,j)\) add all arcs into the cells \(H_{i+1},\ldots,H_{i+\min(j+1,g)}\), indices taken cyclically. This includes all of \(S\) for \(j\ge q\). These are the entire arc lists of the graph \(D\). In particular \(c(x,q)\) still has its path successor.

**Theorem 11.1.** Every such \(D\) is strong, simple, \(\mathrm{QFree}(q)\), prime for substitution, rigid under automorphisms, irregular and nonnormal. Both optimal laws are unique and have the common coordinates
\[
 v_q(D)=1,\qquad w_x=\frac{1}{g n_i}\quad(x\in H_i),\qquad
 w_{c(x,j)}=0 .
 \tag{11.3}
\]
Removing any arc within \(S\) strictly lowers the value, even if other arcs are removed as well.

**Proof.** Every site reaches \(S\), which is strong and reaches every site. Simplicity follows from disjointness of the paths and the given arc lists. A closed walk must meet \(S\). In a walk of length at most \(q\), each complete excursion from \(S\) along a path and back takes \(j+1\) steps and advances the outer index by an integer between one and \(j+1\). A cross arc advances by one and an internal arc by zero. A positive total advance of at most \(q\) cannot close modulo \(g\). With zero total advance the entire walk stays inside one interval and advances between one and \(qd_i<n_i\) internally.

A module is a set on which every outside vertex has constant incoming and constant outgoing incidence separately. If a module of size at least two consists solely of path sites, it contains the unique predecessor of each of its sites. An outside predecessor would have to point to all its members, while a vertex has at most one path successor. Following predecessors reaches \(S\), a contradiction. Thus any nontrivial module meets \(S\). Conversely, any member with a path successor forces that successor into the module, since the successor has just one predecessor in the entire graph. In particular, with \(x\in H_i\) the module contains its entire path. Any omitted \(y\in S\) must receive arcs from every member because it receives one from \(c(x,L_x)\). The common heads in \(S\) of \(x\) and \(c(x,1)\) are precisely \(H_{i+1}\). The module therefore contains \(H_{i-1}\), and no vertex there points to \(H_{i+1}\) since \(g\ge3\). Hence the module is the whole graph.

Indegree one distinguishes the path sites from \(S\). Following each unique path successor from \(S\) recovers all the distinct lengths, so every automorphism is the identity. Outdegrees already differ at the last two sites of each path. The rows at \(x,c(x,1)\) have common heads in \(H_{i+1}\) and no common predecessor, since only \(x\) points to \(c(x,1)\). Thus the corresponding entries of \(AA^\top\) and \(A^\top A\) differ. The same positive versus zero test works for every full-support transition matrix, including with the adjoint taken in the stationary inner product.

Each cell has mass \(1/g\). On \(S\), both \(Mw\) and \(M^\top w\) equal one, since the internal contribution is \((1+qd_i)/(g n_i)\) and the adjacent cell contributes \(q/g\). Off \(S\), the row score is at least \(2q/g>1\), whereas the column load is at most \(q\max_x w_x<1\). Pairing with these laws proves (11.3). The strict inequalities force every optimal input and row law to vanish off \(S\). Positivity on \(S\) of the displayed opposite strategy then forces all its constraints on \(S\) to be equalities. The principal matrix \(M_{S,S}\) is invertible since its determinant is one modulo \(q\). This proves uniqueness on both sides. An input still attaining one after deletions would attain one in the parent and thus be \(w\). Deleting even one arc of \(S\) lowers a binding row strictly at that input. \(\square\)

### 11.2. Which earlier tests fail?

The following distinctions concern the specified sufficient conditions on the graph itself. They also identify the qualifications necessary in any statement of strict separation.

* **Finite covers and short alternatives.** Rigidity excludes every nontrivial regular deck action in [Pillar 8, §4](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). Even its trivial-subgroup even-return bound fails. There is a cycle of length \(g\) around the outer circle and one of length \(g+1\) by inserting an internal step. Thus the shortest even length \(2h\) satisfies \(h<q+1\), whereas that bound requires \(h\ge q+1\). There is an alternative of length two to a direct arc, by following an internal step and a cross arc. This excludes the short-alternative hypothesis of Pillar 8, Corollary 10 whenever \(\lceil q/2\rceil\ge2\). At the endpoint \(q=2\) that hypothesis is empty, so separation from it at every cutoff is impossible. The disjoint successor window test of its §7 fails at **every** cutoff. A periodic walk with that property gives a feasible row law by averaging the inequality for one window, where the initial vertex is absent from all \(q\) successor sets by freeness. Its law would have to be \(w\), and hence its walk would stay in \(S\). On every arc within \(S\) the two successive rows share a head, in the next cell for an internal arc and in the arrival cell for a cross arc.
* **Orbit tests.** Every action on \(D\) by graph automorphisms has only singleton orbits. This excludes the transitive and two-orbit hypotheses in [Pillar 39, §§4–5](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md), including compact actions on this finite graph. Passing to all singleton orbits leaves the original game.
* **Positive functors.** Fix a terminal path site \(a\). For every consecutive pair \(u,v\) on an internal unit-step circuit, the triangle in [Pillar 20, §6](../astra_datg20_directed_homotopy_dspaces_fundamental_cat_allq/report.md) identifies \((a,v)\) with \((a,u)(u,v)\). Traversing the circuit gives \(e=eR\) for a direct arc \(e\) and a nonempty directed circuit \(R\). Ordered positive labels would give \(e<eR\) by left invariance. The same relations yield a cycle of first-arc comparisons and kill \(R\) in the groupoid completion.
* **Stationary and corrected Green laws.** For every full-support \(P\), its stationary law \(\pi\) is positive, so it cannot be the unique feasible row law. This excludes the return-variance and scalar Kemeny tests of [Pillar 41, §8.1](../astra_datg41_directed_potential_theory_kemeny_capacity_modulus_allq/report.md), both of which certify that very law. It also excludes the stationary neighborhood test of Pillar 8 for such a walk. Let \(G^\#=(I-P+\mathbf1\pi)^{-1}-\mathbf1\pi\). Every correction \(\pi+s(G^\#_{a,\cdot}-G^\#_{b,\cdot})\) has divergence against \(I-P\) equal to \(s(e_a^\top-e_b^\top)\). On the other hand
\[
 \big[w^\top(I-P)\big]_{c(x,1)}=-w_x P_{x,c(x,1)}<0
 \qquad (x\in S).
 \tag{11.4}
\]
  Thus even a sum of fewer than \(m\) such differences cannot work, since each contributes at most one negative coordinate. Allowing arbitrary stationary laws of walks with zero probabilities changes the question. For instance, independent rotation inside each cell preserves \(w\).
* **Vertex cycle modulus.** For \(1<p<\infty\), the test of Pillar 41, §8.3 uses a law proportional to the \((p-1)\)-st power of an extremal density, equivalently the normalized vertex loads of its extremal cycle packing. Such a density would vanish off \(S\). The private circuit from each \(x\) along its full path back to \(x\) forces density at least one at \(x\). Thus every cycle in \(S\) has density sum strictly above one. Positive packing weights can occur only on tight cycles, by complementary slackness, and any cycle leaving \(S\) would load an outside site. This is impossible. At \(p=1\), the \(m\) disjoint private circuits admit unit packing weights. A packing whose normalized loads equal \(w\) uses only \(S\) and has total weight at most \(m/g\), by the vertex capacities and girth. It cannot be extremal.

Here are the short implications used in the last two comparisons. In a first return to \(y\), expected occupations before the return are \(\pi/\pi_y\), since one Markov step exchanges initial and terminal visits to \(y\), and the \(y\)-entry is one. Write \(T_y\) for the return time, \(N_y\) for the number of predecessor visits and \(m_y=1/\pi_y\). If \(D_y\) is one plus the earliest time of a second predecessor visit before return, then \(N_y-1\le(T_y-D_y+1)_+\). Put \(a=m_y-D_y+1\), \(b=(m_y-g)/q\). The variance hypothesis of Pillar 41 gives \(b\ge a\) and \(\operatorname{Var}T_y\le4b(b-a)\). Hence \(\mathbb E(N_y-1)\le(a+\sqrt{a^2+\operatorname{Var}T_y})/2\le b\), by writing the positive part using the absolute value. If a second visit is impossible the estimate is immediate, and under its spacing exemption \(T_y\ge g+q(N_y-1)\). Thus \(1+q\mathbb E N_y\le m_y\), precisely the stationary load bound. Any valid upper bound on the variance gives the same implication. For clarity, if the mean and variance are recovered from the finite fundamental matrix, write \(Z=(I-P+\mathbf1\pi)^{-1}\). The diagonal generating function of visits is \(\pi_y/(1-s)+(Z-\mathbf1\pi)_{yy}+O(1-s)\) near one by decomposition along the stationary projection. It also equals \((1-\mathbb E_y s^{T_y})^{-1}\) by renewal. Expanding the latter, using the geometric tail on a block scale, gives \(\pi_y^2\operatorname{Var}T_y=2(Z-\mathbf1\pi)_{yy}-1+\pi_y\). Its sum over all sites is \(2\operatorname{tr}(Z-\mathbf1\pi)-|V|+1\), the scalar variance budget.

For cycle modulus it suffices to use simple cycles, since densities are nonnegative. At a minimum of \(\sum_x \rho_x^p/p\) subject to \(\rho\ge0\) and \(\rho(\gamma)\ge1\), the gradient is in the cone generated by the incidence vectors of active cycles and unit vectors of active lower bounds. Otherwise separation gives a direction increasing or preserving all active constraints and strictly decreasing the objective to first order, feasible at a small step by finiteness. This finite cone is closed, since every contributing generator is nonnegative with sum at least one, so bounded sums have bounded coefficients. For \(p>1\) a zero coordinate of the gradient forces zero contributions there, proving the asserted packing and tightness. At \(p=1\) the gradient is one, so the cycle coefficients have loads at most one and total equal to the primal cost by pairing against \(\rho\). This proves the packing interpretation used above without any assumption of uniqueness at \(p=1\).

The qualification for the last-exit test is stronger. With arbitrarily many electrode pairs it is equivalent to the row feasibility problem. The next result proves a sharp lower bound on the number of pairs.

### 11.3. An exact lower bound for mixtures of last exits

For nonempty disjoint electrodes \(U,V'\) write \(\tau\) for hitting times and \(\tau^+\) for positive hitting times. The stationary rate and conditional law of successful exits are
\[
 b_x(P)=[x\in U]\pi_x\Pr_x(\tau_{V'}<\tau_U^+),\qquad
 \alpha_x(P)= b_x(P)\big/\sum_y b_y(P).
 \tag{11.5}
\]
A success occurs at the last \(U\)-visit before the next \(V'\)-visit, counted once per switch from \(U\) to \(V'\) in the sequence of electrode visits. In particular the denominator is positive by irreducibility.

The bound in Pillar 41, equation (21), implies feasibility of the corresponding mixture of \(\alpha\)'s. Indeed, for \(T\subseteq U\) it bounds \(\sum_{x\in T}b_x\) from above by the success rate for \(T\) against \(V'\), minus the part whose first step goes into \(U\setminus T\). This retains all successes from \(T\) against the full \(U\). The bound is exact for singleton \(U\), since then \(T\) is empty or all of \(U\). Taking \(U=\{x\}\) and \(V'=V(D)\setminus\{x\}\) realizes the point mass at \(x\). Thus unrestricted mixtures can reproduce any feasible law on a nonsingleton strong graph.

**Theorem 11.2.** On each graph of Theorem 11.1 there is an explicit full-support walk for which exactly \(m\) electrode pairs are necessary and sufficient for (21) of Pillar 41. Necessity holds even using the exact laws (11.5) in place of their bounds.

**Proof.** Number \(S=\{x_0,\ldots,x_{m-1}\}\). Block \(i\) consists of \(x_i\) and its entire private path in order. Let \(N=|V(D)|\) and set
\[
 t=\frac{1}{100g(2q+1)},\quad D_0=t^{-(m-1)},\quad
 \delta=\frac{t}{10N^2(N!)^2 D_0^{2N}} .
 \tag{11.6}
\]
The auxiliary walk \(P_0\) traverses each block deterministically. At the end of a block \(i>0\) it goes to \(x_0\). At the end of block zero it chooses \(x_i\) with probability \(t^i\) for each \(i>0\), otherwise \(x_0\). It is irreducible since all terminal sites point to all of \(S\). Take
\[
 P=(1-\delta)P_0+\delta Q
 \tag{11.7}
\]
with any full-support walk \(Q\), for example the uniform successor walk.

Suppose \(\alpha(P)\) is supported on \(S\). Every successful finite path for \(P_0\) is also possible for \(P\), so \(\alpha(P_0)\) has the same support restriction. We prove that it assigns at least \(1-4t\) to one site. Mark each block by the word of its electrode visits in the two symbols \(U,V'\). Every successful switch must start at the first site of a block, since all other sites lie outside \(S\). Thus a block contains at most one successful starting site. We count rates per traversal of block zero. Each such traversal is followed by at most one other block, called a leaf, with the choices independent. Expected counts per traversal normalize to (11.5). To see this directly, stationary flow through each leaf is \(t^i\) times the flow through block zero by the incoming equations. Multiply these flows by the conditional chance of success at each starting site.

If block zero has a \(U\) followed by a \(V'\), it supplies one switch per traversal, while the leaves supply at most \(\sum_{i>0}t^i\le t/(1-t)\). If it has both marks in the reverse order only, repetition of block zero starts a switch away from its first site, which is impossible. If it has only \(V'\) marks, each leaf containing \(U\) contributes one switch at its start and there are no others. If it has only \(U\) marks, each leaf containing \(V'\) gives one switch, starting in block zero if its first mark is \(V'\) and in the leaf otherwise. Any additional switch would have to start later in that leaf. In either one-mark case the largest contributing leaf probability accounts for at least \(1-t\) of the total.

Suppose finally that block zero has no marks. Removing unmarked blocks leaves independent identically distributed nonempty leaf words, with probabilities proportional to \(t^i\). If no word starts with a \(V'\) mark, only switches within a word contribute, and the largest contributing probability again accounts for at least \(1-t\). Otherwise any word ending in \(U\) must have its last \(U\) at its first site, since a \(V'\)-first word may follow immediately. Likewise any switch within a word must start at its first site. The three possible types are therefore a lone \(U\), only \(V'\) marks, and an internal switch from the first site ending in \(V'\) marks. Denote their respective unnormalized sums of \(t^i\) by \(A,B,C\). The two contributions, in common units, are
\[
 C\qquad\text{and}\qquad F=\frac{AB}{A+B+C}.
 \tag{11.8}
\]
The latter is from a lone \(U\) followed by a word beginning in \(V'\), distributed over the first type in proportion to its leaf probabilities. Each nonzero contribution places at least fraction \(1-t\) on a single site. If both are positive and \(C\) contains the largest monomial, then \(F/C\le(t/(1-t))^2\). If \(A\) contains the largest monomial, then \((1-t)B\le F\le B\). The leading monomials of \(B,C\) have distinct exponents, and each sum is between its leading monomial and that monomial divided by \(1-t\). Hence the ratio of the smaller contribution to the larger is at most \(t/(1-t)^2\). The case with the largest monomial in \(B\) follows by interchanging \(A,B\) in this numerical estimate. These bounds give the claimed \(1-4t\) in all cases.

For uniform control of the perturbation set \(T=V(D)\setminus(U\cup V')\), and let \(a_x\) be the principal cofactor at \(x\) of \(I-P\). An unnormalized vector for (11.5), zero outside \(U\), has at \(x\in U\) the entry
\[
 a_x\det\begin{pmatrix}
 P_{x,V'}\mathbf1 & P_{x,T}\\
 -P_{T,V'}\mathbf1 & I-P_{T,T}
 \end{pmatrix}.
 \tag{11.9}
\]
Indeed the cofactors are proportional to \(\pi\) by the adjugate identity, and each is positive since killing at \(x\) leaves spectral radius less than one. For this radius bound, every site has a positive probability of hitting the killing set in a common bounded number of steps. The same argument applies to \(P_{T,T}\). The Schur complement in (11.9) is the probability of success by first-step conditioning. Empty submatrices have the usual determinant convention.

At \(P_0\) the positive sum of the vector is at least \(D_0^{-2N}\) since all entries of \(P_0\) have denominator dividing \(D_0\). Every determinant in (11.9), including the cofactor, has absolute value at most \(N!\) and changes by at most \(N N!\delta\), by telescoping each permutation product of entries bounded by one. This applies also to the aggregate transition probabilities into \(V'\). The unnormalized vector changes in \(\ell^1\) by at most \(2N^2(N!)^2\delta\). For two nonnegative nonzero vectors the normalized distance is at most twice the unnormalized distance divided by the sum of the original vector, by the triangle inequality. Thus the change in (11.5) is less than \(t\). Every eligible law places at least \(1-5t\) at one site.

Any feasible mixture must equal \(w\) by uniqueness. Every term with positive weight must be supported on \(S\) by nonnegativity. Fewer than \(m\) terms leave a site of \(S\) unchosen as a concentration site, so its mixture mass is at most \(5t<1/(g(2q+1))\), a contradiction. The \(m\) singleton electrodes with weights (11.3) attain the bound. \(\square\)

### 11.4. A separation between the two restricted boundary constructions

The comparison with finite electrodes can be made arbitrarily large even when only four independent end coordinates are used. In (11.1) now allow \(d_i\in\{1,D\}\), both present, for any integer \(D\ge2\). Everywhere in (11.6) and its final concentration comparison replace \(2q+1\) by \(qD+1\). The proofs of Theorems 11.1 and 11.2 apply verbatim. More explicitly the internal advance limit is \(qd_i\), the score per cell still uses \(1+qd_i=n_i\), the unit arcs still give the triangles and the minimum positive row mass is now \(1/(g(qD+1))\). The module and electrode arguments use only the path incidence and complete consecutive joins. All failures of §11.2 persist with their stated qualifications.

The product construction uses valences \(g,g,qD+1,D+1\), each at most \(m\). The gates of §10.3 realize these factors for the same perturbation scheme. For any integer height cap \(K\ge1\), choose \(D\) so that \(qD+1>K(q+1)\). No last-minimum construction with equal positive launch probabilities, one height per marked vertex and \(k_x\le K\) can then pass. Indeed uniqueness forces the support to be \(S\), and (9.3) has ratio of largest to smallest positive mass at most \(K\), whereas (11.3) has ratio \((qD+1)/(q+1)>K\). This separates the fixed four-factor construction from every fixed bound on the uniform launch heights. It makes no assertion about freely varying the launch probabilities.

The finite game also admits a direct proof by the core calculation in §11.1. The separations concern precisely the specified hypotheses and the number of finite laws needed. An unrestricted assertion of independence from all finite proof methods would contradict (1.1).

## 12. How little the unmarked boundary can see

### 12.1. An exact blind pair with one changed row

Take \(L\ge\max(g,5)\). Use \(g\) core vertices \(x_i\), indices modulo \(g\), and a private directed \(L\)-cycle \(Y_i\) with sites \(y_{ij}\), indices modulo \(L\), at each \(i\). Each \(y_{ij}\) has, in addition to its cycle successor, arcs to \(x_{i+1},x_{i+2}\). In \(D^{=}\) set
\[
 O(x_i)=\{x_{i+1},y_{i0},y_{i1}\}.
 \tag{12.1}
\]
In \(D^{<}\) change only \(O(x_0)\) to **any** three-element subset of \(Y_0\). The change can replace a single head.

**Theorem 12.1.** These strong, nonisomorphic, non-opposite graphs satisfy
\[
 v_q(D^{=})=1,\qquad v_q(D^{<})<1.
 \tag{12.2}
\]
They admit full-support walks with identical unmarked universal forward Green kernels, end measures and all rooted Martin kernels, identical maximal Abelian character surfaces up to their natural simplex coordinates, and isomorphic global Abelian harmonic cones. They also admit strong integer lifts with the same nonzero return rate, the same minimal kernels on every regular level and the same recurrent endpoint. The entropy and speed pairs agree separately in each of the three geometries specified below.

**Proof of the game assertions.** Every core site reaches the next one directly or via its private ring. All rings can be entered and left. A walk confined to a ring needs \(L\) steps to close. In a walk meeting the core each excursion of length at least two advances the core index by one or two and a direct arc advances by one. Thus a positive closed walk costs at least \(g\). All outdegrees are three. Core indegrees are \(2L+1\) in the first graph, with the one at \(x_1\) reduced by one in the second. Ring indegrees are one or two. This distinguishes the graphs, and reversal would make outdegrees nonconstant.

Use the uniform law on core rows. In \(D^{=}\) its core loads are one, its other loads at most \(q/g\), and the same input scores one on the core and \(2q/g>1\) elsewhere. In \(D^{<}\) the law remains feasible and column \(x_1\) now has load \(1/g\). Any input attaining one must vanish on the rings and at \(x_1\). The row at \(x_0\) then requires all mass at \(x_0\), which gives zero at \(x_1\) since \(g\ge3\). Compactness proves strictness.

**Three observations of a single walk.** Label the two original private exits at each core site by \(+1,-1\) and the direct exit by 0. At the changed row give the three private exits these three distinct labels in any order. At each ring site use label zero for the arc to \(x_{i+1}\), and the two signs for the remaining two arcs in either order. Use probabilities
\[
 p_+=2/3,\quad p_-=1/6,\quad p_0=1/6 .
 \tag{12.3}
\]

1. **Universal graph cover, viewed from the forward root.** From every start the labeled forward tree is the full ternary tree of strings of signs and zeros. Forget the base heads and retain the labels. Formula (3.3) agrees identically at every finite \(z>0\), including the entire harmonic cone, with \(\rho=0,\ R=\infty,\ h=H(p),\ \ell=1\) in tree distance. Both Poisson boundaries are that same Bernoulli space. The underlying signed universal trees need not be isomorphic.
2. **Maximal Abelian graph cover.** With \(n=g(1+L)\) both have rank \(2n+1\), return rate zero, Avez entropy zero and speed one in directed distance. The rooted Poisson boundaries are trivial by Theorem 5.2. For either graph the global character surface at each finite \(z>0\) is parametrized by \(n\) open ternary simplices, matching rows by their three labels. The entire pressure sublevel is identified by adding the common downward height in (5.9). This is a parametrized identification, without asserting integral linear equivalence of the cycle lattices with their pressure functions.

   In fact the matching induces a linear bijection of the global harmonic cones preserving the root normalization and extremal rays. To check integrability in (5.1), the value of a character at a signed path of counts \(c\) from the root is \(\prod_e(Q_e/(zP_e))^{c_e}\), by telescoping. Thus finite moments of every inverse coordinate \(1/Q_e\) to every positive integer power suffice by Hölder. They are necessary as well. Use the reverse of a directed circuit through that arc, based at the root by a signed conjugating path that cancels in the counts. All other inverse probabilities in that circuit are at least one. This characterizes exactly the same measure class of finite moments in both parameter spaces. Theorem 5.1 gives the claimed cone map. We make no identification of the additional transient-prefix strata of the rooted Martin spaces.
3. **Strong integer cover.** Use the labels themselves as voltages. A loop at \(x_0\) through either signed private exit, immediately back to \(x_1\), then by the direct arcs to \(x_0\), realizes each of \(+1,-1\) in both graphs. Directed connectors prove irreducibility. The sheet increments are independent with law (12.3), since their conditional law is constant. Consequently
\[
 \lambda(\theta)=\tfrac23 e^\theta+\tfrac16 e^{-\theta}+\tfrac16,\qquad
 \rho=5/6,\quad R=6/5,\quad h=0,\quad\ell=1/2 .
 \tag{12.4}
\]
   Here distance is absolute sheet displacement, and the entropy bound follows from at most \(n(2k+1)\) endpoints after \(k\) steps. Constant row sums give the pressure and (4.2) the rate. At \(0<z<R\) the two normalized minimal kernels are \(a^k\) on sheet \(k\), with \(a\) the two positive roots of \(z(4a^2+a+1)=6a\). At one they are \(1,4^{-k}\). At criticality they merge into \(2^{-k}\) and \(G_R\) diverges by Theorem 4.2. Thus even the nonconstant minimal function, with all its values indexed by base site and sheet, misses the difference. \(\square\)

### 12.2. Recovery and a precise minimality statement

For each root type \(x\) on the forward tree let \(B_{xy}\) be the end event that the first projection is \(y\). Retain just the zero pattern \(\sigma_x=\{y:\nu_x(B_{xy})>0\}\). This is also the set of head labels whose one-step cylinder has nonzero integral of its prefix indicator in (3.3). Full support gives \(\sigma_x=O_x\). Thus the probabilities, deeper cylinders and sibling ordering can all be discarded. One exact scalar recovery formula using only the marked supports is
\[
 v_q(D)^{-1}=
 \max\Big\{\sum_x b_x:\ b_x\ge0,\quad b_y+q\sum_{x:y\in\sigma_x}b_x\le1
                  \ \text{for each }y\Big\}.
 \tag{12.5}
\]
Normalize any nonzero feasible vector to prove one direction, and divide an optimal row by its positive maximum load to prove the other. Positivity follows already from the diagonal in (1.1). If probabilities can vanish on allowed arcs, the support of a single such channel describes only the traversed graph.

**Theorem 12.2 (rowwise minimality).** Fix \(q,L\) as above and a labeled vertex set of size \(g(1+L)\). Suppose a recording rule stores independently at each \(x\) a function of its unordered three-element positive support, with arbitrary dependence of the rule on \(x,q,L\). To recover just the predicate \(v_q=1\) on all strong admissible graphs of this outdegree, every such function must be injective. This remains true given all the common unmarked observations in Theorem 12.1. Conversely injectivity suffices for the entire value.

**Proof.** If the rule identifies distinct triples \(U,W\) off a fixed \(x\), put \(x=x_0\), take \(x_1\) from \(U\setminus W\), and put the other two members of \(U\) at the two designated private sites. Put every remaining member of \(W\) in the same ring. There is room since \(|(U\setminus\{x_1\})\cup W|\le5\). Label the remaining vertices arbitrarily and use (12.1) with changed triple \(W\). Every other row agrees, so the records agree despite (12.2). Sufficiency is (12.5). \(\square\)

Minimality here has a specified observation model. Without a restriction on joint encodings one could store the answer itself. The theorem shows why even a single local identification can fail in the presence of exact asymptotic and character information.

## 13. Scope and exact verification

The universal assertions in this paper are proved by the arguments above. The accompanying [standalone verifier](verify_astra_datg63.py) supplies finite checks of identities and constructions. Run it from the repository root with

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg63_directed_random_walks_martin_poisson_boundaries_allq/verify_astra_datg63.py
```

The program imports only rational arithmetic, integer factorial and product, and finite iterators. It compares entropy differences as rational linear combinations of logarithms of primes. It checks critical square roots by polynomial identities and signs. Its finite range is as follows.

| Subject | Exact calculation |
| --- | --- |
| Cuts and substitution | All subsets of sizes one through six in an eleven-site box for five decreasing jump laws. Three heterogeneous two-sheet substitutions by direct inversion and block reduction, including normalized columns. |
| Boundary coordinates and flux | First-exit matrices through radius eight on the biased line, three coherent laws, and the cofactor formula for every ordered nonempty disjoint pair of electrodes on intervals of orders five and seven. |
| Nilpotent and Abelian lifts | All five-letter Heisenberg words through length six, with a centered tilt. Every binary interval word through length nine at five cutoffs, grouped by counts and checked against tree enumeration, pressure coordinates and the Green recurrence. |
| Trees and channel entropy | Three anisotropic laws with inverse pairs or involutions, all their reduced cylinders through depth five, critical equations for valences three through thirty-four, and five exact matched-output entropy gains. |
| Boundary certificates | Both one-exception cell arrangements for \(q\in\{2,3,4,5,7\}\), giving ten graphs through 7,345 vertices. Directed reachability, forbidden lengths, individual loads, scalar feasibility intervals, path incidence and finite cylinder tilings are checked. The two smallest-cutoff examples also undergo exhaustive pair closure for primality. |
| Concentration and height | All allocations of six geometric probabilities to the four classes used in (11.8) for three choices of the ratio, plus rational comparisons for nine height obstructions. |
| Recovery | All 185 changed triples across five specified ring sizes and cutoffs, and integer-sheet distributions through twelve steps for one pair at each cutoff. |

No finite run establishes an infinite limit, the absence of a module at arbitrary order, or the lower bound for all electrode systems. The analytical arguments supply those claims. For general hyperbolic decks the intrinsic critical boundary is given by (3.7)–(3.9). The geometric proof at criticality is unconditional for non-elementary virtually free decks and otherwise requires the bridge estimate stated in §6. A recurrent critical point and an infinite convergence parameter have the distinct interpretations in §§3–5.

The two boundary constructions give sufficient conditions and sharp examples. They do not show that every admissible graph admits either construction. The empty short-alternative condition at the lowest cutoff and the universality of unrestricted singleton-electrode mixtures preclude two literal strict separations, as detailed in §11. **Unrestricted weighted all-\(q\) CH and \(\mathrm{LiteralAllQCH}\ q\) remain open in this work.**

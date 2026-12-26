# Directed path and return hypergraphs, tensor spectra and weighted Caccetta–Häggkvist

**Directed Algebraic and Topological Graph Theory · Pillar 25 · All integer cutoffs \(q\ge2\)**

## Abstract

A directed path carries a distinguished first vertex. Retaining that vertex gives a polynomial map, while forgetting it gives a hypergraph polynomial. Their spectral radii answer different questions. We give substitution formulas for both, compute the Perron data on the interval circulants, and give a finite ordered-real-root formula for the full real spectra, including signs and singular fibers. The formula for general spectra is algebraic and can be very large.

Two cyclic substitutions have identical adjacency characteristic polynomials. Their rooted path \(H\)-radii differ at every order above two, their rooted cubic simplex \(H\)- and \(Z\)-radii differ, and their symmetric path spectra separate even at order two. In the other direction, a pair with the same adjacency spectrum, **all** rooted path \(H\)-radii and the same rooted cubic path \(Z\)-radius has distinct weighted game values.

The main inequality for a sinkless graph of girth \(g>q\) is
\[
 v_q(D)\ge1\quad\Longrightarrow\quad
 v_q(D)\le \frac1g+q\,\Lambda_k(D)^{1/(k-1)} .
\]
Here \(\Lambda_k\) is the probability mass of directed \(k\)-vertex walks maximized over a common sampling law. In the short range \(2\le k\le q\), equality on a strong graph forces the bare \((q+1)\)-cycle, and is attained there at \(k=q\). We give a strictly stronger family of sufficient tests than the quadratic member alone, a second certificate from shortest returns, and a directed uniform hypergraph version with exact comparison to the graph problem. These are conditional criteria and structural results. Unrestricted CH remains open here.

## 1. Conventions and the four tensors

The graph \(D=(V,A)\) is finite, nonempty, simple and loopless, \(A_{ij}=[i\to j]\), \(n=|V|\), \(\delta=\min_i |O(i)|\). Write \(g\) for girth, infinite for a DAG. The condition `QFree(q)` is \(g>q\), equivalently the absence of positive closed walks of length at most \(q\). In particular \(D\) is oriented. Put
\[
 M=I+qA,\qquad v=v_q(D)=\max_{w\in\Delta_V}\min_i(Mw)_i
                    =\min_{p\in\Delta_V}\max_j(M^\top p)_j .
\]
The equality is finite minimax. Weighted CH is \(v\le1\), which implies \(n\ge1+q\delta\) by uniform weights. For the equivalence of the **universal** statements at fixed cutoff we use [Pillar 11, §2](../astra_datg11_directed_flag_algebras_limits_and_digraphons_allq/report.md) and [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). We use the latter's substitution operad and game action throughout. The [subsequent test of One Protected Maximum](../astra_datg23_one_protected_maximum_and_bilateral_coupling_allq/report.md) rules out using that conjecture as a lemma.

Write \(h=k-1\ge1\). For an order-\(k\) array \(B\), use
\[
 F_i^B(x)=\sum_{j_1,\ldots,j_h} B_{i j_1\ldots j_h}\prod_{t=1}^h x_{j_t},
 \qquad f_B(x)=x^\top F^B(x),\qquad
 \widetilde B=\frac1{k!}\sum_{\sigma\in S_k}B^\sigma .
\]
Thus \(F^{\widetilde B}=\nabla f_B/k\). An unordered hyperedge of coefficient one contributes one monomial, with no factorial in front. We use the following arrays on ordered words \(i_0,\ldots,i_h\).

* \(P_k=\prod_{t<h} A_{i_t i_{t+1}}\) records paths in the short range and walks at arbitrary order.
* \(T_k=\prod_{s<t}A_{i_s i_t}\) records the faces of the directed flag complex in [Pillar 5, §1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md).
* For \(k\le q\), \(R_{q,k}=P_k[d(i_h,i_0)=q+1-h]\) records extensions to a first allowed return. Here \(d\) is forward distance. The complementary array \(P_k-R_{q,k}\) records the paths that cannot so extend. Every path already avoids closing in \(\le q-h\) more steps. Indeed, appending a shortest return proves the distance bound, and at equality the resulting closed walk is a simple cycle. We count a path once even if several completions exist.
* \(S_{q,k}=\prod_{t=1}^h M_{i_0 i_t}\) allows repeated leaves. It is a score tensor, with a separate law in each slot if desired.

The first three give ordered uniform hypergraphs for \(2\le k\le q\). A repeated vertex would give a forbidden return. Each \(k\)-set induces a DAG, and a spanning directed path fixes the entire topological order. Consequently each underlying edge receives exactly one order. This last assertion need not extend beyond the cutoff. Write \(\Lambda_k=\max_\Delta f_{P_k}\) and \(\tau_k=\max_\Delta f_{T_k}\).

For real vectors the \(H\) and \(Z\) equations are respectively
\[
 F(x)=\lambda x^{[h]},\quad x\ne0,\qquad
 F(x)=\lambda x,\quad \|x\|_2=1 ,
\]
where brackets mean coordinate powers. Write \(\rho_H\) for the maximum modulus in the homogeneous equation, allowing complex coordinates, \(\rho_Z\) for the maximum absolute **real** \(Z\)-value and \(\rho_Z^+\) for the maximum with \(x\ge0\). For nonnegative arrays a nonnegative \(H\)-pair attains \(\rho_H\). We specify the root even when the last slots have been symmetrized. This extends the terminology of [Qi](https://doi.org/10.1016/j.jsc.2005.05.007) to polynomial maps. The relevant Perron theory is that of [Friedland, Gaubert and Han](https://arxiv.org/abs/0905.1626). We give the needed arguments below.

For \(1\le p<\infty\) put \(\sigma_p(B)=\max_{x\ge0,\|x\|_p=1} f_B(x)\), in the normalization above. Compare [Nikiforov's analytic theory](https://arxiv.org/abs/1308.1654). In particular
\[
 \sigma_1(P_k)=\Lambda_k,\qquad
 \sigma_2(B)=\rho_Z(\widetilde B),\qquad
 \sigma_k(B)=\rho_H(\widetilde B).                                  \tag{1}
\]

**Basic spectral facts.** For a strictly positive array, normalize \(F(x)^{[1/h]}\) to have sum one and apply Brouwer on the simplex. For a positive eigenvector \(a\), comparison at a largest \(|x_i|/a_i\) bounds every complex eigenvalue in modulus by its eigenvalue. Perturb any nonnegative array by adding \(\epsilon>0\) to every entry. The same comparison bounds all original eigenvalues by the perturbed one. A convergent subsequence as \(\epsilon\downarrow0\) gives a nonnegative maximizing eigenpair, since the eigenvalues are bounded by maximum row sums. This proves monotonicity too. The argument with \(F\) in place of \(F^{[1/h]}\), renormalized at the end, gives existence of a nonnegative \(Z\)-pair, without the comparison conclusion.

If the dependency graph \(i\to j\) when \(x_j\) occurs in \(F_i\) is strong with nonzero rows, the \(H\)-vector is positive and unique up to positive scale among positive eigenvectors. For positivity normalize perturbed vectors by maximum one. If the largest negative log \(L\) tends to infinity, pass to a limit of \(-\log x_i/L\). It has minimum zero and maximum one. Every original monomial at a maximizing index must have all its variables at limiting value one, by \(c\prod x_j\le\lambda x_i^h\) with fixed \(c>0\) and bounded \(\lambda\). Propagation contradicts the minimum. Uniqueness follows by propagating equality in the maximum-ratio comparison. For (1), at a nonnegative maximizer the multiplier equation holds on its support. Off the support the derivative is zero since a positive derivative beats the order-\(p\) normalization cost for \(p>1\). Euler's identity gives the asserted eigenvalue. In the symmetric \(Z\) equation use \(|f(x)|\le f(|x|)\), and in the \(H\) equation use the nonnegative maximizing eigenpair.

### The score lift and its exact scope

The polarized game has the identity
\[
 \max_{w^{(1)},\ldots,w^{(h)}\in\Delta}
   \min_i\prod_{t=1}^h (Mw^{(t)})_i = v^h,\qquad
 \rho_H(S_{q,k})=(1+q\rho(A))^h.                                    \tag{2}
\]
Indeed AM–GM reduces the game to the average input, and repeated optimal input attains it. The contraction is \((Mx)^{[h]}\), so the nonnegative \(H\) equation is precisely matrix Perron after taking the \(h\)-th root. Under substitution \(X=B[H_i]\) the game's \(h\)-th root is \(v(\operatorname{diag}(v_q(H_i))+qA_B)\) by [Pillar 15, (2)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Thus independent leaf laws in this particular lift introduce no extra strength. The distinct-vertex path constraint will matter.

## 2. Substitution and algebraic spectral formulas

**Theorem 1 (composition by runs).** Use \(U=P\) throughout or \(U=T\) throughout, and set \(f_{U_1}=\sum x_i,\ F^{U_1}_i=1\). In child \(H_i\) form the truncated series
\[
 L_i(z)=\sum_{a=1}^k z^a f_{U_a(H_i)}(x_i),\qquad
 D_{iu}(z)=\sum_{a=1}^k z^a F^{U_a(H_i)}_u(x_i).
\]
Here \(x_i\) denotes the whole block, \(u\) a child vertex. Sum over ordered base words \(b=(b_1,\dots,b_s)\) accepted by \(U_s(B)\), \(1\le s\le k\). Then
\[
 \begin{split}
 f_{U_k(X)}&=[z^k]\sum_b\prod_{j=1}^s L_{b_j},\\
 F^{U_k(X)}_{iu}&=[z^k]D_{iu}\sum_{b:b_1=i}\prod_{j=2}^s L_{b_j}.
 \end{split}                                                       \tag{3}
\]
For \(R=R_{q,k}\), put \(m_i=\sum_u x_{iu}\). Then
\[
 f_{R(X)}=\sum_i f_{R(H_i)}(x_i)+f_{R(B)}(m),\qquad
 F^{R(X)}_{iu}=F^{R(H_i)}_u(x_i)+F^{R(B)}_i(m).                      \tag{4}
\]
For the score substitute \((M_X x)_{iu}=(M_{H_i}x_i)_u+q(A_Bm)_i\) in (2).

*Proof.* Compress maximal runs in a word. Walks allow repeated base visits and independent choices on every visit. In a flag the same block cannot reappear after a different one, since that would force a digon in the base. Within each run the old condition is exact and between runs the complete joins impose exactly the base condition. Omitting the root variable in the first run gives the second formula. A crossing \((q+1)\)-cycle must already make \(q+1\) external moves, by projection. Every coloring of its base path extends, so multiplicities of unused colors never enter (4). This is the consecutive-word version of [Pillar 15, (9)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). Reading the same leaf words at every nesting proves associativity. \(\square\)

Here are explicit spectral evaluation laws for (3). For \(\sigma_p\) pass the **joint** set of coefficient vectors \(([z^a]L_i(y))_{a=1}^k\) with \(\|y\|_p=1,\ y\ge0\). Choose one vector per block, multiply its \(a\)-th coordinate by \(t_i^a\), and maximize the first line of (3) subject to \(t_i\ge0,\ \sum t_i^p=1\). This is exact by block normalization, including zero blocks. In the short range one may replace each set by its convex hull, since no base index repeats and the objective is separately affine. For (4) the simplex formula simplifies to
\[
 \sigma_1(R(X))=\max_{m\in\Delta}
     \left(f_{R(B)}(m)+\sum_i m_i^k \sigma_1(R(H_i))\right).          \tag{5}
\]
For rooted \(\rho_H\), let \(G_{iu}\) denote the second line of (3) or (4). The exact value is
\[
                 \inf_{x>0}\max_{iu} G_{iu}(x)/x_{iu}^h.             \tag{6}
\]
Comparison proves one direction and perturbed Perron vectors give the other. The following finite version also evaluates \(Z\) and recovers the vectors. It avoids any assumption of constant coordinates within a nonregular child.

**Theorem 2 (finite ordered-root formula).** Use \(G\) from (3), (4), the score formula or the gradient of the corresponding scalar form divided by \(k\). In the following prescription the only algebraic root operation is the ordered list of distinct real roots of a univariate polynomial. All other operations are arithmetic, determinants, sign tests, finite selections and sorting. This is the sense of algebraic closed form used here. It gives the entire real \(H\)- and \(Z\)-value sets, their radii, and a normalized vector at any algebraic value in the sets. It does not assert a formula by radicals.

For either \(b_i=x_i^h\) or \(b_i=x_i\) form
\[
 G_0(\lambda,x)=\left(\sum_i x_i^2-1\right)^2+
                    \sum_i(G_i(x)-\lambda b_i)^2.
\]
To require nonnegativity add \(\sum_i(x_i-y_i^2)^2\). Use \(X\) for all variables except \(\lambda\), \(N\) for their number, \(D\) any even integer greater than the \(X\)-degree of \(G_0\), and \(t\) a formal parameter. In the basis \(X^\alpha,\ 0\le\alpha_j<D-1\), reduce products by
\[
 X_j^{D-1}\longmapsto-\frac{\partial_j G_0}{Dt^2}.
\]
Write \(m_a\) for the matrix of multiplication by \(a\) after reduction and put
\[
 B(u)_{\alpha\beta}=\operatorname{Tr} m_{uX^{\alpha+\beta}},\qquad
 u=t-G_0,\qquad
 N_+(\lambda)=\tfrac12\big(\operatorname{sig}_{0+} B(u^2)
                                +\operatorname{sig}_{0+} B(u)\big). \tag{7}
\]
For each characteristic polynomial coefficient take the sign of the **lowest** nonvanishing Laurent coefficient in \(t\) after substituting \(\lambda\), or zero if absent. Compute the number of sign variations for the characteristic polynomial and subtract the number for its reflection in the origin, omitting zero coefficients. This defines \(\operatorname{sig}_{0+}\).

Cut the real line at the roots of **all** nonzero Laurent coefficient polynomials in \(\lambda\) from these two determinants. Keep exactly the points and intervening intervals with \(N_+>0\), testing one sample per cell. The radius is the largest absolute retained endpoint, including isolated points. For \(\rho_H\) one may use the nonnegative system. To recover vectors, fix the chosen value, add \((x_1-s)^2\) and apply the same construction with parameter \(s\). Choose the least feasible \(s\), pin the coordinate, and continue. Retaining every feasible choice instead describes the entire vector fiber. The same prescription with \((f_B(x)-s)^2\) and the appropriate norm equation gives the Lagrangian and the integer-\(p\) maxima in (1).

*Proof.* The critical equations of \(G_0+t^2\sum_j X_j^D\) are precisely the reductions. Total degree strictly drops. Two competing pure powers in different variables can both be replaced, giving the common product of their replacements before further reduction. Induction on degree thus gives a unique normal form, killing the ideal of the equations and fixing each basis monomial. The quotient has dimension \((D-1)^N\), also at exceptional parameter values for every \(t>0\).

For clarity, the trace-form argument counts distinct real points, including multiple roots. Over \(\mathbb C\) simultaneously triangularize the commuting multiplication matrices, by successively taking common eigenspaces and quotients. Their joint diagonal entries are evaluations at solutions since the relations hold. Every solution occurs, as evaluation is a common left eigenvector and a polynomial separating a missing point from the finite diagonal list would give a nilpotent multiplication matrix taking value one there. Thus the trace pairing is the sum of evaluation pairings weighted by the positive integer multiplicity and \(u\) at each point. Polynomial interpolation makes evaluations independent, with conjugate values paired over \(\mathbb R\). A real point contributes the sign of \(u\), a nonreal pair contributes zero signature since the real part of a nonzero complex square form is split. This proves (7) counts precisely the real critical points with \(G_0<t\) for sufficiently small positive \(t\). For a real symmetric matrix the variation rule is exact by Descartes' rule on the polynomial and its reflection, since all roots are real and the two variation counts sum to at most the degree after removing zero roots.

At feasibility the perturbed global minimum is \(O(t^2)<t\) by testing a fixed solution. At infeasibility the unperturbed sum of squares has positive minimum, by coercivity from the norm and auxiliary squares. Thus (7) is a feasibility test. All signs are constant on the stated cells. The projected feasible set is compact by normalization and boundedness of the eigenvalue equations, so a nonempty set has extremal points in the list. Coordinate pinning preserves the argument. \(\square\)

This formula is deliberately finite even when the eigenvectors are not isolated. Its matrix size limits practical use. The next sections give smaller expressions that expose the graph structure.

## 3. Intervals, periodic words and the two normalizations

**Theorem 3 (interval formulas).** On \(I(qd+1,d)\) take \(n=qd+1,\ d\ge1\) and indices modulo \(n\). The rooted polynomials and row sums are as follows, with \([d]=\{1,\ldots,d\}\), \(s_j=a_1+\cdots+a_j\).

| Array | \(G_i(x)\) | \(r=G_i(\mathbf1)\) |
|---|---|---|
| \(P_k\) | \(\sum_{a\in[d]^h}\prod_{j=1}^h x_{i+s_j}\) | \(d^h\) |
| \(T_k\) | \(e_h(x_{i+1},\dots,x_{i+d})\) | \(\binom dh\) |
| \(R_{q,k}\), \(k\le q\) | path sum restricted by \(\sum_j(d-a_j)\le d-1\) | \(\binom{d+h-1}h\) |
| \(S_{q,k}\) | \((x_i+q\sum_{a=1}^d x_{i+a})^h\) | \(n^h\) |

Both the rooted and the symmetrized \(H\)-radii are \(r\), and \(\mathbf1\) is a Perron vector. When \(r>0\) it is the unique positive ray. Both have the \(Z\)-pair
\[
                    (r\,n^{(1-h)/2},\ n^{-1/2}\mathbf1).            \tag{8}
\]
The full real spectra are given by (7) with the displayed polynomials, or their averaged gradients as in (1). For the rooted simplex, (8) gives \(\rho_Z^+\) for **every** order, and for the rooted path it gives \(\rho_Z^+\) also at cubic order. In the monomial cases \(P_k,\ d=1\) and \(T_k,\ d=h\), it gives the full absolute \(Z\)-radius.

*Proof.* The path and score formulas are immediate. The flag description uses [Pillar 5, Theorem 2.1](../astra_datg5_dowker_nerve_equivariant_topology_allq/report.md). For a short path the remaining displacement is \(n-s_h\), reachable in \(q+1-h\) steps just when \(n-s_h\le(q+1-h)d\). This is exactly the deficit test, counted by weak compositions. Rotation makes every row sum constant also after symmetrization, since the total sum is unchanged. The dependency graph contains step one for each nonzero array, including the return array by taking one step of size one and all others \(d\). The claims about \(H\) and (8) follow.

For \(T_k\) and a nonnegative \(Z\)-pair of positive value, consecutive equations give
\[
 \lambda(x_i-x_{i+1})=e_{h-1}(x_{i+2},\ldots,x_{i+d})
                         (x_{i+1}-x_{i+d+1}).
\]
The resulting convex combination for \(x_{i+1}\) gives positive weight to \(x_i\), so a maximum propagates backwards. If \(h>d\) the tensor vanishes.

For the cubic path put \(U_i=\sum_{a=1}^d x_{i+a}\), \(y_i=x_i U_i\), so \(\lambda x_i=\sum_{a=1}^d y_{i+a}\). Assume \(\lambda>0,\ x\ge0\), and take \(x_i=M_0=\max x\). Then \(\lambda M_0\le d M_0 U_i\). For \(1\le a\le d\),
\[
 \lambda x_{i-a}\ge M_0 U_i+M_0\sum_{b=1}^{a-1}x_{i-b},
 \qquad x_{i-a}\ge \frac{M_0}{d}(1+M_0/\lambda)^{a-1}.
\]
The second inequality follows inductively. At \(a=d\) it implies \(M_0\le\lambda\) for \(d\ge2\), since \(2^{d-1}\ge d\). Write \(\Delta_i=x_{i-1}-x_i\). Multiply \(\lambda\Delta_i=y_i-y_{i+d}\) by \(2y_i\), sum, and use cyclicity to obtain
\[
 \begin{split}
 \sum_i(\lambda+U_i)\Delta_i^2
 &=\sum_i x_i^2(x_{i+d+1}-x_{i+1})\\
 &\le\sum_i(x_i^3-x_i^2x_{i+1})
 =\frac13\sum_i(2x_i+x_{i+1})(x_i-x_{i+1})^2 .
 \end{split}                                                       \tag{9}
\]
The inequality is Young's inequality summed over a shift. The last expression is strictly less than \(M_0\sum_i\Delta_i^2\) for a nonconstant vector, a contradiction.

In either monomial case \(G_i=\prod_{a=1}^h x_{i+a}\). A nonzero eigenvalue forbids a zero coordinate by backward propagation. For \(H\), comparison at a maximum and minimum gives modulus one and equal coordinate moduli by propagation. For \(Z,\ h>1\), take logarithms of absolute values. The circulant \(\sum_{j=1}^h U^j-I\), with \(U\) the forward shift, is invertible. A unit root of \(\sum_{j=1}^h z^j=1\) would give \(2z=1+z^{h+1}\), forcing \(z=1\), which fails. The log equation therefore has only the constant solution for each right hand side that is constant. This proves the radius claim, including the remaining \(d=1\) case of (9). For \(h=1\) the cyclic shift gives the same conclusion directly. \(\square\)

**Signs and the rest of the spectrum.** In the monomial cases the nonzero complex homogeneous eigenvalues are exactly the \(n\)-th roots of unity. Multiplying all equations gives necessity. For sufficiency the real operator \(\sum_{j=1}^h U^j-hI\) has kernel the constants by the maximum principle and image the sum-zero space. Solve the argument equations after adding integer multiples of \(2\pi\) so their sum is zero. To obtain the real \(H\) signs, include \((-1)^b,\ b=0,1\), exactly when
\[
 \left(\sum_{j=1}^h U^j-hI\right)s=b\mathbf1\pmod 2
\]
is consistent, taking coordinates proportional to \((-1)^{s_i}\). For real \(Z\) replace \(hI\) by \(I\) and multiply the sign by \(n^{(1-h)/2}\). Zero occurs exactly for \(h\ge2\), as witnessed by a coordinate vector. In nonmonomial \(P_k\) with \(d>1\) and nonzero \(T_k\) with \(d>h\), the only homogeneous eigenvalue on the spectral circle is \(r\). Equality in maximum comparison forces constant moduli and phase agreement in each row. Vary the last step by one, or exchange adjacent entries of an \(h\)-subset, to get constant phases by rotation. At order two the full complex spectrum for both arrays is \(\sum_{a=1}^d z^a\) for \(z^n=1\), with its real members giving the real equations.

There is a smaller input for the rooted \(Z\) calculation at nonzero value. For \(h>1\) write the first two rows of the table as \(f(x_{i+1},\ldots,x_{i+b})\), with \(b=hd\) or \(b=d\), respectively. For each \(\epsilon=\pm1\) define
\[
 T_\epsilon(y)=(\epsilon f(y),y_1,\ldots,y_{b-1}).
\]
Take nonzero fixed points of \(T_\epsilon^n\). Read the first coordinate successively over \(n\) steps in decreasing vertex order to obtain \(a\). Then all nonzero real values are exactly \(\epsilon\|a\|_2^{1-h}\). Indeed the shift enforces precisely \(G(a)=\epsilon a\), and rescaling a unit eigenvector by \(|\lambda|^{-1/(h-1)}\) gives such a word. This remains true when the window wraps more than once. Formula (7) avoids having to assume that the periodic points form a finite set.

**Why distinguish (8) from the symmetric \(Z\)-radius?** On \(C_L\), a single consecutive \(k\)-set with equal unit-norm coordinates on its vertices gives \(f_{P_k}\ge k^{-k/2}\). Thus if \(L^{k-2}>k^k,\ k>2,\ L>k\), this beats (8) for the symmetric problem. One can take \(L=q+1\) whenever the inequality holds. The rooted monomial radius is still exactly (8). For the other interval extreme, \(P_q(C_{q+1})\) has polynomial \(e_q\), so its symmetric \(Z\)-radius is \((q+1)^{1-q/2}\) by equalization.

## 4. From the matrix to the hypergraph

**Theorem 4 (spectral and Lagrangian bounds).** Let \(P=P_k\). For every \(k\ge2\),
\[
 \delta^h\le\rho(A)^h\le\rho_H(P)\le\sigma_k(P)
 \le n^{k/2-1}\sigma_2(P)\le n^h\Lambda_k,\qquad
 \rho_Z(P)\le\sigma_2(P).                                           \tag{10}
\]
The comparisons from \(\rho_H\) to the polynomial maxima and the \(Z\) comparison hold for every nonnegative array. For \(2\le k\le q\) let \(c_k\) be the clique number of the graph joining pairs occurring together in an edge of \(P_k\), and \(\omega\) the clique number of the undirected adjacency graph of \(D\). Then
\[
 \frac{\binom{\omega}{k}}{\omega^k}=\tau_k\le\Lambda_k
 \le\frac{\binom{c_k}{k}}{c_k^k}\le\frac{\binom nk}{n^k}<\frac1{k!}. \tag{11}
\]
More precisely \(f_{T_k}(w)\le f_{P_k}(w)\le e_k(w)\). For \(U=P_k,T_k,R_{q,k}\), edge count \(m_U\), and \(p\ge1\),
\[
 \frac{m_U}{n^{k/p}}\le\sigma_p(U)
   \le m_U^{\,1-1/p}\sigma_1(U)^{1/p}                               \tag{12}
\]
with zero interpreted separately. All bounds in (11) and (12) can be attained before the strict factorial relaxation. The uniform transitive tournament attains the universal finite-order upper bounds. At \(2\le k<n\), equality in \(f_{P_k}(w)\le\binom nk/n^k\) requires uniform weights and a spanning path on each \(k\)-set, and those conditions suffice.

*Proof.* For the second inequality of (10) take a strong component attaining positive matrix radius \(\rho\), with positive matrix Perron vector \(a\). Restricting to this component can only decrease the tensor radius. Its rooted \(P_k\) dependency graph is strong since every arc extends. Let \(x>0\) be the tensor Perron vector and \(\lambda\) its value. Use the stationary chain with transitions \(K_{ij}=A_{ij}a_j/(\rho a_i)\). Given root \(i\), compare its next \(h\) letters with the probability assigning each allowed continuation mass \(\prod_{t=1}^h x_{i_t}/(\lambda x_i^h)\). The relative entropy averaged over the stationary start is exactly
\[
                          \log\lambda-h\log\rho .
\]
Indeed the \(a\)-terms telescope and all \(x\)-terms cancel by stationarity. Nonnegativity follows by \(\log u\le u-1\). On a strong graph equality holds precisely when
\[
              \prod_{t=1}^h x_{i_t}/x_{i_0}^h=a_{i_h}/a_{i_0}
                     \quad\text{on every allowed word}.             \tag{13}
\]
This is the path-law specialization of the occupation-measure viewpoint of [Friedland and Gaubert](https://arxiv.org/abs/1804.00204). When \(\rho=0\) the lower bound needs no argument. The bound by minimum degree is immediate by iteration. Test \(f\) on a nonnegative \(H\)-vector normalized in \(\ell^k\) and bound \(|f(x)|\) on a unit \(Z\)-vector by \(f(|x|)\). The rest of (10) is norm comparison.

For (11) the unique-order observation in §1 gives the elementary symmetric bound. This retains the loss from ties in the linear-extension argument of [Pillar 14, Theorem 13](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md), here for open chains. In a maximizing law of least support two positive coordinates never occur on a pair missing from the shadow. At fixed sum their contribution is affine, so an endpoint is at least as good. The support is therefore a clique, and the maximum of \(e_k\) on \(s\) coordinates is \(\binom sk/s^k\). Indeed averaging two entries increases their product and leaves the linear term fixed, with coefficient \(e_{k-2}\) on the other entries. This proves strict equalization at a positive maximum unless all entries agree, including comparisons with a zero coordinate. The bound increases with \(s\) once \(s\ge k\). For flags, every \(k\)-subset of an underlying clique is a transitive tournament by freeness, proving the reverse inequality for \(\tau_k\). Finally sum the \(m_U\) monomials using Hölder and apply the simplex bound to \(x^{[p]}\), obtaining (12). \(\square\)

In particular \((\delta/n)^h\le\Lambda_k\). Equality in the uniform path count \(f_{P_k}(\mathbf1/n)\ge(\delta/n)^h\) for \(\delta>0\) forces constant outdegree, since each first step has at least \(\delta^{h-1}\) extensions. The \(H\)-lower bound in (10) is sharp on every interval. For the interval flag Lagrangian, (11) is explicit. Whenever the underlying cliques are transitive, their size is at most \(d+1\) by looking at the first vertex, and an interval of that size attains it. This holds whenever the cutoff forbids triangles in the directed sense, since a shortest cycle in a tournament is a triangle. At the remaining cutoff the short range consists only of pairs and the underlying interval graph is complete. The chain through the norm comparisons is simultaneously tight on \(C_{q+1}\) at \(k=q\). For flags the graph degree alone gives no positive lower bound at \(k>2\), as independent cyclic layers of arbitrary width show. All their flag tensors of these orders vanish.

## 5. What the spectra distinguish

The [Hodge collision in Pillar 1, §8](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) and the [magnitude collision in Pillar 13, §4](../astra_datg13_directed_persistance_magnitude_homology_and_spectral_sequences_allq/report.md) concern different invariants. We now keep the entire characteristic polynomial of adjacency fixed. By [Pillar 14, §6.2](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md) its roots with normalized multiplicities give the finite Brown measure.

**Theorem 5 (one pair separates several orders).** Fix \(L>q,\ e\ge2,\ N=2e\). Around a directed \(L\)-cycle put in every cell either

* an out-star of \(e\) arcs with \(e-1\) additional isolates, or
* a directed matching of \(e\) arcs.

Call the two substitutions \(X_*,X_=\), respectively. Both are strong of girth \(L\), and for either adjacency
\[
             \det(I-zA)=1-\big[z(N+ez)\big]^L.                      \tag{14}
\]
The star has strictly larger rooted \(H\)-radius for **every** \(P_k,\ k\ge3\), and strictly larger rooted \(H,\ Z^+\) and absolute \(Z\) radii for \(T_3\). For both \(T_3\) and every \(P_k,\ 2\le k\le L\), it has strictly larger \(\sigma_p\) for all \(p\ge2\). The absolute rooted \(Z\) separation ratio for \(T_3\) is unbounded. The cubic diagnostic exists also when \(q=2\), since these graphs have no directed cycle shorter than three and the cubic flag is defined independently of the short range.

*Proof of cospectrality.* Every vertex can travel around the base to any other cell or back to its own. The internal adjacency \(H\) satisfies \(H^2=0\). Remove the diagonal blocks \(I-zH\), of determinant one, by left multiplication with \(I+zH\). The remaining joins have rank one per cell. The identity \(\det(I-UV)=\det(I-VU)\) reduces the determinant to a weighted cyclic shift with weight \(z\mathbf1^\top(I+zH)\mathbf1=z(N+ez)\). This gives (14).

### 5.1. The cubic flag, including signed vectors

Use \(t=1,e\) for the number of sources, \(d_j\) for internal outdegrees, all nonzero ones \(e/t\), and \(D_2=\sum_j d_j^2=e^2/t\). In cell \(i\) put \(S_i=\sum_j x_{ij}\) and \(T_i=\sum_{j\to l}x_{ij}x_{il}\) over internal arcs. A transitive triple must use two cells. Its rooted polynomial at \(ij\) is
\[
                 T_{i+1}+S_{i+1}\sum_{j\to l}x_{il}.                \tag{15}
\]
Give nonsources value one and sources value \(c\). This is an \(H\)-vector with
\[
                \rho_H=e c,\qquad c^3-2c=N/t-1,\quad c>\sqrt2.
\]
Indeed the nonsource equation gives \(ec\) and the source equation is \(ec^3=ec+(e/t)(N-t+tc)\). The root is unique in the displayed interval and strictly larger for the star. Positive comparison proves the assertion even without an irreducibility check.

For any real \(Z\)-pair of nonzero value, all nonsources in cell \(i\) have a common value \(b_i\). Then
\[
 \lambda b_i=b_{i+1}\sum_j d_j x_{i+1,j},\qquad
 x_{ij}=b_i(1+d_j S_{i+1}/\lambda).
\]
A zero \(b_i\) propagates backwards and gives the zero vector. Multiply the first equations around the cycle and use Cauchy and AM–GM to obtain
\[
 |\lambda|^2\le D_2/L.
\]
A cell-constant profile, meaning the same vector in every cell, with entries \(1+r d_j,\ r=\sqrt{N/D_2}\), solves (15) before normalization with value \(e+rD_2\). Hence
\[
 \frac{D_2+e\sqrt{D_2/N}}{2L}=(\rho_Z^+)^2
               \ \le\ \rho_Z^2\ \le D_2/L.                          \tag{16}
\]
Already the exhibited lower bound at the star exceeds the signed upper bound at the matching, since \(e^2+e^2/\sqrt{2e}>2e\). Their ratio in squared radii is at least \(e/2\).

To prove the equality on the left of (16), take a nonnegative pair with positive value. Set \(B_i=b_i/\lambda,\ r_i=S_{i+1}/\lambda\), both positive. The backwards recurrence is
\[
 (B_i,r_i)=\big(B_{i+1}^2(e+D_2 r_{i+1}),\ B_{i+1}(N+e r_{i+1})\big).
\]
The map is strictly increasing in both variables. Two different points of a periodic orbit cannot be comparable, since iterating the shift between them would cycle a strict inequality. In log coordinates every nonzero difference \((u,v)\) between orbit points therefore has opposite signs. Its image difference is \((2u+\alpha v,u+\beta v)\) with \(0<\alpha,\beta<1\) by the mean value theorem. Let \(M_1>0\) be the largest absolute coordinate difference. If \(|u|=M_1\), then \(|2u+\alpha v|>M_1\). Otherwise every image has \(|u+\beta v|<M_1\) by the opposite signs, also impossible since the map permutes the orbit. Thus the profile is constant and \(r^2D_2=N\), as claimed.

### 5.2. All rooted path orders

The following calculation avoids repeated high-degree elimination. Given a common cell profile with nonsources one and sources \(c=1+u/t\), put
\[
 S=N+u,\quad T=ec,\qquad F_j=[z^j]\,(1-Sz-Tz^2)^{-1},\qquad
 R_j=F_j/F_{j-1}\quad(j\ge1).
\]
A nonsource must leave immediately. A source may use one internal edge first. By (3),
\[
 \lambda=F_h,\qquad (c^h-1)F_h=(e/t)F_{h-1},
 \qquad u B(c)R_h=e,\quad B(c)=\sum_{a=0}^{h-1}c^a.                \tag{17}
\]
Positive comparison again proves that this is the radius. We prove strict increase as \(1/t\) moves from \(1/e\) to \(1\), for \(h\ge2\).

Interpolate \(c=1+\theta u,\ 1/e\le\theta\le1\). There is a root in \(0<u\le e/(hN)\) by the endpoint values of (17). On this rectangle \(c\le1+1/(2h)\le3/2,\ T/S^2\le3/16\). From \(R_1=S,\ R_j=S+T/R_{j-1}\), induction gives
\[
 R_j\ge S,\quad 0<\partial_S R_j\le1,\quad 0\le\partial_T R_j\le1/S .
\]
Indeed the two derivative corrections are \(T R_{j-1,S}/R_{j-1}^2\) subtracted from one and \(T R_{j-1,T}/R_{j-1}^2\) subtracted from \(1/R_{j-1}\). Thus \(L(u,T)=u B(T/e)R_h\) increases strictly in each variable at positive \(u\). As \(\theta\) increases, the unique solution \(u\) decreases and \(T=e(1+\theta u)\) increases. Indeed, fixing \(u\) would increase \(L\), while decreasing both variables would decrease it. On the solution curve,
\[
                  u\le e/(hS),\qquad c^h=1+e\theta/R_h\le3/2.
\]

Write \(F=F_h\), \(C_j=[z^j]\,(1-Sz-Tz^2)^{-2}\). Then \(K=F_S/F_T=C_{h-1}/C_{h-2}\). Differentiating the generating series in \(z\) gives
\(j C_j=(j+1)S C_{j-1}+(j+2)T C_{j-2}\), with negative indices zero. Using this once more for \(C_{j-1}\) yields \(K\le S h(1+T/S^2)/(h-1)\). Pairing exponents \(a,h-1-a\) in \(B\), the larger weight is at most \(3/2\) times the smaller, so their weighted mean exponent is at most \(3(h-1)/5\). Hence \(B'/B\le3(h-1)/5\). Along \(L=e\),
\[
 K\frac{L_T}{L_u}
 \le K u\left(\frac{3(h-1)}{5e}+\frac1{S^2}\right)
 \le \frac{19}{16}\left(\frac35+\frac18\right)<1
\]
since \(e/S^2\le1/8\). Consequently \(dF/dT=F_T(1-K L_T/L_u)>0\). This proves the strict all-order conclusion, including walks that revisit cells.

### 5.3. Symmetrization preserves a separation

At fixed cell \(\ell^p\)-norm, the matching maximizes both \(S_i\) and \(T_i\) at a uniform vector, by Hölder and \(2ab\le a^2+b^2\) followed by the \(\ell^2,\ell^p\) comparison. By (3) its global maximizer may therefore be chosen cellwise uniform. Transplant it to the star, preserving both sums. For paths the polynomial sums over runs of lengths one and two, contributing \(S_i,T_i\) respectively. A positive monomial containing only \(S\)'s can be shortened by one cell, replacing its first singleton by a doubleton and discarding its last singleton, yielding a positive monomial with a \(T\). For \(T_3\) every monomial already has a doubleton. Thus there is an active cell with strictly positive derivative in \(T_i\). Increase its star center and decrease an isolate by the same infinitesimal amount, renormalizing the cell. The norm and \(S_i\) have zero first variation, while \(T_i\) increases to first order. This proves strictness. \(\square\)

**Failure of scalar substitution.** The two children have zero \(P_k,T_k\) for \(k\ge3\) and the same adjacency spectrum. Even the full lists of child path and flag **Lagrangians** do not determine the composite rooted radii. Both children have order-two Lagrangian \(1/4\) by (11) and all higher ones zero. Their composite Lagrangians also agree, since \(S_i\) fixed permits \(T_i=S_i^2/4\) in either child, simultaneously optimizing all runs. To see why a *single order* cannot determine its substituted Lagrangian, replace all children by edgeless sets of the same size. Their cubic data still vanish but the cubic flag polynomial of the composite now vanishes too, whereas (15) gave a positive one. These distinctions explain the joint input of (3).

## 6. Blindness at infinitely many orders

**Theorem 6 (cyclic fibers).** Let \(Y(m)\) be a directed \(L\)-cycle of independent cells of positive sizes \(m_i\), \(L>q\), and \(P=\prod_i m_i\). Then for every \(h\ge1\)
\[
             \rho_H(P_{h+1}(Y))=P^{h/L}.                            \tag{18}
\]
For \(h>1\), write \((Ua)_i=a_{i+1}\) and
\[
 z=\left(I-\sum_{j=1}^h U^j\right)^{-1}\log m,\qquad
 \rho_Z(P_{h+1}(Y))=\rho_Z^+(P_{h+1}(Y))
          =\left(\sum_i e^{2z_i}/m_i\right)^{-(h-1)/2}.             \tag{19}
\]
Here exponentials of rational linear combinations of \(\log m_i\) denote positive rational powers. In particular the formulas only require algebraic roots.

*Proof.* A nonnegative Perron profile with entry \(a_i\) in a cell obeys \(\lambda a_i^h=\prod_{j=1}^h m_{i+j}a_{i+j}\). Products give (18). Explicitly solve
\[
 (hI-\sum_{j=1}^h U^j)\log a
       =\sum_{j=1}^h U^j\log m-(h/L)(\log P)\mathbf1
\]
on the sum-zero hyperplane, where the kernel argument of §3 gives invertibility. This constructs a positive vector. For nonzero real \(Z\)-value every cell is constant by its common row. A zero propagates backwards. Setting \(b_i=m_i|a_i|/|\lambda|^{1/(h-1)}\) gives \(b_i=m_i\prod_{j=1}^h b_{i+j}\). The invertibility in §3 yields \(\log b=z\), and normalization gives (19). Taking positive signs realizes it. \(\square\)

**A simultaneous collision.** Repeat the triples \((1,5,8)\) and \((2,2,10)\) each \(J\) times with \(L=3J>q\). These seeds come from [Pillar 14, Theorem 11](../astra_datg14_graph_cstar_algebras_kms_and_free_prob_allq/report.md). Repetition makes the cubic \(Z\)-value coincide as well. Both orders are \(14J\), both products \(40^J\), so the characteristic polynomial is \(s^{14J-L}(s^L-40^J)\) by the independent-cell calculation there. Both graphs are strong. All rooted path \(H\)-radii agree. For \(h=2\), \(b_i=\sqrt{m_i/40}\) solves the recurrence, giving \(\rho_Z^2=40/(3J)\). All higher flag arrays vanish, since three distinct cells never form a transitive triple.

Use the cell game of [Pillar 15, (2)](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md) and the positive equalizer recurrence of Pillar 14, §6.2. With \(a_i=1/m_i\) it is \(x_{i+1}=(1-a_i x_i)/q\), \(v=1/\sum x_i\). The unique periodic solution repeats after three steps by uniqueness under a shift. Iterating three times and summing gives
\[
 \frac{q}{J}\left(1+\frac1{40q^3}\right)\frac1v
 =3-\frac{a_1+a_2+a_3}{q}+\frac{14}{40q^2}.                        \tag{20}
\]
The reciprocal sums differ by \(9/40\), so the first graph has strictly larger value. This is loss of information about the value within the free class. Neither graph violates CH.

## 7. A sharp path inequality for the weighted game

A stationary path law controls a different part of the problem from a stationary comparison for every prescribed channel. The latter restriction has explicit obstructions in [Pillar 8, §8](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) and [Pillar 21, §3](../astra_datg21_channel_entropy_renyi_information_allq/report.md). Here the channel is chosen from an optimizing weight, and only the probability of an open path is tested.

Let \(\mathcal C(D)\) be the convex hull of uniform laws on simple directed cycles. For a sinkless graph set
\[
 \Lambda_k^\circ=\max_{\pi\in\mathcal C(D)} f_{P_k}(\pi),\qquad a=1/g.
\]
Every stationary vertex law of an arc chain lies in \(\mathcal C(D)\). Indeed the stationary edge flow is balanced, so subtract the minimum flow on a positive cycle until no edge remains. Each subtraction kills at least one edge and its removed mass times the uniform cycle law gives the corresponding vertex contribution. In particular \(\pi_i\le a\).

**Theorem 7 (path mass at an optimal score).** Suppose \(D\) is sinkless, \(g>q,\ v\ge1\). Then for every \(h=k-1\ge1\),
\[
 \boxed{\displaystyle
 \left(\frac{v-1/g}{q}\right)^h\le \Lambda_k^\circ\le\Lambda_k,\qquad
 \Lambda_k^\circ\le
       \min\{\sigma_2(P_k)g^{-k/2},\,\sigma_k(P_k)g^{-h}\}.}          \tag{21}
\]
If the first bound holds with equality against \(\Lambda_k\) for \(2\le k\le q\), then \(v=1,\ g=q+1\) and a terminal strong component is a bare \(C_{q+1}\). For strong graphs this forces \(D=C_{q+1}\), and equality does occur there for \(k=q\).

For any graph, including one with a sink, \(v\ge(1+q\delta)/n\). A sink gives \(v\le1\). Thus on sinkless graphs any one of the upper tests for \(\Lambda_k^\circ\) at level \(((1-1/g)/q)^h\) proves weighted CH. If the test is strict, \(v<1\).

### 7.1. The entropy estimate and the equality cost

We need the following precise scalar estimate. If \(\pi\) is a probability with \(\max\pi_i\le a\le1/3,\ v\ge1\) and \(w\) is a probability positive on \(\operatorname{supp}\pi\), then
\[
 \sum_{\pi_i>0}\pi_i\log\frac{w_i}{\pi_i(v-w_i)}
                   \le-\log(v-a).                                  \tag{22}
\]
Equality requires \(w=\pi\) and \(\pi_i=a\) at every positive coordinate.

*Proof.* Maximize the left side in \(w\). Monotonicity puts the full mass on \(\operatorname{supp}\pi\). There is an interior maximum there. A missing coordinate costs an unbounded negative term away from vertices, and near a vertex \(i\) even at \(v=1\) the expression is at most \((1-2\pi_i)\log(1-w_i)+O(1)\). The multiplier equation is \(\pi_i\propto w_i(v-w_i)\), extending the odds calculation of [Pillar 8, (29)](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). If \(w_i\ge v/2\), then
\(\sum_{j\ne i}w_j(v-w_j)<v(1-w_i)\le v(v-w_i)\), forcing \(\pi_i>w_i/(w_i+v)\ge1/3\). Hence \(w_i<v/2\) at the maximum.

Set \(t_i=w_i/\pi_i\) on the positive support of \(\pi\). On \(t>0\) the function
\[
 \phi(t)=
 \begin{cases}
 \log(t/(v-at)),&t\le v/(2a),\\
 \log(2t/v),&t\ge v/(2a)
 \end{cases}
\]
is strictly concave. The branches meet continuously with a downward jump in slope from \(4a/v\) to \(2a/v\). The first has second derivative \(-1/t^2+a^2/(v-at)^2\le0\). At the maximum each summand before weighting is \(\log(t_i/(v-\pi_i t_i))\le\phi(t_i)\) by the two caps on \(w_i\). Jensen gives \(\phi(1)=-\log(v-a)\). Equality requires \(t_i=1\) throughout and then \(\pi_i=a\). \(\square\)

*Proof of Theorem 7.* Take a maximizing \(w\). It cannot be a point mass at \(j\), since all other vertices would have to send to \(j\), contrary to an exit of \(j\) and orientation. Thus
\[
 y_i=(Aw)_i\ge(v-w_i)/q>0,\qquad K_{ij}=A_{ij}w_j/y_i
\]
defines a stochastic matrix. Choose a stationary law \(\pi\). It is supported where \(w>0\). With \(H\) denoting Shannon entropy and \(D_{\rm KL}\) relative entropy, the one-step mutual information satisfies
\[
 \mathcal I=H(\pi)-\sum_i\pi_i H(K_i)
       =\sum_{\pi_i>0}\pi_i\log\frac{w_i}{\pi_i y_i}
       \le\log\frac{q}{v-a}                                         \tag{23}
\]
by stationarity, the score floor and (22). The law \(\mathsf P\) of \(k\) consecutive stationary letters has relative entropy \(h\mathcal I\) against \(\pi^{\otimes k}\), by expanding the product of transitions. It is supported on the event \(E\) of a directed walk. Conditioning the product law gives the exact identity
\[
 \log f_{P_k}(\pi)
   =-h\mathcal I+D_{\rm KL}(\mathsf P\,\|\,\pi^{\otimes k}(\cdot\mid E)).
                                                                         \tag{24}
\]
This proves the first assertion, with no restriction on walk length. The other bounds follow from \(\sum\pi_i^p\le g^{1-p}\) and homogeneity.

Equality against \(\Lambda_k\) forces equality in (22), so \(w=\pi\) is uniform on \(g\) vertices. This stationary support contains a cycle, necessarily using all its vertices, with no chords by girth. Binding of the rows there gives \(v=(1+q)/g\), so \(v=1\) and \(g=q+1\). Index the cycle cyclically. If \(i\to x\) leaves it, the score at \(x\) requires at least two cycle successors. Closing along the cycle shows that only \(i+1,i+2\) are possible. In particular both occur. Replace \(i+1\) by \(x\) in the cycle. Its \(k\) consecutive \(k\)-words containing \(x\) each contribute \(g^{1-k}\) to the derivative at \(x\) of \(f_{P_k}\) at \(w\). The additional word \(x,i+1,\ldots,i+k-1\) contributes once more. Each cycle coordinate has derivative exactly \(k g^{1-k}\). Transferring a small mass to \(x\) contradicts maximality. Hence the cycle is terminal. On \(C_{q+1}\) at \(k=q\) the form is \(e_q\), giving the claimed equality. \(\square\)

### 7.2. A strictly stronger family than the quadratic test

Each of the following suffices, for any one \(2\le k\le q\).
\[
 \Lambda_k\le ((1-1/g)/q)^h,\qquad
 \frac{\binom{c_k}k}{c_k^k}\le ((1-1/g)/q)^h,\qquad
 \sigma_p(P_k)\le g^{k(1-1/p)}((1-1/g)/q)^h\quad(p\ge1).            \tag{25}
\]
The last implication is the norm argument in (21). In particular \(c_q\le q+1\) suffices. A homomorphism into the directed \((q+1)\)-cycle also suffices by pushing weights forward and comparing path events. One can use arbitrary deleted joins and arbitrary unequal independent fibers.

The disjunction over orders strictly extends the \(k=2\) Lagrangian criterion at every cutoff admitting a higher order. For \(L\ge3q+1\), add \(0\to2\) to \(C_L\). This strong graph has girth \(L-1\). Every \(q\)-word advances at most \(q\) steps cyclically, so its pair shadow lies in the undirected \(q\)-th power of the cycle. In a clique, fix a point and lift all others to \([-q,q]\) about it. The extreme lifts have distance at most \(q\), since the other way around has length at least \(L-2q>q\). Thus \(c_q\le q+1\). Yet \(\Lambda_2\ge1/3>(1-1/g)/q\) for \(q>2\), by the transitive triple. This is a comparison with the quadratic member of (25), without any assertion of dominance over arbitrary matrix algorithms or the exact minimax test.

**What the sharp constant does not do.** For \(I(qd+1,d)\) with \(d>1\), the uniform law already gives \(\Lambda_k\ge(d/n)^h>(q+1)^{-h}\). This is a genuine limit of the threshold in (25). The next certificate covers these intervals.

### 7.3. A rooted spectral consequence

For a law \(\pi\), multiply each path entry by the product of its **nonroot** probabilities, writing \(P_k[\pi]\) for the result. The very same law as in (23) satisfies
\[
 \left(\frac{v-1/g}{q}\right)^h
 \le e^{-h\mathcal I}\le \rho_H(P_k[\pi])
 \le g^{-h}\rho_H(P_k) \qquad (v\ge1).                             \tag{25a}
\]
Indeed use a positive Perron vector \(x\) for \(P_k[\pi]+\epsilon\mathbf1^{\otimes k}\) with value \(\lambda\). At root \(i\) take as comparison probabilities the perturbed entries multiplied by \(\prod_{t=1}^h x_{i_t}/(\lambda x_i^h)\). On words sampled by the chain each entry before perturbation is \(\prod_{t=1}^h\pi_{i_t}>0\). The averaged relative entropy against the comparison probabilities is therefore at most \(\log\lambda+h\mathcal I\), by cancellation of the log coordinates. It is nonnegative. Pass to the limit and use entrywise monotonicity for the upper bound. Equality throughout occurs on \(C_{q+1}\).

Consequently \(q\rho_H(P_k)^{1/h}\le g-1\) suffices for weighted CH. By (10) the \(k=2\) version of this particular spectral condition is already at least as permissive. The gain in §7.2 comes from the polynomial on the simplex. To see both comparisons on a single example, replace each vertex of the one-shortcut graph there by an independent \(L\)-set. Girth is unchanged and path Lagrangians are unchanged in every degree, by (3) with singleton runs and arbitrary block masses. The pair shadow still has clique number at most \(q+1\) at order \(q\), since a short path never repeats a base cell. Yet \(\rho(A)\ge\delta\ge L\) defeats the matrix condition in (25a), and for every \(q>2\) the quadratic Lagrangian test also fails. Thus the higher-order sufficient conditions add examples even to the union of these two matrix tests.

## 8. A packing by first returns

**Theorem 8 (cycle marginals and return derivatives).** Let \(\mathcal F\) be the unordered supports of the \((q+1)\)-cycles, \(s=q+1\), and assume \(\mathcal F\ne\varnothing\). Each support determines one cycle up to rotation, since a chord would give a shorter cycle. Form the uniform hypergraph polynomial
\[
 C(z)=\sum_{F\in\mathcal F}\prod_{i\in F}z_i,\qquad
 p_i(z)=\frac{z_i\partial_i C(z)}{s C(z)}\quad(z>0).
\]
Its edges are the closed completions of the \(R_{q,k}\) words. Write \(\mathcal P=\operatorname{conv}\{\mathbf1_F/s:F\in\mathcal F\}\). Then
\[
 \begin{split}
 \overline{\{p(z):z>0\}}&=\mathcal P,\\
 \min_{p\in\mathcal P}\max_j (M^\top p)_j
 &=\max_{w\in\Delta}\min_{F\in\mathcal F}
                  \frac1s\sum_{i\in F}(Mw)_i
 \ \ge v .                                                        \tag{26}
 \end{split}
\]
A sufficient condition for weighted CH is a probability law on the returns such that, for every \(j\),
\[
 q\,\mathbb E\left[|F\cap I(j)|\,\mathbf1_{j\notin F}\right]
                    \le s\,\Pr(j\notin F).                         \tag{27}
\]
The indicator retains just the cycles missing \(j\). This condition is necessary for the restricted optimum in (26) to be at most one. If the return hypergraph has a positive maximizing \(H\)-vector \(x\) for its symmetrization, normalized by \(\sum x_i^s=1\), the explicit test uses \(p=x^{[s]}\).

*Proof.* Draw \(F\) proportionally to \(\prod_{i\in F}z_i\). Then \(p\) is its expected uniform law. Conversely for \(b\) in the relative interior of \(s\mathcal P\) minimize
\[
           \log\sum_F \exp\langle\mathbf1_F-b,u\rangle
\]
over the span of all differences of incidence vectors. In positive dimension the maximum of the inner products is bounded below by a positive multiple of \(\|u\|\), since the translated hull contains a relative ball at zero. Thus there is a minimizer, whose gradient in that span vanishes. The gradient belongs to the span, giving \(p(\exp u)=b/s\). The singleton case is immediate. Taking closures and using minimax proves (26). For \(j\in F\) the cycle contributes \(1+q=s\) to the unnormalized column. Removing this term gives exactly (27). The eigenvector assertion follows by multiplying \(\partial_i C=s C(x)x_i^{s-1}\) by \(x_i\). \(\square\)

On an interval, the translates of the cycle with \(q\) steps \(d\) and one step one have uniform marginal. Every column binds, so (27) is sharp. For \(d>1\) no single return works. Indeed a passing \(p\) must have \(M^\top p=\mathbf1\) by the constant row sum \(n\), and \(M\equiv I\bmod q\) is invertible, forcing the uniform law. The same proof gives the unique primal law. More generally on a regular digraph with both degrees \((n-1)/q\), (27) is equivalent to a fractional perfect matching in \(\mathcal F\) by scaling its marginal.

The restriction to returns can also lose information. Start from \(C_s\), add a vertex \(x\) with \(0,1\to x\), and append a directed path of length \(2s\) from \(x\) back to 0 with fresh interior vertices. The graph is strong and the original cycle is its only \(s\)-cycle. At \(x\) condition (27) would require \(2q\le s\), which fails. Weighted CH still holds. Put mass \(1/q\) on \(q\) alternate internal vertices along the appended path, starting at distance one from \(x\). Their closed rows are disjoint and each weighted column is at most one. Thus (26) is a restricted game with an exact, identifiable loss.

## 9. A directed uniform hypergraph version

Fix \(h=k-1\ge1\). A hyperarc consists of one tail \(i\) and an unordered \(h\)-set of heads disjoint from it. Let \(E_i\) be the simple link of possible head sets, \(r_i=|E_i|\), \(N_i=\bigcup E_i,\ d_i=|N_i|\). A step chooses a hyperarc and then a head. A return is a positive sequence of steps ending at its initial vertex. Thus freeness is exactly freeness of the directed shadow \(i\to N_i\). A shortest return automatically uses distinct tails and distinct hyperarcs. This fixes the notion of directed hypergraph cycle used here.

Write \(L_i(w)=\sum_{S\in E_i}\prod_{j\in S}w_j\), and for \(r>0\) let \(b_h(r)\) be the least integer \(b\ge h\) with \(\binom bh\ge r\), with \(b_h(0)=0\). Consider the two assertions
\[
 \begin{split}
 n&\ge1+q\, b_h(\min_i r_i),\\
 \min_i\{w_i+q D_i(w)\}&\le\sum_j w_j,\qquad
 D_i(w)=d_i\left(\frac{L_i(w)}{\binom{d_i}h}\right)^{1/h}.           \tag{28}
 \end{split}
\]
Empty links have score contribution zero. The second expression agrees with neighborhood mass on constant inputs for full links. The first assertion counts **distinct** choices forced by the number of hyperarcs. They are different local normalizations.

**Theorem 9 (comparison, extremizers and sparse links).** At every fixed \(q,h\), each universal assertion in (28) is equivalent to universal graph CH at cutoff \(q\). Both are sharp for full links on \(I(qd+1,d)\), \(d\ge h\). In addition, consider the stronger local calibration
\[
                    B_i(w)=b_h(r_i)(L_i(w)/r_i)^{1/h} .
\]
Set \(B_i=0\) for an empty link. For a nonempty link, \(B_i\ge D_i\) because \(b=b_h(r_i)\le d_i\) and \(r_i/b^h\le\binom{b}h/b^h\le\binom{d_i}h/d_i^h\). The following is an unconditional sufficient condition for the weighted assertion with \(B_i\), and hence for the counting assertion. Write \(c_i\) for the clique number of the pair shadow of the \(h\)-graph \(E_i\) on \(N_i\). For every nonempty link require
\[
                  b_h(r_i)^h\,\frac{\binom{c_i}h}{c_i^h}
                              \le (5/7)^h r_i .                     \tag{29}
\]
This branch is useful for \(h\ge2\), with no regularity assumption on the directed shadow. For instance it holds for links consisting of all transversals of \(h\) disjoint classes of size \(t\) as soon as \(b_h(t^h)\le 5ht/7\), and thus for all sufficiently large \(t\) at each \(h\ge2\).

*Proof.* A graph degree bound on the shadow gives the first line of (28) since \(r_i\le\binom{d_i}h\). Equalization bounds \(L_i(w)\le\binom{d_i}h(w(N_i)/d_i)^h\). Hence a weighted graph certificate gives the second line. For the converse take any alleged graph counterexample of positive minimum degree \(\delta\) and replace vertices by independent \(t\)-sets with complete joins, \(t\delta\ge h\). Freeness is preserved by the operad. Put in every possible \(h\)-set from each outgoing neighborhood. Its shadow is exactly the blow-up. Either bound, using unit weights in the second, gives \(tn\ge1+qt\delta\), impossible if \(n\le q\delta\). This proves equivalence using the fixed-cutoff graph equivalence of §1. The same full-link construction on a tight interval gives both equalities. For the weighted statement with full links there, equality at positive weights forces every graph score at least the total, hence uniform weights by the invertibility argument of §8.

For (29), the least-support argument of (11) applied inside the link gives \(B_i(w)\le(5/7)w(N_i)\). Use the weighted expansion lemma [Pillar 1, Lemma 6.2](../astra_datg1_glmy_path_homology_and_directed_hodge_allq/report.md) on the directed shadow. It supplies some \(i\) with \(w(N_i)\le\alpha(1-w_i)\) for a probability \(w\) provided \(0<\alpha<1\) and
\((1-\alpha)^{\lfloor q/2\rfloor}+(1-\alpha)^{\lceil q/2\rceil}\le1\).
For \(\alpha=7/(5q)\) the left side is at most \(2\exp(-q\alpha/2)<1\). For odd \(q\) factor out \((1-\alpha)^{(q-1)/2}\) and use \(2-\alpha\le2\exp(-\alpha/2)\). The cubic partial sum of \(\exp(7/10)\) already exceeds two. This proves the weighted assertion, and at unit weights \(B_i=b_h(r_i)\). For the example \(c_i=h,\ r_i=t^h\). The estimate \(b_h(t^h)\le (h!)^{1/h}t+h\) suffices since \((h!)^{1/h}/h\le1/\sqrt2<5/7\) for \(h\ge2\). For the latter inequality use the starting value at two and induction from \((1+1/h)^h\ge2>\sqrt2\). \(\square\)

The same proof applies to \(D_i\) in (28) if \(d_i^h\binom{c_i}h/c_i^h\le (5/7)^h\binom{d_i}h\). In the transversal examples this condition also holds for large \(t\), by the same strict factorial bound. These conditions certify sparse tensors without requiring a proof of the shadow conjecture. No universal assertion for the separate \(B_i\) calibration is used.

## 10. Obstructions and remaining questions

**A degree bound cannot simply be imposed on the path radius.** On \(C_{q+1}[\mathrm{TT}_{12}]\) with transitive cells, the matrix spectral radius is \(\rho=1/(2^{1/12}-1)\) by [Pillar 2, Proposition 2](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) and the transitive-cell computation of [Pillar 8, §8.1](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md). The graph is free and has weighted CH by the game action, since each child has a sink. For every cutoff with \(q/(q+1)\ge3/4\),
\[
 \left(1+\frac{q}{12(q+1)}\right)^{12}
 \ge(17/16)^{12}>2,\qquad \rho>n/q .
\]
Thus (10) disproves even the dimensionally scaled conjecture \(\rho_H(P_k)^{1/h}\le n/q\) simultaneously at every order on this range. The lower endpoint \(q=2,\ k\le q\) admits only the matrix, where orientation gives \(2\rho\le n-1\) by testing \(A+A^\top\) on a nonnegative Perron vector. The obstruction concerns replacing minimum degree by spectral growth.

**Path clique number is insufficient.** For every \(3\le k\le q\), take the transitive order on \(k+1\) letters and remove just \(1\to3\). Its \(k\)-path hypergraph contains all \(k\)-sets except the one omitting 2, since a spanning path must follow the old order. Its hypergraph clique number is \(k\), as for a single \(k\)-edge with one isolate. Yet the uniform witness gives
\[
                \Lambda_k\ge k/(k+1)^k>1/k^k ,
\]
the latter being the single-edge optimum. Indeed \((1+1/k)^k<\sum_{j\ge0}1/j!<3\le k\). Both graphs are acyclic. The pair shadow in (11) is essential.

**Concavity fails.** On a fixed union of two disjoint \(L\)-cycles, \(L>q\), let \(B_1,B_2\) be their individual order-\(k\) path tensors extended by zeros. Each rooted \(Z\)-radius is \(L^{(2-k)/2}\) by §3. An eigenvector of the average restricts on each nonzero block of norm \(t\) to a unit eigenvector there with the eigenvalue scaled back by \(2t^{2-k}\). Thus the average has half the individual radius, witnessed by one block. The same failure for symmetric tensors follows from maximizing the sum of block forms with \(\sum t_i^2=1,\ k\ge2\). This is midpoint failure of concavity as a function of the tensor entries.

**The frontier.** A strict weighted failure would require, on the same stationary law \(\pi\) and simultaneously for every \(k\), path mass above \(((1-1/g)/q)^{k-1}\), with the exact excess terms in (23)–(24). Shortest-return packing would also fail whenever \(g=q+1\). By [Pillar 22, Theorem 7.2](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md), a globally minimum-order failure has diameter \(q\) and every arc lies on a first permitted cycle. This does not give the marginal inequalities (27), nor does it ensure that every longer path lies on such a cycle. The interval calculation after (25) rules out a universal proof by that threshold alone. The general ordered-root formula of §2 settles exact algebraic evaluation, leaving open simpler evaluations of many signed \(Z\)-radii. No unrestricted weighted or literal CH proof, priority claim, or Lean verification is asserted.

## Appendix. Exact finite checks

The [standalone verifier](verify_astra_datg25.py) uses integers and rational arithmetic. Run from the project root with the following command.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg25_directed_hypergraphs_tensors_and_higher_spectral_allq/verify_astra_datg25.py
```

| Check group | Cases | Independent calculation |
|---|---:|---|
| Substitution | 57 | Direct signed contractions against run compositions and return projection on mixed children |
| Intervals | 252 | Root rows, unordered supports, incidences and completions by enumerated cycles, \(2\le q\le8,\ 1\le d\le3\) |
| Algebraic signs | 32 | Newton sums and exact polynomial determinants for (7) on the constant-profile cyclic subspace, including infeasible values |
| Separation | 55 | Matrix powers and Newton identities for (14), direct contractions, tangent signs, cubic Sturm counts, quadratic remainders and disjoint rational enclosures for (17) |
| Blindness | 180 | Periodic log exponents as rational linear solves, squared \(Z\)-equations, full primal and dual equalizers on both families |
| Scores and cycles | 45 | Tight path masses, shortcut shadows and blow-ups, (22) and (24) after clearing denominators in logarithmic sums, and the failing return restriction |
| Hypergraph links | 65 | Inverse binomial counts, elementary symmetric sums, expansion parameter and transversal bounds |
| Obstructions | 66 | Missing hyperedge enumeration, single-edge comparisons, powers for the symmetric \(Z\) witness and score polarization |

The counts index the main loops. A case may include several assertions, and some extra identities run once per graph. For example the script tests (17) by rational isolation through \(h=10\), and (19) on the cubic collision by squaring positive quantities. It does not attempt full-size Hermite elimination on the example graphs. The finite checks test the formulas and witnesses. The proofs above carry the quantifiers over all cutoffs, orders and fiber sizes.

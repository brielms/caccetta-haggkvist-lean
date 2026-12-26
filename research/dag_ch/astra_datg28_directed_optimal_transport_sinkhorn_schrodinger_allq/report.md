# Scaling, return transport and the weighted directed girth problem

**Directed Algebraic & Topological Graph Theory · Pillar 28 · Every integer \(q\ge2\)**

## Abstract

There are two different ways to lose information in passing from a directed graph to a variational invariant. Fixing both marginals at the uniform law in an entropy problem loses the order of play of the weighted Caccetta–Häggkvist game. Optimizing the two directions of a transport separately loses the pairing of the travelers. We quantify both losses.

The game is a minimum over row marginals of a maximum over column marginals of a corrected bridge value. A positive scaling gives a two-sided estimate with explicit local factors and an exact entropy remainder. This proves weighted CH on a class including irregular strong graphs on which uniform averaging fails. A second criterion uses a distribution of prefixes of length at most \(q-1\). It permits collisions of terminal neighborhoods and charges a directed Wasserstein cost for changing the input law. A finite radius in the distance polytrope suffices for an exact minimax characterization.

The sharp universal round-trip cost at prescribed total variation and largest imbalance is a polygonal function. Its breakpoints come from the number of alternations in a circulation. We give substitution formulas for transport, bridges, capacity, scaling and permanents, and compute the regular tight families. Independent reversal of fibers preserves even the whole capacity curve and permanent polynomial while it can change the weighted value. These results leave unrestricted CH open.

## 1. Conventions and prior results

All digraphs are finite, nonempty, simple and loopless. Write \(A_{ij}=[i\to j]\), \(O(i)\) and \(I(i)\) for the open successor and predecessor sets, \(n=|V|\), \(J=\mathbf1\mathbf1^\top\), and \(g=q+1\). We assume **\(q\)-freeness**, meaning every positive closed walk has length at least \(g\). Thus directed distance \(d\), with infinity allowed, satisfies \(d(x,y)+d(y,x)\ge g\) for distinct vertices. Transport with finite distances is stated on strong graphs. A law is a probability vector. We write \(\mu P\) for its pushforward by a row kernel and \(Mw\) for a score column. Let \(U=\mathbf1/n\), \(M_t=I+tA\), \(M=M_q\). Finite minimax gives
\[
 v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
   =\min_{r\in\Delta}\max_j(M^\top r)_j.
\]
Weighted CH means \(v\le1\). At uniform weights it implies \(n\ge 1+q\delta^+\). We use the fixed-cutoff equivalence of the two **universal** questions and the following substitution facts from [Pillar 15, §1](../astra_datg15_operadic_substitution_and_grand_allq_unification/report.md). For \(X=B[H_i]\) all cross joins indicated by \(B\) are complete. Freeness holds exactly when it holds for the base and each child, and
\[
 v_q(X)=v(\operatorname{diag}(v_q(H_i))+q A_B).                 \tag{1}
\]
The right side uses the same matrix game. A dual certificate on a sink component extends by zero. A sink itself suffices. The congruences \(M\equiv I,\ \operatorname{adj}(M)\equiv I\bmod q\) give invertibility and no zero coordinates in \(M^{-1}\mathbf1,M^{-\top}\mathbf1\).

[The root intertwiners and stationary defect of Pillar 2, Theorems 3 and 5](../astra_datg2_nonnormal_operator_resolvent_lovasz_allq/report.md) use a different stochastic matrix from the scaling below. In particular diagonal scaling need not commute with \(A\). We will use [Pillar 7, Proposition 2.1 and §4](../astra_datg7_directed_ricci_curvature_and_magnitude_allq/report.md) for directed duality and fiber distances, [Pillar 8, Theorem 11](../astra_datg8_directed_zeta_functions_and_dynamical_entropy_allq/report.md) for the exact-output entropy benchmark, and [Pillar 18, §§3, 5–7](../astra_datg18_directed_expanders_mixing_cutoff_allq/report.md) for the short-walk test, kernel contraction, tight towers and the limitations of expansion alone. Our tests use the actual labeled incidence matrix. No assumption of rapid mixing occurs.

Natural logarithms are used throughout. Set \(0\log0=0\), and assign infinite divergence to mass outside reference support. For laws, \(D(p\Vert r)=\sum p_i\log(p_i/r_i)\) denotes KL divergence and \(H(p)=-\sum p_i\log p_i\) denotes entropy. Mutual information is the KL divergence from the product of the marginals, and its conditional version averages that divergence over the conditioning variable. We use the row Gibbs identity \(\log\sum e^{a_j}=H(p)+p\cdot a+D(p\Vert e^a/\sum e^{a_j})\), obtained by expanding the logarithm on the allowed support. There is no claim of Lean certification or of priority for the classical tools.

## 2. The support face and the scaling curve

For a nonnegative matrix \(K\) and marginals \(r,c\) of equal finite mass let
\[
 F_K(r,c)=\min_{\pi\mathbf1=r,\ \pi^\top\mathbf1=c,\ \pi\ge0}
           \sum_{ij}\pi_{ij}\log(\pi_{ij}/K_{ij}).                \tag{2}
\]
This is the static Schrödinger problem with an unnormalized reference. For laws, normalizing \(K\) adds \(\log\sum K_{ij}\) to the value. The generalized KL convention adds \(\sum K_{ij}-\sum r_i\). In a path model with endpoint reference \(K\), the entropy chain rule adds the average conditional path divergence to (2), minimized by retaining the reference conditionals. A one-step score kernel and a Gibbs distance kernel specify different endpoint problems. See [Léonard](https://arxiv.org/abs/1308.0215).

### Support lemma

Let \(N(R)\) be all columns meeting rows \(R\) in the positive support. The value is finite iff \(r(R)\le c(N(R))\) for every \(R\). It then has a unique optimizer positive on the union of all supports of feasible finite-cost tables. On this union it is \(u_iK_{ij}b_j\) with positive factors on active vertices. In particular exact positive scaling on the original support requires and suffices that some table with the requested marginals use **every** positive entry. With positive marginals the additional cut condition is that equality in a Hall inequality forbid any supported edge from \(R^c\) to \(N(R)\). Factors have one reciprocal gauge per connected component of the bipartite support, ignoring isolated inactive vertices.

Indeed the cut conditions are the source-row-column-sink max-flow cuts with unbounded middle capacities. To require positive entries, first reserve \(\epsilon\) on each edge and apply the same cuts to the residuals. A tight cut stays valid precisely under the stated exclusion, and finitely many slack cuts tolerate small \(\epsilon>0\). Positive marginals cover the reservations. Average feasible tables to find one using their union. Strict convexity gives uniqueness, and moving toward that average from a putative missing entry has derivative \(-\infty\). On the union, stationarity along the kernel of the marginal map makes \(1+\log(\pi_{ij}/K_{ij})\) a row term plus a column term. This gives the factors. Conversely the log terms of such a scaling pair only with the marginals, leaving a nonnegative KL difference. Ratios propagate along the bipartite edges, proving the gauge assertion. This is the finite support mechanism in [Sinkhorn–Knopp](https://msp.org/pjm/1967/21-2/pjm-v21-n2-p14-s.pdf), [Brualdi](https://doi.org/10.4153/CJM-1968-016-9) and [Rothblum–Schneider](https://people.math.wisc.edu/hans/paper_archive/scanned_papers/hs097.pdf).

For doubly stochastic (DS) scaling use \(r=c=\mathbf1\). Subtracting positive multiples of supported perfect matchings from a DS matrix decomposes it into permutation matrices by Hall's theorem. Thus the condition is **total support**, meaning a perfect matching exists and every positive entry lies on one. Write \(S(K)\) for the scaled matrix when it exists and \(S_*(K)\) for the optimizer on the feasible union when only a perfect matching exists.

* In \(M_t,\ t>0\), every loop is available. An arc lies on a permutation diagonal iff it lies on a directed cycle, since a cycle can be completed with loops. Hence the feasible union deletes exactly the arcs between distinct strongly connected components. Exact scaling holds iff there are no such arcs. One arrow on two vertices refutes sufficiency of the positive main diagonal for every cutoff. On a strong graph the loops identify the two copies of each vertex, leaving a single gauge.
* For \(A\) the test is membership in **cycle covers**. A directed \(g\)-cycle with one vertex doubled into independent twins and all joins complete is strong and free, but the twins have just one possible target. Even one cover can be insufficient. Take consecutive classes of size two around \(C_g\), identity matchings between classes, and both cross edges on one interface and just one extra cross edge on another. The first interface permits switching tracks, so the graph is strong. All arcs advance a class. The lone extra edge is in no cover, since every interface must be bijective.
* For \(K_\beta=(e^{-\beta d(i,j)})\), \(\beta>0\), set \(e^{-\beta\infty}=0\). Strong connectivity gives full support. Otherwise the same component deletion applies for equal positive row and column marginals.

Define
\[
 \operatorname{cap}K=\inf_{x>0}\prod_i (Kx)_i/x_i .
\]
For any square \(K\),
\[
 \log\operatorname{cap}K=-F_K(\mathbf1,\mathbf1),\quad
 F_K(U,U)=-\log n-\tfrac1n\log\operatorname{cap}K,\quad
 \operatorname{per}K=\operatorname{cap}K\,\operatorname{per}S_*(K)       \tag{3}
\]
in the last identity when a matching exists. To see the first formula, row Gibbs maximization writes \(\sum_i\log(Ke^z)_i-\sum_j z_j\) as the maximum over supported row-stochastic tables \(P\) of
\(-\sum P_{ij}\log(P_{ij}/K_{ij})+(P^\top\mathbf1-\mathbf1)\cdot z\).
Minimize in \(z\) on a box of radius \(R\), interchanging by finite-dimensional convex minimax. This subtracts \(R\|P^\top\mathbf1-\mathbf1\|_1\). Compactness as \(R\to\infty\) yields the claim, including value \(-\infty\) without a matching. A zero row is immediate. Rescale mass to get the second identity. On the feasible union
\(\operatorname{cap}K=\prod_i(u_i b_i)^{-1}\), and every permanent term uses only that union and receives the same scaling multiplier. For \(M_t\), capacity and permanent thus factor over strong components. When scaled on full support \(x=b\) attains capacity, and any positive minimizer gives a scaling by differentiation in \(\log x\). Without total support and with a matching, the infimum is unattained.

### Theorem 1. Response to changing the arc weight

Suppose \(D\) is strong with \(n>1\). Put \(t=e^s\), \(f(s)=\log\operatorname{cap}M_t\), \(S=S(M_t)\), \(a_i=1-S_{ii}\), \(\bar a=n^{-1}\sum a_i\). Define
\[
 d_*=\frac1n\min_z\sum_{i\to j}e^{z_j-z_i}.
\]
Then
\[
\begin{split}
 f'&=\sum_i a_i,\qquad
 f''=\min_h\sum_i\operatorname{Var}_{j\sim S_i}
                  ([i\ne j]+h_j-h_i),\\
 0<f''&\le n\bar a(1-\bar a)-\sum_i(a_i-\bar a)^2,\\
 (\operatorname{cap}M_t)^{1/n}&\le 1+t d_* \le 1+t |E|/n.          \tag{4}
\end{split}
\]
The first capacity bound is equality for one \(t>0\) iff the balancing similarity of \(A\) has constant row sums, then for every \(t\). The second is equality iff indegree equals outdegree vertexwise. Moreover
\[
 \lim_{t\downarrow0}\frac{\log\operatorname{cap}M_t}{nt}
 =\lim_{\beta\to\infty}\frac{e^\beta}{n}\log\operatorname{cap}K_\beta=d_* .
                                                                    \tag{5}
\]
By contrast \(\operatorname{per}M_t=1+c_\ell t^\ell+O(t^{\ell+1})\) at actual girth \(\ell\ge g\), with \(c_\ell\) the number of shortest cycles up to rotation.

**Proof.** Pin \(z_o=0\). The objective defining \(d_*\) is coercive because a path from a minimum to a maximum has a jump of at least the range divided by \(n-1\). The Hessian is a sum of positive edge squares, hence positive definite on the pinned space. Its unique minimum makes \(e^{-z_i}A_{ij}e^{z_j}\) have equal incoming and outgoing sums at each vertex. This is **similarity balancing**. The same choice balances \(M_t\). On disconnected supports one can balance separately within components, but a positive balanced circulation cannot contain an intercomponent arc. A similarity preserves the diagonal, eigenvalues and individual closed-walk products. A similarity of \(M_t\) cannot itself be DS in the presence of an arc because the diagonal already exhausts each row. Congruence \(DKD\) is a third operation. For \(K=M_t\) on a strong graph it can achieve a DS scaling exactly when the unique factors are proportional.

Write \(B_i(z)=\sum_{i\to j}e^{z_j-z_i}\). The capacity objective in logarithms is
\[
                 G(s,z)=\sum_i\log(1+e^s B_i(z)).
\]
It too is coercive on the pinned space. At the optimum the row probabilities proportional to \((M_t)_{ij}e^{z_j-z_i}\) are \(S\), since the gradient imposes column sums one. The Hessian in direction \((a,h)\) is the sum of row variances of \(a[i\ne j]+h_j-h_i\), by differentiating log-sum-exp. Its vanishing forces every edge increment \(h_j-h_i=-a\) by comparison with the loop. A cycle gives \(a=0\) and connectivity makes \(h\) constant. Thus the optimum varies smoothly by the implicit function theorem. Differentiation gives \(f'\), and differentiating stationarity gives the Schur complement, equivalently the minimum in (4) over \(h\) at \(a=1\). Take \(h=0\) for the upper bound.

Evaluate \(G\) at the balancing vector and use arithmetic–geometric mean. Equality requires constant \(B_i\) there and then the normalized balanced matrix is already DS. Testing \(z=0\) in \(d_*\) gives the other equality condition. For small \(t\), \(G\le nt d_*\) at a minimizer, so every \(B_i\le(e^{ntd_*}-1)/t\). This bounds the pinned minimizers in a compact set, where \(G/t\to\sum B_i\) uniformly. For \(e^{-\beta}=t\) the distance kernel dominates \(M_t\), and at the balancing vector the additional terms are \(O(t^2)\). This proves (5). Finally a nonidentity permutation moves at least \(\ell\) vertices and moving exactly \(\ell\) amounts to one shortest cycle. \(\square\)

Thus the first variation can see directed circulation well before the first nonconstant permanent coefficient. The logit \(\log(\bar a/(1-\bar a))-s\) is nonincreasing by (4). Its derivative vanishes only in the constant balanced row-sum case, since equal diagonal entries of \(S\) make it a scalar multiple of a similarity.

There is a related logarithmic game with **coordinatewise** normalization. On the same strong support,
\[
 (\operatorname{cap}M_t)^{1/n}\le \rho(M_t)
     =\max_{w>0}\min_i (M_t w)_i/w_i .
\]
Indeed a positive left Perron vector bounds the minimum ratio by \(\rho(M_t)\) by averaging with weights proportional to its coordinatewise product with \(w\). A positive right Perron vector attains equality and tests the capacity quotient. Equality of capacity root and radius holds exactly when the Perron similarity normalized by the radius is DS, by the minimizing-vector criterion following (3). This is again the constant balanced row-sum condition. Section 4 uses total mass normalization for the CH game.

## 3. Exact operations on fibers

Let the fiber \(H_i\) have size \(n_i\). Use a block kernel \(K\) with internal matrices \(K_i\) and constant cross entries \(k_{ij}\ge0\), setting \(k_{ii}=0\). For \(M_t\) use \(K_i=I+tA_{H_i},\ k_{ij}=t(A_B)_{ij}\), and for \(A\) omit loops and use unit arc weight. For the distance kernel put
\[
 \ell_i=\text{shortest positive return length at }i\text{ in }B,\qquad
 d_i'(x,y)=\min(d_{H_i}(x,y),\ell_i).
\]
Here a missing return has length infinity. As in Pillar 7, distances between different fibers are \(d_B(i,j)\), and inside they are \(d_i'\). A path leaving and returning must project to such a return and any base return can reset the endpoint. Use \(K_i=e^{-\beta d_i'}\) entrywise and \(k_{ij}=e^{-\beta d_B(i,j)}\).

### Theorem 2. Scalar response, marginal recursion and matching counts

Let \(R_i(\lambda)=\operatorname{cap}(K_i+\lambda J)\). Then
\[
 \operatorname{cap}K=\inf_{V>0}\prod_i R_i(\lambda_i),\qquad
                 \lambda_i=\sum_j k_{ij}V_j/V_i.                 \tag{6}
\]
Here \(V_i\) in a scalar expression denotes a positive block total. The full response \(\operatorname{cap}(K+\lambda J)\) uses \(K_i+\lambda J\) and cross weights \(k_{ij}+\lambda\). If \(K\) is positively DS-scalable, take optimal totals and child minimizing right vectors \(b^{(i)}\) of sum \(V_i\). For each child use the left factor \(u^{(i)}=1/((K_i+\lambda_iJ)b^{(i)})\) entrywise. The concatenated factors give \(S(K)\) on the **original** kernel. Conversely, at positive capacity an optimal positive global right vector restricts to these child minimizers.

For arbitrary marginals, choose internal tables \(P_i\) supported in \(K_i\), with row and column sums at most the prescribed restrictions. Let \(\rho_i,\sigma_i\) be the respective residual vectors, \(a_i=|\rho_i|,\ b_i'=|\sigma_i|\) their masses. Choose a zero-diagonal cross table \(T\) with these row and column totals, supported where \(k_{ij}>0\). Write \(L(p)=\sum p_x\log p_x\). Then \(F_K(r,c)\) is the minimum of
\[
 \sum_i\sum_{xy}(P_i)_{xy}\log\frac{(P_i)_{xy}}{(K_i)_{xy}}
 +\sum_{i\ne j}T_{ij}\log\frac{T_{ij}}{k_{ij}}
 +\sum_i\left[L(\rho_i)-a_i\log a_i+L(\sigma_i)-b_i'\log b_i'\right].
                                                                    \tag{7}
\]
Zero-mass contributions are zero. The internal costs can equivalently be computed recursively by (2) with the residuals fixed. The minimizing off-block tables are
\(T_{ij}(\rho_i/a_i)\otimes(\sigma_j/b_j')\) whenever \(T_{ij}>0\).

For \(0\le l\le n_i\) let \(r_l(K_i)\) be the sum of weights of size-\(l\) partial matchings of rows to columns, \(r_0=1\). Then
\[
 \operatorname{per}K=
 \sum_T \prod_i r_{n_i-h_i}(K_i)(h_i!)^2
             \prod_{i\ne j}\frac{k_{ij}^{T_{ij}}}{T_{ij}!},       \tag{8}
\]
over nonnegative integral zero-diagonal tables with row and column sums both \(h_i\le n_i\), varying with \(T\). Use \(0^0=1\). All these operations can be iterated.

**Proof.** Split the positive vector in the capacity quotient by its block sums. In block \(i\) the external contribution is the constant \(\lambda_i V_i\), so the quotient factors as the product of child quotients in (6). Each is homogeneous of degree zero and the child proportions are independent. When there is a positive optimum with nonzero capacity, every child must attain its own infimum. Conversely the assembled vector attains the full infimum, so the row normalization imposes the column equations by stationarity. In particular the use of an added constant inside a child does not install those entries in the answer.

For (7) fix the internal tables and \(T\). The displayed product plans have the required aggregate residuals. Their log ratios to the reference are sums of a block-pair term, a source term and a target term. Their integral against any feasible cross plan is fixed and gives the last two terms of (7). Subtraction leaves a KL difference. For (8) first select internal matchings. Split each set of remaining rows among target blocks and each set of remaining columns among source blocks by multinomials, then choose a bijection on each cross cell. One factor \(T_{ij}!\) remains in the denominator. To pass all partial counts one may use
\(\operatorname{per}(K+zJ)=\sum_l r_l(K)(n-l)!z^{n-l}\), by marking which factors came from \(K\). Equations (6)–(8) compute the corresponding original optimizations or sums, so rebracketing gives the same values. For distances pass down any ancestor cap by taking its minimum with the new internal return length and truncating intervening cross distances as well. \(\square\)

**Algebraic specification.** Equations (6) and (7) are exact variational formulas even on boundary faces. For algebraic data a finite alternative is to delete forced zeros by the cut test, pin one factor per connected component, and solve
\[
 u_x\sum_y K_{xy}b_y=r_x,\qquad
 b_y\sum_x u_x K_{xy}=c_y
\]
on the retained support with positive factors. The support lemma proves uniqueness after pinning, hence these polynomial equations and sign conditions isolate the real solution. The value is \(r\cdot\log u+c\cdot\log b\) on active coordinates. This includes nonuniform endpoint laws on all the families below. No claim of a radical formula for general marginals is needed.

### Two one-variable evaluations

**Arbitrary prescribed marginals on a cycle.** For \(M_t\) on \(C_N\) number vertices from 0 to \(N-1\) and let \(s_i=\sum_{j=0}^i(r_j-c_j)\). The forward edge mass \(z_i\) satisfies \(z_i-z_{i-1}=r_i-c_i\), so \(z_i=z+s_i\) and the loop mass is \(r_i-z_i\). The feasible interval is
\[
            \max_i(-s_i)\le z\le\min_i(r_i-s_i).
\]
An empty interval gives infinite cost and a singleton specifies the table. Otherwise take the unique interior root
\[
                  \prod_i z_i=t^N\prod_i(r_i-z_i).
\]
The answer is \(\sum_i [z_i\log(z_i/t)+(r_i-z_i)\log(r_i-z_i)]\). Its derivative is the log ratio of the two sides of the root equation and increases strictly from \(-\infty\) to \(+\infty\). For the pure cycle adjacency the only candidate sends each \(r_i\) to \(i+1\), requiring \(c_{i+1}=r_i\), and the cost is \(L(r)\).

**A cycle of unequal regular fibers.** Suppose the base is \(C_L,\ L\ge g\), the only nonzero cross weights are \(k_{i,i+1}=t>0\), and the internal kernels have constant row and column sums \(R_i>0\). There is a unique \(0<z<\min_i n_i\) with
\[
                  z^L=t^L\prod_i\frac{n_i(n_i-z)}{R_i}.
\]
In the DS matrix the internal blocks are \(\alpha_iK_i\), where \(\alpha_i=(n_i-z)/(n_iR_i)\). Each forward cross entry is \(z/(n_i n_{i+1})\), and the capacity is \(\prod_i\alpha_i^{-n_i}\). Indeed the two sides of the equation are strictly increasing and strictly decreasing, respectively, with opposite endpoint orders. The proposed entries give both sums one. To realize them by scaling, take constant factors per block with \(u_i b_i=\alpha_i\) and \(u_i b_{i+1}=z/(tn_i n_{i+1})\). The polynomial is exactly the consistency of the ratios \(b_{i+1}/b_i\) around the circle. This proves the formula by (3), including singleton children. In particular for tight regular score children \(R_i=n_i\), the equation reduces to \(z^L=q^L\prod_i(n_i-z)\).

### Evaluations and the three permanent quantities

For a kernel with common row and column sum \(R>0\),
\[
 S=K/R,\quad \operatorname{cap}K=R^n,\quad \pi_{U,U}=K/(nR),
 \quad F_K(U,U)=-\log(nR).                                      \tag{9}
\]
Use positive integer step counts \(d_0,d_s\). On the interval \(I(N,d_0)\), steps \(1,\ldots,d_0\) modulo \(N\ge qd_0+1\), let \(t_\beta=e^{-\beta}\). The three \(R\)'s for \(A,M,K_\beta\) are
\[
 d_0,\qquad 1+qd_0,\qquad
 1+\sum_{j=1}^{N-1} t_\beta^{\lceil j/d_0\rceil}.
\]
This includes all cycles \(C_N\) at \(d_0=1\). For a tight tower with possibly different tight intervals \(N_s=qd_s+1\) at successive digits, put \(n=\prod_s N_s\) and \(b=(n-1)/q\). The three answers are
\[
                  b,\qquad n,\qquad 1+b\sum_{a=1}^q t_\beta^a .   \tag{10}
\]
Indeed the first differing digit fixes the distance, since all internal diameters are at most \(q\) and returns cost at least \(g\). At each positive distance \(a\le q\) there are \(\sum_s d_s\prod_{j>s}N_j=b\) points in each direction. For arbitrary unequal tight children regular in both directions with \(M_i\) of row sum \(n_i\), (6) specializes to \(\inf_{V>0}\prod_i[n_i(1+\lambda_i)]^{n_i}\) for \(M\). The exponent is the child size. Merely scaling the unweighted base need not give the correct answer.

The **Sinkhorn approximation** here means \(e^{-n}\operatorname{cap}K\). We distinguish this convention from the van der Waerden normalization \(n!\operatorname{cap}K/n^n\) and the **Bethe permanent**
\[
 \operatorname{per}_{\rm B}K=\exp\max_{P\ {\rm DS},\ P\prec K}
  \sum_{ij}\left[P_{ij}\log(K_{ij}/P_{ij})
                       +(1-P_{ij})\log(1-P_{ij})\right],           \tag{11}
\]
where \(\prec\) means supported in, and an empty maximum gives zero after exponentiation. In particular
\[
 \max\{(n!/n^n)\operatorname{cap}K,\ \operatorname{per}_{\rm B}K\}
 \ \le\ \operatorname{per}K\ \le\ \operatorname{cap}K,\qquad
 \operatorname{per}_{\rm B}K\ge e^{-n}\operatorname{cap}K.         \tag{12}
\]
The upper bound follows by keeping permutation terms in \(\prod(Kx)_i\). The first lower bound is [van der Waerden in capacity form](https://arxiv.org/abs/0711.3496), the second is [Gurvits's Bethe inequality](https://arxiv.org/pdf/1106.2844). These classical permanent bounds are used as stated. The last inequality follows at \(S_*\) from \((1-p)\log(1-p)\ge-p\).

For \(A\) regular in both directions of degree \(b\ge1\), (11) has per-vertex factor \(b(1-1/b)^{b-1}\). For \(M\) on the same graph put
\[
 s=\frac{b-1}{qb^2-1},\qquad x=(1-s)/b .
\]
The per-vertex factor is
\[
              s^{-s}(1-s)^{1-s}(q/x)^{bx}(1-x)^{b(1-x)} .       \tag{13}
\]
Use continuous conventions including \(0^0=1\). To prove this, the nonlinear row part has diagonal second derivatives \((2p-1)/(p(1-p))\). It is concave on the simplex. If one entry \(p>1/2\), the other entries \(z\) satisfy
\(\sum z(1-z)/(1-2z)\le(1-p)p/(2p-1)\) since \((1-z)/(1-2z)\) increases. Weighted Cauchy–Schwarz thus absorbs the single positive second derivative on zero-sum directions. Boundary points follow by continuity. Average equal-weight entries within a row and optimize its loop mass. The derivative is \(\log[x(1-x)/(q s(1-s))]\), giving (13) for \(b>1\), and for \(b=1\) the maximum is at \(s=0\). These row optima satisfy the column sums. The same argument handles \(K_\beta\) in (9)–(10) by grouping the entries by distance. With multiplicities \(m_a\) including \(m_0=1\), maximize the row expression with entries \(p_a\) repeated \(m_a\) times, \(\sum m_a p_a=1\). An exact evaluation rule is to compare the vertices with the full-interior solutions \(p_a(1-p_a)=c\,t_\beta^a,\ c>0\). A proper face with two or more positive entries cannot maximize since adding an absent entry has infinite positive derivative. A vertex of the original row simplex is tested individually, and group averaging is feasible by the identical column counts. For arbitrary substitutions an exact Bethe recursion takes the maximum of the sum of child objectives at the retained marginals and the entrywise terms (11) on all residual cross tables, keeping their individual entries. The product rule in (7) is special to ordinary entropy.

For the actual permanent of \(M\) on \(C_N\) the answer is \(1+q^N\), and for \(A\) it is one. On \(I(N,d_0)\) the following transfer matrix computes both. Its states are subsets \(T\subseteq\{0,\ldots,d_0-1\}\). For each \(k\in\{0,\ldots,d_0\}\setminus T\) with \(0\in T\cup\{k\}\), add weight \(w_k\) to the transition
\[
            T\longrightarrow\{j-1:j\in T\cup\{k\},\ j>0\}.
\]
Use \(w_0=1,\ w_{k>0}=q\) for \(M\) and \(w_0=0,\ w_{k>0}=1\) for \(A\). The answer is the trace of its \(N\)th power. In the periodic lift, \(T\) records columns already occupied by earlier rows relative to the current index. The expiring column must be filled and collisions are excluded. All incoming marks expire within \(d_0\) steps, so a periodic assignment determines a unique state sequence. Since \(d_0<N\), it gives exactly a permutation of the residues with the specified offsets, and conversely. Formula (8) then evaluates arbitrary towers.

**One irrational scaling with a rational certificate.** Replace every vertex of \(C_g\) by a single arrow. The product is strong. By rotation invariance the right vector can repeat the two coordinates, reducing the equations to \(K=qJ+I+qA_{\rm arrow}\). In the order tail, head this is
\(\left(\begin{smallmatrix}q+1&2q\\q&q+1\end{smallmatrix}\right)\).
The right vector \((\sqrt2,1)\) and left vector \((1/\sqrt2,1)/(q+1+q\sqrt2)\) give the full DS scaling by repetition. Thus
\[
              v=1,\quad n=2g,\quad
              (\operatorname{cap}M)^{1/n}=q+1+q\sqrt2.            \tag{14}
\]
The game follows from (1) since the arrow has value one. Capacity exceeds \(n^n\) exactly when \(2q^2>(q+1)^2\). This classifies the universal claim \(\operatorname{cap}M\le n^n\) at integer cutoffs. In the complementary range \(q\le2\), the estimate at \(x=\mathbf1\) and the oriented arc count give \((\operatorname{cap}M)^{1/n}\le1+q(n-1)/2\le n\). In contrast the actual permanent in this family satisfies
\[
            \operatorname{per}M=1+[q(q+2)]^g+(2q^2)^g<(2g)^{2g}.
\]
Indeed (8) has one common cross count, either zero, one or two, with child rook numbers \(1,q+2,1\). Each summand is at most \((2g^2)^g\) and \(3<2^g\). The permanent comparison here is a family calculation. The two universal comparisons involving \(nv\) are tested in §4.

## 4. The two marginals of the game

For laws \(r,c\) define
\[
 \Psi(r,c)=-F_M(r,c)-H(r)-H(c),\qquad H(p)=-L(p).
\]
Equivalently \(\Psi=\max_\pi(\mathbb E_\pi\log M_{ij}-I_\pi(X;Y))\) over supported couplings. Infeasibility gives \(-\infty\). The diagonal \(M_{ii}=1\) ensures \(v>0\).

### Theorem 3. Bridge formula, local scaling bounds and rigidity

One has the exact chain
\[
\begin{split}
 \log v
 &=\min_{r\in\Delta}\max_c\Psi(r,c)
   =\min_{r\in\Delta}\sup_{w>0,\ \sum w=1}\sum_i r_i\log(Mw)_i,\\
 \frac{(\operatorname{per}M)^{1/n}}n
 &\le e^{\Psi(U,U)}=\frac{(\operatorname{cap}M)^{1/n}}n
 \le \sup_{w>0,\ \sum w=1}\left(\prod_i(Mw)_i\right)^{1/n},\\
 v&\le \sup_{w>0,\ \sum w=1}\left(\prod_i(Mw)_i\right)^{1/n}.
                                                               \tag{15}
\end{split}
\]
The middle scalar in the second line and \(v\) are incomparable. For full DS scaling \(S=\operatorname{diag}(u)M\operatorname{diag}(b)\) define
\[
 m_i=\min_{j:M_{ij}>0}b_j,\quad h_j=\max_{i:M_{ij}>0}u_i,\quad
 L_-=\sum_i u_i m_i,\quad L_+=\sum_j b_j h_j,\quad C=(\operatorname{cap}M)^{1/n}.
\]
Then \(S_{ii}=u_i b_i\), \(C=(\prod_i S_{ii})^{-1/n}\), and
\[
 \boxed{\quad L_-\le 1/v\le L_+,\qquad
       L_-\le\operatorname{tr}S\le L_+,\qquad n/C\le\operatorname{tr}S .\quad}       \tag{16}
\]
With \(r_i^*=u_i m_i/L_-,\ w_j^*=b_j h_j/L_+\), the exact corrections to the capacity comparison are
\[
 -\frac1n\sum_j\log(h_j/u_j)-D(U\Vert w^*)
 \ \le\ \log(nv/C)\
 \le\ \frac1n\sum_i\log(b_i/m_i)-D(U\Vert r^*).                   \tag{17}
\]
In particular **\(L_-\ge1\) proves weighted CH**. On a strong graph equality \(1/v=L_-\) requires constant \(b\), and holds exactly when \(b\) is constant and \(M^{-1}\mathbf1>0\). Both bounds in (16) on \(1/v\) coincide precisely for regularity in both directions on a strong graph.

**Proof.** For fixed \(r\in\Delta\) and positive \(w\in\Delta\), expand every row by the Gibbs formula. The resulting supremum over joint tables with row law \(r\) has objective \(\mathbb E\log M+H(Y\mid X)+c\cdot\log w\). Taking the supremum over \(w\) contributes \(-H(c)\), also for a boundary \(c\) by approximation. This gives \(\max_c\Psi\). Each \(r\) has supremum at least \(\log v\) by approximating an optimal input. At a minimizing dual law Jensen gives \(\sum r_i\log(Mw)_i\le\log(r^\top Mw)\le\log v\). Use (3), (12) and \(r=U\) for the rest of (15). In particular \(\sup_{w>0}\min_i\log(Mw)_i=\log v\) on normalized inputs. Moving a product of the \(w_i\) to the denominator and taking an infimum changes the optimization.

The vectors \(p_i=u_i m_i,\ z_j=b_j h_j\) satisfy \(M^\top p\le\mathbf1\) and \(Mz\ge\mathbf1\) by the column and row sums of \(S\). Normalize to prove (16), using also the loop and arithmetic–geometric mean. Taking logarithms of \(n/(CL_\pm)\) gives (17). The upper bound has an exact decomposition. For any supported joint law of marginals \(r,c\),
\[
 \mathbb E\log M-I_\pi
 =-\log L_-+D(r\Vert r^*)-\mathbb E\log(b_j/m_i)
                     -D(\pi\Vert S\operatorname{diag}c).           \tag{18}
\]
Expand the logarithms and use column stochasticity to see that the last reference is a law. At \(r=r^*\) both losses are nonnegative.

If \(1/v=L_-\), every optimal normalized \(w\) has \(Mw=v\mathbf1\) since \(p>0\). The congruence in §1 forces \(w>0\), so all column inequalities bind. Each supported \(b_j=m_i\), including the loop, making \(b\) constant on a strong graph. Conversely constant \(b\) makes \(M^\top p=\mathbf1\), and a positive \(M^{-1}\mathbf1\) pairs with it to give mass \(L_-\), proving equality. If \(L_-=L_+\), equality throughout the trace bounds forces constant \(b\) and constant \(u\) along every arc. The converse follows from (9). \(\square\)

On tight intervals and all towers (10) we have \(L_-=L_+=1,\ C=n\). The only optimizing input and dual law are uniform by the binding equations. Also \(\Psi(U,c)\) is maximized only at \(c=U\). In fact the optimizer for the geometric mean must have all scores equal by strict Jensen, so it is uniform, and the row Gibbs kernel is \(M/n\). In (15) the optimizing row marginal is unique here as well, since uniform \(w\) is then an interior maximizer with gradient \(M^\top r=\mathbf1\).

**An irregular family evaluated by the scaling test.** In each class of \(C_g\) put two independent parts of size \(m=4q\). Within a class orient any 8-regular bipartite graph from the first part to the second, for example the eight successive shifts. This is possible since \(m\ge8\). Use all external joins. The graph is strong and free. Both maximum row and maximum column sums of \(M\) are \(1+q(2m+8)=n+1\), so uniform averaging misses the target. On vectors constant on the two types in every class, the matrix reduces to
\[
       \begin{pmatrix}a&q(m+8)\\qm&a\end{pmatrix},
       \qquad a=1+qm.
\]
The transpose reduces to its transpose by regularity of the bipartite graph. Put \(h=\sqrt{1+2/q},\ \gamma=a+qm h\). The factors \(b=(h,1),\ u=(1/h,1)/\gamma\) repeated over types scale the graph. Every neighborhood meets the second type. Therefore
\[
 L_-=\frac{gm(1+1/h)}{\gamma}>1,\qquad
 \frac{\gamma}{m(1+1/h)}=\sqrt{q^2+2q}+\frac{1}{m(1+1/h)}<q+1 .
\]
Indeed the gap from the square root to \(q+1\) is \(1/(q+1+\sqrt{q^2+2q})>1/(4q)\). This gives strict weighted CH for the family and all its spanning subgraphs. The proof uses just the scaled entries and the local minima.

**Exact failures of direct comparisons.** The following strong examples give both strict orders even after taking the correct \(n\)th roots.

1. Blow up \(C_g\) by independent sets of sizes \(4g,1,\ldots,1\), so \(n=5q+4\). Equal block masses give \(nv\ge nq/g>4q\). Testing the all-ones vector and averaging rows gives
\[
 (\operatorname{per}M)^{1/n}\le C\le 1+q+q(4g-1)/n<2q+1.
\]
The average uses \(|E|=n+4g-1\).
2. Take the complete cyclic blow-up with \(g\) independent classes of size \(m=128g^2\), of total order \(N=gm\). Attach a directed \((N+1)\)-cycle at a single old vertex. The new order is \(n=2N\). Both pieces are strong and a simple cycle stays in one piece. The uniform dual law on the \(N\) new vertices gives \(nv\le2g\). Permute each old class bijectively to the next and fix the new vertices. This gives
\[
 C\ge(\operatorname{per}M)^{1/n}\ge
 \big(q^N(m!)^g\big)^{1/(2N)}
 \ge\sqrt q\,(m/2)^{1/4}>2g .
\]
Use \(m!\ge(m/2)^{m/2}\). The last comparison after taking fourth powers is \(4q^2>g^2\).

On every graph regular of degree \(b\) in both directions the positive comparison is exact, \(nv=C=1+qb\), and the permanent lower bound for \(nv\) follows. The examples disprove both orders on the larger class. They say nothing against CH itself.

## 5. Return geometry and the loss of pairing

On a strong graph put \(W_p(\mu,\nu)=(\min_{\pi\in\Pi(\mu,\nu)}\sum d(x,y)^p\pi_{xy})^{1/p}\), \(1\le p<\infty\). The order of the arguments gives the direction of shipment. Gluing and Minkowski give the directed triangle inequality. Write \(W=W_1\). We use the directed Kantorovich–Rubinstein identity of Pillar 7, Proposition 2.1, in the pinned chart of [Pillar 19, (19) and Theorem 9](../astra_datg19_polyhedral_tropical_ehrhart_lorentzian_allq/report.md),
\[
 \mathcal L=\{\phi:\phi(o)=0,\ \phi(y)-\phi(x)\le1\ (x\to y)\},\qquad
 W(\mu,\nu)=\max_{\phi\in\mathcal L}(\nu-\mu)\phi .                \tag{19}
\]
Thus the round trip is the width of this distance polytrope in direction \(\nu-\mu\). It is also the support function of \(\mathcal L-\mathcal L\). Common mass cancels for \(W\).

### Theorem 4. Sharp return bound with two statistics

Put
\[
 m=\operatorname{TV}(\mu,\nu)=1-\sum_x\min(\mu_x,\nu_x),
 \qquad h=\|\mu-\nu\|_\infty.
\]
For \(p\ge1\) define \(B_p(k)\) at integers \(k\ge1\) by dividing \(G=\max(g,2k)=2ka+r,\ 0\le r<2k\), and setting
\[
 B_p(k)=(2k-r)a^p+r(a+1)^p.
\]
Let \(\widehat B_p\) interpolate linearly between consecutive integers. For \(m>0\),
\[
 \boxed{\quad W(\mu,\nu)+W(\nu,\mu)\ge h\,\widehat B_1(m/h),
 \qquad B_1(k)=\max(g,2k).\quad}                                 \tag{20}
\]
This is the best possible bound for **each** \(0<h\le m\le1\), even on strong graphs. It is at least \(\max(gh,2m)\). For odd \(g\) interpolation matters across the half-integer corner. The value at \(m=0\) is zero.

For disjoint laws the sharp higher-power statement is
\[
           W_p(\mu,\nu)^p+W_p(\nu,\mu)^p
                      \ge h\,\widehat B_p(1/h).                 \tag{21}
\]
For arbitrary laws the right side of (20) bounds both the sum of \(p\)th powers and the sum of \(W_p\)'s from below, by integral distances and monotonicity of probability norms, respectively.

**Proof.** For (20) cancel common mass in each plan. For (21) cancellation is unnecessary. Take optimal shipments from the positive to the negative support of \(\mu-\nu\) and back. Together they form a balanced bipartite circulation. Peel off simple directed cycles by the minimum weight on their arcs. A cycle \(C\) with mass \(\alpha_C\) has \(2k_C\) legs alternating between the two supports. Concatenating shortest paths gives length at least \(g\), and every leg costs at least one step. The least sum of \(p\)th powers of such integral lengths is \(B_p(k_C)\), by transferring a unit from a longer to a shorter leg whenever the difference exceeds one.

Put \(s=\sum_C\alpha_C\). Simplicity gives \(s\ge h\) at the most imbalanced vertex, and \(\sum_C k_C\alpha_C=m\). To justify both needed convexity properties, interpolate \(j^p\) linearly for real \(j\ge1\) to obtain the increasing convex function \(b\). Then \(B_p(k)=2k\,b(\max(1,g/(2k)))\) is the restriction of a convex perspective, and \(B_p(k)/k\) is nonincreasing. The linear interpolant remains convex, and its ratio to its argument is nonincreasing on each interval by comparison of endpoint ratios. Therefore
\[
 \sum_C\alpha_C B_p(k_C)\ge s\widehat B_p(m/s)
                               \ge h\widehat B_p(m/h).
\]
For (21) take \(m=1\). For \(p=1\) the two identities for \(s,m\) also show that equality holds exactly when every positive cycle has length cost \(B_1(k_C)\) and the two displayed scalar inequalities are equalities, for any decomposition of an optimal pair.

For attainment write \(m/h=k+\theta\), \(k\ge1\) integral, \(0\le\theta<1\). Take directed cycles indexed by \(l=k,k+1\) with masses \(h(1-\theta),h\theta\), omitting a zero mass. On each cycle mark \(2l\) successive alternating signs at positive integral gaps \(a,a+1\) as in the definition of \(B_p(l)\). Identify just one positive mark from each cycle to a common root. The graph is strong and its simple cycles are precisely the chosen cycles. Give each positive mark its cycle mass in \(\mu\) and each negative mark its cycle mass in \(\nu\), adding at the root. Both laws so far have mass \(m\). Add \(1-m\) at the root in both. The largest imbalance is \(h\). Sending to the next mark and holding the common mass realizes the lower bound in the respective regimes. \(\square\)

**What the pointwise bound does give.** A single surplus or a single deficit makes \(h=m\), giving \(gm\). If a coupling is required to be retraced, the same bound holds by charging each off-diagonal pair its return cost. For independently optimized plans the best coefficient of \(m\) alone is **two**. On an even directed cycle of length \(2k\ge g\), alternate uniform disjoint laws. Each is the one-step pushforward of the other, and both costs equal one for every \(p\). Mixing the same common law into both gives every \(m\) at \(p=1\). If \(\nu=\mu P\) for an arc walk, the actual labeled move costs one and its reversal costs at least \(q\), even when \(\mu\) is stationary and both optimized costs vanish. For a point start and \(1\le t\le q\), every endpoint of \(P_x^t\) has return distance at least \(g-t\), and outward plus return mean is at least \(g\). A shortest \(g\)-cycle realizes these bounds. For \(p>1\) canceling common mass may overcharge. On \(C_g\) the laws \((\delta_0+\delta_1)/2,(\delta_1+\delta_2)/2\) admit two unit steps of mass \(1/2\), while cancellation costs \(2^{p-1}\) in \(p\)th power.

### Transport through a substitution

For arbitrary laws on \(X=B[H_i]\), write \(\mu_i,\nu_i\) for their restrictions, \(a_i,b_i\) for the block masses. Define a one-dimensional partial transport cost
\[
 C_i(s)=\min\left\{\sum d_i'(x,y)^p P_{xy}:
 P\ge0,\ P\mathbf1\le\mu_i,\ P^\top\mathbf1\le\nu_i,\ \sum P=s\right\}.
\]
A missing finite route means infinite cost. Then
\[
 W_p^X(\mu,\nu)^p=\min_{T\in\Pi(a,b)}
      \left\{\sum_{i\ne j}d_B(i,j)^p T_{ij}+\sum_i C_i(T_{ii})\right\}.       \tag{22}
\]
Indeed block totals of any plan give the lower bound. After choosing internal minimizers, allocate the residuals by the product plans in (7). Their cost depends only on the cross totals. This proves equality including the feasibility convention. Each \(C_i\) is convex piecewise linear on its finite interval by the polyhedral epigraph. To recurse, impose row and column **upper bounds** on block totals with the prescribed total \(s\). Any unused residual at a child can be discarded before applying the product construction. This gives the partial version of (22) at each node, with ancestor distance caps as in Theorem 2.

For \(C_N\) alone there is a closed expression. With \(s_j=\sum_{i=0}^j(\mu_i-\nu_i)\), every feasible edge flow is \(s_j+c\) by conservation. The minimum sum is \(\sum_j s_j-N\min_j s_j\), so the round trip is \(N(\max_j s_j-\min_j s_j)\). This follows from the arc-flow form of (19).

**Zero-temperature limit.** For finite distances \(F_{K_\beta}(\mu,\nu)=\min_\pi(\beta\langle d,\pi\rangle-H(\pi))\). If \(H_*\) is the largest joint entropy of a \(W\)-optimal plan, then
\[
 \beta W-H(\mu)-H(\nu)\ \le\ F_{K_\beta}\ \le\ \beta W-H_*,
 \qquad F_{K_\beta}=\beta W-H_*+o(1).                             \tag{23}
\]
Indeed the bounds force every limit plan to have optimal cost, and comparison with the maximum-entropy optimum forces entropy at least \(H_*\). Strict concavity selects a unique limit. The two bounds on the cost excess then give the expansion. For \(W_p^p\) use \(e^{-\beta d^p}\) instead. In particular (20) is also the sharp lower bound on the sum of the two limiting slopes for prescribed \(m,h\).

## 6. A finite transport price for the entropy condition

Assume \(D\) strong with \(n>1\). Let \(A\le R\le J-I\) be a zero-one relation, most often the union of positive walk lengths \(1,\ldots,q\), which avoids the diagonal by freeness. Write \(w(R_i)=\sum_{j:R_{ij}=1}w_j\), and \(h_\mu(P)=\sum_i\mu_i H(P_i)\). Channels are row-stochastic and may vanish on allowed entries. For \(L\ge0\) put
\[
 G_L(R)=\min_{z\in L\mathcal L}\max_i
               \log\frac{e^z(R_i)}{e^z(O(i))},\qquad
 B_n=(n+1)!\,q^{n+1},\quad L_n=\log B_n ,
\]
where the exponential is coordinatewise.

### Theorem 5. Exact entropy–transport duality at finite radius

\[
 \boxed{\quad G_L(R)=
 \min_{P\prec A}\max_{\mu,\ Q\prec R}
 \left[h_\mu(Q)-h_\mu(P)-L\,W(\mu Q,\mu P)\right].\quad}           \tag{24}
\]
In particular \(G_{L_n}(R)\ge\log q\) iff for every \(w\ge0\) there exists \(i\) with \(w(R_i)\ge q w(O(i))\). This proves weighted CH, and for \(R=J-I\) it is equivalent to weighted CH on that graph. The transport price in (24) is for moving **from the comparison output to the original output**. Pillar 8, Theorem 11 requires exact equality of those outputs. A finite penalty suffices here, with no limiting interchange in the cutoff test.

**Proof.** For fixed \(P\) optimize over joint laws \(\pi_{ij}=\mu_iQ_{ij}\) supported in \(R\). The entropy \(H(Y\mid X)\) is concave and continuous, since it is the sum of the perspectives of row entropy, extended by zero. By (19) the last term in (24) is \(\min_{z\in L\mathcal L}(\mu Q-\mu P)z\). Compact convex minimax interchanges this minimum and the maximum over joint laws. Row Gibbs maximization and free choice of \(\mu\) give
\[
 \min_z\max_i\left\{\log e^z(R_i)-P_i z-H(P_i)\right\}.
\]
The two outer minima over \(P,z\) commute. For fixed \(z\) the braces equal the log ratio defining \(G_L\) plus \(D(P_i\Vert P_i^{e^z})\), where \(P^w_{ij}=A_{ij}w_j/w(O(i))\). All defects can vanish simultaneously. This proves (24).

If the row assertion fails, a small uniform perturbation gives a positive probability satisfying every strict reverse inequality. Maximize \(t\) under
\[
 \sum w_i=1,\qquad w_i\ge t\ge0,\qquad(qA-R)w\ge t\mathbf1 .
\]
There is a vertex with positive \(t\). An invertible active system has integral entries bounded by \(q\) in absolute value, determinant at most \(B_n\) in absolute value by expansion, and an integral right side. Cramer's rule gives \(t\ge1/B_n\). Hence \(\log w\) after pinning belongs to \(L_n\mathcal L\), contradicting the claimed threshold. The forward implication from the row assertion follows by testing \(w=e^z\). \(\square\)

**Sharpness and rigidity.** For \(I(N,d_0)\), \(N\ge qd_0+1\), take the walk relation above. The step-\(d_0\) prefix construction of Pillar 8, (28), uses uniform input and uniform offsets \(0,d_0,\ldots,(q-1)d_0\). The \(q\) final neighborhoods are disjoint. For every \(P\), taking \(Q=TP\) with that prefix \(T\) gives exactly \(\log q\) gain and zero transport charge. Constant \(z\) bounds \(G_L\) from above by \(\log q\), so equality holds for every \(L\). For \(N>qd_0+1\), the optimized test (3.3) of Pillar 18 fails for every candidate probability \(p\). Summing that test over roots would give \((q-1)d_0\ge(1-1/q)(N-1)\).

For the tight interval \(R=J-I\). At any minimizing \(z\), \(w=e^z/\sum e^{z_j}\) satisfies \(Mw\ge\mathbf1\). All rows bind by the column sums, so \(w=U\). Every minimizing channel in (24) must then be uniform on each outgoing row since each Gibbs defect must vanish. For this channel \(h_\mu(Q)\le\log(n-1)\), with equality only at uniform off-diagonal active rows. If \(L>0\), attaining \(\log q\) also forces \(\mu Q=\mu P\), hence \(M^\top\mu=\mathbf1\) and \(\mu=U\). This identifies every optimizer. The same argument works for the towers (10), using the uniform off-diagonal \(Q\) for the optimal uniform \(P\) and the already proved equivalence or the row sums for the threshold.

### Theorem 6. A multistep certificate allowing overlaps and moving inputs

Let \(T\) be any stochastic prefix kernel supported on lengths \(0,\ldots,q-1\). For a law \(\mu\) put \(m'=\mu T\) and
\[
 b_{xy}=\sum_{z:z\to y}T_{xz},\qquad
 C_T(\mu)=\sum_z\min_{y\in O(z)}
     \sum_{x:\mu_xT_{xz}>0}\mu_x T_{xz}\log(1/b_{xy}).             \tag{25}
\]
All logarithms in nonempty sums are finite. Let \(R\) contain the endpoints of these prefixes followed by one arc, as well as \(A\), and stay off the diagonal. If \(m'=\mu\), then \(C_T(\mu)\ge\log q\) suffices for weighted CH. More generally suppose, for \(z\in L_n\mathcal L\),
\[
 \operatorname{Lip}^{\to}\!\left(i\mapsto\log e^z(O(i))\right)\le K,
 \quad\operatorname{Lip}^{\to}(f)=\max_{i\to j}(f_j-f_i).
\]
Then it suffices that
\[
                    C_T(\mu)-K W(m',\mu)\ge\log q .              \tag{26}
\]
One can take \(K=L_n\) if for each arc \(i\to j\) there is an injection \(O(j)\to O(i)\), \(y\mapsto x\), with \(d(x,y)\le1\). Without this hypothesis one can always use \(K=\log(\max_i |O(i)|/\min_i |O(i)|)+L_n\operatorname{diam}D\).

There is also a direct kernel contraction version. Put \(\Delta^+=\max_i |O(i)|\) and \(\tau(P)=\max_{i\to j}W(P_i,P_j)\). It suffices that for every Gibbs channel \(P=P^{e^z}\), \(z\in L_n\mathcal L\),
\[
 C_T(\mu)-\operatorname{TV}(m',\mu)\log\Delta^+
                -L_n\tau(P)W(m',\mu)\ge\log q.                    \tag{27}
\]
One may bound drift after any common suffix \(P_1\cdots P_k\) by the product of its contraction coefficients times the drift before the suffix, whenever that factorization is used for the two outputs in (24).

**Proof.** Generate \(X\sim\mu,\ Z\sim T_X,\ Y\sim P_Z\) and put \(Q=TP\). Given \(X=x,Y=y\), the posterior of \(Z\) lives in \(I(y)\). Its KL divergence from \(T_x\) is at least \(-\log b_{xy}\) by conditioning. Therefore
\[
 h_\mu(Q)-h_{m'}(P)=I(Z;Y\mid X)
 \ge\sum_{x,z,y:\,\mu_xT_{xz}P_{zy}>0}\mu_xT_{xz}P_{zy}\log(1/b_{xy})
 \ge C_T(\mu).
\]
For \(w=e^z,\ P=P^w\), set \(f_i=\log w(O(i))=H(P_i)+P_i z\). The Gibbs inequality at \(R_i\) and \(\mu Q=m'P\) give
\[
 \sum_i\mu_i\log\frac{w(R_i)}{w(O(i))}
 \ge C_T(\mu)+(m'-\mu)f\ge C_T(\mu)-K W(m',\mu).
\]
The last step is (19). Summing \(e^{z_y}\le e^{L_n}e^{z_x}\) along an injection proves the first Lipschitz estimate. The range of \(z\) gives the other. Apply Theorem 5. For (27) instead compare the mean row entropies by their range, then use \(W(m'P,\mu P)\le\tau(P)W(m',\mu)\) from Pillar 18, §5. The Gibbs channels suffice by the simultaneous minimization in (24). Iteration proves the suffix assertion. \(\square\)

**A positive transport charge for every cutoff.** Put \(k=q+1,\ n=2qk+2\), and on \(\mathbb Z_n\) take steps \(1,2,2k\). The graph is strong and free by the step sum. Translation supplies the injections. Let \(\mu\) be uniform on even vertices, \(U_0=\{0,\ldots,q-1,k\}\), and \(\epsilon=1/(16 B_n k)\). At even vertices use uniform offsets \(2U_0\) with probability \(1-\epsilon\), and offset 1 otherwise. At odd vertices hold. These are legal prefixes, including offset \(2k\) by one step. Every stationary input for this \(T\) is supported on odd vertices and has \(C_T=0\). But
\[
 m'=(1-\epsilon)\mu+\epsilon\,U_{\rm odd},\quad W(m',\mu)=\epsilon .
\]
The lower bound is TV and a unit step from odd to even realizes it.

At \(\epsilon=0\), final step 1 has distinct parity from the other two. The two sets \(U_0+1,U_0+k\) meet only at \(k+1\) modulo \(n/2\). For either even last step exactly one of the \(k\) equally likely preceding offsets at a given even \(z\) gives the double output. Thus \(C_0=\log k-(\log2)/k\) in (25), although the maximum over active rows is \(2/k>1/q\). For old positive terms \(b_{xy}^\epsilon\le(1+k\epsilon)b_{xy}^0\). Dropping nonnegative new terms yields \(C_T\ge(1-\epsilon)(C_0-k\epsilon)\). Now
\[
 C_0-\log q\ge(1-\log2)/k>1/(4k),\qquad
 (C_0+k+L_n)\epsilon\le2 B_n\epsilon=1/(8k).
\]
Use \(\log(k/q)\ge1/k\) by integration and \(\log2<3/4\) by the strict trapezoid upper bound for \(1/x\) on \([1,2]\). Also \(C_0\le k,\ 2k\le B_n,\ \log B_n\le B_n\). This proves (26) strictly with \(W>0\), while \(2(1-\epsilon)/k>1/q\) still violates the pointwise overlap ceiling. The separation concerns this **same prefix**. The graph also has a regular degree calculation. No separation of all possible graph certificates is inferred.

## 7. Two forward actions and displacement convexity

Use the incidence map \(\partial j\) with incoming flux positive. For absolutely continuous probability curves write \(\dot\mu=\partial j,\ j_e\ge0\) almost everywhere. The linear Benamou–Brenier formula is
\[
               W(\mu_0,\mu_1)=\inf\int_0^1\sum_e j_e(t)\,dt.      \tag{28}
\]
Integration gives a feasible static flow of the same cost. Conversely use the constant optimal flow in the arc version of (19) and interpolate the endpoints linearly. The straight segment is a constant-speed forward geodesic by (19). Relative entropy against a positive reference is convex on this chosen geodesic.

There is no universal convexity along **all** such geodesics. Use a \(C_g\) with two vertices in each of the classes immediately preceding and following a singleton \(o\), all other classes singleton, and complete joins. The two uniform laws on the double classes are distance two apart, with both legs through \(\delta_o\) of length one. The concatenated straight segments at equal speeds form a geodesic by equality in the triangle inequality. Relative entropy to the uniform law is \(\log(n/2)\) at each endpoint and \(\log n\) at the midpoint. Enlarging both double classes to size \(a\) gives excess \(\log a\) at fixed distance two. Thus no finite lower displacement curvature bound depending only on \(q\) holds on every geodesic in the convention with correction \(-K t(1-t)W^2/2\).

### Theorem 7. Tangent energy and the directional cost of a return

Choose a positive circulation \(c_e\) on the arcs of a strong graph with \(n>1\), normalized by \(\sum c_e=1\). Such a circulation exists by summing cycles through the arcs. Let \(\pi_x=\sum_{x\to y}c_{xy}\) and \(\rho_x=\mu_x/\pi_x\). With \(\Lambda(a,b)=\int_0^1 a^s b^{1-s}\,ds\) the logarithmic mean, extended by zero when a coordinate is zero, define
\[
 \mathsf D_+(\mu_0,\mu_1)^2
  =\inf_{\dot\mu=\partial j,\ j\ge0}\int_0^1
       \sum_{x\to y}\frac{j_{xy}^2}{c_{xy}\Lambda(\rho_x,\rho_y)}\,dt.             \tag{29}
\]
A zero denominator permits only zero flux, of cost zero. This is a one-sided choice inspired by [Maas's reversible construction](https://arxiv.org/abs/1102.5238). The sign constraint and the directed arcs are part of the definition. We make no reversible gradient-flow assertion for it.

On the interior this gives a finite directed distance and \(W\le\mathsf D_+\). For every zero-sum vector \(b\) its tangent at \(\pi\) satisfies
\[
 \lim_{\epsilon\downarrow0}\frac{\mathsf D_+(\pi,\pi+\epsilon b)^2}{\epsilon^2}
 =E_c(b)=\min_{j\ge0,\ \partial j=b}\sum_e j_e^2/c_e
 =\sup_\phi\left(2b\cdot\phi-\sum_{x\to y}c_{xy}(\phi_y-\phi_x)_+^2\right).       \tag{30}
\]
For an admissible walk of length \(1\le t\le q\) from \(x\) to \(y\),
\[
 E_c(\delta_y-\delta_x)\le\sum_{e\ {\rm on\ walk}}1/c_e,\qquad
 E_c(\delta_x-\delta_y)\ge(g-t)^2 .
\]
On \(C_g\) with \(c_e=1/g\) the exact forward and return energies are \(gt\) and \(g(g-t)\). Their ratio in the return-to-forward order is \((g-t)/t\).

**Proof.** The weighted arithmetic mean bound \(\Lambda(a,b)\le(a+b)/2\) and balance give \(\sum c_e\Lambda\le1\). Cauchy–Schwarz in space and time and (28) give \(W\le\mathsf D_+\), also for finite-action boundary curves. Interior endpoints permit the linear path and a constant feasible arc flow with denominators bounded below. Concatenating near-minimizers with time fractions proportional to their square-root energies proves the triangle inequality by quadratic time rescaling, with zero lengths handled by a limit. Separation follows from \(W\).

For the upper limit in (30) use a constant flux \(\epsilon j\) along the linear interpolation. For the lower limit choose curves of action within \(o(\epsilon^2)\) of the infimum. The upper bound ensures action \(O(\epsilon^2)\), so the total transported flux integrated on any initial interval is \(O(\epsilon)\) by the same Cauchy–Schwarz estimate. All coordinates stay uniformly \(O(\epsilon)\) from their initial values. Consequently the means are \(1+O(\epsilon)\) uniformly. Integrating the flux and dividing by \(\epsilon\) gives a feasible static flow, and Jensen bounds its energy by \((1+O(\epsilon))\) times the rescaled action. Minimization of each scalar quadratic against \(2(\phi_y-\phi_x)j_{xy}\) gives the dual. Strong duality follows from strict feasibility by adding a positive circulation to a feasible flow, on the zero-sum range of \(\partial\).

The walk is simple by freeness and carries a unit forward flow. Every return flow has total flux at least \(d(y,x)\ge g-t\) by (28), so Cauchy–Schwarz gives the lower bound. On a cycle any extra feasible flux beyond the forward segment is a nonnegative constant around the cycle, increasing the energy. The two segment lengths give the answers. \(\square\)

For the scaled score kernel on a strong graph one may use \(c_{ij}=S_{ij}/\sum_{x\ne y}S_{xy}\) on arcs. Loop deletion leaves a circulation and gives the reference law \(\pi_i=a_i/f'\) of Theorem 1. Changing the scaling parameter can therefore change the base law of the tangent problem.

**What entropy descent generates.** At an interior law, minimize half the instantaneous action in (29) plus the instantaneous derivative of \(D(\mu\Vert\pi)\). The latter is \(\sum j_{xy}(\log\rho_y-\log\rho_x)\). Independent minimization on each half-line gives
\[
 j_{xy}=c_{xy}\Lambda(\rho_x,\rho_y)(\log\rho_x-\log\rho_y)_+
       =c_{xy}(\rho_x-\rho_y)_+ .
\]
Thus the velocity is \(\partial j\), and entropy dissipation is
\(\sum c_{xy}(\rho_x-\rho_y)_+(\log\rho_x-\log\rho_y)_+\).
It vanishes only at equilibrium, since nondecreasing density along every arc of a strong graph is constant. The positive part matters. On \(C_g\) put \(\rho_0=1+(g-1)a\) and all other densities \(1-a\), \(0<a<1\). Instantaneous descent sends flux only on \(0\to1\). For a second example put \(\rho_0=1-(g-1)a\), all others \(1+a\), \(0<a<1/(g-1)\). Descent now sends flux only on \(g-1\to0\), so vertex \(1\) has zero derivative. The usual forward continuous-time unit-rate walk has derivative \((\rho_0-\rho_1)/g=-a\) there. Even on tight cycles the action therefore gives a nonlinear entropy evolution distinct from the forward walk.

## 8. What survives reversal inside a fiber?

### Theorem 8. Coincident scaling data with different weighted scores

For every cutoff there are strong free graphs with identical capacity curves, permanent polynomials and labeled Sinkhorn diagonals for \(M_t\) at every \(t>0\), and identical directed round-trip functionals for all laws and all \(p\), with different \(v_q\) and \(\delta^+\). There are also pairs unrelated by global reversal with equal capacity curves, permanent polynomials and labeled Sinkhorn diagonals, equal multisets of paired incoming and outgoing distance histograms, and different \(v_q\). For the latter pairs even the diagonal-marginal bridge values \(F_K(r,r)\) agree for every law \(r\) on the common labeling, for \(K=M_t,A,K_\beta\).

**Proof, first pair.** Fix \(r_0\ge2\). Put \(H=C_g\) with \(r_0\) additional independent sources sending to every core vertex, and let \(h=g+r_0\). Then \(v_q(H)=1\) by the uniform core input and the uniform core dual law, since the sources have no incoming arcs. In \(H^\top\) the \(r_0\) new sinks give \(v_q(H^\top)\le1/r_0\), attained by the uniform input on those sinks. Here the superscript denotes reversal. Take \(X=C_g[H,\ldots,H]\) and \(Y=X^\top\). These graphs are strong and free. By (1) and constant row and column sums of the compressed games,
\[
 v_q(X)=1,\quad v_q(Y)=\frac{q+1/r_0}{g}<1,\quad
             \delta^+(X)=h+1,\quad \delta^+(Y)=h.
\]
Every vertex has at least one direction of eccentricity \(g\), since a core vertex cannot reach an internal source and a source cannot be reached from any other internal vertex without a base return. Both diameters are \(g\). Reversal transposes the reference matrices and optimal tables with equal margins. It preserves the permanent, capacities by (3), and labeled scaling diagonals. Also \(W_p^Y(\mu,\nu)=W_p^X(\nu,\mu)\). Thus the entire sum in both directions agrees, and the Wasserstein diameter is the graph diameter, attained by point masses. In particular neither the full symmetric return data nor these scaling summaries decide equality in weighted CH.

**Independent reversal.** In (7) suppose \(r=c\) pointwise. Transpose a chosen internal kernel and its internal table. The residual row and column vectors in that fiber switch, with equal totals. The same \(T\) is feasible, and the objective is unchanged. Applying this twice gives equality of minima, including infeasibility. Uniqueness implies that the internal optimizer transposes and other internal optimizers stay unchanged. This preserves every labeled diagonal. Equation (8) is unchanged since every child rook number is transpose-invariant. The same argument applies to capped distance kernels because truncation commutes with transposition. Equation (6) also exhibits the missing orientation data, since \(R_i(\lambda)\) cannot distinguish a matrix from its transpose.

**Second pair.** Put \(L=q+2\) and use outer cycle \(C_L\). Place \(H\) at positions \(0,1\) in \(X'\), at \(0,2\) in \(Y'\), and \(H^\top\) elsewhere. Size, freeness and strong connectivity are immediate. All cross distances depend only on the outer positions and all fiber sizes are the same. The multiset of ordered pairs of incoming and outgoing distance histograms is therefore identical. This gives, in particular, both profiles of \(W_p\) between a rooted point and the uniform law with the same matching of roots for every \(p\). The preceding argument applies on the original common vertex labels separately from this matching. The skeleton has length \(L\) and the diameters equal \(L\).

Write \(a=1,\ b=1/r_0\) and let \(t_i\) be the corresponding child values. For any such cyclic word the equations
\[
                    q x_{i+1}+t_i x_i=1                         \tag{31}
\]
have a positive solution, as do the transpose equations. Indeed the maps \(x\mapsto(1-t_i x)/q\) preserve \([0,1/q]\), map it away from zero and compose to a strict contraction around the circle. Pairing the two equations shows that the total masses agree, so the common sum \(Z\) equals \(1/v_q\) by (1) and normalization. Expanding (31) for one lap gives
\[
 Z=\frac{\displaystyle\sum_{k=0}^{L-1}\frac{(-1)^k}{q^{k+1}}
                          \sum_i\prod_{j=0}^{k-1}t_{i+j}}
                    {1-(-1)^L\prod_i t_i/q^L}.                   \tag{32}
\]
For \(2\le k\le L-2\), there are \(k-1\) contiguous cyclic \(k\)-windows containing both \(a\)'s in \(X'\), versus \(k-2\) in \(Y'\). This counts the possible starting positions on the shorter separation, with no window long enough to go the other way. Each marked position occurs in \(k\) windows. Thus the difference of the two product sums is \((a-b)^2 b^{k-2}\). Outside this range it vanishes. Consequently
\[
 Z_{X'}-Z_{Y'}=
 \frac{(a-b)^2}{q^3}
 \frac{\sum_{j=0}^{L-4}(-b/q)^j}{1-(-1)^L a^2 b^{L-2}/q^L}>0.
\]
They cannot be isomorphic. For \(L>4\), reversal changes the number of vertices of outdegree \(h\), since it exchanges the counts of the two child types. When \(L=4\) the complement of an adjacent pair is adjacent, so the reversal of \(X'\) has the same value as \(X'\). Neither possibility identifies \(Y'\) with the reversal. \(\square\)

**Scope of the obstruction.** The full labeled one-way transport metric determines \(A\) by its unit point distances, and the full scaled matrix determines the support as well. The separated quantities discard direction or the placement of the internal orientations. They do not rule out a proof of \(v_q\le1\) from a stronger invariant. In particular these examples do not put values on opposite sides of one. What remains for a general proof is to control the row choice and the entire output optimization in (15), or equivalently the priced entropy gap in (24) for \(R=J-I\). None of (4), (12) or (20) alone supplies that control.

## 9. Reproduction and limits of the verification

The proofs above cover all integer cutoffs. The [standalone verifier](verify_astra_datg28.py) checks concrete instances and finite identities. It does not certify the analytic limiting arguments or replace the proofs. From the repository root run

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg28_directed_optimal_transport_sinkhorn_schrodinger_allq/verify_astra_datg28.py
```

The seven groups have the following scope.

| Group | Exact checks |
| --- | --- |
| Support | Missing and unsupported cycle covers, an unsupported positive off-diagonal entry, and prescribed nonuniform marginals |
| Regular kernels | Tight intervals of widths 1 through 4 and cutoffs 2 through 9, two-level towers, row sums of Gibbs kernels at rational temperature parameter \(e^{-\beta}\), transfer traces against matching enumeration for order at most 12, and Bethe comparisons by clearing exponents |
| Scaling | Quadratic scaling identities, the local CH bound, both orders in (15), and the integer inequalities behind the large examples through cutoff 12. Small unequal substitutions check (6) before minimization and (8) by independent enumeration |
| Bridges | Nonuniform cycle equations, consistency polynomials for unequal tight fibers by degree-bounded interpolation, and exponentiated (7) on prescribed integer-mass tables through cutoff 7 |
| Transport | Integer assignment primal and dual solutions, the one-potential dual for \(W\), polygonal equality witnesses through cutoff 13, all cycle tangent times, and partial transport composition against direct assignment through cutoff 8 |
| Entropy | Prefix multiplicities, rational loss bounds, a nonzero directed drift and a dual potential, interval partitions and the long-interval obstruction through cutoff 12 |
| Reversal | Full primal and dual score laws, incoming and outgoing distance profiles, quadratic scaling factors and the cyclic word difference through cutoff 8. Child matching polynomials are checked at enough integer points for degree interpolation for \(g\le5\) |

For transport, atoms have equal rational mass and repeated labels are allowed. A permutation gives a primal coupling, and the solver checks every dual inequality and equality of the two objectives. For \(p=1\) it further constructs \(\phi(y)=\min_i(d(x_i,y)-u_i)\) from the assignment row prices and verifies (19) on the original vertices. For quadratic scalings the arithmetic is in pairs of fractions with the single reduction \(s^2=D,\ s>0\). All sign tests reduce to rational comparisons. Large examples use their factored certificates, without constructing the large adjacency matrices. No numerical optimization, entropy approximation or floating-point tolerance enters the checks.

The timed Linux run completed all seven groups in 1.00 second, with peak RSS 18,068 KiB, exit status 0 and no warnings. The run used bytecode suppression and left no `__pycache__` in this directory.

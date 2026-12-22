# Turn 63 · Local triangle certificates and simultaneous mass release

**OPEN · Unrestricted target.** I do not have a proof of \(2T_3\ge(3a-1)_+^2\), its unrestricted triangle-cut relaxation, the all-\(q\) conjecture or the unrestricted real-axis inequality. No vector with negative defect passing all the proposed triangle cuts is exhibited here. Each status label covers the statement and argument that follow it. The [exact lab](dag_turn63_global_datg_lab.py) checks the rational identities and certificates.

**PROVED · Main results.** The mixed triples with two vertices in a set can pay for the failure of row equalization inside the set. This yields a local sum-of-squares certificate, a fractional packing theorem and an exact scalar optimum for the 42-site Pauli lift. The construction allows arbitrary orientations across a complete join. A separate recursion covers arbitrarily deep gap substitutions. For the specified \(2C_4\) gap, the real-axis inequality holds throughout the positive branch, even after arbitrary splitting of its four equal classes.

**KILLED · Local reconstruction.** Even on the optimal face with zero defect, scalar distributions on every bounded set of edge coordinates need not come from one distribution on all coordinates. The separation already occurs with five directions. The objective is still sharp on those examples.

**PROVED · Deletion.** Weight and rate stationarity strengthen [Turn 62](dag_turn62_global_datg.md) from selected forest leaves to every vertex, with an obstructing row different from the vertex itself. Simultaneous release has a strictly positive cross term. I give exact necessary conditions for independent deletions, for their capacity conflicts and for changes that may use a repaired row as a head.

## 1. PROVED · Exact quadratic conventions

Let \(x_i>0,\ \sum x_i=1,\ X=\operatorname{diag}x\). A scalar kernel satisfies \(C\ge0,\ C+C^T\le J,\ Cx=a\mathbf1\). For the full inequality zero masses can first be deleted and rows with surplus reduced to the floor. Write
\[
 W=J-G=C+C^T,\quad S=W/2,\quad K=(C-C^T)/2,\quad
 d=Gx,\quad g=x^Td=1-2a,\quad h=(1-3g)/2=3a-1 .
\]
In the vector problem put \(U_{ij}=2K_{ij}=W_{ij}u_{ij}\), where \(u_{ij}=-u_{ji}\) are vectors of norm at most one, zero on the diagonal and on absent edges. With a fixed unit vector \(c\), impose
\[
                  r_i=\sum_j x_jU_{ij}=(d_i-g)c.                 \tag{1}
\]
Equivalently use the Gram matrix of \(c\) and the edge vectors, with the row identities imposed as vector identities. The scalar model has \(c=1\). All sums with independently sampled indices use their \(x\) weights unless a product of weights is written explicitly.

Define
\[
 \begin{split}
 L_{ijk}={}&W_{ij}W_{jk}W_{ki}
 +W_{ij}\langle U_{jk},U_{ki}\rangle
 +W_{jk}\langle U_{ki},U_{ij}\rangle
 +W_{ki}\langle U_{ij},U_{jk}\rangle,\\
 \mathcal C={}&\tfrac14\mathbb E_{ijk}L_{ijk},\qquad
 D=\mathcal C-h_+^2.
 \end{split}                                                     \tag{2}
\]
In the scalar case \(L_{ijk}/4=C_{ij}C_{jk}C_{ki}+C_{ik}C_{kj}C_{ji}\) and \(\mathcal C=2\operatorname{tr}((CX)^3)\). The forward triangle cut is \(L_{ijk}\ge0\) on distinct sites. The repeated-index terms follow from the boxes. Explicitly
\[
 \mathcal C=\ell+
 6\sum_{i<j} x_i x_j(x_iS_{ii}+x_jS_{jj})(S_{ij}^2-\|K_{ij}\|^2)
 +6\sum_{i<j<k}x_i x_j x_k\,L_{ijk}/4,\qquad
 \ell=2\sum_i x_i^3S_{ii}^3.                                    \tag{3}
\]
The coefficient of an **unordered** two-way triangle is \(6x_i x_j x_k\). If \(\tau_{ijk}\) multiplies that triangle the residual coefficient is \(6x_i x_j x_k-\tau_{ijk}\).

**PROVED · Relation to the proposed budget.** Compress \(X^{1/2}GX^{1/2}\) and each \(X^{1/2}K^{(r)}X^{1/2}\) to \(\sqrt x^\perp\), writing the compressions as \(G_P,K_P^{(r)}\). On (1),
\[
 D=\underbrace{2a^3-\tfrac14\operatorname{tr}(G_P^3)-h_+^2}_{\mathrm{Budget}}
       -3\sum_r\operatorname{tr}((-G_P)(K_P^{(r)})^T K_P^{(r)}).
\]
To see this, choose the first coordinate along \(c\). The symmetric matrix \(X^{1/2}SX^{1/2}\) plus the first skew matrix is block upper triangular with diagonal blocks \(a,-G_P/2+K_P^{(1)}\). The remaining skew matrices kill \(\sqrt x\), so only the compressed symmetric block occurs in their quadratic terms. Expand the cubic trace using transpose symmetry. Thus the vector minimum of \(D\) is the budget minus the maximum feasible gain called \(\mathrm{DualRowTri}\) in the question.

### 1.1. PROVED · Triple reweighting as a matrix on each star

Put \(\delta_i=d_i-g,\ \sigma^2=\mathbb E\delta_i^2,\ Z=\mathbb E G_{ij}G_{jk}G_{ki}\), and set
\[
 J_G=-Z+\tfrac34\mathbb E_{\ell ij}G_{ij}
                (W_{\ell i}W_{\ell j}+\langle U_{\ell i},U_{\ell j}\rangle).
\]
Even without (1) the identity is
\[
 \boxed{\quad\mathcal C=h^2+\tfrac94\sigma^2+J_G
                         -\tfrac34\mathbb E\|r_i\|^2 .\quad}     \tag{4}
\]
Indeed the constant term of (2) is \((1-3g+3\mathbb E d_i^2-Z)/4\). Its variable term is
\(-\tfrac34\mathbb E W_{ij}\langle U_{\ell i},U_{\ell j}\rangle\). Split \(W_{ij}=1-G_{ij}\) and expand \(\mathbb E G_{ij}W_{\ell i}W_{\ell j}=g-2\mathbb E d_i^2+Z\). Under (1), (4) gives [Neon Round 5, Theorem 1](neon_fredholm/neon_fredholm_round5_report.md) with the extra \(h^2-h_+^2\) in the clipped defect.

Take a symmetric tensor \(\theta_{\ell ij}\ge0\), zero on repetitions. Subtract \(\mathbb E\theta L/4\) from \(D\), so \(\tau_{ijk}=6x_i x_j x_k\theta_{ijk}\). The remaining constant and quadratic terms on (1) are
\[
 \begin{split}
 A_\theta={}&h^2-h_+^2+\tfrac32\sigma^2-Z+
  \tfrac14\mathbb E(3G_{ij}-\theta_{\ell ij} W_{ij})W_{\ell i}W_{\ell j},\\
 Q_\theta={}&\tfrac34\mathbb E(G_{ij}+\theta_{\ell ij}W_{ij})
                        \langle U_{\ell i},U_{\ell j}\rangle .    \tag{5}
 \end{split}
\]
The modified gap depends on the pivot. Symmetry of \(\theta\) couples the three stars. There is no upper constraint \(\theta\le1\).

For clarity, write \(Q_\theta=s^T H_\theta s\) in the scalar coordinates \(s_e=u_{ij}\), \(e=i<j\) active, by substituting the signed incidences \(U_{\ell i}=\pm W_{\ell i}s_e\) into (5). Let \(N\) span the nullspace of the homogeneous equations \(B s-\delta s_0=0\), where \(Bs=r\). An exact SOS certificate with these triangle multipliers and normalized box prices \(\lambda_e\ge0\) is equivalent to
\[
 N^T\begin{pmatrix} A_\theta-\sum\lambda_e&0\\
              0&H_\theta+\operatorname{diag}\lambda\end{pmatrix}N
                  \succeq0 .                                    \tag{6}
\]
In fact subtract \(\sum\lambda_e(s_0^2-s_e^2)\) and restrict the quadratic to the linear subspace. A Gram factor gives the squares. Conversely every identity of this form restricts to a positive semidefinite matrix. The prices in the question are \(\Lambda_e=4\lambda_e/W_e^2\). This is a certificate criterion and needs no dual attainment assumption.

### 1.2. PROVED · Exact certificates on the two named gaps

**Rook gap \(K_4\square K_3\).** Use uniform weights, half diagonal and gaps between distinct cells sharing either coordinate. Here \(a=7/24\), hence the target is zero. Take the multipliers in (3), with \(\tau=6/12^3\) on the 24 active triples and \(\Lambda=6/12^3\) on the active pairs. The remaining square is the constant \(\ell=1/576\). This bound is attained. Label the three matchings on four letters by the signs \(+,+,-\). On an active pair multiply its matching sign by the skew sign \(B_{rs}\) on its second coordinates, where \(B_{01}=B_{12}=B_{20}=1\). Each row sums to zero in \(U\). On every active triple the three first coordinates use different matchings and the three cyclic second-coordinate signs agree, so \(L=0\). All boxes saturate. Thus \(\min D=1/576\) and the maximum quadratic gain is \(31/576-1/576=5/96\).

**Gap \(2C_4=\operatorname{Circ}(8,[2])\).** Here \(a=3/8,\ Z=\sigma^2=0\). Take \(\tau=0\). For each ordered \((\ell,i,j)\) put \(w=x_\ell x_i x_j G_{ij}W_{\ell i}W_{\ell j}\). The exact decomposition is
\[
 D=\tfrac38\sum_{\ell ij}w\left(
 \|u_{\ell i}+u_{\ell j}\|^2+
 (1-\|u_{\ell i}\|^2)+(1-\|u_{\ell j}\|^2)\right).               \tag{7}
\]
Only off-diagonal active spokes occur with positive weight. Thus \(\Lambda_e\) is \(3/2\) times the sum of \(w\) over occurrences of the spoke \(e\). Equivalently it is \(12/8^3\) on the 16 edges between the two components of the gap and zero on the four remaining active edges. This follows by counting two choices of the other endpoint of the gap, two orders and two pivots on \(e\).

The two bipartitions of the two gap components give four cells of mass \(1/4\). Number them so the gaps are between opposite cells. Use \(U=0\) within cells and \(U=1\) from each cell to the next modulo four, with reverse sign on reversal. This equalizes the rows and kills every term of (7). Thus the gain equals the budget \(3/32\). Section 5 also proves the real-axis inequality for this entire fixed-gap problem.


## 2. PROVED · A local certificate using mixed triples

For a nonempty set \(A\) of mass \(p\), use its conditional law on internal indices. Subscripts \(A\) on \(d,g,h,\sigma,r,J\) always use that law. In particular \(h_A=(1-3g_A)/2\) is signed. Let \(\mathcal C[A]\) be the contribution to (2) from triples with **at least two positions** in \(A\). Write
\[
 b_i=\sum_{\ell\notin A}x_\ell G_{i\ell},\quad
 e_i=b_i-\mathbb E_A b,\quad f_i=d_{A,i}-g_A+e_i/p,\qquad
 V_i=\sum_{\ell\notin A}x_\ell U_{i\ell}.
\]
In (1), subtract the mean over \(A\). By skew symmetry the internal \(r_A\) has mean zero, so \(V_i-\mathbb E_A V=p(f_i c-r_{A,i})\).

Define the following nonnegative forms, with \(i,j\) sampled inside and \(\ell\) summed outside with its original mass.
\[
\begin{split}
 L_A^{\rm ext}
   &=\mathbb E_{A,i,j}\sum_{\ell\notin A} x_\ell W_{ij}
       (W_{i\ell}W_{j\ell}-\langle U_{i\ell},U_{j\ell}\rangle),\\
 H_A^{\rm ext}
   &=\mathbb E_{A,i,j}\sum_{\ell\notin A} x_\ell G_{j\ell}
       (W_{ij}W_{i\ell}+\langle U_{ij},U_{i\ell}\rangle),\\
 B_A&=\mathbb E_{A,i,j}\sum_{\ell\notin A}x_\ell G_{j\ell} W_{ij}W_{i\ell}.
\end{split}
\]
Each bracket factors into a nonnegative weight times \(1\pm\langle u,v\rangle\), which splits into a square and two boxes as in (7), with a constant for a diagonal vector.

The key identity is
\[
\boxed{\begin{aligned}
 \mathcal C[A]={}&p^3\left(h_A^2+J_A+\tfrac94\sigma_A^2
             -\tfrac34\mathbb E_A f_i^2
             +\tfrac34\mathbb E_A\|r_{A,i}-f_i c\|^2\right)\\
 &+\tfrac34p^2(L_A^{\rm ext}+2H_A^{\rm ext}-2B_A).
\end{aligned}}                                                   \tag{8}
\]
To verify it, the all-inside terms are \(p^3\) times (4). For two inside, the three possible outside positions and the two cross products give
\[
 \tfrac34p^2\left(L_A^{\rm ext}
   -2\mathbb E_{A,i,j}\sum_{\ell\notin A}x_\ell
                W_{j\ell}\langle U_{ij},U_{i\ell}\rangle\right).
\]
Replace \(W_{j\ell}\) by \(1-G_{j\ell}\). The term with one is \(-2\mathbb E_A\langle r_{A,i},V_i\rangle\) inside the parentheses. Substitution of the centered row equation and completion of the square prove (8). This calculation is valid for soft, nonuniform and nonregular inputs.

### 2.1. PROVED · Fractional packing and the boundary cost

Suppose \(J_A\ge j_A\) has an SOS and box certificate, possibly with internal triangle cuts, **without assuming internal row equations**. A universal choice is \(j_A=-Z_A\) from (7)'s bracket. Put
\[
 l_A=p^3(h_A^2+j_A+\tfrac94\sigma_A^2-\tfrac34\mathbb E_A f^2)
                       -\tfrac32p^2B_A,\qquad
 \ell_A=2\sum_{i\in A}x_i^3 S_{ii}^3 .
\]
For any nonnegative weights \(q_A\) with
\(\sum_{A:\,\#\{i,j,k\text{ in }A\}\ge2}q_A\le1\)
on every contributing triple, counting positions with multiplicity, one has
\[
       \boxed{\quad\mathcal C\ge\ell+\sum_A q_A(l_A-\ell_A).\quad} \tag{9}
\]
Indeed reweight each triangle by its uncovered fraction in (3), and add \(q_A\) times the local identity (8). The same rule applies to repeated-index boxes. This also gives explicit dual coefficients, by summing the box occurrences and retaining the squares of (8). The only optimization in (9) once the local estimates are chosen is linear. A negative defect requires **every** such packing to fall short. For any disjoint family take the selected weights to be one.

A particularly useful set has the property that each external site either has \(W_{i\ell}=1\) for every \(i\in A\), or has \(W_{i\ell}=0\) for every \(i\in A\). No constancy of the **orientation** is required. Then \(B_A=H_A^{\rm ext}=0,\ e_i=0\), giving
\[
 \mathcal C[A]=p^3\left(h_A^2+\tfrac32\sigma_A^2+J_A+
        \tfrac34\mathbb E_A\|r_{A,i}-(d_{A,i}-g_A)c\|^2\right)
       +\tfrac34p^2L_A^{\rm ext}.                               \tag{10}
\]
Even an irregular restriction has a positive square for its row discrepancy. A lower bound on the *equalized* internal problem alone would not justify dropping that square and bounding the remaining expression.

### 2.2. PROVED · A class with gap triangles of arbitrary multiplicity

Take a partition into such sets \(A_i\) with masses \(p_i\), and define \(g_{\rm out}=\sum_{i\ne j}p_i p_j G^{\rm out}_{ij}\) from the binary cross gaps. Suppose
\[
       3g_{\rm out}\ge 1-\sum_i p_i^2,\qquad
       J_{A_i}+\tfrac32\sigma_{A_i}^2\ge0
        \quad\text{whenever }h_{A_i}>0 .                        \tag{11}
\]
Require the second inequality uniformly over the internal orientations, without imposing internal row equations. One sufficient test is \(Z_{A_i}\le3\sigma_{A_i}^2/2\). **There is no internal condition on the other cells.** In (10) keep the cells with \(h_{A_i}>0\), and use the triangle cuts and boxes on all uncovered triples. This gives
\[
 \mathcal C\ge\sum_i p_i^3 (h_{A_i})_+^2
 \ge\left(\sum_i p_i^2(h_{A_i})_+\right)^2\ge h_+^2 .
\]
The middle step is weighted Cauchy. The last follows from
\(h=\sum_i p_i^2 h_{A_i}+(1-\sum_i p_i^2-3g_{\rm out})/2\).
There is no triangle restriction on the outer gap. The statement includes arbitrary weights, gaps inside the cells and variable orientations across the joins, subject to (11). Mixed gap triangles can occur at every outer gap touching a cell with an internal gap. For selected cells the multipliers of their assigned distinct triples are zero if their \(J\) bound uses no triangle cuts. On all remaining triples take the full coefficient of (3). The extra mixed squares and boxes are exactly those in (10).

### 2.3. PROVED · Exact optimum on the 42-site lift

Use the fixed gaps and law in [Round 5, Theorem 3](neon_fredholm/neon_fredholm_round5_report.md). There are four groups with masses
\[
             (35022,37185,34385,35365)/141957.
\]
The first is the rook gap. The other three have ten uniform sites each with gaps at displacements \(4,5,6\) modulo ten, so \(Z_i=0\), \(g_i=3/10\), \(h_i=1/20\). Opposite groups are gaps, neighboring groups are complete joins. The row score is \(a=189599/567828\). Apply (10) to groups 1, 2 and 3 and (3) to the uncovered triples. Thus
\[
 \boxed{\quad \min D=
 \frac{p_0^3}{576}+\sum_{i=1}^3\frac{p_i^3}{400}-(3a-1)^2
       =\frac{135666294247}{953562543864831}>0 .\quad}           \tag{12}
\]
For attainment, use §1.2's matching signs in group zero, the three given interval orientations in the ten-site groups, and orient every join towards the next group. The ten-site internal rows have score \(7/20\) and only diagonal cubic returns. There are no mixed cubic returns. The weights satisfy \(a_i p_i+p_{i+1}=a\) at all four groups. This **scalar** point attains the vector lower bound. This first certificate retains the full triangle multipliers on the 24 rook triples and on the uncovered mixed triples with two rook sites. The latter multipliers can all be removed.

### 2.4. PROVED · Only 24 triangle types are needed, even after arbitrary splitting

On a probability space with **no** row condition define
\[
              \mathcal A=\mathcal C+\tfrac34\mathbb E\|r_i\|^2 .
\]
For a partition with binary constant cross gaps as above, write \(\mathcal C_{\rm sep}\) for the terms with three distinct groups. For \(u\in A_i\) let \(V_u\) be the external skew sum as in (8), using the current space. Then
\[
 \boxed{\quad
 \mathcal A=\mathcal C_{\rm sep}+
   \sum_i\left(p_i^3\mathcal A_i+\tfrac34 p_i^2 L_{A_i}^{\rm ext}
                      +\tfrac34 p_i\mathbb E_{A_i}\|V_u\|^2\right).
 \quad}                                                         \tag{12a}
\]
Indeed \(r_u=p_i r_{A_i,u}+V_u\). The cross term in the squared norm cancels the mixed triangle term
\(-\tfrac32p_i^2\mathbb E_{A_i}\langle r_{A_i,u},V_u\rangle\)
in the proof of (8). All remaining mixed contributions are boxes and squares. This identity can be iterated with no equalization assumption on the descendants. In particular a node with \(W\equiv1\) has \(\mathcal A=1/4\) directly by (4), for any orientations or weights.

Allow each of the 42 labels to split into arbitrary positive masses of the same total, pulling back **only the gap** along the label map. Rates may vary even between copies. Inside group zero, apply (12a) with the 12 old labels as classes. The 12 within-label terms give \(12(1/12)^3/4=1/576\). The only nonzero separated terms are on the 24 original active triangle types. Use their nonnegative cuts, with full multiplier \(6x_u x_v x_w\) for each lifted triple. Thus \(\mathcal A_0\ge1/576\). At the root the group-zero gap degree is constant internally. Equation (10) gives
\[
 \mathcal C[A_0]=p_0^3\big(\mathcal A_0+
       \tfrac34\mathbb E_{A_0}\|r_{A_0}\|^2\big)+\tfrac34p_0^2L_{A_0}^{\rm ext}.
\]
The three other groups still have triangle-free internal gaps, and three distinct root groups contain a gap. This proves (12) with **zero multipliers on every other triangle**, including within-label and two-label triples. Pulling back the attaining scalar rates proves exactness after every such splitting. This includes the equal ninefold splitting in [Neon Round 6, Theorem 2](neon_fredholm/neon_fredholm_round6_report.md). The calculation gives a rational certificate and attainment without a floating-point eigenvalue decision.


### 2.5. PROVED · A test for lifting arbitrary reweighted certificates

There is a separate way to handle splitting, valid even for soft cross gaps. Suppose (6) certifies \(D\ge d_*\) on a base with type masses \(p_i\), using \(A_\theta-d_*\) in its first entry. Set \(H^a_{ij}=G_{ij}+\theta_{aij}W_{ij}\). In the following test let \(\lambda_{aj}\) denote the normalized unordered box price and take \(\lambda_{aa}=0\). It suffices that for each type \(a\)
\[
 \tfrac34 p_a\sum_{ij}p_i p_j H^a_{ij} b_i b_j
        +\sum_{j:\,W_{aj}>0}\lambda_{aj} b_j^2/W_{aj}^2\ge0
 \quad\text{if }\sum_j p_j b_j=0,\quad b_j=0\ \text{when } W_{aj}=0.
                                                                    \tag{12b}
\]
Then the bound transfers to every finite splitting of the types, keeping \(\theta\) on triples of distinct types and zero elsewhere. If the base bound is attained, the optimum on each splitting is identical.

Indeed average the fine \(U\) over each pair of types to obtain \(\bar U\). This is skew and obeys (1). The averaged triangle cuts on \(\bar U\) need not be assumed. Use the coarse certificate **after subtracting the cuts**, so only its squares and boxes are evaluated at \(\bar U\). At a fine pivot \(u\) of type \(a\) put
\(b_j(u)=\mathbb E_{v\in j}U_{uv}-\bar U_{aj}\).
Its weighted sum is zero by (1) and its mean over \(u\) is zero in each coordinate. In (5) the fine constant is unchanged. The fine quadratic minus the coarse quadratic is the sum over \(a\) of the conditional expectation of the first term in (12b), summed over vector coordinates. For a distinct active pair \(a,j\),
\[
 W_{aj}^2-\|\bar U_{aj}\|^2
 \ge\mathbb E_{u\in a}\|b_j(u)\|^2+\mathbb E_{v\in j}\|b_a(v)\|^2
\]
by orthogonality of the two centered conditional means under independent sampling. Hence the coarse boxes fund the second terms of (12b), counting each unordered price once. Adding back the actual fine triangle cuts proves the claim. For attainment pull back the coarse solution. A fine triple with two coinciding types then reduces to a coarse repeated-index box. This transfer tests only matrices indexed by a single star in addition to the base certificate.

For both named certificates in §1.2 the lab verifies (12b) by exact Schur pivots even before imposing the zero-sum restriction. Thus the two optima also persist under arbitrary splitting of the original labels.

## 3. PROVED · A recursive bound that does not use rows

Here is a way to supply the \(J\) certificates in §§1–2 at several scales. Use a partition as in §2.2. Write \(b_i=\sum_{j\ne i}p_j G^{\rm out}_{ij}\), take the outer diagonal zero, let \(Z_{\rm out}\) count the outer gap triangles, and write \(g_i=g_{A_i}\). For a pivot in group \(a\), let \(N_a\) be the **other** groups joined to it. For \(i\in N_a\) put
\[
 c_{ai}=\sum_{j\in N_a}p_jG^{\rm out}_{ij}.
\]
Use the unnormalized measure inside \(A_i\). Choose \(\rho_i\) majorizing both the maximum internal gap degree and the largest eigenvalue of its Laplacian
\((L_i f)_u=\sum_{v\in A_i}x_vG_{uv}(f_u-f_v)\).
One can always take \(\rho_i=p_i\), by comparing the quadratic form to the complete weighted graph. If \(J_{A_i}\ge j_i\) without rows, then without rows on the parent
\[
\boxed{\begin{aligned}
 J_G\ge{}&\sum_i p_i^3j_i-Z_{\rm out}
   +\tfrac32\sum_i p_i^2 g_i(1-p_i-3b_i)\\
   &-\tfrac34\sum_a p_a\sum_{i\in N_a}p_i(\rho_i-c_{ai})_+ .
\end{aligned}}                                                   \tag{13}
\]

**Proof.** The gap trace decomposes as \(\sum_i p_i^3 Z_i+3\sum_i p_i^2g_i b_i+Z_{\rm out}\). For a fixed pivot \(\ell\in A_a\) and \(i\in N_a\), put \(v_u=u_{\ell u}\) on \(A_i\) and \(m_i=\mathbb E_{A_i}v\). Relative to the fully aligned value \(2p_i^2g_i\), the loss on gaps inside \(A_i\) is
\[
 \sum_{u,v\in A_i} x_u x_v G_{uv}(1-\langle v_u,v_v\rangle)
 =\sum_{u\in A_i}x_u d^{\rm in}_u(1-\|v_u\|^2)+\langle v,L_i v\rangle_x
 \le \rho_i p_i(1-\|m_i\|^2).
\]
Here \(d^{\rm in}\) is the unnormalized degree. This is a box and a positive semidefinite quadratic on centered vectors. For cross gaps between groups \(i,j\in N_a\) the ordered terms pay at least
\(\sum_{i\in N_a}p_i c_{ai}(1-\|m_i\|^2)\), by (7) on the means. If \(c_{ai}<\rho_i\), bound the remaining loss by setting \(1-\|m_i\|^2\le1\). If \(c_{ai}\ge\rho_i\), the excess is a sum of boxes and variances. A gap from the pivot's own group to an outside group has a zero spoke. Adding the internal pivot contributions proves (13).

In particular \(J_G\ge0\) is inherited if all \(j_i\ge0,\ Z_{\rm out}=0,\ 3b_i\le1-p_i\) and \(c_{ai}\ge\rho_i\) on every join. This is a recursive certificate entirely in the gaps and masses. Even a single level can have many gap triangles. No hypothesis that the orientations respect the partition occurs in (13).

## 4. KILLED · Reconstructing scalar signs from bounded local cuts

This tests a stronger claim than objective validity. The construction below satisfies *all* the triangle cuts in the question, even the four signed versions on arbitrary edge coordinates, and achieves the true optimum. It separates higher cuts without implying a negative objective.

### 4.1. PROVED · Five directions and the first separating inequality

Use the four mass classes from §1.2, and inside each put a copy of the eight-site extremizer there. Use uniform masses on 32 sites. Give the external joins the direction \(v_0\), and give each inner extremizer its own direction \(v_i,\ 1\le i\le4\), in place of the scalar \(+1\). Leave zero coordinates zero. The Gram matrix of these five unit vectors is
\[
                  Y=(5I-J)/4 .
\]
It is positive semidefinite of rank four. The vector row sums are zero by cancellation within each level. The score is \(11/32\). Every signed choice of the five scalar directions yields the same score and
\[
            \mathcal C=4(1/4)^3(1/8)^2=1/1024=h^2.
\]
For a mixed triple the two external directions entering a two-inside triple have opposite cyclic signs, forcing \(L=0\). Three distinct groups include a gap. Thus the vector also has defect zero. Formula (13) proves optimality for **all** vector orientations of this gap under (1), since \(p_i=b_i=c_{ai}=1/4,\ Z_{\rm out}=0\) and the inner gaps have \(J_i\ge0\). The full gap has \(Z=3/64>0\).

Any four of the five direction coordinates have the pair moments of a scalar law. Mix the uniform balanced signs on four letters with independent unbiased signs in proportions \(3/4,1/4\). The off-diagonal correlation is \(-1/4\). Complete unused directions arbitrarily with unbiased signs. Consequently every restriction to at most four edge coordinates is the restriction in moments of a law on **globally feasible optimal scalar orientations**. The direction \(c\) may be chosen perpendicular to the five vectors to realize the zero first moments. Equivalently adjoin a constant coordinate to the Gram matrix.

Choose one positively oriented unit edge from each direction. For five scalar box variables the polynomial
\[
                 2+\sum_{i<j}s_i s_j\ \ge\ 0                     \tag{14}
\]
is valid. Its minimum on the cube occurs at a sign vector by separate affinity. There it equals \(((\sum s_i)^2-1)/2\). On \(Y\) the value is \(-1/2\). Thus this exact pentagonal cut separates the vector point. This answers which higher cut is needed **for this separation**. It does not show that (14) is needed to prove the cubic.

### 4.2. PROVED · No fixed locality recovers the scalar moment hull

For any odd \(m\ge5\), iterate the same equal four-way refinement deeply enough to have at least \(m\) internal nodes, starting at terminal cells with within-cell rate \(1/2\) and zero skew. Assign each internal node one of \(m\) direction labels, using all labels. For each node the two opposite pairs of children are gaps and joins use the sign pattern of §1.2. Use the Gram matrix \((mI-J)/(m-1)\). Each sign assignment preserves row balance, and each refinement divides the excess by four and the twice-trace by sixteen. With equal depth \(d\) one has \(h=1/(2\cdot4^d)\). The induction starts at \(h=1/2,\ \mathcal C=1/4\). At every level (13) certifies \(J\ge0\), and the same mixed-triple calculation proves equality in the vector model.

On any \(m-1\) labels mix uniform balanced signs and independent signs with balanced proportion \((m-2)/(m-1)\). The resulting pair correlation is \(-1/(m-1)\). The laws on smaller sets are consistent under restriction by exchangeability. They lift to global scalar optimizers separately on each tested set. Yet \((m-1)/2+\sum_{i<j}s_i s_j\) on representatives of all \(m\) directions has value \(-1/2\) and is nonnegative on the scalar cube by odd parity. Taking \(m\) larger than any proposed fixed locality gives the separation.

### 4.3. BARRIER · Why this attack cannot give a strict violation

There is a general obstruction to converting the preceding examples into strict violations by changing just their Gram matrix. Suppose the active coordinates are assigned fixed signed multiples of direction labels, with different labels individually balanced in (1), and every contributing triangle involves at most two labels. Its value is affine in one correlation. In the construction each of these affine functions is constant, since flipping one sign never changes its value. No positive semidefinite choice of correlations can lower the trace on that support. A strict kill must change the cost-bearing correlations or the support. A negative answer to scalar reconstruction alone does not give such a kill.


## 5. PROVED · The real-axis question and a finite moment certificate

Use the corrected split of [Turn 62, (16)](dag_turn62_global_datg.md). For a scalar equalized input with \(a\ge1/3\), let \(0<R<1/a\), set \(M=CX\) and
\[
 F_M=-\log\det(I-RM)-RT_1-R^2T_2/2,\qquad T_k=\operatorname{tr}M^k,
 \qquad
 \mathcal B=(1-aR)(e^R-R e^{(1-a)R}+(1/2-a)R^2 e^{(1-2a)R}-1).
\]
Then \(F_M-\mathcal B=F_{S_0}-\mathcal B+\mathcal E\), where \(S_0=a\oplus(-G_P/2)\) denotes the compressed symmetric term. There is no scalar \(F_M\) specified by a general edge Gram matrix. The following all-\(R\) conclusions use the actual nonnegative scalar matrix.

For \(k\ge3\), multiplication of the three exponentials gives
\[
 b_k=k![R^k]\mathcal B
   =(1-ka)\left(1-k(1-a)^{k-2}+\binom k2(1-2a)^{k-2}\right).
                                                                    \tag{15}
\]
In particular \(b_3=h^2\) and **\(b_k\le0\) for all \(k\ge6\)**. At six the bracket vanishes at \(1/3\) and its derivative is \(24(1-a)^3-120(1-2a)^3\ge0\), since \(1-a\ge2(1-2a)\). For \(k\ge7\) use \(k(2/3)^{k-2}\le7(2/3)^5<1\). Thus for any \(N\ge5\),
\[
 \boxed{\quad\frac6{R^3}(F_M-\mathcal B)\ \ge\
 D+\tfrac32 T_4 R+\tfrac65 T_5 R^2
                      -\sum_{k=4}^N\frac{6b_k R^{k-3}}{k!} .\quad} \tag{16}
\]
All omitted matrix traces are nonnegative since \(M\ge0\), and the series converges by the row sum. In particular a strictly positive cubic certificate gives a quantitative small-\(R\) interval by (16) at \(N=5\), even with the two retained traces set to zero. A zero cubic certificate leaves the quartic sign \(6T_4-b_4\) to control. Nothing in (15) proves that sign universally.

### 5.1. PROVED · Entire positive branch for the specified \(2C_4\) gap and all its weighted splittings

Allow the four cells of §1.2 to contain arbitrary positive masses summing to \(1/4\) each. The fixed \(W\) is one inside each cell and across neighboring cells, zero across opposite cells. Let the scalar orientation be arbitrary subject to the boxes and equalization. Then \(a=3/8\). I claim
\[
           -\mathcal E(R)\le F_{S_0}(R)-\mathcal B(R,a)
                        \qquad (0<R<1/a).                       \tag{17}
\]
Here is a proof uniform in both the orientation and \(R\).

Use the cyclic numbering of these four cells, with \(u=U\) on active entries. For a point in a cell let \(s\) be its conditional mean skew sign toward the following cell, and \(t'\) the mean sign **from** the preceding cell. Averaging (1) inside each cell cancels the internal skew and shows that every forward block has the same mean \(t\), which can be taken nonnegative by reversing the numbering. Then
\[
 D=\tfrac3{32}\mathbb E(1-s t')\ge\tfrac3{64}(1-t^2).           \tag{18}
\]
The equality follows from (7). For each cross block of scalar signs, the centered row and column means are orthogonal projections onto orthogonal subspaces in the product measure. Their squared norms sum to at most \(1-t^2\). Averaging blocks gives \(\mathbb E(s^2+(t')^2)\le1+t^2\), proving the inequality.

With \(p=1/4\), the following bounds hold independently of internal orientation.
\[
             T_4\ge4p^4(2t-1)_+,\qquad
             T_5\ge20p^5(2t-3/2)_+.                            \tag{19}
\]
For four distinct consecutive cells the product of the four forward rates is at least one minus the sum of their deficits. Each mean deficit is \((1-t)/2\). For the length-five return insert one step within a cell. Its mean rate is \(1/2\) by the within-cell pair sum, and the product is at least that rate minus the four forward deficits. The cell patterns have multiplicities four and twenty respectively. Other summands are nonnegative.

Set \(u=aR\) for this paragraph. Insert (18)–(19) in (16) at \(N=10\). The resulting polynomial in \(u\) is concave in \(t\) on each of the pieces cut at \(1/2,3/4\). It suffices to check their endpoints. For a polynomial \(\sum c_j u^j\) of degree at most seven the degree-20 Bernstein coefficients are
\[
                B_i=\sum_{j\le \min(i,7)}
                         c_j\binom ij/\binom{20}j,\quad 0\le i\le20 .
\]
The following are the exact minima, reproduced by integer binomials and fractions in the lab.

| \(t\) | Indices | Minimum \(B_i\) |
|---|---|---:|
| \(0\) | all | \(70976098121/5696417664000\) |
| \(1/2\) | all | \(4221203621/5696417664000\) |
| \(3/4\) | all | \(14333642461/3038089420800\) |
| \(1\) | \(2,\ldots,20\) | \(81/243200\) |

At \(t=1\) the other two coefficients vanish. Nonnegativity of the Bernstein basis on \([0,1]\) proves (17), with strict surplus at every positive interior argument. This uses scalar products of rates in (19). The triangle-cut Gram constraints alone do not specify those higher moments.

**OPEN · General real-axis sign.** Equations (15)–(16) reduce a sufficient all-\(R\) test to the cubic, fourth and fifth traces and a known scalar polynomial. Failure of the sufficient test would not disprove the inequality. The estimate (19) uses the specified gap and has no assumed analogue for a general input.


## 6. PROVED · Simultaneous release at a putative negative minimum

Assume now a least failing order for the half-diagonal model, a global negative minimum at that order with free score and weights, and \(0<h<1/8\) there. Impose the least-face choice of [Turn 53 §4](dag_turn53_global_datg.md) if desired. This gives the reciprocal forest, but the estimates below do not require a bound on its degrees. The price equations used here are the finite ones. Write
\[
 P=CXC,\quad t_i=(CXCXC)_{ii},\quad T=T_3,\quad
 \tau=ah-T,\quad \beta_{ij}=C_{ij}(\pi_i-P_{ji}).
\]
From weight and rate stationarity,
\[
 \begin{gathered}
 \pi\ge0,\quad x^T\pi=h,\quad (C^TX\pi)_v=t_v+\tau,\quad
       \sum_i x_i\beta_{iv}=\tau,\\
 C_{ij}>0\ \Longrightarrow\ P_{ji}\le\pi_i,\qquad
 G_{ij}>0\ \Longrightarrow\ P_{ji}\ge\pi_i\qquad(i\ne j).
 \end{gathered}                                                   \tag{20}
\]
Thus off-diagonal \(\beta\) is nonnegative, while \(\beta_{ii}=(\pi_i-P_{ii})/2\) can be negative. Also \(\tau=h(1-a)/2-D/2>0\). By (4), \(Z>3\sigma^2/2\) and in particular \(Z>0\). The variance itself need not be positive by this argument. A positive gap triangle may still carry positive rates. An independent set below has **zero** rates between its distinct members.

### 6.1. PROVED · A diagonal estimate independent of the reciprocal forest

Put
\[
       c_0=1-2h-3a(1-a),\qquad
       K_i(s)=1-2h+3(\pi_i-P_{ii})-\tfrac34 s .
\]
For every vertex, whenever \(0\le s\le\min(x_i,g)\),
\[
                  K_i(s)\ge c_0>3/64,\qquad
                  c_0+3D=3a(3-8a)+6T>0.                       \tag{21}
\]
Here is the part requiring the rate prices. Put \(m=x_i,\ b=a-m/2\). Since \(2T\ge\sum x_i^3/4\) and \(D<0\), \(\sum x_i^3<4h^2<1/16\) and \(m<2/5\). For any old exit \(i\to j,\ j\ne i\), one diagonal step gives \(P_{ji}\ge m C_{ji}/2\), hence \(C_{ji}\le2\pi_i/m\). Pair capacity and weighted Cauchy give
\[
 P_{ii}-m/4=\sum_{j\ne i}x_j C_{ij}C_{ji}
       \le b\min\{2\pi_i/m,\ 1-b/(1-m)\}.
\]
If \(m\le a\), the maximum after subtracting \(\pi_i\) is at the intersection of the two linear pieces, so
\[
 P_{ii}-\pi_i\le m/4+(a-m)(1-a-m/2)/(1-m),\quad
 K_i(s)\ge K_i(m)\ge c_0+\frac{3m(1-a)(1-2a)}{2(1-m)} .
\]
If \(m>a\), the first piece alone gives \(P_{ii}-\pi_i\le m/4\), and \(3(m+s)/4\le3(m+g)/4<3a(1-a)\) since \(m<2/5,\ g<1/3,\ a(1-a)\ge2/9\). This proves the first bound. The last identities follow by expansion and the given interval. In particular there is no exceptional high-degree center of the forest.

### 6.2. PROVED · A positive cross term for every released set

Let \(0\le z_i\le x_i,\ m=\sum z_i>0,\ y=x-z,\ w=Cz\). Remove missing labels, keep score \(a\) and total mass \(1-m\). A feasible repair requires \(m\le g\), by integrating the pair capacity. Let
\[
 B(z)=\{j:y_j>0,\ w_j=0\},\qquad
 E(z)=\sum_{i:y_i>0} y_i\int_0^\infty
 \left(w_i-\sum_{\substack{j\in B(z),\ G_{ij}>0\\P_{ji}-\pi_i\le t}}
                  y_jG_{ij}\right)_+\,dt .
\]
Infinite cost denotes infeasibility. Write \(s_k=\sum_i z_i^k,\ \mathcal P=\sum_{ij}z_i z_j\beta_{ij},\
\mathcal T=\operatorname{tr}((C\operatorname{diag}z)^3)\). On this rectangle the exact optimal unnormalized child defect of [Turn 62, (11)](dag_turn62_global_datg.md) is
\[
 D_z=(1-3m)D-(1-2h)m^2+m^3-6\mathcal P-2\mathcal T+6E(z).
                                                                    \tag{22}
\]
Indeed the old reverse price per unit at a head is unchanged since \(w_j=0\). A rectangular change squares to zero. The row optimum adds the cheapest gaps to the old entries by (20), and the price term \(\sum_i y_i\pi_i w_i\) cancels the linear trace loss by weight stationarity.

Put \(\mathcal P_\ne=\sum_{i\ne j}z_i z_j\beta_{ij}\) and \(\mathcal T_\ne=\mathcal T-s_3/8\), both nonnegative. The subtraction in (22) after the linear term is exactly
\[
 \sum_i z_i^2 K_i(z_i)
 +(1-2h)(m^2-s_2)-(m^3-s_3)+6\mathcal P_\ne+2\mathcal T_\ne.
\]
Using \(m^3-s_3\le\tfrac32m(m^2-s_2)\) and \(m\le g\) gives the lower bound
\[
             L(z)=c_0s_2+\tfrac32 g(m^2-s_2)
                         +6\mathcal P_\ne+2\mathcal T_\ne .      \tag{23}
\]
The cubic inequality follows by expansion, with difference \(3\sum_{i<j<k}z_i z_j z_k\). Also \(1-2h-3g/2=3g/2\).

If any label disappears then \(D_z\ge0\) by the smaller-order premise. Otherwise \(D_z\ge(1-m)^3D\) by global minimality after normalization. Consequently
\[
 \boxed{\quad
 6E(z)\ge
 \begin{cases}
  (1-3m)|D|+L(z),&\text{some label disappears},\\
  L(z)+(3m^2-m^3)D,&\text{otherwise}.
 \end{cases}\quad}                                             \tag{24}
\]
Both right sides are strictly positive. In the second use \(c_0+3D>0\) and \(3g/2+3D>0\). For a soft gap triangle, positive rates can only increase the required premium through the two mixed terms. There is no requirement of independence in (24).

For example, choose equal partial releases of total mass \(m\) on any three distinct sites, with \(m<3\min x_i\) there and \(m\le g\). The premium must satisfy
\[
 6E(z)\ge m^2(c_0/3+g+(3-m)D)+6\mathcal P_\ne+2\mathcal T_\ne.
\]
The term \(g m^2\) is absent from a sum of the three one-site estimates.

### 6.3. PROVED · An external blocking row for every vertex

Let \(R(z)>0\) be the applicable right side of (24). Since \(x^TC\) has entries \(1-a-d_i\), one has \(\sum_i y_i w_i\le(1-a)m-\sum z_i^2/2<(1-a)m\). Thus some surviving row with \(w_i>0\) cannot fill its demand from heads at premiums at most \(R(z)/(6(1-a)m)\). Otherwise integrating the residual demand gives \(6E(z)<R(z)\).

In particular, for **each** \(v\), there is \(i\ne v\) with \(C_{iv}>0\) and
\[
 \sum_{\substack{j\ne v,\ C_{jv}=0,\ G_{ij}>0\\
              P_{ji}-\pi_i\le c_0 x_v/[6(1-a)]}} x_jG_{ij}
                      <x_v C_{iv}.                              \tag{25}
\]
Use full release at \(v\). If \(x_v>g\) the repair is infeasible, giving the same conclusion even without the premium cutoff. This is an external **capacity** obstruction. It does not say that every external obstructing row has zero equality-price capacity.

There is also a support obstruction at **every** \(v\) from infinitesimal release. Put
\[
    H_i=\{j:G_{ij}>0,\ P_{ji}=\pi_i\},\qquad
    A_i=\{v:C_{iv}>0\}.
\]
Then
\[
           V=\bigcup_i\left(A_i\cap\bigcap_{j\in H_i} A_j\right).
                                                                    \tag{26}
\]
An empty intersection means \(V\). Otherwise some \(v\) has for every affected \(i\) an equality-price gap to a head with \(C_{jv}=0\). At sufficiently small \(z=\epsilon e_v\) all these capacities suffice, contradicting (24). The row in (26) may be \(v\) itself. Equations (25) and (26) distinguish the two quantifiers.


## 7. PROVED · Independent deletions and changes outside a rectangle

### 7.1. PROVED · Exact criterion for a shared capacity loss

Let \(S\) be an independent set, \(z=x\mathbf1_S\). Denote the full-deletion premiums by \(E_S,E_v\) and the corresponding child defects by \(D_S,D_v\). If the joint repair is feasible, every singleton repair is feasible and
\[
 \begin{split}
 \Omega_S&=E_S-\sum_{v\in S}E_v\ge0,\\
 D_S&=\sum_{v\in S}D_v-(|S|-1)D-\chi_S+6\Omega_S,\\
 \chi_S&=(1-2h)(m^2-s_2)-(m^3-s_3)\ge\tfrac32g(m^2-s_2).
 \end{split}                                                      \tag{27}
\]
No removed site was a deficient surviving row for another singleton. Every joint head is eligible individually, with the same capacity and premium. Split any joint fill of row \(i\) into parcels of sizes \(x_v C_{iv}\), one per deleted vertex. Each parcel is an admissible singleton fill. This proves superadditivity. Subtracting (22) proves the identity since all mixed terms on the removed set are zero.

For a row with at least two positive parcels, equality in the premium comparison holds **exactly** when their individual lowest available premiums agree and the joint heads at that premium have enough capacity for their sum. Indeed if the lowest levels differ, a parcel with the lower level loses all access to it. If they agree, every individual optimum uses the lesser of its demand and its whole cheapest capacity at that level. If the joint capacity at that level is insufficient, either some parcel needs the entire joint cheapest capacity or all parcels need their whole demands there. Either case is impossible for simultaneous optimality. The converse follows by filling only that level. For a single positive parcel equality just requires an optimal singleton fill among the joint heads. Zero parcels impose no condition. This proves the rowwise criterion, including tied prices.

For two independent sites \(u,v\) it follows that the minimum must obey
\[
 6\Omega_{\{u,v\}}\ge x_u x_v[2(1-2h)-3(x_u+x_v)]
                                 -|D|-D_u-D_v .                 \tag{28}
\]
Whenever the right side is positive some row must exhibit a capacity conflict of the specified kind, or the joint repair must be infeasible. For a hard gap triangle use (27) with three parcels. Each external witness of (25) remains present on deleting the independent set, and its available heads can only shrink. This explains why independent sets need not clear even the singleton shortages. For a soft gap triangle this last argument fails because an obstructing row can itself disappear. Formula (24) remains valid.

### 7.2. PROVED · Overlapping heads and tails force a two-step condition on tight changes

Rectangular repairs miss changes that deposit mass on a deficient row. Let \(z\ge0\) now denote a **direction**, \(m=\sum z_i\) arbitrary, \(w=Cz\). Take any nonnegative matrix \(L\) with \(L\mathbf1=w\) supported on \(i\to j\) with \(j\in H_i\). For small \(\epsilon>0\) use
\[
       U_\epsilon=C\operatorname{diag}(x-\epsilon z)+\epsilon L.
\]
The score is unchanged. All modified pairs have strictly positive slack before the change, so even changes in both directions are legal for sufficiently small \(\epsilon\). Diagonals retain rate \(1/2\). After normalization the minimum property implies
\[
 \boxed{\begin{aligned}
 6\sum_{ij}x_i L_{ij}
 \left(\sum_k L_{jk} C_{ki}-\sum_v C_{jv}z_v C_{vi}\right)
     &\ge (1-2h+3D)m^2+6\mathcal P(z)\\
     &\ge(1-2h+3D)m^2-3a(1-a)\sum_i z_i^2 .
 \end{aligned}}                                                   \tag{29}
\]
The last bound is strictly positive for every nonzero direction by (21). In fact \(P_{ii}\le\sum_j x_j C_{ij}(1-C_{ij})\le a(1-a)\).

For the expansion put \(N=C\operatorname{diag}(x-\epsilon z)\). The linear trace contribution \(6\epsilon\operatorname{tr}(N^2 L)\) uses prices
\((x_i-\epsilon z_i)(\pi_i-\epsilon\sum_v C_{jv}z_v C_{vi})\) on the changed entries. The undiscounted part cancels exactly as in (22). The new quadratic contribution is \(6\epsilon^2\operatorname{tr}(N L^2)\). Compare with \((1-\epsilon m)^3D\) and divide by \(\epsilon^2\) to obtain (29).

For example, select any one allowed \(f(i)\in H_i\) for each affected row and send its entire demand there. For \(z=e_v\), provided those choices exist, this forces
\[
 6\sum_i x_i C_{iv}C_{f(i),v}(C_{f(f(i)),i}-C_{vi})
                         \ \ge\ 1-2h+3D+3(\pi_v-P_{vv})>0.       \tag{30}
\]
Terms with vanishing prefactor are omitted. Hence **every** choice must have a positive two-step contribution returning to its source at a rate larger than \(C_{vi}\). The simple support condition (26) only forces some choice of a head that is itself affected.

### 7.3. PROVED · Rows without equality-price gaps must cover mass

Call a row rigid here if \(H_i=\varnothing\). Any positive off-diagonal rate in a rigid row is on a saturated pair by (20). Let
\[
       N=\bigcup_{i:\ H_i=\varnothing}A_i,\qquad
       p=x(V\setminus N).
\]
Then the following restriction holds without a forest-degree assumption:
\[
          (1-2h+3D)p^2+6p\tau\le6a^2(2-p),\qquad
          (1-h^2)p^2\le6a^2(2-p).                               \tag{31}
\]
Indeed take \(z_i=x_i\mathbf1_{i\notin N}\). No rigid row has demand. All other affected rows can choose a tight gap, so (29) applies. Since \(w_i\le a\), the positive part obtained by dropping the subtracted term on the left is at most \(6a^2\). Summing the column prices (20) outside \(N\) gives
\[
 \mathcal P(z)=p\tau-\sum_{i\in N,\ j\notin N} x_i x_j\beta_{ij}
              \ge p\tau-a^2(1-p).
\]
Rigid rows contribute zero to the subtracted sum. Other rows have \(\pi_i\le P_{ji}\le a\) at an equality gap and row sum \(a\). This proves the first estimate. Use \(\tau>0\) and \(1-2h+3D+6\tau=1-h^2\) for the second. In particular \(p=1\) is impossible since \(6a^2<1-h^2\) throughout the hypothesized interval. This forces a nonempty family of saturated rows and quantitatively restricts the union of their exit sets.

## 8. OPEN · The remaining sign

The local certificates give a sufficient fixed-gap inequality by (9) and a class with an explicit dual by (11). I cannot show that every putative negative minimum admits a packing paying \(h^2-\ell\), or that the more general matrix (6) always has a feasible choice. The odd-set separation in §4 takes place at equality. It cannot be presented as a violation of the triangle-cut bound.

On the deletion side (24) quantifies the premium a negative minimum would have to pay. A contradiction would follow from a feasible joint policy beating that lower bound or a tight change violating (29). The blocking rows in (25) can survive an entire independent deletion, and (31) permits rows with no tight gaps. Merely finding a gap triangle from \(Z>3\sigma^2/2\) does not resolve either issue. No unrestricted Lean closure follows.

**PROVED · Reproduction.** The [standalone lab](dag_turn63_global_datg_lab.py) uses exact integer, rational and symbolic arithmetic. The finite polynomial and matrix checks support the proofs above. It does not use an SDP solver or a numerical search as evidence of a universal sign.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn63_global_datg_lab.py
~~~


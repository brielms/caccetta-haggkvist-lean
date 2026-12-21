# Turn 53 · Gap triples, descent by vertex insertion and the four-site obstruction

**OPEN.** Unrestricted Caccetta–Häggkvist at three and at general cutoff remain open. This paper attacks the sharp cubic in [Turn 52](dag_turn52_global_datg.md). Its main positive result is an exact inequality on the continuous polytope, obtained by charging each gap triple against a fourth independently sampled vertex. The charge uses the common-gap mass of **each** of the three pairs. An exact four-vertex obstruction explains why replacing those denominators by polynomial averages is hazardous.

**PROVED · Main results.** For a nonnegative kernel \(C\) with zero diagonal, \(C_{ij}+C_{ji}\le1\), a probability vector \(x\), \(X=\operatorname{diag}x\), and \(a=\min_i(Cx)_i>1/3\), write
\[
 T=\operatorname{tr}((CX)^3),\qquad h=3a-1,\qquad D=2T-h^2.
\]
The following are sufficient for \(D\ge0\).

* **Arbitrary weights and indegrees.** \(1-2a\le(\sqrt{33}-5)/4\). This includes the entire \(1-2a\le1/6\) range.
* **Pointwise gap test.** After equalizing rows to \(a\), each weighted gap degree is at most \(1/4\). In particular the assertion holds for all doubly regular kernels of density at least \(3/8\).
* **Every finite soft tournament.** Full pair sums suffice with arbitrary weights, arbitrary reciprocal rates and arbitrary row imbalance.
* **Positive semidefinite gap matrix** after equalization, or the more general spectral test in §3.

The first two conclusions also hold with diagonal \(1/2\). This yields the finite correction \(2\operatorname{tr}A^3\ge n(1+3d-n)(2+3d-n)\) in the corresponding ranges for outregular oriented graphs. The conclusions do not require any local ordering hypothesis.

**PROVED · Variational reduction.** The unrestricted sharp question is equivalent in the half-diagonal model. At a suitably chosen least-order negative minimum there, bidirectional pairs form a forest, at most \(n-1\) positive ordered entries have unused pair capacity, and the second variation is positive definite on the fixed-weight face of equalized rows. Section 4 gives the full first-order prices, including weight stationarity. Section 5 proves a stronger test across orders for both the sharp and the CH-equivalent inequalities. It uses an explicit finite linear program on any outregular graph. The test escapes the fixed-order traps.

**KILLED.** Every nontrivial monotone gap filling starts in the wrong direction on a family of intervals. There are strict local minima of positive defect in the half-diagonal formulation arbitrarily close to \(a=1/3\). Even the pointwise charge that proves the positive theorem fails on an exact nested equality example.

**BARRIER.** The four-point relaxation admits a reversal-invariant rational law with formal in- and outdegree \(17/50\) and zero triangle density. Both pair-rooted extension matrices are completely positive, with individual factors respecting the two-step price inequalities for constant price. This rules out a specified family of proofs of **any** positive return bound at that density. No realization as a kernel is asserted.

**PROVED · Conventions.** Each status label governs the associated argument. All computations are in the [standalone exact lab](dag_turn53_global_datg_lab.py). No numerical minimization result is a premise. At \(a\le1/3\) the positive-part version is immediate. One can remove zero-weight sites since this preserves \(T\) and can only increase the minimum. All remaining weights are positive. We work on a finite probability space and use integrals for finite sums, with each fresh index weighted independently by \(x\). In §§1–3 a kernel may have any diagonal in \([0,1/2]\) subject to \(C+C^T\le J\). Reducing each row proportionally to the minimum preserves this larger domain and only decreases \(T\). For a zero diagonal this preserves the original domain. For an already equalized half diagonal no reduction is needed.

## 1. PROVED · Auditing the two trace coordinates

Put
\[
 G=J-C-C^T,\quad K=(C-C^T)/2,\quad d_i=(Gx)_i,\quad
 g=\int d_i,\quad \sigma^2=\int(d_i-g)^2 .
\]
Here \(d_i\) denotes weighted gap degree. An ordinary outdegree will be denoted by \(d\) without a subscript. Use \(\widetilde M=X^{1/2}MX^{1/2}\), \(v=\sqrt x\), and \(\delta=Cx-a\mathbf1\). Thus \(2Kx=d+(2a-1)\mathbf1+2\delta\) in vector notation. Define
\[
 Z=\operatorname{tr}\widetilde G^3,\qquad
 L=\operatorname{tr}(\widetilde G\widetilde K^T\widetilde K).
\]
Both trace expansions in the question hold exactly.
\[
 \begin{split}
 4D &=12L-Z+12a(1-2a)-3g-12\int\delta_i(d_i+\delta_i),\\
 4D &=12L-Z+3g(1-2g) \qquad(Cx=a\mathbf1).
 \end{split}                                                      \tag{1}
\]
Indeed, putting \(S=(vv^T-\widetilde G)/2\), only \(\operatorname{tr}S^3\) and \(3\operatorname{tr}S\widetilde K^2\) survive. This gives
\[
 8T=1-3g+3\int d_i^2-Z+12L-12\int (Kx)_i^2 .
\]
Insert the row equation and \(2\int\delta_i=1-2a-g\). For equalized rows \(g=1-2a\).

**PROVED · The second coordinate.** From here through §2 assume equalized rows. Define
\[
 t=GXG,\quad Y=CXC^T,\quad U=C^TXC,\quad M=Y+U,\qquad
 y=\int G_{ij}Y_{ij},\quad u=\int G_{ij}U_{ij}.
\]
Thus \(t_{ij}\) is common-gap mass, \(Y_{ij}\) common exit mass, and \(U_{ij}\) common predecessor mass. Then
\[
 Z=\int G_{ij}t_{ij},\qquad y-u=\sigma^2,\qquad
 D=3y-Z,\qquad 2D=3\int G_{ij}M_{ij}-2Z+3\sigma^2 .             \tag{2}
\]
For the middle two identities put \(B=\widetilde C\), \(w=B^Tv\), \(p=\operatorname{tr}(B^2B^T)\). Since \(Bv=av\),
\[
 y=\|w\|^2-2p,\quad u=a^2-2p,\quad
 Z=1-6a+3(3a^2+\|w\|^2)-2T-6p.
\]
Also the weighted indegrees are \(1-a-d_i\), proving the variance claim. In particular the **extra positive variance in (2)** is a budget available to the proof, even for very uneven columns.

**PROVED · Integer meaning.** For an oriented \(d\)-outregular graph take \(C=A+I/2\) and uniform weights. Here \(G=F=J-I-A-A^T\). With \(e_F(S)\) counting unordered gaps inside \(S\), put
\[
 Y_0=\sum_v e_F(I_v),\qquad Z_0=\tfrac13\sum_v e_F(F_v).
\]
The diagonal of \(C\) contributes nothing to common exits on a gap, so \(n^3 y=2Y_0,\ n^3 Z=6Z_0\). Also \(\operatorname{tr}C^3=\operatorname{tr}A^3+n/8\). Hence
\[
 n^3D=6(Y_0-Z_0)=2\operatorname{tr}A^3-n(1+3d-n)(2+3d-n).       \tag{3}
\]
The vertex reformulation in the question follows, including its factor of three. Merely comparing the sizes of the two sets at a vertex does not compare the numbers of induced gaps.

## 2. PROVED · Paying for a gap triple by common neighbors

Write \(\int_\Delta f=\int G_{ij}G_{jk}G_{ki} f(i,j,k)\), so \(\int_\Delta1=Z\). For every positive-weight triple all three common-gap masses are positive. Order them as \(P\ge Q\ge R\), with \(P=t_{ij}\) after relabeling. Write
\[
 \Lambda=\int_\Delta 1/P,\qquad \gamma=\max_i d_i.
\]
We get the following simultaneous estimates.
\[
 \boxed{\begin{aligned}
 2D &\ge (1-4\gamma)\Lambda+3\sigma^2,\\
 2D &\ge \left(1-6g+\frac{4g^2}{1+g}\right)\Lambda.
 \end{aligned}}                                                   \tag{4}
\]
They hold without restrictions on the number of vertices or on directed triangles. The second one uses the **mean** gap and permits individual gaps above a quarter.

### 2.1. PROVED · Three votes and a fourth site

Sample a fourth site \(\ell\). For each of \(i,j,k\) independently make a sign \(+,-,0\) with probabilities \(C_{i\ell},C_{\ell i},G_{i\ell}\), and likewise for the other two. These are auxiliary independent votes even for repeated indices. The expected number of pairs with the same nonzero sign is \(M_{ij}+M_{jk}+M_{ki}\). There is at least one such pair whenever all three signs are nonzero. Expanding this probability gives
\[
 \sum_{\rm pairs} M
 \ \ge\ 1-d_i-d_j-d_k+P+Q+R-\int_\ell G_{i\ell}G_{j\ell}G_{k\ell}
 \ \ge\ 1-d_i-d_j-d_k+P+Q.                                    \tag{5}
\]
The last integral is at most \(R\). For any nonnegative symmetric pair price \(B\) one has the exact accounting identity
\[
 \int_\Delta \sum_{\rm pairs}\frac{B_{ij}}{t_{ij}}
        =3\int_{t_{ij}>0}G_{ij} B_{ij}.                          \tag{6}
\]
Indeed the sum over the third label cancels the denominator on that pair. No price is spent twice after including the factor three. For \(B=M\), multiply the integrand minus two by \(P\). By (5) the result is at least \(1-d_i-d_j-d_k-P+Q\ge1-4\gamma\). Equations (2) and (6) prove the first bound.

### 2.2. PROVED · Unequal gap degrees

Set \(b_i=(d_i-g)^2/d_i\) on \(d_i>0\), zero otherwise, and now take
\[
 B_{ij}=M_{ij}+(b_i+b_j)/2.
\]
The additional price has integral \(\int d_i b_i\le\sigma^2\) against \(G\). On the ordered triple put \(E=(b_i+b_j)/2+b_k\). Because the other two denominators are at most \(Q\), (5) gives
\[
 P\left(\sum_{\rm pairs} B_{ij}/t_{ij}-2\right)
 \ge 1-\sum_{\ell=i,j,k}(d_\ell-b_\ell)
           -\big[P-Q-E(P/Q-1)\big].                             \tag{7}
\]
For clarity the sum on the right counts three positions, including repetitions. The bracket is at most \((\sqrt P-\sqrt E)_+^2\). If \(E\ge P\) it is nonpositive. Otherwise subtract the bracket from \((\sqrt P-\sqrt E)^2\) to get \((Q-\sqrt{PE})^2/Q\).

Let \(m=\min(d_i,d_j)\). Since \(P\le m\), and the function \(z\mapsto(z-g)^2/z\) increases for \(z\ge g\), this square is at most \(g^2/m\). For \(m\ge g\) use \(E\ge(m-g)^2/m\). For \(m<g\) use \(P\le m<g^2/m\). Substituting \(d_\ell-b_\ell=2g-g^2/d_\ell\) gives the stronger local bound
\[
 P\left(\sum_{\rm pairs} B_{ij}/t_{ij}-2\right)
       \ge 1-6g+g^2/d_k+g^2/\max(d_i,d_j).                      \tag{8}
\]
Every \(d_i\le1-a=(1+g)/2\), because indegrees are nonnegative. Integrate (8) by (6) and use (2). This proves (4). The sign of its second coefficient is the sign of \(1-5g-2g^2\). In particular the first range in the introduction follows by row reduction. In the original finite zero-diagonal model, \(\Lambda>0\) because diagonal triples occur, so the result is strict below the stated mean-gap endpoint. \(\square\)

**PROVED · Consequences at arbitrary gap.** The integral of the right side of (8) divided by \(P\) remains a valid lower bound when some of its terms are negative. At the level of an ordinary graph, (3) proves \(Y_0\ge Z_0\) whenever
\[
 \frac{n-1-2d}{n}\le(\sqrt{33}-5)/4
 \quad\text{or}\quad
 \max_i\frac{n-1-d-d_i^-}{n}\le1/4 ,
\]
in the target range \(n\le3d+1\). The second condition includes all biregular graphs with \(n-1-2d\le n/4\). These statements allow arbitrary internal clique numbers, and neither requires a gap-free neighborhood.

### 2.3. KILLED · A pointwise extension all the way to a third

It would suffice if \(\sum M_{ij}/t_{ij}\ge2\) on every gap triple of a doubly regular kernel. Take the half-diagonal representation of \(C_4^{\circ3}\). It is regular with \(g=21/64\) and \(D=0\). The exact distribution over unordered gap triples is

| Sum of the three ratios | Multiplicity |
|---:|---:|
| \(16/9\) | 2,048 |
| \(2\) | 512 |
| \(50/9\) | 128 |

For example, with the first coordinate most significant in base four, use labels \(0,8,32\). The first pair has 18 common gaps and combined common exit and predecessor mass \(32/64\). The other two pairs have zero common-sign mass. The negative and positive contributions relative to two cancel exactly. The variance price is zero here. Thus carrying (6) further requires transferring a surplus **between triples** or retaining different information. This is a legal equality case.


## 3. PROVED · Tournament endpoints and the spectral test

### 3.1. PROVED · Every finite soft tournament, with the diagonal retained

Assume \(C_{ii}=0\), \(C_{ij}+C_{ji}=1\) for distinct sites. Do **not** equalize the rows. Set \(m=1/2-a,\ k=Kx,\ s_j=\sum_i x_i^j,\ p_i=(CXC)_{ii}\). Since the average exit mass is \((1-s_2)/2\),
\[
        0<m<1/6,\qquad s_2\le2m,\qquad x_i\le1-a=1/2+m .
\]
The diagonal correction to the continuous tournament formula is
\[
                 2T=\tfrac14-3\int k_i^2-s_3/4-3\int x_i p_i .    \tag{9}
\]
Indeed upon adding \(I/2\) the gap matrix becomes zero, so the symmetric-plus-skew expansion gives \(1/4-3\int k_i^2\). Expanding the added diagonal in the trace gives the two finite corrections in (9).

One has \(-m+x_i/2\le k_i\le1/2-x_i/2\). Since the sum of the factors in \((m+k_i)(1/2-k_i)\) is \(m+1/2\) and each is at least \(x_i/2\), their product is at least
\((x_i/2)(m+1/2-x_i/2)\). Also \(p_i\le(1-x_i)/4\), by the product bound on each reciprocal pair. Using \(\int k_i=0\) gives
\[
 \frac{D}{3}
 \ge m(1/2-3m)+\frac{m}{2}s_2-\frac{s_3}{12}
 \ge m(1/2-3m)+\frac{5m-1/2}{12}s_2>0 .                         \tag{10}
\]
For \(m\ge1/10\) the last coefficient is nonnegative. Below that use \(s_2\le2m\), giving \(5m(1-26m/5)/12>0\) after simplification. This includes arbitrary nonuniform weights and reciprocal rates. A proof dropping the mixed diagonal correction would not cover those rates.

**PROVED · Zero gap.** For \(G=0\), including the nonatomic tournament calculation, \(k_i\in[-m,1/2]\) and \(\int k_i^2\le m/2\) by averaging the product of the endpoint distances. Thus \(D\ge3m(1/2-3m)\). The finite model in this paragraph has diagonal \(1/2\).

### 3.2. PROVED · A spectral certificate without a small-gap assumption

Assume equalized rows. Order the eigenvalues of \(\widetilde G\) increasingly and write \(\omega=(-\lambda_1-\lambda_2)_+\) in dimension at least two. In that basis, with entries \(k'_{ij}\) of the transformed skew matrix,
\[
 L=\sum_{i<j}(\lambda_i+\lambda_j)(k'_{ij})^2,\qquad
 4\|\widetilde K\|_F^2\le1-2g+\operatorname{tr}\widetilde G^2 .
\]
The latter follows entry by entry from \(2|K_{ij}|\le1-G_{ij}\). In particular
\[
   4D\ \ge\ 3g(1-2g)-Z-
      \tfrac32\omega(1-2g+\operatorname{tr}\widetilde G^2).        \tag{11}
\]
For \(\lambda_1+\lambda_2\ge0\), in particular for a positive semidefinite gap matrix, this proves the target since \(Z\le g\) by entrywise domination and \(g<1/3\). Dimension one is immediate. For the half-diagonal model a positive semidefinite \(G\) with zero diagonal must vanish. The two-eigenvalue test also applies to indefinite gaps.

**PROVED · Circular check.** For the unit circle with successor steps in \((0,a)\), \(1/3\le a\le1/2\), gap steps lie in \([a,1-a]\) up to null sets. Three such steps cannot sum to an integer except on a null set. Hence \(Z=0\). A rooted three-return has steps summing to one. The first two deficits from \(a\) form a triangle of area \((3a-1)^2/2\). Thus \(D=0\), and (1) gives \(12L=-3g(1-2g)\). A sign restriction \(L\ge0\) on general kernels is therefore false. The finite half-diagonal intervals in §4 give exact finite sharpness checks.

### 3.3. KILLED · Descent by filling original gaps

For equalized \(C\) and a feasible right direction \(H\), set \(P=CXC\). The right derivative of the defect along \(C+tH\), with the minimum score moving, is
\[
               6\int H_{ij}P_{ji}-6h\min_i(Hx)_i.                \tag{12}
\]
On \(A=C_n^{1,\ldots,d}\) with \(2d+1<n<3d\), uniform weights and diagonal zero, a gap step \(s\) lies between \(d+1\) and \(n-d-1\). The number of reverse two-step walks is \(2d-(n-s)+1\ge3d-n+2\). Thus for **every** nonzero nonnegative direction supported on off-diagonal gaps, (12) is at least \(12\int H_{ij}/n>0\). This also covers initial changes of the gap orientations without requiring all rows to be filled at the same rate. These intervals have positive defect by the exact return count in Turn 52.

**BARRIER.** A nonzero skew direction supported on completely empty pairs is itself infeasible there. Equation (12) rules out a general nonincreasing-defect path whose initial nonzero motion only fills gaps. It does not rule out simultaneous deletions or a comparison allowing an intervening increase.

## 4. PROVED · Variational reduction on the same cubic

### 4.1. PROVED · Why a half diagonal is legitimate

The universal sharp inequality with \(C_{ii}=0\) is equivalent to the version with \(C_{ii}=1/2\). For the latter-to-former implication, give each zero-diagonal site \(m\) equal clones with no internal off-diagonal rates and diagonal \(1/2\) on the clones. Keep the external rates. The new rows gain \(x_i/(2m)\) and the trace gains the quantity in (13) below. The mixed term comes from a diagonal step and an external reciprocal pair. Every strict negative defect persists for a sufficiently large finite \(m\).

Conversely start with diagonal \(1/2\). For odd \(m\) replace each cell by a regular tournament on \(m\) equal clones with diagonal zero. The new rows lose \(x_i/(2m)\). The loss in \(T\) is
\[
 \frac{\sum_i x_i^3}{8m^2}
       +\frac{3}{2m}\sum_{i\ne j}x_i^2 x_j C_{ij}C_{ji}.          \tag{13}
\]
The cases with exactly two labels in the same cell use its internal density \((m-1)/(2m)\). For all three in the same cell, the normalized rooted tournament count is \((1-1/m^2)/8\), by counting transitive triples by their unique first vertex. Thus here too a strict violation survives for some finite \(m\). The equivalence concerns universal assertions. It does not claim identical optima at the same order.

### 4.2. PROVED · The first-order system with weight stationarity

Suppose a sharp violation exists. Take the least failing order **in the half-diagonal model** and minimize \(2T-(3a-1)^2\) with \(1/3\le a\le(Cx)_i\) and the pair constraints. Compactness gives a negative minimum. Every weight is positive by restriction, and \(a>1/3\). With \(x\) fixed, reduce the rows to equality by reducing off-diagonal rates whenever this is possible. There is a possible obstruction, namely \(x_i/2>a\). In that case the other rows need not be slack. We dispose of this case below before using equalization.

**PROVED · No heavy site at a negative minimum.** If \(x_i/2>a\), set \(c=x_i\). Its own diagonal alone contributes \(c^3/4>2a^3\) to \(2T\). For \(1/3\le a\le1/2\),
\(2a^3\ge(3a-1)^2\), since their difference is \((2a-1)(a^2-4a+1)\). The same argument handles equality \(x_i/2=a\). Thus every row can indeed be equalized. Equalization cannot increase the objective.

At an equalized minimum write \(P=CXC,\ t_i=(CXCXC)_{ii}\). There exist prices \(p_i\ge0\) and symmetric pair prices \(b_{ij}\ge0\) for distinct indices with
\[
 \begin{aligned}
 &\int p_i=h,\qquad P_{ji}+b_{ij}\ge p_i,\quad
         C_{ij}>0\Longrightarrow P_{ji}+b_{ij}=p_i,\\
 &G_{ij}>0\Longrightarrow b_{ij}=0,\qquad
 (C^TXp)_i-t_i=ah-T\quad\text{for every }i .                     \tag{14}
 \end{aligned}
\]
These are also necessary in the zero-diagonal version at a positive interior-weight supercritical minimum. Indeed a constraint qualification holds. Move the off-diagonal pairs toward the strict interior \((1/4,1/4)\), hold the weights fixed, and decrease the auxiliary \(a\) fast enough to open all active row constraints. This gives a simultaneous strict first-order direction respecting the normalization. Take the multipliers of \(a-(Cx)_i\) to be \(6x_i p_i\) and of the pair upper bounds to be \(6x_ix_j b_{ij}\). The rate derivative of \(2T\) is \(6x_ix_jP_{ji}\). The weight derivative is \(6t_i\). The normalization multiplier is determined by averaging, since \(\int t_i=T\) and \(\int (C^TXp)_i=ah\). This proves (14). In a failure the common right side satisfies \(ah-T>h(1-a)/2\).

### 4.3. PROVED · Cycle clearing and strict curvature on the remaining face

For an affine motion \(C+tH,x+tz,a+t\alpha\) put
\[
 M_0=CX,\quad M_1=HX+C\operatorname{diag}z,\quad
 M_2=H\operatorname{diag}z .
\]
The linear and quadratic coefficients of the objective are
\[
 6\operatorname{tr}(M_0^2M_1)-6h\alpha,\qquad
 6\operatorname{tr}(M_0^2M_2+M_0M_1^2)-9\alpha^2 .               \tag{15}
\]
This follows by cyclically rotating the trace words. For a two-sided feasible line at a minimum the first vanishes and the second is nonnegative. In particular the row product has a quadratic term \(Hz\) under joint variations. A first-order tangent need not be a feasible line.

Among equalized minima at fixed minimizing \(x\) choose one on a face of least dimension of the linear polytope \(Cx=a\mathbf1\) with the pair constraints and \(a\ge1/3\). For every nonzero direction of this face, so \(z=0\), \(Hx=\alpha\mathbf1\), the second coefficient must be **strictly positive**. Otherwise the objective on a two-sided line has zero linear and quadratic coefficients. The cubic coefficient must also vanish, or one side improves. A constant line can be followed to a proper face. This proves the strict curvature statement.

**Forest theorem.** On a simple undirected cycle of bidirectional pairs, direct a unit circulation \(Q\) around it, placing \(-1\) on the reverse entries, and let \(H=X^{-1}QX^{-1}\). The motion is two-sided, preserves rows and pair sums, and has zero cubic coefficient by skew symmetry. Its quadratic coefficient is
\[
 6\operatorname{tr}\big(CX(HX)^2\big)
            =-6\sum_{j\text{ on cycle}}\frac{G_{j^-,j^+}}{x_j}\le0.  \tag{16}
\]
In fact \(X^{1/2}HX^{1/2}\) is skew and kills \(v\). Only the \(-\widetilde G/2\) part of the symmetric matrix contributes. In each circulation row its two entries have opposite signs, and \(G_{ii}=0\) removes the two squares. This is precisely where the half diagonal matters. Formula (16) contradicts strict curvature. More generally, for any fixed weights and row scores, a concave quadratic on this segment can be moved to one endpoint without increasing the trace. No zero entry becomes positive, and at least one bidirectional pair disappears. Iterate to obtain a forest.

**Additional sparsity.** If two positive unsaturated entries occur in the same row, one can exchange their weighted mass on a two-sided line. Its \(H\) has a single nonzero row and zero diagonal, so \((HX)^2=0\). Strict curvature again fails. If every row had a positive unsaturated entry, increase one such entry in row \(i\) by \(t/x_{j(i)}\), and increase \(a\) by \(t\). Then \(HX\) is a deterministic transition matrix, and
\[
 \operatorname{tr}(CX(HX)^2)=\sum_{\ell} x_\ell C_{j(j(\ell)),\ell}\ \le1
\]
where the first index in each summand is the second iterate of the selected map applied to the column index. Thus the quadratic coefficient is at most \(6-9<0\). It follows that at most \(n-1\) positive entries have slack in their pair. Together with the forest, at most \(2n-2\) unordered pairs can lie off the three corners \((0,0),(0,1),(1,0)\). This is a structural reduction of the continuous minimum at its own order.


### 4.4. KILLED · Stationarity or strict local minimality as a global certificate

Use the half-diagonal kernel of the circulant on 16 labels with steps
\[
                         S=\{1,2,3,5,7,10\}.
\]
Write \(C=A+I/2\). In step order \(0,\ldots,15\), the first row of \(4C^2\) is
\[
             (1,12,8,12,16,12,12,12,16,8,16,8,16,8,4,8).
\]
More generally take \(m=3k+1\) for any \(k\ge0\), put this graph at every site of the outer interval of degree \(k\), and use diagonal \(1/2\) only in the final kernel. With \(n=16m,\ d=16k+6\), uniform weights give
\[
 a=(d+1/2)/n,\quad nh=7/2,\quad n^2 T=97/8,\quad D=12/n^2.
\]
Every rooted return is internal. For every arc \(i\to j\) and every gap \(\{u,v\}\), respectively,
\[
          (C^2)_{ji}<\min(7/2,(C^2)_{ij}),\qquad
          \min((C^2)_{uv},(C^2)_{vu})>7/2 .                     \tag{17}
\]
The displayed row proves this inside a cell. For outer arcs there is no reverse two-step path and the two endpoint cells contribute \(13\) forward. For outer gaps at least one whole cell contributes in each direction.

**PROVED · Strictness.** Take \(p_i=h\) and for an arc \(i\to j\) use \(b_{ij}=h-P_{ji}\), zero on gaps. The price system (14) holds by (17), equal column scores and constant rooted trace. All row multipliers are positive. At an arc both the upper constraint and the zero reverse rate have strictly positive multipliers. At a gap both zero rates have strictly positive multipliers.

For a feasible first-order direction with nonpositive objective derivative, stationarity therefore forces every rate derivative to vanish and every row constraint to remain tight to first order. Thus \(Cz=\alpha\mathbf1,\ \sum z=0\). The integer matrix \(2C=I+2A\) has odd determinant, and \(C\mathbf1\) is a positive constant vector. Hence \(z=0,\alpha=0\). If arbitrarily close other feasible points had no larger objective, dividing their displacements by their lengths and taking a convergent subsequence would give a unit direction of exactly this forbidden kind. These are strict local minima in all variables. At the same order the interval of degree \(d\) with diagonal \(1/2\) attains zero by (3) and the interval count. Thus the strict local minima are nonglobal, including at arbitrarily small positive \(h\).

**BARRIER.** These are exact traps for the equivalent half-diagonal formulation. Formula (13) does not transport local minimality to the zero-diagonal formulation. The examples have positive defect. They do not preclude a contradiction using the negative sign in addition to stationarity.

### 4.5. PROVED · Escaping the traps by one new site

There is a stronger variational test when the order can change. Use an equalized half-diagonal kernel with positive weights satisfying (14), and suppose \(C\) is invertible. All the binary half-diagonal matrices above are invertible by parity. For \(r\in[0,1]^n\) let
\[
 \mathcal B(r)=\sum_i x_i(1-r_i)\,[p_i-(C^TXr)_i]_+ .
\]
Then the following is an exact test for no strict first-order improvement by adding one site and adjusting the old weights, with old rates fixed.
\[
           \boxed{\quad\max_{x^Tr=a}\mathcal B(r)\ \le\ ah-T.\quad} \tag{18}
\]
Here the maximum is over the box. In fact it is always at least \(ah-T\), by copying any old site including its half rate to its original. The test concerns the derivative per unit inserted mass along differentiable paths. Its failure gives a strict improvement in an actual finite kernel.

**PROVED · Derivation.** Give the new site weight \(\epsilon\), exits \(r\) to the old sites and entrances \(s\) from them, with \(r+s\le\mathbf1,\ r,s\ge0\). Necessarily \(x^Tr\ge a\) at the limiting incidence. Write the old weights \(x+\epsilon z\) and the score \(a+\epsilon\alpha\) to first order. Then \(\mathbf1^Tz=-1,\ Cz+s\ge\alpha\mathbf1\). The derivative divided by six is
\[
 \begin{aligned}
 t^Tz+r^TXCXs-h\alpha
 &=ah-T-\sum_i x_i s_i[p_i-(C^TXr)_i]
       +p^TX(Cz+s-\alpha\mathbf1).
 \end{aligned}                                                     \tag{19}
\]
This uses the weight equation of (14). The bracket counts the price earned less the cost of the new three-returns. The final term is nonnegative. It can be made zero **exactly** by taking
\[
 \alpha=a(\mathbf1^TC^{-1}s-1),\qquad z=(\alpha/a)x-C^{-1}s.
\]
For \(x^Tr>a\) the new row stays feasible for all sufficiently small positive masses. The old rows are exactly equal along this line. Maximize the earning over \(s\) by taking \(1-r_i\) at positive brackets and zero elsewhere. Reducing \(r\) to mass \(a\) can only increase the maximum earning. Conversely any strict improvement at equality persists if one mixes \(r\) slightly toward \(\mathbf1\) and shrinks \(s\) proportionally. This proves the test. For a copied site \(j\) take \(r_i=C_{ji},s_i=C_{ij}\). Then \(x^Tr=a\) and the unmaximized earning is \((C^TXp)_j-t_j=ah-T\).

**PROVED · Finite optimization.** For rational data (18) has a finite exact test with rational witnesses. Choose a subset \(S\) of the indices and omit the positive parts, summing just over \(S\). Maximizing over the subsets restores the original objective. For fixed \(S\), put \(u_i=x_i r_i\). The quadratic part is
\(\sum_{i\in S,j}u_i C_{ji}u_j\).
Along a transfer \(u_i\mapsto u_i+t,\ u_j\mapsto u_j-t\) within \(S\) the quadratic coefficient is \(1-C_{ij}-C_{ji}=G_{ij}\ge0\). Outside \(S\) it is zero. One can therefore move to a box endpoint without loss whenever two coordinates in the same group are free. There is a maximizer with at most one fractional coordinate in each group. Enumerate the subsets, the fixed endpoints and the possible free indices. With two free indices \(i\in S,j\notin S\), only a univariate quadratic on a closed rational interval remains. Its quadratic coefficient is \(1/2-C_{ji}\). Test both endpoints and, in the concave case, the stationary point if inside. There is no claim of polynomial running time.

**PROVED · Explicit descent through (17).** Inside a marked 16-cell take the new exits of rate one to \(0,1,2,4,11,14\), rate \(3/4\) to 9, and entrances of rate one from \(6,7,8,10,12,13,15\). All other internal incidences vanish. Use the ordinary outer incidences of the marked cell to every other cell. Then \(x^Tr=a+1/(4n)\). Within the cell \(\sum s_i=7\) and \(r^TCs=27/2\) in unweighted coordinates. No mixed return can change cells, by the outer interval. In units of \(1/n^2\), the earning and its target are respectively
\[
 (16k+7)\tfrac72-\tfrac{27}2=56k+11,\qquad
 (16k+\tfrac{13}2)\tfrac72-\tfrac{97}8=56k+\tfrac{85}8 .
\]
The derivative of the defect is \(-9/(4n^2)\) on the rebalanced path. In the base case the lab also checks a finite step of mass \(1/64\). Thus **every** strict trap of §4.4 is escaped by one new type. This is a change in order, so it is consistent with fixed-order strictness.

**BARRIER.** A least-order negative minimum is not assumed minimal at the next order. The insertion test alone does not give a descending induction. No compactness over *all finite orders* has been assumed. In particular (18) is not an additional necessary condition on the minimum selected in §4.2.

## 5. PROVED · A finite linear program for descent across orders

The obstruction at the end of §4 can be removed for a **quantitative** version of the insertion test. Rescale all the old weights equally and add a distribution of new sites. The dual variables are precisely the prices of old rows. This also works for the CH-equivalent objective.

### 5.1. PROVED · The two objectives and their common domain

Use either function below, with \(\mathcal D=2T-f(a)\) and \(H=f'(a)/6\).
\[
 f_{\rm sharp}(a)=(3a-1)_+^2,\qquad
 f_{\rm CH}(a)=\frac{2}{25}\left(\frac{(a-1/3)_+}{4}\right)^6 .   \tag{20}
\]
They are nondecreasing and convex, with \(0\le H\le1/2\) for \(0\le a\le1/2\). For the sharp function \(H=h\) above threshold. The equivalence of universal nonnegativity for the second function to CH(3) is [Turn 52, §1.1](dag_turn52_global_datg.md). Nothing here assumes equivalence of the *sharp* statement to CH.

Let \(D_*\) be the infimum of \(\mathcal D\) over finite half-diagonal kernels of all orders, with scores defined by the actual minimum. It equals the infimum for zero diagonals by (13) and continuity. It is also the infimum on **uniform binary outregular graphs with half diagonal**. Here are the details of that last passage.

Start at zero diagonal. Approximate by rational data inside the domain, then equalize to the actual minimum. If the minimum vanishes take the zero kernel. Otherwise, for \(x_i=n_i/N\) make each \(n_i\) a multiple of a common denominator of the rates. Use the residue construction of Turn 52 §2.1. In each cell put equally many sites of every residue. For a pair of cells use the residue difference plus an independent uniform shift, assigning disjoint sets of residues of the prescribed sizes to the two directions. Every row has the prescribed score and the expected rooted triangle density is exactly \(T\), since three distinct cells use three independently shifted pairs. Some choice is at least as good for minimization. Independent replication makes the order arbitrarily large without changing the zero-diagonal score or trace. Adding \(I/2\) changes the score by \(1/(2n)\) and the normalized trace by \(1/(8n^2)\). This proves the infimum assertion. By Turn 52 §1.2 one can additionally require any fixed simultaneous incidence test \(E(b,L)\) there, by approximating the zero-diagonal graph before adding \(I/2\). No small-excess restriction is imposed on the infimum.

### 5.2. PROVED · Mixtures, dual prices and uniform improvement

Take any equalized half-diagonal kernel, \(a>1/3\). A type is a pair of incidence vectors \(r,s\ge0,\ r+s\le\mathbf1,\ x^Tr=a\). Its cost is \(c(r,s)=r^TXCXs\). Take a finite menu \(\mathcal A\) of such types containing all the copies of old sites. A copy of \(j\) has \(r_i=C_{ji},s_i=C_{ij}\), and its cost is \(t_j\) from (14). Define the gain
\[
 \begin{aligned}
 \Delta_{\mathcal A}
 &=\max_{\nu\in\operatorname{Prob}(\mathcal A)}
       \{H\min_i\mathbb E_\nu s_i-\mathbb E_\nu c\}-(aH-T)\\
 &=\min_{w\ge0,\ \sum w_i=H}
       \max_{(r,s)\in\mathcal A}\{ w^Ts-c(r,s)\}-(aH-T)\ \ge0 .
 \end{aligned}                                                     \tag{21}
\]
For the first line introduce a lower bound on the \(n\) expected entrances. The nonnegative dual multipliers sum to \(H\) by the free lower-bound variable. The free multiplier of total probability bounds every earning from above, giving the second line by finite LP duality. Both programs are feasible with bounded values. Copying site \(j\) with probability \(x_j\) gives every old row expected entrance \(a\) and expected cost \(T\), proving the sign. The prices \(p_i=w_i/x_i\) may differ from those at any particular stationary point in §4.

**Uniform improvement theorem.** There is a finite enlargement with
\[
       \mathcal D_{\rm new}\le\mathcal D-\tfrac3{10}\Delta_{\mathcal A}^2,
       \qquad
       \boxed{\quad \tfrac3{10}\Delta_{\mathcal A}^2
                           \ \le\ \mathcal D-D_* .\quad}             \tag{22}
\]
In the zero-gain case keep the original kernel. Otherwise take an optimizing mixture, \(\sigma=\min_i\mathbb E s_i,\ \bar c=\mathbb E c\). Multiply all old weights by \(1-\epsilon\), and give new sites the weights \(\epsilon\nu\), omitting zero masses. Leave distinct new sites nonadjacent, each with diagonal \(1/2\). Set their incidences to
\[
 r'=(1-2\epsilon)r+2\epsilon\mathbf1,\qquad
 s'=(1-2\epsilon)s,\qquad 0<\epsilon\le1/4 .
\]
The pair constraint is preserved. Every old row has score at least \(a+\epsilon(\sigma-a)-2\epsilon^2\sigma\). This bound increases in \(\sigma\), reaching \(a+\epsilon(1-a)-2\epsilon^2\) at one. Even ignoring all new-to-new terms each new row has score \((1-\epsilon)(a+2\epsilon(1-a))\). Subtracting that maximum old-row bound gives \(\epsilon(1-2a)+2\epsilon^2a\ge0\). Thus the old-row lower bound works for the entire extension.

For the trace, condition on the number of new labels among three independent samples. Exactly one gives cost at most \(\bar c+2\epsilon\) since \(\mathbf1^TXCXs\le1\). At least two have probability at most \(3\epsilon^2\). Hence
\[
 T'\le(1-\epsilon)^3T+3\epsilon(1-\epsilon)^2(\bar c+2\epsilon)+3\epsilon^2
       \le T+3\epsilon(\bar c-T)+12\epsilon^2 .
\]
Apply the supporting line of \(f\) at \(a\), using \(6H\le3\). This yields
\(\mathcal D'\le\mathcal D-6\epsilon\Delta_{\mathcal A}+30\epsilon^2\).
Take \(\epsilon=\Delta_{\mathcal A}/10\), permissible since the gain is at most \(H+T\le3/2\). This proves (22). No stability of an inverse and no attainment of the infimum enter.

**PROVED · What the prices control.** For a minimizing dual vector, copying old site \(j\) shows that
\[
 b_j=(C^Tw)_j-t_j-(aH-T)\le\Delta_{\mathcal A},\qquad
             \int b_j=0,\qquad \int|b_j|\le2\Delta_{\mathcal A}.
\]
Thus the weight stationarity in (14) is recovered in mean with small error. If the menu also allows every entrance subset for each copied exit row, optimizing \(s\) for that row gives a nonnegative improvement over the copy. Its average over rows is at most \(\Delta_{\mathcal A}\). The same prices must withstand entirely new exit rows as well.

### 5.3. PROVED · A finite separation criterion equivalent to each target

Take a uniform \(d\)-outregular oriented graph with \(C=A+I/2\) and \(\mathcal D<0\). The following menu is completely specified by that input. Set \(m=\lceil 1/(n|\mathcal D|)\rceil\). Take all rows \(r\) with entries in \(\{0,1/(2m),\ldots,1\}\), at most two entries strictly between zero and one, and sum \(d+1/2\). For each row allow independently \(s_i=0\) or \(1-r_i\). This includes all old copies. Write \(\Delta_m\) for (21) with this menu. Every coefficient of this LP is rational.

For either choice of (20) the following statements are equivalent.
\[
 \boxed{\begin{array}{l}
 \mathcal D\ge0\text{ universally}\\
 \ \Longleftrightarrow\
 \text{every such negative graph has }\Delta_m>\mathcal D^2 .
 \end{array}}                                                     \tag{23}
\]
Indeed the forward direction is vacuous. If \(D_*<0\), choose a uniform binary half-diagonal graph so close to the infimum that
\(\mathcal D<D_*/2\) and \(\mathcal D-D_*<(3/10)(|D_*|/2)^4\).
Then (22) gives \(\Delta_m<\mathcal D^2\). This proves the converse. The same reasoning works with any prescribed positive tolerance bounded away from zero on each negative interval separated from zero, and with any fixed \(E(b,L)\) as in §5.1.

**PROVED · Continuous meaning of the grid.** At the minimizing dual prices for this LP, *every* continuous insertion of §4.5 satisfies
\[
 \max_{x^Tr=a}\ \sum_i(1-r_i)[w_i-x_i(C^TXr)_i]_+
 \ \le\ aH-T+\Delta_m+\frac{1}{32m^2n^2}.                      \tag{24}
\]
For fixed entrance subset the reduction in §4.5 leaves at most two free indices. With one, the residual is a half integer. With two, their sum is a half integer and the interval endpoints are grid points. In the \(r_i\) variable the quadratic coefficient is at least \(-1/(2n^2)\). Interpolation between adjacent grid points loses at most the magnitude of this negative part times the squared mesh divided by four. This is the displayed error, at most \(\mathcal D^2/32\). Thus an actual failure forces a finite kernel with **simultaneously** small insertion gain against all continuous profiles and small weight-stationarity error. No rounding of the dual prices is needed.

**PROVED · Exact primal and dual example.** For the base trap of §4.4 and the sharp objective the continuous game has value \(\Delta=3/(2n^2)\), \(n=16\). Use \(w_i=h/n\). In units of \(1/n^2\) the maximum earning is \(97/8\), while \(aH-T\) is \(85/8\). For the upper certificate, §4.5 reduces the problem to segments whose endpoints each have six ones and one half. The lab checks all \(\binom{16}{6}10\) endpoints. There are 96 maximizers. For any fixed entrance subset the endpoint values are multiples of \(1/8\), and on a segment parametrized from zero to one the surplus over the chord is at most \(t(1-t)/8\), since the varying coordinate travels distance \(1/2\). If one endpoint earns at most \(96/8\), this cannot beat \(97/8\). If both earn \(97/8\), any strict improvement would already occur at the midpoint. All 112 tied segments have midpoint earning at most \(97/8\), even after reoptimizing the subset. Conversely average all cyclic shifts of a maximizing endpoint and its maximizing entrances. Every entrance expectation is then constant, so this mixture meets the dual bound. It uses just half-integral rows, hence certifies the same value on every menu above.

**OPEN · The remaining separation problem.** For the sixth-power objective, it suffices to show that every negative graph admits a distribution of new sites with \(H\min_i\mathbb E s_i-\mathbb E c>aH-T+\mathcal D^2\). The old rates remain unchanged in the enlargement. This is a quantitative sufficient improvement on a hypothetical failure. The argument gives no proof that such a distribution always exists. In particular a fixed-order KKT calculation does not supply the distribution.

## 6. BARRIER · An exact four-vertex obstruction, including local price tests

A polynomial proof that uses the full forbidden cubic may still fail because its local moments need not come from a common kernel. Here is a rational obstruction. Its scope is the exchangeable four-site tests described below.

### 6.1. PROVED · The local law

Use the six ordered positions \(01,02,03,12,13,23\) and signs \(+1\) for a forward edge, \(-1\) for reverse and \(0\) for a gap. Retain all assignments with no directed triangle. Group by permutation of the four labels and simultaneous reversal. Sort the orbits by their lexicographically smallest sign tuple, using \(-1<0<1\). Give **each labeled pattern** in each successive orbit its corresponding weight in this vector.
\[
 \begin{split}
 &(235435,65117,13213,7382,42186,13764,289880,8336,308888,\\
 &\quad 96416,85680,22608,5952,5952,5952,5952,95232,41664,\\
 &\quad 83328,142848,59520,654720,89280).
 \end{split}                                                     \tag{25}
\]
Divide by \(47\,625\,000\). The lab enumerates all 549 retained labeled patterns, in 23 orbits, and checks the normalization and symmetry. The following are exact finite statements under this law.

* Conditional on any labeled triple of positive probability, each prescribed vertex of that triple sees the fourth with probabilities \((17,16,17)/50\) for incoming, gap and outgoing. This imposes all row and column degree equations with up to three old sites. Marginalization gives the smaller tests.
* Signs on two disjoint pairs are independent. Together with the preceding marginal statements this gives the product identities for disjoint unrooted flags of total order at most four.
* The directed triangle probability is zero, yet \(a=17/50\), \(h=1/50\). With the three-site notation of (2),
\[
             y=3471/317500,\qquad Z=527/15875,\qquad
                        3y-Z=-1/2500 .
\]

### 6.2. PROVED · Complete positivity of both extension matrices

Fix the ordered root pair \(0,1\), of sign \(e=0\) or \(1\). For the next label \(k\) encode its two incidences as \(3(1+s_{0k})+1+s_{1k}\), numbered from zero. Define \(M_e\) by counting the weights in (25) jointly for the types of labels 2 and 3, with the specified root sign and **before** normalization. The reverse root follows by symmetry.

The lab verifies
\[
                  M_e=\sum_\ell c_\ell v_\ell v_\ell^T,
          \qquad c_\ell>0,\quad v_\ell\ge0,\quad \sum v_\ell=50.   \tag{26}
\]
Reshape each \(v_\ell\) into a \(3\times3\) table in row-major order. Its two margins both equal \((17,16,17)\). For a gap, entries 2 and 6 are each at least 1. For a forward arc, entry 2 is zero and entry 6 at least 1. These entries count \(1\to k\to0\) and \(0\to k\to1\). Thus every component table, when divided by 50, satisfies the first-order two-step price inequalities (14) with \(p_i=h\) and pair price \(h\) on arcs, zero on gaps. The weight-stationarity equation holds at the one-site level because the formal indegree is \(a\) and the rooted triangle count vanishes.

**PROVED · Certificate reconstruction.** The 15 and 10 tables are specified by their upper-left \(2\times2\) corners in the lab constant BASES. The margins determine the other five entries. Restrict to indices \((0,1,2,3,4)\) for a gap and \((0,1,3,4)\) for an arc. Solve (26) on the upper triangle of that principal submatrix by exact rational elimination. The least coefficients are \(62802991/71531595\) and \(17521/184\), respectively. Substitution checks **all 81 entries** in each full matrix. Their ranks are five and four. The factorization is stronger than positive semidefiniteness. Conditional on the pair, one can choose a table with probability proportional to \(c_\ell\) and sample the two incidence types independently from it. This recovers the pair-rooted moments, with the edge between the two extension sites marginalized.

### 6.3. BARRIER · Precisely what fails

There can be no certificate of a positive lower bound for \(T\) at \(a=17/50\) made solely from the following tests.

1. Nonnegative probabilities of oriented patterns through four sites, marginal identities, exchangeability and the disjoint product identities through that order.
2. The row and column degree equalities above, even with all directed triangles forbidden.
3. The ordinary rooted square tests with total order at most four, and the pair-local constraints in (26).

Indeed (25)–(26) satisfy all of them. For two roots the only nontrivial square uses one new site on each side, exactly the two matrices. For one root the one-new-site type has the fixed degree distribution, so its square matrix is rank one, and products with two-new-site flags of total order four have the same fixed marginal by the triple condition. For zero roots use disjoint independence. More roots allow no nonconstant square at that order. Constants or smaller types are obtained by summing coordinates. Consequently this relaxation cannot prove \(T\ge c(3a-1)^\alpha\) for **any** \(c>0,\alpha>0\).

**BARRIER · Scope.** This does not rule out general sum-of-squares arguments in the entries of an actual matrix, tests with more sites, or arguments forcing compatibility of the conditional tables across different roots. In particular the reciprocal common-gap weights in (6) use functions of the actual pair neighborhoods. The law in (25) is not evidence for a graph violating CH. Treating its conditional tables as one global matrix would require exactly the missing realization argument.


## 7. PROVED · Exact replay and adversarial search

The standalone lab uses the following command.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn53_global_datg_lab.py
```

The lab verifies the trace identities before and after row reduction, the vertex counts, a rational eigenbasis calculation with both signs of the spectrum, the finite tournament corrections, the ordered charge and all its discarded terms. It tests 36 supercritical weighted tournaments and audits 33 triple-charge examples, including a kernel with zero gap rows. It checks mixed Taylor coefficients symbolically, feasible cycle endpoints, both clone conversions including reciprocal rates, the strict prices in (17), the one-site descent and the full primal and dual game calculation in §5.3. For the two choices of (20) it constructs the actual enlarged matrix and checks the score, trace and improvement. It reconstructs the four-site certificate independently of any optimization software.

**PROVED · Search protocol and result.** The search uses integer masses \(m_i\mid72\), \(W=\sum m_i\), and flows \(f_{ij}\) with
\[
 x_i=m_i/W,\quad C_{ij}=f_{ij}/(2m_im_j),\quad
 f_{ij}+f_{ji}\le2m_im_j,\quad \sum_j f_{ij}=A m_i .
\]
Consequently \(a=A/(2W)\), and \(B=144W\,CX\) is integral with row sums \(72A\). The sign test is
\[
        (144W)^3D=2\operatorname{tr}B^3-(144W)(216A-144W)^2.
\]
The lab checks feasibility on every scored proposal. Nonnegative matrix products for the cubic use signed 64-bit integers with the guard \(n(144W)^3<2^{63}\). The final subtraction uses Python integers. Other certificates use integers and exact rational or symbolic arithmetic.

With seed 530713, the unequal-weight cohorts start from reciprocal rates on 9, 15, 24 and 36 sites, using both diagonal conventions. The targets for \(A\) are \(\lfloor2W/3\rfloor+1,\lfloor3W/4\rfloor,\lfloor4W/5\rfloor\). Structured seeds include intervals, \(C_4[C_7^{1,2}]\), the 16-site strict trap and a thinned quadratic-residue construction modulo 31. Only supercritical starts are used. Proposals exchange flow within a row or reverse equal flow around a triple. An occasional uphill move permits escape from greedy minima.

**PROVED · Finite outcome.** Of 24,855 scored trials, 19,708 used unequal masses and 15,641 had \(1/3<a\le3/8\). There were four zero scores and no negative scores. These counts include repeated proposals. They concern this exact replay only. The supplied GPU experiment is separate and is not a premise.

**BARRIER.** The trial set is neither exhaustive nor a random sample from a specified distribution on all kernels. The rational four-site obstruction is a statement about a relaxation. The two results cannot be combined into a proof by extrapolation.

## 8. OPEN · What remains

**PROVED · Necessary conditions for a sharp failure.** By equalizing and using the half-diagonal model, one must face \(g>(\sqrt{33}-5)/4,\ \gamma>1/4,\ Z>0\) and \(\lambda_1+\lambda_2<0\). There must be a positive gap triple with \(\sum B_{ij}/t_{ij}<2\) for the prices of §2.2, since otherwise (6) and (2) give \(D\ge0\). The same triple, ordered as in §2, must satisfy both
\[
 P-Q>1-d_i-d_j-d_k,\qquad
 1-6g+g^2/d_k+g^2/\max(d_i,d_j)<0 .
\]
The first follows by dropping the nonnegative extra prices and applying (5). The second follows from (8). Section 2.3 shows why finding a bad triple alone is insufficient.

**OPEN.** No argument here proves that the surplus elsewhere always covers the bad triples. Alternatively, (23) identifies the exact missing improvement for a negative graph. It requires a single distribution of new incidences meeting every old row’s constraint at once. The four-site data do not prescribe such a distribution. Neither universal statement in (20) is established here, and no counterexample to either is obtained. The general-cutoff CH problem remains open here as well.

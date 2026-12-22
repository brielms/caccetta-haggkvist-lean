# Turn 65 · Choosing triangle prices from the gap matrix

**OPEN · Unrestricted sign.** I have no violation of Survivor A and no universal proof of the scalar coffee-drop inequality. A strict pentagonal **objective separation** is possible with all signed triangle cuts, but the vector minimum on that example is positive even after subtracting the target. The distinction matters.

**PROVED · Results.** A single linear program on gap rows produces SOS certificates on all the requested inputs. It has no tree as input and uses no Gram optimization. At a putative negative minimum, arbitrary chains of free transfers have a cut criterion. A simultaneous mass and score change cancels the demand on its support and yields a strictly positive finite deletion bill at a suitable vertex. Separately, at \(a\ge1/3\) all integer cutoffs reduce exactly to the first five tests \(q=3,\ldots,7\).

**PROVED · Conventions.** Each label covers the claim and argument following it. See the [standalone exact lab](dag_turn65_global_datg_lab.py) and [Turn 64](dag_turn64_global_datg.md) for the previous witnesses and normalizations. Use a probability \(x>0,\ X=\operatorname{diag}x,\ 0\le G=G^T\le J,\ W=J-G,\ d=Gx,\ g=x^Td=1-2a,\ h=3a-1,\ \delta_i=d_i-g,\ \sigma^2=\sum x_i\delta_i^2\). All sampled indices have independent law \(x\). The skew vectors \(u_{ij}\) have norm at most one, zero on absent edges and on the diagonal. Put \(U_{ij}=W_{ij}u_{ij}\) and require
\[
 \sum_jx_j U_{ij}=\delta_i c,\quad \|c\|=1,\qquad
 w_{ijk}=W_{ij}W_{jk}W_{ki},\quad
 L_{ijk}=w_{ijk}\left(1+\sum_{\rm cyc}\langle u_{ij},u_{jk}\rangle\right).
\]
The forward cuts are \(L_{ijk}\ge0\) on distinct sites. Repetitions follow from boxes. Write \(\mathcal C=\mathbb E L/4,\ D=\mathcal C-h_+^2\). In the scalar case \(C=(W+U)/2,\ Cx=a\mathbf1,\ M=CX,\ T_j=\operatorname{tr}M^j,\ \mathcal C=2T_3\).

## 1. PROVED · Exact boundaries of two mutation attempts

### 1.1. PROVED · The composition cannot create a first failure

In Turn 64's \(\Phi(A,B)\), the two copies of each input have respective individual masses \(u,v\) with \(u+v=1/2\) and \(u(1-a_A)=v(1-a_B)\). Opposite copies of one input have no join. On the four cross joins the skew sign is the product of the two copy signs times a common unit vector. Rows balance for doubly regular children. Every mixed triple either misses an edge or has two opposite unit cyclic vectors. Hence it passes the cuts with zero contribution. The parent has \(a'=u a_A+v=v a_B+u\) and \(\mathcal C'=2u^3\mathcal C_A+2v^3\mathcal C_B\).

Set \(h_i=3a_i-1,\ H_i=(h_i)_+,\ h'=3a'-1,\ m=2u^2H_A+2v^2H_B\). Directly
\[
 2u^2h_A+2v^2h_B=h'+2(u-v)^2,\qquad m\ge(h')_+ .
\]
The exact boundary is
\[
 \boxed{D'=2u^3D_A+2v^3D_B+
          4uv(uH_A-vH_B)^2+m^2-(h')_+^2.}                       \tag{1}
\]
Thus positive-branch equality for two passing children requires both sharp, \(u=v\) and equal scores, which also suffice. For a nonpositive parent offset, equality under the cuts is exactly vanishing of both child cubics. Nonnegativity of the child cubics alone gives only \(D_i\ge-H_i^2\), which leaves the sign undecided when \(H_i>0\).

**KILLED · Rule B.** The additional screens of [Neon Round 8](neon_fredholm/neon_fredholm_round8_report.md) cannot turn on its multiplier when all \(d_i=g<1/3\). Turn 64's \(A_3\) and both prime constructions there have this property and a negative uncut cubic. By (1), replacing the bad rook input by a passing input cannot give the requested first failure through the same composition.

### 1.2. PROVED · Geometry of a tight triple

For cyclic unit vectors \(f,g,k\), every pair among \(f+g,g+k,k+f\) has dot product \(B=1+\langle f,g\rangle+\langle g,k\rangle+\langle k,f\rangle\). Thus \(B=0\) exactly when the three half-sums are mutually orthogonal. Their squared lengths then sum to one. Conversely any orthogonal triple with this sum reconstructs the three unit vectors by adding the two incident half-sums and subtracting the third. In dimension two at least one half-sum vanishes, so there must be an antipodal pair. In higher dimension a tight triple with no antipodal pair spans exactly three dimensions. For nonsaturated spokes one can pad each edge separately to unit length in orthogonal coordinates to recover this **local** description. The padding generally changes the row equations.

### 1.3. KILLED · The claim that triangle cuts preserve the scalar optimum

**PROVED · Exact separation.** There is a whole family where the objective detects the odd-set obstruction of Turn 63. Take the uniform half-diagonal rook gap on \(r\times s\), with even \(r\ge6\), odd \(s\ge5\) and \(3(r+s-2)\le rs=n\). Define
\[
 z=(r-1)(r-2)+(s-1)(s-2),\qquad b=(r-1)(s-1)(r+s-6).
\]
The exact optima are
\[
 \boxed{\quad n^2 \min_{\rm vector}D=3b/4-z,\qquad
 n^2\min_{\rm scalar}D=3b/4-z+3(s-1)/4.\quad}                    \tag{2}
\]
The vector minimum stays the same under all four signed triangle inequalities even on arbitrary triples of edge coordinates.

**Lower bounds.** The row identity gives, with \(Z=\mathbb E G_{ij}G_{jk}G_{ki}\),
\[
 D=h^2-h_+^2+\tfrac32\sigma^2-Z+
   \tfrac34\mathbb E G_{ij}W_{\ell i}W_{\ell j}
                      (1+\langle u_{\ell i},u_{\ell j}\rangle).  \tag{3}
\]
Indeed expand the constant \(\mathbb E w=1-3g+3\mathbb E d_i^2-Z\) and use the row squares to replace the opposite edge \(W_{ij}\) by \(1-G_{ij}\). In the rook, \(n^2Z=z\). Each pivot's distinct active spokes form an \((r-1)\times(s-1)\) rectangle. Its gap edges split into rows and columns. On a clique of \(k\) spokes the ordered off-diagonal sum is
\[
 k(k-2)+\|\textstyle\sum v_i\|^2+\sum_i(1-\|v_i\|^2).
\]
The first terms sum to \(b\). For odd \(k\), scalar values satisfy
\[
                 (\textstyle\sum v_i)^2+\sum(1-v_i^2)\ge1.       \tag{4}
\]
The left side is separately affine on the cube and at a corner the sign sum is odd. There are \(s-1\) odd columns per pivot. This proves both lower bounds.

**Attainment.** Label the first coordinates by \(\infty,\mathbb Z/(r-1)\). Color the pair \(\infty,i\) by \(i\) and the pair \(i,j\) of finite letters by \((i+j)/2\) in the odd group. Every color occurs once at each letter. Put unit simplex vectors \(v_l\) on the \(r-1\) colors with distinct dot products \(-1/(r-2)\). Choose any skew sign matrix \(B\) on the second letters with zero row sums, for example by assigning opposite signs to each pair of opposite nonzero differences. On active distinct pairs put
\[
                  u_{(i,p),(j,q)}=v_{\mathrm{color}(i,j)} B_{pq}.
\]
The row equations and all clique sums vanish by the sign balance and \(\sum v_l=0\). On three different colors any signed bracket is at least \(1-3/(r-2)\). With a repeated color two signed vectors either cancel or coincide, giving a nonnegative bracket in both cases. For scalar attainment replace the simplex by signs with sum one. Row balance persists and each odd column sum has magnitude one.

On the **prime \(6\times5\) gap**, \(a=7/20,\ h^2=1/400\). The vector cubic is \(181/3600\) and the scalar cubic is \(193/3600\). Primeness follows since two cells in one line force every other cell in their two perpendicular lines by outside distinguishers, then all cells by the same argument in the other direction. Two cells sharing no line force a third in the row of one and in neither of their columns, reducing to the first case. On five spokes of any odd column, (4) reads \(2+\sum_{i<j}v_i v_j\ge0\) after division by two. The vector gives \(-1/2\). Adding the Gram version of (4) on these stars restores the exact scalar optimum by (2). This is a strict objective gap with cost-bearing correlations, stronger than the moment separation on a flat face in Turn 63.

**BARRIER · Sign.** The lower vector value still exceeds \(h^2\). The pentagonal inequality is necessary for the stated exact scalar optimum in the sense that the unstrengthened relaxation misses it. This does not establish its necessity for proving nonnegative defect.

## 2. PROVED · A tree-free linear program for the triangle multipliers

The key choice is to allow a square on any set of spokes, **including pairs with no gap between them**. The three stars of a triangle then compete for the same cut price. The minimizer of the local cost is an order statistic. No input partition, prior lift, orientation or spectral fit is required.

### 2.1. PROVED · Dictionary and price formula

At pivot \(\ell\) use distinct active spokes \(I_\ell=\{i\ne\ell:W_{\ell i}>0\}\). Compute gap-row distances
\[
                 d^*_{\ell i}=\sum_j x_j|G_{\ell j}-G_{ij}|.
\]
Use the following polynomial-size dictionary of subsets of \(I_\ell\).

* All nonempty intervals of the sorted distance values, including ties in full.
* Intersections with up to three closed neighborhoods of the positive-gap support. A closed neighborhood contains its center.

For each set \(Q\) and shift \(\xi\in\{0,\delta_\ell\}\) choose a coefficient \(0\le\alpha_{\ell Q\xi}\le1\), taking distinct shifts only. Put
\[
 R^\ell_{ij}=\sum_{Q\ni i,j;\,\xi}\alpha_{\ell Q\xi},\quad
 p_{\ell i}=\sum_{Q\ni i;\,\xi}\alpha_{\ell Q\xi}\xi,\quad
 E_0=\sum_{\ell,Q,\xi}x_\ell\alpha_{\ell Q\xi}\xi^2 .
\]
Zero extensions are understood. Require \(R^\ell_{ij}\le1\) for \(i\ne j\). Introduce \(0\le\lambda\le1\) with
\(p_{\ell i}-p_{i\ell}=\lambda(\delta_\ell-\delta_i)\) on active distinct pairs. No diagonal cap is imposed on \(R\).

For a triple, write
\[
 A_\ell=W_{\ell i}W_{\ell j}(G_{ij}-R^\ell_{ij}),
 \qquad
 \boxed{\quad t_{\ell ij}=\big[\min(-A_\ell,-A_i,-A_j)\big]_+,
 \quad \theta_{\ell ij}=t_{\ell ij}/w_{\ell ij}.\quad}            \tag{5}
\]
Take both prices zero on repetitions and when \(w=0\). Here \(A_i,A_j\) use the corresponding cyclic pivots. The off-diagonal cap gives \(t\le w\). Define
\[
 \mathscr L=\mathbb E\big[w-t-3|A_\ell+t|\big]
            +3(2\lambda-1)\sigma^2-3E_0-4h_+^2 .
\]
Then the single certificate is
\[
                \boxed{4D-\mathbb E\theta L\ \ge\ \mathscr L.}    \tag{6}
\]
Use the \(\alpha,\lambda\) maximizing \(\mathscr L\). Equivalently make \(t\) a symmetric variable in \([0,w]\) on active distinct triples and linearize the absolute values. After solving, use (5). Indeed per triple the cost to minimize is
\(t+|A_\ell+t|+|A_i+t|+|A_j+t|\). It is the sum of distances to \(0,-A_\ell,-A_i,-A_j\), and (5) is the lower median clipped at zero. The zero solution is feasible, the coefficient domain compact. Ties can be averaged over automorphisms. For rational data the LP has a rational optimizer. The rule returns a sufficient test for every graph, with no claim that its value is always nonnegative.

**Proof of (6).** On the row subspace,
\[
 4D=\mathbb E w-3\sigma^2-4h_+^2+
                 3\mathbb E G_{ij}\langle U_{\ell i},U_{\ell j}\rangle .
\]
Subtracting \(\mathbb E\theta L\) subtracts \(\mathbb E t\) from the constant and adds \(3\mathbb E t\langle u_{\ell i},u_{\ell j}\rangle\) to the quadratic. Split off \(R^\ell\). Its contribution divided by three equals
\[
 \sum_{\ell,Q,\xi}x_\ell\alpha_{\ell Q\xi}
       \left\|\sum_{i\in Q}x_iU_{\ell i}-\xi c\right\|^2
                  +2\lambda\sigma^2-E_0 .
\]
To see this, skew symmetry removes the symmetric part of \(p_{\ell i}-\lambda\delta_\ell\), and the remaining linear sum is \(\lambda\sum x_\ell\delta_\ell^2\). The residual has coefficient \(A_\ell+t\). Bound each dot product by the corresponding signed unit bound. Explicitly, the slack uses
\(1\pm\langle f,g\rangle=(\|f\pm g\|^2+1-\|f\|^2+1-\|g\|^2)/2\).
In the normalization of Turn 63 (6) add \(3x_\ell x_i x_j|A_\ell+t|/8\) per occurrence of each active unordered spoke, counting both occurrences if equal. A zero spoke has a constant box. This proves an SOS identity including the box coefficients.

### 2.2. PROVED · A purely local reading of the rule

For a binary gap with zero gap diagonal suppose selected unshifted sets at a pivot are disjoint, of weight one. Say a pivot groups two spokes when they share a selected set. Suppose every gap between active spokes is grouped. Its cost then vanishes. On an active distinct triangle let \(k\) count grouping pivots. The net contribution to the expectation in (6), averaged over orders, is
\[
 \begin{array}{c|rrrr}
 k&0&1&2&3\\\hline
 \theta&0&0&0&1\\
 \text{net}&1&0&-1&0
 \end{array}                                                       \tag{7}
\]
by (5). Equivalently a triple receives a positive cut multiplier only when **all three** pivots group their opposite pair. An active two-label triple has net zero if the single label groups the repeated spoke with itself, otherwise one. A single-label triple contributes one. In particular the negative configuration for this elementary grouping rule is exactly two grouping pivots. No component decomposition is assumed.

### 2.3. PROVED · One law on the requested graphs

It suffices to exhibit feasible coefficients. The LP may choose different ones. The following verification of candidate values uses known descriptions of the inputs. The dictionary and objective above are unchanged across the inputs.

**Prime products and the 12-site example.** Selecting no sets gives \(D\ge h^2-h_+^2+3\sigma^2/2-Z\) by (3). This covers the 12-site gap of Neon Round 8 with \(Z=0,\ a=877/2500\). Selecting edge-disjoint gap cliques of size at least three gives precisely the gains in the clique calculation of §1.3. The off-diagonal improvement is \(k(k-1)\) and the diagonal cost \(k\) per clique. In the four products below the cliques used are complete fibers of the active rectangle, recovered by two closed neighborhoods intersected with the spokes. In the last two products use only fibers in the complete factor.

| Gap | \(n^2Z\) | Sum of \(k(k-2)\) per pivot | Lower bound on \(n^2D\) |
|---|---:|---:|---:|
| \(K_4\square K_6\) | 26 | 60 | 19 |
| \(K_5\square K_5\) | 24 | 64 | 24 |
| \(K_3\square C_4\) | 2 | 3 | \(1/4\) |
| \(K_4\square C_4\) | 6 | 14 | \(9/2\) |

On \(T(m)\) for \(m\ge11\) take the cliques through each remaining letter among pairs disjoint from the pivot. Three pairs containing that letter and three different other letters recover the clique by intersecting their closed neighborhoods. Here \(n^2Z=2(m-2)^2\) and the gain sum is \((m-2)(m-3)(m-5)\). The difference \(3(m-3)(m-5)-8(m-2)\) has positive coefficients in \(m-11\). All these candidates have \(t=0\).

**The 42-site input.** Use the law and gaps of [Turn 63 §2.3](dag_turn63_global_datg.md). Each pivot selects its spokes at distance above \(1/2\) with shift \(\delta_\ell\). These are exactly its two external joins, since the gap rows across a join have disjoint supports and their degrees sum to more than \(1/2\). Internal distances are below \(1/2\). Additionally take the positive internal active distance in the rook as one unshifted set at each of its pivots. Take \(\lambda=1\). Internal degrees are constant within each group, so the antisymmetric condition holds and \(E_0=\sigma^2\). The exterior sets cancel every mixed triple by (7). The rook charges exactly its 24 triangles. In the other groups no internal set is selected and the internal gap is triangle-free. The internal contribution is the conditional \(h_i^2=1/400\) by (3), before the cube of the group mass. Thus
\[
 D\ge p_0^3/576+\sum_{i=1}^3p_i^3/400-h^2
       =135666294247/953562543864831 .
\]
The lab also checks the full ordered bill directly. The sign is sharp by the attaining orientation of Turn 63.

**The 992-site input.** At each pivot take each distinct positive active distance as its own set with zero shift. The following explains why this identifies exactly the 192 old types. Within a composition node, two sites across a join have disjoint internal gap rows of equal conditional degree \(g_{\rm node}\). Their distance is \(2g_{\rm node}\) times the mass of the node, since exterior rows agree. Inside a child of conditional mass \(p\) the distance is at most \(2p g_{\rm child}\) times the node mass, strictly smaller since \(g_{\rm node}=p(1+g_{\rm child})\). Within a rook all active distinct pairs have distance six leaf masses. Thus each positive band groups precisely the external active spokes of that scale, or the internal active rook spokes at the last scale. Gap pairs among active spokes are grouped. Mixed active triples have two equally large distances and one smaller distance, so \(k=1\). The only equilateral positive active triples are the rook triangles, with \(k=3\). This proves
\[
              \mathscr L/4=E_*-h_*^2>2.2\cdot10^{-7},
 \qquad E_*=\tfrac14\sum_{\rm old\ leaves}x_i^3.                 \tag{8}
\]
For arbitrary splitting, ignore zero-distance spokes. A triple within one leaf keeps its full constant, and triples using two leaves have the single grouping pivot. So (8) still holds.

**Both prime versions.** Use \(N=195439040\) from Turn 64. Old distances are integer multiples of \(1/N\). In the 1,984-site soft version each gap row changes by weighted absolute mass at most \(\eta=10^{-12}\). In the uniform binary versions the corresponding bound is \(\eta=2/(6\cdot10^{11})\) for either diagonal. Distances move by at most \(2\eta\), and \(4\eta<1/N\). The separated intervals around positive old values therefore belong to the dictionary, discarding absent spokes. The LP needs no knowledge of \(N\) to include them.

For a comparison on a common set of labels, extend the old distance groups to absent spokes by their old distances. Their membership can be kept fixed when comparing the two bills, since absent spokes have zero weight at that pivot. For distinct triples keep the old \(\theta\in\{0,1\}\) and set \(t'=\theta w'\), a feasible trial price. At each pivot write the residual as
\[
 W'_{\ell i}W'_{\ell j}\big[1-(1-\theta)W'_{ij}-R^\ell_{ij}\big].
\]
The bracket has magnitude at most one. Thus the change in its absolute weighted product is bounded by the sum of the three edge errors, as is the change in \((1-\theta)w\). This includes repetitions with \(\theta=0\). Division by four bounds the loss in (6) by \(3\eta\). Both new degrees are constant and the new scores are no larger than the old score, by Turn 64 (4)–(5). It follows that \(\mathscr L_{\max}/4\ge E_*-h_*^2-3\eta>2\cdot10^{-7}\). The binary graph may be huge. Only the distance separation and the row error enter this proof.

### 2.4. PROVED · Closure of the certificate under unequal composition

For any regular gaps \(A,B\), let \(V(G)=(\max\mathscr L+4h_+^2)/4\) denote the LP lower bound on the cubic. Then
\[
                   V(\Phi(A,B))\ge 2u^3V(A)+2v^3V(B).            \tag{8a}
\]
This holds for arbitrary feasible orientations of the parent, even when none of the four restrictions satisfies its own row equations. At each pivot copy the child's unshifted sets and add the single set of all external active spokes with weight one. Each internal distance interval rescales by the copy mass and remains below the common external distance, by the strict separation in §2.3. A child closed neighborhood still excludes every external active spoke because the join is complete. The child coefficients thus lift within the same dictionary. Here a closed neighborhood intersection is taken with at least one center, and the full spoke set is already an interval.

Use the old triangle prices internally and zero on mixed triples. With two sites in a copy and one across a join, only the single outside pivot has a nonzero residual, equal to minus the internal pair's \(W\). Its absolute cost cancels \(w\) after averaging the three orders. If three distinct copies occur, the two spokes seeing a missing opposite edge are grouped, so its residual vanishes. Missing joins with fewer than two active edges also cost zero. This proves (8a), including soft internal pairs and repetitions. Together with (1) it gives closure whenever both child LPs pass. The distinction from §1.1 is that the cross orientations are now unrestricted.

**OPEN · Universality of the sign.** Formula (5) is a graph-agnostic synthesis of star squares and cuts, with a polynomial-size LP for selecting the squares. It proves the requested common coverage. No argument here shows \(\mathscr L_{\max}\ge0\) for every graph. In particular the two-grouping-pivot loss in (7) cannot just be discarded.

## 3. PROVED · Coupled score, weight and transfer tests

Assume a least failing order in the scalar half-diagonal problem and a global negative minimum at that order, with weights and score free. Write \(\Delta_*=-D>0,\ P=CXC,\ T=T_3\). Use the equalized least-face representative of [Turn 53 §4](dag_turn53_global_datg.md), so the undirected graph of bidirectional pairs is a forest. The finite prices satisfy
\[
 \pi\ge0,\quad x^T\pi=h,\quad
 C^TX\pi=\operatorname{diag}(CXCXC)+(ah-T)\mathbf1,\qquad
 s_{ij}=P_{ji}+b_{ij}-\pi_i\ge0,\quad
 C_{ij}s_{ij}=G_{ij}b_{ij}=0,
\]
where \(\operatorname{diag}\) here takes the diagonal vector, and the pair equations are off-diagonal with symmetric \(b_{ij}\ge0\). Define
\[
 H_i^+=\{j\ne i:G_{ij}>0,\ P_{ji}=\pi_i\},\qquad
 H_i^-=\{j\ne i:C_{ij}>0,\ P_{ji}=\pi_i\}.
\]
Let \(R_+=\mathscr R,\ R_-=\mathscr D\) be the rows with empty respective sets. Both are nonempty by Turn 64 (27)–(28). A positive exit from a row in either set uses a saturated pair. Indeed a positive exit with slack has \(P_{ji}=\pi_i\) and belongs to both lists.

### 3.1. PROVED · The two Hall tests and their range

Fix \(\varepsilon=+1\) or \(-1\), let \(R=R_\varepsilon,\ F=V\setminus R,\ \rho=x(R)\). For \(i\in R,j\in F\) the respective eligibility and price for a transfer are
\[
 \begin{array}{c|c|c|c}
 \varepsilon&\text{old rate required}&\text{rate increased}&\kappa_{ij}\\\hline
 +&C_{ji}>0&C_{ij}&s_{ij}\\
 -&C_{ij}>0&C_{ji}&s_{ji}
 \end{array}                                                       \tag{9}
\]
because the old positive direction has zero reduced cost. A bottleneck subset need not have every transfer expensive. The obstruction concerns their joint load.

Route nonnegative \(q_{ij}\) with rigid row sums \(x_i\). Put \(n_j=\sum_iq_{ij}/x_j\) on \(F\), zero on \(R\), and \(\nu=\max n_j\). Form \(A\ge0\) with entries \(q_{ij}/x_i\) from \(R\) to \(F\), and row \(j\in F\) distributing \(1+n_j\) on \(H_j^\varepsilon\). Form \(B\ge0\) with only \(B_{ji}=q_{ij}/x_j\). Use \(C+\varepsilon t(A-B)X^{-1}\). It is legal for sufficiently small positive \(t\) by the eligibility in (9), the pair-preserving reversals and the definitions of the flexible lists. Row score changes by \(\varepsilon t\). For any such feasible \(t\) with \(h+3\varepsilon t\ge0\),
\[
 \sum q_{ij}\kappa_{ij}\ge
 t\left[\tfrac32-(1+\rho)(1+\nu)+
                \tfrac12\sum q_{ij}^2(1/x_i+1/x_j)\right].         \tag{10}
\]
Indeed the linear cost divided by \(6t\) is the left side. The quadratic and cubic trace terms divided by \(6t^2\) equal
\(\operatorname{tr}((CX+\varepsilon t(A-B)/3)(A-B)^2)\).
The first matrix has entries in \([0,x_j]\) in column \(j\) and diagonal \(x_j/2\). Now \(B^2=0\), \(A^2\) costs at most \((1+\rho)(1+\nu)\) by its row sums, and just the diagonal of \(AB+BA\) saves the half-sum. The target costs \(9t^2\). This proves (10) for either sign.

In particular, writing \(N_\varepsilon(S)\) for the zero-price flexible partners in (9), whenever \(\rho<1/2\) some nonempty \(S\subseteq R\) satisfies
\[
       x(S)>\frac{1/2-\rho}{1+\rho}\ x(N_\varepsilon(S)).          \tag{11}
\]
Otherwise the capacitated Hall criterion gives a full zero-price routing with \(\nu\le(1/2-\rho)/(1+\rho)\), contradicting the strictly positive diagonal term. For \(\rho\ge1/2\) this uniform congestion argument gives no positive sink capacity. The next criterion has no mass condition.

### 3.2. PROVED · Exact free transfers through arbitrarily many rows

Add one reservoir vertex \(0\), separate from all old labels. Draw arcs
\[
 0\to i\quad(H_i^+\ne\varnothing),\qquad
 i\to0\quad(H_i^-\ne\varnothing),\qquad
 i\to j\quad(C_{ij}>0,\ s_{ji}=0,\ i\ne j).                      \tag{12}
\]
A unit transferred from \(i\) to \(j\) decreases \(i\)'s weighted exit by one and increases \(j\)'s by one. The first two arc types open a gap or remove a positive exit. For a signed mass direction \(z\), score direction \(b\), write \(w=Cz+b\mathbf1\). Prescribe net **inflow** \(d'_i=x_iw_i\) and \(d'_0=-\sum_i d'_i\). There is a zero-price first-order response with exact row demands if and only if
\[
       \sum_{i\in S}d'_i\le0
         \quad\text{for every set with no incoming arc in (12).} \tag{13}
\]
This includes sets containing \(0\). To prove completeness, regard each pair as three shares \(C_{ij},C_{ji},G_{ij}\) of a unit, with prices \(P_{ji}-\pi_i,P_{ij}-\pi_j,0\). By stationarity every occupied share minimizes price. Any tangent change moves shares from occupied states to other states, and all costs are nonnegative. Zero total cost permits only transfers between price minima. These are precisely (12), multiplying pair changes by \(x_ix_j\). Conversely small transfers have capacity on every used source state. The cut test follows by ordinary flow feasibility with unbounded arc capacities, or by decomposing a potential decreasing along arcs into indicators of upper level sets. For \(z=0\), a free upward shift requires that every row be reachable from \(0\), and a free downward shift requires that every row reach \(0\). Curvature must still be checked.

There is also an exact alternative when **all** signed redistributions with \(\sum z_i=0\) are allowed. A first-order free shift \(b=\varepsilon\) is impossible precisely when there is a potential \(p\), \(p_0=0,\ p_j\le p_i\) on every arc \(i\to j\), with
\[
        \mu=Xp|_V,\qquad C^T\mu=a(\mathbf1^T\mu)\mathbf1,
            \qquad \varepsilon\,\mathbf1^T\mu>0 .               \tag{14}
\]
Here \(\mu\) can be signed. Indeed the cone of divergences projected onto the old vertices is generated by the incidence vectors of the arcs. Add the linear space \(XC\mathbf1^\perp\) and separate \(\varepsilon x\) from the resulting polyhedral cone. Orthogonality to this space gives the constant column equation, with the constant determined by pairing with \(x\). The converse follows by pairing the demanded divergence with \(p\).

If \(C\) is invertible, the only normalized candidate is \(\mu_*=a C^{-T}\mathbf1\), of sum one. Both score signs are blocked at first order exactly when \(X^{-1}\mu_*\), extended by zero, is constant along every arc. Thus the support of \(\mu_*\) must lie in \(\mathscr R\cap\mathscr D\). In particular, if it has no zero coordinates and even one directly flexible row exists, at least one coupled score direction is free to first order.

**BARRIER · Simultaneous rigidity.** The strict price example of Turn 53 §4.4 already has \(\mathscr R=\mathscr D=V\), no free reversal and invertible \(C\). The lab verifies these facts directly from its 16-label matrix. Its defect is \(12/256>0\). Hence both transfer contradictions can be evaded at the level of the price equations, even after allowing all signed redistribution. This does not exhibit a negative global minimum.

### 3.3. PROVED · Shrinking a Hall subset without creating demand on the moving sites

For **any** nonempty \(S\subseteq V\), including a Hall bottleneck, choose a probability \(z\) supported in \(S\) and a number \(\ell\) such that
\[
       (Cz)_i\le\ell\ (i\in S),\qquad
       (Cz)_i=\ell\quad(z_i>0),\qquad \ell=z^TCz\le1/2.           \tag{15}
\]
To see existence, on the simplex of \(S\) take a fixed point of
\(z\mapsto\operatorname{proj}_{\Delta_S}(z+(Cz)|_S)\) by Brouwer. The projection inequality says \(z\) maximizes the linear functional \(Cz\) there. Pair capacity gives the upper bound. Replacing \(C\) by \(-C\) in the projection gives the minimum version with reversed inequality. Equivalently one can try each support with linear equalities and inequalities. Use the maximum version on \(\mathscr R\) subsets and the minimum version on \(\mathscr D\) subsets.

Put \(b=-\ell,\ w=Cz-\ell\mathbf1,\ y=x-tz\), with absolute score \(a-t\ell\). Then \(w_i\le0\) on the chosen upward bottleneck, and \(w_i\ge0\) on the chosen downward bottleneck, respectively. The weighted demands satisfy the exact cancellation
\[
                      y_i\,t w_i=t x_iw_i .                     \tag{16}
\]
It is essential that \(z_iw_i=0\) separately. A first-order flow passing (13) now lifts to an **exact** free motion for small \(t\). Write \(Q_{ij}\) for the signed weighted rate changes from any such flow, so \(\sum_jQ_{ij}=x_i w_i\). Use
\(C'_{ij}=C_{ij}+tQ_{ij}/(y_i y_j)\) off the diagonal. All old source shares used are positive, pair transfers preserve the sum, and (16) verifies the scores. The weighted premium is identically zero. One can also add mass by reversing \(z,b\) and testing the opposite divergence anew.

Write \(L=X^{-1}Q,\ R_z=C\operatorname{diag}(z)C\). For every such flow, Turn 64 (22) at second order gives
\[
 \boxed{\begin{aligned}
 6\operatorname{tr}(CX L^2)-6\sum_{ij}Q_{ij}(R_z)_{ji}
   &\ge (1-3\ell)^2-2h(1-3\ell)+3D\\
   &\qquad -6\sum_{ij}z_i z_j C_{ij}P_{ji}.
 \end{aligned}}                                                  \tag{17}
\]
Indeed the weighted matrix increment is \(t\operatorname{diag}(y)^{-1}Q\), and the row-price terms in the curvature combine into \(6\sum z_i\pi_i w_i=0\). This gives a dichotomy even for isolated rigid rows. Either an explicit closed cut fails (13), or the inequality (17) holds for every free routing. The right side need not always be positive.

### 3.4. PROVED · Single-site deletion with a strictly positive bill

For \(S=\{v\}\), (15) forces \(\ell=1/2\). The remaining rows have signed demand \(C_{iv}-1/2\) per unit release, while row \(v\) has none. Thus (13) requires the weighted mean of column \(v\) to be at most \(1/2\) on **every nonempty subset of old vertices with no incoming arc**, and at least \(1/2\) on every such subset with no outgoing arc. The latter follows by complementing the sets containing the reservoir. These conditions are also sufficient for a free first-order repair. They identify the precise obstruction from an isolated row in either rigid set, regardless of its mass. In (17) the right side becomes \(1/4+h+3D-3P_{vv}\). We can also allow paid changes and delete the whole site.

Put \(m=x_v,\ y=x-me_v,\ Y=\operatorname{diag}y,\ s=1-m\). Use any legal half-diagonal child on the surviving sites with absolute row floors \(a-m/2\), and put
\[
 L=(C'-C)Y,\quad e_i=(L\mathbf1)_i-m(C_{iv}-1/2)\ge0,\quad
 E=\sum_{ij}y_i L_{ij}(P_{ji}-\pi_i)+\sum_i y_i\pi_i e_i .
\]
Use only surviving indices in the sums and matrix products. The floor allows surplus, so the feasible set is nonempty by the constant rate \(1/2\). Both parts of \(E\) are nonnegative by the pair prices and row prices. The exact necessary inequality is
\[
 \begin{split}
 6\left[E+\operatorname{tr}((CY+L/3)L^2)-
       m\sum_{ij}y_iL_{ij} C_{jv} C_{vi}\right]&\ge B_v,\\
 B_v=m^2(1/4+h-3P_{vv})+(1-3m)\Delta_*
                     -(1-m)(m/2-h)_+^2 .                        \tag{18}
 \end{split}
\]
For the derivation insert \(z=me_v,\ b=-m/2\) in Turn 64 (22). The extra row surplus adds precisely \(6\sum y_i\pi_i e_i\) to the linear cost. The two pure cubic terms \(2(m/2)^3\) and \(m(m-3m/2)^2\) cancel. Smaller-order validity gives the bonus \(s^3\Delta_*\), with a subtraction \(s(m/2-h)_+^2\) for clipping the target. The remaining defect coefficient is \(1-3m\). Equivalently the left side minus \(B_v\) is exactly \(2\operatorname{tr}((C'Y)^3)-s(h-m/2)_+^2\).

**PROVED · Some \(B_v\) is strictly positive.** A reciprocal-forest leaf here includes an isolated vertex. Write \(r=4P_{vv}\). At any leaf,
\[
                 m\le r\le1,\qquad 2T\ge r^3/4 .                \tag{19}
\]
Indeed if its sole reciprocal neighbor has mass \(n\) and \(p=4C_{vj}C_{jv}\le1\), then \(r=m+np\). The diagonal and two-label terms give \(8T\ge m^3+n^3+3mn(m+n)p\ge(m+np)^3\). Use just \(m^3\) if isolated. Thus \(h>r^{3/2}/2\). For \(m\le1/3\) the defect term in (18) is nonnegative. With \(t=\sqrt r\),
\[
 1/4+h-3r/4>(1-t)^2(1+2t)/4,\qquad
                 (1/2-h/m)_+^2\le(1-t)^2/4,
\]
so \(B_v>0\), including when clipping occurs.

Otherwise every leaf has mass above \(1/3\). There are exactly two leaves and the forest is a single path. Order one is impossible and order two already has \(Z=0\) by the zero gap diagonal, hence passes by (3). Thus the lighter leaf satisfies \(m\le1/2\) and \(r\le m+n<2/3\), excluding the other heavy endpoint. Now \((3m-1)/m^2\le2\). If \(h\le m/2\), then \(h\le1/4\), so
\(2\Delta_*=2(h-\sqrt{2T})(h+\sqrt{2T})\le h-\sqrt{2T}\).
The same two estimates with \(h-2\Delta_*\ge r^{3/2}/2\) in the first one suffice, since \(t<1\) and \(1+2t>1\).

In the unclipped case use \(\Delta_*\le\min(h^2,g^2)\le1/25\). Indeed \(Z\le\mathbb E d_i^2\) in (3), and \(2h+3g=1\). By (19)
\[
 \frac{B_v}{m^2}\ge \tfrac14+\sqrt{r^3/4+\Delta_*}
                              -3r/4-2\Delta_*>0 .
\]
The expression decreases in \(r\) up to \(2/3\) by differentiation and is concave in \(\Delta_*\). At \(r=2/3\) the two endpoint checks are \(2/27>1/16\) and \(2/27+1/25>(1/4+2/25)^2\). This proves the assertion without an extra score hypothesis.

**PROVED · A finite linear obstruction without a feasibility escape.** In (18) introduce nonnegative \(L^+,L^-\) with \(L=L^+-L^-\), zero diagonal and bounds \(L^+_{ij}\le y_j(1-C_{ij}),\ L^-_{ij}\le y_j C_{ij}\). Enforce the pair capacities on \(C'=C+LY^{-1}\) on surviving labels, and \(e\ge0\). Put
\[
 A^+_{ji}=\sum_{k\ne j} y_k(1-C_{jk})(2C_{ki}+1)/3,\qquad
 A^-_{ji}=\sum_{k\ne j} y_k C_{jk}(2C_{ki}+1)/3 .
\]
Replace the trace in (18) by
\(\sum_{ij}y_i(L^+_{ij}A^+_{ji}+L^-_{ij}A^-_{ji})\) and minimize the resulting linear expression. Its minimum is at least \(B_v\). Indeed the intermediate closing rate is \((2C_{ki}+C'_{ki})/3\) between zero and \((2C_{ki}+1)/3\), and the formula bounds the two same-sign products from above, dropping nonpositive products. The feasible polytope is compact and contains the constant-rate child. At the selected leaf this is a strictly positive required payment even if no zero-price transfer exists.

**BARRIER · Remaining scalar step.** The positive bill is a necessary lower bound. I have no universal upper bound beating it. The free-flow cut test can fail, and a feasible paid child can incur enough cost. No sign contradiction is inferred just from (18).

## 4. KILLED · Turn 64 (15) on the continuous extremizer

Use \(a\in[1/3,1/2)\) and \(H_q=qa-1\) in this section. For the continuous interval kernel \(C_\infty^a\), convolution of its steps gives
\[
 2T_3=h^2,\quad P_4:=6T_4=H_4^3-4h^3,\quad
 24T_5=P_5+(5a-2)_+^4,\qquad P_5=H_5^4-5H_4^4+10h^4 .          \tag{20}
\]
Indeed at winding \(m\) reflect the steps in \(a\) and take the simplex slice of sum \(ja-m\). Inclusion-exclusion for exceeding \(a\) gives \(\sum_{i=0}^j(-1)^i\binom ji((j-i)a-m)_+^{j-1}\) in units \((j-1)!\). Only order five can wind twice here.

The old \(J_4=D+3T_4/(2H_4)\) fails the **single \(q=6\) term** of \(I(a)\) everywhere, since
\[
 J_4-\frac{(6a-1)^2}{20}
     =-\frac{(7a-2)(13a^2-10a+2)}{5(4a-1)}<0.
\]
The quadratic has negative discriminant. Thus the conjunction in that test has empty scope on the stated extremizer. This is a loss in the sufficient test.

### 4.1. PROVED · Exact finite reduction for arbitrary scalar inputs

For an equalized nonnegative scalar matrix at \(a\ge1/3\) let
\(F_M(R)=\sum_{j\ge3}T_j R^j/j\) and
\(G_q(H_q;M)=[R^q]e^{H_qR}F_M(R)-H_q^{q-1}/q!\).
Then the first five cutoffs are necessary and sufficient for all of them.
\[
 \boxed{\quad G_q(H_q;M)\ge0\ \text{for all }q\ge3
 \quad\Longleftrightarrow\quad G_q(H_q;M)\ge0\quad(3\le q\le7).\quad}  \tag{21}
\]
For \(q\ge4\), divide \(q!G_q\ge0\) by \(\binom q3 H_q^{q-3}\). The resulting requirement is
\[
 \sum_{j=3}^q \frac6j T_j\prod_{k=3}^{j-1}\frac{q-k}{qa-1}
                 \ge \frac{6(qa-1)^2}{q(q-1)(q-2)} .             \tag{22}
\]
Every existing factor on the left is nondecreasing in \(q\), with derivative \((ka-1)/(qa-1)^2\), and new terms are nonnegative. The right side is nonincreasing from seven onward. Indeed, for \(B=1/a\), the comparison polynomial
\((q+1)(q-B)^2-(q-2)(q+1-B)^2\) has nonnegative coefficients in \(q-7,3-B\) and constant 3. This extends the monotonicity used for just two moments in Turn 64.

These five finite tests also imply the full real-axis inequality. To include the analytic step explicitly, set
\[
 \mathcal B(R,a)=(1-aR)\left(e^R-Re^{(1-a)R}
               +(1/2-a)R^2e^{(1-2a)R}-1\right),\quad z=Re^{-aR}.
\]
Under the local inverse \(R=R(z)\), substitution in coefficient extraction gives
\[
 \sum_{q\ge3}G_q(H_q;M) z^q
      =\frac{e^{-R}}{1-aR}(F_M(R)-\mathcal B(R,a)).              \tag{23}
\]
In fact \(dz/z=(1-aR)dR/R\), and \([R^q]e^{H_qR}\mathcal B=H_q^{q-1}/q!\) for \(q\ge3\). Each exponential of rate \((q-i)a\) multiplied by \(R^i(1-aR)\), \(i=0,1,2\), cancels at order \(q\), leaving only the subtracted constant's contribution. Lower coefficients vanish. The inverse series has coefficients \((an)^{n-1}/n!\) for \(n\ge1\) by inversion, with radius \(1/(ae)\) and nonnegative coefficients. Thus \(|R(z)|\le R(|z|)<1/a\) throughout that disk. The return series converges there after substitution by the row sum. This proves (23) on the full positive branch.

### 4.2. PROVED · Three traces suffice on the whole extremizer

Keep \(T_3,T_4,T_5\) alone in (22) for \(q=4,\ldots,7\), omitting unavailable terms. With (20) and even dropping the second winding of \(T_5\), the surplus times \(H_q^2\) is bounded below by
\[
 h^2 H_q^2+\frac{q-3}{4}H_q P_4+
       \frac{(q-3)(q-4)}{20}P_5-\frac{6H_q^4}{q(q-1)(q-2)} .
\]
Substitute \(a=(1+h)/3\). Its coefficients in ascending order are

| \(q\) | \(1\) | \(h\) | \(h^2\) | \(h^3\) | \(h^4\) |
|---|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | \(1/9\) | \(5/9\) | \(4/9\) |
| 5 | \(1/162\) | \(13/162\) | \(22/27\) | \(128/81\) | \(68/81\) |
| 6 | \(1/54\) | \(77/270\) | \(101/45\) | \(379/135\) | \(359/270\) |
| 7 | \(23/567\) | \(259/405\) | \(596/135\) | \(1696/405\) | \(787/405\) |

All are nonnegative. Equation (22) applies directly to these nonnegative trace integrals. For the real axis there is also a shorter check. Write \(b_j=j![R^j]\mathcal B\). Then \(P_4-b_4=4ah^2\), \(P_5-b_5=5aP_4\) and \(b_j\le0\) for \(j\ge6\) by [Turn 63 (15)](dag_turn63_global_datg.md). Hence coefficientwise comparison suffices. In particular the sharper three-trace test succeeds everywhere the old common two-trace test failed.

**OPEN · Remaining goal.** The five-test reduction concerns the supercritical scalar branch. It does not prove the five inequalities on unrestricted inputs, nor does it address arbitrary lower scores at larger cutoffs. The new multiplier program still needs a universal sign or a strict mutation. There is no unrestricted capstone closure.

**PROVED · Reproduction.** The [lab](dag_turn65_global_datg_lab.py) uses exact rational, integer and symbolic operations. It checks the two attaining orientations and their separation, the dictionary witnesses, the gap-row distances of the 992-site construction by its four vertex orbits, the perturbation margins, the moment polynomials and the finite price arithmetic. The proofs for arbitrary sizes are above.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn65_global_datg_lab.py
~~~

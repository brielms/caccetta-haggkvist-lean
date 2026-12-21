# Turn 48 · Whole-plane UHP in DATG

**OPEN · Scope.** This is a study of first obstructions to Caccetta–Häggkvist. Neither unrestricted CH(3) nor all-cutoff CH is proved here. The [exact lab](dag_turn48_uhp_datg_lab.py) checks the identities, finite constructions and numerical certificates. The universal arguments are analytic. A sampled search is labeled separately from any theorem it suggests.

**PROVED · Conventions and inputs.** A legal graph is finite, loopless and oriented, of directed girth greater than the integer \(q\ge3\). Rows of \(A\) are tails. Write \(O_i,I_i,F_i\) for exits, predecessors and distinct nonneighbors, \(p(U)=\sum_{i\in U}p_i\), and \(D[x]=x^TDx\). Put
\[
 k=q-1,\quad h=q-2,\quad m=qh,\quad N=n-1,\quad J=\mathbf1\mathbf1^T,\quad
 F=J-I-A-A^T,\quad B=I+qA,\quad K=B-J .
\]
Clique and independence restrictions concern the underlying graph. Saturated means no further legal arc can be added. A module has uniform exterior incidence in each direction. Prime excludes proper nonsingleton modules. A tight law is a positive probability with \(Bp=\mathbf1\), balanced if also \(B^Tp=\mathbf1\).

For \(w\ge0,\ W_*=\sum w_i,\ r=b\mathbf1-Aw\), set
\[
 \Phi_c=\|r_+\|^2-\|(r-cw)_+\|^2+(F+(1-c)I)[w]/m-cb^2,\qquad
 \mathcal V(x,b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)F[x]-b^2 .
\]
Use the orders \(n_\Phi\le n_V\le n_{\rm CH}\) of a nontrivial zero with \(0<c<1,\ 0\le b\le W_*\), strict negative clipped excess for \(x,b\ge0\), and weighted failure \(Kx>0,\ x\ge0\). An order may be infinite. The term “first zero” uses the least admissible parameter on a first support, as in T42. Use [T35](dag_turn35_uhp_datg.md), [T38](dag_turn38_uhp_datg.md), [T40](dag_turn40_uhp_datg.md), [T42](dag_turn42_uhp_datg.md), [T44](dag_turn44_uhp_datg.md), [A45](dag_turn45_trackA.md), [T46](dag_turn46_uhp_datg.md) and [A47](dag_turn47_trackA.md) for the preceding results. Symbols are local to each section.

## 1. PROVED / BARRIER · Branch 1 and the exterior of a flexible region

### 1.1. PROVED · The limit hypotheses and a saturation principle

In binary Branch 1, \(n=n_V=n_{\rm CH}\), write \(H_*=K^{-1}\ge0,\ e=(1+\mathbf1^TH_*\mathbf1)^{-1},\ p=eH_*\mathbf1,\ \lambda=eH_*^T\mathbf1,\ P=1-e\). Use T46 §1's sequence formulation. It suffices to assume the two equalizer equations \(Bp=B^T\lambda=\mathbf1\), both sums \(P\), the floors \(p_i,\lambda_i\ge e/k\), clipped validity on erasures in both directions and validity at uniform input \(x_i=1/s,\ b=1\) on all legal orders \(s\) up to a bound tending to infinity. These are uniform implications from finite hypotheses, without postulating distinct least orders for a fixed conjecture.

At \(q\ge4\) T46 already gives \(ne\to0\). Consider a subsequence \(ne\to E>0\) at three. We use the weighted limit argument of A47 §§1.2–1.3, with its pointwise erasure bound. Its §1.4 gives \(\limsup ne<1/7\). Section 1.4 below improves this to \(5/36\) by preserving clipping through the same limit. On a nonatomic probability space \((\Omega,\nu)\) there is a kernel \(W\) and a bounded nonnegative density \(f\) of integral one. With \(U=W+W^T,\ L=\mathbf1_{\{WW^T>0\}},\ S=\mathbf1_{\{W=1\}},\ G=1-U,\ J_0=W(1-W)\), where products in these definitions are pointwise,
\[
  W\mathbf1=\tfrac13\mathbf1,\quad U\in\{0,1\},\quad J_0=J_0^T,\qquad
            4E f(x)^2\le9\int J_0(x,y) f(y)\,d\nu(y).             \tag{48.1}
\]
The directed triangle integral of \(W\) is zero. On the positive support \(S+L\) this still holds, by nonnegativity. In particular every cyclic word of length three in \(S,L\) has zero integral. Thus the \(L\)-neighbors of almost every point are independent and both two-step path integrals between the ends of almost every double pair vanish. The path sets use **available directions**. Taking both directions on every singly exposed pair would be unjustified.

For clarity, the limit uses label masses \(p_i/P\) with the internal clockwise interval of length \(1/3\) on each label and counting densities \(P/(np_i)\). Joint cut approximation with refining bins of the densities gives the row equation and the zero triangle integral. In a positive-density bin cell take the conditional law \(w\) on its labels and erase \(i\) by moving \(a_i=p_i/(1-w_i)\) times \(z_i=\mathbf e_i-w\) off the base \(p\). Multiplication by \(w_i/a_i\) cancels the first variations. The ordinary upper estimate gives
\[
 e(1+3P)\sum_i w_i(1-w_i)/p_i
 \le \sum_i w_i a_i(9\|Az_i\|^2+3F[z_i]).
\]
The last gap term is negligible on such a fixed cell. Block-mean prediction of each row bounds the weighted column variance by the integral of \(W(1-W)\) in the refining limit, giving (48.1) as detailed in A47 (47.4)–(47.5). The same construction works on reversal, without identifying the two base measures.

**PROVED · Saturation in a form used below.** Any kernel \(V\in[0,1]\) with \(V+V^T\le1\), zero directed triangle integral and row integrals **at least** \(1/3\) must have row integrals exactly \(1/3\) and fill every occupied pair. This holds under the smaller-order uniform tests alone. Only the available directions will be used in rounding.

Approximate \(V\) in \(L^2\) within \(\epsilon\) by block constants on \(t\) cells. Draw one independent point in each of \(s\) equal strata arranged consecutively by cells, omitting self positions. With \(d_i\) the sampled row sum divided by \(s\), conditioning on the row and using the block predictor on unmixed strata gives
\[
 \mathbb E\sum_i(1/3-d_i)_+^2\le\epsilon^2+(t+1)/s.
\]
The missing own stratum costs \(1/s\) in row mean and at most \(t\) strata mix cells. Complete each exposed pair and round the fractional tail allocation to at least \(\lfloor s d_i\rfloor\) at every row. Hall's inequalities follow by counting allocated mass incident with any set of rows. Orient unmatched pairs in an available direction. No triangle occurs almost surely. The uniform clipped test bounds the number of pairs divided by \(s^2\) by \(1/3-1/(2s)+\sum_i(1-3d_i^{\rm out}/s)_+^2/6\). Its expectation is at least half the exposed area less \(1/(2s)\). Send \(s\) to infinity and then \(\epsilon\) to zero. The exposed area is at most \(2/3\), and the sum of the two kernel masses is at least that large. This proves both assertions, including saturation in (48.1).

**BARRIER · Differentiation.** On a sampled graph the squared residual is a sum over rows. Even if the initial residuals were zero, at \(x_i=(1+\epsilon h_i)/s\) the quadratic cost would be \(9\epsilon^2\sum_i(-(Ah)_i/s)_+^2\). This may scale as \(s\epsilon^2\). The graphon gap variation is of order \(\epsilon\). Vanishing unscaled base excess therefore does not justify differentiating the limiting inequality to get \(G\mathbf1=1/3\). We use exact row repairs instead.

### 1.2. PROVED · Every flexible region needs infinitely many exterior constraints

**Theorem 1A.** Let \(W\) have the kernel properties in (48.1), without requiring a density \(f\), under the uniform tests of §1.1. Take a positive-measure set \(H\) such that
\[
 \int_{D\times(H\setminus D)}J_0\ \ge\ c\,\min(\nu D,\nu(H\setminus D))
                   \quad (D\subset H),\qquad c>0 .                \tag{48.2}
\]
For every positive-measure \(X\subset H\), the operator of incoming columns
\[
                     W|_{H^c\times X}
\]
has **infinite rank**. Here and below sets and restrictions are modulo null sets. More precisely, for every positive-measure independent \(X\subset H\), put \(\phi(x)=\int_H W(y,x)\,d\nu(y)\). There is no typical point \(x_*\in X\) and bounded signed density \(\rho\) on \(X\) satisfying
\[
 \int_X\rho=1,\qquad
 W(y,x_*)\ge\int_X W(y,x)\rho(x)\,d\nu(x)\quad(y\notin H\text{ a.e.}),\qquad
 \phi(x_*)\ge\int_X\phi\rho .                                     \tag{48.3}
\]
Typical means outside the null set of exceptions to the row, independent-set, pair and rooted triangle conditions for this fixed \(X\). The theorem concerns the **whole** exterior. There is no condition on internal rank, the number of exterior vertices or their internal graph.

**Proof of the flow step.** On \(H\) any real demand \(d\) with \(\int_H d=0,\ \|d\|_\infty\le c\) is the row sum of an antisymmetric kernel \(T\) with \(|T|\le J_0\). For a measurable set the necessary cut inequality \(|\int_D d|\le\int_{D\times(H\setminus D)}J_0\) follows by also using the complement. For a simple function \(v\), integration of levels after subtracting its minimum gives
\[
 \int_H vd\le\tfrac12\int_{H^2}J_0(x,y)|v(x)-v(y)|.
\]
This extends to \(L^2\) by approximation. The right side is the support function of the allowed row sums, attained by \(T=J_0\operatorname{sgn}(v(x)-v(y))\). The box of antisymmetric kernels is bounded, convex and weakly closed in \(L^2\), hence weakly compact. Its row image is weakly compact by continuity. Separation proves the assertion. By scaling, demands of order \(O(t)\) can be met with \(|T|\le O(t)J_0\).

**Proof by insertion.** Suppose (48.3) holds. Replace \(\nu\) by the law with old density \(r=1-t\rho\) (extend \(\rho\) by zero) and one new atom of mass \(t>0\) copying \(x_*\). Take \(t\) small enough that \(1/2\le r\le3/2\). Use zero inside the atom. All available directions remain legal by the rooted conditions. The new row of the atom still has integral \(1/3\) by independence of \(X\). Each old row has gained \(tD(y)\), where
\[
 D(y)=W(y,x_*)-\int_X W(y,x)\rho(x)\,d\nu(x).
\]
This is nonnegative outside \(H\) and zero on \(X\). Consequently
\[
 \int_H rD=\int_H D=\phi(x_*)-\int_X\phi\rho\ge0.
\]
Set \(a=(\int_H rD)/(\int_H r)\). Use the flow step with \(d=t r(a-D)\) on the **old** \(H\), then add \(T(x,y)/(r(x)r(y))\) to the old kernel on \(H^2\). This is an admissible orientation change. Its size is bounded by \(J_0\) for sufficiently small \(t\), which is at most both \(W\) and \(W^T\) on the double support. Each old row of \(H\) now gains \(ta\) overall. Thus all row integrals are at least \(1/3\).

**Proof of strict gain.** The atom may still have fractional external incidences. Simply filling its interior could then create triangles. Let \(u(y)=W(x_*,y)\) on old points with their new measure \(r\,d\nu\). Its integral is \(1/3\). Split off a fraction \(\beta\in(0,1/2)\) of the atom. Choose a set \(P\) of old points of mass exactly \(1/3\) with
\[
                    \{u>1-\beta\}\subset P\subset\{u\ge\beta\}.
\]
This is possible for small \(\beta\) by nonatomicity and continuity of measure, since the mass of \(\{u=1\}\) is strictly below the integral and that of \(\{u>0\}\) strictly above it whenever \(u\) is fractional on a set of positive measure. For binary \(u\) use its support. Give the distinguished piece outward incidence \(\mathbf1_P\) and the remainder \((u-\beta\mathbf1_P)/(1-\beta)\). On exposed pairs the opposite direction is the complement, and gaps stay gaps. Every old row integral is unchanged and both pieces have the old row sum. No new exterior direction has been used. Inside the distinguished piece insert a complete one-way join between two equal halves. Its identical **binary** exterior prevents a triangle through the new arcs, and there are no arcs to the other piece of the atom. This gives strict row gain on a positive mass, contradicting §1.1. Atoms can throughout be represented by uniform intervals without internal arcs until the last operation.

**Proof of the rank assertion.** Condition (48.2) implies \(\int_H J_0(x,y)\,d\nu(y)\ge c\) a.e. on \(H\) by testing subsets of mass at most half. Hence every positive subset of \(H\) contains an independent subset of positive measure by intersecting with a typical double neighborhood. Restrict to this smaller \(X\). If the exterior rank were finite, represent the columns in a finite basis, with bounded coordinate functions by choosing an orthonormal basis. Adjoin \(1,\phi\) to those coordinates to get a bounded vector \(v(x)\). Its moment matrix \(M=\int_X vv^T\) has range containing \(v(x)\) almost everywhere, by testing a basis of its null space. Choose a typical \(x_*\) there and solve \(Ma=v(x_*)\). Then \(\rho(x)=a^Tv(x)\) satisfies (48.3) with equality. This proves Theorem 1A.

**PROVED · Stronger order restriction.** On such an independent \(X\), for almost every \(x\) the set of \(z\in X\) with \(W(\cdot,z)\le W(\cdot,x)\) a.e. on the exterior and \(\phi(z)\le\phi(x)\) has measure zero. Otherwise normalize its indicator in (48.3). In particular merely taking an infinite collection of repeated exterior types cannot suffice.

### 1.3. PROVED · What the exterior must retain

There is a version which charges only rows with small capacity to the chosen region. Put \(g_H(y)=\int_H J_0(y,z)\,d\nu(z)\). In (48.3) one can instead require
\[
 \int_X\rho=1,\qquad |D(y)|\le C g_H(y)\ \text{off }H,\qquad
                     \int_\Omega D\ge0                            \tag{48.4}
\]
for any finite \(C\). To see this, after insertion first remove the exterior changes by adding the antisymmetric correction with exterior-to-interior entries
\[
             -t D(y)J_0(y,z)/(g_H(y)r(z)),
\]
taken as zero when the denominator vanishes. These have magnitude \(O(t)J_0(y,z)\), and the old exterior density is one. The resulting change of each interior row is still \(O(t)\). Its integrated value on the interior is \(t\int_\Omega D\) by antisymmetry and \(D=0\) on \(X\). Apply (48.2) exactly as before to level the interior changes. Thus, for every \(\epsilon>0\), the incoming columns on \(\{y\notin H:g_H(y)<\epsilon\}\times X\) must have infinite rank. For the moment matching proof include the **full** incoming marginal, and note that the unmatched part has bounded difference and \(g_H\ge\epsilon\).

**PROVED · Consequences for Branch 1.** A positive \(E\) guarantees existence of a region (48.2) **inside the part of positive counting density**. Indeed (48.1) gives positive \(J_0\)-integral on the square of \(\{f\ge a\}\) for some \(a>0\), by monotone convergence. On that space maximize
\(\int J_0(x,y)u(x)u(y)-\eta\int u\) over \(0\le u\le1\) for sufficiently small \(\eta>0\). The maximum is positive and attained by weak compactness and approximation by finite rectangle sums. A downward variation on \(\{u>0\}\) gives \(2J_0u\ge\eta\) there, by first restricting to \(u\ge1/j\). Thus its support has internal degree at least \(\eta/2\). Split along zero cuts. This terminates since every part has mass at least \(\eta/2\). Each resulting region satisfies (48.2). For small sides of measure below \(\eta/4\) this follows by subtracting their squared mass. For cuts with both sides bounded below, failure would give a weak limit of indicators \(v\) with \(\int J_0(x,y)v(x)(1-v(y))=0\) on the part. Symmetry and positive degree force \(v\) to be an indicator a.e., a forbidden nontrivial zero cut.

Consequently \(ne\to0\) at three whenever in one orientation every candidate positive limit has a region as above with finite-rank incoming columns on a positive part from the low-capacity exterior at **any** positive tolerance. The same conclusion holds if those columns modulo functions bounded by a multiple of \(g_H\) have a bounded finite-dimensional representation. Precisely, one may allow a decomposition \(\sum_{j=1}^r a_j(y)b_j(x)+R(y,x)\) on the exterior with bounded factors and \(|R(y,x)|\le C g_H(y)\). Match \(1,b_j\) and the full incoming marginal as before. This permits continuous exterior variation. In particular we exclude **every finite-step mixed kernel with positive double area** under the smaller-order tests. If the flexible degree has positive essential infimum, the whole space splits into finitely many such regions. Between regions the same argument applies to any one of them when its exterior profiles have finite rank. For arbitrary inter-region rank in this last situation the simultaneous sampling theorem A47 §1.5 supplies the exclusion.

**OPEN.** Positive counting density need not be bounded below on the full lifted probability space. The proof gives a necessary infinite-dimensional obstruction, without proving that such an obstruction is realizable in a first failure.

### 1.3a. PROVED · A restriction on every pair of sufficiently close rows

**Theorem 1B.** Assume the saturated kernel hypotheses of Theorem 1A. For two rows \(x,x'\), write \(o_1=W(x,\cdot),o_2=W(x',\cdot)\), and \(i_1,i_2\) for their incoming profiles. Take pointwise maxima and minima with superscripts \(+,-\), respectively. Put
\[
 D_*=\{0<o_1<1,\ 0<o_2<1\},\qquad
 C_*=\int_{D_*}\min(o^+,i^+),\qquad
 d_*=\tfrac12\|o_1-o_2\|_1 .
\]
For almost every pair with \(0<C_*\) and \(d_*\le C_*\), **neither row has a gap at a double neighbor of the other**.

Indeed fix a typical independent set \(X\) obtained as the double neighborhood of one point. Sample two independent points in \(X\) with normalized law. Replace \(X\) by this product space with two equal tags, keeping its total mass and putting no internal arcs. Ineligible pairs keep their original incidences in tag order. For an eligible pair put on its two tags the outward and inward profiles
\[
              (o^+,i^-),\qquad(o^-,i^+).
\]
These obey the pair capacity and preserve both totals against every exterior position. Every incoming and outgoing path through one new tag has both directions available through **one and the same** old point, by the intersection on one side. Thus no directed triangle is introduced. The row sums are \(1/3+d_*,1/3-d_*\). Transfer
\[
        h(y)=\frac{d_*}{C_*}\mathbf1_{D_*}(y)\min(o^+(y),i^+(y))
\]
outward from the first tag to the second, and inward in reverse. This stays within the two capacities because on \(D_*\) the new pairs before transfer both have sum one. No extra directions are used. All rows now have sum \(1/3\). But where a double meets a gap, both tags have a positive unsaturated pair, untouched by this transfer. By §1.1 this can occur only on a null set. Integrating over the point which furnished \(X\) proves the assertion on all eligible pairs, since each such pair has a positive measure of common double neighbors.

**PROVED · Rectangles covering the double support.** Up to null sets there are countably many measurable rectangles \(X_j\times Y_j\) covering \(L\), with \(U=1\) a.e. on each rectangle. Both factors can be chosen independent. To prove this, restrict first to rows on which \(\{a\le o\le1-a\}\) has measure at least \(b>0\), for positive rational \(a<1/2,b\). Partition those rows into countably many cells of \(L^1\)-diameter below \(ab/4\) in their outward profiles by separability. Within a cell every two typical rows share at least \(b/2\) measure of double neighbors, by discarding points with absolute difference at least \(a/2\). Thus \(C_*\ge b/4>d_*\), using \(o^++i^+\ge1\) on the common double set. Each cell is independent, by the mixed triangle condition. For a cell \(X_j\) set \(Y_j=\{y:\int_{X_j}L(x,y)\,d\nu(x)>0\}\). Integrating the first assertion over row pairs now gives \(U=1\) a.e. on \(X_j\times Y_j\). Subdivide the second factor by the same countable family of independent cells, which covers every row of positive double degree up to null sets.

In particular a positive double part requires a positive-area occupied rectangle between independent sets, even when no finite-rank hypothesis is imposed. More precisely, at least one of these rectangles can have double density exceeding any prescribed number below one. Refine by finite rectangle partitions approximating \(L\) in \(L^1\) inside a rectangle of positive double integral. Some subrectangle has the stated density. This assertion concerns **occupied** rectangles. The proof does not give a positive rectangle of all double pairs.

### 1.4. PROVED · A clipped variance bound at three

There is a quantitative gain even with an arbitrary exterior. In the sequence formulation of §1.1,
\[
                  \boxed{\displaystyle \limsup ne<5/36.}          \tag{48.5}
\]
We give the clipping argument and the complete parameters of the continuum certificate. On an incoming block with mean \(d=W(y,x)\), put \(u=f(x),v=f(y)\). The strengthened pointwise version of (48.1) is
\[
 4E u^2\le\int \big[9d(1-d)v-(1-d)v(3d-u/v)_+^2\big]\,d\nu(y).
                                                                  \tag{48.6}
\]
The subtracted expression is zero at \(v=0\). To justify it, use the conditional erasure of §1.1 but subtract the negative squares even before dropping the erased row. On row \(j\) the residual divided by \(a_i\) is \(p_j/a_i+3(A_{ji}-(Aw)_j)\). The negative square occurs only for a missing arc. On a fixed positive-density column cell the factor \(1-w_i\) in \(p_j/a_i\) tends uniformly to one. After multiplication by the row counting density the negative-square function is bounded and continuous even at zero row density, and the two density-bin errors are uniformly small. More explicitly, \(v(3d-u/v)_+^2\) has absolute partial derivatives in \(u,v\) at most \(6,9\) on the positive quadrant. Within a row cell, average the binary conditional row means using the actual column law \(w\). The clipping loss depends on the actual row mean, so we pass to the row limit before refining the column cells. The actual conditional row means converge in \(L^1\) at each fixed limiting column cell to the integral of \(W\) over that column cell divided by its mass, by the rectangle discrepancy bound tested on the positive and negative row errors. The circle correction costs \(o(1)\) there since these labels have size \(O(1/n)\). Thus one first passes to the limit at the fixed column cell with row means unresolved, then refines the column partition. The conditional kernels converge in \(L^2\) to \(W\) by the joint approximation of §1.1. On bins bounded away from zero all scaling factors converge with vanishing bin error since \(np_i=P/f_i\), and \(n e(1+3P)\to4E\). Equivalently, before taking the final pointwise limit the left side is \(4E\mathbb E_C f\) and the bracket on the right has the additional factor \(1/f(x)\) inside the cell average. Refine on \(f\ge a>0\), then let \(a\downarrow0\). At zero column density (48.6) holds by nonnegativity of the bracket.

On a double pair interchange the two ends and replace \(d\) by \(1-d\). The sum of the two brackets is at most
\[
        (u+v)\,T(x,y),\qquad T=\min(9J_0,R),\qquad R=17/8 .
\]
Indeed minorize the first positive-part square by \(2t z-t^2\) at \(z=3d-u/v\) with \(t=1/2+3(d-1/2)/8\), and use \(1-t\) in the reverse direction. The coefficient of \(u\) in the resulting upper bound is
\[
 9d(1-d)-d(6(1-t)(1-d)-(1-t)^2)+2(1-d)t
       =17/8-3x^2(301+90x)/128,\qquad x=d-1/2 .
\]
The other coefficient uses \(-x\). At \(u=v,\ d=1/2\) the clipping constant is exact. Off doubles both brackets vanish. Put \(v_0=T\mathbf1,\ a=\int v_0,\ z=\int v_0^2\). Integration and Cauchy give \(4E(1+w^2)\le a+w\sqrt{z-a^2}\) for \(w=\|f-1\|_2\). Hence \(8E\le a+\sqrt z\).

**PROVED · Spectral certificate.** Use the symmetric and skew parts of \(3W-J\), compressing to mean-zero functions as in A47 §1.4. Write \(S_*=(J-3G)/2,\ s=\|S_*\mathbf1\|^2\) and let \(b\) be the sum of the two largest positive eigenvalues of the symmetric compression, padded by zeros. Put
\[
 r^2=(1-b^2)/2-2s,\qquad c=\min\{r,1/2+\sqrt{2s}\},\qquad
 l=b^3/4-cr^2 .
\]
The inequalities needed from A47 (47.7)–(47.8), retaining our **smaller** variance, are
\[
 \begin{split}
 0\le a&\le3/2-2s-2(1+l)/(3b),\quad a^2\le z,\\
 z&\le R^2(1+12s+24cs-8l)/27,\\
 z&\le R(a+2\sqrt{s(z-a^2)})/3 .                                \tag{48.7}
 \end{split}
\]
For precision, the symmetric compression has squared Hilbert–Schmidt norm \(1/2-2s\). Its negative eigenvalue magnitudes are at most \(c\) by the centered sign-function estimate in A47 §1.4. Hence its cubic trace is at least \(l\). The skew compression has squared norm \(3/2-2s-9\int J_0\le3/2-2s-a\). The centered cubic trace of the sum is \(-1\), since \(3W\) fixes constants and has zero cubic trace. Pairing the symmetric compression with the skew Gram matrix costs at most \(b/2\) times this squared norm, by the paired skew singular values. This gives the first upper bound and \(b>0\). Also \(27\operatorname{tr}G^3=1+12s-8\operatorname{tr}S_*^3\), with \(\operatorname{tr}S_*^3\ge l-3cs\). Writing \(D=L\mathbf1\), the double-neighborhood squares give \(\operatorname{tr}G^3\ge\int D^2\) as in A47 (47.7). Since \(v_0\le RD\), this gives line two. On a double pair \(v_0(x)\le R(G\mathbf1)(y)\) by independence. Integrate against \(T\), then use \(3G\mathbf1=1-2S_*\mathbf1\) and Cauchy to get the last line.

The lab excludes \(a+\sqrt z\ge10/9\) on the full rectangle \(0\le b\le1,\ 0\le s\le1/4\) in **1,293 boxes**, maximum depth 20. In each box bound \(r^2,c\) above and \(l\) below by interval substitution. Form upper bounds \(A,Z\) from the first two lines, dropping infeasible boxes and imposing \(A\le\sqrt Z\). Use \(a\ge a_-=(10/9-\sqrt Z)_+\). Intersect eight times with the last line using upper \(A,s,Z\) and lower \(a_-\) on the right and updating \(a_-\). Discard if \(a_->A\), else bisect along the larger of the \(b\)-width and eight times the \(s\)-width. Upper square roots use integer square root with upward rounding. No leaf survives. This proves (48.5), without a finite-order graph search.

### 1.5. PROVED / KILLED · Finite spectral erasures and the exact redistribution barrier

**PROVED · A signed projection test.** Assume binary outregular Branch 1, of degree \(d\), so \(qd\ge n\) by the equalizer. For five, T46 (46.11) is decreasing in \(a=qd-n\ge0\) and already negative at one for \(n\ge7\), where its value is \((118-17n)/15\). A longest simple path has all exits of its last vertex on the path at backward distances at least five, so \(n\ge5+d\ge7\) (degree one is incompatible with \(5d\ge n\) and girth). Thus \(n=5d\). More generally take \(n=qd\) at any cutoff. Write \(V=A^T\mathbf1,\ \Delta=(2k/h)n+1\). Every real orthogonal projection \(P_0\) killing \(\mathbf1,V\), of codimension \(r\), must satisfy
\[
 \boxed{\quad \Delta(n-r)^2/n
    \le q^2\|AP_0\|_F^2+(q/h)\operatorname{tr}(FP_0).\quad}       \tag{48.8}
\]
At unit weights and threshold \(n+1\) the ordinary excess is \(-\Delta\). Its weight gradient lies in the span of \(\mathbf1,V\). Move in direction \(-P_0\mathbf e_i\) until a first weight vanishes. With \(m_i\) the largest coordinate of \(P_0\mathbf e_i\), the step is \(1/m_i\) for a nonzero column. The ordinary full-row excess dominates the clipped excess after erasure. Hence the quadratic coefficient is at least \(\Delta m_i^2\), also true for a zero column. Sum and use \(m_i\ge(P_0)_{ii}\) and Cauchy. No inregularity is required.

At five this gives a finite test involving only the order. Let \(z_j\) be the eigenvalues of \(A/d\) apart from one Perron root, with algebraic multiplicities, and put \(y_j=|z_j|^2\). For a conjugation-closed selection \(J_1\) of \(l\) roots discard their real invariant space together with the Perron vector and \(V\), of combined dimension \(r\le l+2\). One can take the roots in any desired order of conjugate blocks by orthogonal triangularization, starting with \(\mathbf1\). Then \(\sum_j y_j\le4\) and \(\|AP_0\|_F^2\le d^2(4-\sum_{J_1}y_j)\), by the Frobenius norm on the discarded subspace. Also \(\operatorname{tr}(FP_0)\le -(n-r)+2d\sqrt{5r}\), by \(\operatorname{tr}A=0\) and Cauchy against \(I-P_0\). Consequently
\[
 \sum_{J_1}y_j\le4/3+7r/n,\qquad
 H:=\sum_{j:\operatorname{Im}z_j\ne0}(y_j-7/n)_+\le4/3+14/n .
\]
Indeed use \(\Delta\ge8n/3\) and \((16r+2\sqrt{5r})/3\le7r\), then select the positive summands. Now \(\operatorname{tr}A^4=0\) forces \(\sum_{\rm nonreal}y_j^2\ge1\), while conjugate pairing gives \(y_j\le7/n+H/2\) there. In particular
\[
          1\le28/n+(7/n+H/2)H .                                \tag{48.9}
\]
The limiting right side is at most \(8/9\). This is an effective finite obstruction using just fourth moments and the erasures. It does not eliminate every finite possibility. Reverse for constant indegree.

**KILLED · Optimizing the threshold and redistributing the deleted unit cannot by itself settle five.** Here is a sharp distinction between the legal graph problem and the erasure calculation. At every odd prime \(q\ge5\), take \(v\in\mathbb F_q^{2r},\ a\in\mathbb F_q,\ r\ge1\), a nondegenerate alternating form \(\omega\), and arcs
\[
                (v,a)\longrightarrow(w,a+1+\omega(v,w)).
\]
This binary orientation is regular both ways with \(d=q^{2r},\ n=qd\). It has no loop or opposite pair by alternation. Different columns have at most \(d/q\) common predecessors, by solving one nonzero linear equation when the vector parts differ, and none for distinct translates with identical vector part. The reverse has the same property. It is **not legal**, since fixing \(v\) gives a directed \(q\)-cycle. We use it to isolate the obstruction to the inference from regularity and the restricted erasure tests alone.

Erase any \(i\), put \(x=\mathbf1-\mathbf e_i+u,\ u_i=0,\ u\ge0,\ t=\sum u_j\le1\). At **every** threshold \(b\ge0\) the clipped excess of the erasure is positive. To see this write \(b=n+z\). A minimum occurs in \([-q,q]\) in \(z\), since below this interval all residuals clip to zero, and above it they are all nonnegative with half derivative \((n-2)z-nt+q(Au)_i\ge0\). Use the tangent to the squared positive part at \(qA_{ji}\) on each surviving row. Its sum gives at least
\(q^2d+2nz-2q^2\sum_{j\ne i}(A^TA)_{ij}u_j\).
The increase in the gap term is at least \(2(q/h)(n-2-2d)t\). Subtracting the threshold square and using T46 (46.11) at zero gives the lower bound
\[
 E_q(0)-q^2-4q/h
      =((q-1)(q-4)n-2q)/h-q^2>0
\]
since \(n\ge q^3,\ (q-1)(q-4)\ge4\). The starting full graph has negative excess at \((\mathbf1,n+1)\). Thus even optimizing over this entire simplex and the threshold misses the failure. Arbitrary signed changes to other surviving weights or girth information can bypass this barrier. **OPEN** for finite regular exclusion at all higher cutoffs.

### 1.6. PROVED · The circle cannot carry a double part, even without the clipped tests

Let \(W(x,y)=w(y-x)\) on the probability circle with row mean \(1/3,\ 0\le w\le1\), zero directed triangle integral. Then \(w\) is binary a.e. For a large odd prime \(p\), mark residues whose centered intervals of width \(1/p\) have more than \(9/10\) relative density in \(S=\{w>0\}\). No three marked residues sum to zero, with repetitions allowed. Indeed two independent uniform offsets on the first two intervals have negative sum in the third with probability \(3/4\) when centered at a zero sum. The density of that sum is bounded by \(p\), so the three losses total at most \(3/10\). This would give positive triangle integral.

For a nonempty marked set \(A\) of size \(r\) one has \(r\le(p-1)/2\) since a translate of \(A\) misses \(-A\). Also \(|A+A|\ge2r-1\). Otherwise enlarge the sumset to \(C\) of size \(2r-2\). The polynomial \(\prod_{c\in C}(X+Y-c)\) vanishes on \(A^2\), but its coefficient of \(X^{r-1}Y^{r-1}\) is nonzero modulo \(p\). This is impossible by applying the functional \(\sum_{a\in A}f(a)/\prod_{b\ne a}(a-b)\) in each variable. By univariate interpolation it kills degrees below \(r-1\) and gives one at \(r-1\), which extracts just that coefficient at total degree \(2r-2\). Hence \(3r\le p+1\). The interval averages of \(\mathbf1_S\) converge in \(L^1\) to \(\mathbf1_S\) by approximation by finite interval unions, so \(|S|\le1/3\). Equality with the mean proves the assertion.

**BARRIER · Mixed search.** The lab also searches seeded cyclic step supports with a forced pair of opposite steps, insisting that no three available steps sum to zero. It counts the four mixed triangle words separately and uses saturation with half on each double, giving equal row and column means. For a fixed support this realizes the largest possible common mean, by counting occupied pairs. The 192 seeded trials have maximum mean \(25/93\). None of the sampled supports reaches \(1/3\), so none qualifies for the subsequent all-orientations test. This search does not settle the unrestricted measurable case. The finite-step exclusion in §1.3 is independent of the search.

## 2. PROVED / KILLED · Two caps, cycle prices and a missing complementarity condition

Use \(h=q-2,\ k=q-1,\ m=qh,\ \delta=1-c,\ M=mc,\ \gamma=1+M\). At the earliest parameter of an induced-minimal binary failure, take the notation of [T46 §2](dag_turn46_uhp_datg.md). With \(w>0,\ r=b\mathbf1-Aw\), write
\[
 s=(-r)_+,\quad t=(r-cw)_+,\quad l=\min(w,r_+/c),\quad d=w-l,\quad D=F+\delta I .
\]
The onset equations include
\[
 b=\sum l_i,\quad Aw+cl+t=b\mathbf1+s,\quad Dw=M(A^Tl-t),
 \quad D(\gamma l+d)=M(Ad-s),\quad t_i d_i=s_i l_i=0 .            \tag{P1}
\]
We use the induced version justified in T44 §1. An induced-minimal failure is strong, even if saturation is not imposed. This follows by completing a join between components as in T40 §5.1. Throughout this section, positivity on binary supports passes to arbitrary thinnings by monotonicity. The substitution theorem of T42 §5.3 then allows complete substitutions by any other valid graphs, also followed by thinning.

### 2.1. PROVED · Every orientation at underlying girth greater than the cutoff

**Theorem 2A.** At every \(q\ge3\) the inequality \(\Phi_1\ge0\) holds for **all orientations of all graphs of undirected girth greater than \(q\)**. More generally it suffices that every nonsingleton strongly connected induced subgraph admit a probability \(p\) with
\[
           hAp\le Fp,\qquad h A^Tp\le Fp .                       \tag{P2}
\]
For a cycle of length \(g\) inducing exactly its cycle arcs, uniform prices on the cycle suffice whenever every exterior vertex has \(R\) incoming and \(S\) outgoing neighbors on it satisfying
\[
                  kR+S\le g,\qquad R+kS\le g.                    \tag{P3}
\]

**Proof.** From (P1), \(mA^Tl>F(l+d)\) and \(mAd>F(k^2 l+d)\), entrywise, since \(w>0,\ \delta>0,\ \gamma/M=1+1/M\). Add \(k\) times the first inequality to the second and divide by \(q\). This yields
\[
                 h(A d+k A^T l)> F(k l+d).
\]
Pairing with \(p\) contradicts (P2). This is a diagonal choice of prices in T42 (28). On the cycle the requirement is \(g-3\ge h\). Off it the gap count is \(g-R-S\), giving (P3). For the undirected girth theorem, take a shortest directed cycle in the induced subgraph. It is chordless, since either direction of a chord would shorten it. Two contacts of any exterior label along the cycle have cyclic separation at least \(q-1\) in either direction, or a segment and the two spokes give a forbidden undirected cycle. Thus \(k(R+S)\le g\), also true with zero or one contact. This proves the theorem.

**PROVED · Scope at three.** Condition (P3) allows *any* two contacts with an induced cycle. In particular every legal orientation where every induced directed cycle has no outside vertex adjacent to three or more cycle sites passes. It suffices to find just one suitable cycle on each strong restriction. Even the first condition works on all wheel-free underlying graphs, where a wheel means a chordless rim of length at least four and an outside vertex adjacent to at least three rim sites.

For example take \(a\to b\to j,\ a\to j\), and arbitrary nonempty collections of internally disjoint return paths from \(j\) to \(a\) and from \(j\) to \(b\), each of length at least three, with no other arcs. Every directed cycle uses a full return path, and a chordless one closes by the direct arc back to \(j\). Outside sites have at most two neighbors there. The graph is four-clique-free with acyclic outgoing neighborhoods. Both \(a,b\) have only \(j\) as a sink among their exits. Each lies on a cycle avoiding all of its other exits, so the marked tails at \(j\) in T46 Theorem 2A cannot be independent. Thus (P3) handles actual internal arcs in a forced fiber. At all cutoffs (P3) can use any number of exterior vertices meeting the same cycle.

**KILLED · Direct higher-cutoff analogue of the single head.** Merely replacing the coefficient three in T46 (C2) by \(m\), as obtained by charging one full sink, cannot prove the higher-cutoff result. On a directed cycle of length \(q+1\), uniform \(y\) and \(\tau=0\) give every such score \((m+1)/(q+1)>1\) for every \(q\ge4\). The cycle satisfies (P2) with equality. The simultaneous use of the two equations in (P1) avoids this loss.

### 2.2. KILLED · Support containment does not repair the selector LP at three

For every full sink arc \(i\to j\), meaning \(O_i\cap O_j=\varnothing\), one has \(O_j\subseteq F_i\). Use **all** such arcs as tests and write \(G_{ij}=F_i\setminus O_j\). For \(y,\tau\ge0,\ Y=\sum y_i\) the original and strengthened tests require all scores
\[
 L_{ij}^{(\theta)}=3(y(I_i)-\tau_i)+y_j+\tau_j-\theta\, y(G_{ij})
                      >Y,\qquad \theta=0,\ 1                    \tag{P4}
\]
respectively. In fact (P1) implies both with \(y=l,\tau=t\). For \(\theta=1\) use
\(3(l(I_i)-t_i)=(Dw)_i/c>w(O_j)+w(G_{ij})\)
and \(w(O_j)\ge b-l_j-t_j\). This keeps the gaps missed by the head without making any assumption on the subgraph inside a fiber.

**PROVED · The support issue.** At onset \(t_j>0\) indeed implies \(l_j=w_j>0\). A selected head of zero price gives a headless test. A head outside a source component of the positive support can, however, have positive price in a different component. Moreover the two strict systems (P4) are unchanged in feasibility by requiring \(y_j=0\Rightarrow\tau_j=0\). One can add the same sufficiently small positive number to every \(y_j\), leaving \(\tau\) fixed, by openness. For a quantitative witness normalize \(Y=1\) and maximize the least score. For prices \(f_{ij}\ge0\) of total one on the tests, set \(p_i=\sum_j f_{ij},\ a_j=\sum_i f_{ij}\), \(v_k=\sum_{ij:k\in G_{ij}}f_{ij}\). The matching dual minimizes \(L\) subject to
\[
                 a\le3p,\qquad 3Ap+a-\theta v\le L\mathbf1 .     \tag{P5}
\]
Indeed these are the coefficients of \(\tau\) and \(y\) in the priced sum. A strict optimal value above one need not have a full-support optimal column even though it always has full-support strict columns.

**KILLED · Even four-clique-free and acyclic outgoing.** In order \(0,\ldots,7\) use the following exit sets, with digits denoting separate labels,
\[
 \mathcal H=(4,\ 2,\ 3,\ 0,\ 25,\ 1236,\ 137,\ 0134).
\]
The lab constructs this legal strong graph by deleting arcs hitting four-cliques from the ramp below. It verifies outgoing acyclicity and four-clique exclusion. The \(\theta=0\) optimum is \(15/14\), attained at
\[
 14y=(0,0,0,0,3,3,4,4),\qquad 14\tau=(0,6,3,6,0,0,0,0).
\]
In lexicographic arc order a matching dual is
\(126 f=(6,0,7,18,21,27,0,20,0,27)\).
Adding \(1/1000\) to each input price \(y_i\) gives a strictly positive witness with minimum margin \(59/875\) above its new total. In contrast, the \(\theta=1\) optimum is \(912/1039<1\), so the omitted gap charge alone defeats this obstruction.

**KILLED · The gap charge alone on general acyclic outgoing neighborhoods.** On the legal A39 ramp
\[
 \mathcal R=(14,\ 2,\ 3,\ 0,\ 125,\ 1236,\ 0137,\ 0134)
\]
every nonempty exit set is acyclic. The strengthened optimum is \(82/81\), with
\[
 162y=(56,0,0,0,47,32,27,0),\qquad
 162\tau=(0,115,23,23,0,0,0,0),\qquad
 243f=(7,28,25,21,47,38,27,50).
\]
The same perturbation gives minimum margin \(119/16200\). Neither example is a failed two-cap inequality. The second also shows why a proof based only on treating the internal fiber by stronger estimates cannot establish a universal selector packing for (P4).

**KILLED · The first obstruction persists on unbounded primes.** For any integer \(r\ge1\), replace 5 and 6 in \(\mathcal H\) by independent cells \(X=\{x_0,\ldots,x_r\}\) and \(Z=\{z_0,\ldots,z_r\}\). Keep all prescribed external joins. Between these cells use \(x_0\to Z\) and \(x_i\to z_i\) for \(i>0\) only. Projection preserves legality, four-clique exclusion and outgoing acyclicity. The core on \(x_0,z_0\) and the singleton labels is strong. Every new \(x_i\) receives from 4 and hits 1, and every new \(z_i\) receives from \(x_0\) and hits 1. Thus the whole graph is strong.

For primeness, every transversal using an arc \(x_i\to z_j\) induces the prime graph \(\mathcal H\) (the lab closes pairs in the base under distinguishing outsiders). A module meeting such a transversal twice contains all of it, hence all vertices since each remaining copy sees its singleton labels nonuniformly. A proper module meeting both new cells but no transversal twice is distinguished by 4. Within a single cell distinct incidence signatures in the opposite cell distinguish every pair. These alternatives exhaust the possibilities.

Use the \(\theta=0\) column on \(\mathcal H\) above before perturbation, placing all price of 5 at \(x_0\) and sharing the price of 6 equally on \(Z\). All copies of 5 and 6 have zero upper error. Row 4 still selects just 2, the rows in \(X\) select just 3, and those in \(Z\) select 1 and 3. None of the selected heads changed price. Each incoming price is preserved, including \(y(I_{z_i})=y_{x_0}\). Add \(1/(56|V|)\) to every price. Each score in (P4) at \(\theta=0\) only increases while the total grows by \(1/56\), leaving strict margin at least \(3/56\). Section 2.3 proves \(\Phi_1\ge0\) on the base, so all these obstructions also have two-cap validity by substitution and thinning.

### 2.3. PROVED · A complementary pair of tests with arbitrary exterior structure

Here is a way to use the support condition that survives perturbation. For sets \(D_0,T_0\) of permitted coordinates define the LP
\[
 \begin{array}{rl}
 \text{maximize}&L\\
 \text{subject to}&A(y+z)+y+\tau\ge L\mathbf1,\qquad
                 F(y+z)+3\tau\le3A^Ty,\\
 &y,z,\tau\ge0,\quad \sum y_i=1,\quad
             \operatorname{supp}z\subseteq D_0,\quad
             \operatorname{supp}\tau\subseteq T_0 .
 \end{array}                                                    \tag{P6}
\]
Its upper certificate at one consists of a probability \(u\) and \(v\ge0\) with \(Q=A^Tu-Fv\) such that
\[
 Q+u+3Av\le\mathbf1,\qquad Q_{D_0}\le0,\qquad u_{T_0}\le3v_{T_0}.
                                                                    \tag{P7}
\]
These follow by direct pairing with the first and second rows, respectively. All versions can be checked without positivity assumptions on \(u\) beyond nonnegativity.

**Theorem 2B.** It suffices for \(\Phi_1\ge0\) at three that on each nonsingleton strong induced restriction the complementary choices \(D_0=V\setminus T,\ T_0=T\) are covered by certificates (P7). A certificate on larger permission sets covers all smaller choices. In particular one may pick just **one** vertex \(j\) on a restriction and use the two tests
\[
 (D_0,T_0)=(V\setminus\{j\},V),\qquad (V,V\setminus\{j\}).        \tag{P8}
\]
The vertex and the prices may change on restriction. One may also cover some restrictions by (P2) or T46 Theorem 2A.

**Proof.** At an onset put \(y=l/b,\ z=d/b,\ \tau=t/b\). The inequality \(c<1\) gives strict slack throughout the second inequality of (P6), since \(Fw<3(A^Tl-t)\). The first one holds at \(L=1\). By (P1), \(Ad>0\) in every row. Thus multiplying just \(z\) by \(1+\epsilon\) for sufficiently small \(\epsilon>0\) makes the first inequality strict above one, while preserving the second. Now \(z_i\tau_i=0\) everywhere, so the two tests at any label already exhaust its alternatives. This proves the theorem. In particular the upper error and the *unfilled weight* \(d\) are the mutually exclusive quantities. Requiring positivity of the filled weight alone loses this disjunction.

**PROVED · Extension by zero.** For any chosen prices on a core extend them by zero. An exterior site \(x\) needs just
\[
 u(I_x)+3v(O_x)\le1+v(F_x),\qquad
                u(I_x)\le v(F_x)\quad(x\in D_0).
\]
This is (P7) at \(x\). The exterior graph may have arbitrary legal internal arcs. This gives a certificate on every strong restriction containing the core when the prices there pass these two incidence tests. For hereditary use, restrictions missing a core label need their own certificates. In particular an arbitrary family of cores suffices if every strong restriction contains one with these tests in both branches of (P8).

**PROVED · Exact separation of the tests.** On \(\mathcal R\) the all-permission optimum of (P6) is \(82/81\). The matching primal uses the displayed unperturbed ramp \(y,\tau\) and \(162z=(85,61,49,141,0,0,0,0)\). It pays for coordinate 1 with both \(z_1\) and \(\tau_1\). Forbidding just \(z_1\) drops the optimum to \(187/208\), and forbidding just \(\tau_1\) drops it to \(43/59\). Thus both are indispensable for *every* strict solution, including any with entirely positive \(y\). On \(\mathcal H\) even all permissions give \(1233/1693<1\). The lab verifies primal and dual equalities and applies the same alternative to every strong induced restriction of the two witnesses. It follows that \(\Phi_1\ge0\) on both, throughout their thinning boxes and under complete substitution. This conclusion uses full input coverage on those graphs. The search for the separating graph is not an exhaustion of the graph class.

**OPEN.** The argument leaves general acyclic outgoing neighborhoods, arbitrary full-sink graphs and general four-clique-free graphs at three open. The all-cutoff undirected-girth result does not assume any regularity. It leaves triangle-free underlying graphs with undirected squares open at four.

## 3. PROVED / KILLED · Relay with two generations of the selector

### 3.1. PROVED · A rate above nine tenths on triangle-free fibers

At three let \(A\) be the actual positive off-diagonal support of \(0\le L\le I/3+A\), \(Lp=\mathbf1/3,\ p>0,\ P=\sum p_i,\ x=p\mathbf1_X\) with componentwise restriction. Put \(b_i=3P-1-3(L^Tp)_i-3(Lx)_i\), so \(3C(X)=x^Tb\). The local selector \(\sigma\) assigns to each \(i\in X\) with nonempty \(T_i=O_i\cap X\) a sink of \(T_i\). Other rows in \(X\) are terminal.

**Theorem 3A.** If each selector fiber induces an underlying triangle-free graph, then \(C(X)\ge0\) whenever all rates from \(X\) to its exterior are at most \(\lambda=54/59\). This includes every local-sink cut on every \(K_4\)-free support. There is no proper CH hypothesis. The condition on the selected fibers allows arbitrary cliques elsewhere.

**Proof.** Suppose \(C(X)<0\). Use T46 (R10), T38 (3)–(4). In particular \(p(X)<1\). For \(j=\sigma i\), set \(z_i=\sum_{s\notin X}L_{is}p_s,\ M_i=p((O_i\cup F_i)\setminus X)\), and
\(U_i=p((F_i\cap X)\setminus O_j)+((I/3+A-L)x)_i\). Then
\[
 b_i\ge p_i-p_j+3(U_i+M_i-z_j),\qquad z_i,z_j\le\lambda M_i.
\]
Write \(a=3(1-\lambda)/\lambda=5/18,\ \tau_i=p_i/2+a z_i\). A terminal has \(b_i\ge(3+2p_i)/5\ge\tau_i\), since \(z_i\le1/3\).

Start \(H_i^0=0\) on \(X\), and iterate
\[
 d_i^r=(H_i^r-b_i)_+,\qquad
 p_jH_j^{r+1}=\sum_{\sigma i=j}p_i d_i^r.                         \tag{R20}
\]
Some \(H_j^{r+1}>\tau_j\) must occur. Otherwise all terminals have zero deficit and the total \(p\)-weighted \(H\) increases by at least \(-3C(X)>0\) each step. Take the first crossing. Before it, \(d_i^r\le p_{\sigma i}\) on nonterminals since \(3(M_i-z_j)\ge a z_i\). Thus \(H_i^r\le v_i\), where \(v_i\) is the total mass of **all** children of \(i\).

Take \(S=\{i:\sigma i=j,\ d_i^r>0\}\), normalize all linear quantities by \(p(S)>0\), and put \(z=z_j,\ c_i=M_i-z/\lambda,\ m_i=p(O_i\cap S),\ f_i=p(F_i\cap S)\). Each \(i\in S\) satisfies
\[
 U_i\ge f_i+\sum_{k\in S:k\to i}v_k .                           \tag{R21}
\]
Indeed a child \(r'\) of \(k\) cannot hit \(i\) by selection at \(r'\), cannot receive from \(i\) by triangle exclusion, and cannot receive from \(j\) by \(r'\to k\to j\). Such children are disjoint from \(S\) and from one another across distinct \(k\).

If \(m_i>0\), for each \(k\in O_i\cap S\), T44 (R5) has zero common internal term by triangle-freeness. Since \(p_k\le m_i\) and \(z_k\le z+\lambda c_i\), it gives
\[
 (2m_i+p_i)/3\le U_i+z+\lambda c_i-z_i .                       \tag{R22}
\]
The first crossing and counting each sibling pair once give
\[
 D:=\sum_S p_i\big(m_i+f_i/2-p_i/2+H_i^r-3U_i-3c_i-a z\big)
 > (1-p_j)^2/2+a z p_j\ge B(z),
 \quad B(z)=\tfrac12-\tfrac12(1-az)_+^2.                        \tag{R23}
\]
The lower bound on the right minimizes over all normalized head masses.

First use \(H_i^r\le\tau_i\). The bracket is nonpositive at \(m_i=0\) since \(z_i\le z+\lambda c_i\), and by (R22) otherwise it is at most
\((3/2-a)z-p_i/2-f_i\). For the subset of positive brackets, of mass \(u\), the sum of squared masses plus ordered gap mass is at least \(u^2/2\) by weighted Mantel. Indeed sum the degree bound at the ends of each edge against edge products and use Cauchy. Thus
\[
 D\le (3/2-a)zu-u^2/4\le (3/2-a)^2 z^2.
\]
This rules out \(0\le z\le z_0=a/((3/2-a)^2+a^2/2)=60/331\).

Next spend twice the second term in (R21) to subtract \(2m_i v_i\) from each \(p_i H_i^r\) in the sum. The remainder of \(3U_i\) still pays \(2f_i+U_i\). Put \(H=\{i\in S:2m_i\ge p_i\},\ w=p(H),\ t=1-w\). Outside \(H\) the new contribution divided by \(p_i\) is at most
\[
 m_i-p_i/2+(1-2m_i/p_i)\tau_i-3c_i-a z-5f_i/2\le-5f_i/2.
\]
On \(H\) the demand after subtraction is nonpositive. Write \(I=\sum_H p_i m_i,\ D_H=\sum_H p_i^2\), and \(F_H,F_L\) for \(\sum p_i f_i\) over \(H,S\setminus H\) respectively. Dropping \(U_i-f_i+3c_i\) or using (R22) on it gives both
\[
 \begin{aligned}
 D&\le I-D_H/2-a zw-5(F_H+F_L)/2,\\
 D&\le I/3-5D_H/6+(1-a)zw-3F_H/2-5F_L/2 .                    \tag{R24}
 \end{aligned}
\]
Let \(Q\) be internal arc mass in \(H\), \(R\) the unordered mass of crossing gaps. Then \(I\le Q+wt-R,\ D_H=w^2-2Q-F_H+R,\ F_H,F_L\ge R\). Moreover \(Q\le w^2/4\) and \(wR\ge tQ\), since the neighbors in \(H\) of any outside sibling are independent, so the missed sites cover every edge in \(H\). Substitution bounds the first line by
\(wt-w^2/2-a zw+2Q-6R\)
and the second by
\(wt/3-5w^2/6+(1-a)zw+2Q-13R/3\).
For \(w\ge2/3\) the first is nonpositive, using \(Q\le w^2/4\) when \(2w>6t\). For \(w<2/3\) both correction terms are nonpositive. Hence
\[
 D\le \min\big\{(1-az)_+^2/6,\ (3/14)(1/3+(1-a)z)^2\big\}       \tag{R25}
\]
by maximizing the remaining quadratics separately. The first bound suffices for \(az\ge1/4\). On \([z_0,1/(4a)]\) the second minus \(B(z)\) is convex with endpoint values \(-40037/13804686,-97/8400\). This contradicts (R23).

**PROVED · Wider applicability.** It suffices to have triangle-free fibers after restricting to rows that can be active at the first crossing, namely \(b_i<\tau_i\). The argument never uses a triangle restriction on the children counted in (R21). **OPEN** for arbitrary fibers above the general T46 rates and for rate one even in this theorem.

### 3.2. KILLED · A purely local allowance at rate one

Consider the relaxation paying each fiber with a nonnegative head allowance \(\tau(p,z)\), using only (R10) with zero extra defects, the sibling comparisons T44 (R5), and the exterior rate bounds. Put \(F_z(p)=p\tau(p,z)\). Even **arbitrary** allowances fail in this relaxation. A singleton child of mass \(x\) and head of mass \(y\), with \(z_i=z_j=M_i=z\), no gaps charged and \(b_i=x-y\), requires \(F_z(x)-F_z(y)\le x(x-y)\). Applying the reverse test and subdividing the interval gives \(F_z(x)=x^2/2+C_z\), \(C_z\ge0\). For two children of mass one each, the first pointing to the second, take head mass two, \(M_i=z_j=1\), exterior rates zero then one, no charged gaps and both \(b_i=-1\). The sibling comparison binds and the shared exterior rate excess is one. The total demanded minus the head allowance is \(1+C_0>0\). Even the singleton comparisons at masses one and two with a midpoint already suffice by bounding \(F_1(2)-F_1(1)\) and using nonnegativity at exterior rate zero. These are exact witnesses against a row relaxation, not negative graph cuts. They show why retaining the incoming demand and grandchild charge in (R20)–(R21) changes the test. They do not rule out the additional head and crossing tests (R17)–(R18).

**KILLED · Quantitative obstruction to the same relaxation.** In fact this scheme cannot work for any \(\lambda>510/547\). A fiber test here means
\(\sum_i p_i(\tau_i-b_i)_+\le F_{z_j}(p_j)\)
for every numerical fiber allowed by the listed row inequalities. Again write \(a=3(1-\lambda)/\lambda\). At zero exterior demand the singleton argument forces \(F_0(1)\ge1/2\). At exterior demand one, choose both singleton rates at the ceiling on the same exterior mass \(1/\lambda\). The singleton with child mass \(y=7/5\) and head mass one gives
\[
                 F_1(y)-F_1(1)\le y(y-1+a).
\]
Now take the two unit children above with head mass \(y\), exterior mass \(1/\lambda\), and rates \(0,\lambda\) on the children and \(\lambda\) on the head. Their exterior demands remain zero and one, the sibling bound still binds, and \(b_i=1-y+a\). Even dropping positive parts, the uncovered amount is at least
\[
             2(y-1-a)+1/2-y(y-1+a)=37/50-17a/5>0 .
\]
For a finite certificate at any such rate, lower bound \(F_0(1)\) by \((1-1/r)/2\) using the singleton chain from \(1/r\) to one in steps of \(1/r\), with \(r\) sufficiently large. This bounds the reach of the relaxation only. In particular its singleton and two-child tests need not coexist as actual cuts of a common graph.

### 3.3. PROVED / KILLED · A hierarchy and a second obstruction

**PROVED · Expanded packing.** Fix a row \(i\). For any \(0\le\theta\le1\), a probability \(\mu\) satisfying
\[
 (1+\theta) B^T\mu\le3(\mathbf1_{F_i}+\theta\mathbf1_{O_i})
 \tag{R26}
\]
gives \(b_i\ge(1+\theta)p_i\) on every cut containing \(i\). Indeed T44 (R1) gives both \(b_i\ge p_i-1+3p(F_i)\) and \(b_i\ge2p_i-2+3p(F_i\cup O_i)\). Mix with weights \(1-\theta,\theta\), and pair (R26) with \(p\) using \(Bp\ge1\). One may price any row in the gap whose exits avoid \(I_i\cup\{i\}\), in addition to ordinary exits. At zero this includes confinement. At one this includes ordinary local packing and any packing on a set of safe gap rows. If all sinkless rows pass, T40 (2) pays the remaining marked fibers. This argument has no clique hypothesis.

**KILLED · Confinement plus the two earlier tests can all fail at one row.** Here is an unbounded family. Take \(h\ge9,\ n=15h\), and old labels \(u\) modulo \(n\), in components indexed by \(u\bmod h\). Give them neighborhoods
\(P_u=u+h\{1,2,4,8\}\).
There is a new cycle \(c_u\to c_{u+1}\), a row \(i\) exiting to all cycle sites, and extra arcs \(u\to c_u,\ y\to i\) for \(y=14h\) (only the latter arc is specific to \(y\)). For each \(u\) add to \(O_{c_u}\) one whole old neighborhood in every component except the two neighboring components \(u\pm1\bmod h\).

In the home component choose \(P_a\) with \(a\in P_u\) and \(y\notin P_a\). This is possible since each two-step target has at most two ordered representations. In any other used component \(b\in\{0,\ldots,h-1\}\), choose \(P_a\) containing the designated site \(b\), avoiding \(y\). There are four options before excluding \(y\), at most one forbidden by it, since distinct old neighborhoods in a component meet in at most one site by uniqueness of ordered nonzero step differences. Require distinct choices at consecutive cycle sites whenever both use the component. These shared components are always nonhome. Greedy choice in cyclic index order, avoiding the first choice also at the last site, works.

Each old component is legal by binary digit sum and each \(P_u\) induces a directed square by doubling. In \(O_u\), \(c_u\) hits exactly one square site, the doubled step for the home choice, and the possible extra \(i\) hits just \(c_y\). In \(O_{c_u}\) there are disjoint squares and one new successor hitting at most one site of each, at least one in total since shared components contain their designated sites. No square site there hits that successor since the neighboring component was omitted. Thus all neighborhoods are sinkless and underlying triangle-free, excluding four-cliques once legality is checked. A triangle with two old vertices would use \(u\to c_u\to v\to u\), impossible by the home choice and old legality. A triangle with two cycle vertices is impossible by the omitted component. Those through \(i\) are excluded by avoiding \(y\). There is no opposite pair, since the home choice excludes \(u\). The graph is strong by the old cycles of step \(h\), the new cycle and the return through \(y\).

Each old component is prime by the common predecessor and successor bounds of T46 §3.3. The new cycle is prime by its unique exits and strong connectivity. A module meeting either kind of piece twice contains that piece. A whole old component forces the associated cycle sites by their distinct incoming old labels, hence the whole cycle. The whole cycle forces every old vertex by nonuniform incidence and then \(i\). With at most one vertex from each piece, an old vertex and any other member have distinguishing old predecessors in its component, since it has four and the other at most one. The remaining pair \(i,c_u\) is distinguished by a different cycle site. This proves primeness.

At \(i\) no gap is confined since every old row sends to its own cycle site. No common target exists. Uniform price on the \(h\) designated sites forces local packing cost at least \(3(h-3)/h>3/2\) by averaging the column loads. The only terminal component of \(O_i\) is the new cycle, and consecutive members have no common terminal choice by construction. Thus T44 (R3) cannot pay this target by its downstream group rule. Nevertheless (R26) at one works with uniform mass on the whole old component of index one. Each old column there has score \(13/15\), each associated cycle column \(3/15\), all others zero. Other rows use ordinary packing on \(P_u\) or the home square, with internal score one, other old columns at most \(6/4\) and new columns at most \(3/4\). Thus every cut passes. **OPEN** for coverage of arbitrary actual marks. The obstruction concerns the availability of certificates before the weights are given. In fact the expanded packing prevents the indicated row from being marked. The lab verifies the 271-site member by exact incidences and pair closures. Its size is \(2n+1\), and the proof works for every \(h\ge9\).

## 4. PROVED · Dense erasures, arbitrary slack and rigidity

### 4.1. PROVED · A predecessor estimate with no slack hypothesis

Use T46 §4 notation. In Branch 2, \(n=n_V<n_{\rm CH}\), every legal graph of smaller order has clipped validity, and weighted CH holds on all induced sets in both directions. As in §1.1 these are uniform implications for increasing orders. Write \(S_0=\min_{x\in\mathbb R^n}(\|\mathbf1-Ax\|^2+F[x]/m-1)\) for the ordinary signed minimum. Assume constant outdegree \(d\to\infty\) at fixed \(q\), write \(N=n-1,\ m=q(q-2),\ k=q-1\), and work along converging subsequences. At threshold one take the positive clipped minimizer \(x=t\) (the weight in \(\mathcal V\) is \(x/q\)), slack \(s=(Ax-\mathbf1)_+\) and probability \(p=y/\sum y_i\), where \(y=(\mathbf1-Ax)_+\). Alternatively on \(S_0<0\) take the positive ordinary minimizer \(x=t_0\), put \(s=0\) in these formulas and use the replacement probability of T46 (D1). Put \(b=\sum x_i-1,\ P_i=p(I_i),\ Z=x+mp\). T42 (9) and T46 (D1) give, with uniform errors,
\[
\begin{aligned}
 x(F_i)&=mP_i+o(1),& x(O_i)&=1-p_i+s_i+o(1),\\
 x_i+Z(I_i)&=b+p_i-s_i+o(1),& Z_i&\le b+o(1),\\
 k^2-b^2&=k^2\|p\|^2-\|x-p\|^2-2x^Ts+o(1),&
 (N/d-1)b&=k^2+\sum s_i/d+o(1).
\end{aligned}                                                     \tag{D9}
\]
To obtain the individual cap average the third equality over the exits of \(i\), each of which receives \(Z_i\), and use that their average price is at most \(1/d\). Here \(p_i s_i=0\), and \(b\) is bounded. For clipped data T35 (17) gives \(b\ge q-2-o(1)\). A positive lower limit for ordinary \(b\) follows from T44's linear order bound and the last identity. Below the same letters denote limits in scalar inequalities.

**Theorem 4A.** With either choice in (D9),
\[
 \boxed{ b>67/40\ (q=3),\qquad b>18/7\ (q=4) }                    \tag{D10}
\]
for every subsequential limit. Thus if either the actual slack sum is \(o(d)\) or \(S_0<0\), then \(\limsup N/d<227/67\) at three and \(<9/2\) at four. The mass bounds themselves apply also to clipped minima with linear slack.

**Proof at three.** Suppose \(b\le B=67/40\). Write \(a\ge v\ge c\) for the top three limiting prices. For any priced row \(i\), a sink \(j\) among its exits gives \(3P_i\ge1-p_j-o(1)\). Otherwise the CH packing on \(O_i\) from T46 §4.2 gives
\[
             8P_i\ge1+2p_i+p(F_i)-o(1).
\]
Indeed average \(1-p_j\le3P_i+x(O_j\cap O_i)+o(1)\) by \(B[O_i]^T\eta\le\mathbf1\), with \(B[O_i]\) here denoting the induced CH matrix. Each \(\eta_j\le1/3\), so \(9P_i\ge2+p_i-p(O_i)-o(1)\).

Let \(u\) be the minimum \(P_i\) on priced rows. It is bounded away from zero by these inequalities and \(a\le B/3\). On the priced predecessors of \(i\) reverse CH gives some \(j\) with internal incoming price at most \(P_i/3\). All other predecessors of \(j\) lie in \(F_i\), by girth. Hence \(p(F_i)\ge u-P_i/3\). Substitution at a minimizing row, using \((1-B/3)/3>3/22\) for the sink case, gives \(u\ge f-o(1)\) with \(f=3/22\). Reinsert this bound at every priced row to obtain
\[
 P_i\ge \min\{l,f+6p_i/25\}-o(1),\qquad l=(1-a)/3 .             \tag{D11}
\]
Use \(l_v=(1-v)/3\) in place of \(l\) for the top row. Also
\(p_i^2+x_i^2\le2x_i(1-P_i)+o(1)\).
Indeed erase \(i\), lowering threshold by \(x_i\). Every surviving residual decreases weakly, the lost gap term is \(2x_i x(F_i)/3\), and the original clipped excess is negative in either case. If \(x_i>1\) on the ordinary face, use \(x_i\le1+o(1)\) by an incoming arc, and the displayed inequality follows from nonnegativity of the remaining gap cost plus the original clipped bound (the squared threshold term is \(o(1)\)). For the leaders let \(u_a,u_v\) be the resulting lower bounds on \(x_i\) from two iterations of \(z\gets(p_i^2+z^2)/(2(1-P_i^{\rm low}))\) starting at zero, using (D11).

Put \(T=1-a-v\), and let \(S\) be the limiting squared price sum after the first two. A source on three vertices and a source or chordless directed square on four give as in T46 (D5)
\[
 R=\min\{f,(\min(l_v,f+6a/25)-v)_+\},\quad
 c\le\min(v,\max(T-l,25(T-f)/31),T-R),\quad
 S\le c^2+\min(c,T-c-R)(T-c).                                \tag{D12}
\]
Indeed there must be at least four priced vertices since a smaller set has a source. In a square the top price receives at most \(v\) internally. Thus the mass after four is at least \(R\).

When \(3(a+v)+u_a+u_v>B+c\), the two leaders have disjoint exits by the third identity of (D9) at a common exit. Consider three alternatives, giving sets of priced tail rows receiving from neither leader and having limiting mass at least \(C\).
* For an arc from the first to the second, take the priced predecessors of the first, \(C=l_v\), since the second is a sink among its exits. For the opposite direction use the second's predecessors, \(C=l\).
* For a gap take common priced predecessors, \(C=\max(0,(5-11T)/8,(1-2T)/3)\). Each leader's gap set contains all exits of the other, giving the last bound by adding and subtracting \(T\). For the middle bound one need only consider \(T<5/11\). Each leader has \(8P_i\ge2+p_i-T-o(1)\) by the sinkless packing, or by the sink estimate \(P_i\ge(1-T)/2-o(1)\) since \(p(O_i)\le T-P_i+o(1)\) and \(2-3T\ge B/3\). Add and subtract \(T\) again.

For these sets T46 (D6) now gives
\[
 T\ge f+2C/3,\qquad
 S\le C(2(T-f)-C)/(1+2\eta)+(T-C)^2,\quad
 \eta=\min(6/25,(l-f)/c),                                     \tag{D13}
\]
using \(6/25\) at \(c=0\). Reverse CH gives the first inequality. For actual limiting mass \(P\ge C\), weight (D11) by each member's price and count each internal pair at most once. This bounds their squared sum by \(P(2(T-f)-P)/(1+2\eta)\). Add \((T-P)^2\), then decrease \(P\) to \(C\) since the result decreases with \(P\).

**PROVED · Layer estimate for arbitrary slack.** Write \(D_{\rm tail}=\sum_{r\ {\rm after\ two}}((x_r-p_r)^2+2x_rs_r)\). Suppose a row \(i\) has neither leader in \(I_i\), and write \(R_i=b+(x_i-p_i)/2-3 Z(F_i)/2\). Then
\[
                   D_{\rm tail}\ge (2/5)(R_i)_+^2-o(1).          \tag{D14}
\]
Indeed restrict \(I_i\) to \(s_r\le t\), for any \(t\ge0\), and put \(z(t)=\sum_{r\in I_i:s_r>t}x_r\). The removed \(Z\)-mass is exactly \(z(t)\). The remaining set is nonempty since every row has a priced predecessor for the clipped minimizer by T35, and ordinary slacks are set to zero. Reverse CH with weights \(Z\) supplies \(r\) in the remaining set with
\[
 b+p_r-s_r-x_r\le Z(F_i)+z(t)+(Z(I_i)-z(t)-Z_r)/3+o(1).
\]
Thus \(M+3t/2+z(t)\ge R_i-o(1)\) for \(M=\max_{r\in I_i}(x_r-3p_r)_+\). Integrating the positive triangular lower bound gives \(D_{\rm tail}\ge M^2+2(R_i-M)_+^2/3-o(1)\), proving (D14).

In the adjacent cases take the tail of the leader arc for \(i\). Here \(Z(F_i)=3(1-p_i-p(O_i))+o(1)\le3T+o(1)\). Thus one may deduct a penalty \((2/5)(b-\theta)_+^2\) where \(\theta=9T/2+(a-u_a)/2\) or \(9T/2+(v-u_v)/2\) according to direction. In the gap case with \(C>0\), take any common predecessor for \(i\). Here \(Z(F_i)\le3(T-p_i)+o(1)\), giving \(\theta=9T/2\). There is a second penalty there. On the common priced predecessors apply reverse CH with \(Z\). Their incoming rows avoid both leaders and both disjoint exit sets. That available region contains the set itself and has \(Z\)-mass at most \(b-u_a-u_v+2T+o(1)\), since the two exit masses total \(1+T+o(1)\). Thus some member \(r\) satisfies
\[
 b+p_r-x_r\le b-u_a-u_v+2T-2C-Z_r/3+o(1).
\]
Consequently \(D_{\rm tail}\ge (3(u_a+u_v-2T+2C)/2)_+^2-o(1)\). Take the larger penalty in this case.

**PROVED · Exact continuum check at three.** By (D9),
\[
 4-B^2\le g(a)+g(v)+4S-\text{penalty at }B,\qquad
 g(u)=4u^2-(4u-B)_+^2 .
\]
Here each leader's square loss uses \(Z_i\le b+o(1)\). Increasing \(b\) to \(B\) is safe since \(b^2-(2/5)(b-\theta)_+^2\) increases for \(\theta\ge0\), and the other penalty is independent of \(b\). Use zero penalty absent the disjointness test. The lab excludes this inequality on all boxes of \([0,B/3]\times[0,1/2]\), trimming to \(v\le a,\ a+v\le1\). It uses upper endpoints for the increasing \(g\), upper \(T\), lower \(R,l,l_v,C,\eta,u_a,u_v\) and upper \(c\). Maximize (D12) at that upper \(c\) or its minimum with \((T-R)/2\), by linearity then convexity. Use (D13) only when the disjointness test holds throughout and separately bound all feasible directions, with lower penalties. All substitutions are monotone in the stated directions by the displayed formulas, including (D13) after feasibility. Bisect the longest side if undecided. The 979 boxes including internal nodes have depth at most 17, with terminal excess at most \(-98047/15003648000\).

### 4.1a. PROVED · Four

Now suppose \(b\le B=18/7\) at \(q=4\). A priced row has \(P_i\ge 2/31-o(1)\), by T42 (10) for a sinkless exit set, or \(P_i\ge(1-B/8)/8-o(1)\) with a sink. The same packing proof works for ordinary prices by (D9). Every four vertices have a source, so with \(a,v,c\) the top three limiting prices again and \(T=1-a-v-c\), the fourth price is at most \(z=\min(c,T-2/31)\). If \(8(v+c)>B+a\), the top three have pairwise disjoint exits. Take a source \(i\) on the three. Both other exit sets lie in \(F_i\), since neither hits \(i\) and neither shares an exit with it. Hence \(8T\ge8P_i\ge1+T+c\) in the limit. By (D9) we need
\[
 9-B^2\le g(a)+g(v)+g(c)+9Tz,\qquad g(u)=9u^2-(9u-B)_+^2 .
\]
On \([0,B/8]^3\) trim by order and total mass, then use upper prices for \(g\), upper \(T,z\), and the disjointness restriction when guaranteed across the box. The exact longest-side bisection in the lab terminates after 197 boxes of depth at most 14 with excess at most \(-9/50176\). This concludes (D10).

### 4.2. PROVED · A uniform bound even for linear slack off the ordinary negative face

**Theorem 4B.** With the actual clipped minimum and no slack or ordinary-face assumption, write \(D\) for maximum outdegree, \(W=\sum x_i=1+b,\ L=\sum_i(W-x(O_i))\). Then at all cutoffs
\[
 n<6D+5+\frac{37}{12}L/b.              \tag{D15}
\]
Indeed \(L=nb+\sum y_i-\sum s_i\) and \(L=\sum x_i+\sum_j d_j^+(x_j+my_j)\) by T42 (9). For outregular sequences \(L/d=b+k^2+o(1)\). Thus (D10) gives \(\limsup N/d<17\) at three and \(<20\) at four. At every other fixed cutoff use \(b\ge q-2-o(1)\) from T35 (17). The proof uses the global smaller-order hypothesis, even on graphs obtained by changing incidences.

**Proof.** Put \(a=12b/37,\ H=\{i:W-x(O_i)\le a\}\), and \(P=\{i:s_i<a/4\}\). A row in \(P\) misses at least \(b-a/4>2a\). Thus \(P\cap H=\varnothing\) and
\[
              n-|H|+|P|\le L/a .
\]
Suppose (D15) fails, so \(|H|\ge6D+|P|+5\). Let \(\lambda\) be the \((6D+3)\)-rd largest weight there. Select a piece of size \(\min(x_i,\lambda)\) from every row of \(H\), retaining its residue if positive. Their total selected mass \(M\) satisfies \((6D+3)\lambda\le M\). Any row originally points to at most \(D\) pieces. Each member of \(H\) therefore misses at least \(M-D\lambda\), giving \(M\le6a/5\) and \(D\lambda\le a/5\). A split duplicates all external incidences and adds the arc from selected piece to residue. All split rows keep residual cost zero and no new gap or short cycle appears.

Call residues and all unselected rows exterior. Remove arcs between selected pieces. The original ordered internal gap cost before division by \(m\) was at least \(M^2-(2D+1)\lambda M\) by the outdegree bound and the diagonal. For each selected piece let its miss be the exterior weight to which it does not point. Each miss is at most \(a\), and their weighted average is at most
\(a-M+D\lambda\),
since the original missed weight included at least \(M-D\lambda\) inside the pieces. The exterior exit mass must remain at least one, so the allowed miss is \(b-M\). Currently each miss is at most \(a<b-M\).

Apply T44 (4.3a) to incomparable external predecessor sets on equal amounts of two pieces, splitting off the smaller amount from the larger as needed. The two records become predecessor intersection with successor union, and predecessor union with successor intersection. Freeze records with miss greater than \((b-M)/2\) from the start and after each operation. Each output has miss at most \(b-M\) by the union bound. Every exterior two-step traversal through a piece was possible through one old piece, so girth is preserved. The total incidences in each direction against each exterior label are fixed. To avoid a termination assumption on real masses, maximize the mass-weighted squared predecessor cardinality over the closure of reachable distributions on the finite set of records. At a maximum two positive unfrozen incomparable records cannot remain, since the operation increases the objective by twice the exchanged mass times the product of the two difference sizes. The same operation on sufficiently close approximants proves this also on the closure. Legality of the positive support persists there since a finite forbidden witness would persist on approximants.

The frozen mass fraction is at most
\[
 \frac{2(a-M+D\lambda)}{b-M}\le2a/b=24/37 .
\]
Unfrozen records with nonempty predecessors have total mass at most \(D\lambda\), since one exterior row hits all of them by nesting and originally hit at most \(D\) selected pieces. Discard empty-predecessor unfrozen records, which affects no exterior residual and saves their gap costs. The retained mass is at most \((24/37+1/6)M=(181/222)M\). Preserve this mass, total exterior gap cost and every incoming incidence amount from rows in \(P\), by moving along linear dependencies to zero coordinates until at most \(|P|+2\) records remain. Each exterior row outside \(P\) can lose at most its original \(D\lambda\le a/5\) of selected exits, less than its slack. Residues of a split row start with the original slack. No more than \(6D+2\) residues were left, so the order strictly decreases. The new internal gap cost is at most \((181/222)^2 M^2\). This is strictly below \((1-(2D+1)/(6D+3))M^2=2M^2/3\). Thus the new order has negative clipped excess, a contradiction.

**PROVED · Sample checks.** On 24 seeded integer record systems the lab checks 2,443 variable-size exchanges, the path and mass invariants, the frozen-mass accounting and exact rational column elimination. These are transport controls only. The analytic proof handles real piece sizes via compactness.

**OPEN.** This argument limits the order even when the slack sum is linear. It does not prove sublinear slack, or rule out the residual interval between the dense and unconditional bounds.

### 4.3. PROVED · A mass threshold on every induced cycle at four

Under the hypotheses of T46 Theorem 4C, take a sinkless maximum side \(R=O_c\) with \(Z=O(R)\setminus R\), \(p(Z)=D-e\le D=(1-M)/4\), \(M=p_c\ge1/9\). The nonsingleton graph is prime, saturated, balanced and underlying \(K_4\)-free. The classification at \(M=1/5\) in T42 leaves only the interval pentagon, so write \(0<\delta=D-M\le M\).

**Theorem 4C.** For every induced directed cycle \(H\subseteq R\), of length \(l\ge5\),
\[
 \boxed{\quad B_H=\sum_{i\in H}p(O_i\cap(R\setminus H))>\delta/4 .\quad} \tag{D16}
\]
In particular, every terminal component \(K\) in \(R\) and every shortest cycle in it satisfy
\(p(K\setminus H)>\delta/(4\lfloor l/2\rfloor)\).
Indeed external successors within \(R\) must stay in \(K\), and each receives from at most half the cycle by four-clique exclusion with \(c\). Thus the T46 classification also applies if each possible nonexpanding sinkless side has some induced cycle failing (D16), including in a nonsimple terminal component.

**Proof.** Suppose \(B_H\le\delta/4\). Write \(p(H)=M+h,\ A_0=p(R\setminus H)=\delta-h\), with \(h\) allowed negative. For \(z\in Z\) count the sites of \(H\) missing \(z\) by \(m_z\). Since every cycle site has just one successor on the cycle, the missed mass is
\[
 s=\sum_Z m_zp_z=(5(M+h)-lM)/4-le+B_H\le5h/4-5e+B_H .
\]
Put \(C=\{m_z=0\}\), \(U=\{m_z\ge3\}\), with masses \(j,u\). Then \(u\le s/3\) and \(j\ge D-5h/4-B_H\ge A_0+(3\delta-h)/4>0\). A site of \(Z\) hitting \(H\) must miss the hit and its next two successors. Also \(O_z\cap Z\subseteq U\) for \(z\in C\), since any site with fewer than three misses has two consecutive common predecessors with \(z\), forbidding adjacency.

Choose **before the predecessor estimate** a \(z\in C\) with \(t=p(O_z\cap R)\le A_0^2/(4j)\le A_0/4\). To see existence, any \(x\in R\) hit by \(C\) lies off the cycle and cannot hit \(H\) by triangle exclusion. Its exits in \(Z\) miss \(I_x\cap C\), and \(p(O_x)\ge D\), so \(p(I_x\cap C)\le p(O_x\cap(R\setminus H))\). Sum with weights \(p_x\). The induced graph on \(R\setminus H\) is underlying triangle-free, so its weighted arc mass is at most \(A_0^2/4\) by the weighted degree argument of T46 §4.3.

Set \(R'=I_c,\ W=V\setminus(\{c\}\cup R\cup R'\cup Z)\), and \(v=p(O_z\cap Z)\). Girth gives disjoint parts of masses \(M,D,D,D-e,D+e\), and forbids \(Z\to R'\). Thus
\[
 w=p(W\setminus O_z)\le e+t+v\le e+A_0/4+s/3
             \le\delta/3+h/6\le\delta/2<D/2 .
\]
Each \(y\in R'\) hitting \(H\) has all its predecessors in \(R'\cup(W\setminus O_z)\), since the other sites would create a short cycle. Each such row needs at least \(D-w>D/2\) incoming mass inside \(R'\). They form an independent set there by triangle-freeness of the underlying \(R'\), hence have total mass at most \(w\).

Average the incoming mass to \(H\) from off the cycle. Every row of \(R\setminus H\) or \(R'\) can hit at most half the cycle, and no exit of \(z\) can hit it. By balance the average gives
\[
 D-h/4\le(1-5(M+h)/l)/4
 \le M+(A_0-t)/2+w/2+w+u-v
 \le M+A_0/2+t+5h/8+B_H/2 .
\]
Hence \(t\ge\delta/2-3h/8-B_H/2\). Subtract \(A_0/4\) to get at least \((2\delta-h-4B_H)/8\), positive unless \(h=\delta,\ B_H=\delta/4\). At \(h=\delta\) the rest of \(R\) is empty and \(B_H=0\). This contradiction proves the claim.

### 4.4. PROVED · A two-law class at three

Take a saturated prime underlying \(K_4\)-free graph with positive probabilities \(Bp=B^T\lambda=\mathbf1\). Put \(\epsilon=\|p-\lambda\|_1/2,\ M=\max p_i,\ g=B^Tp-\mathbf1,\ g'=B\lambda-\mathbf1\). In any marked sinkless row \(i\) (meaning \(d_i=p_i+g_i>p_i/2\) and no sink in \(R=O_i\)), every induced directed cycle \(H\subseteq R\) must satisfy
\[
              \max\{5M+18\epsilon,p(H)\}+3p(H)+3B_H\ge1,                  \tag{D17}
\]
with \(B_H\) defined as in (D16). The same test holds with transposed graph and exchanged laws.

**Proof.** Suppose the left side is smaller. In \(Z=F_i\) count misses as above, now with \(U=\{m_z\ge2\}\). As \(p(Z)=(1-d_i)/3\), the total is \(s=(4p(H)-ld_i)/3+B_H\) where \(l=|H|\ge4\). Some \(z\) is missed by none, because \(p(Z)-s=(1+(l-1)d_i-4p(H)-3B_H)/3>0\). The maximum in (D17) ensures both \(4p(H)+3B_H<1\) and the reverse price inequality needed below.

For such a \(z\), T46 (D7) holds unchanged. Its averaging only uses that the cycle is induced, since all sites of \(R\setminus H\) were already counted as possible incoming tails. Thus
\[
 0\ge 1-\lambda_z-4\lambda_i+g'_z-g'_i+
                   (3-8/l)\lambda(H)-6\lambda(U).
\]
Since \(g'=B(\lambda-p)\), each coordinate has absolute value at most \(3\epsilon\). The five vertex terms lose at most \(5M+5\epsilon\), the cycle contributes at least \(p(H)-\epsilon\), and \(\lambda(U)\le s/2+\epsilon\). The result is \(0\ge1-5M-18\epsilon-3p(H)-3B_H+ld_i\), impossible.

**PROVED · Consequence.** For example if \(M\le1/20,\ \epsilon\le1/120\), and every sinkless row has some induced cycle with \(p(H)\le1/6,\ B_H\le1/40\), then no marked sinkless row is possible. At full tight equality T40 (2) forces balance and the prime interval classification. These conditions therefore exclude all nonsingleton examples in this mass range, since the only four-clique-free nonsingleton prime interval at three is the seven-vertex one. The same applies in reverse. **OPEN.** General terminal components with large additional exits, and unrestricted balance, remain unresolved.

# Turn 28 · Dense spectral survivors, Hall losses and weighted deletion

**OPEN · Whole-plane CH.** I have no proof of CH for unrestricted degree at three or at general cutoff, and no counterexample to CH. The main refutations below concern proposed intermediate statements. All parametrized results allow unbounded order.

**KILLED.** Density, primeness and sinkless out-neighborhoods do not force failure of the projected spectral test. There are strong regular primes at \(n=3r+6\) passing it. A second family at \(n=3r+33\) passes that test **and** defeats the proposed exit matching bound even with all unused exits retained, even with separate optimal matchings for every arc. Both families are unsaturated. A different example refutes nonnegativity of a marked local-sink row even when every selector fails the fiber criterion.

**PROVED.** There are new degree and inverse inequalities, a zero-diagonal exclusion covering all tight vertex-transitive deletions and their heterogeneous substitutions, and direct repayment results for groups sharing a creditor. The unique cut responsible for all eighteen subdivisions of the previous six-type proof has an arbitrary-order algebraic proof. Even the unrestricted singleton and two-debtor assertions separately imply CH(3).

The [lab](dag_turn28_uhp_datg_lab.py) checks the finite claims. Numbered references prefixed by T26 refer to [Turn 26](dag_turn26_uhp_datg.md). No SNC premise is used.

## 1. Conventions and the first-failure tests

Use finite oriented graphs of directed girth \(>q\ge3\), with tail rows \(A\), order \(n\), arc count \(N\), minimum outdegree \(r\), \(h=q-2,\ m=qh\). Use \(J=\mathbf1\mathbf1^T,\ B=I+qA,\ K=B-J,\ F=J-I-A-A^T\), and \(O_i,I_i,F_i\) for out-, in- and gap sets. CH asks for \(n\ge qr+1\). Write
\[
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\qquad x,b\ge0 .
\]
A first failure here means \(V(x;1)<1\) somewhere and validity on **each one-vertex deletion** at all inputs. Homogeneity justifies the normalization. A full-graph failure alone does not imply this minimality.

Here are the parts of the test used below. Cap weights at \(1/q\) to attain a minimum. Reducing a larger weight to that cap keeps every affected residual zero and only decreases the gap term. At a first failure the minimizing \(x\) is positive by deletion. Write \(y=(\mathbf1-qAx)_+,\ s=(qAx-\mathbf1)_+\). Differentiation and pairing with \(x\) give
\[
 Fx=hA^Ty,\qquad Y=\sum y_i=V(x;1)=1-\delta<1.
\]
Put \(v=A^T\mathbf1,\ D=F+mA^TA,\ L=(q/h)D,\ L_0=L-q^2vv^T/(n-1)\).
For signed \(z\) and \(b\ge0\) translate to \(\rho x+z,\rho+b\) with \(\rho=\max_i(-z_i/x_i)_+\). If some weight vanishes, deletion gives nonnegative excess. On positive residual rows bound the translated square by the full square, and on other rows by \((b-q(Az)_i)^2\). The mixed weight term cancels by stationarity, giving
\[
 z^TLz-2bqv^Tz+(n-1)b^2\ \ge\ \delta(\rho^2+2\rho b).
\]
At \(b=0\) choose the sign to give \(\rho>0\), proving \(D\succ0\). Minimize the ordinary left side over \(b\), flipping both signs as needed. Thus \(L_0\) is PSD on each coordinate hyperplane and strictly positive on mixed-sign vectors. In particular, with \(\Pi=I-J/n,\ A_0=\Pi A|_{\mathbf1^\perp}\),
\[
 \|(mA_0-I)z\|^2>(q-1)^2\|z\|^2+
          \frac{m^2(v^Tz)^2}{n(n-1)},\qquad 0\ne z\perp\mathbf1.       \tag{1}
\]
Expand \(h^2L=(mA-I)^T(mA-I)-(q-1)^2I+mJ\) and subtract the mean. Dropping the last term in (1) gives the same strict singular bound for the adjoint. This is the projected test T26 (4a).

Write \(a=hD^{-1}v,\ R=I-mAD^{-1}A^T,\ r_0=R\mathbf1,\ S=\mathbf1^Tr_0-1\). Completing the square in \(x\) with score vector \(\mathbf1+s\) gives the unrestricted optimizer \(a+hD^{-1}A^Ts\) and value \((\mathbf1+s)^TR(\mathbf1+s)\). This represents clipping by minimizing over \(s\ge0\). Choose a minimizing pair with fewest positive slack coordinates \(J_0\). On these free coordinates and all weights the joint Hessian is positive definite. Indeed it is PSD by two-sided variation, and a flat direction could be followed to the first vanishing free coordinate, contradicting deletion or the support choice. The two Schur complements give
\[
 R[J_0,J_0]\succ0,\qquad F+m A_{\overline{J_0}}^TA_{\overline{J_0}}\succ0,
 \quad r_{0,J_0}+R[J_0,J_0]s_{J_0}=0,\quad S+r_0^Ts<0.               \tag{2}
\]
Here row restriction keeps every column. Thus for \(S\ge0\) some \(r_{0,i}<0,\ R_{ii}>0\) is necessary. A full feasible solution of T26 (6) already exhibits a strict failure. Passing (1) has a different meaning.

## 2. PROVED · Outregular inequalities without an indegree hypothesis

Assume \(A\mathbf1=d\mathbf1,\ d>0\). Write
\[
 c=v-d\mathbf1,\quad g=n-1-2d,\quad T=g+md^2,\quad
 \Delta=(n-1-qd)(n-1+hd),\qquad E=c^TD^{-1}c .
\]
Assume \(D\succ0\), since otherwise the first-failure question is settled. There are exact formulas
\[
 \boxed{\quad Ta=hd\mathbf1+h(g+d)D^{-1}c,\quad
 Tr_0=g\mathbf1-m(g+d)AD^{-1}c,\quad
 T^2 S=\Delta T-m(g+d)^2 E .\quad}                                 \tag{3}
\]
Indeed \(D\mathbf1=T\mathbf1+(md-1)c\) and \(T-(md-1)d=g+d\). Pair the first identity for \(D\mathbf1\) with \(D^{-1}c\) to eliminate \(\mathbf1^TD^{-1}c\). Use \((n-1)g-md^2=\Delta\).

**Exclusion.** At \(n\ge qd+1\) a first failure requires
\[
 m(g+d)^2 E>\min\{\Delta T,g^2\}.                                  \tag{4}
\]
If \(S<0\) use (3). Otherwise the row in (2) has \(A_iD^{-1}A_i^T<1/m\) and \(m(g+d)A_iD^{-1}c>g\). Cauchy gives (4). One can replace \(E\) on the left by the upper bound \(\|c\|^2/\lambda_{\min}(D)\). This handles arbitrary indegrees meeting a quantitative test, including all regular graphs in the indicated range.

There is also an entirely degree-based exclusion. Put \(X=\sum x_i,\ U=\sum s_i\) at a capped minimum. Summing stationarity and the residual equation gives
\[
 \begin{split}
 c^Tx&=gX-hdY,\qquad q(g+d)X=n+(md-1)Y+U,\\
 q(g+d)c^Tx&=\Delta+T\delta+gU.                                    \tag{5}
 \end{split}
\]
For \(n\ge qd+1\) define \(X_0=(n+md-1)/(q(g+d))\) and \(\kappa=\Delta/(n+md-1)\). Necessarily
\[
 \boxed{\qquad \max_i c_i>\kappa,\qquad
 \|c\|^2>\frac{\kappa^2 X_0}{1/q-X_0/n}.\qquad}                      \tag{6}
\]
Indeed \(Y/X\) increases with \(Y\) and decreases with \(U\), so \(c^Tx/X>\kappa\). Also
\(\|c\|^2\ge (gX-hdY)^2/(X/q-X^2/n)\) by centering and the cap. The denominator is positive since \(x\) is nonconstant. For fixed \(Y\), the ratio increases with \(X\) when \(gX>hdY\), as follows by differentiation or by writing it as \((g-hdY/X)^2 X/(1/q-X/n)\). 

Thus set \(U=0\) for a lower bound. Now
\[
 (md-1)(gX-hdY)=hdn-TX .
\]
As \(Y\) increases to one, \(X\) increases to \(X_0<n/q\). The latter follows from \((n-1)^2-dn-md>0\), increasing from \((q-1)d(q(d-1)+1)\) at \(n=qd+1\). Since \(T>md\), both \((hdn-TX)/X\) and \((hdn-TX)/(n/q-X)\) strictly decrease while nonnegative. Multiply the two bounds and use \(Y<1\) to get (6). An exact linear alternative is to pack mass \(X\) at cap \(1/q\) on the largest \(c_i\) first and compare its value with (5).

**Girth and variance together.** On the splitting by constants, \(A\) is block upper triangular with blocks \(d,A_0\) and upper right \(c^T/\sqrt n\) on centered vectors. Consequently, if \(\rho\) is the spectral radius of \(A_0\),
\[
 d^q<\rho^{q-2}\big[d(n-d)-\|c\|^2/n\big].                         \tag{7}
\]
In fact \(\operatorname{tr}A_0^j=-d^j\) for \(1\le j\le q\). Bound the absolute trace at \(q\) by the sum of absolute powers, then by \(\rho^{q-2}\) times the Frobenius norm squared using triangularization. Equality would require every nonzero eigenvalue to have modulus \(\rho\) and \(q\)-th power \(-\rho^q\). Then the trace at \(q-1\) would be \(+\rho^{q-2}d\), impossible. This sharpens the trace exclusion to arbitrary outregular hosts. In particular \((\rho/d)^{q-2}\le1/(q-1)\) implies ordinary CH. For the threshold problem at \(n\ge qd+1\), (7) bounds the variance from above while (4) and (6) bound it from below. Incompatible bounds exclude the graph even with inactive rows. More precisely the lower bound in (6) must be strictly smaller than \(n[d(n-d)-d^q/\rho^{q-2}]\), and (4) supplies another lower bound after multiplication by \(\lambda_{\min}(D)/(m(g+d)^2)\) on its right.

**BARRIER.** At \(n=qd+1\) the uniform weight \(1/n\) gives equality in \(V\). Any nonzero \(c\) makes its gradient nonzero by \(F\mathbf1=g\mathbf1-c,\ v=d\mathbf1+c\), hence would already give a strict failure on the full graph. The formulas alone do not exclude such a graph or locate a bad deletion.

### What happened in the saturated sample

The lab replays the deterministic T26 sample, filtering for at least one nonempty sinkless out-neighborhood and order at least 14. The last four columns partition the survivors of (1) by their next exclusion. The minor column tests principal submatrices of the signed border with blocks \(L,-qv,n-1\). The face column uses the full support search in (2) with positivity and complementary slackness.

| \(q\) | retained | pass (1) | fail full \(D\) | fail minor | row excludes | faces exclude |
|---:|---:|---:|---:|---:|---:|---:|
|3|214|2|0|2|0|0|
|4|197|10|0|3|3|4|
|5|166|29|3|7|2|17|

**Correction.** The 239 at three include 25 smaller graphs. Orders 14 and 15 each have one survivor of (1), both with two sinkless rows. The zero refers to the stronger combined filter. Every survivor of (1) in this table has minimum outdegree one. This sampling procedure starts from Hamiltonian cycles. It does not diagnose near-threshold density.

## 3. KILLED · A density obstruction to the spectral floor

Write \(C_b^{1..k}\) for the cyclic interval with steps \(1,\ldots,k\), and use brackets for complete substitution. Start with
\[
 A=C_{qk+1}^{1..k}[C_{q+1}].
\]
In this section \(A\) denotes the base. Write its vertices as \((a,u)\) with the outer coordinate first. Replace each label by \(t\) independent colors and from every \((a,u,c)\) omit just the edge to \((a+1,u,c)\). With \(P\) the permutation matrix of the outer step preserving \(u\), the lifted adjacency is
\[
 A'=A\otimes J_t-P\otimes I_t .
\]
Its two degrees are \(r=t((q+1)k+1)-1\), and \(n=qr+q+t\).

**Lift facts.** These hold also with any nonempty internal regular graph of positive degree and girth \(>q\) in place of \(C_{q+1}\), with the corresponding order and degrees. A short cycle would project to a short closed walk, impossible also in the base by projecting exterior steps. Every base walk of length at least two lifts between any prescribed colors for \(t\ge3\), by avoiding at most two forbidden colors at an intermediate label. This gives strong connectivity. Each internal arc has the next block in common and each external arc has the head's internal successors in common. Every common label retains at least \(t-1\) colors since the omitted target map is injective on labels. Thus every outgoing neighborhood is sinkless.

A module is a set to which every outside vertex has uniform directed incidence. Two colors of the same label force their two omitted targets into the module, hence two colors in every outer block at that internal index. Any outside vertex then has opposite incidences with members one block before and one after it, impossible. For two labels with distinct incoming or outgoing profiles, a label witnessing the difference supplies at least \(t-1\) colors in the module. Indeed each such color distinguishes the two vertices or is already a member. Equal-profile labels are nonadjacent, and the omitted target of one distinguishes them by injectivity. That target differs in profile from its source by adjacency, reducing to the previous case. Thus the lift is prime. The omitted arcs can be restored safely, so it is unsaturated.

### Fourier proof

On color contrasts \(A'=-P\), and on color constants \(A'=tA-P\). For \(q=3\) take **even \(k\ge2,\ t=3\)**. Then \(3k+1\) is odd, so \(-1\) is absent from \(P\) and \(|-3z-1|>2\) at each of its eigenvalues \(z\). Within-block contrasts on the color-constant part have internal action a permutation, so the norm floor for \(3A'-I\) there is at least \(9-3-1>2\).

It remains to test outer nonconstant frequencies \(z^{3k+1}=1,\ z\ne1\). Write \(u=z^k,\ c=\Re u\), so \(z=u^{-3}\) and
\[
 \lambda=\sum_{a=1}^k z^a=-1/(1+u+u^2)=-\bar u/(1+2c).
\]
For \(D_c=1+2c\), we need
\[
 |(8-3z)D_c-36\bar u|>2|D_c|.
\]
If \(c\le7/8\), then \(13|D_c|\le13(11/4)<36\). Otherwise \(4c^3-3c>0\), so \(|8-3z|^2<73<81\) and \(11|D_c|\le33<36\). This proves (1) on all modes. Regularity splits off the positive constant mode of \(D\) and gives \(S>0\) by (3). The entire signed border is positive definite. The row test excludes a first failure.

For every \(q\ge4\) take \(t=q+2\) and arbitrary \(k\ge1\). The root calculation gives \(\lambda=-1/(1+u+\cdots+u^{q-1})\), so \(|\lambda|>1/q\), hence \(|1+(q+1)\lambda|>1/q\). The floor on the nonconstant outer modes is strictly greater than \(mt/q-m-1=2h-1\ge q-1\). Within-block contrasts give at least \(mt-m-1\), and color contrasts at least \(m-1\). Thus these are also dense prime survivors for every cutoff. The lab additionally checks \(k=1,t=3\) at four and five, where \(|\lambda|=1\). Its tests at three include \((n,r)=(84,26),(156,50)\).

**OPEN.** I have no dense *saturated* prime satisfying the combined test at three, nor an example satisfying the full clipping conditions (2) with the required signs. Saturating these examples by restoring the omitted edges creates modules and equal rows.

## 4. KILLED · Unused exits cannot pay optimal matching loss

At three take an outregular graph. For each arc \(i\to j\) let
\[
 U=O_i\cap O_j,\quad Y=O(U)\setminus O_j,\quad E=F_j\setminus I_i,
 \quad \gamma_{ij}=|E|-|Y|,\quad b_{ij}=|U|-|Y|.
\]
Here \(O(U)=\bigcup_{k\in U}O_k\). Triangle exclusion gives \(Y\subseteq E\). Write \(\Gamma=\sum\gamma,\ Z=\sum b,\ \mathcal D=\sum_i(d_i^--r)^2\). Then
\[
 Z-\Gamma=N(3r+1-n)+\mathcal D.
\]
Indeed \(|E|=n-1-r-d_j^--d_i^-+|I_i\cap I_j|\), and the totals of common predecessors and common successors coincide by counting transitive triangles. For each \(j\) match \(O_j\) into \(F_j\) along arcs, with unit capacity on both sides. The weight lost at an unfilled \(k\) is \(|I_j\cap I_k|\). Write \(L_{\rm miss}\) for the minimum sum of losses. Restricting each matching to \(U\) shows \(Z\le L_{\rm miss}\). Fractional matchings obey the same bound. Separate matchings on every \(U\) give the potentially smaller sum \(L_{\rm sep}\) of maximum nonnegative Hall deficiencies. Both proposed sufficient tests ask for loss strictly below \(N+\mathcal D+\Gamma\) on outregular inputs.

### The base and its exact counts

Take
\[
 X=C_{36}^{1,3,\ldots,17},\quad Y_0=C_{40}^{1..13},\quad
 H=C_4[X,Y_0,X,Y_0],\qquad A_k=C_{3k+1}^{1..k}[H].
\]
The step parity and absence of opposites give girth \(>3\) in \(X\), and step sums give it in the intervals. Every gap in \(X,Y_0\) is reached in two moves, since the odd steps sum to all nonzero even residues and the interval sums cover \(14,\ldots,26\). The same property holds in \(H\) by the joins. The orders and degrees of \(H,A_k\) are \((152,49),(n,r)=(152(3k+1),152k+49)\). In particular \(n-3r=5\).

For an outer arc of step \(a\), the common set contains the internal successors of the head and the next \(k-a\) whole blocks after its block. The eligible exits are the internal gaps of the head and the \(k-a\) blocks just beyond its outer successors. They are all reached, so \(\gamma=0,\ b_{ij}=49-53=-4\). On an internal arc, the next \(k\) blocks are common and cover the outer gaps. Its unused count is inherited exactly. Apply this also to the four-block join inside \(H\). In \(Y_0\) a step \(a\) leaves \(13-a\) eligible gaps, precisely the ones reached. In \(X\) there are no common successors on an arc, and nine of the seventeen gaps of the head belong to the tail's incoming set. Hence
\[
 \Gamma=(3k+1)5184,\quad 5184=2\cdot36\cdot9\cdot8,\qquad Z=\Gamma-4N.
\]

At every middle vertex \(j\) in an \(X\)-cell, the forty heads in the next cell have only the following 36-cell available as exits. Each weighs \(152k+9\) by common predecessors. This forces loss four times that weight. Match the exterior block at offset \(a\) to offset \(a+k\), the next cell into the following cell as far as possible, and each own-cell successor to its shift by one in \(X\) or thirteen in \(Y_0\). These resources are disjoint and meet the bound, including at middle vertices in \(Y_0\) where no deficiency occurs. Thus
\[
 L_{\rm miss}=(3k+1)72\cdot4(152k+9).
\]
In particular at \(k=1\), \(N=122208,\ \Gamma=20736,\ L_{\rm miss}=185472\). Even a single outer arc into \(X\) exhibits deficiency four with zero unused exits.

### Lifting the exact accounting

Use \(t\) independent colors with one omitted edge per tail given by a permutation \(\sigma\) along outer arcs, preserving color. We use \(t\ge4\) below. For a base arc define
\[
 \chi=[\sigma(i)=j],\qquad
 \ell=[\sigma(i)\in U]+[\sigma(j)\in U]+[\sigma(j)\in O(U)].
\]
Each common label retains at least two colors. Its successors therefore see every color. Two possible omissions shrink the common set and the hole in \(O_j\) can enlarge its exits by one. Thus exactly
\[
 Z'=\sum_{i\to j}(t^2-t\chi)(t b_{ij}-\ell),\quad
 N'=nt(rt-1),\quad\mathcal D'=t^3\mathcal D.                          \tag{8}
\]
No limit passage is involved.

First take \(\sigma(a,u)=(a+1,u)\) and \(k\ge2\). Internal arcs have \(\ell=3\). For outer step \(a\), the three indicators are respectively \([a=1,\ \sigma(i)\in O_j]\), \([a<k]\), and one. The last uses the nonempty internal successors of \(j\). At each tail the first indicator on external arcs totals 49. The unique hit \(\chi=1\) has \(b_{ij}=-4,\ell=2\). Thus per tail \(\sum(\ell+\chi b)=3\cdot49+49+152(k-1)+152k-4=304k+40\). It follows that
\[
 Z'=t^3 Z-n(304k+40)t^2+2nt,\qquad
 \Gamma'=(\Gamma+N)t^3+53nt^2 .                                     \tag{9}
\]
Here \(\Gamma'=Z'+N'(5t+2)\).

The deficient forty-cell now contains \(40t\) heads with \(36t+1\) exits, including the middle vertex's outer hole. The common-predecessor weight is \((152k+9)t-2\), since the two omitted predecessors are at distinct outer labels. Give the extra exit to one leftover head, which reaches it by injectivity of \(\sigma\). Lift the previous internal matches preserving colors and match outer blocks at offset \(a\) to \(a+k\) shifting color. Therefore, writing \(b=3k+1\),
\[
 \begin{split}
 L'_{\rm miss}&=b\,72t(4t-1)((152k+9)t-2),\\
 L'_{\rm sep}&\ge b\,72t(152kt-1)(4t-2).
 \end{split}                                                         \tag{10}
\]
For the second line take the \(152kt-1\) external predecessors of each such middle vertex. In each common set at least \(40t-1\) of the deficient heads remain with at most \(36t+1\) exits. This argument also applies to fractional matchings.

For **every \(k\ge2,\ t\ge6\)** both losses exceed \(N'+\Gamma'\). For example the smaller displayed lower bound minus this budget, divided by \(b\), with \(u=t-6,\ v=k-2\), is exactly
\[
 (20672v+28712)u^3+(327104v+411040)u^2+
 (1692672v+1831880)u+2845440v+2395632.
\]
The variance and the irregular outdegree correction both vanish. These graphs are strong regular primes with every outgoing neighborhood sinkless by §3. They satisfy CH with \(n'-3r'=5t+3\).

### The same primes can pass the spectral floor

Take **even \(k\ge2\)** and \(t\ge6\). Color contrasts are as in §3. On color constants and exterior nonconstant modes, \(|49+152\lambda|>152/3-49=5/3\), which suffices by the triangle inequality. On the remaining internal contrasts, resolve the outer shift to a scalar \(z\), \(|z|=1\). The internal action is \(tA_H-zI\). We show that the kernel of \(A_H\) reduces it orthogonally, and every nonzero singular value exceeds \(1/3\).

Within-cell contrasts are invariant in both directions and have circulant action. For \(Y_0\) use the interval formula of §3. The odd-step geometric sum for \(X\) has modulus \(|\sin(\pi j/2)/\sin(\pi j/18)|\) at frequency \(j\) when the denominator is nonzero. It is zero or at least one, and the exceptional moduli are nine. On the four orthonormal cell constants the joins give a weighted cyclic permutation with all weights \(\sqrt{36\cdot40}\), plus a diagonal of norm thirteen. The least singular value is at least \(\sqrt{1440}-13>24\). The only kernel modes therefore come from normal circulant blocks. On them \(|-3z-1|>2\) by odd outer order. On the complement the floor for \(3(tA_H-zI)-I\) is strictly above \(t-4\ge2\).

This proves (1), full \(D\succ0\) and positive definite signed border together with the failure of both matching proposals. At \(t=6\) the additive order gap is **33** as \(k\) grows. The row exclusion (3) still applies. The example refutes both proposed global payments, with no implication against CH.

### Two fixed-width comparisons

For the Hamiltonian permutation in T26 §4, order the labels with outer block varying fastest, then internal index, and take cyclic successor. This gives primeness by the same distinguishing argument, since two colors propagate around the whole Hamiltonian cycle. The lab computes (8) on every base arc, independently optimizes the base matchings, and checks the shipments and actual unused counts on the four-color lifts. The following formulas hold for \(t\ge4\).

* For \(A_1\), the coefficient triple of \(Z'\) in descending degrees \(3,2,1\) is \((-468096,-209152,608)\). The outer hits now have \(\ell=1\). Thus \(\Gamma'=142944t^3+32224t^2-608t,\ L'_{\rm miss}=288t(4t-1)(161t-2)\). The excess over \(\Gamma'+N'\) is \(42528t^3-203104t^2+1792t>0\) for \(t\ge5\). Even separate losses give at least \(32160t^3-243136t^2+1792t>0\) in excess for \(t\ge8\), by the same external predecessor argument.
* For nested 92, each of four cyclically joined blocks has five cyclic cells of sizes \(4,5,5,5,4\) with directed cycles in the last two cells and empty graphs elsewhere. The degree is 28. Only middle vertices in cell 2 (counting from zero) have a deficient next cell. Its \(5t\) heads reach the following \(4t\) copies and the one outer hole, with common-predecessor weight \(23t-2\). Internal cycle successors can use one further step to a gap. The same outer matching and excess-head assignment work. Thus \(L'_{\rm miss}=20t(t-1)(23t-2)\). The triple is \((76,-3960,92)\), \(\mathcal D'=72t^3\), and \(\Gamma'=20612t^3+456t^2-92t\). Hence
\[
 L'_{\rm miss}-\Gamma'=-20152t^3-956t^2+132t<0.
\]
The large unused count really does pay in this particular family. The new example separates the two phenomena.

## 5. PROVED / BARRIER · Inverse geometry and zero diagonals

A pure minimum has least order among \(q\)-free graphs admitting \(Kx>0,\ x\ge0\). Ordinary failure gives such a witness by unit weights. Conversely take rational strict weights, discard zero entries, and replace label \(i\) by an interval of order \(a_i\equiv1\bmod q\) with internal degree \((a_i-1)/q\), where \(a_i\) approximates a sufficiently large multiple of its weight with bounded rounding error. Strictness makes \(Ka\ge\mathbf1\), which is exactly an ordinary violation on the lift. Complete joins preserve the girth bound.

At a pure minimum every strict witness is positive. A nonzero kernel direction, signed to have a negative coordinate, would permit motion to the boundary while preserving all scores. Hence \(K\) is invertible. A column of \(K^{-1}\) with a negative entry could be added to the witness until a coordinate vanished, increasing one score and preserving the rest. This too contradicts minimality. Thus \(H=K^{-1}\ge0\). The matrix \(B\) is invertible modulo \(q\). Write \(U=B^{-1},\ p=U\mathbf1,\ \lambda=U^T\mathbf1,\ P=\sum p=\sum\lambda,\ e=1-P\). Inverting \(B=K+J\) gives \(e=(1+\mathbf1^TH\mathbf1)^{-1}>0,\ p=eH\mathbf1>0,\lambda=eH^T\mathbf1>0\).

Assume also all vertex deletions pass \(V\). The ordinary excess at \(p,1\) equals the clipped excess \(-e(1+qP/h)<0\), by \(Bp=\mathbf1\). Thus §1 applies, and the ordinary minimum has \(S<0\). Put \(\alpha=(q-1)/h\). Completing the threshold square gives
\[
 L_0=K^T M K,\qquad M=I-J/(n-1)-\alpha(H+H^T).                       \tag{11}
\]
Indeed at \(d=Kz,\ \tau=b-\sum z\) the ordinary excess is \(\|d\|^2-2\alpha d^THd-2\tau\mathbf1^Td+(n-1)\tau^2\), by \(qF=h(J-I)-K-K^T\). The signed border has exactly one negative and no zero eigenvalues by \(L\succ0,S<0\). Eliminating \(b\) gives inertia \((n-1,0,1)\) in positive, zero, negative order for \(M\), and §1 gives PSD on every hyperplane \(H[k,:]d=0\).

### Simultaneous constraints on all rows

Write
\[
 \begin{gathered}
 Z=U-p\lambda^T/P,\quad H=Z+p\lambda^T/(eP),\quad X=\operatorname{diag}p,
 \quad \bar\lambda=\lambda/P-\mathbf1/n,\\
 C=\frac n{n-1}+\frac{2\alpha P}e,\qquad
 g=\frac\alpha e(p-\lambda)-\frac n{n-1}\bar\lambda,\qquad
 v_k=\frac e{p_k}Z[k,:]^T,\\
 W=\Pi-\frac n{n-1}\bar\lambda\bar\lambda^T-\alpha(Z+Z^T).
 \end{gathered}
\]
The symbol \(Z\) now denotes a matrix. Both its row and column sums vanish, \(ZB\Pi=\Pi\), and \(\sum p_kv_k=0\). Since \(\mathbf1^TM\mathbf1=-C\) and \(M\mathbf1=-\mathbf1/(n-1)-\alpha(p+\lambda)/e\), inertia gives the strict bound
\[
 d^T(H+H^T)d<\|d\|^2/\alpha\qquad
 (0\ne d\perp\mathbf1,\ p+\lambda).
\]
Indeed the \(M\)-orthogonal complement of a negative vector is positive definite. For \(l=H_{ki}, r=H_{kj}\), the vector \(l e_j-r e_i\) also gives, for \(i\ne j\),
\[
 2\alpha\{l^2H_{jj}+r^2H_{ii}-lr(H_{ij}+H_{ji})\}
 \le l^2+r^2-(l-r)^2/(n-1).
\]

More generally \(u_k=eH[k,:]^T/p_k=\lambda/P+v_k\) has sum one. Pull \(M\) back by \(d\mapsto d-(u_k^Td)\mathbf1\) onto the \(k\)-th hyperplane. Expanding yields the simultaneous inequalities
\[
 W+v_kg^T+gv_k^T-Cv_kv_k^T\succeq0,\qquad
 W+gg^T/C\succeq C(v_k-g/C)(v_k-g/C)^T .                             \tag{12}
\]
Average the first with probabilities \(p_k/P\), then take the trace. The result is
\[
 \boxed{\begin{split}
 W&\succeq (Ce^2/P) Z^T X^{-1} Z,\\
 2\alpha\left(\operatorname{tr}H-\frac{p^T\lambda}{eP}\right)
 +\frac n{n-1}\|\bar\lambda\|^2+
 \frac{Ce^2}P\sum_k\frac{\|Z[k,:]\|^2}{p_k}&\le n-1 .
 \end{split}}                                                       \tag{13}
\]
The last charge is strictly positive. In fact it is at least
\[
 \frac{Ce^2}P\sum_k
   \frac{(1-1/n)^2}{p_k\,\|B\Pi e_k\|^2},
\]
by \(ZB\Pi=\Pi\). For \(0\ne d\perp\mathbf1\) put \(a=-\min_k v_k^Td,\ b=\max_k v_k^Td\). They are positive by the mean identity and rank of \(Z\). Taking the two endpoint rows in (12) gives the sharper imbalance constraint
\[
 d^TWd\ge Cab+\max\{a[2g^Td-C(b-a)],\ b[C(b-a)-2g^Td]\}.              \tag{14}
\]
In particular \(|2g^Td-C(b-a)|\le(d^TWd-Cab)/\min(a,b)\). Taking \(d=p-\lambda\ne0\) controls the squared imbalance through \(g^Td\). The maximum term keeps the asymmetry lost in averaging. These bounds can be intersected with the deleted-row and clipping corrections in T26 (15).

**A reduction with a deficit bound.** Delete arcs while any strict witness remains. Each surviving graph is still vertex-minimal, and every deletion remains valid because removing arcs can only increase \(V\) on nonnegative inputs. On this reduced graph, for every \(i\to j\), \(qH_{ji}\ge1\). Otherwise the rank-one formula for \((K-q e_i e_j^T)^{-1}\) adds the nonnegative matrix \(qH[:,i]H[j,:]/(1-qH_{ji})\) to \(H\), giving a strict witness by multiplying by \(\mathbf1\). Hence
\[
 \frac{p_i}e\ge H_{ii}+d_i^-/q,\qquad
 \frac{\lambda_i}e\ge H_{ii}+d_i^+/q,\qquad
 \frac Pe=\operatorname{tr}H+q\sum_{i\to j}H_{ji}-n
           \ge \operatorname{tr}H+N-n.
\]
The identity is the trace of \(KH=I\). Thus \(e\le(1+N-n+\operatorname{tr}H)^{-1}\) when the denominator is positive. The reduced graph has its own laws. Arc deletion need not preserve a specified zero diagonal.

### A zero diagonal forces a balanced tight deletion

For \(w=He_j,\ \sigma=\sum w\), \(Bw=\sigma\mathbf1+e_j\). At threshold \(\sigma\) the clipped excess is
\(1-2\alpha w_j-(1-w_j)_+^2\), strictly negative if \(w_j>0\). Thus a column with any zero has \(w_j=0\). On \(Y=D-j\) it gives equality. The derivative on \(Y\) is \(-2\alpha K_Y^Tw_Y\), so \(K^Tw\le t e_j,\ t=(K^Tw)_j\) with equality on the positive support outside \(j\). Multiply by \(H^T\) to obtain \(w\le tH^Te_j\), whence \(t>0\). At the full vector the derivative in coordinate \(j\) is \(-2(1+(q-1)t)/h<0\), since the clipped residual equals \(w\). Increasing \(w_j\) slightly would contradict validity if another zero remained. Thus all off-diagonal entries are positive, \(K^Tw=t e_j\), and
\[
 \nu=w_Y/\sigma>0,\quad B_Y\nu=B_Y^T\nu=\mathbf1,\quad
 \sum\nu=1,\quad q\nu(O)=1+1/\sigma,\quad q\nu(I)=1+t/\sigma,         \tag{15}
\]
where \(O=O_j,\ I=I_j\) are disjoint with no path of length \(1,\ldots,h\) from \(O\) to \(I\).

**BARRIER · Size of the remaining existence question.** Any such heavy separated pair in any balanced tight \(Y\), even without deletion validity, gives an ordinary CH counterexample. Attach \(j\), put \(u=qB_Y^{-1}\mathbf1_I\), and give it mass \(\epsilon>0\) with remaining weights \(\nu-\epsilon u\). All old scores are one, total mass is \(1-\epsilon(q\nu(I)-1)\), and the new score tends to \(q\nu(O)>1\). Small positive \(\epsilon\) works, and the interval lift above converts strictness. More generally a pure minimum forces every safe missing arc in \(Y\) to be impossible. Adding \(a\to b\) would allow the old weights \(\nu-\epsilon B_Y^{-1}e_a\), lowering their total by \(\epsilon\nu_a\), with the extra arc more than compensating the score loss at \(a\). This would give a smaller strict witness. Thus **\(Y\) must be saturated**.

### A deletion test tailored to the heavy pair

Let \(a=q\nu(I)-1,\ b=q\nu(O)-1\). For \(i\in Y\) put \(I_i^Y\) for its incoming set in \(Y\), \(d_i=|I_i^Y|\), and
\[
 \begin{split}
 E_i&=(q^2d_i-1)\nu_i^2+(q\nu_i[i\in O]-b)_+^2,\\
 C_i&=\frac{b+(q-1)a}{h}
      +q\nu_i\left(q|I\cap I_i^Y|-[i\in I]+[i\in F_j]/h\right).
 \end{split}
\]
Then every surviving heavy pair satisfies
\[
 \boxed{\quad (C_i)_+^2\le q^2(|I|-[i\in I]) E_i,\qquad E_i\ge0.\quad}   \tag{16}
\]
On \(D-i\) give \(Y\) weights \(\nu-\nu_i e_i\), give \(j\) weight \(s\ge0\), and set the threshold to one. Retain clipping at \(j\), upper bound old rows by ordinary squares. On \(Y\) the original law is stationary by balance, and removing the \(i\)-th row also removes \(\nu_i^2\). This gives the constant \(E_i\). The surviving old residuals before adding \(s\) are \(\nu_k+qA_{ki}\nu_i\). Subtract the added gap cross term from their sum on \(I\setminus\{i\}\) with factors \(q,q/h\) respectively to get \(C_i\), using \(\nu(F_j)=1-\nu(I)-\nu(O)\). The upper bound is \(E_i-2s C_i+q^2(|I|-[i\in I])s^2\). It must be nonnegative for every \(s\ge0\), proving (16) including zero leading coefficient. This uses no optimizer data. It complements T26 (16), which at a minimizing \(x,y,s\) reads \(\sigma\delta+w^Ts=(1+(q-1)t)x_j/h+y_j\) by pairing stationarity with \(w\).

### Unconditional exclusion on a larger class of balanced laws

For a digraph \(G\) write \(\mathcal N S=S\cup O(S)\) and let \(\kappa_G\) be the minimum of \(|\mathcal N S|-|S|\) over nonempty \(S\) with \(\mathcal N S\ne V\). Form substitution trees with singleton leaves and complete joins. At an internal node allow **any** \(q\)-free regular graph of degree \(d>0\), order \(b=qd+1\), with \(\kappa_G=d\). Widths, depths and children may differ.

**Theorem.** No balanced deletion in this class has a heavy separated pair. This class includes all tight vertex-transitive graphs, in particular tight Cayley graphs, and arbitrary heterogeneous substitution trees of those graphs.

**Separation proof.** The balanced probabilities give each child mass \(1/b\) and recurse there, by substitution and invertibility of \(B\) modulo \(q\). For disjoint nonempty separated child sets \(A,B_0\), each of the first \(h\) closed expansions of \(A\) avoids \(B_0\) and adds at least \(d\). Thus \(|A|+|B_0|\le b-hd=2d+1\).

At any nonsingleton node, disjoint nonempty separated subsets of the leaves have combined conditional mass at most \((2d+1)/(qd+1)\le3/(q+1)\). Indeed, let \(S,T\) be the touched child sets. When their union contains at least two children, partition the union into nonempty \(A\subseteq S,\ B_0\subseteq T\), assigning any shared children as needed. Paths between distinct child labels lift by the complete joins. Use the preceding bound. For one touched child the estimate is immediate.

If both conditional masses exceed \(1/q\), then \(|S|,|T|\ge d+1,\ |S\cup T|\le2d+1\). In units of whole children the occupied mass exceeds \(2d+2/q\). Every shared child is nonsingleton and loses at least \(1-3/(q+1)=h/(q+1)\) of a unit by the auxiliary bound. Two shared children lose more than \(h/q\), impossible. There must be exactly one, with \(d\) exclusive children on each side. Both masses inside that child exceed \(b/q-d=1/q\) conditionally. Descent ends at a singleton, a contradiction.

**Vertex-transitive inclusion.** We give the argument because the tight factorization matters. For a vertex-transitive graph of degree \(d>0\), the forward and reverse boundary minima coincide by taking the exterior \(V\setminus\mathcal N S\) of a minimum set. Choose a smallest minimum set \(A\) over both orientations, working in its orientation. With \(a=|A|,\ \kappa=\kappa_G\), the exterior has at least \(a\) vertices, so \(n\ge2a+\kappa\).

Two intersecting automorphic images of \(A\) coincide. The boundary function is submodular since closed neighborhood size is a union cardinality. If the union of the two sets expands to the full vertex set, its boundary has size at least \(n-2a+1\ge\kappa+1\), whereas their intersection has boundary at least \(\kappa\), impossible. Otherwise the intersection is a minimum set and must have size \(a\). Thus the translates partition the graph into blocks, each with transitive stabilizer action. Counting incidences with their exterior fronts \(\mathcal N A\setminus A\) gives \(\kappa/a\) per vertex by transitivity, so \(a\mid\kappa\).

The first \(q-1\) closed expansions from a vertex miss all its \(d\) predecessors by girth. Hence \(1+(q-1)\kappa+d\le n\). If \(\kappa=d\), the order bound follows. Otherwise \(a>1\), and the degree \(r_0\) within a block satisfies \(r_0\ge d-\kappa\). By induction on order \(qr_0\le a-1\) (degree zero is immediate). Thus \(q\kappa\ge qd-a+1\). If \(n\le qd\), divisibility by \(a\) forces \(q\kappa\ge n\), contradicting the expansion bound. This proves the order bound for all vertex-transitive inputs.

At equality \(n=qd+1,\ \kappa<d\), we have \(n-a\le q\kappa<n\), so \(q\kappa=n-a,\ qr_0=a-1,\ r_0=d-\kappa\). Every vertex in a block reaches the whole exterior front by arcs. Put an arc between blocks when the first front meets the second. A quotient cycle lifts by taking in each block a vertex hit from its predecessor, since every source reaches the whole front. The quotient is therefore \(q\)-free and vertex-transitive. Its degree is at least \(\kappa/a=(n/a-1)/q\), so the order bound forces equality. Every front is a union of full blocks. Both factors are smaller tight transitive graphs. Recursion proves the inclusion, reversing the factors back if the atom was chosen in the reverse orientation. The boundary minima agree under reversal.

More generally take a balanced law \(\nu\) and choose positive integer \(T\) with \(a_i=T\nu_i\) integral and all \(a_i\equiv1\bmod q\). For example take a positive multiple of \(|\det B_Y|\) congruent to one modulo \(q\) and reduce the equations modulo \(q\). Replacing each label by its tight interval of order \(a_i\) gives a regular graph of order \(T\), degree \((T-1)/q\) by both balanced equations. Separation is preserved on whole cells. A surviving deletion would force **every** such lift to have a closed boundary smaller than its degree and to fall outside the entire tree class. The first assertion follows by growing the heavy outgoing set \(h\) times while avoiding the other heavy set.

**OPEN.** I cannot exclude a general balanced tight deletion or prove that the positive-inverse case violates (12)–(14). The weighted deletion implication at three and four remains unresolved.

## 6. PROVED / BARRIER · Direct repayment at arbitrary order

Use a continuous link matrix \(L\) with entries in \([0,1]\), diagonal at most \(1/3\), and oriented, triangle-free off-diagonal support. Write \(Lw=\mathbf1,\ w>0,\ W=\sum w,\ \beta_i=W-2-(L^Tw)_i\). All neighborhoods below exclude the diagonal. In finite equalizer units \(L=B/3,\ w=3p,\ \beta=3[(P-1)\mathbf1+(A-A^T)p]\). There is no left-law condition.

For a set \(X\) of negative rows, direct repayment means
\[
 \sum_{i\in X}w_i(-\beta_i)\le
 \sum_j w_j\min\{(\beta_j)_+,\ \sum_{i\in X}w_i L_{ij}\}.              \tag{17}
\]
Equivalently, for each \(Y\subseteq O(X)\setminus X\),
\[
 D(X,Y)=\sum_X w_i\beta_i+\sum_Y w_j(\beta_j)_+
      +\sum_{i\in X,\ j\notin X\cup Y}w_i L_{ij}w_j\ge0 .
\]
Minimizing independently over head placement gives (17). These are the direct network cuts with source demands, link capacities and recipient capacities given by the three terms. The case of all \(X\) gives a feasible flow by finite max-flow/min-cut.

### What the subdivisions were paying for

The lab instruments the T26 cone verifier in memory and replays its exact polarized tests. Of 202 leaves, 188 use all \(Y\) in the signed bound T26 (12). Thus most of the certificate uses just the total incoming rate into the charged set, capped at one per row, plus the uncovered part of debtor outflow. The other leaves use a smaller set. Counts by template are unchanged from T26, with 20,628 polarized ray pairs.

All 18 subdivisions occur on **one** cut in template \((34,52,24,1,8,20)\), with zero-based \(X=\{5\},\ Y=\{4\}\). The first two split forms are \(3\tau-3w_4-w_5\) and \(3w_4+3w_5-3\tau\). These decide the compulsory exit from 5 and the incoming cap on a row seeing both 4 and 5. The remaining sign and ordering subdivisions were choices of the verifier. They do not prove that eighteen splits are necessary.

### A direct algebraic proof of the exceptional cut

Here is an arbitrary-order replacement. Distinguish debtor \(i\), successor \(j\), and \(Z=O_i\setminus\{j\}\). Write \(F=O_j\). Suppose \(F\) has a universal sink \(k\) (all other members point to it), \(G=O_k\) has a sink \(l\), and \(Z\) misses \(F,G,O_l\). The conditions can be read on a **support template** containing all actual links, itself oriented and triangle-free. Then \(D(\{i\},\{j\})\ge0\). In the exceptional template take \(i=5,\ j=4,\ Z=\{2\},\ k=3,\ l=0\). The argument allows arbitrary additional labels and fractional link values.

Write \(a=w_i,\ y=w_j,\ z=w(Z),\ f=w(F),\ t=w(G),\ s=a+y,\ \delta=s-1,\ d=1-a/3-y,\ \zeta=\sum_Z L_{iu}w_u\). Thus \(z\ge\zeta\ge d_+\). The sets \(\{i\},\{j\},F,G,Z\) are disjoint. No \(F\)-row hits \(i,j\) and no \(G\)-row hits \(j\). Indeed \(i\to j\to F\) and \(j\to k\to G\) forbid the returns, and the sink choice keeps \(G\) outside \(F\). With \(m=W-s-f-t\) (including \(Z\)),
\[
 f\ge1-y/3,\qquad t\ge1-f/3,\qquad m-z\ge1-a-t/3 .
\]
The last follows from the row of \(l\). It cannot hit \(j\), or \(F\) by \(k\to l\) and universal sinking at \(k\), or \(G\) by the sink condition, or \(Z\) by hypothesis.

Bounding incoming rates by the available mass,
\[
 \beta_i+\zeta\ge 2s/3-1+z+\zeta\ge1-4y/3,\qquad
 \beta_j\ge2y/3+f+t-2\ge(4y-3)/9.
\]
If the first cost is negative, \(y>3/4\), and \(a\le y/3\) already gives the desired payment. Otherwise assume \(y>3/4,\ a>y/3\), hence \(s>1\).

For the signed sum on \(i,j\), the two rows send at most \(1-\zeta,y/3\) into this pair. Rows of \(F\) send zero, \(G\) at most \(a\), \(Z\) at most \(y\), and remaining rows at most one. Adding the outflow term gives
\[
 D\ge s(s+f-2)-a-y^2/3+yt+\delta m+(1-y)z+2a\zeta.
\]
Use \(m\ge z+1-a-t/3\), so the combined extra is \(az+2a\zeta\ge3a d_+\). If \(y-\delta/3\le0\), the row bound \(2s/3-1\) already pays, since \(y>3/4\) and then \(s\ge1+3y\). Otherwise insert the lower bounds on \(t,f\) in that order. The coefficient of \(f\) is \(s-(y-\delta/3)/3>0\). Expansion gives
\[
 D\ge -\frac{3-y}{3}d+\frac{4y-3}{9}
       +\frac{\delta(20y-15)}{27}+3a d_+ .                           \tag{18}
\]
We may assume \(2s/3-1<0\), so \(y<3/2\). The first and last terms together are nonnegative because \(3a>y>(3-y)/3\). This proves the cut directly, including the mixed branch that caused the previous subdivisions.

### Direct shipments for arbitrarily large groups

Let \(T\) be a group of debtors, all with common successor \(j\), and every off-diagonal exit of \(T\) in \(T\cup\{j\}\). Put \(a=w(T), y=w_j,\ s=a+y\). Suppose some row has internal outgoing rate at most \(a/3\) and some row has internal incoming rate at most \(a/3\), both including diagonal. A source and sink suffice, hence any DAG group qualifies for this part, including singletons and pairs. Assume either

* \(F=O_j\) has a universal sink \(k\) and \(G=O_k\) has a sink \(l\), or
* \(W\ge3\) and there is \(k\in F\) with internal outgoing rate in \(F\) at most \(w(F)/3\).

Then \(j\) alone pays all of \(T\) within both its budget and the individual links. A partition of the debtors into such groups with distinct receiving heads proves (17) for **all** cuts, with no bound on the number of groups, their sizes or the remaining support.

Indeed \(y\ge1-a/3\) by the outgoing row, and \(F\) cannot hit \(T\). The low incoming row has \(0>\beta_i\ge s+f-2-a/3\ge2s/3-1\). Thus \(1<s<3/2,\ y\ge(3-s)/2>3/4,\ a<3/4\). For internal incoming and outgoing rates \(b_i,c_i\) one has \(b_i+c_i\le a\) by orientation and the diagonal cap. Hence
\[
 -\beta_i\le1-a-2y/3+b_i\le1-c_i-2y/3<yL_{ij}.
\]
For the budget sum the signed margins on \(T\cup\{j\}\). As above they total at least
\(s(s+f-2)-a-y^2/3+yt+(s-1)m\).
In the first case apply (18) with \(d\le0,\ z=\zeta=0\), giving strict positivity. In the second take \(G=O_k\setminus F\), which misses \(T,j\) and cannot hit \(j\). Again \(t\ge1-f/3\), and \(m\ge3-s-f-t\). Substituting successively leaves positive coefficients \(1-a,\ 1-(1-a)/3\) and gives the lower bound
\[
 [(3-y)(a+3y-3)+4y-3]/9>0.
\]
Thus the total demand is smaller than \(w_j\beta_j\). This establishes the stated unrestricted-order direct theorem.

### PROVED · Two exact equivalents of CH(3)

Each of the following assertions, quantified over the continuous systems above, is equivalent to CH(3). The same equivalences hold if one quantifies only over the finite equalizer systems.

1. Every singleton debtor with exactly one off-diagonal successor satisfies (17).
2. Every pair of debtors in a four-element group \(T\) of debtors satisfies (17) if the internal support of \(T\) is a directed four-cycle and every member's only off-diagonal exit outside \(T\) is the same single vertex \(j\), reached by all four.

For the forward implications assume CH(3). Then \(W\ge3\) since the support satisfies \(Bw\ge3Lw=3\mathbf1\), and strict weighted failure converts to ordinary failure by §5. On any nonempty subset of total mass \(a\), some internal outgoing rate is at most \(a/3\), by the same argument on that support. Apply it also to the transposed induced links to get the incoming-rate version. Use \(T\) equal to the singleton in case 1. In either case the low-rate hypotheses of the group theorem follow. If \(F=O_j\) were empty, \(y\ge3\) and the low incoming row of \(T\) could not be a debtor. Otherwise the low outgoing rate in \(F\) gives the second alternative of that theorem. It supplies a shipment for the entire group. Retaining only the shipments of the requested subset proves (17).

For the reverse implications we give a reduction even with a single exit from \(j\) and no link caps.

Suppose CH(3) fails. The pure-minimum reduction of §5 gives a positive law on a finite triangle-free oriented graph \(H\) with \(1/3<P<1\). The strict lower bound follows from \(1=p_i+3p(O_i)\le3P-2p_i\). Substitute \(H\) at vertex zero of a directed four-cycle, with the other cells singleton or tight regular of order \(3d+1\). Let the four total masses be \(x_0,\ldots,x_3\). The positive right law has
\[
 x_0=P(1-3x_1),\quad x_i+3x_{i+1}=1\ (1\le i\le3),\qquad
 x=(1/4)\mathbf1+D(1,-27,9,-3),\quad
 D=\frac{1-P}{4(81P-1)} .
\]
Indices wrap. Scale the given law in cell zero by \(1-3x_1\), use uniform weights in the other cells, and check the row equations. Since \(0<D<1/156\) they are positive. The new total is \(1-20D\in(4/5,1)\). Apply this construction once as preparation so the input to a second construction has \(P>4/5\), hence \(99D<1/4\).

Take singleton cells two and three, denoting their vertices by \(j,k\). Use finite margins \(b_i=(\sum x-1)+p(O_i)-p(I_i)\) in the second graph. Internal traffic cancels in the regular cells. Every label of cell one has margin \(-12D\), and \(j\) has \(4D\). The **only** possible positive successor of debtors in cell one is \(j\), whose only exit is \(k\). Even allowing unlimited links, the available capacity is \(4D x_2\).

* With cell one a singleton, the single demand is \(12D x_1>4D x_2\).
* With cell one a four-cycle, take any two of its labels. The demand is \(6D x_1>4D x_2\), since \(3x_1-2x_2=1/4-99D>0\).

This proves both reductions, using admissible substitutions only. In particular the equivalences persist if \(j\) must itself have only one successor. The reductions use positive right laws and do not assert a singleton failure **on the pure minimum itself**. They give no converse from CH to unrestricted local repayment. The lab tests the algebra symbolically and exercises both negative branches on a deliberately forbidden directed triangle as input, excluded from all admissible searches.

**OPEN.** I have neither an unconditional proof nor an admissible counterexample for arbitrary singleton or arbitrary pair cuts in (17). The reductions show why limiting the debtor count does not by itself reduce the whole-plane objective.

## 7. KILLED · Nonnegativity of marked rows when no sink selector works

At three let \(Bp=\mathbf1,\ p>0,\ T_i=O_i\cap X,\ w_i=p(F_i)-p(T_i)\), now in unscaled finite units. The local-sink condition asks for a sink in every nonempty \(T_i\) for \(i\in X\). Write \(C(X)=\sum_X p_iw_i\). The T26 fiber test chooses a sink \(j=\sigma(i)\) at each unpaid row \(6w_i<p_i\) and sets \(S=\sigma^{-1}(j)\). When \(O_i\cap S\ne\varnothing\) it asks for a \(k\) there with
\[
 3p(O_i\cap O_k\cap S)+6p(T_i\cap T_k\cap F_j)\le p_i+3p(F_i\cap S).
                                                                         \tag{19}
\]
Here is a strong example of the obstruction requested in the question. In order \(t,i,j,z,h,l,f,m_0,m_1,m_2,m_3\), take exactly the following arcs.

* \(t\) points to \(i,j,h,l\), and \(i\) points to \(j,z,h,l\).
* Put \(j\to z\to h\to l\to j\), with each of the four also pointing to \(f\).
* Put \(f\to m_0,m_1\), and \(m_a\to m_{a+1},t,i\) with indices modulo four.

The graph is strongly connected and has no digons or triangles. The right-law numerators over 413 are
\[
 (38,29,32,32,32,32,95,53,53,53,53).
\]
Multiplication by \(B\) gives 413 on every row. The left law has minimum \(-88/413\). For \(X=\{t,i,j,h,l\}\), the \(w\)-numerators in that order are \(2,-1,244,212,212\). Exactly \(t,i\) are unpaid. Both have unique sink \(j\), and the other nonempty internal rows are singletons. The only choice at \(t\) in (19) is \(k=i\). The common fiber term and fiber gaps vanish, and \(T_t\cap T_i\cap F_j=\{h\}\), requiring \(192\le38\). Meanwhile \(Z=O_i\cap O_j=\{z\}\) and \(T_i\cap F_j\cap O(Z)=\{h\}\), giving \(192>29+96\). Thus a genuinely negative marked row occurs simultaneously with failure of every selector.

**BARRIER.** The cut itself has \(C(X)=21423/170569>0\). Among all nonempty cuts of this graph the lab counts 1,983 local-sink cuts, 256 with a negative row and 32 with a negative row and no passing selector. All 1,983 pass the cut inequality. This refutes the stronger row sign. General local-sink cut nonnegativity remains **OPEN**.

## 8. Replay and scope

Run from this directory with the existing local environment.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn28_uhp_datg_lab.py
~~~

The lab imports local graph constructors and the exact T26 routines without changing them. The projected and full tests use integral Gram matrices and fraction-free elimination. The replay of the previous six-type verifier adds branch logging in memory, with no new quotient-size enumeration. The Hall routine uses exact augmenting paths in descending predecessor weight. This maximizes the filled cardinality on each weight prefix and hence the total weight. The lift tests check the disjoint assignments and the forced-deficiency side independently. In the variable-width family, the base \(k=2\) checks use representatives under outer and cell rotations. Symbolic coefficient checks certify the sign estimates for the entire indicated parameter ranges. Matrix identities include inadmissible regression inputs where explicitly indicated so that both signs are exercised. Structural proofs above carry all universal quantifiers.

No network service, remote runtime, Lean build or floating-point feasibility decision is used. This is a mathematical and exact-computation report. No Lean formalization is claimed.


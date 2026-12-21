# Turn 35 · Dual prices, sparse threshold failures and the four-cycle obstruction

**OPEN · Whole-plane CH.** Neither first-order branch is eliminated. I do not obtain an unconditional strict game on every pure minimum with positive inverse. I find no legal violation of CH, the threshold inequality or relay repayment.

**PROVED.** A game dual forces quantitative separation of two sets of inverse images with all input coordinates at least one. A maximum-slack argument gives \(n=O_q(d_{\max}^{3/2})\) for Branch 2 and \(n=O_q(d_{\max})\) on its negative ordinary face. These do not require a deepest failure. At three all acyclic local cuts pass, and even with cycles a negative cut needs a specific family of four-cycle returns carrying more than one third of a weighted budget. In a prime saturated balanced \(K_4\)-free tight graph at three, a graph other than the two intervals must have mass ratio **strictly greater than four**.

**PROVED / KILLED.** A binary family of unbounded order meets all three previous local-cut obstruction conditions, has two negative children forced onto the same weak head, and still pays. Its cut tends to zero from above. A single nontrivial substitution need not create a four-clique. The earlier two-variable deletion test, even on its entire domain in both directions, does not imply the new three-variable test on the larger class without separation and inverse positivity.

Equation numbers are local. T34 denotes [Turn 34](dag_turn34_uhp_datg.md), T29 denotes [Turn 29](dag_turn29_uhp_datg.md), and A31 denotes [Track A Turn 31](dag_turn31_trackA.md). The same game appears in [Track A Turn 33](dag_turn33_trackA.md), whose §2 gives a separate reduction using finite lifts. The [exact lab](dag_turn35_uhp_datg_lab.py) is described in §6.

## 1. PROVED / BARRIER · What an obstructing game dual must cost

A legal graph has tail-row adjacency \(A\), no loops or opposite pairs and directed girth \(>q\ge3\). Let
\[
 k=q-1,\quad h=q-2,\quad m=qh=k^2-1,\quad \alpha=k/h,\quad N=n-1,
 \quad C=J-I,\quad F=C-A-A^T,\quad B=I+qA,\quad K=B-J .
\]
Write \(O_i,I_i,F_i\) for successor, predecessor and gap sets. The inverse of \(B\) exists by reduction modulo \(q\). Set \(p=B^{-1}\mathbf1,\ \lambda=B^{-T}\mathbf1,\ P=\sum p_i=\sum\lambda_i,\ e=1-P\). The threshold bound is
\[
 V_A(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx\ \ge b^2
 \qquad (x,b\ge0).
\]
Let \(n_V,n_{\rm CH}\) be the least failing orders for this bound and for weighted CH respectively. The latter failure means \(Kx>0,\ x\ge0\). Weighted failure on any graph yields an ordinary one by approximating large multiples of the positive masses by integers \(1\bmod q\), after discarding zeros. Replace a mass \(a\) by the interval on \(a\) labels with steps \(1,\ldots,(a-1)/q\), and old arcs by complete joins. Rounding preserves strictness for a sufficiently large multiple. Short internal cycles cannot wrap, and crossing cycles project to closed walks. The converse uses unit weights.

At a pure minimum of weighted failure \(H=K^{-1}\ge0\). A signed kernel direction or an inverse column with a negative entry would allow movement of a strict witness to a first zero without decreasing any score, contradicting minimality. Off-diagonals are positive by \(\operatorname{adj}K\equiv(1-n)I+J\bmod q\). Inverting \(K+J\) gives
\[
 e=(1+\mathbf1^TH\mathbf1)^{-1}>0,\qquad p=eH\mathbf1,\quad
 \lambda=eH^T\mathbf1 .
\]
Both orientations fail the ordinary and clipped threshold test, since the excess at \(p,1\) is \(-e(1+qP/h)\). Hence \(n_V\le n_{\rm CH}\). Branch 1 means equality at finite order. In this branch all proper induced graphs pass the threshold test in both directions.

### 1.1. Signed preliminaries

Put \(v=A^T\mathbf1,\ L=(q/h)F+q^2 A^TA,\ L_0=L-q^2 vv^T/N\). At first threshold failure minimize at threshold one. Capping each weight at \(1/q\) preserves affected zero residuals and can only reduce the gap cost. The minimum is attained and every minimizer is positive by deletion. Write
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad
 Fx=h A^Ty,\quad Y=\sum y_i=V_A(x;1)=1-\delta<1.                 \tag{1}
\]
These follow by differentiation and pairing with \(x\). The graph is strong, since a proper sink component alone would supply the full lower bound. Every vertex has a gap, since otherwise its exits could not reach its predecessors without a triangle.

For a signed direction \(z\) with some nonpositive entry and \(t\ge0\), add \(\rho x\) to \(z\), where \(\rho=\max_i(-z_i/x_i)_+\), and use threshold \(t+\rho\). There is a zero weight. Bound residuals by ordinary squares with added slack \(\rho s\). Expanding using (1) gives
\[
 z^TLz-2tqv^Tz+Nt^2\ge\delta(\rho^2+2\rho t).
\]
At \(t=0\) choose either sign to see \(L\succ0\). Minimizing over \(t\), flipping both signs if necessary, gives \(L_0\succeq0\) on every coordinate hyperplane and strict positivity on mixed signs. If \(a_0=qL^{-1}v,\ S_0=N-qv^Ta_0<0\), the same argument forces \(a_0>0\). Minimizing at \(z_i=0,t=1\) gives \(S_0+(a_0)_i^2/(L^{-1})_{ii}\ge0\). The block inverse and Cauchy imply
\[
 T=-L_0^{-1}\ge0\quad\text{entrywise}.
\]
Indeed \(L_0^{-1}=L^{-1}+a_0 a_0^T/S_0\). In Branch 1 the ordinary failure ensures \(S_0<0\) in each direction. Use \(T'\) for the reverse matrix.

### 1.2. From a dual to separation of whole column cones

Define
\[
 \mathcal G=\begin{pmatrix}A-C&kA\\kA^T&A^T-C\end{pmatrix}.
\]
The strict game requires \(t,z\ge0,\ \mathcal G\binom t z>0\). Separation gives the exact alternative
\[
 x,y\ge0,\quad X+Y=1,\quad \mathcal G^T\binom x y=-\binom u v,
 \quad u,v\ge0,\quad X=\sum x_i,\quad Y=\sum y_i ,                \tag{2}
\]
where these are fresh game letters. After swapping blocks and reversing if necessary \(kX>Y\). Then \(a=(kx-y)/(kX-Y),\ \pi=y/(kX-Y)\) give A31's signed certificate
\(\sum a=1,\ \pi,a+\pi\ge0,\ D=F\pi-A^Ta\ge0,\ a+mA\pi-D\le\mathbf1\).
Conversely use \(x=a+\pi,\ y=k\pi\) and normalize.

For reference, given \(q\mathcal G\binom t z=\binom a b\), set \(U=t+kz,\ V=z+kt\). With \(C^{-1}=J/N-I\),
\[
 U=T[K^TC^{-1}a+\alpha(a+b)],\quad
 V=T'[KC^{-1}b+\alpha(a+b)],\quad
 t=(kV-U)/m,\quad z=(kU-V)/m .                                  \tag{3}
\]
Indeed \(KU=a-\alpha C(U-V),\ K^TV=b+\alpha C(U-V)\). Eliminate \(U,V\) using \(M=I-J/N-\alpha(H+H^T)\) and \(K^TMK=L_0\). This yields \(-MC(U-V)=Ha-H^Tb\), proving (3) and nonsingularity. With \(a=b=\mathbf1\) the vectors \(U,V\) are strictly positive because the argument of \(T\) is \(qA^T\mathbf1/N+(2\alpha-1)\mathbf1>0\), and similarly for \(T'\). One has \(\mathcal G^T\binom V U=\binom{\mathbf1}{\mathbf1}\). This normalizes the transposed witness.

**Theorem.** If the strict game fails in Branch 1, define \(r=(A^T+F)y-(A+F)x\) from (2). Then
\[
 -X\le r_i\le Y,\qquad H^Tr=x+H^Tv,\qquad -Hr=y+Hu.              \tag{4}
\]
For all \(c,d\ge\mathbf1\),
\[
 \boxed{\quad
 \max\{\mathbf1^T(Hc-H^Td)_+,\mathbf1^T(Hc-H^Td)_-\}
 \ge 1+\frac{\lambda^Tu+p^Tv}{e}>1 .\quad}                        \tag{5}
\]
In particular \(\boxed{\|p-\lambda\|_1\le2e}\) suffices for the strict game. This improves the earlier factor \(2e/k\) and includes the endpoint.

**Proof.** The dual equations give \(K^Tx=r-v,\ Ky=-r-u\), proving (4). Bound \(r^T(Hc-H^Td)\) above using its coordinate interval and below by (4). At least one slack is nonzero by nonsingularity. Take \(c=d=\mathbf1\). Equivalently the swapped pair \(t=\lambda,\ z=p\) has margins \(e\mathbf1-(I+A)(p-\lambda),\ e\mathbf1+(I+A^T)(p-\lambda)\). Each row sums a subset of a zero-sum difference. At equality a strictly positive weak input can be perturbed by a small multiple of \(\mathcal G^{-1}\mathbf1\). \(\square\)

There is an exact remainder. Write \(\Delta=p-\lambda,\ D=\|\Delta\|_1/2\), \(w=\mathcal G^{-1}\mathbf1\) and \(B_*=\max_i\{(-w_i)_+/\lambda_i,(-w_{n+i})_+/p_i\}\), using block indices starting at one. Then
\[
\begin{split}
 D={}&e+\lambda^Tu+p^Tv+
 \sum_i x_i[D-\Delta(\{i\}\cup O_i)]+
 \sum_i y_i[D+\Delta(\{i\}\cup I_i)],\\
 &B_*>0,\qquad \lambda^Tu+p^Tv\ge1/B_* .                         \tag{6}
\end{split}
\]
Pair the swapped input with (2), then use \(-w^T(u,v)=1\) in stacked notation. All discarded terms have known signs. The same \(1/B_*\) can replace the slack numerator in the lower bound (5). Furthermore \(a=H^Tr,\ b=-Hr\) solve \(K^Ta+Kb=0\) with \(a,b\ge0,\ (a+b)^Tr=0\). These price restrictions are simultaneous, with one \(r\) for every pair of columns.

### 1.3. Exact subtraction and the missing sign

Take any nonnegative boundary pair \(X,Z\) with \(\mathcal G^T\binom X Z=\binom R S>0\). In particular subtract the normalized dual in (2) from a positive multiple of the output-one witness \((V,U)\) in (3), choosing
\(\beta=\max_i\{x_i/V_i,y_i/U_i\}\).
Then \(X=\beta V-x,\ Z=\beta U-y,\ R=\beta\mathbf1+u,\ S=\beta\mathbf1+v\). Other strictly positive transposed witnesses allow the same operation. Set
\[
 a=(kR-S)/h,\quad b=(kS-R)/h,\quad
 y_0=(kX-Z)/h,\quad y_1=(kZ-X)/h,\qquad T_i=\sum y_i ,
\]
where the last sums are over the entries of the two vectors. Direct elimination gives
\[
 qAZ=Cy_0+a,\quad FZ=hA^Ty_0-S,\qquad
 qA^TX=Cy_1+b,\quad FX=hAy_1-R .
\]
For the common scalar
\[
 D_*=\frac{k^2(X^TR+Z^TS)-k(X^TS+Z^TR)}{h^2}
     =y_0^Ta+(q/h)Z^TS=y_1^Tb+(q/h)X^TR
\]
the ordinary threshold excesses at \(Z,T_0\) and \(X,T_1\) are respectively \(\|a\|^2-D_*,\ \|b\|^2-D_*\). Indeed \(q y_0^TAZ=T_0^2-\|y_0\|^2+y_0^Ta\). In the first orientation, if \(J_Z=\{i:Z_i=0\}\ne\varnothing\), every \(t\le T_0\) therefore gives
\[
\boxed{\begin{split}
 D_*\le{}&\|a\|^2+2t\mathbf1^Ta+Nt^2\\
 &-\|(t\mathbf1+a-y_0)_+\|^2
 -\sum_{i\in J_Z}(y_{0i}-a_i-t)_+^2 .
\end{split}}                                                       \tag{7}
\]
In fact the right side minus \(D_*\) is the **exact** clipped excess on the proper support at threshold \(T_0-t\). The reverse test swaps \(a,y_0,J_Z\) for \(b,y_1,J_X\), and requires \(J_X\ne\varnothing\). There is no presumption that \(T_0,T_1\) are positive. Between consecutive surviving residual breakpoints the scalar minimization is quadratic. In particular if \(\sum a_i\ge-NT_0\) one can take \(t=-\sum a_i/N\), gaining \((\sum a_i)^2/N\) before clipping.

**BARRIER.** A single zero gives only its own proper-support test. The coefficient vectors \(a,b\) need not be positive even at \(R,S>0\), and the two ordinary costs contain nonzero squared terms. The algebra does not give the common zero or exact old equalities used in the zero-diagonal proof. A falsification of (7) for one admissible subtraction suffices to exclude that dual. I have no proof that some subtraction must do so for every strictly positive \(H\).

The zero-diagonal argument has the missing common zero. If \(H_{jj}=0\), normalize \(He_j\) to a probability \(\nu\) on \(Y=D-j\). On \(Y\), \(B_Y\nu=\mathbf1\), so \(V(\nu;1)=1\) and the gradient \(-2\alpha K_Y^T\nu\) vanishes by positivity and validity. Thus \(B_Y^T\nu=\mathbf1\). With zero extension, \(K\nu=b e_j,\ K^T\nu=a e_j\), both coefficients positive by inversion. Pairing \(\mathcal G(\nu,\nu)^T=(b e_j,a e_j)^T\) with a dual forces both dual entries at \(j\) to vanish and both slack vectors to vanish on \(Y\). Subtract the dual from a multiple of \((\nu,\nu)\) to the first old zero. On \(Y\) the two output vectors vanish, so both ordinary excesses are zero and \(T_0,T_1\ge0\) by summing the old row equations. Clipping forces \(y_0,y_1\ge0\), hence a common zero. The new outputs \(R_j,S_j\) are positive. At least one of \((kR_j-S_j)/h,(kS_j-R_j)/h\) is positive. In the first case the new forward residual clips to zero, and increasing the new weight from zero has derivative \(-2q S_j/h<0\) by \(FZ=hA^Ty_0-S\). The other case reverses the argument. The common old zero remains, a contradiction.

### 1.4. A deletion inequality tested against the dual

Suppose now \(H>0\). For any \(0\ne d\ge0\) let \(r=Hd>0,\ \sigma=\sum r_i,\ g=K^Tr,\ v_i=d_i^-\). For a deletion \(i\) and any \(t\le\sigma\) let \(Y_j=r_j+qA_{ji}r_i-t\). Then
\[
\begin{split}
 2\alpha r_i g_i\ \ge\ L_i(d,t):={}&
 (2/h)(r^Td-r_i d_i)-(q^2v_i-1)r_i^2\\
 &+2t(qv_i-1)r_i-(n-2)t^2+
 \sum_{j\ne i}[Y_j^2-(Y_j-d_j)_+^2].                             \tag{8}
\end{split}
\]
To check it, at \(r,\sigma\) the residual with slack \(d\) is \(r\), the excess \(-2r^Td/h\), and the half-gradient \(-(d+kg)/h\). Erase \(i\) and its row, lower the threshold by \(t\), and clip exactly. The resulting excess is the left side minus the right. Since \(K^Tx+Ky=-u-v\) in (2), the **same** dual must satisfy
\[
 \sum_i\frac{y_i}{r_i}\sup_{t\le\sigma}L_i(d,t)
       \le-2\alpha[x^Td+(u+v)^Tr]                                \tag{9}
\]
and the transposed family with \(x,y\) swapped. This allows all individual deletion thresholds to be optimized independently, even for \(d=e_j\). With \(d=e\mathbf1\), equation (2) also gives \(-y^TB^T\Delta=e+p^T(u+v)\) and \(x^TB\Delta=e+\lambda^T(u+v)\).

### 1.5. PROVED · A simultaneous reversal with two clipping errors

Here is a different extremal problem linking the two games. Its minimum order need not be \(n_V\). Suppose weighted CH fails. For \(0\le c\le1,\ x,b\ge0,\ q\sum x_i\ge b\), consider
\[
 \Phi_c=\|r_+\|^2-\|(r-qcx)_+\|^2+(q/h)x^TDx-cb^2,\qquad
 r=b\mathbf1-qAx,\quad D=F+(1-c)I .
\]
At \(c=0\) this is positive on nonzero inputs. At \(c=1\) the pure witness above gives a negative value, and \(qP\ge1\) by its row equations. Choose the least legal order admitting a zero for \(0<c<1\), then the first such \(c\), normalizing \(\sum x_i=1\) for compactness. There are finitely many graphs at this order. The form is nonnegative there by continuity. The face \(b=0\) is positive, as is \(b=q\sum x_i\), where the value is \((q/h)(1+mc)x^TDx\). A zero weight cancels its own row exactly and would give a smaller zero. Thus rescale to \(b=1\) and differentiate in all variables. With
\[
 s=(-r)_+,\quad t=(r-qcx)_+,\quad y=r+s-t,\quad
 Dx=h(A^Ty-ct),\quad \sum y_i=c,
\]
put \(u=x+hy,\ b'=q\sum x_i-1,\ \gamma=1+mc,\ y'=qcx-y\). Then
\[
\begin{split}
 b'\mathbf1-qA^Tu&=y'+s-\gamma t,\quad u+hy'=\gamma x,\\
 Du&=h(Ay'-cs),\qquad \sum y'_i=cb'.                            \tag{10}
\end{split}
\]
Substitute \(F=J-I-A-A^T\) and the two derivative equations. On \(s_i>0\) we have \(y_i=0,\ y'_i=qcu_i\). On \(t_i>0\) we have \(y'_i=0\). Else \(0\le y'_i\le qcu_i\). Thus reverse lower and upper errors are **exactly** \(\gamma t,s\). The reverse derivative equations imply reverse equality by homogeneity. In particular the two probability vectors \(y/c,\ y'/(cb')\) give the decomposition \(qx=y/c+b'y'/(cb')\).

Any A31 certificate from §1.2 with \(D_0=F\pi-A^Ta\) must obey
\[
 \boxed{\ (a-mc\pi)^Tt-a^Ts\ \ge\
 (1-c)(1+qx^T\pi)+D_0^T(qx-y)>0 .\ }                            \tag{11}
\]
Indeed pair \(\mathbf1=qAx+y-s+t\) with \(a\), eliminate \(Fx\), and apply \(a+mA\pi\le\mathbf1+D_0\) against \(y\). In reverse use \(u/b',y'/b',\gamma t/b',s/b'\) in place of \(x,y,s,t\). Thus when both errors vanish the game is strict. With nonzero errors (11) identifies the required signed contribution in whichever direction supplies a certificate. This auxiliary reduction does not assert that its first zero is on a pure minimum.

## 2. PROVED / KILLED · A third deletion direction without the game

Use the balanced deletion \(Y,\nu,j,a,b\) of §1.3. Let \(I_*,O\) be the old predecessors and successors of \(j\). Thus \(a=q\nu(I_*)-1,\ b=q\nu(O)-1\). The two sets are disjoint and no path of length \(1,\ldots,h\) goes from \(O\) to \(I_*\). Put
\[
 U=B_Y^{-1},\quad u=qU\mathbf1_{I_*},\quad u'=qU^T\mathbf1_O,\quad
 c=qu(O),\quad L=\max_i u_i/\nu_i,\quad z=L\nu-u,\quad G=\{i:z_i>0\}.
\]
Use the reverse definitions with primes. The following old restrictions are retained. Multiplication by \(K\) verifies
\[
 H_{YY}=U-u\nu^T/a-\nu(u')^T/b+(c-1)\nu\nu^T/(ab),\qquad
 H_{Yj}=\nu/b,\quad H_{jY}=\nu^T/a .                             \tag{12}
\]
The first block is nonnegative, strictly so off the diagonal. With \(R=L-qz(O)\), \(1+a<R\le L\). Indeed the old \(K\)-scores of \((z,1)\) are \(a\), and the new score \(1+a-R\) must be negative by (12) at an erased old row. The corresponding reverse inequality holds. At three strict expansion on \(O,I_*\) gives \(1+a<2(2-b)/3,\ 1+b<2(2-a)/3\), hence \(a+b<2/5\). The module and expansion arguments are recalled in §5.4.

On \(G\cup\{j\}\) use weights \(w=(z_G,1+\rho)\) and threshold \(B_*=L-t\). Let \(v=t+q\rho,\ g=z(Y\setminus(I_*\cup O))\). For \(t\le L,\ v\ge t-q\), T34 (28) is the nonnegativity of the separable expression below. It equals \(h\) times the clipped excess.
\[
\begin{split}
 E={}&qz^TF_Yz+2qg\\
 &+h\sum_{i\in G\cap I_*}(z_i-v)_+^2+2gv\\
 &+h\sum_{i\in G\setminus I_*}(z_i-t)_+^2+h(R-t)_+^2-h(L-t)^2-2gt . \tag{13}
\end{split}
\]
This follows from \(B_Yz=L\mathbf1-q\mathbf1_{I_*}\). For a fixed \(t\) clamp a minimizing \(v\) to the allowed half-line. Each resulting piece is quadratic.

**New test.** Restrict \(A,F\) to the surviving labels. Set \(r=B_*\mathbf1-qAw\). For any \(f\ge0,\ l\ge0\) put
\[
 d=l\mathbf1-qAf,\quad D=h r_+^Td+qw^TFf-hB_*l,\quad
 Q=h\|d\|^2+q f^TFf-hl^2 .
\]
Then for every point of (13)
\[
 \boxed{\quad Q\ge0,\qquad EQ\ge (D_-)^2.\quad}                   \tag{14}
\]
Indeed along \((w+\tau f,B_*+\tau l)\), \(\tau\ge0\), the excess times \(h\) is at most \(E+2\tau D+\tau^2 Q\) by the scalar inequality \((r+v)_+^2\le r_+^2+2r_+v+v^2\). The support stays proper. The exact clipped excess may be tested in addition. Particularly useful are individual coordinates at \(l=0\) and \(f=(\nu_G,0),l=1\). In the latter direction the old \(d_i\) are \(\nu_i+q(A_Y\nu_{Y\setminus G})_i\) with zero extension. The new entry is \(-b+q\nu(O\setminus G)\). The erased mass enters explicitly. Apply the whole family after transposition as well.

**KILLED · Implication from (13) and the mass bound alone.** In the interval \(C_{13}^{1,\ldots,4}\) at three use
\[
 I_*=\{0,2,3,8,12\},\qquad O=\{1,4,7,10,11\},\qquad a=b=2/13 .
\]
Even dropping the coupling \(v\ge t-3\), the minima in (13) are \(1860062535/2520926018\) and \(35542959408/8823241063\) respectively. The lab checks the breakpoints and the stationary point of every convex piece, as well as T29 (19) in both directions. At the forward minimizer
\[
 (t,v)=(13575/142012,16596/35503)
\]
take the surviving-law direction above and \(\tau=859827/142012\). The exact clipped excess is
\(-2024460906147/262176305872\).
This example violates separation via \(1\to2\), and \(\min H=-1833/5462\). **OPEN.** It separates the deletion tests only. Compatibility of (12)–(14) with every legal heavy-pair condition is unresolved.

## 3. PROVED · Branch 2 cannot be arbitrarily sparse

Assume \(n=n_V<n_{\rm CH}\), and take the capped minimizer (1). Weighted CH holds on every induced set in both directions. Write
\[
 t=qx,\quad W=\sum t_i,\quad b=W-1,\quad U_s=\sum s_i,\quad
 D=\max d_i^+,\quad d_0=\min d_i^+,\quad v_i=d_i^-,\quad m=qh .
\]
All degrees are positive. For a vector \(z\), \(z(S)\) denotes its sum on \(S\).

### 3.1. Local deletions and mass bounds

Erasing label \(i\), including its row, cancels the first-order term by (1). With actual clipping, and alternatively with the old added slack \(s\) and optimized threshold, this gives
\[
 \delta+y_i^2\le\sum_{j\to i}(t_i-s_j)_+^2,\qquad
 \delta+y_i^2+(t_iv_i-\delta-y_i)^2/(n-2)\le t_i^2v_i.           \tag{15}
\]
In the second calculation lower threshold one by \((t_iv_i-\delta-y_i)/(n-2)\le1\). Divide by \(t_i\), sum, and use Cauchy. In the first calculation the contribution of a row with \(0<s_j<1\) is at most \((1-s_j)^2\), by convexity of \((t-s_j)_+^2/t\) on \([0,1]\) at fixed sum \(1+s_j\), filling one coordinate to one. For larger slack it is zero. Thus
\[
\begin{split}
 \delta n^2+Y^2&\le W\left[N+\delta-\sum_j(1-(1-s_j)_+^2)\right],\\
 \delta n^2+NY^2+2YU_s+U_s^2/(n-2)&\le W(N+\delta+U_s).           \tag{16}
\end{split}
\]
Here \(\sum t_iv_i=N+\delta+U_s\).

We will need both ends of the mass interval
\[
 \boxed{\quad k-\frac{Y}{kd_0}<W<
       \frac{q[1+(q+1)hY]}k\le W_*:=\frac{q[1+(q+1)h]}k .\quad}    \tag{17}
\]
For the upper bound each \(T_i=I_i\cap\{y>0\}\) is nonempty since \(Ft=mA^Ty>0\). Reverse CH there gives \(j\in T_i\) with \(y_j+qy(I_j\cap T_i)\le y(T_i)\). Triangle exclusion gives \(O_i\subseteq(O_j\setminus\{i\})\cup F_j\). Thus \(s_i-y_i\le-t_i-y_j+m y(I_j)\). Using \(y(I_j)\le Y-y(T_i)-y_i+(y(T_i)-y_j)/q\) gives
\[
 s_i+t_i+k(Fx)_i+(m-1)y_i+(h+1)y_j\le mY .
\]
In \(W=t_i+1-y_i+s_i+q(Fx)_i+t(I_i)\) choose \(i\) by reverse CH with \(t(I_i)\le(W-t_i)/q\), and use \((Fx)_i\le hY\). In particular \(\sigma:=\max s_i\le mY\).

For the lower bound rewrite stationarity as
\[
 D_i:=t_i+t(I_i)+m y(I_i)=b+y_i-s_i .                           \tag{18}
\]
Every \(i\to j\) gives \(t_i+m y_i\le b+y_j\). Average over \(j\in O_i\) and use forward CH to choose \(i\) with \(y_i\ge1-W/q+t_i/q\). This gives \(k(k-W)+kt_i\le Y/d_0\), as required. In particular \(b>0\).

### 3.2. The maximum slack gives a cubic inequality

Define
\[
 B_c=\frac{(D+1)W+mDY}{b},\qquad
 B_0=D+1+\frac{(m+1)D+1}{h-1/(kd_0)} .
\]
Then \(B_c<B_0\) and \(\sum_i D_i\le bB_c\) by counting arcs. We claim
\[
 \boxed{\quad (n-B_c)^3<m^2 B_c^3 n,\qquad
    n>B_c\ \Longrightarrow\ n\delta<\frac{W^2 B_c}{n-B_c} .\quad} \tag{19}
\]
Consequently \(n\le\max(2B_0,\sqrt{8}\,m B_0^{3/2})\). This holds for irregular graphs and without choosing a deepest example. It excludes outregular hosts with \(N-qd\) larger than this bound minus \(1+qd\).

**Proof.** Only \(n>B_c\) needs proof. By (18) \(\sigma>0\). Choose \(i\) attaining it and put \(a=b-\sigma>0\). All \(D_\ell\ge a\), so \(na\le bB_c\). Choose any \(j\in T_i\). Comparing the exits of \(i,j\) as in (17) gives
\[
 m y(I_j)\ge\sigma+t_i+y_j>\sigma,\qquad t(I_j)\le a .
\]
Indeed \(I_j\) misses \(O_i\) by triangle exclusion and \(t(O_i)=1+\sigma\). For \(r\in I_j\), \(t_r\le a\). In (15) only rows in \(C_a=\{\ell:s_\ell<a\}\) can contribute. Those rows have \(D_\ell>\sigma\) by (18), so \(|C_a|<bB_c/\sigma\). Summing \(y_r\le t_r\sqrt{|C_a|}\) gives
\(\sigma^3<m^2a^2 bB_c\). Insert \(a\le bB_c/n\) and \(\sigma\ge b(1-B_c/n)\). Finally a minimum \(t_r\le W/n\) is also at most \(a\), since \(t_i\le a\). At that row (15) gives the second inequality. \(\square\)

There is also a concentration constraint. For \(0<\varepsilon<b\), rows in \(S=\{i:s_i\ge b-\varepsilon\}\) miss at most \(\varepsilon\) of the total \(t\)-mass including themselves. Applying CH inside \(S\) gives \(t(S)\le q\varepsilon/k\), while \(|S^c|\le bB_c/\varepsilon\) by (18). Thus order much larger than \(D\) would require nearly all rows to carry nearly maximal slack while most of the mass sits elsewhere.

### 3.3. Linear order bound on the ordinary negative face

Suppose \(S_0<0\) in this orientation. Let \(x_0=a_0>0,\ t_0=qx_0,\ W_0=\sum t_{0i},\ r=\mathbf1-At_0,\ \delta_0=-S_0,\ R=\sum(r_i)_-\). Then \(Ft_0=mA^Tr,\ \sum r_i=1-\delta_0>0\), by the ordinary normal equations and the ordinary value. Clipping immediately gives
\[
 \delta_0+\|r_-\|^2\le\delta,\qquad R^2\le n\delta .
\]
Thus the squared negative norm is \(O_q(1/n)\) even with no restriction on \(D/N\). The constant follows from (16)–(17).

On \(i\to j\), the signed version of (18) gives \(t_{0i}+m r_i\le W_0-1+r_j+mR\). Use \(\sum(r_i)_+\le1+R\) in the same averaging argument. Also sum \(Ft_0=mA^Tr\), using \(v^Tt_0=N+\delta_0\). We get
\[
 k(k-W_0)<(1+R)/d_0+mR,\qquad
 (N-D)W_0\le N+\delta_0+mD(1+R).                                \tag{20}
\]
Put \(r_*=(kh-1)/(2(m+1)),\ \epsilon=(kh-1)/(2k)\), both positive. If \(R\le r_*\) then \(W_0>1+\epsilon\). Otherwise use (19). Hence at least one of
\[
 \boxed{\quad N-D<\frac{1+[1+m(1+r_*)]D}{\epsilon},
 \qquad n<B_0(1+W_*^2/r_*^2)\quad}                               \tag{21}
\]
must hold. This proves \(n=O_q(D)\) on this face. For outdegree \(d\), \(W_0=[n+(md-1)(1-\delta_0)]/(N-d)\le(N+md)/(N-d)\). Whenever
\[
 \kappa=\frac{[k(k-(N+md)/(N-d))-1/d]_+}{m+1/d}>0
\]
use \(R>\kappa\) and replace \(r_*\) by \(\kappa\) in the second bound of (21), unconditionally in that range.

### 3.4. Reverse tests that retain the row locations

Set \(u=x+hy,\ Z=\sum u_i,\ L'=(q/h)F+q^2AA^T\). Equations (1), (18) imply
\[
 b\mathbf1-qA^Tu=t-y+s,\qquad
 L'u=q[bA\mathbf1-\delta\mathbf1-s-As].
\]
The reverse **ordinary** excess at \(u,b\) is \(\|s\|^2-\delta(1+mY)\). This follows by substituting \(u^TFu=x^TFx+h^2(Y^2-\|y\|^2)\) and expanding, using \(Ft=mA^Ty\). The same identities hold with signed \(r\) on the ordinary face and \(s=0\). If \(x_0+hr\ge0\), reverse clipping and threshold optimization are then available. Positivity of this vector is not automatic.

**PROVED · Erase every inactive row.** Let \(J_0=\{i:y_i=0\}\ne\varnothing,\ T=J_0^c,\ z=t_{J_0}\) extended by zero, \(z_0=\sum z_i,\ g=A^Tz\). The resulting test contains no explicit slack.
\[
\begin{split}
 E_T={}&-\delta(1+mY-2z_0)+z^TFz/m+\|g\|^2-\|(z+g)_{J_0}\|^2,\\
 0\le{}&E_T-2r[\delta-z_0+g(T)]+(|T|-1)r^2
                  -\sum_{i\in T}(y_i-t_i-g_i+r)_+^2\qquad(r\le b). \tag{22}
\end{split}
\]
Use \(u-z/q\) on \(T\), threshold \(b-r\). Before erasing the rows, the linear change at \(r=0\) in the ordinary form is \(2z^T(\delta\mathbf1+s+As)\). Subtracting \(\|(z+g+s)_{J_0}\|^2\) cancels every slack term including \(\|s\|^2\). The sum of surviving residuals minus \(b\) is \(\delta-z_0+g(T)\). This proves (22) by proper validity. In particular
\[
 0\le E_T\le-\delta(1+mY-2z_0)+(D+1/m)z_0^2-(1+1/m)\|z\|^2
\]
by \(\|g\|_\infty\le z_0,\ \sum g_i\le Dz_0\).

**PROVED · A family strengthening the deepest squeeze.** Now take the largest deficit at this least order over all graphs and both orientations. Suppose the chosen graph is outregular of degree \(d\). Write
\[
 c=v-d\mathbf1,\quad g_0=N-2d,\quad T_0=g_0+md^2,\quad
 \Delta=(N-qd)(N+hd).
\]
Then \(N\ge qd\) by CH. Summing the equations gives
\[
 W=\frac{n+(md-1)Y+U_s}{N-d},\qquad
 q(N-d)c^Tx=\Delta+T_0\delta+g_0 U_s.
\]
In particular (17) forces
\(U_s>hN-(m+k)d+(md-1)\delta-(N-d)Y/(kd)\).
Put
\[
\begin{split}
 H'&=L'-q^2d^2 J/(N+\delta),\qquad
 \beta=((d+\delta)U_s-q\delta c^Tx)/(N+\delta),\\
 D_*&=(N+\delta)\|s\|^2-U_s^2-
        \frac{\delta}{N-d}[qZ(\Delta+T_0\delta)+qU_s c^Tx].
\end{split}
\]
Then for every \(z\ge0\),
\[
\begin{split}
 D_*\,z^TH'z&\ge q^2(N+\delta)[z^T(s+As-\beta\mathbf1)]_+^2,\\
 D_*&\ge(N+\delta)
 \left\|\left(y-t-s+\frac{\delta+U_s+b\delta}{N+\delta}\mathbf1\right)_+\right\|^2 . \tag{23}
\end{split}
\]
Indeed the reverse ordinary form minus \(Y\) times threshold squared is nonnegative for all nonnegative inputs by depth. Optimizing threshold gives copositivity of \(H'\). Using \(qdZ=Nb-\delta-U_s\), \(q(u+A^Tu)^Ts=bU_s-\|s\|^2\) and the summed identities gives
\(H'u=q(\beta\mathbf1-s-As),\ (N+\delta)u^TH'u=D_*\).
Apply copositivity to \(u+\tau z,\ \tau\ge0\), then clip at the optimized threshold \(qdZ/(N+\delta)\) for \(u\). This proves both inequalities. Consequently \(s\ne0\), and equality \(D_*=0\) requires \((I+A)s=\beta\mathbf1\) by \(u>0\). Since \(s\) has both positive and zero entries, this requires eigenvalue \(-1\) of \(A\).

**BARRIER · The two scalar sides alone are compatible at unbounded separation.** Take \(q=3,\ d\ge4,\ N=4d,\ \delta=d^{-4},\ U_s=1/d\) on a single slack coordinate. Define \(Y,W,Z,c^Tx\) by the summed identities, \(Z=W/3+Y\). Both (16), both ends of (17), \(s_{\max}\le3Y,\ \|s\|^2\le3YU_s\) and \(D_*>0\) hold for the entire ray. The lab certifies the inequalities by clearing denominators after \(d=4+z\) and checking nonnegative coefficients and positive constants. In particular a growing \(\Delta\) need not overcome arbitrarily small \(\delta\).

This is a scalar witness only. In addition to (22)–(23), actual graphs still require the simultaneous price tests. For clarity, for \(f=Kx\), (1) gives \(K^Tu+k f=h(\delta\mathbf1+s)\). Thus probabilities \(\eta,w\) with \(K^T\eta\le0,\ Kw\le0\) satisfy \(\eta^Tf\le0,\ k w^Tf\ge h(\delta+w^Ts)\). Such probabilities exist by separation and CH. When \(K\) is invertible, T34 (19) additionally requires for every one-sign \(g\) and \(\rho\ge0\)
\[
 g^TMg+N(\rho-qv^THg/N)^2
 \ge\sum_{i\in J_0}(q(AHg)_i-\rho)_+^2 .
\]
The scalar ray asserts no such graph-level feasibility. **OPEN.** Neither the dense outregular case nor all \(S_0<0\) cases have been excluded.

### 3.5. PROVED · A rank bound for the rows with zero slack

On the given first failing graph choose a minimizing \(x\) maximizing the number of rows in \(E=\{i:s_i=0\}\), including zero residual contacts. All minimizers are positive. In fact every such point is automatically capped, since each label has a positive-residual predecessor by the gap condition and (1). For any \(0\ne z\in\mathbb R^n\),
\[
 \boxed{\quad A_{E,:}z=c\mathbf1\quad\Longrightarrow\quad
                     z^TFz>mYc^2 .\quad}                         \tag{23a}
\]
Vary weights and threshold by \((\tau z,\tau qc)\). All residuals on \(E\) stay fixed and the other rows remain clipped initially. The excess over \(Y\) times threshold squared is nonnegative by minimality and homogeneity, with zero constant and linear coefficients. Its quadratic coefficient is \((q/h)z^TFz-q^2Yc^2\). If this vanishes, move in the sign decreasing some weight to the first zero weight, zero threshold or new row contact. This event occurs in finite distance. A zero threshold cannot retain the positive residuals. A zero weight violates proper validity since \(Y<1\). A new contact gives a minimizer after rescaling with larger \(E\). This proves strictness.

Subtract a fixed row of \(A_{E,:}\) from all the others to form the difference matrix \(R_E\). Denote by \(n_{\le0}(F)\) the number of nonpositive eigenvalues counting multiplicities. By dimension and (18),
\[
 n_{\le0}(F)\le\operatorname{rank}R_E\le |E|-1\le B_c-1 .
\]
Indeed \(F\) is positive definite on the kernel by (23a), and each row of \(E\) contributes at least \(b\) to \(\sum D_i\). In particular any induced **disjoint union of undirected cliques** contains at most \(|E|\) labels. On the centered subspace supported there the gap form is minus the sum of the squared clique totals. Independent sets are a special case. If the underlying graph has chromatic number \(\chi\), we obtain \(n\le\chi B_c<\chi B_0\). Thus the linear order bound extends to every bounded-chromatic family even with slack and without an ordinary failure. This rank test concerns a maximizer of the contact count. Applying it to a prescribed minimizer without that qualification could lose strictness.

## 4. PROVED · Every negative local cut needs many four-cycle returns

Here \(q=3\). Rates satisfy \(0\le L\le I/3+A,\ Lp=\mathbf1/3,\ p>0,\ P=\sum p_i\). Use the actual positive off-diagonal support for \(A,O_i,I_i,F_i\). We require no directed triangles or opposite arcs. For \(i\in X\) let \(T_i=O_i\cap X,\ t_i=p(T_i),\ E_i=O_i\setminus X\). A terminal has \(T_i=\varnothing\). In a local-sink cut choose any sink \(\sigma i\) of each nonempty \(T_i\). The claim concerns
\[
 C(X)=\sum_{i\in X}p_iw_i,\qquad w_i=P-1/3-(L^Tp)_i-(Lp_X)_i .
\]
The vector \(p_X\) is zero outside \(X\). These are the signed budgets augmented by outgoing capacity across the cut. We impose neither \(P\ge1\) nor proper CH.

**Theorem.** If \(X\) is acyclic, or even if \(X\) contains no directed four-cycle, then \(C(X)\ge0\) for local-sink cuts. More generally one selector without a four-cycle of the form
\[
 i\longrightarrow j=\sigma i\longrightarrow k\in T_j
 \longrightarrow \sigma k\longrightarrow i                       \tag{24}
\]
suffices. For **every** selector on a negative cut some single head has a weighted excess of such returns quantified in (30) below, with at least two distinct children involved.

### 4.1. The available gap mass

Write \(D=I/3+A-L,\ \delta_i=(Dp)_i,\ \delta_i^X=(Dp_X)_i,\ \epsilon_i=(D^Tp)_i\). Then
\[
\begin{split}
 w_i&=p(F_i)-t_i+\delta_i+\delta_i^X+\epsilon_i,\\
 3w_i&=p_i-p_j+3Q_i\qquad(j=\sigma i),\\
 Q_i&=p((F_i\cap X)\setminus O_j)+p(E_i)+p(F_i\setminus X)-p(E_j)
                +\delta_j+\delta_i^X+\epsilon_i\ge0 .              \tag{25}
\end{split}
\]
Subtract \(p(O_i)=(1-p_i)/3+\delta_i\) and the corresponding equation for \(j\). Here \(O_j\) misses \(I_i,\{i\},T_i\) by girth and the sink condition, so the exterior difference is nonnegative.

Assume \(C(X)<0\). Writing \(s=p(X)\), the cut equals \(s(P-1)+2\,{\rm out}-{\rm in}\), with capacities \(p_iL_{ij}p_j\). Since \({\rm in}\le(P-s)/3\), \(C(X)\ge s(s-1)+(s-1/3)(P-s)\), so \(s<1\). Every \(i\in X\) has an exit, since otherwise its diagonal would require \(p_i\ge1\). Some row in \(O_i\) spends at most \(p(O_i)/2\) internally by mass-weighted averaging over ordered pairs, including the diagonal cap. Its other exits are gaps of \(i\). Hence \(p(F_i)\ge(1+p_i)/6-\delta_i/2\), so
\[
 3w_i\ge(1+p_i)/2-3t_i .                                         \tag{26}
\]

The proposed alternative \(i\to k\) for \(k\in T_{\sigma i}\) is impossible. It would leave the selected sink with an exit in \(T_i\). Also \(k\to i\) would close a triangle. Thus \(i\) is always a gap of \(k\). It counts in \(Q_k\) unless \(k\) is nonterminal and \(\sigma k\to i\), precisely (24).

For each nonterminal \(i\) call \(k\in T_{\sigma i}\) usable if \(k\) is terminal or \(\sigma k\) does not hit \(i\). Let \(e_i\) be their total mass, zero for terminal \(i\). Write \(X_k\) for the total mass of rows \(i\) for which \(k\) is usable. Transfer one unit per product of masses by setting
\[
 b_i=3w_i-X_i+e_i,\qquad \sum_{i\in X}p_i b_i=3C(X).
\]
For nonterminal \(i\), \(Q_i\ge X_i+\delta_i^X\). Thus
\[
 b_i\ge p_i-p_{\sigma i}+2X_i+e_i,\qquad
 b_i\ge(1+2p_i-7t_i)/3 .                                         \tag{27}
\]
For the second bound mix one third of \(3w_i\ge p_i-t_i+3X_i\) with two thirds of (26). At a terminal \(3w_i\ge3X_i\), so \(b_i\ge(1+p_i)/3>p_i/2\).

### 4.2. A bound for a whole colliding fiber

Mark rows with \(b_i<p_i/2\). For each head \(j\) let \(S\) be its marked children, \(v=p(S)\), and write \(p=p_j\) locally. If \(v>0\) define
\[
 D_j=\sum_{i\in S}p_i(p_i/2-b_i),\qquad
 E=\frac{\sum_{i\in S}p_i(e_i+2X_i)}v .
\]
Since \(3C=\sum_j p_j\max(p_j/2,b_j)-\sum_j D_j\), some head satisfies
\[
 D_j>p\max(p/2,b_j).                                              \tag{28}
\]
Fix this head. For \(i\in S\) put \(m_i=p(O_i\cap S),\ f_i=p(F_i\cap S),\ u=1/3-p\). Gaps in \(S\) contribute to \(Q_i\) because every sibling hits \(j\). They are disjoint from the rows counted in \(X_i\), since that would require \(j\to i\). Also \(\delta_i^X\ge(m_i+p_i/3-u)_+\) by the total row rate. Therefore
\[
 W_i=p_i/6+f_i+(m_i+p_i/3-u)_+,\qquad
 D_j\le v(p-E)-3\sum_{i\in S}p_i W_i .
\]
Dropping the positive-part operation and counting each pair at least once gives \(D_j\le v(1-2p-E)-3v^2/2\le(1-2p)_+^2/6\). Thus (28) forces \(p<1/3\). Also
\(D_j\le\frac12\sum_{i\in S}(p-e_i-2X_i)_+^2\) by completing squares. In particular at least two distinct marked children have \(e_i+2X_i<p\).

**Layer bound.** For \(d_i=p_i/2+p(I_i\cap S)\), one has \(W_i\ge v-u-d_i\). Among rows with \(W_i\le t\), minimize \(d'_i\) defined by counting only predecessors in this low set, retaining \(p_i/2\). If none precede the minimizer then \(d'_i=p_i/2\le3t\). Otherwise average over those predecessors \(A_i\) to find one with its half mass plus its predecessors in \(A_i\) at most \(p(A_i)/2\). All its other low predecessors are gaps of \(i\) by triangle exclusion. Thus \(d'_i\le(d'_i-p_i/2)/2+f_i\), giving \(d'_i\le2t\). Consequently the high set has mass at least \(v-u-4t\), also true if the low set is empty. Integrating over \(t\ge0\) gives
\[
 \sum p_i W_i\ge(v-u)_+^2/8,\qquad
 3D_j\le(1-3p)r+2r^2,\qquad r=(p-E)_+ .                          \tag{29}
\]
The second estimate maximizes \(vr-3(v-u)_+^2/8\) over \(v\ge0\).

A terminal head is impossible since the last expression is at most \(p(1-p)\), whereas \(3pb_j\ge p(1+p)\). For any other head suppose \(E\ge2t_j/3\). Replace \(r\) by \((p-2t_j/3)_+\). The upper bound for \(3D_j\) is decreasing and convex in \(t_j\). Compare it with \(p\max(3p/2,1+2p-7t_j)\) from (27)–(28). It suffices to check zero and the breakpoint \(t_*=(1+p/2)/7\), followed by monotonicity. At zero the difference is \(-3p^2\). At the breakpoint, if \(r>0\), substitute \(r=(20p-2)/21\). The difference times 882 is \(-2243p^2+772p-68<0\) by negative discriminant. This contradicts (28).

In conclusion, for the **same** colliding fiber,
\[
 \boxed{\quad
 \frac1v\sum_{i\in S}p_i
   \sum_{\substack{k\in T_j,\ T_k\ne\varnothing\\ \sigma k\to i}}p_k
 >\frac{t_j}{3}+\frac2v\sum_{i\in S}p_i X_i .\quad}              \tag{30}
\]
This proves the theorem. The assertion about two children concerns the debt in (28). The return mass itself can be concentrated. In particular one selection with at most a third of \(t_{\sigma i}\) returning for every \(i\) suffices at arbitrary branching, period and loss. No row-by-row optimization of \(\sigma\) was required.

### 4.3. KILLED · The three previous obstructions can coexist at unbounded order

For each \(r\ge1\) let \(n=3r+1\), and start with \(C_n^{1,\ldots,r}\) (arcs of the indicated forward steps modulo \(n\)). Replace cell \(0\) by a directed four-cycle labeled \(0,1,2,3\) internally and cell \(j=2r\) by two independent copies. Joins follow the base. This is a binary graph of order \(n+4\). Omit just internal label \(0\) of the four-cycle from \(X\). Use \(L=I/3+A\).

The graph and every induced subgraph pass weighted CH both ways. Here is a direct verification for the base. A minimum failing support would have a positive equalizing law by the inverse argument in §1. In cyclic order of the occupied sites the last reached site, including oneself, is nondecreasing on the lift to integers. Two successive occupied tails cannot have the same last reached site, since the earlier closed score would be strictly larger. Thus each endpoint advances exactly one occupied site, by periodicity. All rows reach the same number \(d\) of next sites, so the equalizing law is constant by invertibility of \(I+3A\). On \(l\) sites a strict failure needs \(3d\ge l\), which gives a closed walk of length at most three by composing steps in \([1,d]\). The reverse is another interval. Substitution preserves the property by choosing a good outer cell with its total mass and then a good inner row. Girth follows by projecting crossing walks.

For explicit masses enumerate cells by \(j-tr\bmod n,\ 0\le t<n\). Define
\[
 z_t=\frac{(-1/2)^t}{2(1-(-1/2)^n)},\qquad
 g_t=t/n+[t=0]-z_t-1/2-1/(6n)+1/n^2,\qquad
 c=\frac{1/n}{2-g_0}.
\]
Give cell \(t\) total mass \(1/n+c g_t\), split equally. All masses are positive since \(|g_t|<1,\ 0<c<1/n\), directly from \(|z_t|\le8/(15\cdot2^t)\) and \(n\ge4\).

For verification write \(B\) for the base matrix and \(S\) for the row shift by \(r\). Then \((I+S+S^2)A=J-I\), as the shifted exit intervals partition the other labels. On centered vectors
\[
 B=(S-I)(S+2I)/(I+S+S^2),\qquad
 B^{-1}=I+(S-I)^\dagger-(S+2I)^{-1}
\]
where the dagger inverts on that subspace. On constants \(B=nI\). The geometric series gives \((S+2I)^{-1}e_j=z\), and first differences of \(t/n\) invert \(S-I\) on \(e_j-\mathbf1/n\). Restoring the mean gives \(g=B^{-1}e_j\). Substituting \(S^{-1}\) for \(S\) yields \(B^Tg=-2e_j+3z+2\mathbf1/n\). The independent pair halves its cell's diagonal score, a reduction of \(c\) by definition. The four-cycle has unchanged internal score per unit cell mass. Hence the expanded law has \(Bp=\mathbf1\) for the expanded matrix, \(P=1+c/n\), and full-cut margins
\[
 \bar w_t=c(1/(3n)+[t=0]-z_t).
\]
Omitting the one label adds its mass \(a=(1/n+c g_2)/4\) to each predecessor's margin.

Every selected successor is in the last reachable outer cell. Earlier exits hit that cell. At the partial cycle the unique sink is label \(3\), and at the independent pair either copy works. Thus no vertices are terminal and every selector cycle visits each outer cell once. Its loss is
\[
 \xi=\sum_C w_i=c+(r+1)a>\tfrac14\min_C p_i ,
\]
since it contains label \(3\), and precisely \(r\) predecessor cells and that label see the omission. The two labels \(1,2\) in the partial cycle have \(\bar w_2<0\) and both must choose the singleton cell \(r\), whose margin satisfies \(0<\bar w_1<1/9\). These signs follow immediately from \(z_1<0,\ z_2>1/(3n)\). So every selector collides at a weak head with two genuinely negative children. Nevertheless
\[
 C(X)=P(P-1)-a\bar w_2+a(P-2/3-a/3-\bar w_2)>0,\qquad C(X)=O(1/n).
\]
Indeed the last factor in parentheses is the omitted label's incoming mass. For \(r=1\) the value is \(5505/103684\). This family tests the old three conditions simultaneously. It does not witness (30) or a negative cut.

**OPEN.** The remaining local case requires both the previous obstructions and (30) for each selector. A cut with a sinkless \(T_i\) is outside the argument.

## 5. PROVED / KILLED · Four-cliques and tight laws at three

Here the graph is legal at \(q=3\) and \(K_4\)-free refers to the underlying undirected graph. Tight means \(p>0,\ Bp=\mathbf1,\ \sum p_i=1\). Balanced means \(B^Tp=\mathbf1\) also. A directed module has uniform incidence in each direction to every outsider. Prime excludes proper nonsingleton modules. Saturated means no extra arc is legal.

### 5.1. The substitution check

For a substitution with inner graphs \(G_i\) the underlying clique number is
\[
 \max_{S\ {\rm outer\ clique}}\ \sum_{i\in S}\omega(G_i).
\]
Indeed a clique projects to a clique, and complete joins attain the displayed bound. In \(C_4[C_4]\) two consecutive labels in each of two consecutive cells give a transitive four-clique. There are \(4\cdot4^2=64\) four-cliques. The graph is regular of degree five with uniform law \(1/16\).

**KILLED · Every nontrivial substitution creates a four-clique.** Expand only one cell of \(C_4\) by \(C_4\), or two opposite cells. Both graphs are saturated, irregular, balanced tight and \(K_4\)-free, of orders seven and ten. Use mass \(1/16\) per expanded label and \(1/4\) per singleton. Opposite outer cells have two-step paths in both directions, as do opposite inner labels, proving saturation. The expanded cells are modules. Thus primeness matters. In general adjacent expansions both containing an edge suffice to force a four-clique. A single expansion with an edge also suffices if the outer vertex lies in a triangle.

### 5.2. Propagation along transitive triples, with or without balance

Write \(g=B^Tp-\mathbf1,\ U_{ij}=O_i\cap O_j,\ V_{ij}=I_i\cap I_j,\ E_{ij}=F_j\setminus I_i\). For an arc set
\[
\begin{split}
 D_{ij}&=p_j-p_i+3[p(U_{ij})-p(E_{ij})]\\
       &=2(p_j-p_i)+3[p(U_{ij})-p(V_{ij})]+g_i+g_j,\\
 \sum_{i\to j}p_ip_jD_{ij}&=\tfrac13\sum_i p_i g_i^2 .             \tag{31}
\end{split}
\]
Use \(p(I_i)=(1-p_i+g_i)/3,\ p(F_i)=(1-p_i-g_i)/3\) and \(p(E_{ij})=p(F_j)-p(I_i)+p(V_{ij})\). In the sum, common exits and common predecessors count the same weighted triples. Substitute the row masses and use \(\sum p_i g_i=0\).

For **every** transitive triple \(i\to j\to k,\ i\to k\),
\[
 \boxed{\qquad D_{ij}\le p_k-p_i\le D_{jk}-g_i-g_j-g_k .\qquad}    \tag{32}
\]
Indeed \(U_{ij}\) and \(V_{jk}\) are independent by four-clique exclusion. Triangle exclusion then gives the two containments
\[
 O_k\subseteq(O_j\setminus U_{ij})\sqcup E_{ij},\qquad
 I_i\subseteq(I_j\setminus V_{jk})\sqcup(F_j\setminus O_k).
\]
Taking masses gives (32), using \(p(F_j\setminus O_k)=p(F_j)-p(O_k)+p(U_{jk})\). Equality in a bound is equality of the corresponding sets.

Call an arc \(b\to c\) clean if \(U_{bc}=\varnothing\). If \(a\in V_{bc}\), (32) implies
\[
 p_c\ge 2p_b-p_a+3p(V_{bc})+g_a\ge2(p_a+p_b)+g_a,\qquad
 p_a\ge p_b+3p(E_{bc})+g_a+g_b+g_c .                              \tag{33}
\]
For the second inequality use the first expression for \(D_{bc}\) in (31). These are constraints on **each** common predecessor.

**Unbalanced consequence.** If \(g\ne0\) then (31) gives a positive \(D\). Either a triple has \(g_i+g_j+g_k<0\), or positive \(D\) propagates along every continuation \(i\to j\to k,\ i\to k\). In the latter case each two-step continuation increases mass strictly by (32), so a clean arc is reached. If it has a common predecessor then (33) holds. If it has none then \(0<D_{bc}\le p_c-p_b\) and (31) gives \(g_b+g_c\le-(p_c-p_b)<0\). This alternative applies separately to the left law on reversal. It explains the role of **local signed sums** even when the global squared imbalance in T34 (15) is small. It does not force balance.

### 5.3. PROVED · Balanced rigidity through mass ratio four

**Theorem.** A prime saturated balanced tight \(K_4\)-free graph at three of order greater than one with \(\max p_i\le4\min p_i\) is \(C_4\) or \(C_7^{1,2}\). Equivalently any other such prime graph must have mass ratio strictly greater than four. The order-one graph is separately tight.

**Proof, first step.** Suppose \(D\) is not identically zero. By (31) some arc has \(D>0\). By (32) continue it until a clean \(b\to c\) with \(D_{bc}>0\) is reached. A clean arc with no common predecessor has \(D_{bc}=2(p_c-p_b)\le p_c-p_b\), impossible here. Write \(a\in V_{bc}\), and \(m_0=\min p_i\). The assumed ratio and (33) force
\[
 p_a=p_b=m_0,\quad p_c=4m_0,\quad V_{bc}=\{a\},\quad
 I_a=(I_b\setminus\{a\})\sqcup(F_b\setminus O_c).
\]
Indeed all inequalities used for that triple are equalities on the predecessor side. Set \(s=(1-m_0)/3,\ \mu=s-m_0=(1-4m_0)/3\). Since \(O_c\subset F_b\), the difference is a single vertex \(d\) of mass \(m_0\). Put \(X=I_b\setminus\{a\}\), \(Y=O_b\setminus\{c\}\). We have
\[
 p(X)=\mu,\quad p(Y)=\mu-3m_0,\quad I_a=X\sqcup\{d\},\quad
 I_c=\{a,b,d\}\sqcup Y,\qquad F_c=X .
\]
For \(I_c\) the displayed set contains every possible predecessor and has the required mass. The set \(X\) is independent since it hits both \(a,b\). Also \(I_d\subseteq X\cup Y\), since \(d\) hits \(a,c\), misses \(b\), and no exit of \(c\) can hit it. Thus \(s\le2\mu-3m_0\), or \(\mu\ge4m_0\).

For \(x\in X\), \(I_x\subseteq O_c\cup\{d\}\), since in particular \(x\to b\to Y\). If \(|X|\ge2\), saturation forces \(x\) to send to some vertex of \(O_c\cup\{d\}\), by a two-step path to another member of \(X\). Thus \(p(I_x)\le\mu\), forcing \(p_x=4m_0\). If \(X\) is a singleton, \(\mu\ge4m_0\) gives the same conclusion. In both cases
\(F_x=(X\setminus\{x\})\cup\{c\}\) by mass, so every \(x\) hits all \(Y\). Each \(y\in Y\) receives mass at least \(s\) from \(X\cup\{b\}\), forcing \(p_y=m_0,\ I_y=X\cup\{b\}\).

If \(|X|\ge2\), then \(\mu\ge8m_0\) and \(Y\) has at least five vertices with identical incoming rows. In a saturated graph these also have identical exits. If one sends to an outsider and another misses it, a blocking two-step path from the outsider to the missed vertex also ends at the sending vertex, a forbidden triangle. This is a module. If \(X\) is a singleton, \(\mu=4m_0\), \(Y=\{y\}\), and \(I_d=X\cup Y\) by mass. The four vertices \(d,a,b,y\) receive from \(X\), send to \(c\), and induce the cycle \(d\to a\to b\to y\to d\). To check incidence to the remaining vertices \(O_c\), each of the four already spends \(s=5m_0\) on its internal successor and \(c\), and receives \(s\) from its internal predecessor and \(X\). They form a module again. This proves \(D\equiv0\).

**A selector lemma.** Let a triangle-free-in-the-directed-sense oriented graph on a set \(T\) admit a selector matrix \(S\) choosing a sink of each nonempty exit set and holding at a row with no exit. Suppose \(F_T=SA_T\). Then it is a transitive tournament or a cyclic interval of transitive tournament cells with complete joins.

To prove this, equal-image fibers have equal gap rows, hence are transitive tournaments. For \(u\to v\) in one fiber, \(u\) cannot be an image. A row selecting \(u\) cannot hold and must be a gap of \(v\) by the sink rule and triangle exclusion, contrary to equal gap rows. Thus the images are exactly the last vertices of the fibers by counting, and the selector permutes them. Each representative's exit row is a gap row, hence constant on each fiber by symmetry. Joins of representatives extend completely. In detail, if representative \(u\) hits representative \(v\), it hits the entire fiber of \(v\), and every earlier member of the fiber of \(u\) hits \(u\) and has the same gaps. The opposite direction across the join would make a triangle.

On representatives a held vertex has no gaps or exits. Its gap column is zero, so the permutation identity forbids incoming arcs too, leaving a singleton. Otherwise restrict to a permutation cycle of length \(l\), with matrices \(A,S\) on this cycle. Symmetry gives \(A^T=SAS\), so \(A+SA+SAS=J-I\). In an eigenbasis of the cycle shift a nonzero off-diagonal entry would require \(1+u+uv=0\) for distinct unit eigenvalues \(u,v\), forcing \(u=v\) by the equilateral triangle identity. Thus \(A\) commutes with \(S\), and \((I+S+S^2)A=J-I\). Each column sums to \((l-1)/3=d\). In selector order the column of zero has ones at \(3,6,\ldots,3d\) by the consecutive-triple recurrence and the selected arc into zero. Relabeling by multiplication by \(d\bmod l\) gives steps \(1,\ldots,d\). A second orbit is impossible. In the rectangular block to that orbit, the same Fourier argument applied to \(A+SA+SAS=J\) allows only matching eigenvalues, hence \(SA=AS\) with the two respective shifts. Each column would sum to \(l/3\), impossible. This proves the lemma.

**Finish when \(D=0\).** By (32) every transitive triple has \(p_i=p_k\). A clean edge with a common predecessor would contradict (33) for that triple. Thus on each clean edge \(i\to j\), \(V_{ij}=\varnothing,\ p_i=p_j,\ E_{ij}=\varnothing\) by (31).

Fix \(T=O_i\). For \(j\in T\) select any \(k\in T\cap O_j\) if available, holding otherwise. Each choice is a sink there by independence. Equality in the first containment of (32), or \(E_{ij}=\varnothing\) when holding, gives
\[
 F_T=SA_T,\qquad O_j\setminus T\subseteq O_k\setminus T .
\]
The underlying graph on \(T\) is triangle-free. The lemma therefore leaves a transitive set of size at most two or a single four-cycle, since a nonsingleton cell adjacent to any other cell gives a triangle. In the cyclic case all external exits coincide by the displayed inclusions. Any outsider hitting one member must hit all by saturation. A two-step blocking return from a missed member must go first to a common exterior exit, and so would also work from the hit member. Hence \(T\) is a forbidden module.

Every row now has a clean successor, since no vertex can have mass one. Selecting one gives \(F=SA\) globally, because that successor's exits lie in the row's gaps and have equal mass. Apply the lemma again. A transitive cell with two or more vertices would have strictly decreasing closed scores along its order, by the complete external joins and positivity. Hence every cell is a singleton. The interval width is at most two by four-clique exclusion. This proves the theorem. \(\square\)

### 5.4. Consequences at the two threshold boundaries

Here are the reductions used in §§2 and 5, including their order hypotheses. At an order with threshold validity a positive probability with \(Bz\ge\mathbf1\) must have equality throughout. Indeed the residuals clip at most to \(z_i\), and the value is at most \((q-2z^TBz)/h\). Equality of all rows also forces balance by the gradient. At an order below \(n_{\rm CH}\) a positive weak witness with a strict row is likewise impossible. Pair it with the probability \(\eta\) supplied by \(B^T\eta\le\mathbf1\). Equality forces \(B^T\eta=\mathbf1\), whose solution has no zero entry by reduction modulo \(q\). Pairing again excludes the strict row. In both situations a safe extra arc is therefore impossible.

In a proper nonsingleton module of mass \(s\), the internal right score is constant. A value above \(s\) violates smaller CH internally, and one below \(s\) gives a weak witness with a strict row on contraction. Contracting a module preserves girth by lifting cycles. Thus both quotient and normalized module are tight and balanced by smaller validity. In the unbalanced \(P=1\) branch this is impossible since their product law would be balanced on the whole graph and the right law is unique. This proves primeness there.

For the balanced deletion \(Y\) in Branch 1, the quotient and module would both have order at most \(n_V-2\). On any such balanced graph with law \(\mu\), for separated \(S,T\) with \(q\mu(S)\ge1\) one has \(\mu(S)+k\mu(T)\le1\). Indeed add \(T\to z\to S\) with weight \(\varepsilon\), retaining threshold one. The new residual clips to zero and the right derivative is \(-2[(q\mu(S)-1)+k(q\mu(T)-1)]/h\). Now if only one side of the heavy pair meets the module, contract to that side, or leave unused if neither meets it. This contradicts the inequality. If both meet it, write \(u,v\) for conditional masses of \(O,I_*\) in the module and \(x,y\) for their shortfalls from \(1/q\) outside the module divided by \(s\). Assign the contracted label to each side in turn, reversing for the second inequality. Paths lift through the module with touched endpoints. This gives \(x+ky\ge1,\ kx+y\ge1\) while \(x<u,\ y<v\). If either inner mass reaches \(1/q\) apply the inequality internally in that direction, and otherwise both conditional combinations are already below one. Thus \(Y\) is prime.

For a proper nonsingleton set \(S\) of either prime graph the internal scores are at least \(1-q p(O(S)\setminus S)\). Smaller CH gives the weak expansion bound \(p(S)+qp(O(S)\setminus S)\ge1\). Equality forces every internal score equal to \(p(S)\) by smaller validity, so all exterior exits are identical. Saturation forces identical exterior incidence, since a blocking return from a missed member can be started from a hit member at its first exterior step, contradicting girth. Thus expansion is strict. The reverse uses its own right law. For the heavy pair at three both sets are nonsingletons because a positive predecessor bounds each mass strictly below \(1/3\). Applying expansion in the two directions gives the inequalities in §2.

In particular a \(K_4\)-free zero-diagonal deletion must have mass ratio **greater than four**. Neither interval in §5.3 admits the heavy pair. In width \(d\) its two sides would each have at least \(d+1\) sites and the first side together with its forward \(d\)-step interval contains at least \(2d+1\) sites. This leaves at most \(d\) for the second side. The growth assertion follows by adding one successive shift at a time until the cycle fills.

**OPEN.** The balanced ratio above four and the general unbalanced tight boundary remain. For the latter, (31)–(33) apply in both orientations with different laws. The ratio theorem uses balance essentially.

### 5.5. A singleton exit and the signed defect

There is a separate obstruction with **no ratio bound**. In a saturated balanced prime at three, a singleton exit or singleton predecessor forces \(C_4\). Four-clique exclusion is unnecessary. In the prime unbalanced boundary of Branch 2 an exit \(O_i=\{j\}\) forces \(I_j=\{i\}\) and
\[
 p_j>1/4,\qquad \lambda_i>1/4,\qquad
 g_i=4p_j-1,\quad g_j=-2(4p_j-1),\quad
 \sum p_\ell g_\ell^2\ge(1+p_j)(4p_j-1)^2 .                       \tag{34}
\]
The reverse pair obeys the corresponding bound with \(\lambda_i\).

Indeed put \(t=p_j\). Then \(p_i=1-3t\) and \(p_i+p_j=1-2t>1/3\). No other predecessor of \(j\) can hit \(i\). Saturation gives \(F_i=O_j\), since every gap must be reachable from \(i\) in two steps, so such another predecessor would have to hit \(i\). Write \(A_0=I_i,\ B_0=O_j\). They have masses \((7t-1)/3,\ (1-t)/3\), giving the two defect values and the squared bound. In the unbalanced boundary the weak expansion inequality on \(B_0\), whose external exits are in \(A_0\), gives \(t\ge1/4\). It is strict unless \(B_0\) is a singleton. At equality that singleton must hit all \(A_0\), making \(A_0\) a module unless it too is a singleton. This gives \(C_4\). Reverse to treat \(\lambda\).

In the balanced case \(g_i=0\), so all four parts \(i,j,A_0,B_0\) have mass \(1/4\). Each \(a\in A_0\) sends \(1/4\) to \(i\) and receives only from \(A_0,B_0\). Its internal outgoing mass is at most \((1/4-p_a)/3\), its internal incoming mass at least that much. Weighted summation makes both inequalities equalities on every row. Thus \(B_0\to A_0\) is complete, and primeness again gives \(C_4\). This argument uses no smaller-order conjecture.

## 6. Exact replay and scope of the searches

Run in the research directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn35_uhp_datg_lab.py
~~~

The script imports read-only graph and integer-matrix helpers from earlier labs. It uses integer masks, Python rational numbers, integer matrix numerators with checked common denominators, and exact symbolic polynomials. The assertions check the returned witnesses themselves. Randomized construction uses fixed seeds.

- **Game.** A fraction-free simplex with deterministic pivot choices tests the alternative on four legal controls and two short-cycle controls outside the girth hypothesis. The legal graphs have exact dual vectors. The other two have positive inverses and strict witnesses. The lab checks the subtraction identities in both directions and (8) on the positive-inverse controls. For (10) it retains the derivative errors at arbitrary rational inputs, including 50 trials with upper and 82 with lower clipping. These counts overlap. No legal positive-inverse example is inferred.
- **Deletion.** The routine for (13) splits at every residual breakpoint, checking interval endpoints and stationary points of convex pieces. In the separating example both independent minima satisfy the coupling. The exact clipped value in the new direction equals its quadratic upper bound, so (14) itself fails.
- **Stationarity.** Exact linear solves for prescribed active sets check (22) on 12 instances with erased rows and the algebra behind (23) on nine outregular instances. The equations are tested with signed data. No minimum or sign pattern is inferred from the solves. The polynomial checks for the scalar ray in §3.4 and the endpoint in §4.2 hold on entire real parameter ranges.
- **Relay.** The binary family is replayed at \(r=1,2,3,4,7,12,23\) with every selector. The additional stress test perturbs the right-hand side of \(Bv=d\mathbf1\) and absorbs the positive excess into diagonal rate reductions. It requires \(v>0,\ \sum v_i\ge d\), feasible rates, both specified children negative, their common head weak and every cycle above the old loss threshold. For the 323 retained perturbations it checks the transfer identities and fiber bounds under both selectors. It also minimizes the cut at those masses over **all** admissible row rates on the given support. With \(p=v/d,\ M_i=\min(d,(Bv_X)_i)\) the minimum is
\[
 \frac{(3\sum v_i-d)v(X)-\sum_i v_i M_i-\sum_{i\in X} v_i M_i}{3d^2}.
\]
  Each row independently maximizes its spend in \(X\) by filling the available capacity there first. The least such value was \(9097667102879349105358953503/3069693312650889715562500000000>0\). Support may shrink under the minimization. The original retained rates meet the selector conditions.
- **Tight graphs.** The substitution checks include exact clique counts, saturation, modules and both laws. A separate search generates \(K_4\)-free bases by deleting a label after seeded legal completions at target orders \(7,10,13,16\). For each base it tries every inclusion-maximal nonempty two-sided attachment allowed by girth. These pairs come from intersecting complements of closed forward reach sets and taking the maximal compatible opposite side. It filters with the Schur complement of the old \(B\), reconstructs the full right probability and checks both the graph and row equations. Across 258 distinct labeled bases and 43,639 attachments there were 15 positive right tight \(K_4\)-free hits, all balanced. Ten were irregular and five were prime, with every prime hit verified as an interval. Counts are labeled trials. The bases are sampled, so this is **not an exhaustive classification** through order sixteen.

**OPEN · Final scope.** The strict game for arbitrary positive \(H\), dense Branch 2 failures, relay cuts with the required concentration of four-cycle returns, and prime tight rigidity above mass ratio four or without balance all remain unresolved. None of the algebraic controls is a counterexample to the whole-plane conjecture.


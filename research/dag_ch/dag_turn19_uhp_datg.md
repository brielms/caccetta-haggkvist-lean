# Turn 19 · Whole-plane tests for DATG

**OPEN.** I do not prove unrestricted Caccetta–Häggkvist at three or at general cutoff. All results below allow unbounded degree. I take the unweighted SNC26 input in [Turn 16, §3](dag_turn16_uhp_datg.md) as supplied. Statements using its weighted or induced version have that dependency. The main arc identity and the negative examples are independent of it.

**PROVED.** A squared imbalance identity tests the union of balls from the common successors of the endpoints of each arc. At three it proves CH for all outregular inputs where every such nonempty common neighborhood has a sink. It can accommodate cyclic common neighborhoods as well. There is a localized identity on every cut. Reverse hereditary SNC supplies a dispersion bound for selector fibers, giving a quantitative test on cyclic cuts. I also give the all-cutoff vertex-transitive proof and a sharp upper limit on the completed master at half depth.

**KILLED.** For every fixed \(q\ge4\), direct repayment (35) fails even with unlimited link capacities on its allowed support, in both orientations of finite examples with positive equalizers and \(P\downarrow1\). Relay repayment (36) passes on the explicit finite instances tested. At three, a rational matrix satisfies both cone stretches at **every iterate**. Another satisfies all induced raw gap price tests, both proper CH dual systems and even the linear directed triangle inequalities.

**BARRIER.** These matrix examples separate formal gap tests from genuine path structure. The transport failures have \(P>1\). None is a counterexample to CH or a pure minimum. The [exact lab](dag_turn19_uhp_datg_lab.py) checks finite certificates. Arguments over arbitrary orders and cutoffs are given below.

## 1. Setup and quantifiers

Let \(D\) be finite, loopless, oriented, with directed girth \(>q\ge3\). Rows of \(A\) are tails. Write \(O_i,I_i,F_i\) for the successors, predecessors and distinct nonneighbors. Use
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad h=q-2,\quad
 Bp=B^T\lambda=\mathbf1.
\]
Here \(J\) is all ones. The determinant of \(B\) is \(1\bmod q\). We use positive \(p\) for mass and require positive \(\lambda\) only where indicated. Let \(P=\sum p=\sum\lambda\), \(\epsilon=1-P\) of either sign, \(o=Ap=(\mathbf1-p)/q,\ \iota=A^Tp,\ g=Fp\). Thus
\[
 m^0=g-ho=-\epsilon\mathbf1+o-\iota.
\]
Write \(R_t\) for Boolean punctured reach through \(t\) steps, \(P_t(i)\) for its row set, \(L_t(i)\) for the exact layer, and \(R_0=0\). Put \(m=\lfloor q/2\rfloor,\ l=q-m,\ t=l-1,\ E_j=R_j-jA\). The margins and cut of [Turn 16, (34)–(36)](dag_turn16_uhp_datg.md) are
\[
 b=-\epsilon\mathbf1+(R_m-R_m^T)p,\qquad T=R_t,\qquad
 C_{\rm ball}(X)=\sum_{i\in X}p_i b_i+e_T(X,\bar X),                   \tag{1}
\]
where \(e_L(X,Y)=\sum_{i\in X,j\in Y}p_ip_j L_{ij}\) and \(e=e_A\).
At three \(b=m^0=g-o\) and \(C_{\rm ball}(X)=C(X)=\sum_Xp_i g_i-e(X,X)\). Always \(C_{\rm ball}(V)=-\epsilon P\).

A pure minimum is least in order among \(q\)-free strict witnesses \(Ku>0,\ u\ge0\). I use [the foundation, §2](dag_foundation.md) and Turn 16, §3. All proper induced graphs satisfy weighted CH for all weights. Moving a strict witness along a kernel direction or an inverse column up to its first zero gives \(H=K^{-1}\ge0\), so \(p=\epsilon H\mathbf1,\lambda=\epsilon H^T\mathbf1,\epsilon>0\). The reverse graph is also a pure minimum. One can add safe arcs to saturation before recomputing the laws. Conversely positive \(p\) with \(P<1\) yields an ordinary failure by the integral interval lift. These quantifiers matter throughout.

## 2. PROVED · A weighted identity on arcs for every cutoff

The following test uses positive \(p\) alone. For each arc \(i\to j\) define
\[
 U_{ij}=O_i\cap O_j,\qquad E^-_{ij}=F_j\setminus I_i,\qquad
 Z_{ij}=\left(\bigcup_{k\in\{j\}\cup U_{ij}}P_{q-2}(k)\right)\setminus U_{ij}.
\]
The minus on \(E^-\) distinguishes this set from ball errors. Write \(u=p(U_{ij}), e^-=p(E^-_{ij}), M_{ij}=p(Z_{ij})\) locally. The usable set is
\[
 O_j\setminus U_{ij}\ \subseteq Z_{ij}\ \subseteq\
 (O_j\setminus U_{ij})\cup E^-_{ij}.
\]
Indeed no such path can end at \(i,j\) or a predecessor of either. Its start is either \(j\) or a successor of both, and a forbidden return would have length at most \(q\). Define the unused mass \(\gamma_{ij}=o_j-u+e^- - M_{ij}\ge0\).

### Theorem 1

\[
\boxed{\begin{aligned}
 \epsilon(P-\|p\|_2^2)+q\sum_i p_i(\iota_i-o_i)^2
 &=\sum_{i\to j}p_i p_j D_{ij},\\
 D_{ij}&=p_j-p_i+(q-3)(1-p_j)+q(u-e^-)\\
 &=q-2-p_i-(q-3)p_j-q(M_{ij}+\gamma_{ij}).
\end{aligned}}                                                     \tag{2}
\]
In particular replacing \(M+\gamma\) by \(M\) gives an upper bound. Bounding that upper sum by the squared imbalance term suffices for \(P\ge1\) on nontrivial strong graphs.

**Proof.** On an arc, \(O_j\cap I_i=\varnothing\), so \(e^-=g_j-\iota_i+p(I_i\cap I_j)\). Common predecessors and common successors have the same total weighted count over arcs. Each counts every transitive triangle once with the product of its three masses. Consequently
\[
 \sum_{i\to j}p_i p_j(e^--u)=\sum_i p_i\iota_i(g_i-o_i).
\]
The \(q-3\) correction removes \((q-3)o_i\) from \(g_i-o_i\). Also
\[
 \sum_{i\to j}p_i p_j(p_j-p_i)
 =\sum_i p_i^2(\iota_i-o_i)=-q\sum_i p_io_i(\iota_i-o_i).
\]
Use \(m^0=-\epsilon\mathbf1+o-\iota\) and \(q\sum p_i\iota_i=P-\|p\|^2\). The second expression for \(D\) uses \(q o_j=1-p_j\). This proves (2).

### Corollary 1 · Ordinary graphs and a local condition at three

For an \(r\)-outregular graph with \(r>0\), take \(p_i=1/(1+qr)\) and \(c_i=d_i^--r\). Clearing the common factor \(q/(1+qr)^3\) gives
\[
 nr(1+qr-n)+\sum_i c_i^2
 \ \le\ \sum_{i\to j}\big((q-2)r-|Z_{ij}|\big).                       \tag{3}
\]
Equality holds when the missed counts \((1+qr)\gamma_{ij}\) are subtracted on the right. This keeps a favorable square even with no in-degree hypothesis.

At three let \(N_j(U)=F_j\cap\bigcup_{k\in U}O_k\). Then
\[
 r-|Z_{ij}|=|U|-|N_j(U)|\le\delta^+(D[U]),                           \tag{4}
\]
with the right side zero for empty \(U\). All exits of \(k\in U\) outside \(O_j\) go to \(N_j(U)\). Taking the smallest internal degree proves (4).

* **PROVED.** If every nonempty \(O_i\cap O_j\) on an arc has a sink, then \(n\ge3r+1\). A nonregular graph of minimum out-degree \(r\) enjoys the conclusion whenever every such intersection is acyclic. Prune to \(r\) exits at each vertex, since acyclicity is inherited by these new intersections. The sink-only hypothesis is applied after pruning.
* A more general sufficient condition is the aggregate bound \(\sum_{i\to j}(|U|-|N_j(U)|)\le\sum c_i^2\). Individual neighborhoods may be cyclic. For any \(d\ge1\) substitute the interval \(C_{qd+1}^{1,\ldots,d}\) at every vertex of \(C_{q+1}\). Write \(N=qd+1,\ r=N+d\). This attains (3) with **every** \(|Z|=(q-2)r\). For an internal arc of step \(a\), \(U\) is the next full block plus the first \(d-a\) internal successors of \(j\). After deletion there are \(q-2\) later whole blocks and \((q-2)d\) internal endpoints, since starting from the additional \(d-a\) consecutive labels extends the interval by exactly \(d-a\). For a cross arc \(U\) is the first \(d\) internal successors of \(j\). The same offset calculation and \(q-2\) whole blocks give the result. At three all the outgoing neighborhoods are sinkless.
* In a failure at three some arc has \(|U|>|N_j(U)|\). Every member of that particular \(U\) has at least the difference in internal exits. More generally (3) requires the total shortage to pay both a strict order deficit and all squared in-degree deviations.

**PROVED · Equality in the sink case.** At \(n=3r+1\) with the stated sinks, (3)–(4) force every \(c_i=0\), \(\gamma_{ij}=0\) and \(|N_j(U)|=|U|\) on every arc. If \(k\) is any sink of a nonempty \(U\), then \(O_k=(O_j\setminus U)\sqcup E^-_{ij}\). Indeed the containment holds by return exclusion and the available set has exactly \(r\) members. In particular inside \(O_i\) the exits of \(k\) are exactly the gaps of \(j\) there. This conclusion requires the equality hypothesis.

### PROVED · Completion on the same sets

At three, for nonempty \(U=U_{ij}\), every row of \(U\) has external exits confined to \((O_j\setminus U)\cup N_j(U)\). Therefore
\[
 D_{ij}\le \min_{k\in U}(B_U p_U)_k-p_i
       \le p(U)-p_i                                                     \tag{5}
\]
where the last step uses proper weighted CH. The first follows since \(N_j(U)\subseteq E^-_{ij}\) and the score lost is at most \(3(o_j-u+e^-)\). If \(U=\varnothing\) use \(D_{ij}\le p_j-p_i\). Thus a strict example must beat the square in (2) even after replacing each arc term by its minimum internal score bound.

At general cutoff start \(Y_0=U\cup\{j\}\), let \(Y_s\) be its closed forward expansion by \(s\), and \(v_s=p(Y_s)\). For \(0\le s<q-2\) these sets omit \(i\). Proper CH gives \(q(v_{s+1}-v_s)\ge1-v_s\). Since \(Y_{q-2}=\{j\}\sqcup U\sqcup Z_{ij}\),
\[
 M_{ij}\ge [1-(1-1/q)^{q-2}](1-p_j-u).                              \tag{6}
\]
One may start with \(U\) alone when nonempty and get the stronger \(M_{ij}\ge[1-(1-1/q)^{q-2}](1-u)\), since its expansions cannot hit \(j\). These bounds may still fall short of (2).

**OPEN.** I do not prove the aggregate shortage estimate in (3) universally. A minimum internal degree estimate alone discards both extra exits from the union and the unused \(\gamma\). Neither term has the wrong sign.

## 3. KILLED · Cone inversion as a standalone contradiction at three

For \(S=-H^T K\) one has \(S^{-1}=-HK^T,\ K^TS=-K,\ S^TKS=K,\ |\det S|=1\). This is a determinant statement over the rationals. Integrality of \(S\) is unnecessary. In particular the bilinear form is preserved on simultaneous iterates, and \(S\) is similar to its inverse transpose. Directly
\[
 Sp=-\lambda,\quad S^{-1}\lambda=-p,\quad
 S y-2y=-H^T(2K+K^T)^T y,\quad S^{-1}x-2x=-H(2K+K^T)x .
\]
Writing \(M=2K+K^T=-3(F-A)\), genuine prices satisfy \(M^T y\le-3U_*^Ty,\ Mx\le-3U_*x\). In particular \(y^TMx\le0\), or \(2y^TKx+x^TKy\le0\). Also \(p^TK^T=\lambda^TK=\epsilon\mathbf1^T\), while \(p^TK\) need not be positive. For example, \(y^TMp\le0\) forces \(p^TKy\le-2\epsilon\) for a probability \(y\). Multiplication by \(H^T\) is one-way for inequalities. The examples below meet the **pre-multiplication** tests with formal \(U_*=0\).

### 3.1 An expanding orbit in each direction

Set
\[
 K=\tfrac15\begin{pmatrix}0&2&-5\\-5&0&8\\8&-5&0\end{pmatrix},
 \quad H=\tfrac13\begin{pmatrix}200&125&80\\320&200&125\\125&80&50\end{pmatrix},
 \quad S=\begin{pmatrix}40&15&-104\\24&10&-65\\15&6&-40\end{pmatrix}.
\]
The three cyclic \(A\)-entries are \(7/15,13/15,13/15\), with \(A=(K+J-I)/3\). Both \(A\ge0\) and \(A+A^T\le J-I\). Here
\[
 p=(135,215,85)^T/436,\quad \lambda=(215,135,85)^T/436,\quad
 b=(77,29,-211)^T/1308,\quad \epsilon=1/436 .
\]
Take \(y=(12,2,1)^T,\ x=(2,12,1)^T\) and divide by 15 for probabilities. Both \(M^Ty\) and \(Mx\) are strictly negative. For \(V=S,v=y\) and \(V=S^{-1},v=x\),
\[
 V^3=10V^2+10V-I,\qquad V^2v>2Vv>4v.
\]
Induction gives \(V^{a+1}v>2V^av\) at every \(a\ge0\), since \(10V^{a+1}v-V^av>0\). Thus the positive cone and its image overlap in the strict interior despite \(Sp<0\), and the same holds in reverse. Preservation of \(K\) does not preclude these orbits.

Every proper support has a sink in each orientation, giving the proper CH and Track A threshold inequalities at every weight. The stationary probability of \((I+3A)\operatorname{diag}p\) is \((5967,8127,5117)^T/19211\). The forward price has positive pairing with \(b\), but \(p^Tb=-\epsilon P\) and \(\pi^Tb<0\). The support has a directed triangle. The formal complement \(J-I-A^T\) is not its Boolean two-step reach.

### 3.2 A stronger five-label relaxation and the exact hereditary boundary

Use
\[
 20K=\begin{pmatrix}
 0&24&23&-20&-20\\-20&0&31&26&-20\\-20&-20&0&26&16\\
 9&-20&-20&0&21\\19&12&-20&-20&0
 \end{pmatrix}.                                                     \tag{7}
\]
The reconstructed \(A\) has oriented support, entries strictly below one, and \(A_{ij}+A_{jk}+A_{ki}<2\) on every distinct triple. Here \(\min H=816/23,\ P=30375/30398\) and both equalizers have maximum below \(1/3\). The positive prices before probability normalization are
\[
 -M^{-T}\mathbf1=(669920,904580,618120,1422350,1507700)^T/34371,\quad
 -M^{-1}\mathbf1=(1695350,716630,907290,647120,1156280)^T/34371 .
\]
For **every** nonempty proper \(Y\) and each \(L\in\{K_Y,K_Y^T,M_Y,M_Y^T\}\), there exists \(v\ge0,\ \sum v=1,\ Lv\le0\). The finite certificate in `hereditary` checks all 120 systems. It intersects the normalization with \(|Y|-1\) independent tight rows of \((L;-I)\) and verifies the inequalities by rational arithmetic. This is complete because the feasible region, if nonempty, is a compact polytope with a vertex. For \(K_Y^T\) it gives a convex combination of scores bounded above by the weight sum for **every** nonnegative input on \(Y\). The transpose does the same in reverse. Thus all proper completion inequalities hold in this relaxation too.

**BARRIER.** The raw induced SNC tests here use the full fractional \(F_Y\) as available gaps. They impose no positive penalty for gaps missed by internal paths. On a genuine orientation at three, having these raw gap prices on *all* induced sets is already equivalent, given SNC26, to excluding directed triangles. A triangle has \(F_Y=0\) and every row of \(A_Y\) sums to one, excluding a raw price. In the other direction (17) of Turn 16 with recomputed paths supplies the prices. For an actual induced triangle the usual distance-two SNC still holds, but the second neighbors are predecessors. The gap comparison fails. This explains exactly why replacing the Boolean premise by the linear triangle inequalities and all the raw prices loses information.

### 3.3 Even integral \(K\) can pass both full gap tests

As an additional separation take a directed four-cycle with blocks
\[
 C_3,\quad 1,\quad C_{45}^{\,1,2,3,4,5,6,7,14,22,30},\quad 1
\]
and complete successive joins. It has \(H>0,\ P=10810/10811\). Distribute totals \(y=(3,4,4,3)\), \(x=(3,3,4,4)\) uniformly inside blocks and normalize by 14. Then \(M^Ty\le0,\ Mx\le0\). Every actual gap is reached in two steps in both directions. Clipping off paths to predecessors gives exactly \(F\) as the second-neighbor part. **Unclipped** \(U_*\) is negative on triangle returns. The \(C_3\) block itself violates proper CH. Thus the integral four-equation test with the \(U_*\) term dropped fails as an impossibility argument, even when all gaps are covered.

### 3.4 Three measures and separation on a legal graph

On a genuine graph a positive right law alone does not make \(p/P\) or \(\pi\) a full SNC price. On the admissible Mirror14 of [the controls](dag_controls.py),
\(\min (F-A)^Tp=-525971/4477292\) and \(\min(F-A)^T\pi<0\), although \(p^Tb,\pi^Tb>0\). These separate even from the convex hull of full forward prices by a single column for each law. In general the stationary flow \(f_{ij}=\pi_i p_j A_{ij}\) has equal incoming and outgoing marginals. Against \(f'_{ij}=p_i\pi_j A_{ij}\), the log term telescopes, giving \(\pi^Tb=P-1-\sum(f\log(f/f')-f+f')\le P-1\) at three. See Turn 16, (31). The sign comparison goes in the direction that makes a stationary proof sufficient.

For an exact test using **all** subsets, extend a forward induced price by zero and let \(Q_Y\) be its rational polytope, using actual internal reach. Each \(\eta\in Q_Y\) guarantees
\[
 \eta^Tb\ge L_Y(\eta)=\sum_{i\in Y}\eta_i
 [p(F_i\setminus Y)+u_Y^p(i)-p(O_i\setminus Y)] .
\]
For a desired law \(w\) maximize \(\sum a_{Y,\eta}L_Y(\eta)\) subject to \(\sum a_{Y,\eta}\eta=w,\ a\ge0\), taking just vertices of each polytope. The dual minimizes \(w^Tz\) subject to \(\eta^Tz\ge L_Y(\eta)\). **The optimum equals \(w^Tb\) identically.** The true \(b\) is dual feasible, while singleton prices realize the full value on the primal side. Thus closure by this combination requires an independently justified nonnegative allocation. In the raw relaxation (7), set the missed penalties to zero. The same equality and \(w=p/P\) give an explicit negative dual bound even with all proper CH prices. This is a separation for that relaxation only. The genuine problem remains open.

## 4. PROVED · Transitivity at every cutoff

Let \(\delta=q-2m\). On a pure minimum use Turn 16, (19), with \(U_*=J-I-\delta A^T-R_{2m}\). At even cutoff,
\(H^T(U_*+2E_m)^T\eta_m\le-\eta_m\). At odd cutoff,
\(S\eta_m\ge(q-1)\eta_m+qH^T(U_*+2E_m)^T\eta_m\).
Reversal gives the corresponding separate inequalities. Except at three, a signed ball error is present.

For a transitive graph of degree \(r\), write \(a_s=|P_s(v)|\), independent of \(v\). The column sum is also \(a_s\). Averaging the price by automorphisms gives the uniform price and exactly \(a_{2m}\ge2a_m\). Thus
\[
 n-1\ge 2a_m+\delta r=qr+2(a_m-mr).
\]
For balanced laws on nontransitive graphs the same calculation at a price, when \(p=\lambda\), gives \(P-1\ge\eta_m^T(U_*+2E_m)p\). The missing control in this use of SNC is the sign of the last error. At three it vanishes.

**PROVED · Supply the missing sign by finite product growth.** Here is a self-contained proof of the classical transitive case, using the unique-product argument also used for Cayley graphs in [Turn 17, §5](dag_turn17_trackA.md). In a finite group, if \(C\cap D^{-1}=\{1\}\) and both contain the identity, then
\[
 |CD|\ge |C|+|D|-1.
\]
Among counterexamples maximize the size sum, then \(|C|\). Since \(CD\) contains the union, take \(x\ne1\) in \(C\cap D\), so \(x^{-1}\notin C\cup D\). Transform to
\[
 (C\cup Cx,D\cap x^{-1}D),\qquad (C\cap Cx^{-1},D\cup xD).
\]
Both products lie in \(CD\), and both retain a unique representation of 1. For instance \(cxd=1\) with \(xd\in D\) forces \(c=1,d=x^{-1}\), impossible, and the second transform uses \(cx\in C\). The changes of size sum are opposite. Neither can increase it, and at equality the first increases \(|C|\), since \(Cx\subseteq C\) would imply \(x^{-1}\in C\). This proves the bound.

Now take \(G=\operatorname{Aut}(D)\), fix \(v\) with stabilizer \(H_0\), and put \(L=\{g:gv\in\{v\}\cup O_v\}\). The preimage of the closed \(j\)-ball is \(L^j\) for \(j\ge1\), by following successive translated steps and using right stabilizer invariance. For \(2\le j\le q\), \(L^{j-1}\cap L^{-1}=H_0\), since a non-stabilizer there gives a short return. Delete \(H_0\setminus\{1\}\) from the first factor and apply the bound. This yields
\[
 |L^j|\ge |L^{j-1}|+|L|-|H_0|.
\]
Divide by \(|H_0|\) to get \(a_j\ge a_{j-1}+r\). In particular \(a_m\ge mr\) and \(n\ge1+qr\). The stronger argument already gives the final bound directly at \(j=q\). No regular-to-transitive reduction for a general minimum is being assumed.

## 5. PROVED · Exact type reduction for both transport laws

Use [Turn 15, Theorem 1](dag_turn15_trackB.md) and denote its continuous matrix by \(L\) to avoid collision with \(K=B-J\). A strong \(q\)-free support carries types of size \(N\), internal steps \(1,\ldots,k_i\), cross offsets \(0,\ldots,h_{ij}-1\). Let
\[
 J'_{ii}=1+qk_i,\quad J'_{ij}=qh_{ij},\quad L=J'/(qN),\quad
 Lw=L^Ty=\mathbf1,\quad W=\sum w=qP.
\]
Each copy has right mass \(w_i/(qN)\). Require \(qk_i<N,\ h_{ij}\le N\). When using the prime transfer we take \(k_i\ge1\) and all supported cross pairs strictly partial.

Define \(D_{ii}=k_i,\ D_{ij}=h_{ij}-1\) on arcs, and \(-\infty\) elsewhere. Start \(V_0\) with zero diagonal and absent off-diagonal. Use
\[
 V_{s+1,ij}=\min(N-1,\max_k(V_{s,ik}+D_{kj})),\qquad
 M_{s,ij}=\frac{[V_{s,ij}+1]_+-[i=j]}{N}.                            \tag{8}
\]
An absent entry contributes zero to the positive part. The intervals concatenate by addition and all start at zero, including holding. Taking a union therefore uses the maximum. A wrap giving at least \(N\) consecutive offsets fills the type. Subtract exactly the starting copy. Thus \(NM_s\) counts punctured endpoints per type, also counting the incoming incidences by transposition. One cannot simply power the matrix of cross densities.

Set
\[
 \beta=(W-q)\mathbf1+(M_m-M_m^T)w,\qquad Q=M_t,\qquad
 a_i=w_i\beta_i,\qquad c_{ij}=w_i w_j Q_{ij}.
\]
Here \(\beta_i=q b_{i'}\) at each copy. In units of \(q^2\) times original mass squared, direct and relay feasibility respectively are
\[
\begin{aligned}
 &\sum_{i\in X} a_i+
   \sum_{\beta_j>0} w_j\min\{\beta_j,\sum_{i\in X}w_i Q_{ij}\}\ge0
                     &&(X\subseteq\{\beta<0\}),\\
 &\sum_{i\in X} a_i+\sum_{i\in X,j\notin X} c_{ij}\ge0
                     &&(X\subseteq\text{types}).                     \tag{9}
\end{aligned}
\]
These are equivalent to **all** vertex cuts, including cuts splitting types. A feasible flow sums to the quotient flow. Conversely omit same-type loops and divide each quotient link flow uniformly over its \(N^2 Q_{ij}\) incidences whenever positive. Each copy gets the same fraction \(1/N\) of every marginal at its type, within its individual link cap. Max-flow/min-cut gives (9) in each direction. Reversing uses \(y\) and transposed reach. At three \(Q=M_1\), \(\beta=(W-2)\mathbf1-L^Tw\), recovering the single-cut energy.

On a fixed positive support take the continuous recursion with the limiting per-step widths \(L_{ij}\), missing steps still absent, cap 1 and no diagonal subtraction. This is the limit of (8) by finite maxima and sums. Rounding an invertible interior input by \(k_i=\lfloor NL_{ii}-1/q\rfloor,\ h_{ij}=\lfloor NL_{ij}\rfloor\) preserves positive laws and strict signs for large \(N\). Vanishing links can still open long paths in a limit with changing support. The proof below controls those paths explicitly.

## 6. KILLED · Direct repayment at every \(q\ge4\)

### 6.1 Ten actual vertices at four

In a directed five-cycle with blocks \(0,\ldots,4\), replace block 3 by a directed six-cycle. All cross joins are complete. The four singleton masses in order \(0,1,2,4\) are \((1217,1233,1229,1281)/6149\), and each internal mass is \(205/6149\). The left law is obtained by reflection fixing the expanded block. At \(q=4\), \(m=2,\ T=A\), the first two margins are \((-8,2)/6149\). Type 0 has only successor 1. Its debt and all the available credit are respectively
\[
 9736/37810201,\qquad 2466/37810201.
\]
The direct shortfall is \(7270/37810201\). The relay flow passes. Scaling \((I/4+A)\) by \(99999/100000\) and rounding at \(N=10^6+1\) gives a strict interior example with the same distinction in both orientations.

### Theorem 2 · Arbitrarily small excess, all \(q\ge4\)

There are finite strong prime examples with both equalizers positive, \(P>1\) arbitrarily close to one, failing direct repayment in both orientations even with **unlimited link capacities**. The support constraint on links is essential.

**Step 1. A split cycle.** Use [Turn 13, §3](dag_turn13_trackB.md), reproduced here for the reach calculation. Put \(n=q+1,\ s=1/q,\ \omega=q/(q+1),\ u=1/(q+1)\). On \(0,\ldots,q\) let \(C=sI+\text{cyclic forward shift}\). Add label \(E\) and put
\[
 L_0=\begin{pmatrix}C&e_{q-1}\\v^T&s\end{pmatrix},\quad
 w=(z,a),\quad z=\omega\mathbf1+a h',\quad
 h'=-C^{-1}e_{q-1},\quad v=e_q+\frac{1-z_q-sa}{z_0}e_0 .
\]
For sufficiently small rational \(a>0\), \(L_0w=\mathbf1,\ W=q+ua\). The added detour from \(q-1\) to 0 takes at least two steps. The coefficient to 0 tends to \(s\). Explicitly
\[
 h'_q=-1/(1-(-s)^n),\qquad h'_j=(-s)^{j+1}h'_q\quad(0\le j<q).
\]

**Step 2. The last regular label cannot pay.** For row \(q\) the only possible other direct heads are \(0,\ldots,t-1\), where \(t=l-1\). Between regular labels the \(m\)-ball reaches the next \(m\) types fully, with no shorter route via \(E\). Incoming reach from \(E\) to \(q\) and to every listed head is full. Indeed \(m\ge2\), \(E\to q\to0\) reaches all of 0, and for \(1\le i\le t-1\le m-1\) the partial step to 0 followed by full steps reaches all of \(i\). None of these rows reaches \(E\) by depth \(m\). Consequently \(\beta_i=a d_i\) on exactly the rows needed here, with
\[
 d_i=u-1+\sum_{j=1}^m(h'_{i+j}-h'_{i-j})\qquad(i=q,0,\ldots,t-1).
\]
Subscripts are cyclic. Since \(\sum_{j<q}|h'_j|\le1/((q-1)(1-q^{-n}))<q/(q+1)\), we have \(d_q<0\). Also
\[
 d_{i-1}+q d_i=0\qquad(0\le i<t).
\]
Indeed \(h'_k+q h'_{k+1}=-q[k=q-1]\). In the difference of windows for \(i-1\), the positive window misses \(q-1\), the negative window hits it once, cancelling \((q+1)(u-1)=-q\). Therefore
\[
 d_q+\sum_{i=0}^{t-1}(d_i)_+
 \le d_q+\frac{-d_q}{q-1}<0.                                        \tag{10}
\]
All regular masses tend to \(\omega\). For sufficiently small \(a\), the demand of type \(q\) exceeds the **entire** positive budgets of the reachable types. This calculation fails at three, where the single step from \(E\) to 0 is only partial.

**Step 3. Positive reverse law and finite transfer.** The preliminary matrix need not have a positive left law. Use the two-copy completion
\[
 \widehat L=\begin{pmatrix}Y&G\\D&Y^T\end{pmatrix},\quad
 G=\tau e_Ee_E^T,\quad
 \widehat w=(x,\xi\mathbf1),\quad \widehat y=(\xi\mathbf1,x),\quad x=(1+\rho)w .
\]
Row-scale \(L_0+\eta I\) so that \(Yx=\mathbf1-\xi G\mathbf1\), with \(0<\eta<\rho/q\). Choose symmetric \(D\) with \(Dx=\mathbf1-\xi Y^T\mathbf1\). The support requires the sum of the two distances to \(E\) on each used pair to be at least \(q-1\), preventing a mixed short cycle.

For clarity, label the regular vertices by those distances \(1,\ldots,n\). Connect \(E\) to distances \(q,q+1\) at equal density meeting its demand. Use regular pairs \(i+j\equiv0,1\bmod n\) with starting density \(1/(2\omega)\). At zero perturbation the regular margins are exact. The two reflections generate translation by one, and there is a loop at distance \(n\) in this symmetric pattern. Correct the symmetric transported masses \(x_iD_{ij}x_j\) on a spanning tree rooted there, fixing leaves first and finishing on its loop. The regular corrections vanish with the perturbations. All used densities are strictly interior. Choose \(\eta\) away from determinant roots at \(\tau=0\), then \(\tau>0\) small, using block triangularity at zero. The two stated laws now solve the equations. The pattern is strong.

The first-copy rows in Step 2 cannot reach the bridge in \(m\) steps, since they cannot even reach \(E\) so soon. Their outgoing sets and direct head list acquire no extra types. The old incoming paths persist in the limit. Any new incoming paths from regular labels could only **lower** these margins, and the second copy has vanishing total right mass. This is enough for an upper bound by the Step 2 margins in the limit with \(a\) fixed. Thus (10) persists. Exchanging the copies identifies the reversed test. Now round as in §5 and use the finite prime transfer of Turn 15, Theorem 1. Taking \(a\downarrow0\) and sufficiently small later perturbations and rounding errors gives the claimed quantifiers. \(\square\)

**OPEN.** This kills the unrestricted direct law for \(q\ge4\). It neither kills (36) nor disproves local arguments using minimality. I have no direct counterexample at three.

## 7. PROVED · What a minimal negative relay cut must contain

For disjoint \(Y,Z\) with union \(X\),
\[
 C_{\rm ball}(Y)+C_{\rm ball}(Z)-C_{\rm ball}(X)
       =e_T(Y,Z)+e_T(Z,Y).
\]
If \(X\) is inclusion-minimal negative, every nontrivial split has interaction strictly greater than the sum of its two nonnegative cut values. In particular \(X\) is connected in the undirected restriction of \(T\). Single deletion gives
\[
 b_i+p(T_i\setminus X)<p(T_i^-\cap X)\qquad(i\in X).                 \tag{11}
\]
At three this reads \(g_i<d_i+n_i\) with \(d_i=p(O_i\cap X), n_i=p(I_i\cap X)\). By Turn 15, Theorem 7, \(X\) is cyclic. For **every** nonempty \(Y\subseteq X\), internal forward SNC gives some \(i\in Y\) satisfying
\[
 n_i+p(O_i\cap(X\setminus Y))>p(F_i\setminus Y)+u_Y^p(i).
\]
Reverse SNC gives the version with \(d_i,I_i\) and the reverse missed mass. Indeed subtract the internal forward or reverse gap estimate from (11). The inequalities also hold in the respective price averages because the deletion inequalities are strict everywhere.

### 7.1 All-cutoff mass exclusion

Let \(u=1-3/(2q)\) unconditionally, or \(u=1-1/q\) at a pure minimum. Write \(a_j=(1-u^j)/(q(1-u))\). The proper puncture test of Turn 15, Lemma 5, or proper weighted CH in the second case, gives
\[
 (R_jp)_i\ge a_j-u^{j-1}p_i/q \quad(1\le j\le q-1).
\]
The first floor is exact. For the next total use \(B_{\rm new}\ge1/q+uB_{\rm old}\). Indeed exits from a puncture go to itself or the next layer. In the unconditional case the smaller-support estimate used here is \(\min_i(B_Yw)_i/q\le(1-u)w(Y)\). It follows by induction on \(|Y|\). If all scores divided by \(q\) exceed \(a=(1-u)w(Y)\), the same growth gives \(w(P_j(i))>(1-u^j)w(Y)-u^{j-1}w_i/q\). Summing the two half-balls against \(w\) contradicts return exclusion when \(u^m+u^l\le1\) and \((u^{m-1}+u^{l-1})/q\le1\). Restriction to positive weights suffices.

Put \(c=a_m+a_l+a_t-1,\ s=p(X),\ D_2=\sum_Xp_i^2\). Since \(R_m^T+R_l\le J-I\) and \(T\) is oriented,
\[
 C_{\rm ball}(X)\ \ge\
 s(c-s/2)+\left(\tfrac32-\tfrac{u^{m-1}+u^{l-1}+u^{t-1}}q\right)D_2.  \tag{12}
\]
Indeed the row before subtracting \(e_T(X,X)\) is bounded below by \(((R_m+R_l+R_t)p)_i+p_i-1\), and \(e_T(X,X)\le(s^2-D_2)/2\).

For the unconditional \(u\), put \(L=(u^m+u^l+u^t)/3\). This is \((1-1/q)u^{q/2-1}\) for even \(q\), \((1-1/(2q))u^{(q-1)/2}\) for odd \(q\). In either case \(L<1/2\). To check it, write \(L=(1-z)(1-v)^k\) as displayed. Then \(-\log L\ge z+z^2/2+k(v+v^2/2)\ge93/128\). The lab expands the latter inequality times \(q^2\) about 4 or 3 respectively. The cubic Taylor lower bound for \(\exp(93/128)\) exceeds 2. Thus \(u^m+u^l\le2L<1\) and \(c=1-2L>0\). The pure floor increases each \(a_j\). Hence **every negative cut has mass \(>2c\)**. At a pure minimum the thresholds are \(4/9\) at three and \(1/4\) at four.

### 7.2 Density and a localized form of (2) at three

For a pure minimum \(g_i\ge(2+p_i)/9\) by the first expansion on \(O_i\). Also \(\sum_Xp_i g_i\ge s^2-D_2-2e(X,X)\) by internal gaps. Mixing with weights \(9/10,1/10\) gives
\[
 C(X)\ge (2s+s^2-12 e(X,X))/10 .                                    \tag{13}
\]
Consequently a negative cut must contain a **transitive triangle**. If the underlying graph on \(X\) has no triangle then \(e\le s^2/4\), which gives strict positivity since \(s<1\). More precisely for clique number \(\omega\) one has \(2e\le s^2(1-1/\omega)\). To see this move the combined weight of two nonadjacent positive labels to the one with greater neighboring mass. This cannot lower \(e\). Repeat to a clique and use Cauchy. Thus a negative cut requires \(s>2\omega/(5\omega-6)\) for \(\omega\ge2\), with independent sets immediately excluded.

Here is the full localization. On \(X\) put \(a_i=p(O_i\setminus X),\ c_i=p(I_i\setminus X),\ w_i=g_i-d_i\). On internal arcs put
\[
 U^X_{ij}=O_i\cap O_j\cap X,\quad
 D^X_{ij}=p_j-p_i+3[p(U^X_{ij})-p(F_j\setminus(I_i\cap X))].
\]
Then
\[
 (1-3\epsilon)C(X)=
 \sum_X p_i[3w_i^2+p_i(2a_i-c_i-\epsilon)-3(a_i-c_i)w_i]
 -\sum_{i\to j\text{ in }X}p_i p_j D^X_{ij}.                          \tag{14}
\]
Indeed the common predecessor and successor sums still cancel on internal triples, giving the last arc sum as \(\sum_X p_i^2(n_i-d_i)-3\sum_Xp_i n_i w_i\). Use \(n_i=o_i+a_i-c_i-\epsilon-w_i\). The first inequality in (5) applies to \(U^X\) as well. At an empty intersection use \(p_j-p_i\). For instance in an outregular graph with \(P\ge1,\ a_i=c_i\) on \(X\), the cut passes if each nonempty \(U^X\) has a sink. The exterior correction in (14) explicitly limits this argument for an unbalanced cut.

### 7.3 Reverse hereditary SNC and a quantitative selector test

The next argument is independent of proper CH. Assume a strong nontrivial input at three with \(p>0\). The estimates on acyclic sets in [Turn 15, §7](dag_turn15_trackB.md) motivate the charges. [Turn 18, §5](dag_turn18_trackB.md) has a related marked-path argument. Here one can expose a budget for **arbitrary** selectors, including errors from common exits and four-cycles.

**Dispersion lemma.** For a set \(Y\) of mass \(a\) with every internal outgoing mass at most \(m_0\ge0\), write \(G(Y)=\sum_{i\in Y}p_i p(F_i\cap Y)\). Then
\[
 \sum_Y p_i^2+G(Y)\ \ge\ (a-m_0)_+^2/2.                              \tag{15}
\]
Peel by reverse SNC in each remainder of mass \(y\). It gives a label \(i\) whose incoming mass there is at most its gap mass \(f_i\) there. Hence \(y\le m_0+p_i+2f_i\). The contribution removed from the left is \(p_i(p_i+2f_i)\ge\int_{y-p_i}^y(z-m_0)_+\,dz\). Sum over the peeling. Cyclic fibers are allowed.

**Theorem 3.** For each nonsink \(i\) of \(X\) choose an arbitrary \(j=\sigma(i)\in O_i\cap X\). Define
\[
 \mu_i=p(O_i\cap O_j\cap X),\quad
 r_i=p\{k\in O_j\cap X:k\notin O_i,\ \sigma(k)\text{ defined},\
                                      \sigma(k)\to i\}.
\]
At sinks both are zero. Charge \(i\) if \(p_i<p_j\) and let \(Y_j\) be its charged fiber, \(a_j=p(Y_j)\). Put \(\alpha=9/20,\ B_j=(8+5p_j)/39\),
\[
 L_j=\sum_{i\in Y_j}p_i(p_j-p_i)/3-\alpha G(Y_j),\qquad
 H_j=\alpha a_jd_j+(1-\alpha)p_j(B_j-d_j)_+-L_j .
\]
Then
\[
 \boxed{ C(X)\ge\sum_{j\in X}H_j-\sum_{i\in X}p_i\mu_i
             -\alpha\sum_{i\ {\rm charged}}p_i(\mu_i+r_i),\qquad H_j\ge0. }       \tag{16}
\]

**Proof.** Let \(\ell_i=p((F_i\cap X)\setminus O_j)\) for a chosen arc and take all internal gaps at a sink. The exits of \(j\) outside \(O_i\) are gaps of \(i\), disjoint from these reserved ones. The overlap is at most \(o_i-d_i+\mu_i\). Hence
\(g_i-d_i\ge\ell_i+(p_i-p_j)/3-\mu_i\). Use also \(g_i\ge B_i\) from [Turn 15, (16)](dag_turn15_trackB.md) with \(u=8/13\). If \(B_i\ge d_i\) take a convex combination and weaken the negative charges to their full size. Otherwise use the first bound alone. The result is
\[
 g_i-d_i\ge\alpha\ell_i+(1-\alpha)(B_i-d_i)_+-(p_j-p_i)_+/3-\mu_i
\]
with no last two charges at a sink.

In \(\sum p_i\ell_i\), each gap in \(Y_j\) counts both ways since \(j\) cannot hit its predecessors. For a charged \(i\to j\), each \(k\in O_j\cap X\) outside the two exceptions of masses \(\mu_i,r_i\) contributes \(p_i p_k\) at \(k\). Indeed \(k\to i\) is impossible and \(i\) is outside \(O_{\sigma(k)}\) if defined. The ordered slot \((k,i)\) determines \(j\) from \(i\), and \(k\) cannot also choose \(j\). These charges are disjoint. This proves the lower bound in (16).

For \(t'=p_j,\ a=a_j,\ m_0=1/3-t'\), every member of the fiber has internal outmass at most \(m_0\) by its exit to \(j\). Equation (15) and \(\alpha\ge1/3\) give
\[
 L_j\le at'/3-(a-m_0)_+^2/6
 \le m_0t'/3+(t')^2/6<t'/9.
\]
At \(d_j=0\) this is strictly covered since \((1-\alpha)B_j>1/9\). At \(d_j=B_j\) use \(L_j\le at'/3\) and \(\alpha B_j\ge t'/3\) on \(0\le t'\le1/3\). Interpolate and use monotonicity above \(B_j\). This finishes the proof.

**PROVED · Cyclic consequence.** Every cut with sinks selectable in all nonempty \(O_i\cap X\) passes if no charged \(i\to j\to k\) has \(\sigma(k)\to i\). In particular exclusion of directed four-cycles in \(X\) suffices with the local sink hypothesis. A sink of \(X\) gives strictness in this zero-loss case. More generally a negative cut must exceed the entire nonnegative reserve \(\sum H_j\) in (16) for **every** choice of successors. It must simultaneously satisfy (11)–(14) where their hypotheses hold. A graph with sinkless outgoing neighborhoods can have positive \(\mu_i\) for every choice. I have no bound paying all the losses in that case.

## 8. PROVED / BARRIER · Fixed-depth completion, the master and the cone

### 8.1 Exact completion on every proper support

Assume a pure minimum. On nonempty proper \(X\), \(D=V\setminus X\), \(w=p_X\), the precise specialization of Turn 16, (20), is
\[
\begin{aligned}
 C_X(1/q,p_X)
 &=\min\{\mathbf1^Tx:x\ge0,\ B_Xx\ge qA[X,D]p_D\}\\
 &=\max_{\nu\ge0,\ \nu_j/q+\nu(I_j\cap X)\le1\ (j\in X)}
      \sum_{k\in D}p_k\nu(I_k\cap X)
 \ \ge\ p(D)+\epsilon .                                             \tag{17}
\end{aligned}
\]
Only rows reaching \(D\) in one arc need carry price. The optimizing \(\nu\) is a **single simultaneous price**, so the sum over \(D\) of \(p_k(\nu(I_k\cap X)-1)\) is at least \(\epsilon\).

For all scores \(s=qd\ge0\) the same covering LP uses
\(C_X(s/q,p_X)=\max_{y\ge0,\ B_X^Ty\le\mathbf1}y^T(s\mathbf1-B_Xp_X)\). Negative residual coordinates can be given zero dual price. In fact
\[
 \sup_{s\ge0}\{s-C_X(s/q,p_X)\}
 =\min_{\substack{y\ge0,\ B_X^Ty\le\mathbf1\\\sum y=1}} y^TB_Xp_X
 \le p(X).                                                          \tag{18}
\]
To see this, maximize \(s-\mathbf1^Tx\) over \(s,x\ge0,\ B_Xx\ge s\mathbf1-B_Xp_X\). The dual requires \(\sum y\ge1\), which can be scaled down to one. Proper CH gives feasibility by finite minimax. The last inequality follows termwise. Thus optimizing (20) in the target uses exactly a proper price. Its consequences can be stronger if several different supports have a common geometric constraint.

### 8.2 Root and shell consequences at three and four

Write \(s=p(O_v)=o_v,\ z=p(L_2(v))\). For the proper support \(O_v\) put
\[
 \tau_v=\min_{x\ge0,\ B_{O_v}x\ge\mathbf1}\sum x_i\ge1 .
\]
Since all exits of \(O_v\) lie in \(O_v\cup L_2(v)\), \((1-qz)\tau_v\le s\) whenever \(1-qz>0\). Hence
\[
 z\ge(1-s/\tau_v)/q,\qquad
 z-s\ge(p_v-s/\tau_v)/q.                                           \tag{19}
\]
The simpler bound \(z\ge(1-s)/q\) is **strict if \(|O_v|\ge2\)**. More generally \(q p(L_{k+1})\ge1-p(P_k)\) for a nonempty puncture with \(k+1\le q\), with strictness for size at least two. At equality the restricted scores are all at least \(p(P_k)\). A proper CH price \(y\) has \(B_{P_k}^Ty\le\mathbf1\), so pairing the positive masses forces equality in these column constraints. Thus \(y=B_{P_k}^{-T}\mathbf1\) is positive, since reduction modulo \(q\) excludes a zero coordinate. All row scores equal \(p(P_k)\), and all rows therefore hit the entire next layer. Contract the puncture to its total mass, retaining all incoming arcs and just these common exits. Any short cycle lifts at its entering member. Exterior scores weakly increase and the merged score is 1, greater than \(P\). This contradicts least order if the contraction saves a vertex.

At three \(b_v=z-s+p(F_v\setminus L_2(v))\). At four \((E_2p)_v=z-s\) and \(b_v=2(z-s)+(Wp)_v,\ W=J-I-R_2-R_2^T\). In particular negative ball errors require \(s/\tau_v>p_v\), even before unused mass. Full completion on \(O_v\) requires
\[
 \max_{\nu\ {\rm as\ in}\ (17)}
 \sum_{k\in L_2} p_k\nu(I_k\cap O_v)\ \ge\ 1-s .
\]
Thus the maximum load at some head is at least \((1-s)/z\), potentially approaching \(q\). At four the support \(P_2\) has additional requirement
\[
 \max_\nu \sum_{k\in L_3}p_k\nu(I_k\cap L_2)\ge1-s-z,\qquad
 p(L_3)\ge(1-s-z)/4,
\]
where the LP columns are all of \(P_2\).

At saturation \(P_{q-1}=O_v\cup F_v\), since otherwise a missing arc towards \(v\) can be inserted. Apply (17) there. Only \(L_{q-1}\) prices need remain. The column at \(v\) receives zero, and some \(k\in I_v\) satisfies
\[
 \nu(I_k\cap L_{q-1})\ge 1+(p_v+\epsilon)/\iota_v .                    \tag{20}
\]
The positively priced rows entering this \(k\) have no common successor in the support. Their total price would then be at most one. These rows lie in \(F_v\) at three and \(L_3(v)\) at four.

**Same-law reverse correction.** For \(\varnothing\ne Y\subseteq I_v\) let \(N=F_v\cap\bigcup_{i\in Y} I_i\). All predecessors of \(Y\) lie in \(I_v\cup N\), by triangle exclusion. For any probability \(y\) with \(B_Y y\le\mathbf1\) from reverse proper CH,
\[
 q p(N)\ge(q-1)p(Y)+p_v+q\big(m^0_v-y^T m^0_Y\big).                  \tag{21}
\]
Indeed the global reverse scores at \(p\) are \(1-q(\epsilon+m^0_i)\). Pair the restricted scores with \(y\) and upper bound the lost mass by \(p(I_v\setminus Y)+p(N)\). Substitute \(q\iota_v=1-p_v-q(\epsilon+m^0_v)\). In particular at three choose a maximum-\(b\) label \(v\) in a bad cut \(X\). For \(j\in O_v\), take \(Y=I_v\cap I_j\cap X\) if nonempty. Then \(N\subseteq F_v\setminus O_j\) and
\[
 3p(F_v\setminus O_j)\ge2p(Y)+p_v .
\]
This uses \(p\) on both sides. It improves the selector estimate at that vertex but does not sum over all \(v\) without a price correction.

### 8.3 The exact ceiling on (25)

At three and four the first half-depth issue is depth two. In the first-failure parametrization \(j=k+2\) this is \(k=0\). There is no inner prefix to average. The nonempty-prefix tests are still available independently. Take \(k=b_0=q-2\) for \(q=3,4\), \(U=P_k(v)\), \(Z=R_{b_0}[U,U]\), \(L=R_2[U,U]\), with **host** distances. For every completed proper support \(X\supseteq U,\ y\ge p\) on \(U,\ y\ge0\) elsewhere, let \(\beta=y(X)-p(U)\). Even the exact completed puncture satisfies
\[
 y(P_2^X(i))-\beta\le p(P_2(i)\cap U)=(Lp_U)_i .
\]
Subtracting the whole bill removes all added mass. Equality is attained separately for each row in the relaxation allowing all proper supersets and all targets. Include exactly the necessary intermediate vertices outside \(U\) from two-step paths to the desired endpoints in \(U\). Those vertices are in the next layer and exclude \(v\) by return exclusion. All are reached. Take \(y=p_X\) and target \(\min B_Xp_X/q>0\), so there is no extra completion cost. A fixed peeling schedule may allow fewer choices and cannot exceed the ceiling.

With exact first term \(Zp_U\), the strongest such master is
\[
 p_U^T(Z+L)p_U\le p(U)^2-\|p_U\|^2
 \quad\text{with slack}\quad p_U^T(J_U-I_U-Z^T-L)p_U.                \tag{22}
\]
Since \(L\ge Z\), this uses the larger entry of the maximum. At saturated three the slack vanishes identically. At four it is exactly the unused part of the orientation \(R_2\) inside \(U\). The same ceiling argument applies to deeper complementary punctures by taking all intermediates whenever their paths avoid the root. Abel summation in (26) rearranges a sum whose best possible value here is already (22). Any contradiction must get incompatible **lower** information from the simultaneous choices of bills, masses or paths.

For a check of (17), replace label 0 of \(C_{q+1}\) by another \(C_{q+1}\), root at the last singleton. All singleton masses are \(1/(q+1)\), all inner masses \(1/(q+1)^2\). At \(O_v\) an optimal completion adds \(q/(q+1)^2\) at every label and an optimal \(\nu\) is constant \(q/(q+1)\). At \(P_k,\ 2\le k<q\), add \(q/(q+1)\) at the last singleton of the prefix and price just that singleton at \(q\). In both cases the cost is \(q/(q+1)\). These controls have \(P=1\).

### 8.4 PROVED conditional fusion with the threshold inequality

Proper weighted CH does **not supply** an all-weight threshold theorem in this argument. Assume the latter on the particular complementary graph \(Y=V\setminus D\), with both parts nonempty. Use an impulse \(u\) supported on \(D\) with \(x=Hu\ge0\). Put \(z=x|_D,\ w=x|_Y\), both zero extended, and \(t=K[Y,D]z_D\). Then \(K_Yw_Y=-t\). At threshold \(a=\sum w\) the clipped residual is \((w_Y+t)_+\). Exactly
\[
\begin{aligned}
 V_Y(w_Y;a)-a^2
 &=\|t\|^2-\|(w_Y+t)_-\|^2-\frac{2(q-1)}h\,w^TKw,\\
 w^TKw&=u^TSz+z^TKz .                                               \tag{23}
\end{aligned}
\]
Indeed \(2w^TKw=h(a^2-\|w\|^2)-q w^TFw\). Expand and use \(w_Y^Tt=-w^TKw,\ w^Tu=0,\ x^TK=-u^TS\).

At three, if \(z\ne0\) is a forward full gap price up to scale, then \(Kz\le-2K^Tz\). Thus \(w^TKw=-w^TKz\ge2z^TKw=2(z^Tu-z^TKz)\). Under the proper threshold hypothesis this forces
\[
 \|K[Y,D]z_D\|^2\ \ge\ 8(z^Tu-z^TKz)+\|(w_Y+t)_-\|^2.                \tag{24}
\]
This gives a concrete boundary cost opposing cone expansion. Even for a proper price support \(D\), extendibility as \(z_D=(Hu)_D\) with \(u_Y=0,\ Hu\ge0\) is an additional constraint. A full-support SNC price leaves no proper complement at all. I have no proof forcing the opposite strict inequality.

**BARRIER.** Equations (17)–(24) explain why the mass normalization alone does not finish the proof. The shell price can concentrate, the master ceiling can be tight, and threshold information is stronger than the available induction hypothesis. Integer completion in the upper half-plane also used strict rounding and small-shell structure. No such loss of a full unit follows from (17).

## 9. PROVED · Exact verification and limits of the search

Run in this directory with the offline venv.

~~~bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn19_uhp_datg_lab.py
~~~

The lab reads the named controls and the Turn 15 fixture constructors. It writes no data files. Numerical inverse updates and random directions propose matrices. All claimed finite signs use integer or rational replay. The cone search perturbs the two cyclic offsets of a five-label tournament, rejects unsuitable inverses, and checks induced prices by exact vertex enumeration. The displayed matrices are verified directly as well.

The flow code clears all denominators, checks capacity, conservation and residual cut equality, and independently recomputes (9) at the cut. A zero optimum includes the empty cut. It proves feasibility. Some nonempty cuts may be tight. For the fixed fixtures the table counts orientations.

| Input | Laws | With debt | Direct failures | Relay failures |
|---|---:|---:|---:|---:|
| Turn 15 compact ten types | 2 | 2 | 0 | 0 |
| Paired and split, \(q=3\) | 4 | 4 | 0 | 0 |
| Paired and split, \(q=4,5,6\) | 12 | 12 | 12 | 0 |
| Thirteen types at five | 2 | 1 | 0 | 0 |
| Heavy family at five through seven | 6 | 0 | 0 | 0 |
| Turn 13 two-step killers | 4 | 4 | 0 | 0 |
| Alternating graphs and two type variants, \(q=3,\ldots,8\) | 36 | 0 | 0 | 0 |
| **Total** | **66** | **23** | **12** | **0** |

For the ordinary pairing with \(a=10^{-3},\rho=10^{-7},\xi=10^{-8},\eta=10^{-10},\tau=10^{-3},N=1+q10^{13}\), the floors of \(10^9\) times the **uncapped** first-copy single-type surplus in the units of (9) are
\[
 -373305,\ -446451,\ -507453,\ -557652,\ -600618,\ -634918,\ -664133
 \qquad(q=4,\ldots,10).
\]
The reverse cut is in the second copy. The direct failure proof for arbitrary \(q\) uses a choice of sufficiently small parameters for each cutoff. The displayed fixed parameters are certified only in the stated finite range.

The dedicated search uses 95 rounds of twelve proposals per seed, seed 190319. At three the first objective is the smallest normalized single-debtor slack with capped links. A separate search at cutoffs three through eight minimizes a normalized relay cut along a greedy deletion chain, recomputing each candidate from its members to avoid cancellation. The final max-flow test includes every subset. The 18 direct-search endpoints give 36 exact orientation tests with no failure. The 40 relay-search endpoints give 80, including 14 direct failures and no relay failure. The counts refer to rounded endpoints and may include isomorphic examples. A floating relay candidate at four disappeared on exact replay. It is excluded from the counterexamples.

Further checks include (2) on 22 legal graphs, (14)–(16) on 4,567 induced tests with repeated subsets allowed, the two clipping identities on proper complements of forbidden strict cycles, literal offset reach versus (8), the primal and dual completions of §8, and the transitive product count with nontrivial stabilizer. A forbidden seed checks algebra only. The lab is not a formal verification of the quantified proofs.

## 10. OPEN · Exact remaining alternatives

For an ordinary outregular failure, (3) demands a strict aggregate excess of arc shortages over squared imbalance. At three the exact shortages before discarding unused mass are \(|O_i\cap O_j|-|F_j\setminus I_i|\). Positive shortages force a sinkless intersection with a very small shared exterior. For a pure weighted failure the same constraint is (2), with the atom correction and both orientations. A successful repayment argument can target the signed aggregate, allowing unused mass and surplus from other arcs.

Direct routing on the given support cannot be a universal theorem above three. Relay routing, direct routing at three, and the genuine path-sensitive cone problem remain open here. An inclusion-minimal negative relay cut in a pure minimum faces the mass and deletion bounds, and at three the induced price, density, local square and selector restrictions simultaneously. I have no contradiction eliminating those remaining cases.

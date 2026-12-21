# Turn 13 · Linear power tests, two edge minimizations and shortcut overlaps

**BARRIER / KILLED.** Both linear two-step conjectures fail on strong prime graphs at **every** cutoff \(q\ge3\). At every \(q\ge4\) a single prime graph can have a negative entry at each power \(1\le t\le\max(q,\lfloor q^2/128\rfloor)\), with the row allowed to vary. In particular no fixed power gives a universal all-cutoff inequality on this class.

**OPEN.** CH(3) and general CH remain unresolved. The counterexamples have \(P>1\) and are unsaturated. The construction leaves open the signs on saturated prime supports, on a hypothetical pure minimum, and at the third power for \(q=3\).

**PROVED.** The same two-step tests are strictly positive on the 9,578-layer example. The quadratic circulation test certifies 17 of 26 admissible controls for weighted A2 and 21 for the two-sided form. Its exact dual separates the effects of the cost and the divergence constraint. A cubic identity in selector fibers improves the coalescence coefficient from \(4/13\) to \(1/2\) without minimality. See the [report](turn13_trackB_report.md) and [exact lab](dag_turn13_trackB_lab.py).

## 1. PROVED · Conventions and the type calculation

Use outgoing adjacency \(A\) of an oriented graph, \(B=I+qA\), \(F=\mathbf1\mathbf1^T-I-A-A^T\), \(h=q-2\). Assume \(B p=B^T r=\mathbf1,\ p,r>0,\ \sum p_i=\sum r_i=P\). The integer determinant is 1 modulo \(q\). Put \(X=\operatorname{diag}p,\ R=BX\) and
\[
 m=Fp-hAp=(P-1)\mathbf1+(\mathbf1-B^Tp)/q,\quad
 D=q m,\quad E=RD,\quad
 {\cal A}(v)=\min_{0\le w\le q p,\ \sum w=1} w^Tv .
\]
Here \(q\)-free means girth greater than \(q\). A module is a set to which every outside vertex has uniform incidence in each direction. Prime excludes proper modules of size at least two. Saturated means no extra directed edge can be added while keeping the girth condition.

By [Turn 11, §2](dag_turn11_trackB.md), for stationary probability \(\pi\) on a strong graph,
\[
 \max_\lambda\{\lambda-q\sum_i p_i(\lambda-v_i)_+\}={\cal A}(v),\qquad
 {\cal A}(Rm)\le\min R^2m\le\min R^3m\le\pi^Tm\le P-1 .        \tag{1}
\]
The first identity follows by filling the smallest costs first, with \(\lambda\) the last used cost. Every row of \(R\) satisfies the caps. The last inequality uses the stationary entropy identity and is strict unless \(p=r\). Costs expressed using \(E\) instead of \(Rm\) scale by \(q\).

### Lemma 1. PROVED · Exact realization by equal types

Use \(n_0\) types of size \(N\). Let \(J\) be a nonnegative integer matrix with \(J_{ii}=1+qk_i\), \(1\le k_i<N/q\), and each positive off-diagonal \(J_{ij}=q h_{ij}\) with \(1\le h_{ij}<N\). The off-diagonal support must be strong and \(q\)-free. Within type \(i\) use the cyclic interval of steps 1 through \(k_i\). From label \(a\) in type \(i\) enter labels \(a,\ldots,a+h_{ij}-1\) modulo \(N\) in type \(j\) for each supported pair. Put
\[
 C=J/N,\quad Cp=C^Tr=\mathbf1,\qquad R=C\operatorname{diag}p,\qquad
 m=(P-1)\mathbf1+(\mathbf1-C^Tp)/q .                           \tag{2}
\]
Here \(p,r\) denote type totals. Each copy has weights \(p_i/N,r_i/N\) by the row and column counts. The individual \(m\)'s are block-constant with the values in (2), and the full transition on block-constant functions is \(R\). Every power and the capped minimum therefore agree with the small calculation. For the cap, summing feasible weights on a type and splitting totals uniformly give both directions.

A short cycle internal to a type is excluded by the step bound. A mixed one projects to a short closed walk after deleting internal steps. The graph is strong by the internal cycles and strong support. For primeness, in a single interval a consecutive edge entering a proper module puts the module inside one successor window. The furthest successor of its last member then distinguishes that member from the first if two are present. A module meeting a type partially and another type at all is impossible. Strong connectivity inside the partial type gives edges in both directions across its internal cut, forcing both directions between that type and the foreign one. Finally any proper union of whole types is distinguished by the strictly partial incidence across a supporting pair. This is the module argument of [Turn 10, §2](dag_turn10_trackA.md). Every such graph is unsaturated, since an omitted pair on an existing directed type edge may be inserted without changing the projected support.

**PROVED · Continuous version.** Write \(K=C/q,\ w=q p,\ W=\sum w_i,\ s=1/q\). Then
\[
 Kw=\mathbf1,\qquad R=K\operatorname{diag}w,\qquad
 q m=(W-q+1)\mathbf1-K^Tw.                                     \tag{3}
\]
For an invertible real \(K\) with both equalizers positive, diagonal in \((0,s)\) and supported off-diagonal entries in \((0,1)\), all strict finite sign conditions persist on actual finite graphs. Take \(N\) large, round \(N K_{ij}\) down on supported off-diagonals and use \(k_i=\lfloor N K_{ii}-1/q\rfloor\) on the diagonal. The realized matrix \(J/(qN)\) tends to \(K\). The solutions and every specified finite power are continuous at this invertible matrix. This argument concerns a finite conjunction of strict inequalities for each fixed \(q\).

## 2. BARRIER / KILLED · Small rational two-step witnesses

**PROVED · Explicit input at three.** Use \(N=133\) and initially \(J=133I+396 A_0\), with zero-based outgoing bit masks
\[
 (48,5,128,70,544,524,19,337,75,270).
\]
Override the following entries, listed as \((i,j,J_{ij})\).
\[
 (1,1,4),(3,1,219),(4,5,378),(6,1,117),
 (8,0,3),(8,3,333),(8,6,255),(9,1,174).
\]
**PROVED · Explicit input at four.** Take \(N=393\) and
\[
 J=\begin{pmatrix}
5&0&0&0&1568&1568&0&0&0&0&0\\
1568&5&0&0&0&0&0&0&0&0&0\\
0&0&393&0&0&0&0&1568&0&0&0\\
0&1552&388&245&0&0&0&1568&0&0&0\\
0&0&0&0&393&1564&0&0&0&1252&1568\\
0&0&1384&0&0&393&0&0&0&1564&0\\
444&4&0&0&1568&0&393&0&0&0&0\\
0&1164&0&0&0&0&1568&393&0&0&0\\
0&784&388&396&0&0&0&1568&393&0&0\\
0&0&1568&1568&0&0&0&0&1568&393&0\\
0&0&656&92&0&1568&0&0&1568&712&393
 \end{pmatrix}.
\]

**PROVED · Rational certificates.** The lab checks the type support by positive reachability and all traces through \(q\), then solves \(Jp=J^Tr=N\mathbf1\). The common total is \(234829315462579662716773259/175686299465351061988334444\) at three and \(23536178891654093900403509237342403/18971104839153950397028738865388077\) at four. The smallest entry among both laws exceeds \(408169/10^9\) and \(7845/10^9\), respectively. Table entries for costs are floors after multiplying by \(10^{12}\).

| \(q\) | order | minimizing type of \(R^2m\) | \({\cal A}(Rm)\) | \(\min R^2m\) | \(\min R^3m\) |
|---:|---:|---:|---:|---:|---:|
| 3 | 1330 | 8 | −10075198198 | −6338453199 | 208227434334 |
| 4 | 4323 | 1 | −2490933862 | −2487403325 | 116139315425 |

At three the minimizing capped vector takes \(3p_1\) at type 1 and the balance at type 7. At four it takes one unit at type 0. The corresponding last costs give dual equality in (1). In particular the \(q=3\) result has a prime positive realization even though its ten-label starting support alone does not describe its incidence densities. At both cutoffs the next power repairs **these particular examples**.

## 3. BARRIER / KILLED · A prime obstruction to every fixed power as an all-\(q\) law

**Theorem 2 · PROVED.** For every \(q\ge4\) there is a finite strong prime \(q\)-free graph with positive right and left equalizers, \(P>1\), such that
\[
 \min_i(R^t m)_i<0\quad
 (1\le t\le L_q),\qquad L_q=\max\{q,\lfloor q^2/128\rfloor\}.   \tag{4}
\]
It follows from (1) and §2 that the two scalar laws fail at every \(q\ge3\). The quantifiers in (4) matter. It disproves a fixed power uniform in the cutoff. It does not exclude a sufficiently large power depending on \(q\).

### 3.1. PROVED · A split type and its first variation

Set \(n=q+1,\ s=1/q,\ \omega=1/(1+s),\ u=s/(1+s)=1/(q+1)\). Start with regular types \(0,\ldots,q\) and \(L=sI+S\), where \(S\) sends row \(i\) to column \(i+1\bmod n\). Adjoin type \(A\). Use \(e=e_{q-1}\), \(h_0=-L^{-1}e\), and let
\[
 K(a)=\begin{pmatrix}L&e\\v(a)^T&s\end{pmatrix},\qquad
 w(a)=\binom{z}{a},\quad z=\omega\mathbf1+a h_0,\qquad
 v(a)=e_q+\frac{1-z_q-sa}{z_0}\,e_0 .                         \tag{5}
\]
Thus \(K(a)w(a)=\mathbf1\), \(W=q+ua\), and \(v(0)=e_q+s e_0\). For sufficiently small rational \(a>0\) all weights are positive and all coefficients are within the allowed closed bounds. The off-diagonal support is strong. Going from \(q-1\) through \(A\) to 0 takes as long as the old route through \(q\), and the detour through both takes longer. No short cycle results. The left solution need not be positive at this stage.

Write \(D(a)=(W-q+1)\mathbf1-K(a)^T w(a)\), \(R(a)=K(a)\operatorname{diag}w(a)\). At zero the regular entries of \(D\) vanish and the new entry is \(u\). The regular part of every \(R^tD\) vanishes there. Also the new entry of \(R^tD\) vanishes there for \(t\ge1\). Let \(g_t\) be the derivative at zero of the regular part of \(R^tD\). Then
\[
 \begin{aligned}
 g_0&=u\mathbf1-L^Th_0-v(0),\\
 g_1&=\omega Lg_0+ue
 =u\mathbf1+\frac{-(1-2s)e_{q-1}+(1-2s)e_q-s^2 e_0}{1+s},\\
 g_t&=(\omega L)^{t-1}g_1\qquad(t\ge1).                       \tag{6}
 \end{aligned}
\]
The extra term \(ue\) comes from the derivative of the transition into \(A\) times \(D_A(0)\). For the second line commute \(L,L^T\) and use \(L h_0=-e\). In particular, for \(1\le t\le q\),
\[
 (g_t)_{q-t}=u-\frac{1-2s}{(1+s)^t}
                 -[t=q]\frac{s^{q+1}}{(1+s)^q}<0 .            \tag{7}
\]
The \(t-1\) transitions starting there can reach \(q-1\) only by moving every time and cannot reach \(q\). They see 0 only by starting there and holding throughout. For the sign it suffices that \((1+1/q)^{t-1}<q-2\). At four, \(125/64<2\), and for \(q\ge5\) use the binomial expansion bounded by \(\sum_{j\ge0}1/j!<3\). Thus a small positive perturbation gives strict negative entries simultaneously.

### 3.2. PROVED · A quadratic range in the cutoff

Suppose \(q\ge128\) and \(t\le q^2/128\). Let \(p_j'\) be the probabilities modulo \(n\) of the number of moves in \(t-1\) independent trials of success probability \(\omega\). Its variance before reduction is at most \(q/128\). By Chebyshev at least \(3/4\) of the mass is on at most \(4\sqrt{q/128}+1\) consecutive integers. Thus \(p_*=\max p_j'\ge(3/20)\sqrt{128/q}\), giving \(p_*^2>2/(q-2)\) and \(n\ge2/p_*\).

Put \(J_*=\max_j(p_j'-p_{j+1}')\), with cyclic indices. Starting at a peak, the next probabilities are at least \((p_*-jJ_*)_+\). If \(J_*<p_*^2/2\), their first \(n\) left rectangles dominate the integral of \(p_*-x p_*^2/2\) on \([0,2/p_*]\), strictly exceeding one. Therefore \(J_*\ge p_*^2/2>1/(q-2)\). At a row \(i\) with \(q-1-i\) realizing that difference, (6) gives
\[
 (g_t)_i\le u-(1-2s)J_* /(1+s)<0 .
\]
There are only finitely many required strict signs for each \(q\), so one positive rational \(a\) works for all of them.

### 3.3. PROVED · Pairing with a transpose copy without losing girth

We give the details because positivity of the reversed law is essential. Distances to \(A\) in the support of (5) label the regular vertices by \(1,\ldots,n\), in order \(q-1,q-2,\ldots,0,q\). Type \(A\) has distance 0. Create two copies with the second reversed and set
\[
 \widehat K=\begin{pmatrix}Y&G\\D_*&Y^T\end{pmatrix},
 \quad G=\delta_* e_Ae_A^T,\quad
 \widehat w=(z',\varepsilon\mathbf1),\quad
 \widehat r=(\varepsilon\mathbf1,z'),\qquad z'=(1+\rho)w(a).
\]
Here \(\rho,\varepsilon,\delta_*>0\) are small. Row-scale \(K(a)+\eta I\) to obtain
\(Yz'=\mathbf1-\varepsilon G\mathbf1\), with \(0<\eta<s\rho\) avoiding the finitely many determinant roots. The old closed row sums against \(z'\) are \(1+\rho\) before adding \(\eta I\). Hence every diagonal is strictly between 0 and \(s\), and every supported cross entry of \(Y\) is strictly between 0 and 1. Require a symmetric \(D_*\) with
\[
 D_*z'=M_*=\mathbf1-\varepsilon Y^T\mathbf1,\qquad
 (D_*)_{ij}>0\ \Longrightarrow\ \operatorname{dist}(i,A)+
                                    \operatorname{dist}(j,A)\ge q-1 . \tag{8}
\]
Then \(\widehat K\widehat w=\widehat K^T\widehat r=\mathbf1\). Any mixed simple cycle uses the unique forward bridge once and a single backward bridge. The two internal paths and (8) give length at least \(q+1\). The support is strong.

**Construction of (8).** Connect \(A\) symmetrically only to distances \(q,q+1\), both entries equal to \(M_{*,A}/(z'_q+z'_{q+1})\) where the subscripts here denote distances. On regular distances use the symmetric pattern
\[
                 i+j\equiv0\text{ or }1\pmod n .
\]
Every such sum is at least \(n\). Start its entries at \((1+s)/2\). At \(a=\rho=\varepsilon=\eta=\delta_*=0\) all demands are met, since \(z'_A=0\) and every regular row has two entries. The regular pattern is connected because composing the two reflections gives translation by one. It has a loop at \(n\). Adjust the symmetric transported masses \(z'_i(D_*)_{ij}z'_j\) along a spanning tree rooted at \(n\), correcting each leaf's residual, then the residual at the root using its loop. The regular weights stay bounded away from zero. Thus all corrections are continuous and vanish at the unperturbed point. Every used entry stays strictly between 0 and 1 for sufficiently small parameters. The loop in this description is an edge between two different copies.

Choose \(a\) first, small enough for this construction and the finitely many negative signs. As \(\rho,\varepsilon,\eta,\delta_*\) tend to zero with \(a\) fixed, the regular first-copy costs and powers tend to those from (5). This follows by multiplication, since the second copy has vanishing mass. Choose small rational \(\rho,\varepsilon,\eta\) with \(Y\) invertible at \(\delta_*=0\). At zero bridge size the full matrix is block triangular with nonzero determinant, so a sufficiently small **positive** rational bridge preserves invertibility and the strict signs. Total mass exceeds \(q\) in (3). Apply Lemma 1. This proves (4) for actual finite primes.

**PROVED · Finite check at four.** The lab uses \(a=10^{-3},\rho=10^{-7},\varepsilon=10^{-8},\eta=10^{-10},\delta_*=10^{-3}\), then \(N=1+q10^{22}\), with the exact rounding of Lemma 1. It recomputes both equalizers after rounding. For \(q=4\) the floors of \(10^{12}(R^tm)_{4-t}\), \(t=1,2,3,4\), are
\[
             -49764487,\quad -29788810,\quad -13809862,\quad -1121765.
\]
The lab also checks (7) and the finite rounded powers through \(q\) at \(q=5,6,7,10\). The proof for arbitrary cutoffs uses (5)–(8), independently of those numerical parameter choices.

**OPEN.** The \(q=3\) sign in (7) is inadequate. The construction does not decide the third power there. The interval completion of a partially filled type pair can change both laws, so saturating the witnesses is not a valid sign-preservation argument.

## 4. PROVED · Exact substitution, hereditary cases and the two-price family

### Theorem 3. PROVED · The two-step law is hereditary for arbitrary interval substitutions

In this section use unnormalized label masses \(w\) with \(Bw=t\mathbf1\), total \(t+d\), \(M_0=B\operatorname{diag}w\). Write
\[
 D^0=(hI+qF)w-ht\mathbf1,\quad
 {\cal F}=M_0D^0,\quad{\cal G}=M_0{\cal F}.
\]
Thus \(Rm={\cal F}/(qt^2)\), \(R^2m={\cal G}/(qt^3)\). For the capped test put
\[
 {\cal T}(w)=t^3{\cal A}(Rm)
 =\min_{\substack{0\le s_i\le w_i\\\sum s_i=t/q}}s^T{\cal F}
 =\max_\lambda\left(\frac tq\lambda-\sum_i w_i(\lambda-{\cal F}_i)_+\right).       \tag{9}
\]
Use \(s_i=tw_i^{\rm cap}/q\) from (1).

Take any outer graph with adjacency \(A_0\). Block \(j\) has internal score \(y_j\), mass \(x_j=y_j+d_j\), and internal weights \(w^j\) in common units. The new score \(t'\) satisfies \(y_j+q(A_0x)_j=t'\). The mean inner deviation in block \(j\) is \(qd_j\) because \((w^j)^T D^{0,j}=q x_jd_j\). Write
\[
 \alpha_j=h(y_j-t')+q(F_0 x)_j,\quad
 \Phi_i=y_i\alpha_i+q\sum_{j\in O_i}x_j(\alpha_j+qd_j),\quad
 S_j=(w^j)^T{\cal F}^j .
\]
Here \(F_0\) is the outer gap matrix. Applying the block rows gives
\[
 \begin{aligned}
 (D^0)'_{iv}&=D^{0,i}_v+\alpha_i,\\
 {\cal F}'_{iv}&={\cal F}^i_v+\Phi_i,\\
 {\cal G}'_{iv}&={\cal G}^i_v+y_i\Phi_i+
                        q\sum_{j\in O_i}(S_j+x_j\Phi_j).         \tag{10}
 \end{aligned}
\]
For the third power apply the same block rule once more, replacing \({\cal F}^i,\Phi_i\) by \({\cal G}^i,{\cal G}'_{iv}-{\cal G}^i_v\). For the capped test the exact scalar transformation is
\[
 {\cal T}'=\max_\lambda\left\{\frac{t'}q\lambda
       -\sum_{j,v}w_v^j(\lambda-\Phi_j-{\cal F}^j_v)_+\right\}. \tag{11}
\]
This retains a single global threshold.

Assume each block has positive left and right equalizers and \({\cal G}^j\ge0\). For its left equalizer \(r^j\) normalized by \((B^j)^T r^j=\mathbf1\) one has \(S_j=(r^j)^T{\cal G}^j\ge0\). Also
\[
 S_j=q y_j x_j d_j-\sum_v w_v^j(D_v^{0,j}-qd_j)^2 ,
\]
by (1) or direct expansion. Hence \(d_j\ge0\). For the outer interval \(C_N^{1,\ldots,k}\), \(N\ge qk+1\), [Turn 1, Theorem B, (8)–(10)](dag_foundation.md) gives positive masses and \(\Phi_i\ge0\). The same existence result on reversal supplies the left law. Consequently \({\cal G}'\ge0\) by (10), and the old entries are nondecreasing in common units. Induct at every node of a finite interval tree. This includes several occupied blocks and slack intervals. A singleton leaf is allowed.

**PROVED · A threshold that survives one occupied block.** Suppose (9) has a nonnegative dual value at some \(0\le\lambda\le qtd\), with \(d\ge0\). Insert that graph at block 0 of any such interval, and balanced tight graphs elsewhere. Then the **same** \(\lambda\) certifies the new test and satisfies \(\lambda\le qt'd'\), where \(d'=\sum x_j-t'\).

In fact \(x_j\ge t\) for all \(j\). To see this, the equation \(B_0 x=t'\mathbf1+d e_0,\ x_0=t+d\) makes \(x_j=t+a_jd\) for constants depending only on the interval. These are nonnegative for arbitrary ratios \(d/t\ge0\) by the stationary construction in the proof of Turn 1, Theorem B, which accepts arbitrary inner totals \(1+d/t\). Thus \(a_j\ge0\). All \(y_j\ge t\) too. For \(i\notin\{0,1,\ldots,k\}\), the distance \(N-i\) is at most \(N-k-1\). If it is at most \((q-1)k\), the excess \(d\) lies in one of the successor windows \(W_0,\ldots,W_h\) of Turn 1, (10). Its contribution to \(\Phi_i\) is at least \(qtd\) by the invariant weights \(1,q,\ldots,q\) and the entrywise floor \(t\) on the testing vector. Otherwise \(x_0\) occurs in the leftover gap window and contributes at least \(qtx_0\). Thus these blocks cost nothing in the positive parts of (11). The old terms do not increase, and the possible cost from blocks \(1,\ldots,k\) is at most \(\lambda\sum_{j=1}^k x_j=\lambda(t'-t)/q\). This proves the sign. The bound on the threshold follows from \(t'd'\ge td\) in [Turn 10, (22)](dag_turn10_trackA.md).

**PROVED · Finite scope.** All 26 admissible controls have such a threshold, taking the first cost at which the cap is filled in (9). Consequently they pass after any number of further single-occupied interval wraps. By (10) arbitrary interval trees over these leaves pass the pointwise second-power test as well.

**OPEN.** Equation (11) does not show unrestricted inheritance of the capped sign with several occupied blocks. A certificate at a fixed score in a single block need not serve as the optimal threshold of a different block.

### PROVED · The near-tight two-price family does not kill either sign

Use exactly [Turn 10, §4, (10)](dag_turn10_trackA.md). With \(s_0=2qt,\ N=qk+1,\ E_0=(M+1)(s_0-1)\), the order and degree are \(n=N(M+1)s_0,\ d=kE_0+(M+1)t\). Write \(T=1+qd,\ \Delta=n-T=q(M+1)(k+t)-1\). Here \(p_i=1/T\) and the indegree deviations are \(-Mt,t\) on heavy and light labels. On the two classes let \(H\) denote the heavy set. Then
\[
 m=\frac{\Delta-t}{T}\mathbf1+\frac{(M+1)t}{T}\mathbf1_H,\quad
 R\mathbf1_H=\beta\mathbf1+\alpha\mathbf1_H,\quad
 \beta=\frac{qk(s_0-1)}T,\quad\alpha=\frac{1+qt}T .
\]
Each row has \(k(s_0-1)\) heavy external exits. A heavy row adds \(t\) heavy internal exits and a hold. For every integer \(a\ge0\),
\[
 {\cal A}(R^a m)=\min R^a m
   =\frac{\Delta-t+(M+1)t\beta\sum_{j=0}^{a-1}\alpha^j}{T}>0 .  \tag{12}
\]
The light labels attain the minimum and have total cap \(q n M/((M+1)T)>1\). The order excess already pays for the worst indegree deviation before any averaging.

## 5. PROVED · The exact minimizing tail on the 9,578-layer graph

Use the largest-\(W\) rounding of [Turn 3, §1, (37)](dag_turn3.md) for 3,578 seven-block substitutions around the crown \(C=\text{base10}[1\gets S_5]\), followed by the 6,000 four-cycle substitutions from [Turn 7, §2](dag_turn7_dagt.md). All weights are in common units with initial score 1. Write \(T=t_{3577}\) for the score **before the last seven-block step**, \(d\) for its incoming excess, \(u\) for the chosen auxiliary atom. Write \(t_0,d_0\) for the output of that last step. Use \(t_j,d_j\) from then on for the four-cycle steps only. Let \(m_*=6000,\ t_f=t_{m_*},\ d_f=d_{m_*}\).

### Theorem 4. PROVED · Strict signs with rational enclosures

Let \(a=6\) denote the inherited crown label. Then
\[
 \left|\frac{t_f^3}{T^2}{\cal A}(Rm)-\frac1{200}\right|<10^{-40},
 \qquad
 \left|\frac{t_f^3}{T^2}(R^2m)_a-\frac{49}{4000}\right|<10^{-40}.       \tag{13}
\]
In particular the entire vector \(R^2m\), and every later power, is strictly positive. In units of \(10^{-20}\), the floors of the quantities below are
\[
 \begin{array}{c|r}
 T/7^{3577} &114203901596978947223\\
 7^{3577}4^{18000}{\cal A}(Rm)&1276423946237951\\
 7^{3577}4^{18000}(R^2m)_a&3127238668282981 .
 \end{array}
\]
These are finite rational intervals for the prescribed rounding, with upper endpoints one unit above the displayed integers.

**Last seven-block transition.** Write
\[
 v=(1,-27,729,-720,477,-237,78)/2107,\quad
 c=T+(1-v_0)d-v_2u,\qquad x_j=c+v_{j-2}d+v_j u
\]
with cyclic indices. Set \(y=x-d e_2-u e_0\). Then \(t_0=7c,\ d_0=(d+u)/7\). In the following formulas \(F_j\) denotes the common fresh \({\cal F}\) value at \(j\ne2\), and \(D_j\) the block mean of \(D^0\). With \(\Phi\) the old-label increment,
\[
 \begin{aligned}
 D_j&=y_j-y_{j+2}+3(x_j-y_j),\\
 F_j&=y_jD_j+3x_{j+1}D_{j+1}+3x_{j+2}D_{j+2}\quad(j\ne2),\\
 \Phi&=((x_4-T)^2+(x_3-T)^2+(x_4-x_3)^2)/2,\\
 {\cal G}'_a&={\cal G}_a+T\Phi+3x_3F_3+3x_4F_4 .                \tag{14}
 \end{aligned}
\]
The old block is 2. These identities follow from the window equations and (10). The coefficients of \(T\) in \(F_j\), in order \(0,1,3,4,5,6\), are
\[
             6d+3u,\quad6d,\quad3u,\quad3u,\quad3d+6u,\quad3d+6u .
\]
The small tie is resolved by \(90601(F_3-F_4)=-4536d^2+1890du+14364u^2>0\) for \(u>d>0\).

**The outer four-cycles.** At step \(j\) let \(X_{ij}=t_j+(27,18,21)_i d_j/20\) for \(i=1,2,3\). Direct substitution gives
\[
 \begin{aligned}
 d_{j+1}&=d_j/4,\qquad t_{j+1}=4t_j+81d_j/20,\qquad 3X_{1j}=t_{j+1}-t_j,\\
 \Delta{\cal F}_{\rm old}&=729d_j^2/400,\qquad
 \Delta{\cal G}_{\rm old}=(729t_j+243X_{1j})d_j^2/400 .
 \end{aligned}                                                   \tag{15}
\]
The new type 1 has birth \({\cal F}=81d_j^2/400\) and final value
\(81d_j^2/250-(243/125)d_f^2\). The other two birth values are at least \(3t_jd_j\). Every core entry gains the common increment \(A_*=(243/125)(d_0^2-d_f^2)\).

For exact geometric sums put \(B_*=t_0+27d_0/25,\ L_r=(1-4^{-rm_*})/(1-4^{-r})\), \(Z=B_*d_0^2L_1,\ W=d_0^3 L_3\). Then \(t_j=B_*4^j-27d_j/25\). The total addition to \({\cal G}_a\) is
\[
 \frac{243}{400}(4Z-297W/100).
\]
The total weighted final cost of all labels 1 is
\[
 J_1=\frac{81}{250}(Z+27W/100)-\frac{243}{125}d_f^2(t_f-t_0)/3 .
\]
Both quantities are nonnegative and below \(T\). In particular the first outer layer contributes at scale \(t_0d_0^2\), whereas the final seven-block contribution in (14) is at scale \(T^2\). An isolated negative holding term \(w_a{\cal F}_a\) cannot describe the sign of that row.

**Exact breakpoint.** All outer labels 1 together weigh \((t_f-t_0)/3\). A minimizing choice in (9) takes those labels, the entire predecessor graph of mass \(T+d\), the fresh seven-block label 1 of mass \(x_1\), and
\[
                  S=t_0/3-(T+d)-x_1
\]
from fresh seven-block label 4. Here \(0<S<x_4\). To verify the order let \(\eta=10^{-60}\). In the last 31 seven-block steps the excess and atom are within \(10^{-70}\) of \(1/3000,1/500\), respectively. Indeed the floor error above \(1/500\) is at most \(13\cdot10^{-6}/t\) at incoming score \(t\), and \(t>6^j\) after \(j\) steps. Start at step 200 and use 100 contractions \(d'=(d+u)/7\). The quadratic remainders in the fresh formulas and \(\Phi\) are below 1 in absolute value by their coefficient sums on \(|d|,|u|\le1/100\). Thus, in units of the incoming score, \(x_j,7c,F_j\) are within \(\eta\) of \(1,7\) and their indicated limiting slopes. The latter are \(0.008,0.002,0.006,0.006,0.013,0.013\), with the exact strict tie resolution above.

For the older labels freeze eight transitions before the last input \(T\). The bound \(|D^0|<900\) from Turn 7 bounds their costs then by \(900T/6^8\). Later births before the last input cost at most \(0.014 T/6+1\), and each inherited increment costs at most one. Hence all inherited costs lie below \(F_4\) at the last step. The later common increment does not change that comparison. Outer labels 2 and 3 have birth cost at least \(3t_0d_0>F_4+A_*\), since \(t_jd_j\) increases and \(3\cdot7/3000>0.006\). All outer 1 costs are below the breakpoint. No ordering among the fully included labels is required.

Writing \(V_{\rm prev}=\sum w_i(D_i^0)^2\) at score \(T\), the exact value of (9) is therefore
\[
 \boxed{\ t_f^3{\cal A}(Rm)=
 J_1+(t_0/3)A_*+3d(T+3d)(T+d)-V_{\rm prev}
 +(T+d)\Phi+x_1F_1+S F_4.\ }                                  \tag{16}
\]
The variance enters through \(S_j\) in (10). Since \(V_{\rm prev}\le900^2(T+d)\), division by \(T^2\) leaves \(3/3000+0.002+0.006/3=1/200\) with error below \(10^{-40}\). The lab checks the two rational endpoints including all remainders.

**Tracked row.** In (14) write \(H={\cal G}_a/T^2\) at an incoming score \(T\). The update is \(H'=(H+I)/(7c/T)^2\), where \(I=\Phi/T+3(x_3/T)(F_3/T)+3(x_4/T)(F_4/T)\) differs from \(0.036\) by less than \(20\eta\) on the last 31 steps. The limiting affine update fixes \(3/4000\). Applying the contraction bound \(1/36\) for 30 steps from \(|H|\le900\), then (14) once, gives \({\cal G}'_a/(3T^2)=49/4000\) within the error in (13), including (15). Finally \(t_f/(4^{6000}T)\) differs from 7 by less than \(2\eta\). The lab computes the first 65 roundings using exact fractions. The remainder for \(T/7^{3577}\) is bounded by \(7/(6\cdot7^{65})\), by summing the absolute increments of the rescaled scores. This gives the absolute enclosures without expanding the graph or truncating an uncertified infinite series.

## 6. PROVED · A common dual for four edge tests

Use the two mass forms of [Turn 11, Theorem 12](dag_turn11_trackB.md). Denote vertex masses by \(\mu>0\), oriented incidence by \(D_e\) with a plus at the tail and a minus at the head, and conductances by \(c>0\). Put \(L_c=D_e\operatorname{diag}c\,D_e^T\), \(\delta=q(P-1)\), \(\xi=\mathbf1-B^Tp,\ \xi^\star=\mathbf1-Br\). In both cases the exact quadratic form is
\[
 Q_\delta(w)=\sum_{ij}c_{ij}(w_i-w_j)^2+
                       \sum_i(\delta\mu_i+b_i)w_i^2 .          \tag{17}
\]
For \(q(Xw)^T Q_p Xw\), \(Q_p=\operatorname{diag}(Fp/p)-h(A+A^T)/2\), use the original arcs and
\[
 \mu=p,\quad c_{ij}=hq p_i p_j/2,\qquad b_i=q p_i\xi_i/2.
\]
For \(\mathcal L\), use the two copies, \(i_L\to j_R\) on \(B_{ij}>0\), including holds, and
\[
 \mu=(r,p),\quad c_{ij}=h r_i B_{ij}p_j,\quad b=(r\odot\xi^\star,p\odot\xi).
\]
The graphs of conductances are connected, \(\sum b_i=0\), and a residual \(y=F_0-f\) after subtracting an arbitrary signed circulation is exactly an edge vector with \(D_e y=b\).

### Theorem 5. PROVED · Prices, potentials and cuts

Consider the fixed-divergence cost or the free-divergence cost, respectively,
\[
 \Theta_{\rm fix}(g)=\min_{D_e y=b}\max_i\frac{\sum_{e\ni i}g_e(y_e)}{\mu_i},\qquad
 \Theta_{\rm free}(g)=\min_y\max_i
       \frac{(D_e y)_i-b_i+\sum_{e\ni i}g_e(y_e)}{\mu_i} .
\]
Use \(g_e^{\rm sq}(v)=v^2/(2c_e)\) or \(g_e^{\rm rt}(v)=\sqrt{c_e^2+v^2}-c_e\). Write
\[
 \theta_{\rm quad}=\Theta_{\rm fix}(g^{\rm sq}),\qquad
 \theta=\Theta_{\rm free}(g^{\rm rt}).
\]
For \(\lambda\ge0,\ \mu^T\lambda=1\), set \(a_e=\lambda_i+\lambda_j\) on \(e=i\to j\). Then
\[
 \boxed{\ \Theta_{\rm fix}(g)
  =\sup_{\lambda,\phi}\left[b^T\phi-\sum_e H_e(a_e,\phi_i-\phi_j)\right] ,\quad
 \Theta_{\rm free}(g)=\sup_\lambda\left[-b^T\lambda
                      -\sum_e H_e(a_e,\lambda_i-\lambda_j)\right].\ }          \tag{18}
\]
Here
\[
 H_e^{\rm sq}(a,z)=c_e z^2/(2a),\qquad
 H_e^{\rm rt}(a,z)=c_e(a-\sqrt{a^2-z^2})\quad (|z|\le a).
\]
Use zero for \((0,0)\) and infinity when the perspective is outside its domain. For the first dual, take the epigraph variables \(y,t\), nonnegative multipliers \(\lambda_i\) on the constraints at vertices, and the term \(\phi^T(b-D_e y)\). Minimizing over \(t\) imposes \(\mu^T\lambda=1\). Minimizing separately on each edge gives the two convex conjugates above, by differentiation and the endpoint limit. For the second dual replace the equality term by \(\lambda^T(D_e y-b)\). Strict feasibility follows by taking a feasible divergence flow and a large \(t\), so convex duality gives equality. The primal sublevels are bounded in \(y\) by summing the constraints, since divergence sums to zero and both costs grow to infinity.

In the exact free case the penalty reduces to \(c_e(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2\). Thus \(\theta\le\delta\) is equivalent to
\[
        -b^T\lambda\le\delta\,\mu^T\lambda+
           \sum_e c_e(\sqrt{\lambda_i}-\sqrt{\lambda_j})^2
                       \qquad(\lambda\ge0).                   \tag{19}
\]
Taking \(w_i=\sqrt{\lambda_i}\) proves equivalence with (17), since absolute values can only decrease its energy. This also gives an exact nested-cut criterion. For every strictly nested sequence of nonempty superlevel sets \(S_1\supset\cdots\supset S_l\), every \(a_j\ge0\), set \(w=\sum a_j\mathbf1_{S_j}\). For any vertex vector \(v\) write \(v(S)=\sum_{i\in S}v_i\), and \(c(U,V)\) for the conductance crossing two disjoint sets, counting either orientation. The equivalent inequality is
\[
 \sum_{j,k}a_j a_k\left[
 c(S_j\cap S_k,(S_j\cup S_k)^c)
       +(b+\delta\mu)(S_j\cap S_k)\right]\ge0 .                 \tag{20}
\]
Indeed two nested indicator differences have product one exactly on those crossing edges and zero otherwise. Every nonnegative vector has such a decomposition. Testing only a single cut drops cross terms.

**PROVED · Quadratic circulation dual.** Optimizing the scale of \(\phi\) in the fixed quadratic case gives the equivalent criterion for \(\delta\ge0\),
\[
 (b^T\phi)^2\le 2\delta\,(\mu^T\lambda)
     \sum_{e=i\to j}\frac{c_e(\phi_i-\phi_j)^2}{\lambda_i+\lambda_j}
           \quad\text{for every }\phi,\ \lambda>0.              \tag{21}
\]
Boundary prices follow by approximation. This is a potential test for all weighted electrical energies. In particular, with \(C(S)\) the conductance of the cut, a necessary inequality is \(b(S)^2\le 2\delta\mu(S)C(S)\), by taking both prices and potential supported on \(S\). For the fixed square-root case the corresponding necessary bound is \(b(S)^2\le\delta\mu(S)(2C(S)+\delta\mu(S))\), by optimizing the cut potential or by convexity across the cut. In the free quadratic case the exact analogue of (19) uses \(c_e(\lambda_i-\lambda_j)^2/[2(\lambda_i+\lambda_j)]\). It is a stronger requirement, with equality of the two penalties at equal endpoint prices.

### PROVED · Certified minimax results

Every pass or failure below is a rational decision at the exact \(\delta\). For nonzero nonlinear optima a rational interval is reported unless matching exact bounds were obtained. This avoids assuming that a second-order cone optimum must be rational.

| constraint on residual | cost | A2 passes | two-sided passes |
|---|---|---:|---:|
| fixed divergence, total-energy projection only, Turn 11 | quadratic | 17 | 19 |
| fixed divergence, minimax | quadratic | 17 | 21 |
| fixed divergence, minimax | square root | 20 | 21 |
| free divergence, minimax | quadratic | 24 | 26 |
| free divergence, minimax | square root | 26 | 26 |

**BARRIER / KILLED.** Optimizing the original quadratic circulation is insufficient for either form. For Inverse10 and SplitCrown18 even the free quadratic test fails for A2. For the two-sided form none of the 26 needs the nonlinear cost once divergence is free. Conversely the five fixed quadratic failures there persist with square-root cost. Thus a failure of the circulation relaxation alone does not identify which relaxation lost the sign.

**PROVED · Optimum certificates.** For the 12 balanced inputs, \(b=0\) makes both optima exactly zero. On each of the other 14 inputs the next table gives \(\lfloor10^6\theta_{\rm quad}/\delta\rfloor\). A dagger indicates a rational optimum obtained exactly by saturating a one-vertex bound. Each remaining optimum is specified as a coordinate of an isolated algebraic root, with rational lower and upper certificates for the ratio of width below \(10^{-18}\). Both endpoints give the same floor in the table.

| Input | A2 | Two-sided |
|---|---:|---:|
| `Best14` | 2487249† | 883793 |
| `Prime10` | 3754006† | 1092562† |
| `base10[1<-S5]` | 1142913† | 944398 |
| `C1(C2(C))` | 1291871† | 567161† |
| `Z31edit` | 68160† | 25932† |
| `Mirror14` | 2812119† | 1104731 |
| `Mirror10` | 3754006† | 1092562† |
| `Arc12` | 2697470† | 837695† |
| `nested` | 67397 | 28144† |
| `C5[C5,C5,1,1,1]-e` | 36797 | 21044 |
| `Inverse10` | 1184576 | 16910272 |
| `Shift10` | 720740 | 970585 |
| `SplitCrown18` | 1355463 | 10592875 |
| `C6[C7,1,1,1,1,1]` | 35738 | 22368 |
For a single vertex \(i\), Cauchy gives the lower bound \(b_i^2/(2\mu_i\sum_{e\ni i}c_e)\). Equality there prescribes its incident oriented flows up to the incidence signs. The lab fixes those edges, solves remaining divergence using spanning forests, and verifies all vertex inequalities at the same bound. In the other cases interior Newton iterations propose a residual, prices and a potential. Rational rounding followed by exact leaf elimination gives a feasible residual and hence an upper bound. Positive rational prices normalized by \(\mu^T\lambda=1\) and an independently rounded potential give the lower bound (18). All comparisons are by rational arithmetic. The square-root variant uses lower endpoints from integer square roots at scale \(10^{25}\) and upper endpoints one unit higher, with the appropriate direction of each bound. The original forms are checked by positive rational comparison vectors with nonnegative residual in (17). No convergence claim for the numerical search is needed.

**PROVED · Exact isolation for the remaining 14 quadratic optima.** The lab supplies a second, independent certificate for each of the entries without a dagger. It uses the following square rational system. Let \(A_*\) be the proposed set of positive vertex multipliers and collapse each connected component induced by the other vertices to one node. Keep all edges meeting \(A_*\). The other edges will be used only for divergence repair. Fix one potential to zero, extend each potential constantly over its component, and put \(\lambda=0\) off \(A_*\). Write
\[
 r_e=\lambda_i+\lambda_j,\qquad v_e=(\phi_i-\phi_j)/r_e,\qquad y_e=c_e v_e .
\]
Impose divergence \(b\) on each node of the collapsed graph, summing \(b\) over the component and omitting the grounded equation. Impose the active load equalities \(\sum_{e\ni i}c_e v_e^2/2=t\mu_i\) and \(\mu^T\lambda=1\). These are the equations \(F(z)=0\) in the ungrounded potentials, positive multipliers and \(t\). They are rational with strictly positive denominators on the certified box.

For each input the lab prints, in certificate mode, the partition, rational center \(z_0\), radius \(r=10^{-22}\) in maximum norm and rational matrix \(B_*\). It checks
\[
 \|B_*F(z_0)\|_\infty<r/2,\qquad
 \sup_{\|z-z_0\|_\infty\le r}\|I-B_*F'(z)\|_\infty<1/2 .
\]
Indeed \(|\Delta v_e|\le d_e=2r(1+|v_e|)/(r_e-2r)\), with the right side computed at the center. Nonconstant Jacobian contributions are signed \(c_e/r_e\) times \(1,v_e,v_e^2\). A common absolute variation bound per edge is
\[
 \left(\frac{c_e}{r_e-2r}-\frac{c_e}{r_e}\right)(1+|v_e|+d_e)^2+
               \frac{c_e}{r_e}(2+2|v_e|+d_e)d_e .
\]
Sum over edges and multiply by the dimension for a row norm bound. Thus \(z\mapsto z-B_*F(z)\) contracts the closed box into itself. The derivative bound implies \(B_*\) is invertible, so its unique fixed point solves the system. Clearing denominators yields an isolated nonsingular polynomial root over the rationals.

Keep inactive off-tree flows rational and solve the remaining equations by leaf elimination inside each collapsed component. The missing equation at its root follows from the component divergence. The lab bounds each change from the center on a tree edge by \(2\sum_e c_e d_e\), since the tree residual is a sum over a subtree. All inactive loads lie strictly below \((t_0-r)\mu_i\) even with these errors. Thus the isolated solution extends to a feasible flow. Equality in every priced conjugate in (18) and every active load proves global optimality. This supplies exact root specifications even when a rational optimum was not identified.

## 7. PROVED · Spectral estimates in the uniform class

### Theorem 6. PROVED · The gap controls the stationary and Green costs on the same scale

Let \(A\mathbf1=d\mathbf1,\ T=1+qd,\ p=\mathbf1/T,\ c_i^-=d_i^--d,\ |c_i^-|\le t d\). Here \(c^-\) denotes the signed deviation vector, distinct from edge conductances. Put \(L_S=\operatorname{diag}(2d\mathbf1+c^-)-(A+A^T)\) and suppose \(L_S\succeq \gamma d I\) on constants' orthogonal complement. In the tight case \(n=T\) this holds for \(t\le1\) by [Turn 11, Theorem 5](dag_turn11_trackB.md) with
\[
 \gamma=\frac1{6[4096(q+1)]^2}.
\]
For \(q=3\) one may instead use \(1-2t+1/d\) when positive. The following comparison also works off tightness whenever the stated gap is available.

In general let \(\lambda\) be the first positive generalized eigenvalue of \(L_c\) with mass \(\mu\), \({\cal B}=b^TL_c^\dagger b,\ k_\pm=\max_i(\pm b_i/\mu_i)\) and \(k=\max(k_+,k_-)\). For \(\theta\) from (19), [Turn 11, (32)](dag_turn11_trackB.md) gives
\[
 \theta(\lambda+\theta-k_-)\le \lambda{\cal B}/\sum\mu_i
 \le\theta(\lambda+\theta+k_+).
\]
For completeness, at the positive ground state of \(L_c+\operatorname{diag}(b+\theta\mu)\), eliminate the mass-mean-zero space. Its restricted form is positive definite by connectivity, and the constant-direction Schur complement is zero. Thus \(\theta\sum\mu_i\) is the inverse energy of \(b\) on that subspace. Compare there with \(L_c\) using the gap and \(0\le\theta\le k_-\). The lower comparison is automatic if its factor is nonpositive. In particular
\[
 \frac{\lambda}{\lambda+2k}\frac{\mathcal B}{\sum\mu_i}
 \le \theta \le
 \frac{\lambda}{\lambda-k}\frac{\mathcal B}{\sum\mu_i}
                \quad(k<\lambda\text{ for the upper bound only}).       \tag{22}
\]

**PROVED · A2.** Direct substitution gives
\[
 \lambda=\frac{hq}{2T}\lambda_2(L_S),\quad
 k=\frac{q^2}{2T}\|c^-\|_\infty,\qquad
 \frac{{\cal B}}P=\frac{q^3}{2h nT}(c^-)^TL_S^\dagger c^- .
\]
Use \(\lambda_{\max}(L_S)\le(4+2t)d\). For \(\eta=qt/(h\gamma)<1\),
\[
 \frac{q^3\|c^-\|^2}{2h nT(4+2t)d(1+2\eta)}
 \ \le\theta\le\
 \frac{q^3\|c^-\|^2}{2h nT\,\gamma d(1-\eta)}.                   \tag{23}
\]
The lower bound holds for all \(\eta\). An independent lower bound uses \(x_i=\sqrt{p_i\pi_i}\) and [Turn 11, (27)](dag_turn11_trackB.md). Its test vector \(w=X^{-1}x\) has mass norm one. Write \(D_{\rm ent}=P-1-M=\pi^Tc^-/T\), and \(J_{1/2}=\sum_{i\to j}\pi_i p_j\psi(\sqrt{\pi_j/\pi_i})\), \(\psi(v)=v-1-\log v\). Then
\[
 \theta\ \ge\ \delta-q(M-hJ_{1/2})
     =q D_{\rm ent}+qh J_{1/2}\ \ge q D_{\rm ent}.              \tag{24}
\]
At tightness this is \(-qM+qhJ_{1/2}\). It explains why a small stationary deficit does not by itself prove the full form positive. For example the exact local bound in (21) gives the additional restriction
\[
 \theta_{\rm quad}\ge
 \max_i\frac{q^3(c_i^-)^2}{4hT(2d+c_i^-)} .
\]
This depends on the worst vertex, while the small-\(t\) bounds for \(\theta\) use the mean squared imbalance.

**PROVED · Two-sided form.** Set \(W=\operatorname{diag}(r)B\operatorname{diag}(p)\) and \(Z=\operatorname{diag}(\sqrt r)B\operatorname{diag}(\sqrt p)\). Normalizing the bipartite Laplacian by its masses gives diagonal blocks \(hI\) and off-diagonal blocks \(-h Z,-h Z^T\). Hence
\[
 \lambda_b=h(1-\sigma_2(Z)),\qquad
 \lambda_b\ge\frac{h q\min_i r_i}{2T}\lambda_2(L_S).
\]
Indeed the right singular gap \(1-\sigma_2^2\) is the minimum ratio \(\sum_i r_i\operatorname{Var}_{R_i}v/\sum_j p_jv_j^2\) for \(p^Tv=0\). In each row just the hold–arc pairs contribute \(q\sum_{j\in O_i}(v_i-v_j)^2/T^2\). Divide by \(1+\sigma_2\le2\). This retains the small-price loss explicitly.

For \(\Xi=\sum_i r_i(1-(Br)_i)^2+q^2\|c^-\|^2/T^3\), the normalized squared norm of the load before dividing by total mass is \(\Xi=\sum b_i^2/\mu_i\). The largest normalized Laplacian eigenvalue is \(2h\), so
\[
  \Xi/(2h)\le{\cal B}\le\Xi/\lambda_b,\qquad
  \frac{\Xi}{2P(2h+2k)}\le\theta,\qquad
  \theta\le\frac{\Xi}{2P(\lambda_b-k)}\quad(k<\lambda_b).         \tag{25}
\]
For the middle inequality use the inverse-energy formula directly. The largest eigenvalue of the shifted restricted form is at most \(2h+2k\). In particular at tightness \(\theta>0\) for either form whenever \(c^-\ne0\), and \(c^-=0\) gives \(r=p\) and zero potential. A gap bound on the original graph alone does not give the same lower bound on the bipartite gap by this argument.

**PROVED · Short walks and the gap hypothesis.** The needed cut expansion in Turn 11 uses the girth exclusions, including the three-step ball disjoint from the root and its predecessors for \(q=4,5\). The direct tensor check for the stationary evaluation is
\[
 (R^2)_{ij}=p_j\left([i=j]p_i+q A_{ij}(p_i+p_j)
                          +q^2\sum_k A_{ik}p_k A_{kj}\right).
\]
It vanishes for \(j\to i\), including every transitive and gap contribution separately. This supplies genuine zeros but does not fix the sign of the remaining weighted sum, as §2 shows.

**OPEN.** At \(\delta=0\), (23)–(25) quantify the cost of a nonzero imbalance. They do not prove the cost must vanish. In particular the near-tight family in (12) cannot justify discarding exact tightness or replacing \(\min r_i\) by a uniform constant.

## 8. PROVED · A cubic fiber identity and a stronger coalescence bound

Let \(\sigma(i)\in O_i\) be any selector. At a root \(i\) put \(T_i=\bigcup_{a=1}^{q-2}O_{\sigma^a i}\), \(\mu_i=p(O_i\cap T_i)\), \(U_i\) the complement of \(\{i\}\cup I_i\cup O_i\cup T_i\), and \(e_i=p(U_i)\). In this section \(E_0=\sum p_i e_i,\ U=\sum p_i\mu_i\). Let \(D_a\) be the unordered collision mass of distinct pairs under \(\sigma^a\), \(V_a=\|p-(\sigma^a)_*p\|^2/2\). Denote by \(L_0\) the sum with weights \(p_i\) of the out-row mass counted with multiplicity less the union mass. Thus \(L_0=U\) at three. By partitioning the vertices at each root, as in [Turn 11, (15)](dag_turn11_trackB.md),
\[
 qP(P-1)=q(E_0-L_0)-\sum_{a=1}^{q-2}D_a+\sum_{a=1}^{q-2} V_a .   \tag{26}
\]

### Theorem 7. PROVED · No minimum-order assumption is needed

For every such selector \(q(E_0+U)\ge D_1\). Consequently
\[
 qP(1-P)+\sum_{a=1}^{q-2}V_a
 \le q(L_0+U)+\sum_{a=2}^{q-2}D_a,\qquad
 \boxed{\ q=3\ \Longrightarrow\ U\ge\tfrac12 P(1-P)+V_1/6.\ } \tag{27}
\]
At three, at least one collision forces strictness in the boxed inequality. This improves \(4/13\) in [Turn 11, (25)](dag_turn11_trackB.md) for the \(P<1\) target.

**Proof.** Fix a nonempty fiber \(S=\sigma^{-1}(j)\) of mass \(s=p(S)\). Its later union \(T_i=T\) is common and disjoint from \(S\), by the return through \(j\). Within \(S\) write
\[
 m_i'=p(O_i\cap S),\quad n_i'=p(I_i\cap S),\quad G_i=p(F_i\cap S),
 \qquad \lambda_i=p_i+q(m_i'+\mu_i).
\]
Let \(D\) count all unordered distinct pairs in \(S\) by mass and \(D_g\) its gap pairs. Write \(E_S,U_S\) for the fiber contributions. Clearly \(e_i\ge G_i\). For an internal arc \(i\to k\), \(O_k\) misses \(i\) and \(I_i\) by orientation and triangle exclusion. The exterior exits \(W_k=O_k\setminus(S\cup T)\) therefore lie in \(W_i\cup(U_i\setminus S)\). Since \(p(W_i)=(1-\lambda_i)/q\), the exact nonnegative residual is
\[
 d_{ik}=q(e_i-G_i)-\lambda_i+\lambda_k
       =q\,p((W_i\cup(U_i\setminus S))\setminus W_k).
\]
Define
\[
 {\cal R}_S=2qsD_g-sD+
   \sum_{i\to k\text{ in }S}p_i p_k[p_i-p_k+q(m_i'-m_k')].
\]
Multiplying the residuals by \(p_i p_k\) and collecting terms gives
\[
 \begin{aligned}
 q s(E_S+U_S)-sD
   ={}&{\cal R}_S+\sum_{i\to k\text{ in }S} p_i p_k d_{ik}\\
     &+q\sum_{i\in S}p_i\big[(e_i-G_i)(s-m_i')
                        +\mu_i(s+m_i'-n_i')\big].              \tag{28}
 \end{aligned}
\]
Here \(\sum p_i G_i=2D_g\). Every displayed term other than \({\cal R}_S\) is visibly nonnegative.

For \({\cal R}_S\) the terms with a repeated label contribute \((q-2)p_i p_k^2\) on an arc \(i\to k\) and \((2q-1)p_i p_k(p_i+p_k)\) on an unordered gap. Each distinct triple contributes its product of masses times
\[
 2q\#\{\text{gap pairs}\}-3+
 2q\#\{\text{common tails of two arcs}\}
       -q\#\{\text{directed two-paths}\}.
\]
The positive path term comes from two orders of the exits in \(m_i'\), the negative one from \(m_k'\). The full list is

| triple | coefficient |
|---|---:|
| transitive | \(q-3\) |
| directed path with gap endpoints | \(q-3\) |
| two arcs with common tail | \(4q-3\) |
| two arcs with common head | \(2q-3\) |
| a single arc | \(4q-3\) |
| independent | \(6q-3\) |
| directed triangle, excluded | \(-3q-3\) |

Thus \({\cal R}_S\ge0\), strictly for \(|S|>1\). Divide (28) by \(s\), sum over nonempty fibers and use (26). This proves (27) and identifies precisely where the triangle tensor intervenes. The proof charges actual overlaps and retains the fiber residuals without a loss parameter.

### Theorem 8. PROVED · The cochain LP and its exact obstruction

At three write \(\Delta=\{ijk:i\to j\to k,\ i\to k\}\), \(\partial[ijk]=[ij]+[jk]-[ik]\), and \(\delta_{ijk}(\ell)=\ell_{ij}+\ell_{jk}-\ell_{ik}\). Use
\[
 \begin{split}
 H&=\min_{\ell\ge1}\sum_i p_i\max_{j\in O_i}
                         \sum_{k\in O_i\cap O_j}p_k[\delta_{ijk}(\ell)]_+\\
  &=\max\left\{\sum_\Delta t_{ijk}:\ \partial t\ge0,\
     0\le t_{ijk}\le p_k y_{ij},\quad y\ge0,\quad\sum_{j\in O_i}y_{ij}=p_i\right\}.
 \end{split}                                                     \tag{29}
\]
The epigraph dual is [Turn 11, (26)](dag_turn11_trackB.md). In brief, give each triple a nonnegative variable above its signed defect, and each root an epigraph variable above every weighted row sum. The root constraints have multipliers \(y_{ij}\) and the defects have multipliers \(t_{ijk}\). Minimizing over lengths gives the boundary sign and the dual mass. Row budgets can be filled without decreasing feasibility. Each feasible boundary is a nonnegative circulation. At a longest selector every overlap has defect at least one. Therefore
\[
 H\ge U_{\min}=\sum_i p_i\min_{j\in O_i}p(O_i\cap O_j)
 \ge\tfrac12P(1-P)+\tfrac16\min_\sigma V_1
\]
on admissible inputs, by (27).

**PROVED · Structural zero test.** Build a digraph whose vertices are arcs, from each shortcut to each of its two legs. Then \(H=0\) iff this digraph is acyclic. Indeed zero cost at an optimum forces each shortcut length to exceed each leg by at least one. Conversely in an acyclic dependency order give arcs without decompositions length one and give each other arc the maximum of one and all the already assigned leg sums. Finite linear programming ensures attainment. This also explains why nonconstant lengths are essential.

**BARRIER / KILLED · Forbidden intervals.** For every \(C_n^{1,\ldots,d}\) with \(n>2d\) give an edge its forward step as length. Every transitive triple is nonwrapping in step coordinates, with equal shortcut and leg sum. The last step has zero overlap. Thus \(H=U_{\min}=0\) even if \(2d<n<3d+1\). For the two forbidden examples \(C_8^{1,2,3}\) and \(C_{29}^{1,\ldots,10}\) the old positive thresholds are \(16/325\) and \(232/12493\). The sign in (27) uses triangle exclusion. The LP alone does not detect these violations.

**PROVED · Tight product.** On \(C_7^{1,2}[C_4^7]\) all weights equal \(1/28\). At a tail take the internal successor. It has the same eight external heads. For each such head sum signed defects around the internal four-cycle. The external edge lengths telescope, leaving the four internal lengths, at least four. Sum over blocks and external heads to get \(H\ge28\cdot8/28^2=2/7\). Lengths identically one attain it, since each common-head count is at most eight. A step-two external successor has exactly one common head, and every choice has at least one, so \(U_{\min}=1/28\). In particular no universal upper estimate forcing \(H=0\) at \(P=1\) is available.

### PROVED · Exact LP results

Here \(C\) is the crown and \(W=C_1(C_2(C))\). Each cell is \(\lfloor10^9 x\rfloor\) for the exact indicated rational, including negative values. The lab prints the fractions before flooring.

| input | \(H\) | \(U_{\min}\) | \(3P(P-1)\) | \(4P(1-P)/13\) |
|---|---:|---:|---:|---:|
| Z31 | 113896296 | 49600000 | 892800000 | −91569231 |
| Mirror14 | 91192034 | 10014858 | 106195982 | −10891896 |
| Best14 | 0 | 0 | 93449053 | −9584519 |
| Prime10 | 70955540 | 4960724 | 131802177 | −13518173 |
| \(C\) | 14622828 | 0 | 478615311 | −49088750 |
| \(W\) | 89582142 | 17687504 | 468694 | −48072 |
| \(C_7^{1,2}[C_4^7]\) | 285714285 | 35714285 | 0 | 0 |
| \(C_8^{1,2,3}\) | 0 | 0 | −480000000 | 49230769 |
| \(C_{29}^{1,\ldots,10}\) | 0 | 0 | −181061395 | 18570399 |
| Marked13 | 67240451 | 17751479 | 0 | 0 |

In particular \(H=1922/16875\) on Z31 and \(125/1859\) on Marked13. For each input the solver uses the integer label count \(n\) to scale the row costs by \(n\) and objective by \(n^2\). HiGHS proposes primal and dual faces. Independent rational elimination recovers both solutions. The lab checks all original length, budget, capacity and boundary inequalities and equality of the two original objectives. This is an exact optimum certificate, including when the face is degenerate.

## 9. PROVED · Verification scope

Run from the directory containing the [lab](dag_turn13_trackB_lab.py).

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn13_trackB_lab.py
```

Add `--certificates` to print full type matrices, rational laws, minimizing fills, flow and price witnesses, isolating boxes and matrices, LP lengths and multipliers, and the masks for the search records. The earlier labs are imported for their controls, linear solvers and exact form verification. Their main programs are not executed.

**PROVED · Finite checks.** The original 26 admissible controls pass all three scalar tests and the six short-cycle controls give strict negatives. The new finite primes are separate cases. The lab checks the differentiation formulas using integer numerators up to the bound in (4) at cutoffs 4 through 50 and at 128, 192 and 257. It also solves the rounded paired systems directly at five cutoffs. It checks the two-price equations at 24 parameter choices. The coalescence code verifies (28) on a minimum first-overlap choice and four further deterministic policies per admissible input. All ten LP optima have equal rational primal and dual objectives. For the 52 quadratic edge problems the 24 zero optima and 14 single-vertex optima are rational. The other 14 have the exact algebraic certificates in §6.

**PROVED · Search protocol and limitations.** At each of \(q=3,4\) the default run includes separate simulated-annealing objectives for the capped tail and the second and third powers. It ranks by the objective divided by the absolute excess with a numerical floor for screening. Each objective makes 3,600 deletion and random maximal-completion proposals, plus 1,200 block proposals for each of an interval and a noninterval exterior pool, with size and empty-change skips. Deleting a random asymmetric set and independently choosing legal new edges avoids imposing degree balance. The module check closes each pair under all vertices that distinguish its members. Such a closure must lie in every module containing the pair. Termination at a proper set is itself a module certificate.

Floating solves select candidates. The lab uses exact solves, power identities and primal/dual fills on the recorded candidates and rechecks girth, signs, saturation and primeness where asserted. On the recorded saturated prime candidates the lower endpoints for the three separately selected ratios, in units of \(10^{-9}\), were \(236871746,295074259,622400154\) at three and \(534734414,594950514,738003542\) at four. These are values at selected graphs, with no claim of a global or exhaustive search minimum. Allowing directed partial incidences between regular types changes the conclusion. The negative witnesses are supplied as exact integer matrices, independent of the numerical density search used to find them.

**OPEN · What remains.** The failures in §§2–3 leave the prime saturated class and a hypothetical least strict obstruction distinct from the examples. At three, the next linear power is still undecided. The full Green forms pass the named controls but the universal sign in (19) is missing. The cubic identity at three forces a positive price for every selector if \(P<1\). It gives no matching upper bound on \(U_{\min}\) or \(H\). None of the numerical checks or algebraic counterexamples establishes or refutes CH itself. The proofs here are mathematical arguments with an exact Python lab, without Lean formalization.


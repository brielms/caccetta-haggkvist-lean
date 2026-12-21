# Turn 22 · Arc variance, relay cuts and threshold deletion

**OPEN · Whole-plane CH.** I have no proof for unrestricted \(q=3\) or general \(q\). The results below have no degree ceiling. The distinction between a least weighted CH failure and a least threshold failure is essential.

* **KILLED.** Dropping all the unused mass \(\gamma\) fails at every cutoff, even on strong outregular graphs of arbitrarily large degree and in the continuous limit. At three the integer excess over the variance is exactly four in one family.
* **PROVED.** At three, minimum internal outdegree at most **one** in every nonempty common out-neighborhood on an arc suffices in an outregular graph. All intersections of order at most six qualify. There are also nonuniform mass tests.
* **PROVED.** Direct repayment at three and relay repayment at every cutoff hold for arbitrary one-sided continuous cycle matrices and for a class of graphs partitioned into cyclically arranged blocks. There is a localized variance test for cyclic cuts and a classification when a selector uses up every internal gap.
* **PROVED / BARRIER.** At three the genuine fractional support problem is CH-hard in both directions. All singleton, arc and price-support deletions admit a common threshold calculation. At three and four an ordinary CH failure already forces a **proper induced threshold failure**. A different proposed intersection of SNC price images fails on saturated graphs.

The [lab](dag_turn22_uhp_datg_lab.py) checks the finite certificates and performs the adversarial searches. General quantifiers are proved in the text. References to weighted SNC use the SNC26 premise and implication of [Turn 16, §3](dag_turn16_uhp_datg.md). The arc counterexamples, cyclic minimum-degree theorem, cycle transport proof and ordinary deletion theorem do not need that premise.

## 1. Setup

Use finite loopless oriented \(D\) of directed girth \(>q\), \(q\ge3\). Rows point to successors. Write \(O_i,I_i,F_i\) for successors, predecessors and gaps excluding \(i\). Use
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad h=q-2,\qquad
 Bp=\mathbf1,\quad p>0,\quad P=\sum p_i,\quad\epsilon=1-P .
\]
Set \(o=Ap=(1-p)/q,\ \iota=A^Tp,\ g=Fp,\ d^-_{\!p}=\iota-o\). A positive left law is required only when specified. A pure minimum means least order of a strict witness \(Ku>0,\ u\ge0\). It has \(H=K^{-1}\ge0,\ p=\epsilon H\mathbf1,\ \epsilon>0\) and proper all-weight CH. See [Turn 19, §1](dag_turn19_uhp_datg.md). I use \(P<1\) as the weighted obstruction. For an ordinary graph of minimum outdegree \(r>0\), the desired inequality is \(n\ge qr+1\).

Let \(R_a\) be Boolean punctured reach through \(a\) steps, with sets \(P_a(i)\). For \(m=\lfloor q/2\rfloor,\ l=q-m,\ T=R_{l-1}\), put
\[
 b=(P-1)\mathbf1+(R_m-R_m^T)p,\qquad
 C_{\rm ball}(X)=\sum_Xp_i b_i+\sum_{i\in X,j\notin X}p_i p_jT_{ij}.
\]
Relay repayment is nonnegativity for all \(X\). Direct repayment restricts links to negative tails and positive heads, with the same capacities \(p_i p_j T_{ij}\). At three \(b=g-o,\ C(X)=\sum_Xp_i g_i-e(X,X)\), where \(e\) counts arcs with product masses.

For each arc take \(U=O_i\cap O_j,\ E^-=F_j\setminus I_i,\ u=p(U),\ e^-=p(E^-)\),
\[
 Z=\left(\bigcup_{k\in\{j\}\cup U}P_h(k)\right)\setminus U,\quad
 M=p(Z),\quad \gamma=o_j-u+e^--M\ge0.
\]
The [Turn 19 identity](dag_turn19_uhp_datg.md) and [Track B heights](dag_turn18_trackB.md) give
\[
\begin{aligned}
 D_{ij}&=p_j-p_i+(q-3)(1-p_j)+q(u-e^-)\\
       &=h-p_i-(q-3)p_j-q(M+\gamma),\\
 z_i&=h p_i+qg_i,\quad \mu=qP-2,\quad V=\sum p_i(z_i-\mu)^2=q^2\sum p_i(\iota_i-o_i)^2,\\
 \widetilde S-V/q&=\epsilon(P-\|p\|^2)+q\sum_{i\to j}p_i p_j\gamma_{ij},
 \qquad \widetilde S=\sum_{i\to j}p_i p_j(D_{ij}+q\gamma_{ij}).             \tag{1}
\end{aligned}
\]
A sign correction matters. At three an empty \(U\) gives \(D=p_j-p_i-3e^-\), which need not be strictly negative. On the directed four-cycle it vanishes. The dropped term on an empty \(U\) equals \(p_j-p_i\).

## 2. KILLED · The dropped sum at every cutoff

### Theorem 1 · An exact outregular family

For an \(R\)-outregular graph divide (1) by \(q/(1+qR)^3\). The proposed upper sign becomes
\[
 \mathcal Z:=\sum_{i\to j}(hR-|Z_{ij}|)\ \le\ \mathcal V:=\sum_i(d_i^--R)^2 .
\]
Fix \(k=q+2,\ r\ge q+2,\ d=(0,\ldots,0,1,1)\) of length \(k\). Subscripts below are cyclic. Form \(D_0\) on a directed \(k\)-cycle of cells, with complete consecutive joins, cell sizes \(N_i=r-d_{i-1}\), and a directed cycle inside cell \(i\) if \(d_i=1\), independent otherwise. Put \(b_0=kr-2\). The final graph is
\[
 D=C_{q+1}[D_0,\ldots,D_0],\qquad n=(q+1)b_0,\qquad R=b_0+r .
\]
Both levels are strong at the graph level and every cycle either stays in a cell or goes around its quotient. The shortest internal cycle has length at least \(r-1>q\). Every out-neighborhood in \(D\) is sinkless since it includes the next full block and every remaining member points there. We have \(n-1-qR=2r-3>0\). Exactly
\[
 \boxed{\mathcal Z=(q+1)h((k-1)r-1),\qquad
        \mathcal V=(q+1)(4r-2).}                                      \tag{2}
\]
In particular the difference is four at three and strictly positive for all higher cutoffs.

**Proof.** In \(D_0\), on a cross arc from \(i\) to \(i+1\) the \(h\)-step union after removal has \(h d_{i+1}\) internal labels of the head cell and the next \(h\) entire cells. The extra start in the head cell when \(d_{i+1}=1\) extends the internal interval by one, which is removed. On an internal arc in \(i\), the common successors are the next entire cell. After removal the union consists of \(h d_i\) internal labels and cells \(i+2,\ldots,i+q-1\). Thus, writing \(L_i=\sum_{a=2}^{q-1}d_{i+a}\),
\[
 \mathcal Z_0=\sum_i(r-d_{i-1})[r L_i-h((r-d_i)d_{i+1}+d_i^2)]=h(1-r).
\]
Indeed \(\sum d_i=2,\ \sum d_i d_{i+1}=1\), all correlations at lags \(2,\ldots,q\) vanish and there is no triple of consecutive ones. The indegree error is \(d_i-d_{i-2}\), with squared sum \(4r-2\) over labels. Also
\[
 \sum_{j\in D_0}((q-1)r-|P_{q-1}(j)|)
 =\sum_i N_i\left(\sum_{a=1}^{q-2}d_{i+a}-h d_i\right)=h .
\]
For an internal arc of an outer block the common set adds the next entire block. The union in \(Z\) adds \(h\) whole blocks after that one, so the old shortage is unchanged. For an outer cross arc the common set is the internal successor set of the head \(j\). The internal part left in \(Z\) is \(P_{q-1}^{D_0}(j)\setminus O_j^{D_0}\). There are \(h\) additional whole blocks, so the last displayed shortage occurs \(b_0\) times per head. The indegree error is unchanged. This proves (2). \(\square\)

At \(q=3,r=5\), the 92-vertex example has \(R=28,\ \mathcal Z=76,\ \mathcal V=72\). The full sum with unused counts deducted equals \(92\cdot28(85-92)+72\). The discrepancy is in the proposed stronger law, with no violation of CH.

### Small weighted witnesses

For a directed cycle of blocks of sizes \(N_i\) with internal forward intervals of degrees \(d_i\) satisfying \(qd_i<N_i\), write \(p_i\) for **per-vertex** mass and \(a_i=N_ip_i\). Then \((1+qd_i)p_i+qa_{i+1}=1\). The same interval counts, now allowing the initial common internal interval, give, for \(s_i=\sum_{t=2}^{q-1}a_{i+t}\),
\[
 \widetilde S=\sum_i a_i\{ qd_i p_i(h a_{i+1}-s_i)
       +a_{i+1}[p_{i+1}-p_i+q(h a_{i+2}-s_i)]\},\quad
 V/q=q\sum_i a_i(a_{i-1}-a_{i+1})^2 .
\]
The following two strong three-free graphs have positive left and right laws. The lab verifies both the formula and the actual unions.

| \(N\) | \(d\) | \(P\) | \(\widetilde S-V/3\) |
|---|---|---:|---:|
| \(5,1,1,1\) | \(1,0,0,0\) | \(406/401\) | \(78240/401^3\) |
| \(5,5,5,9\) | \(1,1,1,2\) | \(95589/90677\) | \(12300901485/90677^3\) |

The first has per-vertex numerators \(20,107,98,101\) over 401 and every nonempty adjacent intersection has a sink. In the second every out-neighborhood is sinkless.

### PROVED · Exact continuous limit

In the type convention of [Turn 15, Theorem 1](dag_turn15_trackB.md) denote the density matrix by \(L\), reserving \(K\) for \(B-J\). Off-diagonal support has girth \(>q\), \(0\le L_{ij}\le1,\ L_{ii}\le1/q,\ Lw=\mathbf1,\ w>0\). Give circle \(i\) total mass \(a_i=w_i/q\). Write \(I_{ik}=[0,L_{ik}]\) modulo one for a positive width, empty otherwise. For closed reach include a zero hold even at zero diagonal. Let \(J^t_{ik}\) be the closed-offset interval of all walks of at most \(t\) steps, empty for no walk. Its length is the largest sum of widths along an allowed walk, capped at one. A hold at zero alone has length zero.

For an arc from \((i,0)\) to \((j,\theta)\) use circular sets
\[
 U_k=I_{ik}\cap(\theta+I_{jk}),\quad
 Z_s=\left[(\theta+J^h_{js})\cup\bigcup_k(U_k+J^h_{ks})\right]\setminus U_s,\qquad
 M_{ij}(\theta)=\sum_s a_s |Z_s|.                                      \tag{3}
\]
Use nonempty interiors for the components of \(U_k\) before expanding. Isolated contact offsets have measure zero. Here \(+\) means set addition. Thus
\[
 \widetilde S_\infty=\sum_{ij}a_i a_j\int_0^{L_{ij}}[h-qM_{ij}(\theta)]\,d\theta,
 \qquad V_\infty/q=\frac1q\sum_i a_i(1-(L^Tw)_i)^2 .
\]
The full sum is \((1-P)P+V_\infty/q\), with \(P=\sum a_i\). Equivalently integrate \(q(u-e^-)+(q-3)\) using the actual circle gap and predecessor sets. These are limits for fixed positive supports, diagonal holds and converging positive laws. A vanishing positive off-diagonal link cannot simply be treated as an absent link in a path limit.

Indeed on \(N\) copies per type use \(J'=I+q\,(\text{integer widths})\), \(L_N=J'/(qN)\), atom \(a_i/N\). Cross offsets start at zero, internal offsets at one. Closed reach is a union of initial intervals. For each fixed walk, dividing its integer endpoints by \(N\) gives the stated limit. There are finitely many walks of relevant length. Away from coincidences the endpoints in (3) are affine of slopes zero or one, and length and integration pass to the limit by boundedness. The lab partitions at endpoint differences modulo the circumference. It integrates the affine pieces by midpoints, and sums finite lattice pieces by their two ends with breakpoints counted separately.

For (2) use a circle for each inner cell, mass \(N_i/(qR)\), internal width \(d_i/N_i\), all intercell joins full where present. Equivalently multiply sizes and internal degrees by a common integer \(s\) and let \(s\to\infty\). Inside an interval the extension from the common initial segment cancels its deletion. All shortages scale by \(s\), arc counts by \(s^2\), and the variance count by \(s^3\). The continuous excess is \(q(\mathcal Z-\mathcal V)/(qR)^3>0\).


## 3. PROVED · Cyclic common neighborhoods and weighted tests

### Theorem 2 · Minimum internal outdegree one is allowed

Let \(q=3\), \(D\) be \(r\)-outregular with \(r>0\), and let \(\delta^+(U_{ij})\le1\) on every arc, using zero for the empty set. Then \(n\ge3r+1\).

**Proof.** Put \(s_{ij}=|U_{ij}|-|E^-_{ij}|\). For \(k\in U_{ij}\) all its exits outside \(O_j\) are in \(E^-_{ij}\) by return exclusion. Hence \(s_{ij}\le\delta^+(U_{ij})\), including the empty case. In a failure,
\[
 nr\le nr(3r+1-n)+\sum_i(d_i^--r)^2=\sum_{i\to j}s_{ij}\le nr .
\]
Thus every \(s_{ij}=1\), every \(U\) is nonempty, all indegrees are \(r\), and \(n=3r\). Choose a globally smallest \(U=U_{ij}\), of size \(a\), and \(k\in U\) with exactly one exit there. Equality forces it to use all \(r-a\) exits in \(O_j\setminus U\) and all \(a-1\) in \(E^-_{ij}\). Hence \(U'=U_{jk}\) has size \(r-a+1\). Each \(v\in U'\) has at least \(a\) exits in \(O_j\) by minimality of \(a\). Of the \(a-1\) labels of \(O_j\setminus U'\) one is \(k\), inaccessible since \(k\to v\). So \(v\) has at least two exits in \(U'\), a contradiction. \(\square\)

This includes any number of cycles with a terminal strong component that is a singleton or chordless cycle, and in particular a single cycle in each cyclic \(U\). It includes all \(|U|\le6\). Indeed a three-free graph of minimum outdegree \(d>0\) has at least \((5d+3)/2\) vertices. Prune to \(d\), choose a root of indegree at least \(d\) and a successor with at most \((d-1)/2\) exits among the root's successors. Its remaining exits require at least \((d+1)/2\) gaps of the root. The size bound on \(U\) survives pruning the original graph. A bound on the minimum degree of an intersection need not survive shrinking the intersection.

More generally at \(n\le3r\), with \(t_{ij}=|U|-|F_j\cap O(U)|\) and \(O(U)=\bigcup_{k\in U}O_k\), necessarily
\[
 \sum_{t>1}(t-1)\ \ge\ nr(3r-n)+\sum_i(d_i^--r)^2+
 \sum_{t<1}(1-t)+\sum_{i\to j}(\,|E^-_{ij}|-|F_j\cap O(U)|\,).
\]
This is in fact equality. Every \(t>0\) needs \(\delta^+(U)\ge t\), hence \(|U|\ge3t+1\) under proper CH. The theorem rules out failure with all \(\delta^+\le1\), even in the equality case of this budget.

### Nonuniform extensions

For any positive equalizer at three and arc with \(U\ne\varnothing\), choose \(k\in U\), then \(v\in U_{jk}\) if possible and \(v=k\) otherwise. Put \(a=p(O_k\cap U),\ c=p(O_v\cap U_{jk})\). Let \(\widetilde D=D+3\gamma\). Then
\[
 \boxed{\widetilde D_{ij}\le
 \min\{p_k-p_i+3a,\ u_{ij}-u_{jv}-p_i+2a+c\}.}                         \tag{4}
\]
Indeed the mass of exits of \(k\) outside \(O_j\) is \(o_k-u_{jk}\) and they all contribute to \(N_j(U)=F_j\cap O(U)\). Also \(u_{jk}\le o_j-u_{ij}+a\). These give the first bound. For the other use \(p_k+u_{jk}+u_{jv}\le o_j+c\) since \(v\) cannot hit \(k\), with the empty case immediate. Substitution in \(\widetilde D=p_j-p_i+3(u_{ij}-p(N_j(U)))\) gives \(3(u_{ij}-u_{jv})-p_i-2p_k+3c\). Mix this with the first bound in proportions \(1/3,2/3\). Thus under the adjacent sink hypothesis positive terms force a strict drop of overlap when both choices are sinks. Minimal internal score can be used instead when a sink is absent.

Here are three sufficient tests for \(P\ge1\).

1. If the intersections admit sinks, use (4) with \(a=c=0\), using \(p_j-p_i\) at empty \(U\). In particular it suffices to have a sink \(k\) of mass at most \(p_i\) on each nonempty intersection and \(p_j\le p_i\) on empty ones. More generally it suffices that the product-weighted sum of these minima is at most \(V/3\).
2. Under the same sink hypothesis **arbitrary placement of two consecutive numerator levels** suffices. Write \(p=w/T_0\) with integral \(w,T_0\), \(T_0\equiv1\bmod3\), hence \(w_i\equiv1\bmod3\). Such scaling exists by \(\det B\equiv1\bmod3\). If \(\max w-\min w\le3\), a failure gives \(\epsilon\ge1/T_0\), but every \(\widetilde D\le3/T_0\), and strictly less on a maximal tail. Every row has an exit in a failure. Since \(3\sum_{i\to j}p_i p_j=P-\|p\|^2\), (1) contradicts this. The same proof excludes any failure with \(3\epsilon\ge\max p-\min p\) in the nonconstant case.
3. For \(S=O_i,\ s=p(S),\ Q_i=\sum_Sp_j^2,\ E_i=e(S,S),\ G_i=\sum_{j\in S,k\in F_i}p_jp_k F_{jk}\), exactly
\[
 \sum_{j\in S}p_jD_{ij}=4Q_i+9E_i-s-3G_i .                            \tag{5}
\]
Indeed the summed \(e^-\) is \(s^2-Q_i-2E_i+G_i\), and the summed \(u\) is \(E_i\). This retains unused mass. If \(E_i\le\alpha s^2,\ \alpha<1/3\) for all \(i\), then \(p_{\max}\le(1-3\alpha)/4\) suffices by \(s\le1/3\). In particular if all adjacent \(U\) are independent, each \(O_i\) has triangle-free underlying graph, so \(\alpha=1/4\) and \(p_{\max}\le1/16\) suffice. Weighted Mantel follows by merging nonadjacent masses toward the greater neighbor mass until only a clique remains. For all \(|U|\le k_0\), including cyclic \(U\), use \(E_i\le s k_0 p_{\max}\), giving \(p_{\max}\le1/(4+9k_0)\).

**OPEN.** I do not remove all mass conditions in the weighted sink theorem. The eight-vertex example rules out doing so by simply discarding all \(\gamma\).

### BARRIER · What the variance implies for Sharp A3

If the full arc sum is nonpositive, then \(V\le q(P-1)(P-\|p\|^2)\) and \(P\ge1\) on nontrivial strong inputs. Put \(l_0=\min z,\ \tau=\mu+V/[P(\mu-l_0)]\) with flat convention \(\tau=\mu\). By [Turn 21, (2)](dag_turn21_trackB.md),
\[
 \Phi=1-h\sum_i p_i/z_i\ \ge\ B_{\rm mom}
 =\frac{2(P-1)-h V/(l_0\tau)}{\mu}.
\]
Thus \(2l_0\tau\ge qh(P-\|p\|^2)\) suffices in addition to the variance bound. The variance bound alone implies neither sign even at the level of integer degree summaries. Take \(r=38,\ n=116,\ p_i=1/115,\ d_i^--r=\pm6\) equally often. Then \(4176<4408=nr(n-1-3r)\), but \(z=(118\pm18)/115\) gives \(\sum p_i/z_i=13688/13600>1\). The two-height moment estimate is exact. This is a summary obstruction only, with no asserted graph realization.

For the entire outregular class of Theorem 2 there is an extra floor. In \(O_i\) let \(d\) be its minimum internal outdegree. If \(d>0\), each \(j\in O_i\) has a successor in \(U_{ij}\) with at most one exit in \(U_{ij}\). Its other exits inside \(O_i\) are gaps of \(j\), so the average gap count there is at least \(d-1\), giving \(r\ge3d\). A minimum-degree member of \(O_i\) requires \(r-d\) gaps at \(i\). Thus \(l_0\ge(1+2r)/(1+3r)>2/3\). With sinks replace \(d-1\) by \(d\). In particular \(P\ge2\) gives the moment sign by \((2P-1)l_0\ge P\) from Turn 21, (4). Sharp A3 for all adjacent-sink graphs remains **OPEN** here.

## 4. PROVED · Reweighting arcs and pairing half-balls

Let \(f_{ij}\) be any scalars, \(W_{ij}=p_i p_j A_{ij}f_{ij}\), \(s_i=\sum_j W_{ij},\ t_i=\sum_j W_{ji},\ d_i=\iota_i-o_i\). The transitive triples \(a\to b\to c,\ a\to c\) give exactly
\[
 \frac1q\sum W_{ij}D_{ij}=
 \epsilon\sum s_i+(s+t)^Td+2(s-t)^To+
 \sum_{\rm transitive}p_ap_bp_c(f_{ab}-f_{bc}).                       \tag{6}
\]
Expand \(e^-=g_j-\iota_i+p(I_i\cap I_j)\). Each common successor is charged at the first edge of its transitive triple and each common predecessor at the second. Substituting \(g_j=(q-1)o_j-\epsilon-\iota_j\) gives (6). Thus stationary weighting \(f_{ij}=\pi_i/p_i\) for \(\pi^TB\operatorname{diag}p=\pi^T\) has \(s=t=\pi\odot o\). Weighting by \(\lambda_i/p_i\), \(B^T\lambda=\mathbf1\), gives \(s_i=\lambda_i o_i,\ t_i=p_i(1-\lambda_i)/q,\ s-t=(\lambda-p)/q\). The triple term survives both changes in general. No sign is presumed.

For \(R=R_m\) define \(\alpha=Rp,\ \nu=R^Tp,\ g^R=(J-I-R-R^T)p\). Use the same \(u^R,e^{-,R}\) definitions with relation \(R\). It is oriented but may have directed triangles. Put \(\chi_{ij}=p(O^R_j\cap I^R_i)\). Then
\[
 \sum_{iRj}p_i p_j q\,[u^R-e^{-,R}+\chi_{ij}
       +g^R_j-\alpha_j-b_j+\alpha_i-\alpha_j]
 =q\left[\epsilon\,p^T\alpha+\sum_i p_i(\nu_i-\alpha_i)^2\right].       \tag{7}
\]
Indeed \(e^{-,R}=g^R_j-\nu_i+p(I_i^R\cap I_j^R)+\chi_{ij}\). Cancel the transitive triples and use \(b=-\epsilon\mathbf1+\alpha-\nu\). The extra head term is \(g^R_j-\alpha_j-b_j=1-p_j-3\alpha_j\). This is an identity on the actual margins \(b=(E_m+E_l+W)p\) of Turn 16. At \(m=1\) the bracket times \(q\) is \(D_{ij}\). At higher depth the return correction cannot be silently omitted.

## 5. PROVED · One-sided cycle transport at every cutoff

### Theorem 3

Let \(L\) be a continuous type matrix supported on a directed cycle of length \(n\ge q+1\) and its diagonal, every forward link positive. It may have arbitrary allowed diagonal and link densities. Assume only \(Lw=\mathbf1,\ w>0\). Then **relay repayment holds for all \(q\)**. At three **direct repayment holds**. The conclusions also hold on the finite circular lifts with the same support and a positive right law.

Here and below use scaled margins
\[
 W=\sum w_i,\quad \beta=(W-q)\mathbf1+(M-M^T)w,\quad
 M=\text{widths at depth }m,\quad T=\text{widths at depth }l-1 .
\]
Type \(i\) has cost \(w_i\beta_i\) and link \(ij\) has capacity \(w_i w_j T_{ij}\). At finite order use the exact fractions of labels reached. The type totals are \(p(\text{cell }i)=w_i/q\), and the common cost scale is \(q^2\). These reductions are exact for the flows because averaging over simultaneous rotations preserves feasibility. Conversely an aggregate link flow is spread with the same fraction of its capacity on every allowed individual link. Diagonal type links have no net effect. The proof below only uses the **first** forward link for routing.

**One-sided lower bound.** Set \(a_i=L_{ii}w_i,\ \omega=q/(q+1)\). We have
\[
 0\le a_i\le w_i/q,\quad L_{i,i+1}w_{i+1}=1-a_i,\qquad
 D_i=w_i-1+w_{i-1}/q\ge0 .
\]
In particular \(W\ge n\omega\). At positive distance \(j\le m\) the outgoing mass seen is at least \(1-a_{i+j-1}\). Follow one path up to the penultimate cell and take all its exits to the last cell. Incoming mass at that distance is at most \(w_{i-j}\). Diagonal reach cancels. Therefore
\[
 \beta_i\ge\sum_{j=0}^{n-m-1}c_jw_{i+j}-l,\qquad
 c_j=1-\mathbf1_{j<m}/q .
\]
Define \(B_{n-m}=0,\ B_j=c_j-B_{j+1}/q\) backwards. Then \(1-2/q\le B_j\le1\) for \(j<n-m\). Using \(w_i-\omega=D_i-(w_{i-1}-\omega)/q\) gives
\[
 \boxed{\beta_i\ge (n-q-1)\omega+B_0(w_i-\omega)+
                      \sum_{j=1}^{n-m-1}B_j D_{i+j}.}                 \tag{8}
\]
All margins are positive if \(n\ge q+2\). In the remaining case write \(B_*=B_0\).

**Relay.** The full cut costs \(W(W-q)\ge0\). Every proper nonempty union of types is a disjoint union of runs along the cycle. Keep just the capacity \(w_j(1-a_j)\) out of the last label \(j\) of each run. We show each run passes on its own.

Call a weight \(u<\omega\) small. Its negative cost is at most \(B_* u(\omega-u)\le B_*\omega^2/4\). Its predecessor \(v\) has \(v\ge\omega+q(\omega-u)\). Pair every small weight except a possible initial one with its predecessor. These pairs are disjoint. After paying the small weight the predecessor retains at least
\[
 B_*(v-\omega)(v-\omega/q).
\]
This is an accounting within a cut, with no reversed link required. Only an initial small weight can be unpaid. If it is alone, its own outgoing capacity suffices since \(1-u/q\ge\omega-u\).

For a longer run, if the last weight \(k\ge\omega\), it is unpaired. When \(k\ge2\omega\) its own cost covers the initial loss. When \(\omega\le k\le2\omega\), its outgoing capacity is at least \(\omega(1-2\omega/q)\ge\omega^2/4\). If \(k<\omega\), the last pair retains at least \(B_*(q-1)\omega(\omega-k)\), and the last capacity is at least \(k\omega\). Their sum covers the initial loss. This proves every relay cut, hence the flow by max-flow/min-cut.

**Direct at three.** Only \(n=4\) remains. Then
\[
 \beta_i\ge(2/3)w_i+w_{i+1}+w_{i+2}-2\ge(4w_i-3)/9.
\]
The last step uses \(w_{i+2}\ge1-w_{i+1}/3,\ w_{i+1}\ge1-w_i/3\). If \(\beta_i<0\), then \(w_i<3/4<w_{i+1}\), and \(w_{i-1}\ge3(1-w_i)\). Applying the same first bound at the next label gives
\[
 \beta_{i+1}\ge w_{i+1}/3+2-3w_i\ge7(3-4w_i)/9\ge-7\beta_i .
\]
Thus the entire bill fits the next label and the link, since \(-\beta_i\le1/3<1-a_i\). Distinct debtors use distinct heads. \(\square\)

**Block version.** The argument works for an ordinary partition into \(n\) cyclically arranged cells with only internal and next-cell arcs, \(w_i=q p(\text{cell }i)\), under the following hypotheses.

* All vertices in cell \(i\) have the same scaled next-cell exit mass \(1-a_i>0\), and their scaled internal score \(p_v+q p(O_v\cap i)=a_i\) satisfies \(a_i\le w_i/q\). The last inequality follows from weighted CH on that cell.
* Internal \(m\)-reach has equal incoming and outgoing \(p\)-mass at each vertex. Cross links to the next cell have constant incoming \(p\)-mass on its vertices.

Indeed (8) holds pointwise after multiplying the original margin by \(q\). Apply the proof to the **lower bounds** before (8), with full-set sign obtained by summing those bounds against \(w_i\) when applicable, or as follows. At \(n=q+1\) the even weaker margins \(B_*(w_i-\omega)\) have nonnegative total cost by Cauchy and \(W\ge n\omega\). They already suffice for the relay run argument. For the direct proof use the displayed three-term lower bounds, which themselves pay all their negative costs. Distribute each flow proportionally on next-cell links. Constant incoming and outgoing masses give the required divergence at each vertex. If lower-bound debtors are actual creditors, simply omit their shipments in the direct construction. Complete joins of internally regular blocks with balanced internal \(m\)-reach and the stated cell CH property are examples, including sinkless ones.

**OPEN.** Unrestricted direct repayment at three and unrestricted relay repayment remain open. Theorem 3 needs no restriction on the number of cells or their size, but uses the order of the links. [Turn 19, Theorem 2](dag_turn19_uhp_datg.md) still kills unrestricted direct repayment above three.

### The floating candidate at four

The function `q4_matrix()` records the fourteen nonzero entries of the six-label matrix from the Turn 19 search as decimal strings. It solves the laws over rationals. In zero-based indexing \(w_1\) is about \(1.02326\cdot10^{-11}\), \(w_4\) about \(4382.42\). Only label 1 is in debt. Among all 63 nonempty relay cuts the singleton \(\{1\}\) minimizes both cost and cost divided by \(w(X)(W-4)\). Its cost lies strictly between \(5\cdot10^{-12}\) and \(6\cdot10^{-12}\). Its normalized slack lies between \(0.000115490632\) and \(0.000115490633\).

The deletion order \(2,3,4,5,0\) subtracts marginal costs from a total of order \(10^7\). In double precision the final subtraction in this environment gives roughly \(-1.0561\cdot10^{-8}\), or \(-0.2353499122\) after normalization. Recomputing from the retained members gives roughly \(5.18\cdot10^{-12}\). This is cancellation amplified by division through a vanishing mass. The rational replay also tests each nonzero entry separately at both signs of \(10^{-5},10^{-10},10^{-15},10^{-20},10^{-30}\), keeping feasible positive right laws, plus five finite roundings. All cuts pass strictly in 120 feasible perturbations (118 two-sided) and the five roundings. This is a finite neighborhood test.

## 6. PROVED · Localized moments and selector accounting at three

### Theorem 4 · A centered version of Turn 19 (14)

In \(X\ne\varnothing\) let \(s=p(X),\ d_i=p(O_i\cap X),\ n_i=p(I_i\cap X),\ g_i^o=p(F_i\setminus X)\), and use local variables
\[
 Z_i=p_i+2d_i-g_i^o,\quad w_i=g_i-d_i=s-n_i-Z_i,\quad
 \bar n=e(X,X)/s .
\]
On internal arcs use \(U^X=U_{ij}\cap X,\ e_X^-=p(F_j\setminus(I_i\cap X))\). Centered moments use masses \(p_i\) on \(X\) without division by \(s\). Then
\[
 \boxed{\bar n C(X)=
 \operatorname{Var}_X(n)+\operatorname{Cov}_X(n,Z)
 +\sum_{i\to j\ {\rm in}\ X}p_i p_j(e_X^--p(U^X)).}                    \tag{9}
\]
Indeed cancelling the internal transitive triples gives the arc sum as \(\sum_X p_i n_i(g_i-d_i)\). Subtract \(\bar n C(X)\) and center \(w_i=s-n_i-Z_i\). This uses the same cancellation as (14) with a different centering, avoiding a coefficient of unknown sign on the cut.

Let \(\kappa_{ij}=\min_{k\in U^X}(p_k+3p(O_k\cap U^X))\), using \(p_j\) for the empty case. Then \(3(e_X^--p(U^X))\ge p_j-\kappa_{ij}\). Indeed any \(k\in U^X\) exits into \(U^X,\ O_j\setminus U^X\) or \(F_j\setminus(I_i\cap X)\). Proper CH gives \(\kappa_{ij}\le p(U^X)\) in the nonempty case. Put \(L_{ij}=3(e_X^--p(U^X))+\kappa_{ij}-p_j\ge0\). If \(e(X,X)>0\), a negative cut is **equivalent** to
\[
 \sum p_i p_j(\kappa_{ij}-p_j)>
 3(\operatorname{Var}_X(n)+\operatorname{Cov}_X(n,Z))+\sum p_i p_j L_{ij},    \tag{10}
\]
both sums on internal arcs. Edgeless cuts pass immediately.

Consequently any cut with constant internal incoming mass passes whenever each nonempty \(U^X\) has a sink of mass at most \(p_j\). Constant incoming mass can be replaced by co-ordering of \(n,Z\), or \(\operatorname{Var}_X(Z)\le\operatorname{Var}_X(n)\). There is no condition of balanced exterior traffic or total \(P\ge1\). These tests allow all \(O_i\cap X\) to be sinkless. For instance take the circulant on 31 labels with steps \(1,2,4,8,16\) and \(X=V\). Each outgoing neighborhood induces a directed five-cycle by doubling, so each adjacent intersection is a singleton. No sum of at most three such powers is divisible by 31, by binary digit count and the upper bound 48. The aggregate test (10) allows cyclic common sets without sinks as well, as in \(C_4[C_4]\) where internal arcs have the next whole four-cycle in common. In a minimal negative cut (10) holds alongside \(g_i<d_i+n_i\) from singleton deletion, the mass and density restrictions in [Turn 19, §7](dag_turn19_uhp_datg.md), and the following selector test.

### Random selectors, including the sinkless case

At each \(i\in X\) draw \(\sigma(i)\) independently with distribution \(\rho_i\) on \(O_i\cap X\), using a self-choice at an internal sink. Define
\[
 v_i=\sum_{h\in X} p_h\rho_{hi},\quad c_{ik}=\rho_i\cdot\rho_k,\quad
 \bar\mu_i=\sum_j\rho_{ij}p(U^X_{ij})
\]
with zero overlap for a self-choice. Write \(f\) for unordered gap pairs in \(X\). Then
\[
\begin{aligned}
 3 C(X)\ \ge\ &
 \tfrac12\sum_X(p_i-v_i)^2+\tfrac12\sum_X p_i^2(1-\|\rho_i\|^2)
 +5\sum_{\{i,k\}\in f}p_i p_k c_{ik}\\
 &+\sum_{i\to k\ {\rm in}\ X}p_k(3v_i-p_i)c_{ik}
 -3\sum_X p_i\bar\mu_i
 -3\sum_{\substack{h\to i\to k,\ h\to k\\h,i,k\in X}}p_h p_k\rho_{hi}c_{ik}.   \tag{11}
\end{aligned}
\]
The final unsigned sum is at most \(\sum p_h\bar\mu_h\). This extends the same-fiber accounting of [Turn 21, (25)](dag_turn21_trackB.md) to arbitrary selectors, including nonzero common exits.

**Proof.** First fix the choices. Put \(S_j=\sigma^{-1}(j),\ V_i=p(S_i)\), and \(\ell_i=p((F_i\cap X)\setminus O_{\sigma(i)})\). The row argument in Turn 19 gives \(g_i-d_i\ge\ell_i+(p_i-p_{\sigma(i)})/3-\mu_i\), valid at a sink as well. The sum of the signed differences weighted by \(p_i\) is
\(\|p_X-V\|^2/2-\sum_j\sum_{\{i,k\}\subset S_j}p_i p_k\).
Each within-fiber gap counts twice in the reserved \(\ell\)'s. For an arc \(i\to k\) within \(S_j\), each \(h\in S_i\) has \(h\to i\) and cannot receive from \(k\) by triangle exclusion. Also \(j\) cannot point to \(h\) by \(h\to i\to j\). Thus the ordered gap at \(k\) toward \(h\) is reserved unless \(h\to k\). These slots are distinct since \(h\) determines \(i\), and disjoint from within-fiber gaps. This works also when \(k=j\) is a sink. The exceptional slots cost exactly the last triple sum before expectation. Take expectations. The norm contributes its squared mean plus the independent variance. Incoming choices at \(i\) on a within-fiber arc involve neither endpoint's own random choice. This gives (11). \(\square\)

For \(\rho_{ij}=p_j/d_i\) on successors the collision probability on nonsinks is \(\sum_{j\in U^X_{ik}}p_j^2/(d_i d_k)\). Concentration on a minimum internal score in \(O_i\cap X\) gives \(3\bar\mu_i\le d_i-p_{\sigma(i)}\) under proper CH. A weighted SNC price on that neighborhood may also be used. It bounds the mean internal exit mass by the mean internal gap mass. Neither estimate supplies a sign for the entire right side. A negative cut must fail (11) for **every** distribution, simultaneously with (10).

### BARRIER · Marking and dispersion

The marked paths and cycles of [Turn 18, Theorem 9](dag_turn18_trackB.md) telescope signed differences. The stronger Turn 19 dispersion estimate improves the same-fiber charge on unmarked tails of mass \(a\) going to a head of mass \(t\) to \(at/3-(a-1/3+t)_+^2/6\) in \(p\)-units. It does not certify the opposite two-path slot at a marked terminal. Even a singleton unmarked fiber of mass \(a<\min(t,1/3-t)\) has zero dispersion deduction in that formula and actual positive charge \(a(t-a)/3\). If all its opposite slots have been used, increasing the dispersion coefficient has no effect there. This diagnoses the limitation of that substitution. It does not assert the existence of a negative cut. Equation (11) bypasses four-cycle slots, leaving same-fiber arcs with \(3v_i<p_i\) and the overlap costs. The full interlocking local-sink assertion is **OPEN** here.


### Theorem 5 · PROVED · Classification when no internal gap is left

Suppose a local-sink selector on \(X\), with self-choices at sinks, has \(\ell_i=0\) everywhere. Then \(X\) is a transitive tournament or is obtained from the tight interval \(C_{3d+1}^{1,\ldots,d}\) by replacing each vertex by a nonempty transitive tournament, with complete joins. If the cell masses are equal, **\(C(X)\ge0\)** with arbitrary splits of the mass within each cell. This statement permits interlocking four-cycles.

**Classification.** With \(P_\sigma\) the selector matrix and all matrices restricted to \(X\), one has \(F=P_\sigma A\). Indeed all exits of a selected sink within \(X\) are gaps of the tail, and no gap remains. Vertices in one fiber have identical gap rows, hence form a tournament, necessarily transitive. The slot proof of (11) shows that an earlier endpoint of any within-fiber arc has no preimage. Thus the image \(Y\) has at most one member per fiber, and by counting exactly one, its last member. The restriction of \(\sigma\) to \(Y\) is a permutation. Each representative's arc row is constant on a fiber by \(F=P_\sigma A\) and symmetry of \(F\). If a representative hits another, it therefore hits the latter's entire fiber. The earlier members of its own fiber hit it, cannot receive back from the other fiber, and have the same gap row. This proves the complete joins.

Restrict to the representatives and denote the permutation matrix by \(Q\). Then
\[
 A^T=QAQ,\qquad A+QA+QAQ=J-I .
\]
Diagonalize \(Q\) unitarily in a basis containing the constant direction. A nonzero off-diagonal entry of \(A\) requires \(1+u+uv=0\) for the corresponding unit eigenvalues. The only possibilities have \(u=v\) a primitive cube root. Hence \(QA=AQ\) and \(A+QA+Q^2A=J-I\). On a permutation cycle of length \(k\), fix \(i\) and put \(a_t=A_{\sigma^t i,i}\). Then \(a_t+a_{t+1}+a_{t+2}=1-[t=0\bmod k]\). Summation gives \(k=3d+1\). For \(k>1\) the first three entries vanish and the ones are exactly at \(3,6,\ldots,3d\) by recurrence. A column belonging to any other cycle would require a binary sequence of total \(k/3\), impossible. So there is one cycle, giving the claimed interval after labeling by step \(-3\). The one-representative case gives the tournament.

**Paying the equal-mass case.** The tournament case follows from the acyclic theorem of [Turn 15](dag_turn15_trackB.md). Let \(d\ge1\) and let each cell have mass \(M\). Write \(l_v\) for later mass in the cell of \(v\), \(b_i\) for the last atom of cell \(i\), and \(a_v=p(O_v\setminus X)=1/3-p_v/3-dM-l_v\). Put
\[
 D=\sum p_v l_v,\quad G=\sum p_v g_v^o,\quad A_0+A_R=\sum p_v a_v .
\]
Here \(A_0\) counts exterior exits to vertices with no exit back to \(X\), and \(A_R\) the rest. Internal gap mass at each vertex is \(dM\), so \(C=G-D\). The difference \(t_v=a_{\rm last(i)}-a_v=l_v+(p_v-b_i)/3\ge0\) is covered by exterior gaps at \(v\) that the last vertex hits, by triangle exclusion. Put \(T_0=\sum p_v t_v\).

Each exterior vertex receiving from and sending to \(X\) has at least \(d\) whole gap cells. In the cyclic order take an exit of that vertex into \(X\) immediately followed, among its incident labels, by an input from \(X\). The forward cell distance, counting a wrap if needed, exceeds \(d\) by triangle exclusion. Within a mixed cell all inputs precede all exits. The intervening whole gap cells contribute nothing to the preceding \(t_v\) charges. Their mass \(dM\) is at least one third of the possible input mass \((2d+1)M\). Thus \(G\ge T_0+A_R/3\).

For each \(v\) whose nonreturning exterior successor set has mass \(H>0\), some \(z\) there has internal outgoing mass plus \(p_z/3\) at most \(H/2\) by weighted averaging and orientation. All other exits of \(z\) are exterior in \(O_v\) or \(F_v\). Thus \(1/3\le H/2+a_v-H+g_v^o\), so \(g_v^o\ge t_v+H/2\). This gives \(G\ge T_0+A_0/2\). Mixing gives \(G\ge T_0+(A_R+A_0)/5\).

Cellwise write \(u=b_i/M,\ v=\text{first atom}/M,\ H_2=\sum_{\rm cell}(p_j/M)^2,\ \lambda_0=1/3-dM-M/3\). The first row gives \(\lambda_0\ge2M(1-v)/3\). The cell contributions satisfy
\[
 D_i=M^2(1-H_2)/2,\quad D_i-T_{0,i}=M^2(u-H_2)/3,\quad
 \sum_{\rm cell}p_j a_j=M\lambda_0-D_i/3 .
\]
For a nonsingleton \(5u+2v-11H_2/2\le29/22<3/2\) by completing squares using \(H_2\ge u^2+v^2\). This gives \(\sum_{\rm cell}p_j a_j\ge5(D_i-T_{0,i})\). Singletons have zero right side. Summation pays \(D\). \(\square\)

## 7. PROVED / KILLED · The path-sensitive cone

Use a loopless nonnegative fractional \(A\), \(A+A^T\le J-I\), with \(Bp=\mathbf1,\ p>0\). Here entries are individual arc weights, distinct from the circle model. Define
\[
 u_{ij}=\sum_k p_k A_{ik}A_{jk},\qquad
 e^-_{ij}=\sum_k p_k F_{jk}(1-A_{ki}).
\]
Define \(D\) by the first line of (1). Then exactly
\[
 \sum A_{ij}p_i p_jD_{ij}=\epsilon(P-\|p\|^2)+V/q
 -q\left[\sum p_i p_j^2 A_{ij}A_{ji}+
 \sum p_i p_j p_k A_{ij}A_{jk}A_{ki}\right].                           \tag{12}
\]
Indeed \(e^-_{ij}=g_j-\iota_i+\sum_kp_k A_{ki}A_{kj}+p_jA_{ji}+\sum_kp_kA_{jk}A_{ki}\). The product-weighted transitive terms still cancel. All corrections have fixed sign. The uncorrected equality holds **exactly when** the support has no digon or directed triangle. For Boolean positive-length reach, retaining diagonal returns in this test, this is equivalent to \(\operatorname{supp}(A+A^2)\le J-I-A^T\). Triangle exclusion alone needs digon exclusion separately for fractional inputs. The three-label Turn 19 cone has bracket \(2594319/82881856>0\).

**Equivalence at three.** A fractional example with this path constraint and \(H=K^{-1}\ge0\) yields \(K H\mathbf1=\mathbf1\), \(H\mathbf1>0\). Rounding every positive arc up to one preserves a strict witness. A rational strict witness exists by openness. For completeness scale its coordinates to positive integers \(w_i\equiv1\bmod q\) by rounding a sufficiently large multiple. Replace \(i\) by the interval of order \(w_i\) and degree \((w_i-1)/q\), with complete joins. Integer strictness gives \(w_i+q(Aw)_i\ge1+\sum w\), hence ordinary failure. Conversely an ordinary failure gives a least weighted failure, with integral \(A\), the true path restriction and \(H\ge0\). It inherits the two SNC stretches from Turn 19 under SNC26. Thus even allowing fractional entries does not relax the **existence question** once genuine support is enforced. At larger cutoffs the corresponding condition is full positive-length reach through \(q-1\) bounded by \(J-I-A^T\). Equation (12) alone sees returns only through length three.

### A different SNC obstruction at a threshold minimum

Define \(V_D(x;a)=\|(a\mathbf1-qAx)_+\|^2+(q/h)x^TFx\). At a least-order threshold failure minimize at \(a=1\). Truncating coordinates above \(1/q\) cannot increase cost, so a minimizer exists. All coordinates are positive since deleting a zero can only decrease the value. A terminal component alone also cannot have greater cost, so the graph is strong. With
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad
 Fx=hA^Ty,\quad Y=\sum y=V_D(x;1)<1,\quad\delta=1-Y
\]
the equation follows by first derivatives and the value by multiplying it by \(x\).

At three put \(d=y-x\). For any nonnegative reverse and forward gap prices
\((F-A)\xi\ge0,\ (F-A^T)\eta\ge0\), respectively,
\[
 d^TA\xi=x^T(F-A)\xi\ge0,\qquad
 -2d^TA^T\eta=(x+y)^T(F-A^T)\eta+\delta\mathbf1^T\eta+s^T\eta .        \tag{13}
\]
The latter follows from \(F(x+y)=A(3x-y)-\delta\mathbf1-s\). Genuine SNC prices satisfy these weaker raw inequalities. **Any common nonzero image \(A\xi=A^T\eta\) excludes a first threshold failure**, including inactive rows.

There is also a strict hitting condition. For every nonzero reverse price \(\xi\), some \(i\) with \(y_i>x_i\) has \((A\xi)_i>0\). Otherwise equality in the first test forces \(F\xi=A\xi\) by \(x>0\). The zero set of \(A\xi\) has no gaps to the support of \(\xi\), so every distinct support vertex points to each zero. An exit of a zero cannot have an exit to that support, by triangle and digon exclusion. The zero set is forward closed and is therefore empty by strong connectivity. It follows that \(y=x\), contradicting (13) with a nonzero forward price. Thus a first threshold minimizer cannot simply be the positive equalizer with \(y=x\).

**KILLED · Universal image intersection.** On the six-label graph with rows \(13,234,345,4,5,0\) (digits are zero-based successors), set
\[
 d=(-1,9,10,-10,-3,1),\qquad u=2e_0,\quad v=2e_5 .
\]
Then \(A^Td-(F-A^T)u=(1,1,7,20,7,7)\) and \(-Ad-(F-A)v=(1,1,14,1,1,1)\). Dot with \(\xi,\eta\). The images are strictly separated for all nonzero raw prices. Even saturation, primeness and a positive right law together do not suffice. On the twelve-label **overlap6** of [Track A's lab](dag_turn14_trackA_lab.py), use
\[
 d=(15,-19,15,-20,16,1,20,-18,-20,-2,18,0),\quad
 u=4(e_{10}+e_{11}),\quad v=2e_6 .
\]
Both residual vectors are strictly positive. These separators certify failure of that proposed universal test, not threshold failure.


## 8. PROVED · Threshold deletion with arbitrary supports

### 8.1 A cover using the original threshold

Assume the threshold assertion on the complementary induced graph \(Y=V(D_{\rm host})\setminus D\), with both parts nonempty. Let \(x>0,\ a=\sum x,\ u=Kx,\ z=x\mathbf1_D,\ w=x-z,\ c=2(q-1)/h\). Put \(t=w+qAz\) and \(\mathcal L(t,u)=t^2-(t-u)_+^2\) coordinatewise. Then
\[
\begin{aligned}
 G_D&=q^2\|(Az)_Y\|^2-\|z\|^2+(q/h)z^TFz-2qz^TAz,\\
 0\le V_Y(w_Y;a)-a^2
 &=G_D+c x^TKz-\frac2h w^Tu-\sum_{i\in Y}\mathcal L(t_i,u_i).        \tag{14}
\end{aligned}
\]
Expand the residual \((t_Y-u_Y)_+\), use \(2w^TKw=h((\sum w)^2-\|w\|^2)-q w^TFw\) and \(w^TKw=w^Tu-w^TKz\). The remaining pure \(z\)-term is \(-(\sum z)^2-cz^TKz\), which gives the displayed \(G_D\). No inverse or sign of \(u\) is assumed.

At three a genuine forward price \(\eta\) satisfies \(K\eta\le-2K^T\eta-3U_*^T\eta\), \(U_*=F-(R_2-A)\). Cover it by \(\sum_D\alpha_D z_D=\eta,\ \alpha_D\ge0\), where \(z_D\) denotes the zero-extended part for each deletion. Singletons with coefficients \(\eta_v/x_v\) always work. Summing gives
\[
 \boxed{\sum_D\alpha_D\left[G_D-2w_D^Tu-\sum_{i\notin D}\mathcal L(t_i,u_i)\right]
       \ge8\eta^Tu+12\eta^TU_*x .}                                   \tag{15}
\]
This removes the impulse extendibility condition of [Turn 19, (24)](dag_turn19_uhp_datg.md) by charging all residual changes. It handles a full-support price by the singleton cover. For singleton and adjacent pair deletions one has exactly
\[
 G_v=(q^2d_v^--1)x_v^2,\quad
 G_{\{v,j\}}-G_v-G_j=
 2q^2x_vx_j|I_v\cap I_j|-q^2x_j^2-2qx_vx_j\quad(v\to j).
\]
For a price support \(D\) itself one may replace singleton coefficients by a common amount up to \(\min_{i\in D}\eta_i/x_i\), when \(D\) is proper. The other coefficients stay nonnegative. An arc with few common predecessors can thus discount the squared boundary term, subject to its changed residual charges. At \(x=p\) and \(u=\epsilon\mathbf1\), the right side of (15) for a probability is \(8\epsilon+12\eta^TU_*p\).

**BARRIER.** These statements use actual proper threshold inequalities. They hold at a least threshold failure on every deletion, where \(u\) need not be nonnegative. At a pure CH minimum \(u=\epsilon\mathbf1\) is available, but the proper threshold hypotheses have to be supplied separately.

### 8.2 At a first threshold failure

Use the unshifted minimizing \(x,y,s,\delta\) of §7 at threshold one. Write \(a'=qAz,\ \tau=(a'-s)_+\). On \(Y\) the new residual is \(y_Y+\tau_Y\). With the notation of (14),
\[
 \Delta_D=V_Y(w_Y;1)-1
 = (q/h)z^TFz+\|\tau_Y\|^2-\sum_{i\in D}(y_i^2+2y_i a'_i)-\delta\ge0 . \tag{16}
\]
Indeed \(y_i\tau_i=y_i a'_i\) and \(Fx=hA^Ty\) cancels the cross term outside \(D\). Define
\[
 L_D=(Fz)_Y/h+A[Y,Y]^T\tau_Y-A[D,Y]^Ty_D.
\]
For every \(v\ge0\) on \(Y\),
\[
 ((L_D^Tv)_+)^2\le\Delta_D
 \left(\|A[Y,Y]v\|^2+v^TF[Y,Y]v/(qh)\right).                         \tag{17}
\]
The derivative along \(v\) is \(-2qL_D^Tv\), and the clipped square is bounded above by its linearization plus the ordinary squared increment. Minimize the upper quadratic over nonnegative step size, including the zero-curvature case by a limit. Similarly if \(|Y|>1\), variation in the threshold gives
\[
 \left(\sum_Y(y_i+\tau_i)-1\right)^2\le (|Y|-1)\Delta_D .
\]
The minimizing shift keeps the threshold nonnegative since each remaining residual is at most one. These tests apply simultaneously to every singleton, arc, and proper SNC support. They strengthen the unsigned cost bound without assuming any active set in the complement.

### Theorem 6 · At three and four an ordinary CH failure has a failing vertex deletion

Let \(q=3\) or \(4\), and suppose \(n\le qr\), minimum outdegree at least \(r>0\), directed girth \(>q\). Then for some vertex \(v\) the proper graph \(D-v\) violates the all-weight threshold inequality. In particular a least-order threshold failure already satisfies the ordinary CH order bound at these cutoffs.

**Proof.** Prune rows to \(r\). Deleting arcs increases the threshold functional for nonnegative weights, so proper validity is preserved and any resulting strict failure transfers back. Assume all vertex deletions pass. We may take \(r\ge2\), since \(r=1\) forces a short cycle. At threshold \(qr\) use unit weights on each deletion. Write \(g_v^\#=n-1-r-d_v^-\). The slack over \((qr)^2\) is
\[
 q^2 d_v^-+(q/h)[n(n-1-2r)-2g_v^\#]-q^2r^2 .
\]
Its mean \(q^2r+(q/h)(n-2)(n-1-2r)-q^2r^2\) is increasing for \(n\ge2r+1\). At \(n=qr\) the value is \((q/h)[(h^2-q)r+2]\). This is negative for three. For four the mean at \(4r-1\) is negative and at \(4r\) it is four. In the latter case each slack is \(4+20(d_v^--r)\). Hence all indegrees equal \(r\).

On \(Y=D-v\) change just the weight at \(j\ne v\) by \(\lambda\ge-1\). Let \(c_{jv}=|I_j\cap I_v|,\ d=d^-_j(Y),\ L=2r-1-F_{jv}-8c_{jv}\). The residual at zero change is four on \(I_v\), zero elsewhere. The slack is at most
\[
 4+4L\lambda+16d\lambda^2.
\]
Here the gap contribution to the derivative is \(4(2r-1-F_{jv})\). Since \(d\ge r-1\), the optimizer \(-L/(8d)\) is allowed. Thus \(L^2\le16d\le16r\), implying
\[
 c_{jv}\le k=\left\lfloor(2r-1+4\sqrt r)/8\right\rfloor .
\]
Write \(C=A^TA\). Its diagonal is \(r\) and each row sums to \(r^2\). Cyclicity of trace and Cauchy give
\[
 \|A^2\|_F^2=\langle C,AA^T\rangle\le\|C\|_F^2\le n[r^2+k r(r-1)] .
\]
The support of \(A^2\) is asymmetric with zero diagonal by girth \(>4\). The entries sum to \(nr^2\) on at most \(n(n-1)/2\) cells. Thus the left side divided by \(n\) is at least \(2r^4/(4r-1)\). For \(r=4,5,6,7,8\), the respective \(k\)'s are \(1,2,2,2,3\), all giving strict contradictions. For \(r\ge9\) use \(k\le5r/12-1/8\). The upper bound per row is less than \(r^3/2\) by \(r(2r^2-11r-3)/24>0\).

For \(r=3,\ k=1\) the upper bound is 180. The sum 108 on at most 66 cells requires squared sum at least \(3\cdot108-2\cdot66=192\) by integrality. For \(r=2\) a positive off-diagonal \(c_{jv}\) on a gap gives \(|L|\ge6>4\sqrt2\), and on an adjacent pair choose \(v\to j\) so \(d=1,\ |L|\ge5>4\). This contradicts the positive off-diagonal row sum. \(\square\)

**OPEN.** Descending from a hypothetical ordinary failure to a smaller threshold failure does not produce a smaller ordinary failure. The theorem closes that implication in one direction only. In particular, it cannot justify applying threshold induction to a minimum chosen only for CH.


## 9. Exact replay, search scope and remaining questions

Run from this directory.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn22_uhp_datg_lab.py
```

The lab imports existing local fixture and rational linear algebra helpers with bytecode disabled. It writes no output files. The adversarial optimizer proposes decimal matrices using floating point. For certification the code reconstructs decimal fractions, solves the linear systems exactly, checks the support, then uses integer residual networks after clearing denominators. The flow is checked against its residual cut. The historical floating subtraction is reproduced only for diagnosis.

| Test | Result |
|---|---|
| Named graph rows with positive right law | 51 runs. 38 negative, 12 zero and 1 positive value of \(\widetilde S-V/q\) |
| Compressed type arc sums in both orientations | 42 finite and 42 continuous values, all negative |
| Additional exact high-contrast pairs at \(q=3,\ldots,8\) | 36 tests, 34 with debt, 20 direct failures above three, no relay failures |
| Optimized endpoints, decimal and rounded | 183 continuous and 183 finite, 168 with debt, 154 with nonpositive minimum of the reverse law |
| Direct and relay on those endpoints | 20 direct failures above three, none at three, zero relay failures |
| Centered and randomized selector bounds | 526 subset tests including the full sinkless \(C_4[C_4]\) |
| One-sided density cycles | 108 exact examples, \(3\le q\le11\) |

**Arc inputs.** The named list starts with the 20 admissible controls and the additional [Turn 14](dag_turn14_trackA_lab.py) inputs. It includes Z31, Z31edit, Mirror14, Best14, SplitCrown18, both degrees one and two for the copies of \(C_7\) inside \(C_4\), the reverse nesting, the third power of \(C_4\), the double wrap \(C_1(C_2(C))\), and the Paley-43 subgraphs at three through six. Counts include repeated descriptions. Four additional overlap inputs have no positive right law. The sole positive named run was \(C_6[C_7,1,1,1,1,1]\) at five, of excess \(480950172080/1308225841890409\). The lab prints exact small margins and downward-rounded rational bounds in units of \(10^{-12}\) for long fractions. The compressed tests use the Turn 15 compact, pair, split, small-five and heavy supports, the two Turn 13 power inputs, and alternating types. For each finite width matrix \(J'\) the continuous test uses \(L=J'/(qN)\). For finite offsets the closed initial head is removed once in addition to \(U\), since \(Z\) is punctured. Independent literal lifts check this at three, four and five.

**Transport inputs.** The seeded search uses 65 rounds of 15 proposals per feasible start. It moves both individual densities and multiple rows after changing the candidate masses. It tries both one-sided and two-sided feasibility. Sources include saturated supports, directed intervals, detours split into two to four ordered vertices, the historical candidate and prior killer supports. The direct objective examines singleton and grouped debtor cuts. The relay objective recomputes each retained cut along a greedy deletion chain. Exact replay then checks **all** cuts at the returned endpoints, also rounding to \(N=10^{18}+1\) copies. Two attempted law checks were excluded for failure of the required positivity. An independent rational sweep uses both Turn 15 pair patterns at detour masses \(10^{-2},10^{-4},10^{-6}\), with ratio of largest to smallest mass exceeding \(10^7\) on each side. These counts refer to tests, with possible repetitions. They do not bound any unseen minimum.

**Deletion inputs.** On the six-label separator, \(C_4,C_5\) at their respective tight cutoffs, \(C_7^{1,2}\) and \(C_4[C_4,1,1,1]\), the lab checks (14) on every nonempty proper support for two full positive inputs each, including singleton and arc increments. At three it enumerates all inclusion-minimal genuine price supports in both directions. For size \(k\) a minimal support has a normalized extreme point with \(k-1\) independent tight price columns, since all its coordinates are positive. This gives a finite exact enumeration. The six-label case has a four-label minimum in each direction. The other three graphs at three have only full supports. The lab also checks the two-step inequality (4), the cover algebra, stationary deletion costs and directional bounds on tight controls, and the scalar cases of Theorem 6. These identities and calculations do not assert existence of a threshold failure.

**OPEN.** Three separate missing signs remain. An unrestricted graph needs control of the actual unused mass in (1) or a different arc estimate. A cyclic cut outside the classes above can have both an adverse covariance in (10) and selector losses in (11). The least threshold obstruction obeys (13)–(17), but no argument here excludes every such stationary point. A complete proof of the unrestricted CH conjecture would require another step.


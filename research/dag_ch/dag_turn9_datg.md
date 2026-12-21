# Turn 9 · Circulations, path boundaries and weighted zeta functions

**OPEN.** I do not obtain exact CH at three or for general \(q\). The main reductions below are finite. In particular the entropy calculation identifies one explicit Eulerian law that must violate the variational inequality on a strict obstruction. There is no need to recover the optimizing Perron tilt to get that implication. A circulation in the prescribed occupancy interval need not be this law.

**PROVED.** The new results include a quantitative improvement of the circulation interval with simultaneous gap routing (§1), a relative entropy identity and a two-sided transport obtained from the inverse (§§2–3), an irreducibility restriction on mixed rows (§4), a convex path-boundary obstruction with an exactly solved example (§§5–6), and inverse, moment and cofactor restrictions (§§7–8). Section 9 records the finite certificates and their scope. All proofs here are paper proofs. The [lab](dag_turn9_datg_lab.py) checks finite instances.

## 1. PROVED · A smaller circulation interval and simultaneous path capacities

### Setup and hypotheses

Use outgoing rows on a finite nonempty oriented graph. Write
\[
 B=I+qA,\quad K=B-J,\quad F=J-I-A-A^T,\quad h=q-2,\quad
 p=B^{-1}{\bf1},\quad r=B^{-T}{\bf1},\quad P={\bf1}^Tp={\bf1}^Tr.
\]
Here \(q\ge3\) is integral. Write \(O_i,I_i,F_i\) for the out-, in- and gap sets, \(o_i=p(O_i)=(1-p_i)/q,\ \iota_i=p(I_i),\ g_i=p(F_i)\). Let \(X_p=\operatorname{diag}p,\ R=BX_p,\ z=hp+qg\). Then
\[
 z=(qP-1){\bf1}-B^Tp,\qquad
 g_i=h o_i+P-1+o_i-\iota_i.                                      \tag{1}
\]
Whenever an entropy or a positive metric is used assume the indicated weights are positive.

For the **pure minimum** suppose a graph of girth \(>q\) admits \(Ku>0,\ u\ge0\), and take least order. Set
\[
 H=K^{-1}\ge0,\quad \epsilon=1-P>0,\quad k=qP-1,\qquad
 H{\bf1}=p/\epsilon,\quad H^T{\bf1}=r/\epsilon .
\]
These hypotheses give \(p,r>0\). A direction \(Kv\ge0\) with a negative entry of \(v\) could be added up to the first zero of a strict witness, then that vertex deleted. Applying this to kernel vectors and inverse columns proves the inverse assertion. A proper terminal component would inherit strictness. Thus the graph is strong, and \(p_i,r_i<1/q\) by the row and column equations at neighbors. Reversal preserves the minimal obstruction, since \(H^T\ge0\). We may saturate at the same order. The equivalence of excluding strict witnesses with ordinary CH uses the exact interval lift in [Turn 1, §2](dag_foundation.md).

Use three inputs from [the review, §3](../../docs/datg_review.md). On every nonempty proper \(S\) some \(i\in S\) has \(p_i+qp(O_i\cap S)\le p(S)\). Also \(qP>5/2\), and
\[
 q p(O_i\cup O_j)\ge 2-P=1+\epsilon\qquad(i\ne j).               \tag{2}
\]
For (2), merge with common exits and union of predecessors. Every short cycle lifts and the merged score is \(2-qp(O_i\cup O_j)\). No other surviving score decreases. The mass floor follows by taking \(\iota_v\ge o_v\) by averaging, then \(w\in O_v\) with internal incoming mass at least internal outgoing mass. Its exits avoid \(I_v\cup\{v\}\) and hit at most \((o_v-p_w)/2\) of \(O_v\). Thus \(P\ge p_v+2o_v+o_w-(o_v-p_w)/2>5/(2q)\).

### Theorem 1. Occupancy and strict inequalities

Define
\[
 a=\epsilon/(q-1),\qquad
 \kappa=\max\left\{\frac q{q-1},\ \frac{q-1}{1+q\epsilon},\
                      \frac{q(P-a)}{1-a}-1\right\}<k .
\]
For **every rational** \(\kappa<t\le k\) there is a rational circulation, positive on every arc, with
\[
 p_i<d_i=\sum_j f_{ij}=\sum_j f_{ji}<t p_i,\qquad
 f_{ij}<t\min(p_i,p_j)<q p_j.                                    \tag{3}
\]
In particular one may use \(t=(k+\kappa)/2\). At three the third entry of the maximum is \(k-3\epsilon^2/(2-\epsilon)\). The improvement is strict at every strict input. No lower bound on \(\epsilon\) independent of the graph is used.

**Proof.** Split each label into an in-node followed by an out-node with bounds \([p_i,t p_i]\). Arcs go out-to-in. In a cut let \(X\) have both nodes on the source side, \(Y\) neither, \(W\) only the out-node and \(Z\) only the in-node. With arc capacities \(u\), feasibility is equivalent to
\[
 p(W)\le t p(Z)+u(X\cup W,Y\cup W)                               \tag{4}
\]
for every such partition, as well as individual lower bounds not exceeding upper bounds. Indeed subtract lower bounds and send the resulting positive net inflows to the negative ones by max flow. The cut condition says exactly that all supplies can be sent. With unbounded arcs only cuts with no crossing arc matter. Thus the optimum for \(d\ge p\) is exactly the maximum of 1 and \(p(W)/p(Z)\) over these cuts with \(W\ne\varnothing\). Strong connectivity excludes zero denominator there. Necessarily \(W\) is independent.

Put \(x=p(X),z_0=p(Z),w=p(W)\). For \(X\ne\varnothing\) the smaller-order test on \(X\) gives \(qz_0\ge1-x\). For \(|W|\ge2\), (2) gives \(q(x+z_0)\ge1+\epsilon\). If \(X\) is empty this also implies the first bound. Hence
\[
 w/z_0\le (P-x)/\max\{(1-x)/q,(1+\epsilon)/q-x\}-1 .
\]
The expression increases up to \(a\) and decreases thereafter, by \(qP>1+\epsilon,\ P<1\). This gives the third entry. For \(W=\{i\},X=\varnothing\) use \(qz_0\ge1-p_i,\ p_i<1/q\). For \(W=\{i\},X\ne\varnothing\), use \(1\le x+qz_0\le P-w+(q-1)z_0\), so \(w/z_0\le(q-1)w/(\epsilon+w)<(q-1)/(1+q\epsilon)\). The three bounds are below \(k\) by \(k>3/2,\ qP>2,\ P<1\), respectively.

Take a closed feasible flow at \(\kappa\), scale up slightly with upper ratio still below \(t\), and add sufficiently small positive rational multiples of a cycle through each arc. This proves (3). In particular the original \(q p_j\) restriction is redundant under the original upper occupancies. It becomes meaningful when optimized separately or coupled to \(r_i\).

### Theorem 2. Gap routing of every such circulation

For \(1\le b\le q-2\) let \(N_{i,b}(U)\) be the gaps from \(i\) reachable from \(U\subset O_i\) in one through \(b\) arcs. For every nonempty \(U\),
\[
 p(N_{i,b}(U))\ \ge\ 
 \left[1-(1-1/q)^b\right]\big[p_i+(q-1)p(U)\big].                 \tag{5}
\]
Indeed set \(N_{i,0}=\varnothing\), \(n_s=p(N_{i,s}(U))\). Test the proper set \(S=U\cup N_{i,s}(U)\) at \(s<b\). Its exits outside \(S\) are confined to \(O_i\setminus U\) and the new gaps. A path from \(i\) of length at most \(s+2\le q-1\) cannot end at \(i\) or a predecessor. Thus
\[
 1\le p(U)+n_s+q(o_i-p(U)+n_{s+1}-n_s).
\]
Iteration gives (5). This also yields \(g_i\ge[1-(1-1/q)^{q-2}][p_i+(q-1)o_i]\).

Fix any flow satisfying (3). For each root \(i\), simultaneously split each \(f_{ij}\) over paths starting \(i\to j\), ending at a gap \(v\in F_i\) and of length \(2,\ldots,b+1\). One can require total at \((i,v)\) strictly below
\[
                    \frac{t\,p_v}{q[1-(1-1/q)^b]}.               \tag{6}
\]
Indeed the demand of \(U\) is at most \(\min(d_i,d(U))<t\min(p_i,p(U))\), strictly below its available capacity by (5). A finite bipartite flow with these strict Hall margins gives the split, using one path per assigned pair. At three this is a two-path tensor with first marginal \(f\) and gap capacity \(t p_v\). Reversing gives a separate result for the reverse circulation and \(r\).

**BARRIER.** This proof leaves the second arc marginal free. To require both consecutive marginals equal to \(f\) at three, with gap endpoints but without gap caps, a different exact test at every middle \(j\) is
\[
 f(U,j)+f(j,V)\le d_j
 \quad(U\subset I_j,\ V\subset O_j,\ U\times V\subseteq E).
\]
This is Hall on the allowed gap pairs at \(j\), since a reverse endpoint arc is impossible. It does not follow merely by summing (6).

**PROVED · An optimization that localizes the obstruction.** In the closed box \(p\le d\le t p\) without extra arc caps choose a circulation of minimum total occupation. The uncapped optimum is attained on a compact polytope, and (3)'s weak edge bounds still hold. If a positive-flow path of length \(2,\ldots,q-1\) has a shortcut, at least one **internal** label has \(d_j=p_j\). Otherwise move a sufficiently small common amount off the path onto its shortcut. Both endpoints retain their marginals, every internal occupancy falls without crossing its lower bound, and total mass decreases. These paths are simple by girth. Likewise every positive cycle meets a tight lower label by direct subtraction. In particular at three, at every \(j\) with \(d_j>p_j\), **every** pairing of the two positive incident marginals ends at gaps. At a maximum-total solution the dual statement is that every alternative path of these lengths for a positive shortcut has an internal label at its upper bound. These statements concern closed optimizers. Adding positive flow on all arcs need not preserve the support exclusion.

### PROVED · Walks, cycles and lengths

Set \(D=\sum_i d_i,\ \nu=d/D,\ V_{ij}=f_{ij}/d_i\). Then \(\nu^TV=\nu^T\) and \(1/t<\nu_i/(p_i/P)<t\). The matrix \(\operatorname{diag}(d)V^s\) has both marginals \(d\). It vanishes on the diagonal for \(1\le s\le q\), and on reverse arcs for \(1\le s\le q-1\), since adding the returning edge would close a walk of length at most \(q\). Both endpoints of these ranges are sharp on \(C_{q+1}\). At three the two-step matrix is \(f\operatorname{diag}(1/d)f\). Full support gives every possible two-step endpoint positive mass, including transitive endpoints. On a saturated graph every ordered gap occurs at three.

Subtract successive minimum edge weights around simple positive cycles to obtain \(f=\sum_C u_C{\bf1}_C\) in at most \(|E|\) steps. For \(U_0=\sum u_C\),
\[
 \max_i d_i\le U_0,\quad (q+1)U_0\le D\le nU_0,\quad
 \sum_{C\ni i}u_C=d_i,\quad
 \sum_{C\ni(i,j)}u_C=f_{ij}<t\min(p_i,p_j).
\]
Also \(D/U_0<tP/\max p_i\). Every arc of the saturated minimum lies on a cycle of length **exactly** \(q+1\). For \(i\to j\), (2) rules out \(O_j\subseteq O_i\), so choose \(v\in O_j\setminus O_i\). It is a gap from \(i\). The saturated return has length at most \(q-1\) and girth forces equality. This recovers [Turn 7, §6](dag_turn7_dagt.md). Any prescribed finite family of simple cycles can be included with positive weights by first subtracting sufficiently small amounts. No conclusion that all the occupancy can be covered by shortest cycles follows.

## 2. PROVED · The entropy cost of choosing a circulation

Assume strong connectivity, \(p>0,\ g>0\). For (3), or any nonzero Eulerian flow, restrict conditional distributions to positive rows. Set
\[
 Q_{ij}=A_{ij}p_j/o_i,\qquad U_{ij}=hA_{ij}p_j/g_i,\qquad
 \Phi(f)=D^{-1}\sum_{ij:f_{ij}>0}f_{ij}\log\frac{h p_j d_i}{g_i f_{ij}} .
\]
When the split of [Turn 7, (23)](dag_turn7_dagt.md) is defined, \(\Phi\) is exactly its left side minus its right side. In detail, \(c_{ij}\) assigns \(p_v\) to first steps in proportion to the number of length \(2,\ldots,q-1\) paths from \(i\) to \(v\in F_i\) through that step. With \(Q^0_{ij}=c_{ij}/g_i\),
\[
 D\Phi=\sum f_{ij}\log(hp_j/c_{ij})-\sum d_i{\rm KL}(V_i\|Q^0_i)
       =\sum d_i\log(h o_i/g_i)-\sum d_i{\rm KL}(V_i\|Q_i).       \tag{7}
\]
The denominators \(c_{ij}\) are positive on the saturated pure minimum by the preceding shortest-cycle argument. Substituting the normalized Perron tilt \(U_{ij}v_j/(\rho(U)v_i)\) for the reference transition gives \(\Phi=\log\rho(U)\) minus the corresponding average KL divergence. The potential terms cancel by circulation. Thus A1 is \(\Phi\le0\) for every circulation.

### Theorem 3. Exact entropy balance and a single sufficient test

Write \({\cal D}(f\|b)=\sum(f\log(f/b)-f+b)\) on arcs, with zero rows treated by continuity or take \(d>0\). Define
\[
 a_i=\frac{d_i}{p_i o_i},\qquad e_{ij}=a_i p_i p_j,\quad
 e'_{ij}=a_j p_i p_j,\quad x_i=\frac{g_i}{h o_i}
           =\frac{z_i-hp_i}{h(1-p_i)},\quad \psi(x)=x-1-\log x.
\]
Then
\[
 \boxed{hD\Phi=(1-P)\sum_i\frac{d_i}{o_i}
      +{\cal D}(f\|e')-(h+1){\cal D}(f\|e)
      +h\sum_i d_i\psi(x_i).}                                    \tag{8}
\]
Indeed \({\cal D}(f\|e)=\sum d_i{\rm KL}(V_i\|Q_i)\) because \(e\) has row sums \(d\). The difference \({\cal D}(f\|e')-{\cal D}(f\|e)\) is \(\sum p_i p_j(a_j-a_i)=\sum (d_i/o_i)(\iota_i-o_i)\) on arcs, as \(\sum f_{ij}\log(a_j/a_i)=0\). Insert (1) into (7).

Now solve **one rational stationary system** \(R^T\pi=\pi,\ {\bf1}^T\pi=1\). Use
\[
 f^\circ_{ij}=\pi_i p_j\quad(i\to j),\qquad
 d_i^\circ=\pi_i o_i=p_i\pi(I_i).
\]
This is the jump flow of the closed chain divided by \(q\). It has \(V=Q\) and \(e=f^\circ\). Call \(D^\circ=\sum\pi_i o_i\). Then
\[
 \begin{aligned}
 M&=\sum_i\pi_i(g_i-h o_i)=\pi^T(z-h{\bf1})/q
    =P-1-{\cal D}(f^\circ\|e'),\\
 hD^\circ\Phi(f^\circ)&=-M+h\sum d_i^\circ\psi(x_i).
 \end{aligned}                                                   \tag{9}
\]
This is an exact remainder for the stationary estimate in [Turn 7, (7)](dag_turn7_dagt.md) and the averaging argument in [atg3](../../docs/atg3.md). The divergence in the first line is also the **rational** number \(\sum_{i\to j}p_i p_j(\pi_j/p_j-\pi_i/p_i)\). It vanishes exactly when \(\pi_i/p_i\) is constant along all arcs, equivalently \(B^Tp={\bf1}\), or \(p=r\).

Consequently
\[
 \mathrm{A1}\ \Longrightarrow\ \Phi(f^\circ)\le0\
 \Longrightarrow\ M\ge0\ \Longrightarrow\ P\ge1.                 \tag{10}
\]
On a pure minimum this fixed law must beat (23) by at least \((1-P)/(hD^\circ)\). At \(P=1\) with unequal laws it must beat it strictly as well. At balanced equality \(Q=U,\ \Phi(f^\circ)=0\). In particular it suffices to prove just the rational inequality \(M\ge0\) on the designated minimal class. Equivalently one may replace \(\pi_i\) by the directed spanning-tree weight rooted at \(i\) with edge weights \(q p_j\), by the cofactor formula for \(I-R\). The hard part is the sign of that weighted sum.

**BARRIER.** This canonical law fits the open occupancy interval after scaling iff
\[
                     \max_i\pi(I_i)<k\min_i\pi(I_i).              \tag{11}
\]
The ratio on Prime10 exceeds \(2.8062\), while \(k<2.127\). This input has \(P>1\). Even on a single support the value of (7) depends on the flow. On the forbidden \(C_{29}^{1,\ldots,10}\) the jump flow gives \(\log(10/8)>0\) while the strict flow constructed in the lab has \(\Phi<-1\). Thus the signs of sampled circulations alone cannot certify A1. Formula (8) states exactly how much the negative transition cost can hide. No claim is made that this forbidden example satisfies the girth hypothesis.

## 3. PROVED · The two-sided capacities and the inverse

### A finite cut test and a construction

Define \(m_{ij}=q\min(p_j,r_i)\) on arcs. At specified lower and upper occupancies \(l_i,u_i\), the least nonnegative common multiplier \(c\) of \(m\) is
\[
 \max\left(0,\max_{X,Y,W,Z}
    \frac{l(W)-u(Z)}{m(X\cup W,Y\cup W)}\right).                  \tag{12}
\]
Here \(l\le u\) is required, positive numerator over zero means infeasible, other zero denominators are omitted. This is (4). Different coefficients \(c_1p_j,c_2r_i\) simply replace each capacity by its minimum. For the simultaneous vertex interval use \(l=\max(p,r)\), \(u=t\min(p,r)\) coordinatewise. Its exact no-arc-cap optimum is the larger of \(\max_i l_i/\min(p_i,r_i)\) and the no-crossing ratios in (4) with these new weights. In particular an order-one ratio between totals gives no such pointwise bound.

At a pure minimum, to search for a violating cut in (12) at \(c=1,\ l=p,\ u=kp\), maximize its deficit and then minimize the number of crossing arcs. Any crossing \(i\to j\) must satisfy
\[
 q r_i<k p_j,\qquad
 \sum_{j:\,i\to j\ {\rm crosses}}q r_i
 \le \begin{cases}p_i&i\in W,\\ k p_i&i\in X.\end{cases}          \tag{13}
\]
Indeed move the head in-node to the source side. The charge is at most \(k p_j\), and this removes all crossing edges ending there. No such edge can cost \(q p_j\). Moving the tail out-node off the source side instead costs at most the displayed amount. Ties that remove a crossing edge are excluded. Thus in particular \(q r_i\ge k p_i\) everywhere is sufficient, also directly from (3). The analogous test in reverse interchanges the laws.

There is another sufficient condition using \(H\). Put \(s=\frac12\sum|p_i-r_i|\), \(m_i=\min(p_i,r_i),\ M_i=\max(p_i,r_i)\). Consider the two positive arrays on arcs given by
\[
 W_{ij}=q r_i p_j,\qquad C_{ij}=q\epsilon H_{ji}.                 \tag{14}
\]
Both have divergence \(r-p\). For \(W\) the row and column sums are \(r_i-p_i r_i,\ p_i-p_i r_i\). For \(C\) they are \(r_i+\epsilon-\epsilon H_{ii},\ p_i+\epsilon-\epsilon H_{ii}\) by \(BH=I+{\bf1}r^T/\epsilon,\ HB=I+p{\bf1}^T/\epsilon\). Off-diagonal positivity of \(H\) follows from \(\operatorname{adj}K\equiv(1-n)I+J\bmod q\). Each \(\epsilon H_{ji}\le\min(p_j,r_i)\) by its row and column sums. In fact the inequality is strict on arcs because other positive off-diagonals occur.

Take \(0\le\theta\le1\) and mix \((1-\theta)W+\theta C\). Define
\[
 b_i=-(1-\theta)p_i r_i+\theta\epsilon(1-H_{ii}),\qquad
 \gamma=\theta+(1-\theta)\max_i M_i.
\]
One can extract a nonnegative circulation \(f\) such that
\[
 M_i+b_i-s\le d_i\le m_i+b_i,\qquad f_{ij}\le\gamma m_{ij}.       \tag{15}
\]
Decompose the mixture into cycles and simple paths from surplus to deficit, by joining a supersource and supersink and decomposing the augmented flow. Remove the paths of total weight \(s\). Each removed path visits a label at most once, giving both lower estimates and leaving at most the smaller marginal. The capacity follows from (14).

Thus if for some \(\theta\) and \(a>0\)
\[
 a(M_i+b_i-s)>p_i,\qquad a(m_i+b_i)<k p_i,\qquad a\gamma<1         \tag{16}
\]
at every label, rescaling and adding small cycles gives strict two-sided feasibility. One can also replace the thresholds by \(\max(p_i,r_i)\) and \(k\min(p_i,r_i)\). This suffices, for example, in the balanced case by taking \(\theta=0\) and using \(p_i<1/q,\ k>3/2\). The loss \(s\) is a global worst-case estimate. It is not controlled by the pure minimum assumptions here.

### Signed zeta flow

The difference in (14) is \(q\epsilon(B^{-1})_{ji}\), by \(H=B^{-1}+p r^T/\epsilon\). Thus
\[
 \mathcal J_{ij}=q A_{ij}(B^{-1})_{ji}
\]
is a signed circulation, with occupation \(1-(B^{-1})_{ii}\). It is the logarithmic derivative of \(|\det(I+qA)|\) when that arc is multiplied by a variable evaluated at one. Its first possible digit is
\[
 \mathcal J_{ij}\equiv(-1)^q q^{q+1} A_{ij}(A^q)_{ji}\pmod{q^{q+2}}.
\]
This follows by the geometric inverse expansion and girth. The shortest-cycle incidence flow is therefore the leading coefficient of this **balanced** derivative. The exact same coefficient is recovered by differentiating the weighted cycle polynomial in §7 with individual arc variables.

**BARRIER.** Even on the tight interval \(C_7^{1,2}\), both signs occur. The lab checks the signed flow. Positivity of \(H\) makes \(C\) positive, but its imbalance in (14) is real. Dropping it or treating \(\mathcal J\) as positive would lose precisely the difficulty with two laws.

**OPEN.** Neither (11) nor strict two-sided feasibility has been proved on every hypothetical pure minimum. Nor is failure of an extra capacity by itself a contradiction to CH. The exact dual (12) and sufficient test (16) separate these issues.

## 4. PROVED · The mixed obstruction has one irreducible mixed block

Use separate minimality for the simultaneous test \(Kv\le0,\ Lv\le0\) on a probability, \(L=I+(q-1)A+A^T-J\). In this section \(R_s\) denotes a **row selection or interpolation**, unrelated to the Markov matrix in §2. At a smallest failure choose an invertible selection \(R_1\) using as few \(L\)-rows as possible, let \(T\) be their set, \(U=T^c\), \(E\) the coordinate inclusion of \(T\), and \(H_1=R_1^{-1}\). [The review, §2](../../docs/datg_review.md) gives
\[
 H_1\ge0,\qquad (KH_1)_{T,*}\le0,\qquad (KH_1)_{U,*}=I_{U,*}.
\]
For clarity, an extreme nonnegative dual certificate for the stacked rows with column totals at least one has at most \(n\) positive weights. No label can be omitted by minimality. All column constraints are tight, giving the invertible selection. A negative entry of the inverse is excluded by taking the first zero along the corresponding dual segment from \(H_1^T{\bf1}\) towards \(H_1^T e_j\). The column totals are still strictly positive there. Adding an alternate pure row at a mixed label and adjusting selected weights to keep all totals one proves the second sign by the same first-zero argument and minimal mixed count.

If \(T=\varnothing\) this is the pure problem. The opposite extreme \(U=\varnothing\) is impossible because \(v=H_1{\bf1}>0\) would have \(Kv\le0,\ Lv={\bf1}\) despite \(v^TKv=v^TLv\). For \(T\ne\varnothing\) write
\[
 G=I-KH_1\ge0,\quad C=-E^TKH_1 E\ge0,\quad
 G_{TT}=I+C,\quad G_{U,*}=0,\quad
 R_s=K+sEE^T(A^T-A)=[I-(1-s)G]R_1.                              \tag{17}
\]

### Theorem 4. Critical supports

The matrix \(C\) is irreducible (including the singleton convention). Set \(\lambda=1+\rho(C),\ \tau=1-1/\lambda\). Then \(R_s^{-1}\ge0\) for \(\tau<s\le1\). The singularity at \(\tau\) is simple. It has nonnegative left and right kernel vectors \(w,v\), unique up to scaling. Their supports satisfy the following restrictions.

* A missing left label can only be **one pure** label \(j\). The other labels have a positive balanced tight law \(x\), extended by zero, with \(H_1e_j=x/(K_j x),\ K_j x>0,\ (K^Tx)_j<0\).
* The right vector is positive if \(|T|\ge2\). A missing right label can only be the **sole mixed** label \(i\). The complement then has a positive balanced tight law \(x\) with \(K_i x<0,\ (K^Tx)_i>-(q-1)K_i x\).
* If \(\tau=0\), the mixed set is a singleton and both kernels are positive on all labels.

**Proof of the left assertion and irreducibility.** Take **any** sink strongly connected component \(S\) of \(C\) and a strictly positive left Perron vector there. Extend by zero on \(T\setminus S\), and on \(U\) give it values \(w_S^TG_{SU}/\lambda_S\) where \(\lambda_S=1+\rho(C_{SS})\). Then \(w^TG=\lambda_S w^T\) and \(w^TR_{\tau_S}=0\) at \(\tau_S=1-1/\lambda_S<1\). Put \(W=\operatorname{supp}w\).

If \(W\) is proper, take a successful simultaneous probability \(x\) on \(W\). The positive combination on \(W\) with weights \(w\) sums to zero. Each interpolated row is nonpositive and retains a positive pure coefficient, so \(K_Wx=0\). Since \(B_W\equiv I\bmod q\), solving \(B_Wx={\bf1}\) shows \(x_i\equiv1\bmod q\), hence \(x>0\) on \(W\). Also \(x^TL_Wx=x^TK_Wx=0\), giving \(L_Wx=0\) and \(K_W^Tx=0\) by \(qL=(q-1)K+K^T\). Call this a balanced tight law.

If \(|W|\le n-2\), take any exterior \(j\) and a successful simultaneous probability \(a\) on \(W\cup\{j\}\). Again \((Ka)_W=0\), now because \(w^TR_{\tau_S}\) vanishes on **every** column. Multiplying by \(x^T\) gives
\[
 (q x(I_j\cap W)-1)a_j=0 .
\]
The coefficient is \(-1\bmod q\) over rationals with denominators coprime to \(q\). Thus \(a_j=0,\ a_W=x\). Each exterior label accepts \(x\), contradicting full failure.

It remains that \(W\) omits one \(j\). Necessarily \(\lambda_S>1\), as a nonnegative left kernel of \(K\) would be positive by the same Cramer argument. Extend \(x\) by zero. Then \(R_1 x=\gamma e_j\) with \(\gamma>0\) since \(H_1\ge0\) and \(R_1\) is invertible. Write \(\alpha=(K^Tx)_j,\ \beta=(Kx)_j\). In particular \(H_1 e_j=x/\gamma\). The block \(G_{WW}\) has positive left eigenvector \(w_W\) at \(\lambda_S\), hence a nonzero nonnegative right eigenvector \(b_W\) at that value by Perron theory. Extend \(b_j=0\) and put \(y=H_1 b\ge0\). From \(Ky=(I-G)b\),
\[
                \alpha y_j=x^T Ky=(1-\lambda_S)x_W^T b_W<0.
\]
If \(j\in T\), then \(\beta=\gamma(KH_1)_{jj}\le0\), making \(\gamma=((q-1)\beta+\alpha)/q<0\), impossible. Thus \(j\in U,\ \beta=\gamma>0,\ \alpha<0\). This proves the left assertion. Every mixed label outside \(S\) would have been missing on the left. Therefore \(S=T\), proving irreducibility.

**Proof of the right assertion.** Now (17) and the Neumann series give the stated inverse. The Perron eigenvalue of \(I+C\) is simple, and \(G\) has only additional zero eigenvalues outside that block. Thus \(\det R_s\) has a simple zero at \(\tau\). Let \(u>0\) be a right Perron vector of \(C\), \(b=Eu,\ v=H_1 b\). Then \(G b=\lambda b,\ R_\tau v=0\).

Every off-diagonal of \(R_s^{-1}\) is positive for \(\tau<s<1\). Otherwise the nonnegative series \(H_1\sum_{m\ge0}(1-s)^mG^m\) forces that entry to vanish on the entire interval. Its adjugate polynomial would vanish identically, contradicting the off-diagonal value \(1\bmod q\) at \(s=0\). As \(R_s^{-1}b=v/[1-(1-s)\lambda]\), only a singleton \(T=\{i\}\) can leave a zero, and only at \(i\).

In that case normalize \(v\) to \(x\), positive on \(W=V\setminus\{i\}\). There \(K_W x_W=0\). A simultaneous probability on the **reverse** of \(W\) gives \(K_W^T a\le0\), hence equality by pairing with \(x_W>0\), and \(a>0\) by Cramer. A forward simultaneous law must then equal \(x_W\) by pairing with \(a\) and uniqueness. The quadratic identity forces balance. At \(i\), \(K_i x\le0\) and \(L_i x>0\). The former is nonzero by reduction modulo \(q\). This proves the claimed strict signs. Finally \(\rho(C)=0\) for irreducible \(C\) is possible only for a zero singleton block, and at \(\tau=0\) Cramer forbids either missing label. \(\square\)

**PROVED · Relation to the eigenvalue obstruction.** If \(K\) is nonsingular, then \(C\) is invertible by the rows of \(KH_1\) on \(U\). From \(H_1E=-K^{-1}EC\) and \(E^TLH_1E=I\),
\[
 E^TK^TK^{-1}E=-(q-1)I-qC^{-1}.
\]
The eigenvalue \(-(q-1)-q/\rho(C)\) is simple and now has a **strictly positive** eigenvector on all of \(T\). The interpolation proof applies also when \(K\) is singular.

**OPEN.** Neither full critical support nor the exceptional deletion signs yield a contradiction here. Mixed rows allow reverse transport on selected labels. Applying the girth argument of §1 to that transport would already fail on two-step returns. The mixed and pure orders of minimality cannot be interchanged.

## 5. PROVED · The path complex and a convex boundary obstruction

For diagonal matrices \(D_i\) the coefficient of \(\prod_s(D_s)_{i_s i_s}\) in \(\operatorname{tr}(D_1 A\cdots D_m A)\) is the cyclic product of the indicated arc entries. Equivalently evaluate at diagonal matrix units. One needs all lengths \(1\le m\le q\) unless the lower exclusions are assumed. At three, in an oriented graph, each two-path \(i\to j\to k\) ends on a shortcut \(i\to k\), a gap, or a reverse arc. The last is impossible under 3-freeness. Denote the first two sets of triples by \(\Delta,\Gamma\). Then
\[
 A^2=(A^2\circ A)+(A^2\circ F),\qquad
 (A^Tu)^T\operatorname{diag}(v)Aw
   =\sum_{\Delta}u_i v_j w_k+\sum_{\Gamma}u_i v_j w_k.            \tag{18}
\]
The second formula is the full trilinear identity, valid with signed inputs. Saturation at three is equivalent to \(\operatorname{supp}(A^2\circ F)=\operatorname{supp}F\), as a missing orientation is blocked exactly by a reverse two-path. In particular \(u=r,w=p\) makes the total in (18) equal to \(\sum_j v_j(1-r_j)(1-p_j)/q^2\).

### Arithmetic chains and the real Hodge metric

Use \(\mathcal O_q=\{a/b:\gcd(b,q)=1\}\), the localization at the prime for prime \(q\), and the intersection of the corresponding localizations for composite \(q\). Define \(\partial_1[ij]=[j]-[i]\) and
\[
                       \partial_2[ijk]=[jk]-[ik]+[ij].
\]
The transitive complex has just \(\Delta\) in degree two. For the [Grigor'yan–Lin–Muranov–Yau path complex](https://arxiv.org/abs/1207.2834), the allowed degree-two module consists of combinations of two-paths whose boundary is on arcs. A single gap path is excluded, but the **sum of coefficients at each ordered gap** need only vanish. Thus for each non-arc endpoint pair choose the least intermediate \(a\) as anchor and adjoin all
\[
                          [ijk]-[iak]\qquad (j\ne a).             \tag{19}
\]
This is a free basis together with the shortcuts, over \(\mathbb Z\) already. In an oriented graph with triangles use (19) at reverse endpoint pairs too. There are no two-step loops. Direct cancellation gives \(\partial_1\partial_2=0\). In particular the forbidden endpoint quotient of the two-path module is free of rank the number of reached ordered non-arcs. This avoids division by their path multiplicities, which may be nonunits.

Over the reals take cochain metrics \(M_0=\operatorname{diag}p,\ M_1=\operatorname{diag}(p_i p_j)\) on arcs and diagonal \(M_2\) with entries \(p_i p_j p_k\) on the above basis indexed by \(ijk\). This is one explicit metric on the difference basis. It depends on the choice of anchors. With \(d_0=\partial_1^T,\ d_1=\partial_2^T\) and adjoints in these metrics,
\[
 {\cal L}_1=d_0d_0^*+d_1^*d_1,\qquad
 {\cal L}_2=d_1d_1^*,\qquad
 \langle u,{\cal L}_1u\rangle
 =\|\partial_1 M_1u\|_{M_0^{-1}}^2+\|d_1u\|_{M_2}^2.            \tag{20}
\]
Here degree two is truncated. The nonzero upper spectrum in degree one is exactly the nonzero spectrum in degree two, by the singular values of \(M_2^{1/2} d_1 M_1^{-1/2}\). The lower spectrum is supplied by \(d_0^*d_0\) since the two images are orthogonal. In particular \(\dim\ker{\cal L}_1=|E|-n+1-\operatorname{rank}\partial_2\) on a connected graph, the actual first Betti number. The reported second nullity is for the truncation, with no assertion about \(\partial_3\). For \(u_{ij}=f_{ij}/(p_i p_j)\) the lower term vanishes exactly by circulation. Its upper energy measures shortcut defects and differences between path sums on common endpoints. The metrics and their inverses here are over \(\mathcal O_q\) as well because \(p_i\equiv1\bmod q\). Positivity and spectral statements use the real embedding.

Another metric, induced by orthogonal restriction of the full two-path cochain metric, replaces the sum of squares on (19) by the weighted variance of \(u_{ij}+u_{jk}\) over intermediates, with weights \(p_i p_j p_k\). Indeed one minimizes over addition of a constant on each forbidden fiber. Both choices have the same kernel. The lab uses (20).

### Theorem 5. Positive part of the upper Hodge energy

Assume no triangles and \(Bp={\bf1},\ p>0\). For \(U\subseteq O_i\) write \(N_i(U)=F_i\cap O(U)\), and set
\[
 \delta_i=\max_U[p(U)-p(N_i(U))],\qquad
 \eta_i=\max_{j\in O_i}(p_j-p_i)_+/q
\]
with zero for an empty maximum. For arbitrary positive \(v\) and arc cochains \(\ell\ge1\), let
\[
 {\cal E}_v(\ell)=\sum_{\Delta} v_i p_j p_k
            [\ell_{ij}+\ell_{jk}-\ell_{ik}]_+^2 .
\]
Then
\[
 \boxed{\frac12\sum_i v_i(\delta_i-\eta_i)_+^2
    \ \le\ \min_{\ell\ge1}{\cal E}_v(\ell)
    = \max_{t\ge0,\ \partial_\Delta t\ge0}
       \left(2\sum_{\Delta}t_{ijk}-\sum_{\Delta}
                          \frac{t_{ijk}^2}{v_i p_j p_k}\right).}   \tag{21}
\]
Here \(\partial_\Delta\) uses only transitive boundaries. Every feasible dual yields an actual nonnegative circulation \(\partial_\Delta t\), of mass \(\sum t\). For \(v=p\) the objective on the left is dominated by the upper part of (20) at the same cochain.

**Proof.** For a maximizing \(U\) every \(j\in U\) has
\[
 p(O_j\cap U)\ge \delta_i+(p_i-p_j)/q,
\]
by subtracting \(p(O_i\setminus U)+p(N_i(U))\) from \(o_j\). Order \(U\) by decreasing \(\ell_{ij}\). If the earlier mass is \(s\), at least \((a_i-s)_+\) of the outgoing mass goes to later \(k\), where \(a_i=(\delta_i-\eta_i)_+\). Each such transitive defect is at least one. Sum the left rectangles \(p_j(a_i-s)_+\) over this order. Their area dominates \(\int_0^{a_i}(a_i-s)\,ds\) since \(p(U)\ge a_i\). This proves the lower estimate.

For the dual, use \(w[x]_+^2=\max_{t\ge0}(2tx-t^2/w)\) and minimize the linear term over \(\ell\ge1\). It is finite exactly if \(\partial_\Delta t\ge0\), in which case \(\sum_e(\partial_\Delta t)_e=\sum t\). For attainment one can minimize a positive definite quadratic in the auxiliary variables \(s\ge0,\ s\ge\partial_\Delta^T\ell\) on their projected polyhedron, which is closed and nonempty. At a minimizer set \(t_{ijk}=v_i p_j p_k[\partial_\Delta^T\ell]_{ijk,+}\). The first-order conditions are precisely \(\partial_\Delta t\ge0,\ (\ell-1)^T\partial_\Delta t=0\), yielding equality. With rational data a rational optimum exists by fixing the active linear conditions including which positive parts vanish. This proves (21) without a limiting argument.

**PROVED · Relation to the rectangular Koszul complex at three.** With common copy weights \(p\), write \(W=p^TAp,\ G_0=p^TFp\). Then
\[
 W-G_0=P(1-P)\le H_{p,p}\le\sum p_i\delta_i
 \le\sum p_i\eta_i+\sqrt{2P\min{\cal E}_p}.                      \tag{22}
\]
The first identity expands (1). In the [paired arc complex](../../docs/atg3.md) the two legs map an arc matrix \(Z\) to the gap projections of \(MZ,ZN\), with independent generic arc matrices \(M,N\). The difference of the two next products projected to reverse arcs vanishes by associativity and the two-path support. The two generic ranks agree by trace duality and exchange of variables, so the kernel dimension \(H_{p,p}\) is at least \(W-G_0\) after rational copy scaling. Restricting to the row leg gives the upper bound by the sum of matching deficiencies. Indeed a generic minor is nonzero precisely when its pattern has a matching, and each row copy has deficiency \(\delta_i\). The final step uses (21) and Cauchy.

For the rectangular pair with row masses \(r\), column masses \(p\), on the pure minimum use the review of the two matroids in [atg3, “Both equalizers” and “Exact interlacing”](../../docs/atg3.md). Its bounds \(3H_{r,p}\le\sum r_i\delta_i,\ H_{r,p}\le r^TAp/9\) give the combined test
\[
 H_{r,p}\le\min\left\{r^TAp/9,\
     \big(\sum r_i\eta_i+\sqrt{2P\min{\cal E}_r}\big)/3\right\}.
\]
There is a reverse estimate upon swapping the graph and the laws. These are different complexes. At common masses the earlier identity is \(H_{p,p}=W-G_0+\Xi+\omega\). To prove \(P\ge1\) by that identity one needs \(\Xi+\omega\ge H_{p,p}\). Neither the Betti number nor (21) identifies those credits.

### PROVED · A necessary boundary circulation on the unbalanced tight class

For unit weights on a \(d\)-outregular 3-free graph the same proof with common row score \(1+3d\) gives
\[
 \min{\cal E}_{\rm unit}\ge\sum_i\delta_i(\delta_i+1)/2,\qquad
 \delta_i\ge[2d+1+d_i^- -n]_+ .                                 \tag{23}
\]
The discrete rectangles now have heights \(\delta_i,\ldots,1\), and testing the entire row gives the second bound. At \(n=3d+1\) write \(c_i=d_i^--d\). A nonzero imbalance requires a nonzero nonnegative circulation in the cone of **nonnegative transitive boundaries**, with optimal mass at least \(\sum_i c_i^+(c_i^++1)/2\) by (21). For \(n\le3d\), convexity yields at least \(n(3d+1-n)(3d+2-n)/2\). Every such circulation decomposes into cycles of length at least four. This conclusion retains a filling by transitive triples, additional data beyond Eulerianity.

**BARRIER · Exact optimum on the sinkless \(Z_{31}\).** In the step order \(1,2,3,4,8,9,16,17\) take
\[
 \ell=(1431,1496,1942,1800,1431,1495,1431,1559)/1431
\]
on every translate. For the 18 step pairs \(a,b\) with \(a+b\) a step modulo 31 set \(t=[\ell_a+\ell_b-\ell_{a+b}]_+\). The boundary per translated arc is
\[
 (11757,0,0,0,6161,0,7025,0)/1431 .
\]
It is supported where \(\ell=1\), proving by (21) that the unit optimum is \(31\cdot24943/1431\), below the constant cochain's \(31\cdot18\) but positive. With \(p_i=1/25\) divide by \(25^3\). Also the doubling orbit \(1,2,4,8,16,1\) would force the sum of lengths on step one to be at least 32 times itself under nonpositive defects. Thus a positive shortcut length cannot be assumed even on a 3-free saturated graph. Here \(P=31/25\).

## 6. PROVED · Longer path boundaries, shortcut lengths and coalescence

For each path \(i_0\to\cdots\to i_m,\ 2\le m\le q-1\) having shortcut \(i_0\to i_m\), form the integral arc vector
\[
 c_\gamma=\sum_{s=0}^{m-1}[i_s i_{s+1}]-[i_0 i_m].
\]
Its vertex boundary is zero by telescoping. This defines an additional free degree-two module mapping to arcs. These relations are imposed explicitly. They are not a consequence of just the degree-two GLMY equations for \(m>2\).

A positive length \(\ell\) with \(c_\gamma^T\ell\le0\) for all these paths exists iff there is no nonzero nonnegative combination of the columns \(c_\gamma\) that is entrywise nonnegative. Indeed normalize \(\ell\ge1\) and use the linear alternative, or repeat (21) with the coefficient \(2(m-1)\) in place of 2. A nonzero combination with nonnegative coefficients has positive total mass, since each column sums to \(m-1\). Thus the dual is again a circulation with a prescribed filling.

### Theorem 6. A sufficient condition with an exact collision term

Assume such a length on a \(q\)-free graph without sinks. Choose \(\sigma(i)\in O_i\) maximizing \(\ell_{ij}\). Then
\[
 O_i,\ O_{\sigma i},\ldots,O_{\sigma^{q-2}i},\ \{i\},\ I_i
\]
are pairwise disjoint. In fact if two out-rows overlap, following the chosen orbit from the earlier tail through the later one to the common head gives a shortcut strictly longer than its first, maximal arc. The remaining exclusions follow from girth. Thus minimum outdegree \(d\) gives \(n\ge1+(q-1)d+d_i^-\) at every \(i\). Averaging proves ordinary CH for this class and forces both degrees constant at equality.

For \(Bp={\bf1},\ p>0\), let \(b_s=(\sigma^s)_*p\) be the pushforward and \(D_s\) the sum of \(p_i p_j\) over unordered distinct pairs coalesced by time \(s\). Write \(U_i\) for the labels left outside the displayed partition, \(e_i=p(U_i),\ E_0=\sum p_i e_i\). Then
\[
 \begin{aligned}
 qP(P-1)&=qE_0-\sum_{s=1}^{q-2}D_s+
                     \tfrac12\sum_{s=1}^{q-2}\|p-b_s\|_2^2,\\
 qE_0&\ge(q-1)D_1 .                                                \tag{24}
 \end{aligned}
\]
To prove the identity sum \(P=p_i+\iota_i+\sum_{s=0}^{q-2}o_{\sigma^s i}+e_i\) with weights \(q p_i\). Use \(q\sum p_i\iota_i=P-\|p\|^2\) and \(\|b_s\|^2=\|p\|^2+2D_s\).

For the inequality order a fiber \(S=\sigma^{-1}(j)\) by decreasing \(\ell_{ij}\). Every internal arc goes forward by the shortcut through its head to \(j\). For \(i\in S\) let \(M=S\cap O_i,\ m=p(M)\), and let \(g'\) be the mass of earlier gaps in the fiber. These gaps are in \(U_i\) because no other member of \(S\) lies in \(O_{\sigma^s i},\ 1\le s\le q-2\), by the return through \(j\). If \(M\ne\varnothing\) choose its last member \(k\). Its exits avoid \(M\) and all earlier gaps by the ordering, avoid \(i,I_i\) by girth, and avoid the later out-rows by disjointness for \(k\), whose orbit agrees from step one. Hence
\[
 p(O_k)\le p(O_i)-m+e_i-g',\qquad
 q(e_i-g')\ge qm+p_i-p_k\ge(q-1)m .
\]
For empty \(M\) use \(e_i\ge g'\). Summing with weights \(p_i\) counts adjacent pairs once in \(m\) and gap pairs once in \(g'\), proving (24).

**PROVED.** At three this gives \(3P(P-1)\ge D_1+\|p-b_1\|^2/2\). For all \(q\) it suffices that \(\sum_{s=2}^{q-2}(D_s-D_1)\le D_1\), in particular if \(\sigma\) is a permutation on its image. At three the earlier shared-label theorem in [atg3](../../docs/atg3.md) also handles a sink in each out-neighborhood without a global length. The contribution of (24) is the explicit multiple-depth correction.

**OPEN.** No bound here pays for arbitrary later mergers in weighted (24). More fundamentally, §5 shows why the existence of lengths cannot be taken for granted. A graph outside the class needs a nonnegative boundary circulation, while the §1 circulation has quantitative vertex bounds. Equality of these two feasible sets has not been established.

## 7. PROVED · Zeta coefficients, minors, inverse kernels and marked labels

### The shortest-cycle coefficient

For weights \(w\) put \(A_w=A\operatorname{diag}w\). Over characteristic zero the [Bowen–Lanford determinant](https://people.math.harvard.edu/~knill/history/lanford/papers/BowenLanford.pdf) has formal expansion
\[
 D_w(u)=\det(I-uA_w)=
 \exp\left(-\sum_{m\ge1}\operatorname{tr}(A_w^m)u^m/m\right).
\]
Logarithmic differentiation and the geometric inverse prove it coefficientwise with constant term one. More directly the permutation expansion is a sum over vertex-disjoint directed cycle collections \(\mathcal C\), including the empty one, of
\[
 (-1)^{|\mathcal C|} u^{\sum |C|}\prod_{i\in\cup C}w_i .
\]
The sign follows since a cycle of length \(m\) contributes \((-1)^{m-1}(-1)^m\). This proof is integral and also permits individual arc weights. For girth \(>q\) the first possible term after 1 is
\[
 -N_{q+1}(w)u^{q+1},\qquad
 N_{q+1}(w)=\sum_{|C|=q+1}\prod_{i\in C}w_i
           =\operatorname{tr}(A_w^{q+1})/(q+1).
\]
Every such closed walk is simple up to cyclic choice of its start. Thus over \(\mathcal O_q\)
\[
 \boxed{\det(I+qA_w)\equiv1+(-1)^q q^{q+1}N_{q+1}(w)
                                     \pmod{q^{q+2}}.}             \tag{25}
\]
For arbitrary formal weights this is a polynomial congruence over the integer polynomial ring. For arbitrary real weights use the coefficient identity, without a reduction map. In particular \(w=p,r\) give the **same** residue as unit weights, since \(p_i,r_i\equiv1\bmod q\). Although \(\det R=\det B\prod p_i\), the weighted determinant in (25) has an unweighted identity term and generally differs from \(\det R\).

### Minors including singular \(K\)

Every principal submatrix inherits (25), with cycles confined to its label set. For the whole matrix or such a restriction put \(D=\det B,\ L_B=\operatorname{adj}B,\ a=L_B{\bf1},\ b=L_B^T{\bf1},\ s={\bf1}^Ta\). Then
\[
 \begin{aligned}
 L_B&\equiv D\sum_{m=0}^{q+1}(-qA)^m\pmod{q^{q+2}},\\
 \det K&=D-s,\qquad
 D\operatorname{adj}K=(D-s)L_B+ab^T .                            \tag{26}
 \end{aligned}
\]
The rank-one identities follow first for \(B-tJ\) at generic \(t\) and then by polynomial specialization, also at a singular \(K\). Only \(D\) is divided out. The formulas work for \(I+qA_w\) and its rank-one subtraction in exactly the same way. For instance \(L_{B,ii}\) omits exactly the shortest cycles through \(i\), counted by \((A^{q+1})_{ii}\). With \(m\) labels and \(W_j={\bf1}^TA^j{\bf1}\), (26) gives
\[
 \det K\equiv (1-m)(1+(-1)^q q^{q+1}N_{q+1})
                    -\sum_{j=1}^{q+1}(-q)^j W_j
                  \pmod{q^{q+2}} .
\]
Open walks enter already at the first digit. Simply transferring the cycle-only congruence to \(K\) would be wrong.

### A stochastic inverse at the real place

On the pure minimum define \(Y=\epsilon X_p^{-1}H\). By the marginal identities of §1,
\[
 Y{\bf1}={\bf1},\quad YR=\epsilon I+{\bf1}p^T,\qquad
 RY=\epsilon I+{\bf1}r^T .                                        \tag{27}
\]
Both \(Y\) and \(R\) are primitive stochastic matrices, since \(Y\) is positive off diagonal on at least three labels and \(R\) is strong with positive diagonal. On the quotient by constants \(Y=\epsilon R^{-1}\). If \(1,\mu_2,\ldots,\mu_n\) are the eigenvalues of \(R\), counted algebraically,
\[
 \epsilon<|\mu_j|<1,\qquad
 |\det B|\prod_i p_i>\epsilon^{n-1},\qquad
 1+\epsilon^m\sum_{j>1}\mu_j^{-m}=\operatorname{tr}Y^m\ge0 .
\]
Also \(\epsilon+p_i=(YR)_{ii}<q p_i\), since row \(i\) of \(Y\) puts positive mass on a successor of \(i\), whose entry in column \(i\) of \(R\) is zero. Reverse for \(r\). Thus \(p_i,r_i>\epsilon/(q-1)\). These are simultaneous arithmetic and positive-real restrictions, including an integer determinant lower bound in one fixed residue class.

### Tight outregular graphs with marked labels

Assume \(n=qd+1,\ A{\bf1}=d{\bf1},\ p_i=1/n\), and \(c=A^T{\bf1}-d{\bf1}\ne0\). Suppose a nonempty set \(M\) satisfies \(r_i=p_i\) on \(M\), as in the marked construction in [Turn 2, Theorem D](dag_turn2.md). Write \(U=V\setminus M\). By (26), \(\operatorname{adj}K=D p r^T\) and any marked column gives the **integer** \(t=D/n^2\equiv1\bmod q\). Its residue modulo \(q^{q+2}\) is fixed by dividing (25) by \(n^2\). Put
\[
 w=(nt\,r-t{\bf1})/q .
\]
Every \(nt r_i\) is an entry of \(\operatorname{adj}K\) and is \(1\bmod q\) (use an off-diagonal entry in its column). Hence \(w\) is integral and
\[
 B^T w=-t c,\qquad {\bf1}^Tw=0,\qquad w_M=0 .
\]
If in addition \(c_M=0\), then \(A_{U,M}^T w_U=0\). Thus the matrix with rows \(U\), columns \(M\) and one extra all-ones column has deficient row rank over \(\mathbb Q\) and every prime field, by dividing \(w\ne0\) by the gcd of its entries. Expanding \(B^{-T}\) to two digits shows \(\sum_{j\to i}c_j\equiv0\bmod q\) at every mark. Higher terms come from (26). If \((Ac)_i>0\) at every mark, counting entries into \(C^+=\{j:c_j>0\}\) also gives \(|M|\le\sum_{j\in C^+}(d+c_j)\).

**BARRIER.** Theorem A by itself need not supply \(r_i=p_i\) at a balanced label. The divisibility and rank test just proved uses the extra mark hypothesis. None of these tight-class arguments assumes an inverse for its singular \(K\).

## 8. PROVED · A Schur bound using the first three moments

For the closed stochastic matrix with \(p>0\), girth gives
\[
 \operatorname{tr}(R-X_p)^j=0,\qquad
 \operatorname{tr}R^j=s_j:=\sum_i p_i^j,\qquad 1\le j\le q.       \tag{28}
\]
In the second equality any closed walk with a genuine move would give a short closed walk after removing holds. No commutation of \(A\) with \(X_p\) is needed. For \(d\)-outregular adjacency, separating one constant eigenvector gives \(\sum_{j>1}\lambda_j^k=-d^k\) for all \(1\le k\le q\), even without normality or indegree regularity.

### Theorem 7. Real-part energy and indegree variance

For a pure minimum set
\[
 C=1-s_2,\quad T=1-s_3,\quad
 V=\frac1P\sum_i p_i((B^Tp)_i-1)^2,\quad
 L=qP-2-(q-2)s_2-V .
\]
Then
\[
                         L(3C+L)^2>4T^2.                          \tag{29}
\]
On **any** \(q\)-free \(d\)-outregular graph with \(d>0\), a separate version is
\[
 L_0=\frac nd-2-\frac{\sum_i(d_i^--d)^2}{nd^2},\qquad
                         L_0(3+L_0)^2>4 .                        \tag{30}
\]
In particular at \(n=qd+1\) the normalized indegree variance is strictly below \(q-2+1/d-\kappa_0\), where \(\kappa_0\) is the unique positive root of \(x(3+x)^2=4\). The penalty for imbalance survives a nonnormal Schur decomposition.

**Proof.** For the nonconstant eigenvalues \(x+iy\) of \(R\) write \(a=\sum x^2\). By (28), \(\sum y^2=a+C,\ \sum(3xy^2-x^3)=T,\ \sum x=P-1<0\). Here \(C\ge2/3,\ 0<T\le1\) since \(p_i<1/q\). The same hypotheses hold with \(C=T=1,\ \sum x=-1\) for the remaining eigenvalues of \(A/d\).

Let \(m\) be the largest positive real part of a nonreal conjugate pair, or zero if there is none. For \(a\le C\),
\[
 T\le3m(a+C)-2m^3+(a-2m^2)^{3/2}
      \le\sqrt{a/2}\,(3C+2a).
\]
Use the chosen pair for the negative cubic term and the Euclidean norm for the remaining cubes. The function increases up to \(m=\sqrt{a/2}\), since \(2m^2+2m\sqrt{a-2m^2}\le2a\le a+C\) by the elementary square bound. Equality in the last estimate of \(T\) would leave just the positive pair with nonzero real parts, impossible by the first moment. For \(a>C\) the strict final inequality already follows from \(C\ge2/3,\ T\le1\). Without the first moment restriction a single pair \(x\pm iy,\ y^2=x^2+C/2\) attains the bound for its value of \(T=4x^3+3Cx\).

For the closed chain take \(S=\sqrt{X_p}B\sqrt{X_p}\), similar to \(R\), with unit right eigenvector \(e=\sqrt p/\sqrt P\). In a unitary basis starting with \(e\), the squared norm of the first row excluding its diagonal entry is \(\|S^Te-e\|^2=V\). The squared Frobenius norm is \(s_2+q^2\sum_{i\to j}p_i p_j=qP-(q-1)s_2\), using **binary** adjacency. Schur triangularization on the remaining block gives
\[
                    2a+C\le qP-(q-1)s_2-1-V .
\]
Thus \(2a\le L\), proving (29). For \(A/d\) use \(e={\bf1}/\sqrt n\), norm squared \(n/d\), and first-row excess \(\sum(d_i^--d)^2/(nd^2)\). This proves (30). \(\square\)

**PROVED · A finite-order refinement.** When \(a\le C\) and a positive nonreal pair is present, write \(s=-\sum x\). Necessarily
\[
             2m^2+\frac{(s+2m)^2}{n-3}\le a .
\]
Apply Cauchy to the remaining \(n-3\) eigenvalues, for \(n>3\). Substituting this smaller upper endpoint for \(m\) into the increasing cubic estimate retains information on the first moment. With no positive pair use \(T\le a^{3/2}\). These tests do not exclude near-regular tight supports.

### BARRIER · Exact countermodels to spectral relaxations

The following are **weighted matrices**, outside the binary class. They illustrate which constraints still admit \(P<1\).

1. For every \(q\), use \(A=2P_{2q}\), twice a cyclic permutation. It is normal and integral with girth \(2q\), \(d=2,\ n=2q\), \(P=2q/(1+2q)\) and \(\det B=1-(2q)^{2q}\). The finite geometric inverse gives \(H=B^{-1}+J/(1+2q)>0\) because the most negative entry of \(B^{-1}\) has magnitude \((2q)^{2q-2}/((2q)^{2q}-1)<1/(2q+1)\). This satisfies the moments and congruence, while its Frobenius norm exceeds the binary budget.
2. At three let
\[
 T_0=\frac1{100}\begin{pmatrix}0&20&19\\0&0&20\\0&0&0\end{pmatrix},
 \quad U_0=\frac{({\bf1}-T_0{\bf1})({\bf1}-T_0^T{\bf1})^T}
                         {3-{\bf1}^TT_0{\bf1}},
 \quad S=I_4\otimes T_0+P_4\otimes U_0,\quad A=\tfrac{59}{16}S.
\]
The diagonal blocks are transitive, all cross-block steps advance once around a four-cycle. Thus the support is triangle-free. Both marginals of \(S\) are one. Here \(n=12,\ d=59/16,\ p=r=(16/193){\bf1},\ P=192/193\), and exact inversion gives
\[
                 \min H=\frac{5586291435357910486016}{13086934816964801655473}>0 .
\]
All entries are local at three and (25) holds with actual arc weights. Even the **spectral** Schur consequence \(\sum|\lambda(A)|^2\le nd\) holds strictly. Fourier transformation of the four blocks gives \(M_\omega=T_0+\omega U_0\). For \(\omega=1,-1,i,-i\) take the diagonal matrices with diagonals \((1,1,1),(1,3,11),(3,5,7),(3,5,7)\), respectively. Apply the Frobenius bound after similarity by \(G_\omega^{-1/2}\). The exact result is
\[
 \sum |\lambda(S)|^2\le\sum_\omega\operatorname{tr}
       (M_\omega G_\omega M_\omega^*G_\omega^{-1})
       =4930545442/1677088875<3<12/d .
\]
But \(\max A_{ij}=1475/964>1\). The estimate bounds eigenvalue energy, not the actual Frobenius norm of this weighted matrix. This example has \(qd<n\) and violates the weighted **closed-score** threshold \(1+qd\le n\). It is not an integral CH violation.

**OPEN.** The examples separate moments, inverse positivity and the leading cycle digit from entrywise binary restrictions. They do not preclude a stronger argument using the full collection of binary principal minors, or a proof using (27) together with forbidden path tensors.

## 9. PROVED · Exact diagnostics and reproducibility

Run from this directory with the specified interpreter.

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn9_datg_lab.py
```

There are 32 inputs, the 25 in [dag_controls.py](dag_controls.py) and seven additional fixtures. The masks of Prime10 and Best14 are from [Turn 4](dag_turn4.md). The crown \(C\) and \(C_1(C_2(C))\) use exactly the block order in [Turn 7, §2](dag_turn7_dagt.md). The two added intervals have \((q,n,d)=(3,31,10),(7,15,2)\). Twenty-six inputs meet the indicated girth test. The six controls with short cycles are kept separate. The \(Z_{31}\) here uses eight steps, so it is off the \(P=1\) boundary.

### Flow certificates

The following are minima with **closed** inequalities. \(a\) minimizes \(\max_i d_i/p_i\) with \(d\ge p\). \(b,c\) minimize the edge multiplier of \(q p_j\), respectively \(q\min(p_j,r_i)\), under \(p\le d\le k p\), where \(k=qP-1\) is computed separately on every input. \(e\) minimizes the common upper factor for both vertex laws with both lower bounds. \(s\) minimizes the cap multiplier of \(p_v\) at each ordered gap \((i,v)\) for a two-step split with first marginal \(f\) and the same \(p\)-box. Here \(d\) always denotes the common flow marginal. A value equal to the threshold at a closed optimum does not by itself give strict slack.

| Graph | \(a\) | \(b\) | \(c\) | \(e\) | \(s\) |
|---|---:|---:|---:|---:|---:|
| \(C_4\) | 1 | 1/3 | 1/3 | 1 | 1 |
| \(C_7^{1,2}\) | 1 | 1/6 | 1/6 | 1 | 1/2 |
| \(C_7^{1,2}[C_4^7]\) | 1 | 1/27 | 1/27 | 1 | 1/9 |
| \(Z_{31}\) | 1 | 1/24 | 1/24 | 1 | 1/14 |
| Mirror14 | 1139741/1058069 | 1139741/3337551 | 174445/216996 | 174445/36166 | 1139741/1112517 |
| Best14 | 1 | 20308891/122531004 | 15733804/30632085 | 15733804/3486121 | 20308891/41750768 |
| Prime10 | 119657/103943 | 119657/343257 | 3595/2238 | 3595/373 | 119657/114419 |
| \(C\) | 1676165/963878 | 1676165/4316208 | 2155046015113/132167778888 | 642169/3676 | 1676165/1438736 |
| \(C_1(C_2(C))\) | 72203987296/72122848489 | 72203987296/216368545467 | 117910241889818729/15911889456551820 | 642169/3676 | 10314855328/10305839905 |

The script also computes both edge minima without the upper occupancy constraint. For \(C\) the two-sided minimum then drops to \(642169/66168\), and on the double wrap to \(642169/99252\). A cap of \(2P\) used for otherwise unbounded edges or vertices is harmless at these optima. Decompose into simple cycles and remove weight while keeping the lower demands, until every remaining cycle meets a tight lower label. The total cycle weight is then at most the sum of the lowers, at most \(2P\). In the gap network the same argument applies in the expanded graph, whose cycles pass through split labels.

For each parameter \(t\), upper bounds are affine with nonnegative slope. The solver starts with the necessary individual lower-to-upper ratios and zero, clears denominators and uses integer max flow. Every failed cut gives a strictly larger necessary ratio or a zero-slope infeasibility proof. Only finitely many different ratios exist. At success it checks every bound and conservation exactly. Thus the last lower bound and the returned primal certify optimality. The optional flag `--certificates` prints the attaining cut or individual edge bound and a common-denominator primal vector in network order. In-nodes are numbered from zero, out-nodes from \(n\), and auxiliary gap nodes from \(2n\). The gap network uses out-node \(i\) to \((i,v)\) with cap \(t p_v\), then to in-node \(j\) whenever \(i\to j\to v\). For the separate test preserving **both** arc marginals the lab solves one bipartite flow per middle label as in §1 and verifies the violating rectangles at failures.

**BARRIER.** On Prime10, label 8 has two exits and \(p_8=14380/231457,\ r_8=1492/231457\). Hence the two-sided edge multiplier is at least \(p_8/(6r_8)=3595/2238\), attained above. On Mirror14, Prime10 and the two crown examples one unit of gap capacity also fails. No pure minimum is exhibited. Inverse10 and SplitCrown18 do not even permit the original occupancy box at their own \(P>1\), with respective \(a=67/16,1191/253\). The lab uses the closed occupancy optimum for their diagnostic flow.

### Entropy and homology certificates

In the table the integers \(j\) in the two pressure columns denote **closed** intervals \([j,j+1]10^{-9}\). “exact 0” denotes equality. The first uses the lab's deterministic strict circulation where feasible, the second the stationary jump flow \(f^\circ\). “Blocked” counts middle labels failing the two-marginal gap test for \(f^\circ\). The two Betti numbers refer to degree one for transitive triples alone and for the full allowed path module. The last column is the unweighted shortest-cycle coefficient \(N_4\).

| Graph | \(\Phi(f)\) | \(\Phi(f^\circ)\) | Blocked | \(\#\Delta,\#\Gamma\) | \(\beta_1^\Delta,\beta_1\) | \(N_4\) |
|---|---:|---:|---:|---:|---:|---:|
| \(C_4\) | exact 0 | exact 0 | 0 | 0,4 | 1,1 | 1 |
| \(C_7^{1,2}\) | −375600206 | exact 0 | 0 | 7,21 | 1,1 | 7 |
| \(C_7^{1,2}[C_4^7]\) | −1935509759 | exact 0 | 0 | 896,1372 | 1,1 | 1799 |
| \(Z_{31}\) | −2205193122 | −559615788 | 0 | 558,1426 | 0,0 | 1147 |
| Mirror14 | −392196660 | −87264110 | 11 | 76,122 | 1,1 | 45 |
| Best14 | −592950886 | −83886317 | 8 | 70,146 | 1,1 | 69 |
| Prime10 | −309986710 | −97481403 | 8 | 32,50 | 1,1 | 18 |
| \(C\) | −487606253 | −277279119 | 15 | 255,194 | 2,2 | 70 |
| \(C_1(C_2(C))\) | −62386591 | −570384 | 25 | 1130,453 | 1,1 | 174 |
| Inverse10 | −804623851 | −521045865 | 0 | 0,52 | 16,7 | 16 |

For example on Prime10 at \(j=0\), \(U=\{2\}, V=\{5\}\), the normalized excess \((f^\circ(U,j)+f^\circ(j,V))/d_j^\circ-1\) is
\[
 70756885105379509744873479508833796765/
 236402440535531251450272028254214847277>0.
\]
The two arcs through 0 and their shortcut form a transitive triple. The strict flows in the table start with an optimum for \(a\), scale by \((1+k/a)/2\) and add a shortest return cycle through each arc at half of the smallest remaining per-visit slack. The choices are reproducible in label order. Their arc bounds, two-step marginals and cycle decompositions are checked directly. For the two inputs without a strict box the first pressure is evaluated at the closed optimum as stated above.

The log enclosures use powers of two for range reduction, followed by \(2\sum_{j=0}^{31}v^{2j+1}/(2j+1)\) for \(v=(x-1)/(x+1)\in[0,1/3]\). The tail is below \(3/3^{65}\). Flooring at scale \(2^{108}\) costs at most 320 scale units in the doubled sum. Indeed each product error is bounded inductively by 4 units, since one multiplication step contributes at most \(4/9+2/3+1<4\), and each division adds less than one. The lab evaluates both sides of (7) separately whenever the complete split has positive arc probabilities. Otherwise it uses only the canceled expression with \(g>0\). On the triangle \(C_3\) all gap denominators vanish and the functional is undefined.

### Spectral and arithmetic certificates

The lab forms the symmetric representative \(S=M_1^{1/2}{\cal L}_1M_1^{-1/2}\) of (20), truncating entries towards zero on a dyadic grid by integer square roots. The actual matrix is positive **semidefinite**, and its nullity is obtained independently by integer elimination on the boundary columns. Use the optional flag `--spectra` to print every ordered arc enclosure and the positive degree-two spectra for both the transitive and full path complexes, with exact zero counts. The default displays the first positive and largest arc eigenvalue and, through order 31, the first positive transitive degree-two eigenvalue when present. For example on Mirror14 these lie respectively in \([305091,305126]10^{-6}\) and \([7543424,7543539]10^{-6}\).

Floating eigensolvers only propose a dyadic matrix \(Q_0\) and a sorted nonnegative dyadic diagonal \(\Lambda_0\). The lab certifies \(\|Q_0^TQ_0-I\|_2\le\eta<1\) and \(\|SQ_0-Q_0\Lambda_0\|_2\le e\) by absolute row and column sums and the per-row truncation count. Scaled integer dot products evaluated in binary64 are exact here because the lab first bounds every absolute partial sum below \(2^{53}\) by Cauchy for Gram columns and an absolute row sum times the maximum entry for the residual. All subsequent error bounds use rational arithmetic. Singular values of \(Q_0\) lie in \([1-\eta,1+\eta]\). The min-max bounds for singular values of the two products differing by the residual therefore enclose the eigenvalue corresponding to \(x\) in
\[
 \left[\max\{0,((1-\eta)x-e)/(1+\eta)\},\
                   ((1+\eta)x+e)/(1-\eta)\right].
\]
This does not rely on a floating tolerance for rank. The trilinear identity is checked at \(p,p,p\), \(r,p,1/z\), \(r,r,p\), and \(d^\circ,r,p\), retaining the reverse term on negative inputs. The exact Hall deficiencies and (21) are checked at explicit cochains for all three outer laws, with primal and dual equality on \(Z_{31}\).

All 26 free inputs satisfy the integer and both weighted instances of (25), the closed and open moments and the relevant Schur bounds. The lab checks (26) including the full adjugate at singularity, every one-label deletion digit on free inputs, and the signed derivative. The following are residuals of (25) with the formal trace term \(\operatorname{tr}(A_w^{q+1})/(q+1)\) on the six forbidden controls. In this sample the three weights give the same residual in each row.

| Forbidden control | \(q\) | Modulus | Residual | Reverse two-paths |
|---|---:|---:|---:|---:|
| \(C_3\) | 3 | 243 | 27 | 3 |
| \(C_8^{1,2,3}\) | 3 | 243 | 216 | 24 |
| \(C_{29}^{1,\ldots,10}\) | 3 | 243 | 54 | 87 |
| \(C_{59}^{1,\ldots,20}\) | 3 | 243 | 135 | 177 |
| \(C_8^{1,2}\) | 4 | 4096 | 3584 | 0 |
| Marked13 | 3 | 243 | 0 | 81 |

**BARRIER · Marked13 passes all three residues.** The cutoff-four interval illustrates why the triangle tensor alone cannot detect the next cutoff. For a different failure mode, use the following 13 outgoing bit masks, starting at label zero,
\[
 (1218,2372,4737,1232,2400,4744,3108,4626,2061,4115,294,525,1283).
\]
This is a binary oriented graph with \(n=3d+1,\ d=4\), indegree deviation \(c=(1^3,(-1)^3,0^7)\) in repetition notation, and \(A^Tc=c\). It has \(p={\bf1}/13,\ r=(4{\bf1}-3c)/52\). The labels \(8,\ldots,12\) have \(c_i=0,\ r_i=p_i,\ (Ac)_i>0\), with successor surpluses \(1,1,1,1,2\). The determinant is \(-55047356=13^2(-325724)\), and the marked rank witness of §7 is \(w=81431c\). This verifies the marked arithmetic on an unbalanced input **without** assuming girth.

The triangle totals at weights \(1,p,r\) are \(27,\ 27/2197,\ 531/35152\), all zero modulo 9. Thus the order-three correction \(27N_3(w)\) vanishes modulo 243. The order-four term is still a simple cycle count by orientation, with \(N_4=85\) at unit weights. All three residues in the table are zero, while \(\operatorname{tr}A^3=81\) immediately rejects the input. Also \(\pi=({\bf1}+c/3)/13\) by \(A^Tc=c\), giving \(M=-2/169\) and spread exactly \(k=2\) in (11). The two-sided arc optimum with the occupancy box is \(1/3\) and the unit gap cap is feasible, yet every middle label fails the two-marginal test for the canonical flow. This single control separates the determinant digit, marked arithmetic, arc capacities and endpoint coupling from the full short-walk condition.

## 10. OPEN · The remaining sign

For the pure problem a finite sufficient target at every \(q\) is
\[
 \sum_i \pi_i p(F_i)\ \ge\ (q-2)\sum_i\pi_i p(O_i),\qquad
             R^T\pi=\pi,\quad {\bf1}^T\pi=1 .
\]
On a strict minimum (9) gives the opposite strict sign, so a proof from girth and the structural conditions would close CH. Theorem 2 routes demands from a bounded circulation, but does not recover these stationary marginals. Theorem 5 forces a boundary circulation on an unbalanced tight uniform graph, but does not pay the required Koszul credit. The spectral countermodels identify a remaining use for binary support. The mixed cone additionally has the cases in Theorem 4. No limit passage, positive experimental margin or small denominator is used to claim the missing implication.


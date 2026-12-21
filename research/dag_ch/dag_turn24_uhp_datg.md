# Turn 24 · Transitive triangles, branching transport and threshold obstructions

**OPEN.** This turn does not prove unrestricted Caccetta–Häggkvist at three or in general. The graph closure results below allow unbounded degree. The type-order theorem concerns branching in a quotient, with no bound on the size of a realization.

**PROVED.** The adjacent common-neighborhood criterion at three needs no outregularity. A counting test on the transitive-triangle digraph covers arbitrary local minimum degrees. The first branching continuous systems satisfy relay repayment at every cutoff and direct repayment at three. The local-sink cut theorem now covers arbitrary masses on the transitive blowups classified in [Turn 22](dag_turn22_uhp_datg.md).

**BARRIER / KILLED.** The summed single-successor bound can exceed the true sum by an unbounded amount per arc even at tightness. At larger cutoffs an arbitrary loss can appear after the first expansion, even with sinks in all adjacent common neighborhoods. First-failure stationarity, signed perturbations, threshold deletion and induced SNC give simultaneous obstructions, but the linear induced-price averages have an exact redundancy.

The [offline lab](dag_turn24_uhp_datg_lab.py) verifies the finite calculations. All general claims are argued below. Only the price arguments use the SNC26 premise and its weighted implication as in [Turn 16, §3](dag_turn16_uhp_datg.md).

## 1. PROVED · An arc identity without regularization

Let \(D\) be a finite loopless oriented graph of directed girth \(>q\ge3\). Use tail rows, \(O_i,I_i,F_i\) for successors, predecessors and nonneighbors other than \(i\), and \(A,F=J-I-A-A^T\) for the arc and gap matrices. Write \(n=|V|,\ N=|E|,\ r=\delta^+(D)>0,\ h=q-2\), and set
\[
 a_i=d_i^+-r\ge0,\qquad c_i=d_i^--r,\qquad L=\sum a_i=\sum c_i .
\]
The order goal is \(n\ge qr+1\). For \(e=(i,j)\) let
\[
 U_e=O_i\cap O_j,\quad u_e=|U_e|,\quad v_e=|I_i\cap I_j|,
 \quad E^-_e=F_j\setminus I_i,\quad
 s_e=(q-3)r+u_e-|E^-_e|-a_j .
\]
At three with regular outdegrees this is exactly the question's \(s\). In the digraph \(T(D)\), \(e\to f=(j,k)\) if \(k\in U_e\). The two degrees of \(e\) are \(u_e,v_e\). Since \(O_j\cap I_i=\varnothing\), one has
\[
 s_e=u_e-v_e+qr+1-n+c_i+c_j .
\]
The transitive triples cancel and give
\[
 \boxed{\sum_E s_e=N(qr+1-n)+\mathcal D,\qquad
 \mathcal D=\sum_i c_i(d_i^++d_i^-)
 =2rL+\sum_i(c_i^2+a_i c_i)\ge rL+\sum_i c_i^2 .}                    \tag{1}
\]
In particular a single extra outgoing edge forces a strict premium. This count keeps the original neighborhoods intact.

Start \(Y_0(e)=\{j\}\cup U_e,\ Y_{t+1}=Y_t\cup O(Y_t)\). Define losses \(b_{et}=r-|Y_{t+1}\setminus Y_t|\) for \(0\le t<h\), and \(Z_e=Y_h\setminus Y_0\). Return exclusion gives
\[
 O_j\setminus U_e\subseteq Z_e\subseteq (O_j\setminus U_e)\cup E^-_e .
\]
Every allowed start is reached in one step from \(i\), and is \(j\) or a successor of \(j\). A forbidden return has length at most \(q\). Hence the **unused count**
\[
 \gamma_e=d_j^+-u_e+|E^-_e|-|Z_e|\ge0,\qquad
 s_e=\sum_{t=0}^{h-1}b_{et}-\gamma_e .                                \tag{2}
\]
This is the integer version of the full arc equation, with the head-degree correction already charged. Write \(\ell_e=\sum_{1\le t<h} b_{et}\). For nonempty \(U_e\),
\[
 b_{e0}\le
 \min\left\{\min_{k\in U_e}\left[d^+_{U_e}(k)-a_k\right],
 \quad u_e-d_j^++\min_{k\in U_e}(u_{jk}-a_k)\right\}.                 \tag{3}
\]
Indeed all exits of each \(k\) outside \(U_e\) are new in the first expansion, and its \(d_k^+-u_{jk}\) exits outside \(O_j\) are additional to \(O_j\setminus U_e\). For empty \(U_e\), \(b_{e0}=-a_j\). If \(b_{e0}=t>0\), then \(U_e\) has minimum internal degree at least \(t\). Under proper CH at the same cutoff this needs \(|U_e|\ge qt+1\).

### Theorem 1 · No regularity hypothesis at three

Suppose every nonempty \(U_e\) contains a \(k\) with \(d^+_{U_e}(k)\le1+a_k\). If \(q=3\), then \(n\ge3r+1\). At arbitrary cutoff the same conclusion \(n\ge qr+1\) holds under the additional aggregate condition
\[
 \sum_e\ell_e\le\sum_e\gamma_e .                                      \tag{4}
\]
In particular it suffices that the average later expansion per step be at least \(r\), when later steps exist. The condition at three includes \(\delta^+(U_e)\le1\) everywhere, even if pruning to regularity would destroy the witnesses.

**Proof.** In a failure, (1)–(4) force \(N+rL+\sum c_i^2\le\sum s_e\le N\). Thus \(a=c=0,\ n=qr,\ b_{e0}=1\) on every arc. Every \(U_e\) is nonempty and has minimum degree one. Choose a smallest one, \(U_{ij}\) of size \(m_0\), and a member \(k\) with just one exit in it. Its \(r-1\) other exits exhaust the first expansion, so it hits all of \(O_j\setminus U_{ij}\). Consequently \(|U_{jk}|=r-m_0+1\). Each \(z\in U_{jk}\) has at least \(m_0\) exits in \(O_j\), by the global minimum applied to \(j\to z\). Of the \(m_0-1\) labels outside \(U_{jk}\) there, one is \(k\), inaccessible since \(k\to z\). This forces minimum degree at least two in \(U_{jk}\), a contradiction. \(\square\)

### KILLED · First-stage sinks do not guarantee the later growth row by row

For any \(q\ge4,\ D_0\ge2\), take \(q+2\) cyclic cells with complete consecutive joins. Set \(d_2=D_0\), all other \(d_i=0,\ r=qD_0+1,\ N_i=r-d_{i-1}\). Cell 2 is the interval with forward steps \(1,\ldots,D_0\) on \(r\) labels. Other cells are independent. This is \(r\)-outregular of girth \(>q\). Internal arcs have the next independent cell in common plus possibly an initial internal interval, and cross arcs have at most an internal successor interval in common. Every nonempty intersection has a sink.

On a cross arc from cell 0 to cell 1, \(U=\varnothing\). Expansion gains \(r\) in cell 2, then \(r-D_0\) in cell 3, then \(r\) at every remaining step. The later loss is \(D_0\). Thus the six-line proof cannot simply reuse the first-stage bound for the complete union. This does not refute (4) in aggregate or CH. The unconditional higher-cutoff analogue with only the intersection hypothesis is **OPEN** here.

**Index correction to Turn 22, Theorem 1.** In its notation \(N_i=r-d_{i-1}\), so the total size of cells \(i+2,\ldots,i+q-1\) is \(hr-\sum_{a=1}^{q-2}d_{i+a}\). The displayed \(L_i\) there started one index too late. The summed value \(h(1-r)\) is unchanged, since the corrected correlation lags are \(2,\ldots,q-1\), all zero for that two-spike pattern. The earlier lab used the actual cell masses. The Turn 22 files are unchanged.

## 2. PROVED · Cycle prices and the exact union correction

At three with regular outdegrees \(s_e\le u_e+u_f-r\) for every transition. Thus on any directed cycle of \(T(D)\),
\[
 \sum (s_e-2u_e+r)\le0 .
\]
The potential is simply \(u_e\), since the summand is bounded by \(u_f-u_e\). A stationary law here means a nonnegative circulation of total mass one, projected to its tail marginal. Its extrema for a scalar statistic are the minimum and maximum directed cycle means, by subtracting positive cycle flows. The uniform distribution on \(E\) need not be such a marginal. Adding artificial holding loops at sinks changes this problem.

### A threshold-count criterion on \(T(D)\)

Let \(P_h(i)\) be the punctured ball of radius \(h\). For any arc \(f=(j,k)\) put \(W_f=P_h(k)\setminus P_h(j)\), \(w_f=|W_f|\). For \(e=(i,j)\), define
\[
 M_e=\max_{e\to f}w_f,\qquad
 \Omega_e=\left|\bigcup_{e\to f}W_f\right|-M_e ,
\]
with both zero at sinks. Because \(U_e\subset O_j\) and \(j\notin P_h(k)\), exactly
\[
 |Z_e|=|P_h(j)|-u_e+M_e+\Omega_e .
\]
For \(D_t=\{f:w_f\ge t\}\), write \(\Gamma^-(D_t)\) for its predecessor set in \(T(D)\). Layer counting gives
\[
 \mathcal H=\sum_{t\ge1}(|D_t|-|\Gamma^-(D_t)|)=\sum_f w_f-\sum_e M_e .
\]
Combining with (1) yields the all-cutoff formula
\[
 N(qr+1-n)+\mathcal D
 =\sum_{e=(i,j)}(hr+u_e-|P_h(j)|-w_e)+\mathcal H-\sum_e(\Omega_e+\gamma_e).      \tag{5}
\]
All terms refer to the host graph. The level sets are nested, so this requires just a single sequence of counts. One may lower-bound either nonnegative correction separately.

At three in an \(r\)-outregular graph \(w_e=r-u_e\). Let \(f(O_i)\) count unordered gaps inside \(O_i\), and \(G=\sum_i f(O_i)\). Then \(2\sum u_e=N(r-1)-2G\), and the first sum on the right of (5) is \(-N-2G\). This proves the following class without any restriction on degrees inside the common neighborhoods.

### Theorem 2 · A matching or expansion criterion at three

The graph satisfies CH if
\[
 \mathcal H<2N+2G+\sum c_i^2+\sum(\Omega_e+\gamma_e).                    \tag{6}
\]
In particular one may omit both corrections for a sufficient test. If a matching between the two copies of \(E\) along transitions misses \(D\) right labels, it suffices that \(rD<2N+2G+\sum c_i^2\). Indeed every level-set deficiency is at most \(D\), and there are at most \(r\) levels. More sharply, use the sum of the \(w_f\)'s of the missed heads. This last payment works in (5) at all cutoffs. The full (6) is an equivalence by (5). The truncated tests are the useful sufficient directions.

For example a bijection of the arc set taking every arc to a transitive successor suffices. There are such systems with all common neighborhoods of arbitrarily high minimum degree. On \(\mathbb Z/(2^t-1)\), \(t\ge4\), take the binary steps \(1,2,\ldots,2^{t-1}\) restricted to powers of two. Substitute a copy of this same graph at each label. Regard the result as a Cayley graph of the product group. The connection set is closed under doubling, so \((i,i+s)\mapsto(i+s,i+2s)\) is a transition permutation. Binary digit count excludes short returns of length at most three in the factor, and substitution preserves this. For an outer cross arc the common set contains a full block at the doubled outer step, reached by all common labels in the head block. Every member of the full block has \(t\) internal exits. On an internal arc the common set includes all next outer blocks, each with the same internal guarantee. This illustrates the local scope of the matching test.

### Exact extrema and two independent losses

The table uses \(b_e=2u_e-r\) **only in this table**. Intervals are exact minimum and maximum stationary means. The three totals are the true sum, the first-union bound \(\sum b_{e0}\) and the best single-successor sum from (3). All rows here are outregular at three.

| Graph | \(\sum s\) | union | single | \(s\) means | \(b\) means | \(s-b\) means |
|---|---:|---:|---:|---|---|---|
| \(C_{13}^{1..4}\) | 0 | 0 | 0 | [0,0] | [0,2] | [−2,0] |
| \(C_4[C_4]\) | 0 | 0 | 0 | [0,0] | [0,0] | [0,0] |
| \(C_4[C_7^{1,2}]\) | 0 | 0 | 28 | [0,0] | [0,7] | [−7,0] |
| Order 76 | 0 | 0 | 1,140 | [0,0] | [0,23] | [−23,0] |
| Z31 | −1,488 | −1,209 | −899 | [−6,−6] | [−6,2] | [−8,0] |
| Turn 22 nested, order 92 | −17,960 | 76 | 1,244 | [−17/2,−11/2] | [0,46/3] | [−43/2,−13/2] |
| Turn 22 nested, order 132 | −57,976 | 108 | 2,524 | [−25/2,−19/2] | [0,22] | [−193/6,−21/2] |

The lab groups states by identical prices and available successor classes, then checks a potential on **every original transition** and a tight original cycle for each finite extremum. Negating prices handles minima. Thus the reported optima need no numerical tolerance.

**KILLED · Even the best individual choice can miss a whole order unit.** In \(C_4[C_{3d+1}^{1..d}]\) set \(m_0=3d+1,\ r=m_0+d\). Every true and union shortage is zero by the interval count. For a cross arc \(u=d\), the smallest next overlap is \(m_0\). For an internal step \(a\), \(u=m_0+d-a\), the smallest next overlap is \(d\). Hence the single sum is \(4m_0 d(d-1)/2\), or \(d(d-1)/(2r)\) per arc. This exceeds one for \(d\ge10\) and diverges. A stationary choice still satisfies its cycle inequality. On the nested 92-vertex graph the single-to-union difference is 1,168 and the union-to-true difference is 18,036. The latter is exactly the unused count and cannot be explained by optimizing the choice of successor. A general argument paying the deficits in (5) is **OPEN**.


## 3. PROVED · Relay through the first branching order

### Theorem 3

Let \(L\) have entries in \([0,1]\), diagonal at most \(1/q\), and oriented off-diagonal support of girth greater than \(q\). Assume \(Lw=\mathbf1,\ w>0\). At order at most \(q+2\), **relay repayment holds at every cutoff**. For \(q=3\), **direct repayment holds through order five**. No left law or nonsingularity is needed. The proof also applies to finite circular type lifts with their exact reach fractions.

Use \(m=\lfloor q/2\rfloor,\ l=q-m,\ W=\sum w_i\). Write \(M,T\) for the matrices of fractions reached through \(m,l-1\) steps respectively, as in [Turn 22, §2](dag_turn22_uhp_datg.md). Equivalently on circles, take the maximum sum of widths of a walk up to that depth, capped at one, with absent off-diagonal links disallowed. Diagonal reach cancels from the margin
\[
 \beta_i=W-q+((M-M^T)w)_i .
\]
The relay cut is \(\sum_{i\in X}w_i\beta_i+\sum_{i\in X,j\notin X}w_iw_jT_{ij}\). Direct repayment sends each negative bill to positive heads only, subject to the same link capacities. These are the scalings of [Turn 16, (35)–(36)](dag_turn16_uhp_datg.md) by \(q^2\). On finite lifts symmetry lets one spread a type flow uniformly over its links. Only the first-step capacities are used below.

**Reduction.** A terminal singleton has weight at least \(q\). Its mass cannot be subtracted in the incoming term at any other label, and its own diagonal cancels. Thus all margins are nonnegative. Otherwise a terminal component consumes at least \(q+1\) labels. A lone outside label has nonnegative margin since \(W\ge q\) from the terminal cycle bound and no incoming links. It only increases the old margins, by \(w_t(1-M_{ti})\). Cuts thus persist, and direct shipments can be reduced at old debtors. In a strong graph, a shortest spanning cycle is chordless and [Turn 22, Theorem 3](dag_turn22_uhp_datg.md) applies. Otherwise the support has the following split form by [Turn 21, Theorem 3](dag_turn21_trackB.md):
\[
 1\to2\to\cdots\to q,\qquad q\to a,\quad b\to1,\quad
 \text{optional }q\to b,\ a\to b,\ a\to1.
\]
Indeed on a shortest \((q+1)\)-cycle each predecessor of the extra label is one or two steps behind each successor. If either side has two choices the other is a singleton. This gives the displayed template up to rotation. Strong connectivity is required. If both \(q\to b\) and \(a\to1\) are absent, it is just the longer cycle.

### A lower bound that keeps the two bills separate

First use unnormalized weights \(A=w_a,\ B=w_b,\ X=A+B,\ x_0=X,\ x_i=w_i\ (1\le i\le q)\) in this section. Write \(\omega=q/(q+1)\). We have
\[
 x_1\ge1-B/q,\quad x_{i+1}\ge1-x_i/q\ (1\le i<q),\quad X\ge1-x_q/q .
\]
Consequently \(W\ge q\). Define \(c_j=1-[j<m]/q\) for \(0\le j\le l\), and \(C_{l+1}=0,\ C_j=c_j-C_{j+1}/q\) backwards. Thus \(0<C=C_0\le1\). We claim
\[
 \boxed{\beta_i\ge C(x_i-\omega)\ (1\le i\le q),\quad
 \beta_a\ge C(X-\omega),\quad \beta_b\ge C(B-\omega).}                 \tag{7}
\]
A regular label sees incoming mass from at most the previous \(m\) cyclic positions, counting the split as a whole. The outgoing lower bound is the sum of \(m\) rates \(1-x_{i+j}/q,\ 0\le j<m\). To justify a rate, reach any one vertex of the current cell and use all its exits to the next. If \(q\to b\) exists, count the exits of \(q\) to both split labels together and continue from \(b\). If absent, the step from \(q\) reaches only \(a\). At the next step count \(a\)'s exits to \(b,1\) together and continue through 1. These are disjoint charges. If the walk stops before that step no additional rate is needed.

For \(a\), there is no incoming mass from \(b\) at this depth. If \(a\to1\) exists, charge \(a\)'s exits to \(b,1\) together, then continue through 1. If absent, use \(a,b,1,\ldots\) in sequence. For \(m\ge2\) the subtracted sum in the \(m\) rates then uses \(A+B+x_1+\cdots+x_{m-2}\), no larger than \(X+x_1+\cdots+x_{m-1}\). For \(m=1\) only \(A\) is needed. For \(b\), charge at most \(A\) as extra incoming mass, cancelling that part of \(W\), and use the path from \(b\) to 1. Thus in each case, starting at the label in question with the indicated initial mass, the lower bound is
\[
 \sum_{j=0}^{l}c_j x_{i+j}-l
 =C(x_i-\omega)+\sum_{j=1}^{l} C_j(x_{i+j}-1+x_{i+j-1}/q).
\]
For \(b\) replace the initial \(X\) by \(B\). Every parenthesis is nonnegative, proving (7). This proof uses reachable fractions from one starting copy and allows partial links.

### All relay cuts for \(q\ge4\)

For the rest of this subsection divide **all** weights, including \(A,B,X\), by \(\omega\), and costs by \(C\omega^2\). Let
\[
 H(t)=1+(1-t)/q,\quad c=1-1/q,\quad
 f(t)=t(t-1),\qquad g(t)=f(t)+tH(t)=ct^2+t/q .
\]
Each selected regular label of weight \(t\) contributes at least \(f(t)\), selected \(b\) at least \(f(B)\), and selected \(a\) at least \(A(X-1)\ge f(A)\). For a selected tail of weight \(t\) whose selected off-diagonal successor types have total weight \(y\), the outgoing cut capacity is at least \(t(H(t)-y)_+\) by the row equation and \(C\le1\).

**Run estimates.** Along the regular path a next weight \(u\) satisfies \(u\ge H(t)\). Pair each weight \(u<1\), except a possible initial one, with its predecessor \(v\ge1+q(1-u)\). The pairs are disjoint and \(f(v)\ge q(1-u)\). Hence any run costs at least \(-1/4\) before exits, and at least zero if it starts at weight \(\ge1\). With a full exit at the end it costs at least zero, and at least \(3/4\) unless it is a small singleton. Indeed the last term becomes at least \(g(t)\), which is at least one for \(t\ge1\). For a smaller last term with predecessor, \(f(v)+g(t)\ge1\) since \(1-g(t)\le2(1-t)\). The preceding run loses at most \(1/4\).

We also need a terminal run ending at \(q\), last weight \(k\), with selected split mass \(y\). Suppose the split labels contribute, with their own exits, at least either \(G(y)=cy^2/2+y/q\) or \(y^2\). Then this run and those labels together pass. In fact the last term including its exit plus the split payment is bounded below by
\[
 g(k)-ky+G(y)\ge(c-1/(2c))k^2+k/q,\qquad
 g(k)-ky+y^2\ge(c-1/4)k^2+k/q .
\]
Both are nonnegative, and at least \(1/3\) at \(k=1\) or above. If \(k<1\) has a predecessor in the run, add \(q(1-k)\). The resulting lower bounds on \([0,1]\) are minimized at one by differentiation. Thus the preceding possible loss of \(1/4\) is covered. A small singleton needs only nonnegativity.

**Case split.** Partition the selected regular labels into runs in \(1,\ldots,q\).

1. If some run ending before \(q\) is not a small singleton, its \(3/4\) pays the possible three losses \(1/4\) from the terminal run and the two split labels. All other runs ending before \(q\) have full exits.
2. Suppose 1 is outside. A selected \(a\) contributes at least \(A(X-1)+A(H(A)-B)\ge g(A)\), and a selected \(b\) at least \(g(B)\). Thus the split payment is at least \(G(y)\). Apply the terminal run estimate, or just keep that payment if \(q\) is outside.
3. Suppose 1 is inside but the regular path is incomplete. After case 1 the initial run is a small singleton \(U=x_1<1\). Then \(B\ge1+q(1-U)\). If \(b\) is selected, \(f(B)+g(U)\ge1\) suffices. Otherwise the split payment is at least \(y^2\), since \(A(X-1)\ge A^2\) when \(B\ge1\). Apply the terminal estimate.
4. Suppose all regular labels are selected. With both split labels use \(W(W-q)\ge0\) in original units. With neither use the full exit. With only \(a\), if \(B\ge1\) use the \(y^2\) estimate. If \(B<1\) the run starts above one. The only possible loss is when \(X<1\). Append a fictitious \(X\ge H(k)\), since \(f(X)\le A(X-1)\). Pairing now pays the run. With only \(b\) and \(B\ge1\), prepend \(B\) since \(x_1\ge H(B)\). With only \(b\) and \(B<1\), the run again starts above one. If \(k\ge1\), \(g(k)-kB\ge1-B\ge B(1-B)\). If \(k<1\), use its predecessor as well to get \(f(v)+g(k)-kB\ge1-B\). The preceding terms start above one and have nonnegative total.

This proves every relay cut. The argument explicitly spends capacity only in the forward direction.

### Direct payment at three

Return to original weights, put \(U=w_1,V=w_2,T_0=w_3\), and write \(t_{ij}=L_{ij}w_j\). At three \(\beta_i=W-2-(L^Tw)_i\). Lower bounds are
\[
\begin{array}{ll}
 R_1=2U/3+V+T_0-2,&R_2=2V/3+T_0+X-2,\\
 R_3=2T_0/3+X+U-2,& R_b=2B/3+U+V-2,\\
 R_a=2A/3+B+U+V-2.&
\end{array}
\]
The first four are at least \((4z-3)/9\) with \(z=U,V,T_0,B\), respectively, by the next two row bounds. A debtor there has \(z<3/4\). For debtor 1 or 2 the next regular label weighs more than \(3/4\), with margin at least \(7(3-4z)/9\) by the preceding weight lower bound \(3(1-z)\) and the next two inequalities, as in Turn 22. Its link has rate at least \(1-z/3\). Thus send each of these bills to its successor.

If 3 owes, \(R_3\ge(4T_0-3)/9+A/3\) forces \(A<(3-4T_0)/3\). Hence \(B\ge1-T_0/3-A>T_0\), and \(t_{3b}\ge1-T_0/3-A>T_0\). For capacity, subtract \((3-4T_0)/9-A/3\), an upper bound for \(-\beta_3\), from \(1-T_0/3-A\). The difference is \(2(1-A)/3+T_0/9>0\). Also
\[
 \beta_b\ge B/3+2-3T_0>2-8T_0/3\ge-\beta_3 .
\]
Thus send 3's bill to \(b\).

The split labels can share head 1. If \(\beta_a<0\), then \(R_a\ge2A/3+7B/9-1/3\) forces \(X<1/2\). Thus \(T_0\ge3(1-X)>3/2,\ U>5/6,\ R_1\ge U/3+T_0-1>1/2\). Total split demand is at most \(X/3<1/6\) and both rates to 1 exceed \(1/2\).

If only \(b\) owes among the split labels, put \(d=3-4B>0\). Then \(U\ge1-B/3>3/4>B\), and \(t_{b1}\ge1-B/3>-\beta_b\). Keeping the missing incoming capacities from \(a\) in both margins gives
\[
 U\beta_1+B\beta_b\ge U R_1+B R_b + A(U+B-t_{a1}-t_{ab})
 \ge U R_1-Bd/9+2AB/3 .
\]
Here \(U+B\ge1+2B/3\) and \(t_{a1}+t_{ab}\le1\). If \(A\ge d/6\), use \(R_1>0\). Otherwise \(R_1\ge U/3+T_0-1\ge7d/9-3A>d/9\). Thus head 1 pays. The receiving groups are distinct, and the inequalities ensure all used heads are positive. This proves direct repayment and hence relay at three. \(\square\)

**OPEN beyond the template.** The lab searches one-sided systems of orders 6, 7 and 8. There is no general direct or relay conclusion from those tests. At larger cutoffs the [Turn 19](dag_turn19_uhp_datg.md) direct counterexamples remain in force.


## 4. PROVED · Unequal cells, and cuts with arbitrary interlocking four-cycles

Let \(q=3,\ (I+3A)p=\mathbf1,\ p>0\). For \(X\subset V\), write \(T_i=O_i\cap X,\ d_i=p(T_i),\ e_i=p(O_i\setminus X),\ g_i=p(F_i)\), and
\[
 C(X)=\sum_{i\in X}p_i(g_i-d_i).
\]
This is exactly the relay cut in the original mass units. A **global sink in \(O_i\)** means a member \(j\) with no exit inside \(O_i\). A **universal sink in \(T_i\)** receives an arc from every other member of \(T_i\).

### Theorem 4

The cut passes if every \(i\in X\) with \(g_i-d_i<p_i/6\) has a global sink in \(O_i\). In particular the cut passes in each of the following situations.

* Every nonempty \(T_i\) has a universal sink, with arbitrary exterior joins.
* Every nonempty \(O_i\) in the host has a sink. This proves all relay cuts on that host, even cuts whose internal out-neighborhoods are sinkless.
* The restriction to \(X\) is \(C_{3d+1}^{1,\ldots,d}\) with arbitrary transitive-tournament cells, with **arbitrary cell and atom masses** from the host law. This finishes [Turn 22, Theorem 5](dag_turn22_uhp_datg.md).

One may first remove isolated labels. A global outdegree-zero label has \(p_i=1\), so no other vertex can point to it. Its removal can only lower the cut on the remaining labels. The first sufficient condition is applied to the resulting nonisolated host, or directly if the original host has no isolates.

**Proof.** Call a row paid when \(g_i-d_i\ge p_i/6\). If \(T_i\) is empty, take any \(z\in O_i\). The set \(\{z\}\cup O_z\) lies in \((O_i\setminus X)\cup F_i\), by triangle exclusion. The same holds for an exterior global sink in \(O_i\). Thus
\[
 g_i-d_i\ge p_z+(1-p_z)/3-(1-p_i)/3=(p_i+2p_z)/3 .                 \tag{8}
\]
If \(j\) is a universal sink of \(T_i\) and \(z\in O_i\cap O_j\), then \(z\) is exterior and has no exit to \(T_i\). Indeed it cannot hit \(j\), and every other \(k\in T_i\) points to \(j\), forbidding \(j\to z\to k\to j\). Equation (8) applies. Therefore every unpaid row under the universal-sink hypothesis admits a global sink in \(T_i\). In an interval blowup the later members of the tail's own cell followed by the next \(d\) cells in order form a transitive tournament. The tournament-only case works as well.

It remains to prove the first assertion. Select a global sink \(j=\sigma(i)\in T_i\) at every unpaid row, omitting paid rows. This is the zero-overlap case of [Turn 21, Theorem 10](dag_turn21_trackB.md). Here is a direct proof retaining the mass correction from omitted rows. On each fiber \(S_j=\sigma^{-1}(j)\) put \(v_j=p(S_j)\) and \(D_j=\sum_{\{i,k\}\subset S_j}p_i p_k\). Set \(U_i=p(F_i\setminus O_j)\) on this fiber. Then \(O_j\subset F_i\), and
\[
 3(g_i-d_i)=p_i-p_j+3U_i+3e_i .
\]
The required within-fiber inequality is \(3\sum_{S_j}p_iU_i\ge D_j\). Write \(m_i=p(O_i\cap S_j),\ f_i=p(F_i\cap S_j),\ a_i=p_i+3m_i,\ f=\sum_{S_j}p_i f_i/2\). Since \(O_j\) misses the fiber, \(U_i\ge f_i\). On \(i\to k\) in the fiber,
\[
 3(U_i-f_i)\ge a_i-a_k .
\]
Indeed the exits of \(k\) outside the fiber missed by \(i\) are gaps of \(i\) outside \(O_j\), as \(k\) also selected \(j\). Subtract the two row equations. Multiply by \(p_i p_k\), sum, and use \(m_i\le v_j\). This gives
\[
 v_j(3\sum_{S_j}p_iU_i-D_j)
 \ \ge\ 6v_j f-v_j D_j+\sum_{i\to k\ {\rm in}\ S_j}p_i p_k(a_i-a_k)\ge0 .
\]
For the last inequality, repeated labels contribute \(p_i p_k^2\) on an arc and \(5p_i p_k(p_i+p_k)\) on a gap. For three distinct labels the coefficients on a transitive triple, path with gap ends, out-fork, in-fork, single arc, independent triple are \(0,0,9,3,9,15\) respectively, by the expansion of [Turn 15, (22)](dag_turn15_trackB.md). The directed triangle is excluded.

Finally the unpaid signed differences sum to
\(\|p_X-v\|^2/2-\sum_j D_j-\sum_{\rm paid}p_i^2/2\) after weighting by \(p_i\). Each paid row covers its own missing square. Consequently \(3C(X)\ge\|p_X-v\|^2/2\ge0\). No four-cycle marking is required. \(\square\)

**Isolates and the first assertion.** If the cut includes an isolate together with another vertex, the isolate adds at least its unit mass to every other gap row, so the cut passes directly. With isolates outside the cut all rows are paid. This also settles the singleton case and avoids requiring any choice from an empty global neighborhood.

### PROVED · What an unpaid crossing must contain

Take any sink \(j\) of \(T_i\), now possibly nonuniversal. Set
\[
 Z=O_i\cap O_j,\qquad K_i=T_i\cap F_j\cap O(Z).
\]
If \(Z\ne\varnothing\), all its members are exterior, and all their exits lie in \((O_i\setminus X)\cup F_i\cup K_i\). A return to a predecessor of \(j\) inside \(T_i\) is impossible. Keeping the whole set \(Z\) in the count gives
\[
 \begin{aligned}
 g_i-d_i&\ge p_i/3+p(Z)-p(K_i)
       -\min_{z\in Z}\big[p_z/3+p(O_z\cap Z)\big]\\
 &\ge p_i/3+p(Z)/2-p(K_i).                                         \tag{9}
 \end{aligned}
\]
The second line uses orientation by averaging with \(p_z/p(Z)\). Proper weighted CH on \(Z\) improves \(1/2\) to \(2/3\). This works even when \(T_i\) has crossing diamonds.

Thus in any negative local-sink cut, some unpaid row has **for every sink choice** a nonempty \(Z\) and \(p(K_i)>p_i/6+p(Z)/2\). In particular a single exit to a vertex of \(T_i\) adjacent to the chosen head cannot create this obstruction. For a violating arc \(t\to i\) of the same fiber in Turn 21 (27), \(\omega_i=p(Z)>e_t+p_i/3\), hence \(p(K_i)>p_i/3+e_t/2\).

There is a further ordered-gap constraint. Extend selectors by self-choices at internal sinks. Call \((k,j)\) reserved if \(j\in(F_k\cap X)\setminus O_{\sigma(k)}\). For any \(k\in T_i\cap F_j,\ j=\sigma(i)\) and any \(h\) with \(\sigma(h)=i\), at least one of
\[
 (k,j),\qquad(k,h),\qquad(i,\sigma(k))
\]
is reserved. The pair \(k,h\) is a gap by triangle exclusion and the sink choice at \(h\). If the first two slots are absent then \(y=\sigma(k)\) hits both \(j,h\). The paths \(y\to h\to i\) and \(i\to k\to y\) force \(y,i\) to be gaps. Since \(j\) cannot hit \(y\), the last slot is reserved.

**OPEN.** These slots need not be distinct across different \(k\). The randomized bound of Turn 22 (11) retains a possibly negative same-fiber term, and the centered criterion there still requires its covariance payment. I do not add those payments a second time. Equations (8)–(9) and the fiber calculation resolve the stated classes, not every local-sink cut.


## 5. PROVED / OPEN · Weighted deletion at a pure CH witness

Use \(B=I+qA,\ K=B-J,\ h=q-2\) and the threshold functional
\[
 V_D(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx .
\]
Call a deletion failing if its induced graph has some nonnegative input giving value strictly below the squared threshold. A strict CH witness does not automatically carry an all-weight theorem for its proper subgraphs.

### Exact tests depending on \(p\)

Suppose \(Bp=\mathbf1,\ p>0,\ P=\sum p_i,\ e=1-P>0\). Set \(o=Ap,\ \iota=A^Tp,\ d_v=d_v^-,\ D_0=e(1+qP/h)\). Then \(V_D(p;1)=1-D_0\). The deletion slack at the unmodified remaining weights is
\[
 \boxed{\Delta_v(p)=(q^2d_v-1)p_v^2-D_0+
           (2q/h)p_v[(q-1)(\iota_v-o_v)+e].}                         \tag{10}
\]
Indeed the surviving residuals are \(p_i+qA_{iv}p_v\), and the deleted gap contribution is \(2(q/h)p_v g_v\) with \(g_v=(q-1)o_v-\iota_v-e\). In particular the often-used \(C_8^{1..3}\) check gives \(-30/100\) on every deletion. That graph has forbidden returns.

Let \(R_v=(qd_v-1)p_v-e\). At threshold \(1+t\) the ordinary squared upper bound on slack is \(\Delta_v+2tR_v+(n-2)t^2\). The choice \(t=-R_v/(n-2)\) is allowed since each surviving residual is at most one. Thus
\[
 \min_v\{\Delta_v-R_v^2/(n-2)\}<0                                   \tag{11}
\]
suffices. Subtracting the squared negative parts at the chosen threshold improves it. For exact optimization at fixed remaining weights, sort the breakpoints \(q(Ap_{-v})_i\) on the remaining rows, with deleted coordinates zero-extended. On a segment with \(k\) positive residuals, test both endpoints and, for \(k>1\), the value \(\sum_{\rm active} q(Ap_{-v})_i/(k-1)\) if on that segment. On the final unbounded segment the quadratic increases eventually. This is necessary and sufficient for a failing deletion **on these rays**.

The imbalance terms cancel with unit coefficients. As \(\sum R_v=(n-2)P\), a sufficient aggregate test is
\[
 q^2\sum d_v p_v^2-\|p\|^2+(2q/h)eP-nD_0
       <\sum R_v^2/(n-2),                                           \tag{12}
\]
whose right side can be lowered to \((n-2)P^2/n\). Weighting by \(p\) or \(\lambda\) leaves a covariance of the imbalance with the multiplier. Explicitly for any \(t_v\ge0\) the additional term besides the diagonal and constant terms is
\[
 (2q/h)\left[e\,t^Tp+(q-1)\sum_{i\to j}p_i p_j(t_j-t_i)\right].
\]
This gives exact tests on the same law. They do not imply that one of their values must be negative.

### Theorem 5 · A boundary column at a pure minimum

Now assume \(H=K^{-1}\ge0\) as at a minimum weighted CH failure and assume no failing threshold deletion. Then **every off-diagonal entry of \(H\) is strictly positive**. If \(H_{jj}=0\), deleting \(j\) leaves a positive balanced tight equalizer, and the \(j\)-th column and transposed row are proportional.

**Proof.** Validity on all vertex deletions in this proof suffices for the boundary test: any nonnegative vector with a zero coordinate has full threshold value at least the squared threshold, by deleting that zero. For \(w=H e_j,\ \sigma=\sum w_i\) one has \(Bw=\sigma\mathbf1+e_j\). At threshold \(\sigma\) the full excess is
\[
 1-\frac{2(q-1)}h w_j-(1-w_j)_+^2\le0 ,
\]
strict if \(w_j>0\). This follows by expanding the ordinary residual \(w-e_j\), then clipping. A column with a zero must therefore have \(w_j=0\). On \(Y=V\setminus\{j\}\), \(K_Y w_Y=0\), and the threshold value is exactly \(\sigma^2\). The derivative on that graph with threshold fixed is \(-2(q-1)K_Y^Tw_Y/h\), using \(Kw=e_j\). Consequently \(K^Tw\le t e_j\), with equality on the positive support outside \(j\) and \(t=(K^Tw)_j\). Multiplication by \(H^T\) gives \(w\le tH^T e_j\), so \(t>0\).

In the full graph the derivative in coordinate \(j\) is \(-2[(q-1)t+1]/h<0\) since the clipped residual is \(w\). If a second coordinate were zero, slightly increasing \(w_j\) would leave it zero and give a failing deletion. Thus \(w_Y>0\), \(K^Tw=t e_j\), \(w=tH^Te_j\), and \(w_Y/\sigma\) solves both tight equalizer equations on the deletion. \(\square\)

For a strictly positive column put \(m=\min_i w_i/p_i,\ z=w-mp,\ a=\sum z,\ b=\sigma-m\). Then \(Bz=b\mathbf1+e_j\) implies \(b\ge0\), \(a-b=me\), and \(z\) is on the boundary. The identical expansion requires
\[
 me(qa+hb)/h\ge 2(q-1)z_j/h-1+(1-z_j)_+^2 .                          \tag{13}
\]
There is a second cone test. For \(t\ge0\) nonzero, let \(b=\max_i(B^{-1}t)_i/p_i,\ z=bp-B^{-1}t,\ a=\sum z\). Then \(Bz=b\mathbf1-t\), hence \(b>0\), and the residual is \(z+t\). If \(D\) is the zero set and all proper thresholds hold, deleting \(D\) gives
\[
 \|t_{-D}\|^2+\frac{2(q-1)}h z^Tt
 \ \ge\ (be+\lambda^Tt)(qa+hb)/h,\qquad B^T\lambda=\mathbf1.
\]
Here \(b-a=be+\lambda^Tt\). For only vertex-deletion validity, subtract just one deleted square. The stricter hypothesis for simultaneous deletion matters because the threshold assertion is not hereditary by itself.

**OPEN.** These are necessary restrictions under a no-deletion assumption. I have not excluded the interior inverse case or all balanced tight deletions. The unconditional weighted counterpart of [Turn 22, Theorem 6](dag_turn22_uhp_datg.md) at three remains unresolved.

## 6. PROVED · Deleting a set at a first threshold failure

Use a least-order failure and normalize to threshold 1. Coordinate truncation at \(1/q\) gives existence of an ordinary minimizer \(x\). All coordinates are positive since deleting a zero can only lower cost. A terminal component alone cannot have greater cost, so the graph is strong. For the symmetric alternative use the maximizing Rayleigh quotient of [Turn 20, Theorem 4](dag_turn20_trackA.md), over all graphs of the least order and both orientations. The two optimizers can differ. Use the following joint notation:
\[
 y=(\mathbf1-qAx)_+,\quad s=(qAx-\mathbf1)_+,\quad Y=\sum y=1-\delta,\quad
 (F+\theta I)x=hA^Ty .
\]
For ordinary stationarity \(\theta=0,\ \delta=1-V_D(x;1)>0\). For the Rayleigh extremizer \(\theta=\delta>0\). In either case \(V_D(x;1)=1-\delta-(q/h)\theta\|x\|^2\).

For a nonempty proper deletion \(D\), let \(z=x\mathbf1_D,\ w=x-z,\ U=V\setminus D,\ a=qAz,\ \tau=(a-s)_+\). On \(U\) the residual is \(y+\tau\). Direct expansion gives the necessary inequalities
\[
\begin{aligned}
 \Delta_D&=V_U(w_U;1)-1\\
 &=\|\tau_U\|^2-\sum_{i\in D}(y_i^2+2y_i a_i)+(q/h)z^TFz
     -\delta-(q/h)\theta(\|x\|^2-2\|z\|^2)\ \ge0,\\
 L_D&=(Fz)_U/h+A[U,U]^T\tau_U-A[D,U]^Ty_D+\theta x_U/h,\\
 ((L_D^Tv)_+)^2&\le\Delta_D(\|A[U,U]v\|^2+v^TF[U,U]v/(qh)),\qquad v\ge0,\\
 \left(\sum_U(y+\tau)-1\right)^2&\le(|U|-1)\Delta_D\qquad(|U|>1).       \tag{14}
\end{aligned}
\]
Use \(y_i\tau_i=y_i a_i\) and stationarity in the gap cross term. The derivative on the remaining graph is \(-2qL_D\). The squared positive part lies below its tangent plus squared increment, so minimizing the resulting upper quadratic gives the directional tests, including the scalar threshold shift. This recovers [Turn 14, (2)](dag_turn14_trackA.md) and Turn 22 (16)–(17) at \(\theta=0\).

### Four types of deletion

Write \(T_{iv}=(qx_v A_{iv}-s_i)_+\). For a singleton the first inequality requires
\[
 \sum_i T_{iv}^2\ge y_v^2+\delta+(q/h)\theta(\|x\|^2-2x_v^2).
\]
For a pair \(u,v\), let
\[
 J_{uv}=\sum_i\big[(qx_u A_{iu}+qx_v A_{iv}-s_i)_+^2
                         -T_{iu}^2-T_{iv}^2\big]\ge0.
\]
Only common predecessors contribute, and \(J_{uv}\le2q^2x_u x_v |I_u\cap I_v|\) by the mixed finite difference of the clipped square. Put \(D_*=\delta+(q/h)\theta\|x\|^2\). Exactly
\[
 \Delta_{uv}=\Delta_u+\Delta_v+D_*+J_{uv}+
 \begin{cases}
 -T_{uv}^2-2qy_u x_v,&u\to v,\\
 -T_{vu}^2-2qy_v x_u,&v\to u,\\
 2q x_u x_v/h,&u,v\text{ a gap}.
 \end{cases}                                                        \tag{15}
\]
An arc with few common predecessors is costly. A gap-pair test of the scalar sign alone is already implied by the singleton tests. Its directional tests can still be used.

Deleting \(O_v\) leaves \(v\) a sink, so its own residual already contributes one. This entire threshold test is automatic at every weight and threshold. Deleting \(I_v\) leaves \(v\) a source. On this deletion the cost is nondecreasing in \(x_v\), since no remaining row points there and the gap coefficient is nonnegative. The strongest fixed-other-weight test sets \(x_v=0\). Thus it is exactly the test on \(V\setminus(I_v\cup\{v\})\) with the extra square \((1-qx(O_v))_+^2\) retained. At a first failure the smaller induced threshold is already valid. This explains why neither neighborhood deletion by itself creates a contradiction.

### A summed obstruction including inactive rows

Define the lost squared increment
\[
 \mathcal L=\sum_{i\to j}\big[q^2x_j^2-(qx_j-s_i)_+^2\big].
\]
Each summand dominates \(\min(qx_j,s_i)^2\). At an inactive row the sum of these minima before squaring is at least \(s_i\), since \(q(Ax)_i=1+s_i\). Consequently \(\mathcal L\ge\sum_i s_i^2/d_i^+\). Summing (14) over singleton deletions, keeping their threshold adjustments, forces
\[
 q^2\sum_v d_v^-x_v^2\ \ge\
 \|y\|^2+n\delta+(q/h)(n-2)\theta\|x\|^2+\mathcal L+
 \frac1{n-2}\sum_v\left(\sum_i T_{iv}-y_v-\delta\right)^2 .             \tag{16}
\]
At the Rayleigh extremizer put \(c=1-\delta\). Turn 20's exact reversal gives \(\|s\|^2\ge\|(y-qcx)_+\|^2\). Hence one may replace \(\mathcal L\) by the latter square divided by \(\max d_i^+\). This is simultaneous with the strict SCC conclusions in §8 at the **same** shifted extremizer. Using unshifted stationarity at that point would lose the diagonal correction in (14)–(16).


## 7. PROVED · A signed boundary test including inactive rows

Keep the ordinary stationary optimizer \(x>0\) of §6. The argument works also if there is a threshold failure and **only** vertex deletions are known to pass, taking a single vanishing label below. This includes the no-deletion alternative at a pure CH witness. Use a signed direction \(z\), \(b\ge0\), and
\[
 \rho=\max_i(-z_i/x_i)_+,\quad t=b\mathbf1-qAz,\quad
 L=(q/h)F+q^2 A^TA,\quad v=A^T\mathbf1 .
\]
If \(\rho x+z\) has zeros, let \(D\) be any nonempty proper subset of its zero coordinates, allowing the entire zero set if proper. Abbreviate \(U_+=\{i:y_i>0\}\) and \(R_i=(\rho y_i+t_i)^2\) there, \(R_i=(t_i)_+^2\) elsewhere. Then
\[
 \boxed{ \sum_{U_+}t_i^2+\sum_{i\notin U_+}(t_i)_+^2+(q/h)z^TFz-b^2
          \ \ge\ \delta(\rho^2+2\rho b)+\sum_D R_i .}                \tag{17}
\]
Indeed test the deletion at \(\rho x+z,\rho+b\). On an active row the upper square is the ordinary square. On an inactive row the residual is \((t_i-\rho s_i)_+\le(t_i)_+\). The terms linear in \(z\) at scale \(\rho\) cancel by \(Fx=hA^Ty\), and \(\sum y=V_D(x;1)=1-\delta\). Removing the deleted upper squares gives (17). It is unnecessary to predict which coordinate first hits zero.

### A graph-only obstruction and simultaneous subsets

The full ordinary homogeneous matrix
\[
 \mathcal G=\begin{pmatrix}L&-qv\\-qv^T&n-1\end{pmatrix}
\]
must have every proper principal submatrix positive semidefinite. Indeed a vector with one zero coordinate in the weight part qualifies for (17) after choosing the sign to make \(b\ge0\). If \(\rho>0\) the zero actually deleted may differ. Also \(L\succ0\), since at \(b=0\) a nonzero signed direction can be given a sign with a negative entry, giving a strict lower bound. Define
\[
 M=L^{-1},\qquad a=qMv,\qquad S=n-1-q^2 v^TMv .
\]
For every nonempty subset \(J\) and scalar \(b\ge0\),
\[
 (x_J+b a_J)^T(M[J,J])^{-1}(x_J+b a_J)+S b^2
 \ \ge\ \delta(1+2b).                                                \tag{18}
\]
In fact fixing \(z_J=-x_J\) forces \(\rho\ge1\). Replace inactive terms by full squares and minimize over all remaining signed coordinates by completing the square about \(ba\). In particular \(a_i^2+S M_{ii}\ge0\) for every \(i\).

If \(S<0\), necessarily \(a>0\). Otherwise test \(z=a,b=1\) in (17), where the full ordinary value is \(S\). In this case \(\mathcal G^{-1}\le0\) entrywise, since its blocks are \(M+aa^T/S,\ a/S,\ 1/S\), and Cauchy on \(M\) applies. The off-diagonal inequalities are strict. For \(a>0\) a further attained test uses an index minimizing \(a_i^2/M_{ii}\). Put \(z=a-a_i M[:,i]/M_{ii}\). Strict Cauchy makes \(z_{-i}>0\), so the actual clipped deletion gives
\[
 S+a_i^2/M_{ii}\ge(1-qAz)_i^2+\sum_{j\ne i}(1-qAz)_{j,-}^2 .
\]
The deletion removes the **whole** ordinary square at \(i\). These are refinements of [Turn 14, (4)](dag_turn14_trackA.md) and [Turn 17, (12)](dag_turn17_trackA.md). They apply without an all-active assumption.

**BARRIER.** Positive definite \(L\) and a nonnegative signed minimum \(S\) do not certify the clipped assertion. Deleting the negative residual squares may lower it. In the opposite direction, a negative signed minimum with a nonpositive minimizing coordinate excludes first failure even when the actual optimizer has inactive rows. Best14 has six such coordinates and nine negative singleton leading coefficients in (18).

## 8. PROVED / BARRIER · Induced SNC on the sign partition

At either stationary point of §6 define
\[
 z=x+h y,\quad d=h y-x,\quad w=h(qx-y),\quad f=w-z=(hq-1)x-2h y .
\]
The two exact vectors are
\[
 A^T d=(F-A^T)x+\theta x,\qquad
 Af=(F-A)z+h(\delta\mathbf1+s)+\theta x .                             \tag{19}
\]
The second uses \(Fz=hA(qx-y)-h(\delta\mathbf1+s)-\theta x\). At three \(d=y-x,\ f=-2d\). The full prices of Turn 22 (13) are precisely the full-set averages at \(\theta=0\), with the extra positive \(\theta\) charges in the shifted problem.

For each nonempty \(B\), use internal two-step reach, not the restriction of host distances. Let \(U_B^\pm\) be the gap matrices missed by forward or reverse internal two-step paths, with **rows** at the tested vertex. Denote by \(\xi,\eta\) any reverse and forward SNC probabilities on \(B\). Thus
\[
 (F_B-A_B^T-U_B^-)^T\xi\ge0,\qquad (F_B-A_B-U_B^+)^T\eta\ge0 .
\]
For a vector \(t\) write \(t(S)=\sum_{i\in S}t_i\). Equation (19) yields the following two bounds, in the \(\xi\)- and \(\eta\)-averages respectively, hence each at some label of \(B\):
\[
\begin{aligned}
 h\,y(I_i\setminus B)&\ \ge\
 x(F_i\setminus B)-d(I_i\cap B)+(U_B^-x_B)_i+\theta x_i,\\
 w(O_i\setminus B)&\ \ge\
 z(F_i\setminus B)-f(O_i\cap B)+(U_B^+z_B)_i+h(\delta+s_i)+\theta x_i .
                                                                        \tag{20}
\end{aligned}
\]
The two selected labels need not coincide. No surplus from missed two-paths was discarded in these displays.

### Consequences at three

* On **every** nonempty \(B\subseteq\{y\ge x\}\) the internal forward charge is \(2d(O_i\cap B)\ge0\). An exit to \(\{3x>y\}\setminus B\) is compulsory. In particular the positive sign set cannot trap all its positive-paying successors.
* On **every** nonempty \(B\subseteq\{y\le x\}\) the reverse internal charge is nonnegative. In the shifted case there must be an entering arc from \(\{y>0\}\setminus B\). In the ordinary case the same is true if all inequalities \(y<x\) there are strict and every vertex has an internal predecessor, or if any retained positive charge has positive reverse price.
* On \(B=\{y>0\}\), or any source strong component of that set, the first exterior incoming term is zero. Thus in reverse price average
\[
 d(I_i\cap B)\ge x(F_i\setminus B)+(U_B^-x_B)_i+\theta x_i .
\]
On \(B=\{s>0\}\), the first bound requires incoming active mass paying \(x(I_i\cap B)\) and the displayed exterior and missed-gap charges. The second charges the actual excess \(s_i\), with \(f=2x\) internally on that set. A row with \(y=s=0\) is allowed and must not be counted as strictly inactive.

### Cyclic support constraints at every cutoff

Every vertex receives an arc from the active set, since \(Fx+\theta x=h A^Ty\) and a vertex of a nontrivial strong three-free graph has a gap. Otherwise its outgoing side cannot reach its incoming side. Every vertex sends an arc to \(\{qx>y\}\) by the second identity for \(Fz\). Thus each source strong component of the active set and each sink strong component of \(\{qx>y\}\) is cyclic, with at least \(q+1\) labels. At a shifted extremizer each of the former contains a vertex with \(hy>x\). Each of the latter, shifted or ordinary, contains a vertex with \(2h y<(hq-1)x\), by applying (20) inside the component.

For \(q\ge4\) even the unshifted source assertion is strict. If \(hy\le x\) throughout such a component \(B\), the reverse average forces equality throughout its budget. Because \(x_B>0\), one gets \(F_B\xi=A_B\xi\) and \((U_B^-)^T\xi=0\). Any gap inside \(\operatorname{supp}\xi\) would be reached in both directions by two steps, impossible at this girth. Thus the support is a clique. Pairing the equality with \(\xi\) forces a singleton, impossible in a nontrivial strong component since the column of \(A_B\) would have to agree with its disjoint gap column.

At three in the same equality case \(x=y\) throughout \(B\). Indeed the zero set of \(A_B\xi\) is forward closed when \(F_B\xi=A_B\xi\). Every distinct support vertex hits each zero, so an exit of a zero cannot hit the support by triangle or digon exclusion. Strong connectivity gives \(A_B\xi>0\), and \(\sum_{i\in B}d_i(A_B\xi)_i=0\) forces the assertion. Each vertex with positive reverse price has no exterior gap in that case.

### Exact limit of linear averaging

The induced bounds are useful for support restrictions. They cannot separate the stationary equations simply by repeating them on more subsets. For arbitrary nonnegative \(x\) at threshold one define \(R=(F+\theta I)x-hA^Ty,\ \delta=1-\sum y\), with the actual clipped \(y,s\). The left side minus right side of (20) as a vector on \(B\) is exactly
\[
 -R_B+(F_B-A_B^T-U_B^-)x_B,\qquad
 -R_B+(F_B-A_B-U_B^+)z_B ,
\]
respectively. Price averaging leaves \(-R\) in the prescribed marginal plus a nonnegative remainder. For any fixed nonnegative marginal, singleton prices attain zero remainder. This proves equality of the strongest such linear bound with the singleton residual, even inside a fixed sign partition. It neither removes complementarity nor constructs a stationary failure. A further contradiction would need additional structural use of the signs, the deleted quadratic, or the return constraints.


## 9. Exact lab and control results

Run from this directory with the specified offline environment.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn24_uhp_datg_lab.py
```

The script uses prior local graph constructors and exact solvers. Floating proposals in the direct search and price LP are never accepted as certificates. Fraction arithmetic, integer matrices, fraction-free elimination, and flows with integer capacities after clearing denominators do the checks. The price LP uses one solver thread. No external service or file output is used.

### Threshold controls

The graph inputs are the named [Turn 17](dag_turn17_trackA_lab.py) fixtures, Z31 from the local controls, and Turn 17's tight order 76 and saturated order 102. The lab tests the ordinary head matrix \(L\) by exact leading pivots. For the positive definite cases it computes the inverse by an integer denominator and checks its product with the original matrix. The sign of \(S\), number of nonpositive signed minimizer coordinates, and number of negative leading coefficients \(a_i^2+SM_{ii}\) follow directly.

| Graph | Signed quadratic test | \(b\) | full slack | singleton | arc | gap | \(O_v\) | \(I_v\) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| Mirror14 | \(S>0,\ 0,\ 0\) | 4 | 177 | 142 | 106 | 118 | 27 | 26 |
| Best14 | \(S<0,\ 6,\ 9\) | 10 | 114 | 85 | 57 | 64 | 126 | 87 |
| Relax14 | \(S>0,\ 7,\ 0\) | 4 | 95 | 77 | 54 | 65 | 19 | 12 |
| Z31 | fails positive definiteness | 25 | 708 | 743 | 781 | 784 | 1822 | 1858 |
| Order 76 | \(S=0,\ 0,\ 0\) | 76 | 0 | 224 | 541 | 454 | 55253 | 61409 |
| Order 102 | fails positive definiteness | 97 | 1003 | 751 | 571 | 505 | 101426 | 52855 |

The numerical columns are at \(q=3,\ x=\mathbf1,\ b=1+3\min d^+\), with minima over **all** sets of the indicated type. They are slacks over \(b^2\) at these inputs. These positive trials generally are not stationary. The lab uses \(R=Fx-hA^Ty\), actual full slack, and the extra term \(-2(q/h)z^TR\) in the deletion change, with \(-R_U/h\) in the gradient in place of the shifted term. It compares against direct evaluation and checks each coordinate direction, the all-ones direction, the threshold adjustment, and the two-label increment. The order-76 input is an actual equality case. Separately (10) and its optimized upper bound are checked on every positive right law among these inputs. The signed test itself rules out Best14, Z31 and order 102 as first threshold failures, including the inactive possibility. Positive tested slacks do not prove validity for all weights.

On two nonconstant trials per graph the lab takes the nonempty sign, active, inactive and full sets and both orientations. It verifies 156 induced price tests, including 125 prices with more than one nonzero entry. The residual \(R\) is kept in these tests. Other checks include the signed perturbation expansion on tight intervals and the ordinary homogeneous reversal modulo the regular shifted stationarity equation.

### Transport and arcs

* Four strong split patterns, exact row fillings and delayed detours at several scales, together with finite roundings, give 540 tests for \(q=3,\ldots,12\). There are 88 tests with debt. All relay cuts pass. The 57 direct failures all have \(q\ge4\). The script verifies the explicit direct routing at three and the lower bounds in (7). At cutoffs four through seven it checks all 51,408 nonempty proper cuts of the corresponding trials even with the weaker costs and first-link bounds used in the proof.
* A separate adversarial search at three uses seed 240304, 24 starts per order, saturations of cycles, alternating orientation, and 90 rounds of 15 density or simultaneous mass proposals per feasible start. No positive reverse-law condition is imposed. The objective attacks groups of debtors as well as singletons. The final exact tests apply to the returned decimal densities and to finite roundings with \(10^{18}+1\) copies per label. There are 46, 48 and 46 feasible tests at orders six, seven and eight respectively. Two candidate law checks were excluded for lack of positive right mass. Among the 140 retained cases, 124 have a nonpositive minimum of the unique reverse law and 90 have debt. Neither direct nor relay fails. These counts include possible repetitions.
* The local checks include the full triple polynomial, unequal transitive cells taken from interval substitutions, and every nonempty subset of three smaller controls. The global-sink fiber criterion certifies 1,417 tested cuts. The lab verifies (9) for tested nonempty exterior overlaps. This is a sufficient condition.
* Arc checks include the cycle certificates in §2, nonregular controls, the later-loss construction through cutoff nine, and the corrected inner-block count. The original transition graph, rather than only its quotient, is used to check attainment and the upper potential.

### What remains open

The results leave three genuine gaps. In the general arc count there is no universal bound paying the right side of (5) from incidence and unused mass. The branching proof does not control arbitrary intersecting branches, and the crossing sets \(K_i\) in (9) can require an additional payment. Finally, the weighted deletion restrictions and the simultaneous shifted sign tests have not eliminated the entire first-failure system. None of these finite searches establishes unrestricted CH.


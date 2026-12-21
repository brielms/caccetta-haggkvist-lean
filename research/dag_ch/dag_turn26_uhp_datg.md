# Turn 26 · Spectral tests, exit matching and weighted deletion

**OPEN — CH.** I do not obtain whole-plane closure for three or for general \(q\). No admissible counterexample to CH, the threshold assertion or repayment at three is reported. All structural results below allow unbounded minimum outdegree. The order-six certificate concerns the size of a continuous quotient.

**PROVED.** The signed quadratic gives a strict \(1/q\) singular-value floor. Its row Schur complement gives a second exact test that includes clipping. At a pure weighted witness there is a stronger two-sided inequality involving the largest and smallest mass ratios. A zero inverse diagonal cannot give a deletion built by arbitrary substitution of tight cyclic intervals. At three there are new exit-matching and local-sink cut criteria and an exact proof of direct repayment through six types.

**KILLED.** Even on strong outregular primes with every out-neighborhood sinkless, retaining the entire union correction and dropping just the unused count can fail. There are also expanding Cayley graphs with sinkless out-neighborhoods that pass the original pure-graph filter.

All finite results use the [offline lab](dag_turn26_uhp_datg_lab.py). The only conditional argument using SNC26 is identified in §6. The other proofs use no SNC premise.

## 1. PROVED · The spectral test on both spaces

Use a loopless oriented graph with tail rows \(A\), directed girth \(>q\ge3\), \(h=q-2,\ m=qh,\ F=J-I-A-A^T\), and \(O_i,I_i,F_i\) for outgoing, incoming and gap sets. Write \(n=|V|,\ N=|E|,\ r=\min d_i^+\). The order claim is \(n\ge qr+1\). Put
\[
 B=I+qA,\quad K=B-J,\quad
 V(x;b)=\|(b\mathbf1-qAx)_+\|^2+(q/h)x^TFx,\qquad x,b\ge0.
\]
An ordinary failure at \(x=\mathbf1,b=n\) has zero residual and \(V\le n^2-qn/h\). Call a graph **deletion-minimal for \(V\)** if it has a strict failure and each single vertex deletion passes at all inputs. This is weaker than least order. In particular it does not assert validity on every induced subgraph. We use \(n>1\), automatic here.

### The signed test and its range

At a global minimum at threshold one, \(x>0\) by deletion. Existence follows by capping each coordinate at \(1/q\), which can only lower the cost. Write \(y=(\mathbf1-qAx)_+\), \(s=(qAx-\mathbf1)_+\). The first derivative and its pairing with \(x\) give \(Fx=hA^Ty,\ V(x;1)=\mathbf1^Ty=1-\delta<1\). Put
\[
 L=(q/h)F+q^2 A^TA,\quad v=A^T\mathbf1,\qquad
 G_*=\begin{pmatrix}L&-qv\\-qv^T&n-1\end{pmatrix}.
\]
For signed \(z\), \(b\ge0\), set \(\rho=\max_i(-z_i/x_i)_+\), \(t=b\mathbf1-qAz\). Whenever \(w=\rho x+z\) has a zero \(i\), define \(D_k=t_k^2\) for \(y_k>0\), \(D_k=(t_k)_+^2\) otherwise. Then
\[
 (q/h)z^TFz+\sum D_k-b^2\ \ge\
 \delta(\rho^2+2\rho b)+
 \begin{cases}(\rho y_i+t_i)^2&y_i>0,\\ (t_i)_+^2&y_i=0.\end{cases}       \tag{1}
\]
Test \(w\) on the deletion at threshold \(\rho+b\), upper bounding a positive-row square by the ordinary square, and a remaining square by \((t_k)_+^2\). Stationarity cancels the mixed \(z\)-term. The all-zero \(w\) also works. This rederives [Turn 24, (17)](dag_turn24_uhp_datg.md) with just one deleted row.

At \(b=0\) choose the sign of a nonzero \(z\) so \(\rho>0\). Thus \(L\succ0\). Every proper principal submatrix of \(G_*\) is PSD, since a missing weight coordinate guarantees a zero in \(w\) after choosing the sign with \(b\ge0\). With
\[
 M=L^{-1},\quad a=qMv,\qquad S=n-1-q^2v^TMv,
\]
the remaining principal tests are exactly \(S+a_i^2/M_{ii}\ge0\) for every \(i\), by minimizing with \(z_i=0,b=1\). If \(S<0\), then \(a>0\) by (1) at \(z=a,b=1\) if any entry were nonpositive. The inverse blocks \(M+aa^T/S,a/S,1/S\) are then entrywise nonpositive by Cauchy, strictly so off the diagonal. Conversely **\(S<0,\ a>0\) already exhibits a failure** at \(a,1\) by clipping. When \(S\ge0\) the ordinary square alone leaves clipping undecided.

### Exact floor and restrictions

On the full space, for \(C=mA-I\),
\[
 \boxed{h^2 L=C^TC-(q-1)^2I+mJ.}                                  \tag{2}
\]
Indeed \(m+1=(q-1)^2\). Thus the full test is a strict singular-value bound for the matrix obtained by appending the row \(\sqrt m\,\mathbf1^T\) to \(C\). At most one singular value of \(C\) itself can be at most \(q-1\). The rank-one term cannot simply be erased. For the full threshold border, the augmented matrix of [Turn 20, (18)](dag_turn20_trackA.md) is
\[
 T_A=\begin{pmatrix}-C&\sqrt m\,\mathbf1\\\sqrt m\,\mathbf1^T&-1\end{pmatrix},
 \quad \|T_A(\sqrt{q/h}\,z,b)\|^2-(q-1)^2\|(\sqrt{q/h}\,z,b)\|^2
 =m(z,b)^TG_*(z,b).
\]
So every proper column restriction has singular floor \(q-1\), with strictness on deleting the last column. The full matrix has one singular value below \(q-1\) exactly when \(S<0\) under \(L\succ0\).

For \(0\ne z\perp\mathbf1\),
\[
 \|Cz\|>(q-1)\|z\|,\qquad
 \|Az\|>\frac{\sqrt{qh+1}-1}{qh}\|z\|=\frac1q\|z\| .                \tag{3}
\]
The second inequality uses the triangle inequality and compactness gives strictness for the restricted minimum singular value. Thus \(\operatorname{rank} A\ge n-1\). Even a single zero-sum column dependence, including equal incoming neighborhoods, excludes deletion-minimality. A null direction elsewhere must satisfy \((\sum z)^2>\|z\|^2\) by (2). Real and imaginary parts extend (3) to complex zero-sum vectors. Every eigenvector in that space has \(|m\lambda-1|>q-1\). For a nonregular graph this does not assert invariance of the space. For a normal regular graph the disk test is equivalent to the centered test by unitary diagonalization. For a general graph the singular test can be stronger.

For a proper nonempty set \(S_0\) of size \(k\), take \(z=n\mathbf1_{S_0}-k\mathbf1\). Necessarily
\[
 \sum_i(mn|O_i\cap S_0|-mkd_i^+-z_i)^2>(q-1)^2nk(n-k).             \tag{4}
\]
These are lower bounds on the total squared discrepancy. A graph can mix very well in relative terms while obeying them.

### Stronger two-sided projection, without a reverse failure

In fact test **any mixed-sign** \(z\) with the optimal ordinary threshold \(b=qv^Tz/(n-1)\). Flip both signs if needed, so that \(b\ge0\). The direction still has a negative coordinate and (1) is strict. Thus
\[
 z^T\left(L-\frac{q^2vv^T}{n-1}\right)z>0 .
\]
In particular, for every nonzero centered \(z\), put \(\Pi=I-J/n,\ A_0=\Pi A|_{\mathbf1^\perp}\). Then
\[
 \boxed{\|(m A_0-I)z\|^2>(q-1)^2\|z\|^2+
                   \frac{m^2(v^Tz)^2}{n(n-1)}.}                    \tag{4a}
\]
Indeed \(\mathbf1^TCz=mv^Tz\), so projection spends \(m^2(v^Tz)^2/n\) of the threshold gain \(m^2(v^Tz)^2/(n-1)\). In (4) one can add \(m^2(v^Tz)^2/(n-1)\) to the right without changing its left side.

Dropping just the last term in (4a) leaves a **strict** singular bound on a square operator. Its adjoint is \(m\Pi A^T|_{\mathbf1^\perp}-I\) and has the same singular values. Consequently both \(\|\Pi Az\|\) and \(\|\Pi A^Tz\|\) exceed \(\|z\|/q\) for all nonzero centered \(z\). This also forbids identical outgoing rows, or any nonzero contrast of rows or columns equal to a constant vector, even on irregular hosts with inactive residuals. The disk excludes every eigenvalue of the compression \(A_0\). Equivalently there is no signed nonzero centered solution of \(Az=\lambda z+c\mathbf1\) for any point of the disk, interpreting complex directions by complexification. The extra \(v\)-term in (4a) is asserted only in the original orientation.

For example the real segment \([-1/q,1/h]\) lies in the disk. Thus \(I+q A_0\) is invertible. Since \(B\) is invertible, \(\mathbf1^TB^{-1}\mathbf1\ne0\), for otherwise \(B^{-1}\mathbf1\) would give a centered null vector of the compression of \(B\). The bordered adjacency \(\begin{pmatrix}A&\mathbf1\\\mathbf1^T&0\end{pmatrix}\) is invertible by the same argument at \(\lambda=0\).

## 2. PROVED · An exact test including inactive rows

The following second matrix gives a short test on graphs surviving (2). In this section assume \(L\succ0\), and put
\[
 R=I-q^2AMA^T,\qquad r_0=R\mathbf1=\mathbf1-qAa,\qquad
 \mathbf1^TR\mathbf1=1+S.
\]
For arbitrary row scores \(u\) the ordinary objective is exactly
\[
 (x-qMA^Tu)^TL(x-qMA^Tu)+u^TRu.                                  \tag{5}
\]
The clipped problem minimizes this expression with \(u=\mathbf1+s,\ s\ge0,\ x\ge0\). Choose a global minimum with the fewest positive slack coordinates. At a deletion-minimal failure let \(J_0=\{i:s_i>0\}\). Then
\[
\begin{split}
 R[J_0,J_0]&\succ0,\qquad s_{J_0}=-R[J_0,J_0]^{-1}r_{0,J_0}>0,\\
 x&=a+qMA^Ts>0,\qquad y=r_0+Rs\ge0,\qquad y_{J_0}=0,\\
 S+r_0^Ts&<0.                                                       \tag{6}
\end{split}
\]
Use the empty-set convention. On the free coordinates the joint Hessian is PSD by two-sided variation. Its Schur complement is the indicated restriction of \(R\). A null direction there lifts by \(dx=qMA^Tds\) to a flat line of minima. Follow one sign up to a first zero of a free slack or weight. A weight zero contradicts deletion validity and a slack zero contradicts the choice of minimum. This proves strictness even at a kink of the original functional. The converse from a passing candidate to an actual failure follows by (5) and the signs. This gives an exact support search **for the first-failure question**. For an individual graph with no deletion premise include induced supports as well.

In particular if \(S\ge0\), some \(i\) must satisfy **both** \(r_{0,i}<0\) and \(R_{ii}>0\). In fact \(r_0^Ts=-s^TRs<0\). Candidate pairs must satisfy the strict two-by-two minor test, and the entire set must pass positive definiteness. The number of free rows is at most the positive inertia of \(F\), by eliminating either diagonal block of the joint Hessian. Equivalently
\[
 F+m A_{\overline{J_0}}^TA_{\overline{J_0}}\succ0
\]
where the row restriction keeps every column. On a contrast supported outside \(J_0\) and summing to zero, (3) now holds with the principal adjacency on \(\overline{J_0}\). This follows because the term \(z^TAz\) only uses retained rows. Thus even after removing the strictly inactive labels the remaining adjacency has corank at most one.

### The covering problem has different free directions

For \(Q(z)=z^TL_Qz,\ L_Q=I+(q/h)F,\ z\ge0,\ Bz\ge\mathbf1\), a gap \(ij\) already gives curvature \(2-2q/h<0\) on \(e_i-e_j\). The feasible tangent space matters. Put \(U=B^{-1}, p=U\mathbf1,\lambda=U^T\mathbf1,\ P=\sum p\). Invertibility follows modulo \(q\). The exact counterpart of (6) is obtained with
\[
 T=U^TL_QU=(q\lambda\lambda^T-U-U^T)/h,\quad
 v_0=T\mathbf1=((qP-1)\lambda-p)/h,\quad m_0=(qP^2-2P)/h .
\]
Replace \(R,r_0,S,x,y\) in (6) by \(T,v_0,m_0-1,U(\mathbf1+s),T(\mathbf1+s)\), respectively. This follows by substituting the cover slack and minimizing on its free face, as in [Turn 23, Theorem 5](dag_turn23_trackA.md). Here the mod-\(q/\gcd(q,h)\) identity of \(T\) gives strictness of the free minors as soon as they are PSD, and strict complementarity. The matrix \(L_Q\) is positive definite on \(U\mathbb R^{J_0}\), with coordinate vectors extended by zero before applying \(U\). In particular on that space intersected with \(\mathbf1^\perp\), every nonzero \(z\) has \(z^TBz<0\) by \(hL_Q=qJ-B-B^T\). Thus \(|J_0|\le1+n_-(B+B^T)\). If \(m_0\ge1\), some \(i\) must have \(v_{0,i}<0\) and \(q\lambda_i^2>2U_{ii}\). These are graph-only tests. A least covering failure need not be a least threshold failure.


## 3. PROVED / BARRIER · Girth, mixing and the sweep

If both degrees equal \(d>0\), put \(g=n-1-2d\). At a deletion-minimal failure \(L\succ0\) gives
\[
 a=\frac{hd}{g+md^2}\mathbf1,\quad r_0=\frac{g}{g+md^2}\mathbf1,\quad
 S=\frac{(n-1-qd)(n-1+hd)}{g+md^2}.
\]
Thus (6) excludes **every such graph with \(n\ge qd+1\)**, including inactive optima. At three and four [Turn 22, Theorem 6](dag_turn22_uhp_datg.md) handles ordinary violations. Together these exclude every graph regular in both directions as a deletion-minimal threshold failure at those cutoffs. At three any least-order failure also needs a sinkless nonempty \(O_i\) by [Turn 20, Theorem 1](dag_turn20_trackA.md).

Write \(\rho_*\) for the greatest modulus of the remaining eigenvalues after removing one \(d\). Then
\[
 d^q=\left|\sum{}^*\lambda^q\right|
 \le \rho_*^{q-2}\sum{}^*|\lambda|^2
 \le \rho_*^{q-2}d(n-d).
\]
The star removes just one copy, the first equality uses zero trace of \(A^q\), and triangularization bounds the squared eigenvalue sum by the Frobenius norm squared. Equality throughout would force each nonzero remaining \(\lambda\) to have modulus \(\rho_*\) and \(\lambda^q=-\rho_*^q\). Then \(\sum{}^*\lambda^{q-1}=-\rho_*^{q-2}\sum{}^*\bar\lambda=\rho_*^{q-2}d>0\), contradicting zero trace at \(q-1\). In particular
\[
 (\rho_*/d)^{q-2}\le1/(q-1)\quad\Longrightarrow\quad n>qd .
\]
This proves ordinary CH and excludes first threshold failure on this class at every cutoff, without normality.

### KILLED · Mixing and sinkless neighborhoods need not force a disk hit

For a prime \(p\equiv2\bmod 3,\ p\ge5\), take the additive Cayley graph on \(\mathbb F_p^2\) with steps \((t,t^2)\), \(t\ne0\). Two steps cannot return or add to a step. A three-step return forces \(x^2+xy+y^2=0\) for nonzero \(x,y\), impossible since there is no nontrivial cube root of unity. The steps span, so the graph is strong. There are infinitely many such primes by factoring three times the product of a putative complete list including 2, minus one.

For a nontrivial character with second frequency zero the eigenvalue is \(-1\). Otherwise \(|1+\lambda|^2=p\). Indeed on adding the zero step each difference with nonzero first coordinate occurs exactly once, since \(x-y\) and \(x^2-y^2\) determine the ordered pair. Summing the character over differences gives the claim. Thus \(|3\lambda-1|\ge3\sqrt p-4>2\) in the second case. The degree is \(d=p-1\), order \(b=p^2\).

Substitute this same graph at every vertex. Girth persists by projection, and each \(O_i\) is sinkless because it contains whole next blocks and the remaining members hit them. On contrasts inside a block the old eigenvalues remain, and on block constants they become \(b\lambda+d\). Since \(|\lambda|\ge1\) on nonconstant modes, all avoid the disk. The product is normal by this orthogonal splitting. The relative nonconstant radius is at most \((b(\sqrt p+1)+d)/((b+1)d)\to0\). The constant direction passes \(L\succ0\) and \(S>0\), so every original proper minor test passes. The row test in §2 excludes first failure. This family is sparse relative to order and has modules.

### Exact sample with sequential exclusions

The lab saturates a spanning cycle by random legal additions using seed 260903 and checks girth, saturation, strong connectivity and modular primeness. For each of 93 pairs \(q=3,4,5,\ n=10,\ldots,40\) it retained eight distinct labeled graphs, plus a ninth at orders 14, 15 and 16 for cutoff five. The generator continues looking for sinkless rows when it has fewer than four such hits. Counts refer to this sample, without isomorphism or population claims. The table counts graphs with at least one nonempty \(O_i\) without an internal sink.

| \(q\) | graphs | centered fails | further full \(L\) fails | further minor fails | further sign fails | original exclusions | row test | face search |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 3 | 239 | 222 | 1 | 9 | 1 | 233/239 | 4 | 2 |
| 4 | 216 | 179 | 3 | 16 | 0 | 198/216 | 3 | 15 |
| 5 | 176 | 122 | 6 | 23 | 0 | 151/176 | 2 | 23 |
| total | 631 | 523 | 10 | 48 | 1 | 582/631 | 9 | 40 |

As a separate ordering of the filters, first test (3), then the projected singular bound, then the remaining correction in (4a). Among these 631 graphs the first stage excludes 523, projection excludes another \(2+9+9=20\) and the correction excludes \(2+2+8=12\) more, in cutoff order. These counts overlap the original full-space exclusions. They are not additional exclusions after the last column of the table.

The original filter excludes about 92.2% here. All 49 survivors have \(S>0\). At three they have orders \(10,10,10,12,12,13\) and respectively \(1,1,1,2,3,4\) sinkless rows. At four 17 have order below 20 and one in the twenties. At five the split is 15 and 10. None reach 30. Including graphs without sinkless rows, the original tests leave 97 of 747, the row test removes 27, and (6) removes the remaining 70. The search visits 137 nonempty PD sets in total, at most 12 on a graph. It starts each set with a negative \(r_0\) index, ordering those indices first to avoid duplicates. A nonpositive pivot prunes every extension. These exclusions concern first failure only.

The named sweep includes the legal entries of the local controls, Turn 17's eight fixtures, Turn 24's six hard entries, the greedy Paley-43 subgraphs at three through five, three interval substitutions and both nested examples. Of 42 entries including repetitions, 11 fail centered curvature, two fail proper minors and the 29 others pass the original test with \(S>0\) in 17 and \(S=0\) in 12. All 29 fail the row requirement. In particular Z31, its edit, Arc12, order 102, the nested pair and Paley-43 at three fail centered curvature. Best14 fails proper minors. Mirror14, Relax14 and order 76 need the extra row test. The binary squares in §4 use the two invariant contrast spaces separately. The first two pass the original filter and fail the row requirement, the third fails centered curvature.


## 4. PROVED / KILLED · Matching exits and the role of unused labels

Here \(q=3\). On \(e=(i,j)\) put \(U=O_i\cap O_j,\ u=|U|,\ E_e=F_j\setminus I_i\). For \(k\in U\), put \(W_k=O_k\setminus O_j\). Write
\[
 Y_e=\bigcup_{k\in U}W_k,\quad M_e=\max_{k\in U}|W_k|,\quad
 \Omega_e=|Y_e|-M_e,\quad \gamma_e=|E_e|-|Y_e|.
\]
Use zero for an empty maximum. Triangle exclusion gives \(Y_e\subseteq E_e\). Let \(w_{ij}=|O_j\setminus O_i|,\ \mathcal H=\sum(w_e-M_e)\), the level-set sum of [Turn 24, (5)](dag_turn24_uhp_datg.md), and \(c_i=d_i^--r,\ V_c=\sum c_i^2\). Let \(G\) count unordered gaps summed over outgoing neighborhoods. Define
\[
 Z=\sum_e(r+u_e-d_j^+-|Y_e|),\quad
 B_0=\sum_e(r+u_e-d_j^+-w_e),\quad
 \mathcal D=\sum_i c_i(d_i^++d_i^-).
\]
Then \(Z=B_0+\mathcal H-\sum\Omega_e=N(3r+1-n)+\mathcal D+\sum\gamma_e\).
The correct strict test after dropping just \(\gamma\) uses \(T_*=N+\mathcal D-B_0\) and asks \(T_*+\sum\Omega_e-\mathcal H>0\). For outregular graphs \(T_*=T=2N+2G+V_c\), and its slack is **\(N+V_c-Z\)**. This extra \(N\) distinguishes the test from \(Z\le V_c\).

### Return paths give a quantitative lower bound

For nonempty \(U\) take a maximizing \(k_0\), \(W_*=W_{k_0}\), \(M=M_e\), \(t=\delta^+(D[U])\). Counting exits of a minimum internal degree row gives
\[
 \Omega_e\ge \max(0,r+u-d_j^+-M-t).
\]
Under proper CH at three \(t\le\lfloor(u-1)/3\rfloor\). For \(y\in E_e\) set
\[
 R_y=O_y\cap U,\quad D_y=R_y\cup(O(R_y)\cap U),\qquad
 d_k=\left[|\{y\in W_*:k\in D_y\}|-M+|W_k|\right]_+.
\]
Here \(O(S)\) is the union of rows in \(S\). No \(k\in D_y\) hits \(y\), and if \(R_y\ne\varnothing\) then \(|D_y|\ge t+1\). Consequently \(k\) needs at least \(d_k\) exits outside \(W_*\). For arbitrary \(\pi_k\ge0\), sort the capacities \(c_y'=\pi(U\setminus(D_y\cup\{k_0\}))\), \(y\in E_e\setminus W_*\), in decreasing order. Necessarily
\[
 \boxed{\sum_{a=1}^{\Omega_e} c'_{(a)}\ \ge\ \sum_{k\in U}\pi_k d_k.}      \tag{7}
\]
Indeed sum the incidences in the used columns, whose number is exactly \(\Omega_e\). The maximizing row contributes nothing there. Every \(y\) with \(D_y=U\) is unused. Thus to bound \(\Omega_e+\gamma_e\) add the count of such columns to the least prefix length in (7). At unit prices \((u-1)\Omega_e\ge\sum_{y\in W_*}|D_y|-\sum_k(M-|W_k|)\).

Zero spread means containment in \(W_*\). Only maximizing rows must use every member. A strictly positive universal lower bound even for \(\Omega+\gamma\) on sinkless intersections is impossible. In \(C_4[C_{3d+1}^{1..d}]\) take the last internal step \(d\). The common set is the next full block of internal minimum degree \(d\). Each exit set outside \(O_j\) is the entire block after that one, exhausting \(E_e\).

### Common exits at a pure minimum

Here temporarily allow all cutoffs and use a pure CH minimum with the law \(p\) of §6. For every proper set \(C\) of size at least two,
\[
 p(C)+q p\left(\bigcap_{k\in C}O_k\right)<P .
\]
Contract \(C\) to mass \(p(C)\), retaining every incoming arc that hits it and only common exits, as in [Turn 3](dag_turn3.md). A short cycle lifts using the member reached at entry. All exterior scores stay strictly above \(P\). If the merged score were equal to \(P\), a common exit would exist since \(C\) is proper. Increasing its mass slightly raises this score by \(q\) times the increment and preserves strictness elsewhere, contradicting minimality. A merged score above \(P\) already contradicts minimality.

In particular on \(U=O_i\cap O_j\) take \(E=(O_j\cup O(U))\setminus U,\ s_0=1-qp(E)\). For \(k\in U\) put \(a_k=p_k+qp(O_k\cap U)\). Then
\[
 a_k-s_0=q p(E\setminus O_k),\qquad
 \sum_{k\in C}(a_k-s_0)>p(C)-s_0+e,\quad C\subseteq U,\quad |C|\ge2,
\]
by the union bound on missed exits, with \(e=1-P\). Thus if at least two rows exhaust \(E\), their total mass is strictly below \(s_0-e\). They cannot comprise the entire \(U\), since proper weighted CH gives \(s_0\le\min_U a_k\le p(U)\). This conclusion concerns the entire exterior of \(U\). Containment of the exits outside \(O_j\) alone is weaker.

### A weighted Hall test on the transitions

For each middle label \(j\) use a fractional matching from \(O_j\) to \(F_j\) along \(k\to y\), with row and column sums at most one. Let \(a_{jk}\) be the filled fraction at \(k\), and
\[
 L_{\rm miss}=\sum_{j\to k}|I_j\cap I_k|(1-a_{jk}).
\]
These weights count predecessors in the transitive-triangle digraph. Restricting to \(k\in U_{ij}\), all matched mass goes to \(Y_{ij}\), with capacity one per distinct exit. Summing first over \(i\to j\) proves
\[
 Z\le L_{\rm miss}-\sum_j d_j^-(d_j^+-r).
\]
Thus CH follows whenever this upper bound is strictly below \(N+\mathcal D\). One may optimize by an integral maximum-weight matching. The lab processes heads in decreasing predecessor count and augments while keeping previously matched heads. This achieves the maximum cardinality on each weight prefix by the augmenting-path criterion, hence maximum weight by summing prefixes.

On \(C_4[C_{3d+1}^{1..d}]\), match each internal successor \(j+a\) to \(j+d+a\) in its own block for \(1\le a\le d\). Match the entire next block bijectively to the one after it. This proves zero loss at every scale. For a subset \(X\subseteq U\) with deficiency \(b=|X|-|O(X)\setminus O_j|>0\), the exits of any row of \(X\) give internal degree at least \(b\) in the outregular case. Proper CH then requires \(|X|\ge3b+1\). Separate matchings on each \(U\) allow precisely the maximum of these deficiencies, including zero, as loss by Hall's theorem.

### Exact counts

The raw requested \(T\) is displayed even for irregular graphs (marked *). The slack column uses \(T_*\). The final column is the matching loss above. Binary squares use the doubling permutation in the transitive-triangle digraph directly instead of the exit matching. Their counts use translations of the origin. They are lexicographic squares of the binary-step circulants of orders \(2^t-1\).

| graph | \(\mathcal H\) | \(T\) | \(\sum\Omega\) | \(\sum\gamma\) | \(Z\) | slack | loss |
|---|---:|---:|---:|---:|---:|---:|---:|
| Mirror14 * | 46 | 421 | 10 | 52 | −149 | 597 | 12 |
| Best14 * | 49 | 170 | 14 | 23 | −89 | 257 | 0 |
| Relax14 * | −37 | 645 | 17 | 11 | −97 | 792 | 94 |
| Arc12 * | 38 | 131 | 4 | 16 | −72 | 230 | 0 |
| Z31 | −31 | 1116 | 310 | 279 | −1209 | 1457 | 0 |
| Paley-43 | 774 | 2064 | 688 | 4558 | −1634 | 1978 | 0 |
| \(C_4[C_4]\) | 144 | 224 | 0 | 0 | 0 | 80 | 0 |
| \(C_4[C_7^{1,2}]\) | 672 | 896 | 28 | 0 | 0 | 252 | 0 |
| order 76 | 11704 | 12464 | 1140 | 0 | 0 | 1900 | 0 |
| order 102 * | 26322 | 28872 | 3320 | 614 | −5994 | 19882 | 456 |
| nested 92 | 30404 | 31808 | 1168 | 18036 | 76 | 2572 | 460 |
| nested 132 | 90404 | 93264 | 2416 | 58084 | 108 | 5276 | 924 |
| binary \(t=4\) | −37800 | 313200 | 124200 | 0 | −460800 | 475200 | — |
| binary \(t=5\) | −576600 | 12531440 | 2402500 | 58448020 | −15356780 | 15510540 | — |
| binary \(t=6\) | −7382340 | 361687032 | 37626120 | 3886682940 | −405171396 | 406695492 | — |
| 239 random with sinkless row, summed | −38299 | 694930 | 85814 | 111991 | −373282 | 1156886 | 27087 |
| 9 other random, summed | 175 | 3331 | 84 | 239 | −1011 | 4960 | 338 |

Both raw and corrected strict comparisons passed individually on all 248 random graphs at three. On the sinkless-row sample 3,005 arcs had sinkless nonempty \(U\), 308 had zero spread among those and 2,297 had positive demand in (7). On both nested graphs \(Z-V_c=4\), so the requested strict inequality **passes**, by \(N-4\).

### KILLED · The strict test without unused counts fails even on primes

Start with the 92-label graph of [Turn 22, Theorem 1](dag_turn22_uhp_datg.md). It has four cyclically joined blocks of size 23. Each block has cyclically joined cells of sizes \(4,5,5,5,4\), with a directed cycle in each of the last two and empty internal graphs elsewhere. Here \(r=28,N=2576,Z=76,V_c=72\). Independent \(t\)-fold substitution scales \(Z,V_c\) by \(t^3\) and \(N\) by \(t^2\). Equality of the proposed strict test occurs at \(t=644\), and the sign reverses thereafter.

For a **prime** version take the Hamiltonian successor \(\sigma\) in the ordering \(a+23b\), outer loop \(a=0,\ldots,22\), inner loop \(b=0,\ldots,3\), with wraparound. Keep the independent clones but omit just \((i,c)\to(\sigma(i),c)\) at each tail. For \(t\ge3\) this is outregular of degree \(28t-1\), \(V_c'=72t^3,\ N'=2576t^2-92t\). No triangle can project to the base. Any base walk of length at least two can reach every prescribed end color from every start color, so the lift is strong. Every adjacent intersection in the base is nonempty and each common label has at least \(t-2\) surviving copies. Hence every outgoing neighborhood is sinkless.

A module containing two copies of one label must contain the two corresponding copies of its successor, which distinguish the pair. Iterating forces two copies per label, and any remaining outside vertex sees gaps in its own block of clones and edges elsewhere. Two labels with different incoming or outgoing profiles force at least \(t-2\) distinguishing copies in a block (at least two for \(t\ge4\)). For equal profiles the labels are nonadjacent. The omitted target of the first distinguishes the pair because \(\sigma\) is injective, and its base profile differs from the first by adjacency. This proves primeness for \(t\ge4\), sufficient here.

For a base arc put \(b_e=u-|Y_e|,\ \chi=[j=\sigma(i)]\), and
\[
 l_e=[\sigma(i)\in U]+[\sigma(j)\in U]+[\sigma(j)\in O(U)].
\]
The first two indicators count the missing common labels, with different base targets. Every base target of \(U\) is reached in every color since each common block retains at least two copies for \(t\ge4\). The last indicator counts the extra exit through the hole in \(O_j\). Therefore
\[
 Z'=\sum_e(t^2-t\chi)(tb_e-l_e),\qquad
 \boxed{Z'-V_c'-N'=4t^3-6536t^2+184t.}                            \tag{8}
\]
The lab sums the three coefficients on the base. It also checks the actual lifted counts and module closures at a small parameter. At \(t=1634\) the excess is 300656 and it stays positive thereafter. The order is \(92t>3(28t-1)\). This kills the truncated law, with **no** CH violation. The lift is not claimed saturated.


## 5. PROVED / OPEN · Crossing diamonds and direct repayment at three

Use \(Bp=\mathbf1,\ p>0\). For a cut \(X\) define \(T_i=O_i\cap X,\ E_i=O_i\setminus X,\ g_i=p(F_i),\ w_i=g_i-p(T_i)\), so \(C(X)=\sum_Xp_iw_i\). An unpaid row means \(w_i<p_i/6\). For the fiber bounds assume every \(O_i\) is nonempty. A global sink vertex otherwise has weight one, so it is isolated, and any cut with such a host passes directly by its gap contribution at other vertices.

### Every subset of the exterior can demand distinct capacity

For any nonempty \(R\subseteq E_i\) put \(K_R=T_i\cap O(R)\). Then
\[
 w_i\ge p_i/3+p(R)-p(K_R)-\min_{z\in R}(p_z/3+p(O_z\cap R))
 \ge p_i/3+p(R)/2-p(K_R).                                        \tag{9}
\]
All exits of \(z\) other than those in \(R\) lie in \((E_i\setminus R)\cup F_i\cup K_R\). Use the row equation and then average with weights \(p_z/p(R)\), counting each internal unordered pair at most once. The coefficient \(1/2\) becomes \(2/3\) under proper weighted CH on \(R\). In an unpaid row **every** such \(R\) has \(p(K_R)>p(R)/2+p_i/6\). In particular when the exterior successor set is nonempty there is a fractional routing from the exterior successors to \(T_i\) along arcs, with demands \(p_z/2\) and an extra \(p_i/6\) distributed arbitrarily among them, with receiving capacities \(p_k\). This is the capacitated Hall cut condition. A row with \(T_i=\varnothing\) is paid by (9).

### A sufficient condition allowing nonempty crossings

Suppose every unpaid \(i\) in the cut has a chosen sink \(j=\sigma(i)\) in \(T_i\). On each fiber \(S=\sigma^{-1}(j)\), use
\[
 m_i=p(O_i\cap S),\quad f_i=p(F_i\cap S),\quad
 u_i=p((F_i\cap X)\setminus O_j),\quad c_i=p(E_i)+p(F_i\setminus X)-p(E_j).
\]
Here \(c_i\) is local to this proof. It is nonnegative since no exit of \(j\) hits a predecessor of \(i\). Also \(u_i\ge f_i\) and
\[
 3w_i=p_i-p_j+3(u_i+c_i).
\]
For every \(i\) with \(m_i>0\), require **one** \(k\in O_i\cap S\) with
\[
 3p(O_i\cap O_k\cap S)+6p(T_i\cap T_k\cap F_j)\le p_i+3f_i.          \tag{10}
\]
Then \(6C(X)\ge\|p_X-v\|^2\), where \(p_X\) is zero-extended and \(v_j=p(S_j)\). For instance it suffices that each nonempty \(O_i\cap S\) have a sink \(k\) whose common cut successors with \(i\) are all adjacent to \(j\). This allows \(k,j\) to share exterior exits missed by \(i\).

**Proof.** Write \(t=p(O_i\cap O_k\cap S),\ d=p(T_i\cap T_k\cap F_j)\), \(R=(O_k\cap O_j)\setminus O_i\), and \(U=u_i-f_i+c_i\). Then \(m_k\le t+f_i\) by triangle exclusion, and
\[
 p_i+3m_i-p_k-3m_k\le3(U+p(R)).                                  \tag{11}
\]
To see this subtract the outgoing equations outside \(S\). Within \(X\) the exits of \(k\) outside \(S\) missed by \(i\) contribute at most \(u_i-f_i\), since \(j\) is a sink at \(k\). Externally the difference is at most \(c_i+p(E_k\cap E_j)-p(E_i)\le c_i+p(R)\). This is the same accounting as in [Turn 21, (26)](dag_turn21_trackB.md).

If \(R\ne\varnothing\), apply (9) **at \(k\)**. The returns in \(T_k\) from \(R\) must be gaps of \(j\), by \(j\to z\to l\) and the sink choice at \(k\). They are either in \(T_i\), costing at most \(d\), or gaps of \(i\) by \(i\to k\to l\), outside \(O_j\) and outside \(S\). Thus \(p(R)<2(d+u_i-f_i)-p_k/3\). Substitution into (11) yields
\[
 3(u_i+c_i)\ge m_i+p_i/3-m_k+3f_i-2d\ge m_i+f_i
\]
by (10). If \(R\) is empty, (11) gives \(3(u_i+c_i)\ge p_i+3m_i-p_k-3t\ge 2m_i+p_i-2t\) since \(p_k+t\le m_i\). This is at least \(2m_i-2f_i\) by (10). Average with \(3(u_i+c_i)\ge3f_i\). Hence in every case, including \(m_i=0\),
\(3(u_i+c_i)\ge m_i+f_i/2\).
After weighting by \(p_i\), this pays every unordered distinct pair in \(S\) exactly once on the right. The sum of \(p_i(p_i-p_{\sigma(i)})\) over unpaid rows is half the squared norm in the conclusion minus these pair costs and half the sum of paid squares. Paid rows contribute at least their missing half squares to \(3C\). This proves the claim.

**OPEN.** A negative local-sink cut must violate (10) at some internal tail for every selector, simultaneously with the all-subsets return requirements (9). The receiving capacities in (9) belong to one row at a time. They cannot be added across the cut without controlling collisions.

### Targeted exact search

The lab places a cycle \(j\to z\to k\to y\to j\) or a substitution of it inside an outgoing neighborhood, varies cell sizes, removes selected joins and also adds asymmetric sources. It solves both laws and retains positive right laws. For every candidate \(i,j\) with \(Z=O_i\cap O_j\ne\varnothing\), it keeps all possible internal successors outside \(Z\), testing \(\{i\}\cup(O_i\setminus Z)\) and \(V\setminus Z\). It requires a local sink in every nonempty internal row and \(6p(T_i\cap F_j\cap O(Z))>p_i+3p(Z)\). Repeated hosts and cuts count. The full direct and relay networks are checked independently by integer flow on **each** retained host.

| left minimum | positive right laws | with debt | large-return local cuts | unpaid marked rows | minimum \(w_i/p_i\) |
|---|---:|---:|---:|---:|---:|
| positive | 623 | 426 | 11642 | 1 | \(25399/153976\) |
| negative | 851 | 201 | 19824 | 10 | \(95/728\) |

All passed. The two endpoint cuts use zero-based \((i,j,Z,K,X)=(8,9,\{10\},\{11\},\{8,9,11,12\})\) and \((1,2,\{3\},\{4\},\{1,2,4,5\})\) respectively. Their costs are \(29432154789/378584245264\) and \(665781/8271376\). The lab prints the masks and mass numerators. These unpaid rows still have positive cost. The search does not show that marked rows always have this sign. A separate named-control enumeration checked 19,945 selector instances with unpaid rows. Its return-subset checks do not establish existence of a difficult same-fiber crossing.

### PROVED · Direct repayment for all continuous systems through six types

Use the normalization \(Lw=\mathbf1,\ w>0\), entries in \([0,1]\), diagonal at most \(1/3\), oriented off-diagonal support without directed triangles. Here \(L\) is the continuous link matrix and \(w\) is the mass vector. Write \(W=\sum w,\ \beta=(W-3)\mathbf1+(L-L^T)w=(W-2)\mathbf1-L^Tw\). Direct repayment sends \(w_i(-\beta_i)\) from each negative label to positive labels with link capacities \(w_iL_{ij}w_j\) and recipient capacities \(w_j\beta_j\). This is [Turn 16, (35)](dag_turn16_uhp_datg.md) in scaled units. No reverse-law condition is used.

Through five types use [Turn 24, Theorem 3](dag_turn24_uhp_datg.md). For a proper terminal component its mass is at least three, by the row bound at a singleton or by summing the direct inequalities on the component. Each outside row has \(\beta_i\ge W_{\rm term}-2\) since incoming mass comes only from outside. Each old margin increases by \(\sum_{\rm outside}w_t(1-L_{ti})\ge0\), so one can decrease the old shipments. It remains to consider strong six-label support.

**Finite certificate.** Extend to a saturated strong triangle-free template \(A\), put \(C=I+3A\) and homogenize the row sum as \(\tau\). The necessary cone is \(w,\tau\ge0,\ Cw\ge3\tau\mathbf1\). For any nonempty set \(X\) of debtors add \(R_j=3(W-2\tau)-(C^Tw)_j\le0\) for \(j\in X\), valid since \(R_j\le3\beta_j<0\) at the normalized point. For every \(Y\subseteq O_A(X)\setminus X\) consider
\[
 D=\sum_X w_i\beta_i+\sum_Y w_j(\beta_j)_+
       +\sum_{i\in X,\ j\notin X\cup Y}w_i L_{ij}w_j .
\]
Minimizing over \(Y\) charges each positive head the lesser of capacity and incoming supply, and puts all other available heads on the free side. Thus \(D\ge0\) for all such cuts is equivalent to direct repayment.

For any \(Y'\subseteq Y,\ J_0=X\cup Y'\), write \(w_J\) for zero restriction. We have
\[
 3D\ge 3(W-2\tau)w(J_0)-\sum_i w_i\min(3\tau,(Cw_{J_0})_i)
     +\sum_{i\in X}w_i(3\tau-(Cw_{X\cup Y})_i)_+.                    \tag{12}
\]
Indeed keep just the signed recipient costs on \(Y'\), bound the incoming sums by both the row total and the template limit, and the outgoing cut by the unfilled remainder.

On each rational cone the verifier chooses the total in the minimum when that branch is smaller throughout, and the template expression otherwise. It keeps a positive part only when its argument is nonnegative throughout. The result is a quadratic lower bound. A successful choice of \(Y'\) has nonnegative symmetric polarization on **every pair of generating rays**, including identical pairs. Bilinear expansion proves nonnegativity for the entire cone. If no choice passes, subdivide on both signs of a mixed branch form, then if necessary a mixed \(R_j,w_i-w_j\) or \(4w_i-3\tau\). Both children must pass.

The verifier starts from the seven orthant axes. Each halfspace keeps all nonnegative rays and adds exact zero combinations of adjacent opposite-sign rays. Two rays are adjacent precisely when no third ray belongs to all their shared tight constraints, since those constraints describe their least face. This is the double-description construction, valid also on lower-dimensional faces. A zero cone or an identically zero required strict \(R_j\) cannot contain a debtor input. For template enumeration fix a shortest cycle of length 4, 5 or 6. It is chordless. Try the three states on every remaining pair, check strong connectivity, triangle exclusion and two-step reach in both directions on every gap, and remove permutation duplicates.

| six outgoing bit masks | cone rays | retained \(X\) by sizes 1,2,3 | \((X,Y)\) | leaves | polarized pairs |
|---|---:|---|---:|---:|---:|
| 2,52,56,1,40,8 | 19 | 6,5,2 | 54 | 54 | 4058 |
| 34,52,56,1,8,16 | 16 | 5,2,0 | 26 | 26 | 1016 |
| 34,52,24,1,8,20 | 21 | 6,5,0 | 50 | 68 | 4954 |
| 34,20,24,33,8,2 | 20 | 6,3,0 | 28 | 28 | 3400 |
| 34,4,40,1,10,16 | 24 | 3,3,1 | 26 | 26 | 7200 |

The 184 cases give 202 leaves and 20,628 polarized checks. This is an exhaustive finite proof on continuous domains. In particular it applies to arbitrarily large equitable realizations. If outgoing weighted rates to each cell are constant within a source cell and incoming weighted rates from each cell constant within a target cell, divide the outgoing rates by target masses to form the quotient. Require the stated support and diagonal conditions there. Margins are then constant per cell by double counting. Scale each block of link capacities by the fraction used by the quotient shipment. Both outgoing and incoming shipments split in proportion to atom mass. This lifts the direct solution without requiring transitive symmetry. Unrestricted direct repayment at three is **OPEN**.


## 6. PROVED / OPEN · What the two inverses force together

Let the graph be a pure weighted CH minimum, so \(H=K^{-1}\ge0,\ p=B^{-1}\mathbf1>0,\ \lambda=B^{-T}\mathbf1>0,\ P=\sum p=\sum\lambda<1,\ e=1-P\). These follow by the boundary argument of [Turn 19, §1](dag_turn19_uhp_datg.md). Assume **all single vertex deletions pass \(V\)**. At \(p,1\) the ordinary and clipped residuals are both \(p\), and the slack is \(-e(1+qP/h)\). Therefore this graph satisfies exactly the hypothesis in §1. In particular \(L\succ0,\ S<0,\ a>0,\ G_*^{-1}\le0\), with every proper principal submatrix PSD. The first inequality for \(S\) uses the ordinary strict test at \(p\). No statement here uses stationarity of \(p\) for \(V\).

The deletion inequalities (10)–(13) of [Turn 24](dag_turn24_uhp_datg.md) still apply, as does its Theorem 5. For example, a column \(w=He_j,\ \sigma=\sum w\) satisfies \(Bw=\sigma\mathbf1+e_j\) and
\[
 V(w;\sigma)-\sigma^2=1-2\alpha w_j-(1-w_j)_+^2,\qquad
 \alpha=(q-1)/h .
\]
This is negative for \(w_j>0\). Every off-diagonal entry of \(H\) is positive. A zero diagonal forces \(w_{-j}>0,\ K^Tw=t e_j,\ t>0\) and a balanced positive tight deletion with law \(w_{-j}/\sigma\).

### Signed tests at the optimizer

Use \(x,y,s,\delta\) from §1. For any \(u\ge0,\ u\ne0\), take \(z=-u,b=0\) in (1). At a maximizing \(i\) for \(\rho=\max u_k/x_k\) this gives
\[
 u^TLu\ge \delta\rho^2+(\rho y_i+q(Au)_i)^2 .
\]
For \(u=p\) the second term is \((\rho y_i+1-p_i)^2\); for \(u=He_j\) it is \((\rho y_i+\sigma+[i=j]-w_i)^2\). In particular \(\delta\ge e(1+qP/h)\) in both tests. For a nonzero \(u=p-\lambda\), use both signs in (1) at \(b=0\). With \(z=\pm u,\ \rho=\max(-z_k/x_k)\), the left side becomes
\[
 u^TLu-q^2\sum_{y_k=0}((Az)_k)_+^2.
\]
These restrictions survive inactive rows. Using \(+p\) alone would have no vanishing coordinate. The next bounds eliminate the unknown optimizer altogether.

### A congruence and a stronger floor

For signed weights \(z\), write \(d=Kz,\ \tau=b-\sum z\). Direct expansion of the ordinary excess gives
\[
 \|d\|^2-2\alpha d^THd-2\tau\mathbf1^Td+(n-1)\tau^2 .
\]
Indeed the residual is \(z-d+\tau\mathbf1\), and \(qF=h(J-I)-K-K^T\). After minimizing over the real threshold,
\[
 L_0=L-\frac{q^2 vv^T}{n-1}
 =K^T\left(I-\frac J{n-1}-\alpha(H+H^T)\right)K.                  \tag{13}
\]
The middle matrix has exactly one negative eigenvalue and no zero eigenvalue by \(L\succ0,\ S<0\) and Schur inertia. It is PSD on each hyperplane \(H[i,:]d=0\). This conclusion is much stronger than its sign on nonnegative inverse columns alone.

For any nonzero centered \(u\) put
\[
 A_-=-\min_i u_i/p_i,\quad A_+=\max_i u_i/p_i,\quad
 D=e(1+qP/h)+e^2/(n-1),\qquad
 C_u=\alpha p^TBu+\frac{e\mathbf1^TBu}{n-1}.
\]
Thus \(A_-,A_+,D>0\). At **every** \(t=u_i/p_i\) the zero coordinate and (13) give
\[
 0\le (u-tp)^TL_0(u-tp)=u^TL_0u+2t C_u-t^2D .                     \tag{14}
\]
This uses \(Kp=e\mathbf1,\ Ku=Bu\), with \(D=2\alpha eP+ne^2/(n-1)\). At the two extremes \(t=-A_-,A_+\), write \(z=u-tp\) and choose a zero \(i\). Now \(z\) has one sign. Put
\[
 b_i=\frac q{n-2}\sum_{k\ne i}(Az)_k,\quad
 E_t=\frac{n-1}{n-2}
 \left(\frac{\mathbf1^TBu-et}{n-1}-(Bu)_i\right)^2
 +\sum_{k\ne i}\big(\operatorname{sgn}(-t)(b_i-q(Az)_k)\big)_-^2 .
\]
Here \(a_-=\max(-a,0)\) in the last sum. The right side of (14) is at least \(E_t\). To prove this, minimize the ordinary polynomial after removing row \(i\). Its optimal threshold is \(b_i\) and its minimum is the full minimum minus \((n-1)/(n-2)\) times the squared residual at \(i\) at the full optimum \(qv^Tz/(n-1)\). This is the first displayed square with its factor. Flip both signs for the nonpositive endpoint, then clip on the surviving rows. The resulting excess is nonnegative by deletion validity. One can maximize \(E_t\) over tied zero coordinates separately at each end.

Interpolating the endpoints to mean zero gives a simultaneous graph-only restriction
\[
 \boxed{\begin{aligned}
 u^TLu&\ge\frac{q^2(v^Tu)^2}{n-1}+D A_-A_+
       +\frac{A_+E_{-A_-}+A_-E_{A_+}}{A_-+A_+},\\
 A_-A_+&\ge \frac1P\sum_i u_i^2/p_i .
 \end{aligned}}                                                     \tag{15}
\]
The last inequality averages \((A_-+u_i/p_i)(A_+-u_i/p_i)\ge0\) with probabilities \(p_i/P\). In (2) this adds at least \(h^2D\sum u_i^2/(Pp_i)\) above the centered squared floor. In particular for \(u=e_i-e_j\) the stronger product is exactly \(1/(p_i p_j)\), giving a pairwise lower bound on the product of any two small masses from the two incoming columns.

Two explicit sets of contrasts give tests without a search over directions.

* For \(u=p-\lambda\ne0\), \(Bu=\mathbf1-B\lambda,\ p^TBu=u^TBu=P-p^TB\lambda\) since \(\lambda^TBu=0\).
* For \(w=He_j\) use \(u=w-(\sigma/P)p\), \(\sigma=\lambda_j/e\). Then \(Bu=e_j-(\lambda_j/P)\mathbf1,\ p^TBu=p_j-\lambda_j\) and \(u_i/p_i=U_{ij}/p_i-\lambda_j/P\), by \(H=U+p\lambda^T/e\). Thus (14)–(15) constrain both extremes of every normalized inverse column, including the opposite endpoint to the subtraction in Turn 24 (13).

These formulas are exact implications of no deletion failure. Even a negative value of the weaker endpoint polynomial in (14) supplies a failing deletion at the corresponding sign-definite vector.

### A zero diagonal and a separated-pair obstruction, all cutoffs

At a zero \(H_{jj}\), pair \(Fx=hA^Ty\) with the column \(w\). Using \(Kw=e_j,\ K^Tw=t e_j,\ Bx=\mathbf1+x-y+s\) yields
\[
 \sigma\delta+w^Ts=\frac{1+(q-1)t}{h}\,x_j+y_j .                   \tag{16}
\]
Indeed \(w^T(x-y)=\sigma(\sum x-1)+t x_j-w^Ts\). Also at most one diagonal can vanish. In each balanced deletion the law is \(B_{-j}^{-1}\mathbf1\equiv\mathbf1\bmod q\), so its ordinary in- and outdegrees agree modulo \(q\) by balance. Comparing two deletions at each outside label gives equal signed incidences to the two omitted vertices since \(-1,0,1\) are distinct modulo \(q\). They can be merged, summing their strict masses. Every outside score is preserved, the merged score is at least the former sink score inside the pair and any short cycle lifts. This contradicts pure minimality, as in [Turn 3, Step 2](dag_turn3.md).

**Theorem.** A zero diagonal is impossible if its balanced deletion is any finite substitution tree of the tight intervals \(C_{qd+1}^{1..d}\) with singleton leaves, with arbitrary branch widths and depths.

**Proof.** Write \(\nu=w_{-j}/\sigma\). On the deletion \(Y\), two disjoint sets \(O=O_j,I=I_j\) must have
\[
 q\nu(O)=1+1/\sigma,\qquad q\nu(I)=1+t/\sigma .
\]
No path of length \(1,\ldots,h\) goes from \(O\) to \(I\) in \(Y\). Such a pair cannot occur in the stated tree. At each node of width \(b=qd+1\) the balanced probabilities assign \(1/b\) per child and recurse within it, by direct substitution and uniqueness of the right law. Let \(S,T\) be the children touched by \(O,I\). Both have size at least \(d+1\). Write \(l=hd\). The set \(T\) avoids \(S+[1,l]\) modulo \(b\), since those offsets can be traversed in at most \(h\) steps with complete joins. The latter set has size at least \(\min(b,|S|+l-1)\), by growing a cyclic interval one step at a time. Thus \(|S|=|T|=d+1\). Similarly \(|S+[0,l]|\ge\min(b,|S|+l)\), so \(T\) meets \(S\). There cannot be two shared children, since the disjoint masses would total at most \(2d/b<2/q\). In the unique shared child both conditional masses exceed \(b/q-d=1/q\). The same forbidden paths persist there. Descent ends at a singleton, impossible. \(\square\)

### Conditional extension at three using the supplied SNC26 premise

Assume the induced weighted SNC price implication of [Turn 16, §3](dag_turn16_uhp_datg.md) in both directions. Write \(M_3=2K+K^T=-3(F-A)\). There are probabilities \(\eta,\xi\) with \(M_3^T\eta\le0,\ M_3\xi\le0\). At a zero diagonal, \(M_3w=(2+t)e_j,\ M_3^Tw=(1+2t)e_j\). Pairing forces \(\eta_j=\xi_j=0\) and equality of both price constraints on \(Y\). Neither restriction can equal \(\nu\), since extension of \(\nu\) by zero gives a strictly positive constraint at \(j\).

Subtract \(\nu\) from each restricted probability. This gives nonzero centered vectors annihilated respectively by \(2B_Y^T+B_Y\) and \(2B_Y+B_Y^T\). Thus both pencils are singular, \(\det B_Y\) is even by reduction modulo two, and the ratios \(\|B_Yz\|_X^2/\|B_Y^Tz\|_X^2\) attain 4 and \(1/4\) for \(X=\operatorname{diag}\nu\), with \(\|v\|_X^2=v^TXv\). This excludes every deletion satisfying \(B_YXB_Y^T=B_Y^TXB_Y\). Moreover if \(M_3^T\eta=-c e_j\), then \(\eta+cw/(1+2t)\) belongs to its full kernel. The other orientation works with \(2+t\). Consequently \(M_3\) is singular and \(\det K\) is even as well. This last paragraph is conditional. The preceding tree argument is unconditional.

**OPEN.** I have not eliminated an arbitrary balanced deletion or the case \(H>0\). In particular (15) has no proved universal violation. The weighted analogue of Turn 22, Theorem 6 remains open.

## 7. Reproduction and limits

Run from this directory in the specified environment.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn26_uhp_datg_lab.py
```

The lab uses only in-memory data and earlier local constructors and routines. Integer Schur pivots, exact inverse products, rational equalizers, integral flow after denominator clearing, finite field difference counts and cone polarizations supply the checks. No numerical eigenvalue or floating optimization result is used. The large prime counterexamples use the factored polynomial, with a direct lift check at four colors. The lab also checks 2,836 contractions, 464 column identities with error terms, 69,215 cyclic support cases, 556 paired endpoint expansions and 432 signed stationary expansions on deliberately forbidden controls. The forbidden inputs exercise strict signs and are excluded from the admissible sweep. These are finite checks of identities and certificates. The general arguments above carry the unbounded quantifiers.

**OPEN — remaining problems.** The row condition (6) can require a search over sets of unbounded size. The matching test does not supply universal payment, and (8) prevents replacing unused exits by spread alone. The fibers in (10) need not offer a qualifying successor. Finally the weighted centered floor (15) leaves a positive inverse case and a restricted class of balanced deletions. No induction here identifies a least CH witness with a least threshold failure.

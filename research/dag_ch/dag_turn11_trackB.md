# Turn 11 · Stationary mass, shortcut defects and two Green forms

**OPEN · Main conclusion.** Neither CH(3) nor general CH(q) is proved here. The target is a sign on a hypothetical least strict obstruction. Several exact identities determine how much must be paid, including one for which optimization over all randomized selectors gives exactly the unknown sign. The new bounds below retain a separate overlap or divergence cost. The [lab](dag_turn11_trackB_lab.py) and [short report](turn11_trackB_report.md) accompany these proofs.

## 1. PROVED · The inverse coupling and what survives at equality

Use outgoing rows, an oriented graph of girth greater than the integer \(q\ge3\), \(h=q-2\), and
\[
 B=I+qA,\quad K=B-\mathbf1\mathbf1^T,\quad F=\mathbf1\mathbf1^T-I-A-A^T,\quad
 p=B^{-1}\mathbf1,\quad r=B^{-T}\mathbf1,\quad P=\sum p_i=\sum r_i.
\]
Assume strong connectivity, at least two vertices and \(p,r>0\) unless otherwise specified. Invertibility of \(B\) follows modulo \(q\). Put \(X=\operatorname{diag}p,\ R=BX,\ R^T\pi=\pi,\ \sum\pi_i=1\). Let \(O_i,I_i,F_i\) be successors, predecessors and gaps, with respective \(p\)-masses \(o_i=(1-p_i)/q,\iota_i,g_i\). Write
\[
 \epsilon=1-P,\quad z=hp+qFp,\quad b=B^Tp-\mathbf1,\qquad
 m_i=g_i-h o_i=(z_i-h)/q=P-1-b_i/q .
\]
In particular \(b_i=q(\iota_i-o_i)\). In the **pure minimum** case take a graph of least order with \(Ku>0,\ u\ge0\). We use the [Turn 9, §1](dag_turn9_datg.md) reduction giving \(H=K^{-1}\ge0,\ \epsilon>0\), the hypotheses above and the proper-subset test used in §6. Excluding this case suffices for CH by the [interval lift](dag_foundation.md). Positive stochastic inverse assertions below are conditional on these hypotheses.

**PROVED · Stationary normalization.** Let \(f^\circ_{ij}=\pi_i p_j\) on arcs, \(d_i=\pi_i o_i,\ V_{ij}=A_{ij}p_j/o_i,\ a_i=\pi_i/p_i,\ \psi(x)=x-1-\log x\). Then \(d^TV=d^T\) and
\[
 M=\pi^Tm=P-1-D,\qquad
 D=\sum_{i\to j} f^\circ_{ij}\psi(a_j/a_i)
  =\sum_{i\to j}p_i p_j(a_j-a_i)=\pi^Tb/q\ge0.                 \tag{1}
\]
Indeed the two arc marginals of \(f^\circ\) are \(d\), so the logarithms cancel. Equality \(D=0\) means \(a\) is constant, equivalently \(p=r\). This is [Turn 9, Theorem 3](dag_turn9_datg.md). Proving \(M\ge0\) on the pure minimum class would contradict \(M=-\epsilon-D\). The opposite implication from \(P\ge1\) alone is unavailable.

### Theorem 1. PROVED · Two conditional expectations

For all \(P\) set
\[
 Y=\epsilon R^{-1}+\mathbf1r^T,\qquad T=XY=\epsilon B^{-1}+p r^T .
\]
When \(\epsilon\ne0\), rank-one inversion gives \(T=\epsilon H\). Multiplication gives
\[
 \begin{split}
 Y\mathbf1&=\mathbf1,\quad RY=\epsilon I+\mathbf1r^T,\quad
 YR=\epsilon I+\mathbf1p^T,\\
 r^TR&=p^T,\qquad p^TY=r^T,\qquad
 \boxed{\pi^TY=r^T+\epsilon\pi^T}.                              \tag{2}
 \end{split}
\]
For example \(p^TR^{-1}=r^T\). The reversed formulas use \(A^T,r,p,\pi^\star\) in place of \(A,p,r,\pi\). If \(\epsilon\ne0\), \(Y-\epsilon I\) acts by \(P\) on constants and by \(\epsilon(R^{-1}-I)\) on the quotient. The simple Perron eigenvalue of \(R\) proves invertibility. Thus \(\pi^T=r^T(Y-\epsilon I)^{-1}\) in that regime.

On the pure minimum, \(T\) has margins \(p,r\) and \(U=\operatorname{diag}(r)R\) has margins \(r,p\). With \(a_i^\star=\pi_i/r_i\) (the same \(\pi\) here), the conditional means of the tail given the head are
\[
 {\mathbb E}_{T}[a_i\mid j]=1+\epsilon a_j^\star,\qquad
 {\mathbb E}_{U}[a_i^\star\mid j]=a_j.
\]
Normalize both couplings by \(P\). In particular, for every convex \(\phi\),
\[
 \sum_j r_j\phi(1+\epsilon a_j^\star)
       \le\sum_i p_i\phi(a_i)\le\sum_i r_i\phi(a_i^\star).
\]
This includes entropy with \(\phi(t)=t\log t\). For \(\chi_p=P\sum\pi_i^2/p_i-1\) and similarly \(\chi_r\), the exact quadratic costs are
\[
 \begin{split}
 \chi_p-\epsilon^2\chi_r
 &=P\sum_{ij}T_{ij}(a_i-1-\epsilon a_j^\star)^2,\\
 \chi_r-\chi_p&=P\sum_{ij}U_{ij}(a_i^\star-a_j)^2 .              \tag{3}
 \end{split}
\]
Expand conditional variance. The identities extend to signed \(T\), the first sign need not. The second needs only \(p,r>0\).

**PROVED · Inverse rectangles and short walks.** In the same notation,
\[
 q^2 T(O_i,I_j)=1-p_i-r_j+T_{ij}+\epsilon(qA_{ij}-[i=j]).       \tag{4}
\]
Indeed expand \((B-I)T(B-I)\) using \(BTB=\epsilon B+\mathbf1\mathbf1^T\). Also \(R^sY=\mathbf1r^T+\epsilon R^{s-1}\) for \(s\ge1\). For \(j\to i\) and \(1\le s\le q-1\), the entry \((R^s)_{ij}\) vanishes and \((R^sY)_{ij}=r_j\). Delete holds and append the return arc to prove the exclusion. Thus at a pure minimum each such row of \(R^s\) averages column \(j\) of \(Y\) to exactly \(r_j\) without using label \(j\). Equation (4) also retains the two endpoint marginals when a positive \(T\) is inserted between the two arc operators.

**BARRIER / KILLED · Singular endpoint.** At \(P=1\), \(Y=\mathbf1r^T\) has rank one. The last equation of (2) then holds for every probability on its left. In particular the proposed inverse formula cannot be used on the tight class. Even with \(\epsilon>0\), knowing two conditional means does not in this argument bound \(D\) above by \(P-1\).

### Theorem 2. PROVED · The two resolvents and the cost of imbalance

Let \(u=p/P,\ \mathscr T=X^{1/2}B X^{1/2},\ e=\sqrt u\) entrywise and \(Q_0=I-ee^T\). On \(\mathbb R e\oplus e^\perp\) write
\[
 \mathscr T=\begin{pmatrix}1&\alpha^T\\0&C\end{pmatrix},
 \qquad \alpha_i=\sqrt{u_i}\,b_i,\quad C=Q_0\mathscr T|_{e^\perp}.
\]
Here \(u^Tb=0\). The block formulas are
\[
 \begin{aligned}
 \sqrt P\,\pi^TX^{-1/2}&=(1,\alpha^T(I-C)^{-1}),\\
 \sqrt P\,(r/P)^TX^{-1/2}&=(1,-\alpha^TC^{-1}),\\
 qD&=\alpha^T(I-C)^{-1}\alpha .                               \tag{5}
 \end{aligned}
\]
The first two rows follow by solving the left stationary and left inverse systems respectively. To see the normalization directly, multiply \(\mathscr T\) on the left by the second row and obtain \(e^T\). In rational coordinates the identities read \((\pi-u)^T(I-R)=u^T\operatorname{diag}b,\ (r/P-u)^TR=-u^T\operatorname{diag}b\). Pair the first block row with \(\alpha\) for the last identity. These are different resolvents of the same compression.

The following bound quantifies strictness without diagonalizing \(C\).
\[
 qD\ \ge\ \sum_i\pi_i(1-p_i)\psi(\iota_i/o_i)
 \ \ge\ \frac12\sum_i\frac{\pi_i b_i^2}{\max(1-p_i,q\iota_i)}.     \tag{6}
\]
Reverse the stationary chain, writing \(S_{ij}=\pi_j R_{ji}/\pi_i,\ \eta_i=p_i/\pi_i\). Equation (1) is \(qD=\sum\pi_i S_{ij}\psi(\eta_j/\eta_i)\). A hold costs zero. Conditional on moving from \(i\), the mean ratio is \(q\iota_i/(1-p_i)\). Apply Jensen and integrate \(\psi'(t)=(t-1)/t\) to bound \(\psi(t)\ge(t-1)^2/(2\max(1,t))\). This lower bound quantifies the difficulty of the desired upper bound.

## 2. PROVED · A cycle expansion and an exact tensor balance

### Theorem 3. PROVED · Reweighting the cycle in a rooted tree

Put \(L_0=\operatorname{diag}o-AX=(I-R)/q\), let \(\tau_i\) be its principal cofactor at \(i\) and \(\tau=\sum\tau_i\). Let \(C\) run over unbased simple directed cycles counted up to rotation. For every vertex cost \(w\),
\[
 \boxed{\quad \tau\pi^Tw=
 \sum_C \det (L_0)_{V(G)\setminus C}\,
       \prod_{i\in C}p_i \sum_{i\in C}\frac{w_i}{o_i} .\quad}       \tag{7}
\]
The empty minor is one. In particular \(w=m\) gives the cycle sum of \(g_i/o_i-h\).

Expand each retained row of a principal minor as a sum of \(p_j(e_i-e_j)^T\) over arcs, restricting columns too. A functional cycle inside the retained set forces dependence. Every choice flowing to a deleted root contributes determinant one after stripping its weights, by ordering vertices by distance to the roots. Hence \(\tau_i>0\) sums all in-trees rooted at \(i\). The adjugate is \(\mathbf1(\tau_i)_i^T=\tau\mathbf1\pi^T\), since the right kernel consists of constants. For each tree add a marked arc out of the root with probability \(p_j/o_i\). The result is a connected functional graph with its unique cycle marked at one tail. Deleting that edge recovers the tree. Summing over marks proves (7). Multiplying each arc weight by \(q\) gives the usual \(I-R\) tree convention. Two integer-scalable checks are
\[
 \det(L_0+\mathbf1\mathbf1^T)=n\tau,\qquad
 \det(L_0+w\mathbf1^T)=n\tau\pi^Tw .
\]

**PROVED · Potentials.** A sufficient certificate for \(M\ge0\) is a nonnegative integer \(s\) and rational \(v\) with
\[
 (R^s m)_i/o_i+v_i-v_j\ge0\qquad(i\to j).                     \tag{8}
\]
Indeed \(\pi^TR^s=\pi^T\) and potentials sum to zero on cycles. Equivalently sum against \(f^\circ\). For fixed \(s\) this certificate exists exactly when there is no strictly negative cycle in these costs. Shortest distances from a new zero-cost source give \(v\) when all cycles have nonnegative cost. This is also applicable to the costs \(\sum_{a=0}^{t-1}V^a(m/o)\), whose \(d\)-average is \(tM\). The two kinds of smoothing have different invariant measures.

**BARRIER / KILLED · Individual raw cycle signs.** On the admissible control `nested` the cycle \(19,20,21,22,19\) costs \(-164/65233\) at \(s=0\), with labels starting at zero. There is also a negative raw cycle in the double wrap \(C_1(C_2(C))\), and that graph fails (8) at \(s=1\) too. The lab finds \(s=2\) certificates on all 26 admissible controls. For the jump sums the first passing horizons on those two graphs are 2 and 9 respectively, with horizon 1 on the other 24. All six forbidden controls have \(M<0\), making either certificate impossible there.

**PROVED · A stronger finite test using only one application of \(R\).** Define the scalar
\[
 {\cal A}(v)=\min_{\substack{0\le w\le qp\\\mathbf1^Tw=1}} w^Tv
    =\max_{\lambda\in\mathbb R}
       \left[\lambda-q\sum_i p_i(\lambda-v_i)_+\right].
\]
Every row of \(R\) is feasible, as is \(\pi^T\). For any \(\lambda\) bound the negative contributions to \(w^T(v-\lambda\mathbf1)\) using the caps. Fill the smallest \(v_i\) first up to each cap, stopping at total one. Taking the last used value as \(\lambda\) attains equality. In particular
\[
 \boxed{\ {\cal A}(Rm)\le\min_i(R^2m)_i\le M,\qquad
 r^TR^2m=p^TRm=P(P-1)-\frac1q\sum_i p_i b_i^2 .\ }             \tag{8a}
\]
For the average use \(r^TR=p^T,\ p^TR=p^T(I+\operatorname{diag}b)\) and \(p^Tb=0\). Thus the same two-step test bounds both the stationary deficit and a purely quadratic imbalance. On all 26 admissible controls \({\cal A}(Rm)\ge0\). The value is strictly positive on all 17 with \(P>1\), even though the raw minimum \({\cal A}(m)\) is negative on ten of them. On the double wrap \({\cal A}(Rm)\in[2027,2028]10^{-9}\). Each sign has a matching primal and dual certificate in the lab.

**PROVED · A substitution constraint on cycle tests.** Within the full strong positive class, a universal (8) for fixed \(s\) would in fact imply entrywise \(R^s m\ge0\). Replace any one vertex \(i\) by a directed \((q+1)\)-cycle with all original external incidences. Split \(p_i,r_i\) equally among its copies. The equations for both laws hold by the internal score \(1+q\), girth is preserved by projecting any external cycle to a closed walk, and the new cost is constant on each block with the original value. The new \(R\) acts on block-constant functions by the original \(R\). A negative entry at \(i\) therefore becomes a negative cycle in (8). The converse uses the zero potential. This equivalence uses a substitution-closed class and makes no such assertion on the prime subclass.

**OPEN.** The uniform choice \(s=2\) in (8), or the stronger sign \({\cal A}(Rm)\ge0\), would suffice. No general proof of either sign is obtained. Allowing unbounded \(s\) is not an independent proof, since for \(M>0\) primitive convergence already yields eventual entrywise positivity. There is an exact unrestricted potential test \(m+(I-R)v\ge0\) equivalent to \(M\ge0\), by solving the Poisson equation for the centered cost. It gives no automatic sign.

### Theorem 4. PROVED · Stationary transitive mass and unused gaps

Let \(\Delta\) comprise \(i\to j\to k\) with \(i\to k\), and \(\Gamma\) those with \(i,k\) gaps. For any three vectors \(u,v,w\), expand
\[
 (A^Tu)^T\operatorname{diag}(v)Aw
   =\sum_{\Delta}u_i v_j w_k+\sum_{\Gamma}u_i v_j w_k .
\]
Orientation rules out equal endpoints and triangle exclusion rules out reverse arcs. On forbidden inputs add the reverse term. Write \(f_p(S)\) for the sum of \(p_jp_k\) over unordered gap pairs in \(S\). For \(u=\pi,\ v=w=p\),
\[
 \begin{aligned}
 \sum_{\Delta\cup\Gamma}\pi_i p_j p_k&=\sum_i\pi_i o_i^2,\\
 \sum_{\Gamma}\pi_i p_j p_k
 &=\sum_i\pi_i\left(\frac{o_i^2+\sum_{j\in O_i}p_j^2}{2}
                                      + f_p(O_i)\right).        \tag{9}
 \end{aligned}
\]
The first line uses \(p_j(A^T\pi)_j=\pi_j o_j\). The transitive part at \(i\) is exactly the unordered adjacent mass in \(O_i\). Subtraction gives the second line. Both lines apply for all \(q\ge3\).

At three let \(a_{ij}'=p(O_i\cap O_j)\) and \(e_{ij}=p(F_i\setminus O_j)\) on arcs. Define
\[
 J_o=\sum_{i\to j} f^\circ_{ij}\psi(o_j/o_i),\quad
 U_\pi=\sum_{\Delta}\pi_i p_jp_k/o_i,\qquad
 E_\pi=\sum_{i\to j}\pi_i V_{ij}e_{ij}.
\]
Then
\[
 \boxed{M=E_\pi+J_o-U_\pi,\qquad
 E_\pi=\sum_i\sum_{k\in F_i}\pi_i p_k
       \left(1-\frac{p(O_i\cap I_k)}{o_i}\right).}              \tag{10}
\]
The summation in the last expression is over every root \(i\) and every \(k\in F_i\). Indeed \(g_i-o_i=e_{ij}-a'_{ij}+o_j-o_i\). Average with \(\pi_iV_{ij}\) and cancel the logarithms by stationarity of \(d\). The last expression counts the first steps that miss each gap. Thus the exact missing estimate is a payment of the normalized transitive mass by the unused gap capacity and the jump drift. Omitting \(J_o\) strengthens the target.

**PROVED · Higher tensors.** Run \(V\) from root \(i=i_0\) up to \(i_h\). For that path let \(L_i\) be the sum of the \(h+1\) out-row masses less their union mass, and \(e_i\) the mass outside the union and \(\{i\}\cup I_i\). No out-row meets the latter set, by girth. For any arc kernel \(W\) preserving \(d\), using \(W\) for the walk gives
\[
 M=\sum_i\pi_i{\mathbb E}_i(e_i-L_i)
       +\sum_{s=1}^{h}\sum_{ij}d_i(W^s)_{ij}\psi(o_j/o_i).       \tag{11}
\]
This follows by subtracting \(h o_i\) from the mass of the gaps and averaging the differences \(o_{i_s}-o_i\). Every drift in (11) is nonnegative and rational after summation. The support behind this formula also gives zero diagonal in \(BA^sB\) for \(1\le s\le q-2\), and zero on reverse arcs for \(1\le s\le q-3\), since lengths range from \(s\) to \(s+2\). There is no reverse exclusion for the full \(s=q-2\) range.

**OPEN.** Equations (9)–(11) isolate the exact threshold \(h\). They leave the comparison in (10), or its path version, unresolved.

## 3. PROVED · The Perron law and a conditional near-kernel constraint

Take \(n=qd+1,\ A\mathbf1=d\mathbf1,\ d\ge1\), now using \(d\) for the common degree. Put \(u=\mathbf1/n,\ c_i=d_i^--d,\ x=\pi-u\). Then
\[
 p=u,\quad R=B/n,\quad A^T\pi=d\pi,\quad
 (dI-A^T)x=c/n,\quad (I+qA^T)(r-u)=-qc/n .
\]
Hence
\[
 \boxed{\ M=-\pi^Tc/n,\quad R^T(r-\pi)=u-\pi,\quad
 2x^Tc=n\left(x^TL_Sx-\sum c_i x_i^2\right)\ },               \tag{12}
\]
where \(L_S=\operatorname{diag}(2d+c)-(A+A^T)\). Symmetrize the first resolvent to prove the energy identity. By (1), \(M<0\) iff \(c\ne0\). This last assertion also holds for strongly connected oriented graphs with short cycles and the same degree equations.

### Theorem 5. PROVED · Uniform stability of the stationary law

Suppose \(|c_i|\le t d,\ 0\le t\le1\) and the girth exceeds \(q\). Set
\[
 \eta=\frac{1}{4096(q+1)},\qquad \gamma=\eta^2/6 .
\]
Then \(L_S\ge\gamma d I\) on \(\mathbf1^\perp\). At three one may alternatively take \(\gamma=1-2t+1/d\) when positive. For either choice, if \(t<\gamma\),
\[
 \frac{(\gamma-t)\|c\|_2^2}{2(2+t)^2 n^2d}
 \ \le -M\le\
 \frac{2\|c\|_2^2}{(\gamma-t)n^2d},\qquad
 \max_i|n\pi_i-1|
 \le t+\frac{2t\sqrt{(1+t)(q+1)}}{\gamma-t}.                  \tag{13}
\]

**Proof.** Every nonempty set of size \(s\le n/2\) has a vertex of internal outdegree at most \(63d/64\). For \(q\ge6\) use [Kühn, Osthus and Piguet, Corollary 2.4, p. 3](https://arxiv.org/pdf/1110.5669#page=3). Their sufficient minimum outdegree for a cycle of length less than \(k=q+1\) in an oriented graph of order \(s\) is \(63s/(32k)\), at most \(63d/64\). For \(q=3\) use the internal average at most \((s-1)/2\). For \(q=4,5\) let the induced minimum be \(D_0>0\). Choose a vertex with at least \(D_0\) predecessors and start with \(D_0\) successors. Twice enlarge the reached set by all its successors. A current set of size \(a\) has a vertex with at most \((a-1)/2\) internal exits, giving new size at least \(D_0+(a+1)/2\). The final size is at least \((7D_0+3)/4\). These vertices avoid the root and its predecessors by girth, so \(s\ge(11D_0+7)/4\), sufficient for both cutoffs.

Peel \(m_0=\min(s,\lceil d/64\rceil)\) such vertices successively. After \(\ell\) previous deletions the chosen vertex sends at least \(d/64-\ell\) arcs outside the original set. Thus the number of crossing edges is at least
\[
 m_0\left(\frac{d}{64}-\frac{m_0-1}{2}\right)\ge\frac{m_0d}{128}
 \ge\eta d s .
\]
For the last inequality either \(m_0=s\) or \(m_0\ge d/64\) and \(s\le(q+1)d/2\). For nonnegative \(y\) supported on at most half the vertices, integrate the cut estimate over superlevel sets of \(y^2\). Then
\[
 \eta d\|y\|^2\le\sum_{i\to j}|y_i^2-y_j^2|
   \le (y^TL_Sy)^{1/2}(6d\|y\|^2)^{1/2}
\]
since the maximum undirected degree is at most \(3d\). Apply to the positive and negative parts after subtracting a median. Their energies sum to at most the original energy, while their squared norms sum to at least the squared norm of the mean-zero vector. This proves the stated gap. At three the complement has maximum degree at most \((1+t)d\) and Laplacian norm at most twice that. Subtract its Laplacian from the complete one.

By (12), \(x^Tc\ge n(\gamma-t)d\|x\|^2/2\), whence \(\|x\|\le2\|c\|/(n(\gamma-t)d)\). Also \(\|dI-A^T\|_2\le(2+t)d\) by the row and column norms. These two estimates give the bounds on \(-M=x^Tc/n\). Finally use \(d x_i=c_i/n+\sum_{j\in I_i}x_j\), Cauchy, \(\|c\|\le td\sqrt n\) and \(n/d\le q+1\). No limiting assumption enters the estimates.

**PROVED · Conditional consequence of [Turn 8, (15c)](dag_turn8_dagt.md).** For fixed \(q\), failure would give prime tight examples with \(\max|n\pi_i-1|<\rho\) and \(nr_i<a\) on more than \((1-\xi)n\) labels for arbitrarily prescribed positive \(\rho,a,\xi\). Choose the tolerance in (13) first. Hence on those examples
\[
 \tfrac12\|r-\pi\|_1\ge1-a-(1+\rho)\xi,\qquad
 \|R^T(r-\pi)\|_1\le\rho .                                     \tag{14}
\]
Indeed the majority has \(r\)-mass at most \(a\), and the complement has \(\pi\)-mass at most \((1+\rho)\xi\). Thus the large discrepancy would have to lie in a direction nearly annihilated by \(B^T/n\) in the stated norm. It cannot be inferred from a large deviation of the stationary probabilities.

**PROVED · Exact substitution check.** For a uniform lexicographic product of two strong tight graphs \(G,H\) of orders \(n,m\) at the same \(q\),
\[
 r_{G[H]}=r_G\otimes r_H,\qquad
 \pi_{G[H]}^T=\pi_G^T\otimes
 \left[(1-1/n)u_H^T(I-R_H/n)^{-1}\right].
\]
Indeed \(B_{G[H]}=I\otimes B_H+qA_G\otimes\mathbf1\mathbf1^T\). The left equation for \(r\) follows by multiplication. For \(\pi\), the block mass evolves by \(R_G\) and incoming mass from other blocks enters uniformly. This gives the displayed conditional law by solving the internal equation. It is a probability since \(R_H\mathbf1=\mathbf1\).

**OPEN.** The bound on the forward stationary law gives no lower bound here on the size of \(R^Tw\) for the specific vector \(w=r-\pi\). No contradiction to (14) has been established.

## 4. PROVED · Exact coalescence for arbitrary choices

Let \(\sigma(i)\in O_i\) be any deterministic selector. Put
\[
 T_i=\bigcup_{s=1}^h O_{\sigma^s i},\qquad
 \mu_i=p(O_i\cap T_i),\qquad
 L_i=\sum_{s=0}^h o_{\sigma^s i}-p(O_i\cup T_i).
\]
Write \(e_i=p(U_i)\) for the mass outside \(\{i\}\cup I_i\cup O_i\cup T_i\). Set \(E=\sum p_i e_i,\ L=\sum p_iL_i,\ U=\sum p_i\mu_i\), so \(L\ge U\) with equality at three. Let \(b_s=(\sigma^s)_*p,\ D_s=(\|b_s\|^2-\|p\|^2)/2,\ V_s=\|p-b_s\|^2/2\). Each \(D_s\) counts unordered distinct coalesced pairs with weights \(p_i p_k\).

### Theorem 6. PROVED · Exact overlap correction and randomized optimum

One has
\[
 \boxed{\quad qP(P-1)=q(E-L)-\sum_{s=1}^hD_s+\sum_{s=1}^hV_s .\quad}  \tag{15}
\]
For each \(i\), use \(P=p_i+\iota_i+\sum_{s=0}^h o_{\sigma^s i}-L_i+e_i\), multiply by \(qp_i\) and sum. The equalities \(q\sum p_i\iota_i=P-\|p\|^2\) and \(V_s-D_s=\|p\|^2-p^Tb_s\) give (15). For forbidden controls subtract another \(q\sum p_i p((O_i\cup T_i)\cap(\{i\}\cup I_i))\) on the right.

At three let the rows be sampled independently from probabilities \(\sigma_{ij}\) on \(O_i\). Write \(b=\sigma^Tp,\ v=\sum_i p_i^2(1-\sum_j\sigma_{ij}^2)\). Then
\[
 {\mathbb E}D_1=(\|b\|^2-\|p\|^2+v)/2,\qquad
 {\mathbb E}V_1=(\|p-b\|^2+v)/2 .
\]
These follow by adding the variances of the independent one-hot draws weighted by \(p_i\). Substitute in (15). With expected collisions and expected squared distance the objective is identically \(3P(P-1)\). With expected collisions and squared distance to the **mean** it is \(3P(P-1)-v/2\), maximized by any deterministic policy. With the formal norm difference for collisions and the mean in both norms it is again constant. Thus in all three interpretations the **maximum is exactly \(3P(P-1)\)**.

**BARRIER / KILLED.** The proposed policy optimization cannot prove the sign on its own. It can still simplify an independent lower bound for \(E\) or upper bound for \(L\). At higher \(q\) one must retain all repeated visits in \(L\), not only intersections of consecutive rows.

### Theorem 7. PROVED · Fiber inequalities with two distinct defect charges

Fix \(S=\sigma^{-1}(j)\). All \(i\in S\) have the same later union \(T_i=T\), disjoint from \(S\). Indeed reaching a member of \(S\) from \(j\) within \(h\) arcs would close a short cycle back to \(j\). Use
\[
 M_i=O_i\cap S,\quad m_i'=p(M_i),\quad G_i=p(F_i\cap S),\quad
 \lambda_i=p_i+q(m_i'+\mu_i).
\]
The exterior exits \(W_i=O_i\setminus(S\cup T)\) have mass \((1-\lambda_i)/q\). For \(k\in M_i\cup\{i\}\), \(W_k\subset W_i\cup(U_i\setminus S)\) since \(O_k\) avoids \(\{i\}\cup I_i\). Also \(p(U_i\cap S)=G_i\). Consequently
\[
 \boxed{\ q e_i=qG_i+\lambda_i-\lambda_k+
    q\,p\big((W_i\cup(U_i\setminus S))\setminus W_k\big).\ }       \tag{16}
\]
In particular one may minimize \(\lambda_k\) on \(M_i\cup\{i\}\). Writing \(D_{\rm gap},D_{\rm arc}\) for collisions in gaps and on adjacent pairs gives \(D_1=D_{\rm gap}+D_{\rm arc}\) and
\[
 qE-(q-1)D_1\ge
 (q+1)D_{\rm gap}-(q-1)D_{\rm arc}
      +\sum_i p_i(\lambda_i-\min_{k\in M_i\cup\{i\}}\lambda_k).
\]

**PROVED · Ordered fibers.** Now take any \(\ell\ge1\) and choose a longest outgoing edge at every vertex. Order each fiber by decreasing \(\ell_{ij}\), breaking ties consistently. Write \(b_i^-\) for the mass of earlier successors in \(S\), \(m_i^+\) for later successors' mass and \(G_i^-\) for earlier gaps' mass. If \(m_i^+>0\), let \(k(i)\) be the last such successor. Then
\[
 q(e_i-G_i^-)\ge
 \left[(q-1)m_i^++p_i+q\mu_i-q(b_{k(i)}^-+\mu_{k(i)})\right]_+ . \tag{17}
\]
With no later successor the right side is taken as zero. Indeed \(O_k\) avoids \(i,I_i\). From \(O_i\setminus T\) remove the later successors, and from \(U_i\) remove the earlier gaps. Any exit of \(k\) into either removed set goes backward in the fiber. The remaining possible exits in \(T\) have mass \(\mu_k\). Hence
\[
 o_k\le o_i-\mu_i-m_i^++e_i-G_i^-+b_k^-+\mu_k.
\]
Use \(p_k\le m_i^+\) and \(e_i\ge G_i^-\). Summing the signed version yields
\[
 \begin{aligned}
 qE-(q-1)D_1\ \ge\ &D_{\rm gap}-(q-1)\sum p_i b_i^-\\
 &+\sum_{i:m_i^+>0}p_i\{p_i+q\mu_i-q(b_{k(i)}^-+\mu_{k(i)})\}.
 \end{aligned}                                                  \tag{18}
\]
For defect-free lengths as in [Turn 9, §6](dag_turn9_datg.md) the backward and overlap masses vanish, recovering the needed inequality. At three, a backward arc \(i\to k\) in \(S\) incurs transitive defect \(\ell_{ik}+\ell_{kj}-\ell_{ij}\ge1\). A selected overlap \(i\to j\to k,\ i\to k\) incurs defect at least \(\ell_{jk}\). These two sets of triples are disjoint, since the former uses the selected edge as shortcut and the latter as first leg.

## 5. PROVED · From Hodge multipliers to actual overlap mass

Write \(\delta_{ijk}=\ell_{ij}+\ell_{jk}-\ell_{ik}\) on \(\Delta\), \(\partial[ijk]=[ij]+[jk]-[ik]\) and \({\cal E}_v=\sum_\Delta v_i p_jp_k[\delta_{ijk}]_+^2\). At a minimizer with \(\ell\ge1\), [Turn 9, Theorem 5](dag_turn9_datg.md) gives
\[
 t_{ijk}=v_i p_jp_k[\delta_{ijk}]_+,\quad
 C=\partial t\ge0,\quad (\ell-\mathbf1)^TC=0,\quad
 \sum C=\sum t={\cal E}_v .
\]
For any nonnegative \(t\), the outgoing and incoming sums of \(\partial t\) at \(j\) equal \(\beta_j=\sum_{i,k}t_{ijk}\), since the two contributions at the initial and terminal labels cancel in their respective sums. Thus \(\beta\) measures the middle labels, even when some individual boundary coefficients vanish.

**PROVED · Quantitative Hodge charges at three.** Take \(v=p\), any \(\ell\ge1\) and longest selectors. From (17)–(18) and the disjoint triple charges,
\[
 \sum_i p_i p_{\sigma(i)} b_i^-+
 \sum_{i\to j\to k\in\Delta,\ j=\sigma(i)}
           p_i p_jp_k\ell_{jk}^2\le {\cal E}_p(\ell).
\]
At a minimizer there is a second bound in the requested units,
\[
 \boxed{\quad L=U\le\sum_j\frac{\beta_j}{p_j}
      =\sum_{j\to k}\frac{C_{jk}}{p_j}.\quad}                   \tag{19}
\]
Indeed the middle-label sum divided by \(p_j\) contains at least \(p_i p_k\) for each selected overlap. In particular, although the raw squared energy weights each selected triple by another \(p_j\), its boundary supplies an exact reweighting. This is an **upper bound on the loss**. It supplies no automatic lower bound on the available surplus.

**BARRIER / KILLED · Uniqueness and extra credit.** The strictly concave dual in Turn 9 makes \(t\) unique. The minimizing cochain need not be unique. On \(C_7^{1,2}[C_4^7]\), \(p_i=1/28\). Give internal edges and step-one cross edges length 1, and all step-two cross edges any common length \(a\ge2\). Cross-only triples have defect \(2-a\). Exactly 448 triples containing one internal leg have defect 1. The other two legs have equal length. Each internal edge has 8 choices of an external head and 8 choices of an external tail. For each cross edge the contributions from an internal step before or after cancel its two shortcut contributions by internal regularity. Thus \(C\) is \(16/28^3\) on each internal edge and zero elsewhere. These are exact KKT certificates, giving \(\min{\cal E}_p=448/28^3=1/49\) for the entire ray. With smallest-label tie breaking, \(3L=3E-D_1+V_1=3/28\), \(3E=2D_1\). Neither a strictly positive extra credit in the net sign nor a requirement to pay the entire minimum energy in addition to the loss can hold. The double wrap also has \(0<3P(P-1)<\min{\cal E}_p\).

### Theorem 8. PROVED · A stationary circulation inside each out-neighborhood

There is a direct construction independent of the optimizing face. On \(O_i\) put \(\mu_{ij}=p(O_i\cap O_j)\). Choose a stationary probability \((y_{ij})_{j\in O_i}\) supported on a terminal class of the generator with rates \(A_{jk}p_k\) inside \(O_i\), allowing a singleton sink. This law satisfies
\[
 y_{ij}\mu_{ij}=p_j\sum_{k\in O_i\cap I_j} y_{ik}.
\]
Existence follows from a finite stochastic chain formed by adding holds after uniform scaling. For \(v_i>0\) take \(t_{ijk}=v_i y_{ij}p_k\) on \(\Delta\). For each root separately the first-leg and shortcut contributions cancel exactly by the displayed identity. What remains is its internal nonnegative circulation on second legs. Define
\[
 B_i'=\sum_{j\in O_i}y_{ij}\mu_{ij},\qquad
 N_i'=\sum_{j\in O_i}y_{ij}^2\mu_{ij}/p_j.
\]
The mass is \(\sum_i v_i B_i'\ge\sum_i v_i\min_j\mu_{ij}\), and
\[
 \min_{\ell\ge1}{\cal E}_v(\ell)
       \ge\sum_{i:N_i'>0}v_i(B_i')^2/N_i'.                     \tag{20}
\]
Scale each root's dual separately by \(B_i'/N_i'\) and use the quadratic dual in Turn 9, (21). The root triples have disjoint coordinates, so the penalties add. For \(v=\pi\), the occupancy satisfies the additional upper bound
\[
 \beta_j=\sum_{i\in I_j}\pi_i y_{ij}\mu_{ij}
 \le p_j\sum_{i\in I_j}\pi_i=d_j .
\]
At three,
\[
 M=\sum_{i,j}\pi_i y_{ij}\big(e_{ij}+o_j-o_i\big)-\sum_j\beta_j.  \tag{21}
\]
This follows from the same row identity as (10). In general \(y\) does not preserve \(d\), so its drift has no inferred sign. On the uniform tight class at three it vanishes. There \(\mu_{ij}\ge(c_i)_+/n\), since \(o_j=d/n,\ g_i=(d-c_i)/n\). Thus \(\sum\beta_j\ge\sum\pi_i(c_i)_+/n\) and \(\beta_j\le d\pi_j/n\). This locates an explicit circulation forced by any positive indegree excess.

## 6. PROVED · A robust bound for arbitrary fibers and a path dual

### Theorem 9. PROVED · Charging rising overlap within a fiber

Keep the notation of §4. Define \(C_0=\sum_i p_i\min(e_i,\mu_i)\). Use \(c=q/2\) on any admissible input, or \(c=q-1\) under the proper-subset test of a pure minimum. For every \(0<\alpha\le1\) put \(\gamma_0=2q/(2q+c)\). Then
\[
 \boxed{\ qE\ge\gamma_0\left[(c-\alpha)D_1
                   -\frac{qc}{\alpha}U+q C_0\right].\ }         \tag{22}
\]
No arc ordering or Hodge optimality is needed.

**Proof.** In \(S=\sigma^{-1}(j)\), fix \(i\in S\) and a nonempty \(Z\subset M_i\). There is \(k\in Z\) with
\[
 p_k+q p(O_k\cap Z)\le(q-c)p(Z).
\]
For \(c=q-1\) this is the proper-subset test, since \(i\notin Z\). Otherwise take a vertex with internal outgoing mass at most \((p(Z)-p_k)/2\), by averaging with weights \(p_k\) and orientation. The exits of \(k\) outside \(Z\) are confined to \(O_i\setminus(Z\cup T)\), the uncovered set, and \(O_k\cap T\). Thus
\[
 1\le(q-c)p(Z)+q(o_i-p(Z)-\mu_i+e_i+\mu_k),\quad
 q\max_{k\in Z}\mu_k\ge p_i+c p(Z)-q(e_i-\mu_i).               \tag{23}
\]
In this estimate the \(T\)-part must be charged even when the first two out-rows are disjoint.

Order \(M_i\) by increasing \(\mu_k\), and apply (23) to each prefix. Let
\[
 a_i=[c m_i'-q(e_i-\mu_i)_+]_+,\qquad Z_S=\sum_{k\in S}p_k\mu_k .
\]
The right rectangles with widths \(p_k\) and heights \(q\mu_k\) dominate the positive part of the affine function \(p_i+cx-q(e_i-\mu_i)_+\) on \(0\le x\le m_i'\). If \(a_i>0\), integrate over the last \(a_i/c\) units. This gives, also for \(a_i=0\),
\[
 qZ_S\ge(a_i^2+2p_i a_i)/(2c),\qquad
 a_i\le\sqrt{p_i^2+2qc Z_S}-p_i .
\]
The last function of \(p_i\) is convex on \([0,s]\), \(s=p(S)>0\). At zero it is at most \(\alpha s/2+qcZ_S/(\alpha s)\) by AM–GM. At \(s\) it is at most \(qcZ_S/s\le qcZ_S/(\alpha s)\). The chord thus bounds \(a_i\) by \(\alpha(s-p_i)/2+qcZ_S/(\alpha s)\). Summing with weights \(p_i\) costs at most \(\alpha D_1(S)+qc Z_S/\alpha\) in this fiber.

Now sum over fibers. The definition of \(a_i\) gives
\[
 qE\ge cD_{\rm arc}-\alpha D_1-qcU/\alpha+q C_0 .
\]
The other bound \(qE\ge2qD_{\rm gap}\) follows from \(e_i\ge G_i\). Combine with weights \(\gamma_0,1-\gamma_0\) to obtain (22).

**PROVED · Exact consequences.** For all \(q\), substitution in (15) leaves
\[
 qP(1-P)+\sum_{s=1}^h V_s+\gamma_0 q C_0
 \le qL+\frac{\gamma_0 qc}{\alpha}U
 +[h-\gamma_0(c-\alpha)]D_1+\sum_{s=2}^h(D_s-D_1).              \tag{24}
\]
At three choose \((c,\alpha)=(3/2,1/4)\) unconditionally or \((2,2/3)\) on a pure minimum. The first collision cost cancels exactly. The two conclusions are respectively
\[
 \begin{split}
 3P(1-P)+V_1+\tfrac{12}5 C_0&\le\tfrac{87}5 U,\\
 \boxed{3P(1-P)+V_1+\tfrac94 C_0&\le\tfrac{39}4 U.}             \tag{25}
 \end{split}
\]
In particular on a pure minimum every selector must have \(U\ge4P(1-P)/13\). Take a longest selector at a minimizer in (19) to get the same lower bound on \(\sum\beta_j/p_j\). Take a selector minimizing each overlap instead to obtain it for \(\sum_i p_i\min_{j\in O_i}\mu_{ij}\). By Theorem 8 there is then a nonnegative transitive-boundary circulation of total mass at least \(4P(1-P)/13\) using \(v=p\), even without division by the head masses. These are necessary conditions on an obstruction.

### Theorem 10. PROVED · An LP whose units agree with the overlap

At three minimize
\[
 {\cal H}=\min_{\ell\ge1}\sum_i p_i\max_{j\in O_i}
                     \sum_{k\in O_i\cap O_j}p_k[\delta_{ijk}]_+ .
\]
For any \(\ell\) a longest selector pays at least one unit of defect at every selected overlap. Thus its \(U\) is at most the value at \(\ell\). An exact dual is
\[
 {\cal H}=\max\left\{\sum_\Delta t_{ijk}\ :\
 \partial t\ge0,\quad 0\le t_{ijk}\le p_k y_{ij},\quad
 y_{ij}\ge0,\quad \sum_{j\in O_i}y_{ij}=p_i\right\}.             \tag{26}
\]
To verify this, introduce a nonnegative epigraph variable per triple above its signed defect and one root variable above each weighted row sum. The root multipliers are \(y\), triple multipliers are \(t\), and minimization over lengths gives the boundary constraint. The objective left over is \(\mathbf1^T\partial t=\sum t\). Finite linear programming duality applies since lengths one are feasible and the cost is bounded below. This also makes the root construction of Theorem 8 feasible after multiplying its probabilities by \(p_i\). In (26) the vertex occupation at \(j\) is at most \(o_j\sum_i y_{ij}\).

**PROVED · General \(q\).** For each root use all arc walks \(W=(i_0=i,\ldots,i_h)\). For \(0\le a<b\le h,\ k\in O_{i_a}\cap O_{i_b}\), let \(D_{Wabk}\) be the arc chain of the segment \(i_a,\ldots,i_b,k\) minus the shortcut \(i_a\to k\). Its coefficient sum is \(b-a\) and its boundary at vertices is zero. Replace the row cost by the maximum over \(W\) of
\[
 \sum_{a=0}^{h-1}\sum_{k\in O_{i_a}}p_k
       \max_{\substack{b>a\\k\in O_{i_b}}}
       [\langle\ell,D_{Wabk}\rangle]_+/(b-a)
\]
with empty maximum zero. On a longest orbit each occurrence of a head except its last contributes at least \(p_k\), since the first leg is at least the shortcut and the remaining \(b-a\) lengths are at least one. This bounds **all** of \(L\). The dual has nonnegative \(y_{iW}\) summing to \(p_i\) at each root and nonnegative \(t_{iWabk}\) satisfying
\[
 \sum_b (b-a)t_{iWabk}\le p_k y_{iW},\qquad
 \sum t_{iWabk} D_{Wabk}\ge0 .
\]
It maximizes \(\sum (b-a)t_{iWabk}\). The same epigraph proof uses the constraints \((b-a)s_{iWak}\ge\langle\ell,D_{Wabk}\rangle\). The resulting nonnegative arc vector is a circulation of exactly the dual mass. At \(q=3\) this is (26).

**OPEN.** The positive charges in (17), (19), (22) and (26) do not establish that the net loss in (15) is affordable. At larger \(q\) there is also a genuine later-coalescence term in (24). No numerical optimum of (26) is assumed here.

## 7. PROVED · Stationary and circulation tests for the Green forms

### Theorem 11. PROVED · Weighted A2 pays strictly more than the stationary deficit

Use [Turn 8, (16)–(19)](dag_turn8_dagt.md). Write \(G_p=\operatorname{diag}(g_i/p_i)\), \(Q_p=G_p-h(A+A^T)/2\). At \(x_i=\sqrt{p_i\pi_i}\) there is an exact comparison
\[
 \boxed{\quad x^TQ_p x=M-h J_{1/2},\qquad
 J_{1/2}=\sum_{i\to j}f^\circ_{ij}\psi(\sqrt{a_j/a_i}),
 \quad 0\le J_{1/2}\le D/2 .\quad}                             \tag{27}
\]
Indeed \(x_i x_j=f^\circ_{ij}\sqrt{a_j/a_i}\). Cancel the logarithms using the two marginals of \(f^\circ\). Finally \(\psi(t)-2\psi(\sqrt t)=(\sqrt t-1)^2\). Both bounds are strict for \(p\ne r\). In particular
\[
 Q_p\succeq0\quad\Longrightarrow\quad
 P-1\ge D+h J_{1/2}\quad\Longrightarrow\quad M\ge0 .
\]
At \(P=1\) positive semidefiniteness therefore forces balance. At a pure minimum this same explicit vector is a negative witness.

**PROVED · Gap paths give a sufficient SOS certificate.** Fix \(v_i>0\). At root \(i\), a neighbor \(j\in O_i\cup I_i\) asks for \(h p_j v_j/(2v_i)\). A gap \(k\) has budget \(p_k\). Allow \(j\in O_i\) to use \(k\) if \(j\) reaches \(k\) in 1 through \(q-2\) arcs. For \(j\in I_i\) use the reverse orientation. If these demands can be routed simultaneously at each root, then \(Q_p Xv\ge0\) by summing budgets. For \(x=Xv\) the identity
\[
 y^TQ_p y=\sum_{i\to j}\frac h2 x_i x_j(y_i/x_i-y_j/x_j)^2+
              \sum_i (Q_p x)_i y_i^2/x_i
\]
proves the sign. Feasibility is exactly the family of Hall inequalities for subsets of the combined neighbors, with their reachable gap unions. The single-direction expansion of [Turn 9, Theorem 2](dag_turn9_datg.md) does not control repeated use of a gap by the two sides. A failing cut for a given \(v\) concerns that vector and that allowed support only.

### Theorem 12. PROVED · Exact edge minimization for both forms

Let \(\delta=q(P-1),\ \xi=\mathbf1-B^Tp,\ \xi^\star=\mathbf1-Br\). In the rest of this section let \(m_0\) denote a positive vector of vertex masses, unrelated to the stationary cost \(m\). Orient the edges below as indicated. Use divergence equal to outgoing minus incoming, conductances \(c_e>0\) and Laplacian \(L_c\). Both forms have the representation
\[
 {\cal Q}_\delta(w)=\sum_{e=i\to j}c_e(w_i-w_j)^2+
     \sum_i(\delta m_{0,i}+b_{0,i})w_i^2,\qquad b_0=\operatorname{div}F_0 . \tag{28}
\]

* For \(q(Xw)^TQ_p Xw\) take \(m_0=p\) and the original arcs. For \(\phi_{ij}=q p_i p_j\), set \(c_{ij}=h\phi_{ij}/2,\ F_{0,ij}=q\phi_{ij}/2\). Then \(b_{0,i}=q p_i\xi_i/2\).
* For the two-sided form
  \[
  {\cal L}[u,v]=\sum_i r_i z_i^\star u_i^2+\sum_i p_i z_i v_i^2
                -2h\sum_{ij}r_i B_{ij}p_j u_i v_j,\qquad z^\star=(hI+qF)r ,
  \]
  use \(w=(u,v),\ m_0=(r,p)\) on two copies, with edges \(i_L\to j_R\) on the support of \(B\), including holds. Set
  \[
   c_{ij}=h r_i B_{ij}p_j,\qquad
   F_{0,ij}=B_{ij}(p_i p_j-r_i r_j)+\mathbf1_{\{i=j\}}(r_i-p_i).
  \]
  Then \(b_0=(r_i\xi_i^\star,p_i\xi_i)_i\) in block order.

For the first case expand the square and use \(q(o_i-\iota_i)=\xi_i\). For the second, \(r_iB_{ij}p_j\) has margins \(r,p\), and the row sum of \(F_0\) is \(p_i-r_i(Br)_i+r_i-p_i\). Its negative column sum is \(p_j(1-(B^Tp)_j)\). This proves (28) with the entire skew cost of the two-sided form included.

Both graphs of conductances are connected. Put \(\theta=-\lambda_{\min}(L_c+\operatorname{diag}b_0,\operatorname{diag}m_0)\ge0\), where nonnegativity follows from testing constants. Then
\[
 \boxed{\ \theta=\min_{y\in\mathbb R^E}\max_i
 \frac{(\operatorname{div}y)_i-b_{0,i}
       +\sum_{e\ni i}(\sqrt{c_e^2+y_e^2}-c_e)}{m_{0,i}}\ .\ }     \tag{29}
\]
In particular the exact sign is \(\delta\ge\theta\).

**Proof.** On each edge put diagonal entries \(\sqrt{c_e^2+y_e^2}\pm y_e\), plus at the tail, with off-diagonal \(-c_e\). This is positive semidefinite of rank one. If \(\delta\) dominates the displayed maximum then the remaining diagonal is nonnegative. Conversely the minimum generalized eigenvector \(x\) may be taken positive. Absolute values do not increase the quotient, and a zero propagates across adjacent edges in the eigen-equation. Use \(y_e=c_e(x_j/x_i-x_i/x_j)/2\). Each edge matrix now kills \(x\), and the eigen-equation makes every ratio equal \(\theta\). This proves exact attainment.

**PROVED · A rational sufficient test.** Subtract any signed circulation \(f\) from \(F_0\), leaving \(y=F_0-f\). A sufficient inequality is
\[
       \delta m_{0,i}\ge\sum_{e\ni i} y_e^2/(2c_e)
             \qquad\text{at every label}.                       \tag{30}
\]
Indeed \(\sqrt{c^2+y^2}-c\le y^2/(2c)\). The least total right side is
\[
 {\cal B}=b_0^TL_c^\dagger b_0
   =\min_{\operatorname{div}f=0}\sum_e(F_{0,e}-f_e)^2/c_e .
                                                                    \tag{31}
\]
Solve \(L_c v=b_0\) fixing one vertex to zero. Then \(y_e=c_e(v_i-v_j)\) has the correct divergence and is orthogonal to every circulation for \(\langle s,t\rangle=\sum s_e t_e/c_e\). This proves (31) and gives a rational minimizer for rational data. Minimizing the sum need not minimize the maximum in (29).

**PROVED · A two-sided bound using this projection.** Let \(\lambda>0\) be the first positive generalized eigenvalue of \(L_c\) with mass \(m_0\), and let \(k_\pm=\max_i(\pm b_{0,i}/m_{0,i})\). Then
\[
 \theta(\lambda+\theta-k_-)
 \le \frac{\lambda{\cal B}}{\sum_i m_{0,i}}
 \le \theta(\lambda+\theta+k_+).                              \tag{32}
\]
Restrict to the subspace of mass mean zero. There \(P_0=L_c+\operatorname{diag}(b_0+\theta m_0)\) is positive definite because its full kernel is the simple positive ground state. Simplicity follows by applying the edge factorization in (29) and connectivity. Taking the Schur complement along constants gives \(\theta\sum m_{0,i}=b_0^T(P_0|_\perp)^{-1}b_0\), in the sense of restricted quadratic forms and the functional \(w\mapsto b_0^Tw\). The analogous expression with \(L_c\) is \({\cal B}\). Since \(0\le\theta\le k_-\), the restricted \(P_0\) lies between \((1+(\theta-k_-)/\lambda)L_c\) and \((1+(\theta+k_+)/\lambda)L_c\). Invert the positive comparisons. When the lower factor is nonpositive the left inequality of (32) is immediate.

### PROVED · What the signed zeta flow can remove

For the original graph use \({\cal J}_{ij}=qA_{ij}(B^{-1})_{ji}\). In the bipartite graph use \({\cal J}^\square_{ij}=B_{ij}(B^{-1})_{ji}-[i=j]\). Both are signed circulations, by \(BB^{-1}=B^{-1}B=I\). The second completes the first by subtracting the common occupation on the holds. In the notation of (2), \(qT_{ji}-qr_i p_j=\epsilon{\cal J}_{ij}\) on arcs. Thus \(\epsilon{\cal J}\) is the signed difference from [Turn 9, (14)](dag_turn9_datg.md).

In the two respective inner products of (31) one has
\[
 \langle F_0,{\cal J}\rangle=\frac qh(n-\operatorname{tr}B^{-1}),\qquad
 \langle F_0,{\cal J}^\square\rangle=
 \frac1h\sum_i\frac{(r_i-p_i)((B^{-1})_{ii}-1)}{r_i p_i}.       \tag{33}
\]
The first follows from the occupation formula. In the second, the term \((p_i/r_i-r_j/p_j)/h\) is a gradient and vanishes against the circulation. For any nonzero circulation \(f\), subtracting \(\langle F_0,f\rangle f/\langle f,f\rangle\) removes exactly \(\langle F_0,f\rangle^2/\langle f,f\rangle\) from the squared norm. The same projection works for a Hodge boundary or the stationary flow, completed on holds for the bipartite case.

**BARRIER / KILLED · Universal routing for A2.** On Prime10 at \(q=3\), \(7\to3\) has only gaps \(0,1\) accessible for its demand at root 7. The reverse demand at root 3 has only gap 9. Therefore any positive routing vector would have to satisfy
\[
 p_3v_3\le2(p_0+p_1)v_7,\qquad p_7v_7\le2p_9v_3.
\]
The exact ratio \(4(p_0+p_1)p_9/(p_3p_7)=365692100/423984949<1\) contradicts their product. In units of \(1/462914\), the five weights \(p_0,p_1,p_3,p_7,p_9\) are \(38105,2984,20732,81803,8900\). The exact form is positive definite on this input. This kills the specified local path support as a necessary condition for the SOS. It does not contradict the one-sided theorem under the pure minimum hypotheses.

**PROVED · General certificate against all comparison vectors.** Multiply the routed demands by \(v_i\) at each root, so the capacity becomes \(p_k v_i\). Let \(\alpha_{ij}\ge0\) be prices on ordered neighboring pairs, and \(N_i(k)\) the neighbors that can use gap \(k\) at root \(i\). If, for every \(i\),
\[
 (h/2)p_i\sum_{j\sim i}\alpha_{ji}
 >\sum_{k\in F_i}p_k\max_{j\in N_i(k)}\alpha_{ij},               \tag{34}
\]
then no \(v>0\) can work. Empty maxima mean zero. Multiply by \(v_i\) and sum. The left side prices all demands and the right side bounds the price deliverable by all budgets, a contradiction. The lab certifies either actual flows or (34) on each admissible input.

**OPEN.** The signed projection helps the total energy, but does not always satisfy (30). Neither the required sign of \(\delta-\theta\) on all admissible graphs nor a contradiction on the pure minimum follows from these tests.

## 8. PROVED · Exact finite diagnostics

Run in this directory with

```bash
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn11_trackB_lab.py
```

Append `--certificates` to print rational stationary laws, potentials, witnesses, routing data, lengths and the Hodge boundary. The lab uses the 32 named inputs from [Turn 9](dag_turn9_datg_lab.py) without executing its main program. Labels are zero-based. All figures below are for the named finite inputs. The proofs are mathematical arguments with exact computational checks, without Lean formalization. No claim is based on a floating-point sign.

### PROVED · The seven requested minimizers

Here \(C\) is `base10[1<-S5]`. The metric is \(v=p\) and ties among longest exits use the smallest label. Every displayed integer is \(\lfloor 10^9 x\rfloor\) for the indicated quantity, including the exact differences computed before flooring. Thus an entry \(k\) denotes \([k,k+1)10^{-9}\). In the table \(S_0=3E-D_1+V_1,\ N=S_0-3L\) and \(B_0=\sum_j\beta_j/p_j\) at the optimum.

| Input | \(M\) | \(\min{\cal E}_p\) | \(3L\) | \(S_0\) | \(3E-2D_1\) | \(N\) | \(B_0\) |
|---|---:|---:|---:|---:|---:|---:|---:|
| Z31 | 240000000 | 34582048 | 148800000 | 1041600000 | 1041600000 | 892800000 | 864551222 |
| Mirror14 | 28073802 | 9581429 | 30462998 | 136658981 | 51929060 | 106195982 | 258045205 |
| Best14 | 26964181 | 0 | 0 | 93449053 | 75276421 | 93449053 | 0 |
| Prime10 | 32372471 | 7668803 | 14882172 | 146684350 | 57889163 | 131802177 | 135766692 |
| \(C\) | 109775521 | 601582 | 0 | 478615311 | 368784237 | 478615311 | 91221651 |
| \(C_1(C_2(C))\) | 154085 | 9445875 | 61090830 | 61559525 | 312404 | 468694 | 1034881501 |
| \(C_7^{1,2}[C_4^7]\) | 0 | 20408163 | 107142857 | 107142857 | 0 | 0 | 571428571 |

Each displayed zero in this table is exact. In particular for Z31 the selector is translation by 3, \(3L=93/625,\ S_0=651/625,\ N=558/625\). In all seven cases \(3E\ge2D_1\) at the selected minimizer. The last column shows why direct domination of \(3B_0\) by \(S_0\) cannot be inferred even when the actual overlap is fully covered.

**PROVED · Verification method.** For the quadratic programs, an explicit cochain or L-BFGS-B proposes a face. Integer elimination then solves the stationarity system on the face, using rational free coordinates if necessary. The lab recomputes every positive part, checks \(\ell\ge1,\ \partial t\ge0,\ (\ell-1)^T\partial t=0\) and equality of the energy and total boundary. These conditions suffice by convexity. It checks (15) on the seven selectors, a separate minimum-overlap selector on the 26 admissible inputs, and with the predecessor correction on the six short-cycle inputs. The independent-row variance identity is tested on the canonical jump policy at three. The proof of the optimum applies to every policy.

### PROVED · All 32 inputs

* Exactly 17 admissible inputs have \(M>0\), nine have \(M=0\), and all six forbidden inputs have \(M<0\). Those six are Marked13, the directed triangle, the intervals of orders \(8,29,59\) at widths \(3,10,20\) for \(q=3\), and order 8 at width 2 for \(q=4\). The last has no triangle, so a reverse two-path term alone would miss its short cycle.
* Each instance checks (1)–(6) in rational coordinates, including the signed continuation where necessary, the cofactor ratio for (7), all \(5^3\) tensor contractions using \(\pi,p,r,d^\circ,1/z\), the endpoint residuals, and the stationary identity for the jump drift. The square-root correction in (27) is enclosed by integer square roots at scale \(10^{40}\) when the laws differ. The cycle tests verify all potential differences or return a strictly negative directed cycle. At closed powers \(0,1,2\) the numbers passing are \(24,24,26\).
* Both \(Q_p\) and \({\cal L}\) are positive definite on the same 17, positive semidefinite with constants in the scaled kernel on the nine, and have negative witnesses on all six forbidden controls. A positive comparison vector with strictly positive residual proves definiteness by the diagonal SOS in §7. At a zero sign the constant vector and zero potential give the exact Dirichlet form. A negative sign is checked by direct rational evaluation. For forbidden Marked13, \(P=1\) and \(b_0\ne0\), so a sufficiently small step from constants along \(-b_0\) is strictly negative.
* For (30), the grounded least-energy residual passes on 17 admissible inputs for A2 and 19 for \({\cal L}\). Projection onto the signed zeta flow alone passes on 3 and 13. Projection onto the stationary circulation alone passes on 16 and 13. For all three tests the lab checks exact divergence, energy and projection identities, taking the zero projection when the proposed direction vanishes.
* The initial A2 comparison vector routes on 16 inputs. With freedom to choose the vector the exact count is **19 of 26**. The seven failures are Prime10, Mirror10, Mirror14, Shift10, `nested`, \(C_1(C_2(C))\), and `C6[C7,1,1,1,1,1]`. HiGHS proposes new comparison vectors or prices. Integer max flow with a matching cut certifies the positive cases, and rational inequalities (34) certify the failures for every vector. The six forbidden cases are already excluded by negative forms.

## 9. OPEN · The remaining problem

For a minimum strict failure, (1) forces a negative mean. Equation (8) would rule it out if one could construct the required potentials by graph structure. At three, (10) makes the equivalent payment precise, while (25) forces nonzero overlap in every selector and a boundary circulation of quantitatively bounded mass. Neither (19) nor the stronger optimization (26) bounds that mass from above by the available surplus. For the Green route the unproved inequality is \(\delta\ge\theta\) in (29), or even just the stationary special case of (27). The finite successes and the near-uniformity theorem (13) leave these signs open.


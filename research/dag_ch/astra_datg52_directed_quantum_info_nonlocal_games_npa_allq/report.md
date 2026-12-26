# Directed tests, quantum side information and the Caccetta–Häggkvist inequality

**Directed Algebraic and Topological Graph Theory · Pillar 52 · Every integer \(q\ge2\)**

## Abstract

Two uses of a directed arc in a two-player experiment give different answers. A referee who checks the other player's out-neighborhood score obtains the same value for all four correlation models. A referee who asks for the two ends of a directed homomorphism can separate classical from quantum strategies, even on strong prime graphs of girth greater than \(q\). We compute both experiments, including an exact classical loss of eight units in a family with perfect quantum play.

Three sufficient conditions for weighted Caccetta–Häggkvist (CH) come from inverse columns of synchronous correlations, binary subspace tests, and compression of a quantum entropy variational problem. The first permits an explicit quadratic error. The second has a classical obstruction even with shared randomness. The third allows the opponent to prepare coherent superpositions of successors while requiring equality of the entire average output state.

For a channel observed after \(q\) steps we realize the exceptional 63-line configuration inside a strong directed graph. At every block length the classical and assisted rates differ, whereas waiting another \(q\) steps removes the advantage. On tight intervals we determine both capacities at the same horizon. Finally we exhibit strong prime reversals with the same shadow and identical Holevo spectra for all ensembles of an oriented edge channel. A cyclic product of three output projections recovers the missing sign.

## 1. Conventions and two experiments

All digraphs are finite, nonempty and loopless. Tail rows mean \(A_{ij}=[i\to j]\). Write \(O_i,I_i\) for successors and predecessors, \(C_i=V\setminus\{i\}\), and \(\Delta\) for probabilities. In \(\mathrm{QFree}(q)\) there is no positive closed walk of length at most \(q\). Cutting at repetitions gives the equivalent cycle condition. Put
\[
 M=I+qA,\qquad v=v_q(D)=\max_{w\in\Delta}\min_i(Mw)_i
       =\min_{p\in\Delta}\max_j(M^\top p)_j.                         \tag{1}
\]
Indeed the convex hull of the columns misses the open orthant strictly above the first value. A separating normal must be nonnegative by unboundedness of the orthant. Normalize its sum to one to obtain \(p\). The converse is averaging. The same argument applies to any finite real payoff matrix. Weighted CH is \(v\le1\). Taking \(w\) uniform gives \(n\ge1+q\delta^+\), the contrapositive degree formulation of [LiteralAllQCH](../../../LeanCH/DATG/Core.lean). We use the binary game throughout.

Write \(I(n,d)\) for steps \(1,\ldots,d\) modulo \(n>qd\), and \(C_g=I(g,1)\) for \(g>q\). Positive sums of at most \(q\) steps exclude a return. In \(B[H_i]\) keep the internal arcs and join whole cells along the base arcs. A closed walk crossing cells projects, after deleting stationary steps, to a positive closed walk. Thus freeness is preserved. A module is a set whose members have identical incoming and outgoing relations with each outside vertex. Prime means that no proper module has size greater than one.

Here \(E_b\) denotes an independent cell of size \(b\), and a subscript on \(C\) used as a graph order denotes a cycle. The universal quantifiers in (1) matter. If a strict weighted failure exists, perturb and scale to positive integer weights \(a_i\) with \(\min_i(Ma)_i>\sum_i a_i\). Substitute \(I(qLa_i+1,La_i)\) at \(i\). The resulting free graph has order \(qL\sum_i a_i+n\) and minimum outdegree at least \(L\min_i(Ma)_i\), contradicting the universal literal inequality for large integer \(L\). Thus the two universal questions agree even though the order changes.

**Models.** Questions are \(i,j\), answers \(a,b\), with distribution \(P(a,b\mid i,j)\). Local play is shared randomness over deterministic tables. Finite quantum play uses projective measurements on two tensor factors in a unit state, commuting play uses two families of projections commuting across parties on a common Hilbert space, and nonsignaling means each marginal depends only on its own question. Denote the corresponding suprema by \(\omega_c,\omega_q,\omega_{qc},\omega_{ns}\), where the subscript on \(\omega_q\) denotes the quantum model. A synchronous strategy agrees almost surely on equal questions. Unless explicitly imposed, synchrony is a test and can fail.

We use the [Navascués–Pironio–Acín hierarchy](https://arxiv.org/abs/0803.4290) (NPA) with explicit nonnegativity of the probabilities. Index a positive semidefinite Gram matrix by words in projections \(A_{ia},B_{jb}\), including \(1\). Its entries are moments of \(s^*t\), equal on equal words modulo projectivity, within-question orthogonality, sums to identity and cross-party commutation, with all linear relations that fit the truncation. Normalize the empty moment to one. Level 1 takes single letters and \(1\), [\(1+AB\)](https://arxiv.org/abs/1403.4621) adds all \(A_{ia}B_{jb}\), and level \(k\) uses lengths through \(k\). The single-letter cross terms are \(P\). Actual word vectors give feasibility and summing a measurement gives nonsignaling. On the synchronous face the two vectors for the same event coincide since their squared distance is zero. Thus level 1 gives real vectors (take real parts of inner products)
\[
 \|u\|=1,\quad \sum_a x_{ia}=u,\quad x_{ia}\perp x_{ib}\ (a\ne b),
 \qquad \langle x_{ia},x_{jb}\rangle=P(a,b\mid i,j)\ge0.           \tag{2}
\]
In particular \(\tau_{ia}=\|x_{ia}\|^2=\langle u,x_{ia}\rangle\). Conversely such vectors give level 1 by duplication.

**The two games.** In \(\mathcal G_{\rm CH}\) the question law is adversarial. The players maximize the least expected payoff over ordered pairs, equivalently over all question laws. The acceptance probability for the answers is
\[
       [a=b]\,\frac{M_{ib}+M_{ja}}{2q}.                              \tag{3}
\]
In the directed homomorphism test \(\mathcal G_q(D\to H)\), ask equal questions to check agreement and send an arc \(i\to j\) in its given order to check \(a\to b\) in \(H\). We specify the weights or impose perfect synchrony and score arcs only. This is the directed version of the [graph homomorphism game](https://arxiv.org/abs/1212.1724). If \(H\) is \(q\)-free a deterministic perfect table excludes short cycles by mapping walks. For projections with \(P_{ia}P_{jb}=0\) on forbidden arc images, insert the resolutions of identity at intermediate vertices of a closed walk between two copies of \(P_{ia}\). Every surviving summand requires a return to \(a\) in \(H\), so a short walk would make every \(P_{ia}=0\). Bare nonsignaling has no such implication on oriented inputs. For a cycle target use uniform answers, equal on the diagonal and shifted by one along each arc, independently coupled elsewhere.

### Theorem 1. The score, its dual and its substitutions

At all the levels above and in all four models, the value of (3) is \(v/q\). This also holds on the synchronous face. For the same test applied to a tensor product of score matrices, normalized by the product of their entry bounds, the value multiplies. For substitutions the unnormalized answer is
\[
 v_q(B[H_i])=\operatorname{val}\bigl(\operatorname{diag}(v_q(H_i))+qA_B\bigr).
                                                                        \tag{4}
\]
On \(I(qd+1,d)\) it is one, and both laws of (1) are uniquely uniform. On \(C_g[H_i]\) with \(h_i=v_q(H_i)\le1\) it is \(1/\sum_i z_i\), where \(z_{i+1}=(1-h_i z_i)/q\) cyclically. Thus independent cells of equal size \(b\) give \((q+1/b)/g\), and arbitrary tight cells give \((q+1)/g\).

**Proof.** Both players can give the same shared sample from \(w\) in (1). For the upper bound use independent questions of law \(p\) from (1). Dropping the agreement factor can only increase the score. By nonsignaling Bob's marginal for fixed \(j\) sees the average column \(M^\top p\), and Alice's does likewise. This gives the upper bound and an explicit least favorable question law. For the tensor test, tensor the two optimal laws separately. Nonnegativity gives the product lower and upper inequalities for the tensor matrix. Here the referee checks one complete question string against the opposite answer string.

Condition on the cell masses \(t_i\) of \(w\). The minimum in cell \(i\) is at most \(h_i t_i+q(A_Bt)_i\), with all bounds attained simultaneously by inner optimal laws, including at zero mass. This proves (4). On the interval, all row and column sums are \(n\), so equality against the opposite uniform law forces a constant score. The determinant of \(M\) is \(1\bmod q\), giving uniqueness in both directions. In the cyclic recurrence each map contracts \([0,1/q]\) into itself with positive lower endpoint. The full turn has a unique fixed point by geometric convergence. The transpose equations have the same property with reverse traversal. Both solutions have the same sum by pairing either system with the other solution. Normalize them to get the stated value. \(\square\)

**Rigidity of the observable correlation.** Suppose the dual optimum has full support. In an optimal nonsignaling strategy each question pair must attain the value, and no disagreement of positive unmasked score is possible, since the upper bound uses a strictly positive product law. For each answer \(a\), call question \(i\) active if \(M_{ia}>0\). Whenever both questions are active, the two events of answering \(a\) coincide almost surely. Hence their marginal there is a single number \(z_a\). Every other marginal of \(a\) is at most \(z_a\), by pairing that question with an active question on the opposite side. Evaluating on \((i,i)\) gives \(Mz=v\mathbf1\). Pairing with the optimal dual gives
\(v=\sum_a z_a(M^\top p)_a\le v\sum_a z_a\).
When \(M\) has a strictly positive primal equalizer of mass one, invertibility forces \(z\) to be that law. Then the marginal bounds all bind by normalization. At level 1 equality of the two event probabilities and their joint probability implies equality of their Gram vectors. Pairing with an active question now identifies **all** vectors for a given answer. Thus the only optimal level-1 table in this case is the shared sample, even without a synchrony assumption. This applies to tight intervals. It identifies probabilities, with no uniqueness claim for unused Hilbert space factors.

**Certificates and proof degree.** In the projection algebra put \(L_{ij}\) equal to (3) summed against \(A_{ia}B_{jb}\), and \(b_a=v-(M^\top p)_a\). Then
\[
\begin{split}
 2v\,1-2q\sum_{ij}p_i p_j L_{ij}
 &=\sum_{ia}p_i b_a(A_{ia}+B_{ia})\\
 &\quad+\sum_{ij,a\ne b}p_i p_j(M_{ib}+M_{ja})
                          (A_{ia}B_{jb})^*(A_{ia}B_{jb}).          \tag{5}
\end{split}
\]
This follows by expansion since each cross product is a projection. Single projections also square to themselves. This is a direct noncommutative sum of squares, of word length two before squaring. It handles zero gap, where strict positivity versions of the [Helton–McCullough Positivstellensatz](https://mathweb.ucsd.edu/~helton/BILLSPAPERSscanned/HM04trans.pdf) need care. Level 1 uses the explicit probability inequalities for the second line. For a known matrix the commutative analogue is already linear. Summing the failure inequalities \(Mw\ge(1+\epsilon)\mathbf1\) against a feasible \(p\) and using \(\sum_j(1-(M^\top p)_j)w_j\ge0\) gives \(0\ge\epsilon\). In [Pillar 37](../astra_datg37_proof_complexity_sos_certification_barriers_allq/report.md) the adjacency itself can be unknown. Neither calculation supplies a low-degree polynomial choice of \(p(A)\) in that system.

**What higher levels certify.** In the algebra generated by the two projective measurement families modulo their relations, strict positivity in all commuting representations admits a finite sum of Hermitian squares. Here is the argument for this setting. Write \(\Sigma\) for the cone of such sums. For a word \(w=Pv\), \(1-w^*w=(1-v^*v)+v^*(1-P)v\) belongs to \(\Sigma\) by induction. Adding \((1\pm w)^*(1\pm w)\) shows \(2\pm(w+w^*)\in\Sigma\), and using \(iw\) handles imaginary parts. Thus \(1\) is an algebraic interior point in the Hermitian part. If \(F=F^*\notin\Sigma\), separation from the algebraic interior by Hahn–Banach gives a nonzero real functional nonnegative on \(\Sigma\) with \(L(F)\le0\). Indeed separate the open cone in the order-unit seminorm \(\inf\{r:r1\pm X\in\Sigma\}\), passing to the normed quotient. Interior points are stable under its null space and every cone point becomes interior on adding \(\epsilon\,1\). The bounds on words force \(L(1)>0\), so normalize it and extend complex linearly. The form \(L(s^*t)\) is positive semidefinite. After dividing out null vectors and completing, left multiplication by each projection is a contraction since \(L(v^*(1-P)v)\ge0\). This gives commuting measurements with unit vector \([1]\) evaluating \(F\) nonpositively, a contradiction.

Likewise the decreasing NPA optima for a fixed finite test converge to the commuting value. Each available word vector has norm at most one by the same projection induction, so all entries are bounded by one. Extract a diagonal subsequence of near-optimal moment tables over all finite word pairs. The limiting form has every required equality and positive finite principal submatrices. The same construction realizes it, retaining synchrony if imposed and retaining the limiting score by continuity (also for a minimum of finitely many scores). This reasoning gives no general finite exact degree and no identification with the finite tensor model. The finite collapses here come from specific inequalities.

## 2. A directed homomorphism value with quantum advantage

Use the two-vertex target with its single arc \(+\to-\), impose synchrony, and give the arcs nonnegative weights \(b_{ij}\) with equal incoming and outgoing totals at each vertex. Write \(B=\sum b_{ij}>0\). This target is acyclic. The balance requirement concerns the question distribution only. A strong input with an arc admits full support by summing the indicators of directed cycles covering its arcs.

### Theorem 2. Directed cuts and an exact composition rule

Let \(E(x)=\sum b_{ij}\langle x_i,x_j\rangle\). Then
\[
 \omega_c=\frac{1-\min_{\{\pm1\}} E/B}{4},\qquad
 \omega_q=\omega_{qc}=\omega_1=\frac{1-\min_{\|x_i\|=1} E/B}{4},
 \qquad \omega_{ns}=\tfrac12 .                                      \tag{6}
\]
All stronger NPA levels agree with level 1. On \(I(n,d)\), in particular \(n=qd+1\), take per-arc weights \(b_1=1,\ b_s=\epsilon=1/(2\sum_{s=1}^d s^2)\) for \(2\le s\le d\). With \(l=\lfloor n/2\rfloor\), the respective minimum energies divided by \(B\) are
\[
 \frac{\sum_s b_s(-1)^s(1-2s[n\ {\rm odd}]/n)}{\sum_s b_s},
 \qquad
 \frac{\sum_s b_s\cos(2\pi ls/n)}{\sum_s b_s}.                        \tag{7}
\]
For a cyclic join of independent cells use \(d=1,n=g\) in (7) when each base arc has unit total weight distributed by product probabilities on its two cells. In particular odd \(g\) gives strict classical–quantum separation.

For general substitutions take balanced internal weights and give base arc \(ij\) balanced total weight \(b_{ij}\) distributed as \(\mu_i\otimes\mu_j\) for fixed cell laws. Define \(F_i(r)\) to be the minimum **unnormalized** internal energy at barycenter norm \(r=\|\sum_x\mu_i(x)x_x\|\), with \(+\infty\) for infeasibility. In either minimum in (6) the answer before division by total weight is
\[
           \min_{z_i}\left[\sum_i F_i(\|z_i\|)
                       +\sum_{ij} b_{ij}\langle z_i,z_j\rangle\right]. \tag{8}
\]
Here \(z_i\) are scalars for classical play and vectors for quantum play. A prescribed norm of \(\sum_i t_i z_i\) computes the new profile for the cell mixture \(t\). Thus (8) iterates, including inhomogeneous children.

**Proof.** Put \(x_i=x_{i+}-x_{i-}\) in (2). The probability of \(+,-\) is \((1+\langle u,x_i-x_j\rangle-\langle x_i,x_j\rangle)/4\). Balance cancels the linear terms. Deterministic synchronous play gives signs. To realize any real Gram matrix in dimension \(h\), take \(G_s=Z^{\otimes(s-1)}\otimes X\otimes I^{\otimes(h-s)}\) with \(X\) the bit flip and \(Z=\operatorname{diag}(1,-1)\). These traceless involutions anticommute in pairs, so \(R_i=\sum_s x_{is}G_s\) squares to identity and normalized trace of \(R_iR_j\) is \(\langle x_i,x_j\rangle\). Measure \((1\pm R_i)/2\) and their transposes on the maximally entangled state \(\sum e_t\otimes e_t/\sqrt{2^h}\). Expanding gives normalized trace of the projection products. This realizes (6). Nonsignaling gives at most the average of the two required marginals, yielding \(1/2\) by balance. Uniform opposite signs on every arc attain this, with equal signs on the diagonal.

For signs let \(k\) count equal consecutive pairs. Alternating around the circle attains \(k_0=[n\ {\rm odd}]\), and other counts are at least \(k_0+2\) by parity. At spacing \(s\) at most \(sk\) terms depart from \((-1)^s\). For the alternating choice the count is exactly \(sk_0\). At odd spacings the possible improvement over that choice is at most \(2sk_0\), at even spacings at most \(2sk\). Hence for \(k>k_0\) the gain away from step one is less than \(k\), while the cost at step one is \(2(k-k_0)>k\). This proves the sign formula.

The symmetric quadratic form of the shifts has the Fourier vectors \((e^{2\pi i jt/n})_t\) as an orthogonal basis by the geometric sum. Its eigenvalues are \(\sum_s b_s\cos(2\pi js/n)\). As a polynomial in \(x=\cos\theta\) this is strictly increasing on \([-1,1]\), since \(|(\cos(s\theta))'/(\cos\theta)'|\le s^2\) by summing the geometric progression for \(\sin(s\theta)/\sin\theta\) and taking endpoint limits. Summing the least-eigenvalue bound over vector coordinates gives (7), attained by planar unit vectors of angles \(2\pi lt/n\). For odd \(g\) a minimizing sign vector would lie in the least eigenspace, so \(x_{i-1}+x_{i+1}=-2\cos(\pi/g)x_i\), impossible since the coefficient is strictly between \(-2\) and zero and the left side is even.

Cross energies depend only on the barycenters. Independent sign flips or rotations of the minimizing internal configurations realize every allowed direction of each \(z_i\), in a common enlarged Euclidean space. Minima exist by compactness of finite Gram matrices. This proves (8). For independent cells, drawing one representative independently from each cell gives the same energy in expectation, and constant cells attain the base minimum. \(\square\)

For arbitrary targets there is also a simple exact rule **with cell labels enforced**. Require answers to a question in \(H_i\) to lie in \(K_i\) of \(B[K_i]\). With total probability \(s_i\) of an internal test using its prescribed verifier, the value is \(1-\sum_i s_i(1-\omega(H_i\to K_i))\). Cross tests always pass, and one can tensor independent internal strategies (use separate randomness or couple marginals across cells for nonsignaling). This rule requires the label promise. The next two sections use unrestricted target answers.

**A mixed example.** Take \(C_g[C_h]\), unit internal weights, uniform cell laws and total weight \(\beta>0\) per base arc. Put \(\lambda_j=\cos(2\pi\lfloor j/2\rfloor/j)\). The internal vector profile is \(h[\lambda_h+(1-\lambda_h)r^2]\). Indeed the constant component has energy \(hr^2\), the centered component has squared norm \(h(1-r^2)\), and a scaled minimizing polygon in a perpendicular plane has zero sum and attains the spectral bound. Applying the same bound to the means gives vector minimum \(g\min(h\lambda_h,h+\beta\lambda_g)\), attained with all means zero or all unit. For signs, at feasible \(r\) the profile is \(h(2r-1)\) by isolating the minority signs. If \(h\) is even, fixing the signs of the means leaves a separately affine objective on \([0,1]^g\) with both endpoints feasible. With \(0<k<g\) active cells the best external energy is \(-\beta(k-1)\) by a contiguous alternating path, and with \(k=g\) it is \(-\beta(g-2[g\text{ odd}])\). Comparing endpoints gives \(g\min(-h,h-\beta)\) for even \(g\), and \(\min(-gh,(g-2)(h-\beta))\) for odd \(g\).

## 3. Transport by a synchronous correlation

### Theorem 3. Inverse columns and a quadratic error bound

Take a perfect level-1 homomorphism, meaning (2) with zero inner products on forbidden arc images. Let \(p\) be a dual law on \(H\) of cost \(b=\max_a (M_H^\top p)_a\). If for every \(a\) of positive \(p_a\) there are \(\lambda_{ia}\ge0\) with
\[
                \sum_i\lambda_{ia}x_{ia}=u,                         \tag{9}
\]
then \(v_q(D)\le b\). In particular \(b\le1\) certifies weighted CH. More generally let \(c_{ia}\ge0,\ R_a=\sum_i c_{ia}x_{ia}\), with \(\sum_a\langle u,R_a\rangle=1\). Put
\[
 T_b=R_b+q\sum_{a\to b}R_a,\quad \alpha_b=\langle u,T_b\rangle,\quad
 Z_b=T_b-\alpha_b u,\qquad \delta^2=\sum_b\|Z_b-\overline Z\|^2,    \tag{10}
\]
where the bar is the unweighted mean and the index in each sum on the target runs over its labels. A dual law has cost at most
\[
 L=\max_{\tau\in\Delta_H}\left(\alpha\cdot\tau+\delta\sqrt{1-\|\tau\|^2}\right).
 \quad L\le1\ \Longleftrightarrow\
 \exists s\ge0:\ s^2\delta^2+\sum_b(1-s(1-\alpha_b))_+^2\le1
 \quad(\delta>0,\ \max\alpha\le1).                                 \tag{11}
\]
For \(\delta=0\) use \(L=\max\alpha\). Strict inequality in the quadratic test gives \(L<1\).

**Proof.** Take \(y_i=\sum_a c_{ia}\tau_{ia}\), a probability. For fixed \(j\) expand \(\tau_{ia}=\sum_b\langle x_{ia},x_{jb}\rangle\). In contributing rows of \(M_D\), nonzero terms require matching labels for \(i=j\) and target arcs for \(i\to j\). Adding other nonnegative terms gives
\[
             (M_D^\top y)_j\le\sum_b\langle x_{jb},T_b\rangle .       \tag{12}
\]
With \(c_{ia}=p_a\lambda_{ia}\), zero on unused columns, (9) gives \(R_a=p_a u\), proving the first assertion. Equality at \(j\) holds precisely when every answer of positive marginal there is tight for \(p\) and all extra terms in (12) vanish.

In general put \(\tau_b=\tau_{jb}\). The vectors \(x_{jb}-\tau_b u\) sum to zero and their squared norms sum to \(1-\sum_b\tau_b^2\). Subtract \(\overline Z\) and apply Cauchy–Schwarz. With \(d_b=1-\alpha_b\ge0\), the condition \(L\le1\) says every point of the convex hull of \((e_b,d_b/\delta)\) has norm at least one. Its nearest point, normalized, separates that hull from the open unit ball by first variation along each segment. Conversely a normal of norm at most one scoring at least one on all vertices suffices. Its last coordinate can be nonnegative, say \(s\delta\). The least squared norm of the other coordinates is \(\sum_b(1-s d_b)_+^2\). A normal of norm less than one gives strict separation. This proves (11). For rational data split at the positive \(1/d_b\) and test endpoints and stationary points on each quadratic piece. \(\square\)

No adjacency intertwining as in [Pillar 17](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md) is needed. For a deterministic surjection choose one representative per target. For projectors (9) asks for a resolution of identity separately for each target answer.

## 4. A prime directed separation with an exact loss

### Theorem 4. A phase construction

There are strong prime \(q\)-free \(D,H\), with \(D\) irregular and nonnormal, such that the full homomorphism test below has total weight \(W\) and
\[
 \omega_c=1-8/W,\qquad \omega_q=\omega_{qc}=\omega_{ns}=\omega_1=1,
 \qquad v_q(D)\le\frac{3+3q}{8m}<1,\quad m=\lceil(3q+1)/4\rceil .    \tag{13}
\]
The uniform dual on \(D\) fails at one. The game formulas and bound also hold on the undeformed core with its own \(W\). There is no classical homomorphism even without (9).

**Proof.** Use nine signs in a square with row products \(+1\), column products \(+1,+1,-1\). The six contexts are the rows and columns. In \(G\) join two of the 24 assignments valid within individual contexts if they disagree on a common cell. Each context is a \(K_4\), and each vertex has two neighbors in each of three transverse contexts. Thus \(G\) is connected and 9-regular. An independent set meets at most five contexts since a consistent full assignment contradicts multiplication of the signs.

For connected undirected \(F\) use vertices \((r,x)\) with phases modulo \(m\). Send phase zero to phase one along both orientations of \(F\), and each other phase to the next by the identity matching. Call this \(T(F)\). Use \(T(G)\) as core and \(H=T(K_4)\). Fix \(x_*\) in the first row context and a neighbor \(y_*\). Add 31 copies of \((0,x_*)\) with the same matching predecessor. Give them different proper subsets of its successors all containing \((1,y_*)\), for example masks 0 through 30 on the other eight neighbors. Retain all old arcs.

A closed walk takes a multiple of \(m\) steps, and a single turn is impossible since the phase-zero transition changes the underlying vertex, also for a copy. Thus girth is at least \(2m>q\). Whole turns implement walks of \(F\), and the copies can be entered and left, giving strength. Any proper nonempty module has an external predecessor by strength, hence lies in one phase and is independent. It must consist of identical rows and columns. Every phase has an injective matching on at least one side except for the repeated predecessor at phase zero, where the successor sets distinguish all copies. This proves primeness. At \((1,y_*)\) indegree is 40 and outdegree one, so the diagonals of \(A^\top A\) and \(AA^\top\) disagree and \(1+40q>24m+31\).

Use the real two-qubit magic square
\[
 \begin{pmatrix}
 X\otimes I&I\otimes X&X\otimes X\\
 I\otimes Z&Z\otimes I&Z\otimes Z\\
 X\otimes Z&Z\otimes X&-(XZ)\otimes(XZ)
 \end{pmatrix}.                                                     \tag{14}
\]
The relations \(X^2=Z^2=I,\ XZ=-ZX\) give commuting entries in each context with the prescribed products. For its first two entries \(U,V\), the projector \((I+sU)(I+tV)/4\) has trace one since \(U,V,UV\) are traceless. It gives the joint assignment with first signs \(s,t\). For a color \(c=(s,t)\in\{\pm1\}^2\) multiply the assignment at cell \((i,j)\) by entry \(i+j\bmod3\) of \((s,t,st)\), indexing from zero. In each context these masks run through all even sign changes. Let \(P_{xc}\) be the projector of the changed assignment. The four colors form a measurement. At fixed color conflicting assignments remain in opposite eigenspaces of a common observable, so their projections have zero product. Also \(\sum_xP_{xc}=6I\).

Keep the phase, duplicate the measurement at copies and use transposes on the opposite side as in Theorem 2. This wins every test. For (9) use \(1/6\) on matching phases, dividing it equally among the 32 versions of \(x_*\) at phase zero. On \(H\) put mass \((1,3,2,\ldots,2)/(8m)\) per color by phase. Column loads are at most \((3+3q)/(8m)\) since phase one receives the threefold join from phase zero and all others receive one matching. Apply Theorem 3.

Give each diagonal and each arc outside the phase-zero transition weight nine, each remaining arc weight one. Thus \(W=432m\) on the core and \(432m+664\) with the indicated masks. Indeed each copy adds two heavy tests and one plus its mask population in light tests, and the masks have total population \(5\cdot16-5=75\). For a deterministic pair losing less than eight, agreement and all heavy arcs hold. On the core the matching chain from phase one to zero for each \(x\) forces a common shift of its phase labels. If shifts differ, both orientations of every edge across a nonconstant shift cut fail. Such a cut has size at least four. Two split context cliques give six edges. A single split of type \(2+2\) gives four, and a split of type \(1+3\) adds at least two transverse edges to the three internal ones. With no split, adjacent contexts across the cut contribute eight edges.

For one common nonzero shift the chain contains exactly one target color change. Write \(a_x,b_x\) for endpoint colors at phases zero and one, so \(a_x\ne b_x\). Light tests require \(a_x=b_y\) on oriented edges. For any three distinct vertices \(x,y,z\) in a context the arcs \(x\to y,z\to y,z\to x\) cannot all pass since they would give \(a_x=b_x\). Interchanging \(y,z\) gives three disjoint tests, hence at least twelve losses over six contexts. At zero shift a single color is assigned to each \(x\). Deleting one endpoint per monochromatic edge leaves at most \(4\cdot5\) vertices, so at least four conflicts or eight losses are necessary.

To attain eight, start with all signs positive except for the last cell in the last column context only. Give each of the four masked versions in each context its mask color. Only that one cell disagrees across contexts for each color. No copy in the first row adds a loss. Randomization cannot improve the deterministic optimum.

Finally the CH certificate survives nonzero errors in (9). Start with \(c=p\lambda\), add \(\epsilon=1/(96m)\) to each supported coefficient of one other first-row vertex at phase zero and subtract it at another. The smaller coefficient remains positive. For each color the change in \(R\) is \(\epsilon\) times a difference of orthogonal rank-one projections, of normalized squared norm \(1/2\) before scaling. The four differences sum to zero and are traceless. The changes in \(T\) occur in phases zero and one with factors \(1,-q\). Thus \(\alpha\) is unchanged and \(\delta^2=2(1+q^2)\epsilon^2\). With \(b=(3+3q)/(8m)\), taking \(s=1/(1-b)\) in (11) gives \(\delta^2/(1-b)^2<1\) since \(8m-3-3q\ge3q-1\). \(\square\)

The separation concerns homomorphisms to this specified target. The final law in (12) is always scalar.

## 5. Binary tests for predecessor spaces

### Theorem 5. A level-1 certificate with no local realization

Use binary synchronous questions \(X_i,F_j\) for vertices and columns, with yes vectors \(x_i,f_j\) in (2). Suppose for \(d,k,c_i>0\) that
\[
 \|x_i\|^2=1/d,\qquad \|f_j\|^2\le k/d,\qquad
 \sum_i c_i x_i=u,\qquad
 \langle x_i,u-f_j\rangle=0\quad(i\in I_j\cup\{j\}).                 \tag{15}
\]
Then
\[
                v_q(D)\le \frac{qk-(q-1)\min_i c_i}{d}.             \tag{16}
\]
For \(k=2,d=2q+1\) there are strong prime nonnormal examples passing (15) by real projections while failing it for every local correlation with the same coefficients. Their uniform dual fails.

**Proof.** Pair the identity in (15) with \(u\) to obtain \(\sum c_i=d\), and with \(f_j\) to obtain \(\sum_{i\in I_j\cup\{j\}}c_i\le k\) by nonnegativity. Use \(p_i=c_i/d\). In (16) the exact column slack is
\([q(k-\sum_{i\in I_j\cup\{j\}}c_i)+(q-1)(c_j-\min_i c_i)]/d\).
The vector equation is imposed by setting its squared error to zero, linear in level-1 moments.

Take roots \(r_e\) indexed by the edges of \(K_{d+1}\). For each triangle \(U\) and marked edge \(e\subset U\) make a private chain of \(q\) vertices. All three roots indexed by edges of \(U\) point to its first vertex, the chain runs forward, and its last vertex points to \(r_e\). Write \(N=\binom{d+1}{2}(1+q(d-1))\) for the order so far. Replace one last vertex by a path of \(N+1\) vertices all pointing to the same root, with the old incoming arc entering the first. Every root-to-root passage takes at least \(q+1\) steps. Incident edges can be followed in either order, giving strength. A proper nontrivial module needs both an outside predecessor and an outside successor. In a root row no two first vertices have a common successor. In a two-element path row the next path vertex and the root have no common successor either. All other rows are singletons. This proves primeness. The marked root has indegree \(N+d-1\) and outdegree \(3(d-1)\), proving nonnormality and failure of the uniform bound on \(2N\) vertices.

In \(\mathbf1^\perp\subset\mathbb R^{d+1}\) let \(P_{ab}\) project on \(e_a-e_b\). Give each root and each marked chain its edge projection. Take \(F_j\) to be the triangle plane at a first vertex and its edge line elsewhere. These spaces contain the required rays. With \(\epsilon=1/(4d^2)\), assign
\[
 c_{\rm root}=\frac{2(1-\epsilon)}{d+1},\qquad
 c_{\rm chain}=\frac{2\epsilon}{(d+1)q(d-1)},                        \tag{17}
\]
splitting the replaced weight equally. Each edge has total weight \(2/(d+1)\), and \(2\sum_e P_e=(d+1)I-J\) entrywise. Thus (15) holds with normalized trace and the maximally entangled realization. The triangle plane projection is \(2/3\) times its three edge projections summed.

For a local synchronous strategy, yes events are indicators on one probability space. The vector equation forces their weighted sum to be one almost surely, since its squared error has expectation zero. Write \(h=(d+1)/2\). Nonroots have total weight \(d\epsilon\), and \((h-1)c_{\rm root}+d\epsilon<1<(h+1)c_{\rm root}\). Each sample selects exactly \(h\) roots. Their edges touch at least \(h(d-1)-\binom h2=3(d^2-1)/8\) triangles, by subtracting at most one overlap per pair. For one prescribed mark per triangle its first test must say yes whenever touched. The expected number of yes answers is at most \(2\binom{d+1}3/d=(d^2-1)/3\), a contradiction. \(\square\)

A second elementary comparison concerns the symmetric Rayleigh bound \(v\le\max_{w\in\Delta}w^\top M w\le\lambda_{\max}((M+M^\top)/2)\). On any arc equal endpoint mass gives \((2+q)/4\), which exceeds one for \(q>2\) and misses strictness at the endpoint. The normalized constant-vector Rayleigh quotient of the symmetric matrix is \(1+q|E|/n>1\). These comparisons concern the indicated tests only. No sufficient criterion can outperform solving (1) itself on a fixed graph.

## 6. Directed walks and assisted zero-error transmission

For sinkless \(D\) write \(S_i(k)\) for the endpoints after **exactly** \(k\) steps, \(k\ge1\). The channel \(\mathcal N_{D,k}\) measures the input vertex and emits the uniform diagonal state on \(S_i(k)\). This need not be the \(k\)-fold iterate of the one-step uniform channel. Write \(i\sim j\) if the supports intersect, including equality. This confusability relation is necessarily symmetric even though computing it uses the direction. It differs from both the shadow in [Pillar 17](../astra_datg17_quantum_digraphs_noncommutative_allq/report.md) and one-way word comparison in [Pillar 48](../astra_datg48_directed_coloring_dichromatic_sperner_netcoding_allq/report.md).

At length \(t\), inputs are words confusable in every coordinate. A classical code is a pairwise nonconfusable set. Assisted messages \(a\) have positive semidefinite receiver states \(R_{ax}\) indexed by words with
\[
       \sum_x R_{ax}=\rho,\quad \operatorname{tr}\rho=1,\qquad
       R_{ax}R_{by}=0\quad(a\ne b,\ x\sim y).                        \tag{18}
\]
Indeed the average receiver state cannot depend on the message and perfectly distinguishable conditional states have orthogonal ranges. For the latter, a decoding effect must be identity on the accepted range and zero on rejected ranges by positivity. Conversely purify \(\rho\) in its eigenbasis and measure the transposes of \(\rho^{-1/2}R_{ax}\rho^{-1/2}\) on its support. Expansion gives the required states, and the receiver measures their message subspaces for the observed output. Denote the supremum over \(t\) of the \(t\)-th roots of the respective message numbers by \(\Theta_k,\Theta_{{\rm EA},k}\), omitting \(k\) for one step. Concatenation gives the same limiting rates by repeating any fixed block and padding a remainder.

**Three bounds.** A fitting matrix over any field has nonzero diagonal and zeros on nonconfusable pairs. Its rank bounds \(\Theta_k\) by tensoring and restricting to a diagonal submatrix on a code (Haemers). For the Lovász bound take unit vectors \(u_x\) perpendicular on nonconfusable pairs, and a unit handle \(c\) with \(|\langle c,u_x\rangle|^2\ge1/T\). Then \(\Theta_{{\rm EA},k}\le\vartheta\le T\), where \(\vartheta\) is the infimum of \(T\). To see the [assisted bound](https://arxiv.org/abs/1002.2488), rephase to make the handle overlaps positive. The vectors \(\sum_x u_x\otimes R_{ax}\) in the tensor product with Hilbert–Schmidt space are mutually orthogonal by (18). Their squared norms are at most \(\operatorname{tr}\rho^2\) by nonnegativity of traces of products, and their overlaps with \(c\otimes\rho\) are at least \(\operatorname{tr}\rho^2/\sqrt T\). Summing squared normalized overlaps proves the bound. Tensor the vectors for powers.

Finally a fractional clique cover of weight \(T\) gives such vectors. Index coordinates by cliques, take handle entries \(\sqrt{w_C/T}\), and normalize the restriction of \((\sqrt{w_C})_C\) to the cliques containing each input. Coverage at least one suffices. Each fixed output defines a clique of possible inputs. In particular for any output probability \(w\),
\[
 \Theta_{{\rm EA},k}\le 1/\min_i w(S_i(k)),                          \tag{19}
\]
with a zero minimum interpreted as infinity.

### Theorem 6. A timed channel with exact capacities

On \(I(n,d)\) put \(b=\min(n,1+k(d-1))\). The one-use classical and assisted numbers are both \(\lfloor n/b\rfloor\), with both capacities \(n/b\) if \(b\mid n\), and one if \(2b>n\). In particular on \(I(qd+1,d)\) at horizon \(q\) both capacities are \(n\) for \(d=1\) and one otherwise.

For every \(q\) there is a strong \(q\)-free graph with \(m=2q\) phases. For any \(k\) let \(m_j\) count phases \(0\le i<m\) according to \(j=\min(2,\lfloor(i+k)/q\rfloor-\lfloor i/q\rfloor)\). Then
\[
 \Theta_k=945m_0+7m_1+m_2,\qquad
 \Theta_{{\rm EA},k}=\vartheta=945m_0+9m_1+m_2.                     \tag{20}
\]
The length-\(t\) optima are exactly the \(t\)-th powers. In particular the pair is \((7m,9m)\) at \(q\) and \((m,m)\) at \(2q\).

**Proof.** The interval endpoints are consecutive from \(i+k\) through \(i+kd\), since sums of integer intervals fill the sum interval. Pack consecutive disjoint blocks of length \(b\), and apply (19) with uniform output. If every two supports intersect, this remains true for words and gives the complete-clique bound one. At \(k=q,\ d\ge2\), the untruncated double length exceeds \(n\) by \(q(d-2)+1\). This proves the first claims without rounding an asymptotic rate.

The separation uses the \(E_7\) example of [Leung, Mančinska, Matthews, Ozols and Roy](https://arxiv.org/abs/1009.1195). We give the finite geometry explicitly to prove the timed realization. Use the even subsets of eight coordinates modulo complements, with symmetric difference and form \([a,b]=|a\cap b|\bmod2\). This is a six-dimensional symplectic space over \(\mathbb F_2\). Indeed the even hyperplane has radical precisely the all-ones line, and the form is alternating there. Let \(G\) join distinct nonzero classes with zero pairing. Represent the 28 pair classes by \(2(e_i-e_j)\) and the 35 four-set classes by signs positive on the set and negative off it. All are lines in \(\mathbf1^\perp\) with squared length eight for these representatives. Two different lines are orthogonal exactly on edges. For two pairs this means disjointness, for a pair and signs it means equal signs on the pair, and two four-sets have dot product \(4|a\cap b|-8\).

The fitting matrix \(1+[a,b]\) over \(\mathbb F_2\) has rank at most seven. The seven pairs through a fixed coordinate are independent in \(G\). There are nine disjoint orthogonal bases. To construct them take symplectic basis lists \(A=(12,45,1237)\), \(B=(23,56,1238)\), writing subsets by concatenation. Within-list pairings vanish and cross pairings give the identity. In \(K=\mathbb F_2[s]/(s^3+s+1)\) (the cubic has no root), set \(e=(1,s,s^2)\), \(\operatorname{Tr}(z)=z+z^2+z^4\). The trace lies in \(\mathbb F_2\) since squaring fixes it, and \(\operatorname{Tr}(1)=1\). For each \(t\in K\) take
\[
       \sum_i x_i A_i+\sum_i\operatorname{Tr}(txe_i)B_i,
          \qquad 0\ne x=\sum x_i e_i\in K.                          \tag{21}
\]
Pairing two such points at one slope gives twice \(\operatorname{Tr}(txx')\), zero. Distinct slopes intersect only at zero since \(\operatorname{Tr}((t-t')xy)\) cannot vanish for all \(y\) when \((t-t')x\ne0\) (take its inverse). Add the seven nonzero \(B\)-combinations. These nine cliques partition all 63 points. A message selects a basis, the sender measures a shared maximally entangled pair of dimension seven in that basis and sends the outcome point. The receiver's conditional lines at distinct confusable outcomes are orthogonal, giving (18).

Use **all** totally isotropic three-spaces \(L\), omitting zero when viewing them as cliques. Every orthogonal pair extends to one by adjoining a vector of the orthogonal complement outside its span. A point is in 15 spaces. There are 30 choices for a second independent orthogonal point and then 12 for a third, with \(6\cdot4\) choices inside a fixed space. Thus there are 135 spaces and 945 flags \((x,L)\) with \(x\in L\). A branching step sends
\[
            (x,L)\longrightarrow(y,M)\quad\Longleftrightarrow\quad x\in M
                      \quad\text{for the output flag }(y,M).         \tag{22}
\]
Each row and column has size \(15\cdot7=105\). Confusability is \(G\) with each point repeated as a clique of 15 twins. Repetition preserves the fitting upper bound by repeating rows and columns, the nine-clique partition by enlarging each clique, and both codes by using one representative. Two branching steps suffice for complete confusability. Any two points have a common nonzero orthogonal point by dimension, so can reach flags with that same first point after one step, hence an identical flag after two.

Advance one phase per step, use (22) on phases \(q-1\bmod q\), and retain the flag otherwise. Short returns are excluded by the phase. At branching steps one can move along any edge of \(G\) or keep the point. This connected graph permits reaching any desired point, waiting whole turns, then choosing any desired terminal flag by entering from its first point. Thus the digraph is strong. Different starting phases give different ending phases, and each phase sees exactly the stated number of branchings before truncation. With none there are 945 distinguishable flags, with one the two codes just proved, with more a single clique. Add codes across phases, using a common rank-seven resource also for deterministic messages. Add fitting ranks by direct sum and add clique counts by union. Tensor these bounds and codes to obtain (20). \(\square\)

**A further CH consequence.** For the lazy channel with supports \(\{i\}\cup O_i\), let \(T\) be its assisted capacity. By (19), for every probability \(w\),
\[
           \min_i(Mw)_i+(q-1)\min_i w_i\le q/T.                    \tag{23}
\]
Indeed the left side is at most \(q\min_i w(\{i\}\cup O_i)\). Thus \(T\ge q\) suffices. The correction is sharp on \(I(q(d+1),d)\) with uniform \(w\), where the supports tile and \(T=q\). If \(T\ge q\) and \(v=1\), a proper induced weighted failure must exist. To prove this take an optimal \(w\) with support \(Y\). A minimizing lazy row has mass exactly \(1/q\), with its own weight zero. On \(Y\) all scores are at least one. If \(v(Y)=1\), an optimal dual \(p\) satisfies \(M_Y^\top p=\mathbf1\) by positivity of \(w_Y\). By Cramer's rule the determinant and all dual numerators are \(1\bmod q\), so \(p>0\). Then \(M_Yw_Y=\mathbf1\), with denominator dividing a determinant coprime to \(q\), impossible for a subset of mass \(1/q\). Consequently \(v(Y)>1\). This argument does not presume the conjecture on \(Y\).

## 7. Coherent successors and the entropy threshold

Let each output vertex carry a space of common finite dimension \(a\ge1\). For a set \(S\), use the direct sum of its spaces, with projection \(\Pi_S\). A state on \(S\) may have arbitrary off-diagonal blocks there. Let \(S(R)=-\operatorname{tr}R\log R\) with \(0\log0=0\), using natural logs. For sinkless \(D\) define
\[
 \Gamma_a=\inf_{R_i\ {\rm on}\ O_i}\ 
  \max_{\substack{\mu\in\Delta,\ Q_i\ {\rm on}\ C_i\\
                   \sum\mu_iQ_i=\sum\mu_iR_i}}
                  \sum_i\mu_i\big(S(Q_i)-S(R_i)\big).               \tag{24}
\]
This is the loss of Holevo information at that ensemble, because the entire output state is preserved. For Hermitian \(H\) write \(Z_H(S)=\operatorname{tr}\exp(H[S])\) for the trace on the compressed space. Compression precedes exponentiation.

### Theorem 7. A quantum variational formula and a sufficient condition from codes

For every block dimension,
\[
 e^{\Gamma_a}=\inf_{H=H^*}\max_i\frac{Z_H(C_i)}{Z_H(O_i)}
     \ \le\ r(D):=\inf_{w>0}\max_i\frac{w(C_i)}{w(O_i)}.
 \qquad r(D)\ge q\ \Longleftrightarrow\ v_q(D)\le1 .                \tag{25}
\]
In particular \(\Gamma_a\ge\log q\) certifies CH. A sufficient condition for \(\Gamma_a\ge\log t\) is a probability \(p\) and an array \(\lambda\ge0\) with
\[
 \lambda_{hi}=0\ (h\in O_i),\qquad
 \sum_{i:j\in O_i}\lambda_{hi}\le p_h,\qquad
 \sum_h\lambda_{hi}=t p_i.                                         \tag{26}
\]
It suffices that for every \(h\) the one-step channel restricted to inputs avoiding \(h\) as an output has asymptotic assisted capacity at least \(t>0\). On \(I(qd+1,d)\) the answer is exactly \(\Gamma_a=\log q\). On independent cyclic joins \(C_g[E_{b_i}]\) with arbitrary positive cell sizes it is \(\log(g-1)\).

**Proof.** We record the entropy facts used here. For states \(R,T\) the relative entropy \(\operatorname{tr}R(\log R-\log T)\) is nonnegative, infinite for unsupported \(R\). Indeed in eigenbases it is the classical relative entropy between tables \(r_i|\langle i,j\rangle|^2\) and \(t_j|\langle i,j\rangle|^2\), nonnegative by \(\log x\le x-1\). Equality forces equal eigenvalues wherever the overlap is nonzero, hence \(R=T\). Summing against a mixture proves entropy concavity and gives its equality condition. Comparison with \(e^K/\operatorname{tr}e^K\) gives \(\max_R(S(R)+\operatorname{tr}KR)=\log\operatorname{tr}e^K\) with the unique Gibbs optimizer.

For fixed \(R\) form the hypograph with horizontal coordinate \(\sum_i\mu_i(Q_i-R_i)\) and height at most the gain in (24). It is closed by compactness and convex by mixing the subnormalized matrices \(\mu_iQ_i\) and applying concavity row by row. Every point directly above its maximum at zero admits a strictly separating linear functional. The height coefficient is nonnegative by downward closure and cannot vanish because zero residual is feasible. Scale it to one and write the remaining functional as trace against \(H\). Maximizing over \(\mu,Q\) gives
\[
        \max_i\{\log Z_H(C_i)-\operatorname{tr}(H R_i)-S(R_i)\}.     \tag{27}
\]
Conversely every such expression bounds the constrained value by cancellation. Infimizing (27) over \(H\) thus gives exact equality, including when there is no minimizing finite \(H\). Now take the two infima together. The Gibbs choice on every \(O_i\) simultaneously minimizes all rows for fixed \(H\). This proves (25)'s identity. Scalar blocks \((\log w_j)I_a\) give its upper bound. The last equivalence follows by rearranging the inequality at each positive \(w\), then passing to the closed simplex by continuity of scores.

When \(O_i\subset C_h\), expand an eigenbasis of \(H[O_i]\) in one of \(H[C_h]\). Scalar convexity of the exponential applied to each Rayleigh quotient gives
\[
 Z_H(O_i)\le\operatorname{tr}\big(\Pi_{O_i}\exp(H[C_h])\big).
\]
By (26) the weighted sum of the projections is at most \(p_h\Pi_{C_h}\) in row \(h\). Summing gives \(t\sum_i p_iZ_H(O_i)\le\sum_h p_hZ_H(C_h)\), proving the lower bound. At equality for a finite minimizing \(H\), every positive \(p_i\) has ratio \(t\), every positive row exhausts each coordinate in \(C_h\) by positive definiteness, and every used subspace reduces \(H[C_h]\) by strict Jensen equality. Conversely these conditions give equality if all other ratios are at most \(t\).

By (19) the avoided-output capacity condition implies \(\max_w\min_{i:h\notin O_i}w(O_i)\le1/t\). Minimax gives a probability row \(K_h\) on those inputs with \(K_h(I_j)\le1/t\). Choose \(pK=p\) by taking a limit point of Cesàro averages of successive laws (the endpoints telescope). Then \(\lambda_{hi}=t p_h K_{hi}\) works. On a tight interval use the \(q\) rows starting at \(h,h+d,\ldots,h+(q-1)d\). Their supports partition \(C_h\), and the uniform weight gives the upper bound. On a cyclic join the \(g-1\) cells other than the one containing \(h\) are disjoint attainable outputs. For the upper bound take a block diagonal \(H\) across cells. On cell \(i\) use a rank-one projection onto a vector with equal squared mass on its vertices, multiplied by a positive parameter.
More precisely, for parameter \(s\to\infty\) each whole cell contributes \(e^s+ab_i-1\). Deleting one vertex replaces its exponential by at most \(e^{s(1-1/b_i)}\) plus a bounded remainder, or removes the cell entirely. Every ratio therefore tends to \(g-1\). This completes the proof. \(\square\)

**Interval rigidity.** On a tight interval the minimizing finite Hamiltonians in (25) are exactly the vertex-block diagonal ones with equal block partition functions. In fact use the uniform law on the tilings just constructed. Every tile in every tiling reduces the corresponding deletion compression at equality. For a vertex \(x\), the first tile after deleting \(x-1\) starts at \(x\). If \(y\ne x\) is neither deleted nor in that tile, this kills the \(xy\) block. If \(y\) is in the tile and differs from \(x\), the first tile after deleting \(x-d\) ends at \(x\), excludes \(y\), and \(y\ne x-d\) since \(n>2d\). For \(y=x-1\) interchange the roles if \(d>1\) to use the preceding argument. For \(d=1\) delete any third vertex. This proves block diagonality. The positive vertex partition functions \(z_i\) satisfy \(Mz=(\sum z_i)\mathbf1\) by equality of all ratios. Theorem 1 gives uniformity after normalization. The converse follows by addition of traces. In contrast, if any independent cell of the cyclic join has size greater than one, no finite Hamiltonian attains its infimum. Use \(K_h\) putting mass \(1/(g-1)\) on one representative tail for each other output cell, choosing representatives uniformly within their tail cell. The phase chain excludes the phase immediately preceding the current one and reaches every phase within two steps because \(g\ge3\). It therefore has a strictly positive stationary law on vertices. A deletion in a nonsingleton cell leaves a nonempty part of that cell uncovered, contradicting the equality requirement in (26).

This calculation exhibits a strict loss from coherence. With common size \(b>1\), the scalar value is \(g-1/b\) by uniform weights for the upper bound and summing the putative strict reverse inequalities for the lower bound. Thus even a strong \(q\)-free substitution can have \(\Gamma_a<\log r(D)\). The diagonal game in [Pillar 21](../astra_datg21_channel_entropy_renyi_information_allq/report.md) alone cannot justify replacing the left side of (25) by the right.

## 8. Channel capacities, Rényi orders and contraction

For a channel \(\Phi\), \(\chi\) denotes the supremum over finite ensembles of the entropy of the average output minus average output entropy. For \(\alpha>1\), use the Petz and sandwiched quantities
\[
 D_\alpha(R\Vert T)=\frac{\log\operatorname{tr}R^\alpha T^{1-\alpha}}{\alpha-1},
 \quad
 \widetilde D_\alpha(R\Vert T)=
 \frac{\log\operatorname{tr}(T^{(1-\alpha)/(2\alpha)}R T^{(1-\alpha)/(2\alpha)})^\alpha}
      {\alpha-1}.                                                   \tag{28}
\]
Use infinity for missing support and inverse powers on the support otherwise. Radius means \(\inf_T\sup_{\rho}D(\Phi(\rho)\Vert T)\) over all output-space states \(T\). The coefficient \(\eta_1\) here is the quantum trace-distance SDPI constant, the supremum of the output to input trace-norm ratio for distinct states. We specify the divergence since contraction constants can differ.

### Theorem 8. Directed channels with a quantum register

Let \(P\) be row stochastic on a directed support, for example \(S_i(k)\). Use a quantum input on vertex times register of dimension \(a\), and let
\[
 \Phi_{P,a}(X)=\bigoplus_j\sum_i P_{ij}X_{ii},\qquad
 \chi(\Phi_{P,a})=\log a+\max_\mu\{H(\mu P)-\sum_i\mu_i H(P_i)\}.
                                                                    \tag{29}
\]
Here \(X_{ii}\) is a register block and \(H\) is Shannon entropy. For \(a=1\),
\[
 \eta_1=\max_{i,l}\tfrac12\sum_j|P_{ij}-P_{lj}|.
                                                                    \tag{30}
\]
Take zero on a trivial domain. For \(a\ge2\) the coefficient is one. If \(P\) has \(n\) outputs, is uniform on \(b\) entries in each row and admits a uniform output mixture, then \(\chi\) and **both** radii (28) equal \(\log(an/b)\). For the interval endpoint channel \(b=\min(n,1+k(d-1))\), and (30) is \(\min(1,(n-b)/b)\). For the flag example at \(k=q\) the common value is \(\log(9ma)\). The exponentials of these regular capacity evaluations multiply on tensor powers.

**Proof.** Kraus operators \(\sqrt{P_{ij}}\,|j\rangle\langle i|\otimes I_a\) give the formula and trace preservation. Decompose each input after pinching the vertex into vertex labels and pure register inputs by spectral decomposition. Refining an ensemble can only decrease its average output entropy by concavity. Each refined output has entropy \(H(P_i)\), while the average has entropy at most \(H(\mu P)+\log a\) by diagonalizing each block and using the uniform entropy bound. Independent uniform orthogonal register letters attain this. For \(a=1\) the absolute diagonal sum of a Hermitian difference is at most its trace norm by spectral expansion. Split the resulting zero-sum vector into positive and negative parts of equal mass and average the row differences. Two basis states attain (30). For any \(a\) the positive and negative parts of a Hermitian difference and trace preservation give contraction by the triangle inequality. Two orthogonal register states at one vertex attain one. For intervals the least possible intersection of two length-\(b\) blocks is \(\max(0,2b-n)\), attained by consecutive blocks on the circle.

In the regular case the maximally mixed center bounds both radii above by \(\log(an/b)\) because every output has operator norm at most \(1/b\). For the reverse use the refined ensemble with average \(I/(an)\). Every member of this particular ensemble is \(R=E/b\) for a rank-\(b\) projection. With \(T=I/(an)\) equality holds. For a general full-rank center, both divergences are at least
\[
                        -\log b-\log\operatorname{tr}(RT).          \tag{31}
\]
For Petz use scalar Jensen on the spectral law of \(T\) in \(R\) with power \(1-\alpha\). For sandwiched put \(r=(\alpha-1)/\alpha\). The nonzero eigenvalues of the matrix inside the power are those of \(ET^{-r}E/b\) on the range of \(E\), by comparing \(LL^*\) and \(L^*L\). Convexity of the \(\alpha\)-power on eigenvalues bounds the powered trace below by \(b^{1-\alpha}(\operatorname{tr}RT^{-r})^\alpha\). Scalar Jensen again gives (31). Some ensemble member has \(\operatorname{tr}(RT)\le1/(an)\), and a singular center misses some support. The hypotheses persist on products. \(\square\)

**Orders below one.** The same regular radius formula holds for Petz at \(0<\alpha<1\) and sandwiched at \(1/2\le\alpha<1\). In (28) take nonnegative powers directly, with infinite divergence if the powered trace vanishes. At the uniform center, an output with eigenvalues at most \(1/b\) has \(\sum \lambda^\alpha\ge b^{1-\alpha}\), giving the upper bound after division by the negative denominator. For a flat input image \(E/b\), the inequalities on powered traces in the proof of (31) reverse by concavity. In the sandwiched case the two concave powers are \(\alpha\) and \((1-\alpha)/\alpha\), which explains the order restriction. Thus (31) itself is unchanged, even for singular centers. The same reasoning for unequal independent cyclic cells works block by block. In fact the uniform-within-phase center gives powered trace \((ag)^{\alpha-1}\sum_j t_j^\alpha\operatorname{tr}\sigma_j^\alpha\) for phase masses \(t_j\) and conditional register states \(\sigma_j\), with the sum at least one for these orders and at most one above one.

**Relative-entropy SDPI.** For the measured channel \(\Phi_{P,1}\), let \(\eta_{\rm rel}\) be the supremum of the relative-entropy ratio over input pairs of finite positive divergence. Take zero if there are no such pairs. For all \(P\) there is an exact finite-dimensional formula
\[
 \eta_{\rm rel}=\sup_{\substack{p>0,\ \sum p_i=1\\\sum h_i=0,\ h\ne0}}
 \frac{\sum_{j:(pP)_j>0}(hP)_j^2/(pP)_j}{\sum_i h_i^2/p_i}
 \ \le\ \eta_1 .                                                     \tag{31a}
\]
Equality on the right holds whenever all rows are flat on the same number of outputs. In particular it holds at **every** interval horizon, even once every pair of outputs overlaps.

Here are details that include quantum inputs. For positive definite \(X\) let \(T_X\) be the differential of the logarithm. Integrating the scalar resolvent identity for \(\log x\) and differentiating the inverse gives
\(T_X(H)=\int_0^\infty(X+sI)^{-1}H(X+sI)^{-1}\,ds\).
Differentiation is justified locally by a bound \(\|H\|/(\lambda_{\min}(X)/2+s)^2\). In an eigenbasis its multipliers are \((\log x-\log y)/(x-y)\), with diagonal \(1/x\). Thus \(T_X\) is positive definite as a Hilbert–Schmidt operator. The inverse multipliers are \(\int_0^1 x^t y^{1-t}\,dt\le(x+y)/2\) by weighted arithmetic–geometric means. For diagonal Hermitian \(K\) in the measurement basis, completing a square gives
\[
 \operatorname{tr}H T_X(H)\ \ge\ 2\operatorname{tr}HK-\operatorname{tr}K T_X^{-1}(K)
 \ \ge\ 2\operatorname{tr}HK-\operatorname{tr}XK^2 .
\]
Maximizing the last expression gives \(\sum H_{ii}^2/X_{ii}\). The Hessian of \(\operatorname{tr}X\log X\) in direction \(H\) is the left side, since \(\operatorname{tr}X T_X(H)=\operatorname{tr}H\). Integrate along the segment from the reference state to the first state with weight \(1-t\) by Taylor's formula. The first-order remainder is relative entropy, so reading the diagonal cannot increase it. Singular supported pairs follow by mixing both states with a common vanishing fraction of the maximally mixed state, using the spectral expansion on the support. Diagonal inputs attain the classical ratio. The same integration on probabilities before and after \(P\) bounds that ratio by the supremum in (31a), and infinitesimal perturbations \(p+\epsilon h\) give the reverse inequality.

Write \(h_i=p_i f_i\) and \(K_{ji}=p_iP_{ij}/(pP)_j\) on active outputs. The quotient is the Rayleigh quotient of \(PK\) in the \(p\)-weighted inner product on mean-zero functions, by expansion. This operator is self-adjoint and positive semidefinite there. For any function, averaging by \(K\) cannot increase its range length, and averaging by \(P\) multiplies it by at most (30), by subtracting the minimum and splitting each row difference into positive and negative parts. Apply this to a maximizing eigenfunction to prove the bound. For flat rows of common size, use a pair with minimal overlap and two distinct strictly positive laws on that pair. The common part of their output is identical. Each exclusive part identifies its input and has conditional mass \(\eta_1\), giving exactly that factor on relative entropy. If all rows coincide the result is zero.

**Substitution.** For any sinkless substitution and its one-step uniform successor channel write \(s_{ix}=|O_{H_i}(x)|+\sum_{j\in O_B(i)}|H_j|\). For a law \(\mu\) with cell masses \(t_i\) the measured output law at \((j,y)\) is
\[
 \nu_{jy}=\sum_{i\to j}\sum_x\mu_{ix}/s_{ix}
            +\sum_{x\to y\ {\rm in}\ H_j}\mu_{jx}/s_{jx}.            \tag{32}
\]
Thus maximize \(H(\nu)-\sum\mu_{ix}\log s_{ix}\) in (29). For (30) subtract from one the minimum over pairs of the ratio of the successor intersection size to the larger of the two row sizes. These are exact finite formulas. For regular children with equal in- and outdegree \(d_i\), put \(s_i=s_{ix}\) and \(P'_{ij}=(d_i[i=j]+|H_j|[i\to j])/s_i\). The scalar maximum reduces to
\[
       \max_{t\in\Delta}\{H(tP')+\sum_j(tP')_j\log |H_j|-\sum_i t_i\log s_i\}.
                                                                    \tag{33}
\]
Indeed the output cell masses are fixed by \(t\), with uniformity in each cell attainable by uniform conditional inputs. For equal regular children of size \(h\), degree \(e\), over a regular base of degree \(d\) on \(m\) vertices, (29) and both radii are \(\log(amh/(dh+e))\). For arbitrary independent cyclic cells the phase is transmitted exactly and within-phase input is forgotten, giving \(\log(ag)\) and \(\eta_1=1\). The radii there also equal \(\log(ag)\). Use the center with mass \(1/g\) per output phase uniform within each phase and register for the upper bound (it is scalar on each phase, so compute the powered trace blockwise). For the lower bound use the \(ag\) mutually orthogonal output supports of the phase and register basis messages. Each state is flat on its support and some support has center mass at most \(1/(ag)\), so (31) applies.

### Noncommuting side information at the \(\log q\) threshold

Here is an order-by-order refinement with a classical vertex flag and arbitrary, possibly noncommuting ancillary states. Suppose \(p_j+t p(I_j)\le1\) for \(t>1\), and \(R_i=\bigoplus_j P_{ij}\rho_{ij}\) with \(P\) supported on arcs. Solve
\[
 x_j=\frac{\sum_i p_i(1-x_i)P_{ij}}{1-p_j},\qquad
 Z=1-p\cdot x,\quad \mu_i=p_i(1-x_i)/Z,\quad
 Q_{ij}=[j\ne i]x_j/(1-x_i).                                      \tag{34}
\]
No \(p_j=1\) is possible by sinklessness. The right side takes the cube into \([0,1/t]^n\) and contracts sup distance by \(1/t\), so iteration converges uniquely. Clearing denominators and summing yields \(\sum x=1\). Both tables have output \(\nu_j=(1-p_j)x_j/Z\). For each active \(j\) let \(U_i=\mu_iP_{ij}/\nu_j,\ V_i=\mu_iQ_{ij}/\nu_j=p_i[j\ne i]/(1-p_j)\), and \(\tau_j=\sum_i U_i\rho_{ij}\). Use response states \(\bigoplus_j Q_{ij}\tau_j\), choosing any state at inactive columns. They match the **entire** output. On the posterior space let \(R^j=\bigoplus_i U_i\rho_{ij}\), and let \(W\) denote \(p\) conditioned on \(I_j\). For (28) and for ordinary relative entropy,
\[
 D(R^j\Vert V\otimes\tau_j)=
 \log\frac{1-p_j}{p(I_j)}+D(R^j\Vert W\otimes\tau_j)\ \ge\log t .    \tag{35}
\]
Indeed on the occupied blocks the reference is a scalar multiple of the second reference, giving the identity by homogeneity. For completeness both powered traces are at least one on arbitrary states. For Petz apply Jensen to the likelihood ratio in the two eigenbasis tables from §7. For sandwiched set \(Y=T^{-r/2}RT^{-r/2}\), so \(1=\operatorname{tr}YT^r\). In an eigenbasis of \(Y\), scalar Hölder bounds this by \((\operatorname{tr}Y^\alpha)^{1/\alpha}\) since the sum of the \(1/r\)-powers of the diagonal entries of \(T^r\) is at most \(\operatorname{tr}T\) by Jensen.

Identity (35) also holds for both expressions at every \(0<\alpha<1\). For Petz, the eigenbasis tables and scalar Hölder bound the powered trace by one. For sandwiched, concavity bounds the trace of the \(\alpha\)-power by the sum of the \(\alpha\)-powers of the diagonal entries in a \(T\)-eigenbasis. This is \(\sum_j T_{jj}^{1-\alpha}R_{jj}^\alpha\le1\). The negative denominator again gives nonnegative divergence.

At order one the \(\nu\)-average of the left side is the entropy gain in (24) for this response. Expand the block entropies. The difference of classical conditional entropies equals \(\sum\nu_j D(U\Vert V)\) because \(\log(\mu_i Q_{ij})=\log p_i+\log x_j-\log Z\) on occupied entries and the two margins agree. The remaining difference is the average of \(S(\tau_j)-\sum_iU_i S(\rho_{ij})\), exactly the ancillary Holevo information. At every other positive order a direct sum with common weights \(\nu\) gives the logarithm of the weighted sum of the exponentials of \((\alpha-1)D_j\), divided by \(\alpha-1\), still at least \(\log t\). The threshold is sharp simultaneously on tight intervals with uniform laws and identical ancillary states. Formula (35) concerns the specified response. It does not replace the adversarial coherent optimization in (24).

## 9. Recovering orientation from three projections

### Theorem 9. Strong prime blindness at every cutoff

There are labeled reversals \(D,D^{\rm op}\) of order \(3(q+1)\), strong, prime and \(q\)-free, with
\[
           v_q(D)=1,\qquad v_q(D^{\rm op})=
                      \frac{q^2}{(2q-1)(q+1)}<1.                   \tag{36}
\]
They give identical shadow operator systems and hence identical stabilized shadow theta, and identical values at every level for any test depending only on that shadow. Even for the **oriented** pure edge channel below, every block ensemble has the same Holevo spectra on the two graphs. The least length of an ordered cyclic trace of its letter projections distinguishing the pair is three.

**Proof.** With \(g=q+1\) take labels \(c_i,a_i,b_i\) modulo \(g\) and set
\[
 O(c_i)=\{c_{i+1},a_{i+1}\},\quad
 O(a_i)=\{c_i,c_{i+1},b_{i+1}\},\quad O(b_i)=\{c_i,c_{i+1}\}.       \tag{37}
\]
The center cycle reaches all vertices and is reachable from all. Internal steps are acyclic and every other step advances one phase, proving freeness. A proper nontrivial module is contained in an out-row and has a common successor by strength. Consecutive centers have no common successor, also ruling out a triple. The pairs \((c_{i+1},a_{i+1}), (c_{i+1},b_{i+1}), (c_i,b_{i+1})\) are distinguished by outside predecessors \(b_i,c_i,b_i\), respectively. Reversal preserves all three properties.

Uniform centers in both roles give value one. With type masses spread uniformly over phases, \(g\) times the score matrix on types \(c,a,b\) is
\[
             \begin{pmatrix}q+1&q&0\\2q&1&q\\2q&0&1\end{pmatrix}.   \tag{38}
\]
For reversal transpose this matrix and use primal and dual masses \((q-1,q,0)/(2q-1)\) and \((0,q,q-1)/(2q-1)\). Multiplication gives minimum and maximum \(q^2/(2q-1)\) before dividing by \(g\). Since each type has constant scores these are witnesses for the whole graph.

The undirected labeled edges agree, so the spaces spanned by diagonal units and both matrix units of each edge coincide. Also the block Hermitizations with off-diagonal blocks \(A,A^*\) are interchanged by swapping sides. For each unordered edge oriented \(x\to y\) emit the projection \(P_{xy}\) onto \((e_x+\mathrm i e_y)/\sqrt2\). On reversal each vector becomes \(\mathrm i\) times its conjugate. Thus every average of tensor products is conjugated, preserving all spectra, and every trace of length one or two is unchanged. Direct multiplication gives
\[
 \operatorname{tr}(P_{a_i c_i}P_{c_i c_{i+1}}P_{a_i c_{i+1}})=-\mathrm i/8
                                                                    \tag{39}
\]
and the opposite sign after reversal. This minimality concerns cyclic traces of these outputs. With the adjacency supplied, even the sum of squared outdegrees, \(17g\) versus \(27g\), distinguishes the graphs. \(\square\)

## 10. Exact finite verification

The nine theorems above are mathematical arguments for arbitrary \(q\ge2\). The [standalone verifier](verify_astra_datg52.py) checks finite instances of the constructions and of their certificates. It does not infer an unbounded statement from a list of successes. Its arithmetic consists of integers, rational fractions, finite-field operations on integers, Laurent identities modulo \(z^n-1\), and real and imaginary integer pairs. Entropy and rate comparisons use exact arguments of logarithms, partition-function exponents or powered traces. No numerical logarithm, eigensolver or optimization tolerance enters a test.

The common cutoff list is \(2,3,4,5,6,7,9\). The larger predecessor-space constructions use \(2,3,5,7\).

| Results | Finite checks |
|---|---|
| (1)–(8) | Interval saddle points through \(d=4\), forced event identifications, cyclic recurrences, unequal and nested substitutions, products, and coefficients of (5) after eliminating the final outcomes. For \(d\le3\) the verifier checks Fourier identities and the planar Gram factorization before specializing the root of unity. It exhausts sign vectors through order 15 on these intervals, checks heterogeneous cyclic joins and minimizes the even-child profiles around mixed cycles. |
| (9)–(14) | All 512 global sign assignments, the 24 joint projections, all color conflicts and 576 projection products, context cuts, phase graphs, 31 extra vertices, total weights and the loss-eight table. The normalized trace Gram for identity and the 24 projections has rank 10. Adjoining 16 products from the first two context bases gives rank 16 and reconstructs every product. Both the exact inverse columns and the perturbed quadratic bound are checked. |
| (15)–(17) | Root and triangle projection identities, full root Gram, all predecessor inclusions, column costs, minimum root passage lengths and the local counting contradiction. The largest example has 23,760 vertices. The test of primeness here uses the proved row and common-successor criterion. |
| (18)–(23) | All 63 lines, fitting rank seven in characteristic two, the nine bases, all 135 isotropic spaces, 945 flags and all first-point confusability pairs. The phase counts are checked through \(2q\). For intervals the exact endpoint sets, disjoint codes and covers are computed through \(2q\), including lazy tilings. |
| (24)–(35) | Root tilings and separation of every pair of distinct coordinates, compressed rank-one spectra on unequal cells, margin identities, substitution outputs, uniform centers, and extremal two-letter contraction ratios. The two noncommuting pure states with real unit vectors \((3,\pm4)/5\) give rational squared trace checks at order \(1/2\) and rational traces at order two. The uniform examples also check orders three and five. |
| (36)–(39) | Both orientations, module closures, full primal and dual scores, conjugation of every pair of edge overlaps and the signed three-projection products. |

For a rational Gram matrix the verifier computes \(LDL^\top\) by successive symmetric Schur complements. A zero diagonal requires a zero remaining row. Positive pivots count rank. For the cyclic vector optimum the polynomial factorization \(4G=CC^*+SS^*\), \(C_j=z^{lj}+z^{-lj},\ S_j=z^{lj}-z^{-lj}\), is checked entry by entry. It is a positive factorization after specialization on the unit circle. This avoids a sign oracle for algebraic numbers. The full moment models in §§4–5 are represented by their generating matrices and linear span, so repeated phase labels need no separate matrix factorization.

Run from the repository root.

~~~bash
/usr/bin/time -v env OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg52_directed_quantum_info_nonlocal_games_npa_allq/verify_astra_datg52.py
~~~

The recorded run printed **PASS** with exit status **0**, elapsed **4.37 seconds**, maximum resident set size **24,424 KiB**, and **zero warnings**. A directory scan found zero `__pycache__` directories and zero `.pyc` files.

## 11. Open questions

1. **Which target hypotheses remove the inverse columns?** A perfect synchronous table restricts arc images but does not give (9). Determine whether a homomorphism at level \(1+AB\) to a tight interval always implies weighted CH on the source, allowing arbitrary image support. A useful intermediate statement would bound the centered errors of (10) without assuming a dual law on the source.
2. **Can one force a finite certificate from freeness?** The score collapse holds for every fixed matrix. A universal argument must construct favorable moments or a dual law using the missing short returns. Determine whether the binary tests (15) with variable ranks can be obtained from bounded walk data, or how a smallest failure obstructs such tests. The local counting obstruction shows why a proof that first diagonalizes every measurement can lose feasible certificates.
3. **How much can coherence cost?** Is \(Z_H(C_i)\ge q Z_H(O_i)\) for some \(i\) for every Hermitian \(H\) on every \(q\)-free graph? By (25) an affirmative answer in even one fixed block dimension suffices for weighted CH. A counterexample with weighted CH would separate failure of the quantum inequality from failure for scalar diagonal \(H\). Independent cyclic cells already separate the optimum values.
4. **Which horizon detects an advantage?** Determine the one-step asymptotic capacities of the tight interval channels when the supports do not tile and are not pairwise intersecting. The one-use floor and the exact \(q\)-step answer in Theorem 6 do not settle this. For the timed construction, can a prime graph retain the gap while also attaining equality in (1)?
5. **How much orientation is sufficient?** The trace in (39) recovers the sign for this pair. Determine what collection of phase-sensitive moments suffices to recognize tightness on general strong prime graphs.

**Unrestricted weighted all-\(q\) CH and `LiteralAllQCH q` remain open.**


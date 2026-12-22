# Turn 61 · Schur deletion, the circular determinant and strict local minima

**OPEN · Main question.** I have neither a proof nor a counterexample to the unrestricted Fredholm–binomial conjecture, including the sharp cubic. Nothing below closes unrestricted Caccetta–Häggkvist. Each status label covers the corresponding statement and argument. The [exact lab](dag_turn61_global_datg_lab.py) checks the finite certificates.

**PROVED · Finite induction.** The Schur term counts returns and the change of score costs a separate scalar term. Sections 2–4 give the exact difference, the optimal use of the scalar child inequalities in a specified relaxation, a reduction in the number of free exits, and an optimized repair of a whole rectangular set of arcs. For a first failure with no short returns the repair works at **every cutoff** and gives a simultaneous linear program with a matching dual. It includes the stochastic Schur complement and gives a necessary lower bound at each successor of each vertex.

**KILLED · Determinant comparison.** A legal seven-site matrix has the same cubic trace as the continuous interval and **smaller** regularized log return at every positive argument below the common pole. The difference stays strict after removing the pole. There is also an ordinary loopless oriented counterexample. The unclipped real-axis test fails below the cubic threshold, even on a kernel passing the clipped conjecture at all cutoffs.

**KILLED · Landscape inference.** At both specified scores the 16-site interval with a fractional boundary is a strict nonglobal cubic local minimum at fixed uniform weights. At score \(0.370\) a feasible block matrix beats the reported best value. At both scores even the joint weight-and-rate problem for the regularized logarithm has a strict nonglobal local minimum for every sufficiently small positive argument.

## 1. PROVED · Normalization and the domain of the real logarithm

Delete zero masses and write \(X=\operatorname{diag}(x)\), \(M=CX\), \(C\ge0\), \(C+C^T\le J\), \(\sum x_i=1\), \(Cx\ge a\mathbf1\), \(a>0\). Use \(T_j(M)=\operatorname{tr}(M^j)\). The pair inequality implies \(a\le1/2\) by integration. Reducing each row proportionally to score \(a\) preserves the stated soft domain and can only decrease every trace. For a fixed half diagonal, this operation needs separate justification. We use the full diagonal range unless a construction fixes the diagonal.

Put
\[
 F_M(R)=\sum_{j\ge3} T_j(M)R^j/j,\quad
 H_q(M;t)=[R^q]e^{tR}F_M(R),\qquad
 D_q(M;s,t)=H_q(M;t)-s\,t^{q-1}/q!.
\]
Here \(s\) is the total mass in the units of \(M\). For minimum absolute score \(A\), take \(t=(qA-s)_+\). Then \(D_q(M;s,t)=s^qG_q(t/s;M/s)\). At total mass one write \(h=(qa-1)_+\). If \(h=0\), the target is just \(T_q/q\ge0\). At three write \(D=6G_3=2T_3-(3a-1)_+^2\).

For real arguments the series is \(-\log\det(I-RM)-RT_1-R^2T_2/2\) on \(0<R<1/\rho(M)\), by logarithmic differentiation. For equalized rows \(\rho(M)=a\). A lower score bound alone gives \(\rho(M)\ge a\), so the whole interval in the question need not be in the domain. A Perron zero cannot be crossed by using a log absolute determinant. One can equalize first, or take the nonnegative series with extended value \(+\infty\) when it diverges.

For \(R=ze^{aR}\), substitution of \(z=R e^{-aR}\) in the coefficient residue gives
\[
 [z^q]\Psi_M=[R^q]e^{(qa-1)R}(1-aR+F_M(R)).
\]
For \(q\ge3\) this is \(H_q(M;qa-1)-(qa-1)^{q-1}/q!\). **Clipping changes the coefficient** when \(qa<1\). At the clipped argument zero, the displayed extraction still works for \(q\ge3\) because the linear polynomial has no such coefficient. These two uses of the extraction must be distinguished.

## 2. PROVED · Exact Schur deletion at every cutoff

Equalize and choose any vertex \(v\) of mass \(m\), with \(s=1-m>0\). In block order write
\[
 M=\begin{pmatrix}d&u\\w&N\end{pmatrix},\quad
 d=mC_{vv},\quad u_j=x_j C_{vj},\quad w_i=mC_{iv},\quad
 A=a-\max_i w_i,\quad t_k=(kA-s)_+ .
\]
The normalized child has matrix \(N/s\), row scores \((a-w_i)/s\) and minimum \(A/s\). In particular \(F_{N/s}(sR)=F_N(R)\). Without equalization replace \(A\) by \(\min N\mathbf1\).

Let \(K_v=dR+R^2u(I-RN)^{-1}w\) and \(r_v=(1-K_v)^{-1}\). Block elimination and the diagonal cofactor give
\[
 \det(I-RM)=\det(I-RN)(1-K_v),\qquad
 r_v=((I-RM)^{-1})_{vv}.
\]
Each coefficient of \(K_v\) counts first returns. The part needed for the regularized logarithm is
\[
 J_v(R)=\log r_v-dR-(uw+d^2/2)R^2=F_M-F_N.
\]
All its coefficients are nonnegative by \(\log r_v=\sum_{\ell\ge1}K_v^\ell/\ell\). The log counts a closed walk with the cyclic multiplicity appropriate to a trace divided by its length. It does not count only first returns.

Set \(J_{v,q}(h)=[R^q]e^{hR}J_v(R)\). For every \(v\) one has
\[
\boxed{\begin{aligned}
 G_q(h;M)={}&s^qG_q(t_q/s;N/s)+J_{v,q}(h)\\
 &+H_q(N;h)-H_q(N;t_q)
       -\frac{h^{q-1}-s\,t_q^{q-1}}{q!}.
\end{aligned}} \tag{1}
\]
This follows by adding and subtracting the child return at its own argument. The sign of \(t_q-h\) can change. Once \(h>0\), \(t_q=(h+m-q\max_i w_i)_+\). For instance if \(t_q\ge h\), termwise comparison gives \(H_q(N;h)\ge(h/t_q)^{q-3}H_q(N;t_q)\). Thus the child alone suffices when \(s\,t_q^2\ge h^2\). This test uses the largest incoming entry because a single row can attain the new minimum.

### 2.1. PROVED · Using every smaller-order cutoff

Here is the best possible deduction retaining just nonnegative child trace variables \(z_j=T_j(N)/j\) and the scalar inequalities for the child. Let \(L_q\) be the optimum
\[
\begin{aligned}
 \min_{z\ge0}\ &\sum_{j=3}^q \frac{h^{q-j}}{(q-j)!}z_j
 &\text{subject to}\quad
 &\sum_{j=3}^k\frac{t_k^{k-j}}{(k-j)!}z_j\ge s\,t_k^{k-1}/k!
       \quad(3\le k\le q).
\end{aligned}
\]
Its exact dual is
\[
 L_q=\max_{\lambda\ge0}
 \left\{\sum_{k=3}^q\lambda_k s\,t_k^{k-1}/k!\ \middle|\
 \sum_{k=j}^q\lambda_k\frac{t_k^{k-j}}{(k-j)!}
       \le\frac{h^{q-j}}{(q-j)!}\quad(3\le j\le q)\right\}.       \tag{2}
\]
Triangularity gives feasibility, and zero is a dual lower bound. Finite linear programming duality applies. Higher cutoffs cannot improve this particular relaxation, since one can choose each new variable as large as needed. This last observation says nothing about realizability by a single matrix.

At a least failing order for the all-cutoff assertion, for every deleted vertex
\[
                 J_{v,q}(h)+L_q<h^{q-1}/q!.                       \tag{3}
\]
For an exact comparison add the nonnegative residual \(H_q(N;h)-L_q\) to the left. At three \(L_3=s t_3^2/6\), and the lost trace is
\[
             T_3(M)-T_3(N)=d^3+3d\,uw+3uNw.                      \tag{4}
\]
In particular the missing child surplus can be large even when the full parent has equality.

### 2.2. PROVED · What averaging does

Jacobi gives \(R(-\log\det(I-RM))'=\sum_v(r_v-1)\), equivalently \(\sum_v\det(I-RN_v)=n\det(I-RM)-R(\det(I-RM))'\). For nonnegative weights \(\omega_v\), each rooted closed word \(W\) of length \(j\ge3\) contributes
\[
 \frac{\operatorname{wt}(W)}j\sum_{v\in\operatorname{supp}W}\omega_v
 \quad\text{to}\quad [R^j]\sum_v\omega_v J_v.
\]
Indeed deletion removes exactly the words using that label. Jacobi counts visits, while the deletion logarithms count distinct labels. In particular \(\sum_v J_v\preceq R F'_M\) coefficientwise. The loss is the sum of \((j-|\operatorname{supp}W|)\operatorname{wt}(W)/j\). Mass weighting counts the mass of the support.

At three, separating words with one, two and three labels gives the exact equality
\[
 \sum_v T_3(N_v)=(n-3)T_3(M)+2\sum_i M_{ii}^3
                 +3\sum_{i\ne j}M_{ii}M_{ij}M_{ji}.              \tag{5}
\]
Thus even the unweighted cubic average has a correction with a definite cost when solving for \(T_3(M)\).

### 2.3. KILLED · Scalar induction plus the exact resolvent identities alone

The following is a separation of hypotheses. Use uniform weights on eight sites and a circulant rate matrix with step row
\[
 (1/2,1,1,1-\epsilon,0,0,0,\epsilon),\qquad \epsilon=1/100.
\]
All entries lie in the individual bounds and every row has sum \(7/2\) in cell units. **The pair cap fails** at steps \(1,-1\), with sum \(101/100\). The matrix is therefore excluded from the conjecture. It obeys all the Schur, Jacobi and averaging identities above. In cell units
\[
 \operatorname{tr} C^3=25-24\epsilon+48\epsilon^2,\qquad
 \operatorname{tr} C_{-v}^3=127/8-12\epsilon+30\epsilon^2 .
\]
Multiplying the step polynomials modulo \(X^8-1\), or the matrices in the lab, gives these expressions. Twice the parent trace falls strictly below \(8(5/2)^2\). Yet **every** normalized child passes **every** cutoff. Its minimum score is \(b=(5/2)/7\) and its trace exceeds \(b^3\).

For the last inference, when \(kb>1\), \(2\binom{k}{3}b^3\ge(kb-1)^2\) for \(0<b\le1/2\). The quotient \(b^3/(kb-1)^2\) has derivative of sign \(kb-3\). For \(k=3,4,5\) substitute \(1/2\) at the minimum, and for \(k\ge6\) substitute \(3/k\), using \(9(k-1)(k-2)\ge4k^2\). Now keep only the cubic term. This argument applies to any nonnegative matrix with \(T_3\ge b^3\) in the stated score domain.

**BARRIER.** The example rules out inferring the sign from those scalar premises even if all weights of averaging are available. An induction using the shared pair capacities retains information this example violates. The next two sections keep that information.


## 3. PROVED · Exact one-vertex obstruction with capacities

Fix a legal exterior \(N=B\operatorname{diag}(y)\), \(\sum y_i=s=1-m\), \(m>0\), and an absolute target \(a\). Restrict to \(N\mathbf1\le a\mathbf1\), as suffices for equalized parents. Then
\[
 w=a\mathbf1-N\mathbf1,\quad 0\le w_i\le m,\quad
 0\le d\le\min(a,m/2),\quad
 \mathcal U_d=\{0\le u_i\le c_i=y_i(1-w_i/m),\ \sum u_i=a-d\}.
\]
These conditions are necessary and sufficient for completion, since the new rates are \(w_i/m,u_i/y_i,d/m\). Skip empty boxes. For fixed \(d\) minimize
\[
 \mathcal J_q(d)=\min_{u\in\mathcal U_d}
 [R^q]e^{hR}\left[-\log(1-dR-R^2u(I-RN)^{-1}w)
                   -dR-(uw+d^2/2)R^2\right].                  \tag{6}
\]
The exact extra amount required of the child, in its own defect units, is
\[
 \boxed{\quad
 D_q(N;s,t_q)\ \ge\
 \frac{h^{q-1}-s t_q^{q-1}}{q!}
 -H_q(N;h)+H_q(N;t_q)-\min_d\mathcal J_q(d).
 \quad}                                                        \tag{7}
\]
For fixed exterior and score this inequality is **equivalent** to validity for all completions. The minima exist by compactness and the polynomial coefficient formula. If it fails, the minimizing completion supplies a failure. Equation (1) gives the converse. One-site parents follow from the cubic sufficient condition in §2.3. Merely knowing the left side is nonnegative leaves the positive part of the right side unpaid.

### 3.1. PROVED · At most \(\lfloor q/2\rfloor\) free exits

In (6) fix \(d\) and an optimizer. Freeze \(uN^i w\) for \(0\le i\le\lfloor q/2\rfloor-2\), with no such equations at three. The corresponding terms in \(K_v\) have degrees \(2,\ldots,\lfloor q/2\rfloor\). Two unfrozen terms in a product have degree greater than \(q\). Hence (6) is affine in \(u\) on this slice, including the regularizing subtraction. A minimizing extreme point has at most \(\lfloor q/2\rfloor\) coordinates strictly between their bounds, by the row sum and the frozen equations.

At a fixed-weight global optimum for the cutoff, choose a minimizer with the fewest positive off-diagonal entries with slack pair capacity. This argument applies **simultaneously** to every row. Previously bound coordinates can be held fixed when passing to a vertex of the slice. A newly saturated pair cannot create an extra slack entry in the reverse row. This also works when diagonal rates are variables, by freezing them for the row argument.

At three the cost in (6) is \(d^3/3+u(N+dI)w\), so the solution fills the cheapest capacities first. At four only \(uw\) has to be frozen. This gives an exact scalar slice for the quartic. At higher orders the statement is a dimension reduction, with no assumed convexity of the full coefficient.

### 3.2. PROVED · The real logarithm has a one-scalar dual

For \(0<R<1/a\), put \(b=(I-RN)^{-1}w\), \(L=a-d\). At fixed \(d\) the minimum of \(F_M-F_N\) is
\[
 \max_{\eta>0,\ \theta\in\mathbb R}
 \left[
 1+\log\eta-\eta(1-dR)-dR-d^2R^2/2
 +L\theta-\sum_i c_i\big(\theta-R^2(\eta b_i-w_i)\big)_+
 \right].                                                       \tag{8}
\]
Indeed \(-\log t=\max_{\eta>0}(1+\log\eta-\eta t)\). Every feasible completion is equalized, so \(t=1-dR-R^2ub>0\). At a minimizing \(u_*\) use \(\eta=1/t_*\). Convexity and the first-order condition say \(u_*\) minimizes the linear cost \(R^2(\eta b-w)\) on the box. Sorting those costs gives the dual threshold \(\theta\) and equality. The reverse inequality follows by using any \(\eta,\theta\) as lower bounds. In particular the logarithmic row problem has a minimizer with at most two free exits, by fixing \(ub\) and then optimizing \(uw\). Separate row convexity does not imply simultaneous convexity.

## 4. PROVED · A smaller-order repair using a full rectangle of arcs

This construction changes existing arcs as well as the missing column. Take the exterior of §2 and partition it into tails \(I\) and heads \(B\), both nonempty. In this section \(y\) denotes the original exterior masses. Keep masses on \(I\), add \(\delta_j\ge0\) on \(B\) with \(\sum\delta_j=r\in[0,m]\), and use total remaining mass \(S=s+r\). Freeze the entries of the **matrix of weighted rates** \(N\) outside \(I\times B\). Demand absolute score \(b\ge0\), with \((N\mathbf1)_j\ge b\) for \(j\in B\). Put
\[
 l_i=\left(b-\sum_{k\in I}N_{ik}\right)_+,\qquad
 c_{ij}=1-C_{ji},\qquad p_{ij}=(N^2)_{ji}.
\]
The exact minimum cubic cost on this rectangle is described by
\[
 \begin{split}
 \Phi(r,b)=\min_{\delta,Y}\ &\sum_{i\in I,j\in B}p_{ij}Y_{ij},\\
 &0\le Y_{ij}\le c_{ij}(y_j+\delta_j),\qquad
 \sum_j Y_{ij}=l_i,\qquad \delta\ge0,\quad\sum_j\delta_j=r .
 \end{split}                                                     \tag{9}
\]
For \(U\) obtained by replacing the rectangle by \(Y\), the reverse rate on a cross pair stays \(C_{ji}\), since \(y_i\) stays fixed. On \(B\times B\) all rates weakly decrease. Thus the displayed constraints enforce the full pair cap. Nonnegativity of prices allows trimming excess row sums. If \(E=U-N\), then \(E^2=0\) and cyclicity gives
\[
 \operatorname{tr}U^3=\operatorname{tr}N^3+3\sum p_{ij}(Y_{ij}-N_{ij}).
\]
The feasible optimum has the exact dual, with \(k_j(\lambda)=\sum_i c_{ij}(\lambda_i-p_{ij})_+\),
\[
 \boxed{\quad
 \Phi(r,b)=\max_{\lambda\ge0}
 \bigg(\sum_i l_i\lambda_i-\sum_{j\in B} y_j k_j(\lambda)
                          -r\max_{j\in B}k_j(\lambda)\bigg).
 \quad}                                                        \tag{10}
\]
To derive it, use the lower row constraints with multipliers \(\lambda_i\), minimize each entry over its interval, then allocate the free mass to a head maximizing \(k_j\). Finite LP duality gives equality. The primal may have to split this mass. The dual evaluates the greatest saving for one common head budget, with no separate spending of \(r\) for different rows.

Let \(J=T_3(M)-T_3(N)\) from (4) and \(P_0=\sum p_{ij}N_{ij}\) on the rectangle. A least-order sharp failure \(D<0\) must satisfy, for **every feasible** such repair,
\[
 \boxed{\quad
 0<-D\ \le\ h^2-S(3b-S)_+^2-2J+6(\Phi(r,b)-P_0).
 \quad}                                                        \tag{11}
\]
Here \(h=3a-1>0\). Indeed the normalized smaller-order inequality is \(2\operatorname{tr}U^3\ge S(3b-S)_+^2\). This proves (11) without assuming the new score remains supercritical. A single nonpositive right side suffices for descent. The case \(r=0\) releases the entire deleted mass and can be stronger than preserving total mass. The optimization can also be applied after deleting a set, with \(J\) the exact lost trace and \(m\) the deleted mass.

### 4.1. PROVED · An exact recovery missed by plain deletion

In unit cell masses on eleven labels take the half diagonal and steps \(1,2,3,4\). Use the homogeneously scaled version of (11), replacing \(h\) by \(3a-11\) and \(h^2\) by \(11h^2\). At \(a=9/2\) the trace is \(275/8\) and the parent has equality. After deleting label zero the trace is \(101/4\) at minimum \(7/2\). Thus the ordinary child floor for twice the trace is only \(10(1/2)^2\), against \(101/2\).

Take \(I=\{7,8,9,10\}\), \(B=\{1,\ldots,6\}\), \(r=0,\ b=9/2\). Add the four unit entries \(i\to i-6\). The price matrix with heads as rows is
\[
 \begin{pmatrix}
 3&2&1&0\\4&3&2&1\\4&4&3&2\\3&4&4&3\\2&3&4&4\\1&2&3&4
 \end{pmatrix}.
\]
All four additions cost three each. The old entries in the rectangle have prices below three, and every other cheaper entry is blocked by the reverse rate. Setting each \(\lambda_i=3\) certifies \(\Phi-P_0=12\). Twice the repaired trace is \(2(101/4+36)=10(7/2)^2\). Thus (11) recovers exact equality including the full child score change.

At the same \(b\) with \(r=1\), put the freed mass on label one and send one extra unit there from each tail. This costs \(3+2+1+0=6\) in addition to \(P_0\). The same dual vector has \(\max k_j=6\), proving optimality. Now \(2(101/4+18)>11(5/2)^2\), leaving a strict surplus in the child. Thus releasing the mass is strictly better for this induction comparison even though it costs more in the return objective.

### 4.2. PROVED · A block Schur formula at every cutoff

Allow disjoint tails \(I\) and heads \(B\) with some labels in neither. Freeze all entries outside the rectangle and require all frozen rows to meet the target. In (9) subtract the entire old row outside \(B\) in the demand \(l_i\). Put \(W=Y-N_{I,B}\), let \(E\) be its zero extension to the full exterior, and define
\[
 L(R)=R[(I-RN)^{-1}]_{B,I}.
\]
Factoring out \(I-RN\) and exchanging the two factors in the remaining determinant gives
\[
 F_{N+E}-F_N=-\log\det(I-L(R)W)-R^2\operatorname{tr}(NE).
\]
Here \(\operatorname{tr}E=0\) and \(E^2=0\). Let \(\ell\) be the shortest length in the original exterior from any head to any tail, with infinity allowed. Then \(L\) starts in degree \(\ell+1\). If \(2(\ell+1)>q\), the log through degree \(q\) uses only its first power. The **whole** cutoff return \(H_q(N+E;t)\) at any fixed \(t\ge0\) is affine in the rectangle, with exact prices
\[
 p_{ij}(t)=\sum_{k=3}^q\frac{t^{q-k}}{(q-k)!}(N^{k-1})_{ji}.
\]
This condition always holds at three. It holds through five when the reverse rectangle is zero, even with short returns elsewhere. With \(t=(qb-S)_+\), define \(P_0(t)=\sum p_{ij}(t)N_{ij}\) and use these prices in (9)–(10). For a first failure the exact analogue of (11) is
\[
 0<-G_q(h;M)\le
 \frac{h^{q-1}-S t^{q-1}}{q!}-J_{v,q}(h)
 +H_q(N;t)-H_q(N;h)+\Phi(r,b)-P_0(t).
\]
Indeed the last three return terms replace the old exterior return by the optimized new one. This follows directly by applying induction to \(N+E\) at mass \(S\). At the first possible nonlinear degree \(2(\ell+1)\) the additional term is exactly
\(\operatorname{tr}(( [N^\ell]_{B,I}W)^2)/2\). There is no general sign claim for this term with signed changes.

### 4.3. PROVED · All-cutoff repair when the parent has no short return

Suppose \(T_1=\cdots=T_q=0\) and \(a>1/q\). In the following conditional argument assume the sharp cutoff holds on smaller orders. This premise is available at a first failure of the sharp inequality of this kind if **all** smaller soft kernels pass. Minimality only among graphs without short returns would not give that premise.

Fix \(v\), let \(I=\{i:w_i>0\}\), \(O=\{j:u_j>0\}\). The sets are disjoint and there are no arcs \(O\to I\). For \(I=\varnothing\) ordinary deletion already gives a contradiction. Allow a replacement rectangle \(I\times O\), place the budget \(r\) only on \(O\), and keep all other matrix entries frozen. Rows outside \(I\) retain score \(a\). Use (9)–(10) with heads \(O\), \(c_{ij}=1\),
\[
 l_i=\left(b-\sum_{k\notin O,\ k\ne v}N_{ik}\right)_+,\quad
 p_{ij}=(N^{q-1})_{ji},\qquad 0\le b\le a .
\]
These are now the **exact** prices for \(T_q/q\). Any returning word of length \(j\le q\) using \(k\ge1\) rectangle entries can be lifted by replacing each such entry by the two-step walk through \(v\). It splits there into \(k\) nonempty closed walks of total length \(j+k\). Each has length at least \(q+1\). Thus \(j\ge kq\), so necessarily \(j=q,\ k=1\). Words using no rectangle entry have zero weight. In the price \(N^{q-1}\), a path using an old rectangle entry would also give an impossible lift. Consequently \(T_j(U)=0\) for \(j<q\) and \(T_q(U)=q\sum p_{ij}Y_{ij}\). Every originally positive rectangle entry has zero price.

Smaller-order validity now forces
\[
            \boxed{\qquad q!\,\Phi(r,b)\ \ge\
                         S(qb-S)_+^{q-1}.\qquad}                 \tag{12}
\]
One feasible policy at \(r=m,\ b=a\) uses **any** probability row \(\pi\) on \(O\), with \(\delta=m\pi\), \(U=N+w\pi\). The capacity holds since \(w_i\le m\). Taking \(\pi=u/a\) gives exactly the stochastic Schur complement at the Perron parameter, eliminating the \(v\)-coordinate of \(aI-M\). Taking a point mass instead and then averaging against \(u/a\) gives
\[
 \boxed{\quad
 (N^{q-1}w)_j\ge h^{q-1}/q!\quad(j\in O),\qquad
 (M^{q+1})_{vv}\ge a h^{q-1}/q!,\qquad
 T_{q+1}\ge n a h^{q-1}/q! .
 \quad}                                                        \tag{13}
\]
A return of length \(q+1\) through \(v\) has no intermediate visit there. This proves the middle formula. The inequalities use the same \(h=qa-1\) for every vertex. In (12) the different tails may choose different exits, and some mass may be released. Neither freedom is in a single probability row.

**BARRIER · The missing sign.** A return created by eliminating \(v\) may lift to length \(q+1\), which has no coefficient in the parent target. Formula (13) locates the cost precisely. For a general negative cubic minimum, (11) keeps the true old and new triangle costs. I do not show that its right side must be nonpositive for some choice of the cut and budget, or that (7) is automatic from smaller-order validity.


## 5. PROVED · The continuous interval determinant at arbitrary width

Let \(K_a f(x)=\int_0^a f(x+t)\,dt\) on the unit circle, \(0<a\le1/2\). The Fourier basis diagonalizes \(K_a\), with
\[
 \lambda_0=a,\qquad
 \lambda_k=\frac{e^{2\pi i k a}-1}{2\pi i k}\quad(k\ne0).
\]
The operator is Hilbert–Schmidt. The ordinary trace-class determinant is unavailable in general. In fact \(\sum_{k=1}^N\sin^2(\pi k a)=N/2+O_a(1)\) by a geometric sum, and \(|\sin|\ge\sin^2\) gives divergence of \(\sum|\lambda_k|\) by partial summation. Denote by \(D_{\rm sym}\) the paired Fourier product, the convention giving the stated half-width example. For all real widths and \(0<R<1/a\),
\[
\boxed{\begin{aligned}
 D_{\rm sym}(R)&=(1-aR)\prod_{k\ge1}
 \left(1-\frac{R\sin(2\pi k a)}{\pi k}
            +\frac{R^2\sin^2(\pi k a)}{\pi^2 k^2}\right),\\
 \det{}_3(I-RK_a)&=e^{R/2}D_{\rm sym}(R),\\
 F_{K_a}(R)&=-\log D_{\rm sym}(R)-R/2 .
\end{aligned}}                                                   \tag{14}
\]
The symmetric sum of the eigenvalues is \(1/2\), the midpoint value at the jump of the interval indicator. Equivalently sum the sine series by taking imaginary parts of \(-\log(1-r e^{2\pi ia})\) as \(r\uparrow1\), with ordinary convergence by summation by parts. The absolutely convergent sum of their squares is zero, since the two opposite intervals have overlap of measure zero. Pairing conjugate factors and removing the linear and quadratic terms proves (14). A Fredholm series with diagonal value zero instead gives the regularized convention here. Indeed expansion into permutation cycles removes length one with that diagonal, and length two has zero integral.

### 5.1. PROVED · Finite closed form for rational width and positive series for any width

For \(a=p/l\) in lowest terms put \(\alpha_j=(e^{2\pi i pj/l}-1)/(2\pi i)\). Then
\[
 D_{\rm sym}(R)=(1-aR)\prod_{j=1}^{l-1}
      \frac{\sin(\pi(j-R\alpha_j)/l)}{\sin(\pi j/l)} .            \tag{15}
\]
Group the modes \(j+kl\) using symmetric truncations in \(k\), which change the full symmetric truncation by finitely many factors tending to one. The sine product applied to each progression gives (15). At \(a=1/2\) this is \((1-R/2)\cosh(R/2)\). The linear correction in (14) is essential even there.

One may also write a real expression free of Fourier products. With \(z=Re^{-aR}\),
\[
 \boxed{\quad F_{K_a}(R)=\sum_{k\ge3}\frac{z^k}{k!}
              \sum_{1\le m<ka} e^{mR}(ka-m)^{k-1}.\quad}        \tag{16}
\]
The trace of order \(j\) is the density of the \(j\)-fold convolution of the interval at integer windings. Reflect each step in \(a\), use inclusion-exclusion for coordinates exceeding \(a\) in the simplex slice, and obtain
\[
 (j-1)!T_j(K_a)=\sum_{k=1}^j(-1)^{j-k}\binom jk
                       \sum_{1\le m<ka}(ka-m)^{j-1}.             \tag{17}
\]
This is the all-winding formula of [Turn 57 §2](dag_turn57_global_datg.md). In the logarithm sum first over \(j-k\) near zero, giving \(e^{-(ka-m)R}\). For convergence throughout the real interval, write \(b=ka-m\). For large \(k\), \(b^{k-1}e^{-bR}\) is increasing up to \(ka\), locally uniformly for \(aR<1\). There are at most \(ka\) terms. Stirling's estimate then gives geometric decay with base \(aR e^{1-aR}<1\). The argument works in small complex neighborhoods by using \(\Re R\) in the exponential and \(|R|\) in the powers. Analytic continuation proves (16). Equations (14) and (16) cover irrational widths without taking a rational approximation.

## 6. KILLED · Positive-axis determinant dominance

### 6.1. PROVED · The first strict coefficient

Use uniform masses on \(n\) sites, half diagonal, unit entries on steps \(1,\ldots,d\) and zero elsewhere, with \(2d+2\le n\le3d+1\). Put \(a=(d+1/2)/n\), \(t=3d-n\), \(p=4d-n\). Then
\[
 \begin{aligned}
 n^2 T_3(M)&=(t+1)(t+2)/2+1/8=n^2 T_3(K_a),\\
 n^3 T_4(M)&=\binom{p+3}{3}-4\binom{t+3}{3}
                        +(t+1)(t+2)+1/16,\\
 \boxed{\quad n^3(T_4(K_a)-T_4(M))=(8d+1)/48>0.\quad}
 \end{aligned}                                                  \tag{18}
\]
A return changing labels wraps once. For a positive step subtract its size from \(d\), so the deficit is in \(0,\ldots,d-1\). The four positive steps give the first two binomial terms by inclusion-exclusion, with no two upper violations possible. One diagonal step gives four placements weighted by \(1/2\) times the positive three-step count. The all-diagonal returns give the constants. By (17), \(n^3 T_4(K_a)=((p+2)^3-4(t+3/2)^3)/6\). Subtraction gives (18), including \(t=-1\).

Consequently \(F_M-F_{K_a}\) has zero cubic and strictly negative quartic coefficient. The circular determinant comparison fails already in a right neighborhood of zero at a dense set of supercritical widths. This comparison asks for more than the Fredholm coefficients. In particular no failure of their cubic sign occurs in (18).

### 6.2. PROVED · One witness over the entire open interval

Take \(n=7,d=2\), hence \(a=5/14\). Here \(T_3=1/392\) and \(T_4(K_a)-T_4(M)=17/16464\). In fact
\[
 \boxed{\quad \frac{d}{dR}\big(F_{K_a}(R)-F_M(R)\big)>0
                             \qquad(0<R<14/5).\quad}             \tag{19}
\]
Here is an exact finite certificate with an infinite tail bound. Set \(z_0=aR\) and
\[
 b_j=(T_j(K_a)-T_j(M))/a^j .
\]
Remove the common principal eigenvalue. On the interval side each remaining normalized modulus is at most \(1/(\pi a)<9/10\) (even \(\pi>78/25\) suffices). On the matrix side let \(P=M/a\). The first row of \(25P^2\) is \((1,4,8,8,4,0,0)\). Thus \(\|P^2-J/7\|_\infty=136/175<(9/10)^2\) in the maximum absolute row-sum norm. Every nonconstant Fourier mode is killed by \(J\), giving the same modulus bound. The total squared moduli of both normalized nonprincipal lists together are at most \(2/a-2\) by Parseval and \(C_{ij}^2\le C_{ij}\).

The exact certificate in `determinant_obstruction` is
\[
 \min_{4\le l\le68}\sum_{j=4}^l b_j
     =199440253/5625000000>7/200,\qquad
 \sum_{j>68}|b_j|\le (2/a-2)\,10(9/10)^{67}<7/200 .
\]
For reproducibility, start with \(p_0=(1,0,\ldots,0)\), iterate
\(p_j(i)=p_{j-1}(i)+2p_{j-1}(i-1)+2p_{j-1}(i-2)\) modulo seven, and subtract \(7p_j(0)/5^j\) from (17) divided by \((j-1)!a^j\). This is one finite rational certificate, with no grid of real arguments. Every cumulative sum from four remains positive. Summation by parts now gives
\[
 R(F_{K_a}-F_M)'=\sum_{j\ge4}b_j z_0^j
 =(1-z_0)\sum_{l\ge4} z_0^l\sum_{j=4}^l b_j>0.
\]
The principal singularity cancels, and the remaining series converges absolutely even at \(z_0=1\). Thus the log difference has a finite strictly positive limit at the pole.

### 6.3. KILLED · Removing all loop and reciprocal corrections does not save the comparison

Here is a compact ordinary witness. Replace each of the seven labels by \(L=10^6\) equal sites, keep the complete joins on steps one and two between groups, and inside each group use positive steps \(1,\ldots,b\) modulo \(L\), with \(b=L/2-1\). Its uniform matrix has \(T_1=T_2=0\) and \(a=(2L+b)/(7L)\). There is no mixed return of length three. At four, changing groups requires four external steps with three twos and one one. The internal deficit count gives
\[
 T_3=\frac{\binom{3b-L+2}{2}}{49L^2},\qquad
 T_4=\frac1{343}\left(4+
       \frac{\binom{4b-L+3}{3}-4\binom{3b-L+3}{3}}{L^3}\right).
\]
For the uniform matrix \(M_{ij}\le1/(7L)\), hence \(T_j\le a^{j-1}\) by the last step of each return. At \(R=1/32\) the following strict rational inequality is verified in the lab,
\[
 \sum_{j=3}^4 (T_j(K_a)-T_j)R^j/j
          -\frac{R^5a^4}{5(1-Ra)}>10^{-10}.
\]
Discard the nonnegative interval tail to obtain \(F_{K_a}>F_M\). Thus even the ordinary reciprocal determinant on the finite side lies strictly below the interval reciprocal determinant under the zero-diagonal convention, and also below the paired convention by (14).

**PROVED · Why the positive cycle expansion does not enforce the ordering.** For a finite \(M\), the formal identity is
\[
 \frac1{\det(I-RM)}
 =\exp\!\left(\sum_{j\ge1}\frac{R^j T_j}j\right)
 =\sum_{\nu\in\mathbb N^n}
    \frac{\operatorname{per} M[\nu]}{\prod_i\nu_i!}\,R^{|\nu|}.
\]
Here \(M[\nu]\) repeats each label in both indices \(\nu_i\) times. Expand a permutation of labeled occurrences into disjoint cycles. Summing the labels on one cycle gives \(T_j\), cyclic rotation divides by \(j\), and an unordered collection exponentiates. Grouping by multiplicities gives the permanent formula. Removing cycles of lengths one and two gives \(\exp F_M\). Positivity in this identity compares matrices ordered entrywise. The witnesses above disprove the proposed ordering under a row floor and shared capacities. An operator rearrangement implying that ordering would be false as well.

## 7. KILLED · The unconditional real-axis statement for the unclipped series

The exact real-axis requirement for \(\Delta\Psi\ge0\) is
\[
 F_M(R)\ge(1-aR)\left(e^R-R e^{(1-a)R}
           +(1/2-a)R^2e^{(1-2a)R}-1\right).                     \tag{20}
\]
The multiplier removed from the difference is \(e^{-R}/(1-aR)>0\). Take three uniform sites, \(C=I/8+5J/24\), \(a=1/4\). This is a full-rank legal matrix. The eigenvalues of \(M\) are \(1/4,1/24,1/24\). Thus \(a^3<T_3<(3a-1)^2/2\). By §2.3 every clipped cutoff passes. Nevertheless the coefficient of \(z^3\) in \(\Delta\Psi\) is \(T_3/3-(3a-1)^2/6<0\), so (20) fails for all sufficiently small positive \(R\).

**OPEN · Supercritical form.** For \(a\ge1/3\) the clipping issue disappears. For equalized rows the all-cutoff assertion would imply (20) on the full positive branch, by convergence of the tree series for \(0<z<1/(ae)\) and of the return series at \(R(z)<1/a\). Conversely a proof of (20) near zero for every such kernel would give the cubic by taking the leading coefficient. The seven-site counterexample to determinant dominance does not refute (20) there. No claim of coefficientwise positivity follows from a value test alone.


## 8. PROVED · Stationarity of the regularized logarithm

At fixed \(a,R,x\), write
\[
 Q=R^3M^2(I-RM)^{-1},\qquad p_{ij}=Q_{ji}/x_i .
\]
Differentiation gives \(\nabla_M F=Q^T,\ \nabla_C F=Q^T X\), so the rate derivative is \(x_i x_j p_{ij}\). When \(M\) is irreducible with positive score, every pair is connected by a walk of length at least two, allowing an extra return if necessary. Hence all these entries are strictly positive. In the full soft domain any such local minimizer under lower row bounds must have equality in each row, by reducing a positive rate in a slack row.

The exact first-order conditions on the rate polytope are feasibility and the existence of row prices \(\pi_i\ge0\) and symmetric \(b_{ij}\ge0\), including diagonal prices for the cap \(C_{ii}\le1/2\), such that
\[
\boxed{\begin{aligned}
 &\pi_i((Cx)_i-a)=0,\qquad b_{ij}(1-C_{ij}-C_{ji})=0,\\
 &p_{ij}+b_{ij}\ge\pi_i,\qquad
       C_{ij}(p_{ij}+b_{ij}-\pi_i)=0 .
\end{aligned}}                                                   \tag{21}
\]
For equality rows allow unrestricted \(\pi_i\). For prescribed diagonal entries omit their price equations. To obtain (21), use multipliers \(x_i\pi_i\) on \(a-(Cx)_i\), \(x_i x_j b_{ij}\) on each unordered pair cap, and \(x_i^2 b_{ii}\) on \(C_{ii}-1/2\). The residuals are the lower-bound multipliers divided by \(x_i x_j\). The normal cone of a polytope is generated by the active constraint normals, so the equations are necessary and sufficient for first-order stationarity. At fixed \(a,R\) the same conditions apply to \(\Delta\Psi\) after scaling the objective by a positive constant.

If the positive masses are variables as well, the additional multiplier equation at a regular constrained minimum is
\[
       (C^T X\pi)_j-(QC)_{jj}=\text{constant in }j ,
\]
since differentiating the \(j\)-th column gives \((QC)_{jj}\). The joint feasible set need not be a polytope. Section 10 establishes local minimality directly in coordinates.

### 8.1. KILLED · Positive partial derivatives need not remove flat directions

The fourth coefficient has gradient in \(M\) equal to \(h_4(M^2)^T+(M^3)^T\). In the absence of triangles a positive arc needs a length-three path back to see a nonzero derivative. Strong connectivity alone does not supply that length.

For an explicit example, start with seven labels \(0,\ldots,6\) of mass \(13/100\) each and four more \(p,q,r,v\) of mass \(9/400\) each. On the seven labels use steps one and two. Add \(0\to p\to q\to r\to v\), and let each of the four extra labels send to both \(1,2\). Begin with unit rates and reduce every row proportionally to \(a=51/200\). No triangle occurs. A triangle using the chain would have to come back through zero, which neither \(1\) nor \(2\) reaches in one step. There are four-step returns inside the original seven. The arc \(v\to1\) has no path back of length two or three. The support is strongly connected.

Now split label \(1\) into two identical half-mass copies and vary the two rates from \(v\) by \(+\epsilon,-\epsilon\), with \(|\epsilon|\le1/100\). Both directions are feasible since the original rates there are \(51/52\) with no reverse arc. Every weighted trace is constant. Indeed the perturbation \(H\) of the weighted matrix has \(HM=H^2=0\) and trace zero, so every mixed cyclic trace vanishes. Thus the full \(F_M\) is constant on a nontrivial segment with **all partial derivatives strictly positive**. This example illustrates feasible flatness. The next one shows genuine strict local minima.

## 9. KILLED · The numerical landscape inference at the two requested scores

### 9.1. PROVED · Two exact competitors

Use uniform masses, \(f=9/50\) or \(21/50\), \(d=11/2+f\), \(a=d/16\). Both rate matrices have diagonal \(1/2\).

* \(P\) has steps \(1,\ldots,5\) full and step six of rate \(f\) modulo sixteen.
* \(B\) has four groups of four. Each row sends fully to the next group modulo four. Within the group it sends fully to the next site and at rate \(f\) to the opposite site. All other off-diagonal entries vanish.

Both have row sum \(d\) and respect the shared cap, including \(2f<1\) on opposite internal pairs. Counting the three-step returns or multiplying the displayed step rules gives
\[
 \operatorname{tr}P^3=2+48f+48f^2,\qquad
 \operatorname{tr}B^3=2+48f+24f^2.
\]
For \(P\) the nonconstant returning step multisets are \((5,5,6)\) and \((4,6,6)\). For \(B\) no three-step return changes groups. In a group the nonconstant ones are \((1,1,2)\) and \((0,2,2)\), with the zero step weighted by \(1/2\). It follows that
\[
             D(B)=3f(1-2f)/256>0,\qquad D(P)-D(B)=3f^2/256 .
\]

| Score | \(6G_3(P/16)\) | \(6G_3(B/16)\) | Reported best, in the same units |
|---|---:|---:|---:|
| \(71/200\) | \(1107/640000\) | \(27/20000=0.001350\) | \(0.001350\) |
| \(37/100\) | \(1827/640000\) | \(63/80000=0.0007875\) | \(0.001255\) |

**KILLED · Global interpretation.** The reported statistic called `G3` in [probe A](colab_taylor/gpu_fredholm_proof_weapons_v2.py) is \(D=6G_3\). The second reported value is strictly too high for a global minimum even on that exact fixed-weight, half-diagonal polytope. The first is attained by \(B\). The recorded numbers do not identify an optimizer up to permutation. The script takes a minimum among accepted trajectories, uses a finite alternating feasibility iteration in the projected residual, and does not save the winning 16-site matrix in the reported summary. Its positive-axis comparator in probe C is a finite 16-site matrix. That experiment does not test (14) directly.

**OPEN · Finite global values.** I do not have a global optimality certificate for \(B\) at either score, or an identification of the actual sampled matrices. The strict inequalities and attainments above need no optimizer output.

### 9.2. PROVED · Strict local minima and a whole interval of resolvent parameters

For **both** \(P\) and \(B\), the cubic at fixed score and uniform masses has a strict local minimum, even allowing the diagonal to vary below its cap. The same is true of \(F\) for \(0<aR\le2/5\). The supports are strongly connected.

Here are the exact tests. For \(A=P,B\), put \(t=aR\) and define the cost of the outgoing displacement \(j\) by
\[
 g_j(t)=\big[A^2(I-t A/d)^{-1}\big]_{j0}.
\]
Use the additive group of labels, respectively \(\mathbb Z/16\) and \((\mathbb Z/4)^2\) with group coordinate first. The costs differ from (21) by a common positive factor, with the cubic obtained at \(t=0\). Let \(k\) be the one fractional exit per row. The price is \(g_k\). The strict tests are
\[
 g_0<g_k,\qquad
 g_j<g_k,\quad g_j<g_{-j}\ \ (A_{0j}=1),\qquad
 g_j>g_k\ \ (A_{0j}=A_{j0}=0).                                  \tag{22}
\]
On a full pair the pair price is \(g_k-g_j\), and the cost residual on its reverse is \(g_{-j}-g_j\). The fractional exits have slack capacity. In particular when both opposite rates equal \(f\), each is its own row's pivot. The diagonal upper multiplier and all row prices are positive.

For clarity, the certificate at \(t=0\) for \(P\) comes from the first row of \(P^2\),
\[
 (1/4,1,2,3,4,5,5+f,4+2f,3+2f,2+2f,1+2f,2f,f^2,0,0,0).
\]
For \(B\) the diagonal, internal full exit, its reverse, and pivot have respective costs \(1/4+f^2,2f,1,1+f\). The external full exits, their reverses and the opposite group have costs \(0,3+2f,4\).

For the entire interval write \(D_A(t)=\det(I-tA/d)=\sum c_i t^i\), \(H_0=A^2\), \(H_i=H_{i-1}A/d+c_i A^2\). Then \(\sum_{i=0}^{15}t^i H_i=D_A(t)A^2(I-tA/d)^{-1}\). For each cost difference in (22) in positive order, multiply by \(D_A(t)/(1-t)>0\). This gives a polynomial since the constant-mode pole cancels in a difference. For \(p(t)=\sum_{i=0}^N p_i t^i\), the Bernstein coefficients on \([0,L]\) are
\[
         \beta_j=\sum_{i=0}^j p_i L^i \binom ji/\binom Ni .
\]
Every coefficient for every required difference is positive at \(L=2/5\), as checked exactly in `landscape`. The Bernstein basis is nonnegative and sums to one, proving (22) on the continuum.

For a feasible direction of nonpositive derivative, strict complementary prices force every full pair, every zero rate and the diagonal to remain fixed to first order. Every row remains tight. The one remaining pivot per row is therefore fixed too. A normalized limit of secants would give a nonzero such direction if strict local minimality failed. This proves the assertion, including the cubic claim. In particular \(P\) is a **strict nonglobal** cubic minimum in the probe's own problem for both scores.

### 9.3. PROVED · Which of the two logarithms is smaller

Define \(p=D_P/(1-t)\), \(b=D_B/(1-t)\), \(c=\operatorname{tr}(B^2-P^2)/d^2\). The difference as a function of \(t=aR\) is
\[
 W(t)=F_{P/16}(R)-F_{B/16}(R)=\log(b/p)+ct^2/2 .
\]
The linear terms cancel. Both reduced determinants are positive on \(0<t<1\). The polynomial
\[
 V(t)=\frac{-p'b+b'p+ct\,pb}{t^2}
\]
has the sign of \(W'(t)\) there. In the Bernstein basis on \([0,1]\) its thirty coefficients have the following signs, verified by the same recurrence and exact rational arithmetic.

| \(f\) | First coefficient | Remaining 29 |
|---|---|---|
| \(9/50\) | positive | all negative |
| \(21/50\) | positive | all positive |

For \(21/50\), \(W>0\) throughout \(0<t<1\). Thus the interval is a strict nonglobal log minimum throughout \(0<t\le2/5\). For \(9/50\), divide \(V\) by \((1-t)^{29}\) and put \(u=t/(1-t)\). The resulting polynomial in \(u\) has positive constant and all higher coefficients negative, so \(W'\) changes sign exactly once. At \(t=1/4\) the lab checks \(0<r=b/p<1\) and \(r-1-(r-1)^2/2+ct^2/2<0\). This bounds \(W\) from above by the series for \(\log r\). Hence \(W\) itself changes sign exactly once in \((0,1/4)\). Except at that crossing, one of the two certified strict minima is nonglobal throughout \(0<t\le2/5\).


## 10. PROVED · A strict nonglobal log minimum even with variable masses

Allow both masses and rates to vary, holding the specified \(a\) fixed. For **each** of the two values of \(f\), the uniform block matrix \(B\) is a strict nonglobal local minimum of \(F\) for all sufficiently small \(R>0\). In contrast the same point has a feasible downhill path for the cubic. The small positive resolvent parameter creates strict local minimality by giving curvature in directions invisible to the cubic Hessian.

### 10.1. PROVED · Reduction to a smooth function of the masses

Use cell masses \(t_i=16x_i\) with sum 16. Near the uniform point keep the full and zero rates, the diagonal, and the external joins of \(B\) fixed. Restore each row to absolute cell score \(d\) using its unique opposite internal pivot. The result \(B(t)\) is smooth and feasible in a neighborhood because \(0<f\) and \(2f<1\). Write \(L(t)=B(t)\operatorname{diag}(t)\).

For small positive \(R\) this is the unique locally optimal rate choice for each nearby mass vector. Indeed the prices for the pivot are set separately in each row by its current derivative in (21). The strict inequalities on all other constraints persist by continuity after division by the common \(R^3\) factor. Thus the derivative along each nonzero feasible rate displacement at \(B(t)\) is positive. There is a uniform positive lower bound on this derivative on unit feasible directions in a sufficiently small neighborhood for fixed \(R\). Otherwise a convergent subsequence would give a unit direction at the central point satisfying the active linear inequalities with zero derivative, excluded by (22). The active rate pattern at the restored matrices is constant. Taylor's formula with bounded second derivatives now gives strict increase for all sufficiently small nonzero rate displacements, uniformly over those masses. It suffices to minimize \(F_{L(t)/16}(R)\) locally in \(t\).

### 10.2. PROVED · Exact cubic and the null space

For one group let \(w\) be its total mass and \(e=d-w_{\rm next}\) its required internal score. Parameterize its four masses as
\[
 (w/4+u+v,\ w/4-u+r,\ w/4+u-v,\ w/4-u-r).
\]
With these four entries denoted by \(t_i\) in cyclic order, the internal weighted matrix \(L_0\) has row \(i\) entries \(t_i/2,\ t_{i+1},\ e-t_i/2-t_{i+1},\ 0\) at displacements \(0,1,2,3\). Direct multiplication gives
\[
 \operatorname{tr}L_0^3=
  \underbrace{(24e^2w-6ew^2-w^3)/16}_{g(w,e)}
                     +3(w-2e)u^2+6ruv .                         \tag{23}
\]
Sum this expression over groups for \(\operatorname{tr}L^3\), since no external join can occur in a length-three return. At the uniform point \(w=4,\ e=3/2+f\). The Hessian on the four group totals has diagonal \(21w/8-3e/4\) and entries \(3w/4-3e\) at the two adjacent positions, by differentiating \(g(w_g,d-w_{g+1})\). It is strictly diagonally dominant with positive diagonal. The four \(u\) directions have Hessian \(6(1-2f)>0\) and no cross terms with totals. The null space consists exactly of the \(v,r\) directions.

Set \(\lambda=1-2f\) and, in just one group, take \(r=v=\xi,\ u=-\xi^2/\lambda\). Keep all group totals unchanged. The cubic trace change in cell units is \(-3\xi^4/\lambda\). This is strictly negative for arbitrarily small nonzero \(\xi\). The lab also verifies the concrete feasible competitor \(\xi=\lambda/10\) for each score. This displacement is available only when masses can move.

### 10.3. PROVED · Quartic stabilization and failure of global optimality

The fourth trace is the sum of the four internal fourth traces and \(4\prod_g w_g\), because every return changing groups must use four external joins. At \(u=0\) the quadratic part of \(\operatorname{tr}L_0^4\) in \(v,r\) is
\[
                 \frac{-16e^2+16ew-3w^2}{4}(v^2+r^2).           \tag{24}
\]
This follows by multiplying the same four rows, as checked symbolically in `joint_curvature`. At \(w=4\) the coefficient is \(4(e-1)(3-e)>0\) at both scores. Thus the quartic Hessian is positive definite on the cubic null space.

The uniform point is stationary on the mass simplex for every \(R\) by transitivity of the group translations and within-group rotations. Write \(\rho=R/16\). The reduced log objective divided by \(\rho^3\) is
\[
    \operatorname{tr}L^3/3+\rho\,\operatorname{tr}L^4/4+O(\rho^2)
\]
with the same expansion through two mass derivatives by local analyticity. On a complement of the cubic null space the Hessian has a positive definite constant term. The cross block is \(O(\rho)\), and the null-space block has a positive definite linear coefficient by (24). Its Schur complement loses only \(O(\rho^2)\), so the full constrained Hessian is positive definite for every sufficiently small \(\rho>0\). This proves strict joint local minimality by §10.1.

Finally the fixed feasible competitor from (23) has a strictly smaller leading cubic coefficient. It therefore beats the uniform point for every sufficiently small positive \(R\). Intersect the two positive neighborhoods to prove the claim. The same result holds for \(\Delta\Psi\) at fixed \(a,R\). A neighborhood of strict local minimality may shrink with \(R\). There is no contradiction with the downhill cubic path.

**BARRIER · Scope of the obstruction.** These examples have positive cubic defect. They exclude the proposed general inference from positive gradients or even strict joint local minimality to a global minimizer. They leave open an argument that uses the negative defect of a hypothetical first failure in an essential way.

## 11. OPEN · What would finish the proof

For the full assertion, (7) identifies the exact child surplus required by each possible one-site completion. For the cubic, a nonpositive upper bound in (11) for one admissible repair at each putative negative minimum would suffice. The simultaneous prices in (10) are the quantities that have to be controlled. The scalar counterexample in §2.3 shows why dropping shared capacities loses decisive information. The interval comparison cannot pay the surplus, and strict logarithmic stationarity alone cannot select a global optimizer. Establishing (20) on a right neighborhood of zero at every supercritical score remains a direct sufficient route to the cubic. No capstone proof follows from the results here.

**PROVED · Reproduction.** Run in the research directory.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn61_global_datg_lab.py
~~~

The lab uses integers, rational arithmetic and symbolic polynomials. It reads no prior results. Its finite coefficient lists certify signs on intervals by the analytic arguments above. They are not samples of real arguments or searches over kernels.


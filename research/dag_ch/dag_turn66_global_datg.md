# Turn 66 · The subset LP fails on seven sites

**KILLED · Universal sign of [Turn 65 (6)](dag_turn65_global_datg.md).** For a binary gap, zero gap diagonal, positive rational masses and feasible rows at \(a>1/3\), the exact maximum with **every subset allowed** is
\[
                     -56655488/215798547627 .
\]
The failure persists with unrestricted shifts and a locally consistent first moment. A single three-spoke Gram inequality at each of two pivots proves the desired sign on this very input. The loss is in which squares can be tested.

**OPEN · Coffee-drop.** This kills neither the full PSD triangle relaxation nor the scalar conjecture. Sections 2 and 3 give universal scalar reductions. The first prices a two-way deletion, including its negative quadratic term, and gives an always-feasible extension with an exact obstruction. The second eliminates one star from the regularized Fredholm problem using the nonnegative resolvent and pair capacities. Neither proves unrestricted CH. Each status heading governs the derivation beneath it.

## 1. PROVED · Exact dual and strict separation

Let \(x>0\) be a probability, \(X=\operatorname{diag}x,\ G=G^T\in[0,1]^{n\times n},\ W=J-G,\ d=Gx,\ g=x^Td=1-2a,\ \delta=d-g\mathbf1,\ \sigma^2=\sum x_i\delta_i^2,\ h=3a-1\). Expectations use independent indices with law \(x\). Write \(w=W_{\ell i}W_{\ell j}W_{ij},\ Z=\mathbb E G_{\ell i}G_{\ell j}G_{ij}\). A vector orientation has skew spokes \(u_{\ell i}\) of norm at most one, zero on the diagonal and absent edges, with \(\sum_i x_iW_{\ell i}u_{\ell i}=\delta_\ell c\) for a common unit \(c\). Put \(U=W\circ u\). For the scalar problem \(C=(W+U)/2,\ Cx=a\mathbf1,\ M=CX,\ T_k=\operatorname{tr}M^k,\ D=2T_3-h_+^2\). In the vector problem replace \(2T_3\) by \(\mathbb E[w(1-\sum_{\rm pivots}\langle u_{\ell i},u_{\ell j}\rangle)]/4\). The forward cuts impose nonnegativity of these integrands.

### 1.1. PROVED · Farkas dual, including the coefficient caps

Use \(I_\ell=\{i\ne\ell:W_{\ell i}>0\}\), \(b_{\ell i}=x_iW_{\ell i}\). In Turn 65 take every nonempty \(Q\subseteq I_\ell\), each distinct \(\xi\in\{0,\delta_\ell\}\), and \(0\le\alpha_{\ell Q\xi}\le1\). Let
\[
 R^\ell_{ij}=\sum_{Q\ni i,j;\,\xi}\alpha_{\ell Q\xi},\quad
 p_{\ell i}=\sum_{Q\ni i;\,\xi}\xi\alpha_{\ell Q\xi},\quad
 E_0=\sum_{\ell Q\xi}x_\ell\alpha_{\ell Q\xi}\xi^2 .
\]
Impose \(R^\ell_{ij}\le1\) for distinct spokes, \(p_{\ell i}-p_{i\ell}=\lambda(\delta_\ell-\delta_i)\) on active distinct edges, \(0\le\lambda\le1\). For \(A_\ell=W_{\ell i}W_{\ell j}(G_{ij}-R^\ell_{ij})\), maximize
\[
 \mathscr L=\mathbb E(w-t-3|A_\ell+t|)+3(2\lambda-1)\sigma^2-3E_0-4h_+^2.
\]
Here \(t\in[0,w]\) is symmetric and zero on repetitions. Minimizing the local absolute deviations gives exactly Turn 65's clipped median.

Use the following dual variables.

* Symmetric star entries \(-1\le V^\ell_{ij}=V^\ell_{ji}\le1\) for all products in the absolute values, including repetitions. Only the active spoke submatrices enter the squares.
* A free skew field \(f_{\ell i}\) on active distinct edges, zero elsewhere. Put \(F_\ell(Q)=\sum_{i\in Q}b_{\ell i}f_{\ell i}\), \(J_f=\sum_\ell x_\ell\delta_\ell F_\ell(I_\ell)\).
* Nonnegative \(p^\ell_{\{i,j\}}\) for pairs of distinct active spokes. These dual prices are unrelated to \(p_{\ell i}\) above. Write \(p^\ell(Q)=\sum_{\{i,j\}\subset Q}p^\ell_{\{i,j\}}\).

Define
\[
 S_{\ell Q\xi}=\sum_{i,j\in Q} b_{\ell i} b_{\ell j} V^\ell_{ij}
                         -2\xi F_\ell(Q)+\xi^2 .
\]
Then \(\max\mathscr L\) is exactly the **minimum** of
\[
\begin{aligned}
 &\mathbb E w-3\sigma^2-4h_+^2+
       3\mathbb E W_{\ell i}W_{\ell j}G_{ij}V^\ell_{ij}\\
 &+\mathbb E\,\mathbf1_{\rm distinct}w
             (V^\ell_{ij}+V^i_{j\ell}+V^j_{\ell i}-1)_+
       +6(\sigma^2-J_f)_+\\
 &+3\sum_\ell x_\ell\left[
       p^\ell(I_\ell)+\sum_{Q,\xi}(-S_{\ell Q\xi}-p^\ell(Q))_+
                         \right].                                      \tag{1}
\end{aligned}
\]
Positive parts are ordinary LP epigraphs. A negative value of any feasible dual choice is a Farkas certificate. If the individual coefficient caps are dropped, replace their positive parts by hard constraints \(S_{\ell Q\xi}+p^\ell(Q)\ge0\).

Indeed, write \(-|z|=\min_{|V|\le1}Vz\) and use finite LP duality, equivalently bilinear minimax on the compact primal and box before dualizing the linear constraints. Maximization in \(t\) gives the triangle term after averaging over the three pivots. Add the equality multiplier
\(6\sum_{\ell i}x_\ell b_{\ell i} f_{\ell i}(p_{\ell i}-\lambda\delta_\ell)\).
Skew symmetry makes this zero and the weights are positive on every equality, so it spans all its multipliers. Maximization in \(\lambda\) gives the second positive part. Add \(3x_\ell p^\ell_{\{i,j\}}(1-R^\ell_{ij})\) for each capped pair. The remaining coefficient of \(\alpha_{\ell Q\xi}\) is \(3x_\ell(-S_{\ell Q\xi}-p^\ell(Q))\), proving (1). In particular imposing zero penalties from the outset would generally give only a restricted dual.

### 1.2. KILLED · All subsets together, even on a binary gap

Use labels \(0,\ldots,6\), unnormalized masses \(r\), total \(N\), and the following complete list of undirected gap edges
\[
 r=(64,160,128,96,224,224,1),\quad N=897,\quad x=r/N,\qquad
 E_G=\{02,03,12,13,45,06,26\}.
\]
The gap diagonal is zero. Write \(d^0=Gr,\ \bar d=r^Td^0/N,\ e_i=d^0_i-\bar d,\ V_*=\sum_i r_i e_i^2\). Directly
\[
 d^0=(225,224,225,224,224,224,192),\quad
 \bar d=201088/897,\quad V_*=1065152/897,\quad
 N^3 Z=6\cdot64\cdot128=49152,\quad a=603521/1609218.
\]
Rows are feasible. From each \(i\notin\{4,5\}\) to both \(4,5\) put the scalar \(e_i/448\), reverse by skew symmetry, and put zero elsewhere. Weighted row sums in mass units equal \(e_i\), also at \(4,5\) since \(\sum r_i e_i=0,\ e_4=e_5\). These boxes satisfy the forward cuts by scalar multilinearity.

For the dual, take the diagonal of each active star to be one. On distinct active spokes set the following entries, symmetrically.

* At \(\ell=4,5\), on \(0,1,2,3\) use the outer product of \((1,1,-1,-1)\). Against \(6\) use \((-1,1,-1,1)\) in that order.
* At each other pivot use \(-1\) on gap pairs and zero on all other pairs.

Set unused entries to zero. Take all pair prices zero and use only \(f_{01}=-f_{10}=1/8\). Then \(N^3 J_f=64\cdot160/8=1280>V_*\). Every active distinct triangle has at most one nonzero star entry, so even the signed triangle tests hold. The zero diagonal and binary gaps make every product with a diagonal spoke cost zero in (1).

Here is the simultaneous square check. Work in mass units. Outside \(4,5\) the gap pairs within the active star are a matching. Each paired block contributes the square of a difference of included masses. At pivot 0 the only spoke carrying \(f\) is unpaired. At pivot 1 its mass 64 can be opposed only by mass 1. Hence the unshifted quadratic is at least \((N F_\ell(Q))^2\). At \(4,5\) the first four spokes contribute \(B^2\), the squared difference of selected masses on the two sides. Including 6 adds
\[
              1+2\sum_{j\in Q\setminus\{6\}} r_j(-1,1,-1,1)_j .
\]
If \(B\ne0\) then \(|B|\ge32\), and the addition is at least \(1-384\). If \(B=0\), the first four are all present or all absent, and the addition is positive. Thus \(S_{\ell Q\xi}\ge0\) even for arbitrary real shifts.

All active gap pairs receive \(-1\). Expanding \(\mathbb E w=1-3g+3\mathbb E d_i^2-Z\) and \(\mathbb E W_{\ell i}W_{\ell j}G_{ij}=g-2\mathbb E d_i^2+Z\), (1) equals
\[
 \boxed{\max\mathscr L=6\sigma^2-4Z
        =(6V_*-4\cdot49152)/N^3=-56655488/215798547627.}           \tag{2}
\]
The reverse inequality uses the zero primal coefficients, \(\lambda=t=0\). This proves optimality, including for any subdictionary. The witness exploits a tiny third mass in a gap triangle. A subset cannot give the three spokes equal coefficients.

### 1.3. PROVED · The missing square and a stronger separation

For the actual vector problem, expansion using the row squares gives
\[
 D=\tfrac32\sigma^2-Z+\tfrac34\mathbb E G_{ij}W_{\ell i}W_{\ell j}
                        (1+\langle u_{\ell i},u_{\ell j}\rangle)
 \quad(h\ge0).
\]
At each of \(4,5\), on spokes \(0,2,6\), PSD and the boxes imply
\(\sum_{i<j}(1+\langle u_{\ell i},u_{\ell j}\rangle)\ge3/2\)
by squaring the **unweighted** sum. Their least pair mass product is 64. The contribution in units \(N^{-3}\) is at least
\((3/4)\cdot448\cdot2\cdot64\cdot(3/2)=64512>49152\).
The dual star has all three correlations \(-1\), hence its unweighted sum has formal square \(-3\). This identifies the exact local PSD obstruction, without any use of the conjecture.

Even requiring \(F_\ell(I_\ell)=\delta_\ell,\ |f|\le1\) and testing every shift does not fix this subset scheme. Use the feasible scalar field above as \(f\). At \(4,5\) raise \(V^\ell_{02}\) by \(1/8192\). At every other pivot raise \(V^\ell_{45}\) by \(e_\ell^2/(2\cdot224^2)\). At the latter pivots the two-spoke block now pays exactly \(e_\ell^2\) when both are included, and a singleton pays more than its required square. At \(4,5\), \(N|F_\ell(Q)|\le\sum_{i\ne4,5}r_i|e_i|/448=254/483<1\). The only nonempty old zero subset there was \(\{0,1,2,3\}\), which gains 2. The triangle tests do not change because all modified pairs are gaps. The new upper bound on \(N^3\max\mathscr L\) is
\[
                 6V_*-4\cdot49152+6\cdot448+3(V_*-448e_4^2)<0 .
\]
This also defeats separate row multipliers in the shift identity since the field has the prescribed means. It makes no claim against arbitrary coefficient vectors inside a square or against the full Gram row equations.

## 2. PROVED · Two-way deletion with an exact price for reversals

Assume a least failing half-diagonal order and its equalized, least-face negative global minimum. Use [Turn 65 §3.4](dag_turn65_global_datg.md) to choose a reciprocal-forest leaf \(v\) with positive deletion bill. Set
\[
 m=x_v,\quad y=x|_{-v},\quad Y=\operatorname{diag}y,\quad s=1-m,\quad
 b=a-m/2,\quad B=C|_{-v,-v},\quad N=BY,\quad P^0=BYB .
\]
These are absolute, unnormalized child units. Let \(c_i=C_{iv}\),
\(d_i=m y_i(c_i-1/2)\), now a **signed demand**, and \(A=\{i:d_i>0\},\ H=\{i:d_i\le0\}\). Write \(k_j=-d_j\) on \(H\). Each \(i\in A\) except possibly the unique reciprocal neighbor has \(C_{vi}=0\). In particular \(P^0_{ji}=(CXC)_{ji}-m C_{jv}C_{vi}\) needs its correction in at most one such column. Keep it everywhere.

The allowable trace increment divided by three is
\[
 \kappa=\frac{s(h-m/2)_+^2-2\operatorname{tr}N^3}{6}
        =\frac{B_v}{6}+\sum_{i\ne v}\pi_i d_i,\qquad
 B_v=m^2(1/4+h-3(CXC)_{vv})+(1-3m)|D|-s(m/2-h)_+^2>0.             \tag{3}
\]
Here \(\pi_i\) are the old row prices. The second expression follows by putting the signed demand into Turn 65 (18), or by expanding the lost trace. With \(U=C'Y,\ L=U-N\), the linear terms in that bill are exactly \(\sum_{ij} y_iL_{ij}P^0_{ji}-\sum_i\pi_i d_i\). Any legal child \(U\) of floor \(b\) must satisfy
\((\operatorname{tr}U^3-\operatorname{tr}N^3)/3\ge\kappa\)
by smaller-order validity. Positivity of \(B_v\) alone does not determine the sign of \(\kappa\), since the demands in (3) are signed.

### 2.1. PROVED · A direct child and the obstruction to its existence

Change only pairs \(i\in A,j\in H\). In pair mass units let
\[
 g_{ij}=y_i y_j(1-B_{ij}-B_{ji}),\quad l_{ij}=y_i y_j B_{ji}.
\]
Fill new gaps \(0\le u_{ij}\le g_{ij}\) and reverse old flow \(0\le r_{ij}\le l_{ij}\). Increase \(B_{ij}\) by \(p_{ij}/(y_i y_j)\), \(p=u+r\), and decrease \(B_{ji}\) by \(r_{ij}/(y_i y_j)\). Require
\[
 \sum_j p_{ij}=d_i,\qquad \sum_i r_{ij}\le k_j .                  \tag{4}
\]
The pair caps and both sets of row floors now hold. The leaf enters through its actual column, so every reversal uses only surplus left by the deletion. There is no need to forbid the exceptional reciprocal pair.

This construction is possible exactly when, for every \(S\subseteq A\),
\[
 \sum_{i\in S}d_i\ \le\
 \sum_{i\in S,j\in H}g_{ij}
       +\sum_{j\in H}\min\left(k_j,\sum_{i\in S}l_{ij}\right).     \tag{5}
\]
Indeed supply each row directly by its gap capacities and additionally through donors of capacity \(k_j\) and arcs of capacity \(l_{ij}\). Minimizing a source cut over the donor side gives (5). This criterion characterizes the direct moves (4). A more general child can use a decrease in one deficient row to free capacity for another transfer. Its feasibility is handled by (10).

### 2.2. PROVED · Negative curvature and a quantitative dual obstruction

Put \(a_{ij}=P^0_{ji},\ z_{ij}=P^0_{ji}-P^0_{ij}\). The exact trace increment divided by three for (4) is
\[
\begin{split}
 \Psi(u,r)&=\sum_{ij}(a_{ij}u_{ij}+z_{ij}r_{ij})-\mathcal S(p,r),\\
 \mathcal S(p,r)&=\sum_{j\in H}\frac1{y_j}\sum_{i,k\in A}
               p_{ij} r_{kj} B_{ki}
       +\sum_{i\in A}\frac1{y_i}\sum_{j,l\in H}
               r_{ij}p_{il}B_{lj}.                               \tag{6}
\end{split}
\]
In fact \(L=U-N\) is off-block, with entries \(p_{ij}/y_i,-r_{ij}/y_j\). Thus \(\operatorname{tr}L^3=0\), and \(\operatorname{tr}(NL^2)=-\mathcal S\). All products in the saving are nonnegative. In particular the two diagonals give
\[
 \mathcal S\ge\sum_{ij}\tfrac12(1/y_i+1/y_j)r_{ij}^2 .
\]
This saving is present even if there are no other interactions.

When (5) holds, put \(R_i=(d_i-\sum_jg_{ij})_+\) and
\(D_i^0=\sum_{j:l_{ij}>0}2y_i y_j/(y_i+y_j)\).
A zero denominator forces \(R_i=0\) and contributes zero. At a negative minimum it is necessary that
\[
\begin{aligned}
 \max_{\alpha\ {\rm free},\ \beta\ge0}\bigg[
 &\sum_i d_i\alpha_i-\sum_j k_j\beta_j
  -\sum_{ij}g_{ij}(\alpha_i-a_{ij})_+
  -\sum_{ij}l_{ij}(\alpha_i-\beta_j-z_{ij})_+\bigg]\\
 &\hspace{20mm}\ge\kappa+\sum_i R_i^2/D_i^0 .                     \tag{7}
\end{aligned}
\]
The maximum equals the least linear cost in (6) by dualizing (4) and minimizing each bounded variable separately. Apply the exact child inequality to its optimizer and use weighted Cauchy on each reversal row. Thus even the cheapest rerouting must pay for the forced quadratic saving. In particular, if a feasible routing has linear cost at most \(\kappa\) and uses any reversal, it contradicts minimality strictly.

### 2.3. PROVED · Removing the feasibility escape and computing the exact obstruction

The following larger family permits either sign of change on every cross pair, including chains that (4) does not use. It works on **any** bipartition \(A,H\) of the survivors. A single scalar \(t\) controls how much the frozen interior must change. On the two diagonal blocks use
\[
      B(t)=(1-t)B+tJ/2,\qquad 0\le t\le t_0=m/(m+g).
                                                                    \tag{8}
\]
Here \(g=1-2a\). Keep the cross rates completely free. For \(i\) in side \(S_i\) let
\[
       q_i(t)=y_i\left(b-\sum_{j\in S_i}B(t)_{ij}y_j\right)_+ .
\]
Choose pair allocations \(p_{ij},q_{ji}\) on \(i\in A,j\in H\) with
\[
 p_{ij},q_{ji}\ge0,\quad p_{ij}+q_{ji}\le y_i y_j,\quad
 \sum_j p_{ij}=q_i(t),\qquad \sum_i q_{ji}=q_j(t).                \tag{9}
\]
Divide the allocations by \(y_i y_j\) to obtain the two rates. Exact demand suffices because surplus cross allocations can simply be removed, decreasing every nonnegative return. The necessary and sufficient cuts for (9) are
\[
 \boxed{\quad
   \sum_{i\in S}q_i(t)\le
       \sum_{\substack{i\in A,j\in H\\\{i,j\}\cap S\ne\varnothing}} y_i y_j
       \quad(S\subseteq A\cup H).\quad}                          \tag{10}
\]
Send supply from each pair to its two endpoints. These are its flow cuts. Equivalently use the untruncated affine demands for all subsets, since deleting nonpositive terms can only reduce the incident capacity. Thus the first feasible \(t\) is obtained by intersecting explicit half-lines. At \(t_0\) the full interpolation, including the cross pairs, works because each old deficit per unit mass is at most \(m/2\) and the constant row has surplus \(g/2\). Trimming then gives (9). For \(g>0\), this already guarantees feasibility before complete replacement. In a negative minimum \(g>0\) follows from the row-square identity with \(G=0\).

Write \(U=H_t+K\) in weighted matrix units, \(H_t\) block diagonal and \(K\) off-block with entries \(p_{ij}/y_i,q_{ji}/y_j\). The **exact** obstruction to beating the bill anywhere in this family is
\[
 \boxed{\quad \min_{t,\,(9)}
      [\,2\operatorname{tr}H_t^3+6\operatorname{tr}(H_tK^2)\,]
                         \ \ge\ s(h-m/2)_+^2 .\quad}             \tag{11}
\]
The point of (11) is that it reduces to linear systems and univariate signs. There is no optimization over a general cubic child. The odd powers of the off-block part have zero trace in the expansion. The remaining expression is quadratic in the allocations, even when the cross capacities are saturated in both directions.

Here are finite evaluation rules, including singular faces. For fixed \(t\), enumerate faces of (9), writing their affine hull in independent equations \(Ez=e\) and the objective as \(c+l^Tz+z^THz/2\), \(H=H^T\). Solve
\[
                    Ez=e,\qquad Hz+l=E^T\gamma .                \tag{12}
\]
Keep only solutions meeting the face inequalities. The value is constant on such a solution space, since the difference is tangent and orthogonal to both gradients. A global minimum lies in the relative interior of some face and satisfies (12). Equivalently one may **discard all faces without positive definite reduced Hessian** except points. Choose a minimizing face of least dimension. A negative direction contradicts minimality and a null direction gives a constant line to a smaller face. In particular the remaining saturated two-way pairs cannot contain a circuit. A skew unit circulation in pair units has quadratic coefficient in \(\operatorname{tr}U^3/3\) equal to
\(-\sum_{j\ {\rm on\ circuit}} G'_{j^-,j^+}/y_j\le0\)
by expanding its two opposite entries at each row. Here \(G'=J-C'-C'^T\).

For varying \(t\), split at demand breakpoints. Enumerate independent active equations from the same fixed list, checking every omitted equation and inequality. On each face with positive definite reduction the bordered system is invertible and its solution is rational in \(t\) by determinants. Point faces use the independent equations alone. Check the signs of the determinant, reduced principal minors, feasibility tests and objective minus target, clearing denominators with their signs. Include the real roots and interval endpoints as individual cases, ignoring identically zero polynomials. On open cells the signs are constant. This gives an exact finite test of (11) for rational or real algebraic data. For rational data at a fixed rational \(t\) only rational linear algebra is needed. The same fixed-parameter method computes the full minimum of (6) on (4), without replacing its products by bounds.

### 2.4. PROVED · An exact obstruction over all children at the deleted masses

There is a larger finite test if one allows quadratic equations instead of the linear systems in (12). It removes the restriction to a single cut. It uses **at most one candidate per discrete pair pattern**, with unknowns only for paths joining two rows with partially filled gaps.

First trim all off-diagonal rows to totals
\(\sum_{j\ne i}y_i y_j C'_{ij}=y_i(b-y_i/2)_+\).
The loop is fixed. Trimming preserves legality and cannot increase the objective. For each pair mark which of its three shares \(C'_{ij},C'_{ji},1-C'_{ij}-C'_{ji}\) are positive. Choose a minimizing child in a face of least dimension. The reduced Hessian must be positive definite there. Indeed a zero quadratic direction at a stationary point also has zero cubic term by two-sided minimality, so the line is constant to a boundary. By the circulation calculation above, **all** reciprocal pairs form a forest, also when the pair has slack. A row has at most one positive exit on a slack pair because a two-sided exchange of two such exits has only one nonzero row and square zero. These are the fixed-floor versions of [Turn 53 §4](dag_turn53_global_datg.md).

Keep just patterns passing those two tests. In the forest of **saturated** reciprocal pairs, include isolated vertices. In a component with \(k\) rows having a positive slack exit, the exact tangent dimension is \((k-1)_+\). Indeed in pair mass units each tree edge can only reverse, and each positive slack exit is independently variable. Summing the row equations forces the \(k\) exit changes to sum to zero. Conversely that condition uniquely determines the tree flow by leaf elimination. For \(k>0\) fix one reference exit. Each other exit gives one basis direction by adding one there, subtracting one at the reference, and balancing on the unique tree path. This works even if both directions of a slack pair vary, since the unused share is strictly positive.

Write \(U(z)=U_0+\sum_\nu z_\nu L_\nu\) in these coordinates, dividing each row of a pair-mass direction by \(y_i\). Discard inconsistent patterns. Keep a feasible point in the relative interior only if
\[
 \operatorname{tr}(U^2 L_\nu)=0\quad(\text{all }\nu),\qquad
 \big[\operatorname{tr}U(L_\nu L_\mu+L_\mu L_\nu)\big]_{\nu,\mu}
                      \succ0 .                                    \tag{12a}
\]
For a point face the tests are empty. These are quadratic equations with an affine Hessian. Two different retained points are impossible. On their segment the Hessian would stay positive definite by convexity, so the directional derivative would strictly increase between two zeros. Thus the exact obstruction for **every legal child** with these masses and floor is that every retained point has \(2\operatorname{tr}U^3\ge s(h-m/2)_+^2\). Necessity holds for each point, and sufficiency follows since the least-face minimizer is among them. For algebraic data the signs are decidable by real polynomial elimination using leading principal minors in (12a). The number of patterns can be exponential. This test has no numerical stationary-point assumption.

**BARRIER · What remains.** A negative minimum must pass (11) on every cut at the selected leaf. For the direct moves it must exhibit a failed cut (5) or pay (7) and the full saving in (6). The positive bill cannot be contradicted by feasibility alone. In (11) the interior interpolation can already raise the frozen trace, and the mixed trace is nonnegative. The exhaustive obstruction (12a) still needs a theorem forcing a cheaper pattern from the parent data.

## 3. PROVED · An entrywise Fredholm inequality with an exact converse

Fix an arbitrary root of mass \(m\), exterior masses \(y\) of sum \(1-m\), and exterior \(N=BY\) with \(B\ge0,\ B+B^T\le J\). In this section take equalized rows at absolute score \(a\), allowing the full soft diagonal. For a fixed weighted root loop \(\gamma\in[0,m/2]\), write
\[
 M(p)=\begin{pmatrix}\gamma&p^T\\d&N\end{pmatrix},\qquad
 d=a\mathbf1-N\mathbf1,\qquad
 0\le d_i\le m,\quad
 p\in\mathcal P=\{0\le p_i\le k_i=y_i(1-d_i/m),\
                       \sum p_i=L=a-\gamma\}.                     \tag{13}
\]
Use only nonempty boxes with the prescribed sum. These are exactly all legal completions. In particular the available exit measure is smaller where the forced entrance is larger. No reversibility or uniformity is assumed.

### 3.1. PROVED · One scalar price on the positive real axis

Let \(F_M(R)=\sum_{j\ge3}\operatorname{tr}(M^j)R^j/j\) and \(0<R<1/a\). Form
\[
 f=(I-RN)^{-1}d\ge d,\qquad K_p=\gamma R+R^2p^Tf .
\]
The inequalities are entrywise, by the Neumann expansion. Moreover
\[
              1-K_p=(1-aR)(1+R p^T(I-RN)^{-1}\mathbf1)>0.        \tag{14}
\]
This follows by substituting \(d=a\mathbf1-N\mathbf1\). The Schur determinant and the two subtracted traces give
\[
 F_{M(p)}-F_N=-\log(1-K_p)-\gamma R-\gamma^2R^2/2-R^2 p^Td .
\]
For a price vector \(z\) let
\[
 \mathcal W(z)=\max_{\theta\in\mathbb R}
        \left[L\theta-\sum_i k_i(\theta-z_i)_+\right].
\]
This is the minimum of \(p^Tz\) on (13), obtained by filling from the lowest price. Define
\[
 \mathcal A_R(\tau)=1-\tau+\log\tau+
      (\tau-1)\gamma R-\gamma^2 R^2/2+R^2\mathcal W(\tau f-d).
\]
Then
\[
 \boxed{\quad F_{M(p)}(R)\ \ge\ F_N(R)+\max_{\tau\ge1}\mathcal A_R(\tau),
 \qquad \min_{p\in\mathcal P}F_{M(p)}(R)=
                      F_N(R)+\max_{\tau\ge1}\mathcal A_R(\tau).\quad}    \tag{15}
\]
This is a lower bound using only the exterior, the loop and the score. All the sorted prices are nonnegative. For **every** \(\tau\ge1\) the complete slack is
\[
 u-1-\log u+R^2[p^T(\tau f-d)-\mathcal W(\tau f-d)],\qquad
 u=\tau(1-K_p).
\]
Both terms are nonnegative. At a minimizing \(p_*\) take \(\tau_*=(1-K_{p_*})^{-1}\). First-order optimality of the differentiable convex function in (13) says \(p_*\) minimizes the linear price \(\tau_* f-d\). Both slacks vanish. Equivalently \(\tau_*\) is the root diagonal of the full resolvent. It is bounded above by \(1/(1-aR)\) by (14). Price ordering changes only at crossings of the affine functions \(\tau f_i-d_i\), so on each cell the objective is a logarithm plus an affine function. Endpoints and the single possible stationary point suffice. This avoids replacing either the positive resolvent or its logarithm by a spectral bound.

### 3.2. PROVED · Only two scalar moments remain through cutoff seven

The real-axis optimizer can vary with \(R\). One cannot compare individual coefficients by taking the maximum in (15). There is a separate exact coefficient construction.

Put \(H=(qa-1)_+\), \(J_q(N)=[R^q]e^{HR}F_N(R)\), \(G_q(H;M)=J_q(M)-H^{q-1}/q!\), and write
\[
 t_j=p^TN^j d,\qquad K_p(R)=\gamma R+\sum_{j\ge0}t_jR^{j+2}.
\]
Let \(k=\lfloor q/2\rfloor-1\). Condition on \(t_0,\ldots,t_{k-1}\) in the image of (13), and put
\[
 K_0=\gamma R+\sum_{j<k}t_jR^{j+2},\qquad
 A_q=[R^q]e^{HR}\left(-\log(1-K_0)-\gamma R-\gamma^2R^2/2
                                 -\mathbf1_{k>0}t_0 R^2\right),
\]
\[
 z_q=\sum_{j=k}^{q-2}
      \left([R^{q-j-2}]\frac{e^{HR}}{1-K_0}\right) N^jd
           -\mathbf1_{k=0}\frac{H^{q-2}}{(q-2)!}d .
\]
The price is entrywise nonnegative, including the subtraction when \(q=3\). Since \(2(k+2)>q\), the square of the unconditioned tail cannot enter. Consequently
\[
 J_q(M(p))=J_q(N)+A_q+p^T z_q .
\]
The following exact test eliminates the incident rates. Write \(D_k\) for the matrix with columns \(d,Nd,\ldots,N^{k-1}d\), empty if \(k=0\). Then
\[
\boxed{\begin{aligned}
 \min_p G_q(H;M(p))={}&J_q(N)-H^{q-1}/q!\\
 &+\min_{t\in D_k^T\mathcal P}
 \left[A_q+\max_{\lambda\in\mathbb R^k}
        \left(\lambda^T t+\mathcal W(z_q-D_k\lambda)\right)\right].
\end{aligned}}                                                     \tag{16}
\]
This is LP duality on the fiber \(D_k^Tp=t\). The minimum is over zero parameters at 3, one at 4 and 5, and two at 6 and 7. In a fixed fiber an optimal exit vector has at most \(k+1\) coordinates strictly between their pair bounds, by taking a vertex. At a fixed-order global minimum of an individual cutoff with fixed masses, score and diagonals, minimize additionally the dimension of its feasible face. Then **every** row has at most \(k+1\) positive off-diagonal exits on slack pairs. Otherwise a two-sided change in just that row fixes its sum and \(k\) moments. Its cost is affine, hence constant at a minimum, and one can reach a smaller face. The same argument fixes only \(p^Tf\) for the real logarithm, giving at most two such exits. These are simultaneous sparsity statements at one objective, not a common optimizer for different objectives.

**PROVED · The count of conditioning moments is sharp for affine fibers.** For \(q\ge4\), in moment coordinates \(t_0,\ldots,t_{q-4}\) the Hessian of the star cost is
\[
 H_{ij}^{\rm star}=[R^{q-4-i-j}]\,e^{HR}(1-K_p)^{-2},
\]
with negative subscripts giving zero. This follows by differentiating the logarithm twice. Its antidiagonal is all ones and entries beyond are zero. Continuously taking all earlier entries to zero preserves the nonzero determinant. The reversal matrix at the endpoint has \(\lceil(q-3)/2\rceil=k\) positive eigenvalues, so every such Hessian has a positive subspace of dimension \(k\).

This obstruction occurs on the feasible domain. With at least \(q-2\) exterior sites and \(a\in(1/3,1/2)\), start with all rates equal to \(a\) and fix the masses and root loop. Small arbitrary perturbations of the exterior admit interior completions in (13) by strict pair slack. Generically \(\mathbf1,d,Nd,\ldots,N^{q-4}d\) are independent. By the formula for \(d\) this is the independence of \(\mathbf1,N\mathbf1,\ldots,N^{q-3}\mathbf1\). A maximal minor is a nonzero polynomial, as seen by evaluating on a diagonal matrix with distinct entries. Thus the moment map on the sum-preserving tangent space is onto. Fewer than \(k\) additional linear statistics leave a nonzero direction in a lifted positive subspace, precluding affinity on every fiber. This is a lower bound for this elimination method only.

For \(a\ge1/3\), apply (16) only for \(3\le q\le7\). By [Turn 65 (21)–(23)](dag_turn65_global_datg.md), their universal nonnegativity is equivalent to all the integer cutoffs and implies the full real-axis sign via
\[
 \sum_{q\ge3}G_q(qa-1;M)(Re^{-aR})^q
 =\frac{e^{-R}}{1-aR}(F_M(R)-\mathcal B(R,a)),\qquad
 \mathcal B=(1-aR)(e^R-Re^{(1-a)R}+(1/2-a)R^2e^{(1-2a)R}-1).
\]
Equations (13)–(16) apply for other scores as well, with the clipped cutoff and without that five-test inference.

### 3.3. PROVED · An exterior-only comparison between deletion and reinsertion

At three the price in (16) simplifies to \((N+\gamma I)d\), with constant \(\gamma^3/3\). Put
\[
             I_v=\gamma^3/3+\mathcal W((N+\gamma I)d).
\]
Thus the smallest cubic on reinsertion is exactly \(2\operatorname{tr}N^3+6I_v\). This recovers the cubic sorting in [Turn 60 (25)](dag_turn60_global_datg.md) as the leading coefficient of the entrywise problem. At a negative half-diagonal minimum the root must attain this price with \(\gamma=m/2\). Otherwise changing only its exits improves the minimum.

For any cut of the exterior define \(J_v\) as the minimum in (11) minus \(2\operatorname{tr}N^3\), divided by six. **Both \(I_v\) and \(J_v\) are computed without the old exits from \(v\)**. Combining (3), (11) and (16) gives the required strict separation
\[
 \boxed{\quad J_v-I_v\ \ge\
   \frac{s(h-m/2)_+^2-h^2+|D|}{6}
       \ >\ \frac{s(h-m/2)_+^2-h^2}{6}.\quad}                    \tag{17}
\]
It must hold at every cut, in particular at the leaf with the positive bill. The first inequality uses smaller-order validity, while the strict second one needs only the negative sign. A universal reverse comparison at even one such deletion would contradict the minimum. The fixed exterior alone need not supply a positive return at the new threshold because some of its rows have lost more than \(m/2\).

**BARRIER · Analytic sign.** The resolvent and pair capacities give exact sorted prices, but no lower bound here forces the exterior trace plus those prices to reach the target in (15) or (16). At three the remaining issue is already visible in (17). The prices can concentrate on cheap exits while the child must repair several rows sharing capacity. Neither entrywise positivity nor the scalar tangent slack bounds this difference. The full PSD relaxation, the universal scalar sign and unrestricted all-\(q\) closure remain **OPEN**.

**PROVED · Reproduction.** The [standalone lab](dag_turn66_global_datg_lab.py) uses integers, rationals and symbolic identities. It checks the exact dual and its stronger variant, all subset and cut conditions of the witness, the PSD repair, the deletion algebra, the resolvent slack identity and the cutoff expansion through seven.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn66_global_datg_lab.py
~~~


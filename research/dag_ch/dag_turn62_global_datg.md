# Turn 62 · What a negative cubic minimum must pay for deletion

**OPEN · Main target.** I do not prove the unrestricted Fredholm–binomial inequality or its sharp cubic coefficient. The supercritical real-axis assertion in [Turn 61, (20)](dag_turn61_global_datg.md) remains open here. Each label governs the statement and argument that follow it. The [standalone lab](dag_turn62_global_datg_lab.py) checks the finite certificates.

**PROVED · Main findings.** The factor \(n\) in Turn 61, (13) is correct. The smaller-order premise prevents passing it through blowup. At a negative cubic minimum, weight stationarity cancels the first-order benefit of mass release. What remains is an exact integral of the missing capacity at each price. A light leaf must have a strictly positive shortage, quantified in (9) below. The same calculation works for simultaneous deletions and, with the correct diagonal convention, partial redistribution.

**KILLED · Two inferences.** There are arbitrarily large, tight, fully stationary examples where **every** one-vertex rectangle fails to recover equality, even with optimization over the cut, retained mass and score. The optimal loss is explicit. A simultaneous deletion attains equality. Separately, the Hermitian identity with the ordinary symmetric part in [Neon Round 4, Theorem 3](neon_fredholm/neon_fredholm_round4_report.md) needs a correction for unequal column scores. The corrected symmetric term itself clears every cutoff at the scores of interest.

## 1. PROVED · Audit of the factor \(n\)

Write \(X=\operatorname{diag}(x)\), \(M=CX\), \(T_j=\operatorname{tr}M^j\), \(x>0\), \(\sum x_i=1\), \(C\ge0,\ C+C^T\le J\). For the sharp problem one can delete zero masses and equalize rows downward to \(Cx=a\mathbf1\) in the full soft model. The functions used below are
\[
 F_M(R)=-\log\det(I-RM)-RT_1-R^2T_2/2,\qquad
 H_q(M;h)=[R^q]e^{hR}F_M(R),\qquad
 G_q(h;M)=H_q(M;h)-h^{q-1}/q!.
\]
The target uses \(h_q=(qa-1)_+\). At three, \(6G_3=2T_3-h_3^2\). Throughout this section suppose \(a>1/q\), \(T_1=\cdots=T_q=0\), and **all smaller-order soft inputs pass the sharp cutoff \(q\)**. At three, the vanishing of \(T_3\) alone does not exclude digons.

In block order at \(v\) write
\[
 M=\begin{pmatrix}0&u\\ w&N\end{pmatrix},\qquad
 m=x_v,\quad w_i=m C_{iv},\quad u_j=x_j C_{vj}.
\]
Let \(I=\{i:w_i>0\}\), \(O=\{j:u_j>0\}\). They are disjoint and \(C_{ji}=0\) for \(j\in O,i\in I\), by the vanishing of the second and third traces. If \(I\) is empty, deletion and normalization alone contradict the premise. For a probability row \(\xi\) on \(O\), use
\[
          y_j=x_j+m\xi_j,\qquad U=N+w\xi .
\]
The child has total mass **one**, and \(U\mathbf1=a\mathbf1\). On \(I\times O\) the reverse rates vanish and \(U_{ij}\le x_j+m\xi_j\). All other rates weakly decrease. Thus \(U\operatorname{diag}(y)^{-1}\) is legal. Keeping the old masses in the rate denominator would invalidate this argument.

A word of length \(j\le q\) using \(k>0\) added entries lifts to a walk of length \(j+k\) with \(k\) visits to \(v\). Splitting there yields \(j+k\ge k(q+1)\). Necessarily \(j=q,\ k=1\). Hence \(T_j(U)=0\) for \(j<q\), and
\[
 \frac{T_q(U)}q=\xi N^{q-1}w\ \ge\ \frac{h_q^{q-1}}{q!}.
\]
The last step applies the smaller-order conjecture at score \(a\). The right side contains no \(m\). Taking point masses and then multiplying by \(u\) gives
\[
 \boxed{\quad
 m(N^{q-1} C_{-v,v})_j\ge h_q^{q-1}/q!\quad(j\in O),\qquad
 (M^{q+1})_{vv}=uN^{q-1}w\ge a h_q^{q-1}/q! .
 \quad}                                                         \tag{1}
\]
The factor \(m\) remains on the **left**. The upper bound \((M^{q+1})_{vv}\le m a^q\) follows from the last column and the row sums of \(M^q\). Consequently
\[
 x_v\ge\frac{h_q^{q-1}}{q!a^{q-1}},\qquad
 n\,a h_q^{q-1}/q!\le T_{q+1}\le a^q,\qquad
 n\le q!(a/h_q)^{q-1}.
\]
In particular at three \(n\le6a^2/h_3^2\). The argument applies to a first failure with those zero traces, under the indicated induction premise.

### 1.1. KILLED · Blowup as a way to retain minimality

Replace each site by \(k\) identical copies, dividing its mass equally. The weighted matrix becomes \(M\otimes (J_k/k)\). Its scores and all traces are unchanged. Each corresponding rooted return is divided by \(k\). The original failing kernel is already a smaller-order failure. More concretely, merging any two identical copies preserves the failure on one fewer site. Even the specific bypass premise fails for large \(k\). Choosing \(\xi=u/a\) in the expanded kernel yields
\[
 G_q(h_q;U)=\frac{(M^{q+1})_{vv}}{ka}-\frac{h_q^{q-1}}{q!}<0
\]
for sufficiently large \(k\). Thus applying (1) after blowup assumes positivity of a child whose defect the construction computes to be negative. Minimality among triangle-free graphs alone would also be insufficient, since the bypass can create triangles.

### 1.2. PROVED · A stronger order test at three from diagonal compensation

Assume the same premise at \(q=3\) in the **full** soft domain \(0\le C_{ii}\le1/2\). Take a lightest vertex, of mass \(m\), and put \(s=1-m,\ h=3a-1\). Without restoring any mass, set
\[
 d_i=(w_i-m/2)_+,\quad U=N+\operatorname{diag}(d_i),\quad b=a-m/2.
\]
This is legal since \(d_i\le m/2\le x_i/2\). The scores reach \(b\), and the only cubic returns are the diagonal cubes since the original input has neither digons nor triangles. Smaller-order validity gives
\[
 s(h-m/2)_+^2\le 2\sum_i d_i^3,\qquad
 h\le m/2+\sqrt{2\sum_i d_i^3/s}
 \le \frac m2\left(1+\sqrt{\frac{m|I|}{s}}\right)<m.             \tag{2}
\]
The last inequality uses the nonempty disjoint \(O\) and \(x_i\ge m\). Hence \(nh<1\). In particular a strictly supercritical uniform binary outregular example cannot be a first failure of the **soft** inequality, since \(nh=3d-n\) would be a positive integer. This does not eliminate smaller failures with nonzero trace, or give the missing smaller-order premise.

### 1.3. PROVED · Linear order bound at every cutoff

For each \(q\ge3\) define \(\theta_q\) as the unique positive solution of
\[
       t^{q-1}=\sum_{j=3}^q\frac{q!}{j(q-j)!\,2^j}\,t^{q-j}.
\]
After division by \(t^{q-1}\) the right side decreases strictly from infinity to zero. Under the hypotheses of §1 the same diagonal repair yields
\[
                  n h_q<q/2-1+\theta_q .                         \tag{2a}
\]
Indeed \(\operatorname{tr}U^j=\sum_i d_i^j\) for every \(j\le q\). Erasing loop steps in any other contributing walk would produce a shorter original return. Write \(t=(qb-s)_+/m=(h_q/m-q/2+1)_+\). When \(t>0\), apply the smaller-order inequality to \(U/s\) and multiply by \(q!s^q/m^{q-1}\). This gives
\[
 s\,t^{q-1}\le
 \sum_{j=3}^q\frac{q!}{j(q-j)!}t^{q-j}\sum_i d_i^j/m^{j-1}
 \le m|I|\sum_{j=3}^q\frac{q!}{j(q-j)!\,2^j}t^{q-j}.
\]
Since \(m|I|<s\), we have \(t<\theta_q\), also true at \(t=0\). Now \(nm\le1\) proves (2a). In particular \(\theta_3=1/2\). The proof never assumes that the repaired child has zero short returns.

**PROVED · Distinguishing a first failure from its minimum.** A loopless digon-free zero-trace failure would not itself minimize the cubic at its order in the full domain. Adding a weighted diagonal \(\epsilon I\), \(0<\epsilon\le\min_i x_i/2\), increases \(T_3\) by \(n\epsilon^3\) and increases the squared target by \(6h\epsilon+9\epsilon^2\). Small \(\epsilon\) strictly improves the defect. The minimum used below is therefore a different object.

## 2. PROVED · Which prices belong to the finite problem

Write
\[
 h=3a-1,\quad T=T_3,\quad D=2T-h^2,\quad
 G=J-C-C^T,\quad P=CXC,\quad t_i=(CXCXC)_{ii}.
\]
Use a least failing order and a global negative minimum at that order, varying the score and all masses. The conditional leaf result uses \(0<h<1/8\) at this minimum, as in the question. Do not minimize only in an open interval and then assume all other scores valid.

There are two legitimate choices of domain.

* In the **half-diagonal** problem take \(C_{ii}=1/2\). [Turn 53 §4](dag_turn53_global_datg.md) gives equalization, positive masses, and after minimizing face dimension a forest of bidirectional pairs and at most \(n-1\) positive slack off-diagonal entries. The count \(2n-2\) bounds exceptional **unordered pairs**. Universal validity in this domain suffices for the full problem. For example, approximate a general cell by many equal copies with the old within-cell rate between distinct copies and \(1/2\) on each individual diagonal. Scores do not decrease and the trace converges to the original one.
* In the **full soft** problem at its own least failing order, the same first-order equations hold, also on the diagonal. Arbitrary downward changes of rates under a head mass increase are legal. One cannot import the forest proof without its half-diagonal hypothesis.

In either case the KKT equations on distinct sites are
\[
 \begin{gathered}
 \pi_i\ge0,\quad \sum_i x_i\pi_i=h,\qquad
 (C^TX\pi)_i=t_i+\tau,\quad \tau=ah-T,\\
 P_{ji}+b_{ij}\ge\pi_i,\quad
 C_{ij}>0\ \Longrightarrow\ P_{ji}+b_{ij}=\pi_i,\quad
 b_{ij}=b_{ji}\ge0,\quad G_{ij}b_{ij}=0 .
 \end{gathered}                                                   \tag{3}
\]
Indeed the rate and mass derivatives of \(2T\) are \(6x_ix_jP_{ji}\) and \(6t_i\), respectively. Use row multipliers \(6x_i\pi_i\), pair multipliers \(6x_ix_j b_{ij}\), and take the \(x\)-average to determine the mass multiplier. Moving rates into the strict interior of the allowed pairs and decreasing the score fast enough gives constraint qualification. The same reasoning uses the single cap \(C_{ii}\le1/2\) when it is variable.

An exact reverse law here is \(\nu_i=x_i\pi_i/h\), \((C^T\nu)_j=a+(t_j-T)/h\). In particular \(\tau=h(1-a)/2-D/2\). For later use put \(\beta_{ij}=C_{ij}(\pi_i-P_{ji})\), **including** \(\beta_{ii}\). Then
\[
       \sum_i x_i\beta_{ij}=\tau.                                 \tag{4}
\]
Every off-diagonal \(\beta\) is nonnegative. The diagonal is nonnegative in the full domain, and can have either sign with prescribed half diagonal.

**BARRIER · Quantifiers.** [Turn 56 §1](dag_turn56_global_datg.md) bounds the price of an optimal insertion game, with a limiting reverse law along near-infima. It does not identify arbitrary finite KKT multipliers with those game prices. For the repair tails that have a gap we have the direct cap \(\pi_i\le P_{ji}\le a\) at any such gap \(ij\), from (3) and the row of \(j\). No limiting-game assumption enters below.

## 3. PROVED · Plugging the parent into the exact repair dual

First release all of vertex \(v\) at unchanged absolute score. Write \(m=x_v\), \(s=1-m\), \(I=\{i\ne v:C_{iv}>0\}\), \(B=V\setminus(I\cup\{v\})\). Every deficient row must be a tail. **Every allowable head has \(C_{jv}=0\)**, so
\[
             (N^2)_{ji}=x_i(P_{ji}-m C_{jv}C_{vi})=x_iP_{ji}
             \qquad(j\in B).                                     \tag{5}
\]
At score \(a\), with no mass retained, these maximal heads are optimal among all rectangles. An additional nondeficient tail needs no change, and (3) already optimizes its old cross entries at fixed sum. Moving it to the heads enlarges the options for the deficient rows. If \(B\) is empty and a deficit is positive, the repair is infeasible.

For \(i\in I\) define \(d_i=m C_{iv}\) and
\[
 A_{iv}(z)=\sum_{\substack{j\in B,\ G_{ij}>0\\P_{ji}-\pi_i\le z}}
                 x_jG_{ij},\qquad
 E_v=\sum_{i\in I}x_i\int_0^\infty(d_i-A_{iv}(z))_+\,dz .         \tag{6}
\]
An infinite value means infeasibility. Otherwise this is an exact finite sum over sorted breakpoints.

**PROVED · Lower and upper prices.** In Turn 61, (10), using \(\lambda_i=x_i\pi_i\) gives a **lower** bound. Each old positive entry costs at most \(x_i\pi_i\), each available increment at least \(x_i\pi_i\). Thus deleting an old entry to refill it elsewhere cannot improve the minimum. The optimal repair keeps the old entries and fills the cheapest available increments, each of capacity \(x_jG_{ij}\). Integrating the unfilled demand against the price level proves the exact equality
\[
 \boxed{\quad
 \Phi_v(0,a)-P_{0,v}
     =m(t_v+\tau-m C_{vv}\pi_v)+E_v .
 \quad}                                                         \tag{7}
\]
Here \(P_{0,v}\) is the old cost on the rectangle. The term before \(E_v\) is \(\sum_{i\ne v}x_i\pi_i d_i\) by (3). An explicit upper certificate results from any \(z_i\ge0\) with \(A_{iv}(z_i)\ge d_i\), namely \(E_v\le\sum_i x_i d_i z_i\). A maximizing dual threshold can be taken at the last filled cost, which can strictly exceed the parent price.

### 3.1. PROVED · The exact cancellation and the remaining sign

Put \(c=C_{vv}\). The lost trace is \(J_v=3mt_v-3m^2 cP_{vv}+m^3c^3\) by inclusion-exclusion. For a matrix \(U\) on unnormalized mass \(S\) with absolute score floor \(b\) write
\(\mathscr D(U;S,b)=2\operatorname{tr}U^3-S(3b-S)_+^2\). For an optimal repaired child,
\[
 \boxed{\quad
 \mathscr D(U;s,a)=(1-3m)D-m^2 K_v+6E_v,\qquad
 K_v=1-2h+6c(\pi_v-P_{vv})-m(1-2c^3).
 \quad}                                                         \tag{8}
\]
Indeed add \(6(\Phi_v-P_{0,v})-2J_v\) to \(2T\) and subtract \(s(h+m)^2\). The linear term in the change is \(m(6ah-6T-2h+h^2)=-3mD\). In particular, for \(D<0\), the first-order term in Turn 61, (11) after plugging the parent prices is **positive**. The normalized child comparison retains the second-order terms. At fixed half diagonal \(K_v=1-2h+3(\pi_v-P_{vv})-3m/4\).

This also clarifies the mass-release bonus. Feasibility at \(a\) requires \(s\ge2a\) by integrating the child's pair cap. On this domain \(s(h+m)^2>h^2\) for \(m>0\), since its derivative in \(m\) is \((h+m)(2-h-3m)>0\) there. This inequality without feasibility would be false for \(m\) sufficiently close to one.

### 3.2. PROVED · A light forest leaf and the mass-weighted average

A first failure forces \(6E_v\ge(1-3m)|D|+m^2K_v\) at every root, allowing infinite cost. In the half-diagonal problem with \(0<h<1/8\), some leaf or isolated vertex satisfies
\[
 \boxed{\qquad m<1/3,\qquad K_v>1/64,\qquad
        6E_v>(1-3m)|D|+m^2/64 .\qquad}                          \tag{9}
\]
Indeed \(\sum x_i^3\le8T<4h^2<1/16\). Choose the lighter of two vertices of forest degree at most one. Its cube is below \(1/32\). Let \(y\) be the mass of its sole reciprocal neighbor, zero if absent. Then \(P_{vv}\le(m+y)/4\), and hence
\[
 K_v>3/4-(3/4)(2m+y),\qquad
 (2m+y)^3\le(2\sqrt2+1)^2(m^3+y^3)<15/16 .
\]
The last bound gives \((3/4)(2m+y)<47/64\). This proves (9). In particular, at that leaf some incoming row cannot fill its entire demand from gaps of premium at most \(m/(384a)\) if its total incoming tail mass weighted by \(C_{iv}\) is at most \(a\). Without that extra hypothesis use \(m/384\), since \(\sum_i x_i C_{iv}\le1\). This restricts the **total capacity available below the specified premium**.

Writing \(s_k=\sum x_i^k\), the mass-weighted necessary condition is
\[
 6\sum_v x_v E_v\ge (1-3s_2)|D|+(1-2h)s_3
                  +3\sum_v x_v^3(\pi_v-P_{vv})-\tfrac34s_4 .      \tag{10}
\]
Here \(s_2\le\sqrt{s_3}<1/4\). The first term retains the adverse sign. Neither averaging nor the leaf choice supplies the upper bound on (6).


## 4. PROVED · Simultaneous mass changes and an obstruction at every leaf

Let \(0\le z_i\le x_i\) be masses removed, \(m=\sum z_i<1\), \(y=x-z\) and \(w=Cz\). A zero-mass row is omitted. Use tails \(I\) containing all surviving \(i\) with \(w_i>0\) and disjoint heads \(B\) with \(w_j=0\). Put
\[
 \mathcal P(z)=\sum_{i,j}z_i z_j\beta_{ij},\qquad
 \mathcal T(z)=\operatorname{tr}((C\operatorname{diag}z)^3).
\]
Restore the old score \(a\) at every tail by changing the weighted entries on \(I\times B\). The baseline matrix is \(N=C\operatorname{diag}y\) on the survivors. Prices are \(y_iP_{ji}\), since \((C\operatorname{diag}(z)C)_{ji}=0\) whenever \(w_j=0\). The same nilpotence \(E^2=0\) for the rectangle change \(E\) gives exact linear cost in the cubic. Let \(\mathcal E(z)\) be the sum of (6) with tail weights \(y_i\), demands \(w_i\) and gap capacities \(y_jG_{ij}\). For full release of the removed mass,
\[
 \boxed{\begin{aligned}
 \mathscr D(U;1-m,a)={}&(1-3m)D-(1-2h)m^2+m^3\\
                       &-6\mathcal P(z)-2\mathcal T(z)+6\mathcal E(z).
 \end{aligned}}                                                   \tag{11}
\]
Indeed
\[
 \operatorname{tr}N^3=T-3\sum z_i t_i+
       3\sum z_i z_j C_{ij}P_{ji}-\mathcal T(z),\qquad
 \sum_i y_i\pi_i w_i=\sum_j z_j(t_j+\tau)-\sum_{i,j}z_i z_j C_{ij}\pi_i .
\]
Terms with a missing label are included in these original-matrix expansions. The \(t_i\) terms cancel. This proves (11). In particular positive \(\beta_{ij}\) on the removed set help descent.

### 4.1. PROVED · Partial release tests global minimality at the original order

If no label disappears, global minimality gives \(\mathscr D(U;1-m,a)\ge(1-m)^3D\), hence
\[
 6\mathcal E(z)\ge(1-2h+3D)m^2-(1+D)m^3
                            +6\mathcal P(z)+2\mathcal T(z).      \tag{12}
\]
If a label disappears the stronger lower bound zero for the child applies. Formula (12) still holds. The normalized comparison is important when the absolute mass changes.

In the half-diagonal model take **any** vertex \(v\) of reciprocal degree at most one, including an isolated vertex. Set \(z=\epsilon e_v\) with \(0<\epsilon<x_v\). Now \(v\) itself needs a repair of size \(\epsilon/2\). With \(B=\{j:C_{jv}=0\}\), (12) reads
\[
 6\mathcal E(\epsilon e_v)\ge
 \epsilon^2\{1-2h+3D+3(\pi_v-P_{vv})-(3/4+D)\epsilon\}.
\]
The constant in braces at zero is strictly greater than \(13/64\). Indeed if \(y_*\) denotes the possible reciprocal neighbor mass, \(x_v+y_*<(4/16)^{1/3}<2/3\), \(P_{vv}\le(x_v+y_*)/4\) and \(D\ge-h^2>-1/64\).

Consequently **for every such \(v\) there exists \(i\) with \(C_{iv}>0\), possibly \(i=v\), such that**
\[
 \boxed{\qquad
  G_{ij}>0,\quad P_{ji}=\pi_i\quad\Longrightarrow\quad C_{jv}>0
       \quad\text{for every }j .\qquad}                          \tag{13}
\]
Otherwise each affected row has a price-equality gap to an eligible head. All demands fit for small positive \(\epsilon\), one such gap per row, with \(\mathcal E=0\). This contradicts (12). The head may be shared because the caps concern different pairs. A vertex with no such gap automatically supplies the obstruction.

There is also a finite version. At \(\epsilon=x_v/2\), the expression in braces exceeds \(13/64-3x_v/8\). Since \(x_v^3<1/16\) gives \(x_v<2/5\), it exceeds \(17/320\). Thus at least one affected row lacks enough capacity at premiums up to \(17\epsilon/1920\), using \(\sum_i y_i C_{iv}\le1\). This estimate concerns the half-mass move, with the old \(v\) still present.

### 4.2. PROVED · What reallocating mass can buy

In the full soft domain return \(\delta_j\ge0\) to heads, \(\sum_{j\in B}\delta_j=r\le m\), and put \(\mu=m-r\). Keep all weighted entries outside the rectangle fixed. For each tail let \(q_i=\sum_{j\in B}N_{ij}\), \(c_{ij}=1-C_{ji}\), and define
\[
 \begin{split}
 f_i(\lambda;\delta)&=\lambda(q_i+w_i)-
       \sum_{j\in B}(y_j+\delta_j)c_{ij}(\lambda-P_{ji})_+,\\
 \epsilon_i(\delta)&=\max_{\lambda\ge0} f_i(\lambda;\delta)
                                       - f_i(\pi_i;\delta),\\
 \kappa_j&=\sum_{i\in I} y_i\beta_{ij}.
 \end{split}
\]
Restrict to feasible budgets. For \(\delta=0\), \(y_i\epsilon_i\) is the integral contribution in (11). At arbitrary \(\delta\), (3) gives \(c_{ij}(\pi_i-P_{ji})_+=\beta_{ij}\) on cross pairs. The maximum supplies the true minimum cost by the sorted row LP. Thus the optimized defect is
\[
\boxed{\begin{aligned}
 &(1-3\mu)D-(1-2h)\mu^2+\mu^3-6\mathcal P(z)-2\mathcal T(z)\\
 &\qquad+6\min_{\delta}
 \left\{\sum_{j\in B}(\tau-\kappa_j)\delta_j+
                           \sum_{i\in I}y_i\epsilon_i(\delta)\right\}.
\end{aligned}}                                                    \tag{14}
\]
This follows by substituting \(m\tau-\sum_j\kappa_j\delta_j
=\mu\tau+\sum_j(\tau-\kappa_j)\delta_j\) before expanding the target. By (4) the two parts inside the minimum are nonnegative in the full variable-diagonal model. The first measures the column price lost because only a subset of the old tails can exploit the added head mass. The second is the gap between the parent price and the new optimum. In particular, placing all budget at the largest parent \(\kappa_j\) does not generally minimize the sum.

**BARRIER · Prescribed diagonals.** Increasing \(y_j\) while freezing \(N_{jj}=y_j/2\) lowers the corresponding rate below \(1/2\). One cannot invoke half-diagonal induction on this child. To preserve the half diagonal set \(L=\operatorname{diag}(\delta/2)\), supported on heads, and use \(N+L\) as the base. Add the exact trace correction
\[
 3\operatorname{tr}(N^2L)+3\operatorname{tr}(NL^2)+\operatorname{tr}L^3,
\]
and replace each per-unit price \(P_{ji}\) by \(P_{ji}+\delta_j C_{ji}/2\), since the new cross gradient is \(((N+L)^2)_{ji}\). For fixed \(\delta\) the row sorting remains exact. Equations (6)–(13) with no mass returned do not incur this problem.

### 4.3. PROVED · Optimizing over a lowered score

For an arbitrary deleted set, fixed rectangle and variable absolute score \(b\), the frozen head rows must already reach \(b\). The price discount from deleting mass \(z\) is now \((C\operatorname{diag}(z)C)_{ji}\). It can be nonzero because the heads can themselves have lost score. With the original frozen weighted diagonal convention use the actual prices \((N^2)_{ji}\), and impose the affine constraints
\[
 Y_{ij}\in[0,(1-C_{ji})(y_j+\delta_j)],\qquad
 \sum_{j\in B}Y_{ij}+\sum_{k\notin B}N_{ik}\ge b,\qquad
 \delta\ge0,\quad \sum\delta_j\le m,\quad b\ge0
\]
together with the frozen rows. Here \(y\) is the exterior law and deleted labels are omitted. This is a bounded polytope when there is a frozen row. The cost is affine minus \(S(3b-S)_+^2\) with \(S=\sum y_i+\sum\delta_j\).

The global minimum is attained on a vertex or an edge, with at most quadratic equations needed on an edge. Indeed, if a minimizer lies in the relative interior of a face of dimension at least two, a nonzero face direction keeps \(S\) fixed. The cost is concave on the segment in that direction, so one endpoint is at least as good. Iterate. On an edge there is at most one clipping point unless the argument vanishes identically, and the remaining pieces have degree at most three. For \(r=0\) fixed, vertices alone suffice. This is an exact finite reduction, without a grid over parameters or an assertion of polynomial complexity.

### 4.4. PROVED · Combining loop compensation with the rectangle

In the full soft domain fix a cut, redistributed masses and score. Allow the tails to change their own diagonal weighted entries as well. Keep \(N\) for the baseline, write \(p_{ij}=(N^2)_{ji}\), and allow
\(-N_{ii}\le u_i\le y_i/2-N_{ii}\) on the tails. The exact additional trace for the loop changes and cross entries \(Y\) together is
\[
 \sum_{i\in I}\left[
 3u_i(N^2)_{ii}+3u_i^2N_{ii}+u_i^3+
 3\sum_{j\in B}(p_{ij}+u_i N_{ji})(Y_{ij}-N_{ij})\right].
\]
First change the diagonal, then use the nilpotent rectangle identity. This also proves that no two tails interact in this formula. At fixed \(u_i\), fill demand
\((b-u_i-\sum_{k\notin B}N_{ik})_+\) up to the same cross caps in increasing order of \(p_{ij}+u_iN_{ji}\). Those prices are nonnegative as entries of the square of the updated nonnegative matrix. Partition the loop interval at price crossings and where demand reaches zero or a cumulative capacity. Within a feasible piece the minimum is a cubic in \(u_i\), so endpoints and the real critical points suffice. Thus (2) is one feasible policy of an exactly optimizable larger repair, without a nonconvex search across all tail diagonals.

## 5. KILLED · Even the optimal single deletion can lose at a tight KKT point

The following gives the exact optimum over **all** single-root rectangular policies of Turn 61, including all \(I,B,r,b\). Use cell units, so an absolute score \(d\) on mass \(n\) corresponds to \(a=d/n\), and every defect or change in the table below is multiplied by \(n^3\) compared with probability units.

Take \(l=3k+1,\ k\ge1\), four sites in each of \(l\) groups, \(n=4l\). Put full joins to the next \(k\) groups. Within a group put half diagonal and one full exit to the next site modulo four. Then \(d=4k+3/2,\ 3d-n=1/2\). The only cubic returns are loops. The defect is zero and the reciprocal forest is empty. In cell units take all row prices \(1/2\). Every full off-diagonal arc has reverse price zero, every gap has price at least one in both directions, and every diagonal has price \(1/4\). For different gap groups the price is at least four, since their reverse displacement is between \(k+1\) and \(2k\) and at least one entire intermediate group contributes. Thus the rate multipliers exist, and the weight equation follows from the constant column scores and constant rooted return. The normalized prices divide by \(n\).

**PROVED · Exact minimum.** For the frozen weighted entries of Turn 61 the least possible child defect is
\[
       \boxed{\qquad \min\{(n-1)/4,\ 23/4\}>0 .\qquad}            \tag{15}
\]
The parent defect is zero, so the result is also the best possible right side of Turn 61, (11). It defeats any average of those right sides. Restoring the half diagonal **after** applying such a policy at the same target can only add returns. The optimization in (15) does not include policies that rely on raising a frozen diagonal to attain their target.

**Proof for the Turn 61 policies.** By symmetry delete site zero in group zero. There remain \(n-1\) weighted loops of size \(1/2\). Put \(t=d-b,\ S=n-1+r\) with \(0\le r\le1\). A frozen row forces \(t\ge0\). If \(H=3b-S=3/2-r-3t\le0\), twice the remaining trace is at least \((n-1)/4\), attained without any change at \(b=d-1,r=0\).

If \(H>0\) then \(0\le t<1/2\). Write \(L=1-t\). Every site of the preceding \(k\) groups and site three in group zero must be a tail, each requiring \(L\) more than the old row sum. None can be a head. Old off-diagonal entries have zero return prices. Let \(r_0\) be the mass assigned to group zero. A tail in the earliest preceding group \(-k\) can gain at most \(r_0\) in zero-price capacity. Its own group contains only tails, and among its full external joins only group zero can receive new mass. Every other preceding-group tail can gain at most \(r\) at zero price. All other available additions for these tails cost at least four, since no eligible head sent to the deleted site. Site three in group zero can gain at most \(r-r_0\) at zero price from its external joins. Its other additions cost at least one. This remains a lower bound if additional nondeficient rows are chosen as tails. Thus the rectangular cost increment satisfies
\[
 \Phi-P_0\ge16(k-1)(L-r)_++16(L-r_0)_++(L-r+r_0)_+ .
\]
Put \(y=L-r\). For \(y\ge0\) the right side is at least \(16k y+L\), by minimizing over \(r_0\le r\). Also \(H=1/2+y-2t\) and
\[
 1/4+2y-t-H^2=y(1-y)+t(1+4y-4t)\ge0
\]
since \(H>0\) gives \(4t<1+2y\). Consequently
\[
 \mathscr D(U;S,b)\ge-r/4+6+(96k-2S)y+(S-6)t\ge23/4 .
\]
For \(y<0\) the cost is at least \(L+y=1-t-|y|\). Now \(H=1/2-z\) with \(z=2t+|y|\in(0,1/2)\), so \(H^2\le1/4-z/2\). This gives
\[
 \mathscr D(U;S,b)\ge-r/4+6+(S-6)t+(S/2-6)|y|\ge23/4 .
\]
Finally at \(r=1,\ t=0\) put all the added mass at site one of group zero. Each external predecessor sends an extra unit there at zero price. Site three also sends one unit there at price one. The cross capacities hold and the resulting defect is \(23/4\). This proves (15).

### 5.1. PROVED · Exact optimum if the enlarged heads keep half diagonals

Allow head \(j\) to increase its weighted loop by \(\delta_j/2\), and count that increase towards its score. Keep the same other frozen entries. The minimum becomes
\[
                 \boxed{\ \min\{(n-1)/4,\ 111/16\} .\ }          \tag{15a}
\]
The first branch still holds for \(H\le0\). For \(H>0\), all previously deficient rows are still tails since \(t<1/2\) and \(\delta_j/2\le1/2\). The preceding lower bound on off-diagonal additions remains valid even if \(t<0\). Indeed all old off-diagonal entries have zero reverse price, and adding loops cannot decrease the cost of any new entry. The extra twice-trace from the loops alone is at least
\[
 \tfrac14\sum_{j\in B}((1+\delta_j)^3-1)
 \ \ge\ \tfrac12((1+r_0/2)^3-1)
 \ \ge\ 19/16-(27/16)(1-r_0).
\]
Only two sites in group zero are eligible heads. The last estimate is the tangent at \(r_0=1\).

Put \(\lambda=r-r_0\). For \(t\ge0,\ y\ge0\) retain the extra \(15\lambda\) in the cost estimate \(16ky+L+15\lambda\). Then \(1-r_0=t+y+\lambda\). The three coefficients \(S-6,96k-2S,90\) in the twice-trace estimate after subtracting the target each exceed \(27/16\). For \(t\ge0,\ y<0\) retain the extra \(15(\lambda-|y|)_+\) above \(L-|y|\), using
\[
 16(\lambda-|y|)_++(L-\lambda)_+\ge L-|y|+15(\lambda-|y|)_+ .
\]
Now \(1-r_0\le t+(\lambda-|y|)_+\). The previous two estimates therefore give at least \(23/4+19/16=111/16\) including loops.

For \(t=-p<0\), each head needs \(\delta_j\ge2p\). There must be at least two heads. A sole head has a surviving full exit to another group, and that exit's endpoint cannot increase its score by sending back to the sole head. Thus \(0<p\le1/4,\ p\le y=1+p-r\le1-p\). Here
\[
 H^2-1/4=(y+2p)(1+y+2p)\le(21/4)y .
\]
In fact the ratio to \(y\) is convex in \(y>0\), with endpoint values \(3(1+3p)\) and \((1+p)(2+p)/(1-p)\), both at most \(21/4\). The lower bound before extra loops becomes
\[
 -r/4+6+6p+(96k-21S/4)y+90\lambda .
\]
Since \(96k-21S/4\ge12\) and \(1-r_0\le y+\lambda\), the same conclusion holds. To attain \(111/16\), split one unit equally between sites one and two in group zero, take \(b=d\), give each external predecessor the two half increments and send one extra unit from three to one. The loop increment in twice-trace is exactly \(19/16\), and no digon is created.

### 5.2. PROVED · Multi-vertex escape

Remove site zero in every group, and in each surviving group add the entry from three to one. The change is a single rectangle with tails the sites three and heads the sites one. It is feasible at score \(3k+3/2\) on mass \(3l\). The new excess is \(3/2\) and the trace in each group is \(3/8+3\). No external cubic return occurs. Thus the repaired child has exact equality. The construction preserves the half diagonal.

**BARRIER.** In this family the single-root obstruction persists at arbitrarily large orders, with strict rate prices and no reciprocal edges. The defect is zero. A proof that uses \(D<0\) or the absence of a replaceable group can still succeed. Equation (15) is not a counterexample to the conjecture.


## 6. PROVED · Exact comparisons on the requested controls

Use the cell units of §5. Denote by \(\Delta\) the unnormalized child defect minus the unnormalized parent defect. This is the right side of Turn 61, (11) in these units for an optimized rectangle. For an explicitly feasible policy it is an upper bound on that right side. The single deletions in the table use \(r=0,\ b=d\), tails precisely the deficient rows, heads their surviving complement, and exact sorted costs. These choices optimize each indicated row LP, without claiming optimality over other scores.

| Input | Deleted site | \(\Phi-P_0\) | \(\Delta\) |
|---|---|---:|---:|
| Half diagonal, \(n=3k+1\), steps \(1,\ldots,k\) | any | \(k\) | \(0\) |
| Half diagonal, \(n=11\), steps \(1,\ldots,4\) | any | \(12\) | \(0\) |
| Seven sites, steps \(1,2\), heavy mass \(5/4\), others one | heavy | \(2\) | \(-393/256\) |
| Turn 61 interval \(P_f\) | any | \(5(1+2f)+5f+f(2+2f)\) | \(-3f(1-f)\) |
| Turn 61 block \(B_f\) | any | \(16+(1-2f)(1+f)+12f\) | \(72-39f-9f^2\) |
| Tight 16-site block | any | \(17\) | \(72\) |
| Alternating \(12,11,12,11\) | large group | \(157\) | \(534\) |
| Same alternating input | small group | \(144\) | \(498\) |

**PROVED · Interval rows.** In the first two rows let the step width be \(k\). Deleting zero and closing the order requires one new exit per predecessor to its site at old step \(k+1\). Each costs \(3k-n+2\) in these examples. Indeed the forward displacement back is \(n-k-1\) and the ordered positive two-step count is \(2k+1-(n-k-1)\). All other available gaps have at least this count. Existing cross entries have no higher prices. The repaired child is the interval on \(n-1\) sites of the original width. Direct deficit counting gives equality on both sides, with only the weighted diagonal contributing when \(n=3k+1\). The unequal example uses half diagonal and the displayed law, chosen here because no particular unequal law was specified. Its absolute minimum is \(5/2\). The same repair after removing the heavy site gives a six-site equality. The parent defect is \((6+(5/4)^3)/4-(29/4)(1/4)^2=393/256\).

**PROVED · The two fractional inputs.** In [Turn 61 §9](dag_turn61_global_datg.md) use \(f=9/50\) or \(21/50\), \(d=11/2+f\). For \(P_f\) the five predecessors with unit loss buy \(1-f\) at \(1+2f\), then \(f\) at \(2+2f\). One more row needs \(f\) at \(2+2f\). The compressed interval on fifteen labels results. The respective changes are \(-1107/2500\) and \(-1827/2500\).

For \(B_f\) delete site zero of the first group. All four external predecessors pay four each. Internal site three uses its opposite slack \(1-2f\) at price \(1+f\) and buys the rest at four. Site two needs \(f\) at four. The changes are \(161721/2500\) and \(135081/2500\), both adverse. A simultaneous deletion keeping label zero in each group has score \(3/2\) and defect zero, giving change \(-48f(1-2f)\). These controls have positive parent defect. No variable-score KKT assumption is used for them.

**PROVED · A two-site repair on the alternating example.** Use [Turn 54 §2](dag_turn54_global_datg.md) with \((L,S,d_{\rm off})=(12,11,16)\), half diagonal, hence total absolute score \(33/2\). The internal widths are five and four. Full single release in a large group costs \(5\cdot5+11\cdot12\), and in a small one costs \(4\cdot3+12\cdot11\). The lab verifies every row by primal and dual equality. The parent defect is 60.

Delete label zero from **both** large groups. In each remove the exits \(i\to i+5\) for \(1\le i\le5\). Both sets of changes lie in one rectangle. Set \(b=31/2\) at mass 44. All rows meet the target. Twice the new trace is 311 against a floor of \(44(5/2)^2=275\). Thus \(\Delta=36-60=-24\). This example uses both a smaller score and the ability to lower old rates.

## 7. KILLED · The uncompressed symmetric identity for unequal column scores

Let \(v=\sqrt{x}\), \(P_\perp=I-vv^T\), \(\widetilde C=X^{1/2}CX^{1/2}\), with tildes defined likewise for \(S=(C+C^T)/2,\ K=(C-C^T)/2,\ G=J-2S\). From now on \(a\ge1/3\), \(Cx=a\mathbf1\), and \(0\le R<1/a\). In the orthogonal decomposition \(\mathbb R v\oplus v^\perp\), write
\[
 \widetilde C=\begin{pmatrix}a&2z^T\\0&B+L\end{pmatrix},\qquad
 \widetilde S=\begin{pmatrix}a&z^T\\ z&B\end{pmatrix},\qquad
 B=-G_P/2,\quad L=K_P ,
\]
where \(G_P,K_P\) are the orthogonal compressions and \(z=P_\perp\widetilde S v\). Define \(S_0=a\oplus B\). The triangular form removes \(z\) from every trace of \(\widetilde C\). Symmetrizing the full matrix reinstates it.

For a concrete witness take uniform masses on three sites and
\[
 C=\frac1{20}\begin{pmatrix}10&9&2\\4&10&7\\6&5&10\end{pmatrix},
 \qquad a=7/20 .
\]
It is legal with half diagonal. Here
\[
 \|z\|^2=7/21600,\qquad
 \operatorname{tr}(\widetilde S^3-S_0^3)=113/288000,\qquad
 \operatorname{tr}(\widetilde C^3-S_0^3)=-121/96000.
\]
The first trace difference disproves the stated identity already at degree three once the skew contribution is computed below.

### 7.1. PROVED · Corrected Hermitian split and exact imbalance term

Let \(g=1-2a\), \(H=I-RB\) on \(v^\perp\). Since \(G_{ij}^2\le G_{ij}\),
\[
 4\|B\|_F^2=\|G_P\|_F^2
       \le g-g^2-2\|P_\perp\widetilde G v\|^2\le2ag .
\]
In particular \(\|B\|_{\rm op}\le\sqrt{ag/2}<a\) and \(H\succ0\). Put \(A=H^{-1/2}LH^{-1/2}\). The correct formula is
\[
 \boxed{\quad
 F_M(R)=F_{S_0}(R)+\mathcal E(R),\qquad
 \mathcal E(R)=\tfrac12\big(R^2\|L\|_F^2-
                 \log\det(I+R^2 A^TA)\big).
 \quad}                                                         \tag{16}
\]
Indeed \(\det(I-RM)=(1-aR)\det H\det(I-RA)\). The real skew matrix \(A\) gives \(\det(I-RA)^2=\det(I+R^2 A^TA)\), with positive square root. Also \(\operatorname{tr}\widetilde C^2=\operatorname{tr}S_0^2-\|L\|_F^2\) and the linear traces agree.

On the common positive branch of both logarithms the exact correction is
\[
 F_{SX}(R)-F_{S_0}(R)=
  -\log\left(1-\frac{R^2 z^T H^{-1}z}{1-aR}\right)-R^2\|z\|^2 .  \tag{17}
\]
This is the scalar Schur complement and the difference in second traces. It is strictly positive for \(R>0,\ z\ne0\), since \((1-aR)(1+R\|B\|_{\rm op})<1\) and \(-\log(1-u)\ge u\) for \(0\le u<1\). If \(z\ne0\), the top eigenvalue of \(\widetilde S\) exceeds \(a\), by perturbing the Rayleigh vector \(v\) toward \(z\). Thus \(F_{SX}\) has a logarithmic singularity before \(1/a\). If \(C^Tx=a\mathbf1\), \(z=0\) and the original identity holds. The correction is to the use of the full symmetric part, independent of the separate theorem for symmetric soft kernels.

### 7.2. PROVED · The corrected symmetric term clears every cutoff

Although \(S_0\) need not represent a soft kernel, its traces suffice. Let \(u=g/(2a)\in[0,1/2]\), so \(a=1/(2+2u)\). For every \(j\ge3\),
\[
 \operatorname{tr} S_0^j=a^j+\operatorname{tr}B^j
 \ge a^j(1-u^{j/2}),\qquad
 \operatorname{tr} S_0^{2l}\ge a^{2l}.
\]
This uses \(\|B\|_F\le a\sqrt u\). In particular the cubic is at least \(a^3(1-3u/4)\). For the cubic target, divide by \(a^3\) and use
\[
 2(1-3u/4)-(2+2u)(1-2u)^2=9u/2-8u^3\ge0.
\]
For \(q\ge4\), \(h_q>0\), divide the cubic and quartic terms of \(q! H_q\) by \(2\binom q3 h_q^{q-3}a^3\), where \(H_q\) is the positive return sum of Turn 61. The result is at least
\[
   5/8+\frac{3(q-3)}{4(q-1/a)}\ \ge\ 5/8+3/8=1 .
\]
All later traces are nonnegative. The remaining scalar comparison \(2\binom q3 a^3\ge(qa-1)^2\) follows by maximizing \(b(q-b)^2\) for \(b=1/a\in[2,3]\). At \(q=4,5\) the maximum is at \(b=2\). At \(q\ge6\) even \(4q^3/27\) suffices since \(9(q-1)(q-2)\ge4q^2\). Therefore \(G_q(h_q;S_0)\ge0\) for all \(q\ge3\) in this score domain. By the convergent tree substitution of Turn 61 §1,
\[
 F_{S_0}(R)\ge\mathcal B(R,a),\qquad
 \mathcal B(R,a)=(1-aR)\left[e^R-R e^{(1-a)R}
              +(1/2-a)R^2 e^{(1-2a)R}-1\right].                 \tag{18}
\]
Indeed \(\rho(S_0)=a\), and there are no negative unclipped parameters in this domain.

### 7.3. PROVED · A real operator bound retaining the exact cubic

In a real orthonormal eigenbasis of \(G_P\) write \(\gamma_i\) for its eigenvalues, \(h_i=1+R\gamma_i/2\), \(l_{ij}\) for the entries of \(L\), and \(Q=A^TA\). Set \(q_i=Q_{ii}=\sum_j l_{ji}^2/(h_i h_j)\). Then
\[
 \boxed{\begin{aligned}
 F_M-\mathcal B\ \ge{}& F_{S_0}-\mathcal B+
 \tfrac12\left(R^2\|L\|_F^2-\sum_i\log(1+R^2 q_i)\right)\\
 &+\frac{R^4\sum_{i\ne j} Q_{ij}^2}
               {4(1+R^2\|Q\|_{\rm op})^2}.
 \end{aligned}}                                                  \tag{19}
\]
For the proof set \(Y=I+R^2 Q,\ D_0=\operatorname{diag}(Y)\), taking only diagonal entries. Along the segment from \(D_0\) to \(Y\) the first derivative of \(-\log\det\) at zero vanishes, and its second derivative at a point \(Z\) is
\(\|Z^{-1/2}(Y-D_0)Z^{-1/2}\|_F^2\ge\|Y-D_0\|_F^2/\|Y\|_{\rm op}^2\).
Integrate and apply (16). The result improves the diagonal determinant bound and keeps its exact order-three coefficient.

**BARRIER · Residual inequality.** Both sides of (19) start at
\[
 \frac{R^3}{6}\left(2a^3-\tfrac14\operatorname{tr}G_P^3
              +3\operatorname{tr}(G_P L^TL)-h^2\right)
       = R^3D/6 .
\]
This follows from \(\operatorname{tr}(B+L)^3=\operatorname{tr}B^3+3\operatorname{tr}(BL^2)\). The last positive correction in (19) is fourth order. The proof of (18) alone cannot bound the signed cubic coupling. No sign for the entire right side of (19) is asserted.


## 8. PROVED · A real-axis repair bound with a linear programming certificate

For a deletion of one or more labels, let \(N\) be the exterior and \(s\) its mass. Keep the full absolute score \(a\) and release all removed mass. Consider pure additions \(E\ge0\) in a legal rectangle \(I\times B\), with block \(W=E_{I,B}\), so \(U=N+E\) satisfies \(U\mathbf1=a\mathbf1\). In particular \((N\mathbf1)_j=a\) on \(B\). This is the optimal class for the cubic at the KKT point of §3. For the logarithm we use it as a sufficient construction. Write
\[
 Q_N=(I-RN)^{-1},\qquad Z=R[Q_N]_{B,I}W,\qquad
 \eta=\|Z\|_\infty .
\]
Here the norm is the largest absolute row sum. The row sums of \(Z\) are **independent of the allocation**. In fact
\[
 Z\mathbf1=\big[R Q_N(a\mathbf1-N\mathbf1)\big]_B
     =\mathbf1_B-(1-aR)[Q_N\mathbf1]_B,\qquad
                  0\le\eta\le(aR)^2<1 .                         \tag{20}
\]
Use \(Q_N\mathbf1\ge\mathbf1+R N\mathbf1\) on the heads. The block Schur identity and \(E^2=0\) give
\[
 \begin{aligned}
 F_U-F_N&=-\log\det(I-Z)-R^2\operatorname{tr}(NE)\\
        &=R^3\operatorname{tr}(N^2 Q_N E)+
                                 \sum_{k\ge2}\operatorname{tr}Z^k/k .
 \end{aligned}
\]
The identity for the linear term follows from \(Q_N=I+RN+R^2N^2Q_N\) and \(\operatorname{tr}E=0\). For each \(j\),
\((Z^k)_{jj}\le\eta^{k-1}\max_i Z_{ij}\) by summing the \(j\)-th row of \(Z^{k-1}\). Consequently
\[
 \boxed{\quad
 0\le F_U-F_N-R^3\operatorname{tr}(N^2 Q_N E)
       \le\frac{\eta}{2(1-\eta)}\sum_j\max_i Z_{ij}.
 \quad}                                                         \tag{21}
\]
For fixed \(R\), minimize the linear trace term plus the right side over legal additions. A variable per column majorizing all its entries makes this an LP. Denote this upper certificate by \(L_R\) at an attaining policy \(U_*\). It is rational for rational data. The remainder is \(O(R^4)\) since \(Z=O(R^2)\). Thus the certificate is exact through the cubic, including at ties of the minimizing prices.

### 8.1. PROVED · Combining the Hermitian and rectangular estimates

Put \(J(R)=F_M(R)-F_N(R)\). It is computable by the Schur logarithm, with the degree-one and degree-two terms subtracted, or by successive deletions. The normalized child is \(U_*/s\), of score \(a/s\), and its argument is \(sR\). Write \(\mathcal H(U_*/s,sR)\) for the right side of (19) computed for that normalized child. Then
\[
\boxed{\begin{aligned}
 F_M(R)-\mathcal B(R,a)\ \ge{}&
 J(R)-L_R+\mathcal B(sR,a/s)-\mathcal B(R,a)\\
 &+\mathcal H(U_*/s,sR).
\end{aligned}}                                                   \tag{22}
\]
This follows by inserting \(F_{U_*}=F_{U_*/s}(sR)\) and using (21) and (19). If the smaller-order **real-axis** inequality is available at the child, replace \(\mathcal H\) by \(\max(0,\mathcal H)\). If only the smaller-order cubic is available, only its leading coefficient can be used that way. The child is in the score domain of (18), since \(a\le a/s\le1/2\) by feasibility. This estimate uses the actual skew directions and the allocation of replacement arcs. It needs no spectral normality.

### 8.2. BARRIER · Why the order-three term is still decisive

If one uses just zero for the child's real surplus in (22) under induction, the order-three coefficient on the right is
\[
        \frac{D-\min_U\mathscr D(U;s,a)}{6} .
\]
Indeed the return increase in (21) has leading coefficient \(\operatorname{tr}(N^2 E)\), while the leading coefficient of \(\mathcal B(sR,a/s)\) is \(s(3a-s)^2/6\). The LP remainder is uniformly fourth order on the compact feasible set. Thus this version of (22) at zero asks exactly for a successful cubic repair. If the Hermitian bound itself is used, its cubic term restores the child's actual cubic surplus, leaving the original parent cubic to sign.

There is a concrete uniform separation even for the more general single deletions of §5. Use cell units and restrict to child targets with \(b/S\ge1/3\), so the real test has the intended cubic. The tight parent has zero third coefficient, while **every** such child has third coefficient at least \(\min((n-1)/4,23/4)/6\) in the common cell argument. At fixed \(n\), all the fourth-order remainders are uniformly bounded near zero by the row-sum bound and compactness of the score and mass ranges. Therefore even exact logarithmic transfer from a zero child lower bound loses strictly at all sufficiently small positive arguments. The missing information is a **positive child surplus** or a different deletion. The simultaneous repair in §5 removes this particular loss at third order.

## 9. OPEN · Remaining step

At a putative negative half-diagonal minimum one sufficient contradiction is a full release with a vanishing mass coordinate in (11) such that
\[
 6\mathcal E(z)<
   (1-3m)|D|+(1-2h)m^2-m^3+6\mathcal P(z)+2\mathcal T(z).
\]
Another is a partial release violating (12). The parent price evaluates the lower support of the child cost. To force the upper bound one must control the missing cheap capacity in (6), or use simultaneous changes that make that shortage disappear. The leaf test, the exact equality obstruction and the corrected Hermitian split do not prove either statement for every negative minimum. I have no unrestricted capstone proof.

**PROVED · Reproduction.** In the research directory run

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B dag_turn62_global_datg_lab.py
~~~

The lab uses exact matrices, rational primal and dual costs and polynomial identities. It reads no prior data. General assertions, including the quantifiers over all repairs and all real parameters, use the arguments in the text.


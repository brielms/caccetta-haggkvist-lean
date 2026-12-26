# Long returns across distance cuts and signed certificates on cyclic layers

## Results

Let $A$ be the tail-row adjacency matrix of a nonempty finite simple digraph and $M=I+qA$. Write $\mathrm{QFree}(p)$ for absence of directed cycles of lengths at most $p$, including loops and digons. Equivalently there is no positive closed walk of length at most $p$.

**Theorem 1.** On every sinkless $\mathrm{QFree}(q+1)$ digraph, the bare $\Omega_{q+1}$ optimum is at least the following number, with no restriction on order.

| $q$ | lower bound | $q$ | lower bound |
|---:|---:|---:|---:|
| 3 | $10/9$ | 9 | $509/500$ |
| 4 | $69/64$ | 10 | $101411/100000$ |
| 5 | $132/125$ | 11 | $101/100$ |
| 6 | $14041/13500$ | 12 | $20141/20000$ |
| 7 | $103/100$ | 13 | $1251/1250$ |
| 8 | $1023/1000$ | 14 | $50067/50000$ |

In particular, **for every $3\le q\le14$**, on every $\mathrm{QFree}(q+1)$ digraph, including graphs with sinks, and for all $w\ge0$,
$$
 \min_v\left(w_v+q\sum_{v\to u}w_u\right)\le\sum_v w_v .
$$
The proof uses exact interval arithmetic on scalar inequalities. The first new cutoff is eleven. The two-cut relaxation specified in §6 first admits a profile of cost below one at eleven. Its cost is $999/1000$. A long-return inequality already excludes it at the third shell.

**Theorem 2.** In the hereditary width condition of [Wave 3, slot 4, §4](../astra_w3_4_master_dnn_dense_tt_and_bare_allq/report.md), one can take $b=\max(3,\lfloor q/200\rfloor)$ for strict bare closure at every $q\ge3$. The new part, for $q\ge800$, is analytic and allows a number of shells growing linearly in $q$.

**Theorem 3.** For $q=3,4$ a fractional selection on an auxiliary digraph gives a signed MASTER-DNN certificate for incomplete joins of cells (§8). On regular cyclic layers with join density $H$ under the stated mask conditions, the optimum is exactly $(q+1)/(1+qH)$ for both completed masks. This includes arbitrary permutation twists of deleted matchings. These examples are prime and have no sink in any out-neighborhood. Even the mixed local criterion of Wave 3 fails at every vertex of a subfamily. A second family at three has genuinely half-priced adjacent pairs.

The unrestricted result for $q\ge15$ and unrestricted MASTER-DNN at three and four remain open here. The scalar profile gives no graph counterexample. Section 9 describes a separate finite search of PSD entrywise-nonnegative duals, including full-rank matrices.

## 1. Masks, duality and the local problem

For directed distance (infinite if unreachable), form the Boolean union of
$$
 \operatorname{dist}(i,j)\le\lceil p/2\rceil,\qquad
 \operatorname{dist}(j,i)\le\lfloor p/2\rfloor.
$$
For plus add the common-successor test. For twin also add the common-predecessor test. Symmetrize the resulting indicator by $\operatorname{Sym}(B)=(B+B^\top)/2$ to get $\Omega_p$. A full pair has entry one. The primal at level $c$ is
$$
 Q\ge0,\quad Q\mathbf1=c\mathbf1,\qquad \operatorname{Sym}(QM)+P\le\Omega_p. \tag{1}
$$
The bare problem has $p=q+1$, neither addition and $P=0$. MASTER-DNN has $p=q$, a completed mask and $P\succeq0$, allowing signed entries. Other inequalities are entrywise.

For symmetric entrywise-nonnegative $Y$ put $d_i(Y)=\min_v (YM^\top)_{iv}$. In DNN require also $Y\succeq0$. At a given $c\ge0$, (1) is feasible exactly when
$$
 \langle Y,\Omega_p\rangle\ge c\sum_i d_i(Y) \quad\text{for all allowed }Y. \tag{2}
$$
Indeed the symmetrized products at fixed level form a compact convex set. Adding the entrywise nonnegative symmetric cone and the allowed penalty cone gives a closed convex set. In a convergent sequence the two cone terms have bounded nonnegative diagonals, bounding the PSD term by its two-by-two minors, then the other term too. A strict separator of a missing mask must be nonnegative on both cones. Minimizing its pairing over each row of $Q$ gives (2). The forward direction follows by pairing. Taking $Y=ww^\top$ gives the weighted inequality at level one since $\Omega_p\le\mathbf1\mathbf1^\top$. A sink settles the weighted assertion directly.

In §§2–7 take $\mathrm{QFree}(q+1)$ and put
$$
 y=1/q,\quad \rho=1-y,\quad j=\lfloor(q+1)/2\rfloor,\quad r=q+1-j.
$$
Use exact forward shells $S_i$ about $o$, open prefix $B_i=S_1\cup\cdots\cup S_i$, $z_i=x(B_i)$, $s_i=x(S_i)$, $z_0=0$ and $F_o=x_o+z_j+z_r$. Repeated radii count twice. We prove by order induction that a floor $(Mx)_v\ge d$ at all depths $<r$ implies $F_o\ge d$, with the factor in Theorem 1 at nonsinks for $d>0$. Partial assertions at horizon $h$ require scores only at depths $<h$.

The two opposite off-diagonal tests in a bare Boolean entry cannot overlap by girth. Interchanging indices in the backward sum gives $\sum_o F_o(Y_{o,:})=\langle Y,\Omega_{q+1}^{\rm bare}\rangle$. This proves the bare implication by (2). On smaller graphs one also gets weighted CH by summing the weak local inequality against the center weights. We use this consequence on proper induced subgraphs. The same complementary counting bounds the weighted contribution between endpoints and centers in any one set of mass $a$ by $a^2$, even if paths travel outside the set.

## 2. Normalization and return incidences

In §§2–5 **scale the floor to $q$**, so mass thresholds $\ell_i$ are $q$ times the unit-floor thresholds. A nonpositive floor and a sink center are immediate for the weak assertion, including the induction base. At a nonsink transfer $x_o/q$ to any successor and set $x_o=0$. No other required vertex points back to $o$ by girth. This preserves the root score and cannot increase $F_o$. Then
$$
 s_1\ge1,\qquad z_h+q s_{h+1}\ge q. \tag{3}
$$
For the second inequality use weighted CH on the nonempty $B_h$ and charge all exits to $S_{h+1}$. Only available depths are used.

For a cut with $2\le i<r$, put
$$
 P=B_{i-1},\quad T=S_{i-1},\quad E=B_{i-2},\quad L=S_i,\quad G=B_i,
$$
$$
 X=z_{i-1},\quad Z=s_{i-1},\quad w=z_{i-2},\quad V=s_i,\quad
 m=q(1-V),\quad d=q(1-s_{i+1}).
$$
Letters for sets also denote their induced graphs. In $G$ the floor on $P$ is $q$, and on $L$ it is at least $d$. Inside $P$ it is at least $m$. For $a\in P$ write $H_n(a)$ for the mass of $b\in L$ reaching $a$ in at most $n$ steps in $G$. Define
$$
 R_i=\sum_{a\in P}x_a(H_j(a)+H_r(a)),\qquad
 J_i=\sum_{a\in T}x_a(H_j(a)+H_r(a)).
$$
At $i=1$ use zero incidences. We take $X<q$ in the finite proof, so $V>0$ by (3).

A vertex at depth at most $h-1$ from $a$ in $P$ has score there at least
$$
 m+qH_{q+1-h}(a). \tag{4}
$$
An arc into the counted set would complete a forbidden walk. Write $F_a^P$ for the two-radius cost inside $P$. By smaller-order induction
$$
 F_a^P\ge d_a:=m+\tfrac q2(H_j(a)+H_r(a)).
$$
For odd $q$ this follows immediately from (4). For even $q$, attach one sink of mass $H_r-H_j$ to $P$, fed from depth exactly $j$ about $a$. The new graph is smaller because $o$ and nonempty $L$ were omitted. It has floor $m+qH_r$ through depth $r-1$ and the sink costs at most once, giving $F_a^P\ge m+(q-1)H_r+H_j$. The argument works on a subset of $P$ when (4) remains valid there. When $L$ is empty there is no correction.

Sum over $P$ and use complementary counting. Sum also over centers of $L$ in $G$ and over $T$ in $P$. This gives
$$
 d\le z_i,\qquad V(d-V)\le R_i\le 2y X(X-m),\qquad
 J_i\le 2y[Z(Z-m)+R_{i-1}]. \tag{5}
$$
The first bound uses weighted CH in $G$. The last uses that the cost from $T$ into $E$ inside $P$ is exactly $R_{i-1}$.

### Partial thresholds

Take $\ell_0=0,\ell_1=1,\ell_2=2-y,\ell_3=3-2y+y^2$ through the needed index. The partial claim is $z_h\ge\ell_h$ after transfer. The first two follow from (3). In **unit-floor coordinates** $u=z_2/q$, $x=z_1/q$, $v=u-x$, $d'=1-q(\ell_3/q-u)$, failure at three would force
$$
 v(d'-v)-2yx(x-1+qv)<0
$$
by (5). Here $x\ge y$, $u\ge\ell_2/q$, $u\le b=(\ell_3-1)/(q-1)<1$ by (3), and $v>0$. At fixed $u$ the derivative in $x$ is $2y+(2-4y)x-d'\ge 2y+(2-4y)y-b\ge0$. At $x=y$ the derivative in $u$ is $d'+(q-2)v-2y\ge(q-1)(y-y^2)-2y\ge0$. At the lower corner the value is zero. The two signs are checked for $4\le q\le14$.

The remaining thresholds are listed as $10^6\ell_h/q$. On even rows the final entry is **only a summand** in $z_j+z_r\ge\ell_j+\ell_r$. All entries up to $j$ are partial bounds.

| $q$ | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|
| 6 | 591000 | | | | |
| 7 | 515000 | | | | |
| 8 | 456500 | 566500 | | | |
| 9 | 409770 | 509000 | | | |
| 10 | 371720 | 462110 | 552000 | | |
| 11 | 340130 | 423050 | 505000 | | |
| 12 | 313490 | 390070 | 466550 | 540500 | |
| 13 | 290720 | 361880 | 432970 | 500400 | |
| 14 | 271030 | 337470 | 403850 | 470140 | 531200 |

At an arbitrary nonsink center $a$ with floor $d'>0$, the open $h$-ball therefore has mass at least $y\ell_h d'-yx_a$ by transfer. For a closed ball the lower bound $y\ell_h d'$ holds also at sinks. For $h>j$ through $q$ we need only the weaker closed-ball bound with
$$
 f_h=q-(q-\ell_j)\rho^{h-j},\qquad f_h=\ell_h\quad(h\le j). \tag{6}
$$
Start at $j$ after transfer and iterate (3) at the actual floor. No return to the center is possible at these depths. Uses of these estimates on smaller graphs are within the order induction.

## 3. Keeping the contribution of each earlier shell

Set
$$
 a_h=y\sum_{n\in(j,r),\ n\ge h}\rho^{n-h},\quad
 t_k=\sum_{h=k}^r a_h,\quad a_*=t_1,\quad
 \lambda_0=1,\quad\lambda_k=t_{k+1}\ (k\ge1).
$$
In the calculations $0<a_*<1$. For $k\ge1$ set
$$
 b_k=\frac{2-\lambda_k}{\rho}\,(\ell_{k+1}-1-\rho\ell_k)_+,\qquad b_0=0 .
$$
At $a\in S_h\subset P$ put $k=i-1-h$. We need
$$
 F_a^P-2\ell_k\ge0,\qquad F_a^P-2\ell_k\ge\lambda_k(d_a-\ell_k)+b_k. \tag{7}
$$
The case $k=0$ is §2. At a nonsink, the first $k$ demands are $q$. For open ball masses $G_l$ about $a$ inside $P$ we have $G_k\ge\ell_k-yx_a$ and, for $l>k$,
$$
 G_l\ge\rho G_{l-1}+y(m+qH_{q+1-l}(a)).
$$
Use weighted CH in the preceding open ball, with (4) on all its vertices. For the first step $l=k+1$ we can also attach one new sink to vertices at depth $k$, with mass $1-y(m+qH_{q-k}(a))\ge0$. This supplies the full demand through that depth. The partial bound at $k+1$ improves this first step by $(\ell_{k+1}-1-\rho\ell_k)_+$, using the weaker subtraction $-yx_a$ in either estimate. The new sink again leaves a smaller graph. Summing the two iterates propagates the improvement with coefficient $(2-\lambda_k)/\rho$, leaving a nonnegative coefficient of $x_a$. When $j<r$, the last term using $H_j$ is balanced by the term at $j$ of coefficient $1+\rho$ times $H_r$. All earlier terms use at least $H_r$. At a sink $x_a\ge q$ for $k\ge1$, and the verifier checks $(2-\lambda_k)\ell_k+\lambda_k q+b_k\le q$.

To keep the different slopes let $k_h=i-1-h$ and $P_h^*=\sum_{u=1}^h(\ell_u-\ell_{u-1})\ell_{k_u}$. By complementary counting within $B_h$ and trivial counting outside it,
$$
 \sum_{a\in B_h}x_a(F_a^P-2\ell_{k_{\mathrm{depth}(a)}})
 \le z_h(2X-z_h)-2\sum_{u\le h}s_u\ell_{k_u}
 \le K_h(X):=(X-\ell_{k_h})^2+2\ell_h\ell_{k_h}-2P_h^* .
$$
The last step uses summation by parts, retaining the term $(z_h-\ell_h)\ell_{k_h}$ beyond $P_h^*$, then completes the square in $z_h$.

Divide (7) by $\lambda_k$, sum with weights $x_a$ and apply summation by parts to the left side. The excess coefficients of the prefix sums are $1/\lambda_k-1/\lambda_{k-1}\ge0$. Also $s_h\ge1-yX$ by (3). Thus
$$
 \begin{aligned}
 R_i&\le 2y[\mathcal A_i(X)-Xm],\\
 \mathcal A_i(X)&=X^2-P_{i-2}^*
 +\sum_{h=1}^{i-2}\left[
 (1/\lambda_{k_h}-1/\lambda_{k_h-1})K_h(X)
 -(1-yX)b_{k_h}/\lambda_{k_h}\right]. \tag{8}
 \end{aligned}
$$
Use $P_0^*=0$. This bound is useful when the prefix before the last shell has appreciable excess mass.

## 4. Long returns and propagation from one cut to the next

The mask looks out to $j,r$. The exclusion in (4) sees much farther at small $h$. We keep all these distances, up to $q$, and charge a previous cut only for centers that leave its last two shells too early.

For $b\in S_i$ let $k_i(b)$ be its first distance to $B_{i-2}$ in $B_i$, with infinity allowed. Define two weighted sums
$$
 U_i=\sum_{b\in S_i}x_b u_{k_i(b)},\quad
 D_i=\sum_{b\in S_i}x_b t_{k_i(b)},\qquad
 u_k=(1-2y\ell_{k-1})_+\quad(1\le k\le r).
$$
Both coefficient sequences are zero beyond $r$, and both sums vanish for $i\le2$. The letter $D_i$ here denotes the long sum, distinct from the floor $d$. In the script its state variable is called $\mathrm L$.

### 4.1. Short incidences with a loss at the preceding cut

The following inequalities couple three consecutive shells and are then iterated over the prefix.
$$
 (V-U_i)d\le V^2+J_i,\qquad
 J_i\le 2y[Z(Z-m)+J_{i-1}+qU_{i-1}]. \tag{9}
$$
For the first inequality take $d>0$ and work inside $L\cup T$. If the first entry into $E$ is at $k\le r$, the floor through depth $k-2$ remains at least $d$. Center plus twice the open $(k-1)$-ball costs at least $(1-u_k)d$ by the partial assertion and transfer, with the sink case immediate. At $k=1$ this just gives zero. For $k>r$ the whole local assertion applies because a vertex reached at depth less than $r$ cannot have an exit to $E$. Sum with weights $x_b$ and enlarge paths to $G$ for the upper bound. For $d\le0$ the inequality is automatic.

For the second inequality start instead at $a\in T$, working inside $T\cup S_{i-2}$, for $i\ge3$. Until just before the exit counted by $k_{i-1}(a)$, (4) still holds. For $k_{i-1}(a)\le r$ the first $k_{i-1}(a)-1$ demands are at least $d_a$ since this many steps use only $H_r$ or larger. The cost is at least $d_a-q u_{k_{i-1}(a)}$ since $d_a\le q$, including when $d_a\le0$. For later exits the full argument of §2, including the even correction, works. Sum over $T$ and enlarge paths to $P$ to get an upper bound $Z^2+J_{i-1}$. At two we use $J_2=R_2$ directly.

### 4.2. Forcing a visit to $T$

Fix $b\in L$ with $k=k_i(b)\le r$ and let $C_n(b)$ be the mass reached in $T$ by time $n$ in $G$. For $k<n\le q$,
$$
 C_n(b)\ \ge\ (1-w/f_{n-k})_+. \tag{10}
$$
Indeed choose a vertex reached in $E$ at time $k$. In $E$, out to depths $<n-k$ from this vertex, the only lost successors are in $T$, all reached from $b$ by $n$. Hence the floor in $E$ is at least $q(1-C_n(b))$. Its closed ball costs at least $f_{n-k}(1-C_n(b))$ by (6), while the entire set has mass $w$. This proves (10). It is important here to remove only $T$ at the boundary of $E$, even when the initial return skipped many shells.

For $\eta\ge0$ write
$$
 g_k(w,\eta)=\sum_{\substack{1\le h\le r\\ q+1-h>k}}
 a_h\left(1-\frac{w}{f_{q+1-h-k}}-\frac{\eta}{t_h}\right)_+,
 \qquad g_k=0\ \text{for } k>r.
$$
Let $G_i(\eta)=\sum_{b\in L}x_b g_{k_i(b)}(w,\eta)$. The two budgets we use are
$$
 \begin{aligned}
 G_i(0)&\le y[Z^2-a_*Zm+R_{i-1}],\\
 G_i(D_{i-1})&\le y[Z^2-a_*Zm+J_{i-1}+mD_{i-1}]. \tag{11}
 \end{aligned}
$$

For the first bound, start at $a\in T$ in $P$. Iterating the open-ball recurrence from depth one gives
$$
 F_a^P\ge \sum_{h=1}^r a_h(m+qH_{q+1-h}(a)).
$$
At a nonsink the first step loses at most $yx_a$, absorbed by the center. At a sink the depth-zero score dominates every displayed floor and $a_*\le1$. For the second bound use $T\cup S_{i-2}$ instead, and retain just the terms $h<k_{i-1}(a)$. To justify truncation, at all later steps use the floor zero. At a sink the same argument applies, including an empty sum. The floor $m$ then has total coefficient $a_*Z-D_{i-1}$ after weighting by $x_a$.

In the first sum interchange the order of counting $a,b$. For each $h$ this counts exactly $C_{q+1-h}(b)$. In the truncated sum it excludes vertices $a\in T$ with $k_{i-1}(a)\le h$. Their mass is at most $D_{i-1}/t_h$ by monotonicity of the tails. Apply (10), discarding unneeded nonnegative terms. Complementary counting bounds the two costs by $Z^2+R_{i-1}$ and $Z^2+J_{i-1}$ respectively. Rearrangement gives (11).

The two different losses serve different purposes. Equation (9) charges failure of the partial lower bound, while (11) tracks how much of the sum over complementary times was omitted. A center entering an older shell late can have small cost in (9) and still exclude a positive mass of forward arcs in (11).

### 4.3. A scalar update

For either sequence $v_k=u_k,t_k$ and either line of (11) with right side $B$, any $o,c\ge0$ satisfying
$$
 v_k\le o+c g_k(w,\eta)\quad(1\le k\le r)
$$
gives the corresponding upper bound $oV+cB$ on $U_i$ or $D_i$. Use $o=0$ and each distinct value of $v_k$, with the least possible nonnegative slope at that intercept. Omit an intercept if a positive numerator has zero denominator. The constant majorant always exists. This step keeps a distribution of first-entry times implicit, including centers that never enter.

## 5. Exact finite certificate for Theorem 1

The only finite computation in the proof is a forward enclosure of all possible prefixes. It never samples graphs or presumes that the cheapest earlier prefix is worst. Here are the details to audit the interval operations in the accompanying program.

At the current order prove the partial thresholds in order, with the paired assertion last for even $q$. If a threshold fails, all the earlier $z_i$ involved are below $3q/5$. For the paired case use $z_j\ge\ell_j$ to see this. Smaller-order partial assertions are already available through $j$, even when testing an earlier threshold at the current order.

A state for shell $i$ stores an interval for $z_i$, upper bounds on $z_{i-1},s_i,R_i,J_i,U_i,D_i$ and a lower bound on $s_{i+1}$. Begin with $z_1\ge1$ and (3). The intervals cover $[\ell_i,3q/5]$ with endpoints rounded outwards. In units of $10^{-12}$ the first length is $10^{12}/4000$ and subsequent lengths add the integer part of one twentieth of the distance from the initial left endpoint to that base length. Clip the final interval. Try every pair of consecutive intervals consistent with the stored lower bound on the new mass. Merge states with the same new interval by taking coordinatewise outer bounds.

More explicitly, write $[x_-,x_+]$ and $[v_-,v_+]$ for the two prefix intervals. Let $[s_-,s_+]$ enclose their difference using also the stored lower bound, and $M_-=q(1-s_+)$. With $w_+$ the upper bound on $w$, take $Z\in[1-yw_+,Z_+]$ by (3).

* Use (5),(8) with $X=x_+$ in the terms independent of $m$. These are nondecreasing for $X\ge\ell_{i-1}$ since $X\ge\ell_{k_h}$. Bound $Xm$ below by $\min(x_-M_-,x_+M_-)$. For $J_i$ use the minimum of the resulting $R_i$ bound and the two estimates (5) and (9). The quadratic in $Z$ takes its maximum at an endpoint.
* In (11) replace $m$ by $M_-$ **before** separating the omitted part, since $a_*Z-D_{i-1}\ge0$. Bound $M_-D_{i-1}$ by $(M_-)_+$ times the stored upper bound. The remaining quadratic in $Z$ is convex. Discard a transition if any necessary nonnegative budget has a negative upper bound. Evaluate gains at the upper bounds for $w,\eta$, rounding down. Use §4.3 with costs rounded up.
* If $\bar R,\bar J,\bar U$ are the new upper bounds, an upper bound for $d$ is the minimum of $v_+$ and the maxima on $[s_-,s_+]$ of
$$
 z+\bar R/z,\qquad (z^2+\bar J)/(z-\bar U).
$$
Use the second only when $s_->\bar U$. These are convex on the stated domains, so both maxima need only the endpoints. This is (5),(9). An upper bound $\bar d$ gives the next mass lower bound $1-y\bar d$.

For each $i\ge3$ the minimum of the left endpoint plus the new lower mass bound exceeds $\ell_{i+1}$. When $i=j<r$ use **twice** the left endpoint and compare to $\ell_j+\ell_r$. Thus the intervals for the next step start at thresholds already proved. The first three partial assertions were proved separately. All divisions use exact fractions or directed integer rounding. The smallest certified excess in the last four rows, in scaled mass units of $10^{-12}$, is $152427478$. The interval counts and margins refer to the program as distributed. This proves the induction and Theorem 1. In particular the uniform level $10007/10000$ is conservative.

## 6. The first wall for the two-cut tests

Here we switch back to **unit floor**, and index cuts by $t=i+1$ as in Wave 3. To specify a scalar wall one must say which relaxations are imposed. We retain Wave 3 (4)–(9), allowing one return density per endpoint shell, together with its (10) for all nonnegative multipliers. For $q=11$ the two radii are both six. The same first-entry proof splits into $k\le4$, $k=5$, $k\ge6$, so the analogue of the right-hand minimum is
$$
 H(\tau)=\min\{2l_2,\ 2y+(1+\tau)2l_4d,\ (1+2\tau l_5)d\}.
$$
Here $l_s=\sum_{h=1}^s(1-(-y)^h)/(q+1)$ are even the path upper limits on possible universal partial thresholds. Only the right-hand numerical tests use those values. We do not assert that all those partial lower bounds hold.

Take
$$
 (z_0,\ldots,z_6)=(0,1/11,21/121,342/1331,3393/10000,4203/10000,999/2000).
$$
At $t=3,4,5,6$ use total returns $(0,150,433,845)/100000$ respectively, with zero returns ending in the immediately preceding shell. At four and five assign everything to $S_1$. At six split between $S_1,S_2$ in proportions $9/10,1/10$.

For precision, put $X=z_{t-2}$, $V=z_{t-1}-X$, $m=1-qV$, $d=1-q(z_t-z_{t-1})$, and denote the assigned returns by $r_h$ of sum $R$. The program checks (3) in unit coordinates, $V\le d\le X+V$, $m\le X$, and
$$
 V(d-V)+\min\{V,(\rho^{-5}-1)(d-V)\}(2y-d)_+\le R\le2yX(X-m).
$$
It checks the nonnegative derivative bound on the unsaturated branch, so smaller floors down to $V$ are covered. On the saturated branch the expression is constant here. With $s=t-2-h$, $d_h=m+qr_h/(2s_h)$ and $\lambda_s=2-2\rho^{6-s}$ it checks $m\le d_h\le1$ and
$$
 \sum_{h=1}^{t-2}s_h\max\{d_h,2l_s,2l_s+\lambda_s(d_h-l_s)\}\le X^2.
$$
It also checks the common-slope cap of Wave 3 (8) and the preceding-shell cap using the **actual assigned** preceding return. Finally, $V[H(\tau)-(1+\tau)V]\le R$ for all $\tau\ge0$. It suffices to check zero and the nonnegative intersections of the three lines, since the constant branch eventually wins and the difference then decreases. This test is monotone in $d$.

The cost is $2z_6=999/1000$. Through ten the Wave 3 interval certificate already rules out cost at most one using its corresponding tests, including the even-radius branch there. Thus eleven is the first wall of this specified scheme. Stronger ways of separating the same graph constraints need not have that wall.

At $t=4$ the new test already fails. Here $J_3=R_2=0$. In unit coordinates the first long budget is $y[Z^2-a_*Zm]$ and each gain uses $y(1-w/f^{\rm unit}_{n-k})_+$ with $f^{\rm unit}=f/q$. The zero-intercept bound from §4.3 gives $dU_3<V(d-V)$, contradicting (9). The verifier uses only the proved partial values, even weakening the last one to $1/2$. This identifies a specific missing constraint in the scalar model.

## 7. A linear number of shells at arbitrary cutoff

The width-$b$ hypothesis means that in every induced subgraph, recomputing distances at every center, each nonempty $B_i$ with $i<r$ has a sink strongly connected component missing $S_i$ or contained in its last $b$ shells. Such a component has no outgoing arc in the prefix to a different component. This condition is hereditary and is preserved by adjoining a sink with arbitrary incoming arcs. If the new sink occurs in a prefix it qualifies on its own. Prefixes omitting it are unchanged. Thus the order induction, including the even correction, works in this class.

By Wave 3 it suffices to take $q\ge800$, $b=\lfloor q/200\rfloor$. We prove strictness at a nonsink under a positive local floor. Use **unit floor** throughout this section, with $s_0=0$. Suppose after transfer that $z_j+z_r\le1$. Then $z_{r-1}\le1/2$. Put
$$
 b_i=s_{i-1}+q s_i-1,\qquad p_i=(b_i)_+,\quad e_i=(-b_i)_+,\qquad B=\sum_{1\le i<r}p_i.
$$
Set $p_i=0$ at nonpositive indices. The error identity from Wave 3 follows by substituting the recurrence for $s_i$ backwards, starting with $c_{r+1}=0$ and $c_i=y(2-[i=r,\ j<r]-c_{i+1})$. In fact the zero-error solution is $(1-(-y)^i)/(q+1)$ and
$$
 z_j+z_r=1+\Delta+\sum_{i=1}^r c_i b_i,\quad
 \Delta=\frac{2-(-y)^j-(-y)^r}{(q+1)^2},\qquad
 0<c_i\le2y,\quad c_i\ge2y\rho\ (i<r). \tag{12}
$$
In particular $\rho B+\Delta/(2y)\le\sum e_i$. The first two errors are nonnegative by (3) rescaled.

At a negative error $t$ take the guaranteed component in $B_{t-1}$. It cannot miss $S_{t-1}$ since its internal floor would be one, contradicting smaller-order weighted CH. Intersect all shells with this **one fixed component** in the following estimates. At the final cut $i=t-1$ let $V$ be the restricted last mass and $X$ the restricted earlier mass. The last floor is at least $s_i+e_t\ge V+e_t$, with $s_i$ still the unrestricted mass. Weighted CH in the component gives $e_t\le X$. Summing this estimate over negative errors uses each original shell at most $b$ times. Thus $B\le b/(2\rho)\le b$, and every selected component has total mass at most
$$
 (b+B)y\le .01
$$
because $s_i\le(1+p_i)y$. All decimals here denote exact rationals.

### 7.1. Estimates inside the component

Reuse the cut notation for any index $i$ through $t-1$ inside this component. Every earlier prefix has the required interior scores, since an arc increases original depth by at most one and the component is closed within $B_{t-1}$. No assertion about distances from a new root in the component is needed. We use (4), (5), (9), (11) and their proofs. Now $m=1-qV\ge Z-p_i$. Put $A_i$ equal to the mass in the restricted $S_i$ reaching the restricted $B_{i-2}$ by $r$ within the restricted $B_i$. For $i\le2$ it is zero. Use zero quantities on absent initial layers. The short bound on the previous layer only needs the trivial loss $A_{i-1}$, since we can discard every center with an early exit. For the long bound the omitted coefficient sum is at most $a_* A_{i-1}\le A_{i-1}$.

Call an index good if $p_i\le .01$. For $q\ge800$,
$$
 .78\le a_*\le .8,\qquad \sum_{h\le\lfloor .4q\rfloor}a_h\ge .58 .
$$
Indeed $\rho^j\le e^{-1/2}$, using the quartic Taylor lower bound for $e^{1/2}$, and $\rho^r>.60$ by the alternating binomial expansion through degree three. For $K=\lfloor .4q\rfloor$ the partial sum is $\rho^{j-K}+\rho^{r-K}-\rho^j-\rho^r$, with the first two powers at least $1-.1-2y$ by Bernoulli's inequality.

For any $h\le K$ and entry time $k\le r$ there are at least $.09q$ steps left after entry at horizon $q+1-h$. The elementary iteration of (3) gives a unit-floor closed-ball factor at least $1-\rho^{\lceil .09q\rceil}\ge1-1/1.09>.08$. Thus (10) forces at least $.875y$ mass in $T$ by that horizon, since $w\le .01$. This is the step that uses small component mass.

If $i,i-1$ are good, $Z\le1.01y$ and $R_{i-1}\le2y(.01)(.01+.01)=.0004y$ by (5). Consequently
$$
 J_i\le2y[Zp_i+R_{i-1}]\le .021y^2,\qquad
 .58\cdot .875y A_i\le y[(1-a_*)Z^2+a_* Zp_i+R_{i-1}],
$$
giving $A_i\le .018y$. The latter inequality is the first line of (11) with the just-proved reach bound. For the second line one may subtract the entire mass $A_{i-1}$ at each time, since it contains every omitted center.

If $i,i-1,i-2$ are good, we therefore have
$$
 .58\cdot .857 y A_i
 \le y[(1-a_*)Z^2+a_* Zp_i+J_{i-1}+Z A_{i-1}].
$$
Here first replace $m$ by $Z-p_i$ in the nonnegative retained coefficient, then bound the omitted part by $Z A_{i-1}$. Substitution gives
$$
 A_i\le .54y^2+1.7y p_i. \tag{13}
$$

### 7.2. Accounting for the errors

At the final cut $i=t-1$ the earlier part must be nonempty, since $e_t>0$. Weighted CH there gives $V\ge(1-X)y\ge.99y$. If $i,i-1,i-2,i-3$ are good, in unit coordinates (9) gives
$$
 J_i\le2y[Zp_i+J_{i-1}+A_{i-1}],\qquad
 e_t\le\frac{J_i+VA_i}{V-A_i}\le1.8 y^2+5y p_i+4y p_{i-1}. \tag{14}
$$
For the last step use (13) at both indices, $V-A_i\ge .972y$ and $V/(V-A_i)\le.99/.972$.

Otherwise (5) gives
$$
 e_t\le \frac{2X(X-m)}{1-m}\le \frac{2X(X+p_i)}{1-X}.
$$
At least one of the preceding four positive parts exceeds $.01\ge X$. Summing this last bound over the exceptional cuts costs at most $2(.01)(4+1)B/.99$. Together with (14), the coefficient of $B$ is at most $9y+.1/.99<\rho$. The constant cost in $\sum c_t e_t$ is at most $1.8y^2(1+2y)$ since $r\le(q+2)/2$. This is strictly below $\Delta\ge2y^2(1-y^2)/(1+y)^2$. These estimates contradict (12).

This proves strictness. For a fixed sinkless graph, at unit floor clipping every weight at one preserves the constraints. Each of the finitely many local minima is attained on a compact set and exceeds one. Their minimum gives a strict LP level by (2), proving Theorem 2. The estimates do not establish such a level without the width restriction. In particular, for $w$ large the positive part in (10) can vanish for the very times used in §7.1.

## 8. MASTER-DNN with cyclic out-neighborhoods

We return to $\mathrm{QFree}(q)$, $q=3,4$, and use the plus mask, hence also twin. An out-neighborhood is called sinkless when every one of its members has a successor in the neighborhood.

### 8.1. A fractional construction with incomplete joins

Partition the vertices into nonempty cells $C_i$ indexed by a sinkless $\mathrm{QFree}(q)$ digraph $G$ without transitive triangles. All arcs between different cells must project to arcs of $G$. Inside each cell choose a probability row $\pi_i$ supported there, with
$$
 \pi_i M_{C_i}\le\mathbf1^\top.
$$
Here the product uses the cell restriction. By minimax this is equivalent to the cell's weighted CH bound. Uniform rows suffice if the maximum internal indegree is at most $(|C_i|-1)/q$. Write $S$ for the matrix of these rows, $L$ for the vertex-by-cell indicator, and $F$ for **any row-stochastic matrix on arcs of $G$**. Put
$$
 h_i(v)=\pi_i(I(v))\quad(v\notin C_i),\quad
 \gamma=1-2/q,\quad \gamma/3\le H\le1,\quad h_i(v)\le H ,
$$
where $I(v)$ is the predecessor set. Define
$$
 b=\gamma/H,\qquad a=(3-b)/(1+qH),\quad k=1-a,\qquad c=a+b=\frac{q+1}{1+qH}.
$$
The following mask tests suffice.

1. Each cell is full. For $i\to j$ and $x\in C_i,v\in C_j$ require
$$
 2\Omega_{xv}\ge q a h_i(v)+(c-1)F_{ij}.
$$
2. For nonadjacent distinct $i,j$, a positive sum $\sum_l F_{il}h_l(v)$ must give a path of length at most two from each $x\in C_i$ to $v\in C_j$. If $\langle F_i,F_j\rangle>0$, require the pair of cells to be full.

Then a level-$c$ primal is
$$
 Q=L(aI+bF)S,\qquad
 P=\tfrac k2 L(I-F)(I-F)^\top L^\top . \tag{15}
$$
Indeed $a,b\ge0$ and $a\le1$ since $qH+\gamma/H\ge2\sqrt{q-2}\ge2$. Each row of $Q$ has sum $c$. Within a cell the directed hit is at most $a$, since no sampled successor cell points back. The penalty is at most $k$ there. All within-cell entries fit.

For different cells use doubled budgets. On an arc $i\to j$ there is no common successor of the two indices and no two-step detour from $i$ to $j$, by absence of transitive triangles. The reverse hit is excluded by girth. The doubled total is at most $qa h_i(v)+(b-k)F_{ij}$, exactly the first test. In particular full adjacent pairs always pass, since $qaH+c-1=2$.

On a nonadjacent pair put $u=\langle F_i,F_j\rangle$. A direction costs at most $qbH(1-u)=(q-2)(1-u)$. Indeed a shared sampled index cannot send back to $j$ and the mass removed from row $i$ is at least $u$. The doubled penalty is $ku$. With $u>0$ there is a full pair, and either at most two directions at three or at most one at four. Thus the sum is at most $2(1-u)+ku\le2$. With $u=0$ the two-step paths pay for their own directions, one unit each at three and two in at most one direction at four. This proves (15).

The freedom to mix successors is literal. For example, take a skeleton consisting of cyclically arranged classes with complete arcs to the next class and no other arcs, with at least $q+1$ classes. Use uniform $F$ over the next class, and cyclic internal cells as below with independent deleted matchings on each skeleton arc. Cells in the same class share successors, the two-step joins are complete, and every adjacent pair is full. Thus nontrivial row mixtures and positive off-diagonal terms of $FF^\top$ both occur.

### 8.2. Sharp cyclic layers and prime examples beyond the mixed test

Let $G$ be a directed cycle of length $l\ge q+1$. Suppose all cells have order $m=qd+1$ and internal in- and outdegree $d$, with internal girth greater than $q$. Let the next-layer joins have in- and outdegree $Hm$, with no other external arcs. Assume within-layer and adjacent pairs are full and all two-layer jumps are realized in two steps. Then (15) with uniform laws gives the stated $c$, and **$c^*=c$**. Indeed the two masks are exactly the lifted cycle mask. Shared successors or predecessors can add nothing outside the same or adjacent layers. Each row of the mask sums to $(q+1)m$, and each row of $M$ sums to $1+q(d+Hm)=m(1+qH)$. Take $Y=\mathbf1\mathbf1^\top$ in (2).

This includes $C_4[C_4]$ at three and $C_5[C_5]$ at four, with $d=1,H=1$ and optimum one. In a lexicographic square the out-neighborhood actually contains the same-layer successor **as well as** the full next cycle. That successor points to the entire cycle, so there is no local sink. The general substitution theorem of [Wave 2, slot 1, §2.4](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md) also applies to these complete joins.

For **prime twists**, use internal cyclic steps $1,\ldots,d$, $d\ge2$, and delete an arbitrary perfect matching from each complete next-layer join. Then $H=1-1/m$ and
$$
 c^*=\frac{(q+1)m}{(q+1)m-q}>1 .
$$
There is no short cycle, since external steps must circle the layers and internal steps sum to at most $qd<m$ in at most $q$ moves. Two-step joins are complete by intersection of sets of size $m-1$. This also gives strong connectivity. Same-layer pairs share successors. Even a missing adjacent arc has a common successor, since the head has at least two internal successors. In any out-neighborhood the next layer minus one vertex is sinkless, and every same-layer successor sees some of that set. Internal transitive triangles alone occur $lm\binom d2$ times, cubic in the order at fixed $l$.

A module is a set whose members have identical incoming and outgoing relations to each outside vertex. A graph is prime if it has no proper module of size at least two. Within one layer distinct vertices are distinguished by the deleted matching. If a module meets exactly two layers, take an occupied layer $i$ with $i+1$ unoccupied. The other occupied layer sends nothing to $i+1$, forcing the external successors of a member in $i$ into the module, a contradiction. If at least three layers are occupied, for every occupied $i$ some occupied layer outside $\{i,i+1\}$ sends nothing to $i+1$. This forces at least $m-1$ vertices in the next layer and propagates around the cycle. Every excluded vertex would then have both a predecessor and a nonpredecessor in the module, impossible.

For $d\ge4$ even the second kind of row of [Wave 3, §5](../astra_w3_4_master_dnn_dense_tt_and_bare_allq/report.md) is impossible. Write $u,v$ for the masses of that row's successor part in the same and next layer, so $u+v\le1$. Averaging the external tests over the entire following layer gives $v(m-1)\le\gamma m$. On the $m-1$ next-layer targets the average direct cost is at least
$$
 q(1-u-v)+q u\frac{m-2}{m-1}+\frac{1+q(d-1)}{m-1}v .
$$
It must be at most two. Writing $A_0=1+q(d-1)$ and using $u\le1-v$ gives $q\gamma(m-1)\le q+[q(m-2)-A_0]v$. Substitution of the external bound forces $\gamma m A_0+q\gamma\le q(m-1)$, whereas $\gamma A_0\ge q$. This excludes the mixed criterion at every vertex. The first kind was excluded by sinklessness.

Internal deletions preserving minimum internal outdegree two give irregular prime examples as well. The same primal lower bound persists, using the original uniform laws. The upper bound by constant row sums is asserted only in the regular case. Likewise the ordinary interval circulant on $qd+1$ vertices with steps $1,\ldots,d$ alone has a local sink at offset $d$. Cyclic neighborhoods require additional structure in that example.

### 8.3. A half-priced adjacent pair at three

Let $d\ge8$ be even, $m=3d+1$, $r_0=3d/2$, and use at least five cyclic layers. Internally use the steps $2,\ldots,d$. A vertex $a\in\mathbb Z_m$ sends to $2a+Y$ in the next layer, where
$$
 Y=\{0\}\cup B,\qquad B=[d,d+r_0-2]\pmod m .
$$
Girth follows as before. Each next-layer target set is sinkless. Zero sees $d$, all but the last two interval members can advance by two, and the last two reach zero by steps $d/2+3,d/2+4$. Also $Y-Y=\mathbb Z_m$, since $B-B$ covers $\pm[0,r_0-2]$ and $B$ contains $r_0-1,r_0$. This gives common successors within a cell and supplies a successor inside the neighborhood for each same-layer target.

All two-layer jumps exist by $2B+B=\mathbb Z_m$, and adjacent pairs are reachable within two by $B+2(\{0\}\cup[2,d])=\mathbb Z_m$. Indeed these are overlapping translates of an interval, spanning respectively $3r_0-5$ and $r_0-1+2d$ consecutive positions. But the adjacent pair $a,2a-1$ has no arc or common successor since $-1+[2,d]$ misses $Y$. There is no reverse two-step path. Its plus entry is exactly $1/2$. Uniform laws give $h_i(v)=r_0/m<1/2$ on the next cell by invertibility of doubling. Take $H=1$ in (15). The doubled adjacent cost is at most $2r_0/m<1$, so even half entries fit.

Primeness follows by the same occupied-layer argument. Single-layer pairs have distinct translates of $Y$ because its isolated point is unique. With at least three occupied layers all external successors of members are forced into the next layer. The interval part alone increases the occupied size by at least $r_0-2$ until full, since doubling is bijective and adding each next consecutive translate grows a nonempty cyclic set until full. Hence every layer is full. This example shows why the weighted adjacent test is useful even when the completed mask does not dominate a lifted cycle mask.

### 8.4. Signed squares within layers when two-step pairs are missing

A different construction handles much sparser joins. It also permits arcs skipping a layer. When present they give a transitive triangle in the digraph of layers, so the hypothesis on the auxiliary digraph in §8.1 would fail for this partition. Fix $q=3,4$, $m=4(q+1)$ and any number $l\ge q+2$ of cyclic layers. Give every layer the internal steps $1,2,3,4$ in $\mathbb Z_m$. Choose arbitrary translations $t_i$. Write $D=4\mathbb Z_m$. The external targets of $(i,x)$ in layer $i+1$ are
$$
 x+t_i+\big(D\cup\{1\}\big),\qquad\text{optionally also }x+t_i+5 .
$$
The optional choices are independent. In one layer, say zero, allow a subset $R$ of the rows $x$ also to point to $x+t_0+t_1+3+D$ in layer two. At three any subset works. At four require that if some $x+h$ with $h\in\{0,4,8,16\}$ belongs to $R$, then $x$ or $x+4$ belongs to $R$.

These graphs are $\mathrm{QFree}(q)$. An internal short walk has positive advance at most $4q<m$, and the first full turn of the layers needs at least $l-1$ steps. Each layer is strongly connected and all consecutive layers communicate forward. Each progression of targets is a cycle under step four. Extra next-layer targets reach that progression internally. The same-layer successors at offsets $1,2,3$ see offset four, and the latter sees the same next-layer progression as the center. Thus all out-neighborhoods are sinkless.

These graphs are prime. The internal fourth power of the cycle is prime for these orders. In an internal module a pair at forward separation two to four forces all intermediate vertices by their opposite relations to the endpoints. A pair nonadjacent in both directions forces the vertex immediately following the first. From a consecutive pair $x,x+1$ one forces $x+5$ and then the intervening vertices after $x+1$, propagating cyclically. A module meeting two or more layers contains a full layer. Indeed among two occupied layers take one to which the other sends nothing, possible since there are no opposite layer steps. The four internal successors of its member must also lie in the module, and the intersection with a layer is an internal module. From a full layer every next-layer vertex has both a predecessor and a nonpredecessor there, forcing the full next layer. A module confined to one whole layer is excluded by the same mixed incidence.

Here are uniform rational certificates for all these choices. In a row at $x$ put mass $f_h/N$ at $x+h$ in its own layer, zero elsewhere. Use
$$
 P=\frac{w}{N}\sum_{i,x}(e_{i,x}-e_{i,x+s})^{\otimes2},\qquad v^{\otimes2}=vv^\top .
$$

| $q$ | $N$ | nonzero $h$ in order | corresponding $f_h$ | $s$ | $w$ | level |
|---:|---:|---|---|---:|---:|---:|
| 3 | 255 | 0, 1, 3, 4, 6, 10, 14 | 34, 85, 27, 51, 34, 7, 33 | 6 | 61 | $271/255$ |
| 4 | 4164 | 0, 3, 4, 5, 8, 10, 14, 16, 17 | 554, 232, 572, 824, 400, 186, 1072, 324, 132 | 10 | 893 | $358/347$ |

For clarity, the finite inequalities giving a proof for arbitrary layer count are as follows. Write $W(v)=f_v+q\sum_{a=1}^4 f_{v-a}$ with cyclic subscripts. The internal doubled price $p(v)$ is two on offsets of circular distance at most four or residue other than two modulo four. The latter pairs share a successor by the progression and the obligatory extra target. On the other offsets use the internal two-step price, one per direction present at three, two for either direction at four. For each $v$ modulo $m$ the verifier checks
$$
 \begin{aligned}
 W(v)+W(-v)+2w(2[v=0]-[v=s]-[v=-s])&\le Np(v),\\
 q\sum_{v-h\in D\cup\{1,5\}} f_h&\le2N,\\
 q\sum_{v-h\in3+D} f_h&\le(q-2)N .
 \end{aligned} \tag{16}
$$
Adjacent layers are full since four consecutive internal successors of the head meet the tail's external progression. This pays the second line, even with all optional arcs.

For the last line, every positive hit is supported by a path of length at most two. Measure the target offset relative to $x+t_0+t_1$. Residues zero and one are reached by two ordinary joins. Residue two can be hit by the certificate only through $h\equiv3\bmod4$, whose only positive offset is three, hence by an internal step followed by the skip. Residue three is hit through offsets divisible by four. At three these are zero and four. At four the condition on $R$ supplies one of these two witnesses. There is no reverse hit and no other nonzero cross-layer entry. This proves the two strict levels. In particular this method can leave pairs at distance two in the layer cycle completely unpaid when the actual mask is zero.

## 9. Adversarial checks and reproducibility

The program tests four graph types for each $q=3,4$, each at four integer seeds $s=0,1,2,3$. Each has $q+2$ layers. The counts are of labeled inputs, without quotienting by isomorphism.

* **Twist** uses §8.2 with $d=4$ and deleted target $(-1)^{i+s}x+(i+1)s$ in the next cell. **Ragged** removes the internal step one additionally when $x+i+s\equiv0\bmod3$.
* **Thin** uses §8.4 with $t_i=(i+1)s$ and optional arc exactly when $x+2i+s\equiv0\bmod(s+2)$. **Skip** adds the layer-zero skips in rows with $x+s\not\equiv0\bmod3$, using the standard representatives. At four, $x$ and $x+4\bmod20$ cannot both be omitted since their integer difference is $4$ or $-16$.

For each input the program checks walks through length $q$, strong connectivity, the absence of local sinks, and primeness. For the latter it closes every pair under adjoining all vertices that distinguish a member from a fixed pivot by either arc direction. Any containing module is closed under that operation. Every pair grows to the full set. The doubled plus mask is formed directly. The verifier checks every primal entry, and checks that every thin and skip instance has an actual missing pair from layer zero to layer two. Consequently **every allowed dual** on all 32 instances passes level one by (1). The program also checks the two lexicographic squares and the $d=8$ half-pair example.

### Independent dual search

With zero-based vertex indices $i$ in layer order, test
$$
 Y(\xi)=bb^\top+\xi G,\qquad
 0\le\xi\le\min_{G_{ij}<0}\frac{b_i b_j}{-G_{ij}} .
$$
Use three positive vectors, with entries $1$, $1+(i\bmod4)$, and $q^2$ if $(i^2+3i)\bmod7<3$ and one otherwise. Independently use three Gram directions.

1. The outer product of the vector $(-1)^i(1+(i\bmod3))$.
2. The Gram matrix of $((i\bmod5)-2,(i^2\bmod7)-3,(-1)^i)$.
3. The weighted path Laplacian $\sum_{i=0}^{n-2}(1+(i\bmod7))(e_i-e_{i+1})^{\otimes2}$.

All these choices are PSD. The interval is exactly the allowed entrywise-nonnegative portion of each ray. In the third case every positive parameter gives a positive definite matrix, since the path kernel is constant and $b$ has positive sum.

Every row floor is the lower envelope of the lines $b_i(Mb)_v+\xi(GM^\top)_{iv}$. The script keeps the least intercept for each slope and builds the lower envelope in decreasing slope order, removing a line when its new crossing is no later than its starting point. It checks the endpoints and every interior change of minimizing line. Between these points the difference in (2) is affine, so each comparison holds throughout the interval. The reported minimum is the ratio $\langle Y,\Omega_q^+\rangle/\sum d_i(Y)$ over positive denominators. The point count includes endpoints separately on each ray.

| $q$ | family | evaluations | minimum |
|---:|---|---:|---:|
| 3 | Twist | 141 | $52/49$ |
| 3 | Ragged | 192 | $26/23$ |
| 3 | Thin | 182 | $1129/560$ |
| 3 | Skip | 176 | $4947/2240$ |
| 4 | Twist | 151 | $85/81$ |
| 4 | Ragged | 151 | $85/77$ |
| 4 | Thin | 217 | $409/205$ |
| 4 | Skip | 209 | $357/164$ |

There was no separator in 1,419 endpoint or breakpoint evaluations on these 288 rays. A search restricted to rays alone would not justify a conclusion on the full cone. The independent primals give that conclusion on the stated families. The twisted regular minima coincide with their exact optima.

### Reproduction and scope

From the repository root run

~~~sh
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_w5_4_allq_bare_omega_and_cyclic_out_master_dnn/verify_astra_w5_4.py
~~~

The script is standalone and uses integer and rational arithmetic. A measured run exited with status zero, empty standard error, and peak resident memory of 16,192 KiB. No bytecode cache was created. The interval computation is part of Theorem 1. The width argument uses only elementary endpoint checks, and the internal signed certificates use the short modular inequalities (16). The remaining graph and dual checks are finite corroboration. These are mathematical arguments with a Python certificate, without a Lean formalization.

The starting local reductions, complementary counting, width error identity and signed substitution conventions are from [Wave 2, slot 1](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md) and [Wave 3, slot 4](../astra_w3_4_master_dnn_dense_tt_and_bare_allq/report.md). The new step in the bare proof is to keep complementary distances beyond the mask and propagate the loss of an earlier cut through (9)–(11). The DNN constructions use incomplete joins or within-layer signed differences. Neither argument gives unrestricted weighted CH on $\mathrm{QFree}(q)$.

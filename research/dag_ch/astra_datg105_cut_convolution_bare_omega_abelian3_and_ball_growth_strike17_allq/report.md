# DATG 105 · Distance cuts, three Abelian orbits, positive balls and two strips

Strike 17. All cutoffs are integers at least two. This is a mathematical report and a finite arithmetic replay. No new Lean result is claimed. The closure scorecard and the exact replay are in §5, before the proof appendix.

A finite graph is nonempty and simple, with tail-row adjacency $A$. Freeness through $p$ means that there is no directed cycle of length at most $p$, including loops and digons. Equivalently there is no positive closed walk that short, by taking a shortest closed subwalk. Put $M=I+qA$. Passage means $\min_v(Mw)_v\le1$ for every probability column $w$. A probability $u$ with $M^\top u\le\mathbf1$ proves it by pairing. Conversely such a law exists on every passing graph, by finite minimax. Indeed if the convex hull of rows misses the box bounded above by $\mathbf1$, strict separation gives a nonnegative normal by downward unboundedness. Normalizing it gives a strict witness to failure. For uniform $w$, passage yields $n\ge1+q\delta^+$.

**Main results.** Section 2 proves weighted passage for every action of a finite Abelian group on at most three orbits. Section 3 proves the proposed degree-five estimate (31), gives the optimal leading coefficient at each fixed degree, and forces at least $\lceil(k+4)/2\rceil$ outgoing neighbors in the strict subset growth problem. Section 1 proves $q(B_q(q)-1)\to-1$ and $q(B_{q+1}(q)-1)\to0$, then improves the order loss to $1-10^{-10}$ at a larger cutoff by using the same weight column at many centers. Section 4 converts the line test to an ordered finite problem and gives a coupled endpoint criterion. The unrestricted local path sign, the sharp line inequality and general CH remain open here.

## 1. Counting predecessors inside a distance prefix

### 1.1. Result

Use $p=q,q+1$, $j=\lfloor p/2\rfloor$, $r=\lceil p/2\rceil$. The bare mask $\Omega_p$ is the symmetrization of the Boolean union of forward reach through $r$ and backward reach through $j$, including equality. As in [DATG 99, B.1](../astra_datg99_bare_omega_and_allq_master_dnn_spectral_sdp_strike12_allq/report.md), $B_p(q)$ is the infimum on sinkless graphs free through $p$ of the maximum $c$ with
$$
 Q\ge0,\qquad Q\mathbf1=c\mathbf1,\qquad QM+M^\top Q^\top\le2\Omega_p .
$$
Matrix inequalities without a cone symbol are entrywise. The coefficient of adjacency remains $q$ in both problems.

**Theorem 1.** In each row of the table, for every $q\ge Q_0$,
$$
 B_p(q)\ge \frac{p(1-C/q)}q,\qquad
 n>(q-C)\delta^+\quad\text{on every graph free through }q.       \tag{1.1}
$$
One can also take $C=1+\tfrac72 q^{-1/4}$ for $q\ge 32^4$. In particular
$$
 \lim_{q\to\infty} q(B_q(q)-1)=-1,
 \qquad \lim q(B_{q+1}(q)-1)=0 .                                \tag{1.2}
$$

| $Q_0$ | $C$ | $1000H$ | $1000U$ |
|---:|---:|---:|---:|
|720|5.90|166|215|
|800|4.50|155|195|
|1000|3.30|140|157|
|1250|2.70|121|132|
|1500|2.40|116|111|
|2000|2.10|101|89|
|2200|1.99|99|82|
|3000|1.81|88|65|
|5000|1.61|76|45|
|8000|1.49|65|33|
|10000|1.44|66|28|
|20000|1.34|61|18|
|50000|1.25|43|11|
|100000|1.20|37|8|
|1000000|1.11|21|3|
|10000000|1.06|12|1|
|100000000|1.04|7|1|

All terminating decimals are rational. These are sufficient pairs, with no optimality assertion. A useful external comparison for **order alone** is [Arendacz, Grzesik, Kuc and Sikora, girth preprint](https://hexagonmath.org/pdf/2612.04042v1), whose stated $g\le n/\delta^++5/2$ gives $n\ge(q-3/2)\delta^+$ at all cutoffs for positive minimum degree. This comparison is independent of the proof below. It gives strict $n>(q-C)\delta^+$ for any $C>3/2$ starting at two. The numerical table also concerns the stronger local masked problem.

**Where the earlier constant went.** In DATG 99 the initial slope $a_0=1-1/q-1000/q^2$ was continued after $N=\lfloor .167q\rfloor$ with slope $a_0-1/N$ and total terminal bonus one. Thus $q(1-L_q^{\rm old})=q/N+1000/q$. The coefficient $q/N$ survives even as the initial excess beyond one tends to zero. More explicitly, in the two-endpoint count at horizon $t$ with proposed nondecreasing thresholds $f_0=0,f_i$ and $p_i=z_i-f_i$, the part dropped by summation by parts is
$$
  2\sum_{i=1}^{t-1}p_i(f_{t-i}-f_{t-i-1}) .
$$
With linear thresholds $f_i=ai$ the comparison at zero excess gives $a^2t(t-1)$ against $a^2t^2$. Thus a further application of just that zero-excess comparison has a linear deficit. In particular it would require $\sum_{i<t}p_i\ge at/2$ to pay the difference at an exact contact. The argument below keeps the actual prefix mass and uses both a predecessor count and a second count among endpoints of short walks. It has no continuation cutoff $N$.

The proof replaces the continuation in DATG 99, B.5. A cut is only needed just before a first failed prefix. We find **one vertex** reached by nearly all of the preceding prefix. Its own short walks can revisit only a small part of that prefix. This first bounds any large last-shell loss and then supplies many centers for a second count entirely on the last shell.

### 1.2. A local induction

Write $\ell=\lfloor q/2\rfloor$, $r_*=\lceil(q+1)/2\rceil$ and $a=1-C/q$. At root $o$, $S_l$ is its exact forward distance shell, $B_l$ the union of shells 1 through $l$, $s_l=x(S_l)$ and $z_l=x(B_l)$, with zero quantities through index zero. For a nonnegative column $x$ require scores $Mx\ge q$ only at depths strictly less than $t$. We prove, on all graphs free through $q$,
$$
        x_o=0,\quad 1\le t\le r_*\quad\Longrightarrow\quad z_t\ge at. \tag{1.3}
$$
Induct on graph order, taking the first failing $t$ on that order. A zero-weight root must have an exit and $s_1\ge1$, so $t\ge2$. We use (1.3) on every proper nonempty induced subgraph, with its own distances. With a local floor $D\ge0$ and horizon $l\le\ell$, this gives
$$
 x_v+2x(B_l(v))\ge 2alD/q,\qquad x_v+x(B_l(v))\ge alD/q.          \tag{1.4}
$$
Indeed move $x_v/q$ to any successor, zeroing the center. Scores needed elsewhere cannot decrease because there is no short return. Scale to apply (1.3). At a sink $x_v\ge D$ suffices. These remarks cover the induction base as well. For a global floor $D$, multiply the first inequality at $\ell$ by $x_v$ and sum. Opposite reaches are incompatible, so a positive total mass must be at least $2a\ell D/q$.

Put $i=t-1$. For a cut $l\in\{i,i-1\}$ with $l\ge1$, write
$$
 m=l-1,\quad P=B_m,\quad X=z_m,\quad L=S_l,\quad V=s_l,
 \qquad d=q(1-s_{l+1}).
$$
Inside $G=B_l$ the floor on $P$ is $q$ and on $L$ at least $d$, because exits can advance just one shell and cannot return to the original root. In particular the whole graph $G$ has floor at least $d$ if $d>0$. It is proper since it omits $o$. We have $z_t<at$, $z_b\ge ab$ for $b<t$. Thus $X\le q/2+1$, $X-am<3$, $V<3$ for both cuts, with the last two bounds improved to 2 at $i$.

### 1.3. The common vertex

Suppose $m\ge1$, $X-am\le\sigma$, where $0\le\sigma\le3$. There exists $z\in P$ such that the mass in $P$ **not** reaching $z$ by a positive walk of length at most $\ell$ inside $P$, including $z$ itself, is at most
$$
       M_\sigma=\sqrt{(1+2\sigma)q+15}.                          \tag{1.5}
$$
To prove this, at a vertex of $S_b$ inside $P$, its own half weight plus its open $\ell$-ball mass is at least $a(m-b)$ by (1.4). The original demand is intact through depths less than $m-b$ there. Split the mass into an early part of size $y$ and a late part of size $J=X-y$, cutting in shell order and allowing a fractional last atom. If the early part ends in shell $w$, its integrated lower bound is
$$
 a(m-w)y+a\sum_{b<w} z_b
 \ \ge\ a(m-w)y+a^2 w(w-1)/2
 \ \ge\ (m-1/2)ay-y^2/2-a^2/8 .
$$
The final inequality completes the square in $w$. For strict predecessors one must take care of a split atom. In fact the lower bound holds even with own coefficient $1/q$ by transfer. A sink with $m-b>0$ would have weight at least $q>X$, and for $m=b$ the lower bound is zero. If the early weights are $e_v$, their internal contribution, including that diagonal, is at most
$$
 y^2/2+\sum_v(e_v x_v/q-e_v^2/2)\le y^2/2+X^2/(2q^2)
$$
by the prohibition of opposite reaches and completion of the square. Thus the product mass of missing early-to-late pairs is at most
$$
 y(X-am+a/2)+a^2/8+X^2/(2q^2)\le M_\sigma^2/4 .
$$
For the last bound use $X<at\le q/2+1/2$, $\sigma\le3$ and $q\ge720$. Choose $J=M_\sigma/2$ if $X> M_\sigma/2$, otherwise take any vertex. Averaging over late targets gives one with missing early mass at most $M_\sigma/2$, and the remaining mass costs at most $J$. This proves (1.5).

Every walk from this $z$ in $G$ through time $\ell$ can visit only the indicated exceptional part of $P$. Otherwise a positive return to $z$ takes at most $2\ell$ steps. In particular, by the closed estimate in (1.4),
$$
             d/q\le (M_\sigma+V)/(a\ell).                        \tag{1.6}
$$
For $m=0$ the same estimate holds with $M_\sigma=0$ by using any center of $L$. Apply this first with $\sigma=3$ to both cuts. Set
$$
 D_0=\frac{2(M_3+3)}{a(q-1)},\quad
 \sigma_*=2D_0,\quad M_*=M_{\sigma_*},\quad
 D_1=\frac{2(M_*+2)}{a(q-1)} .
$$
From now on take $l=i$. Since $s_i,s_{i+1}\ge1-D_0$ (use $s_1\ge1$ at the first shell), $X-am<2a-s_i-s_{i+1}\le2D_0$. Thus $d/q\le D_1$. In particular
$$
    d>C,\qquad V<2a-1+d/q\le1+D_1 .                             \tag{1.7}
$$
The first inequality follows from $s_{i+1}<a$. The second keeps the excess of the current shell over one.

### 1.4. Counting inside the hit portion of the last shell

Choose positive integers $h,v$ with $k=\ell-h-v>0$. Write
$$
 R=1-M_* /(ah),\qquad R'=1-M_* /(av).
$$
Suppose $R>0$. In the case $m\ge1$ let $T$ be the part of $L$ reached by $z$ in $G$ by time $h$, of mass $W$. Then $W\ge R$. Indeed in $P$ the floor through depths less than $h$ from $z$ is at least $q(1-W)$, and the closed $h$-ball there costs at most $M_*$. Apply (1.4).

For a center $b\in T$, if it reaches a vertex $c$ of $P$ in $G$ within $k$ steps, the closed $v$-ball from $c$ in $P$ has mass at most $M_*$ since $h+k+v=\ell$. The same argument forces at least $R'$ mass in $L$ within $v$ steps from $c$ in $G$. All these are positive endpoints from $b$ by time $\ell$. Otherwise $b$ has intact floor $d$ in $L$ through depths less than $k$, so its own weight plus twice its open $\ell$-reach in $L$ (allowing walks in $G$) costs at least $2akd/q$. Sum against the center weights. Within $T$ the upper count is $W^2$, outside it at most $2W(V-W)$. Therefore
$$
              \min(2R',2akd/q)\le 2V-W\le2V-R .                  \tag{1.8}
$$
For $m=0$, directly use $2akd/q\le V$ by the same averaging over $L$, with $V=s_1\ge1$. It follows from (1.7)–(1.8) that a contradiction is guaranteed by
$$
       R'>1+D_1-R/2,\qquad 2akC/q\ge 2-R.                       \tag{1.9}
$$
Indeed the second branch would give $2akd/q<2-R+2(d-2C)/q$. The difference of the left and right sides is strictly increasing in $d$ since $ak>1$ and is already positive at $C$. This proves the induction under (1.9).

### 1.5. Checking the parameters

At each row take $h=\lceil Hq\rceil$, $v=\lceil Uq\rceil$. Put $y=1/Q_0$, $a_0=1-Cy$ and
$$
 m_0=\sqrt{7y+15y^2},\quad D_0^+=2(m_0+3y)/(a_0(1-y)),\quad
 m_1=\sqrt{(1+4D_0^+)y+15y^2},\quad D_1^+=2(m_1+2y)/(a_0(1-y)).
$$
They bound $M_3/q,D_0,M_*/q,D_1$, respectively. Round each square root up to the next multiple of $10^{-6}$. Use $R\ge1-m_1/(a_0H)$ and the analogous bound for $R'$ with $U$. Use $k/q\ge(1-y)/2-H-U-2y$. These substitutions in (1.9) are rational comparisons in the verifier, including $2D_0^+\le3$, $ak>1$ and $R>0$.

For the infinite formula let $s=q^{-1/4}\le1/32$. Use $H=7s/10$, $U=3s^2$ with the same rounding of the horizons. Then $a\ge1-2s^4$, $M_3/q\le2.65s^2$, $D_0\le5.4s^2$, $M_*/q\le1.02s^2$, $D_1\le2.1s^2$. Hence $R\ge1-1.46s$, $R'\ge0.65$, so the first comparison holds. For the second,
$$
  2ak/q\ge(1-2s^4)(1-1.4s-6s^2-5s^4)\ge1-1.59s .
$$
Multiplication by $1+3.5s$ gives at least $1+1.46s$. Each weakening uses only $s\le1/32$. This completes the parameter check.

### 1.6. Passage to matrices and the order bound

For a symmetric entrywise nonnegative $Y$ write $D_o=\min_v(MY_{o,:}^{\top})_v$. By girth the forward and backward tests off the diagonal in the raw mask are disjoint. Interchanging the endpoints of the backward terms gives
$$
 \langle\Omega_p,Y\rangle=\sum_o (x_o+z_j+z_r)\big|_{x=Y_{o,:}} .
$$
At a nonsink the same transfer as before costs at most $2x_o/q$, so (1.3) gives $x_o+z_j+z_r\ge ap D_o/q+(1-2/q)x_o$. For a level $c\ge0$ the necessary and sufficient dual inequalities are $\langle\Omega_p,Y\rangle\ge c\sum D_o$. The symmetrized products at fixed level form a compact convex set. Add the closed nonnegative cone and strictly separate if the mask lies outside. A separator must be nonnegative and minimizing the pairing over $Q$ amounts to choosing a minimizing vertex in each row. In the other direction just pair. Putting $Y=\mathbf1\mathbf1^\top$ gives $n\ge a(1+q\delta^+)$ at $p=q$ if sinkless. The zero-degree case is immediate.

For completeness $B_p(q)\ge1/2$ at every cutoff. Induct on order at horizon $\ell$, aiming at $x_o+2z_\ell\ge q/2$ at floor $q$. Sinks suffice directly. After transfer $s_1\ge1$. The preceding-order assertion summed against the weights gives total mass at least half any positive global floor. Within $B_i$, $i<\ell$, this gives $s_{i+1}\ge1-2z_i/q$. Thus $z_\ell\ge(q/2)(1-(1-2/q)^\ell)\ge q/4$ by $(1+2/(q-2))^\ell\ge2$ for $q>2$, and directly for two. The same matrix argument applies.

**Matching first-order upper bounds.** For both choices of $p$ put
$$
   L_p=\frac p{q+1}+\frac{2-(-1/q)^j-(-1/q)^r}{(q+1)^2},
   \qquad \Delta_q=L_{q+1}-1 .
$$
Then $B_p(q)\le L_p$. In particular $L_q<1$ for $q\ge3$, since $2+2/q<q+1$. Use the directed cycle in order $o,v_1,\ldots,v_r,H_0,\ldots,H_{2q+1}$ and from the last $r$ vertices add arcs to $H_0$. All cycles have length greater than $p$ by the length of the segment before any shortcut. Set $x_o=0$, $x_{v_i}=(1-(-1/q)^i)/(q+1)$ and all $H$-weights one except the last $r$, which are zero. Then $Mx\ge\mathbf1$. The matrix $e_ox^\top+xe_o^\top$ has denominator at least one and mask cost $L_p$ by summing the two geometric series. This uses DATG 99's $p=q+1$ construction also at **$p=q$**, where it improves the cycle bound one. The graph here is strong. This proves both limits in (1.2). The directed $(q+1)$-cycle itself still has level exactly one at $p=q$, by the full mask, uniform rows and the all-ones dual. At $q=2,p=3$ equality follows by orientation inside the first shell, since $s_1+2s_2\ge2$ at floor two after transfer and $s_1\ge1$.

### A smaller additive constant for the order bound

The local estimate can be strengthened **after averaging over roots with a common weight column**. The next result uses neither the twin mask nor semidefinite constraints. The cutoff is large because we use only a small fixed gain.

**Theorem.** For \(q\ge10^{60}\), in every graph free through \(q\), any nonzero column \(x\ge0\) with \(Mx\ge q\mathbf1\) has
\[
               x(V)>q-1+10^{-10}.
                                                               \tag{1.B}
\]
In particular \(n>(q-1+10^{-10})\delta^+\), by taking \(x_v=1/\delta^+\) when the degree is positive. The order assertion alone has additive constant strictly less than one. We do not transfer this particular gain to arbitrary row-dependent columns in the mask dual.

Use \(\delta=10^{-10}\), \(\epsilon=10^{-13}\), \(C=1+\epsilon\), \(a=1-C/q\), \(\ell=\lfloor q/2\rfloor\), \(r=q-\ell\). The asymptotic estimate of Theorem 1 gives (1.3)–(1.4) at this \(a\), since \(7q^{-1/4}/2\le\epsilon\).

**An estimate with a prescribed first shell.** Write \(a'=1-3/(2q)\) and \(\beta=10^{-5}\). If a root of weight zero has first shell mass at least \(1+J+[J>0]\), where \(-1/10\le J\le \beta q\), and all vertices at depths 1 through \(t-1\) have scores at least \(q\), then
\[
                  z_t\ge a't+J\qquad (1\le t\le\ell).             \tag{1.C}
\]
For a first failure \(t\ge2\) use the notation of §1.2 at \(i=t-1\), \(m=i-1\). Then
\[
 d>3/2,\qquad V<1+d/q,\qquad X\le a'm+J+2.
\]
The bound on \(V\) follows from \(z_m\ge a'm+J\) when \(m\ge1\) or \(J\le0\). At \(m=0\) and \(J>0\) the extra unit at the first shell rules out a first failure at two.

For \(m\ge1\) the early integral of §1.3 is bounded below by
\[
  (m-1/2)a'y-y^2/2-(a')^2/8+a'(w-1)J,
\]
using the ordinary (1.4) inside the prefix and \(z_b\ge a'b+J\) for its earlier cuts. Since \(X\le q/2+\beta q+2<.6q\), its missing product mass is at most \(.6\beta q^2+4q\), including the split-atom correction of §1.3. Indeed \(X-a'm\le J+2\), \(-a'(w-1)J\le q/10\), and the correction plus \((a')^2/8\) costs at most one. This is below \(M_0^2/4\) for \(M_0=q/200\). Splitting off the late mass \(M_0/2\) as before, or taking any vertex when \(X\le M_0/2\), gives a common vertex with exceptional mass at most \(M_0\).

Apply (1.6) and (1.8) with this exceptional mass, \(h=v=\lceil q/40\rceil\), \(k=\ell-2h\), using the ordinary slope \(a\) on all auxiliary balls. Since \(V<2\), we get \(d/q<.011\), \(V<1.011\), \(R=R'>.79\), \(2ak/q>.89\). Both entries of the minimum in (1.8) exceed \(2(1.011)-.79\), a contradiction. For \(m=0\) and \(J\le0\), (1.6) and \(2akd/q\le V\) give the same contradiction. This proves (1.C).

**Prefixes of a nearly tight root.** Put \(U=x(V)\) and suppose \(U\le q-1+\delta\). For the original weights set
\[
 F_b=x_b+x(B_\ell(b))+x(B_r(b)),\qquad E(b)=F_b-aq .
\]
Reach in the two opposed directions is disjoint since \(\ell+r=q\), hence \(\sum_b x_b F_b\le U^2\). Transfer of \(x_b/q\) as in §1.2 gives \(E(b)\ge(1-2/q)x_b\) at nonsinks. A sink would have \(x_b\ge q>U\). The weighted mean of \(E\) is at most \(\delta+\epsilon\). Choose a root \(o\) with \(E(o)\le2\delta\), perform that transfer, and use the transferred weights in the shell calculations about \(o\). Thus \(E_i=z_i-ai\ge0\) and \(E_\ell\le2\delta\).

We show backwards that \(E_i\le20\delta\) for \(1\le i\le\ell\). Suppose \(E_{i+1}\le20\delta\), and use the cut at \(i\). We have \(X-am\le 2+20\delta\), \(X\le z_{i+1}\le a\ell+20\delta<q/2\), \(V\le 2+20\delta\). Use (1.5)–(1.8) with \(\sigma=3\), exceptional mass at most \(4\sqrt q\), and now
\[
                  h=v=\lceil 10^{-14}q\rceil,\quad k=\ell-2h.
\]
Thus \(R=R'\ge1-10^{-14}\), \(2ak/q\ge1-5\cdot10^{-14}\), and \(d/q<10^{-14}\) when \(d>0\). Also
\[
 V\le 2a+E_{i+1}-1+d/q\le1+E_{i+1}+d/q.
\]
For \(i=1\) this last inequality follows directly from \(z_2=V+1-d/q\). The return alternative \(2R'\) in (1.8) is too large. Using the single-layer version there if \(i=1\), we conclude
\[
 d(1-5\cdot10^{-14}-2/q)\le1+2E_{i+1}+10^{-14},
 \qquad d\le C+3E_{i+1}.
\]
The final upper bound holds also for \(d\le0\). As \(E_i=E_{i+1}+(d-C)/q\), each backward step multiplies the upper bound by at most \(1+3/q\). Over \(\ell\) steps the product is at most eight since \(1+3/q\le(1+1/q)^3\), and \((1+1/q)^\ell\le\sum_{t\ge0}(\ell/q)^t\le2\). This closes the backward induction.

Write \(d_i=q(1-s_{i+1})\). We have \(d_i\le1+7\cdot10^{-9}\) for every \(i<\ell\), and \(\sum_{i=1}^{\ell-1}(C-d_i)=q(E_\ell-E_1)\le2\delta q\). At most
\[
     (2\delta+7\cdot10^{-9}/2)q/10^{-7}<.04q
\]
indices have \(d_i<1-10^{-7}\). Thus at least \(.45q\) indices \(2\le i<\ell\) satisfy \(d_i\ge1-10^{-7}\). We discarded the first layer so all remaining shells use the original weights.

**A gain on most vertices of each such shell.** Fix one of these indices. Use the same hit set \(T\subseteq L=S_i\) as in §1.4, with mass \(W\ge1-10^{-14}\), and \(V\le1+3\cdot10^{-9}\). For \(b\in T\) put
\[
 f_b=x_b+2x\big(L\cap B_\ell^{G}(b)\big),\qquad G=D[B_i(o)],
\]
where \(D\) denotes the original graph. The two alternatives of §1.4 show \(f_b\ge1-2\cdot10^{-7}\). The weighted mean over \(T\) is at most \(2V-W\le1+7\cdot10^{-9}\).

Call a member of \(T\) exceptional if it reaches \(P\) in \(G\) within \(k\) steps, or sends at least \(.001\) mass directly into \(L\). In the first case \(f_b\ge2R'\). In the second case, when the first does not apply, work inside \(L\) at horizon \(k\) and scale by \(q/d_i\). The floor is intact through the required depths. Zeroing the center affects no other demanded row by girth, and its first shell has scaled mass at least \(.001q/d_i\ge 2+\beta q\). Thus (1.C) gives
\[
       f_b\ge 2d_i(a'k/q+\beta)>1+10^{-5}.
\]
The first case has this gain too. By the mean bound the exceptional mass is at most
\[
 W\frac{2\cdot10^{-7}+7\cdot10^{-9}}{10^{-5}+2\cdot10^{-7}}<.03 .
\]
Write \(T_0\) for the remaining set, of mass at least \(.96\).

Every \(b\in T_0\) sends at least \(1-x_b/q-.001\ge .998\) mass to \(S_{i+1}\), since it has no exit to \(P\) or to the root. This shell has mass at most one. Let \(Y\) consist of its vertices receiving arcs from more than \(.75\) mass in \(T\). The missing ordered mass from \(T_0\) to \(S_{i+1}\) is at most \(.002x(T_0)\), whereas each omitted target misses at least \(x(T_0)-.75\) mass. Hence \(x(S_{i+1}\setminus Y)<.01\).

No \(y\in Y\) can reach **any** vertex \(b\in T\) within \(\ell-1\) steps in the original graph. Otherwise concatenate with the closed \(\ell\)-ball from \(b\) inside \(G\) restricted to \(L\), of mass at least \(f_b/2>.49\). This must meet the predecessors of \(y\) in \(T\) because \(.49+.75>V\). The final arc gives a forbidden closed walk of length at most \(2\ell\).

Now take \(b\in T_0\) and in the original graph delete only the outgoing arcs of \(b\) whose heads are outside \(Y\). Leave all weights outside \(b\) unchanged. Give \(b\) zero weight. No other required score falls through horizon \(\ell\), since no demanded vertex can point back to \(b\). The first shell has mass at least \(.988\), so (1.C) with \(J=-.02\) gives at least \(a'\ell-.02\) mass of positive endpoints, all outside \(T\). In addition the original closed ball of this radius sees at least \(f_b/2-(V-W)>.48\) mass inside \(T\). For the other radius, transfer gives \(x(B_r(b))\ge ar-x_b/q\). Thus
\[
 E(b)\ge .48-.02-(a-a')\ell-x_b/q>.20 .
\]
This holds at disjoint sets of mass at least \(.96\) in at least \(.45q\) shells. As \(U<q\), the weighted mean of \(E\) exceeds \(.20\cdot .96\cdot .45\), contradicting its upper bound \(\delta+\epsilon\). This proves (1.B).

**A shifted consequence.** On every graph free through $p=q+1\ge10^{60}+1$, the shifted game with coefficient $q$ passes, strictly for sinkless graphs. In fact suppose $Mx\ge q\mathbf1$ and $U=x(V)\le q$. A sink would require all mass $q$ there, with all other vertices pointing to it. Otherwise §1.6 at $p=q$ with $C\le2$, summed with center weights $x_b$, gives
$$
 (1-2/q)\sum x_b^2\le U(U-q+2)\le2q .
$$
Thus $\max x_b\le2\sqrt q$. Now $(I+pA)x\ge(p-2/\sqrt q)\mathbf1$. Normalize to floor $p$ and apply (1.B) at $p$ to get $U>(p-1+10^{-10})(1-2/(p\sqrt q))>q$. The argument with a sink describes all equality laws, and a singleton is the only case with positive equality. No graphwise strictness of the bare matrix program follows just from this common-column argument.

### 1.7. What remains of the path test

Let $p=q+1$ again. Work at a zero center, floor $q$ through depths $<r$. Write $s_0=0$, $\epsilon_i=s_{i-1}+qs_i-q$, $w_{r+1}=0$ and $qw_i=1+[i\le j]-w_{i+1}$. Then
$$
 z_j+z_r=q(1+\Delta_q)+\sum_{i=1}^r w_i\epsilon_i.                 \tag{1.10}
$$
Indeed each coefficient telescopes, and the zero-error solution is $s_i=q(1-(-1/q)^i)/(q+1)$. The $w_i$ are strictly positive by backward induction. From (1.1) the weighted error is bounded below by $1-(1+1/q)C-q\Delta_q$, hence by $-O(q^{-1/4})$. The possible shortfall in this estimate has larger order than $q\Delta_q\sim2/q$.

**Exact reduction.** The infimum of the local left sides of (1.10) divided by $q$ is *equal* to $B_{q+1}(q)$. For the forward implication apply transfer and §1.6. Conversely keep only the rooted ball, delete arcs into the root and all arcs out of its last shell, and send the last shell into a fresh directed cycle of length $p+1$ with weights one. All old demands survive, the last shell has score at least $q$, and no new vertex is in the charged radii. A demanded sink already costs at least $q$ with coefficient two and cannot improve the path upper bound. Thus it suffices to use the construction for rows without such sinks.
Pair with $Y=e_ox^\top+xe_o^\top$ as before. The root has no incoming arcs, and every other row of $Y$ has minimum score zero (evaluate away from the root). The denominator is at least $q$. In particular a value at or below $-q\Delta_q$ in the error sum would disprove graphwise strictness. Conversely if graphwise strictness fails, some local row in that graph has cost at most $q$, since scores normalized to $q$ allow clipping all weights at $q$, giving compact local problems at finitely many roots. The infimum over orders need not be attained.

**A reduced obstruction for either threshold.** If (1.10) falls below the path answer, or if it is at most $q$, a corresponding witness can be chosen to have all the following properties.

1. Only the rooted ball is retained. Every nonroot vertex has strictly positive weight. The last shell consists of one vertex, with no outgoing arcs in this ball.
2. Every demanded row has score **exactly** $q$, including the root. The square matrix of these rows against the nonroot columns of $M$ is invertible. Its inverse times $q\mathbf1$ is the only possible column.
3. For each demanded tail all absent nonloop arcs to nonroot heads whose depth is at most one greater than the tail's depth must have a return path of length at most $q$. In particular every penultimate vertex points to the unique last one. If $D$ is the square matrix in item 2 and $c$ the vector of costs $1+[\mathrm{depth}\le j]$, then $D^{-\top}c\ge0$.

Choose the fewest vertices and then minimize cost over those rooted graphs. Delete all zero-weight nonroots and recompute distances, discarding unreachable vertices and vertices beyond the horizon. Scores still needed are unchanged, since every surviving demanded vertex had all its positive successors retained. Costs cannot increase. Hence any minimizing row has full nonroot support.

The last layer cannot be empty. Otherwise on the nonempty positive ball there is a global floor $q$, with every cost coefficient two. At $q=2$ orientation gives total mass at least $q$. For $q\ge3$ repeat the preliminary half-radius induction of §1.6 with $j=\lfloor(q+1)/2\rfloor$ and factor $3/5$ in place of $1/2$. We have $2j\le q+1$ and
$$
 (1-5/(3q))^{-j}\ge 1+5j/(3q)+25j(j+1)/(18q^2)>2 .
$$
Hence twice the total is at least $6q/5>q(1+\Delta_q)$.

Take a vertex of the minimizing face of the linear program on the nonroot weights. This face is compact since all cost coefficients are positive. There are at least as many active demand constraints as variables, by full support and the rank criterion (otherwise perturb a null direction both ways). This forces a singleton last layer, square invertibility and every demand binding. Every minimizer is a convex combination of vertices of the same face and therefore obeys the same equalities. If an arc as in item 3 could be added without a short cycle, distances would be unchanged and the old optimum would remain optimal by the choice across graphs. It would have a slack demanded row, impossible. Finally a negative entry in $D^{-\top}c$ would allow increasing the corresponding demand by a small amount along the inverse column and decreasing the objective. This also proves rationality of the reduced search.

**A sufficient case giving the exact sign.** Suppose every prefix $B_i$, $1\le i<r$, has a nonempty subset within $S_i$ closed under exits inside $B_i$, and its induced shifted game passes. Its internal floor is at least $q(1-s_{i+1})$, so $s_i\ge q(1-s_{i+1})$. This makes every error nonnegative. At equality all these chosen subsets must carry the entire shell weight and achieve equality in their games. Conversely these equalities with internal floor $q(1-s_{i+1})=s_i$ and $s_1=1$ suffice. Positive equality forces the selected sets to be whole shells. The hypothesis permits arbitrary Abelian three-orbit components by §2 and, by (1.B) and the shifted consequence, **arbitrary** terminal components lying in the last shell for $q\ge10^{60}$. The sign on unrestricted realizable rows is unresolved.


**An unbounded-width case of (B21).** Here is a second case, which allows a terminal component to run back to the very first shell. Take $q\ge20$, $p=q$ or $q+1$. At a root suppose each nonempty $B_i$ for $1\le i<r$ has a terminal strongly connected component that is either

* contained in $S_i$ with passing induced game, or
* a single directed cycle as an induced graph, with no restriction on how many earlier shells it meets, or
* a singleton.

Then $z_t\ge f_t$ at each available horizon through $r$, where $u_0=0$, $u_i=1-u_{i-1}/q$ and $f_t=\sum_{i=1}^t u_i$. In particular (B21) has nonnegative weighted error at $p=q+1$. If the hypothesis holds at every root, the bare level is at least $1+\Delta_q$ there.

Suppose a first failure occurs at $t=i+1$. Use $P,L,V,d$ of §1.2 at $i$. Then $d>u_i\ge1-1/q$, $V< u_i+(d-u_i)/q<1+d/q$, $z_i<t\le q/2+1$, and $s_{i-1}<3$ when $i>1$, by subtracting $f_{i-2}$. In particular $V<d$ since $d>u_i$. A passing terminal component inside $L$ contradicts this directly. A singleton in $P$ would have weight at least $q$. A directed cycle wholly in $L$ passes by averaging as it has at least $q+1$ vertices.

In a remaining cycle let $h$ be the number of vertices in $P$ and $l$ the number in $L$. Its $h$ earlier rows have score at least $q$ from their own weight and their unique successor in the component. Thus $hq\le(q+1)z_i$, giving $h<q/2+2$ and $l>q/2-1$. In particular both parts occur. Let $b\ge1$ count the cycle edges entering $L$ from $P$. Their tails lie in $S_{i-1}$. Sum over the unique predecessors of the $l$ vertices of $L$. By terminality every exit inside $B_i$ is the indicated cycle edge. Hence
$$
 (q+1)V\ge bq-3+(l-b)d\ge q-3+(l-1)d .
$$
But $(q+1)V<(q+1)(1+d/q)$ would give $(l-2-1/q)d<4$, impossible since $(q/2-3-1/q)(1-1/q)>4$. This proves the assertion. The path gives equality.

For a concrete wide example, take $p=q+1$ and a cycle of length $q+2$. Add a source adjacent to a consecutive block of $q+4-r$ vertices. From the source the remaining $r-2$ positions arrive one at a time. At horizon $r-1$ the only terminal component in the prefix spans all $r-1$ shells. Before then a terminal singleton exists, and the cycle roots have directed paths in the indicated radii. Thus the class is sinkless with unbounded required terminal width. This condition concerns the actual prefixes, with no heredity assumption. Give the cycle constant weight $q/(q+1)$ and the source weight zero. All scores are at least $q$, yet $\epsilon_r=q/(q+1)-q<0$ since the last new vertex arrived at time $r-1$. The aggregate is positive. Thus the sign of an individual error cannot replace (B21).

### 1.8. Putting the diagonal credit and the two twin tests to work

Let $\widehat\Omega_p$ complete both raw directions on pairs with a common predecessor or a common successor. Put $\Gamma=\widehat\Omega_p-\Omega_p$. The DNN program adds a symmetric PSD matrix on the left of the doubled primal inequality and uses $2\widehat\Omega_p$ on the right. Gate 2 is $p=q$, level one. In §1.6 its dual test simply restricts to $Y\succeq0$ as well as $Y\ge0$. Indeed the sum of the nonnegative and PSD cones is closed. Converging sums bound both diagonals, hence all PSD entries by the two-by-two minors, then the other summands. Separation against the PSD cone is exactly positivity on rank-one squares.

Assume the graph is sinkless. Here is a sufficient test allowing many different comparison rows. Suppose each zero-center local cost is at least $qL_i$ at floor $q$. Take stochastic rows $T_i$ and put $K=TM$, $b_i=(c-L_i)_+$. Then level $c$ follows if
$$
 (1-2/q)I+\Gamma-\operatorname{Sym}(\operatorname{diag}(b)K)
       =P+N,\quad P\succeq0,\quad N\ge0 ,                       \tag{1.11}
$$
where $\operatorname{Sym}$ is the average with the transpose. Indeed $D_i\le\sum_yK_{iy}Y_{iy}$, and transfer leaves exactly the diagonal credit used on the left. Pair with $Y$ and use nonnegativity of the trace product of PSD matrices. A simpler sufficient specialization with constant $b_i=b$ and doubly stochastic $T$ is
$$
       b\le1-2/q,\qquad bq\operatorname{Sym}(TA)\le\Gamma.        \tag{1.12}
$$
Here $I-\operatorname{Sym}(T)$ is PSD since its quadratic form is $\frac12\sum T_{ij}(u_i-u_j)^2$. Thus at $p=q$, (1.1) and (1.12) give Gate 2 without a cyclic partition whenever such a $T$ exists for $b=C/q$. The $(q+1)$-cycle still forbids any uniform improvement above one at $p=q$ even with both additions.

**Strong prime family and strict gains.** Take $l\ge 2q+5$ layers of seven points, cyclically ordered. From label $x$ go to $x+S$ one layer ahead, $S=\{0,1,3\}$ modulo seven. The graph is free through $q+1$. For each vertex take $T$ uniform over the four vertices in the preceding layer **not** pointing to it. This is doubly stochastic. Since the six ordered distinct differences of $S$ cover every nonzero residue once, every off-diagonal pair in a layer is a twin pair, invisible to the bare mask. Within that layer $TA$ has zero diagonal and all off-diagonal entries $1/2$ (of the three possible predecessors of a different label, exactly one is shared). There are no other entries. Thus (1.12) works for $b=2/q$ at $q\ge4$. The term $bT$ itself falls on pairs absent even from the twin mask, and the $bqTA$ term falls on new twin entries. Both resources are necessary for **this decomposition**. This is not a claim about necessity for all optimal primal solutions.

For $p=q$ we obtain level at least $1+(2-C)/q$ for every table row with $C<2$, and for $p=q+1$ at least $(1+1/q)(1-C/q)+2/q$. A stronger direct local estimate here gives a gain at every $q\ge4$. Inside the charged radii every arc advances exactly one layer in the rooted ball, so $s_i+qs_{i+1}\ge q$ by any vertex in the nonempty current shell. Write $L_p$ for the path value
$$
 L_p=\sum_{h\in(j,r)}\sum_{i=1}^h\frac{1-(-1/q)^i}{q+1},
$$
counting both members of the list even if equal. Telescoping gives the level $L_p+2/q$ in the completed program. In particular $L_q>q/(q+1)$ by the geometric sum, while $L_{q+1}=1+\Delta_q$. Thus the gains exceed both worst-case bare upper bounds. There is strict separation for (1.11) on each of these graphs, even after **reoptimizing** $T$. With $P=0$ and constant $b>0$, both $T$ and $TA$ must be supported on the diagonal and new twin pairs, hence within layers. The first condition forces the second support into the next layer, impossible. Without twins, testing the vector of ones gives a negative quadratic form at $b=2/q$ for every stochastic $T$ since the outdegree is three. These are failures of the residual test. The unrestricted pure optimum on these graphs has not been bounded from above by this argument.

The graph is strong by using arbitrary numbers of full turns with steps zero and one. A module is a subset with identical incidences to each outside vertex in each direction. A module of size at least two in a single layer is impossible because the successor sets are distinct. In a module meeting two layers, any outside successor of a member would have to be a successor of members in two layers, impossible. So the module is closed and hence the whole graph. This proves primeness. For a separation in the other direction a directed cycle of length $q+1$ passes Gate 2 at equality by uniform rows, but has $\Gamma=0$ and cannot satisfy (1.12) for any positive $b$.

**Construction and exact positive equality.** For $c=1$ take $0\le L_i\le1$ by weakening as needed. Let $C_i$ be the row counting the two open radii and giving weight $2/q$ at its center. Transfer gives $C_i x\ge L_i\min Mx$ for every nonnegative $x$. Choose $R_i\ge0$ of sum $L_i$ with $R_i M\le C_i$, by separating the scaled convex hull of the rows as in the introduction. Now $Q=R+\operatorname{diag}(b)T$ is stochastic and $\operatorname{Sym}(QM)+P\le\widehat\Omega_p$ by (1.11). For rational data all these linear selections can be made by enumerating the vertices of the respective feasible polytopes. A weighted row law can be obtained by finding a probability $v$ with $v^\top QM\le\mathbf1^\top$ and using $Q^\top v$. Indeed for every probability $x$ the quadratic bound $x^\top QMx\le1$ implies $\min QMx\le1$, so the introductory separation applies again.

For any strictly positive probability $w$, write $d=\min Mw$. Equality $d=1$ holds exactly when the following conditions hold together.

* $\widehat\Omega_p$ is full, $Pw=0$, $N=0$.
* $C_i w=L_i d$ for each $i$, and every $T_i$ with $b_i>0$ is supported on the minimizing scores.

In fact $d>0$. In the chain
$$
 1\ge w^\top\widehat\Omega_p w
   = \sum_i w_i(C_i w+b_i T_i M w)+w^\top(P+N)w\ge d
$$
each difference is nonnegative. Positivity, and the zero quadratic form criterion for a PSD matrix, give exactly the listed conditions in both directions. For higher levels one may first scale down, and no equality is possible when the level is strictly above one.


One obtains explicit primal matrices as well. For each root choose a walk of length $r$. Put the mass $w_{i+1}$ on its vertex at time $i$, $0\le i<r$, using (1.10)'s recurrence at the chosen $p$. The sum of these masses is $L_p$ by telescoping against the zero-error sequence. The directed product fits the two-radius cost row with diagonal $2/q$, since each chosen vertex sends only to the next exact shell and $w_1\le2/q$. Write $R$ for these rows. Take $Q=R+bT$ and in the half-symmetrized convention $P=b(I-\operatorname{Sym}(T))$. This realizes the stated level. To use the doubled convention of Gate 2 replace $P$ by $2P$.

**Strict separation from the three-orbit criterion in both directions.** Delete just the step-three arc at one vertex in the seven-point construction. Keep the same $T$ and choose walks using step zero. The matrix $TA$ can only decrease. Within each layer at least one of the common-successor and common-predecessor tests is unaffected, since only one join changed. Thus the same certificate works. The proof of primeness is unchanged, since the one smaller outgoing set is still distinct from the others. The unique vertex of outdegree two is fixed by every automorphism. All vertices in a given layer have the same directed distance from it modulo $l$, distinct for distinct layers. No action on at most three orbits is possible. A nontrivial module is also impossible by the preceding closure argument. Even on these irregular graphs setting $P=0$ in the residual test still fails by support. With twins deleted the sum test still fails using minimum degree two.

Conversely on the directed $(q+1)$-cycle at $p=q$, the zero-center local minimum is exactly $qL_q$ by the local path recurrence with matching weights. Thus at level one every $b_i\ge1-L_q$. The all-ones test in (1.11), for **any** stochastic $T$, would require
$$
 1-2/q\ge (1-L_q)(q+1)
 =1-\frac{2-(-1/q)^j-(-1/q)^r}{q+1}.
$$
This is false for $q\ge4$ because $j,r\ge2$ and $2+2/q^2<2+2/q$. The cycle is strong prime and passes at equality with a transitive Abelian action. These separations concern the sufficient procedures, not the underlying weighted inequality.

**Allowing unequal column sums, with no cycle cover.** In (1.12) doubly stochasticity can be replaced by a column sum bound $\lambda$ if $b(1+\lambda)/2\le1-2/q$. Indeed
$$
       u^\top T u\le\tfrac12\sum_{ij}T_{ij}(u_i^2+u_j^2)
                 \le (1+\lambda)\|u\|^2/2 .
$$
Use $P=(1-2/q)I-b\operatorname{Sym}(T)$ with the same $Q$. There is a family of strong prime examples of period one where no choice of parent rows as below can be doubly stochastic.

For $q\ge5$ start with two directed cycles of lengths $q+3$ and $q+4$ sharing just a single vertex $o$. Replace each vertex by seven labels, and each arc by the same three shifts $S$ as before. This is strong by the zero and one shifts, and has exactly the two base lengths among its simple projected cycles, both realized using shift zero. Its period is one. The two child layers of $o$ have only seven possible predecessors between fourteen vertices, precluding any directed cycle cover. For a module meeting distinct layers, any outside successor forces the layers met to be the two final layers before $o$. Any outside predecessor forces them to be the two first layers after $o$. Strong connectivity supplies both for every proper such module, impossible. Single-layer modules are excluded as before. The seven vertices above $o$ are distinguished by their outdegree. The distances **to** this set already distinguish more than three orbits.

Choose one parent for each base vertex, either parent at $o$, and use the uniform four nonpredecessor labels there for $T$. Its column sums are at most two. Through radius $r$ the projection has no repeated arrivals at different times. Even if the path branches at $o$, the branches cannot merge in this time. Thus the same walk rows realize $L_p$. The new entries of $TA$ outside a single layer go between the two first layers after $o$. They are at most $1/2$ by the same difference count (zero for equal labels), and the two layers are invisible to the bare mask in both directions. Every such cross pair has a common predecessor over $o$. Hence $b=2/q$ still works since $3/q\le1-2/q$. This proves the same strict levels on a family with no cyclic partition of period greater than one. In particular this construction uses neither a directed cycle cover nor an Abelian action with at most three orbits.

**An actual change of optimum at the threshold, on the same graph.** For either $p=q,q+1$ take $q\ge7$. Use the intact seven-label cyclic construction above. Prepend a path of $r$ arcs
$$
                   v_0\to v_1\to\cdots\to v_r
$$
ending at a single old vertex $v_r$. The other $r$ vertices are new, with no additional incidences. This is a sinkless example with a source. It is not strong. At either radius parameter its **exact pure linear optimum with both twin tests** is $L_p$, whereas the DNN optimum is at least
$$
               L_p+b,\qquad b=1-L_q+q^{-3}.                    \tag{1.13}
$$
Here $L_q$ uses the two radii for $p=q$, even when evaluating (1.13) at $p=q+1$. Consequently the pure level is strictly below one at $p=q$, and the DNN level is at least $1+q^{-3}$. At $p=q+1$ the gain over $1+\Delta_q$ is of order $1/q$.

In fact every vertex still has exact one-layer advances in the charged radii, so the walk matrix $R$ gives the lower pure bound. For the reverse inequality put $x_{v_0}=0$, $x_{v_i}=(1-(-1/q)^i)/(q+1)$ for $1\le i\le r$ and give all remaining vertices weight one. The scores are at least one. At $v_0$ there is no incoming arc and no twin with any other vertex. Therefore the symmetric star from §1.6 costs exactly $L_p$ even with twins and has denominator one.

For (1.11) take $T$ equal to the identity on the new vertices and the old comparison matrix on the core. Let $A_0$ consist just of the $r$ new arcs and let $T_C,I_C$ be the core blocks extended by zero. Then the residual in (1.11) splits as
$$
 \underbrace{(1-2/q-b)I-bq\operatorname{Sym}(A_0)
       +b(I_C-\operatorname{Sym}(T_C))}_{P}
 +\underbrace{\Gamma-bq\operatorname{Sym}(T_C A)}_{N}.
$$
The core twin pairs are still invisible to the bare mask, so $N\ge0$ since $bq\le2$. The last term of $P$ is PSD by double stochasticity on the core. For the remaining part use the vector $f_i=(i+1)(r+1-i)$ on the path including its old endpoint, zero just outside the path. Then
$$
 (\operatorname{Sym}(A_0)f)_i=f_i-1
       \le(1-4/(r+2)^2)f_i .
$$
This bounds the quadratic form by the same scalar times the squared norm, by applying $2z_i z_j\le z_i^2 f_j/f_i+z_j^2 f_i/f_j$ on each arc. It thus suffices that
$$
       b(q+1)-(1-2/q)\le 4bq/(r+2)^2 .
$$
For $q\ge12$ use $|(-1/q)^{\lfloor q/2\rfloor}+(-1/q)^{\lceil q/2\rceil}|\le2/q^2$ in the formula for $L_q$. The left side is at most $(3+3/q)/q^2$, while $bq\ge1-3/q\ge3/4$ and $r+2\le3q/4$ give a right side at least $16/(3q^2)$. The five smaller cutoffs are direct rational substitutions, included in the replay. This proves (1.13) with the explicit primal $R+bT$. The pure rows and the same star work at $2\le q<7$ without the PSD assertion, taking a path of two arcs when $r=1$ so that the first successor still has a unique predecessor. In that case give the old endpoint weight one. In particular even the universal pure **twin-completed** infimum at $p=q$ has rescaled limit $-1$.

## 2. Finite Abelian actions on three orbits

**Theorem A.** Suppose a finite Abelian group acts by automorphisms on a nonempty finite digraph with at most three orbits. If the graph is free through $q$, then for every probability $w$,
$$
                    \min_v ((I+qA)w)_v\le 1 .
$$
This includes unequal orbits and nonfaithful actions. The assertion concerns the actual signed game. In particular a direction of positive excess need not have positive reverse excess.

### A.1. Conventions and inputs

Write $n$ for the **group order** in this section. Choose origins in the orbits. Let $L_i$ be the stabilizer, $\ell_i=|L_i|$, and let $S_{ij}$ consist of translations taking origin $j$ to an out-neighbor of origin $i$. Write $A_i=S_{ii}$ and $F_i=A_i\cup L_i$. Our signed matrix has diagonal $-d_i$ and off-diagonal $E_{ij}$, with
$$
             d_i=n-\ell_i-q|A_i|,\qquad E_{ij}=q|S_{ij}|-n .
$$
These are the row averages of the shifted game minus one, in group units, acting on the three orbit masses. Indeed the orbit sizes are $n/\ell_i$, the blocks have row degrees $|S_{ij}|/\ell_j$ and constant column sums, so averaging over a row orbit gives this formula. Constant weights on each orbit attain all the averages. Thus failure is precisely simultaneous strict positivity for some masses, which by perturbing can be taken strictly positive.

Every positive closed color word of length at most $q$ has sum of masks missing zero. Internal $F_i$ factors permit pauses. Conversely sums hitting zero give closed walks. Any list of triangles and pairs can be spliced since they intersect on three colors. Internal factors can be appended at any visited color. Whenever a summand fills fibers of a subgroup, a zero sum in that quotient lifts. Two fibers with total size larger than the subgroup order also fill their sum fiber by intersection.

We use Kneser's sum theorem in its usual finite Abelian form. If $H$ is the full period of a sum of nonempty sets, the cardinality in the quotient is at least one plus the sum of the image sizes minus one apiece, and every partial sum there is aperiodic. We also use
$$
     |U+V|\ge |U|+|V|-b
$$
if some element has exactly $b\ge1$ representations. For $b=1$ the two occupied fibers giving that representation have at least $|H|-1$ holes between them by intersection, so Kneser proves it. Otherwise delete $b-1$ representing first coordinates. In particular, padded sets containing $L_i$ with only stabilizer representations of zero gain their non-pause sizes on addition. This shows $d_i\ge0$ and $q|A_i\cap K|+\ell_i\le|K|$ for any subgroup containing $L_i$.

We use the earlier proved cases and structural lemmas of [P79](../astra_datg79_nonbipartite_twocolor_mixed_walks_and_three_orbit_ch_allq/report.md) and [P84](../astra_datg84_prime_order_k_orbit_and_abelian_three_orbit_strike8_allq/report.md). The following specifies the dependencies. The needed earlier proofs are collected in the appendix, retaining their original numbering.

* P84 §§1,4 give passage on up to two orbits, at $q=2,3$, and if every pair is mutual heavy or has nonpositive total. Heavy means strictly positive. A terminal strong component of the heavy digraph would itself have to fail, by restricting its rows. Consequently a remaining failure has a singly heavy arc on a directed heavy triangle and at most two mutual pairs.
* P84 Lemma 4.2 gives the shape of a deficient mutual pair used below. Its hypotheses and the lifting argument are separated in A.3.
* P79 §4.2 gives the small-defect prefix lemma. We use it at $q=4$ with remainder two and give the short proof there. For $q\ge6$ we also use the structural implication of P84 §§5.2–5.3 stated in A.4, including its uncapped conclusions.

Work by induction on group order, so an entrywise domination by the group-unit game of a smaller three-orbit action is sufficient. At a cyclic quotient of order $qu+1$ with kernel size $Z$, if after shifts every mask lies over $[0,u]$ and all stabilizers lie in the kernel, restrict to the three kernel orbits. This loses at most $uZ$ labels per entry while subtracting $quZ$ less in each signed entry, so gives precisely this domination. Shifting origins translates the masks by potential differences and leaves closed sums unchanged.

For clarity, the following elementary game rules will be used throughout.

1. If every pair total is at most each incident deficit, the signed quadratic form is nonpositive on nonnegative vectors by $2xy\le x^2+y^2$. Pairing with a strict witness proves passage.
2. Suppose all deficits are positive and every mutual pair total is at most both its deficits. Divide entries $ij$ by $\sqrt{d_i d_j}$, a positive diagonal congruence preserving strict feasibility. Let $a,b,c$ be the three forward entries and $A,B,C$ their reverses in this normalization. Replace negative reverses by zero. There are at most two positive reverses. Failure requires
$$
                    abc+aA+bB+cC>1 .                       \tag{A1}
$$
For example if $C=0$, the inequalities $x<ay$, $y<Ax+bz$, $z<cx+By$ imply the claim by substitution. Each mutual product costs at most $1/4$, since $a+A\le1$ on a mutual pair and likewise elsewhere. Thus $abc\le1/2$ suffices. Also if all three forwards are at most one, use $ab+a(1-a)+b(1-b)\le1$ after choosing $C=0$. The difference is $(1-a)^2+(1-b)^2-(1-a)(1-b)$.
3. In **unnormalized** units, for forwards $a,b,c$ in order $12,23,31$ and reverse $21\le-h<0$, a failure requires $bc>h d_3$ whenever $bB\le d_2d_3$, with $B=E_{32}$. Indeed $bz>hx+d_2y$, $cx+By>d_3z$ give the claim by substitution. The product hypothesis follows from two-orbit passage, including when one entry is nonpositive. This rule keeps the negative reverse even if both other pairs are mutual.

### A.2. A small-sum lemma

**Lemma A.1.** Suppose in a finite Abelian group
$$
 |X|=m+2,\quad |Y|=m+1,\quad |X+Y|=2m+2,\qquad |D|\ge m+1.
$$
Then $|X+D|\ge 2m+2$.

Suppose otherwise. Take $K$ the period of $X+D$, of size $k$, and write $m=kv+u$, $0\le u<k$. Use primes for images modulo $K$. Kneser gives
$$
           (2v+1)k\le (|X'|+|D'|-1)k\le2m+1 .
$$
Thus both images have size $v+1$, $2u+1\ge k$ and $u\le k-2$. The total holes of $X$ over its support number $h=k-u-2\le(k-3)/2$. Write $|Y'|=v+1+l$, $|(X+Y)'|=2v+1+j$. Here $l\ge0$ and $j\ge1$ since $2m+2>(2v+1)k$. Each incomplete sum fiber requires a $Y$-fiber of size at most $h$ in **every** projected representation. There are at most $2l$ such small fibers since the holes of $Y$ number $lk+h+1<(2l+1)(k-h)$. Each projected sum has at least $s_0=\max(1,1+l-j)$ representations by the representation inequality. Summing the holes of the sum fibers over these representations costs at most $2lh$, because for each small $Y$-fiber a translate of $X$ alone leaves at most $h$ holes in total. But the actual number of holes is
$$
             (j-1)k+2h+2>2jh\ge 2lh/s_0 ,
$$
a contradiction. This proof avoids any assumption about the period of the projected sum $X'+Y'$.

### A.3. A deficient mutual pair, with only one required mutual pair

Call a mutual pair deficient if $d_i<E_{ij}+E_{ji}$ at either endpoint. At four none is deficient by P84 §4.1. For $q\ge5$ take the deficient pair $12$, deficient at 1. For the support calculations orient the display as $12,23,31$, reversing all arcs and negating labels if necessary. All bounds on counts then transfer back by reversing the indices. The final obstruction uses rule 3 in the original orientation or an entrywise domination in that orientation.

Put $P=S_{12}+S_{21}$, $H=\operatorname{Stab}P$, $s=|H|$, $N=n/s=qm+t$, $q=2r+\epsilon$ with the ordinary remainders. The individual pair comparisons and Lemma 4.2 of P84 give
$$
 r+1\le t,\quad 3t\le2q,\quad |P|/s=2m+1,\quad
 |\bar S_{12}|=|\bar S_{21}|=m+1,\quad |\bar F_1|\ge m+1 ,
$$
where bars are modulo $H$. These inputs use only the one deficient pair. In particular each occupied fiber of either direction has size $>ts/q>s/2$. Also $L_1,L_2\le H$ and
$$
       |A_1\setminus H|>\left(m-(2q-3t+1)/q\right)s .       \tag{A2}
$$
The lemma gives either a tight cyclic quotient of order $qu+1$, $u\ge1$, with $P$ full over $[1,2u]$ and a nonempty part over zero only, or a cyclic bottom of order $N$ with $\bar P=[1,2m+1]$.

**Tight quotient.** One through $a$ copies of $P$ cover $[1,2au]$ with full fibers whenever used below. For the internal masks at 1 and 2 use $r$ pairs if $q$ is odd to get residues at most $u$. For even $q$ use $r-1$ pairs, first with one and then two copies of the internal residue, obtaining $c\le2u$, $2c\le2u$ since $4u<qu+1$. Type 1 fills the projected prefix $[0,u]$ with pauses, by (A2) and $m=uz+m'$ for kernel size $z$ in the barred group as in P84 (4.4). Every pair touching 1 or 2 lies in $[0,2u]$ by completion with $r-1$ copies of $P$ and $\epsilon$ factors $F_1$. The two masks of the original spoke have images opposite translates of $[0,u]$, since both have at least $u+1$ residues and their sum has span $2u$ less than half the order. Here and below a sum in such an interval has additive linear spans after translation. Differences between two choices in one summand have unique representatives of magnitude below half the order, independent of the other choices.

Each triangle lies in $[0,3u]$ by completion with $\lfloor(q-3)/2\rfloor$ copies of $P$ and a factor $F_1$ for even $q$. Shift the first forward mask to $[0,u]$. The sum of the other two forward masks must then lie in $[0,2u]$. The span argument and heaviness force both to be translates of $[0,u]$ with starts summing to zero. Shift the third origin to remove the starts. The pair bound confines every reverse to $[0,u]$, and the intervals force all stabilizers into the kernel.

For type 3 use the forward triangle followed by as many pairs $P$ as fit within $q-4$ steps, with one extra $F_1$ for an odd remainder. When $q\ge6$ at least one full pair is present, giving full fibers over $[1,(q-1)u]$. At five the same conclusion follows from the triangle and $F_1$ alone. Write $K$ for the full outer kernel in the original group. The restricted spoke is still mutual heavy, since its two excesses dominate the original ones by the label count in A.1. Its sum is $P\cap K$ since the two normalized spoke masks have outer images $[0,u]$. This sum has full period $H$ inside $K$ and remainder three by P84 (4.4). Thus the restricted deficit $d'_1$ is at least $2s$ by P79 Theorem 4.2. As $d_1<4s$,
$$
       5(u|K|-|A_1\setminus K|)=d_1-d'_1<2s.
$$
Each positive outer $F_1$ fiber therefore contains more than $|K|-2s/5$ points. Each occupied outer fiber of the first forward mask has more than $3s/5$, already in one $H$-fiber. Adding these fills every required outer sum fiber, including residue one, because $[0,3u]+[1,u]=[1,4u]$. In all cases $A_3$ is confined to $[0,u]$. Kernel descent proves passage.

**Cyclic bottom.** Put $e=t-r$ and $b=2m+1$. Then $1\le e$, $2e\le r$, $3e\le r+2\epsilon$ by the displayed remainder bounds (for $r=2,3$ one has $e=1$). Positive numbers of at most $j$ pairs fill $[1,jb]$. An internal residue $c$ at 1 or 2 is at most $2m+e$ for even $q$, or $m+e-1$ for odd $q$, by $\lfloor(q-1)/2\rfloor$ pairs. Take $a=2e-\epsilon$, $j=r-e+\epsilon$. Then $c\le jb$, and the first $a$ multiples of $c$ avoid the final $jb$ residues before zero, so they cannot wrap. Since $a(m+1)+jb=N$, one has $c\le m$. Hence $\bar F_1=[0,m]$. Every pair residue $c$ is at most $2m+e$ by $r-1$ pairs and $\epsilon$ factors $F_1$. Use $j=r-e\ge e$ pairs and $\epsilon$ factors $F_1$ to exclude the final $jb+\epsilon m$ residues from its first $e$ multiples. Again $c\le jb$ prevents a wrap and $e(2m+2)+jb+\epsilon m=N$, so $c\le2m+1$.

The two masks of $P$ are intervals of size $m+1$ by the span argument. Shift the first forward one to $[0,m]$, the reverse to $[1,m+1]$. Each triangle residue $c$ is at most $3m+e+1$ by using $\lfloor(q-3)/2\rfloor$ pairs and an extra $F_1$ for even $q$. In fact $c\le 3m+1$. If $c=3m+\delta$, $2\le\delta\le e+1<t$, write $t=j\delta+f$, $0\le f<\delta$. Then $3j+2f\le\lceil3t/2\rceil\le q$ (at two check parity, at larger $\delta$ use $f\le\delta-1$). Take $j$ such triangles, $f$ pairs at $2m+1$ and fill the remaining steps with residue $m$ at 1. The sum is $N$ and lifts by a pair if $f>0$, otherwise by two triangle fibers each larger than half because of the original spoke.

Consequently the two remaining heavy forward images sum into $[0,2m+1]$. The span is below half the order, so at least one of them has exactly $m+1$ residues. Each of its fibers is larger than half. The forward triangle thus fills every occupied fiber, ruling out zero. Its image is in $[1,3m+1]$, so the other two images sum into $[1,2m+1]$ and both are intervals by their sizes. After shifts the forwards are $[0,m],[0,m],[1,m+1]$ in order, the triangle fills $[1,3m+1]$, and $L_3\le H$. Type 3 has internal residues at most $m+e$ by a triangle, $\lfloor(q-4)/2\rfloor$ pairs and an extra $F_1$ if needed. More directly the bound is $N-1-(3m+1)-\lfloor(q-4)/2\rfloor b-\epsilon m=m+e$. Now set $a=2e+1-\epsilon$, $j=r-e-2+\epsilon\ge0$. One triangle and $j$ pairs cover $[1,3m+1+jb]$, whose length is at least $m+e$ (since $j+1\ge e$ when $\epsilon=1$, and for even $q$ use $3e\le r$). The first $a$ multiples again cannot wrap and $a(m+1)+3m+1+jb=N$. Thus every internal residue is at most $m$ and each deficit is at least $(t-1)s$ by growth in $H$.

Every pair containing a forward mask misses residue zero, since otherwise its zero fiber exceeds half and two copies return. The pair bounds therefore put the two remaining reverses in $[1,m+1]$ and $[0,m]$ respectively. If both are present, their maxima sum to at most $2m$ by taking the first reverse at $m+1$ and using the reverse triangle bound. Indeed the total is at most $3m+2<N$ even at $m=0$, since $t\ge3$. Thus at least one reverse has at most $m$ residues, giving excess at most $-ts$. Rule 3 applies since $(q-t)^2\le(t-1)t$. If the calculation used the reversed orientation, apply the same obstruction to the original triangle. The deficient pair is unchanged and the two remaining forward bounds and opposite deficit bound hold in the original ordering too.

### A.4. The triangle period and all cutoffs from six on

Now suppose there is **no** deficient mutual pair. Let $T$ be the sum of the three heavy forward masks. Reset $H$ to the period of $T$, $s=|H|$, $G=\mathcal G/H$, $N=|G|=qm+t$, $R=\bar T$, $|R|=3m+c$, $q=3r+e$. Bars refer to this quotient. All stabilizers lie in $H$. Use units of $s$ for the signed entries in the rest of the proof. Write $X,Y,Z$ for the forward images. Their sizes are $m+1+v_i$, where $v_i\ge0$, $\sum v_i\le c-1$ by Kneser and $c\ge1$. Their excesses are at most $x+qv_i$, $x=q-t$. At $\sum v_i=c-1$ each partial sum is critical, of size the sum of the two sizes minus one. Write $D$ for the reverse image opposite $X$, with corresponding notation after rotation.

We recall the triangle charge, including its proof. Put $J=\max(0,\lceil(rc+1-t)/e\rceil)$ for $e>0$ and $J=0$ otherwise. If $e=0$ one must have $rc\le t-1$. At every root
$$
         d_i/s\ge D_*:=r(c+3J)                              \tag{A3}
$$
except possibly for $c=1,t=q-1$. Indeed the union of one through $r$ copies of $R$ has at least $r|R|$ points by padded unique representation. Its first $e$ expansions by $\bar F_i$ miss zero, so when $J>0$ some increment is at most $m-J$. Otherwise expand $R$ by $q-3$ steps to get some increment at most $m$ since $t-1-c<q-3$ except as stated. Lift the preceding set to $U\supset T$ of full fibers, and let $b=|U+F_i|-|U|$. The mass of $jF_i$ outside $L_i\cup(U+F_i)$ is at least $j(|A_i|-b)$ for $1\le j\le3$. To see this apply the representation inequality at zero to $F_i$ and $(j-1)F_i\cup U$, starting with $0F_i=L_i$, then subtract $\ell_i+|U+F_i|$. Thus the union of the positive internal returns through three steps and $T$ has size at least $|T|+3(|A_i|-b)$. Pad this union by $L_i$ and add $r$ copies and $e$ internal factors. Only pauses represent zero, proving (A3). Also, if $\bar F_i$ has $b_0$ nonzero residues and those fibers have $f$ holes, internal growth in $H$ gives
$$
                  d_i/s\ge q(m-b_0)+t-1+q f/s .             \tag{A4}
$$

Suppose $q\ge6$. For $c=1$, if each deficit in these units is at least $x$, apply (A1). Otherwise we use the following already proved implication from P84 §§5.2–5.3. Under $c=1$, $r+1\le t\le q-r-1$ or $t=q-1$, and $d_i<xs$ at some orbit, either all masks descend at a tight cyclic layer as in A.1, or $r+1\le t\le q/2$ and every unordered pair total in units of $s$ is at most $q-2t$. This is the structural part of that proof, before applying any capping. In the latter case P84 obtains a prefix or the empty bottom, the pair images in $[0,2m]$, and opposite start fibers disjoint after reflection. Thus the total bound applies to the actual entries. In the tight case its confinement proof uses a triangle and up to $q-5$ prefix steps to test **every** reverse. These are exactly the alternatives needed here. The remainder hypothesis follows from (A3), since $t\le r$ gives $D_*\ge4r\ge x$ and $q-r\le t<q-1$ gives $D_*\ge r\ge x$. At the bottom $q-2t\le r$ and rule 1 applies by (A3).

For $c\ge2$ and $J>0$, the sum of forward bounds satisfies the following chain except for its last comparison at $r=e=c=2,J=1$. The sum is at most
$$
 q(c+2)-3t\le ec+6r+2e-3+3eJ\le 9D_*/4 .
$$
The last difference after multiplication by four is $(9r-4e)c+(27r-12e)J-24r-8e+12$. It is nonnegative from $c=2,J=1$ except at $r=e=2$, where only $c=2,J=1$ needs attention. There $x\le5$, product at most $13\cdot25<10^3/2$. Otherwise the arithmetic-geometric mean gives product at most $(3D_*/4)^3<D_*^3/2$. Thus rule 2 applies.

When $J=0$, $rc\le t-1$ forces $c\le3$. At three necessarily $e=2,t=q-1$, so the product is at most $(q+1)^2\le(3r)^3/2$ by checking $r=2$ and dividing by $r^3$. At two, if all $v_i=0$ then $x\le r+1\le 2r=D_*$ suffices. Otherwise take $|X|=m+2$, $|Y|=|Z|=m+1$. Rule 2 works if
$$
                     x^2(x+q)\le4r^3 .
$$
This holds for $x\le r-1$ since $(r-1)^2(4r+1)<4r^3$, and for $x=r,e=0$. The only cases left have $e=1,t=2r+1$ or $e=2,t\in\{2r+1,2r+2\}$. By Lemma A.1, $|D|\ge m+1$ implies $|P|\ge2m+2$ for $P=X+D$.

If $e=2,t=2r+1$ then $-P$ misses all one through $r$ triangle sums, so $|P|\le N-r(3m+2)=2m+1$. In the other two cases $x=r$, and the product test already works unless the actual forward excess on $X$ exceeds $4r$. Thus its occupied fibers each have more than half the elements, since even the maximum excess is only $4r+e$. Every occupied $P$-fiber therefore has more than half. A single zero residue or two opposite residues give a return in four steps, so $P$ is free through two. Any mixed sum with a triangle lifts automatically. At $e=2$ count $r$ padded triangle sums and one padded pair by unique representation, obtaining $1+r(3m+2)+|P|\le N$. At $e=1$ count $r-1$ padded triangles and two padded pairs to get $1+(r-1)(3m+2)+2|P|\le N$. Both yield $|P|\le2m+1$. Hence in every outstanding case $|D|\le m$ and the reverse excess is at most $-t$. Rule 3 applies since $(r+1)^2\le2rt$. This completes all $q\ge6$.

### A.5. Cutoff five

Here is a useful projection fact at this cutoff. Suppose $|D|\ge m+1$. Choose a maximal subgroup $K$ of $G$ preserving disjointness between $R$ and $-(X+D)$ modulo $K$. This disjointness holds initially since a triangle and a pair cost five. Both sums in the new quotient are aperiodic by maximality. Write $k=|K|$, $m=kv+u$, $0\le u<k$, and $M=N/k=5v+t'$ with $kt'=5u+t$. All four images have size at least $v+1$. Kneser gives $t'\ge2$, and each point above these minima costs one in the remainder, twice for $X$.

If $k>1$ and $t'\ge3$, at least two of the three forward images have size $v+1$ unless $t'=4$ and both $Y,Z$ have size $v+2$. In the former case every fiber of each minimal image contains at least $u+1>k/2$ points, making $R$ periodic, impossible. In the exception $X$ has at least $u+1>4k/5$ points per occupied fiber. We give the needed argument here since two large supports are possible. The projected sum $X'+Y'$ has size $2v+2$ by equality, and $Y$ has at most $k+(k-u-1)$ holes over its support. Thus at most one $Y$-fiber has size at most $k-u-1$ and $X+Y$ has at most $k-u-1$ holes over its support. Every occupied $X+Y$ fiber is at least $u+1$. The same one-small-fiber argument for $Z$ shows that $R$ has at most $k-u-1$ holes over $3v+3$ fibers. But $t'=4$ entails $5(k-u)=k+t$, and $|R|=3m+c$. This forces $c\ge 2(k-u)+1$. Here $h=k-u\ge 2$, since otherwise $X$ would be full over its support. Thus this exceptional alternative requires $c\ge5$. Moreover the **actual** forward excess in units of $s$ is at most $5h-t=k$, since $X'$ has just $v+1$ fibers. The same bound holds for the reverse. At $t=0$ these arguments work even for $|D|=m$, because $u=0$ would give $t'=0$ with $|D'|\ge v$, already impossible by disjointness. We only use this strengthening when $D$ is nonempty. If $t=0$ then $m\ge1$.

At $k>1,t'=2$ all four image sizes are minimal, so each forward fiber has size at least $u+1>2k/5$. In a group of size $k$ the sum of three such fibers is either full or periodic by a subgroup of index two. Indeed if the full period has index $h$, the projected size is at least $3(\lfloor 2h/5\rfloor+1)-2$, which can fall below $h$ only at $h=2$ (check through nine and use $6h/5-2\ge h$ thereafter). In the latter case all three fibers lie in single cosets of that subgroup. Since each forward mask has fewer than $3k/5$ holes, at most one fiber of each can be so small. Hence all nonfull sums use the same exceptional triple and share its period. Aperiodicity forces $k=2$, $u=0,t=4$ and $c=1$ since $|R|\le2(3v+1)$ and the upper endpoint would be periodic.

We now apply the projection fact. At $c\ge t$ the deficits are at least $D_*=c+3\lceil(c+1-t)/2\rceil$. For $c\ge13$, $4(5c+10-3t)\le9D_*$ by $5c\ge53+3t$, so (A1) holds by the arithmetic-geometric mean. For $5\le c\le12$ the following tiny integer reduction suffices. Enumerate $0\le v_1\le v_2\le v_3$ with sum at most $c-1$, putting $a_i=5-t+5v_i$. Remove cases with $a_3\le D_*$ or $2a_1a_2a_3\le D_*^3$ by rule 2. The remaining $(t,c,D_*;a_1,a_2,a_3)$ are
$$
 (0,5,14;10,10,15),\quad(2,5,11;8,8,13),\quad(4,5,8;6,6,11).
$$
Each singly heavy pair total is at most $D_*$. Indeed at $k=1$ disjointness and Kneser exclude $|D|\ge m+1$ (and even $|D|=m$ for $t=0$) since $c\ge t$. At larger $k$ the only relevant exception has $c=5$, hence $h\le2$ and the forward excess is at most $10-t$. Otherwise the reverse costs at least $t$ (five if $t=0$). Mutual pairs are nondeficient, so rule 1 applies.

For $1\le c\le4$, $c\ge t$, every reverse has excess at most $-z$, $z=t$ if positive and $z=5$ otherwise. Use the upper game with all reverses $-z$ and diagonals $-D_*$. For positive forwards $a,b,c'$ passage follows from
$$
            abc'\le D_*^3+z^3+D_*z(a+b+c') .                  \tag{A5}
$$
Indeed a strict witness $(u,v,1)$ requires $c'u>D_*+zv$, hence $(ac'-D_* z)v>D_*^2+zc'$ and $(D_*c'+z^2)v<bc'-zD_*$. Multiplying the positive comparisons gives the strict opposite. For the finite check substitute $a_i=5-t+5v_i$ in (A5) over exactly the same triples as above. Every difference right minus left is nonnegative. Entrywise comparison justifies testing the upper forwards themselves.

Now $c<t$. If $k=1$ in the projection fact, a reverse with $|D|\ge m+1$ requires
$$
        |X|+|D|-1\le |X+D|\le 2m+t-c .
$$
When the bounds coincide, $0\in X+D$ since $R$ misses zero. Thus any summand of size $m+1$ whose original fibers exceed half excludes equality by using the pair twice.

* At $(c,t)=(2,3),(3,4)$, all reverses therefore have excess $\le-t$. Equation (A5) applies with $D_*=c,z=t$ on the same finite triples.
* At $(2,4)$, if $|X|=m+2$, then $|D|\ge m+1$ requires equality and $|D|=m+1$. The reverse need not be heavy. Nonetheless, if zero occurs, its contributing reverse fiber has size at most $s/2$ by repeating the pair. This gives reverse excess at most $5/2-4=-3/2$, sufficient by rule 3 since the other two forwards are at most one and $D_*=2$. Otherwise if all three forward images have size $m+1$, their fibers exceed half. A reverse with $m+2$ residues is therefore impossible by the equality test. Each row sum is at most zero.
* At $(1,2)$, $d_i/s\ge1$. Any $D$ with at least $m+1$ points must have exactly that many, and $0\in X+D$. The two contributing fibers have size at most $s/2$ each. Thus the pair total is at most one. For $|D|\le m$ the same follows from $3-2=1$. Use rule 1.

For $(1,3),(1,4)$ we record the internal argument. Let $K$ be the period of $R+2\bar F_i$ in $G$, and use $k,v,u,t'$ as above. The projected nonzero internal support has size $b$, and $f$ denotes the holes in those fibers measured in original group elements. Kneser and internal growth give
$$
  5v+t'-1\ge |R'|+2b\ge3v+1+2b,\qquad
   d_i/s\ge (5(v-b)+t'-1)k+5 f/s .                           \tag{A6}
$$
If $b=v+1$ then $t'=4$, and some occupied nonzero fiber has at most half its points. Otherwise the nonzero projected set would itself be free through five by lifting two terms, impossible by padded growth. Thus $d_i/s\ge k/2$. For $b=v$ necessarily $t'\ge2$. At $t=3$ a deficit below two now requires $b=v+1$, $k\le3$, $4k\equiv3\pmod5$, hence $k=2,u=1$. But then $|R|=6v+4>2(3v+1)$ contradicts (A6). So all deficits are at least two and rule 2 applies.

At $t=4$ all deficits are at least $1/2$. Unless some deficit is below one, use rule 2 again. At such a low orbit (A6) forces $k=1$, $|\bar F_i|=m+2$, and $f<3s/5$. All its nonzero fibers therefore have more than $2s/5$ points. Each forward has more than $4s/5$ per fiber. Take any incident forward $X$ and its reverse $D$. If $|D|\ge m+1$, then $X+D+3\bar F_i$ misses zero, because one nonzero internal residue fills the sum fiber with the forward, and a projected zero on the pair alone is excluded by repetition. Take the period of this sum and reset $k,v,u,t'$ for it. Kneser gives
$$
 5v+t'-1\ge |X'|+|D'|-1+3(|\bar F_i'|-1).
$$
Thus $t'\ge2$ and $|\bar F_i'|=v+1$, impossible at $k=1$. For $t'\ge3$ each of these fibers in $G$ has at least $u+2>k/2$ points, so $2\bar F_i$ is periodic, contrary to the original aperiodicity of $R+2\bar F_i$. At $t'=2$ the image of $X$ also has size $v+1$, so apply the three-fiber argument above to $X+2\bar F_i$, aperiodic for the same reason. It forces $k=2,u=0$, making $\bar F_i$ full over its support, again impossible. Thus this incident reverse has excess at most $-4$. Rule 3 applies since $1\le4/2$. This completes cutoff five.

### A.6. Cutoff four

Here $r=e=1$. When $J>0$ we have $c\ge t$ and $D_*=4c+3-3t$. The sum bound $4c+8-3t$ is at most $9D_*/4$ for $20c\ge5+15t$, hence for $c\ge1,t\le c$. Thus rule 2 applies. For $c=2,t=3$ the deficits are at least two. All forwards are at most one except possibly a single $X$ of size $m+2$, of excess at most five. The half-product test works unless this excess exceeds four. Then every occupied $X$-fiber is larger than half. Thus $X+D$ misses zero and its own negative by repeating a pair, and has at most $2m+1$ points. Lemma A.1 gives $|D|\le m$. Use rule 3.

It remains that $c=1$ and $t=2$ or three. Every forward image has $m+1$ points. For any orbit $i$,
$$
                      \bar F_i\subseteq G\setminus(-R)
$$
by one-step completion. At $t=3$, if all deficits are at least one use rule 2. Otherwise take $d_i/s<1$. Formula (A4) forces $|\bar F_i|=m+2$ and fewer than $3s/4$ holes in its nonzero fibers. In particular any two **distinct** nonzero fibers fill their sum, so no two distinct nonzero residues are opposite. Each incident forward has every fiber larger than $3s/4$. Consequently for an incident forward $X$ and opposite $D$, $X+D+2\bar F_i$ misses zero by the same lift as at five. If $|D|\ge m+1$, quotient by the period of this sum, writing $k,v,u,t'$ as before with $4u+3=kt'$. Then
$$
  4v+t'-1\ge |X'|+|D'|-1+2(|\bar F_i'|-1).
$$
Thus $t'\ge2$ and $|\bar F_i'|=v+1$, requiring $k>1$. Parity forces $t'=3$ and $k\equiv1\pmod4$. But the zero fiber of $\bar F_i$ has at least $u+2$ points, so more than half of the odd subgroup consists of nonzero members, forcing two distinct opposite residues. Hence both incident reverses are at most $-3$. With the low vertex first, the first two strict inequalities imply $y>3z$, $z>3x+(d_2/s)y$. Thus the second deficit is also below one, so its other incident reverse is likewise at most $-3$. All three inequalities then contradict each other by summation.

At $t=2$, rule 2 works unless some $d_i/s<2$. Fix that orbit. All deficits are at least one by (A3). The support $F=\bar F_i=G\setminus(-R)$ has size $m+1$ by (A4), with fewer than $s/4$ holes over its nonzero fibers. Thus $F\setminus\{0\}$ is free through four by lifting any two terms. Also $F$ is aperiodic since $R$ is. We give the prefix argument to specify the endpoint at this small cutoff.

For $m>0$, $|2F|=2m+1$ by unique representation at zero and $2F\cap(-2F)=\{0\}$. Suppose some nonempty proper expansion $U+F\ne G$ has boundary less than $m$. For its period of order $h$, Kneser gives $vh<m$ where $v$ is the number of nonzero occupied fibers of $F$. With $a$ nonzero elements in the identity fiber and $f=vh-(m-a)$ holes elsewhere, $0\le f<a$, $4a+1\le h$. The nonzero image is free through four by density. Thus the quotient has order $4v+b$, $b\ge1$, and $bh=2+4(a-f)\le h+1$. Hence $b=1$, $f=0$ and $v>0$. A prefix on a cyclic quotient of order $4u+1$ now follows by induction on order applied to the projected set with remainder one. For this induction the same argument works with $1$ replacing $2$ in the order and in $bh$. The remainder-one mask is aperiodic off zero since a period divides both its size and the group order.

If all such boundaries are at least $m$, choose a smallest set $U$ of size at least two with boundary $m$ and at least two points outside its expansion. The choice $F$ works, including at remainder one. If $|U|\ge3$ then deletion of any point preserves its expansion by minimality. Thus each point has a predecessor in $U$ by a nonzero $F$-step. For an arc $x\to y$ the intersection of $U$ and $x+F$ contains both. The union expands to at most $2(m+1)+m-2=3m$, by subtracting the lower bound on the intersection expansion. Submodularity forces the intersection to have boundary $m$, so $U\subseteq x+F$, impossible for a predecessor of $x$. Thus a translate $\{0,p\}$ has boundary $m$. Unless $p$ or $-p$ belongs to $F$, the nonzero part of $F$ has period $p$. At remainder two a nontrivial period must have order two, yielding a quotient of remainder one by full fibers, to which induction applies. Otherwise choose the sign with $p\in F$. The only element of $F$ outside $p+F$ is zero, so the $p$-cycles consist of a single initial run from zero and full or empty other cosets. A proper subgroup generated by $p$ has boundary at most $m-1$ and nonempty exterior (its order is at most half), impossible. This proves either the cyclic bottom $F=[0,m]$ or a tight cyclic quotient of order $4u+1$, $u>0$, with all nonzero prefix fibers of $F$ full, and no other nonzero fibers.

At the cyclic bottom $R=[1,3m+1]$. Its summands are intervals of size $m+1$. In fact $|X+Y|=2m+1$ by criticality, and this sum avoids the gap of length $m+1$ translated by $-Z$. The latter union has at least $2m+1$ points by successive unit expansions, and equality forces $Z$ an interval since at the first addition it gains just one point. Rotate the summands. For either incident pair, its sum misses zero and $-2F$ by density as above, hence lies in $[1,2m+1]$. The last residue has order two, impossible by two copies since the forward fibers are larger than half. Thus the opposite mask has at most $m$ projected labels (the translates of an interval of size $m+1$ fitting into an interval of length $2m$). This also holds directly when $m=0$, by order two. Both incident reverses cost at least two. Number the chosen vertex first, write the remaining forward $23$ as $b$, reverse as $B$, and use unit deficits $d'_j=d_j/s$. Strictness would give $y>z$, $bz>2x+d'_2 y$, $2x+By>d'_3z$. Thus $(b-d'_3)z+(B-d'_2)y>0$. For $B\le0$ this is at most $z-y$, and for $B>0$ both coefficients are nonpositive by nondeficiency. This is impossible.

At a tight quotient with kernel size $h$ in $G$, $m=uh+m'$ with $h=4m'+2$. The projected $R$ fills $[0,3u]$ since $R=G\setminus(-F)$, with all positive fibers full and the zero fiber incomplete. Kneser gives sizes $u+1$ for all three images and $2u+1$ for each two-summand sum. The gap argument above with gap size $u$ now gives intervals when $u\ge2$. At $u=1$ each two-point set has the same difference up to sign, since any two sum to three points. In their common step the zero residue must be an endpoint of the four-term sum progression. Otherwise two triples summing to zero differ by interchanging one step between two coordinates. Their two pairs of corresponding fiber sizes are at most $h$ apiece since the zero sum fiber is incomplete, while the two summands together have $2(m+1)>2h$ points. Thus the progression starts at zero after a possible reversal, and its missing residue is minus its step. The gap is $-1$, proving alignment. Consequently shift the forwards to $[0,u]$ and all stabilizers project trivially.

All internal masks lie over $F$ and hence are confined. A reverse opposite a forward of excess $a$ is confined as soon as either endpoint has deficit in units of $s$ below $3+a$. Indeed by (A4) this gives full nonzero projected support of $F$ there, with each nonzero $H$-fiber larger than $(2-a)s/4$, while any occupied forward fiber has size at least $(2+a)s/4$. Completing the pair with one or two such internal steps fills all positive outer residues through $2u$, thus confining the pair to $[0,2u]$ and the reverse to $[0,u]$. This covers both incident pairs of the low vertex. If the third pair escapes, both its deficits are at least $3+a$, so the normalized product is at most $4a/(3+a)^2\le1/2$ and rule 2 works. Otherwise descend to the kernel. This completes Theorem A.

### A.7. Equality and scope

The proof establishes passage for a symmetry class, using the full signed game. It introduces no restriction on the dual law. For a constructive implementation one can solve the three-orbit game directly by enumerating vertices of the dual polytope $p\ge0,\sum p_i=1,p^\top H_*\le0$ with $H_*$ the signed matrix above, then distribute masses uniformly inside orbits. Existence follows by separation from the open positive orthant. Exact positive equality on both sides means precisely that $H_*$ has strictly positive right and left null vectors. Indeed equality forces all rows and columns tight by pairing, and conversely these vectors normalize to tight laws. This condition on the averages is also equivalent to positive equality on the graph by averaging both laws under the action. In fact a positive right equality law alone forces this condition. Take any passing left law $u$. Pairing against the positive right law makes $M^\top u=\mathbf1$. Since $M\equiv I\pmod q$, its determinant is $1$ modulo $q$, and every Cramer numerator for this system is also $1$ modulo $q$ (replace one column of the identity by ones). Hence no coordinate of $u$ vanishes. The other pairing now forces $Mw=\mathbf1$. Thus the two laws are unique and invariant under the action. Equivalently the positive equality law is the lift of the normalized positive right null vector, provided both positive null vectors exist. The game on the orbits is the existing orbit certificate. Its separation from the sufficient test (1.11) is given in §1.8. For a strong prime check at every cutoff take the directed cycle of length $q+1$, with uniform equality. It is prime since any proper nonempty subset has a member whose predecessor is outside, and that predecessor has just one successor. The cycle of length $q+2$ is strong prime by the same argument and has value $(q+1)/(q+2)$ by the uniform primal and dual. These check strict versus tight passage for the same certificate.

For a mixed example at each $q\ge5$ put $t=s=\lfloor q/2\rfloor+1$, use three regular orbits of the cyclic group of order $n=ts$, and let $K$ be the multiples of $t$. Use $S_{12}=S_{23}=K$, $S_{21}=S_{31}=1+K$, any $\lfloor n/q\rfloor$ elements of $K$ on $13$, and no other labels. Each closed word has between one and $\lfloor q/2\rfloor$ returns to color 1, so has nonzero displacement modulo $t$. The pair $12$ is mutual and $31$ is singly heavy with positive pair total since $(q-t)s>q-1$. The sum of signed rows 1 and 3 is nonpositive in every column, giving the dual proportional to $(1,0,1)$. The verifier also checks the tight versus strict spoke examples P84 (4.12) at $m=0$, with laws proportional to $(2,1,1)$ and equality exactly at odd $q$. These examples exercise the orbit calculation independently of the finite implications in A.5.

## 3. Positive balls and the strict subset growth gate

Write \(O(v)\) for the outgoing neighbors, \(N(S)=\bigcup_{v\in S}O(v)\),
\(X_j(v)=\bigcup_{t=1}^j N^t(\{v\})\), \(X_0=\varnothing\).
Thus \(X_j=B_j^+\) is a **positive** ball. Put \(L_i=X_i\setminus X_{i-1}\).
Freeness at \(K\) excludes every positive closed walk of length at most \(K\) by taking a shortest closed subwalk.

**Theorem 3.1.** Suppose \(K\ge2\), \(1\le j\le K\) and the minimum outdegree is at least \(d\). At every root, for \(d\ge2\),
\[
\begin{array}{lll}
 |X_j|\ge dj &\text{if } K\ge2d-4,\quad j\le K-d+2,\\
 |X_j|\ge (j-1)d+2 &\text{if }j\ge\max(2,2d-4).
\end{array}                                                    \tag{G1}
\]
For \(d=5\), \(K\ge5\), we have the following explicit bounds, proving (31).
\[
 |X_j|\ge
 \begin{cases}
 5j&1\le j\le3,\\
 19&j=4,\\
 5j-3&5\le j\le K
 \end{cases}
 \quad\ge\lfloor 9j/2\rfloor .                                  \tag{G2}
\]
The coefficient \(c(d)=d\) in \(c(d)j-O_d(1)\) is optimal at every degree. No claim of an optimal bounded error is needed for these conclusions.

**Theorem 3.2.** A graph free at \(k\ge2\) with positive indegrees and strict subset growth (SSG) satisfies
\[
           \delta^+\ge \max\{4,\min(k+1,6),\lceil(k+4)/2\rceil\}.              \tag{G3}
\]
In particular the floor is already six at five and eight at eleven. This leaves the unbounded-degree regime of Gate 6.

The proof draws on the independent copies of [DATG 22, Theorem 2.1](../astra_datg22_multicover_trace_hypergraphs_and_minimal_rigidity_allq/report.md), the degree window of [DATG 100, §P.2](../astra_datg100_tight_twin_free_mincut_peeling_strike13_allq/report.md) and strict growth along images from [DATG 101, §5](../astra_datg101_unweighted_pbk_ssg_maxtaustar_strike14_allq/report.md). All needed arguments follow. We keep all the copies when counting the pairs missed by complementary balls. This avoids the indegree-six issue in a one-vertex contraction.

### 3.1. A half-radius lemma

For a free graph at cutoff \(Q\ge2\) write \(i=\lfloor Q/2\rfloor\), \(l=Q-i\). If all positive balls at radii \(i,l\) have sizes at least \(a,b\) respectively, an order \(n\) graph has at most
\[
 n(n-1-a-b)                                                       \tag{G4}
\]
ordered pairs of distinct vertices \((x,y)\) with \(y\notin X_i(x)\) and \(x\notin X_l(y)\). Indeed the two reach relations counted in these directions are disjoint. An independent fiber of size \(h\) under a walk projection to another \(Q\)-free graph accounts for at least \(h(h-1)\) such pairs.

We will use
\[
 Q\ge2d-4 \quad\Longrightarrow\quad |X_j(v)|\ge jd
       \quad (1\le j\le l),\qquad n\ge Qd+1 .                     \tag{G5}
\]
Here and in its proof a degree parameter is a lower bound. At \(d=1\) follow a walk. At \(Q=2\) the radii are both one and (G4) gives the result at every degree.

For a first deficient radius \(2\le j\le l\) at one root, let
\[
 e=jd-|X_j|\ge1,\quad b=|L_j|\le d-e,\quad c=|L_{j-1}|,
 \quad P=X_{j-1},\quad a=|P|=jd-e-b.
\]
Then \(c+b\le2d-e\). The induced graph on \(P\) has all its degrees out at least \(d-b\ge1\), with only the \(c\) last rows possibly below \(d\). In fact, exits go to \(L_j\) since an arc to the root would close too soon. To raise the degree floor to any \(D\le d\), choose for each deficient row one retained successor and add as many independent copies of that successor as the row lacks. Join fibers completely on the original arcs. Each copy and original meets the new degree floor, and projection preserves freeness. The resulting orders for \(D=d-1,d\) are at most
\[
              a+c(b-1)_+,\qquad a+cb.                            \tag{G6}
\]

First prove (G5) when \(Q\ge 2d-2\), by induction on \(d\). For \(b=0\) we have
\(a\le jd-1\le(2j-1)(d-1)\le Q(d-1)\) by \((j-1)(d-2)\ge0\).
For \(b\ge1\),
\[
 a+c(b-1)\le jd-2d+b(2d-1-b)\le jd+d^2-3d\le Q(d-1).
\]
The final comparison uses \(Q\ge2d-2\) for \(j\le d-1\). For \(j\ge d\), the difference with \((2j-1)(d-1)\) is \((j-d)(d-2)+1\). Either bound contradicts the order conclusion at degree \(d-1\) applied to (G6), and (G4) finishes the induction.

It remains to consider \(Q\in\{2d-4,2d-3\}\), \(Q\ge3\). Now \(l=Q-d+2\), and the first range applies at degree \(d-1\). Again \(b=0\) is impossible. Thus
\[
 Q(d-1)+1\le a+c(b-1)\le jd-2d+b(2d-e-b).
\]
For \(j<l\) the upper bound is at most \((l-1)d-2d+d(d-1)=Q(d-1)-(2d-Q)\).
For \(e\ge2\) it is at most \(ld-2d+(d-1)^2=Q(d-1)+1-(2d-Q)\).
Only a unit deficiency at \(l\) is possible. Consequently, for **every** such graph the two radii in (G4) have total lower bound \(Qd-1-\eta\), where \(\eta=[i=l]\). In particular the order is at least \(Qd-\eta\).

Apply the second construction of (G6) to a deficient ball. Its order \(m\) satisfies
\[
 Qd-\eta\le m\le ld-1-b+b(2d-1-b)\le ld-1+(d-1)^2=Qd.
\]
There are \(T=m-a\ge d(d-2)+1+b-\eta>0\) added copies, distributed over at most \(c\le2d-1\) targets. If \(\eta=0\), (G4) leaves no room for even one ordered pair within a fiber. Otherwise \(d\ge4\), \(T\ge d(d-2)>2d-1\). By Cauchy–Schwarz, if \(t_y\) copies were added over \(y\), the number of missed ordered pairs is at least
\(\sum_y t_y(t_y+1)\ge T^2/c+T>2T\ge Qd\ge m\).
This exceeds the allowance of at most \(m\) in (G4). This proves (G5).

### 3.2. From half radii to the whole ball

Suppose \(K\ge2d-4\). At a first deficient radius \(j\le K-d+2\) the construction (G6) is still valid, since only \(j\le K\) was used for the retained rows. It gives a graph free at \(K\) with floor \(d\) of order at most
\[
 jd-1-b+b(2d-1-b)\le jd-1+(d-1)^2=d(j+d-2)\le Kd,
\]
contradicting (G5). In particular degree two has exact growth through the whole cutoff.

For the second estimate of (G1), use \(X_j\) and \(d\) fresh independent copies of the root. Each copy sends to the original first layer. Retain all rows of \(X_{j-1}\), and replace the outgoing set of each point of \(L_j\) by the set of root copies. A cycle using a new return takes at least \(j+1\) steps by the distance labels. All other cycles are old. The new graph is free at **\(j\)** and has minimum outdegree at least \(d\). Distinct root copies cannot reach one another in at most \(j\) steps. With \(m=|X_j|+d\), (G5) and (G4) give the quantitative form
\[
 m(m-1-jd)\ \ge\ d(d-1)+|L_j|(|L_j|-1).                        \tag{G7}
\]
Indeed distinct last-layer points likewise need at least \(j+1\) steps to reach one another. Since \(d\ge2\), this proves \(m\ge jd+2\). More generally this argument applies whenever the two half-radius bounds in (G5) hold at \(j\).

For clarity, (G1) and monotonicity give an explicit all-parameter bound. Take the maximum of \(d,j\), the terms \(dj\) and \((j-1)d+2\) where applicable, and the same terms for every smaller degree. One can always include \(d\min(j,K-d+2)\) if \(K\ge2d-4\) and \(d\ge2\). In particular
\[
       |X_j|\ge dj-\max\{0,d-2,d(2d-6)\}                         \tag{G8}
\]
by using \(|X_j|\ge d\) below the range of (G7). A cycle of \(K+1\) independent layers of size \(d\) with full joins to the next has exactly \(dj\) positive endpoints at every radius \(j\le K\), so the leading coefficient cannot increase.

There is also a uniform conversion of **any** order bound \(n>(Q-C)d\) valid for \(Q\ge Q_0\). The reset graph gives \(|X_j|>(j-C-1)d\) for \(j\ge Q_0\). At smaller radii use \(|X_j|\ge d\). Thus the additive loss in (G8) can be replaced by \(d\max\{Q_0-2,C+1\}\), in particular by a constant times \(d\) using §1. This dependence on \(d\) is necessary up to factors over the whole parameter domain. At cutoff two take odd \(d\), three layers of sizes \(d,d,(d+1)/2\) joined cyclically in full, and put the regular cyclic tournament on the middle layer using steps \(1,\ldots,(d-1)/2\). The graph is oriented with degree floor \(d\), and a first-layer root has only \(2d-(d-1)/2\) positive two-step endpoints.

### 3.3. Keeping a terminal segment at short radii

The following short-radius bounds hold over whole degree ranges.
\[
\begin{aligned}
 |X_3|&\ge3d      &&(K\ge d\ge3),\\
 |X_4|&\ge4d-1    &&(K\ge d\ge5),\\
 |X_5|&\ge5d-2    &&(K\ge d+1,\ d\ge5).
\end{aligned}                                                     \tag{G9}
\]
Trim to \(d\) outgoing arcs per vertex, which can only decrease balls. When \(K\ge d\), the first layer is acyclic. A sink there sends to \(d\) distinct new vertices, proving \(|X_2|\ge2d\). If \(|X_3|\le3d-1\), write \(|X_2|=2d+t\). Inside \(X_2\) the minimum outdegree is at least \(1+t\), with all first rows retaining degree \(d\). For \(t\ge2\), (G5) at degree three requires \(|X_2|\ge3K+1\), impossible. For \(t=1\), some indegree is at least three by averaging. Its vertex, its predecessors and its positive ball of radius \(K-1\) in this induced graph are disjoint, requiring at least \(1+3+2(K-1)>2d+1\) points by degree-two growth.

For \(t=0\), the acyclic layers \(L_1,L_2\) have size \(d\) each. Every sink of \(L_1\) sends to all of \(L_2\), and every sink of \(L_2\) has an exit back to \(L_1\). For any back arc \(y\to a\), a shortest path in \(L_1\) from \(a\) to a sink must have length at least \(K-1\), by returning to \(y\). Hence \(K=d\), the path exhausts \(L_1\), and \(a\) is its unique source. Every back arc therefore ends at \(a\). The path has no shortcut, so \(a\) sends to at least \(d-1\) of the \(d\) points of \(L_2\). It can return through that layer by following a path to a sink. A shortest such return uses at most two vertices there, since at most one lies outside \(O(a)\). This is forbidden. Thus \(|X_3|\ge3d\).

At radius four suppose \(|X_4|\le4d-2\). Write \(|X_3|=3d+t\). The graph on \(X_3\) has minimum outdegree at least \(2+t\). If \(t\ge2\) the degree-four order bound in (G5) suffices. If \(t=1\) then some indegree is at least four, since \(X_2\) retains all its outgoing arcs. That vertex, its predecessors and its internal positive ball of radius \(K-1\) require at least \(1+4+3(K-1)>3d+1\) points by (G1) at degree three.

It remains that \(t=0\), so \(c=|L_3|\le d\), and this layer is acyclic. Retain in it a terminal segment of a topological ordering of length \(h=(c-d+3)_+\), together with all of \(X_2\). The rows of \(X_2\) lose at most \(d-3\) successors, and the retained last rows lose only to \(L_4\), hence keep at least two each. Complete to degree three by the copy construction with at most \(h\) copies. The order is at most
\[
 3d-c+2h\le\max(3d,2d+6)\le3d+1,
\]
where the maximum follows at the endpoints \(c=0,d\) by convexity. But degree three requires at least \(3K+1\), with equality allowing no copy pair by (G4)–(G5). Before copying there are at most \(3d\) points, a contradiction.

At radius five suppose \(|X_5|\le5d-3\). Write \(|X_4|=4d+t\), \(t\ge-1\). The graph on \(X_4\) has minimum outdegree at least \(3+t\). If \(t\ge2\), apply (G5) at degree five since \(K\ge6\). If \(t=1\), use \(4K+1>4d+1\) at degree four. Otherwise \(t\in\{-1,0\}\), and \(c=|L_4|\le d+t\). Repeat the terminal-segment argument with \(h=(c-d+4)_+\), keeping \(X_3\). These earlier vertices keep at least four successors, and retained last rows keep at least \(3+t\) each. Completing to degree four costs at most \((1-t)h\) copies. The order is at most
\[
 4d+t-c+(2-t)h\le\max\{4d+t,3d+(2-t)(4+t)\}
 \le 4d+4 < 4K+1 ,
\]
again using the endpoints in \(c\). This proves (G9).

In particular the needed pair of half-radius bounds holds also at \(Q=5,d=5\) by the first line of (G9) and the two-step proof. Formula (G7) now handles every \(j\ge5\) at degree five. Combined with (G9), this proves (G2).

### 3.4. Applying strict growth one layer earlier

Use exactly \(C_k(S)=\bigcup_{t=2}^k N^t(S)\). SSG asks for
\[
 (k-1)|S|+|C_k(S)|<k|N(S)|
\]
at every nonempty proper set. It rules out sinks. By positive indegrees \(N(V)=V\).
For an orbit \(S_i=N^i(S)\), write \(x_i=|S_{i+1}|-|S_i|\).
Since \(C_k(S_i)\) contains \(S_{i+k}\), each proper iterate satisfies
\[
          \sum_{h=1}^{k-1}x_{i+h}\le (k-1)x_i-1 .
\]
If \(x_i\le0\), a later increment is strictly smaller and negative, so cannot be at \(V\). Iterating contradicts boundedness. Thus each proper increment is at least one. If \(x_0=1\) then \(S_k=V\), since otherwise all \(k-1\) later increments in the display are positive. Summation gives \(n-|S|\le k-1\) in this case.

Take \(v\) of minimum outdegree \(d\). The singleton inequality gives \(|C_k(v)|\le k(d-1)\), so \(d\ge2\). Suppose \(k\ge2d-3\). By (G5) we have \(n\ge kd+1\). Put \(S=X_{k-1}(v)\). This is proper by freeness, and its image is **exactly** \(C_k(v)\). Consequently \(n-|S|\ge k+2\) and \(|C_k(v)|\ge |S|+2\). For \(k\ge3\) the second estimate of (G1) at \(j=k-1\) gives
\[
             k(d-1)\ge (k-2)d+4 ,
\]
contrary to \(k\ge2d-3\). At \(k=2\), use the same argument with \(n\ge2d+1\) by orientation regardless of \(d\), and \(|S|=d\). It gives \(2(d-1)\ge d+2\). This proves the terms \(4\) and \(\lceil(k+4)/2\rceil\) in (G3).

To see the term \(\min(k+1,6)\), the only extra exclusions concern \((d,k)=(4,4),(5,5),(5,6)\). In each case (G5) or its degree-five supplement gives \(n\ge kd+1\), hence \(|C_k(v)|\ge|X_{k-1}(v)|+2\) as above. The three lines of (G9) give respectively \(12,19,23\) for \(|X_{k-1}(v)|\), each larger than \(k(d-1)-2\). This proves (G3).

In particular (31) alone already excludes degree five for \(k\ge11\) by applying it at any successor of the minimum vertex, whose \((k-1)\)-ball lies in \(C_k(v)\). The additional gain uses strict growth at the whole positive ball.
## 4. The line and the two boundary strips

Write \(k=q-1\). All intervals below have ambient Lebesgue mass, without dividing by the size of the host set. We use kernels \(0\le W\le1\). Freeness through \(q\) means that for every \(2\le l\le q\) the product integral of \(W\) around an ordered \(l\)-cycle vanishes. We may take binary support for any upper bound on a degree floor. For a support, a ball consists of endpoints with positive path integral at one or more of the indicated lengths. Almost every row of a ball sends almost every exit into its next ball, by Tonelli. We use essential endpoints and ignore sets of measure zero throughout.

### 4.1. Exact reduction to an integer problem

In this section $L_q$ denotes a line extremum, independently of the path values in §1. Let \(L_q\) be the supremum of \(h/b\) over free kernels on bounded positive-measure subsets of the line, where \(h\) is the internal essential outdegree floor, \(b>0\), and every pair at distance greater than \(b\) is joined fully from left to right. Then
\[
 L_q=\sup_{H,\prec}\frac{\delta^+(H)}{1+R_k(H,\prec)},\qquad
 R_k=\max\bigl(\{0\}\cup\{i-j:\ i\leadsto j\text{ in }1,\ldots,k\text{ steps}\}\bigr). \tag{4.1}
\]
Here \(H\) ranges over **all** finite \(q\)-free graphs. The labels \(1,\ldots,n\) increase from left to right in the chosen order. The right side also equals the supremum over the rational independent-cell test in [DATG 98, Final](../astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/report.md). Thus a strict violation in either measured model has a finite equal-cell witness. The remaining sharp integer problem is whether
\[
                    R_k\ge k\delta^+-1. \tag{4.2}
\]
One can equivalently ask for \(R_k\ge k\delta^+\) **after taking the limit of large degrees in the ratio**, with the additive one retained in the finite test.

**Proof.** Add every forward edge of index difference greater than \(R_k\). A new cycle of length at most \(q\) splits at its new edges into old segments each of length at most \(k\), allowing empty segments. Each new advance strictly exceeds the maximal retreat of one segment. Give each vertex a consecutive unit interval and set \(b=R_k+1\). A pair of cells admitting any distance greater than \(b\) has index difference greater than \(R_k\). Every short cycle in the step kernel would project to a forbidden closed walk. This proves one bound, and the rational models are themselves measured models.

Conversely let the total measure be \(m\), sample \(n\) independent points with normalized law and order them on the line. Almost surely their support graph is free, by the tests on finitely many tuples of distinct indices. Every retreat through \(k\) steps is at most \(b\) in distance, as otherwise one forced edge closes it. Given a sampled point, its outdegree and the number of other samples in the interval of length \(b\) immediately to its left are each sums of independent indicators, of conditional means at least \((n-1)h/m\) and at most \((n-1)b/m\), respectively. The fourth moment of a sum of \(N\) independent centered indicators is at most \(N+6\binom N2\) by expansion. For any \(\epsilon>0\), the fourth-moment inequality and a union bound over \(2n\) events give simultaneous errors below \(n\epsilon\) with positive probability for all sufficiently large \(n\). The second count bounds \(R_k\) after maximizing over the samples. Passing to the limit gives (4.1). This argument also proves directly that the large-degree ratios have the same supremal limit for positive \(h\). \(\square\)

**An integral game for the exact obstruction.** There is a finite minimax formulation with no continuous search over spacings. Fix an ordered \(H\) as in (4.1). Form the family \(\mathcal I\) of all singleton intervals and all inclusive intervals \([i,j]\), \(i<j\), where \(j\) reaches \(i\) through \(k\) steps. A packing \(W\) selects at most one index in each member of \(\mathcal I\). Write \(O(x)\) for the out-neighbors of \(x\). Then
\[
 L_q=\sup_{H,\prec}\ \min_{p\in\Delta(V)}\ \max_{W\text{ packing}}
                  \sum_x p_x\,|O(x)\cap W| .                        \tag{4.2a}
\]
In particular the missing assertion is the existence for every ordered input of a single row law giving at most \(1/k\) against **all** these packings. A sufficient class admits \(k\) rows with disjoint outgoing sets whose union lies in one member of \(\mathcal I\), by uniform play on these rows.

To prove the formula, allow variable lengths \(w_i\ge0\) with \(\sum_{i\in I}w_i\le1\) for every \(I\in\mathcal I\). These vectors are exactly convex combinations of packing indicators. Lay the lengths consecutively in half-open intervals and mark the cells hit by a unit grid with uniform random offset in \([0,1)\). Each cell is hit with probability \(w_i\), and no member interval receives two marks. The opposite containment is immediate.

Positive rational lengths give an actual line model of width 1 after adding every forward join whose inclusive span exceeds 1. Indeed, on a putative short cycle the distance from the left end of each new tail cell to the right end of its head cell exceeds 1. The next old segment from this right end to the following new left end retreats by at most 1, by the family constraints, including a singleton for an empty segment. Summing gives a contradiction. Arbitrary feasible lengths can be approximated by positive rational feasible lengths by first mixing in a strictly feasible constant vector. Thus the supremum of \(\min_x\sum_{y\in O(x)}w_y\) is at most \(L_q\), and the choice \(w_i=1/(1+R_k)\) gives the reverse inequality after taking the outer supremum. Finally the convex hull of the payoff columns \((|O(x)\cap W|)_x\) has maximum minimum coordinate \(v\). It is disjoint from \((v+\epsilon)\mathbf1+\mathbb R_+^n\) for each \(\epsilon>0\). The shortest segment between the sets separates them by differentiation along each set. Its normal toward the orthant is nonnegative by unboundedness, so after normalization and a subsequential limit we obtain a row law attaining upper bound \(v\). Pairing proves the reverse inequality.

**The conjectured constant is attained on the line.** On \([0,b+c]\) with \(c=b/k\) use backward steps of magnitude less than \(c\) and forward steps longer than \(b\). Every row has mass \(\min(x,c)+(c-x)_+=c\), and a forward step cannot be canceled by \(k\) backward steps. For integer controls take \(qd+1\) unit cells with cyclic steps \(-1,\ldots,-d\) and \(b=kd+1\). Every longer pair is correctly joined and no positive sum of at most \(q\) step magnitudes reaches the order. Thus the finite ratios tend to \(1/k\). For the rightmost root all positive endpoints through \(k\) lie among the previous \(R_k\) labels, so the full-slope cases of §3 also directly imply (4.2) at the corresponding finite degrees. At \(q=2\) the endpoint row bound already proves \(L_2=1\).

### 4.2. A sharp ordered class

Number successive layers **from the right** by \(0,\ldots,qd\), of masses \(m_i>0\), where \(d\ge1\). They can be disjoint measurable sets in this order, with gaps. Suppose each layer \(i\le kd\) sends externally only to the next \(d\) layers and has internal floor at most \(\rho m_i\), where \(0\le\rho\le1\). Suppose for each \(0\le i\le d\) almost every pair from layer \(i\) to layer \(i+kd\) is linked by a positive path integral through \(k\) steps. Complete joins of step \(d\) suffice, with arbitrary omissions in the shorter joins. Then
\[
             h\le \frac{d+\rho}{kd+1}\, b .                         \tag{4.3}
\]
In particular the proposed bound holds for \(\rho\le1/k\). Independent layers and layers with the internal circle of relative width \(1/q\) give sharpness at \(\rho=0,1/q\) respectively, using the equal layers and cyclic joins above. A crossing cycle compresses to a cyclic walk on the layers. The internal circle is free since \(q\) positive steps each below \(1/q\) cannot make a turn.

Indeed \(W_i=\sum_{r=0}^{kd}m_{i+r}\le b\) for \(0\le i\le d\) by the forced return, taking endpoints at opposite extremes. Write \(M=\sum_{i=1}^d m_i\). The layer bound gives \(h\le\rho m_0+M\). For \(1\le i\le d\) sum the same bound on layers \(i,i+d,\ldots,i+(k-1)d\) to get
\[
 kh\le W_i-m_i+\rho\sum_{j=0}^{k-1}m_{i+jd}.
\]
Summing over \(i\) uses every index from 1 through \(kd\) once in the last term. Thus \(dkh\le db-M+\rho(W_0-m_0)\le(d+\rho)b-h\), as asserted.

### 4.3. Two unconditional improvements for general lines

Let \(\alpha_s\) be the supremal floor of a free-through-\(s\) atomless probability kernel, taking \(\alpha_1=1\), and set \(\alpha=\alpha_q\). By the circle and orientation, \(1/q\le\alpha\le1/2\). The same sampling proof as above and replacement by independent cells identify \(\alpha_s\) with the supremum of \(\delta^+/n\) on finite free graphs. Define
\[
 V_k=\sum_{i=0}^{k-1}(1-\alpha)^i,\qquad
 D_k=\begin{cases}
 0& k<3,\\
 (1-\alpha)^{k-2}\alpha^3/16& k\ge3 .
 \end{cases}
\]
Then
\[
 \boxed{\displaystyle \frac1k\le L_q\le
 U_q:=\min\left\{\frac1{V_k+D_k},\ \alpha_{q-2}\right\}}             \tag{4.4}
\]
for \(q\ge3\), with \(U_2=1\). The first estimate strictly improves the coefficient \(\beta_q=1/V_k\) from DATG 98 whenever \(k\ge3\). The second gives \(L_q=(1+O(1/q))/q\) using any \(n>(s-C)\delta^+\) bound at large \(s\), including §1, since then \(\alpha_{q-2}\le1/(q-2-C)\) when the denominator is positive. This asymptotic statement is unconditional even using just \(C=6\) for \(q-2\ge10^7\) from DATG 99.

**Reset proof.** In a finite graph in (4.1) with positive degree, take the rightmost root and its open ball through \(k\) steps, of order at most \(R_k\). Keep all outgoing arcs of its layers of depth less than \(k\). None can lead back to the root. Give each vertex of the last layer precisely the root's first layer as successors. The degree floor persists. A cycle with a reset takes at least \(k\) steps since between consecutive resets the distance label has to rise from 1 to \(k\). The new graph is free through \(q-2\). Thus \(\delta^+\le\alpha_{q-2}R_k\), sufficient by (4.1).

**Deletion proof.** Normalize units so the floor is 1, the zero case being trivial. From a typical point within \(\epsilon\) of the right essential endpoint, restrict the first step to a measurable subset \(S\) of its successors of mass exactly 1. Thereafter use the full support. The unions of endpoints reached in one through \(i\) steps have masses \(v_i\), with \(v_1=1\), and \(v_k\le b+\epsilon\) in these units. Indeed a path retreating more than \(b\) would close by a compulsory arc, a null event by the cycle integrals. The internal floor bound \(\alpha v_i\) implies
\[
                 v_{i+1}\ge1+(1-\alpha)v_i .                      \tag{4.5}
\]
Here each normalized induced subspace is atomless, and all exits from each union lie in the next shell almost everywhere. We improve the third step when \(k\ge3\).

Write \(T=B_2\setminus S\), \(t=|T|=1-\alpha+u\) with \(u\ge0\), and \(r=v_3-v_2\). If \(u\ge\alpha^3/16\), (4.5) already gives \(v_3\ge V_3+(1-\alpha)\alpha^3/16\). Otherwise put \(\lambda=\alpha^2/16\). The subset \(A\subset S\) receiving mass at least \(\lambda\) from \(T\) has mass less than \(\lambda\). Indeed, if it contained a set \(A'\) of that mass, delete \(A'\) from \(S\). Almost every remaining vertex sending positive mass to \(A'\) must miss at least \(\lambda\) in \(T\), by the triangle integral applied to almost any such edge. This pays for the whole deletion. Every remaining row thus retains mass at least \(1-t\) internally, forcing \(1-t\le\alpha(1-\lambda)\), contrary to \(u<\alpha\lambda\).

Now \(T\) sends total mass at most \(\lambda\) to \(S\setminus A\). Delete from \(T\) the rows sending more than \(\sqrt\lambda\) there, at cost at most \(\sqrt\lambda\) in mass. The remainder is nonempty since \(t\ge1/2\). Its internal floor is at least \(1-r-\lambda-2\sqrt\lambda\), hence
\[
 r\ge 1-\alpha(1+t)+\alpha-\lambda-2\sqrt\lambda
    \ge 1-\alpha(1+t)+\alpha/4.
\]
This is more than the required improvement at step three. Apply (4.5) for the remaining steps and let \(\epsilon\) decrease to zero. Restoring units gives (4.4). \(\square\)

### 4.4. Quantitative strip bound and a coupled closure criterion

On the unit circle put \(a=1/q\), \(0<b<a/q\). Edit the old support \(0<y-x<a\) modulo one only within signed displacements \([-b,b]\) and \([a-b,a+b]\). Denote the edited rows there by \(Z(x,u)\) and \(J(x,u)\), using displacement \(u\) and \(a+u\) respectively, and set
\[
 z(x)=\int_{-b}^b Z(x,u)\,du-b,\qquad
 j(x)=\int_{-b}^b J(x,u)\,du-b,\qquad
 \delta=\operatorname{ess\,inf}(z+j).
\]
The row floor is \(a+\delta\). Over free pairs the supremum of \(\delta\) is \(\mathcal E_q(b)\) from [DATG 98 (17)](../astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/report.md). Indeed a closed walk of length at most \(q\) has total displacement zero or one. In the former case every step is at most \((q-1)b<a-b\). In the latter case there must be \(q\) steps and each is at least \(a-(q-1)b>b\). These observations separate the two cycle tests and allow replacing either variable strip by its old rule.

**Theorem.** Throughout \(0<b<a/q\),
\[
           0\le\mathcal E_q(b)\le \frac{q-2}{q}\,L_q b
                   \le\frac{q-2}{q}\,U_q b .                       \tag{4.6}
\]
There is also a test involving the two actual profiles. Retain the actual jump strip, restore the old diagonal strip, and in this auxiliary kernel let \(H_i(x)\) be the lifted right essential endpoint of the positive ball through \(i\) steps, in the lift starting at \(x\). Put
\[
 Z_i^*(x)=\lim_{\epsilon\downarrow0}
    \operatorname{ess\,sup}_{H_i(x)-\epsilon<u<H_i(x)} z(u),
 \qquad
 g(x)=H_1(x)-x-a-j(x)\quad(q>2),
\]
periodically extending the rows and setting \(g=0\) for \(q=2\). Write bars for integrals over one period and \(v=z+j-\delta\ge0\). Then
\[
 \boxed{\displaystyle
 q\delta+2\bar v+\bar g \le 2\bar z+
             \sum_{i=1}^{q-2}\overline{Z_i^*}.}                    \tag{4.7}
\]
In particular restricting to pairs for which the right side is at most \(\bar g\) gives supremum zero, since the old circle belongs. This compares the actual positions of the jump endpoints to the losses and gains near zero. If equality of the floor with \(a\) occurs under this restriction, all original row masses are \(a\) almost everywhere and the endpoint test binds.

**Proof of (4.6).** Lift full-kernel balls into \([-ib,i(a+b)]\) relative to a typical root. For \(1\le i\le q-2\) the **actual** lower endpoint is at least \(-b\). Any endpoint in \([-ib,-b)\) has a compulsory return to the root, since \(ib<a-b\), so this portion of the ball is null by the cycle tests. Consequently the span plus the largest absolute step is bounded by
\[
          (i+1)(a+b)+b\le(q-1)a+qb<1.
\]
The original lift is injective on the ball, and every internal arc has literal displacement equal to its lifted difference. This is why the estimate works up to the full separation threshold. On such a lifted ball keep the short edges, and complete **all** pairs farther than \(b\) forward. No old arc is lost. A new directed cycle through \(q\) steps would need every positive step to be at most \((q-1)b\), but all steps in \((b,(q-1)b]\) were already compulsory in the old band. This reasoning applies to product integrals by restriction and Tonelli. The internal floor of the original ball is therefore at most \(L_q b\). This completion is needed because a lifted ball can be wider than the old band. Every next shell has mass at least \(a+\delta-L_q b\). The first row and the incoming row of the root have combined average at least \(2(a+\delta)\), and by the cycle tests the incoming support is disjoint from the ball through \(q-1\) steps. Adding these bounds and using the old circle for the lower bound proves (4.6).

**Proof of (4.7).** The auxiliary kernel is free by the separated tests. It has only positive steps bounded by \(D=a+b\), with \((q-1)D<1\). Every row has positive mass by the undisturbed interval. All endpoints and one-sided essential suprema are measurable by section integrals on rational intervals. For \(q>2\) the interval \((x,H_1(x))\) misses the incoming support since \(2D<1\). Its length exceeds the auxiliary row mass \(a+j(x)\) by \(g(x)\ge0\). For \(q=2\) just count the row support, disjoint from the incoming support by orientation.

For \(1\le i\le q-2\), among the endpoints reached in at most \(i\) steps choose typical points \(u\) approaching \(H_i(x)\) from below. Almost all their exits lie in the next ball. The auxiliary row has mass
\(a+j(u)\ge a+\delta-z(u)\). At most \(H_i(x)-u\) of it is at or before the old endpoint. Hence beyond that endpoint the next ball has mass at least \(a+\delta-Z_i^*(x)\). These contributions for successive \(i\) are disjoint, lie before \(x+1\), and all avoid the incoming support by freeness. Integrate and count the incoming auxiliary mass, of mean \(a+\bar j\), to obtain
\[
 1\ge 2(a+\bar j)+\bar g+(q-2)(a+\delta)
                  -\sum_i \overline{Z_i^*}.
\]
Substitute \(\bar j=\delta+\bar v-\bar z\). \(\square\)

**Sharp coupled examples.** Choose \(m=qd+1\) with \(1/m<b\). Split the circle into \(m\) equal consecutive slots, use complete forward joins of steps \(1,\ldots,d\), and place in every slot any free child of constant relative row mass \(0<c\le a\). The relative circular kernel of width \(c\) is one choice, with positive-density cycles of some lengths beyond \(q\). A crossing cycle would project to a forbidden walk. If \(u\in[0,1)\) is the relative slot coordinate, the old rule changes only in the two strips, and
\[
  z=(c-1+u)/m,\quad j=(1-u-a)/m,\quad \delta=(c-a)/m .
\]
Indeed the old within-slot mass is \((1-u)/m\), while the new external mass is \(d/m\). Both profiles have strictly positive gains on sets of positive measure, and \(\bar j>0\) for \(q>2\). In the auxiliary graph a row covers the whole interval up to the end of the slot \(d\) steps ahead. Thus \(g=0\), \(H_i\) is the end of the slot \(id\) steps ahead, and \(Z_i^*=c/m\). The right side of (4.7) equals \((qc-1)/m=q\delta\). This equality can coexist with cyclic internal structure in every slot. The argument also covers nonconstant children of row function \(c(u)\) whenever \(2\int c+(q-2)\operatorname{ess\,limsup}_{u\uparrow1}c(u)\le1\), by the same calculation. No restriction on the number of pieces of their support is needed.

**Scope.** The sharp general line question is (4.2), even with equal independent cells. Neither (4.4) nor (4.7) settles it. An arbitrary pair of strips need not satisfy the sufficient endpoint sign by any argument given here. The unrestricted vanishing question still includes all of CH, since any free child of floor greater than \(a\) in the same slot construction gives \(\delta>0\).

**Exact checks for §4.** For all ordered sinkless oriented graphs on two through five labels and \(2\le q<n\) passing the girth test, the replay checks 17,096 forward completions and 804 last-layer resets at \(q\ge3\). Up to four labels it additionally reconstructs 130 packing games. It enumerates all packings, tests grid rounding and weighted completion, and solves square support systems by exact elimination until both a maximizing and a minimizing law are independently checked on every opposing pure move (it suffices to check maximal packings by monotonicity). For \(2\le q\le20\) it audits 570 layer models, 340 scalar deletion bounds and 57 coupled profiles, including piecewise-constant relative child widths. It also tests the lift bounds at every needed radius through cutoff 256, including the limiting width. These are finite consistency checks. The sampling and essential-limit arguments are analytical.

## 5. Closure scorecard and verification

| Question | Established here | Remaining issue |
|---|---|---|
| Uniform cuts and order | The 17 rows in §1.1, including $C=5.90$ at 720, $1.99$ at 2,200 and $1.06$ at $10^7$. The two rescaled bare limits are exactly $-1$ and $0$. For order, $C=1-10^{-10}$ at $10^{60}$ by (1.B). | The table is sufficient. Neither the best finite cutoffs nor an order loss tending to zero has been proved. The ordinary order improvement below one uses a common column. |
| (B21) and shifted strictness | Exact equivalence of the worst local optimization to the bare infimum, the square rational reduction in §1.7, and nonnegative aggregate error for the stated terminal-component classes. A single error can be negative. Ordinary shifted weighted passage on graphs free through $q+1$ is strict for sinkless graphs at $q\ge10^{60}$. | No negative aggregate example or proof of its general sign. The estimates do not decide whether $B_{q+1}(q)>1$ for every sufficiently large $q$. Even graphwise strictness would need a uniform gap to imply that claim. |
| Gate 2 | Explicit primal and equality criteria, strong prime separating examples and the period-one family. On the same graphs with a source, (1.13) separates the actual twin-completed linear and DNN optima across one for all $q\ge7$. | No unrestricted DNN level-one theorem. The strong prime comparisons in §1.8 separate sufficient procedures. The actual threshold separation uses the additional directed path. |
| Finite Abelian symmetry | **Closed** for at most three orbits for all $q\ge2$, including the mixed-sign and both remaining small cutoff cases. Theorem A allows arbitrary stabilizers. Positive equality is characterized in A.7. | The proof uses the three-color intersection of pair and triangle words. It supplies no general four-orbit theorem for composite group orders. |
| Positive balls and SSG | **(31) proved**. The optimal fixed-degree leading coefficient is $d$. Under the stated positive-indegree assumption the strict subset growth floor is $\max\{4,\min(k+1,6),\lceil(k+4)/2\rceil\}$ as a lower bound. | The exact finite error in the ball bound and the possible existence of high-degree SSG graphs are open here. |
| Bounded-range line | The measured, rational-cell, ordered integer and packing formulations agree. Sharp ordered-layer cases, plus $1/(q-1)\le L_q\le U_q$ and $L_q=1/q+O(q^{-2})$. | Neither a disproof nor a proof of $R_{q-1}\ge(q-1)\delta^+-1$ on all ordered inputs. |
| Coupled strips | (4.6) sharpens the former coefficient for $q\ge4$ and works on $0<b<1/q^2$. Criterion (4.7) closes a coupled class with gains in both profiles, including equality examples. | No argument forces the endpoint sign for unrestricted strip pairs. Unrestricted CH remains open here. |

At girth $g\ge10^{60}+1$, (1.B) with $q=g-1$ gives $g\le\lceil n/\delta^+\rceil+1$ when $\delta^+>0$. The one remaining integer step is material. None of the unresolved auxiliary tests is declared false.

### Exact replay

Run from the project root.

```bash
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/verify_astra_datg105.py
```

The standalone [verifier](verify_astra_datg105.py) uses only the standard library. It checks the rational envelopes that make the table uniform in $q$ and exhausts the stated finite branches of A.5. The graph, sumset and numerical checks outside those finite reductions are tests of the arguments. The proofs of the unbounded statements, including the measure arguments, are in the text. There is no claim of a Lean replay.

| Check | Exact run counts |
|---|---|
| Cut and continuation | 756 convolution identities, 17 cutoff rows, one asymptotic formula, 1,584 split prefixes and the inequalities at the common-column cutoff |
| Local paths | 198 star graphs on 25,938 vertices in total, 4,365 affine identities, 181 wide cycle prefixes with negative final error and positive aggregate |
| Twins and PSD | 94 prime layer models, 188 direct layer constructions with 139,402 product entries, 92 branched constructions with 336,536 entries, 198 pure path optima and 188 strict PSD gains |
| Abelian reductions | 1,690 arithmetic leaves, 5 tuples handled structurally, 3 exceptions to the initial scalar screen, 218,776 critical-pair sums, 50 alignment triples, 21,840 bottom checks and 44 orbit games |
| Positive balls | 1,521,003 cuts, 33,864 acyclic graphs, 99,162 terminal segments, 250,503 degree exclusions, 303 graph models, 168,768 root-radius checks and 1,180 resets |
| Line and strips | 17,096 ordered completions, 804 resets, 130 packing saddles, 570 layer models, 340 deletion estimates, 57 coupled profiles and 32,385 lift inequalities |

The timed run exited **0** with no warnings, 6.48 seconds elapsed and 24,640 KiB maximum resident set. No bytecode cache appeared in the deliverable directory. The source audit rejected floating-point and complex literals and constructors. A separate instrumented run also checked the operands and result of all 89,484 executed true divisions. Each used a rational operand and returned a fraction.

## Appendix. Prior structural arguments used for Theorem A

The following proof extracts from the workspace's [DATG 79](../astra_datg79_nonbipartite_twocolor_mixed_walks_and_three_orbit_ch_allq/report.md) and [DATG 84](../astra_datg84_prime_order_k_orbit_and_abelian_three_orbit_strike8_allq/report.md) retain their local symbols, equation numbers and section references. They are included to make the dependencies of the new three-orbit proof readable here. They do not constitute additional new cases or additional computation. The standard additive input is Kneser's theorem as stated in A.1. In the notation below $H$ as a matrix denotes the signed game divided by group order, $D_i=d_i/n$, $a_i=|A_i|$. For $q=2$ passage follows immediately by $w^\top(I+2A)w\le(\sum w_i)^2$.

<details>
<summary>DATG 79 · Pair, period and prefix estimates</summary>

The initial displays use multiplicative notation for sums. Formula (2.2) is the representation inequality of A.1 at the identity when the only representations are stabilizer pauses. For two colors, failure with both cross entries positive requires their product to exceed the product of the two deficits by multiplying the strict row inequalities. A nonpositive outgoing entry immediately supplies a passing row. This is the two-color test referred to as (1.3) or P71 Theorem 4.1 in these extracts.

At one color write \(L=L_i,\ell=\ell_i,a=a_i,F=L\cup A_i\). Let \(T_k\) be the union of products of **all** positive closed color words based here of length at most \(k\).

**Theorem 2.1.** With \(\delta_i=nD_i\) one has
\[
 |T_k|\ge ka,\qquad
 \delta_i\ge
 \max_{\sum_{k=2}^q k b_k\le q}\sum_{k=2}^q b_k(|T_k|-ka),
 \qquad b_k\in\mathbb Z_{\ge0}.                                  \tag{2.3}
\]
For a nonempty one-sided periodic \(P\subseteq T_k\) of period order \(s\), put \(N=n/s=qm+t,\ 0\le t<q,\ |P|=ps\). For \(k<q\),
\[
 |T_k|-ka\ge s
 \left(p-k\left\lfloor\frac{N-1-p}{q-k}\right\rfloor\right).
 \tag{2.4}
\]
Here right periodicity by a subgroup \(K\) means \(PK=P\), and left periodicity means \(KP=P\). The inner floor is at most \(m\) when \(p\ge km+1\) and \(t\le q-k+1\).

**Proof.** Multiply padded sets \(L\cup T_k\), filling unused cost with \(F\). At each multiplication (2.2) applies by exclusion of positive returns. Using only \(F\) gives \(|F^k|\ge\ell+ka\), proving (2.3) and single-orbit passage.

Reverse and invert if necessary so \(P\) is right periodic. For \(J_0\supseteq P\) with \(FJ_0\cap L=\varnothing\) put \(b=|FJ_0|-|J_0|\). No stabilizer invariance of this set is needed. We claim
\[
 |F^j\setminus(L\cup FJ_0)|\ge j(a-b)\quad(1\le j\le k),
 \qquad |T_k|-ka\ge ps-kb.                                      \tag{2.5}
\]
Apply (2.2) to \(F,F^{j-1}\cup J_0\) with \(F^0=L\). Its hypotheses follow from \(FJ_0\cap L=\varnothing\) and internal freeness. Subtract \(\ell+|FJ_0|\), using \(J_0\subseteq FJ_0\), to gain at least \(a-b\) over the preceding left side. Add the disjoint \(P\) at the end. In the nested list \(P,FP,\ldots,F^{q-k}P\) every set is right periodic and misses the identity, hence misses the period subgroup. Some increment is at most \(s\lfloor(N-1-p)/(q-k)\rfloor\) by divisibility. Take the preceding set for \(J_0\). This proves (2.4). \(\square\)

In the Abelian setting the extraction (2.6) at $R=n/q$ is just $P=XY$ with its full period of order $s$. For $x=|X|,y=|Y|$ both greater than $R$, each image has at least $\lfloor R/s\rfloor+1$ elements. Kneser gives $|P|=ps$, $(p+1)s\ge x+y$ and $p\ge2\lfloor R/s\rfloor+1$.

**Lemma 2.2.** Suppose \(XY\subseteq T_2\) with \(x,y>n/q\). It suffices that these be cost-two letters at a single root, with all padded concatenations free through budget \(q\). Then
\[
                  \delta_i\ge q(x+y)/2-n.                        \tag{2.7}
\]
If equality holds with \(x=y\), then \(q=2r_0+1,\ N=qj+r_0+1,\ x=y=(j+1)s,\ \delta_i=r_0s\), and \(\ell\mid s,\ s/\ell\equiv1\bmod q\).

**Proof.** Since the product misses 1, \(x+y\le n\), so \(q>2\). Apply (2.6) at \(R=n/q\), orienting as in (2.4). Write \(q=2r_0+\epsilon,\ N=qj+t\). We have \(p\ge2j+1,\ \delta_i\ge r_0s(p-2j)\). The set \(J_0=\bigcup_{b=1}^{r_0}P^b\) has size at least \(r_0ps\) by (2.2) with trivial subgroup on \(\{1\}\cup P\). It misses the period subgroup, hence \(r_0p\le N-1\). For even \(q\) this forces \(p=2j+1,\ t\ge r_0+1\), and the right side of (2.7) is at most \((q-t)s<r_0s\). For odd \(q\), \(FJ_0\) still misses the period subgroup. With \(w=qp-2N\), (2.5) gives
\[
 \delta_i\ge r_0s\max(1,w+2)\ge s(w+q)/2\ge q(x+y)/2-n.          \tag{2.8}
\]
The middle comparison follows on the two sides of \(w=-1\) and requires \(w=-1\) for equality. This gives the claimed sizes by division and (2.6). Also \(|FJ_0|-|J_0|\le s(N-1-r_0p)\) must bind, so \(FJ_0\) is the complement of the period subgroup. Left \(L\)-invariance gives containment of \(L\) in that subgroup. Now \(\ell+qa=(qj+1)s\) and \(\ell\mid a\) give the congruence. \(\square\)

For a mutual heavy orbit pair take \(X=S_{ij},Y=S_{ji}\) and use both orders. Thus \(D_i,D_j\ge(H_{ij}+H_{ji})/2\). This proves pair passage by (1.3) and arithmetic-geometric means.

### 4.1. Period arithmetic and connected sums

For the full period \(K=\{g:Z+g=Z\}\) of a nonempty sum \(Z=\sum_e X_e\), write \(s=|K|\). Kneser's inequality gives
\[
 |Z|/s\ge1+\sum_e(|X_e+K|/s-1).
 \tag{4.1}
\]
Indeed modulo \(K\) the sum and every partial sum are aperiodic, so iterate the two-set theorem. For a heavy cycle of length \(k\), put \(n/s=qm+t\). Every projected mask contains at least \(m+1\) points. Thus \(p=|Z|/s\ge km+1\), and each mask size is at most \(s(p-(k-1)m)\). These sharpen (2.4) without identifying any particular period in advance. For a mutual pair, in fact
\[
            \max(H_{ij},H_{ji})\le\min(D_i,D_j).                 \tag{4.2}
\]
For even \(q\) this follows from \(p=2m+1,\ t\ge q/2+1\) in Lemma 2.2. For odd \(q=2r_0+1\), put \(v=p-2m-1\ge0\). The required bound in units \(s/n\) is \(q(v+1)-t\). For \(v=0\) use (2.8) with the full period and the bound on either mask. For \(v\ge1\) the difference between \(r_0(q(v+1)-2t+2)\) and the required bound is minimized at \(v=1,t=q-1\), where it is \(q-3\). This proves (4.2).

One can use every connected multiset of the three loops, three mutual pairs and two triangle orientations, with total cost at most \(q\). The sum of all their edge masks misses zero, hence has size at most \(n-s\) for its own period. This gives (4.1) with a simultaneous upper bound. Conversely these avoidances are sufficient. Any closed color walk decomposes by cutting at repeated colors into a connected multiset of simple cycles. Conversely splice cycles at common colors along a spanning tree of their intersection graph. Addition makes the displacement independent of the splicing, and any hit on the root stabilizer can be made zero by mask invariance. In particular all nonloop cycles on three colors intersect each other. One may freely mix pair and triangle types within the budget, attaching internal factors only at visited colors.

### 4.2. A second period and the full residue bound

Write the finite Abelian group additively, with \(n=|\mathcal G|\), \(A_i=S_{ii}\) and \(\ell_i=|L_i|\), so \(nD_i=n-\ell_i-q|A_i|\). For a set \(Z\) let \(jZ\) be its \(j\)-fold sum, \(0Z=\{0\}\).

**Theorem 4.2 (residue bound).** For a mutual heavy pair let
\[
 P=S_{ij}+S_{ji},\qquad H_0=\operatorname{Stab}(P),\quad
 s=|H_0|,\quad n/s=qm+t,\quad 0\le t<q .
\]
Then
\[
                 n\min(D_i,D_j)\ \ge\ (t-1)s .                \tag{4.20}
\]
In particular when \(|P|=(2m+1)s\) and \(3t\ge2q+1\), **each** incident excess is at most half of **each** deficit. Indeed, in \(\mathcal G/H_0\) the two projected masks each meet at least \(m+1\) points and by Kneser's inequality for an aperiodic sum they meet exactly \(m+1\). Thus either excess times \(n\) is at most \((q-t)s\).

We prove the part of the [Pillar 39 inverse theorem](../astra_datg39_directed_nonabelian_harmonic_analysis_uncertainty_allq/report.md) needed below.

**Small-defect lemma.** For \(q\ge5\) let a finite Abelian group have order \(qb+c\), \(1\le c\le(q-1)/2\), with a mask \(B\) of size \(b\) having no zero sum in one through \(q\) terms. It has a tower of the following form. At a tight outer layer, a cyclic quotient of order \(qu+1\) has all fibers over \(1,\ldots,u\) filled and no other nonzero fiber occupied, and one continues in the kernel. The bottom is either an empty mask on \(c\) points or all fibers over \(1,\ldots,u\) in a cyclic quotient of order \(qu+c_0\) with kernel of order \(z\), where \(c_0z=c\), with no other elements. The outer layers can be absent and every displayed \(u\) is positive.

*Proof.* Induct on order. Degree zero is immediate. Degree one gives a generator since its order exceeds \(q\) and the group order is less than \(2(q+1)\). Write \(F=\{0\}\cup B\) with \(b\ge2\). The unique representation inequality at zero applied to \(\lfloor q/2\rfloor\) copies of \(2F\) and a leftover \(F\) for odd \(q\) gives \(|2F|=2b+1\). Indeed the same inequality gives the lower bound, and one extra element would use at least \(\lfloor q/2\rfloor\) units of excess over \(qb+1\), whereas \(c-1<\lfloor q/2\rfloor\).

If some nonempty \(Z\) with \(Z+F\) proper has boundary \(|Z+F|-|Z|<b\), let \(W=\operatorname{Stab}(Z+F)\) have order \(h\). By Kneser this boundary is at least \(|W+F|-h=vh\). Put \(a=|B\cap W|\), \(e=vh-(b-a)\). Then \(0\le e<a\), \(qa+1\le h\) by internal growth, and \(h\ge q+1\). The \(v\) nonzero occupied quotient fibers are free through \(q\), since each misses fewer than \(h/2\) points and any two such fibers add onto the entire sum fiber. Thus the quotient order is \(qv+c'\), \(c'\ge1\). Now
\[
                   c'h=c+q(a-e)\le c+h-1<2h .
\]
So \(c'=1\) and \(qe\le c-1<q\), giving \(e=0\). The quotient has at least two points and \(v>0\) since \(c'=1\). Induct on the quotient and the kernel. In lifting a tight quotient tower, its final nonempty layer is also tight and has trivial bottom kernel, so the two towers concatenate.

Otherwise every nonempty set with nonempty exterior has boundary at least \(b\), where exterior is the complement of its sum with \(F\). Choose a smallest set \(U\) of boundary \(b\) with set and exterior of size at least two. Such a set exists by \(|2F|=2b+1\), taking \(F\) itself, so \(|U|\le b+1\). If \(|U|\ge3\), deleting one point cannot diminish the sumset by minimality. Hence every point of \(U\) has a predecessor in \(U\). Choose an arc \(x\to y\) there. Now \(U\cap(x+F)\) has at least two points. The union expands to at most \(|U|+|F|+b-2\le3b\) by the intersection bound, leaving at least two points outside. Submodularity of the boundary follows by taking unions and intersections of the two expanded sets. It forces both boundaries to equal \(b\), hence \(U\subseteq x+F\) by minimality, impossible for a predecessor of \(x\).

Thus take \(U=\{0,p\}\) after translation. If nonadjacent, \(B=p+B\) since the union of the two closed rows has size \(b+2\). Pass to the quotient by \(\langle p\rangle\). The occupied fibers are complete, the zero fiber is empty, and the new remainder is \(c/|\langle p\rangle|\). Apply induction and pull back, multiplying the final kernel order by \(|\langle p\rangle|\) (an empty bottom pulls back to an empty bottom). Otherwise swap the points to have \(p\in B\). Exactly one point of \(F\) is missing from \(p+F\), namely zero. Along each coset of \(\langle p\rangle\) membership is therefore constant except for one initial run from zero in the identity coset. If this subgroup were proper its boundary would be at most \(b-1\) with nonempty exterior, since its order is at most half the group order. Hence \(p\) generates and \(B\) is the prefix in this cyclic coordinate. \(\square\)

*Proof of Theorem 4.2.* Work at \(i\), with \(F=L_i\cup A_i\). Both stabilizers \(L_i,L_j\) lie in \(H_0\). The sum \(P+(q-2)F\) misses zero by freeness. Write
\[
 K=\operatorname{Stab}(P+(q-2)F),\qquad
 k=|K|/s,\qquad n/(ks)=qm'+t',\quad 0\le t'<q .               \tag{4.21}
\]
Here \(H_0\le K\). In the quotient by \(K\) put \(C=\bar P\), \(B=\bar F\setminus\{0\}\), \(b=|B|\). Neither \(C\) nor the whole displayed mixed sum has any nontrivial period there, since a period of the former fixes the latter. In particular \(0\notin C\) by freeness and periodicity of the whole sum. The projected cross masks have sizes at least \(m'+1\). Kneser twice gives
\[
 qm'+t'-1\ \ge\ |C|+(q-2)b,\qquad |C|\ge2m'+1.                \tag{4.22}
\]
Mutual heaviness and orientation give \(q>2\). Hence \(b\le m'\), strictly if \(t'\le1\). At most \((ks-\ell_i)/q\) internal labels lie in \(K\), by internal growth. Therefore
\[
 nD_i\ge [q(m'-b)+t'-1]ks .                                    \tag{4.23}
\]
Suppose (4.20) fails at this endpoint. Then \(b=m'\), \(t'\ge2\) and \((t'-1)k<t-1\). Write \(m=km'+u\), \(0\le u<k\), so \(kt'=qu+t\). Thus \(qu<k-1\), \(2k\le qu+t<k-1+q-1\), and consequently \(u=0\), \(k\ge2\), \(kt'=t\). In particular \(q\ge5\).

The total number \(e\) of holes in the \(b\) nonzero occupied internal fibers satisfies
\[
 e=ms-|A_i\setminus K|<(k-1)s/q<s .                            \tag{4.24}
\]
Indeed the assumed shortfall requires \(q|A_i|+\ell_i>qms+s\). Since \(|A_i\cap H_0|\le(s-\ell_i)/q\), some internal label lies in \(K\setminus H_0\). Two rules now apply.

* The projected \(B\) is free through \(q\), because each occupied fiber has more than half its points. Moreover a projected return using at least one \(C\) and one \(B\) at total cost at most \(q\) is impossible, counting \(C\) twice. Indeed every occupied \(C\)-fiber has at least \(s\) representatives from \(P\), so it and any occupied \(B\)-fiber add onto the whole sum fiber by (4.24).
* No element of \(C\) lies in any subgroup of \(\mathcal G/K\) of order \(z\) with \(kz\le t\). To see this, lift that subgroup to \(\mathcal G/H_0\), giving order \(h_0=kz\). The images of \(A_i\cap K\) generate a subgroup of order \(d\ge2\) there, every element reachable in at most \(d-1\) internal steps by a shortest path (the finite generated semigroup with zero is the whole subgroup). Any image \(p\) of a label in \(P\) in the lift has a multiple \(jp\) in this subgroup with \(1\le j\le h_0/d\). But
\[
        2j+d-1\le 2h_0/d+d-1\le h_0+1\le q ,
\]
where the middle difference is \((d-2)(h_0/d-1)\). Complete \(jp\) to zero by internal steps. This return modulo \(H_0\) lifts because \(P\) is \(H_0\)-periodic.

Apply the small-defect lemma to \(B\), with remainder \(t'\le(q-1)/2\). At a tight outer quotient of order \(qv+1\), a nonzero residue of \(C\) must lie in \(1,\ldots,2v\), since every larger residue can be completed by one through \(q-2\) prefix steps, with full fibers. If the kernel order is \(h_1\), this leaves at least \(2(b-vh_1)+1\) elements of \(C\) in the kernel. Repeat there, maintaining at least twice the current internal degree plus one. An empty bottom contradicts the second rule with \(z=t'\).

At a nonempty bottom write the cyclic order as \(qv+c_0\), the kernel order as \(z\), and \(c_0z=t'\). The same completion excludes all residues beyond \(2v+c_0-1\). For a residue \(2v+a\), \(1\le a<c_0\), put \(j=\lceil c_0/a\rceil\). Then
\[
           1\le qv+c_0-j(2v+a)\le(q-2j)v .                     \tag{4.25}
\]
For \(a=1\) use \(q-2c_0\ge1\). For \(a\ge2\) use \(2j\le c_0+1\) and \(ja-c_0\le a-1\le c_0-2\). Thus \(j\) copies can again be completed by positive prefix steps within budget, contradicting the first rule. The \(2vz+1\) required elements now force one in the bottom zero fiber, contradicting the second rule since \(kz\le kt'=t\). This proves (4.20) at \(i\), and exchanging endpoints gives the result. \(\square\)

For the last comparison put $h=\lfloor q/2\rfloor+1$. Formula (3.5) refers to the signed quadratic test in A.1, rule 1.

**Corollary 4.6.** In an Abelian action at \(q\ge5\), assume every incident unordered pair is either mutual heavy or has \(H_{ij}+H_{ji}\le0\). This includes full heavy support and the star with two nonheavy leaf directions. Failure requires at least one mutual pair with
\[
 |S_{ij}+S_{ji}|/s=2m+1,\qquad
 h\le t,\qquad 3t<2q+1,\qquad n/s=qm+t,                         \tag{4.60}
\]
where \(s\) is the order of the full period of that sum. Both projected masks of this pair have exactly \(m+1\) points. In particular all such games pass when no divisor \(N\) of \(n\) has \(h\le N\bmod q<(2q+1)/3\).

**Proof.** Write \(p=2m+1+v\). The pair's total excess in units \(s/n\) is at most \(q(2+v)-2t\). For even \(q\), (2.7)'s proof forces \(v=0,t\ge h\). For odd \(q=2r_0+1\) and \(v\ge1\), (2.8) supplies at either endpoint at least \(r_0(q(1+v)-2t+2)\). Subtracting the total upper bound gives minimum at \(v=1,t=q-1\), equal to \(q-4\). For \(v=0,t<h\) the difference is smallest at \(t=r_0\), equal to \(r_0-2\). These comparisons also hold for either rooted extraction (2.6) in a non-Abelian action with its own \(s,p\). For \(v=0,3t\ge2q+1\), use the Abelian (4.20) to dominate the total by either deficit. Unless (4.60) intervenes, each vertex has at most two positive pair totals and each is at most its own deficit. Apply (3.5). The final size statement follows from (4.1). \(\square\)


</details>

<details>
<summary>DATG 84 · Deficient pairs, two spokes and the inherited three-orbit base</summary>

The estimate used as P79 (4.42) is $3j+2e\le\lceil 3t/2\rceil\le q$ when $3t\le2q$, $t=ja+e$, $a\ge2$, $0\le e<a$, $j\ge1$. At $a=2$ use parity. For $a\ge3$ use $(6-3a)j+e\le6-3a+a-1\le0$. In the atom arguments the intersection rule attributed to Lemma 1.1 follows directly from submodularity. When two translates of a minimal witness intersect in at least two points and the union has at least two points in its exterior, both the intersection and union are eligible. Their boundaries are at least the minimum and sum to at most twice that minimum. The intersection therefore has the same size as the witness.

### 4.1. The theorem and the charged pair

Use an arbitrary finite Abelian action, allowing stabilizers. In this section entries are scaled by \(n=|\mathcal G|\). Write
\[
 E_{ij}=nH_{ij}=q|S_{ij}|-n\quad(i\ne j),\qquad
 d_i=nD_i=n-\ell_i-q|A_i|,\qquad F_i=L_i\cup A_i .             \tag{4.1}
\]
Call a mutual heavy pair \(i,j\) *deficient at \(i\)* if \(d_i<E_{ij}+E_{ji}\).

**Theorem 4.1.** For \(q\ge5\) a three-orbit Abelian action passes if a center with two mutual heavy spokes has a deficient spoke at that center. The other two entries can have either sign. Consequently, for **every \(q\ge4\)** there is passage if each unordered pair is mutual heavy or has \(E_{ij}+E_{ji}\le0\). This includes complete heavy support.

Indeed, if the signed quadratic test of P79 (3.5) in its row-dominance form fails, some \(2d_i\) is less than the sum of the positive incident pair totals. Under the sign hypothesis a single such total is at most \(2d_i\) by P79 Lemma 2.2. Thus both pairs are mutual and at least one is deficient at this center. At \(q=4\), P79 Lemma 2.2 and Theorem 4.2 give \(p=2m+1,\ t=3\) in the notation immediately below, hence \(d_i\ge2s\) against a total at most \(2s\). So it remains to prove the first assertion.

Take center 1 and deficient pair \(1,2\). Put
\[
 P=S_{12}+S_{21},\quad H_0=\operatorname{Stab}P,\quad
 s=|H_0|,\quad G=\mathcal G/H_0,\quad N=|G|=qm+t,\quad 0\le t<q.
\]
Bars denote images in \(G\). By the **individual pair comparisons** in the proof of P79 Corollary 4.6, deficiency forces
\[
 \begin{gathered}
 r=\lfloor q/2\rfloor,\qquad q=2r+\epsilon,\qquad
 r+1\le t,\qquad 3t\le2q,\qquad x=q-t,\\
 R=\bar P,\quad |R|=p=2m+1,\quad
 |\bar S_{12}|=|\bar S_{21}|=m+1,\qquad d_1<2xs.               \tag{4.2}
 \end{gathered}
\]
Here \(R\) is aperiodic. Its full inverse image is \(P\), so a projected zero sum involving a \(P\)-letter is forbidden within the cost budget. Also \(L_1,L_2\le H_0\). Internal growth in \(H_0\) gives \(\ell_1+q|A_1\cap H_0|\le s\), whence
\[
 |A_1\setminus H_0|>
 \left(m-\frac{2q-3t+1}{q}\right)s,\qquad
 B=\bar F_1,\qquad |B|\ge m+1 .                                \tag{4.3}
\]
Indeed \(0<2q-3t+1<q\). Define \(U=\{0\}\cup R\). Zero has only the all-zero representation in \(rU+\epsilon B\), using no \(B\) when \(\epsilon=0\). The slack above the unique-representation lower bound \(1+rp+\epsilon m\) is \(t-1-r\). This is the useful small defect, even when the internal mask itself has a larger defect.

### 4.2. A critical sum with a pause

We give the elementary inverse argument needed here. It classifies the sum with a pause before classifying the two summands. This avoids a general critical-pair classification.

**Boundary observation.** In a finite Abelian group of order \(M\) let \(F=\{0\}\cup C\), \(0\notin C\), \(|C|=b>0\), with no positive return through three \(C\)-steps. Assume every nonempty \(Z\) with \(Z+F\) proper has boundary \(|Z+F|-|Z|\ge b\). Suppose \(W=F\) or \(W=2F\) has boundary \(b\), exterior of size at least two, and
\[
                         2|W|+b-2<M .
\]
If \(C\) is aperiodic and \(M>2b\), then the group is cyclic and \(C=[1,b]\) in some generator coordinate. Without aperiodicity the only additional alternative needed is a nontrivial period of \(C\).

*Proof.* Choose a smallest \(Z\) of size at least two with boundary \(b\) and exterior of size at least two. Then \(|Z|\le|W|\). If \(|Z|\ge3\), deleting any point must preserve \(Z+F\), by the lower bound and minimality. Every point therefore has a predecessor in \(Z\) by a \(C\)-step. Take \(y\to z\) in \(Z\). The intersection of \(Z\) and \(y+W\) contains both points, so its expansion by \(F\) has at least \(b+2\) elements. The union expands to at most \(2|W|+b-2<M\). Submodularity of boundary forces the intersection to have boundary \(b\). By minimality, \(Z\subseteq y+W\). But a predecessor of \(y\) in this translate gives a return of length at most three, a contradiction.

Thus a pair \(\{0,a\}\) has boundary \(b\) after translation. If \(a,-a\notin C\), the union of \(F,a+F\) has size \(b+2\) only if \(a+C=C\). Otherwise choose the sign with \(a\in C\). Along the \(a\)-cycles there is a single start of a run in \(F\), namely zero, since \(|F\setminus(a+F)|=1\). All other cycles are full or empty. If \(\langle a\rangle\) is proper its boundary is at most \(b-1\) and its expansion is proper by \(M>2b\), a contradiction. This gives the claimed prefix. \(\square\)

**Lemma 4.2 (outer layer).** In the setting of (4.2)–(4.3) one of the following holds.

* The group \(G\) is cyclic of order \(qm+t\) and \(R=[1,2m+1]\).
* There is a cyclic quotient of \(G\) of order \(qu+1\), \(u\ge1\), with kernel \(K\) of order \(z>1\). Over this quotient \(R\) fills every fiber over \(1,\ldots,2u\), with no other points except a nonempty aperiodic part in \(K\). In fact
\[
 z=qm'+t,\qquad m=uz+m',\qquad |R\cap K|=2m'+1.               \tag{4.4}
\]

*Proof for \(q\ge6\).* We have \(r\ge3\) and \(t-1-r<\lfloor r/2\rfloor\) by \(3t\le4r+2\). Apply P79 (2.2) to \(\lfloor r/2\rfloor\) copies of \(2U\), a remaining \(U\) if necessary and \(\epsilon B\). The slack in §4.1 forces
\[
                             |2U|=2p+1 .                       \tag{4.5}
\]
The set \(R\) generates \(G\), since \(rp+1>N/2\) by (4.2), and \(rU\) has at least \(rp+1\) points. In particular if \(p=1\) we are done.

If all proper expansions by \(U\) have boundary at least \(p\), use the observation with \(W=U,\ M=N\ge3p+1\). Otherwise Kneser gives a subgroup \(K\) with \(K+U\) proper and \(|K+U|-|K|<p\), by taking the period of a violating expansion. Choose such a subgroup maximal by inclusion. Put \(z=|K|\), let \(v\) be the number of occupied nonzero fibers, \(a=|R\cap K|\), and let \(f=vz-(p-a)\) count all holes in them. Then \(v\ge1,\ 0\le f<a,\ ra+1\le z\). Every occupied nonzero fiber is more than half full. Hence the projected nonzero set \(C\) is free through \(r\), since two such fibers add onto their entire sum fiber. With \(F=\{0\}\cup C\), the nonzero fibers of \(2U\) over \(2F\) are full. For a sum of a zero and a nonzero fiber this uses \(a+1>f\). The zero fiber has at least \(2a+1\) points by unique representation. Therefore
\[
 2p+1=|2U|\ \ge\ (|2F|-1)z+2a+1
                    \ \ge\ 2vz+2a+1=2p+2f+1 .
\]
Thus \(f=0,\ |2F|=2v+1\). The set \(C\) generates the quotient, is aperiodic and has no expansion with boundary below \(v\) and nonempty exterior. Indeed a period of \(C\) would lift to a larger subgroup with the same boundary as \(K\) since \(0\notin C\). A smaller boundary would again give a larger subgroup by Kneser. For \(v=1\) generation gives the prefix, and otherwise the observation applies with \(W=F,\ M=N/z\ge3v+1\). Thus \(R\) projects to \([0,v]\), full away from zero.

We now use the **original** critical summands \(X=\bar S_{12},Y=\bar S_{21}\). Their images in the cyclic quotient have integer spans with sum \(v\) after opposite shifts. In detail, choose representatives of one translate of the first image in \([0,v]\). All allowed translates preserve every linear difference since \(2v<M\). The two extreme sums are then the ends of \([0,v]\). Write the two spans as \(v_1,v_2\) with minima shifted to zero. Each zero fiber has size at most \(a\), by summing with a point of the other zero fiber. From \(2m+1=vz+a\),
\[
             v_jz+a\ge m+1=(vz+a+1)/2,\quad j=1,2.
\]
Since \(a<z\), both \(v_j\ge\lceil v/2\rceil\). Hence \(v=2u,\ v_1=v_2=u\). Now
\[
                  M-qu=\frac{q(a-1)/2+t}{z}\in(0,2)
\]
by \(z\ge ra+1,\ t\le2q/3,\ r\ge3\). This integer is one. Taking \(m'=(a-1)/2\) gives (4.4). A period of the residual part would fix all of \(R\), proving aperiodicity.

*Proof for \(q=5\).* Now \(t=3,\ r=2\) and the slack vanishes. Hence \(|B|=m+1\). By (4.3) each nonzero occupied \(B\)-fiber has more than \(3s/5\) points of \(A_1\). Thus \(B\setminus\{0\}\) is free through five by lifting any two nonzero terms. Zero has unique representation in
\(2(U\cup2B)+B\), since an \(R\)-letter lifts onto the whole fiber and otherwise the nonzero terms are internal. By the same zero slack, \(2B\subseteq U\) and
\[
                  |2B|\le2m+2,\qquad |3B|\le|U+B|\le3m+2 .
\]
The last inequality follows by adding the remaining \(U\). For \(m=0\), \(R\) is a nonzero singleton in a group of order three, so assume \(m>0\).

If some proper expansion by \(B\) has boundary less than \(m\), take its period of order \(z_0\). Write \(v,a,f\) as before for \(B\setminus\{0\}\) in place of \(R\), so \(0\le f<a,\ 5a+1\le z_0\) and all nonzero occupied fibers are more than half full. The projected nonzero mask is free through five. Writing \(N/z_0=5v+c\), we have
\[
           1\le c,\qquad cz_0=3+5(a-f)\le z_0+2<2z_0 .
\]
Thus \(c=1\), \(f=0\) and \(v>0\). The small-defect lemma of P79 §4.2 on this quotient gives a tight outer cyclic prefix. If every proper expansion has boundary at least \(m\), take \(W=B\) when \(|2B|=2m+1\), and \(W=2B\) otherwise. In the latter case \(|3B|=3m+2\) by the boundary bound. In both cases \(2|W|+m-2\le5m+2<N\), with exterior at least two. Use the boundary observation. In its periodic alternative the order of the period divides \(N-5m=3\), hence equals three. Projecting the full fibers and applying P79's small-defect lemma at remainder one again gives a tight outer prefix.

If \(B=[0,m]\) in \(G\), the inclusions \(2B\subseteq U,\ R\cap(-3B)=\varnothing\) force \(R=[1,2m+1]\) by its size. In the other alternatives \(B\) fills the nonzero prefix \(1,\ldots,u\) at a tight quotient of order \(5u+1\), with no other nonzero fibers. The same inclusions force \(R\) full over \(1,\ldots,2u\) and absent beyond. Since \(m\ge uz\) for the kernel order \(z\), counting yields (4.4), and aperiodicity descends as before. \(\square\)


### 4.3. Removing a tight layer

Suppose Lemma 4.2 gives a proper quotient of order \(M=qu+1\). Write \(K^*\) for its kernel in \(\mathcal G\), of size \(Z=zs\), and use cyclic residues in this quotient. The letter \(P\) is full over \([1,2u]\). Thus at a cost of at most \(2a\), \(a\ge1\), positive numbers of such letters cover **all** fibers over \([1,2au]\). This uses the overlapping integer intervals of sums for one through \(a\) terms. Any tested word below meeting a common orbit of these letters may be completed with this full reach. Write \(P_3=S_{13}+S_{31}\).

Every internal mask of type 1 or 2 projects into \([0,u]\). For odd \(q\) use \(r\) pair letters to exclude residues greater than \(u\). For even \(q\) use \(r-1\) to bound each residue by \(2u\), then use two copies of it with the same \(r-1\) letters to bound it by \(u\), since \(4u<M\). In fact \(F_1\) occupies all of \([0,u]\), since (4.3) gives \(|B|\ge uz+1\) and \(L_1\le K^*\).

The same completion with \(r-1\) letters and \(\epsilon\) factors \(F_1\) puts \(P_3\) in \([0,2u]\). Both masks forming each spoke project onto at least \(u+1\) residues by heaviness. Each spoke sum therefore projects onto **all** of \([0,2u]\), with summands opposite shifts of \([0,u]\). Indeed as in Lemma 4.2 differences are preserved since \(4u<M\), and the two spans are at least \(u\) each. Choosing new orbit basepoints removes both shifts. The endpoint stabilizers project trivially by invariance of these proper intervals.

For type 3 repeat the internal argument using one \(P_3\) and one fewer \(P\). In each completion there is still at least one full \(P\) available. Thus every needed positive residue is reached with full fibers since \([0,2u]+[1,2au]=[1,2(a+1)u]\). This shows \(A_3\) also projects into \([0,u]\). Either triangle can be completed with \(\lfloor(q-3)/2\rfloor\) pair letters and a factor \(F_1\) when \(q\) is even. Hence its residues lie in \([0,3u]\). A leaf label plus **every** element of \([0,2u]\) must lie there by the spoke intervals. The leaf masks therefore project into \([0,u]\) as well.

Restrict every shifted mask to \(K^*\), retaining the stabilizers. The induced graph on the three \(K^*\)-orbits of the chosen points still belongs to \(\mathrm{QFree}(q)\), with the indicated three-orbit action. If \(H'\) is its signed game, then
\[
                              nH\le ZH'                         \tag{4.6}
\]
entrywise, since \(n=(qu+1)Z\) and at most \(uZ\) labels per mask were lost. Both mutual spokes survive, and so does deficiency at the center. Induction on group order now proves passage whenever a tight layer occurs. The argument also describes the tower. At each removal the new \(1,2\) pair sum is exactly \(P\cap K^*\), because only the two zero residues can sum to zero. Its period is \(H_0\) by (4.4) and aperiodicity there. Thus the same \(t\) persists to the bottom.

### 4.4. The bottom, including incomplete fibers

We now have \(G=C_{qm+t}\), with \(P\) the full inverse image of \([1,b]\), \(b=2m+1\). The bottom may have \(m=0\). Write \(e=t-r\). In this range
\[
           1\le e,\qquad 2e\le r,\qquad 3e\le r+2\epsilon .     \tag{4.7}
\]
Indeed the third comparison follows from (4.2), and implies the second for \(r\ge4\). For \(r=2,3\) it gives \(e=1\). As above, at most \(j\) positive pair letters, \(j\ge1\), cover all fibers over \([1,jb]\).

**Internal residues.** Any single projected internal residue \(c\) at 1 or 2 obeys \(c\le 2m+e\) for even \(q\), and \(c\le m+e-1\) for odd \(q\), by using \(\lfloor(q-1)/2\rfloor\) pair letters. Put \(a=2e-\epsilon,\ j=r-e+\epsilon\). Then \(a+2j=q,\ j\ge e,\ c\le jb\). Every multiple \(kc\) for \(1\le k\le a\) must avoid the last \(jb\) residues before zero by completion. Therefore as an integer \(ac\le N-1-jb\). Indeed, starting at zero, each further step has size at most \(jb\), so cannot wrap from the previously allowed interval. But \(a(m+1)+jb=N\). This proves \(c\le m\). By (4.3) the projected \(F_1\) is now the entire \([0,m]\).

**Second spoke.** For any \(c\in\bar P_3\), using \(r-1\) pair letters and \(\epsilon\) factors \(F_1\) gives \(c\le2m+e\). Take \(j=r-e\ge e\). Each of the first \(e\) multiples of \(c\) avoids the final \(jb+\epsilon m\) residues by completion with \(P\) and \(F_1\). Again \(c\le jb\) prevents a wrap. Since \(e(2m+2)+jb+\epsilon m=N\), we obtain
\[
                            \bar P_3\subseteq[0,2m+1].
\]
The two summands each have at least \(m+1\) residues. The interval has span \(2m+1<N/2\), so at least one summand has at most \(m+1\) residues by preservation of linear differences. In this summand every occupied fiber has more than \(ts/q>s/2\) representatives by heaviness. If the zero residue occurred in \(\bar P_3\), the part of \(P_3\) in \(H_0\) would consequently have more than half the subgroup. Two copies would return in four steps. Thus \(\bar P_3\subseteq[1,2m+1]\). Both spokes now have the same forced shape by the span argument. Choose shifts so that
\[
 \bar S_{12}=\bar S_{13}=[0,m],\qquad
 \bar S_{21}=\bar S_{31}=[1,m+1] .                              \tag{4.8}
\]
Every occupied fiber on these four masks is more than half full. In particular \(P_3\) too fills \([1,2m+1]\), and the internal argument gives \(\bar A_3\subseteq[0,m]\). All three stabilizers are contained in \(H_0\) by the intervals in (4.8).

**Triangles.** Every occupied triangle fiber is full by the two dense spokes. In particular it cannot be the zero fiber. Adding \(q-3\) factors \(F_1\) puts the triangle residues in \([1,3m+t-1]\). If \(3m+\delta\) occurred with \(2\le\delta\le t-1\), write \(t=j\delta+f\), \(0\le f<\delta\). P79 (4.42) gives \(3j+2f\le q\). Take \(j\) such triangles, \(f\) pairs of residue \(2m+1\) and complete the budget with \(F_1\)-residues \(m\). The total is exactly \(N\), impossible since \(j\ge1\) and the triangle fiber is full. Hence both triangle sums lie in \([1,3m+1]\). Adding \([1,2m+1]\) to either shifted leaf label must stay in that interval. Thus
\[
                  \bar S_{23},\bar S_{32}\subseteq[0,m].       \tag{4.9}
\]

**Residual two-orbit game.** The leaf labels over zero in (4.9) can occur in both directions. Dropping both would be unjustified. Let \(H^0\) be the signed game of the two leaf orbits restricted to \(H_0\) at the shifted basepoints. For \(a,b'\in\{2,3\}\), including diagonal entries, the bounds on nonzero fibers give
\[
 (nH)_{ab'}\le(sH^0)_{ab'}-(t-1)s,\qquad
 d_1\ge(t-1)s,\qquad
 0<E_{1a},E_{a1}\le xs .                                      \tag{4.10}
\]
The center inequality uses internal growth in \(H_0\). A nonnegative play with all signed scores positive would induce strictly positive scores on the leaf masses for the matrix
\[
 \left((nH)_{ab'}+\frac{E_{a1}E_{1b'}}{d_1}\right)_{a,b'=2,3}
             \ \le\ sH^0 ,                                    \tag{4.11}
\]
since the center row bounds the center mass from above and \(x\le t-1\). The leaf masses are not both zero. This contradicts P71 Theorem 4.1, finishing the induction and Theorem 4.1. \(\square\)

### 4.6. Cutoff three and nonpositive leaf interaction

**Theorem 4.3.** At \(q=3\) every Abelian three-orbit game with a mutual heavy star and both leaf entries nonpositive passes. In fact, given the star, the matrix obtained by capping both leaf entries at zero always passes. In particular all three-orbit Abelian actions **without a heavy triangle** pass at this cutoff, by the terminal component test.

*Proof.* We prove the capped assertion by induction on group order. Suppose the capped game fails. The center has positive mass in any strict witness. Dropping the leaf interaction and substituting the leaf inequalities shows that
\[
          \frac{E_{12}E_{21}}{d_2}+\frac{E_{13}E_{31}}{d_3}>d_1.
                                                                   \tag{4.13}
\]
The denominators are positive by P79 (4.2). Let the first term exceed \(d_1/2\), exchanging the leaves if necessary. Use \(P,H_0,s,G,N,R,B\) as in §4.1 for this pair, now with \(N=3m+t\), \(p=|R|=2m+1+v\), \(v\ge0\) by Kneser. Since \(R\) misses the negatives of the projected closed internal masks at both endpoints, those masks have at most \(m+t-1-v\) points each. Internal growth within \(H_0\) as in (4.3) and Kneser on \(R\) give
\[
 \min(d_1,d_2)/s\ge L=5-2t+3v,\qquad
                 (E_{12}+E_{21})/s\le L+1 .
\]
For \(L\ge3\), \((L+1)^2\le2L^2\) contradicts our choice by arithmetic-geometric means. Thus \(t=2,\ v=0\). In units of \(s\), put
\[
 a=E_{12}/s,\quad b=E_{21}/s,\quad c=E_{13}/s,\quad f=E_{31}/s,
 \qquad D_i=d_i/s .
\]
Both \(X=\bar S_{12},Y=\bar S_{21}\) have size \(m+1\) by Kneser. Thus \(0<a,b\le1,\ D_2\ge1,\ 1\le D_1<2\). It follows that \(|B|=m+1\), since a smaller size would give \(D_1\ge4\). The total number of holes of \(A_1\) over \(B\setminus\{0\}\), divided by \(s\), is \(\alpha\le(D_1-1)/3<1/3\). All those fibers are more than two-thirds full. The projected nonzero internal mask is free through three, by lifting two nonzero terms. We have
\[
  R=X+Y=G\setminus(-B),\qquad
  \min(c,f)>D_1-ab/D_2\ge 3\alpha+1-\min(a,b),                \tag{4.14}
\]
using (4.13) and \(D_3\ge\max(c,f)\).

**The inverse step at three.** We show that either \(G\) is cyclic with \(B=[0,m]\), or there is a cyclic quotient of order \(3u+1\), \(u\ge1\), in which \(B\) fills the nonzero fibers over \([1,u]\) and meets no other nonzero fiber. Its kernel then has size \(z=3m'+2\) with \(m=uz+m'\), by counting. For \(m=0\) the first case holds.

First record the tight case on a group of order \(3w+1\) with a three-free mask of size \(w\ge1\). Its closed mask \(F\) has \(|2F|=2w+1\) by disjointness from the negatives of the open mask and unique representation at zero. If every proper expansion has boundary at least \(w\), use the boundary observation in §4.2 with \(W=F\) for \(w\ge2\). The period alternative is impossible since a period order divides \(w\) and \(3w+1\). For \(w=1\) the step must generate. Otherwise the deficient subgroup calculation below gives a smaller tight quotient, so induction gives the claimed outer prefix.

Here is that calculation, valid at order \(3w+\eta\) for \(\eta=1,2\). If a proper expansion by \(F\) has boundary below \(w\), let its period have order \(h_0\). Write \(a_0\) for the open count there, \(v_0\) for the number of nonzero occupied fibers, and \(f_0\) for their total holes. As in §4.2, \(0\le f_0<a_0,\ 3a_0+1\le h_0\) and the nonzero image is three-free. Thus the quotient order is \(3v_0+\eta'\), \(\eta'\ge1\), with
\[
 \eta'h_0=\eta+3(a_0-f_0)\le h_0+1<2h_0 .
\]
Consequently \(\eta'=1,\ f_0=0,\ v_0>0\). This finishes the tight induction and handles any such boundary for \(B\).

Assume now that all proper expansions by \(B\) have boundary at least \(m\). The set \(X+B\) misses \(-Y\), so \(X\) has boundary \(m\) and exterior \(m+1\). Choose a smallest set \(U_0\) with this boundary and both size and exterior at least two. Translate to contain zero and put \(l=|U_0|\le m+1\). As in Lemma 1.1, translates intersecting in at least two points coincide, since their expanded union then has size at most \(2l+m-2\le N-2\). If \(l=2\), the pair argument of §4.2 gives a prefix or a nontrivial period of the open mask. The latter period must have order two since it divides \(m\) and \(3m+2\), giving a tight quotient as above. If \(U_0\) has a nontrivial period, intersecting translates always coincide, so \(U_0\) is a subgroup. Its order divides the boundary \(m\), hence divides two. Thus only the following possibility needs exclusion.

Suppose \(l\ge3\) and \(U_0\) has trivial period. It is Sidon in the sense that every nonzero difference occurs at most once. In \(J=\langle U_0\rangle\), every nonempty proper expansion by \(U_0\) has boundary at least \(l-1\). Indeed for a period of order \(k\) Kneser gives at least \((j-1)k\), with \(j\) cosets of that period meeting \(U_0\). Here \(j\ge2\) by generation. If \(k\ge l-1\) this suffices. Otherwise \(2(l-j)\le k-1\) by counting nonzero within-coset differences, so \((j-1)k\ge l-1\).

If \(J\) is proper, the total growth of \(B\) by \(U_0\) is \(l-1\). If all occupied \(J\)-cosets expand to full, then \(J+B=U_0+B\) is proper and \(J\) has boundary \(m+l-|J|<m\), since \(|J|\ge l(l-1)+1\). Otherwise exactly one occupied fiber expands to a proper subset, using all the growth. The others are full by generation. Then \(J+B\ne G\), since otherwise \(|B|>N/2\) from those full fibers and the one remaining nonempty fiber. The boundary of \(J\) forces that remaining fiber to be a singleton. Thus \(|J|\mid m\), impossible as \(|J|>2\).

If \(J=G\), take a smallest set \(V\) of boundary \(l-1\) for \(U_0\), with size and exterior at least two. The witness \(B\) gives \(v'=|V|\le m+1\). Distinct translates of \(V\) intersect in at most one point by the same argument, since \(2v'+l-1\le N\). Thus \(V\) is a subgroup up to translation or Sidon. If \(v'\le l\), the union of \(v'\) translates of \(U_0\) has size at least \(lv'-\binom{v'}2>l+v'-1\), impossible. If \(v'>l\), a subgroup would have boundary at least \(v'\) by generation. For a Sidon \(V\) use the reversed union bound \(lv'-\binom l2>l+v'-1\). This finishes the inverse step.

**Two useful interval facts.** In a cyclic group of order \(M\), if two nonempty sets sum into an interval of length \(L<M\), their sizes total at most \(L+1\). Indeed adding the complementary interval of length \(M-L\) to the negative of either summand misses the other, and successive unit expansions give the bound. If equality holds and \(M-L\ge2\), each summand is an interval by equality at the first expansion.

Write \(C=S_{13},T=S_{31}\). For any quotient in use call a fiber of either mask large if it contains more than \(\alpha s\) elements. A small occupied fiber is an occupied one which is not large. When a nonzero internal residue is full up to \(\alpha s\) holes, its negative cannot belong to the sum of a large fiber and any occupied opposite fiber, by intersection and the forbidden three-step return.

**Tight quotient.** Let \(Z=zs\) be the kernel order in \(\mathcal G\), and \(\lambda=\alpha/z<1/6\). The complement formula in (4.14) puts \(R\) over \([0,2u]\), full off zero. Thus \(X,Y\) project to intervals of size \(u+1\) by the interval facts and heaviness. For \(u=1\), two two-point sets in \(C_4\) summing to \([0,2]\) must be consecutive, since an opposite pair would make the sum periodic. Shift the two starts to zero. Both nonzero prefixes of \(X,Y\) are full. Indeed the sum of their zero fibers is the aperiodic residual part of \(R\), of size \(2m'+1\), and each such fiber has size at least \(m'+1\). Kneser forces equality. Hence every positive prefix fiber of each original mask has fewer than \(s/3\) holes.

By (4.14) both \(C,T\) have size greater than \((u+1/3+\lambda)Z\), so each has a large fiber. The large support of either plus the whole support of the other is in \([0,2u]\). If the support sizes are \(u+1+i,u+1+j\), with \(i,j\ge0\), the interval facts give at least \(i+j\) small occupied fibers in each. Thus
\[
 (i+j)(1-\lambda)<\min(i,j)+2/3-\lambda .
\]
This forces \(i=j=0\), since if \(i\ge1\) is the larger then \(i(1-\lambda)-j\lambda\ge1-2\lambda>2/3-\lambda\). There are no small occupied fibers. When \(u=1\) the possible opposite pairs must be identical parity to avoid residue three. Then orientation bounds the total size by \(2Z\), impossible. Thus both projected masks are intervals, again shifted to \([0,u]\).

Their pair sum is full over \([1,2u]\). Indeed each interior sum has two representations with distinct summands, and the total holes in both masks are less than \(4Z/3\). At the upper endpoint the two top fibers have combined size greater than \(Z\) because the zero fibers together have size at most \(Z\) by orientation. As in §4.3 all internal masks therefore lie over \([0,u]\). The two-spoke portions of either triangle fill \([1,2u]\) since a positive first-spoke fiber misses less than \(s/3\) and any other spoke fiber contains more than \(Z/3\). Thus the leaf masks lie over \([0,u]\) too. All stabilizers project trivially. Compress by (4.6), which remains valid with the two caps by monotonicity, contradicting induction.

**Cyclic bottom.** We have \(X+Y=[1,2m+1]\). Normalize \(X=[0,m],Y=[1,m+1]\) by the interval facts, or directly if \(m=0\). Suppose first \(m\ge1\). The large supports of \(C,T\) are nonempty since their sizes exceed \((m+2/3+\alpha)s\) by (4.14). Either large support plus the other full support lies in \([0,2m+1]\). With support sizes \(m+1+i,m+1+j\), the numbers of small occupied fibers are each at least \(i+j-1\), so
\[
              (i+j-1)(1-\alpha)<\min(i,j)+1/3-\alpha .
\]
If \(i\ge j\) and \(i\ge2\), the left side minus \(\min(i,j)\) is at least \(i(1-2\alpha)-(1-\alpha)\ge1-3\alpha>1/3-\alpha\). Hence \(i,j\le1\). In a support of size \(m+1+i\) the number of small fibers is at most \(i\), since \((i+1)(1-\alpha)>i+1/3-\alpha\). Each mask now has at least \(m+1\) large fibers.

Retain the fibers larger than \(s/3\) in each mask. At least \(m+1\) survive, since if a support of size \(m+2\) lost two, the total size would be at most \((m+2/3)s\). In a support of size \(m+1\), every fiber is more than two-thirds full. When both supports have size \(m+2\), each has a small fiber by the lower bound \(i+j-1\), so after its removal all remaining fibers are more than two-thirds full by (4.14). Thus in all cases any two retained fibers from opposite masks sum onto their full sum fiber. In particular the retained sum avoids zero, and lies in \([1,2m+1]\). By the interval facts both retained supports have exactly \(m+1\) residues, shifted to \([0,m],[1,m+1]\) respectively. Any exceptional fiber is immediately before its interval, since adding the opposite retained support stays in \([0,2m+1]\). A triangle using a retained fiber and a first-spoke fiber also fills the corresponding sum fiber, since the latter misses less than \(s/3\).

For \(m=0\), put \(\beta=(1-\min(a,b))/3<1/3\). If \(C\) has both parity fibers larger than \(\beta s\), the mask \(S_{32}\) is empty by the triangle using \(S_{21}\). Then the \(3,2\) entry after center elimination in units of \(s\) is at most \(-2+af/D_1<0\), since \(c+f\le2\) by orientation. The diagonal is nonpositive by pair passage, precluding strict failure. Exchange the roles for \(T\). Otherwise by (4.14) each has one fiber larger than \(2s/3\). These must be opposite by orientation, giving the same retained intervals and possible exceptions.

We now have (4.8) for the retained parts, so all internal and leaf masks project into \([0,m]\) by completing with the retained sums. In particular \(L_3\le H_0\), since its period fixes the retained interval distinguished by the fiber size threshold \(s/3\). If \(bc>D_1\), the exceptional fiber of \(C\) over \(-1\) has size at least \((c-1)s/3>(1-b)s/3\). Its sum with the residue-one fiber of \(S_{21}\) fills the zero fiber. Hence \(S_{32}\) has no zero residue. Also \(c+f\le2\) by pairing each exceptional fiber with the opposite endpoint fiber via orientation, so \(f<1\). The eliminated \(3,2\) entry is at most \(-2+af/D_1<0\), impossible. The case \(af>D_1\) is symmetric. Otherwise both off-diagonal corrections are at most one in units of \(s\), as are the diagonal corrections since \(ab,cf\le1\). Thus (4.11) applies with \(t=2\) even with the caps, giving the final contradiction. \(\square\)

The examples of §4.5 also work for \(q=3,t=2\), unchanged. In particular both residual leaf masks can be nonempty at equality.

### 4.7. Heavy triangles at three with progression images

**Theorem 4.4.** At \(q=3\), take a heavy triangle and the full period of its sum, of order \(s\). If both orientations are heavy take the orientation of larger period order, either at a tie. Suppose the three masks project to intervals in one cyclic coordinate of the quotient by this period. Then the game passes, allowing arbitrary fiber contents and arbitrary reverse masks.

*Proof.* The three heavy images and Kneser force quotient order \(N=3m+2\), all three image sizes \(m+1\), and triangle sum the complement of zero in the quotient. Indeed if \(N=3m+t,\ 0\le t\le2\), the projected sum has size at least \(3m+1\) and at most \(N-1\). In units of \(s\) write the game as
\[
 \begin{pmatrix}
 -d&a&C\\ A&-e&b\\ c&B&-f
 \end{pmatrix},\qquad 0<a,b,c\le1.                              \tag{4.15}
\]
If both orientations are heavy, applying the same calculation to the other one gives \(A,B,C\le1\) by the choice of \(s\). A forward mask of excess \(a\) has total holes \(\lambda s\) over its interval, where \(\lambda=(1-a)/3<1/3\). Every endpoint stabilizer lies in the period by invariance of the triangle sum. Use normalized fiber sizes, dividing by \(s\).

**Local bound.** Consider the reverse mask of excess \(A\) and an internal mask at either endpoint of \(a\), writing \(d'\) for its normalized deficit. If \(d'<1\), then \(A\le-2a\). If \(A>0\) and \(d'<2\), the projected closed internal mask must be a prefix \([0,m]\) or its negative. The same prefix conclusion holds if \(A>0,\ a>1/2,\ d'<3\).

To see this let \(J\) be the support of the nonzero internal fibers and \(T\) the support of the reverse mask. The total internal mass on \(J\) exceeds \(m-\delta\) when \(d'<1+3\delta\), by internal growth in the period. Use \(\delta=0,1/3,2/3\) for the three assertions respectively. Star a support to retain fibers of mass greater than \(\lambda\). Then \(T^*+(J\cup\{0\})\) and \(T+J^*\) lie in the interval of length \(2m+1\) complementary to the negative forward mask. This follows by lifting, using the opposite-pair exclusion for the adjoined zero.

Suppose \(|J|=m+1+i,\ i\ge0\). We may suppose \(|T|=m+1+j,\ j\ge0\), as otherwise \(A\le-2\). If \(T^*\) is empty, the reverse mass is at most \(N\lambda\le m+2\lambda\), giving \(A\le-2a\). Otherwise the interval facts give \(|J|\le2m\) and at least \(i+j+1\) small occupied fibers in \(T\). Also \(J^*\ne\varnothing\). Indeed \(m\ge1\), and \(2m\lambda\le m-\delta\) in each of the cases (in the third use \(\lambda<1/6\)). Thus at least \(i+j\) fibers in \(J\) are small. Consequently
\[
 j<\frac{1+\delta+i\lambda}{1-\lambda},\qquad
     \frac{|\text{reverse mask}|}{s}\le m-i+(1+i+j)\lambda .   \tag{4.16}
\]
For \(\delta\le1/3\) the first bound gives \(j<2+i/2\), hence the second is at most \(m+2\lambda\), as required. For \(\delta=2/3,\ \lambda<1/6\) we have \(j<2+i/5\), again giving a reverse mass below \(m+2/3\).

For the two prefix conclusions this leaves \(|J|=m\). Every fiber there has mass greater than \(1-\delta>\lambda\). If \(m>0\), the interval facts applied to \(T+J\) give \(|T|\le m+2\), also true for \(m=0\). Thus \(|T^*|\ge m+1\), since \(m+2\lambda<m+2/3\). Equality follows from \(T^*+(J\cup\{0\})\). For \(m\ge1\) both summands are intervals by §4.6, and zero is an endpoint of the second as the total holes on \(J\) are less than one, excluding opposite nonzero residues. For \(m=0\) the conclusion is immediate.

When the prefix is positive and the forward interval starts at \(w\), \(T\) lies in \(-w+[0,m+1]\) by \(T+J\), including trivially \(m=0\). Its first fiber has mass at most \(\lambda\) by orientation. The other \(m+1\) fibers therefore each have mass at least
\[
                              (1+a+A)/3 .                      \tag{4.17}
\]
These last two facts also hold for a nonheavy reverse whenever the nonzero internal prefix fibers each exceed \(\lambda\). A heavy reverse makes the pair sum full over \([1,2m+1]\), since (4.17) exceeds \(\lambda\). We can choose the sign of the coordinate to make a given prefix positive. The three forward starts then sum to one modulo \(N\) since the triangle sum is the complement of zero.

**Game argument.** Suppose there is a positive strict witness \(z\), perturbing if necessary. If two deficits are below one, all three reverse entries are at most minus twice their corresponding forward entries. Multiplying the three strict row inequalities after dropping diagonal losses is impossible. If just \(d<1\), we have \(az_2>2cz_3\), \(bz_3>2az_1+ez_2\), and \(fz_3<cz_1+Bz_2\). Since \(B\le e\) by P79 (4.2) and \(b\le f\), the last two require \(c>2a\), contradicting the first two. Thus all deficits are at least one, and some reverse must be heavy by the row sums.

If only \(A>0\), dropping \(B,C\) gives \(de<a(A+bc/f)\le\min(d,e)+1\), forcing \(d,e<2\). The two endpoints therefore have prefixes. Make the first positive. The second is positive too by the full pair sum, and at both endpoints the nonzero internal fibers are more than two-thirds full. Thus (4.17) applies on every reverse. We need \(B>-ac/d\) by combining rows 1 and 3 with coefficients \(c,d\), and \(C>-ab/e\) by combining rows 1 and 2 with coefficients \(e,a\). In particular \(B,C>-1\), so every final fiber in (4.17) is present. Their residues sum to \(3(m+1)-1=N\) modulo \(N\). The first two fiber masses must sum to at most one to avoid a return. Thus \(a+A+b+B\le1\), whence \(A+b<1\) since \(B>-ac/d\ge-a\), contradicting the bound on \(de\).

If exactly two reverses are heavy take \(A,C>0\). Dropping \(B\) gives
\[
 d<aA/e+Cc/f+abc/(ef)\le a+c+ac .
\]
Thus either \(d<2\), or \(d<3\) with \(a,c>1/2\). In either case the center has a prefix by the local bound. Moreover \(a+A+c+C>1\) by \(d\ge1\) and the displayed inequality. If all reverses are heavy, some deficit is below two by the row sums. Take that vertex as center. If every vertex below two has incident total \(a+A+c+C\le1\) in its own ordering, all row sums are nonpositive. So we can again take a center with a prefix and incident total greater than one.

Make its prefix positive and shift the starts for \(a,c\) to \(0,1\), respectively. The forward start for \(b\) is then zero. The reverse masks of excess \(A,C\) fill their sum over \([1,2m+1]\) by (4.17), since the lower bounds on the main fibers sum to more than one. Hence the mask of excess \(B\) is confined to \([0,m]\). Orientation against the forward mask of excess \(b\) gives \(B\le-1-b\). This already contradicts three heavy reverses. For exactly two, the entry after eliminating the center is \(B+ca/d<0\), and the corresponding diagonal is nonpositive by pair passage. This excludes strict failure. \(\square\)

### 4.8. Inverse theorem for the remaining heavy triangle

**Lemma 4.5.** Let \(X,Y,Z\) be the forward images in the triangle-period quotient in §4.7, a group \(G\) of order \(3m+2\). They have size \(m+1\) each and \(X+Y+Z=G\setminus\{0\}\). Either the progression hypothesis of Theorem 4.4 holds, or there is a cyclic quotient of order \(3u+1\), \(u\ge1\), with kernel order \(z=3m'+2>1\), where \(m=uz+m'\). After shifts with zero total, all three images have support \([0,u]\), fill every nonzero occupied fiber and have \(m'+1\) points in the zero fiber. The three residual sets sum to the kernel minus zero.

*Proof.* For \(m=0\) the assertion is immediate. Choose a subgroup \(K\) maximal by inclusion among those satisfying
\[
                  X+K\ne G,\qquad |X+K|-|K|\le m .
\]
The trivial subgroup is allowed. Write \(z=|K|,\ M=|G/K|=3u+t\) with \(t=1,2\), and \(X',Y',Z'\) for the projected sets. Counting gives \(|X'|=u+1\). Every nonempty set with proper expansion by \(X'\) has boundary at least \(u\), and every nontrivial subgroup with proper expansion has boundary strictly larger. Indeed a subgroup violating the latter claim would lift to a larger admissible subgroup, and a smaller boundary gives one by Kneser.

We record the consequence of the atom argument in §4.6 used twice below. If \(X'\) has an expansion witness of boundary \(u\) with size and exterior at least two, then \(X'\) is an interval in a cyclic generator coordinate. Choose a smallest such witness of size \(l\). Negating the exterior gives another witness, since its expansion misses the negatives of the original set and the boundary lower bound binds. Thus \(2l+u\le M\). For \(l\ge3\) the Sidon argument of §4.6 applies with \(X'\) in place of \(B\). Indeed intersecting translates with at least two common points coincide, the subgroup option is excluded by maximality, and in the proper generated subgroup case the conclusion of that argument is a subgroup with boundary at most \(u\), also excluded. In the generating case the second minimal witness has size at most \(u+1\), since \(X'\) itself is eligible. Its intersection estimate still holds as \(2(u+1)+l-1\le M\) (use \(l\le u\) for \(t=1\), \(l\le u+1\) for \(t=2\)). The two union counts give the same contradiction. For \(l=2\) a nonzero shift gains one point on \(X'\). There is one partial run along the shift cycles, all other cycles full or empty. A proper shift subgroup would have boundary at most \(u\) with proper expansion, since its order is at most \(M/2\) and \(u<M/2\). This proves the observation. For \(u=1\) even without a witness the two points of \(X'\) differ by a generator, by the same subgroup test.

If \(z=1\), use \(Y\) as witness since \(X+Y\) misses \(-Z\). The interval facts of §4.6 finish the claim. Suppose \(z>1\). Put
\[
 |Y'|=u+1+i,\quad |Z'|=u+1+j,\qquad
 \lambda=\frac{(3-t)z-1}{3z},\qquad i,j\ge0 .
\]
Measure fiber sizes in units of \(z\). The total holes on the three supports are respectively \(\lambda,\lambda+i,\lambda+j\).

Join \(y\in Y'\) to \(w\in Z'\) if \(x=-y-w\in X'\). This bipartite graph is nonempty since the projection of \(G\setminus\{0\}\) contains zero. On any edge, the two fiber masses sum to at most one and each is at most the holes at \(x\), by exclusion of a zero sum. Both supports have size at most \(2u+t\). Indeed if the first were larger, each vertex of the second would have two neighbors by intersection with \(-w-X'\). They give different \(x\)'s, so its fiber mass would be at most \(\lambda/2<1/3\), although the average over the entire quotient exceeds \(1/3\). Exchange sides as needed.

An independent set therefore has size at most \(2u+t\), also when meeting both sides by expanding its first side by \(X'\) and using the boundary lower bound. Hence there is a matching of size at least
\[
                         L=2-t+i+j .
\]
Indeed in a maximum matching start from unmatched left vertices and follow alternating paths, using unmatched edges forward and matched ones backward. No unmatched right vertex is reached. The unreached left and reached right vertices cover all edges with one vertex per matching edge, so their complement gives the assertion.


For \(t=2\), \(\lambda<1/3\). Every matched edge uses at least \(2-2\lambda\) holes against a total \(L+2\lambda\), so \(L<2\). Then at least one side has no extra support points and every fiber there has mass at least \(1-\lambda>\lambda\), impossible on any edge.

Thus \(t=1\) and \(u\ge1\). A matching of size \(L\) uses at least \(L\) holes against \(L+2\lambda-1\). Every unmatched fiber has mass at least \(2-2\lambda>\lambda\), so it is isolated. The masses on each matched edge sum to at least \(2-2\lambda>\lambda\). Its corresponding \(x\) has more than \(\lambda/2\) holes, hence is the same \(x_*\) on all matched edges. An additional edge from a matched left vertex would require another \(x\), with holes at least that left mass, while \(x_*\) has holes at least its original partner's mass. This exceeds the available \(\lambda\). The graph is exactly the matching.

Consequently \(Y'+Z'\) misses all negatives of \(X'\) except \(-x_*\), so \(|Y'|+|Z'|\le M\), giving \(i+j\le u-1\). Counting inside and outside \(-Z'\) gives
\[
 |X'+Y'|=M-|Z'|+L=|Y'|+u
\]
since the matched right vertices are exactly the hits there, and the expression already equals the boundary lower bound for this proper expansion. Likewise \(|X'+Z'|=|Z'|+u\). For \(u\ge2\) at least one exterior has size at least two, since \(\min(i,j)\le u-2\). Thus the observation gives an interval \(X'\), also for \(u=1\). Both proper expansions force intervals \(Y',Z'\) by successive unit growth. A sum of two intervals of sizes at least two with proper sum has unique representations only at its ends, which use different points of \(X'\). All hits in \(-Z'\) have unique representations with the same \(x_*\), since the graph is a matching. Thus \(L=1,\ i=j=0\).

Reverse the coordinate if necessary to make the unique hit the initial endpoint. Shifting the three exceptional residues to zero gives supports \([0,u]\) throughout, since \(-Z'\) consists of that endpoint and the entire exterior of \(X'+Y'\). Such shifts have zero total and lift by changing origins. Only the three zero residues contribute to the sum in \(K\). Their sets sum to \(K\setminus\{0\}\), an aperiodic set. Each has at least \((z+1)/3=m'+1\) points. Kneser forces equality throughout, proving fullness of all the other fibers. In the original group, restricting to the preimage of \(K\) consequently gives triangle sum equal to that preimage minus the original period subgroup. Indeed the original full triangle sum omitted exactly the period subgroup and only the three zero residues can contribute here. The restricted sum thus has the same full period, of order \(s\). \(\square\)

### 4.9. Descending at a heavy triangle

**Theorem 4.6.** At cutoff three every three-orbit action of a finite Abelian group passes.

**Proof.** By §4.6 and the terminal component test we need only a heavy triangle. Use (4.15) and the notation of §4.7. All entries and deficits here are in units of the period order \(s\) of the forward triangle sum. Initially make no comparison with the period of the reverse orientation. We first prove the local implication
\[
    d'<1\quad\Longrightarrow\quad A\le-2a                      \tag{4.20a}
\]
at either endpoint of a forward edge of excess \(a\) and reverse excess \(A\), for **every** such triangle. We argue by induction on group order. The progression case is the local bound of §4.7, which uses only that forward edge, its reverse and the internal mask there.

By §4.8 we can otherwise take a cyclic quotient of order \(3u+1\), \(u\ge1\), with kernel of size \(Z=zs\), \(z\ge2\). In this coordinate each forward support is \([0,u]\). Before the holes in the original masks, the nonzero prefix fibers are full and the zero fiber has size \((z+1)s/3\). Measure fiber masses in units of \(Z\). The total holes for the edge of excess \(a\) are \(\lambda=(1-a)/(3z)<1/6\), so each nonzero fiber has mass at least \(1-\lambda\) and the zero fiber at least \((z+a)/(3z)\).

**Local calculation at the quotient.** Assume
\[
   d'<3,\qquad d'<z+a,\qquad A>-2a.                            \tag{4.20b}
\]
In particular these hypotheses hold at a violation of (4.20a). Put \(\delta=d'/(3z)<1/2\). The internal mask at the endpoint has mass at least \(u-\delta\) outside the kernel by internal growth in the kernel. The reverse mask has total mass \(u+1/3+A/(3z)>u+2\lambda\), since \(z\ge2\). Let \(J\) be the support of the nonzero internal fibers, \(T\) the support of the reverse fibers, and use a star for fibers of mass greater than \(\lambda\). From the nonzero forward fibers, orientation and the forbidden three-step return give
\[
       T^*+(J\cup\{0\})\subseteq[0,2u],\qquad
                   T+J^*\subseteq[0,2u].                       \tag{4.20c}
\]
Indeed a starred fiber and a nonzero forward fiber already fill their sum fiber. Both starred supports are nonempty, since \(3u\lambda<u-\delta\) and \((3u+1)\lambda<u+2\lambda\).

Write \(|J|=u+j,\ |T|=u+1+k\) with \(j,k\ge0\). If \(j\ge1\), (4.20c) and the interval size bound of §4.6 force at least \(j+k\) unstarred fibers in \(T\) and \(j+k-1\) in \(J\). Thus
\[
 u-\delta\le u+1-k+(j+k-1)\lambda,\qquad
 u+2\lambda<u+1-j+(j+k)\lambda .
\]
The first implies \(k\le j\), because \(k\ge j+1\) would give \(1-k+(j+k-1)\lambda\le-j+2j\lambda<-1/2\). The second is now impossible by \(\lambda<1/6\). Consequently \(|J|=u\), all its fibers have mass at least \(1-\delta>1/2\), and \(J^*=J\). We obtain \(|T|\le u+2\) and \(|T^*|=u+1\), using the total mass bound and (4.20c).

Equality in the first interval comparison forces \(J\cup\{0\}\) to be \([0,u]\) or \([-u,0]\). Indeed for \(u\ge2\) use the interval equality of §4.6. Opposite nonzero internal residues are forbidden by the fiber masses, so zero is an endpoint. For \(u=1\) the order-two residue is similarly impossible. The negative prefix would give \(T^*=[u,2u]\) by (4.20c). But the zero forward fiber and the internal fiber at \(-u\) have masses totaling more than one by \(d'<z+a\), forbidding the reverse residue \(u\). Hence \(J=[1,u]\). The forward and internal masks together then fill all fibers over \([1,2u]\), using the same mass comparison at residue one. In particular \(T\subseteq[0,u]\). This last confinement holds for **every** reverse incident with this endpoint whose corresponding forward excess \(a'\) has \(d'<z+a'\), without a lower bound on that reverse.

Restricting to the kernel orbits of the shifted basepoints preserves freeness. All stabilizers lie in the kernel by invariance of the original triangle sum. The forward triangle sum in the restriction is exactly the old sum intersected with the kernel, because three residues in \([0,u]\) can sum to zero only when all are zero. It is the kernel minus the original period subgroup, so its period still has order \(s\). In the same units, any mask confined to \([0,u]\) has restricted signed entry **at least** its old one by (4.6), since at most \(uZ\) elements are lost. Thus a violation of (4.20a) would persist, with the forward triangle still heavy, the deficit no larger and both entries no smaller. This contradicts induction and proves the local implication.

**Game descent.** Now induct on group order for passage, choosing the orientation of larger period if both are heavy, as in §4.7. The progression case is settled there. For the other case suppose there is a positive strict witness. The game argument of §4.7 using (4.20a) gives all three deficits at least one and some heavy reverse.

With just one heavy reverse, say \(A\), both its endpoint deficits are below two by the same inequality \(de<\min(d,e)+1\). The local calculation therefore gives the positive internal prefix at both ends and confines all reverse masks. Also \(B,C>-1\) by the row combinations of §4.7. Thus each confined reverse has mass greater than \(u+1/3-1/(3z)\ge u+1/6\), so each of its \(u+1\) fibers exceeds \(1/6\). Adding the nonzero forward fibers of mass greater than \(5/6\) fills \([1,2u]\) on each pair. Hence every internal mask is also confined to \([0,u]\).

With exactly two heavy reverses, label them \(A,C\). As in §4.7,
\[
                    d<a+c+ac\le\min(3,z+a,z+c).
\]
With three heavy reverses, all six entries are at most one, so at a largest coordinate of the strict witness the corresponding deficit is below two. Take this as the center. In either case (4.20b) gives the positive internal prefix there and confines both incident reverses.

For a confined heavy reverse of excess \(A\), orientation limits its zero fiber to mass at most \((2z-a)/(3z)<2/3\). Its total mass exceeds \(u+1/3\), so its zero fiber exceeds \(1/3\) and each positive prefix fiber exceeds \(2/3\). Therefore the mutual pair sum fills \([1,2u]\), forcing both endpoint internal masks into \([0,u]\). Likewise the two confined heavy reverses fill this interval on addition, forcing the remaining reverse into \([0,u]\) by the reverse triangle.

Thus in all cases every mask is confined. Applying (4.6) to the entire game preserves strict failure on a smaller group, a contradiction. The induction for passage allows the chosen orientation to change at the next step. \(\square\)


</details>

<details>
<summary>DATG 84 · The uncapped structural part of the triangle calculation</summary>

In the notation of A.4, take $q\ge6$, $c=1$, $r+1\le t\le q-r-1$ or $t=q-1$, and $d_i<xs$ for some $i$. Write $H_0$ for the period of the forward triangle. The earlier §5.1 lower bound used at the end follows from (A3) once $t\le q/2$. At a tight outer quotient the entrywise comparison (4.6) applies before any capping, so in this report one invokes Theorem A on the smaller group. At the other endpoint one uses rule 1 of A.1.

### 5.2. A second period

Let \(K\) be the period of \(T+(q-3)F_i\), \(k=|K|/s\), \(n/|K|=qm'+t'\) with the usual remainder. In the quotient by \(K\), write \(C\) for the image of \(T\) and \(B\) for the nonzero part of the image of \(F_i\). The full sum is aperiodic in this quotient and misses zero. Therefore by Kneser
\[
           qm'+t'-1\ge |C|+(q-3)|B|,\qquad |C|\ge3m'+1.       \tag{5.3}
\]
In particular \(|B|\le m'+1\), with equality possible only at \(t'=q-1\). Call the number of missing elements of \(A_i\) over the nonzero occupied fibers \(f\). Internal growth in \(K\) gives
\[
              d_i\ge (q(m'-|B|)+t'-1)ks+qf.                   \tag{5.4}
\]
If \(|B|=m'+1\), some occupied fiber has at most half its points. Otherwise \(B\) would be free through \(q\) by lifting two terms, contradicting single-orbit growth. Hence \(d_i\ge(q/2-2)ks\). This suffices if \(t=q-1\) or \(k\ge3\), since \(3(q/2-2)\ge q-r-1\) for \(q\ge6\). At \(k=2\) the remainder is \(t=q-2\), outside the range under consideration. With \(k=1\) this branch already has \(t=q-1\).

Thus \(|B|=m'\) by (5.4), \(t'\ge2\) by (5.3), and
\[
      k(t'-1)<q-t,\qquad kt'=qu+t,\qquad m=km'+u .             \tag{5.5}
\]
Here \(u\ge0\). If \(u\ge1\) then \(k>2t\), whereas \(k<q-t\le2t\). Thus \(u=0\), and the case \(t=q-1\) is impossible. Also \(f<s\). Each occupied nonzero fiber misses fewer than half its points. For \(k=1\) use \(f<(q-2t+1)s/q\), and otherwise use \(f<s\). The set \(B\) is free through \(q\), and a mixed return with a \(C\)-letter and a nonzero \(B\)-letter is impossible through cost \(q\), since each occupied \(C\)-fiber contains at least \(s\) representatives and \(f<s\).

We claim \(A_i\cap K\subseteq H_0\). Otherwise \(k\ge2\), so \(t'\le r\), and the images of these internal labels in \(K/H_0\) generate a subgroup of order \(d\ge2\). A point of \(C\) in a subgroup of order \(z\) with \(kz\le t\) is impossible. Indeed in the lift of order \(w=kz\) modulo \(H_0\), some positive multiple of a representative of the point, with multiplier at most \(w/d\), belongs to the generated subgroup. Complete it using at most \(d-1\) internal steps by a shortest path. The cost is at most \(3w/d+d-1\), which by convexity is at most \(\max(3w/2+1,w+2)\). If \(w\) is odd take \(d\ge3\) and use just \(w+2\). For even \(w\) use \(w\le2r-2\) if \(e=0\), \(w\le2r\) otherwise. In all cases the cost is at most \(q\). The return lifts because of the full \(H_0\)-fibers of \(T\).

But the small-defect lemma of P79 §4.2 applied to \(B\) forces such a point. At a tight prefix quotient of order \(qv+1\), completing with one through \(q-3\) prefix steps confines \(C\) to \([0,3v]\). In the kernel at least three times the remaining degree plus one points remain by (5.3). Iterate. At an empty bottom the subgroup order is \(t'\). At a nonempty bottom of cyclic order \(qv+c_0\) with kernel order \(z\), \(zc_0=t'\), completion gives the range \([0,3v+c_0-1]\). For a residue \(3v+a\), \(1\le a<c_0\), take \(j=\lceil c_0/a\rceil\). Then
\[
              1\le qv+c_0-j(3v+a)\le(q-3j)v .
\]
Indeed \(q\ge3c_0+1\) since \(kt'=t\le q-r-1\) and \(k\ge2\), and \(j\le c_0-a+1\). The resulting forbidden mixed return uses a positive number of prefix steps. Thus the required count forces a point in the kernel with \(kz\le t\), proving the claim.

It follows that the nonzero image \(B_0\) of \(F_i\) modulo \(H_0\) has exactly \(m=km'\) points. All nonzero occupied \(K\)-fibers meet every constituent \(H_0\)-fiber since \(f<s\). Now
\[
 d_i\ge(t-1)s+qf,\qquad r+1\le t\le\lfloor q/2\rfloor .         \tag{5.6}
\]
The upper bound follows from \(d_i<xs\). All occupied nonzero \(H_0\)-fibers are more than half full since \(f<(q-2t+1)s/q\), so \(B_0\) is free through \(q\).

### 5.3. The triangle forces the reverse directions

Use the P79 small-defect lemma on \(B_0\). It also holds at even \(q\) and remainder \(q/2\). In its proof the doubling argument needs only remainder minus one strictly below \(\lfloor q/2\rfloor\). The deficient-subgroup step uses remainder smaller than the subgroup order (at least \(q+1\)) and remainder minus one below \(q\). The two-point and exterior arguments are unchanged, and every induction remainder is either one or at most the original remainder.

At any tight outer quotient of order \(qu+1\), the projected triangle sum lies in \([0,3u]\) by completion with \(F_i\). Each forward image has at least \(u+1\) points by heaviness. They are intervals of length \(u+1\), with starts summing to zero, by taking linear spans as in §4.2 (\(6u<qu+1\)). Shift origins to set all starts to zero. Every projected triangle residue is now available. To test an internal letter at any color, use a triangle and up to \(q-4\) internal steps at \(i\). Their residues cover \([0,(q-1)u]\), and every positive residue lifts to a full fiber. Indeed it can use at least one positive prefix step, whose fiber is full modulo \(H_0\) in this layer, and \(T\) fills each occupied \(H_0\)-fiber. Thus internal labels project into \([0,u]\). Replacing the letter by a pair and using \(q-5\) internal steps gives pair residues in \([0,2u]\), hence every reverse mask lies over \([0,u]\). Stabilizers project trivially by the forward intervals. Restrict to the kernel as in (4.6). The forward triangle remains heavy, and the domination persists after capping reverse entries at zero. Induction on the uncapped game proves the result in this case.

If the small-defect bottom has nonempty prefix and kernel order \(z>1\) with \(zc_0=t\), the case \(c_0=1\) was just treated. Otherwise \(c_0\le q/4\) and the bottom completion calculation of §5.2 applies. It forces a triangle point in the kernel, impossible by repeating it at cost at most \(3z\le3t/2\le q\).

At a cyclic bottom of order \(N=qm+t\), \(m>0\), we have \(B_0=[1,m]\). Denote the triangle image by \(R\). Then \(R\subseteq[1,3m+t-1]\). For \(3m+a\) with \(2\le a<t\) take \(j=\lceil t/a\rceil\). Except when \((q,t,a)=(6,3,2)\), one has \(3j+a-1\le q\). Indeed \(a+2+3(t-1)/a\) bounds the left side, is convex in \(a\), and at the endpoints is at most \(2t\) for \(t\ge5\). At \(t=3,4\) the respective maxima are seven and eight. Hence \(0\le N-j(3m+a)\le(q-3j)m\), impossible by completion.

At \(q=6,t=3\) the enclosing interval \([1,3m+2]\) has span strictly less than \(N/2\). Thus the three summands can be read in integer coordinates with additive spans. To see this, fix one tuple and lift its sum to the interval. Changes of each coordinate have unique signed differences of magnitude less than \(N/2\), independent of the other entries. Add those differences successively. The integer sumset has the minimum size \(3m+1\) for three sets of size \(m+1\). Hence the summands are progressions of common step. Indeed, for each pair there is equality in the integer sum bound, since increasing paths across a rectangular array of sums already attain that bound, including for the final addition. Two paths interchanging adjacent horizontal and vertical moves must list the same ordered values. This equates every consecutive difference of one summand with every consecutive difference of the other. The step must be one since the available span is \(3m+1\). The initial point of the sum cannot be two since that would include both \(3m+1\) and its negative \(3m+2\), contrary to two triangle steps.

Thus in all cases \(R=[1,3m+1]\) by size. The forward images are intervals of length \(m+1\) by the same span argument.

Each pair residue is in \([0,2m+t-2]\) by completing with \(R\) and \(q-5\) internal steps. Suppose it is \(2m+a\), \(1\le a\le t-2\). For \(j=\lceil(t-1)/a\rceil\) we have
\[
        1\le N-j(2m+a)\le(q-2j)m+1
        \quad\text{if}\quad q-2j\ge3,\quad q-2j\ge a-1 .       \tag{5.7}
\]
These are all reachable with one triangle and internal steps. For \(a\ge2\) both conditions hold by \(j\le(t-2)/a+1\) and \(2j+a-1\le2t\) (convexity as above). At \(a=1\) the only exception is \(q=2t\). In this case every occupied forward fiber is more than half full by heaviness. The pair fiber over \(2m+1\), if present, is likewise more than half full. Taking \(t\) copies returns in \(q\) steps. Thus every pair image is contained in \([0,2m]\).

At the empty bottom \(m=0\), the single triangle point has order greater than \(q/3\), hence generates the group of order \(t\le q/2\). Take it as one. If a pair residue \(a\in[1,t-1]\) occurs, write \(j=\lfloor(t-1)/a\rfloor\), \(f'=t-ja\in[1,a]\). Using \(j\) pairs and \(f'\) triangles costs at most \(2t+1\) since \(2t+1-2j-3f'=2j(a-1)+1-f'\ge0\). Equality needs \(a=1\), and when \(q=2t\) this is excluded by the same half-full argument. Thus all pair residues are zero.

Finally an interval of length \(m+1\) with start \(w\) on a forward arrow confines the opposite image to \(-w+[0,m]\) by the pair bound. Orientation on the two start fibers saves one entire fiber in the sum of the two sizes. Thus **each** unordered pair total in group units is at most \((q-2t)s\le rs\), even before capping. Every deficit is at least \(rs\) by §5.1. Apply A.1, rule 1 in group units. This proves the required structural implication. \(\square\)


</details>

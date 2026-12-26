# DATG 99 · Shell growth, signed matrix certificates and mixed returns

## Results and conventions

Fix an integer $q\ge2$. A graph here is finite, nonempty and simple. A module is a subset whose members have identical incidences in both directions to every outside vertex. A graph is prime if every proper module has size at most one. Write $\mathrm{QFree}(p)$ for absence of directed cycles of length at most $p$, including loops and digons. This excludes positive closed walks of those lengths by taking a shortest closed subwalk. Adjacency $A$ has tails indexing rows. Write $n$ for the order, $M=I+qA$, $J=\mathbf1\mathbf1^\top$, and
$$
 v_q(G)=\max_{w\ge0,\ \mathbf1^\top w=1}\min_x (Mw)_x .
 \tag{1}
$$
Passage means $v_q\le1$. Any probability $p$ with $M^\top p\le\mathbf1$ proves passage by pairing. Conversely the convex hull of the pure rows must intersect the downward box with upper corner $\mathbf1$ if the game passes. Otherwise a separating normal is nonnegative by downward unboundedness and normalizing it gives a strict column witness. The same argument at any threshold gives finite minimax. Uniform column play on a passing graph gives $n\ge1+q\delta^+$.

* **B.** The infimum over all orders of the bare optimum minus one tends to **zero**. The lower bound also works at mask parameter $q$ on $\mathrm{QFree}(q)$, giving a uniform approximation to Gate 2 with zero PSD term. For $q\ge10^7$ it gives $n>(q-6)\delta^+$ there. The bounds leave strict bare closure open.
* **D.** We prove Gate 2 on cyclic layers with general internal laws and incomplete joins. Parity affects the exact optimum on regular examples. A signed penalty improves the optimum strictly on an infinite family of strong prime graphs. A separate transport test permits branching and overlaps.
* **Q.** A rooted expansion test for the union of short returns closes symmetric two-cell games with arbitrary sizes under an explicit boundary hypothesis. On three equal cells, expansion of the heavy blocks forces a common degree in a heavy triangle. This gives a residue range, an endpoint obstruction and higher-dimensional determinant tests. Even with any prescribed rational proportions of the cell sizes, the unrestricted symmetric problem remains equivalent to regular CH for $2\le l\le q-1$.
* **C.** A forward semidefinite test and a backward covariance test give explicit dual laws with exact positive equality. Two families separate the tests in both directions for each cutoff, even against arbitrary laws on the opposite walk profiles.

Symbols local to one part are reset in the next. Decimals in proofs denote exact rationals. The [verifier](verify_astra_datg99.py) uses integers and rational arithmetic. The proofs are mathematical, without a new Lean formalization.

## B. An unconditional limit for the bare optimum

### B.1. The two parameters and the result

Use $p=q$ or $q+1$ on $\mathrm{QFree}(p)$. Write $j=\lfloor p/2\rfloor,\ r=\lceil p/2\rceil$. The raw bare mask is the Boolean union of forward distance at most $r$ and reverse distance at most $j$, including equality. Write $\Omega_p$ for its average with its transpose. For clarity, the symbol $B_p(q)$ below refers to the infimum over graphs, while a ball $B_i$ later carries no argument. Define
$$
 c_p(G)=\max\{c:Q\ge0,\ Q\mathbf1=c\mathbf1,\ QM+M^\top Q^\top\le2\Omega_p\},
 \qquad B_p(q)=\inf_G c_p(G),                                      \tag{B1}
$$
over sinkless graphs in this class. Ordinary inequalities are entrywise. The coefficient of adjacency is always **$q$**. Since $M\ge I$, feasibility bounds each entry of $Q$ by two. Compactness gives the maximum. Adding both common-neighbor tests and permitting a PSD term at $p=q$ gives Gate 2.

**Theorem B.1.** Each row below applies from its stated cutoff. Put
$$
 b=a-1/N,\qquad L_p(q)=\frac{pb+1}{q}.
 \tag{B2}
$$

| Lower cutoff | $N$ | $a$ |
|---:|---:|---:|
| $1000$ | $\lfloor q/12\rfloor$ | $1-8/q$ |
| $10^7$ | $\lfloor167q/1000\rfloor$ | $1-1/q-1000/q^2$ |

Then
$$
 \begin{aligned}
 &B_p(q)\ge L_p(q),\qquad B_q(q)\le1,\\
 &B_{q+1}(q)\le 1+\frac{2-(-1/q)^{\lfloor(q+1)/2\rfloor}
                         -(-1/q)^{\lceil(q+1)/2\rceil}}{(q+1)^2}.
 \end{aligned}                                                     \tag{B3}
$$
The upper bounds hold at every cutoff. Also $B_p(q)\ge1/2$ for every $q\ge2$, and $B_3(2)=5/4$. In particular
$$
 \lim_{q\to\infty}(B_{q+1}(q)-1)=0,\qquad
 1-\frac{1000}{167}\le\liminf_{q\to\infty}q(B_{q+1}(q)-1)
 \le\limsup_{q\to\infty}q(B_{q+1}(q)-1)\le0 .                       \tag{B4}
$$
For $B_q(q)$ the same conclusions hold with left endpoint $-1000/167$. These limits concern the **worst case over orders**. On $\mathrm{QFree}(q)$ the infimum of the full Gate 2 optimum has the same limit one and the same bounds on the rescaled difference as $B_q(q)$, since the directed $(q+1)$-cycle still gives the upper bound one.

The starting point is [V96 `5–7](../astra_w2_1_master_dnn_signed_contrasts_allq/report.md). We use [V104's consecutive cuts](../astra_w3_4_master_dnn_dense_tt_and_bare_allq/report.md) and the long returns of [Wave 5 slot 4](../astra_w5_4_allq_bare_omega_and_cyclic_out_master_dnn/report.md). The latter already reports unrestricted strictness through $14$. None of those finite certificates is needed here. The new step is to obtain linear growth for an initial fraction of the radius and then count all pairs of earlier shells to continue to the full radius. A second application controls the losses at the initial cuts more closely.

### B.2. Reduction and upper witnesses

For weights $x\ge0$ and root $o$, let $S_i$ be the exact positive distance shells, $B_i=\bigcup_{l=1}^i S_l$, $s_i=x(S_i)$, $z_i=x(B_i)$, $z_0=0$. Use $F_o=x_o+z_j+z_r$. The two off-diagonal alternatives of each mask entry are disjoint by girth. For a symmetric entrywise nonnegative matrix $Y$,
$$
 \langle\Omega_p,Y\rangle=\sum_o F_o(Y_{o,:}),\qquad
 c_p(G)\ge c\quad\Longleftrightarrow\quad
 \langle\Omega_p,Y\rangle\ge c\sum_o\min_v (M Y_{o,:}^\top)_v
 \quad\text{for every such }Y .                                    \tag{B5}
$$
Interchange endpoints in the backward count for the identity. For $c\ge0$, the set of symmetric parts of $QM$ at fixed row sums $c$ is compact convex. Adding the closed cone of symmetric nonnegative matrices gives a closed convex set. If the mask is outside, the direction from the mask to its nearest point in that set strictly separates it, by differentiating squared distance along segments. This direction is nonnegative by closure under positive increments. Minimizing the pairing separately in each row gives the right hand side of (B5). The forward implication follows by pairing. Feasibility at a larger level gives feasibility at $c$ by scaling.

Hence a local estimate $F_o\ge cq$ for a nonsink with scores at least $q$ at depths $<r$ proves the LP bound, by scaling each row with positive minimum. We can move $x_o/q$ to one successor and set $x_o=0$. No other demanded vertex points to the root, the root score is preserved, and the cost cannot rise. An open-radius estimate $z_l\ge f_l$ at a zero center gives $x_o+2z_l\ge2f_l$ at a nonsink before transfer. At a sink this last implication holds whenever $2f_l\le q$.

On the directed cycle of length $q+1$ unit weights have score $q+1$ and the bare $p=q$ mask is full. Pairing and constant uniform rows give value one, also with the twin mask and PSD penalty by (D2).

For $p=q+1$, use a path $o,v_1,\ldots,v_r,H_0,\ldots,H_{2q+1},o$ closed at $o$. From each of the last $r$ vertices of the $H$-segment add an arc to $H_0$. Any cycle using such an arc goes from $H_0$ at least to $H_{2q+2-r}$ before closing, so every cycle is longer than $p$. Give the center weight zero and put $x_{v_i}=\alpha_i=(1-(-1/q)^i)/(q+1)$. Give the last $r$ vertices of the segment weight zero and all other $H$'s weight one. Every score is at least one by $\alpha_{i-1}+q\alpha_i=1$, with $\alpha_0=0$, and by the extra exits. The symmetric matrix $Y=e_o x^\top+x e_o^\top$ has denominator in (B5) at least one and cost $\sum_{i\le j}\alpha_i+\sum_{i\le r}\alpha_i$, since the backward radii see only zeros. Summing the geometric series gives (B3). This upper witness has a zero diagonal and positive off-diagonal entries, so it is ineligible as a DNN dual.

For $q=2$, any oriented induced subgraph with scores at least $D>0$ has mass at least $D$, by $x^\top Mx\le(\sum x)^2$. At a transferred center $s_1\ge1$. Inside $S_1$ scores are at least $2-2s_2$, so $s_1+2s_2\ge2$. Hence $F_o=2s_1+s_2\ge5/2$, proving the claimed exact value at $p=3$.

### B.3. A uniform preliminary estimate

For the lower argument only $\mathrm{QFree}(q)$ is needed until the final application of (B5). Put $\ell=\lfloor q/2\rfloor$. With floor $q$ through depths $<\ell$, we claim
$$
 x_o+2z_\ell\ge\gamma q,\qquad
 \gamma=\tfrac12\quad(q\ge2),\quad
 \gamma=\tfrac23\quad(q\ge1000).                                  \tag{B6}
$$
These are alternative bounds. Whenever local floors are required through depth $<t$, after transfer
$$
 z_i\ge \gamma q\{1-(1-1/(\gamma q))^i\}\quad(1\le i\le t\le q-1).
 \tag{B7}
$$
The corresponding closed ball has at least the displayed mass even before transfer and at a sink.

Indeed induct on graph order for (B6). At a sink the assertion holds. In any smaller nonempty graph of global floor $D>0$, summing the local assertion against the weights gives total mass at least $\gamma D$. In this sum an unordered pair contributes at most twice its product since reach in both directions through $\ell$ is impossible. The same upper bound by squared mass holds within any subset, even allowing paths outside it. At a transferred nonsink $s_1\ge1$, and inside the nonempty proper set $B_i$ the floor is at least $q(1-s_{i+1})$ whenever the demands extend that far. All exits go to the next shell, as a return to the root is excluded. Thus
$$
 s_{i+1}\ge1-z_i/(\gamma q).                                       \tag{B8}
$$
Iteration gives (B7). To finish (B6) it suffices that $(1-1/(\gamma q))^\ell\le1/2$. For $\gamma=1/2$, use $(1-x)^{-\ell}\ge1+\ell x/(1-x)$ with $x=2/q<1$, treating $x=1$ directly. For $\gamma=2/3$, use $(1-x)^{-n}\ge1+nx+n(n-1)x^2/2$ with $x=3/(2q)$. The lower bounds $n/q\ge.499,(n-1)/q\ge.498$ give a number greater than two. This proves the induction with the sink as base. With $n=\lfloor q/4\rfloor$ the fractions $.249,.248$ give more than $10/7$, so for this shorter radius
$$
 x_o+2z_n\ge 2q/5,\qquad x_o+z_n\ge q/5 .                            \tag{B9}
$$
Both follow by transfer, with sinks checked directly. The global consequence of (B6) now proves (B8) for every eligible local horizon.

### B.4. The cut inequalities

From now on $q\ge1000$. Suppose a center of weight zero has floor $q$ up to depths $<t$, with $t\le\lceil(q+1)/2\rceil$. For $1\le i<t$ write
$$
 L=S_i,\quad P=B_{i-1},\quad T=S_{i-1},\quad E=B_{i-2},\quad
 V=s_i,\ Z=s_{i-1},\ X=z_{i-1},\quad
 m=q(1-V),\quad d=q(1-s_{i+1}),\quad p_i=(V-1)_+ .
$$
Nonpositive shell and prefix indices here denote empty sets, with associated quantities zero. Inside $B_i$ all vertices of $P$ have floor $q$ and those in $L$ have floor $d$. For $a\in P$ let $H_n(a)$ be the mass of centers in $L$ reaching $a$ by time $n$ within $B_i$. Put
$$
 R_i=2\sum_{a\in P}x_a H_\ell(a),\quad J_i=2\sum_{a\in T}x_a H_\ell(a),
 \quad A_i=x\{b\in L:b\text{ reaches }E\text{ by }\ell\text{ within }B_i\}.
$$
In particular $R_1=J_1=A_1=A_2=0$. We use $A_i$ for a mass only in part B. For any valid constant $\gamma$ of (B6), if $X\le c q$, then
$$
 \begin{aligned}
 \gamma Vd&\le V^2+R_i,&
 \gamma(V-A_i)d&\le V^2+J_i,\\
 R_i/q&\le 2c^2/\gamma+2c p_i,&
 J_i&\le 2(Z^2+R_{i-1})/(\gamma q)+2Zp_i .                         \tag{B10}
 \end{aligned}
$$
For the first line sum (B6) over $L$ in $B_i$ with weights $x_b$, counting pairs within $L$ by $V^2$. For the second inequality restrict to centers not reaching $E$ by $\ell$, and work in $L\cup T$. No score required there loses an exit to $E$. Enlarge the paths for the upper count. Nonpositive floors give trivial inequalities.

For the second line, a vertex at distance $<u$ from $a$ within $P$ has floor there at least
$$
                         m+qH_{q-u}(a).                            \tag{B11}
$$
An exit to one of those counted vertices would close a walk of length at most $q$. At $u=\ell$ use $H_\ell$ in place of $H_{q-u}$. Sum (B6) in $P$ with these individual floors over $P$, respectively over $T$. The upper counts are $X^2$ and $Z^2+R_{i-1}$, since $P=B_{i-1}$. Now $m\ge-qp_i$ gives (B10).

For a shorter length $1\le u\le\ell$ set $v=q-\ell-u>0$, taking $v\le\ell$. Suppose every local floor $q$ at horizon $u$ implies $x_o+2z_u\ge\lambda q$, and every such floor at horizon $v$ gives closed mass at least $\mu q$. If $x(E)\le c q$, put $C=1-c/\mu>0$. Then
$$
 \begin{aligned}
 C A_i &\le (Z^2+R_{i-1})/(\lambda q)+Z p_i,\\
 (C-A_{i-1}) A_i &\le (Z^2+J_{i-1})/(\lambda q)+Z p_i,\\
 J_i &\le 2V A_{i-1}+2(Z^2+J_{i-1})/(\gamma q)+2Zp_i .             \tag{B12}
 \end{aligned}
$$
Indeed, any $b$ counted in $A_i$ reaches mass at least $C$ in $T$ by time $q-u$ in $B_i$. Start from an endpoint in $E$ reached by time $\ell$. If $b$ reaches mass $W$ in $T$ by $q-u$, all lost exits from $E$ within the next $v$ steps lead into that mass. Thus the closed ball in $E$ costs at least $\mu q(1-W)$ when $W<1$. This proves $W\ge C$. In particular $C$ is an absolute mass in the floor-$q$ normalization.

Use (B11) at horizon $u$ for centers in $T$, sum the two-radius estimate there, then interchange $a,b$. The gain from $H_{q-u}$ counts at least $C A_i$, proving the first line. For the next line discard centers of $T$ counted by $A_{i-1}$. Work within $T\cup S_{i-2}$ in $P$. No required score loses an exit deeper back, since that would reach $B_{i-3}$ within $\ell$ in $P$. The upper count is now $Z^2+J_{i-1}$, and the discarded mass costs at most $A_{i-1}$ per $b$. The last line follows by the same restriction at horizon $\ell$, bounding the discarded part of $J_i$ by $2V A_{i-1}$. The empty initial sets give the same inequalities directly.

### B.5. Continuing a short estimate by convolution

**Lemma B.2.** Suppose every transferred root with local floor $q$ through depths $<t$ has $z_t\ge at$ for $1\le t\le N$, with $0<a\le1$, $b=a-1/N\ge1/2$. Define
$$
 f_0=0,\qquad f_i=b i+g_i,\qquad
 g_i=\begin{cases}i/N & i\le N,\\1/2 & i>N.\end{cases}             \tag{B13}
$$
Then $z_t\ge f_t$ through $t=\lceil(q+1)/2\rceil$ at the corresponding local floors.

**Proof.** The sequence $f_i$ is nondecreasing, including the transition. Induct on $t>N$. From each center in $S_i$, $1\le i<t$, take both open radii equal to $t-i$ and count its own weight once. All demands for this horizon hold. Every endpoint belongs to $B_t$, since a return to the original center is forbidden. We have $t-i\le\ell$, so the cost is at least $2f_{t-i}$ by transfer, also at a sink since $2f_{t-i}\le q$. No pair contributes in both directions. Summing and then using $z_i\ge f_i$ for $i<t$ by summation by parts gives
$$
 z_t^2\ge2\sum_{i=1}^{t-1}s_i f_{t-i}
       \ge2\sum_{i=1}^{t-1}(f_i-f_{i-1})f_{t-i}.                  \tag{B14}
$$
This step needs no individual lower bounds on the new shell increments. Since $\sum_{i=1}^{t-1}g_i=t/2$, the last expression minus $f_t^2$ equals
$$
 b(1-b)t-\tfrac14+2\sum_{i=1}^{t-1}(g_i-g_{i-1})g_{t-i}.           \tag{B15}
$$
The sum is nonnegative. The first $N$ increments total one, with each partner $g_{t-i}\ge g_{t-N-1}/2$ since the only drop is from one to a half. The only negative increment is $-1/2$ at $N+1$, and its partner is zero if $t=N+1$. Finally $(1-b)t\ge t/N>1$, so the surplus is positive. This proves the lemma. $\square$

Applying the lemma at $j,r>N$ gives $F_o\ge pb+1$ at a nonsink, and hence (B2) via (B5). It remains to prove the two initial estimates.

### B.6. First pass

Let $q\ge1000$, $t\le\lfloor q/12\rfloor$. We may assume $z_t\le q/12$, since otherwise the bound holds. In (B10) use $c=1/12,\gamma=2/3$. By (B8) every shell under consideration has mass at least $7/8$. In (B12) take $u=\lfloor q/4\rfloor$, $v\ge u$, so (B9) gives $\lambda=2/5,\mu=1/5,C=7/12$.

Call a cut $i<t$ ordinary here if $p_i,p_{i-1}\le.15$. On such a cut $V,Z\le1.15$, and (B10) gives $R_{i-1}/q\le11/240$, also valid initially. Thus
$$
 \begin{aligned}
 J_i&\le3(1.15^2/1000+11/240)+2(1.15)(.15)<.49,\\
 A_i&\le (12/7)\big[(5/2)(1.15^2/1000+11/240)+1.15(.15)\big]<.51 .
 \end{aligned}
$$
By (B10), $d\le(1.15^2+.49)/[(2/3)(7/8-.51)]<8$. On every exceptional cut use the first inequality of (B10) instead, obtaining
$$
 (1-s_{i+1})_+
 \le \tfrac32\left[(1+p_i)/1000+\tfrac87(1/48+p_i/6)\right]
 \le .038+.288p_i .                                                \tag{B16}
$$
Every exceptional cut has $p_i+p_{i-1}>.15$. Thus the sum of these exceptional losses is at most $(.288+2(.038)/.15)\sum_{l\le t}p_l$, with coefficient below one. As $s_1\ge1$, adding the increments proves $z_t\ge(1-8/q)t$.

Lemma B.2 now gives the first row of Theorem B.1. In particular it strengthens (B6) for $q\ge1000$ to $\gamma=1-22/q$. Indeed $1/\lfloor q/12\rfloor\le13/q$, $b\ge1-21/q$ and $2f_\ell\ge (q-1)b+1$. The same global summation gives (B8) with this strengthened $\gamma$. At every radius $w\le\ell$, the two-radius cost is at least $2bw$ and the closed mass at least $bw$, by (B13) and transfer.

### B.7. Second pass and the additive consequence

Now $q\ge10^7$. Take $c=.167,\ t\le\lfloor cq\rfloor$, again assuming $z_t\le cq$. Use $\gamma=1-22/q\ge.999$. All the shell masses are at least $.832$ by (B8). With $u=\lfloor q/5\rfloor$, $v=q-\ell-u$, the last paragraph gives $\lambda=.398,\mu=.299$, so we may weaken $C$ to $.441$. Write $D_i=(1-s_{i+1})_+$. By (B10),
$$
 R_i/q\le .056+.334p_i,\qquad
 D_i\le\gamma^{-1}\left[(1+p_i)/q+(.056+.334p_i)/.832\right]
 \le .068+.403p_i.                                                \tag{B17}
$$
For cuts with $p_i+p_{i-1}>1/4$ charge the last bound. Their aggregate cost is at most
$(8(.068)+.403)\sum_l p_l=.947\sum_l p_l$.

On the other cuts $V,Z\le1.25$, and (B12) gives
$$
 .441 A_i\le .141+.84p_{i-1}+(1+p_{i-1})p_i.                        \tag{B18}
$$
Indeed $(1.25^2/10^7+.056)/.398<.141$, $.334/.398<.84$. If $p_i=0$, then $.441(V-A_i)\ge.441(.832)-.141-.84/4>.015$. Otherwise $V=1+p_i$ and
$.441(V-A_i)\ge.300-.84p_{i-1}-(.559+p_{i-1})p_i\ge.090$.
Thus $V-A_i>.034$. Also
$$
 J_i\le 2(1.25^2/10^7+.056+.334/4)/.999+2(1.25)/4<.91 .
$$
By (B10) we obtain $qD_i\le100$.

It remains to improve this constant on cuts without a nearby large positive increment. Put $P_i^*=\sum_{k=0}^3p_{i-k}$. We claim on all cuts with $p_i+p_{i-1}\le1/4$ that
$$
                     qD_i\le1+1000/q+100000P_i^*.                   \tag{B19}
$$
For $P_i^*\ge.001$ we are done. Otherwise apply (B18) at $i-2$ to get $A_{i-2}<.325$, taking zero at absent indices. For $l=i-1,i$ in turn, (B12) gives
$$
 A_l\le\frac{3(1.001)^2/(.398q)+1.001p_l}{.441-.325}
       \le100/q+10p_l<.325.
$$
Here $J_{l-1}\le2s_{l-1}s_{l-2}$ by definition. The last line of (B12) therefore gives
$J_i\le210/q+23P_i^*$, using
$2(1.001)(100/q+10p_{i-1})+6(1.001)^2/(\gamma q)+2(1.001)p_i$.
In particular $V-A_i>.82$. By (B10),
$$
 qD_i\le \gamma^{-1}\left[V+\frac{V A_i+J_i}{V-A_i}\right]
 \le(1+23/q)\left[1+P_i^*+
       \frac{1.001(100/q+10P_i^*)+210/q+23P_i^*}{.82}\right],
$$
which implies (B19). These estimates also cover the initial cuts by the zero convention.

Summing (B19) and the exceptional charge, the coefficient of $\sum p_l$ in the losses is at most $.947+400000/q<1$. Subtracting the losses from the positive increments gives
$$
 z_t\ge t-(t-1)(1+1000/q)/q\ge at .
$$
This proves the second row by Lemma B.2. Together with the upper witnesses this proves Theorem B.1 and (B4), using $q/\lfloor.167q\rfloor\to1000/167$.

**Corollary B.3.** Every $\mathrm{QFree}(q)$ graph with $q\ge10^7$ and minimum outdegree $D$ has $n>(q-6)D$. Indeed $D=0$ is immediate. Otherwise pairing (B1) with $J$ shows $n\ge(1+qD)L_q(q)$, since each row sum of $M$ is at least $1+qD$. Now
$$
 q(1-L_q(q))=\frac{q}{\lfloor.167q\rfloor}+\frac{1000}{q}
 \le\frac1{.167-10^{-7}}+10^{-4}<6 .                              \tag{B20}
$$
For example a sinkless graph of girth $g\ge10^7+1$ consequently satisfies $g\le\lceil n/D\rceil+6$ by taking $q=g-1$. No outside girth bound enters this derivation.

### B.8. What the continuation loses

For prescribed linearly growing thresholds $f_i=a i$ all the way, the last sum in (B14) is $a^2t(t-1)$, short of $f_t^2$ by $a^2t$. Thus continuing the linear estimate by that comparison alone cannot keep its slope. This is a loss in a scalar inference. It supplies no graph violating (B1).

There is a precise test with no loss from continuing the initial interval. With full horizon $r$ and $x_o=0$, set $\epsilon_i=s_{i-1}+q s_i-q$, $s_0=0$, and define $w_{r+1}=0,\ w_i=([i\le j]+1-w_{i+1})/q$ backwards. Then
$$
 F_o=q(1+\Delta_q)+\sum_{i=1}^r w_i\epsilon_i,\qquad
 \Delta_q=\frac{2-(-1/q)^j-(-1/q)^r}{(q+1)^2},\quad p=q+1.          \tag{B21}
$$
Indeed the zero-error sequence is $q\alpha_i$ from B.2. Subtract it and collect the coefficients of each $s_i-q\alpha_i$ in the weighted error sum. In particular an aggregate error greater than $-q\Delta_q$ suffices for strictness at that center. If this holds for every such local row in a fixed sinkless graph, each minimum at floor $q$ is attained after clipping weights at $q$, which preserves the demands. Taking the minimum over the finitely many centers in (B5) gives strict LP closure on that graph. This is the sign question left open by (B4).

## D. Gate 2 and a sharp density transition on cyclic layers and a general transport test

### The exact gate

In this checkout [Capstone.lean](../../../LeanCH/DATG/Capstone.lean) imports
[MasterDNNAndPureLinearCH3.lean](../../../LeanCH/DATG/MasterDNNAndPureLinearCH3.lean).
The predicates are `HasMasterDNNCert` and `MasterDNNHolds`. This checkout has no
`MasterDNNAndLinearRamp.lean`. The Boolean mask is
[`omegaTwin`](../../../LeanCH/DATG/TwinCompletedBHGAndRegularHubs.lean).
For tail-row adjacency $A$, write $M=I+qA$ and $h=\lceil q/2\rceil$.
The raw mask $B_{xy}$ records equality, a walk from $x$ to $y$ of length
$1$ through $h$, a reverse walk of length $1$ through $\lfloor q/2\rfloor$,
a common successor or a common predecessor. Write $\Omega=(B+B^T)/2$.
The exact Lean convention at level $c$ is
$$
 Q\ge0,\qquad Q\mathbf1=c\mathbf1,\qquad P=P^T\succeq0,\qquad
 QM+M^TQ^T+P\le 2\Omega.                                      \tag{D1}
$$
The final inequality is entrywise. Thus $P$ here is twice the penalty in a
half-symmetrized convention. Gate 2 requires $c=1$ for **every** finite
$q$-free oriented graph of minimum outdegree at least one. Scaling both
matrices by $1/c$ works whenever $c\ge1$. For $q=2$, $Q=I,P=0$ works on
every oriented graph by the direct-arc clause.

Write $c^*$ for the supremum in (D1) with the twin mask. Every nonnegative
column $w$ with positive denominator gives
$$
 c^*\le \frac{w^T\Omega w}{(\mathbf1^Tw)\min_x(Mw)_x}.           \tag{D2}
$$
Indeed, sandwich (D1) by $w^T,w$, drop the nonnegative quadratic form and
bound each row of $QMw$ below by $c\min_x(Mw)_x$.

### Theorem D.1. Cyclic layers at every density

Use $L\ge q+1$ nonempty layers $C_i$, indexed modulo $L$. All external
arcs go to the next layer. Internal graphs are $q$-free, so the whole
graph is $q$-free by projection. Put
$$
 d_0=1,\qquad d_t=2\ (1\le t<h),\qquad d_h=q-2h+2.
$$
Assume the following.

* Within each layer the mask $\Omega$ is one. For $x\in C_i$ and
  $y\in C_{i+t}$, $1\le t\le h$, require $2\Omega_{xy}\ge d_t$.
  If $L=2h$ (necessarily $q$ odd), require the antipodal pairs to be full.
* Each layer has a probability row $\pi_i$ supported there with
  $\pi_i M_{C_i C_i}\le\mathbf1^T$ on the layer, using its restriction.
  Take any $0\le R\le q$ such that
  $q\pi_i(I(y))\le R$ for every $y\in C_{i+1}$, where $I(y)$ denotes
  the predecessor set. Uniform rows work for the internal condition
  whenever $1+q\Delta^-(C_i)\le |C_i|$.

Then (D1) holds at the following level, with matching formulas at the
endpoints of the exceptional interval.
$$
 C(q,R)=
 \begin{cases}
 h/\min(1,R),&q=2h,\ h\text{ odd},\quad h/(h+1)<R<(h+1)/h,\\
 (q+1)/(1+R),&\text{otherwise}.
 \end{cases}                                                    \tag{D3}
$$
In particular $C(q,R)\ge1$. This extends the cyclic density calculation of
[Wave 5, slot 4, §8](../astra_w5_4_allq_bare_omega_and_cyclic_out_master_dnn/report.md)
to arbitrary cutoffs and the entire density interval. The examples below realize the exceptional
interval.

For the exact value, suppose the layers have common size $m=qd+1$,
internal outdegree $d$, and consecutive joins have constant in- and
outdegree $p$, with $R=qp/m$. Require also the internal law condition
above with uniform rows, equivalently internal indegree $d$. Then
$c^*=C(q,R)$ outside the exceptional interval, and throughout it when
$L$ is even. For odd $L$ inside the interval,
$$
 C(q,R)\le c^*\le
 \min\left\{\frac{q+1}{1+R},\frac{h+(h+1)/\lceil L/2\rceil}{\min(1,R)}\right\}.
                                                                  \tag{D4}
$$
Thus at fixed admissible parameters the limit with the number of layers
is exact along either parity.

**Proof of the lower bound.** Let $T$ be the shift matrix with
$T_{i,i+1}=1$, $U$ the vertex-by-layer membership matrix, and $S$ the
matrix with rows $\pi_i$. Take a Laurent polynomial $b(z)=\sum b_s z^s$
with nonnegative coefficients. Then $Q=U b(T)S$ has row sums $b(1)$ and
$$
 QM\le U b(T)(I+RT)U^T.                                      \tag{D5}
$$
This follows by testing $SM$ one column at a time. We seek to pay for
the symmetric part of $b(z)(1+Rz)$. For a Laurent polynomial $g$ write
$[g]_0=g_0$, $[g]_t=g_t+g_{-t}$ for $t>0$. Budgets for these folded
coefficients are $d_0,\ldots,d_h$, and zero beyond. In fact the doubled
matrix budget is
$2I+\sum_{t=1}^h d_t(T^t+T^{-t})$, lifted by $U$. The stated visibility
assumptions dominate that budget even when $T^h=T^{-h}$.

At $R=0$ simply take $b(z)=\sum_{t=0}^h d_t z^t$. For $0<R<1$, solve
first at $R'=1/R$ and put
$$
 b(z)=R^{-1}z^{-1} b'(z^{-1}).
$$
The product $b(z)(1+Rz)$ is exactly the reversed product for $R'$, so
the folded costs and any symmetric penalty remain unchanged. The level
is $C(q,R')/R=C(q,R)$. The construction below only needs $R'\ge1$ and
has no upper restriction. Hence take $R\ge1$.

Think of the indices $0,\ldots,h$ as a path. On edge $t,t+1$ a unit
coefficient at $z^t$ contributes $(1,R)$ to its two endpoint costs, and
a unit coefficient at $z^{-t-1}$ contributes $(R,1)$. These statements
include edge zero. For $R>1$ any costs $(u,v)$ with $u,v\ge0$ and
$u\le Rv, v\le Ru$ are realized by coefficients
$$
 b_t=\frac{Rv-u}{R^2-1},\qquad b_{-t-1}=\frac{Ru-v}{R^2-1}.       \tag{D6}
$$
When $R=1$ and $u=v$, take $b_t=u$. Each edge uses its own two atoms.

If $q$ is odd, give each edge costs $(1,1)$. Their incident sums are
exactly $d_t$. This gives a pure witness with
$(1+R)b(1)=\sum d_t=q+1$.

If $q=2h$ and $h$ is odd, put $r=(h+1)/h$ and give edge $t,t+1$
the amount
$$
 e_t=\begin{cases}(h+1+t)/(h+1)&t\text{ even},\\
                   (h-t)/(h+1)&t\text{ odd}
       \end{cases}
$$
at its **even** endpoint and $\min(R,r)e_t$ at its odd endpoint. At
zero the cost is one. At every positive even index the two $e$'s sum
to two. At every odd index they sum to $2h/(h+1)$, including the
terminal index where there is just one incident edge. Thus the even
budget is met and the odd budget is met exactly when $R\ge r$.
Equation (D6) realizes these allocations. For $1\le R<r$ every edge
uses mass $e_t$, summing to the total even demand $h$. For $R\ge r$
the total cost is $q+1$. Both give (D3) with $P=0$.

Finally let $q=2h$ with $h$ even. Define $a_h=0$ and
$a_{t-1}=(2-a_t)/R$ for $t=h,\ldots,1$. Induction gives
$0\le a_t\le2$, and summing the alternating geometric progression gives
$a_0=2(1-R^{-h})/(1+R)\le1$. Put
$$
 \delta=\frac{1-a_0}{1+R},\qquad
 b(z)=\delta+\sum_{t=0}^{h-1}a_t z^t,\qquad
 P=R\delta\,U(2I-T-T^T)U^T.                                   \tag{D7}
$$
The penalty is positive semidefinite since $2I-T-T^T=(I-T)(I-T)^T$.
Before the penalty the folded cost at zero is $a_0+\delta=1-R\delta$,
at one it is $2+R\delta$, and all later costs through $h$ equal two.
The penalty in (D1) adds $2R\delta$ on the layer diagonal and subtracts
$R\delta$ on each neighboring band. This exactly restores the budget.
Summing costs gives $(1+R)b(1)=q+1$. This proves the lower bound.

**Proof of sharpness.** For these layer graphs the visibility hypotheses
give the exact mask. Indeed each walk changes layer by at most one per
step and only forward. Common neighbors are possible only within or
between adjacent layers. In particular when $q$ is odd and $L>2h$, a
forward jump by $h$ layers cannot receive the reverse half of the mask.
Each row of $\Omega$ therefore sums to $(q+1)m$ and each row of $M$
to $(1+R)m$. Apply (D2) to $\mathbf1$.

For $q=2h$ with $h$ odd, take $w$ to indicate the even layers among
$0,\ldots,L-1$. Every layer is selected or followed by a selected one,
so $Mw\ge m\min(1,R)\mathbf1$. For even $L$ each selected vertex sees
$1+2\lfloor h/2\rfloor=h$ selected layers. For odd $L$ put
$N=\lceil L/2\rceil$. Among the $N$ selected starting layers the number
with selected endpoint at forward offset $1\le t\le h$ equals
$N-t/2$ for even $t$ and $(t+1)/2$ for odd $t$. Only a wrap changes
parity from the usual rule. Thus $w^T\Omega w/m^2$ equals
$N$ plus twice the sum of these counts, namely $hN+h+1$. Substitution
in (D2) proves all assertions. In the exceptional interval the parity
bound for even $L$ strictly improves the uniform bound, since for
$R\ge1$ the strict comparison is $hR<h+1$ and for $R\le1$ it is
$h<(h+1)R$. This phenomenon lowers the optimum without refuting Gate 2.
$\square$

### Realizations with transitive triangles, large connectivity and no modules

For integers $s\ge2$ let $a=qs+1$, $m=a^2$, $d=(m-1)/q=qs^2+2s$.
In each layer use $\mathbb Z_m$ with steps $1,\ldots,d$. From each
position $x$ to the next layer include all translates $x+Y$, where
$$
 Y=\{0,\ldots,a-1\}\cup a\{0,\ldots,a-1\}\pmod m.               \tag{D8}
$$
One can enlarge $Y$ to any fixed size $2a-1\le p<m$ for regular joins,
or vary the extra arcs individually for irregular joins. For the latter
keep at least one missing entrance per target and use the largest
external indegree to define $R$ via uniform laws. The construction gives
the following direct checks.

* The internal graphs are $q$-free by integer advance. As $Y+Y=Y-Y=\mathbb Z_m$ by quotient and remainder modulo $a$, all two-layer
  jumps exist in two steps and same-layer pairs share successors. An
  adjacent-layer pair has a common successor since every interval of
  $d\ge a$ successive positions contains a prescribed translated multiple
  of $a$. Longer forward jumps follow by adding single-layer arcs before
  the two-step jump. This proves the visibility assumptions, including
  both directions at coinciding antipodes.
* Every out-neighborhood contains the cycle of translated multiples of
  $a$ in the next layer. Each next-layer target can advance within
  $1,\ldots,a$ to such a multiple, and every internal successor shares
  an external target with the center. Hence there is no sink in any
  out-neighborhood. Each internal vertex starts $\binom d2$ transitive
  triangles within its layer. Removing fewer than $d$ vertices leaves
  each layer strong by moving to the next surviving position. Every join
  still contains an edge of its prescribed perfect matching, so the
  remaining digraph is strong.
* Each internal power is prime. In a module an adjacent pair at separation
  $2,\ldots,d$ forces all intermediate positions by opposite relations.
  A nonadjacent pair forces the immediate successor of the first vertex,
  which the other cannot point to. A consecutive pair $x,x+1$ forces
  $x+d+1$, and the intervening positions after $x+1$ follow by the
  preceding rule. This propagates around the circle. A module meeting
  two layers has an occupied layer to which another occupied layer sends
  nothing. Each internal successor of a member in that first layer
  is forced into the module by the absence of arcs from the other layer.
  Its intersection with that layer is
  an internal module and is now the whole layer. Each next-layer target
  has both a predecessor and a nonpredecessor there, forcing it in turn.
  A module confined to a single full layer is ruled out by the very
  same mixed incidences. Thus the whole graph is prime.
* A single extra arc above the base joins gives both indegree and
  outdegree variation. At its tail the two degrees differ, hence the
  diagonal of $AA^T-A^TA$ is nonzero. These are nonnormal examples at
  unbounded vertex connectivity. For a regular realization of the
  exceptional interval take $p=d$ and $h$ odd, $q=2h$. Here
  $d\ge2a-1$, $R=1-1/m>h/(h+1)$ since $m>h+1$.
  The interval thus occurs at arbitrarily large cutoffs and orders.

For $s=2$, $p=d$ and $L=q+2$ the following rows illustrate the strict
separation between the exact level and the uniform upper bound.

| $q$ | $m$ | $p$ | $R$ | $c^*$ | Uniform upper bound |
|---:|---:|---:|---:|---:|---:|
| 6 | 169 | 28 | $168/169$ | $169/56$ | $1183/337$ |
| 10 | 441 | 44 | $440/441$ | $441/88$ | $4851/881$ |
| 14 | 841 | 60 | $840/841$ | $841/120$ | $12615/1681$ |

### Theorem D.2. A transport bound with overlapping paths

Take any $q$-free graph with an arbitrary partition. Assume within-cell visibility one
and probabilities $\pi_i$ on cells $C_i$ with maximum internal column
load $\mu_i=\max_{y\in C_i}(\pi_i M)_y\le1$. Write
$H_i(y)=\pi_i(I(y))$ if $y\notin C_i$, and zero otherwise. For
$0\le t<h$ take arbitrary row-stochastic matrices $F_t$ on the cells,
with $F_0=I$, and put
$$
 X=q^{-1}\sum_{t=0}^{h-1}d_{t+1}F_t,\quad
 z=X^T\mathbf1,\qquad u_{it}(y)=\sum_j(F_t)_{ij} H_j(y).         \tag{D9}
$$
Since $\sum_{t=1}^h d_t=q$, $X$ is row-stochastic. The following tests
suffice for (D1) at level one.

1. $z_i\le1+2(1-\mu_i)X_{ii}$.
2. $\sum_t u_{it}(y)\le1$ for every $i,y$, with zero required when
   $y\in C_i$.
3. For $x\in C_i$, a positive $u_{it}(y)$ requires a directed walk
   from $x$ to $y$ of length at most $t+1$, **or** the pair is full
   and $u_{jv}(x)=0$ for all $v$, where $y\in C_j$.

In particular the matrices may be successive powers of a doubly
stochastic transition, with no disjointness of successor sets assumed.
The column bound also permits nonstationary choices with imbalanced
total column masses if the receiving cells have slack.

**Proof.** Use
$$
 Q=UXS,\qquad P=U\big(\operatorname{diag}(\mathbf1+z)-X-X^T\big)U^T.
                                                                  \tag{D10}
$$
The middle matrix is $\sum_{ij}X_{ij}(e_i-e_j)(e_i-e_j)^T$. For
$x\in C_i,y\in C_j$ the directed hit is bounded by
$X_{ij}\mu_j+\sum_t d_{t+1}u_{it}(y)$. Within a cell the doubled
total is at most $1+z_i-2(1-\mu_i)X_{ii}\le2$. Across cells the two
internal terms are canceled or overpaid by the negative entries of
the penalty. A single direction costs at most two, and at most one
when only the last odd half is available. This follows from tests 2
and 3, including the full-pair alternative. If both directions occur,
test 3 forces actual walks. Their concatenation is longer than $q$, so
both have to use the last odd half, in every choice of positive terms.
Each direction costs at most one and the two walks give full visibility.
This proves (D1). $\square$

For example, take the same internal powers and base translation set (D8),
now with **both** forward layer steps one and two, on $L\ge2q+1$ layers.
Permit extra arcs in either join up to external indegree
$\lfloor m/h\rfloor$ per sending layer per target. This is possible since
$2a-1\le m/h$ by $a\ge2h$. Use $F_t=((T+T^2)/2)^t$.
Projection proves freeness, the column sums are one and every term
$u_{it}(y)$ is at most $1/h$. Layer advance in a hit is positive and
at most $2h<L$. For $t\ge1$ every positive term has a walk of exactly
$t+1$ steps by using the prescribed sequence of layer jumps and the
two-sum property of $Y$ on the last two. At $t=0$ the pair is full by
the adjacent-join common successor argument, with no reverse term
because $2h+2<L$ for $q\ge2$ and $L\ge2q+1$. Hence the tests apply. At
$h\ge2$ a two-layer target is hit both directly and through an
intermediate layer. Thus the test allows genuine overlap of different
walk lengths. The verifier checks the
Laurent products, doubled entry bounds and applicable parity tests
for $2\le q\le32$ on a rational grid at $L=q+1,q+2$ (1,290 cases).
It also checks the modular sum, difference, visibility and transport
calculations for $s=2$ at every one of these cutoffs. The proofs above
are independent of that grid.

### Theorem D.3. A strict advantage of the PSD term at every multiple of four

In the regular case of Theorem D.1 the optimization reduces **exactly**
to $L$ coordinates, even when the joins have no cyclic symmetry on
vertices. In fact $MU=mU(I+RT)$ by the outdegrees. Put
$D=2I+\sum_{t=1}^h d_t(T^t+T^{-t})$, so $2\Omega=UDU^T$.
Compress (D1) by $U^T$ and $U$, dividing by $m^2$. The resulting data are
$$
 Q'=U^TQU/m,\quad P'=U^TPU/m^2,\quad
 Q'(I+RT)+(I+RT)^T(Q')^T+P'\le D.                              \tag{D11}
$$
They have the required nonnegativity, row sums and positivity. Conversely
$S=U^T/m$ has $SM=(I+RT)U^T$ by the indegrees. Taking $Q=UQ'S$,
$P=UP'U^T$ lifts every feasible reduced pair. Simultaneous averaging
over all shifts makes the reduced pair circulant by convexity. This
preserves the pure restriction $P=0$ too.

Let $q=2h$, $h$ even, $L$ even and $h/(h+1)<R<(h+1)/h$. Then
$$
 c^*_{P=0}=\frac{h}{\min(1,R)}
       <\frac{q+1}{1+R}=c^* .                                   \tag{D12}
$$
To prove the pure upper bound, sum (D11) over ordered pairs of indices
of **opposite** parity. For each row the sum of the directed hits on
the opposite parity is at least $c\min(1,R)$ since every atom sends
itself and its successor masses in the ratio $1:R$. The transpose
gives the same total. The right side sums to $2hL$, proving the bound.
This argument cannot drop a PSD penalty. Indeed the opposite-parity
indicator matrix has negative quadratic form at the alternating vector.

For the lower bound first take $R\ge1$. On the path from the proof of
D.1, give edge $t,t+1$ cost $e_t$ at its odd endpoint and $Re_t$ at
its even endpoint, with
$$
 e_t=\begin{cases}
 (h-t)/(h+1)&t\text{ even},\\
 (h+1+t)/(h+1)&t\text{ odd}.
 \end{cases}
$$
This is a pure atom of mass $e_t$ in the appropriate direction. Each
odd index receives two. At zero the cost is $Rh/(h+1)$, and at
every positive even index, including $h$, it is $2Rh/(h+1)$.
These fit because $R\le(h+1)/h$. The total mass equals the odd demand
$h$. Reverse the polynomial as in D.1 when $R<1$. This proves (D12).
The same construction at the endpoint ratio $(h+1)/h$, implemented
using (D6) at any larger ratio, meets every cost exactly. Thus outside
the interval the regular optimum is attainable purely as well.

For example (D8) with $s=2$, $p=d$, $L=q+2$ gives the following
strict separations on strong prime graphs.

| $q$ | $m$ | $R$ | Pure optimum | DNN optimum |
|---:|---:|---:|---:|---:|
| 8 | 289 | $288/289$ | $289/72$ | $2601/577$ |
| 12 | 625 | $624/625$ | $625/104$ | $8125/1249$ |
| 16 | 1089 | $1088/1089$ | $1089/136$ | $18513/2177$ |

The separation concerns optimal levels. Both levels exceed one, so it
does not show that the PSD term is necessary at level one on these
graphs. The verifier reconstructs the pure product and the
opposite-parity sum at all multiples of four through 32 on both sides
of $R=1$ and at both endpoints.

### D.4. Moving a failure strictly past the exact-order boundary

The following comparison uses the full twin mask. Let $c^*(H)$ be the Gate 2 optimum, with $c^*_{\rm lin}$ denoting the restriction $P=0$ at the **same** twin mask. The suprema are attained. Indeed $0\le P_{xx}\le2$ bounds all entries of $P$ by two via its two-by-two minors. Hence the hit inequality and $M\ge I$ bound every entry of $Q$ by four. The feasible sets with $c\ge0$ are closed.

Recall the reason for the exact-order exception in [V100 §1](../astra_w2_5_grand_strategy_synthesis_and_datg_monograph_roadmap/report.md) and the positive-law obstruction of [V105 §4](../astra_w4_1_tight_twin_free_and_sharp_face_dnn/report.md). If $Mw\ge\mathbf1$ for a probability $w$, a level-one certificate forces $w^\top\Omega w=1,\ Pw=0$ by equality in (D2) and the spectral theorem. Multiplication of (D1) by $w$ gives
$$
            M^\top Q^\top w\le2\Omega w-\mathbf1.                    \tag{D13}
$$
This must hold simultaneously for all such laws. At exact outdegree $D$ and order $n=qD+1$, take uniform $w$. The mask must be full and summing (D13) forces $M^\top Q^\top w=\mathbf1$. Since $\det M\equiv1\bmod q$, the unique candidate is $u=M^{-\top}\mathbf1$. It sums to one by $M\mathbf1=n\mathbf1$. Conversely, if $u\ge0$ and the mask is full, identical rows $u^\top$ work with $P=0$. This argument concerns feasibility. It does not prescribe the rows in a general certificate.

**Theorem D.4.** Take any sinkless $\mathrm{QFree}(q)$ graph $H$ on $n$ vertices with minimum outdegree $D$, and $m=qk+1,\ k\ge3$. Replace each vertex by a cyclic interval of order $m$ with steps $1,\ldots,k$. On each old arc put a complete join minus the matching of equal labels. On **one** old arc out of a minimum-degree vertex delete one additional edge from label zero to label one. Call the result $G_m$. For either choice $c=c^*$ or $c=c^*_{\rm lin}$,
$$
 c(H)\le c(G_m)\le\frac{m}{m-2}c(H),\qquad
 |G_m|-q\delta^+(G_m)=m(n-qD-1)+1+q(D+1).                          \tag{D14}
$$
In particular these are **two-sided** approximations, even off the sharp-law face. The graphs have irregular in- and outdegrees, are nonnormal, have both minimum degrees at least $k$, and have no sink in any induced out-neighborhood. If $H$ is strong then they are strong, prime, and remain strong after any fewer than $k$ vertex deletions.

**Proof.** Projection of intercell steps and the internal step sum prove freeness. With membership matrix $U$ and $S=U^\top/m$, we have
$$
 \Omega_{G_m}=U\Omega_H U^\top,\qquad
 S M_{G_m}\le M_H U^\top,\qquad
 M_{G_m} U\ge(m-2) U M_H.                                         \tag{D15}
$$
For visibility, two vertices of one cell share a successor in an outgoing cell. Every pair across an old arc shares a successor in the head cell since the internal outdegree $k$ exceeds two. Every old walk of length at least two lifts with arbitrary endpoints by the intersection of two sets of size at least $m-2$ for its last two steps, after choosing earlier steps freely. Common neighbors in an old third cell lift by the same intersection. Conversely projection of a walk deletes internal steps, and a projected common neighbor in either endpoint cell implies adjacency. This proves the mask identity in both directions including half entries. The remaining inequalities count block columns and block rows using $1+qk=m$ and at least $m-2$ neighbors in each join in either direction.

A pair $Q,P$ on $H$ lifts as $UQS,UPU^\top$ by (D15). Conversely compress a pair on $G_m$ by $S,S^\top$. Its directed product satisfies
$$
          S Q M_{G_m} S^\top\ge (1-2/m)S Q U M_H.
$$
Thus $(1-2/m)S Q U,\ S P S^\top$ is a pair on $H$ at the reduced level, proving both comparisons. The minimum outdegree is $k+(m-1)D-1$ by construction. Both sequences vary within the affected cells. At the exceptional tail the outdegree minus indegree is $-1\bmod (m-1)$, nonzero, so the adjacency commutator has nonzero diagonal. An internal successor shares a target in an outgoing cell with the center. Each external successor has at least $k-2$ internal successors among the center's successors. This proves the neighborhood assertion. Internal powers stay strong after fewer than $k$ deletions and every join retains an edge. In the strong case the module argument following (D8) applies verbatim to any occupied pair of cells since at least one direction is absent. A full cell forces every out-neighbor cell by mixed incidences and these propagate by strength. $\square$

**Consequence for the unrestricted gate.** At fixed $q$, Gate 2 is equivalent to the assertion that the lower limit of $c^*$ along **every** sequence of sinkless free graphs of increasing order with the following properties is at least one.

* $n>q\delta^++1$, both degree sequences vary, adjacency is nonnormal, and every out-neighborhood is sinkless.
* Both minimum degrees are at least a positive fraction of the order, with the fraction allowed to depend on the sequence.

Necessity is immediate. If there is a failure with $n<qD+1$, add vertices of indegree zero until the order is $qD+1$, each pointing to all original vertices. Uniform weights on the original vertices, extended by zero, give every original score at least $(1+qD)/n>1$ and each new score $q>1$. The minimum outdegree stays $D$. There is no new cycle, and (D2) rules out level one. Now start (D14) from this graph or from the original failure with $n\ge qD+1$. The orders are strictly past the boundary and the optima tend to a number below one. The minimum-degree fraction is at least $1/(2qn)$ with $n$ the fixed starting order. This proves the equivalence. Strong starting failures already on or above the boundary yield the stronger prime and connectivity assertions of D.4. No reduction of arbitrary failures to strong inputs is assumed.

## Q. Short return relations and symmetric equitable games

### Q.1. An all-length Gram inequality

In this part take a $\mathrm{QFree}(q)$ graph and a two-sided equitable partition. Let $V_i$ have size $m_i$. Each adjacency block $A_{ij}$ has constant row sum $B_{ij}$ and constant column sum $m_iB_{ij}/m_j$. Put
$$
 Q_{ij}=([i=j]+q B_{ij})/m_j,\quad H=Q-J,\quad
 r_i=B_{ii},\quad d_i=m_i-1-qr_i. \tag{Q1}
$$
Here $J$ denotes an all-ones matrix of the required shape. A column law of cell masses $z$ gives mean scores $Qz$ in the cells by the constant column sums, and distributing each mass uniformly in its cell gives those scores at every vertex. This proves equality of game values. A row law $p$ with $p^\top H\le0$ lifts in the same way to a vertex certificate. We assume $Q=Q^\top$ in the passage theorems. Then $\gamma_{ij}=B_{ij}/m_j=\gamma_{ji}$ off the diagonal. Call a pair heavy if $q\gamma_{ij}>1$. For a heavy pair use the following quantities at its $i$-end.
$$
 t_{ij}=m_i\gamma_{ij}=B_{ji},\qquad s_{ij}=qt_{ij}-m_i>0.
 \tag{Q2}
$$
Thus the common signed entry is $s_{ij}/m_i=s_{ji}/m_j$. In the two-cell notation of P71, $s_{12}=Y$ and $s_{21}=X$. If $d_i\ge0$ for both cells, failure is exactly heaviness and $s_{12}s_{21}>d_1d_2$. Indeed, the two strict row inequalities require and suffice for a positive ratio of the per-vertex weights strictly between the corresponding bounds, with a zero deficit removing one bound. In particular we separate the single-cell regular conjecture from interaction between cells.

For a positive-length color word from $i$ to $j$ using nonempty blocks, divide each block by its row sum and multiply to get $P_w$. These kernels preserve uniform laws between their successive cells, by the column counts. A positive closed walk of length at most $q$ is excluded exactly when every corresponding cyclic product has zero trace, since the terms are nonnegative. Write $S_i(x,b)$ for the vertices in $V_i$ reached from $x$ in at most $b$ steps, allowing the empty path.

**Proposition Q.1 (simultaneous short words).** Fix $x\in V_a$, $b+L\le q$, $L\ge1$. Let $S=S_i(x,b)\ne\varnothing$, $p=|S|/m_i$, and use any nonempty collection of words from $i$ to $j$ of lengths 1 through $L$. Define
$$
 g_w=\frac{\mathbf1_S^\top P_w}{|S|},\qquad
 K_{wv}=m_j\langle g_w,g_v\rangle-1,\qquad
 \eta=\min_{\mathbf1^\top c=1}c^\top Kc.
$$
Then
$$
 |S_j(x,b+L)|\ \ge\ [j=a]+
 \left\lceil\frac{m_j}{1+\eta}\right\rceil .
 \tag{Q3}
$$
For any fixed affine combination $P=\sum c_w P_w$, put $W=P-J/m_j$ and suppose $ (m_j/m_i)WW^\top\preceq \sigma^2 I$. The last fraction in (Q3) can be replaced by
$$
             \frac{m_jp}{p+\sigma^2(1-p)}. \tag{Q4}
$$
Both forms work in the reversed graph as well. The forward and reversed sets with the same root, in the same target cell and at budgets adding to at most $q$, have total size at most $m_j+[j=a]$.

**Proof.** Each $g_w$ has sum one. Thus $K$ is the Gram matrix of the centered vectors scaled by $\sqrt{m_j}$. The minimum exists by orthogonal projection onto their affine span. Any affine combination $g$ still sums to one. Its support lies among reachable endpoints, excluding $x$ since all concatenations have positive length at most $q$. Cauchy–Schwarz gives support at least $1/\|g\|^2$, with equality exactly for constant nonzero entries on the support. At the minimum $m_j\|g\|^2=1+\eta$. For the fixed combination,
$$
 m_j\|g-\mathbf1^\top/m_j\|^2
 =m_j\| (\mathbf1_S^\top/|S|-\mathbf1^\top/m_i)W\|^2
 \le \sigma^2(1-p)/p .
$$
This proves (Q3) and (Q4). A common point of the forward and reverse sets other than $x$ would give a forbidden return. $\square$

The comparison with [P79 §6](../astra_datg79_nonbipartite_twocolor_mixed_walks_and_three_orbit_ch_allq/report.md) is that the Gram vectors now start at a previously reached **set**, and one can charge the missing root at each successive return. The sign of an affine coefficient is immaterial to support. The following argument makes the repeated charge quantitative even without computing a Gram matrix.

### Q.2. A cut criterion at arbitrary cell sizes

Let $R_i$ be the union of the positive return relations to cell $i$ at costs 1 and 2, including **all** middle cells. It is loopless. For a relation $R$, write $R(S)$ for its out-image. Set
$$
 \kappa_i(x)=\min_{x\in S\subseteq V_i,\ x\notin R_i(S)}
                |R_i(S)\setminus S|,\qquad
 \kappa_i=\max_{x\in V_i}\kappa_i(x),\quad
 k=\lfloor q/2\rfloor,\quad e=q-2k,\quad h=k+1 .
 \tag{Q5}
$$
This uses the rooted boundary of [Wave 13, slot 5](../wave13_s5_regular_kappaminus_jacobi/report.md) on the short **return** relation. It suffices to exhibit one root in each cell under consideration. For example, $c$ directed cycles in $R_i$ with no common vertices except their root, pairwise disjoint away from it, witness $\kappa_i\ge c$. Each cycle must leave every admissible set before returning, with a distinct first outside vertex.

**Theorem Q.2.** For every cell,
$$
       m_i\ge 1+er_i+k\kappa_i,\qquad
       d_i\ge k(\kappa_i-2r_i). \tag{Q6}
$$
Suppose the single cells pass, i.e. $d_i\ge0$. For each heavy pair $ij$ consider the condition
$$
                 \kappa_i\ge 2t_{ij}-1
                 \quad\text{at each end }i. \tag{Q7}
$$
Then $d_i\ge s_{ij}$ at each such end. Two cells satisfying (Q7) pass, with no size ratio or group assumption. For a heavy pair equality of its game under (Q7) is equivalent to
$$
 q\text{ odd},\qquad m_1=m_2=qu+h,\qquad
 r_1=r_2=u,\qquad t_{12}=t_{21}=u+1. \tag{Q8}
$$
The optimal cell laws are then uniquely $(1/2,1/2)$ on both sides. In particular the heavy case with distinct total degrees passes strictly.

**Proof.** Start at a maximizing root $x$ with $S=\{x\}$, adding its internal successors if $e=1$. Iterate $S\gets S\cup R_i(S)$ exactly $k$ times. Before each update the current set contains $x$ and no vertex with an $R_i$-arc back to $x$, by the length budget. Thus every update gains at least $\kappa_i$, proving (Q6). The argument uses arbitrary concatenations and does not require regularity of $R_i$.

Write $t=t_{ij}$, $s=qt-m_i$. Heaviness and singleton passage imply $t\ge r_i+1$. From (Q6) and (Q7),
$$
 d_i-s=2m_i-1-q(r_i+t)\ \ge \begin{cases}
  1+q(t-r_i-1)& e=0,\\
  (q-2)(t-r_i-1)& e=1 .
 \end{cases} \tag{Q9}
$$
Equal cell masses now give a passing row law on the pair. Equality of its value requires $d_i=s_{ij}$ at both ends by the two-row inequalities, so $q$ is odd and $t=r_i+1$. Hence $m_i=qr_i+h$, $s_{ij}=k$. Symmetry forces the sizes to agree. Conversely (Q8) makes $H$ a positive multiple of the two-by-two matrix with diagonal $-1$ and off-diagonal 1, giving the claimed value and uniqueness. $\square$

For a spectral check of (Q7), take $i=j$ and the lengths 1 and 2 in (Q4). The proof works for any admissible $S$ in (Q5). Its union with $R_i(S)$ contains the root in addition to the support. Thus it suffices that
$$
  1+\left\lceil\frac{m_i p}{p+\sigma^2(1-p)}\right\rceil
       -m_i p\ge2t_{ij}-1 \tag{Q10}
$$
at every possible size $m_i p$ between 1 and $m_i-|R_i^{-1}(x)|$ for one root $x$. The inverse image here denotes the return predecessors of $x$. One may use the exact smaller range of realized sizes or the setwise Gram estimate. The following independent test often proves the boundary directly.

**Equal shores and a quantitative obstruction.** Let $m_i=m_j=m$, both cross degrees $t$, and $P,T$ the two cross relations. For either relation put
$$
 c(P)=\min_{\varnothing\ne S,\ P(S)\ne V_j} (|P(S)|-|S|),
 \qquad \delta(P)=t-1-c(P).
 \tag{Q11}
$$
Use the corresponding target for $T$. In the heavy case $0<t<m$. Edge counting gives $c(P)\ge0$, and singleton sets give $c(P)\le t-1$. For an admissible $S$ in cell $i$, $T(P(S))$ misses $x$, so $P(S)$ is also proper since $T$ has no empty column. Therefore
$$
 \kappa_i(x)\ge 1+c(P)+c(T)
    =2t-1-\delta(P)-\delta(T). \tag{Q12}
$$
The same holds in the other cell. In particular **all cross blocks with**
$$
             |P(S)|\ge\min(m,|S|+t-1)\quad(S\ne\varnothing)
 \tag{Q13}
$$
in both directions give (Q7). This is a condition on two separate bipartite incidence graphs. They may be independently relabeled, and the internal digraphs are arbitrary subject to the stated hypotheses.

For P71 (44) write $t=2q^2+q-2$, $m=(q-1)(t+1)$, $r_1=2q^2-3q$, $r_2=r_1-4$, $q>2$. **Every** free wiring of these counts would have to satisfy
$$
 \delta(P)+\delta(T)\ \ge\ 2t-1-\frac{m-1-er_1}{k}
 =\begin{cases}4q-1 &e=0,\\4q-5&e=1.\end{cases} \tag{Q14}
$$
Indeed combine (Q6) and (Q12). For even $q$ the numerator after subtraction over $k$ is $2q^2-k$, and for odd $q$ it is $2(q-1)^2-k$. Thus even near-maximal Hall expansion in the two directions excludes these counts regardless of the internal wiring. The displayed nonfree wiring in P71 has neither expansion, since each cross graph maps an entire residue class onto a class of the same size. This explains the scope of (Q14).

**Sharpness and unequal-size examples.** In a cyclic set of size $m$, adding any $t$ consecutive residues to a nonempty set gives size at least $\min(m,|S|+t-1)$. After translation, successively adjoining the next unit translate gains at least one until the set is full since a nonempty shift-invariant set is full. For odd $q$, take the interval digraph on $2m=q(2u+1)+1$ with steps $1,\ldots,2u+1$ and split by parity. All sums of one through $q$ steps lie in $[1,2m-1]$. The cross blocks have consecutive ranges of size $u+1$ in their own coordinates, and the internal degrees are $u$. This proves (Q8) is attained, also with equality in (Q6).

For odd $q\ge5$, $u\ge2$, let $M=q(u+1)-1$, and use cells $\mathbb Z/M$ and $\mathbb Z/(2M)$. Use internal steps $1,\ldots,u-1$ and $1,\ldots,2u-1$, respectively. Send $i$ in the first cell to $2i+[0,2u+1]$. Send $2i$ in the second to $i+[1,u+1]$, and $2i+1$ to $i+[2,u+2]$. Translation gives constant counts on each parity, and each first-cell row hits $u+1$ of each parity. Thus the cross density in both directions is $(u+1)/M>1/q$. Measure advances modulo $2M$, placing $i$ at $2i$. A crossing pair contributes at most $4u+4$ and every internal step at most $2u-1$. A closed walk has equally many crossings in each direction. Its total advance through length $q$ would be positive and at most $2q(u+1)-3<2M$, using oddness and padding the numerical bound to $q$. Thus the graph is free. In the first cell the two-cross-step advances cover $[1,2u+2]$. In the second they cover $[2,4u+3]$ at even starts and $[3,4u+4]$ at odd starts. Internal moves supply 1 and 2. Consequently $R_i$ contains all steps 1 through $2t_{ij}-1$ in each cell. The cyclic-set estimate with step zero included gives that boundary whenever the padded image is proper. If it is full, admissibility still omits all $2t_{ij}-1$ immediate return predecessors from $S$. This proves (Q7) at every root.

### Q.3. Mixed triangles and the three-color wall

**Theorem Q.3.** Let three cells have equal size $m=qu+a$, $0\le a<q$, with passing singleton games. Suppose both directed blocks of each heavy pair satisfy (Q13). The game passes if the heavy graph is incomplete. If it is complete then necessarily
$$
 h\le a<q,\qquad t_{ij}=u+1\ \ (i\ne j),\qquad
 s=q-a,\qquad d_i\ge a-1\ge s. \tag{Q15}
$$
In that case the game passes exactly when
$$
                  \sum_{i=1}^3\frac{s}{q(u+1-r_i)-1}\le1. \tag{Q16}
$$
In particular, all **irregular** triples under the hypotheses pass if
$$
                    (5q-3)a\ \ge\ 3q^2-1                         \tag{Q17}
$$
in the complete-heavy case. Without any residue condition a possible irregular failure requires exactly two internal degrees equal to $u$. If the third is $u-b$, $b\ge1$, its precise additional numerical requirement is
$$
          (2a-q-1)(qb+a-1)<2(q-a)^2 .                            \tag{Q18}
$$

**Proof for incomplete support.** Zero or one heavy pair leaves a vertex with a passing pure row law. For two heavy pairs name their common endpoint $C$. At each incidence put $t=t_{ij}$, $s'=qt-m$, $z=t-r_i\ge1$. If $z=1$ anywhere, then $r_i=u$ by singleton passage and heaviness. Substitution in (Q6) using (Q12) gives $a\ge h$. Omit this edge, and put half the row mass at either end of the other edge. Both loads on that edge pass by (Q9). At the remaining column the excess $q-a$ in units of $1/m$ is offset by the nonheavy pair's contribution at most $-a$, since its degree is at most $u$.

Otherwise $z\ge2$ at every heavy incidence. By (Q6) and (Q12),
$$
 s'\le k-1+ez,\qquad d_i=qz-1-s'\ge 2kz-k .
$$
These imply $2d_i\ge3s'$, since $2k(2z-1)-3(k-1+z)=(4k-3)(z-2)+3(k-1)\ge0$. Put row masses proportional to 3 at $C$ and 2 at each leaf. The charge on a leaf from $C$ is at most the diagonal loss there. At $C$ the two charges total at most $8d_C/3$ against a loss of $3d_C$. This proves passage.

**Proof for complete support.** Choose an edge of maximum degree $t_*$. All heavy degrees are at least $u+1$. At even $q=2k$ use $k$ successive two-step excursions on that edge. At odd $q=2k+1$ use one triangle starting at one of its ends and then $k-1$ two-step excursions on that edge. Start with the singleton root. For each directed block on the itinerary take the out-image of the current set. At the end of each excursion or triangle reinsert the root.

Every such reinsertion adds one vertex by exclusion of a positive return. No out-image can be full. Indeed, before the next prescribed return a full image would remain full along the remaining steps by positive column counts, reaching the root. Consequently each step gains at least its degree minus one by (Q13). This entails
$$
            m\ge 1+qu+k+k(t_*-u-1).                              \tag{Q19}
$$
There are at least $k$ occurrences of the chosen degree in both itineraries. As $1+2k\ge q$, (Q19) forces $t_*=u+1$ and $a\ge h$. This proves (Q15). The same conclusion holds for any number of equal cells at least three with complete heavy support satisfying (Q13).

For clarity the determinant calculation works in every dimension $l$. Suppose the common signed off-diagonal entry is $v>0$ and the signed diagonal is $-D_i\le0$. Put $\lambda_i=v+D_i$. Then $H=vJ-\operatorname{diag}(\lambda_i)$. Both optimal laws are proportional to $(1/\lambda_i)_i$, since they equalize both sides at signed value $v-1/\sum_i(1/\lambda_i)$. Positivity forces any optimal response to equalize, so both laws are unique. Equivalently
$$
 \det(-H)=\prod_i\lambda_i-v\sum_i\prod_{j\ne i}\lambda_j,\qquad
 v_q\le1\iff\det(-H)\ge0 .                                        \tag{Q20}
$$
The determinant expansion takes at most one constant column. Equality of the game is precisely determinant zero. For the equal cells here $v=s/m$, $\lambda_i=(q(u+1-r_i)-1)/m$, giving (Q16). In dimension three the determinant in units $m^{-3}$ is $d_1d_2d_3-s^2\sum d_i-2s^3$, the cubic of P79. In dimension four with the same hypotheses, replacing the three indices by four, it is the quartic in units $m^{-4}$
$$
 \prod_i d_i-s^2\sum_{i<j}d_i d_j-2s^3\sum_i d_i-3s^4 .
 \tag{Q21}
$$
These formulas follow by expanding (Q20). The contribution of the mixed walks is the reduction of all heavy degrees to exactly one common integer in (Q19).

Even with unequal sizes, for a **given** common heavy density $\gamma$ on every pair and singleton passage, (Q20) gives the sufficient bound $\sum_i(q\gamma-1)m_i\le q-1$, since $\lambda_i=(q(m_i\gamma-r_i)-1)/m_i\ge(q-1)/m_i$. For example this suffices if one cell has at least half the total size and its excess $s_i=(q\gamma-1)m_i$ is at most $(q-1)/2$. That excess bound is automatic for even $q$ under (Q7), by (Q6). At odd $q$ it also follows there if $m_i\gamma=r_i+1$, by (Q9) or (Q6). No arbitrary-size quantization is presumed.

Finally if at most one internal degree is $u$, (Q16) has left side at most
$$
 \frac{s}{q-1}+\frac{2s}{2q-1}
 \le\frac12+\frac{q-1}{2q-1}<1 .
$$
All three degrees $u$ give a regular graph. For exactly two, multiplication in (Q16) gives the failure inequality (Q18). Its left side is nondecreasing in $b$, and at $b=1$ the difference of its sides is $(5q-3)a-3q^2+1$. This proves (Q17). $\square$

**Proposition Q.4 (the odd endpoint).** In the complete case of Theorem Q.3, if $q=2k+1$ and $a=h$, every vertex $x$ has the following property. Between the two sets of its cross successors in the other cells there is a perfect matching in **each** direction. The same is true for its two sets of cross predecessors. In particular $2(u+1)>q$. Thus the endpoint is excluded for all $u$ with $2(u+1)\le q$, independent of the internal graphs.

**Proof.** Write $x\in V_i$, $Y=O(x)\cap V_j$, $Z=O(x)\cap V_l$ in the two other cells. Both have size $u+1$. Use as the initial triangle $i,j,l,i$ in (Q19). After the second step enlarge the current set from $A_{jl}(Y)$ to $A_{jl}(Y)\cup Z$, writing the block as a relation. All points of the enlarged set are still reached by a positive path of length at most two. The same proof bounds every subsequent increment below and forbids saturation. As (Q19) is exact, we must have $|A_{jl}(Y)|=2u+1$ and $Z\subseteq A_{jl}(Y)$. Any nonempty $Y'\subseteq Y$ therefore hits at least $|Y'|+u-u=|Y'|$ vertices of $Z$, by (Q13). This gives a perfect matching. Indeed, if a maximum matching missed a left vertex, follow unmatched edges to the right and matched ones back. Every reached right vertex must be matched or one can augment by reversing an alternating path. The reached left vertices then outnumber their neighbors, a contradiction. Interchange $j,l$ for the other matching. Their union contains a directed cycle of length at most $2(u+1)$. For predecessors use reversal, since (Q13) passes to a transpose. A nonempty set of columns with proper inverse image has a nonempty complementary set of rows, whose image avoids those columns. Applying (Q13) to these rows gives the transposed inequality. $\square$

These are restrictions on realizability. For example the odd endpoint with two internal degrees $u$ and the third smaller passes each pair but violates (Q16), and now requires the simultaneous matching structure at **every** vertex. No claim of a free realization of such data is made. Conversely no mixed-word criterion here proves (Q7) for general heavy pairs. A two-cell failure with passing singletons must have an end with $d_i<s_{ij}$, and at that end **every** root has an admissible set in (Q5) of boundary at most $2t_{ij}-2$. Testing this local obstruction avoids assuming regular CH in the mixed calculation.

**Attainment on complete heavy quotients.** For $l\ge3$, $w\ge1$, set $q=lw+1$, $u\ge1$, $m=qu+(l-1)w+1$. Use $l$ copies of $\mathbb Z/m$ with internal steps $1,\ldots,u$. For $i<j$ give the block $i\to j$ steps $0,\ldots,u$ and the reverse block steps $1,\ldots,u+1$. All cross blocks satisfy (Q13) by the consecutive-set argument. A cyclic list of $b$ colors has at most $\lfloor (l-1)b/l\rfloor$ descents, since each descent loses at least one and each other step gains at most $l-1$ in color index. Every closed color word has positive total advance, since zero increments would all strictly increase color. Through length $q$ the advance is at most $qu+(l-1)w=m-1$. This proves freeness. Here $s=w,\ d_i=(l-1)w$, so (Q20) binds. Reducing any one internal degree by deleting its last step keeps every hypothesis and gives irregular strict examples, since one reciprocal strictly decreases.

| $q$ | Loss required by (Q14) | First $a$ in (Q17) | $h$ |
|---:|---:|---:|---:|
| 7 | 23 | 5 | 4 |
| 8 | 31 | 6 | 5 |
| 11 | 39 | 7 | 6 |
| 16 | 63 | 10 | 9 |
| 31 | 119 | 19 | 16 |

The middle threshold is $\lceil(3q^2-1)/(5q-3)\rceil$. It concerns the irregular complete triangle under (Q13).

### Q.4. Gram constraints at the odd endpoint

**Theorem Q.5.** Under the endpoint hypotheses of Proposition Q.4, for every composable pair $P=A_{ij}, T=A_{jl}$ on three distinct colors,
$$
            \min(2,P^\top P)=\min(2,TT^\top)                     \tag{Q22}
$$
entrywise. If $r_i=u$, (Q22) also holds when $l=i\ne j$. In particular, in a potential irregular endpoint failure, at **every** color $j$ the two incoming column Gram matrices and the two outgoing row Gram matrices agree after truncation at two. For an untruncated statement put $t=u+1$ and let
$$
 \epsilon(P)=\max_{D,E}\big(|D|+|E|-t-1\big)_+,
$$
where $D,E$ range over nonempty row and column sets of all-one rectangles of $P$. Then
$$
   -\epsilon(T)J\le P^\top P-TT^\top\le\epsilon(P)J .           \tag{Q23}
$$
If **either** rectangle excess vanishes, then $P^\top P=TT^\top$. In particular equality holds when the bipartite complement of either block satisfies (Q13) at its own degree $m-t$. These conclusions constrain ordinary multiplicities even though the Hall inequalities only count supports.

**Proof.** In the distinct-color case the proof of Q.4 showed $|T(P(x))|=2t-1$ for every $x$. In the return case, iterate $k$ excursions $i,j,i$, reinserting the root at every return as in (Q19). The final set has size at least $1+k(2t-1)=m-u$. It misses the $u$ internal predecessors of $x$ because its budget is $2k=q-1$. Thus every gain is exact and the first excursion gives the same image size. Both arguments also work in the reversal.

Here $m>3t-2$, since $m=qu+h,\ q\ge3,\ h\ge2$. Call a nonempty set $E$ of middle vertices critical if its $T$-image is proper with size $|E|+t-1$. Each $P(x)$ is critical. An intersection of any such sets containing a fixed point is critical. Indeed intersect the current critical subset of size at most $t$ with another $P(x)$. Their image union has size at most $2(2t-1)-t=3t-2<m$, using the common point. The inequality
$$
 |T(E\cup F)|+|T(E\cap F)|\le |T(E)|+|T(F)|
$$
and (Q13) on both terms force equality in the expansion bounds, proving the assertion by induction.

Take two distinct middle vertices $y,y'$ with $c>0$ common $P$-predecessors. Intersect those $c$ rows of $P$ to obtain $E$. It contains the two vertices. Both $T$-rows lie in $T(E)$, so their intersection has size at least
$$
       2t-|T(E)|=t+1-|E|\ \ge\ c-\epsilon(P).
$$
This is at least one before the last comparison. If $c\ge2$, the rows being intersected are distinct by (Q13), so $|E|\le t-1$, giving at least two. Reversing gives (Q22) and both sides of (Q23), the diagonals being $t$. The two Gram matrices have identical row sums $t^2$, so even a one-sided domination forces equality. If the complement satisfies (Q13), the complement-image of $D$ misses $E$, giving $|D|+m-t-1\le m-|E|$ and hence zero excess.

For the assertion at every color in a possible irregular failure, two cells have internal degree $u$ by Q.3. At a given $j$, at least one of the two other cells is such a cell. Use it as $i$ in the return case to link the two distinct-color equalities at $j$. $\square$

### Q.5. A single interval block excludes the odd endpoint

**Theorem Q.6.** At the odd endpoint of Q.4, suppose at least two cells have internal degree $u$. No directed cross block can have all its rows consecutive in any one cyclic order of its target. In particular, under the hypotheses of Q.3 the irregular endpoint case passes when even one block has this property. The order does not have to come from an action on the graph.

**Proof.** Write $t=u+1$. Q.4 gives $t\ge2$. Suppose $P:j\to l$ has the stated order. Its $m$ rows are distinct by (Q13) on pairs, hence are all cyclic intervals of length $t$. Its complement consists of all intervals of length $m-t$ and satisfies the corresponding expansion bound. Thus $\epsilon(P)=0$.

At $l$, view each incoming block as a collection of rows on that cell and each outgoing block as a collection of columns on it. Their Gram matrices count co-occurrences in the collections. By (Q23) an eligible pair including the interval collection has identical Gram matrices. In particular each consecutive pair of points of $l$ occurs together $t-1$ times in the other collection. There are $m$ sets of size $t<m$, each containing at most $t-1$ cyclically consecutive pairs, with equality only for an interval. Summing over consecutive pairs forces equality for every set. These intervals too are distinct, by (Q13) or its transpose, and have zero rectangle excess. This propagates along every eligible link. The two links on distinct colors plus the return link from a cell of internal degree $u$ other than $l$ connect all four collections. Therefore the remaining incoming block $W:i\to l$ also consists of intervals in this very order.

Fix $x\in V_i$ and write $Y=O(x)\cap V_j,\ Z=W(x)$. By Q.4, $P(Y)$ has size $2t-1$ and contains $Z$. The $t$ distinct intervals from $Y$ must start at consecutive points. Indeed cut at a point outside their union, sort their starts and count the gains. Each additional interval gains at least one, and a gap of at least two gains at least two because $t\ge2$. In coordinates starting at the first start the union is $[0,2t-2]$, and all those rows contain $t-1$. Every length-$t$ interval inside this union also contains $t-1$. Consequently
$$
                  Z\cap\bigcap_{y\in Y} P(y)\ne\varnothing.         \tag{Q24}
$$
That common point cannot send any arc to $Y$, by digon exclusion, contradicting the backwards matching from Q.4. $\square$

### Q.6. Exact balance, arbitrary rational proportions and the regular conjecture

**Theorem Q.7.** Fix $2\le l\le q-1$ and **any** positive integers $z_1,\ldots,z_l$. At this cutoff regular CH is equivalent to passage for the strong prime $\mathrm{QFree}(q)$ graphs with these simultaneous requirements.

1. The stable equitable partition has exactly $l$ cells of sizes proportional to $z_1,\ldots,z_l$, up to relabeling. The quotient is symmetric with all off-diagonal entries equal and heavy.
2. Both degree sequences vary, adjacency is nonnormal, and every nonempty proper principal subgame of the quotient passes strictly.

One can also require the common cross density to be within any fixed positive distance of $1/(q-1)$ from below. In particular **even exact balance of the two cells** still gives the regular problem. We do not impose a simultaneous order residue. [P71 Theorem 7.4](../astra_datg71_two_cell_bipartite_and_low_color_quotient_ch_allq/report.md) instead prescribes a residue. The modification below reserves the smallest cell for the regular input, dilutes its surplus and breaks degree ties inside equal-size positions.

**Proof, from a symmetric failure to a regular one.** In any failing symmetric game, take a smallest failing principal subgame and write $H=Q-J$ on it. There is a vector $z\ge0$ with $Hz>0$, necessarily positive by minimality. If $Hy\ge0$ and $y$ has a negative coordinate, move from $z$ along $y$ until a first zero. The resulting vector still has strictly positive image, so its nonempty proper support contradicts minimality. Thus $Hy\ge0$ implies $y\ge0$. Applying this to both signs of a null vector shows invertibility. The inverse is nonnegative by the same implication. Normalizing $H^{-1}\mathbf1$ gives a positive rational law equalizing at some value $v>1$. By symmetry the same law equalizes on the other side.

Let $w_i$ be the mass per vertex of cell $i$. Choose rational $0<\delta<\min(v-1,\min_i w_i)$. Replace each vertex by a cyclic interval of size $Lw_i$ and internal degree $L(w_i-\delta)/q$, clearing all denominators, with complete joins on old arcs. The step sum forbids a short internal return and projection forbids any other short return. Incoming counts from each type equal the outgoing counts to it by symmetry and equitability. The equalizing equations now give both degrees $L(v-\delta)/q$ on order $L$, a regular violation.

**Proof, realizing the prescribed proportions.** Suppose a regular violation exists. Relabel so $z_l$ is smallest. Blow up every vertex of the violation by $z_l$ independent copies with complete joins, writing $n,d$ for the new order and degree. Projection preserves freeness and $qd\ge n$. Put $\sigma=1+qd-n>0$. Substitute this graph at every position of the cyclic interval of order $qK+1$, steps $1,\ldots,K$, with complete joins. This is a free regular graph of order $a=(qK+1)n$, degree $D=Kn+d$ and $1+qD=a+\sigma$. We may take $K$ arbitrarily large with $\sigma$ fixed.

Put $p=q-1,\ e_i=1\ (i<l),\ e_l=p-l+1$, and
$$
 b_l=a,\qquad b_i=e_l a z_i/z_l\quad(i<l).
 \tag{Q25}
$$
All are integers, $b_i\ge a$. Arrange $a>q^2+\sigma$ and $b_i-a>\sigma+1$ whenever $b_i>a$, possible by the fixed ratios. Take arbitrarily large $c\equiv1\bmod q$, larger than every $b_i$ and $q(p^2a+1)$.

Use outer positions $\mathbb Z/(p^2)$ with forward steps $1,\ldots,p-1$. They are free since $q(p-1)=p^2-1$. Give the first $l-1$ residues modulo $p$ separate types in order, the rest type $l$. A position sees each other residue exactly once in each direction. At a position of type $i<l$ put an interval on $cb_i$ vertices of degree
$$
 D_i=\lfloor(cb_i-1)/q\rfloor-i,\qquad \tau_i=cb_i-1-qD_i .
$$
These degrees are positive and $0\le\tau_i<q^2$. At a position of type $l$ replace each of the $a$ core vertices by an interval on $c$ vertices of degree $(c-1)/q$ with complete core joins. Then $D_l=cD+(c-1)/q$, so $1+qD_l=c(a+\sigma)$. These pieces are free by step sums and projection.

Give each position labels $(x,y)\in\mathbb Z/c\times\{0,\ldots,b_i-1\}$ in any bijection, with outgoing label $x$ and incoming label $x+y\bmod c$. On each outer arc put all joins except equal outgoing and incoming labels. Each label occurs $b_i$ times in either role. Two successive joins connect any prescribed endpoints since at most two fractions $1/c$ of the middle position are unavailable. Unit steps, adding a lap if necessary, give strength. Projection again gives freeness.

The sizes are $m_i=pe_i cb_i$, with the prescribed ratios. Counts in both orientations are
$$
 B_{ij}=e_j(c-1)b_j\ (j\ne i),\qquad
 B_{ii}=D_i+(e_i-1)(c-1)b_i.                                      \tag{Q26}
$$
Thus the common density is $(c-1)/(pc)$, heavy since $c>q$. Total degrees differ as $D_i-(c-1)b_i$ differ. The latter decrease strictly with increasing $b_i$ among interval types since $c-1>c/q+q$. Ties of $b_i$ are broken by subtracting $i$. The core type has a strictly larger adjusted degree than any interval type at size parameter $a$, hence than all the others. This proves two-sided irregularity. Refinement by degrees already separates the types and (Q26) prevents any further split, proving the stable-color assertion.

Write $H=uJ-\operatorname{diag}(\lambda_i)$. Substitution gives
$$
 u=(1-q/c)/p,\qquad
 e_i\lambda_i=1-q/(pc)+\tau_i/(pcb_i)\ (i<l),\qquad
 e_l\lambda_l=1-q/(pc)-\sigma/(pa).                              \tag{Q27}
$$
Take $L_i=1/e_i$ for interval types and $L_l=(1-\sigma/(pa))/e_l$. Then
$(1-q/c)L_i\le\lambda_i\le L_i$ since $\tau_i\le q b_i$ and $1-\sigma/(pa)\ge1/p$. Moreover
$$
 p+1/(pa)<\sum_i L_i^{-1}=p+e_l\sigma/(pa-\sigma)<p+1.
$$
Here $e_l\le p-1$ and $\sigma<a$. Each reciprocal is at least one. Hence every proper sum of $u/\lambda_i$ is below one while the full sum exceeds $(1-q/c)(p+1/(pa))/p>1$ by the choice of $c$. Equation (Q20) proves all the game assertions.

A module meeting multiple positions projects to an outer module. Indeed a distinguishing outside position has a vertex realizing the distinguishing directed incidence to a chosen member in one position, with that direction absent to the other. The outer interval is prime by the argument after (D8), also for step size one since a consecutive pair forces the next vertex. Thus the projection is full. Any outside vertex would have to miss all module members in both directions by comparison with the occupied successor and predecessor positions. At most a fraction $1/c$ of each position can miss a fixed member of the next, so the module occupies more than $1/c$ of each position. No outside vertex can miss so many in its successor position. Within a single position any two members differ in at least one label, so an adjacent position distinguishes them.

Finally positions $0,p-1$ of types $1,l$ have no common outer successor or predecessor, by their step intervals. With $Z$ their join and $T_1,T_l$ the two internal matrices, the commutator block is $ZT_l^\top-T_1^\top Z$ of row sum $(c-1)a(D_l-D_1)$. This is nonzero. If $b_1=a$ then $D_l>D_1$, and otherwise $b_1-a>\sigma+1$ gives $D_1>D_l$ by the choice of $c$. This proves nonnormality and completes the reduction. $\square$

## C. Two constructive tests from short walks

The graph may be irregular and have no useful equitable partition. We use one-sided walk counts in two different ways. The first test chooses a positive semidefinite form on a space of functions of the starting point. These functions are row sums of the short word products in Q.1, summed over all color itineraries before any normalization. The second controls variation **between columns** by a covariance matrix and gives a second-order cone test. Both use the score with its diagonal. All statements in this section hold for each integer $q\ge2$.

Write $M=I+qA$, with tails indexing rows. A dual law here is a probability $p$ with $M^\top p\le\mathbf1$. A strict dual has all inequalities strict. Pairing with any probability $w$ gives $\min_i(Mw)_i\le p^\top Mw$, so a dual proves passage and a strict dual proves strict passage. By positive equality we mean equality of the game at one with positive optimal laws on both sides.

### C.1. A forward semidefinite pencil

At $x$ form the two lists
$$
 u_x^+=((A^j\mathbf1)_x)_{0\le j<q},\qquad
 u_x^-=(((A^\top)^j\mathbf1)_x)_{0\le j<q}.                         \tag{C1}
$$
Let $f_x$ list the products $u_x^+(i)u_x^+(j)$ for $0\le i\le j<q$. Each counts two walks from a common root, with coincidences allowed. Pairing with the length-zero coordinate gives the constant and all single walk counts. Drop dependent columns of the matrix of these evaluations, retaining a basis of the same function space. Set
$$
 G=\sum_x f_x f_x^\top,\qquad B_y=\sum_x M_{xy}f_x f_x^\top.
                                                                    \tag{C2}
$$
These are Gram matrices of paired walks, with a marked final arc into $y$ from the common root in the $qA$ term. Below $K:L=\operatorname{tr}(KL)$ for symmetric matrices.

**Theorem C.1.** Each of the following equivalent conditions certifies passage.
$$
 \begin{aligned}
 &K\succeq0,\qquad K:G=1,\qquad K:B_y\le1\quad(\text{all }y)
       \quad\text{for some }K,\\
 &\max_{w\in\Delta}\lambda_{\min}\!\left(
 G^{-1/2}\left(\sum_y w_y B_y\right)G^{-1/2}\right)\le1 .
 \end{aligned}                                                       \tag{C3}
$$
The first line supplies the law $p_x=f_x^\top Kf_x$. The strict versions are equivalent too. A failure of this test has a witness supported on at most $1+r(r+1)/2$ columns, where $r=\operatorname{rank}G$.

**Proof.** The evaluations span, so $G\succ0$. The mass and column loads of the displayed nonnegative law are exactly the indicated traces. The attainable load vectors with $K:G=1$ form a compact convex set, since $G^{1/2}KG^{1/2}$ runs over the PSD matrices of trace one. For any $w$ their minimum dot product with $w$ is the displayed least eigenvalue. Diagonalize the matrix in (C3) and take the projector onto a unit bottom eigenvector to attain it.

For completeness, if the smallest achievable maximum load is $a$, for every $b<a$ this compact convex set is disjoint from the closed box of vectors bounded above by $b$. Choose a closest pair, which exists since the compact set is bounded and one can restrict the other set to a sufficiently large ball. The difference from the box point to the load point strictly separates the two sets by differentiating squared distances along line segments. This normal is nonnegative by downward unboundedness of the box. Normalize to sum one to obtain a column law with minimum dot product greater than $b$. The opposite inequality follows by evaluating at a load vector of maximum $a$. Thus the spectral maximum equals $a$. For the support bound, any longer convex representation of $\sum w_y B_y$ has an affine dependence among its matrices. Vary the coefficients along that dependence until the first becomes zero and iterate. $\square$

### C.2. A backward covariance bound

Partition the **rows** by equality of the entire list $u^-$, giving classes $R_i$. Use the coarser **column** groups $T_d=\{y:d^-(y)=d\}$, omitting empty groups. Form
$$
 b_y(i)=[y\in R_i]+q|I(y)\cap R_i|,\quad
 \mu_d=\frac1{m_d}\sum_{y\in T_d} b_y,\quad
 S_d=\sum_{y\in T_d}(b_y-\mu_d)(b_y-\mu_d)^\top,\qquad m_d=|T_d|.
                                                                    \tag{C4}
$$
Here $I(y)$ is the set of predecessors. The second moment counts pairs of entrances into the same head with their tails classified by all short incoming walks. It includes the diagonal terms. After aggregation only one vector and one PSD matrix are needed per degree.

**Theorem C.2.** A sufficient test is the existence of $a_i\ge0$ with
$$
 \sum_i |R_i|a_i=1,\qquad
 \mu_d^\top a+\sqrt{\frac{m_d-1}{m_d}\,a^\top S_d a}\ \le1
                  \quad(\text{every occupied }d).                   \tag{C5}
$$
Take $p_x=a_i$ on $R_i$. This is a second-order cone constraint since the square root is a Euclidean norm of a linear image. It admits rational verification by checking the sign of the remaining budget and squaring. The upper bound is sharp given the scalar mean and variance of each group. It is exact on that group precisely for constant loads or for one high load and all the others equal.

**Proof.** The loads are $L_y=b_y^\top a$. For a group of size $m$, write $z=L-\bar L\mathbf1$ within the group. Then
$$
 L_y-\bar L=\langle e_y-m^{-1}\mathbf1,z\rangle
 \le\sqrt{(m-1)/m}\,\|z\|_2 .                                       \tag{C6}
$$
The squared norm is $a^\top S_d a$. For $m>1$ and nonzero variance the largest coordinate attains the bound exactly when $z$ is a positive multiple of the centered coordinate vector at that index. Such a vector realizes any prescribed centered norm, proving sharpness over real lists. Even if nonnegativity is imposed, feasible nonnegative data satisfy $\|z\|^2\le m(m-1)\bar L^2$ by $\sum L_y^2\le(\sum L_y)^2$, which ensures the other coordinates of this extremizer are nonnegative. A singleton has zero variance. $\square$

### C.3. Exact positive equality

**Theorem C.3.** Put $p_*=M^{-\top}\mathbf1$ and $w_*=M^{-1}\mathbf1$. The graph has positive equality certified by the given test exactly under the following conditions.

1. Both vectors are positive and $\mathbf1^\top p_*=1$.
2. For (C3), every real signed vector $t$ with $\sum_x t_x f_x f_x^\top\succeq0$ satisfies $t^\top p_*\ge0$. For (C5), $p_*$ is constant on the fibers of $u^-$.

The laws are then unique. Every successful form in (C3) realizes exactly $p_*$, with every inequality binding. Its image is contained in the kernel of every matrix in condition 2 with $t^\top p_*=0$. Every successful choice in (C5) has zero variance in every group and mean one. For either test with a **positive** certified law, game equality alone implies all this rigidity.

**Proof.** The determinant of $M$ and each entry of $\operatorname{adj}(M)\mathbf1$ and $\operatorname{adj}(M)^\top\mathbf1$ are one modulo $q$. Thus both inverses exist and neither vector has a zero coordinate. Their sums agree by transposition. Pairing a positive optimal law with an optimal law on the other side forces the latter's scores all to equal one. Hence that other law is the corresponding inverse vector and is itself positive. Repeating the argument proves uniqueness. Conversely the two probability equalizers witness equality.

For (C3) the cone of evaluation vectors $(f_x^\top K f_x)_x$, $K\succeq0$, is closed. Indeed bounded total mass bounds the trace of $G^{1/2}KG^{1/2}$, giving a convergent subsequence for a sequence of preimages of converging vectors. Its dual cone is exactly the signed test in condition 2, by testing rank-one forms. A point outside the cone has a separating signed vector, obtained by subtracting that point from its nearest cone point and using the segment argument above, with orthogonality at the nearest point by scaling. This proves necessity and sufficiency. Two PSD matrices with zero trace product have orthogonal images since the product of their square roots has squared Frobenius norm zero. This proves the kernel claim. For (C5) a profile-constant equalizer has all loads one, hence every covariance vanishes in that direction, and the converse follows by uniqueness. $\square$

Both tests reach a nonuniform positive boundary at every cutoff. In a cycle on $g=q+1$ positions replace one position by another $g$-cycle, with complete joins along the outer cycle. Projection of a return with an outer step uses at least $g$ such steps, and inner returns require $g$ steps too. Give each singleton mass $1/g$ and each inserted vertex $1/g^2$, on both sides. The internal score on the inserted cycle is $(1+q)/g^2=1/g$, and every outer contribution is $q/g$. On either side the degree is two inside, and one or $g$ outside. The backward test therefore recognizes the law. For the forward test, with $d=d^+(x)$, the function $h(d)=(d-1)(d-g)/(2-g)$ is in the feature span. It is the indicator of the inserted cycle. The sum of squares $(1-h)^2/g+h^2/g^2$ realizes the law.

### C.4. Strict separation in both directions

**Theorem C.4.** For each $q\ge2$ the following are infinite families of strong prime graphs in $\mathrm{QFree}(q)$, with both degree sequences irregular and adjacency nonnormal. In the table a strict certificate can always be chosen positive. An obstruction rules out even an arbitrary dual law constant on the indicated walk profiles.

| Family | Forward (C3) | Backward (C5) | Uniform vertex or color law | P79 (6.5) with the full reachable space |
|---|---|---|---|---|
| $F$ | strict | obstructed on $u^-$ | overloaded | upper game fails |
| $B$ | obstructed on $u^+$ | strict | overloaded | upper game fails |

Set $s=10q$, take any integer $t\ge qs$, and put $n=s+t$. On $0,\ldots,n-1$ take
$$
 i\to i+1\quad(0\le i<n-1),\qquad
 i\to0\quad(s\le i<n).                                              \tag{C7}
$$
This is $F$. For $B$ add $i\to i+2$ for $0\le i<s$. Write $T=[s,n-1]$ for the return tails, with integer intervals understood throughout.

**Structure.** The spanning cycle proves strength. A cycle must return to zero and must first advance at least $s$ units in steps of size at most two. In particular there is no short return. Consecutive lengths $s+1,s+2$ occur, so no nontrivial cyclic grading is possible. Vertex zero has indegree $t$ and outdegree at most two, giving a nonzero diagonal entry of $AA^\top-A^\top A$. The last vertex has outdegree one, some tail has outdegree two and vertex one has indegree one.

A module is a set whose members have identical incidences in both directions with every outside vertex. Suppose a nonsingleton module excludes zero and has least member $i$. The predecessor $i-1$ forces it to be exactly $\{i,i+1\}$, possible only in $B$ with $i\le s$. For $i\ge2$, vertex $i-2$ distinguishes the pair. For $i=1$, vertex four does. In a nonsingleton module containing zero any outside return tail must send to every member. Distinct such tails have disjoint sets of nonzero successors, so at most one lies outside. Then at least two tails lie inside, precluding even one outside tail. Now every prefix vertex is forced in by descending induction because it sends to its successor but misses zero. This proves primality.

Every equitable partition is discrete. Zero is isolated by indegree, then vertex one is isolated among the successors of zero by indegree. In $F$ each next vertex is forced by the preceding singleton. In $B$, after isolating through $j-1$, vertex $j$ for $2\le j\le s+1$ is the sole remaining successor of $j-2$. Continue by unit steps. Thus there is no proper equitable compression, in particular no two- or three-color or orbit reduction of P71 or P79. Both uniform laws in the table coincide and give load $(1+qt)/n>1$ at zero.

**Forward success.** In $F$ use raw masses $(2-d^+(x))^2$, a rank-one form supported uniformly on $[0,s-1]\cup\{n-1\}$. The mass is $s+1$ and no column has more than one selected predecessor. The peak raw load is $q+1$.

**Backward obstruction.** In $F$ all vertices $x\ge q-1$ have the same backward list, consisting of ones. Write $E=[0,q-2]$. Every dual atom is at most $1/q$ by an exit of that vertex. For a law constant on the common list the load at zero would therefore satisfy, with $z=qt/(n-q+1)>q-1$,
$$
 p_0+q p(T)=p_0+z(1-p(E))\ge p_0+z(2/q-p_0)
       \ge(1+z)/q>1 .                                               \tag{C8}
$$
Here $z>q-1$ follows from $t>(q-1)(s-q+1)$. This contradicts feasibility. There is also a single column strategy giving this obstruction before imposing any atom caps. Put raw weights $1,(z-1)/q$ at zero and one, and $z/q$ at each index from two through $q-1$, with zero elsewhere. Every row of $E$ earns at least $z$ by its successor and, at zero, its diagonal. The common block earns at least $z$ on average by returns to zero. The strategy has total weight $(q-1)(1+z)/q<z$.

**Backward success.** In $B$ use raw mass one on $[2,s+1]$, exactly the indegree-two class, and zero elsewhere. The mass is $s$. The singleton column group at zero has load $2q$. The indegree-one group has just one nonzero load, $q$ at $s+2$, so its bound is exact by (C6). On the indegree-two group the loads are
$$
                    1,\quad 1+q,\quad
                 \underbrace{1+2q,\ldots,1+2q}_{s-2}.
                                                                    \tag{C9}
$$
Their centered sum of squares is at most $5q^2$, by centering instead at $1+2q$. The raw bound in (C5) is below $1+5q<s$. Both successful raw laws can be made strictly positive by adding $1/n$ to each atom before normalizing. This adds a constant square in (C3) and shifts each group by a constant in (C5). The largest increase of any raw bound is at most $q$, since $(1+qd^-)/n\le q$. Strictness persists.

**Forward obstruction.** In $B$ only the last vertex has outdegree different from two. Starting at $x\le n-q$, one cannot arrive there in fewer than $q-1$ steps. Indeed its last $q-2$ predecessor steps are forced unit steps in the tail, far beyond $s+1$. Thus all such vertices have list $(2^j)_{0\le j<q}$. Outside this common block every vertex is in $T$. Even putting all mass uniformly on the common block would give
$$
              p(T)\ \ge\ \frac{t-q+1}{n-q+1}>1/q,                 \tag{C10}
$$
since $(q-1)(t-q+1)>s$. The column at zero again rules out every law on these profiles.

**Full reach comparison.** For the discrete partition, P79 (6.5) with the whole reachable-coordinate space replaces each off-diagonal score $M_{xy}$ by $q$ if no positive walk from $y$ to $x$ of length below $q$ exists, and by zero otherwise. It keeps the diagonal one. In either graph give uniform column mass to $[0,s-1]$. For fixed $x$, a start there reaching $x$ without a return arc belongs to $[x-2(q-1),x-1]$. A start using a return arc is at least $s-2(q-1)$. At most $4(q-1)$ starts are thus lost. Even discarding the diagonal, every upper score is at least $q(s-4(q-1)-1)/s>1$. Every smaller projection space gives a weakly larger upper game by the norm inequality for nested projections. This is a strict failure of the reach-based upper game itself. An exact game on all singleton cells is just the original game and of course passes. $\square$

**Exact regression scope.** The verifier uses the inserted-cycle boundary for $2\le q\le32$, and both families for $2\le q\le8$ with $t=10q^2,10q^2+q+1$. It checks each opposite-profile obstruction by a single column strategy (column zero alone for (C10)), both versions of the successful law, every short reach, the singleton upper game, discrete directed refinement and primality. For the last check it closes pairs by forcing outside vertices distinguishing current members. Comparing to one fixed member suffices for this closure. Pairs are processed in increasing order of their smaller vertex, so reaching a still smaller one invokes an already proved full closure. These finite checks only exercise the uniform argument.

### C.5. The extra walk coordinates can be essential

The successful sides of Theorem C.4 already have simple degree formulas. Here are separate controls where retaining just the degree in the indicated orientation would lose all possible certificates, even allowing **arbitrary** functions of that degree. We use every $q\ge3$, the range where the length-two coordinate exists.

**Forward.** Add $0\to3$ to $B$ of (C7), keeping $s=10q,\ t\ge qs$. A return must still advance $s$ units, with only the first jump possibly exceeding two and that jump at most three. The two-step counts $(A^2\mathbf1)_x$ are six at zero, four on $[1,s-1]$ and at $n-2$, five on $[s,n-3]$, and three at $n-1$. Thus the raw rank-one form
$$
                         p_x=(5-(A^2\mathbf1)_x)^2                  \tag{C11}
$$
has mass $s+5$ and load $1+5q$ at zero. All other columns have at most three predecessors of mass at most one each and diagonal mass at most four. This passes strictly. In contrast, the only exceptional outdegrees are at zero and $n-1$. For any probability depending just on outdegree, $p(T)\ge(t-1)(1-p_0)/(n-2)$. Since $q(t-1)>n-2$, load at zero exceeds one unless $p_0=1$, which overloads column one.

**Backward.** Use (C7) without the extra arcs of $B$, now with $L=16q^2,\ s=2L,\ t\ge qs$. Add $0\to j$ for $2\le j\le L$, and $i\to i+2$ for $L-1\le i\le n-3$. After the first step at least $L$ units remain to reach a return tail, with jumps at most two. The indegrees are $t,1,2,\ldots,2$. Length-two backward counts are at least $t$ on $[1,L]$ and four on $[L+1,n-1]$, so the indicator of $[1,L]$ is available in (C5). At zero and one its loads are zero and one. The indegree-two group has at most $L+1$ nonzero loads, each at most $1+2q$. Bounding the centered sum of squares by the uncentered one gives the raw bound
$$
 (1+2q)(1+\sqrt{L+1})\le (1+2q)(4q+2)<L .                          \tag{C12}
$$
Yet every dual depending only on indegree would satisfy $p_0,p_1\le1/q$. With $z=qt/(n-2)>q^2/(q+1)>2$, the load at zero is at least $1/q+z(1-2/q)>1$, by minimizing $p_0+z(1-p_0-p_1)$ under these caps. This is impossible. Both controls remain strong by the spanning cycle. The verifier checks (C11)–(C12) for $3\le q\le 8$ at $t=qs$.

## Final. Closure scorecard and falsifiable tests

| Problem | Unconditional conclusion here | What remains |
|---|---|---|
| Bare $\Omega_{q+1}$ | Exact worst-case limit (B4), explicit one-sided rates, exact $q=2$ value | Strictness for every finite graph at all cutoffs. The later comparison point in this checkout is Wave 5 through $14$. |
| Gate 2, twin mask at $q$ | Uniform level tending to one, exact passage in D.1 and D.2, strict PSD advantage in optimum in D.3, reduction beyond exact order in D.4 | No proof of unrestricted level one and no rational separator refuting it. The precise optimum at odd layer count inside the exceptional interval of D.1 is only bounded here. |
| Symmetric quotient | Arbitrary-size sufficient boundary (Q7), all-wiring loss (Q14), three-color range (Q17), endpoint Gram restrictions and exclusion Q.6 | The realization question with a deficient rooted cut remains. By Q.7 even fixed rational proportions retain regular CH. |
| Weighted CH certificates | Two sufficient tests with exact positive equality, strict infinite separations for every cutoff, longer-walk controls | Neither test is universal. Their failures on the opposite families are failures of restricted dual choices. |

**The exact Gate 2 obstruction.** For a specified graph, infeasibility at one is equivalent to the existence of a symmetric rational matrix satisfying
$$
 Y\ge0,\qquad Y\succeq0,\qquad
 \langle Y,\Omega\rangle<
                   \sum_i\min_j(YM^\top)_{ij}.                    \tag{F1}
$$
Indeed use (B5)'s separation proof adding the PSD cone to the nonnegative cone. The sum is closed because, in a convergent sequence of sums, both diagonals are bounded by the sum diagonals and the PSD entries are bounded by their diagonal geometric means. Then the nonnegative matrices are bounded too, so both terms have convergent subsequences. Adding the compact row-simplex image preserves closedness. The separating functional must also be PSD by testing rank-one squares. Conversely pairing (D1) with such a matrix gives a contradiction since two PSD matrices have nonnegative trace product. Finally strictness survives adding a sufficiently small positive multiple of $I+J$, after which every entry is positive and the matrix is positive definite. Symmetric rational approximation preserves both properties and strictness by continuity. This proves (F1) with the rational qualifier. It also explains why indefinite witnesses against pure linear certificates, including the parity test of D.3, cannot be used without checking this extra condition.

**Next tests.**

1. At the first cutoff above the existing bare range and then symbolically, test whether the weighted sum in (B21) can ever be **negative** on a realizable local row. A negative value would disprove the path lower bound. Reaching $-q\Delta_q$ would disprove strictness of the local test. These thresholds are distinct. An explicit test at any fixed finite graph and center is a rational LP with the local score constraints and nonnegative shell weights, so a claimed violation can be checked without duality tolerances.
2. For Gate 2, target (F1) on the graphs just beyond $qD+1$. D.4 shows why allowing a vanishing error along every dense sequence in the specified class would suffice. The parity transition suggests testing a coupled pair of layer lengths with different parities, imposing the full diagonal and PSD constraints throughout. No inference from the pure optimum alone is valid.
3. For the two-color counts of P71 (44), test whether **any** biregular binary wiring can make every trace through $q$ vanish subject to the mandatory Hall losses (Q14). For three colors at the odd endpoint, require all four truncated codegree matrices to agree at every color, exclude even a single interval block, and impose both matchings at every root. A free realization violating (Q16) would give a regular counterexample by the explicit rational construction of Q.7. The local tests alone do not construct one.

### Reproduction

Run from the repository root.

```bash
OMP_NUM_THREADS=1 /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg99_bare_omega_and_allq_master_dnn_spectral_sdp_strike12_allq/verify_astra_datg99.py
```

The script has no project imports, external data, solvers or network calls. Rational bounds on nonnegative affine combinations are checked coefficient by coefficient. The following finite ranges exercise the general arguments.

| Part | Exact checks |
|---|---|
| B | Both sets of uniform constants, 48 cuts on graphs containing a cycle across several shells, 32,100 convolution identities, actual upper-witness graphs and the coefficients in (B21) at $2\le q\le80$ |
| D | 1,290 cyclic certificate and parity checks, 31 translation and branching families, 56 optimum comparisons, 30 direct twin-mask and compression checks |
| Q | 42 free graph fixtures including unequal sizes, determinants by permutation expansion, 28 saturated block pairs for the Gram calculation, 1,115 interval containments, 3,570 formal parameter tests for Q.7 |
| C | 31 positive equalities, 28 prime separation instances and 12 length-two controls |

The Q.7 input counts used in arithmetic tests are **formal**. The construction starts from a hypothetical regular violation. The verifier makes no assertion of its existence. Finite runs check examples and algebra, while the quantifiers over all cutoffs and orders are justified by the proofs above.

The recorded repository-root run exited **0** in **8.68 s** of wall time with **53,896 KiB** peak RSS. Standard error was empty under `-W error`. The output directory contained no `__pycache__` or `.pyc` entries. Timing and resource use are external measurements.

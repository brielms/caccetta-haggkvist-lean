# DATG 110 · Loss at a distance cut, two circular charts and ordered packing

**Pure DATG, strike 22.** All cutoffs are integers $q\ge2$. This chapter gives paper proofs and an independent arithmetic replay. Unrestricted Caccetta–Häggkvist remains open.

## 1. Results and conventions

Use a finite nonempty digraph with tail-row adjacency $A$, no parallel edges and no positive closed walk of length through $q$. This is equivalent to forbidding cycles through $q$, by taking a shortest closed subwalk. Write $M=I+qA$, $U=x(V)$, and $\delta^+$ for minimum outdegree. A certificate is a probability $p$ with $M^\top p\le\mathbf1$. Pairing gives $\min M w\le1$ for every probability column $w$. We call this weighted passage.

**Theorem A.** If
\[
 0<s\le1/40,\qquad q\ge10^4s^{-6},
 \qquad Mx\ge q\mathbf1,\quad x\ge0,
\]
then
\[
 \boxed{U>q-\tfrac14-16s,\qquad n>(q-\tfrac14-16s)\delta^+.}       \tag{1}
\]
The order assertion assumes only freeness. In game notation $v_q(A)=\max_{w\in\Delta}\min_i(Mw)_i$. When $v_q(A)\ge1$, taking $x=qw/v_q(A)$ at an optimizer puts the graph under Theorem B, and (1) gives $v_q(A)<q/(q-1/4-16s)$. The loss is at most $13/20$ starting at $40\,960\,000\,000\,000$, and at most $1/2$ starting at $687\,194\,767\,360\,000$. It tends to $1/4$ from above with $s=(10^4/q)^{1/6}$. For positive degree, taking $q=\lceil n/\delta^+\rceil+1$ in range gives girth at most this $q$. A loss below one still leaves an integer gap. For example $n=q\delta^+$ is not excluded.

**Theorem B.** At $U\le q+1$ there is a quantitative two-chart order. Except for rows of probability $O(s)$, each row sends only $O(s/q)$ probability outside a forward band of width $(2+O(s))/q$ in this order. Section 5 gives versions for atoms, open rows and excess degree. The factor two is necessary even allowing a vanishing fraction of the arcs to escape. Exact equality can stay at distance $\Omega(1/q)$ from the circular interval in both area and cut norm under every relabeling.

**Theorems C and D.** Sections 6–7 give a sharper universal bound for the line, a sharp translated-grid class with merging and variable steps, a coupled refinement of the endpoint test and a constructive certificate on the original vertices. The finite comparison with an area test uses a specified slot embedding. Two logical restrictions on strict separations are recorded in §8.

We build on [105, §§1 and 4](../astra_datg105_cut_convolution_bare_omega_abelian3_and_ball_growth_strike17_allq/report.md), [98, Theorems 1–4, 6 and 12](../astra_datg98_continuum_digraphon_extremizer_u0_and_circular_rigidity_strike11_allq/report.md) and [104, §§2, 9 and 10.1](../astra_datg104_strategic_datg_lead_generation_and_next_frontiers_allq/report.md). We prove the estimates used here. The threshold count in 105 gives many good indices under extremely small slack. They need not be consecutive. Here the first step of each root is optimized **before** counting its deficient cuts.

## 2. Local estimates with open degree

In §§2–4 weights are nonnegative finite masses and initially the assumption is just $x(O_v)\ge1$, where $O_v$ is the successor set. We recover the full shifted statement in §4. Write
\[
 l=\lfloor q/2\rfloor,\quad r=q-l,\quad h=\lceil sq\rceil,\quad
 k_0=l-2h,\quad a=1-(1+8s)/q,\quad L=2ak_0/q,\quad \rho=s^2/12 .
\]
Here $a$ is a growth slope. In the strip problem we use $a=1/q$ afresh. Throughout the range of (1),
\[
 L\ge1-5s,\quad 3h<l,\quad
 (6\sqrt q+10)/(ah)\le\rho,\quad
 (1+2s^2+\rho)/L\le1+7s.                                      \tag{2}
\]

For a root $o$, use exact distance shells $S_j$, positive balls $B_j=\bigcup_{1\le b\le j}S_b$, and masses $s_j,z_j$, with $z_0=0$. The root is absent throughout the horizons used. Superscripts specify induced graphs. A ball with horizon zero is empty. A local floor to horizon $t$ is imposed at distances **strictly less** than $t$.

**Local lemma.** At $1\le t\le r$ a local open floor $D\ge0$ gives $z_t\ge atD$. With floor one at depths $1,\ldots,t-1$ and any prescribed first set of successors of mass at least $1-2s$, counting only that first set on the first step, one has $z_t\ge at-2s$.

Induct on order, then use a first failed horizon on the graph. Scale the ordinary assertion to $D=1$ when positive. Put $e=0$ or $2s$ according to the assertion. Delete unselected arcs out of the root. The first failure must have $t=i+1\ge2$. We give the cut argument a slightly larger domain for subsequent use. Put
\[
 m=i-1,\quad P=B_m,\quad X=z_m,\quad V=s_i,\quad
 G=D_{\rm graph}[B_i],\quad d=q(1-s_{i+1}),
\]
where $D_{\rm graph}$ denotes the ambient digraph. Suppose $z_j\ge aj-2s$ through $m$, $X\le am+8$, $V\le10$ and the intermediate floor holds. In $G$, rows of $P$ have full floor one and rows of $S_i$ have floor $d/q$. An exit advances at most one shell and cannot return to the root. All auxiliary inductions are on proper subgraphs.

**A common predecessor estimate.** When $P$ has positive mass there is a vertex $z\in P$ for which
\[
 x\big((\{z\}\cup B_l^G(z))\cap P\big)\le M_0=6\sqrt q .           \tag{3}
\]
For a vertex in shell $b$ its positive $l$-ball inside $P$ has mass at least $a(m-b)$ by the local induction. Split the mass of $P$ in shell order into early mass $y$ and late mass $J=X-y$, splitting an atom if necessary. If the early part ends in shell $w$, the integral of this lower bound over it is at least
\[
 a(m-w)y+a\sum_{b<w}z_b
 \ge (m-1/2)ay-y^2/2-a^2/8-2saw .
\]
The last step completes the square in $w$. The early-to-early contribution is at most $y^2/2$ by exclusion of opposite reaches through $l$, also for split masses. Thus missing early-to-late product mass is at most
\[
 y(X-am+a/2)+a^2/8+2sam < 5q .
\]
Take $J=3\sqrt q$ if $X>3\sqrt q$. Some late vertex misses less than $3\sqrt q$ of the early predecessors. No such predecessor is reachable back from it within $l$ in $G$, even though the predecessor path used only $P$. The late part costs at most $J$. For smaller $X$ any vertex works. This proves (3). If $P$ is nonempty of zero mass take any $z\in P$.

**Two consequences.** For $m\ge1$ the ball at $z$ in $G$ gives $d/q\le(M_0+V)/(al)\le\rho$ when $d>0$. Let $T=S_i\cap B_h^G(z)$ and $W=x(T)$. Then $W\ge1-\rho$. Indeed within $P$ the local floor from $z$ to horizon $h$ is at least $1-W$, so $ah(1-W)\le M_0$. For each $b\in T$ put $f_b=2x(B_l^G(b)\cap S_i)$. If $b$ reaches $P$ within $k_0$ in $G$, apply the same argument from the first such vertex for $h$ steps. Its ball inside $P$ costs at most $M_0$ since $h+k_0+h=l$. Otherwise the floor $d/q$ is intact in $S_i$ from $b$ through horizon $k_0$. Consequently for $d>0$,
\[
 \min(2(1-\rho),Ld)\le f_b,\qquad
 \int_T f_b\,dx(b)\le W^2+2W(V-W).                              \tag{4}
\]
Integrals here are finite weighted sums. When $m=0$, $G$ is the first shell. Take $T=S_1$. Averaging the open $l$-ball inequality inside it gives $Ld\le V$ for $d>0$ and $V>0$, hence also $d/q\le\rho$. In applications $s_1\ge1-2s$. Thus on every cut with $V\le1+s^2$, (4) gives $d\le1+7s$ by (2), with the first alternative too large.

At a first failure $X\le am+2$, $V\le2$, $d>1+8s$, and after the rough bound $V<2a-1+d/q\le1+\rho$ (also at $m=0$). This contradicts (4) or its first-shell version. For the last bound use $z_m\ge am-e$ even when $m=0$. The first shell is nonempty, and if $S_i$ is empty with $m\ge1$, the common vertex forces $W\ge1-\rho$, a contradiction. The one-vertex induction base is vacuous at positive floor. This proves the local lemma.

### 2.1. Prefix control without assuming tiny slack

Call a first set eligible if it has mass at least $1-2s$ and lies in $O_o$ of a globally floored graph. Fix such a set and $t=l$ or $r$. Provided $z_t\le t+2$,
\[
 z_i\le i+4\quad(1\le i\le t),\qquad
 \#\{i\le t:s_i>1+s^2\}\le5/s^2.                                \tag{5}
\]
Indeed if $z_{i+1}\le i+1+4$, the local lower bounds put $X,V$ in the domain just used. Hence
\[
 1-s_{i+1}\le (1+7s)/q+\rho[ s_i>1+s^2]-s^2[ s_{i+1}>1+s^2].
\]
Take the last index $j$ violating the prefix bound. Summing from $j$ through $t-1$ shows $z_j-j-(z_t-t)\le t(1+7s)/q+\rho<2$, a contradiction. Summing from 1 with $1-s_1\le2s$ now gives (5).


## 3. A quadratic return from one deficient cut

For every vertex $b$, consider all eligible first sets $F$ there. Write $B_j(b;F)$ for the positive ball with that restriction. Define
\[
 g_b=\max_F\min\{2,\ 2x(B_l(b)\setminus B_r(b;F))\}.             \tag{6}
\]
The unrestricted graph and the mass column are common to every maximization. Even when the input cut below uses an already restricted root, (6) at other vertices uses the full graph. Choose a maximizing $F_b$ and put $D_j(b)=B_j(b;F_b)$. Then
\[
 x(D_l(b))+x(D_r(b))+g_b\le x(B_l(b))+x(B_r(b)).                 \tag{7}
\]
The excluded set in (6) can be counted at both radii.

Consider any cut in (5), with $2\le i<t$ and $V\le1+s^2$. We claim
\[
 d\le\tfrac14+10s+\int_{S_i}g_b\,dx(b).                         \tag{8}
\]
Only $d>1/4$ needs proof. Then $d\le1+7s$, $W\ge1-\rho$ and $V-W\le s^2+\rho$. We prove separately that many vertices have small direct outflow in $G$ and that each such vertex in $T$ can collect almost $d$ in (6).

### 3.1. Compressing rows with large internal outflow

Write $C_j=\{z\}\cup B_j^G(z)$ and $H=\{u\in C_{l-1}:x(O_u\cap G)\ge s\}$, where intersection with a graph means intersection with its vertex set. We show
\[
 B=T\setminus H,\qquad x(B)\ge d-10s.                           \tag{9}
\]
The difficulty is that $P$ may be large and that dropping a tiny set of target vertices could destroy the small floor $d/q$.

By (3), $x(C_l)\le7\sqrt q$. Draw $N=\lfloor sq/2\rfloor$ independent targets from $C_l$ proportional to mass. Every row in $H$ has all its $G$-successors there. With $p=s/(7\sqrt q)$ the expected mass of missed high rows is bounded by
\[
 7\sqrt q(1-p)^N\le 7\sqrt q(8/(Np))^8
 \le7\sqrt q(168/(s^2\sqrt q))^8\le s/4 .
\]
Indeed $(1-p)^{-N}\ge(1+p)^N$ and $\binom N8\ge(N/8)^8$ by the product formula. The last expression decreases with $\sqrt q$, and at $\sqrt q=100/s^3$ its ratio to $s$ increases with $s$. Fix a choice meeting this bound.

Assign each hit high row to one sampled successor, grouping by that successor. Contract each nonempty group to one vertex of mass $d/q$. Keep its **only** exit to the image of the common successor. Keep every other vertex of $C_l$ separately. Each ungrouped vertex of depth below $l$ keeps all its exits in $G$ with targets mapped to their images, suppressing repetitions. Ungrouped boundary rows at depth $l$ can be left empty. Retain the old masses on singletons, raising the mass of each ungrouped designated successor to at least $d/q$. The new group masses plus all increases cost at most $2Nd/q\le(1+7s)s$.

This directed contraction preserves freeness. On a closed walk choose for each hit of a group the old member specified by its arriving edge. An arrival from a group specifies its fixed successor, and one from a singleton admits an old target by construction. Every chosen member sends to the prescribed common successor. Thus the walk lifts at the same length, including a hypothetical loop. Assign each group the minimum old depth among its members. Every new step advances this depth by at most one, since the designated successor is available even to a minimum-depth member.

At every new depth below $l$ the floor is at least $d/q$. Indeed an ungrouped row formerly hitting a group now sees that whole amount in a single target, and one missing all groups retains its floor. Each group has a sufficiently heavy successor. In particular the local lemma applies to horizon $k_0$ from every image of $T$, all of depth at most $h$. No endpoint in these balls has depth $l$.

The only ungrouped low rows below depth $l$ are in $S_i$, since $P$ has floor one. Outside the original mass on $B$, all mass available at depths below $l$ is therefore at most
\[
 E=(V-W)+s/4+(1+7s)s\le 3s/2 .
\]
This includes every unhit high row and all increases, even those on $B$. Applying the ball lower bound at any image of $T$ gives $x(B)+E\ge Ld/2>E$ for $d>1/4$. Average now over the ungrouped $B$ with original weights. Opposite reaches are excluded, hence
\[
 x(B)Ld/2\le x(B)^2/2+x(B)E .
\]
It follows that $x(B)\ge Ld-2E\ge d-10s$. This proves (9). The unused boundary and the minimum-depth rule are needed because only the accessible part of $P$ has the sampling bound.

### 3.2. Protecting the first step at both radii

For each $c\in T$ its $h$-ball in $G$ costs at most $M_0+V$ by (3) and $2h\le l$. If it reaches mass $w$ in $S_{i+1}$ by time $h$ in the ambient graph, the floor inside $G$ to that horizon is at least $1-w$. Thus $w\ge1-\rho$. These paths may be taken in the graph with the original root restriction. No path used for this lower bound needs to return to that root.

Let $Y$ be the vertices of $S_{i+1}$ which cannot reach any point of $T$ by time $r-1$ in the **full** graph. For a discarded $y$ choose such a reached $b\in T$. By (4) at least
\[
 x(B_l^G(b)\cap T)\ge Ld/2-(V-W)>1/10
\]
is available. To prevent a long concatenation we need the same estimate with radius $l-h$ in place of $l$. This follows from the very proof of (4), since the return branch uses $k_0+h=l-h$ steps and the other branch uses $k_0$. None of these points can reach $y$ within $h$ steps, since $(r-1)+(l-h)+h<q+1$. The total missing product mass from $T$ to $S_{i+1}$ at time through $h$ is at most $W\rho$, using $s_{i+1}<1$. Hence
\[
 x(S_{i+1}\setminus Y)\le10W\rho\le s .
\]
For $b\in B$ the direct outflow into $G$ is below $s$, and every other exit goes to $S_{i+1}$. Thus $O_b\cap Y$ is eligible. Its restricted $r$-ball misses $T$. By (6),
\[
 g_b\ge Ld-2(V-W)\ge d-10s .
\]
Together with (9) this proves $\int_{S_i}g\,dx\ge(d-10s)_+^2$, and (8) follows from $u-u^2\le1/4$. The estimates do not presume that $T$ is independent.

## 4. Feeding the gain back into the roots

For every $o$ apply (5) and (8) to the maximizing first set $F_o$. For $t=l,r$ put $z_t=x(D_t(o))$. We claim
\[
 t-z_t\le 2s+\tfrac34s+
       (t/q)(1/4+10s)+q^{-1}\int_{D_t(o)}g\,dx.                 \tag{10}
\]
When $z_t>t+2$ this is immediate. Otherwise expand $t-z_t=1-s_1+\sum_{i<t}(1-s_{i+1})$. The first term costs at most $2s$. For the cut at one and the at most $5/s^2$ large shells use the **unrounded** rough estimate from (3),
\[
 1-s_{i+1}\le (6\sqrt q+10)/(al)\le14/\sqrt q .
\]
Their total is at most $3s/4$. Apply (8) elsewhere and use disjointness of the shells.

Assume $U\le q$, since larger mass suffices. Let bars denote averages under $x/U$. The mean of $x(B_l(o))+x(B_r(o))$ is at most $U$, by disjointness of the two opposed reach relations. For a fixed target $b$, the combined mass of roots reaching it in the two restricted balls is at most
\[
 2U-x(B_r(b))-x(B_l(b))\le 2U-aq\le q+2 .
\]
This holds even though the first sets depend on the root. Add (10) for the two radii and average. By (7) and $0\le g\le2$,
\[
 q-U+\bar g\le q-\overline{x(D_l)+x(D_r)}
 \le 1/4+(10+11/2)s+(1+2/q)\bar g .
\]
Thus $U\ge q-1/4-\tfrac{31}{2}s-4/q>q-1/4-16s$. Using unrestricted balls in the deficiency count would have lost the $\bar g$ on the left.

**Recovering the diagonal.** For any shifted column of mass $U$, replace each vertex by $N=qm+1$ points of weight $x_v/N$ with cyclic steps $1,\ldots,m$ internally and complete joins on old arcs. Every mixed short cycle would compress to a forbidden walk, and the internal positive steps cannot sum to $N$ through $q$ steps. Every open row now has mass at least $1-U/(qN)$. Scale up by the reciprocal for sufficiently large $N$ and let $m$ tend to infinity in the non-strict bound with $\tfrac{31}{2}s+4/q$. This leaves the strict margin in (1). Take $x_v=1/\delta^+$ at positive degree for the order claim. At zero degree it is immediate.

**What stops this argument.** In the limiting scalar accounting the cost is $d$ and the recovered amount is $d^2$. The maximum residual $1/4$ occurs at $d=1/2$. This is sharp for this accounting even if all the shell deficits have a common value. For example the scalar data giving every cut $d=1/2$ and every half-ball a half fraction of rows with $g=1/2$, the rest with $g=0$, saturate both moment comparisons. This is no realization by a graph. There is a local reason for the square. In a shell of mass one put a terminal circle of mass $d$ and relative width $1/q$, preceded by a transitive interval sending to the entire circle. The internal floor is $d/q$ but only mass $d$ has vanishingly small direct internal outflow for fixed $0<d<1$. The remaining question concerns compatibility of such interfaces when the root changes. Neither this local example nor the scalar optimization obstructs a better theorem.


## 5. Two charts and the limit of localization

Use intervals of lengths $x_v/U$ in the chosen order, and measure displacement modulo one. Delete zero weights when constructing this order, inserting them anywhere afterward. For a row the escaped mass counts the entire weight of a target cell if even part of the pair of cells lies outside the stated band. We count original arcs here, with no diagonal.

**Theorem B, precise form.** Under (1)'s parameter bounds, for $Mx\ge q\mathbf1$ and $U\le q+1$, there is a circular order for which, outside a set of tails of probability at most $8s$, each tail sends at most $3s/q$ probability outside
\[
                  [0,(2+2s)/(q-1)] .                            \tag{11}
\]
For open floor one the same conclusion holds through $U\le q+2$. If rows are trimmed to probability at most $2/q$, allowing fractions, the total escaped area is at most $19s/q$. For the untrimmed kernel add $\int(d_x-2/q)_+\,d\mu(x)$ to this bound, where $d_x$ is the original outdegree in probability units. In particular the trimmed statement applies to a choice of the required outflow. There is no in-degree or maximum-degree assumption.

**Proof for open rows.** Write $E_o=x(B_l(o))-al$. The local lemma and opposite reaches show $\bar E\le U-aq\le4$. Choose $o$ with $E_o\le4$. Split $P=B_l(o)$ in shell order as in (3), with late part $J=s^2q$. Repeating the integral there with $m=l$ and $X-am\le4$ gives missing early-to-late product mass below $3q$. The integral of $E$ over the late part is at most $4U$. Therefore some late vertex $o'$ has the sum of $E_{o'}$ and its missing early predecessor mass below $9/s^2$. Opposite reaches give
\[
 x(B_l(o)\cap B_l(o'))\le J+9/s^2\le2s^2q .
\]
The uncovered mass is at most $U-2al+2s^2q\le3s^2q$.

Here are the estimates needed on either chart, using $z_l\le l+10/s^2$. The proof of (5) gives
\[
 z_j\le j+12/s^2,\qquad V\le14/s^2,\qquad
 \#\{j:s_j>1+s\}\le16/s^3.                                     \tag{12}
\]
For clarity, on the run after a last violation we have $X-am\le14/s^2$, $X\le q/2+14/s^2$, $V\le14/s^2$. Missing product mass in (3) is below $10q/s^2$, so splitting at $5\sqrt q/s$ gives $M'=10\sqrt q/s$. Then $(M'+14/s^2)/(ah)\le s/8$. Use (4) with $\rho'=s/8$ and threshold $1+s$. On small shells $d\le(1+2s+s/8)/L<2$ when positive. Summing
$1-s_{i+1}\le2/q+(s/8)[s_i>1+s]-s[s_{i+1}>1+s]$
first on the run, then from the beginning, proves (12).

On a small shell $S_i$ with $2\le i<l$, the rows of $T$ having any exit into the preceding prefix $P=B_{i-1}$ reach at least $1-\rho'$ in $S_i$ through $h+1$ steps, by the return argument of (4), independently of $d$. If their mass is $p$, opposite reaches give $p(1-\rho')\le pV-p^2/2$. Including $S_i\setminus T$, the mass of rows with any such exit is at most $3(s+\rho')$. The first shell needs no such exception. Within each shell order vertices by repeatedly placing a minimum internal out-mass vertex last among the remaining vertices. Each row in a small shell sends at most $(1+s)/(q-1)$ backwards within it, by the open order bound (1) on every induced subset, scaling its minimum positive floor to one. This construction tolerates cyclic shells.

Concatenate the two charts in increasing shell order, deleting the overlap from the second, and append the uncovered vertices. Exempt the uncovered tails, both last shells, large shells and their immediate preceding shells, and the preceding-prefix exceptions. In the second chart also exempt tails in a small shell if the deleted mass in it and the next shell together exceeds $s$. This last charge is at most $4(1+s)sq$, by double counting the overlap. The other charges combined are at most
\[
 3s^2q+2(2\cdot16/s^3+1)14/s^2+2l\cdot3(s+s/8).
\]
For every remaining tail the total loss is at most $s+(1+s)/(q-1)$ in original units. All other targets are later in the same or the next small shell. The width in (11) follows from $U>q-1$.

**Returning to atoms.** If some positive-mass vertex is a sink on the positive support it has mass at least $q$, so all other tails can be exempted. Otherwise every weight is at most 4. Indeed cap a weight $J>1$ to one, adding $(J-1)/q$ at a positive successor. Only the capped row could have lost its required floor, and this repairs it. By (1), $U-(J-1)(1-1/q)>q-1$. Use the finite lift in §4, scaled with factor tending to one, with total at most $q+2$. In each chart every old cell other than its root cell lies wholly in one shell or wholly outside. A first arrival from another cell is a complete join, and no crossing return to the root cell is possible. Exempt both root cells and put them at the end. In ordering each small shell use the original whole cells other than these two, with the scaled weights. Their open internal floor is bounded as above by (1) on the corresponding original induced graph.

To account for displacement to the two removed cells also exempt tails in a small shell if the removed mass in it and the next shell exceeds $s$, in either chart. The two cells together have scaled mass at most 10 for sufficiently large lifts, so this adds at most $40(1+s)/s$ in tail mass plus 10 for the cells. Prefix exceptions for nonroot cells can be counted on the lift, since every copy of a tail with an original exit to a preceding cell has such an exit. All charges displayed above together are below $8s(q-1)$, and the unnormalized leakage per retained row is at most $2s+(1+s)/(q-1)$. The scaled mass normalization gives (11) and the claimed probability bounds. One sufficiently large finite lift suffices. Trimming and integrating proves the area assertion.

Even untrimmed, the area is $O(1/q)$ under these assumptions. Indeed for an unrestricted open ball with first mass $J$, average the $(t-1)$-balls of first neighbors for $t=l,r$. Their internal contribution is at most $J^2/2$, so $z_t\ge a(t-1)+J/2$. Summing and averaging bounds the mean $J$ by $U-a(q-2)\le6$ for $U\le q+2$. Apply the lift and take limits. This gives an elementary $O(1/q)$ area and cut upper bound against the width-$1/q$ circle as well. A fixed surplus can support exceptional rows of large degree, for instance a source of small fixed mass sending to an entire tight core.

### 5.1. A sharp obstruction at equality

Partition probability space into $q+1$ slots of mass $p=1/(q+1)$. Complete every join to the next slot and use the relative width-$1/q$ circle inside each. Every row has mass $1/q$. Short returns are impossible by projection or strict internal advance. These are also the canonical atomless lifts of the equally weighted directed $(q+1)$-cycle.

In **any** circular coordinate and for any consecutive pair of slots $A,B$, let $w=(2-\epsilon)p$ with $0<\epsilon<1$ and $q\ge4$. If escaped area on $A\times B$ is below $\epsilon^2p^2/16$, all but $\epsilon p/4$ of $A$ see more than $(1-\epsilon/4)p$ of $B$ in their forward windows. Any two of these windows overlap in positive $B$-mass and their overlap has length at least $(1-\epsilon/2)p$. Thus every pair of good starts has circular separation at most $(1-\epsilon/2)p$. A set of circular diameter $c<1/3$ lies in an arc of length $c$ (lift about one point and compare the extremes). This contradicts their mass. Summing over the slots gives escaped area at least $\epsilon^2p/16$. The argument also works in a common coupling with the uniform coordinate since the coordinate projection of each slot measure is dominated by Lebesgue measure.

For a cut lower bound write $K=W-W_q$ in any such coupling. Draw two independent points $x,x'$ in the same uniformly chosen slot. With probability at least $1/2$ their coordinates are separated by at least $p/4$. Their actual rows differ in $L^1$ by at most $2p/q$. The two ideal rows have a one-sided difference containing an interval of length at least $p/4$. Partition the target coordinate into $16(q+1)$ equal bins, and assign independent fair signs to bins to give a function $f$. On the separation event one whole bin lies in that difference. The expected absolute signed integral of the ideal row difference is at least $p/16$, by conditioning on all signs except that bin. Subtract $2p/q$ for the actual difference. For $q\ge64$ the unconditional expected $|Kf(x)-Kf(x')|$ is at least $p/64$. Both marginals are uniform, so some $f$ has $\int|Kf|\ge p/128$. Splitting two signs into positive and negative sets gives $\|K\|_\square\ge p/512$, also an area lower bound. This proves the asserted scale obstruction.

There are direct failures of both proposed routes to rigidity in this coupling. In a positive-walk order, fixing a typical point of the preceding slot as origin would force almost every internal edge of the next slot to increase strictly in that linear order, by applying the walk condition to two steps. This is impossible because the relative circle has positive cycle integral at length $q+1$ (vary the equal increments $1/(q+1)$ slightly while keeping their sum one). For the area test of 98 Theorem 2, the binary kernels have equal mass, so the old hole area is half their $L^1$ distance. At $q\ge64$ it is at least $p/1024$, larger than the allowed $c^2/1024$ even for the full-strip parameter $c\le1/(5q)$. These claims concern the atomless presentation at large $q$. The original finite cycle itself passes A.

The missing implication is therefore more precise than a better error estimate in (11). One needs a way to treat **internal cyclic pieces and the joins across their boundaries together**, or to remove them by a valid reduction on a smaller class of obstructions. Even exact equality need not have an order satisfying the positive-walk hypothesis of 98 or its protected-strip equality conclusion. The slots defeat a universal passage from global near-equality to those hypotheses. The guarantee here permits holes, exceptional tails and cyclic pieces. None of those hypotheses can simply be discarded in a local rigidity argument.


## 6. Ordered packing

Put $k=q-1$ in the remaining sections. Reverse the numbering in the question so that labels increase **from the right**. Then $R=R_k$ is the largest increase of label along a walk of length at most $k$, including zero. Write $d=\delta^+$. Let $\alpha_j$ be the supremum of minimum outdegree divided by order for finite graphs free through $j$, so $\alpha_1=1$, $1/j\le\alpha_j\le1/2$ for $j\ge2$. The two bounds follow from cyclic steps $1,\ldots,D$ on $jD+1$ labels and orientation.

The measured line has ambient Lebesgue mass on a bounded set of positive measure. A kernel in $[0,1]$ is free if its product integral around each cycle of lengths $2,\ldots,q$ vanishes. Forward pairs farther than $b$ must be joined fully, and $L_q$ is the supremum of internal essential outdegree floor divided by $b$. We use
\[
                    L_q=\sup d/(R+1).                            \tag{13}
\]
Here and below one may pass to binary support for upper bounds, by nonnegativity. To see (13), in the original numbering add all forward edges longer than $R$. On a short cycle each added edge more than offsets the retreat of the following old segment. Replace labels by consecutive unit cells with independent interiors and take $b=R+1$. Conversely sample $N$ independent uniform points on a set of mass $m$. The finite support graph is free almost surely by the finitely many cycle integrals on distinct indices. Every retreat through $k$ steps has physical length at most $b$ by the compulsory return edge. Given a sample point, its degree and the count of other samples within distance $b$ on its left have means at least $(N-1)h_*/m$ and at most $(N-1)b/m$, where $h_*$ is the floor. For each sum the centered fourth moment is at most $N+6\binom N2$ by independence. A union bound over $2N$ events gives simultaneous errors below $\epsilon N$ with positive probability for large $N$. Pass to the limit. The argument also identifies the atomless probability floor supremum with $\alpha_q$ by the same sampling and independent cells. On $[0,b+b/k]$ take backward steps shorter than $b/k$ and forward steps longer than $b$. Every row has mass $b/k$ and no short return is possible. Thus $L_q\ge1/k$, with equality for $q=2$ by the rightmost finite row.

### 6.1. Folding with one intermediate vertex

**Theorem C.** For every $q\ge3$,
\[
 \boxed{R+1+\left\lfloor d/(4-\alpha_{q-2})\right\rfloor
               \ \ge\ d/\alpha_{q-1},\qquad
 L_q\le\frac1{\alpha_{q-1}^{-1}-(4-\alpha_{q-2})^{-1}}.}          \tag{14}
\]
This improves the minimum $U_q$ of 105 (4.4) strictly for all sufficiently large $q$. In fact the denominator is at least
$k-1/2-O(q^{-1/6})$ by (1) applied at $q-1,q-2$. For an explicit comparison, if $q-1\ge 10^4\cdot64^6$, the denominator is at least $k-1/2-2/7>q-2$. The old $\alpha_{q-2}$ is at least $1/(q-2)$, and its other candidate has denominator
$\sum_{j=0}^{k-1}(1-\alpha_q)^j+(1-\alpha_q)^{k-2}\alpha_q^3/16$
for $k\ge3$. This is at most $q(1-(1-1/q)^{q-1})+1/16\le 2q/3+1/16$, since $(1+1/(q-1))^{q-1}\le\sum_{j\ge0}1/j!\le3$. One can always retain the minimum with prior bounds at smaller parameters.

**Proof.** Discard excess exits to leave $d$ per row, keeping the old $R$. Assume $d>0$. Retain labels $1,\ldots,M_*=R+1$. For a retained tail $x$ keep its retained exits. If it has a farther target put $t=\max O_x-M_*>0$, $S=O_x\cap[1,t]$, $r_0=|S|$. Here $t\le x-1$. Allow the following additional targets.

* Fold to any $j\le t$, using the old farthest target as justification.
* For $j\in S$ use any retained exit of $j$, with $j$ as intermediate vertex.

Let $D$ be the positive part of the difference between $d$ and the size of this union, zero on rows without far targets. Add $\max_x D$ extra copies of label 1 with the ordinary row of 1, which has no far exit. Use as many distinct copies as needed at each deficient row, as folds to 1. We claim the new graph is free through $k$.

Call an arc using either permission special, treating retained old arcs as ordinary. A walk on ordinary arcs projects to an old walk. On a cycle with at least two special arcs, start at the small label $j\le t$ of one special arc (its head for a fold, its intermediate for the other permission). Follow the possible one old step from $j$, then all ordinary steps to the next special tail $x'$, and finish with its old far target $M_*+t'$. This uses at most $k$ old steps, so $M_*+t'-j\le R$ and $t>t'$. This cannot hold around the cycle. A lone fold gives the same contradiction using at most $k$ steps. A lone intermediate shortcut expands to a closed walk of length at most $k+1=q$. This proves the claim including loops and copies.

It remains to bound $D>0$. At most $t$ old exits were far, and $[1,t]$ restores $t-r_0$ new positions, so $D\le r_0$. Also $D\le d-t$. Start at $j_0=\min S\le t-r_0+1$. For any $u$ reached inside $S$ in zero through $k-1$ steps, every old exit is at most $j_0+R\le M_*+t-r_0$. Hence at most $t-r_0$ are far. At most $d-D-t$ are retained above $t$, since they are all allowed by the shortcut through $u\in S$. At most $t-r_0$ are low outside $S$. The local floor within $S$ through horizon $k$ is therefore at least $e=2r_0+D-t$.

If $e>0$, retain the positive $k$-ball inside $S$ at $j_0$, redirecting every last-shell row to the first shell. All earlier rows retain their floor. A cycle using a redirected step has length at least $k$ by the distance labels. Thus $e\le\alpha_{k-1}r_0$, true also if $e\le0$. Consequently
\[
 d\ge t+D\ge (2-\alpha_{k-1})r_0+2D\ge(4-\alpha_{k-1})D.
\]
Apply the definition of $\alpha_k$ to the new graph and use (13).

**A limit of these permissions.** Put $d=4p$, $p\ge1$. In increasing label order take $[1,3p]$, then $4p$ more vertices, a core of $qd+1$ consecutive vertices, a vertex $x$ of label $M_*$, and $3p$ further vertices. In the core use cyclic steps $1,\ldots,d$. All noncore rows except $x$ and $S=[2p+1,3p]$ send to a fixed $d$-set of the core. Each row in $S$ sends to $[1,2p]$ and the first $2p$ positions after $x$. Finally $x$ sends to $S$ and all positions after it. Only the core has cycles. The largest increase is $M_*-1$, attained from $2p+1$ to $M_*+2p$. A start below $S$ never goes beyond the core, and starts at $x$ or beyond it cannot improve the bound. At $x$ the permitted union is exactly $[1,3p]$, losing $d/4$. Thus the asymptotic loss in the number of extra positions is sharp for this rule. The example does not violate sharp line packing.

### 6.2. A translated grid with merging jumps

Use consecutive blocks $(P_{i-1},P_i]$ of lengths $m_i$, $P_0=0$. Use mass units, so $P_i$ are cumulative lengths. The following criterion works with unit vertices, arbitrary positive vertex lengths, or ordered measurable layers with gaps suppressed. A span means the inclusive mass between the extreme endpoints. Suppose each block starting before mass $h_*>0$ admits a sequence $i=i_0,\ldots,i_k$ with
\[
 P_{i_{j+1}}\ge h_*+P_{i_j}-m_{i_j}/k                         \tag{15}
\]
and a reach through $k$ steps from its first vertex to the last vertex of block $i_k$. With measured layers require such reach arbitrarily near the two extremes in positive measure. Then some such span is at least $kh_*$. In particular the sharp bound $R+1\ge kd$ holds with $h_*=d$ in unit lengths.

A sufficient rule for (15) is that the floor is $h_*$, exits go no farther than the chosen next block and some row in the present block sends at most $m_i/k$ into its own and earlier blocks together (use an essential infimum in the measured case). The endpoint reach can follow different paths. The hypothesis includes 105 §4.2 at internal ratio $\le1/k$. In its zero-based indexing the first $D+1$ layers already have mass at least $h_*$ by the first row, so all relevant starts have index at most $D$. Take the prescribed jumps of $D$ layers. Here there is no common step size, injectivity of the jump map, or disjointness of the resulting paths.

**Proof.** For small $\epsilon>0$ replace $1/k$ by $\theta=1/k-\epsilon$ and $h_*$ by $h'=h_*-\epsilon P_{\rm last}>0$. The inequalities persist. Mark the terminal $\theta$ fraction of each block. On $[0,kh']$ the marked length is at most $\theta kh'<h'$, as truncating the last block only reduces its marked proportion. If the interval exceeds the given total, append an auxiliary block for this counting step. Choose $u\in(0,h')$ with all $u+jh'$ for $0\le j<k$ outside the marks and all boundaries, by projection modulo $h'$. The function taking value $P_i-\theta m_i$ on block $i$ is increasing across blocks. Starting at the block containing $u$, inductively $P_{i_j}\ge u+jh'$ implies $P_{i_j}-\theta m_{i_j}\ge u+jh'$, since that grid point lies in an actual block at or before $i_j$ and avoids its mark. Now (15) gives the next step. The span exceeds $kh'$ since $P_{i-1}<u$. Let $\epsilon$ decrease to zero, using finitely many spans.

For a merging example take $qD+1$ cyclic blocks of size $m\ge q+1$, $D\ge3$, complete forward block steps $1,\ldots,D$, omitting step $D$ from block 1 alone (zero-based), and directed $m$-cycles inside. Projection proves freeness. Here $d=(D-1)m+1$, $R+1=(kD+1)m$, attained starting at zero. Blocks 0 and 1 have the same farthest block, and the ratio tends to $1/k$ as $D$ grows. From every start before $d$ the first $k$ farthest jumps do not wrap and satisfy (15). For a literal separation from every old partition in this order, prepend a source sending to the initial $D$ blocks and the very last vertex. It can use block $D-1$ first and the next $k-1$ farthest jumps. The extra first-to-last arc rules out every old partition, while preserving (15) and freeness.

For the interval game, include singletons and all spans of increasing reaches through $k$ steps. Whenever the criterion holds at $h_*=\min_x\sum_{y\in O_x}w_y$ for every positive feasible length vector (span sums at most one), it gives game value at most $1/k$. Indeed these vectors, allowing zeros by mixing with a tiny positive constant vector and taking limits, form the convex hull of packing indicators. Lay the lengths consecutively and mark cells hit by a unit grid of uniformly random phase. Each is hit with probability its length and no constrained span gets two marks. Conversely every packing is feasible. Finite minimax follows by separating the convex hull of payoff columns from the open orthant strictly above the bound, with a nonnegative separating normal normalized to a row law. The unit-length assertion by itself does not assert this stronger hypothesis for a particular ordering.


## 7. Coupled tests at the two boundaries

Now let $a=1/q$, $0<b<a/q$, $W_q(x,y)=1_{0<(y-x)\bmod1<a}$ on the probability circle. Edit only the signed displacement strips $[-b,b]$ and $[a-b,a+b]$. Denote the new rows there by $Z(x,u),J(x,u)$ at displacements $u,a+u$. For a free kernel put
\[
 z(x)=\int_{-b}^b Z(x,u)\,du-b,\quad j(x)=\int_{-b}^b J(x,u)\,du-b,
 \quad \delta=\operatorname {ess\,inf}(z+j),\quad v=z+j-\delta .
\]
The floor is $a+\delta$. A closed walk through $q$ steps has total displacement zero or one. In the first case no step exceeds $(q-1)b<a-b$. In the second it has exactly $q$ steps, all at least $a-(q-1)b>b$. Thus the two cycle tests separate and either strip may be restored independently. These statements apply to product integrals by changing variables to successive displacements, with the last fixed by the sum. The supremum $\mathcal E_q(b)$ of $\delta$ is nonnegative by the old circle.

First, (14) improves the general estimate
\[
 \mathcal E_q(b)\le (q-2)L_q b/q.                               \tag{16}
\]
For completeness, balls of a kernel use endpoints of positive path integrals of lengths 1 through the stated horizon. Almost all their rows send almost all exits into the next ball, by integrating the extra step. Incoming support misses the positive $(q-1)$-ball by the cycle tests. Lift the full ball through $i\le q-2$ about the root. Its lower endpoint is at least $-b$ since a greater retreat would have a compulsory return of size at most $ib<a-b$. The span plus the largest absolute step is at most $(i+1)(a+b)+b<1$, so internal edges have their literal lifted differences. Complete all pairs farther than $b$ forward on this lifted set. On a short return using a new edge every positive step would have size at most $(q-1)b$, already compulsory when above $b$. This proves freeness by restriction and integration. Thus the internal floor is at most $L_q b$, and the next shell costs at least $a+\delta-L_q b$. Add these $q-2$ shells, the first row and incoming support, each of the last two having average at least $a+\delta$. This proves (16), including the empty sum at two. In the range of (1) one can therefore use both estimates at once, with $C=1/4+16s$ and $q\ge3$,
\[
 0\le\mathcal E_q(b)\le
 \min\left\{\frac{C}{q(q-C)},\
 \frac{(q-2)b}{q\big(\alpha_{q-1}^{-1}-(4-\alpha_{q-2})^{-1}\big)}\right\}.
\]
The first bound is the global sampling bound. The second retains the strip scale.

### 7.1. A pointwise endpoint inequality

Restore the old diagonal, leaving the actual jump strip. Denote this auxiliary kernel by $K$, let $j^-(x)=\int K(y,x)\,dy-a$ and use the positive lift from $x$ to $x+1$. Let $B_i^K(x)$ have right essential endpoint $H_i(x)$. Write $g(x)=H_1(x)-x-a-j(x)$ for $q>2$ and $g=0$ at two. All balls here are nonempty in measure by the unchanged interval. Define
\[
 C_i(x)=\operatorname*{ess\,inf}_{u\in B_i^K(x)}
                 (z(u)+H_i(x)-u),\qquad 1\le i\le q-2 .           \tag{17}
\]
Rows are extended periodically. These functions are measurable by testing sections against rational levels. Unlike a one-sided upper limit, (17) can select points a positive distance behind the endpoint.

**Theorem D.** Almost everywhere,
\[
 (q-1)\delta+v(x)+g(x)
       \le z(x)-j^-(x)+\sum_{i=1}^{q-2} C_i(x).                  \tag{18}
\]
In particular a nonpositive essential infimum of the right side minus $g$ suffices for $\delta\le0$. Integrating gives
\[
 q\delta+2\bar v+\bar g\le2\bar z+\sum_i\bar C_i.                \tag{19}
\]
Here bars are uniform averages. A second sufficient test is that the right side of (19) be at most $\bar g$. It contains the sign test of 105 (4.7), since $C_i$ is at most the one-sided essential upper limit of $z$ from the left at $H_i$. Indeed there is positive ball mass arbitrarily near the endpoint.

**Proof.** Every auxiliary step lies in $(0,a+b]$ and $(q-1)(a+b)<1$. For $q>2$ the whole initial interval of length $H_1-x$ avoids incoming support since $2(a+b)<1$. At two count just the actual row using orientation. For almost every $u$ in the $i$th ball at most $H_i-u$ of its row lies before that endpoint. Beyond it the next ball has mass at least
$a+\delta-z(u)-(H_i-u)$. Take the essential supremum of this bound. The portions so counted are disjoint, avoid incoming support and end before $x+1$. Consequently
\[
 1\ge a+j^-(x)+a+j(x)+g(x)+(q-2)(a+\delta)-\sum_i C_i(x).
\]
Substitution proves (18), then $\bar j^-=\bar j$ proves (19).

**Arbitrary-child test before any limit.** Divide into $m=qd+1$ equal slots with $1/m<b$, complete forward joins of steps $1,\ldots,d$, and in every slot put a rescaled free child of row function $f(u)$, $0\le u<1$. Projection proves freeness. Direct comparison with the old within-slot mass gives
\[
 mz=f(u)-1+u,\quad mj=1-u-a,\quad mj^-=u-a,\quad g=0,\quad
 m\delta=c-a,\quad mv=f(u)-c,\quad c=\operatorname {ess\,inf} f .
\]
The incoming mass before subtracting the baseline counts the earlier portion in the same slot and the $d$ preceding slots. The auxiliary ball ends at the end of the slot $id$ steps ahead, containing that whole slot. In it the quantity in (17) is exactly $f/m$. Earlier slots add at least $1/m$, so $mC_i=c$. Thus **(18) is an identity at each typical coordinate for every child**, even one whose floor we cannot bound. The same computation works with different children by using the respective terminal infima in (17), with possible slack from their different floors. In particular this does not prove universal vanishing. Every strict finite shifted violation would produce a child with $f>a$ uniformly by replacing each positive cell by its relative circle, mixing weights slightly to ensure positivity. Conversely a strict measured violation gives a finite one by the sampling proof of (13).

**Strict improvement with oscillations.** For $q\ge3$ take $2/m<b$. Within each slot let the last quarter send to the first three quarters, with no other internal arcs. In every step-$d$ join delete the rectangle with source and target relative coordinates in $[1/4,1/2]$. Projection still proves freeness. These deletions are within the jump strip. The right endpoints are unchanged because the terminal quarter is always available. Now $mg=1/4$ on the indicated source interval and zero elsewhere, and $mj=1-u-a-mg$ jumps upward at $1/2$. The first quarter of every final slot is reached, so $C_i=0$. But the old upper limits equal $3/(4m)$. In units of $1/m$ the old right side is
$-5/8+3(q-2)/4\ge1/8>1/16=m\bar g$, whereas (19) passes. This witnesses strictness for arbitrarily small $b$. Replacing the one rectangle by many oscillating subrectangles within it preserves these inequalities and endpoints.

**Moving the actual endpoint.** There is also a version without holes in the auxiliary rows. In the same model, instead of the rectangle above, shorten the final join at each tail $u$ by its terminal fraction $\sigma(u)\in[0,1/8]$, supported in $[1/4,1/2]$. Then $g=0$, $mj=1-u-a-\sigma(u)$ and $H_1$ itself moves backwards wherever $\sigma$ jumps up. Taking alternating values zero and $1/8$ on successively finer subintervals gives arbitrarily many oscillations. At all horizons $i\ge2$ the endpoint is the old slot end, since the entire first quarter in the preceding extremal slot is available and sends to the full final slot. Thus
\[
 mC_1=-\sigma(u),\quad mZ_1^*=3/4-\sigma(u),\qquad
 mC_i=0,\quad mZ_i^*=3/4\quad(i\ge2),
\]
where $Z_i^*$ denotes the old left upper limit. For the first identity use the reached initial part of the final slot, where $mz+ m(H_1-y)=f-\sigma(u)$ at target $y$. Earlier slots add at least one. The old right side in slot units is at least $1/8-1/32>0$, and the new right side is negative. Both examples are free by deletion from a free substitution.

### 7.2. A second certificate by averaging selected rows

Here is an independent test with a finite weighted version. In a free binary kernel choose $m=qd+1$ disjoint positive sets $P_i$, cyclically indexed, $d\ge1$, with conditional probability laws $\lambda_i$ absolutely continuous on the respective sets. Require positive reach through $q-2$ from almost every point to almost every point of the sets at offsets $1,\ldots,(q-2)d$ (empty list at two). Complete forward joins $1,\ldots,d$ suffice. Put
\[
 c_i(y)=\int W(x,y)d\lambda_i(x),\quad
 o_i(y)=\int W(y,x)d\lambda_i(x),\qquad p=m^{-1}\sum_i\lambda_i .
\]
For finite spaces use the analogous sums, and write $e(y)=\sum_i\lambda_i(\{y\})/q$, zero in the atomless case. Test the following inequalities.

* On $P_j$ require
\[
 c_j+e+\sum_{i\notin\{j-d,\ldots,j\}}c_i
 \le a+\sum_{s=1}^d(1-c_{j-s}).
\]
* Outside the sets require $\sum c_i\le d+a$ **or** $\sum o_i\ge d+1-a$.

Then $p$ gives weighted passage in finite order and proves floor at most $a$ in the measured case, including under any equivalent reweighting of the columns. A support certificate also bounds any smaller fractional kernel.

Indeed on the sets the condition is exactly $\sum c_i+e\le d+a$. For an outsider with nonempty incoming and outgoing index sets $C,O$, the outgoing indices avoid $C+\{2d+1,\ldots,qd\}$ by the stipulated returns through $q-2$. In the measured setting integrate the two edges and the positive intervening path, using absolute continuity and Tonelli. If $|C\cup O|\ge2$, assign common indices to one side or the other retaining two nonempty disjoint sets $C',O'$ covering the union. Then $O'$ avoids $C'+[2d+1,m]$, since the last offset means equality. A nonempty cyclic set expanded by an interval of length $t$ has size at least $\min(m,|C'|+t-1)$, by adding one shift at a time. Thus $|C\cup O|\le2d+1$, also true for a singleton union. Orientation gives $\sum(c_i+o_i)\le2d+1$. This proves the claim under the second alternative as well, and the empty cases are immediate. In finite order $M^\top p\le\mathbf1$ follows since $m=q(d+a)$.

For strips the same test evaluates the joint gain, with the exact relation
\[
 m\delta+m\int v\,dp=\int(\sum_i c_i-d-a)\,dy .
\]
In the slot model with full slots and uniform conditional laws this side is precisely the child mean minus $a$ for identical children. No penalty is assigned to the two separate oscillations. Each oscillatory example passes directly with the first quarter in every slot as $P_i$, since those tails have no internal exits and meet no deleted rectangle. The pointwise endpoint estimate and the selected-row test thus have a common domain of success. They also have different uses. In particular the latter produces a fixed law on an unsplit finite graph.


## 8. What separates in both directions

We specify the four tests, since the original endpoint sign has no intrinsic finite order attached to it.

* **A** of 98 requires an order in which every positive walk through $q-1$ steps advances less than a turn and the farthest successor is a permutation.
* **B** of 98 requires a strictly positive row law $\nu$ with $\sum_x \nu_x V(x,y)\ge(q-1)\nu(I_y)$ for every $y$. Here $I_y$ is the predecessor set. $V(x,y)$ counts $y\to x$ or a pair with distances $2\le i=\operatorname{dist}(x,y)\le q$, $2\le j=\operatorname{dist}(y,x)$ and $i+j\le q+2$. These positions are disjoint from the diagonal and the outgoing row, so B implies $M^\top\nu\le\mathbf1$.
* **Cyclic core** is the singleton version of §7.2 with an induced cyclic interval of order $qd+1$ and steps $1,\ldots,d$, $d\ge1$. On outsiders the alternatives reduce to at most $d$ incoming core arcs or at least $d+1$ outgoing to the core. The law is uniform on the core.
* **Old slot sign** embeds a finite graph at positive prices $w$ as a child with cell lengths $w_i$, relative circles inside and full prescribed joins. Repeat the child in the slots of §7.1. Require the sign of 105 (4.7) for every such $w$, allowing the child cell order to depend on $w$. Equivalently
\[
              2w^\top Mw+(q-2)\min Mw\le q.                      \tag{20}
\]
Indeed the child row function is $(Mw)_i/q$ and any cell can be last, so this is the best possible terminal upper limit. Even arbitrary rearrangement cannot lower it below the minimum. By continuity the test extends to nonnegative prices. It implies passage since the average is at least the minimum.

The finite law has an exact interpretation on the same strip inputs used in (20). Lift any finite dual $p$ to a law $\pi$ uniform across the $m$ slots, selecting child cell $i$ with probability $p_i$ and then using its normalized restriction. At every positive $w$,
\[
 qm\left(\delta+\int v\,d\pi\right)
   =qm\int(z+j)\,d\pi=p^\top Mw-1\le0 .
\]
Thus the first family below passes a coupled inequality at the very prices where (20) fails. This identity uses the same two gains evaluated at the same sampled point. It holds at any slot scale.

The following comparisons are between the **independent** cyclic core test and the other tests. A strict extension such as (19) cannot lose to the test it contains. Also at $q=2$ the old sign is automatic on every admissible pair since $\bar z\le0$ by orientation on the diagonal strip and $g=0$. In finite order $w^\top(I+2A)w\le1$ by unordered-pair counting. No opposing example to that sign exists at two.

| Family | Cyclic core | A | B | Old slot sign |
|---|---|---|---|---|
| Two attached paths | yes | no | no | no for $q>2$, yes at two |
| One deleted unit arc | no | yes | yes | yes |

Both are infinite at each cutoff, strong, prime, irregular in both degrees and nonnormal. A module means a set with identical incidences to and from each outsider. Prime excludes proper nonsingleton modules. A difference between in- and outdegree at one vertex excludes normality by the diagonals of $AA^\top,A^\top A$.

**Two attached paths.** Start with the cyclic interval on $n=qd+1$ labels $0,\ldots,qd$, $d\ge3$. Attach two paths
$0\to y_{h,1}\to\cdots\to y_{h,q-1}$ for $h=1,2$. Each $y_{h,t}$ also sends to $1,\ldots,(t+1)d$, omitting the last index for $h=2$. These are all the edges. A path excursion from zero advances at most its length times $d$ before returning to the core. Therefore a closed walk of length at most $q$ would advance a positive amount below $n$ divisible by $n$. Strength follows from the unit steps and the paths. The two initial path vertices have sole predecessor zero, precluding any successor permutation. The core law $p$ works because every outsider receives at most one core arc. Moreover $Mp$ is one on the core and strictly larger on every outsider. Pairing forces every passing dual to vanish off the core, excluding B. Vertex 1 receives all path vertices, and zero has two extra exits but unchanged indegree.

The core is prime. In any proper module choose a member $i$ with $i-1$ outside. Then the module lies in $[i,i+d-1]$ cyclically. For any other member $i+t$ the outsider $i+d+1$ receives from it and misses $i$. A module of the whole graph meeting the core in two vertices therefore contains the core, then all path vertices since their core successor sets are nonempty and proper. With one core vertex and a path vertex, an outside core predecessor of that core vertex other than zero distinguishes them. Pure path subsets are distinguished by the distinct core successor sets.

For $q>2$ use $w=(1-e)p+e\,\mathbf e_{y_{1,q-1}}$, $e=1/8$. Then $\min Mw\ge1-e$ and
$w^\top Mw\ge(1-e)^2+e^2+e(1-e)q(1-1/n)$. The left side of (20) exceeds $q$ by at least
\[
 e\big[(3/4)(q-2)-(7/4)q/n\big]>1/48 .
\]
Mix in $1/(200q)$ uniform probability on the full graph. The left side retains at least the square of the retained fraction times its old value, still above $q$. This defeats even adaptive ordering. The core law is unaffected by the chosen prices.

**One deleted unit arc.** On $n=(q+1)D+1$ labels take cyclic steps $1,\ldots,D$, $D\ge2$, deleting $0\to1$. Step $D$ alone is strong since $\gcd(D,n)=1$. Girth exceeds $q+1$ by advance, excluding a cyclic core, which would contain a $(q+1)$-cycle. The farthest map is addition of $D$, and A follows. Irregularity and nonnormality follow at zero and one. In a strong graph any proper module has an external predecessor, so it lies in a window of $D$ labels. For two members $r,r+j$ in that window with $0<j<D$, the outsider $r-D$ sees the first alone. This proves primality.

All offsets $D+1,\ldots,qD$ have distance $\lceil t/D\rceil$ and reverse distance $\lceil(n-t)/D\rceil$, with sum $q+2$. The advance bound is necessary and attained by using maximal steps with at most one smaller step. If the latter is one it can be placed at two different tails, avoiding the deletion. These $(q-1)D$ middle positions per column already prove B at uniform weights. Finally $2w^\top Mw+(q-2)\min Mw\le q$ holds even before deletion. To see this let $f$ add $D$ and write $s_i=(Mw)_i$ for the intact interval. For every root $i$ its predecessor set, itself and the outgoing sets at $i,fi,\ldots,f^{q-2}i$ are disjoint. Multiply the mass bound by $qw_i$ and sum, using equality of the weighted incoming and outgoing totals. This gives
\[
 q\ge 2w^\top Mw+\sum_{j=1}^{q-2}\sum_i w_i s_{f^ji}
       +\tfrac12\sum_{j=1}^{q-2}\sum_i(w_i-w_{f^ji})^2 .
\]
The squares use that each $f^j$ is a permutation. Dropping them proves (20), preserved under deletion.


## 9. Exact replay and closure scorecard

Run from the repository root.

~~~sh
OMP_NUM_THREADS=1 /usr/bin/time -v /home/brielms/.venvs/dag_ch/bin/python -u -B -W error research/dag_ch/astra_datg110_last_integer_step_stability_bridge_and_line_strips_strike22_allq/verify_astra_datg110.py
~~~

The recorded final run exited 0 with no warnings, 3.70 seconds elapsed, 14,784 KiB peak RSS and no bytecode cache in the directory. The script uses integer arithmetic, rational numbers and gcd. It reads no input files and uses no solver, randomness or network.

**Uniform parameter checks.** The 46 named checks in the verifier cover (2)–(12), including both odd-radius roundings, the short-horizon reserve, the large-shell count, the sampling moment, both compression costs, the first-step loss and the margin before restoring the diagonal. They are certificates on a continuous parameter interval. First replace $q^{-1/2}$ by its upper bound $s^3/100$ in error terms, and $q^{-1}$ by its square. In positive lower bounds use $l/q\ge(1-1/q)/2$, $h/q\le s+1/q$, $h/q\ge s$ and $a\ge1-(1+8s)s^6/10^4$. After clearing positive denominators the difference has a finite Laurent expansion $\sum_{j\ge m}c_js^j$. The verifier proves
\[
 c_m+\sum_{j>m,\ c_j<0}c_j(1/40)^{j-m}>0 .
\]
Multiplying by $s^m$ proves the required sign throughout. For example the sampling error becomes at most $7\cdot168^8(s^3/100)^7/s^{16}$. The strict weighted margin uses $4/q<s/2$. Cutoff values are computed by integer powers. Basic combinatorial implications such as cycle lifting remain paper arguments.

| Finite control | Count | What was checked |
|---|---:|---|
| Restricted shell cuts | 870 | Two cycles in substitution at $20\le q\le48$, unrestricted and external first-step balls, opposite reaches and the exact odd/even gain |
| Ordered inputs | 17,096 | All labeled sinkless oriented graphs up to order five at applicable free cutoffs, completion, sharp inequality on these inputs and folding for $q\ge3$ |
| Contractions | 51,288 | Three choices of targets per input, including simultaneous group-to-group edges |
| Folding obstructions | 33 | Actual reach increase and the $d/4$ loss of this menu |
| Merging grids | 66 | Both versions of the block example, an interior grid phase and endpoint spans |
| Prime separation graphs | 96 | Both graph families at $2\le q\le17$, distances, degree irregularity, module closures, and the respective laws or failure witnesses |
| Slot controls | 618 | Pointwise identities, quarter-cell deletions and oscillating endpoints at several resolutions |

In the cycle control each point has mass $1/(q+2)$, and omitting the internal first step gives gain $2l/(q+2)$. At odd $q$ the integrated gain on a restricted shell is $d^2-1/(q+2)^2$ with $d=q/(q+2)$. At even $q$ it is $d^2+q/(q+2)^2$. This is a reason to retain the finite errors. The controls lie below the analytic cutoff. Some slot row profiles test algebra alone, without presuming they come from free children. Primality uses the smallest module containing each pair, adjoining outsiders with unequal incidences until closure. An already certified pair shortcuts the calculation. None of these samples is used to infer an infinite family theorem.

| Question | Conclusion |
|---|---|
| Weighted last integer step | Loss $1/4+O(q^{-1/6})$ proved, including an explicit half-unit range. Vanishing loss and literal CH remain open. |
| Global stability | Two charts, exceptional tails and a sharp leading band factor two. Exact equality rules out general localization to width $(1+o(1))/q$ or cut error $o(1/q)$. |
| Ordered line | Improved unconditional large-$q$ upper bound and sharp translated-grid class. No general proof or counterexample to $R+1\ge(q-1)d$. |
| Coupled boundaries | Pointwise inequality and strict extension for $q>2$, exact cancellation on repeated arbitrary children, and a separate constructive law. Universal zero excess remains open. |
| Separations | Both directions against A and positive-law B at every cutoff. Both directions for the independent test against (20) at $q>2$. The old sign cannot fail at two. |
| Formal status | Paper proofs and exact arithmetic replay only. No Lean claim. |


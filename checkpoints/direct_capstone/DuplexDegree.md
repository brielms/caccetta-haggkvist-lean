# An explicit degree bound from the two directions of a nonedge

**Theorem.** Every nonempty finite digraph without a directed closed
walk of length one, two or three has
$$
             \delta^+\le 0.342699\,(n-1).
$$
For arbitrary nonnegative vertex weights $w$, some vertex $i$ has
$w(O_i)\le 0.342699\,(w(V)-w_i)$. Here $O_i$ denotes the set of
successors of $i$. There is no indegree assumption.

For a loopless digraph with $n,r>0$ and minimum outdegree at least $r$,
`literal_CH3_of_duplex_cap` proves the cycle bound $\lceil n/r\rceil$ when
$342699(n-1)<1000000r$. The interval from $1/3$ up to the new
coefficient remains open.

[DuplexDegree](DirectCH/DuplexDegree.lean) proves the rational coefficient
and checks that its distance below the [cubic root](PathCubic.md) exceeds
$289/10^8$. The older constant $0.34270185$ and its literal and
weighted corollaries are retained. The stronger estimate uses the
incoming mass of the very arcs whose outgoing mass is being bounded.

## The product inequality

Write $A$ for the arcs and $E$ for the **ordered** distinct nonadjacent
pairs. Write $m(F)=\sum_{ij\in F}w_iw_j$ and $Z_i$ for the nonneighbors
of $i$, excluding $i$ itself. Work with positive weights.

Use the [coverage prices](DirectCH/SquareRate.lean) $h_{ij}$ at the
outgoing row $i$, charging for targets
$B_i(S)=O(S)\cap Z_i$ from $S\subseteq O_i$. On the reverse graph use
$g_{ji}$ at the incoming row $j$ for $i\to j$. Thus
$$
 \sum_{j\in S}w_j h_{ij}\le w(B_i(S)),\qquad
 \sum_{i\to j}w_i g_{ji}\le w(Z_j)
 \quad\text{(the second sum fixes }j\text{)}.
$$
[CrossSuffix](DirectCH/CrossSuffix.lean) gives equality in the first
inequality on every strict sublevel set of $h_{ij}$. For a square
$i\to j\to k\to l\to i$,
[SquarePrice](DirectCH/SquarePrice.lean) gives $h_{kl}g_{ji}\ge1$.

Suppose $h_{ij}\ge t>0$ on all arcs. For every ordered nonedge set
$$
 p_{ik}=\max_{i\to j\to k}\frac1{h_{ij}},\qquad q_{ik}=1-tp_{ik},
$$
with the empty maximum zero. Then
$$
 \boxed{\quad
  2t\,m(A)+\sum_{ik\in E}w_iw_k q_{ik}q_{ki}
       \le(1+t^2)m(E).\quad}                                      \tag{1}
$$
In particular all the products on the left are nonnegative, even
without completing the graph.

Here is the transfer proving (1). Fix $i$. For every path $i\to j\to k$
with $k\in Z_i$, the opposite-arc estimate gives $g_{ji}\ge p_{ki}$.
Consequently
$$
 \frac{(2-tg_{ji})_+}{h_{ij}}\le p_{ik}(2-tp_{ki}).
$$
At every positive threshold the source superlevel set has all its
targets in the target superlevel set. Apply the first coverage inequality
there and sum over levels. This is
[DuplexTransfer](DirectCH/DuplexTransfer.lean) and
[DuplexPath](DirectCH/DuplexPath.lean). It gives
$$
 2 w(O_i)-t\sum_{j\in O_i} w_jg_{ji}
 \le\sum_{k\in Z_i}w_k p_{ik}(2-tp_{ki}).
$$
Multiply by $w_i$, sum over $i$, and apply the incoming budget.
Expanding the product and swapping the ordered pairs gives (1) in
[DuplexProduct](DirectCH/DuplexProduct.lean).

## A lower bound from counting uncovered pairs

Normalize $w(V)=1$ and suppose all outgoing masses equal
$d\ge d_0=0.342699$. Use the exact numbers
$$
 \beta=0.342702,\quad t=1-\beta,\quad \epsilon=0.015,\quad u=t+\epsilon.
$$
The cubic theorem gives $d\le\beta$. For nonempty $S\subseteq O_i$,
some $j\in S$ has at most $\beta w(S)$ outgoing mass in $S$.
All its other exits lie in $(O_i\setminus S)\cup B_i(S)$ by
3-freeness. Thus $w(B_i(S))\ge t w(S)$, giving $h_{ij}\ge t$ by
the defining witness of each price.

Put $T_i=\{j\in O_i:h_{ij}<u\}$, $s_i=w(T_i)$ and
$L=\sum_i w_i s_i$. The set $T_i$ is tight for the prices, so
$w(B_i(T_i))\le u s_i$. On $Z_i\setminus B_i(T_i)$ we have
$q_{ik}\ge1-t/u\ge0.022$. The pairs missed in both orders have
mass at least $m(E)-2uL$. By (1),
$$
 0.022^2(m(E)-2uL)+2td\le(1+t^2)m(E).
$$
This forces $L>0.213$ since $m(E)\le1-2d$.
See [DuplexCut](DirectCH/DuplexCut.lean) and
[DuplexSupply](DirectCH/DuplexSupply.lean).

## Raising the intermediate price on a small set

Write $I_k$ for the parents of $k$ and
$\ell_k=\sum_{j:k\in T_j}w_j$ for their selected mass. For
**every** $Z$ of mass $z\le0.253$,
[DuplexRaise](DirectCH/DuplexRaise.lean) proves
$$
 \sum_{k\in Z}w_k\big(w(I_k)-t w(Z_k)-\ell_k\big)\le0.0009. \tag{2}
$$
Here $Z_k$ still denotes the distinct nonneighbors of $k$.

Keep endpoint weights $w$ and use intermediate weight
$v_k=w_k(t+\epsilon 1_Z(k))$. Outside $T_i$ the whole increased
price is already paid by $h_{ik}$. Inside $T_i$ the increase on
$Z$ can cost at most $\epsilon w(T_i\cap Z)$. Thus for every cut
$S\subseteq O_i$,
$$
 v(S)\le w(B_i(S))+\epsilon w(T_i\cap Z).
$$
Apply the [mixed path bound](PathCubic.md) and expand in $\epsilon$.
The left side of (2) is at most
$$
 \frac{(1+t^2)(1-2d_0)-2td_0+\epsilon^2 z^2}{2\epsilon}.
$$
The term $z^2$ bounds the nonedge mass inside $Z$. The small size
of the region makes the error small enough.

## Bounding every selected row

Fix $i$ and write $S=T_i$, $s=w(S)$, $C=(O_i\setminus S)\cup B_i(S)$.
For $j\in S$ put $D_j=w(O_j\cap S)$. Every exit from $j$ belongs
to $S\cup C$, so $D_j\ge(1-u)s+w(C\setminus O_j)$.
The [local surplus bound](DirectCH/AdaptiveLocal.lean) inside $S$
bounds $\sum_{j\in S}w_j(D_j-(1-u)s)$ by
$(1+1/(t(1+t)))\epsilon s^2\le0.029s^2$.
[DuplexInterior](DirectCH/DuplexInterior.lean) obtains
$$
 \sum_{j\in S}w_j D_j\le0.357s^2,\qquad
 \sum_{k\in C}w_k w(S\setminus I_k)\le0.029s^2.              \tag{3}
$$

For $s>0$ take $Z=\{k\in C:w(S\setminus I_k)\le0.327s\}$.
By (3), $w(C\setminus Z)\le0.089s$. A vertex of $Z$ cannot point
to a member of $S$, as it would have to miss all the latter's
successors in $S$ to avoid a triangle.

For $j\in S$ such that $\epsilon s_j\le0.0535s$,
[DuplexBoundary](DirectCH/DuplexBoundary.lean) proves
$$
            T_j\cap Z=\varnothing,\qquad s_j\le D_j+0.089s. \tag{4}
$$
Indeed $B=T_j\cap Z$ has mass at least $s_j-D_j-0.089s$.
If nonempty, its closed outgoing neighborhood weighs at least
$d+t w(B)$ by the cubic inside $B$. This neighborhood lies in
$O_j\cup B_j(T_j)$ and misses $O_j\cap S$. Consequently
$D_j\le t(s_j-w(B))+\epsilon s_j$. Substituting the lower bound on
$w(B)$ contradicts $D_j\ge(1-u)s$.

Suppose $s>0.277$. Now (4) applies to every $j\in S$ since
$s_j\le\beta$. From $d-\beta s\le w(C)\le d-(1-u)s$ we have
$0.194\le z\le0.253$. Every arc into $Z$ from $S$ is unselected.
In particular $w(I_k)-\ell_k\ge s-w(S\setminus I_k)$ on $Z$.
Use $w(Z_k)\le1-d_0-w(I_k)$ in (2) and sum the losses via (3).
[DuplexCap](DirectCH/DuplexCap.lean) obtains
$$
 z\big((1+t)s-t(1-d_0)\big)\le0.0009+(1+t)0.029s^2.
$$
Even with $z=0.194$ the left side is strictly larger on
$[0.277,\beta]$. The difference is concave, so checking both endpoints
suffices. Thus $s_i\le0.277$ for **every** $i$.

## The opposite bound on the same arc mass

With this improved cap, (4) applies whenever $s\ge0.078$.
Using (3) gives
$$
 \sum_{j\in T_i}w_j(0.277-s_j)
 \ge 0.277s-0.446s^2\ge0.211(s-0.078).
$$
The last comparison with the sum also holds for $s<0.078$ by
nonnegativity. Each $j$ can be selected only by its parents.
Expansion applied to $O_j$ gives $w(Z_j)\ge td$ and hence
$\ell_j\le w(I_j)\le1-(1+t)d\le0.433$. Summing over $i$ now gives
$$
            0.211(L-0.078)\le0.433(0.277-L).
$$
It follows that $L\le0.213$, contradicting the lower bound.
See [DuplexCollision](DirectCH/DuplexCollision.lean).

## Passing to the literal bound

Trim to constant outdegree and take uniform weights to obtain the
bound for the full order. The [lexicographic product argument](DirectCH/CubicDegree.lean)
replaces the order by the order minus one. The same
[weighted lift](DirectCH/CubicWeighted.lean) gives arbitrary
nonnegative weights.

[check_duplex_cap.py](check_duplex_cap.py) checks the arithmetic with
fractions on Colab. The first integer pair separating the two explicit
coefficient tests is $n=1104,r=378$. The older threshold on the right
side of $r>0.34270185(n-1)$ is $378.00014055$. The new one is
$377.996997$. This comparison concerns the two coefficient tests alone.

## Extension using one large indegree

**Update.** The [arc-price argument](FocusBounds.md) proves a stronger
statement in Lean. The original two hypotheses below imply
$400(h+1)+1267r\ge600n$ for the specified indegree $h$, so the
literal conclusion now follows from `literal_CH3_of_one_indegree`.
The proof below records the earlier method.

**Paper argument.** This extension is separate from the Lean bound above.
Suppose the minimum outdegree is at least $r\ge0.342n$ and some vertex
has indegree at least $0.427492n$. Then there is a directed cycle
of length at most three. To trim to $r$ exits, retain the arcs entering
the specified vertex. Each row has at most one such arc.

It suffices to show that every regular 3-free graph with normalized
degree $d\ge0.342$ has $w(B_i(O_i))>0.674d$ at every vertex, with
$w$ the uniform probability. Indeed the incoming neighborhood is
disjoint from $O_i$ and $B_i(O_i)$, so its mass is strictly less than
$1-1.674d\le0.427492$.

Keep $\beta,t$ as above. Fix a vertex and take $S=O_i$,
$C=B_i(S)$, $m=w(C)$. Suppose $td\le m\le0.674d$. The lower bound
always holds by the cubic inside $S$. As in (3) one obtains
$$
 D_j=w(O_j\cap S)\ge0.326d,\qquad
 \sum_{k\in C} w_k\,w(S\setminus I_k)\le0.0322d^2.
$$
Here the surplus coefficient is at most
$(1+1/(t(1+t)))(\beta-0.326)<0.0322$. Put
$Z=\{k\in C:w(S\setminus I_k)\le0.325d\}$ and $b=w(C\setminus Z)$.
Then $b\le(0.0322/0.325)d$ and no member of $Z$ points into $S$.

This time raise the price on $Z$ by $\theta=0.068$.
For a row $j\in S$, take any $U\subseteq O_j$ and write $B=U\cap Z$.
If $B$ is empty the basic cut bound pays. Otherwise $\Gamma(B)$
has mass at least $d+t w(B)$, lies in $O_j\cup B_j(U)$ and
misses $O_j\cap S$. Since $w(U\setminus B)\le D_j+b$,
$$
 w(B_j(U))-t w(U)
 \ge D_j-t w(U\setminus B)
 \ge \beta D_j-t b
 > \theta\cdot0.674d \ge \theta w(B).
$$
Thus no row in $S$ needs an allowance. On rows outside $S$ allow
$\theta w(O_j\cap Z)$. Expanding the mixed inequality as in (2)
gives
$$
 \sum_{k\in Z} w_k\big(w(I_k\cap S)-t w(Z_k)\big)
 \le \frac{(1+t^2)(1-2d)-2td}{2\theta}
     +\frac{\theta}{2}(0.674d)^2.
$$
For $a(d)=(1+t)d-t(1-d)$ the left side is at least
$$
 a(d)(m-b)-(1+t)(0.0322d^2-0.325db)
 \ge a(d)\,td-(1+t)0.0322d^2.
$$
The subtraction inside the parentheses credits the missing arcs already
spent on $C\setminus Z$. Here $0<a(d)<(1+t)0.325d$ throughout
$[0.342,\beta]$. Even using $0.342$ in the positive lower term
and in the upper numerator, and $\beta$ for both quadratic errors,
the lower bound exceeds the upper by more than $0.0005$.
The same Colab checker verifies this comparison exactly.

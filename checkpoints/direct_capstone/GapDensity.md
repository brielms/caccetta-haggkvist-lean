# A lower bound for all missing pairs

[AdaptiveDensity](AdaptiveDensity.md) strengthens this result by varying the intermediate prices. It gives more than $5r^2/4$ unordered pairs even when counting only those linked by two steps.

In an orientation with no directed triangle and minimum outdegree
$r>0$, let $\gamma$ count unordered pairs of distinct nonadjacent
vertices. Then
\[
                  2\gamma>2.384699\,r^2.                         \tag{1}
\]
This counts **all** nonedges. The [bound for pairs linked by two
steps](LinkedGaps.md) still applies to that smaller set.

The weighted statement uses the symmetric zero-diagonal matrix $E$
of nonedges. For any nonzero nonnegative prices $w$ satisfying
$(Aw)_i\ge r$ whenever $w_i>0$, the same lower bound holds for
$w^\top Ew$. The adjacency matrix $A$ has rows indexed by tails.

[GapDensity](DirectCH/GapDensity.lean) includes the weighted theorem,
the integer arc bound and a literal cycle test. If a loopless graph
of order $n$ with minimum outdegree at least $r$ has $m$ arcs, then
\[
            2m+2.384699\,r^2\ge n(n-1)
\]
suffices for a cycle of length at most $\lceil n/r\rceil$.

## The minimizing weights

Scale to $r=1$. Minimize $G=w^\top Ew$ on a fixed graph using
[GapMinimum](DirectCH/GapMinimum.lean). If an entry vanishes we can
pass to the positive support. If a vertex has no nonneighbor, its
successors form a nonempty proper set closed under outgoing arcs,
since a two-step exit could only be to a nonneighbor. Restricting to
this set also preserves feasibility without increasing $G$. Induction
on the order therefore lets us assume $w>0$ and $g=Ew>0$ throughout.
See [GapSupport](DirectCH/GapSupport.lean).

Write $d=Aw$, $W=\sum_i w_i$, $D=w^\top Aw$. At the minimum there are
multipliers $h$ satisfying
\[
         h\ge0,\quad h_i>0\implies d_i=1,\quad
         A^\top h=g,\quad \sum_i h_i=G.                           \tag{2}
\]
Indeed, for any signed vector $z$ take the minimum $t$ of $(Az)_i$
over rows with $d_i=1$. The direction $z-tw$ is feasible to first
order, so $g^\top z\ge t G$. There is at least one tight row, since
otherwise we could scale down. Finite minimax on the signed coordinate
tests expresses $g/G$ as a convex combination of the tight rows.
This is [GapMultiplier](DirectCH/GapMultiplier.lean).

## Two applications of path pricing

Take $a=171351/500000$, $c=1-a$. The same proof works with any
$0<a<1$ passing the [cubic test](PathCubic.md). The path theorem
with endpoint price $w$ and intermediate price $cw$ gives
\[
                    2W\le(1+c^2)G+2aD.                            \tag{3}
\]
For a subset $T$ of row $i$, the cubic theorem inside $T$ shows
that the weight of its second neighbors outside the row is at least
$c\,w(T)-(d_i-1)$. The total cost of the allowances $d_i-1$ is $D-W$.

For the reverse application the key identity from (2) is
\[
       (A^\top(w+h))_j=W-d_j-w_j.
\]
Fix $T\subseteq I_j$, where $I_j$ is the parent set of $j$, and put
$B=I(T)\cap Z_j$, with $Z_j$ the nonneighbors of $j$. Then
\[
             h(T)\le w(B)+a g_j+(Eh)_j+1-d_j-w_j.                \tag{4}
\]
To see this, retain the positive-$h$ part $U$ of $T$. If nonempty,
take a reverse cubic witness $i$ inside $U$ with price $p=w+h$.
The parents of $i$ lie in $I_j\cup B$, and $d_i=1$. Consequently
\[
 W-1-w_i\le a(p(U)-p_i)+p(I_j)-p(U)+p(B).
\]
Since $w(U)\ge w_i$, this implies
$c h(T)+d_j+w_j-1\le p(B)$. Now $h(T)\le g_j$ and $h(B)\le(Eh)_j$,
giving (4). Applying this argument to the whole of $I_j$ shows that
the allowance in (4) is nonnegative, covering $h(T)=0$ too.
[GapAllowance](DirectCH/GapAllowance.lean) proves this for every subset.

Use (4) on the reversal with endpoint price $w$ and intermediate
price $h$. The arc mass is $w^\top A^\top h=G$. Thus
\[
   2G\le G+h^\top Eh+2(aG+w^\top Eh+W-D-\|w\|^2).
\]
The cross term cancels because $h^\top Ah=h^\top Ew$. Counting
all ordered pairs with weights $h$ gives the final reverse bound
\[
     2(D-W)+2\|w\|^2+\|h\|^2\le (2a-1)G+G^2.                    \tag{5}
\]
Both directions are in [GapOpposite](DirectCH/GapOpposite.lean).

## The two bounds on total weight

Substitute (5) in (3). The result is
\[
         W\le U(G)=\frac{G(2-3a+3a^2+aG)}{2(1-a)}.
\]
The cubic theorem also gives $aW\ge1$. Using $2D+G<W^2$ in (3)
and completing a square therefore gives
\[
    1<(aW-1)^2+a(1-a)(2-a)G
       \le (aU(G)-1)^2+a(1-a)(2-a)G.
\]
[GapCap](DirectCH/GapCap.lean) proves both tests are preserved when
$G$ increases, so they hold for every feasible weighting. At
$G=2384699/1000000$ the last expression is strictly less than one
by rational arithmetic, proving (1).

## Checks and remaining gap

The [rational checker](check_gap_density.py) verifies (2) through (5)
on explicit pairs of prices, including nonuniform prices and a case
with a slack row. It also checks tight interval graphs. The prices
need only satisfy (2) at unit floor for these checks. No assumption
of global optimality is made in the checker. A separate Colab run
tested 63,276 parent subsets in 1,081 numerical examples. All proof
obligations are discharged in Lean independently of those computations.

For a regular example at order $3r$ the ordered nonedge count would
be $3r(r-1)$. A bound of $3r^2$ would settle cutoff three. The present
proof leaves a gap to that coefficient. Even a $1.001$ factor on the
outgoing counts of a tight interval is too small for (1) to reject.

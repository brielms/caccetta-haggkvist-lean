# Stationary cuts and a single incoming neighborhood

**CH(3) remains open here.** The [global threshold](StationaryLevel.md)
can fail on every level of one [connected example](LevelLimits.md).
Two changes address different aspects of that example.

* [FluxPeel](DirectCH/FluxPeel.lean) and [FluxBound](DirectCH/FluxBound.lean)
  bound the stationary mass crossing a cut. In the CH range every cut
  has a side to which the bound applies.
* [FluxLevel](DirectCH/FluxLevel.lean) and [FluxScore](DirectCH/FluxScore.lean)
  use a level among the predecessors of one vertex. This lets a vertex
  receive credit for where it sends its mass. The local test works on
  the connected example and a stronger variant below.

The general inequalities and reductions are in Lean. The examples are
paper arguments with a [rational checker](check_stationary_flux.py).
All examples have $n>3r$.

## How much stationary mass must cross a cut?

Let $D$ be 3-free and $r$-out-regular, with $r>0$ and stationary law $p$
for the uniform outgoing walk. If $2|S|\le3r$, then
$$
  \frac1r\sum_{i\notin S,\ j\in S,\ i\to j}p_i \ \ge\ \frac{p(S)}5.
$$
Stationarity makes this equal to the corresponding outward flow on the
left. Thus for $n\le3r$ the flow across any cut is at least one fifth
of the smaller stationary mass. Choose the smaller side by **cardinality**
to apply `fifth`, then decrease its mass to the smaller of the two masses.

Here is the 3-free step. For nonnegative weights $y$ let
$Y=\sum_S y_i$, $L_i=\sum_{j\in S\cap N^+(i)}y_j$ and
$E=\sum_S y_iL_i$. For $\max_{i\in S}L_i\le B\le Y$ with $B\ge0$,
`internal_energy` proves
$$
 4E+(Y-B)^2\le 2Y^2.
$$
Erase zero weights for free. Otherwise apply weighted Seymour to the
reversed induced graph on $S$. For the selected $v$, the second
predecessors are disjoint from the successors by 3-freeness. Hence
$y_v+2I_v+L_v\le Y$ for internal predecessor mass $I_v$. Removing $v$
loses $y_v(I_v+L_v)$ in $E$. The new cap is $\min(B,Y-y_v)$.
The loss in the squared correction is at most $2y_v(Y-B)$, which gives
the induction.

Take $X=\sum_S y_i^2$. The mass $B$ of the largest $\min(r,|S|)$
coordinates bounds every row. With $C=Y-B$, Cauchy on these coordinates
and the at most $r/2$ others gives $B^2+2C^2\le rX$. Consequently
$$
 16(rX-E)-4BY\ge (2B-5C)^2+3C^2.
$$
For the cut take $y_j=\sum_{i\in S,\ i\to j}p_i$ and
$z_j=\sum_{i\notin S,\ i\to j}p_i$. Then $r p_j=y_j+z_j$ and
$rX=E+\sum_S z_i L_i\le E+B\sum_S z_i$. Thus $Y\le4\sum_S z_i$,
including when $B=0$ since then $Y=0$. This proves the bound.

## Keeping each row's own price

Write $f_i=d_i^-+|N^{++}(i)|-2r$ and $H=\{i:p_i>b\}$. For any
nonnegative target prices $y$ supported on $T$,
$$
 \sum_{i\in H} f_i\sum_{j\in T\cap N^+(i)}y_j
 =\sum_{j\in T} y_j\sum_{i\in H\cap N^-(j)} f_i.
$$
A nonnegative left side and positive total row price give a nonempty
paying set on the right (`local_of_price`). Unit prices on all vertices
recover the old level test. Unit prices on $H$ give the internal outdegree
test. In the CH range every $f_i\le n-1-3r<0$, so a single such set
suffices. `literal_CH3_of_stationary_head` only asks for this on first
failures, with the proper-subset induction hypothesis available.

For the quantitative version take $b>0$, $S=T=H$ and
$y_j=\sum_{i\in H,\ i\to j}(p_i-b)$. Each outside predecessor has
$p_i\le b$. Therefore
$$
 r(p_i-b)\le y_i+b(d_i^- -r).
$$
Multiply by $L_i$ and sum over $H$. The left becomes $rX$ and the
first term on the right gives $E$. So, writing
$Q=\sum_H (r-|N^{++}(i)|)L_i$, a sufficient comparison is
$$
 bQ\le rX-E.
$$
With $\sum_H L_i>0$, either of the following implies $n>3r$.

* `order_of_peeling` uses $4bQ+2Y^2\le 4rX+(Y-B)^2$.
  Here $B$ may be the actual maximum row price and $H$ has no size limit.
* `order_of_small` uses $2|H|\le3r$ and $4bQ\le Y L_j$ for some $j\in H$.
  This uses the same estimate as the one-fifth bound.

The missing argument is to force one paying predecessor set in every
first failure. The two sufficient comparisons can both fail, for
example if no level has a positive internal price.

### Where the quadratic correction matters

Start with the cyclic interval graph on 7 slots with steps 1 and 2.
Use sizes $(126,127,115,108,126,137,92)$, complete joins along the arcs
and internal cyclic interval fillers up to outdegree 263. Each internal
degree $d$ has $3d$ strictly smaller than its slot size. Any short cycle
would either lie in one slot or project to a short closed walk. This
gives a 3-free graph of order 831. At the third largest stationary value
$b$, the strict upper level consists of slots 2 and 6, indexed from zero.
Its unweighted score is $-230$. Divide the law by $b$ so the threshold
is 1. Exact comparisons in the checker give
$$
 rX-(Y^2-X)/2 < Q < rX-Y^2/2+(Y-B)^2/4.
$$
Even the orientation estimate with the diagonal excluded misses this
level. Weighted Seymour pays it.

### Why the head must be chosen

In the 37-vertex, 11-out-regular graph in `peak` the unique stationary
maximum is the singleton in slot 1. Among its predecessors the two
nonempty levels have scores $-8,-2$. A head in slot 2 has a level of
score $+3$ consisting of that singleton. Fixing the maximum as the head
would lose the certificate. The checker verifies the stationary
equations, the absence of short cycles and the slot counts.

## Revisiting the sparse obstruction

Use the notation and connecting edits of [LevelLimits](LevelLimits.md).
For an upper level $H$, let $U=\sum_H f_i$ and
$V=\sum_H f_i|N^+(i)\cap H|$. In the old example the third level takes
the top type of $B'$ and the first two types in the first group of $A$.
The internal outdegrees on these three parts are $1566,3882,3875$.
Before the last blowup and edits,
$$
 U=-98892,\qquad V=1858562928.
$$

Let $K$ be the last blowup factor, $R$ the degree before it, $d$ the
previous maximum indegree and $e$ the number of redirected arcs. All
levels are preserved. As in LevelLimits the change in the score vector
has total absolute value at most $L=e(2+K(R+d))$. Internal outdegrees
change in total absolute value by at most $e$. Since they are at most
$KR$ and the old scores have absolute value at most $2KR$ on these
graphs, the post-edit totals differ from $K^2U,K^3V$ by at most
$L, KR(L+2e)$ respectively. The positive weighted score survives.
For the optional prime lift with $s=3k+1$ the new internal outdegree is
$(s-1)c_i+k$ for old internal outdegree $c_i$. Each lifted score is
$s f_i+3KR-d_i^-\ge s f_i$. The checker verifies that even the lower
bound $s^2((s-1)V_{\rm edited}+kU_{\rm edited})$ is positive.

### Breaking the internal outdegree test too

Use $t=598$ in $A$, $R=16752$, $m=349$, $K=10^9$ and 35 groups at
heights $(3800-j)/3800$. Use $3800$ and $3800-j$ redirected tails in
each exchange. Starting with the highest type of $B'$, keep the running
totals $U,V$. Let $u,v$ be the largest respective prefix totals in
one copy of $A$. In the next group take
$\min(\lfloor-9U/(10u)\rfloor,\lfloor-9V/(10v)\rfloor)$ copies.
Then update both totals by the complete copies. The checker verifies
the disjoint ranges, all 144 levels, the total of 6411 copies and
the error bounds after connection. **Every level has both scores
strictly negative.**

For a local witness take the second level and any non-receiving head
in a type 1 slot of a first-group copy of $A$. Its incoming set is
unchanged. The only predecessors above the threshold in its own
component are of type 1. There are $K(7t+2)$ of them, each with
pre-edit score $3K$. The global error bound already gives
$3(7t+2)K^2-L>0$. Thus this head succeeds where both sums fail.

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

### What this estimate cannot supply

The exact loss in the comparison can be read off before applying any
bound on internal arcs. Put $a_i=\sum_{j\notin H,\ j\to i}(b-p_j)$.
Stationarity gives $r(p_i-b)=y_i+b(d_i^- -r)-a_i$. Hence
$$
 rX-E-bQ=b\sum_{i\in H} L_i f_i-\sum_{i\in H} L_i a_i.
$$
The last sum is nonnegative. Even evaluating $E$ exactly leaves the
original local score with a deduction. In a putative first failure the
right side is at most $-b\sum_H L_i$. Thus improving only the one-fifth
constant or optimizing prices cannot supply the missing upper bound on
$Q$. A proof along this route needs an independent estimate involving
the actual two-step reach sets.

There is also an obstruction to using weighted Seymour as a black box
to choose the head. Let $G$ be the nonedge matrix minus the adjacency
matrix. It is false that for each $x\ge0$ some nonempty local level has
nonnegative sum of $Gx$, even allowing the head to depend on $x$.
Here are exact reproduction data. Take the directed four-cycle, replace
its first vertex by the 15-slot graph with the following outgoing bit
masks (bit zero denotes slot zero), and number the remaining cycle
vertices 15 through 17, in order.

```text
126 228 232 496 482 960 1920 3840 7680 15360 30720 28673 24583 16415 63
```

Write $A$ for this 18-slot adjacency matrix. Use the following slot
sizes $w$ and total prices $z$, respectively.

```text
2787880 739540 1048240 945340 636640 2270440 2700820 3004300 343000 2465380 2557360 2903140 1230100 1757920 2526700 27953851 27906214 27922093
43350 0 6581 1391 0 16021 49646 16093 0 10392 39028 33534 590 2782 30634 249858 250051 250047
```

Use complete joins and the internal interval graph of degree
$d_i=(w_i-1)/3$ in each slot. The base is 3-free and
$(I+3A)w=111672493\,\mathbf1$, so the order is 111698958 and the
outdegree is 37224164. With price $x=z_i/w_i$ per vertex the internal
contributions cancel, giving $g=(J-I-2A-A^\top)z$ on the slots.
For $P=A^\top\operatorname{diag}(w)+\operatorname{diag}(d)$ the
positive solution of $Pp=37224164p$ has decreasing slot order

```text
13 8 5 2 10 0 11 16 7 17 6 14 15 1 9 12 3 4
```

For each row $j$ of $P$, sum $P_{ji}g_i$ in this order, recording a
prefix only when $P_{ji}>0$. The largest of the 119 recorded sums is
$-457332$ by exact arithmetic on Colab. This specifically rules out
the arbitrary-price approach. The actual CH score includes the
indegree term, and the example lies above the CH threshold.

## How much variation actually breaks the local test?

[Exact certificates](check_anchored_prices.py) give the following
separation on the 18-slot graph above and on a strongly connected prime
extension. The bounds below apply to these two examples. Write
$D_i=d_i^--r$ and take $G=B-A$, where $B$ is the second-neighborhood
matrix. The same results hold with the nonedge matrix in place of $B$.
Use the original stationary order throughout.

| Quantity summed on a local level | Allowed prices per vertex | Conclusion on each graph |
| --- | --- | --- |
| $Gx$ | $0.03\le x_i\le1.97$ | Some level pays for every choice |
| $Gx$ | $0.019\le x_i\le1.981$ | One price makes every level strictly negative |
| $Gx+D$ | $0\le x_i\le2$ | Some level pays for every choice |

Thus for the unadjusted test the first radius around the counting
price at which failure can occur lies between $0.97$ and $0.981$.
The third row retains the actual indegree contribution. Its value at
$x=\mathbf1$ is the CH score $f$.

**Checking all prices.** Let $C$ be the matrix whose rows indicate the
nonempty local levels. For a nonnegative combination $\gamma^\top=u^\top C$,
the least value of $\gamma^\top(Gx+D)$ over $|x_i-1|\le a$ is exactly
$$
  \gamma^\top(G\mathbf1+D)-a\|G^\top\gamma\|_1.
$$
Each coordinate independently takes the endpoint opposite to its
coefficient's sign. The checker supplies 15 multipliers for the first
row with $D$ omitted, an explicit price vector for the second, and
14 multipliers for the last row. Positive margins in rows one and
three imply an actual paying level. Equivalently the last certificate
uses the indegree contribution to pay twice the sum of the negative
parts of $G^\top\gamma$.

**Why the quotient check suffices.** Cyclic rotations inside each slot
act transitively on its vertices. The same holds in the lift by lifting
these rotations and rotating every new fiber by the same amount.
These automorphisms preserve the stationary values and permute the
local levels. If a price made every level strictly negative, its average
over the group would still do so and would be constant on each slot.
This proves the claims for prices that may vary within a slot as well.

**Prime extension.** Use the [matching deletion](LevelLimits.md#optional-prime-extension)
with $k=10^9$, $s=3k+1$. On slot-constant prices let $O,P,B$ now denote
the quotient out-, in- and second-neighborhood counts before the lift.
The new counts are
$$
 O'=(s-1)O+kI,\qquad P'=(s-1)P+kI,\qquad B'=sB+O+kI .
$$
The omitted matched successor is reached through an internal step.
Every original second neighbor contributes all $s$ copies, since an
intermediate index can avoid both endpoint indices. The internal
interval graph contributes $k$ second neighbors. The same stationary
vector therefore works up to normalization, since $P'p=((s-1)r+k)p$.
The nonedge matrix on the lifted slots is the total slot-size matrix
minus $I+O'+P'$. The two versions of the test are checked separately.

The obstruction rules out removing the indegree term while allowing
arbitrary prices even if the proof assumes primeness. Constructing the
last certificate on a general first failure remains open.

[Shared payment](SharedPayment.md) determines the coefficient needed
for CH and gives a limit on this repair. Even with the indegree term,
stationary local levels cannot handle an arbitrarily small fixed
price interval around one on all strong prime examples. An explicit
distribution outside that restriction pays the full interval from
zero to one on the same family.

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

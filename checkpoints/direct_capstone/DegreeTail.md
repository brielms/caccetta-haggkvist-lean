# CH at cutoff three through order 47

Let $n,r>0$, $n\le3r$, and let $G$ be a loopless digraph of order $n$
with minimum outdegree at least $r$.

**[RowOrders](DirectCH/RowOrders.lean) proves that $G$ has a directed
cycle of length at most $\lceil n/r\rceil$ whenever $n\le47$.**
The theorem is `literal_CH3_through_47`. There is no assumption on
indegrees, regularity, or the number of rows above the minimum.

The longer range in `literal_CH3_of_rounded_orders` depends on the
remainder of $n$ modulo three. Here $r_0=\lceil n/3\rceil$ is the
smallest eligible degree. The theorem allows every $r\ge r_0$.

| Order | Last order from the [earlier coefficient](DuplexDegree.md) | Last order in this range | Last $r_0$ |
|---|---:|---:|---:|
| $n=3r_0$ | 36 | 45 | 15 |
| $n=3r_0-1$ | 71 | 83 | 28 |
| $n=3r_0-2$ | 106 | 121 | 41 |

For instance, $(39,13)$ and $(45,15)$ are covered. The first pair
outside these ranges is $(48,16)$. Other tests apply beyond the table,
including the degree distribution test below. **Full CH(3) remains open.**

## Integer ratios inside rows

[IntegralRows](DirectCH/IntegralRows.lean) gives a test for all orders.
Assume there is no directed cycle of length at most three and trim to
constant outdegree $r$. Take $t\ge0$ such that on every 3-free graph
of order $1\le m\le r$ with minimum outdegree $d$,
$$
                       tm+d\le m.
$$
In the outgoing neighborhood $O_i$ choose a nonempty subset $T$.
Some $j\in T$ has at most $(1-t)|T|$ successors there. At most
$r-|T|$ others are in $O_i$. The remaining successors cannot equal
or point to $i$. Thus the set of nonneighbors of $i$ reached from $T$
has size at least $t|T|$.

Use the [two-price path inequality](PathCubic.md) with endpoint price one,
intermediate price $t$ and zero row allowances. There are $nr$ arcs and
$n(n-1-2r)$ ordered nonedges. Cancel $n$ to get
$$
                 2tr\le(1+t^2)(n-1-2r). \tag{1}
$$
For the arithmetic test `literal_CH3_of_integer_ratio`, it suffices
to check $tm+d\le m$ on integer pairs with
$500000d+171351\le171351m$. The cubic theorem supplies that premise.

* For $m\le15$ these integer inequalities give $d\le4$ and $3d+1\le m$.
  Hence $13d\le4m$. Use $t=9/13$.
* For $m\le28$ they give $d\le9$ and $3d+1\le m$.
  Hence $28d\le9m$. Use $t=19/28$.

At $n\le3r-j$, (1) requires
$(1-t)^2r\ge(1+t^2)(j+1)$. The first choice excludes $r\le15$
at $j=0$, and the second excludes $r\le28$ at $j=1$.
These jointly settle all orders through 47. Reuse that result inside
a row of size at most 41. Now $3d+1\le m$ gives $40d\le13m$,
so $t=27/40$ excludes $r\le41$ at $j=2$.

## A test on the full degree list

Write $d_i$ for the outdegrees. On every nonempty 3-free graph,
[the integer distribution theorem](DirectCH/TailBound.lean)
gives, for every natural $k$,
$$
 \sum_i\max\{0,\,2(k-d_i)-1\}
 \ \ge\ \frac{26}{25}n\left(k-\frac{171351}{500000}n\right). \tag{2}
$$
[Direct cycle tests](DirectCH/TailLiteral.lean) turn a violation
of (2) into the literal cycle conclusion. In particular, for
$n\le3r$ it suffices that at most $3n/20$ vertices have
$d_i<26r/25$. Take $k=\lceil26r/25\rceil$ and bound the left side
by $(3n/20)\,2(k-r)$. This contradicts (2).

For example take $n=7500$, with 1125 rows of degree 2500 and 6375
of degree 2600. This list passes the earlier scalar minimum and
mean bound below, as well as the tests obtained by subtracting
$i$ from the $(i+1)$st smallest degree and applying the earlier
coefficient at order $n-i$ when feasible. It violates (2) at 2600.
The comparison concerns the degree list alone.

## From minimum and mean to a lower tail

Use probability weights $w$, the outgoing mass $d_i=w(O_i)$, and
$\alpha=13/25$, $\beta=171351/500000$.
[The weighted theorem](DirectCH/TailBound.lean) selects masses
$0\le z_i\le w_i$ totaling $\alpha$ with
$$
             \sum_i z_i(d_i+z_i/2)\le\alpha\beta.
$$
The extra term accounts for taking the first $z_i$ units of the
interval $[d_i,d_i+w_i]$. The assertion also bounds the mean
outgoing mass on the cheapest 52 percent when the diagonal term
is dropped.

Here is the optimization proving this. Work in the reverse graph so
the measured degrees are incoming masses. For every nonnegative $p$
of mass $P$, let $f$ be any lower bound on its outgoing loads $O_p(i)$
at positive coordinates. The input to [TailTransfer](DirectCH/TailTransfer.lean)
is the mixed inequality
$$
    \alpha\sum_i p_i(O_p(i)-f+p_i/2)\le P(\beta P-f). \tag{3}
$$
[AdaptiveLocal](DirectCH/AdaptiveLocal.lean) proves (3) because
$\alpha(1+1/((1-\beta)(2-\beta)))\le1$.

For a threshold $u$ write
$$
 H=\sum_i 2\int_0^{w_i}(u-d_i-v)_+\,dv,\quad
 z_i=\min(w_i,(u-d_i)_+),\quad b_i=(u-d_i-w_i)_+ .
$$
The integral here denotes the existing piecewise quadratic
`quadHingeTerm`. In particular $H=\sum_i(z_i^2+2z_i b_i)$.
[Minimize](DirectCH/TailMinimum.lean) $H-2\alpha u$ over probabilities
and real thresholds. Clamping the threshold to $[0,1]$ never increases
the objective. [Two variations](DirectCH/TailVariation.lean) at a
minimum give
$$
      \sum_i z_i=\alpha,\qquad
      O_z(i)\ge\alpha u-H+b_i\quad(w_i>0).
$$
For the first vary $u$ in either direction. For the second subtract a
small mass from vertex $i$ and renormalize both the weights and
the threshold. The Lean proof bounds the quadratic remainders directly.

Apply (3) with $p=z$ and $f=\alpha u-H$. The left side is at least
$\alpha H/2$, and the right side is $\alpha(\beta\alpha-f)$.
This proves $H\ge2\alpha(u-\beta)$ at the minimum and hence everywhere.
Choosing the threshold where the cut has mass $\alpha$ gives the
weighted result. Uniform weights and $u=k/n$ give (2).

## Where the sharp coefficient can still work

`literal_CH3_of_mixed_tail` shows that (3) at $\beta=1/3$ for
**any** fixed $0<\alpha\le1$ on all 3-free graphs suffices for full
CH(3). The choice of $\alpha$ matters. Take a tight circulant with
$3r+1$ vertices and steps $1,\ldots,r$, and send all vertices to a
new sink of mass $s$. Spread $1-s$ uniformly on the circulant.
For $0<s<\alpha$ the uncorrected mean on the lowest $\alpha$ mass is
$$
   \frac{\alpha-s}{\alpha}
       \left(s+\frac{(1-s)r}{3r+1}\right).
$$
As $r$ grows this exceeds $1/3$ for every fixed
$0<s<\alpha-1/2$. Thus $\alpha>1/2$ cannot give the sharp
coefficient. The case $\alpha=1/2$ stays open.

[The Colab checker](check_degree_tail.py) verifies the examples and
the arithmetic of the order ranges with exact fractions. The sink
example uses $r=2000$, $s=1/100$ and has uncorrected bottom-52-percent
mean $612003/1835600>1/3$. The examples are outside Lean.

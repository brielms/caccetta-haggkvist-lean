# A 3-free obstruction to the stationary Target C

For every integer $t\ge2$ there is a strongly connected, 3-free,
$r$-out-regular graph with $r=28t+8$ and $n=3r+4$ on which
[Target C](DirectCH/ResidualFlowCapstone.lean) fails. In particular
the graph at $t=2$ has 196 vertices and outdegree 64. For its unique
stationary distribution the exact excess is
$$
 \sum_v\alpha_v(d^-(v)+|N^{++}(v)|-128)=-1061/46865.
$$
This refutes the universal premise of `literal_CH3_of_targetC`.
It leaves the implication proved in Lean intact. It is consistent with
CH(3), since the order is above $3r$. The graphs have modules and are
not maximal. They do not refute restricted tests for prime maximal
first failures.

[Stationary levels](StationaryLevel.md) gives a prime variant at
812 vertices and a weaker test proved in Lean on this entire family.

### Lean proof

* [PeriodFour](DirectCH/PeriodFour.lean) proves 3-freeness and
  bounds the first two layers by the twice-widened cyclic intervals.
* [PeriodSum](DirectCH/PeriodSum.lean) and
  [PeriodCounts](DirectCH/PeriodCounts.lean) sum the four types and
  prove regularity, the order and the exact values in the last
  column of the table below.
* [PeriodTarget](DirectCH/PeriodTarget.lean) checks the stationary
  equations and proves the strict shortfall and four exclusions.
* [PeriodStrong](DirectCH/PeriodStrong.lean) proves strong connectivity
  and derives uniqueness from the exact Poisson theorem.
  [PeriodFin](DirectCH/PeriodFin.lean) transports to the literal
  `Fin n` vertex types. `PeriodFour.not_universal` is the negation
  of the premise of the original bridge, using `n = 196`.

## Construction

Use the directed interval circulant on $12t+4$ slots with steps
$1,\ldots,4t+1$. Give a slot its index modulo four as type.
Replace each slot by a cyclic interval graph with the indicated size
and internal outdegree. An arc between slots contributes all arcs
from the first block to the second.

| type $i$ | size $z_i$ | internal degree $d_i$ | indegree | second outdegree | sum minus $2r$ |
|---|---:|---:|---:|---:|---:|
| 0 | 8 | 1 | $28t+8$ | $28t+7$ | $-1$ |
| 1 | 7 | 2 | $28t+10$ | $28t+9$ | $3$ |
| 2 | 6 | 1 | $28t+8$ | $28t+9$ | $1$ |
| 3 | 7 | 0 | $28t+6$ | $28t+7$ | $-3$ |

There are all arcs to the next slot, giving strong connectivity.
A closed walk that changes slots needs at least four external moves
because $3(4t+1)<12t+4$. Inside a block $3d_i<z_i$.

Each vertex sees $t$ full periods and one extra slot of the next type,
so its outdegree is $28t+z_{i+1}+d_i=r$. Reverse the slot direction
to get the indegree. The second external layer consists of offsets
$4t+2,\ldots,8t+2$, so its size is $28t+z_{i+2}$. Internal second
neighbors add exactly $d_i$. The same formula holds for second
**in**-neighbors. An internal move and an external move cannot produce
a new second neighbor.

## Stationary weights

Give each vertex of type $i$ weight $h_i$ as follows.
$$
\begin{aligned}
h_0 &= 784t^3+784t^2+279t+42, &
h_1 &= 784t^3+840t^2+337t+56,\\
h_2 &= 784t^3+784t^2+307t+56, &
h_3 &= 784t^3+728t^2+253t+42 .
\end{aligned}
$$
With $H=\sum z_i h_i$, direct substitution gives
$r h_i=d_i h_i+tH+z_{i-1}h_{i-1}$. Thus
$\alpha_v=h_i/((3t+1)H)$ is stationary. The excess in Target C is
$$
 \frac{-8h_0+21h_1+6h_2-21h_3}{H}
 =-\frac{2(784t^3-392t^2-687t-147)}{H}<0 .
$$
Writing $t=2+u$ makes all coefficients of the cubic in parentheses
positive. The relative variation in $h$ goes to zero. Consequently
every fixed power of the stationary weights, normalized to total one,
eventually fails on the same family, since the limiting excess is
$(-8+21+6-21)/28=-1/14$.

The implications `targetC_of_bwdTriOnlyFeasible`,
`targetC_of_resBwdTriFeasible`, `targetC_of_mfTC` (every real
parameter), and `targetC_of_mfTC2` exclude those four universal
supplies. This does not address the Eulerian conjectures.

## Testing arbitrary vectors

The example at $t=3$ also excludes a proposed repair with a free
vector $s$ instead of the stationary distribution. This part is a
matrix calculation. Write $b_j=d^-(j)+|N^{--}(j)|$ and
$L_j=\sum_{i\to j}s_i$. Optimally dividing a budget $b_j$ among
the incoming arcs minimizes $\sum_{i\to j}s_i^2/p_{ij}$ at
$(\sum_{i\to j}|s_i|)^2/b_j$ by Cauchy–Schwarz, allowing the limit
at zero coordinates. Even using the weaker lower bound $L_j^2/b_j$
gives a negative definite form
$$
 Q(s)=\sum_j \left(2(b_j-2r)s_j^2-
              (b_js_j-2L_j)^2/b_j\right).
$$
The subspace of vectors constant on each type and its orthogonal
complement are invariant under $A$, $A^\top$ and $\mathrm{diag}(b)$.
On the first subspace the checker verifies the four leading principal
minors of $-Q$ are positive after dropping the common factor $3t+1$.
On the complement $\sum s_j=0$. The undirected graph of nonedges has
maximum degree 97. Therefore
$s^\top(A+A^\top)s\le96\|s\|^2$ by $2|xy|\le x^2+y^2$.
Since $181\le b_j\le187$ and $r=92$, Cauchy–Schwarz bounds the
subtracted sum below by $(181-96)^2\|s\|^2/187>6\|s\|^2$.
This proves strict negativity on the complement as well.

[check_period_four.py](check_period_four.py) checks the symbolic
stationary equations and builds the actual graphs at $t=1,2,3,4$.
Run the script on Colab with assertions enabled.

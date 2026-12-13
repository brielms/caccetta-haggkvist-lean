# Simultaneous contraction and reverse deletion

**CH(3) remains open.** The conditional theorem
`literal_CH3_of_pool` in [PoolThree](DirectCH/PoolThree.lean)
requires `RepairThrough n`. It suffices to supply one of two
certificates for each completed first failure with its actual pair of cut
prices. One certificate violates the quantitative terminal bound below.
The other is a partition with a common load making every merged row
strict, in either orientation. Existence in general remains unproved.

## How several merges help one another

Write $H=I+qA-J$, $P=H^{-1}$, $w=P\mathbf1$ and $W=\sum_i w_i$
on a shifted first failure. Thus $Hw=\mathbf1$.
Given a partition, draw $B\to C$ when some **one** vertex in $C$
is a successor of every vertex of $B$. Let $L_B$ be the union of
all such target cells. Every positive-length walk of cells has a
final vertex reachable in that length from every vertex of the
first cell. For a closed walk start at that final vertex.
[PoolContraction](DirectCH/PoolContraction.lean) thus preserves
$q$-freeness. Assigning cell sums preserves total mass and can only
increase the load of a singleton.

For a merged cell $B$, compare with any $i\in B$. A sufficient test
for retaining its strict row is

$$q\,w(O_i\setminus L_B)
\le w(B\setminus\{i\})+q\,w(L_B\setminus O_i).$$

In particular the last term can pay for a merge that fails in isolation.
If a smaller partition passes at all merged cells, minimality gives
a contradiction.

[PoolDual](DirectCH/PoolDual.lean) permits any $z$ with $Hz\ge0$.
Having $z(B)+qz(L_B)>\sum_i z_i$ simultaneously at all merged
cells suffices. A small positive copy of $w$ repairs the singleton rows.
By finite minimax each smaller partition therefore has a probability
$p$ on **merged cells only**, independent of $j$, satisfying

$$\sum_B p_B\big(P(B,j)+qP(L_B,j)\big)\le \sum_i P_{ij}
\qquad\text{for all }j,$$

where $P(B,j)=\sum_{i\in B}P_{ij}$.

## The gap from deleting the shared successors

For a complete directed rectangle $S\to R$ with $|S|\ge2$, collapsing
only $S$ gives $z(S)+qz(R)\le\sum_i z_i$ for every $Hz\ge0$.
Equivalently, at pivot $i$ and nonempty competing set $K$ excluding
$i$, the heads of $i$ missed by at least one member of $K$ have
$q$ times their mass at least $z(K)+(Hz)_i$. This holds separately
on every column of $P$. [PoolHall](DirectCH/PoolHall.lean) also puts
one extra unit at a shared successor and uses strictness at that
surviving vertex.

For nonempty $R$, [PoolDeletion](DirectCH/PoolDeletion.lean) gives
the stronger estimate

$$W-w(S)-q w(R)\ \ge\ q-1+\frac1{(q-1)|R|}.$$

Indeed $d=\mathbf1-\mathbf1_S-q\mathbf1_R$ gives $y=P^\top d\ge0$
by the column inequalities. Its total $Y$ is the left side.
At $t\in R$, the reverse equation gives $y_t+q y(N^-(t))=Y-(q-1)$.
Consequently $y(R)\le |R|(Y-(q-1))$.

If $(q-1)y(R)<1$, add a sufficiently large multiple of $y$ to the
positive reverse equalizer and delete $R$. In the reverse graph no
row of $S$ loses a successor. Every remaining row outside $S$ gains
one unit of slack per multiple before deletion and loses at most
$(q-1)y(R)$ per multiple from deletion. This gives strict feasibility
on a proper support, a contradiction.

At cutoff three let $T\subseteq R$ be a nonempty terminal subset of
the cheap row at $i$, with forward loss $b_i$. The terminal inequality
gives $w(T)\ge w_i+3b_i$. Combining the two bounds gives

$$w(S)+3w(R\setminus T)+3w_i+9b_i+2+\frac{1}{2|R|}\le W.$$

## Exact controls

Run [check_pool_contraction.py](check_pool_contraction.py) on Colab.
On the 27-vertex triangle control the all-ones load has unit slack.
Rows 20 and 25 both reach $\{1,\ldots,7,19\}$. The base rectangle
uses 26 of 27 units. The reserve pushes it above 28. This graph has
191 triangles and is outside the theorem's hypotheses.

The reserve alone does **not** reject the perturbed tight circulants
$C_{3r+1}(1,\ldots,r)$ for $2\le r\le8$. This stress test substitutes
$c=3(1+10^{-4})$ for the coefficient of the adjacency matrix. With
unit vertex weights, the row slack is $\delta=1+cr-(3r+1)$, so the
corresponding reserve in those units is
$\delta(c-1+1/((c-1)|R|))$. The checker enumerates all target sets
up to rotation and takes every possible parent of each. All margins
are positive. This tests a real-coefficient analogue outside the
integer-cutoff theorem.

For two prime maximal 3-free graphs, use primitive integer multiples
of $(I+3A)^{-1}\mathbf1$. Let $L=w_i+3w(O_i)$ be the constant
original row load. The table measures changes relative to $L$.
Both have $L<W$, so these examples test the gain mechanism only.

| Order | $W$ | $L$ | Best single merge with a common successor | Joint gains in order |
|---:|---:|---:|---:|---|
| 11 | 2952242 | 2459971 | −8242 | 205831, 600274, 62944, 241783 |
| 12 | 5323293 | 4436086 | −6326 | 359650, 1074952, 120745, 439777 |

In each graph use the four pairs $(1,3),(2,4),(6,10),(7,9)$ and
leave all other vertices single. Every nonempty proper subcollection
has a losing merged row. The checker enumerates all proper individual
merges with a common successor and checks the quotient return counts
for every nonempty subcollection.

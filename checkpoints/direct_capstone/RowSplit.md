# Splitting a common price by row

**CH(3) remains open.** [SplitThree](DirectCH/SplitThree.lean) gives a
family of linear tests. The full test is equivalent to the stronger
simultaneous row problem. The smallest nontrivial test uses two pieces
per row and suffices on all three controls below, including the 15-vertex
example left unresolved by the [quadratic test](RowProduct.md).

[Shared demands](RateThree.md) now tests all nonnegative right hand
sides together in one linear program per pivot. On the 15-vertex
example two individually feasible demands give incompatible bounds
on the same row choice.

## Where the shared price comes from

Write $H=I+3A-J$ and $F=I+2A+A^\top-J$. At a least failure of the
[simultaneous row problem](RowThree.md), take a completed graph and
minimize the set $S$ of rows using $H$ by cardinality. Let $B$ use
$H$ on $S$ and $F$ elsewhere. Earlier Lean results give
$$
 S\ne\varnothing,\qquad P=B^{-1}\ge0,\qquad (FP)_{j\ell}\le0
 \quad(j\in S).
$$
The graph is prime and strongly connected by
[ProductPrime](DirectCH/ProductPrime.lean).

Fix any candidate set $U\supseteq S$, any pivot $i\in S$, and **any**
nonnegative rates $h_j$. Put $b_i=1$, $b_j=h_j$ for $j\ne i$ and
$x=Pb$. Then $x\ge0$, $H_i x=1$, $F_i x\le0$, and every other row
satisfies one of the following alternatives.
$$
 \begin{array}{c|c}
 j\notin S& F_j x=h_j\\
 j\in S& H_j x=h_j,\quad F_j x\le0 .
 \end{array}
$$
Here $H_j$ and $F_j$ denote rows. In particular all vertices outside
$U$ use the first alternative. The rates may be chosen differently
for each pivot and each candidate set.

## A linear test for singleton blocks

Define $L$ to be the matrix encoding the following homogeneous
inequalities $Ly\le0$.
$$
 y\ge0,\quad H_i y\ge0,\quad F_i y\le0,\quad
 F_j y\le h_j H_i y\quad(\text{all }j),\quad
 F_j y=h_j H_i y\quad(j\notin U).
$$
Use both signs of an equality. Seek one $x$ with $Lx\le0$ and $H_i x=1$.
For every $j\in U\setminus\{i\}$ ask for a **separate** decomposition
$x=y_j+z_j$ satisfying
$$
 Ly_j,Lz_j\le0,\qquad
 F_j y_j=h_j H_i y_j,\qquad
 H_j z_j=h_j H_i z_j,\quad F_j z_j\le0.
$$
This is a single LP with quadratically many variables and constraints
for a fixed pivot and rates. In Lean, `Lift.hot` asks for a positive
level, equivalent to one by scaling. A genuine failure supplies all
these decompositions by putting the entire price on the correct side
of each split. The LP also permits both pieces to be nonzero.

One infeasible LP excludes $i$ from $S$. It suffices to exclude every
pivot at $U=V$. Alternatively, remove the excluded pivots and use the
additional equalities in the next tests. [SplitDepth](DirectCH/SplitDepth.lean)
proves that removing candidates cannot restore an excluded pivot.
The exact obligation `Eliminates` asks for at least one removable
pivot in each nonempty $U$. A surviving $S$ would violate it at $U=S$.

## Dual scores

For $j\ne i$ let $Y_j$ append $h_j H_i-F_j$ to $L$ and let $Z_j$
append both signs of $H_j-h_jH_i$ and the row $F_j$. For $U=V$ the
checker constructs nonnegative multipliers with
$$
 H_i=a^\top L+\sum_{j\ne i}g_j,\qquad
 g_j=u_j^\top Y_j=v_j^\top Z_j.
$$
The same score can have two different proofs. Applying its first
representation to $y_j$ and its second to $z_j$ gives $g_jx\le0$.
Hence $H_i x\le0$, a contradiction. [SplitDual](DirectCH/SplitDual.lean)
proves this implication for any scores nonpositive on the respective
branches. `literal_CH3_of_split_scores` allows the previous
row-product certificate as an alternative on each graph.

## Larger blocks and exactness

For each block $C\subseteq U\setminus\{i\}$ of size at most $k$,
use one decomposition of the same $x$ into $2^{|C|}$ prices, one for
each assignment on $C$. Require each piece to satisfy $L$ and all its
assigned rows. [RowSplit](DirectCH/RowSplit.lean) proves that the
response $Pb$ works at every block size. Increasing $k$ can only
eliminate more pivots.

At $k=n-1$ through order $n$, the full remaining set forms one block.
Take all rates equal to one. Some piece has strictly positive $H_i$
value since their sum does. On that piece every vertex has a positive
row in one of the two matrices. Restrict to the positive support to
get a simultaneous-row failure of at most the original order.
This proves `RowSplit.exact_iff` on completed strongly connected
prime graphs. The full block may have exponentially many assignments.
Proving the smaller tests sufficient **on every graph in the reduction**
would close literal CH(3) via `literal_CH3_of_row_splits`.

## Exact controls

Run [check_row_split.py](check_row_split.py) on Colab. HiGHS selects
supports. Fraction reconstruction or exact elimination then gives
integer identities after clearing denominators. The checker verifies
every coefficient and all signs. These calculations supply no numerical
premise to Lean.

| Completed 3-free graph | Common rate | Pivots certified | Largest support found |
| --- | ---: | ---: | ---: |
| 15 vertices from [PaymentThree](PaymentThree.md) | 0 | 15 | 99 |
| 17 vertices from [RowProduct](RowProduct.md) | 1/2 | 17 | 246 |
| 30 vertices from [SkewPencil](SkewPencil.md) | 1/2 | 30 | 389 |

The choice of rates matters even for these graphs. With rate $1/2$
on the 15-vertex graph the checker reconstructs a feasible split at
pivot 0. With rate 0 on the 30-vertex graph, take the indicator of
vertices 0 through 3. It gives $Fx=0$ and $H_4x=2$, so every split
can put all its mass on the Seymour side, even on the full block.
The tests with the rates in the table exclude both of these pivots.
Feasibility at a single rate and pivot does not imply a counterexample.

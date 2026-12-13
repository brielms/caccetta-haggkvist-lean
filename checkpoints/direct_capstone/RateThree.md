# One linear program for a common response to every demand

**CH(3) remains open.** A failure in the [row-splitting reduction](RowSplit.md)
would have to use the same shifted rows for every nonnegative right hand
side. Testing that requirement with fractional choices is a finite LP
at each pivot. This removes the search over rates from this sufficient
test. Infeasibility is still unproved in general for small blocks.

## The singleton system

Let $H=I+3A-J$, $F=I+2A+A^\top-J$. Fix a candidate set $U$ and a
pivot $i\in U$. For a demand $b\ge0$, call $z$ a response at share
$a\ge0$ if
$$
 z\ge0,\qquad H_i z=a b_i,\qquad F_i z\le0,\qquad Fz\le a b,
 \qquad F_jz=a b_j\quad(j\notin U).
$$
Here subscripts on matrices denote rows.

Choose **one** number $p_j\in[0,1]$ per $j\in U\setminus\{i\}$.
For every coordinate demand $b=e_\ell$, find a response $x^\ell$
at share one. For each $j$ separately split it as
$x^\ell=y_j^\ell+z_j^\ell$. Require responses at shares $1-p_j$ and
$p_j$, respectively, with the additional conditions
$$
 F_j y_j^\ell=(1-p_j)b_j,\qquad
 H_j z_j^\ell=p_j b_j,\qquad F_j z_j^\ell\le0 .
$$

This uses $O(n^3)$ variables and linear constraints per pivot. The
vectors vary across columns, while the $p_j$ are shared. A zero share
is allowed to carry a vector satisfying the homogeneous constraints.

Equivalently, put the vectors in columns of $X,Y_j,Z_j$. For example
$FX\le I$, $H_i X=e_i^\top$, $F_jY_j=(1-p_j)e_j^\top$ and
$H_jZ_j=p_j e_j^\top$. In a first failure with actual shifted set
$S\subseteq U$, $i\in S$, take $X$ to be the inverse of the matrix
using $H$ on $S$ and $F$ elsewhere. Set $p_j=[j\in S]$ and put
$Z_j=p_jX$, $Y_j=(1-p_j)X$. The inverse signs and mandatory row
inequalities from [RowSwitch](DirectCH/RowSwitch.lean) verify the LP.

## Why the coordinate tests suffice

[SplitRates](DirectCH/SplitRates.lean) proves `all_rates_iff`.
For fixed shares, feasibility at the coordinate demands is equivalent
to feasibility at **all** nonnegative demands. For any $b\ge0$ take
$x=\sum_\ell b_\ell x^\ell$ and use the same combination of split
pieces. The shares remain fixed in every equality and inequality.
This includes demands with $b_i=0$.

At $b_i=1$ take the other coordinates to be the rates of the earlier
test. The pivot levels of the two pieces are now $1-p_j,p_j$.
[RateLift](DirectCH/RateLift.lean) proves `Shared.at_rate`.
Consequently any single old exclusion still works, and one can also
exclude a pivot by proving that several demands impose incompatible
requirements on the shares. The result does not assert that a
different solution for each demand can always be made consistent.

For larger blocks $B$, [SplitShares](DirectCH/SplitShares.lean)
uses one distribution $p(B,W)$ over subsets $W\subseteq B$.
Each piece pays the shifted equalities on $W$ and the Seymour
equalities on $B\setminus W$. If $B\subseteq C$, the distribution
on $B$ must be the marginal under $T\mapsto B\cap T$ of the one
on $C$. The actual choice $W=B\cap S$ always gives such distributions.

[RateThree](DirectCH/RateThree.lean) proves `uniform_iff` through
each order bound $n$. Testing every pivot on completed, strongly
connected prime graphs with blocks up to size $n-1$ is equivalent to
the simultaneous row problem through $n$. The full block can require
exponentially many variables. `literal_CH3_of_shared_rates` permits
a choice of the all-pivot test, candidate-set elimination, or the
[quadratic certificate](RowProduct.md) on each graph.

## Forcing incompatible shares

[RateScores](DirectCH/RateScores.lean) proves `quota_collision`.
For one demand, suppose linear scores $g_j$ sum to at least $c$ on every
response at share one. Suppose also that on a response at share $a$,
$g_j$ is at most zero on the Seymour branch and at most $a v_j$ on the
shifted branch. Applying the two bounds to the two pieces gives
$$
 c\le\sum_j p_j v_j .
$$
The $v_j$ can have either sign. Across any finite family of demands,
positive total $c$ and nonpositive total charge at each $j$ contradict
the shared system.

On the 15-vertex graph of [PaymentThree](PaymentThree.md), take pivot
0 and $U=V$. The two demands below are individually feasible. Each
one permits an endpoint choice for the shifted share of row 1.

| Demand | Attained $p_1$ | Constraint on every feasible split |
| --- | ---: | --- |
| $e_0+2e_4$ | $1$ | $2\le 5p_1$ |
| $e_0+2e_1$ | $0$ | $5p_1\le0$ |

Thus this pair of demands alone rules out a common response at pivot 0.
The earlier zero-rate test already excluded this pivot separately.

[check_row_split.py](check_row_split.py) verifies both individual
solutions and both bounds on Colab. Write the split constraints as
$M^\top q\le0$ in the checker's coordinates, with $b^\top q$ the
pivot level and $c^\top q$ the level of the shifted piece at row 1.
The two nonnegative combinations of columns of their respective $M$
give $2b-5c$ and $c$. The checker clears denominators and compares
integers. The original checks on all 62 pivots are retained. No
numerical assumptions enter the Lean results.

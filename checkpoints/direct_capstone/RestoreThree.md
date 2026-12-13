# Restoring prices on vertex deletions

**CH(3) remains open.** [RestoreThree](DirectCH/RestoreThree.lean)
proves `literal_CH3_of_restoration`. On a prime, strongly connected,
completed 3-free graph the [signed linear test](TangentLinear.md) is
now needed only if pruning empties the set of deletions **in both
orientations**. The mixing and pruning theorems hold for arbitrary
finite graphs.

## Which deletions can pay for one another?

Write $H=I+3A-J$, $F=I+2A+A^\top-J$ and $M_s=(1-s)H+sF$.
Choose a nonempty set $T$ of indices. For each $i\in T$ find a price
$z^i$ on the graph with $i$ deleted, extended by $z^i_i=0$. It can
have either sign. Require
$$
 (H z^i)_j\le0,\quad(F z^i)_j\le0\qquad(j\ne i),
$$
and two **separate totals** on the original graph,
$$
 \sum_{j\in T}(H z^i)_j<0,\qquad
 \sum_{j\in T}(F z^i)_j\le0.
$$
Thus the slack on the other selected rows must cover the cost of
restoring $i$. At $H$ it must leave a surplus. The individual
inequalities always include **all** remaining vertices, even those
outside $T$. The strict total can be normalized to $-1$.

[RestorePrices](DirectCH/RestorePrices.lean) proves `Family.combine`.
For every $0\le s<1$ there is a probability $a$ on $T$ such that
$z=\sum_{i\in T}a_i z^i$ satisfies $M_s z\le0$ with a strict entry in
$T$. If $y>0$ and $y^\top M_s=0$, this gives
$0=y^\top M_s z<0$. So a [critical pair](TangentThree.md) is impossible.
There is no requirement that $z$ be nonnegative in this argument.
Reversing the graph uses the other positive null law.

## Choosing the coefficients

Fix $s$ and set $R_{ij}=(M_s z^i)_j$. The transfer from $i$ to $j\ne i$
has size $-R_{ij}\ge0$. Balance these transfers with weights $a$.
[RestoreMix](DirectCH/RestoreMix.lean) proves the exact identity
$$
        \sum_{i\in T}a_i R_{ij}=a_j\sum_{k\in T}R_{jk}
        \qquad(j\in T).
$$
Indeed, subtract $R|_{T\times T}$ from the diagonal matrix of its
row sums. The result has nonnegative off-diagonals and zero row sums.
Applied to a vector, the row at a minimum coordinate is nonnegative.
Minimax gives a probability whose left product is nonnegative and
hence zero by summation. This proves the identity, including reducible
cases. Outside $T$ every term already has the required sign.

There are two useful versions for **nonnegative** child probabilities.

* `restore_one` needs only one matrix and a **weak** total on $T$.
  The mixture is a probability. Applied to $H^\top$, this gives
  $1+3d^+(i)\le n$ at some vertex by `Restore.degree`.
* `restore_joint` uses the larger of the two errors **at each row**
  before summing over $T$. A nonpositive total of these maxima gives
  one probability working at both endpoints. Separate totals in
  `Family.combine` allow the coefficients to vary with $s$.

## Finding the set

Start at $T=V$. At each round keep exactly those indices for which
the two deletion inequalities and both totals are feasible. This
takes one linear feasibility test per current index. Adding indices
to $T$ only adds nonpositive terms to the totals for an existing
index. Hence every usable set survives every round.
[RestorePeel](DirectCH/RestorePeel.lean) proves that after at most
$|V|$ rounds the surviving set is stable and is the **largest** usable
set. An empty result rules out this particular construction.

## Exact controls

[check_restore_three.py](check_restore_three.py) runs on Colab with
the adjacent `check_skew_three.py` and `check_tangent_three.py`.
All three graphs are prime, strongly connected and completed 3-free.

* **9 vertices.** Delete 3 or 5 and take the indicator prices on
  $\{0,4,7,8\}$ and $\{3,4,6,8\}$, respectively. On the two restored
  rows their errors are
  $$
      R_H=\begin{pmatrix}2&-4\\0&-1\end{pmatrix},\qquad
      R_F=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}.
  $$
  No fixed nonzero nonnegative combination of these two prices works
  at both endpoints. At $H$, row 3 forces the first coefficient to
  vanish. At $F$, row 5 then forces the second to vanish. But
  coefficients $s,2-s$ give errors $0,(s-1)(s+2)$ on the restored
  rows, so the parameter-dependent combination works throughout.
  The example concerns this pair of prices only.
* **11 vertices.** Exhausting $\{-1,0,1\}^{11}$ in both orientations
  gives no nonzero single price satisfying both inequalities.
  Six signed ternary prices on deletions $1,2,4,5,8,9$ meet both
  aggregate bounds. The result does not exclude larger coefficients.
* **16 vertices.** An exact nonnegative combination of child rows
  proves $\sum_j(Hz)_j\ge0$ for every allowable deletion price at 0.
  That index must go. The other 15 deletions work together with
  explicit nonnegative integer prices. This determines the stable
  set exactly.

The missing structural step is to show that any graph surviving
pruning in both orientations has a linear certificate, or to rule it out
using the additional minimum-order hypotheses. A tight regular
circulant has zero $H$ column sums, so strict restoration alone
cannot suffice. Its common null vector supplies the other test.

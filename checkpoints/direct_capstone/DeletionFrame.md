# Choosing deletion prices by a determinant test

**CH(3) remains open.** The gluing problem for a *fixed* family of
[rectangle prices](RectangleLiteral.md) has an exact answer. At each
vertex $i$, take **any** valid price on the graph with $i$ deleted and
extend it by zero at $i$. Put these probability vectors in the rows
of $Q$. Let $A$ be adjacency, $H=I+qA-J$ and
$$
     R=QH^\top,\qquad
     R_{ij}=Q_{ij}+q\sum_{k\in O_j}Q_{ik}-1.
$$
Only $R_{ii}$ can be positive in row $i$.

[DeletionCriterion](DirectCH/DeletionCriterion.lean) proves
`Cards.iff_minor`. The following statements are equivalent once $Q$
is given.

1. The parent graph admits a rectangle price.
2. A convex combination of the chosen rows is a parent rectangle price.
3. Some principal minor of $R$ is nonpositive.

In particular the yes/no answer is independent of the choice of valid
child prices. The working mixture and the witnessing minor can change.
The criterion does not assert that an arbitrary mixture works.

[DeletionInduction](DirectCH/DeletionInduction.lean) proves
`literal_CH_iff_deletion_minors` for all cutoffs $q\ge3$. On each
completed $q$-free graph of order at least two, test every such family
for a nonpositive principal minor. In the inductive version `Step` one
can choose just **one** convenient family assuming the smaller-order
rectangle theorem. The smaller-order hypothesis supplies the family
by `exists_cards`. Proving this step universally at three would close
literal CH(3) by `literal_CH3_of_deletion_minors`.

## Recovering a price by taking a positive part

Consider any homogeneous test $z\cdot u\le0$ passed by all child rows
except possibly row $i$. If $c^\top Q$ passes the test for signed
coefficients $c$, so does $(c^+)^\top Q$, where $c^+_j=\max(c_j,0)$.

If $c_i>0$, clipping leaves that coefficient untouched and can only
decrease the sum from the other rows. Otherwise all remaining terms
are nonpositive. This argument works **simultaneously** for any
number of tests per vertex.

* If $Q$ is invertible and the parent has a probability $x$ meeting
  the desired tests, solve $c^\top Q=x^\top$. The coefficients sum
  to one, so $c^+$ is nonzero. Normalize $c^+$ to get the mixture.
* If $Q$ is singular, take any nonzero left null vector, reversing
  its sign if needed. The zero vector passes every homogeneous test.
  The positive and negative parts give the same nonzero mixture
  before normalization. This construction needs no parent solution.

See `Prices.positive_part`, `Prices.recover` and `Prices.singular` in
[DeletionFrame](DirectCH/DeletionFrame.lean). The units of the
argument are probability vectors with one coordinate per vertex.
The earlier obstruction involving pairs of independent prices has a
different dimension.

For rectangles $S\to T$ with $|S|\ge2$, **every** child row pays.
Erase the missing vertex from both sets. The source is still nonempty
and the two price sums do not change. For singleton $S=\{i\}$,
the full row $T=O_i$ suffices by nonnegativity. Thus even a signed
parent vector of total one satisfying $Hx\le0$ is enough to obtain a
probability paying **all** rectangles by `Cards.of_shifted`.

## Why a principal minor is exact

The rows of $R$ are the errors. A probability $a$ on them pays when
$a^\top R\le0$. The following argument works for every real square
matrix with nonpositive off-diagonal entries.

For an index set $S$, keep rows in $S$ and replace every other row by
its identity row. The determinant of this matrix $B$ is the principal
minor indexed by $S$.

* If $\det B\le0$, the segment from $I$ to $B$ hits a singular matrix
  at some $t>0$. Clip a left null vector at zero. The off-diagonal
  signs imply a nonpositive mixed row at that point, and thus for $B$
  itself. Dropping identity rows can only help. Some retained weight
  is positive, so it can be normalized.
* Conversely suppose every principal minor is positive. Multilinearity
  makes the determinant positive when each row is any nonzero
  nonnegative combination of the corresponding rows of $R$ and $I$.
  If $a$ paid, put $b=-a^\top R\ge0$. The rows
  $a_i R_{i,\cdot}+b_i e_i^\top$ sum to zero. For zero coefficient
  pairs use the identity row instead and leave it out of that sum.
  This gives a singular selection, a contradiction.

The proofs are in [DeletionMinor](DirectCH/DeletionMinor.lean) and
[DeletionChoice](DirectCH/DeletionChoice.lean).

## Two ways to avoid a search over subsets

The full determinant factors as $\det R=\det Q\det H$. Two families
whose determinants have opposite signs therefore suffice. One has
nonpositive full error determinant. A single family lying on a common
nontrivial affine hyperplane also suffices because $Q$ is then singular.

For the simultaneous shifted and Seymour tests, put $F=I+2A+A^\top-J$.
[DeletionSigns](DirectCH/DeletionSigns.lean) proves `recover_joint`
and `joint_of_crossing`. If two families of joint child prices have
opposite determinant signs, interpolate the families to a singular
one and use the same positive part for **both** endpoint tests.
The principal-minor equivalence above concerns the single shifted
matrix and rectangle prices.

## Exact controls

Run [check_deletion_frame.py](check_deletion_frame.py) on Colab.
The checker stores integer rows and uses exact arithmetic. Positive
row scalings preserve determinant signs.

* On two completed 11-vertex 3-free graphs, changing only the child
  at vertex 0 flips the sign. Every input row strictly fails the
  shifted test at its own restored vertex. Interpolation and a null
  vector give a parent rectangle price on the first graph and a
  simultaneous shifted and Seymour price on the second.
* On the first graph the second family has positive full error
  determinant but principal minor $-1426995$ on indices 0 and 9
  before normalizing the rows.
* On the directed four-cycle, rotate the child price $(0,9,1,3)$.
  Every proper principal minor is positive and the full determinant
  is zero. Checking only pairs would miss this example.

The outstanding question is how three-freeness forces a nonpositive
minor. A first failure would have **all** principal minors positive
for every possible family and the same strict determinant sign for
all its child price matrices.

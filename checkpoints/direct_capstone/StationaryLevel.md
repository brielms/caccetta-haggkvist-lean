# Stationary upper levels at cutoff three

**Status.** [StationaryLevel](DirectCH/StationaryLevel.lean) proves a
conditional reduction to literal CH(3). [LevelFour](DirectCH/LevelFour.lean)
and [LevelRepair](DirectCH/LevelRepair.lean) prove the new comparison on
the entire [period-four obstruction](PeriodFour.md) to Target C. Existence
of a paying level for general first failures remains open.

**Scope.** [LevelLimits](LevelLimits.md) combines two kinds of failures
to rule out all thresholds on one sparse strongly connected graph.
The argument also gives a prime extension. The small-set expansion
forced by $n\le3r$ excludes the sparse construction.
[StationaryFlux](StationaryFlux.md) proves a one-fifth bound on
stationary flow and tests one upper level inside one incoming
neighborhood. The local test repairs this example and a second
connected obstruction to weighting by internal outdegree.

## What changes in the proof

On an $r$-out-regular digraph write
$$
 f(v)=d^-(v)+|N^{++}(v)|-2r
$$
and let $p$ be a stationary distribution for the uniform outgoing walk.
Target C requires $\sum_v p_v f(v)\ge0$. On the 196-vertex example
the four values of $f$ are $-1,3,1,-3$. Their multiplicities are
proportional to $8,7,6,7$. The small bias of the stationary law does
not offset the negative unweighted total. The bias still orders the
two positive types above the two negative ones.

Keep the order. Ask for one $u$ such that
$$
 \sum_{v:p_v\ge p_u} f(v) \ \ge\ 0 .
$$
This is `StationaryLevel.Pays`. Ties stay together. On a 3-free graph
of order $n\le3r$, each summand is at most $n-1-3r<0$, so a paying
level gives an immediate contradiction.

`iff_transform` proves this is equivalent to existence of any
nonnegative, nonzero weight that is nondecreasing in $p$ and gives
a nonnegative weighted sum. Subtract the smallest positive weight
times the indicator of its support. If that level fails, the
remaining weights have smaller support and strictly positive score.
Conversely a level indicator is itself such a weight. Thus
`of_target` recovers every success of Target C, including nonuniform
stationary laws. `strict_repair` proves the separation at every $t\ge2$
with the graph, degree and stationary law fixed.

`literal_CH3_of_stationary_level` retains strong connectivity and
the conclusion of CH on every nonempty proper subset via
`Q3ClosureCore.literal_CH3_of_poisson_core_3r`. The needed level may
depend on the entire graph.

## The four-type calculation

Take arbitrary positive real masses $a,b,c,d$ in cyclic order,
stationary values $u,v,y,z$ and positive weighted mean $m$. Let $x\ge0$
be the common background mass. Suppose
$$
 (x+b)u=xm+dz,\qquad (x+c)v=xm+au,\qquad
 (x+d)y=xm+bv,\qquad (x+a)z=xm+cy.
$$
These are the balance equations on a ring with one extra outgoing slot
beyond whole periods. Inside a regular block with constant stationary
weight, the internal incoming and outgoing terms cancel. If each
internal second layer is as large as the internal outdegree, then
the four surpluses are
$$
 c+d-2b,\qquad d+a-2c,\qquad a+b-2d,\qquad b+c-2a.
$$

Give a type weight two above the mean, one at the mean, and zero
below it. `four_types` proves that the resulting weighted surplus is
nonnegative. The proof needs no size ratios.

1. Opposite equations and the mean identity give
   $(x+a+b)(u-m)+(x+c+d)(y-m)=0$ and its rotation.
   The votes of opposite types sum to two.
2. If the first two types both receive positive votes, then
   $u,v\ge m$ and $z\le m$. The equations give $bu\le dm$ and
   $cm\le au$, hence $d\ge b$ and $ad\ge bc$.
3. Write $P=a(c+d-2b)+b(d+a-2c)$. If $a\le2b$, then
   $$
   bP=b(a-b)^2+(a^2-ab+b^2)(d-b)+(2b-a)(ad-bc)\ge0.
   $$
   For $a\ge2b$ use
   $P=b^2+(a+b)(d-b)+(a-2b)c\ge0$.
4. Multiply each adjacent pair’s score by the product of its votes
   and sum cyclically. Each type has two neighboring votes summing to
   two, so this gives twice the desired score.

The passage to a single threshold uses `of_transform`. This permits a
choice between including and excluding all ties. The proof for the
specific infinite family also checks the exact second-layer sizes in
`PeriodFour.second_exact` and `PeriodFour.local_exact`.

## Regression cases

Run `python check_stationary_levels.py` on Colab with assertions
enabled. The [checker](check_stationary_levels.py) uses integer
polynomials and rational stationary equations. For maximum block
size $1$ through $35$, it enumerates all ordered positive size
quadruples for which the internal fill to the largest external
outdegree has $3d_i<z_i$. It uses $t=0,1,2,3,4,10,100$ complete
periods per outgoing row. These are 280,399 parameter choices.
The original stationary average fails 86,776 times. Using only the
highest stationary level fails 16,228 times. The mean votes pass all
of them, as the theorem requires.

Two controls outside the exact period-four graph proof explain the
scope of the proposed extension.

* **Prime control at 812 vertices.** [check_prime_period.py](check_prime_period.py)
  uses 28 slots of sizes $33,29,25,29$ repeated seven times, external
  steps $1,\ldots,9$, and internal cyclic degrees $5,9,5,1$.
  From local vertex zero in each block, redirect the edge targeting
  local vertex $d_i+1$ four slots ahead to that same local index in
  its own block. The two endpoints have the same stationary weight.
  The changes preserve the incoming stationary equations because the
  removed and added tails at each affected vertex have equal weight.
  The checker verifies the actual adjacency, a Hamiltonian cycle,
  3-freeness, outdegree 266, and primeness by closing every pair under
  outside distinguishers up to rotation by a full period. Target C
  misses by $92254/4998585$. The upper level at the mean pays.
  Thus adding primeness to Target C alone does not fix it.
* **Fixed mean fails at 88 vertices.** A nine-slot template with
  internal circulants has outdegree 27. The stationary level at the
  mean scores $-18$. The highest level scores $+6$. This is why the
  general statement asks for some threshold. The four-type proof
  does not extend by simply keeping its mean threshold.

The 812- and 88-vertex checks are computational. Neither graph
contradicts CH(3).

## Cut identity for the next proof step

One way to use the level choice is to compare the second-neighborhood
deficit with the flow through that same cut. For $t>0$ let
$S=\{v:p_v\ge t\}$. The total stationary mass leaving $S$ equals
the total entering it. Subtracting $t$ per crossing arc gives
$$
 t\sum_{v\in S}(d^-(v)-r)=
 \sum_{i\in S,\ j\notin S,\ i\to j}(p_i-t)
 +\sum_{i\notin S,\ j\in S,\ i\to j}(t-p_i).
$$
This is the regular version of the [Kirchhoff cut calculation](DirectCH/Q3KirchhoffClosure.lean).
Both sums are nonnegative. To finish via this route one needs a level
where their sum covers $t\sum_{v\in S}(r-|N^{++}(v)|)$.
Positivity of the crossing terms alone does not prove that comparison.

The [heuristic search](search_stationary_levels.py) perturbs continuous
block weights on interval circulants. It keeps the rows fillable by
internal cyclic steps and retains difficult examples for four selectors.
Run `python search_stationary_levels.py` on Colab. In 425,600 visits
the original average was negative 37,258 times, the highest level
15,289 times and the mean votes 6,238 times. Neither subtracting the
minimum stationary weight nor taking the best level gave a negative
score in this run. Those counts include repeated visits. This uses
floating-point solves, with ties treated at $10^{-10}$ and a negative
score counted below $-10^{-8}$ after scaling. It does not establish
any sign outside the tested instances.

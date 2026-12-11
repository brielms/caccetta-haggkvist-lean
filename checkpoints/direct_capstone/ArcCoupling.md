# Certificates supported on arcs

[ArcCoupling.lean](DirectCH/ArcCoupling.lean) gives a sufficient target for literal CH using a single distribution on arcs. It also explains when nonedges must be admitted as choices. The universal target is open.

Let $D$ be a finite digraph and write $W=\sum_i w_i$, $R=\sum_i r_i$ for two independent nonnegative prices. Put

$$
 F_t=R-r_t-q\,w(N^+(t)),\qquad G_s=W-w_s-q\,r(N^-(s)).
$$

For each allowed move $a$ choose a tail $s(a)$ and a head $t(a)$. The price test requires some $a$ with $F_{t(a)}+G_{s(a)}\ge0$ at every pair of prices.

## One common distribution

`Endpoint.test_iff_coupling` proves the price test is equivalent to existence of a probability $z$ on moves. Write $p$ for the distribution of their heads and $v$ for the distribution of their tails. Both of the following inequalities must hold simultaneously.

$$
 p_i + q\,v(N^+(i))\le 1,\qquad
 v_i + q\,p(N^-(i))\le 1.
$$

For the proof use one matrix row per allowed move. The row is the sum of row $t$ in the first block of the [paired matrix](PairedCuts.md) and row $s$ in the second block. Its price evaluation is $F_t+G_s$. Rectangular finite minimax gives a distribution whose weighted column sums are nonnegative. Symmetry of the paired matrix turns these sums into the displayed inequalities. In the other direction, averaging against the distribution gives a move of nonnegative score.

## Why the completion matters

On a maximal $q$-free graph the allowed moves are precisely its arcs. Before completion allow every $(s,t)$ such that there is **no** walk of length below $q$ from $t$ to $s$, including length zero. Thus $s\ne t$. The arc $s\to t$ can be added without creating a short return. This condition is checked for each move separately.

`maximal_arcTest_iff_distanceTest` proves the equivalence, at the same order and cutoff, between testing all maximal supports with arcs and testing all supports with these distance constraints. From a completion to a subgraph, distances can only increase and the two neighborhood costs can only decrease. In the other direction, maximality forces every distant pair to be an arc.

In particular, given an arc $s\to t$, $x\in N^+(t)$ and $y\in N^-(s)$, there can be no walk from $x$ to $y$ of length at most $q-3$. Such a walk would close through $y\to s\to t\to x$. Together with exclusion of loops and digons this separation is equivalent to freeness. At cutoff three it requires the two charged neighborhoods to be disjoint.

`literal_CH_of_maximal_arcTest` gives the root implication. This test strengthens the general paired certificate by prescribing a common coupling with both totals one.

### A direct construction

`arcTest_of_packing` uses a collection of $k>qd$ arcs with distinct heads and distinct tails. Suppose every vertex points to at most $d$ of the tails and receives from at most $d$ of the heads. The uniform distribution then charges at most $(1+qd)/k\le 1$ in each constraint. This covers the tight circulants of order $qd+1$ by using the cycle of unit steps. Existence of such a packing is a sufficient condition only.

## Two exact controls

* On the directed four-cycle at $q=3$, delete one vertex $u$ and write the retained path as $a\to b\to c$. Take $v=3e_a$ and $p=3e_c$ at each deletion except one, where $p=e_b+2e_c$. All four child pairs are valid. On the full cycle, summing the constraints in each direction forces the totals to agree and each inequality to be an equality. Thus $p_i=v_{i+1}=(\sum p)/4$ at every vertex. Uniform $v$ would require identical mixing coefficients on the four children. Their combined $p$ is then nonuniform for any positive coefficient. Arbitrary padded deletion certificates therefore need not combine.
* The nonmaximal CE16 graph is 6-free. At the integer prices stored in the checker the **maximum** of $F_t+G_s$ over arcs is $-94$. Allowing moves of one or two steps recovers a coupling. This rules out the unrestricted arc-only claim. The obstruction concerns the allowed moves and does not refute the paired degree test or CH.

[The checker](check_arc_coupling.py) verifies the controls and tests 240 seeded maximal samples with cutoffs three through eight. Run it alongside `check_degree_product.py` with NumPy, SciPy and SymPy. All proposed distributions and separators are rechecked using integers. These controls are computational checks outside the Lean proof.

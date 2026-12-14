# All-$q$ Quadratic-Hinge Framework, 1-Vertex `LEVEL-BI-SEYMOUR(q)`, and Exact LP Farkas Dual

[QuadHinge.lean](DirectCH/QuadHinge.lean) formalizes the all-$q$ **`QUAD-HINGE(q)`** inequality (`q ≥ 2`), its exact equivalence to single-slice **`HINGE-CH(q)`**, its zero-calculus KKT theory and `BI-SEYMOUR` Master Identity, the 1-vertex **`LEVEL-BI-SEYMOUR(q)`** reduction, the 4-line all-$q$ DAG proof with exact $\alpha \ge \frac{q-2}{q-1}$ phase transition, the hard-cut **`MONOTONE-BI-SEYMOUR(q)`** reduction, and its exact pure-matrix LP Farkas dual — all bridging directly to full literal `CH.CaccettaHaggkvistConjecture`.

## 1. Master All-$q$ Inequality (`QuadHinge`)

For a finite digraph $D = (V, A)$, $q \ge 2$, nonnegative vertex weights $w : V \to \mathbb{R}_{\ge 0}$ with $W = \sum_v w_v$, in-loads $i_v = (A^\top w)_v$, and cut parameter $\tau \in [0, W]$, define the $C^1$-smooth piecewise-quadratic hinge
$$
h(\tau; o, w) \;=\; \max_{0 \le z \le w}\bigl(2 z (\tau - o) - z^2\bigr) \;=\; 2 \int_0^w (\tau - o - t)_+\, dt.
$$
**`QuadHinge q D`** states that for all $w \ge 0$ and all $\tau \in [0, W]$:
$$
q(q - 2)\,\tau^2 \;\le\; w^\top E w \;+\; q(q - 2)\sum_{v \in V} h(\tau; i_v, w_v).
$$

### Exact bridges and structural closures proved in Lean
1. **Direct bridge to full literal `CH` (`fracDomNonedge_of_quadHinge`, `literal_CH_of_quadHinge`):** Setting $\tau = 1$ on any fractional dominating vector $A^\top x \ge \mathbf{1}$ kills every hinge term identically, recovering `FracDomNonedge q D` ($x^\top E x \ge q(q - 2)$) and hence full literal `CH.CaccettaHaggkvistConjecture`.
2. **Exact all-$\tau \iff \tau = W/q$ equivalence (`hingeCH_of_quadHinge`, `quadHinge_of_hingeCH`):** Single-slice `HingeCH q` ($\tau = W/q$) on $D$ with at most one adjoined universal sink (`addSinkRel D`) or universal source (`addSourceRel D`) is 100% equivalent to full all-$\tau$ `QuadHinge q D` for all $q \ge 2$.
3. **Pure finite cut duality (`quadHinge_of_cut`):** Zero $T_\infty$ blowups: `QuadHinge q D` follows from exhibiting, for every $(w, \tau)$, a sub-weight $0 \le z \le w$ with $\sum z = \tau$ and $2 q(q - 2) z^\top A^\top (w - z) \le q(q - 2) z^\top E z + w^\top E w$.
4. **Complete structural closures (all $q \ge 2$):** edge monotonicity (`quadHinge_mono`), support monotonicity (`quadHinge_support_mono`), exact modular substitution (`quadHinge_subst`), arbitrary one-way cuts (`quadHinge_oneWayCut`), all DAGs (`quadHinge_of_acyclic`), and unconditional $q = 2$ (`quadHinge_q2`).

## 2. Zero-Calculus KKT Theory & 1-Vertex `LEVEL-BI-SEYMOUR(q)`

Writing $z_v = \min(w_v, (\tau - i_v)_+)$, $u_v = w_v - z_v$, $b_v = (\tau - i_v - w_v)_+$, and $c_v = (i_v - \tau)_+$:
- **Zero-calculus KKT (`quadHinge_min_kkt`):** At any global minimizer $(w^*, \tau^*) \in \Delta_V \times [0, 1]$ with negative value $F_q(w^*, \tau^*) < 0$ ($q \ge 3$), we have $\sum_v z_v^* = \tau^*$ and $(E w^*)_v + q(q-2) b_v^* - q(q-2)(A z^*)_v \le F_q(w^*, \tau^*)$ on $\mathrm{supp}(w^*)$.
- **5-line `BI-SEYMOUR` Master Inequality & $(q - 1)^2$ Conservation Law (`quadHinge_biSeymour_master_le`, `quadHinge_nonEdge_conservation`):** Whenever $\sum z = \tau$,
  $$
  (q - 1)\bigl(E z - (q - 2) A z\bigr)_v + \bigl(E u - (q - 2) A^\top u\bigr)_v + (q - 2)\bigl((q - 1) b_v + c_v\bigr) \;=\; (E w)_v + q(q - 2) b_v - q(q - 2)(A z)_v,
  $$
  and at stationarity $u^\top E u = (q - 1)^2 z^\top E z + q(q - 2)(1 - 2\tau) V^*$.
- **1-vertex closure (`quadHinge_of_levelBiSeymour`, `literal_CH_of_levelBiSeymour`, `literal_CH_of_levelBiSeymourStrict`):** Proving `LevelBiSeymour q D` (or its zero-slack strict form `LevelBiSeymourStrict q D`) on all finite nonempty $q$-free digraphs ($q \ge 3$) proves full literal `CH.CaccettaHaggkvistConjecture`.
- **Graph-certificate closure (`levelBiSeymourStrict_of_biSeymourPack`):** Any $r \in \Delta_V$ satisfying both $E r \ge (q - 2) A r$ and $E r \ge (q - 2) A^\top r$ closes `LevelBiSeymourStrict q D` unconditionally.
- **Complete 4-line all-$q$ DAG proof (`levelBiSeymourAlpha_of_acyclic`, `levelBiSeymourStrict_of_acyclic`):** Every finite nonempty DAG satisfies `LevelBiSeymourAlpha q α D` for every $\alpha \in \bigl[\frac{q - 2}{q - 1}, 1\bigr]$ (exact phase transition $\alpha = 1/2$ at $q = 3$).

## 3. Hard-Cut `MONOTONE-BI-SEYMOUR(q)` & Pure-Matrix LP Farkas Dual

Via the uniform 2-vertex transitive blowup `blowup2Rel D` on $V \times \mathrm{Bool}$ (`isQFree_blowup2Rel`, `levelBiSeymourAlpha_of_monotoneBiSeymour`), `LevelBiSeymourAlpha q α D` reduces with zero $\tau$/`min`/`max` to hard-cut **`MonotoneBiSeymour q α`** on bipartitions $V = S \sqcup T$ satisfying $i_x + w_x \le \tau \le i_y$ ($x \in S, y \notin S$).

Its exact LP Farkas dual (`MonotoneBiSeymourFarkasDual`, `monotoneBiSeymour_of_farkasDual`, `literal_CH_of_farkasDual`) reduces **full literal `CH.CaccettaHaggkvistConjecture`** to constructing, for every finite nonempty $q$-free digraph $D$ ($q \ge 3$) and every bipartition $S \subseteq V$, nonnegative vectors $p \in \Delta_V$, $\lambda$ supported on $S$, $\mu$ supported on $V \setminus S$ with $\sum \lambda = \sum \mu$ such that (at $\alpha = \frac{q - 1}{q}$):
$$
\begin{cases}
\alpha\bigl(E p - (q - 2) A^\top p\bigr)_x + \lambda_x + (A \lambda - A \mu)_x \ge 0 & (x \in S),\\
(1 - \alpha)\bigl(E p - (q - 2) A p\bigr)_y + (A \lambda - A \mu)_y \ge 0 & (y \notin S).
\end{cases}
$$

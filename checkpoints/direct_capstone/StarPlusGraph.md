# Graph-Only `StarPlusGraph`, All-$q$ Maximal SCC Collapse, `QuadRigid`, and `J-TRIANGLE-UNLOCK`

[StarPlusGraph.lean](DirectCH/StarPlusGraph.lean) sharpens [StarPlusReduction.lean](DirectCH/StarPlusReduction.lean) from an input-quantified minimax statement on arbitrary maximal $q$-free digraphs to a **pure graph-only linear program** on strongly connected, maximal $q$-free, `QuadRigid` (and $4$-cycle-containing at $q = 3$) digraphs, and adds three structural locks for the equalizer and `FDN` attacks.

## 1. All-$q$ Maximal SCC Collapse (`J(D) ⊆ S`)

For every maximal $q$-free digraph $D$ ($q \ge 2$) and every nonempty proper subset $S \subsetneq V$ with no incoming arcs (`∀ u ∉ S, v ∈ S, ¬ D u v`):
- `maxFree_oneWayCut_complete`: every $a \in S$ dominates every $b \notin S$ (`D a b`).
- `maxFree_J_subset_of_oneWayCut`: every $b \notin S$ is `ForcedSlack`, so $J(D) \subseteq S$.

## 2. One-Way Cut Closure & `QuadRigid` Curvature Erasure

- `quadOneVec_oneWayCut`: if $S$ is nonempty with no entering arcs in a $2$-free digraph, `QuadOneVec q D[S]` implies `QuadOneVec q D` (no maximality needed: if $\sum_S x \le q$, `quadExcess_neg_of_sum_le` contradicts `QuadOneVec q D[S]`; otherwise $\sum_S x > q$ and $\frac{q-2}{q}t^2 - 2(q-2)t$ is increasing for $t > q$).
- `QuadRigid q D`: strict positivity of $z^\top E z + \frac{q-2}{q}(\sum z)^2 > 0$ on $\ker(A_{:, J}^\top) \setminus \{0\}$ (`quadRigid_of_rigid` proves `DomPrices.Rigid D → QuadRigid q D`).
- `quadExcess_erase_of_not_quadRigid`: if `QuadRigid q D` fails at a strictly positive minimizer $x$ of `quadExcess q D`, stepping to its first zero $x - t z$ preserves $A^\top (x - t z) \ge \mathbf{1}$ and does not increase `quadExcess q D`.

## 3. Pure Graph-Only LP Reduction (`StarPlusGraph q D`)

Define the pure graph-only linear program **`StarPlusGraph q D`** (zero `x`, zero `h` quantifiers):
\[
  \exists\, y, p \in \Delta_V,\;\exists M \in \mathbb{R}:\quad
  \bigl(\forall j \in J,\; (A^\top y)_j \le M\bigr) \;\wedge\;
  \Bigl(\forall i \in V,\; (q - 2)\!\left(M - \frac{1}{q}\right) \le (E y)_i - (q - 2)(A p)_i\Bigr).
\]
At $q = 3$, this is simply
\[
  \exists\, y, p \in \Delta_V:\qquad \forall i \in V,\quad
  y_i + y(I_i) + y(O_i) + p(O_i) + \max_{j \in J} y(I_j) \le \frac{4}{3}.
\]
- `starPlus_of_starPlusGraph`: averages the row inequality against any $x \in \Delta_V$ in 8 lines.
- `quadOneVec_of_starPlus_sc_rigid` & **`literal_CH_of_starPlusGraph_sc_rigid`**: full literal `CH.CaccettaHaggkvistConjecture` reduces unconditionally to `StarPlusGraph q D` on strongly connected (`DomPrices.IncomingCuts`), maximal $q$-free (`DomPrices.MaxFree q`), `QuadRigid q` digraphs (and containing a directed $4$-cycle at $q = 3$, via `SquareFreeFDN.strict`).

## 4. Equalizer (`J = V`), Composite-Vector KKT, and `J-TRIANGLE-UNLOCK`

- `maxFree_forcedSlack_delete_feasible`: in any maximal $q$-free digraph ($q \ge 3$), if $j$ is `ForcedSlack` ($I_k \subseteq I_j, k \neq j$), merging $x_j$ onto $k$ preserves $A^\top x \ge \mathbf{1}$ on $D - \{j\}$ with the exact same total mass $\sum x$ — forcing $J(D) = V$ on every vertex-minimal fractional domination counterexample.
- `fdn_composite_gap_identity` & `fdn_quad_lt_sum_of_lt_three`: on every $2$-free KKT pair ($E x = A \mu$, $\sum \mu = x^\top E x = H$),
  \[
    (x + \mu)^\top (E - A)(x + \mu) = (H + 1)(H - X) - S_x + x^\top \mu - \|\mu\|_2^2,
  \]
  and at any `FDN(3)` counterexample ($H < 3$), $H < X$ strictly.
- **`maxFree3_j_triangle_unlock` (`J-TRIANGLE-UNLOCK`):** on every maximal $3$-free digraph $D$, for every $b \in J$ and every $x \ge 0$ with $A^\top x \ge c\mathbf{1}$ ($c > 0$), there exist $a \in E_b$ and $w \in O_b \cap I_a$ ($b \to w \to a$) such that
  \[
    c \le x(E_b) + x(E_a \cap I_b) + x(E_w \cap I_b).
  \]

## Verification

Run `python checkpoints/direct_capstone/check_star_plus_graph.py` (without `-O`).

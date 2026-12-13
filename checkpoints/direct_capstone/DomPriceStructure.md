# Structural locks for two-price certificates, FDN KKT pairs, and deficit Hessians

[DomPriceStructure.lean](DirectCH/DomPriceStructure.lean) adds four structural results on top of [DomPriceKernel.lean](DirectCH/DomPriceKernel.lean) and [FracDomNonedge.lean](DirectCH/FracDomNonedge.lean), accompanied by the exact integer/rational checker [check_dom_price_structure.py](check_dom_price_structure.py).

## 1. Universal kernel formula and rank lock on `DomPrices.Rigid`

For every 2-free digraph $D$, subset $U \subseteq V$, and vector $z \in \mathbb{R}^V$ annihilating $(A^\top z)_u = 0$ on $U$, `nonEdgeQuad_eq_of_inLoad_zero` proves
\[
  z^\top E z = \left(\sum_i z_i\right)^2 - \sum_i z_i^2 - 2\sum_{w \notin U} z_w (A^\top z)_w.
\]
Setting $U = J$ (the inclusion-minimal heads where `¬ForcedSlack D univ univ j`):
- `rigid_ker_zero_on_forced_meanZero`: on any 2-free `DomPrices.Rigid` digraph, every $z \in \ker(A_{:, J}^\top)$ with $\sum_i z_i = 0$ and $z|_{V \setminus J} = 0$ vanishes identically (`z = 0`).
- `rigid_allMin_ker_meanZero_eq_zero`, `rigid_allMin_ker_dim_le_one`, `rigid_ker_sq_lt_sum_sq`: when every head is inclusion-minimal ($J = V$), `DomPrices.Rigid` forces $\ker(A^\top) \cap \mathbf{1}^\perp = \{0\}$, so $\dim \ker(A^\top) \le 1$ (`(∑ z₂) z₁ = (∑ z₁) z₂`), and on any `DomPrices.Rigid` digraph every nonzero $z \in \ker(A^\top)$ satisfies $\|z\|_2^2 < (\sum_i z_i)^2$.

## 1b. Maximal $q$-free order reversal, no ties in $J$, and $\operatorname{supp}(v) \subseteq J$

For every maximal $q$-free digraph $D$ ($q \ge 3$):
- `maxFree_inN_subset_edge_and_outN`: if $k \neq w$ and $I_k \subseteq I_w$, then $k \to w$ **and** $O_w \subseteq O_k$.
- `maxFree_inN_injective`: all incoming neighborhoods $I_v$ are pairwise distinct (zero ties in $J$).
- `maxFree_rigid_outN_inter_J_strict`: under `DomPrices.Rigid`, $I_k \subsetneq I_w$ forces $O_w \cap J \subsetneq O_k \cap J$.
- `domPrices_full_exists_supp_J`: in any `DomPrices.Full D c` certificate (without needing maximality), the head price $v$ may be pushed onto $J$ without changing $y$ or total mass $\sum_j v_j$.
- `domPrices_full_of_fdn_tight_on_J`: any FDN KKT pair $(x, \mu)$ that is tight on $J$ with $\sum_j \mu_j \ge c$ immediately yields the nonnegative `DomPrices.Full D c` certificate $(y, v) = (x, \mu)$.

## 2. Exact LP dual obstruction bounds and necessity of `IncomingCuts`

- `domPrices_full_le_dual_eq`: any $x, h \ge 0$ with $A^\top x \ge \mathbf{1}$, $\operatorname{supp}(h) \subseteq J$, and $E x = A h$ bounds every signed `DomPrices.Full D c` certificate by $c \le \sum_j h_j$.
- `domPrices_nonneg_le_dual_ge`: for any nonnegative certificate ($y \ge 0$), even the relaxed inequality $E x \le A h$ forces $c \le \sum_j h_j$.
- **Exact necessity of strong connectivity (`OneWay(k=12, dB=11)` in [check_dom_price_structure.py](check_dom_price_structure.py)):** take $A = C_{37}(1..12)$, $B = C_{37}(1..11)$, and one-way arcs $A \to B$ with $I_A(b_r) = A \setminus \{r, r+12, r+24, r+36\}$ (33 parents per $b_r$, avoiding every 12-interval so $J = V$). This 74-vertex 3-free digraph has full-rank $A$ (hence `DomPrices.Rigid` holds vacuously), $J = V$, yet $x = (\frac{1}{12}\mathbf{1}_A, 0)$ and $h = (0, \frac{1}{33}\mathbf{1}_B)$ satisfy $A^\top x \ge \mathbf{1}$ and $E x = A h$ **exactly** with $\sum_j h_j = \frac{37}{33} < 3$. Hence `IncomingCuts` in `DomPrices.ResidualPrices` cannot be dropped.
- **Exact necessity of `MaxFree 3` even with strong connectivity (`Bridge2` in [check_dom_price_structure.py](check_dom_price_structure.py)):** adjoining a 2-vertex return bridge $w_1 \to w_2$ (`B → w_1 → w_2 → A`) yields a 76-vertex **strongly connected**, 3-free, non-maximal digraph with $B \subseteq J$ on which the same $(x, h)$ (zero on $w_1, w_2$) satisfies $A^\top x \ge \mathbf{1}$ and $E x = A h$ **exactly** with $\sum_j h_j = \frac{37}{33} < 3$. Hence `MaxFree 3` cannot be dropped from `DomPrices.ResidualPrices` either.

## 3. Exact composite-vector (`z = x + μ` and `z = x + C d`) KKT identities

For every 2-free digraph $D$ and KKT pair with $E x = A \mu$ and $\sum_i \mu_i = x^\top E x =: G$, let $z = x + \mu$ and $M = \sum_i x_i$:
- `fdn_mass_identity`: $M^2 - 2 M = G + 2\sum_i x_i((A^\top x)_i - 1) + \|x\|_2^2$.
- `fdn_composite_outLoad`: $(A z)_i = M - 1 - x_i - ((A^\top x)_i - 1)$ for every $i \in V$.
- `fdn_composite_nonEdgeQuad`: $z^\top E z = G^2 + G - \|\mu\|_2^2$ (completely independent of $M$ and slack).
- `deficitFDN_composite_nonEdgeQuad`: the unconstrained `DEFICIT-FDN` analogue $z = x + C d$ ($E x = C A d$, $x^\top E x = V - C\|d\|_2^2$, $V = C \sum_i d_i$) satisfies $z^\top E z = V^2 + V - C(C + 1)\|d\|_2^2$.
- `fdn_tight_weighted_gap`: pairing $z = x + \mu$ with any weighted `CH(3)` small-row bound $(A z)_i \le \alpha(\sum z - z_i)$ at a tight-support ($A^\top x = \mathbf{1}$) KKT pair yields $(1 - \alpha) M - 1 - \alpha G \le (1 - \alpha) x_i - \alpha \mu_i$.

## 4. All-$q$ mean-zero operator identity for the `DEFICIT-FDN(q)` Hessian

- `deficitHessian_meanZero_identity`: on every 2-free digraph $D$, subset $U \subseteq V$, scalar $q \in \mathbb{R}$, and $y \in \mathbf{1}^\perp$:
  \[
    y^\top E y + q(q - 2)\sum_{u \in U}(A^\top y)_u^2
    = (q - 1)^2\sum_{u \in U}(A^\top y)_u^2 + \sum_{w \notin U}(A^\top y)_w^2 - \sum_i (y_i + (A^\top y)_i)^2.
  \]
- `deficitHessian_meanZero_norm_bound`: whenever the Hessian is PSD on $\mathbf{1}^\perp$ (for $q \ge 2$), $\|(I + A^\top) y\|_2^2 \le (q - 1)^2 \|A^\top y\|_2^2$.

## Verification

Run `python checkpoints/direct_capstone/check_dom_price_structure.py` (without `-O`).

# `SEYMOUR-PACK(q)`, Seymour–Fisher Losing Distributions, Weighted-Seymour KKT Laws, and Cut-Price Stochastic Dominance

[SeymourPack.lean](DirectCH/SeymourPack.lean) adds four structural theorems connecting the two remaining live routes to full Caccetta–Häggkvist (`StarPlusGraph` / `QuadOneVec` and `NoPairThrough` / `CutPrices`):

## 1. Real-Weighted Seymour & Unconditional Seymour–Fisher Losing Distributions (`𝒮⁺(D), 𝒮⁻(D) ≠ ∅`)

- `weighted_secondNeighborhood_real` & `weighted_secondNeighborhood_real_rev`: lift [PruningBlowup](DirectCH/PruningBlowup.lean)'s `weighted_secondNeighborhood_nat` to arbitrary nonnegative real weights `w : V → ℝ` on every nonempty $3$-free digraph $D$:
  \[
    \exists v \in V,\; w(O_v) \le w(E_v) \qquad\text{and}\qquad \exists u \in V,\; w(I_u) \le w(E_u).
  \]
- `seymourFisher_forward` & `seymourFisher_reverse`: via finite minimax (`BR.FiniteDual.fair_of_no_bad`), every nonempty $3$-free digraph unconditionally admits forward and reverse Seymour–Fisher losing distributions:
  \[
    \exists y \in \Delta_V,\; \forall i \in V,\; (A^\top y)_i \le (E y)_i
    \qquad\text{and}\qquad
    \exists y \in \Delta_V,\; \forall i \in V,\; (A y)_i \le (E y)_i.
  \]

## 2. Zero-Offset All-$q$ LP Reduction `SeymourPack q D` & Single-Vector `OneVecRev D`

Eliminating the offset $(M_J(y) - 1/q)$ from [StarPlusGraph](StarPlusGraph.md) gives the zero-offset LP
\[
  \operatorname{SeymourPack}(q, D):\qquad
  \exists\, y, p \in \Delta_V:\quad
  \bigl(\forall i \in V,\; (q - 2)(A p)_i \le (E y)_i\bigr) \;\wedge\;
  \bigl(\forall j \in J,\; (A^\top y)_j \le \tfrac{1}{q}\bigr).
\]
- `starPlusGraph_of_seymourPack` & **`literal_CH_of_seymourPack_sc_rigid`**: full literal `CH.CaccettaHaggkvistConjecture` (all $q \ge 3$) reduces unconditionally to `SeymourPack q` on strongly connected, maximal $q$-free, `QuadRigid q` (and $4$-cycle-containing at $q = 3$) digraphs.
- `seymourPack_oneWayCut`: lifts `SeymourPack q` across any nonempty one-way cut on maximal $q$-free digraphs via `maxFree_J_subset_of_oneWayCut`.
- `OneVecRev D` ($\exists y \in \mathcal{S}^+(D),\; (A^\top y)_J \le 1/3$) & `oneVecRev_vertex_imbalance`: inside $\mathcal{S}^+(D)$, any vertex with $y(I_j) \le y(O_j)$ automatically obeys $y(I_j) \le (1 - y_j)/3$.

## 3. Unconditional Weighted-Seymour KKT Laws (`WS-1`, `WS-3`, `WS-4`, Forward `a=1,b=1`)

At any KKT pair $(x, \mu)$ of `quadExcess 3 D` ($E x + (X/3 - 1)\mathbf{1} = A \mu$, $M = \sum \mu = X + Q$, $s_v = x(I_v) - 1$):
- `quadExcess_kkt_ws1`: $\exists v,\; X/3 \le \mu(O_v) - s_v$.
- **`quadExcess_kkt_ws3`:** $\exists v,\; 2 \mu(I_v) + \mu_v + s_v \le M - X/3 = \frac{2}{3} M + \frac{1}{3} Q$, unconditionally proving strict weighted `CH(3)` on $(D^{\mathrm{rev}}, \mu)$ whenever $Q < 0$ (even at full support $\operatorname{supp} \mu = V$).
- `quadExcess_kkt_ws_fwd` & `quadExcess_kkt_ws_fwd1`: $\forall t \ge 0,\; \exists v,\; \frac{5}{3} X - 3 \le (2 - t)\mu(O_v) + t \mu(E_v) + x_v + s_v$, specializing at $t = 1$ to $\mu(I_v) + \mu_v - x_v - s_v \le 3 + Q - \frac{2}{3} X$.

## 4. Theorems M1 & M2 — Cut-Price Stochastic Dominance & Two-Equalizer Cross-Covariance Floor

Because [CrossTwenty](CrossTwenty.md) refutes unrestricted `CollisionThrough` via prices that violate `Rates.total`, closing `NoPairThrough` requires properties of genuine polymatroid-base cut prices (`CutBasePrices D a b h g`, matching `CrossCut.CutPrices` via `CrossSuffix` and `CrossLinks`):

- **`reciprocal_threshold_sandwich` & `reciprocal_stochastic_dom` (Theorem M1):** Purely via finite-set Abel summation (zero calculus), every genuine `CutBasePrices D a b h g` pair obeys first-order stochastic dominance $H \succeq_{\mathrm{st}} 1/G$ under the $h$-tilted arc weight $b_k a_l h_{kl}$:
  \[
    \forall c > 0:\quad \sum_{k \to l,\; h_{kl} < c} b_k a_l h_{kl} \;\le\; \sum_{k \to l,\; g_{lk} > 1/c} b_k a_l h_{kl},
    \qquad
    \sum_{k \to l} b_k a_l h_{kl}\, \phi(1/g_{lk}) \;\le\; \sum_{k \to l} b_k a_l h_{kl}\, \phi(h_{kl})
  \]
  for every $\phi$ monotone on $(0, \infty)$. This immediately separates genuine cut prices from `CrossTwenty`'s unrestricted fake prices, which pass $\mathbb{E}[H G] \approx 1.000007 \ge 1$ yet **violate** the threshold sandwich at $c = 40000/39821$ (`6078.10775 > 5549.10825`).
- **`reciprocal_prod_sum_ge` & `reciprocal_entropy_nonneg`:** Specializing $\phi(x) = -x^{-1}$ and $\phi(x) = \log x$ gives unconditionally
  \[
    \sum_{k \to l} b_k a_l \;\le\; \sum_{k \to l} b_k a_l\, h_{kl} g_{lk}
    \qquad\text{and}\qquad
    0 \;\le\; \sum_{k \to l} b_k a_l h_{kl} \log(h_{kl} g_{lk}).
  \]
- **`twoEqualizer_sum_eq`, `twoEqualizer_cross_budget`, & `twoEqualizer_cut_variance_floor` (Theorem M2):** Pairing forward ($w_i + 3 w(O_i) = W + 1$) and reverse ($v_i + 3 v(I_i) = V + 1$) shifted equalizers gives $V = W$, $v^\top E v + w^\top E w = 2 v^\top A w - 2 W - \frac{1}{3}\|v - w\|_2^2$, and the strict cross-covariance floor
  \[
    2 W + \frac{1}{3}\|v - w\|_2^2 \;\le\; \sum_{k \to l} v_k w_l (h_{kl} - 1)(g_{lk} - 1).
  \]

## Verification

Run `python checkpoints/direct_capstone/check_seymour_pack.py` (without `-O`).

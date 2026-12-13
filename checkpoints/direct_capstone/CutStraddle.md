# Cut-Price Hinge Law (M8), Doubly-Cheap Arc Intersection (M9), Within-Row Straddle Obstruction (M10), and Two-Equalizer Seymour–Fisher Separation (M6)

[CutStraddle.lean](DirectCH/CutStraddle.lean) builds directly on [SeymourPack](DirectCH/SeymourPack.lean) (`reciprocal_stochastic_dom`, `twoEqualizer_cross_budget`, and `seymourFisher_forward`) to establish four unconditional structural theorems narrowing `NoPairThrough` (`CH(3)`):

## 1. Theorem M8 — Exact Cut-Price Hinge Law & Global Minimum-Price Spread Floor (`reciprocal_hinge_le`, `price_min_spread_floor`)

Specializing `reciprocal_stochastic_dom` to the monotone test function $\phi(x) = -\min(c_0 / x, 1)$ gives, for every $c_0 > 0$ and every genuine `CutBasePrices D a b h g` pair (without `ShiftFirst` or calculus),
\[
  \sum_{k \to l} b_k a_l\, h_{kl}\, (1 - c_0 g_{lk})_+
  \;\le\;
  \sum_{k \to l} b_k a_l\, (h_{kl} - c_0)_+.
\]
- **`price_min_spread_floor`:** Taking any global lower bound $0 < c_0 \le \min_{k \to l} h_{kl}$ eliminates all forward-row straddling at $c_0$ and forces
  \[
    (1 + c_0^2)\, W \;\le\; (1 - c_0)^2 \sum_{k \to l} w_k w_l,
  \]
  unconditionally excluding near-$1$ price profiles (`1 - h_min < √(3 / (W + 1))`). For instance, `CrossTwenty`'s unrestricted fake prices pass Theorem M8 at $c_0 = 1$ yet strictly violate it at $c_0 = 39821/40000$ (`58.92653 > 56.59500`).

## 2. Theorem M9 — Doubly-Cheap Arc Intersection (`doublyCheap_arc_floor`, `doublyCheap_twoEqualizer_floor`, `doublyCheap_mass_gt_three_W`, `exists_doublyCheap_arc`)

Adding forward and reverse Theorem M8 at $c_0 = 1$ resolves the shared-cheap-arc question raised in [CrossPivot](CrossPivot.md) for genuine `CutBasePrices`:
- **`doublyCheap_arc_floor`:** For any two-sided `CutBasePrices` pair $(h, g)$ on $(D, a, b)$ and $(D^{\mathrm{rev}}, b, a)$,
  \[
    \frac{1}{2}\sum_{k \to l} b_k a_l \bigl[(1 - h_{kl}) + (1 - g_{lk}) + (h_{kl} - 1)_+(1 - g_{lk})_+ + (g_{lk} - 1)_+(1 - h_{kl})_+\bigr]
    \;\le\;
    \sum_{k \to l} b_k a_l\, (1 - h_{kl})_+ (1 - g_{lk})_+.
  \]
- **`doublyCheap_twoEqualizer_floor`:** On paired forward/reverse shifted equalizers $(w, v)$,
  \[
    W + \frac{1}{6}\|v - w\|_2^2 \;\le\; \sum_{k \to l} v_k w_l\, (1 - h_{kl})_+ (1 - g_{lk})_+.
  \]
- **`doublyCheap_mass_gt_three_W` & `exists_doublyCheap_arc`:** On any single-equalizer `ShiftFirst D 3` counterexample with `price_floor` ($h_{kl} > 2/3$), doubly-cheap arcs ($h_{kl} < 1 \wedge g_{lk} < 1$) must exist and carry total arc weight strictly exceeding $3 W$.

## 3. Theorem M10 — Exact Within-Row Straddle Obstruction (`straddle_obstruction_with_floor`, `no_monotone_row_cutPrices`)

Define the within-row and within-column threshold-$1$ deficits, excesses, and straddles:
\[
  L_i^+ := \sum_{j \in O_i} w_j (1 - h_{ij})_+,\quad
  E_i^+ := \sum_{j \in O_i} w_j (h_{ij} - 1)_+,\quad
  S_i^+ := \min(L_i^+, E_i^+),
\]
and analogously $L_l^-, E_l^-, S_l^-$ for $g_{lk}$ on $I_l$. Using $E_i = 2 O_i - I_i - 1$, $\sum_i w_i (I_i - O_i) = 0$, and the sharp pointwise bound $\frac{2}{3}(2\delta + 1)_+ - (-\delta - 1)_+ - \frac{4}{3}\delta \ge \frac{2}{3}$ inside Theorem M8 at $c_0 = 1$:
- **`straddle_obstruction_with_floor`:**
  \[
    \frac{2}{3} W + \frac{2}{3}\sum_{l \in V} w_l S_l^- + \sum_{k \to l} w_k w_l \bigl(h_{kl} - \tfrac{2}{3}\bigr)(1 - g_{lk})_+
    \;\le\;
    \sum_{i \in V} w_i S_i^+.
  \]
- **`no_monotone_row_cutPrices`:** Under `price_floor` ($2/3 \le h_{kl}$), every `ShiftFirst D 3` counterexample whose forward rows do not straddle $1$ ($S_i^+ = 0$ for all $i$, in particular all row-constant cut prices) is unconditionally ruled out. The exact remaining obstruction on `NoPairThrough` is strongly straddling forward rows with $\sum_i w_i S_i^+ > \frac{2}{3} W$.

## 4. Theorem M6 — Two-Equalizer Seymour–Fisher Separation (`twoEqualizer_seymourFisher_gap`, `twoEqualizer_l1_ge_two`, `no_selfDual_shiftEqualizer`)

Pairing any forward Seymour–Fisher losing distribution $y \in \mathcal{S}^+(D)$ (`seymourFisher_forward`, $A^\top y \le E y$) with forward and reverse shifted equalizers $(w, v)$ ($v \ge 0$) proves:
\[
  \frac{1}{2} \;\le\; \sum_{i \in V} (w_i - v_i)\bigl(y(I_i) + \tfrac{1}{3} y_i\bigr),
  \qquad
  2 \;\le\; \sum_{i \in V} |w_i - v_i|,
\]
immediately ruling out any self-dual ($w = v \ge 0$, i.e. $w$-Eulerian) shifted equalizer (`no_selfDual_shiftEqualizer`).

## 5. Theorem M11 — Exact Cheap-Set Saturation Law (`cheapSet_saturation_identity`, `cheapSet_saturation_bound`, `cheapSet_inN_avoids_twoStep`)

For any $3$-free shifted equalizer ($w_j + 3 w(O_j) = W + 1$), any vertex $i$, any subset $X \subseteq O_i$ with $\overline{X} = O_i \setminus X$ and non-edge $2$-step reach $R = R_i^+(X) = \{z \in E_i : \exists x \in X,\, x \to z\}$, any sink subset $U \subseteq X$ (no arcs from $U$ to $X \setminus U$), and every $u \in U$:
\[
  w_i + 3\bigl(w(X) - w(R)\bigr) + 3 w(\overline{X} \setminus O_u) + 3 w(R \setminus O_u)
  \;=\;
  w_u + 3 w(O_u \cap U).
\]
Paired with vertex-minimality $w_u + 3 w(O_u \cap U) \le w(U)$ on $U \subseteq O_i \subsetneq V$, this strictly sharpens `CutPrices.terminal` by exposing the exact domination deficit $3 w(\overline{X} \setminus O_u) + 3 w(R \setminus O_u)$ (`cheapSet_saturation_bound`), and shows that near-tight straddlers force $u$ to dominate almost all of $\overline{X} \cup R$ while excluding $I_u$ from $R_i^+(O_i)$ (`cheapSet_inN_avoids_twoStep`).

## Verification

Run `python checkpoints/direct_capstone/check_cut_straddle.py` (without `-O`).

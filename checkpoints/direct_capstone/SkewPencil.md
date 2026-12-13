# Skew-Pencil Crossing Refutation (`n = 30`), `Skew.First` Sign & Pole Laws, Theorems M12–M13, and `StrictE` Backbone

[SkewPencil.lean](DirectCH/SkewPencil.lean) advances the [SkewThree](SkewThree.md) matrix-pencil interpolation
\[
  M_t \;=\; (I + 3 A - J) - t(A - A^\top) \;=\; (1 - t) M_0 + t M_1, \qquad 0 \le t \le 1,
\]
in four parts:

## 1. Exact `n = 30` (`s = 1`) Refutation of Unrestricted `¬ Skew.Crossing` (`exists_skewCrossing_s1_n30`)

Ruling out `Skew.Crossing` as stated in [SkewThree](DirectCH/SkewThree.lean) is impossible on completed (`ShortReturnComplete`) $3$-free digraphs:
- `skew30Adj` (`Fin 30 → Fin 30 → Prop`) joins two disjoint $C_4$ supports (`S_u = {0,1,2,3}`, `S_v = {4,5,6,7}`, with `v → u` arcs only and $v^\top A u = 1/2 > 0 = u^\top A v$) via 22 helper vertices patched to `ShortReturnComplete`.
- `skew30_isQFree3`, `skew30_shortReturnComplete3`, and **`pencilMat_zero_isUnit_of_card_mod_three`** (proving $M_0 \equiv I - J$ has exact inverse $I + J$ in $\mathbb{Z}/3\mathbb{Z}$ whenever $3 \mid n$) certify `IsQFree D 3`, `ShortReturnComplete D 3`, `IsUnit M₀`, `M₁ u = 0`, `vᵀ M₁ = 0`, $u \neq v$, $\min u = \min v = 0$, and $v^\top K u = +1/2 > 0$.
- Consequently, closing `CH(3)` through `SkewThree` requires the stronger `Skew.First` invariants (`Live D r` / $M_r^{-1} \ge 0$ on $[t, s)$) or bounding $Q(y - x)/W$ (`Bounded G`).

## 2. `Skew.First` Sign Obstruction, Exact Pencil Pole Floor (`W(r) ≥ 1/(1-r)`), & Theorem M13

- **`pencil_transpose_null_eq`, `skew_live_forces_neg_Ku`, & `skew_live_forces_neg_vK`:** Whenever $M_s u = 0$, $u^\top M_r = -(3 - r - s)(K u)^\top$ holds identically. Thus any `Live D r` ($r < s \le 1$) forces $\exists w,\ (K u)_w < 0$ and $\exists z,\ (v^\top K)_z < 0$, immediately ruling out every $K u \ge 0$ crossing (such as interior $s \in (0, 1)$ crossings supported on $C_{3d+1}$, including the `n = 100, s = 2/3` crossing).
- **`pencil_inv_seymour_ge` & `pencil_mass_pole_floor`:** Whenever $P_r \ge 0$ satisfies $P_r M_r = I$ ($r < 1$), pairing $M_r - M_1 = (1 - r) K$ with any reverse Seymour–Fisher distribution $p \in \mathcal{S}^-(D)$ (`seymourFisher_reverse`, $A p \le E p$) yields entrywise
  \[
    (1 - r)\, P_r K p \;\ge\; p, \qquad (1 - r)\, y^\top K p \;\ge\; 1, \qquad W(r) \;=\; \sum_i y_i \;\ge\; \frac{1}{1 - r}
  \]
  in three lines without calculus or an exponential barrier.
- **Theorem M13 (`shiftInv_seymour_ge_two`, `shiftInv_sub_two_in_cone`, `twoEqualizer_seymour_gap_three`):** At $r = 0$, for every $p \in \mathcal{S}^-(D)$:
  \[
    2 p_k + \bigl(P(p + 3 A^\top p)\bigr)_k \;\le\; w_k, \qquad M_0(w - 2 p) \;\ge\; p \;\ge\; 0, \qquad 3 \;\le\; \sum_i (w_i - v_i)\bigl(p_i + 3 p(I_i)\bigr).
  \]

## 3. Theorem M12 — Quantitative Seymour Mass Floor (`seymour_mass_floor`, `shiftEqualizer_outExcess_mass_ge_one`)

On every finite $3$-free digraph with $w \ge 0$ and $\tau > 0$, if $A_\tau = \{u : w(O_u) - w(E_u) < \tau\} \subsetneq V$, applying `weighted_secondNeighborhood_real` to $V \setminus A_\tau$ proves $w(A_\tau) \ge \tau$. On any shifted equalizer $w_i + 3 w(O_i) = W + 1$, the excess-outload set $\{u : w(I_u) < w(O_u)\}$ carries weight at least $1$.

## 4. `StrictE` (`STRICT-E SEYMOUR-CH(3)`) Complete Reduction Backbone

`StrictE D := ∃ y ∈ Δ_V, (∀ i, y(I_i) ≤ y(E_i)) ∧ (∀ i, y_i + 3 y(I_i) ≤ 1)` is the simultaneous Farkas certificate for the entire $M_t$ pencil:
- `strictE_kills_live_pencil`: rules out `Live D t` for all $t \in [0, 1]$ simultaneously.
- `strictE_oneWayCut`, `strictE_subst`, `strictE_of_arcSub`: unconditionally closed under one-way cuts (reduces to strongly connected), arbitrary modular substitution (reduces to prime), and arc deletion / completion to maximal $3$-free.
- `literal_CH3_of_strictE`: implies full literal `CH(3)` ($n \le 3 r$).

## Verification

Run `python checkpoints/direct_capstone/check_skew_pencil.py` (without `-O`).

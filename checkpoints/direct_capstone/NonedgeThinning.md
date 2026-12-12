# Unit-Capped Non-Edge Thinning & Weighted-BCCT Non-Saturation

Two new Lean modules tighten both halves of the Direct CH Capstone under standard axioms:

## 1. Unit-Capped Non-Edge Thinning (`DirectCH/NonedgeThinning.lean`)

Let $E = J - I - A - A^\top$ be the non-edge adjacency matrix of an oriented graph $D$ on $V$, and put $\rho = q(q - 2)$ for $q \ge 3$.

- **Primal (`HasNonedgeThinning q D`):** There exists a symmetric weight matrix $0 \le W \le E$ (entrywise in $[0,1]$, supported only on non-edges) such that for all signed $x \in \mathbb{R}^V$ and all $t \in \mathbb{R}$,
  $$q(q - 2)\left(\sum_{u \in V} \bigl(t - (Ax)_u\bigr)^2 - t^2\right) + x^\top W x \ge 0.$$
- **Affine / Girth-Energy Form (`hasNonedgeThinning_iff_affine`):** For $q \ge 3$, this holds iff $\gamma^*(D) \le \frac{1}{q(q-2)}$, where
  $$\gamma^*(D) := \min\left\{c \ge 0 \;\middle|\; \exists\, \text{symmetric } 0 \le U \le c E,\;\; \forall x \in \mathbb{R}^V,\; \|Ax - \mathbf{1}\|_2^2 + x^\top U x \ge 1\right\}.$$
- **Unconstrained Vector Dual (`NonedgeThinningVec q D`):** Dropping all sign and non-edge alignment assumptions on $v_1,\dots,v_n \in \mathbb{R}^d$,
  $$q(q - 2)\left(\sum_{u \in V} \|\mathbf{t} - (Av)_u\|_2^2 - \|\mathbf{t}\|_2^2\right) + \sum_{\{u,z\} \in E} 2\max\bigl(\langle v_u, v_z\rangle, 0\bigr) \ge 0.$$
  `nonedgeThinningVec_of_primal` proves `HasNonedgeThinning q D → NonedgeThinningVec q D`.
- **Structural Closures:**
  - Out-closed subset & terminal-SCC reductions (`nonedgeThinningVec_of_outClosed`, `hasNonedgeThinning_of_outClosed`, `exists_terminal_outClosed_scc`), reducing unconditionally to **strongly connected** $q$-free digraphs.
  - Sinks (`W = 0`), source deletion, transitive tournaments $T_n$ (`n ≥ 1`), and tight directed cycles $C_{q+1}$ (`W = E`, exact SOS identity for all $q \ge 3$).
  - Exact zero-loss closure under arbitrary modular substitution $D_0[x_0 \leftarrow H]$ for both primal (`hasNonedgeThinning_subst`) and unconstrained vector dual (`nonedgeThinningVec_subst`).
- **Exact Bridge to `SliceNonedgeSPN` and Literal `CH`:**
  For every oriented graph $D$ and $q \ge 3$, whenever $\langle v_u, v_z\rangle \ge 0$ on non-edges,
  $$(q - 1)\,\Phi_q(D, v, V) = \sum_{u \in V} \|V - v_u - q(Av)_u\|_2^2 + q\,\mathcal{E}_{\mathrm{thin}}(q, D, v, V/q),$$
  proving `sliceNonedgeSPN_of_nonedgeThinningVec`, `literal_CH_of_strong_nonedgeThinningVec`, and `literal_CH_of_strong_hasNonedgeThinning`.

## 2. Weighted-BCCT Non-Saturation & `M1` Bridge (`DirectCH/CriticalBCCT.lean`)

1. **All-$q$ Girth Preservation of $R^+$ (`residualPlus_isQFree`):** For every $q \ge 2$ and every $q$-free extension $H \supseteq G$, the strict BCCT residual-expansion relation $R^+(G, H)$ ($u \to v \iff v \ne u \wedge v \in (R_u)^+$) is still a $q$-free extension of $G$.
2. **Exact Non-Saturation Obstruction on `PurePSDCriticalObstruction 3 m`:**
   - For every $q \ge 3$, `residual_self_eq_singleton` proves $R_v(G, G) = \{v\}$, so $\Phi_w(R(G, G)) = w^\top A w$.
   - At $q = 3$, `plusG_closedOutN_eq_compl_inN_q3` and `expW_union_nonNeighbors_q3` prove that adding any non-neighbor subset $S \subseteq E(u)$ to $N^+[u]$ changes $b_w$ by exactly $w(N^+(S) \cap N^-(u)) - w(S)$.
   - Combining `OrientedClosure.weighted_bcct_contraction` with `strict_asymmetry_and_conjE_violation_q3` proves `not_isWSaturated_q3`, unconditionally extracting:
     - a primal non-saturation cut $u \in V$, $\emptyset \ne S \subseteq E(u)$ with $w(N^+(S) \cap N^-(u)) < w(S)$ (`exists_nonSaturation_cut_q3`),
     - a dual non-saturation cut $v \in V$, $\emptyset \ne T \subseteq E(v)$ with $r(N^-(T) \cap N^+(v)) < r(T)$ (`exists_nonSaturation_cut_rev_q3`), and
     - a strict $w$-saturated minimizing oriented extension $H^* \supsetneq G$ with $\Phi_w(R(H^*)) \le \Phi_w(H^*) < w^\top N_2 w < (q_0 - 2) w^\top A w$ (`exists_strict_minimizing_extension_q3`).
   This strictly separates `PurePSDCriticalObstruction 3 m` from both $C_{3r+1}$ and fractional $(1 + \varepsilon) C_{3r+1}$ controls.
3. **Pure Oriented-Graph Mixed-Neighborhood Bridge (`M1 → CH(3)`):**
   `literal_CH3_of_mixed_neighborhood_bound` and `literal_CH3_of_weighted_mixed_neighborhood` prove that establishing $\exists v,\; d^-(v) + d^{++}(v) \ge 2 d^+(v)$ (or its positive-weighted form) on all oriented graphs closes literal `CH(3)`.

## Executable Verification

Run `python checkpoints/direct_capstone/check_nonedge_thinning.py` to independently check exact rational/SDP thinning certificates (`γ*(D) ≤ 1/(q(q-2))`) on $C_4$, $C_5$, $C_7(1,2)$, $C_8(1,2)$, $C_4[C_4]$, `danham_n10`, and `C_4[1,1,1,C_8(1,2)]`, plus the `M1` mixed-neighborhood bound and `R⁺` girth preservation on extremal controls.

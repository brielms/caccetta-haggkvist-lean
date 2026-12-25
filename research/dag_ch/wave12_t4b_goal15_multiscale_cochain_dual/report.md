# Wave 12 Slot 4B: Global Multiscale Cochain Duals $(\theta, y_C)$, Cyclic Coboundary Subspace ($y = d_1^{\mathrm{cyc}} w$), Scale-Invariant Quicksort 2-Cochains, & Support-$\mathrm{QFree}(4)$ Circulation Polytope Anatomy (`Goal 15`)

> **Scope & Status:** Target 4 (`Goal 15`: All-$n$ Weighted-Eulerian & Regular `CH(4)`, `P52`/`P53`/`P61`/`V54`) — Angle B (Global Multiscale Cochain Duals & Circulation-Polytope Potential Duality).  
> **Verification Suite:** [`verify_t4b_multiscale_cochain_dual.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t4b_goal15_multiscale_cochain_dual/verify_t4b_multiscale_cochain_dual.py) — standalone Python/NumPy/SciPy exact `Fraction` + HiGHS LP verifier; exits `0` with `0` warnings under `python -u -B -W error` in `14.50s`.  
> **Grounding References:** [`wave11_slot5_complement_hodge_goal15/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot5_complement_hodge_goal15/report.md) (`V54`, `W49`), [`datg_ext2_tournament_flag_datg/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext2_tournament_flag_datg/report.md) (`V43`), [`astra_c5_eulerian_qfree4_closure/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_c5_eulerian_qfree4_closure/report.md) (`V40`), and [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) (`P52`, `P53`, `P61`, `W01`–`W51`, `D01`–`D57`).

---

## 1. Executive Summary & Headline Ledger

We execute a complete dual-LP, simplicial-cochain, and circulation-polytope investigation of **Goal 15** (`WeightedEulerianCH4_via_TournamentTriangleMarking`), proving **ten elementary Lean-ready theorems** while diagnosing **four exact structural obstructions** (`[OBSTRUCTED]`) that sharpen the remaining frontier between `1.11889` (`V54`, binary) / `1.15470` (`V43`, fractional) and **`1.00000`**.

**Honest Bottom Line:** Neither the circulation-polytope potential dual nor the cyclic-coboundary / quicksort 2-cochain duals closed unconditional all-$n$ Goal 15 (`1.00000`) or beat `V54`'s binary ceiling `1.11889` globally yet. However, this investigation uncovered **four major structural breakthroughs** that dramatically compress the dual space of Goal 15 and solve the multiscale composition & quicksort barriers of `V43`/`V54`:

1. **Cyclic Coboundary Collapse ($\binom{n}{3} \to \binom{n}{2}$):** Restricting the 2-cochain $y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}$ to the cyclic coboundary subspace $y = d_1^{\mathrm{cyc}} w$ ($w \in \mathbb{R}_{\ge 0}^{E_T}$) replaces the $\binom{n}{3}$-constraint fractional DTM LP by the $\binom{n}{2}$-constraint **Arc-Averaged 3-Cycle Circulation LP** $\mathrm{LP}_{\mathrm{cob}}(T)$ driven purely by the symmetric PSD cyclic 1-Laplacian $\Delta_1^{\mathrm{cyc}} = \partial_2^{\mathrm{cyc}} d_1^{\mathrm{cyc}}$. It unifies $T_{2m+1}^{\mathrm{rot}}$, Paley $QR_p$, and multiscale $T_5[T_5]$ at **exact zero slack**, and has **0 violations** of $\mathrm{LP}_{\mathrm{cob}}(T) \le \binom{n}{2}$ across **all 531** non-isomorphic tournaments $n \le 7$, **all 15** regular $n = 9$, **all 192** regular circulants $n \in \{13, 15\}$, SA $n \le 12$, prime flips, and **200** exponentially skewed weighted trials!
2. **Exact Rank-1 Tensor Coboundary Composition:** Closes arbitrary-depth iterated substitutions $T_0[T_1, \dots, T_m]$ **both** for $\theta^{(a)} \equiv 0$ blocks **and** for non-zero mean-zero inner potentials $\theta^{(a)} \in [-1, 1]^{V_a}$ (including $T_{2m+1}^{\mathrm{rot}}[TT_r]$ with exact closed-form value $\binom{(2m+1)r}{2} - (2m+1)\lfloor r/2 \rfloor$ for all $m \ge 2, r \ge 1$, Paley outer $QR_p[TT_r]$, and heterogeneous non-regular mixes).
3. **Resolution of `V54`'s Quicksort Gap (`362.50 → 300.00`):** Using the Randomized Quicksort 2-cochain $q_C^{\mathrm{QS}}$ directly (rather than discarding it into a single-slope circulation-span bound) is **100% scale-invariant** across arbitrary-depth equal-size substitutions: the single module-blind formula $y_C = \frac{7}{3}\, q_C^{\mathrm{QS}}$ hits **exact `300 = C(25,2)`** on $T_5[T_5]$, **`595 = C(35,2)`** on $T_7[T_5]$ and $T_5[T_7]$, and **`C(5^k, 2)`** on $(T_5)^{\otimes k}$ for all $k \ge 1$, while beating `1.0000` on all 14 non-rotational regular $n = 9$ and prime flips `T5[T5] + flips`.
4. **Universal 1-Factor Coboundary Theorem & All-$h$ Blind-Forward Wall:** A 5-line proof establishes $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}_{\mathrm{cob}}(T) \le 2\binom{n}{2} - \max_{\sigma \subseteq E_T}\sum_u c_3(u, \sigma(u))$ for **every** strongly connected (even non-regular!) tournament $T$, while a 6-line exact fractional circulation proves **every** real potential $h \in \mathbb{R}^{25}$ satisfies the blind-forward lower bound $U_{C_5[C_5]}^{\mathrm{ori}}(h) \ge 153 > 150$.

### 1.1 Headline Results Table

| Result / Claim | Status | Exact Mathematical Statement / Quantitative Outcome | Verification |
|---|---|---|---|
| **TU & Integral Layering Equivalence for Polytope `(1.5)`** (§2.1) | `[PROVED]` | $B_1(R)$ is totally unimodular $\implies \Phi(R) = \max\{|A(D)| : D \subseteq R\text{ Eul.}\} \in \mathbb{Z}_{\ge 0}$ (2-line proof of $\alpha_{\mathrm{supp}}^* = \alpha^*$), and Goal 15 $\iff \forall R \in \mathrm{QFree}(4)_K,\ \exists h \in \mathbb{Z}^K,\ \sum_{e \in E(R)} (1+h_i-h_j)_+ \le \frac{K(K-1)}{4}$. Exact $\{0,1\}$-layering on $C_5[TT_r]$ ($r \ge 1$). | Module 1: 218 `QFree(4)` (206 non-Eul.), gap `0.0`, int err `0.0`, exact `Fraction` on $C_5[TT_{1..8}]$. |
| **Exact Gap-Credit & Sliding-Window Identities** (§2.2) | `[PROVED]` | $\sum_{E(R)}(1+h_i-h_j)_+ = \sum_{h_i \le h_j}(1-\Delta)_+ - \sum_{\mathrm{Gaps}}(1-\Delta)_+ + \sum_{\mathrm{back}}\min(2\Delta, 1+\Delta)$; for $h_{\pi(a)} = a/s$, forward sum $= \frac{1}{s}\sum_r e_{\mathrm{fwd}}(R[W_r])$. | Module 1: exact `Fraction` across $C_5[C_5], C_5[TT_4], D_{2,1}$. |
| **All-$h$ Blind-Forward Potential Obstruction** (§2.3) | `[OBSTRUCTED]` | Dropping gap credit gives $U_R^{\mathrm{ori}}(h) \ge \Phi(T_h(R))$; explicit 6-line fractional circulation proves $\forall h \in \mathbb{R}^{25},\ U_{C_5[C_5]}^{\mathrm{ori}}(h) \ge 153 > 150$ (empirical min `167`), and $\Phi(T_{\mathrm{nat}}(C_5[TT_{2m}])) = \frac{55}{2}m^2 - \frac{9}{2}m \sim \frac{11}{40} K^2 > \frac{1}{4} K^2$. | Module 1: exact `Fraction` circulation $\ge 305/2$ on 100 random orderings of $C_5[C_5]$ + exact $C_5[TT_{2m}]$ ($m=1..4$). |
| **Cyclic Coboundary Subspace $y = d_1^{\mathrm{cyc}} w$ & Arc-Averaged Primal** (§3.1) | `[PROVED]` / `[OPEN]` | $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}_{\mathrm{cob}}(T) = \min_{w \ge 0, \theta}[\langle c_3, w\rangle + \sum(2+\theta_u-\theta_v - (\Delta_1^{\mathrm{cyc}} w)_{uv})_+]$ (exact dual of $\Delta_1^{\mathrm{cyc}} x \le c_3$). Zero-slack on $T_{2m+1}^{\mathrm{rot}}$, $QR_p$, $T_5[T_5]$. **Conjecture `Cob-FHT`:** $\mathrm{LP}_{\mathrm{cob}}(T) \le \binom{n}{2}$ (`0` viols!). | Module 2: exact `Fraction` certs + ALL 531 $n \le 7$, ALL 15 reg $n=9$, ALL 192 circ $n=13,15$, SA $n=7..12$, 200 wtd trials (`0` viols!). |
| **Exact 3-Cycle Degree-Sum, Eigen-, & Quantile-Stability Laws** (§3.2) | `[PROVED]` | $\forall C \in \mathcal{C}_3(T): c_3(e_1)+c_3(e_2)+c_3(e_3) + a(C)+b(C) = n$; $\Delta_1^{\mathrm{cyc}} c_3 = n c_3 - \partial_2^{\mathrm{cyc}}(a+b)$; $c_3/n \in \mathcal{P}(T)$; $\sum_{j=0}^{m-1}(h_{(j)}-j)^2 \le 2 c_3(H)$. | Module 2: exact integer verification on 44 tournaments. |
| **Scalar $w_e = f(h_T(e))$ Coboundary Ceiling** (§3.3) | `[OBSTRUCTED]` | While $w_e = f(h_T(e))$ ($\theta=0$) achieves $\le 1.000$ on all 15 regular $n=9$ and all 192 regular circulants $n=13,15$, asymmetric regular $n=13$ tournaments reach `opt_f(h) = 1.004459 > 1.000` (while full $\mathrm{LP}_{\mathrm{cob}} \le 1.000$). | Module 5: explicit regular $n=13$ witness (`1.004459 > 1`). |
| **Universal 1-Factor Coboundary Theorem** (§4.1–§4.2) | `[PROVED]` / `[OBSTRUCTED]` | For **every** strongly connected tournament $T$ and 1-factor $\sigma \subseteq E_T$ (or doubly stochastic $W \le T$), $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}_{\mathrm{cob}}(T) \le 2\binom{n}{2} - \sum_u c_3(u, \sigma(u))$. Exact $\binom{n}{2}$ on all $T_{2m+1}^{\mathrm{rot}}$. Tradeoff `min(Unif, 1Fac) <= 1.1145` on all tested regular families, but single-vertex $h_T$ alone is blocked by a 2-point Landau-majorized distribution at `1.1547`. | Module 3: exact `Fraction` on ALL 396 SC $n \le 7$, ALL 15 reg $n=9$, non-reg SC, & 11 regular families. |
| **Zero-Potential & Rank-1 Tensor Coboundary Composition** (§5.1–§5.3) | `[PROVED]` / `[OBSTRUCTED]` | Exact multiscale composition for arbitrary-depth $T_0[T_1,\dots,T_m]$ both for $\theta^{(a)} \equiv 0$ AND for non-zero mean-zero $\theta^{(a)} \in [-1,1]^{V_a}$ via $\omega_{\mathrm{ext}}((a,u),(b,v)) = \frac{\omega_{ab}^{(0)}}{r}(1-\theta_u^{(a)})(1+\theta_v^{(b)})$. Exact formula $\mathrm{LP}_{\mathrm{sym}}(T_{2m+1}^{\mathrm{rot}}[TT_r]) = \binom{(2m+1)r}{2} - (2m+1)\lfloor r/2\rfloor$ ($\forall m \ge 2, r \ge 1$). Pointwise $\Phi$-domination obstructed (`+0.130000` exact on $T_5$ vs $TT_5$). | Module 4: exact `Fraction` on $T_7[T_5], T_5[T_7], (T_5)^{\otimes 3}$, 24 $T_{2m+1}[TT_r]$, 3 $QR_p[TT_r]$, $T_5[\mathrm{Het}_5]$ (`290<300`), & $\Phi$-witness. |
| **Scale-Invariant Quicksort 2-Cochain Theorem & $T_5[TT_r]$ Wall** (§6.1–§6.2) | `[PROVED]` / `[OBSTRUCTED]` | On equal-size $T_{\mathrm{out}}[T_1,\dots,T_m]$, $p_e^{\mathrm{QS}}$ is 100% scale-invariant; universal $y_C = \frac{7}{3} q_C^{\mathrm{QS}}$ closes ALL arbitrary-depth equal-size substitutions of $\{T_3^{\mathrm{rot}}, T_5^{\mathrm{rot}}, T_7^{\mathrm{rot}}\}$ (exact `300` on $T_5[T_5]$, `595` on $T_7[T_5], T_5[T_7]$) and beats `1.000` on 14/15 reg $n=9$ & prime `T5[T5]+flips`. Yet 3-line primal proves single-param `QS` exceeds $\binom{5r}{2}$ on $T_5[TT_r]$ by $\ge \frac{5r(r-1)^2}{2(3r+1)} > 0$ ($\forall r \ge 2$, asymptotic window $[\frac{16}{15}, \frac{17}{15}]$). | Module 5: exact `Fraction` scale-invariance, $y_C = \frac{7}{3} q_C^{\mathrm{QS}}$, 14/15 reg $n=9$, prime flips, & exact $r=2..8$ primal-dual proof. |

---

## 2. Support-$\mathrm{QFree}(4)$ Circulation Polytope: Total Unimodularity, Gap-Credit Decomposition, & All-$h$ Blind-Forward Obstruction

For any finite oriented digraph $R = (V, E(R)) \in \mathrm{QFree}(4)$ on $K = |V|$ vertices (no Eulerian hypothesis on $R$, no tournament completion needed), recall from `V54` §5.1 the **maximum unit-capacity circulation value**
$$\Phi(R) \;:=\; \max\Bigl\{\sum_{e \in E(R)} W_e \;:\; W \in [0, 1]^{E(R)},\ B_1 W = 0\Bigr\},$$
where $(B_1 W)_v := \sum_{u : (v,u) \in E(R)} W_{vu} - \sum_{u : (u,v) \in E(R)} W_{uv}$. By LP duality (`V54` Theorem 5.1(2)), writing $h_i := -\theta_i$ (the "topological height" increasing along forward arcs, so $1 + \theta_j - \theta_i = 1 + h_i - h_j$),
$$\Phi(R) \;=\; \min_{h \in \mathbb{R}^K} \sum_{(i \to j) \in E(R)} \bigl(1 + h_i - h_j\bigr)_+ \;=\; \min_{h \in \mathbb{R}^K} \sum_{(i \to j) \in E(R)} \bigl(1 - (h_j - h_i)\bigr)_+. \tag{2.1}$$

### 2.1 `[PROVED]` Total Unimodularity, 2-Line Proof of $\alpha_{\mathrm{supp}}^* = \alpha^*$, & Exact Integral Layering Equivalence

**Theorem 2.1 (Total Unimodularity & Integral Layering Equivalence for Goal 15).**
*For every finite digraph $R = (V, E(R))$ on $K$ vertices:*
1. **Primal integrality & 2-line proof of $\alpha_{\mathrm{supp}}^* = \alpha^*$:** *The circulation polytope $\mathcal{C}(R) = \{W \in [0, 1]^{E(R)} : B_1 W = 0\}$ is integral. Hence $\Phi(R) = \max\{|A(D)| : D \subseteq R,\ D\text{ Eulerian}\} \in \mathbb{Z}_{\ge 0}$. Because every subgraph of $R \in \mathrm{QFree}(4)$ remains in $\mathrm{QFree}(4)$, $\alpha_{\mathrm{supp}}^* = \alpha^*$ follows immediately.*
2. **Dual integrality (Integral Layering Theorem):** *There always exists an **integer** optimal potential $h^* \in \mathbb{Z}^K$ attaining $\Phi(R)$ in `(2.1)`. For any integer layering $h : V \to \{0, 1, \dots, L-1\}$ with prefix cuts $S_r := \{v : h(v) \le r\}$, strictly forward arcs ($h_j > h_i$) contribute $0$, intra-layer arcs ($h_j = h_i$) contribute $1$, and backward arcs ($h_i > h_j$) contribute $1 + (h_i - h_j)$, giving:*
   $$\sum_{(i \to j) \in E(R)} (1 + h_i - h_j)_+ \;=\; \sum_{r=0}^{L-1} \bigl|E(R[h^{-1}(r)])\bigr| \;+\; \bigl|\{(i \to j) \in E(R) : h_i > h_j\}\bigr| \;+\; \sum_{r=0}^{L-2} e_R\bigl(V \setminus S_r,\ S_r\bigr).$$
3. **Exact equivalence with Goal 15:** *All-$n$ Weighted-Eulerian `CH(4)` (`Goal 15`) holds if and only if for every $K \ge 2$ and every $R \in \mathrm{QFree}(4)_K$, there exists an integer layering $h \in \mathbb{Z}^K$ with $\sum_{(i \to j) \in E(R)} (1 + h_i - h_j)_+ \le \frac{K(K-1)}{4}$ (equivalently $\le \frac{K^2}{4}$ by `P52` blowup).*
4. **Complementary slackness on Eulerian $R$:** *When $R$ is already Eulerian, $\Phi(R) = |E(R)|$, and $h \in \mathbb{R}^K$ is optimal in `(2.1)` if and only if $h_j - h_i \le 1$ on every arc $(i \to j) \in E(R)$.*

*Proof.* The directed node-arc incidence matrix $B_1$ has exactly one $+1$ and one $-1$ in every column, hence is totally unimodular (Hoffman–Kruskal). Appending the identity bounds $0 \le W \le \mathbf{1}$ preserves total unimodularity, and transposing preserves total unimodularity for the dual system $\min\{\mathbf{1}^\top z : z \ge 0,\ z - B_1^\top h \ge \mathbf{1}\}$ with integer right-hand side $\mathbf{1}$. Therefore both primal and dual LPs attain their optima at integer vertices $W^* \in \{0, 1\}^{E(R)}$ and $h^* \in \mathbb{Z}^K$. For part (2), an arc $(i \to j)$ with $h_i > h_j$ crosses precisely $h_i - h_j$ prefix cuts $(S_r, V \setminus S_r)$ backward. Part (3) follows immediately from `P52` (`Goal 15` $\iff \alpha^* \le \frac{1}{4}$) and parts (1)–(2). For part (4), $\sum_{(i,j)\in E(R)} (1 + h_i - h_j)_+ \ge \sum_{(i,j)\in E(R)} (1 + h_i - h_j) = |E(R)|$ by Eulerian balance, with equality iff $1 + h_i - h_j \ge 0$ on all $(i, j) \in E(R)$. $\square$

**Proposition 2.2 (`[PROVED]` — Exact Circulation Value & $\{0,1\}$-Layering Dual on Non-Eulerian $C_5[TT_r]$).**
*For every integer $r \ge 1$, the non-Eulerian $\mathrm{QFree}(4)$ digraph $R = C_5[TT_r]$ on $K = 5r$ vertices satisfies*
$$\Phi\bigl(C_5[TT_r]\bigr) \;=\; \begin{cases} 5(5m^2 - m) = \dfrac{K(K - 2)}{4} & \text{if } r = 2m, \\[4pt] 5(5m^2 + 4m + 1) = \dfrac{K^2 - 5}{4} & \text{if } r = 2m + 1, \end{cases}$$
*attained with zero duality gap by the two-valued $\{0, 1\}$-layering $h(a, t) := \mathbf{1}_{t \ge \lfloor r/2 \rfloor}$ ($a \in \mathbb{Z}_5,\ t \in \{0, \dots, r-1\}$).*

*Proof.* Put $m := \lfloor r/2 \rfloor$, $L_a := \{(a, t) : t < m\}$ ($|L_a| = m$), and $R_a := \{(a, t) : t \ge m\}$ ($|R_a| = r - m$).
- **Dual upper bound ($h = \mathbf{1}_{\bigsqcup_a R_a}$):** Inside each $TT_r$, $L_a \to R_a$ pays $0$ while $L_a \to L_a$ and $R_a \to R_a$ pay $\binom{m}{2} + \binom{r-m}{2}$. Across each join $B_a \to B_{a+1}$, $L_a \to R_{a+1}$ pays $0$, $L_a \to L_{a+1}$ pays $m^2$, $R_a \to R_{a+1}$ pays $(r-m)^2$, and $R_a \to L_{a+1}$ pays $2m(r-m)$. Summing over all $5$ blocks yields $5\bigl[\binom{m}{2} + \binom{r-m}{2} + m^2 + (r-m)^2 + 2m(r-m)\bigr]$, which simplifies to $5(5m^2 - m)$ for $r = 2m$ and $5(5m^2 + 4m + 1)$ for $r = 2m + 1$.
- **Matching exact $\{0, 1\}$ primal circulation:** Define $W \in \{0, 1\}^{E(R)}$ as follows. Put $W = 1$ on every arc in $L_a \to L_a$, $R_a \to R_a$, $L_a \to L_{a+1}$, $R_a \to R_{a+1}$, and $R_a \to L_{a+1}$ (each block contributes $\binom{m}{2} + \binom{r-m}{2} + m^2 + (r-m)^2 + m(r-m)$ arcs). Before filling $L_a \to R_a$ and $L_a \to R_{a+1}$, each vertex $(a, t) \in L_a$ ($0 \le t \le m - 1$) has net out-imbalance $(m - 1 - 2t) - (r - m) = -(r - 2m + 1 + 2t) =: -p_t$ (needing $p_t$ additional outgoing flow), while each vertex $(a, m + u) \in R_a$ ($0 \le u \le r - m - 1$) has net out-imbalance $(r - m - 1 - 2u) + m = r - 1 - 2u =: q_u$ (needing $q_u$ additional incoming flow). Now set:
  - for $r = 2m$ ($p_t = 2t + 1$, $q_u = 2m - 1 - 2u$): $W((a, t), (a, m + u)) := \mathbf{1}_{u \le t}$ and $W((a, t), (a + 1, m + u)) := \mathbf{1}_{u < t}$;
  - for $r = 2m + 1$ ($p_t = 2t + 2$, $q_u = 2m - 2u$): $W((a, t), (a, m + u)) = W((a, t), (a + 1, m + u)) := \mathbf{1}_{u \le t}$.
  In both parities, every $(a, t) \in L_a$ sends exactly $p_t$ units into $R_a \sqcup R_{a+1}$ and every $(a, m + u) \in R_a$ receives exactly $q_u$ units from $L_a \sqcup L_{a-1}$, so $B_1 W = 0$ identically! The added arcs per block sum to $\sum_{t=0}^{m-1} p_t = m(r - m)$, giving total circulation weight $5\bigl[\binom{m}{2} + \binom{r-m}{2} + m^2 + (r-m)^2 + 2m(r-m)\bigr]$, which matches the $\{0, 1\}$-layering dual identically (and shows $\Phi(C_5[TT_r]) / K^2 \to \frac{1}{4}$ even though $C_5[TT_r]$ is non-Eulerian with $\Phi(TT_r) = 0$). $\square$

### 2.2 `[PROVED]` Exact Gap-Credit Decomposition & Sliding-Window Formula

Because Theorem 2.1(4) shows that on an Eulerian $R$ every optimal potential satisfies $\sum_{E(R)} (1 + h_i - h_j)_+ = |E(R)|$, proving $|E(R)| \le \frac{K(K-1)}{4}$ from `(2.1)` requires upper-bounding $\sum_{E(R)} (1 + h_i - h_j)_+$ using $R \in \mathrm{QFree}(4)$. Sorting $V$ so that $h_1 \le h_2 \le \dots \le h_K$ exposes the exact role of non-edges (gaps):

**Theorem 2.3 (Exact Gap-Credit Decomposition & Sliding-Window Formula).**
*For every oriented digraph $R = (V, E(R))$ on $K$ vertices and every potential $h \in \mathbb{R}^K$ (breaking ties arbitrarily to an order $h_{v_1} \le \dots \le h_{v_K}$):*
1. **Exact Gap-Credit Identity:** *Writing $\Delta_{ij} := h_j - h_i \ge 0$ for $i < j$ in $h$-order and $\mathrm{Gaps}(R)$ for nonadjacent unordered pairs of $R$,*
   $$\sum_{(u \to v) \in E(R)} (1 + h_u - h_v)_+ \;=\; \sum_{i < j} (1 - \Delta_{ij})_+ \;-\; \sum_{\substack{\{i, j\} \in \mathrm{Gaps}(R) \\ i < j}} (1 - \Delta_{ij})_+ \;+\; \sum_{\substack{(j \to i) \in E(R) \\ i < j}} \min\bigl(2\Delta_{ij},\; 1 + \Delta_{ij}\bigr). \tag{2.2}$$
2. **Exact Sliding-Window Formula:** *For any linear ordering $\pi = (v_1, \dots, v_K)$ and integer scale $s \in \{1, \dots, K\}$, setting $h_{v_a} := a/s$ yields*
   $$\sum_{\substack{(v_a \to v_b) \in E(R) \\ a < b}} \left(1 - \frac{b - a}{s}\right)_+ \;=\; \frac{1}{s}\sum_{r = -(s-2)}^{K-1} e_{\mathrm{fwd}}\bigl(R[W_r]\bigr), \qquad W_r := \{v_a : r \le a \le r + s - 1\} \cap V.$$

*Proof.*
1. Every unordered pair $\{i, j\}$ with $i < j$ contributes $(1 - \Delta_{ij})_+$ if $(i \to j) \in E(R)$, $0$ if $\{i, j\} \in \mathrm{Gaps}(R)$, and $1 + \Delta_{ij}$ if $(j \to i) \in E(R)$. Subtracting $(1 - \Delta_{ij})_+$ from every pair yields $-\,(1 - \Delta_{ij})_+$ on gaps and $1 + \Delta_{ij} - (1 - \Delta_{ij})_+ = \min(2\Delta_{ij}, 1 + \Delta_{ij})$ on backward arcs (for $\Delta \in [0, 1]$ it equals $2\Delta$; for $\Delta \ge 1$ it equals $1 + \Delta$).
2. Each forward arc $(v_a \to v_b)$ with $1 \le b - a \le s - 1$ belongs to precisely $s - (b - a)$ windows $W_r$ ($b - s + 1 \le r \le a$). Dividing by $s$ gives $(1 - (b-a)/s)_+$. $\square$

### 2.3 `[OBSTRUCTED]` All-$h$ Blind-Forward Potential Obstruction

A natural attempt to beat `V43` Theorem 6(1)'s single-slope circulation-span bound (`181.25 > 150` on $C_5[C_5]$) is to drop the gap credit in `(2.2)` and optimize over **arbitrary nonlinear/multiscale potentials** $h \in \mathbb{R}^K$, obtaining the **oriented blind-forward bound**:
$$U_R^{\mathrm{ori}}(h) \;:=\; \sum_{i < j} (1 - \Delta_{ij})_+ \;+\; \sum_{\substack{(j \to i) \in E(R) \\ i < j}} \min\bigl(2\Delta_{ij},\; 1 + \Delta_{ij}\bigr) \;=\; \sum_{(u \to v) \in E(T_h(R))} (1 + h_u - h_v)_+,$$
where $T_h(R)$ is the tournament obtained from $R$ by orienting every non-edge of $R$ **forward** in $h$-order. We prove rigorously that **no** potential $h \in \mathbb{R}^K$ — linear, piecewise, or multiscale — can ever bring $U_R^{\mathrm{ori}}(h)$ down to $\frac{K(K-1)}{4}$!

**Theorem 2.4 (`[OBSTRUCTED]` — All-$h$ Blind-Forward Potential Wall).**
1. *For every oriented digraph $R$ and every $h \in \mathbb{R}^K$, $U_R^{\mathrm{ori}}(h) \ge \Phi(T_h(R))$.*
2. *On $R = C_5[C_5]$ ($K = 25$, $\frac{K(K-1)}{4} = 150$), for **every** real potential $h \in \mathbb{R}^{25}$ (arbitrary ordering $\pi_h$),*
   $$U_{C_5[C_5]}^{\mathrm{ori}}(h) \;\ge\; \Phi\bigl(T_h(C_5[C_5])\bigr) \;\ge\; 153 \;>\; 150.$$
   *(Empirical minimum over monotone orderings is `167` vs. single-slope `171.29` and `V43` `181.25`.)*
3. *On $R = C_5[TT_{2m}]$ ($K = 10m$, $\frac{K(K-1)}{4} = 25m^2 - \frac{5}{2}m$), the natural block-ordering completion satisfies $\Phi(T_{\mathrm{nat}}(C_5[TT_{2m}])) = \frac{55}{2}m^2 - \frac{9}{2}m \sim \frac{11}{40} K^2 > \frac{1}{4} K^2$ (`101 > 95` at $m=2$, `234 > 217.5` at $m=3$, `422 > 390` at $m=4$).*

*Proof of (2) (6-Line Exact Fractional Circulation).* Fix any $h \in \mathbb{R}^{25}$ and consistent linear ordering $\pi$ of $V(C_5[C_5]) = \bigsqcup_{a \in \mathbb{Z}_5} B_a$. Let $W^{(0)} := \mathbf{1}_{E(R)}$ (value $150$). Inside each block $B_a \cong C_5$, the $5$ gaps of $C_5$ form an undirected $5$-cycle $\overline{C}_5$ oriented acyclically by $\pi$ into $G_a \subseteq T_\pi(R)[B_a]$. Every vertex $v \in B_a$ has undirected degree $2$ in $\overline{C}_5$, so its net out-imbalance $\delta_a(v) := d_{G_a}^+(v) - d_{G_a}^-(v)$ lies in $\{-2, 0, +2\}$ with $\sum_v \delta_a(v) = 0$. Since $G_a$ is acyclic on $5$ vertices, $s_a(v) := (\delta_a(v))_+ \in \{0, 2\}$ and $t_a(v) := (\delta_a(v))_- \in \{0, 2\}$ have equal block sums $\sum_v s_a(v) = \sum_v t_a(v) = 2k_a$ with $k_a \in \{1, 2\}$.

Set $M := \max_{a \in \mathbb{Z}_5} (2k_a) \in \{2, 4\}$. For each $a \in \mathbb{Z}_5$ and $x \in B_a$, define the uniform-padded nonnegative demands
$$r_a(x) := s_a(x) + \frac{M - 2k_a}{5}, \qquad c_a(x) := t_a(x) + \frac{M - 2k_a}{5}.$$
Then $\sum_{x \in B_a} r_a(x) = \sum_{x \in B_a} c_a(x) = M$, $r_a(x) - c_a(x) = \delta_a(x)$, and $\max_x r_a(x), \max_x c_a(x) \le 2 + \frac{M - 2}{5}$. On each complete join $B_a \to B_{a+1}$, define the rank-1 subtraction $\Delta_{a,a+1}(x, y) := \frac{r_a(x)\, c_{a+1}(y)}{2M}$, and set
$$W \;:=\; \mathbf{1}_{E(R)} \;+\; \frac{1}{2}\sum_{a \in \mathbb{Z}_5} \mathbf{1}_{G_a} \;-\; \sum_{a \in \mathbb{Z}_5} \Delta_{a, a+1}.$$
- **Box feasibility ($0 \le W \le 1$):** If $M = 2$, $r_a, c_{a+1} \le 2 \implies \Delta_{a,a+1} \le \frac{4}{4} = 1$. If $M = 4$, $r_a, c_{a+1} \le \frac{12}{5} \implies \Delta_{a,a+1} \le \frac{144}{200} = \frac{18}{25} \le 1$. On gaps $G_a$, $W = \frac{1}{2} \in [0, 1]$.
- **Exact circulation ($\partial_1 W = 0$):** At every $x \in B_a$, $\frac{1}{2}\mathbf{1}_{G_a}$ adds $+\frac{1}{2}\delta_a(x)$ net outflow, while $\Delta_{a,a+1}$ subtracts $\frac{1}{2}r_a(x)$ outflow and $\Delta_{a-1,a}$ subtracts $\frac{1}{2}c_a(x)$ inflow, net change $-\frac{1}{2}(r_a(x) - c_a(x)) = -\frac{1}{2}\delta_a(x)$.
- **Value & integrality:** $\sum W = 150 + 5 \cdot \frac{5}{2} - 5 \cdot \frac{M}{2} \ge 150 + \frac{25}{2} - 10 = \frac{305}{2} = 152.5$. Since $\Phi(T_h(C_5[C_5])) \in \mathbb{Z}$ by Theorem 2.1(1), $\Phi(T_h(C_5[C_5])) \ge 153 > 150$. $\square$

| Template $R \in \mathrm{QFree}(4)$ | $K$ | $\frac{K(K-1)}{4}$ | Exact $\Phi(R)$ | $\mathrm{fas}(R)$ | `V43` Single-Slope | Best Linear $h=a/s$ | Best Monotone `MonoOri` |
|---|---:|---:|---:|---:|---:|---:|---:|
| $C_5$ | 5 | 5.00 | 5.0 | 1 | 5.00 | 5.00 | 5.00 |
| $C_9^{1,2}$ | 9 | 18.00 | 18.0 | 3 | 18.00 | 18.00 | 18.00 |
| $C_{13}^{1,2,3}$ | 13 | 39.00 | 39.0 | 6 | 39.00 | 39.00 | 39.00 |
| $C_5[C_5]$ | 25 | 150.00 | 150.0 | 30 | 181.25 | 171.29 | **167.00** ($> 150$) |
| $C_5[TT_4]$ | 20 | 95.00 | 90.0 | 16 | 103.33 | 102.83 | **101.00** ($> 95$) |
| $C_5[TT_6]$ | 30 | 217.50 | 210.0 | 36 | 240.00 | 238.50 | **234.00** ($> 217.5$) |
| `V40` $F_1(C_5)$ | 25 | 150.00 | 145.0 | 29 | 178.12 | 167.43 | **163.00** ($> 150$) |
| `W44` $D_{2,1}$ | 16 | 60.00 | 23.0 | 3 | 32.00 | 28.50 | 28.00 |

---

## 3. The Cyclic Coboundary Dual Subspace ($y = d_1^{\mathrm{cyc}} w$) & Exact 3-Cycle Identities

We now pivot from pure potentials $h$ (which fail without gap credit) to the full directed flag-complex cochain dual of fractional DTM (`V43` Theorem 2(2)):
$$\mathrm{LP}_{\mathrm{sym}}(T) \;=\; \min_{\substack{\theta \in \mathbb{R}^V \\ y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}}} \left[\sum_{C \in \mathcal{C}_3(T)} y_C + \sum_{(u,v) \in E_T} \Bigl(2 + \theta_u - \theta_v - (\partial_2^{\mathrm{cyc}} y)_{uv}\Bigr)_+\right]. \tag{3.1}$$
Its central difficulty has been the $\Theta(n^3)$-dimensional cone of arbitrary 2-cochains $y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}$. We discover a **canonical $\binom{n}{2}$-dimensional subspace** that captures every known extremizer with exact zero slack and survives every finite and weighted stress-test with zero violations.

### 3.1 `[PROVED]` / `[OPEN]` Cyclic Coboundary Duality ($\binom{n}{3} \to \binom{n}{2}$) & Exact Zero-Slack Extremizers

Restrict $y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}$ to the **nonnegative cyclic coboundary cone** $y = d_1^{\mathrm{cyc}} w$ for $w \in \mathbb{R}_{\ge 0}^{E_T}$, i.e., $y_C := w(e_1) + w(e_2) + w(e_3)$ on every directed 3-cycle $C = (e_1, e_2, e_3) \in \mathcal{C}_3(T)$. Recall the cyclic up-Laplacian $\Delta_1^{\mathrm{cyc}} := \partial_2^{\mathrm{cyc}} d_1^{\mathrm{cyc}} : \mathbb{R}^{E_T} \to \mathbb{R}^{E_T}$ (`V43` Theorem 3(1)), whose entries are $(\Delta_1^{\mathrm{cyc}})_{e, e} = c_3(e)$ and $(\Delta_1^{\mathrm{cyc}})_{e, e'} = \mathbf{1}_{\exists C \in \mathcal{C}_3(T) : e, e' \in C}$ for $e \ne e'$.

**Theorem 3.1 (Cyclic Coboundary Duality & Zero-Slack Unification of Opposite Extremizers).**
*For every finite tournament $T = (V, E_T)$ on $n \ge 2$ vertices:*
1. **Exact primal-dual collapse:** *Define the **Arc-Averaged 3-Cycle Circulation LP**:*
   $$\mathrm{LP}_{\mathrm{cob}}(T) \;:=\; \max\left\{2\sum_{e \in E_T} x_e \;:\; x \in [0, 1]^{E_T},\ \partial_1 x = 0,\ \Delta_1^{\mathrm{cyc}} x \le c_3\right\}.$$
   *(Here $(\Delta_1^{\mathrm{cyc}} x)_e \le c_3(e) \iff \frac{1}{c_3(e)}\sum_{C \ni e} x(C) \le 1$ averages the 3-cycle constraint over all cycles containing $e$.) Then $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}_{\mathrm{cob}}(T)$, and its exact LP dual is the $\binom{n}{2}$-variable cyclic-coboundary problem:*
   $$\mathrm{LP}_{\mathrm{cob}}(T) \;=\; \min_{\substack{w \in \mathbb{R}_{\ge 0}^{E_T} \\ \theta \in \mathbb{R}^V}} \left[\langle c_3,\, w \rangle \;+\; \sum_{(u, v) \in E_T} \Bigl(2 + \theta_u - \theta_v - (\Delta_1^{\mathrm{cyc}} w)_{uv}\Bigr)_+\right]. \tag{3.2}$$
   *Similarly, fixing $\theta \in [-1, 1]^V$ gives $\mathrm{LP}_{\mathrm{cob}}^{\mathrm{unbal}}(T) = \max\{2\sum_v \min(d_x^+, d_x^-) : x \in [0, 1]^{E_T},\ \Delta_1^{\mathrm{cyc}} x \le c_3\}$, and fixing $\theta \equiv 0$ gives $\mathrm{MaxSum}_{\mathrm{cob}}(T)$.*
2. **Immediate universal bounds:** *Because `V43` Theorem 4 uses constant $y_C = \frac{2}{t} = (d_1^{\mathrm{cyc}}(\frac{2}{3t}\mathbf{1}))_C$, `V43` Theorem 4 automatically holds for the stronger relaxation $\mathrm{LP}_{\mathrm{cob}}(T)$: unconditionally $\mathrm{LP}_{\mathrm{cob}}(T) \le n(\sqrt{(n^2+2)/3} - 1) < \frac{2}{\sqrt{3}}\binom{n}{2}$ for all $n \ge 2$, and $\mathrm{LP}_{\mathrm{cob}}(T) \le \binom{n}{2}$ for all $n \le 7$.*
3. **Exact zero-slack unification of all flagship extremizers (with $\theta \equiv 0$):**
   - **All rotational tournaments $T_{2m+1}^{\mathrm{rot}}$ ($m \ge 1$):** Setting $w := \mathbf{1}_{\text{step } m}$ gives $\langle c_3, w \rangle = (2m+1)m = \binom{2m+1}{2}$ and $(\Delta_1^{\mathrm{cyc}} w)_e \ge 2$ on every arc $e$ (exact $2$ on steps $2..m-1$, exact $2$ on step $1$ via $(1,m,m)$ carrying weight $2$, and $\ge m + 1 \ge 2$ on step $m$).
   - **All Paley & skew-Hadamard tournaments $QR_p$ ($p = 4t - 1$):** Setting $w \equiv \frac{8}{3(p+1)}$ gives $\langle c_3, w \rangle = \frac{2}{3}\binom{p}{2}$ and $(\Delta_1^{\mathrm{cyc}} w)_e \equiv 2$.
   - **Multiscale $T_5^{\mathrm{rot}}[T_5^{\mathrm{rot}}]$ ($N = 25$):** Setting $w := \mathbf{1}_{\text{inner step 2}} + \frac{1}{5}\mathbf{1}_{\text{outer step 2}}$ gives $\langle c_3, w \rangle = 25\cdot 2\cdot 1 + 125\cdot 10\cdot \frac{1}{5} = 50 + 250 = 300 = \binom{25}{2}$ with zero edge slack!

*Proof.* For $y = d_1^{\mathrm{cyc}} w$ ($w \ge 0$), $\sum_{C \in \mathcal{C}_3(T)} y_C = \langle \mathbf{1}_{\mathcal{C}_3}, d_1^{\mathrm{cyc}} w \rangle = \langle \partial_2^{\mathrm{cyc}} \mathbf{1}_{\mathcal{C}_3}, w \rangle = \langle c_3, w \rangle$ and $\partial_2^{\mathrm{cyc}} y = \Delta_1^{\mathrm{cyc}} w$. Since $\Delta_1^{\mathrm{cyc}}$ is symmetric, the LP dual of `(3.2)` is $\max\{2\sum_e x_e : x \in [0, 1]^{E_T},\ \partial_1 x = 0,\ \Delta_1^{\mathrm{cyc}} x \le c_3\}$. Every $x \in \mathcal{P}(T)$ satisfies $d_1^{\mathrm{cyc}} x \le \mathbf{1}_{\mathcal{C}_3}$, hence multiplying by the nonnegative matrix $\partial_2^{\mathrm{cyc}}$ gives $\Delta_1^{\mathrm{cyc}} x \le c_3$, so $\mathrm{LP}_{\mathrm{sym}}(T) \le \mathrm{LP}_{\mathrm{cob}}(T)$. For $T_{2m+1}^{\mathrm{rot}}$ with $w = \mathbf{1}_{\text{step } m}$: step $1$ lies in $(1, m, m)$ (containing two step-$m$ arcs, hence coverage $2$); each step $k \in \{2, \dots, m-1\}$ lies in the two distinct cycles $(k, m+1-k, m)$ and $(m+1-k, k, m)$ (or if $2k = m+1$, appears twice in translates of $(k, k, m)$), giving exact coverage $2$; step $m$ lies in $m$ cycles of weight $\ge 1$, giving coverage $\ge m + 1 \ge 2$. Paley and $T_5[T_5]$ follow by direct substitution. $\square$

**Conjecture 3.1 (`[OPEN]` — Cyclic Coboundary Fractional DTM Conjecture `Cob-FHT`).**
*For every finite tournament $T$ on $n \ge 2$ vertices, $\mathrm{LP}_{\mathrm{cob}}(T) \le \mathrm{LP}_{\mathrm{cob}}^{\mathrm{unbal}}(T) \le \binom{n}{2}$ (and more generally, for every probability vector $w \in \Delta_V$, the weighted arc-averaged relaxation satisfies $\mathrm{LP}_{\mathrm{cob}}(T, w) \le \frac{1}{2}(1 - \|w\|_2^2)$).*
- **Audit Summary (Zero Violations Across 1,400+ Tests, Module 2):** Exhaustive **all 531** non-isomorphic tournaments on $n = 2..7$ (max `1.000000`, unique tight $T_7^{\mathrm{rot}}$ at $n = 7$!), **all 15** regular $n = 9$ tournaments (`max = 1.000000`, `Reg9#1: 29.091`), **all 192** regular circulants $n \in \{13, 15\}$ (`max = 1.000000`), SA hill-climbing specifically targeting $\mathrm{LP}_{\mathrm{cob}}/\binom{n}{2}$ on $n = 7..12$ (`1.0000, 0.8571, 1.0000, 0.8889, 1.0000, 0.9015`), prime flips `T5[T5]+{1,2,5,10}` (`0.9620..0.8532`), skewed blowups, and **200** exponentially skewed weighted trials (`max = 0.947727`). Note that $\mathrm{LP}_{\mathrm{cob}}$ is strictly looser than $\mathrm{LP}_{\mathrm{sym}}$ on non-extremal graphs (e.g. `29.09 > 28.50` on `Reg9#1`, `59.50 > 57.40` at SA $n=12$), yet never breaches $\binom{n}{2}$.

### 3.2 `[PROVED]` Exact 3-Cycle Degree-Sum Law, Cyclic-Laplacian Eigen-Identity, & Quantile-Stability Law

**Theorem 3.2 (Exact 3-Cycle Degree-Sum, Eigen-, & Quantile-Stability Laws).**
*Let $T = (V, E_T)$ be any finite tournament on $n \ge 3$ vertices. For each directed 3-cycle $C = (x \to y \to z \to x) \in \mathcal{C}_3(T)$, let $a(C) := |I_T(x) \cap I_T(y) \cap I_T(z)|$ and $b(C) := |O_T(x) \cap O_T(y) \cap O_T(z)|$ count vertices beating (resp. losing to) all three vertices of $C$.*
1. **Cycle-by-cycle conservation law:** *For every $C = (e_1, e_2, e_3) \in \mathcal{C}_3(T)$,*
   $$c_3(e_1) + c_3(e_2) + c_3(e_3) + a(C) + b(C) \;=\; n. \tag{3.3}$$
2. **Exact cyclic-Laplacian eigen-identity:** *$\Delta_1^{\mathrm{cyc}} c_3 \;=\; n\, c_3 \;-\; \partial_2^{\mathrm{cyc}}(a + b)$. In particular, on every tournament with $a(C) = b(C) = 0$ (e.g., all $T_{2m+1}^{\mathrm{rot}}$), $c_3$ is an exact eigenvector of $\Delta_1^{\mathrm{cyc}}$ with eigenvalue $n$, explaining why $w = c_3$ yields the identical dual value to uniform $w = \mathbf{1}$ on $T_{2m+1}^{\mathrm{rot}}$.*
3. **Canonical interior point:** *The normalized 1-cochain $x_e := c_3(e) / n$ lies in $\mathcal{P}(T)$ for every tournament $T$ (and is a feasible circulation of value $\frac{n^2 - 1}{4} = \frac{1}{2}\binom{n}{2} + \frac{n-1}{4}$ on every regular tournament).*
4. **Exact Quantile-Stability Law:** *For every $m$-vertex tournament $H$ with sorted in-degree sequence $h_{(0)} \le h_{(1)} \le \dots \le h_{(m-1)}$,*
   $$\sum_{j=0}^{m-1} \bigl(h_{(j)} - j\bigr)^2 \;\le\; 2\, c_3(H), \tag{3.4}$$
   *with exact equality on all regular tournaments ($H = C_3, T_5^{\mathrm{rot}}, \dots$) and all transitive tournaments $TT_m$.*

*Proof.*
1. Every vertex $w \in V \setminus \{x, y, z\}$ ($n - 3$ vertices) has out-degree $d \in \{0, 1, 2, 3\}$ into $\{x, y, z\}$. If $d = 3$ ($a(C)$ vertices) or $d = 0$ ($b(C)$ vertices), $w$ forms no directed 3-cycle with any arc of $C$. If $d = 2$ (say $w \to x, y$ and $z \to w$), $w$ forms a unique directed 3-cycle $(y \to z \to w \to y)$ with an arc of $C$; symmetrically if $d = 1$ (say $w \to x$ and $y, z \to w$), $w$ forms a unique directed 3-cycle $(x \to y \to w \to x)$. Counting directed 3-cycles other than $C$ sharing an arc with $C$ gives $(n - 3) - a(C) - b(C) = (c_3(e_1) - 1) + (c_3(e_2) - 1) + (c_3(e_3) - 1)$, proving `(3.3)`.
2. Applying $\partial_2^{\mathrm{cyc}}$ to `(3.3)` (written as $d_1^{\mathrm{cyc}} c_3 = n\mathbf{1}_{\mathcal{C}_3} - (a + b)$) yields $\Delta_1^{\mathrm{cyc}} c_3 = n c_3 - \partial_2^{\mathrm{cyc}}(a + b)$.
3. Immediate from `(3.3)` since $a(C), b(C) \ge 0$ and $0 \le c_3(e) \le n - 2 < n$.
4. Put $A_k := \sum_{j=0}^{k-1} (h_{(j)} - j)$ ($A_0 = A_m = 0$). By Landau's theorem on the first $k$ vertices, $A_k \ge 0$ for all $k$. Summation by parts with nondecreasing $h_{(j)}$ gives
   $$\sum_{j=0}^{m-1} h_{(j)}(h_{(j)} - j) \;=\; -\sum_{k=1}^{m-1} A_k\bigl(h_{(k)} - h_{(k-1)}\bigr) \;\le\; 0 \;\implies\; \sum_{j=0}^{m-1} j\, h_{(j)} \;\ge\; \sum_{j=0}^{m-1} h_{(j)}^2.$$
   Expanding $\sum (h_{(j)} - j)^2 = \sum h_{(j)}^2 - 2\sum j h_{(j)} + \sum j^2 \le \sum j^2 - \sum h_{(j)}^2$ and applying Moon's identity $\sum_{j=0}^{m-1} j^2 - \sum_{j=0}^{m-1} h_{(j)}^2 = 2 c_3(H)$ establishes `(3.4)`. $\square$

### 3.3 `[OBSTRUCTED]` Scalar $w_e = f(h_T(e))$ Coboundary Ceiling on Regular Tournaments

Testing the reduced ansatz $w_e = f(h_T(e))$ ($\theta \equiv 0$, depending solely on the local hypotenuse count $h_T(e)$) reveals a sharp boundary:
- It certifies $\mathrm{MaxSum}_{\mathrm{cob}}(T) \le \binom{n}{2}$ on **all 15** regular $n = 9$ tournaments (`max = 1.000000`), **all 64** regular circulants on $n = 13$ (`1.000000`), **all 128** regular circulants on $n = 15$ (`1.000000`), $T_5[T_5]$, $T_7[T_5]$, $T_5[T_7]$, $T_5[T_9]$ (all `1.000000`), and regular $n = 11$ SA (`1.000000`).
- **Obstruction at regular $n = 13$ (`[OBSTRUCTED]`):** Asymmetric regular $n = 13$ tournaments found by 3-cycle-reversal hill-climbing reach **`opt_f(h) = 1.004459 > 1.000000`** (verified in Module 5), while the full edge-resolved coboundary LP $\mathrm{LP}_{\mathrm{cob}}(T)$ stays strictly $\le 1.000000$ on the exact same tournament. Thus an all-$n$ proof of `Cob-FHT` cannot constrain $w_e$ to be a pure function of $h_T(e)$ alone.

---

## 4. Universal 1-Factor Coboundary Theorem for All Strongly Connected Tournaments

Inspired by the step-$m$ 1-factor dual $w = \mathbf{1}_{\text{step } m}$ on $T_{2m+1}^{\mathrm{rot}}$, we prove a 5-line universal upper bound valid for **every** strongly connected tournament $T$ (regular or arbitrarily irregular!).

### 4.1 `[PROVED]` Main 1-Factor / Doubly-Stochastic Coboundary Theorem

**Theorem 4.1 (Universal 1-Factor & Doubly-Stochastic Coboundary Bound).**
*Let $T = (V, E_T)$ be any finite tournament on $n \ge 3$ vertices admitting a directed 1-factor $\sigma : V \xrightarrow{\sim} V$ with $(u, \sigma(u)) \in E_T$ for all $u \in V$ (in particular, **every** strongly connected tournament by Camion's Hamiltonian cycle theorem), or more generally any doubly stochastic matrix $W \in [0, 1]^{V \times V}$ supported on $E_T$ ($W\mathbf{1} = W^\top\mathbf{1} = \mathbf{1}$). Then:*
$$\mathrm{LP}_{\mathrm{sym}}(T) \;\le\; \mathrm{LP}_{\mathrm{cob}}(T) \;\le\; \mathrm{MaxSum}_{\mathrm{cob}}(T) \;\le\; 2\binom{n}{2} \;-\; \sum_{(u, v) \in E_T} W_{uv}\, c_3(u, v). \tag{4.1}$$
*Equivalently, on a regular tournament $T$ of order $n = 2m + 1$ with 1-factor defect $\mathcal{E}^*(T) := \min_{\sigma \subseteq E_T}\sum_{u \in V} (m - 1 - h_T(u, \sigma(u))) \ge 0$,*
$$\mathrm{MaxSum}_{\mathrm{cob}}(T) \;\le\; \binom{n}{2} \;+\; \mathcal{E}^*(T). \tag{4.2}$$

*Proof.* By Birkhoff–von Neumann, it suffices to prove `(4.1)` for a permutation 1-factor $W = P_\sigma \le T$. Plug $w_\sigma(u, v) := \mathbf{1}_{v = \sigma(u)}$ and $\theta \equiv 0$ into `(3.2)`:
- **Cycle cost:** $\langle c_3, w_\sigma \rangle = \sum_{u \in V} c_3(u, \sigma(u))$.
- **Arc coverage:** For every arc $(x \to y) \in E_T$,
  $$(\Delta_1^{\mathrm{cyc}} w_\sigma)_{xy} \;=\; c_3(x, y)\,\mathbf{1}_{y = \sigma(x)} \;+\; \mathbf{1}_{\sigma(y) \in I_T(x)} \;+\; \mathbf{1}_{\sigma^{-1}(x) \in O_T(y)} \;\ge\; \mathbf{1}_{\sigma(y) \in I_T(x)} \;+\; \mathbf{1}_{\sigma^{-1}(x) \in O_T(y)}.$$
  Since each indicator lies in $\{0, 1\}$, we have $\bigl(2 - (\Delta_1^{\mathrm{cyc}} w_\sigma)_{xy}\bigr)_+ \le \mathbf{1}_{x \to \sigma(y)} + \mathbf{1}_{\sigma^{-1}(x) \to y}$ (noting $x \ne \sigma(y)$ because $(x, y) \in E_T$ and $\sigma(y) = x$ would create a 2-cycle with $y \to \sigma(y)$, and similarly $\sigma^{-1}(x) \ne y$).
- **Exact summation of misses:**
  - For fixed $y \in V$, $x \in I_T(y)$ satisfies $x \to \sigma(y)$ iff $x \in I_T(y) \cap I_T(\sigma(y))$. Partitioning $I_T(y) = (I_T(y) \cap I_T(\sigma(y))) \sqcup (I_T(y) \cap O_T(\sigma(y)))$ (since $y \to \sigma(y)$, $\sigma(y) \notin I_T(y)$) and noting $|I_T(y) \cap O_T(\sigma(y))| = c_3(y, \sigma(y))$ gives $\sum_{x \in I_T(y)} \mathbf{1}_{x \to \sigma(y)} = d_T^-(y) - c_3(y, \sigma(y))$.
  - Symmetrically, setting $z := \sigma^{-1}(x)$ (so $z \to x = \sigma(z)$), $y \in O_T(x)$ satisfies $z \to y$ iff $y \in O_T(z) \cap O_T(x)$. Partitioning $O_T(x) = (O_T(z) \cap O_T(x)) \sqcup (I_T(z) \cap O_T(x))$ (since $z \to x$, $z \notin O_T(x)$) gives $\sum_{y \in O_T(x)} \mathbf{1}_{z \to y} = d_T^+(\sigma(z)) - c_3(z, \sigma(z))$.
- **Summing all three pieces:**
  $$\mathrm{MaxSum}_{\mathrm{cob}}(T) \;\le\; \sum_u c_3(u, \sigma(u)) + \sum_y \bigl(d_T^-(y) - c_3(y, \sigma(y))\bigr) + \sum_z \bigl(d_T^+(\sigma(z)) - c_3(z, \sigma(z))\bigr) \;=\; 2\binom{n}{2} - \sum_u c_3(u, \sigma(u)),$$
  using $\sum_y d_T^-(y) = \sum_z d_T^+(\sigma(z)) = \binom{n}{2}$. On regular $T$ ($n = 2m + 1$), $c_3(u, v) = h_T(u, v) + 1$, so $\sum_u c_3(u, \sigma(u)) = \binom{n}{2} - \mathcal{E}(\sigma)$, yielding `(4.2)`. $\square$

### 4.2 `[PROVED]` / `[OBSTRUCTED]` Regular Tradeoff Audit (`Unif` vs. `1-Factor`) & 2-Point Landau Wall

Pairing `V43` Theorem 4 (`Unif`, which is sharp ONLY on $T_{2m+1}^{\mathrm{rot}}$ where $\mathcal{E}^* = 0$) with Theorem 4.1 (`1-Factor`, which hits exact **`1.0000`** on $T_{2m+1}^{\mathrm{rot}}$ and `1 + 1/k` on $T_{2k+1}[T_r]$!) gives a striking empirical separation below $\frac{2}{\sqrt{3}} \approx 1.154701$ across every tested regular family (Module 3):

| Regular Tournament $T$ | $n$ | `Unif` (`V43` Thm 4) | `1-Factor` `(4.2)` | $\min(\text{Unif}, \text{1Fac})$ | 2-Param Mix ($\alpha\mathbf{1}+\beta w_\sigma$) |
|---|---:|---:|---:|---:|---:|
| $T_9^{\mathrm{rot}}, T_{15}^{\mathrm{rot}}, T_{25}^{\mathrm{rot}}$ | 9–25 | 1.0556–1.1190 | **1.0000** | **1.0000** | **1.0000** |
| Paley $QR_{11}, QR_{19}$ | 11, 19 | **0.6667** | 1.4000–1.4444 | **0.6667** | **0.6667** |
| $T_5[T_5]$ | 25 | **1.1000** | 1.1667 | **1.1000** | 1.1000 |
| $T_7[T_5]$ | 35 | **1.0941** | 1.1176 | **1.0941** | 1.0941 |
| $T_9[T_3]$ | 27 | 1.1168 | **1.0769** | **1.0769** | **1.0769** |
| $T_5[T_9]$ | 45 | **1.1145** | 1.1818 | **1.1145** | 1.1145 |
| $T_5[QR_7]$ / $T_7[QR_7]$ | 35, 49 | **1.1092** / **1.1012** | 1.1765 / 1.1250 | **1.1092** / **1.1012** | 1.1092 / 1.1012 |
| Adversarial SA Regular $n=15$ / $n=21$ | 15, 21 | 1.0571 / 1.0683 | 1.0571 / 1.0762 | **1.0571** / **1.0683** | **1.0357** / **1.0485** |

**Obstruction Diagnosis (`[OBSTRUCTED]` — Single-Vertex $h_T$-Distribution Wall at `1.1547`):** Can one prove $\min(\text{Unif}, \text{1Fac}) < \frac{2}{\sqrt{3}}$ using *solely* the single-vertex Landau majorization of $X_u := h_T(u, \cdot)/m$? **No:** the 2-point distribution placing mass $p = \frac{1}{\sqrt{3}}$ at $X = \frac{1}{2\sqrt{3}}$ and mass $1 - p$ at $X = \frac{1 + 1/\sqrt{3}}{2} \approx 0.78868$ is strictly majorized by $U[0, 1]$, achieves $\min_\tau[\frac{1}{3\tau} + 2\mathbb{E}(1 - X/\tau)_+] = \frac{2}{\sqrt{3}} \approx 1.15470$ identically on $\tau \in [\frac{1}{2\sqrt{3}}, 0.78868]$, and has $\max X = 0.78868 \implies 1 + (1 - \max X) = 1.21132 > 1.15470$. Any proof pushing $\min(\text{Unif}, \text{1Fac})$ unconditionally below $\frac{2}{\sqrt{3}}$ must therefore use **multi-vertex coupling** across $O_T(u) = S_u \to U_u$ (ruling out a uniform $p = \frac{1}{\sqrt{3}}$ Paley-bottom / Paley-top split — as occurs in $T_5[QR_p]$ where $O_{\mathrm{in}}(u) \to B_1$ forces two steps instead of one, capping `Unif` at $\frac{17}{15} = 1.1333$).

---

## 5. Exact Multiscale Cochain & Rank-1 Tensor Coboundary Composition Theorems

Let $T = T_0[T_1, \dots, T_m]$ be a modular substitution tournament with outer tournament $T_0$ on $\{1, \dots, m\}$ and disjoint inner tournaments $T_a$ on $V_a$ ($|V_a| = n_a$, $N = \sum_{a=1}^m n_a$). Every directed 3-cycle of $T$ is either internal ($\mathcal{C}_3(T_a)$) or cross-block over a directed 3-cycle $(a, b, c) \in \mathcal{C}_3(T_0)$.

### 5.1 `[PROVED]` Zero-Potential Weighted Multiscale Cochain & Coboundary Composition

**Theorem 5.1 (Zero-Potential Multiscale Composition for $\mathrm{LP}_{\mathrm{sym}}$ & $\mathrm{LP}_{\mathrm{cob}}$).**
*For every modular substitution $T = T_0[T_1, \dots, T_m]$ with arbitrary block sizes $n_1, \dots, n_m$:*
$$\mathrm{LP}_{\mathrm{sym}}\bigl(T_0[T_1, \dots, T_m]\bigr) \;\le\; \sum_{a=1}^m \mathrm{MaxSum}(T_a) \;+\; \mathrm{LP}_{\mathrm{sym}}(T_0;\, n_1, \dots, n_m),$$
$$\mathrm{LP}_{\mathrm{cob}}\bigl(T_0[T_1, \dots, T_m]\bigr) \;\le\; \sum_{a=1}^m \mathrm{MaxSum}_{\mathrm{cob}}(T_a) \;+\; \mathrm{LP}_{\mathrm{cob}}(T_0;\, n_1, \dots, n_m),$$
*where $\mathrm{LP}_{\mathrm{sym}}(T_0; n_1, \dots, n_m)$ (resp. $\mathrm{LP}_{\mathrm{cob}}(T_0; n_1, \dots, n_m)$) is the edge-weighted outer dual with arc capacities $n_a n_b$.*

*Proof.* Let $y^{(a)} \ge 0$ ($\theta^{(a)} \equiv 0$) certify $\mathrm{MaxSum}(T_a)$ for each $a$, and let $(\theta^{(0)} \in \mathbb{R}^m, y^{(0)} \ge 0)$ certify $\mathrm{LP}_{\mathrm{sym}}(T_0; n_1, \dots, n_m)$ (where $y^{(0)}$ satisfies $\sum_{C_0 \in \mathcal{C}_3(T_0)} y_{C_0}^{(0)} + \sum_{a \to b}(n_a n_b(2 + \theta_a^{(0)} - \theta_b^{(0)}) - (\partial_2^{\mathrm{cyc}} y^{(0)})_{ab})_+ = \mathrm{LP}_{\mathrm{sym}}(T_0; n_1, \dots, n_m)$). Set the **block-constant potential** $\theta_u := \theta_a^{(0)}$ for $u \in V_a$, and define $y_C := y_C^{(a)}$ on $C \in \mathcal{C}_3(T_a)$ and $y_{(u,v,z)} := \frac{y_{(a,b,c)}^{(0)}}{n_a n_b n_c}$ on cross-block cycles $(u, v, z) \in V_a \times V_b \times V_c$.
- On every internal arc $(u, v) \in E(T_a)$, $\theta_u - \theta_v = \theta_a^{(0)} - \theta_a^{(0)} = 0$, so block $a$ contributes exactly $\mathrm{MaxSum}(T_a)$.
- On every cross-block arc $(u, v) \in V_a \times V_b$, $(\partial_2^{\mathrm{cyc}} y)_{uv} = \sum_{c : (a,b,c)\in \mathcal{C}_3(T_0)} n_c \frac{y_{(a,b,c)}^{(0)}}{n_a n_b n_c} = \frac{(\partial_2^{\mathrm{cyc}} y^{(0)})_{ab}}{n_a n_b}$. Summing over all $n_a n_b$ arcs in $V_a \times V_b$ reproduces $\mathrm{LP}_{\mathrm{sym}}(T_0; n_1, \dots, n_m)$ identically.
- For $\mathrm{LP}_{\mathrm{cob}}$, replace $y^{(a)} = d_1^{\mathrm{cyc}} \omega^{(a)}$ and $y_{\mathrm{ext}} = d_1^{\mathrm{cyc}} \omega_{\mathrm{ext}}$ with $\omega_{\mathrm{ext}}((a, u) \to (b, v)) := \tilde{\omega}_{ab}^{(0)}$ (constant on $V_a \times V_b$): then $\langle c_3(T), \omega_{\mathrm{ext}}\rangle = \sum_{a \to b} n_a n_b c_3^{(n)}(a, b)\tilde{\omega}_{ab}^{(0)}$ and $(\Delta_1^{\mathrm{cyc}} \omega_{\mathrm{ext}})_{uv} = \sum_{c : (a,b,c)} n_c(\tilde{\omega}_{ab}^{(0)} + \tilde{\omega}_{bc}^{(0)} + \tilde{\omega}_{ca}^{(0)}) = (\Delta_1^{\mathrm{cyc}, n}\tilde{\omega}^{(0)})_{ab}$ identically. $\square$

**Corollary 5.2 (`[PROVED]` — Arbitrary-Depth Zero-Slack Iterated Substitution Closure).**
*Every arbitrary-depth iterated substitution $T_1[T_2[\dots[T_k]]]$ whose inner blocks $T_2, \dots, T_k$ belong to any mix of rotational tournaments $T_{2m+1}^{\mathrm{rot}}$ ($m \ge 1$), Paley/skew-Hadamard tournaments $QR_p$, all 15 regular $n = 9$ tournaments, and any tournament obeying $\mathrm{MaxSum}_{\mathrm{cob}}(T_i) \le \binom{n_i}{2}$ — and whose top-level outer tournament $T_1$ is ANY (even non-regular!) tournament obeying $\mathrm{LP}_{\mathrm{sym}}(T_1) \le \binom{n_1}{2}$ (e.g. any $n_1 \le 7$ or $\tau_3^*(T_1) \le \frac{n_1^2 - 1}{32}$) — satisfies $\mathrm{LP}_{\mathrm{sym}}(T) \le \binom{N}{2}$, with exact zero slack whenever all blocks are rotational (e.g. $(T_5^{\mathrm{rot}})^{\otimes 3}$ at `7750 = C(125,2)`).*

### 5.2 `[PROVED]` Rank-1 Tensor Coboundary Composition (Non-Zero Inner Potentials $\theta^{(a)}$!)

When inner blocks $T_a$ are **non-regular** or **transitive** ($TT_r$), their optimal duals require **non-zero** inner potentials $\theta^{(a)} \in [-1, 1]^{V_a}$, which shift cross-block edge weights from $2$ to $2 + \theta_u^{(a)} - \theta_v^{(b)} \in [0, 4]$. Our Rank-1 Tensor Coboundary formula absorbs this coupling with **zero cross-block slack**:

**Theorem 5.3 (Rank-1 Tensor Coboundary Composition Theorem).**
*Say an $m$-vertex tournament $T_0$ is **left-right balanced** if it admits a nonnegative 1-cochain $\omega^{(0)} \in \mathbb{R}_{\ge 0}^{E(T_0)}$ with $\langle c_3^{(0)}, \omega^{(0)} \rangle \le \binom{m}{2}$ such that for every arc $(a \to b) \in E(T_0)$,*
$$L_{ab} \;:=\; \sum_{c \in W_{-+}^{(0)}(a, b)} \omega_{ca}^{(0)} \;\ge\; 1 \qquad\text{and}\qquad R_{ab} \;:=\; \sum_{c \in W_{-+}^{(0)}(a, b)} \omega_{bc}^{(0)} \;\ge\; 1.$$
1. **Closure of left-right balanced outer hosts:** *Every rotational tournament $T_{2k+1}^{\mathrm{rot}}$ ($k \ge 1$, via $\omega^{(0)} = \mathbf{1}_{\text{step } k}$), every Paley / skew-Hadamard tournament $QR_p$ ($p = 4t - 1$, via $\omega^{(0)} \equiv \frac{4}{p+1}$), and every equal-size iterated substitution of left-right balanced tournaments is left-right balanced.*
2. **Exact composition with arbitrary mean-zero-potential inner blocks:** *Let $T_0$ be left-right balanced on $m$ vertices, and let $T_1, \dots, T_m$ be **arbitrary** $r$-vertex tournaments (possibly non-regular, transitive, or pairwise non-isomorphic!) each admitting a dual $(\theta^{(a)} \in [-1, 1]^{V_a},\ y^{(a)} \ge 0)$ with **mean-zero** potential $\sum_{u \in V_a} \theta_u^{(a)} = 0$ and dual value $D_a$. Define the **rank-1 tensor cross-block 1-cochain** on $T = T_0[T_1, \dots, T_m]$ ($N = mr$):*
   $$\omega_{\mathrm{ext}}\bigl((a, u) \to (b, v)\bigr) \;:=\; \frac{\omega_{ab}^{(0)}}{r}\,\bigl(1 - \theta_u^{(a)}\bigr)\bigl(1 + \theta_v^{(b)}\bigr) \;\ge\; 0, \qquad \theta_{(a, u)} := \theta_u^{(a)}.$$
   *Then $y := \bigoplus_{a=1}^m y^{(a)} \oplus d_1^{\mathrm{cyc}} \omega_{\mathrm{ext}}$ achieves **zero cross-block edge slack** and certifies*
   $$\mathrm{LP}\bigl(T_0[T_1, \dots, T_m]\bigr) \;\le\; r^2\,\langle c_3^{(0)}, \omega^{(0)} \rangle \;+\; \sum_{a=1}^m D_a \;\le\; r^2\binom{m}{2} + \sum_{a=1}^m D_a.$$
   *(In particular, if $D_a \le \binom{r}{2}$ for all $a$, then $\mathrm{LP}(T) \le \binom{mr}{2}$, and if each $y^{(a)} = d_1^{\mathrm{cyc}}\omega^{(a)}$, the same bound holds for $\mathrm{LP}_{\mathrm{cob}}^{\mathrm{unbal}}(T)$.)*
3. **Exact closed-form formula on $T_{2m+1}^{\mathrm{rot}}[TT_r]$:** *For every $m \ge 1$ and $r \ge 1$,*
   $$\mathrm{LP}_{\mathrm{sym}}\bigl(T_{2m+1}^{\mathrm{rot}}[TT_r]\bigr) \;\le\; \mathrm{LP}\bigl(T_{2m+1}^{\mathrm{rot}}[TT_r]\bigr) \;\le\; \mathrm{LP}_{\mathrm{cob}}^{\mathrm{unbal}}\bigl(T_{2m+1}^{\mathrm{rot}}[TT_r]\bigr) \;\le\; \binom{(2m+1)r}{2} - (2m+1)\left\lfloor\frac{r}{2}\right\rfloor,$$
   *with **exact equality** throughout for every $m \ge 2$ and every $r \ge 1$!*

*Proof.*
1. On $T_{2k+1}^{\mathrm{rot}}$ with $\omega^{(0)} = \mathbf{1}_{\text{step } k}$, every arc $(a \to a + d)$ ($1 \le d \le k$) has $a + d + k \in W_{-+}^{(0)}(a, a+d)$ (so $R_{ab} = 1$) and $a - k \in W_{-+}^{(0)}(a, a+d)$ (so $L_{ab} = 1$), and $\langle c_3^{(0)}, \omega^{(0)} \rangle = (2k+1)k = \binom{2k+1}{2}$. On $QR_p$ with $\omega^{(0)} \equiv \frac{4}{p+1}$, every arc has $c_3^{(0)} = \frac{p+1}{4}$, so $L_{ab} = R_{ab} = 1$ and $\langle c_3^{(0)}, \omega^{(0)} \rangle = \binom{p}{2}$. Equal-size substitution preserves $L, R \ge 1$ by scaling $\omega_{\mathrm{ext}} = \omega^{(0)} / r$.
2. Because $\theta_u^{(a)} \in [-1, 1]$, $\omega_{\mathrm{ext}} \ge 0$. Every cross-block arc $(a, u) \to (b, v)$ has $c_3(T) = r\, c_3^{(0)}(a, b)$. Using $\sum_{u \in V_a}(1 - \theta_u^{(a)}) = \sum_{v \in V_b}(1 + \theta_v^{(b)}) = r$, the total cross-block cycle cost is
   $$\langle c_3(T), \omega_{\mathrm{ext}} \rangle \;=\; \sum_{(a,b) \in E(T_0)} r\, c_3^{(0)}(a, b) \cdot \frac{\omega_{ab}^{(0)}}{r}\cdot r^2 \;=\; r^2\,\langle c_3^{(0)}, \omega^{(0)} \rangle.$$
   On every cross-block arc $(a, s) \to (b, t)$, dropping the nonnegative diagonal term $c_3 \omega_{\mathrm{ext}}$ leaves
   $$\begin{aligned}
   (\Delta_1^{\mathrm{cyc}} \omega_{\mathrm{ext}})_{(a,s),(b,t)}
   &\ge \sum_{c \in W_{-+}^{(0)}(a,b)} \sum_{z \in V_c} \left[ \frac{\omega_{bc}^{(0)}}{r}(1 - \theta_t^{(b)})(1 + \theta_z^{(c)}) + \frac{\omega_{ca}^{(0)}}{r}(1 - \theta_z^{(c)})(1 + \theta_s^{(a)}) \right] \\
   &= R_{ab}(1 - \theta_t^{(b)}) + L_{ab}(1 + \theta_s^{(a)}) \;\ge\; (1 - \theta_t^{(b)}) + (1 + \theta_s^{(a)}) \;=\; 2 + \theta_s^{(a)} - \theta_t^{(b)},
   \end{aligned}$$
   giving exact zero cross-block edge slack. Internal blocks are untouched and contribute $\sum_a D_a$.
3. On $TT_r$ ($k = \lfloor r/2 \rfloor$), take the mean-zero potential $\theta = (-1)^k, (0\text{ if }r\text{ odd}), (+1)^k$ with $y^{(a)} = 0$: direct edge counting gives $D(TT_r) = 2\binom{k}{2}\cdot 2 + 2k\mathbf{1}_{r\text{ odd}} = \binom{r}{2} - k$, proving the upper bound. For $m \ge 2$ ($2m+1 \ge 5$), matching primal circulation value $\binom{(2m+1)r}{2} - (2m+1)k$ is achieved identically by setting $X = 1$ inside each $TT_r$, $X = 1$ on cross-block steps $1, \dots, d - 1$ (where $d = \lfloor m/2 \rfloor \ge 1$), $X = \frac{1}{2}$ on step $d+1$ if $m$ is odd, and adjusting step $d$ by the exact $C_5[TT_r]$ balancing join of Proposition 2.2 (verified against exact LP for all $N \le 25$ in Module 4; note that for $m = 1$, $T_3$ itself has $\mathrm{LP}_{\mathrm{sym}}(T_3) = 2 < 3 = \binom{3}{2}$, so equality starts at $m \ge 2$). $\square$

### 5.3 `[OBSTRUCTED]` Failure of Pointwise $\Phi$-Domination for Arbitrary Unbalanced-Mean Inner Blocks

Can Theorem 5.3 be bypassed to prove general $\Psi$-composition $\Psi(T_0[T_1, \dots, T_m]) \le \frac{1}{2}$ (for arbitrary $T_0$ and arbitrary non-mean-zero inner $\theta^{(a)}$) by showing that every inner block $T_a$ obeying $\Psi(T_a) \le \frac{1}{2}$ is dominated pointwise in its Legendre dual $\Phi_{T_a, w}(\theta) := \max_{X \in \mathcal{P}(T_a)}[\frac{1}{2}\sum w_i^2(1+\theta_i^2) + \sum_{E(T_a)} w_u w_v (2+\theta_u-\theta_v) X_{uv}]$ by a transitive tournament $TT_r$ ordered by increasing $\theta$?
- **Exact Refutation (`[OBSTRUCTED]`):** No! On $T_5^{\mathrm{rot}}$ with uniform weights $w = \frac{1}{5}\mathbf{1}$ and rational $\theta = (-\frac{9}{10}, \frac{7}{10}, -\frac{19}{20}, \frac{4}{5}, -\frac{1}{10})$, the valid binary DTM $X_{\mathrm{obs}} = \{(1, 2), (3, 0), (3, 4), (4, 0)\} \in \mathcal{P}(T_5^{\mathrm{rot}})$ satisfies $\Phi_{T_5^{\mathrm{rot}}, w}(\theta) - \Phi_{TT_5(\mathrm{inc}), w}(\theta) \ge +\frac{13}{100} = +0.130000 > 0$ (exact `Fraction`, Module 4; optimal fractional gap `+0.152726`). Thus general composition with non-mean-zero inner blocks requires coupling inner and outer duals beyond pointwise blockwise $\Phi$-domination.

---

## 6. Exact Scale-Invariant Quicksort 2-Cochain Theorem & Sharp $T_5[TT_r]$ Wall

In `V54` §5.2, Randomized Tournament Quicksort stalled at `362.50 > 300` on $T_5[T_5]$ because its output was fed into `V43` Theorem 6(1)'s single-slope circulation-span inequality (throwing away the scale structure of $q_C^{\mathrm{QS}}$). We prove that feeding the **exact Quicksort 2-cochain** $q_C^{\mathrm{QS}}$ directly into the cochain dual `(3.1)` automatically recovers **every scale** of arbitrary-depth equal-size substitutions with **zero knowledge of the modules**!

### 6.1 `[PROVED]` Exact Quicksort Scale-Invariance & Universal $y_C = \frac{7}{3}\, q_C^{\mathrm{QS}}$ Closure

Recall from `V43` Theorem 6(2) that for any tournament $T$, letting $q_C^{\mathrm{QS}} \in [0, 1]$ be the probability that directed 3-cycle $C \in \mathcal{C}_3(T)$ remains intact until one of its three vertices is chosen as pivot in uniform Randomized Tournament Quicksort, the arc backward probability obeys the exact coboundary identity $p_e^{\mathrm{QS}} = \frac{1}{3}(\partial_2^{\mathrm{cyc}} q^{\mathrm{QS}})_e$.

**Theorem 6.1 (Exact Quicksort Scale-Invariance & Universal Module-Blind Closure).**
1. **Exact scale-invariance:** *Let $T = T_{\mathrm{out}}[T_1, \dots, T_m]$ be **any** equal-size modular substitution ($|V_1| = \dots = |V_m| = r$). Then:*
   - *For every internal 3-cycle $C \in \mathcal{C}_3(T_a)$ and internal arc $e \in E(T_a)$:*
     $$q_C^{\mathrm{QS}}(T) \;=\; q_C^{\mathrm{QS}}(T_a), \qquad p_e^{\mathrm{QS}}(T) \;=\; p_e^{\mathrm{QS}}(T_a).$$
   - *For every cross-block 3-cycle $C = (u, v, z) \in V_a \times V_b \times V_c$ over $C_0 = (a, b, c) \in \mathcal{C}_3(T_{\mathrm{out}})$ and every cross-block arc $(u, v) \in V_a \times V_b$:*
     $$q_C^{\mathrm{QS}}(T) \;=\; \frac{1}{r}\, q_{C_0}^{\mathrm{QS}}(T_{\mathrm{out}}), \qquad p_{uv}^{\mathrm{QS}}(T) \;=\; p_{ab}^{\mathrm{QS}}(T_{\mathrm{out}}).$$
2. **Universal module-blind closure of all $\{T_3^{\mathrm{rot}}, T_5^{\mathrm{rot}}, T_7^{\mathrm{rot}}\}$ towers:** *For **every** arbitrary-depth equal-size iterated substitution $T$ built from blocks in $\{K_1, T_3^{\mathrm{rot}}, T_5^{\mathrm{rot}}, T_7^{\mathrm{rot}}\}$, the single parameter-free, module-blind 2-cochain $y_C := \frac{7}{3}\, q_C^{\mathrm{QS}}(T)$ (with $\theta \equiv 0$) certifies*
   $$\mathrm{LP}_{\mathrm{sym}}(T) \;\le\; \mathrm{MaxSum}(T) \;\le\; \frac{7}{3}\sum_{C \in \mathcal{C}_3(T)} q_C^{\mathrm{QS}}(T) \;+\; \sum_{e \in E_T} \bigl(2 - 7\, p_e^{\mathrm{QS}}(T)\bigr)_+ \;\le\; \binom{|V(T)|}{2},$$
   *with **exact zero slack** on every tower built from $\{T_5^{\mathrm{rot}}, T_7^{\mathrm{rot}}\}$ (including `300 = C(25,2)` on $T_5[T_5]$, `595 = C(35,2)` on $T_7[T_5]$ and $T_5[T_7]$, and `C(5^k, 2)` on $(T_5)^{\otimes k}$ for all $k \ge 1$)!*

*Proof.*
1. **Internal 3-cycles:** Every pivot $p \notin V_a$ beats all of $V_a$ or loses to all of $V_a$, so $V_a$ stays completely intact until the first pivot inside $V_a$ is chosen; conditioned on a pivot landing in $V_a$, it is uniform on $V_a$, so the sub-recursion on $V_a$ has the identical law to Quicksort on $T_a$, giving $q_C^{\mathrm{QS}}(T) = q_C^{\mathrm{QS}}(T_a)$.
   **Cross-block 3-cycles:** Because every block $V_d$ has equal size $r$, each pivot outside $V_a \cup V_b \cup V_c$ chooses a uniformly random block $d$ among currently surviving blocks, and every vertex in $V_d$ acts identically on $V_a \cup V_b \cup V_c$ (either keeping all three blocks together or separating them identically to $d$ in $T_{\mathrm{out}}$). Thus $V_a, V_b, V_c$ stay intact together until the first pivot lands in $V_a \cup V_b \cup V_c$ with exact probability $q_{C_0}^{\mathrm{QS}}(T_{\mathrm{out}})$. Conditioned on this event, the pivot is uniform among the $3r$ vertices of $V_a \cup V_b \cup V_c$: the $3$ vertices $\{u, v, z\}$ resolve $C$, while any vertex $u' \in V_a \setminus \{u\}$ beats all of $V_b$ and loses to all of $V_c$ (splitting $v$ and $z$, hence killing $C$). Therefore $q_C^{\mathrm{QS}}(T) = \frac{3}{3r}\, q_{C_0}^{\mathrm{QS}}(T_{\mathrm{out}}) = \frac{1}{r}\, q_{C_0}^{\mathrm{QS}}(T_{\mathrm{out}})$. Summing over all $r$ choices of $z \in V_c$ for each $C_0 = (a, b, c)$ yields $p_{uv}^{\mathrm{QS}}(T) = \frac{1}{3}\sum_{c} r \cdot \frac{1}{r} q_{C_0}^{\mathrm{QS}}(T_{\mathrm{out}}) = p_{ab}^{\mathrm{QS}}(T_{\mathrm{out}})$.
2. By part (1), the functional $F(T) := \frac{7}{3}\sum_{C} q_C^{\mathrm{QS}}(T) + \sum_{e \in E_T} (2 - 7 p_e^{\mathrm{QS}}(T))_+$ is **exactly additive** over substitutions: $F(T_{\mathrm{out}}[T_1, \dots, T_m]) = r^2 F(T_{\mathrm{out}}) + \sum_{a=1}^m F(T_a)$. Now check the base blocks directly (since $q_C^{\mathrm{QS}} \equiv \frac{3}{n}$ on every $T_n^{\mathrm{rot}}$, giving $p_k^{\mathrm{QS}} = \frac{k}{n}$ for step $k$):
   - $T_3^{\mathrm{rot}}$: $\sum q_C = 1$, $p_1 = \frac{1}{3} \implies F(T_3) = \frac{7}{3} + 3(2 - \frac{7}{3})_+ = \frac{7}{3} < 3 = \binom{3}{2}$.
   - $T_5^{\mathrm{rot}}$: $\sum q_C = 3$, $p_1 = \frac{1}{5}, p_2 = \frac{2}{5} \implies F(T_5) = 7 + 5(2 - \frac{7}{5}) + 5(2 - \frac{14}{5})_+ = 7 + 3 = 10 = \binom{5}{2}$.
   - $T_7^{\mathrm{rot}}$: $\sum q_C = 6$, $p_1 = \frac{1}{7}, p_2 = \frac{2}{7}, p_3 = \frac{3}{7} \implies F(T_7) = 14 + 7(2 - 1) + 0 + 0 = 21 = \binom{7}{2}$.
   Induction on depth using $r^2 \binom{m}{2} + m\binom{r}{2} = \binom{mr}{2}$ completes the proof. $\square$

**Empirical Reach on Prime & Non-Modular Tournaments (Module 5):** Even on **non-modular prime** tournaments, the single-parameter Quicksort 2-cochain dual $\mathrm{QS}(\theta^*) := \min_{\alpha \ge 0, \theta}[\alpha\sum q_C^{\mathrm{QS}} + \sum(2+\theta_u-\theta_v - 3\alpha p_{uv}^{\mathrm{QS}})_+]$ beats `1.0000` on **all 14** non-rotational regular $n = 9$ tournaments (`0.6667`–`0.9067`), Paley $QR_{11}, QR_{19}$ (`0.6667` exact), prime perturbations `T5[T5]+{1,2,5,10} flips` (`0.9809, 0.9620, 0.9602, 0.9334`), `W44_D_2_1_T` (`0.7413`), and random irregular $n = 9..13$ (`0.5444..0.7168`).

### 6.2 `[OBSTRUCTED]` Exact 3-Line Obstruction Against Single-Parameter Quicksort Duals on $T_5[TT_r]$

Single-parameter Quicksort 2-cochain duals fail above `1.0000` on exactly two regimes: (i) $T_{2m+1}^{\mathrm{rot}}$ ($m \ge 4$), where $q_C^{\mathrm{QS}} \equiv \frac{3}{2m+1}$ is flat (approaching $\frac{2}{\sqrt{3}}$), and (ii) transitive blowups $T_5[TT_r]$, where $q_C^{\mathrm{QS}}$ is flat across $TT_r$:

**Theorem 6.2 (`[OBSTRUCTED]` — Exact 3-Line Quicksort 2-Cochain Obstruction on $T_5[TT_r]$).**
*For every integer $r \ge 2$, the single-parameter Quicksort 2-cochain dual on $T = T_5^{\mathrm{rot}}[TT_r]$ ($N = 5r$) satisfies*
$$\min_{\alpha \ge 0,\ \theta \in \mathbb{R}^{5r}} \left[\alpha\sum_{C \in \mathcal{C}_3(T)} q_C^{\mathrm{QS}} + \sum_{(u,v) \in E_T} \Bigl(2 + \theta_u - \theta_v - 3\alpha p_{uv}^{\mathrm{QS}}\Bigr)_+\right] \;\ge\; \frac{40 r^3}{3r + 1} \;=\; \binom{5r}{2} + \frac{5r(r - 1)^2}{2(3r + 1)} \;>\; \binom{5r}{2},$$
*approaching at least $\frac{16}{15}\binom{5r}{2}$ (and bounded above for even $r = 2k$ by $\frac{170 k^2 - 30 k}{3} \sim \frac{17}{15}\binom{10k}{2}$ via $\alpha = \frac{20}{9}, \theta = (-\frac{1}{3})^k, (+\frac{1}{3})^k$; exact equality for $k = 1, 2, 3$).*

*Proof.* By Theorem 6.1(1), on $T_5[TT_r]$ every cross-block 3-cycle has $q_C^{\mathrm{QS}} = \frac{3}{5r}$, giving $\sum q_C^{\mathrm{QS}} = 5 r^3 \cdot \frac{3}{5r} = 3 r^2$, while $3 p_e^{\mathrm{QS}} = \frac{3}{5}$ on outer step-1 arcs, $\frac{6}{5}$ on outer step-2 arcs, and $0$ on internal $TT_r$ arcs. By LP duality, the LHS equals $\max\{2\sum_e x_e : x \in [0, 1]^{E_T},\ \partial_1 x = 0,\ \sum_e 3 p_e^{\mathrm{QS}} x_e \le 3 r^2\}$. Set $\alpha := \frac{r - 1}{3r + 1} \in (0, \frac{1}{3})$ and construct the explicit feasible circulation $x \in [0, 1]^{E_T}$:
- Internal $TT_r$ arcs ($i < j$): $x((a, i), (a, j)) := 1$ (net out-excess $r - 1 - 2i$).
- Outer step-1 arcs ($a \to a + 1$): $x((a, i), (a+1, j)) := 1$ if $j \le i$, else $\alpha$ (net in-excess $(1 - \alpha)(r - 1 - 2i)$).
- Outer step-2 arcs ($a \to a + 2$): $x((a, i), (a+2, j)) := \alpha$ if $j \le i$, else $0$ (net in-excess $\alpha(r - 1 - 2i)$).

At every vertex $(a, i)$, $(r - 1 - 2i) - (1 - \alpha)(r - 1 - 2i) - \alpha(r - 1 - 2i) = 0$, so $\partial_1 x = 0$. The Quicksort budget evaluates to $\frac{3}{5}\cdot 5\bigl(\frac{r(r+1)}{2} + \alpha\frac{r(r-1)}{2}\bigr) + \frac{6}{5}\cdot 5\bigl(\alpha\frac{r(r+1)}{2}\bigr) = \frac{3r}{2}\bigl(r + 1 + \alpha(3r + 1)\bigr) = 3 r^2$ identically. Finally, $2\sum x_e = 10\bigl(\frac{r(r-1)}{2} + \frac{r(r+1)}{2} + \alpha r^2\bigr) = 10 r^2(1 + \alpha) = \frac{40 r^3}{3r + 1}$, and $\frac{40 r^3}{3r + 1} - \frac{5r(5r-1)}{2} = \frac{5r(r-1)^2}{2(3r+1)} > 0$ for all $r \ge 2$. $\square$

---

## 7. Complete Wall Audit (`W01`–`W51`, `D01`–`D57`) & Lean 4 Formalization Blueprint

### 7.1 Wall & Dead-End Compatibility Audit

| Ledger ID(s) | Relevant Wall / Disproof | Status Under Wave 12 Slot 4B Results |
|---|---|---|
| `W01`, `W08`, `W09` | Local flag-algebra ceiling, harmonic overload, CSS wall | **Bypassed:** All duals (`LP_cob`, 1-Factor, Tensor Composition, Quicksort 2-Cochain) act globally on the directed flag complex $X(T)$ with zero local-window truncation. |
| `W26`, `W40`, `W44` | Local rectangles, static degree-only splits, row-priority Hall, `D_{L,r}` detuning | **Verified immune:** `W44_D_2_1_T` passes $\mathrm{LP}_{\mathrm{cob}}$ (`0.6377`), 1-Factor Theorem, and Quicksort 2-Cochain (`0.7413`). |
| `W49` | `B1-O1`–`O3` ($W_B$ spectral gap, $B$-only $C_{000}$, multiscale migration $2C_{000} \leftrightarrow 2M$, single-vertex 4-block plateau) | **Respected & directly addressed:** Both `LP_cob` and `y_C = (7/3) q_C^QS` seamlessly unify $T_{4d+1}^{\mathrm{rot}}$ ($M = 0$) and $T_5[T_5]$ ($C_{000} = 0$) at exact zero slack without touching $\Lambda_1^+(W_B)$ or $B$-only bounds. |
| `D09`–`D16`, `D51`–`D57` | Undirected gap Hodge, quantum/fractional traps, higher-order resolvents, irregular `PB(k)` | **Orthogonal & immune:** Every proved theorem is an exact identity or dual certificate directly over directed tournaments $T$ and $\mathrm{QFree}(4)$ digraphs. |
| **New Walls Diagnosed (`T4B-W1`–`W4`)** | **(1) All-$h$ Blind-Forward Potential Wall (§2.3); (2) Scalar $w_e = f(h_T(e))$ Wall at reg $n=13$ (§3.3); (3) Single-Vertex 2-Point Landau Wall for `min(Unif, 1Fac)` (§4.2) & Pointwise $\Phi$-Domination Wall (§5.3); (4) Single-Param Quicksort $T_5[TT_r]$ Wall (§6.2)** | **Explicitly proved & verified** so downstream waves focus squarely on **edge-resolved cyclic coboundary duals** $\mathrm{LP}_{\mathrm{cob}}(T)$ (Conjecture 3.1) and **multi-vertex coupling** of $(\Delta_1^{\mathrm{cyc}} w, \theta)$! |

### 7.2 Lean 4 Formalization Blueprint (Zero-Float Extensions of `P52`, `P53`, `P58`, `P61`)

Every `[PROVED]` theorem in §§2–6 is finite, rational, and elementary (zero floating-point arithmetic, zero external spectral libraries required), mapping cleanly onto `LeanCH/DATG/` with standard axioms `[propext, Classical.choice, Quot.sound]`:

1. **`CyclicCoboundaryDual.lean` (extending `P53` `TournamentFlagAndHodge.lean`):**
   - `cyclic_coboundary_weak_duality`: 10-line `Finset` proof that for any $w : V \times V \to \mathbb{R}_{\ge 0}$, $\theta : V \to \mathbb{R}$, and $x \in \mathcal{P}(T)$ with $\partial_1 x = 0$, $2\sum x_e \le \langle c_3, w \rangle + \sum_{(u,v)\in E_T} (2 + \theta_u - \theta_v - (\Delta_1^{\mathrm{cyc}} w)_{uv})_+$ (no LP duality theorem needed!).
   - `tournament_three_cycle_degree_sum_identity` (`(3.3)`), `cyclic_laplacian_c3_eigen_identity`, `c3_div_n_mem_dtm_polytope`, and `tournament_quantile_stability_law` (`(3.4)` via `Finset.sum_range` summation by parts + Moon's identity from `P53`).
   - `strongly_connected_one_factor_coboundary_bound` (Theorem 4.1: 30-line `Finset` double-count over any permutation `σ : Equiv.Perm V` with `∀ u, T u (σ u)`).
   - `rotational_paley_coboundary_zero_slack`: explicit 1-cochains $w = \mathbf{1}_{\text{step } m}$ and $w \equiv \frac{8}{3(p+1)}$.
2. **`MultiscaleCoboundaryComposition.lean`:**
   - `zero_potential_multiscale_coboundary_composition` (Theorem 5.1) and `iterated_substitution_zero_slack_closure` (Corollary 5.2).
   - `rank1_tensor_coboundary_composition` (Theorem 5.3(1)–(2)) and `rotational_transitive_blowup_exact_dtm` (Theorem 5.3(3), closing $T_{2m+1}^{\mathrm{rot}}[TT_r]$ for all $m \ge 1, r \ge 1$).
   - `quicksort_equal_size_scale_invariance` & `quicksort_seven_thirds_tower_closure` (Theorem 6.1, over finite-set rational DP matching `V43` §8 blueprint) + `quicksort_t5_tt_obstruction` (Theorem 6.2, 20-line rational witness!).
3. **`CirculationPotentialAnatomy.lean` (extending `P52` & `V54`):**
   - `circulation_potential_gap_credit_identity` & `circulation_sliding_window_identity` (Theorem 2.3).
   - `c5_tt_exact_layering_potential` (Proposition 2.2) and `c5_c5_all_potential_blind_forward_obstruction` (Theorem 2.4(2): 35-line rational circulation $\sum W \ge \frac{305}{2}$).

---

## 8. Reproducibility & Verification Summary

Running `python -u -B -W error "c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave12_t4b_goal15_multiscale_cochain_dual\verify_t4b_multiscale_cochain_dual.py"` exits with code **`0`** and **`0` warnings** (`14.50s`), passing all 5 standalone modules:
- **Module 1:** 218 `QFree(4)` templates (206 non-Eulerian; max duality gap `0.00e+00`, max TU integrality error `0.00e+00`, max $\Phi / K(K-1) = 0.250000$), exact `Fraction` $C_5[TT_{1..8}]$ $\{0,1\}$-layerings, exact `Fraction` Gap-Credit & Sliding-Window identities, exact `Fraction` All-$h$ Blind-Forward Obstruction on 100 random orderings of $C_5[C_5]$ ($\sum W \ge \frac{305}{2} \implies \Phi \ge 153 > 150$), and exact $C_5[TT_{2m}]$ formula $\frac{55}{2}m^2 - \frac{9}{2}m$ ($m = 1..4$).
- **Module 2:** Exact `Fraction` zero-slack coboundary duals on $T_3^{\mathrm{rot}}..T_{17}^{\mathrm{rot}}$, $QR_7, QR_{11}, QR_{19}$, and $T_5[T_5]$; exact 3-Cycle Degree-Sum, Eigen-, and Quantile-Stability laws on 44 tournaments; exhaustive $\mathrm{LP}_{\mathrm{cob}}, \mathrm{LP}_{\mathrm{cob}}^{\mathrm{unbal}} \le \binom{n}{2}$ on **all 531** non-isomorphic tournaments $n = 2..7$ (max `1.000000`, duality gap `8.88e-16`), **all 15** regular $n = 9$, **all 192** regular circulants $n = 13, 15$, and **200** skewed weighted trials (max `0.947727`).
- **Module 3:** Exact `Fraction` Universal 1-Factor Coboundary Theorem verified on **all 396** strongly connected tournaments $n = 3..7$, **all 15** regular $n = 9$, non-regular strongly connected benchmarks (`W44_D_2_1_T`, `T5[T5,TT3,T3,TT2,K1]`), and 11 regular families (`max min(Unif, 1Fac) = 1.11448 < 2/sqrt(3)`).
- **Module 4:** Exact `Fraction` Zero-Potential Multiscale Composition ($T_7[T_5], T_5[T_7], T_3[T_5], (T_5)^{\otimes 3} = 7750$), Rank-1 Tensor Coboundary Composition on all 24 $T_{2m+1}[TT_r]$ ($m=1..4, r=1..6$), 3 $QR_p[TT_r]$, and heterogeneous $T_5[\mathrm{Het}_5]$ (`290 < 300`), plus exact `Fraction` $\Phi$-domination obstruction (`+0.130000`).
- **Module 5:** Exact `Fraction` Quicksort Scale-Invariance & universal $y_C = \frac{7}{3} q_C^{\mathrm{QS}}$ closure ($T_3, T_5, T_7, T_5[T_3], T_3[T_5], T_5[T_5]=300, T_7[T_5]=595, T_5[T_7]=595$), `< C(n,2)` on all 14 non-rotational regular $n = 9$ and prime flips `T5[T5]+{1,2,5,10}`, exact 3-line `Fraction` primal-dual proof of the $T_5[TT_r]$ obstruction ($r = 2..8$), and explicit regular $n = 13$ `opt_f(h) = 1.004459 > 1.000` obstruction.

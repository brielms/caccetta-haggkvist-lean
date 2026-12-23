# Pure-Math Proof Strike on `L16` (Symmetrized `Skew-OAI` / Sullivan-2) and Its Native All-`q` Lift `L16(q)`

> ## **OVERALL VERDICT: `CLOSED — DISPROVED` (`D32`: All-$q$ Averaged `Skew-OAI` $\widehat{M}^{(q)}$ for ALL $q \ge 4$, & `M_fwd^(q)` for ALL $q \ge 3$) + `PROVED` (Five New All-$n$ / All-$q$ Structural Theorems `L16-T1`–`L16-T5`, Including the Exact All-$k$ `OAI(k)` `SubsetDeficit`/`StrictSubsetGrowth` Reduction Breaking `W06` and the Dyadic `OAI-Pow` Theorem Closing TT-Free Out-Regular `CH(4)` & Regular `CH(5)` With Arbitrary 3/4-Step Shortcuts!) + `CONJECTURED-PROMISING` (Four Unbroken All-$q$ Exact-`1/q` Towers With Zero Violations: `L16-sym(q)`, `PB(k)`, `OAI(k)`, `O_rev^(q)`) + `OPEN` (Unrestricted `CH(3)` and `CH(q)` Remain Unclosed)**
>
> **Reproducibility:** Every exact rational disproof (`Fraction`), monster-zoo LP check, exact $\mathbb{Q}$ equalizer identity, single-tail deletion identity, all-$k$ subset-deficit potential inclusion, $T_9$ `SSG(3)` witness, and `OAI-Pow` verification is reproduced deterministically with exit code `0` and zero warnings in `< 1s` by [`verify_l16_strike.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_l16_skew_oai_allq_strike/verify_l16_strike.py) (`python -B -W error`).

---

## 1. Executive Verdict & Complete All-`q` Kill-Gate Classification

For any finite loopless oriented digraph $D = (V, A)$ ($A \in \{0, 1\}^{n \times n}$, $A_{ii} = 0$, $A + A^T \le J - I$), let $G := J - I - A - A^T$, $U := A - A^T$, and for any integer $k \ge 1$ define the **$k$-step out-ball matrix** (monotone in $A$!):
$$H_k(D) \;:=\; \big(A \vee A^2 \vee \dots \vee A^k\big) \setminus I, \qquad N_{\le k}(D) \;:=\; H_k(D) - A, \qquad N_{\le k}^{\mathrm{sym}} \;:=\; N_{\le k} \vee N_{\le k}^T.$$
Recall $D \in \mathrm{QFree}(q)$ means $D$ has no directed cycle of length $\le q$. On any $D \in \mathrm{QFree}(q)$, the exact shortest-path shells $D_2, \dots, D_{q-1}$ are pairwise disjoint and disjoint from $I \cup A \cup A^T$, so $N_{\le q-1} = \sum_{r=2}^{q-1} D_r \le G$, $N_{\le q-1}^T \le G$, and $N_{\le q-1}^{\mathrm{sym}} \le G$, giving the entrywise chain:
$$(q - 1)A - A^T - N_{\le q-1}^T \;\ge\; (q - 1)A - A^T - N_{\le q-1}^{\mathrm{sym}} \;\ge\; (q - 1)A - A^T - G \;=\; I + q A - J \;=\; B_q - J.$$
More strikingly, on **`QFree(k)`** itself (allowing $(k+1)$-cycles!), $H_k \le J - I$ ALWAYS holds, and on **`QFree(k + 1)`**, $H_k \cap A^T = \emptyset \implies H_k \le J - I - A^T$. Thus:
- $v(k A - H_k^T) \le 0$ on `QFree(k)` (**`PB(k)`**) simultaneously implies **BOTH unrestricted weighted `CH(k)` AND unrestricted weighted `CH(k+1)`**!
- $v(k A - H_k) \le 0$ on `QFree(k)` (**`OAI(k)`**) simultaneously implies **BOTH unrestricted weighted `CH(k)` AND weighted-Eulerian `CH(k+1)`**!

### 1.1 Complete Kill-Gate & Status Ledger Across All Candidate All-`q` Matrices

| ID / Tower | Matrix on Domain | $q = 3$ Form ($k = 2$) | All-$q$ Implication | Kill-Gate Result | Status |
|---|---|---|---|---|---|
| **`L06(q)` (`M_fwd`)** | $(q-1)A - A^T - N_{\le q-1}$ on `QFree(q)` | $2A - A^T - N_2$ | `CH(q)` | **FAILS for ALL $q \ge 3$**: $q=3$ (`20v`, `2/245`; `21v`, `1/315`), $q=4$ (`15v`, `4/185`), $q=5$ (`18v`, `5/153`) | **`CLOSED — DISPROVED`** |
| **`D32` (`M_avg`)** | $(q-1)A - A^T - \frac{1}{2}(N_{\le q-1} + N_{\le q-1}^T)$ on `QFree(q)` | $2A - A^T - \frac{1}{2}(N_2 + N_2^T)$ | `CH(q)` | **$q = 3$: 0 viol; FAILS for ALL $q \ge 4$!** Exact $\mathbb{Q}$: $q=4$ (`75v`, `4/12775`), $q=5$ (`48v`, `1/600`), $q=6$ (`39v`, `4/3627`) | **`CLOSED — DISPROVED` ($q \ge 4$)** / `OPEN` ($q=3$) |
| **`L16-sym(q)`** | $\widetilde{M}^{(q)} = (q-1)A - A^T - N_{\le q-1}^{\mathrm{sym}}$ on `QFree(q)` | $2A - A^T - (N_2 \vee N_2^T)$ | Unrestricted `CH(q)` | **`0` VIOLATIONS** across `q=3,4,5` (all v5–v7 monsters, `144v`, `9,600` double-dead quotients, `3,600` asym layered, SA up to `n=28`) | **`CONJECTURED-PROMISING` (`OPEN`)** |
| **`PB(k)` (`L16-rev`)** | $P_k = k A - H_k^T$ on **`QFree(k)`** | $2A - A^T - N_2^T$ on **ALL oriented** (`QFree 2`)! | **BOTH `CH(k)` AND `CH(k+1)`** | **`0` VIOLATIONS** across `k=2,3,4` (`16,290` exhaustive sinkless oriented `n≤5`, all monsters, `144v`, quotients, asym, SA) | **`CONJECTURED-PROMISING` (`OPEN`)** |
| **`OAI(k)`** | $k A - H_k = (k-1)A - N_{\le k}$ on **`QFree(k)`** | $A - N_2$ on **ALL oriented** (`PROVED OAI`!) | **BOTH `CH(k)` AND Eulerian `CH(k+1)`** | `k=2`: **PROVED (`OAI`)**; `k=3,4`: **`0` VIOLATIONS** across all monsters, `144v`, layered, quotients, asym, SA | **`PROVED` ($k=2$) / `CONJECTURED-PROMISING` ($k \ge 3$)** |
| **`O_rev^(q)`** | $(q-2)A - N_{\le q-1}^T$ on `QFree(q)` | $A - N_2^T$ (Sullivan-1) | Eulerian `CH(q)` | **`0` VIOLATIONS** across `q=3,4,5` (`16,290` exhaustive `n≤5` + all structured & SA sweeps) | **`CONJECTURED-PROMISING` (`OPEN`)** |
| **Weighted Shells `M_w^(q)`** | $(q-1)A - A^T - \sum_{r=2}^{q-1} c_r D_r^T$ ($c_r \le 1$) | — | `CH(q)` iff $c_r \le 1$ | **Unique survivor is $c_2 = \dots = c_{q-1} = 1$**: any $\sum c_r < q - 2$ fails on $C_{qr+1}^{1..r}$ ($v = \frac{q-2-\sum c_r}{qr+1} r > 0$) | **`PROVED` (Uniqueness)** |

### 1.2 Summary of New Proved Theorems & Myth-Busters

| ID | Result | Status | Verification in [`verify_l16_strike.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_l16_skew_oai_allq_strike/verify_l16_strike.py) |
|---|---|---|---|
| **D32** | **All-$q \ge 4$ Disproof of Averaged `Skew-OAI` $\widehat{M}^{(q)}$** + Exact $q = 3$ vs $q \ge 4$ phase-transition discriminant $q^2 - 4q + 2$ + Shell-weight uniqueness | **`CLOSED — DISPROVED`** | Section 1 (exact `Fraction` full-$n$ bilateral equalizers for $q=4,5,6$) |
| **L16-T1** | **All-$q$ Shortcut-Free KL Shell-Product Closure** of `OAI(k)`, `PB(k)`, `O_rev^(k+1)`, `L16-sym(k+1)` (strictly strengthens Track 3 `T1` & Strike 2 `B3`) | **`PROVED`** | Section 3 (`45/45` weighted shortcut-free instances, $k = 2, 3, 4$) |
| **L16-T2** | **All-$q$ Symmetric-Skew Envelope Identity** $(2t + q - 2)p^T U x = (p - x)^T E_S^{(q)}(p - x)$ + exact non-symmetric skew forcing $+ p^T(R - R^T)x$ + exact spectral obstruction $\lambda_{\min}((I + G + 2S)|_{\mathbf{1}^\perp}) \le -2$ whenever $S \ne 0$ | **`PROVED`** | Section 4 (exact `Fraction` equalizers on `End13`, `C7_sep3_15v`, `Astra_23v`, `C9_12_minus_e` + exact QR $\mathbf{1}^\perp$ spectra) |
| **L16-T3** | **All-$k$ Power-Ball Tower `PB(k)` Reduction**: simultaneous `CH(k)` & `CH(k+1)` implication, prime reduction, $P_k^{-1} \ge 0$, & **Zero-Exception Single-Tail Deletion Identity** ($k \Pi_{vu} \ge \delta$, $1 \le m(u) \le k$) | **`PROVED`** | Section 5 (`494/494` single-tail subset deletions across $k = 2, 3, 4$) |
| **L16-T4** | **Exact All-$k$ `OAI(k)` `SubsetDeficit(k)` & `StrictSubsetGrowth(k)` Reduction** (lifts `OAI`'s `Reduction.lean` + `TransitiveBlowup.lean` verbatim to ALL $k \ge 2$!): **completely excludes `W06`** ($C_4[p, q, p, q]$), proves `QFree 3` is **essential** via $T_9 = C_9^{1..4}$, and pinpoints the exact $k=3$ `Pruning` barrier | **`PROVED`** | Section 6 (`330/330` potential inclusions, all `4,094` subsets of $C_4 \otimes T_3$, `W06` margin `-10`, `T_9` margin `+1` on all `510` subsets) |
| **L16-T5** | **Dyadic `OAI-Pow` Theorem** ($v(2 H_r - H_{2r}) \le 0$ on ALL `QFree(2r)` in 3 lines from `OAI`) $\implies$ **Unconditional Out-Regular TT-Free `CH(4)` & Regular TT-Free `CH(5)` WITH arbitrary 3/4-step shortcuts** + 3-line vertex-transitive `CH(2^m), CH(2^m+1)` + non-power oriented relation $R = A \cup (N_2 \setminus N_2^T)$ | **`PROVED`** | Section 7 (`QFree 4` & `QFree 6` + unsaturated `D21`/`L4` checks) |
| **M1–M2** | **Constructive Dual & Median-Order Myth-Busters:** (M1) Fisher skew cone $P_+ = \{p : U p \ge 0\}$ & `OAI` dual cone fail to certify `M_rev_1`/`M_sym_1` already on `D21_12v` (`7–51/55` fails); (M2) weighted median order endpoints $v_1, v_n$ fail `PB(2)` & `L16-sym` on `4/90` `QFree 3` graphs (extending `D24`) | **`PROVED` (Disproofs of Naive Constructions)** | Proved in Phase 2/2B probes (explicit `D21_12v` LP separations) |

---

## 2. `CLOSED — DISPROVED` (`D32`): Complete All-$q \ge 4$ Rational Disproof of Averaged `Skew-OAI` $\widehat{M}^{(q)}$ & Shell-Weight Uniqueness

### 2.1 Theorem D32 (All-$q \ge 4$ Disproof of $\widehat{M}^{(q)}$ and Exact $q = 3$ vs $q \ge 4$ Phase Transition)

> **Theorem D32.** For every integer $q \ge 4$ and every integer
> $$k \;>\; \frac{(q - 1)^2 + 1}{q^2 - 4q + 2},$$
> the strongly connected `QFree(q)` digraph $D_{21, q}(k, qk + 1)$ ($h = qk + 1$ cyclic layers of $E \to F \to L$ with complete forward joins at offsets $1, \dots, k$ omitting $E \to L$, order $n = 3(qk + 1)$) strictly violates Averaged `Skew-OAI` $\widehat{M}^{(q)} := (q - 1)A - A^T - \frac{1}{2}(N_{\le q-1} + N_{\le q-1}^T)$:
> $$v\big(\widehat{M}^{(q)}(D_{21, q}(k, qk + 1))\big) \;>\; 0.$$
> Explicitly, exact rational bilateral equalizers ($\widehat{M}^{(q)} x = (\widehat{M}^{(q)})^T p = \delta \mathbf{1}$, $x, p > 0$) verify:
> - **$q = 4$** ($k = 6, h = 25, n = 75$): $x_q = \frac{1}{511}(134, 331, 46)$, $p_q = \frac{1}{511}(46, 331, 134)$, $\boxed{v(\widehat{M}^{(4)}) = \frac{4}{12775} \approx +0.00031311 > 0.}$
> - **$q = 5$** ($k = 3, h = 16, n = 48$): $x_q = \frac{1}{75}(34, 32, 9)$, $p_q = \frac{1}{75}(9, 32, 34)$, $\boxed{v(\widehat{M}^{(5)}) = \frac{1}{600} \approx +0.00166667 > 0.}$
> - **$q = 6$** ($k = 2, h = 13, n = 39$): $x_q = \frac{1}{279}(166, 79, 34)$, $p_q = \frac{1}{279}(34, 79, 166)$, $\boxed{v(\widehat{M}^{(6)}) = \frac{4}{3627} \approx +0.00110284 > 0.}$
>
> On the **exact same** graphs, both Symmetrized `Skew-OAI` $\widetilde{M}^{(q)}$ and All-$q$ Sullivan-2 $M_{\mathrm{rev}}^{(q)}$ remain strictly negative ($q=4$: `-0.0345, -0.0327`; $q=5$: `-0.0476, -0.0441`; $q=6$: `-0.0526, -0.0481`).

**Proof.** On $D_{21, q}(k, qk + 1)$ with layer weights $(a, f, b) > 0$ (sum $W = a + f + b$), every step advances by at most $k \bmod (qk + 1)$, so no directed cycle of length $\le q$ can wrap around and each layer is acyclic, proving `QFree(q)`. Direct reachability counts per vertex type give:
$$d = (kW + f - kb,\; kW + b,\; kW), \qquad l = (kW,\; kW + a,\; kW + f - ka),$$
$$s_{\le q-1} = \big((q-2)kW + (k+1)b,\; (q-2)kW,\; (q-2)kW\big), \qquad s_{\le q-1}^{\mathrm{rev}} = \big((q-2)kW,\; (q-2)kW,\; (q-2)kW + (k+1)a\big).$$
Evaluating the three orbit rows of $\widehat{M}^{(q)} w = (q-1)d - l - \frac{1}{2}(s_{\le q-1} + s_{\le q-1}^{\mathrm{rev}})$ cancels all $kW$ terms identically:
$$(\widehat{M}^{(q)} w)_E = (q-1)f - \Big((q-1)k + \frac{k+1}{2}\Big)b, \qquad (\widehat{M}^{(q)} w)_F = (q-1)b - a, \qquad (\widehat{M}^{(q)} w)_L = \frac{k-1}{2} a - f.$$
Simultaneous positivity of all three rows requires $b > \frac{1}{q-1} a$ and $\frac{(2q-1)k + 1}{2(q-1)^2} a < f < \frac{k-1}{2} a$. Such $(a, f, b) > 0$ exist if and only if
$$(2q - 1)k + 1 \;<\; (q - 1)^2 (k - 1) \quad\Longleftrightarrow\quad (q^2 - 4q + 2) k \;>\; (q - 1)^2 + 1.$$
- For **$q \ge 4$**, the discriminant $q^2 - 4q + 2 \ge 2 > 0$, so every integer $k > \frac{(q-1)^2+1}{q^2-4q+2}$ gives a strict counterexample.
- For **$q = 3$**, $q^2 - 4q + 2 = -1 < 0$ (and for general skew $t > 0$ on $\widehat{M}_t$, the leading $k$-coefficient is $\frac{-1}{2t(1+t)^2} < 0$), explaining precisely why $\widehat{M}_1$ survived `D21` at $q = 3$ while collapsing universally for all $q \ge 4$.
- By contrast, for both $M_{\mathrm{rev}}^{(q)}$ and $\widetilde{M}^{(q)}$, row $L$ pays the **full** $-(k+1)a$ instead of $-\frac{k+1}{2}a$, yielding $(ka - f) - (k+1)a = -a - f < 0$ unconditionally for every $q \ge 3$ and every $k \ge 1$. $\blacksquare$

### 2.2 Control Disproof of `M_fwd^(q)` and Uniqueness of Uniform Shell Weights

- **Control `M_fwd^(q)`:** On $D_{21, q}(k, qk + 1)$, row $L$ is $ka - f$, row $F$ is $(q-1)b - a$, row $E$ is $(q-1)f - (qk + 1)b$, giving strict positivity already at $k = 1$ for all $q \ge 4$ (exact $v = 4/185$ at $q = 4, n = 15$; $v = 5/153$ at $q = 5, n = 18$; $v = 1/315$ at $q = 3, k = 2, n = 21$).
- **Exact Shell-Weight Uniqueness:** Consider $M_w^{(q)} = (q-1)A - A^T - \sum_{r=2}^{q-1} c_r D_r^T$ (or $D_r^{\mathrm{sym}}$). For $M_w^{(q)} \ge B_q - J$ (to imply `CH(q)`), we must have $c_r \le 1$ for all $r = 2, \dots, q - 1$. On the `QFree(q)` circulant $C_{qr+1}^{1..r}$, every shell $D_1, D_2, \dots, D_{q-1}$ is $r$-regular, so $M_w^{(q)} \mathbf{1} = \big((q - 2) - \sum_{r=2}^{q-1} c_r\big) r \mathbf{1}$. Nonpositivity therefore forces $\sum_{r=2}^{q-1} c_r \ge q - 2$, which combined with $c_r \le 1$ **uniquely forces $c_2 = c_3 = \dots = c_{q-1} = 1$**!

---

## 3. `PROVED`: Five New All-`n` / All-`q` Structural Theorems (`L16-T1`–`L16-T5`)

### 3.1 Theorem `L16-T1` (All-$q$ Shortcut-Free KL Shell-Product Closure of All Four Surviving Towers)

> **Theorem L16-T1.** Let $k \ge 2$ and let $D = (V, A) \in \mathrm{QFree}(k)$ have **no transitive shortcut of length $\le k$** (i.e., no two distinct directed walks $u \leadsto v$ of lengths $1 \le a < b \le k$; at $k = 2$ this is exactly transitive-triple-free, allowing arbitrary directed triangles!). Write $s_r(i) := x(D_r(i))$ and $s_r^{\mathrm{rev}}(i) := x(D_r^{\mathrm{rev}}(i))$ for the exact distance-$r$ out/in-shell masses under $x \in \Delta_n$. Then for every $t \ge 0$ and every $\alpha \in [0, 1]$, there exists $i \in \operatorname{supp}(x)$ such that:
> $$\Big(\frac{l_i}{d_i}\Big)^t \prod_{r=2}^{k} \Big(\frac{s_r(i)}{d_i}\Big)^{\alpha} \Big(\frac{s_r^{\mathrm{rev}}(i)}{d_i}\Big)^{1-\alpha} \;\ge\; 1.$$
> Consequently, by AM–GM across the $(k - 1)$ pairwise disjoint shells $D_2, \dots, D_k$ (and $D_2^{\mathrm{rev}}, \dots, D_k^{\mathrm{rev}}$), **every** shortcut-free `QFree(k)` digraph unconditionally satisfies:
> 1. **`OAI(k)`** ($t = 0, \alpha = 1$): $\exists i \in \operatorname{supp}(x):\; \prod_{r=2}^k s_r(i) \ge d_i^{k-1} \implies (k - 1)d_i \le s_{\le k}(i) \iff k d_i \le x(B_k^+(i) \setminus \{i\})$.
> 2. **`O_rev^(k+1)` (All-$q$ Sullivan-1)** ($t = 0, \alpha = 0$): $\exists i \in \operatorname{supp}(x):\; \prod_{r=2}^k s_r^{\mathrm{rev}}(i) \ge d_i^{k-1} \implies (k - 1)d_i \le s_{\le k}^{\mathrm{rev}}(i)$.
> 3. **`PB(k)` & `L16-sym(k+1)`** ($t = 1, \alpha = 0$): $\exists i \in \operatorname{supp}(x):\; l_i \prod_{r=2}^k s_r^{\mathrm{rev}}(i) \ge d_i^k \implies k d_i \le l_i + s_{\le k}^{\mathrm{rev}}(i) = x(B_k^-(i) \setminus \{i\}) \le l_i + s_{\le k}^{\mathrm{sym}}(i)$ — strictly strengthening both Track 3 `T1` and Strike 2's `Theorem B3` (`L02(q)` on shortcut-free `QFree(q)`) from full gaps $g_i$ down to the strictly smaller $k$-step in-ball $s_{\le k}^{\mathrm{rev}}(i)$!

**Proof.** Restrict to a terminal strongly connected component $S \subseteq \operatorname{supp}(x)$ and renormalize $x$ on $S$ (if $|S| = 1$, $d_i = 0$ is trivial). Let $P_{ij} := A_{ij} x_j / d_i$ with stationary law $\pi > 0$ on $S$, $R_{ji} := \pi_i P_{ij} / \pi_j$, and $Q_{ji} := A_{ij} x_i / l_j$. As in `Capstone.lean §5.8`, $\text{(I)}\;\sum_i \pi_i \log(l_i/d_i) = \sum_j \pi_j D_{\mathrm{KL}}(R_j \| Q_j) \ge 0$.

Now fix any $m \in \{1, \dots, k - 1\}$ and any pair $(i, j)$ with $(P^m)_{ij} > 0$ (so there is a directed walk $i = v_0 \to \dots \to v_m = j$ of length $m$):
- **Forward:** For any $w \in O(j)$, $i \to \dots \to j \to w$ has length $m + 1 \le k$. By `QFree(k)`, $w \ne i$; by shortcut-freeness, $\operatorname{dist}(i, w) = m + 1$. Thus $O(j) \subseteq D_{m+1}(i) \implies s_{m+1}(i) \ge d_j$.
- **Backward:** For any $a \in I(i)$, $a \to i \to \dots \to j$ has length $m + 1 \le k$. By `QFree(k)`, $a \ne j$; by shortcut-freeness, $\operatorname{dist}(a, j) = m + 1$. Thus $I(i) \subseteq D_{m+1}^{\mathrm{rev}}(j) \implies s_{m+1}^{\mathrm{rev}}(j) \ge l_i$.

By stationarity $\pi^T P^m = \pi^T$, for every $m = 1, \dots, k - 1$:
$$\text{(II)}_m:\;\sum_i \pi_i \log\frac{s_{m+1}(i)}{d_i} = \sum_{i, j} \pi_i (P^m)_{ij} \log\frac{s_{m+1}(i)}{d_j} \ge 0, \qquad \text{(III)}_m:\;\sum_j \pi_j \log\frac{s_{m+1}^{\mathrm{rev}}(j)}{l_j} = \sum_{i, j} \pi_i (P^m)_{ij} \log\frac{s_{m+1}^{\mathrm{rev}}(j)}{l_i} \ge 0.$$
Forming the nonnegative combination $\big(t + (1 - \alpha)(k - 1)\big)\cdot\text{(I)} + \alpha \sum_{m=1}^{k-1} \text{(II)}_m + (1 - \alpha) \sum_{m=1}^{k-1} \text{(III)}_m \ge 0$ yields the exact log-average identity; hence some $i \in S$ attains $\ge 0$, and AM–GM closes (1)–(3). $\blacksquare$

---

### 3.2 Theorem `L16-T2` (Exact All-$q$ Symmetric-Skew Equalizer Envelope Law & Spectral Diagnosis)

> **Theorem L16-T2.** Let $q \ge 3$, $t > -\frac{q-2}{2}$, and let $M = ((q-2)A - R) + t U$ be any matrix in the all-$q$ `Skew-OAI` family ($U = A - A^T$, $R = R_{\mathrm{sym}} + R_{\mathrm{skew}}$ with $R_{\mathrm{sym}} = \frac{1}{2}(R + R^T)$ and $R_{\mathrm{skew}} = \frac{1}{2}(R - R^T)$). Define the symmetric part $E_R^{(q)} := \frac{q-2}{2}(A + A^T) - R_{\mathrm{sym}}$. Then at **any** bilateral equalizer $M x = M^T p = \delta \mathbf{1}$ ($\mathbf{1}^T x = \mathbf{1}^T p = 1$):
> $$\boxed{\big(2t + q - 2\big)\, p^T U x \;=\; (p - x)^T E_R^{(q)} (p - x) \;+\; p^T (R - R^T) x.}$$
> In particular, for **Symmetrized `Skew-OAI`** $\widetilde{M}_t^{(q)} = ((q-2)A - S^{(q)}) + t U$ ($S^{(q)} = N_{\le q-1} \vee N_{\le q-1}^T$ symmetric, so $R - R^T = 0$), using $A + A^T = J - I - G$ and $J(p - x) = 0$:
> $$\boxed{\frac{d}{dt}\, v\big(\widetilde{M}_t^{(q)}\big) \;=\; p^T U x \;=\; -\frac{(p - x)^T\Big((q - 2)(I + G) + 2 S^{(q)}\Big)(p - x)}{2(2t + q - 2)}.}$$
> Consequently:
> 1. **Exact Spectral Obstruction on Minimal `L16-sym` Counterexamples:** Let $D \in \mathrm{QFree}(3)$ be of minimum order $n$ with $\sup_{t \in [0, 1]} v(\widetilde{M}_t(D)) > 0$. Since $v(\widetilde{M}_0) \le 0$ (`OAI`), there exists $t \in (0, 1]$ with $v(\widetilde{M}_t) > 0$ AND $v'(\widetilde{M}_t) > 0$, forcing $p(t) - x(t)$ into the negative cone of $I + G + 2 S$: $(p - x)^T(I + G + 2 S)(p - x) < 0$.
> 2. **Sharp Spectral Warning:** Whenever $S \ne 0$, picking $(u, v)$ with $S_{uv} = G_{uv} = 1$ and $z = e_u - e_v \in \mathbf{1}^\perp$ gives $z^T(I + G + 2 S)z = 2 - 6 = -4 \implies \lambda_{\min}((I + G + 2 S)|_{\mathbf{1}^\perp}) \le -2 < 0$. Thus $I + G + 2 S$ is **never** PSD on any strongly connected $C_3$-free digraph, and indeed $v'(\widetilde{M}_1) > 0$ occurs genuinely on `End13` ($(p - x)^T E_S (p - x) = +0.020004 > 0$, verified in exact $\mathbb{Q}$!). Conversely, along any monotone trajectory $(p(t) - x(t))^T E_S(p(t) - x(t)) \le 0$ on $[0, 1]$ (including weighted-Eulerian $p = x$), `OAI` immediately yields $v(\widetilde{M}_1) \le v(\widetilde{M}_0) \le 0$.

**Proof.** Write $M = E + \Omega$ with $E = E^T = E_R^{(q)}$ and $\Omega = -\Omega^T = (t + \frac{q-2}{2}) U - R_{\mathrm{skew}}$. Since $\Omega$ is skew, $x^T \Omega x = p^T \Omega p = 0$, so $x^T E x = x^T M x = \delta$ and $p^T E p = p^T M^T p = \delta$. Also $p^T E x + p^T \Omega x = p^T M x = \delta \implies p^T E x = \delta - p^T \Omega x$. Expanding $(p - x)^T E (p - x) = p^T E p + x^T E x - 2 p^T E x = 2 p^T \Omega x = (2t + q - 2) p^T U x - p^T(R - R^T)x$ gives the exact identity. Substituting $R = S^{(q)}$ ($R - R^T = 0$) and $A + A^T = J - I - G$ finishes the proof. $\blacksquare$

---

### 3.3 Theorem `L16-T3` (Universal All-$k$ Power-Ball Tower `PB(k)` Structural Reduction & Zero-Exception Single-Tail Deletion)

> **Theorem L16-T3.** Fix $k \ge 2$ and let $P_k(D) := k A - H_k^T$ on $D \in \mathrm{QFree}(k)$.
> 1. **Simultaneous `CH(k)` & `CH(k+1)` Implication:** Nonpositivity $v(P_k(D)) \le 0$ for all $D \in \mathrm{QFree}(k)$ implies **both** unrestricted weighted `CH(k)` (since $H_k^T \le J - I \implies P_k \ge I + k A - J = B_k - J$) **and** unrestricted weighted `CH(k+1)` on `QFree(k+1)` (since on `QFree(k+1)`, $H_k^T \cap A = \emptyset \implies H_k^T \le J - I - A \implies P_k \ge I + (k+1)A - J = B_{k+1} - J$).
> 2. **Prime, Strongly Connected, and $P_k^{-1} \ge 0$ Reduction:** Whole-block lexicographic substitution $D = H[B_1, \dots, B_m]$ ($H, B_a \in \mathrm{QFree}(k)$) preserves $v(P_k) \le 0$ (since no external walk of length $\le k$ returns to $B_a$), and induced subgraphs satisfy $P_k(D[S]) \ge P_k(D)[S, S]$. Thus any vertex-minimal `QFree(k)` counterexample $D$ is **prime**, **strongly connected**, invertible with $H := P_k^{-1} \ge 0$, and carries strictly positive bilateral equalizers $x = \Pi \mathbf{1} > 0$, $p = \Pi^T \mathbf{1} > 0$ ($\Pi = \delta H$).
> 3. **Zero-Exception Single-Tail Deletion Identity:** For **every** vertex $u \in V$ and **every** nonempty subset $F \subseteq \{u \to v : v \in O(u)\}$ of arcs leaving $u$, setting $D' := D \setminus F$ and $L_F := P_k(D) - P_k(D')$, we have **identically** (with zero $w = v$ casework because $H_k$ is monotone in $A$!):
>    $$\boxed{L_F[u, \cdot] \;=\; k\, \chi_{F^+(u)}^T, \qquad L_F[w, \cdot] \;\le\; \mathbf{0} \quad (\forall\, w \ne u).}$$
> 4. **Consequences at an Arc-Minimal `QFree(k)` Counterexample:** For every single arc $u \to v \in A(D)$:
>    $$\boxed{k\,\Pi_{vu} \;\ge\; \delta, \qquad x_v \;\ge\; \frac{d^-(v)}{k}\delta, \qquad p_u \;\ge\; \frac{d^+(u)}{k}\delta, \qquad \delta \;\le\; \frac{k}{|A(D)|},}$$
>    and on an unweighted vertex- and arc-minimal `QFree(k)` counterexample ($m(u) := k d^+(u) - |B_k^-(u) \setminus \{u\}| \ge 1$), **$1 \le m(u) \le k$ for every $u \in V$**.

**Proof.** For (3): for every $w \ne u$, row $w$ of $A$ is unchanged and $(H_k')^T[w, \cdot] \le H_k^T[w, \cdot]$ by arc-monotonicity of $H_k$, so $L_F[w, \cdot] \le \mathbf{0}$. For $w = u$, no directed walk $a \leadsto u$ of length $1 \le \ell \le k$ can traverse any arc $u \to v \in F$ (otherwise the subwalk from $u$ back to $u$ would contain a directed cycle of length $\le k$, contradicting `QFree(k)`!). Hence $(H_k')^T[u, \cdot] = H_k^T[u, \cdot]$ identically, giving $L_F[u, \cdot] = k \chi_{F^+(u)}^T$. Multiplying $q^T P_k(D') \le 0$ ($q \in \Delta_n$ by arc-minimality) on the right by $\Pi \ge 0$ gives $\delta q^T \le q^T L_F \Pi \le k q_u \chi_{F^+(u)}^T \Pi$; taking $F = \{u \to v\}$ and reading coordinate $u$ yields $k \Pi_{vu} \ge \delta$, and summing over $I_v, O_u, A$ yields all remaining bounds. $\blacksquare$

---

### 3.4 Theorem `L16-T4` (Exact All-$k$ `OAI(k)` Reduction Theorem — Lifting `OAI` to All $k \ge 2$ & Breaking `W06`)

This is our deepest architectural discovery: **the entire first half of the vendored `OAI` proof (`MinimalCounterexample.lean` + `Deletion.lean` + `SubsetDeficit.lean` + `TransitiveBlowup.lean`) lifts verbatim with ZERO gaps to `OAI(k)` ($v(k A - H_k) \le 0$ on `QFree(k)`) for EVERY $k \ge 2$!**

> **Theorem L16-T4 (All-$k$ `OAI(k)` Reduction Theorem).** Let $k \ge 2$ be any integer. Suppose there exists a finite `QFree(k)` digraph $D_0$ with $v(k A(D_0) - H_k(D_0)) > 0$ (which exists in particular if unrestricted weighted `CH(k)` is false, or if weighted-Eulerian `CH(k+1)` is false!). Then:
> 1. **(`SubsetDeficit(k)`):** There exists a strongly connected, vertex- and arc-minimal unweighted `QFree(k)` counterexample $D$ ($k d^+(u) > |B_k^+(u) \setminus \{u\}|\;\forall u$) satisfying
>    $$\boxed{\forall\, \emptyset \ne S \subsetneq V(D):\qquad \Big|\Big(\bigcup_{r=2}^k N^r_D(S)\Big) \setminus N^+_D(S)\Big| \;<\; (k - 1)\, \big|N^+_D(S) \setminus S\big|.}$$
> 2. **(`StrictSubsetGrowth(k)`):** Setting $m := (k - 1)|V(D)| + 1$, the transitive blowup $g := D \otimes T_m$ is a finite **`QFree(k)`** digraph with **positive indegree** satisfying
>    $$\boxed{\forall\, \emptyset \ne U \subsetneq V(g):\qquad (k - 1)\, |U| \;+\; \Big|\bigcup_{r=2}^k N^r_g(U)\Big| \;<\; k\, \big|N^+_g(U)\big|.}$$
> 3. **Exclusion of `W06` (`C_4[a, b, c, d]`):** Unlike Track 3's factor-2 `M_1` deletion (which was blocked by `W06` $= C_4[p, q, p, q]$), **no** $C_4[a, b, c, d]$ satisfies `SubsetDeficit(3)` or `StrictSubsetGrowth(3)`: summing $2|U| + |N^2(U) \cup N^3(U)| - 3|N^+(U)|$ over $U \in \{V_0, V_1, V_2, V_3\}$ gives $+(a + b + c + d) > 0$, and summing $|(N^2 \cup N^3) \setminus N^+| - 2|N^+ \setminus S|$ over the four parts gives $0$ (forcing at least one part $\ge 0$).
> 4. **Necessity of `QFree(3)`:** The regular 9-tournament $T_9 = C_9^{1,2,3,4}$ (which contains directed triangles!) **satisfies `StrictSubsetGrowth(3)` strictly on all $2^9 - 2 = 510$ nonempty proper subsets** ($\min_U (3|N^+(U)| - 2|U| - |N^2(U) \cup N^3(U)|) = +1$). Thus any proof of $\neg\mathrm{StrictSubsetGrowth}(3)$ on `QFree(3)` **must** use triangle-freeness (just as `OAI`'s proof of $\neg\mathrm{StrictSubsetGrowth}(2)$ uses `QFree(2)`).

**Proof.**
1. **Weighted $\to$ Unweighted:** Approximate a strict witness $x > 0$ by rationals, clear denominators to $m_i \in \mathbb{Z}_{>0}$, and replace each vertex $i$ by an independent set $B_i$ of size $m_i$. Because $D_0 \in \mathrm{QFree}(k)$, no directed walk of length $1 \le \ell \le k$ leaves $B_i$ and returns to $B_i$, so $|B_k^+(u; \widetilde{D}_0) \setminus \{u\}| = \sum_{j \in H_k(D_0)(i)} m_j$ identically, preserving `QFree(k)` and strict failure at every vertex. Choose a vertex-minimal, then arc-minimal unweighted `QFree(k)` counterexample $D$. Strong connectivity follows because any nonempty out-closed $S \subsetneq V(D)$ preserves both $O(u)$ and $B_k^+(u)$ on $S$.
2. **`SubsetDeficit(k)`:** Fix $\emptyset \ne S \subsetneq V(D)$, put $I_0 := N^+(S) \cap S$ and $E := N^+(S) \setminus S \ne \emptyset$. For any $T \subseteq E$, put $W(T) := I_0 \cup T \cup N^+(T) \cup \dots \cup N^{k-1}(T)$ and $\Phi_k(T) := |W(T) \setminus I_0|$. Given $T \subsetneq E$, form $D_T := D \setminus E(S, E \setminus T) \in \mathrm{QFree}(k)$. By arc-minimality, some vertex $u$ is good in $D_T$: $k |O_{D_T}(u)| \le |B_k^+(u; D_T) \setminus \{u\}|$. For every $w \notin S$, $O_{D_T}(w) = O_D(w)$ and $B_k^+(w; D_T) \subseteq B_k^+(w; D)$, so $w$ remains bad; hence $u \in S$ with $Q := O_D(u) \cap (E \setminus T) \ne \emptyset$.
   - Induction on $r = 1, \dots, k$ shows $N^r_{D_T}(S) \subseteq W(T)$ (since $N^+_{D_T}(S) = I_0 \cup T$ and $I_0 \subseteq S \implies N^+_{D_T}(I_0) \subseteq I_0 \cup T$). Thus $B_k^+(u; D_T) \subseteq W(T)$.
   - Every $z \in W(T \cup Q) \setminus W(T)$ lies in $Q \cup N^+(Q) \cup \dots \cup N^{k-1}(Q)$, hence is reached from $u$ in $1 \le \ell \le k$ steps in $D$. By `QFree(k)`, $z \ne u$, so $z \in B_k^+(u; D) \setminus \{u\}$, while $z \notin W(T) \implies z \notin B_k^+(u; D_T)$.
   - Therefore $\Phi_k(T \cup Q) - \Phi_k(T) = |W(T \cup Q) \setminus W(T)| \le |B_k^+(u; D) \setminus \{u\}| - |B_k^+(u; D_T) \setminus \{u\}| \le (k|O_D(u)| - 1) - k|O_{D_T}(u)| = k|Q| - 1$.
   - Starting at $T_0 = \emptyset$ ($\Phi_k(\emptyset) = 0$) and augmenting $T_{j+1} = T_j \cup Q_j$ until $T_r = E$ ($r \ge 1$) telescopes to $\Phi_k(E) \le k|E| - r < k|E|$. Induction on $r$ shows $W(E) = \bigcup_{r=1}^k N^r_D(S)$, so $\Phi_k(E) = |E| + |(\bigcup_{r=2}^k N^r_D(S)) \setminus N^+_D(S)|$; subtracting $|E|$ yields `SubsetDeficit(k)`.
3. **`StrictSubsetGrowth(k)`:** Let $g = D \otimes T_m$ ($m = (k - 1)n + 1$, $n = |V(D)|$), which is `QFree(k)` (since $T_m$ is acyclic) with positive indegree. Fix $\emptyset \ne U \subsetneq V(g)$, write $X := N^+_g(U)$, $Y := \bigcup_{r=2}^k N^r_g(U)$, and $S := \pi_1(U)$. If $S = V(D)$, then $X = V(g)$ by positive indegree of $D$, so $(k-1)|U| + |Y| < (k-1)|X| + |X| = k|X|$. If $S \subsetneq V(D)$, then $|X \setminus U| \ge m|N^+_D(S) \setminus S|$, $|U \setminus X| \le n$ (at most one minimal element per fiber), and every $z \in Y \setminus X$ is the end of a $g$-walk of length $2 \le r \le k$ from $U$ whose projection to $D$ cannot have length $0$ (transitivity of $T_m$ puts $z \in X$) or length $1$ (complete joins put $z \in X$), hence has length $2 \le \ell \le k$ in $D$, proving $Y \setminus X \subseteq ((\bigcup_{r=2}^k N^r_D(S)) \setminus N^+_D(S)) \times [m]$. By `SubsetDeficit(k)`, $|Y \setminus X| \le m((k - 1)|N^+_D(S) \setminus S| - 1)$. Multiplying $(k-1)|U \setminus X| \le (k-1)n < m$ gives $(k-1)|U \setminus X| + |Y \setminus X| < (k-1)m|N^+_D(S) \setminus S| \le (k-1)|X \setminus U|$. Using $|U| = |U \cap X| + |U \setminus X|$, $|X| = |U \cap X| + |X \setminus U|$, and $|Y| \le |Y \setminus X| + |X|$ yields $(k - 1)|U| + |Y| < k|X|$. $\blacksquare$

---

### 3.5 Theorem `L16-T5` (Dyadic `OAI-Pow` Theorem & Unconditional Shortcut-Tolerant `CH(4)` / `CH(5)` Closures)

> **Theorem L16-T5 (Dyadic `OAI-Pow` Theorem).**
> 1. For **every** integer $r \ge 1$ and **every** finite `QFree(2r)` digraph $D = (V, A)$, the $r$-th power $R := H_r(D) = (A \vee \dots \vee A^r) \setminus I$ is an **oriented** graph whose strict second out-neighborhood is $N_2(R) = H_{2r}(D) \setminus H_r(D)$. Applying vendored `OAI` directly to $R$ proves unconditionally:
>    $$\boxed{\forall D \in \mathrm{QFree}(2r),\quad v\big(2 H_r(D) - H_{2r}(D)\big) \;\le\; 0 \quad\Longleftrightarrow\quad \forall x \in \Delta_n,\;\exists i \in V:\; x\big(B_{2r}^+(i) \setminus \{i\}\big) \;\ge\; 2\, x\big(B_r^+(i) \setminus \{i\}\big).}$$
> 2. **Corollary (Exact Out-Regular TT-Free `CH(4)` & Regular TT-Free `CH(5)` With Arbitrary 3/4-Step Shortcuts!):** Let $D$ be **transitive-triple-free** (allowing arbitrary 3-step shortcuts $a \to b \to c \to d, a \to d$ and 4-step shortcuts, so `Theorem B3` and `L16-T1` do **not** apply!).
>    - If $D \in \mathrm{QFree}(4)$ and $x \in \Delta_n$ is weighted out-regular ($d_i(x) \equiv d$), then $x_i + 4 d \le 1$ at some $i$ (**exact weighted out-regular TT-free `CH(4)`**!).
>    - If $D \in \mathrm{QFree}(5)$ and $x \in \Delta_n$ is weighted Eulerian and out-regular ($d_i(x) = l_i(x) \equiv d$), then $x_i + 5 d \le 1$ at some $i$ (**exact regular TT-free `CH(5)`**!).
> 3. **Corollary (3-Line `OAI` Vertex-Transitive `CH(2^m)` & `CH(2^m + 1)`):** On any vertex-transitive `QFree(2^m)` (resp. `QFree(2^m + 1)`) digraph ($m \ge 1$), iterating (1) for $r = 1, 2, 4, \dots, 2^{m-1}$ gives $|B_{2^m}^+(v) \setminus \{v\}| \ge 2^m d$, closing `CH(2^m)` (and `CH(2^m + 1)` via disjointness of $I_v$) in 3 lines from `OAI`.
> 4. **Non-Power Unsaturated `QFree(3)` Companion:** On any $D \in \mathrm{QFree}(3)$, both $R_+ := A \cup (N_2 \setminus N_2^T)$ and $R_- := A \cup (N_2^T \setminus N_2)$ are **oriented** graphs (closing every one-way 2-path such as `D21`'s omitted $E \to L$ arcs!), yielding unconditional `OAI` inequalities $v(R_\pm - N_2(R_\pm)) \le 0$.

**Proof.** (1) If $(u, v) \in H_r$ and $(v, u) \in H_r$, concatenating the walks of lengths $\le r$ gives a closed walk of length $\le 2r$, containing a directed cycle of length $\le 2r$, contradicting `QFree(2r)`. Thus $H_r$ is oriented; $N_2(H_r) = \{w \ne i : (i, w) \notin H_r \wedge \exists j, (i, j) \in H_r \wedge (j, w) \in H_r\} = H_{2r} \setminus H_r$, so `OAI` on $H_r$ gives $v(H_r - (H_{2r} - H_r)) = v(2 H_r - H_{2r}) \le 0$. (2) TT-freeness gives $O_j \subseteq N_2(i)$ along every arc $i \to j$, so $x(N_2(i)) \ge d_j = d$ for **every** $i$, hence $x(B_2^+(i) \setminus \{i\}) \ge 2d$ everywhere. By (1) at $r = 2$, some $i$ has $x(B_4^+(i) \setminus \{i\}) \ge 2 x(B_2^+(i) \setminus \{i\}) \ge 4d$; since $i \notin B_4^+(i) \setminus \{i\}$ (and on `QFree(5)`, $I_i$ is also disjoint), we obtain $x_i + 4d \le 1$ on `QFree(4)` and $x_i + 5d \le 1$ on `QFree(5)`. (3) Vertex-transitivity makes ball sizes independent of $i$, so every step of the dyadic tower applies at the same vertex. (4) Antisymmetry of $R_\pm$ follows immediately from $A \cap A^T = \emptyset$, $A \cap N_2^T = \emptyset$ (`QFree 3`), and $(N_2 \setminus N_2^T) \cap (N_2^T \setminus N_2) = \emptyset$. $\blacksquare$

---

## 4. Exact Diagnosis of the Remaining Closure Gap & Highest-Leverage Paths Forward (`OPEN`)

### 4.1 Why Naive Duals & `OAI`'s $k = 2$ Pruning Do Not Immediately Close `CH(3)` / `CH(q)`

1. **Constructive Duals in $P_+$ or `OAI` Cone (`M1`) & Median Orders (`M2`) Are Ruled Out:**
   - Already on `D21_12v`, **no** $p \in P_+ = \{p : U p \ge 0\}$ satisfies `M_rev_1` dual ($2l \le d + s$, min violation $+0.0263$) or `M_sym_1` dual ($2l \le d + s^{\mathrm{sym}}$, min violation $+0.0208$), and **no** $p$ satisfies $(d \le s) \wedge (2l \le d + s)$ (`50/55` fails). Thus `L16-sym` and `PB(2)` require genuine non-Eulerian dual strategies $p^*$ outside $P_+$.
   - Similarly, weighted median order endpoints $v_1, v_n$ fail `PB(2)` and `L16-sym` on `4/90` random `QFree(3)` graphs (extending `D24`).
2. **Exact Arithmetic & $C_4$-Overlap Barrier Lifting `OAI`'s `Pruning` to `StrictSubsetGrowth(3)` (`L16-T4`):**
   - Look at `L16-T4`: we have **100% reduced** unrestricted `CH(3)` (via `OAI(3)`) and unrestricted all-$q$ `CH(q)` (via `OAI(q)`) to proving **$\neg\mathrm{StrictSubsetGrowth}(k)$ on `QFree(k)`**:
     $$\forall g \in \mathrm{QFree}(k) \text{ with positive indegree},\quad \exists\,\emptyset \ne U \subsetneq V(g):\quad (k - 1)|U| + \Big|\bigcup_{r=2}^k N^r_g(U)\Big| \;\ge\; k\, |N^+_g(U)|.$$
   - In `OAI` ($k = 2$), `StrictSubsetGrowth(2)` ($|U| + |N^2(U)| < 2|N^+(U)|$) has **equal** coefficients `1` on $|U|$ and `1` on $|N^2(U)|$, so passing from $(P, Q) \subset V^2$ to complements $(R, C) = (V^2 \setminus R_2, V^2 \setminus L_2)$ turns `1·|N^2|` into `1·|V^2| - 1·|R|`, matching `1·|P|` on the nose!
   - At $k = 3$, `StrictSubsetGrowth(3)` ($2|U| + |N^2(U) \cup N^3(U)| < 3|N^+(U)|$) has **unequal** coefficients (`2` on $|U|$ vs `1` on $|N^2 \cup N^3|$). Even after upgrading admissibility in $V^2$ to the exact `QFree(3)` conflict relation $\mathrm{Conflict}_3((p, j), (i, s)) \iff \operatorname{dist}(p, i) + \operatorname{dist}(s, j) \le 3$ (whose diagonal-freeness is **equivalent** to `QFree(3)`, and which makes $H(R, C) \subseteq U_2 := V^2 \setminus (L_1 \cup L_2 \cup R_1 \cup R_2)$!), the 2-step complement gain $(|R| + |C| - |P| - |Q|) - (|U_1| + |U_2|)$ exceeds $|P| + |Q| - |L_1| - |R_1| + |(L_2 \setminus L_1) \cup (R_2 \setminus R_1)|$, which can lose up to $|L_2 \cap R_2|$ when $C_4$'s cause $L_2 \setminus L_1$ and $R_2 \setminus R_1$ to overlap completely!
   - Alternatively, in $V^3$ with cyclic pair-diagonals $D_1 = \{(c, b, c)\}, D_2 = \{(a, a, c)\}, D_3 = \{(a, b, b)\}$, triple-overlap freeness $N_1(D_1) \cap N_2(D_2) \cap N_3(D_3) = \emptyset$ is **literally equivalent** to `QFree(3)`, giving $|N_1| + |N_2| + |N_3| + W = 2n^3$ (matching $2$-fold coverage) — closing the $k = 3$ extremal contradiction requires a **3-partite / hypergraph-pruning** or **3-term rank-bound** lemma matching the `(2, 1; 3)` weights!

### 4.2 Concrete Next Moves (Zero Zeno, Native All-`q`)

1. **Formalize `L16-T1`, `L16-T3`, `L16-T4`, `L16-T5` in `Capstone.lean §5.13` (Clean, Zero-Risk Lean Upgrades):**
   - `L16-T5` (`OAI-Pow`: $v(2 H_r - H_{2r}) \le 0$ on `QFree(2r)` + unconditional out-regular TT-free `CH(4)` & regular TT-free `CH(5)` with arbitrary 3/4-step shortcuts!) takes **~80 lines of Lean** directly on top of vendored `OAI` (`P02`)!
   - `L16-T4` (`All-k OAI(k) Reduction`: $\neg\mathrm{OAI}(k) \implies \mathrm{StrictSubsetGrowth}(k)$ on `QFree(k)`) is a **direct ~200-line generalization** of vendored `OAI/Reduction.lean` + `SubsetDeficit.lean` + `TransitiveBlowup.lean`, giving a brand-new, ultra-clean open Goal for unrestricted `CH(3)` and all-$q$ `CH(q)` (`¬ StrictSubsetGrowth(k)` on `QFree(k)`!) where `W06` is already dead!
2. **Two Sharply Focused Pure-Math Closure Strikes (No Overlap, Maximum Leverage):**
   - **Strike A (`OAI(k)` Hypergraph / 3-Partite Pruning for `¬ StrictSubsetGrowth(3)`):** Attack `¬ StrictSubsetGrowth(3)` directly on `QFree(3)` (using the exact cyclic pair-diagonals $D_1, D_2, D_3 \subset V^3$ where $N_1(D_1) \cap N_2(D_2) \cap N_3(D_3) = \emptyset \iff \mathrm{QFree}(3)$, OR a 3-set weighted pruning inequality in $V^2$ that controls the $L_2 \cap R_2$ $C_4$-overlap via `§5.10`'s 4-vector complex `C^•`). Notice `0` `QFree(3)` digraphs satisfy `StrictSubsetGrowth(3)` across all tested graphs, and closing it immediately proves **unrestricted `CH(3)` + weighted-Eulerian `CH(4)`** (and lifts natively to all-$q$)!
   - **Strike B (Front A `L02(q)` Escape-Boundary Multi-Transport Log-Telescoping):** In parallel, `L02(q)` passed 100% of the Colab GPU gate and shares `L16-T1`'s exact all-$q$ shortcut-free KL engine; coupling `L16-T1`'s shell-product KL identity with escape-boundary pruning for transitive triples remains the cleanest analytic route to all-$q$ `CH(q)`.
3. **Update [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md):**
   - Add **`D32` (`CLOSED — DISPROVED`)**: All-$q$ Averaged `Skew-OAI` $\widehat{M}^{(q)}$ for all $q \ge 4$ (`75v`, `48v`, `39v` exact $\mathbb{Q}$).
   - Upgrade **`L16`** from $q = 3$ only to the **Native All-$q$ Triad** (`L16-sym(q)`, `PB(k)` on `QFree(k)`, `OAI(k)` on `QFree(k)`), with `L16-T4`'s exact `StrictSubsetGrowth(k)` reduction and `L16-T5`'s proved `OAI-Pow` closures logged under proved unformalized results.

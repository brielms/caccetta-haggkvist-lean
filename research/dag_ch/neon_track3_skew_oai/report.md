# Track 3 (Unified `Skew-OAI` / `L06`) Report: Complete Rational Disproof of Unsaturated `L06` Across All $t > 0$, Ledger Audit of `D21`, Surviving Exact-`1/3` `OAI` Bridges, and Four New All-`n` Structural Theorems

> ## **OVERALL VERDICT: `CLOSED — DISPROVED` (`L06`: $v((A - N_2) + t(A - A^T)) \le 0$ for ALL $t > 0$, even on prime, domination-free, gap-connected, strongly connected $C_3$-free digraphs!) + `PROVED` (Four New All-$n$ Exact Structural Theorems `T1`–`T4` & Exact Disproof of Large-$t$ Geometric Sullivan) + `CONJECTURED-PROMISING` (Four Unbroken Exact-`1/3` `OAI`-to-`CH(3)` Bridges: Symmetrized `Skew-OAI` $\widetilde{M}_t$, Averaged `Skew-OAI` $\widehat{M}_t$, Sullivan-1/Sullivan-2 Half-Line $t \le -1$, and $C_4$-Covered `M_1`) + `OPEN` (Unrestricted `CH(3)` Remains Unclosed)**
>
> **Critical Ledger Audit Finding:** [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md) kept `L06` ($v(M_t) \le 0$ at $t = 1$) marked `OPEN — ACTIVE (LIVE)` even though `D21` ([`astra_geom_report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_geom_skew_oai/astra_geom_report.md) §§2–3) had **already disproved `L06` for every fixed $t > 0$** (e.g., $n = 21$ weighted $v(M_1) = 1/315$, $n = 60$ unweighted $M_1 \mathbf{1} = \mathbf{1}$). In this report we:
> 1. **Strengthen the disproof of `L06` decisively in exact $\mathbb{Q}$:** we give a **smaller and $2.57\times$ stronger 20-vertex** $C_3$-free counterexample (`L4_m5_20v`, exact $v(M_1) = \mathbf{2/245} \approx +0.008163$), an **80-vertex** counterexample beating $1/60$ (`L4_m20_80v`, $v(M_1) \ge 36061/2000004 \approx +0.018030$), and a **144-vertex** counterexample (`L4_m12_r3_144v`, exact bilateral equalizer $v(M_1) = \mathbf{134303438/130864545567} \approx +0.001026 > 0$) that is simultaneously **$C_3$-free, strongly connected, prime (`IsPrimeDigraph`), gap-connected (`SatD = 1`), in-domination-free, AND out-domination-free** — proving that **no local/domination/primality repair short of $C_4$-coverage or $N_2$-symmetrization/saturation can rescue `L06`**.
> 2. **Audit the entire v5–v7 monster zoo (29 benchmarks + the 1,587-vertex unsaturated `L05` killer `23 × 69`):** every v5–v7 monster passes $M_t \le 0$, including the 1,587v lift ($v(M_1) = -0.273855$, certified by exact integer duals $q^T M < 0$), and we clarify the exact $t \to \pm\infty$ limit (equivalent to Mody's Eulerian Mean `EM`, **not** implied by `OAI`).
> 3. **Isolate the exact surviving exact-`1/3` `OAI`-to-`CH(3)` bridges (zero violations across every test, including all `L06` killers):** Symmetrized `Skew-OAI` $\widetilde{M}_t = (A - (N_2 \vee N_2^T)) + t(A - A^T)$ ($t = 0$ proved by `OAI`, $t = 1 \implies \mathrm{CH}(3)$ in 2 lines!), Averaged `Skew-OAI` $\widehat{M}_t = (A - \frac{1}{2}(N_2 + N_2^T)) + t(A - A^T)$, the negative half-line $t \le -1$ (Sullivan-1 at $t = -1$, Sullivan-2 at $t = -2 \implies \mathrm{CH}(3)$ in 2 lines!), and $C_4$-covered $C_3$-free $M_1$. We also **disprove large-$t$ Geometric Sullivan** ($l_i^t s_i^{\mathrm{rev}} \ge d_i^{1+t}$) in exact integer arithmetic at $t = 2500$ on the 28-vertex balanced graph.
> 4. **Prove four new all-$n$ structural theorems (`T1`–`T4`):** (T1) unified transitive-triple-free KL closure for all of Sullivan-1/2, $\widehat{M}_t$, and $\widetilde{M}_t$; (T2) complete weighted median-order tournament closure (closing the unweighted-only gap of [`neon_ch3_proof/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/report.md) Thm 3B and proving weighted `M_avg_0`, $\widetilde{M}_t$, Sullivan-1, and Sullivan-2 on all weighted tournaments); (T3) the **exact shrunk $\mathcal{N}_2$-codomain 4-vector Gap Complex** + exact bilateral equalizer quadratic identity pinpointing the exact skew-asymmetry term $p^T(N_2 - N_2^T)x = -8/315$ that lets `D21_21v` evade the complex while vanishing identically for $\widehat{M}_1$ and $\widetilde{M}_1$; and (T4) the **exact single-arc inverse floor $2\Pi_{vu} \ge \delta$** for minimal $C_3$-free counterexamples to Sullivan-2 ($M_1^{\mathrm{rev}}$).
>
> Every exact rational certificate, arbitrary-precision integer proof, dual-prime rank check ($\mathbb{F}_{1000000007}$ and $\mathbb{F}_{1000000009}$), and monster-zoo LP check is reproduced deterministically with exit code `0` and zero warnings by [`verify_track3_skew_oai.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_track3_skew_oai/verify_track3_skew_oai.py).

---

## 1. Honest Status Ledger & Complete Sign Map of $M_t(D)$

For any finite loopless oriented graph $D = (V, A)$, write $O_i, I_i, S_i = N^{++}(i), S_i^{\mathrm{rev}} = N^{--}(i), G_i$ for out-neighbors, in-neighbors, strict second out-neighbors ($N_2$), strict second in-neighbors ($N_2^T$), and gaps ($G = J - I - A - A^T$). Write $N_2^{\mathrm{sym}} := N_2 \vee N_2^T$, $N := \frac{1}{2}(N_2 + N_2^T)$, $U := A - A^T$, and $v(M) := \max_{x \in \Delta_n} \min_i (M x)_i$.

### 1.1 Complete Sign Classification of the 1-Parameter Family $M_t(D) = (A - N_2) + t(A - A^T)$

| Regime of $t \in \mathbb{R}$ | Game Matrix $M_t(D)$ | Status | Exact Witness / Mechanism |
|---|---|---|---|
| **$t \in (0, +\infty)$** (incl. **`L06`** at $t = 1$) | $(1 + t)A - t A^T - N_2$ | **`CLOSED — DISPROVED`** | `D21` (all $t > 0$; 21v `1/315`, 60v `1/60`) + **NEW** 20v `L4_m5_20v` (`2/245`), 80v (`> 0.01803`), and **144v prime + domination-free + `SatD = 1` + SC + $C_3$-free** (`134303438/130864545567`) |
| **$t = 0$** | $A - N_2$ | **`PROVED`** | Weighted Seymour's Second Neighborhood Theorem (vendored OpenAI `OAI` in Lean 4) |
| **$t \in (-1, 0)$** | $(1 + t)A - t A^T - N_2$ | **`CLOSED — DISPROVED`** | Single arc $0 \to 1$: exact $v(M_t) = -t(1+t) > 0$ (at $t = -1/2$: $v = 1/4$) |
| **$t = -1$** (Sullivan-1) | $A^T - N_2$ | **`CONJECTURED-PROMISING` (OPEN)** | 0 violations across all v5–v7 monsters, 1,587v, `L06` killers, layered double-dead, and SA; proved on TT-free (`T1`) and all weighted tournaments (`T2`) |
| **$t = -2$** (Sullivan-2 $\implies \mathrm{CH}(3)$) | $2A^T - A - N_2$ ($\equiv M_1^{\mathrm{rev}}(D^{\mathrm{op}})$) | **`CONJECTURED-PROMISING` (OPEN)** | Implies unrestricted `CH(3)` in 2 lines; 0 violations everywhere; proved on TT-free (`T1`) and all weighted tournaments (`T2`); single-arc floor $2\Pi_{vu} \ge \delta$ (`T4`) |
| **$t \in (-\infty, -1]$** (Negative Half-Line) | $(A - N_2^T) + s(A - A^T)$ ($s = -1-t \ge 0$, on $D^{\mathrm{op}}$) | **`CONJECTURED-PROMISING` (OPEN)** | Arithmetic form has 0 violations across all tests; **large-$t$ geometric form** ($l^s s^{\mathrm{rev}} \ge d^{1+s}$) is **`CLOSED — DISPROVED`** at $s = 2500$ on 28v balanced graph (§4) |
| **$t \to \pm\infty$** | $\lim_{t \to \pm\infty} v(M_t)$ | **`OPEN`** (equiv. Mody `EM`) | **NOT** implied by `OAI` (§3.2); equals $\max_{y \in P_\pm} \min_{z \in P_\pm} z^T(A - N_2)y$, whose universal nonpositivity is equivalent to Mody's Eulerian Mean Conjecture (`EM`) |

### 1.2 Summary Ledger of New Results in This Report

| ID | Result / Finding | Status | Exact Verification in [`verify_track3_skew_oai.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_track3_skew_oai/verify_track3_skew_oai.py) |
|---|---|---|---|
| **D30 (closes `L06`)** | Complete disproof of `L06` ($v(M_t) \le 0$, $\forall t > 0$), including **new 20v `2/245`**, **new 80v `> 0.01803`**, and **new 144v prime + in/out-domination-free + `SatD = 1` + SC + $C_3$-free** witness (`134303438/130864545567`) | **`CLOSED — DISPROVED`** | Section 1 (`Fraction` exact equalizers + full 144×144 predicates) |
| **D31** | Disproof of large-$t$ **Geometric Sullivan** ($l_i^t s_i^{\mathrm{rev}} \ge d_i^{1+t}$) on the 28-vertex balanced $C_3$-free graph | **`CLOSED — DISPROVED`** | Section 3 (exact arbitrary-precision integer check at $t = 2500$ on all 28 vertices) |
| **A1** | Complete v5–v7 Monster Zoo Audit (29 benchmarks + **1,587v unsaturated `L05` killer `23×69`**) | **`PROVED`** (finite audit) | Section 2 (exact $\mathbb{Z}/69$ orbit quotient + exact integer duals $q^T M < 0$) |
| **T1** | **Unified Transitive-Triple-Free KL Closure:** $v(M_t) \le 0$ ($\forall t \le -1$), $v(\widehat{M}_t) \le 0$ ($\forall t \ge 0$), $v(\widetilde{M}_t) \le 0$ ($\forall t \ge 0$) — both geometric and arithmetic, triangles allowed | **`PROVED`** | Proof (§5.1) + Section 4 (`20/20` incl. $C_3$-containing $C_7^{1,3}$) |
| **T2** | **Weighted Median-Order Complete Tournament Closure:** last vertex $v_n$ is simultaneously in-king ($N^{--} = O$), $l \ge d$, and weighted Seymour ($N^{++} \ge d$); closes **weighted** $M_t$ ($t \ge 0$ and $t \le -1$), `M_avg_0`, $\widehat{M}_t$, $\widetilde{M}_t$ on all weighted tournaments | **`PROVED`** | Complete 8-line self-contained proof (§5.2) + Section 4 (`165/165` exact weighted median orders) |
| **T3** | **Shrunk $\mathcal{N}_2$-Codomain 4-Vector Gap Complex & Exact Unsaturated Bilateral Quadratic Identities:** `C^•` lands strictly in $\operatorname{Mat}(N_2; a, d) \oplus \operatorname{Mat}(N_2^T; b, c)$; explains why `D21_21v` evades `C^•` via $p^T(N_2 - N_2^T)x = -8/315$ while $\widehat{M}_1, \widetilde{M}_1$ cancel skew asymmetry identically | **`PROVED`** | Proof (§5.3) + Section 4 (exact over $\mathbb{F}_{1000000007}$, $\mathbb{F}_{1000000009}$, and $\mathbb{Q}$) |
| **T4** | **Sullivan-2 Single-Arc Inverse Floor:** at any vertex- and arc-minimal $C_3$-free CE to $M_1^{\mathrm{rev}} = 2A - A^T - N_2^T$, every single arc $u \to v$ satisfies $L_e[u, \cdot] = 2 e_v^T$, $L_e[w, \cdot] \le 0$ ($\forall w \ne u$), forcing **$2\Pi_{vu} \ge \delta$** (weighted) and **$m(u) \in \{1, 2\}$** (unweighted) | **`PROVED`** | Proof (§5.4) + Section 4 (`174/174` arcs + $C_4, C_5$ non-vacuous $\Pi \ge 0$ controls) |
| **S1–S4** | Four surviving exact-`1/3` unsaturated bridges: $\widetilde{M}_t$ (`L06-sym`), $\widehat{M}_t$ (`L06-avg`), Sullivan-2 ($M_{-2}$), and $C_4$-covered $C_3$-free $M_1$ | **`CONJECTURED-PROMISING` / `OPEN`** | Section 5 (`0` violations across all v5–v7 monsters, `L06` killers, layered double-dead, $C_4$-covered layered, and random/SA sweeps) |

---

## 2. Phase 1 (`CLOSED — DISPROVED`): Complete Rational Disproof of `L06` & Failure of Domination-Free / Prime Repairs

### 2.1 Audit of `D21` (`astra_geom_report.md` §§2–3)

In [`astra_geom_report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_geom_skew_oai/astra_geom_report.md) §2, for every fixed $t > 0$ and integer $k > t$, the $3(3k+1)$-vertex strongly connected $C_3$-free digraph $D_{k, 3k+1}$ ($h = 3k+1$ cyclic layers of $E \to F \to L$, complete forward joins at offsets $1, \dots, k$ omitting $E \to L$) achieves $(M_t x)_i > 0$ on every vertex:
- At $t = 1/2$ ($k = 1, h = 4$, $n = 12$): exact bilateral equalizer value **$v(M_{1/2}) = \frac{1}{172} \approx +0.005814 > 0$** (while $v(M_1) = 0$).
- At $t = 1$ ($k = 2, h = 7$, $n = 21$): with weights $(13, 25, 7)$ repeated across 7 layers, exact bilateral equalizer value **$v(M_1) = \frac{1}{315} \approx +0.003175 > 0$**.
- At $t = 1$ unweighted ($n = 60$, 4 cyclic layers of 15 vertices with monotone deletions, §3 of `astra_geom_report.md`): exact **$M_1 \mathbf{1} = \mathbf{1}$**, so **$v(M_1) \ge \frac{1}{60} \approx +0.016667 > 0$**.

All three $C_3$-free `D21` graphs are already strongly connected, prime (`IsPrimeDigraph`), and gap-connected (`SatD = 1`), **but** all three fail $C_4$-coverage (`C4c = 0`) and have massive in-domination and out-domination (`dom = (4,4), (7,7), (180,60)` respectively).

### 2.2 New Tighter & Stronger $C_3$-Free Counterexamples (`L4_m5_20v` and `L4_m20_80v`)

Consider the 4-layer monotone family $L_4(m; d_i, d_e)$ on $4m$ vertices $(a, u) \in (\mathbb{Z}/4) \times \{0, \dots, m-1\}$ with:
- intra-layer arcs $(a, u) \to (a, v)$ whenever $0 < v - u \le d_i$,
- inter-layer arcs $(a, u) \to (a + 1, v)$ whenever $v - u \le d_e$.

Every $L_4(m; d_i, d_e)$ is automatically $C_3$-free (no closed walk of length $\le 3$ wraps around $\mathbb{Z}/4$, and each layer is acyclic).

1. **Exact 20-vertex witness `L4_m5_20v` $= L_4(5; 2, 2)$:**
   Strongly connected, prime, gap-connected (`SatD = 1`), $C_3$-free. Its exact rational bilateral equalizers of $M_1 = 2A - A^T - N_2$ are
   $$x \;=\; \frac{1}{980}\big(64,\, 46,\, 76,\, 26,\, 33\big)^{\otimes 4} > 0, \qquad p \;=\; \frac{1}{980}\big(33,\, 26,\, 76,\, 46,\, 64\big)^{\otimes 4} > 0,$$
   satisfying
   $$M_1 x \;=\; M_1^T p \;=\; \frac{2}{245}\mathbf{1} \quad\Longrightarrow\quad \boxed{v\big(M_1(L_4(5; 2, 2))\big) \;=\; \frac{2}{245} \;\approx\; +0.00816327 \;>\; 0.}$$
   This is strictly smaller ($20 < 21$) and **$2.57\times$ stronger** than `D21_21v` ($1/315$).

2. **Exact 80-vertex high-margin witness `L4_m20_80v` $= L_4(20; 13, 9)$:**
   Verified in exact rational arithmetic via a positive integer witness $w \in \mathbb{Z}_{>0}^{20}$ repeated over the 4 layers:
   $$v\big(M_1(L_4(20; 13, 9))\big) \;\ge\; \frac{36061}{2000004} \;\approx\; +0.018030 \;>\; \frac{1}{60}.$$

### 2.3 `PROVED` — Theorem D30 (Domination-Free + Prime + Gap-Connected + Strongly Connected $C_3$-Free Disproof of `L06`)

> **Theorem D30.** There exists an explicit 144-vertex oriented digraph $D_{144}$ (`L4_m12_r3_144v`) that is simultaneously:
> 1. triangle-free (`is_c3_free = True`),
> 2. strongly connected (`is_strongly_connected = True`),
> 3. prime (`is_prime = True`, zero nontrivial modules),
> 4. **in-domination-free** ($\forall u \ne v,\, I_u \not\subseteq I_v$) and **out-domination-free** ($\forall u \ne v,\, O_u \not\subseteq O_v$),
> 5. gap-connected (`SatD = 1`, `gap_components = 1`),
>
> yet violates `L06` strictly:
> $$\boxed{v\big(M_1(D_{144})\big) \;=\; \frac{134303438}{130864545567} \;\approx\; +0.00102628 \;>\; 0.}$$

**Construction & Proof.** Start with $L_4(12; 8, 5)$ (48 vertices, $v(M_1) \approx +0.014633$). Replace each vertex $(a, i)$ by $r = 3$ independent copies $(a, i, k)$ ($k \in \mathbb{Z}/3$, total $n = 144$), replacing every arc by a complete directed join, and **delete only the diagonal inter-layer matching**
$$(a, i, k) \;\not\to\; (a + 1, i, k) \qquad \forall a \in \mathbb{Z}/4,\; i \in \{0, \dots, 11\},\; k \in \mathbb{Z}/3.$$
- **Why every twin, in-domination, and out-domination dies simultaneously:**
  - Within the same block $(a, i)$, clone $k$ uniquely omits $(a + 1, i, k)$ in its out-set and $(a - 1, i, k)$ in its in-set.
  - Between distinct positions $i < j$ in the same layer $a$: in $L_4(12; 8, 5)$, $(a, j, k)$ beats **all** of $(a + 1, i, \cdot)$ (since $i - j < 0 \le 5$), while $(a, i, k)$ misses $(a + 1, i, k)$, so $O(a, j, k) \not\subseteq O(a, i, k')$; symmetrically $(a, i, k)$ receives from **all** of $(a - 1, j, \cdot)$, while $(a, j, k)$ misses $(a - 1, j, k)$, so $I(a, i, k) \not\subseteq I(a, j, k')$. All opposite inclusions already fail in $L_4(12; 8, 5)$ via intra-layer or inter-layer step differences.
- **Exact rational positivity:** Under the $\mathbb{Z}/4 \times \mathbb{Z}/3$-invariant integer weight vector
  $$w \;=\; (102,\, 154,\, 115,\, 98,\, 67,\, 75,\, 99,\, 45,\, 38,\, 70,\, 74,\, 62) \quad (\textstyle\sum w = 999)$$
  repeated identically on all $4 \times 3 = 12$ orbits, direct exact matrix multiplication on all 144 vertices verifies $(M_1 w)_u \ge 8 > 0$ on every single row $u \in \{0, \dots, 143\}$, giving $v(M_1) \ge \frac{8}{12 \cdot 999} = \frac{2}{2997} > 0$. Solving the exact $12 \times 12$ $\mathbb{Z}/4 \times \mathbb{Z}/3$ orbit quotient system $M_q x_q = M_q^T p_q = \delta \mathbf{1}$ over $\mathbb{Q}$ yields strictly positive bilateral equalizers $x_q, p_q > 0$ and exact game value $v(M_1(D_{144})) = 134303438/130864545567 > 0$. $\blacksquare$

---

## 3. Phase 1 Monster-Zoo Audit (`PROVED` Finite Check) & Exact $t \to \pm\infty$ Clarification

### 3.1 Complete v5–v7 Monster Zoo & 1,587-Vertex Unsaturated `L05` Killer

We evaluated $M_t$ ($t \in \{0, 1/2, 1, 2, 5, 100\}$), $\widetilde{M}_1$, $\widehat{M}_1$, $\widehat{M}_0$, Sullivan-1 ($M_{-1}$), and Sullivan-2 ($M_{-2}$) across all **29** v5–v7 benchmark digraphs (`C7_sep3_15v`, `C7_r3..10`, `C10_5pair_28v`, `L04_35v_rising`, `L04_29v_rising`, `C7_2xC8_21v`, `C7_twin_8v`, `C40_twin_41v`, `disc6`, `End13`, `v7_rising_m2,4,6`, `prime_0..6`, `S1_top0_n11`, `L05_23v_base`) **plus** the full **1,587-vertex unsaturated `L05` killer (`23 × 69`)** from [`astra_datg_v7_lab.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_datg_v7_push/astra_datg_v7_lab.py).

For the 1,587-vertex lift, the cyclic shift $(i, a) \mapsto (i, a + 1 \bmod 69)$ is an automorphism of $D_{1587}$. By concavity of $x \mapsto \min_u (M x)_u$ and linearity of $M$, averaging any optimal strategy over the 69 shifts preserves optimality, so the 1,587×1,587 game value equals **exactly** the 23×23 orbit-quotient game value. Every reported sign below is backed by an independently verified exact integer dual vector $q \in \mathbb{Z}_{\ge 0}^{23} \setminus \{0\}$ with $q^T M_{\text{int}} < 0$ entrywise:

| Benchmark | $n$ | Sat? | Prm? | C4c? | `v(M_1)` | `v(M_{0.5})` | `v(M_{100})` | `v(M_sym_1)` | `v(M_avg_1)` | `v(S1)` | `v(S2)` |
|---|---:|:---:|:---:|:---:|---:|---:|---:|---:|---:|---:|---:|
| **`L05` 1,587v lift (`23×69`)** | 1587 | No | Yes | No | `-0.273855` | `-0.276816` | `-0.297062` | `-0.399805` | `-0.256433` | `-0.284572` | `-0.265676` |
| `L05_23v_base` | 23 | No | Yes | No | `-0.256250` | `-0.254880` | `-0.239100` | `-0.363770` | `-0.236220` | `-0.259970` | `-0.242850` |
| `L04_35v_rising` | 35 | Yes | Yes | Yes | `-0.064840` | `-0.064850` | `-0.064570` | `-0.064840` | `-0.064840` | `-0.071090` | `-0.064840` |
| `L04_29v_rising` | 29 | Yes | Yes | Yes | `-0.036050` | `-0.035840` | `-0.039850` | `-0.036050` | `-0.036050` | `-0.034630` | `-0.036050` |
| `C7_sep3_15v` | 15 | Yes | Yes | Yes | `-0.069640` | `-0.056940` | `-0.249550` | `-0.069640` | `-0.069640` | `-0.048490` | `-0.069640` |
| `C10_5pair_28v` | 28 | Yes | Yes | Yes | `-0.117830` | `-0.085470` | `-0.320000` | `-0.117830` | `-0.117830` | `-0.066030` | `-0.117830` |
| `End13` | 13 | Yes | Yes | Yes | `-0.150390` | `-0.155160` | `-0.145160` | `-0.150390` | `-0.150390` | `-0.160190` | `-0.150390` |
| `prime_0`..`prime_6`, `S1_top0_n11` | 8–12 | Yes | Yes | Yes | $\le -0.00736$ | $\le -0.00629$ | $\le -0.00091$ | $\le -0.00736$ | $\le -0.00736$ | $\le -0.00743$ | $\le -0.00736$ |
| `C7_twin_8v`, `C40_twin_41v`, `disc6` | 6–41 | Mixed | Mixed | Mixed | `0.000000` | `0.000000` | `0.000000` | `0.000000` | `0.000000` | `0.000000` | `0.000000` |
| **`D21_12v`** | 12 | No | Yes | No | `0.000000` | **`+1/172`** | `-0.027050` | `-0.142860` | `-0.050000` | `0.000000` | `-0.100000` |
| **`D21_21v`** | 21 | No | Yes | No | **`+1/315`** | `+0.005640` | `-0.008600` | `-0.100000` | `-0.020200` | `0.000000` | `-0.081630` |
| **`D21_60v`** | 60 | No | Yes | No | **`>= +1/60`** | `+0.022120` | `-0.013690` | `-0.142860` | `-0.055560` | `0.000000` | `-0.100000` |
| **`L4_m5_20v` (NEW)** | 20 | No | Yes | No | **`+2/245`** | `+0.011060` | `-0.006820` | `-0.068000` | `-0.025000` | `0.000000` | `-0.080000` |
| **`L4_m12_r3_144v` (NEW, `dom=0`)** | 144 | No | Yes | No | **`+0.001026`** | `+0.003854` | `-0.005212` | `-0.064232` | `-0.022036` | `0.000000` | `-0.059624` |

*(Remark: Notice that ALL five `L06` killers pass $\widetilde{M}_1$, $\widehat{M}_1$, $\widehat{M}_0$, Sullivan-1, and Sullivan-2 with comfortable margins!)*

### 3.2 `PROVED` — Exact $t \to \pm\infty$ Clarification (Why `OAI` Does **Not** Imply the $t \to \infty$ Limit!)

A natural question is whether $\lim_{t \to +\infty} v((A - N_2) + t U) \le 0$ already follows from `OAI` ($v(A - N_2) \le 0$) on Eulerian distributions $U x = 0$. **No — it does NOT!** By [`astra_skew_oai_report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/astra_skew_oai/astra_skew_oai_report.md) §§5.2–5.3:
$$L_\sigma(D) \;:=\; \lim_{T \to +\infty} v\big((A - N_2) + \sigma T U\big) \;=\; \max_{y \in P_\sigma} \min_{z \in P_\sigma} z^T (A - N_2) y, \qquad P_\sigma := \{y \in \Delta_n : \sigma U y \ge 0\}.$$
- At $t = 0$, `OAI` only gives $\min_{z \in \Delta_n} z^T (A - N_2) y = \min_{i \in V} ((A - N_2) y)_i \le 0$, allowing the minimizing row player $z$ to sit on a **single vertex** $e_i \notin P_\sigma$.
- As $T \to \infty$, the row player $z$ is **also** restricted to $P_\sigma$ (so $U z = 0$ on $\operatorname{supp}(z)$). Testing $z = y \in P_\sigma$ bounds $L_\sigma(D)$ above by $y^T(A - N_2)y$, which is **Mody's Eulerian Mean Conjecture (`EM`: $|N_2| \ge |A|$ on Eulerian oriented graphs)** — strictly stronger than `OAI`! In fact $\sup_D L_\sigma(D) = \sup_{\text{Eulerian } D} (|A| - |N_2|)/|V|^2$ identically (with either sign $\sigma = \pm 1$).

---

## 4. Exact Rational Disproof of Large-$t$ Geometric Sullivan (`D31`) & Surviving Bridges (`S1`–`S4`)

### 4.1 `CLOSED — DISPROVED` — Large-$t$ Geometric Sullivan Fails on the 28-Vertex Balanced Graph

Consider the 28-vertex strongly connected $C_3$-free digraph $D_{28} = L_4(7; 3, 3)$ (from `astra_geom_report.md` §6: 4 layers of 7 transitive positions, omitting both intra- and inter-layer arcs with $j - i > 3$). At uniform weights $\mathbf{1}$, $D_{28}$ is Eulerian and self-converse with exact orbit counts:
$$d = l = (7, 8, 9, 10, 9, 8, 7), \qquad s = (13, 11, 9, 7, 7, 7, 7), \qquad s^{\mathrm{rev}} = (7, 7, 7, 7, 9, 11, 13), \qquad s^{\mathrm{sym}} = (13, 11, 9, 7, 9, 11, 13).$$
By self-converseness, $\prod_i (s_i^{\mathrm{rev}})^{d_i} = \prod_i s_i^{d_i} < \prod_i d_i^{d_i}$ (exact integer inequality $13^7 \cdot 11^8 \cdot 7^{34} < 7^{14} \cdot 8^{16} \cdot 9^9 \cdot 10^{10}$), so $\bar{c} = \frac{1}{7}\sum_i d_i \log(s_i^{\mathrm{rev}}/d_i) \approx -0.00227516 < 0$. Solving $U z = c - \bar{c}\mathbf{1}$ (possible since $\ker U = \operatorname{span}(\mathbf{1})$) and taking $y = \mathbf{1} + z/t$ makes $\log\big(l_i^t s_i^{\mathrm{rev}} / d_i^{1+t}\big) = \bar{c}/d_i + O(1/t) < 0$ simultaneously on all 28 vertices for all sufficiently large $t$. Explicitly, at $t = 2500$, the positive integer orbit weights
$$y \;=\; (10003679,\, 10007916,\, 10000819,\, 9989430,\, 10003661,\, 10001980,\, 9992515)$$
satisfy the exact arbitrary-precision integer inequality
$$l_i^{2500} \, s_i^{\mathrm{rev}} \;<\; d_i^{2501} \qquad \text{for ALL } i \in \{0, \dots, 6\} \text{ (all 28 vertices)!}$$
Meanwhile, on the **exact same** 28-vertex graph:
- **Arithmetic Sullivan** $M_t^{\mathrm{rev}}$ remains strictly negative ($v(M_1^{\mathrm{rev}}) = -1/10$, $v(M_{2500}^{\mathrm{rev}}) < -0.012$), and
- **Symmetrized `N_2`** satisfies $\prod_i (s_i^{\mathrm{sym}})^{d_i} > 26000 \prod_i d_i^{d_i}$, completely immune to this balanced-perturbation mechanism!

### 4.2 The Four Unbroken Exact-`1/3` `OAI`-to-`CH(3)` Bridges (`CONJECTURED-PROMISING` / `OPEN`)

Across **all** v5–v7 monsters, the 1,587v `L05` killer, **all** `L06` killers (`D21_12v`, `D21_21v`, `D21_60v`, `L4_m5_20v`, `L4_m20_80v`, `L4_m12_r3_144v`), large monotone double-dead layered graphs (up to $m = 20$, $n = 80$, both $C_3$-free and with triangles), multi-offset SA, and unconstrained oriented/TF SA, **zero violations** occurred for four sharper bridges — each of which implies **unrestricted `CH(3)` in 2 lines**:

1. **(`S-I`) Symmetrized `Skew-OAI` ($\widetilde{M}_t$, `L06-sym`):**
   $$\widetilde{M}_t(D) \;:=\; \big(A - (N_2 \vee N_2^T)\big) + t(A - A^T), \qquad t \ge 0.$$
   - **$t = 0$:** $\widetilde{M}_0 \le A - N_2$, so **$v(\widetilde{M}_0) \le 0$ is ALREADY PROVED via vendored `OAI`!**
   - **$t = 1$:** On any $C_3$-free digraph, $N_2 \vee N_2^T \le G$ (since $G = G^T$), so $\widetilde{M}_1 \ge 2A - A^T - G = I + 3A - J$, hence **$v(\widetilde{M}_1) \le 0 \implies$ unrestricted `CH(3)` in 2 lines!**
   - Even **Geometric $\widetilde{M}_1$** ($l_i s_i^{\mathrm{sym}} \ge d_i^2$) had **0 violations** across all tests (and equals Track 2's `L02` on saturated graphs and whenever $N_2 \vee N_2^T = G$, i.e. no double-dead gaps).

2. **(`S-II`) Averaged `Skew-OAI` ($\widehat{M}_t$, `L06-avg`):**
   $$\widehat{M}_t(D) \;:=\; \big(A - \tfrac{1}{2}(N_2 + N_2^T)\big) + t(A - A^T), \qquad t \ge 0.$$
   - **0 violations** even at **$t = 0$** (`M_avg_0`: $v(A - \frac{1}{2}(N_2 + N_2^T)) \le 0$, proved below for all TT-free digraphs and all weighted tournaments!) and at $t = 1$ ($\implies \mathrm{CH}(3)$ in 2 lines).

3. **(`S-III`) Negative Half-Line / Sullivan Family ($t \le -1$, equivalently $M_s^{\mathrm{rev}} = (A - N_2^T) + s(A - A^T)$ for $s \ge 0$ on $D^{\mathrm{op}}$):**
   - $s = 0$ ($t = -1$): **Sullivan-1** ($v(A^T - N_2) \le 0$, open since 2006).
   - $s = 1$ ($t = -2$): **Sullivan-2** ($v(2A^T - A - N_2) \le 0$, implies unrestricted `CH(3)` in 2 lines!).
   - **Structural reason `D21` cannot kill `S-I`, `S-II`, `S-III`:** In `D21`, omitting $E \to L$ while keeping $E \to F \to L$ lowers $l_L$ by $a$ (helping $L$ by $+a$) while creating $(E, L) \in N_2$ (hurting $E$ by $-b$, absorbed by $E \to F$). Under $N_2^T$ (Sullivan-2) or $N_2 \vee N_2^T$ ($\widetilde{M}_1$), the exact same 2-path $E \to F \to L$ puts $(L, E) \in N_2^T$, penalizing $L$ by $-a$ and cancelling $+a - a = 0$ identically!

4. **(`S-IV`) $C_4$-Covered `L06` ($v(2A - A^T - N_2) \le 0$ restricted to $C_4$-covered $C_3$-free digraphs):**
   - **0 violations** across all $C_4$-covered layered graphs ($I_0 \in \{C_4, C_7^{1,2}, C_8^{1,3}, \text{prime}_4, \text{prime}_6, \text{C4\_10}, \text{SAT14}, \text{End13}, \text{C4\_17}\}$), all $I_0 = 0$ multi-step $C_{3k+1}^{1..k}$ sweeps, and direct $C_4$-covered SA. Adding any legal jump arc to put `L4_m5`'s intra-layer arcs on a $C_4$ simultaneously creates 2-paths saturating $L$'s missing gaps and collapses $v(M_1)$ below $0$.

---

## 5. Phase 2 (`PROVED`): Four New All-`n` Structural Theorems Bridging `OAI`, Median Orders, and the 4-Vector Gap Complex

### 5.1 `PROVED` — Theorem T1 (Complete Transitive-Triple-Free Closure of Sullivan-1/2, $\widehat{M}_t$, and $\widetilde{M}_t$)

> **Theorem T1.** Let $D = (V, A)$ be any finite oriented graph with **no transitive triple** ($a \to b \to c \implies a \not\to c$; arbitrary directed triangles permitted!), and let $x \in \Delta_n$ be any probability law. Then for **every** $t \ge 0$ and **every** $\alpha \in [0, 1]$, there exists $i \in \operatorname{supp}(x)$ such that:
> $$d_i^{1+t} \;\le\; l_i^t \, s_i^{\alpha} \, (s_i^{\mathrm{rev}})^{1-\alpha} \qquad\text{and}\qquad (1 + t)\, d_i \;\le\; t\, l_i + \alpha\, s_i + (1 - \alpha)\, s_i^{\mathrm{rev}} \;\le\; t\, l_i + s_i^{\mathrm{sym}}.$$
> In particular, every transitive-triple-free oriented graph satisfies **Weighted Sullivan-1** ($t = 0, \alpha = 0$), **Weighted Sullivan-2** ($t = 1, \alpha = 0$), the **entire negative half-line** $v(M_\tau) \le 0$ ($\forall \tau \le -1$), **Weighted Averaged `Skew-OAI`** $v(\widehat{M}_t) \le 0$ ($\forall t \ge 0$, including `M_avg_0`), and **Weighted Symmetrized `Skew-OAI`** $v(\widetilde{M}_t) \le 0$ ($\forall t \ge 0$).

**Proof.** Restrict to $\operatorname{supp}(x)$ and then to a minimal out-closed nonempty subset $S \subseteq \operatorname{supp}(x)$ (a terminal strongly connected component), renormalizing $x$ on $S$. Every $i \in S$ has unchanged $d_i$ and weakly shrunk $l_i, s_i, s_i^{\mathrm{rev}}$. If $|S| = 1$, $d_i = 0$ and the result is trivial. Otherwise $|S| \ge 2$ and $D[S]$ is strongly connected, so $d_i, l_i, s_i, s_i^{\mathrm{rev}} > 0$ on $S$. Let $P_{ij} := A_{ij} x_j / d_i$ and let $\pi > 0$ be its stationary distribution on $S$. Define $R_{ji} := \pi_i P_{ij} / \pi_j$ and $Q_{ji} := A_{ij} x_i / l_j$. As in `Capstone.lean §5.8` (`P09`), expanding $D_j := \sum_{i \to j} R_{ji} \log(R_{ji}/Q_{ji}) \ge 0$ cancels $\log(\pi_i/x_i)$ in stationary average and yields $\sum_i \pi_i \log(l_i/d_i) = \sum_j \pi_j D_j \ge 0$.

Now use the absence of transitive triples in **both** directions along every arc $i \to j$ of $D[S]$:
- Forward: every $k \in O_j$ has $i \to j \to k$ and $i \not\to k$ ($k \ne i$ by orientation), so $O_j \subseteq S_i \implies s_i \ge d_j$.
- Backward: every $a \in I_i$ has $a \to i \to j$ and $a \not\to j$ ($a \ne j$ by orientation), so $I_i \subseteq S_j^{\mathrm{rev}} \implies s_j^{\mathrm{rev}} \ge l_i$.

Using stationarity $\sum_i \pi_i P_{ij} = \pi_j$ and $\sum_j P_{ij} = 1$, we obtain **three simultaneously nonnegative averages under the exact same stationary law $\pi$**:
$$\text{(I)}\;\;\sum_i \pi_i \log\frac{l_i}{d_i} = \sum_j \pi_j D_j \ge 0, \qquad \text{(II)}\;\;\sum_i \pi_i \log\frac{s_i}{d_i} = \sum_{i \to j} \pi_i P_{ij} \log\frac{s_i}{d_j} \ge 0, \qquad \text{(III)}\;\;\sum_i \pi_i \log\frac{s_i^{\mathrm{rev}}}{l_i} = \sum_{i \to j} \pi_i P_{ij} \log\frac{s_j^{\mathrm{rev}}}{l_i} \ge 0.$$
Taking the nonnegative linear combination $(t + 1 - \alpha)\cdot\text{(I)} + \alpha\cdot\text{(II)} + (1 - \alpha)\cdot\text{(III)}$ yields the exact identity (holding on any strongly connected graph even *with* transitive triples!):
$$\boxed{\sum_i \pi_i \log\frac{l_i^t \, s_i^{\alpha} \, (s_i^{\mathrm{rev}})^{1-\alpha}}{d_i^{1+t}} \;=\; (t + 1 - \alpha)\sum_j \pi_j D_j \;+\; \alpha \sum_{i \to j} \pi_i P_{ij} \log\frac{s_i}{d_j} \;+\; (1 - \alpha)\sum_{i \to j} \pi_i P_{ij} \log\frac{s_j^{\mathrm{rev}}}{l_i}.}$$
On a transitive-triple-free graph every term on the right is $\ge 0$, so some $i \in S$ has $l_i^t s_i^{\alpha} (s_i^{\mathrm{rev}})^{1-\alpha} \ge d_i^{1+t}$. Weighted AM–GM ($\log z \le z - 1$) gives $(1+t)d_i \le t l_i + \alpha s_i + (1-\alpha) s_i^{\mathrm{rev}} \le t l_i + s_i^{\mathrm{sym}}$. $\blacksquare$

*(Note: Setting $\alpha = 0$ reveals that Sullivan-1/2 enjoys a strictly larger KL divergence bonus $(1 + t)\sum \pi_j D_j$ — double the bonus of `L06` at $t = 1$, and strictly positive $+1 \cdot \sum \pi_j D_j$ already at $t = 0$!)*

---

### 5.2 `PROVED` — Theorem T2 (Weighted Median-Order Complete Tournament Closure)

> **Theorem T2.** Let $(T, x)$ be any finite **weighted tournament** ($x \ge 0$, $\sum_i x_i = 1$). Restrict $T$ to $W = \operatorname{supp}(x)$ ($|W| = m \ge 1$) and let $(v_1, \dots, v_m)$ be a **weighted median order** of $(T[W], x)$ (minimizing $\sum_{a < b,\, v_b \to v_a} x_{v_b} x_{v_a}$). Then:
> 1. **Last vertex $v_m$ simultaneously satisfies:**
>    $$x(I(v_m)) \;\ge\; x(O(v_m)), \qquad x(N^{--}(v_m)) \;=\; x(O(v_m)) \;\text{ (in-king)}, \qquad x(N^{++}(v_m)) \;\ge\; x(O(v_m)) \;\text{ (weighted Seymour)}.$$
> 2. **First vertex $v_1$ dually satisfies:**
>    $$x(O(v_1)) \;\ge\; x(I(v_1)), \qquad x(N^{++}(v_1)) \;=\; x(I(v_1)) \;\text{ (out-king)}, \qquad x(N^{--}(v_1)) \;\ge\; x(I(v_1)).$$
>
> Consequently, on **every weighted tournament** $(T, x)$ (closing the unweighted-only caveat in [`neon_ch3_proof/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/report.md) Thm 3B):
> - $v_m$ certifies $v(M_t) \le 0$, $v(\widehat{M}_t) \le 0$ (including `M_avg_0` at $t = 0$!), and $v(\widetilde{M}_t) \le 0$ for **all $t \ge 0$** (both geometrically and arithmetically), and
> - $v_1$ certifies $v(M_t) \le 0$ for **all $t \in (-\infty, -1]$** (Weighted Sullivan-1, Weighted Sullivan-2, and the entire negative half-line, both geometrically and arithmetically).

**Proof.** Work on $T[W]$ with $x_v > 0$ for all $v \in W$. Recall the weighted median left-move inequality (already formalized as `median_left_move_ineq` in [`Capstone.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L16966)): for any $a < b$, moving $v_b$ just before $v_a$ gives $x(O(v_b) \cap [a, b-1]) \le x(I(v_b) \cap [a, b-1])$; symmetrically moving $v_a$ just after $v_b$ gives $x(I(v_a) \cap [a+1, b]) \le x(O(v_a) \cap [a+1, b])$.

1. **In-degree $\ge$ out-degree:** Apply left-move of $v_m$ before $v_1$: $x(O(v_m)) \le x(I(v_m))$.
2. **In-king ($N^{--}(v_m) = O(v_m)$):** Suppose for contradiction $c = v_a \in O(v_m) \setminus N^{--}(v_m)$ ($a < m$). Since $T$ is a tournament, no $w$ satisfies $c \to w \to v_m$, so $O(c) \subseteq O(v_m)$ and $I(v_m) \subseteq I(c)$ on $J := (a, m)$. Applying left-move of $v_m$ before $c$ and right-move of $c$ after $v_m$:
   $$x_c + x(O(c) \cap J) \;\le\; x_c + x(O(v_m) \cap J) \;\le\; x(I(v_m) \cap J) \;\le\; x(I(c) \cap J) \;\le\; x(O(c) \cap J) - x_{v_m},$$
   yielding $x_c + x_{v_m} \le 0$, contradicting $x_c, x_{v_m} > 0$. Thus $N^{--}(v_m) = O(v_m)$.
3. **Weighted Seymour ($x(N^{++}(v_m)) \ge x(O(v_m))$ — 8-line weighted Havet–Thomassé proof):** Let $O := O(v_m)$, $G := I(v_m) \cap N^{++}(v_m)$, and $B := I(v_m) \setminus N^{++}(v_m)$. Every $b \in B$ beats every vertex in $O \cup \{v_m\}$. Suppose for contradiction $x(O) > x(G)$, and define the suffix excess
   $$S(i) \;:=\; x(O \cap [i, m-1]) - x(G \cap [i, m-1]) \qquad (1 \le i \le m,\;\; S(m) = 0 < S(1)).$$
   Let $i^* \in \{1, \dots, m-1\}$ be the **largest** index attaining $\max_{1 \le i \le m} S(i)$. Then $S(i^*) > 0$ and $v_{i^*} \in O$ (if $v_{i^*} \in G$ then $S(i^*+1) > S(i^*)$; if $v_{i^*} \in B$ then $S(i^*+1) = S(i^*)$, contradicting largest $i^*$). Moving $v_m$ before $v_{i^*}$ gives
   $$x(B \cap [i^*, m-1]) \;=\; x(I(v_m) \cap [i^*, m-1]) - x(G \cap [i^*, m-1]) \;\ge\; S(i^*) \;>\; 0,$$
   so $B \cap [i^*, m-1] \ne \emptyset$. Let $b := \min(B \cap [i^*, m-1])$. Then $b > i^*$ and $J := [i^*, b-1]$ satisfies $B \cap J = \emptyset$, so $J = (O \cap J) \sqcup (G \cap J)$. Since $b \in B$ beats all of $O$, we have $O \cap J \subseteq O(b) \cap J$ and $I(b) \cap J \subseteq G \cap J$. Moving $b$ just before $v_{i^*}$ yields
   $$x(O \cap J) \;\le\; x(O(b) \cap J) \;\le\; x(I(b) \cap J) \;\le\; x(G \cap J).$$
   Hence $S(b) = S(i^*) - (x(O \cap J) - x(G \cap J)) \ge S(i^*)$, contradicting that $i^*$ is the **largest** maximizer of $S$.
4. **First vertex $v_1$:** Apply (1)–(3) to the reversed tournament $T^{\mathrm{op}}$, whose weighted median order is $(v_m, \dots, v_1)$. $\blacksquare$

---

### 5.3 `PROVED` — Theorem T3 (Shrunk $\mathcal{N}_2$-Codomain 4-Vector Gap Complex & Why `L06` Evades `C^•` While $\widehat{M}_1, \widetilde{M}_1$ Do Not)

> **Theorem T3.** Let $D = (V, A)$ be any (not necessarily saturated!) $C_3$-free oriented digraph, and let $a, b, c, d \in \mathbb{N}^n$, $U \in \operatorname{Mat}(A; c, a)$, $V \in \operatorname{Mat}(A; b, d)$ over any field $\mathbb{F}$.
> 1. **Exact Shrunk $\mathcal{N}_2$-Complex:** The 4-vector gap complex differential $d_0(X) = (\pi_G(X V),\, \pi_G(U X)^T)$ lands strictly inside the shrunk codomain
>    $$\mathcal{N}_2 \;:=\; \operatorname{Mat}(N_2; a, d) \;\oplus\; \operatorname{Mat}(N_2^T; b, c) \;\subseteq\; \operatorname{Mat}(G; a, d) \oplus \operatorname{Mat}(G; b, c),$$
>    obeys $d_1 \circ d_0 = 0$ identically, and satisfies
>    $$\operatorname{rk}(K_1) + \operatorname{rk}(K_2) + \dim H^1 \;=\; a^T N_2 d + b^T N_2^T c, \qquad k_{\mathcal{N}_2}(p, x) \;\ge\; p^T A x - \tfrac{1}{2}\big(p^T N_2 p + x^T N_2 x\big).$$
> 2. **Exact Bilateral Equalizer Quadratic Identities:** Let $N := \frac{1}{2}(N_2 + N_2^T)$ and $S := N_2 \vee N_2^T$. Whenever $x, p \in \Delta_n$ satisfy $M x = M^T p = \delta \mathbf{1}$:
>    - For **Original `L06`** ($M = M_1 = 2A - A^T - N_2$):
>      $$6\Big(p^T A x - \tfrac{1}{2}(p^T N_2 p + x^T N_2 x)\Big) \;=\; 6\delta + \|p - x\|_2^2 + (p - x)^T (G - N)(p - x) \;+\; \mathbf{p^T (N_2 - N_2^T) x}.$$
>    - For **Sullivan-2** ($M = M_1^{\mathrm{rev}} = 2A - A^T - N_2^T$):
>      $$6\Big(p^T A x - \tfrac{1}{2}(p^T N_2 p + x^T N_2 x)\Big) \;=\; 6\delta + \|p - x\|_2^2 + (p - x)^T (G - N)(p - x) \;-\; \mathbf{p^T (N_2 - N_2^T) x}.$$
>    - For **Averaged `Skew-OAI`** ($M = \widehat{M}_1 = 2A - A^T - N$): the skew-asymmetry term **vanishes identically**,
>      $$6\Big(p^T A x - \tfrac{1}{2}(p^T N_2 p + x^T N_2 x)\Big) \;=\; 6\delta + \|p - x\|_2^2 + (p - x)^T (G - N)(p - x).$$
>    - For **Symmetrized `Skew-OAI`** ($M = \widetilde{M}_1 = 2A - A^T - S$): the skew-asymmetry term **vanishes identically** and gains an extra nonnegative $S - N_2$ cushion,
>      $$6\Big(p^T A x - \tfrac{1}{2}(p^T N_2 p + x^T N_2 x)\Big) \;=\; 6\delta + \|p - x\|_2^2 + (p - x)^T (G - S)(p - x) + 3\Big(p^T(S - N_2)p + x^T(S - N_2)x\Big).$$

**Proof.**
1. For any $(i, \ell) \in G$, $(X V)_{i, \ell} = \sum_{j : i \to j \to \ell} X_{ij} V_{j\ell}$ vanishes identically unless $(i, \ell) \in N_2$; similarly $(U X)_{k, j} = \sum_{i : k \to i \to j} U_{ki} X_{ij}$ vanishes unless $(k, j) \in N_2$, i.e. $(j, k) \in N_2^T$. Because $d_1 \circ d_0 = 0$ holds on $\operatorname{Mat}(G; a, d) \oplus \operatorname{Mat}(G; b, c)$ (`Capstone.lean §5.10`), restricting to $\mathcal{N}_2$ preserves $d_1 \circ d_0 = 0$ and gives $\operatorname{rk}(K_1) + \operatorname{rk}(K_2) + \dim H^1 = \dim \mathcal{N}_2 = a^T N_2 d + b^T N_2^T c$. Setting $(a, b, c, d) = (p, x, x, p)$ and $V = U$ gives $\operatorname{rk}(K_1) = \operatorname{rk}(K_2) \le \frac{1}{2}(p^T N_2 p + x^T N_2 x)$.
2. Write $M = 2A - A^T - R$ where $R \in \{N_2, N_2^T, N, S\}$, and let $R_{\mathrm{sym}} := \frac{1}{2}(R + R^T)$ (note $p^T R p = p^T R_{\mathrm{sym}} p$, $x^T R x = x^T R_{\mathrm{sym}} x$). From $M x = M^T p = \delta \mathbf{1}$:
   $$x^T A x = \delta + x^T R_{\mathrm{sym}} x, \qquad p^T A p = \delta + p^T R_{\mathrm{sym}} p, \qquad p^T(A + A^T)x = 3 p^T A x - p^T R x - \delta.$$
   Expanding $(p - x)^T (A + A^T + G)(p - x) = (p - x)^T (J - I)(p - x) = -\|p - x\|_2^2$ and writing $G = R_{\mathrm{sym}} + (G - R_{\mathrm{sym}})$ gives
   $$2(p^T A p + x^T A x) - 2 p^T(A + A^T)x + p^T R_{\mathrm{sym}} p + x^T R_{\mathrm{sym}} x - 2 p^T R_{\mathrm{sym}} x + (p - x)^T(G - R_{\mathrm{sym}})(p - x) = -\|p - x\|_2^2.$$
   Substituting the three equalizer identities cancels all $A$-diagonals and simplifies the cross-term $2 p^T R x - 2 p^T R_{\mathrm{sym}} x = p^T (R - R^T) x$, yielding
   $$6\Big(p^T A x - \tfrac{1}{2}(p^T R_{\mathrm{sym}} p + x^T R_{\mathrm{sym}} x)\Big) \;=\; 6\delta + \|p - x\|_2^2 + (p - x)^T(G - R_{\mathrm{sym}})(p - x) + p^T(R - R^T)x.$$
   Specializing $R = N_2, N_2^T, N, S$ (and for $R = S$ adding $3(p^T(S - N_2)p + x^T(S - N_2)x)$) yields all four formulas identically. $\blacksquare$

**Algebraic Diagnosis of `D21_21v`:** On `D21_21v` ($M_1$ with $\delta = +1/315 > 0$), exact rational computation gives $6\delta = +6/315$, $\|p - x\|_2^2 = +16/3150$, $(p - x)^T(G - N)(p - x) = -24/3150$, and **$p^T(N_2 - N_2^T)x = -8/315$** — driving $p^T A x - \frac{1}{2}(p^T N_2 p + x^T N_2 x) = \mathbf{-1/675 < 0}$! Thus `L06` escapes the positive-kernel regime of `C^•` solely via the negative skew-asymmetry $p^T(N_2 - N_2^T)x$, which is **eliminated identically** in $\widehat{M}_1$ and $\widetilde{M}_1$.

---

### 5.4 `PROVED` — Theorem T4 (Exact Single-Arc Inverse Floor for Sullivan-2 `M_1^rev`)

> **Theorem T4.** Let $D = (V, A)$ be a vertex-minimal, then arc-minimal $C_3$-free counterexample to weighted **Sullivan-2** on $D^{\mathrm{op}}$, i.e., $v(M_1^{\mathrm{rev}}(D)) = \delta > 0$ where $M_1^{\mathrm{rev}} := 2A - A^T - N_2^T$. Then:
> 1. $H := (M_1^{\mathrm{rev}})^{-1} \ge 0$ entrywise, and $\Pi := \delta H \ge 0$ satisfies $M_1^{\mathrm{rev}} \Pi = \Pi M_1^{\mathrm{rev}} = \delta I$, $\Pi \mathbf{1} = x > 0$, $\Pi^T \mathbf{1} = p > 0$.
> 2. For **every single arc** $e = (u \to v) \in A(D)$, setting $D' := D \setminus \{e\}$ and $L_e := M_1^{\mathrm{rev}}(D) - M_1^{\mathrm{rev}}(D')$, we have **identically**:
>    $$L_e[u, \cdot] \;=\; 2\, e_v^T, \qquad L_e[w, \cdot] \;\le\; \mathbf{0} \quad (\forall w \ne u).$$
> 3. Consequently, for **every** arc $u \to v \in A(D)$:
>    $$\boxed{2\,\Pi_{vu} \;\ge\; \delta, \qquad x_v \;\ge\; \frac{d^-(v)}{2}\,\delta, \qquad p_u \;\ge\; \frac{d^+(u)}{2}\,\delta, \qquad \delta \;\le\; \frac{2}{|A(D)|}.}$$
> 4. In an **unweighted** vertex- and arc-minimal $C_3$-free counterexample to Sullivan-2 ($m(u) := 2d^+(u) - d^-(u) - |N^{--}(u)| \ge 1$), deleting any arc $u \to v$ lowers $m(u)$ by exactly $2$ and cannot decrease $m(w)$ for any $w \ne u$; hence **$m(u) \in \{1, 2\}$ for every $u \in V$**, and $D$ also satisfies the factor-1 Eulerian Deletion Lemma ($\forall$ Eulerian $F \ne \emptyset$, $\exists v \in V(F): |N^{--}_D(v)| - |N^{--}_{D \setminus F}(v)| < d^+_F(v)$).

**Proof.**
1. Identical to `astra_skew_oai_report.md` §2.1: if $M_1^{\mathrm{rev}} z \ge 0$ with $\min_i z_i < 0$, moving from $x > 0$ along $z$ to $\partial \Delta_n$ yields $u \ge 0$ of proper support $S \subsetneq V$ with $M_1^{\mathrm{rev}}(D) u > 0$. Since incoming 2-paths inside $S$ form a subset of those in $D$, $M_1^{\mathrm{rev}}(D[S]) u|_S \ge (M_1^{\mathrm{rev}}(D) u)|_S > 0$, contradicting vertex-minimality. Applying to $\pm z$ for $z \in \ker M_1^{\mathrm{rev}}$ and to $H e_k$ yields $H \ge 0$.
2. Fix $e = (u \to v) \in A(D)$ and examine every row of $L_e = 2(A - A') - (A - A')^T - (N_2^T - (N_2')^T)$:
   - For $w \notin \{u, v\}$: $A$ and $A^T$ are unchanged at row $w$, and deleting $e$ can only remove incoming 2-paths into $w$ without changing $\neg(a \to w)$, so $(N_2')^T[w, \cdot] \le N_2^T[w, \cdot]$, giving $L_e[w, \cdot] \le 0$.
   - For $w = v$: $A[v, \cdot]$ is unchanged; $-(A - A')^T[v, \cdot] = -e_u^T$; for $a \ne u$, $(N_2')^T_{va} \le (N_2^T)_{va}$; for $a = u$, $(N_2^T)_{vu} = 0$ and $(N_2')^T_{vu} \in \{0, 1\}$, so $-1 + (N_2')^T_{vu} \le 0$. Thus $L_e[v, \cdot] \le 0$.
   - For $w = u$: $2(A - A')[u, \cdot] = 2 e_v^T$, $-(A - A')^T[u, \cdot] = 0$, and no incoming 2-path $a \to b \to u$ ($a \ne u$) can use $u \to v$ (neither $a = u$ nor $v = u$), nor can $(u, v)$ enter $(N_2')^T$ (since $v \to z \to u$ would form a directed triangle with $u \to v$). Hence $(N_2')^T[u, \cdot] = N_2^T[u, \cdot]$ identically, so $L_e[u, \cdot] = 2 e_v^T$.
3. By arc-minimality, $\exists q \in \Delta_n$ with $q^T M_1^{\mathrm{rev}}(D') \le 0$. Right-multiplying by $\Pi \ge 0$ gives $\delta q^T \le q^T L_e \Pi \le 2 q_u e_v^T \Pi$. Since $\delta > 0$ and $\sum q = 1$, we have $q_u > 0$, and comparing the $u$-th coordinate gives $2 \Pi_{vu} \ge \delta$. Summing over $u \in I_v$ yields $x_v \ge \sum_{u \in I_v} \Pi_{vu} \ge \frac{d^-(v)}{2}\delta$; summing over $v \in O_u$ yields $p_u \ge \frac{d^+(u)}{2}\delta$; summing over all arcs yields $|A|\delta \le 2 \sum_{u \to v} \Pi_{vu} \le 2 \mathbf{1}^T \Pi \mathbf{1} = 2$.
4. The unweighted row differences follow identically from (2); Eulerian deletion cancels $d^+_F(v) - d^-_F(v) = 0$ identically as in [`neon_ch3_proof/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_ch3_proof/report.md) Thm 3D(2). $\blacksquare$

---

## 6. Strategic Verdict & Recommendation for Next Steps (`OPEN`)

1. **Retire `L06` (`M_t` for $t > 0$) permanently from [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md):** Reclassify `L06` as **`CLOSED — DISPROVED` (`D30`, linking `D21` + our 20v/80v/144v witnesses)**. Because `D_{144}` is simultaneously $C_3$-free, strongly connected, prime, gap-connected (`SatD = 1`), and both in- and out-domination-free, no domination/primality repair can revive `L06`.
2. **Sharpest Remaining `OAI`-to-`CH(3)` Targets (if pursuing an unsaturated bridge):**
   - **Symmetrized `Skew-OAI`** $\widetilde{M}_1 = 2A - A^T - (N_2 \vee N_2^T)$ (`L06-sym`) is the **strictly cleanest surviving 1-parameter bridge** from proved `OAI` ($t = 0$) to unrestricted `CH(3)` ($t = 1$): it cancels the skew-asymmetry obstruction $p^T(N_2 - N_2^T)x$ identically in Theorem T3, survives every `L06` killer and double-dead construction, and equals $I + 3A - J$ already on the wider class of double-dead-gap-free digraphs ($N_2 \vee N_2^T = G$).
   - **Sullivan-2** ($M_1^{\mathrm{rev}} = 2A - A^T - N_2^T$) is the sharpest asymmetric survivor, obeying the exact single-arc inverse floor $2\Pi_{vu} \ge \delta$ (`T4`), though note that on a minimal **saturated** `CH(3)` CE (`Capstone.lean` Goal 2), $N_2 = N_2^T = N_2 \vee N_2^T = G$ already holds, so all three collapse to $K = I + 3A - J$.
   - **Why `OAI` + deletion alone still does not close `CH(3)`:** Even for Sullivan-2 (`T4`) and $\widetilde{M}_1$, outgoing/incoming cut deletions still yield factor-$2$ boundary growth rather than `OAI`'s factor-$1$ `SubsetDeficit`, and balanced Eulerian deletions remain blocked by `W06` (`(p, q, p, q)`). Closing exact `1/3` therefore still requires coupling **global `Π ≥ 0` + two-sided `nc-rank` on `ker L_U ∩ ker R_V` (Track 1)** or **saturated gap-product rigidity `L02`/`L03` (Track 2)**, with `T1`–`T4` providing clean, Lean-ready structural lemmas (especially `T2` via `Capstone.lean §5.9`'s existing `median_left_move_ineq` and `T3`'s shrunk $\mathcal{N}_2$-complex).

---

## 7. Reproducible Verification Record

- **Standalone exact verification script:** [`verify_track3_skew_oai.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_track3_skew_oai/verify_track3_skew_oai.py)
- **Command:** `python -B -W error research/dag_ch/neon_track3_skew_oai/verify_track3_skew_oai.py`
- **Result:** **EXIT CODE `0`**, zero warnings, zero temporary files left in the workspace, and `LeanCH/DATG/Capstone.lean` untouched.

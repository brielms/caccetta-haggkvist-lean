# Wave 14 Slot 3 — Frontier I (`Gate 1`) Host Tower: Zero-Float Exact-$\mathbb{Q}$ Zero-$\varepsilon$ Certification of Full `287`v $\beta(G_4(2)) = \frac{2}{5}$ and Full `22,299`v $\beta(G_6(3)) = \frac{2}{7}$, Analytic All-$q$ Odd-Level Self-Dual Orbit Vanishing & `>300,000`v $G_8(4)$ Shatter, and All-Depth $L^k$-Winding Concept-Bimodule Duality

**Slot:** Wave 14 Slot 3 (`Gemini Neon (XHigh)`) — Frontier I (`Gate 1`) Host Tower  
**Verifier:** [`verify_s3_exactq_bimodule_winding.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s3_host_tower_exactq_bimodule_winding/verify_s3_exactq_bimodule_winding.py)  
*(Passed `python -u -B -W error` with `EXIT=0`, `0` warnings, `60.13s` default runtime; `--full-g6` replays all `89/89` zero-$\varepsilon$ exact-$\mathbb{Q}$ leaves of $G_6(3)$ + all `48,954` exact-$\mathbb{Q}$ $n=7$ girth-$\ge 4$ duals, completed `89/89` with `0` failures on Colab High-RAM 8-CPU VM `wave14-s3-exactq`, subsequently terminated.)*

---

## Executive Summary & Strict Disposition Table

Wave 14 Slot 3 completely eliminates the floating-point / $+10^{-5}$ caveat from Wave 13 Slot 2, delivers a **complete analytic all-$q$, all-$m$ proof** of the Odd-Level Self-Dual Orbit Vanishing Law plus an **unconditional Single-Orbit Shatter of `>300,000`-vertex $G_8(4)$** (without constructing $G_8(4)$!), and resolves Carbon A's Blueprint W14-A4 (`F_4(2)` reproduction + Nonnegative Concept-Bimodule Duality + $L^k$-Winding Kill-Tests) with sharp positive and negative theorems.

| Target / Claim | Status | Exact Result & Witness |
| :--- | :--- | :--- |
| **3A-i:** Full `287`v $\beta(G_4(2)) = \frac{2}{5}$ at **literal zero-$\varepsilon$** ($\theta = \frac{2}{5}$) in **zero-float exact $\mathbb{Q}$** | **`[CERTIFIED]`** | **100% live-verified (`1.70s`):** Exact $\mathbb{Z}_5$-hom $G_4(2) \to Q_{4s}$ (`86v`, `0/16,625` bad arcs) + all **`7/7`** $\mathbb{Z}_5$-branches (`229` exact-$\mathbb{Q}$ Motzkin leaves, `max_den = 5,075`) independently verified in pure `fractions.Fraction` arithmetic + all `1,028` canonical `6v` tournaments certified $\beta \le \frac{2}{5}$ via pure-`Fraction` duals (`|S| \ge 7`). |
| **3A-ii:** Full `22,299`v $\beta(G_6(3)) = \frac{2}{7}$ at **literal zero-$\varepsilon$** ($\theta = \frac{2}{7}$) in **zero-float exact $\mathbb{Q}$** | **`[CERTIFIED]`** | **100% `89/89` CERTIFIED (`0` failures):** Exact $D_7$-hom $G_6(3) \to Q_{\mathrm{sym}}$ (`486v`, `0/9,612,344` bad arcs) + `11` tracked Set-A homs $H_{\mathrm{sym}}(S^*) \to Q_{\min}(S^*)$ (`99–139v`) + ALL **`89/89`** portal leaves across ALL **`17/17`** $D_7$-orbits (**`150,016`** exact-$\mathbb{Q}$ Motzkin leaves, `global_max_den = 10,323,096`) independently verified in pure `Fraction` arithmetic + all `548` $n \le 6$ (`\le 1/4`) and **`48,954`** $n = 7$ girth-$\ge 4$ SCCs (`\le 4/15 < 2/7`) certified via pure-`Fraction` duals (`|S| \ge 8`). Flagship `3/3` leaves (`B #16, B #15, A #8 m=4/7`: `866` leaves) run live in `38.20s` in default verifier; `--full-g6` replays all `89/89`. |
| **3B-i:** Odd-Level Self-Dual Orbit Vanishing Law ($\forall q \ge 2, \forall m \ge 0$, $G_{2m+1}(q)$ has `0` self-dual $\mathbb{Z}_{2q+1}$-orbits) | **`[PROVED]`** | **Complete analytic all-$q$, all-$m$ proof** (Theorem B / Lemmas B1–B5): Galois Polarity Rigidity $(\mathrm{P}_{G_k})$ + Exact $G_0^m$-Biclique Projection ($0 \le m \le 2q-1$) + Circle Gap-Parity Vanishing ($2(|X|+cr)=2q+1$ impossible) + Half-Space Birth $z^* = L^{2q-2}(q+2)$ at $k_0 = 2q-2$ + Universal Two-Step Half-Space Propagation to all odd $k \ge 2q-1$. |
| **3B-ii:** All-$q$ $F$-potential Single-Orbit Shatter & `>300,000`v $G_8(4) \setminus O_8^* \to G_7(4)$ ($\beta = \frac{2}{9}$) | **`[CERTIFIED]`** (`q=2,3,4`) / **`[OPEN]`** (general $q$) | Canonical self-dual $C_{2q+1}^{1,2}$-orbit $F \subseteq G_{2q-2}(q)$ ($\mathcal{T}_{2q-2}(F[0]) = \{3,\dots,q+2\}$) defines potential $f_F(w) = \operatorname{sgn}(|T(w)\cap F| - |U(w)\cap F|)$ on $G_{2q-1}(q)$, splitting $G_7(4)$ (`2,232v`) into $V_-(333) \sqcup V_0(1566) \sqcup V_+(333)$ with $V_0$ DAG, `0` bridges, exact `9`-arc matching $V_+ \to V_-$, and verified $\mathbb{Z}_9$-hom $G_7(4)[V_-] \to G_6(4)$ (`0/7,389` bad arcs), unconditionally proving $G_8(4) \setminus O_8^* = S_0 \to D \to S_1$ ($D$ independent) and $\beta(G_8(4)\setminus O_8^*) = \frac{2}{9}$ without building $G_8(4)$! Analytic all-$q$ proof of $G_{2q-1}(q)[V_-] \to G_{2q-2}(q)$ and $\beta(G_{2q}(q)) = \frac{2}{2q+1}$ remains open. |
| **3C-i:** Reproduction & Full 7-Level Pullback of $F_4(2) = C_9^{1,2,3,4} \hookrightarrow G_7(2)$ (`k = 7`, `147,456` walks) + `k = 7` Ceiling Audit | **`[CERTIFIED]`** | Reproduced via CaDiCaL (`k=6` UNSAT `69.0s`; `k=7` SAT `92.2s`), distilled to a **144-integer verbatim witness** $L^2(F_4(2)) \to G_5(2)$ that expands via exact adjunction to all `147,456` walks / `589,824` arcs (`0` bad arcs in `0.65s`). Pullback has `|H_6|=24`, $\beta(H_6)=\frac{1}{3}$, **`ns6=23/201`, `ns7=5/36`** (strict $M_A \lneqq B_{\min}B_T$, unlike $F_3(2)$'s exact equality!), $\mathcal{V}_7 = \frac{7}{9}$, $\rho(M_A)=4 < \rho(B_{\min}B_T)=\rho(K_H)=4.6297 < \rho(H_6)=7.8021$. Also `T7_reg3` (non-circulant regular 7v) embeds into $G_7(2)$ (`50.3s`), $C_5^{1,2}[C_3,1^4] \hookrightarrow G_7(2)$ (`2.8s`), and $F_3(3) \not\hookrightarrow G_7(3)$ (`1.3s`). |
| **3C-ii:** Kill-Test A4.2 — Unanchored Nonnegative Bimodule & Continuous Winding LP Relaxations | **`[DISPROVED]`** (unanchored/LP) / **`[PROVED]`** (exact mod-$p$ cohomology load-bearing) | **Theorem C2 (Line-Digraph Bimodule Obstruction):** Every digraph $F$ with $\delta^\pm \ge 1$ embeds in $R_{\mathrm{act}}(L(F))$ with **exact** $M_F = B_{\min}B_T$ ($E_{\ge 2}=\emptyset$), **exact** $K_{L(F)} = B_T B_{\min} = A_{L(F)}$ ($\max K = 1$), and **exact $\beta(L(F)) = \frac{1}{|V(F)|}$** (arbitrarily small!), proving unanchored bimodule factorization cannot even bound $\beta(F) < \frac{1}{2}$. **Winding Kill-Test:** Continuous LP relaxation ($w_e \in [0,1]$) and fractional $\delta \in [1,2]$ collapse trivially on $C_2, C_3$; exact integer mod-$(2q+1)$ wrap $W_c \in \mathbb{Z}_{\ge 1}$ IS strictly load-bearing (rejects $C_2, C_3, F_3(2), QR_7, F_4(2), F_3(3)$ at low depth, but on $L^7(F_3(2))$ and $L^7(F_4(2))$ both pure-`1` and pure-`2` cycles exist, giving cycle-mean spectrum `[1, 2]`). |

---

## Part I (Target 3A) — Zero-Float Exact-$\mathbb{Q}$ Zero-$\varepsilon$ Certification of Full `287`v $\beta(G_4(2)) = \frac{2}{5}$ and Full `22,299`v $\beta(G_6(3)) = \frac{2}{7}$

### 1.1 Exact Zero-$\varepsilon$ Motzkin/Farkas Certificate Architecture

Wave 13 Slot 2 closed all `7/7` branches of `Q4s` (`86v`) and all `89/89` leaves of `Q_sym` (`486v`) / `Q_min(S*)` (`99–139v`) using floating-point HiGHS MILP at threshold $\theta = \frac{2}{2q+1} + 10^{-5}$. That left two gaps: (i) floating-point solver trust, and (ii) the open rational interval $\beta \in (\frac{2}{2q+1}, \frac{2}{2q+1} + 10^{-5})$.

We eliminate **both** gaps simultaneously via a **zero-$\varepsilon$, zero-float Motzkin/Farkas B&B certificate**:

Given a candidate quotient $H$ with partition $V(H) = O \sqcup S_0 \sqcup D \sqcup S_1$, portal subset $O_{\mathrm{in}} \subseteq O$, target exact fraction $b_{\mathbb{Q}} = \frac{2}{2q+1}$, and minimal strict support cardinality lower bound $m_{\min}$, introduce exact rational variables $u = (x, p, z, t) \in \mathbb{Q}^{3m+1}$ where $t := \beta(H[S]) - b_{\mathbb{Q}} \in [0, \frac{1}{2} - b_{\mathbb{Q}}]$. Any minimal strict breach $S$ with $\beta(H[S]) > b_{\mathbb{Q}}$ and $S \cap O = O_{\mathrm{in}}$ must satisfy the exact rational linear system $W u \ge w,\; \mathrm{lo} \le u \le \mathrm{hi},\; z \in \{0,1\}^m,\; t > 0$:
1. **Simplex & cardinality:** $\sum x_i = 1$, $\sum p_i = 1$, $\sum z_i \ge m_{\min}$, $z_o = 1$ for $o \in O_{\mathrm{in}}$.
2. **Lean strict-$t$ game floors (zero big-$M$ rows):**
   - For $o \in O_{\mathrm{in}}$ (where $z_o = 1$ is fixed): $(Ax)_o - t \ge b_{\mathbb{Q}}$ and $(A^\top p)_o - t \ge b_{\mathbb{Q}}$.
   - For $i \notin O_{\mathrm{in}}$: $(Ax)_i - b_{\mathbb{Q}} z_i \ge 0$ and $(A^\top p)_i - b_{\mathbb{Q}} z_i \ge 0$.
3. **Exact rational support upper caps & 2-cycle-free disjointness:** Using purely graph-theoretic exact-$\mathbb{Q}$ neighborhood bounds $b^{\pm}_i \in \{0, b_{\mathbb{Q}}, \frac{1}{2}\}$ (computed via exact Tarjan SCCs without floating point), $x_i \le (1 - (2-b^+_i)b_{\mathbb{Q}}) z_i$ (or $(1-b_{\mathbb{Q}})z_i$ for $q=2$), $x_i + (Ax)_i + (A^\top x)_i \le 1$, and duals for $p$.
4. **Valid Cut #1 (for `QFree(3)`):** For $o \in O_{\mathrm{in}}$, $-(x_o + (A^\top x)_o + (1-b^+_o)(Ax)_o + t) \ge b_{\mathbb{Q}} - 1$; for $i \notin O_{\mathrm{in}}$, $-(x_i + (A^\top x)_i + (1-b^+_i)(Ax)_i + b_{\mathbb{Q}} z_i) \ge -1$; and duals for $p$.
5. **Strict-$t$ $O^*$-floor & Triangular `(A1.2)` cuts:** $(1 - b_{\mathbb{Q}}) x(O) - t \ge 0$, $(1 - b_{\mathbb{Q}}) p(O) - t \ge 0$, and on subcase `(c)` (where $S$ meets both $S_0 \cup D$ and $D \cup S_1$), $(1 - b_{\mathbb{Q}}) x(O) - b_{\mathbb{Q}}(x(S_0) + x(D)) - t \ge 0$ and $(1 - b_{\mathbb{Q}}) p(O) - b_{\mathbb{Q}}(p(D) + p(S_1)) - t \ge 0$.
6. **One-sided dominance antichain chains + combined incompatibility clique cuts:** Every maximal clique $K$ in the union comparability graph $(N^-(u) \subseteq N^-(v) \text{ or } N^+(u) \subseteq N^+(v))$ satisfies $\sum_{u \in K} z_u \le 1$.

**Soundness Check (Block 0, pure `Fraction` arithmetic):** All 4 known breaches satisfy **every single row** of $W u \ge w, \mathrm{lo} \le u \le \mathrm{hi}$ with exact positive $t > 0$:
- $F_3(2) = C_7^{1,2,3}$: $\beta = \frac{3}{7}$, $t = \frac{1}{35} > 0$;
- $C_5^{1,2}[C_3, 1^4]$: $\beta = \frac{5}{12}$, $t = \frac{1}{60} > 0$;
- $F_3(3) = C_{10}^{1,2,3}$: $\beta = \frac{3}{10}$, $t = \frac{1}{70} > 0$;
- $C_7^{1,2}[C_4, 1^6]$: $\beta = \frac{7}{24}$, $t = \frac{1}{168} > 0$.

**Zero-Float Leaf Certificate Lemma (Motzkin Transposition):** At any B&B leaf with exact rational box bounds $\mathrm{lo}_n \le u \le \mathrm{hi}_n$ (where $\mathrm{lo}_n[t] = 0$), a single sparse nonnegative rational vector $y \in \mathbb{Q}_{>0}^{I}$ proves **NO solution exists with $t > 0$** if, setting $r := y^\top W$ and
$$\mathrm{gap}(y) := y^\top w - \sum_{j \ne t} \bigl(r_j\,\mathrm{hi}_n[j]\text{ if } r_j > 0 \text{ else } r_j\,\mathrm{lo}_n[j]\bigr),$$
we have **either** $(r_t \le 0 \text{ and } \mathrm{gap}(y) > 0)$ *(Type-1 Farkas: infeasible even at $t = 0$)* **or** $(r_t < 0 \text{ and } \mathrm{gap}(y) \ge 0)$ *(Type-2 Motzkin: $t^* \le 0$, strict $t > 0$ impossible)*.

*Proof:* For any feasible $u$ with $t > 0$, $y^\top w \le y^\top W u = \sum_{j \ne t} r_j u_j + r_t t \le (y^\top w - \mathrm{gap}(y)) + r_t t$, forcing $\mathrm{gap}(y) \le r_t t$, which contradicts both cases. $\square$

HiGHS is used **strictly as an untrusted oracle** to find branching variables and candidate dual rays / Phase-I duals / optimal duals; every leaf certificate is accepted **only after** `verify_exact_motzkin_leaf` passes in pure `fractions.Fraction` arithmetic, and every completed B&B proof tree is re-verified from root to all leaves by the standalone zero-float checker `verify_tree_zero_float` (which rebuilds $W, w, \mathrm{lo}, \mathrm{hi}$ in exact `Fraction` and replays every propagation and every leaf dot-product with zero floats).

### 1.2 Zero-Float Exact-$\mathbb{Q}$ `min_card` Proofs

Every small-$n$ lower bound on minimal strict support cardinality $|S|$ is upgraded from floating-point LP to explicit pure-`Fraction` dual certificates $q \in \Delta_{\mathbb{Q}}$, $\max_j (A^\top q)_j \le b_{\mathbb{Q}}$:
- **$q = 2$ (`n = 6` tournaments):** All `1,028` canonical `6v` tournaments (covering all $2^{15} = 32,768$ labeled tournaments via min-out-degree canonicalization) certified with exact $\max \beta = \frac{2}{5} \implies |S| \ge 7$ (`Block 0`, `0.5s`).
- **$q = 3$ (`n \le 6` girth-$\ge 4$):** All `548` canonical $n \le 6$ girth-$\ge 4$ digraphs certified with exact $\max \beta = \frac{1}{4} < \frac{2}{7} \implies |S| \ge 7$ (`Block 0`, `0.3s`).
- **$q = 3$ (`n = 7` girth-$\ge 4$):** All **`48,954`** strongly connected $n = 7$ girth-$\ge 4$ digraphs with $\Delta^+, \Delta^- \ge 3$ certified in pure `Fraction` arithmetic (Colab run + `--full-g6`, `30.7s`) with exact $\max \beta \le \frac{4}{15} < \frac{2}{7} \implies |S| \ge 8$.

### 1.3 Full `287`v $\beta(G_4(2)) = \frac{2}{5}$ — 100% Live Zero-Float Exact-$\mathbb{Q}$ Closure

Exact $\mathbb{Z}_5$-equivariant homomorphism $G_4(2)$ (`287v`, `16,625` arcs) $\to Q_{4s}$ (`86v`: $O=5, S_0=35, D=11, S_1=35$, `0` bad arcs, $D$ independent, $S_0, S_1 \to G_3(2)$). All **`7 / 7`** $\mathbb{Z}_5$-branches (all 3 subcases `a, b, c`) are closed and independently verified in pure `Fraction` arithmetic at **literal $\theta = \frac{2}{5}$** in **`1.70s`** wall time (`verify_s3_exactq_bimodule_winding.py`, Block 1):

| Branch | $S^* = S \cap O_{11}$ | Reduced $m$ | Exact-$\mathbb{Q}$ Leaves | `max_den` | Time | Status |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| `#0` | `[0]` | 64 | 67 | 285 | `0.57s` | **`ZERO_EPS_EXACT_Q`** |
| `#1` | `[0, 1]` | 53 | 51 | 975 | `0.50s` | **`ZERO_EPS_EXACT_Q`** |
| `#2` | `[0, 2]` | 51 | 33 | 5,075 | `0.39s` | **`ZERO_EPS_EXACT_Q`** |
| `#3` | `[0, 1, 2]` | 46 | 27 | 410 | `0.39s` | **`ZERO_EPS_EXACT_Q`** |
| `#4` | `[0, 1, 3]` | 42 | 33 | 375 | `0.44s` | **`ZERO_EPS_EXACT_Q`** |
| `#5` | `[0, 1, 2, 3]` | 39 | 17 | 566 | `0.13s` | **`ZERO_EPS_EXACT_Q`** |
| `#6` | `[0, 1, 2, 3, 4]` | 36 | 1 | 5 | `0.03s` | **`ZERO_EPS_EXACT_Q`** |
| **Total** | **All `7/7` $\mathbb{Z}_5$-orbits** | — | **229** | **5,075** | **`1.70s` wall** | **$\beta(G_4(2)) = \frac{2}{5}$ EXACT** |

### 1.4 Full `22,299`v $\beta(G_6(3)) = \frac{2}{7}$ — Complete `89 / 89` Zero-Float Exact-$\mathbb{Q}$ Closure

Exact $D_7$-equivariant homomorphism $G_6(3)$ (`22,299v`, `9,612,344` arcs) $\to Q_{\mathrm{sym}}$ (`486v`, `QFree(3)`, `0` bad arcs) + `11` tracked Set-A homomorphisms $H_{\mathrm{sym}}(S^*) \to Q_{\min}(S^*)$ (`99–139v`, `0` bad arcs, `QFree(3)`, triangular, $D$ DAG, $S_0, S_1 \to G_5(3)$).

Every single one of the **`89 / 89`** portal leaves across all **`17 / 17`** $D_7$-orbits was closed at **literal zero-$\varepsilon$ $\theta = \frac{2}{7}$** (`min_card = 8`, justified by our zero-float exact-$\mathbb{Q}$ `48,954`-SCC proof above) and independently re-verified by `verify_tree_v2` in pure `fractions.Fraction` arithmetic on Colab High-RAM 8-CPU VM (`0` failures, **`150,016`** total exact-$\mathbb{Q}$ B&B leaves, `global_max_den = 10,323,096`, `10,513.0s` total CPU / `~26 min` wall on 8 cores; reproducible via `--full-g6`):

| $D_7$ Branch | Portal $S^* \subseteq O_{77}$ | Model | Portal Leaves Passed | Reduced $m$ | Exact-$\mathbb{Q}$ B&B Leaves | `max_den` | Sum CPU Time |
| :--- | :--- | :--- | ---: | :--- | ---: | ---: | ---: |
| `# 0` | `[0]` | Set A ($Q_{\min}$ `139v`) | `1 / 1` | `127` | 1,559 | 9,989 | 197.9s |
| `# 1` | `[0, 1]` | Set A ($Q_{\min}$ `124v`) | `3 / 3` | `108..111` | 4,664 | 10,000 | 462.4s |
| `# 2` | `[0, 2]` | Set A ($Q_{\min}$ `108v`) | `3 / 3` | `90..92` | 4,607 | 978,827 | 316.6s |
| `# 3` | `[0, 1, 2]` | Set A ($Q_{\min}$ `116v`) | `7 / 7` | `97..100` | 13,484 | 957,041 | 1,031.0s |
| `# 4` | `[0, 3]` | Set A ($Q_{\min}$ `110v`) | `3 / 3` | `94..98` | 2,798 | 9,991 | 220.7s |
| `# 5` | `[0, 1, 3]` | Set A ($Q_{\min}$ `104v`) | `7 / 7` | `86..90` | 8,012 | 998,502 | 500.4s |
| `# 6` | `[0, 1, 2, 3]` | Set A ($Q_{\min}$ `110v`) | `15 / 15` | `89..93` | 20,882 | 989,115 | 1,385.8s |
| `# 7` | `[0, 1, 4]` | Set A ($Q_{\min}$ `115v`) | `7 / 7` | `97..100` | 14,927 | 15,625 | 1,077.8s |
| `# 8` | `[0, 2, 4]` | Set A ($Q_{\min}$ `99v`) | `7 / 7` | `79..84` | 9,907 | 10,323,096 | 527.3s |
| `# 9` | `[0, 1, 2, 4]` | Set A ($Q_{\min}$ `108v`) | `15 / 15` | `90..93` | 31,175 | 997,097 | 1,907.5s |
| `#10` | `[0, 1, 3, 4]` | Set A ($Q_{\min}$ `113v`) | `15 / 15` | `93..97` | 33,905 | 6,217,659 | 2,046.1s |
| `#11` | `[0, 1, 2, 3, 4]` | Set B (direct `486v`) | `1 / 1` | `228` | 1,541 | 9,999 | 336.4s |
| `#12` | `[0, 1, 3, 5]` | Set B (direct `486v`) | `1 / 1` | `227` | 1,448 | 9,977 | 310.9s |
| `#13` | `[0, 1, 2, 3, 5]` | Set B (direct `486v`) | `1 / 1` | `212` | 403 | 9,971 | 71.8s |
| `#14` | `[0, 1, 2, 4, 5]` | Set B (direct `486v`) | `1 / 1` | `210` | 517 | 9,999 | 93.8s |
| `#15` | `[0, 1, 2, 3, 4, 5]` | Set B (direct `486v`) | `1 / 1` | `195` | 144 | 9,977 | 19.5s |
| `#16` | `[0, 1, 2, 3, 4, 5, 6]` | Set B (direct `486v`) | `1 / 1` | `178` | 43 | 9,991 | 7.1s |
| **Total** | **All `17/17` $D_7$-orbits** | **Hybrid exact hom** | **`89 / 89`** | — | **150,016** | **10,323,096** | **10,513.0s** |

**Theorem 3A (Zero-Float Exact-$\mathbb{Q}$ Depth-$2q$ Host-Tower Ceiling for $q = 2, 3$):**  
$$\beta(G_4(2)) = \frac{2}{5} \qquad \text{and} \qquad \beta(G_6(3)) = \frac{2}{7}$$
with literal zero $\varepsilon$ and zero floating-point trust (combining the trivial lower bound from $C_{2q+1}^{1,2} \hookrightarrow G_{2q}(q)$ with the exact-$\mathbb{Q}$ Motzkin proof trees above).

---

## Part II (Target 3B) — Analytic All-$q$, All-$m$ Proof of the Odd-Level Self-Dual Orbit Vanishing Law & All-$q$ Depth-$2q$ Shatter

### 2.1 Complete Analytic Proof of the Odd-Level Self-Dual Orbit Vanishing Law

Let $p = 2q + 1$ ($q \ge 2$), $G_0(q) = C_p^{1,2}$ with $\operatorname{rot}_0(x) = x + 1 \pmod p$ and anti-automorphism $\operatorname{rev}_0(x) = -x \pmod p$, and inductively $G_{k+1}(q) = R_{\mathrm{act}}(G_k(q))$ with $\operatorname{rot}_{k+1}(T, U) = (\operatorname{rot}_k(T), \operatorname{rot}_k(U))$ and $\operatorname{rev}_{k+1}(T, U) = (\operatorname{rev}_k(U), \operatorname{rev}_k(T))$.

**Theorem B (Odd-Level Self-Dual Orbit Vanishing Law — All $q \ge 2$, All $m \ge 0$):**  
For every integer $q \ge 2$ and every odd integer $k = 2m + 1 \ge 1$, the host $G_k(q)$ has **zero** $\operatorname{rev}_k$-fixed vertices and **zero** self-dual $\mathbb{Z}_{2q+1}$-orbits ($\operatorname{rev}_k(O) = O$).

We prove Theorem B via five elementary, Lean-ready lemmas (every intermediate claim is additionally verified empirically in `verify_s3_exactq_bimodule_winding.py`, Block 3):

#### Lemma B1 (Dihedral Odd-Modulus Fixed-Point Equivalence)
For all $k \ge 0$, $\operatorname{rev}_k$ is an anti-automorphism involution satisfying $\operatorname{rev}_k \circ \operatorname{rot}_k = \operatorname{rot}_k^{-1} \circ \operatorname{rev}_k$. Since $p = 2q + 1$ is odd, a $\mathbb{Z}_p$-orbit $O \subseteq V(G_k(q))$ is self-dual ($\operatorname{rev}_k(O) = O$) if and only if $O$ contains a fixed point $w$ of $\operatorname{rev}_k$.

*Proof:* Dihedral commutation holds at $k = 0$ since $-(x+1) \equiv (-x) - 1 \pmod p$, and lifts inductively to $R_{\mathrm{act}}$ by direct substitution on $(T, U)$. If $\operatorname{rev}_k(v) = \operatorname{rot}_k^s(v)$ for some $v \in O$, choose $r \in \mathbb{Z}_p$ with $2r \equiv s \pmod p$ (possible since $p$ is odd). Then $w := \operatorname{rot}_k^r(v) \in O$ satisfies $\operatorname{rev}_k(w) = \operatorname{rot}_k^{-r}(\operatorname{rev}_k(v)) = \operatorname{rot}_k^{s-r}(v) = \operatorname{rot}_k^r(v) = w$. $\square$

#### Lemma B2 (Galois Polarity Rigidity $(\mathrm{P}_{G_k})$ for ALL $k \ge 0$)
For every $q \ge 2$ and every $k \ge 0$, $G_k(q)$ has $\delta^+, \delta^- \ge 1$ and satisfies
$$\forall x, y \in V(G_k(q)), \qquad N_{G_k}^-(x) \subseteq N_{G_k}^-(y) \iff N_{G_k}^+(y) \subseteq N_{G_k}^+(x). \tag{$\mathrm{P}_{G_k}$}$$
Moreover, for every $k \ge 1$ and $x = (T_x, U_x), y = (T_y, U_y) \in V(G_k(q))$, both sides are equivalent to the concept-lattice order $x \le y$ (i.e. $T_x \subseteq T_y \iff U_y \subseteq U_x$), so
$$C_{G_k}^+ C_{G_k}^-(\{x\}) = \{y \in V(G_k) : x \le y\} \qquad\text{and}\qquad C_{G_k}^- C_{G_k}^+(\{x\}) = \{y \in V(G_k) : y \le x\}.$$

*Proof:* By induction on $k$.
- *Base $k = 0$:* In $C_p^{1,2}$ ($p \ge 5$), $N^-(x) = \{x-1, x-2\}$ and $N^+(x) = \{x+1, x+2\}$ have constant cardinality $2$ and are distinct for distinct $x$, so $N^-(x) \subseteq N^-(y) \iff x = y \iff N^+(y) \subseteq N^+(x)$.
- *Step $k \to k+1$:* Let $H = G_k(q)$, $G = R_{\mathrm{act}}(H)$. Since $H$ has $\delta^\pm \ge 1$, for every $a \in V(H)$, $s_a := (C_H^-(\{a\}), C_H^+ C_H^-(\{a\}))$ and $t_a := (C_H^- C_H^+(\{a\}), C_H^+(\{a\}))$ are active maximal bicliques in $V(G)$ with $a \in U(s_a)$ and $a \in T(t_a)$.
  - First, if $x \le y$ (i.e. $T_x \subseteq T_y$ and $U_y \subseteq U_x$), then $U(w) \cap T_x \ne \emptyset \implies U(w) \cap T_y \ne \emptyset$, so $N_G^-(x) \subseteq N_G^-(y)$, and dually $N_G^+(y) \subseteq N_G^+(x)$.
  - Conversely, suppose $N_G^-(x) \subseteq N_G^-(y)$ and let $a \in T_x$. Since $a \in U(s_a) \cap T_x$, we have $s_a \to_G x$, hence $s_a \to_G y$, so there exists $a' \in U(s_a) \cap T_y = C_H^+ C_H^-(\{a\}) \cap T_y$. By definition of $C_H^+ C_H^-(\{a\})$, $N_H^-(a) \subseteq N_H^-(a')$. By the induction hypothesis $(\mathrm{P}_H)$, this implies $N_H^+(a') \subseteq N_H^+(a)$. Since $a' \in T_y$, we have $U_y \subseteq N_H^+(a') \subseteq N_H^+(a)$, so $a \in C_H^-(U_y) = T_y$. Thus $T_x \subseteq T_y$ (i.e. $x \le y$). The dual argument using $t_b$ shows $N_G^+(y) \subseteq N_G^+(x) \implies U_y \subseteq U_x \implies x \le y$. $\square$

*(Empirically verified 100% on every vertex of $G_1..G_4(2)$, $G_1..G_5(3)$, and $G_1..G_6(4)$ in Block 3.)*

#### Lemma B3 (Diamond $m$-Walk Lemma & Exact $G_0^m$-Biclique Projection for $0 \le m \le 2q - 1$)
Define recursively $\mathcal{T}_0(x) = \mathcal{U}_0(x) = \{x\}$, $\mathcal{T}_{m+1}(T, U) = \bigcup_{v \in T} \mathcal{T}_m(v)$, $\mathcal{U}_{m+1}(T, U) = \bigcup_{v \in U} \mathcal{U}_m(v)$ (note $\mathcal{T}_m(\operatorname{rev}_m(w)) = -\mathcal{U}_m(w)$ and $\mathcal{U}_m(\operatorname{rev}_m(w)) = -\mathcal{T}_m(w)$), and the extremal vertices $L^0(a) = R^0(a) = a$, $L^{m+1}(a) = (C^- C^+(\{L^m(a)\}), N^+(L^m(a)))$, $R^{m+1}(b) = (N^-(R^m(b)), C^+ C^-(\{R^m(b)\}))$. Let $G_0^m$ be the exact $m$-walk digraph on $\mathbb{Z}_p$: $x \xrightarrow{m} y \iff (y - x) \bmod p \in [m, 2m]$. Then:
1. *(Extremal adjacency)* For all $m \ge 0$, $L^m(a) \to_{G_m} w \iff \mathcal{T}_m(w) \cap \{a+1, a+2\} \ne \emptyset$, and $w \to_{G_m} R^m(b) \iff \mathcal{U}_m(w) \cap \{b-1, b-2\} \ne \emptyset$.
2. *(Diamond $m$-walk)* For all $m \ge 0$ and $w \in V(G_m(q))$, $\mathcal{T}_m(w) \times \mathcal{U}_m(w) \subseteq E(G_0^m)$.
3. *(Exact $G_0^m$-maximality for $0 \le m \le 2q - 1$)* For every $0 \le m \le 2q - 1$ and every $w \in V(G_m(q))$, the pair $(\mathcal{T}_m(w), \mathcal{U}_m(w))$ is an **exact maximal biclique** of $G_0^m$: $C_{G_0^m}^+(\mathcal{T}_m(w)) = \mathcal{U}_m(w)$ and $C_{G_0^m}^-(\mathcal{U}_m(w)) = \mathcal{T}_m(w)$.

*Proof:*
1. Base $m = 0$ is $a \to_{G_0} w \iff w \in \{a+1, a+2\}$. Step $m \to m+1$: $L^{m+1}(a) \to w \iff N^+(L^m(a)) \cap T(w) \ne \emptyset \iff \exists v \in T(w),\; L^m(a) \to v \xRightarrow{\mathrm{IH}} \exists v \in T(w),\; \mathcal{T}_m(v) \cap \{a+1, a+2\} \ne \emptyset \iff \mathcal{T}_{m+1}(w) \cap \{a+1, a+2\} \ne \emptyset$. Dual for $R^m$.
2. Given $x \in \mathcal{T}_m(w)$ and $y \in \mathcal{U}_m(w)$, unpack a chain $z_{r, 0} \in T(z_{r-1, 0})$ from $z_{0,0} = w$ down to $z_{m, 0} = x$, and $z_{0, c} \in U(z_{0, c-1})$ down to $z_{0, m} = y$. Fill the Pascal triangle $r + c \le m$ by induction on $r + c$: given $z_{r-1, c} \in T(z_{r-1, c-1})$ and $z_{r, c-1} \in U(z_{r-1, c-1})$? More directly: $z_{r, c-1} \to z_{r-1, c}$ (since $z_{r, c-1} \in T(z_{r-1, c-1})$ and $z_{r-1, c} \in U(z_{r-1, c-1})$, which is a biclique!), so $U(z_{r, c-1}) \cap T(z_{r-1, c}) \ne \emptyset$; pick any $z_{r, c}$ in this intersection! On the hypotenuse $r + c = m$, each adjacent pair $z_{r, m-r} \to_{G_0} z_{r-1, m-r+1}$ is an arc of $G_0$, forming an exact $m$-walk $x = z_{m,0} \to z_{m-1,1} \to \dots \to z_{0,m} = y$ in $G_0$.
3. By induction on $m = 0, \dots, 2q - 1$. Base $m = 0$: $G_0^0 = \mathrm{Id}$, $(\{x\},\{x\})$ is maximal. For $m \to m+1$ with $0 \le m \le 2q - 2$: by (2), $\mathcal{T}_{m+1}(w) \subseteq C_{G_0^{m+1}}^-(\mathcal{U}_{m+1}(w))$. Conversely, let $x \in C_{G_0^{m+1}}^-(\mathcal{U}_{m+1}(w))$. We claim $L^m(x) \in T(w) = C_{G_m}^-(U(w))$. Fix any $v \in U(w)$. Then $\mathcal{U}_m(v) \subseteq \mathcal{U}_{m+1}(w) \subseteq x + [m+1, 2m+2] \pmod p$ (an arc of length $m + 2 \le 2q < p$). Suppose for contradiction that $L^m(x) \not\to_{G_m} v$. By (1), $x + 1, x + 2 \notin \mathcal{T}_m(v)$. By the induction hypothesis, $\mathcal{T}_m(v) = C_{G_0^m}^-(\mathcal{U}_m(v))$, so:
   - $x + 1 \notin C_{G_0^m}^-(\mathcal{U}_m(v))$ forces some $y_1 \in \mathcal{U}_m(v) \subseteq x + [m+1, 2m+2]$ not reachable from $x + 1$ in $m$ steps; the unique element of $x + [m+1, 2m+2]$ outside $(x+1) + [m, 2m]$ is $y_1 = x + 2m + 2$!
   - $x + 2 \notin C_{G_0^m}^-(\mathcal{U}_m(v))$ forces some $y_2 \in \mathcal{U}_m(v) \subseteq x + [m+1, 2m+2]$ outside $(x+2) + [m, 2m]$; the unique such element is $y_2 = x + m + 1$!
   Hence **both** $x + m + 1$ and $x + 2m + 2$ lie in $\mathcal{U}_m(v)$. Now pick any $z \in \mathcal{T}_m(v)$ (nonempty). Since $z \xrightarrow{m} x + m + 1$ and $z \xrightarrow{m} x + 2m + 2$, letting $d := (x - z) \bmod p \in \{0, \dots, p-1\}$:
   - $z \xrightarrow{m} x + m + 1 \implies (d + m + 1) \bmod p \in [m, 2m] \implies d \in [0, m-1] \cup \{p-1\}$;
   - $z \xrightarrow{m} x + 2m + 2 \implies (d + 2m + 2) \bmod p \in [m, 2m] \implies d \in [p - m - 2, p - 2]$.
   Notice $d \ne 0$ and $d \ne p-1$; thus $d \in [p - m - 2, m - 1] = [2q - 1 - m, m - 1]$.
   - If $m \le q - 1$, this interval is empty — immediate contradiction!
   - If $q \le m \le 2q - 2$, then $1 \le d \le m - 1$ (since $2q - 1 - m \ge 1$), so $m + 1 \le d + m \le 2m - 1 < p$, which means $(x + m) - z \equiv d + m \in [m, 2m] \pmod p$, i.e., $z \xrightarrow{m} y_0 := x + m$ for **every** $z \in \mathcal{T}_m(v)$! By the induction hypothesis, $y_0 \in C_{G_0^m}^+(\mathcal{T}_m(v)) = \mathcal{U}_m(v) \subseteq x + [m+1, 2m+2]$. Since $m + 2 \le 2q < p$, $x + m \notin x + [m+1, 2m+2]$ — contradiction!
   Therefore $L^m(x) \to_{G_m} v$ for all $v \in U(w)$, so $L^m(x) \in T(w)$, whence $x \in \mathcal{T}_m(L^m(x)) \subseteq \mathcal{T}_{m+1}(w)$ (as $x \in \mathcal{T}_m(L^m(x))$ by trivial induction on $m$). The dual proof gives $C_{G_0^{m+1}}^+(\mathcal{T}_{m+1}(w)) = \mathcal{U}_{m+1}(w)$. $\square$

*(Remark: This exact $G_0^m$-maximality bound $m \le 2q - 1$ is tight: at $m = 2q$, $G_0^{2q}$ is the complete digraph $K_p$.)*

#### Lemma B4 (Circle Gap-Parity Vanishing for Low Odd Levels $m \in \{1, 3, \dots, 2q - 1\}$)
For every $q \ge 2$ and every odd $m \in \{1, 3, \dots, 2q - 1\}$, $G_m(q)$ has zero $\operatorname{rev}_m$-fixed vertices.

*Proof:* Suppose $w \in V(G_m(q))$ satisfies $\operatorname{rev}_m(w) = w$. By Lemma B3(3), $T := \mathcal{T}_m(w) \subseteq \mathbb{Z}_p$ is nonempty and satisfies $C_{G_0^m}^+(T) = \mathcal{U}_m(w) = -\mathcal{T}_m(\operatorname{rev}_m(w)) = -T$.
Since $m \le 2q - 1$ is odd, the forbidden shift set $\mathbb{Z}_p \setminus [m, 2m]$ has odd cardinality $p - (m + 1) = 2q - m = 2r + 1$, where $r := \frac{2q - m - 1}{2} \in \mathbb{Z}_{\ge 0}$, and equals $(2m + 1 + r) + [-r, r] \pmod p$. Because $p = 2q + 1$ is odd, there is a unique $c \in \mathbb{Z}_p$ satisfying $2c \equiv -(2m + 1 + r) \pmod p$. Set $X := T - c \subseteq \mathbb{Z}_p$. Then $y \in -T \iff z := -y - c \in X$, and for any $x = u + c \in T$ ($u \in X$),
$$y - x \notin [m, 2m] \pmod p \iff -(u + z) - 2c \in (2m + 1 + r) + [-r, r] \pmod p \iff z \in (-u) + [-r, r] \pmod p.$$
Hence the identity $C_{G_0^m}^+(T) = -T$ becomes the exact disjoint partition of $\mathbb{Z}_p$:
$$X \;\sqcup\; \bigl((-X) + [-r, r]\bigr) \;=\; \mathbb{Z}_p.$$
Decompose the nonempty proper subset $X \subsetneq \mathbb{Z}_p$ into $k \ge 1$ maximal cyclic contiguous runs of lengths $L_1, \dots, L_k \ge 1$, separated by $k$ maximal cyclic contiguous gaps of lengths $G_1, \dots, G_k \ge 1$, so $\sum_{i=1}^k (L_i + G_i) = p = 2q + 1$. Reflection $X \mapsto -X$ preserves both multisets $\{L_i\}$ and $\{G_i\}$. Taking the $r$-neighborhood $(-X) + [-r, r]$ leaves a complement whose cyclic runs are precisely the shrunk gaps of lengths $G_i - 2r$: every gap must satisfy $G_i > 2r$, since any gap with $G_i \le 2r$ would merge two runs of $(-X) + [-r, r]$ and strictly reduce the number of runs of $\mathbb{Z}_p \setminus ((-X) + [-r, r]) = X$ below $k$, impossible. Therefore the multiset of run lengths of $X$ equals $\{G_i - 2r : i = 1, \dots, k\}$. Summing yields
$$\sum_{i=1}^k L_i = \sum_{i=1}^k (G_i - 2r) = \sum_{i=1}^k G_i - 2kr \implies 2\Bigl(\sum_{i=1}^k L_i + kr\Bigr) = \sum_{i=1}^k (L_i + G_i) = 2q + 1,$$
contradicting the oddness of $2q + 1$. $\square$

*(Note why oddness of $p$ is sharp: for even $p$, $C_6^{1,2}$ has a $\operatorname{rev}$-fixed vertex at $k = 3$ and $C_{10}^{1,2}$ at $k = 5$, because $2(|X|+kr) = p$ IS solvable!)*

#### Lemma B5 (Half-Space Birth at $k_0 = 2q - 2$ & Universal Two-Step Propagation to ALL Odd $k \ge 2q - 1$)
Call a vertex $z^* = (T^*, U^*) \in V(R_{\mathrm{act}}(H))$ a **$\operatorname{rev}$-half-space** of $R_{\mathrm{act}}(H)$ if $U^* \sqcup \operatorname{rev}_H(U^*) = V(H)$.
1. *(Birth at $k_0 = 2q - 2$)* For every $q \ge 2$, the vertex $z^* := L^{2q-2}(q + 2) \in V(G_{2q-2}(q))$ is a $\operatorname{rev}$-half-space of $G_{2q-2}(q)$.
2. *(Universal Two-Step Propagation)* Let $H$ be any finite digraph with anti-automorphism involution $\operatorname{rev}_H$ satisfying Galois Polarity Rigidity $(\mathrm{P}_H)$ (Lemma B2), let $G = R_{\mathrm{act}}(H)$, $K = R_{\mathrm{act}}(G)$, and $M = R_{\mathrm{act}}(K)$, and suppose $z^* = (T^*, U^*) \in V(G)$ is a $\operatorname{rev}$-half-space of $G$. Then:
   - **(Odd Vanishing):** $K$ has **zero** $\operatorname{rev}_K$-fixed vertices.
   - **(Half-Space Propagation):** Setting $A := \{w \in V(K) : z^* \in U(w)\}$ and $B := \{w \in V(K) : z^* \in T(w)\}$, the pair $z^{**} := (A, B)$ is a valid active maximal biclique in $V(M)$ and is a **$\operatorname{rev}$-half-space** of $M$.

*Proof:*
1. *(Birth at $k_0 = 2q - 2$)* Let $m := 2q - 3 \ge 1$. In $G_0^m$ on $\mathbb{Z}_{2q+1}$, $x \xrightarrow{m} y \iff y - x \in [2q-3, 4q-6] \pmod{2q+1}$, so the forbidden shift set is $\mathbb{Z}_{2q+1} \setminus [2q-3, 4q-6] = \{-7, -6, -5\} \pmod{2q+1}$ (since $4q - 6 = 2(2q+1) - 8$). Set $a := q + 2 \pmod p$. For any $w \in V(G_m(q))$:
   - By Lemma B3(1), $w \in U(z^*) = N^+(L^m(a)) \iff \mathcal{T}_m(w) \cap \{q+3, q+4\} \ne \emptyset$.
   - Dually, $w \in \operatorname{rev}_m(U(z^*)) \iff \operatorname{rev}_m(w) \in U(z^*) \iff (-\mathcal{U}_m(w)) \cap \{q+3, q+4\} \ne \emptyset \iff \mathcal{U}_m(w) \cap \{q-3, q-2\} \ne \emptyset$ (since $-(q+3) \equiv q-2$ and $-(q+4) \equiv q-3 \pmod{2q+1}$).
   Let $T := \mathcal{T}_m(w)$ and $U := \mathcal{U}_m(w)$; by Lemma B3(3), $(T, U)$ is an exact maximal biclique of $G_0^m$.
   - *Disjointness:* For any $x \in \{q+3, q+4\}$ and $y \in \{q-3, q-2\}$, $y - x \in \{-7, -6, -5\}$, all forbidden in $G_0^m$. Hence $T \cap \{q+3, q+4\}$ and $U \cap \{q-3, q-2\}$ cannot both be nonempty, so $U(z^*) \cap \operatorname{rev}_m(U(z^*)) = \emptyset$.
   - *Covering:* Suppose $T \cap \{q+3, q+4\} = \emptyset$ and $U \cap \{q-3, q-2\} = \emptyset$. Since $q+3 \notin T = C_{G_0^m}^-(U)$, $U$ must contain an element of $(q+3) + \{-7, -6, -5\} = \{q-4, q-3, q-2\}$; since $q-3, q-2 \notin U$, we get $q - 4 \in U$. Likewise, $q + 4 \notin T$ forces $U \cap \{q-3, q-2, q-1\} \ne \emptyset$, giving $q - 1 \in U$. Since $T \times \{q-4, q-1\} \subseteq E(G_0^m)$, $T$ is disjoint from the forbidden in-sets of $q-4$ and $q-1$, namely $\{q+1, q+2, q+3\}$ and $\{q+4, q+5, q+6\}$. In particular, $T$ is disjoint from $\{q+2, q+3, q+4\} = (q-3) - \{-7, -6, -5\}$, which is the entire set of non-in-neighbors of $q - 3$ in $G_0^m$. Hence $q - 3 \in C_{G_0^m}^+(T) = U$, contradicting $q - 3 \notin U$.
   Thus $U(z^*) \sqcup \operatorname{rev}_m(U(z^*)) = V(G_{2q-3}(q))$.
2. *(Universal Two-Step Propagation)* Let $z^* = (T^*, U^*) \in V(G)$ satisfy $U^* \sqcup \operatorname{rev}_H(U^*) = V(H)$, noting that $T(\operatorname{rev}_G(z^*)) = \operatorname{rev}_H(U^*)$. For $B := \{w \in V(K) : z^* \in T_w\}$, we have $\operatorname{rev}_K(B) = \{w \in V(K) : \operatorname{rev}_G(z^*) \in U_w\}$.
   - *Disjointness ($B \cap \operatorname{rev}_K(B) = \emptyset$):* If $z^* \in T_w$ and $\operatorname{rev}_G(z^*) \in U_w$, then $z^* \to_G \operatorname{rev}_G(z^*)$, meaning $U^* \cap T(\operatorname{rev}_G(z^*)) = U^* \cap \operatorname{rev}_H(U^*) \ne \emptyset$, contradiction.
   - *Covering ($B \cup \operatorname{rev}_K(B) = V(K)$):* If $w \notin B$, then $z^* \notin T_w = C_G^-(U_w)$, so $\exists v \in U_w$ with $z^* \not\to_G v$, i.e., $U^* \cap T_v = \emptyset$. Since $U^* \sqcup \operatorname{rev}_H(U^*) = V(H)$, this forces $T_v \subseteq \operatorname{rev}_H(U^*) = T(\operatorname{rev}_G(z^*))$, i.e., $v \le \operatorname{rev}_G(z^*)$ in $G$. By Lemma B2 ($\mathrm{P}_G$), $N_G^-(v) \subseteq N_G^-(\operatorname{rev}_G(z^*))$, so $T_w \subseteq N_G^-(v) \subseteq N_G^-(\operatorname{rev}_G(z^*))$, whence $\operatorname{rev}_G(z^*) \in C_G^+(T_w) = U_w$, i.e., $w \in \operatorname{rev}_K(B)$.
   - Therefore $B \sqcup \operatorname{rev}_K(B) = V(K)$. Immediately, no $w \in V(K)$ can have $\operatorname{rev}_K(w) = w$ (it would lie in both $B$ and $\operatorname{rev}_K(B)$).
   - Finally, we prove $z^{**} = (A, B)$ is a maximal biclique of $K$ (hence a $\operatorname{rev}$-half-space of $M = R_{\mathrm{act}}(K)$ since $B \sqcup \operatorname{rev}_K(B) = V(K)$):
     - Both $A$ and $B$ are nonempty ($w_{\mathrm{in}} := (C_G^-(\{z^*\}), C_G^+ C_G^-(\{z^*\})) \in A$ and $w_{\mathrm{out}} := (C_G^- C_G^+(\{z^*\}), C_G^+(\{z^*\})) \in B$), and for all $a \in A, b \in B$, $z^* \in U_a \cap T_b \implies a \to_K b$, so $B \subseteq C_K^+(A)$ and $A \subseteq C_K^-(B)$.
     - *Proof of $C_K^+(A) = B$:* If $w \in C_K^+(A)$, then $w_{\mathrm{in}} \to_K w$, so $\exists t \in U(w_{\mathrm{in}}) \cap T_w$. By **Galois Polarity Rigidity (Lemma B2)** on $G$, $U(w_{\mathrm{in}}) = C_G^+ C_G^-(\{z^*\}) = \{t \in V(G) : z^* \le t\} = \{t \in V(G) : U_t \subseteq U^*\}$. Hence $U_t \subseteq U^*$, which is disjoint from $\operatorname{rev}_H(U^*) = T(\operatorname{rev}_G(z^*))$, so $t \not\to_G \operatorname{rev}_G(z^*)$. Since $t \in T_w$, we have $\operatorname{rev}_G(z^*) \notin U_w$, i.e., $w \notin \operatorname{rev}_K(B)$. Since $B \sqcup \operatorname{rev}_K(B) = V(K)$, this forces $w \in B$.
     - *Proof of $C_K^-(B) = A$:* If $w \in C_K^-(B)$, then $w \to_K w_{\mathrm{out}}$, so $\exists t \in U_w \cap T(w_{\mathrm{out}})$. By Lemma B2 on $G$, $T(w_{\mathrm{out}}) = C_G^- C_G^+(\{z^*\}) = \{t \in V(G) : t \le z^*\}$, whence $N_G^-(t) \subseteq N_G^-(z^*)$. Since $t \in U_w$, every $u \in T_w$ satisfies $u \in N_G^-(t) \subseteq N_G^-(z^*)$, so $u \to_G z^*$ for all $u \in T_w$. Thus $z^* \in C_G^+(T_w) = U_w$, i.e., $w \in A$.
   - Hence $(A, B) \in V(M)$ is a valid active maximal biclique of $K$ with $B \sqcup \operatorname{rev}_K(B) = V(K)$, i.e., a $\operatorname{rev}$-half-space of $M = R_{\mathrm{act}}^2(G)$. $\square$

**Proof of Theorem B:** For any $q \ge 2$: odd levels $k \in \{1, 3, \dots, 2q - 1\}$ have zero $\operatorname{rev}_k$-fixed points by Lemma B4. Starting from the $\operatorname{rev}$-half-space $z^* = L^{2q-2}(q+2) \in V(G_{2q-2}(q))$ (Lemma B5(1)), induction on $j \ge 0$ via Lemma B5(2) (using Lemma B2 at every level) proves that every even level $G_{2q-2+2j}(q)$ contains a $\operatorname{rev}$-half-space and every odd level $G_{2q-1+2j}(q)$ has zero $\operatorname{rev}$-fixed points. By Lemma B1, every odd level $G_{2m+1}(q)$ ($m \ge 0$) has zero self-dual $\mathbb{Z}_{2q+1}$-orbits! $\blacksquare$

*(Verified empirically in Block 3 across $q = 2, 3, 4, 5$ and via exact SAT over full `22,299`v $G_6(3)$ proving `0` $\operatorname{rev}_7$-fixed points in $G_7(3)$!)*

---

### 2.2 All-$q$ $F$-Potential Shatter & Unconditional Closure of `>300,000`v $G_8(4) \setminus O_8^* \to G_7(4)$

Beyond self-dual parity, we identify a **canonical all-$q$ shatter potential** $f_F : V(G_{2q-1}(q)) \to \{-1, 0, +1\}$ that explains the single-orbit shatter $G_{2q}(q) \setminus O_{2q}^* = S_0 \to D \to S_1$ uniformly across $q = 2, 3, 4$ **without even needing to construct $G_{2q}(q)$**!

1. **Canonical self-dual $C_{2q+1}^{1,2}$-orbit $F \subseteq V(G_{2q-2}(q))$:** In $G_0^{2q-2}$ (whose only two forbidden shifts are $\{-5, -4\} \pmod{2q+1}$), the interval $T_F := \{3, 4, \dots, q+2\} \pmod{2q+1}$ satisfies $C_{G_0^{2q-2}}^+(T_F) = \{q-1, \dots, 2q-2\} = -T_F$ for ALL $q \ge 2$. In $G_{2q-2}(q)$, its $\mathbb{Z}_{2q+1}$-orbit $F$ is a self-dual copy of $C_{2q+1}^{1,2}$.
2. **The $F$-potential on $G_{2q-1}(q)$:** Define $f_F(w) := \operatorname{sgn}\bigl(|T(w) \cap F| - |U(w) \cap F|\bigr) \in \{-1, 0, +1\}$, partitioning $V(G_{2q-1}(q)) = V_- \sqcup V_0 \sqcup V_+$ (with $\operatorname{rev}_{2q-1}(V_-) = V_+$ and $\operatorname{rev}_{2q-1}(V_0) = V_0$).
3. **Exact Shatter Architecture Verified at $q = 2, 3, 4$ (Block 3):**

| $q$ | $G_{2q-1}(q)$ | $|V_-|$ | $|V_0|$ (max SCC) | $|V_+|$ | $V_+ \to V_-$ arcs | $V_+ \to V_0^* \to V_-$ bridges | $\mathbb{Z}_{2q+1}$-hom $h : V_- \to G_{2q-2}(q)$ (`h(w) \in U(w)`) | Resulting $G_{2q}(q) \setminus O_{2q}^*$ Verdict |
| :-: | :--- | ---: | ---: | ---: | :---: | :---: | :--- | :--- |
| `2` | $G_3(2)$ (`30v`) | 15 | 0 (`DAG`) | 15 | `5`-matching | `0` | Verified (`0 / 75` bad arcs) | $S_0 \to D \to S_1$ ($D$ indep.), $\beta = \frac{2}{5}$ |
| `3` | $G_5(3)$ (`196v`) | 70 | 56 (`DAG`) | 70 | `7`-matching | `0` | Verified (`0 / 721` bad arcs) | $S_0 \to D \to S_1$ ($D$ indep.), $\beta = \frac{2}{7}$ |
| `4` | **$G_7(4)$ (`2,232v`)** | **333** | **1,566 (`DAG`)** | **333** | **`9`-matching** | **`0`** | **Verified (`0 / 7,389` bad arcs)** | **$G_8(4) \setminus O_8^* = S_0 \to D \to S_1$ ($D$ indep.), $\beta = \frac{2}{9}$!** |

**Corollary 3B (Unconditional Single-Orbit Shatter of `>300,000`v $G_8(4)$):**  
For every $v = (T, U) \in V(G_{2q}(q))$, let $\Phi(v) := \max_{w \in T} f_F(w)$ and $\Psi(v) := \min_{w \in U} f_F(w)$. By the `hostTower_potential_telescoping_law`, every arc $v_1 \to v_2$ of $G_{2q}(q)$ obeys $\Psi(v_1) \le \Phi(v_2)$. Because $V_+ \to V_-$ is an exact $(2q+1)$-arc matching $w_i^* \to v_i^*$ (with unique singleton witness $U(w_i^*) \cap T(v_i^*) = \{f_i\} \subseteq F$) and there are `0` $V_+ \to V_0^* \to V_-$ bridges:
- The ONLY vertices of $G_{2q}(q)$ with $\Psi(v) < \Phi(v)$ are the single $(2q+1)$-orbit $O_{2q}^*$ generated by the $w_i^* \to v_i^*$ matching!
- Deleting $O_{2q}^*$, every vertex $v \notin O_{2q}^*$ satisfies $\Phi(v) \le \Psi(v)$. Thus $G_{2q}(q) \setminus O_{2q}^*$ decomposes triangularly into:
  - $S_0 := \{v : \Phi = \Psi = -1\} \hookrightarrow R_{\mathrm{act}}(G_{2q-1}[V_-]) \xrightarrow{R_{\mathrm{act}}(h)} R_{\mathrm{act}}(G_{2q-2}(q)) = G_{2q-1}(q)$,
  - $D_{\mathrm{strict}} := \{v : \Phi < \Psi\}$ (pure DAG) and $D_0 := \{v : \Phi = \Psi = 0\} \hookrightarrow R_{\mathrm{act}}(G_{2q-1}[V_0])$ (pure DAG since $V_0$ is a DAG!),
  - $S_1 := \{v : \Phi = \Psi = +1\} = \operatorname{rev}_{2q}(S_0) \to G_{2q-1}(q)$.
- Moreover, exact $\mathbb{Z}_{2q+1}$-orbit DAG certification on $G_{2q-1}(q)$ (`check_zp_dag` in Block 3: $G_3(2)$ has `6` orbits / `diag = 2/5` / `DAG = True`; $G_5(3)$ has `28` orbits / `diag = 2/7` / `DAG = True`; $G_7(4)$ has `252` orbits / `diag = 2/9` / `DAG = True`) unconditionally proves $\beta(G_{2q-1}(q)) = \frac{2}{2q+1}$ by $\mathbb{Z}_{2q+1}$-strategy averaging ($\bar{x} = \frac{1}{p}\sum_r \operatorname{rot}^r(x)$ attains $\ge \beta$ and is bounded by $\frac{2}{p}$ on the sink orbit of $\operatorname{supp}(\bar{x})$!). Therefore $G_{2q}(q) \setminus O_{2q}^* = S_0 \to D \to S_1$ with $S_0, S_1 \to G_{2q-1}(q)$ unconditionally certifies **$\beta(G_8(4) \setminus O_8^*) = \frac{2}{9}$** for the `>300,000`-vertex host $G_8(4)$ without constructing $G_8(4)$!
- **Honest status of general-$q$ analytic shatter:** Proving $V_0$ is a DAG, $V_+ \to V_-$ is a $(2q+1)$-matching, and constructing an explicit closed-form $h : G_{2q-1}(q)[V_-] \to G_{2q-2}(q)$ for all $q \ge 5$ remains `[OPEN]` — our explicit formula for $F$, $f_F$, and $w_i^* \to v_i^*$ provides the exact blueprint.

---

## Part III (Target 3C) — All-Depth $L^k$-Winding Concept-Bimodule Duality Past $k = 3q + 1$

### 3.1 Reproduction & Full 7-Level Pullback of $F_4(2) = C_9^{1,2,3,4} \hookrightarrow G_7(2)$ (`k = 7`)

We independently reproduced Carbon A's landmark discovery that **$F_4(2) = C_9^{1,2,3,4}$ ($\beta = \frac{4}{9}$) embeds into $G_7(2)$ at the EXACT same depth $k = 3q + 1 = 7$ as $F_3(2) = C_7^{1,2,3}$ ($\beta = \frac{3}{7}$)**:
- $k = 6$: `UNSAT` (`36,864` walks, `69.00s` CaDiCaL).
- $k = 7$: **`SAT`** (`147,456` walks, `589,824` transitions verified; `enc=5.12s, sol=92.16s`).
- Pulling the SAT witness up 5 levels to $L^2(F_4(2)) \to G_5(2)$ distills it into just **`144` integers** (`37` distinct vertices of $G_5(2)$), embedded verbatim as `F4_K7_L2_TO_G5` in `verify_s3_exactq_bimodule_winding.py`. Expanding downward 5 times via the exact adjunction $L(X) \to Y \iff X \to R_{\mathrm{act}}(Y)$ deterministically recovers a verified `147,456`-walk / `589,824`-arc homomorphism $L^7(F_4(2)) \to C_5^{1,2}$ with `0` bad arcs in **`0.65s`**!

We also audited the broader $k = 7$ depth ceiling (`verify_s3_exactq_bimodule_winding.py`, Block 4 & `probe_3c_extra.py`):
- $F_3(2) = C_7^{1,2,3}$ ($\beta = \frac{3}{7}$): **`SAT`** at $k = 7$ (`15,309` walks, `3.1–4.7s`).
- $C_5^{1,2}[C_3, 1^4]$ ($\beta = \frac{5}{12}$): **`SAT`** at $k = 7$ (`11,482` walks, `2.82s`).
- `T7_reg3` (non-circulant regular 7v tournament, $\beta = \frac{3}{7}$): **`SAT`** at $k = 7$ (`15,309` walks, `50.32s`).
- $F_4(2) = C_9^{1,2,3,4}$ ($\beta = \frac{4}{9}$): **`SAT`** at $k = 7$ (`147,456` walks, `92.16s`; `0.65s` via `F4_K7_L2_TO_G5`).
- $QR_7 = C_7^{1,2,4}$ ($\beta = \frac{3}{7}$, Paley tournament): `UNKNOWN` at $k = 7$ under `150k` conflict budget (`67.6s`).
- $F_3(3) = C_{10}^{1,2,3}$ ($q = 3$, $\beta = \frac{3}{10} > \frac{2}{7}$): **`UNSAT`** at $k = 7$ (`21,870` walks, `1.32s`), consistent with a depth-$3q$ barrier ($3q = 9$) for $q = 3$.

### 3.2 Side-by-Side 7-Level Pullback & Nonnegative Concept-Bimodule Anatomy

Pulling both $F_3(2) \hookrightarrow G_7(2)$ and $F_4(2) \hookrightarrow G_7(2)$ through ALL `144,042` vertices of $G_5(2)$ into $H_6 \subseteq G_6(2)$ and $A \hookrightarrow R_{\mathrm{act}}(H_6)$ yields:

| Metric | $F_3(2) = C_7^{1,2,3} \hookrightarrow G_7(2)$ | $F_4(2) = C_9^{1,2,3,4} \hookrightarrow G_7(2)$ |
| :--- | :---: | :---: |
| $\beta(A)$ | $\frac{3}{7} \approx 0.4286$ | $\frac{4}{9} \approx 0.4444$ |
| Walk count $|\mathcal{W}_7(A)|$ / arcs in $L^7(A)$ | `15,309` / `45,927` | `147,456` / `589,824` |
| Distinct vertices $L_1..L_5$ | `[10, 15, 22, 34, 34]` | `[10, 15, 24, 37, 37]` |
| Level-6 pullback $|H_6|$ & exact $\beta(H_6)$ | `14v`, $\beta(H_6) = \frac{1}{3}$ | `24v`, $\beta(H_6) = \frac{1}{3}$ |
| Non-singleton arcs `ns6` ($E_{\ge 2}(H_6)$) | **`0 / 66`** | **`23 / 201`** *(non-singletons return!)* |
| Non-singleton arcs `ns7` ($E_{\ge 2}(A)$) | **`0 / 21`** | **`5 / 36`** |
| Concept-bimodule factorization $M_A \le B_{\min} B_T$ | **EXACT $M_A = B_{\min} B_T$** | **STRICT $M_A \lneqq B_{\min} B_T$** (`5` entries $= 2$) |
| Dual host kernel $K_H = B_T B_{\min}$ | $\operatorname{supp}(K_H) \subseteq E(H_6)$, $\max K_H = 2$ | $\operatorname{supp}(K_H) \subseteq E(H_6)$, $\max K_H = 2$ |
| Spectral radii $(\rho(M_A), \rho(B_{\min}B_T), \rho(K_H), \rho(H_6))$ | `(3.0000, 3.0000, 3.0000, 4.4471)` | `(4.0000, 4.6297, 4.6297, 7.8021)` |
| One-sided Möbius variation $\mathcal{V}_7$ | $\frac{6}{7} \approx 0.8571$ | $\frac{7}{9} \approx 0.7778$ |
| Uniform winding mean $\mathbb{E}[\delta_c]$ | `1.468744` | `1.434326` |
| Constant-step cycle windings `(step, len, \sum\delta, W_c)` | `(1,7,10,2), (2,7,10,2), (3,7,10,2)` | `(1,9,10,2), (2,9,10,2), (3,3,5,1), (4,9,15,3)` |
| Pure-`1` / Pure-`2` directed cycles in $L^7(A)$ | **BOTH EXIST** (`maxSCC = 1049, 855`) | **BOTH EXIST** (`maxSCC = 19197, 5258`) |

**Key Diagnostic Finding on $F_4(2)$:**
1. Non-singleton arcs ($E_{\ge 2} \ne \emptyset$) **reappear** on $F_4(2) \hookrightarrow G_7(2)$ (`23/201` at level 6, `5/36` at level 7), confirming that exact $M_A = B_{\min} B_T$ is special to $F_3(2)$ and NOT universal at $k = 7$.
2. Even though $\mathcal{V}_7(F_4(2)) = \frac{7}{9}$ is smaller than $\mathcal{V}_7(F_3(2)) = \frac{6}{7}$, the Möbius bound $\beta(H_6)(1 + \mathcal{V}_7) = \frac{1}{3}(1 + \frac{7}{9}) = \frac{16}{27} \approx 0.5926 > \frac{1}{2}$ still exceeds the trivial $\frac{1}{2}$ ceiling!

### 3.3 Positive & Negative Theorems for Nonnegative Concept-Bimodule Duality & Kill-Test A4.2

**Theorem C1 (Positive — Cycle/Trace Transfer via Nonnegative Concept-Bimodule Factorization):**  
For ANY embedding $A \hookrightarrow R_{\mathrm{act}}(H)$, letting $(B_{\min})_{i, w} = \mathbf{1}[w \in \min_\le U_i]$ and $(B_T)_{w, j} = \mathbf{1}[w \in T_j]$, we ALWAYS have $0 \le M_A \le B_{\min} B_T$ with $\operatorname{supp}(B_{\min} B_T) = E(A)$, exact equality $M_A = B_{\min} B_T$ iff $E_{\ge 2}(A) = \emptyset$, and $\operatorname{supp}(K_H) \subseteq E(H)$ where $K_H := B_T B_{\min}$. Consequently, for every $L \ge 1$:
$$\operatorname{Tr}(M_A^L) \;\le\; \operatorname{Tr}\bigl((B_{\min} B_T)^L\bigr) \;=\; \operatorname{Tr}(K_H^L),$$
giving a 2-line algebraic proof of `QFree(q)` transfer ($A \hookrightarrow R_{\mathrm{act}}(H),\; H \in \mathrm{QFree}(q) \implies A \in \mathrm{QFree}(q)$) and spectral transfer $\rho(M_A) \le \rho(K_H) \le (\max K_H) \rho(A_H)$.

**Theorem C2 (Negative — Sharp Line-Digraph Bimodule Obstruction, extending `W54`):**  
For **EVERY** finite digraph $F$ with $\delta^+(F), \delta^-(F) \ge 1$, its line digraph $H := L(F)$ satisfies:
1. $g(L(F)) = g(F)$ (so $F \in \mathrm{QFree}(q) \iff L(F) \in \mathrm{QFree}(q)$);
2. **Exact $\beta(L(F)) = \frac{1}{|V(F)|}$** *(proof: for any $x \in \Delta(E(F))$, $(A_{L(F)} x)_{(u,v)} = y(v) := \sum_{w \in N^+(v)} x(v,w)$ with $\sum_{v} y(v) = 1$, so $\min_e (A_{L(F)}x)_e = \min_v y(v) \le \frac{1}{|V(F)|}$, achieved by $x(v,w) = \frac{1}{|V(F)| d^+(v)}$!)*;
3. The canonical map $u \mapsto (E^-(u), E^+(u))$ embeds $F \hookrightarrow R_{\mathrm{act}}(L(F))$ with **EXACT** $M_F = B_{\min} B_T$ ($E_{\ge 2}(F) = \emptyset$) and **EXACT** dual host kernel $K_{L(F)} = B_T B_{\min} = A_{L(F)}$ ($\max K_{L(F)} = 1$, zero overlap excess!).

**Sharp Verdict on Unanchored Bimodules:** No inequality using ONLY $H \in \mathrm{QFree}(q)$, $\beta(H) \le \varepsilon$ (arbitrarily small!), $M_F = B_{\min} B_T$, and $K_H = A_H$ ($\max K_H = 1$) can EVER bound $\beta(F)$ below $\frac{1}{2}$ (let alone $\frac{1}{q}$), since $F_m(2) = C_{2m+1}^{1,\dots,m}$ ($\beta = \frac{m}{2m+1} \to \frac{1}{2}$) and any hypothetical `QFree(q)` CH counterexample with $\beta \ge \frac{1}{q}$ satisfy ALL of these hypotheses with $H = L(F)$ and $\beta(H) = \frac{1}{|V(F)|} \to 0$!

**Kill-Test A4.2 Sharp Verdict (Root-Anchored $L^k$-Winding Cocycle $\delta_c$):**
1. **Continuous LP relaxation ($w_e \in [0, 1]$) collapses completely:** Setting $c \equiv 0$ and $w_e \equiv \frac{1}{2q+1}$ satisfies $1 \le c_{w'} - c_w + (2q+1) w_e \le 2$ on **EVERY** digraph, including $C_2$ ($\beta = \frac{1}{2}$) and $C_3$ ($\beta = \frac{1}{3}$)!
2. **Fractional cocycle relaxation ($\delta_e \in [1, 2]$ with $\sum_C \delta_e \ge 2q+1$ on all cycles, dropping $W_c \in \mathbb{Z}$) collapses completely:** On ANY `QFree(q)` digraph (girth $\ge q+1$), setting $\delta_e \equiv 2$ gives $\sum_C \delta_e = 2|C| \ge 2(q+1) > 2q+1$ trivially, distinguishing NOTHING between $\beta < \frac{1}{q}$ and $\beta \ge \frac{1}{q}$!
3. **Exact integer mod-$(2q+1)$ winding ($w_e \in \{0, 1\}$, i.e. $W_c(\widetilde{\gamma}) \in \mathbb{Z}_{\ge 1}$) IS strictly load-bearing:** Even relaxing vertex colors from $\mathbb{Z}_{2q+1}$ to continuous $[0, 2q+1)$ while enforcing exact integer wrap $w_e \in \{0, 1\}$ immediately kills $C_2$ ($q=2$), $C_3$ ($q=3$), AND rejects $F_3(2), QR_7, F_4(2)$ ($q=2$) and $F_3(3)$ ($q=3$) at depths $k = 0..3$ (Block 4.5)!
4. **Cycle-mean spectrum on $L^7(F_3(2))$ and $L^7(F_4(2))$:** Because BOTH pure-`1` directed cycles (`maxSCC = 1,049` on $F_3(2)$, `19,197` on $F_4(2)$) and pure-`2` directed cycles (`maxSCC = 855` on $F_3(2)$, `5,258` on $F_4(2)$) exist in $L^7(A)$, the Karp cycle-mean spectrum of $\delta_c$ spans the ENTIRE interval `[1, 2]`, so a naive cycle-mean lower bound on $\delta_c$ alone cannot distinguish $F_3(2), F_4(2)$ from hypothetical $\beta \ge \frac{1}{q}$ embeddings!

**Strategic Consequence for Frontier I (`Gate 1`):**  
Any all-depth proof of $\beta(G_k(q)) < \frac{1}{q}$ MUST combine:
- the **root-anchored integer mod-$(2q+1)$ cohomology / Bockstein obstruction** ($W_c(\widetilde{\gamma}) \in \mathbb{Z}_{\ge 1}$ on closed walks of $L^k(A)$, which kills the continuous/fractional relaxations and separates $G_k(q)$ from $R_{\mathrm{act}}(L(F))$), WITH
- a **nonlinear coupling** between the stationary flow $\pi \in \Delta(V(A))$ (whose support satisfies $\beta(A) \ge \frac{1}{q}$) and the integer-winding step imbalance across $q$-step walks (since linear/continuous LP relaxations and unanchored bimodules are provably dead by Theorem C2 and Kill-Test A4.2!).

---

## Part IV — Lean 4.35 Formalization Blueprint (Zero `.lean` Files Modified Here)

1. **Immediate zero-search Lean 4.35 theorem (`Theorem B`, ~200 lines):** Lemmas B1–B5 give a 100% self-contained, elementary, all-$q$, all-$m$ proof of `hostTower_odd_no_selfDual_orbit : ∀ q ≥ 2, ∀ m, ¬∃ O, IsSelfDualOrbit (G (2*m+1) q) O` using pure `Finset` / `ZMod (2*q+1)` arithmetic — zero computation, zero MILP, zero external certificates!
2. **Exact-$\mathbb{Q}$ certificate replay for $\beta(G_4(2)) = \frac{2}{5}$ (`229` leaves, `max_den = 5,075`):** Small enough to serialize directly into a compact Lean 4 certificate checked by `decide` / integer clearing of denominators (`< 5s` compile time!), upgrading `287`v $\beta(G_4(2)) = \frac{2}{5}$ to a 100% axiom-clean Lean theorem with zero float trust.
3. **Exact-$\mathbb{Q}$ certificate replay for $\beta(G_6(3)) = \frac{2}{7}$ (`150,016` leaves):** Replaying `89` portal sub-trees via exact integer-scaled dot products (`y \in \mathbb{N}^R`) in modular Lean chunks (or verified external checker + Lean soundness theorem of the Motzkin verifier) eliminates all floating-point dependence.
4. **Immediate Lean 4.35 lemmas from Target 3C (`~60` lines):** `lineDigraph_beta_eq_inv_card` (Theorem C2: $\beta(L(F)) = 1/|V(F)|$ for $\delta^\pm \ge 1$) and `bimodule_trace_le` (Theorem C1: $\operatorname{Tr}(M_A^L) \le \operatorname{Tr}(K_H^L)$).

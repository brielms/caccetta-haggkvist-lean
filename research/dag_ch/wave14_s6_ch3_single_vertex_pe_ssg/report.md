# Wave 14 Slot 6 (`Gemini Neon XHigh`) — Frontier II (`Live Gates 7, 8, & 9`: Single-Vertex Balance, Cyclic `PE`, & `M_avg^(3)`) + Frontier I (`Live Gate 5`: `¬StrictSubsetGrowthK k` & Orbit-Neutral Pencil)

**Date:** 2026-12-25  
**Scope:** Day-1 falsifiable kill-tests (`6A`, `6B`, `6C`), surgical audit of Carbon B Cycle 2 Blueprints 2 & 4, Lean-ready structural rigidity and closure theorems for `Live Gates 5, 7, 8, & 9`, and cyclic `PE` / `M_avg^(3)` breakthroughs attacking `W50` (`Shared-Ball Cycle-DAG Overlap`).  
**Verification Script:** `verify_s6_svb_pe_ssg.py` (self-contained, deterministic, `python -u -B -W error`, `EXIT=0`, `0` warnings).

---

## 0. Executive Scorecard & Headline Verdicts

| Target / Live Gate | Status | Key Breakthrough / Empirical Verdict |
|---|---|---|
| **Test 6A / `Live Gate 9`** (`M(3/2) 1 = 2 e_r`, `(SVB-RELAX)`, `PKER(3/2)`) | **[VERIFIED — 0 WITNESSES]** + **[PROVED — LEAN-READY]** | **0 witnesses** across `QFree(3)` (exhaustive UNSAT $n \le 9$; bounded-time $n \le 24$; 2-/3-orbit $\mathbb{Z}_L$-lifts UNSAT $L \le 12$ / $n \le 24$, 0 hits up to $n = 48$) **AND** across `QFree(2)` (3-cycles allowed! Exhaustive UNSAT $n \le 8$; bounded-time $n \le 18$; 2-orbit lifts UNSAT $L \le 10$ / $n \le 20$, 0 hits up to $n = 48$). Proved **Suite 1 Rigidity** (`Thms 1A–1C`, all on `QFree(2)`!): SC reduction, $\delta^+ \ge 2$, $\Delta^+ \ge 3$, $\mathrm{fvs} \ge 2$, $\mathrm{fas} \ge 3$, $d$-out-regular `QFree(d)` exclusion, and exact **Markov TT-Density Floor (`markov_tt_density_floor_m32`)**. |
| **Test 6B / `Live Gates 7 & 8`** (`PE`, `M_avg^(3)`, `Conj Slot7-C1`, Breaking `W50`) | **[VERIFIED — 0 VIOLATIONS]** + **[PROVED — LEAN-READY]** | **0 violations** on `M_avg^(3)`, `M(1)`, `10^6:1` interior-normalized `PE`, and `Conj Slot7-C1` across all 13 sawtooth / `D21` / prime cyclic-$I_D$ / TT-free `QFree(4)` benchmarks. Proved **Suite 2**: (i) **`QFree(3)` FAS-Opening `PE` Restoration Identity** (`Thm 2A`, **zero $N_2(D_0)$ loss** + 100% disjoint $N_2^{\mathrm{bwd}}$, neutralizing `W50`'s mask-loss obstruction on `QFree(3)`); (ii) **3-line Full `PE` on ALL weighted $C_4$ & $C_4[\overline{K}_{s_r}]$** (`Thm 2B(i)`); (iii) **12-line Full `PE` on ALL weighted $C_5$ & $C_5[\overline{K}_{s_r}]$** (`Thm 2B(ii)`, **first odd-cycle non-bipartite `QFree(4)` Full `PE` proof!**); (iv) **Lexicographic Nonpositive-Core `PE` Lift** (`Thm 2B(iii)`); (v) **Exact 3-Orbit Closed-Form `M(c)` Dual** on ALL `D21(m, h)` ($m \ge 1, h \ge 3m+1, c \in [\frac{1}{2}, \frac{3}{2}]$) + all sawtooths (`Thm 2C`). |
| **Test 6C / `Live Gate 5`** (Orbit-Neutral Pencil & `¬StrictSubsetGrowthK k`) | **[VERIFIED — 0 VIOLATIONS]** + **[PROVED — LEAN-READY]** | **0 violations** across all 4 generalized pencils `(H_k, A), (H_k^T, A), (H_k^T, A^T), (H_k, A^T)` (exact `k.000000` on all sawtooths `W13-Om3-80, D_66, S_3..S_8`, exact $\ge k$ on `D42/D54/D59`, exact positive-weight & independent-set blowup invariance, 4-way distinct on asymmetric `QFree(3)`). Proved **Suite 3**: exact `Thm B4.1+`, **corrected `(SSG-EXACT)` identity**, **10-line universal cyclic-block blowup `¬SSG(q)` closure**, **out-twin closure monotonicity** (refuting the minimal singleton-`SSG(3)` blocker $C_4[\overline{K}_3]$), and **10-line universal $\delta^+ \ge 2$ AND $\delta^- \ge 2$ exclusions** for `Live Gate 5` ($k \ge 3$). |

### Three Surgical Audit Corrections to Carbon B Cycle 2 Report (`[AUDIT CORRECTION]`)

Before pushing proofs to Lean, we audited every theorem statement in `research/dag_ch/cycle2_carbon_ch3_and_sawtooth_immune/report.md` (Blueprints 2 & 4) against `LeanCH/DATG/` and found **three exact discrepancies** that must be corrected before formalization:

1. **Missing `-|B|` term in Carbon B Eq. `(SSG-EXACT)` (Blueprint 4, Section 2.4):**  
   Carbon B wrote $|C \setminus B| + |B \cap C| < (k-1)|B \setminus U| - (k-1)|U \setminus B|$ as equivalent to $(k-1)|U| + |C| < k|B|$. This omits $-|B|$ (e.g., on $C_4$ with $k = 3$ and $U = \{0\}$, $|U|=1, B=\{1\}, C=\{2,3\}$, so $(k-1)|U|+|C|-k|B| = 1$, whereas Carbon B's expression gives $2 + 0 - 2 + 2 = 2$, off by $+|B| = 1$).  
   **Exact Corrected Identity `(SSG-EXACT-FIXED)`:**
   $$[(k - 1)|U| + |C|] - k|B| \;=\; \bigl(|C \setminus B| - (k - 1)|B \setminus U|\bigr) + (k - 1)|U \setminus B| - |B \setminus C| \;=\; |C \setminus B| + |B \cap C| - |B| - (k - 1)|B \setminus U| + (k - 1)|U \setminus B|.$$
   *Good news:* Carbon B's chirality insight remains **100% true** — every shortcut-captured vertex $v \in B \cap C$ reduces $|B \setminus C| = |B| - |B \cap C|$ by $1$, strictly **helping** refute `StrictSubsetGrowthK k` (opposite chirality to `PB(k)`).
2. **Global $C_{\mathrm{DD}}$-freeness vs. per-arc DD-freeness in Carbon B `Thm B2.1(iii)`:**  
   Carbon B stated that a witness $(G, r)$ to `M(3/2) 1 = 2 e_r` has "zero double-dominating arcs" by column domination. In fact, on a single double-dominating arc $u \to v$ (e.g., $0 \to 1$ in the `QFree(3)` path $P_4$: $0 \to 1 \to 2 \to 3$, where $O(0)\setminus\{1\} = \emptyset \subseteq O(1)$ and $I(1)\setminus\{0\} = \emptyset \subseteq I(0)$), at $w = 2$ we have $1 \to 2$ ($2M(3/2)_{1,2} = +4$) while $(0, 2) \in N_2$ ($2M(3/2)_{0,2} = -1$), giving $M(3/2)_{1,2} - M(3/2)_{0,2} = +2.5 > 0$. The true unconditional Lean theorem from `cdd_fisher_strip_master_theorem` (`SkewPencilAndDeletion.lean`) is **global**: $G \notin C_{\mathrm{DD}}$ (at least one non-3-cycle arc fails double domination).
3. **Eulerianity dichotomy in Carbon B `Thm B2.1(ii)`:**  
   `P02` proves Weighted-Eulerian `CH(3)` via existential `OAI(2)` ($\exists v,\, |B_2^+(v)| \ge 2 d^+(v)$), **not** average $|H_2(G)| \ge 2|A(G)|$ (`UnweightedEulerianEQC2 3`, which remains open under `L21`). Thus the rigorous Lean-ready statement is a sharp dichotomy: **either** $(G, r)$ is strictly non-Eulerian (forcing nonempty $V_{\mathrm{in}}$ with $\min(|B_2^+(i)|, |B_2^-(i)|) \le 2 d_i^+ - 1$ for every $i \in V_{\mathrm{in}} \setminus \{r\}$), **or** $(G, r)$ is Eulerian with $E\mathbf{1} = 2 e_r$ (which would simultaneously satisfy $M(c)\mathbf{1} = 2 e_r$ for **all** $c \in \mathbb{R}$ and refute `UnweightedEulerianEQC2 3`).

---

## 1. Day-1 Falsifiable Kill-Test Results

### 1.1 Test 6A — Exhaustive CP-SAT & $\mathbb{Z}_L$-Lift Hunt for Single-Vertex Balance (`Live Gate 9`)

We encode `2 M(3/2) 1` directly using pure 2-SAT / Horn clauses for $H_2$ and the $O(n^2)$ 2-SAT equivalence of `QFree(3)` ($\neg H_2(i, j) \lor \neg A(j, i)$), augmented with our proved lossless structural cuts (`Thms 1A–1B`: $\delta^+ \ge 2$, $d_i^- \le 2 d_i^+$, $\Delta^+ \ge 3$, $\ge 1$ transitive triangle). We tested **three** progressively tighter regimes on BOTH `QFree(3)` AND `QFree(2)` (allowing 3-cycles!):
- `relax` `(SVB-RELAX)`: $R_i := 5 d_i^+ - d_i^- - |B_2^+(i)| - |B_2^-(i)| \ge 0\ (\forall i)$ and $\sum_i R_i \ge 2$.
- `exact_svb` `(SVB-3)`: $R_0 = 4$ and $R_i = 0\ (\forall i \ne 0)$ (exact `Live Gate 9` characterization of unrestricted `LiteralCH3`).
- `pker_noneul`: $R_i = 0\ (\forall i)$ with $\exists i,\, d_i^+ > d_i^-$ (non-Eulerian `PKER(3/2)`).

#### Table 6A-1: General Digraph CP-SAT Search (`8`-worker Colab High-RAM + Local Reproduction)

| Girth Class | Mode | Exhaustively Proved `INFEASIBLE` | Bounded-Time Search Range (`0` Hits) | Hits Found |
|---|---|---|---|---|
| **`QFree(3)`** | `relax` | **$n \le 9$** ($n=8$: `0.53s`, $n=9$: `6.86s`) | $n \in \{10, 11, 12, 14, 16, 18, 20, 22, 24\}$ (`25s/10s/8s` per $n$) | **0** |
| **`QFree(3)`** | `exact_svb` | **$n \le 9$** ($n=8$: `0.30s`, $n=9$: `20.12s`) | $n \in \{10, 11, 12, 14, 16, 18, 20, 22, 24\}$ (`25s/10s/8s` per $n$) | **0** |
| **`QFree(3)`** | `pker_noneul` | **$n \le 9$** ($n=8$: `0.01s`, $n=9$: `0.13s`) | $n \in \{10, 11, 12, 14, 16, 18, 20, 22, 24\}$ (`25s/10s/8s` per $n$) | **0** |
| **`QFree(2)`** *(3-cycles allowed!)* | `relax` | **$n \le 8$** ($n=7$: `0.21s`, $n=8$: `9.24s`) | $n \in \{9, 10, 12, 14, 16, 18\}$ (`25s/20s/8s` per $n$) | **0** |
| **`QFree(2)`** *(3-cycles allowed!)* | `exact_svb` | **$n \le 8$** ($n=7$: `0.29s`, $n=8$: `20.80s` w/ $\delta^+ \ge 2$) | $n \in \{9, 10, 12, 14, 16, 18\}$ (`20s/8s` per $n$) | **0** |
| **`QFree(2)`** *(3-cycles allowed!)* | `pker_noneul` | **$n \le 8$** ($n=7$: `0.15s`, $n=8$: `8.52s`) | $n \in \{9, 10, 12, 14, 16, 18\}$ (`25s/20s/8s` per $n$) | **0** |

#### Table 6A-2: 2-Orbit & 3-Orbit $\mathbb{Z}_L$-Circulant Lifts up to $n = 48$ (`relax` mode)

| Girth Class | Orbits $c$ | Lift Range $L$ (Vertices $n = cL$) | Exhaustively Proved `INFEASIBLE` | Bounded-Time `UNKNOWN` | Hits Found |
|---|---|---|---|---|---|
| **`QFree(3)`** | $c = 2$ | $L = 4 \dots 24$ ($n \le 48$) | **$L \in \{4, \dots, 12\}$** ($n \le 24$) | $L \in \{13, \dots, 24\}$ | **0** |
| **`QFree(3)`** | $c = 3$ | $L = 4 \dots 16$ ($n \le 48$) | **$L \in \{4, 5\}$** ($n \le 15$) | $L \in \{6, \dots, 16\}$ | **0** |
| **`QFree(2)`** | $c = 2$ | $L = 4 \dots 24$ ($n \le 48$) | **$L \in \{4, \dots, 10\}$** ($n \le 20$, w/ $\delta^+ \ge 2$) | $L \in \{11, \dots, 24\}$ | **0** |
| **`QFree(2)`** | $c = 3$ | $L = 4 \dots 16$ ($n \le 48$) | **$L = 4$** ($n = 12$) | $L \in \{5, \dots, 16\}$ | **0** |

**Headline Structural Discovery from `QFree(2)`:** Even with directed 3-cycles allowed (tested exhaustively on $n \le 8$, lifts up to $n = 48$, random `QFree(2)` LP sweeps, and lexicographic 3-cycle blowups $C_3[TT_2], C_3[TT_3], C_3[TT_4], C_3[C_3]$ — all yielding $v(M(3/2)) = 0$), **zero witnesses exist**. Why? Because the exact matrix identity
$$M(3/2) \;=\; \frac{1}{2}(2A - H_2) + \frac{1}{2}(2A - H_2^\top) + \frac{1}{2}(A - A^\top)$$
does **not** use `QFree(3)` at all — it holds identically on every `QFree(2)` (oriented loopless) digraph! Consequently, **every rigidity theorem in Suite 1 (`Thms 1A, 1B, 1C`) holds unconditionally on all `QFree(2)` digraphs**.

---

### 1.2 Test 6B — Sawtooth & `W50`-Overlap Stress-Test of `PE`, `M_avg^(3)`, & `Conj Slot7-C1`

To avoid degenerate boundary convergence at $|\theta| = 2$, we evaluate the **interior-normalized `PE` margin**
$$\mathrm{normPE}(w) \;:=\; \min_{\phi_{\min}(q) \le |\theta| \le 1.98} \frac{F(\theta; w) - (1 + \theta^2/4)\, h(w)}{(1 - \theta^2/4)\, h(w)} \qquad (h(w) = w^\top E w > 0)$$
under multi-start `10^6:1` adversarial simulated annealing seeded on positive eigenvectors of $E$ and `10^6:1` 3-orbit skews on `D21`.

| Benchmark | Girth $q$ | Exact $v(M_{\mathrm{avg}}^{(3)})$ (`HiGHS`) | Exact $v(M(1))$ (`HiGHS`) | Adversarial `10^6:1` $\min\mathrm{normPE}$ (`0` Violations) | Tightest $\theta^*$ |
|---|---:|---:|---:|---:|---:|
| `W13-Om3-80` (80v) | 3 | `0.000000` | `0.000000` | **`+0.01731`** | `-0.830` |
| `S_3` (30v) | 3 | `0.000000` | `0.000000` | **`+0.00036`** | `-0.511` |
| `D_66` (66v) | 3 | `0.000000` | `0.000000` | **`+0.01241`** | `-0.742` |
| `S_4 = D_52` (52v) | 4 | `0.000000` | `0.000000` | **`+0.00487`** | `+0.602` |
| `S_5` (80v, sharp window $\phi_{\min}(5)$) | 5 | `0.000000` | `0.000000` | **`+0.03612`** | `+0.931` |
| `D21(1, 4)` (12v, `W50`-overlap) | 3 | **`-0.050000`** | **`-0.125000`** | **`+0.00002`** | `+0.000` |
| `D21(2, 7)` (21v, `W50`-overlap) | 3 | **`-0.020202`** | **`-0.068182`** | **`+0.00148`** | `+0.214` |
| `D21(2, 9)` (27v, `W50`-overlap) | 4 | **`-0.015707`** | **`-0.053030`** | **`+0.00031`** | `+0.172` |
| `D21(3, 16)` (48v, sharp window) | 5 | **`-0.006329`** | **`-0.024390`** | **`+0.00894`** | `+0.894` |
| `C_4[C_4]` (16v, `D70`) | 3 | `0.000000` | `0.000000` | **`+0.00419`** | `-0.410` |
| `C_4[C_7^{1,2}]` (28v, `D70`) | 3 | `0.000000` | `0.000000` | **`+0.00682`** | `+0.388` |
| `Prime C_4[C_4]-1arc` (16v) | 3 | **`-0.008990`** | **`-0.016949`** | **`+0.00006`** | `+0.000` |
| `Prime C_4[C_7]-2arc` (28v) | 3 | **`-0.005490`** | **`-0.011050`** | **`+0.00491`** | `-0.275` |

- **`Conj Slot7-C1`** ($E_{N_2} - \sum_{u \to v} w_u w_v p_u q_v \ge 0$ on TT-free digraphs, where $L_v = d_v^- + \frac{s-1}{2}((N_2 + N_2^\top)w)_v$, $m_u = \min(s d_u^+, L_u)$, $p_u = m_u/(s d_u^+)$, $q_v = m_v/L_v$): **0 violations** across 32 TT-free cyclic `QFree(4)` & DAG graphs (`P_5..P_{12}`, `C_5..C_7`, `C_5[I_2]`, `C_5[I_3]`, `C_6[I_2]`, random TT-free cyclic `QFree(4)`) under both `10^6:1` sampling and Nelder-Mead optimization across $s \in \{1.01, 1.5, 2, 3, 5, 10, 50, 1000\}$ (tightest relative gap `+1.203e-5` on `C_5[I_2]` at $s = 1.5$, approaching uniform $C_5$ exact equality $0$).

---

### 1.3 Test 6C — Orbit-Neutral Generalized Pencil & `(SSG-EXACT)` (`Live Gate 5`)

We computed all four generalized spectral pencils $\rho_{\mathrm{gen}}(N, B) := \max\{\lambda \ge 0 : \exists y \in \Delta_n,\, (N - \lambda B) y \ge 0\}$ by exact HiGHS LP bisection (`tol = 1e-9`) and evaluated `(SSG-EXACT)` refutation margins $M_k(U) := (k-1)|U| + |C_k(U)| - k|N^+(U)| \ge 0$:

| Benchmark | $k$ | $\rho_{\mathrm{gen}}(H_k, A)$ | $\rho_{\mathrm{gen}}(H_k^\top, A)$ | $\rho_{\mathrm{gen}}(H_k^\top, A^\top)$ | $\rho_{\mathrm{gen}}(H_k, A^\top)$ | `SSG(k)` Refuter & Margin |
|---|---:|---:|---:|---:|---:|---|
| `W13-Om3-80` | 3 | `3.000000` | `3.000000` | `3.000000` | `3.000000` | `singleton(0)`: **`+5`** (`\|B&C\|=24`) |
| `D_66` | 3 | `3.000000` | `3.000000` | `3.000000` | `3.000000` | `singleton(0)`: **`+4`** (`\|B&C\|=20`) |
| `S_3` (30v) | 3 | `3.000000` | `3.000000` | `3.000000` | `3.000000` | `singleton(0)`: **`+3`** (`\|B&C\|=9`) |
| `S_4` (52v) | 4 | `4.000000` | `4.000000` | `4.000000` | `4.000000` | `singleton(0)`: **`+4`** (`\|B&C\|=12`) |
| `S_5` (80v) | 5 | `5.000000` | `5.000000` | `5.000000` | `5.000000` | `singleton(0)`: **`+5`** (`\|B&C\|=15`) |
| `S_6` (114v) | 6 | `6.000000` | `6.000000` | `6.000000` | `6.000000` | `singleton(0)`: **`+6`** (`\|B&C\|=18`) |
| `S_7` (154v) | 7 | `7.000000` | `7.000000` | `7.000000` | `7.000000` | `singleton(0)`: **`+7`** (`\|B&C\|=21`) |
| `S_8` (200v) | 8 | `8.000000` | `8.000000` | `8.000000` | `8.000000` | `singleton(0)`: **`+8`** (`\|B&C\|=24`) |
| `D42-135v` (`stair(9,4,5,2,15)`) | 7 | `7.000000` | `7.318841` | `7.000000` | `7.318841` | `singleton(0)`: **`+7`** (`\|B&C\|=15`) |
| `D42-85v` (`stair(5,2,3,2,17)`) | 8 | `8.000000` | `8.320513` | `8.000000` | `8.320513` | `singleton(0)`: **`+8`** (`\|B&C\|=9`) |
| `D54-D21(5,36)` (108v) | 7 | `7.000000` | `7.162921` | `7.000000` | `7.162921` | `singleton(0)`: **`+7`** (`\|B&C\|=11`) |
| `D59-G2` (5v base) | 2 | `2.193939` | `2.514111` | `2.193939` | `2.514111` | *(n/a, $k=2$)* |
| `D59-stair133v` | 6 | `6.000000` | `6.240385` | `6.000000` | `6.240385` | `singleton(0)`: **`+6`** (`\|B&C\|=17`) |

- **All 4 pencils are generically distinct:** On asymmetric 12-vertex `QFree(3)` digraphs, all four pencils take strictly distinct values (e.g., `4.0430`, `4.4117`, `4.4465`, `4.6789` reproduced deterministically in `verify_s6_svb_pe_ssg.py`), showing that `(H_k, A)` (`OAI(k)` dual), `(H_k^T, A^T)` (reverse `OAI(k)` dual), `(H_k^T, A)` (skew-chiral pencil), and `(H_k, A^T)` are genuinely distinct invariants.
- **100% `SSG(k)` refutation across random `QFree(k)`:** Across `300/300` random strongly connected `QFree(3/4/5)` digraphs (`100` each), `singleton` alone achieved **0 failures** (`100%` refutation). The minimal-style graph where **every** singleton satisfies `SSG(3)` is $C_4[\overline{K}_3]$ ($n = 12$, every singleton has margin $-1$), which is instantly refuted at margin **`+3`** by any out-twin block $U = B_0$ (see `Thm 3B(ii)`).

---

## 2. Suite 1 — Single-Vertex Balance Rigidity (`Live Gate 9`, `[PROVED — LEAN-READY]`)

Let $G = (V, A)$ be a finite oriented loopless (`QFree(2)`) digraph with $n = |V|$, $H_2(G)$ its 2-ball adjacency matrix, $N_2(G) := H_2(G) - A$ its strict non-arc 2-reachability matrix, and row balance vector
$$R_G(i) \;:=\; 2\,(M(3/2)\mathbf{1})_i \;=\; 5 d_i^+ - d_i^- - |B_2^+(i)| - |B_2^-(i)| \;=\; 4 d_i^+ - 2 d_i^- - n_2^+(i) - n_2^-(i).$$
Recall from `LeanCH/DATG/ClosureReductions.lean` (`unweighted_single_vertex_CH3_reduction`, `Live Gate 9`): **unrestricted `LiteralCH3` is equivalent to showing that no unweighted `QFree(3)` digraph $(G, r)$ obeys $R_G(i) = 4 \cdot \mathbf{1}_{i=r}$ for all $i \in V$.** All theorems below hold on the strictly broader class of **`QFree(2)`** digraphs.

### Theorem 1A (Exact Conservation, Parity, Ratio Ceiling, & Strongly Connected Reduction) `[PROVED — LEAN-READY]`
1. **Exact Global Conservation & Local Parity (for `(SVB-3)`):** Any `QFree(2)` digraph $(G, r)$ satisfying $R_G(i) = 4 \cdot \mathbf{1}_{i=r}$ obeys:
   $$|H_2(G)| = 2|A(G)| - 2, \qquad |N_2(G)| = |A(G)| - 2, \qquad n_2^+(i) \equiv n_2^-(i) \pmod{2}\quad (\forall i \in V),$$
   $$d_i^- \;\le\; 2 d_i^+ - 2\cdot\mathbf{1}_{i=r} \quad (\forall i \in V), \qquad d_r^+ \ge 2.$$
2. **Vertex-Minimal Strong Connectivity (for `(SVB-RELAX)`):** Let $G$ be a **vertex-minimal** `QFree(2)` digraph satisfying `(SVB-RELAX)`: $R_G(i) \ge 0$ for all $i \in V$ and $\sum_{i \in V} R_G(i) > 0$. Then **$G$ is strongly connected**.

*Proof.*
(1) Summing $R_G(i) = 4 d_i^+ - 2 d_i^- - n_2^+(i) - n_2^-(i)$ over $i \in V$ gives $4 = \sum_i R_G(i) = 2|A(G)| - 2|N_2(G)| = 2(2|A(G)| - |H_2(G)|)$, yielding $|N_2(G)| = |A(G)| - 2$ and $|H_2(G)| = 2|A(G)| - 2$. Parity follows from $n_2^+(i) + n_2^-(i) = 4 d_i^+ - 2 d_i^- - 4\cdot\mathbf{1}_{i=r} \equiv 0 \pmod 2$. Nonnegativity of $n_2^+(i) + n_2^-(i)$ gives $2 d_i^- \le 4 d_i^+ - 4\cdot\mathbf{1}_{i=r}$. If $d_r^+ \le 1$, then $d_r^- = 0$ (forced by $d_r^- \le 2 d_r^+ - 2$), hence $R_r = 4 d_r^+ - n_2^+(r) - n_2^-(r) = 4 \implies d_r^+ = 1$ and $n_2^+(r) = 0$; letting $r \to v$ be the unique arc from $r$, $n_2^+(r) = 0 \implies O(v) \subseteq \{r\}$, so $d_v^+ = 0$ (by `QFree(2)`), forcing $R_v = -2 d_v^- - n_2^-(v) \le -2 < 0$, contradiction.

(2) Suppose $G$ is not strongly connected, and let $S \subsetneq V$ be a **sink strongly connected component** (no arcs leave $S$: $A(S, S^c) = 0$). Set $G_S := G[S]$ and $G' := G[S^c]$.
- For every $u \in S$: since no arc leaves $S$, $d_{G_S}^+(u) = d_G^+(u)$ and $n_{2, G_S}^+(u) = n_{2, G}^+(u)$, while deleting $S^c$ can only *decrease* $d^-(u)$ and $n_2^-(u)$. Hence
  $$R_{G_S}(u) \;=\; 4 d_{G_S}^+(u) - 2 d_{G_S}^-(u) - n_{2, G_S}^+(u) - n_{2, G_S}^-(u) \;\ge\; R_G(u) \;\ge\; 0 \qquad (\forall u \in S).$$
  By vertex-minimality of $G$, we must have $\sum_{u \in S} R_{G_S}(u) = 0$, which forces $R_{G_S}(u) = R_G(u) = 0$ for all $u \in S$, AND zero incoming arcs from $S^c$ into $S$ (if any arc $x \to u$ crossed $S^c \to S$, then $d_G^-(u) \ge d_{G_S}^-(u) + 1$, giving $R_{G_S}(u) \ge R_G(u) + 2 \ge 2 > 0$, contradicting minimality!).
- Because $A(S, S^c) = A(S^c, S) = 0$, $G$ is the disjoint union $G_S \sqcup G'$, so $R_{G'}(v) = R_G(v) \ge 0$ for all $v \in S^c$ with $\sum_{v \in S^c} R_{G'}(v) = \sum_{v \in V} R_G(v) > 0$, contradicting vertex-minimality of $G$. $\blacksquare$

### Theorem 1B (Universal $\delta^+ \ge 2$, $\Delta^+ \ge 3$, $\mathrm{fvs} \ge 2$, $\mathrm{fas} \ge 3$, & $d$-Out-Regular Exclusions) `[PROVED — LEAN-READY]`
Let $G = (V, A)$ be any **strongly connected** `QFree(2)` digraph satisfying `(SVB-RELAX)` ($R_G(i) \ge 0\ \forall i$ and $\sum_i R_G(i) > 0$). Then:
1. **Minimum Out-Degree $\delta^+(G) \ge 2$:** Every vertex has $d^+(u) \ge 2$.
2. **Maximum Out-Degree $\Delta^+(G) \ge 3$:** There exists $u \in V$ with $d^+(u) \ge 3$.
3. **Feedback Vertex & Arc Lower Bounds:** $\mathrm{fvs}(G) \ge \delta^+(G) \ge 2$ and $\mathrm{fas}(G) \ge \binom{\delta^+(G) + 1}{2} \ge 3$.
4. **All $d$-Out-Regular `QFree(d)` Exclusion ($\forall d \ge 1$):** No $d$-out-regular `QFree(d)` digraph satisfies `(SVB-RELAX)`.

*Proof.*
(1) Since $G$ is strongly connected with $|V| \ge 3$, $\delta^+(G) \ge 1$ and $\delta^-(G) \ge 1$. Define $S_1 := \{u \in V : d^+(u) = 1\}$. Let $u \in S_1$ with unique out-neighbor $v$. Since $d^-(u) \ge 1$ and $R_G(u) = 4 - 2 d^-(u) - n_2^+(u) - n_2^-(u) \ge 0$, we must have $d^-(u) \le 2$; if $d^-(u) = 2$, then $n_2^+(u) = n_2^-(u) = 0$, forcing $O(v) \subseteq \{u\}$ (as any $w \in O(v) \setminus \{u\}$ lies in $N_2^+(u)$ because $O(u) = \{v\}$), contradicting `QFree(2)` + $\delta^+(G) \ge 1$. Hence $d^-(u) = 1$, leaving $n_2^+(u) + n_2^-(u) \le 2$.
- Since $O(u) = \{v\}$ and $O(v) \cap \{u, v\} = \emptyset$ (by `QFree(2)`), every out-neighbor of $v$ lies in $N_2^+(u)$, so $n_2^+(u) = d^+(v) \ge 1$.
- Let $p$ be the unique in-neighbor of $u$ ($I(u) = \{p\}$), and let $q \in I(p)$ be any in-neighbor of $p$ (nonempty since $\delta^-(G) \ge 1$). By `QFree(2)`, $q \ne u$ (since $p \to u$ forbids $u \to p$); moreover $q \ne p$ (loopless) and $q \not\to u$ (since $I(u) = \{p\}$). Even if $q = v$ (forming a 3-cycle $u \to v \to p \to u$), $v \to p \to u$ still yields $v \in N_2^-(u)$ because $u \to v$ forbids $v \to u$ by `QFree(2)`. Thus $I(p) \subseteq N_2^-(u)$, giving $n_2^-(u) \ge d^-(p) \ge 1$ unconditionally on all `QFree(2)` digraphs.

Combining $n_2^+(u) = d^+(v) \ge 1$ and $n_2^-(u) \ge 1$ with $n_2^+(u) + n_2^-(u) \le 2$ forces $d^+(v) = n_2^+(u) = 1$, $n_2^-(u) = 1$, and $R_G(u) = 0$. Thus $S_1$ is **out-closed** ($u \in S_1 \implies v \in S_1$). If $S_1 \neq \emptyset$, strong connectivity forces $S_1 = V$, so $G \cong C_n$ with $R_G \equiv 0$, contradicting $\sum_i R_G(i) > 0$. Hence $S_1 = \emptyset$ and $\delta^+(G) \ge 2$.

(2) If $\Delta^+(G) \le 2$, then by (1) $G$ is $2$-out-regular ($d^+(u) = 2\ \forall u \in V$). For each $u \in V$ with $O(u) = \{x, y\}$, by `QFree(2)` at least one of $x \to y$ or $y \to x$ is absent; WLOG $x \not\to y$. Then $O(x)$ has size $2$ and is disjoint from $\{u, x, y\}$ (since $u \to x \implies x \not\to u$, loopless $\implies x \not\to x$, and $x \not\to y$). Hence $O(x) \subseteq N_2^+(u)$, giving $n_2^+(u) \ge 2 = d^+(u)$ for every $u \in V$. Summing gives $|N_2(G)| \ge |A(G)|$, so $\sum_i R_G(i) = 2(|A(G)| - |N_2(G)|) \le 0$, contradiction!

(3) Let $F \subseteq A$ be any feedback arc set, and order the DAG $D_0 := G \setminus F$ topologically as $v_1 < v_2 < \dots < v_n$. For each $k \in \{0, 1, \dots, \delta^+ - 1\}$, vertex $v_{n-k}$ has at most $k$ forward arcs in $D_0$, so it must emit at least $\delta^+ - k$ backward arcs in $F$. Summing over $k = 0, \dots, \delta^+ - 1$ gives $|F| \ge \sum_{k=0}^{\delta^+-1} (\delta^+ - k) = \binom{\delta^+ + 1}{2} \ge 3$. Likewise, for any feedback vertex set $S \subseteq V$, the nonempty DAG $G \setminus S$ has a sink $x$, which must satisfy $O_G(x) \subseteq S$, hence $|S| \ge d^+(x) \ge \delta^+(G) \ge 2$.

(4) In any $d$-out-regular `QFree(d)` digraph, for every $u \in V$ the induced subgraph $G[O(u)]$ has $|O(u)| = d$ vertices and no directed cycle of length $\le d$, so $G[O(u)]$ is a DAG and possesses a sink $x \in O(u)$ with $O_G(x) \cap O(u) = \emptyset$. Also $u \notin O_G(x)$ by `QFree(2)`. Thus $O_G(x) \subseteq N_2^+(u)$, giving $n_2^+(u) \ge d = d^+(u)$ for every $u \in V$, hence $\sum_i R_G(i) = 2(|A| - |N_2|) \le 0$. $\blacksquare$

### Theorem 1C (Exact Markov TT-Density Floor `markov_tt_density_floor_m32`) `[PROVED — LEAN-READY]`
Let $G = (V, A)$ be any strongly connected `QFree(2)` digraph, let $P(u, v) := \frac{A_{uv}}{d^+(u)}$ be the simple random walk with unique stationary distribution $\pi > 0$ ($\pi^\top P = \pi^\top$), and let $P^*(v, u) := \frac{\pi_u P(u, v)}{\pi_v}$ be the time-reversed Markov kernel. Define the Markov-averaged forward and reverse transitive-triangle overlaps
$$\bar{\tau}^+(u) \;:=\; \sum_{v \in O(u)} P(u, v)\, |O(u) \cap O(v)|, \qquad \bar{\tau}^-(v) \;:=\; \sum_{u \in I(v)} P^*(v, u)\, |I(u) \cap I(v)|.$$
Then:
$$\sum_{u \in V} \frac{\pi_u}{d^+(u)}\bigl(\bar{\tau}^+(u) + \bar{\tau}^-(u)\bigr) \;\ge\; \sum_{u \in V} \frac{\pi_u}{d^+(u)}\, R_G(u) \;+\; 3 \sum_{v \in V} \pi_v\, D_{\mathrm{KL}}\!\bigl(P^*(v, \cdot) \,\big\|\, \mathrm{Unif}_{I(v)}\bigr).$$
In particular, **every** strongly connected `QFree(2)` digraph obeying `(SVB-RELAX)`, `(SVB-3)`, or non-Eulerian `PKER(3/2)` **must contain transitive triangles** (quantitatively bounded below by $\frac{4 \pi_r}{d^+(r)} + 3 \sum_v \pi_v D_{\mathrm{KL}}(P^*(v, \cdot) \| \mathrm{Unif}_{I(v)}) > 0$ on any `(SVB-3)` witness!).

*Proof.*
For every arc $u \to v$, `QFree(2)` gives $u \notin O(v)$ and $v \notin I(u)$, so every $w \in O(v) \setminus O(u)$ lies in $N_2^+(u)$ and every $z \in I(u) \setminus I(v)$ lies in $N_2^-(v)$:
$$n_2^+(u) \;\ge\; d^+(v) - |O(u) \cap O(v)|, \qquad n_2^-(v) \;\ge\; d^-(u) - |I(u) \cap I(v)|.$$
Averaging the first inequality over $v \sim P(u, \cdot)$ and the second over $u \sim P^*(v, \cdot)$ gives:
$$n_2^+(u) + \bar{\tau}^+(u) \;\ge\; \sum_{v \in O(u)} P(u, v)\, d^+(v), \qquad n_2^-(v) + \bar{\tau}^-(v) \;\ge\; \sum_{u \in I(v)} P^*(v, u)\, d^-(u).$$
Now substitute into $R_G(u) = 4 d^+(u) - 2 d^-(u) - n_2^+(u) - n_2^-(u)$ and multiply by $x_u := \frac{\pi_u}{d^+(u)} > 0$:
$$\sum_{u \in V} x_u \bigl(\bar{\tau}^+(u) + \bar{\tau}^-(u) - R_G(u)\bigr) \;\ge\; \sum_{u \in V} x_u \Bigl[\sum_{v \in O(u)} P(u, v) d^+(v) + \sum_{z \in I(u)} P^*(u, z) d^-(z) - 4 d^+(u) + 2 d^-(u)\Bigr].$$
Rewrite each of the four sums using $\pi_u = x_u d^+(u)$ and stationary arc-flow balance $\pi_u P(u, v) = \pi_v P^*(v, u)$:
- $\sum_{u \to v} x_u P(u, v) d^+(v) = \sum_{u \to v} \pi_u P(u, v) \frac{d^+(v)}{d^+(u)}$,
- $\sum_{v} x_v \sum_{u \in I(v)} P^*(v, u) d^-(u) = \sum_{u \to v} \pi_u P(u, v) \frac{d^-(u)}{d^+(v)}$,
- $-4 \sum_u x_u d^+(u) = -4 \sum_{u \to v} \pi_u P(u, v)$,
- $+2 \sum_v x_v d^-(v) = 2 \sum_v \pi_v \frac{d^-(v)}{d^+(v)} = 2 \sum_{u \to v} \pi_u P(u, v) \frac{d^-(v)}{d^+(v)}$ (since $\sum_{u \in I(v)} \pi_u P(u, v) = \pi_v$).

Assembling all four terms under the stationary arc expectation and applying $z - 1 \ge \log z$ ($z > 0$) termwise yields:
$$\sum_{u \to v} \pi_u P(u, v) \left[\left(\frac{d^+(v)}{d^+(u)} - 1\right) + \left(\frac{d^-(u)}{d^+(v)} - 1\right) + 2\left(\frac{d^-(v)}{d^+(v)} - 1\right)\right] \;\ge\; \sum_{u \to v} \pi_u P(u, v) \left[\log\frac{d^+(v)}{d^+(u)} + \log\frac{d^-(u)}{d^+(v)} + 2\log\frac{d^-(v)}{d^+(v)}\right].$$
Because $\sum_{u \to v} \pi_u P(u, v) \log f(u) = \sum_u \pi_u \log f(u) = \sum_{u \to v} \pi_u P(u, v) \log f(v)$ for every $f : V \to \mathbb{R}_{>0}$, the right-hand side simplifies identically to $3 \sum_{u \in V} \pi_u \log\frac{d^-(u)}{d^+(u)}$. Finally, expanding the reverse KL divergence gives
$$\sum_{v \in V} \pi_v D_{\mathrm{KL}}\!\bigl(P^*(v, \cdot) \,\big\|\, \mathrm{Unif}_{I(v)}\bigr) \;=\; \sum_{u \to v} \pi_u P(u, v) \log\!\left(\frac{\pi_u d^-(v)}{\pi_v d^+(u)}\right) \;=\; \sum_{u \in V} \pi_u \log\frac{d^-(u)}{d^+(u)},$$
since $\sum_{u \to v} \pi_u P(u, v) \log(\pi_u / \pi_v) = 0$. $\blacksquare$

#### Lean-Ready Target Signatures (Suite 1 — Read-Only Blueprint for `LeanCH/DATG/`)
```lean
theorem svbRelax_minimal_stronglyConnected {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hQ2 : QFree G 2) (hMin : IsMinimalSVBRelax G) : StronglyConnected G

theorem svbRelax_minOutDeg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hQ2 : QFree G 2) (hSC : StronglyConnected G)
    (hNonneg : ∀ i, 0 ≤ svbRow G i) (hPos : ∃ r, 0 < svbRow G r) :
    ∀ u, 2 ≤ outDeg G u

theorem svbRelax_maxOutDeg_ge_three_and_fas_ge_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hQ2 : QFree G 2) (hSC : StronglyConnected G)
    (hNonneg : ∀ i, 0 ≤ svbRow G i) (hPos : ∃ r, 0 < svbRow G r) :
    (∃ u, 3 ≤ outDeg G u) ∧ (∀ F, IsFeedbackArcSet G F → 3 ≤ F.card)

theorem markov_tt_density_floor_m32 {V : Type*} [Fintype V] [DecidableEq V]
    (G : Digraph V) (hQ2 : QFree G 2) (hSC : StronglyConnected G) :
    ∑ u, (π G u / outDeg G u) * (tauPlus G u + tauMinus G u)
      ≥ ∑ u, (π G u / outDeg G u) * (svbRow G u : ℝ)
        + 3 * ∑ v, π G v * klRevUnif G v
```

---

## 3. Suite 2 — Breaking `W50` on Cyclic `PE` (`Live Gate 7`) & `M_avg^(3)` (`Live Gate 8`) `[PROVED — LEAN-READY]`

Recall the `PE` two-level / potential bilinear form (`ParabolicAndPKER.lean`, `parabolicEnvelope_iff_twoLevel_clipping`): for any digraph $D = (V, A)$, weight vector $w \in \mathbb{R}_{\ge 0}^V$, ratio $s = \frac{2 + \theta}{2 - \theta} \ge 1$ ($\theta \in [0, 2)$), and vertex potential $\gamma \in [1, s^2]^V$,
$$\Phi_s(\gamma; D, w) \;:=\; \sum_{u \to v} w_u w_v (s \gamma_u - \gamma_v) \;-\; \frac{s - 1}{2} \sum_{(i, j) \in N_2(D)} w_i w_j (\gamma_i + \gamma_j).$$
**Full `ParabolicEnvelope` (`PE`, `Live Gate 7`) holds on $(D, w)$ if and only if for every $s \ge 1$ there exists $\gamma \in [1, s^2]^V$ with $\Phi_s(\gamma; D, w) \le 0$** (and symmetrically on $D^{\mathrm{rev}}$ for $\theta \in (-2, 0]$).

### Theorem 2A (`QFree(3)` FAS-Opening `PE` Restoration Identity — Directly Eliminates `W50`'s Mask-Loss Obstruction) `[PROVED — LEAN-READY]`
Let $D = (V, A)$ be **any cyclic `QFree(3)` digraph**, let $F \subseteq A$ be any feedback arc set, and let $D_0 := (V, A \setminus F)$ be the opened DAG with a topological order $\pi : V \xrightarrow{\sim} \{1, \dots, n\}$. Partition $N_2(D) = N_2^{\mathrm{fwd}}(D) \sqcup N_2^{\mathrm{bwd}}(D)$ according to $\pi(i) < \pi(j)$ vs. $\pi(i) > \pi(j)$. Then:
1. **ZERO $N_2(D_0)$ Mask-Loss:** $N_2(D_0) \subseteq N_2^{\mathrm{fwd}}(D)$! (Adding backward arcs $F$ to $D_0$ can **never** destroy a single forward non-arc 2-path $(i, j) \in N_2(D_0)$.)
2. **100% Disjoint Backward Restoration:** $N_2^{\mathrm{bwd}}(D) \cap N_2(D_0) = \emptyset$, and every pair $(i, j) \in N_2(D) \setminus N_2(D_0)$ strictly improves $\Phi_s$:
   $$\Phi_s(\gamma; D, w) \;=\; \Phi_s(\gamma; D_0, w) \;+\; \sum_{(u, v) \in F} w_u w_v (s \gamma_u - \gamma_v) \;-\; \frac{s - 1}{2} \sum_{(i, j) \in N_2(D) \setminus N_2(D_0)} w_i w_j (\gamma_i + \gamma_j).$$
3. **Explicit Median-Order Backward Restoration (`P15` + `P22`):** For every backward arc $(u, v) \in F$ (so $\pi(v) < \pi(u)$), every $z \in O_{D_0}(v)$ with $\pi(z) < \pi(u)$ satisfies $(u, z) \in N_2^{\mathrm{bwd}}(D)$ unless $u \to z \in F$; and every $y \in I_{D_0}(u)$ with $\pi(y) > \pi(v)$ satisfies $(y, v) \in N_2^{\mathrm{bwd}}(D)$ unless $y \to v \in F$. In a **minimal median order** $\pi$ (`P15`/`P22`), every $(u, v) \in F$ has backward span $\pi(u) - \pi(v) \ge 3$ and has strictly more forward arcs crossing $(v, u)$ than backward arcs.

*Proof.*
(1) Let $(i, j) \in N_2(D_0)$, so $\pi(i) < \pi(j)$, there exists $k$ with $i \to k \to j$ in $D_0 \subseteq D$, and $(i, j) \notin A(D_0)$. Could adding $F$ remove $(i, j)$ from $N_2$? Only if $(i, j) \in F$ — impossible because every arc of $F$ is backward ($\pi(u) > \pi(v)$), whereas $\pi(i) < \pi(j)$! (Nor can $(j, i) \in F$, because $i \to k \to j \to i$ would form a directed 3-cycle, forbidden by `QFree(3)`!) Hence $(i, j) \in N_2^{\mathrm{fwd}}(D)$ with **zero loss**.
(2) Immediate from $N_2^{\mathrm{bwd}}(D) \subseteq \{(i, j) : \pi(i) > \pi(j)\}$, disjoint from $N_2(D_0) \subseteq \{(i, j) : \pi(i) < \pi(j)\}$, and linearity of $\Phi_s$ in $A$ and $N_2$.
(3) If $v \to z$ in $D_0$ with $\pi(z) < \pi(u)$, then $u \to v \to z$ is a 2-path in $D$; since $\pi(u) > \pi(z)$, $(u, z) \notin A(D_0)$, so $(u, z) \in N_2^{\mathrm{bwd}}(D)$ unless $(u, z) \in F$. The dual claim for $y \to u$ is symmetric. $\blacksquare$

*Significance for `W50`:* In Wave 11 Slot 7, `W50` identified $N_2(D_0)$ erosion ("cycle-DAG mask loss") when adding a cycle onto a DAG as the primary obstacle to cyclic `PE`. Theorem 2A proves that when you open ANY cyclic `QFree(3)` digraph along a **feedback arc set** $F$ (instead of adding an arbitrary cycle on top of a DAG!), **$N_2(D_0)$ erosion is identically ZERO**.

---

### Theorem 2B (Full `PE` on ALL Weighted $C_4$, ALL Weighted $C_5$, & Lexicographic Nonpositive-Core Lift) `[PROVED — LEAN-READY]`

#### Theorem 2B(i) — 3-Line Full `PE` on ALL Weighted $C_4$
For **every** $w \in \mathbb{R}_{\ge 0}^4$ and **every** $s \ge 1$, rotating so $w_3 = \min_i w_i$, at least one of the three potentials $\gamma^{(0)} = (1, 1, 1, 1)$, $\gamma^{(1)} = (1, s, s^2, 1)$, $\gamma^{(2)} = (1, s, s^2, s^2) \in [1, s^2]^4$ satisfies $\Phi_s(\gamma; C_4, w) \le 0$. Consequently, **Full `PE` ($\theta \in [-2, 2]$) holds unconditionally on every weighted $C_4$.**

*Proof.*
On $C_4$ ($0 \to 1 \to 2 \to 3 \to 0$, $N_2 = \{(0,2), (2,0), (1,3), (3,1)\}$), direct expansion gives the three exact algebraic identities:
1. $\dfrac{\Phi_s(\gamma^{(0)})}{s - 1} \;=\; (w_0 + w_2)(w_1 + w_3) - 2 w_0 w_2 - 2 w_1 w_3 \;=\; (w_0 - w_1)(w_3 - w_2) + (w_2 - w_1)(w_3 - w_0)$,
2. $\dfrac{\Phi_s(\gamma^{(1)})}{s - 1} \;=\; (s^2 + s + 1) w_2 w_3 + w_3 w_0 - (s^2 + 1) w_0 w_2 - (s + 1) w_1 w_3 \;=\; s^2 w_2(w_3 - w_0) + (s + 1) w_3(w_2 - w_1) + w_0(w_3 - w_2)$,
3. $\dfrac{\Phi_s(\gamma^{(2)})}{s - 1} \;=\; s^2 w_2 w_3 + (s^2 + s + 1) w_3 w_0 - (s^2 + 1) w_0 w_2 - s(s + 1) w_1 w_3 \;=\; s^2 w_2(w_3 - w_0) + (s^2 + s) w_3(w_0 - w_1) + w_0(w_3 - w_2)$.

Since $w_3 = \min(w_0, w_1, w_2, w_3) \ge 0$ and $s \ge 1$, the three exhaustive cases are immediate:
- If $w_1 \le w_0$ and $w_1 \le w_2$: identity (1) gives $\Phi_s(\gamma^{(0)})/(s-1) \le 0$.
- If $w_2 \le w_1$: identity (2) gives $\Phi_s(\gamma^{(1)})/(s-1) \le 0$.
- If $w_0 \le w_1$: identity (3) gives $\Phi_s(\gamma^{(2)})/(s-1) \le 0$. $\blacksquare$

---

#### Theorem 2B(ii) — 12-Line Full `PE` on ALL Weighted $C_5$ (**First Odd-Cycle Non-Bipartite `QFree(4)` Full `PE` Closure!**)
For **every** $w \in \mathbb{R}_{\ge 0}^5$ and **every** $s \ge 1$, rotating so $w_4 = \min_i w_i$, at least one of the three potentials $\gamma^{(0)} = (1, 1, 1, 1, 1)$, $\gamma^{(1)} = (1, s, s^2, 1, 1)$, $\gamma^{(2)} = (1, 1, s, s^2, s^2) \in [1, s^2]^5$ satisfies $\Phi_s(\gamma; C_5, w) \le 0$. Consequently, **Full `PE` ($\theta \in [-2, 2]$) holds unconditionally on every weighted $C_5$.**

*Proof.*
Write $w_i = w_4 + d_i$ ($i \in \{0,1,2,3\}$) with $d_i \ge 0$, $d_4 = 0$, and $s = 1 + t$ ($t \ge 0$). Because $\mathbf{1}^\top E(C_5) = 0$ and $\Phi_s(\gamma; C_5, \mathbf{1}) = 0$ for every $\gamma$, all $w_4^2$ terms vanish identically and $\Phi_s(\gamma^{(0)})/(s-1)$ is independent of $w_4$:
$$\frac{\Phi_s(\gamma^{(0)})}{s - 1} = h(d) := d_0 d_1 + d_1 d_2 + d_2 d_3 - d_0 d_2 - d_1 d_3 - d_0 d_3,$$
$$\frac{\Phi_s(\gamma^{(1)})}{s - 1} = P_1^0(d) + w_4 L_1(d), \qquad \frac{\Phi_s(\gamma^{(2)})}{s - 1} = P_2^0(d) + w_4 L_2(d),$$
where:
- $P_1^0(d) = (s^2+s+1) d_2 d_3 - \frac{s^2+1}{2} d_0 d_2 - \frac{s+1}{2} d_1 d_3 - d_0 d_3$,
- $P_2^0(d) = d_0 d_1 - \frac{s+1}{2} d_0 d_2 - \frac{s^2+1}{2}(d_1 d_3 + d_0 d_3)$,
- $L_1(d) = -\frac{s^2+1}{2} d_0 - (s+1) d_1 + s d_2 + \frac{2s^2+s+1}{2} d_3$,
- $L_2(d) = \frac{s^2+s+2}{2} d_0 - s^2 d_1 - \frac{(s+1)^2}{2} d_2 - d_3$.

Suppose for contradiction that $h(d) > 0$, $\Phi_s(\gamma^{(1)}) > 0$, and $\Phi_s(\gamma^{(2)}) > 0$.

1. **Step 1 ($P_2^0(d) > 0 \implies P_1^0(d) < 0$ — 3-line $P_4$ AM-GM):**  
   $P_2^0 > 0 \implies d_0 d_1 > \frac{s+1}{2} d_0 d_2 + \frac{s^2+1}{2} d_1 d_3 \ge \sqrt{(s+1)(s^2+1)(d_0 d_1)(d_2 d_3)}$ (by AM-GM), hence $d_0 d_1 > (s+1)(s^2+1) d_2 d_3$. Applying AM-GM again gives $\frac{s^2+1}{2} d_0 d_2 + \frac{s+1}{2} d_1 d_3 \ge \sqrt{(s^2+1)(s+1)(d_0 d_1)(d_2 d_3)} > (s^2+1)(s+1) d_2 d_3 > (s^2+s+1) d_2 d_3$, so $P_1^0(d) < 0$.

2. **Step 2 ($P_2^0(d) > 0 \implies L_1(d) \le 0$ — 3-line linear substitution):**  
   From $P_2^0 > 0$, we have $d_0, d_1 > 0$, $d_1 > \frac{s+1}{2} d_2 + \frac{s^2+1}{2} d_3$, and $d_0 > \frac{s^2+1}{2} d_3$. Substituting into $L_1(d)$ yields
   $$L_1(d) \;<\; -\frac{(s^2+1)^2}{4} d_3 - (s+1)\Bigl(\frac{s+1}{2} d_2 + \frac{s^2+1}{2} d_3\Bigr) + s d_2 + \frac{2s^2+s+1}{2} d_3 \;=\; -\frac{s^2+1}{2} d_2 - \frac{s^4+2s^3-1}{4} d_3 \;\le\; 0.$$

3. **Step 3 ($L_2(d) \ge 0 \wedge h(d) > 0 \implies L_1(d) < 0$ AND $P_1^0(d) \le 0$):**  
   Set $u := L_2(d) \ge 0$, eliminating $d_0 = \frac{2 s^2 d_1 + (s+1)^2 d_2 + 2 d_3 + 2 u}{s^2+s+2}$ with $s = 1 + t$ ($t \ge 0$). Clear the positive denominator $(s^2+s+2) = t^2 + 3t + 4$ by setting $h_{\mathrm{sub}} := (s^2+s+2) h$, $L_{1,\mathrm{sub}} := (s^2+s+2) L_1$, and $P_{1,\mathrm{sub}} := (s^2+s+2) P_1^0$:
   $$h_{\mathrm{sub}} = 2(t+1)^2 d_1^2 + 3(t+2) d_1 d_2 - (t+1)(3t+4) d_1 d_3 - (t+2)^2 d_2^2 - (t+2) d_2 d_3 - 2 d_3^2 + 2(d_1 - d_2 - d_3) u,$$
   $$L_{1,\mathrm{sub}} = -(t^4+5t^3+12t^2+16t+10) d_1 - \tfrac{1}{2} t(t^3+4t^2+6t+2) d_2 + \tfrac{1}{2}(t+1)(t+2)(2t^2+5t+6) d_3 - (t^2+2t+2) u,$$
   $$P_{1,\mathrm{sub}} = -(t+1)^2(t^2+2t+2) d_1 d_2 - \tfrac{1}{2}(t^3+9t^2+18t+12) d_1 d_3 - \tfrac{1}{2}(t+2)^2(t^2+2t+2) d_2^2 + (t+1)(t+2)(t^2+3t+3) d_2 d_3 - 2 d_3^2 - (t^2+2t+2) d_2 u - 2 d_3 u.$$
   - **Step 3a ($L_1(d) < 0$):** Setting $D(t) := (t+1)(t+2)(2t^2+5t+6) > 0$, direct polynomial expansion gives the exact identity
     $$D(t)\, h_{\mathrm{sub}} + \bigl(2(t+1)(3t+4) d_1 + 4 u\bigr)\, L_{1,\mathrm{sub}} \;=\; -\bigl(A_{11} d_1^2 - A_{12} d_1 d_2 + A_{22} d_2^2\bigr) - (\text{positive-coeff terms in } d_2 d_3, d_3^2, d_1 u, d_2 u, u^2),$$
     where $d_1 d_3$ and $d_3 u$ cancel identically to $0$, $A_{11} = 2(t+1)(t^5+6t^4+20t^3+43t^2+54t+28)$, $A_{22} = (t+1)(t+2)^3(2t^2+5t+6)$, $A_{12} = -(t+1)(3t^5+10t^4-5t^3-72t^2-124t-72)$, and
     $$4 A_{11} A_{22} - A_{12}^2 \;=\; 7 t^{12} + 186 t^{11} + 1897 t^{10} + 10980 t^9 + 41721 t^8 + 111506 t^7 + 216847 t^6 + 310752 t^5 + 326648 t^4 + 245904 t^3 + 125744 t^2 + 39104 t + 5568 \;>\; 0$$
     (all 13 coefficients strictly positive!). Hence $D(t)\,h_{\mathrm{sub}} + (2(t+1)(3t+4) d_1 + 4 u) L_{1,\mathrm{sub}} \le 0$. Since $D(t)\, h_{\mathrm{sub}} > 0$ and $2(t+1)(3t+4) d_1 + 4 u \ge 0$, we must have $L_{1,\mathrm{sub}} < 0$, i.e., $L_1(d) < 0$.
   - **Step 3b ($P_1^0(d) \le 0$):** Viewed as a function of $d_1$, $h_{\mathrm{sub}}(d_1)$ is a convex quadratic (leading coeff $2(t+1)^2 > 0$) satisfying $h_{\mathrm{sub}}(0) \le 0$ and
     $$h_{\mathrm{sub}}(d_3) \;=\; -\bigl((t+2) d_2 - d_3\bigr)^2 - (t^2 + 3t + 3) d_3^2 - 2 d_2 u \;\le\; 0.$$
     Since $h_{\mathrm{sub}}(d_1) > 0$, we must have **$d_1 > d_3$**! Write $d_1 = d_3 + r$ with $r > 0$. Substituting into $P_{1,\mathrm{sub}}$ gives
     $$P_{1,\mathrm{sub}} \;=\; -\bigl(c_{22} d_2^2 - c_{23} d_2 d_3 + c_{33} d_3^2\bigr) - (t+1)^2(t^2+2t+2) r d_2 - \tfrac{1}{2}(t^3+9t^2+18t+12) r d_3 - (t^2+2t+2) d_2 u - 2 d_3 u,$$
     where $2 c_{22} = (t+2)^2(t^2+2t+2)$, $2 c_{33} = t^3+9t^2+18t+16$, $c_{23} = (t+1)(2t^2+5t+4)$, and
     $$4 c_{22} c_{33} - c_{23}^2 \;=\; t^7 + 11 t^6 + 58 t^5 + 181 t^4 + 358 t^3 + 447 t^2 + 328 t + 112 \;>\; 0$$
     (all 8 coefficients strictly positive!). Hence $P_{1,\mathrm{sub}} \le 0$, i.e., $P_1^0(d) \le 0$.

4. **Step 4 (2-line Synthesis):**
   - If $L_2(d) \ge 0$: Steps 3a–3b give $L_1(d) < 0$ and $P_1^0(d) \le 0$, so $\Phi_s(\gamma^{(1)})/(s-1) = P_1^0(d) + w_4 L_1(d) \le 0$, contradiction.
   - If $L_2(d) < 0$: $\Phi_s(\gamma^{(2)})/(s-1) = P_2^0(d) + w_4 L_2(d) > 0$ forces $P_2^0(d) > 0$; Steps 1–2 then give $P_1^0(d) < 0$ and $L_1(d) \le 0$, so $\Phi_s(\gamma^{(1)})/(s-1) < 0$, contradiction. $\blacksquare$

---

#### Theorem 2B(iii) — Exact Lexicographic Bilinear Decomposition & Nonpositive-Core `PE` Lift `[PROVED — LEAN-READY]`
Let $H$ be any oriented digraph on $[L]$ and let $D = H[B_0, \dots, B_{L-1}]$ be its lexicographic substitution by oriented digraphs $B_a$. For any vertex weights $w = (w^{(0)}, \dots, w^{(L-1)}) \in \mathbb{R}_{\ge 0}^V$ with block sums $W_a := \sum_{u \in B_a} w_u^{(a)}$ and any **block-constant** potential $\gamma_{(a, u)} = \bar{\gamma}_a \in [1, s^2]$:
$$\Phi_s(\gamma; H[B_0, \dots, B_{L-1}], w) \;=\; (s - 1) \sum_{a=0}^{L-1} \bar{\gamma}_a \, (w^{(a)})^\top E(B_a) w^{(a)} \;+\; \Phi_s(\bar{\gamma}; H, W).$$
**Immediate Corollaries:**
1. **Unconditional Arbitrary-Weight Full `PE` on Complete Cyclic 4- & 5-Partite Blowups:** When every $B_a = \overline{K}_{s_a}$ (independent set, $E(B_a) \equiv 0$), **Full `PE` holds for ALL arbitrary vertex weights $w \in \mathbb{R}_{\ge 0}^n$ on every $C_4[\overline{K}_{s_0}, \dots, \overline{K}_{s_3}]$ and every $C_5[\overline{K}_{s_0}, \dots, \overline{K}_{s_4}]$.**
2. **Block-Uniform Nonpositive-Core Lift (covering `D70`'s $C_4[C_4], C_4[C_7^{1,2}], C_5[C_4], C_5[C_7^{1,2}]$):** Whenever $H$ is Full-`PE` (e.g., $C_4$, $C_5$, or any height-3 DAG) and every block $B_a$ obeys $(w^{(a)})^\top E(B_a) w^{(a)} \le 0$ (automatic for uniform intra-block weights on any digraph with $|H_2(B_a)| \ge 2|A(B_a)|$), Full `PE` holds for all arbitrary outer block weights $W \in \mathbb{R}_{\ge 0}^L$.

---

### Theorem 2C (Closed-Form 3-Orbit `M(c)` Dual for ALL `W50`-Maximal `D21(m, h)` & All Sawtooths — `Live Gate 8`) `[PROVED — LEAN-READY]`
1. **All `D21(m, h)` (`m >= 1, h >= 3m + 1`) and ALL $c \in [\frac{1}{2}, \frac{3}{2}]$:** Recall that `D21(m, h)` $= \mathrm{stair}(3; 1, 2; m, h)$ on $3h$ vertices with orbits $(e, f, l)$ is `QFree(3)` precisely when $h \ge 3m + 1$. Its $3 \times 3$ orbit-aggregated skew matrix $M_{\mathrm{orb}}(c) = (c+1) A_{\mathrm{orb}} - (c-1) A_{\mathrm{orb}}^\top - \frac{1}{2}(H_{2,\mathrm{orb}} + H_{2,\mathrm{orb}}^\top)$ is
   $$M_{\mathrm{orb}}(c) \;=\; \begin{pmatrix} 0 & \frac{1}{2} + c & -m(c + 1) - \frac{1}{2} \\ \frac{1}{2} - c & 0 & \frac{1}{2} + c \\ m(c - 1) - \frac{1}{2} & \frac{1}{2} - c & 0 \end{pmatrix}.$$
   The explicit nonnegative 3-orbit dual vector $y_{\mathrm{orb}}(c) := \bigl(2c - 1,\; (2c - 1) m,\; 2c + 1\bigr)^\top$ (replicated identically across all $h$ blocks and normalized by $h[(2c-1)(m+1) + (2c+1)] > 0$) satisfies the exact identity
   $$M_{\mathrm{orb}}(c)^\top y_{\mathrm{orb}}(c) \;=\; \frac{1}{2} \begin{pmatrix} m(2c - 3) - (2c + 1) \\ 0 \\ -(2c - 1)(m + 1) \end{pmatrix} \;\le\; \mathbf{0} \qquad\forall\, m \ge 1,\; h \ge 3m + 1,\; c \in \Bigl[\frac{1}{2},\; \frac{3}{2}\Bigr]!$$
   In particular, $v(M(c)) \le 0$ holds unconditionally on every `D21(m, h)` for **both** $c = 3/2$ (**`Live Gate 8`: `M_avg^(3)` / `CH(3)`**) AND $c = 1$ (**`CH(4)`**) — in fact for all $c \in [\frac{1}{2}, \frac{3m+1}{2(m-1)}]$ ($m \ge 2$) and all $c \ge \frac{1}{2}$ ($m = 1$).
2. **All Sawtooth Circulant Blowups $D = C_L^{1..k}[H_0, \dots, H_{L-1}]$:** Whenever $L \ge 3k + 1$ and each block $H_r$ is vertex-transitive with $|H_2(H_r)| \ge 2|A(H_r)|$ (including every $C_{s_r}^{1..a_r}$ and $\overline{K}_{s_r}$, hence ALL Wave 13 sawtooths `W13-Om3-80`, `D_66`, and $\mathcal{S}_q$ for all $q \ge 3$), the orbit-neutral uniform-per-block dual $y_{(r, u)} := \frac{1}{L |V(H_r)|}$ makes every inter-block column sum of $A$, $A^\top$, $H_2$, $H_2^\top$ equal to $\frac{k}{L}, \frac{k}{L}, \frac{2k}{L}, \frac{2k}{L}$, canceling inter-block terms identically to $0$ and leaving only $\frac{1}{L}(M(c; H_r)^\top \mathbf{1}/|V(H_r)|) \le \mathbf{0}$ for **every** $c \in \mathbb{R}$. $\blacksquare$

#### Lean-Ready Target Signatures (Suite 2 — Read-Only Blueprint for `LeanCH/DATG/`)
```lean
theorem qfree3_fas_opening_zero_N2_loss {V : Type*} [Fintype V] [DecidableEq V]
    (D D0 : Digraph V) (F : Finset (V × V)) (π : V ≃ Fin (Fintype.card V))
    (hQ3 : QFree D 3) (hOpen : IsFASOpening D D0 F π) :
    ∀ i j, N2 D0 i j → N2 D i j ∧ π i < π j

theorem parabolicEnvelope_all_weighted_C4 (w : Fin 4 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds C4Digraph w

theorem parabolicEnvelope_all_weighted_C5 (w : Fin 5 → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ParabolicEnvelopeHolds C5Digraph w

theorem parabolicEnvelope_lex_indep_lift {L : ℕ} (H : Digraph (Fin L)) (sizes : Fin L → ℕ)
    (hH : ∀ W : Fin L → ℝ, (∀ a, 0 ≤ W a) → ParabolicEnvelopeHolds H W) :
    ∀ w, (∀ v, 0 ≤ w v) → ParabolicEnvelopeHolds (lexIndepBlowup H sizes) w

theorem d21_mC_dual_closure (m h : ℕ) (hm : 1 ≤ m) (hh : 3 * m + 1 ≤ h)
    (c : ℝ) (hc1 : (1 : ℝ) / 2 ≤ c) (hc2 : c ≤ 3 / 2) :
    ∃ y ∈ simplex (Fin (3 * h)), ∀ j, (mC_matrix (D21 m h) c).transpose.mulVec y j ≤ 0
```

---

## 4. Suite 3 — Orbit-Neutral Generalized Pencil (`Thm B4.1+`) & `¬StrictSubsetGrowthK k` (`Live Gate 5`) `[PROVED — LEAN-READY]`

### Theorem 3A (Orbit-Neutral Generalized Pencil Duality & Invariance — `Thm B4.1+`) `[PROVED — LEAN-READY]`
For any digraph $D = (V, A)$ with $\delta^+(D) \ge 1, \delta^-(D) \ge 1$ and $k \ge 1$, define the four generalized spectral pencils $\rho_{\mathrm{gen}}(N, B) := \max\{\lambda \ge 0 : \exists y \in \Delta_n,\, (N - \lambda B) y \ge 0\}$ for $(N, B) \in \{(H_k, A), (H_k^\top, A^\top), (H_k^\top, A), (H_k, A^\top)\}$. Then:
1. **Exact Minimax Duality:** $\rho_{\mathrm{gen}}(H_k, A) \ge k \iff \forall w \in \Delta_n,\, \exists u \in V,\, (H_k w)_u \ge k (A w)_u$ (exact weighted `OAI(k)`!). Symmetrically $\rho_{\mathrm{gen}}(H_k^\top, A^\top) \ge k \iff$ weighted `OAI(k)` on $D^{\mathrm{rev}}$; $\rho_{\mathrm{gen}}(H_k^\top, A) \ge k \iff \forall w \in \Delta_n,\, \exists u,\, |B_k^-(u)|_w \ge k |O(u)|_w$.
2. **Exact Positive-Weight Column-Scaling Invariance:** For every $w \in \mathbb{R}_{>0}^V$, $\rho_{\mathrm{gen}}(N \operatorname{diag}(w), B \operatorname{diag}(w)) = \rho_{\mathrm{gen}}(N, B)$ (Proof: change of variables $\tilde{y}_j := w_j y_j / \sum_\ell w_\ell y_\ell$ is a bijection on $\Delta_n$ preserving $(N \operatorname{diag}(w) - \lambda B \operatorname{diag}(w)) y \ge 0$).
3. **Exact Independent-Set Blowup Invariance on `QFree(k)`:** For any `QFree(k)` digraph $D$ and any integer blowup $D[\overline{K}_{s_1}, \dots, \overline{K}_{s_n}]$ ($s_i \ge 1$), $\rho_{\mathrm{gen}}(H_k(D[\overline{K}_s]), A(D[\overline{K}_s])) = \rho_{\mathrm{gen}}(H_k(D), A(D))$ (Proof: because $D$ is `QFree(k)`, no $t$-walk ($1 \le t \le k$) returns to the same block, so $H_k(D[\overline{K}_s])$ and $A(D[\overline{K}_s])$ are exact Kronecker block-copies of $H_k(D)$ and $A(D)$ with zero diagonal blocks; collapsing $Y_i := \sum_{u \in B_i} y_u$ and lifting $y_u := Y_i / s_i$ is an exact bijection on feasible $\lambda$).
4. **Exact Evaluation $= k$ on All Wave 13 Sawtooths:** On any $C_{2k+1}^{1..2}[H_0, \dots, H_{2k}]$ where every block $H_r$ is vertex-transitive ($C_{s_r}^{1..a_r}$ or $\overline{K}_{s_r}$ with $0 \le k a_r \le s_r - 1$, which holds on all $\mathcal{S}_q$, `W13-Om3-80`, and `D_66`), the block-uniform vector $y_{(r, u)} = \frac{1}{(2k+1) s_r}$ gives exact $(H_k y)_v = \frac{2k}{2k+1} + \frac{k a_r}{(2k+1) s_r} = k \bigl(\frac{2}{2k+1} + \frac{a_r}{(2k+1) s_r}\bigr) = k (A y)_v$ at every vertex $v$ (and identically for $H_k^\top, A^\top$), certifying $\rho_{\mathrm{gen}} = k$ across all four pencils. $\blacksquare$

---

### Theorem 3B (Corrected `(SSG-EXACT)` & Four Unconditional `¬StrictSubsetGrowthK k` Closures — `Live Gate 5`) `[PROVED — LEAN-READY]`

Recall `LeanCH/DATG/AllQOAIAndL02.lean` (`Live Gate 5`): `StrictSubsetGrowthK k D` asserts that for every nonempty proper $U \subsetneq V$, setting $B := N^+(U)$ and $C := \bigcup_{t=2}^k N^t(U)$, we have $(k - 1)|U| + |C| < k|B|$. Define the **refutation margin**
$$M_k(U) \;:=\; (k - 1)|U| + |C| - k|B|.$$
Refuting `StrictSubsetGrowthK k D` means finding a nonempty proper $U \subsetneq V$ with $M_k(U) \ge 0$.

1. **Corrected Shortcut-Capture Identity `(SSG-EXACT-FIXED)`:** For every nonempty proper $U \subsetneq V$:
   $$M_k(U) \;=\; \bigl(|C \setminus B| - (k - 1)|B \setminus U|\bigr) + (k - 1)|U \setminus B| - |B \setminus C| \;=\; |C \setminus B| + |B \cap C| - |B| - (k - 1)|B \setminus U| + (k - 1)|U \setminus B|.$$
   *Proof:* Write $|U| = |U \cap B| + |U \setminus B|$, $|B| = |U \cap B| + |B \setminus U|$, and $|C| = |C \setminus B| + |B \cap C| = |C \setminus B| + |B| - |B \setminus C|$. Then $(k-1)|U| + |C| - k|B| = (k-1)(|U \setminus B| - |B \setminus U|) + |C \setminus B| - |B \setminus C|$. $\blacksquare$

2. **Theorem 3B(i) — 10-Line Universal Cyclic-Block Blowup `¬SSG(q)` Closure (ALL Sawtooths $\mathcal{S}_q$, `W13-Om3-80`, `D_66`, `C_4[C_4]`, `C_4[C_7^{1,2}]`, `C_4[\overline{K}_s]`):**  
   Let $q \ge 2$, $m \ge 1$, $L := mq + 1$, and $D := C_L^{1..m}[H_0, \dots, H_{L-1}]$ where each block $H_r$ has $s_r = |V(H_r)| \ge 1$ and is either an independent set ($r \in A_0$, $\Delta^+(H_r) = 0$) or has $\delta^-(H_r) \ge 1$ ($r \in A_1$, e.g. any $C_{s_r}^{1..a_r}$ with $a_r \ge 1$). Then:
   $$\sum_{r=0}^{L-1} M_q\bigl(V(H_r)\bigr) \;\ge\; (q - 2)\sum_{r \in A_0} s_r \;\ge\; 0.$$
   Hence **some block $U = V(H_r)$ satisfies $M_q(U) \ge 0$**, unconditionally refuting `StrictSubsetGrowthK q D`!  
   *Proof.* Set $U_r := V(H_r)$ (nonempty proper since $L \ge 3$) and $N := \sum_{r=0}^{L-1} s_r$.
   - For $r \in A_0$: $N^+(U_r) = \bigcup_{j=1}^m U_{r+j}$ has size $\sum_{j=1}^m s_{r+j}$. Every $j \in \{2, \dots, mq\}$ is a sum of $t \in \{2, \dots, q\}$ jumps in $\{1, \dots, m\}$, so $\bigcup_{j=2}^{mq} U_{r+j} \subseteq C_q(U_r)$. Moreover, if $r + 1 \in A_1$, then $\delta^-(H_{r+1}) \ge 1$ yields $U_{r+1} \subseteq N^2(U_r) \subseteq C_q(U_r)$ via $U_r \to U_{r+1} \to U_{r+1}$. Hence $|C_q(U_r)| \ge N - s_r - s_{r+1} \cdot \mathbf{1}_{r+1 \in A_0}$, giving
     $$M_q(U_r) \;\ge\; (q - 1) s_r + N - s_r - s_{r+1}\cdot\mathbf{1}_{r+1 \in A_0} - q \sum_{j=1}^m s_{r+j} \;=\; N + (q - 2) s_r - s_{r+1}\cdot\mathbf{1}_{r+1 \in A_0} - q \sum_{j=1}^m s_{r+j}.$$
   - For $r \in A_1$: $\delta^-(H_r) \ge 1$ gives $N^+(U_r) = U_r \cup \bigcup_{j=1}^m U_{r+j}$ (size $s_r + \sum_{j=1}^m s_{r+j}$), $U_r \subseteq N^2(U_r)$ (every $v \in H_r$ has an in-neighbor $u \in H_r$ which itself has an in-neighbor $w \in H_r$), and $U_{r+1} \subseteq N^2(U_r)$ via $U_r \to U_r \to U_{r+1}$. Hence $C_q(U_r) = V$ (size $N$), giving
     $$M_q(U_r) \;=\; (q - 1) s_r + N - q\Bigl(s_r + \sum_{j=1}^m s_{r+j}\Bigr) \;=\; N - s_r - q \sum_{j=1}^m s_{r+j}.$$
   Summing over all $r \in \mathbb{Z}_L$ uses $\sum_r N = (mq + 1) N$ and $-q \sum_r \sum_{j=1}^m s_{r+j} = -mq N$, whose sum is $+N = \sum_{r \in A_0} s_r + \sum_{r \in A_1} s_r$. The $-\sum_{r \in A_1} s_r$ cancels $+\sum_{r \in A_1} s_r$ identically, leaving
   $$\sum_{r=0}^{L-1} M_q(U_r) \;\ge\; \sum_{r \in A_0} (q - 1) s_r - \sum_{r \in A_0,\, r+1 \in A_0} s_{r+1} \;\ge\; (q - 2) \sum_{r \in A_0} s_r \;\ge\; 0. \qquad \blacksquare$$

3. **Theorem 3B(ii) — Out-Twin Closure Monotonicity:**  
   If $u, v \in V$ are **out-twins** ($O(u) = O(v)$), then for any $U$ containing $u$ with $v \notin U$, adding $v$ to $U$ leaves $N^+(U)$ and $C_k(U)$ **unchanged** while increasing $(k-1)|U|$ by $+(k-1) > 0$:
   $$M_k(U \cup \{v\}) \;=\; M_k(U) + (k - 1).$$
   Thus any optimal `SSG(k)` refuter $U$ is a union of complete out-twin classes (and explains why $C_4[\overline{K}_3]$ has all singletons at $-1$ yet is refuted at $-1 + 2 \cdot 2 = +3$ by a single out-twin class $B_0$!). $\blacksquare$

4. **Theorem 3B(iii) — 10-Line Universal $\delta^+(D) \ge 2$ AND $\delta^-(D) \ge 2$ Exclusion for `Live Gate 5` ($k \ge 3$):**  
   Let $D$ be any finite loopless `QFree(k)` digraph ($k \ge 3$) with $\delta^+(D) \ge 1$ and $\delta^-(D) \ge 1$. If $D$ satisfies `StrictSubsetGrowthK k`, then **$\delta^+(D) \ge 2$ AND $\delta^-(D) \ge 2$**.
   *Proof.*
   - **$\delta^+(D) \ge 2$:** Suppose $d^+(v) = 1$, with $O(v) = \{x\}$. Take $U = \{v\}$ (nonempty proper since $n > k \ge 3$). Starting from $v \to x$ and walking forward greedily along out-arcs ($d^+ \ge 1$) produces a directed walk $v = x_0 \to x_1 \to x_2 \to \dots \to x_k$. By `QFree(k)`, the $k - 1$ vertices $x_2, \dots, x_k$ are pairwise distinct (any repeat $x_i = x_j$ with $2 \le i < j \le k$ creates a cycle of length $j - i \le k - 2 < k$) and all lie in $C_k(\{v\})$. Hence $|C_k(\{v\})| \ge k - 1$, giving $M_k(\{v\}) = (k - 1) + |C_k(\{v\})| - k \cdot 1 \ge k - 2 \ge 1 > 0$, contradicting `SSG(k)`.
   - **$\delta^-(D) \ge 2$ (works for ALL loopless digraphs with $k \ge 3$, doesn't even need `QFree(k)`!):** Suppose $d^-(w) = 1$ with unique in-neighbor $v$ ($I(w) = \{v\}$). Take the nonempty proper set $U := V \setminus \{v\}$ ($|U| = n - 1$).
     1. Since $I(w) = \{v\}$ and $v \notin U$, we have $w \notin N^+(U)$, so $|N^+(U)| \le n - 1$.
     2. We claim **$C_k(U) = V$** (size $n$)! Fix any $z \in V$. Walk backward three steps using $\delta^-(D) \ge 1$: pick $y \in I(z)$, $x \in I(y)$, and $t \in I(x)$ (all loopless, so $x \ne y$ and $t \ne x$). Because $x \ne t$, **at least one of $x$ or $t$ is distinct from $v$**, i.e., belongs to $U$:
        - If $x \in U$, then $x \to y \to z$ is a directed 2-walk from $U$ to $z$, so $z \in N^2(U) \subseteq C_k(U)$.
        - If $t \in U$, then $t \to x \to y \to z$ is a directed 3-walk from $U$ to $z$, so $z \in N^3(U) \subseteq C_k(U)$ (since $k \ge 3$!).
     3. Hence $M_k(U) = (k - 1)(n - 1) + n - k |N^+(U)| \ge (k - 1)(n - 1) + n - k(n - 1) = +1 > 0$, contradicting `SSG(k)`!
   - **Generalization to $U = V \setminus I_D(w)$:** For any $w \in V$ such that $D[I_D(w)]$ has no directed path of length $k - 2$, every vertex $z \in V$ admits a backward walk of length $\le k$ escaping $I_D(w)$ at step $t \in \{2, \dots, k\}$, so $C_k(U) = V$ and $M_k(U) \ge k |K(w)| - (k - 1) d^-(w)$ where $K(w) := \{z : I_D(z) \subseteq I_D(w)\}$, refuting `SSG(k)` whenever $k|K(w)| \ge (k-1) d^-(w)$. $\blacksquare$

#### Lean-Ready Target Signatures (Suite 3 — Read-Only Blueprint for `LeanCH/DATG/`)
```lean
theorem ssg_exact_shortcut_capture {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (U : Finset V) :
    ((k - 1 : ℤ) * U.card + (shellUnion D k U).card - k * (outNbrs D U).card)
      = ((shellUnion D k U \ outNbrs D U).card : ℤ)
        + (outNbrs D U ∩ shellUnion D k U).card - (outNbrs D U).card
        - (k - 1) * (outNbrs D U \ U).card + (k - 1) * (U \ outNbrs D U).card

theorem not_ssg_of_cyclicBlockBlowup (q m : ℕ) (hq : 2 ≤ q) (hm : 1 ≤ m)
    (H : Fin (m * q + 1) → BlockDigraph) (hB : ∀ r, IsIndep (H r) ∨ MinInDegGeOne (H r)) :
    ¬ StrictSubsetGrowthK q (cyclicBlockBlowup m H)

theorem ssg_minDeg_ge_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (k : ℕ) (hk : 3 ≤ k) (hQ : QFree D k)
    (hPosOut : ∀ v, 1 ≤ outDeg D v) (hPosIn : ∀ v, 1 ≤ inDeg D v)
    (hSSG : StrictSubsetGrowthK k D) :
    (∀ v, 2 ≤ outDeg D v) ∧ (∀ v, 2 ≤ inDeg D v)
```

---

## 5. Open Frontier & Highest-Leverage Next Moves (`[OPEN]`)

1. **Closing `Live Gate 9` (`SVB-3` / `SVB-RELAX` on `QFree(2)`):** Our `QFree(2)` discovery shows that `M(3/2) 1 >= 0` (nonzero) is likely impossible **even with 3-cycles**. Because `Thm 1C` already proves any witness has positive Markov TT-density and `Thm 1B` forces $\delta^+ \ge 2, \Delta^+ \ge 3, \mathrm{fas} \ge 3$, the cleanest remaining analytic attack is a **second-moment / edge-weighted discharging** refinement of `Thm 1C` replacing the uniform bound $n_2^+(u) \ge d^+(v) - |O(u) \cap O(v)|$ with the exact union size $|\bigcup_{v \in O(u)} O(v) \setminus O(u)|$ (which captures the double-counting of TT chords inside $G[O(u)]$).
2. **Closing Cyclic `PE` (`Live Gate 7`) Beyond $C_4, C_5$ & Lexicographic Towers:** `Thm 2A` eliminates $N_2(D_0)$ erosion on all cyclic `QFree(3)` digraphs, while `Thm 2B(i)-(ii)` proves Full `PE` on weighted $C_4$ and $C_5$ via **only 3 explicit potentials** after rotating the minimum weight to the last vertex. The exact next target is: (a) **weighted $C_L$ for all $L \ge 6$** via the same $w_{L-1} = \min w$ shift + 3-potential / half-circle family; (b) **all weighted TT-free cyclic `QFree(4)` digraphs** via `Conj Slot7-C1` (which survived all adversarial tests with `0` violations); and (c) **bounded-FAS cyclic `QFree(3)`** combining `Thm 2A` (`QFree(3)` zero-$N_2$-loss FAS opening) with `HR-T4` backward-arc accounting.
3. **Closing `Live Gate 5` (`¬StrictSubsetGrowthK k`):** With $\delta^+ \ge 2, \delta^- \ge 2$, all cyclic-block blowups, and out-twin classes closed (`Thm 3B`), the next structural target is proving **random/probabilistic subset expectation** $\mathbb{E}_{U}[M_k(U)] \ge 0$ under a degree-tilted product measure $p_v \in (0, 1)$ (or showing that an out-ball / hitting-set sweep forces $M_k(U) \ge 0$ on every `QFree(k)` digraph with $\delta^\pm \ge 2$).

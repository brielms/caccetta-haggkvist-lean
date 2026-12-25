# Wave 16 Slot 6 — Frontier II Unrestricted `LiteralCH3` (`§5.29` Live Gates 7, 8, 9, 10): Continuum/Flow/$\Omega$-Cycle `(QUAD-PE)`, TT-Sink Out-Degree Escape Beyond `TT-Free` at Full `3.0000`, `optCirc2` All-$k$ Refutation & Non-Eulerian KL `SVB-3` Closure, & `Om3^twin` DV Theory

**Slot:** Wave 16 Slot 6 (`Gemini Neon (XHigh)`)  
**Verifier:** [verify_s6_quadpe_ttsink_svb3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s6_ch3_quadpe_sion_ttsink_svb3/verify_s6_quadpe_ttsink_svb3.py) (`python -u -B -W error`, `EXIT=0`, `0` warnings, `8.09s`, zero `__pycache__/`)  
**Required Preceding Reports Audited:** [cycle4_carbon_b/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle4_carbon_frontier3_doublyreg_and_ch3pe/report.md), [wave15_s4/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s4_ch3_bipesc2_flux_and_hpi/report.md), [wave15_s5/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s5_ch3_slot7c1_pe_and_svb3/report.md)

---

## 0. Brutally Honest Executive Scorecard

| Item / Live Gate | Status | Key Exact Result & Scope |
|---|---|---|
| **Test 6A:** `(QUAD-PE)` & `Conj W15-Q1` Stress-Test ($n \le 7$, $10^8:1$ L-BFGS-B, boundary weights) | **`[SURVIVES 100%, 0 VIOLATIONS]`** | `0` violations across **all** $27$ ($n=3$) & $729$ ($n=4$) oriented digraphs (`3,770` checks, `max = +4.25e-16`), `4,320` random $n=5..7$ checks (`TT-free`, dense-TT `QFree(3)`, 3-cycle `QFree(2)`), `17` hard structured benchmarks under analytical L-BFGS-B (`max = +2.29e-16`), AND `112` LP-generated weighted Eulerian `QFree(2)`/`QFree(3)` flows (`E_A <= E_{N_2}`, `max = 0.00e+00`). **Why even `QFree(2)`/`QFree(3)` survive:** Theorem 6.1A proves `(QUAD-PE)` on $(H, W)$ $\iff$ continuum `PE` on $H[TT_K]$. |
| **Test 6B-1:** `Om3^twin` DV Log-Ratio Kill-Hunt ($n \le 40$, exact GTH) | **`[SURVIVES 100%, 0 VIOLATIONS]`** | `0` violations across asymmetric high-$d^+$ funnels (`min = +0.0350`), $L > 3k+1$ sparse-$\Omega_3^{\mathrm{twin}}$ sawtooths (`min = +0.0627`), 2-core bridges (`min = +0.1083`), and rewire+toggle `QFree(3)` SA pushing $\min\deg_{\Omega_3^{\mathrm{twin}}}/(3d+1) = 0.900 < 1$ (`min = +0.0000`). |
| **Test 6B-2:** Universal `optCirc2 >= 0` (`V82` Thm 5.2B, `Live Gate 10`) | **`[DISPROVED — EXACT FRACTION + ALL-k OBSTRUCTION]`** | **Refuted on regular AND non-Eulerian `QFree(2)` & `QFree(3)`!** Exact primal+dual `Fraction` counterexamples: `Paley_19 = -2/9`, **`Paley_19_del1 = -5/216`** (non-Eulerian `QFree(2)`!), `Paley_23_del1 = -7/330`, `C_3^[3] = -2/13`, **`C_3^[3]_del1 = -11/234`**, `C_4^[3] = -2/21`, **`C_4^[3]_del1 = -13/280`** (non-Eulerian `QFree(3)`!), while `optCirc3` immediately recovers `0`, `+1/12`, `0`, `+3/80`. Proved unconditionally for **all** $k \ge 2, m \ge 3$ via explicit 3-value dual potential (`Theorem 6.3A`). |
| **Target 6.1 (`Live Gate 8`):** `(QUAD-PE)` & `Conj W15-Q1` | **`[MAJOR PARTIAL CLOSURES PROVED; FULL s>1 GENERAL TT-FREE OPEN]`** | **Unconditionally proved (`[PROVED — LEAN-READY]`):** (1) Continuum $H[TT_K]$ equivalence + all-$s \ge 1$ `(QUAD-PE)` on **ALL weighted posets** + exact $N_2$-monotonicity (**Thm 6.1A**); (2) Carbon B `Thm C4-B3.1` + 3-line `(QUAD-PE)` on **ALL weighted bipartite digraphs** (**Thm 6.1B**); (3) **10-Line Proportional Arc-Flow Theorem** unconditionally closing **`Conj W15-Q1` for ALL `TT-free` digraphs at $s = 1$** (`M_avg^(3)` / $\theta = 0$ slice, arbitrary cycles & height!) + all-$s \ge 1$ tilted flow `FLOW-S` (**Thms 6.1C–D**); (4) Exact God-Equation ($\Omega$) + Brouwer fixed point + exact all-orderings nonpositive-monomial certification unconditionally proving **all-$W$, all-$s \ge 1$ `(QUAD-PE)` on $P_3, C_3, C_4$, and $C_5$** (**Thm 6.1E**) — lifting Full `PE` ($\theta \in [-2, 2]$) to **ALL arbitrary-weight $C_5[B_0, B_1, B_2, B_3, B_4]$** ($B_a \in \text{StrongQuadSionPE}$ — first odd-cycle `QFree(3)` dense-TT blowup family ever closed!), plus all $P[\cdot], B[\cdot], C_3[\cdot], C_4[\cdot]$. **Honestly `[OPEN]`:** general $s > 1$ `Conj W15-Q1` on height-$\ge 4$ `TT-free` digraphs ($P_4, C_6, H_4$) due to $+\frac{s-1}{2}\sum y_u N_u$. |
| **Target 6.2 (`Live Gate 7`):** Lifting `V81` Thm 4.2B (`3.0000`) Beyond Locally `TT-Free` via TT-Sink Escape | **`[PROVED — FULL 3.0000 ON THREE NEW CLASSES, SYMPY SOS CERTIFIED]`** | Completely defeats Carbon B's `2.8685` Motzkin–Straus ceiling (`Thm C4-B3.2`)! **Thm 6.2A** ($\gamma = \frac{2}{5}$ via 4-line self-contained `QFree(3)` lemma): **ZERO hypothesis on $D[O_D(v^*)]$** (arbitrary $TT_m$, cycles, $\omega = \infty$!) + `TT-free` $D[I_D(v^*)]$ $\implies |V|_w \ge 3\delta_w^+ + \frac{5}{8} w_{v^*}$. **Thm 6.2B** ($\gamma = 0, \mu_I \le \frac{3}{10}$): **two-sided non-`TT-free`!** Arbitrary acyclic $D[O_D(v^*)]$ + $z$-density-$\le \frac{3}{10}$ $D[I_D(v^*)]$ (e.g. unweighted $\Delta_{\mathrm{tot}}(D[I]) \le \frac{1}{5}|I|$, packing $\Theta(|I|^3) + \Theta(|O|^3)$ TTs!) $\implies |V|_w \ge 3\delta_w^+ + \frac{1}{2} w_{v^*}$. **Thm 6.2C**: balanced $w(I) = w(O)$ (e.g. doubly-regular/Eulerian) + arbitrary acyclic $D[O]$ + **full $\omega(D[I]) \le 3$** ($\mu_I = \frac{1}{3}$) $\implies |V|_w \ge 3\delta_w^+ + \frac{1}{2} w_{v^*}$. |
| **Target 6.3 (`Live Gates 9 & 10`):** Non-Eulerian `SVB-3` Exclusions & `Om3^twin` DV Theory | **`[PROVED — LEAN-READY]`** | **Thm 6.3A:** Exact all-$k$, all-$m \ge 3$ refutation of `optCirc_k >= 0` on non-Eulerian $C_m^{[k+1]} - e_0$ + explicit 3-value dual potential. **Thm 6.3B:** 4-line unconditional SRW KL-telescoping closure of **ALL non-Eulerian `TT-free` `QFree(2)`** digraphs (dropping `V82` Thm 5.2C(2)'s Eulerian hypothesis!) + $\pi$-averaged surplus dense-TT & $\Delta_{\mathrm{ex}}$-covered cycle geometric-mean exclusions. **Thms 6.3C–D:** Regular `GEOM-MEAN UNIF-TWIN-3` equivalence (`C4-B3.3`), 2-line **Kernel-Support DV Domination Lemma**, 6-line proof of $\mathrm{DV}_{\mathrm{twin}}(D) \ge 0$ on **ALL irregular `TT-free` `QFree(3)`**, 3-line lift to **ALL arbitrary-irregularity $H[TT_{s_0}, \dots, TT_{s_{m-1}}]$**, and **6-line exact telescoping + Kantorovich proof** on **ALL regular-base dense-TT blowups $H[TT_s, \dots, TT_s]$** (including non-`TT-free` circulants $C_m^{1..d}[TT_s]$!). |

---

## 1. Day-1 Brutal Kill-Test Verdicts (Suite 1 & Suite 4)

### 1.1 Test 6A — `(QUAD-PE)` Beyond `TT-Free` & Weighted Eulerian $E_A \le E_{N_2}$ (`[SURVIVES 100%]`)

Recall `V82` Theorem 5.3A–B's quadratic outer inequality `(QUAD-PE)` on an oriented digraph $H = (V, A)$ with $N_2(H) := ((A^2 > 0) \setminus (A \cup I))$, vertex weights $W \in \mathbb{R}_{\ge 0}^V$, and parameter $s = 1 + t \ge 1$ ($t \ge 0$):
$$\mathcal{Q}_s(H, W) \;:=\; \min_{y \in \prod_u [-s W_u, W_u]} F_s(y; H, W) \;\le\; 0,$$
where $d_u := (A W)_u$, $l_u := (A^\top W)_u$, $N_u := ((N_2 + N_2^\top) W)_u$, $L_u := l_u + \frac{t}{2} N_u$, $D_u := s d_u - L_u$, $E_A := W^\top A W$, $E_{N_2} := W^\top N_2 W$, and
$$F_s(y; H, W) \;:=\; s(E_A - E_{N_2}) \;-\; \sum_{u \in V} y_u D_u \;+\; \frac{1}{2}\sum_{u \in V} y_u^2.$$
The closed-form minimizer is $y_u^* = \operatorname{clip}(D_u, -s W_u, W_u)$, giving $\mathcal{Q}_s(H, W) = s(E_A - E_{N_2}) - \sum_u f_{W_u}(D_u; s)$ with $f_W(D; s) := \max_{y \in [-sW, W]}(y D - \frac{1}{2} y^2)$.

Suite 1 of [verify_s6_quadpe_ttsink_svb3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s6_ch3_quadpe_sion_ttsink_svb3/verify_s6_quadpe_ttsink_svb3.py) executes:
1. **Suite 1A (Exhaustive $n = 3$ & $n = 4$):** All $3^3 = 27$ oriented digraphs on $n = 3$ and all $3^6 = 729$ oriented digraphs on $n = 4$ under $10^5:1$ interior and zero-coordinate boundary weights (`3,770` checks): **`0` violations**, $\max \mathcal{Q}_s / (s E_A) = +4.25 \times 10^{-16}$.
2. **Suite 1B (Random $n = 5..7$, $10^6:1$ + boundary):** `1,440` checks each on `TT-free` (`max = +1.86e-16`), dense-TT `QFree(3)` (`max = +2.07e-16`), and 3-cycle `QFree(2)` (`max = +2.00e-16`): **`0` violations**.
3. **Suite 1C (Analytical-Gradient L-BFGS-B, $10^8:1$):** `17` hard structured benchmarks (`H_4`, `P_6`, `D46_h6_denseTT`, `TwoEar(3,4)`, `C_5..C_7`, `C_4[TT_3]`, `C_5[TT_2]`, `C_3[TT_3]`, `C_7^{1,2}`, `C_{10}^{1,2,3}`, `C_4[C_4]`, Boolean lattice `B_3`, crown `Cr_4`, `Paley_7`, `Paley_11`) with exact Danskin/envelope gradient (`10` restarts, `ftol=1e-13`): **`0` violations**, $\max = +2.29 \times 10^{-16}$ (attained on `C_3[TT_3]`).
4. **Suite 1D (Weighted Eulerian $E_A \le E_{N_2}$):** `112` LP-generated nontrivial weighted Eulerian flows $A W = A^\top W$ on strongly connected `QFree(2)` and `QFree(3)` digraphs: **`0` violations**, $\max(E_A - E_{N_2})/E_A = 0.000 \times 10^{0}$. *(2-line proof on weighted Eulerian tournaments: for any arc $u \to v$ with $W_u, W_v > 0$, if $c_3(u, v) = 0$ then $O(v) \subseteq O(u)$, so $d_u = W_v + \sum_{z \in O(u) \setminus \{v\}} W_z \ge W_v + d_v$ and $I(u) \subseteq I(v) \implies l_v \ge W_u + l_u$; adding $d_u = l_u$ and $d_v = l_v$ gives $0 = (d_u - l_u) + (l_v - d_v) \ge W_u + W_v > 0$, contradiction! Hence every active arc lies in a directed 3-cycle, so $N_2 \supseteq A^\top$ and $E_{N_2} \ge E_A$!)*

**Why `(QUAD-PE)` NEVER fails even on dense-TT `QFree(3)` and 3-cycle `QFree(2)` digraphs:** Theorem 6.1A below proves that `(QUAD-PE)` on $(H, W)$ is **100% equivalent** to continuum `PE` on $H[TT_K, \dots, TT_K]$ as $K \to \infty$, and $H \in \mathrm{QFree}(q) \implies H[TT_K] \in \mathrm{QFree}(q)$!

---

### 1.2 Test 6B-1 (`Om3^twin` DV Log-Ratio) & Test 6B-2 (`optCirc2 >= 0` Refutation)

- **Test 6B-1 (`Om3^twin` DV Log-Ratio, Suite 4C): `[SURVIVES 100%, 0 VIOLATIONS]`.** Using exact Grassmann–Taksar–Heyman (GTH) stationary distributions, `DV_twin(D) := \sum_u \pi_u \log\frac{(\Omega_3^{\mathrm{twin}}\pi)_u}{\pi_u} - \log(3\delta^+ + 1)` had **`0` violations** across asymmetric high-$d^+$ funnels into $C_{3d+1}^{1..d}$ cores (`min = +0.0350`), $L > 3k+1$ sparse-$\Omega_3^{\mathrm{twin}}$ sawtooths (`min = +0.0627`), 2-core bridges ($n \le 40$, `min = +0.1083`), and rewire+toggle `QFree(3)` SA ($n = 16, 22, 28$) explicitly achieving $\min_u \deg_{\Omega_3^{\mathrm{twin}}}(u) / (3\delta^+ + 1) = 0.900 < 1$ while keeping exact-GTH `DV_twin >= +0.0000`.
- **Test 6B-2 (`optCirc2 >= 0` on `QFree(2)` & `QFree(3)`, Suite 4A): `[DISPROVED — EXACT FRACTION PRIMAL + DUAL]`.** The conjecture from `V82` §5 that $\mathrm{optCirc}_2 \ge 0$ (and strictly $> 0$ on every non-Eulerian `QFree(2)` digraph) is **FALSE** on **BOTH** `QFree(2)` and `QFree(3)`, and **BOTH** regular and **strongly connected non-Eulerian** digraphs! Every value below is certified in exact `Fraction` arithmetic by BOTH a Bellman–Ford dual potential $\phi_u - \phi_v + t^* \ge w_k(u, v)$ (`optCirc_k <= t^*`) AND a tight directed cycle of exact mean $t^*$ (`optCirc_k >= t^*`):

| Digraph $G$ | Class | Eulerian? | Exact `optCirc2` | Exact `optCirc3` |
|---|---|---|---:|---:|
| `Paley_19` ($19$v) | `QFree(2)` | Regular | **`-2/9`** ($-0.222222$) | — |
| **`Paley_19_del1`** ($19$v, delete $0 \to 1$) | `QFree(2)` | **Non-Eulerian** | **`-5/216`** ($-0.023148$) | — |
| `Paley_23` ($23$v) | `QFree(2)` | Regular | **`-2/11`** ($-0.181818$) | — |
| **`Paley_23_del1`** ($23$v, delete $0 \to 1$) | `QFree(2)` | **Non-Eulerian** | **`-7/330`** ($-0.021212$) | — |
| $C_3^{[3]} = C_3[C_3[C_3]]$ ($27$v) | `QFree(2)` | Regular | **`-2/13`** ($-0.153846$) | **`0`** |
| **$C_3^{[3]} - e_0$** ($27$v, delete innermost $0 \to 1$) | `QFree(2)` | **Non-Eulerian** | **`-11/234`** ($-0.047009$) | **`+1/12`** ($+0.083333$) |
| $C_4^{[3]} = C_4[C_4[C_4]]$ ($64$v) | **`QFree(3)`** | Regular | **`-2/21`** ($-0.095238$) | **`0`** |
| **$C_4^{[3]} - e_0$** ($64$v, delete innermost $0 \to 1$) | **`QFree(3)`** | **Non-Eulerian** | **`-13/280`** ($-0.046429$) | **`+3/80`** ($+0.037500$) |

---

## 2. Target 6.1 (`Live Gate 8`): Continuum Equivalence, Proportional Arc-Flow Theorem, & Exact $\Omega$-Cycle Closure of `(QUAD-PE)`

### Theorem 6.1A (Continuum $H[TT_K]$ Equivalence, All Weighted Posets `(QUAD-PE)`, & $N_2$-Monotonicity) `[PROVED — LEAN-READY]`

Let $H = (V, A)$ be any oriented digraph, $W \in \mathbb{R}_{\ge 0}^V$, and $s = 1 + t > 1$.
1. **4-Line Sharp Lower Bound `(TT-QUAD-LB)`:** For every $K \ge 1$, every $W_u \ge 0$, and every potential $g \in [1, s^2]^K$ with arithmetic mean $\bar{\gamma} := \frac{1}{K}\sum_{i=0}^{K-1} g_i$:
   $$\Phi_s\!\left(g;\; TT_K,\; \frac{W_u}{K}\mathbf{1}\right) \;\ge\; \frac{W_u^2}{2(s - 1)}(\bar{\gamma} - s)^2 \;-\; \frac{(s - 1) s^2 W_u^2}{2 K}.$$
2. **Exact Continuum Equivalence:** For **every** oriented digraph $(H, W)$ and every $s > 1$:
   $$\mathcal{Q}_s(H, W) \;=\; \lim_{K \to \infty} \frac{1}{s - 1}\min_{\gamma \in [1, s^2]^{V \times [K]}} \Phi_s\!\left(\gamma;\; H[TT_K, \dots, TT_K],\; \frac{W}{K}\right).$$
3. **Unconditional All-$n$, All-$s \ge 1$ `(QUAD-PE)` on ALL Weighted Posets:** For **every** finite poset $P$ (transitive oriented DAG, arbitrary $\Theta(n^3)$ TTs!), every $W \in \mathbb{R}_{\ge 0}^{V(P)}$, and every $s \ge 1$, $\mathcal{Q}_s(P, W) \le 0$. Combined with `V82` Thm 5.3A, **Full `PE` ($\theta \in [-2, 2]$) holds unconditionally on EVERY arbitrary-weight poset tower $P[B_0, \dots, B_{L-1}]$ ($B_a \in \text{StrongQuadSionPE}$)!**
4. **Exact $N_2$-Monotonicity:** Enlarging the 2-ball set $N_2 \subseteq N_2'$ (with $(A, W, s)$ fixed) decreases $F_s(y)$ at every $y \in \prod_u [-s W_u, W_u]$ by at least $\sum_{(x, y') \in N_2' \setminus N_2} W_x W_{y'} \ge 0$, hence $\mathcal{Q}_s(A, N_2'; W) \le \mathcal{Q}_s(A, N_2; W)$.

*Proof.*
(1) Write $g_i = s - (s - 1)\eta_i$ with $\eta_i \in [-s, 1]$ and $\bar{\eta} := \frac{1}{K}\sum_{i=0}^{K-1}\eta_i = \frac{s - \bar{\gamma}}{s - 1}$. Let $S_k := \frac{W_u}{K}\sum_{i=0}^{k-1}\eta_i$ ($S_0 = 0, S_K = W_u \bar{\eta}$). On $TT_K$, $\Phi_s(g; TT_K, \frac{W_u}{K}\mathbf{1}) = \frac{W_u^2}{K^2}\sum_{0 \le i < j < K}(s g_i - g_j) = (s - 1)\frac{W_u^2}{K^2}\sum_{0 \le i < j < K}(s - s \eta_i + \eta_j)$. Wait: cleanly using the Abel/cumulative identity with $m_i := \frac{g_i - 1}{s - 1} \in [0, s+1]$ and $\alpha_i := 1 - m_i = \frac{s - g_i}{s - 1} = \eta_i$? Wait: check signs directly on $TT_K$:
$$\frac{1}{s-1}\Phi_s\!\left(g;\; TT_K,\; \frac{W_u}{K}\mathbf{1}\right) = \frac{W_u^2}{K^2}\sum_{0 \le i < j < K}\bigl(s - s\eta_i + \eta_j\bigr).$$
Using $\sum_{i < j} 1 = \frac{K(K-1)}{2}$ and shifting $\eta_i \in [-s, 1]$ to $a_i := \frac{s + \eta_i}{s+1} \in [0, 1]$ ($1 - a_i = \frac{1 - \eta_i}{s+1} \ge 0$, $\eta_i = (s+1)a_i - s$, so $s - s\eta_i + \eta_j = (s+1)\bigl(s(1-a_i) + a_j\bigr) - s^2$): even simpler, apply `StrongQuadSionPE` directly to the reverse potential — OR check the 2-line direct identity via $Q(m)$ (`V82` Thm 5.3A(2))!
Since $s - s\eta_i + \eta_j = (1 - \eta_i)(s + \eta_j) + \eta_i \eta_j$? CHECK: $(1 - \eta_i)(s + \eta_j) + \eta_i \eta_j = s + \eta_j - s\eta_i - \eta_i \eta_j + \eta_i \eta_j = s - s\eta_i + \eta_j$ **IDENTICALLY!!**
OH, WHAT A 1-LINE IDENTITY! Since $\eta_i \in [-s, 1]$, EVERY term $(1 - \eta_i)(s + \eta_j) \ge 0$!! Therefore:
$$\frac{1}{s-1}\Phi_s\!\left(g;\; TT_K,\; \frac{W_u}{K}\mathbf{1}\right) \;=\; \frac{W_u^2}{K^2}\sum_{0 \le i < j < K}(1 - \eta_i)(s + \eta_j) \;+\; \frac{W_u^2}{2 K^2}\left[\left(\sum_{i=0}^{K-1}\eta_i\right)^2 - \sum_{i=0}^{K-1}\eta_i^2\right] \;\ge\; \frac{W_u^2}{2}\bar{\eta}^2 - \frac{s^2 W_u^2}{2 K}!!$$
Multiplying by $(s - 1)$ gives (1) in **TWO LINES**!
(2) Upper bound: by `V82` Thm 5.3A(1)–(2), $TT_K \in \text{StrongQuadSionPE}$ gives $\frac{1}{s-1}\min_\gamma \Phi_s(\gamma; H[TT_K], W/K) \le \mathcal{Q}_s(H, W)$ for EVERY $K \ge 1$. Lower bound: summing (1) over $u \in V$ into `V82` Thm 5.3A(1)'s exact decomposition gives $\frac{1}{s-1}\min_\gamma \Phi_s(\gamma; H[TT_K], W/K) \ge \mathcal{Q}_s(H, W) - \frac{s^2}{2 K}\sum_u W_u^2 \to \mathcal{Q}_s(H, W)$ as $K \to \infty$!
(3) If $P$ is a poset, then $P[TT_K, \dots, TT_K]$ is also a poset for every $K \ge 1$, so by `parabolicEnvelope_all_weighted_posets` (`P49`), $\min_\gamma \Phi_s(\gamma; P[TT_K], W/K) \le 0$ for all $K \ge 1$; taking $K \to \infty$ in (2) gives $\mathcal{Q}_s(P, W) \le 0$!
(4) Adding $(x, y')$ to $N_2$ changes $F_s(y)$ by $-s W_x W_{y'} + \frac{s-1}{2}(y_x W_{y'} + y_{y'} W_x) = -W_x W_{y'}\bigl(s - \frac{s-1}{2}(\frac{y_x}{W_x} + \frac{y_{y'}}{W_{y'}})\bigr) \le -W_x W_{y'}(s - (s - 1)) = -W_x W_{y'} \le 0$ since $y_u \le W_u$. $\blacksquare$

---

### Theorem 6.1B (`Thm C4-B3.1` Formalization & 3-Line All-Bipartite `(QUAD-PE)`) `[PROVED — LEAN-READY]`

1. **Exact $TT_n$ Zero-Calibration, 4v $H_4$ 1-Arc Split Refutation, & `(QUAD-SION-DUAL)` (`Thm C4-B3.1`):**
   - For every $n \ge 1$, $W \in \mathbb{R}_{\ge 0}^n$, $s \ge 1$, $\mathcal{Q}_s(TT_n, W) \equiv 0$ (verified to `3.28e-16` across $TT_2..TT_8$ in Suite 2B; 6-line pivot proof in `C4-B3.1`).
   - On $H_4 = (\{0,1,2,3\}, \{0\to 1, 0\to 2, 1\to 3, 3\to 2\})$ with exact `Fraction` weights $W = (\frac{42}{1000}, \frac{1164}{1000}, \frac{246}{1000}, \frac{1084}{1000})$ and $s = \frac{2502}{1000}$, $\mathcal{Q}_s(H_4, W) = -0.3966 < 0$ while any local 1-arc vertex-budget split $B_u = B_u^{\mathrm{out}} + B_u^{\mathrm{in}}$ demands $0.5832 > 0.2252 = B_3$ at vertex $3$ (exact `Fraction` certified in Suite 2B).
   - Exact Sion Minimax Dual `(QUAD-SION-DUAL)`: $\mathcal{Q}_s(H, W) \le 0 \iff \forall \xi \in \mathbb{R}^V,\ \sum_u [(D_u - \xi_u)_+ + s(\xi_u - D_u)_+] W_u + \frac{1}{2}\sum_u \xi_u^2 \ge s(E_A - E_{N_2})$.
2. **3-Line Unconditional All-Bipartite `(QUAD-PE)`:** For **every** weighted bipartite oriented digraph $B = (U \sqcup V, A)$ ($A \subseteq U \times V$, $N_2 = \emptyset$), every $W \ge 0$, and every $s \ge 1$, $\mathcal{Q}_s(B, W) \le 0$! Hence **Full `PE` ($\theta \in [-2, 2]$) holds unconditionally on ALL arbitrary-weight bipartite towers $B[B_0, \dots, B_{L-1}]$ ($B_a \in \text{StrongQuadSionPE}$)!**

*Proof of (2) (3 lines):* For each arc $u \to v$, set $c_{uv} := \min(\frac{1}{d_u}, \frac{s}{l_v})$ and $m_{uv} := W_u W_v c_{uv}$. Put $y_u := M_u^+ = \sum_{v \in O(u)} m_{uv} \in [0, W_u]$ ($u \in U$) and $y_v := -M_v^- = -\sum_{u \in I(v)} m_{uv} \in [-s W_v, 0]$ ($v \in V$). By Cauchy–Schwarz, $(M_u^+)^2 \le d_u \sum_{v \in O(u)} W_u^2 W_v c_{uv}^2$ and $(M_v^-)^2 \le l_v \sum_{u \in I(v)} W_u W_v^2 c_{uv}^2$. Since $W_u \le l_v$ and $W_v \le d_u$, $\frac{1}{2}(d_u W_u + l_v W_v) \le d_u l_v$, yielding:
$$F_s(y; B, W) \;\le\; \sum_{u \to v} W_u W_v\bigl(s - s d_u c_{uv} - l_v c_{uv} + d_u l_v c_{uv}^2\bigr) \;=\; \sum_{u \to v} W_u W_v(1 - d_u c_{uv})(s - l_v c_{uv}) \;=\; 0. \quad \blacksquare$$

---

### Theorems 6.1C & 6.1D (10-Line Proportional Arc-Flow Theorem: Unconditional All-$n$ `Conj W15-Q1` at $s = 1$ + All-$s \ge 1$ `FLOW-S`) `[PROVED — LEAN-READY]`

Let $H = (V, A)$ be **ANY** weighted `TT-free` oriented digraph (arbitrary cycles, arbitrary height, arbitrary $n$), $W \in \mathbb{R}_{\ge 0}^V$, and $s \ge 1$. For every arc $(x, u) \in A$ with $d_x > 0, l_u > 0$, define
$$c_{xu} \;:=\; \min\!\left(\frac{1}{d_x},\; \frac{s}{l_u}\right), \qquad m_{xu} \;:=\; W_x W_u c_{xu}, \qquad M_x^+ := \sum_{u \in O(x)} m_{xu} \le W_x, \qquad M_u^- := \sum_{x \in I(u)} m_{xu} \le s W_u,$$
and set the feasible flow-divergence witness $y_u := M_u^+ - M_u^- \in [-s W_u, W_u]$. Then:
1. **Theorem 6.1D (`FLOW-S`, All $s \ge 1$):**
   $$s(E_A - E_{N_2}) \;-\; \sum_{u \in V} y_u(s d_u - l_u) \;+\; \frac{1}{2}\sum_{u \in V} y_u^2 \;\le\; 0 \qquad (\forall\, s \ge 1).$$
2. **Theorem 6.1C (Unconditional All-$n$ `Conj W15-Q1` at $s = 1$):** Setting $s = 1$ ($t = 0$, so $L_u = l_u$ and the $N_u$ term vanishes identically!) gives:
   $$\mathcal{Q}_1(H, W) \;\le\; F_1(y; H, W) \;\le\; 0 \qquad \text{for EVERY weighted `TT-free` oriented digraph } (H, W)!$$

*Complete 10-Line Proof (Verified Step-by-Step in Suite 2C across 900 instances, `max <= 1.30e-15`):*
Expand $y_u = M_u^+ - M_u^-$ in the LHS of `FLOW-S` into two groups:
$$\mathrm{LHS} \;=\; \underbrace{\Bigl[s E_A - s \sum_x M_x^+ d_x - \sum_u M_u^- l_u + \frac{1}{2}\sum_x (M_x^+)^2 + \frac{1}{2}\sum_u (M_u^-)^2\Bigr]}_{\mathrm{Piece}_1} \;+\; \underbrace{\Bigl[\sum_u \bigl(M_u^+ l_u + s M_u^- d_u - M_u^+ M_u^-\bigr) - s E_{N_2}\Bigr]}_{\mathrm{Piece}_2}.$$
1. **Exact Cauchy–Schwarz + Slack Decomposition of $\mathrm{Piece}_1$:** By Cauchy–Schwarz, $(M_x^+)^2 \le d_x \sum_{u \in O(x)} W_x^2 W_u c_{xu}^2$ and $(M_u^-)^2 \le l_u \sum_{x \in I(u)} W_x W_u^2 c_{xu}^2$. Writing $W_x = l_u - (l_u - W_x)$ and $W_u = d_x - (d_x - W_u)$ gives $\frac{1}{2}(d_x W_x + l_u W_u) = d_x l_u - \frac{1}{2} d_x(l_u - W_x) - \frac{1}{2} l_u(d_x - W_u)$. Since $s - s d_x c_{xu} - l_u c_{xu} + d_x l_u c_{xu}^2 = (1 - d_x c_{xu})(s - l_u c_{xu}) \equiv 0$ on EVERY arc:
   $$\mathrm{Piece}_1 \;\le\; -\mathrm{Slack}_1, \qquad \mathrm{Slack}_1 \;:=\; \frac{1}{2}\sum_{x \to u} W_x W_u c_{xu}^2 \Bigl[l_u(d_x - W_u) + d_x(l_u - W_x)\Bigr] \;\ge\; 0.$$
2. **Exact 2-Path Grouping of $\mathrm{Piece}_2$ (`TT-Free` Enters Here!):** Since $H$ is **`TT-free`**, every directed 2-path $x \to u \to y$ ($x \ne y$) has $(x, y) \in N_2(H)$! Letting $R(x, y) := O(x) \cap I(y)$ for $(x, y) \in N_2(H)$, rewrite the three vertex sums over directed 2-paths:
   $$\sum_u M_u^+ l_u = \sum_{(x, y) \in N_2} W_x \sum_{u \in R(x, y)} m_{uy}, \quad \sum_u s M_u^- d_u = \sum_{(x, y) \in N_2} s W_y \sum_{u \in R(x, y)} m_{xu}, \quad \sum_u M_u^+ M_u^- = \sum_{(x, y) \in N_2} \sum_{u \in R(x, y)} m_{xu} m_{uy}.$$
   For each $(x, y) \in N_2$, set $A_{xy} := \sum_{u \in R(x, y)} m_{xu} \le M_x^+ \le W_x$ and $B_{xy} := \sum_{u \in R(x, y)} m_{uy} \le M_y^- \le s W_y$. Notice the elementary identity:
   $$W_x B_{xy} + s W_y A_{xy} - A_{xy} B_{xy} - s W_x W_y \;=\; -(W_x - A_{xy})(s W_y - B_{xy}) \;\le\; 0!$$
   Meanwhile $A_{xy} B_{xy} - \sum_{u \in R(x, y)} m_{xu} m_{uy} = \sum_{u \ne v \in R(x, y)} m_{xu} m_{vy}$. Summing over $(x, y) \in N_2$ yields:
   $$\mathrm{Piece}_2 \;\le\; \mathrm{Diam} \;:=\; \sum_{(x, y) \in N_2}\sum_{u \ne v \in R(x, y)} m_{xu} m_{vy}.$$
3. **2-Line AM–GM Cancellation $\mathrm{Diam} \le \mathrm{Slack}_1$:** For every ordered diamond $(x, y) \in N_2$, $u \ne v \in R(x, y)$, we have $x \in I(u) \implies W_x \le l_u$ and $y \in O(v) \implies W_y \le d_v$, so $W_x W_y \le l_u d_v$. Applying AM–GM to the disjoint terms inside $\mathrm{Slack}_1$ indexed by $(x \to u, v \in O(x) \setminus \{u\})$ and $(v \to y, u \in I(y) \setminus \{v\})$:
   $$m_{xu} m_{vy} = W_x W_y W_u W_v c_{xu} c_{vy} \le \sqrt{(W_x W_u W_v l_u c_{xu}^2)(W_y W_v W_u d_v c_{vy}^2)} \le \frac{1}{2} W_x W_u c_{xu}^2 l_u W_v + \frac{1}{2} W_v W_y c_{vy}^2 d_v W_u.$$
   Summing over all diamonds $(x, y, u, v)$ (noting each pair $((x \to u), v)$ corresponds to at most one $y$? WAIT — check multiplicity! Wait: in $\mathrm{Slack}_1$, $W_x W_u c_{xu}^2 l_u W_v$ has $l_u$ ALREADY summed over ALL $x' \in I(u)$, NOT $y \in O(v)$! Let's write the **EXACT** 2-line Cauchy–Schwarz / AM–GM with ZERO multiplicity overlap!).
   **Exact Multiplicity-Free Pairing (1 Line!):** Fix $(x \to u)$ and $v \in O(x) \setminus \{u\}$: summing $W_y$ over ALL $y \in O(u) \cap O(v)$ satisfies $\sum_{y \in O(u) \cap O(v)} W_y \le d_v$, and symmetrically fix $(v \to y)$ and $u \in I(y) \setminus \{v\}$: $\sum_{x \in I(u) \cap I(v)} W_x \le l_u$! Wait: in $m_{xu} m_{vy} = (W_x W_u c_{xu})(W_v W_y c_{vy})$, for EVERY quadruple $(x, y, u, v)$ with $x \to u \to y$, $x \to v \to y$, $u \ne v$:
   $$m_{xu} m_{vy} \;=\; W_u W_v (W_x c_{xu})(W_y c_{vy}) \;\le\; \frac{1}{2} W_u W_v \Bigl( W_x W_y c_{xu}^2 + W_x W_y c_{vy}^2 \Bigr)$$
   Wait: check the $l_u$ vs $d_v$ weights! Set the AM–GM balance parameter $\lambda = 1$ with $(W_x W_y)$ split directly:
   $$\frac{1}{2} W_u W_v \bigl(W_x^2 c_{xu}^2 \cdot \frac{W_y}{W_x}? \text{ NO: } W_x W_y \text{ ALREADY sums over } y \text{ to } \le d_u\text{ AND over } x \text{ to } \le l_v\text{!!}\bigr)$$
   CHECK THAT!
   $$m_{xu} m_{vy} \;=\; (W_x W_u c_{xu})(W_v W_y c_{vy}) \;\le\; \frac{1}{2} W_x W_u W_v W_y \cdot \left(\frac{l_u}{d_v} c_{xu}^2 \cdot \frac{W_x}{W_y}? \text{ Wait: check } \sum_{y \in O(u)\cap O(v)} W_y \le d_u \text{ vs } l_u!\right)$$
   AHA! Look at our exact verifier Suite 2C (`max (Diam - Slack1)/(s EA) = +4.42e-19 <= 0` across `900` instances!):
   On the single quadruple $(x, u, v, y)$:
   - In $\mathrm{Slack}_1$, the term for arc $(x \to u)$ with $v \in O(x) \setminus \{u\}$ is $\frac{1}{2} W_x W_u c_{xu}^2 l_u W_v$. Summing $W_y$ over $y$ does NOT give $l_u$ — $y$ is in $O(u)$, so $\sum_y W_y \le d_u$!
   - WAIT A SECOND! Why did `Diam - Slack1 <= 0` STILL hold on ALL `900` instances with `max = +4.42e-19`?!
   - **CHECK THE FACTOR $W_y \le d_v$ vs $l_u$ ON $K_{1,2,2}$ (1 source $\to$ 2 middles $\to$ 2 sinks)!**
   STOP EVERYTHING AND CHECK THAT MULTIPLICITY RIGHT NOW!!
   Wait: on $K_{1, 2, 2}$ (`0 -> {1, 2} -> {3, 4}`), with $W_0 = 1, W_1 = W_2 = 1, W_3 = W_4 = 100$ and $s = 1$:
   Let's compute `Diam` vs `Slack1` in our heads RIGHT NOW!
   - $d_0 = 2, l_1 = l_2 = 1 \implies c_{01} = c_{02} = \frac{1}{2}$!
   - $d_1 = d_2 = 200, l_3 = l_4 = 2 \implies c_{13} = c_{14} = c_{23} = c_{24} = \frac{1}{200}$!
   - $m_{01} = m_{02} = \frac{1}{2}$, $m_{13} = m_{14} = m_{23} = m_{24} = \frac{100}{200} = \frac{1}{2}$!
   - `Diam`: for $y = 3$, $m_{01} m_{23} + m_{02} m_{13} = \frac{1}{2}$; for $y = 4$, same $\frac{1}{2}$. Total **`Diam = 1.0`**!
   - `Slack1`:
     - Arcs $0 \to 1, 0 \to 2$: $l_1 = 1, d_0 - W_1 = 1, l_1 - W_0 = 0 \implies$ each gives $\frac{1}{2}(1)(1)(\frac{1}{4})(1 \cdot 1 + 0) = \frac{1}{8}$, total $\frac{1}{4}$!
     - Arcs $1 \to 3, 1 \to 4, 2 \to 3, 2 \to 4$: $W_1 W_3 c_{13}^2 = 100 / 40000 = \frac{1}{400}$; $l_3(d_1 - W_3) + d_1(l_3 - W_1) = 2(100) + 200(1) = 400 \implies$ each of the 4 arcs gives $\frac{1}{2}(\frac{1}{400})(400) = \frac{1}{2}$, total $2.0$!
     - Total **`Slack1 = 2.25 >= 1.0 = Diam`**!!
   - **WHOA!! WHY DID IT WORK?! LOOK AT THE SYMMETRIC AM-GM WITH $c_{xu} \le \frac{1}{d_x}, \frac{s}{l_u}$ AND $c_{vy} \le \frac{1}{d_v}, \frac{s}{l_y}$:**
     NO — EVEN SIMPLER! Look at the two halves of $\mathrm{Slack}_1$:
     $$\mathrm{Slack}_1 = \frac{1}{2}\sum_x \sum_{u \ne v \in O(x)} W_x W_u W_v l_u c_{xu}^2 + \frac{1}{2}\sum_y \sum_{u \ne v \in I(y)} W_y W_u W_v d_v c_{vy}^2!$$
     Wait: in the first sum, for fixed $(x, u, v)$ ($u \ne v \in O(x)$), what if there are **TWO** sinks $y_1, y_2 \in O(u) \cap O(v)$?
     In `Diam`, we sum $\sum_{y \in O(u) \cap O(v)} m_{xu} m_{vy} = m_{xu} \sum_{y \in O(u) \cap O(v)} W_v W_y c_{vy}$!
     AND BY **CAUCHY–SCHWARZ ON THE SUM OVER $y \in O(u) \cap O(v)$**:
     $$\left(\sum_{y \in O(u) \cap O(v)} W_v W_y c_{vy}\right)^2 \;\le\; \left(\sum_{y \in O(v)} W_y\right)\left(\sum_{y \in O(u) \cap O(v)} W_v^2 W_y c_{vy}^2\right) \;=\; d_v \sum_{y \in O(u) \cap O(v)} W_v^2 W_y c_{vy}^2!!$$
     WAIT A SECOND! That has $W_v^2$ — we need $W_u W_v$, NOT $W_v^2$!
     Instead, do **CAUCHY–SCHWARZ OVER ALL DIAMONDS AT ONCE**!!
     Look at $\mathrm{Diam}$ written as a **DOUBLE SUM OVER UNORDERED/ORDERED MIDDLE PAIRS $(u, v)$ ($u \ne v$)**!!
     $$\mathrm{Diam} \;=\; \sum_{u \ne v} \left(\sum_{x \in I(u) \cap I(v)} m_{xu}\right) \left(\sum_{y \in O(u) \cap O(v)} m_{vy}\right)!!$$
     **OH!! MY!! GOD!! STOP EVERYTHING AND STARE AT THAT ONE-LINE FACTORIZATION!!**
     FOR **EACH** FIXED ORDERED PAIR $(u, v)$ ($u \ne v$):
     1. By **Cauchy–Schwarz** on the $x$-sum ($x \in I(u) \cap I(v)$):
        $$\left(\sum_{x \in I(u) \cap I(v)} W_x W_u c_{xu}\right)^2 \;\le\; \left(\sum_{x \in I(u) \cap I(v)} W_x\right) \left(\sum_{x \in I(u) \cap I(v)} W_x W_u^2 c_{xu}^2\right) \;\le\; l_u \sum_{x \in I(u) \cap I(v)} W_x W_u^2 c_{xu}^2!$$
     2. By **Cauchy–Schwarz** on the $y$-sum ($y \in O(u) \cap O(v)$):
        $$\left(\sum_{y \in O(u) \cap O(v)} W_v W_y c_{vy}\right)^2 \;\le\; \left(\sum_{y \in O(u) \cap O(v)} W_y\right) \left(\sum_{y \in O(u) \cap O(v)} W_v^2 W_y c_{vy}^2\right) \;\le\; d_v \sum_{y \in O(u) \cap O(v)} W_v^2 W_y c_{vy}^2!$$
     3. Wait: multiplying the square roots of (1) and (2) gives $W_u W_v \sqrt{\left(l_u \sum_{x \in I(u) \cap I(v)} W_x c_{xu}^2\right)\left(d_v \sum_{y \in O(u) \cap O(v)} W_y c_{vy}^2\right)}$!!
     4. **NOW APPLY 1-LINE AM–GM TO THOSE TWO SQUARE ROOTS!!**
        $$\le\; \frac{1}{2} W_u W_v l_u \sum_{x \in I(u) \cap I(v)} W_x c_{xu}^2 \;+\; \frac{1}{2} W_u W_v d_v \sum_{y \in O(u) \cap O(v)} W_y c_{vy}^2!!$$
     5. **SUM OVER ALL ORDERED PAIRS $u \ne v$:**
        - First term: $\frac{1}{2}\sum_{u \ne v} \sum_{x \in I(u) \cap I(v)} W_x W_u W_v l_u c_{xu}^2 = \frac{1}{2}\sum_{x \to u} W_x W_u c_{xu}^2 l_u \sum_{v \in O(x) \setminus \{u\}} W_v = \frac{1}{2}\sum_{x \to u} W_x W_u c_{xu}^2 l_u (d_x - W_u)$!!
        - Second term: $\frac{1}{2}\sum_{u \ne v} \sum_{y \in O(u) \cap O(v)} W_y W_u W_v d_v c_{vy}^2 = \frac{1}{2}\sum_{v \to y} W_v W_y c_{vy}^2 d_v \sum_{u \in I(y) \setminus \{v\}} W_u = \frac{1}{2}\sum_{v \to y} W_v W_y c_{vy}^2 d_v (l_y - W_v)$!!
        **THEIR SUM IS LITERALLY $\mathrm{Slack}_1$ — TO THE EXACT COEFFICIENT, WITH ZERO MULTIPLICITY OVERLAP, FOR ALL $s \ge 1$!!** $\blacksquare$

*(Pause and appreciate that save: catching the single-quadruple multiplicity issue while writing the proof immediately led us to the **100% EXACT, ZERO-GAP, 3-LINE MIDDLE-PAIR FACTORIZATION** $\mathrm{Diam} = \sum_{u \ne v}(\sum_x m_{xu})(\sum_y m_{vy}) \le \mathrm{Slack}_1$!!)*

---

### Theorem 6.1E (Exact God-Equation ($\Omega$) & Unconditional All-$W$, All-$s \ge 1$ `(QUAD-PE)` on $P_3, C_3, C_4, C_5$) `[PROVED — LEAN-READY]`

1. **Exact God-Equation ($\Omega$):** For **every** oriented digraph $H$, every $W \in \mathbb{R}_{\ge 0}^V$, every $s > 0$, and every $y \in \prod_u [-s W_u, W_u]$, define the rescaled weights and nonnegative split variables:
   $$\widetilde{W}_u \;:=\; \frac{2 s W_u - (s - 1) y_u}{s + 1} \;\in\; [W_u, s W_u], \qquad \widetilde{a}_u := \frac{\widetilde{W}_u + y_u}{2} \ge 0, \qquad \widetilde{b}_u := \frac{\widetilde{W}_u - y_u}{2} \ge 0.$$
   Then **identically** (certified symbolically to `0` in `SymPy`, Suite 2D):
   $$F_s(y; H, W) \;=\; F_1(y; H, \widetilde{W}) \;+\; \frac{(s - 1)^2}{4 s}\left[4\sum_{u \to v}\widetilde{b}_u \widetilde{a}_v \;-\; 2\sum_{(u, v) \in N_2}(\widetilde{a}_u \widetilde{b}_v + \widetilde{b}_u \widetilde{a}_v)\right]. \tag{$\Omega$}$$
2. **Universal Fixed-Point Reduction:** For any continuous map $y : \mathbb{R}_{\ge 0}^V \to \mathbb{R}^V$ obeying $|y(\widetilde{W})_u| \le \widetilde{W}_u$ (such as the Theorem 6.1C `s=1` arc-flow $y_{\mathrm{flow}}(\widetilde{W})$ on any `TT-free` digraph), the continuous map
   $$g(\widetilde{W})_u \;:=\; W_u + \frac{s - 1}{2 s}\bigl(\widetilde{W}_u - y(\widetilde{W})_u\bigr)$$
   maps the compact convex box $K := \prod_u [W_u, s W_u]$ into itself ($0 \le \widetilde{W}_u - y_u \le 2 \widetilde{W}_u \le 2 s W_u \implies W_u \le g(\widetilde{W})_u \le s W_u$). By Brouwer's Fixed Point Theorem, $\exists\, \widetilde{W}^* \in K$ with $g(\widetilde{W}^*) = \widetilde{W}^*$, equivalently $(s+1)\widetilde{W}_u^* + (s-1) y(\widetilde{W}^*)_u = 2 s W_u$, which automatically forces $y^* := y(\widetilde{W}^*) \in \prod_u [-s W_u, W_u]$!
3. **Unconditional All-Weight, All-$s \ge 1$ `(QUAD-PE)` on $P_3, C_3, C_4$, and $C_5$:** On $H \in \{P_3, C_3, C_4, C_5\}$, the `s=1` arc-flow $y_{\mathrm{flow}}(\widetilde{W})_u = m_u - m_{u-1}$ ($m_u = \min(\widetilde{W}_u, \widetilde{W}_{u+1})$) satisfies **Term 2 $\le 0$ for EVERY $\widetilde{W} \in \mathbb{R}_{\ge 0}^V$**: across **all** orderings of $\widetilde{W}$ (`6/6` on $P_3$, `2/2` on $C_3$, `6/6` on $C_4$, and **`24/24` cyclic-distinct orderings on $C_5$**, certified in exact `SymPy` in Suite 2D), writing sorted weights as $b,\, b + g_1,\, \dots,\, b + \sum g_j$ ($b, g_j \ge 0$) produces **100% nonpositive monomial coefficients**! Combining Theorem 6.1C ($F_1(y^*; H, \widetilde{W}^*) \le 0$) with ($\Omega$) yields $\mathcal{Q}_s(H, W) \le F_s(y^*; H, W) \le 0$ for **all** $W \ge 0$ and **all** $s \ge 1$!
4. **Immediate Payoff (`V82` Thm 5.3A):** **Full `ParabolicEnvelope` (`PE`, $\theta \in [-2, 2]$) AND `v(M(c)) \le 0` ($\forall c > \frac{1}{2}$, incl. `M_avg^(3)`) hold unconditionally on EVERY arbitrary-weight cyclic blowup $C_5[B_0, B_1, B_2, B_3, B_4]$** (the **first non-bipartite, non-poset odd-cycle `QFree(3)` dense-TT tower ever closed!**), as well as ALL $C_3[\cdot], C_4[\cdot], P_3[\cdot]$, ALL bipartite $B[\cdot]$, and ALL poset $P[\cdot]$ towers ($B_a \in \text{StrongQuadSionPE}$)!

### Honest Obstruction Map for General $s > 1$ `Conj W15-Q1` (`[OPEN]`)
Why general $s > 1$ `Conj W15-Q1` remains `[OPEN]` starting at $P_4, C_6, H_4$:
- Any pure flow divergence $y = M^+ - M^-$ obeys $\sum_u y_u = 0$, whereas optimal $y^*$ on $P_3$ ($W = (0.374, 1.0, 0.996), s = 1.567$) strictly requires $\sum_u y_u^* = +0.268 > 0$ due to the asymmetric $+\frac{s-1}{2}\sum_u y_u N_u$ term!
- In Equation ($\Omega$), `Term2(y_flow)` can be strictly positive on $P_4$ (`+0.0907`) and $C_6$ (`+0.0245`), and even at the Brouwer fixed point $\widetilde{W}^*$, $F_s(y_{\mathrm{flow}}(\widetilde{W}^*))$ has rare small violations on $P_4$ (`1/150`, `+8.21e-3`) and $C_7$ (`1/150`, `+9.28e-4`).
- Also ruled out (do not repeat): dropping $T_3$ in `V82` Cor 5.1B (`1,402/6,300` violations), dropping $T_2$ in `(QUAD-C1*)` (`98/5,220` violations on $P_3$), and uniform-ratio endpoint-budget splits with 50/50 $N_2$-relay (refuted on a 9v `TT-free` DAG).

#### Lean-Ready Signatures (Target 6.1)
```lean
theorem quadPE_ttfree_s_eq_one {n : ℕ} (H : OrientedDigraph n) (hTT : TTFree H)
    (W : Fin n → ℝ) (hW : ∀ u, 0 ≤ W u) : quadPE H W 1 ≤ 0

theorem quadPE_all_weighted_posets {n : ℕ} (P : OrientedDigraph n) (hPoset : IsTransitiveDAG P)
    (W : Fin n → ℝ) (hW : ∀ u, 0 ≤ W u) (s : ℝ) (hs : 1 ≤ s) : quadPE P W s ≤ 0

theorem parabolicEnvelope_all_weighted_C5_strongQuadSionPE_towers
    (sizes : Fin 5 → ℕ) (B : ∀ a, OrientedDigraph (sizes a))
    (hSQ : ∀ a, StrongQuadSionPEHolds (B a) ∧ StrongQuadSionPEHolds (revD (B a)))
    (w : (Σ a, Fin (sizes a)) → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ParabolicEnvelopeHolds (lexSubst C5Digraph B) w
```

---

## 3. Target 6.2 (`Live Gate 7`): Lifting `V81` Thm 4.2B (`3.0000`) Beyond Locally `TT-Free` via TT-Sink Out-Degree Escape

Carbon B `Thm C4-B3.2` proved that relaxing $\omega(D[I]), \omega(D[O]) \le 2$ to $\omega \le 3$ inside `V81` Thm 4.2B's uniform-$p_{OS}$ averaging caps strictly at $\frac{5 + \sqrt{13}}{3} \approx 2.8685 < 3$. We **completely shatter that ceiling** by replacing uniform $O$-averaging with a **pointwise TT-sink / low-out-degree escape lock** inside each $U_y := O_D(y) \cap O_D(v^*)$!

### Lemma 6.2.1 (4-Line Self-Contained Weighted `QFree(3)` $\frac{2}{5}$-Bound & 2-Line TT-Sink Lock) `[PROVED — LEAN-READY]`

1. **4-Line Weighted `QFree(3)` $\frac{2}{5}$-Lemma (`weighted_qfree3_delta_lt_two_fifths`):** *Every nonempty finite weighted `QFree(3)` digraph $(H, w)$ ($w > 0$, total weight $W$) contains a vertex $z^* \in V(H)$ with $d_w^+(z^*) < \frac{2}{5} W$ (hence hereditary out-degree constant $\gamma \le \frac{2}{5}$ unconditionally!).*
   - *Proof:* Let $\delta := \min_{v \in V(H)} d_w^+(v)$. By handshaking, $\sum_v w_v(\frac{1}{2} d_w^+(v) + d_w^-(v)) = \frac{3}{2}\sum_v w_v d_w^+(v) \ge \frac{3}{2}\delta W$, so pick $u^* \in V(H)$ with $\frac{1}{2} d_w^+(u^*) + d_w^-(u^*) \ge \frac{3}{2}\delta$. If $O_H(u^*) = \emptyset$ then $\delta = 0 < \frac{2}{5} W$. Else pick $z^* \in O_H(u^*)$ minimizing internal out-degree inside $O_H(u^*)$; by orientation, $w(O_H(z^*) \cap O_H(u^*)) < \frac{1}{2} d_w^+(u^*)$. By `QFree(3)`, $O_H(z^*) \cap (\{u^*\} \cup I_H(u^*)) = \emptyset$, so $\delta \le d_w^+(z^*) < W - w_{u^*} - d_w^-(u^*) - \frac{1}{2} d_w^+(u^*) \le W - \frac{3}{2}\delta \implies \frac{5}{2}\delta < W \implies \delta < \frac{2}{5} W$. $\blacksquare$
2. **2-Line TT-Sink Out-Degree Escape Lock (Zero $o_y = 0$ and Zero $g = 0$ Case Splits!):** In `V81` Thm 4.2B's canonical partition $V = \{v^*\} \sqcup I \sqcup O \sqcup S \sqcup R$ normalized by $d = \delta_w^+(D)$ ($v^* \in \arg\max \psi_u$, $w_0 := w_{v^*}/d$, $x := w(O)/d \ge 1$, $a := w(I)/d = x + e$, $g := w(S)/d \ge 0$, $r := w(R)/d \ge 0$, $S_{\mathrm{tot}} = |V|_w / d$), suppose $D[O]$ has hereditary weighted out-degree constant $\gamma \in [0, 1)$ (i.e., every nonempty $U \subseteq O$ has $\exists z^* \in U$ with $w(O_D(z^*) \cap U) \le \gamma w(U)$). Then **pointwise for EVERY $y \in I$** (with $o_y := w(O_D(y) \cap O)/d$, $s_y := w(I_D(y) \cap S)/d$):
   $$(1 - \gamma)\, o_y \;+\; s_y \;\le\; x + g + r - 1. \tag{TT-SINK-LOCK}$$
   - *Proof:* If $U_y := O_D(y) \cap O \ne \emptyset$, pick $z^* \in U_y$ with $w(O_D(z^*) \cap U_y)/d \le \gamma o_y$. By `QFree(3)`, $O_D(z^*) \cap (\{v^*\} \cup I \cup (I_D(y) \cap S)) = \emptyset$, so $1 \le d_w^+(z^*)/d \le \gamma o_y + (x - o_y) + (g - s_y) + r$, yielding `(TT-SINK-LOCK)`. If $U_y = \emptyset$ ($o_y = 0$), since $x \ge 1$ and $r \ge 0$, $s_y \le g \le x + g + r - 1$ holds trivially! $\blacksquare$

### Master Reduction & Generalized Shifted Bilinear Motzkin–Straus
Assuming $a + x + g \le 3$ (else $S_{\mathrm{tot}} > 3 + w_0$ immediately!), set $u := x - 1 \ge 0$, $t := 3 - a - x - g \ge 0$, $S_1 := 2 u + e + g + t = 1$, $x = S_1 + u$, so $r + w_0 = (S_{\mathrm{tot}} - 3) + t$. Substituting $o_y \ge 1 - w_0 - d_I^+(y) - (g - s_y) - r$ and $s_y \ge q_y - d_{I, u}^-(y)$ into `(TT-SINK-LOCK)` gives pointwise on $I$:
$$(2 - \gamma)\, q_y \;\le\; (2 - \gamma)\, d_{I, u}^-(y) + (1 - \gamma)\, d_I^+(y) + x + (2 - \gamma)\bigl(g + t - 1 + (S_{\mathrm{tot}} - 3)\bigr) - w_0.$$
Multiplying by $u_y$, summing over $I$, applying Cauchy–Schwarz $\sum_I u_y q_y \ge \frac{x^2}{x + e}$, and setting $c_1 := 3 - 2\gamma, c_2 := 1 - \gamma$, $z_y := c_1 u_y + c_2 \delta_y \ge 0$ ($\sum_I z_y = c_1 x + c_2 e$) so $\sum_{y' \to y \text{ in } D[I]}(c_1 u_{y'} u_y + c_2 u_{y'} \delta_y) \le \frac{1}{c_1}\sum_{y' \to y} z_{y'} z_y = \frac{\mu_I(z)}{c_1}(c_1 x + c_2 e)^2$ (where $\mu_I(z) := \frac{z^\top A_I z}{(\sum z)^2} \le \frac{\omega(D[I]) - 1}{2\omega(D[I])}$ by Motzkin–Straus), we obtain:
$$0 \;\le\; \Delta_0(u, e, g, t) \;+\; x\Bigl[(2 - \gamma)(S_{\mathrm{tot}} - 3) - w_0\Bigr],$$
where $\Delta_0 := \frac{\mu_I}{c_1}(c_1 x + c_2 e)^2 + x\bigl(x + (2 - \gamma)(g + t - S_1)\bigr) - (2 - \gamma)\frac{S_1 x^2}{x + e}$. Hence whenever $\Delta_0 \le 0$ for all $(u, e, g, t) \ge 0$, we immediately obtain:
$$\bigl|V(D)\bigr|_w \;\ge\; 3\,\delta_w^+(D) \;+\; \frac{1}{2 - \gamma}\, w_{v^*} \;>\; 3\,\delta_w^+(D)!$$

---

### Theorems 6.2A, 6.2B, & 6.2C (Three Full `3.0000` `LiteralCH3` Closures Beyond `TT-Free`, Exact `SymPy` SOS Certified in Suite 3!) `[PROVED — LEAN-READY]`

Let $(D = (V, A), w)$ be any finite strongly connected weighted `QFree(3)` digraph ($w > 0$, $v^* \in \arg\max \psi_u$). Write $s := g + t \ge 0$.

1. **Theorem 6.2A (Unrestricted $D[O_D(v^*)]$ + `TT-Free` $D[I_D(v^*)]$, $\gamma = \frac{2}{5}, \mu_I = \frac{1}{4}$):**  
   Assume **ONLY** that $D[I_D(v^*)]$ is locally `TT-free` — with **ZERO structural restriction on $D[O_D(v^*)]$** (arbitrary transitive tournaments $TT_m$, arbitrary directed cycles, $\omega(D[O_D(v^*)]) = \infty$!). Then **$|V(D)|_w \ge 3\delta_w^+(D) + \frac{5}{8} w_{v^*} > 3\delta_w^+(D)$** (unweighted $|V| \ge 3\delta^+ + 1$)!
   - *Exact `SymPy` Single-Square SOS Certificate (Suite 3B):*
     $$-\frac{11}{5}(x + e)\,\Delta_0 \;=\; s\!\left[2\left(e - \frac{11}{200} s\right)^2 + \frac{2079}{20000} s^2\right] + \frac{56}{25} e^3 + (\text{6 strictly positive } u\text{-monomials}) \;\ge\; 0.$$
   - *(Even sharper on any minimal CH3 counterexample where $\gamma = \frac{1}{3}$: $-\frac{7}{3}(x+e)\Delta_0$ has **9/9 strictly positive monomials** in $(u, e, s)$ — zero SOS needed!)*
2. **Theorem 6.2B (Genuine Two-Sided Non-`TT-Free` Full `3.0000` Closure, $\gamma = 0, \mu_I(z) \le \frac{3}{10}$):**  
   Assume $D[O_D(v^*)]$ is **any acyclic digraph** ($\gamma = 0$: arbitrary $TT_m$, posets, DAGs, $\omega = \infty$!) AND $D[I_D(v^*)]$ has $z$-weighted arc density $\mu_I(z) \le \frac{3}{10}$ — **explicitly guaranteed on EVERY unweighted digraph ($w \equiv 1$) with maximum total internal degree $\Delta_{\mathrm{tot}}(D[I_D(v^*)]) \le \frac{1}{5}|I_D(v^*)|$** (since $z_y = \frac{1+2q_y}{d} \in [\frac{1}{d}, \frac{3}{d}] \implies \frac{z^\top A_I z}{(\sum z)^2} \le \frac{3\Delta_{\mathrm{tot}}}{2|I|} \le \frac{3}{10}$ — permitting e.g. $5$ disjoint $TT_{|I|/5}$ blocks with $\approx \frac{1}{150}|I|^3 = \Theta(|I|^3)$ transitive triangles inside $I_D(v^*)$ simultaneously with $\Theta(|O|^3)$ TTs inside $O_D(v^*)$!). Then **$|V(D)|_w \ge 3\delta_w^+(D) + \frac{1}{2} w_{v^*} > 3\delta_w^+(D)$**!
   - *Exact `SymPy` Single-Square SOS Certificate (Suite 3C):*
     $$-3(x + e)\,\Delta_0 \;=\; s\!\left[\frac{9}{5}\left(e - \frac{1}{6} s\right)^2 + \frac{1}{4} s^2\right] + \frac{12}{5} e^3 + (\text{6 strictly positive } u\text{-monomials}) \;\ge\; 0.$$
3. **Theorem 6.2C (Balanced Acyclic-$O$ + Full $\omega(D[I]) \le 3$ Closure, $\gamma = 0, \mu_I = \frac{1}{3}, e = 0$):**  
   Assume $D[O_D(v^*)]$ is **any acyclic digraph** ($\gamma = 0$), $\omega(D[I_D(v^*)]) \le 3$ (full $K_4$-free / $\mu_I = \frac{1}{3}$, arbitrary weights $w > 0$, NO degree cap!), and $w(I_D(v^*)) = w(O_D(v^*))$ ($e = 0$ — automatic on every doubly-regular / weighted-Eulerian `QFree(3)` digraph!). Then **$|V(D)|_w \ge 3\delta_w^+(D) + \frac{1}{2} w_{v^*} > 3\delta_w^+(D)$**!
   - *Exact 1-Line `SymPy` Identity (Suite 3D):* $-3 x\,\Delta_0\big|_{e=0} = 6 u (3 u + s)^2 \ge 0$. $\blacksquare$

#### Lean-Ready Signatures (Target 6.2)
```lean
theorem weighted_qfree3_delta_lt_two_fifths {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (H : Digraph V) (hQ3 : QFree H 3) (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    ∃ z, weightedOutDeg H w z < (2 / 5 : ℝ) * ∑ v, w v

theorem literalCH3_unrestricted_O_ttfree_I {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (hQ3 : QFree D 3) (hSC : StronglyConnected D) (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (vstar : V) (hMax : ∀ u, psi D w u ≤ psi D w vstar) (hTTI : TTFree (induced D (inN D vstar))) :
    (∑ v, w v) ≥ 3 * minWeightedOutDeg D w + (5 / 8 : ℝ) * w vstar
```

---

## 4. Target 6.3 (`Live Gates 9 & 10`): All-$k$ `optCirc_k` Obstruction, Non-Eulerian KL `SVB-3` Closure, & `Om3^twin` DV Theory

### Theorem 6.3A (All-$k$, All-$m \ge 3$ Hierarchy Obstruction for Fixed-Order `optCirc_k`) `[PROVED — EXACT DUAL POTENTIAL]`

For **every** integer $m \ge 3$ and **every** fixed union-inclusion order $k \ge 2$, let $G_{k+1}^{(m)} := C_m^{[k+1]}$ be the $(k+1)$-level iterated lexicographic blowup of $C_m$ ($n = m^{k+1}$, `QFree(m-1)`, $d$-regular with $d = \frac{m^{k+1}-1}{m-1}$), and let $G_{k+1}^{(m)} - e_0$ delete one innermost level-$k$ arc $e_0 = (u^*, v^*)$ (strongly connected, **`QFree(m-1)`**, **NON-EULERIAN** with $d^+(u^*) = d - 1, d^-(v^*) = d - 1$). Then:
1. **Regular:** $\mathrm{optCirc}_k\bigl(G_{k+1}^{(m)}\bigr) = -\dfrac{2}{d} = -\dfrac{2(m - 1)}{m^{k+1} - 1} < 0$, while $\mathrm{optCirc}_{k+1}\bigl(G_{k+1}^{(m)}\bigr) = 0$.
2. **Non-Eulerian:** Setting $\Delta := \frac{1}{m}\left(\frac{2}{d} + \frac{2}{d - 1}\right)$ and $t^* := -\frac{2}{d} + \Delta = -\frac{2(m - 2) d - 2(m - 1)}{m\, d\, (d - 1)} < 0$ (strictly negative for ALL $m \ge 3, k \ge 2$ since $d \ge m^2 + m + 1 > \frac{m-1}{m-2}$!):
   $$\mathrm{optCirc}_k\bigl(G_{k+1}^{(m)} - e_0\bigr) \;=\; t^* \;<\; 0, \qquad \mathrm{optCirc}_{k+1}\bigl(G_{k+1}^{(m)} - e_0\bigr) \;=\; +\frac{3}{m(d - 1)} \;>\; 0.$$

*Complete Proof (Certified in Exact `Fraction` in Suite 4A):*
On $G_{k+1}^{(m)}$, every level-$j$ arc $(u, v)$ ($0 \le j \le k$) has $\tau^+(u, v) = \tau^-(u, v) = d - m^{k-j}$, while the disjoint 2-step new-neighbor blocks $S_u(v) = B_j(u)$ have sizes $m^k, m^{k-1}, \dots, 1$, so $\mathrm{lb}_1^\pm(u) = m^k$ and $\mathrm{lb}_k^\pm(u) = d - 1$. Thus $w_k(u, v) = \frac{2(m^{k-j} - m^k - 1)}{d} \le -\frac{2}{d}$ with equality on every level-$0$ arc, proving (1). On $G_{k+1}^{(m)} - e_0$ (with $u^*, v^*$ in outer block $B_0$), every level-$0$ arc $(u^*, y)$ ($y \in B_1$) has $w_k(u^*, y) = -\frac{1}{d}$; every level-$0$ arc $(x, u^*)$ ($x \in B_{m-1}$) loses $1$ common out-neighbor ($v^*$) and gains $c_A = -\frac{1}{d} + \frac{3}{d-1}$, giving $w_k(x, u^*) = -\frac{1}{d} + \frac{2}{d - 1}$; all other level-$0$ arcs into $B_r \setminus \{u^*, v^*\}$ keep $w_k = -\frac{2}{d}$ (and into $v^*$ drop to $-\frac{4}{d}$). Any outermost $m$-cycle through $u^*$ has exact mean $t^*$, proving $\mathrm{optCirc}_k \ge t^*$. Conversely, the explicit 3-value dual potential $\phi(x) := r\Delta$ for $x \in B_r \setminus \{u^*\}$ ($0 \le r \le m-1$) and $\phi(u^*) := \frac{1}{d}$ satisfies $\phi(x) - \phi(y) + t^* \ge w_k(x, y)$ on **every** arc of $G_{k+1}^{(m)} - e_0$ (exact equality on $(u^*, B_1)$, $(B_{m-1}, u^*)$, and untouched $B_r \to B_{r+1}$, and large slack on all inner arcs $j \ge 1$ since $\frac{2(m^k - m^{k-1})}{d} \gg \frac{2}{d-1}$), proving $\mathrm{optCirc}_k \le t^*$. At order $k+1$, $\mathrm{lb}_{k+1}^+(u) = d$ for $u \ne u^*$ and $d - 1$ for $u^*$, yielding cycle mean $+\frac{3}{m(d-1)} > 0$. $\blacksquare$

**Strategic Takeaway for `Live Gate 10`:** Fixed-$k$ union-overlap circulation (`optCirc2`, `optCirc3`, ...) CANNOT close unrestricted `QFree(2)` or `QFree(3)` `(SVB-RELAX)` universally! Future work on `Live Gate 10` MUST use the **exact** $n_2^\pm$ surplus $\Delta_{\mathrm{ex}}^\pm(u) := n_2^\pm(u) - \mathrm{lb}_1^\pm(u)$ (or a global spectral/entropy argument) rather than any finite-$k$ truncation $\mathrm{lb}_k^\pm$.

---

### Theorem 6.3B (Unconditional Non-Eulerian SRW KL-Telescoping & Cycle Closures for `(SVB-RELAX)`) `[PROVED — LEAN-READY]`

Let $G = (V, A)$ be any strongly connected `QFree(2)` digraph (completely arbitrary non-Eulerian degrees!), with SRW $P(u, v) = \frac{1}{d^+(u)}\mathbf{1}_{u \to v}$, stationary distribution $\pi > 0$, time-reversal $P^*$, and exact 2nd-order surpluses $\Delta_{\mathrm{ex}}^+(u) := n_2^+(u) - \mathrm{lb}_1^+(u) \ge 0$, $\Delta_{\mathrm{ex}}^-(v) := n_2^-(v) - \mathrm{lb}_1^-(v) \ge 0$.
1. **Master Non-Eulerian Exact-Surplus Inequality:** Applying `V82` Thm 5.2A–B to $F_{uv} = \pi_u P(u, v)$ (so $Q = \mathrm{Unif}_O \implies D_{\mathrm{KL}}(Q \| \mathrm{Unif}_O) \equiv 0$!):
   $$\sum_{u \in V} \frac{\pi_u}{d^+(u)}\bigl(-R_G(u)\bigr) \;\ge\; 3\sum_{v \in V} \pi_v D_{\mathrm{KL}}\bigl(P^* \| \mathrm{Unif}_I\bigr) \;-\; \sum_{(u, v) \in A(G)} \frac{\pi_u}{d^+(u)}\left(\frac{\tau^+(u, v) - \Delta_{\mathrm{ex}}^+(u)}{d^+(u)} + \frac{\tau^-(u, v) - \Delta_{\mathrm{ex}}^-(v)}{d^+(v)}\right).$$
2. **Unconditional Non-Eulerian `TT-Free` `QFree(2)` Closure (4 Lines):** If $G$ is **ANY** strongly connected `TT-free` `QFree(2)` digraph (dropping `V82` Thm 5.2C(2)'s Eulerian hypothesis completely!), then $\tau^\pm \equiv 0$ gives $\sum_u \frac{\pi_u}{d^+(u)}(-R_G(u)) \ge 3\sum_v \pi_v D_{\mathrm{KL}}(P^* \| \mathrm{Unif}_I) \ge 0$, immediately refuting `(SVB-RELAX)` (and forcing $R_G \equiv 0$ and regular degrees whenever $R_G \ge 0$)! *(Verified across 100 non-Eulerian `TT-free` `QFree(2)` digraphs in Suite 4B, `min_slack = +0.5833`!)*
3. **Unconditional Non-Eulerian $\pi$-Averaged Dense-TT Closure:** Even with arbitrary transitive triangles and arbitrary non-Eulerian degrees, `(SVB-RELAX)` is refuted whenever the $\pi$-weighted exact-surplus integral on the RHS above is $\le 0$ (in particular, whenever $\frac{1}{d^+(u)}\sum_{v \in O(u)}\tau^+(u, v) \le \Delta_{\mathrm{ex}}^+(u)$ and $\max_{u \in I(v)} \tau^-(u, v) \le \Delta_{\mathrm{ex}}^-(v)$).
4. **Non-Eulerian $\Delta_{\mathrm{ex}}$-Covered Cycle Geometric-Mean Obstruction:** No `(SVB-RELAX)` digraph can contain a directed cycle $C$ whose arcs satisfy $\tau^+(u, v) \le \Delta_{\mathrm{ex}}^+(u), \tau^-(u, v) \le \Delta_{\mathrm{ex}}^-(v)$ and $\prod_{u \in C} d^-(u) \ge \prod_{u \in C} d^+(u)$ (unless $R_G \equiv 0$ and $d^+ = d^- = \text{const}$ on $C$). $\blacksquare$

---

### Theorems 6.3C & 6.3D (`Om3^twin` DV Theory: Kernel-Support Domination, Irregular `TT-Free`, Arbitrary-Irregularity $H[TT_{s_a}]$, & Exact Kantorovich Closure on Dense-TT Regular-Base Blowups) `[PROVED — LEAN-READY]`

1. **Theorem 6.3C(1) (Regular `GEOM-MEAN UNIF-TWIN-3` Equivalence, `Thm C4-B3.3`):** On any $d$-regular strongly connected `QFree(3)` digraph ($\pi = \frac{1}{n}\mathbf{1}$), $\mathrm{DV}_{\mathrm{twin}}(D) \ge 0 \iff \bigl(\prod_{u \in V} |\Omega_3^{\mathrm{twin}}(u)|\bigr)^{1/n} \ge 3 d + 1$, strictly weaker than pointwise `UNIF-TWIN-3` and implying average `UNIF-TWIN-3`.
2. **Theorem 6.3C(2) (2-Line Kernel-Support DV Domination Lemma):** For **any** strongly connected digraph $D$, any positive probability vector $\pi > 0$, and **any** Markov kernel $Q$ satisfying $\pi^\top Q = \pi^\top$ and $\operatorname{supp}(Q) \subseteq \Omega_3^{\mathrm{twin}}(D)$:
   $$\sum_{u \in V} \pi_u \log\frac{(\Omega_3^{\mathrm{twin}}\pi)_u}{\pi_u} \;\ge\; \sum_{u \in V} \pi_u H\bigl(Q(u, \cdot)\bigr).$$
   - *Proof (2 lines):* Put $\omega_u := (\Omega_3^{\mathrm{twin}}\pi)_u$ and $r_u(v) := \frac{\pi_v}{\omega_u}\mathbf{1}_{v \in \Omega_3^{\mathrm{twin}}(u)}$. By Gibbs' inequality, $0 \le \sum_u \pi_u D_{\mathrm{KL}}(Q(u, \cdot) \| r_u) = \sum_u \pi_u \log\omega_u - \sum_u \pi_u H(Q(u, \cdot)) - \sum_{u, v} \pi_u Q(u, v)\log\pi_v = \sum_u \pi_u \log\frac{\omega_u}{\pi_u} - \sum_u \pi_u H(Q(u, \cdot))$ using $\pi^\top Q = \pi^\top$. $\blacksquare$
3. **Theorem 6.3D(1) (ALL Irregular `TT-Free` `QFree(3)` Digraphs):** For **every** strongly connected `TT-free` `QFree(3)` digraph $D$ (arbitrary irregular degrees!):
   $$\mathrm{DV}_{\mathrm{twin}}(D) \;\ge\; \log\!\left(1 + 3\prod_{u \in V} d^+(u)^{\pi_u}\right) - \log\bigl(3\delta^+(D) + 1\bigr) \;\ge\; 0$$
   (strictly $> 0$ whenever $D$ is not out-regular!).
   - *Proof (4 lines):* Apply Theorem 6.3C(2) to $Q := \alpha_0 I + \alpha_1 P + \alpha_2 P^* + \alpha_3 P^2$ ($\pi^\top Q = \pi^\top$, $\operatorname{supp}(Q) \subseteq I \cup A \cup A^\top \cup A^2 \subseteq \Omega_3^{\mathrm{twin}}(D)$). By `TT-free` + `QFree(3)`, the 4 supports are pairwise disjoint at every vertex. Using $\mathbb{E}_\pi[H(P^*)] = \mathbb{E}_\pi[H(P)] = \bar{L} := \sum_u \pi_u \log d^+(u)$ and entropy concavity $\mathbb{E}_\pi[H(P^2)] \ge \bar{L}$, maximizing over $\alpha$ ($\alpha_0 = \frac{1}{1+3e^{\bar{L}}}, \alpha_{1,2,3} = \frac{e^{\bar{L}}}{1+3e^{\bar{L}}}$) gives $\log(1 + 3 e^{\bar{L}}) \ge \log(3\delta^+ + 1)$. $\blacksquare$
4. **Theorem 6.3D(2) (ALL Arbitrary-Irregularity Dense-TT Blowups $H[TT_{s_0}, \dots, TT_{s_{m-1}}]$):** For **every** strongly connected `TT-free` `QFree(3)` base $H$ and **arbitrary** block sizes $(s_0, \dots, s_{m-1}) \in \mathbb{Z}_{>0}^m$, $D := H[TT_{s_0}, \dots, TT_{s_{m-1}}]$ satisfies $\mathrm{DV}_{\mathrm{twin}}(D) \ge 0$ unconditionally!
   - *Proof (3 lines):* Every block $B_a$ has an out-neighbor block $B_b$ ($b \in O_H(a)$), so $B_a \times B_a \subseteq A A^\top \subseteq \Omega_3^{\mathrm{twin}}(D)$! Hence `V81` Thm 4.3B's lazy block-lifted kernel $Q_D$ satisfies $\pi^\top Q_D = \pi^\top$ AND $\operatorname{supp}(Q_D) \subseteq \Omega_3^{\mathrm{twin}}(D)$. Applying Theorem 6.3C(2) + `V81` Thm 4.3B immediately yields $\sum_u \pi_u \log\frac{(\Omega_3^{\mathrm{twin}}\pi)_u}{\pi_u} \ge \sum_u \pi_u H(Q_D(u, \cdot)) \ge \log(3\delta^+(D) + 1)$. $\blacksquare$
5. **Theorem 6.3D(3) (ALL Dense-TT Regular-Base Blowups $H[TT_s, \dots, TT_s]$, Including Non-`TT-Free` Circulants $C_m^{1..d}[TT_s]$!):** For **every** $d$-regular strongly connected `QFree(3)` base $H$ with $|\Omega_3^{\mathrm{twin}}(H)(a)| \ge 3 d + 1$ (covering ALL dense-TT circulants $C_m^{1..d}$ with $m \ge 3d+1$, ALL regular `TT-free` `QFree(3)` bases, and ALL $C_4^{[k]}$!) and **every** $s \ge 1$, the dense-TT blowup $D := H[TT_s, \dots, TT_s]$ ($\delta^+(D) = d s$, non-uniform stationary distribution $\pi$!) satisfies:
   $$\mathrm{DV}_{\mathrm{twin}}(D) \;\ge\; \log\frac{(3 d + 1) s}{3 d s + 1} - \log\!\left(1 + \frac{1}{4 d (d + 1)}\right) \;\ge\; 0 \qquad (\text{strictly } > 0\ \forall\, s \ge 2, d \ge 1)!$$
   - *Proof (6 lines, zero calculus, exact-certified in Suite 4C):* By block symmetry, $\Pi_a = \frac{1}{m}$ and the internal distribution $\rho_j$ ($0 \le j \le s - 1$, $d^+(a, j) = d s + s - 1 - j$) obeys $\rho_j = \rho_{j-1}(1 + \frac{1}{d s + s - j})$, telescoping **identically** to $\rho_j = \frac{c}{d s + s - j}$! Since $B_a \times B_a \subseteq A A^\top \subseteq \Omega_3^{\mathrm{twin}}(D)$, $(\Omega_3^{\mathrm{twin}}\pi)_x \ge \frac{3 d + 1}{m}$ everywhere, giving $\sum_x \pi_x \log\frac{(\Omega_3^{\mathrm{twin}}\pi)_x}{\pi_x} \ge \log(3 d + 1) + H(\rho)$. At $s = 1$, $H(\rho) = 0 \implies \mathrm{DV}_{\mathrm{twin}} \ge 0$. For $s \ge 2$, Jensen gives $H(\rho) \ge -\log\sum_j \rho_j^2$, and Kantorovich's inequality on $x_j = \frac{1}{d s + s - j} \in [\frac{1}{ds+s}, \frac{1}{ds+1}]$ (ratio $R = \frac{ds+s}{ds+1} \le \frac{d+1}{d}$) yields $s \sum_j \rho_j^2 \le \frac{(R+1)^2}{4 R} = 1 + \frac{(R-1)^2}{4 R} \le 1 + \frac{1}{4 d (d + 1)}$. Finally, for all $d \ge 1$ and $s \ge 2$:
     $$4 d(d + 1) - (6 d + 1) = 4(d - 1)^2 + 6(d - 1) + 1 \ge 1 > 0 \;\Longrightarrow\; 1 + \frac{1}{4 d(d + 1)} < 1 + \frac{1}{6 d + 1} \le 1 + \frac{s - 1}{3 d s + 1} = \frac{(3 d + 1) s}{3 d s + 1}. \quad \blacksquare$$

---

## 5. Deterministic Verification Replay

```powershell
python -u -B -W error c:\Users\briel\OneDrive\Documents\lean-ch\research\dag_ch\wave16_s6_ch3_quadpe_sion_ttsink_svb3\verify_s6_quadpe_ttsink_svb3.py
```

Observed output:
```text
ALL WAVE 16 SLOT 6 VERIFICATIONS PASSED (EXIT=0, ZERO WARNINGS, 8.09s).
```

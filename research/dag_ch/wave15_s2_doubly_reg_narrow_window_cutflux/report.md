# Wave 15 Slot 2 — Frontier I All-$d$, All-$q$ Doubly-Regular `CH(q)` (`§5.29` Live Gate 6): Unified Half-Girth (`UHG-q`) Strong/Weak Cut Jumps, Complete/Partial-Join Far-Set Menger Reduction & `T49_CutAtom` Barrier, and Cut-Localized Twin-Turán + $\ell_2$/RMS Upgrades

**Author / Role:** Wave 15 Slot 2 (`Gemini Neon (XHigh)`) — Frontier I All-$d$, All-$q$ Doubly-Regular `CH(q)`  
**Verification Script:** [verify_s2_doubly_reg_window.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s2_doubly_reg_narrow_window_cutflux/verify_s2_doubly_reg_window.py) (`python -u -B -W error`: **EXIT=0, 0 warnings, 23.13s**, all 5 suites passing)  
**Grounded Sources:** [cycle3_carbon_frontier3_regular_tower/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_frontier3_regular_tower/report.md) (`W15-A2`), [wave14_s2_doubly_reg_taustar_and_spectral/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/wave14_s2_doubly_reg_taustar_and_spectral/report.md) (`V73`, `W63`), [wave14_s4_bhg_twin_operator_allq/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/wave14_s4_bhg_twin_operator_allq/report.md) (`V75`, Thms 1 & 4), and Lean DATG anchors [GapComplex.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/GapComplex.lean) (`P15`, `P17`), [AllQTower.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQTower.lean) (`P21`), [CH4GapBound.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/CH4GapBound.lean) (`P64`), and [DoublyRegStripAndPairwiseC3.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean) (`P71`).

---

## Executive Scorecard & Brutally Honest Verdicts

| Task / Target | Status | Exact Quantitative Result (ALL $d \ge 1$) | Brutally Honest Caveat / Obstruction |
| :--- | :---: | :--- | :--- |
| **Day-1 Kill-Test 2A** (`Conj OutReg-Fwd-τ*` & integral $\nu$) | **SURVIVED (0 violations)** | **34/34** structured $d_0$-out-regular `QFree(2..8)` families hit exact $\max_v \tau^* = d_0$ (**25/25** certified integral $\max_v \nu = d_0$); exact CP-SAT `INFEASIBLE` at $(n=11, d_0=5, k=2)$; **154** accepted warm-SA moves + **14** irregular $\delta^+ \ge 3$ SA moves: **0 violations**. | Still an open conjecture for $d_0 \ge 5$ at $k = 2$ and $d_0 \ge 3$ at $k \ge 3$; CP-SAT timed out at $n \ge 12$. |
| **Day-1 Kill-Test 2B** (Multi-Cut / Nested Rings / Cut-Window Doubly-Regular) | **SURVIVED (0 violations)** | **15/15** adversarial doubly-regular digraphs (`Bypass-148`, `Nested Ring(G_54, G_78, G_138)` up to $780$v, `RingCut` $q=3,4,5$, `PartCut` $q=3$ at $s/d \in [0.625, 0.875]$) pass `max τ* = d`, `UNIF-TWIN-q` ($\ge 1.1288\times$), and `Unif-Sinkhorn` ($\ge 0$). | `Nested Ring(G_54)` hits tight `SinkGap = +0.00000` (exact equality at $q=2$), showing `Unif-Sinkhorn` has zero spare slack on tight $q=2$ complete-join rings. |
| **Target 2.1** (All-$d$, All-$q$ Strong & Weak Cut Closure — Thms 1A–1E) | **PROVED (EXACT Bernstein $\mathbb{Q}$)** | **Strong cuts (unconditional, ALL $d \ge 1$):**<br>• $q=3$: $0.4472d \to \mathbf{0.6404\,d}$ (`+0.1932d`, Thm 1D)<br>• $q=4$: $0.4853d \to \mathbf{0.6149\,d}$ (`+0.1296d`, Thm 1C)<br>• $q=5$: $\mathbf{0.5694\,d}$, $q=6$: $\mathbf{0.5319\,d}$, …, $q=10$: $\mathbf{0.4405\,d}$<br>**Weak cuts (unconditional, ALL $d \ge 1$):**<br>• $q=3$: $0.6899d \to \mathbf{0.8165\,d}$ (`+0.1266d`, Thm 1E)<br>• $q=4$: $0.4853d \to \mathbf{0.7977\,d}$ (`+0.3124d`, Thm 1E)<br>• $q=5$: $\mathbf{0.6550\,d}$, $q=6$: $\mathbf{0.5683\,d}$ | 1. `P71` (`0.271535`) is **doubly-regular only** and CANNOT be applied to irregular induced $D[X], D[Y]$ — we strictly use `P21` (`0.275509`).<br>2. Naive `QFree(2)` `(EB-θ)` + `P17` stalls at `0.5864 d` strong; reaching `0.6404 d` genuinely required our new `UHG-q` + Arc-Coupled Cross-Flux theorems.<br>3. At $q = 4$, `0.6149 d` falls short of `0.65 d` because `QFree(4)` arc-coupling does not forbid length-4 back-paths $S \to X \to Y \to S$. |
| **Target 2.2** (Minimum-Atom Far-Set Menger Reduction — Thms 2A–2B) | **PROVED (Complete/Partial-Join) + SHARP BARRIER** | **Thm 2A:** Exact chirality + **Complete-Join Far-Set Menger** ($|F_{k-1}(S; D-X)| \ge s$ unconditionally $\implies n \ge |X| + ks$ AND $\tau^*_D \ge s + \tau^*_H$, $\nu_D \ge s + \nu_H$); resolves `Bypass-148` at $X^* = A_0$ (`|F_2| = 69 >= 21`, `nu_ext = 21`); extends to **Per-Vertex Partial-Join** ($c_v \ge a_v \implies \nu_{\mathrm{ext}}(A_v; D-X) = a_v$). | **REFUTED FOR GENERAL INCOMPLETE-JOIN CUTS (Thm 2B):**<br>1. **1-Line Pigeonhole Barrier:** On ANY minimal `CH(k)` CE ($n \le kd$), $|V \setminus X^*| \le ks - 1 < ks$, so NO minimal CE can admit $s$ disjoint external $k$-paths (hence all complete-join cuts are ALREADY ruled out!).<br>2. **Certified Witness `T49_CutAtom`:** $49$v doubly $24$-regular `QFree(2)` tournament with exact $\kappa_{\mathrm{strong}} = 21 = d - 3$ and CP-SAT-certified $\min |X^*| = 14$ ($\implies |V \setminus X^*| = 35 < 42 = 2s$), yet $\tau^* = \nu = 24$ everywhere via $X^* \to S$ arcs! |
| **Target 2.3** (Cut-Localized Twin-Turán + $\ell_2$/RMS Upgrades — Thms 3A–3B) | **PROVED (Rings + $\ell_2$/RMS) + HONEST CEILING** | **Thm 3A:** Universal 9-block Turán floor + **exact closed-form all-$d$ `UNIF-TWIN-q` proof on ALL 6-block bottleneck rings**: $q=2: s > 0.4495d$, $q=3: s > 0.5414d$, **$q=4: s > 0.6056d$ (covers 100% of surviving window $0.6149d < s \le d-3$!)**, $q=5: s > 0.6375d$.<br>**Thm 3B:** 3-line **$\ell_2$/RMS upgrades** of BOTH `V73` Thm 5B ($c_{\max} \to c_{\mathrm{rms}} = \|A^2\|_F^2/(nd^2)$: **closes `PartCut(q=3)` where $c_{\max}$ failed!**) and `V75` Thm 4 ($\lambda_{\max} \to \lambda_{\mathrm{off}}^{\mathrm{rms}}$: **closes `C_43^{1,2,4,8,15}` where $\lambda_{\mathrm{off}}^{\max}$ failed!**). | **Order-Ceiling Barrier on Pure Turán:** Block-size-capped Turán floors on $X, Y, S$ sum to $\le n^2$, so pure cut-localized Turán certifies `UNIF-TWIN-q` on super-threshold rings ($N > qd+1$) but cannot alone force $n \ge qd+1$ without degree-driven codegree/entropy terms. |

---

## Part I — Day-1 Kill-Test 2A: Ruthless Falsification Hunt Against `Conj OutReg-Fwd-τ*`

**Conjecture Under Attack (`Conj OutReg-Fwd-τ*`):** For every $k \ge 2$, $d_0 \ge 1$, and every finite nonempty $d_0$-out-regular `QFree(k)` digraph $H$,
$$\max_{v \in V(H)} \tau^*(\mathcal{H}_k^+(v; H)) = d_0, \qquad\text{and stronger (integral):}\qquad \max_{v \in V(H)} \nu(\mathcal{H}_k^+(v; H)) = d_0,$$
where $\mathcal{H}_k^+(v; H)$ is the hypergraph of vertex sets $\{u_1, \dots, u_k\}$ of directed $k$-vertex forward paths $v \to u_1 \to \dots \to u_k$ in $H$. (Note: $O_H(v)$ is always a transversal of size $d_0$, so $\nu(\mathcal{H}_k^+(v; H)) \le \tau^*(\mathcal{H}_k^+(v; H)) \le d_0$ identically; thus any single vertex $v^*$ attaining $\tau^* = d_0$ or $\nu = d_0$ certifies equality.)

**Why Day-1 Falsification Was Essential:** Under `W15-A2`, Complete-Join Far-Set Menger (Theorem 2A) reduces `Live Gate 6` on complete-join strong cuts to `Conj OutReg-Fwd-τ*` on the $d_0$-out-regular induced subdigraph $H = D[X^*]^{\mathrm{rev}}$ ($d_0 = d - s \ge 3$). If `Conj OutReg-Fwd-τ*` failed on asymmetric or hub-concentrated out-regular `QFree(k)` digraphs (the out-regular cousins of `D54`, `W34`, `SharedHub`, or `Sawtooth S_q`), the entire reduction route would be dead on arrival.

### Verification Results (Suite 1 of `verify_s2_doubly_reg_window.py`)

1. **34 Structured Adversarial Out-Regular `QFree(k)` Benchmarks ($k = 2..8$, $d_0 = 3..25$):**
   - **Reversed & Padded `D54` cores** ($k = 2, 3, 4$): `3/3` hit exact $\max_v \tau^* = d_0$ (`2/2` integral $\nu = d_0$).
   - **Out-Regular `D21` lifts** (`OutReg_D21(2, 5..13)` and `(3, 22..25)`, $k = 2, 3, 4, 6, 7, 8$, up to $N = 125$): `6/6` hit exact $\max_v \tau^* = d_0$ (`3/3` integral $\nu = d_0$).
   - **`SharedHub` out-regular rings** ($k = 2..6$, $h = 2..5$, $d_0 = 3..6$): `8/8` hit exact $\max_v \tau^* = d_0$ (`7/7` integral $\nu = d_0$).
   - **`W34` bottleneck blowups** ($d_0 = 3..6$, $k = 2..5$): `6/6` hit exact $\max_v \tau^* = d_0$ (`5/5` integral $\nu = d_0$).
   - **`D68` Sawtooth $S_q$ digraphs** ($S_3, S_4, S_5, S_6$, $k = 3..6$, up to $N = 96$): `4/4` hit exact $\max_v \tau^* = d_0$ (`2/2` integral $\nu = d_0$).
   - **Tree-into-Circulant sinks** (`Tree -> C_{kd_0+1}`, $k = 2, 3, 4$, $d_0 = 3, 4$): `3/3` hit exact $\max_v \tau^* = d_0$ and integral $\nu = d_0$.
   - **Multi-Layer Asymmetric Hub Cascades** ($k = 2..5$, $d_0 = 3..5$): `4/4` hit exact $\max_v \tau^* = d_0$ (`3/3` integral $\nu = d_0$).
   - **Total:** **34/34** exact $\max_v \tau^* = d_0$ (**25/25** also certified integral $\max_v \nu = d_0$ by layered-flow CP-SAT). **0 violations.**
2. **Exact Exhaustive CP-SAT Certification:** At $(n = 11, d_0 = 5, k = 2)$ — the smallest open degree above `P69` (`deltaInLe4_hallPred`) — an exact CP-SAT encoding searching for a $5$-out-regular `QFree(2)` digraph on $11$ vertices violating `HallSucc` at every vertex returned **`INFEASIBLE`**. (At $n = 12..14$, CP-SAT timed out without finding any counterexample.)
3. **Active Warm-Started Simulated Annealing (SA):** Warm-starting directly from the five tightest structured families (`W34(3,3)`, `SharedHub(3,2,3)`, `SharedHub(4,2,3)`, `W34(4,4)`, `Sawtooth S_3`) with out-arc rewirings preserving exact $d_0$-out-regularity and `QFree(k)` while actively minimizing $(\max \tau^*, \#\{v: \tau^* = d_0\}, \operatorname{mean} \tau^*)$ executed **154 accepted out-regular moves** across $k = 2, 3, 4$ with **0 violations**. An additional irregular $\delta^+ \ge 3$ `QFree(3)` SA (`14` accepted arc additions/deletions on $n = 12$) confirmed $\max_v(\tau^*(\mathcal{H}_3^+(v)) - d^+(v)) = 0$ throughout (**0 violations**).

**Verdict 2A:** **`Conj OutReg-Fwd-τ*` (and its integral sibling $\max_v \nu = d_0$) SURVIVES ALL FALSIFICATION ATTEMPTS.** It remains a clean, unrefuted all-$d$, all-$k$ frontier conjecture.

---

## Part II — Day-1 Kill-Test 2B: Multi-Cut, Nested-Ring, & Cut-Window Doubly-Regular Attack

We stress-tested **15** doubly $d$-regular `QFree(q)` digraphs spanning $s/d \in [0.625, 0.875]$ and orders up to $N = 780$ against all three doubly-regular targets (`max τ* = d`, `UNIF-TWIN-q` ratio $\frac{\mathbf{1}^\top \Omega_q^{\mathrm{twin}} \mathbf{1}}{N(qd+1)} \ge 1$, and `Unif-Sinkhorn` gap $\Phi_{\mathrm{Unif}}(\Omega_q) - \log(qd+1) \ge 0$):

| Digraph Benchmark | $N$ | $d$ | $s/d$ | $q$ | `UNIF-TWIN-q` | `SinkGap` | `tau*` (bwd) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Bypass-148` | 148 | 24 | 0.875 | 3 | `1.31118` | `+0.07221` | `[23.00, 24.00] / 24` |
| `Nested Ring(G_54)` | 304 | 54 | 0.815 | 2 | `1.39450` | `+0.00000` | `[54.00, 54.00] / 54` |
| `Nested Ring(G_78)` | 440 | 78 | 0.821 | 3 | `1.24696` | `+0.05059` | `78/78` (Thm 2A analytic) |
| `Nested Ring(G_138)` | 780 | 138 | 0.826 | 5 | `1.12880` | `+0.06599` | `138/138` (Thm 2A analytic) |
| `RingCut(q=3, d=12..21)` (4 graphs) | 45–78 | 12–21 | 0.714–0.750 | 3 | `1.216–1.224` | `+0.080–+0.092` | `d/d` (exact LP) |
| `RingCut(q=4, d=15..21)` (3 graphs) | 72–100 | 15–21 | 0.762–0.800 | 4 | `1.176–1.180` | `+0.113–+0.134` | `d/d` (exact LP) |
| `RingCut(q=5, d=16..21)` (2 graphs) | 93–122 | 16–21 | 0.810–0.812 | 5 | `1.148–1.151` | `+0.117–+0.119` | `d/d` (exact LP) |
| `PartCut(q=3, d=16, s=10, x=40)` | 130 | 16 | 0.625 | 3 | `1.73626` | `+0.29014` | `[16.00, 16.00] / 16` |
| `PartCut(q=3, d=20, s=13, x=52)` | 169 | 20 | 0.650 | 3 | `1.78941` | `+0.31040` | `[20.00, 20.00] / 20` |

**Verdict 2B:** **15/15 PASS, 0 violations.** Notice two diagnostic signals: (i) `Nested Ring(G_54)` hits exact `SinkGap = +0.00000` at $q=2$, whereas `UNIF-TWIN-2` has $+39.45\%$ slack; (ii) `PartCut(q=3)` lives right inside the target narrow strong-cut window ($s/d = 0.625, 0.650$) and breaks `V73` Thm 5B's $\ell_\infty$ $c_{\max}$ criterion (`c_max/d = 0.750`), motivating our $\ell_2$/RMS upgrade in Part V!

---

## Part III — Target 2.1: Unconditional All-$d$, All-$q$ Cut-Closure Theorems (Theorems 1A–1E)

### Necessary Corrections to Preliminary Estimates
Before presenting the proofs, we record two rigorous corrections uncovered during exact verification:
1. **`P71` Scope Guardrail:** Lean theorem `P71` (`0.271535` in [DoublyRegStripAndPairwiseC3.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean)) requires **doubly-regular** `QFree(4)` digraphs. The induced sides $D[X], D[Y]$ of a cut $V = X \sqcup S \sqcup Y$ are generally **irregular** (only $\delta^-(D[X]) \ge d - s$ and $\delta^+(D[Y]) \ge d - s$). Hence all unconditional bounds on $D[X], D[Y]$ MUST use **`P21`** (`allQ_cohomological_outdeg_bound` in [AllQTower.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQTower.lean)): for all $q \ge 3$ and every nonempty `QFree(q)` digraph $H$,
   $$\delta^\pm(H) < \alpha_q |V(H)| - \frac{1}{q} \quad\text{whenever}\quad P_q(1-\alpha_q) := (1 + u^{q-1}) - (u^{\lfloor q/2\rfloor} + u^{\lfloor(q-1)/2\rfloor})(u + u^{q-1}) \ge 0,\; u = 1 - \alpha_q.$$
2. **Why Pure `QFree(2)` `(EB-θ)` + `P17` Stalls at `0.5864 d`:** Plugging `P17` ($|X|, |Y| > (d-s)/\alpha_3$) into `V73` Thm 4C's `QFree(2)` edge-ceiling $e(D[X]) \le \binom{x}{2}$ only closes strong cuts up to the empty-triangle threshold $s_{\mathrm{emp}}(3) = \frac{2/\alpha_3 - 3}{2/\alpha_3 - 1} d \approx 0.58643\,d$, because $x^2 + y^2 \ge \frac{1}{2}(3d-s)^2$ pushes $a + u - sd$ negative as soon as $s > 0.4641\,d$. Jumping past `0.64 d` genuinely required exploiting **`QFree(q)` girth inside $D[X], D[Y]$** (Theorems 1A–1B) and **`QFree(3)` cross-cut arc coupling** (Theorem 1D).

---

### Theorem 1A — Unified All-$q$ Half-Girth Sum Ceiling `(UHG-q)` (5 Lines, ALL $q \ge 3$, ALL $d \ge 1$)

**Statement.** Let $q \ge 3$, let $\alpha_q \in (0, 1)$ satisfy $P_q(1-\alpha_q) \ge 0$, and set
$$r_1 := \lceil q/2 \rceil, \qquad r_2 := \lfloor q/2 \rfloor, \qquad \beta_q := 1 - \alpha_q, \qquad A_q := \beta_q^{r_1 - 1} + \beta_q^{r_2 - 1}, \qquad B_q := \frac{2 - A_q}{\alpha_q}.$$
Then every nonempty `QFree(q)` digraph $H$ on $x = |V(H)|$ vertices with minimum in-degree $\delta^-(H) \ge r$ (or symmetrically $\delta^+(H) \ge r$) satisfies
$$A_q\, e(H) \;<\; x\left(x - 1 - B_q\left(r + \frac{1}{q}\right)\right) \;<\; x\bigl(x - B_q r\bigr).$$

**Proof (5 lines).** Fix $v \in V(H)$ and let $S_t^-(v) := \{w \in V(H) \setminus \{v\} : 1 \le \operatorname{dist}_H(w, v) \le t\}$ for $t \ge 1$. On the induced subdigraph $H[S_t^-(v)]$ (which is `QFree(q)`), `P21` supplies a vertex $w^* \in S_t^-(v)$ with $d^-_{H[S_t^-(v)]}(w^*) < \alpha_q |S_t^-(v)| - \frac{1}{q}$. Every in-neighbor of $w^*$ outside $S_t^-(v)$ lies in $S_{t+1}^-(v) \setminus S_t^-(v)$ (since $v \notin N_H^-(w^*)$ when $t \le q - 1$ by `QFree(q)`!), so
$$|S_{t+1}^-(v)| - |S_t^-(v)| \;\ge\; d^-_H(w^*) - d^-_{H[S_t^-(v)]}(w^*) \;>\; r + \frac{1}{q} - \alpha_q |S_t^-(v)| \;\implies\; |S_{t+1}^-(v)| \;>\; \beta_q |S_t^-(v)| + \left(r + \frac{1}{q}\right).$$
Unrolling from $|S_1^-(v)| = d_H^-(v)$ gives $|S_t^-(v)| > \beta_q^{t-1} d_H^-(v) + \frac{1 - \beta_q^{t-1}}{\alpha_q}\bigl(r + \frac{1}{q}\bigr)$ for all $1 \le t \le q - 1$. Since $r_1 + r_2 = q$, `QFree(q)` forces the directed relation $H_{r_1}(H) := \{(u,v) : 1 \le \operatorname{dist}_H(u,v) \le r_1\}$ and the transpose $H_{r_2}(H)^\top$ to be disjoint off the diagonal, whence $|H_{r_1}(H)| + |H_{r_2}(H)| \le x(x-1)$. Summing $|S_{r_1}^-(v)| + |S_{r_2}^-(v)|$ over all $v \in V(H)$ yields $A_q\, e(H) + x B_q\bigl(r + \frac{1}{q}\bigr) < x(x - 1)$. $\square$

*(Exact check at $q = 3$: $r_1 = 2, r_2 = 1 \implies A_3 = 1 + \beta_3 = 2 - \alpha_3$, $B_3 = 1$; at $q = 4$: $r_1 = r_2 = 2 \implies A_4 = 2\beta_4$, $B_4 = 2$.)*

---

### Theorem 1B — Degree-Capped FAS–Gap Ceiling (4 Lines, ALL $d \ge 1$)

**Statement.** Let $H$ be an oriented (`QFree(2)`) digraph on $x \ge d$ vertices with $\Delta^+(H) \le d$ (or $\Delta^-(H) \le d$) and $\mathrm{fas}(H) \le \gamma\,\mathrm{gaps}(H)$ (where $\gamma = 1$ on all `QFree(3)` digraphs via `P15`, and $\gamma = \frac{1}{3}$ on all `QFree(q)` digraphs with $q \ge 4$ via `P64`). Then
$$e(H) \;\le\; dx - \binom{d+1}{2} + \mathrm{fas}(H) \quad\Longrightarrow\quad (1+\gamma)\bigl(dx - e(H)\bigr) \;\ge\; \binom{d+1}{2} + \gamma\left(dx - \binom{x}{2}\right).$$

**Proof (4 lines).** Order $V(H)$ as $v_1, \dots, v_x$ attaining $\mathrm{fas}(H)$ backward arcs. Vertex $v_i$ has at most $\min(d, x - i)$ forward out-neighbors, so the number of forward arcs is at most $\sum_{i=1}^x \min(d, x - i) = dx - \binom{d+1}{2}$ (valid for all $x \ge d$). Hence $e(H) \le dx - \binom{d+1}{2} + \mathrm{fas}(H)$. Substituting $\mathrm{fas}(H) \le \gamma\,\mathrm{gaps}(H) = \gamma\bigl(\binom{x}{2} - e(H)\bigr)$ and rearranging gives $(1+\gamma)(dx - e(H)) \ge \binom{d+1}{2} + \gamma\bigl(dx - \binom{x}{2}\bigr)$. $\square$

---

### Theorem 1C — 6-Line 1-Variable Convexity All-$q$ Strong-Cut Closure (ALL $d \ge 1$, ALL $q \ge 3$)

**Setup.** Let $D$ be a doubly $d$-regular `QFree(q)` digraph ($q \ge 3$) on $n \le qd$ vertices with a strong $s$-cut $V = X \sqcup S \sqcup Y$ ($|X| = x, |Y| = y, |S| = s$, $x, y \ge 1$, $e(Y, X) = 0$). Write $a := e(S, X)$, $b := e(X, S)$, $c := e(X, Y)$, $u := e(Y, S)$, $v := e(S, Y)$. By doubly-regular flow balance,
$$e(D[X]) = dx - a = dx - b - c \implies a = b + c, \qquad e(D[Y]) = dy - u = dy - v - c \implies u = v + c,$$
and since $S$ has out-degree $d$ on $s$ vertices, $a + v \le sd \implies a \le sd$ and $u \le sd$, while $a + u - sd = c + b + v - sd \le c$ and $a + u \le sd + c$. Furthermore, $\delta^-(D[X]) \ge d - s$ and $\delta^+(D[Y]) \ge d - s$, so `P21` gives $x, y > L_q d$ where $L_q := (1 - \sigma)/\alpha_q$ ($\sigma := s/d$).

**Statement.** Assume $s \le \sigma_q d$ with $\sigma_q$ from the table below. Then NO doubly $d$-regular `QFree(q)` digraph on $n \le qd$ vertices admits a strong $s$-cut (hence $\kappa_{\mathrm{strong}}(D) > \sigma_q d$ for ALL $d \ge 1$).

**Proof (6 lines).** WLOG $x \le y$, so $L_q d < x \le M_q d$ where $M_q := (q - \sigma)/2$. Since $e(D[X]) = dx - a \ge dx - sd$, Theorem 1A gives
$$A_q(dx - sd) \;\le\; A_q\, e(D[X]) \;<\; x\bigl(x - B_q(d - s)\bigr) \;\iff\; Q_q(x/d; \sigma) := (x/d)^2 - \bigl(A_q + B_q(1-\sigma)\bigr)(x/d) + A_q \sigma \;>\; 0.$$
Since $\partial_t^2 Q_q(t; \sigma) = 2 > 0$, $Q_q(\cdot; \sigma)$ is strictly convex on $[L_q, M_q]$ and attains its maximum at an endpoint $t \in \{L_q, M_q\}$. For every $\sigma \in [\sigma_{\mathrm{emp}}(q), \sigma_q]$ (below $\sigma_{\mathrm{emp}}(q)$, $L_q > M_q$ is already empty!), every exact rational Bernstein coefficient of BOTH $Q_q(L_q(\sigma); \sigma)$ and $Q_q(M_q(\sigma); \sigma)$ on $[\sigma_{\mathrm{emp}}(q), \sigma_q]$ is $\le 0$ (Suite 3A), contradicting $Q_q(x/d; \sigma) > 0$. $\square$

| $q$ | Certified $\alpha_q \in \mathbb{Q}$ (`P21`) | Empty $\sigma_{\mathrm{emp}}$ | **Unconditional Strong $\sigma_q$ (Thm 1C)** | Prior `V73` / `V70` | Exact Bernstein $\max b(L)$ | Exact Bernstein $\max b(M)$ | Min-CE ($\alpha_q = 1/q$) |
| :-: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 3 | `0.342701894` | `0.58643 d` | **`0.6128 d`** *(→ `0.6404 d`, Thm 1D)* | `0.4472 d` (`V73`) | `-1.782e-2` | `-3.970e-5` | `0.6148 d` |
| **4** | `0.275509` | `0.52071 d` | **`0.6149 d`** (`+0.1296 d`!) | `0.4853 d` (`V73`) | `-2.572e-1` | `-3.720e-4` | **`0.6277 d`** |
| **5** | `0.225702` | `0.49117 d` | **`0.5694 d`** (beats `V70` $5/9 = 0.5556$!) | `0.5556 d` (`V70` cond.) | `-4.781e-1` | `-6.714e-5` | **`0.5892 d`** |
| **6** | `0.194814` | `0.46040 d` | **`0.5319 d`** | `0.5455 d` (`V70` cond.) | `-7.132e-1` | `-9.720e-4` | **`0.5590 d`** |
| 7 | `0.169380` | `0.44484 d` | **`0.4986 d`** | `0.5385 d` (`V70` cond.) | `-7.525e-1` | `-8.243e-4` | — |
| 8 | `0.151361` | `0.42686 d` | **`0.4755 d`** | `0.5333 d` (`V70` cond.) | `-9.186e-1` | `-1.199e-3` | — |
| 9 | `0.135801` | `0.41723 d` | **`0.4550 d`** | `0.5294 d` (`V70` cond.) | `-9.194e-1` | `-1.453e-3` | — |
| 10 | `0.123943` | `0.40541 d` | **`0.4405 d`** | `0.5263 d` (`V70` cond.) | `-1.076e+0` | `-9.400e-4` | — |

*(Remark: Even **unconditionally** without strong induction, Theorems 1C–1D beat `V70`'s conditional minimal-CE strong-cut floor $\frac{q}{2q-1}d$ at $q = 3, 4, 5$!)*

---

### Theorem 1D — 8-Line Arc-Coupled `QFree(3)` Cross-Flux 2-Vertex Concavity (`q = 3` Strong Cut $\le \mathbf{0.6404\,d}$, ALL $d \ge 1$)

**Statement.** Every doubly $d$-regular `QFree(3)` digraph $D$ on $n \le 3d$ vertices satisfies $\kappa_{\mathrm{strong}}(D) > \mathbf{0.6404\,d}$ (exact asymptotic root `0.64043 d`), jumping **`+0.1932 d`** above `V73`'s `0.4472 d` for ALL $d \ge 1$.

**Proof (8 lines).** Assume a strong $s$-cut $V = X \sqcup S \sqcup Y$ with $s \le 0.6404\,d$ (and $s \ge s_{\mathrm{emp}}(3) \approx 0.58643\,d$, else $2L_3 > 3 - \sigma$). For every $v \in X$ set $a_v := |I_D(v) \cap S|$, $c_v := |O_D(v) \cap Y|$; for every $y \in Y$ set $u_y := |O_D(y) \cap S|$, $c'_y := |I_D(y) \cap X|$.
1. **Cross-cut `QFree(3)` arc coupling:** For every arc $(v \to y) \in E(X, Y)$, no $z \in S$ can satisfy both $z \to v$ and $y \to z$ (else $z \to v \to y \to z$ is a directed $3$-cycle!). Hence $a_v + u_y \le s$ for EVERY arc $(v, y) \in E(X, Y)$.
2. **Weighted summation:** Note $c_v \le d$ and $c'_y \le d$. Summing $(s - a_v)(d - c_v) \ge 0$ over $v \in X$ and $(s - u_y)(d - c'_y) \ge 0$ over $y \in Y$ gives
   $$sd(x + y) - d(a + u) - 2sc + \sum_{(v \to y) \in E(X, Y)} (a_v + u_y) \;\ge\; 0.$$
   Applying $a_v + u_y \le s$ on each of the $c$ arcs yields the **strictly stronger linear cross-flux ceiling**:
   $$d(a + u) + sc \;\le\; sd(x + y).$$
3. **Eliminate $c$ via $c \ge a + u - sd$:** Combining with $c \ge a + u - sd$ (from $u = v + c$ and $a + v \le sd \implies a + u = (a + v) + c \le sd + c$) gives
   $$(d + s)(a + u - sd) \;\le\; sd(x + y - d).$$
4. **Substitute `(UHG-3)` and check 2 vertices:** By Theorem 1A at $q = 3$ ($A_3 = 2 - \alpha_3$, $B_3 = 1$), $a > a_{\mathrm{UHG}}(x) := dx - x(x - (d-s))/A_3$ and $u > a_{\mathrm{UHG}}(y)$. Define $\Phi_3(\xi, \eta) := a_{\mathrm{UHG}}(\xi d)/d + a_{\mathrm{UHG}}(\eta d)/d - \sigma$ and
   $$F_{\mathrm{arc}}(\xi, \eta; \sigma) := (1 + \sigma)\Phi_3(\xi, \eta) - \sigma(\xi + \eta - 1).$$
   Then $F_{\mathrm{arc}}(x/d, y/d; \sigma) < 0$ is forced. Yet $F_{\mathrm{arc}}$ is **strictly concave** in $(\xi, \eta)$ with Hessian $-\frac{2(1+\sigma)}{A_3} I_2 \prec 0$ and symmetric in $(\xi, \eta)$, so on the feasible triangle $T(\sigma) = \{(\xi, \eta) : \xi \ge L_3, \eta \ge L_3, \xi + \eta \le 3 - \sigma\}$ its minimum MUST occur at one of the **two vertices** $(L_3, L_3)$ or $(L_3, 3 - \sigma - L_3)$! In Suite 3B, every exact rational Bernstein coefficient of BOTH $F_{\mathrm{arc}}(L_3, L_3; \sigma)$ ($\min b = +0.23704$) and $F_{\mathrm{arc}}(L_3, 3 - \sigma - L_3; \sigma)$ ($\min b = +1.6819 \times 10^{-4}$) is **strictly positive** on the entire interval $[\sigma_{\mathrm{emp}}(3), 0.6404]$, contradiction! $\square$

*(Notice how clean this proof is for Lean: ZERO `OAI`, ZERO quadratic-root truncation $x_+$, ONLY 2 vertices and strictly positive degree-3 rational Bernstein coefficients!)*

---

### Theorem 1E — Unconditional Weak-Disconnecting Cut Closure (`θ = 0`, ALL $d \ge 1$)

For a **weak-disconnecting** $s$-cut ($c = e(X, Y) = 0$ as well as $e(Y, X) = 0$), doubly-regular flow balance forces $a = b$ and $u = v$, so $a + u = a + v \le sd$. Combining Theorem 1A (`UHG-q`, valid for all $x > L_q d$) and Theorem 1B (`DegCap`, valid for all $x \ge d$, with $\gamma = 1$ at $q = 3$ via `P15` and $\gamma = \frac{1}{3}$ for all $q \ge 4$ via `P64`), we get $a > \max(a_{\mathrm{UHG}}(x), \mathbf{1}_{x \ge d}\, a_{\mathrm{DC}}(x))$ and symmetrically for $u(y)$. Partitioning the feasible triangle into 2 or 3 convex sub-polygons where each chosen piece (`UHG+UHG`, `UHG+DC`, `DC+DC`) is a strictly concave quadratic sum reduces $a + u > sd$ to finite vertex checks, certified continuously across the **entire** real interval $[\sigma_{\mathrm{emp}}(q), \sigma_q^{\mathrm{weak}}]$ via exact rational Bernstein polynomials (Suite 3C) and independently confirmed for every integer $d = 1..150$ (Suite 3D):

| $q$ | Prior `V73` Weak Cut | **New Unconditional Weak Cut (Thm 1E, ALL $d \ge 1$)** | Gain | Exact Continuous Bernstein Min Coeff |
| :-: | :---: | :---: | :---: | :---: |
| **3** | `0.6899 d` | **`0.8165 d`** (exact root `0.81658 d`) | **`+0.1266 d`** | `pre=+3.133e-1, R1=+1.751e-1, R2=+2.483e-4, R3=+2.698e-2` |
| **4** | `0.4853 d` | **`0.7977 d`** (exact root `0.79773 d`) | **`+0.3124 d`** | `pre=+7.214e-2, R1=+2.161e-2, R2=+1.257e-4, R3=+3.367e-1` |
| **5** | `0.4912 d` (`P21` empty) | **`0.6550 d`** (exact root `0.65526 d`) | **`+0.1638 d`** | `pre=+2.350e-2, R1=+5.661e-5, R2=+2.546e-3, R3=+4.656e-2` |
| **6** | `0.4604 d` (`P21` empty) | **`0.5683 d`** (exact root `0.56839 d`) | **`+0.1079 d`** | `rA=+2.187e-4, rB=+2.463e-3` (2-region split at $0.8M+0.2U$) |

---

## Part IV — Target 2.2: Exact Chirality, Complete/Partial-Join Far-Set Menger Reduction, & Sharp Incomplete-Join Barrier (`T49_CutAtom`)

### Theorem 2A — Complete-Join & Per-Vertex Partial-Join Far-Set Menger Theorem (ALL $d$, ALL $k \ge 2$)

**Exact Chirality First.** For a strong $s$-cut $V = X \sqcup S \sqcup Y$ with $e(Y, X) = 0$ (so $N_D^-(X) \setminus X \subseteq S$):
- Every $v \in X$ loses at most $s$ in-neighbors to $S$, so $\delta^-(D[X]) \ge d - s =: d_0$ (**in-degree** is controlled on $X$; symmetrically $\delta^+(D[Y]) \ge d - s$ on $Y$).
- When the join $S \Rightarrow X$ is **complete** ($a = s|X|$):
  1. `QFree(2)` forces $e(X, S) = 0$ (so $D[X]$ is exact **$d_0$-in-regular**, hence $H := D[X]^{\mathrm{rev}}$ is exact **$d_0$-out-regular `QFree(k)`**!).
  2. Eulerian balance on $X$ gives $e(X, Y) = s|X|$ (every $v \in X$ sends $c_v = d - d_{D[X]}^+(v)$ arcs into $Y$, summing to $s|X|$).
  3. **4-Line Unconditional Complete-Join Far-Set Lemma:** Every $y \in N_D^+(X) \cap Y$ has $\operatorname{dist}_{D-X}(y, S) \ge k - 1$ (if a path of length $\le k - 2$ existed from $y$ to $z \in S$, then $z \to x \to y \leadsto z$ would form a directed cycle of length $\le k$, violating `QFree(k)`!). Hence $N_D^+(X) \cap Y \subseteq F_{k-1}(S; D - X)$. Since $e(X, Y) = s|X|$ and each $y \in Y$ receives at most $|X|$ arcs from $X$, we obtain **UNCONDITIONALLY**:
     $$|F_{k-1}(S; D - X)| \;\ge\; |N_D^+(X) \cap Y| \;\ge\; \frac{e(X, Y)}{|X|} \;=\; s!!$$
- **Consequences via `V73` Thm 3A (Menger on $D - X$ from $F_{k-1}(S; D - X)$ to $S$):** Since $D$ is strongly $s$-connected (or whenever $S$ is a minimum strong cut), there are $s$ pairwise vertex-disjoint directed paths of length $\ge k - 1$ ($\ge k$ vertices each) in $D - X$ ending at the $s$ distinct vertices of $S$! Therefore:
  1. **Order Consequence:** $|V(D)| \ge |X| + ks$! Combined with $n \le kd$ on a minimal `CH(k)` CE, this gives $|X| \le k(d - s)$, contradicting `CH(k)` on $H = D[X]^{\mathrm{rev}}$ (`|X| >= k(d-s)+1`)! **Every complete-join strong $s$-cut is unconditionally impossible on any minimal `CH(k)` CE**, and unconditionally impossible at $s \in \{d-5, d-4, d-3\}$ for $k = 4$ (via `P74`), and at $s = d-3$ for $k \in \{2, 3, 4, 5\}$ (via `P69`/`P47`)!
  2. **Additive `Live Gate 6` Reduction:** For EVERY $v \in X$, appending $z \to v$ to each of the $s$ external disjoint $k$-vertex paths in $D - X$ gives $s$ disjoint $k$-edges of $\mathcal{H}_k^-(v; D)$ supported entirely inside $V \setminus X$, completely disjoint from $\mathcal{H}_k^-(v; D[X]) = \mathcal{H}_k^+(v; H)$! Hence
     $$\nu(\mathcal{H}_k^-(v; D)) \;\ge\; s + \nu(\mathcal{H}_k^+(v; H)), \qquad \tau^*(\mathcal{H}_k^-(v; D)) \;\ge\; s + \tau^*(\mathcal{H}_k^+(v; H)) \qquad (\forall v \in X).$$
     This **unconditionally closes `Live Gate 6`** for complete-join cuts at $k = 2, s \in \{d-4, d-3\}$ via `P69` (`deltaInLe4_hallPred`), reduces ALL remaining complete-join cuts to `Conj OutReg-Fwd-τ*`, and **resolves `Bypass-148`'s $|F_2(Z_0; Y)| = 0$ anomaly**: switching from the non-minimal cut to the minimum atom $X^* = A_0$ restores complete join $Z_0 \Rightarrow A_0$, giving $|N^+(A_0) \setminus (A_0 \cup Z_0)| = 24 \ge 21 = s$, $|F_2(Z_0; D - A_0)| = 69 \ge 21$, and exact $\nu_{\mathrm{ext}}(Z_0; D - A_0) = 21 = s$ (Suite 4A)!
- **5-Line Per-Vertex Partial-Join Menger Extension:** Even when $S \to X$ is **partial**, let $v \in X$ have $A_v := I_D(v) \cap S$ ($|A_v| = a_v$) and $C_v := O_D(v) \cap Y$ ($|C_v| = c_v$). By `QFree(k)`, EVERY $y \in C_v$ lies in $F_{k-1}(A_v; D - X)$, so $|F_{k-1}(A_v; D - X)| \ge c_v$. Whenever $c_v \ge a_v$ (e.g., `PartCut(q=3, d=16, s=10)` where $a_v = c_v = 4 < 10 = s$), any vertex set $T \subseteq V \setminus X$ separating $C_v$ from $A_v$ in $D - X$ yields a cut $T' := T \cup (S \setminus A_v)$ separating $C_v$ from $v$ in $D$ of size $|T| + s - a_v \ge s$, forcing $|T| \ge a_v$. By Menger's theorem, $\nu_{\mathrm{ext}}(A_v; D - X) = a_v$ (verified in Suite 4B!), giving $\nu_D(v) \ge a_v + \nu_{D[X]}(v)$ and $\tau^*_D(v) \ge a_v + \tau^*_{D[X]}(v)$!

---

### Theorem 2B — Brutally Honest Refutation of Naive Incomplete-Join Minimum-Atom $|F_{k-1}| \ge s$ (`T49_CutAtom`)

**Does choosing a minimum-cardinality strong-cut atom $X^*$ ALWAYS force $s$ disjoint external $k$-paths in $D - X^*$ (or $|F_{k-1}(S; D - X^*)| \ge s$) when $S \to X^*$ is incomplete?**

**NO — PROVABLY FALSE BY TWO INDEPENDENT PROOFS:**

1. **1-Line Pigeonhole Barrier on Minimal `CH(k)` Counterexamples:**
   Suppose $D$ were a minimal `CH(k)` counterexample ($|V(D)| \le kd$) with a strong $s$-cut atom $X^*$. Since $D[X^*]$ is a proper `QFree(k)` subdigraph with $\delta^-(D[X^*]) \ge d - s$, minimality forces $|X^*| \ge k(d - s) + 1$. Therefore:
   $$|V(D) \setminus X^*| \;=\; |V(D)| - |X^*| \;\le\; kd - \bigl(k(d - s) + 1\bigr) \;=\; ks - 1 \;<\; ks!$$
   It is **pigeonhole-impossible** to pack $s$ pairwise vertex-disjoint $k$-vertex paths inside $V(D) \setminus X^*$ on ANY minimal `CH(k)` counterexample! (Equivalently, any theorem proving $s$ disjoint external $k$-paths in $D - X^*$ immediately proves $|V(D)| \ge |X^*| + ks \ge kd + 1$ — i.e., it ALREADY kills minimal `CH(k)` CEs on the spot, which is why complete-join cuts die immediately, while incomplete-join cuts can pack $|V \setminus X^*| < ks$ by routing arcs BACK from $X^*$ into $S$!)

2. **Exact Certified Finite Witness `T49_CutAtom` (Suite 4C):**
   We constructed an explicit **$49$-vertex doubly $24$-regular `QFree(2)` tournament** `T49_CutAtom` ($V = X \sqcup S \sqcup Y$ with $|X| = 14, |S| = 21, |Y| = 14$, $d = 24$, $e(Y, X) = 0$, $e(X, Y) = 196$, incomplete join $e(S, X) = 245 < 294$ and $e(X, S) = 49 > 0$) and certified by exact algorithms:
   - Vertex-splitting max-flow across all non-adjacent pairs: **exact $\kappa_{\mathrm{strong}}(\text{T49\_CutAtom}) = 21 = d - 3$**.
   - Exact CP-SAT minimization over ALL strong $21$-cuts of `T49_CutAtom`: **exact minimum strong-cut atom cardinality $\min |X^*| = 14$**!
   - Consequently, for **EVERY** minimum-cardinality strong-$21$-cut atom $X^*$:
     $$|Y^*| = 14 < 21 = s \qquad\text{AND}\qquad |V \setminus X^*| = 35 < 42 = 2s,$$
     making $21$ disjoint external $2$-paths in $D - X^*$ **strictly impossible** (`nu_ext <= 14 < 21`), even at the minimum-cardinality atom!
   - **Yet `Live Gate 6` STILL HOLDS** ($\tau^* = \nu = 24 = d$ at $v \in X^*$, verified by exact LP and CP-SAT): because the $e(X^*, S) > 0$ back-arcs reduce $a_v$ from $21$ down to $17$–$18$ while simultaneously boosting $\delta^-(D[X^*])$ from $3$ up to $6$–$7$, compensating internally inside $X^*$ rather than externally inside $D - X^*$!

**Strategic Consequence for `W15-A2`:** For incomplete-join strong cuts ($e(X^*, S) > 0$), external Menger packing must be formulated **per-vertex at scale $a_v \le s$** (using our Partial-Join Menger Theorem 2A when $c_v \ge a_v$, paired with the boosted internal degree $d^-_{D[X^*]}(v) = d - a_v$!), NOT at scale $s$.

---

## Part V — Target 2.3: Cut-Localized Twin-Turán (`UNIF-TWIN-q`) & $\ell_2$/RMS Upgrades of `V73` Thm 5B and `V75` Thm 4

### Theorem 3A — Universal 9-Block Cut-Localized Twin-Turán Inequality & Closed-Form All-$d$ 6-Block Ring Closure

Let $D$ be a doubly $d$-regular `QFree(q)` digraph ($q \ge 2$) with a strong $s$-cut $V = X \sqcup S \sqcup Y$ ($e(Y, X) = 0$).
1. **Universal 9-Block Turán Floor:**
   - Every $x \in X$ has $I_D(x) \subseteq X \cup S$ of size $d$, so any set of in-twin-free vertices in $X$ has pairwise disjoint $d$-element in-neighborhoods inside $X \cup S$, forcing $\alpha(T_{\mathrm{in}}[X]) \le t_X := \lfloor (x + s)/d \rfloor$. By Turán's theorem, $|T_{\mathrm{in}} \cap (X \times X)| \ge \mathrm{Tur}(x, t_X)$.
   - Symmetrically, $O_D(y) \subseteq Y \cup S$ gives $\alpha(T_{\mathrm{out}}[Y]) \le t_Y := \lfloor (y + s)/d \rfloor$ and $|T_{\mathrm{out}} \cap (Y \times Y)| \ge \mathrm{Tur}(y, t_Y)$; and on $S$, $|T_{\mathrm{out}} \cap (S \times S)| \ge \mathrm{Tur}(s, \lfloor n/d \rfloor)$.
   - Off the three diagonal blocks, the arc blocks $(A \cup A^\top)$ contribute $2(a + b + u + v + c) = 4(sd - e(S)) + 2c$ pairwise disjoint entries!
   - Summing yields the **Universal 9-Block Twin-Turán Floor**:
     $$\mathbf{1}^\top \Omega_q^{\mathrm{twin}}(D) \mathbf{1} \;\ge\; \mathrm{Tur}\!\left(x, \left\lfloor \frac{x+s}{d} \right\rfloor\right) + \mathrm{Tur}\!\left(y, \left\lfloor \frac{y+s}{d} \right\rfloor\right) + \mathrm{Tur}\!\left(s, \left\lfloor \frac{n}{d} \right\rfloor\right) + 4\bigl(sd - e(S)\bigr) + 2c.$$
2. **Exact Closed-Form All-$d$ `UNIF-TWIN-q` Proof on ALL Complete-Join 6-Block Bottleneck Rings ($R \ge 2$ units $(Z_c, A_c, B_c)$ with $|Z_c|=s, |A_c|=|B_c|=d$, covering `G_54..G_138`, `G^{(k,p)}`, `Splice[...]`, and `Nested Ring^{(r)}`):**
   Per unit of size $U = s + 2d$:
   - Diagonal twin cliques ($Z_c^2$ out-twins, $A_c^2$ in-twins, $B_c^2$ out-twins) + distance-$1$ arc blocks ($Z_c \leftrightarrow A_c$, $A_c \leftrightarrow B_c$, $B_c \leftrightarrow Z_{c+1}$): $s^2 + 6sd + 2d^2$ entries (pairwise disjoint for all $R \ge 2$).
   - At $q \ge 3$ ($H_2^+$): complete $2$-step reachability blocks $Z_c \times B_c$ ($sd$), $A_c \times Z_{c+1}$ ($sd$), $B_c \times A_{c+1}$ ($d^2$) add $+2sd + d^2 \implies s^2 + 8sd + 3d^2$.
   - At $q \ge 4$ ($(H_2^-)^\top$): reverse blocks $B_c \times Z_c, Z_{c+1} \times A_c, A_{c+1} \times B_c$ add another $+2sd + d^2 \implies s^2 + 10sd + 4d^2$ (still 100% disjoint for all $R \ge 2$!).
   - At $q \ge 5$ ($H_3^+$): complete $3$-step blocks $Z_c \times Z_{c+1}$ ($s^2$), $A_c \times A_{c+1}$ ($d^2$), $B_c \times B_{c+1}$ ($d^2$) add $+s^2 + 2d^2 \implies 2s^2 + 10sd + 6d^2$.
   Comparing against $(qd + 1)(s + 2d)$ closes **`UNIF-TWIN-q` analytically for ALL $d$** whenever:
   - **$q = 2$:** $s^2 + 4sd - 2d^2 \ge s + 2d \iff s > (\sqrt{6} - 2)d \approx \mathbf{0.4495\,d}$,
   - **$q = 3$:** $s^2 + 5sd - 3d^2 \ge s + 2d \iff s > \frac{\sqrt{37} - 5}{2} d \approx \mathbf{0.5414\,d}$ (covers **100%** of surviving window $s > 0.6404\,d$!),
   - **$q = 4$:** $s^2 + 6sd - 4d^2 \ge s + 2d \iff s > (\sqrt{13} - 3) d \approx \mathbf{0.6056\,d}$ (covers **100%** of surviving window $0.6149\,d < s \le d - 3$!),
   - **$q = 5$:** $2s^2 + 5sd - 4d^2 \ge s + 2d \iff s > \frac{\sqrt{57} - 5}{4} d \approx \mathbf{0.6375\,d}$.
   Verified in Suite 5A on `G_54` (`1.1799x`), `G_78` (`1.1574x`), `G_120` (`1.1506x`), `G_138` (`1.1232x`).
3. **Honest Order-Ceiling Barrier:** Because $\mathrm{Tur}(m, t) \le m^2$, any purely block-size-capped Turán lower bound on $\Omega_q^{\mathrm{twin}}$ sums to at most $(x + y + s)^2 = n^2$. Consequently, it proves `UNIF-TWIN-q` on super-threshold rings ($n \ge qd + 1$) with huge margin, but CANNOT by itself prove $n \ge qd + 1$ (which requires degree-driven codegree/entropy terms that can exceed $n^2$ when $n \le qd$!).

---

### Theorem 3B — 3-Line $\ell_2$/RMS Upgrades of BOTH `V73` Thm 5B and `V75` Thm 4 (ALL $d \ge 1$)

Replacing fragile $\ell_\infty$ worst-pair maxima with global $\ell_2$/RMS averages unlocks strictly wider unconditional closure of Doubly-Regular `CH(3)` and `CH(4)`!

1. **Theorem 3B(i) — RMS TT-Defect Concavity (Upgrades `V73` Thm 5B, $q \in \{3, 4\}$, ALL $d \ge 1$):**
   Let $D$ be a doubly $d$-regular `QFree(3)` (or `QFree(4)`) digraph on $n$ vertices with adjacency matrix $A$, transitive-triangle density $\tau_{\mathrm{TT}} := \frac{\operatorname{tr}(A^2 A^\top)}{nd^2}$, and **RMS $2$-walk multiplicity**
   $$c_{\mathrm{rms}}(D) \;:=\; \frac{\|A^2\|_F^2}{n d^2} \;=\; \frac{\sum_{i,j} (A^2)_{ij}^2}{\sum_{i,j} (A^2)_{ij}} \;\le\; c_{\max}(D) := \max_{i,j} (A^2)_{ij}.$$
   **Proof (3 lines).** For the uniform $2$-step walk $(X_0, X_1, X_2)$ ($\mathbb{P}(X_0=i, X_2=j) = \frac{(A^2)_{ij}}{nd^2}$), concavity of $\log$ (Jensen) yields
   $$H(X_1 \mid X_0, X_2) \;=\; \sum_{i,j : (A^2)_{ij} > 0} \frac{(A^2)_{ij}}{n d^2} \log (A^2)_{ij} \;\le\; \log\!\left(\sum_{i,j} \frac{(A^2)_{ij}^2}{n d^2}\right) \;=\; \log c_{\mathrm{rms}}(D) \;\le\; \log c_{\max}(D).$$
   Plugging directly into `V73` Thm 5A's exact entropy identity $H_{\mathrm{Unif}}(K_{1/2}) = \log(2d) + \frac{1}{2}\bigl(\log d - H(X_1 \mid X_0, X_2) - \phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})\bigr)$ (where $\phi_{\mathrm{TT}}(x) = (1+x)\log(1+x) - x\log x$) gives $H_{\mathrm{Unif}}(K_{1/2}) \ge \log(2d)$ — and hence **`Unif-Sinkhorn`, `BHG-PF`, and Doubly-Regular `CH(3)` & `CH(4)` unconditionally!** — whenever
   $$c_{\mathrm{rms}}(D) \;=\; \frac{\|A^2\|_F^2}{n d^2} \;\le\; e^{-\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})}\, d \qquad\Bigl(\text{in particular, universally for ALL }\tau_{\mathrm{TT}}:\; \|A^2\|_F^2 \;\le\; \frac{2}{3\sqrt{3}}\, n d^3 \approx 0.38490\, n d^3\Bigr).$$
   **Verified Strict Separation (Suite 5B):** On BOTH narrow-window partial-cut benchmarks `PartCut(q=3, d=16, s=10)` and `PartCut(q=3, d=20, s=13)`:
   - `V73` Thm 5B ($\ell_\infty$) **FAILS** because $c_{\max}/d = 0.750 > 0.471$,
   - Theorem 3B(i) ($\ell_2$/RMS) **PASSES** cleanly with $c_{\mathrm{rms}}/d = 0.456 \le 0.471$ (`d=16`) and $0.453 \le 0.467$ (`d=20`), certifying $\exp(H_{\mathrm{Unif}}(K_{1/2})) = 35.77 \ge 32$ and $44.70 \ge 40$!

2. **Theorem 3B(ii) — RMS Off-Arc Twin–TT–Codegree Cancellation (Upgrades `V75` Thm 4, ALL $q \ge 2$, ALL $d \ge 1$):**
   Define the global and off-arc RMS out-codegrees (and symmetrically $\lambda_{\mathrm{in}}$ using $A^\top A$):
   $$\lambda_{\mathrm{out}}^{\mathrm{all,rms}} := \frac{\|AA^\top\|_F^2 - nd^2}{nd(d-1)}, \qquad \lambda_{\mathrm{out}}^{\mathrm{off,rms}} := \frac{\sum_{u \neq v,\, u \not\sim v} (AA^\top)_{uv}^2}{\sum_{u \neq v,\, u \not\sim v} (AA^\top)_{uv}} \;\le\; \lambda_{\mathrm{out}}^{\mathrm{off,max}}, \qquad \theta_{\mathrm{TT}} := \frac{2\,\mathrm{TT}(D)}{nd(d-1)}.$$
   **Proof (3 lines).** Since $\sum_{u \neq v, u \not\sim v} (AA^\top)_{uv} = nd(d-1) - 2\,\mathrm{TT}(D) = (1 - \theta_{\mathrm{TT}})\,nd(d-1)$ and $I, A, A^\top$, and the off-arc out-twin support $E_{\mathrm{out}}^{\mathrm{off}}$ are pairwise disjoint in $\Omega_q^{\mathrm{twin}}(D)$ on any `QFree(2)` digraph, Cauchy–Schwarz gives:
   - **(All $q \ge 2$):** $\frac{1}{n}\mathbf{1}^\top \Omega_q^{\mathrm{twin}} \mathbf{1} \ge 1 + \frac{d(d-1)}{\min(\lambda_{\mathrm{out}}^{\mathrm{all,rms}}, \lambda_{\mathrm{in}}^{\mathrm{all,rms}})} \implies$ **`UNIF-TWIN-q` & Doubly-Reg `CH(q)` hold** whenever $\min(\lambda_{\mathrm{out}}^{\mathrm{all,rms}}, \lambda_{\mathrm{in}}^{\mathrm{all,rms}}) \le \frac{d-1}{q}$ (equivalently $\min(\|AA^\top\|_F^2, \|A^\top A\|_F^2) \le nd^2 + \frac{1}{q}nd(d-1)^2$).
   - **(All $q \ge 3$, TT-Cancellation):** $\frac{1}{n}\mathbf{1}^\top \Omega_q^{\mathrm{twin}} \mathbf{1} \ge 1 + 2d + \frac{(1-\theta_{\mathrm{TT}})d(d-1)}{\min(\lambda_{\mathrm{out}}^{\mathrm{off,rms}}, \lambda_{\mathrm{in}}^{\mathrm{off,rms}})} \implies$ **`UNIF-TWIN-q` & Doubly-Reg `CH(q)` hold** whenever
     $$\min\bigl(\lambda_{\mathrm{out}}^{\mathrm{off,rms}}, \lambda_{\mathrm{in}}^{\mathrm{off,rms}}\bigr) \;\le\; \frac{1 - \theta_{\mathrm{TT}}}{q - 2}\,(d - 1) \qquad\Bigl(q = 4:\; \le \frac{1-\theta_{\mathrm{TT}}}{2}(d-1)\Bigr).$$
   **Verified Strict Separation (Suite 5B):** On the doubly $5$-regular `QFree(4)` circulant $C_{43}^{\{1,2,4,8,15\}}$ ($\theta_{\mathrm{TT}} = 0.300$, threshold $= 1.400$), `V75` Thm 4(b) ($\ell_\infty$) **FAILS** with $\lambda_{\mathrm{out}}^{\mathrm{off,max}} = 2 > 1.400$, whereas Theorem 3B(ii) ($\ell_2$/RMS) **PASSES** with $\lambda_{\mathrm{out}}^{\mathrm{off,rms}} = 1.286 \le 1.400$, proving $\frac{1}{n}\mathbf{1}^\top \Omega_4^{\mathrm{twin}} \mathbf{1} \ge 21.89 \ge 21 = 4d+1$!

### Exact Surviving Frontier for Doubly-Regular `CH(3)` and `CH(4)` (All-$d$)
Combining all unconditional theorems proved in Wave 15 Slot 2:
- **Doubly-Regular `CH(3)`:** Every surviving hypothetical counterexample must simultaneously satisfy:
  1. Strong connectivity **$\kappa_{\mathrm{strong}}(D) > \mathbf{0.6404\,d}$** (Thm 1D) and weak connectivity **$\kappa_{\mathrm{weak}}(D) > \mathbf{0.8165\,d}$** (Thm 1E),
  2. **No complete-join strong $s$-cut** (Thm 2A + Thm 2B pigeonhole),
  3. **High $2$-walk concentration:** $\|A^2\|_F^2 > e^{-\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})} n d^3$ (and $> 0.3849\, n d^3$, Thm 3B(i)), AND
  4. **High off-arc twin concentration:** $\min(\lambda_{\mathrm{out}}^{\mathrm{off,rms}}, \lambda_{\mathrm{in}}^{\mathrm{off,rms}}) > (1 - \theta_{\mathrm{TT}})(d - 1)$ (Thm 3B(ii)).
- **Doubly-Regular `CH(4)`:** Every surviving hypothetical counterexample must simultaneously satisfy:
  1. Strong connectivity **$\kappa_{\mathrm{strong}}(D) > 0.6149\,d$** (Thm 1C) and weak connectivity **$\kappa_{\mathrm{weak}}(D) > 0.7977\,d$** (Thm 1E),
  2. **No complete-join strong $s$-cut** (Thm 2A + Thm 2B pigeonhole),
  3. **High $2$-walk concentration:** $\|A^2\|_F^2 > e^{-\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})} n d^3$ (Thm 3B(i)), AND
  4. **High off-arc twin concentration:** $\min(\lambda_{\mathrm{out}}^{\mathrm{off,rms}}, \lambda_{\mathrm{in}}^{\mathrm{off,rms}}) > \frac{1 - \theta_{\mathrm{TT}}}{2}(d - 1)$ (Thm 3B(ii)).

---

## Part VI — Lean-Ready Generic DATG Formalization Blueprint (Zero `.lean` Edits Made)

Every theorem in Parts III–V is **all-$d$, all-$q$**, requires **zero `OAI`**, **zero `native_decide`**, and maps onto existing `LeanCH/DATG/` primitives:

1. **`LeanCH/DATG/DoublyRegCutBounds.lean` (Targets 2.1 — ~180 lines, highest ROI!):**
   - `uhg_edge_ceiling` (Theorem 1A, ~35 lines): induction on $t$ invoking `P21` (`allQ_cohomological_outdeg_bound`) on `S_t^-(v)` + disjointness of `distLe r1` and `(distLe r2).reverse` under `QFree q`.
   - `degCap_fas_gap_ceiling` (Theorem 1B, ~25 lines): topological order on $x \ge d$ vertices + `P15` (`q=3`) / `P64` (`q>=4`).
   - `doublyReg_strongCut_uhg_allQ` (Theorem 1C, ~30 lines): 1-variable convexity of `Q_q` + exact rational Bernstein `nlinarith` certificates for $q = 3..10$ (gives $q=4: 0.6149d$, $q=5: 0.5694d$, $q=6: 0.5319d$, ...).
   - `doublyReg_strongCut_q3_06404` (Theorem 1D, ~45 lines): `QFree(3)` cross-arc coupling `a_v + u_y <= s` + 2-vertex concavity + degree-3 exact rational Bernstein `nlinarith` on `[s_emp, 6404/10000]`.
   - `doublyReg_weakCut_uhg_degCap` (Theorem 1E, ~45 lines): 2/3-region concavity + exact rational Bernstein `nlinarith` (`q=3: 0.8165d`, `q=4: 0.7977d`, `q=5: 0.6550d`, `q=6: 0.5683d`).
2. **`LeanCH/DATG/DoublyRegRMSBounds.lean` (Target 2.3 — ~90 lines, ultra-short!):**
   - `doublyReg_rms_tt_defect_concavity` (Theorem 3B(i), ~45 lines): finite Jensen (`Real.log_sum_le` / `ConvexOn.map_sum_le` on $-\log$) upgrading `V73` Thm 5B from $c_{\max}$ to $c_{\mathrm{rms}} = \|A^2\|_F^2 / (nd^2)$.
   - `doublyReg_rms_offArc_twin_tt` (Theorem 3B(ii), ~45 lines): `Finset.sq_sum_le_card_mul_sum_sq` (Cauchy–Schwarz) on off-arc out/in-twins upgrading `V75` Thm 4 from $\lambda_{\max}$ to $\lambda_{\mathrm{off}}^{\mathrm{rms}}$ for all $q \ge 2$.
3. **`LeanCH/DATG/CompleteJoinFarSetMenger.lean` (Target 2.2 — ~80 lines):**
   - `completeJoin_farSet_ge_s` + `partialJoin_perVertex_menger` (Theorem 2A): 4-line counting proof $|N^+(X) \cap Y| \ge s$ + Menger path packing in $D - X$ giving $|V| \ge |X| + ks$ and additive $\tau^*_D(v) \ge s + \tau^*_H(v)$ / $\nu_D(v) \ge s + \nu_H(v)$.
   - Explicit negative lesson recorded: do **not** attempt naive incomplete-join $|F_{k-1}(S; D - X^*)| \ge s$ (`T49_CutAtom` + Theorem 2B pigeonhole barrier).

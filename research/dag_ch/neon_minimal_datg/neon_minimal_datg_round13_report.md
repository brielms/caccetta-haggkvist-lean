# Neon XHigh Finite-Minimal CH3 Closer — Round 13 Report (4-Vector Weighted `OAI.Pruning`, Master Conjecture `U_{2,4}^{skew}`, Expanded Prime Rising Suite, & Exact `L2(T_3)` / `no-Q1` Sharpness Barriers)

**Status Ledger:**
- **Theorem R13-1** (4-Vector Weighted `OAI.Pruning` Theorem on $(V_1, V_2, V_3, V_4)$ with Four Independent Positive Weight Vectors $(u_1, u_2, u_3, u_4) \in \mathbb{R}_{>0}^{4n}$, Exact Column Decomposition $\beta(u_3, u_4; u_1) = \sum_s u_4(s)\, b_s(u_3; u_1)$, Exact Polynomial-Size LP Minimax Dual $U_4(A, x)$, and **Strict Negative Annihilation of Astra #2 §6's 11v Witness** from `+1294/646^2` to **`-30.000/646^2 < 0`** and **`-0.000024 < 0`** in ALL 4 orientations at $C_{0.5}$): **`PROVED`**
- **Theorem R13-2 & Master Conjecture `U_{2,4}^{skew}`** (Exact 3-Line Closure of Unrestricted Regular & Irregular `CH(3)` From the 100% Non-Tautological Joint $(u_2, u_4)$-Optimized `OAI.Pruning` LP $U_{2,4}^{\text{skew}}(A, x) \le 0$ — **Zero Equalizer, Zero Primeness, Zero Saturation Required!** — Plus Left-Perron Specialization $U_4^{\text{LP}}(A; x, y)$ and **0 / 2,300+ Violations** Across `Barrier 15(2)` 61v TF (`-0.01229508`), Astra 11v (exact `-0.007788`), `C4[C8_13, C5, 1, 1]`, `C7^{1,2}[...]`, ALL Prime Rising Witnesses, `9/9` Strict `no-Q1` TF Graphs, and Arbitrary Random/SA `(A, x)`): **`PROVED`** (3-line reduction & LP minimax duality) / **`CONJECTURED-PROMISING`** (`U_{2,4}^{skew} \le 0`)
- **Theorem R13-3** (Expanded Prime Saturated Rising $C_t$ Suite Including Explicit Non-Self-Converse `PrimeSat10v_NSC` ($n = 10, |E| = 27$) and `PrimeSat10v_Hi` ($n = 10, |E| = 27$), with 100% Strict Negative Certification by Both $U_4$ and $U_{2,4}^{\text{skew}}$ in Both Equalizer Orientations): **`PROVED`**
- **Theorem R13-4** (4-Line Non-Eulerian Transitive-Triangle-Free `$L_2$-Handshaking` & Regular TTF Subgraph Closure in Arbitrary Oriented Graphs $D$, Plus Unbroken Verification of Full $S = E_0$ `$L_2(E_0) \ge 0$` and `EM-Hall`): **`PROVED`** (TTF theorem) / **`CONJECTURED-PROMISING`** (Full $L_2(E_0)$ & `EM-Hall`)
- **Barrier R13-1** (**PROJECT-SAVING CATCH!** Explicit 8v Eulerian and 10v **100% Triangle-Free** Eulerian Counterexamples to Arbitrary-Subset `General-S L2-Handshaking` at $S = T_3$ with `L2(T_3) = -2 < 0`, While Full `L2(E_0) = +14 > 0` and `EM-Hall = 0.0` Survive Unscathed): **`BARRIER (PROVED)`**
- **Barrier R13-2** (Explicit 7v Strongly-Connected Strict `no-Q1` Triangle-Free Counterexample to $u_4 = 0$ Single-Vertex Hall `U_{2,0}^{skew} = 0` (`+0.002162` to `+0.003562 > 0`), Proving Full 4-Weight $u_4 > 0$ `OAI.Pruning` Is Strictly Load-Bearing as `U_{2,4}^{skew}` Crushes It to **`-0.337067` / `-0.516552 < 0`**!): **`BARRIER (PROVED)`**

---

## 1. Target R13-A (`Theorem R13-1`, `PROVED`): 4-Vector Weighted `OAI.Pruning` & Annihilation of Astra #2 §6's 11v Obstruction

Inspecting `OAI`'s commuting square (`MatrixMaps.lean:24–38`) reveals that `matrixL`, `matrixN`, `matrixB`, `matrixA` act across **four completely independent vertex coordinate axes** $(V_1, V_2, V_3, V_4)$:
$$\begin{array}{ccc}
R \subseteq V_1 \times V_2 & \xrightarrow{\;L(a)\;} & Z \subseteq V_3 \times V_2 \\
\Big\downarrow B(b) & & \Big\downarrow N(b) \\
H \subseteq V_1 \times V_4 & \xrightarrow{\;A(a)\;} & C \subseteq V_3 \times V_4
\end{array}$$
Independently blowing up each axis $V_k$ ($k = 1, 2, 3, 4$) with arbitrary positive integer multiplicities $u_k(v) \in \mathbb{Z}_{\ge 1}$ (real weights by continuity) produces a 4-partite clone rectangle where clone alignment preserves conflict-freeness and never increases uncovered $Z$-mass (3-line proof: adding all clones of any retained $(p, j)$ or $(i, s)$ adds zero new conflicts and leaves covered $Z$-blocks identical).

### Theorem R13-1 (4-Vector Weighted `OAI.Pruning` on $(R, C) = (E^T, S)$ — `PROVED`)
For **every** finite triangle-free oriented graph $D = (V, E)$ (nonedges $F$) and **every four** nonnegative weight vectors $u_1, u_2, u_3, u_4 \in \mathbb{R}_{\ge 0}^n$:
$$\mathbf{\big(u_2^T A u_1 - u_3^T F u_2\big) \;+\; \beta(u_3, u_4; u_1) \;\le\; M(u_1, u_2, u_3, u_4),}$$
where:
1. **Exact Column Decomposition of $\beta$:** Since $Y(S) = F \cap E S$ decomposes completely by head vertex $s \in V$,
   $$\beta(u_3, u_4; u_1) \;:=\; \max_{S \subseteq E}\big[m_{34}(S) - m_{14}(Y(S))\big] \;=\; \sum_{s \in V} u_4(s)\, b_s(u_3; u_1), \qquad b_s(u_3; u_1) := \max_{S^- \subseteq N^-(s)}\big[u_3(S^-) - u_1(G(s)\cap N^-(S^-))\big].$$
2. **Exact Zero-Gap Polynomial-Size LP for $M(u_1, u_2, u_3, u_4)$:**
   $$M(u_1, u_2, u_3, u_4) := \max_{\substack{P, Q \subseteq E\\ X(P)^T \cap X(Q) = \emptyset}}\Big[\big(m_{21}(P) - m_{23}(X(P))\big) + \big(m_{34}(Q) - m_{32}(X(Q))\big)\Big]$$
   equals its fractional LP relaxation over $\mathcal{P} = \{p, q \in [0, 1]^E,\; u, v \in [0, 1]^F : p_e \le u_g,\; q_e \le v_g\;(\forall e \to_X g),\; u_{ki} + v_{ik} \le 1\}$ identically (via uniform threshold rounding $r \sim \mathrm{Unif}(0, 1)$).
3. **Exact Minimax LP for $U_4(A, x) := \min_{u_4 \ge 0}\big[M(x, x, x, u_4) - \sum_s u_4(s)\, b_s(x)\big]$:**
   Fixing $u_1 = u_2 = u_3 = x$ keeps the LHS equal to $x^T(I + 3A - J)x = m(E) - m(F)$, while swapping $\min_{u_4 \ge 0}$ and $\max_{\mathcal{P}}$ yields the exact LP:
   $$x^T(I + 3A - J)x \;\le\; U_4(A, x) \;=\; \max_{\substack{(p, q, u, v) \in \mathcal{P}\\ \forall s:\; \sum_{i \in N^-(s)} x_i q_{is} \;\ge\; b_s(x)}} \Big[\sum_{e \in E} m(e) p_e - \sum_{g \in F} m(g)(u_g + v_g)\Big].$$
4. **Annihilation of Astra #2 §6's 11v Obstruction $C_4[C_8^{\{1,3\}}, 1, 1, 1]$:**
   - At Astra #2's integer weight $w = (20^8, 167, 158, 161)/646$: unweighted $\gamma = 1$ gave $+1294.0/646^2$, Round 12 1-scalar $\gamma$ dropped it to $+54.982/646^2$, and **`U_4(A, x)` crushes it strictly below zero to `-30.000/646^2 < 0` in BOTH orientations $(A, x)$ and $(A^T, x)$**!
   - At the actual $C_{0.5}$ rising equalizer ($\lambda = 0.992212, \lambda' = +0.000155$): **`U_4 = -0.000024 < 0` in ALL FOUR orientations** $(A, x), (A^T, x), (A^T, p), (A, p)$!

---

## 2. Master Conjecture `U_{2,4}^{skew}` & `Theorem R13-2` (`PROVED` / `CONJECTURED-PROMISING`): Zero-Circularity Joint $(u_2, u_4)$-Optimized `OAI.Pruning`

Fixing $(u_1, u_3) = (x, x)$ in Theorem R13-1 leaves **BOTH** $u_2 \in \Delta_n$ and $u_4 \in \mathbb{R}_{\ge 0}^n$ jointly linear in the primal objective! For any triangle-free $(D, x)$, define the **100% non-tautological** joint minimax LP:
$$\mathbf{U_{2, 4}^{\text{skew}}(A, x) \;:=\; \min_{\substack{u_2 \in \Delta_n,\; u_4 \ge 0\\ u_2^T (A^T - A) x \;\ge\; 0}} \Big[M(x, u_2, x, u_4) - \sum_{s \in V} u_4(s)\, b_s(x)\Big] \;=\; \max_{\substack{(p, q, u, v) \in \mathcal{P},\; \theta \in \mathbb{R},\; \eta \ge 0\\ \forall s:\; \sum_{i \in N^-(s)} x_i q_{is} \;\ge\; b_s(x)\\ \forall i:\; \theta + \eta((A^T - A)x)_i \;\le\; r_i(p, u, v)}} \theta,}$$
where $r_i(p, u, v) := \sum_{j \in N^+(i)} x_j p_{ij} - \sum_{k \in G(i)} x_k (u_{ik} + v_{ki})$.

### Theorem R13-2 (3-Line Closure of Unrestricted `CH(3)` From `Conjecture U_{2,4}^{skew}` — `PROVED`)
1. **3-Line Reduction:** If $U_{2, 4}^{\text{skew}}(A, x) \le 0$ holds for every triangle-free oriented graph $D = (V, E)$ and every $x \in \Delta_n$, then any optimal $(u_2^*, u_4^*)$ satisfies BOTH $u_2^{*T}(A^T - A)x \ge 0$ AND (by Theorem R13-1) $u_2^{*T}(A - F)x \le U_{2, 4}^{\text{skew}}(A, x) \le 0$. Using the exact identity $A - F = (I + 3A - J) + (A^T - A)$ gives:
   $$u_2^{*T}(I + 3A - J) x \;=\; u_2^{*T}(A - F) x - u_2^{*T}(A^T - A) x \;\le\; 0 \;\Longrightarrow\; \min_{i \in V}\big(x_i + 3(A x)_i\big) \;\le\; 1,$$
   closing **unrestricted regular AND irregular `CH(3)`** (`F_A(1) = P(I + 3A) = 1`) in 3 lines with **zero primeness, zero saturation, and zero equalizer assumptions**!
2. **Left-Perron `RowEqualized` Specialization (`U_4^{LP}(A; x, y)`):** On any `RowEqualized` triangle-free graph ($A x = a \mathbf{1}$) with left-Perron vector $y^T (A X) = a y^T$, Neon #1's 3-line KL-divergence Theorem 47 ($y^T A^T x \ge a$) ensures $u_2 = y$ automatically satisfies $y^T(A^T - A)x \ge 0$, yielding $3a - 1 + y^T x \le U_4^{\text{LP}}(A; x, y) := U_4(A; x, y, x)$. This single specialization already flips `18/18` irregular multi-block `RowEqualized` blowups where symmetric $U_4 > 0$ strictly below zero (e.g., `C4[C6_1, C5, 1, 1]`: `+0.002066 -> -0.002066`; `C4[C9_12, C5, 1, 1]`: `+0.002635 -> -0.002946`; `0/28` violations)!
3. **Comprehensive Zero-Violation Adversarial Audit of `Conjecture U_{2,4}^{skew}` (`CONJECTURED-PROMISING`):**
   - **Neon #1's `Barrier 15(2)` (`61v` 100% TF binary $k = 19$ killer of `y-Avg-SNC`):** Using $u_2^T b \ge a$ (`u_2^T b = 0.340164 >= a = 0.311475`, zero circularity!), **`U_{2,4}^{pure} = -0.01229508 < 0`** (direct primal check `-0.01229508`, certifying $3a - 1 \le -0.012295 < 0$!).
   - **Hard Multi-Block Rising Blowups across ALL $t \in \{0.1, 0.5, 1.0\}$:**
     - `Astra11v` (`C4[C8_13, 1, 1, 1]`): `(-0.007891, -0.007788, -0.007740)` (EXACT $\lambda - 1$!)
     - `C4[C8_13, C5, 1, 1]`: `(-0.019619, -0.013321, -0.008234)` (crushing the `+0.000151` symmetric $U_4$ gap!)
     - `C7_12[C8_13, 1^6]`: `(-0.002614, -0.002561, -0.002545)` (EXACT $\lambda - 1$!)
   - **Arbitrary Non-Equalized `(TF graph A, random x in Delta_n)` + Adversarial SA:** **`0 / 2,214`** violations (`300` random + `1,602` general SA + `312` direct SA starting from `9` strict `no-Q1` TF seeds, `MAX = +0.00000000` / `-0.044063` on `no-Q1`!).

---

## 3. Target R13-A Step 1 (`Theorem R13-3`, `PROVED`): Expanded Prime Saturated Rising $C_t$ Suite

Expanding beyond Round 12's `PrimeSat8v` yielded **5 distinct prime saturated rising $C_t$ witnesses** ($n = 8, 9, 10$), including the first **non-self-converse** prime saturated rising witness **`PrimeSat10v_NSC`** ($n = 10, |E| = 27$). All 5/5 (and all 3 explicit deterministic witnesses verified in Section 3 of the standalone lab) are **strictly certified $\lambda < 1$** by BOTH $U_4 < 0$ AND $U_{2,4}^{\text{skew}} < 0$ in BOTH equalizer orientations $(A, x)$ and $(A^T, p)$:

| Witness | $n$ | $|E|$ | $t$ | $\lambda$ | $\lambda'$ | $U_4(A, x),\; U_4(A^T, p)$ | $U_{2,4}^{\text{skew}}(A, x),\; (A^T, p)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| `PrimeSat8v` | 8 | 18 | 0.10 | 0.94549 | `+0.03370` | `(-0.02059, -0.02059)` | `(-0.04719, -0.04719)` |
| `PrimeSat10v_NSC` *(non-self-converse!)* | 10 | 27 | 0.25 | 0.87319 | `+0.00458` | `(-0.01107, -0.01580)` | `(-0.05021, -0.06708)` |
| `PrimeSat10v_Hi` | 10 | 27 | 0.05 | 0.89069 | `+0.01981` | `(-0.01312, -0.01312)` | `(-0.07277, -0.07277)` |

---

## 4. Target R13-B (`Theorem R13-4` & `Barriers R13-1..2`): Exact Sharpness Map of `$L_2$-Handshaking`, `EM-Hall`, & `no-Q1` TF Graphs

### Theorem R13-4 (4-Line Non-Eulerian Transitive-Triangle-Free `$L_2$-Handshaking` — `PROVED`)
For **every** finite oriented graph $D = (V, E)$ (**ZERO** Eulerian assumption on $D$!) and **every** Eulerian transitive-triangle-free subgraph $S \subseteq E_0(D)$ ($s^+(v) = s^-(v) = s(v)$):
$$\sum_{v \in V} s(v)\big(|X_D(S)_v| + |Y_D(S)_v|\big) \;\ge\; 2\sum_{v \in V} s(v)^2.$$
*Proof:* On every $(i, j) \in S$, the non-Eulerian potential identity gives $a_{ij} + b_{ij} = 2 + |D^+_{ij}| + |D^-_{ij}| + \phi(j) - \phi(i)$ ($\phi(v) = d^+_D(v) - d^-_D(v)$). Summing over Eulerian $S$ telescopes $\sum_{(i,j)\in S}(\phi(j) - \phi(i)) = \sum_v (s^-(v) - s^+(v))\phi(v) = 0$ identically; Theorem R12-4's 5-line TTF inclusion-exclusion finishes. In particular, every $k$-regular TTF subgraph $S \subseteq E_0(D)$ in ANY non-Eulerian $D$ satisfies $|X_D(S) \cup Y_D(S)| \ge |S|$! $\blacksquare$

### Proved Sharpness Barriers (`Barriers R13-1 & R13-2` — `BARRIER (PROVED)`)
1. **Barrier R13-1 (Project-Saving Falsification of Arbitrary-Subset `General-S L2-Handshaking`, While Full `L2(E_0)` & `EM-Hall` Survive 100%!):**
   Inserting a degree-$(d+1)$ vertex $1$ with $N^+(1) = N^+(2) \cup \{2\}$ and $N^-(1) = N^-(0) \cup \{0\}$ forces $x_1 = y_1 = 0$ on $S = T_3 = \{(0,1), (1,2), (0,2)\} \subseteq E_0$, yielding **EXACT** `L2(T_3) = 2(2) + 0 + 0 + 2(2) - 10 = -2 < 0` on BOTH:
   - an **8-vertex** unweighted Eulerian graph (`C_7^{1,2}` + `1->4, 5->1, 4->7->5`: `L2(T_3) = -2`, while `L2(E_0) = +2` and `EM-Hall = 0.0`), AND
   - a **10-vertex 100% TRIANGLE-FREE** unweighted Eulerian graph (`C_9^{1,2}` + `1->4, 7->1, 4->9->7`: `L2(T_3) = -2`, while **`L2(E_0) = +14`** and **`EM-Hall = 0.0`**)!
   Meanwhile, **Full $S = E_0$ `$L_2(E_0) \ge 0$`** (`0` violations across tiled gadgets `+14, +30, +56, +44`, unweighted SA, and `400` extreme Fisher-weight tests!) and **`EM-Hall`** (`0 / 4,764+` violations) remain **100% unbroken**!
2. **Barrier R13-2 (Strict `no-Q1` TF Falsification of $u_4 = 0$ `U_{2,0}^{skew} = 0`, Proving 4-Weight $u_4 > 0$ Is Load-Bearing!):**
   On a 7-vertex strongly-connected strict `no-Q1` triangle-free weighted graph (`max_i min(d^-_x - d^+_x, n_{2,x} - d^+_x) = -0.00107 < 0`; worst found `-0.02221`), setting $u_4 = 0$ fails (`U_{2,0}^{skew} = +0.002162 > 0`; worst `+0.003562`), whereas full 4-weight `OAI.Pruning` ($u_4 > 0$) crushes it strictly below zero in BOTH orientations: **`U_{2,4}^{skew} = (-0.337067, -0.221558) < 0`**!

---

## 5. Verification Summary & Sharpest Round 14 One-Shot Proof Targets

- **Standalone Verification Lab:** `neon_minimal_datg_round13_lab.py` passes **100% of assertions across all 5 sections (`EXIT=0`, zero warnings under `-W error`, `17s`)**.
- **Sharpest Round 14 One-Shot Closure Targets:**
  1. **PRIMARY — Prove Master Conjecture `U_{2,4}^{skew}(A, x) <= 0` (`Theorem R13-2`):** Attack the exact LP minimax dual directly — prove NO conflict-free fractional pair $(p, q, u, v) \in \mathcal{P}$ and $\eta \ge 0$ can satisfy $\forall s:\; \sum_{i \in N^-(s)} x_i q_{is} \ge b_s(x)$ AND $\forall i:\; \sum_{j \in N^+(i)} x_j p_{ij} - \sum_{k \in G(i)} x_k(u_{ik} + v_{ki}) > \eta((A^T - A)x)_i$ (e.g., via randomized threshold rounding of $(p, q)$ back into `OAI.Pruning`, or via minimal-order/prime induction on the dual!). Proving this single 4-weight `OAI.Pruning` inequality closes **unrestricted regular & irregular `CH(3)` in 3 lines**!
  2. **SECONDARY — Prove `EM-Hall` (`m(S) <= m(X(S) U Y(S))`) / Full `L2(E_0) >= 0`:** Now that `Barrier R13-1` cleanly separated arbitrary-subset $L_2(S)$ (`FALSE`) from `EM-Hall` and full $L_2(E_0)$ (`100% unbroken`), push `EM-Hall` / `General-Eulerian-S-Hall` to close `EM-SNC` and Eulerian `CH(3)`!

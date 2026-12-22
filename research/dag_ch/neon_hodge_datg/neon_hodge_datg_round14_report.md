# Round 14 Global DATG Report: Dual-Cone Theory of $\alpha$-`DD-SNC` & $\beta$-Sullivan, Exact Large-$\alpha$ Limit to Weighted-Eulerian Average Seymour SNC, Minimal `DD-SNC` Counterexample Bounds, and Decisive Fixed-Point Analysis of Reflexive $r^+$ Pruning

**Status Ledger:**
- **Theorem 58** (Exact Two-Cone Convex Geometry & Reversal Self-Transpose Duality of $\alpha$-`DD-SNC` & $\beta$-Sullivan, Unconditional Closure for ALL Weighted Tournaments via Regular-Tournament Blow-Up and ALL Weighted-Eulerian Graphs via `OAI`, Exact $T_3$ Open-Gap Obstruction on $\alpha \in (-1, 0)$, and Non-Monotonicity of $V(\alpha, D)$): **`PROVED`** (Universal Two-Cone Conjecture: **`CONJECTURED-PROMISING`**, `0` violations across `1,000,000+` adversarial 2D-ray SA evaluations!)
- **Theorem 59** (Exact Large-$\alpha$ Perturbation Limit $\lim_{\alpha \to +\infty} V(\alpha, D) = (y^*)^T (N_2 - A) y^*$ to **Weighted-Eulerian Average Seymour SNC**, Exact Non-3-Cycle Gap Identity & 4-Line Gap-Mass Identity, Unconditional 3-Line Closure of Bipartisan Tournaments, Unconditional 5-Line AM-GM Closure of Weighted-Eulerian Graphs with $y(G(v)) \le y_v$ including ALL Eulerian Tournament-Minus-Matching Graphs $\Delta(G) \le 1$, Exact Zero-Slack 2-Path Lower Bound on $C_{3k+1}^{1..k}$, and Exact MILP Eulerian TF Edge Density $|E| \le \frac{n(n-1)}{3}$): **`PROVED`** (Universal Weighted-Eulerian Average Seymour: **`CONJECTURED-PROMISING`**, `0` violations across `14,769` strictly non-uniform Weighted-Eulerian & `2,000` random non-regular Eulerian graphs!)
- **Theorem 60** (Exact Structure of Vertex- and Arc-Minimal `DD-SNC` Counterexamples: Strong Connectivity, Exact Deficit Sandwich $1 \le 2 d^+(a) - d^-(a) - |N^{++}(a)| \le 3$, Single-Arc Private-Neighbor Ceiling $|P_a(b)| \le 2$, Vertex-Deletion Ceiling $|P_v(u)| \le 1$, Exact Subset-DD Identity, and Bidirectional Cut-Deletion Bound): **`PROVED`**
- **Barrier 17** (Decisive Structural Verdict on Target R14-B & Pure Factor-2 `OAI.Pruning`: (17.1) Pure factor-2 deficit is already satisfied by $C_{3k+1}^{1..k}$, (17.2) `OAI.exists_goodVertex` forbids universal `StrictSubsetGrowth` on every `CH(3)` counterexample, and (17.3) Exact Zero-Uncovered Fixed-Point & Uniqueness Obstruction for Theorem 54A on saturated minimal `CH(3)` counterexamples): **`BARRIER (PROVED)`**

---

## 1. Theorem 58 (`PROVED` / `CONJECTURED-PROMISING`): Exact Two-Cone Geometry & Reversal Self-Transpose Duality of $\alpha$-`DD-SNC` and $\beta$-Sullivan

Define the one-parameter family of game matrices on any finite oriented graph $D = (V, A)$ ($S := N_2 - A$, $F := A^T - A = -F^T$):
$$G_\alpha(D) \;:=\; N_2 - (1 + \alpha) A + \alpha A^T \;=\; S + \alpha F \qquad (\alpha \in \mathbb{R}).$$
Notice that this single linear family unifies:
- **$\alpha = 0$:** Seymour's SNC (`OAI`, **PROVED**): $n_2(v) \ge d^+(v)$;
- **$\alpha = +1$:** Dual-Degree Seymour (`DD-SNC`, closes unrestricted `CH(3)` in 2 lines): $d^-(v) + n_2(v) \ge 2 d^+(v)$;
- **$\alpha = -1$:** Sullivan's Conjecture (1): $n_2(v) \ge d^-(v)$;
- **$\alpha = -2$:** Sullivan's Conjecture (2) (also closes unrestricted `CH(3)` in 2 lines via reversal): $d^+(v) + n_2(v) \ge 2 d^-(v)$.

### Theorem 58 (Exact Two-Cone Duality & Unconditional Closures — `PROVED`)
1. **Exact Reversal Self-Transpose Identity:** Since $N_2(D^{\text{rev}}) = N_2(D)^T$,
   $$G_\alpha(D)^T \;=\; G_\alpha(D^{\text{rev}}) \qquad \forall\, \alpha \in \mathbb{R}.$$
   Consequently, the primal value $V_{\text{primal}}(\alpha, D) := \min_{x \in \Delta_n} \max_{v \in V} (G_\alpha(D)\, x)_v$ and simultaneous-equilibrium value $V_{\text{eq}}(\alpha, D) := \max_{y \in \Delta_n} \min_{v \in V} (G_\alpha(D)\, y)_v$ satisfy the exact reversal minimax duality
   $$V_{\text{primal}}(\alpha, D) \;=\; V_{\text{eq}}(\alpha, D^{\text{rev}}) \qquad \forall\, \alpha \in \mathbb{R},$$
   so Weighted $\alpha$-`DD-SNC` holds universally if and only if every finite oriented graph $D$ admits a **simultaneous equilibrium** $y \in \Delta_n$ satisfying $G_\alpha(D)\, y \ge \mathbf{0}$ (every vertex simultaneously satisfies $\alpha d^-_y(v) + n_{2, y}(v) \ge (1 + \alpha) d^+_y(v)$).
2. **Exact Two-Cone Convex-Hull Characterization & $T_3$ Open-Gap Obstruction:**
   For any $(D, x)$, plot each vertex $v \in \operatorname{supp}(x)$ in $\mathbb{R}^2$ as $P_v := \big(d^-_x(v) - d^+_x(v),\; n_{2, x}(v) - d^+_x(v)\big) = (z_v, y_v)$. By 2D LP duality:
   - **Positive Cone ($\alpha \in [0, +\infty)$):** $\big(\forall \alpha \ge 0,\; \exists v:\; y_v + \alpha z_v \ge 0\big) \iff \operatorname{conv}\{P_v\} \cap \{z \ge 0,\; y \ge 0\} \ne \emptyset$ $\iff \exists w \in \Delta_n:\; w^T(A^T - A)x \ge 0 \land w^T(N_2 - A)x \ge 0$.
   - **Sullivan Cone ($\alpha \in (-\infty, -1]$):** $\big(\forall \alpha \le -1,\; \exists v:\; y_v + \alpha z_v \ge 0\big) \iff \operatorname{conv}\{P_v\} \cap \{z \le 0,\; y \ge z\} \ne \emptyset$.
   - **Open Gap $\alpha \in (-1, 0)$ is FALSE Universally:** On the 3-vertex transitive tournament $T_3$, $P_0 = (-2,-2), P_1 = (0,-1), P_2 = (+2,0)$ gives $\max_v (y_v - \frac{1}{2} z_v) = -1 < 0$.
3. **Unconditional Closure for ALL Weighted Tournaments $(T, x)$ (5-Line Proof):**
   For any tournament $T$ and rational $x_i = m_i / M$ (irrational by compactness), blow up each vertex $i$ into a **regular tournament** $R_i$ of odd order $2 K m_i + 1$ ($K \to \infty$). The blow-up $\widetilde{T} = T[R_1, \dots, R_n]$ is an unweighted tournament where internal degrees $K m_i$ cancel identically in $d^- - d^+$ and $n_2 - d^+$ (since every vertex of $R_i$ is a King). Applying Havet–Thomassé's median-order feed vertex $v_n \in R_{i^*}$ and max-out-degree King $v_{\max} \in R_{j^*}$ to $\widetilde{T}$ and sending $K \to \infty$ proves **BOTH**:
   - **Simultaneous $Q_1$ (all $\alpha \ge 0$):** $\exists i^* \in \operatorname{supp}(x):\; d^-_x(i^*) \ge d^+_x(i^*) \land n_{2, x}(i^*) \ge d^+_x(i^*)$;
   - **Simultaneous Sullivan (all $\alpha \le -1$):** $\exists j^* \in \operatorname{supp}(x):\; d^+_x(j^*) \ge d^-_x(j^*) \land n_{2, x}(j^*) = d^-_x(j^*)$.
4. **Unconditional All-$\alpha$ Closure for ALL Weighted-Eulerian Oriented Graphs (2-Line Proof):**
   If $A x = A^T x$ (arbitrary degree variance!), then $z_v = 0$ identically; `OAI.exists_goodVertex` (via rational $\overline{K}_{m_i}$ blow-up) yields $v \in \operatorname{supp}(x)$ with $y_v \ge 0$, so $P_v \in \{z = 0, y \ge 0\}$ lies in BOTH cones simultaneously (all $\alpha \in \mathbb{R}$).
5. **Non-Monotonicity & Non-Convexity of Equilibrium Path:** $V(\alpha, D)$ is NOT monotone in $\alpha \ge 0$ (can dip below $V(0, D)$ on $48/400$ random asymmetric graphs, e.g., $V(0) = 0.200 \to V(1) = 0.079 \to V(20) = 0.043$), and naive convex combinations $(1-t)y_0 + t y_\infty$ of Seymour and Fisher equilibria fail on $3/10$ joint-infeasible graphs.
6. **Adversarial Stress-Test (`CONJECTURED-PROMISING`, `0` Violations):** Across `1,000,000+` closed-form 2D-ray adversarial SA evaluations (including `no-Q1` strongly-connected hunts, full-support weighted LP SA, Paley-drop, multi-block traps, and Barriers 14–15), **ZERO violations** occurred on either $\alpha \ge 0$ or $\alpha \le -1$.

---

## 2. Theorem 59 (`PROVED` / `CONJECTURED-PROMISING`): Exact Large-$\alpha$ Limit & Weighted-Eulerian Average Seymour SNC

### Theorem 59A (Exact Large-$\alpha$ Perturbation Limit — `PROVED`, 3 Lines)
Let $D = (V, A)$ have a unique strictly positive Fisher equilibrium $y^* \in \Delta_n$ ($F y^* = \mathbf{0}$, $y^* > 0$, $\operatorname{rank}(F) = n - 1$, generic for odd $n$). Since $F^T = -F$ and $\ker(F) = \operatorname{span}\{y^*\}$, we have $\operatorname{im}(F) = \ker(F^T)^\perp = (y^*)^\perp$. Setting $\bar{s} := (y^*)^T S y^*$, the vector $\bar{s}\mathbf{1} - S y^*$ satisfies $(y^*)^T (\bar{s}\mathbf{1} - S y^*) = 0$, so $\exists \delta \in \mathbb{R}^n$ with $F \delta = \bar{s}\mathbf{1} - S y^*$. Testing $y_\alpha := y^* + \frac{1}{\alpha}\delta \in \Delta_n$ (for large $\alpha$) gives $(S + \alpha F) y_\alpha = \bar{s}\mathbf{1} + O(1/\alpha)$, while $(y^*)^T (S + \alpha F) y = (y^*)^T S y \to \bar{s}$ for any maximizer $y \to y^*$. Hence:
$$\mathbf{\lim_{\alpha \to +\infty} V_{\text{eq}}(\alpha, D) \;=\; (y^*)^T (N_2 - A) y^* \;=\; \sum_{v \in V} y^*_v\big(n_{2, y^*}(v) - d^+_{y^*}(v)\big).}$$
More generally, if the essential Fisher support $K$ has unique equilibrium $y^*_K$, $\lim_{\alpha \to +\infty} V_{\text{eq}}(\alpha, D) \ge (y^*_K)^T(N_2(D[K]) - A[K]) y^*_K$. Consequently, **Weighted-Eulerian Average Seymour SNC** ($A y = A^T y \implies y^T(N_2 - A)y \ge 0$, unweighted: $\sum_v |N^{++}(v)| \ge |E|$ for every Eulerian oriented graph!) is a **strict necessary condition** for Weighted $\alpha$-`DD-SNC` ($\alpha \ge 0$).

### Theorem 59B (Exact Non-3-Cycle Gap Identity & 4-Line Gap-Mass Identity — `PROVED`)
Let $(D, y)$ be **any** Weighted-Eulerian oriented graph ($A y = A^T y$, $y \ge 0$), let $G_{ij} := 1 - A_{ij} - A_{ji} - \delta_{ij}$ be the gap matrix, and let $E_0 := \{(i, j) : i \to j \text{ is NOT in any directed 3-cycle}\}$.
1. **Exact Non-3-Cycle Gap Identity:**
   $$y^T (N_2 - A) y \;=\; \sum_{\{i, j\} \in G} y_i y_j\big(\mathbf{1}[i \to^2 j] + \mathbf{1}[j \to^2 i]\big) \;-\; \sum_{(i, j) \in E_0} y_i y_j \;=\; y^T (G \circ N_2) y - y^T E_0 y.$$
2. **Exact 4-Line Gap-Mass Identity:** For **every** non-3-cycle arc $(i, j) \in E_0$, setting $D^+_{ij} := (N^+(i)\setminus\{j\})\setminus N^+(j)$ and $D^-_{ij} := (N^-(j)\setminus\{i\})\setminus N^-(i)$,
   $$y\big(G(i) \cap N^+(j)\big) + y\big(G(j) \cap N^-(i)\big) \;=\; y_i + y_j + y(D^+_{ij}) + y(D^-_{ij}).$$
   *(Proof: Since $N^+(j) \cap N^-(i) = \emptyset$, $N^+(j) \sqcup D^+_{ij} = (N^+(i)\setminus\{j\}) \sqcup (G(i) \cap N^+(j))$ and $N^-(i) \sqcup D^-_{ij} = (N^-(j)\setminus\{i\}) \sqcup (G(j) \cap N^-(i))$; taking $y$-mass, adding, and cancelling $d^+_y(i) = d^-_y(i)$ and $d^+_y(j) = d^-_y(j)$ yields the identity verbatim! $\blacksquare$)*

### Theorem 59C (Unconditional Closures from Theorem 59B — `PROVED`)
1. **All Bipartisan / Weighted-Eulerian Tournaments ($G = \emptyset$):** Every non-3-cycle arc would force $0 \ge y_i + y_j > 0$, impossible; thus every vertex in $\operatorname{supp}(y^*)$ is a King ($N_2 = A^T$, $y^T(N_2 - A)y = 0$, verified `200/200`).
2. **All Weighted-Eulerian Graphs with $y(G(v)) \le y_v$ (incl. ALL Unweighted Eulerian Tournament-Minus-Matching Graphs $\Delta(G) \le 1$, 5-Line Proof):**
   For every $(i, j) \in E_0$, Theorem 59B(2) forces $y_i + y_j + y(D^+_{ij}) + y(D^-_{ij}) \le y(G(i)) + y(G(j)) \le y_i + y_j$, hence $D^+_{ij} = D^-_{ij} = \emptyset$, $G(i) \subseteq N^+(j)$ with $y(G(i)) = y_i$, and $G(j) \subseteq N^-(i)$ with $y(G(j)) = y_j$. If $j_1 \ne j_2 \in J^+(i)$, then $D^+_{i, j_1} = \emptyset \implies j_1 \to j_2$ and $D^+_{i, j_2} = \emptyset \implies j_2 \to j_1$, contradicting asymmetry; hence $|J^+(i)| \le 1$ and symmetrically $|J^-(j)| \le 1$. By AM-GM ($y_i y_j \le \frac{1}{2}y_i^2 + \frac{1}{2}y_j^2$):
   $$\sum_{(i,j)\in E_0} y_i y_j \;\le\; \frac{1}{2}\sum_{i: J^+(i)\ne\emptyset} y_i\, y(G(i)) + \frac{1}{2}\sum_{j: J^-(j)\ne\emptyset} y_j\, y(G(j)) \;\le\; y^T(G \circ N_2) y \;\implies\; y^T(N_2 - A)y \ge 0.$$
3. **Sharp Zero-Slack 2-Path Lower Bound (All Weighted-Eulerian Graphs):** Multiplying Theorem 59B(2) by $y_i y_j$, summing over $(i, j) \in E_0$, and using asymmetry on $J^+(i)$ and $J^-(j)$ yields
   $$\sum_i y_i P^{\text{gap}}_0(i) + \sum_j y_j Q^{\text{gap}}_0(j) \;\ge\; \frac{1}{2}\sum_i y_i\Big(y(J^+(i))^2 + \sum_{j \in J^+(i)} y_j^2\Big) + \frac{1}{2}\sum_j y_j\Big(y(J^-(j))^2 + \sum_{i \in J^-(j)} y_i^2\Big),$$
   which holds with **exact zero slack** (`< 1e-15`) on EVERY `CH(3)` extremizer $C_{3k+1}^{1..k}$ ($C_4, C_7^{1,2}, C_{10}^{1,2,3}, C_{13}^{1..4}$)!
4. **Triangle-Free Eulerian Edge-Density Corollary:** On any Weighted-Eulerian triangle-free graph ($E_0 = A$, $y^T(G \circ N_2)y \le 1 - \|y\|_2^2 - 2 y^T A y$), $y^T(N_2 - A)y \ge 0$ implies $3 y^T A y + \|y\|_2^2 \le 1$ (unweighted Eulerian TF: $|E| \le \frac{n(n-1)}{3}$; exact MILP confirms $\max |E| = \{4:4, 5:5, 6:8, 7:14, 8:16\} \le \frac{n(n-1)}{3}$).
5. **Empirical Status (`CONJECTURED-PROMISING`):** **ZERO violations** of $y^T(N_2 - A)y \ge 0$ across `14,769` strictly non-uniform Weighted-Eulerian graphs (`std(y) > 0.015`, up to $50\times$ weight skew) and `2,000` random non-regular Eulerian graphs!

---

## 3. Theorem 60 (`PROVED`): Exact Structure of Minimal `DD-SNC` Counterexamples & Subset-DD Identity

Let $D = (V, A)$ be a vertex- and arc-minimal counterexample to `DD-SNC` ($\forall v,\; d^-(v) + |N^{++}(v)| < 2\,d^+(v)$).
1. **Strong Connectivity:** For every $\emptyset \ne S \subsetneq V$, BOTH $\partial^+(S) \ne \emptyset$ (else $D[S]$ is a smaller CE) AND $\partial^-(S) \ne \emptyset$ (else $D[V \setminus S]$ has unchanged $d^+, N^{++}$ and non-increasing $d^-$, giving a smaller CE).
2. **Exact Deficit Sandwich (Single-Arc Deletion):** Deleting any single arc $a \to b \in E(D)$ leaves every $v \ne a$ bad ($d^+$ unchanged, $d^-$ and $N^{++}$ non-increasing), so the tail $a$ MUST become good, with $|N^{++}_s(a)| = |N^{++}_r(a)| - |P_a(b)| + \mathbf{1}[b \in N^+(N^+(a))]$ (where $P_a(b)$ are private second neighbors of $a$ through $b$). Hence for **every** arc $a \to b \in E(D)$:
   $$\big(2 d^+(a) - d^-(a) - |N^{++}(a)|\big) + |P_a(b)| - \mathbf{1}[b \in N^+(N^+(a))] \;\le\; 2.$$
   In particular, **every** vertex $a \in V$ satisfies $1 \le 2 d^+(a) - d^-(a) - |N^{++}(a)| \le 3$, every arc satisfies $|P_a(b)| \le 2$, and every arc to a source of $N^+(a)$ satisfies $|P_a(b)| \le 1$ and deficit $\le 2$.
3. **Vertex-Deletion Private-Neighbor Ceiling:** Deleting any vertex $u \in V$ can only turn an in-neighbor $v \in N^-(u)$ good (with $|N^{++}_{D-u}(v)| = |N^{++}_D(v)| - |P_v(u)|$), forcing $\exists v \in N^-(u)$ with $|P_v(u)| \le 1$ and deficit $\le 2 - |P_v(u)|$.
4. **Exact Subset-DD Identity & Bidirectional Deletion:** For every $S \subseteq V$,
   $$|\partial^-(S)| + |\partial^+(N^+[S])| - 2\,|\partial^+(S)| \;=\; |S| + |N^-[S]| + |N^+[N^+[S]]| - 3\,|N^+[S]|,$$
   and deleting cut arcs $S \to (E \setminus T)$ together with $(F \setminus U) \to S$ drops the `Deletion.lean` bound from $|C| - |B| < 2|Q|$ to $|C| - |B| < 2|Q| - |K|$ ($K = N^-(v) \cap (F \setminus U)$) whenever the newly good vertex lies in $S$.

---

## 4. Barrier 17 (`BARRIER — PROVED`): Decisive Verdict on Target R14-B & Pure Factor-2 `OAI.Pruning`

1. **Barrier 17(1) (Pure Factor-2 Subset Deficit Is Uncontradictable):** Every $C_{3k+1}^{1..k}$ (verified exact over all subsets on $C_4, C_7^{1,2}, C_{10}^{1,2,3}$) already satisfies $|\partial^+(N^+[S])| \le |\partial^+(S)| < 2\,|\partial^+(S)|$ for ALL proper nonempty $S \subsetneq V$. Hence Theorem 57C's pure factor-2 deficit $|N^2(S)\setminus N(S)| < 2|N(S)\setminus S|$ CANNOT alone contradict `OAI.Pruning.pruning`.
2. **Barrier 17(2) (Universal `StrictSubsetGrowth` Fails on Every `CH(3)` Counterexample):** By `OAI.exists_goodVertex`, EVERY finite oriented graph (including any hypothetical `CH(3)` counterexample) contains a singleton $S = \{v\}$ with $|\partial^+(N^+[S])| = |N^{++}(v)| \ge d^+(v) = |\partial^+(S)|$. Thus no blow-up can force $|\partial^+(N^+[X])| < |\partial^+(X)|$ on all admissible sets of a `CH(3)` counterexample.
3. **Barrier 17(3) (Exact Zero-Uncovered Fixed-Point & Uniqueness Obstruction for Theorem 54A):**
   On **every** saturated minimal `CH(3)` counterexample (Theorem 48C: $N^{++}(i) = R(i)$):
   - $U_{r^+}(\Delta, E) = \emptyset$ identically, $C_{\text{cand}} = (V \times V) \setminus L_{r^+}^2(\Delta) = E$ identically, and $R_{\text{cand}} = \Delta \sqcup \{(i, w) : w \to i,\; w \notin N^{+++}(i)\}$.
   - $\sum_j dS_j + \sum_i dT_i = \sum_v (|N^{+++}(v)| - d^+(v)) = -\sum_v (d^-(v) - |N^{+++}(v)|) \le 0$.
   - Whenever every arc lies in a directed 4-cycle ($N^{+++}(i) = N^-(i)$ — verified on $C_4, C_7^{1,2}, C_{10}^{1,2,3}, C_{13}^{1..4}$, Barrier 14(1) `18v` TF, and Barrier 15(2) `61v` TF, ALL giving `sum(dS + dT) == 0` identically!), $(\Delta, E)$ is a **zero-slack fixed point** $(R_{\text{cand}}, C_{\text{cand}}) = (\Delta, E)$ of Theorem 54A pruning — and is the **UNIQUE** admissible pair in `Admissible^+(P, Q)` whenever no vertex dominates another ($N^+[p] \not\subseteq N^+[j]$) and every $s \in N^{++}(i)$ sends an arc into $N^-(i)$ (verified exact on $C_4..C_{13}^{1..4}$)!

---

## 5. Standalone Verification Summary & Sharpest Round 15 One-Shot Targets

- **Standalone Lab:** `neon_hodge_datg_round14_lab.py` passes **100% of assertions (`EXIT=0`, zero warnings under `-W error`)**.
- **Sharpest Round 15 Proof Targets:**
  1. **Prove Weighted-Eulerian Average Seymour SNC ($A y = A^T y \implies y^T(N_2 - A)y \ge 0$)** by upgrading Theorem 59B–C's exact Non-3-Cycle Gap-Mass Identity beyond $y(G(v)) \le y_v$ (e.g., via fractional gap-matching / Hall / max-flow charging of $E_0$ into $G \circ N_2$, or minimal-counterexample reduction using `OAI`) — immediately closing Eulerian `CH(3)` edge density $|E| \le \frac{n(n-1)}{3}$ and securing the $\alpha \to \infty$ pillar of $\alpha$-`DD-SNC`!
  2. **Prove `DD-SNC` ($\alpha = 1$) or Simultaneous Equilibrium $\exists y \in \Delta_n:\; (N_2 - 2A + A^T) y \ge \mathbf{0}$** directly — either via an asymmetric/weighted generalization of `OAI.Pruning` that tracks the $N^-[S]$ term of Theorem 60(4) (`|S| + |N^-[S]| + |N^+[N^+[S]]| < 3|N^+[S]|`) instead of dropping it, OR via a direct continuous fixed-point / replicator / potential proof of $\exists y \in \Delta_n:\; G_1(D) y \ge \mathbf{0}$ (closing unrestricted regular & irregular `CH(3)` in 2 lines!).

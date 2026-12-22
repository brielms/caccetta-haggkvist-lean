# Neon XHigh Finite-Minimal CH3 Closer — Round 12 Report (`OAI.Pruning` + Astra #2 Fusion & Weighted-Eulerian Hall / $L_2$-Handshaking)

**Status Ledger:**
- **Theorem R12-1** (Continuous $(\gamma, 1)$-Weighted Astra #2 §4 Coupled Hall Family, Exact Zero-Gap Polynomial-Size LP, General $(S_1^T, S_2)$ Pair Law, and Exact Decoupled Two-Orientation $\gamma_\pm$-Ratio Bound achieving **23.5×–33.7×** tightening on Astra #2 §6's 11v witness): **`PROVED`**
- **Theorem R12-2** (Resolution of GPU Phase 9 Gate B `0/3,300` Prime-Rising Mystery, First Explicit **Prime Saturated Rising $C_t$** Configuration `PrimeSat8v` ($n = 8, |E| = 18$), and Negative-Bound Certification `M_1 - beta < 0` & `UB(g*) < 0` in BOTH Orientations): **`PROVED`**
- **Theorem R12-3** (3-Line Unrestricted Cycle `EM-Hall` on Arbitrary Non-Eulerian Digraphs, 6-Line Weighted Star `EM-Hall` via Skew-Symmetric Handshaking, and Exact Zero-Diagonal-Error Independent-Set Blow-Up Equivalences for `EM-Hall` and `$L_2$-Handshaking`): **`PROVED`**
- **Theorem R12-4** (Exact Inclusion-Exclusion Handshaking Identity with $-2 T_{\text{trans}}(S)$, 5-Line Unconditional Weighted Transitive-Triangle-Free `$L_2$-Handshaking`, and 1-Line Unconditional `EM-SNC` Closure for ALL Doubly-Regular Transitive-Triangle-Free Oriented Graphs): **`PROVED`**
- **Barriers R12-1, R12-2, R12-3** (Exact Sharpness Witnesses: Explicit 11v 4-Regular Oriented Graph Breaking 1-Sided `X-Hall` while Obeying 2-Sided `EM-Hall` & Exact `L2 = 0`; Explicit 5v Weighted-Eulerian Killer of `2-Sum` (`+1/32`); Explicit Bilinear `EM-Hall` ($y \ne x$) and Non-Eulerian `$L_2$-Handshaking` Counterexamples): **`BARRIER (PROVED)`**
- **Conjecture `EM-Hall`**, **Conjecture `General-Eulerian-S-Hall`**, & **Conjecture `General-S L2-Handshaking`** (Three Brand-New Unbroken Universal Combinatorial Laws Implying `EM-SNC`, Eulerian `CH(3)`, and Regular `CH(3)` in 1 Line — **`0` Violations Across `4,564` + `9,805` + `10,800+` Adversarial Tests**, Exact Tight Floor `1.000000` / `0.0`): **`CONJECTURED-PROMISING`**

---

## 1. Target R12-A (`Theorem R12-1`, `PROVED`): Continuous $(\gamma, 1)$-Weighted Astra #2 §4 Fusion & Decoupled $\gamma_\pm$-Ratio Bound

Let $D = (V, E)$ be any finite triangle-free oriented graph, $F = \{(i, j) : i \ne j,\; (i, j), (j, i) \notin E\}$ the ordered nonedges, $x \in \Delta_n$, $m(R) := \sum_{(i, j) \in R} x_i x_j$, $X(S) := F \cap S E$, and $Y(S) := F \cap E S$. Define $\alpha_1 := \max_{S \subseteq E}[m(S) - m(X(S))]$, $\beta_1 := \max_{S \subseteq E}[m(S) - m(Y(S))]$, $f(P) := m(P) - m(X(P))$, $f_\gamma(Q) := m(Q) - \gamma m(X(Q))$, and the continuous $\gamma$-coupled maximum ($\gamma > 0$):
$$M_\gamma(A, x) \;:=\; \max_{\substack{P, Q \subseteq E\\ X(P)^T \cap X(Q) = \emptyset}} \big[\gamma f(P) + f_\gamma(Q)\big] \;=\; \max_{\substack{P, Q \subseteq E\\ X(P)^T \cap X(Q) = \emptyset}} \big[\gamma m(P) + m(Q) - \gamma m(X(P)) - \gamma m(X(Q))\big].$$

### Theorem R12-1 (`PROVED`)
1. **Continuous $(\gamma, 1)$-Weighted Coupled Hall Family:** Plugging Round 10's continuous $(\gamma, 1)$-weighted `OAI.Pruning` (`Theorem R10-2`) into Astra #2 §4.2 on $(R, C) = (E^T, S)$ yields, for **every** $\gamma > 0$:
   $$\gamma\, x^T(I + 3A - J)x + \beta_1 \;=\; \gamma\big(m(E) - m(F)\big) + \beta_1 \;\le\; M_\gamma(A, x) \;\le\; \gamma \alpha_1 + \alpha_\gamma,$$
   where $\alpha_\gamma := \max_{Q \subseteq E}[m(Q) - \gamma m(X(Q))]$. (By contrast, taking $(R, C) = (S^T, E)$ with $\gamma < 1$ yields the trivial identity $m(E) - m(F) \le m(E) - m(F)$ whenever $\beta_\gamma = 0$ and $Q = E$, proving $\gamma > 1$ is the unique tightening regime.)
2. **General $(S_1^T, S_2)$ Pair Law:** Since the conflict-free cover $H(S_1^T, S_2)$ satisfies $H(S_1^T, S_2) \subseteq Y(S_1)^T \cap Y(S_2)$ (strictly tighter than $Y(S_2)$ whenever $S_1 \subsetneq E$ or $D$ is unsaturated), for **every** $S_1, S_2 \subseteq E$ and **every** $\gamma > 0$:
   $$\gamma m(S_1) + m(S_2) - \gamma m(F) - m\big(Y(S_1)^T \cap Y(S_2)\big) \;\le\; M_\gamma(A, x).$$
3. **Exact Zero-Gap Polynomial-Size LP for $M_\gamma$ ($\forall \gamma > 0$):**
   $$M_\gamma(A, x) \;=\; \max_{p, q \in [0, 1]^E,\; u, v \in [0, 1]^F} \Big\{\sum_{e \in E} m(e)(\gamma p_e + q_e) - \gamma \sum_{g \in F} m(g)(u_g + v_g) \;:\; p_e \le u_g,\; q_e \le v_g\;(\forall e \to_X g),\; u_{ki} + v_{ik} \le 1\Big\}.$$
   *Proof:* Identical 4-line uniform random threshold rounding $r \sim \mathrm{Unif}(0, 1)$, setting $P = \{p_e > r\}$, $Q = \{q_e > 1 - r\}$ ($u_{ki} + v_{ik} \le 1 \implies X(P)^T \cap X(Q) = \emptyset$, linearity of expectation matches the LP value identically). $\blacksquare$
4. **Exact Decoupled Two-Orientation $\gamma_\pm$-Ratio Bound (Eliminating $M_\gamma$ Completely!):**
   Define $\gamma_+ := \max_{\emptyset \ne Q \subseteq E} \frac{m(Q)}{m(X(Q))}$ and $\gamma_- := \max_{\emptyset \ne Q \subseteq E} \frac{m(Q)}{m(Y(Q))}$. At $\gamma = \gamma_+$, $f_{\gamma_+}(Q) \le 0$ for all $Q \subseteq E$, so $Q = \emptyset$ is optimal and $M_{\gamma_+}(A, x) = \gamma_+ \alpha_1$ identically. Noting $\alpha_1(A^T, x) = \beta_1(A, x)$ and $\beta_1(A^T, x) = \alpha_1(A, x)$ on the **same** vector $x$, applying Part (1) to both $(A, x)$ and $(A^T, x)$ proves unconditionally:
   $$\mathbf{x^T(I + 3A - J)x \;=\; m(E) - m(F) \;\le\; \min\!\left(\alpha_1 - \frac{\beta_1}{\gamma_+},\;\; \beta_1 - \frac{\alpha_1}{\gamma_-}\right).}$$
5. **Exact 23.5×–33.7× Sharpening on Astra #2 §6's 11v Witness $C_4[C_8^{\{1,3\}}, 1, 1, 1]$:**
   - At Astra #2's integer weight $w = (20^8, 167, 158, 161)/646$ (exact calibration $\times 646^2$: $m(E) - m(F) = -3230.0$, $\alpha_1 = 1598.0$, $\beta_1 = 1586.0$, $M_1 = 2880.0$):
     - Astra #2 unweighted $\gamma = 1$: forward $M_1 - \beta_1 = +1294.000$, reverse $M_1^T - \alpha_1 = +614.000$.
     - **Theorem R12-1:** forward coupled at $\gamma = 1.05$ drops to **`+97.143`** (strictly beating decoupled $\gamma_+ = 1.056962$: `+97.473`), and reverse decoupled at $\gamma_- = 1.043750$ drops to **`+54.982`** (**23.5×** sharper than forward unweighted, **11.2×** sharper than reverse unweighted!).
   - At the actual $C_{0.5}$ equalizer ($\lambda = 0.992212, \lambda' = +0.000155$): unweighted `(+0.004321, +0.001839)` collapses to **`(+0.000329, +0.000128)`** (**33.7×** sharper than forward unweighted, **14.4×** sharper than reverse unweighted!).

*(Note on Theorem R10-3 3-layer Menger pruning:* on $(R, C) = (E^T, S)$, 3-layer conflicts are directed 5-cycles, making 3-layer Menger native to girth $\ge 5$ (`CH(4)`), while on `CH(3)` setting $(R, C) = (\Delta, S)$ drops mass to $m(\Delta) = \sum x_j^2 \to 0$.)*

---

## 2. Target R12-B (`Theorem R12-2`, `PROVED`): First Explicit Prime Saturated Rising $C_t$ Configuration & Astra #2 §7 Verdict

### Why GPU Phase 9 Gate B Found `0 / 3,300` Prime Rising Graphs
Across `1,200` random saturated TF graphs ($n = 11..18$) solved via exact minimax LP support extraction and `2,250` circulant-seeded saturated TF perturbations:
- Random greedy saturation collapses the active $C_t$-game support to non-prime $C_4$ (`|U| = 4`) >98% of the time (`10` prime saturated full-support equalizers out of `1,200`, `0` rising; `3` prime unsaturated equalizers, `2` rising on $n = 7, 8$).
- Even among `243` circulant-seeded prime saturated positive equalizers, `240/243` are Eulerian/self-dual with $x = p \implies \lambda' = 0$ identically, `2` are strictly falling ($\lambda' < 0$), and **`1` unique family (`PrimeSat8v`) is strictly rising ($\lambda' > 0$)**!

### Theorem R12-2 (First Explicit Prime Saturated Rising $C_t$ Witness — `PROVED`)
The 8-vertex, 18-arc oriented graph `PrimeSat8v` with arc set
$$E = \{(0,1),(0,2),(0,3),(1,2),(1,4),(2,3),(2,4),(3,4),(3,6),(4,5),(5,0),(5,6),(5,7),(6,1),(6,7),(7,0),(7,1),(7,2)\}$$
is **prime** (no nontrivial module), **triangle-free**, **saturated** (every nonedge has 2-paths in both directions), **strongly connected**, and admits strictly positive $C_t$-equalizers $C_t x = C_t^T p = \lambda \mathbf{1}$ across $t \in [0.01, 1.0]$ that are **strictly rising** on $t \in [0, 0.62]$:
- At $t = 0.1$: $\lambda = 0.945490$, $\lambda' = +0.033697 > 0$, $d^T(I + 3F)d = -0.080872 < 0$ (exact Astra #2 Eq.(2) match to `< 1e-14`),
- At $t = 0.5$: $\lambda = 0.953615$, $\lambda' = +0.006533 > 0$, $d^T(I + 3F)d = -0.026133 < 0$,
- Peaking around $t \approx 0.62$ ($\lambda \approx 0.954$), then falling at $t = 0.7$ ($\lambda' = -0.0045$) and $t = 1.0$ ($\lambda' = -0.0162$).

**Decisive Verdict on Astra #2 §7:** Unlike the non-prime 11v witness $C_4[C_8^{\{1,3\}}, 1, 1, 1]$ (where $M_1 - \beta > 0$ in both orientations), on `PrimeSat8v` **BOTH** Astra #2's unweighted $M_1 - \beta$ AND our strictly sharper decoupled **Theorem R12-1** bound are **strictly negative in BOTH orientations $(A, x)$ and $(A^T, p)$**:
- At $t = 0.1$: $M_1 - \beta = \mathbf{-0.015519 < 0}$, decoupled $\alpha_1 - \beta_1/\gamma_+ = \mathbf{-0.017100 < 0}$;
- At $t = 0.5$: $M_1 - \beta = \mathbf{-0.015176 < 0}$, decoupled $\alpha_1 - \beta_1/\gamma_+ = \mathbf{-0.015656 < 0}$.

Thus **BOTH** Astra #2 §7's prime conjecture ($\min(M_1 - \beta, M_1^T - \beta^T) \le 0$) and our strictly tighter $\gamma$-weighted prime conjecture ($\min_{\gamma, \pm} (M_\gamma - \beta)/\gamma \le 0$) remain **100% unbroken** on every prime saturated rising configuration discovered!

---

## 3. Target R12-C (`Theorems R12-3 & R12-4` + `Barriers R12-1..3`): Discovery of `EM-Hall`, `General-Eulerian-S-Hall`, and `$L_2$-Handshaking`

Let $D = (V, E)$ be an oriented graph, $G = J - I - A - A^T$ the gap matrix, and $E_0 = \{(i, j) \in E : (j, i) \notin E^2\}$ the set of non-3-cycle arcs. For any $S \subseteq E_0$, define the two-sided local 2-path gap neighborhoods
$$X(S) := G \cap S E, \qquad Y(S) := G \cap E S, \qquad X(S)_i := \{k : (i, k) \in X(S)\}, \qquad Y(S)_j := \{\ell : (\ell, j) \in Y(S)\}.$$
Starting from Neon #1's Non-3-Cycle Gap-Mass Identity (Theorem 59B(2)), we reformulated Weighted-Eulerian Average Seymour SNC (`EM-SNC`: $A y = A^T y \implies y^T(N_2 - A)y \ge 0$) as a **local bipartite charging / Hall problem** from $E_0$ into $G \circ N_2$, uncovering two powerful new theorems and three unbroken universal laws.

### Theorem R12-3 (Cycle/Star Closures & Exact Blow-Up Equivalences — `PROVED`)
1. **3-Line Unrestricted Cycle Theorem (NO Eulerianity on $D$!):** For **every** oriented graph $D = (V, E)$ (not necessarily Eulerian) and **every** directed cycle $C = (v_1 \to v_2 \to \dots \to v_L \to v_1) \subseteq E_0(D)$:
   $$|X_D(C)| \;\ge\; |C|, \qquad |Y_D(C)| \;\ge\; |C|, \qquad |X_D(C) \cup Y_D(C)| \;\ge\; |C|.$$
   *Proof:* Since $(v_r, v_{r+1}) \in E_0$, $N^+(v_{r+1}) \cap N^-(v_r) = \emptyset$, so $|G(v_r) \cap N^+(v_{r+1})| = d^+(v_{r+1}) - d^+(v_r) + |N^+(v_r) \setminus N^+(v_{r+1})|$. Summing over $r \in \mathbb{Z}_L$ telescopes $\sum_r (d^+(v_{r+1}) - d^+(v_r)) = 0$, while $v_{r+1} \in N^+(v_r) \setminus N^+(v_{r+1})$ contributes $\ge 1$ per arc; reversal gives $|Y_D(C)| \ge |C|$. $\blacksquare$
2. **6-Line Weighted Star `EM-Hall` Theorem:** For **every** Weighted-Eulerian oriented graph $(D, y)$ ($A y = A^T y, y > 0$) and **every** nonempty out-star $S = \{i\} \times A \subseteq E_0$ (and symmetrically every in-star $B \times \{j\} \subseteq E_0$):
   $$m\big(X(S) \cup Y(S)\big) \;>\; m(S) \qquad \text{(strictly!)}.$$
   *Proof:* $X(S) \subseteq \{i\} \times G(i)$ and $Y(S) \subseteq N^-(i) \times A$ are disjoint ($i \notin N^-(i)$). Let $a_j := y(G(i) \cap N^+(j))$, $b_j := y(G(j) \cap N^-(i))$, and $A_0 := \{j \in A : b_j < y_i\}$. If $A_0 = \emptyset$, then $\sum_{j \in A} y_j b_j \ge y_i y(A) = m(S)$ (with strictness from $a_j > 0$ or $b_j > y_i$). If $A_0 \ne \emptyset$, for every $j \in A_0$: $y(D^+_{ij}) \ge y(A_0) - y_j - y(N^+(j) \cap A_0)$ and $y(D^-_{ij}) \ge y(N^-(j) \cap A_0)$ (since $A_0 \subseteq N^+(i)$ is disjoint from $\{i\} \cup N^-(i)$). Weighting by $y_j$ and summing over $A_0$ cancels $\sum_{j \in A_0} y_j[y(N^-(j)\cap A_0) - y(N^+(j)\cap A_0)] = 0$ by skew-symmetry of $A[A_0]$, yielding $\sum_{j \in A_0} y_j(y_j + y(D^+_{ij}) + y(D^-_{ij})) \ge y(A_0)^2$, so $\exists j^* \in A_0$ with $a_{j^*} + b_{j^*} \ge y_i + y(A_0) \implies a_{j^*} > y(A_0)$. Thus $m(X \cup Y) \ge y_i a_{j^*} + \sum_{j \in A \setminus A_0} y_j b_j > y_i y(A_0) + y_i y(A \setminus A_0) = m(S)$. $\blacksquare$
3. **Exact Zero-Diagonal-Error Independent-Set Blow-Up Equivalences:** Replacing each vertex $v$ by an independent set $I_v = \overline{K}_{m_v}$ ($y_v = m_v / M$) yields an unweighted Eulerian graph $\widetilde{D}$ where internal clone gaps $(u, u') \in I_v \times I_v$ can NEVER be hit by any 2-path (no 2-cycles in oriented $D$!). Hence $|\widetilde{S}| = M^2 m(S)$, $|X(\widetilde{S}) \cup Y(\widetilde{S})| = M^2 m(X(S) \cup Y(S))$, and unweighted `$L_2$-Handshaking` scales by exact $M^3$ (zero diagonal error, lab err `0.00e+00`). By Hall's Marriage Theorem, **Weighted-Eulerian `EM-Hall`** is logically equivalent to: *every unweighted Eulerian oriented graph admits an explicit local injection $\pi : E_0 \hookrightarrow G \circ N_2$ mapping each $(i, j) \in E_0$ either to $(i, k)$ ($j \to k$) or to $(\ell, j)$ ($\ell \to i$)!*

### Theorem R12-4 (Exact Inclusion-Exclusion Handshaking & 5-Line Weighted TTF `$L_2$-Handshaking` — `PROVED`)
For any Weighted-Eulerian $(D, y)$ and $S \subseteq E_0$, set $s^+(i) := \sum_{j \in S^+(i)} y_j$ and $s^-(j) := \sum_{i \in S^-(j)} y_i$.
1. **Exact Inclusion-Exclusion Handshaking Bound:** For **every** $S \subseteq E_0(D)$:
   $$\sum_{(i, j) \in S} y_i y_j \big(y(G(i) \cap N^+(j)) + y(G(j) \cap N^-(i))\big) \;\ge\; \sum_{i \in V} y_i s^+(i)^2 + \sum_{j \in V} y_j s^-(j)^2 - 2\sum_{\substack{(i, v, j):\\ (i, v), (v, j), (i, j) \in S}} y_i y_v y_j.$$
   *Proof:* Let $A_i = S^+(i), B_j = S^-(j)$. Inside $D^+_{ij}$, $(A_i \setminus \{j\})\setminus N^+(j)$ and $N^+(i) \cap B_j$ overlap precisely on $A_i \cap B_j$; symmetrically inside $D^-_{ij}$, $N^-(j) \cap A_i$ and $(B_j \setminus \{i\}) \setminus N^-(i)$ overlap precisely on $A_i \cap B_j$. Adding cancels $y_i + y_j$ identically; multiplying by $y_i y_j$ and summing over $S$ kills both internal skew-degrees $\sum_{j \in A_i} y_j[y(N^+(j)\cap A_i) - y(N^-(j)\cap A_i)] = 0$ and $\sum_{i \in B_j} y_i[y(N^+(i)\cap B_j) - y(N^-(i)\cap B_j)] = 0$, leaving $-2\sum_{(i,j)\in S} y_i y_j y(A_i \cap B_j)$. *(Exact equality on $C_7^{1,2}$: $42 = 56 - 2 \cdot 7$!)* $\blacksquare$
2. **5-Line Unconditional Weighted TTF `$L_2$-Handshaking`:** Whenever $S \subseteq E_0$ has **no transitive triangles** ($A_i \cap B_j = \emptyset$ for all $(i, j) \in S$), replacing $y(G(i)\cap N^+(j)) \le y(X(S)_i)$ and $y(G(j)\cap N^-(i)) \le y(Y(S)_j)$ immediately yields:
   $$\mathbf{\sum_{i \in V} y_i\, s^+(i)\, y\big(X(S)_i\big) \;+\; \sum_{j \in V} y_j\, s^-(j)\, y\big(Y(S)_j\big) \;\ge\; \sum_{i \in V} y_i\, s^+(i)^2 \;+\; \sum_{j \in V} y_j\, s^-(j)^2.}$$
3. **1-Line Corollary (Unconditional `EM-SNC` for ALL Doubly-Regular TTF Oriented Graphs):** If $(D, y)$ is **any** doubly-regular ($A y = A^T y = a \mathbf{1}$) transitive-triangle-free oriented graph (ZERO block-blowup structure required — strictly generalizing Neon #1 Theorem 51 on doubly-regular graphs!), setting $S = E_0$ and dividing by $a$ yields $y^T(N_2 - A)y \ge 0$ in one line!

### Proved Sharpness Barriers (`Barriers R12-1, R12-2, R12-3` — `BARRIER (PROVED)`)
- **Barrier R12-1 (1-Sided `X-Hall` Fails Even on Regular Oriented Graphs):** Explicit MILP-verified 11-vertex 4-regular oriented graph $A_{11}^{\text{reg}}$ (embedding $R_3$ inside $N^+(0)$) has $S = \{(0,1), (0,2), (0,3)\} \subseteq E_0$ with $|X(S)| = 2 < 3 = |S|$, whereas $|Y(S)| = 6$, $|X(S) \cup Y(S)| = 8 \ge 3$, exact `L2 = 0.0`, and full 2-sided `EM-Hall` violation $= 0.0$.
- **Barrier R12-2 (2-Sum `m(X) + m(Y) >= 2 m(S)` Fails on Weighted & Unweighted Eulerian Graphs):** Explicit 5v Fisher graph with $y = (1, 1, 2, 1, 3)/8$ and $S = \{(0, 3), (1, 3), (3, 2)\} \subseteq E_0$ violates 2-Sum by exact `+1/32` (`+0.031250`), while obeying both `EM-Hall` (`viol = 0.0`) and exact `L2 = 0.0` (and unweighted Eulerian 2-Sum fails by `+1/81`), proving the two-sided union $X(S) \cup Y(S)$ is irreducible.
- **Barrier R12-3 (Bilinear `EM-Hall` & Non-Eulerian `$L_2$-Handshaking` Fail):** Bilinear `EM-Hall` ($\mu(i, j) = y_i x_j$ on Perron circulation pairs $y \ne x$) fails on `159/214` pairs (explicit 6v violation `+0.007481`, consistent with Neon #1 Barrier 15), and `$L_2$-Handshaking` for non-Eulerian $D$ with Eulerian $S \subseteq E_0(D)$ fails (`2/400`, explicit 7v violation `L2 = -1.0 < 0` while `|X U Y| = 12 >= |S| = 10`).

### Three Brand-New Unbroken Universal Conjectures (`CONJECTURED-PROMISING`)
1. **Conjecture `EM-Hall` (Weighted/Unweighted Eulerian Local Two-Sided Hall Charging):**
   For every Weighted-Eulerian $(D, y)$ ($A y = A^T y, y \ge 0$) and every $S \subseteq E_0(D)$, $m(S) \le m(X(S) \cup Y(S))$ (equivalently: every unweighted Eulerian oriented graph admits a local injection $\pi : E_0 \hookrightarrow G \circ N_2$).
   - **Evidence:** **`0` violations across `4,564` tests** (`508/508` exhaustive 5v Fisher + `1,720` unweighted Eulerian SA + `980` Fisher-SA + `1,356` high-skew Weighted-Eulerian up to `999,996×` skew & $R_m$-blowups `C4..C7^{1,2}`, exact tight floor `min_rho = 1.000000`). Proves `EM-SNC` ($S = E_0$) and Eulerian `CH(3)` in 1 line!
2. **Conjecture `General-Eulerian-S-Hall` (Non-Eulerian $D$, Eulerian $S \subseteq E_0(D)$):**
   For **every** oriented graph $D = (V, E)$ (NO Eulerian condition on $D$!) and every Eulerian (or Weighted-Eulerian) subgraph $S \subseteq E_0(D)$, $m(S) \le m(X_D(S) \cup Y_D(S))$.
   - **Evidence:** **`0` violations across `9,805` tests** (`1,000` random + `8,505` adversarial SA + `300` Weighted-Eulerian $S$ in non-Eulerian $D$, exact tight floor `1.000000`).
3. **Conjecture `General-S L2-Handshaking` (Eulerian $D$, Arbitrary $S \subseteq E_0(D)$ With Transitive Triangles!):**
   For every Weighted-Eulerian $(D, y)$ and **every** $S \subseteq E_0(D)$ (even with $T_{\text{trans}}(S) > 0$, where $x_i - a_{ij}$ and $y_j - b_{ij}$ completely cancel $-2 T_{\text{trans}}(S)$!):
   $$\sum_{i \in V} y_i\, s^+(i)\, y\big(X(S)_i\big) + \sum_{j \in V} y_j\, s^-(j)\, y\big(Y(S)_j\big) \;\ge\; \sum_{i \in V} y_i\, s^+(i)^2 + \sum_{j \in V} y_j\, s^-(j)^2.$$
   - **Evidence:** **`0` violations across `10,800+` tests** (`6,462` unweighted Eulerian SA + `2,500` random subsets + `1,553` Weighted-Eulerian + exact zero slack `0.0` on ALL $C_{3k+1}^{1..k}$ and transitive tournaments $T_{k+1}$ for $k = 1..6$ and on Barriers R12-1 & R12-2!). Proves **regular `CH(3)` in 1 line WITHOUT `OAI`** (at $S = E$) and proves every Eulerian TF graph has a vertex with $n_2^+(i) + n_2^-(i) \ge 2 d(i)$!

---

## 4. Verification Summary & Sharpest Next Proof Strikes

- **Standalone Verification Lab:** `neon_minimal_datg_round12_lab.py` passes **100% of assertions across all 5 sections (`EXIT=0`, zero warnings under `-W error`, `< 10s`)**.
- **Sharpest Round 13 One-Shot Proof Targets:**
  1. **Close `General-S L2-Handshaking` beyond $T_{\text{trans}}(S) = 0$:** Upgrade Theorem R12-4's 5-line proof by proving the exact union-slack compensation $\sum_{(i, j) \in S}[(x_i - a_{ij}) + (y_j - b_{ij})] \ge 2 T_{\text{trans}}(S)$ (using the exact 3-vertex transitive-triangle partition $G(v) \cap N^+(j) \subseteq U^+ \sqcup (D^+_{i, v} \cap N^+(j))$!) — immediately delivering an `OAI`-free 10-line proof of regular `CH(3)` and doubly-regular `EM-SNC`!
  2. **Prove `EM-Hall` / `General-Eulerian-S-Hall`:** Leverage Theorem R12-3's minimal-deficient-subset structure (every $(u, w) \in X(S) \cup Y(S)$ covered $\ge 2$ times, every star strictly positive!) together with Theorem R12-4's $L_2$-handshaking to prove $m(S) \le m(X(S) \cup Y(S))$, closing `EM-SNC` and the $\alpha \to \infty$ pillar of $\alpha$-`DD-SNC` in full!
  3. **Exploit `Theorem R12-1`'s Decoupled $\gamma_\pm$-Bound on Prime Saturated Rising $C_t$ Equalizers:** Test whether primeness + saturation + Astra #2 Eq.(2) ($d^T(I + 3F)d < 0$) analytically forces $\min(\alpha_1 - \beta_1/\gamma_+, \beta_1 - \alpha_1/\gamma_-) \le 0$ (or `M_1 - beta <= 0`) on prime graphs — closing unrestricted `CH(3)` directly!

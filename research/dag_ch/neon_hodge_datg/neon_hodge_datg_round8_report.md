# Round 8 Global DATG Report: 5-Line Proofs of Regular-Tournament Majorization, General-$g$ Metric Majorization, $q=3\leftrightarrow 4$ Coupling, Abelian Kneser Edge-Packing, and the Exact 38-Vertex Irregular `(SUB)` Barrier

**Status Ledger:**
- **Theorem 38** (5-Line Regular-Tournament Co-Degree Majorization, Row-by-Row & Global Asymmetric $E$, 4th-Moment/Schatten-4 Bound, and Regular-$g>0$ Lift): **`PROVED`** (100% elementary algebra, Lean-ready!)
- **Theorem 39** (5-Line General-$g$ Metric Majorization on $W$, Regular & Irregular, ALL $a \in (0, \tfrac{1}{2}]$, Integrated 2nd-Moment Bound, Pointwise Gap-Path Identity, Exact `DirLC` $\iff$ `DirSUB` Duality, and $\vec{C}_4$-Renormalization Covariance): **`PROVED`** (100% elementary algebra + SymPy!)
- **Theorem 40** (4-Line Exact $q = 3 \leftrightarrow q = 4$ Coupling Identity & Unconditional Quantitative `WeightedAllQCH 4` on ALL Regular & Irregular `RowEqualized` Kernels, plus Conditional `FredholmBinomialHolds 4` on $a \ge 0.41435$): **`PROVED`** (100% elementary algebra + SymPy!)
- **Theorem 41** (6-Line Abelian Cayley Zero-Triangle Edge Packing $\gamma(0) \le g$ via Kneser's Theorem): **`PROVED`** (all finite abelian groups, cyclic & non-cyclic, periodic & aperiodic!)
- **Barrier 10** (Exact 38-Vertex 100% Binary Off-Diagonal `IsHalfDiag`, `RowEqualized` Counterexample Falsifying Irregular `DirSUB`/`SymSUB`/`DirLC`/`SymLC` while $N_{\text{self}} = D > 0$): **`BARRIER (PROVED)`** (exact rational `Fraction`: `-39/2085136 < 0` vs `N_self = D = +45/27436 > 0`!)
- **Barrier 11** (Exact 14-Vertex 5-Regular Binary Per-Vertex Failure at $g > 0$, Decoupled `F-Budget` Failure on `C16`/`C28`, Hypercube $\{0,1\}^d$ Non-Antisymmetric Barrier to Theorem 38, and Schatten-4 Non-Maximality of $C_\infty^a$ at $g > 0$): **`BARRIER (PROVED)`**
- **Doubly-Regular `DirSUB` / `SymSUB` / $\gamma(0) \le g$** (for $\sigma^2 = 0$, $Cx = C^T x = a\mathbf{1}$): **`CONJECTURED-PROMISING`** (`0` violations across `90` doubly-regular adversarial FW runs + `960` abelian Cayley digraphs; exact $T \to 0^+$ limit proved for all abelian Cayley digraphs by Theorem 41!)
- **Global Polarized-Path Conjecture ($N_{\text{self}}(C, x) \ge 0$) & `SharpCubicHolds` ($2T_3 \ge (3a-1)^2$)** (regular AND irregular): **`CONJECTURED-PROMISING / OPEN`** (zero violations across all regular, irregular, and Barrier 10 families!)

All identities, symbolic factorizations, exact rational certificates, and adversarial tests are verified standalone (`EXIT=0`) in [`neon_hodge_datg_round8_lab.py`](neon_hodge_datg_round8_lab.py).

---

## Notation Recap (Global One-Shot Setting)

For a finite probability space $(V, x)$ ($x_i > 0$, $\sum_i x_i = 1$, $X = \operatorname{diag}(x)$) and `SoftKernel` $(C, x)$ ($C \ge 0$, $W = C + C^T \le J$, $G = J - W \ge 0$, $U = C - C^T$) satisfying `RowEqualized` ($Cx = a\mathbf{1}$, $g := 1 - 2a = \mathbb{E}[G]$, $d = Gx$, $\sigma^2 = \sum x_i (d_i - g)^2$), define the five global 2-step matrices:
$$P := CXC, \qquad A := CXC^T, \qquad B := C^T XC, \qquad F := CXG, \qquad Q := GXG,$$
with inner product $\langle R, S \rangle_X := \sum_{i,j} x_i x_j R_{ij} S_{ij}$, Hadamard product $(R \circ S)_{ij} := R_{ij} S_{ij}$, $\tilde{R} := X^{1/2} R X^{1/2}$, $S_{\text{in}} := \langle G, A \rangle_X$, $S_{\text{out}} := \langle G, B \rangle_X = S_{\text{in}} - \sigma^2$, $Z := \langle G, Q \rangle_X$, $T_k := \operatorname{tr}((CX)^k)$, $D(C, x) := 2T_3 - (3a - 1)^2$, and $N_{\text{self}}(C, x) := \langle W, \min(P, P^T) \rangle_X - (3a - 1)^2$.

---

## Section 1 — Theorem 38 (`PROVED`): 5-Line Proof of Regular-Tournament Co-Degree Majorization ($g = 0$)

### Theorem 38 (Row-by-Row & Global Asymmetric Tournament Co-Degree Majorization — `PROVED`)
Let $(C, x) \in \mathcal{P}_{1/2}(x)$ be **any** regular soft tournament ($C \ge 0$, $C + C^T = J$, $Cx = \tfrac{1}{2}\mathbf{1}$, arbitrary weights $x \in \Delta_n$, so $P = \tfrac{1}{2}J - A$ is symmetric and $U = 2C - J$ satisfies $Ux = 0$).

1. **Per-Vertex Arbitrary-Weight Bound:** Fix any vertex $i \in V$ and any vector $e \in [0, 1]^n$ with mass $p_i := x^T e$. Split $e = e_1 + e_2$ where $e_1 := e \circ C_{i,\cdot} \le C_{i,\cdot}$ (mass $p_1 = x^T e_1$) and $e_2 := e \circ C_{\cdot, i} \le C_{\cdot, i} = \mathbf{1} - C_{i,\cdot}$ (mass $p_2 = x^T e_2$, $p_1 + p_2 = p_i$). Then:
   $$\sum_{u=1}^n x_u e_u P_{iu} \;\ge\; \frac{p_1^2 + p_2^2}{2} \;\ge\; \frac{p_i^2}{4}.$$
2. **Per-Vertex Layer-Cake Majorization (Tight on $C_\infty^{1/2}$):** For every vertex $i \in V$ and every $T \in [0, \tfrac{1}{2}]$:
   $$\sum_{u=1}^n x_u \min(T, P_{iu}) \;\ge\; T(1 - T).$$
3. **Global Asymmetric Co-Degree & Skew-Energy Majorization:** For **every** matrix $E \in [0, 1]^{n\times n}$ (**not even required symmetric!**) with $\rho := \mathbb{E}[E] = x^T E x \in [0, 1]$:
   $$\langle E, P \rangle_X \;\ge\; \frac{\rho^2}{4} \quad\Longleftrightarrow\quad \langle E, A \rangle_X \;\le\; \frac{\rho}{2} - \frac{\rho^2}{4} \quad\Longleftrightarrow\quad \big|\operatorname{tr}(\tilde{E}\,\tilde{U}^T\tilde{U})\big| \;\le\; \rho(1 - \rho).$$
4. **Row-by-Row & Global 4th-Moment / Schatten-4 Bound (Tight on $C_\infty^{1/2}$):** For every vertex $i \in V$:
   $$\sum_{u=1}^n x_u P_{iu}^2 \;\le\; \frac{1}{12}, \qquad T_4 = \mathbb{E}[P^2] = \mathbb{E}[A^2] \;\le\; \frac{1}{12}, \qquad \operatorname{Var}(P) \;\le\; \frac{1}{48}, \qquad \|\tilde{U}\|_{S_4}^4 = \operatorname{tr}\!\big((\tilde{U}^T\tilde{U})^2\big) \;\le\; \frac{1}{3}.$$
5. **Corollary 38E (Unconditional Lift to All Doubly-Regular $g > 0$ Kernels):** Let $(C, x)$ be **any** doubly-regular soft kernel ($Cx = C^T x = a\mathbf{1}$, arbitrary $g = 1 - 2a \in [0, 1]$). Then $\widehat{C} := C + \tfrac{1}{2} G = \tfrac{1}{2}(J + U) \in \mathcal{P}_{1/2}(x)$ is a regular soft tournament with the **same** skew part $U = C - C^T$. Hence for **every** $E \in [0, 1]^{n\times n}$:
   $$\big|\operatorname{tr}(\tilde{E}\,\tilde{U}^T\tilde{U})\big| \;\le\; \rho(1 - \rho) \qquad\text{and}\qquad \|\tilde{U}\|_{S_4}^4 \;\le\; \frac{1}{3}.$$
   Moreover, for **any** balanced orientation $\Delta = \tfrac{1}{2}(G + V)$ of $G$ ($\Delta \ge 0$, $\Delta + \Delta^T = G$, $\Delta x = \tfrac{g}{2}\mathbf{1}$), averaging $\widehat{C}_\pm = C + \tfrac{1}{2}(G \pm V) \in \mathcal{P}_{1/2}(x)$ yields $D(C, x) \ge 2T_3(\Delta) - \tfrac{1}{2}Z - \tfrac{3}{4} g^2$.

### Complete 5-Line Proof of Theorem 38
Write $c := C_{i,\cdot}$ ($x^T c = \tfrac{1}{2}$, $\mathbf{1} - c = C_{\cdot, i}$). Since $C + C^T = J$, every $v \in \mathbb{R}^n$ satisfies $v^T X C X v = \tfrac{1}{2} v^T X (C + C^T) X v = \tfrac{1}{2}(x^T v)^2$.
1. Since $C \ge 0$ and $0 \le e_1 \le c$: $c^T X C X e_1 \ge e_1^T X C X e_1 = \tfrac{1}{2} p_1^2$.
2. Since $C \ge 0$, $c \le \mathbf{1} - e_2$, and $Cx = \tfrac{1}{2}\mathbf{1}$: $e_2^T X C X c \le e_2^T X C X (\mathbf{1} - e_2) = \tfrac{1}{2} p_2 - \tfrac{1}{2} p_2^2$.
3. By $C + C^T = J$: $c^T X C X e_2 = c^T X (J - C^T) X e_2 = \tfrac{1}{2} p_2 - e_2^T X C X c \ge \tfrac{1}{2} p_2^2$.
4. Adding (1) and (3): $\sum_u x_u e_u P_{iu} = c^T X C X (e_1 + e_2) \ge \tfrac{1}{2}(p_1^2 + p_2^2) \ge \tfrac{1}{4}(p_1 + p_2)^2 = \tfrac{1}{4} p_i^2$.
5. For (2), take $e_u = \mathbf{1}[P_{iu} \le T]$ (mass $p_i$): $\sum_u x_u \min(T, P_{iu}) = (1 - p_i) T + \sum_u x_u e_u P_{iu} \ge T - p_i T + \tfrac{1}{4} p_i^2 = T(1 - T) + (\tfrac{1}{2} p_i - T)^2 \ge T(1 - T)$.
   For (3), average (1) over $i$ via Cauchy–Schwarz ($\sum x_i p_i^2 \ge \rho^2$) and apply it to both $E$ and $J - E$ using $P = \tfrac{1}{4}(J - UXU^T)$: $\langle E, UXU^T \rangle_X = \rho - 4\langle E, P \rangle_X \le \rho(1 - \rho)$, and swapping $E \leftrightarrow J - E$ gives the lower bound $-\rho(1-\rho)$.
   For (4), integrate (2) over $T \in [0, \tfrac{1}{2}]$ using $\int_0^{1/2} \min(T, y)\,dT = \tfrac{1}{2} y - \tfrac{1}{2} y^2$ (for $y \in [0, \tfrac{1}{2}]$): $\tfrac{1}{2}(\tfrac{1}{4}) - \tfrac{1}{2}\sum_u x_u P_{iu}^2 \ge \int_0^{1/2} T(1 - T)\,dT = \tfrac{1}{12} \implies \sum_u x_u P_{iu}^2 \le \tfrac{1}{12}$. Since $UXU^T = J - 4P$ and $\mathbb{E}[P] = \tfrac{1}{4}$, $\|\tilde{U}\|_{S_4}^4 = \mathbb{E}[(1 - 4P)^2] = 16\mathbb{E}[P^2] - 1 \le \tfrac{4}{3} - 1 = \tfrac{1}{3}$. $\blacksquare$

### Sharpness & Necessity of Antisymmetry (Hypercube $\{0,1\}^d$ Barrier — `VERIFIED`)
Without tournament antisymmetry $C + C^T = J$, a general balanced-$L^1$-cut metric $P_{ij} = \tfrac{1}{2}\mathbb{E}_k[\mathbf{1}[x_{ik} \ne x_{jk}]]$ with $\operatorname{diam}(P) = \tfrac{1}{2}$ and constant row mean $\tfrac{1}{4}$ **fails** Theorem 38(2). On the $d$-dimensional hypercube $\{0,1\}^d$ with normalized Hamming distance $P_{ij} = \tfrac{1}{2d} d_H(i, j)$:
- $d = 2$ ($N = 4$): $\min_T (\mathbb{E}[\min(T, P)] - T(1 - T)) = -1/64 = -0.015625$ at $T = 1/8$;
- $d = 3$ ($N = 8$): $-1/256 = -0.003906$ at $T = 1/16$;
- $d = 4$ ($N = 16$): $-1/1024 = -0.000977$ at $T = 1/32$ (matching Colab Phase 4 `4E-i`).

---

## Section 2 — Theorem 39 (`PROVED`): 5-Line General-$g$ Metric Majorization on $W$ (Regular & Irregular, ALL $a \in (0, \tfrac{1}{2}]$)

Applying the exact same 5-line monotonicity + antisymmetry proof at arbitrary $g \in [0, 1)$ gives a universal theorem for the **transitive 2-path metric** $D_A := a J - A$ on **every** regular or irregular `RowEqualized` soft kernel.

### Theorem 39 (General-$g$ Metric Majorization on $W$ & `DirLC` $\iff$ `DirSUB` Duality — `PROVED`)
Let $(C, x)$ be **any** `RowEqualized` soft kernel ($Cx = a\mathbf{1}$, $a \in (0, \tfrac{1}{2}]$, $g = 1 - 2a$, regular or irregular).

1. **Exact Metric Structure of $D_A := a J - A$:** $D_A(i, j) = a - A_{ij} = P_{ij} + F_{ij} = \min(P_{ij}, P_{ji}) + \max(F_{ij}, F_{ji})$ is symmetric, nonnegative, vanishes on identical rows, and satisfies the exact triangle identity (verified symbolically in SymPy):
   $$D_A(i, j) + D_A(j, k) - D_A(i, k) \;=\; \sum_{\ell=1}^n x_\ell \Big(C_{j\ell}(1 - C_{i\ell})(1 - C_{k\ell}) + (1 - C_{j\ell}) C_{i\ell} C_{k\ell}\Big) \;\ge\; 0.$$
2. **Per-Vertex Bound on $C_{i,\cdot}$:** For every $i \in V$ and every $0 \le s^+ \le C_{i,\cdot}$ ($p_+ := x^T s^+$):
   $$\sum_{u=1}^n x_u s^+_u (a - A_{iu}) \;\ge\; \frac{p_+^2}{2} + \frac{1}{2}\sum_{u=1}^n x_u s^+_u F_{iu} \;\ge\; \frac{p_+^2}{2}.$$
3. **Global Subgraph & Layer-Cake Majorization on $W$ (Exact Zero Loss at $E = W$):** For every symmetric $0 \le E \le W$ ($\rho := \mathbb{E}[E]$, $s^+_{iu} := E_{iu} C_{iu} / W_{iu}$ on $W_{iu} > 0$, $0$ else):
   $$\langle E,\, a - A \rangle_X \;\ge\; \frac{\rho^2}{4} + \langle s^+, F \rangle_X \;\ge\; \frac{\rho^2}{4}, \qquad \forall\, T \in [0, a]:\quad \mathbb{E}\big[W \min(T, a - A)\big] \;\ge\; T(2a - T).$$
   At $E = W$ ($\rho = 2a$, $s^+ = C$), $\langle s^+, F \rangle_X = \langle C, F \rangle_X = S_{\text{out}}$ and the first inequality holds with **exact equality** ($\langle W, a - A \rangle_X = a^2 + S_{\text{out}}$), recovering Theorem 35's exact formula $N_{\text{self}}(C, x) = S_{\text{in}} + 2\sigma^2 + \langle W, \min(F, F^T) \rangle_X - Z$ with zero slack!
4. **Integrated 2nd-Moment Bound (Tight on $C_\infty^a$):** Integrating (3) over $T \in [0, a]$ via $\int_0^a \min(T, y)\,dT = a y - \tfrac{1}{2} y^2$ yields:
   $$\langle W,\, (a - A)^2 \rangle_X \;\le\; \frac{2}{3} a^3 + 2 a S_{\text{out}}.$$
5. **Exact Pointwise Gap-Path Decomposition (Regular & Irregular):** For all $i, j \in V$:
   $$P_{ij} = (3a - 1) + (g - d_i) + (g - d_j) - B_{ij} + Q_{ij} + F_{ji},$$
   $$\min(P_{ij}, P_{ji}) = (3a - 1) + (g - d_i) + (g - d_j) - B_{ij} + Q_{ij} + \min(F_{ij}, F_{ji}).$$
6. **Exact `DirLC` $\iff$ `DirSUB` Convex Duality & $\vec{C}_4$-Renormalization Covariance:** For any `RowEqualized` $(C, x)$ with $a > \tfrac{1}{3}$:
   $$\underbrace{\forall\, T \in [0, 3a - 1]:\;\; 2\,\mathbb{E}\big[C^T \min(T, P)\big] \;\ge\; T\big(2(3a - 1) - T\big)}_{\text{(DirLC)}} \quad\Longleftrightarrow\quad \underbrace{\forall\, 0 \le H \le C\; (\gamma = \mathbb{E}[H]):\;\; 2\,\operatorname{tr}(HXCXCX) \;\ge\; (\gamma - g)_+^2}_{\text{(DirSUB)}}.$$
   Moreover, `SymSUB` $\implies$ `DirSUB` $\implies$ `SharpCubicHolds` in one line each (taking $E = H + H^T \le W$ and $H = C$ respectively), and BOTH `DirLC` and `SymLC` are **exactly $\tfrac{1}{16}$-covariant** under $H \mapsto \vec{C}_4[H]$ ($a' = \tfrac{1 + a_H}{4}$, $T' = \tfrac{T_H}{4}$) for every $T' \in [0, 3a' - 1]$.

### Complete 5-Line Proof of Theorem 39(1)–(4)
1. Since $Cx = a\mathbf{1}$, $a - A_{ij} = \sum_\ell x_\ell C_{i\ell}(1 - C_{j\ell}) = \tfrac{1}{2}\sum_\ell x_\ell \big(C_{i\ell}(1 - C_{j\ell}) + C_{j\ell}(1 - C_{i\ell})\big)$, whose pointwise integrand $\phi(r, s) = \tfrac{r+s}{2} - rs$ satisfies the algebraic identity $\phi(r, s) + \phi(s, t) - \phi(r, t) = s(1-r)(1-t) + (1-s)rt \ge 0$ on $[0, 1]^3$.
2. Fix $i$ and $0 \le s^+ \le c := C_{i,\cdot}$ ($p_+ = x^T s^+$). Since $C \ge 0$ and $C + C^T = J - G$:
   $$(s^+)^T X P_{i,\cdot} = c^T X C X s^+ \ge (s^+)^T X C X s^+ = \tfrac{1}{2} p_+^2 - \tfrac{1}{2}(s^+)^T X G X s^+.$$
   Since $G \ge 0$ and $s^+ \le c$, $(s^+)^T X G X s^+ \le c^T X G X s^+ = (s^+)^T X F_{i,\cdot}$. Adding $(s^+)^T X F_{i,\cdot}$ to both sides using $a - A_{iu} = P_{iu} + F_{iu}$ cancels the negative $-\tfrac{1}{2} G$-term completely:
   $$(s^+)^T X (a - A_{i,\cdot}) \ge \tfrac{1}{2} p_+^2 + \tfrac{1}{2}(s^+)^T X F_{i,\cdot}.$$
3. For symmetric $0 \le E \le W$, symmetry of $E$ and $a - A$ gives $s^+ + (s^+)^T = E$, so $\sum_i x_i p_{i,+} = \tfrac{1}{2}\rho$ and $\langle E, a - A \rangle_X = 2\langle s^+, a - A \rangle_X \ge \sum_i x_i p_{i,+}^2 + \langle s^+, F \rangle_X \ge \tfrac{1}{4}\rho^2 + \langle s^+, F \rangle_X$. Taking $E = W \cdot \mathbf{1}[a - A \le T]$ (mass $\rho$) yields $\mathbb{E}[W\min(T, a - A)] = (2a - \rho)T + \langle E, a - A \rangle_X \ge 2a T - \rho T + \tfrac{1}{4}\rho^2 = T(2a - T) + (\tfrac{1}{2}\rho - T)^2 \ge T(2a - T)$.
4. Integrating $\mathbb{E}[W\min(T, a - A)] \ge T(2a - T)$ over $T \in [0, a]$ gives $a\langle W, a - A \rangle_X - \tfrac{1}{2}\langle W, (a - A)^2 \rangle_X \ge \tfrac{2}{3} a^3$; substituting $\langle W, a - A \rangle_X = a^2 + S_{\text{out}}$ gives $\langle W, (a - A)^2 \rangle_X \le \tfrac{2}{3} a^3 + 2a S_{\text{out}}$. $\blacksquare$

*Lab check (`Section 2`, 100 regular & irregular kernels, $a \in (0.18, 0.49)$): all inequalities verified to `0` violations, pointwise identity error `3.89e-16`, $N_{\text{self}}$ error `1.67e-16`, `DirLC` $\iff$ `DirSUB` error `0.00e+00`.*

---

## Section 3 — Theorem 40 (`PROVED`): 4-Line Exact $q = 3 \leftrightarrow q = 4$ Coupling Identity & Unconditional `WeightedAllQCH 4`

### Theorem 40 (Exact $q = 3 \leftrightarrow q = 4$ Identity & Quantitative `WeightedAllQCH 4` — `PROVED`)
For **every** `RowEqualized` soft kernel $(C, x)$ (regular OR irregular, any $a \in (0, \tfrac{1}{2}]$):

1. **Exact Per-Vertex Split Identity (Unifying Theorem 38 & Neon #2's 2-Term Identity):** For every vertex $i$ (writing $c_i = C_{i,\cdot}$, $b_i = C_{\cdot, i}$, $r_i = G_{i,\cdot}$, $c_i + b_i + r_i = \mathbf{1}$) and every $0 \le e \le b_i$ ($p_i = x^T e$):
   $$c_i^T X C X e \;=\; \frac{1}{2} p_i^2 \;+\; e^T X C X (b_i - e) \;+\; e^T X C X r_i \;-\; \frac{1}{2} e^T X G X e \;-\; c_i^T X G X e.$$
   Setting $e = b_i$ and averaging over $i$ yields in 1 line Neon #2's exact 2-term identity for BOTH regular and irregular kernels:
   $$D(C, x) \;=\; g(1 - 2g) + S_{\text{out}} - 2\langle G, P \rangle_X \quad\Longleftrightarrow\quad 2\langle G, P \rangle_X \;=\; a^2 + S_{\text{out}} - 2 T_3.$$
2. **Exact 4-Line $q = 3 \leftrightarrow q = 4$ Coupling Identity:**
   $$\mathbf{T_4 + 2a T_3 \;=\; a^2(3a - 1) \;+\; a S_{\text{out}} \;+\; \langle W,\, P \circ P^T \rangle_X \;+\; \langle G,\, (A + F) \circ (A + F^T) \rangle_X.}$$
3. **Corollary 40A (Unconditional Quantitative `WeightedAllQCH 4` on ALL $a > \tfrac{1}{3}$):** For every regular or irregular `RowEqualized` soft kernel with $a > \tfrac{1}{3}$:
   $$T_4 + 2a T_3 \;\ge\; a^2(3a - 1) \;>\; 0.$$
   In particular, $T_3 = 0 \implies T_4 \ge a^2(3a - 1) > 0$ unconditionally in 4 elementary lines!
4. **Corollary 40B (Exact Gap 2-Path Energy Floor):** $\langle G, P \circ P^T \rangle_X \ge a g(3a - 1) + a S_{\text{out}} - a D(C, x)$.
5. **Corollary 40C (Conditional 3-Line `FredholmBinomialHolds 4` Closure on $a \in [a_*, \tfrac{1}{2}]$):** Whenever $N_{\text{self}}(C, x) \ge 0$ (which gives $\langle W, P \circ P^T \rangle_X \ge \langle W, \min(P, P^T) \rangle_X^2 / (2a) \ge (3a - 1)^4 / (2a)$ by Cauchy–Schwarz and $2T_3 \ge (3a - 1)^2$), Theorem 40 immediately implies `FredholmBinomialHolds 4` ($T_4 + \tfrac{4}{3}(4a - 1)T_3 \ge \tfrac{1}{6}(4a - 1)^3$) for all $a \in [a_*, \tfrac{1}{2}]$, where $a_* \approx 0.41434917$ is the unique root in $(\tfrac{1}{3}, \tfrac{1}{2}]$ of the SymPy-verified numerator $287a^4 - 378a^3 + 184a^2 - 39a + 3 = 0$.

### Complete 4-Line Proof of Theorem 40(2)
1. Split $T_4 = \operatorname{tr}((CX)^4) = \langle P, P^T \rangle_X = \langle W, P \circ P^T \rangle_X + \langle G, P \circ P^T \rangle_X$.
2. Since $P_{ij} + A_{ij} + F_{ij} = a$, we have $(a - P_{ij})(a - P_{ji}) = (A_{ij} + F_{ij})(A_{ij} + F_{ji})$, hence:
   $$P_{ij} P_{ji} \;=\; a(P_{ij} + P_{ji}) - a^2 + (A_{ij} + F_{ij})(A_{ij} + F_{ji}).$$
3. Pair with $G$ using symmetry $\langle G, P + P^T \rangle_X = 2\langle G, P \rangle_X$:
   $$\langle G, P \circ P^T \rangle_X \;=\; 2a\langle G, P \rangle_X - a^2 g + \langle G, (A + F) \circ (A + F^T) \rangle_X.$$
4. Substitute $2\langle G, P \rangle_X = a^2 + S_{\text{out}} - 2T_3$ and simplify $a^3 - a^2 g = a^2(a - (1 - 2a)) = a^2(3a - 1)$:
   $$T_4 + 2a T_3 \;=\; a^2(3a - 1) + a S_{\text{out}} + \langle W, P \circ P^T \rangle_X + \langle G, (A + F) \circ (A + F^T) \rangle_X. \quad \blacksquare$$

*Lab check (`Section 3`, 80 regular & irregular kernels): Neon #2 identity error `1.53e-16`, Theorem 40 identity error `8.33e-17`, SymPy numerator verified identically.*

---

## Section 4 — Theorem 41 (`PROVED`): 6-Line Abelian Cayley Zero-Triangle Edge Packing ($\gamma(0) \le g$) via Kneser's Theorem

Taking the $T \to 0^+$ limit of `DirLC` ($\lim_{T \to 0^+} \tfrac{1}{T}\big(2\mathbb{E}[C^T\min(T, P)] - T(2(3a-1) - T)\big) \ge 0$) isolates the **Zero-Triangle Edge Packing Inequality**:
$$\gamma(0) \;:=\; \mathbb{E}\big[C_{ji}\,\mathbf{1}[P_{ij} = 0]\big] \;\le\; g \;=\; 1 - 2a,$$
which strictly generalizes Caccetta–Häggkvist `CH(3)` (when $T_3 = 0$, every edge has $P_{ij} = 0$, so $a = \gamma(0) \le 1 - 2a \implies a \le \tfrac{1}{3}$).

### Theorem 41 (Abelian Cayley Zero-Triangle Edge Packing — `PROVED`)
Let $\Gamma$ be **any** finite abelian group of order $N$ (cyclic or non-cyclic, arbitrary order), and let $S \subset \Gamma$ satisfy $S \cap (-S) = \emptyset$ (so $0 \notin S$ and $S$ contains no involutions). Define the triangle-free edge set $H := \{s \in S : -s \notin S + S\}$. Then:
$$|H| \;\le\; N - 2|S| \qquad\Longleftrightarrow\qquad \gamma(0) \;\le\; g$$
(for the continuum-diagonal Cayley digraph $C_{ij} = \mathbf{1}[j - i \in S]$, $x_i = 1/N$).

### Complete 6-Line Proof (Kneser's Theorem — Both Aperiodic & Periodic Cases)
1. Let $K := \operatorname{Stab}(S + S) = \{x \in \Gamma : x + S + S = S + S\} \le \Gamma$. Since $S \cap (-S) = \emptyset$, $0 \notin S + S$, and $K$-periodicity of $S + S$ forces $K \cap (S + S) = \emptyset$.
2. By definition of $H$, $(-H) \cap (S + S) = \emptyset$, so $((-H) \cup K) \cap (S + S) = \emptyset$, giving $|H| + |K| - |H \cap K| \le N - |S + S|$ (using $K = -K$).
3. By **Kneser's Theorem** (assuming $S \ne \emptyset$), $|S + S| \ge 2|S + K| - |K|$.
4. Combining (2) and (3) cancels $|K|$ identically: $|H| \le N - 2|S + K| + |H \cap K| \le N - 2|S + K| + |S \cap K|$.
5. If $S \cap K = \emptyset$, then $|H| \le N - 2|S + K| \le N - 2|S|$.
6. If $S \cap K \ne \emptyset$, then $K \subseteq S + K$, so $|S + K| \ge |K| + |S \setminus K| = |K| + |S| - |S \cap K|$. Since $0 \in K \setminus S$ and $S \cap (-S) = \emptyset$, $|S \cap K| \le \tfrac{|K| - 1}{2}$, hence:
   $$|H| \;\le\; N - 2|S| - 2|K| + 3|S \cap K| \;\le\; N - 2|S| - \frac{|K| + 3}{2} \;<\; N - 2|S|. \quad \blacksquare$$

**Connection to Pollard's (1974) Theorem & Periodicity Barrier (`C_3`):**
For prime cyclic groups $\Gamma = \mathbb{Z}/p\mathbb{Z}$, Pollard's sumset-representation theorem gives $\mathbb{E}_{i,j}[\min(T, P_{ij})] \ge T(2a - T)$ (which is tight on $C_\infty^a$!). However, naive global "Matrix Pollard" $\mathbb{E}[\min(T, P)] \ge T(2a - T)$ **fails** for periodic groups such as $\vec{C}_3$ ($a = \tfrac{1}{3}$, violation $-\tfrac{1}{36}$ at $T = \tfrac{1}{6}$), precisely because $P$ concentrates on $C^T$ (giving large $T_3 = \tfrac{1}{9}$). In contrast, the directed restriction `DirLC` ($2\mathbb{E}[C^T\min(T, P)] \ge T(2(3a-1)-T)$) passed **960 / 960** cyclic and product abelian Cayley digraphs (`min DirLC = 0.000000`, `max(gamma(0) - g) = -0.037037`).

---

## Section 5 — Barriers 10 & 11 (`PROVED`): Sharp Structural Boundaries for Stage 2

### Barrier 10 (`PROVED` — Exact 38-Vertex 100% Binary `IsHalfDiag` Counterexample Falsifying Irregular `DirSUB` / `SymSUB` / `DirLC` / `SymLC`)
In Round 7 and Colab Phase 4 (`4B/4C`), `DirSUB`/`DirLC` and `SymSUB`/`SymLC` passed all tested random irregular kernels on $n \le 12$. Discovering the exact $T \to 0^+$ limit $\gamma(0) \le g$ immediately uncovered an **exact 4-block irregular counterexample family** — the unbalanced blow-up $\vec{C}_4[C_\infty^{a_0}, C_\infty^{a_1}, C_\infty^{a_2}, C_\infty^{a_3}]$ with block weights $x = (\tfrac{1}{4}+\varepsilon, \tfrac{1}{4}+\varepsilon, \tfrac{1}{4}-\varepsilon, \tfrac{1}{4}-\varepsilon)$ and $a \in (\tfrac{1}{3} + \tfrac{4}{3}\varepsilon, \tfrac{3}{8} - \tfrac{3}{2}\varepsilon)$:
- **Continuum Exact Analysis (SymPy-verified):**
  - Gap degrees: $d_0 = d_3 = g + 2\varepsilon$, $d_1 = d_2 = g - 2\varepsilon \implies \sigma^2 = 4\varepsilon^2$.
  - Inter-block triangle-free mass $\gamma_{\text{inter}} = (x_0+x_2)(x_1+x_3) = \tfrac{1}{4}$, while inter-block gap mass is $2(x_0 x_2 + x_1 x_3) = \tfrac{1}{4} - 4\varepsilon^2$.
  - Since all four $a_r \in (\tfrac{1}{3}, \tfrac{1}{2})$, internal triangle-free mass equals internal gap mass $\sum x_r^2 g_r = g - \tfrac{1}{4} + 4\varepsilon^2$.
  - Hence **$\gamma(0) = g + 4\varepsilon^2 = g + \sigma^2 > g$**, forcing BOTH `DirLC` and `SymLC` to go strictly negative with slope $-2\sigma^2 T$ as $T \to 0^+$!
  - **Yet `N_self = D = 6(3 - 4a)\varepsilon^2 \ge 6\varepsilon^2 = \tfrac{3}{2}\sigma^2 > 0$ remains strictly positive!**
- **Exact Finite 38-Vertex Binary `IsHalfDiag` Realization (Verified in Exact `Fraction` Arithmetic):**
  Take block sizes $m = [10, 10, 9, 9]$ ($n = 38$, uniform $x_i = \tfrac{1}{38}$), cyclic inter-block edges $B_r \to B_{r+1}$, diagonal $C_{ii} = \tfrac{1}{2}$, and binary internal cyclic shifts $k = [3, 4, 4, 3]$ ($100\%$ binary off-diagonal, strict `SoftKernel`, `IsHalfDiag`, `RowEqualized` with $a = \tfrac{27}{76}$, $g = \tfrac{11}{38}$, $3a - 1 = \tfrac{5}{76}$, $\sigma^2 = \tfrac{1}{1444}$):
  - At breakpoint $T_* = \tfrac{1}{152}$ ($\gamma = \tfrac{219}{722} > g = \tfrac{11}{38}$):
    $$\mathbf{\operatorname{DirSUB}(E_*) \;=\; \operatorname{SymSUB}(E_s) \;=\; -\frac{39}{2085136} \;=\; -1.87038160 \times 10^{-5} \;<\; 0,}$$
  - **while**
    $$\mathbf{N_{\text{self}} \;=\; D \;=\; +\frac{45}{27436} \;=\; +1.64018078 \times 10^{-3} \;>\; 0.}$$

**Crucial Consequence:** Unshifted `DirSUB`/`SymSUB` CANNOT be proved for irregular `RowEqualized` kernels. By contrast:
- For **all** regular and irregular `RowEqualized` kernels, **`N_self(C, x) >= 0`** (and `SharpCubicHolds`) remains 100% unbroken (`+45/27436` on Barrier 10!).
- For **doubly-regular** kernels ($\sigma^2 = 0$, $Cx = C^T x = a\mathbf{1}$), where unbalanced $\vec{C}_4$ forces $x_0 = x_2, x_1 = x_3 \implies \gamma(0) - g = -\tfrac{1}{2}(s_0 - s_1)^2 \le 0$, **BOTH `DirSUB` AND `SymSUB` AND $\gamma(0) \le g$ remain 100% unbroken** (`90/90` doubly-regular adversarial FW runs: `min DirLC = +5.13e-7`, `min SymLC = +5.13e-7`, `max(gamma(0) - g) = -0.021656`; plus `960/960` abelian Cayley digraphs).

### Barrier 11 (`PROVED` — Three Additional Stage 2 Obstructions Pinpointed Exactly)
1. **Exact 14-Vertex 5-Regular Binary Per-Vertex Failure at $g > 0$:** Partition $V = \{0\} \sqcup O(5) \sqcup I(5) \sqcup R(3)$ ($a = \tfrac{5}{14}, g = \tfrac{4}{14}$, exact 5-regular in & out): $0 \to O$, $I \to 0$, regular $T_5$ inside $O$ and $I$, complete $O \to R \to I$, and 2-regular bipartite $I \to O$ (zero edges $O \to I$). Then vertex $0$ has **$T_3(0) = 0$** and per-vertex **$N_0 = -(3a - 1)^2 = -\tfrac{1}{196} = -0.005102 < 0$**, while globally $N_{\text{self}} = +0.060496$ and $D = +0.082362$. Thus Theorem 38's row-by-row proof **cannot** extend row-by-row to $g > 0$ — global vertex averaging is strictly required.
2. **Decoupled `F-Budget` Route Fails on Extremal Minimizers:** Separating Theorem 39 ($\langle E, a-A \rangle_X \ge \tfrac{\rho^2}{4} + \langle s^+, F \rangle_X$) from `(SUB)` via the decoupled bound $\langle E, \max(F, F^T) \rangle_X - \langle s^+, F \rangle_X \le g\rho - g^2$ is exact at $E = W$ but **fails** on intermediate $E_0 = W \cdot \mathbf{1}[\min(P, P^T) = 0]$ for `C16 = C4[C4]` (`-0.019531`) and `C28 = C4[C7]` (`-0.011480`).
3. **Schatten-4 Non-Maximality of $C_\infty^a$ at $g > 0$:** Whereas Theorem 38 proves $C_\infty^{1/2}$ uniquely maximizes $\|\tilde{U}\|_{S_4}^4 = \tfrac{1}{3}$ at $g = 0$, at $a = 0.40, g = 0.20$ the 10-vertex doubly-regular blow-up $T_5[\overline{K}_2]$ achieves $\|\tilde{U}\|_{S_4}^4 = 0.288000 > 0.221333 = \|\tilde{U}(C_\infty^{0.4})\|_{S_4}^4$ (still $\le \tfrac{1}{3}$ by Corollary 38E).

---

## Section 6 — Exact Remaining Global Proof Architecture (`OPEN`)

Round 8 completely closed Stage 1 ($g = 0$ in 5 lines), proved the exact general-$g$ transitive metric majorization (Theorem 39), proved the exact $q=3\leftrightarrow 4$ coupling & unconditional `WeightedAllQCH 4` at $a > \tfrac{1}{3}$ (Theorem 40), proved abelian Cayley Zero-Triangle Edge Packing via Kneser (Theorem 41), and sharply separated what is true on irregular vs doubly-regular kernels (Barrier 10). The entire remaining problem now crystallizes into **two ultra-clean global one-shot open lemmas**:

1. **Global Lemma A (Doubly-Regular Non-Abelian Pollard / `DirSUB` — `CONJECTURED-PROMISING / OPEN`):**
   For every **doubly-regular** soft kernel ($Cx = C^T x = a\mathbf{1}$, $\sigma^2 = 0$) and every $0 \le H \le C$ ($\mathbb{E}[H] = \gamma$):
   $$2\,\operatorname{tr}(H X C X C X) \;\ge\; (\gamma - g)_+^2 \qquad \big(\text{at } T \to 0^+:\; \gamma(0) \le g;\quad \text{at } H = C:\; 2T_3 \ge (3a-1)^2\big).$$
   *Why this is the cleanest known regular global target:* It unifies Theorem 38 ($g = 0$), Theorem 41 (abelian Cayley $T \to 0^+$ via Kneser), exact $\tfrac{1}{16}$-covariance on $\vec{C}_4[H]$, and `SharpCubicHolds`, with zero motif packing. A **non-abelian / matrix Dyson–Pollard** proof (or variational proof on $2\operatorname{tr}(HXCXCX) - (\gamma - g)_+^2$) would close the entire doubly-regular case in one shot.
2. **Global Lemma B (Irregular Regularization / `N_self >= 0` — `CONJECTURED-PROMISING / OPEN`):**
   Because Barrier 10 rules out unshifted irregular `DirSUB`/`SymSUB` while keeping $N_{\text{self}}(C, x) = S_{\text{in}} + 2\sigma^2 + \langle W, \min(F, F^T) \rangle_X - Z \ge 0$ strictly positive (with $+\tfrac{3}{2}\sigma^2$ margin!), the universal regular-AND-irregular target is either:
   - proving **$N_{\text{self}}(C, x) \ge 0$** directly, or
   - proving a **regularization / variance-absorption reduction** showing that any irregular global minimizer of $D(C, x)$ (or $N_{\text{self}}$) with $D < 0$ can be reduced to $\sigma^2 = 0$ (doubly-regular), where Lemma A closes everything!

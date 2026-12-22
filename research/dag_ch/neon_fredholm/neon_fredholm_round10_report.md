# Round 10 Report: Universal Proof-or-Kill Audit of Turn 65 LP `(6)`, Exact $\Theta(n)$ Leaf-Deletion Linearization Barrier, and the Positive-Real-Axis Resolvent-Cubic Survivor

**Verification Script:** [neon_fredholm_round10_lab.py](neon_fredholm_round10_lab.py) — **EXIT CODE `0` in `1.11s`** (exact symbolic/rational + HiGHS LP + exact matrix verification; ZERO Zeno, ZERO benchmark-zoo rule tuning).

---

## Executive Ledger

| # | Result / Target | Status | Summary |
|---|---|---|---|
| **1A** | **Exact $\{0, 1\}$-Copositive Dual Anatomy of Turn 65 LP `(6)`** | **PROVED** | On regular binary half-diag $G$ ($a \ge \frac{1}{3}$), the exact LP dual of $\max_{\text{all } Q \subseteq I_\ell} \mathscr{L}(G)$ is decoupled per-pivot $\{0, 1\}$-copositive correlation $S^\ell + \Gamma^\ell$ ($\mathbf{1}_Q^T (S^\ell + \Gamma^\ell)\mathbf{1}_Q \ge 0\;\forall Q$) plus pivot-centered triangle cuts $s^\ell_{ij} + s^i_{j\ell} + s^j_{\ell i} \le 1$. Exact HiGHS duals have `min_eig(S^0 + Gam^0) = -1.48 .. -4.01` (strictly non-PSD!). Explains why Round 8's $60^\circ$ $C_6$ & Petersen duals fail LP `(6)` (blocked on active triples with sum `+3 > 1`). |
| **1B** | **Universal Locally-Linear Closure via LP `(6)` ($t \equiv 0$)** | **PROVED** | For **every** locally linear $d$-regular binary half-diag gap graph ($d \le n/3$, every edge of $G$ in $\le 1$ triangle), LP `(6)` with $t \equiv 0$ proves $D \ge \frac{3\, t(G)}{4 n^3} \ge 0$ in 4 lines (verified exact `1/288` on $L(Q_3)$). |
| **1C** | **Universal Survival Audit of $\max_{\text{all } Q} \mathscr{L}(G, x) \ge 0$** | **OPEN (UNDEFEATED)** | Zero violations across 100+ adversarial regular/inhomogeneous/soft/weight-perturbed graphs (`C_7[C_4]^hd`, `C_4[C_7]^hd`, `C_7[C_4, K_1^6]`, `K_6 x K_5` hitting exact `43/900`, supercritical $C_6(\epsilon, g_{\text{adj}})$, `K_4`-free supercritical circulants, `C_8[K_3]`, `C_9[K_3]`, `C_9[K_{2,2}]`, `2*K_{m,m,m}`, `3*K_{m,m,m}`, `Petersen[soft-2]`, `Clebsch[soft-2]`, `C_7[R, K_1^6]`, weight-perturbed inhomogeneous lifts breaking constant internal degree, + 380 evolutionary soft/binary mutations). **Exact remaining kill window identified & L4 GPU hunt specified in §4.** |
| **2** | **$\Theta(n)$ Scaling Barrier on Turn 65 §3.4 Linearized Leaf-Deletion LP** | **PROVED (BARRIER)** | Turn 65's linear upper-bound coefficients $A^+_{ji} \ge \frac{1-a}{3} = \Theta(1)$ force the linearized LP minimum to be $\Omega(1/n)$ while $B_v(0) = O(1/n^2)$, yielding exact ratios `7.33x, 14.00x, 19.33x, 22.80x, 31.07x` ($\sim 2n$) on $n = 4, 7, 10, 12, 16$. No linear $(A^+, A^-)$ relaxation can close large-$n$ deletion without preserving quadratic $L^2$ cancellation. |
| **3A** | **Exact All-$q$ Binomial Decomposition of $G_q(H_q; M)$** | **PROVED** | $q!\, G_q(H_q; M) = \sum_{j=3}^q \binom{q}{j} H_q^{q-j}\big((j-1)! T_j - b_j(a)\big)$ identically for all $q \ge 3$, where $b_j(a) = j![R^j]\mathcal{B}(R, a) \le 0\;\forall j \ge 6$. In particular, $24 G_4 = 4 H_4 D + (6T_4 - b_4)$ and $120 G_5 = 10 H_5^2 D + 5 H_5(6T_4 - b_4) + (24T_5 - b_5)$ with zero remainder! |
| **3B** | **Kills of Accretive Cubic & Coefficientwise $b_4, b_5$ Bridges** | **KILLED** | (i) $\operatorname{tr}(M^3 (I + zM)^{-1}) \ge 0$ KILLED on $C_4^{\text{hd}}$ (`-4.78e-3`), $C_7^{\text{hd}}$ (`-1.82e-3`), $C_4[C_4]^{\text{hd}}$ (`-1.54e-2`). (ii) $6 T_4 \ge b_4(a)$ and $24 T_5 \ge b_5(a)$ KILLED on 3-partite $T_3[I_8]^{\text{hd}}$ (`-1.02e-2`, `-6.46e-2`) and $T_3^{\text{0d}}$. |
| **3C** | **Positive-Real-Axis Resolvent-Cubic Inequality $2\operatorname{tr}(M_R^3) \ge \mathcal{B}'''(R, a)$** | **PROVED REDUCTION / OPEN SURVIVOR** | Setting entrywise-nonnegative $M_R = M(I - R M)^{-1} \ge 0$ ($M_R \mathbf{1} = \frac{a}{1-aR}\mathbf{1}$), $F_M'''(R) = 2\operatorname{tr}(M_R^3) \ge \mathcal{B}'''(R, a)$ on $R \in [0, R_*(a)]$ ($a R_* \le 0.58$, where $\mathcal{B}''' < 0$ beyond $R_*$) implies $F_M^{(k)}(R) \ge \mathcal{B}^{(k)}(R, a)$ for all $k \in \{0, 1, 2, 3\}$ and all $R \in [0, 1/a)$! Passed 100% of tight $D=0$, $C_\infty^a$, $T_3[I_k]^{\text{hd}}$, non-normal $C_4[T_3[I_4], C_7, C_4, C_7]$, 5,600+ circulants, and 72 BFGS runs (`0` violations). |

---

## 1. Strike 1: Exact Dual Anatomy, Universal Locally-Linear Theorem, and Adversarial Audit of Turn 65 LP `(6)`

### 1.1 [PROVED] Exact $\{0, 1\}$-Copositive Dual of All-Subset LP `(6)`
For any regular binary half-diagonal gap graph $G$ with $a \ge \frac{1}{3}$ ($\sigma = 0$, $h_+ = h = 3a - 1$), dualizing Astra Turn 65's LP `(6)` over **all $2^{|I_\ell|}$ subsets $Q \subseteq I_\ell$** gives the exact characterization:
$$\max_{\text{all } Q \subseteq I_\ell} \mathscr{L}(G) \;<\; 0$$
if and only if there exist per-pivot symmetric matrices $S^\ell_{ii} = 1$, $S^\ell_{ij} = s^\ell_{ij} \in [-1, 1]$, and $\Gamma^\ell_{ij} = \gamma^\ell_{ij} \ge 0$ ($i \ne j \in I_\ell$) satisfying:
1. **Per-pivot $\{0, 1\}$-copositivity (from $\alpha_{\ell Q} \ge 0$ for all $Q \subseteq I_\ell$):**
   $$\mathbf{1}_Q^T (S^\ell + \Gamma^\ell) \mathbf{1}_Q \;=\; |Q| + 2 \sum_{i < j \in Q} (s^\ell_{ij} + \gamma^\ell_{ij}) \;\ge\; 0 \qquad \forall\, \ell \in V,\;\; \forall\, Q \subseteq I_\ell,$$
2. **Pivot-centered oriented triangle cuts (from $t_{\{\ell, i, j\}} \in [0, 1]$, noting skew-symmetry reverses the sign from cyclic to pivot-centered coordinates):**
   $$s^\ell_{ij} + s^i_{j\ell} + s^j_{\ell i} \;\le\; 1 \qquad \forall\;\text{active distinct triple } \{\ell, i, j\},$$
3. **Strict frustration deficit:**
   $$\frac{3}{n^3}\sum_{\ell=1}^n \sum_{i \ne j \in I_\ell,\; G_{ij} = 1} (1 + s^\ell_{ij}) + \frac{6}{n^3}\sum_{\ell=1}^n \sum_{i < j \in I_\ell} \gamma^\ell_{ij} \;<\; 4 Z \;=\; \frac{24\, t(G)}{n^3}.$$

**Two Exact Consequences Verified in [neon_fredholm_round10_lab.py](neon_fredholm_round10_lab.py):**
- **Strict Non-PSD Dual Cone:** Even though LP `(6)`'s primal passed every single tested graph, its exact HiGHS dual optimizers $S^0 + \Gamma^0$ are **wildly non-PSD**: `min_eig = -4.0084` on $K_3 \square C_4$, `-1.4847` on $\operatorname{Circ}(12, [1, 2])$, `-4.0000` on $\operatorname{Circ}(16, [2, 6, 8])$, `-3.1225` on $\operatorname{Circ}(16, [1, 7, 8])$, and `-2.8230` on $\text{Prism } C_5 \square K_2$.
- **Why Round 8's $60^\circ$ $C_6$ & Petersen Kills Fail Against LP `(6)`:** In $C_6[B_m] - M$, zero cross-frustration on $B_2 - B_3 - B_4$ forces $s^0_{24} = s^2_{40} = s^4_{02} = +1 \implies s^0_{24} + s^2_{40} + s^4_{02} = +3 > 1$, violating constraint (2) on the independent triangle orbit $(B_0, B_2, B_4)$. Likewise, on the Petersen graph ($H_\ell \cong C_6$ bipartite), 20 of its 30 independent triples hit bipartite sum $+3 > 1$ (only 10 hit $-3$).

### 1.2 [PROVED] 4-Line Universal Theorem: LP `(6)` ($t \equiv 0$) Closes ALL Locally Linear Regular Graphs with $d \le n/3$
Let $G$ be any $d$-regular binary half-diagonal gap graph on $n$ vertices with $d \le n/3$ ($a \ge \frac{1}{3}$) in which **every edge lies in at most one triangle**.
- Every triangle $T = \{u, v, w\}$ of $G$ avoids $N_G[u] \cup N_G[v] \cup N_G[w]$, which has size at most $3 + 3(d - 2) = 3d - 3$, so $T$ appears in $c(T) \ge n - (3d - 3) \ge 3$ subgraphs $H_\ell = G[I_\ell]$.
- Because triangles inside each $H_\ell$ are edge-disjoint, setting $\alpha_{\ell, T} = 1$ for every triangle $T \subset H_\ell$ and $t \equiv 0$ satisfies $R^\ell_{ij} \le 1$ automatically.
- Each triangle $T \subset H_\ell$ saves $3 \cdot 6 = 18$ off-diagonal minus $3 \cdot 3 = 9$ diagonal = $+9$ in $n^3 \mathscr{L}$ (starting from $-4 n^3 Z = -24\, t(G)$):
  $$n^3 \mathscr{L} \;\ge\; -24\, t(G) + \sum_{T} 9\, c(T) \;\ge\; (27 - 24)\, t(G) \;=\; 3\, t(G) \;\ge\; 0 \;\;\Longrightarrow\;\; D \;\ge\; \frac{3\, t(G)}{4 n^3} \;\ge\; 0. \qquad \square$$
Verified exact on the line graph of the 3-cube $L(Q_3)$ ($n = 12, d = 4, t = 8, c(T) = 3$): exact all-subset LP `(6)` gives $D_{\text{lb}} = \frac{1}{288} = \frac{3 \cdot 8}{4 \cdot 12^3}$.

### 1.3 [OPEN — UNDEFEATED] Broad Adversarial Audit & Exact Kill Window
All 100+ tested graphs (both **exact all-subset** $2^{|I_\ell|}$ HiGHS for $n \le 18$ and vertex-transitive/dictionary for $n \le 36$) satisfied $\max \mathscr{L}(G, x) \ge 0$:
- **Exact scalar-tight $Z > 0$ graphs:** $C_7[C_4]^{\text{hd}}$ ($n = 28, D_{\text{sc}} = 0 \implies D_{\text{lb}} = 0$ exact), $C_4[C_7]^{\text{hd}}$ ($0$ exact), $C_7[C_4, K_1^6]$ ($n = 10$, ALL subsets, $D_{\text{lb}} = D_{\text{sc}} = +4.032234\times 10^{-4}$ exact to 10 digits!), $\operatorname{Circ}(16, [2, 6, 8])$ ($0$ exact), $\text{Prism } C_5 \square K_2$ ($0$ exact).
- **Pentagonal separation graph ($K_6 \square K_5$, Turn 65 §1.3):** LP `(6)` hits the **exact** full PSD vector optimum `43/900 = 0.04777778`!
- **Supercritical $Z > 0$, $h_+^2 \gg \frac{1}{4n^2}$ families:** $C_6(\epsilon, g_{\text{adj}})$ (all 2,048 subsets, $+2.76\times 10^{-2} .. +5.24\times 10^{-2}$), `K_4`-free supercritical circulants $\operatorname{Circ}(16..28)$ (`+1.29e-2 .. +4.94e-2`), $2 K_{m,m,m}$ & $3 K_{m,m,m}$, $C_8[K_3], C_9[K_3], C_9[K_{2,2}]$, `Petersen[soft-2]`, `Clebsch[soft-2]`, `C_7[R, K_1^6]`, and **weight-perturbed inhomogeneous lifts** breaking constant internal degree (`C_4[C_4]^hd`, `C_4[R, C_4^3]`, `C_4[C_4, C_7]^2`, `C_4[I_2, C_4, K_1, K_1]` all-subset) + 380 evolutionary soft/binary mutations (`n = 5..8`).

**Exact Remaining Kill Window:** Because $R^\ell \equiv 1, \lambda = 1, t = w$ always gives $\mathscr{L} = \sum x_i^3 - 4 h_+^2$ and $\alpha = 0$ gives $\mathscr{L} = 6\sigma^2 - 4 Z$, any counterexample to $\max_{\text{all } Q} \mathscr{L}(G, x) \ge 0$ MUST satisfy BOTH $Z > \frac{3}{2}\sigma^2$ AND $h_+^2 > \frac{1}{4}\sum x_i^3$ while exhibiting heavy edge-overlapping gap triangles (book-rich / $K_4$-free) whose dual uses non-PSD $\{0, 1\}$-copositive frustration without violating $s^\ell_{ij} + s^i_{j\ell} + s^j_{\ell i} \le 1$.

---

## 2. Strike 2A [PROVED — BARRIER]: Exact $\Theta(n)$ Scaling Barrier on Turn 65 §3.4's Linearized Leaf-Deletion LP

On Turn 65 Eq. `(18)` (deleting a reciprocal-forest leaf $v$ of mass $m = x_v$, requiring $6[E + \operatorname{tr}((CY + L/3)L^2) - m \sum y_i L_{ij} C_{jv} C_{vi}] \ge B_v > 0$), Turn 65 lines 335–341 linearizes the trace using $L = L^+ - L^-$ and $A^+_{ji} = \sum_{k \ne j} y_k (1 - C_{jk})(2 C_{ki} + 1)/3$, $A^-_{ji} = \sum_{k \ne j} y_k C_{jk}(2 C_{ki} + 1)/3$.

**Exact Scaling Barrier [PROVED]:**
1. For every $i \ne j$, $A^+_{ji} \ge \frac{1}{3}\sum_{k \ne j} y_k (1 - C_{jk}) \ge \frac{1 - a - m}{3} = \Theta(1)$ uniformly in $n$!
2. On any equalized kernel where $v$ has in-neighborhood mass $\Theta(a)$ (typical $C_{iv} = 1$), the row floor $e_i \ge 0$ forces $\sum_{i, j} y_i L^+_{ij} \ge \sum_{i \in I_v} y_i m (C_{iv} - \frac{1}{2}) = \Theta(m) = \Theta(1/n)$.
3. Hence the linearized LP minimum is **$\Omega(m) = \Omega(1/n)$**, whereas the required deletion bill $B_v = m^2(\frac{1}{4} + h - 3 P_{vv}) + (1 - 3m)\Delta_* - (1-m)(\frac{m}{2} - h)_+^2$ is **$O(m^2) = O(1/n^2)$** whenever $\Delta_* = O(1/n^2)$!

**Verified Ratios on Exact Tight Digraphs ([neon_fredholm_round10_lab.py](neon_fredholm_round10_lab.py)):**

| Digraph | $n$ | $B_v(0)$ | Turn 65 Linearized LP / $B_v(0)$ | Exact Nonlinear $\text{LHS}(C'_{\text{LP}}) / B_v(0)$ |
|---|---:|---:|---:|---:|
| $C_4^{\text{hd}}$ | 4 | `+1.172e-02` | **7.333×** | 4.000× |
| $C_7^{\text{hd}}$ | 7 | `+4.373e-03` | **14.000×** | 5.000× |
| $C_{10}^{\text{hd}}$ | 10 | `+2.250e-03` | **19.333×** | 6.000× |
| $C_4[T_3]^{\text{hd}}$ | 12 | `+2.170e-03` | **22.800×** | 13.200× |
| $C_4[C_4]^{\text{hd}}$ | 16 | `+9.155e-04` | **31.067×** | 6.800× |

*(On $C_{3k+1}^{\text{hd}}$, deleting a vertex shifts the normalized child score to exact $a' = \frac{1}{3}$ ($h' = 0$), where even the unavoidable diagonal cubic $\frac{3k}{4(3k+1)^3}$ equals $B_v(0)$, giving $\text{LHS}(C') \ge 2 B_v(0)$.)*
**Conclusion:** Any closing leaf-deletion argument MUST preserve the quadratic $O(m^2)$ cancellation of $L = L^+ - L^-$ inside $\operatorname{tr}((C Y + L/3) L^2)$ rather than dropping signs via $(A^+, A^-)$.

---

## 3. Strike 2B: Entrywise-Nonnegative Resolvent & Coffee-Drop Generating Function Bridges

### 3.1 [PROVED] Exact All-$q$ Binomial Decomposition in Terms of $b_j(a) = j![R^j]\mathcal{B}(R, a)$
From Turn 65 Eq. `(23)` ($G_q(H_q; M) = [R^q] e^{H_q R}(F_M(R) - \mathcal{B}(R, a))$), expanding both power series gives the **exact universal identity** for every $q \ge 3$:
$$q!\, G_q(H_q; M) \;=\; \sum_{j=3}^q \binom{q}{j} H_q^{q - j}\,\Big((j - 1)!\, T_j(M) - b_j(a)\Big),$$
where $b_3 = (3a - 1)^2$, $b_4 = (1 - 2a)(4a - 1)(10a - 3)$, $b_5 = 3(5a - 2)(5a - 1)(5a^2 - 5a + 1)$, and $b_j(a) \le 0$ for all $j \ge 6$ on $a \in [\frac{1}{3}, \frac{1}{2})$. In particular, with **zero remainder**:
$$24\, G_4(H_4; M) \;=\; 4 H_4\, D + \big(6 T_4 - b_4(a)\big), \qquad 120\, G_5(H_5; M) \;=\; 10 H_5^2\, D + 5 H_5\big(6 T_4 - b_4(a)\big) + \big(24 T_5 - b_5(a)\big).$$

### 3.2 [KILLED] Two Candidate Resolvent / Coefficientwise Bridges
1. **Accretive Resolvent Cubic Positivity ($\operatorname{tr}(M^3 (I + z M)^{-1}) \ge 0$ on $z \in (0, 4]$) — KILLED:** Fails on $C_4^{\text{hd}}$ (`-4.78e-3` at $z = 3$), $C_7^{\text{hd}}$ (`-1.82e-3`), $C_{10}^{\text{hd}}$ (`-1.30e-3`), and $C_4[C_4]^{\text{hd}}$ (`-1.54e-2`).
2. **Coefficientwise Dominance ($6 T_4 \ge b_4(a)$ and $24 T_5 \ge b_5(a)$) — KILLED:** Fails on 3-partite blowups $T_3[I_k]^{\text{hd}}$: `T_3[I_4]^hd` (`a = 3/8`) violates $24 T_5 \ge b_5$ (`-1.01e-2`), `T_3[I_8]^hd` (`a = 17/48`) violates BOTH $6 T_4 \ge b_4$ (`-1.02e-2`) and $24 T_5 \ge b_5$ (`-6.46e-2`), and $T_3^{\text{0d}}$ (`a = 1/3`) has $T_4 = T_5 = 0$ while $b_4(\frac{1}{3}) = \frac{1}{27}, b_5(\frac{1}{3}) = \frac{2}{27}$.

### 3.3 [PROVED REDUCTION + OPEN SURVIVOR] The Positive-Real-Axis Resolvent-Cubic Inequality
Define the **entrywise-nonnegative equalized resolvent kernel** on $R \in [0, 1/a)$:
$$M_R \;:=\; M\,(I - R M)^{-1} \;=\; \sum_{k=1}^\infty R^{k - 1} M^k \;\ge\; 0, \qquad M_R \mathbf{1} \;=\; \frac{a}{1 - a R}\,\mathbf{1}.$$
Then the third derivative of $F_M(R) = -\log\det_3(I - R M)$ is literally the **cubic trace of $M_R$**:
$$F_M'''(R) \;=\; 2\,\operatorname{tr}(M_R^3) \;\ge\; 0, \qquad F_M'''(0) - \mathcal{B}'''(0, a) \;=\; 2 T_3(M) - (3a - 1)^2 \;=\; D.$$
- **[PROVED] Compact-Interval Implication:** Because $\mathcal{B}'''(R, a) < 0$ strictly for all $a R \ge 0.58$ across $a \in [\frac{1}{3}, \frac{1}{2})$ while $2\operatorname{tr}(M_R^3) \ge 0$ unconditionally, and $\Delta(0) = \Delta'(0) = \Delta''(0) = 0$ gives $\Delta(R) = \frac{1}{2}\int_0^R (R - t)^2 \Delta'''(t)\,dt$, proving:
  $$\boxed{\quad 2\,\operatorname{tr}(M_R^3) \;\ge\; \mathcal{B}'''(R, a) \qquad \forall\, R \in [0, R_*(a)] \quad (a R_*(a) \le 0.58) \quad}$$
  immediately proves **$F_M^{(k)}(R) \ge \mathcal{B}^{(k)}(R, a)$ for all $k \in \{0, 1, 2, 3\}$ and all $R \in [0, 1/a)$**!
- **[OPEN — UNDEFEATED]:** Zero violations across all tight $D = 0$ graphs ($C_4^{\text{hd}}, C_7^{\text{hd}}, C_{10}^{\text{hd}}, C_4[C_4]^{\text{hd}}$), $C_\infty^a$, the coefficientwise-violating 3-partite family $T_3^{\text{0d}}, T_3[I_8]^{\text{hd}}, T_3[I_{20}]^{\text{hd}}$ (`+0.206 .. +0.216`), non-normal $C_4[T_3[I_4], C_7, C_4, C_7]$ (`+3.45e-3`), 5,600+ circulants ($n = 6..21$), and 72 BFGS optimizations!

---

## 4. Recommended Colab L4 GPU Follow-Up (If Desired Next)

To decisively settle **whether Turn 65 LP `(6)` holds universally or cracks in its exact remaining kill window** (before pouring weeks into an analytical Farkas proof of $\max \mathscr{L} \ge 0$), the single highest-leverage L4 GPU experiment is:
- **GPU Dual-Adversarial Search on LP `(6)` at $n = 14..30$:** Simultaneously evolve $(G, x)$ (enforcing $Z > \frac{3}{2}\sigma^2$ and $h_+^2 > \frac{1}{4}\sum x_i^3$, targeting dense book-rich / $K_4$-free regular and inhomogeneous graphs) while optimizing **non-PSD $\{0, 1\}$-copositive duals** $(S^\ell, \Gamma^\ell)$ satisfying $s^\ell_{ij} + s^i_{j\ell} + s^j_{\ell i} \le 1$ on GPU (verifying any negative candidate with exact HiGHS all-subset / MILP column-generation!).
- In parallel, attack $2\operatorname{tr}(M_R^3) \ge \mathcal{B}'''(R, a)$ on $R \in [0, 0.58/a]$ on GPU across 1,024 non-normal soft equalized kernels to test whether $F_M''' \ge \mathcal{B}'''$ is a true universal strengthened coffee-drop theorem (reducible to a single cubic trace on the nonnegative resolvent $M_R$!).

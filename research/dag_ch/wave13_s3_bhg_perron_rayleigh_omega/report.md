# Wave 13 Slot 3 (`Frontier I Wildcard — Gates 2 & 4`): The Bilateral Half-Girth Perron–Rayleigh $0\text{-}1$ Operator $\Omega_q(D)$ & Symmetric Rayleigh Non-Eulerian `CH(4)`

**Standalone Verifier:** [verify_s3_bhg_perron_rayleigh.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s3_bhg_perron_rayleigh_omega/verify_s3_bhg_perron_rayleigh.py) — deterministic, zero external I/O, `np.seterr(all="raise")`, verified via `python -u -B -W error` with **`EXIT=0`, `0` warnings, `9.14s` runtime** (all 5 suites passing).

---

## Executive Scorecard & Strategic Verdict (`CASE A — 0 VIOLATIONS`)

For any finite simple digraph $D = (V, E)$ on $n$ vertices with adjacency matrix $A$, let $(H_r(D))_{ij} := \mathbf{1}_{1 \le \mathrm{dist}_D(i, j) \le r}$ be the $r$-step reachability matrix, and define the **Bilateral Half-Girth $0\text{-}1$ Operator** (introduced in [cycle1_carbon_extremal_entropic/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_carbon_extremal_entropic/report.md), Section 2 Blueprint 4):
$$\Omega_q(D) \;:=\; I \;+\; M_q(D), \qquad M_q(D) \;:=\; H_{\lceil q/2 \rceil}(D) \;+\; H_{\lfloor q/2 \rfloor}(D)^\top.$$
On every $D \in \mathrm{QFree}(q)$, the matrices $I$, $H_{\lceil q/2 \rceil}(D)$, and $H_{\lfloor q/2 \rfloor}(D)^\top$ have **pairwise disjoint supports**, so $\Omega_q(D) \in \{0, 1\}^{n \times n}$ obeys $\Omega_q(D) \le J_n$ and **$\rho(\Omega_q(D)) \le n$ unconditionally (`BHG-UB`)**. Consequently, the **Master Conjecture `Conj BHG-PF`**
$$\rho(\Omega_q(D)) \;\ge\; q\,\delta^+(D) + 1 \quad \Longleftrightarrow \quad \rho(M_q(D)) \;\ge\; q\,\delta^+(D) \qquad \forall D \in \mathrm{QFree}(q) \tag{BHG-PF}$$
implies **FULL UNRESTRICTED ALL-$q$ `LiteralAllQCH q`** ($\delta^+(D) \le \frac{n-1}{q}$), and at every even $q = 2r$ — crucially **Unrestricted Non-Eulerian `CH(4)` at $q = 4$** — collapses to a **pure real-symmetric Rayleigh quotient**:
$$\max_{x \in \mathbb{R}_{\ge 0}^n \setminus \{0\}} \frac{2\, x^\top H_2(D)\, x}{\|x\|_2^2} \;\ge\; 4\,\delta^+(D) \qquad \forall D \in \mathrm{QFree}(4). \tag{SYM-CH4}$$

| # | Result / Target | Verdict | Scope & Key Evidence / Proof Mechanism |
|---|---|---|---|
| **G1** | **Day-1 Kill-Test Gauntlet for `Conj BHG-PF` ($q = 3..9$)** | **SURVIVED (`CASE A`, `0` violations)** | `32/32` wall benchmarks (`D58`, `D42`, `D54`, `D59`, `D40`, `W34`, `W40`, `W43`, `D30`, `D31`, `ExpTree`), `14` continuous blowup families (`42` Nelder–Mead runs), `1,360` interior-weight $c$-orbit $\mathbb{Z}_L$-lift SA lifts (`q=3..8`), `1,582` `QFree(2)` SA graphs (`>20,000` cumulative exploratory evaluations). **`0` violations** (even on unrestricted `QFree(2)` for `(SYM-CH4)`!). |
| **D1** | **Uniform Rayleigh $x = \mathbf{1}$ (`\|H_2\| >= 2nd`)** | **DISPROVED (Exact, $q = 3, 4$)** | New SC $d$-out-regular `Tree->C_d` family: `n=411` (`q=3, d=7`, exact `5586 < 5754`, `0.970803`) & `n=835` (`q=4, d=9`, exact `14742 < 15030`, `0.980838`), yet $\rho(M_4)/(4d) = 3.41658 \gg 1$. **Sharp asymptotic uniform ceiling $= 3.5\,d$** (`ratio -> 7/8 = 0.875`), matching the conditional `CH(4)` floor with **zero gap**. |
| **D2** | **Eulerian-Average $\rho(M_q\operatorname{diag}(w)) \ge q\,w^\top A w$** | **SHARP PHASE TRANSITION: PASSES $q = 4$, DISPROVED ALL $q \ge 5$** | Exact zero-float polynomial on `Eul D21(3, 3q+1)`: $\det(\lambda_0 I - Q_{q,3}) = \frac{3(78q^2 - 355q - 50)}{25} > 0$ for **ALL $q \ge 5$** (`q=5`: `0.997590`, `q=6` `D40`: `0.990290`, `q=7`: `0.983263`, `q=8`: `0.977995`), while `BHG-PF` ($\min_i (Aw)_i$) **BEATS `D40`** (`1.052183`) and holds at $q=4$ via `EQC(2)`. |
| **D3** | **Non-Eulerian $d_{\mathrm{avg}}$ & Odd-$q$ Asymmetry** | **DISPROVED / SEPARATED** | Non-Eulerian $\rho(M_4\operatorname{diag}(w)) \ge 4 w^\top A w$ fails on $C_5$ (`0.533300 < 1`). Odd-$q$ asymmetry defect $\rho(M_3) < \mathrm{avg}(M_3)$ certified on `W43 sharp(117v)` (`61.0665 < 62.0940`). |
| **D4** | **Explicit Rayleigh Vector Hierarchy for `(SYM-CH4)`** | **8 KILLED vs. 6 SURVIVING** | **8 killed** (`unif_1`, `r_Perron(A)`, `d_in`, `d_out+d_in`, `pi`, `l_Perron(A)`, `sqrt(d_in)` on 8v `QFree(4)`, `top_eig(A+A^T)` on 14v SC `QFree(4)`). **6 surviving with `0` violations** (`sqrt_pi`, `sqrt_pi_rev`, `sqrt(pi+pi_rev)`, `sqrt(l_A*r_A)`, `l_A+r_A`, `sqrt(d_out+d_in)`). |
| **T1** | **Foundational Operator Theory of $\Omega_q(D)$** | **PROVED (All $q \ge 2$)** | (a) Universal ceiling $\rho(\Omega_q) \le n$; (b) exact reversal invariance $\rho(\Omega_q(D^\top)) = \rho(\Omega_q(D))$; (c) exact reduction of arbitrary irregular `QFree(q)` to strongly connected $d$-out-regular `QFree(q)`; (d) exact discrete $\iff$ continuous blowup equivalence. |
| **T2** | **Gurvits–Sinkhorn / Parry-Entropy / `MASTER-ENT`** | **PROVED (All $q \ge 2$)** | Exact identity $\log\rho(\Omega_q) = \max_x \Phi_{\mathrm{Sink}}(\Omega_q, x) = \max_{x, Q} H(Q)$ with exact KL remainder; **Master Bilateral Entropy Theorem** $\rho(\Omega_3) \ge 1 + d_{\mathrm{geom}} + E_2$, $\rho(\Omega_4) \ge 1 + 2 E_2$ with exact TT chain-rule defect. |
| **T3** | **Unconditional Multi-Class Closures of `BHG-PF`** | **PROVED (9 Classes)** | All $q=2$; $\delta^+=1$ all $q$; **$\delta^+=2$ all even $q$** (irregular non-Eulerian); $\delta^+,\delta^-\ge 2$ all $q$; VT & Cayley all $q$; $\lceil q/2\rceil$-shortcut-free all $q$; locally $(r-1)$-ball-acyclic even $q$ (**closing ALL $\delta^+ \le 4$ non-Eulerian `QFree(4)`** + **ALL $\delta^+ \le 3$ non-Eulerian `QFree(6)`**); bounded codegree $c(v) \le \lfloor(d+1)/2\rfloor$ at $q=4$; Eulerian `EQC(2)` bridge at $q=4$. |
| **T4** | **Elementary Self-Bootstrapping Floor for ALL `QFree(4)`** | **PROVED (4 lines)** | Unconditional $\rho(\Omega_4(D)) \ge (2 + \sqrt{2})\delta^+(D) + 1 \approx 3.4142\,\delta^+(D) + 1$ for **ALL** irregular non-Eulerian `QFree(4)` (zero flag algebras / SDPs / external CH theorems); lifts to $3.4490\,\delta^+ + 1$ via `P21` (`98.5%` of the sharp $3.5 d$ uniform Rayleigh ceiling). |
| **T5** | **CROWN JEWEL: Unrestricted Non-Eulerian `(SYM-CH4)` & `CH(4)` for $\delta^+(D) = 5$** | **PROVED (All $n$, Elementary, Lean-Ready)** | **First non-uniform Rayleigh closure of unrestricted non-Eulerian `CH(4)` past the DAG-sink barrier $\delta^+ = q = 4$!** Explicit hub-boosted vector $x = \mathbf{1} + \sum_j t_j^* \mathbf{1}_{C_j}$ + exact zero-double-counting heavy-representative discharging across all 9 bad $(k, u)$-types (exact `Fraction` min margin $= +\frac{13}{32}$). |

---

## Part I. Brutal Day-1 Adversarial Kill-Test Gauntlet (`Suite 1`)

Before attempting any proof, `Conj BHG-PF` was subjected to an exhaustive adversarial stress test in both discrete unweighted form ($\rho(M_q(D)) \ge q\,\delta^+(D)$) and continuous weighted blowup form ($\rho(M_q(D)\operatorname{diag}(w)) \ge q\min_i (Aw)_i$) across $q \in \{3, 4, 5, 6, 7, 8, 9\}$.

### 1.1 Historical Wall & Killer Benchmarks (`Suite 1A`: `32/32` Passed, `0` Violations)
Every single recorded killer family from `LEADS_LEDGER.md`, `D30`–`D59`, `W34`, `W40`, `W43`, plus newly engineered distributed-expander $d$-ary out-trees (`ExpTree`), passed both `BHG-UB` ($\rho(\Omega_q) \le n$) and `BHG-PF` ($\rho(M_q) \ge q\,\delta^+$) with **zero violations**:

- **`D58` Sinkhorn / Entropic Killers:** $L_{q, k}$ for $q = 3..8$ (including $L_{4,7}, L_{4,8}, L_{5,4}, L_{6,4}$), `Greedy-Cap-TT(q, 2, 6)` ($q = 4, 5, 6$), `Bottom-TT(5, 8)` & `Bottom-TT(10, 8)` ($q = 4$), `Eul D21(2, 11)` ($q = 5$), and `Eul D21(2, 13)` ($q = 6$, exact `D40` killer — **passes `BHG-PF` at ratio `1.052183`**!).
- **`D42` / `D54` / `D59` Staircase & Blowup Killers:** `stair(9; 4, 5; 2, 15)` (`135v`, $q = 7$), `stair(5; 2, 3; 2, 17)` (`85v`, $q = 8$), `D21(3, 28)` ($q = 9$), `stair(5; 2, 3; 2, 7)` (`35v`, $q = 3$), `stair(7; 3, 4; 3, 19)` (`133v`, $q = 6$).
- **Irregular / Non-Eulerian / `CH(3)` Extremal Killers:** `W34` $W_{r, d}^{(L)}$ ($q = 3..6$), `W40` $T_{11}^{\mathrm{obs}}$ ($q = 2$), `W43 sharp` (`117v` $q = 3$ & `187v` $q = 4$), `D31` $L_4(7; 3, 3)$ ($q = 3$), `D30` (`144v`, $q = 3$), `C_5[C_5]` (`25v`, $q = 4$), and distributed-expander out-trees `ExpTree(3, 2, 4)` ($q = 4, 6$).
- **Minimum ratio across all 32 benchmarks:** **`1.000000`** (achieved with exact equality on tight circulant / lexicographic extremals such as $C_5[C_5]$).

### 1.2 Continuous Blowup Optimization (`Suite 1B`: `14` Families, `42` Runs, `0` Violations)
Because `BHG-PF` is equivalent to its continuous weighted blowup form (Theorem 1(d)), any weight vector $w \in \Delta_n$ violating $\rho(M_q(D)\operatorname{diag}(w)) \ge q\min_i (Aw)_i$ would yield an exact finite unweighted counterexample via rational scaling. On `14` high-asymmetry periodic bases (`D21(m, h)` for $q = 3..8$ and `stair` for $q = 3, 4, 6, 7, 8$), we initialized Nelder–Mead from the exact LP-equalizer $w_{\mathrm{eq}} = \arg\max_{w \in \Delta} \min_i (A_q w)_i$, from the interior blend $0.8\,w_{\mathrm{eq}} + 0.2\,\mathbf{1}/p$, and from $\mathbf{1}/p$ (`42` runs total).
- **Result:** **`min ratio = 1.000000`, `0` violations.** (Exploratory multi-restart `SLSQP` / Powell / Nelder–Mead runs on `50+` additional base digraphs also yielded `0` violations.)

### 1.3 Adversarial Simulated Annealing (`Suites 1C & 1D`: `2,942` Valid SA Trials, `0` Violations)
- **Interior-Weight $c$-Orbit $\mathbb{Z}_L$-Lift SA (`Suite 1C`):** Directly optimized the periodic lift tensor $T \in \{0, 1\}^{c \times c \times L}$ (checking exact `QFree(q)` via FFT convolution and solving the LP equalizer with strict interior floor $w_i \ge 0.2/c$) across $q \in \{3, 4, 5, 6, 7, 8\}$ (`1,360` valid lifts). **Result:** **`min ratio = 1.007975`, `0` violations.**
- **Unrestricted `QFree(2)` SA for `(SYM-CH4)` (`Suite 1D`):** Notably, the lower bound $\lambda_{\max}(H_2(D) + H_2(D)^\top) \ge 4\,\delta^+(D)$ does not even use the $3$-cycle or $4$-cycle prohibition in its statement (only `BHG-UB` uses `QFree(4)`!). Testing `(SYM-CH4)` on **unrestricted oriented digraphs `QFree(2)`** via 1-arc-rewiring SA on $(n, d) \in \{(7, 2), (9, 3), (11, 3), (13, 4)\}$ (`1,582` valid oriented digraphs) produced **`min ratio = 1.000000`, `0` violations**!

**Decision Gate Conclusion (`CASE A`):** `Conj BHG-PF` survives every single adversarial attack across $q = 3..9$ with **`0` violations** — establishing $\Omega_q(D)$ as a **live, unbroken master operator** for full unrestricted all-$q$ `LiteralAllQCH q`.

---

## Part II. Exact Zero-Float Disproofs & Structural Separations (`Suites 2 & 5`)

Even though `Conj BHG-PF` itself survived unharmed, our adversarial probe immediately discovered **four sharp structural disproofs** that rule out naive proof routes and pinpoint the exact mathematical mechanisms required.

### Disproof 1. Uniform Rayleigh $x = \mathbf{1}$ (`|H_2(D)| >= 2nd`) FAILS on Strongly Connected $d$-Out-Regular `QFree(3)` & `QFree(4)` Digraphs — Sharp Uniform Ceiling $= 3.5\,d$

A tempting first attack on `(SYM-CH4)` is to plug the uniform vector $x = \mathbf{1}$ into the Rayleigh quotient, which would require the average-second-neighborhood inequality $|H_2(D)| \ge 2 n\,\delta^+(D)$ (known as `EQC(2)` on Eulerian digraphs, open on regular digraphs). **We disprove this unconditionally on strongly connected $d$-out-regular `QFree(3)` and `QFree(4)` digraphs!**

**Construction (`Tree->C_d(q, r, depth)`):** Fix $q \in \{3, 4\}$, integer $r \ge 2$, $d := q r + 1$, $\mathrm{depth} \ge 2$, and $H := \max(q + 1, \mathrm{depth} + 3)$ cyclic layers $L_0, L_1, \dots, L_{H-1}$:
- Layer $L_0$ has size $d$ and carries the internal circulant $C_d^{1..r}$ (which is `QFree(q)` since $r \cdot q = d - 1 < d$).
- Layer $L_1$ has size $d - r$ (independent set), with complete join $L_0 \Rightarrow L_1$ (giving every vertex of $L_0$ out-degree $r + (d - r) = d$).
- Layers $L_2, \dots, L_{H - \mathrm{depth} - 1}$ are independent sets of size $d$, with complete joins $L_{k} \Rightarrow L_{k+1}$.
- Layers $L_{H - \mathrm{depth}}, \dots, L_{H-1}$ form an exact disjoint $d$-ary out-tree of sizes $d^2, d^3, \dots, d^{\mathrm{depth}+1}$ (every vertex of $L_k$ has $d$ private children in $L_{k+1}$).
- Finally, $L_{H-1} \Rightarrow L_0$ is a complete join.

**Exact Calculation:** Clearly $D \in \mathrm{QFree}(q)$ is strongly connected and $d$-out-regular. Let $M := d^{\mathrm{depth}+1} = |L_{H-1}|$ be the leaf-layer size.
- Every leaf $v \in L_{H-1}$ has $O(v) = L_0$ and $N_2^+(v) = L_1$, so $|H_2(v)| = d + (d - r) = \mathbf{2d - r}$ — a **deficit of $-r$ per leaf** (total leaf deficit $= -r M$).
- Every internal tree node at distance $t \ge 2$ layers above $L_{H-1}$ has $|H_2(v)| = d + d^2$ — a surplus of $d^2 - d$, with $M / d^t$ nodes at level $t$. The **entire $d$-ary tree expansion** contributes total surplus:
  $$\sum_{t=2}^{\mathrm{depth}} (d^2 - d)\frac{M}{d^t} \;=\; M\left(1 - \frac{1}{d^{\mathrm{depth}-1}}\right) \;<\; +1 \cdot M!$$
- For $r = 1$ ($d = q + 1$), the $-1 \cdot M$ leaf deficit is canceled by the $+1 \cdot M$ tree surplus (matching Theorem 5 at $q = 4, d = 5$!).
- For **EVERY $r \ge 2$** ($d = 4r + 1 \ge 9$ at $q = 4$; $d = 3r + 1 \ge 7$ at $q = 3$), the net leaf deficit $-(r - 1) M$ overwhelms the tree surplus!

**Exact Zero-Float Finite Witnesses (`Suite 2A`):**
1. **$q = 3$ (`Tree->C_7(3, 2, 2)`):** $d = 7$, $n = 411$, layer sizes $[7, 5, 7, 49, 343]$:
   $$|H_2(D)| = \mathbf{5586} < \mathbf{5754} = 2 n d \quad (0.970803), \qquad |M_3(D)| = \mathbf{8463} < \mathbf{8631} = 3 n d \quad (0.980535),$$
   yet $\rho(M_3(D)) / (3d) = \mathbf{2.76921} \gg 1$!
2. **$q = 4$ (`Tree->C_9(4, 2, 2)`):** $d = 9$, $n = 835$, layer sizes $[9, 7, 9, 81, 729]$:
   $$|H_2(D)| = \mathbf{14742} < \mathbf{15030} = 2 n d \quad (0.980838),$$
   yet $\rho(M_4(D)) / (4d) = \mathbf{3.41658} \gg 1$!

**Asymptotic Sharpness Theorem:** As $\mathrm{depth} \to \infty$ (with $n = M(1 + O(1/d))$) and then $r \to \infty$ (with $r/d \to 1/q$), the uniform Rayleigh quotient satisfies:
$$\frac{\mathbf{1}^\top M_4(D) \mathbf{1}}{n\, d} \;=\; \frac{2 |H_2(D)|}{n\, d} \;=\; \frac{2\bigl((2d - r) + 1 + O(1/d)\bigr)}{d} \;\longrightarrow\; 4 - \frac{2}{q} \;=\; \mathbf{3.5} \qquad \text{at } q = 4 \quad \left(\text{ratio } \frac{7}{8} = 0.875\right)!$$
This matches the conditional `CH(4)` uniform lower bound $4 - 2\alpha_4 = 3.5$ (Theorem 4) with **ZERO GAP**, proving that **non-uniform Rayleigh test vectors $x \ne \mathbf{1}$ are strictly necessary** for `(SYM-CH4)` on non-Eulerian `QFree(4)` digraphs.

---

### Disproof 2. Sharp $q = 4 \to 5$ Phase Transition for the Eulerian-Average Strengthening $\rho(M_q \operatorname{diag}(w)) \ge q\, w^\top A w$

Does `Conj BHG-PF` strengthen on **Eulerian** `QFree(q)` digraphs ($d^+(v) = d^-(v)$ for all $v$) from minimum degree $q\,\delta^+(D)$ to average degree $q\,d_{\mathrm{avg}}(D) = q \frac{|E|}{n}$ (equivalently $\rho(M_q \operatorname{diag}(w)) \ge q\,w^\top A w$ for Eulerian weights $w$)?
We prove an **exact sharp phase transition at $q = 4 \to 5$**:

- **At $q = 4$:** Every Eulerian `QFree(4)` digraph satisfying `EQC(2)` obeys $\rho(M_4(D)) \ge \frac{2|H_2(D)|}{n} \ge 4\,d_{\mathrm{avg}}(D)$ (via $x = \mathbf{1}$, or $x = w$ in weighted form), and our tests find **`0` violations** at $q = 4$ (e.g., `Eul D21(2, 9)`: $\rho(M_4)/(4 d_{\mathrm{avg}}) = 1.014910$).
- **For ALL $q \ge 5$: DISPROVED UNCONDITIONALLY WITH ZERO FLOATS!**

**Exact Proof (`Suite 2B`):** Take the unweighted Eulerian blowup `Eul D21(m, qm + 1)` with layer weights $(1, m, 1)$ per fiber ($h = qm + 1$, order $N = (m+2)(qm+1)$). Every vertex in fibers $E, L$ has $d^+ = d^- = m(m+2) + 1$, and every vertex in fiber $F$ has $d^+ = d^- = m(m+2)$, so:
$$d_{\min} = m(m + 2), \qquad d_{\mathrm{avg}} = m(m + 2) + \frac{m}{m + 2}, \qquad \lambda_0 := q\,d_{\mathrm{avg}} = q m(m + 2) + \frac{q m}{m + 2}.$$
For every $q \ge 4$, because $\lceil q/2 \rceil + \lfloor q/2 \rfloor = q$ and $E \to F \to L$ within each fiber gives exact reachability across $qm$ fibers, the $3 \times 3$ quotient matrix of $M_q$ on the $(E, F, L)$ orbits is symmetric $M_q^{(3)} = qm J_3 + J_3 - I_3$ weighted by $\operatorname{diag}(1, m, 1)$. By $E \leftrightarrow L$ symmetry, $\rho(M_q)$ is the top eigenvalue of the $2 \times 2$ matrix
$$Q_{q, m} \;=\; \begin{pmatrix} 2qm + 1 & m(qm + 1) \\ 2(qm + 1) & q m^2 \end{pmatrix}.$$
A direct exact rational expansion (`Fraction`-verified in `Suite 2B`) gives the **exact identity**:
$$\frac{\det(\lambda_0 I - Q_{q, m})}{m} \;=\; q(q - 4)\, m \;-\; (2q + 2) \;+\; \frac{q^2 m}{(m + 2)^2} \;-\; \frac{q}{m + 2}.$$
- At $q = 4$: the leading term $q(q-4)m$ vanishes and $\det(\lambda_0 I - Q_{4, m}) < 0$ for all $m \ge 1$, so $\rho(M_4) > 4\,d_{\mathrm{avg}}$.
- At **ALL $q \ge 5$** with $m = 3$ (`Eul D21(3, 3q + 1)`, order $N = 5(3q + 1)$):
  $$\det(\lambda_0 I - Q_{q, 3}) \;=\; \frac{3\bigl(78 q^2 - 355 q - 50\bigr)}{25} \;>\; 0 \qquad (\ge 15 \text{ at } q = 5),$$
  and both diagonal entries of $\lambda_0 I - Q_{q, 3}$ are strictly positive ($\lambda_0 - (6q + 1) = \frac{48q - 5}{5} > 0$, $\lambda_0 - 9q = \frac{33q}{5} > 0$). Hence both eigenvalues of $Q_{q, 3}$ lie strictly below $\lambda_0 = q\,d_{\mathrm{avg}}$, proving **$\rho(M_q) < q\,d_{\mathrm{avg}}$ unconditionally for ALL $q \ge 5$**!

**Full-Matrix Cross-Checks (`Suite 2B`):**

| Unweighted Eulerian Digraph | $q$ | $n$ | $\rho(M_q) / (q\,d_{\mathrm{avg}})$ | $\rho(M_q) / (q\,d_{\min})$ (`BHG-PF`) |
|---|---:|---:|---:|---:|
| `Eul D21(2, 9)` | 4 | 36 | `1.014910` (PASS) | `1.078342` (PASS) |
| `Eul D21(3, 16)` | 5 | 80 | **`0.997590` (KILL)** | `1.037494` (PASS) |
| `Eul D21(4, 21)` | 5 | 126 | **`0.997427` (KILL)** | `1.025133` (PASS) |
| `Eul D21(2, 13)` (exact `D40` killer!) | 6 | 52 | **`0.990290` (KILL)** | **`1.052183` (PASS — BEATS `D40`!)** |
| `Eul D21(2, 15)` | 7 | 60 | **`0.983263` (KILL)** | `1.044717` (PASS) |
| `Eul D21(2, 17)` | 8 | 68 | **`0.977995` (KILL)** | `1.039120` (PASS) |

---

### Disproof 3. Non-Eulerian Average-Degree Kill & Odd-$q$ Asymmetry Separation (`Suite 2C`)
1. **Non-Eulerian $d_{\mathrm{avg}}$ Kill:** Even at $q = 4$, dropping Eulerianity kills $\rho(M_4 \operatorname{diag}(w)) \ge 4\,w^\top A w$ already on $C_5$ with $w = (0.49, 0.49, 0.005, 0.005, 0.01)$: $\rho(M_4 \operatorname{diag}(w)) / (4\,w^\top A w) = \mathbf{0.533300} < 1$.
2. **Odd-$q$ Asymmetry Defect ($\rho(M_3) < \mathrm{avg}(M_3)$):** At odd $q$, $M_q = H_{(q+1)/2} + H_{(q-1)/2}^\top$ is non-symmetric, so $\rho(M_q)$ is **not** bounded below by its average row sum $\mathbf{1}^\top M_q \mathbf{1}/n$. On `W43 sharp(3, 4, 13, 2)` (`117v`, $d = 17$, $q = 3$), we certify $\rho(M_3) = \mathbf{61.0665} < \mathbf{62.0940} = \mathrm{avg}(M_3)$ (while `BHG-PF` still passes comfortably: $61.0665 > 51 = 3d$).

---

### Disproof 4. Explicit Rayleigh Test-Vector Hierarchy Audit for `(SYM-CH4)` (`Suite 5`)

To guide the proof attack on `(SYM-CH4)`, we audited **14 natural explicit nonnegative Rayleigh test vectors** $x(D)$ (evaluated in both unweighted and continuous weighted form $R_w(x) := \frac{2 (w \odot x)^\top H_2 (w \odot x)}{4 (\min_i (Aw)_i) \sum_i w_i x_i^2}$). **8 vectors were cleanly KILLED** by explicit finite witnesses, while **6 vectors survived with `0` violations** across all benchmarks, deep `Tree->C_d`, and $10^4:1$ skewed blowups:

| Test Vector $x$ | Status | Exact Kill Witness / Min Surviving Ratio |
|---|---|---|
| `unif_1` ($\mathbf{1}$) | **KILLED** | `0.9808` on `Tree->C_9` (`835v` SC $9$-out-reg `QFree(4)`) |
| `r_Perron(A)` | **KILLED** | `0.9808` on `Tree->C_9` (coincides with $\mathbf{1}$ on out-regular digraphs!) |
| `d_in` ($A^\top \mathbf{1}$) | **KILLED** | `0.2940` on `Tree->C_9` |
| `d_out + d_in` | **KILLED** | `0.8498` on `Tree->C_9` |
| `pi` (RW stationary $\pi$) | **KILLED** | `0.9151` on `L_{4, 7}` (`70v` `QFree(4)`) |
| `l_Perron(A)` | **KILLED** | `0.9151` on `L_{4, 7}` (coincides with $\pi$ on out-regular digraphs!) |
| `sqrt(d_in)` | **KILLED** | **`0.7737`** on 8v SC `QFree(4)` ($0{\to}1{\to}2{\to}3{\to}4{\to}0 + 2{\to}5{\to}6{\to}7{\to}0$), $w = (100,100,100,100,100,1,1000,100)$ |
| `top_eig(A + A^T)` | **KILLED** | **`0.9976`** on explicit `14v` SC `QFree(4)` bitstring (`0.9540` on `14v` non-SC `QFree(4)`) |
| **`sqrt_pi`** ($\sqrt{\pi_i / w_i}$) | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` (all benchmarks + `160` $10^4:1$ skewed blowups) |
| **`sqrt_pi_rev`** | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` |
| **`sqrt(pi + pi_rev)`** | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` |
| **`sqrt(l_A * r_A)`** (Parry $\sqrt{\ell_A r_A}$) | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` |
| **`l_A + r_A`** | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` |
| **`sqrt(d_out + d_in)`** | **SURVIVED (`0` viols)** | `min_ratio = 1.011111` |

> **Key Structural Insight:** Notice the exact pattern separating the survivors from the dead: **square-root / balanced bilinear test vectors** (`sqrt_pi`, `sqrt(l_A * r_A)`, `sqrt(d_out + d_in)`) neutralize extreme degree skew (unlike linear `pi` or `d_in`, which over-concentrate quadratic mass on high-in-degree sinks/hubs). At the same time, **all 6 surviving global vectors collapse to $\mathbf{1}$ on doubly $d$-regular `QFree(4)` digraphs**, meaning an unconditional proof for ANY of them across all $d$ would simultaneously resolve open Regular `EQC(2)`!

---

## Part III. Exact Foundational & Variational Theory of $\Omega_q(D)$ (`Suite 3`)

### Theorem 1 (Foundational Operator Theory of $\Omega_q(D)$ — All $q \ge 2$)
Let $q \ge 2$ and $D = (V, E) \in \mathrm{QFree}(q)$ on $n$ vertices.
1. **(a) Support Disjointness & Universal Ceiling (`BHG-UB`):** $I$, $H_{\lceil q/2 \rceil}(D)$, and $H_{\lfloor q/2 \rfloor}(D)^\top$ have pairwise disjoint supports. Hence $\Omega_q(D) \in \{0, 1\}^{n \times n}$ satisfies $0 \le \Omega_q(D) \le J_n$, and by Perron–Frobenius monotonicity:
   $$\rho(\Omega_q(D)) \;\le\; \rho(J_n) \;=\; n.$$
   *Proof:* $H_r(D)$ has zero diagonal since $D$ has no loops. If $(H_{\lceil q/2 \rceil})_{ij} = (H_{\lfloor q/2 \rfloor}^\top)_{ij} = 1$ for $i \ne j$, then $\mathrm{dist}_D(i, j) \le \lceil q/2 \rceil$ and $\mathrm{dist}_D(j, i) \le \lfloor q/2 \rfloor$, concatenating to a closed walk of length $2 \le \ell \le q$, which contains a directed cycle of length $\le q$, contradicting $D \in \mathrm{QFree}(q)$. $\blacksquare$
2. **(b) Exact Reversal Invariance:** For EVERY $q \ge 2$ (both even and odd!), let $D^\top$ denote the arc-reversed digraph. Since $H_r(D^\top) = H_r(D)^\top$,
   $$\Omega_q(D^\top) \;=\; I + H_{\lceil q/2 \rceil}(D)^\top + H_{\lfloor q/2 \rfloor}(D) \;=\; \Omega_q(D)^\top,$$
   and since $\rho(M^\top) = \rho(M)$:
   $$\rho(\Omega_q(D^\top)) \;=\; \rho(\Omega_q(D)) \qquad \forall q \ge 2.$$
3. **(c) Exact Reduction to Strongly Connected $d$-Out-Regular `QFree(q)`:** Let $d := \delta^+(D) \ge 1$. Arbitrarily delete excess out-arcs from every vertex with $d^+(v) > d$ to obtain a $d$-out-regular spanning subdigraph $D_1 \subseteq D$, and then restrict to a sink strongly connected component $D' := D_1[U]$ (no arcs leave $U$, so $D'$ remains $d$-out-regular and strongly connected).
   - Deleting arcs and taking induced subdigraphs preserve `QFree(q)` and entrywise decrease $H_r$, hence $\Omega_q(D') \le \Omega_q(D)|_{U \times U}$.
   - By Perron–Frobenius monotonicity, $\rho(\Omega_q(D')) \le \rho(\Omega_q(D))$, while $\delta^+(D') = d = \delta^+(D)$.
   - **Consequence:** `Conj BHG-PF` holds for ALL irregular `QFree(q)` digraphs $\iff$ it holds for all **strongly connected $d$-out-regular** `QFree(q)` digraphs!
4. **(d) Exact Continuous Blowup Equivalence:** For any base $D \in \mathrm{QFree}(q)$ on $k$ vertices and positive integer multiplicities $N = (N_1, \dots, N_k) \in \mathbb{Z}_{>0}^k$, let $D[\overline{K}_{N_1}, \dots, \overline{K}_{N_k}]$ be the independent-set blowup. Since $D \in \mathrm{QFree}(q)$, every directed path between two vertices in the same fiber $i$ has length $\ge q + 1 > \lceil q/2 \rceil$, so intra-fiber entries of $M_q(D[\overline{K}_{N_i}])$ vanish identically, while inter-fiber blocks are constant $(M_q(D))_{ij} \mathbf{1}_{N_i}\mathbf{1}_{N_j}^\top$. Therefore:
   $$\rho\bigl(\Omega_q(D[\overline{K}_{N_1}, \dots, \overline{K}_{N_k}])\bigr) \;=\; 1 + \rho\bigl(M_q(D)\operatorname{diag}(N)\bigr).$$
   By continuity and rational density, discrete `Conj BHG-PF` for all finite `QFree(q)` digraphs is **strictly equivalent** to the continuous blowup inequality $\rho(M_q(D)\operatorname{diag}(w)) \ge q\min_i (Aw)_i$ for all $D \in \mathrm{QFree}(q)$ and $w \in \Delta_k$.

---

### Theorem 2 (Exact Gurvits–Sinkhorn / Parry-Entropy / Collatz–Wielandt Equivalence & `MASTER-ENT`)
Let $D \in \mathrm{QFree}(q)$ be strongly connected ($n \ge 2$). Because $I + A \le \Omega_q(D)$ and $D$ is strongly connected, $\Omega_q(D)$ is **primitive** (irreducible and aperiodic). Let $\rho := \rho(\Omega_q(D))$ with strictly positive right/left Perron eigenvectors $r, \ell > 0$ normalized by $\ell^\top r = 1$. Define the **Parry marginal** $x^* := \ell \odot r \in \Delta_n^{\circ}$ and the **Parry Markov kernel** $Q^*_{ij} := \frac{(\Omega_q)_{ij} r_j}{\rho\, r_i}$.

1. **Exact Variational Identities (Verified to $< 10^{-11}$ in `Suite 3`):**
   $$\log \rho(\Omega_q(D)) \;=\; \max_{x \in \Delta_n} \Phi_{\mathrm{Sink}}(\Omega_q(D), x) \;=\; \max_{\substack{x \in \Delta_n,\, Q\mathbf{1}=\mathbf{1}\\ x^\top Q = x^\top,\, \operatorname{supp}(Q) \subseteq \Omega_q}} \sum_{i \in V} x_i H(Q_{i,\cdot}) \;=\; \max_{u \in \mathbb{R}_{>0}^n} \min_{i \in V} \log \frac{(\Omega_q u)_i}{u_i},$$
   where $\Phi_{\mathrm{Sink}}(K, x) := -\sum_i x_i \log(S_{ii}/x_i)$ for the unique Sinkhorn scaling $S_{ij} = u_i v_j K_{ij}$ with $S\mathbf{1} = S^\top \mathbf{1} = x$.
2. **Exact KL Remainder Formula:** For **ANY** stationary pair $(x, Q)$ with $x^\top Q = x^\top$ and $\operatorname{supp}(Q) \subseteq \Omega_q(D)$,
   $$\log \rho(\Omega_q(D)) \;-\; \sum_{i \in V} x_i H(Q_{i,\cdot}) \;=\; \sum_{i \in V} x_i D_{\mathrm{KL}}\!\bigl(Q_{i,\cdot} \,\|\, Q^*_{i,\cdot}\bigr) \;\ge\; 0,$$
   with equality if and only if $(x, Q) = (x^*, Q^*)$.
   *Proof:* Expand $\sum_{i,j} x_i Q_{ij} \log \frac{Q_{ij}}{Q^*_{ij}} = -\sum_i x_i H(Q_{i,\cdot}) + \log\rho - \sum_{i,j} x_i Q_{ij}(\log r_j - \log r_i)$, and the telescoping sum $\sum_{i,j} x_i Q_{ij}(\log r_j - \log r_i) = \sum_j x_j \log r_j - \sum_i x_i \log r_i = 0$ by stationarity $x^\top Q = x^\top$! At $(x^*, Q^*)$, $S^*_{ij} := x^*_i Q^*_{ij} = \frac{\ell_i (\Omega_q)_{ij} r_j}{\rho}$ is already a valid Sinkhorn scaling of $\Omega_q$ with marginals $x^*$ and diagonal $S^*_{ii} = x^*_i / \rho$, so $\Phi_{\mathrm{Sink}}(\Omega_q, x^*) = \log\rho$. $\blacksquare$
3. **Master Bilateral Entropy Theorem (`MASTER-ENT`):** Let $P_{ij} := A_{ij}/d^+(i)$ be the uniform random walk on strongly connected $D$, with unique stationary distribution $\pi$ and time-reversed kernel $P^*_{ij} := \frac{\pi_j P_{ji}}{\pi_i}$. Define $d_{\mathrm{geom}}(\pi) := \exp(\sum_i \pi_i \log d^+(i))$ and the $2$-step mixture entropy exponential
   $$E_2(D) \;:=\; \max_{\alpha \in [0, 1]} \exp\!\Bigl(\sum_{i \in V} \pi_i H\bigl(\alpha P_{i,\cdot} + (1 - \alpha) (P^2)_{i,\cdot}\bigr)\Bigr).$$
   Because time reversal preserves the Shannon entropy of any stationary kernel $K$ ($H_{\pi}(K^*) = H_{\pi}(K)$ since $\pi_i K_{ij} = \pi_j K^*_{ji}$ and the row entropies sum to $H(X_0, X_1) - H(X_0) = H(X_0, X_1) - H(X_1)$), combining disjointly supported blocks $I$, $K_{\mathrm{fwd}}$, and $K_{\mathrm{bwd}}^*$ with optimal mixture weights $(p_0, p_+, p_-)$ via $\max_{p \in \Delta_3} (H(p) + \sum p_a \log R_a) = \log(\sum R_a)$ immediately gives:
   $$\rho(\Omega_3(D)) \;\ge\; 1 + d_{\mathrm{geom}}(\pi) + E_2(D) \qquad (\forall D \in \mathrm{QFree}(3)), \tag{MASTER-ENT-3}$$
   $$\rho(\Omega_4(D)) \;\ge\; 1 + 2\, E_2(D) \qquad (\forall D \in \mathrm{QFree}(4)). \tag{MASTER-ENT-4}$$
   Moreover, at $\alpha = \frac{1}{2}$ (choosing $T \in \{1, 2\}$ uniformly), the exact Shannon chain rule gives:
   $$\log E_2(D) \;\ge\; H(X_T \mid X_0) \;=\; \log\bigl(2\,d_{\mathrm{geom}}(\pi)\bigr) \;+\; \frac{1}{2} I(X_1; X_2 \mid X_0) \;-\; H(T \mid X_0, X_T).$$
   In particular, **every $D \in \mathrm{QFree}(3)$ or $\mathrm{QFree}(4)$ with $I(X_1; X_2 \mid X_0) \ge 2 H(T \mid X_0, X_T)$ satisfies `BHG-PF` unconditionally** (strictly generalizing TT-free, where $H(T \mid X_0, X_T) = 0$!).

---

## Part IV. Unconditional Multi-Class Closures & Elementary Self-Bootstrapping Floor (`Suite 4`)

### Theorem 3 (Nine Unconditional Multi-Class Closures of `Conj BHG-PF`)
`Conj BHG-PF` ($\rho(\Omega_q(D)) \ge q\,\delta^+(D) + 1$) holds **unconditionally** on all nine classes below:

1. **All $q = 2$ (including continuous weighted blowups):** $\Omega_2 = I + A + A^\top$ is symmetric; plugging $x = \mathbf{1}$ gives $\rho(A + A^\top) \ge \frac{2}{n}\sum_v d^+(v) \ge 2\,\delta^+(D)$. In weighted form ($w \in \Delta_n$), similarity transforms $M_2 \operatorname{diag}(w)$ to symmetric $\operatorname{diag}(\sqrt{w})(A + A^\top)\operatorname{diag}(\sqrt{w})$, where the test vector $x = \sqrt{w}$ gives $\rho(M_2 \operatorname{diag}(w)) \ge \frac{2 w^\top A w}{\sum_i w_i} = 2\sum_i w_i (Aw)_i \ge 2\min_i (Aw)_i$!
2. **All $q \ge 2$, $\delta^+(D) = 1$:** By Theorem 1(c), reduce to a strongly connected $1$-out-regular `QFree(q)` subdigraph, which is a directed cycle $C_m$ ($m \ge q + 1$). Every vertex has row sum $q$ in $M_q(C_m)$, so $\rho(M_q(C_m)) = q = q \cdot 1$.
3. **All EVEN $q = 2r$, $\delta^+(D) = 2$ (arbitrarily irregular & non-Eulerian!):** Reduce by Theorem 1(c) to $2$-out-regular $D' \in \mathrm{QFree}(2r)$. For any $v \in V(D')$, $|H_1(v)| = 2$. Whenever $|H_k(v)| < 2r$ for $1 \le k \le r-1$, the induced digraph $D'[H_k(v)]$ has $< 2r$ vertices and no cycle of length $\le 2r$, hence is **acyclic**, so its sink $w_k$ satisfies $O(w_k) \subseteq H_{k+1}(v) \setminus H_k(v)$ (as $v \notin O(w_k)$ by $\mathrm{dist}(v, w_k) < r$), yielding $|H_{k+1}(v)| \ge |H_k(v)| + 2$. Inducting $k = 1 \dots r-1$ gives $|H_r(v)| \ge 2r$ for EVERY $v$, whence uniform Rayleigh gives $\rho(M_{2r}) \ge \frac{2}{n}\sum_v |H_r(v)| \ge 4r = 2q$!
4. **All $q \ge 2$, $\delta^+(D) \ge 2$ & $\delta^-(D) \ge 2$ (all $2$-regular `QFree(q)`):** On any $2$-regular $D \in \mathrm{QFree}(q)$, the same induction gives $|H_{\lceil q/2\rceil}(v)| \ge 2\lceil q/2\rceil$ and (on $D^\top$) $|H_{\lfloor q/2\rfloor}^\top(v)| \ge 2\lfloor q/2\rfloor$, so every row sum of $M_q$ is $\ge 2q$, giving $\rho(M_q) \ge 2q$ by Collatz–Wielandt!
5. **All $q \ge 2$, Vertex-Transitive & Finite Cayley Digraphs (Abelian & Non-Abelian):** By `P68` / `P69` (Hamidoune–Shen / Cayley distance growth), $|H_r(v)| \ge r d$ for every $r \le q$, so every row of $M_q$ has constant sum $|H_{\lceil q/2\rceil}(v)| + |H_{\lfloor q/2\rfloor}^\top(v)| \ge (\lceil q/2\rceil + \lfloor q/2\rfloor) d = q d$, whence $\rho(M_q) \ge q d$.
6. **All $q \ge 2$, $\lceil q/2\rceil$-Shortcut-Free `QFree(q)` (including TT-free `CH(3)` & `CH(4)`):** When the supports of $P, P^2, \dots, P^{\lceil q/2\rceil}$ are pairwise disjoint, the stationary kernel $Q = \frac{1}{q+1}(I + \sum_{k=1}^{\lceil q/2\rceil} P^k + \sum_{k=1}^{\lfloor q/2\rfloor} (P^*)^k)$ has disjoint blocks each of entropy $\ge \log d_{\mathrm{geom}}(\pi) \ge \log \delta^+(D)$ (via $H(P^k) \ge H(P)$ by data processing / `V59` Thm T4.4, and $H((P^*)^k) = H(P^k)$), so Theorem 2 gives $\log\rho(\Omega_q) \ge \log(q\,\delta^+(D) + 1)$!
7. **All EVEN $q = 2r$, Locally $(r-1)$-Ball-Acyclic `QFree(2r)` — Closing ALL $\delta^+ \le 4$ Non-Eulerian `QFree(4)` AND ALL $\delta^+ \le 3$ Non-Eulerian `QFree(6)`!**
   - **General Locally $(r-1)$-Ball-Acyclic Theorem:** If $D[H_{r-1}(v)]$ is acyclic for every $v \in V$, then for every $k = 1, \dots, r-1$, $D[H_k(v)]$ is acyclic, so its sink $w_k$ satisfies $O(w_k) \subseteq H_{k+1}(v) \setminus H_k(v)$, yielding $|H_r(v)| \ge r\,\delta^+(D)$ for every $v$ and hence $\rho(M_{2r}) \ge 2r\,\delta^+(D) = q\,\delta^+(D)$ by uniform Rayleigh!
   - **Corollary 7a (ALL $\delta^+(D) \le 4$ Non-Eulerian `QFree(4)`):** Reduce to $d$-out-regular $D' \in \mathrm{QFree}(4)$ with $d \le 4$ (Theorem 1(c)). Since $|O(v)| = d \le 4$ and $D' \in \mathrm{QFree}(4)$, $D'[O(v)]$ is automatically acyclic, closing ALL $\delta^+(D) \le 4$ unrestricted non-Eulerian `QFree(4)` in 5 lines! (Similarly, all $d$-regular `QFree(3)` for $d \le 3$ follow by Collatz–Wielandt.)
   - **Corollary 7b (ALL $\delta^+(D) \le 3$ Non-Eulerian `QFree(6)`):** Reduce to $3$-out-regular $D' \in \mathrm{QFree}(6)$. First $|H_1(v)| = 3 \le 6 \implies |H_2(v)| \ge 6$. Set $S := H_2(v)$; if $|S| \ge 9$ or $D'[S]$ is acyclic, $|H_3(v)| \ge 9$ immediately. Otherwise $|S| \in \{7, 8\}$ and $D'[S]$ contains a shortest (hence chordless) directed cycle $C$ of length $g \in \{7, 8\}$. If $S = C$, every $u \in C$ sends $3 - 1 = 2$ arcs outside $S$, so $|H_3(v)| \ge |S| + 2 \ge 9$. If $|S| = 8, g = 7$ with $S \setminus C = \{x\}$: either $C \not\to x$ (giving $|H_3(v)| \ge 8 + 2 = 10$), or some $u \in C$ has $u \to x$, in which case every $v' \in O(x) \cap C$ satisfies $7 - d_C(u, v') + 2 \ge 7 \implies d_C(u, v') \in \{1, 2\}$, so $|O(x) \cap C| \le 2$ and $x$ sends $\ge 1$ arc outside $S$, giving $|H_3(v)| \ge 8 + 1 = 9$. Hence $\rho(M_6) \ge 18 = 6 \cdot 3$!
8. **Bounded-Codegree `QFree(4)` (Arbitrary Transitive Triangles!):** In any $d$-out-regular $D \in \mathrm{QFree}(4)$, letting $t(v) := |E(D[O(v)])| \le \binom{d}{2}$ and $c(v) := \max_{z \in N_2^+(v)} |I_D(z) \cap O(v)|$, double-counting arcs $O(v) \to N_2^+(v)$ gives $|N_2^+(v)| \ge \frac{d^2 - t(v)}{c(v)} \ge d$ whenever $c(v) + \frac{t(v)}{d} \le d$. In particular, **$c(v) \le \lfloor (d+1)/2 \rfloor$ implies `(SYM-CH4)` and `CH(4)` unconditionally with zero restriction on transitive triangles or Eulerianity!**
9. **Eulerian `EQC(2)` Bridge at $q = 4$:** Every Eulerian `QFree(4)` digraph satisfying `EQC(2)` ($\sum_v |N_2^+(v)| \ge \sum_v d^+(v)$) — including all regular $d \le 6$, Cayley, $C_{DD}$, and `V22` rank $\le 2$ — immediately satisfies `(SYM-CH4)` via uniform Rayleigh $x = \mathbf{1}$ (even in the stronger average-degree form $\rho(M_4) \ge 4\,d_{\mathrm{avg}}$).

---

### Theorem 4 (4-Line Elementary Self-Bootstrapping Spectral Floor for ALL Unrestricted Non-Eulerian `QFree(4)`)
For **EVERY** finite `QFree(4)` digraph $D$ (arbitrarily irregular, non-Eulerian, arbitrary $n$ and $\delta^+$):
$$\rho(\Omega_4(D)) \;\ge\; (2 + \sqrt{2})\,\delta^+(D) + 1 \;\approx\; 3.41421356\,\delta^+(D) + 1.$$
*Proof (4 lines, zero external CH theorems / flag algebras / SDPs):*
1. Base step $c_0 = 2$: $\rho(M_4(D)) \ge \frac{1}{n}\mathbf{1}^\top (A + A^\top)\mathbf{1} \ge 2\,\delta^+(D)$ holds for all $D \in \mathrm{QFree}(4)$.
2. Suppose $\rho(\Omega_4(H)) \ge c_k\,\delta^+(H) + 1$ holds for all $H \in \mathrm{QFree}(4)$. By `BHG-UB`, every $H \in \mathrm{QFree}(4)$ obeys $\delta^+(H) \le \frac{|V(H)| - 1}{c_k}$.
3. Given any $D \in \mathrm{QFree}(4)$ with $d = \delta^+(D)$, reduce by Theorem 1(c) to $d$-out-regular $D' \subseteq D$. Applying the $c_k$ bound to $H_v := D'[O(v)] \in \mathrm{QFree}(4)$ (on $d$ vertices) yields $w^* \in O(v)$ with $|O(w^*) \cap O(v)| \le \frac{d-1}{c_k}$, hence $|H_2(v)| \ge d + (d - \frac{d-1}{c_k}) = (2 - \frac{1}{c_k})d + \frac{1}{c_k}$ for every $v$.
4. Uniform Rayleigh $x = \mathbf{1}$ gives $\rho(M_4(D)) \ge (4 - \frac{2}{c_k})d + \frac{2}{c_k} > (4 - \frac{2}{c_k})d$, so $c_{k+1} := 4 - \frac{2}{c_k}$ also holds. Iterating $c_0 = 2 \to 3 \to \frac{10}{3} \to \frac{17}{5} \to \cdots \uparrow c^* = 2 + \sqrt{2}$ completes the proof! $\blacksquare$

*Sharpness Remark:* Plugging `P21`'s bound $\alpha_4 = 0.275508$ into step 3 lifts uniform Rayleigh to $(4 - 2\alpha_4)d + 1 = 3.448984\,d + 1$ — already **98.5% of the sharp $3.5\,d$ uniform Rayleigh ceiling** proved tight by `Tree->C_d` (Disproof 1)! Crossing from $3.5\,d$ to $4\,d$ requires genuinely **non-uniform Rayleigh test vectors**, which we achieve next!

---

## Part V. Crown Jewel Theorem 5 — Unconditional All-$n$ Closure of Unrestricted Non-Eulerian `(SYM-CH4)` and `CH(4)` for $\delta^+(D) = 5$

Theorem 3 (Corollary 7a) closed all $\delta^+(D) \le 4$ because every $d \le 4$-vertex `QFree(4)` out-neighborhood is acyclic. At $\delta^+(D) = 5$, **$C_5$ appears inside $O(v)$ for the first time**, breaking local acyclicity and creating vertices with $|H_2(v)| = 9 < 10 = 2d$! We break through this first non-acyclic threshold **unconditionally for ALL $n$, ALL irregular non-Eulerian `QFree(4)` digraphs** via an explicit non-uniform Rayleigh perturbation + exact zero-double-counting discharging!

### Theorem 5 (Unrestricted Non-Eulerian `(SYM-CH4)` & `CH(4)` at $\delta^+(D) = 5$)
For **EVERY** finite digraph $D \in \mathrm{QFree}(4)$ with $\delta^+(D) = 5$ (no Eulerianity, no regularity, arbitrary $n$):
$$\lambda_{\max}\bigl(H_2(D) + H_2(D)^\top\bigr) \;\ge\; 20 \;=\; 4\,\delta^+(D), \qquad \text{and hence} \qquad |V(D)| \;\ge\; 21 \;=\; 4\,\delta^+(D) + 1.$$

### Complete Self-Contained Proof (Verified with Exact `Fraction` Arithmetic in `Suite 4A` & Constructively on 9 Adversarial Gadgets in `Suite 4B`)

By Theorem 1(c), replace $D$ by a strongly connected $5$-out-regular subdigraph $D' \subseteq D$ in $\mathrm{QFree}(4)$ ($\delta^-(D') \ge 1$), and write $D$ for $D'$, $M_4 := H_2(D) + H_2(D)^\top$.

#### Step 1 (Lemma 5.1 — Classification of Deficit Vertices $V_-$)
For any $v \in V$, $|O(v)| = 5$.
- If $D[O(v)]$ is acyclic, it has a sink $w^* \in O(v)$ with $O(w^*) \subseteq N_2^+(v)$, so $|H_2(v)| \ge 5 + 5 = 10$.
- Otherwise $D[O(v)]$ contains a directed cycle; since $D \in \mathrm{QFree}(4)$ and $|O(v)| = 5$, the only possibility is a **chordless spanning $5$-cycle** $D[O(v)] \cong C_5$. Every $w \in O(v)$ then has internal out-degree $1$ in $O(v)$, hence sends $4$ arcs into $N_2^+(v)$, giving $|H_2(v)| \ge 5 + 4 = 9$.

Thus $|H_2(v)| \ge 9$ everywhere, and the deficit set $V_- := \{v \in V : |H_2(v)| = 9\}$ consists precisely of those $v$ with $D[O(v)] \cong C_5$, $|N_2^+(v)| = 4$, and a **complete directed join** $O(v) \Rightarrow N_2^+(v)$.

#### Step 2 (Lemma 5.2 — Hub Rigidity, Pairwise Disjointness, & Guaranteed Surplus $|H_2(w)| \ge 11$)
Let $v \in V_-$, $C := O(v) \cong C_5$, and $Z := N_2^+(v)$ ($|Z| = 4$). For $w \in C$, write $w^+, w^{++}$ for its first and second successors along $C$.
- Because $C \Rightarrow Z$ is complete and $D$ has no $2$-cycles, **no arc goes from $Z$ to $C$**.
- Because $|Z| = 4$ and $D \in \mathrm{QFree}(4)$, **$D[Z]$ is acyclic**.
- Inside $O(w) = \{w^+\} \cup Z$, the vertex $w^+$ has internal out-degree **exactly $4$** (pointing to all of $Z$), while every $z \in Z$ has $O(z) \cap O(w) \subseteq Z$ and hence internal out-degree $\le 3$ (as $D[Z]$ is acyclic). Therefore **$w^+$ is uniquely determined by $(D, w)$ alone**!
- Consequently, if two $C_5$-hubs $O(v)$ and $O(v')$ ($v, v' \in V_-$) share a vertex $w$, they must share $w^+, w^{++}, \dots$ and hence be **identical**!
- Moreover, let $z^* \in Z$ be a sink of $D[Z]$. Since $O(z^*) \cap Z = \emptyset$ and $O(z^*) \cap C = \emptyset$, the sets $O(w)$, $O(z^*)$, and $\{w^{++}\}$ are **pairwise disjoint** subsets of $H_2(w)$ (note $w^{++} \in O(w^+) \setminus (\{w, w^+\} \cup Z)$), proving:
  $$|H_2(w)| \;\ge\; 5 + 5 + 1 \;=\; \mathbf{11} \qquad \forall w \in C.$$

Hence the distinct hubs $\{C_1, \dots, C_m\} := \{O(v) : v \in V_-\}$ are **pairwise vertex-disjoint** $5$-cycles contained in $V \setminus V_-$. Set $C := \bigsqcup_{j=1}^m C_j$, $S_j := \{v \in V_- : O(v) = C_j\}$ ($V_- = \bigsqcup_{j=1}^m S_j$), $k_j := |S_j| \ge 1$, $Z_j := O(w) \setminus \{w^+\}$ (shared by all $v \in S_j$), and $U_j := I_D(S_j) = \{u \in V : O(u) \cap S_j \ne \emptyset\}$.

#### Step 3 (Lemma 5.3 — Disjointness of $(S_j, C_j, Z_j, U_j)$ & Hub Backward Degree)
For each hub $j \in \{1, \dots, m\}$, the four sets $S_j, C_j, Z_j, U_j$ are **pairwise disjoint**:
- $S_j \cap C_j = \emptyset$ ($C_j \cap V_- = \emptyset$), $C_j \cap Z_j = \emptyset$ (definition), $S_j \cap Z_j = \emptyset$ ($v \in S_j \cap Z_j \implies v \to w \to v$ for $w \in C_j$, $2$-cycle).
- $U_j \cap S_j = \emptyset$ ($u \in S_j \implies O(u) = C_j$, disjoint from $S_j$), $U_j \cap C_j = \emptyset$ ($u \to v \to u$, $2$-cycle), $U_j \cap Z_j = \emptyset$ ($u \to v \to w \to u$, $3$-cycle).

Thus for every $w \in C_j$, the sets $S_j$, $U_j$, and $\{w^-, w^{--}\} \subset C_j$ are pairwise disjoint subsets of $H_2^\top(w)$ (via $v \to w$, $u \to v \to w$, $w^- \to w$, $w^{--} \to w^- \to w$), yielding $|H_2^\top(w)| \ge k_j + |U_j| + 2$.

#### Step 4 (Lemma 5.4 — Explicit Hub-Boosted Rayleigh Test Vector $x = \mathbf{1} + \sum_{j=1}^m t_j^* \mathbf{1}_{C_j}$)
Define the **nonnegative vertex excess** $e(v) \ge 0$ by
$$e(v) := \begin{cases} 0 & v \in V_-, \\ |H_2(v)| - 11 & v \in C, \\ |H_2(v)| - 10 & v \in V \setminus (V_- \cup C). \end{cases}$$
Then $\mathbf{1}^\top (M_4 - 20I)\mathbf{1} = 2\sum_{v \in V}(|H_2(v)| - 10) = 2\sum_{v \in V} e(v) + 2\sum_{j=1}^m (5 - k_j)$ holds **identically**.
Now set $x := \mathbf{1} + \sum_{j=1}^m t_j \mathbf{1}_{C_j}$ with $t_j \ge 0$. Expanding $x^\top (M_4 - 20I) x$:
- **Cross-hub terms ($j \ne j'$):** $t_j t_{j'} \mathbf{1}_{C_j}^\top M_4 \mathbf{1}_{C_{j'}} \ge 0$ (entrywise nonnegative; dropped!).
- **Intra-hub quadratic term ($j = j'$):** On $C_j \cong C_5$, every pair of distinct vertices lies at directed distance $1$ or $2$ in one direction, so $(M_4)|_{C_j \times C_j} = J_5 - I_5$, giving $\mathbf{1}_{C_j}^\top (M_4 - 20I) \mathbf{1}_{C_j} = 20 - 100 = \mathbf{-80}$ identically.
- **Linear term:** For each $w \in C_j$, $((M_4 - 20I)\mathbf{1})_w = |H_2(w)| + |H_2^\top(w)| - 20 \ge 11 + (k_j + |U_j| + 2) - 20 = k_j + |U_j| - 7$ (leaving $e(w)$ untouched!). Summing over the $5$ vertices of $C_j$ gives $2 t_j \mathbf{1}_{C_j}^\top (M_4 - 20I)\mathbf{1} \ge 10 t_j (k_j + |U_j| - 7)$.

Optimizing $10 t_j(k_j + |U_j| - 7) - 80 t_j^2$ over $t_j \ge 0$ at $t_j^* := \max\!\left(0,\, \frac{k_j + |U_j| - 7}{16}\right)$ yields the **exact master lower bound**:
$$x^\top (M_4 - 20 I) x \;\ge\; 2\sum_{v \in V} e(v) + \sum_{j=1}^m \phi(k_j, |U_j|), \qquad \phi(k, u) := 2(5 - k) + \frac{5}{16}\max(0, k + u - 7)^2.$$

#### Step 5 (Lemma 5.5 — Exact Complete Classification of the 9 Bad Hub Types $\mathcal{B}$)
Because $D$ is strongly connected ($\delta^- \ge 1$) and $5$-out-regular, $|U_j| \ge \lceil k_j / 5 \rceil$.
- **All $k \le 5$:** $2(5 - k) \ge 0 \implies \phi(k, u) \ge 0$.
- **All $k \ge 11$:** Since $u \ge k/5$ and $\phi(k, u)$ increases in $u$ for $k + u \ge 7$,
  $$\phi(k, u) \;\ge\; \phi(k, k/5) \;=\; \frac{36 k^2 - 580 k + 2025}{80} \;\ge\; \frac{1}{80} \;>\; 0 \qquad (\forall k \ge 11).$$
- **All $k \in \{6..10\}$ with $u \ge 4$:** $\phi(k, 4) = \frac{5k^2 - 62k + 205}{16} = \frac{5(k - 31/5)^2 + 64/5}{16} > 0$.
- **Remaining pairs ($k \in \{6..10\}, u \in \{2, 3\}$):** $\phi(10, 3) = +\frac{5}{4} > 0$, leaving **EXACTLY 9 bad $(k, u)$-types** $\mathcal{B} := \{j : \phi(k_j, |U_j|) < 0\}$ with half-deficit $D_j := -\phi(k_j, |U_j|)/2$:

| $(k_j, |U_j|)$ | $(6, 2)$ | $(7, 2)$ | $(8, 2)$ | $(9, 2)$ | $(10, 2)$ | $(6, 3)$ | $(7, 3)$ | $(8, 3)$ | $(9, 3)$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $D_j = -\phi/2$ | $27/32$ | $44/32$ | **$51/32$** | $48/32$ | $35/32$ | $12/32$ | **$19/32$** | $16/32$ | $3/32$ |

Thus $\frac{1}{2}\,x^\top (M_4 - 20I) x \ge \sum_{v \in V} e(v) - \sum_{j \in \mathcal{B}} D_j$. If $\mathcal{B} = \emptyset$, we are already done!

#### Step 6 (Lemma 5.6 — Exact Zero-Double-Counting Heavy-Representative Discharging)
For every $j \in \mathcal{B}$, $|U_j| \le 3$, which immediately implies two key facts:
1. **$U_j \cap (V_- \cup C) = \emptyset$:** If $u \in U_j \cap S_{j'}$, then $O(u) = C_{j'}$ cannot intersect $S_j \subseteq V_-$. If $u \in U_j \cap C_{j'}$, then $O(u) \cap S_j \subseteq Z_{j'}$ (since $u^+ \in C_{j'}$), and completeness of $C_{j'} \Rightarrow Z_{j'}$ forces $C_{j'} \subseteq U_j$, contradicting $|U_j| \le 3 < 5$!
2. **$D[U_j]$ is acyclic** (as $|U_j| \le 3 < 5$ and $D \in \mathrm{QFree}(4)$). Moreover, for EVERY hub $j_0 \in \{1, \dots, m\}$, **$(C_{j_0} \cup Z_{j_0}) \cap \bigsqcup_{j \in \mathcal{B}} S_j = \emptyset$** (if $v \in Z_{j_0} \cap S_j$, then $C_{j_0} \subseteq U_j$, contradicting $U_j \cap C = \emptyset$).

For each $j \in \mathcal{B}$, let $a(u, j) := |O(u) \cap S_j|$, $a_j^* := \max_{u \in U_j} a(u, j) \ge \lceil k_j / |U_j| \rceil$, and pick ONE representative $u_j^* \in U_j^{\max} := \{u \in U_j : a(u, j) = a_j^*\}$ that is a **source** in the acyclic digraph $D[U_j^{\max}]$.
Set $H := \{u_j^* : j \in \mathcal{B}\} \subseteq V \setminus (V_- \cup C)$ and $B(u) := \{j \in \mathcal{B} : u_j^* = u\}$ ($\mathcal{B} = \bigsqcup_{u \in H} B(u)$).
For each hub $j'$, fix ONE canonical vertex $y_{j'} \in C_{j'}$. For each $u \in H$, pick one in-neighbor $y_0(u) \in I_D(u)$ (possible by strong connectivity), and apply the **Hub-Redirection Rule**: if $y_0(u) \in C_{j'}$ for some $j'$, then $u \in Z_{j'}$ (as $H \cap C = \emptyset$) and $C_{j'} \Rightarrow Z_{j'}$ is complete, so set $y(u) := y_{j'}$; otherwise set $y(u) := y_0(u)$.

Let $Y := \{y(u) : u \in H\}$, and partition $\mathcal{B} = \bigsqcup_{y \in Y} J_y$ where $J_y := \bigsqcup_{u \in H: y(u)=y} B(u)$.
- Note **$Y \cap V_- = \emptyset$** (if $y \in S_{j'}$, then $O(y) = C_{j'}$, contradicting $H \cap C = \emptyset$).
- By Hub-Redirection, $Y$ contains **at most one vertex** of each $C_{j'}$, so the receiver blocks $P(y) := C_{j'}$ (if $y = y_{j'} \in C_{j'}$) and $P(y) := \{y\}$ (if $y \notin C$) are **pairwise disjoint** subsets of $V \setminus V_-$. Thus $\sum_{v \in V} e(v) \ge \sum_{y \in Y} \sum_{v \in P(y)} e(v)$ with **ZERO double-counting**!

Fix any $y \in Y$, and set $W_y := O(y) \cap \bigcup_{j \in J_y} U_j$ ($u_j^* \in W_y$ for all $j \in J_y$), $w_j := |O(y) \cap U_j| \in \{1, \dots, |U_j|\}$, $T_j := \bigcup_{u \in O(y) \cap U_j} (O(u) \cap S_j) \subseteq S_j$, $c_j := |T_j|$, and $T_y := \bigsqcup_{j \in J_y} T_j$ (disjoint since $S_j$ are disjoint). Note $|W_y| \le \sum_{j \in J_y} w_j$.
- **Arithmetic Fact (`Fraction`-certified in `Suite 4A`):** For EVERY $(k_j, |U_j|) \in \mathcal{B}$ and EVERY $w_j \in \{1, \dots, |U_j|\}$, we have $c_j - w_j \ge \max\!\left(1,\, D_j + \frac{13}{32}\right)$!
  *(Check: $w_j = 1 \implies c_j = a_j^* \ge \lceil k_j/|U_j|\rceil$; $w_j = |U_j| \implies c_j = k_j$; intermediate $w_j = 2, |U_j| = 3 \implies c_j \ge \max(a_j^*, k_j - a_j^*) \ge 3$ for all $k_j \in \{6..9\}$!)*

Now verify $\sum_{v \in P(y)} e(v) > \sum_{j \in J_y} D_j$ in all **three exhaustive cases** for $y \in Y$:

1. **Case 1 ($y \notin C$ and $O(y) \cap \bigsqcup_{j \in J_y} S_j = \emptyset$):**
   Then $T_y \subseteq N_2^+(y)$. Let $R_y := O(y) \setminus W_y$ ($|R_y| = 5 - |W_y|$). If $R_y \ne \emptyset$, then $|R_y| \le 4$ implies $D[R_y]$ is acyclic with a sink $r^* \in R_y$. Because $r^* \notin W_y$, $r^* \notin U_j$ for all $j \in J_y$, so **$O(r^*) \cap T_y = \emptyset$**! Also $O(r^*) \cap R_y = \emptyset$ and $y \notin O(r^*)$, so $|O(r^*) \setminus O(y)| \ge 5 - |W_y|$ disjoint from $T_y$ and $O(y)$ (and if $R_y = \emptyset$, $5 - |W_y| = 0$ holds trivially!). Thus:
   $$e(y) = |H_2(y)| - 10 \;\ge\; 5 + \sum_{j \in J_y} c_j + (5 - |W_y|) - 10 \;\ge\; \sum_{j \in J_y}(c_j - w_j) \;\ge\; \sum_{j \in J_y}\!\left(D_j + \frac{13}{32}\right) \;>\; \sum_{j \in J_y} D_j.$$
2. **Case 2 ($y = y_{j'} \in C_{j'}$):**
   Since $U_j \cap C = \emptyset$, automatically $O(y) \cap \bigsqcup_{j \in J_y} S_j = \emptyset$, $T_y \subseteq N_2^+(y)$, and $W_y \subseteq Z_{j'}$ ($1 \le |W_y| \le 4$).
   - **Subcase 2a ($|W_y| \le 3$):** $Z_{j'} \setminus W_y$ is nonempty and acyclic; its sink $r^*$ obeys $O(r^*) \cap (C_{j'} \cup (Z_{j'} \setminus W_y) \cup T_y) = \emptyset$, so $O(y)$, $T_y$, $O(r^*) \setminus O(y)$ ($\ge 5 - |W_y|$), and $\{y^{++}\}$ are pairwise disjoint in $H_2(y)$, giving $e(y) = |H_2(y)| - 11 \ge \sum_{j \in J_y}(c_j - w_j) > \sum_{j \in J_y} D_j$.
   - **Subcase 2b ($|W_y| = 4$, i.e., $W_y = Z_{j'}$):** Since $|U_j| \le 3 < 4$, we MUST have $|J_y| \ge 2$! Moreover, **EVERY** vertex $w \in C_{j'}$ has $Z_{j'} \subseteq O(w)$, hence $O(w)$, $T_y$, and $\{w^{++}\}$ are pairwise disjoint in $H_2(w)$, giving $e(w) \ge (5 + \sum c_j + 1) - 11 \ge \sum_{j \in J_y}(c_j - w_j) - 1$. Summing over all $5$ exclusive vertices of $P(y) = C_{j'}$:
     $$\sum_{w \in C_{j'}} e(w) \;\ge\; 5\sum_{j \in J_y}(c_j - w_j) - 5 \;\ge\; \sum_{j \in J_y}\!\left(D_j + \frac{13}{32}\right) + 4 \cdot 2 - 5 \;>\; \sum_{j \in J_y} D_j + 3.$$
3. **Case 3 ($y \notin C$ and $O(y) \cap S_{j_0} \ne \emptyset$ for some $j_0 \in J_y$):**
   Pick $v_0 \in O(y) \cap S_{j_0}$. Then $C_{j_0} = O(v_0) \subseteq H_2(y)$.
   - If $O(y) \cap C_{j_0} = \emptyset$, then $C_{j_0} \subseteq H_2(y) \setminus O(y)$ gives $5$ vertices.
   - If $O(y) \cap C_{j_0} \ne \emptyset$, pick $w \in O(y) \cap C_{j_0}$; then $C_{j_0} \cup Z_{j_0} \subseteq H_2(y)$ has size $9$, and since $v_0 \in O(y) \cap S_{j_0}$ and $u_{j_0}^* \in O(y) \cap U_{j_0}$ are disjoint from $C_{j_0} \cup Z_{j_0}$, at most $5 - 2 = 3$ vertices of $O(y)$ lie in $C_{j_0} \cup Z_{j_0}$, giving $|(C_{j_0} \cup Z_{j_0}) \setminus O(y)| \ge 9 - 3 = 6 > 5$ vertices!
   - By Fact 2 above, $(C_{j_0} \cup Z_{j_0})$ is **disjoint from $\bigsqcup_{j \in J_y} S_j$**, hence disjoint from every $T_j \setminus O(y)$.
   - For each $j \in J_y$, let $s_j := |O(y) \cap S_j|$ and $q_j := |T_j \setminus O(y)| \ge |(O(u_j^*) \cap S_j) \setminus O(y)|$:
     - If $s_j = 0$: $q_j \ge a_j^* \ge D_j + \frac{45}{32}$.
     - If $s_j \ge 1$ and $|U_j| = 2$: then $U_j = \{y, u_j^*\}$ covers all of $S_j$, and since $u_j^* \in O(y) \setminus S_j$ we have $s_j \le 4$, so $q_j = k_j - s_j \ge k_j - 4 \ge D_j + \frac{37}{32}$ (for all $k_j \in \{6..10\}$).
     - If $s_j \ge 1$ and $|U_j| = 3$: then $y \in U_j$ and $y \to u_j^*$; because $u_j^*$ is a **source** in $U_j^{\max}$, $y \notin U_j^{\max}$, so $s_j \le a_j^* - 1$, giving $q_j \ge a_j^* - s_j \ge 1 \ge D_j + \frac{13}{32}$ (for all $k_j \in \{6..9\}$)!
   - Hence $e(y) = |H_2(y)| - 10 \ge 5 + 5 + \sum_{j \in J_y} q_j - 10 \ge \sum_{j \in J_y}(D_j + \frac{13}{32}) > \sum_{j \in J_y} D_j$!

Summing over all $y \in Y$ yields $x^\top (M_4 - 20I) x \ge 0$ (strictly $> 0$ whenever $\mathcal{B} \ne \emptyset$), proving $\lambda_{\max}(M_4) \ge 20$! $\blacksquare$

---

## Part VI. Surviving Open Frontier & Lean 4 Formalization Blueprint

### 6.1 Three Sharpened Open Targets
1. **Master Conjecture `Conj BHG-PF` (All $q \ge 3$, Unbroken):** $\rho(\Omega_q(D)) \ge q\,\delta^+(D) + 1$ for all $D \in \mathrm{QFree}(q)$.
2. **Unrestricted `QFree(2)` `(SYM-CH4)` (Even Stronger!):** $\lambda_{\max}(H_2(D) + H_2(D)^\top) \ge 4\,\delta^+(D)$ survived `0` violations across all `1,582` `QFree(2)` SA graphs (`Suite 1D`)! Notice that `QFree(2)` has **zero girth constraint beyond orientation** — proving this directly via spectral / Rayleigh methods would automatically prove unrestricted non-Eulerian `CH(4)` as a 1-line corollary via `BHG-UB`!
3. **Six Surviving Explicit Rayleigh Vectors for `(SYM-CH4)` (`Suite 5B`):** `sqrt_pi`, `sqrt_pi_rev`, `sqrt(pi + pi_rev)`, `sqrt(l_A * r_A)`, `l_A + r_A`, and `sqrt(d_out + d_in)` all survive with `0` violations. Proving the $\delta^+ = 6, 7, 8$ non-Eulerian closures via the exact hub-boosting + heavy-representative discharging engine of Theorem 5 (where for $d \le 8$, $C_5, C_6, C_7, C_8$ hubs all have $r = 1$ so `Tree->C_d` still balances!) is the immediate next constructive strike before the $d = 9$ (`Tree->C_9`) regime.

### 6.2 Lean 4 Module Blueprint (`BilateralHalfGirthOmega.lean` — Not Yet Written)
All five theorems proved in this report are elementary, finite-combinatorial, and directly formalizable in Lean 4 without external libraries:
1. `BHG.support_disjoint` & `BHG.perron_le_card` (Theorem 1(a) — `BHG-UB` via Collatz–Wielandt upper bound `M * 1 <= n * 1` on $0\text{-}1$ matrix $\Omega_q \le J_n$).
2. `BHG.rev_invariance` & `BHG.reduce_out_regular_sc` (Theorem 1(b)–(c) — arc-pruning + sink SCC monotonicity).
3. `BHG.sym_rayleigh_ch4` (Even-$q$ reduction: $\exists x \ge 0,\, x \ne 0,\, 2 x^\top H_2 x \ge 4 d \|x\|_2^2 \implies n \ge 4d + 1$, requiring **zero spectral theory** — just Cauchy–Schwarz $( \sum x_i )^2 \le n \sum x_i^2$ applied to $x^\top \Omega_4 x \le x^\top J_n x = (\sum x_i)^2$!!).
   > **Lean 4 Bonus:** Notice that **for ALL even $q = 2r$**, proving `LiteralAllQCH (2r)` via `(SYM-CH2r)` does **NOT EVEN NEED Perron–Frobenius or eigenvalues**! For ANY $x \in \mathbb{R}_{\ge 0}^n \setminus \{0\}$:
   > $$(2r\,\delta^+ + 1)\|x\|_2^2 \;\le\; x^\top \Omega_{2r} x \;\le\; x^\top J_n x \;=\; \Bigl(\sum_{i \in V} x_i\Bigr)^2 \;\le\; n\,\|x\|_2^2 \;\implies\; n \;\ge\; 2r\,\delta^+ + 1!$$
   > **Three lines of Cauchy–Schwarz (`Finset.sq_sum_le_card_mul_sum_sq`) in Lean 4!!**
4. `BHG.bootstrap_2_add_sqrt2` (Theorem 4: 15-line induction giving $n \ge (2 + \sqrt{2})\delta^+ + 1$ for all `QFree(4)`).
5. `BHG.ch4_delta_le_4` & `BHG.ch4_delta_5` (Theorem 3 Corollary 7a & Crown Jewel Theorem 5: full unconditional Lean 4 proof of `LiteralAllQCH 4` for ALL $\delta^+(D) \le 5$ using only `Finset.sq_sum_le_card_mul_sum_sq` and exact rational discharging!).

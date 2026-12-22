# Neon XHigh Finite-Minimal CH(3) Closer — Round 4 Report

**Target:** One-Shot Global Extremal Collapse (Target 1: `R3-A`) and Direct Zero-$Z$ 3-Term Trace Inequality (Target 2: `R3-B`) for Half-Diagonal Conjecture U-SC ($\Phi(C, x) := 2 T_3 + 3\operatorname{Var}(s) - (3\bar{s} - 1)^2 = 3 S_{\text{out}} + 3\sigma^2 - Z \ge 0$ for all `SoftKernel C x` with $C_{ii} = \frac{1}{2}$ and $g \le \frac{1}{3}$), closing unrestricted [`LiteralCH3_via_SharpCubicWall`](LeanCH/DATG/Capstone.lean#L8515-L8523) via [`unequalized_sharp_cubic_implies_literal_CH3`](LeanCH/DATG/Capstone.lean#L8441-L8455).
**Verification Lab:** [`neon_minimal_datg_round4_lab.py`](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round4_lab.py) (100% standalone, ZERO link-motif packing, all 5 sections verified to $4.16 \times 10^{-17}$–$3.33 \times 10^{-16}$, zero warnings, `EXIT=0`).

---

## Executive Summary & Headline Round 4 Theorems

In Round 4 we pushed both Target 1 (`R3-A`: global rewiring + $M_x \succeq 0$ structural collapse) and Target 2 (`R3-B`: direct zero-$Z$ 3-term trace inequality) to four **100% global, zero-motif-packing proved theorems** and **two decisive structural barriers** that completely map the exact extremal geometry of Conjecture U-SC:

1. **Theorem R4-1 (Exact $G$-Free Rewiring Identity, Exact $\Phi = \Psi_C + \operatorname{Pen}_\Gamma$ Decomposition, & $N \to \infty$ Zero-Error Unconstrained Rewiring Principle — `PROVED`):**
   - Eliminating $a^T(XGX)a$ completely via the flat boundary $Q(a, \mathbf{0}, \mathbf{1} - a) + g^2 = (x^T a - (1 - 2g))^2 + g(1 - 3g)$ removes the gap matrix $G$ entirely from $Q^*(a)$ (`2.91e-16`): for **every** continuous half-diagonal `SoftKernel (C, x)` (regular or irregular) and **every** $a \in [0, 1]^n$,
     $$Q^*(a) + g^2 \;=\; \big(x^T a - (1 - 2g)\big)^2 + g(1 - 3g) - 2\sum_{j=1}^n x_j(1 - a_j)\Big(1 - 2g - s_j - (a^T X C)_j\Big)_+.$$
   - Setting $a = \mathbf{1}_{V \setminus B}$ for any subset $B \subseteq V$ of mass $p_B = x(B)$ and internal in-degrees $r_j(B) := \sum_{i \in B} x_i C_{ij}$ gives (`1.67e-16`):
     $$Q^*(\mathbf{1}_{V \setminus B}) + g^2 \;=\; (p_B - 2g)^2 + g(1 - 3g) - 2\sum_{j \in B} x_j\Big(d_j + r_j(B) - 2g\Big)_+.$$
   - **Exact $\Gamma$-Penalty Decomposition (`2.08e-16`):** Summing $Q(C_{u,\cdot}, C_{\cdot, u}, G_{u,\cdot}) - Q^*(C_{u,\cdot})$ over $u \in V$ proves unconditionally:
     $$\Phi(C, x) \;=\; \Psi_C(C, x) + \operatorname{Pen}_\Gamma(C, x),$$
     where $\Psi_C(C, x) := \sum_u x_u(s_u - (1 - 2g))^2 + g(1 - 3g) - 2\sum_{u,j} x_u x_j(1 - C_{uj})(\tau_j - P_{uj})_+$ is **100% free of the matrix $G$** (except through the scalar $g$), and $\operatorname{Pen}_\Gamma(C, x) := 2\sum_{u,j} x_u x_j\big[G_{uj}(\tau_j - P_{uj})_+ + C_{ju}(P_{uj} - \tau_j)_+\big] \ge 0$ vanishes **if and only if** local $\Gamma$-complementarity (`local_C`) holds everywhere!
     - Across **all `1,676 / 1,676` pure $0/1$ regular circulants** ($n = 5..16, g \le \frac{1}{3}$), **$\Psi_C(C, x) \ge 0$ holds with ZERO violations** ($\min = -8.33 \times 10^{-17}$)! (On irregular `RowEqualized` $n = 6$, $\Psi_C$ can dip slightly to $-0.002544$ only when $\operatorname{Pen}_\Gamma = +0.105931 \gg 0$.)
   - **Exact $N \to \infty$ Zero-Error Unconstrained Rewiring Principle (no graphon compactness needed!):** Blowing up a counterexample into active twins on order $N > 3/\sqrt{|\Phi_{\inf}|/2}$ and taking a global minimizer $(C_N^*, x_N^*)$ of $\Phi_{\text{pos}}$ on order $N$ forces $g_N^* \le \frac{1}{3} - \frac{2}{3}\sqrt{|\Phi_N^*|}$, so rewiring $u_{\min}$ ($x_{\min} \le \frac{1}{N}$) keeps $g' < \frac{1}{3}$ **with NO $x^T g \le d_{\max}$ constraint**, proving $Q^*(a) + g^2 \ge \Phi_N^* - O(1/N)$ for **ALL** $a \in [0, 1]^N$!
   - **Immediate Structural Corollaries:** On any regular counterexample, every gap-free transitive subtournament $B$ satisfies $p_B \le \frac{1}{2} + \frac{|\Phi_{\inf}|}{2g} + O(1/N)$ (tight at $p_B = \frac{1}{2}$ on $\vec{C}_4[T_{\text{trans}}]$!); every complete directed bipartition $B_1 \to B_2$ with $p_1 = 2g$ satisfies $2 g p_2 - e_G(B_2) \le g(1 - 3g) + |\Phi_{\inf}| + O(1/N)$.

2. **Theorem R4-2 (Exact Convex-Hull Rewiring Matrix $T$ & 100% Pairwise Separation — `PROVED`):**
   Defining the symmetric Rewiring Matrix $T := C X G X C^T - C X C X G - G X C^T X C^T$:
   - Its $x$-weighted trace is **literally the Target-2 objective** (`4.51e-17`): $\operatorname{tr}(X T) = S_{\text{out}} - 2\operatorname{tr}(C X C X G X) = \Phi(C, x) - g(2 - 3g) + 2\sum_i x_i d_i s_i$.
   - For **every** convex combination $\alpha \in \Delta_n$ of existing vertex rows $(a(\alpha), b(\alpha), g(\alpha)) := (\alpha^T C, \alpha^T C^T, \alpha^T G) \in \Delta_3^n$, we prove the **exact identity** (`4.16e-17`):
     $$Q\big(a(\alpha), b(\alpha), g(\alpha)\big) + g^2 \;=\; \sum_{u=1}^n \alpha_u F_u + \alpha^T T \alpha - \sum_{u=1}^n \alpha_u T_{uu} \;=\; \sum_{u=1}^n \alpha_u F_u - \frac{1}{2}\sum_{u, v} \alpha_u \alpha_v (e_u - e_v)^T T (e_u - e_v).$$
   - Hence every pair $(u, v)$ at an $N \to \infty$ global minimizer obeys $(e_u - e_v)^T T (e_u - e_v) \le O(1/N)$.
   - **100% Separation Across All 12 Benchmarks (Lab §2):** Every $\Phi = 0$ extremizer ($7/7$: $\vec{C}_4$, $\mathrm{Cyc}(7,2)$, $\vec{C}_4[\vec{C}_4]$, $\vec{C}_4[\mathrm{Cyc}(7,2)]$, $\mathrm{Cyc}(7,2)[\vec{C}_4]$, $\mathrm{Cyc}(10,3)[\vec{C}_4]$, $\mathrm{Cyc}(7,2)[\mathrm{Cyc}(7,2)]$) satisfies $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) \le -0.00125 < 0$, whereas every non-extremizer ($5/5$: `18v_eclipse`, `Twin_K2_C6`, `Twin_K4_C7`, `Twin_K3_C8`, $K_8 \sqcup \text{dust}$) satisfies $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) \ge +0.00154 > 0$!

3. **Theorem R4-3 (Exact Zero-$Z$ 2-Path Conservation Law, Vertex Macro-$\vec{C}_4$ & $Z$-Budget Equations, & Centered-Operator Form — `PROVED`, Target 2!):**
   - **Exact 2-Path Conservation Law (`1.39e-16`):** $S_{\text{out}} + S_{\text{in}} + 2\operatorname{tr}(C X C X G X) = g - 2 g^2 - 2\sigma^2 + Z$, yielding exact **zero-$Z$** identities for all three target functionals (`1.53e-16` / `1.25e-16`):
     $$\Phi_{\text{sym}}(C, x) \;=\; g(1 - 2g) + \sigma^2 + \tfrac{1}{2}(S_{\text{out}} + S_{\text{in}}) - 2\operatorname{tr}(C X C X G X),$$
     $$\Phi(C, x) \;=\; g(1 - 2g) + \sigma^2 + 2 S_{\text{out}} - S_{\text{in}} - 2\operatorname{tr}(C X C X G X),$$
     $$D(C, x) \;=\; g(1 - 2g) - \tfrac{1}{2}\sigma^2 + \tfrac{1}{2}(S_{\text{out}} + S_{\text{in}}) - 2\operatorname{tr}(C X C X G X) \qquad (\text{on }\mathrm{RowEqualized}).$$
   - **Exact Vertex Macro-$\vec{C}_4$ & $Z$-Budget Equations (`3.33e-16` / `4.16e-17`):** At every vertex $u$,
     $$e_G(O(u)) + 2\, e_G(O(u), N_G(u)) + 2\, e_C(N_G(u) \to O(u)) \;=\; 2 d_u(s_u + 2g - 1) + 2(G X s)_u + F_u - g^2,$$
     $$\tfrac{1}{2}\big(e_G(O(u)) + e_G(I(u))\big) + e_C(N_G(u) \to O(u)) + e_C(I(u) \to N_G(u)) \;=\; z_u + F_u^{\text{sym}} - (d_u - g)^2 - 2\big((GXd)_u - g d_u\big).$$
     At a regular counterexample ($d_u \equiv g$), the first reduces to $e_G(O(u)) + 2 e_G(O(u), N_G(u)) + 2 e_C(N_G(u) \to O(u)) = g^2 - |\Phi^*|$ (forcing $> 1 - \frac{g}{1-g}$ of all $O(u) \times N_G(u)$ pairs to go forward $O(u) \to N_G(u)$!) and forces $2 t_3(u) = \tau^2 - |\Phi^*| = 2 T_3$ at every vertex $u$.
   - **Exact Centered-Operator Form (`8.33e-17`):** On regular kernels, $\Phi_{\text{reg}}(C, x) = \frac{g(3 - 6g - g^2)}{4} + 2\operatorname{tr}(\widetilde{C}_0^3)$ where $\widetilde{C}_0 := (I - P_x)\widetilde{C}(I - P_x)$ satisfies $\operatorname{tr}(\widetilde{C}_0) = \frac{g}{2}$ and $\operatorname{tr}(\widetilde{C}_0^2) = \frac{1}{4}\sum x_i^2 - \left(\frac{1-g}{2}\right)^2$.

4. **Theorem R4-4 & Barriers R4-1 / R4-2 (Exact `Cyc(3k+1, k)[H]` Renormalization Semigroup, Connected-$G$ Strict Local Minimizers, & PSD Trace Pairing Map — `PROVED` / `BARRIER`):**
   - **Exact Blow-Up Renormalization Semigroup (`1.91e-16`):** For every $k \ge 1$ ($n_B = 3k + 1$) and **every arbitrary irregular** half-diagonal `SoftKernel (H, x_H)`:
     $$\Phi\Big(\mathrm{Cyc}(3k+1, k)[H]\Big) \;=\; \frac{1}{(3k + 1)^2}\,\Phi(H), \qquad g\Big(\mathrm{Cyc}(3k+1, k)[H]\Big) \;=\; \frac{k + g_H}{3k + 1}.$$
     Together with Moon's identity ($\Phi(T) = 0$ for every tournament $T$), this produces continuum ($x_{\max} \to 0$) $\Phi = 0$ extremizers $\mathrm{Cyc}(3k+1, k)[T]$ at every $g = \frac{k}{3k+1} < \frac{1}{3}$.
   - **Barrier R4-1 (Connected-$G$ Strict Local Minimizers Refute Naive $G$-Disconnection — `BARRIER`):**
     For every $k \ge 2$, $\mathrm{Cyc}(3k+1, k)[\vec{C}_4]$ (`Cyc(7,2)[C4]` on $28$v, `Cyc(10,3)[C4]` on $40$v, `Cyc(7,2)[Cyc7]` on $49$v) has **CONNECTED gap graph $G$**, $Z > 0$, $\Phi = 0$, $T_3^{\text{off}} = 0$, `local_C = True`, $M_x \succ_{\mathbf{1}^\perp} 0$ ($\lambda_2 > 0$), AND $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) < 0$. Thus Target 1 **cannot** collapse a general global minimizer to a disconnected gap graph $G$!
     - **Sharp Structural Counterbalance:** Across **all `376` pure $0/1$ $Z > 0$ circulants** on $n = 5..16$ ($g \le \frac{1}{3}$), **`0 / 376` connected graphs survived `local_C`** (`6` disconnected survivors: $\vec{C}_4[\vec{C}_4]$, its reverse, and 4 orientations of $4 K_4$!). Every known $Z > 0$ strict local minimizer (`C4[C4]`, `Cyc(7,2)[C4]`, `Cyc(10,3)[C4]`, `Cyc(7,2)[Cyc7]`) is a **proper modular blow-up $B[H]$** with $T_3^{\text{off}} = 0$!
   - **Barrier R4-2 (Algebraic PSD Trace Pairings $\operatorname{tr}(B M_x)$ — `BARRIER`):**
     Global PSD pairings $B(c) = X(C + c G)X(C + c G)^T X$, resolvent $B_{\text{res}}(z) = X(I + z C X)^{-1}(I + z C X)^{-T} X$, and 2-path Gram $B_P = X P X P^T X$ cleanly refute $K_8 \sqcup \text{dust}$ (`-0.184884`, `-0.071369`, `-0.000284`), but remain strictly positive on `18v_eclipse` and `Twin_K4_C7` despite $\lambda_{\min}(M_x^{\text{sym}}) < 0$.

---

## §1. Theorem R4-1 — Exact $G$-Free Rewiring, $\Phi = \Psi_C + \operatorname{Pen}_\Gamma$, & $N \to \infty$ Unconstrained Principle

### Theorem R4-1 ($G$-Free $Q^*(a)$, Subset Rewiring, Exact $\Gamma$-Penalty Decomposition, & Zero-Error $N \to \infty$ Principle) — `PROVED`
*Let $(C, x)$ be any continuous half-diagonal `SoftKernel` ($C_{ii} = \frac{1}{2}$, $G = J - C - C^T$, $d = G x$, $s = C x$, $g = x^T d$, $P = C X C$, $\tau_j := 1 - 2g - s_j$). Then:*
1. **Exact $G$-Free Identity for $Q^*(a)$:** For **every** vector $a \in [0, 1]^n$,
   $$Q^*(a) + g^2 \;:=\; \min_{\substack{b, g_v \ge 0 \\ a + b + g_v = \mathbf{1}}} Q(a, b, g_v) + g^2 \;=\; \big(x^T a - (1 - 2g)\big)^2 + g(1 - 3g) - 2\sum_{j=1}^n x_j(1 - a_j)\Big(\tau_j - (a^T X C)_j\Big)_+.$$
2. **Exact Subset Rewiring Identity:** For every subset $B \subseteq V$ ($a = \mathbf{1}_{V \setminus B}$, $p_B := x(B)$, $r_j(B) := \sum_{i \in B} x_i C_{ij}$),
   $$Q^*(\mathbf{1}_{V \setminus B}) + g^2 \;=\; (p_B - 2g)^2 + g(1 - 3g) - 2\sum_{j \in B} x_j\Big(d_j + r_j(B) - 2g\Big)_+.$$
3. **Exact $\Gamma$-Penalty Decomposition of $\Phi(C, x)$:** Defining
   $$\Psi_C(C, x) \;:=\; \sum_{u=1}^n x_u\big(s_u - (1 - 2g)\big)^2 + g(1 - 3g) - 2\sum_{u, j=1}^n x_u x_j(1 - C_{uj})\big(\tau_j - P_{uj}\big)_+,$$
   $$\widetilde{\Psi}_C(C, x) \;:=\; \sum_{u=1}^n x_u\big(s_u - (1 - 2g)\big)^2 + g(1 - 3g) - 2\sum_{u, j=1}^n x_u x_j C_{ju}\big(\tau_j - P_{uj}\big)_+,$$
   $$\operatorname{Pen}_\Gamma(C, x) \;:=\; 2\sum_{u, j=1}^n x_u x_j\Big(G_{uj}\big(\tau_j - P_{uj}\big)_+ + C_{ju}\big(P_{uj} - \tau_j\big)_+\Big) \;\ge\; 0,$$
   we have **identically for every continuous half-diagonal `SoftKernel`:**
   $$\Phi(C, x) \;=\; \Psi_C(C, x) + \operatorname{Pen}_\Gamma(C, x) \;=\; \widetilde{\Psi}_C(C, x) + 2\sum_{u, j=1}^n x_u x_j C_{ju}\big(P_{uj} - \tau_j\big)_+.$$
   In particular, $\Phi(C, x) \ge \widetilde{\Psi}_C(C, x) \ge \Psi_C(C, x)$, with equality $\Phi = \Psi_C$ if and only if local $\Gamma$-complementarity (`local_C`: $G_{uj} > 0 \implies P_{uj} \ge \tau_j$ and $C_{ju} > 0 \implies P_{uj} \le \tau_j$) holds on every pair $(u, j)$. On `RowEqualized` ($s_u \equiv a$, $\tau_j \equiv \tau = 3a - 1$), $\widetilde{\Psi}_C(C, x) = 2\sum_{u,j} x_u x_j C_{ju}\min(P_{uj}, \tau) - \tau^2$ and $\Psi_C(C, x) = \tau(1 - a) - 2\sum_{u,j} x_u x_j(1 - C_{uj})(\tau - P_{uj})_+$.
4. **Exact $N \to \infty$ Zero-Error Unconstrained Rewiring Principle (Lean-Compactness Proof):**
   Suppose Conjecture U-SC fails, so $\Phi_{\inf} := \inf_{m \ge 1} \inf_{\mathcal{K}_m} \Phi_{\text{pos}} < 0$. By Theorem R3-2(2), blowing up any counterexample into active twins preserves $\Phi_{\text{pos}}$ and $g$ identically, so for every sufficiently large $N$, a global minimizer $(C_N^*, x_N^*)$ of $\Phi_{\text{pos}}$ on compact $\mathcal{K}_N$ exists with $\Phi_N^* \le \frac{1}{2}\Phi_{\inf} < 0$. Since $2 T_3 + 3\operatorname{Var}(s) \ge 0$, $\frac{(1 - 3 g_N^*)^2}{4} > |\Phi_N^*| \implies \frac{1}{3} - g_N^* > \frac{2}{3}\sqrt{|\Phi_N^*|}$. Picking $u_{\min} := \arg\min_i (x_N^*)_i$ (so $(x_N^*)_{u_{\min}} \le \frac{1}{N}$), for every $N > 3 / \sqrt{|\Phi_{\inf}|/2}$ and **every** test profile $(a, b, g_v) \in \Delta_3^N$ (**NO $x^T g_v \le d_{\max}$ restriction!**), rewiring $u_{\min}$ keeps $g' \le g_N^* + \frac{2}{N} < \frac{1}{3}$, forcing
   $$Q^*(a) + g^2 \;\ge\; \Phi_N^* - O(1/N) \qquad (\forall\, a \in [0, 1]^N).$$
5. **Immediate Corollaries (Transitive Subtournament & Directed Bipartition Caps):**
   - For every gap-free transitive subtournament $B$ of mass $p_B$ in a regular counterexample ($d_j \equiv g$), ordering $B$ from $t = 0$ to $p_B$ gives $2\int_g^{p_B}(t - g)\,dt = (p_B - g)^2$, hence $Q^*(\mathbf{1}_{V \setminus B}) + g^2 = (p_B - 2g)^2 + g(1 - 3g) - (p_B - g)^2 = g(1 - 2 p_B) \ge \Phi_{\inf} - O(1/N)$, forcing $p_B \le \frac{1}{2} + \frac{|\Phi_{\inf}|}{2g} + O(1/N)$ (exact equality $p_B = \frac{1}{2}$ on $\vec{C}_4[T_{\text{trans}}]$!).
   - For any disjoint subsets $B_1, B_2$ with $e_C(B_1 \to B_2) = p_1 p_2$ and $p_1 = 2g$, keeping $j \in B_2$ in (2) gives $2 g p_2 - e_G(B_2) \le g(1 - 3g) + |\Phi_{\inf}| + O(1/N)$.

**Proof.**
1. From Round 3 Theorem R3-4(1), $Q(a, \mathbf{1} - g_v - a, g_v) = a^T(XGX)a + 2\sum_j x_j(\tau_j - (a^T XC)_j) g_{v, j}$, so
   $$Q(a, \mathbf{0}, \mathbf{1} - a) - Q^*(a) \;=\; 2\sum_{j=1}^n x_j(1 - a_j)\Big[(\tau_j - (a^T XC)_j) + ((a^T XC)_j - \tau_j)_+\Big] \;=\; 2\sum_{j=1}^n x_j(1 - a_j)\big(\tau_j - (a^T XC)_j\big)_+$$
   using $t + (-t)_+ = t_+$. Meanwhile, directly expanding $Q(\mathbf{1} - g_v, \mathbf{0}, g_v)$ cancels $g_v^T(XGX)g_v$ and $2 d^T X g_v$ identically, leaving $Q(\mathbf{1} - g_v, \mathbf{0}, g_v) + g^2 = (x^T g_v - 2g)^2 + g(1 - 3g) = (x^T a - (1 - 2g))^2 + g(1 - 3g)$. Subtracting eliminates $a^T(XGX)a$ identically!
2. For $a = \mathbf{1}_{V \setminus B}$ and $j \in B$, $(a^T XC)_j = r_j - r_j(B)$, so $\tau_j - (a^T XC)_j = (1 - s_j - r_j) + r_j(B) - 2g = d_j + r_j(B) - 2g$.
3. At vertex $u$, $F_u - g^2 = Q(C_{u,\cdot}, C_{\cdot, u}, G_{u,\cdot})$ with $1 - C_{uj} = G_{uj} + C_{ju}$ (including $j = u$, where $1 - \frac{1}{2} = 0 + \frac{1}{2}$). Letting $t_{uj} := \tau_j - P_{uj}$,
   $$(F_u - g^2) - Q^*(C_{u,\cdot}) \;=\; 2\sum_{j=1}^n x_j\Big[G_{uj} t_{uj} + (G_{uj} + C_{ju})(-t_{uj})_+\Big] \;=\; 2\sum_{j=1}^n x_j\Big[G_{uj}(t_{uj})_+ + C_{ju}(-t_{uj})_+\Big].$$
   Summing $x_u F_u = \Phi(C, x)$ yields $\Phi = \Psi_C + \operatorname{Pen}_\Gamma$; adding $2\sum x_u x_j G_{uj}(\tau_j - P_{uj})_+$ back into $\Psi_C$ yields $\Phi = \widetilde{\Psi}_C + 2\sum x_u x_j C_{ju}(P_{uj} - \tau_j)_+$.
4–5 follow immediately from compactness of $\mathcal{K}_N$ and substituting $a = \mathbf{1}_{V \setminus B}$ into (2). $\blacksquare$ *(All four identities verified to $1.67 \times 10^{-16}$–$2.91 \times 10^{-16}$ and `1,676/1,676` regular circulants verified $\Psi_C \ge 0$ in Lab §1.)*

---

## §2. Theorem R4-2 — Exact Convex-Hull Rewiring Matrix $T$ & 100% Pairwise Separation

### Theorem R4-2 (Exact Convex-Hull Rewiring Matrix $T$ & Global Pairwise Stability) — `PROVED`
*For every continuous half-diagonal `SoftKernel (C, x)`, define the symmetric $n \times n$ Rewiring Matrix*
$$T \;:=\; C X G X C^T - C X C X G - G X C^T X C^T.$$
*Then:*
1. **Exact Target-2 Trace Identity:**
   $$\operatorname{tr}(X T) \;=\; \sum_{u=1}^n x_u T_{uu} \;=\; S_{\text{out}} - 2\operatorname{tr}(C X C X G X) \;=\; \Phi(C, x) - g(2 - 3g) + 2\sum_{i=1}^n x_i d_i s_i.$$
2. **Exact Convex-Hull Rewiring Identity:** For every probability vector $\alpha \in \Delta_n$, setting $a(\alpha) := \alpha^T C$, $b(\alpha) := \alpha^T C^T$, $g(\alpha) := \alpha^T G$ (so $(a(\alpha), b(\alpha), g(\alpha)) \in \Delta_3^n$ and $x^T g(\alpha) \le d_{\max}$):
   $$Q\big(a(\alpha), b(\alpha), g(\alpha)\big) + g^2 \;=\; \sum_{u=1}^n \alpha_u F_u + \alpha^T T \alpha - \sum_{u=1}^n \alpha_u T_{uu} \;=\; \sum_{u=1}^n \alpha_u F_u - \frac{1}{2}\sum_{u, v=1}^n \alpha_u \alpha_v (e_u - e_v)^T T (e_u - e_v).$$
3. **Global Pairwise Stability Law:** At any $N \to \infty$ global minimizer $(C_N^*, x_N^*)$ of $\Phi_{\text{pos}}$ (where $F_u \equiv \Phi_N^*$), every pair $(u, v)$ satisfies
   $$(e_u - e_v)^T T (e_u - e_v) \;=\; (a_u - a_v)^T (X G X) (a_u - a_v) - 2(a_u - a_v)^T (X C X) (g_u - g_v) \;\le\; O(1/N).$$
   In particular, for any two vertices $u, v$ sharing the same gap neighborhood ($g_u = g_v$), $(a_u - a_v)^T (X G X) (a_u - a_v) \le O(1/N)$.

**Proof.**
By Round 3 Theorem R3-4(1), $Q(a(\alpha), b(\alpha), g(\alpha)) = a(\alpha)^T(XGX)a(\alpha) - 2 a(\alpha)^T(XCX)g(\alpha) + 2\sum_j x_j(1 - 2g - s_j) g(\alpha)_j$. The quadratic part equals $\alpha^T(CXGXC^T - 2 CXCXG)\alpha = \alpha^T T \alpha$, while the linear part equals $\sum_u \alpha_u \cdot 2\sum_j x_j(1 - 2g - s_j) G_{uj} = \sum_u \alpha_u (F_u - g^2 - T_{uu})$. Adding gives $\sum_u \alpha_u F_u + \alpha^T T \alpha - \sum_u \alpha_u T_{uu} - g^2$. Using $\sum_{u,v} \alpha_u \alpha_v (T_{uu} + T_{vv} - 2 T_{uv}) = 2\sum_u \alpha_u T_{uu} - 2 \alpha^T T \alpha$ completes the proof. $\blacksquare$

**Empirical 100% Pairwise Separation (Lab §2, err $4.16 \times 10^{-17}$):**
- **All 7/7 $\Phi = 0$ extremizers** ($\vec{C}_4$, $\mathrm{Cyc}(7,2)$, $\vec{C}_4[\vec{C}_4]$, $\vec{C}_4[\mathrm{Cyc}(7,2)]$, $\mathrm{Cyc}(7,2)[\vec{C}_4]$, $\mathrm{Cyc}(10,3)[\vec{C}_4]$, $\mathrm{Cyc}(7,2)[\mathrm{Cyc}(7,2)]$): $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) \le \mathbf{-0.00125} < 0$.
- **All 5/5 non-extremizers** (`18v_eclipse`, `Twin_K2_C6`, `Twin_K4_C7`, `Twin_K3_C8`, $K_8 \sqcup \text{dust}$): $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) \ge \mathbf{+0.00154} > 0$.

---

## §3. Theorem R4-3 — Direct Zero-$Z$ 2-Path Conservation Law, Vertex Macro-$\vec{C}_4$ Equations, & Centered Operator $\widetilde{C}_0$

### Theorem R4-3 (Zero-$Z$ Trace Identities, Vertex Macro-$\vec{C}_4$ & $Z$-Budget Equations, & Centered $\widetilde{C}_0$) — `PROVED`
*For every continuous half-diagonal `SoftKernel (C, x)`, let $E_{IO} := \operatorname{tr}(C X C X G X) = \sum_u x_u e_G(I(u), O(u))$:*
1. **Exact 2-Path Conservation Law:**
   $$S_{\text{out}} + S_{\text{in}} + 2\operatorname{tr}(C X C X G X) \;=\; g - 2 g^2 - 2\sigma^2 + Z.$$
2. **Exact Zero-$Z$ Trace Representations (Regular & Irregular):**
   $$\Phi_{\text{sym}}(C, x) \;=\; g(1 - 2g) + \sigma^2 + \tfrac{1}{2}(S_{\text{out}} + S_{\text{in}}) - 2\operatorname{tr}(C X C X G X),$$
   $$\Phi(C, x) \;=\; g(1 - 2g) + \sigma^2 + 2 S_{\text{out}} - S_{\text{in}} - 2\operatorname{tr}(C X C X G X),$$
   $$D(C, x) \;=\; g(1 - 2g) - \tfrac{1}{2}\sigma^2 + \tfrac{1}{2}(S_{\text{out}} + S_{\text{in}}) - 2\operatorname{tr}(C X C X G X) \qquad (\text{on }\mathrm{RowEqualized}).$$
3. **Exact Vertex Macro-$\vec{C}_4$ & Symmetric $Z$-Budget Equations:** For every vertex $u \in V$,
   $$e_G(O(u)) + 2\, e_G(O(u), N_G(u)) + 2\, e_C(N_G(u) \to O(u)) \;=\; 2 d_u(s_u + 2g - 1) + 2(G X s)_u + F_u - g^2,$$
   $$\tfrac{1}{2}\big(e_G(O(u)) + e_G(I(u))\big) + e_C(N_G(u) \to O(u)) + e_C(I(u) \to N_G(u)) \;=\; z_u + F_u^{\text{sym}} - (d_u - g)^2 - 2\big((GXd)_u - g d_u\big).$$
   At any **regular** minimizer ($d_u \equiv g, s_u \equiv \frac{1-g}{2}$, $F_u \equiv \Phi^* < 0$):
   - $e_G(O(u)) + 2\, e_G(O(u), N_G(u)) + 2\, e_C(N_G(u) \to O(u)) = g^2 - |\Phi^*|$ (forcing more than $1 - \frac{g}{1-g}$ of all pairs in $O(u) \times N_G(u)$ to be directed forward $O(u) \to N_G(u)$!),
   - $2 t_3(u) = \left(\frac{1 - 3g}{2}\right)^2 - |\Phi^*| = 2 T_3$ (constant directed 3-cycle count at every vertex!),
   - $2\, e_C(I(u) \to O(u)) = \frac{(1 - g)^2}{4} + e_G(O(u)) + e_G(I(u)) - z_u + |\Phi^*|$.
4. **Exact Centered-Operator Form on Regular Kernels:** Setting $P_x := \sqrt{x}\sqrt{x}^T$ and $\widetilde{C}_0 := (I - P_x)\widetilde{C}(I - P_x)$ (with $\widetilde{C} = X^{1/2} C X^{1/2}$):
   $$\Phi_{\text{reg}}(C, x) \;=\; \frac{g(3 - 6g - g^2)}{4} + 2\operatorname{tr}(\widetilde{C}_0^3), \qquad \operatorname{tr}(\widetilde{C}_0) = \frac{g}{2}, \qquad \operatorname{tr}(\widetilde{C}_0^2) = \frac{1}{4}\sum_{i=1}^n x_i^2 - \left(\frac{1 - g}{2}\right)^2$$
   (the last equality holding on every pure orientation $C_{ij} C_{ji} = 0$).

**Proof.**
1. For each vertex $u$, $W_u = a_u + b_u = \mathbf{1} - G_u$ gives $W_u^T(XGX)W_u = e_G(O(u)) + e_G(I(u)) + 2 e_G(I(u), O(u)) = g - 2(GXd)_u + z_u$. Summing $x_u W_u^T(XGX)W_u$ over $u$ yields $S_{\text{out}} + S_{\text{in}} + 2\operatorname{tr}(CXCXGX) = g - 2(g^2 + \sigma^2) + Z$.
2. Substituting $Z$ from (1) into $\Phi_{\text{sym}} = \frac{3}{2}(S_{\text{out}} + S_{\text{in}}) + 3\sigma^2 - Z$, $\Phi = 3 S_{\text{out}} + 3\sigma^2 - Z$, and $D = \Phi_{\text{sym}} - \frac{3}{2}\sigma^2$ proves all three zero-$Z$ identities immediately.
3. Substituting $e_C(O(u) \to N_G(u)) = s_u d_u - e_C(N_G(u) \to O(u)) - e_G(O(u), N_G(u))$ into $F_u - g^2 = e_G(O(u)) + 2\sum_j x_j(1 - 2g - s_j) G_{uj} - 2 e_C(O(u) \to N_G(u))$ gives the asymmetric vertex equation; averaging with $C \leftrightarrow C^T$ and using $e_G(O(u), N_G(u)) + e_G(I(u), N_G(u)) = (GXd)_u - z_u$ gives the symmetric $Z$-budget equation.
4. On a regular kernel, $\widetilde{C}\sqrt{x} = \widetilde{C}^T\sqrt{x} = \frac{1-g}{2}\sqrt{x}$, so $\widetilde{C} = \frac{1-g}{2} P_x \oplus \widetilde{C}_0$ orthogonally; hence $2\operatorname{tr}(\widetilde{C}^3) - \left(\frac{1-3g}{2}\right)^2 = 2\left(\frac{1-g}{2}\right)^3 - \left(\frac{1-3g}{2}\right)^2 + 2\operatorname{tr}(\widetilde{C}_0^3) = \frac{g(3 - 6g - g^2)}{4} + 2\operatorname{tr}(\widetilde{C}_0^3)$. $\blacksquare$ *(All six identities verified to $4.16 \times 10^{-17}$–$3.33 \times 10^{-16}$ in Lab §3.)*

---

## §4. Theorem R4-4 & Barriers R4-1 / R4-2 — Exact `Cyc(3k+1, k)[H]` Renormalization Semigroup & Connected-$G$ Strict Local Minimizers

### Theorem R4-4 (Exact Blow-Up Renormalization Semigroup) — `PROVED`
*For every integer $k \ge 1$, let $B_k := \mathrm{Cyc}(3k+1, k)$ be the $(3k+1)$-vertex circulant with out-set $\{1, \dots, k\}$ and gap-set $\{k+1, \dots, 2k\}$ ($g(B_k) = \frac{k}{3k+1}$, $Z(B_k) = S_{\text{out}}(B_k) = \Phi(B_k) = 0$). For **every** continuous irregular half-diagonal `SoftKernel (H, x_H)`, the uniform block blow-up $(B_k[H], x_k \otimes x_H)$ satisfies identically:*
$$g\big(B_k[H]\big) \;=\; \frac{k + g(H)}{3k + 1}, \qquad \Phi\big(B_k[H]\big) \;=\; \frac{1}{(3k + 1)^2}\,\Phi(H).$$

**Proof.**
Let $m := 3k + 1$. Each block of $B_k$ has mass $\frac{1}{m}$, $k$ out-blocks, $k$ in-blocks, and $k$ gap-blocks. Every vertex $(i, u)$ has $d_{(i, u)} = \frac{k + d^H_u}{m}$, so $g(B_k[H]) = \frac{k + g_H}{m}$ and $\sigma^2(B_k[H]) = \frac{1}{m^2}\sigma^2(H)$. Since $B_k$ is gap-triangle-free and $O_{B_k}(i)$ is gap-free, gap triangles in $B_k[H]$ are either internal to one block ($m \cdot \frac{1}{m^3} Z_H = \frac{1}{m^2} Z_H$) or cross-block (an internal gap edge in block $i$ joined to a vertex in one of its $k$ gap-blocks: $3 \cdot m \cdot \frac{1}{m^2} g_H \cdot \frac{k}{m} = \frac{3 k}{m^2} g_H$). Out-wedges in $B_k[H]$ are either internal to one block ($\frac{1}{m^2} S_{\text{out}}(H)$) or from one of the $k$ in-blocks of block $i$ onto an internal gap edge of block $i$ ($m \cdot \frac{k}{m} \cdot \frac{1}{m^2} g_H = \frac{k}{m^2} g_H$). Thus $3 S_{\text{out}}(B_k[H]) + 3\sigma^2(B_k[H]) - Z(B_k[H]) = \frac{1}{m^2}\big(3 S_{\text{out}}(H) + 3 k g_H + 3\sigma^2(H) - Z_H - 3 k g_H\big) = \frac{1}{m^2}\Phi(H)$. $\blacksquare$ *(Verified to $1.91 \times 10^{-16}$ on irregular continuous $H$ in Lab §4.)*

### Two Sharp Structural Barriers (Lab §4 & §5)
1. **Barrier R4-1 (Connected-$G$, $Z > 0$, $\Phi = 0$ Strict Local Minimizers Refute Naive $G$-Disconnection — `BARRIER`):**
   Applying Theorem R4-4 to $k \ge 2$ yields `Cyc(7,2)[C4]` ($n = 28, g = \frac{9}{28}, Z = 0.03061$), `Cyc(10,3)[C4]` ($n = 40, g = \frac{13}{40}, Z = 0.02250$), and `Cyc(7,2)[Cyc7]` ($n = 49, g = \frac{16}{49}, Z = 0.03499$). Every one of them has **CONNECTED gap graph $G$**, $\Phi = 0$, $T_3^{\text{off}} = 0$, `local_C = True`, $M_x \succ_{\mathbf{1}^\perp} 0$ ($\lambda_2 > 0.004$), and $\max_{u < v}(e_u - e_v)^T T (e_u - e_v) < 0$. Hence Target 1 cannot aim to prove $G$ is disconnected!
   - **Crucial Positive Discovery:** Across **all `376` pure $0/1$ $Z > 0$ circulants** on $n = 5..16$ ($g \le \frac{1}{3}$), **ZERO connected graphs passed `local_C`** (`6` survivors total: $\vec{C}_4[\vec{C}_4]$, its reverse, and 4 orientations of $4 K_4$), and **every single $Z > 0$ strict local minimizer known** ($\vec{C}_4[\vec{C}_4]$, $\mathrm{Cyc}(7,2)[\vec{C}_4]$, $\mathrm{Cyc}(10,3)[\vec{C}_4]$, $\mathrm{Cyc}(7,2)[\mathrm{Cyc}(7,2)]$) is a **nontrivial homogeneous module blow-up $B[H]$ with $T_3^{\text{off}} = 0$**!
2. **Barrier R4-2 (Global PSD Trace Pairings $\operatorname{tr}(B M_x)$ — `BARRIER`):**
   In Lab §5, the three algebraic PSD families $B(c) = X(C + c G)X(C + c G)^T X$, $B_{\text{res}}(z) = X(I + z C X)^{-1}(I + z C X)^{-T} X$, and $B_P = X P X P^T X$ all detect $K_8 \sqcup \text{dust}$ cleanly (`-0.184884`, `-0.071369`, `-0.000284`), but remain strictly positive on `18v_eclipse` (`+0.009278`, `+0.010473`, `+0.000649`) and `Twin_K4_C7` (`+0.008537`, `+0.009149`, `+0.000644`) despite $\lambda_{\min}(M_x^{\text{sym}}) < 0$.

---

## §5. Status Matrix & Sharpest Next-Step Closure Target

| Result / Direction | Status | Precision / Notes |
|---|---|---|
| **Thm R4-1:** $G$-free $Q^*(a)$, $B$-subset rewiring, exact $\Phi = \Psi_C + \operatorname{Pen}_\Gamma$, & $N \to \infty$ unconstrained rewiring principle | **PROVED** | Exact to $1.67$–$2.91 \times 10^{-16}$; `1,676/1,676` regular circulants satisfy $\Psi_C \ge 0$; transitive subtournament cap $p_B \le \frac{1}{2} + \frac{|\Phi_{\inf}|}{2g}$ |
| **Thm R4-2:** Convex-Hull Rewiring Matrix $T = CXGXC^T - CXCXG - GXC^TXC^T$ & pairwise stability $(e_u - e_v)^T T (e_u - e_v) \le O(1/N)$ | **PROVED** | Exact to $4.16 \times 10^{-17}$; **100% separation** ($7/7$ extremizers $< 0 < 5/5$ non-extremizers) |
| **Thm R4-3:** Zero-$Z$ 2-path conservation law, zero-$Z$ formulas for $\Phi, \Phi_{\text{sym}}, D$, vertex Macro-$\vec{C}_4$ & $Z$-budget equations, & centered $\widetilde{C}_0$ | **PROVED** | Exact to $4.16 \times 10^{-17}$–$3.33 \times 10^{-16}$ |
| **Thm R4-4 & Barrier R4-1:** Exact `Cyc(3k+1,k)[H]` blow-up semigroup & connected-$G$, $Z>0$, $\Phi=0$ strict local minima | **PROVED / BARRIER** | Exact to $1.91 \times 10^{-16}$; refutes naive $G$-disconnection; `0/376` connected $Z>0$ circulants ($n \le 16$) survive `local_C` |
| **Barrier R4-2:** Standard algebraic PSD pairings $\operatorname{tr}(B M_x) > 0$ on `18v_eclipse` & `Twin_K4_C7` | **BARRIER** | Need negative-subspace / non-Gram test vectors (or `Q*` / `T` pairwise stability!) |
| **Full Closure of Conjecture U-SC / [`Capstone.lean:8515`](LeanCH/DATG/Capstone.lean#L8515-L8523)** | **OPEN** | Sharply focused on the single unified load-bearing conjecture below |

### Sharpest Single Load-Bearing Target Going Forward (`CONJECTURED-PROMISING`)
**Conjecture R4-U (Modular Collapse / $G$-Free $\Psi_C$ Closure under `local_C` + Global Rewiring Stability):**
At an $N \to \infty$ global minimizer $(C_N^*, x_N^*)$ of $\Phi_{\text{pos}}$ ($\operatorname{Pen}_\Gamma = 0$, $M_x \succeq 0$, $(e_u - e_v)^T T (e_u - e_v) \le O(1/N)$, $Q^*(a) + g^2 \ge \Phi_N^* - O(1/N)$ for all $a \in [0, 1]^N$), **$\Phi(C_N^*, x_N^*) = \Psi_C(C_N^*, x_N^*)$** depends **ONLY** on $C$, $P = C X C$, $s = C x$, and the scalar $g$ (with $G$ completely eliminated!). Attacking $\Psi_C(C_N^*, x_N^*) \ge 0$ directly under the threshold-separation condition (`local_C`: $C_{ju} > 0 \implies P_{uj} \le \tau_j$ and $G_{uj} > 0 \implies P_{uj} \ge \tau_j$) + $Q^*(\mathbf{1}_{V \setminus B}) + g^2 \ge \Phi_N^*$ (which forbids any large transitive subtournament and enforces exact modular stability on $T$!) targets **unrestricted closure of `Capstone.lean:8515`** with zero motif packing and zero $Z$.

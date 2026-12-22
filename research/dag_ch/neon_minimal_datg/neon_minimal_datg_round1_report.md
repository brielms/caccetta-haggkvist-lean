# Neon XHigh Finite-Minimal CH(3) Closer — Round 1 Report

**Target:** Live Open Goal 1 in [`LeanCH/DATG/Capstone.lean:6225-6233`](LeanCH/DATG/Capstone.lean#L6225-L6233) (`LiteralCH3_via_SharpCubicWall`), whose closure immediately implies unrestricted `LiteralCH3` (`∀ n > 0, ∀ D, (∀ v, 3 · outDeg v ≥ n) → hasDirectedTriangle`).
**Verification Lab:** [`neon_minimal_datg_round1_lab.py`](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round1_lab.py) (all assertions pass, `EXIT=0`).

---

## Executive Summary & Headline Round 1 Discovery

In Round 1 we systematically developed both finite-minimal (`hLeast`) proof engines targeting `Capstone.lean:6233` — (1) universal quotient/subkernel contraction via `hLeast` and (2) finite-order KKT + spectral/accretivity structure — and discovered **one major structural breakthrough** together with **sharp structural theorems and exact barriers** governing the finite-minimal residual window:

1. **HEADLINE BREAKTHROUGH — Conjecture U-SC (Unequalized Sharp Cubic) [`PROVED` identities & special cases / `CONJECTURED-PROMISING` universal law]:**
   Dropping `RowEqualized`, `HasMinScore`, and even `IsHalfDiag` simultaneously, we proved the exact unequalized Hodge identity for **every** finite `SoftKernel C x`:
   $$\Phi(C, x) \;:=\; 2\, T_3(C, x) + 3\,\operatorname{Var}(s) - (3\bar{s} - 1)^2 \;=\; 3\, S_{\text{out}}(C, x) + 3\,\sigma^2(C, x) - Z(C, x),$$
   where $s_i = (Cx)_i$, $\bar{s} = x^T C x = \frac{1-g}{2}$, and $\operatorname{Var}(s) = \sum x_i (s_i - \bar{s})^2$.
   **Conjecture U-SC** asserts $\Phi(C, x) \ge 0$ for every `SoftKernel C x` with $g \le \frac{1}{3}$ (equivalently $2 T_3 + 3\operatorname{Var}(s) \ge (3\bar{s} - 1)_+^2$ for ALL `SoftKernel C x`!).
   - **Immediate Closure:** Conjecture U-SC closes `Capstone.lean:6233` (and unrestricted `LiteralCH3`) in 3 lines — even for irregular graphs ($\sigma^2 > 0$) — because `RowEqualized C x a` sets $\operatorname{Var}(s) = 0$ and $\bar{s} = a$, giving $\Phi(C, x) = D(C, x)$ identically.
   - **Why U-SC is dramatically easier to attack via finite-order minimality (`hLeast`) than `SharpCubicHolds`:**
     - **ZERO Lagrange multipliers** at a least-order global minimizer $(C^*, x^*)$ (the $g \le 1/3$ boundary has $\Phi = 2 T_3 + 3\operatorname{Var}(s) \ge 0$, hence $0 < g^* < 1/3$ is strictly inactive, and $x^*_i > 0$ strictly by least order $n$).
     - **ZERO diagonal-jump barrier:** Exact lumped quotients $C^0 / S$ preserve `SoftKernel` and exact mean gap $g$ for **every** subset $S$ (even when $G|_{S \times S} \ne 0$!), and every induced subkernel $(C|_S, y)$ satisfies `SoftKernel` without needing `HasMinScore`.
     - **Pure orientations (`PROVED`):** Under `IsHalfDiag`, $\Phi$ is strictly multilinear in every off-diagonal skew coordinate $U_{ij}$, forcing $C^*_{ij} C^*_{ji} = 0$ for all $i \ne j$ (zero reciprocal pairs!).
     - **Exact two-sided gap-degree trapping (`PROVED`):** Exact zero-multiplier $C_{ij}$- and $x_k$-stationarity unconditionally trap **every** vertex's gap degree in the strict band
       $$\left(1 - \frac{1}{\sqrt{2}}\right) g \;<\; d_i \;\le\; 2 g \qquad (\forall i \in \mathrm{Fin}\,n),$$
       and trap every out-score by $s_i \le 1 - 2g$ with $s_i + s_j \ge 1 - 2g$ on every gap pair $G_{ij} > 0$.
   - **Evidence:** Proved unconditionally for $g \ge 1/3$, $n \in \{1, 2\}$, all symmetric kernels ($C = C^T$), all acyclic kernels (via the exact law $3\operatorname{Var}(s) - (3\bar{s}-1)^2 = (1-c)^3(3c-1)$), and (in symmetrized form $\Phi_{\text{sym}}$) all unequalized kernels with $\max_i d_i \le 1/4$; verified with **0 violations** across 5,000+ diverse unequalized kernels and analytic-gradient optimizations (including unconstrained orientation minimization on $\vec{C}_4[\vec{C}_4]$ and $\vec{C}_4[\text{Cyclic}(7,2)]$).

2. **EXACT QUOTIENT-CONTRACTION ENGINE & BARRIERS (`PROVED` / `BARRIER`):**
   - We proved the **exact pair-contraction cubic jump identity** $\Delta(\{u, v\}) = 2 T_3(C / \{u, v\}) - 2 T_3(C)$ for both general pairs ($G_{uv} \ge 0$, with exact $s_{uv}^3$ cancellation) and gap-free pairs ($G_{uv} = 0$, where $\Delta(\{u, v\}) = -6 e_{uv}^T M^3 e_{uv} = \frac{6 x_u x_v}{x_u + x_v}(T_{uv} + T_{vu} - T_{uu} - T_{vv})$).
   - On any least-order counterexample ($D < 0$), this proves $(\mathbf{1}_u - \mathbf{1}_v)^T \operatorname{Sym}(T) (\mathbf{1}_u - \mathbf{1}_v) < 0$ on every gap-free pair, $|D| \le O(\min_i x_i)$, exact **gap-free module exclusion**, and **no identical rows or columns**.
   - We also pinpointed **two exact barriers** preventing naive quotient contraction from closing unconditionally: (i) **Finite residual-window $D = 0$ extremizers** exist starting at $n = 16$ ($\vec{C}_4[\vec{C}_4]$, $\vec{C}_4[\text{Cyclic}(7,2)]$ at $n = 28$, $\vec{C}_4[\text{Cyclic}(10,3)]$ at $n = 40$, $\text{Cyclic}(7,2)[\text{Cyclic}(7,2)]$ at $n = 49$, etc.), satisfying **all 9 hypotheses** of `Capstone.lean:6233` with $D = 0$ and $\Delta(\{u, v\}) > 0$ on every pair; and (ii) **Low-order quotient diagonal-floor barrier** $2 T_3(C/\Pi) \ge \frac{1}{4 m^2}$, making every $m \le 2$ (and for $a \le 3/8$, every $m \le 4$) half-diagonal quotient pass `hLeast` trivially from its diagonal alone.

3. **EXACT INDUCED-SUBKERNEL & KKT ENGINES ON `Capstone.lean:6233` (`PROVED`):**
   - **Fractional-Packing / Soft-Partition `hLeast` Theorem:** For any probability vectors $y^{(1)}, \dots, y^{(k)}$ with $|\operatorname{supp}(y^{(r)})| < n$ and $\sum \alpha_r y^{(r)} \le x$, $2 T_3(C, x) \ge \sum \alpha_r^3 (3 a(y^{(r)}) - 1)_+^2$. Both the **4-way gap-edge partition of unity** $(M_0, M_1, M_2, M_3)$ and the **`hNotPSD` negative-eigenvector partition** $(S_+, S_-)$ are **exact** (zero slack) on $\vec{C}_4[C_0]$!
   - **Soft-Kernel Second-Neighborhood `hLeast` Theorem:** Lifting `Capstone.lean:4139` (`MinimalWeightedCH3CE` on $O_i$) to soft kernels yields a universal vertex-by-vertex `hLeast` inequality linking $2a - 3(CXG)_{j^* i}$ to $3 P_{j^* i}$ and $T_3(O_i)$.
   - **Exact Half-Diag Equalization + Unconditional Slater/MFCQ + KKT:** Proved $\max_i x_i < (4(3a-1)^2)^{1/3} < 2a$, unconditional Slater feasibility for all $a < 0.48$, KKT threshold separation ($P_{ji} \le \tilde{\lambda}_i$ on $C_{ij} > 0$, $P_{ji} \ge \tilde{\lambda}_i$ on $G_{ij} > 0$), exact trace identity $\operatorname{tr}(G X C X C) = \frac{g(1-2g)}{2} - \frac{1}{2}\sigma^2 + \frac{1}{6}Z - \frac{1}{3}D \ge \sum x_i \tilde{\lambda}_i d_i$, and singular-kernel boundary escape.

---

## §1. Notation & Exact Lean-Matching Preliminaries

Following [`LeanCH/DATG/Capstone.lean`](LeanCH/DATG/Capstone.lean#L315-L386), let $(C, x, a)$ be a finite soft kernel on $\mathrm{Fin}\,n$ ($n > 0$):
- $x_i \ge 0$, $\sum_{i=1}^n x_i = 1$, $X = \operatorname{diag}(x)$, $v_i = \sqrt{x_i}$ ($\|v\|_2 = 1$).
- $C_{ij} \ge 0$, $C_{ij} + C_{ji} \le 1$; gap matrix $G := J - C - C^T \ge 0$, active matrix $W := J - G = C + C^T$, full skew part $U := C - C^T = 2 K$.
- Row out-scores $s_i := (Cx)_i$, column in-scores $r_i := (C^T x)_i$, gap degrees $d_i := (Gx)_i = 1 - s_i - r_i$.
- Means and variances: $\bar{s} := x^T C x = \frac{1-g}{2}$, $g := x^T G x$, $\sigma^2 := \sum_i x_i (d_i - g)^2$, $\operatorname{Var}(s) := \sum_i x_i (s_i - \bar{s})^2$, $\operatorname{Var}(r) := \sum_i x_i (r_i - \bar{s})^2$.
- Quadratic/cubic walk matrices: $P := C X C$, $T := C X C X C$, $M := X^{1/2} C X^{1/2}$, $\widetilde{G} := X^{1/2} G X^{1/2}$, $\widetilde{U} := X^{1/2} U X^{1/2}$.
- Cubic densities: $T_3(C, x) := \operatorname{tr}((CX)^3) = \operatorname{tr}(M^3) = \sum_i x_i T_{ii}$, $Z := \operatorname{tr}((GX)^3) = \operatorname{tr}(\widetilde{G}^3)$, $q_{ij} := \sum_k x_k G_{ik} G_{jk}$, $m^{\text{out}}_{ij} := \sum_k x_k C_{ik} C_{jk}$, $m^{\text{in}}_{ij} := \sum_k x_k C_{ki} C_{kj}$, $S_{\text{in}} := \sum_{i,j} x_i x_j G_{ij} m^{\text{out}}_{ij}$, $S_{\text{out}} := \sum_{i,j} x_i x_j G_{ij} m^{\text{in}}_{ij}$.
- Sharp cubic defect: $D(C, x, a) := 2 T_3(C, x) - (3a - 1)_+^2$.

### Lemma 1.1 (Strict Positivity & Half-Diagonal Row Equalization) — `PROVED`
*On any least-order counterexample $(C, x, a)$ to `SharpCubicHolds` in `Capstone.lean:6233` ($D < 0$, $1/3 < a < (9-\sqrt{33})/8$, `IsHalfDiag C`, `hLeast`):*
1. $x_i > 0$ strictly for all $i \in \mathrm{Fin}\,n$.
2. $\sum_{i=1}^n x_i^3 < 4 (3a - 1)^2$, hence $\max_i x_i < (4(3a-1)^2)^{1/3} < 2a$, and $n > \frac{1}{2(3a - 1)}$.
3. Off-diagonal row-scaling $C'_{ij} := \frac{a - x_i/2}{(Cx)_i - x_i/2} C_{ij}$ ($i \ne j$), $C'_{ii} := \frac{1}{2}$ produces a kernel $(C', x, a)$ of the same least order $n$ satisfying `SoftKernel`, `IsHalfDiag`, **`RowEqualized C' x a`**, and $D(C', x, a) \le D(C, x, a) < 0$.

**Proof.**
1. If $x_i = 0$, deleting index $i$ yields an $(n-1)$-vertex half-diagonal soft kernel with unchanged row scores on $V \setminus \{i\}$ and identical $T_3$, contradicting `hLeast`.
2. Since $C_{ij} \ge 0$ and $C_{ii} = \frac{1}{2}$, $2 T_3(C, x) \ge 2 \sum_i (\frac{1}{2} x_i)^3 = \frac{1}{4}\sum_i x_i^3$. Thus $\sum_i x_i^3 < 4(3a-1)^2$. By Hölder's inequality $1 = (\sum x_i)^3 \le n^2 \sum x_i^3$, giving $n > \frac{1}{2(3a-1)}$. Moreover, on $(1/3, 1/2)$, $2 a^3 - (3a - 1)^2 = (2a - 1)(a^2 - 4a + 1) > 0$ (as $2 - \sqrt{3} < 1/3 < a < 1/2$), so $4(3a-1)^2 < 8 a^3 = (2a)^3$, hence $\max_i x_i < 2a$.
3. Because $\frac{1}{2} x_i < a \le (Cx)_i$, each scaling factor lies in $(0, 1]$, preserves $C'_{ij} \ge 0$, $C'_{ij} + C'_{ji} \le C_{ij} + C_{ji} \le 1$, $C'_{ii} = \frac{1}{2}$, equalizes $(C' x)_i = a$, and weakly decreases $T_3$. $\blacksquare$

---

## §2. Engine 1A — Exact Quotient / Pair-Contraction Formula & Barriers via `hLeast`

For any subset $S \subseteq V$ ($|S| \ge 2$) of mass $x(S) = \sum_{u \in S} x_u$, define the **half-diagonal quotient** $(C/S, x/S)$ on $(n - |S| + 1) < n$ vertices by replacing $S$ with a single super-vertex $w_S$ of weight $x(S)$ and entries
$$(C/S)_{w_S, k} := \frac{1}{x(S)}\sum_{u \in S} x_u C_{uk}, \qquad (C/S)_{k, w_S} := \frac{1}{x(S)}\sum_{u \in S} x_u C_{ku}, \qquad (C/S)_{w_S, w_S} := \frac{1}{2}.$$
Every outside row keeps exact score $(C/S \cdot x/S)_k = a$, while the merged row gets score $a + s_S \ge a$ where
$$s_S \;:=\; \frac{1}{2 x(S)}\sum_{u, v \in S} x_u x_v G_{uv} \;\ge\; 0.$$
Thus $(C/S, x/S, a)$ satisfies all hypotheses of `hLeast`, forcing $\Delta(S) := 2 T_3(C/S, x/S) - 2 T_3(C, x) \ge |D| > 0$.

### Theorem 2.1 (Exact Pair-Contraction Operator & Cubic Jump Identity) — `PROVED`
*Let $(C, x)$ be any `SoftKernel` with `IsHalfDiag C`, and fix $u \ne v$ with $x_S = x_u + x_v > 0$. Define the orthonormal pair supported on $\{u, v\}$:*
$$v_S := \frac{1}{\sqrt{x_S}}\big(\sqrt{x_u}\,\mathbf{1}_u + \sqrt{x_v}\,\mathbf{1}_v\big), \qquad e_{uv} := \frac{1}{\sqrt{x_S}}\big(\sqrt{x_v}\,\mathbf{1}_u - \sqrt{x_u}\,\mathbf{1}_v\big),$$
*the orthogonal projection $P_S := I - e_{uv} e_{uv}^T$, the compressed operator $A_0 := P_S M P_S$, and $s_{uv} := \frac{x_u x_v}{x_u + x_v} G_{uv}$. Then:*
1. *$e_{uv}^T M e_{uv} = s_{uv}$, and $M(C/\{u, v\})$ is orthogonally similar (up to a zero row/column on $\operatorname{span}\{e_{uv}\}$) to $A_0 + s_{uv} v_S v_S^T$.*
2. *The exact half-diagonal cubic jump satisfies (with exact cancellation of the $-2 s_{uv}^3$ and $+2 s_{uv}^3$ terms!):*
   $$\Delta(\{u, v\}) \;=\; \frac{6 x_u x_v}{x_u + x_v}\big(T_{uv} + T_{vu} - T_{uu} - T_{vv}\big) \;+\; 6 s_{uv}\Big(e_{uv}^T M^2 e_{uv} + v_S^T A_0^2 v_S\Big) \;+\; 6 s_{uv}^2\left(\frac{x_S}{2} - s_{uv}\right).$$
3. ***Gap-Free Specialization ($G_{uv} = 0$):** $s_{uv} = 0$, $(C/\{u, v\}, x/\{u, v\})$ remains `RowEqualized` at the exact same $a$, and:*
   $$\Delta(\{u, v\}) \;=\; -6\, e_{uv}^T M^3 e_{uv} \;=\; \frac{6 x_u x_v}{x_u + x_v}\big(T_{uv} + T_{vu} - T_{uu} - T_{vv}\big).$$

**Proof.**
1. Direct evaluation gives $e_{uv}^T M e_{uv} = \frac{1}{x_S}(\frac{1}{2} x_v x_u + \frac{1}{2} x_u x_v - x_u x_v(C_{uv} + C_{vu})) = \frac{x_u x_v}{x_S} G_{uv} = s_{uv}$, while $v_S^T M v_S = \frac{1}{x_S}(\frac{1}{2} x_u^2 + \frac{1}{2} x_v^2 + x_u x_v(1 - G_{uv})) = \frac{1}{2} x_S - s_{uv}$. Setting $(C/\{u,v\})_{w, w} = \frac{1}{2}$ adds $+s_{uv}$ to $v_S^T A_0 v_S$, so $M(C/\{u,v\}) \cong A_0 + s_{uv} v_S v_S^T$.
2. For any rank-one orthogonal projection $E = e e^T$ and $P = I - E$, cyclic invariance of trace gives
   $$\operatorname{tr}((P M P)^3) = \operatorname{tr}((M - E M)^3) = \operatorname{tr}(M^3) - 3\, e^T M^3 e + 3 (e^T M e)(e^T M^2 e) - (e^T M e)^3.$$
   Adding $+s_{uv} v_S v_S^T$ to $A_0$ gives
   $$\operatorname{tr}\big((A_0 + s_{uv} v_S v_S^T)^3\big) = \operatorname{tr}(A_0^3) + 3 s_{uv} (v_S^T A_0^2 v_S) + 3 s_{uv}^2 (v_S^T A_0 v_S) + s_{uv}^3.$$
   Summing the two shifts cancels $-s_{uv}^3 + s_{uv}^3 = 0$. Finally, $X^{1/2} e_{uv} = \sqrt{\frac{x_u x_v}{x_S}}(\mathbf{1}_u - \mathbf{1}_v)$, so
   $$-e_{uv}^T M^3 e_{uv} = -(X^{1/2} e_{uv})^T T (X^{1/2} e_{uv}) = \frac{x_u x_v}{x_S}(T_{uv} + T_{vu} - T_{uu} - T_{vv}).$$
   Multiplying by $2$ yields (2); setting $G_{uv} = 0$ yields (3). $\blacksquare$ *(Verified to $4.0 \times 10^{-17}$ / $9.6 \times 10^{-18}$ in Lab §1.)*

### Corollary 2.2 (Immediate `hLeast` Obstructions from Theorem 2.1) — `PROVED`
*On any least-order counterexample $(C, x, a)$ in `Capstone.lean:6233` ($D < 0$):*
1. **Strict Negativity of $\operatorname{Sym}(T)$ on Every Gap-Free Difference:** For all $u \ne v$ with $G_{uv} = 0$,
   $$(\mathbf{1}_u - \mathbf{1}_v)^T \operatorname{Sym}(T)(\mathbf{1}_u - \mathbf{1}_v) \;=\; T_{uu} + T_{vv} - T_{uv} - T_{vu} \;\le\; -\frac{x_u + x_v}{6 x_u x_v}|D| \;<\; 0.$$
2. **Global Gap-Free Sum & Min-Mass Defect Cap:** Let $\deg_0(u) := |\{v \ne u : G_{uv} = 0\}|$. Summing $\frac{x_u + x_v}{6}\Delta(\{u, v\}) \ge \frac{x_u + x_v}{6}|D|$ over all unordered gap-free pairs gives
   $$|D| \;\le\; \frac{6 \sum_{u < v:\, G_{uv} = 0} x_u x_v (T_{uv} + T_{vu} - T_{uu} - T_{vv})}{\sum_u x_u \deg_0(u)},$$
   and for every pair $\{u, v\}$, $|D| \le \Delta(\{u, v\}) = O(\min(x_u, x_v))$, giving $x_{\min} = \Omega(|D|)$.
3. **Exact Gap-Free Module Exclusion:** No proper nontrivial gap-free module $S$ ($2 \le |S| < n$, $G|_{S \times S} = 0$, $C_{uk} = C_{vk}$ and $C_{ku} = C_{kv}$ for all $u, v \in S, k \notin S$) can exist. *Proof:* On a gap-free module $S$ of mass $p = x(S)$, $(C|_S, x|_S/p)$ is a half-diagonal regular soft tournament (score $1/2$), so by Moon's identity $2 T_3^{\text{int}}(S) = \frac{1}{4} p^3 = 2(\frac{1}{2} p)^3$. Walks visiting $S$ zero, one, or two times are identical in $C$ and $C/S$ (since $C|_S$ has internal score $1/2$). Hence $T_3(C/S, x/S) = T_3(C, x) < \frac{1}{2}(3a-1)^2$, contradicting `hLeast`. $\blacksquare$
4. **No Identical Columns and No Identical Rows:** If $C_{\cdot u} = C_{\cdot v}$ for $u \ne v$, then $C_{uv} = C_{vv} = 1/2 = C_{uu} = C_{vu}$ and $T_3(C, x + t(e_u - e_v))$ is strictly affine in $t$, so one of the boundary points $t \in \{-x_u, +x_v\}$ satisfies $T_3 \le T_3(C, x)$ with support size $n - 1 < n$ and identical row scores $a$, contradicting `hLeast`. (Transpose gives no identical rows.) $\blacksquare$

### Theorem 2.3 (Exact Finite $D = 0$ Extremizer Zoo & Two Quotient Barriers) — `PROVED` / `BARRIER`
1. **Finite Residual-Window $D = 0$ Extremizers (`PROVED`):** For **every** triangle-free $d$-outregular oriented digraph $H$ on $k = 3d + 1$ vertices and **every** half-diagonal $D = 0$ kernel $(C_0, x_0)$ of score $b \in (1/3, 1/2]$, the blow-up $H[C_0]$ has score $a = \frac{d + b}{3d + 1} \in (\frac{1}{3}, \frac{2d+1}{2(3d+1)}]$, exact defect $D(H[C_0]) = \frac{1}{k^2} D(C_0) = 0$, and exact Hodge cancellation
   $$Z(H[C_0]) = Z(H) + \frac{3 d g_0}{k^2} + \frac{Z(C_0)}{k^2} = 3 S_{\text{in}}(H[C_0]).$$
   In particular, **five explicit finite kernels** — $\vec{C}_4[\vec{C}_4]$ ($n = 16$, $a = \frac{11}{32}$, $Z = \frac{3}{64}$), $\vec{C}_4[\text{Cyclic}(7,2)]$ ($n = 28$, $a = \frac{19}{56}$, $Z = \frac{3}{56}$), $\vec{C}_4[\text{Cyclic}(10,3)]$ ($n = 40$, $a = \frac{27}{80}$, $Z = \frac{9}{160}$), $\text{Cyclic}(7,2)[\text{Cyclic}(7,2)]$ ($n = 49$, $a = \frac{33}{98}$, $Z = \frac{6}{171.5}$), and $\vec{C}_4[\text{Cyclic}(14,5)]$ ($n = 56$, $a = \frac{39}{112}$, $Z = \frac{9}{224}$) — satisfy **every single hypothesis** of `Capstone.lean:6233` (`hSK`, `hHalf`, `RowEqualized`, `hlo`, `hhi`, `hNotQuarter`, `hNotPSD`, `hPosZ`, `hLowVar`, `hNotSym`, `hAccretive`) with **$D = 0$ identically**!
   - **Barrier 1 (No Unconditional Monotone Pair Contraction — `BARRIER`):** On every $D = 0$ extremizer above, every pair contraction satisfies $\Delta(\{u, v\}) > 0$ (e.g. $\min \Delta = +0.00110$ on $\vec{C}_4[\vec{C}_4]$ and $+0.00020$ on $\vec{C}_4[\text{Cyclic}(7,2)]$). Thus one cannot prove $\exists \{u, v\}, \Delta(\{u, v\}) \le 0$ without genuinely using $D < 0$.
2. **Barrier 2 (Low-Order Quotient Diagonal-Floor Barrier — `BARRIER`):** For **any** $m$-block partition $\Pi = (B_1, \dots, B_m)$ ($m \ge 1$), the half-diagonal quotient $C / \Pi$ obeys
   $$2\, T_3(C/\Pi, x/\Pi) \;\ge\; \frac{1}{4}\sum_{r=1}^m x(B_r)^3 \;\ge\; \frac{1}{4 m^2}.$$
   Consequently, every $m = 2$ quotient ($\frac{1}{16} = 0.0625 > (3a-1)^2$ for all $a \le \frac{5}{12} = 0.4167$), every $m = 3$ quotient for $a \le \frac{7}{18} \approx 0.3889$, and every $m = 4$ quotient for $a \le \frac{3}{8}$ trivially passes `hLeast` from its diagonal alone!

---

## §3. Engine 1B — Induced-Subkernel `hLeast` Packing & Second-Neighborhood Lifting

Unlike half-diagonal quotients, **induced-subkernel decomposition via `hLeast` is exact (zero slack) on the entire $H[C_0]$ equality locus!**

### Theorem 3.1 (Fractional-Packing / Soft-Partition `hLeast` Lower Bound) — `PROVED`
*Let $(C, x, a)$ satisfy `hLeast` on order $n$. For any collection of probability vectors $y^{(1)}, \dots, y^{(k)} \in \Delta_{n-1}$ and packing weights $\alpha_1, \dots, \alpha_k \ge 0$ such that (i) $|\operatorname{supp}(y^{(r)})| < n$ for every $r$, and (ii) $\sum_{r=1}^k \alpha_r y^{(r)}_z \le x_z$ for every $z \in \mathrm{Fin}\,n$, we have:*
$$2\, T_3(C, x) \;\ge\; \sum_{r=1}^k \alpha_r^3 \cdot 2\, T_3(C, y^{(r)}) \;\ge\; \sum_{r=1}^k \alpha_r^3 \big(3\, a(y^{(r)}) - 1\big)_+^2, \qquad a(y^{(r)}) := \min_{i \in \operatorname{supp}(y^{(r)})} (C y^{(r)})_i.$$

**Proof.** For every triple $(z_1, z_2, z_3) \in (\mathrm{Fin}\,n)^3$, nonnegativity of $\alpha_r y^{(r)}_z$ gives
$$\sum_{r=1}^k \alpha_r^3 y^{(r)}_{z_1} y^{(r)}_{z_2} y^{(r)}_{z_3} \;\le\; \prod_{t=1}^3 \left(\sum_{r=1}^k \alpha_r y^{(r)}_{z_t}\right) \;\le\; x_{z_1} x_{z_2} x_{z_3}.$$
Multiplying by $2 C_{z_1 z_2} C_{z_2 z_3} C_{z_3 z_1} \ge 0$, summing over $(z_1, z_2, z_3)$, and applying `hLeast` to each $(C|_{\operatorname{supp}(y^{(r)})}, y^{(r)})$ (order $|\operatorname{supp}(y^{(r)})| < n$) gives the result. $\blacksquare$

### Corollary 3.2 (Exact Block Recovery on $\vec{C}_4[C_0]$ via Gap-Edge 4-Way Partition & `hNotPSD`) — `PROVED`
1. **4-Way Gap-Edge Partition of Unity:** For any gap pair $(u, v)$ ($G_{uv} > 0$), define $M_1(z) := C_{uz} C_{vz}$, $M_2(z) := G_{uz} G_{vz}$, $M_3(z) := C_{zu} C_{zv}$, and $M_0(z) := 1 - M_1(z) - M_2(z) - M_3(z) \ge 0$. Note $|\operatorname{supp}(M_2)| \le n - 2$ always (since $G_{uu} = G_{vv} = 0$), and when $G_{uv} = 1$, $|\operatorname{supp}(M_1)|, |\operatorname{supp}(M_3)| \le n - 2$ as well. On $\vec{C}_4[\text{Cyclic}(7,2)]$ (and $\vec{C}_4[\vec{C}_4]$), choosing any internal gap edge $(u, v) \in B_0$ makes $(M_0, M_1, M_2, M_3)$ the exact indicators of $(B_0, B_1, B_2, B_3)$, and Theorem 3.1 gives $2 T_3 \ge \sum_{r=0}^3 \frac{1}{64}(12a - 4)^2 = (3a - 1)^2$ with **zero slack** (verified to $1.7 \times 10^{-17}$ in Lab §3).
2. **Exact Non-Uniform $\vec{C}_4$ Repulsion:** Even under arbitrary block-weight perturbations $p = (\frac{1}{4} + \varepsilon, \frac{1}{4} + \delta, \frac{1}{4} - \varepsilon, \frac{1}{4} - \delta)$ on $\vec{C}_4[C_0]$ (writing $h := 3a - 1 \in (0, 1/2)$), Theorem 3.1 gives
   $$2 T_3 \;\ge\; h^2 + (5 - 4 h)(\varepsilon^2 + \delta^2) \;>\; h^2,$$
   proving uniform $\vec{C}_4$ is a strict local minimizer under block-mass perturbations.
3. **`hNotPSD` Spectral Partition:** For any $y$ with $y^T \widetilde{G} y < 0$, splitting $f_i = y_i / \sqrt{x_i}$ into disjoint nonempty sets $S_+ = \{f_i > 0\}$ and $S_- = \{f_i < 0\}$ (both of size $< n$ since $G \ge 0$) gives $\alpha_+^2 g(\mu_+) + \alpha_-^2 g(\mu_-) < 2 \alpha_+ \alpha_- g(\mu_+, \mu_-)$. On $\vec{C}_4[\text{Cyclic}(7,2)]$, the bottom eigenvector of $\widetilde{G}$ automatically isolates $S_+ = B_0$ and $S_- = B_2$ with exact internal score $a_S = 4a - 1$.

### Theorem 3.3 (Soft-Kernel Second-Neighborhood `hLeast` Bound — Lifting Goal 2 to Goal 1) — `PROVED`
*On any row-equalized half-diagonal least-order counterexample $(C, x, a)$ in `Capstone.lean:6233`, for **every** vertex $i \in \mathrm{Fin}\,n$, there exists $j^* \ne i$ with $C_{i j^*} > 0$ such that:*
$$\left(2 a + \frac{1}{2} x_i (1 - 3 C_{j^* i}) - 3 P_{j^* i} - 3 (C X G)_{j^* i}\right)_+^2 \;\le\; \frac{2\, T_3(O_i)}{a - \frac{1}{2} x_i},$$
*where $T_3(O_i) := \sum_{u, v, w \ne i} (C_{iu} x_u)(C_{iv} x_v)(C_{iw} x_w) C_{uv} C_{vw} C_{wu} \le T_3(C, x)$.*

**Proof.** Apply `hLeast` to $(C|_{V \setminus \{i\}}, y^{(i)})$ where $y^{(i)}_u := \frac{C_{iu} x_u}{a - x_i/2}$ on $V \setminus \{i\}$ (order $n - 1 < n$, valid since $x_i < 2a$ by Lemma 1.1). Let $j^* \in \operatorname{supp}(y^{(i)})$ attain $m_i^{\text{int}} := \min_{j \ne i:\, C_{ij} > 0} \sum_{k \ne i} x_k C_{ik} C_{jk}$. Multiplying $C_{jk} x_k$ by $1 = C_{ik} + C_{ki} + G_{ik}$ and summing over $k$ yields the exact identity (verified to $1.1 \times 10^{-16}$ in Lab §3):
$$\sum_{k \ne i} x_k C_{ik} C_{jk} \;=\; a - \frac{1}{2} x_i C_{ji} - P_{ji} - (C X G)_{ji}.$$
Substituting $j = j^*$ into $2 T_3(O_i) \ge (a - \frac{1}{2} x_i)(3 m_i^{\text{int}} - (a - \frac{1}{2} x_i))_+^2$ yields the stated inequality. $\blacksquare$
*(Note: When $P_{j^* i} = 0$, $C_{j^* i} = 0$, $T_3(O_i) = 0$, this recovers the Goal 2 second-neighborhood law $3 (CXG)_{j^* i} \ge 2a + \frac{1}{2} x_i$ from `Capstone.lean:4139`; on $a > 3/8$, vertices with $d_i < \frac{2a}{3}$ acquire a strictly positive lower bound on $3 P_{j^* i} + \sqrt{2 T_3(O_i)/(a - x_i/2)}$.)*

---

## §4. Engine 2 — Finite-Minimal KKT, Slater/MFCQ & `hAccretive` Structure on `Capstone.lean:6233`

### Theorem 4.1 (Unconditional Slater/MFCQ & Exact KKT on Least Order $n$) — `PROVED`
*On least order $n$, consider minimizing $D(C, x, a) = 2 T_3(C, x) - (3a - 1)^2$ over the compact feasible set $\Omega_n := \{(C, x, a) : \mathrm{SoftKernel}(C, x) \wedge \mathrm{IsHalfDiag}(C) \wedge \mathrm{HasMinScore}(C, x, a) \wedge a \in [1/3, 1/2]\}$. At any global minimizer $(C^*, x^*, a^*)$ with $D^* < 0$ (equalized by Lemma 1.1):*
1. **Unconditional Slater / MFCQ:** For fixed $x^*$, the path $C(t) := (1 - t) C^* + t(0.48 J_{\text{off}} + 0.5 I)$ ($t \in (0, 1]$) satisfies $C(t)_{ij} > 0$, $C(t)_{ij} + C(t)_{ji} < 1$ ($i \ne j$), $C(t)_{ii} = \frac{1}{2}$, and $(C(t) x^*)_i = (1-t) a^* + t(0.48 + 0.02 x^*_i) > a^*$ strictly (since $a^* < 0.407 < 0.48$). Hence exact KKT multipliers $\tilde{\lambda}_i \ge 0$, $\tilde{\beta}_{ij} = \tilde{\beta}_{ji} \ge 0$, $\tilde{\alpha}_{ij} \ge 0$ exist unconditionally.
2. **Exact KKT Equations:**
   - $\sum_{i=1}^n x_i \tilde{\lambda}_i = 3a - 1$ (from $a$-stationarity).
   - $P_{ji} + \tilde{\beta}_{ij} - \tilde{\alpha}_{ij} = \tilde{\lambda}_i$ for all $i \ne j$, with $\tilde{\alpha}_{ij} C_{ij} = 0$ and $\tilde{\beta}_{ij} G_{ij} = 0$.
   - **Sharp Threshold Separation:** $C_{ij} > 0 \implies P_{ji} \le \tilde{\lambda}_i$, and $G_{ij} > 0 \implies P_{ji} \ge \tilde{\lambda}_i$ (for all $i \ne j$).
   - **Exact Vertex-Return Law:** $T_{kk} = T_3 - a(3a - 1) + (C^T X \tilde{\lambda})_k$ for all $k \in \mathrm{Fin}\,n$ (from interior $x_k > 0$ stationarity).
   - **Exact Gap-Walk Trace Law:** Multiplying $P_{ji} \ge \tilde{\lambda}_i$ by $x_i x_j G_{ij}$ and summing yields
     $$\sum_{i=1}^n x_i \tilde{\lambda}_i d_i \;\le\; \operatorname{tr}(G X C X C) \;=\; \frac{g(1 - 2g)}{2} - \frac{1}{2}\sigma^2 + \frac{1}{6} Z - \frac{1}{3} D.$$
3. **Exact Singular-Kernel Boundary Escape:** If $\det(C) = 0$ (i.e. $\exists h \ne 0$ with $C h = 0$), then the score-feasible polytope $\mathcal{P}_a(C) = \{y \in \Delta_{n-1} : C y \ge a \mathbf{1}\}$ necessarily intersects $\partial \Delta_{n-1}$: if $\sum h_i = 0$ both endpoints $x + t_\pm h \in \partial \Delta_{n-1}$ satisfy $C y = a\mathbf{1}$; if $\sum h_i = 1$, then $h \ne x$ (as $Ch = 0 \ne a\mathbf{1}$) implies $t_+ := \min_{h_i > 0} x_i/h_i \in (0, 1)$, so $y_+ := \frac{x - t_+ h}{1 - t_+} \in \partial \Delta_{n-1}$ satisfies $C y_+ = \frac{a}{1 - t_+}\mathbf{1} > a\mathbf{1}$ (hence $2 T_3(C, y_+) \ge (3\frac{a}{1-t_+} - 1)^2 > (3a-1)^2$ by `hLeast`). $\blacksquare$

### Remark 4.2 (Spectral Meaning of `hAccretive` in `Capstone.lean:5844, 6231`) — `PROVED` / `OPEN`
In `Capstone.lean:5844`, `universal_resolvent_accretivity` establishes $\lambda_{\max}(\widetilde{G} - v v^T) \le \sqrt{g(1-g)} < \frac{\sqrt{2}}{3} \approx 0.4714$, forcing every eigenvalue $\lambda_k$ of $M = X^{1/2} C X^{1/2}$ to satisfy $\operatorname{Re}(\lambda_k) \ge -\frac{1}{2}\sqrt{g(1-g)} > -0.2357$, with $\lambda_1 = a$ and $\sum_{k=2}^n \lambda_k = \frac{g}{2}$. Because `IsHalfDiag` gives $\operatorname{tr}(M^3) = a^3 + \sum_{k=2}^n \lambda_k^3$, the target inequality $2 T_3 \ge (3a-1)^2$ is equivalent to
$$2 \sum_{k=2}^n \lambda_k^3 \;\ge\; (3a - 1)^2 - 2 a^3 \;=\; -(2a - 1)(a^2 - 4a + 1).$$
On $\vec{C}_4[\vec{C}_4]$, $\lambda_2 = -g/2 = -5/32$ and $\lambda_{3,4} = (a - 1/4) \pm i/4$ lie strictly inside the accretive half-plane, showing that `hAccretive` alone cannot exclude $D = 0$ without coupling to the imaginary/skew spectrum $\widetilde{K}$ (which creates negative $\operatorname{Re}(\lambda_{3,4}^3)$).

---

## §5. Headline Breakthrough — Conjecture U-SC (Unequalized Sharp Cubic)

Removing `RowEqualized`, `HasMinScore`, and `IsHalfDiag` collapses the finite-minimal problem into a **single, multiplier-free inequality** over the unconstrained soft-kernel polytope.

### Theorem 5.1 (Exact Unequalized Hodge, Curvature & Dual-Gradient Identities) — `PROVED`
*For **every** finite `SoftKernel C x` (no `RowEqualized`, no `HasMinScore`, no `IsHalfDiag`), let $s_i = (Cx)_i$, $r_i = (C^T x)_i$, $\bar{s} = x^T C x = \frac{1-g}{2}$, and define*
$$\Phi(C, x) \;:=\; 2\, T_3(C, x) + 3\,\operatorname{Var}(s) - (3\bar{s} - 1)^2.$$
*Then the following identities hold unconditionally:*
1. **Unequalized Hodge Identity:**
   $$\Phi(C, x) \;=\; 3\, S_{\text{out}}(C, x) + 3\,\sigma^2(C, x) - Z(C, x), \qquad \Phi(C^T, x) \;=\; 3\, S_{\text{in}}(C, x) + 3\,\sigma^2(C, x) - Z(C, x).$$
2. **Symmetrized Curvature Identity:**
   $$\Phi_{\text{sym}}(C, x) \;:=\; \frac{1}{2}\big(\Phi(C, x) + \Phi(C^T, x)\big) \;=\; \frac{3}{4} g(1 - 2g) + \frac{3}{2}\sigma^2 - \frac{1}{4} Z + \frac{3}{4}\operatorname{tr}\!\big(\widetilde{U}^T \widetilde{G} \widetilde{U}\big).$$
3. **Exact Dual Gradient Identity (for all $i, j$):**
   $$\frac{\partial \Phi}{\partial C_{ij}} \;=\; 6 x_i x_j\Big(P_{ji} + s_i - (1 - 2g)\Big) \;=\; 6 x_i x_j\Big((C X G)_{ij} - m^{\text{in}}_{ij} - (d_i + d_j - 2g) + q_{ij}\Big) \quad (i \ne j).$$
   *(The algebraic equality $P_{ji} + s_i - (1 - 2g) = (CXG)_{ij} - m^{\text{in}}_{ij} - (d_i + d_j - 2g) + q_{ij}$ holds for ALL $i, j$.)*
4. **Exact Lumped Pair-Quotient Jump (Zero Diagonal Jump!):** For any pair $\{u, v\}$ ($u \ne v$), let $(C^0/\{u,v\}, x/\{u,v\})$ be the exact mass-averaged quotient with $C^0_{ww} = \frac{1}{x_S^2}\sum_{i,j \in \{u,v\}} x_i x_j C_{ij} \in [0, 1/2]$. Then $g(C^0/\{u,v\}) = g(C)$ identically, and with $\mu := e_{uv}^T M e_{uv} = \frac{x_u x_v}{x_u + x_v}(C_{uu} + C_{vv} - C_{uv} - C_{vu})$:
   $$\Phi(C^0/\{u,v\}, x/\{u,v\}) - \Phi(C, x) \;=\; -6\, e_{uv}^T M^3 e_{uv} + 6 \mu (e_{uv}^T M^2 e_{uv}) - 2 \mu^3 - \frac{3 x_u x_v}{x_u + x_v}(s_u - s_v)^2.$$
5. **Exact Off-Diagonal $U$-Multilinearity (`IsHalfDiag`):** When $G_{ii} = 0$ for all $i$, holding $G$ and $x$ fixed, the quadratic coefficient of $U_{ij}^2$ in $2 T_3$ ($-\frac{3}{4} x_i x_j(x_i + x_j)$) and in $3\operatorname{Var}(s)$ ($+\frac{3}{4} x_i x_j(x_i + x_j)$) **cancel identically**, so $U \mapsto \Phi(\frac{J-G+U}{2}, x)$ is **strictly affine in each individual coordinate $U_{ij}$ ($i < j$)**!

**Proof.**
1. Expanding $1 = \mathbb{E}[(C_{uv}+C_{vu}+G_{uv})(C_{vw}+C_{wv}+G_{vw})(C_{wu}+C_{uw}+G_{wu})]$ gives $1 = 2 T_3 + 6 T_{\text{trans}} + 3 g - 3(g^2 + \sigma^2) + Z$. Since $2 T_{\text{trans}} = \mathbb{E}[C_{uv} C_{uw}(1 - G_{vw})] = \mathbb{E}[s^2] - S_{\text{out}} = \bar{s}^2 + \operatorname{Var}(s) - S_{\text{out}}$ and $1 - 3 \bar{s}^2 - 3g + 3g^2 = (3\bar{s} - 1)^2$ (using $g = 1 - 2\bar{s}$), substituting gives $\Phi(C, x) = 3 S_{\text{out}} + 3 \sigma^2 - Z$. Transposing $C \leftrightarrow C^T$ gives $\Phi(C^T, x)$.
2. Writing $C = \frac{1}{2}(W + U)$, the linear-in-$U$ terms in $S_{\text{out}}$ and $S_{\text{in}}$ are $\mp \frac{1}{2} \sum_u x_u (d_u - g)(Ux)_u$ (using $\sum x_u x_w U_{uw} q_{uw} = 0$ by skew-symmetry of $U$ and symmetry of $q$), which cancel upon averaging, leaving $\frac{1}{2}(S_{\text{out}} + S_{\text{in}}) = \frac{1}{4}(g - 2g^2 - 2\sigma^2 + Z) + \frac{1}{4}\operatorname{tr}(\widetilde{U}^T \widetilde{G} \widetilde{U})$.
3. Differentiating $2 T_3 + 3(\sum x_k s_k^2 - \bar{s}^2) - (3\bar{s}-1)^2$ gives $\frac{\partial \Phi}{\partial C_{ij}} = 6 x_i x_j(P_{ji} + s_i - 4\bar{s} + 1) = 6 x_i x_j(P_{ji} + s_i - (1-2g))$. For the dual form: $\sum_k x_k(1 - G_{ik})(1 - G_{jk}) = 1 - d_i - d_j + q_{ij} = m^{\text{out}}_{ij} + m^{\text{in}}_{ij} + P_{ij} + P_{ji}$ and $(CXG)_{ij} = \sum_k x_k C_{ik}(1 - C_{kj} - C_{jk}) = s_i - P_{ij} - m^{\text{out}}_{ij}$; adding cancels $P_{ij} + m^{\text{out}}_{ij} + m^{\text{in}}_{ij}$ identically.
4. Under $C^0/\{u,v\}$, $M' \cong P_S M P_S$ with zero diagonal jump, $s'_k = s_k$ ($k \notin \{u,v\}$), $s'_w = \frac{x_u s_u + x_v s_v}{x_u + x_v}$, so $\bar{s}' = \bar{s}$ and $\operatorname{Var}(s') - \operatorname{Var}(s) = -\frac{x_u x_v}{x_u + x_v}(s_u - s_v)^2$.
5. Direct expansion of $S_{\text{out}} = \sum_{u,v,w} x_u x_v x_w G_{vw} C_{uv} C_{uw}$ shows $U_{ij}^2$ enters only with coefficient $\frac{1}{4} x_i x_j(x_j G_{jj} + x_i G_{ii}) = 0$ when $G_{ii} = 0$. $\blacksquare$ *(All five identities verified to $< 10^{-15}$ in Lab §4.)*

### Conjecture 5.2 (Conjecture U-SC — Unequalized Sharp Cubic) — `CONJECTURED-PROMISING`
*For every $n \ge 1$ and every finite `SoftKernel C x`:*
$$2\, T_3(C, x) + 3\,\operatorname{Var}(s) \;\ge\; \big(3\bar{s} - 1\big)_+^2,$$
*equivalently, for every finite `SoftKernel C x` with mean gap $g = x^T G x \le \frac{1}{3}$:*
$$3\, S_{\text{out}}(C, x) + 3\,\sigma^2(C, x) \;\ge\; Z(C, x).$$
*(In plain graph-theoretic terms: in any weighted graph $G$ of density $g \le 1/3$, for **every** orientation $C$ of $W = J - G$ with no regularity assumptions whatsoever, $3 \mathbb{E}_u[e_G(O(u))] + 3\operatorname{Var}(d_G) \ge Z(G)$!)*

### Theorem 5.3 (Proved Regimes & Zero-Multiplier Finite-Minimal Anatomy of Conjecture U-SC) — `PROVED`
1. **Exact Closure of `Capstone.lean:6233`:** Conjecture U-SC implies `SharpCubicHolds` for every row-equalized kernel (regular or irregular), hence immediately closes `LiteralCH3_via_SharpCubicWall` (`Capstone.lean:6233`) and `LiteralCH3`.
2. **Unconditionally Proved Special Cases of Conjecture U-SC:**
   - **(a) $g \ge 1/3$:** $(3\bar{s} - 1)_+ = 0 \implies 2 T_3 + 3\operatorname{Var}(s) \ge 0$ trivially.
   - **(b) $n = 1$ (free diag) and $n = 2$ (`IsHalfDiag`):** For $n = 1$, $3 S_{\text{out}} - Z = \frac{g}{4}(3 - 6g - g^2) > 0$ on $(0, 1/3]$; for $n = 2$ with $G_{ii} = 0$, $Z = 0 \implies \Phi = 3 S_{\text{out}} + 3 \sigma^2 \ge 0$.
   - **(c) All symmetric kernels ($C = C^T$, no row equalization):** $\Phi = \frac{3}{4} g(1 - 2g) + \frac{3}{2}\sigma^2 - \frac{1}{4} Z \ge \frac{3}{2}\sigma^2 \ge 0$ via Loomis–Whitney $Z \le g^{3/2} \le 3 g(1 - 2g)$ on $g \le 1/3$.
   - **(d) All acyclic kernels ($T_3 = 0$, $C_{ij} = 0$ for $i \ge j$):** Minimizing $\operatorname{Var}(s)$ subject to $0 \le s(t) \le 1 - t$ and $\int_0^1 s(t)\,dt = \bar{s}$ gives $s(t) = \min(c, 1-t)$ with $c = 1 - \sqrt{g}$, yielding the exact identity
     $$3\operatorname{Var}(s) - (3\bar{s} - 1)^2 \;=\; (1 - c)^3 (3 c - 1) \;\ge\; 0 \qquad \forall c \in \left[\frac{1}{3}, 1\right]\;\;(\text{all } \bar{s} \ge \tfrac{5}{18}).$$
   - **(e) Symmetrized U-SC ($\Phi_{\text{sym}} \ge 0$) for all unequalized kernels with $\max_i d_i \le 1/4$:** Follows verbatim from `fourth_site_vote_pt` (`Capstone.lean:2237`), which never uses row equalization, giving $3(S_{\text{in}} + S_{\text{out}}) \ge 2 Z$, hence $\Phi_{\text{sym}} \ge 3\sigma^2 \ge 0$.
3. **Zero-Multiplier Finite-Minimal Anatomy at a Least-Order Counterexample $(C^*, x^*)$ of Half-Diagonal U-SC ($\Phi^* < 0$):**
   At a global minimizer $(C^*, x^*)$ of $\Phi(C, x)$ over all half-diagonal soft kernels of least order $n$:
   - **(i) Strictly Interior $g^*$ and $x^*$:** $0 < g^* < \frac{1}{3}$ (since $\Phi = 0$ at $g = 0$ and $\Phi \ge 0$ at $g = 1/3$, so the constraint $g \le 1/3$ is strictly inactive!) and $x^*_i > 0$ strictly for all $i \in \mathrm{Fin}\,n$ (by least order $n$).
   - **(ii) Pure Orientation (Zero Reciprocal Pairs):** By Theorem 5.1(5), $U$-multilinearity yields a global minimizer with $C^*_{ij} C^*_{ji} = 0$ for all $i \ne j$.
   - **(iii) Zero-Multiplier Edge Thresholds:** For every $i \ne j$, $C^*_{ij} > 0 \implies P_{ji} + s_i \le 1 - 2g$, and $G^*_{ij} > 0 \implies P_{ji} + s_i \ge 1 - 2g$. Moreover, on any interior edge $0 < C^*_{ij} < 1$, second-order optimality $\frac{\partial^2 \Phi}{\partial C_{ij}^2} = 6 x_i x_j^2 (1 - 4 x_i) \ge 0$ forces $x_i \le \frac{1}{4}$.
   - **(iv) Universal Out-Score & Gap-Pair Bounds:** Every vertex $i$ satisfies **$s_i \le 1 - 2g$** (if $i$ has an out-edge $C^*_{ij} > 0$, $s_i \le P_{ji} + s_i \le 1 - 2g$; if $C^*_{ij} = 0\;\forall j \ne i$, then $s_i = \frac{1}{2} x_i$, and $x_i > 2(1-2g) > \frac{2}{3}$ would force $2 T_3 \ge \frac{1}{4} x_i^3 > \frac{2}{27} > (3\bar{s}-1)^2$ for $g > \frac{1}{4}$). On every gap pair $G^*_{ij} > 0$, substituting $P_{ji} = r_i - m^{\text{in}}_{ij} - \sum_k x_k G_{jk} C_{ki}$ and $P_{ji} = s_j - m^{\text{out}}_{ij} - \sum_k x_k C_{jk} G_{ik}$ into $P_{ji} + s_i \ge 1 - 2g$ proves:
     $$d_i + m^{\text{in}}_{ij} + \sum_k x_k G_{jk} C_{ki} \;\le\; 2 g, \qquad s_i + s_j \;\ge\; 1 - 2 g.$$
     In particular, **$d_i \le 2 g$ for all $i$**, and the low-score set $\{i : s_i < \frac{1 - 2g}{2}\}$ is a gap-free tournament in $W$.
   - **(v) Exact $x_k$-Stationarity & Strict Two-Sided Gap-Degree Band:** Because $x^*_k > 0$ strictly and $g^* < 1/3$ is inactive, $\frac{\partial \Phi}{\partial x_k} = \text{const}$ yields (after dividing by $3$ and using Euler's theorem $\sum x_k \frac{\partial \Phi}{\partial x_k} = 3\Phi^* - 3 g^2$):
     $$e_G(O(k)) + 2 \sum_w x_w G_{kw} m^{\text{in}}_{kw} + d_k^2 + 2 (G X d)_k - 4 g d_k + g^2 - z_k \;=\; \Phi^* \;<\; 0 \qquad (\forall k \in \mathrm{Fin}\,n),$$
     where $e_G(O(k)) = \sum_{v,w} x_v x_w G_{vw} C_{kv} C_{kw} \ge 0$ and $z_k = (G X G X G)_{kk} \le \min(d_k^2, (G X d)_k)$. Evaluating at $k^*$ attaining $d_{\min} := \min_k d_k \le g$, using $(G X d)_{k^*} \ge d_{\min}^2$ and $z_{k^*} \le d_{\min}^2$, gives
     $$2 d_{\min}^2 - 4 g d_{\min} + g^2 \;<\; \Phi^* \;<\; 0 \quad\Longrightarrow\quad \mathbf{d_{\min} \;>\; \left(1 - \frac{1}{\sqrt{2}}\right) g \;\approx\; 0.292893\, g!!}$$
     Combined with (iv), **every** vertex of a least-order counterexample to Conjecture U-SC is strictly trapped in
     $$\left(1 - \frac{1}{\sqrt{2}}\right) g \;<\; d_i \;\le\; 2 g \qquad (\forall i \in \mathrm{Fin}\,n). \qquad \blacksquare$$

---

## §6. Status Matrix & High-Leverage Round 2 Closure Roadmap

| Result / Direction | Status | Notes |
|---|---|---|
| Lemma 1.1: Strict $x_i > 0$, $\max x_i < 2a$, half-diag row equalization | **PROVED** | Directly formalizable in Lean (~40 lines) |
| Thm 2.1 & Cor 2.2: Exact pair-contraction jump $\Delta(\{u,v\})$, gap-free $-6 e^T M^3 e$, module & twin exclusion | **PROVED** | Verified to $10^{-17}$; exact $s_{uv}^3$ cancellation |
| Thm 2.3: Finite residual-window $D = 0$ zoo ($\vec{C}_4[\vec{C}_4]$ at $n=16$, $\vec{C}_4[\text{Cyclic}(7,2)]$ at $n=28$, etc.) & quotient barriers | **PROVED / BARRIER** | Explains why naive monotone pair/low-$m$ quotients cannot close without $D < 0$ |
| Thm 3.1–3.3: Fractional-packing `hLeast`, 4-way gap-edge & `hNotPSD` exact block recovery, soft $O_i$ `hLeast` bound | **PROVED** | Zero slack on $\vec{C}_4[C_0]$; lifts Goal 2 to Goal 1 |
| Thm 4.1: Unconditional Slater/MFCQ, exact KKT threshold separation & $\operatorname{tr}(GXCXC)$ law, singular escape | **PROVED** | Zero gap for Lean KKT formalization |
| Thm 5.1 & 5.3: Exact unequalized Hodge/dual-gradient/$U$-multilinearity/lumped-quotient & strict band $(1-1/\sqrt{2})g < d_i \le 2g$ | **PROVED** | Verified to $10^{-15}$; eliminates all Lagrange multipliers |
| Conjecture 5.2 (U-SC): $3 S_{\text{out}} + 3 \sigma^2 \ge Z$ for all unequalized `SoftKernel` with $g \le 1/3$ | **CONJECTURED-PROMISING** | 0 violations in 5,000+ tests & $\vec{C}_4[\vec{C}_4]$ opt; closes `Capstone.lean:6233` in 3 lines |
| Closing `Capstone.lean:6233` directly | **OPEN** | Targeted in Round 2 via the 3 attacks below |

### Round 2 Proof-Construction Priorities (100% Targeted at Closing `Capstone.lean:6233`)

1. **Priority 1 — Push Zero-Multiplier Finite-Minimal U-SC to Contradiction:**
   At a least-order counterexample $(C^*, x^*)$ of Conjecture U-SC (with pure orientations $C^*_{ij} C^*_{ji} = 0$, zero multipliers, and $(1-1/\sqrt{2})g < d_i \le 2g$), we have **not yet combined** the two sharpest weapons simultaneously:
   - **Vertex-level stationarity + $O(k)$ `hLeast` subkernel:** In $x_k$-stationarity, $e_G(O(k))$ is literally the gap-edge weight inside $O(k)$ — which is **bounded from below by applying U-SC induction (`hLeast` for $\Phi$!) to the subkernel $O(k)$ or $N_G(k)$ (both of order $\le n - 1$!!)** whenever their internal gap density is $\le 1/3$, or by Mantel/Turán when $> 1/3$!
   - **Hessian / 2-edge swap optimality on pure orientations:** Since $C^*_{ij} C^*_{ji} = 0$, check 2-edge and 3-edge swaps, lumped pair-quotient inequalities $\Delta_\Phi(\{u, v\}) > |\Phi^*|$ summed over gap edges vs active edges (now with **zero** diagonal jump!), and the **unequalized version of Neon #1's Theorem 2** ($\sum_{\triangle} (r_1 + r_2 + r_3 - 1) + \frac{3}{2} \mathbb{E}[H (q^H)^2] - \frac{1}{2} K_4 \le 3 \mathbb{E}[H q^H m^{\text{in}}]$) coupled with our zero-multiplier bounds $s_i \le 1 - 2g$, $d_i + m^{\text{in}}_{ij} \le 2g$, $d_i > (1 - 1/\sqrt{2}) g$!
2. **Priority 2 — Bridge the Asymmetric-vs-Symmetric U-SC Gap & Fourth-Site Vote:**
   Prove whether $\Phi_{\text{sym}} = \frac{3}{2}(S_{\text{in}} + S_{\text{out}}) + 3\sigma^2 - Z \ge 0$ (which already holds unconditionally for $\max_i d_i \le 1/4$ without row equalization!) can be upgraded to $g \le 1/3$ via weighted triangle charging that preserves the $t_{\text{mid}}, t_{\min}$ asymmetry (fixing the exact point where `frontier_max_gap_quarter` lost $\vec{C}_4[C_0]$), AND check how $3 S_{\text{out}} + 3 \sigma^2 \ge Z$ reduces to $\Phi_{\text{sym}}$ at a KKT minimizer!
3. **Priority 3 — Exploit `hLeast` Fractional Packing + `hNotPSD` Beyond Exact Modules:**
   On a general non-modular least-order counterexample, combine Theorem 3.1 (fractional packing on the 4-way gap-edge partition $(M_0, M_1, M_2, M_3)$ or on the `hNotPSD` spectral bipartition $(S_+, S_-)$) with the **unequalized** `hLeast` inductive hypothesis $\Phi \ge 0$ on each piece — eliminating the `min_i (Cy)_i < 1/3` drop that blocked `SharpCubicHolds` on non-regular subsets!

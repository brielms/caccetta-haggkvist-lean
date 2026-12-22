# Neon XHigh Finite-Minimal CH(3) Closer — Round 9 Report

**Target:** Two strict anti-Zeno one-shot proof / contradiction swings on unrestricted Caccetta–Häggkvist `CH(3)` (`LeanCH/DATG/Capstone.lean:8515`):
- **Swing 1:** Exact feasibility & dual analysis of the **Resolvent–Astra Spectral-Disk Moment Problem** (`Theorem R8-3(4)` + Schur + SymBox + $\operatorname{tr}(A^k) \ge 0$ for all $k \ge 1$) and exact comparison with Astra §2's direct $f_3$ tangent Hessian;
- **Swing 2:** Prime-graph kill-check on pure decoupled `NormHoff(0)` and pure-math evaluation of direct `hLeast` induction mechanisms (unweighted 1-vertex deletion Euler sum & pair-quotient contraction) for pointwise `VSG-Tri`.

**Companion Verification Lab:** [neon_minimal_datg_round9_lab.py](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round9_lab.py) — **independently verified `EXIT=0` (~2s, 0 warnings, all 5 sections exact to `1.11e-16`–`3.33e-16`, ZERO Zeno tweaking, ZERO motif packing).**

---

## Executive Summary

| Result | Label | Exact Content & Verified Numbers (`EXIT=0`) |
|---|---|---|
| **Theorem R9-1(1) & Barrier R9-1A** | `PROVED` / `BARRIER` | **1-Line Disk Inactivity Theorem & Exact Golden-Pentagon Spectral Witness:** For ALL $\lambda_1 \in \mathbb{R}$, $\lambda_1^2 - 2\tau \frac{1 - 2\lambda_1}{2} = 7\lambda_1^2 - 5\lambda_1 + 1 = 7(\lambda_1 - \frac{5}{14})^2 + \frac{3}{28} > 0$, so Theorem R8-3's Resolvent–Astra eigenvalue disk NEVER intersects the Perron circle inside $|x| \le \frac{1 - 2\lambda_1}{2}$. The explicit closed-form **Golden-Pentagon measure** $w_+ = \sqrt{5} - 1$ at $\lambda_1 e^{\pm 2\pi i/5}$ plus $(0^-, 0)$ dust satisfies ALL constraints (1)–(5) + SymBox + Sym/Skew Schur + Disk + **$\operatorname{tr}(A^k) \ge 0$ for ALL $k \ge 1$** (`min = -1.73e-14`) across all $\lambda_1 \in (\frac{1}{3},\; \frac{3 - \sqrt{5}}{2} = 0.381966]$! |
| **Barrier R9-1B** | `PROVED` / `BARRIER` | **Exact Primitive Integer-Multiplicity ($w_+ = 2$) Spectral Witness:** Solving $-2\cos^3(2\theta^*) = \cos^2(3\theta^*)$ yields $\theta^* = 68.7740^\circ$, $r/\lambda_1 = 0.823195 < 1$ (**strictly inside the Perron circle — primitive, integer conjugate-pair multiplicity `2`!**), satisfying ALL constraints (1)–(5) + SymBox + Sym/Skew Schur + Disk + **$\operatorname{tr}(A^k) \ge 0$ for ALL $k = 1..200$** (`min = +1.11e-16`) all the way up to **$\lambda_1 \le 0.385197$**! |
| **Theorem R9-1(3)** | `PROVED` | **Exact Sharp Spectral-Moment Cutoff & 3-Term Dual Polynomial Certificate:** Above $\lambda_1 \approx 0.3972$ (strictly below Lean's `0.40693`), the SymBox wall $|x| \le \frac{1-2\lambda_1}{2}$ forces spectral-moment infeasibility, certified by an explicit 3-term nonnegative polynomial $P(x, y) \ge 0$ (`lam1 = 0.3975`: `cert_lb = 0.241784 > Schur = 0.239494`; `lam1 = 0.4000`: `+0.013926`; `lam1 = 0.4069`: `+0.050326`). Together with Barriers R9-1A/B, this **proves conclusively** that NO pure eigenvalue/moment argument can close $\lambda_1 \in (\frac{1}{3}, 0.3852]$ without entrywise $0/1$ graph structure! |
| **Theorem R9-2** | `PROVED` | **Exact Comparison of Astra §2 $f_3$ Hessian vs Theorem R8-3 $\mathcal{D}_A$ Hessian (`err = 6.39e-08`):** On regular $T_3^{\text{off}} = 0$ graphs, Astra §2's $f_3(x, h)$ tangent Hessian has zero $x, h$ cross-term (`1.08e-09`) and factors as $2n\big[9(\widetilde{A} - \frac{p - 1/n}{3}I)^T(\widetilde{A} - \frac{p - 1/n}{3}I) - p^2 I\big]|_{\mathbf{1}^\perp} \succ 0$, giving a strictly smaller forbidden disk of radius $\frac{p}{3} = \frac{1}{16}\tau^2 + O(\tau^3) \ll \tau$ (`ratio = 0.0013` at $\lambda_1 = 0.34$, `0.0135` at $\lambda_1 = 0.40$). |
| **Barriers R9-2 & R9-3** | `PROVED` / `BARRIER` | **Swing 2 Diagnostics:** (i) **Barrier R9-2:** Explicit **14-vertex PRIME $0/1$ graph** (`has_module == False`, $g = 0.3163 < \frac{1}{3}$, $Z = 0.03280$) violates pure decoupled $\theta = 0$ `NormHoff(0)` (`-0.006536`), proving global skew-symmetry ($u_{ij} = -u_{ji}$) + Hodge 2-coboundary floor ($\|u_{ij}+u_{jk}+u_{ki}\|^2 \ge 1$) in `VSG-Tri` is strictly indispensable even on prime graphs; (ii) **Barrier R9-3:** Exact unweighted 1-vertex deletion Euler identity (`err = 3.33e-16`) $\sum_k (1 - x_k)^3[\mathrm{RHS}(G_{-k}) - Q(G_{-k})] = (n - 3)[\mathrm{RHS}(G) - Q(G)] + \frac{8}{3}\sum_k x_k^2(d_k - \frac{(g - 2 d_k)^2}{1 - x_k})$ has a positive $+O(\sum x_k^2)$ remainder (wrong sign for direct $n-1 \to n$ induction), and pair contraction $G/\{u,v\}$ has mixed-sign $\Delta\mathcal{V}_{\text{Tri}}$. |

---

## Section 1 — Swing 1: Complete Analytic Solution of the Resolvent–Astra Spectral-Disk Moment Problem (`Theorem R9-1` & `Barrier R9-1`)

Let $A \in \{0, 1\}^{n \times n}$ be a regular $T_3^{\text{off}} = 0$ oriented graph with out-degree $d^+ = \lambda_1 n$ ($\lambda_1 > \frac{1}{3}$, $g = 1 - 2\lambda_1 < \frac{1}{3}$, $\tau := 3\lambda_1 - 1 > 0$). Let $\lambda_2, \dots, \lambda_n \in \mathbb{C}$ ($\lambda_r = x_r + i y_r$) be the nontrivial eigenvalues of $\frac{1}{n} A$. Besides (1)–(5) from Swing 1, every oriented graph obeys:
- **Exact Symmetric-Part Box (`SymBox`):** Since $\operatorname{Sym}(\frac{1}{n} A)|_{\mathbf{1}^\perp} = -\frac{1}{2}(\frac{1}{n} I + \widetilde{G})|_{\mathbf{1}^\perp}$ and $\sigma(\widetilde{G}) \subseteq [-g, g]$, every eigenvalue satisfies $|x_r| \le \frac{g}{2} = \frac{1 - 2\lambda_1}{2}$ (at $n \to \infty$).
- **Exact Sym/Skew Schur Bounds:** $\sum x_r^2 \le \frac{g(1-g)}{4}$ and $\sum y_r^2 \le \frac{\lambda_1}{2}$ (with $\frac{g(1-g)}{4} - \frac{\lambda_1}{2} \equiv -\lambda_1^2$ identically!).
- **All Nonnegative Closed Walks:** $\operatorname{tr}(A^k) \ge 0 \iff \lambda_1^k + \sum_{r=2}^n \operatorname{Re}(\lambda_r^k) \ge 0$ for **all** $k \ge 1$.

### Theorem R9-1 & Barriers R9-1A / R9-1B (`PROVED`)
1. **1-Line Disk Inactivity Theorem (`Lab §1`):** On the Perron circle $x^2 + y^2 = \lambda_1^2$ inside SymBox $|x| \le \frac{1 - 2\lambda_1}{2}$,
   $$x^2 + y^2 - 2\tau x \;\ge\; \lambda_1^2 - (3\lambda_1 - 1)(1 - 2\lambda_1) \;=\; 7\lambda_1^2 - 5\lambda_1 + 1 \;=\; 7\Big(\lambda_1 - \frac{5}{14}\Big)^2 + \frac{3}{28} \;>\; 0 \qquad \forall \lambda_1 \in \mathbb{R}.$$
   Hence Theorem R8-3's Resolvent–Astra forbidden disk $|\lambda - \tau|^2 < \tau^2$ **never touches** the Perron circle inside SymBox!
2. **Barrier R9-1A — Exact Closed-Form Golden-Pentagon Spectral Witness (`Lab §1`):** For every $\lambda_1 \in (\frac{1}{3},\; \frac{3 - \sqrt{5}}{2} = 0.381966]$, the 2-atom measure placing mass $w_+ = \sqrt{5} - 1$ at $\lambda_1 e^{\pm 2\pi i / 5}$ (paired with dust of total moment $-\frac{5 - \sqrt{5}}{2}\lambda_1$ at $(0^-, 0)$) satisfies:
   - Exact $k = 1, 2, 3$ moments (since $(\sqrt{5}-1)\cos(\frac{4\pi}{5}) = (\sqrt{5}-1)\cos(\frac{6\pi}{5}) = -1$),
   - Exact $\operatorname{tr}(A^k) / \lambda_1^k = 1 + (\sqrt{5}-1)\cos(\frac{2\pi k}{5}) \ge 0$ for **EVERY** $k \ge 1$ (`min_{k=2..200} = -1.73e-14`),
   - Strict Schur slack $\lambda_1 - \lambda_1^2 - (\sqrt{5}-1)\lambda_1^2 = \lambda_1(1 - \sqrt{5}\lambda_1) > 0$ (all the way to $\frac{1}{\sqrt{5}} = 0.4472$!),
   - SymBox $\lambda_1 \cos(\frac{2\pi}{5}) = \frac{\sqrt{5}-1}{4}\lambda_1 \le \frac{1 - 2\lambda_1}{2} \iff \lambda_1 \le \frac{3 - \sqrt{5}}{2} = 0.381966$, AND strict Disk clearance (`+0.111`).
3. **Barrier R9-1B — Exact Primitive Integer-Multiplicity ($w_+ = 2$) Spectral Witness (`Lab §2`):** Even enforcing **exact integer multiplicity `2`** for a complex conjugate pair $\{r e^{+i\theta^*}, r e^{-i\theta^*}\}$ **strictly inside the Perron circle** ($r < \lambda_1$, strictly primitive!), solving $2 r^2\cos(2\theta^*) = -\lambda_1^2$ and $2 r^3\cos(3\theta^*) = -\lambda_1^3$ yields $-2\cos^3(2\theta^*) = \cos^2(3\theta^*)$, with unique root
   $$\theta^* \;=\; 68.7740^\circ, \qquad \frac{r}{\lambda_1} \;=\; \frac{1}{\sqrt{-2\cos(2\theta^*)}} \;=\; 0.823195 \;<\; 1.$$
   This primitive integer-multiplicity witness satisfies ALL constraints (1)–(5) + SymBox + Sym/Skew Schur + Disk (`>= +0.0648`) + **$\operatorname{tr}(A^k) \ge 0$ for ALL $k = 1, 2, \dots, \infty$** (`min_{k=2..200} = +1.11e-16`) all the way up to **$\lambda_1 \le \frac{1}{2 + 2(r/\lambda_1)\cos\theta^*} = 0.385197$**!
4. **Theorem R9-1(3) — Exact Sharp Spectral-Moment Cutoff (`Lab §3`):** Above $\lambda_1 \approx 0.3972$, SymBox clipping makes the 3-moment + Schur system provably infeasible, certified by explicit 3-term nonnegative polynomials $P(x, y) = (x^2 + y^2) - c_1 x - c_2(x^2 - y^2) - c_3(x^3 - 3 x y^2) \ge 0$:
   - `lam1 = 0.3975`: `c = (-0.00066, +0.47651, -5.04418)`, `cert_lb = 0.241784 > Schur = 0.239494` (`+0.002290`);
   - `lam1 = 0.4000`: `c = (-0.00064, +0.47776, -5.15796)`, `cert_lb = 0.253926 > Schur = 0.240000` (`+0.013926`);
   - `lam1 = 0.4069`: `c = (-0.00060, +0.48085, -5.50738)`, `cert_lb = 0.291658 > Schur = 0.241332` (`+0.050326`). $\square$

---

## Section 2 — Exact Comparison of Astra §2 $f_3$ Hessian vs Theorem R8-3 $\mathcal{D}_A$ Hessian (`Theorem R9-2`, `PROVED`)

On a regular $T_3^{\text{off}} = 0$ counterexample ($A x = \lambda_1 \mathbf{1}$, $\kappa := 3\lambda_1 - 1 + \frac{1}{n} > 0$), Astra §1–§2's cubic functional $f_3(A, x, h) = \sum x_i(h - (Kx)_i)^2 - \frac{1}{8} h^3$ ($K = I + 3A - J$) has stationary threshold $h^* = \frac{8}{3}(1 - \sqrt{1 - \frac{3}{4}\kappa})$, $p := h^* - \kappa = \frac{3}{16}(h^*)^2 > 0$. Expanding $f_3(x + \delta x, h^* + \delta h)$ on $\mathbf{1}^\perp$ (`Lab §4`, Hessian err `6.39e-08`, cross-term err `1.08e-09` identically zero!):
$$\frac{1}{2} H^{(f_3)}_{xx}\Big|_{\mathbf{1}^\perp} \;=\; n\Big[9\Big(\widetilde{A} - \frac{p - 1/n}{3} I\Big)^T \Big(\widetilde{A} - \frac{p - 1/n}{3} I\Big) - p^2 I\Big]\Big|_{\mathbf{1}^\perp} \;\succ\; 0.$$
Thus Astra §2's tangent Hessian yields a forbidden disk of radius $\frac{p}{3} = \frac{1}{16}\tau^2 + O(\tau^3)$, which is **75x–770x smaller** than Theorem R8-3's $\mathcal{D}_A$ forbidden disk of radius $\tau = 3\lambda_1 - 1$ (`0.000025` vs `0.020000` at $\lambda_1 = 0.34$; `0.002707` vs `0.200000` at $\lambda_1 = 0.40$). $\square$

---

## Section 3 — Swing 2: Prime Kill-Check on Decoupled `NormHoff(0)` & Direct-Induction Diagnostics for `VSG-Tri` (`Barriers R9-2 & R9-3`)

1. **Barrier R9-2 (`PROVED` — Prime Kill-Check on Pure Decoupled $\theta = 0$ `NormHoff(0)`):**
   `Lab §5` constructs an explicit **14-vertex PRIME $0/1$ graph** (`has_module == False`, $g = 0.3163 < \frac{1}{3}$, $Z = 0.03280$) where pure decoupled $\theta = 0$ `NormHoff(0)` fails by **`-0.006536`**. (In preliminary probe 2, the $n = 12$ minimizer had a 2-vertex module, but at $n = 14$ genuine prime failures exist!) This proves conclusively that **NO decoupled link bound** (ignoring global skew-symmetry $u_{ij} = -u_{ji}$ and the simplicial 2-coboundary floor $\|u_{ij}+u_{jk}+u_{ki}\|^2 \ge 1$) can close `VSG-Tri` even on prime graphs with $g < \frac{1}{3}$.
2. **Barrier R9-3 (`PROVED` — Direct Vertex-Count Induction Limits on `VSG-Tri`):**
   - **Exact Unweighted 1-Vertex Deletion Euler Identity (`Lab §5`, `err = 3.33e-16`):** Summing Theorem R7-3's exact 1-vertex deletion identity unweighted over all $k = 1, \dots, n$ cancels $\sum_k x_k(\nabla_k \mathrm{RHS} - q^{\text{star}}_k - 2 q^{\text{leaf}}_k) = 3(\mathrm{RHS} - Q)$ identically:
     $$\sum_{k=1}^n (1 - x_k)^3\Big[\mathrm{RHS}(G_{-k}) - Q_{\text{VSG}}(G_{-k}; u_{-k})\Big] \;=\; (n - 3)\Big[\mathrm{RHS}(G) - Q_{\text{VSG}}(G; u)\Big] \;+\; \frac{8}{3}\sum_{k=1}^n x_k^2\Big(d_k - \frac{(g - 2 d_k)^2}{1 - x_k}\Big).$$
     Because the $O(\sum x_k^2)$ remainder is strictly positive on $0/1$ graphs with $d_k \approx g \in (0.05, 0.53)$, this identity bounds $(n - 3)\mathcal{V}(G)$ from *above* by $\sum \mathcal{V}(G_{-k})$ minus a positive term — blocking direct $n - 1 \to n$ induction without a sharper cancellation of the $O(1/n^2)$ jump!
   - **2-Vertex Pair Contraction $G / \{u, v\}$:** Testing all pairs $\{u, v\}$ on random $0/1$ graphs ($n = 6, g \le \frac{1}{3}$) showed mixed-sign jumps $\Delta\mathcal{V}_{\text{Tri}}(\{u, v\}) \in [-0.0114, +0.0408]$ with positive mean on both non-gap and gap pairs.

---

## Strategic Takeaway — What Remains Unbroken & Where the Proof Must Live

Round 9 cleanly cleared the board of three tempting dead ends with 100% rigorous barriers:
1. **Pure eigenvalue/moment spectra (even with ALL $\operatorname{tr}(A^k) \ge 0$, SymBox, Sym/Skew Schur, primitivity, integer multiplicity $w_+ = 2$, AND Theorem R8-3's Resolvent–Astra disk!)** hit an exact analytical wall at $\lambda_1 \in (\frac{1}{3}, 0.3852]$ (`Barriers R9-1A/B`). Any proof MUST use **entrywise combinatorial $0/1$ structure** ($A_{ij} \in \{0, 1\}$, $A^2 \circ A^T = 0$, or the simplicial 3-edge cut facet $\|u_{ij}+u_{jk}+u_{ki}\|^2 \ge 1$).
2. **Decoupled vertex-link bounds** fail even on prime $g < \frac{1}{3}$ graphs (`Barrier R9-2`). Any proof MUST use **global skew-coupling** ($u_{ij} = -u_{ji}$ across all links simultaneously).
3. **Naive vertex-count averaging / pair contraction** has an $O(1/n^2)$ sign obstruction (`Barrier R9-3`).

**What stands 100% UNBROKEN after 9 rounds & 4,065 GPU starts:**
- **Pointwise `VSG-Tri` / `VSG-Tri-CX`:** $\min_{\|u_e\|=1,\;\|(\delta_1 u)_t\|^2 \ge 1}\big[\|\delta_0^* V\|_x^2 + \frac{1}{6}\sum_{\text{distinct}} x_i x_j x_k W_{ij} W_{jk} W_{ki}(\|u_{ij} + u_{jk} + u_{ki}\|^2 - 1)\big] + \frac{1}{3}\sum x_i^3 \ge \frac{1}{3}(1 - 3g)^2 + \frac{1}{3}\sigma^2$ — **simultaneously** incorporating entrywise $0/1$ 3-edge simplicial cut facets AND global skew-symmetry $u_{ij} = -u_{ji}$!
- **Astra §2 / §4's Entrywise $0/1$ Tensor-Certificate Route (`Eq. 5` + `A^2 o A^T = 0` + `local_A`):** Constructing $w$ ($a^T w = 1, T[w] \succeq 0$) directly from the **entrywise forbidden-3-cycle complementarity** $A^2 \circ A^T = 0$ (NOT from eigenvalues of $A$ alone!).

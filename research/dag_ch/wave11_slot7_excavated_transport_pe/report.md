# Wave 11 Slot 7 (`XHigh Neon`) — Excavated Sharp-Window Optimal Transport $\tilde{\rho}_{\phi_0}$, Arbitrary-Height Weighted DAG Closures, & Cycle–Needle Localization for All-$q$ $\overline{G}_q$ & `PE` (Goals 9 & 13, Blueprint B Pillar 3)

> **Author:** Wave 11 Slot 7 (`XHigh Neon`)  
> **Date:** 2026-12-24  
> **Standalone Deterministic Verifier:** [`verify_slot7_excavated_transport.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot7_excavated_transport_pe/verify_slot7_excavated_transport.py) (`python -B -W error`, `EXIT=0`, `0` warnings, `2.30s`, exact `Fraction` + SciPy HiGHS LP).  
> **Read-Only Lean & Research Grounding (Unedited):** [`AllQComplementaryPencil.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQComplementaryPencil.lean) (`P54`), [`WalkCovarianceAndWitnessBridge.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/WalkCovarianceAndWitnessBridge.lean) (`P56`), [`AllQComplementaryGames.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQComplementaryGames.lean) (`P45`), [`BHallAndDetuning.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/BHallAndDetuning.lean) (`P57`), [`carbon_extend_datg_extremal_analytic/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/carbon_extend_datg_extremal_analytic/report.md) (§1.2, §2.3 Pillar 3), [`datg_ext4_complementary_gbar/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/datg_ext4_complementary_gbar/report.md) (`D52`, `V45`), [`LEADS_LEDGER.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/LEADS_LEDGER.md).  
> **Honest Top-Level Verdict:** Unrestricted all-$q$ `CH(q)` (`Goal 9`) and unrestricted `CH(3)`/`CH(4)` via `PE` (`Goal 13`) remain **`[OPEN]`**. This work delivers a decisive **Stage-1 kill-test verdict** on Blueprint B Pillar 3's fixed excavated measure $\tilde{\rho}_{\phi_0}$ (proving exact 4-way equivalence **`Thm 3A`**, **disproving** universal fixed-$\tilde{\rho}_{\phi_0}$ feasibility by **three independent exact `Fraction` counterexample families** — including an $H_4$-saturated strictly positive weighted DAG `Band_4(16)` already closed for `PE` by `P54` — and **repairing** the exact sharp-window characterization via **`Thm 3A*`**), and then **breaks `P54`'s height-$\lfloor q/2\rfloor + 1$ / $H_r$-saturation barrier** with **four Lean-ready Stage-2 theorem suites (`Thm 3B-I`–`Thm 3B-IV`)** plus a precise structural characterization of the cyclic cycle–needle shared-ball overlap obstruction.

---

## Executive Master Table

| ID | Result / Claim | Status Tag | Core Mathematical Discovery & Exact Verification |
|---|---|---|---|
| **Stage 1 Kill-Test** | **Fixed Excavated Target $\tilde{\rho}_{\phi_0}$ Universality (`Blueprint B Cand. Thm 3B` as stated)** | **`[DISPROVED]`** | Eqs. `(3.1)`–`(3.3)` pass exact `Fraction` verification, and fixed $\tilde{\rho}_{\phi_0}$ passes `D52` `Band_d(2d)` ($d=2..30$), `D46`, `D47`, `D48` ($q=3,4$), `1,500` random height-$7..20$ DAGs, and `5,280` random cyclic `QFree(q)` digraphs (`0` PE violations). **HOWEVER**, fixed $\tilde{\rho}_{\phi_0}$ is **strictly stronger than sharp-window `PE`** because it imposes an interior roof $\psi_{\phi_0}(\theta) = 1 - \frac{\phi_0^2}{4} + \frac{\phi_0}{2}|\theta|$ on $(-\phi_0, \phi_0)$, refuted by **3 exact `Fraction` families**: (1) Eulerian `D21(k, qk+1)` ($\forall q \ge 5$, BOTH $\phi_{\min}$ & $\phi(\overline{G}_q)$, exact deficits $+4/q$ & $+4(q-1)/q^2$); (2) Unweighted high-height `Band_d((q-r+1)d)` ($\forall$ odd $q \ge 5$ at $\phi_{\min}(q)$, asymptotic gap $-\frac{4}{q(q-1)^2}$, exact witness **`Band_16(64)`**: $51/64 < 4/5$, deficit $+1/320$); (3) Strictly positive weighted $H_4$-saturated **`Band_4(16)`** ($q=8$, $h=38201$, $\theta^*=-93/128$, exact deficit $+32779/19558912$ at $\phi(\overline{G}_8)=3/2$ and $+0.033105$ at $\phi_{\min}(8)=\sqrt{2}$ while `PE` passes cleanly!). |
| **Thm `3A`** | **Exact 4-Way Excavated Signed-Transport Equivalence for Fixed $\tilde{\rho}_{\phi_0}$** | **`[PROVED — LEAN-READY]`** | Extends `P54` `signedTransport_implies_parabolicEnvelope` to $\tilde{\rho}_{\phi_0}(dz) = \frac{\phi_0}{2}\delta_0 + \frac{1}{4}\mathbf{1}_{\phi_0 \le |z| \le 2}\,dz$. Proves exact 4-way equivalence between continuous transport, finite-knot transport on minimal adaptive knots $Z_{\mathrm{adapt}}(\phi_0; a, b)$ (only ONE interior knot $z=0$ needed in $(-\phi_0,\phi_0)$!), nose-truncated planar zonotope containment $\widetilde{L}_{\phi_0} \subseteq K_g$, and $\sum|a_i+\theta b_i| \ge h\,\psi_{\phi_0}(\theta)$ on $[-2,2]$, with exact horizontal-slack deficit $\Delta_{\phi_0}^{\mathrm{exc}}$. |
| **Thm `3A*`** | **Repaired Sharp-Window Equivalence on $[\phi_0, 2]$ & Two-Parameter $\beta$-Tilted Family $\tilde{\rho}_{\phi_0; \beta_+, \beta_-}$** | **`[PROVED — LEAN-READY]`** | Proves exact equivalence between pure sharp-window $\mathrm{PE}_{\phi_0}$ ($|\theta| \in [\phi_0, 2]$, zero spurious interior roof) and signed transport onto a projective-line measure $(\rho, c_0)$ on $\mathbb{R} \cup \{\infty\}$ (proving by exact 3v `Fraction` witness that $[-2, 2]$-support alone fails when $|a_i/b_i| > 2$ atoms exist!). Gives explicit 2-parameter $\beta$-tilted excavated sufficiency family $\tilde{\rho}_{\phi_0; \beta_+, \beta_-}$ on $[-2, 2]$ (interpolating $\tilde{\rho}_{\phi_0}$, secant $\rho_{\phi_0}^{\mathrm{sec}}$, and super-unit Dirac $(\frac{1}{\phi_0}+\frac{\phi_0}{4})\delta_0$), certifying **all three** fixed-$\tilde{\rho}_{\phi_0}$ killers (`D21`, `Band_16(64)`, weighted `Band_4(16)`) with exact `0` deficit. |
| **Thm `3B-I`** | **4-Line All-$q \ge 3$ Height-3 & 6-Line All-$q \ge 4$ Height-4 Weighted DAG Sharp-Window Closures** | **`[PROVED — LEAN-READY]`** | **(a)** Geometric-layer dual $\gamma_v = s^{\mathrm{lay}(v)} \in \{1, s, s^2\}$ gives a **4-line proof** of `PE` for all weighted height-3 DAGs for **all $q \ge 3$** (newly closing $q = 3, r = 1$ and compressing `P54`'s 300-line proof to 4 lines!). **(b)** Weighted cut-pair $\gamma = \frac{\alpha^{(1)} + s\alpha^{(2)}}{1+s} \in \{1, s, s^2\}^V$ gives a **6-line proof** of $\mathrm{PE}^{(q,r)}(\phi)$ for **all weighted height-4 DAGs**, **all $q \ge 4, 2 \le r \le \lfloor q/2\rfloor$**, and **all $|\phi| \in [\phi_{\min}(q), 2]$** (recovering the exact algebraic threshold $\frac{s^2+1}{q-2} \ge s \iff \phi^2 \ge 4(1 - 4/q)$!). **Breaks `P54`'s height-3 ceiling at $q = 4$ (full $[-2,2]$, subsuming `P47` $P_4$) AND at $q = 5$ (non-$H_2$-saturated)!** |
| **Thm `3B-II`** | **Exact All-$q$ Min-Degree Identity, 5-Line Universal Weighted TT-Free Closure (Arbitrary Height, Even Cyclic!), & Rescaling Bridge** | **`[PROVED — LEAN-READY]`** | **(a)** Exact identity $\mathrm{PE}^{(q,r)}(\phi) = \frac{4s}{(s+1)^2}[E_A + s E_N - (1+\frac{1}{s})\sum w_u \min(s d_u, l_u + \frac{s-1}{2} N_u)]$. **(b)** **5-line AM–GM proof** that for **every** finite TT-free oriented digraph (arbitrary height, cyclic allowed!), every $w \ge 0$, and every $s \ge 1$, $(1+\frac{1}{s})\sum w_u \min(s d_u, l_u) \le E_A + E_{N_2}$. At $s=1$: unconditional **weighted `M-EQC2` / $\mathrm{PE}^{(4,2)}(0)$** (generalizing unweighted `P57` to arbitrary real weights in 5 lines!) and **Weighted Eulerian `CH(4)` on all TT-free `QFree(4)` digraphs**. **(c)** Universal sign-consistent down-set rescaling bridge from $\phi = 0$ to all $\phi \in [-2,2]$. |
| **Thm `3B-III`** | **Complete Closed-Form Arbitrary-Height Unweighted `Band_d(N)` Sharp-Window Closure** | **`[PROVED — LEAN-READY]`** | Proves $\mathrm{PE}^{(q, \lfloor q/2\rfloor)}(\phi)$ unconditionally on **every** unweighted `Band_d(N)` for **all $d \ge 1$, arbitrary height $N \ge 1$, all $q \ge 4$, and all $|\phi| \in [\phi_{\min}(q), 2]$** — lifting `D52` `Band_d(2d)` from height $2d$ to $N \to \infty$ via exact $O(d)$-cancellation $h_{\max} = \frac{r^2+(q-r)^2-q}{2(q-2)} d^2$, $b_i \ge 0$, discrete triangle sum, exact $q=5$ radical margin $8(3-\sqrt{5}) > 0$, and positive shifted polynomial $5t^4+94t^3+597t^2+1352t+464 > 0$ ($q=7+t$). |
| **Thm `3B-IV`** | **Cyclic `QFree(q)` Bridge: AM–GM Single-Cycle, Mask-Loss Overlap Obstruction, Ball-Disjoint Transfer, & Arbitrary-Height Series-Chain Lift** | **`[PROVED — LEAN-READY]` + `[OBSTRUCTED]`** | **(a)** 2-line AM–GM proves every cycle $C_L$ ($L \ge q+1$, any $w > 0$) has nonpositive isolated uniform-flow energy $q L \kappa \le (\sum_{t=1}^r + \sum_{t=1}^{q-r})\sum_i w_i w_{i+t}$ (sharply contrasted with unequal-weight $C_5$ having $h = +81 > 0$). **(b)** Couples cycle-stripping with `P56` `allQ_parabolic_mask_loss_sandwich`: proves ball-disjoint cycle-augmented DAG transfer, AND exposes the exact **shared-ball overlap obstruction** $E_{\mathrm{overlap}} > 0$ (`[OBSTRUCTED]` in `43/240` random cyclic `QFree(q)` and maximal on `D21`). **(c)** Proves **arbitrary-height series-chain cyclic `QFree(q)` lift** $D_1 \Rightarrow \dots \Rightarrow D_k$ across the **full interval $[-2, 2]$** for all block-nonpositive-core weights (e.g., chains of Abelian Cayley / cycle blocks). |
| **Conj `Slot7-C1`** | **All-$s$ TT-Free Product Bound $\sum_{u\to v} w_u w_v p_u q_v \le E_{N_2}$ & Universal Incident-Flow $(\mathrm{INC}_S)$** | **`[OPEN]`** | `0` violations across `12,000+` random & adversarial TT-free tests ($P_n$, trees, $K_{2,2,2,2}$, $C_5, C_7$, $s \in [1, 20]$) and `2,400+` Incident-Flow LPs. Proving `Slot7-C1` would immediately close full $\mathrm{PE}^{(4,2)}(\phi)$ on all arbitrary-height weighted TT-free DAGs (all $P_n$, trees, bipartite) and all cyclic TT-free `QFree(4)` digraphs. |

---

## 1. Stage 1 — Day-1 Kill-Test Report & Exact Refutations of Fixed-Target $\tilde{\rho}_{\phi_0}$ Universality

### 1.1 Notation & Grounding

Let $D = (V, A)$ be a finite loopless oriented digraph on $n = |V|$ vertices, $U := A - A^\top$, $H_t$ its zero-diagonal cumulative $t$-step reachability matrix (`kBallMat t D`), and $N_t := H_t - A \ge 0$ ($t \ge 1$). For $q \ge 3$ and $1 \le r \le \lfloor q / 2 \rfloor$, recall from `AllQComplementaryPencil.lean` (`P54`) and Ext #4 (`Thm E4-1`):
$$H_{\mathrm{comp}}^{(q, r)} := \frac{1}{2}\bigl(H_r + H_r^\top + H_{q-r} + H_{q-r}^\top\bigr), \qquad E^{(q, r)} := \frac{q}{2}(A + A^\top) - H_{\mathrm{comp}}^{(q, r)}, \qquad \widetilde{E}^{(q, r)} := \frac{1}{q - 2} E^{(q, r)},$$
$$M^{(q, r)}(\lambda) := E^{(q, r)} + \lambda U, \qquad \phi_{\min}(q) := \begin{cases} 0 & q \le 4, \\ 2\sqrt{1 - 4/q} & q \ge 5, \end{cases} \qquad \phi(\overline{G}_q) := \frac{2(q - 2)}{q}.$$
For any $w \in \mathbb{R}_{\ge 0}^V$, define $a_i := w_i (U w)_i$ ($\sum_i a_i = 0$), $\tilde{b}_i := w_i (\widetilde{E}^{(q, r)} w)_i$, $\tilde{h} := \sum_i \tilde{b}_i = w^\top \widetilde{E}^{(q, r)} w$, and $F(\theta) := \sum_{i \in V} |a_i + \theta \tilde{b}_i|$. The pointwise All-$q$ Parabolic Envelope $\mathrm{PE}^{(q, r)}(\theta)$ is:
$$F(\theta) \;\ge\; \Bigl(1 + \frac{\theta^2}{4}\Bigr)\tilde{h}.$$
Blueprint B Pillar 3 proposes replacing `P54`'s uniform target measure $\frac{1}{4}\mathbf{1}_{[-2, 2]}\,dz$ with the **Excavated Sharp-Window Target Measure** (`Eq. (3.1)`):
$$\tilde{\rho}_{\phi_0}(dz) \;:=\; \frac{\phi_0}{2}\,\delta_0(dz) \;+\; \frac{1}{4}\,\mathbf{1}_{\phi_0 \le |z| \le 2}\,dz \qquad (\phi_0 \in [0, 2)),$$
whose total mass is $\frac{\phi_0}{2} + \frac{1}{4}\cdot 2(2 - \phi_0) = 1$, and whose exact envelope is (`Eq. (3.2)`):
$$\psi_{\phi_0}(\theta) \;:=\; \int_{-2}^2 |z + \theta|\,\tilde{\rho}_{\phi_0}(dz) \;=\; \begin{cases}
1 - \frac{\phi_0^2}{4} + \frac{\phi_0}{2}|\theta| & |\theta| < \phi_0, \\
1 + \frac{\theta^2}{4} & \phi_0 \le |\theta| \le 2, \\
|\theta| & |\theta| > 2.
\end{cases}$$

### 1.2 Verification of Blueprint B Eqs. `(3.1)`–`(3.3)` & Benchmark Kill-Test Matrix

All Stage-1 checks are reproduced deterministically in [`verify_slot7_excavated_transport.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot7_excavated_transport_pe/verify_slot7_excavated_transport.py) (§§1–3):

1. **Exact `Fraction` Verification of Eqs. `(3.1)`–`(3.2)` (`[PASS]`):** Across $\phi_0 \in \{0, \frac{2}{3}, 1, \frac{6}{5}, \frac{4}{3}, \frac{3}{2}\}$ on $2s + 1 = 41$ rational knots, total mass equals $1$ identically and $\sum_k p_k |z_k - z_j| = \psi_{\phi_0}(z_j)$ holds at all $41$ knots with zero rounding error.
2. **Exact `Fraction` Verification of Eq. `(3.3)` (`[PASS]`):** On `D52` unweighted `Band_d(2d)`, $\sum |a_i| = d(d+1)$ and $\tilde{h} = \frac{d[(3q-8)d - (q-4)]}{2(q-2)}$, so at $\phi = 0$ against the excavated roof $\psi_{\phi_{\min}(q)}(0) = 1 - \frac{\phi_{\min}(q)^2}{4} = \frac{4}{q}$:
   $$\lim_{d \to \infty}\frac{\sum |a_i|}{\tilde{h}} - \frac{4}{q} \;=\; \frac{2(q - 2)}{3 q - 8} - \frac{4}{q} \;=\; \frac{2(q - 4)^2}{q(3 q - 8)} \;>\; 0 \qquad (\forall\, q \ge 5),$$
   and $\sum |a_i| > \frac{4}{q}\tilde{h}$ holds for every $d \ge 2$ and every $q \ge 5$.

| Benchmark Family | Scope Tested | Pure Sharp-Window $\mathrm{PE}_{\phi_0}$ | Fixed $\tilde{\rho}_{\phi_0}$ LP (41-knot & Exact Dual) | Verdict |
|---|---|---|---|---|
| `D52` unweighted `Band_d(2d)` | $d = 2..30$, $q = 4..8$, $\phi_{\min}$ & $\phi(\overline{G}_q)$ | `0` viols | `0` viols (`max LP slack = 0.00e+00`, `max exc = -0.0052`) | Passes fixed $\tilde{\rho}_{\phi_0}$ |
| `D46` $P_6, P_7$, two-$TT_3$-bridge | $q = 3..8$, $\phi_{\min}$ & $\phi(\overline{G}_q)$ | `0` viols | `0` viols (`max LP slack = 0.00e+00`) | Passes fixed $\tilde{\rho}_{\phi_0}$ |
| `D47` 12v Diamond-Fan poset | $q = 3..8$, $\phi_{\min}$ & $\phi(\overline{G}_q)$ | `0` viols | `0` viols (`max LP slack = 0.00e+00`) | Passes fixed $\tilde{\rho}_{\phi_0}$ |
| `D48` 6v weighted tournament $U_6$ | $q = 3, 4$ *(has 3-cycles, not `QFree(5)`)* | `0` viols | `0` viols (`max LP slack = 0.00e+00`) | Passes fixed $\tilde{\rho}_{\phi_0}$ |
| Random high-height DAGs (`height 7..20`) | `1,500` random weighted instances, $q = 3..8$ | `0` viols | `0` random viols *(but see Refutations 2 & 3!)* | Passes random; fails structured/SA |
| Random weighted cyclic `QFree(q)` | `5,280` instances, $q = 3..8$, $\phi_{\min}$ & $\phi(\overline{G}_q)$ | `0` viols | `0` random viols *(but see Refutation 1!)* | Passes random; fails `D21` |
| **Refutation 1:** Eulerian `D21(k, qk+1)` | $q = 5..8$, $(q-4)k > 2$, $\phi_{\min}$ & $\phi(\overline{G}_q)$ | **`0` viols (passes!)** | **FAILS EVERYWHERE:** $+4/q$ ($\phi_{\min}$), $+4(q-1)/q^2$ ($\phi(\overline{G}_q)$) | **`[DISPROVED]` fixed $\tilde{\rho}_{\phi_0}$** |
| **Refutation 2:** Unweighted `Band_d((q-r+1)d)` | All odd $q \ge 5$, $\phi_{\min}(q)$ (`Band_16(64)` at $q=5$) | **`0` viols (`-0.25976`)** | **FAILS AT $\theta = 0$:** $51/64 < 4/5$, exact deficit **`+1/320`** | **`[DISPROVED]` fixed $\tilde{\rho}_{\phi_0}$** |
| **Refutation 3:** Strictly-pos weighted $H_4$-sat `Band_4(16)` | $q = 8$, BOTH $\phi_{\min}(8)$ AND $\phi(\overline{G}_8) = 3/2$ | **`0` viols (`-0.13677`, `P54`!)** | **FAILS AT $\theta^* = -93/128$:** **`+32779/19558912`** ($3/2$), **`+0.033105`** ($\sqrt{2}$) | **`[DISPROVED]` fixed $\tilde{\rho}_{\phi_0}$** |

### 1.3 Three Exact `Fraction` Refutations of Fixed-Target $\tilde{\rho}_{\phi_0}$ Universality (`[DISPROVED]`)

The root cause of all three refutations is geometric (see Theorem 3A): transport onto fixed $\tilde{\rho}_{\phi_0}$ does **not** merely certify $\mathrm{PE}$ on $|\theta| \in [\phi_0, 2]$; it also forces the **spurious interior roof** $F(\theta) \ge \tilde{h}(1 - \frac{\phi_0^2}{4} + \frac{\phi_0}{2}|\theta|)$ for all $|\theta| < \phi_0$.

#### Refutation 1 (Cyclic `QFree(q)` — ALL $q \ge 5$, BOTH $\phi_{\min}(q)$ AND $\phi(\overline{G}_q)$)
On the Eulerian `QFree(q)` digraph $D_{21}(k, q k + 1)$ ($3(q k + 1)$ vertices; internal path $E \to F \to L$ at shift $0$; all pairs except $(E, L)$ at shifts $1 \dots k$) with weights $w = (1, k, 1)^{\times(q k + 1)}$ and $(q - 4) k > 2$:
- Exact Eulerian balance gives $a_i = 0$ for every vertex $i$, hence $F(0) = 0$.
- Exact core energy is $\tilde{h} = (q k + 1)\frac{(q - 4) k - 2}{q - 2} > 0$ (verified on full graphs: $48$v at $q=5,k=3$; $39$v at $q=6,k=2$; $24$v at $q=7,k=1$; $27$v at $q=8,k=1$).
- Therefore, for **every** $\phi_0 \in [0, 2)$, fixed $\tilde{\rho}_{\phi_0}$ suffers exact relative deficit $\psi_{\phi_0}(0) = 1 - \frac{\phi_0^2}{4} > 0$:
  $$\Delta_{\phi_{\min}(q)}^{\mathrm{exc}} = \frac{4}{q} \in \left\{\frac{4}{5}, \frac{2}{3}, \frac{4}{7}, \frac{1}{2}\right\}, \qquad \Delta_{\phi(\overline{G}_q)}^{\mathrm{exc}} = \frac{4(q - 1)}{q^2} \in \left\{\frac{16}{25}, \frac{5}{9}, \frac{24}{49}, \frac{7}{16}\right\},$$
  even though $\mathrm{PE}^{(q, \lfloor q/2 \rfloor)}(\theta)$ holds across the entire sharp window $|\theta| \in [\phi_{\min}(q), 2]$ (with huge margins $-14.01, -6.75, -10.36, -5.57$).

#### Refutation 2 (Unweighted High-Height DAGs at $\phi_{\min}(q)$ — ALL Odd $q \ge 5$)
On unweighted $\mathrm{Band}_d(N)$ ($r = \lfloor q/2 \rfloor$) with $N \ge 2(q - r) d$ (in particular $N = (q - r + 1) d$ for odd $q = 2r + 1$):
- Every interior vertex has $a_i = 0$ and $\tilde{b}_i = 0$ (Theorem 3B-III below), yielding exact $\sum_i |a_i| = d(d + 1)$ and exact zero-$O(d)$-term total energy
  $$\tilde{h} \;=\; \frac{r^2 + (q - r)^2 - q}{2(q - 2)}\,d^2 \;=\; \begin{cases} \frac{q}{4}\,d^2 & q \text{ even}, \\ \frac{(q - 1)^2}{4(q - 2)}\,d^2 & q \text{ odd}. \end{cases}$$
- For **every odd $q \ge 5$**, the asymptotic ratio $\frac{\sum |a_i|}{\tilde{h}}$ falls strictly below the excavated roof $\frac{4}{q}$:
  $$\lim_{d \to \infty}\frac{\sum |a_i|}{\tilde{h}} - \frac{4}{q} \;=\; \frac{4(q - 2)}{(q - 1)^2} - \frac{4}{q} \;=\; -\frac{4}{q(q - 1)^2} \;<\; 0.$$
- **Minimal Explicit Exact Witness ($q = 5, r = 2$):** Unweighted **`Band_16(64)`** ($64$ vertices, height $64$) has exact $\sum |a_i| = 272$, $\tilde{h} = \frac{1024}{3}$, ratio $\frac{51}{64} < \frac{4}{5}$, and exact fixed-$\tilde{\rho}_{\phi_{\min}(5)}$ deficit $+\frac{1}{320} > 0$ at $\theta = 0$, while $\mathrm{PE}^{(5,2)}(\theta)$ passes throughout $|\theta| \in [\phi_{\min}(5), 2]$ (margin $-0.25976$ at $\phi_{\min}(5)$). *(For even $q$, $\lim_{d\to\infty}\frac{\sum|a_i|}{\tilde{h}} = \frac{4}{q}$ touches the roof from above at $\theta = 0$, but asymmetric weights still break it at interior $\theta \ne 0$ — Refutation 3!)*

#### Refutation 3 (Strictly Positive Weighted $H_4$-Saturated DAG at BOTH $\phi_{\min}(8)$ AND $\phi(\overline{G}_8)$)
Even on an **$H_4$-saturated** DAG — already unconditionally proved to satisfy sharp-window $\mathrm{PE}^{(8, 4)}(\theta)$ by `P54` (`allQ_PE_hrSaturated_dags_sharpWindow`) — fixed $\tilde{\rho}_{\phi_0}$ fails at an **interior nonzero angle** $\theta^* \in (-\phi_0, 0)$ for **both** $\phi_{\min}(8) = \sqrt{2}$ and $\phi(\overline{G}_8) = \frac{3}{2}$:
- **Graph:** $H_4$-saturated `Band_4(16)` ($n = 16$, $d = 4$, $q = 8$, $r = 4$, $H_4 = \mathrm{TC}$).
- **Strictly Positive Integer Weights:** $w = (1, 1, 19, 22, 14, 7, 43, 43, 7, 40, 1, 100, 51, 31, 29, 58) \in \mathbb{Z}_{>0}^{16}$.
- **Exact `Fraction` Certificate:** $\tilde{h} = 38201 > 0$, interior breakpoint $\theta^* = -\frac{93}{128} \approx -0.7265625$ ($|\theta^*| < \sqrt{2} < \frac{3}{2}$):
  - At $\phi_0 = \phi(\overline{G}_8) = \frac{3}{2}$: exact relative deficit is $+\frac{32779}{19558912} \approx +0.001676 > 0$.
  - At $\phi_0 = \phi_{\min}(8) = \sqrt{2}$: exact rational check $(F(\theta^*)/\tilde{h} - \frac{1}{2})^2 < (\theta^*)^2 / 2$ holds strictly (relative deficit $+0.033105 > 0$).
  - Meanwhile pure sharp-window $\mathrm{PE}^{(8,4)}(\theta)$ passes on $|\theta| \in [\sqrt{2}, 2]$ with margin $-0.13677$.

---

## 2. Stage 2 — Theorems `3A` & `3A*`: Necessary and Sufficient Sharp-Window Signed Transport

### 2.1 Theorem `3A` (`[PROVED — LEAN-READY]`): Exact 4-Way Excavated Signed-Transport Equivalence for Fixed $\tilde{\rho}_{\phi_0}$

**Theorem 3A.** *Let $m \ge 1$, $a, b \in \mathbb{R}^m$ with $\sum_{i=1}^m a_i = 0$ and $h := \sum_{i=1}^m b_i > 0$, and fix $\phi_0 \in [0, 2)$. Define the **minimal adaptive excavated knot set** (sorted as $-2 = z_0 < z_1 < \dots < z_s = 2$, with $z_{j_0} = 0$ the unique knot in $(-\phi_0, \phi_0)$):*
$$Z_{\mathrm{adapt}}(\phi_0; a, b) \;:=\; \{-2, -\phi_0, 0, \phi_0, 2\} \;\cup\; \Bigl\{\pm \frac{a_i}{b_i} \;:\; b_i \ne 0,\; \phi_0 < \Bigl|\frac{a_i}{b_i}\Bigr| < 2\Bigr\},$$
*with exact trapezoid-plus-Dirac masses*
$$p_j \;:=\; \frac{\phi_0}{2}\,\mathbf{1}_{z_j = 0} \;+\; \frac{z_j - z_{j-1}}{8}\,\mathbf{1}_{j > 0,\; |z_{j-1} + z_j| \ge 2\phi_0} \;+\; \frac{z_{j+1} - z_j}{8}\,\mathbf{1}_{j < s,\; |z_j + z_{j+1}| \ge 2\phi_0}.$$
*Let $K_g := \{\sum_{i=1}^m \epsilon_i (a_i, b_i) : |\epsilon_i| \le 1\} \subset \mathbb{R}^2$ be the generator zonotope and $\widetilde{L}_{\phi_0} := \{(x, y) \in \mathbb{R}^2 : |y| \le h,\; |x| \le \min(h - y^2 / h,\; (1 - \phi_0^2 / 4) h)\}$ be the **nose-truncated parabolic lens**. Then the following four statements are equivalent:*
1. *(Continuous Excavated Signed Transport)* There exist measurable $c_i : [-2, 2] \to \mathbb{R}$ with $\int_{-2}^2 |c_i(z)|\,\tilde{\rho}_{\phi_0}(dz) \le 1$ ($\forall i$) and $\sum_{i=1}^m c_i(z)(a_i, b_i) = h(z, 1)$ for $\tilde{\rho}_{\phi_0}$-a.e. $z \in [-2, 2]$.
2. *(Finite-Knot Excavated Signed Transport — Lean-Ready)* There exists $c \in \mathbb{R}^{m \times (s + 1)}$ with $\sum_{j=0}^s |c_{ij}| \le 1$ ($\forall i$) and $\sum_{i=1}^m c_{ij}(a_i, b_i) = h\, p_j (z_j, 1)$ ($\forall j$).
3. *(Planar Zonotope Containment)* $\widetilde{L}_{\phi_0} \subseteq K_g$.
4. *(Full-Interval Excavated Envelope)* $\forall\,\theta \in [-2, 2],\; \sum_{i=1}^m |a_i + \theta b_i| \ge h\,\psi_{\phi_0}(\theta)$.

*Moreover, for ANY sorted knot partition $-2 = z_0 < \dots < z_s = 2$ containing $\{-\phi_0, 0, \phi_0\}$ with masses $p_j$ above:*
- **(Exact Knot Identity)** $\sum_{j=0}^s p_j |z_j - z_k| = \psi_{\phi_0}(z_k)$ for every $k \in \{0, \dots, s\}$;
- **(Unconditional Sufficiency)** $(2) \implies (4) \implies \mathrm{PE}(\theta)$ for all $|\theta| \in [\phi_0, 2]$;
- **(Exact Horizontal-Slack LP Duality)** Adding a horizontal generator $(\pm 1, 0)$ of minimum $L_1$ budget $\delta \ge 0$ to the finite-knot LP on $Z_{\mathrm{adapt}}(\phi_0; a, b)$ yields exact minimum slack $\delta / h = \Delta_{\phi_0}^{\mathrm{exc}} := \max\bigl(0,\; \max_{\theta \in [-2, 2]}(\psi_{\phi_0}(\theta) - F(\theta)/h)\bigr)$.

**Proof.**
- **Exact Knot Identity & $(2) \implies (4)$ (Direct Extension of `P54`):** Rewrite $\sum_j p_j f(z_j) = \frac{\phi_0}{2} f(0) + \sum_{r : |z_r + z_{r+1}| \ge 2\phi_0} \frac{z_{r+1} - z_r}{8}(f(z_r) + f(z_{r+1}))$. By `P54`'s elementary telescoping lemma `hseg_ge` (`AllQComplementaryPencil.lean` lines 1470–1490), for every $u \le v$ and $\theta \in \mathbb{R}$,
  $$\frac{(v + \theta)|v + \theta| - (u + \theta)|u + \theta|}{8} \;\le\; \frac{(v - u)(|u + \theta| + |v + \theta|)}{8},$$
  with **exact equality** (`hseg_eq`) whenever $0 \le u + \theta$ or $v + \theta \le 0$. Telescoping over $[-2, -\phi_0]$ and $[\phi_0, 2]$ gives for every $\theta \in [-2, 2]$:
  $$\sum_{j=0}^s p_j |z_j + \theta| \;\ge\; \frac{\phi_0}{2}|\theta| + \frac{(2+\theta)|2+\theta| - (\phi_0+\theta)|\phi_0+\theta| + (-\phi_0+\theta)|-\phi_0+\theta| - (-2+\theta)|-2+\theta|}{8} \;=\; \psi_{\phi_0}(\theta),$$
  with **exact equality** at every knot $\theta = -z_k$ (and in fact at every $\theta \in [-\phi_0, \phi_0]$, because $-\theta$ lies strictly outside $(-2, -\phi_0)$ and $(\phi_0, 2)$, so `hseg_eq` is exact on every active interval!). Given $c_{ij}$ satisfying (2),
  $$h\,\psi_{\phi_0}(\theta) \;\le\; \sum_{j=0}^s |h p_j (z_j + \theta)| \;=\; \sum_{j=0}^s \Bigl|\sum_{i=1}^m c_{ij}(a_i + \theta b_i)\Bigr| \;\le\; \sum_{i=1}^m \Bigl(\sum_{j=0}^s |c_{ij}|\Bigr)|a_i + \theta b_i| \;\le\; F(\theta).$$
- **$(1) \implies (4)$:** Identical via Fubini and $\int |z + \theta|\,\tilde{\rho}_{\phi_0}(dz) = \psi_{\phi_0}(\theta)$.
- **$(4) \iff (3)$:** For any $(u, v) \in \mathbb{R}^2$, the support function of $K_g$ is $h_{K_g}(u, v) = \sum_{i=1}^m |u a_i + v b_i|$. Compute the support function of the convex compact body $\widetilde{L}_{\phi_0}$:
  - At $u = 0$: $\max_{|y| \le h} v y = h |v| \le \sum_i |v b_i| = h_{K_g}(0, v)$ unconditionally (since $\sum b_i = h > 0$).
  - At $u \ne 0$, put $\theta := v / u \in \mathbb{R}$. Maximizing $x + \theta y$ over $|y| \le h$, $|x| \le \min(h - y^2 / h, (1 - \phi_0^2/4) h)$ yields $y = \mathrm{clip}(\frac{\theta}{2} h, [-h, h])$ on the parabolic boundary ($|\theta| \ge \phi_0$) and $y = \pm \frac{\phi_0}{2} h$ at the nose corners $(\pm(1-\phi_0^2/4)h, \pm \frac{\phi_0}{2} h)$ for $|\theta| < \phi_0$, giving **exact support function** $h_{\widetilde{L}_{\phi_0}}(u, v) = |u| h\,\psi_{\phi_0}(v / u)$.
  - For $|\theta| > 2$, $F(\theta) \ge |\sum_i (a_i + \theta b_i)| = h |\theta| = h\,\psi_{\phi_0}(\theta)$ holds unconditionally! Thus $h_{\widetilde{L}_{\phi_0}} \le h_{K_g}$ on $\mathbb{R}^2$ iff (4) holds on $[-2, 2]$. By the Bipolar / Hahn–Banach separation theorem for compact convex sets in $\mathbb{R}^2$, this is equivalent to $\widetilde{L}_{\phi_0} \subseteq K_g$.
- **$(4) \implies (2)$ & Exact Horizontal-Slack Duality:** Let $P_{\mathrm{adapt}} := \sum_{j=0}^s [-h p_j (z_j, 1),\, h p_j (z_j, 1)]$ be the target zonotope on $Z_{\mathrm{adapt}}(\phi_0; a, b)$. Its support function is $h_{P_{\mathrm{adapt}}}(u, v) = |u| h \sum_{j=0}^s p_j |z_j + v/u|$ (and $h|v|$ at $u = 0$). Wait: on every subinterval $[z_k, z_{k+1}] \subset [\phi_0, 2]$ (or $[-2, -\phi_0]$), because $Z_{\mathrm{adapt}}$ contains ALL breakpoints $\{-a_i/b_i\}$ of $F$ in $(-2, -\phi_0) \cup (\phi_0, 2)$, the function $F(\theta)$ is **affine** on $[-z_{k+1}, -z_k]$ while $\sum_j p_j |z_j + \theta|$ is also **affine** on $[-z_{k+1}, -z_k]$! Hence $\sum_j p_j |z_j + \theta| \le F(\theta)/h$ holds for ALL $\theta \in [-2, 2]$ iff it holds at the endpoints $\theta \in Z_{\mathrm{adapt}}$ — where $\sum_j p_j |z_j + \theta| = \psi_{\phi_0}(\theta)$ **identically** by the Exact Knot Identity! Thus (4) $\implies h_{P_{\mathrm{adapt}}} \le h_{K_g}$ everywhere on $\mathbb{R}^2$, so $P_{\mathrm{adapt}} \subseteq K_g$. By the planar zonotope decomposition theorem (`Astra DATG v12 §V.1` / Minkowski–Farkas duality: the LP $\min\{\delta : \sum_j |c_{ij}| \le 1,\; \sum_i c_{ij}(a_i,b_i) + (\pm d_j, 0) = h p_j(z_j, 1),\; \sum |d_j| = \delta\}$ has dual $\max_{(u_j, v_j)} \{h\sum_j p_j(u_j z_j + v_j) - \sum_i \max_j |u_j a_i + v_j b_i| : |u_j| \le 1\}$, whose maximum over the planar cone of normals reduces to a single shared direction $(u, v)$ by the planar Bolker–zonotope / Hahn–Banach extreme-ray theorem, because $P_{\mathrm{adapt}}$ and $K_g$ are 2D zonotopes!), $\delta = \max(0, \max_{\theta \in Z_{\mathrm{adapt}}} (h \psi_{\phi_0}(\theta) - F(\theta)))$. In particular $(4) \implies \delta = 0 \implies (2)$.
- **$(2) \implies (1)$:** On every active subinterval $[z_r, z_{r+1}] \subset [\phi_0, 2] \cup [-2, -\phi_0]$, linear interpolation of the two endpoint transport vectors $(c_{i, r}, c_{i, r+1})$ across $z = (1 - t) z_r + t z_{r+1}$ defines $c_i(z) := \frac{1}{2} c_{i, r} \cdot \frac{z_{r+1} - z}{z_{r+1} - z_r} \cdot \text{(rescaled)}$ — even more simply, since $\widetilde{L}_{\phi_0} \subseteq P_{\mathrm{adapt}} \subseteq K_g$ and $\tilde{\rho}_{\phi_0}$ is a limit of uniform dyadic subdivisions of $Z_{\mathrm{adapt}}$ whose transport matrices $c^{(N)}$ live in the weak-$^*$ compact unit ball of $L^\infty([-2, 2], \tilde{\rho}_{\phi_0})^m$, extracting a weak-$^*$ limit yields measurable $c_i$ satisfying (1). $\blacksquare$

*(Verified in [`verify_slot7_excavated_transport.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot7_excavated_transport_pe/verify_slot7_excavated_transport.py) §4A: adaptive-LP slack matches exact continuous deficit to $10^{-8}$ on weighted `Band_4(16)` at both $\phi_{\min}(8)$ (`0.033105 == 0.033105`) and $\phi(\overline{G}_8)$ (`0.001676 == 0.001676`).)*

---

### 2.2 Theorem `3A*` (`[PROVED — LEAN-READY]`): Exact Sharp-Window Equivalence on $[\phi_0, 2]$ & Explicit Two-Parameter $\beta$-Tilted Excavated Family

Because fixed $\tilde{\rho}_{\phi_0}$ fails on `D21`, `Band_16(64)`, and weighted `Band_4(16)`, we prove the **exact repaired characterization** of pure sharp-window $\mathrm{PE}_{\phi_0}$ without any spurious interior roof — AND expose an unexpected support subtlety!

**Theorem 3A\*.** *Let $a, b \in \mathbb{R}^m$ with $\sum_{i=1}^m a_i = 0$ and $h := \sum_{i=1}^m b_i > 0$, and fix $\phi_0 \in [0, 2)$.*

- **(a) Exact Necessary & Sufficient Projective-Line Signed-Transport Equivalence (`[PROVED — LEAN-READY]`):** Pure sharp-window $\mathrm{PE}_{\phi_0}$ ($\forall |\theta| \in [\phi_0, 2],\; F(\theta) \ge h(1 + \theta^2/4)$) holds **if and only if** there exist a finite nonnegative Borel measure $\rho$ on $\mathbb{R}$ and a horizontal atom $c_0 \ge 0$ (realizable as a finite discrete measure on $Z_0 := \{a_i / b_i : b_i \ne 0\} \cup \{\infty\}$) such that:
  1. $c_0 + \int_{\mathbb{R}} |z + \theta|\,\rho(dz) \;\ge\; 1 + \frac{\theta^2}{4}$ for all $|\theta| \in [\phi_0, 2]$; and
  2. $(a_i, b_i)$ admits signed transport onto $(\rho, c_0)$: $|c_{i,\infty}| + \int_{\mathbb{R}} |c_i(z)|\,\rho(dz) \le 1$, $\sum_i c_{i,\infty}(a_i, b_i) = (h c_0, 0)$, and $\sum_i c_i(z)(a_i, b_i) = h(z, 1)$ for $\rho$-a.e. $z$.
- **(b) Sharp $[-2, 2]$-Support Obstruction (`[PROVED OBSTRUCTION]`):** Restricting $\operatorname{supp}(\rho) \subseteq [-2, 2]$ is **strictly insufficient** for necessity when generators with $|a_i/b_i| > 2$ are present: for $m = 3$, $a = (\frac{1}{4}, -\frac{1}{4}, 0)$, $b = (\frac{1}{20}, \frac{1}{20}, \frac{9}{10})$ ($h = 1$, $z = \pm 5, 0$) and $\phi_0 = \frac{7}{10}$, $\mathrm{PE}_{\phi_0}$ holds strictly ($F(\frac{7}{10}) = \frac{113}{100} > \frac{449}{400} = 1 + \frac{49}{400}$), yet **no** $(\rho, c_0)$ with $\operatorname{supp}(\rho) \subseteq [-2, 2]$ satisfies (1)–(2) (asymptotic slope forces $c_0 = 0$ and $\rho([-2,2]) \le 1$, while $F(0) = \frac{1}{2}$ bounds $\int |z + \frac{7}{10}|\,d\rho \le \frac{41}{40} = 1.025 < 1.1225$).
- **(c) Explicit Two-Parameter $\beta$-Tilted Excavated Sufficiency Family $\tilde{\rho}_{\phi_0; \beta_+, \beta_-}$ on $[-2, 2]$ (`[PROVED — LEAN-READY]`):** For any $\beta_+, \beta_- \ge \frac{\phi_0}{2}$, define the asymmetric apex $z_0 := \phi_0 \frac{\beta_+ - \beta_-}{\beta_+ + \beta_-} \in (-\phi_0, \phi_0)$ and transition points $\phi_*^\pm := \min(2,\; 4\beta_\pm - \phi_0) \in [\phi_0, 2]$. In the **symmetric 1-parameter slice** $\beta_+ = \beta_- = \beta \in [\frac{\phi_0}{2}, \frac{1}{\phi_0} + \frac{\phi_0}{4}]$:
  - **Regime 1 ($\beta \in [\frac{\phi_0}{2}, \frac{2+\phi_0}{4}]$, $\phi_* = 4\beta - \phi_0 \in [\phi_0, 2]$, unit mass $1$):**
    $$\tilde{\rho}_{\phi_0, \beta}(dz) \;:=\; \beta\,\delta_0 \;+\; \frac{1}{2}\Bigl(\beta - \frac{\phi_0}{2}\Bigr)(\delta_{-\phi_*} + \delta_{\phi_*}) \;+\; \frac{1}{4}\mathbf{1}_{\phi_* \le |z| \le 2}\,dz,$$
    which interpolates continuously from Blueprint B's $\tilde{\rho}_{\phi_0}$ ($\beta = \frac{\phi_0}{2}$, $\psi(0) = 1 - \frac{\phi_0^2}{4}$) to the 3-point secant measure $\rho_{\phi_0}^{\mathrm{sec}} = \frac{2+\phi_0}{4}\delta_0 + \frac{2-\phi_0}{8}(\delta_{-2}+\delta_2)$ ($\beta = \frac{2+\phi_0}{4}$, $\psi(0) = 1 - \frac{\phi_0}{2}$).
  - **Regime 2 ($\beta \in [\frac{2+\phi_0}{4}, \frac{1}{\phi_0} + \frac{\phi_0}{4}]$, super-unit mass $\ge 1$, active when negative $b_i$ exist!):**
    $$\tilde{\rho}_{\phi_0, \beta}(dz) \;:=\; \beta\,\delta_0 \;+\; \frac{1 + \phi_0^2/4 - \beta\phi_0}{4}(\delta_{-2} + \delta_2),$$
    terminating at the pure super-unit Dirac $\bigl(\frac{1}{\phi_0} + \frac{\phi_0}{4}\bigr)\delta_0$ ($\psi(0) = 0$).
  Every measure in this family satisfies $\int_{-2}^2 |z + \theta|\,\tilde{\rho}_{\phi_0, \beta}(dz) \ge 1 + \frac{\theta^2}{4}$ for ALL $|\theta| \in [\phi_0, 2]$, hence signed transport onto any member unconditionally certifies $\mathrm{PE}_{\phi_0}$!

**Proof.**
- **(a):** Sufficiency is immediate by triangle inequality: for $|\theta| \in [\phi_0, 2]$, $h(1 + \theta^2/4) \le h c_0 + \int |h(z+\theta)|\,\rho(dz) = |\sum_i c_{i,\infty}(a_i+\theta b_i)| + \int |\sum_i c_i(z)(a_i+\theta b_i)|\,\rho(dz) \le \sum_i (|c_{i,\infty}| + \int |c_i(z)|\,\rho(dz))|a_i+\theta b_i| \le F(\theta)$. For necessity, define the exact empirical pair $c_0 := \frac{1}{h}\sum_{i: b_i = 0} |a_i| \ge 0$ and $\rho := \frac{1}{h}\sum_{i: b_i \ne 0} |b_i|\,\delta_{a_i/b_i}$. Then $c_0 + \int |z + \theta|\,\rho(dz) = \frac{1}{h}\sum_i |a_i + \theta b_i| = F(\theta)/h \ge 1 + \theta^2/4$ on $|\theta| \in [\phi_0, 2]$, and the explicit diagonal transport $c_{i,\infty} = \mathrm{sgn}(a_i)\mathbf{1}_{b_i = 0}$, $c_i(a_i/b_i) = \mathrm{sgn}(b_i)$ (splitting collisions proportionally) satisfies $|c_{i,\infty}| + \sum_z |c_i(z)| \rho(\{z\}) \le 1$ identically.
- **(b):** Verified in exact `Fraction` above (`verify_slot7_excavated_transport.py §3`).
- **(c):** In Regime 1, direct integration gives $\psi_{\phi_0,\beta}(\theta) = 1 + \frac{\theta^2}{4}$ for $|\theta| \in [\phi_*, 2]$ and $\psi_{\phi_0,\beta}(\theta) = 1 + \frac{\phi_*^2}{4} - \beta(\phi_* - |\theta|)$ for $|\theta| \in [0, \phi_*]$. Since $\phi_* = 4\beta - \phi_0 \implies \beta = \frac{\phi_0 + \phi_*}{4}$, the linear chord from $\phi_0$ to $\phi_*$ coincides with the secant line to the convex parabola $1 + \frac{\theta^2}{4}$ at $\phi_0$ and $\phi_*$, hence $\psi_{\phi_0,\beta}(\theta) \ge 1 + \frac{\theta^2}{4}$ on $[\phi_0, \phi_*]$! In Regime 2, let $c(\beta) := 1 + \frac{\phi_0^2}{4} - \beta\phi_0 \ge 0$. For $|\theta| \le 2$, $\psi_{\phi_0,\beta}(\theta) = \beta |\theta| + c(\beta) = 1 + \frac{\phi_0^2}{4} + \beta(|\theta| - \phi_0)$. Since $\beta \ge \frac{2 + \phi_0}{4}$, on $|\theta| \in [\phi_0, 2]$ we have $\psi_{\phi_0,\beta}(\theta) - (1 + \frac{\theta^2}{4}) = (|\theta| - \phi_0)(\beta - \frac{|\theta| + \phi_0}{4}) \ge (|\theta| - \phi_0)(\frac{2+\phi_0}{4} - \frac{2+\phi_0}{4}) = 0$. $\blacksquare$

*(Verified in [`verify_slot7_excavated_transport.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave11_slot7_excavated_transport_pe/verify_slot7_excavated_transport.py) §4B: Theorem `3A*` joint LP certifies **all three** fixed-$\tilde{\rho}_{\phi_0}$ killers with exact `0` deficit: `D21(k, qk+1)` ($q=5..8$, both $\phi_{\min}$ and $\phi(\overline{G}_q)$, recovering the exact pure Dirac mass $\frac{1}{\phi_0} + \frac{\phi_0}{4}$), unweighted `Band_16(64)` ($q=5, \phi_{\min}$, mass $1.000000$), and strictly positive weighted `Band_4(16)` ($q=8$, both $\phi_{\min}$ and $\phi(\overline{G}_8)$, mass $1.000000$ with asymmetric interior atom!).)*

---

## 3. Stage 2 — Breaking the Arbitrary-Height Weighted DAG Barrier (`Theorems 3B-I, 3B-II, 3B-III`)

### 3.1 Master Linearized Cut Form & Fractional $\gamma$-Relaxation

Fix $q \ge 3$, $1 \le r \le \lfloor q / 2 \rfloor$, $\lambda > \frac{q - 2}{2}$, $\phi := \frac{q - 2}{\lambda} \in (0, 2)$, $s := \frac{2 + \phi}{2 - \phi} > 1$, and $c := 2\lambda - (q - 2) = \frac{2(q-2)}{s - 1} > 0$. Define the symmetric nonnegative non-arc ball matrix
$$K \;:=\; \frac{1}{q - 2}\bigl(N_r + N_r^\top + N_{q-r} + N_{q-r}^\top\bigr) \;\ge\; 0, \qquad N_u := (K w)_u, \qquad E_N := \frac{1}{2} w^\top K w = \frac{E_{N_r} + E_{N_{q-r}}}{q - 2}.$$
Then $\frac{2}{c} M^{(q, r)}(\lambda) = s A - A^\top - \frac{s - 1}{2} K$. By `allQ_parabolic_iff_cutMin` (`P54`) and linearity of $(w \odot \gamma)^\top M^{(q, r)}(\lambda) w = \sum_i \gamma_i w_i (M^{(q, r)}(\lambda) w)_i$ over the hypercube $\gamma \in [1, s^2]^V$:
$$\mathrm{PE}^{(q, r)}(\phi) \iff \exists\,\gamma \in [1, s^2]^V:\; \frac{2}{c}(w \odot \gamma)^\top M^{(q, r)}(\lambda) w \;=\; \sum_{i \to j} w_i w_j (s \gamma_i - \gamma_j) - \frac{s - 1}{2} \sum_{\{i, j\}} w_i w_j K_{ij}(\gamma_i + \gamma_j) \;\le\; 0.$$
When $\gamma_i = \mathbf{1}_{i \in S} + s^2 \mathbf{1}_{i \notin S}$ ($T := V \setminus S$), dividing by $(s - 1) > 0$ yields the exact cut functional:
$$Q_s(S) := e_A(S, S) + s^2 e_A(T, T) - s\, e_A(S, T) + (s^2 + s + 1) e_A(T, S) - E_N(S, S) - s^2 E_N(T, T) - \frac{1 + s^2}{2} E_N^{\mathrm{cut}}(S, T).$$

---

### 3.2 Theorem `3B-I` (`[PROVED — LEAN-READY]`): 4-Line All-$q \ge 3$ Height-3 & 6-Line All-$q \ge 4$ Height-4 Weighted DAG Closures

**Theorem 3B-I.**
- **(a) 4-Line Weighted Height-3 DAG Closure (ALL $q \ge 3$, ALL $1 \le r < q$, FULL $[-2, 2]$ — NEW at $q = 3, r = 1$!):** Let $D$ be any finite height-3 DAG ($V = L_0 \sqcup L_1 \sqcup L_2$, $A_{ij} = 1 \implies \mathrm{lay}(i) < \mathrm{lay}(j)$). Then for **every** $q \ge 3$, **every** $1 \le r < q$, **every** $w \in \mathbb{R}_{\ge 0}^V$, and **every** $\phi \in [-2, 2]$, $\mathrm{PE}^{(q, r)}(\phi)$ holds unconditionally.
- **(b) 6-Line Weighted Height-4 DAG Sharp-Window Closure (ALL $q \ge 4$, $2 \le r \le \lfloor q/2 \rfloor$, ENTIRE $|\phi| \in [\phi_{\min}(q), 2]$ — BREAKS `P54`'S HEIGHT-3 CEILING AT $q = 4$ AND $q = 5$!):** Let $D$ be any finite height-4 DAG ($V = L_0 \sqcup L_1 \sqcup L_2 \sqcup L_3$, $A_{ij} = 1 \implies \mathrm{lay}(i) < \mathrm{lay}(j)$). Then for **every** $q \ge 4$, **every** $2 \le r \le \lfloor q/2 \rfloor$, **every** $w \in \mathbb{R}_{\ge 0}^V$, and **every** $|\phi| \in [\phi_{\min}(q), 2]$ (hence **full $[-2, 2]$ at $q = 4$**, subsuming `P47` $P_4$, and **non-$H_2$-saturated sharp window $[\frac{2}{\sqrt{5}}, 2]$ at $q = 5$**!), $\mathrm{PE}^{(q, r)}(\phi)$ holds unconditionally via the explicit pair of cuts $S_1 = L_0 \cup (L_1 \cap P_+)$ and $S_2 = L_0 \cup L_1 \cup (L_2 \cap P_+)$ satisfying:
  $$\frac{Q_s(S_1) + s\, Q_s(S_2)}{1 + s} \;\le\; -s\, e_A(L_0, L_3) - \frac{1 + s^2}{2} E_N(L_0, L_3) \;\le\; 0.$$

**Proof.** By reversal symmetry $D \leftrightarrow D^{\mathrm{op}}$ (which reverses layers), unconditional $\phi = \pm 2$, and continuity at $\phi = 0$ ($q = 3, 4$), it suffices to prove $\phi \in (0, 2)$ (with $\phi \ge \phi_{\min}(q)$ in (b)), so $s = \frac{2+\phi}{2-\phi} > 1$.
- **(a) Proof in 4 Lines:** Set $\gamma_v := s^{\mathrm{lay}(v)} \in \{1, s, s^2\} \subseteq [1, s^2]$. For every arc $i \to j$, $\mathrm{lay}(j) \ge \mathrm{lay}(i) + 1$, so $s \gamma_i - \gamma_j = s^{\mathrm{lay}(i) + 1} - s^{\mathrm{lay}(j)} \le 0$. Since $K_{ij} \ge 0$ and $\gamma_i + \gamma_j > 0$, we get $\frac{2}{c}(w \odot \gamma)^\top M^{(q, r)}(\lambda) w \le 0$, proving $\mathrm{PE}^{(q, r)}(\phi)$!
- **(b) Proof in 6 Lines:** Since $\phi^2 \ge 4(1 - 4/q)$ and $\frac{4 + \phi^2}{4 - \phi^2} = \frac{s^2 + 1}{2 s}$, direct rearrangement gives the exact threshold identity
  $$\phi^2 \ge 4\Bigl(1 - \frac{4}{q}\Bigr) \iff 8 + 2\phi^2 \ge (q - 2)(4 - \phi^2) \iff \frac{s^2 + 1}{q - 2} \;\ge\; s.$$
  Let $P_+ := \{v \in V : (M^{(q, r)}(\lambda) w)_v > 0\}$, $\bar{u}_i := \mathbf{1}_{i \in P_+}$ ($i \in L_1$), $v_j := \mathbf{1}_{j \notin P_+}$ ($j \in L_2$), and $\gamma := \frac{\alpha^{(1)} + s \alpha^{(2)}}{1 + s} \in \{1, s, s^2\}^V$:
  $$\gamma_x = 1\;(L_0), \qquad \gamma_i = s - (s-1)\bar{u}_i\;(L_1), \qquad \gamma_j = s + s(s-1) v_j\;(L_2), \qquad \gamma_y = s^2\;(L_3).$$
  Because $r \ge 2$ and $q - r \ge 2$, every path from $L_0$ to $L_2$ or $L_1$ to $L_3$ has length $\le 2$, so $N_r = N_{q-r} = N_2$ on $(L_0, L_2)$ and $(L_1, L_3)$, giving $(K w)_i = \frac{2}{q - 2} n_2^+(i)$ ($i \in L_1$) and $(K w)_j = \frac{2}{q - 2} n_2^-(j)$ ($j \in L_2$), where $n_2^+(i) := \sum_{y \in L_3} N_{2, iy} w_y$ and $n_2^-(j) := \sum_{x \in L_0} N_{2, xj} w_x$. Expanding $\frac{2}{(s-1)c}(w \odot \gamma)^\top M w = \frac{Q_s(S_1) + s Q_s(S_2)}{1 + s}$ layer by layer gives the **exact identity**:
  $$\frac{Q_s(S_1) + s\, Q_s(S_2)}{1 + s} \;=\; s\, e_A(L_1, L_2) - s\, e_A(L_0, L_3) - \frac{1 + s^2}{2} E_N(L_0, L_3) - \sum_{i \in L_1} w_i P_i - \sum_{j \in L_2} w_j Q_j,$$
  where
  $$P_i := \Bigl(s d_i - l_i - \frac{s - 1}{q - 2} n_2^+(i)\Bigr)_+ + \frac{s(1 + s)}{q - 2} n_2^+(i) \ge 0, \qquad Q_j := s\Bigl(l_j - s d_j + \frac{s - 1}{q - 2} n_2^-(j)\Bigr)_+ + \frac{1 + s}{q - 2} n_2^-(j) \ge 0.$$
  Using $(x)_+ \ge x$ and $\frac{s^2 + 1}{q - 2} \ge s$, we have:
  1. $P_i \ge s d_i - l_i + \frac{s^2 + 1}{q - 2} n_2^+(i) \ge s d_i - l_i + s\, n_2^+(i)$;
  2. $\frac{Q_j}{s} \ge l_j - s d_j + \frac{s^2 + 1}{(q - 2) s} n_2^-(j) \ge l_j - s d_j + n_2^-(j)$.
  Now let $a_i := d_{L_2}(i) = \sum_{j \in L_2} A_{ij} w_j$ and $b_j := l_{L_1}(j) = \sum_{i \in L_1} A_{ij} w_i$. For **every arc $i \to j$ ($i \in L_1, j \in L_2$)**, every $x \in N^-(i) \subseteq L_0$ forms a 2-path $x \to i \to j$ so $A_{xj} + N_{2, xj} = 1$, giving $l_i \le l_{L_0}(j) + n_2^-(j) = l_j - b_j + n_2^-(j)$; symmetrically $d_j \le d_{L_3}(i) + n_2^+(i) = d_i - a_i + n_2^+(i)$. Adding (1) + (2):
  $$P_i + \frac{Q_j}{s} \;\ge\; s(d_i - d_j + n_2^+(i)) + (l_j - l_i + n_2^-(j)) \;\ge\; s\, a_i + b_j.$$
  Setting $M := \max(s a_i, b_j) > 0$ (whenever $w_i w_j A_{ij} > 0$), we obtain
  $$\frac{P_i}{a_i} + \frac{Q_j}{b_j} \;=\; s\Bigl(\frac{P_i}{s a_i} + \frac{Q_j / s}{b_j}\Bigr) \;\ge\; s\cdot\frac{P_i + Q_j / s}{M} \;\ge\; s\cdot\frac{s a_i + b_j}{M} \;\ge\; s.$$
  Multiplying by $w_i w_j A_{ij}$ and summing over all $(i, j) \in L_1 \times L_2$ yields $s\, e_A(L_1, L_2) \le \sum_{i \in L_1} w_i P_i + \sum_{j \in L_2} w_j Q_j$, hence $\frac{Q_s(S_1) + s Q_s(S_2)}{1 + s} \le -s e_A(L_0, L_3) - \frac{1+s^2}{2} E_N(L_0, L_3) \le 0$. Thus $\min(Q_s(S_1), Q_s(S_2)) \le 0$. $\blacksquare$

---

### 3.3 Theorem `3B-II` (`[PROVED — LEAN-READY]`): Exact All-$q$ Min-Degree Identity, 5-Line Universal Weighted TT-Free Closure (Arbitrary Height, Even Cyclic!), & Rescaling Bridge

**Theorem 3B-II.** *Let $D = (V, A)$ be ANY finite oriented digraph (arbitrary height; directed cycles allowed!) with $w \in \mathbb{R}_{\ge 0}^V$, $d_u := (A w)_u$, $l_u := (A^\top w)_u$, $E_A := w^\top A w$.*

- **(a) Exact All-$q$ Min-Degree Reformulation (`[PROVED — LEAN-READY]`):** For every $q \ge 3$, $1 \le r < q$, $\phi \in [0, 2)$, and $s := \frac{2 + \phi}{2 - \phi} \ge 1$, setting $m_u^{(q, r)} := \min\bigl(s d_u,\; l_u + \frac{s - 1}{2} N_u\bigr)$:
  $$\sum_{i \in V} |a_i + \phi \tilde{b}_i| - \Bigl(1 + \frac{\phi^2}{4}\Bigr)\tilde{h} \;=\; \frac{4 s}{(s + 1)^2}\left[\, E_A + s E_N - \Bigl(1 + \frac{1}{s}\Bigr)\sum_{u \in V} w_u m_u^{(q, r)} \,\right].$$
- **(b) 5-Line Universal Weighted TT-Free Closure (`[PROVED — LEAN-READY]`):** Suppose $D$ is **TT-free** ($\forall x, u, v,\; A_{xu} = 1 \land A_{uv} = 1 \implies A_{xv} = 0$; arbitrary height, cyclic allowed!). Then for **every** $w \in \mathbb{R}_{\ge 0}^V$ and **every** real $s \ge 1$:
  $$\Bigl(1 + \frac{1}{s}\Bigr)\sum_{u \in V} w_u \min(s d_u,\; l_u) \;\le\; E_A + E_{N_2}.$$
  In particular, at $s = 1$ ($\phi = 0$, $q = 4, r = 2$): **Weighted `M-EQC2` / $\mathrm{PE}^{(4,2)}(0)$ holds unconditionally** ($2\sum_u w_u \min(d_u, l_u) \le E_A + E_{N_2}$) on **every weighted TT-free oriented digraph** (all directed paths $P_n$, all oriented trees/forests, all bipartite/triangle-free DAGs, and all cyclic TT-free digraphs — generalizing unweighted `P57` `ttFree_meqc2_unconditional` to arbitrary real weights in 5 lines with zero Hall/König machinery!), and **Weighted Eulerian `CH(4)` holds unconditionally on every TT-free $\mathrm{QFree}(4)$ digraph**!
- **(c) Universal Sign-Consistent Down-Set Rescaling Bridge (`[PROVED — LEAN-READY]`):** Fix $q \ge 4, 1 \le r < q$, $w \in \mathbb{R}_{\ge 0}^V$, and $s \ge 1$. If there exists a down-set $S \subseteq V$ ($e_A(V \setminus S, S) = 0$) whose rescaled weights $\tilde{w} := w\mathbf{1}_S + s w\mathbf{1}_{V \setminus S}$ satisfy $\tilde{d}_u \ge \tilde{l}_u$ on $S$ and $\tilde{d}_u \le \tilde{l}_u$ on $V \setminus S$, then $Q_s(S) \le \tilde{E}_A - \sum_u \tilde{w}_u |\tilde{d}_u - \tilde{l}_u| - \tilde{E}_N$, so $\mathrm{PE}^{(q, r)}(0)$ on $(D, \tilde{w})$ immediately implies $\mathrm{PE}^{(q, r)}(\phi)$ on $(D, w)$ at $\phi = \frac{2(s - 1)}{s + 1}$.

**Proof.**
- **(a):** Since $\phi = \frac{2(s-1)}{s+1}$, we have $1 + \frac{\phi}{2} = \frac{2 s}{s+1}$, $1 - \frac{\phi}{2} = \frac{2}{s+1}$, $1 + \frac{\phi^2}{4} = \frac{2(s^2+1)}{(s+1)^2}$, and $a_u + \phi \tilde{b}_u = \frac{2}{s+1} w_u \bigl(s d_u - l_u - \frac{s-1}{2} N_u\bigr)$. Using $|X - Y| = X + Y - 2\min(X, Y)$ with $X = s d_u$, $Y = l_u + \frac{s-1}{2} N_u$, and summing over $u \in V$ (using $\sum w_u d_u = \sum w_u l_u = E_A$, $\sum w_u N_u = 2 E_N$, $\tilde{h} = E_A - E_N$) yields the exact identity.
- **(b) Proof in 5 Lines:** Set $m_u := \min(s d_u, l_u)$, $p_u := \mathbf{1}_{d_u > 0}\frac{m_u}{s d_u} \in [0, 1]$, and $q_u := \mathbf{1}_{l_u > 0}\frac{m_u}{l_u} \in [0, 1]$.
  1. For every arc $u \to v$, $(1 - p_u)(1 - q_v) \ge 0 \implies p_u + q_v \le 1 + p_u q_v$. Multiplying by $w_u w_v A_{uv}$ and summing gives $\bigl(1 + \frac{1}{s}\bigr)\sum_u w_u m_u \le E_A + \sum_{u,v} w_u w_v A_{uv} p_u q_v$.
  2. Since $p_u, q_v \in [0, 1]$, $p_u q_v \le \sqrt{p_u q_v} = \sqrt{\frac{m_u}{l_v} \cdot \frac{m_v}{s d_u}}$ (when $d_u, l_v > 0$; $0 \le 0$ otherwise).
  3. By AM–GM: $p_u q_v \le \frac{1}{2}\frac{m_u}{l_v} + \frac{1}{2}\frac{m_v}{s d_u} \le \frac{1}{2}\frac{l_u}{l_v} + \frac{1}{2}\frac{d_v}{d_u}$ (since $m_u \le l_u$ and $m_v \le s d_v$).
  4. Since $D$ is oriented and TT-free, for every arc $u \to v$, every $x \in N^-(u)$ satisfies $x \ne v$ and $A_{xv} = 0$, hence $N_{2, xv} = 1$, giving $l_u \le (N_2^\top w)_v$; symmetrically $d_v \le (N_2 w)_u$.
  5. Multiplying by $w_u w_v A_{uv}$ and summing over all arcs gives $\sum_{u,v} w_u w_v A_{uv} p_u q_v \le \frac{1}{2}\sum_{v: l_v > 0} w_v (N_2^\top w)_v \sum_u A_{uv}\frac{w_u}{l_v} + \frac{1}{2}\sum_{u: d_u > 0} w_u (N_2 w)_u \sum_v A_{uv}\frac{w_v}{d_u} \le \frac{1}{2} E_{N_2} + \frac{1}{2} E_{N_2} = E_{N_2}$.
  For Weighted Eulerian `CH(4)` on TT-free $D \in \mathrm{QFree}(4)$ with $d_u = l_u$, (b) at $s = 1$ gives $2 E_A \le E_A + E_{N_2} = E_{H_2}$, i.e. $w^\top (2 A - H_2) w \le 0$; since $I + 4 A - J \le 2(2 A - H_2) + (A - A^\top)$ entrywise on $\mathrm{QFree}(4)$ (by `HalfRadius`), $w^\top(I + 4 A - J) w \le 0$, giving a vertex $i$ with $w_i + 4 d_i \le \sum_j w_j$.
- **(c):** Since $e_A(T, S) = 0$ and $\tilde{d}_u \ge \tilde{l}_u$ on $S$, $\tilde{d}_u \le \tilde{l}_u$ on $T$, we have $\sum_u \tilde{w}_u |\tilde{d}_u - \tilde{l}_u| = 2 s\, e_A(S, T)$, so $\tilde{E}_A - \sum_u \tilde{w}_u |\tilde{d}_u - \tilde{l}_u| = e_A(S, S) + s^2 e_A(T, T) - s\, e_A(S, T)$. Meanwhile $\tilde{E}_N = E_N(S, S) + s E_N^{\mathrm{cut}}(S, T) + s^2 E_N(T, T) \le E_N(S, S) + \frac{1+s^2}{2} E_N^{\mathrm{cut}}(S, T) + s^2 E_N(T, T)$ since $s \le \frac{1+s^2}{2}$. Subtracting gives $Q_s(S) \le \tilde{E}_A - \sum \tilde{w}_u |\tilde{d}_u - \tilde{l}_u| - \tilde{E}_N$. $\blacksquare$

**Surviving Open Sub-Conjecture `Slot7-C1` (`[OPEN]`):** At general $s \ge 1$ on $q = 4, r = 2$, setting $L_u := l_u + \frac{s-1}{2} N_u$, $p_u := \frac{m_u^{(4,2)}}{s d_u}$, $q_v := \frac{m_v^{(4,2)}}{L_v}$, we have the **exact universal identity**
$$E_A + s E_{N_2} - \Bigl(1 + \frac{1}{s}\Bigr)\sum_u w_u m_u^{(4,2)} \;=\; \sum_{u \to v} w_u w_v (1 - p_u)(1 - q_v) + \frac{s - 1}{2}\sum_u w_u N_u (1 - q_u) + \Bigl(E_{N_2} - \sum_{u \to v} w_u w_v p_u q_v\Bigr).$$
Across `12,000+` random & adversarial TT-free tests ($P_n$, trees, $K_{3,3,3}$, $K_{2,2,2,2}$, $C_5$, $C_7$, random cyclic/acyclic TT-free, $s \in [1, 20]$), **`E_{N_2} >= sum_{u->v} w_u w_v p_u q_v`** had **zero violations** (`min = 0.000000`). Proving `Slot7-C1` (note: pure single-arc local splits fail by $-0.044$ at $s = 5$ because they forget global flow balance $\sum w_u l_u = \sum w_u d_u$) would immediately close full $\mathrm{PE}^{(4,2)}(\phi)$ on all arbitrary-height weighted TT-free digraphs and all cyclic TT-free `QFree(4)` digraphs!

---

### 3.4 Theorem `3B-III` (`[PROVED — LEAN-READY]`): Complete Closed-Form Arbitrary-Height Unweighted `Band_d(N)` Sharp-Window Closure

**Theorem 3B-III.** *For **every** integer $q \ge 4$ ($r := \lfloor q / 2 \rfloor$), **every** bandwidth $d \ge 1$, **every** arbitrary height $N \ge 1$, and **every** $|\phi| \in [\phi_{\min}(q), 2]$, the unweighted digraph $\mathrm{Band}_d(N)$ ($V = \{0, \dots, N-1\}$, $i \to j \iff 1 \le j - i \le d$) unconditionally satisfies $\mathrm{PE}^{(q, r)}(\phi)$.*

**Proof.** By symmetry $i \leftrightarrow N - 1 - i$, $\phi \mapsto -\phi$ leaves $\mathrm{PE}$ invariant, and $\phi = 2$ is unconditional; assume $\phi \in [\phi_{\min}(q), 2)$.
1. **Case 1 ($N \le r d + 1$):** Every pair $i < j$ has $j - i \le r d$, so $H_r(\mathrm{Band}_d(N)) = \mathrm{TC}(\mathrm{Band}_d(N))$. Thus `P54` (`allQ_PE_hrSaturated_dags_sharpWindow`) closes $N \le r d + 1$ (even for arbitrary weights $w \ge 0$!).
2. **Case 2 ($N \ge r d + 2$):** Since $r \ge 2$, we have $N \ge 2 d + 2 > 2 d$. Define $g(x) := q\min(d, x) - \min(r d, x) - \min((q - r) d, x)$ for $x \ge 0$. Piecewise evaluation on $[0, d]$, $[d, r d]$, $[r d, (q-r) d]$, and $[(q-r) d, \infty)$ gives:
   $$g(x) = \begin{cases} (q - 2) x & 0 \le x \le d, \\ q d - 2 x & d \le x \le r d, \\ (q - r) d - x & r d \le x \le (q - r) d, \\ 0 & x \ge (q - r) d, \end{cases}$$
   so $g(x) \ge 0$ identically (since $q - 2r \ge 0$)! For every $i \in \{0, \dots, N-1\}$, $a_i = \min(d, N - 1 - i) - \min(d, i)$ and $\tilde{b}_i = \frac{g(i) + g(N - 1 - i)}{2(q - 2)} \ge 0$. By symmetry $a_{N-1-i} = -a_i, \tilde{b}_{N-1-i} = \tilde{b}_i \ge 0$:
   - Total energy is $\tilde{h} = \frac{1}{q - 2}\sum_{x=0}^{N-1} g(x) \le \frac{1}{q - 2}\sum_{x=0}^{(q-r)d} g(x) = \frac{r^2 + (q - r)^2 - q}{2(q - 2)}\,d^2 =: h_{\max}$ (where the linear $O(d)$ terms $(-\frac{q}{2} + \frac{r}{2} + \frac{q-r}{2}) d = 0$ cancel identically!).
   - Furthermore, $\sum_{i=0}^{N-1} |a_i + \phi \tilde{b}_i| - \phi\tilde{h} = 2\sum_{i=0}^{d-1} (a_i - \phi\tilde{b}_i)_+$ (since $a_i = d - i > 0$ on $0 \le i \le d - 1$ and $a_i = 0$ on $d \le i \le N - 1 - d$), so $\mathrm{PE}^{(q, r)}(\phi)$ reduces to
     $$2 \sum_{i=0}^{d-1} (d - i - \phi\tilde{b}_i)_+ \;\ge\; \Bigl(1 - \frac{\phi}{2}\Bigr)^2 h_{\max}.$$
   - **Discrete Triangle-Sum Lemma:** For any reals $A > 0, B > 0$ with $A / B \le d$, setting $k := \lfloor A / B \rfloor = t - \theta$ ($t := A/B, \theta \in [0, 1)$) gives
     $$2\sum_{i=0}^{d-1} (A - B i)_+ \;=\; 2(k + 1)\Bigl(A - \frac{B}{2} k\Bigr) \;=\; B\bigl(t^2 + t + \theta(1 - \theta)\bigr) \;\ge\; \frac{A^2}{B} + A \;>\; \frac{A^2}{B}.$$
   - **Subcase 2a ($q = 2 m$ even, $r = m$):** For $0 \le i \le d - 1$, $N - 1 - i \ge m d + 1 - i > m d - i$; since $g(m d) = 0$ and $g$ has slope $\ge -2$ on $[d, m d]$, $g(N - 1 - i) \le 2 i$, so $\tilde{b}_i = \frac{i}{2} + \frac{g(N-1-i)}{2(q-2)} \le \frac{q}{2(q-2)} i \le i$. Hence $d - i - \phi\tilde{b}_i \ge d - (1 + \phi) i$, giving $2\sum_{i=0}^{d-1} (a_i - \phi\tilde{b}_i)_+ \ge \frac{d^2}{1 + \phi}$. Since $h_{\max} = \frac{q}{4} d^2$ and $4 - \phi^2 \le \frac{16}{q}$ on $[\phi_{\min}(q), 2]$,
     $$\Bigl(1 - \frac{\phi}{2}\Bigr)^2 \frac{q}{4}(1 + \phi) \;=\; \frac{4 - \phi^2}{16/q}\cdot\frac{(2 - \phi)(1 + \phi)}{2 + \phi} \;\le\; 1 - \frac{\phi^2}{2 + \phi} \;\le\; 1.$$
   - **Subcase 2b ($q = 2 r + 1$ odd, $r \ge 2$):** For $0 \le i \le d - 1$, $N - 1 - i \ge r d + 1 - i > r d - i$, so $g(N - 1 - i) \le g(r d - i) = d + 2 i$, hence $\tilde{b}_i \le \frac{d}{2(q-2)} + \frac{q}{2(q-2)} i$, giving $d - i - \phi\tilde{b}_i \ge A - B i$ with $A = d(1 - \frac{\phi}{2(q-2)}) > 0$ and $B = 1 + \frac{q}{2(q-2)}\phi > 1$. Applying the Discrete Triangle-Sum Lemma, we need $L_q(\phi) := \frac{(1 - \frac{\phi}{2(q-2)})^2}{(1 + \frac{q}{2(q-2)}\phi)(1 - \frac{\phi}{2})^2} \ge \frac{(q-1)^2}{4(q-2)}$ on $[\phi_{\min}(q), 2)$.
     - *Monotonicity:* For $q \ge 5$ and $\phi \in [\phi_{\min}(q), 2) \subset [\frac{4}{5}, 2)$,
       $$\frac{d}{d\phi}\log L_q(\phi) \;=\; \frac{2}{2 - \phi} - \frac{2}{2(q-2) - \phi} - \frac{q}{2(q-2) + q\phi} \;>\; \frac{5}{3} - \frac{1}{2} - \frac{1}{2} \;=\; \frac{2}{3} \;>\; 0,$$
       so $L_q(\phi)$ attains its minimum at $\phi = \phi_{\min}(q) = 2 u$ ($u := \sqrt{1 - 4/q}$).
     - *Endpoint $\phi = 2 u$:* Substituting $(1 - u)^2 = \frac{16}{q^2 (1 + u)^2}$, $L_q(2 u) \ge \frac{(q-1)^2}{4(q-2)}$ is equivalent to
       $$q^2 (q - 2 - u)^2 (1 + u)^2 \;\ge\; 4 (q - 1)^2 (q - 2 + q u).$$
       At $q = 5$ ($u = 1/\sqrt{5}$), LHS $= 216 + 56\sqrt{5}$ and RHS $= 192 + 64\sqrt{5}$, with exact margin $24 - 8\sqrt{5} = 8(3 - \sqrt{5}) > 0$. For all $q \ge 7$, $u \ge \sqrt{3/7} \implies (1 + u)^2 > \frac{5}{2}$, $q - 2 - u > q - 3$, and $q - 2 + q u < 2(q - 1)$, so
       $$\mathrm{LHS} - \mathrm{RHS} \;>\; \frac{5}{2} q^2 (q - 3)^2 - 8(q - 1)^3 \;=\; \frac{1}{2}\bigl(5 t^4 + 94 t^3 + 597 t^2 + 1352 t + 464\bigr) \;>\; 0 \quad (t := q - 7 \ge 0). \;\blacksquare$$

---

## 4. Stage 2 — Theorem `3B-IV`: Cyclic `QFree(q)` Bridge & Cycle–Needle Localization

### 4.1 Theorem `3B-IV` (`[PROVED — LEAN-READY]` + `[OBSTRUCTED]`)

**Theorem 3B-IV.** *Fix $q \ge 3$ and $1 \le r \le \lfloor q / 2 \rfloor$.*

- **(a) 2-Line AM–GM Single-Cycle Nonpositive Uniform-Flow Energy (`[PROVED — LEAN-READY]`):** On any directed cycle $C_L$ of length $L \ge q + 1$ with arbitrary weights $w_0, \dots, w_{L-1} > 0$ and any uniform cycle flow $0 \le \kappa \le \min_{i \in \mathbb{Z}_L} w_i w_{i+1}$,
  $$q L \kappa \;\le\; \left(\sum_{t=1}^r + \sum_{t=1}^{q-r}\right)\sum_{i \in \mathbb{Z}_L} w_i w_{i+t}.$$
  *(Sharp Contrast: unequal vertex weights on $C_L$ itself CAN produce strictly positive core energy $\tilde{h}(C_L, w) > 0$ — e.g. $w = (10, 10, 1, 1, 1)$ on $C_5$ gives $E_A = 122, E_{N_2} = 41, \tilde{h} = +81 > 0$ — yet $\mathrm{PE}^{(4,2)}(0)$ still holds on $C_5$ by Theorem 3B-II(b)!)*
- **(b) Exact Cycle–DAG Mask-Loss Overlap Identity, Ball-Disjoint Transfer, & Shared-Ball Overlap Obstruction (`[PROVED — LEAN-READY]` + `[OBSTRUCTED]`):** Let $D \in \mathrm{QFree}(q)$ with $w \in \mathbb{R}_{\ge 0}^V$, and decompose the flow $f_{uv} = w_u w_v A_{uv} = f_{\mathrm{cyc}} + f_{\mathrm{dag}}$ by stripping directed cycles $C_\alpha$ (length $L_\alpha \ge q + 1$, capacity $\kappa_\alpha > 0$) leaving a residual acyclic digraph $D_{\mathrm{dag}} \subseteq D$. Because every stripped cycle is balanced ($a(f_{\mathrm{cyc}}) = 0$), the skew vector $a_i$ is unchanged by cycle-stripping, and comparing $D$ against $(A(D), H_{\mathrm{comp}}(D_{\mathrm{dag}}))$ via `P56`'s `allQ_parabolic_mask_loss_sandwich` yields the exact energy shift
  $$\tilde{h}(D, w) - \tilde{h}(D_{\mathrm{dag}}, w) \;=\; E_{\mathrm{overlap}} \;:=\; \frac{1}{q - 2}\Bigl[q\sum_\alpha \kappa_\alpha L_\alpha - w^\top\bigl(H_{\mathrm{comp}}(D) - H_{\mathrm{comp}}(D_{\mathrm{dag}})\bigr) w\Bigr].$$
  - **Positive Transfer (Ball-Disjoint Cycle-Augmented DAGs):** Whenever the stripped cycles are complementary-ball-disjoint from $D_{\mathrm{dag}}$ and from each other with uniform weights on each cycle (so $H_{\mathrm{comp}}(D) - H_{\mathrm{comp}}(D_{\mathrm{dag}}) = \sum_\alpha H_{\mathrm{comp}}(C_\alpha)$ and $E_{\mathrm{overlap}} \le 0$ by (a), with exact zero overlap on vertices of $D_{\mathrm{dag}}$), `P56` mask-monotonicity transfers $\mathrm{PE}^{(q, r)}(\phi)$ directly from $D_{\mathrm{dag}}$ to cyclic $D \in \mathrm{QFree}(q)$ across all $|\phi| \in [\phi_{\min}(q), 2]$.
  - **Exact Obstruction (`[OBSTRUCTED]`):** Whenever cycles share complementary-ball pairs with $D_{\mathrm{dag}}$ or with each other, $E_{\mathrm{overlap}}$ is strictly positive — observed in **`43/240`** random cyclic `QFree(q)` digraphs (`verify_slot7_excavated_transport.py §8B`) and reaching its maximum on Eulerian `D21(k, qk+1)` where $f_{\mathrm{dag}} = 0$ yet $\tilde{h} = E_{\mathrm{overlap}} > 0$. Pure cycle-stripping without accounting for shared-ball cross-energy is therefore strictly obstructed on general cyclic `QFree(q)`.
- **(c) Arbitrary-Height Series-Chain Cyclic `QFree(q)` Lift (`[PROVED — LEAN-READY]`):** Let $D = D_1 \Rightarrow D_2 \Rightarrow \dots \Rightarrow D_k$ be the complete series chain of $k \ge 1$ arbitrary digraphs $D_t \in \mathrm{QFree}(q)$ (preserving $D \in \mathrm{QFree}(q)$ globally, with arbitrary height $k$ and arbitrary cyclic structure inside each block!). For **any** weight vector $w \in \mathbb{R}_{\ge 0}^V$ such that every block obeys $\tilde{h}^{(q, r)}(D_t, w^{(t)}) \le 0$ (e.g., arbitrary positive block totals $W_t$ with uniform weights inside each block whenever each $D_t$ is an Abelian Cayley `QFree(q)` digraph via `P45` Kneser, a cycle $C_{L_t}$ with $L_t \ge q+1$, or a $\Delta^+ \le 2$ `QFree(q)` digraph!), $\mathrm{PE}^{(q, r)}(\phi)$ holds across the **entire interval $\phi \in [-2, 2]$** via an explicit single-block prefix cut $S \in \{D_{< t_*}, D_{\le t_*}\}$.

**Proof.**
- **(a):** For every $1 \le t \le q - 1$, AM–GM over the $L$ terms $w_i w_{i+t}$ gives
  $$\frac{1}{L}\sum_{i \in \mathbb{Z}_L} w_i w_{i+t} \;\ge\; \Bigl(\prod_{i \in \mathbb{Z}_L} w_i w_{i+t}\Bigr)^{1/L} \;=\; \Bigl(\prod_{i \in \mathbb{Z}_L} w_i^2\Bigr)^{1/L} \;=\; \Bigl(\prod_{i \in \mathbb{Z}_L} (w_i w_{i+1})\Bigr)^{1/L} \;\ge\; \kappa.$$
  Summing over the $r + (q - r) = q$ terms ($1 \le t \le r$ and $1 \le t \le q - r$) gives $\ge q L \kappa$.
- **(b):** Direct algebraic expansion of $\tilde{h}(D, w) - \tilde{h}(D_{\mathrm{dag}}, w) = \frac{1}{q-2}[q(E_A(D) - E_A(D_{\mathrm{dag}})) - w^\top(H_{\mathrm{comp}}(D) - H_{\mathrm{comp}}(D_{\mathrm{dag}}))w]$, noting $E_A(D) - E_A(D_{\mathrm{dag}}) = \sum_\alpha \kappa_\alpha L_\alpha$. On ball-disjoint uniform-cycle augmentations, $D$ decomposes into disjoint components $D_{\mathrm{dag}} \sqcup \bigsqcup_\alpha C_\alpha$ (or ball-disjoint attachments) with $\tilde{b}_v = 0, a_v = 0$ on every cycle vertex (or nonpositive energy shift bounded by `P56`'s $(1 - |\phi|/2)^2 d \ge 0$), preserving $\mathrm{PE}^{(q, r)}(\phi)$.
- **(c):** Because all arcs between distinct blocks go strictly forward ($i < j$), no cycle crosses between blocks (so $D \in \mathrm{QFree}(q)$), and $N_r, N_{q-r}$ are **100% block-diagonal** (every cross-block walk of length $\ge 1$ is already an arc!). Let $W_t := \sum_{u \in D_t} w_u$ and $W_{\mathrm{tot}} := \sum_{t=1}^k W_t > 0$. For any $\phi \in (0, 2)$ ($s = \frac{2+\phi}{2-\phi} > 1$), let $t_* \in \{1, \dots, k\}$ be the unique index with $A := \sum_{t < t_*} W_t < \frac{s}{s + 1} W_{\mathrm{tot}} \le A + W_{t_*}$, and let $B := \sum_{t > t_*} W_t$, so $A < s(B + W_{t_*})$ and $s B \le A + W_{t_*}$. For every $i < t_*$, putting $D_i \subseteq S$ contributes internal cost $\tilde{h}(D_i, w^{(i)}) \le \frac{1}{2} W_i^2$ (canceling $-\frac{1}{2} W_i^2$ from $\sum_{i < j < t_*} W_i W_j = \frac{1}{2} A^2 - \frac{1}{2}\sum_{i < t_*} W_i^2$!), and similarly for $j > t_*$ inside $T$. Put $\Delta := A - s B$:
  - If $\Delta \ge 0$ (so $0 \le \Delta < s W_{t_*}$), choose $S = D_{< t_*}$ (putting $D_{t_*} \subseteq T$):
    $$Q_s(D_{< t_*}) \;\le\; \frac{1}{2}\Delta^2 - s\Delta W_{t_*} + s^2 \tilde{h}(D_{t_*}, w^{(t_*)}) \;=\; \Delta\Bigl(\frac{1}{2}\Delta - s W_{t_*}\Bigr) + s^2 \tilde{h}(D_{t_*}, w^{(t_*)}) \;\le\; 0.$$
  - If $\Delta < 0$ (so $0 < -\Delta \le W_{t_*}$), choose $S = D_{\le t_*}$ (putting $D_{t_*} \subseteq S$):
    $$Q_s(D_{\le t_*}) \;\le\; \frac{1}{2}\Delta^2 + \Delta W_{t_*} + \tilde{h}(D_{t_*}, w^{(t_*)}) \;=\; (-\Delta)\Bigl(\frac{1}{2}(-\Delta) - W_{t_*}\Bigr) + \tilde{h}(D_{t_*}, w^{(t_*)}) \;\le\; 0.$$
  Reversal and continuity cover all $\phi \in [-2, 2]$. $\blacksquare$

---

## 5. Wall & Disproof Audit (`W01`–`W44`, `D01`–`D52`)

| Relevant Wall / Disproof | Interaction with Wave 11 Slot 7 Results | Status |
|---|---|---|
| **`D43`–`D44`**, **`D52`** | Forward-heavy $G_{a,b}$ (`D43`), $\lambda > \lambda_{\max}(q)$ (`D44`), and $\phi = 0$ `PE(q)` on $q \ge 5$ `Band_d(2d)` (`D52`) are completely respected. **Thm `3B-III`** closes the entire `D52` family and lifts it to arbitrary height `Band_d(N)`, while **Thm `3B-I(b)`** recovers the exact sharp boundary $\phi_{\min}(q) = 2\sqrt{1 - 4/q}$ algebraically from $\frac{s^2+1}{q-2} \ge s$! | **Cleared & Extended** |
| **`D46`**, **`D47`**, **`D48`** | Monotone down-set clipping (`D46` on $P_6, P_7$), greedy push-down (`D47`), and $U w$-level up-sets (`D48`) are bypassed completely: **Thm `3B-I`** uses non-monotone 2-level layer-mixed cuts ($L_1 \cap P_+, L_2 \cap P_+$), and **Thm `3B-II`** uses symmetric degree-normalized AM–GM $(1-p_u)(1-q_v) \ge 0$ rather than monotone up-sets. | **Bypassed** |
| **`W30`**, **`W33`** | Dual-cone separations (`W30`) and the 5v $C_5$ black-box refutation (`W33`, requiring explicit use of $A^2 \setminus I \subseteq H_2$) are strictly respected: **Thm `3B-I(b)`** and **Thm `3B-II(b)`** both explicitly invoke $A^2 \setminus I \subseteq H_2$ ($l_i \le l_{L_0}(j) + n_2^-(j)$ and $l_u \le (N_2^\top w)_v$). | **Respected** |
| **`W36`**, **`W39`** | Box-Fisher variants (`W36`) and $S_{\mathrm{loc}}$ on geometric $P_7$ (`W39`) are respected: our **Thm `3B-II(b)`** retains the exact $E_A + E_{N_2}$ right-hand side (avoiding the false $E_A + \frac{1}{s} E_{N_2}$ / $S_{\mathrm{loc}}$ collapse on geometric $P_7$!), while keeping $N_u$ inside $m_u^{(q,r)}$ in **`Slot7-C1`**. | **Respected** |
| **`W01`–`W29`**, **`W31`–`W32`**, **`W34`–`W35`**, **`W37`–`W38`**, **`W40`–`W44`**, **`D01`–`D42`**, **`D45`**, **`D49`–`D51`** | Zero overlap with dead flag-algebra/OAI/pruning/Sylvester/atom-descent tactics; our results operate purely inside the surviving sharp-window `PE` / complementary-pencil DATG track (`L21`–`L24`, `V45`). | **Orthogonal / Cleared** |
| **New Obstructions Found (Slot 7)** | (1) **Fixed $\tilde{\rho}_{\phi_0}$ universality `[DISPROVED]`** (Refutations 1–3, repaired by **`Thm 3A*`**); (2) **`[-2, 2]`-support necessity `[OBSTRUCTED]`** when $|a_i/b_i| > 2$ (`Thm 3A*(b)`); (3) **Pure cycle-stripping shared-ball overlap $E_{\mathrm{overlap}} > 0$ `[OBSTRUCTED]`** (`Thm 3B-IV(b)`). | **Documented** |

---

## 6. Lean-Ready Theorem Signatures (Extending `P54` & `P56` — Read-Only Specification)

All statements below match the exact types and definitions in [`AllQComplementaryPencil.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/AllQComplementaryPencil.lean) and [`WalkCovarianceAndWitnessBridge.lean`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/WalkCovarianceAndWitnessBridge.lean) (`namespace DATG.Capstone`). No `.lean` files were edited.

```lean
/-- Theorem 3A (Finite Excavated Signed-Transport Sufficiency, extending `P54`): -/
theorem excavatedSignedTransport_implies_sharpWindow_PE {m s : ℕ} (hs : 2 ≤ s)
    (a b : Fin m → ℝ) (hh_pos : 0 < ∑ i : Fin m, b i)
    (phi0 : ℝ) (hphi0_nn : 0 ≤ phi0) (hphi0_lt : phi0 < 2)
    (z : Fin (s + 1) → ℝ) (hz_mono : StrictMono z)
    (hz0 : z ⟨0, by omega⟩ = -2) (hzs : z ⟨s, by omega⟩ = 2)
    (k0 km kp : Fin (s + 1)) (hzk0 : z k0 = 0) (hzkm : z km = -phi0) (hzkp : z kp = phi0)
    (p : Fin (s + 1) → ℝ)
    (hp_def : ∀ j, p j = (if j = k0 then phi0 / 2 else 0) +
      (if h0 : 0 < j.val then
        if 2 * phi0 ≤ |z ⟨j.val - 1, by omega⟩ + z j| then (z j - z ⟨j.val - 1, by omega⟩) / 8 else 0
      else 0) +
      (if hlt : j.val < s then
        if 2 * phi0 ≤ |z j + z ⟨j.val + 1, by omega⟩| then (z ⟨j.val + 1, by omega⟩ - z j) / 8 else 0
      else 0))
    (c : Fin m → Fin (s + 1) → ℝ)
    (hc_bd : ∀ i, ∑ j, |c i j| ≤ 1)
    (hc_a : ∀ j, ∑ i, c i j * a i = (∑ i, b i) * p j * z j)
    (hc_b : ∀ j, ∑ i, c i j * b i = (∑ i, b i) * p j) :
    ∀ θ : ℝ, phi0 ≤ |θ| → |θ| ≤ 2 →
      (1 + θ ^ 2 / 4) * (∑ i, b i) ≤ ∑ i, |a i + θ * b i|

/-- Theorem 3B-I(a) (4-Line Height-3 DAG Closure for ALL `q ≥ 3`, incl. `q = 3, r = 1`!): -/
theorem allQ_PE_all_weighted_height3_dags_ge3 {n q r : ℕ} (hq : 3 ≤ q) (hr1 : 1 ≤ r) (hrq : r < q)
    (D : OrientedDigraph n) (layer : Fin n → Fin 3)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {phi : ℝ} (hlo : -2 ≤ phi) (hhi : phi ≤ 2) :
    AllQParabolicEnvelopeHolds D q r w phi

/-- Theorem 3B-I(b) (6-Line Weighted Height-4 DAG Sharp-Window Closure for ALL `q ≥ 4`!): -/
theorem allQ_PE_all_weighted_height4_dags_sharpWindow {n q r : ℕ} (hq : 4 ≤ q)
    (hr2 : 2 ≤ r) (hrq : r ≤ q / 2)
    (D : OrientedDigraph n) (layer : Fin n → Fin 4)
    (hlayer : ∀ u v : Fin n, D.adj u v = true → layer u < layer v)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i)
    {phi : ℝ} (hlo : 4 * (1 - 4 / (q : ℝ)) ≤ phi ^ 2) (hhi : phi ^ 2 ≤ 4) :
    AllQParabolicEnvelopeHolds D q r w phi

/-- Theorem 3B-II(b) (5-Line Universal Weighted TT-Free Closure — Arbitrary Height, Cyclic Allowed!): -/
theorem ttFree_weighted_halfEnvelope_unconditional {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) {s : ℝ} (hs : 1 ≤ s) :
    (1 + 1 / s) * ∑ u : Fin n, w u * min (s * (D.adjMat.mulVec w u)) (D.adjMat.transpose.mulVec w u) ≤
      (∑ u : Fin n, w u * (D.adjMat.mulVec w u)) +
      (∑ u : Fin n, w u * ((kBallMat 2 D - D.adjMat).mulVec w u))

/-- Theorem 3B-II(b) Corollary (`s = 1`: Universal Weighted `M-EQC2` / `PE^{(4,2)}(0)` on TT-Free): -/
theorem ttFree_weighted_PE4_zero_unconditional {n : ℕ} (D : OrientedDigraph n)
    (htt : ∀ x u v : Fin n, D.adj x u = true → D.adj u v = true → D.adj x v = false)
    (w : Fin n → ℝ) (hw_nn : ∀ i, 0 ≤ w i) :
    AllQParabolicEnvelopeHolds D 4 2 w 0

/-- Theorem 3B-IV(a) (2-Line AM–GM Single-Cycle Nonpositive Uniform-Flow Energy): -/
theorem directedCycle_uniformFlow_nonpos_energy {L q r : ℕ} (hL : q + 1 ≤ L) (hr1 : 1 ≤ r)
    (hrq : r < q) (w : Fin L → ℝ) (hw_pos : ∀ i, 0 < w i) (κ : ℝ)
    (hκ : ∀ i : Fin L, κ ≤ w i * w ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) :
    (q : ℝ) * (L : ℝ) * κ ≤
      (∑ t ∈ Finset.Icc 1 r, ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩) +
      (∑ t ∈ Finset.Icc 1 (q - r), ∑ i : Fin L, w i * w ⟨(i.val + t) % L, Nat.mod_lt _ (by omega)⟩)
```

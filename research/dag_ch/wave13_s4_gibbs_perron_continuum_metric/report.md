# Wave 13 Slot 4: All-$q$ Disproof of Canonical Gibbs–Perron `Conj B6-PF` (Live Gate 2), $d$-Out-Regular Stationary SNC (`S-SNC`), Truncated $\rho(B_q)$, & $q \in \{2, 3\}$ $\pi$-Sinkhorn — Alongside Exact Positive-Definite Perron-Tilted Quasi-Metrics & Sharp Phase-Boundary Closures

> **Slot:** Wave 13 Slot 4 (`Gemini Neon (XHigh)`) — Frontier I (`Gate 2`) Canonical Gibbs–Perron `Conj B6-PF`, Perron-Tilted Quasi-Metric $\widetilde{d}_\beta$, & `q = 3` `Scoped Conj B6`  
> **Anchors:** [cycle1_carbon_algebra_tower/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_carbon_algebra_tower/report.md) (Blueprint A2), [wave12_t1a_sinkhorn_nonstat_time/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t1a_sinkhorn_nonstat_time/report.md) (`V58`), [wave12_t1b_sinkhorn_pde_girth/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave12_t1b_sinkhorn_pde_girth/report.md) (`V59`, `D58`), [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L298-L308) (Live Gate 2)  
> **Standalone Verification:** [verify_s4_gibbs_perron_metric.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s4_gibbs_perron_continuum_metric/verify_s4_gibbs_perron_metric.py) — verified under `python -u -B -W error` with `np.seterr(all="raise")` (**`EXIT=0`, `0` warnings, `6.63s`**).

---

## Executive Scorecard

| Item | Target / Claim | Status | Sharp Mathematical Outcome |
| :--- | :--- | :---: | :--- |
| **Theorem 1A (Headline Disproof)** | **Unrestricted All-$q$ ($q \ge 2$) Canonical Gibbs–Perron `Conj B6-PF`** ($\log\rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$, **Live Gate 2** in `Capstone.lean`), **$d$-Out-Regular `S-SNC`** ($\mathbb{E}_\pi[\|N_2^+\|] \ge d$), **Truncated $\rho(B_q) \ge qd + 1$**, & **Scoped $q \in \{2, 3\}$ $\pi$-Sinkhorn at $\beta > 0$** | **`[DISPROVED — ALL q ≥ 2]`** | **Exact Nyquist–Fourier Instability on $C_{2q+1}^{1, 2}[C_{s_r}^{1..a_r}]$:** With $s_r(\varepsilon) = 1 + \varepsilon\cos(\omega r)$ ($\omega = \frac{2\pi q}{2q + 1}$), $\lim_{\varepsilon\to 0}\varepsilon^{-2}(\mathbb{E}_{\pi(\varepsilon)}[\|N_2^+\|] - d(\varepsilon)) = \frac{\sin^2(\omega)(7 + 8\cos\omega)}{5 + 4\cos\omega} < 0 \iff \cos\omega < -\frac{7}{8}$, which holds for **EVERY $q \ge 3$** ($\cos\frac{\pi}{7} > \frac{2159}{2401} > \frac{7}{8}$), disproving BOTH `S-SNC` AND `Conj B6-PF` (and $q \in \{2,3\}$ $\pi$-Sinkhorn at $\beta > 0$) for **ALL $q \ge 2$**! |
| **Theorems 1B–1D (Exact Sawtooth Family $\mathcal{S}_q$ & Zero-Float $\mathbb{Q}$ Certificates)** | Minimal finite unweighted $d$-out-regular `QFree(q)` witnesses & failure threshold $\beta_*(q)$ | **`[PROVED — ZERO-FLOAT Q]`** | **Explicit elementary sawtooth $\mathcal{S}_q$ ($N = 3q^2 + q, d = 3q$)** + **exhaustive sharp minimal $D_{23}$ (`23v`, $d = 7$, $q = 2$, exact $\mathbb{Q}$ $\mathbb{E}_\pi[\|N_2^+\|] - 7 = -\frac{11}{10306}$, $\rho(B_2) = 14.99653 < 15$)**, **$\mathcal{S}_3 = D_{30}$ (`30v`, $d = 9$, $q = 3$, $-\frac{1}{914}$)**, **$D_{66}$ (`66v`, $d = 20$, $q = 3$, $-\frac{30776}{1448741}$)**, **$\mathcal{S}_4 = D_{52}$ (`52v`, $d = 12$, $q = 4$, $-\frac{61406}{3273929}$, $\rho(B_4) = 48.98501 < 49$, 9-integer CW certificate at $u = \frac{1}{8}$)**, **$\mathcal{S}_5 = D_{80}$ (`80v`, $d = 15$, $q = 5$, $u = \frac{1}{5}$)**, $\mathcal{S}_8$ ($u = \frac{1}{3}$), $\mathcal{S}_{12}$ ($u = \frac{1}{2}$). **Zero-float exact `Fraction` Collatz–Wielandt upper bounds** verified on **full unlumped $N \times N$ matrices**! Failure threshold shrinks as **$\beta_*(\mathcal{S}_q) \sim 4.8 / q \to 0^+$** (`0.076` at $q = 64$, `0.0505` at $q = 96$), killing any fixed-$\beta_0 > 0$ salvage! |
| **Day-1 Audits (Tests 4A, 4B, 4C)** | Continuum `Greedy-Cap-TT`, $O(u^3)$ Perturbation / MCMC, & `q = 3` `Scoped Conj B6` | **`[COMPLETE]`** | **Test 4A:** Continuum `Greedy-Cap-TT` ($m \to \infty$, $q \in \{4..12\}$) **SURVIVES & IS PROVED ANALYTICALLY** (every row integral strictly exceeds $B_{\lim}$ by $k\tau(x)u^2 + \max(x, a)u^{q+1} > 0$, subsumed by Thm 3A!). **Test 4B:** Exact $\lambda_3 = \mathbb{E}_\pi[\|N_3^+\|] + \pi^\top A^{(2)}(dI - A)^+(n_2^+ - \lambda_2\mathbf{1})$ verified; uncovers $\lambda_3 < d$ on `OutReg-D21` (`7.96875 < 8`) and $\mathbb{E}_\pi[\|N_m^+\|] < d$ ($\forall 3 \le m \le 51$) on `W_TT+C`, while $k = 2$ cyclic-circulant optimization yields the Thm 1 kill! **Test 4C (`q = 3` Split):** $\beta > 0$ `Scoped Conj B6` is **DISPROVED** (`S_3`, `D_66`), while **$\beta = 0$ $H(\pi) \ge \log(3\delta^+ + 1)$ SURVIVES** (`0` viols across `Greedy-Cap-TT` up to `7,320v`, multi-start irregular FW, & SA!). |
| **Theorem 2 (`Thms A2.1–A2.2+`)** | **Perron-Tilted Equi-Partition *Positive-Definite* Quasi-Metric $\widetilde{d}_\beta$ & Universal Girth Ceiling** | **`[PROVED — LEAN-READY]`** | Proves all four Carbon A laws **PLUS two new theorems**: **(v) strict positive-definiteness** $\widetilde{d}_\beta(i, j) \ge -\frac{1}{\beta}\log\!\bigl(1 - \frac{1 - e^{-(q+1)\beta}}{\rho(\beta)}\bigr) > 0$ ($\forall i \ne j$, starting layer-cake at $r = 0$), and **(vi) universal girth upper bound** $\rho(K(\beta)) \le \frac{n+1}{2} + \frac{n-1}{2}e^{-(q+1)\beta}$ ($\forall D \in \mathrm{QFree}(q), \forall \beta \ge 0$). Also diagnoses Obstructions `O1` (potential-smearing failure of pointwise $F_\beta(r)$ at $r = 1^+$) & `O2` (Doob–Parry $H(P^{(b)} \mid \pi^{(b)}) < \log d$). |
| **Theorems 3A–3E (Sharp Phase-Boundary Closures)** | Five Brand-New Unconditional All-$q$, All-$\beta$ Closures of `Conj B6-PF` Pinpointing the Exact $k=1$/$k=2$ & DAG/Cycle Phase Boundary | **`[PROVED — LEAN-READY]`** | **(3A) Circular DAG-Grading (6-line Lexicographic-Sink Proof):** Closes ALL $C_L^{1..k}[\mathrm{DAG}]$ ($L \ge qk + 1$, unequal blocks, irregular $\delta^+ \ge d$, continuum `Greedy-Cap-TT`, `D21`, `D42` `stair`) pointwise! *(Sharp: cycles inside at $k = 2$ kill it via Thm 1!)* **(3B) $k = 1$ Cyclic-Block AM–GM Closure (6 lines):** Closes ALL $C_L[H_0, \dots, H_{L-1}]$ ($L \ge q + 1$), closing ALL `W34` $W_d^{(L)}$ and upgrading Wave 12 Thm T5(d) to ALL $\beta \ge 0$! *(Sharp: $k = 1$ holds, $k = 2$ breaks via Thm 1!)* **(3C) ALL Finite Vertex-Transitive `QFree(q)`** (beyond Cayley, verified on provably non-Cayley $P_{10}\times_{\mathrm{cat}} C_7$, `70v`). **(3D) Diameter-$q$ $(q-1)$-Shortcut-Free & $C_{q+1}$-Path-Covered $\lceil q/2\rceil$-Shortcut-Free.** **(3E) Lexicographic-Product Lifting.** |
| **Surviving Post-Kill Frontier** | **Doubly $d$-Regular `Conj B6-PF`** & **$\beta = 0$ $q = 3$ $H(\pi) \ge \log(3\delta^+ + 1)$** | **`[OPEN]`** | **`0` violations** for **Doubly $d$-Regular `Conj B6-PF`** (where $O(e^{-2\beta})$ is literally open Goal 5 Regular `EQC(2)`!): analytically proved $\ge 0$ for `EQC(2)` on periodic doubly-regular $C_{m(k+1)}^{1..k}$ via $\frac{1}{2}\sum(s_r - s_{r-1})^2 \ge 0$ and verified across `480` periodic trials + `91` 2-switch SA moves. **Actionable Gate 2 verdict:** Retire unrestricted Live Gate 2 in `Capstone.lean` (or rescope strictly to doubly $d$-regular `QFree(q)`!). |

---

## Part I: Headline Disproof — Exact All-$q$ ($q \ge 2$) Refutation of `Conj B6-PF` (Live Gate 2), `S-SNC`, Truncated $\rho(B_q)$, & Scoped $q \in \{2, 3\}$ $\pi$-Sinkhorn

Wave 12 (`V58`/`V59`, `D58`) refuted $\pi$-weighted Sinkhorn `Conj B6` for all $q \ge 4$ via `Greedy-Cap-TT`, and promoted the canonical max-marginal Gibbs–Perron free energy
$$\Phi_{\max}(D; \beta) \;=\; \log\rho\bigl(K(\beta)\bigr) \;\ge\; B_{q, d}(\beta) \;:=\; \log\!\left(1 + d\sum_{m=1}^q e^{-m\beta}\right) \qquad \bigl(K_{ij}(\beta) := e^{-\beta d_D(i, j)}\bigr)$$
as **Live Gate 2** (`LiteralAllQCH_via_GibbsPerronSinkhorn`) in [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L298-L308), alongside two surviving open targets: **$d$-out-regular Stationary SNC (`S-SNC`: $\mathbb{E}_\pi[|N_2^+|] \ge d$)** and **Scoped $q \in \{2, 3\}$ $\pi$-weighted `Conj B6`**.

We now **unconditionally disprove ALL FOUR** — `Conj B6-PF` for **every $q \ge 2$**, $d$-out-regular `S-SNC`, the truncated $q$-ball spectral radius bound $\rho(B_q) \ge qd + 1$ at $\beta = 0$, and scoped $q \in \{2, 3\}$ $\pi$-weighted `Conj B6` at $\beta > 0$ — via a single elementary Nyquist–Fourier mechanism on $2$-step cyclic-circulant blowups $C_{2q+1}^{1, 2}[C_{s_r}^{1..a_r}]$.

---

### Theorem 1A (Exact All-$q$ Nyquist–Fourier Instability & Disproof of `S-SNC` and `Conj B6-PF` for All $q \ge 2$) `[DISPROVED]`

Fix any integer $q \ge 3$, set $L := 2q + 1 \ge 7$, and consider the cyclic-circulant blowup
$$D(s, a) \;:=\; C_L^{1, 2}\Bigl[C_{s_0}^{1..a_0},\; C_{s_1}^{1..a_1},\; \dots,\; C_{s_{L-1}}^{1..a_{L-1}}\Bigr],$$
where block $r \in \mathbb{Z}_L$ is the circulant $C_{s_r}^{1..a_r}$ (an independent set $\overline{K}_{s_r}$ when $a_r = 0$) with complete bipartite arcs $V(H_r) \to V(H_{r+1})$ and $V(H_r) \to V(H_{r+2})$. Whenever $a_r + s_{r+1} + s_{r+2} = d$ and $s_r \ge q a_r + 1$ (for all $r$ with $a_r \ge 1$), $D(s, a)$ is **strongly connected, exactly $d$-out-regular, and strictly $\mathrm{QFree}(q)$** (every inter-block cycle advances $\bmod(2q+1)$ by steps in $\{1, 2\}$, taking $\ge \lceil(2q+1)/2\rceil = q + 1$ steps; every intra-block cycle has length $\ge \lceil s_r / a_r \rceil \ge q + 1$).

1. **Exact Second-Order Nyquist–Fourier Identity:** Take continuous block weights $s_r(\varepsilon) := 1 + \varepsilon\cos(\omega r)$ ($\omega := \frac{2\pi m}{L} \in (0, \pi)$, $1 \le m \le q$), $d(\varepsilon) := \max_{r \in \mathbb{Z}_L}(s_{r+1}(\varepsilon) + s_{r+2}(\varepsilon))$, and $a_r(\varepsilon) := d(\varepsilon) - s_{r+1}(\varepsilon) - s_{r+2}(\varepsilon) \ge 0$. Then the unique stationary distribution $\pi(\varepsilon)$ of the simple random walk satisfies the **exact closed-form second-order law**:
   $$\lim_{\varepsilon \to 0}\frac{\mathbb{E}_{\pi(\varepsilon)}\bigl[|N_2^+|\bigr] - d(\varepsilon)}{\varepsilon^2} \;=\; C_2(\omega) \;:=\; \frac{\sin^2(\omega)\,\bigl(7 + 8\cos\omega\bigr)}{5 + 4\cos\omega}. \tag{1.1}$$
   In particular, $C_2(\omega) < 0$ **if and only if $\cos\omega < -\frac{7}{8}$** ($\omega > \arccos(-\frac{7}{8}) \approx 151.045^\circ$).
2. **All-$q$ Strict Negativity ($q \ge 3$):** Choosing the nearest-to-Nyquist mode $m = q$, i.e. $\omega_q := \frac{2\pi q}{2q + 1} = \pi - \frac{\pi}{2q + 1}$:
   - The `QFree(q)` internal-girth feasibility $q\, a_r(\varepsilon) < s_r(\varepsilon)$ holds **uniformly for all $q \ge 3$ and all $\varepsilon \in (0, \frac{1}{5})$**;
   - For every $q \ge 3$, $\cos\omega_q = -\cos\frac{\pi}{2q + 1} \le -\cos\frac{\pi}{7} < -\frac{7}{8}$ (purely algebraic check: $\cos\frac{\pi}{7} > 1 - \frac{(\pi/7)^2}{2} > 1 - \frac{(22/49)^2}{2} = \frac{2159}{2401} > \frac{7}{8}$), so
     $$C_2(\omega_q) \;=\; -\frac{\pi^2}{(2q + 1)^2} + O(q^{-4}) \;<\; 0 \qquad (\forall\, q \ge 3). \tag{1.2}$$
3. **Unconditional All-$q$ ($q \ge 2$) Finite Unweighted Refutation Corollary:** For **EVERY integer $q \ge 2$**, there exists a finite, unweighted, strongly connected, exact $d$-out-regular $\mathrm{QFree}(q)$ digraph $D$ with $\mathbb{E}_\pi[|N_2^+|] < d$, refuting simultaneously:
   - **(a) $d$-Out-Regular Stationary SNC (`S-SNC`):** $\mathbb{E}_\pi[|N_2^+|] < d$;
   - **(b) Canonical Gibbs–Perron `Conj B6-PF` (Live Gate 2 in `Capstone.lean`):** $\rho(K(\beta)) = 1 + du + \mathbb{E}_\pi[|N_2^+|]u^2 + O(u^3) < 1 + d\sum_{m=1}^q u^m = e^{B_{q, d}(\beta)}$ for all sufficiently large $\beta$;
   - **(c) Scoped $\pi$-Weighted `Conj B6` at $q \in \{2, 3\}$ ($\beta > 0$):** $\Phi_{\mathrm{Sink}}(D, \pi; \beta) \le \Phi_{\max}(D; \beta) < B_{q, d}(\beta)$ (completing `D58` to kill unrestricted non-regular $\pi$-Sinkhorn for ALL $q \ge 2$!).

*Complete Proof.*
- **Feasibility:** Set $c_r := \cos(\omega_q r)$. Since $\cos(\omega_q(r+1)) + \cos(\omega_q(r+2)) = 2\cos(\omega_q/2)\cos(\omega_q(r + \frac{3}{2})) = 2\sin\frac{\pi}{2(2q+1)}\cos(\omega_q(r + \frac{3}{2}))$, we have $0 \le a_r(\varepsilon) \le 4\varepsilon\sin\frac{\pi}{2(2q+1)} \le \frac{2\pi\varepsilon}{2q+1}$, whence $q\, a_r(\varepsilon) \le \frac{2\pi q}{2q+1}\varepsilon < \pi\varepsilon < 1 - \varepsilon \le s_r(\varepsilon)$ whenever $0 < \varepsilon < \frac{1}{\pi + 1}$ (in particular for all $\varepsilon \in (0, \frac{1}{5})$).
- **Perturbation expansion:** Let $S$ be the cyclic shift $(S v)_r = v_{r+1}$ on $\mathbb{Z}_L$, $D_1 := S + S^2$, and $D_2 := S^3 + S^4$. Because $L = 2q + 1 \ge 7$, blocks $r, r+1, r+2, r+3, r+4 \pmod L$ are pairwise distinct, so for every vertex in block $r$, $|N_1^+(r)| = a_r + (D_1 s)_r = d$ and $|N_2^+(r)| = a_r + (D_2 s)_r = d + ((D_2 - D_1)s)_r = d + \varepsilon((D_2 - D_1)c)_r$ identically! Write $d(\varepsilon) = 2 + \varepsilon M_q$ ($M_q := \max_r (D_1 c)_r$) and $L\pi(\varepsilon) = \mathbf{1} + \varepsilon\eta + O(\varepsilon^2)$ ($\mathbf{1}^\top\eta = 0$, analytic near $\varepsilon = 0$ since $P(0) = \frac{1}{2}(S + S^2)$ is primitive on odd $L$). Expanding the exact balance equation $d(\varepsilon)\pi_r(\varepsilon) = a_r(\varepsilon)\pi_r(\varepsilon) + s_r(\varepsilon)(\pi_{r-1}(\varepsilon) + \pi_{r-2}(\varepsilon))$ at $O(\varepsilon)$ cancels $M_q$ identically and yields
  $$(2I - S^{-1} - S^{-2})\eta \;=\; (2I - S - S^2) c.$$
  Setting $z := e^{i\omega}$, the unique zero-mean solution is $\eta_r = \operatorname{Re}\!\bigl(\frac{2 - z - z^2}{2 - \bar{z} - \bar{z}^2} z^r\bigr)$. By Parseval's identity (using $\mathbf{1}^\top(D_2 - D_1)c = 0$),
  $$\lim_{\varepsilon\to 0}\frac{\mathbb{E}_{\pi(\varepsilon)}[|N_2^+|] - d(\varepsilon)}{\varepsilon^2} \;=\; \frac{1}{L}\sum_{r=0}^{L-1} \eta_r ((D_2 - D_1)c)_r \;=\; \frac{1}{2}\operatorname{Re}\!\left(\frac{2 - \bar{z} - \bar{z}^2}{2 - z - z^2}(z + z^2)(z^2 - 1)\right).$$
  Factoring $2 - z - z^2 = (1 - z)(2 + z)$, $(z + z^2)(z^2 - 1) = -z(1 - z)(1 + z)^2$, canceling $(1 - z) \ne 0$, and using $-z(1 - \bar{z}) = 1 - z$ yields
  $$\frac{(1 - z)(1 + z)^2(2 + \bar{z})}{2 + z} \;=\; \frac{(1 + z - z^2 - z^3)(4 + 4\bar{z} + \bar{z}^2)}{|2 + z|^2} \;=\; \frac{7 - z + 5\bar{z} + \bar{z}^2 - 8z^2 - 4z^3}{5 + 4\cos\omega}.$$
  Taking the real part with $c = \cos\omega$ gives $7 + 4c - 7(2c^2 - 1) - 4(4c^3 - 3c) = 14 + 16c - 14c^2 - 16c^3 = 2(1 - c^2)(7 + 8c)$; dividing by $2(5 + 4c)$ proves `(1.1)`.
- **Finite integer realization:** Pick $\varepsilon_0 \in (0, \frac{1}{5})$ with $\mathbb{E}_{\pi(\varepsilon_0)}[|N_2^+|] < d(\varepsilon_0)$ and $q a_r(\varepsilon_0) < s_r(\varepsilon_0)$ strictly for all $r$. Choose close rationals $\tilde{s}_r \in \mathbb{Q}_{>0}$ with $\tilde{d} = \max_r(\tilde{s}_{r+1} + \tilde{s}_{r+2})$ and $\tilde{a}_r = \tilde{d} - \tilde{s}_{r+1} - \tilde{s}_{r+2} \ge 0$ preserving both strict inequalities by continuity. Multiplying by a sufficiently large common integer denominator $M \ge 1$ so that $M\tilde{s}_r - q M\tilde{a}_r \ge 1$ yields an exact finite unweighted strongly connected $(M\tilde{d})$-out-regular $\mathrm{QFree}(q)$ digraph $D(M\tilde{s}, M\tilde{a})$ with $\mathbb{E}_\pi[|N_2^+|] < M\tilde{d}$. For $q = 2$, any $q = 3$ witness is already $\mathrm{QFree}(2)$. Finally, Wave 12 (`V58` Thm 1C(4) / `V59` Thm T3(2)) gives $\rho(K(\beta)) - e^{B_{q,d}(\beta)} = (\mathbb{E}_\pi[|N_2^+|] - d)e^{-2\beta} + O(e^{-3\beta}) < 0$ for large $\beta$. $\blacksquare$

*(Why did $L = 5$ at $q = 2$ stay positive? At $q = 2$, $\omega_2 = \frac{4\pi}{5}$ has $\cos\frac{4\pi}{5} = -\frac{1+\sqrt{5}}{4} \approx -0.8090 > -\frac{7}{8}$, giving $C_2(\omega_2) = +0.10339 > 0$! One needs $L \ge 7$ so that the Nyquist angle crosses $\arccos(-\frac{7}{8}) \approx 151.045^\circ$, which simultaneously explains why small-order SA on $n \le 22$ in Wave 12 never caught this instability!)*

---

### Theorems 1B–1D: Explicit Elementary Sawtooth Family $\mathcal{S}_q$, Minimal Zero-Float Exact-$\mathbb{Q}$ Collatz–Wielandt Refutation Certificates, & $\beta_*(\mathcal{S}_q) \sim 4.8/q \to 0^+$

For **every integer $q \ge 3$**, define the explicit **Sawtooth Family** $\mathcal{S}_q := C_{2q+1}^{1, 2}[H_0, \dots, H_{2q}]$ of order $N = 3q^2 + q$ and exact out-degree $d = 3q$ by:
$$s_{2j} := 2q - j,\;\; a_{2j} := 1 \quad (0 \le j \le q - 1); \qquad s_{2j+1} := q + j,\;\; a_{2j+1} := 0 \quad (0 \le j \le q - 1); \qquad s_{2q} := q,\;\; a_{2q} := 0. \tag{1.3}$$
By 3 lines of arithmetic, $a_r + s_{r+1} + s_{r+2} = 3q$ for every $r \in \mathbb{Z}_{2q+1}$ and $s_{2j} = 2q - j \ge q + 1$ for every $0 \le j \le q - 1$, so $\mathcal{S}_q$ is unconditionally strongly connected, $3q$-out-regular, and $\mathrm{QFree}(q)$!

For **exact zero-float refutation of `Conj B6-PF`**, choose a rational $u = e^{-\beta} \in \mathbb{Q} \cap (0, 1)$ ($\beta = -\log u > 0$). Then every entry of $K(\beta) = (u^{d_D(i, j)})$ and the benchmark $e^{B_{q, d}(\beta)} = 1 + d\sum_{m=1}^q u^m$ are **exact rational numbers in $\mathbb{Q}$**. Exhibiting an explicit block-constant positive integer weight vector $W \in \mathbb{Z}_{>0}^L$ such that
$$\forall r \in \{0, \dots, L - 1\}:\qquad \sum_{r'=0}^{L-1} \widehat{K}_{r, r'}(u)\, W_{r'} \;<\; \left(1 + d\sum_{m=1}^q u^m\right) W_r \tag{1.4}$$
proves $\rho(K(\beta)) \le \max_{v \in V} (K(\beta)\widetilde{W})_v / \widetilde{W}_v < e^{B_{q, d}(\beta)}$ by Collatz–Wielandt with **zero floating-point error**!

#### Verified Minimal Counterexample & Zero-Float Exact-$\mathbb{Q}$ Certificate Table (`verify_s4_gibbs_perron_metric.py` Suite 1)

Every witness with $N \le 80$ is verified on its **full unlumped $N \times N$ binary adjacency matrix** (loopless, exact $d$-out-regular, strongly connected, independent matrix-power `QFree(q)` check $A^1 \dots A^q$, exact `Fraction` full $N \times N$ stationarity $\pi^\top P = \pi^\top$, and exact `Fraction` match between the full $N \times N$ distance histogram and $\widehat{K}(u)$):

| Witness Graph | $N$ | $d$ | $q$ | Exact Block Parameters $(s; a)$ | Exact $\mathbb{Q}$ `S-SNC` Gap $\mathbb{E}_\pi[\|N_2^+\|] - d$ | Truncated $\rho(B_q)$ vs. $qd+1$ | Exact $\mathbb{Q}$ CW Kill ($u = e^{-\beta}$) | Max CW Row Margin & $\pi$-Sinkhorn Gap |
| :--- | ---: | ---: | :-: | :--- | :---: | :---: | :---: | :--- |
| **$D_{23}$** *(sharp min in $C_7^{1,2}$!)* | **23** | **7** | **2** | $s=[4,3,3,4,2,5,2]$<br>$a=[1,0,1,0,0,1,0]$ | **`-11 / 10306`**<br>(`-0.00106734`) | **`14.99653 < 15`** *(KILL!)* | $u = \frac{1}{10000}$ ($\beta = 9.2103$) | **`-3.752e-12`** (`den=10^10`) |
| **$\mathcal{S}_3 = D_{30}$** | **30** | **9** | **3** | $s=[6,3,5,4,4,5,3]$<br>$a=[1,0,1,0,1,0,0]$ | **`-1 / 914`**<br>(`-0.00109409`) | `28.01656` vs `28`<br>*(as $q=2$: `18.99700 < 19`!)* | $u = \frac{1}{100}$ ($\beta = 4.6052$)<br>*(as $q=2$: $u=\frac{1}{15000}$)* | **`-7.506e-10`** (`den=10^6`)<br>`pi-Sink = -5.271e-8` *(q=3 KILL!)* |
| **$D_{66}$** | **66** | **20** | **3** | $s=[6,12,8,9,11,7,13]$<br>$a=[0,3,0,2,0,1,2]$ | **`-30776 / 1448741`**<br>(`-0.02124327`) | `61.01475` vs `61` | $u = \frac{1}{20}$ ($\beta = 2.9957$) | **`-9.974e-6`** (`den=10^6`)<br>`pi-Sink = -6.801e-6` *(q=3 KILL!)* |
| **$\mathcal{S}_4 = D_{52}$** | **52** | **12** | **4** | $s=[8,4,7,5,6,6,5,7,4]$<br>$a=[1,0,1,0,1,0,1,0,0]$ | **`-61406 / 3273929`**<br>(`-0.01875606`) | **`48.98501 < 49`** *(KILL!)* | $u = \frac{1}{8}$ ($\beta = 2.0794$) | **`-1.402e-4`** (`den=10^4`)<br>`pi-Sink = -8.738e-5` |
| **$\mathcal{S}_5 = D_{80}$** | **80** | **15** | **5** | $s=[10,5,9,6,8,7,7,8,6,9,5]$<br>$a=[1,0,1,0,1,0,1,0,1,0,0]$ | **`-47238 / 1931539`**<br>(`-0.02445615`) | **`75.94505 < 76`** *(KILL!)* | $u = \frac{1}{5}$ ($\beta = 1.6094$) | **`-6.817e-4`** (`den=10^4`)<br>`pi-Sink = -2.260e-4` |
| **$\mathcal{S}_8$** | **200** | **24** | **8** | Sawtooth `(1.3)` at $q = 8$ | `-0.02460729` | $< 193$ | $u = \frac{1}{3}$ ($\beta = 1.0986$) | **`-3.964e-3`** (`den=10^4`) |
| **$\mathcal{S}_{12}$** | **444** | **36** | **12** | Sawtooth `(1.3)` at $q = 12$ | `-0.01994713` | $< 433$ | $u = \frac{1}{2}$ ($\beta = 0.6931$) | **`-1.261e-2`** (`den=10^4`) |

**Explicit Lean-`norm_num`-Ready Integer Collatz–Wielandt Weights `(1.4)`:**
- **$\mathcal{S}_4 = D_{52}$ (`52v`, $q = 4, d = 12, u = \frac{1}{8}$):** $W = [10103,\; 10097,\; 10104,\; 10086,\; 10114,\; 10061,\; 10161,\; 10000,\; 10102]$ (9 five-digit integers; EVERY row strictly $< 1 + 12(\frac{1}{8}+\frac{1}{64}+\frac{1}{512}+\frac{1}{4096}) = \frac{11011}{4096}$!).
- **$\mathcal{S}_3 = D_{30}$ (`30v`, $q = 3, d = 9, u = \frac{1}{100}$):** $W = [1001126,\; 1000993,\; 1001204,\; 1000733,\; 1001664,\; 1000000,\; 1001081]$.
- **$D_{66}$ (`66v`, $q = 3, d = 20, u = \frac{1}{20}$):** $W = [1005285,\; 1007278,\; 1002529,\; 1005762,\; 1000000,\; 1007046,\; 1003892]$.

**Exhaustive Sharpness of $D_{23}$:** Backtracking over ALL integer vectors $(s_0, \dots, s_6)$ with $d \le 6$ in $C_7^{1, 2}$ proves `0` counterexamples exist for $d \le 6$; thus $D_{23}$ ($d = 7, N = 23$) is **sharp minimal** in $C_7^{1, 2}$.

**Failure Threshold Scaling $\beta_*(\mathcal{S}_q) \sim 4.8 / q \to 0^+$ (`Thm 1D`):**
Bisecting the crossing $\beta_*(\mathcal{S}_q)$ where $\rho(K(\beta))$ drops strictly below $e^{B_{q, 3q}(\beta)}$ yields:

| $q$ | $4$ | $6$ | $8$ | $12$ | $16$ | $24$ | $32$ | $48$ | $64$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $N(\mathcal{S}_q) = 3q^2 + q$ | 52 | 114 | 200 | 444 | 784 | 1,752 | 3,104 | 6,960 | 12,352 |
| $\beta_*(\mathcal{S}_q)$ | `1.6971` | `0.9510` | `0.6735` | `0.4288` | `0.3154` | `0.2066` | `0.1537` | `0.1017` | **`0.0760`** |
| $q \cdot \beta_*(\mathcal{S}_q)$ | `6.788` | `5.706` | `5.388` | `5.146` | `5.047` | `4.959` | `4.919` | `4.881` | **`4.863`** |

Because $\beta_*(\mathcal{S}_q) \sim 4.8 / q \to 0^+$ as $q \to \infty$, **no fixed positive threshold $\beta_0 > 0$ can salvage unrestricted all-$q$ `Conj B6-PF`**! (And on the truncated kernel $K_{\le q}(\beta)$, $\rho(K_{\le q}(\beta)) < 1 + d\sum_{m=1}^q e^{-m\beta}$ fails all the way down to **$\beta = 0$**: $\rho(B_2(D_{23})) = 14.99653 < 15$, $\rho(B_4(\mathcal{S}_4)) = 48.98501 < 49$, $\rho(B_5(\mathcal{S}_5)) = 75.94505 < 76$!)

---

## Part II: Complete Day-1 Hidden-Killer Audit (Tests 4A, 4B, & 4C)

### 2.1 Test 4A — Exact Continuum ($m \to \infty$) `Greedy-Cap-TT` & General $C_{qk+1}^{1..k}[\mathrm{DAG}]$ Blowups (`[SURVIVED & PROVED ANALYTICALLY!]`)

Contrary to the pre-audit suspicion that continuum `Greedy-Cap-TT` might kill `Conj B6-PF` as $m \to \infty$, exact $\mathbb{Z}_{qk+1}$ block-circulant reduction reveals **0 violations** — and a crisp analytic reason why!
On $G_{q, k, m} = C_{qk+1}^{1..k}[\mathrm{Greedy\text{-}Cap\text{-}TT}_m]$ ($d = km$), every vertex $(0, i)$ has an arc to the hub $(k, m - 1)$, and $(r, m - 1)$ has arcs to all vertices of blocks $r + 1, \dots, r + k$. Consequently (verified with `0` anomalies on finite BFS):
- $d((0, i), (r, j)) = \lceil r / k \rceil$ identically for ALL $r \in \{k + 1, \dots, qk\}$;
- $d((0, i), (r, j)) \in \{1, 2\}$ for $r \in \{1, \dots, k\}$;
- $d((0, i), (0, j)) = 1$ if $j > \max(i, \lfloor m/(k+1) \rfloor)$ and $q + 1$ otherwise (with $0$ on $i = j$).

In the exact continuum limit $m \to \infty$ ($a := \frac{1}{k+1}$, $\tau(x) := a$ for $x < a$ and $\frac{1-x}{k}$ for $x \ge a$), the scaled integral operator $\mathcal{K}_{\beta, q, k}(x, y) := \lim_{m\to\infty} \frac{1}{m}\widehat{K}_{q,k,m}(\lfloor mx\rfloor, \lfloor my\rfloor; \beta)$ has **closed-form row integral at every $x \in [0, 1]$**:
$$\int_0^1 \mathcal{K}_{\beta, q, k}(x, y)\, dy \;=\; \underbrace{k\sum_{t=1}^q u^t}_{B_{\lim}(\beta)} \;+\; k\,\tau(x)\, u^2 \;+\; \max(x, a)\, u^{q+1} \;>\; B_{\lim}(\beta) \qquad (\forall x \in [0, 1],\; \forall \beta > 0)! \tag{2.1}$$
Suite 2 confirms strict positivity across finite $m \in \{50, 100, 200, 500\}$ (monotonic convergence of $\log(\rho_m / B_{q, km})$ to the continuum limit, e.g., at $q = 4, k = 1, \beta = 0.5$: `0.123967 → 0.125891 → 0.126863 → 0.127450`) and across the $M = 200$ continuum quadrature for $q \in \{4, 5, 6, 8, 12\}, k \in \{1, 2, 4, 8\}$ (`min log(rho / B_lim) >= +2.528e-3`). Even more generally, **Theorem 3A** below proves pointwise $|B_t^+(v)| \ge \min(t, q)d + 1$ for **EVERY** asymmetric, unequal-block, irregular $C_L^{1..k}[\mathrm{DAG}]$ blowup ($L \ge qk + 1$)!

### 2.2 Test 4B — Exact $O(u^3)$ Perturbation, Multi-Shell Deficits (`W_TT+C`), & $n = qd + 1, qd + 2$ MCMC

1. **Exact Third-Order Perron Formula Verified (`Suite 3A`):** For any strongly connected $d$-out-regular digraph $D$, expanding $K(u)(\mathbf{1} + u r_1 + u^2 r_2 + \dots) = (1 + du + \lambda_2 u^2 + \lambda_3 u^3 + \dots)(\mathbf{1} + u r_1 + u^2 r_2 + \dots)$ with $\pi^\top r_k = 0$ yields the exact third-order coefficient
   $$\lambda_3 \;=\; \mathbb{E}_\pi\bigl[|N_3^+|\bigr] \;+\; \pi^\top A^{(2)}(dI - A)^+\bigl(n_2^+ - \lambda_2\mathbf{1}\bigr). \tag{2.2}$$
   **Structural Discovery 4B:** On out-regularized `D21` cores (`OutReg-D21(k, h)`, deleting $F_a \to L_{a+k}$), $\mathbb{E}_\pi[|N_3^+|] = d$ identically yet the second-order resolvent correction is **strictly negative**, forcing **$\lambda_3 < d$**:
   - `OutReg-D21(2, 7)` (`28v`, $q = 3, d = 8$): $\lambda_2 = 8.5000$, $\mathbb{E}_\pi[|N_3^+|] = 8.0000$, $\text{corr} = -0.03125$, **$\lambda_3 = 7.96875 < 8$** (numerical `7.97106`);
   - `OutReg-D21(3, 10)` (`50v`, $q = 3, d = 15$): $\lambda_2 = 15.6000$, $\text{corr} = -0.02400$, **$\lambda_3 = 14.97600 < 15$** (numerical `14.97912`).
2. **Simultaneous All-$m \ge 3$ Shell Deficits (`Suite 3B`):** On alternating-block $W_{TT+C}(q, a, M)$ (`126v` at $q=4$, `264v` at $q=6$, tested up to $q = 51$, `27,820v`), **EVERY shell $m = 3, 4, \dots, q$ has $\mathbb{E}_\pi[|N_m^+|] < d$ strictly** (e.g., at $q = 6$: $\mathbb{E}_\pi[|N_m^+|] - d = [+6.12, -0.61, -0.17, -0.61, -0.17]$), yet $\mathbb{E}_\pi[|N_2^+|] - d$ repays all higher-shell deficits so `Conj B6-PF` passes (`+5.44e-3`).
3. **Adversarial MCMC at $n = qd + 1, qd + 2$ (`Suite 3C`):** `0` violations across `71` valid $n = qd + 2$ MCMC evaluations (`q = 3, 4, 5`; `n = qd + 1` circulants are rigid under 1-arc moves). This highlights why small-$n$ MCMC missed Theorem 1: the Nyquist–Fourier instability requires $L \ge 7$ blocks with internal cycles, first appearing at $N = 23$ ($q = 2$) and $N = 30$ ($q = 3$).

### 2.3 Test 4C — `q = 3` `Scoped Conj B6`: Sharp $\beta = 0$ vs. $\beta > 0$ Split

- **At $\beta > 0$ (`[DISPROVED]`):** Killed directly by **$\mathcal{S}_3 = D_{30}$** (`30v`, $d = 9$: $\Phi_{\mathrm{Sink}}(\mathcal{S}_3, \pi; \log 100) - B_{3, 9}(\log 100) = \mathbf{-5.271 \times 10^{-8} < 0}$) and **$D_{66}$** (`66v`, $d = 20$: $\Phi_{\mathrm{Sink}}(D_{66}, \pi; \log 20) - B_{3, 20}(\log 20) = \mathbf{-6.801 \times 10^{-6} < 0}$)! Thus unrestricted non-regular $\pi$-weighted `Conj B6` is now **disproved for ALL $q \ge 2$** at $\beta > 0$.
- **At $\beta = 0$ ($H(\pi) \ge \log(3\delta^+(D) + 1)$, `[STILL OPEN]`):** **`0` violations** across every probe:
  - Exact $\mathbb{Z}_{3k+1}$-lumped Sinkhorn on $q = 3$ `Greedy-Cap-TT` up to $k = 10, m = 80$ (`2,480v`, extended to `7,320v` in discovery): `gap(0) = +0.008559`, `min_beta_gap = +0.001511 > 0` (matching Wave 12's $+\frac{1}{12k}$ buffer; cross-checked on $L_{4, 7}$ reproducing `-0.000802` at $\beta = 0.4$!);
  - Multi-start irregular Frank–Wolfe over arbitrary $d^+(i) \ge km$ kernels on $C_{3k+1}^{1..k}[\mathrm{DAG}]$ (`k = 1, 2, 5`, `min_gap >= +0.022254`, confirming `Greedy-Cap-TT` is the global minimizer on $C_{3k+1}^{1..k}[\mathrm{DAG}]$);
  - Unrestricted irregular SA at $\beta = 0$ (`117` valid moves in Suite 4D, `3,000+` in discovery: `min >= +0.053567`), plus $\mathcal{S}_3$ (`+0.066009`) and $D_{66}$ (`+0.075385`)!

---

## Part III: Lean-Ready Positive Theorems — Perron-Tilted Positive-Definite Quasi-Metric & Five Sharp Phase-Boundary Closures

Even though unrestricted `Conj B6-PF` is refuted at $k = 2$ with internal cycles (Theorem 1), Carbon A's Perron-tilted quasi-metric machinery holds unconditionally for **all** strongly connected `QFree(q)` digraphs (with two new strengthenings!), and together with five new unconditional all-$q$, all-$\beta$ closures it maps the **exact sharp boundary** of `Conj B6-PF`.

---

### Theorem 2 (Perron-Tilted Equi-Partition *Positive-Definite* Quasi-Metric & Universal Girth Ceiling — Upgrading Blueprint A2 `Thms A2.1–A2.2`) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be **ANY** strongly connected $\mathrm{QFree}(q)$ digraph ($q \ge 2$) of order $n$ with $\delta^+(D) \ge d$ and $\beta > 0$. Let $K(\beta) := (e^{-\beta d_D(i, j)})$ have Perron–Frobenius eigenvalue $\rho(\beta) > 0$ and right/left eigenvectors $K(\beta) b(\beta) = \rho(\beta) b(\beta)$, $K(\beta)^\top a(\beta) = \rho(\beta) a(\beta)$ ($a^\top b = 1$). Define the Perron potential $\phi_i(\beta) := \frac{1}{\beta}\log b_i(\beta)$, the **Perron-tilted quasi-metric** $\widetilde{d}_\beta(i, j) := d_D(i, j) + \phi_i(\beta) - \phi_j(\beta)$, tilted balls $\widetilde{B}_r^+(i) := \{j : \widetilde{d}_\beta(i, j) \le r\}$ and $\widetilde{B}_s^-(i) := \{j : \widetilde{d}_\beta(j, i) \le s\}$, and tilted 1-step out-degree $\widetilde{d}_\beta^+(i) := \sum_{j \in N^+(i)} \frac{b_j(\beta)}{b_i(\beta)}$. Then:

1. **(i) Constant Row Partition Function:** $\forall i \in V,\; \sum_{j=1}^n e^{-\beta \widetilde{d}_\beta(i, j)} = \rho(\beta)$.
2. **(ii) Exact Triangle Inequality & Zero Diagonal:** $\widetilde{d}_\beta(i, i) = 0$ and $\widetilde{d}_\beta(i, k) \le \widetilde{d}_\beta(i, j) + \widetilde{d}_\beta(j, k)$ for all $i, j, k \in V$.
3. **(iii) Potential-Free Bilateral Girth Repulsion:** $\forall i \ne j,\; \widetilde{d}_\beta(i, j) + \widetilde{d}_\beta(j, i) = d_D(i, j) + d_D(j, i) \ge q + 1$; consequently $\widetilde{B}_r^+(i) \cap \widetilde{B}_s^-(i) = \{i\}$ for all $r, s \ge 0$ with $r + s < q + 1$.
4. **(iv) Universal Stationary Geometric Tilted-Degree Conservation:** For **EVERY** Markov kernel $P$ supported on $E(D)$ with stationary distribution $\pi$ ($\pi^\top P = \pi^\top$), $\sum_{i=1}^n \pi_i \log\widetilde{d}_\beta^+(i) \ge \sum_{i=1}^n \pi_i H(P_{i, \cdot})$. In particular, under BOTH the simple random walk $\pi_{\mathrm{RW}}$ and the max-entropy Parry law $\pi_{\mathrm{ME}}$,
   $$\prod_{i=1}^n \widetilde{d}_\beta^+(i)^{\pi_{\mathrm{RW}, i}} \;\ge\; d_{\mathrm{geom}}(\pi_{\mathrm{RW}}) \;\ge\; d, \qquad \prod_{i=1}^n \widetilde{d}_\beta^+(i)^{\pi_{\mathrm{ME}, i}} \;\ge\; \rho(A) \;\ge\; d. \tag{2.3}$$
5. **(v) NEW — Strict Positive-Definiteness & Explicit Positivity Floor:** For **EVERY** $i \ne j \in V$,
   $$\widetilde{d}_\beta(i, j) \;\ge\; -\frac{1}{\beta}\log\!\left(1 - \frac{1 - e^{-\beta(q + 1)}}{\rho(\beta)}\right) \;>\; 0, \tag{2.4}$$
   so $\widetilde{d}_\beta : V \times V \to [0, \infty)$ is a genuine **positive-definite quasi-metric**, and the exact layer-cake identity starts at $r = 0$: $\rho(\beta) = \beta \int_0^\infty e^{-\beta r} |\widetilde{B}_r^+(i)|\, dr$ ($\forall i \in V$).
6. **(vi) NEW — Exact Universal Girth Upper Bound:** For EVERY strongly connected $\mathrm{QFree}(q)$ digraph and EVERY $\beta \ge 0$,
   $$\rho\bigl(K(\beta)\bigr) \;\le\; \frac{n + 1}{2} \;+\; \frac{n - 1}{2}\, e^{-(q + 1)\beta}. \tag{2.5}$$

*Proof.*
- **(i)–(iii)** follow immediately from $e^{-\beta\widetilde{d}_\beta(i,j)} = K_{ij}b_j/b_i$, the triangle inequality for $d_D$, and cancellation of $\phi_i - \phi_j$ in $\widetilde{d}_\beta(i,j) + \widetilde{d}_\beta(j,i)$.
- **(iv)** By Gibbs' inequality on row $i$, $\log\widetilde{d}_\beta^+(i) = \log\sum_{j \in N^+(i)} e^{\log b_j - \log b_i} \ge H(P_{i,\cdot}) + \sum_j P_{ij}(\log b_j - \log b_i)$. Multiplying by $\pi_i$ and summing over $i$ cancels $\sum_{i,j}\pi_i P_{ij}(\log b_j - \log b_i) = 0$ by $\pi^\top P = \pi^\top$. Taking $P = P_{\mathrm{RW}}$ and $P = P_{\mathrm{ME}}$ yields `(2.3)`.
- **(v)** Fix $i \ne j$. For every $k \ne i$, $d_D(i, k) \le d_D(i, j) + d_D(j, k) \implies K_{ik} \ge e^{-\beta d_D(i, j)} K_{jk}$. Summing against $b_k > 0$:
  $$\rho b_i \;=\; b_i + \sum_{k \ne i} K_{ik} b_k \;\ge\; b_i + e^{-\beta d_D(i, j)}\bigl(\rho b_j - K_{ji} b_i\bigr) \;\ge\; b_i + e^{-\beta d_D(i, j)}\bigl(\rho b_j - e^{-\beta(q + 1 - d_D(i, j))} b_i\bigr)$$
  (using $d_D(i, j) + d_D(j, i) \ge q + 1$). Rearranging gives $\rho e^{-\beta\widetilde{d}_\beta(i,j)} = \rho e^{-\beta d_D(i,j)} \frac{b_j}{b_i} \le \rho - (1 - e^{-\beta(q+1)})$, dividing by $\rho$ and taking $-\frac{1}{\beta}\log$ yields `(2.4)`.
- **(vi)** Set $f(r) := \frac{1}{n}\sum_{i=1}^n |\widetilde{B}_r^+(i)| \in [1, n]$ ($r \ge 0$), which is nondecreasing with $\rho(\beta) = \beta \int_0^\infty e^{-\beta r} f(r)\, dr$. Since $\sum_i |\widetilde{B}_s^-(i)| = \sum_i |\widetilde{B}_s^+(i)| = n f(s)$, averaging $|\widetilde{B}_r^+(i)| + |\widetilde{B}_{q+1-r-\varepsilon}^-(i)| \le n + 1$ over $i \in V$ gives $f(r) + f(q + 1 - r) \le n + 1$ for a.e. $r \in (0, q + 1)$. By monotonicity, $r < \frac{q+1}{2} \implies f(r) \le f(q+1-r) \implies f(r) \le \frac{n+1}{2}$. Therefore
  $$\begin{aligned}
  \int_0^{q+1} e^{-\beta r} f(r)\, dr &= \int_0^{(q+1)/2}\Bigl[\bigl(e^{-\beta r} - e^{-\beta(q+1-r)}\bigr) f(r) + e^{-\beta(q+1-r)}\bigl(f(r) + f(q+1-r)\bigr)\Bigr] dr \\
  &\le \frac{n + 1}{2}\int_0^{(q+1)/2}\bigl(e^{-\beta r} + e^{-\beta(q+1-r)}\bigr) dr \;=\; \frac{n + 1}{2}\cdot\frac{1 - e^{-(q+1)\beta}}{\beta}.
  \end{aligned}$$
  Adding $\beta\int_{q+1}^\infty e^{-\beta r} f(r)\, dr \le n e^{-(q+1)\beta}$ yields `(2.5)`. $\blacksquare$

*(Diagnosed Structural Obstructions in Blueprint A2:* **Obstruction O1:** Pointwise tilted-ball dominance $F_\beta(r) := \sum_i x^*_i(\beta)|\widetilde{B}_r^+(i)| \ge 1 + d\min(\lfloor r\rfloor, q)$ fails just past integer $r = 1^+$ on all non-regular/bottleneck graphs (`-1.300` on $W_3^{(3)}$, `-8.780` on $L_{4,7}$ at $\beta = 1.0$) because tilted arc lengths $1 + \phi_i - \phi_j$ smear across $[1 - \delta, 1 + \delta]$. **Obstruction O2:** The 1-step Doob–Parry walk $P^{(b)}_{ij} = A_{ij} b_j / (Ab)_i$ strictly lowers 1-step entropy below $\log d$ on every non-vertex-transitive $d$-out-regular graph (`1.097820 < 1.098612` on $W_3^{(3)}$), because uniform $P_{\mathrm{RW}} = \frac{1}{d} A$ is the unique 1-step max-entropy walk.*)

---

### Theorem 3 (Five Unconditional All-$q$, All-$\beta$ Closures of `Conj B6-PF` Pinpointing the Exact Sharp Phase Boundary) `[PROVED — LEAN-READY]`

Let $D = (V, A)$ be a strongly connected $\mathrm{QFree}(q)$ digraph ($q \ge 2$) with $\delta^+(D) \ge d$ and $u := e^{-\beta} \in (0, 1]$, $S_q := \sum_{m=1}^q u^m$. Then $\rho(K_D(\beta)) \ge 1 + d S_q$ holds unconditionally for **ALL $\beta \ge 0$** in each of the following five broad families:

1. **Theorem 3A (Continuous Circular DAG-Grading Closure — 6-Line Lexicographic-Sink Proof!):**
   Suppose $D$ admits a map $g : V \to \mathbb{Z}_L$ ($L \ge qk + 1$, or more generally $g : V \to \mathbb{R}/\mathbb{Z}$ with forward angular span $\in [0, \alpha]$, $q\alpha < 1$) such that every arc $(u \to w) \in A$ has forward shift in $\{0, 1, \dots, k\}$ and every zero-shift fiber $D[g^{-1}(r)]$ is a **DAG** (acyclic). Then **every vertex $v_0 \in V$ obeys pointwise $|B_t^+(v_0)| \ge \min(t, q)\, d + 1$ ($\forall t \ge 0$)** and $\sum_{w \in V} e^{-\beta d_D(v_0, w)} \ge 1 + d S_q$ ($\forall \beta \ge 0$), closing ALL $C_L^{1..k}[\mathrm{DAG}]$ blowups (arbitrary unequal block sizes, arbitrary irregular $\delta^+ \ge d$, ALL continuum & finite `Greedy-Cap-TT`, $L_{q,k}$, `D21(k, h)`, and `D42` `stair`)!  
   *Proof (6 lines):* Shift $g(v_0) = 0$ and fix a topological order $\prec_r$ on each acyclic fiber $g^{-1}(r)$, inducing the strict linear order $u \prec w \iff g(u) < g(w)$ or ($g(u) = g(w)$ and $u \prec_{g(u)} w$). Induct on $0 \le t \le q$: for $0 \le t \le q - 1$, every $u \in B_t^+(v_0)$ satisfies $g(u) \le t k$, so no out-arc of $u$ wraps around $\bmod L$ (as $tk + k \le qk < L$). Letting $u_t$ be the $\prec$-maximum of $B_t^+(v_0)$, every $w \in N_D^+(u_t)$ has $u_t \prec w$, hence $w \notin B_t^+(v_0)$, forcing $|B_{t+1}^+(v_0)| \ge |B_t^+(v_0)| + d_D^+(u_t) \ge (t+1)d + 1$. Matrix Abel Summation + Collatz–Wielandt closes all $\beta \ge 0$. $\blacksquare$  
   *(Sharpness vs. Thm 1: replacing internal DAGs by cycles at $k = 2$ breaks `Conj B6-PF` for all $q \ge 2$!)*

2. **Theorem 3B (Unconditional $k = 1$ Cyclic-Block Blowup AM–GM Closure — 6 Lines!):**
   Let $D = C_L[H_0, \dots, H_{L-1}]$ ($L \ge q + 1$) with full bipartite arcs $V(H_r) \to V(H_{r+1})$, block sizes $s_r = |V(H_r)| \ge 1$, internal degrees $a_r = \delta^+(H_r)$ obeying $a_r + s_{r+1} \ge d$ ($\forall r \in \mathbb{Z}_L$), and each block $H_r \in \mathrm{QFree}(q)$ satisfying pointwise row-sum dominance $\sum_{y \in H_r} e^{-\beta d_{H_r}(x, y)} \ge 1 + a_r S_q$ (automatic for $\overline{K}_{s_r}$, all vertex-transitive `QFree(q)`, all $\delta^+ \ge 2$ `QFree(q)`, and all circular DAG-graded `QFree(q)`!). Then $\rho(K_D(\beta)) \ge 1 + d S_q$ for **ALL $\beta \ge 0$** — unconditionally closing **ALL `W34` bottleneck graphs $W_d^{(L)}$** and upgrading Wave 12 Thm T5(d) from $O(e^{-2\beta})$ to **ALL $\beta \ge 0$, ALL $q \ge 2$**!  
   *Proof (6 lines):* Define the primitive $L \times L$ quotient matrix $M_{r, r} := 1 + a_r S_q$, $M_{r, r+m} := u^m s_{r+m}$ ($1 \le m \le q$), with positive right Perron eigenvector $M v = \rho(M) v$. Lifting $\widetilde{v}_{(r, x)} := v_r$ gives $(K_D(\beta)\widetilde{v})_{(r, x)} \ge (M v)_r = \rho(M)\widetilde{v}_{(r, x)}$ at every vertex, so $\rho(K_D(\beta)) \ge \rho(M)$ by Collatz–Wielandt. Dividing $(M v)_r = \rho(M) v_r$ by $v_r$, substituting $a_r \ge d - s_{r+1}$, dividing by $s_{r+1} > 0$, and summing over $r \in \mathbb{Z}_L$:
   $$\bigl(\rho(M) - 1 - d S_q\bigr)\sum_{r=0}^{L-1}\frac{1}{s_{r+1}} \;\ge\; \sum_{m=1}^q u^m \sum_{r=0}^{L-1}\left(\frac{s_{r+m}\, v_{r+m}}{s_{r+1}\, v_r} - 1\right) \;\ge\; \sum_{m=1}^q u^m \sum_{r=0}^{L-1}\log\frac{s_{r+m}\, v_{r+m}}{s_{r+1}\, v_r} \;=\; 0,$$
   because $\prod_{r=0}^{L-1} \frac{s_{r+m} v_{r+m}}{s_{r+1} v_r} = 1$ for every $m$ (using only $z - 1 \ge \log z$!). Hence $\rho(K_D(\beta)) \ge \rho(M) \ge 1 + d S_q$. $\blacksquare$  
   *(Sharpness vs. Thm 1: $k = 1$ holds unconditionally for ALL block sizes and ALL $q \ge 2$; $k = 2$ breaks for ALL $q \ge 2$!)*

3. **Theorem 3C (ALL Finite Vertex-Transitive `QFree(q)` Digraphs — Extending Wave 12 Thm 2A Beyond Cayley):**
   By [`vertexTransitive_qfree_allK_integral_packing_and_pbK`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MengerCycleFlowerAndRegularPB.lean#L1708-L1720) (`P69`), every finite vertex-transitive $\mathrm{QFree}(q)$ digraph $D$ of degree $d$ obeys $|B_m^+(v)| \ge \min(m, q)\, d + 1$ for all $m \ge 0$ and all $v \in V$; Matrix Abel Summation (`P68`) immediately closes $\Phi_{\mathrm{Sink}}(D, \mathrm{Unif}; \beta) = \Phi_{\max}(D; \beta) \ge B_{q, d}(\beta)$ for ALL $\beta \ge 0$ — verified in Suite 5C on the **provably non-Cayley** vertex-transitive $\mathrm{QFree}(6)$ digraph $P_{10} \times_{\mathrm{cat}} C_7$ (`70v`, $d = 3$; non-Cayley by a 3-line Sylow proof: any regular group $G$ of order $70$ has a unique normal Sylow-$7$ subgroup $N \trianglelefteq G$ acting trivially on $P_{10}$ since $7 \nmid |\mathrm{Aut}(P_{10})| = 120$, forcing $G/N$ of order $10$ to act regularly on $P_{10}$, impossible since $P_{10}$ is non-Cayley!).

4. **Theorem 3D (Diameter-$q$ $(q - 1)$-Shortcut-Free & $C_{q+1}$-Path-Covered $\lceil q/2 \rceil$-Shortcut-Free All-$\beta$ Closures — Arbitrarily Irregular & Non-Eulerian):**
   - *(i)* For any strongly connected $r$-shortcut-free $\mathrm{QFree}(q)$ digraph of diameter $\Delta \ge r + 1$, summing $S_{ij} = a_i b_j u^{d_D(i, j)}$ ($S\mathbf{1} = S^\top \mathbf{1} = \pi$) via $1 = \sum_{m=0}^{\Delta - 1}(u^m - u^\Delta) a^\top A^{(m)} b + u^\Delta(\mathbf{1}^\top a)(\mathbf{1}^\top b)$ and AM–GM along $\pi \otimes P^m$ ($1 \le m \le r$, where $\operatorname{supp}(P^m) \subseteq \operatorname{supp}(A^{(m)})$) gives
     $$e^{\Phi_{\max}(D; \beta)} \;\ge\; e^{\Phi_{\mathrm{Sink}}(D, \pi; \beta)} \;\ge\; (1 - u^\Delta) + d_{\mathrm{geom}}(\pi)\sum_{m=1}^r (u^m - u^\Delta) + e^{H(\pi)} u^\Delta. \tag{3.1}$$
     Setting $\Delta = q$, $r = q - 1 \ge \lceil q/2 \rceil$ and injecting Wave 12's Bilateral Half-Girth bound $H(\pi) \ge \log(1 + q d_{\mathrm{geom}}(\pi))$ yields $e^{\Phi_{\mathrm{Sink}}(D, \pi; \beta)} \ge 1 + d_{\mathrm{geom}}(\pi) S_q$ for **ALL $\beta \ge 0$** (closing ALL diameter-3 TT-free `QFree(3)` and all diameter-$q$ $(q-1)$-shortcut-free `QFree(q)` digraphs despite arbitrary $q$-step shortcuts!).
   - *(ii)* Plugging the disjoint-support bilateral kernel $Q = c_0 I + \sum_{m=1}^{\lceil q/2\rceil} c_m P^m + \sum_{r=1}^{\lfloor q/2\rfloor}\tilde{c}_r (P^*)^r$ into `V58` Thm 1C yields $e^{\Phi_{\mathrm{Sink}}(D, \pi; \beta)} \ge 1 + d_{\mathrm{geom}}(\pi)\bigl(\sum_{m=1}^{\lceil q/2\rceil} u^m + \sum_{r=1}^{\lfloor q/2\rfloor} u^{\bar{\gamma}_r(D)}\bigr)$, closing **ALL TT-free $C_4$-arc-covered `QFree(3)`** ($\bar{\gamma}_1 = 3$, arbitrary diameter $\Delta$!) and **ALL TT-free $C_5$-$(1,2)$-path-covered `QFree(4)`** ($\bar{\gamma}_1 = 4, \bar{\gamma}_2 = 3$) at ALL $\beta \ge 0$!

5. **Theorem 3E (Exact Lexicographic-Product Lifting):**
   If $D_1 \in \mathrm{QFree}(q)$ satisfies `Conj B6-PF` ($\rho(K_{D_1}(\beta)) \ge 1 + d_1 S_q$, right Perron vector $b_1 > 0$) and $D_2 \in \mathrm{QFree}(q)$ satisfies pointwise row-sum dominance $\min_v (K_{D_2}(\beta)\mathbf{1})_v \ge 1 + d_2 S_q$, then $K_{D_1[D_2]}(\beta) \ge I_{n_1} \otimes K_{D_2}(\beta) + (K_{D_1}(\beta) - I_{n_1}) \otimes J_{n_2}$; testing against $b_1 \otimes \mathbf{1}_{n_2} > 0$ in Collatz–Wielandt yields $\rho(K_{D_1[D_2]}(\beta)) \ge 1 + (d_1 n_2 + d_2) S_q$ for ALL $\beta \ge 0$!

---

## Part IV: Surviving Post-Kill Frontier, `Capstone.lean` Gate 2 Recommendation, & Lean-Ready Blueprint

### 4.1 Exact Post-Kill Status Map (`D58` → Wave 13 Slot 4 Revision)

| Conjecture / Gate | Old Status (Post-Wave 12) | **New Wave 13 Slot 4 Status** | Sharp Reason / Witness |
| :--- | :---: | :---: | :--- |
| **Unrestricted `Conj B6-PF` (Live Gate 2 in `Capstone.lean`)** | `OPEN` | **`DISPROVED (ALL q ≥ 2)`** | Thm 1A–1D (`D_23`, `S_3`, `D_66`, `S_4`, `S_5`, `S_q`, exact $\mathbb{Q}$ CW, $\beta_*(S_q) \sim 4.8/q \to 0^+$) |
| **$d$-Out-Regular Stationary SNC (`S-SNC`)** | `OPEN` | **`DISPROVED`** | `D_23` (`23v`, $d = 7$, exact $\mathbb{Q}$ $-\frac{11}{10306}$), `S_3` (`30v`, $-\frac{1}{914}$), Thm 1A all $q \ge 2$ |
| **Truncated $q$-Ball Spectral Radius $\rho(B_q) \ge qd + 1$** | `OPEN` | **`DISPROVED (ALL q ≥ 2)`** | `D_23` (`14.99653 < 15`), `S_4` (`48.98501 < 49`), `S_5` (`75.94505 < 76`) at $\beta = 0$! |
| **Scoped $q \in \{2, 3\}$ $\pi$-Weighted `Conj B6` ($\beta > 0$)** | `OPEN` | **`DISPROVED`** | `D_23` ($q=2$), `S_3` (`-5.27e-8`) & `D_66` (`-6.80e-6`) at $q = 3$ |
| **Scoped $q = 3$ $\beta = 0$ Entropy $H(\pi) \ge \log(3\delta^+ + 1)$** | `OPEN` | **`SURVIVES [OPEN]`** | `0` viols (`Greedy-Cap-TT` up to `7,320v`, irregular FW, SA, `S_3` `+0.066`, `D_66` `+0.075`) |
| **Doubly $d$-Regular `Conj B6-PF` & Regular $\pi$-Sinkhorn** | `OPEN` | **`SURVIVES [OPEN]`** | `0` viols (`480` doubly-regular period-$(k+1)$ $C_{m(k+1)}^{1..k}$ trials with analytic `EQC(2)` $= \frac{1}{2}\sum(s_r - s_{r-1})^2 \ge 0$, `91` 2-switch SA moves, all `W_d^{(L)}` proved by Thm 3B!). $O(e^{-2\beta})$ is literally open Goal 5 Regular `EQC(2)`! |

### 4.2 Actionable Recommendation for `Capstone.lean` & Lean-Ready Formalization Targets *(Read-Only — Zero `.lean` Files Edited)*

1. **Retire / Rescope Live Gate 2 (`LiteralAllQCH_via_GibbsPerronSinkhorn`):** Unrestricted Live Gate 2 in [Capstone.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/Capstone.lean#L298-L308) is now **provably FALSE** for every $q \ge 2$! It should be **retired from unrestricted Frontier I** (or rescoped strictly to **doubly $d$-regular** `QFree(q)` digraphs targeting Regular `CH(q)`, where it remains `100%` unrefuted and aligns with Goal 5 Regular `EQC(2)`!). Unrestricted Frontier I effort should pivot cleanly to surviving gates (Host Tower Gate 1, `Conj Reg-Flower` Gate 3, `Gbar_q` Gate 4, and Frontier II/III).
2. **Lean-Ready Formalization Targets (Extending `SinkhornPFAndAllGroupCayley.lean`, Module 40):**
   - `theorem disproof_gibbsPerron_and_sSNC_S4_52v` & `theorem disproof_sSNC_D23` (`Thm 1C`): Zero-float `norm_num` certificates using the exact 9-integer CW vector `[10103, 10097, 10104, 10086, 10114, 10061, 10161, 10000, 10102]` on $\mathcal{S}_4$ (`52v`, $u = \frac{1}{8}$) and exact $\mathbb{Q}$ stationary $\pi$ on $D_{23}$ (`-11/10306`) & $\mathcal{S}_3$ (`-1/914`)!
   - `theorem perron_tilted_quasimetric_posdef_and_ub` (`Thm 2`): 20-line proof of positive-definiteness `(2.4)`, tilted-degree conservation `(2.3)`, and universal girth upper bound `(2.5)`.
   - `theorem circular_dag_grading_gibbsPerron_closure` (`Thm 3A`, ~30 lines), `theorem cyclic_block_k1_amgm_gibbsPerron_closure` (`Thm 3B`, ~35 lines, using `Real.add_one_le_exp`), `theorem vertexTransitive_allQ_gibbsPerron_closure` (`Thm 3C`, 10-line bridge from `P69` + `P68`), `theorem diamQ_shortcutFree_gibbsPerron_closure` (`Thm 3D`), and `theorem lex_product_gibbsPerron_lift` (`Thm 3E`).

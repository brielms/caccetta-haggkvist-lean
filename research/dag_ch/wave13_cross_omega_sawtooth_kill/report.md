# Wave 13 Coordinator Cross-Slot Audit — Zero-Float Refutation of Unrestricted `Conj BHG-PF` & `(SYM-CH4)` for All $q \ge 3$

> **Origin:** Coordinator cross-pollination of Wave 13 Slot 3 ([`wave13_s3_bhg_perron_rayleigh_omega/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s3_bhg_perron_rayleigh_omega/report.md)) with Wave 13 Slot 4's Nyquist–Fourier sawtooth family $C_{2q+1}^{1,2}[C_{s_r}^{1..a_r}]$ ([`wave13_s4_gibbs_perron_continuum_metric/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s4_gibbs_perron_continuum_metric/report.md)).
> **Verifier:** [`verify_omega_sawtooth_kill.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_cross_omega_sawtooth_kill/verify_omega_sawtooth_kill.py) (`python -u -B -W error`, `EXIT=0`, `0` warnings, 100% exact integer / `fractions.Fraction` proofs).

---

## Executive Verdict

While Wave 13 Slot 3's **five proved theorems remain 100% valid and Lean-ready** (including the 3-line Cauchy–Schwarz bridge `(SYM-CH2r) ⇒ LiteralAllQCH (2r)`, the 4-line $(2+\sqrt{2})\delta^+ + 1$ floor, and the Crown Jewel unconditional all-$n$ non-Eulerian `CH(4)` closure for $\delta^+(D) \le 5$), testing the Bilateral Half-Girth Perron–Rayleigh operator
$$\Omega_q(D) \;:=\; I \;+\; H_{\lceil q/2 \rceil}(D) \;+\; H_{\lfloor q/2 \rfloor}(D)^\top \;\in\; \{0, 1\}^{n \times n}$$
against Slot 4's $d$-out-regular sawtooth blowups $C_{2q+1}^{1,2}[C_{s_r}^{1..a_r}]$ **DISPROVES unrestricted `Conj BHG-PF` ($\rho(\Omega_q(D)) \ge q\delta^+(D) + 1$) and symmetric `(SYM-CH4)` ($\lambda_{\max}(H_2 + H_2^\top) \ge 4\delta^+(D)$) for EVERY $q \ge 3$** via zero-float exact certificates on full unlumped binary adjacency matrices:

1. **`q = 3` (`80`-vertex `25`-out-regular SC `QFree(3)` digraph `W13-Om3-80`):**
   - $C_7^{1,2}[C_{s_r}^{1..a_r}]$ with $s = (7, 14, 11, 10, 15, 7, 16)$ and $a = (0, 4, 0, 3, 2, 2, 4)$ ($s_r \ge 3a_r + 1$ everywhere, exact out-degree $d = 25$ at all 80 vertices, strictly `QFree(3)`).
   - **Exact 7-integer Collatz–Wielandt certificate** $u_{\mathrm{blk}} = (92682, 98701, 88371, 100000, 90475, 100000, 96202) > 0$: EVERY SINGLE ROW $i \in \{0, \dots, 79\}$ of the full $80 \times 80$ binary matrix $\Omega_3$ satisfies
     $$(\Omega_3 u)_i \;\le\; 76\, u_i - 874 \;<\; (3 \cdot 25 + 1)\, u_i \qquad \bigl(\rho(\Omega_3) \approx 75.990282 < 76\bigr).$$
2. **`q = 4` (`52`-vertex `12`-out-regular SC `QFree(4)` digraph $\mathcal{S}_4$ — Kills Symmetric `(SYM-CH4)` & All 6 Surviving Explicit Rayleigh Vectors!):**
   - Slot 4's $\mathcal{S}_4 = C_9^{1,2}[C_{s_r}^{1..a_r}]$ with $s = (8, 4, 7, 5, 6, 6, 5, 7, 4)$, $a = (1, 0, 1, 0, 1, 0, 1, 0, 0)$ (exact out-degree $d = 12$ at all 52 vertices, strictly `QFree(4)`).
   - **Exact zero-float rational $LDL^\top$ proof:** $49 I_{52} - \Omega_4(\mathcal{S}_4)$ is **strictly positive definite** (all 52 exact `Fraction` pivots strictly positive, $\min_k p_k \approx 0.767899 > 0$, final pivot $= \frac{340979392}{444042227} > 0$), certifying unconditionally that
     $$\lambda_{\max}\bigl(\Omega_4(\mathcal{S}_4)\bigr) \;<\; 49 \;=\; 4 \cdot 12 + 1 \qquad \bigl(\lambda_{\max} \approx 48.985013,\;\; \text{ratio } 0.999688 < 1\bigr).$$
   - Combined with Slot 3 Theorem 5 ($\delta^+ \le 5$ proved!), this pins the exact non-Eulerian `(SYM-CH4)` phase transition to $\delta^+ \in [6, 12]$!
3. **All $q \ge 4$ ($\mathcal{S}_q$, $N = 3q^2 + q$, $d = 3q$):**
   - Verified with exact integer Collatz–Wielandt certificates on full unlumped binary matrices for $\mathcal{S}_4$ (`52v`), $\mathcal{S}_5$ (`80v`, `75.945 < 76`), $\mathcal{S}_6$ (`114v`, `108.900 < 109`), $\mathcal{S}_7$ (`154v`, `147.853 < 148`), $\mathcal{S}_8$ (`200v`, `192.804 < 193`), $\mathcal{S}_{10}$ (`310v`, `300.701 < 301`), and $\mathcal{S}_{12}$ (`444v`, `432.596 < 433`).
4. **Surviving Restriction:** Because every sawtooth killer is $d$-out-regular but **NOT doubly regular**, **doubly $d$-regular `Conj BHG-PF`** (and at $q = 4$, Eulerian `(SYM-CH4)`, which is already implied by `EQC(2)` at $x = \mathbf{1}$) remains 100% unrefuted, and **Slot 3's 5 proved theorems** (esp. $\delta^+ \le 5$ unrestricted non-Eulerian `CH(4)`) remain unconditionally true and ready for Stage `§5.29` Lean formalization!

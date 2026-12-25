# Wave 14 Slot 2 — Frontier I: All-$d$, All-$q$ Doubly-Regular `CH(q)` Closure

**Targets:** Sion $\mu$-Reweighted $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$, Narrow-Window $\kappa_{\mathrm{strong}}$ Shatter, & Rescoped Doubly-Regular `BHG-PF` / `Unif-Sinkhorn` / `B6-PF`  
**Standalone Verifier:** [verify_s2_doubly_reg_allq.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave14_s2_doubly_reg_taustar_and_spectral/verify_s2_doubly_reg_allq.py) — passes `python -u -B -W error` with **`EXIT=0`**, **`0` warnings**, **`0` violations**, runtime **`49.73s`**.  
**Inputs Grounded:** [cycle2_carbon_frontier3_regular_tower/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle2_carbon_frontier3_regular_tower/report.md) (Blueprints W14-A2/A3 & Carbon A Discoveries 2A/2B), [wave13_s5_regular_kappaminus_jacobi/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s5_regular_kappaminus_jacobi/report.md), [wave13_s3_bhg_perron_rayleigh_omega/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s3_bhg_perron_rayleigh_omega/report.md), [wave13_s4_gibbs_perron_continuum_metric/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s4_gibbs_perron_continuum_metric/report.md).

---

## Executive Summary & Verdict Table

All Day-1 adversarial falsification hunts (Tests **2A**, **A2.2**, and **2B**) returned **`0` violations** across every doubly $d$-regular target, while uncovering two decisive structural insights: (i) on Slot 5's `G_138 = G^(5,1)`, **84.8% of the graph** drops strictly below $\tau^* = d$ (both $Z_0$ and ALL of $B_0$ collapse!), leaving only the spoke vertices of $A_0$ at $\tau^* = \nu = d$ — proving that any global $\tau^*$ proof MUST concentrate Sion's measure $\mu$ on post-cut vertices rather than uniform averaging; and (ii) on the spectral-entropic track, exact double regularity enforces common stationary measure $\pi = \pi^* = \mathrm{Unif}_n$, turning disjoint-shell bilateral entropy into an explicit, Lean-ready engine.

Zero Zeno: every theorem below is **all-$d$, all-$q$, or generic DATG** (zero fixed-degree climbing).

| Component | Target / Conjecture | Verdict | Key Quantitative / Structural Result |
| :--- | :--- | :--- | :--- |
| **Test 2A** | Doubly-Reg $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ & $\max_v \nu(\mathcal{H}_k^-(v)) = d$ | **100% SURVIVED (`0` violations)** | Survives all reversed out-reg killers, `SharedHub`, `G_54..G_138`, & splice rings (`SharedHub`, `W34`, `D54-pad` up to `256v`). `G_138` drops **84.8%** of vertices below $d$, yet $A_0$ spokes hold exact $\tau^* = \nu = 24 = d$. |
| **Test A2.2** | `Conj Reg-Flower` 6-block ring threshold $d^*$ | **CERTIFIED $d^* = 10$** | `D10` has **`0/15`** legal arc additions preserving `QFree(2)` & $\max \kappa^- \le 2$; blocks partial-join $d=9$ rings. |
| **Test 2B** | Doubly-Reg `EQC(2)`, `BHG-PF`, `Unif-Sinkhorn`, `B6-PF` ($q=3..8$) | **100% SURVIVED (`0` violations)** | Survives active $\mathbb{Z}_L$-tensor SA (`s0` cycles, tight `N=66, 91`), `W43` up to `364v` (`BHG=1.000464`, `Sink=+0.000401`, `B6=+2.50e-6`), `BoostDReg-D21`, `PartialSaw`, `Ring[SharedHub]`, & active full-matrix 2-switch SA (`acc=8..19`). |
| **Theorem 1** | Circular DAG-Grading (`Carbon A 2A`) & `Eul D21` impossibility | **PROVED (6 lines + 3 lines)** | Pointwise $|B_t^\pm(v)| \ge td+1 \implies$ closes **`BHG-PF`** & **`B6-PF`** for ALL $q \ge 2, \beta \ge 0$. Proves `Eul D21(m, qm+1)` exceeds degree ceiling $kC$ by $+m/(m+2)$ and can never be doubly regular. |
| **Theorem 2** | Sawtooth SoS (`Carbon A 2B`), Even-$q$ Dual, Schur $k=2$, & **$k=1$ Explicit-$Q$** | **PROVED (All $q$, All $\beta$ at $k=1$)** | Exact $s_r = p_r + q_r$ CRT all-shell SoS; 4-line symmetric dual closes `Unif-Sinkhorn` for ALL even $q$ & $(k+1)\mid(q-1)$ odd $q$; **brand-new 5-line Jensen Explicit-$Q$** closes ALL 4 conjectures for ALL $k=1$ doubly-regular cyclic-block blowups (incl. ALL $W_{d,a}^{(L)}$) for **ALL $q \ge 2$ (even & odd)** & **ALL $\beta \ge 0$**! |
| **Theorem 3** | Far-Set Menger Superadditivity ($\tau^*$ & $\nu$) + Sion $\mu$-Concentration | **PROVED (6 lines, All $k \ge 2$)** | $|F_{k-1}| \ge s \implies \nu_{\mathrm{ext}}(S; D - X) = s$, unifying $k=2$ ($|Y| \ge s$) & all $k \ge 2$; analytically closes $\max \nu = \max \tau^* = d$ on ALL $G_{6d-6}^{(d)}$ & $G^{(k,p)}$ (incl. `G_138`). |
| **Theorem 4** | Narrow-Window Shatter (`Bidirectional CH`, **Unconditional `(EB-θ)`**) | **PROVED (5 lines, All $d \ge 1$)** | Unconditional irregular non-SC $\delta^\pm \ge 3, 4$ `CH(q)`; **brand-new 5-line Eulerian Cut-Flux Quadratic** closes $q=3$ **unconditionally** for ALL $d \ge 1$ at $s \le \frac{1}{\sqrt{5}} d \approx 0.4472 d$ (any strong cut) and $s \le \frac{1+\sqrt{6}}{5} d \approx \mathbf{0.6899 d}$ (any weak cut, beating `V70`'s conditional $0.60 d$!), plus $q=4$ unconditional $s \le (6\sqrt{2}-8)d \approx 0.4853 d$! |
| **Theorem 5** | Disjoint-Shell Superadditivity, **TT-Defect Concavity** ($q \in \{3,4\}$), & $Q_{\mathrm{cap}}^{(2r)}$ | **PROVED (All $d$, Arbitrary TTs)** | Exact TT-defect identity + strict concavity of $\phi_{\mathrm{TT}}(x) = (1+x)\log(1+x)-x\log x$ proves $\log(d/c_{\max}) \ge \phi_{\mathrm{TT}}(\tau_{\mathrm{TT}}) \implies$ `Unif-Sinkhorn` & `BHG-PF` for **BOTH $q=3$ & $q=4$**; universal corollary $c_{\max} \le \frac{2}{3\sqrt{3}} d \approx 0.3849 d$ with arbitrary transitive triangles! |

---

## 1. Day-1 Kill-Test 2A & A2.2: Adversarial Splice Hunt Against $\max_v \tau^*(\mathcal{H}_k^-(v)) = d$ & $\max_v \nu(\mathcal{H}_k^-(v)) = d$

### 1.1 Reversed Out-Regular Killers & The `SharedHub` Core Formula
To attempt driving **every** vertex of a doubly $d$-regular `QFree(k)` digraph strictly below $\tau^*(\mathcal{H}_k^-(v)) < d$, we first tested all known out-regular `QFree(k)` killers reversed into $d_0$-in-regular cores (`GreedyCapTT^rev`, `L_{4,3}^rev`, `OutRegD21^rev`, `S_3^rev`, `S_4^rev`), and constructed a new extremal $d_0$-in-regular core **`SharedHub(k, h, d_0)`**:
- Take a circulant spoke ring $C_g^{1..(d_0 - h)}$ of length $g = k + 1$ ($d_0 = h + 1$) and attach $h$ hubs that all share the **exact same $d_0$ consecutive spokes** as their in-neighborhoods, while each spoke receives arcs from all $h$ hubs plus $d_0 - h$ ring predecessors.
- Every hub drops strictly below $d_0$, matching the exact closed-form ratio
  $$\tau^*(\mathcal{H}_k^-(\mathrm{hub})) = h + \frac{d_0 - h}{k + d_0 - g} = h + \frac{1}{h} < d_0, \qquad \nu(\mathcal{H}_k^-(\mathrm{hub})) = h < d_0,$$
  across all five tested parameter triples ($k = 3..5$, $h = 2..4$), while every spoke vertex remains locked at $\tau^* = \nu = d_0$.

| Core (`d0`-in-regular `QFree(k)`) | $n$ | $d_0$ | $k$ | $\min_v \tau^*$ | $\max_v \tau^*$ | Hub Formula / Exact $\nu$ |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `GreedyCapTT(4,2,4)^rev` | 36 | 8 | 4 | `8.000` | **`8.000`** | 100% of vertices hit $d_0$ |
| `L_{4,3}^rev` | 30 | 6 | 4 | `6.000` | **`6.000`** | 100% of vertices hit $d_0$ |
| `OutRegD21(2,9)^rev` | 36 | 8 | 4 | `8.000` | **`8.000`** | 100% of vertices hit $d_0$ |
| `S_3^rev` | 30 | 9 | 3 | `8.333` | **`9.000`** | $\max = d_0$ |
| `S_4^rev` | 52 | 12 | 4 | `11.250` | **`12.000`** | $\max = d_0$ |
| `SharedHub(k=3, h=2, d0=3, g=4)` | 6 | 3 | 3 | `2.5000` | **`3.000`** | formula `2.5000`, hub $\nu=2$, spoke $\nu=3$ |
| `SharedHub(k=4, h=2, d0=3, g=5)` | 7 | 3 | 4 | `2.5000` | **`3.000`** | formula `2.5000`, hub $\nu=2$, spoke $\nu=3$ |
| `SharedHub(k=5, h=2, d0=3, g=6)` | 8 | 3 | 5 | `2.5000` | **`3.000`** | formula `2.5000`, hub $\nu=2$, spoke $\nu=3$ |
| `SharedHub(k=4, h=3, d0=4, g=5)` | 8 | 4 | 4 | `3.3333` | **`4.000`** | formula `3.3333`, hub $\nu=3$, spoke $\nu=4$ |
| `SharedHub(k=5, h=4, d0=5, g=6)` | 10 | 5 | 5 | `4.2500` | **`5.000`** | formula `4.2500`, hub $\nu=4$, spoke $\nu=5$ |

### 1.2 Block-by-Block Audit of Slot 5's `G^(k,p)` & Adversarial Splice Rings (Exact $\tau^*$ AND Exact Integral $\nu$)
We spliced `SharedHub(k=3,4,5)`, `W34` ($W_3^{(3)}$, $W_4^{(4)}$), and `D54-pad` (padding `D54`'s irregular $\tau^* < d_0$ core to an in-regular block!) into Slot 5's 6-block doubly $d$-regular ring architecture `Z0 -> A0 -> B0 -> Z1 -> A1 -> B1 -> Z0`, and computed BOTH exact $\tau^*(\mathcal{H}_k^-(v))$ (via HiGHS Bellman–Ford LP) and exact integral $\nu(\mathcal{H}_k^-(v))$ (via layered-flow CP-SAT):

| Doubly $d$-Regular `QFree(k)` Ring | $N$ | $d$ | $s$ | $k$ | Block $Z_0$: $\tau^*$ (`# = d`) | Block $A_0$: $\tau^*$ (`# = d`) | Block $B_0$: $\tau^*$ (`# = d`) | Exact $\nu$ `(Z, A, B)` |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `Slot5 G_54` | 54 | 10 | 7 | 2 | `[10.00, 10.00]` (`7/7`) | `[10.00, 10.00]` (`10/10`) | `[10.00, 10.00]` (`10/10`) | `(10, 10, 10)` |
| `Slot5 G_78` | 78 | 14 | 11 | 3 | `[13.00, 13.00]` (`0/11`) | `[14.00, 14.00]` (`14/14`) | `[13.50, 14.00]` (`6/14`) | `(13, 14, 14)` |
| `Slot5 G_120` | 120 | 21 | 18 | 4 | `[19.50, 19.50]` (`0/18`) | `[20.50, 21.00]` (`18/21`) | `[20.50, 21.00]` (`6/21`) | `(19, 21, 21)` |
| **`Slot5 G_138`** | **138** | **24** | **21** | **5** | **`[22.20, 22.20]` (`0/21`)** | **`[23.50, 24.00]` (`21/24`)** | **`[22.50, 23.80]` (`0/24`)** | **`(22, 24, 23)`** |
| `Splice[SharedHub k=3]` | 66 | 12 | 9 | 3 | `[11.00, 11.00]` (`0/9`) | `[11.50, 12.00]` (`8/12`) | `[11.00, 12.00]` (`10/12`) | `(11, 12, 12)` |
| `Splice[SharedHub k=4]` | 120 | 21 | 18 | 4 | `[19.50, 19.50]` (`0/18`) | `[20.50, 21.00]` (`15/21`) | `[19.67, 21.00]` (`12/21`) | `(19, 21, 21)` |
| `Splice[SharedHub k=5]` | 138 | 24 | 21 | 5 | `[22.20, 22.20]` (`0/21`) | `[23.50, 24.00]` (`18/24`) | `[22.50, 24.00]` (`9/24`) | `(22, 24, 24)` |
| `Splice[W34 W_3^(3)]` | 84 | 15 | 12 | 2 | `[15.00, 15.00]` (`12/12`) | `[14.50, 15.00]` (`9/15`) | `[15.00, 15.00]` (`15/15`) | `(15, 15, 15)` |
| `Splice[W34 W_4^(4)]` | 160 | 28 | 24 | 3 | `[26.67, 26.67]` (`0/24`) | `[27.33, 28.00]` (`16/28`) | `[27.50, 28.00]` (`16/28`) | `(26, 28, 28)` |
| `Splice[D54-pad k=2]` | 256 | 45 | 38 | 2 | `[45.00, 45.00]` (`38/38`) | `[45.00, 45.00]` (`45/45`) | `[45.00, 45.00]` (`45/45`) | `(45, 45, 45)` |

> [!IMPORTANT]
> **Critical Discovery (`G_138` 84.8% Collapse):** On `G_138` ($N = 138$, $d = 24$, $k = 5$), EVERY vertex of $Z_0$ drops to $\tau^* = 22.20$ (exact fractional cover: weight $3/5$ on $Z_1$, $1/5$ on $A_1$, $1/5$ on $B_1$, total $21 \cdot \frac{3}{5} + 48 \cdot \frac{1}{5} = 22.2$) AND EVERY vertex of $B_0$ drops to $\tau^* \le 23.80$ ($\nu \le 23$). Only the $21$ spoke vertices of $A_0$ (out of $69$ vertices per half-ring — just **15.2% of the graph**, with uniform mean `23.203 < 24`) preserve $\tau^* = \nu = 24 = d$! Theorem 3 explains *exactly* why $A_0$ is indestructible: **Far-Set Menger Superadditivity** locks $\nu_D(v) \ge s + \nu_{D[A_0]}(v) = 21 + 3 = 24$!

### 1.3 Kill-Test A2.2: Exact 6-Block Ring Threshold $d^* = 10$ & `D10` Rigidity
Can Slot 5's 6-block ring counterexample to `Conj Reg-Flower` ($\max_v \kappa^-(v) < d$ on doubly $d$-regular `QFree(2)`) be pushed down to $d = 9$? **NO — $d^* = 10$ is exact for 6-block rings:**
1. Each half-ring block $A_0$ has size $m = d$ and must contain an induced $d_0$-in-regular `QFree(2)` core $B$ with $\max_v \kappa^-_B(v) < d_0$ ($d_0 = d - s \ge 3$ by `V70` Thm 2D).
2. At $d_0 = 3$, Slot 5's CP-SAT proved $m \ge 10$ (`D10` is the unique minimum-order $3$-in-regular `QFree(2)` digraph with $\max \kappa^- \le 2$, requiring $d = m \ge 10$).
3. At $d_0 = 4, m = 9$, a $4$-in-regular oriented graph on $9$ vertices has $36 = \binom{9}{2}$ arcs, forcing a $4$-regular tournament $T_9$. In $T_9$, for every $v \in V(T_9)$ and any set $W \subseteq V(T_9) \setminus \{v\}$ with $|W| \le 3$, there remains at least one in-neighbor $u \in I(v) \setminus W$; because $v \notin I(u)$, $u$ retains at least $d^-(u) - |W| \ge 4 - 3 = 1$ in-neighbor $w \in V(T_9) \setminus (W \cup \{v\})$, forming a $2$-vertex path $w \to u$ in $\mathcal{H}_2^-(v)$ avoiding $W$. Hence $\kappa^-_{T_9}(v) = 4$ for every vertex $v \in V(T_9)$.
4. Could a *partial-join* $d = 9$ ring add arcs to `D10` while keeping $\max \kappa^- \le 2$? Suite 1D exhaustively tests all $15 = \binom{10}{2} - 30$ missing non-edges of `D10`: **`0/15`** legal arc additions preserve `QFree(2)` and $\max_v \kappa^-(v) \le 2$. Thus `D10` is arc-rigid and $d^* = 10$ is certified for 6-block rings.

---

## 2. Day-1 Kill-Test 2B: Adversarial Spectral-Entropic Hunt (`q = 3..8`)

We hunted for any doubly $d$-regular `QFree(q)` counterexample to **all four** spectral-entropic targets:
- `Regular EQC(2)`: $|H_2(D)| / (2nd) \ge 1$;
- `Doubly-Reg BHG-PF`: $\rho(\Omega_q(D)) / (qd + 1) \ge 1$;
- `Doubly-Reg Unif-Sinkhorn`: $\Phi_{\mathrm{Sink}}(\Omega_q(D), \mathrm{Unif}_n) - \log(qd + 1) \ge 0$;
- `Doubly-Reg B6-PF`: $\min_{\beta \in \{0.1, 0.3, 0.7, 1.5, 3.0, 5.0\}} \big(\log \rho(e^{-\beta d_D}) - B_{q, d}(\beta)\big) \ge 0$.

Using the verified exact quotient Sinkhorn collapse on $\mathbb{Z}_L$-periodic lifts (`diff < 1e-11`), we ran:
1. **Periodic Doubly $d$-Regular Tensor-Lift SA** ($T \in \{0, 1\}^{c \times c \times L}$, $q = 4..8$, including non-DAG $s = 0$ internal cycles and tight $N = 66, d = 12, q = 5$ and $N = 91, d = 14, q = 6$);
2. **High-Degree Non-Circulant Benchmarks:** `W43 sharp/uncross/tiny` up to `364v, d=59, q=6`, `BoostDReg-D21` ($q = 5, 6, 8$), feasible **Partial-Join Doubly-Regular Sawtooths** on $C_{2q+1}^{1,2}$ breaking the period-3 lock ($q = 4, 5, 6$), and `Ring[SharedHub k=5]`;
3. **Active Non-Periodic Full-Matrix 2-Switch SA** ($q = 4..8$, `acc = 8..19` genuine non-periodic moves per run).

**Result: `0` VIOLATIONS across every single family and every single $q = 2..8$.**

| Family / Run | $N$ | $d$ | $q$ | Moves / Notes | `EQC(2)` | `BHG-PF` ratio | `Unif-Sinkhorn` gap | `B6-PF` min gap |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `TensorSA (c=5, L=9)` | 45 | 6 | 4 | `acc=20, s0=4` | — | `1.320000` | `+0.277632` | — |
| `TensorSA (c=5, L=11)` | 55 | 6 | 5 | `acc=23, s0=3` | — | `1.387097` | `+0.327213` | — |
| `TensorSA (c=5, L=13)` | 65 | 7 | 6 | `acc=16, s0=5` | — | `1.325581` | `+0.281851` | — |
| `TensorSA (c=4, L=15)` | 60 | 5 | 7 | `acc=10, s0=1` | — | `1.416667` | `+0.348307` | — |
| `TensorSA (c=4, L=17)` | 68 | 5 | 8 | `acc=19, s0=5` | — | `1.439024` | `+0.363965` | — |
| `TensorSA (c=6, L=11)` tight | 66 | 12 | 5 | `acc=5, s0=5` | — | `1.000000` | `+0.000000` | — |
| `TensorSA (c=7, L=13)` tight | 91 | 14 | 6 | `acc=14, s0=10` | — | `1.000000` | `-0.000000` | — |
| `W43 sharp(2,6,19,3)` | 122 | 25 | 2 | sharp atom | `1.396721` | `1.000000` | `+0.000000` | `+7.8084e-04@5.0` |
| `W43 uncross(3,4,1,4)` | 56 | 18 | 3 | tight non-circ | `1.003968` | `1.002914` | `+0.002264` | `+5.7942e-06@5.0` |
| `W43 uncross(4,5,1,5)` | 135 | 32 | 4 | tight non-circ | `1.001736` | `1.001965` | `+0.001489` | `+4.1518e-06@5.0` |
| `W43 uncross(5,6,1,6)` | 198 | 39 | 5 | tight non-circ | `1.001166` | `1.001030` | `+0.000823` | `+3.2694e-06@5.0` |
| **`W43 uncross(6,7,1,7)`** | **364** | **59** | **6** | **tightest survivor** | **`1.000652`** | **`1.000464`** | **`+0.000401`** | **`+2.4975e-06@5.0`** |
| `W43 tiny(4,1,6,2)` | 92 | 6 | 4 | non-VT | `1.217391` | `1.228037` | `+0.169693` | `+1.1383e-04@5.0` |
| `BoostDReg-D21(2, 5)` | 64 | 9 | 5 | circ-DAG | `1.152778` | `1.189520` | `+0.165291` | `+1.1860e-04@5.0` |
| `BoostDReg-D21(2, 6)` | 76 | 9 | 6 | circ-DAG | `1.152778` | `1.212358` | `+0.187022` | `+1.1860e-04@5.0` |
| `BoostDReg-D21(2, 8)` | 100 | 9 | 8 | circ-DAG | `1.152778` | `1.241547` | `+0.213366` | `+1.1860e-04@5.0` |
| `PartialSaw(q=4)` | 90 | 18 | 4 | non-period-3 | `1.149074` | `1.147253` | `+0.136949` | `+2.1784e-04@5.0` |
| `PartialSaw(q=5)` | 131 | 22 | 5 | non-period-3 | `1.112422` | `1.111544` | `+0.105355` | `+1.9606e-04@5.0` |
| `PartialSaw(q=6)` | 183 | 26 | 6 | non-period-3 | `1.110130` | `1.109503` | `+0.103635` | `+2.2174e-04@5.0` |
| `Ring[SharedHub k=5]` | 138 | 24 | 5 | 6-block ring | `1.054348` | `1.061637` | `+0.053222` | `+1.0236e-04@5.0` |
| `FullSA (q=4)` | 36 | 6 | 4 | `acc=8` | `1.25000` | `1.240000` | `+0.215111` | `+1.3175e-04@5.0` |
| `FullSA (q=5)` | 44 | 6 | 5 | `acc=19` | `1.25000` | `1.290323` | `+0.254892` | `+1.3175e-04@5.0` |
| `FullSA (q=6)` | 52 | 6 | 6 | `acc=16` | `1.25000` | `1.324324` | `+0.280902` | `+1.3175e-04@5.0` |
| `FullSA (q=7)` | 60 | 6 | 7 | `acc=15` | `1.25000` | `1.325581` | `+0.281851` | `+1.3175e-04@5.0` |
| `FullSA (q=8)` | 68 | 6 | 8 | `acc=16` | `1.25000` | `1.326531` | `+0.282567` | `+1.3175e-04@5.0` |

---

## 3. Theorem 1 (Carbon A Discovery 2A): 6-Line Doubly-Regular Circular DAG-Grading Closure & 3-Line `Eul D21` Impossibility

**Definition (Circular DAG-Grading).** A digraph $D = (V, A)$ admits a *$(k, L)$-circular DAG-grading* if there exists $g : V \to \mathbb{Z}_L$ ($L \ge qk + 1$) such that every arc $(u \to v) \in A$ satisfies $g(v) - g(u) \in \{0, 1, \dots, k\} \pmod L$ and every induced fiber $D_r := D[g^{-1}(r)]$ ($r \in \mathbb{Z}_L$) is acyclic. Note $L \ge qk + 1$ automatically implies `QFree(q)`.

### Theorem 1A (3-Line Degree Ceiling & `Eul D21` Impossibility)
*Let $D$ admit a $(k, L)$-circular DAG-grading with fiber sizes $s_r = |g^{-1}(r)| \le C$. Then*
$$\max\big(\delta^+(D),\ \delta^-(D)\big) \le \frac{k}{L}|V| \le k C.$$
*Consequently, the Eulerian killer family $\mathrm{Eul\ D21}(m, qm+1)$ ($m \ge 2$), which has $k = m$, $C = m + 2$, and average degree $d_{\mathrm{avg}} = m(m+2) + \frac{m}{m+2} > kC$, can NEVER be equalized into a doubly $d$-regular digraph on the same circular DAG-grading.*

**Proof (3 lines).**
1. Because each fiber $D_r$ is a finite nonempty DAG (if $s_r > 0$), $D_r$ contains a topological source $u_r^{\mathrm{src}}$ with $d^-_{D_r}(u_r^{\mathrm{src}}) = 0$ and a topological sink $u_r^{\mathrm{snk}}$ with $d^+_{D_r}(u_r^{\mathrm{snk}}) = 0$.
2. Every in-neighbor of $u_r^{\mathrm{src}}$ lies in $\bigcup_{j=1}^k g^{-1}(r - j)$, so $\delta^-(D) \le d^-_D(u_r^{\mathrm{src}}) \le \sum_{j=1}^k s_{r-j}$ for every $r \in \mathbb{Z}_L$ (and symmetrically $\delta^+(D) \le \sum_{j=1}^k s_{r+j}$).
3. Averaging over $r \in \mathbb{Z}_L$ gives $\max(\delta^+(D), \delta^-(D)) \le \frac{1}{L}\sum_{r=0}^{L-1}\sum_{j=1}^k s_{r+j} = \frac{k}{L}|V| \le kC$. For $\mathrm{Eul\ D21}(m, qm+1)$, $kC = m(m+2) < m(m+2) + \frac{m}{m+2} = d_{\mathrm{avg}}$, impossible when $\delta^+ = \delta^- = d_{\mathrm{avg}}$. $\blacksquare$

### Theorem 1B (6-Line Bidirectional Circular DAG-Grading Closure of `BHG-PF` & `B6-PF`)
*Let $D$ be a finite nonempty digraph with $\delta^+(D) \ge d$ and $\delta^-(D) \ge d$ admitting a $(k, L)$-circular DAG-grading with $L \ge qk + 1$ ($q \ge 2$). Then for ALL $v \in V$, ALL $0 \le t \le q$, and ALL $\beta \ge 0$:*
1. **Pointwise Forward & Backward Ball Growth:** $|B_t^+(v)| \ge t d + 1$ and $|B_t^-(v)| \ge t d + 1$.
2. **`Doubly-Reg BHG-PF` (Pointwise Row/Col Dominance):** $(\Omega_q(D)\mathbf{1})_v \ge qd + 1$ and $(\Omega_q(D)^\top \mathbf{1})_v \ge qd + 1$, whence $\rho(\Omega_q(D)) \ge qd + 1$.
3. **`Doubly-Reg B6-PF` (All $\beta \ge 0$):** $(e^{-\beta d_D}\mathbf{1})_v \ge 1 + d\sum_{t=1}^q e^{-\beta t} = \exp(B_{q, d}(\beta))$, whence $\log \rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$.

**Proof (6 lines).**
1. Applying `V69` Theorem 3A (acyclic-fiber circular grading ball growth) to $(D, g)$ with $\delta^+(D) \ge d$ gives $|B_t^+(v)| \ge td + 1$ for every $v \in V$ and $0 \le t \le q$.
2. Reversing every arc yields $D^{\mathrm{rev}}$ with $\delta^+(D^{\mathrm{rev}}) = \delta^-(D) \ge d$ and circular DAG-grading $g^{\mathrm{rev}}(v) := -g(v) \pmod L$ (reversing each acyclic fiber $D_r$ keeps it acyclic, and $g(v) - g(u) \in \{0..k\} \iff g^{\mathrm{rev}}(u) - g^{\mathrm{rev}}(v) \in \{0..k\}$). Applying `V69` Thm 3A to $(D^{\mathrm{rev}}, g^{\mathrm{rev}})$ yields $|B_t^-(v)| = |B_t^+(v; D^{\mathrm{rev}})| \ge td + 1$ for all $0 \le t \le q$.
3. Set $r_{\mathrm{fwd}} := \lceil q/2 \rceil$ and $r_{\mathrm{bwd}} := \lfloor q/2 \rfloor$ ($r_{\mathrm{fwd}} + r_{\mathrm{bwd}} = q$). Since $D$ is `QFree(q)`, $(B_{r_{\mathrm{fwd}}}^+(v) \setminus \{v\}) \cap (B_{r_{\mathrm{bwd}}}^-(v) \setminus \{v\}) = \emptyset$ (any common vertex $w \ne v$ yields a closed directed walk through $v$ and $w$ of length $\le r_{\mathrm{fwd}} + r_{\mathrm{bwd}} = q$, hence a directed cycle of length $\le q$).
4. Therefore $(\Omega_q(D)\mathbf{1})_v = 1 + (|B_{r_{\mathrm{fwd}}}^+(v)| - 1) + (|B_{r_{\mathrm{bwd}}}^-(v)| - 1) \ge 1 + r_{\mathrm{fwd}} d + r_{\mathrm{bwd}} d = qd + 1$ (and symmetrically $(\Omega_q(D)^\top \mathbf{1})_v \ge qd + 1$). By Collatz–Wielandt, $\rho(\Omega_q(D)) \ge \min_v (\Omega_q(D)\mathbf{1})_v \ge qd + 1$.
5. For any $\beta \ge 0$, set $u := e^{-\beta} \in (0, 1]$, $N_t^+(v) := |B_t^+(v)|$ ($N_{-1}^+ := 0$). By Abel summation (summation by parts):
   $$(e^{-\beta d_D}\mathbf{1})_v \ge \sum_{t=0}^q \big(N_t^+(v) - N_{t-1}^+(v)\big) u^t = N_q^+(v) u^q + (1 - u)\sum_{t=0}^{q-1} N_t^+(v) u^t.$$
6. Since $1 - u \ge 0$ and $N_t^+(v) \ge td + 1$ termwise, $(e^{-\beta d_D}\mathbf{1})_v \ge (qd + 1) u^q + (1 - u)\sum_{t=0}^{q-1} (td + 1) u^t = 1 + d\sum_{t=1}^q u^t = \exp(B_{q,d}(\beta))$. By Collatz–Wielandt, $\log\rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$. $\blacksquare$

> [!NOTE]
> **Precision Remark (Why Theorem 1 Claims `BHG-PF` + `B6-PF` Without Overclaiming General `Unif-Sinkhorn`):** Pointwise $M\mathbf{1} \ge R\mathbf{1}$ and $M^\top\mathbf{1} \ge R\mathbf{1}$ does *not* automatically imply $\Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_n) \ge \log R$ for arbitrary $0\text{-}1$ matrices! Counterexample: let $M = I_n$ plus row $0$ and column $0$ all ones (so every row and column sum is $\ge 2$). Any doubly-stochastic $Q$ supported on $M$ satisfies $\sum_{i=1}^{n-1} Q_{i0} = 1 - Q_{00} \le 1$, so its average row entropy is $\le \frac{\log n}{n} + \frac{n-1}{n} h_2(\frac{1}{n-1}) \to 0 < \log 2$ as $n \to \infty$. Theorems 2 and 5 close `Unif-Sinkhorn` directly via explicit dual/primal certificates.

Suite 3 certifies both Theorem 1A (exact `Fraction` ceiling violation for $m = 2..6$) and Theorem 1B (pointwise $|B_t^\pm| \ge td+1$, $\Omega_q\mathbf{1} \ge qd+1$, and `B6-PF` across `SkewDAG` $q=3,5,7$ and `BoostDReg-D21` $q=4,6$).

---

## 4. Theorem 2 (Upgraded Carbon A Discovery 2B): All-Shell Sawtooth SoS, Symmetric Dual Closure, Schur $k=2$, & Brand-New 5-Line Jensen Explicit-$Q$ Closure for ALL $k=1$ Cyclic-Block Blowups

Consider any doubly $d$-regular `QFree(q)` cyclic-circulant blowup $D = C_L^{1..k}[C_{s_0}^{1..a_0}, \dots, C_{s_{L-1}}^{1..a_{L-1}}]$ with $L \ge qk + 1$, $a_r \ge 0$, and $s_r \ge q a_r + 1$ whenever $a_r > 0$. Let $A^{(m)}$ ($1 \le m \le q$) denote the $0\text{-}1$ adjacency matrix of the $m$-th distance shell $\{d_D(x, y) = m\}$.

### Theorem 2A (Exact Period-$(k+1)$ + Period-$k$ Decomposition & All-Shell Sum-of-Squares Positivity)
*Double $d$-regularity forces a unique orthogonal decomposition $s_r = p_r + q_r$ on $\mathbb{Z}_L$ with $p_{r + (k+1)} = p_r$, $q_{r + k} = q_r$, and $\sum_{r=0}^{L-1} q_r = 0$ (in particular, whenever $\gcd(L, k) = 1$ — including tight girth $L = qk + 1$ — we have $q_r \equiv 0$ and $s_r = p_r$ is strictly $(k+1)$-periodic!). For EVERY shell $1 \le m \le q$ and EVERY fiber $r \in \mathbb{Z}_L$:*
$$|N_m^+(r)| = d + p_r - p_{r - (m-1)}, \qquad \mathbb{E}_{x \sim \mathrm{Unif}_N}\!\big[|N_m^+(x)|\big] = d + \frac{1}{2N}\sum_{r=0}^{L-1}\big(p_r - p_{r - (m-1)}\big)^2 \ge d.$$

**Proof.**
1. Double $d$-regularity gives $a_r + \sum_{j=1}^k s_{r+j} = d = a_r + \sum_{j=1}^k s_{r-j}$, hence $\big(\sum_{j=1}^k S^j - \sum_{j=1}^k S^{-j}\big)s = 0$ where $(Sf)_r = f_{r+1}$. Factoring:
   $$\sum_{j=1}^k S^j - \sum_{j=1}^k S^{-j} = S^{-k}\,\frac{(S^k - 1)(S^{k+1} - 1)}{S - 1}.$$
   A Fourier mode $\omega^t$ ($\omega = e^{2\pi i / L}$) lies in the kernel iff $kt \equiv 0 \pmod L$ or $(k+1)t \equiv 0 \pmod L$. Because $\gcd(k, k+1) = 1$, the nonzero period-$k$ modes and period-$(k+1)$ modes are **disjoint** (orthogonal in $\ell^2(\mathbb{Z}_L)$). Absorbing $t = 0$ into $p_r$ yields $s_r = p_r + q_r$ with $p_{r+k+1} = p_r$, $q_{r+k} = q_r$, and $\sum_r q_r = 0$.
2. Since $q_r$ has period $k$ and mean $0$, $\sum_{j=1}^k q_{r + c + j} = 0$ for every shift $c$. Writing $P := \sum_{u=0}^k p_u$, we have $\sum_{j=1}^k p_{r+j} = P - p_r$, so $a_r = d - (P - p_r)$. Since $(m-1)k \equiv -(m-1) \pmod{k+1}$ and $L \ge qk + 1$, the $m$-th shell from fiber $r$ reaches $a_r$ new vertices in $V_r$ plus all of $V_{r+(m-1)k+1}, \dots, V_{r+mk}$:
   $$|N_m^+(r)| = a_r + \sum_{j=1}^k \big(p_{r+(m-1)k+j} + q_{r+(m-1)k+j}\big) = \big(d - P + p_r\big) + \big(P - p_{r - (m-1)}\big) = d + p_r - p_{r-(m-1)}.$$
3. By Fourier orthogonality of $q$ and every shift $S^{-(m-1)} p$, $\sum_{r=0}^{L-1} q_r (p_r - p_{r-(m-1)}) = 0$. Hence
   $$\frac{1}{N}\sum_{r=0}^{L-1} s_r |N_m^+(r)| = d + \frac{1}{N}\sum_{r=0}^{L-1} p_r\big(p_r - p_{r-(m-1)}\big) = d + \frac{1}{2N}\sum_{r=0}^{L-1}\big(p_r - p_{r-(m-1)}\big)^2 \ge d. \qquad \blacksquare$$

### Theorem 2B (4-Line Symmetric Dual `Unif-Sinkhorn` Closure & Exact $k=2$ Schur Shell Theorem)
*Let $D = C_L^{1..k}[C_{s_r}^{1..a_r}]$ be any pure period-$(k+1)$ doubly $d$-regular `QFree(q)` blowup ($s_r = p_r$, automatic at tight girth $L = qk+1$ or whenever $\gcd(L, k) = 1$).*
1. **Symmetric Dual Closure (4 lines):** *For ANY symmetric shell combination $M = c_0 I + \sum_{m=1}^q c_m (A^{(m)} + (A^{(m)})^\top)$ ($c_m \ge 0$),*
   $$\exp\!\big(\Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_N)\big) \ge c_0 + 2d \sum_{m=1}^q c_m.$$
   *In particular:*
   - *$\Phi_{\mathrm{Sink}}(\Omega_q, \mathrm{Unif}_N) \ge \log(qd+1)$ and `Doubly-Reg BHG-PF` hold for **ALL even $q = 2r$** AND for **ALL odd $q = 2r+1$ with $(k+1) \mid 2r$**!*
   - *Symmetrized Gibbs $\Phi_{\mathrm{Sink}}\!\big(\frac{1}{2}(K(\beta) + K(\beta)^\top), \mathrm{Unif}_N\big) \ge B_{q, d}(\beta)$ holds for **ALL $q \ge 2$ and ALL $\beta \ge 0$**!*
2. **$k = 2$ Exact Schur Shell Theorem:** *For $k = 2$ (period $M = 3$, parameters $p_0, p_1, p_2$ with $\Sigma = p_0 + p_1 + p_2$), EVERY individual shell $1 \le m \le q$ satisfies $\rho(A^{(m)}) \ge d$ via Schur's cubic inequality $p_0 p_1 p_2 + (2p_0 - \Sigma)(2p_1 - \Sigma)(2p_2 - \Sigma) \ge 0$.*

**Proof (4 lines for 2B.1).**
1. By Gurvits–Sinkhorn duality, $\exp(\Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_N)) = \inf_{\prod_x \alpha_x = \prod_y \beta_y = 1} \frac{1}{N} \alpha^\top M \beta$. Because $D$ is invariant under cyclic fiber automorphisms and the fiber shift $r \mapsto r + (k+1)$, and $M$ (or its $(k+1)$-quotient edge-count matrix $E_{ab}^{(\Omega_q)}$ when $q = 2r+1$ and $(k+1) \mid 2r$, since $b \not\equiv a - r \iff a \not\equiv b - r \pmod{k+1}$) is **symmetric**, the unique minimizer satisfies $\alpha^* = \beta^*$, is constant on each fiber ($\alpha^*_x = \bar{\alpha}_r$), and is $(k+1)$-periodic!
2. Set $u_r := p_r \bar{\alpha}_r$ and $U := \sum_{c=0}^k u_c$. Because $u$ is $(k+1)$-periodic, $\sum_{j=1}^k u_{r + (m-1)k + j} = U - u_{r-(m-1)}$, so subtracting shell $1$ from shell $m$:
   $$(\alpha^*)^\top A^{(m)} \alpha^* - (\alpha^*)^\top A^{(1)} \alpha^* = \sum_{r=0}^{L-1} u_r \big(u_r - u_{r-(m-1)}\big) = \frac{1}{2}\sum_{r=0}^{L-1}\big(u_r - u_{r-(m-1)}\big)^2 \ge 0.$$
3. Since $A^{(1)}$ is doubly $d$-regular, weighted AM–GM gives $\frac{1}{Nd}(\alpha^*)^\top A^{(1)} \alpha^* \ge \big(\prod_{x \in V} (\alpha^*_x)^{2d}\big)^{1/(Nd)} = 1$, i.e. $(\alpha^*)^\top A^{(1)} \alpha^* \ge Nd$.
4. Thus $(\alpha^*)^\top A^{(m)} \alpha^* = (\alpha^*)^\top (A^{(m)})^\top \alpha^* \ge Nd$ for every $m$ (and $(\alpha^*)^\top I \alpha^* \ge N$ by AM–GM), so $\frac{1}{N}(\alpha^*)^\top M \alpha^* \ge c_0 + 2d\sum_{m=1}^q c_m$. $\blacksquare$

*(Proof of 2B.2, 3 lines:)* For $k = 2$ ($M = 3$, $a_i = d - \Sigma + p_i$), the $3 \times 3$ quotient matrix $\hat{A}^{(m)}$ for $m \equiv 2 \pmod 3$ has diagonal entries $a_i + p_i = d - \Sigma + 2p_i$ and cyclic off-diagonal entries $\hat{A}^{(m)}_{i, i+1 \bmod 3} = p_{i+1}$ (for $m \equiv 0 \pmod 3$, $\hat{A}^{(m)}_{i, i-1 \bmod 3} = p_{i-1}$). Evaluating $P(\lambda) = \det(\lambda I - \hat{A}^{(m)})$ at $\lambda = d$ gives identically
$$P(d) = (\Sigma - 2p_0)(\Sigma - 2p_1)(\Sigma - 2p_2) - p_0 p_1 p_2 = -\Big[p_0 p_1 p_2 + (2p_0 - \Sigma)(2p_1 - \Sigma)(2p_2 - \Sigma)\Big].$$
Assume WLOG $p_0 \ge p_1 \ge p_2 \ge 0$: if $2p_0 > \Sigma$, then $2p_1 - \Sigma \le 0$ and $2p_2 - \Sigma \le 0$, so both terms in brackets are $\ge 0$; if $2p_0 \le \Sigma$, setting $x = \Sigma - 2p_0, y = \Sigma - 2p_1, z = \Sigma - 2p_2 \ge 0$ gives $p_0 = \frac{y+z}{2}, p_1 = \frac{z+x}{2}, p_2 = \frac{x+y}{2}$, whence the bracket equals $\frac{1}{8}(x+y)(y+z)(z+x) - xyz \ge 0$ by AM–GM! Thus $P(d) \le 0$ while $P(\lambda) \to +\infty$ as $\lambda \to +\infty$, proving $\rho(A^{(m)}) \ge d$ for EVERY shell $1 \le m \le q$. (Verified in exact `Fraction` in Suite 4B.) $\blacksquare$

### Theorem 2C (Brand-New 5-Line Jensen Explicit-$Q$ Closure for ALL $k = 1$ Doubly-Regular Cyclic-Block Blowups — ALL $q \ge 2$ EVEN & ODD, ALL $\beta \ge 0$!)
*Let $D = C_L[H_0, \dots, H_{L-1}]$ ($L \ge q + 1$) be ANY doubly $d$-regular `QFree(q)` cyclic-block blowup ($k = 1$, complete joins $V_r \to V_{r+1}$, internal blocks $H_r = C_{s_r}^{1..a_r}$ — or ANY doubly $a_r$-regular `QFree(q)` block $H_r$ whose internal distance shells $1..q$ are doubly $a_r$-regular, which is automatic for all $H_r$ when $a_r \in \{0, 1\}$, covering **ALL generalized `W34` graphs $W_{d,a}^{(L)}$**!). Then there exists an **EXPLICIT closed-form doubly-stochastic matrix $Q$** proving ALL FOUR conjectures simultaneously for **ALL $q \ge 2$ (both even AND odd)** and **ALL $\beta \ge 0$**:*
1. $\Phi_{\mathrm{Sink}}(\Omega_q(D), \mathrm{Unif}_N) \ge \log(qd + 1)$ and $\rho(\Omega_q(D)) \ge qd + 1$;
2. $\Phi_{\mathrm{Sink}}(e^{-\beta d_D}, \mathrm{Unif}_N) \ge B_{q, d}(\beta)$ and $\log \rho(e^{-\beta d_D}) \ge B_{q, d}(\beta)$.

**Proof (5 lines — Lean-ready!).**
1. Double $d$-regularity forces $a_r + s_{r+1} = d = a_r + s_{r-1} \implies s_{r+1} = s_{r-1}$ ($\forall r \in \mathbb{Z}_L$). If $L$ is odd, $s_r$ is constant and every shell $A^{(m)}$ is doubly $d$-regular (trivial). If $L$ is even, $s_r$ alternates $(p_0, p_1, p_0, p_1, \dots)$ with $a_i = p_i - \gamma \ge 0$ where $\gamma := p_0 + p_1 - d$, so $p_0, p_1 \ge \gamma$ and $d = p_0 + p_1 - \gamma$.
2. Every **odd shell** $A^{(2j+1)}$ ($1 \le 2j+1 \le q$) is exact doubly $d$-regular (internal degree $a_r$ plus complete join to $V_{r+2j+1}$ of size $s_{r+1}$), so $Q^{(2j+1)} := \frac{1}{d} A^{(2j+1)}$ is doubly stochastic with $H_{\mathrm{Unif}}(Q^{(2j+1)}) = \log d$.
3. Every **even shell** $A^{(2j)}$ ($2 \le 2j \le q$) decouples into two parity components: on even fibers ($r$ even, fraction $\frac{p_0}{p_0+p_1}$ of $V$), $A^{(2j)}$ is exact doubly $(a_0 + p_0)$-regular with $a_0 + p_0 = 2p_0 - \gamma$; on odd fibers ($r$ odd, fraction $\frac{p_1}{p_0+p_1}$ of $V$), $A^{(2j)}$ is exact doubly $(a_1 + p_1)$-regular with $a_1 + p_1 = 2p_1 - \gamma$.
4. Defining the explicit doubly-stochastic matrix $Q^{(2j)}$ on $A^{(2j)}$ with uniform weight $\frac{1}{2p_0 - \gamma}$ on even-fiber arcs and $\frac{1}{2p_1 - \gamma}$ on odd-fiber arcs yields exact uniform entropy
   $$H_{\mathrm{Unif}}\!\big(Q^{(2j)}\big) = \frac{p_0 \log(2p_0 - \gamma) + p_1 \log(2p_1 - \gamma)}{p_0 + p_1}.$$
5. On $[\gamma, \infty)$, $f(t) := t \log(2t - \gamma)$ is **convex**: $f''(t) = \frac{4(t - \gamma)}{(2t - \gamma)^2} \ge 0$. By Jensen's inequality,
   $$\frac{f(p_0) + f(p_1)}{2} \ge f\!\left(\frac{p_0 + p_1}{2}\right) = \frac{p_0 + p_1}{2}\log(p_0 + p_1 - \gamma) = \frac{p_0 + p_1}{2}\log d \implies H_{\mathrm{Unif}}\!\big(Q^{(2j)}\big) \ge \log d.$$
   Combining $I$ with $\{Q^{(m)}, (Q^{(m)})^\top\}$ via disjoint-support convex mixture (Theorem 5A) produces explicit doubly-stochastic certificates for both $\Omega_q(D)$ and $e^{-\beta d_D}$ across ALL $q \ge 2$ and ALL $\beta \ge 0$. $\blacksquare$

Suite 4 verifies Theorem 2A (exact `Fraction` SoS across pure & mixed modes), Theorem 2B (Schur exact `Fraction` & Sinkhorn), and Theorem 2C (explicit $Q$ on $q = 3..12$, e.g. $W_{61,1}^{(13)}$ at $q=12$: $\exp(H_{\mathrm{even}}) = 61.000067 \ge 61$, $\exp(H_{\Omega}) = 733.000404 \ge 733$, $\min_\beta \text{B6 gap} = +3.99\times 10^{-8}$).

---

## 5. Theorems 3 & 4 (Combinatorial Gate 3 Closure Push): Far-Set Menger Superadditivity, Sion $\mu$-Concentration, & Unconditional Narrow-Window Shatter

### Theorem 3A (6-Line Far-Set Menger Superadditivity for BOTH $\nu$ and $\tau^*$ — ALL $k \ge 2$, ALL $s \ge 1$)
*Let $D = (V, A)$ be an $s$-strongly-connected digraph ($\kappa_{\mathrm{strong}}(D) \ge s \ge 1$) with a strong cut $S$ ($|S| = s$) splitting $V = X \sqcup S \sqcup Y$ ($X, Y \ne \emptyset$, $e_D(Y, X) = 0$). Define the **$(k-1)$-far set** in $Y$:*
$$F_{k-1} := \big\{y \in Y : \operatorname{dist}_{D - X}(y, S) \ge k - 1\big\}.$$
1. **Universal Upper Bound ($\forall v \in X$):** $\tau^*_D(\mathcal{H}_k^-(v)) \le s + \tau^*_{D[X]}(\mathcal{H}_k^-(v))$.
2. **Far-Set Menger Superadditivity (Both $\nu$ and $\tau^*$):** *Whenever $|F_{k-1}| \ge s$, there exist $s$ pairwise vertex-disjoint directed $k$-vertex paths $P_1, \dots, P_s$ in $D - X$ whose terminal vertices are the $s$ distinct vertices of $S$ ($\nu_{\mathrm{ext}}(S; D - X) = s$). Consequently, for EVERY $v \in X$:*
   $$\nu_D(\mathcal{H}_k^-(v)) \ge |I_D(v) \cap S| + \nu_{D[X]}(\mathcal{H}_k^-(v)), \qquad \tau^*_D(\mathcal{H}_k^-(v)) \ge |I_D(v) \cap S| + \tau^*_{D[X]}(\mathcal{H}_k^-(v)).$$

**Proof (6 lines).**
*(Upper bound:)* Extend an optimal fractional transversal $w_X$ of $\mathcal{H}_k^-(v)$ in $D[X]$ to $V$ by setting $w(z) = 1$ for all $z \in S$ and $w(y) = 0$ for all $y \in Y$. Any $k$-vertex directed path $P$ ending at $u_1 \in I_D(v)$ either stays entirely in $X$ (covered to $\ge 1$ by $w_X$) or visits $S$ (since $e_D(Y, X) = 0$ and $u_1 \in X \cup S$, no path can enter $X$ from $Y$ without crossing $S$, so $P$ is covered to $\ge 1$ by $w|_S \equiv 1$). Thus $\tau^*_D(\mathcal{H}_k^-(v)) \le s + \tau^*_{D[X]}(\mathcal{H}_k^-(v))$.  
*(Superadditivity, 6 lines:)*
1. Since $F_{k-1} \subseteq Y$ and $Y \cap S = \emptyset$, $F_{k-1}$ and $S$ are disjoint in $D - X$.
2. Let $T \subseteq V(D - X)$ be any vertex set hitting every directed path from $F_{k-1}$ to $S$ in $D - X$. Suppose for contradiction $|T| < s$.
3. Because $|F_{k-1}| \ge s > |T|$, pick $y \in F_{k-1} \setminus T$; because $X \ne \emptyset$ and $T \cap X = \emptyset$, pick $x \in X$.
4. Since $\kappa_{\mathrm{strong}}(D) \ge s > |T|$, $D - T$ is strongly connected, so there exists a directed path $Q$ from $y$ to $x$ in $D - T$.
5. Because $y \in Y$, $x \in X$, and $e_D(Y, X) = 0$, $Q$ must visit $S$ before entering $X$. Its prefix from $y$ to the first vertex $z \in S$ lies in $(D - X) - T$ and connects $F_{k-1}$ to $S$, contradicting the choice of $T$.
6. Thus every $(F_{k-1}, S)$-separator in $D - X$ has size $\ge s$. By **Menger's Theorem (set-to-set vertex version)** in $D - X$, there exist $s$ pairwise vertex-disjoint directed paths $Q_1, \dots, Q_s$ from $F_{k-1}$ to $S$ in $D - X$, truncated at their first hits $\{z_1, \dots, z_s\} = S$. Since each $Q_i$ starts in $F_{k-1}$ ($\operatorname{dist}_{D-X}(\cdot, S) \ge k-1$), each $Q_i$ has $\ge k$ vertices; taking its terminal $k$-vertex suffix $P_i \subseteq V(D - X)$ gives $s$ pairwise vertex-disjoint $k$-vertex paths in $D - X$ ending at all $s$ vertices of $S$. For any $v \in X$, the $|I_D(v) \cap S|$ paths ending in $I_D(v) \cap S$ are completely vertex-disjoint from $X$, so they combine additively with ANY packing in $D[X]$ (giving $\nu_D \ge |I_D(v)\cap S| + \nu_{D[X]}$) and force $\sum_{u \in V(D-X)} w(u) \ge |I_D(v) \cap S|$ for every fractional transversal $w$ of $\mathcal{H}_k^-(v)$ (giving $\tau^*_D \ge |I_D(v)\cap S| + \tau^*_{D[X]}$). $\blacksquare$

### Corollary 3B (Immediate All-$k$, All-$d$ Consequences & Sion $\mu$-Concentration)
1. **Unification of $k = 2$ and Single-Far-Vertex:** At $k = 2$, $F_1 = Y$, so $|F_1| \ge s \iff |Y| \ge s$. At any $k \ge 2$, if $\exists y_0 \in Y$ with $\operatorname{dist}_{D-X}(y_0, S) \ge k$ and $d^+(y_0) \ge s$ (automatic when $\delta^+(D) \ge d \ge s$), then $N_D^+(y_0) \subseteq F_{k-1}$ immediately gives $|F_{k-1}| \ge s$!
2. **Analytical Closure of ALL Slot 5 `Reg-Flower` Killers ($G_{6d-6}^{(d)}$ $\forall d \ge 10$, $G^{(k,p)}$ $\forall k \ge 2, p \ge 1$):** Any `QFree(k)` cyclic block ring `Z0 -> A0 -> B0 -> ... -> Z0` has $L_{\mathrm{blk}} \ge k + 1$ blocks (otherwise the ring cycle has length $\le k$), so setting $S = Z_0, X = A_0$ puts $\operatorname{dist}_{D-A_0}(B_0, Z_0) = L_{\mathrm{blk}} - 2 \ge k - 1$, hence $B_0 \subseteq F_{k-1}$ and $|F_{k-1}| \ge |B_0| = d > s$! Since $I_D(v) \cap Z_0 = Z_0$ for all $v \in A_0$ and the induced core $D[A_0]$ has spoke vertices at $\nu_{D[A_0]}(v) = d - s = d_0$, Theorem 3A proves analytically $\max_v \nu(\mathcal{H}_k^-(v)) = \max_v \tau^*(\mathcal{H}_k^-(v)) = d$ for the ENTIRE infinite family (including `G_138`, where `|F_4| = 24 >= 21`, `nu_ext = 21`, `nu_loc = 3 -> nu_glob = 24`!).
3. **All-$d$ `QFree(2)` Cut-Top Closure:** Whenever a doubly $d$-regular `QFree(2)` digraph has an $s$-strong-cut with $|Y| \ge s$ and $I_D(v) \cap S = S$ for vertices of $X$ with $\delta^-(D[X]) = d - s \le 4$, combining `V61` Thm 3C ($\max_{v \in X} \nu_{D[X]} \ge d - s$) with Theorem 3A yields $\max_v \nu(\mathcal{H}_2^-(v)) = \max_v \tau^*(\mathcal{H}_2^-(v)) = d$.
4. **Sion $\mu$-Reweighted Multi-Root Bellman–Ford Duality:** By Sion's Minimax Theorem on the compact simplex $\Delta_V$ and the convex polytope $\mathcal{W}_{\mathrm{BF}}$ of root-indexed Bellman–Ford covers $\{w_v\}_{v \in V}$:
   $$\max_{v \in V} \tau^*(\mathcal{H}_k^-(v)) = \max_{\mu \in \Delta_V}\ \min_{\{w_v\} \in \mathcal{W}_{\mathrm{BF}}}\ \sum_{v \in V} \mu_v \sum_{u \in V} w_v(u).$$
   Suite 5A demonstrates quantitatively why non-uniform $\mu$ is mandatory: on `G_78`, `G_120`, `G_138`, `Ring[SharedHub k=4]`, uniform $\mu = \mathrm{Unif}_N$ fails (`13.615 < 14`, `20.400 < 21`, `23.203 < 24`, `20.342 < 21`), whereas concentrating $\mu \in \Delta(X)$ onto the post-cut set $X$ achieves exact $d$ on every case via Theorem 3A!

---

### Theorem 4 (Unconditional Shattering of `V70`'s Narrow Window — ALL $d \ge 1$, ALL $q \ge 2$)

Recall `V70` Theorem 3C left the narrow window $\frac{qd+1}{2q-1} < \kappa_{\mathrm{strong}}(D) \le d - 3$ (conditional on `CH(q)` for smaller degrees). We shatter this window **unconditionally** in three steps:

#### Theorem 4A (6-Line 100% Unconditional Irregular Non-SC Bidirectional `CH(q)` for $r \in \{1, 2, 3, 4\}$, ALL $q \ge 2$)
*For EVERY $q \ge 2$ and EVERY $r \in \{1, 2, 3, 4\}$, EVERY finite nonempty `QFree(q)` digraph $H$ with $\delta^+(H) \ge r$ and $\delta^-(H) \ge r$ (zero regularity, zero strong connectivity!) satisfies $|V(H)| \ge rq + 1$.*

**Proof (6 lines, 100% unconditional!).**
1. The cases $r \in \{1, 2\}$ hold unconditionally even under $\delta^+ \ge r$ alone (Caccetta–Häggkvist 1978 / `V61` for $r = 2$: $\delta^\pm \ge 2 \implies |V| \ge 2q + 1$).
2. Let $r \in \{3, 4\}$. If $H$ is **not strongly connected**, pick a source SCC $C_{\mathrm{src}}$ and a sink SCC $C_{\mathrm{snk}}$ ($C_{\mathrm{src}} \cap C_{\mathrm{snk}} = \emptyset$). Since $\delta^-(C_{\mathrm{src}}) \ge r \ge 2$ and $\delta^+(C_{\mathrm{snk}}) \ge r \ge 2$, the unconditional $r = 2$ bound yields $|V(H)| \ge |C_{\mathrm{src}}| + |C_{\mathrm{snk}}| \ge 2(2q + 1) = 4q + 2 > rq + 1$.
3. Now assume $H$ is strongly connected. If $\kappa_{\mathrm{strong}}(H) \ge r - 2$, then `V70` Theorem 2D (which holds for arbitrary irregular digraphs with $\delta^+, \delta^- \ge r$ and $\kappa_{\mathrm{strong}} \ge r - 2$) immediately yields $|V(H)| \ge rq + 1$.
4. This already finishes $r = 3$ (since strongly connected $\implies \kappa_{\mathrm{strong}} \ge 1 = 3 - 2$).
5. For $r = 4$, the sole remaining case is $\kappa_{\mathrm{strong}}(H) = 1$: pick a strong $1$-cut $\{z\}$ splitting $H - \{z\} = X \sqcup Y$ with $X, Y \ne \emptyset$ and $e_H(Y, X) = 0$.
6. Then $\delta^-(H[X]) \ge 4 - 1 = 3 \ge 2$ and $\delta^+(H[Y]) \ge 4 - 1 = 3 \ge 2$, so the unconditional $r = 2$ bound gives $|V(H)| = |X| + |Y| + 1 \ge 2(2q + 1) + 1 = 4q + 3 > 4q + 1$. $\blacksquare$

*(Immediate Corollary 4B — Multi-SCC Condensation & Weak-Cut Tree Shatter:* If a strong $s$-cut $S$ splits $D - S$ into $M_{\mathrm{ext}} \ge 2$ extremal (source + sink) SCCs, each has $\delta^-$ or $\delta^+ \ge d - s$, jumping the conditional cut threshold from $\frac{qd+1}{2q-1}$ to $\frac{(M_{\mathrm{ext}}-1)(qd+1)}{M_{\mathrm{ext}} q - 1}$ ($\frac{2}{3}d, \frac{3}{4}d, \dots$). Applying Theorem 4A to ANY weak-disconnecting cut $S$ ($e(X, Y) = e(Y, X) = 0$) where $\delta^\pm(D[X]), \delta^\pm(D[Y]) \ge d - s$ unconditionally closes ALL $d \le 6$ for ALL $q \ge 2$ when a weak cut exists with $d - s \le 4$ — in fact, even on a single weak cut, $s = d - 4$ gives $|X|, |Y| \ge 4q + 1 \implies n \ge 8q + 2 + s > qd + 1$ for all $d \le 8$ and all $q \ge 2$!)*

#### Theorem 4C (Brand-New 5-Line Unconditional Eulerian Cut-Flux Quadratic `(EB-θ)` at $q = 3$ & Unconditional $q = 4$ Window Shrink — ALL $d \ge 1$!)
*Let $D = (V, A)$ be ANY doubly $d$-regular `QFree(q)` digraph ($d \ge 1$) with a strong cut $S$ ($|S| = s < d$) splitting $V = X \sqcup S \sqcup Y$ ($X, Y \ne \emptyset$, $e_D(Y, X) = 0$).*
1. **Unconditional $q = 3$ Cut-Flux Theorem (ALL $d \ge 1$):** *Define the cross-flux ratio $\theta := \frac{e_D(X, Y)}{sd}$. Automatically $\theta \in [0, 1]$, with $\theta = 0$ whenever $S$ is a weak-disconnecting cut. Whenever*
   $$5s^2 - 2(1 - \theta)ds - d^2 \le 0 \quad \Longleftrightarrow \quad s \le \frac{(1 - \theta) + \sqrt{(1 - \theta)^2 + 5}}{5}\, d,$$
   *we have $|V(D)| \ge 3d + 1$ **UNCONDITIONALLY** (using only `QFree(2)`!). In particular:*
   - ***ANY strong cut ($\theta \le 1$):*** *$s \le \frac{1}{\sqrt{5}}\, d \approx \mathbf{0.44721\, d} \implies |V(D)| \ge 3d + 1$ (**100% unconditional**, all $d \ge 1$).*
   - ***ANY weak-disconnecting cut ($\theta = 0$):*** *$s \le \frac{1 + \sqrt{6}}{5}\, d \approx \mathbf{0.68990\, d} \implies |V(D)| \ge 3d + 1$ (**100% unconditional**, beating `V70`'s conditional $0.60\,d$ threshold by $+0.09\,d$ for ALL $d \ge 1$!).*
   - ***Top-of-window weak cuts ($q = 3$):*** *Substituting the unconditional values $f_3(3) = 10$ and $f_3(4) = 13$ into the same quadratic closes $s = d - 3$ unconditionally for all $d \le 16$ and $s = d - 4$ unconditionally for all $d \le 21$.*
2. **Unconditional $q = 4$ Strong-Cut Theorem (ALL $d \ge 1$):** *Whenever $s \le (6\sqrt{2} - 8)\, d \approx \mathbf{0.48528\, d}$, we have $|V(D)| \ge 4d + 1$ **UNCONDITIONALLY** for all $d \ge 1$.*

**Proof (5 lines for $q = 3$ + 2 lines for $q = 4$).**
1. **Cross-flux ceiling $\theta \le 1$:** By Eulerian balance on $X$, $e(X, S) + e(X, Y) = e(S, X) + e(Y, X) = e(S, X) \le sd$ (since $e(Y, X) = 0$ and every $v \in S$ has out-degree $d$), hence $0 \le e(X, Y) \le sd$ and $\theta \in [0, 1]$.
2. **Eulerian arc count vs `QFree(2)` ceiling:** Summing internal arcs in $D[X]$ and $D[Y]$ (setting $x = |X|, y = |Y|$):
   $$e(D[X]) + e(D[Y]) = \big(dx - e(X, S) - e(X, Y)\big) + \big(dy - e(Y, S)\big) \ge d(x + y) - sd - \theta sd = d\big(x + y - (1 + \theta)s\big)$$
   (using $e(X, S) + e(Y, S) \le \sum_{v \in S} d^-_D(v) = sd$). Because $D$ is `QFree(2)` (no $2$-cycles), $e(D[X]) \le \binom{x}{2}$ and $e(D[Y]) \le \binom{y}{2}$, yielding the **Eulerian Cut-Flux Quadratic `(EB-θ)`**:
   $$g(x, y) := d\big(x + y - (1 + \theta)s\big) - \binom{x}{2} - \binom{y}{2} \le 0.$$
3. **Concavity on the feasible triangle:** Since $\delta^-(D[X]) \ge d - s$ and $\delta^+(D[Y]) \ge d - s$ in a `QFree(2)` digraph, elementary averaging ($\binom{m}{2} \ge m(d-s)$) forces $x, y \ge L := 2(d - s) + 1$. Suppose for contradiction $n = x + y + s \le 3d$, so $(x, y)$ lies in the triangle $\mathcal{T} = \{x \ge L,\ y \ge L,\ x + y \le N_2 := 3d - s\}$ (if $2L > N_2$, $\mathcal{T} = \emptyset$ and we are done!). Since $\nabla^2 g = -I_2 \prec 0$, $g$ is strictly concave on $\mathcal{T}$, so $\min_{\mathcal{T}} g = \min\{g(L, L),\ g(L, N_2 - L)\}$.
4. **Vertex 1 — $(L, L)$:** Direct expansion gives $2 g(L, L) = 2s\big((3 - \theta)d - 4s + 2\big)$. For all $\theta \in [0, 1]$, $\frac{(1-\theta)+\sqrt{(1-\theta)^2+5}}{5} < \frac{3-\theta}{4}$ (equivalent to $15\theta^2 - 10\theta - 25 = 5(3\theta-5)(\theta+1) < 0$), so $2g(L, L) \ge 4s > 0$.
5. **Vertex 2 — $(L, N_2 - L)$:** Since $L = 2d - 2s + 1$ and $N_2 - L = d + s - 1$, exact expansion gives
   $$2 g(L, N_2 - L) = \big(d^2 + 2(1 - \theta)ds - 5s^2\big) + (d + 5s - 2) \ge 4 > 0$$
   whenever $5s^2 - 2(1-\theta)ds - d^2 \le 0$, contradicting $g(x, y) \le 0$! Hence $n \ge 3d + 1$.  
*(Proof for $q = 4$, 2 lines:)* Applying `V68` Theorem 4 ($|V(H)| > c_4 \delta^\pm(H)$ with irrational $c_4 = 2 + \sqrt{2}$ whenever $\delta^\pm \ge 1$) to $D[X]$ and $D[Y]$ gives $n = |X| + |Y| + s > 2c_4(d - s) + s = 2c_4 d - (2c_4 - 1)s$. Whenever $s \le \frac{2c_4 - 4}{2c_4 - 1} d = \frac{2\sqrt{2}}{3 + 2\sqrt{2}} d = (6\sqrt{2} - 8) d$, we obtain $n > 4d$, hence $n \ge 4d + 1$. $\blacksquare$

Suite 5B verifies Theorem 4C with exact integer arithmetic across ALL $d = 1..200$ for $\theta \in \{0, \frac{1}{10}, \frac{1}{4}, \frac{1}{2}, 1\}$ (`0` violations) plus the top-of-window weak-cut closures ($d \le 16$ at $s = d - 3$, $d \le 21$ at $s = d - 4$) and the exact $q = 4$ constant $6\sqrt{2} - 8 = 0.485281$.

---

## 6. Theorem 5 (Rescoped Doubly-Regular Gate 2): Disjoint-Shell Superadditivity, Exact TT-Defect Concavity ($q \in \{3, 4\}$), & Explicit $Q_{\mathrm{cap}}^{(2r)}$

### Theorem 5A (Common-Measure Disjoint-Support Superadditivity Bridge)
*Let $M_1, \dots, M_r \in \mathbb{R}_{\ge 0}^{n \times n}$ have pairwise disjoint supports ($\operatorname{supp}(M_a) \cap \operatorname{supp}(M_b) = \emptyset$ for $a \ne b$) and let $c_1, \dots, c_r > 0$. Then for $M = \sum_{a=1}^r c_a M_a$:*
$$\exp\!\big(\Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_n)\big) \ge \sum_{a=1}^r c_a \exp\!\big(\Phi_{\mathrm{Sink}}(M_a, \mathrm{Unif}_n)\big).$$
*Moreover, for any doubly-stochastic matrix $Q_a$ supported on $M_a$ ($0\text{-}1$), $\Phi_{\mathrm{Sink}}(M_a, \mathrm{Unif}_n) \ge H_{\mathrm{Unif}}(Q_a) := -\frac{1}{n}\sum_{i,j} (Q_a)_{ij}\log (Q_a)_{ij}$, and for any $M \in \mathbb{R}_{\ge 0}^{n \times n}$, $\log\rho(M) \ge \Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_n)$.*

**Proof (4 lines).** Let $Q_a$ be doubly stochastic with $\operatorname{supp}(Q_a) \subseteq \operatorname{supp}(M_a)$ and $E_a := \exp(H_{\mathrm{Unif}}(Q_a))$ (if $M_a$ is weighted, maximize $\sum_{i,j} (Q_a)_{ij}\log((M_a)_{ij}/(Q_a)_{ij})/n$). Set $Z := \sum_{a=1}^r c_a E_a$ and $p_a := c_a E_a / Z$, and form the doubly-stochastic convex mixture $Q := \sum_{a=1}^r p_a Q_a$. Because the supports are pairwise disjoint, the Sinkhorn objective decomposes cleanly:
$$\frac{1}{n}\sum_{i,j} Q_{ij}\log\frac{M_{ij}}{Q_{ij}} = \sum_{a=1}^r p_a \left(\frac{1}{n}\sum_{i,j} (Q_a)_{ij}\log\frac{(M_a)_{ij}}{(Q_a)_{ij}} + \log\frac{c_a}{p_a}\right) = \sum_{a=1}^r p_a \big(\log E_a + \log Z - \log(c_a E_a) + \log c_a\big) = \log Z.$$
Taking the supremum over $Q_a$ yields $\exp(\Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_n)) \ge \sum_a c_a \exp(\Phi_{\mathrm{Sink}}(M_a, \mathrm{Unif}_n))$. Finally, $\log \rho(M) \ge \Phi_{\mathrm{Sink}}(M, \mathrm{Unif}_n)$ holds by Friedland–Gurvits / Sinkhorn duality: for any $x > 0$ with $Mx = \rho x$, setting $\alpha_i = x_i^{-1} (\prod_k x_k)^{1/n}$, $\beta_j = x_j (\prod_k x_k)^{-1/n}$ gives $\frac{1}{n}\alpha^\top M \beta = \rho(M)$. $\blacksquare$

### Theorem 5B (Brand-New Exact TT-Defect Concavity & Universal Bounded-Codegree Closure for BOTH $q = 3$ & $q = 4$, Arbitrary Transitive Triangles!)
*Let $D = (V, A)$ be ANY doubly $d$-regular `QFree(q)` digraph ($q \in \{3, 4\}$) with adjacency matrix $A$, transition matrix $P = \frac{1}{d} A$, maximum $2$-step codegree $c_{\max} := \max_{i,j} (A^2)_{ij}$, and transitive-triangle density $\tau_{\mathrm{TT}} := \frac{1}{nd^2}\sum_{(i\to j)\in A} (A^2)_{ij} < \frac{1}{2}$. Define $\phi_{\mathrm{TT}}(x) := (1+x)\log(1+x) - x\log x$ on $[0, \infty)$.*
1. **Exact TT-Defect Identity:** *The doubly-stochastic bilateral walk kernel $K_{\frac{1}{2}} := \frac{1}{2}P + \frac{1}{2}P^2$ supported on $H_2(D) = \{1 \le d_D \le 2\}$ satisfies:*
   $$H_{\mathrm{Unif}}\!\big(K_{\frac{1}{2}}\big) = \log(2d) + \frac{1}{2}\Big(\log d - H_{\mathrm{Unif}}(X_1 \mid X_0, X_2)\Big) - \frac{1}{2nd}\sum_{(i \to j) \in A} \phi_{\mathrm{TT}}\!\left(\frac{(A^2)_{ij}}{d}\right).$$
2. **Sharp Concavity Criterion (BOTH $q = 3$ & $q = 4$):** *Since $\phi_{\mathrm{TT}}$ is strictly concave ($\phi_{\mathrm{TT}}''(x) = -\frac{1}{x(1+x)} < 0$), whenever*
   $$\log\!\left(\frac{d}{c_{\max}}\right) \ge \phi_{\mathrm{TT}}(\tau_{\mathrm{TT}}),$$
   *we have $H_{\mathrm{Unif}}(K_{\frac{1}{2}}) \ge \log(2d)$, closing BOTH `Doubly-Reg Unif-Sinkhorn` ($\Phi_{\mathrm{Sink}}(\Omega_q, \mathrm{Unif}_n) \ge \log(qd+1)$) AND `Doubly-Reg BHG-PF` ($\rho(\Omega_q) \ge qd + 1$) for **BOTH $q = 3$ AND $q = 4$**!*
3. **Universal TT-Independent Corollary:** *Since $\tau_{\mathrm{TT}} < \frac{1}{2}$ holds universally on every `QFree(3)` digraph, ANY doubly $d$-regular `QFree(q)` digraph ($q \in \{3, 4\}$) with*
   $$c_{\max} \le \exp\!\big(-\phi_{\mathrm{TT}}(\tfrac{1}{2})\big)\, d = \frac{2}{3\sqrt{3}}\, d \approx 0.38490018\, d$$
   *satisfies `Doubly-Reg Unif-Sinkhorn` and `Doubly-Reg BHG-PF` with **ZERO restriction on transitive triangles**!*

**Proof.**
1. Sample $X_0 \sim \mathrm{Unif}_n$, $T \sim \mathrm{Bernoulli}(\frac{1}{2})$ independent of $X_0$, $X_1 \sim P(X_0, \cdot)$, $X_2 \sim P(X_1, \cdot)$, and set $Y = X_T$ (transition kernel $K_{\frac{1}{2}}$). By the entropy chain rule:
   $$H(X_T \mid X_0) + H(T \mid X_0, X_T) = H(T \mid X_0) + H(X_T \mid X_0, T) = \log 2 + \frac{1}{2}\log d + \frac{1}{2}\big(2\log d - H(X_1 \mid X_0, X_2)\big),$$
   giving $H_{\mathrm{Unif}}(K_{\frac{1}{2}}) = \log(2d) + \frac{1}{2}(\log d - H(X_1 \mid X_0, X_2)) - H(T \mid X_0, X_T)$.
2. For each pair $(i, j)$: if $A_{ij} = 0$, $T = 2$ deterministically ($0$ entropy). If $A_{ij} = 1$, set $x_{ij} := (A^2)_{ij}/d$. Then $P(X_0=i, X_T=j) = \frac{1+x_{ij}}{2nd}$ and $P(T=1 \mid i, j) = \frac{1}{1+x_{ij}}$, whose binary entropy is $h_2(\frac{1}{1+x_{ij}}) = \frac{\phi_{\mathrm{TT}}(x_{ij})}{1+x_{ij}}$. Multiplying cancels $(1+x_{ij})$ identically:
   $$H(T \mid X_0, X_T) = \frac{1}{2nd}\sum_{(i\to j) \in A} \phi_{\mathrm{TT}}(x_{ij}).$$
3. Since $\phi_{\mathrm{TT}}''(x) = -\frac{1}{x(1+x)} < 0$, Jensen's inequality gives $H(T \mid X_0, X_T) \le \frac{1}{2}\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})$. Meanwhile, $H(X_1 \mid X_0, X_2) = \frac{1}{nd^2}\sum_{i,j}(A^2)_{ij}\log(A^2)_{ij} \le \log c_{\max}$. Hence $\log(d/c_{\max}) \ge \phi_{\mathrm{TT}}(\tau_{\mathrm{TT}}) \implies H_{\mathrm{Unif}}(K_{\frac{1}{2}}) \ge \log(2d)$.
4. Because $K_{\frac{1}{2}}$ is doubly stochastic, $K_{\frac{1}{2}}^\top$ has the same uniform entropy $H_{\mathrm{Unif}}(K_{\frac{1}{2}}^\top) = H_{\mathrm{Unif}}(K_{\frac{1}{2}}) \ge \log(2d)$. By Theorem 5A on the disjoint supports $\Omega_3 = I + H_2 + A^\top$ and $\Omega_4 = I + H_2 + H_2^\top$:
   - At $q = 3$: $\exp(\Phi_{\mathrm{Sink}}(\Omega_3, \mathrm{Unif}_n)) \ge 1 + \exp(H_{\mathrm{Unif}}(K_{\frac{1}{2}})) + d \ge 3d + 1$.
   - At $q = 4$: $\exp(\Phi_{\mathrm{Sink}}(\Omega_4, \mathrm{Unif}_n)) \ge 1 + 2\exp(H_{\mathrm{Unif}}(K_{\frac{1}{2}})) \ge 4d + 1$.
5. Universally, $D[N^+(i)]$ is `QFree(2)` on $d$ vertices, so $e(D[N^+(i)]) \le \binom{d}{2} < \frac{d^2}{2}$, hence $\tau_{\mathrm{TT}} < \frac{1}{2}$ and $\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}}) < \phi_{\mathrm{TT}}(\frac{1}{2}) = \log\frac{3\sqrt{3}}{2}$, giving $c_{\max} \le \frac{2}{3\sqrt{3}} d \implies \log(d/c_{\max}) > \phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})$. $\blacksquare$

### Theorem 5C (Explicit Diagonal-Compensated Symmetric Certificate $Q_{\mathrm{cap}}^{(2r)}$)
*For any even $q = 2r$ and any doubly $d$-regular `QFree(2r)` digraph $D$, let $s_i := (\Omega_{2r}\mathbf{1})_i - 1$, $K_{\max} := \max_i s_i$, $c_i := 1 + K_{\max} - s_i \ge 1$, and $Z := 1 + K_{\max}$. Then $Q_{\mathrm{cap}}^{(2r)} := \frac{1}{Z}\big(\Omega_{2r} + \operatorname{diag}(K_{\max} - s_i)\big)$ is symmetric doubly stochastic, supported on $\Omega_{2r}$, with exact entropy:*
$$\Phi_{\mathrm{Sink}}(\Omega_{2r}, \mathrm{Unif}_n) \ge H_{\mathrm{Unif}}\!\big(Q_{\mathrm{cap}}^{(2r)}\big) = \log(1 + K_{\max}) - \frac{1}{n}\sum_{i=1}^n \frac{c_i}{1 + K_{\max}}\log c_i.$$
*(Exact with zero loss whenever $s_i \equiv K_{\max}$, e.g., non-VT `SkewDAG(q=4, m=8)` hits exact `33.0000 == 33`, and `W43 tiny(4,1,6,2)` hits `25.0946 >= 25`.)*

Suite 6 verifies Theorem 5B's exact TT-defect identity (`< 1e-12`) and criterion on both Cartesian boxes (`C_11^{1,2,3} [] C_11^{1,2,3}` at $q=3$, `C_13^{1,2,3} [] C_13^{1,2,3}` at $q=4$) AND a strictly non-vertex-transitive 2-switch perturbation (`NonVT-2Sw(121v, d=6, q=3)`, `#TT = 690`, `E_bilat = 24.5486 >= 19`), plus Theorem 5C (`< 1e-12`).

---

## 7. Lean-Ready Generic DATG Formalization Blueprint & Remaining Sharp Frontier

*(Zero `.lean` edits were made; this blueprint is ready for immediate formalization in the next Lean wave.)*

| Lean Target Theorem | Recommended Module | Proof Engine / Dependencies | Est. LOC |
| :--- | :--- | :--- | :---: |
| `circularDagGrading_deg_le_kC` & `circularDagGrading_doublyReg_BHG_B6` (Thm 1) | `LeanCH/DATG/CircularGradingSpectral.lean` | `V69` Thm 3A + arc reversal + Abel summation + Collatz–Wielandt | ~90 |
| `k1_cyclicBlowup_doublyReg_explicitQ_allq` (Thm 2C) | `LeanCH/DATG/CyclicBlowupSinkhorn.lean` | Period-2 parity decoupling + `ConvexOn` of $t\log(2t-\gamma)$ (`f'' >= 0`) | ~110 |
| `sawtooth_allShell_SoS_and_evenQ_sinkhorn` (Thm 2A/2B) | `LeanCH/DATG/CyclicBlowupSinkhorn.lean` | Shift factorization + CRT orthogonality + symmetric Gurvits dual | ~130 |
| `farSet_menger_superadditivity_nu_taustar` (Thm 3A/3B) | `LeanCH/DATG/MengerCycleFlowerAndRegularPB.lean` | Set-to-set Menger on $D - X$ from $F_{k-1}$ to $S$ | ~85 |
| `bidirectional_CH_r3_r4_allq` (Thm 4A) & `eulerian_cutFlux_quadratic_q3_q4` (Thm 4C) | `LeanCH/DATG/StrongCutEulerianFlux.lean` | `V61` $r=2$ + `V70` Thm 2D + `nlinarith` concavity on triangle $\mathcal{T}$ + `V68` Thm 4 | ~100 |
| `ttDefect_concavity_codegree_unifSinkhorn_q3_q4` (Thm 5B) | `LeanCH/DATG/BilateralWalkEntropy.lean` | Entropy chain rule + `ConcaveOn` of $\phi_{\mathrm{TT}}$ + disjoint mixture | ~120 |

### What Remains Open (Exact Sharp Frontier After Wave 14 Slot 2)
1. **Combinatorial Track (Shrunk Window):**
   - At $q = 3$, the unconditional strong-cut window is now shrunk to $0.44721\, d < \kappa_{\mathrm{strong}}(D) \le d - 3$ (and for weak-disconnecting cuts to $0.68990\, d < s \le d - 3$, with $s = d - 3$ closed for $d \le 16$ and $s = d - 4$ for $d \le 21$). At $q = 4$, it is shrunk unconditionally to $0.48528\, d < \kappa_{\mathrm{strong}}(D) \le d - 3$.
   - Closing the **remaining upper band** (for general $q \ge 3$) reduces cleanly to two sharp open questions:
     - *(Q1 — Far-Set Existence vs Tight-Core Recursion):* When a minimal $s$-cut in the upper band has $|F_{k-1}| < s$, can one shift the Sion measure $\mu$ to an alternative $s$-cut or prove $\max_{v \in X} \tau^*_{D[X]}(\mathcal{H}_k^-(v)) = d - s$ without assuming $D[X]$ is doubly regular?
     - *(Q2 — Asymmetric Odd-Shell Sinkhorn):* For $k \ge 2$ cyclic blowups at odd $q = 2r + 1$ with $(k+1) \nmid 2r$ (and general dense-codegree $c_{\max} > \frac{2}{3\sqrt{3}} d$ doubly-regular digraphs), `Doubly-Reg Unif-Sinkhorn` has `0` violations across every test up to `364v`, yet awaits an asymmetric primal $Q$ construction generalizing Theorem 2C's parity-uniform $Q^{(2j)}$ beyond $k = 1$.

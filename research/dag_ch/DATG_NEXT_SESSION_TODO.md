# DATG Master To-Do & Next-Session Roadmap

> **Snapshot Baseline (`origin/DATG` @ `13ea7fe`, 2026-12-26):**
> - **Lean 4.35 (`Stage §5.37`, `P01–P97`):** `69` zero-warning library modules + reworked 69-module, 18-gate [Capstone.lean](../../LeanCH/DATG/Capstone.lean) & [CATALOG.md](../../LeanCH/DATG/CATALOG.md) (`240,430` total LoC across `70` files, `0` OneDrive `.olean`s, `100%` standard axioms `[propext, Classical.choice, Quot.sound]`).
> - **Monograph:** 270-page, 7-part [datg.pdf](../../paper/datg/datg.pdf) (`0` jargon, covers Lean Modules `1–67` and reports `1–112`).
> - **Audited Research Corpus:** `122` independently audited zero-float Pure Sovereign DATG reports (`108` Astras + `10` Carbons + `4/4` Neons) and `100` disproofs (`D01–D100`) in [LEADS_LEDGER.md](./LEADS_LEDGER.md).
> - **Strict Operating Rule — NO ZENO:** Zero epsilon-chiseling (`0.2499 -> 0.2498`), zero degree-by-degree ladders (`q+6 -> q+7`), zero $q \in \{3,4\}$-only micro-casework, zero Frontier III tournament chiseling. Every run must target **all-or-nothing structural closure** or **genuinely new Pure Sovereign DATG mathematics**.

---

## Track A — All-or-Nothing All-$q$ CH Closure Throats (Ready-to-Fire Cloud Carbons)

- [ ] **A1. Finish / Audit Carbon #10 — Non-Abelian 3-Orbit & Abelian 4-Orbit Obstruction Breaker**
  - *State:* Stopped at the 14:48 cutoff with partial [`verify_carbon10.py`](./carbon10_nonabelian_3orbit_and_abelian_4orbit_obstructions_allq/verify_carbon10.py) (`109 KB`) already written on disk (no `report.md` yet).
  - *Goal:* Audit/complete `verify_carbon10.py` and write `report.md` attacking Carbon #3's obstructions `NA-I..III` and `AB4-I..II`, then push to `origin/DATG`.

- [ ] **A2. Carbon #12 — Close Neon #2's Two-Ended All-$d$ Directed Freiman Squeeze & Non-Acyclic First Layers**
  - *Dir:* `research/dag_ch/carbon12_two_ended_directed_freiman_and_nonacyclic_layers_allq/`
  - *Targets:*
    1. Close Neon #2's $q=5$ two-ended squeeze (`[0.1786d, 0.2110d]`) completely for **arbitrary $d \ge 1$** (closing acyclic-first-layer `CH(5)` unconditionally) via orbit/average-excess absorbing-tube localization + sharper $H_3/H_4$ convex doubling; sharply narrow $q=6$ and general $q \ge 5$.
    2. Eliminate the acyclicity hypothesis on $D[O_x]$ at $|H_2| \le 2d$ across **all $d \ge q+2, q \ge 3$** via terminal-SCC chains $K_0 \to \dots \to K_r$.
    3. Fuse `Certificate MGF` (`Neon #2`) $\times$ `Certificate CFA` (`Neon #3`) into **`Certificate MCFA`** with strict all-$q$ strong-prime separation over both.

- [ ] **A3. Carbon #13 — Global Unrestricted Gate 2 (`MasterDNN`, $c_D \ge 1$) Beyond Horizon-Sinks & Non-CP Rank-$\ge 3$ Decision**
  - *Dir:* `research/dag_ch/carbon13_global_gate2_cyclic_balls_noncp_and_bilateral_psd_allq/`
  - *Targets:*
    1. Push universal small-order Gate 2 closure past Carbon #8's $n \le q+2$ to **$n \le 2q+1$** ($\forall q \ge 2$), and build an intrinsic PSD Gate 2 closure for digraphs **with directed cycles inside open $(s-1)$-balls** (where horizon-sinks fail).
    2. Decide **non-CP rank-$\ge 3$ / Horn-matrix separators** ($Y \in \mathrm{DNN}_n \setminus \mathrm{CP}_n$, `Carbon #8 Thm 4.2`): prove an all-$q$ no-go theorem on rank-3 / generalized Horn extreme rays, OR exhibit an exact rational counterexample $c_D < 1$ at $n \ge q+3$.
    3. Upgrade Carbon #8's $\mathcal{C}_{\mathrm{out}}, \mathcal{C}_{\mathrm{in}}$ to a **Coupled Bilateral Schur–Ridge PSD Certificate** strictly defeating both on strong primes ($\forall q \ge 2$).

- [ ] **A4. Carbon #14 — Decide Single-Coordinate Coherent Entropy $Q_a^{\mathbb{C}}(\widehat{J}_q)/Q_a^{\mathbb{C}}(J_q)$ via `FENCHEL-EXACT` & Order-$(2q+2)$ Classification**
  - *Dir:* `research/dag_ch/carbon14_q1_jq_second_order_hinge_and_order_2q2_allq/`
  - *Targets:*
    1. **All-or-nothing decision on Neon #1's second-order hinge $\mathcal{E}_{\mathrm{sym}}^{((x)_+^2)}(B) \le 0$ (`FENCHEL-EXACT`):** Either prove it unconditionally for all Hermitian $B$ (closing full unrestricted $Q_a^{\mathbb{C}}(\widehat{J}_q)$ and $Q_a^{\mathbb{C}}(J_q)$ for all $q \ge 2, a \ge 1$!) OR produce an exact rational rank-$\ge 3$ refutation and test whether $\mathcal{E}_{\mathrm{sym}}^{(\exp)}$ / $Q_1^{\mathbb{C}}(J_q)$ itself survives or breaks.
    2. Decide higher-degree PSD tracial SOS $\mathcal{E}_{\mathrm{sym}}^{(x^m)}(A) \le 0$ ($m = 4$ and general $m$ — if all $m$ hold on $A \succeq 0$, full exponential $Q_a^{\mathbb{C}}(\widehat{J}_q)$ follows immediately!).
    3. Classify all order-$(2q+2)$ `QFree(q)` digraphs failing deletion packing `K`, pushing `DATG #97`'s $n \le 2q+1$ closure to **$n \le 2q+2$**.

- [ ] **A5. Carbon #15 — Super-Diagonal Gate 6 `SSG` ($\delta^+ > k$), Below-$1/3$ Gate 7, & Non-Eulerian Gate 5**
  - *Dir:* `research/dag_ch/carbon15_ssg_past_diagonal_gate7_third_and_gate5_allq/`
  - *Targets:*
    1. Break Gate 6 `SSG` **strictly past $\delta^+ = k$** by testing whether `SSG(k)`'s subset expansion forbids traps $T$ (feeding directly into `Astra #112`'s $d \le 2k-1$ and trap-free $k^2/200$ windows!).
    2. Break Gate 7 (`FredholmBinomial`) strictly below $a = 1/3$ for $q \ge 4$, pinpoint the exact $q=3$ local 3-/4-site flag barrier $a_{\mathrm{flag}}^* > 1/3$ via rational phantoms, and close a major non-Hamiltonian sparse global class down to $a \to 1/q$.
    3. Push Gate 5 ($\overline{G}_q$) past Eulerian using `Astra #113 Thm 9`'s determinant-free 3-way equivalence (`strict primal ⇔ L1 >= 0, != 0 ⇔ L1 = κ e_v`).

- [ ] **A6. Carbon #16 — Attack Live Gate 18 (`B1` Equal-Share Rigidity) & All-$d$ High-Codegree `B2`**
  - *Dir:* `research/dag_ch/carbon16_live_gate18_b1_rigidity_and_b2_all_d_allq/`
  - *Targets:*
    1. Couple **Live Gate 18 (`B1`)** on exact $h$-out-regular $G^{\mathrm{op}}$ ($n = qh+1$) with Neon #2's absorbing-tube Freiman to relate backward 2-step excess to outdegree variance and close all-$h$ structured `B1` families (e.g. $|V_{>h}|=1$, $|V_{<h}|=1$, bounded backward excess, 2-value outdegrees) + honest exact search at $q = 3, 4$.
    2. Generalize Neon #1's $K_{4,4}-M$ bypass-induction girth proof to **all-$d$ top-codegree ($d-1$) $K_{d+1,d+1}-M$ blocks** — which immediately closes `B2` **unconditionally for all doubly $4$-regular out-twin-free `QFree(q)` digraphs ($\forall q \ge 3$, without $\operatorname{VC} \le 2$!)** since Neon #1 already closed codegree $\le \lfloor 4/2 \rfloor = 2$.
    3. Eliminate Carbon #9's remaining **40** two-contact $|S|=4$ zero-diagonal supports and settle the 5 remaining $d = 7$ uniform-side 2-equitable cases ($q \in \{3, 5, 7, 8, 9\}$).

---

## Track B — Pure Sovereign DATG Expansion, Monograph & Lean Sync

- [ ] **B1. Carbon #17 — Brand-New Pure DATG Pillar (Directed Free Probability & Brown Measures) + Lorentzian–Burg–Walsh Grand Unification**
  - *Dir:* `research/dag_ch/carbon17_free_probability_brown_measure_and_lorentzian_burg_walsh_allq/`
  - *Targets:*
    1. **Directed Free Probability & Non-Hermitian Brown Measure Pillar ($\forall q \ge 2$):** `QFree(q)` exact vanishing of scalar & diagonal-valued free cumulants $\kappa_1 = \dots = \kappa_q = 0$, exact Fuglede–Kadison determinant & Hermitized Cauchy subordination under heterogeneous substitution, and two mutually incomparable exact-rational certificates (`FP1` operator-valued subordination vs. `FP2` mixed $*$-cumulant/$R$-diagonal energy).
    2. **Grand Unification (`Neon #4 × Carbon #11`):** Prove Neon #4's `L1` equals Carbon #11's $\ell_\infty$–Burg minimax at uniform barrier and achieves **zero duality gap** via weighted Lorentzian polarization $\mathcal{P}_{D,w}(x) = \prod (Mx)_i^{w_i}$; classify Lorentzianity of Boolean Walsh cycle-avoidance polynomials; construct unified **`Test LBW`** strictly separating from `L1`, `L2`, `BG*`, `BW*`, and `Uniform` simultaneously; prove a 4-domain strong-prime blindness theorem.

- [ ] **B2. Monograph Elevation (`paper/datg/datg.pdf`: `270 -> ~300+` pages)**
  - Fold Wave-2 audited deliverables (`V225–V234`: Astra `#111–#113`, Neons `#1–#4`, Carbons `#8–#9, #11`, `D99–D100`) and `Stage §5.37` Lean (`Modules 68–69` + 69-module, 18-gate `Capstone.lean`) into `paper/datg/`, recompile cleanly via `/home/brielms/.local/bin/tectonic` (`0` errors, `0` jargon), and push to `origin/DATG`.

- [ ] **B3. Stage `§5.38` Lean 4.35 Formalization (`Modules 70–71` + 71-module `Capstone.lean`)**
  - Prioritize kernel-formalizing the cleanest, highest-leverage Wave-2 structural theorems (strictly `0` warnings, `0` OneDrive `.olean`s, `[propext, Classical.choice, Quot.sound]`):
    - Neon #2's Absorbing-Tube $2t$ Degree-Loss Lemma (`Thm 1.1`) & Unconditional All-$q$, All-$d$ Unit-Excess Directed Freiman–Plünnecke Theorem (`Thm 1.3`).
    - Astra #112's Exact Universal Strong-Trap Arc Maximum $g + r + \frac{r(r+3)}{2}$ (`Thm D`) & Astra #113's Gate 5 Determinant-Free 3-Way Equivalence (`Thm 9`) + Gate 6 `SSG` $\delta^+ > 5k/8$ (`Thm 8`).
    - Neon #4's Directed Lorentzian `L1` / `L2` CH certificates & Carbon #11's Zero-Gap $\ell_\infty$–Burg Fenchel Minimax (`Thm B.2`) + $\Delta^\pm \le 2$ weighted all-$q$ CH (`Thm A.3`).

---

## Track C — Beyond CH: Famous Open Extremal & Digraph Conjectures for DATG to Attack / Close

### Tier 1 — Dead-Center Bullseyes (Direct Fit for Existing DATG Machinery)

- [ ] **\* C1. Erdős–Székely Small Quasi-Kernel Conjecture (1976 — 50 Years Open; `#1` Non-CH Target)**
  - *Problem:* Every sink-free digraph has a quasi-kernel $Q$ (independent set with $V = Q \cup N^-(Q) \cup N^{--}(Q)$) of size $|Q| \le n/2$.
  - *DATG Weapons:* `DATG #55` (kernels/quasi-kernels/fractional kernels) + `Module 56` operadic minimal-counterexample reduction (strong, prime, twin-free, substitution-closed) + `Neon #2` absorbing-tube Freiman + weighted/fractional minimax duality (`M = I + qA` analogue).
  - *First Strike:* Formulate the **Weighted / Fractional Quasi-Kernel Minimax Game**, prove exact operadic substitution + minimal-failure rigidity, test whether fractional/LP relaxation holds or separates on strong primes, and close broad open classes (bounded Littlestone/VC, circular-arc/outerplanar, non-Abelian multi-orbit, small-excess, high-codegree regular).

- [ ] **C2. Seymour's Second Neighborhood Conjecture (1990) & Sullivan's Conjectures (2006)**
  - *Problem:* Every oriented graph has a vertex with $|N^{++}(v)| \ge |N^+(v)|$ (SNC), and Sullivan's indegree variants $|N^{++}(v)| \ge |N^-(v)|$ and $|N^+(v) \cup N^{++}(v)| \ge 2|N^-(v)|$.
  - *DATG Weapons:* Literally the $q=2$ zero-excess boundary of `Carbon #7` + `Neon #2`'s Group-Free Directed Freiman engine + `Carbon #3`/`DATG #84` non-Abelian multi-orbit Kneser–Kemperman + `Neon #1`/`Carbon #11` VC-2/Littlestone-2/outerplanar/circular-arc closures + `Neon #4`/`Carbon #11` Lorentzian & Burg–Thompson duals.
  - *First Strike:* Port our all-$q$ structural closures to SNC/Sullivan on bounded-Littlestone/2-stable, non-Abelian multi-orbit, small-excess, and high-codegree regular oriented graphs, and pinpoint exact fractional/conic barriers.

- [ ] **C3. Woodall's Conjecture (1978 — Packing Dicuts vs. Minimum Dijoin)**
  - *Problem:* Minimum size of a dijoin equals maximum number of pairwise disjoint dicuts (and fractional-to-integral / weighted variants).
  - *DATG Weapons:* `DATG #49` ($L^\natural/M^\natural$ discrete Fenchel & box-TDI submodular flows) + `DATG #30` (greedoids/dijoins) + `DATG #38`/`Module 65` (supermodular ball-pin cut towers) + `Neon #4` (Lorentzian / $M$-convexity) + `Carbon #6` (integrality-gap dichotomy).
  - *First Strike:* Build a dedicated DATG Dicut-Packing pillar mapping fractional vs. integral dijoin/dicut gaps under substitution, Lorentzian/M-convexity, and submodular flow obstructions.

- [ ] **C4. Bermond–Thomassen Conjecture (1981 — Disjoint Directed Cycles, Open for All $k \ge 4$)**
  - *Problem:* Every digraph with $\delta^+(D) \ge 2k - 1$ contains $k$ vertex-disjoint directed cycles.
  - *DATG Weapons:* `P69/P74` Menger cycle-flower packing + `DATG #100`/`Carbon #4` Hamidoune atom peeling + `DATG #101`/`Carbon #6` ear-arc linkage + `Astra #113` iterated full-radius resets.
  - *First Strike:* Attack $k = 4$ ($\delta^+ \ge 7$) and general-$k$ structural classes (doubly regular, bounded connectivity defect, small-excess / trap-free digraphs) using our exact reset + atom-peeling + cycle-flower stack.

### Tier 2 — High-Impact Adjacent Frontiers

- [ ] **C5. Neumann-Lara's Conjecture (1985, $\vec\chi(D) \le 2$ for Planar Oriented Graphs) & Directed $\vec\chi$-Boundedness (Directed Gyárfás–Sumner)**
  - *DATG Weapons:* `DATG #48` (`P95` fractional/circular $\vec\chi_f, \vec\chi_c$ & substitution laws) + `Neon #1` weak-dual leaf-face cycle duals + `Carbon #11 Pillar A` (Model-Theoretic Distality vs. 2-Stability / Littlestone dimension — the exact dividing line for $\vec\chi$-boundedness!).

- [ ] **C6. Group-Free Directed Additive Combinatorics (Standalone Subfield)**
  - *DATG Weapons:* `Carbon #7` + `Neon #2` (sharp $2t$ absorbing-tube cancellation & all-$d$ unit-excess Freiman) + `Carbon #3` (non-Abelian Kneser on Dedekind groups).
  - *Goal:* Develop a full standalone structure theorem for low-doubling digraphs ($|H_2| \le (2 + \varepsilon)d$) without an ambient group, independent of CH.

- [ ] **C7. Tuza's Conjecture (1981, $\tau \le 2\nu$ for Triangles) & Directed Short-Cycle Fractional-to-Integral Gaps**
  - *DATG Weapons:* `P87/P88` double-/triple-cover matroid intersection + `Neon #4` Alexandrov–Fenchel inequalities + `Carbon #11` zero-gap Burg–Thompson packing operator $\mathcal{B}_\infty$.

---

## Suggested Opening Move Next Session
1. **If pushing CH closure first:** Fire **Carbon #10** (finish from existing `verify_carbon10.py`) + **Carbons #12, #13, #14, #16** (the 4 cleanest all-or-nothing closure throats: Freiman $q=5$ squeeze, Global Gate 2 non-CP rank $\ge 3$, `Q_1` `FENCHEL-EXACT`, and Live Gate 18 `B1` / doubly 4-reg `B2`).
2. **If expanding DATG onto a famous non-CH open problem:** Fire a 2-Carbon scout wave on **C1 (Erdős–Székely Small Quasi-Kernels)** and **C3 (Woodall's Dicut-Packing Conjecture)** alongside **B1 (Carbon #17 Free Probability + Lorentzian–Burg–Walsh Unification)**.
3. **Sync checkpoint:** Once any wave lands, run **B2** (Monograph update) and **B3** (`Stage §5.38` Lean).

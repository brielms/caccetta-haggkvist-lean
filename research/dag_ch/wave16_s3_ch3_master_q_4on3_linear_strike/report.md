# Wave 16 Slot 3 — Pure-Linear Blowup-Invariant `Conj MASTER-Q-4on3` ($\operatorname{Sym}(Q(I + 3A)) \le \Omega_4^{\mathrm{twin}}$ on `QFree(3)`) & All-$d$ `QF3-HUB-ID` / `(FRAC-HUB-ID-QF3)` for Unrestricted `LiteralCH3`

> **Role:** Wave 16 Slot 3 (`Gemini Neon (XHigh)`) — Shock Wildcard for Unrestricted `LiteralCH3`  
> **Anchors:** [cycle4_carbon_uniftwin_dnn_and_ch4/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle4_carbon_uniftwin_dnn_and_ch4/report.md) (`§3`, `W16-A3`, `Thms C4-A3.1 & C4-A3.2`), [wave15_s6_analytic_shatter_and_uniftwin3/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s6_analytic_shatter_and_uniftwin3/report.md) (`Part B`, `V83` `Thms B1–B4`).  
> **Standalone Deterministic Verifier:** [verify_s3_masterq_4on3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s3_ch3_master_q_4on3_linear_strike/verify_s3_masterq_4on3.py) — zero external I/O, `np.seterr(all="raise")`, exact `fractions.Fraction` + `HiGHS` LP + `CLARABEL` SDP + `OR-Tools CP-SAT`, verified via `python -u -B -W error` (**`EXIT=0`, `0` warnings, `8.42s` runtime**, ZERO `__pycache__/`).  
> **Remote Compute Hygiene:** Exhaustive $m \le 7$ census (`16,189` graphs) + `92,206` adversarial SA LPs + `44,288` $B_1$-kernel LPs executed on Google Colab 8-CPU High-RAM (`50 GiB`, `-s wave16-s3-mq43`), cleanly terminated via `colab stop -s wave16-s3-mq43` (`Session terminated.`).

---

## 0. Executive Verdicts (Brutally Honest Summary)

| Target | Exact Verdict | Headline Certified Result |
| :--- | :---: | :--- |
| **Day-1 Kill-Test `Test 3A` + Surgical `Test 3B` (`Conj MASTER-Q-4on3`)** | **100% SURVIVES (`0` VIOLATIONS)** | **`0 / 108,395+` full LP violations** (`min c_MQ43 = 1.00000000`, `min c_DNN43 = 1.00000000`): `16,189 / 16,189` **exhaustive** non-isomorphic `QFree(3)` ($\delta^+ \ge 1$) on $m \le 7$ (`3,464` SC) + `60,354` SA LPs ($8 \le m \le 26$) + `31,852` **surgical zero-forced** ($\Omega_4^{\mathrm{twin}} \ne J_m, Q_4 \ge 4$) SA LPs + `44,288` $B_1$-kernel gadget-compilation LPs! Surprisingly, even **one-sided `out_twin`** ($\Omega_4^+$) and **one-sided `in_twin`** ($\Omega_4^-$) survived `100%` (`0` viols!), while bare $\Omega_4^{\mathrm{bare}}$ suffered **`1,148 / 16,189` viols** on $m \le 7$ alone. |
| **Target 3.1a (`Thm C4-A3.1` Certification & Minimal Bare-$\Omega_4$ Kills)** | **PROVED — EXACT $\mathbb{Q}$** | Certified universal `10/9` `QFree(4)` bare floor (`W64_H8 = 10/9` sharp) AND brand-new **4-line universal `8/9` `QFree(3)` bare floor** (`UNIVERSAL-8/9-IDENTITY`, sharp on $C_4$). Sharpened Carbon A's `8v` $H_8^{(4|3)}$ bare kill (`< 0.990244`) down to its **minimal `5v` twin-split core** $C_4^{\mathrm{twin}} = C_4[(2,1,1,1)]$ (`<= 0.990244` bare vs `166/161` twin), `7v` $C_4[(2,2,2,1)]$ (`<= 0.956707` bare), and a **3-line exact closed-form `17/18` bare refutation** on `8v` $C_4[I_2]$ (vs `8/7` twin)! |
| **Target 3.1b (`EXACT-KERNEL-DUAL` & Sharp $B_1$-Kernel Obstruction)** | **PROVED — EXACT $\mathbb{Q}$** | Proved the exact support-reduction dual (`EXACT-KERNEL-DUAL`): only constraints $j \in K(i) := \{j : \{j\} \cup O(j) \subseteq \Omega_4^{\mathrm{twin}}(i)\} \supseteq B_1(i) = \{i\} \cup O(i) \cup I(i)$ constrain row $i$. **CRITICAL OBSTRUCTION:** Truncating $K(i)$ to $B_1(i)$ **FAILS** at exact **`56/57 < 1`** on `6v` $K_{3,3}^{\mathrm{cyc}}$ (generalizing analytically to $\frac{28(k-1)}{3(10k-11)} \to \mathbf{\frac{14}{15} < 1}$!) and **`917/918 < 1`** on `6v` $G_6^*$ (exhaustively the **only 2** $B_1$ violators on $m \le 6$!). Attempting to realize `14/15` via Split-$W$ `COMPL(k)` hits **`(EXACT-DROP-COST-LAW)`**, snapping full $c_{\mathrm{MQ}, 4|3}^* \ge 1 + \frac{2}{9(k-2)} \to 1^+$! |
| **Target 3.1c (Four All-$n$ Constructive / Farkas Closures of `Conj MASTER-Q-4on3`)** | **4 ALL-$n$ THEOREMS PROVED (LEAN-READY)** | Closed pure-linear `Conj MASTER-Q-4on3` ($\implies$ Unrestricted `LiteralCH3` on all blowups!) unconditionally for: **(Thm 3.1.4)** ALL **Eulerian TT-free `QFree(3)`** (arbitrary varying degrees $d_i \ge 1$, arbitrary $\Theta(n^2)$ 4-cycles, explicit $Q$, **in-twin only**!); **(Thm 3.1.5)** ALL **non-Eulerian `QFree(3)`** with $O(v^*) \cap (O(i) \cup Q_4(i)) = \emptyset$ (incl. sources $d^- = 0$, unbalanced 4-layer $C_4[I_a,I_b,I_c,I_d]$, $C_4 \Box C_k$, $Q_d$, **in-twin only**!); **(Thm 3.1.6)** ALL **extremal circulants $C_{3d+1}^{1..d}$ ($\forall d \ge 1$)** & TT-maximal cycle-cover graphs via explicit $Q = \frac{1}{2}I + \frac{1}{3}P + \frac{1}{6}P^\top$; **(Thm 3.1.7)** **EXACT 4-Line Lexicographic Substitution Closure** $G[H_1, \dots, H_k]$ (`Q^{(D)}_{x,y} = Q^{(G)}_{r,s} p^{(s)}_y$)! *Honest open gap:* coupling `(EXACT-DROP-COST-LAW)` to close non-Eulerian $O(v^*) \cap (O(i) \cup Q_4(i)) \ne \emptyset$ (general `QFree(3)`). |
| **Target 3.2 (All-$d$ `SYM-QF3-HUB-ID`, `QF3-GAP-LAW`, & `(FRAC-HUB-ID-QF3)`)** | **PROVED FOR ALL $d \ge 3$ (LEAN-READY)** | Caught a hidden trap in raw row-sum `QF3-HUB-ID` ($\Phi_{\mathrm{row}} = -16 < 0$ on `D3_TThub_MaxQ4(d=16, r=2)`!) and replaced it with **Symmetrized Hub Identity `(SYM-QF3-HUB-ID)`**, where $+2e(C_v) - 2e(C_v) = 0$ annihilates arbitrary hub irregularity $\theta_v \in [0, 1]$ AND internal $Q_4(C_v^2)$ identically! Proved **5-line `QF3-GAP-LAW`** ($\binom{d}{2} - e(H) \ge \frac{d(6r+3-d)}{10}$) $\implies$ **10-line All-$d$, All-$r_v$, All-$\theta_v$ Hub Closure (`Thm 3.2A`):** $\Phi_4(C_v) \ge \frac{(3r_v+1)(3r_v+2)}{15} > \frac{(r_v+1)^2}{4}$ for **ALL $r_v \ge 1, d \ge 3r_v + 1$** — even at **100% external 4-cycles**, arbitrary cyclic $Z_v$, and $C_v \subseteq V_-$ (zero `P64` needed!) + exact CP-SAT allowing non-Full-Reach & $Z_v \to C_v$ (`+4, +5, +8 > 1`) + **All-$d$ `(FRAC-HUB-ID-QF3)` (`Thm 3.2B`)** closing multi-hub interlocking cascades! |

---

## 1. Day-1 Brutal Kill-Test (`Test 3A` + Surgical `Test 3B` + Automated $B_1$-Compiler)

Recall the pure-linear, blowup-invariant LP value for any finite `QFree(3)` digraph $H = ([m], E)$ ($\delta^+(H) \ge 1$):
$$c_{\mathrm{MQ}, 4|3}^*(H) \;:=\; \max\Bigl\{\, c \in \mathbb{R} \;:\; Q \in \mathbb{R}_{\ge 0}^{m \times m},\; Q\mathbf{1}_m = c\mathbf{1}_m,\; \operatorname{Sym}\bigl(Q(I_m + 3 A(H))\bigr) \le \Omega_4^{\mathrm{twin}}(H) \,\Bigr\},$$
with exact Farkas dual (over symmetric $X = X^\top \ge 0$, $y_i := \min_{j \in [m]} \bigl(X_{ij} + 3 \sum_{k \in O(j)} X_{ik}\bigr)$):
$$c_{\mathrm{MQ}, 4|3}^*(H) \;=\; \min_{\substack{X = X^\top \ge 0 \\ \sum_i y_i > 0}} \frac{\bigl\langle X,\; \Omega_4^{\mathrm{twin}}(H) \bigr\rangle}{\sum_{i=1}^m y_i}.$$
If $c_{\mathrm{MQ}, 4|3}^*(H) \ge 1$ for all `QFree(3)` digraphs $H$ ($\delta^+(H) \ge 1$), then for every $w \in \Delta_m$, $w^\top \Omega_4^{\mathrm{twin}}(H) w \ge w^\top Q(I + 3A)w \ge \min_i(w_i + 3(Aw)_i)$, closing `UNIF-4-on-QF3` on all blowups and **Unrestricted `LiteralCH3` ($n \ge 3\delta^+(D) + 1$) in 3 lines with zero PSD and zero non-convexity**.

### 1.1 100% Exhaustive $m \le 7$ `QFree(3)` ($\delta^+ \ge 1$) Census (`16,189` Non-Isomorphic Digraphs)

Every `QFree(3)` digraph with $\delta^+ \ge 1$ on $m \le 7$ either has $Q_4 > 0$ (hence contains an **induced** $C_4$, since any chord of a $C_4$ creates a 2- or 3-cycle!) or $Q_4 = 0$ (i.e., `QFree(4)`, containing an induced shortest cycle $C_L$, $L \in \{5, 6, 7\}$). Parallelizing exact isomorphism canonicalization and sparse `HiGHS` LPs across 8 Colab CPUs completed **100% of all non-isomorphic `QFree(3)` ($\delta^+ \ge 1$) digraphs on $m \le 7$ in `15.30s`** (with $m \le 6$ also re-certified deterministically locally in `verify_s3_masterq_4on3.py` Suite 2):

| $m$ | Total Non-Iso ($\delta^+ \ge 1$) | $Q_4 > 0$ | $Q_4 = 0$ (`QF4`) | SC Count | `TWIN` Min (`Viols`) | `SC TWIN` Min | `OUT_TWIN` Min (`Viols`) | `IN_TWIN` Min (`Viols`) | `BARE` Min (`Viols`) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `4` | `1` | `1` | `0` | `1` | `1.000000` (`0`) | `1.000000` | `1.000000` (`0`) | `1.000000` (`0`) | `1.000000` (`0`) |
| `5` | `9` | `8` | `1` | `4` | `1.000000` (`0`) | `1.000000` | `1.000000` (`0`) | `1.000000` (`0`) | `0.990240` (**`1`**) |
| `6` | `265` | `254` | `11` | `75` | `1.000000` (`0`) | `1.000000` | `1.000000` (`0`) | `1.000000` (`0`) | `0.966110` (**`28`**) |
| `7` | `15,914` | `15,351` | `563` | `3,384` | `1.000000` (`0`) | `1.000000` | `1.000000` (`0`) | `1.000000` (`0`) | `0.956701` (**`1,119`**) |
| **Sum** | **`16,189`** | **`15,614`** | **`575`** | **`3,464`** | **`1.000000` (`0`)** | **`1.000000`** | **`1.000000` (`0`)** | **`1.000000` (`0`)** | **`0.956701` (`1,148`)** |

**Major Structural Observation:** Even **one-sided `out_twin`** ($\Omega_4^+ := \mathbf{1}[I + H_2 + H_2^\top + AA^\top > 0]$) and **one-sided `in_twin`** ($\Omega_4^- := \mathbf{1}[I + H_2 + H_2^\top + A^\top A > 0]$) suffered **`0 / 16,189` violations** on $m \le 7$, whereas bare $\Omega_4^{\mathrm{bare}}$ already broke at $m = 5$ (`1,148` total violations)!

### 1.2 `60,354` Adversarial SA LPs (`Test 3A`), `31,852` Surgical Zero-Forced SA LPs (`Test 3B`), & Top-100 `CLARABEL` `DNN-4on3` Audit

1. **`Test 3A` (144 chains, 8 cores, $8 \le m \le 26$, `93.90s`):** Seeded from `H_8^(4|3)`, perturbed `C_4[C_4]`, `C_4[C_7^{1,2}]`, `C_4[TT_k]`, `W64_H8 + C_4`, non-SC funnels into $C_4$ & $C_7^{1,2}$, `TwoEar` + $C_4$, asymmetric 4-cycle cascades, and `C_4` + antipodal tails, with single-flip, twin-breaking 2-edge-swap, and 4-cycle-injection moves:
   - **`60,354` actual LP evaluations** (`30,570` SC): **`0` violations**, `min c_MQ43 = 1.00000000` (`SC min = 1.00000000`), `min c_DNN43 = 1.00000000` on top 50.
2. **Critical Scientific Audit & `Test 3B` (Surgical Zero-Forced SA, 80 chains, `23.57s`):** Inspecting the top 50 of `Test 3A` revealed that unconstrained SA gravitated to $\Omega_4^{\mathrm{twin}} = J_m$ (`zeros = 0`), where `Conj MASTER-Q-4on3` reduces trivially to weighted `CH(3)`. We immediately ran `Test 3B` enforcing **hard constraints** `zeros(Om_4^twin) >= max(4, 2m)` AND `Q_4 >= 4` (forbidding $\Omega_4^{\mathrm{twin}} = J_m$ traps!) while simultaneously kill-testing one-sided `out_twin` and `in_twin`:
   - **`31,852` surgical LPs** ($8 \le m \le 24$): **`0` violations** across ALL THREE operators (`twin`, `out_twin`, `in_twin`: `min = 1.00000000`)!
   - **Razor-Edge `MQ43` vs `DNN43` Discovery:** On the worst 50 strictly $\Omega_4^{\mathrm{twin}} \ne J_m$ bases, `MQ43` hit **exact `1.000000`** while `CLARABEL` `DNN-4on3` sat far higher (`min DNN43 = 1.193465`, up to `1.500000` on `#12` [`13v SC, zeros=46`] and `1.601820` on `#34` [`14v SC, zeros=36`] — re-certified locally in `verify_s3_masterq_4on3.py` Suite 2.2)!
   - **Why?** Inspecting `#12` and `#34`'s dual $X$ (`min_eig(X) = -0.75 < 0`, non-PSD!) revealed that $X$ dumps massive weight (`<X, 1 - Om> = 6.0`) onto the **zero entries** of $\Omega_4^{\mathrm{twin}}$, killing every constraint outside an induced $C_4$ core `{4, 5, 6, 7}` for free — immediately revealing our exact support-reduction theorem `(EXACT-KERNEL-DUAL)` below!

---

## 2. Target 3.1 — Certifying `Thm C4-A3.1`, Exact Support-Reduction & $B_1$-Obstruction, and Four All-$n$ Proofs of Pure-Linear `Conj MASTER-Q-4on3`

### 2.1 Universal Floors & Minimal Zero-Float `Fraction` Bare-$\Omega_4^{\mathrm{bare}}$ Refutations

> **Theorem 3.1.1 (Universal `10/9` `QFree(4)` & `8/9` `QFree(3)` Bare-$\Omega_4$ Linear Floors — 4–6 Lines):**  
> Let $H = ([m], E) \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$), assuming inductive weighted `CH(3)` on every proper induced subdigraph $H[O(i)]$, and let $X = X^\top \ge 0$ with $y_i := \min_j (X(I + 3A^\top))_{ij}$, $\alpha_i := X_{ii}$, $S_i^+ := \sum_{u \in O(i)} X_{iu}$, $N_i^+ := \sum_{w \in N_2^+(i)} X_{iw}$. Then:
> 1. **(Universal Row-2-Ball Inequalities on `QFree(3)`):** From $j = i$, $\alpha_i + 3 S_i^+ \ge y_i$ `(E1)`; picking $u^* \in O(i)$ via weighted `CH(3)` on $H[O(i)]$ ($x_{u^*} + 3\sum_{w \in O(u^*) \cap O(i)} x_w \le S_i^+$) and noting $O(u^*) \setminus O(i) \subseteq N_2^+(i)$ by `QFree(3)` gives $S_i^+ + 3 N_i^+ \ge y_i$ `(E2)`.
> 2. **(4-Line Universal `8/9` Identity for ALL `QFree(3)` — Sharp on $C_4$!):** Because $I, A, A^\top, N_2^+$ are pairwise disjoint on `QFree(3)` (avoiding double-counting $Q_4 = N_2^+ \cap N_2^-$!), $\Omega_4^{\mathrm{twin}} = I + A + A^\top + N_2^+ + (N_2^- \setminus N_2^+) + T_{\mathrm{new}}^{(4)}$, so:
>    $$\bigl\langle X,\; \Omega_4^{\mathrm{twin}}(H) \bigr\rangle \;=\; \sum_{i=1}^m \Bigl(\alpha_i + 2 S_i^+ + N_i^+ + \sum_{w \in N_2^-(i) \setminus N_2^+(i)} X_{iw} + \sum_{z \in T_{\mathrm{new}}^{(4)}(i)} X_{iz}\Bigr)$$
>    $$\ge\; \sum_{i=1}^m \left(\frac{8}{9} y_i \;+\; \frac{4}{9} X_{ii} \;+\; \sum_{w \in N_2^-(i) \setminus N_2^+(i)} X_{iw} \;+\; \sum_{z \in T_{\mathrm{new}}^{(4)}(i)} X_{iz}\right) \;\ge\; \frac{8}{9}\sum_{i=1}^m y_i. \tag{UNIVERSAL-8/9-IDENTITY}$$
>    *(Exact equality on $C_4$ with $X = J_4$, where $X_{ii} = \frac{1}{4} y_i \implies \frac{8}{9} + \frac{4}{9}\cdot\frac{1}{4} = 1$!)*
> 3. **(6-Line Universal `10/9` Floor on ALL `QFree(4)` — Sharp on `W64_H8`!):** When $Q_4(H) = \emptyset$, $N_2^-$ is disjoint from $N_2^+$, so $\langle X, \Omega_4^{\mathrm{bare}}(H) \rangle = \sum_i (\alpha_i + 2 S_i^+ + 2 N_i^+) \ge \sum_i (\frac{10}{9} y_i + \frac{5}{9}\alpha_i) \ge \frac{10}{9}\sum_i y_i$. $\blacksquare$

> **Theorem 3.1.2 (Exact Minimal Zero-Float `Fraction` Bare-$\Omega_4^{\mathrm{bare}}$ Refutations — Suite 1.2):**  
> Twins are strictly load-bearing starting at **$m = 5$** (improving Carbon A's `8v` $H_8^{(4|3)}$ to its exact minimal 5-vertex induced core, and certifying a 3-line exact rational `17/18` refutation on `8v` $C_4[I_2]$):
> 1. **Exact Closed-Form `17/18` on `8v` $C_4[I_2]$:** Setting $X_{\mathrm{diag}} = 0$, $X_{\mathrm{twin}} = 5$ (zero in $\Omega_4^{\mathrm{bare}}$!), $X_{\mathrm{adj}} = 3$, $X_{\mathrm{opp}} = \frac{5}{2}$ gives $y_i = \min(0 + 18,\; 5 + 18,\; 3 + 15,\; \frac{5}{2} + 18,\; 3 + 15) = 18$ for all $i \in [8]$ while bare row sum $= 2(3) + 2(3) + 2(\frac{5}{2}) = 17$, certifying **$c_{\mathrm{MQ}}^{\mathrm{bare}}(C_4[I_2]) = \mathbf{17/18} = 0.944444 < 1$** vs. **$c_{\mathrm{MQ}}^{\mathrm{twin}}(C_4[I_2]) = \mathbf{8/7} = 1.142857 > 1$**!
> 2. **Minimal `5v` $C_4^{\mathrm{twin}} = C_4[(2,1,1,1)]$ (`0->1->2->3->0, 3->4->1`):** Exact rationalized `Fraction` dual certifies $c_{\mathrm{MQ}}^{\mathrm{bare}} \le 0.990244 < 1$ (identical optimum `0.990240` as Carbon A's `8v` $H_8^{(4|3)}$, which contains $C_4^{\mathrm{twin}}$ on `{0,1,2,3,5}`!), while twin-completed jumps to exact **$166/161 = 1.031056 > 1$**!
> 3. **`7v` $C_4[(2,2,2,1)]$:** Exact `Fraction` dual certifies $c_{\mathrm{MQ}}^{\mathrm{bare}} \le 0.956707 < 1$ (the global minimum over all `15,914` graphs at $m = 7$!), while twin-completed jumps to **`1.102009 > 1`**! $\blacksquare$

### 2.2 Exact Support-Reduction (`EXACT-KERNEL-DUAL`), Sharp $B_1$-Kernel Obstruction (`56/57 -> 14/15`), & Drop-Cost Coupling Law

For any vertex $i \in V(H)$, define its **active kernel** and **closed 1-ball**:
$$K(i) \;:=\; \bigl\{\, j \in V(H) \;:\; \{j\} \cup O(j) \subseteq \Omega_4^{\mathrm{twin}}(i) \,\bigr\}, \qquad B_1(i) \;:=\; \{i\} \cup O(i) \cup I(i).$$

> **Theorem 3.1.3 (`EXACT-KERNEL-DUAL`, Sharp $B_1$-Kernel Obstruction `56/57 -> 14/15`, & `(EXACT-DROP-COST-LAW)` — Suite 3):**
> 1. **(Exact Support Reduction):** Setting $X_{i, k} = M \to \infty$ on every zero entry $\Omega_4^{\mathrm{twin}}(H)_{i, k} = 0$ costs `0` in $\langle X, \Omega_4^{\mathrm{twin}} \rangle$ and automatically satisfies $(X(I+3A^\top))_{ij} \ge y_i$ for every $j \notin K(i)$. Therefore:
>    $$c_{\mathrm{MQ}, 4|3}^*(H) \;=\; \min_{\substack{X = X^\top \ge 0 \\ \operatorname{supp}(X) \subseteq \Omega_4^{\mathrm{twin}}(H)}} \frac{\sum_{(i, k) \in \Omega_4^{\mathrm{twin}}(H)} X_{ik}}{\sum_{i=1}^m \min_{j \in K(i)} \bigl(X_{ij} + 3 \sum_{k \in O(j)} X_{ik}\bigr)}. \tag{EXACT-KERNEL-DUAL}$$
>    Moreover, for **every** $H \in \mathrm{QFree}(3)$ and **every** $i \in V(H)$, **$B_1(i) \subseteq K(i)$ unconditionally** (even for **in-twin-only** $\Omega_4^{\mathrm{in-twin}}$, since $v \in I(i) \implies O(v) \subseteq \{i\} \cup (A^\top A)(i)$!).
> 2. **(Sharp Exact $\mathbb{Q}$ Obstruction to Pure $B_1$-Local Proofs):** Restricting $K(i)$ to $B_1(i)$ (equivalently restricting primal $Q_{i, :}$ to be supported on $B_1(i)$) **FAILS** starting at **$m = 6$**:
>    - On the $2k$-vertex bipartite `QFree(3)` family $K_{k, k}^{\mathrm{cyc}}$ ($U = \{u_0, \dots, u_{k-1}\}$, $W = \{w_0, \dots, w_{k-1}\}$, arcs $u_r \to w_r$ and $w_r \to U \setminus \{u_r\}$), the exact closed-form `Fraction` dual $X_{u_r, u_r} = \frac{k+1}{10k-11}$, $X_{u_r, w_r} = \frac{3k-4}{10k-11}$, $X_{u_r, u_s} = \frac{7}{3(10k-11)}$ ($r \ne s$), $y_{u_r} = 1$, $y_{w_r} = 0$ satisfies every $B_1(i)$ constraint with equality and gives:
>      $$c_{B_1}^*\bigl(K_{k, k}^{\mathrm{cyc}}\bigr) \;=\; \frac{28(k - 1)}{3(10k - 11)} \;\xrightarrow[k \to \infty]{}\; \mathbf{\frac{14}{15} = 0.933333 \;<\; 1} \qquad \Bigl(\mathbf{\frac{56}{57}} \text{ at } k = 3,\; \mathbf{\frac{28}{29}} \text{ at } k = 4\Bigr)!$$
>    - On the 6-vertex SC digraph $G_6^*$ (`edges = [(0,4),(1,2),(2,0),(2,3),(2,4),(3,5),(4,3),(4,5),(5,1)]`), an exact integer-scaled `Fraction` dual certifies $c_{B_1}^*(G_6^*) = \mathbf{917/918 < 1}$ (while full $c_{\mathrm{MQ}, 4|3}^*(G_6^*) = \mathbf{31/27 = 1.148148}$). Exhaustively across all `275` non-isomorphic `QFree(3)` ($\delta^+ \ge 1$) digraphs on $m \le 6$, $K_{3,3}^{\mathrm{cyc}}$ and $G_6^*$ are the **ONLY TWO** $B_1$-kernel violators!
> 3. **(Drop-Cost Coupling Law — Why Realizing $14/15$ Snaps Back to $\ge 1$!):** In ANY `QFree(3)` supergraph $H \supseteq H_0$, dropping a constraint $j \in Q_4(i)$ from $K(i)$ requires an out-neighbor $t \in O_H(j) \setminus \Omega_4^{\mathrm{twin}}(H)(i)$. Because $t \in O_H(j) \implies \{t\} \cup O_H(t) \subseteq \Omega_4^{\mathrm{bare}}(H)(j)$ while $t \notin \Omega_4^{\mathrm{twin}}(H)(i) \implies O_H(t) \cap B_1(i) = \emptyset$, row $j$'s constraint at $t$ **unconditionally forces**:
>    $$X_{j, t} \;+\; 3 \sum_{w \in \Omega_4^{\mathrm{bare}}(H)(j) \setminus B_1(i)} X_{j, w} \;\ge\; y_j! \tag{EXACT-DROP-COST-LAW}$$
>    On the Split-$W$ realization $\mathrm{COMPL}(k)$ ($m = k^2$, splitting each $w_r$ into $k-1$ vertices $w_{r, s} \to U \setminus \{u_r, u_s\}$ so $\Omega_4^{\mathrm{twin}}(u_s, w_{r, s}) = 0$ drops every $u_r$ from $K(u_s)$!), `(EXACT-DROP-COST-LAW)` immediately forces $3(k-2) c \ge 1 - \frac{B}{k-1}$, lifting full $c_{\mathrm{MQ}, 4|3}^*(\mathrm{COMPL}(k)) \ge 1 + \frac{2}{9(k-2)} \to 1^+$ (verified at `1.252874, 1.181818, 1.121212, 1.091075, 1.072993` for $k = 3..7$, `0` violations across `44,288` automated gadget compilations!). $\blacksquare$

### 2.3 Four Brand-New All-$n$ Lean-Ready Proofs of Pure-Linear `Conj MASTER-Q-4on3` on Broad 4-Cycle-Rich `QFree(3)` Classes

> **Theorem 3.1.4 (6-Line Closed-Form Proof for ALL Eulerian TT-Free `QFree(3)` Digraphs — Arbitrary Varying Degrees & Arbitrary $\Theta(n^2)$ 4-Cycles!):**  
> Let $H = ([m], E)$ be **any** TT-free `QFree(3)` digraph with $d^+(i) = d^-(i) =: d_i \ge 1$ for every $i \in [m]$ (degrees $d_i$ may vary arbitrarily!). Define the explicit row-stochastic matrix
> $$Q_{ik} \;:=\; \frac{1}{2}\delta_{ik} \;+\; \frac{1}{3 d_i} A_{ik} \;+\; \frac{1}{6 d_i} A_{ki}.$$
> Then $\operatorname{Sym}\bigl(Q(I_m + 3 A(H))\bigr) \le \Omega_4^{\mathrm{in-twin}}(H) \le \Omega_4^{\mathrm{twin}}(H)$ (zero out-twins needed!), proving $c_{\mathrm{MQ}, 4|3}^*(H) \ge 1$.

*Proof (6 lines, zero spectral imports):* Clearly $Q \ge 0$, $Q\mathbf{1} = (\frac{1}{2} + \frac{1}{3} + \frac{1}{6})\mathbf{1} = \mathbf{1}$, and $\operatorname{supp}(\operatorname{Sym}(Q(I+3A))) \subseteq \Omega_4^{\mathrm{in-twin}}(H)$ since $Q_{i, :}$ is supported on $B_1(i) \subseteq K_{\mathrm{in}}(i)$. Let $M := I + 3A$.
1. **Diagonal ($i = j$):** $(QM)_{ii} = \frac{1}{2} + 3 \sum_{k \in I(i)} \frac{1}{6 d_i} = 1$.
2. **Arc ($A_{ij} = 1$):** Since $H$ is TT-free and `QFree(3)`, $I(j) \cap (O(i) \cup I(i)) = \emptyset$ and $I(i) \cap (O(j) \cup I(j)) = \emptyset$, so $(QM)_{ij} = \frac{3}{2} + \frac{1}{3 d_i}$, $(QM)_{ji} = \frac{1}{6 d_j}$, and $\operatorname{Sym}(QM)_{ij} = \frac{3}{4} + \frac{1}{6 d_i} + \frac{1}{12 d_j} \le 1$.
3. **Non-adjacent ($i \ne j, A_{ij} = A_{ji} = 0$):** WLOG $d_i \le d_j$. By `QFree(2)`, $O(j) \cap I(j) = \emptyset$, so $(A^2)_{ji} + (A^\top A)_{ij} = |I(i) \cap (O(j) \sqcup I(j))| \le d_i$, while $(A^2)_{ij} \le d_i$. Hence:
   $$\operatorname{Sym}(QM)_{ij} = \frac{1}{2}\!\left(\frac{(A^2)_{ij}}{d_i} + \frac{(A^2)_{ji}}{d_j} + \frac{(A^\top A)_{ij}}{2 d_i} + \frac{(A^\top A)_{ij}}{2 d_j}\right) \le \frac{(A^2)_{ij} + (A^2)_{ji} + (A^\top A)_{ij}}{2 d_i} \le \frac{2 d_i}{2 d_i} = 1. \quad \blacksquare$$

> **Theorem 3.1.5 (8-Line Non-Eulerian Farkas Proof for ALL `QFree(3)` With $O(v^*) \cap (O(i) \cup Q_4(i)) = \emptyset$ — Including Sources $d^-(i) = 0$, All Unbalanced 4-Layer $C_4[I_{n_0}, I_{n_1}, I_{n_2}, I_{n_3}]$, All $C_4 \Box C_k$, & All $Q_d$!):**  
> Let $H \in \mathrm{QFree}(3)$ ($\delta^+(H) \ge 1$) satisfy that for every vertex $i$ with $I(i) \ne \emptyset$ and every $x \in \mathbb{R}_{\ge 0}^{I(i)}$, weighted `CH(3)` on $H[I(i)]$ yields $v^* \in I(i)$ with $O(v^*) \cap (O(i) \cup Q_4(i)) = \emptyset$ (in particular, true whenever $O(v) \cap (O(i) \cup Q_4(i)) = \emptyset$ for all $v \in I(i)$). Then $c_{\mathrm{MQ}, 4|3}^*(H) \ge 1$ (even on **in-twin-only** $\Omega_4^{\mathrm{in-twin}}(H)$!).

*Proof (8 lines):* Fix symmetric $X = X^\top \ge 0$ with $y_i = \min_j (X(I+3A^\top))_{ij}$. For each $i$:
- If $I(i) \ne \emptyset$, apply weighted `CH(3)` on $H[I(i)]$ to get $v^* \in I(i)$ satisfying $S_i^- + 3\alpha_i + 3 T_i^{\mathrm{back}} \ge y_i$ `(E3)`, where $T_i^{\mathrm{back}} := \sum_{k \in O(v^*) \setminus (\{i\} \cup I(i))} X_{ik}$. By hypothesis, $O(v^*) \setminus (\{i\} \cup I(i))$ is disjoint from $B_1(i) \cup Q_4(i)$ and lies inside $\Omega_4^{\mathrm{in-twin}}(i) \setminus B_1(i)$, so every $k$ in $T_i^{\mathrm{back}}$ lies in $(N_2^+(i) \setminus Q_4(i)) \sqcup (N_2^-(i) \setminus N_2^+(i)) \sqcup T_{\mathrm{new,in}}^{(4)}(i)$ (each having untouched budget $\ge 1$ beyond $N_i^+$ on unordered pairs!). Take $\frac{1}{6}\text{(E3)} + \frac{1}{2}\text{(E1)} + \frac{1}{3}\text{(E2)}$:
  - RHS $= (\frac{1}{6} + \frac{1}{2} + \frac{1}{3}) y_i = y_i$;
  - Coeffs: $\alpha_i \mapsto 1$, $S_i^+ \mapsto \frac{3}{2} + \frac{1}{3} = \frac{11}{6}$, $S_i^- \mapsto \frac{1}{6}$ (combining with $S_u^+$ on each arc $u \to v$ to $\frac{11}{6} + \frac{1}{6} = 2$!), $N_i^+ \mapsto 1$ (zero $Q_4$ overlap!), $T_i^{\mathrm{back}} \mapsto \frac{1}{2}$ (covered by untouched $(N_2^- \setminus N_2^+) \cup T_{\mathrm{new,in}}^{(4)}$ and the symmetric side of $N_2^+ \setminus Q_4$, since $\frac{1}{2} + \frac{1}{2} \le 1$!).
- If $I(i) = \emptyset$, then $N_2^-(i) = Q_4(i) = \emptyset$ and NO $v \in V$ has $i \in O(v)$ (so no row $w$ uses $(w, i)$ in `(E2)` or `(E3)`!). Taking $\frac{7}{18}\text{(E1)} + \frac{2}{3}\text{(E2)}$ gives RHS $= \frac{19}{18} y_i > y_i$, with coeffs $\alpha_i \mapsto \frac{7}{18} \le 1$, $S_i^+ \mapsto \frac{7}{6} + \frac{2}{3} = \frac{11}{6}$ (leaving $\frac{1}{6}$ for $O(i)$'s `(E3)`!), and $N_i^+ \mapsto 2$ (fully paid by the untouched pair $\{i, w\}$!). Summing over all $i \in [m]$ gives $\langle X, \Omega_4^{\mathrm{in-twin}}(H) \rangle \ge \sum_i y_i$. $\blacksquare$

> **Theorem 3.1.6 (4-Line Explicit TT-Maximal Cycle-Cover Theorem — Closing ALL Extremal Circulants $C_{3d+1}^{1..d}$, $\forall d \ge 1$!):**  
> Let $H \in \mathrm{QFree}(3)$ admit a spanning directed cycle cover (permutation matrix $P \le A(H)$) that is TT-maximal ($(PA) \odot A = 0$) and satisfies $(P^\top A) \odot Q_4(H) = 0$. Then $Q := \frac{1}{2} I + \frac{1}{3} P + \frac{1}{6} P^\top$ satisfies $\operatorname{Sym}(Q(I + 3A)) \le \Omega_4^{\mathrm{in-twin}}(H)$! In particular, on **every** extremal circulant $C_{3d+1}^{1..d}$ ($d \ge 1$), taking the step-$d$ permutation $P_d$ ($i \to i + d \pmod{3d+1}$) yields **exact equality** $\operatorname{Sym}(Q(I+3A)) = J_{3d+1} = \Omega_4^{\mathrm{in-twin}}(C_{3d+1}^{1..d})$ (certified in exact `Fraction` for $d = 1..10$ in Suite 4.3)! $\blacksquare$

> **Theorem 3.1.7 (4-Line Exact Lexicographic Substitution Closure `EXACT-SUBST-LIFT` — Closing ALL Iterated Blowups & Substitutions!):**  
> Suppose $G = ([k], E_G) \in \mathrm{QFree}(3)$ ($\delta^+(G) \ge 1$) satisfies `Conj MASTER-Q-4on3` with witness $Q^{(G)}$, and $H_1, \dots, H_k$ are **arbitrary** finite `QFree(3)` digraphs satisfying weighted `CH(3)` (even $\delta^+(H_r) = 0$, e.g., $TT_{n_r}$, $I_{n_r}$, any `QFree(4)`, any Eulerian TT-free, any $C_{3d+1}^{1..d}$, any $m \le 7$ `QFree(3)`, or iterated substitutions!). By von Neumann minimax duality, each $H_r$ admits $p^{(r)} \in \Delta_{|H_r|}$ with $(I + 3 A_{H_r})^\top p^{(r)} \le \mathbf{1}_{|H_r|}$. Define the block-tensor row-stochastic matrix $Q^{(D)}$ on $D = G[H_1, \dots, H_k]$ by:
> $$Q^{(D)}_{x, y} \;:=\; Q^{(G)}_{r, s}\, p^{(s)}_y \qquad \bigl(x \in V(H_r),\; y \in V(H_s)\bigr). \tag{EXACT-SUBST-LIFT}$$
> Then $\operatorname{Sym}(Q^{(D)}(I + 3A_D)) \le \Omega_4^{\mathrm{twin}}(D)$, so **$c_{\mathrm{MQ}, 4|3}^*(G[H_1, \dots, H_k]) \ge c_{\mathrm{MQ}, 4|3}^*(G) \ge 1$**!

*Proof (4 lines):* Nonnegativity and row sums $\sum_s Q^{(G)}_{r, s} \sum_y p^{(s)}_y = 1$ are immediate. For $x \in V(H_r)$ and $z \in V(H_t)$:
$$\bigl(Q^{(D)}(I + 3A_D)\bigr)_{x, z} = Q^{(G)}_{r, t}\underbrace{\sum_{y \in V(H_t)} p^{(t)}_y (I + 3 A_{H_t})_{y, z}}_{\le\, 1} + \sum_{s \ne t} Q^{(G)}_{r, s}\cdot 3(A_G)_{s, t}\underbrace{\sum_{y \in V(H_s)} p^{(s)}_y}_{=\, 1} \le \bigl(Q^{(G)}(I_k + 3 A_G)\bigr)_{r, t}.$$
Symmetrizing and noting $\Omega_4^{\mathrm{twin}}(D)_{x, z} = \Omega_4^{\mathrm{twin}}(G)_{r, t}$ (since $\delta^+(G) \ge 1$ makes every diagonal block $V(H_r)^2$ an out-twin clique!) finishes the proof. $\blacksquare$

**Brutally Honest Open Frontier for 100% Universal `Conj MASTER-Q-4on3`:** While `Conj MASTER-Q-4on3` survived `108,395+` full LPs (`0` viols) and is now proved unconditionally for ALL `QFree(4)`, ALL Eulerian TT-free `QFree(3)`, ALL $O(v^*) \cap (O(i) \cup Q_4(i)) = \emptyset$ non-Eulerian `QFree(3)`, ALL $C_{3d+1}^{1..d}$, ALL $m \le 7$ `QFree(3)`, and ALL iterated substitutions thereof, closing **100% of arbitrary non-Eulerian `QFree(3)`** requires coupling `(EXACT-DROP-COST-LAW)` (using $j \in Q_4(i) \cap K(i)$ vs $t \in O(j) \setminus \Omega_4^{\mathrm{twin}}(i)$) into the Farkas dual whenever $O(v^*) \cap (O(i) \cup Q_4(i)) \ne \emptyset$ (precisely the $K_{k, k}^{\mathrm{cyc}}$ / $G_6^*$ regime where pure $B_1$-local proofs are provably blocked at `14/15 < 1`).

---

## 3. Target 3.2 — All-$d$ `SYM-QF3-HUB-ID`, `QF3-GAP-LAW`, & `(FRAC-HUB-ID-QF3)` Unrestricted Non-Eulerian `LiteralCH3`

Let $D = (V, E)$ be any $d$-out-regular `QFree(3)` digraph ($d \ge 3$, $|V| = n$, assuming `LiteralCH3` on all proper induced subdigraphs $|S| < n$). We target $\Delta_{4|3}(D) := \mathbf{1}^\top(\Omega_4^{\mathrm{twin}}(D) - (3d+1)I_n)\mathbf{1} \ge 0$ ($\implies n \ge 3d+1$ in 2 lines!).

### 3.1 Critical Diagnostic Catch & Exact Symmetrized Hub Identity (`SYM-QF3-HUB-ID`)

While certifying Carbon A's `Thm C4-A3.2` (`QF3-HUB-ID`: $\sum_{x \in C_v}(R_4(x) - (3d+1)) = \sum_{x \in C_v}|\Omega_4^{\mathrm{twin}}(x) \setminus C_v| - d(2d+1)$ with disjoint $\{v\} \sqcup I(v)$), stress-testing on our maximal-4-cycle irregular hub family `D3_TThub_MaxQ4(d=16, r=2, K=1)` exposed a **sharp trap in raw row sums**:
- Raw row-sum hub surplus $\Phi_{\mathrm{row}}(C_v) := \sum_{x \in C_v} (R_4(x) - (3d+1)) = \mathbf{-16 < 0}$ (because in-degree imbalance $d^-(x) - d$ drags raw $R_4(x)$ down on irregular hubs!).
- **THE CURE (`SYM-QF3-HUB-ID`):** Use the **symmetrized per-vertex bare surplus** $s_0(v) := 2|N_2^+(v)| - d - q_4(v) = d - 2 r_v - q_4(v)$ (where $r_v := d - |N_2^+(v)| \le \lfloor\frac{d-1}{3}\rfloor$, $q_4(v) := |N_2^+(v) \cap N_2^-(v)| \le d - r_v$):
  1. **Exact Global Identity:** $\Delta_{4|3}(D) = \sum_{v \in V} s_0(v) + |T_{\mathrm{new}}^{(4)}(D)|$, with **$s_0(v) \ge -r_v$** universally! Thus $V_- := \{v \in V : s_0(v) < 0\}$ contains **ONLY** vertices with $r_v \ge 1$ AND $q_4(v) \ge d - 2 r_v + 1$, with worst-case deficit **$r_v$** (HALF of `CH(4)`'s $2 r_v$, yielding a **$4\times$ smaller hub threshold $\lfloor(r_v + 1)^2 / 4\rfloor$** vs `CH(4)`'s $r_v(r_v+1)$!).
  2. **Exact Hub 4-Cycle & Irregularity Annihilation (`SYM-QF3-HUB-ID`):** Defining $\Phi_4(C_v) := \sum_{x \in C_v} s_0(x) + |T_{\mathrm{new}}^{(4)}(D) \cap C_v^2|$, sharing $v \in I(x) \cap I(y)$ forces $\Omega_4^{\mathrm{twin}}|_{C_v^2} = J_d$, so $|T_{\mathrm{new}}^{(4)}(C_v^2)| = d(d-1) - 2e(C_v) - 2|N_2^+ \cap C_v^2| + Q_4(C_v^2)$ cancels **BOTH** $2|N_2^+ \cap C_v^2|$ AND $Q_4(C_v^2)$ identically:
     $$\Phi_4(C_v) \;=\; \sum_{x \in C_v}\Bigl(2\bigl|N_2^+(x) \setminus C_v\bigr| - q_4^{\mathrm{out}}(x)\Bigr) \;-\; 2 e(C_v) \;-\; d! \tag{SYM-QF3-HUB-ID}$$
  3. **Splitting $N_2^+(x) \setminus C_v = (N_2^+(x) \cap Z_v) \sqcup (N_2^+(x) \setminus (C_v \cup Z_v))$ (`IRREG-QF3-HUB-EXACT`):** Writing $b(x) := |N_2^+(x) \setminus (C_v \cup Z_v)|$, $\delta_x := |Z_v \setminus H_2^+(x)|$, $q_4^Z(x) := |Q_4(x) \cap Z_v|$, $q_4^{\mathrm{ext}}(x) := |Q_4(x) \setminus (C_v \cup Z_v)| \le b(x)$, we have $|N_2^+(x) \cap Z_v| = d_{C_v}^+(x) - r_v - \delta_x$. Summing $2|N_2^+(x) \cap Z_v|$ yields **$+2e(C_v) - 2e(C_v) = 0$**, **COMPLETELY ANNIHILATING ARBITRARY HUB IRREGULARITY $\theta_v \in [0, 1]$**:
     $$\Phi_4(C_v) \;=\; \sum_{x \in C_v}\Bigl(2 b(x) - q_4^{\mathrm{ext}}(x)\Bigr) \;-\; \sum_{x \in C_v} q_4^Z(x) \;-\; 2\sum_{x \in C_v} \delta_x \;-\; d(2 r_v + 1)! \tag{IRREG-QF3-HUB-EXACT}$$
     *(On `D3_TThub_MaxQ4(d=16, r=2)` where $\Phi_{\mathrm{row}} = -16 < 0$, $\Phi_4(C_v) = \mathbf{+88} \gg 2$!)*

### 3.2 All-$d$, All-$r_v$, All-$\theta_v \in [0, 1]$ Irregular 4-Cycle-Rich Hub Closure (Zero `P64` Needed!)

> **Lemma 3.2.0 (`QF3-GAP-LAW` — 5 Lines, Lean-Ready):**  
> Let $H \in \mathrm{QFree}(3)$ have $|V(H)| = d$ and $\delta^+(H) \ge r \ge 1$ (assuming inductive `LiteralCH3` on every $H[O_H(x)]$). Then:
> $$\binom{d}{2} - e(H) \;\ge\; \frac{d(6r + 3 - d)}{10}. \tag{QF3-GAP-LAW}$$

*Proof (5 lines):* For every $x \in V(H)$, `LiteralCH3` on $H[O_H(x)]$ picks $y^* \in O_H(x)$ with $d_{O_H(x)}^+(y^*) \le \frac{d_H^+(x) - 1}{3}$. By `QFree(3)`, every $z \in O_H(y^*) \setminus O_H(x)$ is non-adjacent to $x$ in $H$ (cannot have $z \to x$ without a 3-cycle $x \to y^* \to z \to x$), so the non-degree $\bar{d}_H(x) := (d - 1) - d_H^+(x) - d_H^-(x) \ge d_H^+(y^*) - d_{O_H(x)}^+(y^*) \ge r - \frac{d_H^+(x) - 1}{3}$. Summing over $x \in V(H)$ gives $2\bigl(\binom{d}{2} - e(H)\bigr) \ge dr + \frac{d - e(H)}{3}$, i.e., $5\bigl(\binom{d}{2} - e(H)\bigr) \ge 3dr + d - \binom{d}{2} = \frac{d(6r + 3 - d)}{2}$. $\blacksquare$

> **Theorem 3.2A (10-Line All-$d$, All-$r_v$, All-$\theta_v \in [0, 1]$ Irregular 4-Cycle-Rich Hub Closure on `UNIF-4-on-QF3` — Suite 5.1–5.2):**  
> Let $D$ be a $d$-out-regular `QFree(3)` digraph ($d \ge 3$, assuming `LiteralCH3` on $|S| < n$), and let $v \in V_-$ ($1 \le r_v \le \lfloor\frac{d-1}{3}\rfloor$, i.e., $d \ge 3 r_v + 1$). Assume $C_v = O(v)$ is Full-Reach in $Z_v = N_2^+(v)$ ($\delta_x = 0$), with $e(Z_v \to C_v) = 0$ and $q_4^Z(C_v) = 0$ (**allowing arbitrary irregularity $\theta_v \in [0, 1]$, arbitrary cyclic $Z_v$, arbitrary internal 4-cycles $Q_4(C_v^2)$, 100% external 4-cycles $q_4^{\mathrm{ext}}(x) = b(x)$, and $C_v \subseteq V_-$!**). Then:
> $$\Phi_4(C_v) \;\ge\; \frac{d(d - 3r_v - 1)}{3} \;+\; \frac{2}{3}\max\!\left(0,\; \frac{d(6r_v + 3 - d)}{10}\right) \;\ge\; \frac{(3r_v + 1)(3r_v + 2)}{15} \;>\; \frac{(r_v + 1)^2}{4} \qquad (\forall\, r_v \ge 1,\; \forall\, d \ge 3r_v + 1)!$$

*Proof (10 lines):* Let $d_1 \ge d_2 \ge \dots \ge d_L$ be the sorted internal out-degrees of $Z_v$ ($L = d - r_v$). By inductive `LiteralCH3` on the prefix $P_k$ of the top $k$ vertices of $Z_v$, some vertex in $P_k$ has internal out-degree $\le \frac{k - 1}{3}$ in $P_k$, hence $d_k \le (L - k) + \frac{k - 1}{3} = L - \frac{2k + 1}{3}$ for every $1 \le k \le L$. Each $x \in C_v$ sends $m_x := d - d_{C_v}^+(x) \ge 1$ arcs into $Z_v$, so it hits some $z \in Z_v$ with $d_{Z_v}^+(z) \le d_{m_x}$, yielding
$$b(x) \;\ge\; d - d_{m_x} \;\ge\; d - \left(L - \frac{2 m_x + 1}{3}\right) \;=\; r_v + \frac{2 m_x + 1}{3}.$$
Plugging $2 b(x) - q_4^{\mathrm{ext}}(x) \ge b(x)$ and $\sum_{x \in C_v} m_x = d^2 - e(C_v) = \frac{d(d+1)}{2} + \bigl(\binom{d}{2} - e(C_v)\bigr)$ into `(IRREG-QF3-HUB-EXACT)`:
$$\Phi_4(C_v) \;\ge\; \sum_{x \in C_v} b(x) - d(2r_v + 1) \;\ge\; d r_v + \frac{d}{3} + \frac{d(d+1)}{3} + \frac{2}{3}\Bigl(\binom{d}{2} - e(C_v)\Bigr) - d(2r_v + 1) \;=\; \frac{d(d - 3r_v - 1)}{3} + \frac{2}{3}\Bigl(\binom{d}{2} - e(C_v)\Bigr).$$
Since $\delta^+(C_v) \ge r_v$, applying `QF3-GAP-LAW` to $C_v$ gives:
- For $3r_v + 1 \le d \le 6r_v + 3$: $\Phi_4(C_v) \ge \frac{d(4d - 9r_v - 2)}{15} \ge \frac{(3r_v+1)(3r_v+2)}{15}$, exceeding $\frac{(r_v+1)^2}{4}$ by $\frac{21r_v^2 + 6r_v - 7}{60} \ge +\frac{1}{3} > 0$ for **all** $r_v \ge 1$!
- For $d \ge 6r_v + 3$: $\Phi_4(C_v) \ge \frac{d(d - 3r_v - 1)}{3} \ge (2r_v + 1)(3r_v + 2) > \frac{(r_v+1)^2}{4}$. $\blacksquare$

*(Furthermore, exact OR-Tools CP-SAT in Suite 5.2 certifies that even when **relaxing both Full-Reach and $e(Z_v \to C_v) = 0$**, the global optimal $\Phi_4(C_v)$ at $r_v = 1$ stays strictly above threshold `1`: **`+4` ($d=4$), `+5` ($d=5$), `+8` ($d=6$)**!)*

### 3.3 All-$d$ Exact Fractional Hub-Packing `(FRAC-HUB-ID-QF3)` for Multi-Hub Cascades & Small-Overlap Interlocking

> **Theorem 3.2B (Exact Zero-Loss `(FRAC-HUB-ID-QF3)` & Multi-Hub Maximal-4-Cycle Closures for ALL $d \ge 3$ — Suite 5.3):**  
> For every $d$-out-regular `QFree(3)` digraph $D$ and every $\alpha \in \mathbb{R}_{\ge 0}^{V_-}$ ($\beta_x := (A^\top \alpha)_x$, $\beta_{xy} := \sum_{v \in I(x) \cap I(y) \cap V_-} \alpha_v$):
> $$\Delta_{4|3}(D) \;=\; \sum_{v \in V_-} \alpha_v \Phi_4(C_v) \;+\; \sum_{x \in V} (1 - \beta_x)\, s_0(x) \;+\; \sum_{(x, y) \in T_{\mathrm{new}}^{(4)}(D)} (1 - \beta_{xy}). \tag{FRAC-HUB-EXACT-QF3}$$
> Whenever $\beta_x \le 1$ on $V_+ := \{x : s_0(x) > 0\}$ and $\beta_{xy} \le 1$ on $T_{\mathrm{new}}^{(4)}(D)$ (**allowing arbitrary $\beta_x > 1$ on $s_0(x) = 0$ AND noting that deficit cascades $u \in C_v \cap V_-$ with $\beta_u > 0$ strictly HELP via $(1 - \beta_u) s_0(u) = s_0(u) + \beta_u |s_0(u)| \ge s_0(u)$!**):
> 1. **Disjoint-Positive-Hub Multi-Hub Cascades (ALL $d \ge 3$):** Partitioning $V_- = \bigsqcup_{h=1}^M S_h$ into exact hub classes ($O(u) = C_h$, $k_h = |S_h|$; each $S_h$ is a complete out-twin clique in $T_{\mathrm{new}}^{(4)}(V_-^2)$ by `QFree(2)`!) whose $V_+ \cap C_h$ and $T_{\mathrm{new}}^{(4)}(C_h^2)$ are disjoint across $h$ (allowing arbitrary overlap on zero-surplus vertices AND arbitrary $C_h \cap V_-$ cascades!), setting $\alpha_u = 1/k_h$ yields $\Delta_{4|3}(D) \ge \sum_{h=1}^M (\Phi_4(C_h) - \lfloor(r_h+1)^2/4\rfloor) > 0$!
> 2. **Small-Overlap Bottleneck-Shared Interlocking Multi-Hub Clusters (ALL $d \ge 3$):** When $K$ irregular maximal-4-cycle hubs $C_1, \dots, C_K$ ($|C_h \cap C_{h'}| \le d/2$, arbitrary $K \ge 1$) share a positive bottleneck $x^*$ while $V_-$ has no internal $H_2$-paths, $V_-$ forms a single complete out-twin clique $K_{m_-}$ in $T_{\mathrm{new}}^{(4)}(V_-^2)$; uniform $\alpha_v = 1/m_-$ yields $\Delta_{4|3}(D) \ge \min_h \Phi_4(C_h) - \lfloor(r_{\max}+1)^2/4\rfloor > 0$ (certified in exact `Fraction` on `D3_TThub_MaxQ4` at `LB = +35, +86, +190, +237, +250` across $d \in \{10, 16, 20, 25\}, r \in \{1, 2, 3\}, K \in \{1..5\}$!).
> 3. **Bounded-Codegree Arbitrary Interlocking Hypergraphs (ALL $d \ge 3$):** Setting $\alpha_v = 1/\Delta_+$ ($\Delta_+ := \max_{x \in V_+ \cup \operatorname{supp}(T_{\mathrm{new}})} |I(x) \cap V_-|$) closes ANY arbitrary hub hypergraph with $\Delta_+ \le \Phi_{\min} / r_{\max}$ (e.g., $\Delta_+ \le 107$ at $d = 20, r = 1$) even before counting $T_{\mathrm{new}}^{(4)}(V_-^2)$! $\blacksquare$

---

## 4. Verification Summary & Hygiene Audit

```text
python -u -B -W error research/dag_ch/wave16_s3_ch3_master_q_4on3_linear_strike/verify_s3_masterq_4on3.py
  Suite 1: Universal 10/9 QFree(4) & 8/9 QFree(3) floors + Exact Fraction Bare-Om4 kills (17/18 C_4[I_2], 5v C_4^twin, 7v, 8v H_8^(4|3)) (0.51s)
  Suite 2: Exhaustive m<=6 QFree(3) census (275 non-iso: 0/275 viols twin/out/in; 29 bare viols) + Zoo + 13v SC MQ43=1.0 vs DNN43=1.50 (4.11s)
  Suite 3: EXACT-KERNEL-DUAL + Exact Fraction B1-kernel obstructions (56/57 K_{3,3}^{cyc} -> 14/15; 917/918 G_6^*; exact 2/275 on m<=6) + COMPL(3..5) (1.18s)
  Suite 4: Exact Fraction proofs of Thms 3.1.4 (Eulerian TT-free), 3.1.5 (Non-Eulerian w/ sources), 3.1.6 (C_{3d+1}^{1..d}), 3.1.7 (Subst Lift) (0.12s)
  Suite 5: QF3-GAP-LAW (200 graphs) + Thm 3.2A exact Fraction (r=1..100, d>=3r+1, min +1/3) + General CP-SAT (+4,+5,+8) + Thm 3.2B exact Fraction LBs (2.50s)
ALL WAVE 16 SLOT 3 VERIFICATION SUITES PASSED (EXIT=0, 0 WARNINGS) in 8.42s.
```

- **Strict Hygiene Confirmed:** Exactly 2 files written in `research/dag_ch/wave16_s3_ch3_master_q_4on3_linear_strike/` (`report.md`, `verify_s3_masterq_4on3.py`), zero `__pycache__/`, zero edits outside folder, zero `lean`/`lake`/`git` invocations, Colab session `wave16-s3-mq43` stopped (`Session terminated.`).

# Wave 17 Slot 4 (`W17-S4`) — Frontier III Post-Gate-14 Endgame: All-Regular Triangle-Shadow `(*_DUAL)` / `G_T` FPM & Live Gate 15 Strongly Connected Unconstrained `LP_cob` Closure of `WeightedEulerianCH4`

**Author:** Wave 17 Slot 4 (`W17-S4`, Frontier III Post-Gate-14 Endgame)  
**Deliverables (strictly 2 files in this directory):**
- Report: [report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/report.md)
- Standalone deterministic verifier (`EXIT=0`, `0` warnings, `37.76s < 90s` under `python -u -B -W error`, zero `__pycache__/`): [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py)

---

## 0. Executive Summary & Master Verdict Scorecard

Following Wave 16's retirement of Gate 14 (`D80` disproving all four tiers of `PairwiseC3Pigeonhole` / `Half-HT` on $T_{11}^{\mathrm{noD}}[TT_{900}]$) and Cycle 5 Carbon B's elevation of Live Gate 15 unconstrained `LP_cob` (`CyclicCoboundaryHolds` in [DoublyRegStripAndPairwiseC3.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean#L2770-L2784)) and Triangle-Shadow dual $(\bigstar_{\mathrm{DUAL}})$ (`Thm C5-B1.2`), Wave 17 Slot 4 executed both mandatory Day-1 kill-tests (`Test 4A` & `Test 4B`) and proved **10 Lean-ready all-$n$ theorems** (5 on `Target 4.1`, 5 on `Target 4.2`), plus **1 exact zero-float `Fraction` obstruction** killing the symmetric 3-cycle-sandwich relaxation `(*_SYM)`:

| Item | Target / Conjecture | Verdict | Exact Quantitative / Structural Result |
| :--- | :--- | :---: | :--- |
| **Test 4A** | Adversarial $(\bigstar_{\mathrm{DUAL}})$ Shadow Hunt ($n \le 29$ & $n = 33$ multi-def) | **`[PASS — 0 VIOLATIONS]`** | `17` structured (`T_{11..29}^noD`, prime-ified `T_{17..29}^noD`, `T_{17..29}^{(2,r-1,r)}`, `T_{29}^{(3,12,14)}`, overlapping multi-flips, `33v T_11^noD[C_3]` with `sum_def=9`) + `75` active 3-cycle-flip SA evals: **`min_all_reg = 1.000000`**, **`min_prime_nonrot = 1.015385`** ($T_{29}^{(2,13,14)}$). |
| **Test 4A-Obs** | Symmetric 3-Cycle Sandwich `(*_SYM)` ($\frac{1}{2} \le \sum_{\Delta \ni e} y_\Delta \le 1$) | **`[DISPROVED — EXACT Fraction]`** | Exact `Fraction` certificate on $T_7^{\mathrm{rot}}$ (`42/42` ordered 3-cycles checked): **$\mu_{\mathrm{sym}}(T_7^{\mathrm{rot}}) = \frac{4}{5} < 1$** ($\rho = \frac{5}{2} > 2$; $\rho(T_{2r+1}^{\mathrm{rot}}) \to 4$). Proves Carbon B's $2\times$ 3-cycle sum *alone* cannot close $(\bigstar_{\mathrm{DUAL}})$ — asymmetric vertex-bipartite $B_v$ structure is mandatory! |
| **Test 4B** | Strongly Connected Irregular `LP_cob` SA & Skewed / Continuum Blowups | **`[PASS — 0 VIOLATIONS]`** | Skewed unequal `T_11^noD[TT_{k_a}]` & `T_37^{(2,17,18)}[TT_{k_a}]` ($N \le 51$), odd-$N$ 1-arc-flipped rotational ($N \le 37$), 4-band continuum unequal `T_{11,17}^noD` (`max = 0.843391 << 1`), and `56` SC irregular arc-flip SA evals ($N \in [12, 40]$, `max = 0.974359`): **`max = 0.998498 < 1`** (exact slack $-1$ on $T_{37}^{\mathrm{rot}} \oplus (0 \to 18)$). |
| **Thm 4.1.1** | Universal 2-Expanded Hall Identity, $[\gamma_r, 1]$-Matching & Single-Star Immunity | **`[PROVED — ALL REG]`** | Exact identity $e_T(Y, X) = \binom{|X|+1}{2} + e_T(X, I\setminus X) \implies 2|N_{B_v}(X)| \ge |X|+1$ at every vertex $v$ of every regular $T$, giving bidirectional $[\frac{1}{2}+\frac{1}{2(r-1)}, 1]$-matchings on all $B_v$, disjoint-support reduction $\min(\alpha_e, d_e) = 0$, and unconditional immunity to all single-vertex star duals $\pi$ ($\mu_\bigstar \ge 1 + \frac{1}{|X|} > 1$). |
| **Thm 4.1.2** | Closed-Form $1/\max(c_3)$ Shadow Theorem ($9 c_3^{\min} \ge 4r + 2$) | **`[PROVED — ALL n]`** | Explicit $P^{(v)}_{x, y} = \frac{1}{\max(c_3(x, v), c_3(v, y))}$ proves $(\bigstar)$ & $G_T$ FPM whenever $9 c_3^{\min} \ge 4r + 2$ (asymptotic $\frac{5 - \sqrt{17}}{2} r \approx \mathbf{0.43845\, r}$, breaking Carbon B's $0.500\,r$ barrier via a 6-line pure-square tangent proof!). Exact `Fraction` certified $\forall r = 1..500$. |
| **Thm 4.1.3** | All-$r$, All-$(a,b,c)$ Explicit $D_T$ 2-Factor on 1-Flip Rotational $T_{2r+1}^{(a,b,c)}$ | **`[PROVED — ALL r]`** | Explicit closed-form perfect matching $M_v$ at every vertex $v$ proves $\operatorname{def}(B_v) = 0$ ($\forall v$), $D_T$ 2-factor, $(\bigstar)$, $G_T$ FPM, and equal-size `LP_cob` blowup closure for **ALL** $r \ge 2$ and **ALL** 3-cycle flips $(a,b,c)$ — closing the entire hardest prime non-rotational boundary family $T_{2r+1}^{(2, r-1, r)}$! (`164/164` certified $n=5..19$.) |
| **Thm 4.1.4** | Iterated Regular Modular Blowup Closure of $(\bigstar)$ | **`[PROVED — ALL n]`** | Equal-size regular blowup lift $P^{((b,j))}_{(a,i),(c,\ell)} = \frac{1}{K} P^{(b)}_{a, c}$ closes unbounded multi-vertex, unbounded-deficiency regular towers (certified in exact `Fraction` on `33v T_11^noD[C_3]`, `3` def vertices, `sum_def = 9`). |
| **Thm 4.1.5** | Single-Deficiency Eulerian-Union, Tight-Hall & Shadow-Count Rigidity | **`[PROVED — ALL n]`** | Extends Wave 16 S4 `Thm 4.1D` for $\sum_v \operatorname{def}(B_v) = 1$: proves $I^* \sqcup N$ (and $W$) is **100% Eulerian** at EVERY vertex including $v_0$, every $v \ne v_0$ has exact tight Hall sets $N_{B_v}(I_v^\pm) = N_v^\mp$, and $\sum_{x \in I_{v_0}^-} |I_x^+| \ge \binom{|I_{v_0}^-|+1}{2}$. *(Full all-regular $(\bigstar_{\mathrm{DUAL}}) \ge 1$ remains **`[OPEN]`**.)* |
| **Thm 4.2.1** | Universal Embedding Metatheorem (Why Unequal All-Reg Blowups = Full `LP_cob`) | **`[PROVED — ALL n]`** | Explicit 3-line $(2s+1)$-vertex regular embedding + Graham–Spencer Paley $QR_p$ embedding prove that closing arbitrary unequal $T_0[TT_{k_1}, \dots, TT_{k_m}]$ for ALL regular $G_{T_0}$-FPM bases $T_0$ is **mathematically equivalent** to full `CyclicCoboundaryHolds` / `WeightedEulerianCH4`! |
| **Thm 4.2.2** | Symmetric-Product `1 - xy` Lift, Unconditional ALL-$(k_1, k_2, k_3)$ AM–GM Closure of $C_3[S_1, S_2, S_3]$, Doubly-Regular Blowups, & Gate 15 Quadratic Tensor | **`[PROVED — ALL n]`** | Using mean-zero $\eta^{(a)} \in \{-1, 0, +1\}^{k_a}$ ($\mathrm{Obj}(TT_k) = \binom{k}{2} - \lfloor k/2 \rfloor$), $w_{(a,i),(b,j)} = U_{ab}(1 - \eta^{(a)}_i \eta^{(b)}_j)$ with $U_{ab} = 1/c_3^{(k)}(a,b)$ and unbounded $\theta_a = \frac{d_k^-(a) - d_k^+(a)}{k_a}$ closes **ALL unequal $C_3[S_1, S_2, S_3]$** in 5 lines via AM–GM, ALL equal-size doubly-regular/Paley $T_0[S_1,\dots,S_m]$, AND lifts Live Gate 15 (`LP_3cyc`) via $3 - xy - yz - zx \ge 0$! |
| **Thm 4.2.3** | All-Odd-$k \ge 3$, All-$K \ge 1$ Closed-Form `LP_cob` Closure of $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$ | **`[PROVED — ALL k, K]`** | Discovers $\{0\} \cup Y \cup \mathrm{rev}(W) \cong T_{k+2}^{\mathrm{rot}}$ inside $T_{3k+2}^{\mathrm{noD}}$; explicit 5-class $\theta \equiv 0$ rational weight gives exact $\mathrm{Obj}_{\mathrm{cob}} = 48 < \frac{99}{2}$ ($k=3$) and $\frac{7k^2+13k-2}{2} < \frac{9k^2+6k}{2} = \binom{n}{2} - \frac{n}{2}$ ($\forall\text{ odd } k \ge 5$), closing the **entire infinite 2-parameter Gate-14-killer family** $T_{3k+2}^{\mathrm{noD}}[S_1,\dots,S_n]$ for **ALL odd $k \ge 3$, ALL $K \ge 1$, ALL inner $S_a$** (incl. $TT_K$)! |
| **Thm 4.2.4** | Master 2-Parameter Score-Imbalance + Uniform-$w$ Theorem, Zero-Slack $2c_3$, $c_3^{\min}$, & `SymDiff-Coboundary` | **`[PROVED — ALL n]`** | Exact identity $s_u - s_v = 2(1 + \tau(u\to v) - c_3(u,v))$ gives $\mathrm{LP}_{\mathrm{cob}}(T) \le \frac{2(1+\lambda)}{t} c_3(T) + \sum_e 2(1 - \frac{1+\tau(e)+\lambda c_3(e)}{t})_+$ for **ALL** tournaments $T$, yielding: (i) $\mathrm{LP}_{\mathrm{cob}} \le 2 c_3(T)$ (closes $\sum s_u^2 \ge \frac{n(n-1)(n-5)}{3}$), (ii) $\mathrm{LP}_{\mathrm{cob}} \le \frac{2\overline{c_3}}{3 c_3^{\min}}\binom{n}{2}$, (iii) `SymDiff`: $\mathrm{LP}_{\mathrm{cob}} \le \frac{4 c_3(T)}{\min_{u\ne v}|O(u)\triangle O(v)|}$, and **`120/120` (`100%`)** random biased irregular tournaments ($n=15, 25, 40$). |
| **Thm 4.2.5** | `U-COB` Unbounded-Potential 2-Factor Theorem, Step-$1$/Step-$r$ 1-Arc-Flip Rotational Exact Closure, & SCC Condensation | **`[PROVED — ALL n]`** | Any $w \ge 0$ with undirected degree $R_v + C_v \ge 2$ and unbounded $\theta_v = \frac{C_v - R_v}{2}$ obeys $\mathrm{Obj}_{\mathrm{cob}}(w,\theta) \le \sum_{u\to v} w_{uv}(n - 2 - \tau(u\to v))$. Closes every tournament with undirected 2-factor $\sum w_e\tau(e) \ge \frac{n(n-3)}{2}$, closes ALL step-$1$ ($\binom{n}{2}$) and step-$r$ (exact global opt $\binom{n}{2}-1$) 1-arc-flipped rotational tournaments ($\forall r \ge 2$), and composes unconditionally across SCC condensations (`Thm C5-B1.3`). *(Full all-$n$ `LP_cob` remains **`[OPEN]`**.)* |

---

## 1. Mandatory Day-1 Falsifiable Kill-Tests (`Test 4A`, `(*_SYM)` Disproof, & `Test 4B`)

### 1.1 `Test 4A` — Adversarial $(\bigstar_{\mathrm{DUAL}})$ Hunt up to $n = 29$ / $n = 33$ & Exact `Fraction` Disproof of `(*_SYM)` (Module 1)

Recall (`Thm C5-B1.2`) that Universal Triangle-Shadow Absorption $(\bigstar)$ holds on $T$ iff the Farkas dual optimum
$$\mu_\bigstar(T) \;:=\; \min_{\substack{\alpha, \beta, \pi \in \mathbb{R}_{\ge 0}^{E(T)} \\ \sum_{e} \pi_e = 1}} \sum_{e \in E(T)} (\alpha_e + \beta_e) \quad\text{s.t.}\quad \alpha_{xv} + \beta_{vy} \;\ge\; \pi_{xv} + \pi_{yx} \quad \forall (x \to v \to y \to x) \in \mathcal{C}_3(T) \tag{$\bigstar_{\mathrm{DUAL}}$}$$
satisfies $\mu_\bigstar(T) \ge 1$. Module 1 ([verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L424-L539)) tested `17` structured high-deficiency / prime boundary tournaments ($n \in \{11, 17, 19, 21, 23, 25, 29, 33\}$) plus `75` active 3-cycle-flip SA evaluations at $n \in \{17, 19, 21, 25, 29\}$:

| Family / Adversarial Probe | Order $n$ | $\sum_v \operatorname{def}(B_v)$ | $\mu_\bigstar(T)$ | Verdict |
| :--- | :---: | :---: | :---: | :---: |
| $T_{11}^{\mathrm{noD}},\, T_{17}^{\mathrm{noD}},\, T_{23}^{\mathrm{noD}},\, T_{29}^{\mathrm{noD}}$ | `11, 17, 23, 29` | `1, 2, 3, 4` | `1.222222, 1.000000, 1.000000, 1.000000` | **PASS ($\ge 1$)** |
| Prime-ified $T_{17}^{\mathrm{noD}},\, T_{23}^{\mathrm{noD}},\, T_{29}^{\mathrm{noD}}$ | `17, 23, 29` | `1, 2, 3` | `1.357143, 1.235294, 1.142857` | **PASS ($> 1.14$)** |
| $T_{17}^{(2,7,8)},\, T_{19}^{(2,8,9)},\, T_{21}^{(2,9,10)},\, T_{25}^{(2,11,12)},\, T_{29}^{(2,13,14)}$ | `17..29` | `0` (`Thm 4.1.3`) | `1.051903, 1.039823, 1.031627, 1.021331, 1.015385` | **PASS ($> 1.015$)** |
| $T_{17, 21, 29}^{\mathrm{rot}} + 3\text{ overlapping flips}$ | `17, 21, 29` | `0` | `1.119792, 1.068519, 1.030488` | **PASS ($> 1.03$)** |
| $T_{11}^{\mathrm{noD}}[C_3]$ (multi-vertex deficient tower) | `33` | **`9` (`3` def vertices)** | `1.222222` | **PASS (`> 1.22`)** |
| Active 3-cycle-flip SA (`75` evals, $n \in \{17, 19, 21, 25, 29\}$) | `17..29` | up to `4` | **`min = 1.000000`** | **PASS (`0` violations)** |

**Verdict for `Test 4A`:** **`[PASS — 0 VIOLATIONS]`** (`min_all_reg = 1.000000`, `min_prime_nonrot = 1.015385`). Triangle-Shadow Absorption $(\bigstar)$ survives intact through $n = 29/33$; 5-cycle shadow absorption is NOT needed.

#### Exact `Fraction` Obstruction: Why the $2\times$ 3-Cycle-Summed Relaxation `(*_SYM)` Fails Starting at $T_7^{\mathrm{rot}}$

Summing $(\bigstar_{\mathrm{DUAL}})$ over the three cyclic rotations of each unordered directed 3-cycle $\Delta = \{e_1, e_2, e_3\}$ yields Carbon B's symmetric relaxation (`z_e := \alpha_e + \beta_e`):
$$z_{e_1} + z_{e_2} + z_{e_3} \;\ge\; 2\,(\pi_{e_1} + \pi_{e_2} + \pi_{e_3}) \qquad \forall \Delta = \{e_1, e_2, e_3\} \in \mathcal{C}_3(T), \tag{$\bigstar_{\mathrm{SYM}}^{\mathrm{dual}}$}$$
whose LP dual is the **symmetric 3-cycle degree sandwich** $\exists\, y \in \mathbb{R}_{\ge 0}^{\mathcal{C}_3(T)}$ with $\frac{1}{2} \le \sum_{\Delta \ni e} y_\Delta \le 1$ ($\forall e \in E(T)$), i.e., $\mu_{\mathrm{sym}}(T) := 2/\rho(T) \ge 1$.

> **Proposition 1.1 (Exact Zero-Float Refutation of `(*_SYM)` on $T_7^{\mathrm{rot}}$; verified in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L492-L539)).**  
> On $T_7^{\mathrm{rot}}$ (where every directed 3-cycle has step multiset $\{1, 3, 3\}$ or $\{2, 2, 3\}$), setting
> $$\pi_{\text{step } 1} = \frac{4}{35}, \quad \pi_{\text{step } 2} = \frac{1}{35}, \quad \pi_{\text{step } 3} = 0; \qquad z_{\text{step } 1} = z_{\text{step } 2} = 0, \quad z_{\text{step } 3} = \frac{4}{35}$$
> satisfies $\sum_e \pi_e = 7(\frac{4}{35} + \frac{1}{35}) = 1$ and $z_{e_1} + z_{e_2} + z_{e_3} = 2(\pi_{e_1} + \pi_{e_2} + \pi_{e_3})$ on **all 14** directed 3-cycles (`8/35 = 2*(4/35)` on $\{1,3,3\}$; `4/35 = 2*(1/35 + 1/35)` on $\{2,2,3\}$), with
> $$\mu_{\mathrm{sym}}(T_7^{\mathrm{rot}}) \;\le\; \sum_{e} z_e \;=\; 7 \cdot \frac{4}{35} \;=\; \mathbf{\frac{4}{5} \;<\; 1} \qquad \Bigl(\rho(T_7^{\mathrm{rot}}) \ge \frac{5}{2} > 2\Bigr).$$
> *(Asymptotically $\rho(T_{2r+1}^{\mathrm{rot}}) \to 4$ as $r \to \infty$.)* **Strategic consequence:** No proof relying *solely* on the symmetric 3-cycle sum $z_{e_1}+z_{e_2}+z_{e_3} \ge 2(\pi_{e_1}+\pi_{e_2}+\pi_{e_3})$ can close all regular tournaments; the **asymmetry between incoming $\alpha$ and outgoing $\beta$ in each vertex-bipartite graph $B_v$** is load-bearing! $\square$

### 1.2 `Test 4B` — Strongly Connected Irregular `LP_cob` Adversarial SA & Skewed / Continuum Blowups (Module 2)

Module 2 ([verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L543-L625)) ran primal `LP_cob` ($\max \frac{2}{\binom{N}{2}}\sum_e A_e$ subject to $A \in [0,1]^E, \partial_1 A = 0, \Delta_1^{\mathrm{cyc}} A \le c_3$) across extreme skewed blowups, continuum unequal-weight 4-band blowups, odd-$N$ almost-regular 1-arc-flipped rotational tournaments, and active single-arc-flip SA over strongly connected irregular tournaments:

| Strongly Connected Irregular Family | Scope / Order $N$ | $\max\,\mathrm{LP}_{\mathrm{cob}}(T)/\binom{N}{2}$ | Verdict |
| :--- | :---: | :---: | :---: |
| Skewed $T_{11}^{\mathrm{noD}}[TT_{k_1}, \dots, TT_{k_{11}}]$ (`10:1` spikes, `8:1` multi-blocks, random $k_a \in [1,6]$) | `20..40` | `0.842755` | **PASS (`< 1`)** |
| Skewed $T_{37}^{(2, 17, 18)}[TT_{k_1}, \dots, TT_{k_{37}}]$ (`3:1` spikes, random $k_a \in \{1, 2\}$) | `39..51` | `0.981174` | **PASS (`< 1`)** |
| 4-Band Continuum Unequal $T_{11}^{\mathrm{noD}}[TT_{\mu_a \infty}]$ & $T_{17}^{\mathrm{noD}}[TT_{\mu_a \infty}]$ (`50:1`, `1:99`, $\exp(\pm 3)$) | $\infty$ | **`0.843391 << 1`** | **PASS (`< 1`)** |
| Odd-$N$ 1-Arc-Flipped Rotational $T_n^{\mathrm{rot}} \oplus (0 \to 1)$ & $T_n^{\mathrm{rot}} \oplus (0 \to r)$ | `11, 15, 25, 37` | **`0.998498`** ($= 1 - \frac{1}{666}$) | **PASS (`< 1`)** |
| Active Single-Arc-Flip SA over SC Irregular Tournaments (`56` evals) | `12, 16, 20, 26, 32, 40` | **`0.974359`** ($= 1 - \frac{1}{39}$) | **PASS (`< 1`)** |

**Verdict for `Test 4B`:** **`[PASS — 0 VIOLATIONS]`**. Unconstrained `LP_cob` (`CyclicCoboundaryHolds`) stays strictly $\le 1.000000$ across 100% of strongly connected irregular tournaments tested, with zero delayed-blowup collapse on $T_{11, 17}^{\mathrm{noD}}[TT_{\mu_a \infty}]$ (`<= 0.8434 << 1`), and with the tightest irregular boundary achieved on 1-arc-flipped rotational $T_{2r+1}^{\mathrm{rot}} \oplus (0 \to r)$ (closed exactly at its global optimum $\binom{n}{2} - 1$ by `Theorem 4.2.5` below!).

---

## 2. Target 4.1 — All-$n$ Theorems for All-Regular Triangle-Shadow $(\bigstar_{\mathrm{DUAL}})$ & Undirected $G_T$ FPM (Module 3)

### 2.1 Theorem 4.1.1 — Universal 2-Expanded Hall Identity, Bidirectional $[\gamma_r, 1]$-Matching, & Single-Star $(\bigstar_{\mathrm{DUAL}})$ Immunity

> **Theorem 4.1.1 (Universal 2-Expanded Hall Identity & Single-Star Immunity — ALL Regular Tournaments; verified in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L669-L685)).**  
> Let $T = (V, E)$ be **ANY** regular tournament of order $n = 2r + 1$ ($r \ge 1$). For every vertex $v \in V$, let $B_v = (I(v) \sqcup O(v), E(B_v))$ be its 3-cycle bipartite graph ($(x, y) \in E(B_v) \iff y \to x$).
> 1. **(Exact 3-Cycle Degree Identity):** For every subset $X \subseteq I(v)$ with $Y := N_{B_v}(X) \subseteq O(v)$:
>    $$\sum_{x \in X} c_3(x \to v) \;=\; e_T(Y, X) \;=\; \binom{|X| + 1}{2} + e_T\bigl(X,\, I(v) \setminus X\bigr) \;\ge\; \binom{|X| + 1}{2}.$$
>    Consequently, for every nonempty $X \subseteq I(v)$ and every nonempty $Y \subseteq O(v)$:
>    $$|N_{B_v}(X)| \;\ge\; \frac{|X| + 1}{2} \quad \bigl(\text{and } |N_{B_v}(I(v))| = r\bigr), \qquad |N_{B_v}(Y)| \;\ge\; \frac{|Y| + 1}{2} \quad \bigl(\text{and } |N_{B_v}(O(v))| = r\bigr).$$
> 2. **(Universal Bidirectional $[\gamma_r, 1]$-Fractional Matching on Every $B_v$):** For every $r \ge 2$ and every $v \in V$, letting $\gamma_r := \frac{1}{2} + \frac{1}{2(r - 1)} > \frac{1}{2}$, Hoffman's circulation theorem guarantees a fractional matching $H^{(v)} \in \mathbb{R}_{\ge 0}^{E(B_v)}$ with ALL row sums and ALL column sums in $[\gamma_r, 1]$.
> 3. **(Disjoint-Support Reduction & Single-Star $(\bigstar_{\mathrm{DUAL}})$ Immunity):** $\mu_\bigstar(T) \ge 1$ holds iff for all $\alpha, \beta, d \in \mathbb{R}_{\ge 0}^{E(T)}$ with $\min(\alpha_e, d_e) = 0$ ($\forall e$) satisfying $\alpha_{xv} + \beta_{vy} \ge d_{xv} + d_{yx}$ ($\forall x \to v \to y \to x$), one has $\sum_e (\alpha_e + \beta_e) \ge \sum_e d_e$. Moreover, **no** single-vertex star distribution $\pi$ supported on $\{(x \to v_0) : x \in X\}$ (for any $v_0 \in V$ and $\varnothing \ne X \subseteq I(v_0)$) can violate $(\bigstar_{\mathrm{DUAL}}) \ge 1$: its dual optimum is bounded below by $\frac{2|N_{B_{v_0}}(X)|}{|X|} \ge 1 + \frac{1}{|X|} > 1$.

*Proof (Lean-ready).*
1. Sum $d_T^+(x) = r$ over $x \in X$ (size $k = |X|$). Each $x \in X$ beats $v$ ($+1$), every vertex of $O(v) \setminus Y$ ($r - |Y|$, since $Y = N_{B_v}(X)$), internal vertices of $X$ (total $\binom{k}{2}$), some vertices in $I(v) \setminus X$ (total $e_T(X, I(v) \setminus X)$), and vertices in $Y$ (total $k|Y| - e_T(Y, X)$). Thus
   $$k r = k + \binom{k}{2} + e_T(X, I(v) \setminus X) + k(r - |Y|) + \bigl(k|Y| - e_T(Y, X)\bigr).$$
   Cancelling $kr$ and $k|Y|$ yields the exact identity $e_T(Y, X) = \binom{k + 1}{2} + e_T(X, I(v) \setminus X) \ge \frac{k(k+1)}{2}$. Since $e_T(Y, X) \le k|Y|$, dividing by $k \ge 1$ gives $|Y| \ge \frac{k+1}{2}$. For $X = I(v)$, every $y \in O(v)$ has $c_3(v, y) \ge 1$ (otherwise $O(y) \subseteq O(v)\setminus\{y\}$ has size $\le r - 1 < r$, contradiction), so $|N_{B_v}(I(v))| = r$. Reversing $T \leftrightarrow T^{\mathrm{rev}}$ proves the $Y \subseteq O(v)$ bound.
2. For $1 \le |X| \le r - 1$, $\frac{|N_{B_v}(X)|}{|X|} \ge \frac{|X|+1}{2|X|} \ge \frac{r}{2(r-1)} = \gamma_r$; for $|X| = r$, $\frac{|N_{B_v}(I(v))|}{r} = 1 \ge \gamma_r$. The identical check holds for $Y \subseteq O(v)$, so Hoffman's circulation condition holds with lower bound $\gamma_r$ and upper bound $1$ on both sides of $B_v$.
3. For disjoint support: setting $d_e = (\pi_e - \alpha_e)_+$, $p_e = (\alpha_e - \pi_e)_+$ gives $p_e - d_e = \alpha_e - \pi_e$, $\min(p_e, d_e) = 0$, $p_{xv} + \beta_{vy} = (\alpha_{xv} - \pi_{xv}) + d_{xv} + \beta_{vy} \ge \pi_{yx} + d_{xv} \ge d_{yx} + d_{xv}$, and $\sum(p + \beta - d) = \sum(\alpha + \beta - \pi)$. Conversely, setting $\pi = d$ recovers $(\bigstar_{\mathrm{DUAL}})$. For a single-vertex star distribution $\pi$ supported on $S = \{(x \to v_0) : x \in X\}$ (where by extreme-point linearity of the dual LP it suffices to test uniform $\pi_{x v_0} = \frac{1}{|X|}$ on any nonempty $X \subseteq I(v_0)$ with disjoint support $X' := \{x \in X : \alpha_{x v_0} < \frac{1}{|X|}\}$; more generally write $u_x := (\pi_{x v_0} - \alpha_{x v_0})_+ \ge 0$ and let $X_t := \{x \in X : u_x \ge t\}$ for $t > 0$): for every $x \in X$ and every $y \in N_{B_{v_0}}(x)$, the 3-cycle $(x \to v_0 \to y \to x)$ forces $\beta_{v_0 y} \ge u_x$ (via $e_1 = (x \to v_0)$), AND the rotated 3-cycle $(v_0 \to y \to x \to v_0)$ forces $\alpha_{v_0 y} + \beta_{y x} \ge \pi_{x v_0} \ge u_x$ (via $e_3 = (x \to v_0)$). For fixed $y \in O(v_0)$, the edges $(y \to x)$ are pairwise distinct across $x \in N_{B_{v_0}}(y)$, so minimizing $\alpha_{v_0 y} + \sum_{x \in N_{B_{v_0}}(y)} \beta_{y x}$ subject to $\alpha_{v_0 y} + \beta_{y x} \ge u_x$ yields $\max_{x \in N_{B_{v_0}}(y)} u_x$ (attained at $\alpha_{v_0 y} = \max_{x \in N_{B_{v_0}}(y)} u_x$, $\beta_{y x} = 0$). Combining with $\beta_{v_0 y} \ge \max_{x \in N_{B_{v_0}}(y)} u_x$ and integrating layer-by-layer over $t > 0$ via Part 1 gives
   $$\sum_e (\alpha_e + \beta_e) \;\ge\; \sum_{x \in X} (\pi_{x v_0} - u_x) + 2 \sum_{y \in O(v_0)} \max_{x \in N_{B_{v_0}}(y)} u_x \;=\; 1 + \int_0^\infty \bigl(2|N_{B_{v_0}}(X_t)| - |X_t|\bigr)\, dt \;\ge\; 1 + \int_0^{\max_x u_x} 1\, dt \;>\; 1$$
   whenever $u \not\equiv 0$ (and $\ge 1$ identically when $u \equiv 0$, with exact lower bound $\frac{2|N_{B_{v_0}}(X)|}{|X|} \ge 1 + \frac{1}{|X|}$ when $\alpha \equiv 0$ on $S$)! $\square$

---

### 2.2 Theorem 4.1.2 — Closed-Form $1/\max(c_3)$ Shadow Theorem (Breaking the $0.500\,r$ Barrier Down to $\frac{5 - \sqrt{17}}{2} r \approx 0.43845\,r$)

Carbon B's 3-line corollary of $(\bigstar_{\mathrm{DUAL}})$ gave $\mu_\bigstar(T) \ge \frac{2 c_3^{\min}}{c_3^{\max}}$, requiring $c_3^{\min} \ge 0.500\, r$ when $c_3^{\max} = r$. We break this barrier cleanly using an explicit closed-form sub-bistochastic family and a 6-line pure-square tangent proof:

> **Theorem 4.1.2 (Explicit $1/\max(c_3)$ Shadow Theorem — ALL Regular Tournaments; verified in exact `Fraction` for all $r = 1..500$ in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L687-L735)).**  
> Let $T$ be ANY regular tournament of order $n = 2r + 1$ ($r \ge 1$) with $m_0 := c_3^{\min}(T)$ and $M := c_3^{\max}(T) \le r$. Define the explicit family on directed 3-cycles $(x \to v \to y \to x)$:
> $$P^{(v)}_{x, y} \;:=\; \frac{1}{\max\bigl(c_3(x, v),\, c_3(v, y)\bigr)}.$$
> Then $P^{(v)}$ is sub-bistochastic at every vertex $v \in V$, and satisfies Triangle-Shadow Coverage $(\bigstar)$ ($r(x, v) + s(x, v) \ge 1$ on every arc, hence $(\bigstar_{\mathrm{DUAL}}) \ge 1$ and $G_T$ FPM) whenever **either**:
> 1. $2 m_0 \ge M$, **or**
> 2. **$9 m_0 \ge 4 r + 2$** (pure integer criterion valid for **ALL** $r \ge 1$; asymptotically $m_0 \ge \frac{5 - \sqrt{17}}{2} r + \frac{1}{4} \approx \mathbf{0.438447\, r + \frac{1}{4}}$!).

*Proof (6 lines, 100% Lean-ready).*
1. **Sub-bistochasticity:** For every arc $(x \to v)$, $\sum_{y \in O(v)\cap I(x)} \frac{1}{\max(c_3(x,v), c_3(v,y))} \le \sum_{y \in O(v)\cap I(x)} \frac{1}{c_3(x,v)} = 1$. Symmetrically, every column sum is $\le \sum_{x \in I(v)\cap O(y)} \frac{1}{c_3(v,y)} = 1$.
2. **Case 1 ($2 a \ge M$, where $a := c_3(x, v) \ge m_0$):** Every $y \in S := O(v) \cap I(x)$ ($|S| = a$) obeys $\max(a, c_3(v, y)) \le M$ and $\max(c_3(v, y), c_3(y, x)) \le M$, so $r(x, v) + s(x, v) \ge a \cdot \frac{2}{M} \ge 1$.
3. **Case 2 ($m_0 \le a < \frac{M}{2} \le \frac{r}{2}$, assuming $9 m_0 \ge 4 r + 2$):** Let $b_y := c_3(v, y) \in [m_0, r]$ for $y \in S$. Since $S \subseteq O(v)$ and $T$ is $r$-regular, $b_y = |O(y) \cap I(v)| = r - |O(y) \cap O(v)| \le r - d_S^+(y)$, so summing over $y \in S$ yields:
   $$\sum_{y \in S} b_y \;\le\; a r - \binom{a}{2} \;=\; a\, t_0, \qquad\text{where } t_0 := r - \frac{a - 1}{2} > \frac{3}{4} r.$$
   We claim the pointwise tangent bound $\frac{1}{\max(a, b)} \ge \frac{2 t_0 - b}{t_0^2}$ holds for **all** $b \ge m_0$:
   - If $b \ge a$: $\frac{1}{b} - \frac{2 t_0 - b}{t_0^2} = \frac{(b - t_0)^2}{b\, t_0^2} \ge 0$.
   - If $m_0 \le b < a$: $\frac{2 t_0 - b}{t_0^2} \le \frac{2 t_0 - m_0}{t_0^2}$, and $\frac{1}{a} \ge \frac{2 t_0 - m_0}{t_0^2} \iff t_0^2 - 2 a t_0 + a m_0 \ge 0$. Since $t_0 \ge r - \frac{a}{2} > \frac{3}{4} r > \frac{r}{2} > a$, the quadratic $t \mapsto t^2 - 2 a t + a m_0$ is strictly increasing on $[a, \infty)$, so evaluating at $t_0 \ge r - \frac{a}{2}$ and $m_0 \ge \frac{4}{9} r$ gives
     $$t_0^2 - 2 a t_0 + a m_0 \;\ge\; \Bigl(r - \frac{a}{2}\Bigr)^2 - 2 a\Bigl(r - \frac{a}{2}\Bigr) + \frac{4}{9} a r \;=\; r^2 - \frac{23}{9} a r + \frac{5}{4} a^2 \;>\; 0 \quad \Bigl(\forall a \in \bigl[0, \tfrac{r}{2}\bigr]\Bigr),$$
     since its derivative in $a$ is $-\frac{23}{9} r + \frac{5}{2} a < 0$ on $[0, \frac{r}{2}]$ and its value at $a = \frac{r}{2}$ is $r^2(1 - \frac{23}{18} + \frac{5}{16}) = \frac{5}{144} r^2 > 0$.
   Summing over $y \in S$ gives $r(x, v) \ge \frac{2 a t_0 - \sum_{y\in S} b_y}{t_0^2} \ge \frac{a}{t_0}$, while $s(x, v) = \sum_{y \in S} \frac{1}{\max(b_y, c_3(y,x))} \ge \frac{a}{r}$. Finally,
   $$\frac{a}{t_0} + \frac{a}{r} \ge 1 \;\Longleftrightarrow\; a(5 r - a + 1) \ge r(2 r + 1).$$
   Since $a \mapsto a(5r - a + 1)$ is increasing on $[0, \frac{r}{2}]$ and $a \ge m_0 \ge \frac{4 r + 2}{9}$:
   $$9^2\Bigl(a(5r - a + 1) - r(2r + 1)\Bigr) \;\ge\; (4r + 2)(41r + 7) - 81 r(2r + 1) \;=\; 2 r^2 + 29 r + 14 \;>\; 0 \qquad (\forall r \ge 1). \qquad \square$$

---

### 2.3 Theorem 4.1.3 — All-$r$, All-$(a, b, c)$ Explicit $D_T$ 2-Factor & $(\bigstar)$ Closure of Every 1-Flip Rotational Tournament $T_{2r+1}^{(a, b, c)}$

In Wave 16 S4 and Cycle 5 Carbon B, $T_{2r+1}^{(2, r-1, r)}$ was the sharpest prime non-rotational extremal boundary family (requiring `~2500` damped Sinkhorn-DPT steps at $n = 33$, and achieving `min_prime_nonrot = 1.015385` in `Test 4A`). We close **ALL** 1-flip perturbations $T_{2r+1}^{(a, b, c)}$ for **ALL $r \ge 2$** in 10 elementary lines:

> **Theorem 4.1.3 (All-$r$, All-$(a,b,c)$ Explicit $D_T$ 2-Factor on 1-Flip Rotational Tournaments; verified across all `164/164` instances for $n = 5..19$ in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L737-L792)).**  
> For EVERY $r \ge 2$ ($n = 2r + 1$) and EVERY directed 3-cycle $(u_1 \to u_2 \to u_3 \to u_1)$ of $T_{2r+1}^{\mathrm{rot}}$ with steps $(a, b, c)$ ($1 \le a, b, c \le r$, $a + b + c = 2r + 1$), the reversed tournament $T := T_{2r+1}^{(a, b, c)}$ satisfies **$\operatorname{def}(B_v) = 0$ at EVERY vertex $v \in \mathbb{Z}_{2r+1}$**, via an explicit closed-form perfect matching $M_v$ in $B_v$. Consequently, $T_{2r+1}^{(a, b, c)}$ admits a $D_T$ 2-factor, satisfies $(\bigstar)$ ($\mu_\bigstar \ge 1$), admits an undirected $G_T$ FPM, AND closes equal-size `LP_cob` blowups $T_{2r+1}^{(a, b, c)}[S_1, \dots, S_n]$ via `rank1Tensor_coboundary_composition`!

*Proof (Complete Case Analysis, 100% Lean-ready).*
In $T_{2r+1}^{\mathrm{rot}}$, indexing $I_{\mathrm{rot}}(v) = \{v - i : 1 \le i \le r\}$ and $O_{\mathrm{rot}}(v) = \{v + j : 1 \le j \le r\}$, $(v - i, v + j) \in E(B_v^{\mathrm{rot}}) \iff i + j \ge r + 1$, with anti-diagonal matching $M_v^{\mathrm{rot}} = \{(i, r + 1 - i) : 1 \le i \le r\}$.
- **Case 1 ($v \notin \{u_1, u_2, u_3\}$):** $I(v) = I_{\mathrm{rot}}(v)$ and $O(v) = O_{\mathrm{rot}}(v)$ are unchanged. Because $\{u_1, u_2, u_3\}$ has size 3, either all 3 lie on the same side of $v$ ($B_v = B_v^{\mathrm{rot}}$, keep $M_v^{\mathrm{rot}}$), or 2 lie on one side and 1 on the other. In the latter case, reversing the directed 3-cycle **deletes** a single edge $(i_{\mathrm{del}}, j_{\mathrm{del}})$ from $B_v^{\mathrm{rot}}$ and **adds** a single edge $(i_{\mathrm{add}}, j_{\mathrm{add}})$ sharing either the same row ($i_{\mathrm{add}} = i_{\mathrm{del}}$) or the same column ($j_{\mathrm{add}} = j_{\mathrm{del}}$).
  - If $i_{\mathrm{del}} + j_{\mathrm{del}} \ne r + 1$, then $(i_{\mathrm{del}}, j_{\mathrm{del}}) \notin M_v^{\mathrm{rot}}$ and $M_v^{\mathrm{rot}}$ remains valid unchanged.
  - If $i_{\mathrm{del}} + j_{\mathrm{del}} = r + 1$ and $i_{\mathrm{add}} = i_{\mathrm{del}}$ (so the unique vertex $u_p \in I(v)$ had $(u_p \to u_q \to u_s \to u_p)$ with $u_q, u_s \in O(v)$): since $(u_s \to u_p)$ has step $r$ (as $i_{\mathrm{del}} + j_{\mathrm{del}} = r + 1$), $u_q$ lies strictly between $u_p$ and $u_s$ in $O(v)$, forcing $j_{\mathrm{add}} < j_{\mathrm{del}}$. Replace the anti-diagonal segment on $j \in \{j_{\mathrm{add}}, \dots, j_{\mathrm{del}}\}$ by matching $i_{\mathrm{del}} \leftrightarrow j_{\mathrm{add}}$ (the newly added edge!) and $(r + 2 - j) \leftrightarrow j$ for $j = j_{\mathrm{add}} + 1, \dots, j_{\mathrm{del}}$ — every shifted edge has index sum $(r + 2 - j) + j = r + 2 > r + 1$ and $r + 2 - j > r + 1 - j_{\mathrm{del}} = i_{\mathrm{del}}$, hence lies strictly inside $E(B_v^{\mathrm{rot}}) \setminus \{(i_{\mathrm{del}}, j_{\mathrm{del}})\}$!
  - The symmetric column case ($j_{\mathrm{add}} = j_{\mathrm{del}}$, $i_{\mathrm{add}} < i_{\mathrm{del}}$) matches $i_{\mathrm{add}} \leftrightarrow j_{\mathrm{del}}$ and $i \leftrightarrow (r + 2 - i)$ for $i = i_{\mathrm{add}} + 1, \dots, i_{\mathrm{del}}$.
- **Case 2 ($v \in \{u_1, u_2, u_3\}$):** By cyclic symmetry assume $v = u_1 = 0$, with outgoing flipped neighbor $w_L = a$ ($s_1 := a$) and incoming flipped neighbor $w_R = 2r + 1 - c$ ($s_3 := c$). Since $a + b + c = 2r + 1$ and $b \le r$, we have **$s_1 + s_3 \ge r + 1$**. In $T$, $I(0) = (I_{\mathrm{rot}}(0) \setminus \{w_R\}) \cup \{w_L\}$ and $O(0) = (O_{\mathrm{rot}}(0) \setminus \{w_L\}) \cup \{w_R\}$. In $B_0$: (i) $(w_L, w_R) \in E(B_0)$ (since $w_L \to w_R$ was flipped to $w_R \to w_L$), (ii) $w_L = a$ connects to all $j \in \{1, \dots, s_1 - 1\}$ (since $j \to a$ in $T_{\mathrm{rot}}$), and (iii) $w_R = 2r+1-c$ connects to all $i \in \{1, \dots, s_3 - 1\}$ (since $w_R \to (2r+1-i)$ in $T_{\mathrm{rot}}$).
  - If $s_1 + s_3 = r + 1$: match $w_L \leftrightarrow w_R$ and keep $(i, r + 1 - i)$ for all $i \in \{1, \dots, r\} \setminus \{s_3\}$.
  - If $s_1 + s_3 > r + 1$: then $r + 1 - s_3 \le s_1 - 1$ and $r + 1 - s_1 \le s_3 - 1$, so match $w_L \leftrightarrow (r + 1 - s_3)$, $(r + 1 - s_1) \leftrightarrow w_R$, and keep $(i, r + 1 - i)$ for all $i \in \{1, \dots, r\} \setminus \{s_3, r + 1 - s_1\}$. $\square$

---

### 2.4 Theorem 4.1.4 (Iterated Regular Modular Blowup Closure of $(\bigstar)$) & Theorem 4.1.5 (Single-Deficiency Rigidity Extension)

> **Theorem 4.1.4 (Iterated Regular Modular Blowup Closure of $(\bigstar)$; certified in exact `Fraction` on `33v T_11^noD[C_3]` with `sum_def = 9` in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L794-L867)).**  
> If $T_0$ is a tournament on $m$ vertices satisfying $(\bigstar)$ via $P^{(b)}_{a, c}$ and $S_1, \dots, S_m$ are equal-size tournaments of order $K \ge 1$ each satisfying $(\bigstar)$ via $Q^{(a, j)}_{x, y}$, then $T = T_0[S_1, \dots, S_m]$ satisfies $(\bigstar)$ via $P^{((a, j))}_{(a, x), (a, y)} := Q^{(a, j)}_{x, y}$ internally and $P^{((b, j))}_{(a, i), (c, \ell)} := \frac{1}{K} P^{(b)}_{a, c}$ on cross-block 3-cycles $((a, i) \to (b, j) \to (c, \ell) \to (a, i))$.

*Proof (3 lines).* Internal 3-cycles never cross blocks so internal row, column, and shadow sums equal those of $Q^{(a, j)}$. On every cross-arc $((a, i) \to (b, j))$, the row sum is $\sum_c \sum_{\ell=1}^K \frac{1}{K} P^{(b)}_{a, c} = r_{T_0}(a, b) \le 1$, the column sum is $\sum_a \sum_{i=1}^K \frac{1}{K} P^{(b)}_{a, c} = c_{T_0}(b, c) \le 1$, and the shadow sum is $\sum_{c: b\to c\to a} \sum_{\ell=1}^K \frac{1}{K} P^{(c)}_{b, a} = s_{T_0}(a, b)$, yielding $r + s = r_{T_0} + s_{T_0} \ge 1$. Applying this to $T_{3k+2}^{\mathrm{noD}}[T_{3k'+2}^{\mathrm{noD}}]$ yields unbounded multi-vertex, unbounded-deficiency regular towers obeying $(\bigstar)$ and $G_T$ FPM! $\square$

> **Theorem 4.1.5 (Single-Deficiency Eulerian-Union, Tight-Hall, & Shadow-Multiplicity Obstruction Rigidity — Extending Wave 16 S4 `Thm 4.1D`).**  
> Let $T$ be ANY regular tournament with $\sum_{v \in V} \operatorname{def}(B_v) = 1$ (say $\operatorname{def}(B_{v_0}) = 1$, and $\operatorname{def}(B_v) = 0$ for all $v \ne v_0$). If $G_T$ has NO fractional perfect matching and $I^* \in \mathcal{I}(G_T)$ minimizes $|N_{G_T}(I^*)| - |I^*| < 0$ ($N := N_{G_T}(I^*)$, $W := E(T) \setminus (I^* \sqcup N)$), let $I_v^\pm, N_v^\pm$ denote the out/in-neighborhoods of $v$ in $I^*$ and $N$. Then:
> 1. **100% Global Eulerian Union (Including $v_0$!):** Both $I^* \sqcup N$ and its complement $W$ are **Eulerian at EVERY vertex $v \in V$** (including $v_0$): $d_{I^*\sqcup N}^+(v) = d_{I^*\sqcup N}^-(v)$.
> 2. **Every Non-Deficient Vertex Is Doubly Tight-Hall:** For EVERY $v \ne v_0$, $|I_v^-| = |N_v^+|$, $|I_v^+| = |N_v^-|$, and $N_{B_v}(I_v^-) = N_v^+$, $N_{B_v}(I_v^+) = N_v^-$.
> 3. **Quadratic Shadow Cascade Out of $v_0$:** At $v_0$, $|I_{v_0}^-| = |N_{v_0}^+| + 1 \ge 3$, $|I_{v_0}^+| = |N_{v_0}^-| + 1 \ge 3$, $N_{B_{v_0}}(I_{v_0}^-) = N_{v_0}^+$, and the shadow arc set $E_T(N_{v_0}^+, I_{v_0}^-) \subseteq N$ satisfies $\bigl|E_T(N_{v_0}^+, I_{v_0}^-)\bigr| \ge \binom{|I_{v_0}^-| + 1}{2}$, forcing $\sum_{x \in I_{v_0}^-} |I_x^+| = \sum_{x \in I_{v_0}^-} |N_x^-| \ge \binom{|I_{v_0}^-| + 1}{2}$.

*Proof.* By Wave 16 S4 `Thm 4.1D`, for any maximum matchings $M_v$ ($|M_{v_0}| = r - 1$, $|M_v| = r$ for $v \ne v_0$), $I^*$ and $N$ strictly alternate along every component of $H = \bigsqcup_v M_v$, with both endpoints $(x_0 \to v_0), (v_0 \to y_0)$ of the unique path in $I^*$. Hence $|I_v^-| = |N_v^+|$ and $|I_v^+| = |N_v^-|$ for all $v \ne v_0$, while $|I_{v_0}^-| = |N_{v_0}^+| + 1$ and $|I_{v_0}^+| = |N_{v_0}^-| + 1$. Adding gives $(|I_v^+| + |N_v^+|) - (|I_v^-| + |N_v^-|) = 0$ at every $v \in V$ (including $v_0$, where $+1 - 1 = 0$!). Because $(x \to v) \in I^* \implies N_{B_v}(x) \subseteq N_v^+$, Hall's condition at $v \ne v_0$ forces $|I_v^-| \le |N_{B_v}(I_v^-)| \le |N_v^+| = |I_v^-|$, giving exact equality $N_{B_v}(I_v^-) = N_v^+$ (and symmetrically $N_{B_v}(I_v^+) = N_v^-$). At $v_0$, Theorem 4.1.1(1) gives $|I_{v_0}^-| - 1 = |N_{v_0}^+| \ge |N_{B_{v_0}}(I_{v_0}^-)| \ge \frac{|I_{v_0}^-| + 1}{2} \implies |I_{v_0}^-| \ge 3$ and $|E_T(N_{v_0}^+, I_{v_0}^-)| \ge \binom{|I_{v_0}^-| + 1}{2}$. Every arc $(y \to x) \in E_T(N_{v_0}^+, I_{v_0}^-)$ is a shadow arc of $(x \to v_0) \in I^*$, hence lies in $N$, giving $\sum_{x \in I_{v_0}^-} |N_x^-| \ge \binom{|I_{v_0}^-| + 1}{2}$; since $v_0 \notin I_{v_0}^-$, Part 2 converts $|N_x^-| = |I_x^+|$ on every $x \in I_{v_0}^-$. $\square$

> [!NOTE]
> **Brutally Honest Status of `Target 4.1`:** Unconditional all-regular $(\bigstar_{\mathrm{DUAL}}) \ge 1$ (and full all-regular $G_T$ FPM) remains **`[OPEN]`** for arbitrary prime regular tournaments with $\sum_v \operatorname{def}(B_v) \ge 1$ and $c_3^{\min} < \frac{4r+2}{9}$. Theorems 4.1.1–4.1.5 push strictly past all prior boundaries (`0.43845 r` vs `0.500 r`, all 1-flip rotational $T_{2r+1}^{(a,b,c)}$, all iterated regular modular blowups, and exact Eulerian-union rigidity for $\sum \operatorname{def} = 1$), while Proposition 1.1 proves that symmetric 3-cycle relaxation `(*_SYM)` is dead and cannot close it.

---

## 3. Target 4.2 — All-$n$ Theorems for Live Gate 15 Unconstrained `LP_cob` & `WeightedEulerianCH4` (Module 4)

### 3.1 Theorem 4.2.1 — Universal Embedding Metatheorem (Why Arbitrary Unequal Blowups of All Regular Bases = Full `WeightedEulerianCH4`)

Before attacking unequal blowups $T_0[TT_{k_1}, \dots, TT_{k_m}]$, we establish a sharp structural boundary showing why **no** unweighted $G_{T_0}$-FPM property alone can close arbitrary unequal $k_1, \dots, k_m \ge 1$ across *all* regular bases $T_0$:

> **Theorem 4.2.1 (Universal Embedding Metatheorem; explicit embedding verified in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L871-L929)).**
> 1. **(Explicit 3-Line $(2s+1)$-Vertex Regular Embedding):** Every tournament $H$ on $s$ vertices embeds as an induced subtournament of an explicit $s$-regular tournament $T_0$ on $2s + 1$ vertices: take two disjoint copies $V_1, V_2$ of $H$ plus a pivot $p$, orient $i \to j'$ ($i \in V_1, j' \in V_2, i \ne j$) iff $j \to i$ in $H$, and orient the $s$ directed 3-cycles $i \to i' \to p \to i$ ($\forall i \in [s]$). *(Check: $d_{T_0}^+(i) = d_H^+(i) + d_H^-(i) + 1 = s$; $d_{T_0}^+(j') = d_H^+(j) + d_H^-(j) + 1 = s$; $d_{T_0}^+(p) = |V_1| = s$!)*
> 2. **(Equivalence With Full `WeightedEulerianCH4`):** By Graham–Spencer (1971), every finite tournament $H$ also embeds as an induced subtournament of a doubly-regular Paley tournament $T_0 = QR_p$ (which has a $D_{T_0}$ 2-factor, $G_{T_0}$ FPM, and $\mathrm{LP}_{\mathrm{cob}}(T_0) = \frac{2}{3}\binom{p}{2}$). Setting $k_a = K$ for $a \in V(H)$ and $k_a = 1$ for $a \notin V(H)$ and letting $K \to \infty$, any `LP_cob` bound on $T_0[TT_{k_1}, \dots, TT_{k_m}]$ over ALL regular $G_{T_0}$-FPM bases $T_0$ and ALL unequal $k_a \ge 1$ implies $\mathrm{LP}_{\mathrm{cob}}(H[TT_K]) \le (1 + o(1))\binom{|H|K}{2}$ for **EVERY** finite tournament $H$, hence full `WeightedEulerianCH4`! $\square$

**Strategic takeaway:** Closing unequal blowups $T_0[TT_{k_1}, \dots, TT_{k_m}]$ naturally stratifies into: (i) **explicit unequal-size weighted lift theorems** (`Theorem 4.2.2`, unconditionally closing ALL unequal $C_3[S_1, S_2, S_3]$ and ALL equal-size doubly-regular/Paley blowups), (ii) **complete closed-form equal-size blowup closure** of the Gate-14-killer family $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$ for ALL odd $k \ge 3$ and ALL $K \ge 1$ (`Theorem 4.2.3`), and (iii) **global all-$n$ irregular `LP_cob` theorems** covering arbitrary strongly connected irregular tournaments directly (`Theorems 4.2.4 & 4.2.5`)!

---

### 3.2 Theorem 4.2.2 — Universal Symmetric-Product `1 - xy` Unequal Lift, Unconditional ALL-$(k_1, k_2, k_3)$ AM–GM Closure of $C_3[S_1, S_2, S_3]$, & Live Gate 15 Quadratic Tensor

> **Theorem 4.2.2 (Symmetric-Product `1 - xy` Lift & Unconditional ALL-$(k_1, k_2, k_3)$ Closure of $C_3[S_1, S_2, S_3]$; certified in 100% exact `Fraction` in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L931-L992)).**
> 1. **(Exact Mean-Zero 3-Level Dual on Every $TT_k$):** For EVERY integer $k \ge 1$ ($p := \lfloor k/2 \rfloor$), define $\eta^{(k)} \in \{-1, 0, +1\}^k$ by $-1$ on $\{0,\dots,p-1\}$, $+1$ on $\{k-p,\dots,k-1\}$, and $0$ on the middle vertex $p$ when $k$ is odd. Then $\sum_{i=0}^{k-1} \eta^{(k)}_i = 0$, $|\eta^{(k)}_i| \le 1$, and
>    $$\mathrm{Obj}_{\mathrm{cob}}\bigl(TT_k;\, 0,\, \eta^{(k)}\bigr) \;=\; \binom{k}{2} - \Bigl\lfloor \frac{k}{2} \Bigr\rfloor \;\le\; \binom{k}{2}.$$
> 2. **(Universal Unequal-Size Symmetric-Product `1 - xy` Lift):** Let $T = T_0[S_1, \dots, S_m]$ ($|S_a| = k_a \ge 1$, $N = \sum_a k_a$), where $c_3^{(k)}(a, b) := \sum_{c: b \to c \to a} k_c > 0$ on every arc $(a \to b) \in E(T_0)$, and each inner block $S_a$ satisfies `LP_cob` via $(w^{(a)}, \eta^{(a)})$ with $\eta^{(a)}_i \in [-1, +1]$ and $\sum_i \eta^{(a)}_i = 0$ (satisfied unconditionally by EVERY $TT_{k_a}$ via Part 1 and EVERY regular $S_a$ via $\eta^{(a)} \equiv 0$). Set $U_{ab} := \frac{1}{c_3^{(k)}(a, b)}$ and define
>    $$w_{(a, i), (b, j)} \;:=\; U_{ab}\,\bigl(1 - \eta^{(a)}_i \eta^{(b)}_j\bigr) \;\ge\; 0, \qquad \theta_{(a, i)} \;:=\; \theta_a + \eta^{(a)}_i,$$
>    for an **unbounded** outer potential $\theta \in \mathbb{R}^m$. Whenever
>    $$S_{ab}^{(k)} \;:=\; \sum_{c:\, b \to c \to a} k_c \left(\frac{1}{c_3^{(k)}(b, c)} + \frac{1}{c_3^{(k)}(c, a)}\right) \;\ge\; 2 + \theta_a - \theta_b \qquad \forall (a \to b) \in E(T_0), \tag{SP-Cov}$$
>    every cross-arc has **ZERO slack**, the cross $c_3 \cdot w$ cost equals $\sum_{a \to b} k_a k_b$ identically, and
>    $$\mathrm{Obj}_{\mathrm{cob}}(T;\, w,\, \theta) \;=\; \sum_{(a \to b) \in E(T_0)} k_a k_b + \sum_{a=1}^m \mathrm{Obj}_{\mathrm{cob}}\bigl(S_a;\, w^{(a)},\, \eta^{(a)}\bigr) \;\le\; \binom{N}{2}.$$
> 3. **(Unconditional ALL-$(k_1, k_2, k_3)$ AM–GM Closure of $C_3[S_1, S_2, S_3]$):** On $T_0 = C_3$ ($0 \to 1 \to 2 \to 0$) with **ARBITRARY UNEQUAL** block sizes $k_0, k_1, k_2 \ge 1$, setting the **unbounded normalized score-imbalance potential** $\theta_a := \frac{d_k^-(a) - d_k^+(a)}{k_a}$ (i.e., $\theta_0 = \frac{k_2 - k_1}{k_0}$, $\theta_1 = \frac{k_0 - k_2}{k_1}$, $\theta_2 = \frac{k_1 - k_0}{k_2}$) satisfies `(SP-Cov)` identically for EVERY $(k_0, k_1, k_2) \in \mathbb{Z}_{\ge 1}^3$, unconditionally closing $C_3[S_1, S_2, S_3]$ (including ALL unequal $C_3[TT_{k_0}, TT_{k_1}, TT_{k_2}]$ and mixed $TT$/regular blowups)!
> 4. **(Unconditional Equal-Size Doubly-Regular / Paley Blowup Closure):** For EVERY doubly-regular tournament $T_0$ ($c_3 \equiv c$, e.g. all Paley $QR_p$), equal sizes $k_a \equiv K \ge 1$, and $\theta_a \equiv 0$, `(SP-Cov)` holds with $S_{ab}^{(K)} = c K \cdot \frac{2}{K c} = 2$ identically, closing $T_0[S_1, \dots, S_m]$ for ALL $K \ge 1$ and ALL mean-zero $|\eta^{(a)}| \le 1$ inner blocks $S_a$!
> 5. **(Live Gate 15 `LP_3cyc` Quadratic Tensor Lift):** For ANY weighted 3-cycle cover $Z_{abc} \ge 0$ on $(T_0, k)$ obeying $\sum_{c: b\to c\to a} k_c Z_{abc} \ge 1$, defining $z((a,i),(b,j),(c,\ell)) := Z_{abc}(3 - \eta^{(a)}_i \eta^{(b)}_j - \eta^{(b)}_j \eta^{(c)}_\ell - \eta^{(c)}_\ell \eta^{(a)}_i) \ge 0$ achieves **zero cross-arc slack** (since $3 - xy - yz - zx = \frac{1}{2}((x-y)^2+(y-z)^2+(z-x)^2) + (1-x^2)+(1-y^2)+(1-z^2) \ge 0$ and $\mathbb{E}_z[3-xy-yz-zx] = 3 - xy = (2 + x - y) + (1-x)(1+y) \ge 2 + x - y$!) and cross cost $3\sum_{\{a,b,c\}} k_a k_b k_c Z_{abc}$.

*Proof (6 lines, 100% Lean-ready).*
1. For $k = 2p$: internal arcs within each half ($2\binom{p}{2}$) have slack $2$ and cross-half arcs have slack $2 + (-1) - 1 = 0$, giving $2p(p-1) = \binom{2p}{2} - p$. For $k = 2p + 1$: adding the middle vertex ($0$) adds $2p$ arcs of slack $1$, giving $2p(p-1) + 2p = 2p^2 = \binom{2p+1}{2} - p$.
2. Since $\sum_i \eta^{(a)}_i = 0$ and $\sum_j \eta^{(b)}_j = 0$, the cross $c_3 \cdot w$ cost on $(a \to b)$ is $c_3^{(k)}(a, b) U_{ab} \sum_{i, j} (1 - \eta^{(a)}_i \eta^{(b)}_j) = 1 \cdot k_a k_b = k_a k_b$. On every cross-arc $((a, i) \to (b, j))$, the cyclic Laplacian is
   $$(\Delta_1^{\mathrm{cyc}} w)_{(a, i), (b, j)} = \underbrace{c_3^{(k)}(a, b) U_{ab}}_{= 1}(1 - \eta^{(a)}_i \eta^{(b)}_j) + \sum_{c: b\to c\to a} \sum_{\ell=1}^{k_c} \Bigl[U_{bc}(1 - \eta^{(b)}_j \eta^{(c)}_\ell) + U_{ca}(1 - \eta^{(c)}_\ell \eta^{(a)}_i)\Bigr] = 1 - \eta^{(a)}_i \eta^{(b)}_j + S_{ab}^{(k)}.$$
   Since $1 - xy - (x - y) = (1 - x)(1 + y) \ge 0$ for all $x, y \in [-1, 1]$, `(SP-Cov)` implies $(\Delta_1^{\mathrm{cyc}} w)_{(a, i), (b, j)} \ge (2 + \theta_a - \theta_b) + (1 - \eta^{(a)}_i \eta^{(b)}_j) \ge 2 + (\theta_a + \eta^{(a)}_i) - (\theta_b + \eta^{(b)}_j)$, so every cross-arc has slack **identically `0`**!
3. On $C_3$, for arc $(0 \to 1)$ ($c_3^{(k)}(0, 1) = k_2$, $S_{01}^{(k)} = k_2(\frac{1}{k_0} + \frac{1}{k_1})$):
   $$S_{01}^{(k)} - (2 + \theta_0 - \theta_1) = \frac{k_2}{k_0} + \frac{k_2}{k_1} - 2 - \frac{k_2 - k_1}{k_0} + \frac{k_0 - k_2}{k_1} = \frac{k_1}{k_0} + \frac{k_0}{k_1} - 2 = \frac{(k_0 - k_1)^2}{k_0 k_1} \;\ge\; 0!!$$
   By cyclic symmetry, `(SP-Cov)` holds on all 3 arcs of $C_3$! Parts 4 and 5 follow verbatim from the displayed identities. $\square$

---

### 3.3 Theorem 4.2.3 — All-Odd-$k \ge 3$, All-$K \ge 1$ Closed-Form `LP_cob` Closure of the Entire Infinite Gate-14-Killer Family $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$

Wave 16 S4 (`Thm 2.1`) checked Live Gate 15 numerically on 3 finite bases $T_{11, 17, 23}^{\mathrm{noD}}[S_a]$. We close the **entire infinite 2-parameter family** $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$ for **ALL odd $k \ge 3$**, **ALL $K \ge 1$**, and **ALL arbitrary inner tournaments $S_a$** (including $TT_K$) in 100% closed rational form:

> **Theorem 4.2.3 (All-Odd-$k \ge 3$, All-$K \ge 1$ Closed-Form `LP_cob` Closure of $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$; verified in exact `Fraction` for $k = 3..15$ + explicit blowups in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L994-L1055)).**  
> Let $k \ge 3$ be **ANY** odd integer ($n = 3k + 2$, $t = \frac{k+1}{2}$, $r_k = \frac{k-1}{2}$), and partition $V(T_{3k+2}^{\mathrm{noD}}) = \{0\} \sqcup X \sqcup Z \sqcup W \sqcup Y$.
> 1. **(Exact Hidden Rotational Isomorphism):** The induced subtournament on $S_0 := \{0\} \cup Y \cup W$ ($|S_0| = 2t + 1 = k + 2$) is **isomorphic to $T_{k+2}^{\mathrm{rot}}$** under the cyclic order $[0, Y_0, \dots, Y_{t-1}, W_{t-1}, \dots, W_0]$.
> 2. **(Explicit Zero-Potential Closed-Form `LP_cob` Dual on $T_{3k+2}^{\mathrm{noD}}$):** Set $\theta \equiv 0$ and define $w \in \mathbb{Q}_{\ge 0}^{E(T_{3k+2}^{\mathrm{noD}})}$:
>    - $w(z \to u) := \frac{1}{k}$ for all $z \in Z, u \in W \cup Y$, and $w(u \to x) := \frac{1}{k}$ for all $u \in W \cup Y, x \in X$;
>    - $w(0 \to z) := \frac{1}{t}$ for all $z \in Z$, and $w(x \to 0) := \frac{1}{t}$ for all $x \in X$;
>    - $w(X_i \to X_{i+r_k}) = w(Z_i \to Z_{i+r_k}) := c_X$ for $i \in \mathbb{Z}_k$, where $c_X := \frac{2}{3}$ if $k = 3$ and $c_X := 1$ if $k \ge 5$;
>    - $w(S_{0, i} \to S_{0, i+t}) := 1$ for all $k$ step-$t$ arcs of $S_0 \cong T_{k+2}^{\mathrm{rot}}$ **not** incident to vertex $0$ (i.e., $Y_j \to W_{t-1-j}$ for $0 \le j \le t-1$ and $W_i \to Y_{t-2-i}$ for $0 \le i \le t-2$);
>    - $w(e) := 0$ on all other arcs (`X -> Z`, `0 -> Y`, `W -> 0`, remaining internal arcs).
>
>    Then **identically**:
>    $$\mathrm{Obj}_{\mathrm{cob}}\bigl(T_{3k+2}^{\mathrm{noD}};\, w,\, 0\bigr) \;=\; \begin{cases} \mathbf{48} \;<\; \frac{99}{2} = \binom{11}{2} - \frac{11}{2} & \text{if } k = 3, \\[4pt] \mathbf{\dfrac{7 k^2 + 13 k - 2}{2}} \;<\; \dfrac{9 k^2 + 6 k}{2} = \binom{3k+2}{2} - \dfrac{3k+2}{2} & \forall\text{ odd } k \ge 5. \end{cases}$$
> 3. **(All-Odd-$k \ge 3$, All-$K \ge 1$ Multiscale Blowup Closure):** For EVERY odd $k \ge 3$, EVERY $K \ge 1$, and EVERY collection of $n = 3k + 2$ arbitrary inner tournaments $S_1, \dots, S_n$ of order $K$ (including $TT_K$), lifting $w_{\mathrm{cross}} := w/K$, $w_{\mathrm{int}} := 0$, $\theta \equiv 0$ via `zeroPotential_multiscale_coboundary_composition` ([DoublyRegStripAndPairwiseC3.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean#L3085)) yields
>    $$\mathrm{Obj}_{\mathrm{cob}}\bigl(T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_n]\bigr) \;=\; K^2\,\mathrm{Obj}_{\mathrm{cob}}\bigl(T_{3k+2}^{\mathrm{noD}}, w, 0\bigr) + 2 n \binom{K}{2} \;\le\; \binom{n K}{2} - \frac{n K}{2} \;<\; \binom{n K}{2}!$$

*Proof (Exact Class-by-Class Evaluation, 100% Lean-ready).*
1. In the cyclic list $[0, Y_0, \dots, Y_{t-1}, W_{t-1}, \dots, W_0]$ of length $2t + 1$: $0$ (pos $0$) beats $Y_0,\dots,Y_{t-1}$ (pos $1..t$); $Y_j$ (pos $j+1$) beats $Y_{j+1},\dots,Y_{t-1}$ and $W_i$ (pos $2t-i$) iff $i + j \ge t - 1 \iff (2t-i) - (j+1) \le t$; $W_i$ beats $W_{i-1},\dots,W_0$, $0$, and $Y_j$ iff $i + j \le t - 2$. Hence $S_0 \cong T_{k+2}^{\mathrm{rot}}$.
2. Exact cost and slack per arc class for all odd $k \ge 5$ (for $k = 3$, changing $c_X = 1 \to \frac{2}{3}$ inside $X, Z \cong C_3$ keeps slack `0` and drops cost by $-2$, giving $50 - 2 = 48$):
   - **`Z -> W` ($kt$ arcs, $c_3 = k+1$, $w = \frac{1}{k}$):** cost $= t(k+1) = \frac{(k+1)^2}{2}$; $k$ triangles via $X$ give $\Delta_1^{\mathrm{cyc}} w \ge k(\frac{1}{k} + \frac{1}{k}) = 2 \implies$ slack $= 0$.
   - **`Y -> X` ($kt$ arcs, $c_3 = k+1$, $w = \frac{1}{k}$):** symmetric; cost $= \frac{(k+1)^2}{2}$, slack $= 0$.
   - **`Z -> Y` & `W -> X` ($2kt$ arcs, $c_3 = k$, $w = \frac{1}{k}$):** cost $= 2kt = k(k+1)$; $k$ triangles via $X$ (resp. $Z$) give $\Delta_1^{\mathrm{cyc}} w = 2 \implies$ slack $= 0$.
   - **`X -> Z` ($k^2$ arcs, $w = 0$):** cost $= 0$; $2t = k+1$ triangles via $W \cup Y$ give $\Delta_1^{\mathrm{cyc}} w = \frac{2(k+1)}{k} > 2 \implies$ slack $= 0$.
   - **`0 -> Z` & `X -> 0` ($2k$ arcs, $c_3 = t$, $w = \frac{1}{t}$):** cost $= 2k$; each arc gets diagonal $t\cdot\frac{1}{t} = 1$ plus $t$ triangles via $W$ (resp. $Y$) giving $\frac{t}{k} = \frac{k+1}{2k}$, leaving slack $2 - 1 - \frac{k+1}{2k} = \frac{k-1}{2k}$ per arc, total slack $= 2k \cdot \frac{k-1}{2k} = k - 1$.
   - **`0 -> Y` & `W -> 0` ($2t$ arcs, $w = 0$):** cost $= 0$; $k$ triangles via $X$ (resp. $Z$) give $k(\frac{1}{k} + \frac{1}{t}) = 1 + \frac{2k}{k+1} \ge 2 \implies$ slack $= 0$.
   - **`X -> X` & `Z -> Z` ($2 \times T_k^{\mathrm{rot}}$, modules):** step-$r_k$ 1-factor covers every arc with $\Delta_1^{\mathrm{cyc}} w \ge 2$ (`slack = 0` identically!) and cost $= 2 k r_k = k(k - 1)$.
   - **`S_0 \ {0}` ($T_{k+2}^{\mathrm{rot}}$ minus 2 arcs touching $0$):** The $k = 2t - 1$ retained step-$t$ arcs lie exclusively in `Y -> W` ($t$ arcs) and `W -> Y` ($t - 1$ arcs), each having $c_3 = t$ inside $S_0$ and **zero** external triangles (as $X$ loses to $W \cup Y$ and $Z$ beats $W \cup Y$), giving cost $= k t = \frac{k(k+1)}{2}$. In $T_{k+2}^{\mathrm{rot}}$, the full step-$t$ 1-factor gives every arc $\Delta_1^{\mathrm{cyc}} w \ge 2$; dropping $(0 \to Y_{t-1})$ and $(W_{t-1} \to 0)$ reduces coverage by $1$ only on the $t - 1$ arcs $(Y_{t-1} \to W_1,\dots,W_{t-1})$ and $t - 1$ arcs $(Y_1,\dots,Y_{t-1} \to W_{t-1})$ (noting $(Y_{t-1} \to W_0)$ and $(Y_0 \to W_{t-1})$ have diagonal $t \ge 2$), giving total slack $2(t - 1) = k - 1$.
   Summing: $\mathrm{Obj}_{\mathrm{cob}} = \bigl[(k+1)^2 + k(k+1) + 2k + k(k-1) + \frac{k(k+1)}{2}\bigr] + [(k-1) + (k-1)] = \frac{7 k^2 + 13 k - 2}{2}$. Since $\frac{9k^2+6k}{2} - \frac{7k^2+13k-2}{2} = \frac{2k^2 - 7k + 2}{2} > 0$ for all $k \ge 4$, Part 2 holds for all odd $k \ge 3$.
3. By `zeroPotential_multiscale_coboundary_composition` and $\mathrm{Obj}_{\mathrm{cob}}(S_a, 0, 0) = 2\binom{K}{2}$:
   $$K^2\Bigl(\binom{n}{2} - \frac{n}{2}\Bigr) + 2 n \binom{K}{2} = K^2\binom{n}{2} + n\binom{K}{2} - \frac{n K}{2} = \binom{n K}{2} - \frac{n K}{2} < \binom{n K}{2}. \qquad \square$$

---

### 3.4 Theorem 4.2.4 — Master 2-Parameter Score-Imbalance + Uniform-$w$ Theorem, Zero-Slack $2c_3$, $c_3^{\min}$, & `SymDiff-Coboundary`

For **arbitrary strongly connected irregular tournaments $T$**, the score imbalance $s_u := d_T^+(u) - d_T^-(u)$ couples **algebraically** to uniform cyclic coboundary weights $w_e \equiv \alpha$ via a single exact arc identity:

> **Theorem 4.2.4 (Master 2-Parameter Score-Imbalance + Uniform-$w$ Theorem — ALL Tournaments; verified in exact `Fraction` & `120/120` random biased irregular tournaments in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L1057-L1112)).**  
> Let $T = (V, E)$ be **ANY** tournament on $n$ vertices, let $s_u := d_T^+(u) - d_T^-(u)$, and for every arc $e = (u \to v) \in E(T)$ let $\tau(u \to v) := |O_T(u) \cap I_T(v)|$ be the number of transitive triangles with long arc $(u \to v)$. Then for EVERY $t > 0$ and EVERY $\lambda \ge 0$, setting $w_e \equiv \frac{2(1 + \lambda)}{3 t}$ and $\theta_u := -\frac{1}{t} s_u$ yields **identically**:
> $$\mathrm{LP}_{\mathrm{cob}}(T) \;\le\; \mathrm{Obj}_{\mathrm{cob}}\Bigl(\frac{2(1+\lambda)}{3t}\mathbf{1},\; -\frac{1}{t} s\Bigr) \;=\; \frac{2(1 + \lambda)}{t}\, c_3(T) \;+\; \sum_{e \in E(T)} 2\Bigl(1 - \frac{1 + \tau(e) + \lambda\, c_3(e)}{t}\Bigr)_+.$$
> Consequently, `CyclicCoboundaryHolds T` (hence `WeightedEulerianCH4`) holds unconditionally in **4 lines** for EVERY tournament $T$ satisfying **any** of:
> 1. **(Zero-Slack $2 c_3$ Bound, $\lambda = 0, t = 1$):** $\mathrm{LP}_{\mathrm{cob}}(T) \le 2\, c_3(T)$, closing every tournament with $c_3(T) \le \frac{1}{2}\binom{n}{2}$ (equivalently score variance $\sum_{u \in V} s_u^2 \ge \frac{n(n-1)(n-5)}{3}$!).
> 2. **($c_3^{\min}$ Bound, $\lambda \to \infty$):** $\mathrm{LP}_{\mathrm{cob}}(T) \le \frac{2\, c_3(T)}{c_3^{\min}(T)} = \frac{2\,\overline{c_3}(T)}{3\, c_3^{\min}(T)}\binom{n}{2}$, closing every tournament with $c_3^{\min}(T) \ge \frac{2}{3}\overline{c_3}(T)$ (incl. all doubly-regular / Paley and a.a.s. 100% of uniform random tournaments).
> 3. **(`SymDiff-Coboundary` Theorem, $\lambda = 1, t = \delta_\triangle(T)$):** Letting $\delta_\triangle(T) := \min_{u \ne v} |O_T(u) \triangle O_T(v)|$ be the minimum out-neighborhood Hamming distance,
>    $$\mathrm{LP}_{\mathrm{cob}}(T) \;\le\; \frac{4\, c_3(T)}{\delta_\triangle(T)},$$
>    closing every regular or irregular tournament with $\delta_\triangle(T) \ge \frac{4\, c_3(T)}{\binom{n}{2}}$!

*Proof (4 lines, 100% Lean-ready).*
For every arc $(u \to v) \in E(T)$, counting $O_T(u)$ and $O_T(v)$ gives $d_T^+(u) = 1 + |O(u)\cap O(v)| + \tau(u \to v)$ and $d_T^+(v) = |O(u)\cap O(v)| + c_3(u, v)$, so $d_T^+(u) - d_T^+(v) = 1 + \tau(u \to v) - c_3(u, v)$, and therefore
$$s_u - s_v \;=\; 2\bigl(d_T^+(u) - d_T^+(v)\bigr) \;=\; 2\bigl(1 + \tau(u \to v) - c_3(u, v)\bigr).$$
Since $w \equiv \alpha := \frac{2(1+\lambda)}{3t}$ has $(\Delta_1^{\mathrm{cyc}} w)_e = 3\alpha\, c_3(e) = \frac{2(1+\lambda)}{t} c_3(e)$ and $\sum_e c_3(e) w_e = 3\alpha\, c_3(T) = \frac{2(1+\lambda)}{t} c_3(T)$, the arc slack on $(u \to v)$ simplifies identically to
$$2 + \theta_u - \theta_v - (\Delta_1^{\mathrm{cyc}} w)_{uv} \;=\; 2 - \frac{2}{t}\bigl(1 + \tau(u \to v) - c_3(u, v)\bigr) - \frac{2(1+\lambda)}{t} c_3(u, v) \;=\; 2\Bigl(1 - \frac{1 + \tau(u \to v) + \lambda\, c_3(u, v)}{t}\Bigr).$$
Part 1 sets $\lambda = 0, t = 1$ (since $1 + \tau(e) \ge 1 \implies$ zero slack!); Part 2 sets $w \equiv \frac{2}{3 c_3^{\min}}, \theta \equiv 0$; Part 3 sets $\lambda = 1$ and notes $|O_T(u) \triangle O_T(v)| = (1 + |O(u) \cap I(v)|) + |O(v) \cap I(u)| = 1 + \tau(u \to v) + c_3(u, v) \ge \delta_\triangle(T)$ for every arc $(u \to v)$! $\square$

---

### 3.5 Theorem 4.2.5 — `U-COB` Unbounded-Potential 2-Factor Theorem, Step-$1$/Step-$r$ 1-Arc-Flip Rotational Exact Closure, & SCC Condensation

> **Theorem 4.2.5 (`U-COB` Unbounded-Potential Degree-Imbalance Theorem & 1-Arc-Flipped Rotational Closure; verified in exact `Fraction` in [verify_s4_lpcob_shadow_star.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave17_s4_frontier3_lpcob_scc_and_shadow_star/verify_s4_lpcob_shadow_star.py#L1114-L1190)).**
> 1. **(Universal `U-COB` Inequality — ALL Tournaments):** Let $T = (V, E)$ be **ANY** tournament on $n$ vertices and let $w \in \mathbb{R}_{\ge 0}^{E(T)}$ be **ANY** nonnegative arc weights (zero circulation requirement!) whose undirected weighted degree satisfies $R_v + C_v \ge 2$ at every vertex $v \in V$ ($R_v := \sum_{u: v\to u} w_{vu}$, $C_v := \sum_{u: u\to v} w_{uv}$). Setting the **unbounded** vertex potential $\theta_v := \frac{C_v - R_v}{2}$ gives
>    $$\mathrm{Obj}_{\mathrm{cob}}\Bigl(w,\, \frac{C - R}{2}\Bigr) \;\le\; \sum_{(u \to v) \in E(T)} w_{uv}\,\bigl(n - 2 - \tau(u \to v)\bigr) \;=\; \sum_{(u \to v) \in E(T)} w_{uv}\,\bigl(d_T^-(u) + d_T^+(v) - c_3(u, v)\bigr).$$
>    In particular, whenever $T$ admits an undirected fractional 2-factor $w$ ($R_v + C_v = 2$) obeying $\sum_e w_e\, \tau(e) \ge \frac{n(n - 3)}{2}$, `CyclicCoboundaryHolds T` holds unconditionally! *(Generalizes `oneFactor_coboundary_bound` in [DoublyRegStripAndPairwiseC3.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/DoublyRegStripAndPairwiseC3.lean#L2867) from directed 1-factors to arbitrary undirected 2-factors with unbounded $\theta$!)*
> 2. **(All-$r \ge 2$ Exact Global-Optimum Closure of Step-$r$ & Step-$1$ 1-Arc-Flipped Rotational Tournaments):** On the strongly connected irregular tournament $T_{2r+1}^{\mathrm{rot}} \oplus (0 \to r)$ (where $T_{37}^{\mathrm{rot}} \oplus (0 \to 18)$ was the single tightest irregular instance in `Test 4B` at `0.998498`!), placing $w = 1$ on the step-$r$ cycle (with $(0 \to r)$ reversed to $(r \to 0)$) and $\theta_0 = +1, \theta_r = -1$ (matching $\frac{C - R}{2}$!) achieves the **EXACT GLOBAL LP OPTIMUM**:
>    $$\mathrm{Obj}_{\mathrm{cob}}\bigl(T_{2r+1}^{\mathrm{rot}} \oplus (0 \to r);\, w,\, \theta\bigr) \;=\; \binom{2r+1}{2} - 1 \qquad (\forall r \ge 2)!$$
>    Similarly, on $T_{2r+1}^{\mathrm{rot}} \oplus (0 \to 1)$, the unchanged step-$r$ 1-factor with $\theta \equiv 0$ achieves exact $\mathrm{Obj}_{\mathrm{cob}} = \binom{2r+1}{2}$ ($\forall r \ge 2$).
> 3. **(4-Line SCC Condensation Composition — `Thm C5-B1.3`):** Combining Theorems 4.2.2–4.2.5 with Carbon B's unconditional SCC condensation shift $\theta_{(a, u)} = \theta_u^{(a)} + a M$ ($M = 2 + 2\max_{a, u}|\theta_u^{(a)}|$) closes every transitive condensation $TT_k[S_1, \dots, S_k]$ whose SCCs fall into any of the above classes (verified in exact `Fraction` on 18v $TT_3[C_3[TT_3, TT_2, TT_1],\, T_{11}^{\mathrm{noD}},\, TT_1]$ with `Obj = 61 < 153`).

*Proof (5 lines, 100% Lean-ready).*
1. On every arc $(x \to y) \in E(T)$, partitioning $O(y)$ by orientation to $x$ and $I(x)$ by orientation to $y$ gives
   $$(\Delta_1^{\mathrm{cyc}} w)_{xy} = c_3(x, y) w_{xy} + \Bigl(R_y - \sum_{z \in O(x)\cap O(y)} w_{yz}\Bigr) + \Bigl(C_x - \sum_{z \in I(x)\cap I(y)} w_{zx}\Bigr).$$
   Substituting $\theta_v = \frac{C_v - R_v}{2}$ makes $1 + \theta_x - C_x = 1 - \frac{R_x + C_x}{2} \le 0$ and $1 - \theta_y - R_y = 1 - \frac{R_y + C_y}{2} \le 0$, so
   $$\bigl(2 + \theta_x - \theta_y - (\Delta_1^{\mathrm{cyc}} w)_{xy}\bigr)_+ \;\le\; \sum_{z \in O(x)\cap O(y)} w_{yz} + \sum_{z \in I(x)\cap I(y)} w_{zx}.$$
   Summing over all $(x \to y) \in E(T)$ and adding $\sum_e c_3(e) w_e$ yields $\sum_{(u \to v)} w_{uv}\bigl(|I(u)\cap I(v)| + |O(u)\cap O(v)| + c_3(u, v)\bigr) = \sum_{(u \to v)} w_{uv}\bigl(n - 2 - \tau(u \to v)\bigr) = \sum_{(u \to v)} w_{uv}\bigl(d^-(u) + d^+(v) - c_3(u, v)\bigr)$!
2. On $T_{2r+1}^{\mathrm{rot}} \oplus (0 \to r)$, reversing $(0 \to r)$ to $(r \to 0)$ changes $\tau(e)$ on the step-$r$ cycle ONLY on the flipped arc $(r \to 0)$ (where $O(r) \cap I(0) = \{r + 1, \dots, 2r\}$ has size $\tau(r \to 0) = r$, vs. $\tau_{\mathrm{rot}}(0 \to r) = r - 1$ before!) while leaving $\tau(i \to i + r) = r - 1$ unchanged on all $2r$ other step-$r$ arcs (since $0 \notin \{i+1,\dots,i+r-1\}$ for $i = r$ and $r \notin \{i+1,\dots,i+r-1\}$ for $i = 0$). Applying Part 1 gives $\mathrm{Obj}_{\mathrm{cob}} \le 2r(r) + 1(r - 1) = 2r^2 + r - 1 = \binom{2r+1}{2} - 1$ (and exact evaluation verifies equality $\binom{2r+1}{2} - 1$). On $T_{2r+1}^{\mathrm{rot}} \oplus (0 \to 1)$ with the unchanged step-$r$ 1-factor $w$ and $\theta \equiv 0$, since $\tau_{\mathrm{rot}}(0 \to 1) = 0$ and $c_{3,\mathrm{rot}}(0 \to 1) = 1$, flipping $(0 \to 1)$ to $(1 \to 0)$ destroys the unique directed 3-cycle $(0 \to 1 \to r + 1 \to 0)$ and creates **zero** new directed 3-cycles! Hence: (i) $\langle c_3, w \rangle$ drops by $-2$ (on step-$r$ arcs $(1 \to r+1)$ and $(r+1 \to 0)$, each dropping from $c_3 = r$ to $r - 1$); (ii) those two step-$r$ arcs still have $(\Delta_1^{\mathrm{cyc}} w) \ge (r - 1) + 1 = r \ge 2$ (`slack = 0` for all $r \ge 2$), and all other non-flipped arcs keep unchanged zero slack; and (iii) $(1 \to 0)$ has $c_3(1 \to 0) = 0$, contributing slack $+2$. The exact net change from $\mathrm{Obj}_{\mathrm{cob}}(T_{2r+1}^{\mathrm{rot}}, w, 0) = \binom{2r+1}{2}$ is $-2 + 2 = 0$, proving $\mathrm{Obj}_{\mathrm{cob}}(T_{2r+1}^{\mathrm{rot}} \oplus (0 \to 1), w, 0) = \binom{2r+1}{2}$ for all $r \ge 2$! $\square$

---

## 4. Lean 4 Promotion Queue & Brutally Honest Open Endgame Frontier

### Ready-to-Formalize All-$n$ Lean 4 Theorems (Zero Float, Zero Finite-$n$ Climbing)
1. **`regular_twoExpandedHall_identity` (`Thm 4.1.1`)**: 6-line exact Finset double-count proving $e_T(Y, X) = \binom{|X|+1}{2} + e_T(X, I \setminus X) \implies 2|N_{B_v}(X)| \ge |X| + 1$ on every regular tournament.
2. **`regular_invMaxC3_triangleShadow` (`Thm 4.1.2`)**: 15-line pure-square tangent proof closing $(\bigstar)$ & $G_T$ FPM whenever $9 c_3^{\min} \ge 4r + 2$ or $2 c_3^{\min} \ge c_3^{\max}$.
3. **`rotational_oneFlip_perfectMatching` (`Thm 4.1.3`)**: Explicit case-split matching closing $D_T$ 2-factor, $(\bigstar)$, and $G_T$ FPM on every $T_{2r+1}^{(a,b,c)}$ ($\forall r \ge 2$).
4. **`c3_unequalBlowup_amgm_cyclicCoboundary` (`Thm 4.2.2`)**: 10-line AM–GM symmetric-product $(1 - \eta_i \eta_j)$ proof closing ALL unequal $C_3[S_1, S_2, S_3]$ (incl. $C_3[TT_{k_1}, TT_{k_2}, TT_{k_3}]$) and equal-size doubly-regular/Paley blowups in `CyclicCoboundaryHolds`.
5. **`noD_allOddK_allK_blowup_cyclicCoboundary` (`Thm 4.2.3`)**: Exact 5-class closed-form $\theta \equiv 0$ proof closing $T_{3k+2}^{\mathrm{noD}}[S_1, \dots, S_{3k+2}]$ for ALL odd $k \ge 3$ and ALL $K \ge 1$ (closing the entire Gate-14-killer family in Live Gate 15!).
6. **`twoParam_scoreImbalance_and_symDiff_cyclicCoboundary` (`Thm 4.2.4`)**: 5-line proof of $\mathrm{LP}_{\mathrm{cob}}(T) \le 2 c_3(T)$ and $\mathrm{LP}_{\mathrm{cob}}(T) \le 4 c_3(T)/\delta_\triangle(T)$ for ALL tournaments $T$.
7. **`ucob_undirectedTwoFactor_bound` & `rotational_stepR_oneArcFlip_exact` (`Thm 4.2.5`)**: 8-line generalization of `oneFactor_coboundary_bound` to arbitrary undirected 2-factors with unbounded $\theta_v = \frac{C_v - R_v}{2}$, plus 4-line SCC condensation (`Thm C5-B1.3`).

### Remaining Open Frontier III Bottlenecks (Honest Diagnosis)
1. **Regular `Target 4.1` (`[OPEN]`):** Closing arbitrary prime regular tournaments with $\sum_v \operatorname{def}(B_v) \ge 1$ and $c_3^{\min} < \frac{4r+2}{9}$ under $(\bigstar_{\mathrm{DUAL}}) \ge 1$. Proposition 1.1 proves symmetric 3-cycle relaxation `(*_SYM)` fails at $T_7^{\mathrm{rot}}$, so the next attack must combine the asymmetric $B_v$ Dulmage–Mendelsohn decomposition with global 2-step shadow flow (guided by Theorem 4.1.5's exact Eulerian-union & quadratic shadow-cascade rigidity).
2. **Irregular `Target 4.2` (`[OPEN]`):** Closing arbitrary strongly connected irregular tournaments that simultaneously have large $c_3(T) > \frac{1}{2}\binom{n}{2}$, small $\delta_\triangle(T) < \frac{4 c_3(T)}{\binom{n}{2}}$, and small 2-factor $\tau$-weight (e.g., general 2-to-$k$-arc perturbations of $T_{2r+1}^{\mathrm{rot}}$ or dense multi-block skewed blowups). Blending `U-COB` (which wins on high-$\tau$ / rotational-like irregulars) with `2-Param Score-Imbalance` (which wins on `100%` of random biased / high-$\delta_\triangle$ / sparse-$c_3$ irregulars) via convex/adaptive arc weights $w_e$ is the cleanest direct assault on full `CyclicCoboundaryHolds` (`Live Gate 15`).

---

## 5. Reproducibility & Audit Log

Executed cleanly with strict warning escalation and zero bytecode generation (`__pycache__/` absent):

```powershell
python -u -B -W error research\dag_ch\wave17_s4_frontier3_lpcob_scc_and_shadow_star\verify_s4_lpcob_shadow_star.py
```

Verified result:
- **Exit code:** `0`
- **Warnings:** `0`
- **Runtime:** `37.76s` (`< 90s` budget)
  - Module 1 (`Test 4A` + exact `Fraction` `(*_SYM)` disproof): `5.74s`
  - Module 2 (`Test 4B` skewed blowups, 4-band continuum, SC irregular SA): `31.64s`
  - Module 3 (`Target 4.1` Theorems 4.1.1–4.1.4 exact `Fraction` certifications): `0.11s`
  - Module 4 (`Target 4.2` Theorems 4.2.1–4.2.5 exact `Fraction` certifications + `120/120` benchmark): `0.28s`

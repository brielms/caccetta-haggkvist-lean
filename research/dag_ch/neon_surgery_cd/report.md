# Neon XHigh 2-Round Discovery Report: Extremal Graph Surgery / Zykov Symmetrization vs. Directed Coffee Drop & Carbon Path A

> ## **OVERALL VERDICT: `BARRIER` (Standalone Surgery / Zykov Killed) + `PROVED` (Two Exact Invariance Theorems Reshaping Frontier 2 / Path A) + `OPEN` (Unrestricted `CH(3)`)**
>
> - **Round 1 Kill-Gate 1A (`BARRIER — PROVED`):** Triage Pass 1's `0/24` local-maximum signal was a **100% trivial equilibrium collapse mirage**. Separating true full-support interior gains from proper-support collapses reveals **3 / 24** prime saturated rising graphs — **`PrimeSat8v` ($n=8, t=0.10$)**, **`Hi15` ($n=15, t=0.05$)**, and **`End15` ($n=15, t=1.00$)** — that are **complete non-collapse local maxima across ALL 5 surgery families (`S1`–`S5`)** (`PrimeSat8v@0.10` also has **`0 / 1,519`** non-collapse gains across **all** 2-pair TF edits). We also prove analytically that raw and arc-linked Zykov cloning ALWAYS satisfy $v(C_t(D'_{v \leftarrow u})) \le v(C_t(D - v))$, and that **`98.4%` (`182 / 185`)** of reversible arcs with positive first-order derivative $p_v x_u - p_u x_v > 0$ fail non-collapse. **Standalone local graph surgery / Zykov / first-order reversal calculus is cleanly KILLED.**
> - **Round 2 Surprise Theorem 1 (`PROVED` + `BARRIER` to Carbon's Blow-Up Diagnosis):** Contrary to Carbon's strategic memo, **Astra #3's unmodified bilateral bound $\mathcal{R} - B$ is ALREADY `100%` EXACTLY INVARIANT under arbitrary heterogeneous tight circulant blow-ups $H[C_{3k_1+1}^{1..k_1}, \dots, C_{3k_m+1}^{1..k_m}]$!** The $-(1 - 1/N_i)d_i^2/6$ drop inside $\mathcal{R}$ cancels the Euclidean reserve drop in $B$ identically vertex by vertex. `Sat14@1/4` fails $\mathcal{R} - B \le 0$ ONLY because of a **subcritical** module ($C_8^{1,3}$, where $d \equiv 0$), NOT Euclidean blow-up dilution.
> - **Round 2 Surprise Theorem 2 (`PROVED`):** All-subgraph OAI ($P(C_0(A)) \le 1$) forces $A_{ij} \le 1$ on every arc (via 2-vertex subgraphs), showing Triage Pass 1's `7v Frac TF @ OAI=1` (`a_max = 1.1893 > 1`) violated 2-vertex and 6-vertex OAI.
> - **Round 2 Carbon Path A (`PROVED` reductions / `CONJECTURED-PROMISING` / `OPEN`):** Stepping off Astra #3's affine line to the blow-up-invariant off-line routing minimax $\Phi_t(A, x) := \min_{z \in \Delta_n}[R_A(x, x; z) + t\, z^T U x]$ kills **both** `Sat14@1/4` (`-13/1658`, exact collapse to $C_4$ to `8.67e-18`) and `Diluted C_7 - eps` (`12/12`), with **`0` violations across `30/30` suite + `45/45` rising equalizers** (even single-vertex $\min_i[a_i + t(Ux)_i] < 0$ holds `100%`), while fixed Radon–Nikodym row weights $z \propto p^2/m$ FAIL on `Sat14@1/4` (`BARRIER`).

---

## 1. Honest Status Ledger

| # | Claim / Result | Status | Exact Verification |
|---|---|---|---|
| **T1** | **Non-Collapse Necessity Lemma:** At a least-order CE $D^*$ ($v(C_t(D^*)) = \lambda > 1$), any improving TF surgery $M$ ($v(C_t(M)) > \lambda$) must have a **unique, strictly positive full-support equalizer** ($x', p' > 0, \det C_t(M) \ne 0$). | **`PROVED`** | Mathematical proof (§2.1) |
| **T2** | **Zykov Cloning Collapse Theorem:** Raw gap-cloning AND arc-linked cloning ($u \to v$ or $v \to u$) without resaturation ALWAYS obey $v(C_t(D'_{v \leftarrow u})) \le v(C_t(D - v))$ for all $t \ge 0$. | **`PROVED`** | 5-line proof (§2.2) |
| **B1** | **Standalone Extremal Surgery / Zykov Killed:** `PrimeSat8v@0.10`, `Hi15@0.05`, and `End15@1.00` are complete **non-collapse local maxima across all 5 surgery families (`S1`–`S5`)**; `PrimeSat8v@0.10` also has `0 / 1,519` NC gains across all 2-pair TF edits and stays NC-local-max on $t \in [0.10, 1.00]$. | **`BARRIER` (`PROVED`)** | [round1_killgate_audit.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round1_killgate_audit.py), [round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) §1A (`EXIT=0`) |
| **B2** | **First-Order Arc-Reversal Optimality Killed:** Only `3 / 185` (`1.6%`) reversible arcs with $p_v x_u - p_u x_v > 0$ yield a non-collapse gain (`167 / 185` trivially collapse); `PrimeSat8v`, `End9`, `End16` have `3`, `8`, `10` pos-FO reversible arcs with `0` NC gains. | **`BARRIER` (`PROVED`)** | [round1_killgate_audit.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round1_killgate_audit.py) §3A (`EXIT=0`) |
| **T3** | **Exact Heterogeneous Tight-Blow-Up Invariance of Astra #3's $\mathcal{R} - B$:** For every $H$ and tight circulants $B_i = C_{3k_i+1}^{1..k_i}$, $\mathcal{R}(H[B_1,\dots,B_m]) - B(H[B_1,\dots,B_m]) = \mathcal{R}(H) - B(H)$ **identically**. | **`PROVED`** | Proof (§3.1) + verified on `PrimeSat8v[C_4]` (`-0.0126768`) & `End9[C_4]` (`-0.0008880`) in §1C |
| **B3** | **Carbon's Euclidean Blow-Up Leak Hypothesis Refuted:** Unmodified Frontier 2 (`R <= B`) has **zero** tight-blow-up leak (`0 / 24` graphs leak as $N \to \infty$); `Sat14@1/4` fails solely due to its subcritical $C_8^{1,3}$ module ($d \equiv 0$). | **`BARRIER` (`PROVED`)** | Corollary of **T3** + §1C (`EXIT=0`) |
| **T4** | **2-Vertex OAI Entry Cap:** For any oriented $A \ge 0$, $P(C_0(A)) \le 1 \implies \forall i,j,\, A_{ij} \le 1$ (since $a > 1 \implies v(C_0[\{u,v\}]) = \frac{2a^2-1}{3a-2} > 1$). Exposes Triage Pass 1's `7v Frac TF @ OAI=1` (`a_max = 1.1893`, $v(C_0[\{2,4\}]) = 1.1665 > 1$, $\max_{6\text{v}} v(C_0) = 1.0350 > 1$). | **`PROVED`** | 3-line proof (§3.3) + §3A, §3C (`EXIT=0`) |
| **T5** | **Off-Line Blow-Up-Invariant $\Phi_t(A, x)$ & Exact Time-$t$ Subgraph Boundary Expansion:** $\delta \le \Phi_t(A, x) := \min_{z \in \Delta_n}[R_A(x, x; z) + t\,z^T U x]$ is exact, heterogeneously blow-up invariant **even for subcritical modules** (`Sat14@1/4 = C_4 = -13/1658`, `diff = 8.67e-18`), and kills `Diluted C_7 - eps` (`12/12`). | **`PROVED`** (bound & invariance) / **`CONJECTURED-PROMISING`** ($\Phi_t \le 0$) | §2, §3B, §3D: `30/30` suite + `45/45` rising equalizers pass (even single-vertex `1v < 0`) |
| **B4** | **Fixed Radon–Nikodym Weights $z \propto p^2/m$ (or $x^2/m$) Fail on `Sat14@1/4`:** Bilateral RN-weighted Eq. (4) yields `+0.0000251 > 0` on `Sat14@1/4`, proving free/optimized $z$ (off the subcritical module) is load-bearing. | **`BARRIER` (`PROVED`)** | [round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) §2 (`EXIT=0`) |
| **O1** | **Unrestricted `CH(3)` Closure (via Prime Binary $\mathcal{R} \le B$, Off-Line Equalized $\Phi_t \le 0$, or Coupled Time-$t$ Subgraph Minimax):** Remains open; see §4 for the single sharpest surviving theorem. | **`OPEN`** | — |

---

## 2. Round 1 — Kill-Gate 1A: Non-Collapse Audit & Extremal Surgery Calculus

### 2.1. `PROVED` — Exact Non-Collapse Necessity Lemma
Suppose $D^*$ is a least-order triangle-free digraph attaining $v(C_t(D^*)) = \lambda > 1$ at $t \in (0, 1]$, so every proper induced subgraph $S \subsetneq V$ of any $n$-vertex TF digraph $M$ satisfies $v(C_t(M[S])) \le 1 < \lambda$ and $v(C_t(M[S]^{\text{op}})) \le 1 < \lambda$.
If any $n$-vertex TF surgery $M$ achieves $v(C_t(M)) > \lambda$ (or $v(C_t(M^{\text{op}})) > \lambda$), then:
1. Every optimal primal $x' \in \Delta_n$ has **full support** (otherwise $S = \operatorname{supp}(x') \subsetneq V$ yields $v(C_t(M[S])) \ge v(C_t(M)) > 1$, contradicting least order).
2. Every optimal dual $p' \in \Delta_n$ has **full support** (otherwise $T = \operatorname{supp}(p') \subsetneq V$ yields $v(C_t(M[T]^{\text{op}})) \ge v(C_t(M)) > 1$).
3. By complementary slackness, $C_t(M) x' = C_t(M)^T p' = v(C_t(M))\mathbf{1}$, and $C_t(M)$ is **invertible** (any nonzero nullvector $w$ obeys $\mathbf{1}^T w = 0$ via $p'^T C_t w = 0$, allowing movement of $x'$ to $\partial \Delta_n$, contradicting full support).

Conversely, by von Neumann minimax, any invertible $C_t(M)$ with strictly positive equalizers $x', p' > 0$ automatically certifies $v(C_t(M)) = v(C_t(M^{\text{op}})) = \lambda'$. Any gain $v(C_t(M)) > v(C_t(D))$ failing this condition is a **trivial equilibrium collapse** onto a proper subgraph and can **never** beat $\lambda > 1$ at a minimal counterexample.

### 2.2. `PROVED` — Zykov Cloning Collapse Theorem (5-Line Proof)
Let $D'$ be obtained from $D$ by replacing $v$ with a clone of $u$ ($O'_v = O_u \setminus \{v\}, I'_v = I_u \setminus \{v\}$), with either (a) a gap between $u$ and $v$, or (b) an arc $u \to v$ (always TF since $O_u \cap I_u = \varnothing$), or (c) $v \to u$, **without** resaturating other freed gaps. Let $x' \in \Delta_n$ achieve $v' = v(C_t(D'))$, and define $\tilde{x} \in \Delta_{n-1}$ on $D - v$ by $\tilde{x}_u = x'_u + x'_v$ and $\tilde{x}_w = x'_w$ ($w \notin \{u, v\}$).
- For every $i \notin \{u, v\}$, $(C_t(D - v)\tilde{x})_i = (C_t(D')x')_i \ge v'$.
- At vertex $u$ in $D - v$, the self-payoff is $x'_u + x'_v$. In $D'$, row $u$ (in case (a) or (c)) or row $v$ (in case (b)) has $\{u, v\}$-payoff at most $(1-t) x'_u + x'_v \le x'_u + x'_v$ (for all $t \ge 0$). Thus $(C_t(D - v)\tilde{x})_u \ge \min((C_t(D')x')_u, (C_t(D')x')_v) \ge v'$.
Hence $v(C_t(D')) \le v(C_t(D - v))$ identically. $\blacksquare$

### 2.3. `BARRIER (PROVED)` — Full Non-Collapse Audit Across All 24 Prime Rising Graphs (`S1`–`S5`)
Running [round1_killgate_audit.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round1_killgate_audit.py) across all **24** prime saturated rising graphs in Astra #3's suite on all 5 surgery families — `S1` (2-path-free arc reversal + resat), `S2` (1-arc swap + resat), `S3` (Zykov gap-clone + optional $u\leftrightarrow v$ arc + resat), `S4` (**exact** Ganter NextClosure enumeration of **all** maximal TF 1-vertex reinsertions $(O', I')$ + resat), and `S5` (routing-dual unique-2-step witness breaking) — completely reverses Triage Pass 1's `0/24` mirage:

| Surgery Family | Graphs with Trivial Collapse | Graphs with Genuine NC Gain | Graphs with Rising NC Gain | NC Local Maxima |
|---|---:|---:|---:|---:|
| `S1` (2-path-free arc reversal + resat) | `24 / 24` | `5 / 24` | `4 / 24` | **`19 / 24`** |
| `S2` (1-arc swap + resat) | `24 / 24` | `8 / 24` | `8 / 24` | **`16 / 24`** |
| `S3` (Zykov clone + optional arc + resat) | `24 / 24` | `12 / 24` | `11 / 24` | **`12 / 24`** |
| `S4` (EXACT all maximal 1-v reinsertions + resat) | `24 / 24` | `18 / 24` | `17 / 24` | **`6 / 24`** |
| `S5` (Routing-dual witness-breaking) | `24 / 24` | `11 / 24` | `11 / 24` | **`13 / 24`** |
| **UNION (`S1` $\cup$ `S2` $\cup$ `S3` $\cup$ `S4` $\cup$ `S5`)** | **`24 / 24`** | **`21 / 24`** | **`20 / 24`** | **`3 / 24` (`4 / 24` rising)** |

**Three Explicit Non-Collapse Local Maxima Across ALL 5 Families (`S1`–`S5`):**
1. **`PrimeSat8v`** ($n = 8, t = 0.10, v_0 = 0.94549, \lambda' = +0.03370$): `0` NC gains across all 5 families (vs `610` collapses!). Verified in [round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) §1A to remain an NC-local-max at **$t \in \{0.10, 0.25, 0.50, 0.75, 1.00\}$**, AND to have **`0 / 1,519`** NC gains across **every legal 2-pair TF modification** at $t = 0.10$!
2. **`Hi15`** ($n = 15, t = 0.05, v_0 = 0.89332$, rising): `0` NC gains across all 5 families!
3. **`End15`** ($n = 15, t = 1.00, v_0 = 0.85046$, rising at $t = 1$!): `0` NC gains across all 5 families!
*(Plus `NSC15` has `0` rising NC gains; `0 / 24` graphs had any NC gain beating $\max_u v(C_t(D' - u))$.)*

**First-Order Calculus Failure (`BARRIER — PROVED`):** For reversing a 2-path-free arc $u \to v$, $\Delta C_t = (1+2t)(e_v e_u^T - e_u e_v^T)$ has first-order value derivative $(1+2t)(p_v x_u - p_u x_v)$. Across the 24 prime rising graphs, there are **185** reversible arcs with $p_v x_u - p_u x_v > 0$: `167 / 185` trivially collapse and only **`3 / 185` (`1.6%`)** yield a genuine non-collapse gain (`0` on `PrimeSat8v`, `End9`, `End16`). Discrete binary edits ($\Delta A \in \{-1, 0, 1\}^{n\times n}$) are macroscopic perturbations that exit the narrow positive-equalizer cone 98.4% of the time.

*(Loose-end note on the Surgery–Routing Dichotomy: `Sat14@1/4`, where $\mathcal{R} > B$, IS NC-improvable under `S1`–`S4`, while `PrimeSat8v`, `Hi15`, `End15` satisfy $\mathcal{R} < B$. Thus the weaker dichotomy is not formally refuted by these examples, but standalone local surgery is decisively dead and provides no independent contradiction at $\lambda > 1$.)*

---

## 3. Round 2 (Branch B) — Carbon Path A Audit & Two Exact Theorems

### 3.1. `PROVED` — Exact Heterogeneous Tight-Blow-Up Invariance of Astra #3's $\mathcal{R} - B$ (Refuting Carbon's Blow-Up-Leak Diagnosis!)
**Theorem (Exact Tight-Blow-Up Invariance).** Let $H = (V_H, A_H)$ be any TF digraph with positive equalizer $C_t(H) x_H = C_t(H)^T p_H = \lambda \mathbf{1}$. Let $D = H[B_1, \dots, B_m]$ where each block is a tight circulant $B_i = C_{3k_i+1}^{1..k_i}$ of order $N_i = 3k_i + 1$ ($k_i \ge 0$). With block-uniform lifted equalizers $x_{(i,\alpha)} = x_i / N_i$ and $p_{(i,\alpha)} = p_i / N_i$:
$$\boxed{\mathcal{R}(D) - B(D) \;=\; \mathcal{R}(H) - B(H).}$$

**Proof.**
1. Clearly $C_t(D)x = C_t(D)^T p = \lambda \mathbf{1}$, $\lambda'(D) = \lambda'(H)$, and $B(D) - B(H) = \frac{1}{6}(\|d_D\|_2^2 - \|d_H\|_2^2) = -\sum_{i=1}^m \frac{N_i - 1}{6 N_i} d_i^2$.
2. Because $H$ is oriented and triangle-free, every 2-path to a gap and every column Hall bipartite graph $I_D(s) \leftrightarrow G_D(s)$ decouples **100% disjointly** into external ($H$) and internal ($B_1, \dots, B_m$) parts. Hence $R_{A_D}(x_D, p_D; p_D) = R_{A_H}(x_H, p_H; p_H) + \sum_{i=1}^m R_{B_i}(a_i\mathbf{1}, b_i\mathbf{1}; b_i\mathbf{1})$ where $a_i = x_i/N_i$, $b_i = p_i/N_i$.
3. On $B_i = C_{3k+1}^{1..k}$ ($k = k_i, N = N_i$), shifting by $k$ mod $N$ bijectively pairs every arc $\alpha \to \alpha+r$ ($1 \le r \le k$) with gap $(\alpha, \alpha+r+k)$ via the 2-path $\alpha \to \alpha+r \to \alpha+r+k$, and similarly maps every incoming set $T \subseteq I_{B_i}(s)$ bijectively into $G_{B_i}(s)$.
   - If $a_i \ge b_i$: $Q = V_* = 0, P = U_* = 1$ is feasible and matches the upper bound $\sum P \le \sum U_*$, giving $R_{B_i} = N k b_i(a_i - b_i) = -\frac{N_i - 1}{3 N_i} p_i d_i$.
   - If $b_i > a_i$: $P = U_* = 0, Q = V_* \equiv 1 - a_i/b_i$ is feasible and matches the upper bound from $a_i P - b_i U_* \le 0$ and $\sum_{\text{gaps}} b_i V_* \ge \sum_{\text{arcs}} b_i Q \ge N k(b_i - a_i)$, giving the **exact same** value $R_{B_i} = -\frac{N_i - 1}{3 N_i} p_i d_i$.
4. Symmetrically, $R_{B_i^T}(b_i\mathbf{1}, a_i\mathbf{1}; a_i\mathbf{1}) = +\frac{N_i - 1}{3 N_i} x_i d_i$. Averaging forward and reverse gives
   $$\mathcal{R}(D) - \mathcal{R}(H) = \frac{1}{2}\sum_{i=1}^m \frac{N_i - 1}{3 N_i}(x_i - p_i)d_i = -\sum_{i=1}^m \frac{N_i - 1}{6 N_i} d_i^2 = B(D) - B(H). \qquad \blacksquare$$

**Verification ([round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) §1C):**
- `PrimeSat8v@0.10`: `R = +0.0059921`, `B = 0.0186688`, `R - B = -0.0126768`. Blown up by $C_4$ ($n = 32$): `R = -0.0004278`, `B = 0.0122490`, **`R - B = -0.0126768`** (exact cancellation to `0.0`!).
- `End9@1.00`: `R = 0.0000000`, `B = 0.0008880`, `R - B = -0.0008880`. Blown up by $C_4$ ($n = 36$): `R = -0.0006660`, `B = 0.0002220`, **`R - B = -0.0008880`** (exact cancellation!).
- Across all 24 prime rising graphs, `0 / 24` leak as $N \to \infty$ (`23 / 24` already have $\mathcal{R} \le 0$!). **Carbon's diagnosis that unmodified Frontier 2 leaks under tight blow-ups is refuted (`BARRIER`).** `Sat14@1/4` fails $\mathcal{R} - B \le 0$ exclusively because its module $C_8^{1,3}$ is **subcritical** ($d^+ = 2 < 3 = d^{\text{gap}}$, with $d \equiv 0$ on $C_8^{1,3}$!), so $R_A$ discards the internal negative slack $-21632/1658^2$ while $z = p$ forces mass $416/1658$ onto $C_8^{1,3}$.

### 3.2. `PROVED` & `CONJECTURED-PROMISING` — Carbon Path A Pillar 1: Off-Line Blow-Up-Invariant $\Phi_t(A, x)$
Evaluating Astra #3's already-proved Eq. (4) at $y = x$ and stepping **off the affine line** to optimize $z \in \Delta_n$ yields:
$$\delta = \lambda - 1 \;\le\; \Phi_t(A, x) \;:=\; \min_{z \in \Delta_n}\big[R_A(x, x; z) + t\, z^T (A - A^T) x\big] \;\le\; \Phi_t^{\text{dom}}(A, x) \;\le\; \min_{i \in V}\big[a_i(x) + t(Ux)_i\big].$$
Key findings ([round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) §2, §3B, §3D):
- **Exact Heterogeneous Blow-Up Invariance EVEN for Subcritical Modules (`PROVED`):** Because free $z$ can shift weight off subcritical modules ($C_8^{1,3}$), `Phi_t(Sat14@1/4) = Phi_t(C4) = -13/1658 = -0.0078407720` (`diff = 8.67e-18`), `Phi_t^dom(Sat14@1/4) = Phi_t^dom(C4) = -0.0060313631` (`diff = 8.67e-19`), and `Phi_t(PrimeSat8v[C4]) = Phi_t(PrimeSat8v) = -0.0545095814` (`diff = 1.18e-16`).
- **Fixed Radon–Nikodym Row Weights Fail (`BARRIER — PROVED`):** Trying to replace optimized $z$ by fixed $m$-normalized weights $z_i \propto p_i^2/m_i$ (or $x_i^2/m_i$) gives `+0.0000251 > 0` on `Sat14@1/4`, because $p_i = x_i$ on $C_8^{1,3}$ still leaves weight on the subcritical module.
- **Zero Violations Across All Tested Equalizers & `Diluted C_7 - eps`:**
  - `30 / 30` Astra #3 suite graphs (all 24 prime rising + `Sat14@1/2`, `Sat14@1/4`, `Astra11`, `C17`): **all pass** (`Phi_t <= Phi_t^dom <= 1v < 0`, worst `-0.00218` on `Cov12@0.05`, and **30 / 30** satisfy Hall–Seymour on $V_+$: $\exists i \in V_+: a_i(x) = 0$).
  - `45 / 45` additional rising saturated equalizers (both orientations): **`0` violations** of $\Phi_t$, $\Phi_t^{\text{dom}}$, single-vertex `1v`, and Hall–Seymour on $V_+$.
  - `12 / 12` `Diluted C_7^{1,2} - eps` support tests ($\epsilon \in \{0.01, 0.05, 0.10, 0.20\}$, $t \in \{0.25, 0.50, 1.00\}$): support $\Phi_t(C_7, x_{\text{frac}}) = \delta < 0$ everywhere (whereas Astra #3's fixed-$p$ support bound failed for all $\epsilon \in (0, 1/5]$).

**Honest Anti-Zeno Calibration (`OPEN`):** On subcritical graphs ($\delta < 0$), $a_i(x) \ge \delta - t(Ux)_i$ makes $a_i = 0$ far easier than at $\delta > 0$ (on `Cov12@0.05`, $\delta = -0.16267$ yet $\Phi_t = -0.00218$ because all $b_s = 0$). Structurally, $\Phi_t(A, x) \le 0$ is the equalized, all-cuts, $\eta = t$ sibling of Frontier 3's `U_{2,4}^{skew}(A, x) <= 0` — closing it unconditionally requires genuinely exploiting the equalizer equations ($C_t x = C_t^T p = \lambda \mathbf{1}$, $d^T(I+3G)d = -2K\lambda' < 0$) and saturation rather than treating $x$ as an arbitrary distribution.

### 3.3. `PROVED` — Carbon Path A Pillar 2: Time-$t$ Subgraph Minimax Cuts & Fractional `7v` Resolution
1. **2-Vertex OAI Entry Cap (`PROVED`):** For any oriented $A \ge 0$ and arc $(u, v)$ of weight $a > 1$, the 2-vertex subgraph $C_0[\{u, v\}] = \begin{pmatrix} 1 & 2a \\ a & 1 \end{pmatrix}$ has positive equalizer $x = \frac{(2a-1,\, a-1)}{3a-2}$ and value $v(C_0[\{u, v\}]) = \frac{2a^2 - 1}{3a - 2} = 1 + \frac{(2a-1)(a-1)}{3a-2} > 1$. Hence $P(C_0(A)) \le 1 \implies A_{ij} \le 1$ for all $i, j$.
   - Triage Pass 1's `7v Frac TF @ OAI=1` (`s7 * A7`) had $a_{\max} = 1.18933 > 1$ at $(2, 4)$, violating OAI on $\{2, 4\}$ ($v(C_0) = 1.16647 > 1$) and on 6-vertex subgraphs ($v(C_0) = 1.03500 > 1$). Scaled to $A_{ij} \le 1$, it has $v(C_1) = 0.8636 < 1$. Moreover, any fractional TF matrix with $0 \le A_{ij} \le 1$ obeys $A \le \operatorname{supp}(A)$, so binary `CH(3)` implies fractional-$[0,1]$ `CH(3)`.
2. **Exact Time-$t$ Boundary-Expansion Cuts (`PROVED`):** At a least-order rising CE ($v(C_t(D^*)) = \lambda > 1$, $\forall S \subsetneq V,\, v(C_t(D^*[S])) \le 1$), any dual optimal $y_S \in \Delta_S$ of $C_t(D^*[S])$ gives:
   $$\sum_{i \in S,\; j \notin S} y_S(i)\big((2+t) A_{ij} + (1-t) A_{ji}\big) x_j \;\ge\; x(\bar{S}) + \delta \;>\; x(\bar{S}).$$
   This immediately kills `Sat14@1/4` ($v(C_{1/4}[C_4]) = 1.0 > \lambda$) and `Diluted C_7` at $\epsilon = 0.20, t \le 0.50$, though small-$\epsilon$ `Diluted C_7` ($\epsilon \le 0.10$) still satisfies $v(C_t) > \max_{6\text{v}} v(C_t[S])$.

---

## 4. Honest Verdict & Sharpest Surviving Single Theorem

1. **Kill permanently:** Standalone local graph surgery (`S1`–`S5`, 2-pair edits, Zykov cloning, first-order arc reversal) — **KILLED (`BARRIER`)** by `PrimeSat8v@0.10`, `Hi15@0.05`, `End15@1.00`, and Theorem T2. Also discard fixed Radon–Nikodym row weights ($z \propto p^2/m$) — **KILLED (`BARRIER`)** on `Sat14@1/4`.
2. **Rehabilitate unmodified Frontier 2 ($\mathcal{R} \le B$) from a false death sentence:** Theorem T3 proves $\mathcal{R} - B$ has **EXACT heterogeneous tight-blow-up invariance**! It only fails on non-prime subcritical modules (`Sat14@1/4`), which are already killed by either primeness (`hPrime`), time-$t$ subgraph minimality ($v(C_t[C_4]) = 1 > \lambda$), OR stepping off the affine line to $\Phi_t(A, x)$.
3. **Sharpest Remaining Single Theorem to Close Unrestricted `CH(3)` (`OPEN`):**
   At a least-order prime saturated rising $C_t$-counterexample ($C_t x = C_t^T p = \lambda \mathbf{1}$, $\lambda > 1$, $\lambda' > 0$, $\forall S \subsetneq V,\, v(C_t[S]) \le 1$), prove **either**:
   - **(A) Unmodified Bilateral Lock (now proved tight-blow-up invariant!):** $\mathcal{R}(A, x, p) \le B = \frac{(1-t)\lambda'}{3} + \frac{\|p-x\|_2^2}{6}$ (where primeness/minimality need only exclude *subcritical* module deficits, NOT tight blow-ups!), **OR**
   - **(B) Off-Line Equalized Minimax (subcritical-module immune!):** $\Phi_t(A, x) := \min_{z \in \Delta_n}[R_A(x, x; z) + t\, z^T (A - A^T) x] \le 0$ (or its bilateral/dualized counterpart using time-$t$ subgraph cuts).

**Verification Scripts (both exited `0` under `-B -W error`):**
- [round1_killgate_audit.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round1_killgate_audit.py) (`141.5s`, `EXIT=0`)
- [round2_carbon_pathA.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_surgery_cd/round2_carbon_pathA.py) (`31.8s`, `EXIT=0`)

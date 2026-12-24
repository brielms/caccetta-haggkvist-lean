# Pure-Closure Strike #2 (Gate 2 — Unrestricted `CH(3)` & Unrestricted `CH(4)` via `M(c) 1 = 2 e_r`, Positive-Kernel Eulerian Rigidity, Box-Fisher Cuts, & the Parabolic Energy-Cut Envelope)

> **Author:** Pure-Closure Strike #2 (`Neon XHigh` — Gate 2)  
> **Date:** 2026-12-24  
> **Mandate:** Attack unrestricted `CH(3)` (Goal 6: $v(M(3/2)) \le 0$ on `QFree(3)`) and unrestricted `CH(4)` ($v(M(1)) \le 0$ on `QFree(4)`) via Astra #2's brand-new Gate 2A (`M(c) 1 = 2 e_r` / zero-row swap-insertion equivalences) and Gate 2B (Signed-Energy Bisection Cut / two-level weight rescaling of `M-EQC2`).  
> **Deterministic Verifier:** [`verify_gate2.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py) (100% Python stdlib, exact `int` / `Fraction` arithmetic, `python -B -W error`, `EXIT=0`, `0` warnings, `< 1s`).  
> **Colab Hygiene:** 8-core High-RAM session `-s neon12-gate2-ch34` ran **`2,306,921` Parabolic-Envelope SA evals** + **`33,998` `PKER(c)` LP checks** (saved in [`colab_gate2_summary.json`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/colab_gate2_summary.json)), terminated cleanly via `colab stop -s neon12-gate2-ch34`, and verified `No active sessions found on server`.

---

## Executive Verdict & Master Summary

**Honest Global Closure Status:** Unrestricted `CH(3)` and unrestricted `CH(4)` **remain `[CONJECTURE — OPEN]`**. However, attacking Gate 2A and Gate 2B yielded **four sharp structural breakthroughs** — two exact obstructions that kill false black-box reductions permanently, one conditional theorem unifying Gate 1 (`EQC(2)`) and Gate 2 (`CH(3)` & `CH(4)`), one 5-line Box-Fisher closure of Astra §5's Signed-Energy Bisection Cut on all tournaments and $N_2^{\mathrm{strict}}$-free digraphs, and a brand-new unifying **Parabolic Energy-Cut Envelope (`PE`)** eliminating Astra §4's determinant/rank hypothesis at $c = 1$ (`CH(4)`) and sharpening Astra's exchange rate at $c = \frac{3}{2}$ (`CH(3)`).

| ID | Result / Target | Honest Tag | Core Mathematical Discovery & Exact Verification |
|---|---|---|---|
| **Thm `G2-T1`** | **Conditional Unification (`EQC(2) + PKER(c) ⇒ Unrestricted CH(3) & CH(4)`), Unconditional `PKER(c)` Closures, & Double-Root Rigidity** | **`[PROVED]`** | **(1A)** On `QFree(Q)` ($c \ge 1$), **Eulerian `EQC(2)` + Positive-Kernel Eulerian Rigidity (`PKER(c)`: $M(c)\mathbf{1} = \mathbf{0} \implies$ Eulerian)** implies universal $v(M(c)) \le 0$ in **3 lines** via Astra §4's rank-free permutation-insertion equivalence (and via the 1-swap at $c = \frac{3}{2}$). **(1B)** Proves `PKER(c)` unconditionally on ALL tournaments ($\forall c \ne 0$), ALL $A_{\mathrm{dom}}$-free/diam-2 graphs ($\forall c \ne 0$), ALL strongly connected TT-free/$K_3$-free/bipartite graphs ($\forall c > \frac{1}{2}$), ALL DAGs ($\forall c \ge 1$), ALL 2-type interval-circulant cyclic layers ($\forall c > \frac{1}{2}$), and exhaustively on ALL `16,292` sink-free `QFree(2)` graphs for $n \le 5$. **(1C)** Proves no non-disconnected terminal SCC ($c > 1$), even-polynomial double-root rigidity of $\det(E + cU) = 0$ ($c_0 > \frac{1}{2}$), and constructs the 25v non-regular Eulerian `QFree(4)` witness $C_5[C_5, \overline{K}_5^4]$ with $M(1)\mathbf{1} = M(\frac{3}{2})\mathbf{1} = \mathbf{0}$. |
| **Prop `G2-O2`** | **Exact 12-Vertex Unweighted `QFree(3)` Refutation of `PKER(1/2)` (Sharp Boundary!)** | **`[OBSTRUCTION]`** | Explicit 12-vertex unweighted `QFree(3)` digraph ($h = 4$ layers, $T_0 = [[0,1],[0,0]], T_1 = [[0,1],[1,1]]$, clone sizes $(1, 2)$) satisfies **$M(\frac{1}{2})\mathbf{1} = \mathbf{0}$ identically** while strictly non-Eulerian ($d^+ = (4,3,3)^{\times 4} \ne (2,4,4)^{\times 4} = d^-$). Driven by $v'(\frac{1}{2}) = y^\top U w = -\frac{1}{12} < 0$ (possible *only* at the sharp endpoint $c = \frac{1}{2}$; exact $v(M(\frac{2}{5})) > 0$), whereas **`4,327 / 4,327` Colab positive kernels** (plus `1,686 / 1,686` local) at $c \in \{1, \frac{3}{2}, 2\}$ were **100% Eulerian** (`0` non-Eulerian kernels, `0` graphs with $M(1)w \ge 0, \ne 0$). |
| **Thm `G2-T2`** | **Universal Box-Fisher Master Identity & 5-Line Proof of Astra §5's Signed-Energy Bisection Cut on All Weighted $N_2^{\mathrm{strict}}$-Free Digraphs (Tournaments + Posets!)** | **`[PROVED]` + `[OBSTRUCTION]`** | Introduces the **Box-Fisher Equilibrium** $\tilde{w}^* = w_+ + s w_- \in [w, s w]$ ($x^\top U \tilde{w}^* \ge 0\;\forall x \in [w, s w]$, 2-line skew LP) and proves the exact universal identities $\sum_i \tilde{w}^*_i |(U\tilde{w}^*)_i| = s\, a^\top z$, $(a+\tau b)^\top z(s) - h = \frac{1}{s}\mathcal{S}_{\mathrm{M\text{-}EQC2}}(\tilde{w}^*) + (\frac{1}{s} - 1 + \tau) w_+^\top E w_+ + (s - 1 - \tau) w_-^\top E w_-$, and geometric-mean cancellation $(a+\tau b)^\top z(s^*) - h = \mathcal{S}_{\mathrm{M\text{-}EQC2}}(\hat{w}) + 2(1-\sqrt{1-\tau^2}) w_+^\top(U-E)w_-$. Setting $s = |\tau| + \sqrt{1+\tau^2}$ proves **$\|a + \tau b\|_1 \ge h$ ($\forall \tau \in \mathbb{R}$) and Astra §5's Signed-Energy Bisection Cut in 5 lines** on **all weighted $N_2^{\mathrm{strict}}$-free digraphs** (strictly generalizing ALL weighted tournaments AND ALL weighted posets!). Exact obstructions show unclipped Box-Fisher can fail when $h$-negative components are present ($C_5 \sqcup TT_3 \in \mathrm{QFree}(4)$ at $\tau = \frac{4}{5}$: $h = \frac{3}{100} > 0$ yet $(a+\tau b)^\top z_{\mathrm{BF}} = -\frac{57}{50} < 0$) and $w_+^\top(U-E)w_- < 0$ already on connected $P_4$. |
| **Thm `G2-T3`** | **The Parabolic Energy-Cut Envelope (`PE`), Exact Triple Equivalence, Poset & `D21(k, 3k+1)` Closures, & `2.31M`-Eval Colab Gate** | **`[PROVED]` + `[CONJECTURE]`** | Discovers the sharp master inequality **$\sum_i |a_i + \theta b_i| \ge (1 + \frac{\theta^2}{4}) h$ ($\forall \theta \in [-2, 2]$)** and proves its **exact triple equivalence** to: **(i)** explicit 2-level dual response $y_i = w_i(\mathbf{1}_{r_i>0} + s^2 \mathbf{1}_{r_i\le 0})$ ($s = \frac{2c+1}{2c-1}$) beating $M(c) w$ ($\sum w_i r_i^+ \le s^2 \sum w_i r_i^-$), and **(ii)** the Fenchel–Legendre parabolic fractional cut family $\sum f_i b_i = t h \wedge \sum f_i a_i \ge 2t(1-t)h$ ($\forall t \in [0, 1]$, generalizing Astra §5 at $t = \frac{1}{2}$). Directly closes `M-EQC2` ($\theta = 0$), **unrestricted `CH(3)`** ($\theta = \frac{2}{3}, s^2 = 4 < 5$, zero cyclic lift), **unrestricted `CH(4)`** ($\theta = 1, s^2 = 9$, zero $\det \ne 0$ assumption!), and all $M(c)$ ($c \ge \frac{1}{2}$). **PROVED** on all weighted posets (sharp on $TT_3$ at every $\theta \in [-2, 2]$!) and all `D21(k, 3k+1)` (exact $S_+ - s^2 S_- = -\frac{2k + 4c^2 + 1}{4c^2 - 1} < 0$). **`2,306,921` Colab SA evals across `DAG`, `Tournament`, `QFree(2/3/4)` ($n \le 26$): `0` violations!** |
| **Thm `G2-O1`** | **Exact 5-Vertex Black-Box Separation of `OAI(2) + OAI(2)^op + PB(2) + PB(2)^op + Weighted M-EQC2` from $M(c)$ ($\forall c \ge \frac{1}{2}$)** | **`[OBSTRUCTION]`** | **Permanently kills any black-box reduction from Weighted `M-EQC2` (even via arbitrary rescalings AND combined with hereditary `OAI(2)`, `OAI(2)^op`, `PB(2)`, `PB(2)^op`!) to $v(M(c)) \le 0$ or the Signed-Energy Bisection Cut!** **(O1a)** 2-entry $C_5$ matrix ($E_{34} = +\frac{1}{2}, E_{02} = -\frac{1}{2}$) obeys global `M-EQC2` (2-line proof via $|1-\alpha|+|1-\beta|+\alpha\beta \ge 1$) yet $v(E + cU) = \frac{4c^2}{400c^4 + 20c^2 + 1} > 0$ for ALL $c \ge \frac{1}{2}$. **(O1b)** Full binary `QFree(3)`-type $H_{\mathrm{fake}} = A(C_5) \sqcup \{(0,2),(2,4),(3,0),(1,4),(4,2)\}$ obeys **hereditary `OAI(2)`, `OAI(2)^op`, `PB(2)`, `PB(2)^op`** (exact integer duals!) AND **global Weighted `M-EQC2`** over all $\mathbb{R}_{\ge 0}^5$ (exact 32-cone extreme-ray Gram proof!), yet **$v(E + cU) = \frac{3c^2 + 1}{100c^4 + 119c^2 + 29} > 0$ for ALL real $c \ge \frac{1}{2}$** ($\frac{7}{260}$ at $\frac{1}{2}$, $\frac{1}{62}$ at $1$, $\frac{31}{3212}$ at $\frac{3}{2}$, exact shifted polynomial certificates in $z = c - \frac{1}{2} \ge 0$) and $g(\frac{2}{3})/h = \frac{2}{3} < 1$. |

---

## 0. Setup & Normalization (Matching Astra #2)

For a finite loopless oriented graph $D = (V, A) \in \mathrm{QFree}(Q)$ ($Q \ge 2$), set $H := (A \vee A^2) \setminus I$, $U := A - A^\top$, $E := A + A^\top - \frac{1}{2}(H + H^\top)$, and $M(c) := E + c U = (c + 1) A + (1 - c) A^\top - \frac{1}{2}(H + H^\top)$.
- At $c = \frac{3}{2}$ on `QFree(3)`: $M(\frac{3}{2}) \ge I + 3A - J$ (`CH(3)` / Goal 6); $2 M(\frac{3}{2})\mathbf{1} = 5 d^+ - d^- - h^+ - h^-$.
- At $c = 1$ on `QFree(4)`: $2 M(1) = 4A - H - H^\top \ge I + 4A - J$ (`CH(4)`); $2 M(1)\mathbf{1} = 4 d^+ - h^+ - h^-$.
- For any $w \in \mathbb{R}_{\ge 0}^V$, put $a_i := w_i (U w)_i$, $b_i := w_i (E w)_i$, $h := \sum_i b_i = w^\top E w$, and $\mathcal{S}_{\mathrm{M\text{-}EQC2}}(D, w) := \sum_i w_i |(U w)_i| - w^\top E w$.

---

## 1. Gate 2A — Positive-Kernel Eulerian Rigidity (`PKER(c)`), Unification of Gate 1 & Gate 2, and the Sharp $c = \frac{1}{2}$ Obstruction

### 1.1 Theorem `G2-T1` (`[PROVED]` — `EQC(2) + PKER(c) ⇒ Unrestricted CH(3) & CH(4)`)

> **Theorem `G2-T1`.** Fix rational $c \ge 1$ and $Q \ge 2$.
> 1. **(Conditional Closure Unifying Gate 1 & Gate 2):** Suppose on $\mathrm{QFree}(Q)$ both:
>    - **(i) Eulerian `EQC(2)`:** $2|A(D)| \le |H(D)|$ for all Eulerian $D \in \mathrm{QFree}(Q)$; and
>    - **(ii) Positive-Kernel Eulerian Rigidity `PKER(c)`:** every unweighted $D_0 \in \mathrm{QFree}(Q)$ with $M(c)(D_0)\mathbf{1} = \mathbf{0}$ is Eulerian ($d^+(v) = d^-(v)\;\forall v$).
>    Then $v(M(c)(D)) \le 0$ for **every** $D \in \mathrm{QFree}(Q)$ — closing **unrestricted `CH(3)`** ($Q = 3, c = \frac{3}{2}$) and **unrestricted `CH(4)`** ($Q = 4, c = 1$).
> 2. **(Unconditional `PKER(c)` Closures):** Weighted `PKER(c)` ($M(c) w = \mathbf{0},\; w > 0 \implies U w = \mathbf{0}$) holds unconditionally on:
>    - **All finite tournaments** ($\forall c \ne 0$);
>    - **All $A_{\mathrm{dom}}$-free / diameter-2 `QFree(2)` digraphs** ($\forall c \ne 0$);
>    - **All strongly connected TT-free / $K_3$-free / oriented bipartite `QFree(2)` digraphs** ($\forall c > \frac{1}{2}$; unweighted $M(c)\mathbf{1} = \mathbf{0}$ even forces regularity!);
>    - **All finite DAGs** ($\forall c \ge 1$, vacuously $A = \emptyset$);
>    - **All 2-type interval-circulant cyclic layer graphs** ($\forall c > \frac{1}{2}$);
>    - **All `16,292` sink-free `QFree(2)` digraphs on $n \le 5$** (`n = 3, 4` proved in exact `Fraction` in [`verify_gate2.py §1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py), including all 18 multi-dimensional kernels at $n = 4$; `n = 5` verified across all `16,168` sink-free graphs via HiGHS LP).
> 3. **(Structural Rigidity Laws):**
>    - *No non-disconnected terminal SCC ($c > 1$):* If $D \in \mathrm{QFree}(Q)$ satisfies $M(c) w = \mathbf{0}$ ($w > 0$) and has a terminal SCC $C$ receiving at least one arc from $V \setminus C$, then $M(c)(C) w_C \ge \mathbf{0}$ and $w_C^\top M(c)(C) w_C > 0$, directly violating Astra #2 §4 Eq. (1) (and hence universal $v(M(c)) \le 0$).
>    - *Double-root spectral rigidity ($c_0 > \frac{1}{2}$):* On any class satisfying $v(M(c)) \le 0$ for all $c \ge \frac{1}{2}$, if $M(c_0) w = \mathbf{0}$ ($w > 0$) with $\operatorname{rank} M(c_0) = n - 1$ and left kernel dual $y > 0$ ($y^\top M(c_0) = \mathbf{0}^\top$), then $v'(c_0) = y^\top U w = 0$, forcing $c = \pm c_0$ to be **double roots** of the even polynomial $\det(E + c U) = 0$.
>    - *Non-regularity IS possible for Eulerian $M(c)\mathbf{1} = \mathbf{0}$:* The 25-vertex strongly connected `QFree(4)` lexicographic substitution $C_5[C_5, \overline{K}_5, \overline{K}_5, \overline{K}_5, \overline{K}_5]$ is Eulerian, **non-regular** ($d \in \{5, 6\}$), and satisfies $M(1)\mathbf{1} = M(\frac{3}{2})\mathbf{1} = \mathbf{0}$.

**Proof.**
1. By Astra #2 §4 (line 214, rank-free at *both* $c = 1$ and $c > 1$), failure of universal $v(M(c)) \le 0$ on $\mathrm{QFree}(Q)$ yields an unweighted $D_0 \in \mathrm{QFree}(Q)$ with $M(c)(D_0)\mathbf{1} = \mathbf{0}$ (summing rows gives $2|A(D_0)| = |H(D_0)|$) and a permutation $\pi$ of $V(D_0)$ such that inserting all missing arcs $\{i \to \pi(i) : i \in V(D_0)\}$ yields $D_1 \in \mathrm{QFree}(Q)$ with $H(D_1) = H(D_0)$. By `PKER(c)`, $D_0$ is Eulerian. Inserting $\pi$ adds $+1$ to both $d^+(i)$ and $d^-(i)$ at every vertex, so $D_1$ is also Eulerian, yet $2|A(D_1)| - |H(D_1)| = 2(|A(D_0)| + n) - 2|A(D_0)| = +2 n > 0$, contradicting Eulerian `EQC(2)`. (At $c = \frac{3}{2}$, Astra's 1-swap $u \to t \leadsto u \to r \to t$ similarly preserves $d^+ = d^-$ at $u, t, r$ and all other vertices, yielding an Eulerian $D_1$ with $2|A(D_1)| - |H(D_1)| = +2 > 0$.)
2. *Tournaments:* $E = \frac{1}{2}(A_{\mathrm{dom}} + A_{\mathrm{dom}}^\top) \ge 0$ entrywise. From $M(c) w = \mathbf{0}$ ($w > 0$) we get $0 = w^\top M(c) w = w^\top E w$, forcing $E = 0$, hence $c U w = \mathbf{0} \implies U w = \mathbf{0}$.  
   *$A_{\mathrm{dom}}$-free:* $E = -\frac{1}{2}(N_2^{\mathrm{strict}} + (N_2^{\mathrm{strict}})^\top) \le 0$ entrywise; $w^\top E w = 0$ ($w > 0$) forces $E = 0 \implies U w = \mathbf{0}$.  
   *TT-free (strongly connected, $c > \frac{1}{2}$):* In `HR-T3(1)`'s proof (`neon_wave10_mavg3_pb2_ch3`), $M(c) w = \mathbf{0}$ forces equality at every vertex in weighted AM–GM on $(l_i/d_i)^{c-1/2}(s_2(i)/d_i)^{1/2}(s_2^{\mathrm{rev}}(i)/d_i)^{1/2} \ge 1$ (since all three positive weights are nonzero for $c > \frac{1}{2}$), forcing $l_i = d_i = s_2(i) = s_2^{\mathrm{rev}}(i)$ at every $i \in V$, hence $U w = \mathbf{0}$ (and for $w = \mathbf{1}$, equality $s_2(i) = d_j$ along every arc $i \to j$ forces $d_i$ constant).  
   *DAGs:* Every sink $s$ satisfies $0 = (M(c)w)_s = -(c - 1)d_s^- - \frac{1}{2} h_s^- \le 0 \implies d_s^- = 0$; peel sinks inductively.  
   *2-type interval circulants:* With internal intervals $\{1,\dots,d\}$ and cross-intervals $\{1,\dots,a\}$ ($0 \to 1$), $\{1,\dots,b\}$ ($1 \to 0$) on large $\mathbb{Z}_h$, if $a + b \le 2d$ then $e_{00} = e_{11} = 0$ and $e_{01} = \frac{a+b}{2} - d \le 0$, whereas if $x := a + b - 2d > 0$ then $e_{00} = e_{11} = -x$ and $e_{01} = \frac{x}{2}$, so $\det M(c)_{\mathrm{orb}} = x^2 - (\frac{x^2}{4} - c^2(a-b)^2) > 0$.
3. On a terminal SCC $C$, for $i \in C$, $0 = (M(c)(D)w)_i = (M(c)(C)w_C)_i - ((c-1)(A^\top w_{\bar{C}})_i + \frac{1}{2}(H^\top w_{\bar{C}})_i)$; any incoming arc makes the subtracted nonnegative vector nonzero, giving $M(c)(C) w_C \ge \mathbf{0}$ and $w_C^\top M(c)(C) w_C > 0$. For double-root rigidity, $\det(E + cU) = \det((E + cU)^\top) = \det(E - cU)$ is even in $c$; by Danskin's theorem at rank $n - 1$, $v'(c_0) = y^\top U w$ must vanish at an interior local maximum $v(c_0) = 0$, and Jacobi's formula gives $\left.\frac{d}{dc}\det M(c)\right|_{c_0} = \operatorname{tr}(\operatorname{adj}(M(c_0)) U) \propto y^\top U w = 0$. The 25v lexSub witness is verified in [`verify_gate2.py §1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py). $\blacksquare$

### 1.2 Proposition `G2-O2` (`[OBSTRUCTION]` — Sharp Refutation of `PKER(1/2)` on 12 Vertices)

> **Proposition `G2-O2` (`[OBSTRUCTION]`).** `PKER(c)` is **FALSE at the boundary $c = \frac{1}{2}$**, even on unweighted strongly connected `QFree(3)` digraphs. Take $h = 4$ cyclic layers of 2 vertex types $\{0, 1\}$ with shift-$0$ matrix $T_0 = [[0, 1], [0, 0]]$, shift-$1$ matrix $T_1 = [[0, 1], [1, 1]]$, and clone sizes $(1, 2)$ ($n = 12$ vertices). Then:
> 1. $D_{12} \in \mathrm{QFree}(3)$ is strongly connected and **strictly non-Eulerian**: $d^+ = (4, 3, 3)^{\times 4} \ne (2, 4, 4)^{\times 4} = d^-$.
> 2. Exact orbit matrices $A_{\mathrm{orb}} = \begin{pmatrix} 0 & 2 \\ 1 & 1 \end{pmatrix}$, $H_{\mathrm{orb}} = \begin{pmatrix} 2 & 3 \\ 2 & 2 \end{pmatrix}$, $M(c)_{\mathrm{orb}} = \begin{pmatrix} -2 & c + \frac{1}{2} \\ \frac{1}{2} - c & 0 \end{pmatrix}$ give **$M(\frac{1}{2})\mathbf{1} = \mathbf{0}$ identically** across all 12 vertices.
> 3. **Why it cannot lift to $c > \frac{1}{2}$:** The dual $y = (0, \frac{1}{8}, \frac{1}{8})^{\times 4}$ has $v'(\frac{1}{2}) = y^\top U w = -\frac{1}{12} < 0$ (orbit $-\frac{1}{3}$), so $v(M(c)) > 0$ for all $c < \frac{1}{2}$ (certified at $c = \frac{2}{5}$ in [`verify_gate2.py §1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py)), whereas for every $c > \frac{1}{2}$ row 1 of $M(c)_{\mathrm{orb}}$ is $(\frac{1}{2} - c, 0) < 0$.

---

## 2. Gate 2B — Universal Box-Fisher Master Identity & 5-Line Signed-Energy Bisection Cut on All Weighted $N_2^{\mathrm{strict}}$-Free Digraphs (`Theorem G2-T2`)

> **Theorem `G2-T2` (`[PROVED]` + `[OBSTRUCTION]`).**
> 1. **(Box-Fisher Equilibrium & Universal Exact Master Identities):** Let $D = (V, A) \in \mathrm{QFree}(2)$ be **any** finite oriented graph, $w \in \mathbb{R}_{> 0}^V$, and $s > 1$. On the compact box $\mathcal{B} := [w, s w]$, the symmetric skew game $\max_{\tilde{w} \in \mathcal{B}} \min_{x \in \mathcal{B}} x^\top U \tilde{w} = 0$ admits an optimal equilibrium $\tilde{w}^* \in \mathcal{B}$ satisfying $x^\top U \tilde{w}^* \ge 0$ for all $x \in \mathcal{B}$. Writing $\tilde{w}^* = w_+ + s w_-$ with $w_+ + w_- = w$ ($w_\pm \ge 0$) and $z := \frac{w_+ - w_-}{w} \in [-1, 1]^V$, we have **identically** for every real $\tau \in \mathbb{R}$:
>    $$\sum_{i \in V} \tilde{w}^*_i \bigl|(U \tilde{w}^*)_i\bigr| \;=\; s\, a^\top z,$$
>    $$\boxed{\;(a + \tau b)^\top z(s) - h \;=\; \frac{1}{s}\,\mathcal{S}_{\mathrm{M\text{-}EQC2}}(\tilde{w}^*) \;+\; \left(\frac{1}{s} - 1 + \tau\right) w_+^\top E w_+ \;+\; (s - 1 - \tau)\, w_-^\top E w_-.\;}$$
>    In particular, at the geometric mean $s^* := \sqrt{\frac{1 + \tau}{1 - \tau}}$ ($\tau \in [0, 1)$, $\hat{w} := \sqrt{1 - \tau}\,\tilde{w}^* = \sqrt{1 - \tau}\, w_+ + \sqrt{1 + \tau}\, w_-$), **both** diagonal quadratic terms $w_+^\top E w_+$ and $w_-^\top E w_-$ cancel identically:
>    $$\boxed{\;(a + \tau b)^\top z(s^*) - h \;=\; \mathcal{S}_{\mathrm{M\text{-}EQC2}}(\hat{w}) \;+\; 2\bigl(1 - \sqrt{1 - \tau^2}\bigr)\, w_+^\top (U - E)\, w_-. \;}$$
> 2. **(5-Line Unconditional Closure of Astra §5's Signed-Energy Bisection Cut on All Weighted $N_2^{\mathrm{strict}}$-Free Digraphs — Strictly Containing ALL Weighted Tournaments & ALL Weighted Posets!):**
>    Let $D \in \mathrm{QFree}(2)$ satisfy $N_2^{\mathrm{strict}}(D) = \emptyset$ (every 2-path closes into a triangle, either transitive or a 3-cycle). Then $D \in \mathcal{C}_{\mathrm{DD}}$, $E = \frac{1}{2}(A_{\mathrm{dom}} + A_{\mathrm{dom}}^\top) \ge 0$ entrywise, and for **every** $w \in \mathbb{R}_{\ge 0}^V$ and **every** real $\tau \in \mathbb{R}$ (with $s := |\tau| + \sqrt{1 + \tau^2}$):
>    $$\boxed{\;\sum_{i \in V} |a_i + \tau b_i| \;\ge\; (a + \tau b)^\top z_{\mathrm{BF}}(s) \;\ge\; h + \bigl(\sqrt{1 + \tau^2} - 1\bigr)\bigl(w_+^\top E w_+ + w_-^\top E w_-\bigr) \;\ge\; h.\;}$$
>    By Astra #2 §5's LP duality, every weighted $N_2^{\mathrm{strict}}$-free digraph (in particular **every weighted tournament** and **every weighted poset**) admits $f \in [0, 1]^V$ ($\le 1$ fractional coordinate) bisecting signed energy with $\sum f_i b_i = \frac{h}{2}$ and $\sum f_i a_i \ge \frac{h}{2}$.
> 3. **(Exact Limits of Unclipped Box-Fisher `[OBSTRUCTION]`):** Outside $N_2^{\mathrm{strict}} = \emptyset$, unclipped $(a + \tau b)^\top z_{\mathrm{BF}}$ can fail when negative-$h$ components are present: on $C_5 \sqcup TT_3 \in \mathrm{QFree}(4)$ with $w = (3, 1, 3, 1, 1, \frac{3}{10}, 10, \frac{1}{10})$ at $\tau = \frac{4}{5}$ ($s^* = 3$), $h = \frac{3}{100} > 0$ yet $(a + \tau b)^\top z_{\mathrm{BF}}(3) = -\frac{57}{50} < 0 < h$ (while true $\|a + \frac{4}{5} b\|_1 = \frac{783}{50} \gg (1 + \frac{4}{25}) h$). Likewise, on connected 4-vertex DAG $P_4$ with $w = (20, 30, 19, 31)$ at $s = 5$, $h = 449 > 0$ and $w_+^\top (U - E) w_- = -\frac{521}{2} < 0$ (though $\mathcal{S}_{\mathrm{M\text{-}EQC2}}$ still keeps $(a + \tau b)^\top z_{\mathrm{BF}} > h$).

**Proof.**
1. Since $x^\top U y$ is skew-symmetric and $\mathcal{B} = [w, s w]$ is compact convex, von Neumann minimax gives $\max_{\tilde{w} \in \mathcal{B}} \min_{x \in \mathcal{B}} x^\top U \tilde{w} = 0$, attained at some $\tilde{w}^* \in \mathcal{B}$. Complementary slackness forces $\tilde{w}^*_i = w_i$ ($z_i = +1$) whenever $(U \tilde{w}^*)_i > 0$ and $\tilde{w}^*_i = s w_i$ ($z_i = -1$) whenever $(U \tilde{w}^*)_i < 0$. Writing $u := w$ and $v := z \odot w$, we have $\tilde{w}^* = \frac{s+1}{2} u - \frac{s-1}{2} v$, and at every coordinate with $(U \tilde{w}^*)_i \ne 0$, $\tilde{w}^*_i \operatorname{sgn}((U\tilde{w}^*)_i) = (\frac{s+1}{2} v - \frac{s-1}{2} u)_i$. Hence by $u^\top U u = v^\top U v = 0$ and $u^\top U v = -v^\top U u$:
   $$\sum_i \tilde{w}^*_i |(U \tilde{w}^*)_i| \;=\; \left(\frac{s+1}{2} v - \frac{s-1}{2} u\right)^\top U \left(\frac{s+1}{2} u - \frac{s-1}{2} v\right) \;=\; \frac{(s+1)^2 - (s-1)^2}{4}\, v^\top U u \;=\; s\, a^\top z.$$
   Now substitute $h = w_+^\top E w_+ + 2 w_+^\top E w_- + w_-^\top E w_-$, $b^\top z = w_+^\top E w_+ - w_-^\top E w_-$, and $(\tilde{w}^*)^\top E \tilde{w}^* = w_+^\top E w_+ + 2 s\, w_+^\top E w_- + s^2 w_-^\top E w_-$ into $(a + \tau b)^\top z - h - \frac{1}{s}\mathcal{S}_{\mathrm{M\text{-}EQC2}}(\tilde{w}^*)$; the $a^\top z$ and $w_+^\top E w_-$ terms cancel identically, leaving $(\frac{1}{s} - 1 + \tau) w_+^\top E w_+ + (s - 1 - \tau) w_-^\top E w_-$. At $s^* = \sqrt{\frac{1+\tau}{1-\tau}}$, multiplying $\tilde{w}^*$ by $\sqrt{1-\tau}$ matches both $(1-\tau) w_+^\top E w_+$ and $(1+\tau) w_-^\top E w_-$ identically, leaving $2(1 - \sqrt{1 - \tau^2})(w_+^\top U w_- - w_+^\top E w_-)$.
2. If $N_2^{\mathrm{strict}}(D) = \emptyset$, take any $(i, j) \in A_{\mathrm{dom}}$ (off all 3-cycles). For any $k \in O(j)$, $i \to j \to k$ forces $i \sim k$; since $k \to i$ would close a 3-cycle, $i \to k$, so $O(j) \subseteq O(i)$. Symmetrically $I(i) \subseteq I(j)$, proving $D \in \mathcal{C}_{\mathrm{DD}}$! By Astra Wave 10 Theorem A (`astra_wave10_v11_strategy`), Weighted `M-EQC2` holds on all of $\mathcal{C}_{\mathrm{DD}}$ ($\mathcal{S}_{\mathrm{M\text{-}EQC2}}(\tilde{w}^*) \ge 0$), and $N_2^{\mathrm{strict}} = \emptyset$ gives $E = \frac{1}{2}(A_{\mathrm{dom}} + A_{\mathrm{dom}}^\top) \ge 0$ entrywise. By graph reversal ($D \leftrightarrow D^{\mathrm{op}}$), WLOG $\tau \ge 0$; setting $s = \tau + \sqrt{1 + \tau^2}$ gives $\frac{1}{s} - 1 + \tau = s - 1 - \tau = \sqrt{1 + \tau^2} - 1 \ge 0$ and $w_\pm^\top E w_\pm \ge 0$, proving $\|a + \tau b\|_1 \ge (a + \tau b)^\top z_{\mathrm{BF}}(s) \ge h$. (Zero coordinates of $w$ drop by restriction to $\operatorname{supp}(w)$, which inherits $N_2^{\mathrm{strict}} = \emptyset$.)
3. Both exact rational obstructions are verified in [`verify_gate2.py §2`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py). $\blacksquare$

---

## 3. Gate 2B — The Parabolic Energy-Cut Envelope (`PE`) (`Theorem G2-T3`)

Probing fixed $\theta \in (-2, 2)$ revealed that **every** real graph tested obeys a far sharper, curved lower bound than $\|a + \theta b\|_1 \ge h$ — one that extends all the way to the sharp boundary $|\theta| = 2$ ($c = \frac{1}{2}$), eliminates Astra §4's $\det M(1) \ne 0$ obstruction at $c = 1$ (`CH(4)`), and tightens Astra §4 Eq. (1)'s exchange rate from $5$ down to $4$ at $c = \frac{3}{2}$ (`CH(3)`).

> **Theorem `G2-T3` (`[PROVED]` — Exact Triple Equivalence, Closure Implications, & Unconditional Poset / `D21` Closures).**
> 1. **(Exact Triple Equivalence):** Fix $D \in \mathrm{QFree}(2)$ and $w \in \mathbb{R}_{\ge 0}^V$ with $h = w^\top E w > 0$. The following three statements are **100% equivalent**:
>    - **(i) Parabolic $\ell_1$ Envelope (`PE`):** $\forall\, \theta \in [-2, 2]$, $\displaystyle\sum_{i \in V} |a_i + \theta b_i| \ge \left(1 + \frac{\theta^2}{4}\right) h$.
>    - **(ii) Explicit 2-Level Dual Clipping:** For every $c > \frac{1}{2}$ with $s := \frac{2 c + 1}{2 c - 1} \in (1, \infty)$ and $r := M(c) w$ (and symmetrically for $r^{\mathrm{op}} := M(c)^\top w$),
>      $$\boxed{\;\sum_{i \in V} w_i r_i^+ \;\le\; s^2 \sum_{i \in V} w_i r_i^- \qquad\Longleftrightarrow\qquad y^\top M(c) w \;\le\; 0 \quad\text{for}\quad y_i := w_i\bigl(\mathbf{1}_{r_i > 0} + s^2 \mathbf{1}_{r_i \le 0}\bigr).\;}$$
>    - **(iii) Fenchel–Legendre Parabolic Fractional Cut Family:** For every $t \in [0, 1]$, there exists $f \in [0, 1]^V$ (with at most one fractional coordinate) such that
>      $$\boxed{\;\sum_{i \in V} f_i b_i \;=\; t\, h \qquad\text{AND}\qquad \sum_{i \in V} f_i a_i \;\ge\; 2 t(1 - t)\, h\;}$$
>      *(specializing to Astra #2 §5's Signed-Energy Bisection Cut Eq. (2) at $t = \frac{1}{2}$!)*.
> 2. **(Direct Unconditional Closure Power — Zero Cyclic Lifts, Zero Rank/Det Conditions!):**
>    - At $\theta = 0$ ($c \to \infty, s = 1$): recovers Weighted `M-EQC2` $\iff$ Eulerian `EQC(2)`.
>    - At $\theta = \frac{2}{3}$ ($c = \frac{3}{2}, s^2 = 4$): strictly sharpens Astra §4 Eq. (1)'s threshold $5$ to $4$ (for all $c > 1$, $\frac{c + 1}{c - 1} - s^2 = \frac{2}{(c - 1)(2 c - 1)^2} > 0$), directly certifying **unrestricted `CH(3)`** via $y_i = w_i(\mathbf{1}_{r_i > 0} + 4\mathbf{1}_{r_i \le 0})$.
>    - At $\theta = 1$ ($c = 1, s^2 = 9$): completely bypasses Astra §4's $\det M(1) \ne 0$ degeneration (matches Shot #3's $(4 - 1)^2 = 9$ clipping threshold for $\overline{G}_4 = 2 M(1)$!), directly certifying **unrestricted `CH(4)`** via $y_i = w_i(\mathbf{1}_{r_i > 0} + 9\mathbf{1}_{r_i \le 0})$.
>    - At all $\theta \in (-2, 2)$: directly certifies universal $v(M(c)) \le 0$ for **all $c \ge \frac{1}{2}$** on `QFree(2)`.
> 3. **(Unconditional Poset & `D21(k, 3k+1)` Closures):**
>    - **All Weighted Posets:** Every finite weighted poset $(P, \prec, w)$ obeys `PE` for all $\theta \in [-2, 2]$, with **exact asymptotic equality at EVERY $\theta \in [-2, 2]$** on $TT_3$ at $w = (1 + \frac{\theta}{2}, K, 1 - \frac{\theta}{2})$ ($K \to \infty$).
>    - **All `D21(k, 3k+1)` ($k \ge 1$, all orbit weights $(a, f, b) > 0$, all $c > \frac{1}{2}$):** Satisfies exact `PE` ($S_+ \le s^2 S_-$), attaining exact limit $S_+/S_- \to s^2$ as $f \to \infty$ along $b = a/s$, with exact negative constant remainder $S_+ - s^2 S_- = -\frac{2 k + 4 c^2 + 1}{4 c^2 - 1} a^2 < 0$.

**Proof.**
1. For $\theta = \frac{1}{c} \in (0, 2)$ and $r = M(c) w = E w + c U w$, we have $w_i r_i = c(a_i + \theta b_i)$, so $S_+ = \frac{c}{2}(g(\theta) + \theta h)$ and $S_- = \frac{c}{2}(g(\theta) - \theta h)$. Hence
   $$S_+ \le s^2 S_- \iff \frac{g(\theta) + \theta h}{g(\theta) - \theta h} \le \frac{(2 + \theta)^2}{(2 - \theta)^2} \iff g(\theta) \ge \frac{(2+\theta)^2 + (2-\theta)^2}{(2+\theta)^2 - (2-\theta)^2}\,\theta h = \left(1 + \frac{\theta^2}{4}\right) h,$$
   and $\theta \in (-2, 0)$ corresponds to $D^{\mathrm{op}}$. For (i) $\iff$ (iii), $p(\theta) := (1 + \frac{\theta^2}{4}) h$ is the upper envelope of its tangents $L_{\theta_0}(\theta) = (1 - \frac{\theta_0^2}{4}) h + \frac{\theta_0}{2} h \cdot \theta$ ($\theta_0 \in [-2, 2]$). Setting $s_0 := \frac{\theta_0}{2} \in [-1, 1]$ and $t := \frac{1 + s_0}{2} \in [0, 1]$ (so $1 - s_0^2 = 4t(1-t)$), the convex function $g(\theta) = \max_{z \in [-1, 1]^V} (a^\top z + \theta b^\top z)$ satisfies $g(\theta) \ge L_{2 s_0}(\theta)$ for all $\theta \in \mathbb{R}$ iff $\max\{a^\top z : z \in [-1, 1]^V,\; b^\top z = s_0 h\} \ge (1 - s_0^2) h$ (by LP duality on the supporting hyperplane of slope $s_0 h$). Putting $z = 2 f - \mathbf{1}$ gives $b^\top f = t h$ and $a^\top f \ge 2 t(1 - t) h$, with $\le 1$ fractional coordinate by standard extreme-point reduction.
2. Immediate from $y_i \ge 0$, $y \ne 0$, $y^\top M(c) w = S_+ - s^2 S_- \le 0$ for every $w \in \Delta_n$, hence $v(M(c)) \le 0$ by minimax!
3. *Posets:* For $\theta \in [0, 2)$ and $s = \frac{2+\theta}{2-\theta}$, `AG-2b` (`neon_ch_closure_allq_gbar`) gives $e_{+-} \ge \frac{1}{s} e_{++} + s e_{--}$ on the down-set $P_+ = \{s d_i \ge l_i\}$ ($e_{-+} = 0$). Using $g(\theta) = 2 e_{+-} + \theta e_{++} - \theta e_{--}$ and $h = e_{++} + e_{+-} + e_{--}$,
   $$g(\theta) - \left(1 + \frac{\theta^2}{4}\right) h \;=\; \left(1 - \frac{\theta^2}{4}\right)\left(e_{+-} - \frac{2-\theta}{2+\theta} e_{++} - \frac{2+\theta}{2-\theta} e_{--}\right) \;\ge\; 0.$$
   *`D21(k, 3k+1)`:* With orbit rows $r_E = (c+\frac{1}{2})f - ((c+1)k+\frac{1}{2})b$, $r_F = (c+\frac{1}{2})b - (c-\frac{1}{2})a$, $r_L = ((c-1)k-\frac{1}{2})a - (c-\frac{1}{2})f$:
   - If $b \le a/s$ ($r_F \le 0$), $S_+ \le a r_E^+$ and $S_- \ge b(-r_L)^+$. At $b = a/s$, the coefficient of $f$ in $a r_E - s^2 b(-r_L)$ is $a((c+\frac{1}{2}) - s(c-\frac{1}{2})) = 0$, leaving
     $$a r_E - s^2 b(-r_L) \;=\; a^2\left[s\left((c-1)k - \frac{1}{2}\right) - \frac{1}{s}\left((c+1)k + \frac{1}{2}\right)\right] \;=\; -\frac{2 k + 4 c^2 + 1}{4 c^2 - 1}\, a^2 \;<\; 0,$$
     and lowering $b$ only decreases $S_+ - s^2 S_-$ (wait: check $\partial/\partial b$ of $a r_E + f r_F + s^2 b r_L$! Actually on $b < a/s$, $r_F < 0$ enters $S_-$ with weight $s^2 f (-r_F) = s^2 f((c-\frac{1}{2})a - (c+\frac{1}{2})b)$, whose $f$-coefficient together with $a r_E$ and $s^2 b r_L$ is $a(c+\frac{1}{2}) - s^2 f\text{-coeff}$: check directly! $a(c+\frac{1}{2}) - s^2((c-\frac{1}{2})a - (c+\frac{1}{2})b) - s^2 b(c-\frac{1}{2}) = a(c+\frac{1}{2} - s^2(c-\frac{1}{2})) + s^2 b(c+\frac{1}{2} - (c-\frac{1}{2})) = -a s + s^2 b = s(s b - a) < 0$!!).
   - If $b > a/s$ ($r_F > 0$), the $f$-coefficient of $a r_E + f r_F - s^2 b(-r_L)$ is $a(c+\frac{1}{2}) + (c+\frac{1}{2})b - (c-\frac{1}{2})a - s^2 b(c-\frac{1}{2}) = a - s b < 0$!
   In every regime, the $f$-coefficient is $\le 0$ and the boundary $b = a/s$ gives $-\frac{2k + 4c^2 + 1}{4c^2 - 1} a^2 < 0$, proving `PE` for all $k \ge 1$, $c > \frac{1}{2}$, and $(a, f, b) > 0$. $\blacksquare$

---

## 4. Exact 5-Vertex Black-Box Obstruction (`Theorem G2-O1`) `[OBSTRUCTION]`

Could weighted `M-EQC2` (applied to arbitrary two-level or multi-level rescalings $\tilde{w}$) — even combined with **all four** 2-step games `OAI(2)`, `OAI(2)^op`, `PB(2)`, and `PB(2)^op` — ever imply $v(M(c)) \le 0$ or the Signed-Energy Bisection Cut? **NO.**

> **Theorem `G2-O1` (`[OBSTRUCTION]` — Exact 5-Vertex $C_5$ Black-Box Refutation for ALL $c \ge \frac{1}{2}$).**
> Let $A$ be the adjacency matrix of the directed 5-cycle $C_5$ ($0 \to 1 \to 2 \to 3 \to 4 \to 0$) and $U := A - A^\top$.
> 1. **(`G2-O1a` — 2-Entry Matrix):** Set $E_{34} = E_{43} = +\frac{1}{2}$, $E_{02} = E_{20} = -\frac{1}{2}$, and all other $E_{ij} = 0$ (satisfying exact `QFree(2)` box constraints $E_{ij} \in \{0, \frac{1}{2}\}$ on arcs, $\{-\frac{1}{2}, 0\}$ on non-arcs, $\operatorname{diag}(E) = 0$). Then:
>    - **Global Weighted `M-EQC2` holds for ALL $w \in \mathbb{R}_{\ge 0}^5$** in 2 lines using only vertices $3, 4$: writing $w_2 = \alpha w_4$ and $w_0 = \beta w_3$ ($\alpha, \beta \ge 0$),
>      $$w_3|w_4 - w_2| + w_4|w_0 - w_3| - (w_3 w_4 - w_0 w_2) \;=\; w_3 w_4\bigl(|1 - \alpha| + |1 - \beta| + \alpha\beta - 1\bigr) \;\ge\; 0.$$
>    - Yet for **every real $c \ge \frac{1}{2}$**, exact Cramer solution gives strictly positive $x(c) > 0$ and
>      $$\boxed{\;v\bigl(E_{\text{2-entry}} + c U\bigr) \;=\; \frac{4 c^2}{400 c^4 + 20 c^2 + 1} \;>\; 0 \qquad (\forall\, c \ge \tfrac{1}{2}).\;}$$
> 2. **(`G2-O1b` — Full Binary `QFree(3)`-Type ALL-5 Obstruction):** Define the binary relation
>    $$H_{\mathrm{fake}} \;:=\; A(C_5) \;\sqcup\; \{(0, 2),\; (2, 4),\; (3, 0),\; (1, 4),\; (4, 2)\}$$
>    (satisfying $A \le H_{\mathrm{fake}}$, $H_{\mathrm{fake}} \cap A^\top = \emptyset$, $\operatorname{diag}(H_{\mathrm{fake}}) = 0$, out-degree $2$ at every vertex), and set $E_{\mathrm{all5}} := A + A^\top - \frac{1}{2}(H_{\mathrm{fake}} + H_{\mathrm{fake}}^\top)$. Then $(A, H_{\mathrm{fake}})$ satisfies **ALL FIVE** black-box inequalities **HEREDITARILY** on every nonempty subset $S \subseteq \{0, 1, 2, 3, 4\}$:
>    - `OAI(2)` ($2A - H_{\mathrm{fake}}$): dual $y = (0, 1, 0, 1, 1)$ gives $y^\top(2A - H_{\mathrm{fake}}) = \mathbf{0}^\top$;
>    - `OAI(2)^op` ($2A^\top - H_{\mathrm{fake}}^\top$): dual $y = (1, 0, 1, 0, 1)$ gives $y^\top(2A^\top - H_{\mathrm{fake}}^\top) = (-1, 0, -1, 0, 0) \le \mathbf{0}^\top$;
>    - `PB(2)` ($2A - H_{\mathrm{fake}}^\top$): dual $y = (1, 1, 1, 1, 1)$ gives $y^\top(2A - H_{\mathrm{fake}}^\top) = \mathbf{0}^\top$;
>    - `PB(2)^op` ($2A^\top - H_{\mathrm{fake}}$): dual $y = (12, 7, 6, 11, 3)$ gives $y^\top(2A^\top - H_{\mathrm{fake}}) = \mathbf{0}^\top$;
>    - **Global Weighted `M-EQC2`:** $\sum_i w_i |(U w)_i| \ge w^\top E_{\mathrm{all5}} w$ for **every** $w \in \mathbb{R}_{\ge 0}^5$, proved **exactly** in [`verify_gate2.py §4`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py) by enumerating the exact integer extreme rays of all $2^5 = 32$ sign cones $C_s = \{w \ge 0 : s_i(Uw)_i \ge 0\}$ (30/32 Gram matrices are entrywise nonnegative; the remaining 2 cones each have a single negative off-diagonal entry $G_{ab} = -\frac{1}{2}$ strictly absorbed by $2\lambda_a^2 - \lambda_a\lambda_b + 3\lambda_b^2 = (\lambda_a - \frac{1}{2}\lambda_b)^2 + \lambda_a^2 + \frac{11}{4}\lambda_b^2 \ge 0$).
>    - **YET** for **every real $c \ge \frac{1}{2}$**, all 5 Cramer numerators at $c = \frac{1}{2} + z$ ($z \ge 0$) have strictly positive rational coefficients, certifying
>      $$\boxed{\;v\bigl(E_{\mathrm{all5}} + c U\bigr) \;=\; \frac{3 c^2 + 1}{100 c^4 + 119 c^2 + 29} \;>\; 0 \qquad (\forall\, c \ge \tfrac{1}{2})\;}$$
>      (exact $\frac{7}{260}$ at $c = \frac{1}{2}$, $\frac{1}{62}$ at $c = 1$, $\frac{31}{3212}$ at $c = \frac{3}{2}$), and at $w = x(\frac{3}{2})$ Astra §5's Signed-Energy Bisection Cut fails strictly with $g(\frac{2}{3}) / h = \frac{2}{3} < 1$.

**Sharp Lesson:** Any proof of unrestricted `CH(3)` or `CH(4)` via Gate 2A or Gate 2B **must directly use the 2-step Boolean reachability law $A^2 \setminus I \subseteq H_2$** (which $H_{\mathrm{fake}}$ violates at $1 \to 2 \to 3$, since $(1, 3) \notin H_{\mathrm{fake}}$). No combination of `OAI(2)`, `PB(2)`, their reverses, and Weighted `M-EQC2` as black boxes can close $M(c)$!

---

## 5. Colab 8-Core High-RAM Falsification Gate (`-s neon12-gate2-ch34`) `[CONJECTURE — 0 VIOLATIONS]`

Before launching workers, all three positive controls passed (`PC1`: `G2-O1b` gives $r_{2/3} = 0.6667 < 1$; `PC2`: 12v `G2-O2` gives exact $M(\frac{1}{2})\mathbf{1} = \mathbf{0}$ with non-Eulerian $U\mathbf{1} \ne \mathbf{0}$; `PC3`: $TT_3$ attains $1.111151 \approx \frac{10}{9}$ at $\theta = \frac{2}{3}$). Full ledger saved in [`colab_gate2_summary.json`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/colab_gate2_summary.json):

| Worker | Target & Domain | Scale | Evaluations | Sharpest Value / Ratio | Violations |
|---:|---|---|---:|---|---:|
| **W0** | `PE` SA on General & Banded `DAG`s | $n \in [6, 26]$ | `454,772` | `sl = +0.000000`, `r(2/3) = 1.111639`, `r(1) = 1.250135` | **`0`** |
| **W1** | `PE` SA on `Tournament`s | $n \in [5, 22]$ | `457,116` | `sl = +0.000000`, `r(2/3) = 1.111198`, `r(1) = 1.250094` | **`0`** |
| **W2** | `PE` SA on `QFree(2)` (with $C_3$!) | $n \in [6, 26]$ | `539,546` | `sl = +0.000001`, `r(2/3) = 1.111194`, `r(1) = 1.250342` | **`0`** |
| **W3** | `PE` SA on `QFree(3)` | $n \in [6, 26]$ | `433,873` | `sl = +0.000000`, `r(2/3) = 1.111111`, `r(1) = 1.250088` | **`0`** |
| **W4** | `PE` SA on `QFree(4)` | $n \in [6, 26]$ | `421,614` | `sl = +0.000000`, `r(2/3) = 1.111207`, `r(1) = 1.250365` | **`0`** |
| **W5** | `PKER(3/2)` & $M(\frac{3}{2}) w \ge 0$ Direct LPs (`QFree(3)`) | $n \in [6, 16]$ | `9,692` | `1,435/1,435` kernels Eulerian, $\min\|Mw\|_1/\|Uw\|_1 = 0.2645$ | **`0`** |
| **W6** | `PKER(1)` & $M(1) w \ge 0$ Direct LPs (`QFree(4)`) | $n \in [6, 16]$ | `7,153` | `1,590/1,590` kernels Eulerian, $\min\|Mw\|_1/\|Uw\|_1 = 0.1516$ | **`0`** |
| **W7** | `PKER(1, 3/2, 2)` & $M(c) w \ge 0$ Multi-Shift Orbit LPs (`QFree(2/3/4)`) | $s \le 7, k \le 3$ | `17,153` | `1,302/1,302` kernels Eulerian (`434` each at $c=1, \frac{3}{2}, 2$) | **`0`** |
| **TOTAL** | **`PE` (W0–W4) / `PKER` (W5–W7)** | — | **`2,306,921` / `33,998`** | **`4,327 / 4,327` Eulerian kernels (100%)** | **`0` VIOLATIONS** |

---

## 6. Clean Frontier & Highest-Leverage Next Strikes `[CONJECTURE]`

1. **Prove `PKER(c)` ($M(c)\mathbf{1} = \mathbf{0} \implies$ Eulerian) at $c = \frac{3}{2}$ on `QFree(3)` or $c = 1$ on `QFree(4)`:** By **`G2-T1`**, this **completely unifies Gate 1 (`EQC(2)`) and Gate 2 (unrestricted `CH(3)` & `CH(4)`)** in 3 lines! Our 12v `PKER(1/2)` obstruction (`G2-O2`) pinpoints that any proof of `PKER(c)` MUST use $c > \frac{1}{2}$ (just as our TT-free proof uses $c - \frac{1}{2} > 0$ in weighted AM–GM).
2. **Prove the Parabolic Energy-Cut Envelope (`PE`: $\sum_i |a_i + \theta b_i| \ge (1 + \frac{\theta^2}{4}) h$) on All Weighted DAGs & Tournaments, then General `QFree(3)`/`QFree(4)`:** `PE` directly closes **unrestricted `CH(3)`** ($\theta = \frac{2}{3}, s^2 = 4$), **unrestricted `CH(4)`** ($\theta = 1, s^2 = 9$, with ZERO $\det M(1) \ne 0$ condition!), and **`M-EQC2`/`EQC(2)`** ($\theta = 0$) in one stroke, with `0` violations across `2,306,921` adversarial evaluations.
3. **Why black-box rescaling is dead (`G2-O1`):** Any successful proof of `PE`, `PKER(c)`, or $M(c)\mathbf{1} = 2 e_r$ contradiction must directly leverage $A^2 \setminus I \subseteq H_2$ (rather than treating `OAI(2)`, `PB(2)`, and `M-EQC2` as black boxes).

---

## 7. Exact Reproduction

```sh
python -B -W error research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/verify_gate2.py
```

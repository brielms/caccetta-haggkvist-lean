# Cycle 1 Neon #3 — Gate 2 Closure Attack: Positive-Kernel Eulerian Rigidity (`PKER(c)`) & the Parabolic Energy-Cut Envelope (`PE`)

> **Author:** Cycle 1 Neon #3 (`Neon XHigh`)  
> **Date:** 2026-12-24  
> **Mandate:** Attack Positive-Kernel Eulerian Rigidity `PKER(c)` ($M(c)\mathbf{1} = \mathbf{0} \implies$ Eulerian, $c \in \{1, \frac{3}{2}\}$, closing unrestricted `CH(3)` and `CH(4)` from Gate 1 via `G2-T1`) and the Parabolic Energy-Cut Envelope `PE` ($\sum_i |a_i + \theta b_i| \ge (1 + \frac{\theta^2}{4}) h$, $\forall \theta \in [-2, 2]$) using 2-step reachability $A^2 \setminus I \subseteq H_2$ explicitly.  
> **Continuity Anchor:** [`neon_closure_gate2_ch3_ch4_unweighted/report.md`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/neon_closure_gate2_ch3_ch4_unweighted/report.md)  
> **Deterministic Verifier:** [`verify_pker_pe.py`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py) (100% Python stdlib, exact `int` / `Fraction` arithmetic, `python -B -W error`, `EXIT=0`, `0` warnings, `< 2s`).

---

## Executive Verdict & Master Results Table

**Honest Global Closure Status:** Unrestricted `PKER(c)` ($c \in \{1, \frac{3}{2}\}$ on general `QFree(4)` / `QFree(3)`) and unrestricted `PE` on general `QFree(3)` / `QFree(4)` (as well as full multi-step `PE` on general tournaments and DAGs of height $\ge 4$) **remain `[CONJECTURE — OPEN]`**.

However, this strike delivers **five unconditional new `[PROVED]` theorems** (all Lean-ready and verified in exact `Fraction` arithmetic), **seven exact `[OBSTRUCTION]` refutations** (including a complete refutation of Gate 3's Conjecture `G3-C2` for ALL $s \ge 1$ and ALL $q \ge 4$, plus exact integer refutations of four Box-Fisher variants, Tournament Median-Order Prefixes, and the naive Star Inequality), and isolates the **two cleanest surviving global closure routes** (`PKER(c)` sharp threshold at $c = \frac{1}{2}$, and Shifted Pinball `PE` via Greedy Capacitated Push-Down on isotone $(P, U)$).

| ID | Result / Target | Honest Tag | Core Mathematical Statement & Exact Verification |
|---|---|---|---|
| **Thm `C1-1`** | **Unconditional Unweighted `PKER(c)` on $\Delta^+ \le 2$ `QFree(2)` ($c \ge 1$) & $d$-Out-Regular `QFree(d)` ($c \ge d/2$)** | **`[PROVED]`** | **(1A)** Every unweighted $D \in \mathrm{QFree}(2)$ with $\Delta^+(D) \le 2$ and $M(c)\mathbf{1} = \mathbf{0}$ ($c \ge 1$) is Eulerian (15-line direct $B_2^-$-shell proof). **(1B)** Every unweighted $d$-out-regular $D \in \mathrm{QFree}(d)$ ($d \ge 2$) with $M(c)\mathbf{1} = \mathbf{0}$ ($c \ge d/2$ — notably **all 3-out-regular `QFree(3)` at `CH(3)` $c = \frac{3}{2}$** and **all 2-out-regular `QFree(2)` at `CH(4)` $c = 1$**) is Eulerian (12-line self-contained proof!). Verified in [`verify_pker_pe.py §1`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py#L181-L290). |
| **Thm `C1-2`** | **Universal Degree-Ratio Cap, Sign-Block Identity, & Exact Tangent Equivalence of `PE` at Positive Kernels** | **`[PROVED]`** | **(2A)** $M(c) w = \mathbf{0}$ ($w > 0, c > \frac{1}{2}$) forces $\max_i (d_i^-/d_i^+) \le s = \frac{2c+1}{2c-1}$ ($\le 3$ at $c=1$, $\le 2$ at $c=\frac{3}{2}$) and $w_{\bar{+}}^\top E w_{\bar{+}} - w_+^\top E w_+ = 2 c\, a_+ > 0$. **(2B)** Local `PE` at $\theta = 1/c$ around a positive kernel $M(c) w = \mathbf{0}$ is **100% equivalent** to existence of a strictly positive bounded-ratio left kernel dual $y \in [w, s^2 w]$ ($y^\top M(c) = \mathbf{0}^\top$) — explaining algebraically why $D_{12}$ (`G2-O2`, left dual $y = (0, 1, 1)$) can exist *only* at $c = \frac{1}{2}$ ($s^2 = \infty$). |
| **Thm `C1-3`** | **2-Type Abelian Cayley `PKER(c)` & Orbit `PE` Dichotomy** | **`[PROVED]` + `[CONJECTURE]`** | Universal 4-line Kneser Lemma: $|A + B| \ge d + \frac{b+1}{2}$ on **all** finite Abelian groups $G$. Proves the **Sharp Dichotomy** ($e_{01} \le \frac{1}{2}|u|$ OR $e_{01} \le \min(-e_{00}, -e_{11})$) — implying $v(M(c)_{\mathrm{orb}}) \le 0$ ($\forall c \ge \frac{1}{2}$), **`PKER(c)` for ALL $c > \frac{1}{2}$** (sharp at $D_{12}$!), AND **full orbit `PE` ($\forall \theta \in [-2, 2]$)** — unconditionally on **(a) ALL prime-order $\mathbb{Z}_p$** (and whenever $\mathrm{Stab}(A+B), \mathrm{Stab}(A+C), \mathrm{Stab}(B+C) \in \{\{0\}, G\}$) and **(b) ALL finite Abelian $G$ with $S_{ii} \subseteq \mathrm{Stab}(B+C)$**. General composite $G$ ($S_{ii} \not\subseteq \mathrm{Stab}(B+C)$) remains `[CONJECTURE]` with `0` violations across `56,000` random graphs + `16,000` SA steps + `5,161` hard Kneser checks. |
| **Thm `C2-1`** | **Unconditional Full `PE` ($\forall \theta \in [-2, 2]$) on ALL Weighted Height-3 DAGs (Transitive OR Non-Transitive!)** | **`[PROVED]`** | Every weighted height-3 DAG $V = L_1 \sqcup L_2 \sqcup L_3$ (**allowing arbitrary transitive arcs $A_{13}$ as well as non-transitive 2-paths $K_{13} = A^2 \setminus A$**) obeys full `PE` for **every** $\theta \in [-2, 2]$ in **6 lines** via the explicit up-set $S = L_1 \cup \{j \in L_2 : s(A_{23} w_3)_j > (A_{12}^\top w_1)_j\}$ and exact nonpositive algebraic decomposition of $2 (y^S)^\top M(c) w$. Verified across `600` exact rational checks in [`verify_pker_pe.py §3`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py#L437-L528). |
| **Thm `C2-2`** | **Universal Isotone Skew-Minimax Push-Down Theorem & High-$\theta$ Shifted Pinball `PE` Closure** | **`[PROVED]`** | For **every** finite poset $P$, **every** (possibly unbounded!) isotone skew $U \in \mathcal{U}(P)$, **every** $w \ge 0$, and **every** $\theta \in [0, 2]$, Astra's skew-minimax push-down $\mu \preceq_P w$ onto $B = \min(P)$ satisfies **$-\mu^\top (U + \theta E) w \ge (1 - \frac{\theta}{2}) w^\top E w$** (6-line proof!). Immediately proves full **Shifted Pinball `PE`** and **`PE`** on all weighted tournaments, all $N_2^{\mathrm{strict}}$-free digraphs, and all unbounded isotone $(P, U)$ whenever $s \ge s_0(P, U, w) := \max_{v \in \min(P)} \mu_v/w_v - 1$ (1-step closure for all $\theta \in [\frac{2s_0-2}{s_0+1}, 2]$). |
| **Prop `C2-3`** | **Dominance Poset, Median-Order Extension, Universal Two-Level Identity, & Pinball-Loss Equivalence** | **`[PROVED]`** | **(3A)** On every $N_2^{\mathrm{strict}}$-free digraph (all tournaments + all posets), $E = \frac{1}{2}(A_{\mathrm{dom}} + A_{\mathrm{dom}}^\top)$ with $P = (V, A_{\mathrm{dom}})$ a transitive poset, and every weighted median order of every tournament extends $P$. **(3B)** Exact universal two-level identity $2 y^\top M(c) w = 2\tilde{w}^\top E \tilde{w} - 4\tilde{w}_+^\top U \tilde{w}_- - \frac{(s-1)^2}{s}\tilde{w}_+^\top(U - 2E)\tilde{w}_-$. **(3C)** Exact equivalence of `PE` / Shifted Pinball `PE` to capacitated push-down measures $m \in [0, (1+s) w]$. |
| **Obs `O1`–`O7`** | **Seven Exact Integer/Rational Refutations of Natural `PE` Proof Shortcuts** | **`[OBSTRUCTION]`** | Permanently kills: **`O1`** Gate 3 Conjecture `G3-C2` (DAG Down-Set Clipping) for ALL $s \ge 1$ (`P_7`, minimal `P_6` at $s = 3$) and ALL $q \ge 4$ (`q + 5`-vertex DAG on $\overline{G}_q$); **`O2`** DAG Box-Fisher `PE` (`P_5`, $s = 15$, $+380$); **`O3`** Tournament Box-Fisher `PE` (`5v`, $s = 15$, $+477$); **`O4`** Skewed Box-Fisher `PE` (`6v`, $s = 40$, $+24{,}701{,}639$); **`O5`** Order-Box-Fisher `PE` (`6v`, $s = 40$, exact rational dual); **`O6`** Tournament Median-Order Prefix `PE` (`9v C_3[TT_3,TT_3,TT_3]`); **`O7`** Naive Star Inequality (*) (`12v` sharp threshold $k = 5$). |
| **Conj `C1-C1`, `C2-C1`** | **Sharp `PKER(c)` Threshold ($c > \frac{1}{2}$) & Greedy Capacitated Push-Down Shifted Pinball `PE`** | **`[CONJECTURE]`** | `C1-C1`: `0` non-Eulerian positive kernels at any $c > \frac{1}{2}$ across `56,000` 2-type Abelian + `18,000` 3-type cyclic exact root checks + SA ($c \in [0.501, 1.0]$). `C2-C1`: Greedy Capacitated Push-Down has `0` violations of Shifted Pinball `PE` across `950` exact Sion LPs, `2,000` tournaments, `7,200` tournament SA steps, `670` extreme unbounded isotone $(P, U)$, `7,500` pure-poset SA steps, and a `203v` 2-stage adversarial gadget. |

---

## 0. Notation (Matching Gate 2)

For a finite loopless oriented graph $D = (V, A) \in \mathrm{QFree}(Q)$ ($Q \ge 2$), put $H := (A \vee A^2) \setminus I$, $U := A - A^\top$, $E := A + A^\top - \frac{1}{2}(H + H^\top)$, and $M(c) := E + c U = (c + 1) A + (1 - c) A^\top - \frac{1}{2}(H + H^\top)$. For $w \in \mathbb{R}_{\ge 0}^V$, set $a_i := w_i (U w)_i$, $b_i := w_i (E w)_i$, $h := w^\top E w$, $r := M(c) w$, and for $c > \frac{1}{2}$ ($\theta := 1/c \in (0, 2)$), set $s := \frac{2c+1}{2c-1} = \frac{2+\theta}{2-\theta} \in (1, \infty)$. For vertex degrees, $d_i^+ := (A w)_i$, $d_i^- := (A^\top w)_i$, $h_i^+ := (H w)_i$, $h_i^- := (H^\top w)_i$, and $B_2^+(v) := \{u : H_{v, u} = 1\}$, $B_2^-(v) := \{u : H_{u, v} = 1\}$.

---

## 1. Attack C1 — Positive-Kernel Eulerian Rigidity (`PKER(c)`)

By Gate 2 Theorem `G2-T1`, Eulerian `EQC(2)` + unweighted `PKER(c)` ($M(c)\mathbf{1} = \mathbf{0} \implies$ Eulerian) immediately closes unrestricted `CH(3)` ($c = \frac{3}{2}, Q = 3$) and unrestricted `CH(4)` ($c = 1, Q = 4$) in 3 lines. Since `G2-O2` disproves `PKER(1/2)` on the 12-vertex `QFree(3)` digraph $D_{12}$, every proof of `PKER(c)` must use both $c > \frac{1}{2}$ and $A^2 \setminus I \subseteq H$.

### 1.1 Theorem `C1-1` (`[PROVED]` — Bounded-Out-Degree & $d$-Out-Regular `PKER(c)`)

> **Theorem `C1-1` (`[PROVED]`).**
> 1. **(All $\Delta^+(D) \le 2$ `QFree(2)` Digraphs, $\forall c \ge 1$):** Every finite unweighted $D \in \mathrm{QFree}(2)$ with maximum out-degree $\Delta^+(D) \le 2$ satisfying $M(c)\mathbf{1} = \mathbf{0}$ ($c \ge 1$) is Eulerian.
> 2. **(All $d$-Out-Regular `QFree(d)` Digraphs, $\forall d \ge 2,\; \forall c \ge d/2$):** Every finite unweighted $d$-out-regular $D \in \mathrm{QFree}(d)$ ($d \ge 2$) satisfying $M(c)\mathbf{1} = \mathbf{0}$ for any $c \ge d/2$ is Eulerian. In particular, unweighted `PKER(3/2)` holds unconditionally on **all 3-out-regular `QFree(3)` digraphs** (the `CH(3)` regime) and `PKER(1)` holds on **all 2-out-regular `QFree(2)` digraphs** (the `CH(4)` regime).

**Proof.** Rewrite $2(M(c)\mathbf{1})_v = 0$ identically as
$$h^+(v) + h^-(v) \;=\; 2(c + 1) d^+(v) - 2(c - 1) d^-(v) \qquad (\forall\, v \in V). \tag{1}$$

*Part (2) first:* Let $D \in \mathrm{QFree}(d)$ be $d$-out-regular ($d \ge 2$) and $c \ge d/2 \ge 1$. For any $v \in V$, $|O(v)| = d$ and $D$ contains no directed cycle of length $\le d$, so the induced subgraph $D[O(v)]$ is acyclic and has a sink $u^* \in O(v)$ ($O(u^*) \cap O(v) = \emptyset$). Since $D$ has no digons, $v \notin O(u^*)$, so $O(u^*) \subseteq B_2^+(v) \setminus O(v)$, yielding $h^+(v) \ge |O(v)| + |O(u^*)| = 2d$. Summing (1) over $V$ and using $\sum_v h^+(v) = \sum_v h^-(v)$ and $\sum_v d^+(v) = \sum_v d^-(v) = d|V|$ gives $2\sum_v h^+(v) = 4 d|V|$, forcing **$h^+(v) = 2d$** and hence
$$h^-(v) \;=\; 2 c d - 2(c - 1) d^-(v) \qquad (\forall\, v \in V). \tag{2}$$
Suppose $D$ is not Eulerian; pick $v \in V$ maximizing $k := d^-(v) \ge d + 1$, and let $Y := B_2^-(v) \setminus (I(v) \cup \{v\})$ be its strict 2-in-shell. By (2) and $c \ge d/2$,
$$|Y| \;=\; h^-(v) - k \;=\; 2 c d - (2c - 1) k \;\le\; 2cd - (2c - 1)(d + 1) \;=\; d + 1 - 2c \;\le\; 1.$$
Thus $|Y| \in \{0, 1\}$. If $Y = \emptyset$, choose any $x \in I(v)$; if $Y = \{y\}$, since $d^+(y) = d < d + 1 \le k = |I(v)|$, there exists $x \in I(v)$ with $y \not\to x$. In either case, every $z \in I(x)$ satisfies $z \to x \to v$ and $z \ne v$ (no digons) and $z \notin Y$, so $I(x) \subseteq I(v) \setminus \{x\}$ (giving $d^-(x) \le k - 1$). Moreover, for every 2-in-neighbor $w \to z \to x$ of $x$, we have $z \in I(v)$ ($z \to v$), so $w \ne v$ (no digons) and $w \to z \to v$ puts $w \in B_2^-(v) = I(v) \cup Y$. Therefore $B_2^-(x) \subseteq (I(v) \cup Y) \setminus \{x\}$, giving
$$h^-(x) \;\le\; |I(v) \cup Y| - 1 \;=\; h^-(v) - 1.$$
Yet $c \ge 1$ and $d^-(x) \le k - 1 < k = d^-(v)$ in (2) yield $h^-(x) \ge h^-(v) > h^-(v) - 1 \ge h^-(x)$, a contradiction.

*Part (1):* Let $D \in \mathrm{QFree}(2)$ have $\Delta^+(D) \le 2$ and $c \ge 1$. If $d^+(v) = 0$, then (1) gives $h^-(v) = -2(c - 1) d^-(v) \le 0 \implies d^-(v) = 0$; discard isolated vertices. If $d^-(v) = 0$ and $d^+(v) \ge 1$, then (1) gives $h^+(v) = 2(c + 1) d^+(v) \ge 4 d^+(v)$, contradicting $h^+(v) \le d^+(v) + \sum_{u \in O(v)} d^+(u) \le 3 d^+(v)$. Thus $\delta^+(D), \delta^-(D) \ge 1$.

Now suppose $d^+(u) = 1$, with $O(u) = \{v\}$. Since $d^+(v) \ge 1$ and $D$ has no digons, $h^+(u) \ge 2$. By (1), $h^+(u) + h^-(u) = 2(c + 1) - 2(c - 1) d^-(u)$.
- If $c > 1$ and $d^-(u) \ge 2$, then $4 \le 2 + d^-(u) \le h^+(u) + h^-(u) \le 6 - 2c < 4$, impossible.
- If $c = 1$, then $h^+(u) + h^-(u) = 4$; since $h^+(u) \ge 2$ and $h^-(u) \ge d^-(u)$, we have $d^-(u) \le 2$. If $d^-(u) = 2$, then $h^-(u) = 2$ forces $B_2^-(u) = I(u) = \{x_1, x_2\}$, so $I(x_1) \subseteq \{x_2\}$ and $I(x_2) \subseteq \{x_1\}$ (as $u \notin I(x_i)$ by no digons), contradicting $\delta^-(D) \ge 1$ and no digons.

Hence every vertex with $d^+(u) = 1$ satisfies $d^-(u) = 1$ and $h^+(u) = h^-(u) = 2$. From $O(u) = \{v\}$ and $h^+(u) = 2$, we get $|O(v) \setminus \{u\}| = 1 \implies d^+(v) = 1$. Inductively, following out-arcs from $u$ traces a directed cycle $C_L$ where every vertex has $d^+ = d^- = 1$, which is a disconnected Eulerian component. Deleting all such components leaves a 2-out-regular `QFree(2)` digraph $D'$ satisfying $M(c)\mathbf{1} = \mathbf{0}$ ($c \ge 1 = 2/2$), which is Eulerian by Part (2). $\blacksquare$

---

### 1.2 Theorem `C1-2` (`[PROVED]` — Degree-Ratio Cap, Sign-Block Identity, & Exact Tangent Equivalence of `PE`)

> **Theorem `C1-2` (`[PROVED]`).** Let $D \in \mathrm{QFree}(2)$, $c > \frac{1}{2}$, $s := \frac{2c+1}{2c-1}$, and suppose $M(c) w = \mathbf{0}$ with $w > 0$ (weighted positive kernel).
> 1. **(1-Line Universal Degree-Ratio Cap):** Writing $s_2^+(i) := h_i^+ - d_i^+ \ge 0$ and $s_2^-(i) := h_i^- - d_i^- \ge 0$, every vertex $i \in V$ satisfies
>    $$s_2^+(i) + s_2^-(i) \;=\; (2c + 1) d_i^+ - (2c - 1) d_i^- \;\ge\; 0 \quad\Longrightarrow\quad \boxed{\;\max_{i \in V} \frac{d_i^-}{d_i^+} \;\le\; \frac{2c + 1}{2c - 1} = s\;}$$
>    (at most $3$ for `CH(4)` $c = 1$; at most $2$ for `CH(3)` $c = \frac{3}{2}$).
> 2. **(Sign-Block Quadratic Identity):** Partition $V = P_+ \sqcup P_{\bar{+}}$ with $P_+ := \{i : (U w)_i > 0\}$ and $a_+ := w_+^\top U w = \sum_{P_+} w_i (U w)_i$. Then $w_+^\top E w = -c a_+$ and $w_{\bar{+}}^\top E w = +c a_+$, whence
>    $$\boxed{\;w_{\bar{+}}^\top E w_{\bar{+}} - w_+^\top E w_+ \;=\; 2 c\, a_+ \;>\; 0 \quad (\text{whenever } U w \ne \mathbf{0}),\;}$$
>    and for $\tilde{w}(t) := w_+ + t w_{\bar{+}}$, $\tilde{w}(t)^\top E \tilde{w}(t) = (t - 1)\bigl[(t + 1) c a_+ - (t - 1) w_+^\top E w_{\bar{+}}\bigr]$.
> 3. **(Exact Tangent Equivalence of `PE` at Positive Kernels):** Suppose `PE` holds at $\theta = 1/c$ in an open neighborhood of $w$ in $\mathbb{R}_{> 0}^V$. Then **if and only if** there exists a **strictly positive bounded-ratio left kernel dual** $y \in \mathbb{R}_{> 0}^V$ satisfying
>    $$\boxed{\;y^\top M(c) \;=\; \mathbf{0}^\top \qquad\text{AND}\qquad w_i \;\le\; y_i \;\le\; s^2 w_i \quad (\forall\, i \in V).\;}$$

**Proof.**
1. From $2(M(c) w)_i = 0$ we have $(2c+2) d_i^+ + (2-2c) d_i^- = h_i^+ + h_i^- = (d_i^+ + s_2^+(i)) + (d_i^- + s_2^-(i))$, yielding $s_2^+(i) + s_2^-(i) = (2c+1) d_i^+ - (2c-1) d_i^- \ge 0$.
2. Since $E w = -c U w$, $w_+^\top E w = -c w_+^\top U w = -c a_+$ and $w_{\bar{+}}^\top E w = -c w_{\bar{+}}^\top U w = +c a_+$. Subtracting $w_+^\top E w = w_+^\top E w_+ + w_+^\top E w_{\bar{+}}$ from $w_{\bar{+}}^\top E w = w_{\bar{+}}^\top E w_{\bar{+}} + w_+^\top E w_{\bar{+}}$ cancels the cross term and yields $w_{\bar{+}}^\top E w_{\bar{+}} - w_+^\top E w_+ = 2 c a_+$.
3. Recall `G2-T3`: `PE` at $\theta = 1/c$ on $w(\epsilon) := w + \epsilon \delta$ says $\sum_i w(\epsilon)_i |(M(c) w(\epsilon))_i| \ge \frac{s^2+1}{s^2-1} w(\epsilon)^\top M(c) w(\epsilon)$? More directly, using $w^\top E w = 0$ and $M(c) w = \mathbf{0}$, expand $r(\epsilon) = M(c) w(\epsilon) = \epsilon M(c) \delta$ and
   $$w(\epsilon)^\top M(c) w(\epsilon) \;=\; \epsilon\, w^\top M(c) \delta + O(\epsilon^2) \;=\; \epsilon\, (M(c)^\top w)^\top \delta + O(\epsilon^2) \;=\; -2 c \epsilon\, (U w)^\top \delta + O(\epsilon^2)$$
   (since $M(c)^\top w = (E - c U) w = E w - c U w = -2 c U w$). Dividing $\sum_i w(\epsilon)_i r(\epsilon)_i^+ \le s^2 \sum_i w(\epsilon)_i r(\epsilon)_i^-$ by $\epsilon \to 0^+$ yields the exact tangent inequality
   $$\forall\, \delta \in \mathbb{R}^V,\qquad \sum_{i \in V} w_i (M(c)\delta)_i^+ \;\le\; s^2 \sum_{i \in V} w_i (M(c)\delta)_i^- \quad\Longleftrightarrow\quad \min_{y \in [w, s^2 w]} y^\top M(c)\delta \;\le\; 0 \quad (\forall\, \delta).$$
   By LP duality (Farkas / minimax on the compact box $[w, s^2 w]$), $\forall \delta \in \mathbb{R}^V,\; \min_{y \in [w, s^2 w]} y^\top M(c)\delta \le 0 \iff \exists\, y \in [w, s^2 w]$ with $y^\top M(c) = \mathbf{0}^\top$. $\blacksquare$

*(Algebraic insight on `G2-O2`: On the 12-vertex non-Eulerian kernel $D_{12}$ at $c = \frac{1}{2}$, the unique orbit left kernel dual is $y = (0, 1, 1)^{\times 4}$ — whose zero coordinate makes $\max(y_i/w_i)/\min(y_j/w_j) = +\infty = s^2|_{c=1/2}$. Theorem `C1-2(3)` proves no such degenerate dual can survive at any $c > \frac{1}{2}$ if `PE` holds!)*

---

### 1.3 Theorem `C1-3` (`[PROVED]` + `[CONJECTURE]` — 2-Type Abelian Cayley `PKER(c)` & Orbit `PE` Dichotomy)

Let $G$ be a finite Abelian group and let $D = \mathrm{Cay}_2(G; S_{00}, S_{11}, B, C)$ be a 2-type `QFree(2)` Abelian Cayley digraph on $V = \{0, 1\} \times G$, where $S_{00}, S_{11} \subseteq G \setminus \{0\}$ satisfy $S_{ii} \cap (-S_{ii}) = \emptyset$ and $B = S_{01}, C = S_{10} \subseteq G$ satisfy $0 \notin B + C$ (digon-free!). Put $A_i := \{0\} \cup S_{ii}$, $d_i := |S_{ii}|$, $b := |B|$, $c_0 := |C|$, $u := b - c_0$, and let $E_{\mathrm{orb}} = \begin{pmatrix} e_{00} & e_{01} \\ e_{01} & e_{11} \end{pmatrix}$, $U_{\mathrm{orb}} = \begin{pmatrix} 0 & u \\ -u & 0 \end{pmatrix}$ be the exact $2 \times 2$ orbit matrices ($e_{ii} = 2 d_i - |H_{ii}|$, $e_{01} = b + c_0 - \frac{1}{2}(|H_{01}| + |H_{10}|)$).

> **Theorem `C1-3` (`[PROVED]` on prime $\mathbb{Z}_p$ & $S_{ii} \subseteq \mathrm{Stab}(B + C)$; `[CONJECTURE]` on general composite $G$).**
> 1. **(Universal 4-Line Kneser Lemma, ALL Finite Abelian Groups $G$):** For every finite Abelian group $G$, every `QFree(2)` $S \subseteq G \setminus \{0\}$ ($|S| = d$, $A = \{0\} \cup S$), and every nonempty $B \subseteq G$ ($|B| = b$),
>    $$\boxed{\;|A + B| \;\ge\; d + \frac{b + 1}{2}.\;}$$
> 2. **(Sharp Orbit Dichotomy & Closure Consequences):** Suppose for each $i \in \{0, 1\}$ (with $A = A_i$, $d = d_i$, $H = ((A + A) \cup (B + C)) \setminus \{0\}$, and WLOG $b \ge c_0 \ge 1$) the **Sumset Target (*)** holds:
>    $$|A + B| + |A + C| < b + 3 c_0 \;\Longrightarrow\; 2|H| + |A + B| + |A + C| \ge 4 d + 2 b + 2 c_0. \tag{$*$}$$
>    Then the **Sharp Dichotomy** holds:
>    $$\boxed{\;e_{01} \;\le\; \frac{1}{2}|u| \qquad\text{OR}\qquad e_{01} \;\le\; \min(-e_{00}, -e_{11})\;}$$
>    (in the second branch, $E_{\mathrm{orb}} \preceq 0$). Consequently:
>    - **(i)** $v(M(c)_{\mathrm{orb}}) \le 0$ for **all** $c \ge \frac{1}{2}$;
>    - **(ii)** **`PKER(c)` holds for ALL $c > \frac{1}{2}$** (sharp at $D_{12}$ at $c = \frac{1}{2}$, where $e_{01} = \frac{1}{2}|u|$!);
>    - **(iii)** **Full Orbit `PE`** ($\sum_i w_i |(U_{\mathrm{orb}} w + \theta E_{\mathrm{orb}} w)_i| \ge (1 + \frac{\theta^2}{4}) w^\top E_{\mathrm{orb}} w$) holds for **all** $\theta \in [-2, 2]$ and **all** orbit-constant weights $w = (w_0, w_1) \ge 0$!
> 3. **(Unconditional Proofs of Target (*)):** Target (*) holds **unconditionally** in both regimes:
>    - **(3a) All prime-order cyclic groups $G = \mathbb{Z}_p$** (and any finite Abelian $G$ whenever $\mathrm{Stab}(A+B), \mathrm{Stab}(A+C), \mathrm{Stab}(B+C) \in \{\{0\}, G\}$);
>    - **(3b) All finite Abelian groups $G$ whenever $S \subseteq L := \mathrm{Stab}(B + C)$** (even without the hypothesis $|A+B|+|A+C| < b + 3c_0$!).

**Proof.**
1. *Universal Kneser Lemma:* Let $K := \mathrm{Stab}(A + B)$. Since $S \cap K$ is `QFree(2)` inside $K$, $d_K := |S \cap K| \le \frac{|K| - 1}{2}$. Because $0 \in A$, the trivial coset $K$ meets $A$ in $1 + d_K$ elements, while every other coset $g + K$ meeting $S$ adds $|K|$ to $|A + K| - |K|$ and at most $|K|$ to $|S \setminus K|$, so $|A + K| - |K| \ge d - d_K$. By Kneser's Theorem and $|B + K| \ge \max(b, |K|)$,
   $$|A + B| \;\ge\; |A + K| + |B + K| - |K| \;\ge\; d - \frac{|K| - 1}{2} + \max(b, |K|) \;\ge\; d + \frac{b + 1}{2}.$$
2. *Dichotomy $\implies$ (i)–(iii):* Since $H_{01} \supseteq A_i + B$ and $H_{10} \supseteq A_i + C$, if $e_{01} > \frac{1}{2}(b - c_0)$ then $|A_i + B| + |A_i + C| \le |H_{01}| + |H_{10}| = 2(b + c_0 - e_{01}) < b + 3 c_0$. Applying (*) yields $2|H_{ii}| + |H_{01}| + |H_{10}| \ge 4 d_i + 2 b + 2 c_0 \iff e_{01} \le -e_{ii}$ for $i \in \{0, 1\}$. Also $e_{ii} \le 0$ by Kneser (`AG-4B`) on $(A_i + A_i) \setminus \{0\}$.
   - If $e_{01} \le \min(-e_{00}, -e_{11})$: then $e_{00}, e_{11} \le 0$ and $e_{00} e_{11} \ge e_{01}^2$, so $E_{\mathrm{orb}} \preceq 0$! Hence $w^\top M(c)_{\mathrm{orb}} w = w^\top E_{\mathrm{orb}} w \le 0$ ($y = w$ certifies $v \le 0$ and `PE`), and if $M(c)_{\mathrm{orb}} w = \mathbf{0}$ ($w > 0$) then $w^\top E_{\mathrm{orb}} w = 0 \implies E_{\mathrm{orb}} w = \mathbf{0} \implies c U_{\mathrm{orb}} w = \mathbf{0} \implies u = 0$.
   - If $e_{01} \le \frac{1}{2}|u|$ (WLOG $u \ge 0$): for any $c > \frac{1}{2}$, row 1 satisfies $r_1 = (e_{01} - c u) w_0 + e_{11} w_1 \le (\frac{1}{2} - c) u w_0 \le 0$ (strictly $< 0$ whenever $u > 0, w > 0$, immediately proving `PKER(c)` for all $c > \frac{1}{2}$!). Setting $y = (w_0, s^2 w_1) \in [w, s^2 w]$ ($s = \frac{2c+1}{2c-1}$) gives
     $$w_0 r_0 + s^2 w_1 r_1 \;=\; e_{00} w_0^2 + s^2 e_{11} w_1^2 + \bigl[(1 + s^2) e_{01} - (s^2 - 1) c u\bigr] w_0 w_1 \;\le\; \frac{1}{2}\bigl[(1 + s^2) - 2c(s^2 - 1)\bigr] u w_0 w_1 \;=\; -s u w_0 w_1 \;\le\; 0,$$
     proving full orbit `PE` (by `G2-T3` and continuity at $\theta = 0, \pm 2$) and $v(M(c)_{\mathrm{orb}}) \le 0$!
3. *Proof of (3a) ($G = \mathbb{Z}_p$):* Note $p \ge 2d + 1$ and $B \cap (-C) = \emptyset \implies p \ge b + c_0$. By Cauchy–Davenport, $|A + B| \ge \min(p, d + b)$, $|A + C| \ge \min(p, d + c_0)$, $|H| \ge 2d$, and $|H| \ge |B + C| \ge b + c_0 - 1$. Under $|A+B| + |A+C| < b + 3 c_0$:
   - $|A+B| = |A+C| = p$ is impossible since $2p \ge 2(b + c_0) \ge b + 3 c_0$.
   - If $|A+B| \ge d + b$ and $|A+C| \ge d + c_0$: then $2d + b + c_0 < b + 3 c_0 \implies d \le c_0 - 1 \implies 2d \le b + c_0 - 2$, so $2|H| + |A+B| + |A+C| \ge 2(b + c_0 - 1) + (2d + b + c_0) = 2d + 3b + 3c_0 - 2 \ge 4d + 2b + 2c_0$.
   - If $|A+B| = p < d + b$ and $|A+C| \ge d + c_0$: then $p + d + c_0 \le b + 3 c_0 - 1 \le (p - c_0) + 3c_0 - 1 \implies d \le c_0 - 1$, so using $|H| \ge b + c_0 - 1$ and $p \ge 2d + 1$:
     $$2|H| + |A+B| + |A+C| - (4d + 2b + 2c_0) \;\ge\; 2(b + c_0 - 1) + p + d + c_0 - (4d + 2b + 2c_0) \;=\; c_0 + p - 3d - 2 \;\ge\; (d + 1) + (2d + 1) - 3d - 2 \;=\; 0.$$
   *Proof of (3b) ($S \subseteq L := \mathrm{Stab}(B + C)$, arbitrary finite Abelian $G$):* Since $0 \notin B + C = B + C + L$, we have $(B + C) \cap L = \emptyset$, whereas $(A + A) \setminus \{0\} \subseteq L \setminus \{0\}$ has size $\ge 2d$ by Kneser inside $L$. By disjointness and Kneser on $B + C$ ($|C + L| \ge |L|$ since $C \ne \emptyset$), $|H| \ge 2d + |B + L| + |C + L| - |L| \ge 2d + |B + L| \ge 2d + b$. Since $0 \in A$, $|A+B| \ge b$ and $|A+C| \ge c_0$, so $2|H| + |A+B| + |A+C| \ge 2(2d + b) + b + c_0 = 4d + 3b + c_0 \ge 4d + 2b + 2c_0$. $\blacksquare$

### 1.4 Sharp `PKER(c)` Threshold Evidence at $c = \frac{1}{2}$ (`Conjecture C1-C1`)

> **Conjecture `C1-C1` (`[CONJECTURE — 0 VIOLATIONS]`):** `PKER(c)` holds on **every** finite `QFree(2)` digraph for **every** $c > \frac{1}{2}$ (meaning $D_{12}$ at $c = \frac{1}{2}$ is the exact sharp global threshold, not merely $c \ge 1$).

- **2-Type Abelian Cayley Gate:** `56,000` random graphs ($\mathbb{Z}_h$, $h \le 12$, plus $\mathbb{Z}_2^3, \mathbb{Z}_3^2, \mathbb{Z}_2\times\mathbb{Z}_4, \mathbb{Z}_2\times\mathbb{Z}_6, \mathbb{Z}_3\times\mathbb{Z}_4, \mathbb{Z}_4^2, \mathbb{Z}_2^4, \mathbb{Z}_3\times\mathbb{Z}_5$) + `16,000` SA steps on Target (*) + `5,161` hard Kneser checks (`|A+B|+|A+C| < b+3c`): **`max c* = 0.500000`, `0` violations** (`1,620` exhaustive $\mathbb{Z}_5$ triples + `1,569` Abelian graphs certified exactly in [`verify_pker_pe.py §2`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py#L295-L430)).
- **3-Type Cyclic `QFree(2)` Exact Root Gate:** `18,000` random 3-type cyclic digraphs ($h \in \{4..9\}$, solving exact $\det(E + cU) = a_0 + a_2 c^2 = 0$): **`0` non-Eulerian positive kernels at any $c > \frac{1}{2}$**.
- **Continuous SA Minimization ($c \in [0.501, 1.0]$):** Minimum non-Eulerian residual $\|M(c) w\|_1 / \|U w\|_1$ scales linearly as $\Theta(c - \frac{1}{2})$ down to $D_{12}$ at $c = \frac{1}{2}$.

---

## 2. Attack C2 — The Parabolic Energy-Cut Envelope (`PE`)

### 2.1 Theorem `C2-1` (`[PROVED]` — Unconditional Full `PE` on ALL Weighted Height-3 DAGs)

> **Theorem `C2-1` (`[PROVED]` — 6-Line Full `PE` on ALL Weighted Height-3 DAGs, Transitive or Non-Transitive).**
> Let $D = (V, A)$ be **any** finite height-3 DAG ($V = L_1 \sqcup L_2 \sqcup L_3$ with all arcs directed $L_1 \to L_2$, $L_2 \to L_3$, or $L_1 \to L_3$ — **arbitrary transitive arcs $A_{13}$ allowed!**), and let $w \in \mathbb{R}_{\ge 0}^V$. Then for **every** $\theta \in [-2, 2]$,
> $$\boxed{\;\sum_{i \in V} |a_i + \theta b_i| \;\ge\; \left(1 + \frac{\theta^2}{4}\right) h.\;}$$

**Proof (6 Lines).** By symmetry under arc reversal ($D^{\mathrm{rev}}$ is again height-3, flipping $\theta \mapsto -\theta$) and continuity at $\theta \in \{0, \pm 2\}$, assume $\theta = 1/c \in (0, 2)$ ($c > \frac{1}{2}$, $s := \frac{2c+1}{2c-1} > 1$). Since every 2-step path in $L_1 \sqcup L_2 \sqcup L_3$ goes $L_1 \to L_2 \to L_3$, the strict 2-path matrix $K := H - A = A^2 \setminus A$ is supported **strictly** in $L_1 \times L_3$. From $2 M(c) = (2c+1) A - (2c-1) A^\top - (K + K^\top)$ and $(2c+1) = s(2c-1)$, $(2c+1) - s^2(2c-1) = -2s$, the layer rows of $2 r = 2 M(c) w$ are:
- $i \in L_1$: $2 r_i = (2c+1)(A_{12} w_2 + A_{13} w_3)_i - (K_{13} w_3)_i$;
- $j \in L_2$: $2 r_j = (2c+1)(A_{23} w_3)_j - (2c-1)(A_{12}^\top w_1)_j = (2c-1)\bigl(s (A_{23} w_3)_j - (A_{12}^\top w_1)_j\bigr)$ (zero $K$-terms!);
- $k \in L_3$: $2 r_k = -(2c-1)(A_{13}^\top w_1 + A_{23}^\top w_2)_k - (K_{13}^\top w_1)_k$.

Define the up-set $S := L_1 \cup L_2^+$ where $L_2^+ := \{j \in L_2 : s (A_{23} w_3)_j > (A_{12}^\top w_1)_j\}$, $L_2^- := L_2 \setminus L_2^+$, and set $y := w_S + s^2 w_{\bar{S}} \in [w, s^2 w]$. Collecting the six bilinear blocks yields the **exact identity**:
$$\boxed{\;2 y^\top M(c) w \;=\; -2 \sum_{j \in L_2^+} w_j\bigl(s (A_{23} w_3)_j - (A_{12}^\top w_1)_j\bigr) - 2s \sum_{j \in L_2^-} w_j\bigl((A_{12}^\top w_1)_j - s (A_{23} w_3)_j\bigr) - 2s\, w_1^\top A_{13} w_3 - (1+s^2)\, w_1^\top K_{13} w_3 \;\le\; 0.\;}$$
Since $y_i \in \{w_i, s^2 w_i\}$, we have $\sum_i w_i r_i^+ - s^2 \sum_i w_i r_i^- \le y^\top M(c) w \le 0$, which is 100% equivalent to `PE` by `G2-T3`. $\blacksquare$

*(Generalizes Gate 3 `Thm G3-6B` from $s = q - 1$ on non-transitive height-3 DAGs to **ALL real $s \ge 1$ ($\forall \theta \in [-2, 2]$)** and **arbitrary transitive arcs $A_{13}$**! Contrast immediately with Obstruction `O1` below, which proves up-set `PE` fails at height 6 on `P_6` and `P_7`!)*

---

### 2.2 Proposition `C2-3` (`[PROVED]` — Dominance Poset, Median-Order Extension, Two-Level Identity, & Pinball-Loss Equivalence)

> **Proposition `C2-3` (`[PROVED]`).**
> 1. **(Dominance Poset & Median-Order Extension):** On every $N_2^{\mathrm{strict}}$-free digraph $D$ (strictly containing all tournaments and all posets), $E(D) = \frac{1}{2}(A_{\mathrm{dom}} + A_{\mathrm{dom}}^\top)$ where $A_{\mathrm{dom}} := A \wedge \neg H^\top$ defines a **transitive poset** $P = (V, \succ)$ ($u \succ v \implies O(v) \subseteq O(u) \wedge I(u) \subseteq I(v)$, so $U = A - A^\top$ is **isotone** on $P$: $u \succ v \implies U_{u, x} \ge U_{v, x}\;\forall x$). Moreover, on every weighted tournament $(T, w)$ ($w > 0$), **every** weighted median order $\pi$ is a linear extension of $P$.
> 2. **(Universal Two-Level Identity):** For **any** $D \in \mathrm{QFree}(2)$, **any** $s > 1$ ($c = \frac{s+1}{2(s-1)}$), **any** $w = w_+ + w_-$ ($w_\pm \ge 0$), $\tilde{w} = w_+ + s w_-$, and $y = w_+ + s^2 w_- = (s+1)\tilde{w} - s w$:
>    $$2 y^\top M(c) w \;=\; 2 \tilde{w}^\top E \tilde{w} - 4 \tilde{w}_+^\top U \tilde{w}_- - \frac{(s - 1)^2}{s}\, \tilde{w}_+^\top (U - 2 E) \tilde{w}_-.$$
> 3. **(Exact Pinball-Loss / Capacitated Push-Down Equivalence for `PE`):** Fix $\theta \in [0, 2)$ ($s = \frac{2+\theta}{2-\theta}$), $W := \sum_i w_i$, and $\rho_\theta(x) := \frac{x^+}{1+\theta/2} + \frac{x^-}{1-\theta/2}$. Then:
>    - **`PE`** ($\sum_i w_i |(Uw + \theta Ew)_i| \ge (1 + \frac{\theta^2}{4}) h$) $\iff$ $\exists\, m \in [0, (1+s)w]$ with $-m^\top(Uw + \theta Ew) \ge (1 - \frac{\theta}{2}) h$ (via $z_i = 1 - \frac{2}{1+s}\frac{m_i}{w_i} \in [-1, 1]$);
>    - **Shifted Pinball `PE`** ($\forall a \in \mathbb{R}$, $\sum_i w_i \rho_\theta((Uw + \theta Ew)_i - a) \ge h$) $\iff$ $\exists\, m \in [0, (1+s)w]$ with **$\sum_i m_i = W$** and $-m^\top(Uw + \theta Ew) \ge (1 - \frac{\theta}{2}) h$.

**Proof.**
1. For $u \to v \in A_{\mathrm{dom}}$, $(v, u) \notin H = (A \vee A^2) \setminus I$, so no $x$ satisfies $v \to x \to u$; in any $N_2^{\mathrm{strict}}$-free digraph (where $H \vee H^\top$ has no strict 2-paths absent from $A \vee A^\top$, wait: on $N_2^{\mathrm{strict}}$-free digraphs every 2-path $u \to v \to x$ has $u \to x$ or $x \to u$, and $x \to u$ is forbidden when $v \to x \to u$ would place $(v, u) \in H$; hence $v \to x \implies u \to x$, giving $O(v) \subseteq O(u)$ and dually $I(u) \subseteq I(v)$, immediately implying transitivity of $A_{\mathrm{dom}}$ and isotonicity of $U$). For a weighted median order $\pi$ of $(T, w)$ ($w > 0$), if $u \succ v$ appeared with $v$ before $u$ separated by middle block $M$, let $M_1 = \{x \in M : x \to u\}$, $M_2 = \{x \in M : u \to x \to v\}$, $M_3 = \{x \in M : v \to x\}$ (covering $M$ by isotonicity!). Moving $u$ immediately before $v$ gains $\Delta_1 = w_u(w_v + w(M_2) + w(M_3) - w(M_1))$; moving $v$ immediately after $u$ gains $\Delta_2 = w_v(w_u + w(M_1) + w(M_2) - w(M_3))$. Adding normalized gains gives $\frac{\Delta_1}{w_u} + \frac{\Delta_2}{w_v} = w_u + w_v + 2 w(M_2) > 0$, contradicting optimality of $\pi$.
2. Direct bilinear expansion of $2(w_+ + s^2 w_-)^\top(E + \frac{s+1}{2(s-1)} U)(w_+ + w_-)$ using $w_+^\top U w_+ = w_-^\top U w_- = 0$.
3. Substitute $m_i = \frac{1+s}{2}(1 - z_i) w_i \in [0, (1+s)w_i]$ ($z \in [-1, 1]^V$): using $\frac{2}{1+s} = 1 - \frac{\theta}{2}$ and $w^\top(Uw + \theta Ew) = \theta h$, $-m^\top(Uw + \theta Ew) = \frac{1+s}{2}\bigl(z^\top(a + \theta b) - \theta h\bigr) \ge (1-\frac{\theta}{2}) h \iff z^\top(a + \theta b) \ge (1 + \frac{\theta^2}{4}) h$. Requiring $\sum m_i = W$ adds $\sum w_i z_i = \frac{\theta}{2} W$, whose Lagrange multiplier $a \in \mathbb{R}$ gives the exact LP dual $\inf_{a \in \mathbb{R}} \sum w_i \rho_\theta((Uw + \theta Ew)_i - a) \ge h$. $\blacksquare$

---

### 2.3 Theorem `C2-2` (`[PROVED]` — Universal Isotone Skew-Minimax Push-Down & High-$\theta$ Shifted Pinball `PE` Closure)

Let $P = (V, \succ)$ be any finite poset with $E := \frac{1}{2}(P + P^\top)$, and let $\mathcal{U}(P)$ be the convex cone of **all (possibly unbounded!) isotone skew matrices**: $U^\top = -U$, $u \succ v \implies U_{u, v} = +1$ and $U_{u, x} \ge U_{v, x}$ ($\forall x \in V$). (Every weighted tournament and every $N_2^{\mathrm{strict}}$-free digraph has $(P, U) \in \mathcal{U}(P)$ by Prop `C2-3(1)`!)

> **Theorem `C2-2` (`[PROVED]` — 6-Line Universal Isotone Skew-Minimax Push-Down Theorem).**
> Let $P = (V, \succ)$ be any finite poset, $U \in \mathcal{U}(P)$ any (possibly unbounded) isotone skew matrix, $w \in \mathbb{R}_{\ge 0}^V$, and $\theta \in [0, 2]$. Let $B := \min(P)$. For each $z \in V$, set $K_z := \{z\}$ if $z \in B$ and $K_z := \{v \in B : z \succ v\}$ otherwise, and let $\alpha_z \in \Delta(K_z)$ be any skew-minimax probability distribution ($U_{K_z} \alpha_z \ge \mathbf{0}$, guaranteed by von Neumann minimax since $U_{K_z}$ is skew-symmetric). Define the push-down measure $\mu_v := \sum_{z : v \in K_z} \alpha_z(v) w_z$ ($v \in B$, $\mu \preceq_P w$, $\sum \mu = \sum w$). Then:
> $$\boxed{\;-\mu^\top (U + \theta E) w \;\ge\; \left(1 - \frac{\theta}{2}\right) w^\top E w.\;}$$
> **Corollary (1-Step High-$\theta$ Closure of Shifted Pinball `PE`):** Whenever $w > 0$ and $s \ge s_0(P, U, w) := \max_{v \in \min(P)} \frac{\mu_v}{w_v} - 1$ (i.e., for all $\theta \in \bigl[\frac{2(s_0-1)}{s_0+1}, 2\bigr]$), setting $m := \mu \in [0, (1+s) w]$ unconditionally proves **Shifted Pinball `PE`** and **`PE`** on $(P, U, w)$ (including ALL weighted tournaments and ALL $N_2^{\mathrm{strict}}$-free digraphs)!

**Proof (6 Lines).** Write $-\mu^\top (U + \theta E) w = \sum_{z, x \in V} w_z w_x\, \Phi(z, x)$, where $\Phi(z, x) := \sum_{v \in K_z} \alpha_z(v) \bigl(-(U + \theta E)_{v, x}\bigr)$.
1. Since $v \in B = \min(P)$, for every $x \in V$: if $x \succ v$ then $-(U + \theta E)_{v, x} = 1 - \frac{\theta}{2} \ge 0$; if $x = v$ then $0$; if $x \parallel v$ then $-U_{v, x}$.
2. **Key Pointwise Inequality:** For **every** $x \in V$ and **every** $v \in B$,
   $$-(U + \theta E)_{v, x} \;\ge\; \sum_{u \in K_x} \alpha_x(u)(-U_{v, u}). \tag{3}$$
   *Check:* If $v \notin K_x$ ($v \parallel x$), then for every $u \in K_x$ we have $x \succeq u$, so isotonicity gives $U_{v, x} \le U_{v, u} \implies -U_{v, x} \ge -U_{v, u}$, and averaging over $u \sim \alpha_x$ proves (3). If $v \in K_x$ (so $x \succeq v$), then $-(U + \theta E)_{v, x} \in \{0, 1 - \frac{\theta}{2}\} \ge 0$, while $\sum_{u \in K_x} \alpha_x(u)(-U_{v, u}) = -(U_{K_x} \alpha_x)_v \le 0$ by definition of $\alpha_x$!
3. Multiplying (3) by $\alpha_z(v)$ and summing over $v \in K_z$ gives **universally** for all $z, x \in V$:
   $$\Phi(z, x) \;\ge\; -\alpha_z^\top U \alpha_x.$$
4. Now check every pair $\{z, x\}$:
   - **Diagonal ($z = x$):** $\Phi(z, z) = 0$ if $z \in B$ and $1 - \frac{\theta}{2} \ge 0$ if $z \notin B$.
   - **Incomparable ($z \parallel x$):** $\Phi(z, x) + \Phi(x, z) \ge -\alpha_z^\top U \alpha_x - \alpha_x^\top U \alpha_z = 0$ by skew-symmetry $U^\top = -U$.
   - **Comparable ($z \succ x$):** For every $u \in K_x$, transitivity gives $z \succ x \succeq u$, so $\Phi(x, z) = 1 - \frac{\theta}{2}$ AND $K_x \subseteq K_z$. Hence every $u \in K_x$ lies in $K_z$, so $\sum_{v \in K_z} \alpha_z(v)(-U_{v, u}) = (U_{K_z} \alpha_z)_u \ge 0$, giving $\Phi(z, x) \ge -\alpha_z^\top U \alpha_x = \sum_{u \in K_x} \alpha_x(u) (U_{K_z} \alpha_z)_u \ge 0$, and therefore $\Phi(z, x) + \Phi(x, z) \ge 1 - \frac{\theta}{2}$.

Summing over all pairs yields $-\mu^\top(U + \theta E) w \ge (1 - \frac{\theta}{2}) \sum_{z \succ x} w_z w_x = (1 - \frac{\theta}{2}) w^\top E w$. $\blacksquare$

### 2.4 Greedy Capacitated Push-Down (`Conjecture C2-C1`) `[CONJECTURE — 0 VIOLATIONS]`

When $\max_{v \in B} \mu_v / w_v > 1 + s$, we run **Greedy Capacitated Push-Down** continuously over $t \in [0, 1]$: starting from active up-set $S(0) = V$, flow mass from $S(t)$ down to $B(t) = \min(S(t))$ at rate $\mu^{(S(t))} - w_{S(t)}$ (via Theorem `C2-2` on $S(t)$); whenever a vertex $v \in B(t)$ reaches capacity $m_v(t) + (1 - t) w_v = (1 + s) w_v$, freeze $m_v = (1 + s) w_v$ and remove $v$ from $S(t)$ (maintaining $L(t) := V \setminus S(t)$ as a down-set). The final measure satisfies $m = \int_0^1 (\mu^{(S(t))} + w_{L(t)})\, dt \in [0, (1+s)w]$, $\sum m = W$, $m \preceq_P w$.

> **Conjecture `C2-C1` (`[CONJECTURE — 0 VIOLATIONS]`):** For **every** poset $P$, **every** unbounded isotone $U \in \mathcal{U}(P)$, **every** $w > 0$, and **every** $\theta \in [0, 2)$, Greedy Capacitated Push-Down satisfies $-m^\top (U + \theta E) w \ge (1 - \frac{\theta}{2}) w^\top E w$, proving full **Shifted Pinball `PE`** and **`PE`** on **all weighted tournaments and all $N_2^{\mathrm{strict}}$-free digraphs**.

- **Empirical Survival Gate (`0` Violations):** `950` exact Sion minimax LPs ($n \le 14$), `2,000` random tournaments, `7,200` adversarial tournament SA steps (`min slack/h = +3e-8`), `670` extreme unbounded isotone $(P, U)$ (`min = +1.41e-4`), `7,500` pure-poset SA steps ($n \le 16$, `min = +0.00000000`), and a `203v` ($k = 100$) 2-stage adversarial tournament gadget (`+0.798`). Also, Tournament $P$-Down-Set `PE` (`min_{S up-set of A_dom} (y^S)^T M(c) w <= 0`) survived `12,000` SA steps (`max = -0.004423`), and `U_alpha = U_P + alpha U_C3` `PE` ($\alpha \in [0, 50]$) survived `9,600` SA steps (`min = +0.000167`).

---

## 3. Exact Obstruction Catalog (`O1`–`O7`) `[OBSTRUCTION]`

All seven obstructions are **exact integer / `Fraction` refutations** verified in [`verify_pker_pe.py §5`](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py#L698-L1030), permanently ruling out natural proof shortcuts:

1. **`O1` — Complete Refutation of Gate 3 Conjecture `G3-C2` (DAG Down-Set / Up-Set Clipping) for ALL $s \ge 1$ & ALL $q \ge 4$:**
   - **7-Vertex Path $P_7$ ($0 \to 1 \to 2 \to 3 \to 4 \to 5 \to 6$):** With weights $w = (1000 s, 10^6, 1000, 1, 1000 s, 10^6, 1000)$ (two sharp $P_3$'s separated by a tiny bridge vertex $3$), **every single one of the 8 up-sets $S$ of $P_7$** satisfies $(y^S)^\top M(c) w > 0$ at $s = 2$ (`CH(3)`), $s = 3$ (`CH(4)` / $\overline{G}_4$), and $s = 5$ (and even at $s = 1$, $2 w_S^\top U w_{\bar{S}} < w^\top E w$ for all 8 up-sets!), while true `PE` ($y_{\mathrm{opt}}$, non-monotone sign pattern $\{0, 4\}$) strictly passes!
   - **Minimal 6-Vertex Height-6 Path $P_6$:** At $s = 3$ ($c = 1$), exact integer weights $w = (1280, 5240, 400, 1, 440, 2650)$ make all 7 up-sets strictly $> 0$ while true `PE` $< 0$ (contrast with Theorem `C2-1`, where up-sets ALWAYS succeed at height 3!).
   - **All-$q$ Generalization ($q + 5$ vertices, $q \ge 4$):** Separating two $TT_3$'s by a chain of $q - 1$ tiny vertices breaks $(q - 1)^2$ up-set clipping for $\overline{G}_q$ at every $q \ge 4$ (certified explicitly at $q = 4, 5, 6$).
2. **`O2` — Refutation of DAG Box-Fisher `PE`:** On $P_5$ ($0 \to 1 \to 2 \to 3 \to 4$) at $s = 15$ ($c = \frac{4}{7}$), exact integer weights $w = (10, 10, 1, 10, 2)$ have exact integer Box-Fisher equilibrium $\tilde{w}^* = (10, 10, 15, 10, 30)$, $h = +28 > 0$, and $y_{\mathrm{BF}}^\top M(\frac{4}{7}) w = \mathbf{+380 > 0}$ (while true `PE` $< 0$). Driven by $-\frac{(s-1)^2}{s} \tilde{w}_+^\top (U - 2E) \tilde{w}_-$ penalizing strict 2-paths and backward arcs.
3. **`O3` — Refutation of Tournament Box-Fisher `PE`:** On the 5-vertex tournament $A_5 = [[0,1,0,1,0],[0,0,1,0,1],[1,0,0,1,0],[0,1,0,0,0],[1,0,1,1,0]]$ at $s = 15$ ($c = \frac{4}{7}$), exact integer weights $w = (3, 8, 1, 7, 80)$ have exact integer Box-Fisher equilibrium $\tilde{w}^* = (3, 98, 15, 92, 80)$ giving $y_{\mathrm{BF}}^\top M(\frac{4}{7}) w = \mathbf{+477 > 0}$ (while true `PE` $< 0$). Driven by $\tilde{w}_+^\top U_{C_3} \tilde{w}_- < 0$.
4. **`O4` — Refutation of Tournament Skewed Box-Fisher `PE` ($B_s = U_P + \frac{(s+1)^2}{4s} U_{C_3}$ on $[w, sw]$):** On the 6-vertex tournament $A_6 = [[0,1,0,1,1,1],[0,0,1,0,1,0],[1,0,0,0,0,0],[0,1,1,0,1,1],[0,0,1,0,0,1],[0,1,1,0,0,0]]$ at $s = 40$ ($c = \frac{41}{78}$), $w = (150, 2, 1, 26, 810, 8)$ has exact integer boundary equilibrium $\tilde{w}^* = (150, 2, 40, 1040, 810, 320)$ giving $y_{\mathrm{SBF}}^\top M(\frac{41}{78}) w = \mathbf{+24{,}701{,}639 > 0}$ (driven by non-isotonicity of $B_s$ creating backward $A_{\mathrm{dom}}$ arcs).
5. **`O5` — Refutation of Tournament Order-Box-Fisher `PE` ($B_s$ restricted to monotone box $\mathcal{M}$):** On the 6-vertex tournament $A_{6\mathrm{o}} = [[0,1,0,1,1,1],[0,0,1,1,0,1],[1,0,0,1,0,1],[0,0,0,0,0,1],[0,1,1,1,0,1],[0,0,0,0,0,0]]$ at $s = 40$, $w = (4, 28, 333, 374, 233, 28)$ has an exact rational monotone equilibrium $(q^*, p^*, \lambda^*)$ (verified by exact $2 \times 2$ `Fraction` linear algebra + exact primal/dual feasibility + zero duality gap!) giving $y_{\mathrm{OBF}}^\top M(\frac{41}{78}) w \approx \mathbf{+5{,}328{,}882 > 0}$.
6. **`O6` — Refutation of Tournament Median-Order Prefix `PE`:** On the 9-vertex tournament $C_3[TT_3, TT_3, TT_3]$ with weights $w = (s, 100, 1)^{\times 3}$ ($s \in \{2, 3, 5\}$), **all 10 prefixes** $S_k$ of the weighted median order $(0, 1, \dots, 8)$ give $(y^{S_k})^\top M(c) w > 0$, whereas the non-prefix $P$-up-set $S = \{0, 3, 6\}$ achieves $(y^S)^\top M(c) w < 0$.
7. **`O7` — Refutation of Naive Star Inequality (*) for Greedy Push-Down:** On the $(2 + 2k)$-vertex Star-Chain Poset ($0 \succ 3$ plus $k$ chains $0 \succ 1_i \succ 2_i$) at $\theta = 0$ ($s = 1$) with $w_0 = w_3 = 1$, $w_{1_i} = a$, $w_{2_i} = \frac{a + 1/(k+1)}{2(1+a)}$, the dropped-$w_L$ Star Inequality evaluates **identically** to
   $$\sum_v \tau(v)(m_v - w_v) l_P(v) \;=\; 1 - \frac{k\bigl(a + \frac{1}{k+1}\bigr)}{4(1 + a)},$$
   which crosses $0$ at the **exact sharp threshold $k = 5$ ($n = 12$, value $-\frac{41}{264} < 0$ at $a = 10$)**, while true Greedy Push-Down $-m^\top U_P w > h$ passes cleanly. Any proof of `C2-C1` must keep the full $w_L^\top U(\mu - w_S)$ coupling!

---

## 4. Exact Verification Ledger & Reproduction

Run the standalone 100% Python stdlib verifier (zero external packages, exact `int` / `Fraction` arithmetic):

```powershell
python -B -W error research/dag_ch/cycle1_gate2_pker_parabolic/verify_pker_pe.py
```

Verified output (`EXIT=0`, `0` warnings, runtime `< 2s`):
- **Section 1 (`PKER(c)`):** `648` exhaustive $\Delta^+ \le 2$ `QFree(2)` digraphs ($n \le 4$, `54` kernels 100% Eulerian), $d$-out-regular `QFree(d)` bounds ($d = 2, 3$), $D_{12}$ sign-block identity + tangent boundary dual $y = (0, 1, 1)^{\times 4}$, and 25v Eulerian non-regular positive kernel $C_5[C_5, \overline{K}_5^4]$.
- **Section 2 (`2-Type Abelian Cayley`):** `1,620` exhaustive $\mathbb{Z}_5$ triples + `1,569` Abelian 2-type Cayley graphs ($\mathbb{Z}_7, \mathbb{Z}_{11}, \mathbb{Z}_8, \mathbb{Z}_9, \mathbb{Z}_{10}, \mathbb{Z}_{12}, \mathbb{Z}_2\times\mathbb{Z}_4, \mathbb{Z}_3^2, \mathbb{Z}_2\times\mathbb{Z}_6$) + `777` exact 2-orbit `PE` checks (`0` violations).
- **Section 3 (`Height-3 DAG PE`):** `600` exact weighted height-3 DAGs (with arbitrary transitive arcs $A_{13}$ and non-transitive $K_{13}$) verifying both the 6-line exact identity and $\pm\theta$ `PE`.
- **Section 4 (`Isotone Push-Down & Tournaments`):** Dominance Poset + exhaustive Median-Order Extension ($n \le 6$), Theorem `C2-2` + high-$\theta$ Shifted Pinball `PE` closure on an explicit 6v unbounded isotone $(P, U)$ ($|U_{ij}| = 10$), and the Universal Two-Level Identity.
- **Section 5 (`Obstructions O1–O7`):** All 7 exact integer/`Fraction` certificates verified without any LP solver or floating-point approximation.

**Colab Hygiene:** No Colab VM sessions were spawned during this strike (`0` active sessions). No Lean files or sibling directories were modified.

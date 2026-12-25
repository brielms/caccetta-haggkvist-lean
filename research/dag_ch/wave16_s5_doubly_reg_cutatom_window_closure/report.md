# Wave 16 Slot 5 Report — Frontier I All-$d$, All-$q$ Doubly-Regular `CH(q)` (`§5.29` Live Gate 6): Singleton-Intersection Cut-Atom $k \in \{2, 3, 4\}$ Lift & Zero-LP Exact-Integer `QFree(3)` Strong-Cut Closure to `0.6775 d` (`0.6805 d` Min-CE)

**Slot:** Wave 16 Slot 5 (`Gemini Neon (XHigh)`)  
**Deliverables:** Strictly 2 files in `research/dag_ch/wave16_s5_doubly_reg_cutatom_window_closure/`:
- [report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s5_doubly_reg_cutatom_window_closure/report.md)
- [verify_s5_doubly_reg_cutatom.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s5_doubly_reg_cutatom_window_closure/verify_s5_doubly_reg_cutatom.py) (standalone, deterministic, verified `python -u -B -W error` $\to$ `EXIT=0`, `0` warnings, `70.25s`, zero `__pycache__/`)

**Scope & Anti-Zeno Compliance:** Zero fixed-$d$ climbing; zero pure scalar block-arc LP tweaking; zero naive incomplete-join $|F_{k-1}| \ge s$ (`D74` `T49_CutAtom`); zero edits outside this directory; zero `lean`/`lake`/`git` runs. Every proved theorem holds for **all integers $d \ge 1$**.

---

## 0. Executive Summary & Brutally Honest Pass/Fail Verdicts

| Task / Hypothesis | Verdict | Exact Quantitative & Structural Result (All-$d$) |
| :--- | :--- | :--- |
| **Day-1 Kill-Test 5A** (`Conj Boosted-Fwd-τ*` on incomplete-join & back-arc cut atoms, $k \in \{2,3,4\}$) | **SURVIVED (0 violations)** | Tested across 9 cut atoms (`G_54`, `G_78`, `G_120`, `G_4(3)`, `G_5(2)`, `BackArc_k3_HUB14` with $\kappa_{\mathrm{strong}}=s=d-3$ & $e(X,S)=14$, `BackArc_k3_d16_s13_a12`, `BackArc_k4_d20_s17_a16`, `QFree3_SmallY10` with $|Y^*|=10 < 12=a_v$ & $e(X,S)=60$) + active 2-switch SA: **0 violations** of $\tau^*(\mathcal{H}_k^-(v; D)) \ge a_v + \tau^*(\mathcal{H}_k^-(v; D[X^*]))$ and **0 violations** of $\max_v \tau^*_D(v) = d$. |
| **Target 5.1 — $k = 2$ Submodular Cut-Atom Packing & Fractional Transversal Lift** (`Thm 1`) | **PROVED (ALL $d \ge 1$)** | Upgrades Carbon B `Thm C4-B2.1` from $W \subseteq A_v$ to arbitrary $W = W_X \sqcup W_S \subseteq I_D(v)$ (complete OR incomplete join, arbitrary $e(X^*, S) \ge 0$), proving via finite-threshold Choquet layer-cake integration: $\tau^*(\mathcal{H}_2^-(v; D)) \ge a_v + \tau^*(\mathcal{H}_2^-(v; D[X^*])) - (a_v - |Y^*|)_+$. Unconditional up to $0.7448 d$ ($q=3$) & $0.7840 d$ ($q=4$). |
| **Target 5.1 — All-$k$ Continuous Bellman–Ford Cut-Integral `(BF-Cut)` & Far-$Y$ Menger** (`Thms 3 & 4`) | **PROVED WITH SHARP $e(X^*,S)=0$ BOUNDARY** | Proved `(BF-Cut)` for ALL $k \ge 2$ (hitting exact equality `20.500 = 18 + 2.500 + 0` on `G_120`'s deficient vertex $v=19$!), shortcut-free internal lift for $k=2$ (all $e(X^*,S)\ge 0$) and $k=3$ ($e(X^*,S)=0$, complete OR incomplete join), plus Universal Far-$Y$ Menger $\nu_{\mathrm{ext},k} \ge \min(a_v, |F_Y^{(k)}(v)|) \ge \min(a_v, c_v)$ for ALL $k \ge 2$. **Honest obstruction:** explicit 4-vertex $k=3$ back-arc shortcut CE ($u_3 \to z \to v$, $\sum \tilde{y} = 0.5 < 1.0$) proves $e(X^*,S)=0$ is sharp for the shortcut-free $\tilde{y}$ lift at $k \ge 3$. |
| **Day-1 Kill-Test 5B** (Coupling Goodman Mantel-TT into `V79` Thm 3B RMS TT-defect / twin cancellation) | **KILLED (`+0.0000 d` — Exact Sign Obstruction)** | Goodman forces $\mathrm{TT}(D[X^*]) + \mathrm{TT}(D[Y^*]) \ge 0.407 d^3$ ($\tau_{\mathrm{TT}} \ge 0.272$ at $q=3, s=0.65d$), **but BOTH `V79` Thm 3B(i) and 3B(ii) CE-survival thresholds strictly DECREASE with $\tau_{\mathrm{TT}} / \theta_{\mathrm{TT}}$**! Higher TT density makes CE survival *easier*, yielding zero cut-window jump. |
| **Extremal Continuous Barrier** (`Prop 1`: $G_{q+1}(r)$) | **PROVED (Sharp Ceiling)** | Constructed exact doubly $d$-regular `QFree(q)` families $G_{q+1}(r)$ on $N = qd+1$ vertices with strong cut $s = \frac{q}{q+1} d + \frac{1}{q+1} \to \mathbf{0.7500\,d}$ ($q=3$) and $\mathbf{0.8000\,d}$ ($q=4$). Proves NO normalized ($n \le qd$) cut-flux bound can ever exceed $0.7500 d$ ($q=3$) or $0.8000 d$ ($q=4$). |
| **Target 5.2 — `q = 3` Strong-Cut Window Closure** (`Thms 5A & 5B`) | **MASSIVE BREAKTHROUGH — PROVED ALL $d \ge 1$ (ZERO-LP, ZERO-FLOAT EXACT-INT!)** | Smashes `V79` Thm 1D (`0.6404 d`) by **`+0.0371 d`** and Carbon B's scalar LP plateau (`0.6432 d`) by **`+0.0343 d`**: **ALL $d \ge 1$, NO doubly $d$-regular `QFree(3)` digraph on $n \le 3d$ has a strong $s$-cut for $s \le \mathbf{0.6775\,d}$ unconditionally (`7,884` exact-int boxes) and $s \le \mathbf{0.6805\,d}$ on minimal `CH(3)` CEs (`13,191` total exact-int boxes)!** (3-bin threshold partition reaches `0.690+ d`.) |
| **Target 5.2 — `q = 4` Strong-Cut Jump Past `0.6149 d`** (`Thm 6` + Wall Diagnosis) | **PINNED AT `0.6149 d` / `0.6277 d` (EXACT ROOT CAUSE PROVED!)** | Proved new 3-line **`QFree(4)` 2-Step $W_X / W_Y$ `P21` Theorem** and **`(3, 1)` `UHG-4` Bound** (crossing `(2, 2)` at $x/r = 2/\alpha_4 = 7.2593$). **Honest wall diagnosis:** even with 3-bin + $W_{ij}$ + 2-step disjointness + FGP + Peel, `q=4` stays pinned at `0.6149 d` uncond (`0.6277 d` min-CE). Proved exact root cause via CP-SAT `OPTIMAL` (`n=9, r=2, d=5`: `OPT=18` vs `UHG-4=24.85`) and analytic $C_{4r+1}^{1..r}$ evaluation: `UHG-4` carries an exact **`+38.0%` uncond (`+33.3%` min-CE) phantom arc slack**, letting a phantom `c00`-only routing evade all cross-cut `QFree(3)`/`QFree(4)` constraints. |

---

## 1. Wing A (Test 5A & Target 5.1): Cut-Atom Submodularity, Back-Arc Conservation, Far-$Y$ Menger, and All-$k$ Continuous Bellman–Ford Cut-Integral `(BF-Cut)`

Let $D = (V, E)$ be a doubly $d$-regular `QFree(k)` digraph ($k \ge 2$) with a minimum strong $s$-cut $V = X^* \sqcup S \sqcup Y^*$ ($|S| = s = \kappa_{\mathrm{strong}}(D)$, $E(Y^*, X^*) = \emptyset$, $X^*, Y^* \ne \emptyset$). For every $v \in X^*$, let:
- $A_v := I_D(v) \cap S$, $a_v := |A_v|$,
- $C_v := O_D(v) \cap Y^*$, $c_v := |C_v|$,
- $\partial_D^-(U) := \{u \in V \setminus U : O_D(u) \cap U \ne \emptyset\}$ (vertex in-boundary of $U \subseteq V$).

Notice that $\partial_D^-(X^*) = S$ (since $E(Y^*, X^*) = \emptyset$ and $|S| = \kappa_{\mathrm{strong}}(D)$), and the function $f(U) := |\partial_D^-(U)|$ is **submodular** on $2^V$:
$$|\partial_D^-(A \cap B)| + |\partial_D^-(A \cup B)| \;\le\; |\partial_D^-(A)| + |\partial_D^-(B)| \qquad (\forall\, A, B \subseteq V).$$

### 1.1 Exact Back-Arc Conservation (`Thm C4-B2.2`, Lean-Ready 3-Line Proof)

**Theorem 2 (Exact Back-Arc Conservation, ALL $d \ge 1$, ALL $k \ge 2$).**
$$\sum_{v \in X^*} (a_v - c_v) \;=\; e(X^*, S).$$

*Proof.* Every vertex in $X^*$ has $d_D^-(v) = d_D^+(v) = d$, so $\sum_{v \in X^*} d_D^-(v) = \sum_{v \in X^*} d_D^+(v)$. Splitting arcs by endpoints and using $e(Y^*, X^*) = 0$ gives:
$$e(X^*, X^*) + e(S, X^*) \;=\; e(X^*, X^*) + e(X^*, S) + e(X^*, Y^*).$$
Cancelling $e(X^*, X^*)$ yields $\sum_{v \in X^*} a_v - \sum_{v \in X^*} c_v = e(S, X^*) - e(X^*, Y^*) = e(X^*, S)$. $\square$

*Immediate Corollary:* Whenever $e(X^*, S) = 0$ (complete **or arbitrary incomplete** join $S \to X^*$), $\sum_{v \in X^*} (c_v - a_v) = 0$, so there exists $v \in X^*$ with $c_v \ge a_v$.

---

### 1.2 Full-Subset Submodular Cut-Atom Hall & Choquet Fractional Transversal Theorem ($k = 2$, ALL $d \ge 1$)

Carbon B's `Thm C4-B2.1` established `HallPred` on $A_v$ alone (when $|Y^*| \ge a_v$). We lift this to **every subset $W = W_X \sqcup W_S \subseteq I_D(v)$** simultaneously, yielding both integral matching and exact **fractional transversal** ($\tau^*$) lifting for $k = 2$ on **arbitrary** (complete or incomplete join, arbitrary $e(X^*, S) \ge 0$) strong $s$-cut atoms:

**Theorem 1 (Full-Subset Cut-Atom Submodular Hall & Choquet $\tau^*$ Lift, $k = 2$, ALL $d \ge 1$).**
Let $D$ be `QFree(2)` with minimum strong $s$-cut $V = X^* \sqcup S \sqcup Y^*$ ($E(Y^*, X^*) = \emptyset$). Fix any $v \in X^*$ and any $W = W_X \sqcup W_S \subseteq I_D(v)$ where $W_X \subseteq I_{X^*}(v)$ and $W_S \subseteq A_v$. Set $Z := \{v\} \cup W$. Then:
$$|N_D^-(W) \setminus (\{v\} \cup I_D(v))| - |W| \;\ge\; \bigl(|N_{X^*}^-(W_X) \setminus (\{v\} \cup I_{X^*}(v))| - |W_X|\bigr) \;+\; |(N_D^-(W_X) \cap S) \setminus A_v| \;+\; \bigl(|\partial_D^-(X^* \cup W_S)| - s\bigr).$$
Consequently, for **every** $v \in X^*$ (complete or incomplete join, arbitrary $e(X^*, S) \ge 0$):
1. **Hall Deficiency Bound:** $\operatorname{def}_{\mathrm{Hall}}(v; D) \;\le\; \operatorname{def}_{\mathrm{Hall}}(v; D[X^*]) + (a_v - |Y^*|)_+$.
2. **Integral 2-Path Packing:** $\nu(\mathcal{H}_2^-(v; D)) \;\ge\; \nu_{\mathrm{bip}}(v; D) \;\ge\; a_v + \nu_{\mathrm{bip}}(v; D[X^*]) - (a_v - |Y^*|)_+$.
3. **Finite-Threshold Choquet Fractional Transversal Lift (Zero Measure Theory):**
   $$\tau^*(\mathcal{H}_2^-(v; D)) \;\ge\; a_v + \tau^*(\mathcal{H}_2^-(v; D[X^*])) - (a_v - |Y^*|)_+.$$
In particular, whenever $|Y^*| \ge a_v$ (automatic unconditionally for $s \le 0.7448 d$ at $q=3$ via `P17`, $s \le 0.7840 d$ at $q=4$ via `P21`, and $s \le \frac{q}{q+1} d$ on minimal CEs), `HallPred` on $D[X^*]$ unconditionally implies full `HallPred` in $D$, and $\tau^*(\mathcal{H}_2^-(v; D)) \ge a_v + \tau^*(\mathcal{H}_2^-(v; D[X^*]))$.

*Proof (6 lines, 100% Lean-ready).*
1. Observe $X^* \cap Z = \{v\} \cup W_X$ and $X^* \cup Z = X^* \cup W_S$. Since $D$ is `QFree(2)`, no vertex of $W \subseteq I_D(v)$ can have an arc into $v$ from outside $I_D(v)$ or form a 2-cycle with $v$; every $u \in \partial_D^-(Z)$ lies outside $Z$, and decomposing $\partial_D^-(Z)$ into $I_D(v) \setminus W$ (size $d - |W|$) plus $N_D^-(W) \setminus (\{v\} \cup I_D(v))$ gives:
   $$|\partial_D^-(Z)| \;=\; (d - |W|) + |N_D^-(W) \setminus (\{v\} \cup I_D(v))|.$$
2. Similarly, since $E(Y^*, X^*) = \emptyset$, $\partial_D^-(X^* \cap Z) \subseteq X^* \cup S$, and partitioning it into $X^*$ and $S$ gives:
   $$|\partial_D^-(X^* \cap Z)| \;=\; (d - a_v - |W_X|) + |N_{X^*}^-(W_X) \setminus (\{v\} \cup I_{X^*}(v))| + a_v + |(N_D^-(W_X) \cap S) \setminus A_v|.$$
3. Applying submodularity $|\partial_D^-(Z)| + |\partial_D^-(X^*)| \ge |\partial_D^-(X^* \cap Z)| + |\partial_D^-(X^* \cup Z)|$ with $|\partial_D^-(X^*)| = s$ and subtracting $d + s$ from both sides gives the exact inequality!
4. For the defect term: if $W_S = \emptyset$, then $|\partial_D^-(X^* \cup W_S)| = |\partial_D^-(X^*)| = s$. If $W_S \ne \emptyset$: either $X^* \cup W_S$ fails to cover $V \setminus (S \setminus W_S)$, i.e., $Y^* \ne \emptyset$ and there is a vertex $y \in Y^* \setminus \partial_D^-(X^* \cup W_S)$, in which case $\partial_D^-(X^* \cup W_S)$ separates $y$ from $v$, forcing $|\partial_D^-(X^* \cup W_S)| \ge \kappa_{\mathrm{strong}}(D) = s$; OR $Y^* \subseteq \partial_D^-(X^* \cup W_S)$ and $\partial_D^-(X^* \cup W_S) = (S \setminus W_S) \cup Y^*$, giving $|\partial_D^-(X^* \cup W_S)| - s = |Y^*| - |W_S| \ge |Y^*| - a_v \ge -(a_v - |Y^*|)_+$.
5. For (3) (Choquet layer-cake $\tau^*$ lift): let $y : V \setminus \{v\} \to \mathbb{R}_{\ge 0}$ be any fractional transversal of $\mathcal{H}_2^-(v; D)$ (so $y(u) + y(w) \ge 1$ for every 2-path $u \to w \to v$). Define $\phi(v) := 0$, $\phi(w) := \min(1, y(w))$ for $w \in I_D(v)$, and $\phi(u) := 1$ otherwise. Let $0 = t_0 < t_1 < \dots < t_m = 1$ be the distinct values of $\phi$, and for $t \in (0, 1]$ let $W(t) := \{w \in I_D(v) : \phi(w) < t\}$ and $Z(t) := \{v\} \cup W(t)$. For any $u \in \partial_D^-(Z(t))$:
   - if $u \in I_D(v) \setminus W(t)$, then $t \le \phi(u) \le y(u)$;
   - if $u \notin I_D(v)$, then $u \to w \to v$ for some $w \in W(t)$, so $y(u) \ge 1 - y(w) = 1 - \phi(w) > 1 - t$.
   Integrating indicator functions over the finite step partition $[t_{j-1}, t_j]$ gives:
   $$\sum_{u \in V \setminus \{v\}} y(u) \;\ge\; \int_0^1 \Bigl(|I_D(v) \setminus W(t)| + |N_D^-(W(t)) \setminus (\{v\} \cup I_D(v))|\Bigr)\,dt \;=\; \int_0^1 |\partial_D^-(Z(t))|\,dt.$$
   Applying submodularity $|\partial_D^-(Z(t))| \ge |\partial_D^-(X^* \cap Z(t))| + (|\partial_D^-(X^* \cup Z(t))| - s)$ pointwise at each $t \in (0, 1]$:
   - The second term integrates to $\ge -(a_v - |Y^*|)_+$.
   - The first term equals $a_v + \int_0^1 |\partial_{D[X^*]}^-(X^* \cap Z(t))|\,dt \ge a_v + \tau^*(\mathcal{H}_2^-(v; D[X^*]))$. Indeed, for each $u \in X^* \setminus \{v\}$, set $\psi_{X^*}(u) := \min(\{1\} \cup \{\phi(w) : w \in O_{X^*}(u)\})$ and $\tilde{y}(u) := \max(0, \phi(u) - \psi_{X^*}(u))$. Because $u \in \partial_{D[X^*]}^-(X^* \cap Z(t)) \iff \psi_{X^*}(u) < t \le \phi(u)$, Fubini's identity on the finite step partition gives $\int_0^1 |\partial_{D[X^*]}^-(X^* \cap Z(t))|\,dt = \sum_{u \in X^* \setminus \{v\}} \tilde{y}(u)$. Moreover, $\tilde{y}$ is a valid fractional transversal of $\mathcal{H}_2^-(v; D[X^*])$: for any 2-path $u \to w \to v$ in $D[X^*]$, $v \in O_{X^*}(w)$ implies $\psi_{X^*}(w) = \phi(v) = 0$ so $\tilde{y}(w) = \phi(w) = \min(1, y(w))$, while either $u \notin I_{X^*}(v)$ (giving $\phi(u) = 1$ and $\tilde{y}(u) \ge 1 - \phi(w)$) or $u \in I_{X^*}(v)$ (giving $\psi_{X^*}(u) = \phi(v) = 0$ and $\tilde{y}(u) = \phi(u) = \min(1, y(u))$); in both cases $\tilde{y}(u) + \tilde{y}(w) \ge 1$. Hence $\sum_{u \in X^* \setminus \{v\}} \tilde{y}(u) \ge \tau^*(\mathcal{H}_2^-(v; D[X^*]))$. $\square$

---

### 1.3 All-$k$ Continuous Bellman–Ford Cut-Integral `(BF-Cut)` & Sharp $k=3$ Back-Arc Obstruction

We generalize the Choquet layer-cake construction to **arbitrary $k \ge 2$** using $k$-step Bellman–Ford dual potentials:

**Theorem 3 (All-$k$ Continuous Bellman–Ford Cut-Integral `(BF-Cut)`, ALL $k \ge 2$, ALL $d \ge 1$).**
Let $D$ be a `QFree(k)` digraph ($k \ge 2$) with minimum strong $s$-cut $V = X^* \sqcup S \sqcup Y^*$ ($E(Y^*, X^*) = \emptyset$). Fix any $v \in X^*$ and any fractional transversal $y : V \setminus \{v\} \to \mathbb{R}_{\ge 0}$ of $\mathcal{H}_k^-(v; D)$. For $1 \le r \le k - 1$ and $u \in V \setminus \{v\}$, define the $r$-step shortest-path weight to $v$:
$$p_r^D(u) \;:=\; \min\Bigl\{\sum_{j=1}^r y(u_j) \;:\; u = u_r \to u_{r-1} \to \dots \to u_1 \to v \text{ in } D\Bigr\} \quad (\text{or } +\infty \text{ if none}),$$
and define $\phi(v) := 0$, $\phi(u) := \min\bigl(\{1\} \cup \{p_r^D(u) : 1 \le r \le k - 1\}\bigr) \in [0, 1]$, and $Z(t) := \{u \in V : \phi(u) < t\}$ for $t \in (0, 1]$. Then:
1. **Universal Cut-Integral Lower Bound (ALL $k \ge 2$, finite sum over $\le |V| + 1$ thresholds):**
   $$\sum_{z \in V \setminus \{v\}} y(z) \;\ge\; \int_0^1 |\partial_D^-(Z(t))|\,dt \;\ge\; a_v \;+\; \int_0^1 |\partial_{D[X^*]}^-(X^* \cap Z(t))|\,dt \;+\; \int_0^1 \bigl(|\partial_D^-(X^* \cup Z(t))| - s\bigr)\,dt.$$
2. **Non-Spanning Far-Vertex Criterion (ALL $k \ge 2$):** If $\exists\, y^* \in Y^*$ with $\operatorname{dist}_D(y^*, v) \ge k + 1$ (equivalently, $\phi(y^*) = 1$ and $O_D(y^*) \cap Z(1) = \emptyset$), then $y^* \notin X^* \cup Z(t)$ and $y^* \notin \partial_D^-(X^* \cup Z(t))$ for every $t \in (0, 1]$, so $|\partial_D^-(X^* \cup Z(t))| \ge \kappa_{\mathrm{strong}}(D) = s$ pointwise for all $t \in (0, 1]$ and the third integral is $\ge 0$!
3. **Shortcut-Free Internal Transversal Lift (ALL $k \ge 2$):** Whenever no $u \in X^*$ attains $\phi(u) < 1$ via a path leaving $X^*$ — which is **automatic for $k = 2$ (arbitrary $e(X^*, S) \ge 0$) AND automatic for $k = 3$ whenever $e(X^*, S) = 0$ (complete or arbitrary incomplete join $S \to X^*$!)** — the induced internal weights $\tilde{y}(u) := \max\bigl(0,\; \phi(u) - \psi_{X^*}(u)\bigr)$ (where $\psi_{X^*}(u) := \min(\{1\} \cup \{\phi(w) : w \in O_{X^*}(u)\})$) form a valid fractional transversal of $\mathcal{H}_k^-(v; D[X^*])$, proving:
   $$\int_0^1 |\partial_{D[X^*]}^-(X^* \cap Z(t))|\,dt \;=\; \sum_{u \in X^* \setminus \{v\}} \tilde{y}(u) \;\ge\; \tau^*(\mathcal{H}_k^-(v; D[X^*])).$$

*Proof (6 lines).*
1. For any $z \in V \setminus \{v\}$, set $\psi(z) := \min(\{1\} \cup \{\phi(x) : x \in O_D(z)\})$. If $\psi(z) = 1$, then $\max(0, \phi(z) - \psi(z)) = 0 \le y(z)$. If $\psi(z) < 1$, pick $x \in O_D(z)$ with $\phi(x) = \psi(z) < 1$:
   - If $x = v$, then $z \to v$ is a 1-path, so $\phi(z) \le p_1^D(z) = y(z)$, giving $\phi(z) - \psi(z) = \phi(z) \le y(z)$.
   - Otherwise $\phi(x) = p_r^D(x)$ for some $1 \le r \le k - 1$ along a path $P : x \to \dots \to v$ of length $r$. Because $D$ is `QFree(k)`, $z \notin V(P)$ (else $z \to x \to \dots \to z$ is a cycle of length $\le r + 1 \le k$). Thus $z \to P$ is a simple $(r+1)$-path to $v$:
     - If $r \le k - 2$, then $\phi(z) \le p_{r+1}^D(z) \le y(z) + p_r^D(x) = y(z) + \psi(z)$.
     - If $r = k - 1$, then $z \to P$ is a $k$-path in $\mathcal{H}_k^-(v; D)$, so $y(z) + p_{k-1}^D(x) \ge 1 \ge \phi(z)$, hence again $\phi(z) - \psi(z) \le y(z)$.
   Summing over $z \in V \setminus \{v\}$ yields $\sum_z y(z) \ge \sum_z \max(0, \phi(z) - \psi(z)) = \int_0^1 |\partial_D^-(Z(t))|\,dt$.
2. Applying submodularity $|\partial_D^-(Z(t))| \ge |\partial_D^-(X^* \cap Z(t))| + (|\partial_D^-(X^* \cup Z(t))| - s)$ and noting $A_v \subseteq \partial_D^-(X^* \cap Z(t)) \setminus X^*$ for all $t \in (0, 1]$ (since $v \in X^* \cap Z(t)$ and $A_v \subseteq S$ is disjoint from $X^*$) proves (1).
3. Under the shortcut-free hypothesis (every $u \in X^*$ with $\phi(u) < 1$ attains $\phi(u)$ via a path $u = w_r \to w_{r-1} \to \dots \to w_1 \to v$ whose first step $w_{r-1}$ lies in $X^*$ — automatic for $k = 2$ with arbitrary $e(X^*, S) \ge 0$, and automatic for $k = 3$ whenever $e(X^*, S) = 0$, since $E(Y^*, X^*) = E(X^*, S) = \emptyset$ forces any 2-path $u \to w_1 \to v$ to have $w_1 \in X^*$), we first show $\tilde{y}(u) \ge y(u)$ for every $u \in X^* \setminus \{v\}$ with $\phi(u) < 1$:
   - If $r = 1$, then $v \in O_{X^*}(u)$ with $\phi(v) = 0$, so $\psi_{X^*}(u) = 0$ and $\tilde{y}(u) = \phi(u) = y(u)$.
   - If $2 \le r \le k - 1$, then $w_{r-1} \in O_{X^*}(u)$ gives $\psi_{X^*}(u) \le \phi(w_{r-1}) \le p_{r-1}^D(w_{r-1}) \le \sum_{i=1}^{r-1} y(w_i)$, so $\tilde{y}(u) \ge \phi(u) - \psi_{X^*}(u) \ge \bigl(y(u) + \sum_{i=1}^{r-1} y(w_i)\bigr) - \sum_{i=1}^{r-1} y(w_i) = y(u)$.
   Now take any internal $k$-path $u_k \to u_{k-1} \to \dots \to u_1 \to v$ in $D[X^*]$ (setting $u_0 := v$). Since $u_{j-1} \in O_{X^*}(u_j)$, we always have $\tilde{y}(u_j) \ge \phi(u_j) - \phi(u_{j-1})$.
   - If $\phi(u_m) = 1$ for some $m \in \{1, \dots, k\}$, telescoping yields $\sum_{j=1}^k \tilde{y}(u_j) \ge \sum_{j=1}^m (\phi(u_j) - \phi(u_{j-1})) = \phi(u_m) - \phi(v) = 1$.
   - Otherwise $\phi(u_j) < 1$ for every $j \in \{1, \dots, k\}$, so $\tilde{y}(u_j) \ge y(u_j)$ for every $j$, yielding $\sum_{j=1}^k \tilde{y}(u_j) \ge \sum_{j=1}^k y(u_j) \ge 1$.
   Hence $\tilde{y}$ is a valid fractional transversal of $\mathcal{H}_k^-(v; D[X^*])$, and Fubini on the finite step partition yields $\int_0^1 |\partial_{D[X^*]}^-(X^* \cap Z(t))|\,dt = \sum_{u \in X^* \setminus \{v\}} \tilde{y}(u) \ge \tau^*(\mathcal{H}_k^-(v; D[X^*]))$.
   **Sharpness of the First-Step-In-$X^*$ Hypothesis (Suite 2D):** At $k = 3$ with a single back-arc $u_3 \to z \to v$ ($z \in A_v \subseteq S$, $y(z) = 0$) alongside an internal 3-path $u_3 \to u_2 \to u_1 \to v$ ($y(u_3) = 0.5, y(u_2) = y(u_1) = 0.25$), $z \notin X^*$ prevents $z$ from lowering $\psi_{X^*}(u_3)$, so $\phi(u_3) = 0.5 = \psi_{X^*}(u_3) \implies \tilde{y}(u_3) = 0$ and $\sum_{j=1}^3 \tilde{y}(u_j) = 0.5 < 1.0$. Thus $e(X^*, S) = 0$ is sharp for the direct $\tilde{y}$ projection at $k = 3$ (while Parts (1)–(2) hold unconditionally for all $k \ge 2$ and all $e(X^*, S) \ge 0$, hitting exact equality on `G_54`, `G_78`, and `G_120` in Suite 2C). $\square$

---

### 1.4 Universal Far-$Y$ Menger Theorem (ALL $k \ge 2$, ALL $d \ge 1$, Arbitrary $e(X^*, S) \ge 0$)

To bypass the `(BF-Cut)` shortcut obstruction completely for $k \in \{3, 4\}$ (and ALL $k \ge 2$), we prove an unconditional integral + fractional packing theorem that requires **zero** shortcut-freeness and handles **complete or incomplete joins with arbitrary back-arcs $e(X^*, S) \ge 0$**:

**Theorem 4 (Universal Far-$Y$ Menger Theorem, ALL $k \ge 2$, ALL $d \ge 1$).**
Let $D$ be a `QFree(k)` digraph ($k \ge 2$) with minimum strong $s$-cut $V = X^* \sqcup S \sqcup Y^*$ ($E(Y^*, X^*) = \emptyset$). For every $v \in X^*$, define the **far-$Y$ set**:
$$F_Y^{(k)}(v) \;:=\; \bigl\{y \in Y^* \;:\; \operatorname{dist}_{D - X^*}(y, A_v) \ge k - 1\bigr\}.$$
Then:
1. **Out-Neighbor Inclusion:** $C_v = O_D(v) \cap Y^* \subseteq F_Y^{(k)}(v)$ (since any path from $y \in O_D(v)$ to $a \in I_D(v)$ of length $\le k - 2$ would close a cycle $v \to y \to \dots \to a \to v$ of length $\le k$, contradicting `QFree(k)`!).
2. **Vertex-Disjoint External $k$-Path Packing (3-Line Menger Proof):** There exist at least $m := \min\bigl(a_v,\; |F_Y^{(k)}(v)|\bigr) \ge \min(a_v, c_v)$ vertex-disjoint directed paths in $D - X^*$ from $F_Y^{(k)}(v)$ to $A_v$. Every such path has length $\ge k - 1$, so its final $k - 1$ arcs extended by $a \to v$ yield $m$ vertex-disjoint $k$-paths to $v$ completely disjoint from $X^* \setminus \{v\}$!
3. **Unconditional Integral & Fractional Lower Bounds (ALL $k \ge 2$, ALL $e(X^*, S) \ge 0$):**
   $$\nu(\mathcal{H}_k^-(v; D)) \;\ge\; \min\bigl(a_v, |F_Y^{(k)}(v)|\bigr) + \nu(\mathcal{H}_k^-(v; D[X^*])), \qquad \tau^*(\mathcal{H}_k^-(v; D)) \;\ge\; \min\bigl(a_v, |F_Y^{(k)}(v)|\bigr) + \tau^*(\mathcal{H}_k^-(v; D[X^*])).$$
4. **Immediate Zero-Back-Arc Corollary (ALL $k \ge 2$, Arbitrary Incomplete Join $S \to X^*$):** Whenever $e(X^*, S) = 0$, Theorem 2 guarantees $\exists\, v \in X^*$ with $c_v \ge a_v$, hence $|F_Y^{(k)}(v)| \ge c_v \ge a_v$, giving **full external packing $\nu_{\mathrm{ext}, k}(A_v; D - X^*) = a_v$** and $\tau^*(\mathcal{H}_k^-(v; D)) \ge a_v + \tau^*(\mathcal{H}_k^-(v; D[X^*]))$!

*Proof of (2).* Suppose for contradiction that a vertex set $T \subseteq V \setminus X^*$ of size $|T| < m \le \min(a_v, |F_Y^{(k)}(v)|)$ intersects every directed path from $F_Y^{(k)}(v)$ to $A_v$ in $D - X^*$. Since $|T| < |F_Y^{(k)}(v)|$, pick $y^* \in F_Y^{(k)}(v) \setminus T$, and set $R := T \cup (S \setminus A_v)$:
- Notice $|T \cap A_v| + |T \setminus A_v| = |T| < a_v$, and $|S \setminus A_v| = s - a_v$.
- Therefore $|R| = |T \setminus (S \setminus A_v)| + |S \setminus A_v| \le |T| + (s - a_v) < a_v + (s - a_v) = \mathbf{s = \kappa_{\mathrm{strong}}(D)}$!
- Moreover, $y^* \notin R$ (since $y^* \in Y^*$ and $y^* \notin T$) and $v \notin R$ (since $v \in X^*$).
- By $\kappa_{\mathrm{strong}}(D) = s$, $D - R$ contains a directed path $P$ from $y^*$ to $v$. Consider the first vertex $u \in X^*$ along $P$: its predecessor $w$ on $P$ must lie in $S \setminus R \subseteq A_v \setminus T$ (because $E(Y^*, X^*) = \emptyset$ and $S \setminus A_v \subseteq R$!), so the prefix of $P$ from $y^*$ to $w$ lies wholly inside $(D - X^*) - T$ and runs from $F_Y^{(k)}(v)$ to $A_v$, contradicting the choice of $T$! By Menger's theorem, there are $\ge m$ vertex-disjoint paths from $F_Y^{(k)}(v)$ to $A_v$ in $D - X^*$. $\square$

*Verified in Suite 2E:* Exact max-flow packing on `G_54` ($7 \ge 7$), `G_78` ($11 \ge 11$), `G_120` ($18 \ge 18$), `BackArc_k3_HUB14` ($11 \ge 11$), `BackArc_k4_d20_s17` ($16 \ge 16$), and `QFree3_SmallY10` ($0 \ge 0$, where $|Y^*|=10$ is 1-step adjacent to $A_v$, showing why $k=3$ with small $|Y^*|$ and large $e(X^*,S)$ still uses $X^*$ paths outside $D - X^*$!).

---

## 2. Wing B — Day-1 Kill-Test 5B: Mantel-TT-RMS Sign Obstruction, Extremal $G_{q+1}(r)$ Barrier, & Exact `q = 4` Wall Diagnosis

### 2.1 Brutally Honest Kill-Test 5B Verdict on Coupling Mantel-TT into `V79` Thm 3B (`+0.0000 d`!)

By Goodman's 3-line bound on any triangle-free (`QFree(3)`) digraph $H$ with $m$ vertices and $e$ arcs (viewing the underlying undirected graph, every triangle in $G_{\mathrm{undir}}$ is a transitive triangle in $H$!):
$$\mathrm{TT}(H) \;\ge\; \frac{e(4e - m^2)}{3m}.$$
On a surviving `q = 3` strong-cut profile at $s = 0.65 d$ ($x = y = 1.175 d$, $e(D[X^*]) \ge 0.63 d^2$), Goodman forces $\mathrm{TT}(D[X^*]) + \mathrm{TT}(D[Y^*]) \ge 0.407 d^3$, i.e. global transitive-triangle density $\tau_{\mathrm{TT}}(D) \ge 0.272$ (relative to $\frac{1}{2} n d^2 = 1.5 d^3$).

**Exact Sign Obstruction Proved (Verified in Suite 3A):**
In `V79` Thm 3B:
- **Thm 3B(i) (RMS TT-Defect):** A hypothetical `CH(q)` counterexample must satisfy $c_{\mathrm{rms}}/d > e^{-\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})}$, where $\phi_{\mathrm{TT}}$ is **strictly increasing** in $\tau_{\mathrm{TT}}$, so the survival threshold $e^{-\phi_{\mathrm{TT}}(\tau_{\mathrm{TT}})}$ is **strictly decreasing** in $\tau_{\mathrm{TT}}$.
- **Thm 3B(ii) (RMS Off-Arc Twin–TT Cancellation):** A hypothetical CE must satisfy $\lambda_{\mathrm{off}}^{\mathrm{rms}} > \frac{1 - \theta_{\mathrm{TT}}}{q - 2}(d - 1)$, whose RHS is **strictly decreasing** in $\theta_{\mathrm{TT}}$ (at $q = 3$, dropping from $1.000$ to $0.728$).

Therefore, forcing **higher** $\mathrm{TT}(D[X^*]) + \mathrm{TT}(D[Y^*])$ via Mantel/Goodman makes BOTH `V79` Thm 3B conditions **strictly easier** for a hypothetical counterexample to satisfy (consistent with the extremal circulant $C_{qd+1}^{1..d}$ having $\theta_{\mathrm{TT}} = 1$, $c_{\mathrm{rms}}/d = 2/3$!). **Verdict:** Coupling Mantel-TT into `V79` Thm 3B gives **`+0.0000 d`** strong-cut improvement.

### 2.2 Sharp Continuous Extremal Barrier: The $G_{q+1}(r)$ Family

**Proposition 1 (Sharp Continuous Normalized Cut-Flux Barrier).**
For every $q \ge 2$ and $r \ge 1$, let $m := q r + 1$, $d := (q + 1) r + 1 = m + r$, and let $G_{q+1}(r)$ consist of $q + 1$ vertex-disjoint blocks $B_0, \dots, B_q$ of size $m$, each inducing the `QFree(q)` circulant $C_m^{1..r}$, with complete directed joins $B_i \Rightarrow B_{i+1 \pmod{q+1}}$. Then:
1. $G_{q+1}(r)$ is doubly $d$-regular, `QFree(q)`, and has $N = (q + 1) m = q d + 1$ vertices (exact `CH(q)` extremal order!).
2. $S := B_0$, $X^* := B_1$, $Y^* := B_2 \cup \dots \cup B_q$ is a strong $s$-cut with:
   $$\frac{s}{d} \;=\; \frac{q r + 1}{(q + 1) r + 1} \;\xrightarrow{r \to \infty}\; \frac{q}{q + 1} \;=\; \begin{cases} \mathbf{0.7500} & (q = 3), \\ \mathbf{0.8000} & (q = 4). \end{cases}$$

*Consequence:* Because $N/d = q + 1/d \to q$, **no** normalized ($n \le q d$) cut-flux inequality can ever close strong cuts beyond **`0.7500 d`** ($q = 3$) or **`0.8000 d`** ($q = 4$) without exploiting the $O(1/d)$ integrality gap between $n \le qd$ and $n = qd + 1$. Note that this barrier matches Theorem 1's exact $|Y^*| \ge s$ threshold!

### 2.3 New `QFree(4)` 2-Step $W_X / W_Y$ Theorem & Honest Root-Cause Diagnosis of the `q = 4` Wall (`0.6149 d`)

We proved two new all-$d$ structural lemmas for `QFree(4)` (verified in Suite 5B–5C):
1. **`QFree(4)` 2-Step $W_X / W_Y$ `P21` Theorem (3 lines):** On any threshold partition $X = X_1 \sqcup X_2$, $Y = Y_1 \sqcup Y_2$ with $e(X_2, Y_2) = 0$ (forced by `QFree(3)`), let $W_X := \{w \in X_1 : O_D(w) \cap Y_2 \ne \emptyset\}$. Any arc $x \to w$ with $x \in X_2, w \in W_X$ extends via $w \to y \in Y_2$ and a common neighbor $z \in O_D(y) \cap I_D(x) \cap S$ to a **directed 4-cycle** $x \to w \to y \to z \to x$, contradicting `QFree(4)`! Thus $e(X_2, W_X) = 0$, so every $w \in W_X$ has $d_{D[X_1]}^-(w) \ge d - \theta s$. Applying `P21` iteratively to $W_X$ yields:
   $$c_{12} > 0 \;\implies\; |X_1| > (d - \theta s) + (1 - \alpha_4) \frac{c_{12}}{\min(d, |Y_2|)}, \qquad e(X_1, X_1) \ge (d - \theta s)\frac{c_{12}}{\min(d, |Y_2|)},$$
   with symmetric bounds on $W_Y \subseteq Y_1$ and all 5 border blocks in a 3-bin partition!
2. **`(3, 1)` `UHG-4` Dual Bound:** Pairing $|H_1| + |H_3| \le x(x - 1)$ with `P21` yields $(1 + \beta_4^2) e(H) < x(x - 1 - (1 + \beta_4) r)$ ($\beta_4 = 1 - \alpha_4$). Exact crossing analysis (Suite 5B) proves `(3, 1)` strictly beats `(2, 2)` iff $x / r > 2 / \alpha_4 = 7.2593$ (outside the strong-cut regime $x / r \approx 4.4$).

**Brutally Honest `q = 4` Wall Diagnosis (Suite 3C–3D):**
Even after adding 3-bin threshold partitioning, all 9-block $H_2$ disjointness bounds, `(FAS-Gap-Peel)`, `(P21-Peel)`, Clean-Core `UHG-4`, `(3, 1)` `UHG-4`, and the new $W_{ij}$ `P21` Theorem, the `q = 4` strong-cut ceiling remains **pinned at `0.6149 d` unconditional (`0.6277 d` minimal-CE)**.
- **Exact Structural Root Cause Proved:** At `q = 4, s = 0.615 d`, `UHG-4` allows $e(H) < \frac{x(x - 1 - 2r)}{2(1 - \alpha_4)}$. On the extremal circulant $C_{4r+1}^{1..r}$ ($x = 4r + 1$, exact $e = r(4r+1)$), `UHG-4` evaluates to $\frac{r(4r+1)}{1 - \alpha_4}$ — an exact **$\frac{\alpha_4}{1 - \alpha_4} = +38.0\%$ unconditional (`+33.3%` min-CE) phantom arc slack!** Suite 3C independently certifies this via **CP-SAT `OPTIMAL`** on `(n=9, r=2, d=5)`: true $\max e(H) = 18$ vs `UHG-4 = 24.85 (+38.0%)`.
- This `~0.33 d^2` phantom arc slack lets a phantom `c00`-only circulation route all cross-cut arcs through $X_0 \to Y_0$ (`c00 > 0`), completely evading all `QFree(3)`/`QFree(4)` cross-cut constraints. **Conclusion:** Breaking `0.6149 d` at $q = 4$ strictly requires tightening the **single-side irregular `UHG-4` edge ceiling** on `QFree(4)` digraphs with $\delta^-(H) \ge r$ (e.g., via flag-algebra / 4-step codegree bounds inside $D[X^*]$), not further cross-cut flux refinements.

---

## 3. Wing B — Target 5.2 Breakthrough: All-$d$ `QFree(3)` Strong-Cut Closure to `0.6775 d` Unconditional & `0.6805 d` Min-CE (100% Zero-LP, Zero-Float Exact-Integer Proof!)

### 3.1 Four New 3-Line All-$d$ Building-Block Theorems (Zero `OAI`, 100% Lean-Ready!)

Fix a doubly $d$-regular `QFree(3)` digraph $D$ on $n \le 3d$ vertices with strong $s$-cut $V = X \sqcup S \sqcup Y$ ($E(Y, X) = \emptyset$, WLOG $|X| \le |Y|$). Partition $X = X_1 \sqcup X_2$ and $Y = Y_1 \sqcup Y_2$ at threshold $\frac{1}{2} s$:
$$X_1 := \{x \in X : a_x \le \tfrac{1}{2} s\}, \quad X_2 := \{x \in X : a_x > \tfrac{1}{2} s\}, \qquad Y_1 := \{y \in Y : u_y \le \tfrac{1}{2} s\}, \quad Y_2 := \{y \in Y : u_y > \tfrac{1}{2} s\},$$
where $a_x := |I_D(x) \cap S|$ and $u_y := |O_D(y) \cap S|$. By `QFree(3)`, for every $x \in X_2$ and $y \in Y_2$, $|I_D(x) \cap S| + |O_D(y) \cap S| > s \implies \exists z \in S$ with $y \to z \to x$, hence **$e(X_2, Y_2) = 0$**!

Normalize all vertex counts by $d$ and arc counts by $d^2$: $\sigma := s/d$, $x_i := |X_i|/d$, $y_i := |Y_i|/d$, $\xi := x_1 + x_2$, $\eta := y_1 + y_2$, $a_i := e(S, X_i)/d^2$, $b_i := e(X_i, S)/d^2$, $u_i := e(Y_i, S)/d^2$, $v_i := e(S, Y_i)/d^2$, $c_{ij} := e(X_i, Y_j)/d^2$ ($c_{22} = 0$), $e_{ij} := e(X_i, X_j)/d^2$, $f_{ij} := e(Y_i, Y_j)/d^2$.

1. **Lemma A — `(FAS-Gap-Peel)` (3 lines, ALL $q \ge 3$, ALL $d \ge 1$):**
   Let $U \subseteq V$ ($|U| = m$) be any induced `QFree(q)` subgraph where every $v \in U$ has $d_{D[U]}^-(v) + d_{\mathrm{ext}}^-(v) \ge r$ (with $E_{\mathrm{ext}} = \sum_{v \in U} d_{\mathrm{ext}}^-(v)$). Order $U = (v_0, \dots, v_{m-1})$ to minimize backward arcs ($\mathrm{fas}(D[U])$). By `P15` (`q=3`, $\gamma = 1$) or `P64` (`q \ge 4`, $\gamma = 1/3$), $\mathrm{fas}(D[U]) \le \gamma(\binom{m}{2} - e(D[U]))$. Since vertex $v_i$ has at most $i$ forward in-neighbors in $U$, it needs $\ge \max(0, r - i)$ backward + external in-arcs:
   $$\gamma\left(\binom{m}{2} - e(D[U])\right) + E_{\mathrm{ext}} \;\ge\; \mathrm{fas}(D[U]) + E_{\mathrm{ext}} \;\ge\; \sum_{i=0}^{m-1} \max(0, r - i) \;\ge\; \frac{r^2 - (r - m)_+^2}{2} \;=:\; \mathrm{fgp}(m, r).$$
   Moreover, since $\binom{m}{2} = \frac{m^2 - m}{2} < \frac{m^2}{2}$, replacing $\binom{m}{2}$ by $\frac{1}{2} m^2$ is **strictly conservative for every integer $d \ge 1$**! (Verified for all $d = 1..150$ in Suite 4C.)

2. **Lemma B — `(P21-Peel)` (4 lines, ALL $q \ge 3$, ALL $d \ge 1$):**
   Iteratively peeling minimum in-degree vertices of $U \subseteq X$ (each having $d_{D[U']}^-(v) < \alpha_q |U'|$ by `P17`/`P21`) gives $e(X \setminus U, U) > \frac{(r - \alpha_q |U|)_+^2}{2(1 - \alpha_q)}$.

3. **Lemma C — Sub-Block `QFree(3)` Cross-Arc Coupling (3 lines, ALL $d \ge 1$):**
   For every arc $x \to y$ with $x \in X_2, y \in Y_1$, `QFree(3)` forces $a_x + u_y \le s$, i.e. $(s - a_x) + (\frac{1}{2} s - u_y) \ge \frac{1}{2} s$. Summing over all $c_{21} d^2$ arcs $(x, y) \in E(X_2, Y_1)$ and using $d_{Y_1}^+(x) \le \min(d, |Y_1|) = M_1 d$ and $d_{X_2}^-(y) \le \min(d, |X_2|) = M_2 d$ (where **both** $M_1 = y_1$ and $M_1 = 1$, and **both** $M_2 = x_2$ and $M_2 = 1$, are globally valid without case splits!):
   $$M_1 a_2 + M_2 u_1 + \tfrac{1}{2} \sigma c_{21} \;\le\; \sigma M_1 x_2 + \tfrac{1}{2} \sigma M_2 y_1 \qquad (\text{SubQ3}_{21}),$$
   and symmetrically for $E(X_1, Y_2)$ with $M_1' \in \{y_2, 1\}, M_2' \in \{x_1, 1\}$:
   $$M_1' a_1 + M_2' u_2 + \tfrac{1}{2} \sigma c_{12} \;\le\; \tfrac{1}{2} \sigma M_1' x_1 + \sigma M_2' y_2 \qquad (\text{SubQ3}_{12}).$$

4. **Lemma D — Exact Zero-Internal-Arc Cancellation Identities (`CAP-X2`, `MAGIC-X2`, `SUPER-MAGIC-X2`, 3 lines each, ALL $d \ge 1$):**
   Eliminating **all 12 internal and back-arc variables** $(e_{ij}, f_{ij}, b_i, v_i)$ identically via flow balance, `QFree(2)` caps ($a_2 + b_2 \le \sigma x_2$, $e_{12} + e_{21} \le x_1 x_2$), and `(FAS-Gap-Peel)` on $X_2$ ($\frac{1}{2} x_2^2 - e_{22} + e_{12} \ge \mathrm{fgp}(x_2, 1 - \sigma)$):
   - **`CAP-X2`:** $a_2 - c_{21} = b_2 + e_{21} - e_{12} \le (\sigma x_2 - a_2) + (x_1 - a_1) \implies \mathbf{a_1 + 2 a_2 - c_{21} \le x_1 + \sigma x_2}$.
   - **`MAGIC-X2`:** Adding out-balance ($b_2 + e_{21} + e_{22} + c_{21} = x_2$) to `(FAS-Gap-Peel)` gives $b_2 + (e_{12} + e_{21}) + c_{21} \ge x_2 - \frac{1}{2} x_2^2 + \mathrm{fgp}(x_2, 1 - \sigma)$; plugging $b_2 \le \sigma x_2 - a_2$ and $e_{12} + e_{21} \le x_1 x_2$ gives:
     $$\mathbf{a_2 - c_{21} \;\le\; -\psi_{x_2}}, \qquad \psi_{x_2} := x_2\bigl(1 - \sigma - x_1 - \tfrac{1}{2} x_2\bigr) + \mathrm{fgp}(x_2, 1 - \sigma).$$
   - **`SUPER-MAGIC-X2`:** Adding $b_2 \le \sigma x_2 - a_2$ and $b_2 \le b_1 + b_2 = a_1 + a_2 - (c_{11} + c_{12} + c_{21})$ cancels $a_2$ identically ($2 b_2 \le \sigma x_2 + a_1 - c_{11} - c_{12} - c_{21}$); substituting into $2 \times (\text{out-balance} + \text{FGP})$ gives:
     $$\mathbf{-a_1 + c_{11} + c_{12} - c_{21} \;\le\; \mathrm{sm}_{x_2}}, \qquad \mathrm{sm}_{x_2} := x_2(\sigma + 2 x_1 + x_2 - 2) - 2\,\mathrm{fgp}(x_2, 1 - \sigma).$$
   Exact $X \leftrightarrow Y$ symmetry gives `CAP-Y2`, `MAGIC-Y2`, `SUPER-MAGIC-Y2`. Together with `UHG-3` ($a_1 + a_2 \ge a_{\mathrm{uhg}}(\xi, \sigma)$, $u_1 + u_2 \ge u_{\mathrm{uhg}}(\eta, \sigma)$), `e(S) >= 0` ($a_1 + a_2 + u_1 + u_2 - c_{11} - c_{12} - c_{21} \le \sigma$), `GlobQ3`, and `2a - c <= s*xi` / `2u - c <= s*eta`, this yields a **7-variable linear system** in $(a_1, a_2, u_1, u_2, c_{11}, c_{12}, c_{21})$ whose every inequality is **strictly conservative for all finite integers $d \ge 1$**.

---

### 3.2 Zero-LP Explicit Cramer Polynomial Farkas Duals & 100% Exact-Integer Continuous Proof

To eliminate floating-point LP solvers AND interval dependency completely, we solved the active Farkas bases of the 7-variable system **symbolically in closed form** via Cramer's rule, obtaining **27 explicit non-negative polynomial Farkas duals** $\lambda^{(m)}(\sigma, x_1, x_2, y_1, y_2) \ge 0$ (e.g., `D0` combining `CAP-X2 + SUPER-Y2 + SubQ3_21 + SubQ3_12 + (2a-c<=s*xi)` with $\lambda_8 = M_1' + 2 M_2' + \frac{1}{2}\sigma$, $\lambda_9 = M_1 + 2 M_2 + \frac{1}{2}\sigma$, its exact $\lambda_{12}=0$ bridge `D0Z12` where $C_{c_{12}} \equiv C_{c_{21}} \equiv \frac{1}{2}\sigma\lambda_9 - \lambda_7$, plus `D1`, `D4`–`D7`, `D10`–`D11`, `D13`, `UHG_X`, `UHG_Y`, `GLOBQ3`).

Key mathematical features of the exact-integer proof engine ([verify_s5_doubly_reg_cutatom.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave16_s5_doubly_reg_cutatom_window_closure/verify_s5_doubly_reg_cutatom.py), Suite 4):
1. **Exact Linear Polytope Coordinates** $(\sigma, d_{yx}, z, x_1, y_1)$ where $d_{yx} := \eta - \xi \ge 0$ and $z := 3 - \sigma - \xi - \eta \ge 0$, so $\xi = \frac{3 - \sigma - z - d_{yx}}{2}$ and $\eta = \frac{3 - \sigma - z + d_{yx}}{2}$ are degree-1 and both tight boundary faces are axis-aligned.
2. **Zero Interval-Cancellation & Kink-Free Duals:** Every identically-zero reduced cost $C_i \equiv 0$ is eliminated algebraically before expanding each polynomial into $\mathbb{Z}[\sigma, d_{yx}, z, x_1, y_1]$. For the single remaining nonzero reduced cost $C_k$, we certify $\min(P_{\mathrm{pos}}, P_{\mathrm{neg}}) > 0$ unconditionally across $C_k = 0$.
3. **Zero-Float Exact Arbitrary-Precision Python `int` Verification:** Clearing rational denominators turns every shifted polynomial $P_Z(c + h \odot u)$ on $[-1, 1]^5$ into an exact integer polynomial checked by 5-pass exact integer monotonicity pinning + exact parity bounding (`shift_and_lb_int`). Every single certified box is verified with **zero floating-point arithmetic** and **zero LP calls**.

**Theorem 5A (Unconditional All-$d$ `QFree(3)` Strong-Cut Closure — PROVED LIVE IN SUITE 4).**
Using the strictly conservative rational upper bound $\alpha_3 := \frac{3428}{10000} > 0.342701894$ (`P17`), **no** doubly $d$-regular `QFree(3)` digraph on $n \le 3d$ vertices ($d \ge 1$) has a strong $s$-cut with $s \le \mathbf{0.6775\,d}$:

| Exact Interval in $\sigma = s/d$ | Exact-Integer Boxes | Pruned | Reused | Wall Time (Exact-Int) | Status |
| :--- | ---: | ---: | ---: | ---: | :--- |
| $(0,\; \frac{2429}{4143} \approx 0.586290)$ | 0 (1-line algebra) | — | — | `0.00s` | **PROVED** ($2 L(\sigma) > 3 - \sigma$) |
| $[\frac{2429}{4143},\; 0.6404]$ | `21` | `2` | `19` | `0.05s` (`0.02s`) | **PROVED EXACT-INT** |
| $[0.6404,\; 0.6700]$ | `302` | `5` | `229` | `1.09s` (`0.39s`) | **PROVED EXACT-INT** |
| $[0.6700,\; 0.6750]$ | `1,762` | `65` | `932` | `7.86s` (`2.76s`) | **PROVED EXACT-INT** |
| $[0.6750,\; 0.6775]$ | `5,799` | `130` | `3,540` | `25.85s` (`10.32s`) | **PROVED EXACT-INT** |
| **Total Unconditional $[0,\; 0.6775]$** | **`7,884`** | **`202`** | **`4,720`** | **`34.85s` (`13.49s`)** | **100% PROVED ALL $d \ge 1$** |

**Theorem 5B (Minimal `CH(3)` Counterexample Strong-Cut Closure — PROVED LIVE IN SUITE 4).**
On any hypothetical minimal doubly $d$-regular `CH(3)` counterexample ($\alpha_3^{\mathrm{min}} = \frac{1}{3} < \frac{3428}{10000}$), Theorem 5A automatically covers $[0, 0.6775]$, and certifying the extension $[0.6775, 0.6805]$ at $\alpha_3 = 1/3$ takes **`5,307` exact-integer boxes** (`22.61s`, exact-int `9.10s`), proving **no** minimal doubly $d$-regular `CH(3)` counterexample on $n \le 3d$ vertices ($d \ge 1$) has a strong $s$-cut with $s \le \mathbf{0.6805\,d}$ (**`13,191` total exact-int boxes**).

*Independent Soundness Audit (Suite 4A & 4C):*
- Exact canonical $G_4(r)$ strong cut ($\sigma = 0.75, d_{yx} = 0.75, z = 0, x_1 = 0, y_1 = 0.75$) and feasible LP point ($\sigma = 0.685$): **0 false positives** across all 27 polynomial certificates.
- 50/50 random exact-int box lower bounds strictly $\le$ exact rational point evaluations.
- All 14 continuous inequalities verified strictly conservative for every discrete integer $d \in \{1, \dots, 150\}$.

---

## 4. Lean 4 DATG Formalization Blueprint (Zero `.lean` Edits Made)

Every theorem proved in this slot is **100% `OAI`-free** and directly formalizable in `LeanCH/DATG/` with standard Mathlib (`Finset`, `BigOperators`, `Rat`/`Int`, `nlinarith`):
1. **`LeanCH/DATG/CutAtomLift.lean` (Target 5.1 — ~180 LOC):**
   - `back_arc_conservation` (`Thm 2`, 10 lines via `Finset.sum_add_distrib`).
   - `submodular_inBoundary` + `full_subset_cut_atom_hall` + `choquet_tau_star_cut_atom_k2` (`Thm 1`, ~60 lines using `Finset.sort` on $\phi$-values — zero `MeasureTheory`!).
   - `bellman_ford_cut_integral` (`Thm 3`, ~60 lines via finite induction on $r \in \{1, \dots, k-1\}$).
   - `far_Y_menger_k` (`Thm 4`, ~50 lines via Mathlib vertex-Menger / `minCut` separator bound $|T \cup (S \setminus A_v)| < s$).
2. **`LeanCH/DATG/QFree3StrongCutClosure.lean` (Target 5.2 — ~250 LOC + certificate replay):**
   - `fas_gap_peel` (`Lemma A`, 25 lines using existing `P15` + `List.Perm` optimal ordering).
   - `sub_block_qfree3_cross_arc` (`Lemma C`, 25 lines via `Finset.sum_le_sum` on $X_2 \times Y_1$ and $X_1 \times Y_2$).
   - `cap_magic_supermagic_x2` (`Lemma D`, 40 lines pure `linarith` from degree balance + `fas_gap_peel`).
   - Exact-integer box certificate replay of our 27 explicit Cramer polynomials (`7,884` boxes for $0.6775 d$ unconditional; or `323` boxes in `< 1.1s` for a super-compact $0.6700 d$ Lean milestone, and `2,085` boxes for $0.6750 d$!).

## 5. Recommended Next-Wave Targets
1. **Breaking the `q = 4` Wall (`0.6149 d` $\to$ `0.70+ d`):** Attack the single-side irregular `UHG-4` `+38.0%` phantom arc slack directly (prove a tighter all-$d$ upper bound on $e(H)$ for `QFree(4)` digraphs on $x$ vertices with $\delta^-(H) \ge r$ and $\Delta^\pm(H) \le d$, beating $\frac{x(x-1-2r)}{2(1-\alpha_4)}$ by even 10–15% immediately unlocks our `W_{ij}` + 3-bin engine!).
2. **Closing the Remaining `q = 3` Strong-Cut Gap (`0.6775 d` $\to$ `0.7500 d`):** 3-bin threshold partitioning already pushes `q = 3` past `0.690 d`; approaching the exact `0.7500 d` $G_4(r)$ barrier requires tighter internal `UHG-3` bounds on irregular `X_1 \sqcup X_2` (eliminating `UHG-3`'s `+20%` phantom slack on $C_{3r+1}^{1..r}$).
3. **Live Gate 6 for $k \in \{3, 4\}$ with $e(X^*, S) > 0$:** Either eliminate $e(X^*, S) > 0$ on minimal cut atoms, or bound back-arc shortcut multiplicity into $A_v$ inside `(BF-Cut)`.

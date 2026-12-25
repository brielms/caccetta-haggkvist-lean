# Wave 15 Slot 6 — Analytic All-$q$ Host Tower Shatter, Mod-$(2q+1)$ Flow Go/No-Go, & Odd-$q$ `UNIF-TWIN-3` ($\implies$ Unrestricted `LiteralCH3`)

**Standalone Deterministic Verifier:** [verify_s6_shatter_uniftwin3.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave15_s6_analytic_shatter_and_uniftwin3/verify_s6_shatter_uniftwin3.py)  
**Verification Status:** `python -u -B -W error verify_s6_shatter_uniftwin3.py` $\implies$ `EXIT=0`, `0` warnings, runtime `29.58s`, ZERO `__pycache__/`, ZERO $G_8(4)$ construction or brute-force climbing.

---

## Executive Verdicts

| Target | Result / Verdict | Core Headline |
|---|---|---|
| **Part A1 (Analytic All-$q$ Host Tower Shatter)** | **100% PROVED ANALYTICALLY ($\forall q \ge 2$)** | (1) **8-line all-$q$ proof** of $\beta(G_k(q)) = \frac{2}{2q+1}$ for every $q \ge 2$ and $0 \le k \le 2q - 1$ via the uniform $R^{2q-1}$-orbit dual. (2) **Complete zero-gap analytic all-$q$ proof** of the single-orbit shatter $G_{2q}(q) \setminus O_{2q}^* = W_{2q} \to M_{2q} \to \operatorname{rev}(W_{2q})$ with $M_{2q}$ a strict DAG and zero-parameter functorial homomorphisms $h_{2q} : W_{2q} \to G_{2q-1}(q)$, $h_{2q}^* : \operatorname{rev}(W_{2q}) \to G_{2q-1}(q)$, hence **$\beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$ for EVERY $q \ge 2$** (verified on $G_4(2)$ `287v`, $G_6(3)$ `22,299v`, $G_7(4)$ `2,232v`, $G_8(5)$ `1,397v`, and all 24,795 shaving tuples for $q = 2..20$). |
| **Part A2 (Nonlinear Stationary-Flow $\times$ Mod-$(2q+1)$ Cohomology)** | **DECISIVE NO-GO (PARK ALL-DEPTH `Gate 1` COHOMOLOGY)** | Stationary flows localize 100% inside pure-`1` / pure-`2` subgraphs ($\delta_c \equiv 1$ or $2$, zero mod-$(2q+1)$ conflict): on $L^7(F_3(2))$ (`1,114/15,309`) and $L^7(F_4(2))$ (`19,197/147,456`) pure-`1` flows already hit the **exact full game values** $\theta^* = \frac{3}{7}$ and $\frac{4}{9} > \frac{2}{5}$; worse, even on **$\beta \ge \frac{1}{2}$ digraphs** ($K_3$ `2/3` at $k=3$, $C_5^{1,2,3}$ `3/5` at $k=1$, $C_6^{1,2,3}$ `1/2` at $k=3$), a pure-`1` flow matches the **exact uniform edge flow on $E(F)$**! Every cycle of length $L \ge q+1$ admits a valid integer winding individually. Park `Gate 1` cohomology and redeploy to `UNIF-TWIN-q` / `PB(k)` / Frontier III. |
| **Part B (Day-1 Kill-Tests: `UNIF-TWIN-3`, `BHG-TWIN(3)`, `CIRC-UNIF-3`, `UNIF-4-on-QF3`)** | **ALL 4 SURVIVE 100% (`0` VIOLATIONS)** | Zero violations across all `22/22` `QFree(3)` benchmarks (including brand-new **37-vertex SC Bare-$\Omega_3$ killer $D_{37}$**, 11$\times$ smaller than `Tree->C_7`!) + `10,000` random/asymmetric `QFree(3)` + `3,500`-step adversarial SA + `250` continuous boundary-SLSQP bases (`min = 1.000000`). Certified strict asymmetry $\rho(\Omega_3^{\mathrm{twin}}) < \frac{1}{n}\mathbf{1}^\top \Omega_3^{\mathrm{twin}}\mathbf{1}$ on `H_8`, `D_47`, `D21`, `OutTree->3xC_10`. Certified `MASTER-Q` LP failure (`20/80` for $\Omega_3^{\mathrm{twin}}$, `12/80` for $\Omega_4^{\mathrm{twin}}$). |
| **Part B (All-$\delta^+$ Unrestricted `LiteralCH3` Closures & Row-CS Wall Separation)** | **4 ALL-$\delta^+$ THEOREMS PROVED (`B1–B4`) + EXACT ROW-CS WALL SEPARATION** | Proved 4 all-$d$ unrestricted non-Eulerian `LiteralCH3` closures via `UNIF-PLUS-3` / `UNIF-TWIN-3` / `UNIF-4-on-QF3`: (B1) 6-line universal disjointness law closing **ALL TT-free `QFree(3)`** with sharp Mantel-variance $n \ge 4d + \mathrm{Var}(d^-)/d$ and **ALL $\mathrm{Var}(d^-) \ge \frac{d(d-1)}{2}$** (4$\times$ sharper than $q=4$); (B2) sharp $\lambda_{\mathrm{out}}, \lambda_{\mathrm{in}}, \lambda_2$ codegree laws; (B3) 5-line `UNIF-4-on-QF3` law closing **ALL `QFree(4)`** and bounded-$Q_4$ `QFree(3)` with zero TT assumptions; (B4) all-$d$ Arbitrary-Cyclic-$Z_j$ **Regular & Irregular Hub** closures all the way down to the literal extremal CH3 boundary **$d = 3r_j + 1$**! Discovered that symmetric `UNIF-4-on-QF3` **shatters** the single-graph $C_{3d+1}^{1..d}$ Row-CS wall (`34/35 < 1` for $\Omega_3^{\mathrm{twin}}$ vs exact `1` for $\Omega_4^{\mathrm{twin}}$ for ALL $d \ge 1$), hitting only a 2-graph wall on $\{C_4[C_4], C_7^{1,2}[C_4^1]\}$. |

---

# PART A — ANALYTIC ALL-$q$ HOST TOWER SHATTER & MOD-$(2q+1)$ FLOW GO/NO-GO

## Section A1: Complete Analytic All-$q$ Proof of $\beta(G_{2q-1}(q)) = \beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$ ($\forall q \ge 2$)

Fix any integer $q \ge 2$ and let $p := 2q + 1$. Let $G_0(q) := C_p^{1,2}$ (arcs $i \to i+1, i+2 \pmod p$) and $G_{k+1}(q) := R_{\mathrm{act}}(G_k(q))$, whose vertices are the nonempty maximal bicliques $(T, U)$ of $G_k(q)$ ($U = C^+_{G_k}(T)$, $T = C^-_{G_k}(U)$) with arcs $(T, U) \to (T', U') \iff U \cap T' \ne \emptyset$. Write the canonical order on $V(G_k(q))$ ($k \ge 1$) as
$$x \le y \;\iff\; T(x) \subseteq T(y) \;\iff\; U(y) \subseteq U(x),$$
and the Galois polarity maps $\ell(x) := (\downarrow x, N^+_{G_k}(x))$ and $r(x) := (N^-_{G_k}(x), \uparrow x)$ in $V(G_{k+1}(q))$ (valid for every $k \ge 1$ by Galois Polarity Rigidity `V74` Lemma B2, and at $k = 0$ with $\downarrow a = \uparrow a = \{a\}$). The dihedral automorphisms satisfy $\operatorname{rot}(i) = i + 1 \pmod p$, $\operatorname{rev}(i) = -i \pmod p$ on $G_0$, lifting to $\operatorname{rev}(T, U) = (\operatorname{rev}(U), \operatorname{rev}(T))$ (an order-reversing anti-automorphism with $\operatorname{rev}(\ell(x)) = r(\operatorname{rev}(x))$).

For any vertex $w \in G_m(q)$, define its recursive $G_0$-projections $\mathcal{T}_0(a) = \mathcal{U}_0(a) = \{a\}$, $\mathcal{T}_{m+1}(w) := \bigcup_{x \in T(w)} \mathcal{T}_m(x)$, $\mathcal{U}_{m+1}(w) := \bigcup_{y \in U(w)} \mathcal{U}_m(y)$. Since $m$ steps in $\{1, 2\}$ sum to $[m, 2m] \pmod p$, the $m$-step reachability digraph $G_0^m$ has allowed shift interval $[m, 2m] \pmod p$ (length $m + 1$) and forbidden shift interval $\mathrm{Forb}(G_0^m) = [2m + 1,\; p + m - 1] \pmod p$ of length $f_m := 2q - m$ (for $0 \le m \le 2q - 1$). Every $(T(w), U(w))$ projects to a biclique $(\mathcal{T}_m(w), \mathcal{U}_m(w))$ of $G_0^m$ (so $v - u \notin \mathrm{Forb}(G_0^m)$ for all $u \in \mathcal{T}_m(w), v \in \mathcal{U}_m(w)$).

---

### Theorem A1.1 (8-Line All-$q$ Proof of $\beta(G_k(q)) = \frac{2}{2q+1}$ for ALL $q \ge 2$, $0 \le k \le 2q - 1$)

**Proof.**
1. **Lower bound:** $x \mapsto \ell(x)$ is a digraph embedding $G_k(q) \hookrightarrow G_{k+1}(q)$ (if $x \to y$, then $y \in N^+(x) \cap \downarrow y = U(\ell(x)) \cap T(\ell(y))$), so $\beta(G_0(q)) \le \beta(G_1(q)) \le \dots \le \beta(G_{2q-1}(q))$. Since $G_0(q) = C_p^{1,2}$ is $2$-regular on $p$ vertices, $\beta(G_0(q)) = \frac{2}{p}$.
2. **Upper bound at $k = 2q - 1$:** Define $R^0(b) := b \in G_0(q)$ and $R^{m+1}(b) := r(R^m(b)) \in G_{m+1}(q)$. Since $r : G_{m-1} \to G_m$ is a digraph homomorphism ($x \to y \implies x \in U(r(x)) \cap T(r(y))$), $R^{m-1}(b-1), R^{m-1}(b-2) \in N^-_{G_{m-1}}(R^{m-1}(b)) = T(R^m(b))$, giving by immediate induction on $m \ge 0$:
   $$[b - 2m,\; b - m] \;\subseteq\; \mathcal{T}_m\bigl(R^m(b)\bigr) \qquad (\text{cyclic interval of length } m + 1 \text{ in } \mathbb{Z}_p).$$
   At $m = 2q - 2$: $[b - 4q + 4,\; b - 2q + 2] = [b + 6,\; b + 3] = \mathbb{Z}_p \setminus \{b + 4, b + 5\} \pmod p$ has size $2q - 1 = p - 2$.
3. Define the uniform probability vector $y := \frac{1}{p}\sum_{b \in \mathbb{Z}_p} \mathbf{e}_{R^{2q-1}(b)}$ on $V(G_{2q-1}(q))$. Take ANY vertex $v \in V(G_{2q-1}(q))$ and pick any $y_0 \in \mathcal{U}_{2q-1}(v)$. In $G_0^{2q-1}$, the unique forbidden shift is $2(2q-1) + 1 = 4q - 1 \equiv -3 \pmod p$, so $c := y_0 + 3 \notin \mathcal{T}_{2q-1}(v)$.
4. If $R^{2q-1}(b) \to_{G_{2q-1}} v$, then $U(R^{2q-1}(b)) = \uparrow R^{2q-2}(b)$ meets the downset $T(v)$, forcing $R^{2q-2}(b) \in T(v)$. Hence
   $$\mathbb{Z}_p \setminus \{b + 4, b + 5\} \;\subseteq\; \mathcal{T}_{2q-2}\bigl(R^{2q-2}(b)\bigr) \;\subseteq\; \mathcal{T}_{2q-1}(v) \;\subseteq\; \mathbb{Z}_p \setminus \{c\},$$
   which forces $c \in \{b + 4, b + 5\}$, i.e. $b \in \{c - 4, c - 5\}$ — at most **2** values of $b \in \mathbb{Z}_p$.
5. Thus $(A_{G_{2q-1}}^\top y)_v \le \frac{2}{p}$ for every $v \in V(G_{2q-1}(q))$, proving $\beta(G_{2q-1}(q)) \le \frac{2}{2q+1}$ (and hence $\beta(G_k(q)) = \frac{2}{2q+1}$ for ALL $0 \le k \le 2q - 1$). $\blacksquare$

> **Remark:** Unlike `V74`'s heavy-arc orbit-DAG test (`check_zp_dag`), Theorem A1.1 requires **zero** DAG structure on $G_{2q-1}(q)$ (remember $G_{2q-1}(q)$'s full $\mathbb{Z}_p$-orbit quotient is NOT a DAG because of $V_+ \to V_-$) and holds unconditionally for all $q \ge 2$ in 8 lines.

---

### Lemma A1.2 (Exact Level-$q$ Structure $G_q(q)$, Base Isomorphism $h_q$, & 4-Line Functorial Lift)

1. **Level $0 \le k \le q$:** For $0 \le m \le q$, $\mathrm{Forb}(G_0^m)$ has length $f_m = 2q - m \ge q$. Any maximal biclique $(A, B)$ of $G_0^m$ with $t \ge 2$ cyclic runs in $A$ must have every gap of $A$ containing at least one forbidden interval of length $f_m$, forcing $|A| \le p - t f_m \le (2q+1) - 2q = 1$, contradicting $t \ge 2$. By induction on $k = 0, \dots, q$, $G_k(q)$ consists precisely of the $(k+1)p$ interval vertices $v_k(a, s)$ ($a \in \mathbb{Z}_p$, $1 \le s \le k+1$) with:
   $$\mathcal{T}_k(v_k(a, s)) = [a, a + s - 1], \qquad \mathcal{U}_k(v_k(a, s)) = [a + s + k - 1,\; a + 2k],$$
   poset order $v_k(a, s) \le v_k(a', s') \iff [a, a+s-1] \subseteq [a', a'+s'-1]$, and arcs $v_k(a, s) \to_{G_k} v_k(a', s') \iff [a, a+s-1] \subseteq [a' - 2, a' + s' - 1]$ (equivalently $v_k(a, s) \le v_k(a' - 2, s' + 1)$ for $s' \le k$).
2. **Base Isomorphism $h_q$:** Define $W_q := \{v_q(a, s) : 1 \le s \le q\} = G_q(q) \setminus \{R^q(b)\}$ and $h_q : W_q \to G_{q-1}(q)$ by $h_q(v_q(a, s)) := v_{q-1}(a + 1, s)$. Then $h_q$ is a $\mathbb{Z}_p$-equivariant digraph **isomorphism** $G_q(q)[W_q] \xrightarrow{\sim} G_{q-1}(q)$ satisfying $h_q(w) \in U(w)$ for every $w \in W_q$ (since $\mathcal{U}_{q-1}(v_{q-1}(a+1, s)) = [a+s+q-1, a+2q-1] \subseteq [a+s+q-1, a+2q] = \mathcal{U}_q(v_q(a, s))$).
3. **4-Line Functorial Lift ($k \ge q$):** Define inductively for every $k \ge q$:
   $$W_{k+1} \;:=\; \bigl\{\,w \in G_{k+1}(q) \;:\; T(w) \subseteq W_k \;\text{ and }\; U(w) \cap W_k \ne \emptyset\,\bigr\},$$
   and $h_{k+1}(w) := (T', U') \in G_k(q)$ where $U' := C^+_{G_{k-1}}(h_k(T(w)))$ and $T' := C^-_{G_{k-1}}(U')$.
   - **Well-definedness:** Pick $y \in U(w) \cap W_k$. Every $x \in T(w) \subseteq W_k$ satisfies $x \to_{G_k} y \implies h_k(x) \to_{G_{k-1}} h_k(y)$, so $h_k(y) \in U' \ne \emptyset$; and $h_k(T(w)) \subseteq T' \ne \emptyset$, so $(T', U') \in V(G_k(q))$.
   - **Inclusion $h_{k+1}(w) \in U(w)$:** For every $x \in T(w)$, $h_k(x) \in U(x) \cap T'$, so $x \to_{G_k} h_{k+1}(w)$; hence $h_{k+1}(w) \in C^+_{G_k}(T(w)) = U(w)$.
   - **Homomorphism:** If $u \to_{G_{k+1}} v$ with $u, v \in W_{k+1}$, pick witness $z \in U(u) \cap T(v) \subseteq W_k$. For every $x \in T(u)$, $x \to_{G_k} z \implies h_k(x) \to_{G_{k-1}} h_k(z)$, so $h_k(z) \in U(h_{k+1}(u))$; and $z \in T(v) \implies h_k(z) \in h_k(T(v)) \subseteq T(h_{k+1}(v))$. Thus $h_{k+1}(u) \to_{G_k} h_{k+1}(v)$.
   - **Downset & Dual:** $W_k$ is a downset in $G_k(q)$ by 1-line induction ($u \le v \in W_{k+1} \implies T(u) \subseteq T(v) \subseteq W_k$ and $U(u) \supseteq U(v)$ meets $W_k$). By $\operatorname{rev}$-duality, $\operatorname{rev}(W_k)$ is an upset with $\operatorname{rev}(W_{k+1}) = \{w : U(w) \subseteq \operatorname{rev}(W_k),\; T(w) \cap \operatorname{rev}(W_k) \ne \emptyset\}$ and dual homomorphism $h_k^* := \operatorname{rev} \circ h_k \circ \operatorname{rev} : G_k[\operatorname{rev}(W_k)] \to G_{k-1}$ with $h_k^*(w) \in T(w)$. $\blacksquare$

---

### Theorem A1.3 (Master 7-Clause All-$q$ Induction on $O_k(s)$, $W_k$, $\operatorname{rev}(W_k)$, & $M_k$)

For $k \ge q$ and $1 \le s \le q + 1$, define the $\mathbb{Z}_p$-orbits $O_k(s) = \{o_k(a, s) : a \in \mathbb{Z}_p\} \subseteq V(G_k(q))$ recursively by:
$$o_q(a, s) := v_q(a, s), \qquad o_{k+1}(a, s) := r\bigl(o_k(a, s)\bigr) = \bigl(N^-_{G_k}(o_k(a, s)),\; \uparrow o_k(a, s)\bigr).$$
Let $I_k(a, s) := [a - 2(k-q),\; a + s - 1 - (k-q)] \pmod p$ (cyclic interval of length $s + k - q$) and $J_k(a, s) := [a + s + q - 1,\; a + 2q] \pmod p$ (cyclic interval of length $q + 2 - s$), and let $c_k := 1 + 2(k - q) \pmod p$. Define the triangular sub-posets
$$\operatorname{Tri}_k(a, s) := \bigl\{\, o_k(b, t) : 1 \le t \le s,\; b \in [a, a + s - t] \,\bigr\}, \qquad \operatorname{Tri}_k^{\ge 2}(a, s) := \bigl\{\, o_k(b, t) \in \operatorname{Tri}_k(a, s) : t \ge 2 \,\bigr\},$$
and the middle complement $M_k := V(G_k(q)) \setminus (W_k \cup \operatorname{rev}(W_k))$.

**Claim:** For **every** $q \ge 2$ and **every** $k \in \{q, q+1, \dots, 2q - 1\}$, ALL SEVEN properties hold simultaneously:
- **(P1 — Principal In-Neighborhoods):** $\forall\, 1 \le s \le q$, $N^-_{G_k}(o_k(a, s)) = \downarrow o_k(a - 2, s + 1)$ (and $\mathcal{T}_k(o_k(a, s)) = I_k(a, s)$, $\mathcal{U}_k(o_k(a, s)) = J_k(a, s)$).
- **(P2 — Exact Duality & Out-Neighborhoods):** $\forall\, 1 \le s \le 2q + 1 - k$, $\operatorname{rev}(o_k(a, s)) = o_k(c_k - a,\; 2q + 2 - k - s)$; and $\forall\, 2 \le s \le 2q + 1 - k$, $N^+_{G_k}(o_k(a, s)) = \uparrow o_k(a + 2, s - 1)$.
- **(HS — Universal Half-Space Law):** $\forall\, 1 \le t \le 2q + 1 - k$ and $\forall\, z \in G_k(q)$,
  $$z \le o_k(a, t) \iff \mathcal{T}_k(z) \subseteq I_k(a, t) \qquad\text{and}\qquad z \ge o_k(a, t) \iff \mathcal{U}_k(z) \subseteq J_k(a, t).$$
- **(P3 — Orbit Placement):** $O_k(s) \subseteq W_k$ for $1 \le s \le 2q - k$; $O_k(s) \subseteq \operatorname{rev}(W_k)$ for $2 \le s \le 2q + 1 - k$; $O_k(1) \cap \operatorname{rev}(W_k) = \emptyset$; and $O_k(2q + 1 - k) \cap W_k = \emptyset$.
- **(Tri — Triangular Downset Rigidity):** $\forall\, 2 \le s \le 2q + 1 - k$, $\downarrow o_k(a, s) \cap \operatorname{rev}(W_k) = \operatorname{Tri}_k^{\ge 2}(a, s)$ (and for $k > q$, $\{w \le o_k(a, s) : T(w) \cap \operatorname{rev}(W_{k-1}) \ne \emptyset\} = \operatorname{Tri}_k(a, s)$).
- **(Exit — Unique Exit Orbit):** $N^+_{G_k}(\operatorname{rev}(W_k)) \setminus \operatorname{rev}(W_k) = O_k(1)$ and $N^-_{G_k}(W_k) \setminus W_k = O_k(2q + 1 - k)$.
- **(Inter & DAG):** $W_k \cap \operatorname{rev}(W_k) = \bigcup_{s=2}^{2q - k} O_k(s)$, and $G_k(q)[M_k]$ is a strict DAG with $\operatorname{mpl}(G_k[M_k]) \le k - q - 1$.

**Proof (by induction on $k = q, \dots, 2q - 1$; zero circularity):**
- **Base case ($k = q$):** Every clause holds immediately on the explicit interval digraph $G_q(q)$ of Lemma A1.2: $W_q = G_q \setminus O_q(q+1)$, $\operatorname{rev}(W_q) = G_q \setminus O_q(1)$, $W_q \cap \operatorname{rev}(W_q) = \bigcup_{s=2}^q O_q(s)$, and $M_q = \emptyset$.
- **Inductive step ($k \to k + 1$, assuming $q \le k \le 2q - 2$):**
  1. **(P1)$_{k+1}$ (1 line):** For any $w \in G_{k+1}$ and $1 \le s \le q$:
     $$w \to_{G_{k+1}} o_{k+1}(a, s) \iff U(w) \cap N^-_{G_k}(o_k(a, s)) \ne \emptyset \stackrel{\text{(P1)}_k}{\iff} U(w) \cap \downarrow o_k(a-2, s+1) \ne \emptyset$$
     $$\stackrel{U(w)\text{ upset}}{\iff} o_k(a-2, s+1) \in U(w) \iff U(r(o_k(a-2, s+1))) \subseteq U(w) \iff w \le o_{k+1}(a-2, s+1).$$
     Moreover $\mathcal{T}_{k+1}(o_{k+1}(a, s)) = \mathcal{T}_k(o_k(a-2, s+1)) = I_k(a-2, s+1) = I_{k+1}(a, s)$ and $\mathcal{U}_{k+1}(o_{k+1}(a, s)) = \mathcal{U}_k(o_k(a, s)) = J_k(a, s) = J_{k+1}(a, s)$.
  2. **(P2)$_{k+1}$ (2 lines):** For $1 \le s \le 2q - k$, set $t := 2q + 2 - k - s \in [2, 2q + 1 - k]$ and $b := c_k - a$. Then $\operatorname{rev}(o_{k+1}(a, s)) = \ell(\operatorname{rev}(o_k(a, s))) = \ell(o_k(b, t))$ has $T(\ell(o_k(b, t))) = \downarrow o_k(b, t) \stackrel{\text{(P1)}_k}{=} N^-_{G_k}(o_k(b + 2, t - 1)) = T(o_{k+1}(b + 2, t - 1))$. Since $T$ uniquely determines a vertex $(T, C^+(T))$, $\operatorname{rev}(o_{k+1}(a, s)) = o_{k+1}((c_k + 2) - a,\; 2q + 2 - (k+1) - s)$. Applying $\operatorname{rev}$ to (P1)$_{k+1}$ yields $N^+_{G_{k+1}}(o_{k+1}(a, s)) = \uparrow o_{k+1}(a + 2, s - 1)$ for all $2 \le s \le 2q - k$.
  3. **(HS)$_{k+1}$ (3 lines):** For $1 \le t \le 2q - k$, $z \le o_{k+1}(a, t) \implies \mathcal{T}_{k+1}(z) \subseteq I_{k+1}(a, t)$ is immediate. Conversely, if $\mathcal{T}_{k+1}(z) \subseteq I_{k+1}(a, t) = I_k(a-2, t+1)$, then every $x \in T(z)$ satisfies $\mathcal{T}_k(x) \subseteq I_k(a-2, t+1)$, hence $x \le o_k(a-2, t+1)$ by (HS)$_k$ (valid since $t + 1 \le 2q + 1 - k$). Thus $T(z) \subseteq \downarrow o_k(a-2, t+1) = T(o_{k+1}(a, t))$, i.e. $z \le o_{k+1}(a, t)$. Applying $\operatorname{rev}$ via (P2)$_{k+1}$ yields $z \ge o_{k+1}(a, t) \iff \mathcal{U}_{k+1}(z) \subseteq J_{k+1}(a, t)$.
  4. **(P3)$_{k+1}$ (2 lines):** For $1 \le s \le 2q - (k+1)$, $T(o_{k+1}(a, s)) = \downarrow o_k(a-2, s+1) \subseteq W_k$ (since $W_k$ is a downset and $s+1 \le 2q-k$) and $o_k(a, s) \in U(o_{k+1}(a, s)) \cap W_k$, so $o_{k+1}(a, s) \in W_{k+1}$. Also $o_k(a, 1) \in U(o_{k+1}(a, 1)) \setminus \operatorname{rev}(W_k)$, so $o_{k+1}(a, 1) \notin \operatorname{rev}(W_{k+1})$. Applying $\operatorname{rev}$ via (P2)$_{k+1}$ gives the remaining two statements.
  5. **(Tri)$_{k+1}$ via Prefix/Suffix Shaving (6 lines):** Take any $1 \le s \le 2q - k$ and any $w \in G_{k+1}$ with $w \le o_{k+1}(a, s)$ and $T(w) \cap \operatorname{rev}(W_k) \ne \emptyset$. Then $T(w) \subseteq \downarrow o_k(a - 2, s + 1)$ and $\mathcal{T}_{k+1}(w) \subseteq I_k(a - 2, s + 1) \subseteq I_k(a - 2,\; 2q - k + 1) =: [L_*, R_*]$ (a cyclic interval of length $(2q - k + 1) + (k - q) = q + 1$). By (Tri)$_k$, $T(w) \cap \operatorname{rev}(W_k)$ contains some $o_k(c, 2) \in \operatorname{Tri}_k^{\ge 2}(a-2, s+1)$, with $I_k(c, 2) =: [L_0, R_0] \subseteq [L_*, R_*]$ of length $k - q + 2$. Let $[L_w, R_w] \subseteq [L_*, R_*]$ be the minimal sub-interval containing $\mathcal{T}_{k+1}(w)$ (so $L_w, R_w \in \mathcal{T}_{k+1}(w)$ and $[L_0, R_0] \subseteq [L_w, R_w] = I_k(c', r')$ for a unique $2 \le r' \le s + 1$ with $c' \in [a - 2, a + s - 1 - r']$). Take any $y \in U(w)$:
     - Since $o_k(c, 2) \in T(w)$, $o_k(c, 2) \to_{G_k} y$, so $y \ge o_k(c+2, 1)$ by (P2)$_k$, hence $\mathcal{U}_k(y) \subseteq J_k(c+2, 1) = [R_0 + k + 1,\; L_0 + 2k + 2]$ (length $q + 1$) by (HS)$_k$.
     - Since $T(w) \to_{G_k} y$, for every $u \in \mathcal{T}_{k+1}(w)$ and $v \in \mathcal{U}_k(y)$ we have $v - u \notin \mathrm{Forb}(G_0^{k+1}) = [2k + 3,\; p + k] \pmod p$ (length $f_{k+1} = 2q - 1 - k$).
     - Set $d_R := R_w - R_0 \ge 0$ and $d_L := L_0 - L_w \ge 0$. Since $R_* - L_* = q$ and $R_0 - L_0 = k - q + 1$, we have the **exact boundary contact inequality**:
       $$d_L + d_R \;\le\; (R_* - L_*) - (R_0 - L_0) \;=\; q - (k - q + 1) \;=\; 2q - 1 - k \;=\; f_{k+1}!$$
     - Consequently, the forbidden interval $R_w + \mathrm{Forb}(G_0^{k+1})$ cannot wrap past $R_0 + k + 1$ and shaves off the exact left prefix $[R_0 + k + 1,\; R_w + k]$ of length $d_R$ from $J_k(c+2, 1)$, while $L_w + \mathrm{Forb}(G_0^{k+1})$ shaves off the exact right suffix $[L_w + 2k + 3,\; L_0 + 2k + 2]$ of length $d_L$. Hence
       $$\mathcal{U}_k(y) \;\subseteq\; [R_w + k + 1,\; L_w + 2k + 2] \;=\; J_k(c' + 2,\; r' - 1) \;\stackrel{\text{(HS)}_k}{\implies}\; y \ge o_k(c' + 2,\; r' - 1).$$
     - Thus $U(w) \subseteq \uparrow o_k(c' + 2, r' - 1) = U(o_{k+1}(c' + 2, r' - 1))$, i.e. $w \ge o_{k+1}(c' + 2, r' - 1)$. Conversely, $\mathcal{T}_{k+1}(w) \subseteq [L_w, R_w] = I_{k+1}(c' + 2, r' - 1)$, so $w \le o_{k+1}(c' + 2, r' - 1)$ by (HS)$_{k+1}$. By antisymmetry, **$w = o_{k+1}(c' + 2, r' - 1) \in \operatorname{Tri}_{k+1}(a, s)$**! Restricting to $w \in \operatorname{rev}(W_{k+1})$ removes $t = 1$ by (P3)$_{k+1}$, yielding $\downarrow o_{k+1}(a, s) \cap \operatorname{rev}(W_{k+1}) = \operatorname{Tri}_{k+1}^{\ge 2}(a, s)$.
  6. **(Exit)$_{k+1}$ (6 lines):** Let $u \in \operatorname{rev}(W_{k+1})$ and $u \to_{G_{k+1}} v$ with $v \notin \operatorname{rev}(W_{k+1})$. Since $U(u) \subseteq \operatorname{rev}(W_k)$, any witness $x \in U(u) \cap T(v)$ lies in $T(v) \cap \operatorname{rev}(W_k) \ne \emptyset$. Hence $U(v) \nsubseteq \operatorname{rev}(W_k)$ (as $v \notin \operatorname{rev}(W_{k+1})$), while $U(v) \subseteq N^+_{G_k}(x) \subseteq \operatorname{rev}(W_k) \cup O_k(1)$ by (Exit)$_k$. Pick $o_k(a, 1) \in U(v) \cap O_k(1)$. Then $x \in N^-_{G_k}(o_k(a, 1)) \cap \operatorname{rev}(W_k) \stackrel{\text{(P1)}_k}{=} \downarrow o_k(a - 2, 2) \cap \operatorname{rev}(W_k) \stackrel{\text{(Tri)}_k}{=} \{o_k(a - 2, 2)\}$. Thus $\downarrow o_k(a - 2, 2) \subseteq T(v) \subseteq N^-_{G_k}(o_k(a, 1)) = \downarrow o_k(a - 2, 2)$, forcing $T(v) = T(o_{k+1}(a, 1))$, i.e. $v = o_{k+1}(a, 1) \in O_{k+1}(1)$! Conversely, $o_{k+1}(a - 2, 2) \in \operatorname{rev}(W_{k+1})$ points to $o_{k+1}(a, 1) \notin \operatorname{rev}(W_{k+1})$. Dualizing gives $N^-_{G_{k+1}}(W_{k+1}) \setminus W_{k+1} = O_{k+1}(2q - k)$.
  7. **(Inter)$_{k+1}$ & (DAG)$_{k+1}$ (5 lines):**
     - If $w \in W_{k+1} \cap \operatorname{rev}(W_{k+1})$, then $U(w) \subseteq \operatorname{rev}(W_k)$ meets $W_k$, so pick $y = o_k(a, s) \in U(w) \cap (W_k \cap \operatorname{rev}(W_k))$ ($2 \le s \le 2q - k$ by (Inter)$_k$). Then $w \le r(o_k(a, s)) = o_{k+1}(a, s)$, so $w \in \operatorname{Tri}_{k+1}^{\ge 2}(a, s)$ by (Tri)$_{k+1}$; since $w \in W_{k+1}$, (P3)$_{k+1}$ forbids $t = 2q - k$, leaving $w \in \bigcup_{t=2}^{2q - (k+1)} O_{k+1}(t)$.
     - If $u \to_{G_{k+1}} v$ with $u, v \in M_{k+1}$, take any witness $x \in U(u) \cap T(v) \subseteq G_k$. If $x \in \operatorname{rev}(W_k)$, then $T(v) \cap \operatorname{rev}(W_k) \ne \emptyset$ and $U(v) \subseteq N^+_{G_k}(x) \subseteq \operatorname{rev}(W_k) \cup O_k(1)$; if $U(v) \cap O_k(1) = \emptyset$ then $v \in \operatorname{rev}(W_{k+1})$, while if $o_k(a, 1) \in U(v)$ then the exact argument of Step 6 forces $v = o_{k+1}(a, 1) \in O_{k+1}(1) \subseteq W_{k+1}$, contradicting $v \in M_{k+1}$ in both cases! Dually $x \notin W_k$, so $x \in M_k$. Every path of length $L$ in $M_{k+1}$ therefore induces a witness path of length $L - 1$ in $M_k$, proving $\operatorname{mpl}(M_{k+1}) \le \operatorname{mpl}(M_k) + 1 \le k - q$ (and acyclicity, since $M_q = \emptyset$). $\blacksquare$

---

### Theorem A1.4 (All-$q$ Single-Orbit Shatter $\beta(G_{2q}(q) \setminus O_{2q}^*) = \frac{2}{2q+1}$ for EVERY $q \ge 2$)

**Proof.** Instantiate Theorem A1.3 at $k = 2q - 1$:
- By (Inter)$_{2q-1}$: $W_{2q-1} \cap \operatorname{rev}(W_{2q-1}) = \emptyset$, so $V(G_{2q-1}(q)) = W_{2q-1} \sqcup M_{2q-1} \sqcup \operatorname{rev}(W_{2q-1})$.
- By (Exit)$_{2q-1}$ and (P3)$_{2q-1}$: $N^+(\operatorname{rev}(W_{2q-1})) \setminus \operatorname{rev}(W_{2q-1}) = O_{2q-1}(1) \subseteq W_{2q-1}$ and $N^-(W_{2q-1}) \setminus W_{2q-1} = O_{2q-1}(2) \subseteq \operatorname{rev}(W_{2q-1})$. Therefore there are **ZERO** arcs $M_{2q-1} \to W_{2q-1}$ and **ZERO** arcs $\operatorname{rev}(W_{2q-1}) \to M_{2q-1}$, and by (P1)$_{2q-1}$+(Tri)$_{2q-1}$, the **ONLY** arcs from $\operatorname{rev}(W_{2q-1})$ to $W_{2q-1}$ are the exact $p$-matching $o_{2q-1}(a - 2, 2) \to o_{2q-1}(a, 1)$ ($a \in \mathbb{Z}_p$).
- Now pass to $G_{2q}(q) = R_{\mathrm{act}}(G_{2q-1}(q))$ and classify any vertex $w = (T(w), U(w)) \in V(G_{2q}(q))$:
  1. **Portal orbit $O_{2q}^*$ ($T(w) \cap \operatorname{rev}(W_{2q-1}) \ne \emptyset$ and $U(w) \cap W_{2q-1} \ne \emptyset$):** Pick $u \in T(w) \cap \operatorname{rev}(W_{2q-1})$ and $v \in U(w) \cap W_{2q-1}$. Since $u \to_{G_{2q-1}} v$, $(u, v)$ must be a matching arc $(o_{2q-1}(a - 2, 2), o_{2q-1}(a, 1))$. By (P1)$_{2q-1}$ and (P2)$_{2q-1}$,
     $$\downarrow u \subseteq T(w) \subseteq N^-(v) = \downarrow u, \qquad \uparrow v \subseteq U(w) \subseteq N^+(u) = \uparrow v,$$
     forcing $w = (\downarrow u, \uparrow v) = r(o_{2q-1}(a, 1)) = \ell(o_{2q-1}(a - 2, 2))$ uniquely! Hence **$O_{2q}^* = O_{2q}(1)$ is a single $\mathbb{Z}_p$-orbit of size $p = 2q + 1$**!
  2. **Remaining vertices $G_{2q}(q) \setminus O_{2q}^*$:** Partition into three disjoint sets:
     - $S_0 := \{w : T(w) \cap \operatorname{rev}(W_{2q-1}) = \emptyset,\; U(w) \cap W_{2q-1} \ne \emptyset\}$. Since $M_{2q-1} \to W_{2q-1}$ has zero arcs, every $x \in T(w)$ maps to $U(w) \cap W_{2q-1}$ and thus lies in $W_{2q-1}$; hence **$S_0 = W_{2q}$**! By Lemma A1.2(3), $h_{2q} : W_{2q} \to G_{2q-1}(q)$ is a digraph homomorphism.
     - $S_1 := \{w : T(w) \cap \operatorname{rev}(W_{2q-1}) \ne \emptyset,\; U(w) \cap W_{2q-1} = \emptyset\} = \operatorname{rev}(W_{2q})$, with dual homomorphism $h_{2q}^* : \operatorname{rev}(W_{2q}) \to G_{2q-1}(q)$.
     - $D := \{w : T(w) \cap \operatorname{rev}(W_{2q-1}) = \emptyset,\; U(w) \cap W_{2q-1} = \emptyset\} = M_{2q}$.
  3. **Zero backward arcs & DAG middle layer:**
     - $S_1 \to S_0$, $S_1 \to D$, and $D \to S_0$ all have **ZERO** arcs (any witness $x \in U(u) \cap T(v)$ would lie in $\operatorname{rev}(W_{2q-1}) \cap (W_{2q-1} \cup M_{2q-1}) = \emptyset$ or $(M_{2q-1} \cup \operatorname{rev}(W_{2q-1})) \cap W_{2q-1} = \emptyset$).
     - Every arc inside $D = M_{2q}$ has witness $x \in U(u) \cap T(v) \subseteq M_{2q-1}$; since $M_{2q-1}$ is a strict DAG with $\operatorname{mpl}(M_{2q-1}) \le q - 2$, **$D = M_{2q}$ is a strict DAG with $\operatorname{mpl}(D) \le q - 1$** (independent at $q = 2$ since $M_3(2) = \emptyset$, depth $1$ at $q = 3$ since $M_5(3)$ is independent).
  4. **Conclusion:** Since $G_{2q}(q) \setminus O_{2q}^* = S_0 \to D \to S_1$ with $D$ a DAG ($\beta(D) = 0$) and $S_0, S_1 \to G_{2q-1}(q)$,
     $$\frac{2}{2q+1} = \beta(G_0(q)) \;\le\; \beta\bigl(G_{2q}(q) \setminus O_{2q}^*\bigr) \;=\; \max\bigl(\beta(S_0),\; \beta(D),\; \beta(S_1)\bigr) \;\le\; \beta\bigl(G_{2q-1}(q)\bigr) \;=\; \frac{2}{2q+1}. \qquad \blacksquare$$

> **Exact Connection to Carbon A's $F$-Partition $(V_-, V_0, V_+)$ (Lemmas S1–S3):** By (Inter)$_{2q-2}$, the self-dual canonical $C_p^{1,2}$-orbit is literally $F := W_{2q-2} \cap \operatorname{rev}(W_{2q-2}) = O_{2q-2}(2) = \{f_a := o_{2q-2}(a, 2) : a \in \mathbb{Z}_p\}$ (with $f_{-2}$ fixed by $\operatorname{rev}$ and $\mathcal{T}_{2q-2}(f_{-2}) = [3, q+2]$). By (HS)$_{2q-1}$ and (P1)–(P2):
> - $f_a \in U(w) \iff w \le o_{2q-1}(a, 2) \iff \mathcal{T}_{2q-1}(w) \subseteq I_{2q-1}(a, 2)$ (interval of length $q+1$),
> - $f_a \in T(w) \iff w \ge o_{2q-1}(a+2, 1) \iff \mathcal{U}_{2q-1}(w) \subseteq J_{2q-1}(a+2, 1)$ (interval of length $q+1$).
> From these two equivalences alone: (i) $(|T(w) \cap F|, |U(w) \cap F|) = (1, 1)$ is impossible (an interval of length $q+1$ covering $\mathcal{T}_{2q-1}(w)$ forces $\mathcal{U}_{2q-1}(w)$ to contain a run of length $q$, and if $|T \cap F| = 1$ then $w$ hits a unique length-$(q+1)$ cover of $\mathcal{U}$, forcing $(2,1)$ or $(1,2)$); (ii) $V_0 = \{w : T \cap F = U \cap F = \emptyset\} = \{\max\text{-run}(\mathcal{T}), \max\text{-run}(\mathcal{U}) \le q-1\}$; (iii) $V_- \subseteq W_{2q-1}$ and $V_+ \subseteq \operatorname{rev}(W_{2q-1})$ (so $h_{2q-1}|_{V_-} : G_{2q-1}[V_-] \to G_{2q-2}$ gives the explicit equivariant homomorphism of Lemma S3); (iv) $U(w) \cap F$ is a contiguous cyclic interval on $V_-$; and (v) there are **0** bridges $V_+ \to V_0^+ \to V_-$ because any such path starts in $V_+ \subseteq \operatorname{rev}(W_{2q-1})$, cannot exit $\operatorname{rev}(W_{2q-1})$ into $V_0$ (since $O_{2q-1}(1) \subseteq V_-$), and can only exit into $O_{2q-1}(1) = \{\ell(f_a)\}$, which forces $f_a \in U(w_{\mathrm{last}})$, contradicting $w_{\mathrm{last}} \in V_0$.

### Exact Tower Verification Table (Block 1 of `verify_s6_shatter_uniftwin3.py`, `2.05s`)

| $q$ | $p$ | Level $2q-1$ Partition ($W \sqcup M \sqcup \operatorname{rev}(W)$) | $R^{2q-1}$ Dual $\max$ | $h_{2q-1}$ Bad Arcs | $V_+ \to V_0^+ \to V_-$ Bridges | Level $2q$ Shatter ($W_{2q} \to M_{2q} \to \operatorname{rev}(W_{2q}) \sqcup O_{2q}^*$) |
|---:|---:|---|---:|---:|---:|---|
| `2` | `5` | $G_3(2)$ (`30v`): `15 / 0 / 15` | `2/5` | `0` | `0` | $G_4(2)$ (`287v`): `85 -> 112 (indep) -> 85`, $|O_4^*| = 5$, `0` back arcs, `h_4` `0` bad |
| `3` | `7` | $G_5(3)$ (`196v`): `84 / 28 / 84` | `2/7` | `0` | `0` | $G_6(3)$ (`22,299v`): `2625 -> 17042 (DAG d=1) -> 2625`, $|O_6^*| = 7$, `0` back arcs, `h_6` `0` bad (`170,107` arcs) |
| `4` | `9` | $G_7(4)$ (`2,232v`): `567 / 1098 / 567` | `2/9` | `0` | `0` | **Analytically proved by Thm A1.4** ($G_8(4)$ strictly NOT built!) |
| `5` | `11` | $G_5..G_8(5)$ (`1,397v` at $k=8$): all 9 clauses verified | $\checkmark$ | `0` (`h_8`) | — | **Analytically proved by Thm A1.4** |

---

## Section A2: Nonlinear Stationary-Flow $\times$ Exact Mod-$(2q+1)$ Integer Cohomology — Go/No-Go Test

**Question (`Target A2`):** Given `W60` + `D72`, must a stationary Markov flow $\mu$ on $L^k(F)$ with $\beta(F) > \frac{1}{q}$ (or even $\beta(F) > \frac{2}{2q+1}$) assign strictly positive probability to a mod-$(2q+1)$ integer-winding conflict, or can stationary flows localize purely inside the pure-`1` / pure-`2` SCCs with zero mod-$(2q+1)$ obstruction?

### Theorem A2.1 (Three-Point Obstruction to Stationary-Flow $\times$ Mod-$(2q+1)$ Cohomology)
1. **Zero Single-Cycle Obstruction on `QFree(q)`:** For **every** $q \ge 2$ ($p = 2q + 1$) and **every** cycle length $L \ge q + 1$, setting $W := \lceil L / p \rceil \ge 1$ satisfies $L \le p W \le 2L$ (for $q + 1 \le L \le p$, $W = 1$ gives $L \le p \le 2q + 2 \le 2L$; for $L \ge p + 1$, $p W \le L + 2q < 2L$). Hence no individual cycle in $L^k(F)$ of a `QFree(q)` digraph EVER triggers a mod-$(2q+1)$ integrality conflict (verified for all $q \in [2, 12]$, $L \in [q+1, 200]$).
2. **Exact Pure-`1` & Pure-`2` Game-Value Localization on $L^7(F_3(2))$ and $L^7(F_4(2))$:**
   - On $L^7(F_3(2))$ (`15,309` walks, fresh CaDiCaL SAT): the Pure-`1` SCC (`1,114` walks, `2,015` edges) and Pure-`2` SCC (`785` walks, `1,287` edges) BOTH cover 100% of $V(F_3(2))$ (`7/7`) and $E(F_3(2))$ (`21/21`), and HiGHS LP certifies stationary flows supported **100% inside Pure-`1` (and separately Pure-`2`)** achieving the **exact full game value $\theta^* = \frac{3}{7} = 0.42857143 > \frac{2}{5}$** with exact uniform vertex marginal $\mathbf{1}/7$ and **ZERO mod-5 winding conflict**!
   - On $L^7(F_4(2))$ (`147,456` walks, expanded from `V74`'s exact 144-entry witness `F4_K7_L2_TO_G5`): the Pure-`1` SCC (`19,197` walks, `50,069` edges) and Pure-`2` SCC (`5,258` walks, `10,930` edges) BOTH cover 100% of $V(F_4(2))$ (`9/9`) and $E(F_4(2))$ (`36/36`), and HiGHS LP certifies stationary flows supported **100% inside Pure-`1` (and separately Pure-`2`)** achieving the **exact full game value $\theta^* = \frac{4}{9} = 0.44444444 > \frac{2}{5}$** with **ZERO mod-5 winding conflict**! (Pure-`1` even achieves minimum edge marginal `0.024242` = `87.3%` of uniform `1/36 = 0.027778` across all 36 arcs!)
3. **Catastrophic Pure-`1` Uniform-Edge-Flow Localization EVEN ON $\beta \ge \frac{1}{2}$ Digraphs:**
   To test whether requiring the exact uniform edge marginal $\frac{1}{|E(F)|}$ on $E(F)$ rescues cohomology for $\beta(F) \ge \frac{1}{2}$, we solved the exact mixed-integer flow-phase MILP on $L^k(F)$ for $K_3$ ($\beta = 2/3$), $C_5^{1,2,3}$ ($\beta = 3/5$), and $C_6^{1,2,3}$ ($\beta = 1/2$):
   - **`K_3` ($\beta = 2/3$) on $L^3(K_3)$ (`24` walks):** `kOptimal` — admits a pure-`1` subgraph ($\delta_c \equiv 1 \pmod 5$, every cycle $\equiv 0 \pmod 5$) carrying a stationary flow projecting to the **EXACT uniform edge flow** on $E(K_3)$!
   - **`C_5^{1,2,3}` ($\beta = 3/5$) on $L^1(C_5^{1,2,3})$ (`15` walks):** `kOptimal`!
   - **`C_6^{1,2,3}` ($\beta = 1/2$) on $L^3(C_6^{1,2,3})$ (`162` walks):** `kOptimal`!
   - *Structural cause:* Any strongly connected aperiodic digraph $F$ has a $p$-cyclic cover $F \times C_p^1$ carrying $\bar\mu \times \mathrm{Unif}(C_p^1)$ with pure-`1` winding; a $k$-walk prefix inside $L^k(F)$ encodes the phase $\mathbb{Z}_p$ deterministically at $k \le 3$! Meanwhile, forcing *full support* on all of $L^k(F)$ (e.g., lifted Markov chain $\mu_P^{(k)}$) simply reduces back to the global discrete CSP $L^k(F) \to C_{2q+1}^{1,2}$ while its linear winding expectation $\mathbb{E}_\mu[\delta_c] \in [1, 2]$ loses integrality completely.

### Part A2 Brutally Honest Verdict: **DECISIVE NO-GO**
All-depth `Gate 1` stationary-flow $\times$ mod-$(2q+1)$ integer cohomology has **no viable separation mechanism**: localized stationary flows collapse completely into pure-`1` subgraphs even on $\beta = 2/3$ digraphs, while full-support Markov lifts add zero algebraic leverage over global CSP feasibility. **Park all-depth `Gate 1` cohomology** (banking Theorem A1.4's complete all-$q$ shatter) and **redeploy to `UNIF-TWIN-q` / `PB(k)` / Frontier III**.

---

# PART B — ODD-$q$ `UNIF-TWIN-3` & `UNIF-4-on-QF3` ($\implies$ UNRESTRICTED `LiteralCH3` IN 2 LINES)

For any finite `QFree(3)` digraph $D = (V, E)$ with $|V| = n$, adjacency matrix $A$, $\delta^+(D) = d$, and $H_2(D) := \mathbf{1}[A + A^2 > 0] \setminus I$, define:
- **Asymmetric Twin Operator (`UNIF-TWIN-3`):** $\Omega_3^{\mathrm{twin}}(D) := \mathbf{1}[I + H_2(D) + A^\top + AA^\top + A^\top A > 0]$,
- **One-Sided Out-Twin Operator (`UNIF-PLUS-3`):** $\Omega_3^+(D) := \mathbf{1}[I + H_2(D) + A^\top + AA^\top > 0] \le \Omega_3^{\mathrm{twin}}(D)$,
- **Symmetric-Union Operator (`UNIF-4-on-QF3`):** $\Omega_4^{\mathrm{twin}}(D) := \mathbf{1}[I + H_2(D) + H_2(D)^\top + AA^\top + A^\top A > 0] \ge \Omega_3^{\mathrm{twin}}(D)$.

**2-Line Bridge to Unrestricted `LiteralCH3`:** Since every entry of $\Omega_3^+(D) \le \Omega_3^{\mathrm{twin}}(D) \le \Omega_4^{\mathrm{twin}}(D)$ is in $\{0, 1\}$, we have $\Omega \le J_n$, so
$$\mathbf{1}^\top \Omega(D)\mathbf{1} \;\ge\; (3\delta^+(D) + 1)n \;\implies\; n^2 = \mathbf{1}^\top J_n \mathbf{1} \ge (3\delta^+(D) + 1)n \;\implies\; n \ge 3\delta^+(D) + 1!$$
Moreover, **every** finite `QFree(3)` digraph $D$ trims to a $d$-out-regular spanning `QFree(3)` subdigraph without increasing $\Omega$ or decreasing $n$ or $\delta^+(D) = d$.

---

## Section B1: Mandatory Day-1 Brutal Kill-Test Audit (All 4 Variants Survive 100%)

We tested all four conjectures — Asymmetric `UNIF-TWIN-3` ($\frac{1}{n}\mathbf{1}^\top \Omega_3^{\mathrm{twin}}\mathbf{1} \ge 3d+1$), Spectral `BHG-TWIN(3)` ($\rho(\Omega_3^{\mathrm{twin}}) \ge 3d+1$), Continuous `CIRC-UNIF-3` / `CIRC-BHG-3` (with boundary faces $w_i = 0$ via SLSQP + coordinate perturbation), and Symmetric-Union `UNIF-4-on-QF3` / `CIRC-UNIF-4-on-QF3` — across:
1. **22 `QFree(3)` Benchmarks** (all required Wave 13/14 walls + `TwoEar` $\mathbb{Z}_2$-cover `12v` & `524v` blowup + `OutTree->3xC_10` + `InStar` + `C_4[C4free-bip]` + **two brand-new SC cyclic-$Z_j$ Bare-$\Omega_3$ killers**: **$D_{37}$** ($d=8$, 11$\times$ smaller than `Tree->C_7`!) and **$D_{47}$** ($d=10$, $Q_4 = 0$)!):
   - **ZERO violations** on all 4 variants: `min UNIF3 = 1.000000`, `min BHG3 = 1.000000`, `min UNIF4 = 1.000000`, `min BHG4 = 1.000000` (equality attained on $C_4^1, C_7^{1,2}, C_4[C_4]$; on $C_8^{1,2}[C_4^1]$, `UNIF3 = 1.00000` while `UNIF4 = 8/7 = 1.14286`!).
   - **New 37-vertex SC Bare-$\Omega_3$ Killer $D_{37}$ ($d = 8$, sizes `[8, 8, 7, 6, 8]` with internal $C_8^1$ on $B_1$ and $C_7^{1,2}$ on $B_2$):** Bare $\Omega_3 = 923 / 925 = 0.99784 < 1$ (**KILLED**), while `UNIF-PLUS-3` = `UNIF-TWIN-3` = $1097 / 925 = 1.18595$, and `UNIF-4-on-QF3` = $1369 / 925 = 37^2 / 925 = 1.48000$ ($\Omega_4^{\mathrm{twin}}(D_{37}) = J_{37}$ identically!). Similarly $D_{47}$ ($d = 10$, $Q_4 = 0$) kills Bare $\Omega_3$ at $1455/1457 = 0.99863 < 1$, while `UNIF3 = 1769/1457 = 1.21414`, `BHG3 = 1.21411` (strictly $< \text{UNIF3}$!), and `UNIF4 = 2209/1457 = 1.51613` ($= J_{47}$!).
2. **`10,000` Random/Asymmetric `QFree(3)` + `3,500`-Step Adversarial SA + `250`-Base Continuous QP (`CIRC-UNIF-3`, `CIRC-BHG-3`, `CIRC-UNIF-4`):**
   - **ZERO violations** across every single test (`rand mins = (UNIF3: 1.000000, BHG3: 1.000000, UNIF4: 1.142857)`; `CIRC mins = (1.000000, 1.000000, 1.000000)`).
   - **Strict Asymmetry Separation Certified:** Unlike even $q = 4$ (where $\rho(\Omega_4^{\mathrm{twin}}) \ge \frac{1}{n}\mathbf{1}^\top \Omega_4^{\mathrm{twin}}\mathbf{1}$ automatically by Rayleigh quotient), at odd $q = 3$ we verified strict $\rho(\Omega_3^{\mathrm{twin}}) < \frac{1}{n}\mathbf{1}^\top \Omega_3^{\mathrm{twin}}\mathbf{1}$ on `D21(2,7)` (`1.29133 < 1.29167`), `OutTree->3xC_10` (`1.08033 < 1.08824`), `D_47` (`1.21411 < 1.21414`), and continuously on `H_8` (`CIRC-BHG-3 = 1.09272 < CIRC-UNIF-3 = 1.09409 < CIRC-UNIF-4 = 1.37037`).
   - **`MASTER-Q` Linear-Dominance Failure Audit:** Linearizing $w^\top \Omega_s w \ge (\mathbf{1}^\top w)\min((I+3A)w)$ via entrywise dominance $\Omega_s \ge \frac{c}{2}(\mathbf{1} u^\top + u \mathbf{1}^\top)$ ($u = (I+3A)^\top y$) fails (`< 1`) on `20/80` random `QFree(3)` bases for $\Omega_3^{\mathrm{twin}}$ and `12/80` for $\Omega_4^{\mathrm{twin}}$ (and gives `0` on `H_8`, `C_5^1`, `Path5->C_4`), confirming that genuine combinatorial/quadratic cancellation is required.

---

## Section B2: Four All-$\delta^+$ Structural Theorems Closing Unrestricted Non-Eulerian `LiteralCH3`

Let $D = (V, E)$ be any $d$-out-regular `QFree(3)` digraph ($|V| = n$, $d \ge 1$). Write:
- $N_2^+ := \{(u, v) \in V^2 \setminus (I \cup E) : (A^2)_{uv} > 0\}$ (pairwise disjoint from $I, E, E^\top$ by `QFree(3)`!),
- $T_3(D) := \sum_{u \to v} (A^2)_{uv} = \sum_{u \to v} (AA^\top)_{uv} = \sum_{u \to v} (A^\top A)_{uv} = \sum_{u \in V} e(D[N^+(u)]) \le n \binom{d}{2}$, $\theta(D) := \frac{T_3(D)}{n d^2} \le \frac{d-1}{2d}$,
- $Q_4(D) := |N_2^+ \cap (N_2^+)^\top|$ (number of ordered opposite pairs on directed 4-cycles; $Q_4 = 0$ on `QFree(4)`),
- $\mathrm{Var}(d^-) := \frac{1}{n}\sum_{v \in V} (d^-(v) - d)^2$, $\lambda_{\mathrm{out}} := \max_{u \ne v} (AA^\top)_{uv}$, $\lambda_{\mathrm{in}} := \max_{u \ne v} (A^\top A)_{uv}$, $\lambda_2 := \max_{(u,v) \in N_2^+} (A^2)_{uv}$.

Exact off-diagonal pair decompositions on `QFree(3)`:
$$\mathbf{1}^\top \Omega_3^{\mathrm{twin}}\mathbf{1} = (2d + 1)n + |N_2^+| + T_{\mathrm{new}}^{(3)}, \qquad \mathbf{1}^\top \Omega_4^{\mathrm{twin}}\mathbf{1} = (2d + 1)n + 2|N_2^+| - Q_4 + T_{\mathrm{new}}^{(4)}.$$

---

### Theorem B1 (6-Line Universal All-$d$ `UNIF-PLUS-3` Disjointness Law: TT-Free & Sharp $\mathrm{Var}(d^-)$ Closures)

**Theorem.** For **every** $d$-out-regular `QFree(3)` digraph $D$ ($d \ge 1$, zero codegree or regularity assumptions):
$$\mathbf{1}^\top \Omega_3^+(D)\mathbf{1} \;\ge\; (3d + 1)n \;+\; n\Bigl(d - 1 + \frac{\mathrm{Var}(d^-)}{d}\Bigr) \;-\; \frac{3\,T_3(D)}{d}.$$

**Proof (6 lines).**
1. For EVERY $u \ne v$, since $N^+(v) \cap N^-(v) = \emptyset$ (no 2-cycles),
   $$(AA^\top)_{uv} + (A^2)_{uv} \;=\; \bigl|N^+(u) \cap \bigl(N^+(v) \sqcup N^-(v)\bigr)\bigr| \;\le\; |N^+(u)| \;=\; d.$$
2. Sum $M_{uv} := (AA^\top)_{uv} + (A^2)_{uv}$ over all $(u, v) \notin I \cup E \cup E^\top$. Using $\sum_{u \ne v}(AA^\top)_{uv} = nd(d-1) + n\mathrm{Var}(d^-)$, $\sum_{E \cup E^\top} (AA^\top)_{uv} = 2T_3(D)$, $\sum_{u \ne v} (A^2)_{uv} = nd^2$, $\sum_E (A^2)_{uv} = T_3(D)$, and $\sum_{E^\top} (A^2)_{uv} = 0$ (no 3-cycles!):
   $$\sum_{(u,v) \notin I \cup E \cup E^\top} M_{uv} \;=\; n\bigl(2d^2 - d + \mathrm{Var}(d^-)\bigr) - 3\,T_3(D).$$
3. Every $(u, v) \notin I \cup E \cup E^\top$ with $M_{uv} > 0$ lies in $N_2^+ \sqcup T_{\mathrm{new,out}}^{(3)} \subseteq \Omega_3^+(D) \setminus (I \cup E \cup E^\top)$ and satisfies $M_{uv} \le d$. Dividing by $d$ and adding $|I \cup E \cup E^\top| = (2d + 1)n$ gives the bound. $\blacksquare$

**Immediate All-$d$ Corollaries for Unrestricted `LiteralCH3`:**
1. **Density-Interpolated TT Closure:** `UNIF-PLUS-3` ($\implies$ `LiteralCH3`) holds whenever $T_3(D) \le \frac{1}{3}n\bigl(d(d-1) + \mathrm{Var}(d^-)\bigr)$ — i.e., average out-neighborhood edge density $\le \frac{2}{3}\binom{d}{2} + \frac{1}{3}\mathrm{Var}(d^-)$.
2. **ALL TT-Free `QFree(3)` Digraphs (Sharp Mantel-Variance Bound):** When $T_3(D) = 0$, $\mathbf{1}^\top \Omega_3^+(D)\mathbf{1} \ge \bigl(4d + \frac{\mathrm{Var}(d^-)}{d}\bigr)n \implies n \ge 4d + \frac{\mathrm{Var}(d^-)}{d}$ (**exact equality** on $C_4[I_d]$ for all $d \ge 1$!).
3. **4$\times$-Sharper Universal Variance Threshold:** Since $T_3(D) \le \frac{nd(d-1)}{2}$ always,
   $$\mathrm{Var}(d^-) \;\ge\; \frac{d(d - 1)}{2} \quad\implies\quad \text{UNIF-PLUS-3} \implies \text{Unrestricted LiteralCH3} \quad (\forall d \ge 1)$$
   (compared to $2d^2 + d$ at $q = 4$ in `V75` Theorem 3!).

---

### Theorem B2 (All-$d$ Sharp Codegree & 2-Path Multiplicity Laws on `QFree(3)`)

For every $d$-out-regular `QFree(3)` digraph $D$ ($d \ge 1$), **unrestricted `LiteralCH3`** holds unconditionally under ANY of the following all-$d$ bounds:
1. **Out-codegree (`UNIF-PLUS-3`):** $\lambda_{\mathrm{out}}(D) \le (d - 1) + \frac{\mathrm{Var}(d^-)}{d} - 2 d\,\theta(D)$ (factor of $2\times$ sharper than $q = 4$'s $\frac{d-1}{2}$!).
2. **In-codegree (`UNIF-TWIN-3`):** $\lambda_{\mathrm{in}}(D) \le (d - 1) - 2 d\,\theta(D)$.
3. **2-path multiplicity (already Bare $\Omega_3$!):** $\lambda_2(D) \le \frac{d + 1}{2}$ (and jointly $\lambda_{\mathrm{out}}(D) + \lambda_2(D) \le \frac{d+1}{2} + \frac{\mathrm{Var}(d^-)}{d}$ with ZERO $\theta(D)$ hypothesis!).

**Proof (4 lines).** For (1), $\sum_{(u,v) \notin I \cup E \cup E^\top} (AA^\top)_{uv} = nd(d-1) + n\mathrm{Var}(d^-) - 2T_3 \le \lambda_{\mathrm{out}}(|N_2^+| + T_{\mathrm{new,out}}^{(3)})$; (2) uses $A^\top A$ identically. For (3), $\sum_{(u,v) \in N_2^+} (A^2)_{uv} = nd^2 - T_3 \ge \frac{nd(d+1)}{2} \implies |N_2^+| \ge \frac{nd(d+1)}{2\lambda_2} \ge dn$ whenever $\lambda_2 \le \frac{d+1}{2}$; the joint bound replaces the ceiling $d$ in Theorem B1 by $\min(d, \lambda_{\mathrm{out}} + \lambda_2)$. $\blacksquare$

---

### Theorem B3 (5-Line `UNIF-4-on-QF3` Universal $Q_4$/Variance/TT Law — Zero TT Hypothesis!)

**Theorem.** For **every** $d$-out-regular `QFree(3)` digraph $D$ ($d \ge 1$):
$$\mathbf{1}^\top \Omega_4^{\mathrm{twin}}(D)\mathbf{1} \;\ge\; (3d + 1)n \;+\; n\Bigl(2d - 1 + \frac{\mathrm{Var}(d^-)}{d}\Bigr) \;-\; \frac{4\,T_3(D)}{d} \;-\; Q_4(D) \;\ge\; (3d + 1)n \;+\; n\Bigl(1 + \frac{\mathrm{Var}(d^-)}{d}\Bigr) \;-\; Q_4(D).$$

**Proof (5 lines).** Set $W_{uv} := (AA^\top)_{uv} + (A^2)_{uv} + (A^2)_{vu}$ on $(u, v) \notin I \cup E \cup E^\top$.
- If $(u, v) \notin N_2^+ \cap (N_2^+)^\top$, at least one of $(A^2)_{uv}, (A^2)_{vu}$ is $0$, so by Theorem B1's disjointness bound (applied to $(u, v)$ or $(v, u)$), **$W_{uv} \le d$**!
- If $(u, v) \in N_2^+ \cap (N_2^+)^\top$ ($Q_4(D)$ pairs), $W_{uv} \le 2d$ (since $(AA^\top)_{uv} + (A^2)_{uv} \le d$ and $(A^2)_{vu} \le d$).
- Summing $W_{uv}$ over $(u, v) \notin I \cup E \cup E^\top$ gives $n(3d^2 - d + \mathrm{Var}(d^-)) - 4T_3(D) \le d(|N_2^+ \cup (N_2^+)^\top| + T_{\mathrm{new}}^{(4)} - Q_4) + 2d\, Q_4$. Dividing by $d$, subtracting $Q_4$, and plugging $4T_3(D)/d \le 2n(d - 1)$ yields both inequalities. $\blacksquare$

**Immediate All-$d$ Corollaries:**
1. **ALL `QFree(4)` Digraphs ($Q_4 = 0$, arbitrary $T_3$ up to $n\binom{d}{2}$):** $\mathbf{1}^\top \Omega_4^{\mathrm{twin}}(D)\mathbf{1} \ge (3d + 2 + \mathrm{Var}(d^-)/d)n \implies n \ge 3d + 2$.
2. **Bounded 4-Cycle Core (`QFree(3)`):** Whenever $Q_4(D) \le n(1 + \frac{\mathrm{Var}(d^-)}{d}) + \frac{4}{d}(n\binom{d}{2} - T_3(D))$, **`UNIF-4-on-QF3` ($\implies$ Unrestricted `LiteralCH3`) holds unconditionally for ALL $d \ge 1$**! (In fact, every vertex $v$ with $q_4(v) \le d - 2 r_v$ has ZERO deficit under $\Omega_4^{\mathrm{twin}}$ before counting a single twin!)

---

### Theorem B4 (All-$d$ Arbitrary-Cyclic-$Z_j$ Regular & Irregular Hub Closures Down to $d = 3r_j + 1$!)

Let $D$ be a $d$-out-regular `QFree(3)` digraph, and partition $V_- := \{v \in V : |N_2^+(v)| < d\}$ into hub classes $S_1, \dots, S_m$ ($k_j = |S_j|$, $N^+(v) = C_j$ for all $v \in S_j$, $|C_j| = d$, $|Z_j| = |N_2^+(v)| = d - r_j$, $r_j \ge 1$, so $\delta^+(D[C_j]) \ge r_j$). Assume the hubs $C_1, \dots, C_m$ are pairwise disjoint and $S_j^2 \cap C_{j'}^2 = \emptyset$ for all $j \ne j'$ (automatic if each $C_j$ is out-twin-free or disjoint from $V_-$). Let $e_j := |E(D[C_j])|$, $\bar{r}_j := e_j / d$, $Q_{4,j} := |(N_2^+(D) \cap (N_2^+(D))^\top) \cap C_j^2|$, and $p_j(w) := |N_2^+(w) \setminus C_j|$ for $w \in C_j$.

**Exact Hub Identities (valid for ALL hubs — regular or irregular, cyclic or acyclic $Z_j$):**
1. **Out-twin cancellation on $S_j$ (4$\times$ smaller worst-case deficit than $q=4$!):** Every $(u, v) \in S_j^2$ ($u \ne v$) has $N^+(u) = N^+(v) = C_j$, hence lies in $T_{\mathrm{new}}^{(3)}(D)$ by `QFree(2)`. Thus
   $$k_j(k_j - 1) - r_j k_j \;=\; k_j\bigl(k_j - (r_j + 1)\bigr) \;\ge\; -\left\lfloor \frac{(r_j + 1)^2}{4} \right\rfloor.$$
2. **In-twin bound inside $C_j^2$ (allowing $C_j \subseteq V_-$ AND arbitrary back-edges $Z_j \to C_j$!):** Since $E(C_j), E(C_j)^\top, N_2^+ \cap C_j^2$ are disjoint and $2 e_j + 2|N_2^+ \cap C_j^2| - Q_{4,j} \le d(d-1)$,
   $$\bigl|T_{\mathrm{new}}^{(3)}(D) \cap C_j^2\bigr| \;=\; d(d - 1) - 2 e_j - |N_2^+(D) \cap C_j^2| \;\ge\; \frac{d(d - 1) - 2 d\,\bar{r}_j - Q_{4,j}}{2}.$$
3. **Exact $b_j(w)$-Cancellation Identity (when $C_j \cap V_- = \emptyset$):** Writing $|N_2^+(w)| = b_j(w) + p_j(w)$ where $b_j(w) := |N_2^+(w) \cap C_j|$, summing over $w \in C_j$ cancels $\sum b_j(w)$ identically ($+1 - 1 = 0$):
   $$\sum_{w \in C_j} \bigl(|N_2^+(w)| - d\bigr) \;+\; \bigl|T_{\mathrm{new}}^{(3)}(D) \cap C_j^2\bigr| \;=\; \sum_{w \in C_j} p_j(w) \;-\; 2\,e_j \;-\; d.$$

**Immediate All-$d$ Unrestricted `LiteralCH3` Closures (100% verified in exact $\mathbb{Q}$ for $r_j = 1..100$):**
- **(B4a — Arbitrary-Cyclic-$Z_j$ Regular & Irregular Hubs with $Q_{4,j} = 0$, ALL $d \ge 3r_j + 1$!):** Allowing $C_j \subseteq V_-$ AND arbitrary back-edges $Z_j \to C_j$, `UNIF-TWIN-3` holds unconditionally whenever $\bar{r}_j \le \frac{d-1}{2} - \frac{(r_j+1)^2}{4d}$. In particular:
  - For **EVERY regular hub** ($\bar{r}_j = r_j$) and **EVERY $d \ge 3r_j + 1$** (down to the literal extremal CH3 boundary!!): net hub surplus $\ge \frac{5 r_j^2 - 1}{4} \ge +1 > 0$!
  - For **IRREGULAR hubs** ($\bar{r}_j > r_j$): closes up to $\bar{r}_j \le \frac{17}{12} r_j$ at $d = 3r_j + 1$ and $\bar{r}_j \le \frac{15}{8} r_j$ at $d = 4r_j + 1$!
- **(B4b-i — Exact Extremal Boundary $d = 3r_j + 1$ with 4-Cycle Hubs $C_{3r_j+1}^{1..r_j}$):** When $C_j$ is $r_j$-out-regular, $C_j \cap V_- = \emptyset$, $N^+(Z_j) \cap C_j = \emptyset$, and $\delta^+(D[Z_j]) \le \frac{|Z_j|-1}{3}$ (automatic for every minimal counterexample to `LiteralCH3` by strong induction on $n$, since $|Z_j| = d - r_j < n$!), picking $z^* \in Z_j$ of minimum internal out-degree gives $p_j(w) \ge d - \lfloor 2r_j/3 \rfloor$ for all $w \in C_j$, so Identity (3) yields net surplus $\ge \frac{9r_j^2 - 2r_j - 3}{12} > 0$ (in fact $\ge +3$) for **EVERY $r_j \ge 1$**!
- **(B4b-ii — Arbitrary 4-Cycle Regular Hubs Allowing $C_j \subseteq V_-$):** For hubs with $Q_{4,j} \le d(4r_j + 1 - d)$ (such as $C_d^{1..r_j}$ with $N^+(Z_j) \cap C_j = \emptyset$), `UNIF-TWIN-3` holds unconditionally (allowing $C_j \subseteq V_-$!) for all $d \ge \lceil \frac{3 + \sqrt{11}}{2} r_j \rceil + 1 \approx 3.158\, r_j + 1$ (and for $r_j = 1, 2, 3, 4$, already at $d = 3r_j + 2 = 5, 8, 11, 14$!).

---

## Section B3: Exact $\mathbb{Q}$ Row Cauchy-Schwarz Tactic-Wall Separation ($\Omega_3^{\mathrm{twin}}$ vs `UNIF-4-on-QF3`)

For any nonnegative weights $(a, b) \in \mathbb{R}_{\ge 0}^2$ on the complement mask $\mathcal{M} := V^2 \setminus (I \cup E \cup E^\top)$, consider the Row/Global Cauchy-Schwarz lower bound $\mathbf{1}^\top \Omega\mathbf{1} \ge (2d+1)n + \sum_u \frac{(\sum_{v \in \mathcal{M}_u} M_{uv})^2}{\sum_{v \in \mathcal{M}_u} M_{uv}^2}$:
1. **Asymmetric $M_3(a, b) := (A^2 + a AA^\top + b A^\top A)|_{\mathcal{M}}$ hits a Single-Graph Wall on $C_{3d+1}^{1..d}$ ($\forall d \ge 2$):** On $C_{3d+1}^{1..d}$, $AA^\top = A^\top A = 0$ on $\mathcal{M}$ while $(A^2)_{0, s} = 2d + 1 - s \in \{d, d-1, \dots, 1\}$, so for ALL $(a, b) \ge 0$:
   $$\mathrm{RowCS}_3\bigl(C_{3d+1}^{1..d}\bigr) \;=\; \frac{2d + 1 + \frac{3d(d+1)}{2(2d+1)}}{3d + 1} \;<\; 1 \qquad \Bigl(\frac{34}{35} \text{ at } d = 2,\; \longrightarrow \frac{11}{12} \text{ as } d \to \infty\Bigr)!$$
2. **Symmetric-Union $M_4(a, b) := (A^2 + (A^2)^\top + a AA^\top + b A^\top A)|_{\mathcal{M}}$ SHATTERS the $C_{3d+1}^{1..d}$ Wall Completely!** On $C_{3d+1}^{1..d}$, $(A^2)_{0, s} + ((A^2)^\top)_{0, s} = (2d + 1 - s) + (s - d) = \mathbf{d + 1}$ is **identically constant** across all $d$ entries of $\mathcal{M}_0$, achieving exact $\mathrm{RowCS}_4(C_{3d+1}^{1..d}) = \mathbf{1}$ for **EVERY $d \ge 1$** and **EVERY $(a, b) \ge 0$**!
3. **Universal 2-Graph Wall for $M_4(a, b)$ on $\{C_4[C_4],\; C_7^{1,2}[C_4^1]\}$:** Let $s := a + b \ge 0$.
   - On $C_4[C_4]$ (`16v`, $d = 5$): $\mathcal{M}_0$ has entries $(2 + 4s,\; 8, 8, 8, 8)$, achieving `1` **if and only if** $s = \frac{3}{2}$.
   - On $C_7^{1,2}[C_4^1]$ (`28v`, $d = 9$): $\mathcal{M}_0$ has entries $(2 + 8s,\; 12, \dots, 12)$ (eight `12`s), achieving `1` **if and only if** $s = \frac{5}{4}$.
   - Hence for **every** fixed $(a, b) \in \mathbb{R}_{\ge 0}^2$, $\min\bigl(\mathrm{RowCS}_4(C_4[C_4]),\; \mathrm{RowCS}_4(C_7^{1,2}[C_4^1])\bigr) < 1$ (at $s = 3/2$: `2357/2359` on $C_7^{1,2}[C_4^1]$; at $s = 5/4$: `1219/1220` on $C_4[C_4]$). Proving full `UNIF-4-on-QF3` therefore requires **adaptive/nonlinear weighting** (e.g., separate $C_j$-hub vs cross-block weighting as in Theorems B1–B4, or copositive/quadratic certificates), NOT fixed-coefficient global Cauchy-Schwarz.

---

## Verification Log Summary

```text
python -u -B -W error research/dag_ch/wave15_s6_analytic_shatter_and_uniftwin3/verify_s6_shatter_uniftwin3.py
  Block 1 (Part A1): 24,795 shaving tuples (q=2..20) + G_3(2), G_4(2), G_5(3), G_6(3)[22,299v], G_7(4)[2,232v], G_8(5)[1,397v] PASSED (2.05s)
  Block 2 (Part A2): Single-cycle winding + L^7(F_3(2)), L^7(F_4(2)) Pure-1/2 theta*=3/7,4/9 + K_3, C_5^{1,2,3}, C_6^{1,2,3} Pure-1 uniform-E(F) MILP -> DECISIVE NO-GO (20.92s)
  Block 3 (Part B) : 22/22 benchmarks (incl. D_37, D_47) + 10,000 random + 3,500 SA + 250 CIRC QP + Thms B1-B4 exact Q + Row-CS walls PASSED (6.58s)
EXIT=0, 0 warnings, total 29.58s.
```

# Cycle 3 Slot 1 Report — Pure Combinatorial `($\mathcal{B}$-HALL)`, Half-NonArc Decoupling `($\mathcal{B}_{1/2}$-HALL)`, Unconditional All-$n$ `6`-Regular `CH(4)`, and Tournament `M-EQC2`

**Author:** Cycle 3 Neon #1 (Slot 1)  
**Verifier:** [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) (`python -B -W error`, `EXIT=0`, `0` warnings, 100% Python stdlib, exact `int` / `Fraction` arithmetic, all 8 checks passing)  
**Cross-References:**
- [cycle3_carbon_reaim/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_carbon_reaim/report.md) (`Prop C3-O1`, `Lemma C3-L1`)
- [cycle2_slot3_allrank_untied_sylvester/report.md](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle2_slot3_allrank_untied_sylvester/report.md) (`Thm 3A-3` TT-free AM–GM proof)
- [BHallAndDetuning.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/BHallAndDetuning.lean), [MEQC2AndLinialShoshani.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MEQC2AndLinialShoshani.lean), [HalfRadius.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/HalfRadius.lean)

---

## Executive Summary & Honest Closure Verdict

| Target | Verdict | Exact Theorem / Status |
| :--- | :--- | :--- |
| **All Finite Posets:** `($\mathcal{B}_{\mathrm{unif}}^{(m)}$-HALL)`, `BMHall`, integral 2-sided matching & strict Linial–Shoshani `M-EQC2` | **`[PROVED]`** | **Theorem `S1-1`** (6 lines; zero-tie strictly disjoint $E_P \sqcup E_Q \subseteq A \setminus \{d^-(u)=d^+(w)\}$) |
| **All Regular Tournaments:** `($\mathcal{B}_{1/2}$-HALL)` & `BHall` | **`[PROVED]`** | **Theorem `S1-2`** (5 lines; uniform half-split $c_P \equiv c_Q \equiv \tfrac{1}{2}$) |
| **All Eulerian $\Delta \le 2$ `QFree(2)` Digraphs:** `($\mathcal{B}_{1/2}$-HALL)` & `BHall` | **`[PROVED]`** | **Theorem `S1-3`** (10 lines; explicit split $\tfrac{1}{2} + \tfrac{1}{4}\mathbf{1}_A(d(u)-d(w))$, upgrading `maxDeg2_eulerian_eqc2`) |
| **All $d$-Regular `QFree(d)` ($\forall d \ge 1$) & `QFree(d-1)` ($\forall d \ge 3$):** `($\mathcal{B}_{1/2}$-HALL)` & `BHall` | **`[PROVED]`** | **Theorem `S1-4`** (explicit conflict-free $\tfrac{1}{2} \pm \tfrac{1}{2d}$ split, upgrading `dRegular_qfree_pred_eqc2`; closes `BHall` for all $1,2,3$-reg `QFree(2)`, $4$-reg `QFree(3)`, $5$-reg `QFree(4)`) |
| **All $d$-Regular `QFree(d-2)` (`d ≥ 5`) `EQC(2)` $\implies$ UNCONDITIONAL ALL-$n$ `6`-REGULAR `CH(4)` ($n \ge 25$)** | **`[PROVED]`** | **Theorem `S1-5`** (new fractional $S_{\mathrm{neg}} \to S_{\mathrm{pos}}$ weighting; directly upgrades `five_regular_CH4_unconditional` to `six_regular_CH4_unconditional`!) |
| **Universal `L-DEL1` Arc-Deletion Monotonicity for `BMHall` & `($\mathcal{B}_{1/2}^{(m)}$-HALL)`** | **`[PROVED]`** | **Theorem `S1-6`** (5 lines; every arc-minimal violator satisfies $e(\Delta, \Sigma) = 0$) |
| **Tournament Dominance-Poset Theory, Median-Order Forwardness, Quadratic Identity & Interior Concavity Exclusion** | **`[PROVED]`** | **Theorem `S1-7`** (exact equivalence `M-EQC2(T)` $\iff |P_{\mathrm{dom}}(T)| \le L_1(T)$, blowup equivalence to weighted $F(w) \ge 0$, exact equality on $TT_n$) |
| **All-$d$ Regular `CH(4)` & All-$n$ Weighted-Eulerian `CH(4)` (General Eulerian `QFree(4)` `BHall`)** | **`[OPEN]`** | General $d$-regular `QFree(2)` `BHall` implies regular SNC; $d = 7$ `QFree(4)` is the exact first boundary where $D[Y_u]$ can contain a $C_5$. Sharpest discovery: **Half-NonArc Decoupling `Conj S1-C1`** (`0` violations across `10,000+` graphs). |
| **General Tournaments & Universal `QFree(2)` `M-EQC2` / `BMHall`** | **`[OPEN]`** | Refuted static degree-only splits (`Prop S1-O1(b)`, $T_{20}^{\mathrm{obs}}$). Discovered two zero-violation structural engines: **`Conj S1-C1`** (`($\mathcal{B}_{1/2}^{(m)}$-HALL)`) and **`Conj S1-C2`** ($L_1(P_{\mathrm{dom}}(T)) \le L_1(T)$ + 3-cycle matching $R \to N$). |

---

## §0. Notation & Equivalent Formulations

Let $D = (V, A)$ be a finite oriented graph ($D \in \mathrm{QFree}(2)$: irreflexive, no digons). Write $O_u := \{v : (u, v) \in A\}$, $I_w := \{v : (v, w) \in A\}$, $d^+(u) := |O_u|$, $d^-(w) := |I_w|$, $m_v := \min(d^+(v), d^-(v))$, $t_v^+ := (d^+(v) - d^-(v))_+$, $t_v^- := (d^-(v) - d^+(v))_+$, and
$$H_2(D) := \{(u, w) \in V^2 \setminus \Delta : (u, w) \in A \;\lor\; \exists v \in V,\; (u, v) \in A \land (v, w) \in A\}.$$
For $W \subseteq H_2(D)$:
$$F_P(W) := \{(u, v) \in A : \{u\} \times (\{v\} \cup O_v) \subseteq W\}, \qquad F_Q(W) := \{(v, w) \in A : (\{v\} \cup I_v) \times \{w\} \subseteq W\}.$$
- **`($\mathcal{B}$-HALL)` (`BHallHolds D`):** $\forall W \subseteq H_2(D),\; |F_P(W)| + |F_Q(W)| \le |W|$ (Eulerian form; for general $D$, **`($\mathcal{B}^{(m)}$-HALL)` / `BMHallHolds D`** replaces $|F_P(W)|, |F_Q(W)|$ with $\sum_u (|F_P(W)_u^+| - t_u^+)_+ + \sum_w (|F_Q(W)_w^-| - t_w^-)_+ \le |W|$).
- **`($\mathcal{B}_{\mathrm{unif}}^{(m)}$-HALL)`:** $\forall W \subseteq H_2(D),\; \sum_{(u, v) \in F_P(W)} \frac{m_u}{d^+(u)} + \sum_{(v, w) \in F_Q(W)} \frac{m_w}{d^-(w)} \le |W|$.
- **Capacity-Split Reduction (`Lemma S1-0`, immediate by Max-Flow/Min-Cut):** Fix any pair of weights $c_P, c_Q : H_2(D) \to [0, 1]$ with $c_P(u, w) + c_Q(u, w) \le 1$ for all $(u, w) \in H_2(D)$. If for every $u \in V$ and every $A_u \subseteq O_u$,
  $$\sum_{w \in A_u \cup O(A_u)} c_P(u, w) \;\ge\; |A_u|\,\frac{m_u}{d^+(u)} \quad \Big(\text{resp. } (|A_u| - t_u^+)_+\Big),$$
  and symmetrically for every $w \in V$ and every $B_w \subseteq I_w$,
  $$\sum_{u \in B_w \cup I(B_w)} c_Q(u, w) \;\ge\; |B_w|\,\frac{m_w}{d^-(w)} \quad \Big(\text{resp. } (|B_w| - t_w^-)_+\Big),$$
  then **`($\mathcal{B}_{\mathrm{unif}}^{(m)}$-HALL)` (resp. `BMHallHolds D`) holds on $D$**! (In particular, for Eulerian $D$, both demands equal $|A_u|$ and $|B_w|$, yielding `BHallHolds D`.)
- **Half-NonArc Decoupled Strengthenings `($\mathcal{B}_{1/2}$-HALL)`, `($\mathcal{B}_{1/2}^{(m)}$-HALL)`, `($\mathcal{B}_{\mathrm{unif},1/2}^{(m)}$-HALL)`:** Fix $c_P(u, w) = c_Q(u, w) = \tfrac{1}{2}$ on **every non-arc** $(u, w) \in H_2(D) \setminus A$, while keeping shared capacity $1$ on every **arc** $(u, w) \in A$. Clearly `($\mathcal{B}_{1/2}$-HALL)` $\implies$ `($\mathcal{B}$-HALL)` (and analogously for the $(m)$ and uniform versions).

---

## §1. `[PROVED]` Theorem `S1-1` — All Finite Posets (6-Line Zero-Tie Disjoint-Matching Closure)

**Statement `[PROVED]`:** Let $P = (V, A)$ be any finite strict partial order (transitive DAG, so $H_2(P) = A$). Define strictly disjoint arc subsets
$$E_P := \{(u, w) \in A : d^-(u) > d^+(w)\}, \qquad E_Q := \{(u, w) \in A : d^-(u) < d^+(w)\}.$$
Then:
1. $E_P \cap E_Q = \emptyset$ and $(E_P \sqcup E_Q) \cap T_{\mathrm{tie}}(P) = \emptyset$, where $T_{\mathrm{tie}}(P) := \{(u, w) \in A : d^-(u) = d^+(w)\}$.
2. **Row/Column Hall into $E_P$ and $E_Q$:** For every $u \in V$ and $A_u \subseteq O_u$,
   $$|(A_u \cup O(A_u)) \cap (E_P)_u^+| \;\ge\; \min\bigl(|A_u \cup O(A_u)|,\, d^-(u)\bigr) \;\ge\; \max\Bigl(|A_u|\,\frac{m_u}{d^+(u)},\; (|A_u| - t_u^+)_+\Bigr)$$
   (taking $0 \cdot \frac{0}{0} := 0$ when $d^+(u) = 0$), and symmetrically for every $w \in V$ and $B_w \subseteq I_w$,
   $$|(B_w \cup I(B_w)) \cap (E_Q)_w^-| \;\ge\; \min\bigl(|B_w \cup I(B_w)|,\, d^+(w)\bigr) \;\ge\; \max\Bigl(|B_w|\,\frac{m_w}{d^-(w)},\; (|B_w| - t_w^-)_+\Bigr).$$
3. **Corollaries:** Every finite poset $P$ satisfies **`($\mathcal{B}_{\mathrm{unif}}^{(m)}$-HALL)`**, **`BMHallHolds P`**, **`($\mathcal{B}_{\mathrm{unif},1/2}^{(m)}$-HALL)`** (vacuously, since $H_2(P) \setminus A = \emptyset$), admits an **integral two-sided matching** of total size $2 \sum_{v \in V} m_v$ into $E_P \sqcup E_Q$, and satisfies the **strict Linial–Shoshani (2025) inequality**:
   $$2 \sum_{v \in V} \min\bigl(d^+(v),\, d^-(v)\bigr) \;\le\; |A| - \bigl|\{(u, w) \in A : d^-(u) = d^+(w)\}\bigr|.$$

**Proof (6 lines):**
1. Fix $u \in V$ and $A_u \subseteq O_u$. Set $U := A_u \cup O(A_u)$ and $r := |U| \ge |A_u|$. By transitivity of $P$, $A_u \subseteq O_u \implies U \subseteq O_u$, and $U$ is an up-set of $P$: for every $w \in U$, $O_w \subseteq O(A_u) \subseteq U$.
2. Because $P[U]$ is a finite DAG, order $U = \{w_1, \dots, w_r\}$ in **reverse topological order** so that $(w_i, w_j) \in A \implies i > j$.
3. Then for every $j \in \{1, \dots, r\}$, $O_{w_j} \subseteq \{w_1, \dots, w_{j-1}\}$, whence $d^+(w_j) \le j - 1$.
4. Consequently, for every $1 \le j \le \min(r, d^-(u))$, we have $d^+(w_j) \le j - 1 < d^-(u)$ and $(u, w_j) \in A$ (since $U \subseteq O_u$), so $w_j \in (E_P)_u^+$. Thus $|U \cap (E_P)_u^+| \ge \min(r, d^-(u))$.
5. If $d^+(u) > 0$, then $|A_u| \le r \le d^+(u)$ gives both:
   - $|A_u|\,\frac{m_u}{d^+(u)} \le |A_u| \le r$ and $|A_u|\,\frac{m_u}{d^+(u)} \le m_u \le d^-(u)$, hence $\min(r, d^-(u)) \ge |A_u|\,\frac{m_u}{d^+(u)}$;
   - $(|A_u| - t_u^+)_+ \le |A_u| \le r$ and $|A_u| - t_u^+ \le d^+(u) - (d^+(u) - d^-(u))_+ = m_u \le d^-(u)$, hence $\min(r, d^-(u)) \ge (|A_u| - t_u^+)_+$.
6. Reversing all arcs of $P$ yields the dual column inequality into $E_Q$. Since $E_P$ and $E_Q$ are disjoint subsets of $A \setminus T_{\mathrm{tie}}(P)$, setting $c_P = \mathbf{1}_{E_P}$, $c_Q = \mathbf{1}_{E_Q}$ (`c_P + c_Q ≤ 1` with `0` on ties!) gives (2) and (3) by Hall's Marriage Theorem. $\square$

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 1** (`7` structured posets incl. $TT_4, TT_7, TT_{10}, B_3, B_4, \text{Crown}_5, P_{12}^{\mathrm{fan}}$ + `148` random posets, `0` failures).

---

## §2. `[PROVED]` Theorem `S1-2` — All Regular Tournaments (5-Line Uniform Half-Split Closure)

**Statement `[PROVED]`:** Let $T = (V, A)$ be any $d$-regular tournament ($n = 2d + 1$). Then for every $u \in V$ and every $A \subseteq O_u$,
$$|A \cup O(A)| \;\ge\; 2|A|,$$
and symmetrically $|B \cup I(B)| \ge 2|B|$ for every $w \in V$ and $B \subseteq I_w$. Consequently, the uniform capacity split $c_P \equiv c_Q \equiv \tfrac{1}{2}$ proves **`($\mathcal{B}_{1/2}$-HALL)`** and **`BHallHolds T`** on all regular tournaments.

**Proof (5 lines):**
1. Fix $u \in V$ and $\emptyset \ne A \subseteq O_u$ with $k := |A| \in \{1, \dots, d\}$. Set $R := A \cup O(A)$. Since $T \in \mathrm{QFree}(2)$, $u \notin R$, so $B := V \setminus (\{u\} \cup R)$ has size $|B| = 2d - |R|$.
2. Suppose for contradiction that $|R| \le 2k - 1$, i.e., $|B| \ge 2(d - k) + 1 \ge 1$.
3. Because $T$ is a tournament and $B \cap (A \cup O(A)) = \emptyset$, every $w \in B$ beats every $a \in A$, giving $e(B, A) = |B| k$. Also $e(B, B) = \binom{|B|}{2}$.
4. Partition $B = B_1 \sqcup B_2$ with $B_1 := B \cap O_u \subseteq O_u \setminus A$ ($|B_1| \le d - k$) and $B_2 := B \cap I_u$ ($e(B, \{u\}) = |B_2|$). Summing $d^+(w) = d$ over $w \in B$ yields
   $$|B|\, d \;=\; \sum_{w \in B} d^+(w) \;\ge\; |B| k + \frac{|B|(|B| - 1)}{2} + |B_2| \;\ge\; |B|\, d + |B_2|,$$
   since $\tfrac{|B| - 1}{2} \ge d - k$.
5. Thus $|B_2| = 0$, whence $|B| = |B_1| \le d - k < 2(d - k) + 1 \le |B|$, contradiction. By reversal duality, $|B \cup I(B)| \ge 2|B|$. Applying `Lemma S1-0` with $c_P \equiv c_Q \equiv \tfrac{1}{2}$ finishes the proof. $\square$

*Remark:* By **Proposition `S1-O1(a)`** (§8), the stronger 1-step row-Hall inequality $|O(A) \setminus O_u| \ge |A|$ **fails** on regular tournaments (explicit 11-vertex 5-regular counterexample $T_{11}^{\mathrm{obs}}$), proving that trading through $A$ via $c_P \equiv \tfrac{1}{2}$ is necessary even on regular tournaments!

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 2** (`5` circulant + `48` random regular tournaments + $T_{11}^{\mathrm{obs}}$).

---

## §3. `[PROVED]` Theorem `S1-3` — All Eulerian $\Delta \le 2$ `QFree(2)` Digraphs (`($\mathcal{B}_{1/2}$-HALL)`)

**Statement `[PROVED]`:** Let $D = (V, A)$ be any finite Eulerian `QFree(2)` digraph with $d(v) := d^+(v) = d^-(v) \le 2$ for all $v \in V$. Define
$$c_P(u, w) := \frac{1}{2} + \frac{1}{4}\,\mathbf{1}[(u, w) \in A]\bigl(d(u) - d(w)\bigr), \qquad c_Q(u, w) := 1 - c_P(u, w).$$
Then $c_P(u, w), c_Q(u, w) \in \{\tfrac{1}{4}, \tfrac{1}{2}, \tfrac{3}{4}\}$ (equal to $\tfrac{1}{2}$ on all non-arcs $H_2(D) \setminus A$), and every row $u$ and column $w$ satisfies the Hall capacity condition of `Lemma S1-0`. Consequently, every Eulerian $\Delta \le 2$ `QFree(2)` digraph satisfies **`($\mathcal{B}_{1/2}$-HALL)`** and **`BHallHolds D`** (strictly upgrading `maxDeg2_eulerian_eqc2` in [MEQC2AndLinialShoshani.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MEQC2AndLinialShoshani.lean#L1743)).

**Proof (10 lines):**
By reversal symmetry ($c_Q(u, w) = \tfrac{1}{2} + \tfrac{1}{4}\mathbf{1}[(u, w) \in A](d(w) - d(u))$), it suffices to verify $\sum_{w \in A_u \cup O(A_u)} c_P(u, w) \ge |A_u|$ for every $u \in V$ with $d(u) \in \{1, 2\}$ and every nonempty $A_u \subseteq O_u$.
1. **$d(u) = 1$, $A_u = \{v\}$:** Since $O_u = \{v\}$ and $D \in \mathrm{QFree}(2)$, every $w \in O_v$ satisfies $w \notin \{u, v\}$, so $(u, w) \notin A$ contributes $\tfrac{1}{2}$.
   - If $d(v) = 1$: $c_P(u, v) + \tfrac{1}{2}|O_v| = \tfrac{1}{2} + \tfrac{1}{2} = 1$.
   - If $d(v) = 2$: $c_P(u, v) + \tfrac{1}{2}|O_v| = \tfrac{1}{4} + 2 \cdot \tfrac{1}{2} = \tfrac{5}{4} > 1$.
2. **$d(u) = 2$, $A_u = \{v\}$:** Since $d(u) = 2 \ge d(v)$, $c_P(u, v) \ge \tfrac{1}{2}$. For any $w \in O_v$, $w \ne u$ (`QFree(2)`): if $(u, w) \notin A$ then $c_P(u, w) = \tfrac{1}{2}$; if $(u, w) \in A$, then $I_w \supseteq \{u, v\}$ forces $d(w) = 2 = d(u)$, so again $c_P(u, w) = \tfrac{1}{2}$. Since $|O_v| = d(v) \ge 1$, the sum is $\ge \tfrac{1}{2} + \tfrac{1}{2} = 1$.
3. **$d(u) = 2$, $A_u = \{v_1, v_2\}$ with an arc between $v_1, v_2$ (WLOG $v_1 \to v_2$):** Then $I_{v_2} \supseteq \{u, v_1\}$ forces $d(v_2) = 2$, so $c_P(u, v_2) = \tfrac{1}{2}$, $c_P(u, v_1) \ge \tfrac{1}{2}$, and by `QFree(2)` ($v_2 \not\to u, v_1$), $O_{v_2} \subseteq H_2^+(u) \setminus O_u$ gives $2$ non-arcs at $\tfrac{1}{2}$ each. Sum $\ge \tfrac{1}{2} + \tfrac{1}{2} + 2 \cdot \tfrac{1}{2} = 2$.
4. **$d(u) = 2$, $A_u = \{v_1, v_2\}$ with NO arc between $v_1, v_2$:** By `QFree(2)`, $O_{v_1} \cup O_{v_2} \subseteq H_2^+(u) \setminus O_u$ (all non-arcs, each worth $\tfrac{1}{2}$).
   - If $\max(d(v_1), d(v_2)) = 2$: $|O_{v_1} \cup O_{v_2}| \ge 2$ gives $\ge 1$, and $(u, v_1), (u, v_2)$ each give $\ge \tfrac{1}{2}$, total $\ge 2$.
   - If $d(v_1) = d(v_2) = 1$: $|O_{v_1} \cup O_{v_2}| \ge 1$ gives $\ge \tfrac{1}{2}$, while $c_P(u, v_1) = c_P(u, v_2) = \tfrac{3}{4}$, total $\ge \tfrac{1}{2} + \tfrac{3}{4} + \tfrac{3}{4} = 2$. $\square$

*Tightness note:* On the 5-vertex Eulerian $\Delta = 2$ bottleneck motif $0(2) \to \{1(1), 2(1)\} \to 3(2) \to \{0, 4(1)\}$, $4 \to 0$, uniform $c_P \equiv \tfrac{1}{2}$ fails on row $0$ ($\tfrac{3}{2} < 2$), whereas the split above achieves exact equality $2$.

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 3** (bottleneck motif + `200` random Eulerian $\Delta \le 2$ `QFree(2)` digraphs).

---

## §4. `[PROVED]` Theorem `S1-4` — All $d$-Regular `QFree(d)` & `QFree(d - 1)` Digraphs (`($\mathcal{B}_{1/2}$-HALL)`)

**Statement `[PROVED]`:**
- **(a) All $d$-regular `QFree(d)` digraphs ($d \ge 1$):** Every $d$-regular $\mathrm{QFree}(d)$ digraph $D$ satisfies **`($\mathcal{B}_{1/2}$-HALL)`** and **`BHallHolds D`** via uniform $c_P \equiv c_Q \equiv \tfrac{1}{2}$.
- **(b) All $d$-regular `QFree(d - 1)` digraphs ($d \ge 3$):** Let $D = (V, A)$ be any $d$-regular $\mathrm{QFree}(d - 1)$ digraph ($d \ge 3$). Set
  $$S_{\mathrm{neg}}^+ := \{u \in V : |O(O_u) \setminus O_u| \le d - 1\}, \qquad S_{\mathrm{neg}}^- := \{w \in V : |I(I_w) \setminus I_w| \le d - 1\}.$$
  Then $e(S_{\mathrm{neg}}^+, S_{\mathrm{neg}}^-) = 0$, and the reversal-symmetric, conflict-free capacity split
  $$c_P(u, w) := \frac{1}{2} + \frac{1}{2d}\,\mathbf{1}[(u, w) \in A]\bigl(\mathbf{1}[u \in S_{\mathrm{neg}}^+] - \mathbf{1}[w \in S_{\mathrm{neg}}^-]\bigr), \qquad c_Q(u, w) := 1 - c_P(u, w)$$
  proves **`($\mathcal{B}_{1/2}$-HALL)`** and **`BHallHolds D`** (strictly upgrading `dRegular_qfree_pred_eqc2` in [MEQC2AndLinialShoshani.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MEQC2AndLinialShoshani.lean#L1965); in particular closing full `BHall` on all $1, 2, 3$-regular `QFree(2)`, all $4$-regular `QFree(3)`, and all $5$-regular `QFree(4)` digraphs, with arbitrary transitive triangles!).

**Proof:**
- **Part (a):** Fix $u \in V$ and $\emptyset \ne A_u \subseteq O_u$. Since $|A_u| \le d$ and $D \in \mathrm{QFree}(d)$, $D[A_u]$ is acyclic and therefore has a sink $v^* \in A_u$ ($O_{v^*} \cap A_u = \emptyset$). Hence $|A_u \cup O(A_u)| \ge |A_u| + |O_{v^*}| = |A_u| + d \ge 2|A_u|$. By reversal duality and `Lemma S1-0`, $c_P \equiv c_Q \equiv \tfrac{1}{2}$ works.
- **Part (b), Step 1 (Dual Structural Lemma):** Suppose $u \in S_{\mathrm{neg}}^+$, and set $Y_u := O(O_u) \setminus O_u$ ($|Y_u| \le d - 1$).
  - Every $v \in O_u$ satisfies $d^+_{O_u}(v) = d - |O_v \setminus O_u| \ge d - |Y_u| \ge 1$. Since $|O_u| = d$ and $D \in \mathrm{QFree}(d - 1)$, $D[O_u]$ must be a **chordless spanning $d$-cycle** $f(0) \to f(1) \to \dots \to f(d-1) \to f(0)$ (any chord $f(i) \to f(i + s)$ with $2 \le s \le d - 1$ creates a cycle of length $1 + d - s \le d - 1$).
  - Hence every $v = f(i) \in O_u$ has $d^+_{O_u}(v) = 1$, forcing $|Y_u| = d - 1$ and $O_v \setminus O_u = Y_u$ for all $v \in O_u$.
  - Fix any $v = f(i) \in O_u$ and write $I_v = \{f(i - 1)\} \sqcup X_v$ with $|X_v| = d - 1$. By $\mathrm{QFree}(d - 1)$, $D[X_v]$ is acyclic and therefore has a source $z^* \in X_v$ ($I_{z^*} \cap X_v = \emptyset$).
  - Since $z^* \to f(i)$ and $f(i) \to Y_u$, $\mathrm{QFree}(2)$ ($d - 1 \ge 2$) gives $z^* \notin Y_u$. Because $O_{f(i-1)} = \{f(i)\} \cup Y_u$ and $z^* \ne f(i)$, we have $f(i - 1) \notin I_{z^*}$. Thus $I_{z^*} \cap I_v = \emptyset$, so $I_{z^*} \subseteq I(I_v) \setminus I_v$ (size $d$).
  - Finally, consider $f(i - 2)$ (distinct from $f(i - 1), f(i)$ since $d \ge 3$): $f(i - 2) \to f(i - 1) \in I_v$, $f(i - 2) \notin I_v$ (no chords in $D[O_u]$), and $O_{f(i-2)} = \{f(i - 1)\} \cup Y_u \not\ni z^*$ (since $z^* \in X_v \implies z^* \ne f(i - 1)$ and $z^* \notin Y_u$), so $f(i - 2) \notin I_{z^*}$.
  - Therefore $I_{z^*} \sqcup \{f(i - 2)\} \subseteq I(I_v) \setminus I_v$, giving **$|I(I_v) \setminus I_v| \ge d + 1$** (in particular $v \notin S_{\mathrm{neg}}^-$).
  - By reversal duality, $w \in S_{\mathrm{neg}}^-, (u, w) \in A \implies |O(O_u) \setminus O_u| \ge d + 1$ (in particular $u \notin S_{\mathrm{neg}}^+$). Thus $e(S_{\mathrm{neg}}^+, S_{\mathrm{neg}}^-) = 0$ and $c_P(u, w) \in \{\tfrac{1}{2} - \tfrac{1}{2d}, \tfrac{1}{2}, \tfrac{1}{2} + \tfrac{1}{2d}\} \subset [0, 1]$.
- **Part (b), Step 2 (Row Hall Verification):** By reversal symmetry, fix $u \in V$ and $\emptyset \ne A_u \subseteq O_u$:
  - *Case $1 \le |A_u| \le d - 1$:* By $\mathrm{QFree}(d - 1)$, $D[A_u]$ is acyclic, so a sink $v^* \in A_u$ gives $|A_u \cup O(A_u)| \ge |A_u| + d \ge 2|A_u| + 1$. At most $|O_u| = d$ elements of $A_u \cup O(A_u)$ are arcs $(u, w) \in A$ (each losing at most $\tfrac{1}{2d}$ below $\tfrac{1}{2}$), so
    $$\sum_{w \in A_u \cup O(A_u)} c_P(u, w) \;\ge\; (2|A_u| + 1)\frac{1}{2} - d\cdot \frac{1}{2d} \;=\; |A_u|.$$
  - *Case $A_u = O_u$ ($|A_u| = d$):*
    - If $u \in S_{\mathrm{neg}}^+$: $O_u \cap S_{\mathrm{neg}}^- = \emptyset$ and $|Y_u| = d - 1$, so the sum equals $d(\tfrac{1}{2} + \tfrac{1}{2d}) + (d - 1)\tfrac{1}{2} = d$.
    - If $u \notin S_{\mathrm{neg}}^+$ and $O_u \cap S_{\mathrm{neg}}^- = \emptyset$: every $w \in O_u \cup O(O_u)$ has $c_P(u, w) = \tfrac{1}{2}$, and $|O_u \cup O(O_u)| \ge 2d$, so the sum is $\ge d$.
    - If $u \notin S_{\mathrm{neg}}^+$ and $\exists w_0 \in O_u \cap S_{\mathrm{neg}}^-$: by the reversed Structural Lemma, $|O(O_u) \setminus O_u| \ge d + 1$, so $|O_u \cup O(O_u)| \ge 2d + 1$, and at most $d$ arcs lose $\tfrac{1}{2d}$, giving sum $\ge (2d + 1)\tfrac{1}{2} - d \cdot \tfrac{1}{2d} = d$. $\square$

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 4** (`C_4[2, T_3]`, `C_6[2, T_3]`, `C_6[3, C_4]`, `C_6[4, C_5]`, `C_6[5, C_6]`, `Cay(Z_17, {1, 2, 3, 4})`).

---

## §5. `[PROVED]` Theorem `S1-5` — All $d$-Regular `QFree(d - 2)` Digraphs (`d ≥ 5`) Satisfy `EQC(2)` $\implies$ UNCONDITIONAL ALL-$n$ `6`-REGULAR `CH(4)`!!

**Statement `[PROVED]`:**
1. Let $d \ge 5$ and let $D = (V, A)$ be any $d$-regular $\mathrm{QFree}(d - 2)$ digraph. Then $D$ satisfies `EQC(2)`:
   $$2|A| \;\le\; |H_2(D)|.$$
2. **Corollary (Unconditional All-$n$ `6`-Regular `CH(4)`):** Every $6$-regular $\mathrm{QFree}(4)$ digraph on $n > 0$ vertices satisfies $n \ge 25$ (i.e., $6 \le \frac{n - 1}{4}$). Likewise, every $5$-regular $\mathrm{QFree}(3)$ digraph satisfies `EQC(2)`!

**Complete Lean-Ready Proof:**
For each $u \in V$, let $d_2^+(u) := |O(O_u) \setminus O_u|$ (since $D \in \mathrm{QFree}(2)$, $u \notin O(O_u)$ and $|H_2(D)| = |A| + \sum_{u \in V} d_2^+(u)$). Set
$$S_{\mathrm{neg}} := \{u \in V : d_2^+(u) \le d - 1\}, \qquad S_{\mathrm{pos}} := \{v \in V : d_2^+(v) \ge d + 1\}.$$
Note that $d \ge 5 \implies d - 2 \ge 3$, so $D \in \mathrm{QFree}(3)$ (no digons and no directed $3$-cycles).

### Step 1: Exact Classification of $H := D[O_u]$ for $u \in S_{\mathrm{neg}}$
Fix $u \in S_{\mathrm{neg}}$ and set $Y_u := O(O_u) \setminus O_u$ ($|Y_u| = d_2^+(u) \le d - 1$) and $H := D[O_u]$ ($|V(H)| = d$). For every $v \in O_u$, $d^+_H(v) = d - |O_v \setminus O_u| \ge d - |Y_u| \ge 1$, so $\delta^+(H) \ge 1$. Therefore $H$ contains a directed cycle, and by $\mathrm{QFree}(d - 2)$, its shortest cycle length lies in $\{d - 1, d\}$. Define $G_u := \{v \in O_u : d^+_H(v) = 1\}$.

- **Case A ($H$ contains a spanning $d$-cycle $C_d = (v_0 \to v_1 \to \dots \to v_{d-1} \to v_0)$, indices mod $d$):**
  Any chord $v_i \to v_{i + s}$ ($2 \le s \le d - 1$) creates a cycle of length $1 + d - s$, so $\mathrm{QFree}(d - 2)$ forces $s = 2$ (only $+2$ chords are allowed). If there exist two non-adjacent $+2$ chords $v_i \to v_{i+2}$ and $v_j \to v_{j+2}$ with $j \notin \{i - 1, i, i + 1\} \pmod d$, then $2 \le r := (j - i) \bmod d \le d - 2$, and the walk
  $$v_i \to v_{i+2} \to \dots \to v_{i+r} \to v_{i+r+2} \to \dots \to v_{i+d} = v_i$$
  is a simple directed cycle of length $1 + (r - 2) + 1 + (d - r - 2) = d - 2$ (visiting $C_d \setminus \{v_{i+1}, v_{j+1}\}$), contradicting $\mathrm{QFree}(d - 2)$. Because $d \ge 5 > 3$, no three elements of $\mathbb{Z}/d\mathbb{Z}$ are pairwise adjacent. Hence $H$ has **at most $2$ chords**, and if $2$, they are adjacent ($v_i \to v_{i+2}$ and $v_{i+1} \to v_{i+3}$). Thus:
  - $e(H) \le d + 2 \le 2d - 2$ (since $d \ge 4$), $|G_u| \ge d - 2 \ge 3$;
  - every $w \in O_u \setminus G_u$ has an out-neighbor in $G_u$ (for 1 chord $v_0 \to v_2$: $v_0 \to v_1 \in G_u$; for 2 chords $v_0 \to v_2, v_1 \to v_3$: $v_0 \to v_2 \in G_u$ and $v_1 \to v_2 \in G_u$ since $d \ge 5$).

- **Case B ($H$ has no $d$-cycle, so $H$ contains a $(d - 1)$-cycle $C = (v_0 \to \dots \to v_{d-2} \to v_0)$, indices mod $d - 1$, plus one vertex $x \in O_u \setminus C$):**
  Any chord $v_i \to v_{i+s}$ ($2 \le s \le d - 2$) of $C$ gives a cycle of length $d - s \le d - 2$, impossible; hence $C$ is **chordless**.
  - *Subcase B1 ($I_x \cap C = \emptyset$):* Then $1 \le |O_x \cap C| \le d - 1$, $d^+_H(v) = 1$ for every $v \in C$, so $C \subseteq G_u$ ($|G_u| \ge d - 1$), $e(H) = (d - 1) + |O_x \cap C| \le 2d - 2$, and if $x \notin G_u$ then $O_x \cap C \ne \emptyset$ gives an out-neighbor of $x$ in $G_u$.
  - *Subcase B2 ($I_x \cap C \ne \emptyset$):* Since $\delta^+(H) \ge 1$, $O_x \cap C \ne \emptyset$. For any $v_a \in I_x \cap C$ and $v_b \in O_x \cap C$, set $s := (b - a) \bmod (d - 1)$: $s = 0$ gives a digon; $s = 1$ gives a $d$-cycle (contradicting Case B); $s \ge 3$ gives a cycle $v_a \to x \to v_b \to \dots \to v_a$ of length $2 + (d - 1 - s) = d + 1 - s \le d - 2$ (contradicting $\mathrm{QFree}(d - 2)$). Thus $b \equiv a + 2 \pmod{d - 1}$ for every pair, forcing $I_x \cap C = \{v_a\}$ and $O_x \cap C = \{v_{a+2}\}$. Hence $e(H) = d + 1 \le 2d - 2$, $G_u = O_u \setminus \{v_a\}$ ($|G_u| = d - 1$), and $v_a \to x \in G_u$.

**Summary of Step 1:** For EVERY $u \in S_{\mathrm{neg}}$:
1. $G_u \ne \emptyset \implies \delta^+(H) = 1 \implies d - |Y_u| \le 1 \implies \mathbf{|Y_u| = d_2^+(u) = d - 1}$ (no vertex has $d_2^+(u) \le d - 2$!);
2. $O_v \setminus O_u = Y_u$ for every $v \in G_u$;
3. $e(H) \le 2d - 2$;
4. every $w \in O_u \setminus G_u$ has at least one out-neighbor in $G_u$.

### Step 2: Zero Back-Arcs ($e(Y_u, O_u) = 0$) and Acyclicity of $D[Y_u]$
- **$e(Y_u, O_u) = 0$:** Suppose $y \in Y_u, w \in O_u$ with $y \to w$. If $w \in G_u$, then $w \to y$ gives a digon; if $w \in O_u \setminus G_u$, Step 1(4) gives $v \in G_u$ with $w \to v$, and then $y \to w \to v \to y$ is a directed $3$-cycle, contradicting $\mathrm{QFree}(3)$.
- **$D[Y_u]$ is acyclic:** Since $|Y_u| = d - 1$ and $D \in \mathrm{QFree}(d - 2)$, the only possible directed cycle in $D[Y_u]$ is a spanning $(d - 1)$-cycle, which would give $d^-_{Y_u}(y) \ge 1$ for all $y \in Y_u$, hence
  $$e(O_u, Y_u) \;\le\; \sum_{y \in Y_u} (d - d^-_{Y_u}(y)) \;\le\; (d - 1)^2 \;=\; d^2 - 2d + 1.$$
  On the other hand, by Step 1(3),
  $$e(O_u, Y_u) \;=\; \sum_{v \in O_u} (d - d^+_H(v)) \;=\; d^2 - e(H) \;\ge\; d^2 - (2d - 2) \;=\; d^2 - 2d + 2 \;>\; (d - 1)^2,$$
  contradiction! Hence $D[Y_u]$ is acyclic.

### Step 3: Exact Lower Bound on $d_2^+(v)$ for Every $v \in O_u$
Fix any $v \in O_u$ and set $Z_v := O_v \cap Y_u$. Because $D$ is irreflexive and $|O_u| = d$, we have $d^+_H(v) \le d - 1$, so **$Z_v \ne \emptyset$ ALWAYS**. Because $D[Y_u]$ is acyclic, $D[Z_v]$ has a sink $y^* \in Z_v$ ($O_{y^*} \cap Z_v = \emptyset$). By Step 2 ($e(Y_u, O_u) = 0$), $O_{y^*} \cap O_u = \emptyset$ as well, so
$$O_{y^*} \;\subseteq\; O(O_v) \setminus O_v \quad \text{and} \quad O_{y^*} \cap O_u = \emptyset,$$
contributing $d$ vertices to $O(O_v) \setminus O_v$ outside $O_u$. We now exhibit an additional vertex in $(O(O_v) \setminus O_v) \cap O_u$ in all cases except $v = x$ in Subcase B1b:
- **If $v \in G_u$:** $O_v \cap O_u = \{v'\}$ for a unique $v' \in O_u$. Pick any $v'' \in O_{v'} \cap O_u$ (exists since $\delta^+(H) \ge 1$). By irreflexivity $v'' \ne v'$, and by $\mathrm{QFree}(2)$ $v'' \ne v$; thus $v'' \in (O(O_v) \setminus O_v) \cap O_u$, giving $d_2^+(v) \ge d + 1$ ($v \in S_{\mathrm{pos}}$).
- **If $v \in O_u \setminus G_u$ in Case A:** For 1 chord ($v_0 \to v_2$), $v_2 \to v_3 \notin \{v_0, v_1, v_2\}$ (since $d \ge 5$). For 2 chords ($v_0 \to v_2, v_1 \to v_3$), $v_2 \to v_3 \notin \{v_0, v_1, v_2\}$ for $v = v_0$, and $v_3 \to v_4 \notin \{v_1, v_2, v_3\}$ for $v = v_1$ (since $d \ge 5$). Thus $d_2^+(v) \ge d + 1$ ($v \in S_{\mathrm{pos}}$).
- **If $v \in O_u \setminus G_u$ in Case B2:** $v = v_a$, $O_{v_a} \cap O_u = \{v_{a+1}, x\}$, and $v_{a+1} \to v_{a+2} \notin \{v_a, v_{a+1}, x\}$ (since $d - 1 \ge 4$). Thus $v_a \in S_{\mathrm{pos}}$.
- **If $v = x$ in Case B1a ($1 \le |O_x \cap C| \le d - 2$):** Because $O_x \cap C$ is a proper nonempty subset of the directed cycle $C$, there exists an arc $v_i \to v_{i+1}$ of $C$ with $v_i \in O_x \cap C$ and $v_{i+1} \in C \setminus O_x$; then $v_{i+1} \in (O(O_x) \setminus O_x) \cap O_u$, so $x \in S_{\mathrm{pos}}$.
- **If $v = x$ in Case B1b ($O_x \cap C = C$):** Here $O_{y^*} \subseteq O(O_x) \setminus O_x$ ALREADY gives $d_2^+(x) \ge |O_{y^*}| = d$, so **$x \notin S_{\mathrm{neg}}$**! Moreover, every $w \in C$ ($|C| = d - 1$) lies in $G_u \subseteq S_{\mathrm{pos}}$, AND has **two distinct in-neighbors outside $S_{\mathrm{neg}}$**: its cycle predecessor $w_{\mathrm{prev}} \in C \subseteq S_{\mathrm{pos}}$ (so $w_{\mathrm{prev}} \notin S_{\mathrm{neg}}$) and $x \notin S_{\mathrm{neg}}$ (since $x \notin C$). Therefore **$|I_w \cap S_{\mathrm{neg}}| \le d - 2$ for every $w \in C$!**

### Step 4: Fractional Charging $S_{\mathrm{neg}} \to S_{\mathrm{pos}}$ & `6`-Regular `CH(4)`
Partition $S_{\mathrm{neg}} = S_{\mathrm{neg}}^{(1)} \sqcup S_{\mathrm{neg}}^{(2)}$, where $S_{\mathrm{neg}}^{(1)} := \{u \in S_{\mathrm{neg}} : O_u \subseteq S_{\mathrm{pos}}\}$ and $S_{\mathrm{neg}}^{(2)} := S_{\mathrm{neg}} \setminus S_{\mathrm{neg}}^{(1)}$ (every $u \in S_{\mathrm{neg}}^{(2)}$ is in Case B1b with $|O_u \cap S_{\mathrm{pos}}| = d - 1$ and $|I_w \cap S_{\mathrm{neg}}| \le d - 2$ for all $w \in O_u \cap S_{\mathrm{pos}}$). Assign weights on $A \cap (S_{\mathrm{neg}} \times S_{\mathrm{pos}})$:
$$w(u, v) := \begin{cases} \frac{1}{d} & \text{if } u \in S_{\mathrm{neg}}^{(1)}, \\[2pt] \frac{1}{d - 1} & \text{if } u \in S_{\mathrm{neg}}^{(2)}. \end{cases}$$
Every $u \in S_{\mathrm{neg}}$ sends total weight $1$ ($d \cdot \tfrac{1}{d} = 1$ or $(d - 1) \cdot \tfrac{1}{d - 1} = 1$). Every $v \in S_{\mathrm{pos}}$ receives total weight:
- at most $d \cdot \tfrac{1}{d} = 1$ if $I_v \cap S_{\mathrm{neg}}^{(2)} = \emptyset$;
- at most $|I_v \cap S_{\mathrm{neg}}| \cdot \tfrac{1}{d - 1} \le \frac{d - 2}{d - 1} < 1$ if $I_v \cap S_{\mathrm{neg}}^{(2)} \ne \emptyset$.

Summing $w(u, v)$ over $A \cap (S_{\mathrm{neg}} \times S_{\mathrm{pos}})$ gives $|S_{\mathrm{neg}}| \le |S_{\mathrm{pos}}|$. Since $d_2^+(u) = d - 1$ for all $u \in S_{\mathrm{neg}}$ (Step 1(1)),
$$\sum_{v \in V} \bigl(d_2^+(v) - d\bigr) \;\ge\; |S_{\mathrm{pos}}| - |S_{\mathrm{neg}}| \;\ge\; 0 \;\implies\; |H_2(D)| \;\ge\; 2dn \;=\; 2|A|.$$
Finally, for $d = 6$ and $D \in \mathrm{QFree}(4)$, chaining with `qfree4_eqc2_implies_regular_bound` ([MEQC2AndLinialShoshani.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MEQC2AndLinialShoshani.lean#L2312)) — since $D \in \mathrm{QFree}(4)$ implies $H_2(D) \cap H_2(D)^T = \emptyset$, so $2(6n) \le |H_2(D)| \le \binom{n}{2}$ — yields $25 \le n$. $\square$

*Boundary note ($d = 7$, `QFree(4)`):* An elementary 10-line check (verified on 500 random 7-vertex digraphs in **Check 5**) shows every $7$-vertex $\mathrm{QFree}(4)$ digraph still has $\delta^+ \le 1$, so every $7$-regular $\mathrm{QFree}(4)$ digraph still satisfies $d_2^+(u) \ge 6 = d - 1$. However, at $d = 7$ (`QFree(4)`), $D[O_u]$ can be a $C_5$ + 2 vertices with $e(H) = 16$, giving $e(O_u, Y_u) = 33 \le 37$ — the exact first degree where $D[Y_u]$ ($|Y_u| = 6$) is NOT forced to be acyclic (it can contain a $C_5$)! Closing $d \ge 7$ regular `CH(4)` therefore genuinely crosses into the all-$d$ regime.

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 5** (`Cay(Z_16,{1..5})`, `C_6[4, C_5]`, `Cay(Z_25,{1..6})`, `Cay(Z_29,{1..6})`, `C_6[5, C_6]`, plus 500 random 7v `QFree(4)` $\delta^+ \le 1$ checks).

---

## §6. `[PROVED]` Theorem `S1-6` — Universal `L-DEL1` Arc-Deletion Monotonicity & Arc-Only Hull Equivalence

**Statement `[PROVED]`:**
1. **Universal `L-DEL1` for `BMHall` and `($\mathcal{B}_{1/2}^{(m)}$-HALL)`:** Let $D = (V, A) \in \mathrm{QFree}(2)$, and suppose $e = (u_0, v_0) \in A$ satisfies $d^+(u_0) > d^-(u_0)$ and $d^-(v_0) > d^+(v_0)$. Let $D' := D - e$. Then
   $$\mathrm{deficit}_{\mathrm{BM}}(D) \;\le\; \mathrm{deficit}_{\mathrm{BM}}(D') \qquad \text{and} \qquad \mathrm{deficit}_{\mathrm{BM}, 1/2}(D) \;\le\; \mathrm{deficit}_{\mathrm{BM}, 1/2}(D').$$
   In particular, any arc-minimal counterexample to `BMHall` or `($\mathcal{B}_{1/2}^{(m)}$-HALL)` satisfies $e(\Delta, \Sigma) = 0$, where $\Delta = \{u : d^+(u) > d^-(u)\}$ and $\Sigma = \{v : d^-(v) > d^+(v)\}$.
2. **Arc-Only Neighborhood-Hull Formulation (`Lemma S1-L1`):** For any Eulerian $D = (V, A) \in \mathrm{QFree}(2)$:
   - `($\mathcal{B}$-HALL)` $\iff$ for all $\mathcal{A}, \mathcal{B} \subseteq A$ (writing $A_u = \{v : (u, v) \in \mathcal{A}\}$, $B_w = \{v : (v, w) \in \mathcal{B}\}$, $R(\mathcal{A}) = \bigcup_u \{u\} \times (A_u \cup O(A_u))$, $C(\mathcal{B}) = \bigcup_w (B_w \cup I(B_w)) \times \{w\}$):
     $$|\mathcal{A} \cap \mathcal{B}| \;\le\; \bigl|(R(\mathcal{A}) \cup C(\mathcal{B})) \setminus (\mathcal{A} \cup \mathcal{B})\bigr|.$$
   - `($\mathcal{B}_{1/2}$-HALL)` $\iff$ for all $\mathcal{A}, \mathcal{B} \subseteq A$ (writing $R_A(\mathcal{A}) := R(\mathcal{A}) \cap A$, $C_A(\mathcal{B}) := C(\mathcal{B}) \cap A$):
     $$|\mathcal{A} \cap \mathcal{B}| \;\le\; \bigl|(R_A(\mathcal{A}) \cup C_A(\mathcal{B})) \setminus (\mathcal{A} \cup \mathcal{B})\bigr| \;+\; \frac{1}{2}\sum_{u \in V} |O(A_u) \setminus O_u| \;+\; \frac{1}{2}\sum_{w \in V} |I(B_w) \setminus I_w|.$$

**Proof (5 lines for (1); 3 lines for (2)):**
1. Deleting $e = (u_0, v_0)$ decreases $d^+(u_0)$ by $1$ (still $\ge d^-(u_0)$) and $d^-(v_0)$ by $1$ (still $\ge d^+(v_0)$), so $m_v(D') = m_v(D)$ for all $v \in V$; hence the total target supply $2 \sum_v m_v$ is **identical** in $D$ and $D'$. For `BMHall`, $A(D') \subset A(D)$, $H_2(D') \subseteq H_2(D)$, and every arc's admissible sink star in $D'$ is a subset of its star in $D$, so every feasible flow in $D'$ remains feasible in $D$, giving $\mathrm{maxflow}(D') \le \mathrm{maxflow}(D)$. For `($\mathcal{B}_{1/2}^{(m)}$-HALL)`, every sink $(x, y) \ne (u_0, v_0)$ has the same type (arc vs non-arc) in $D'$ and $D$, while if $(u_0, v_0) \in H_2(D') \setminus A(D')$, its split sink capacity $(\tfrac{1}{2} \text{ for } P,\; \tfrac{1}{2} \text{ for } Q)$ in $D'$ is **strictly dominated** by the shared capacity $1$ at the arc sink $(u_0, v_0) \in A(D)$; hence again every feasible flow in $D'$ remains feasible in $D$, yielding $\mathrm{deficit}_{\mathrm{BM},1/2}(D) \le \mathrm{deficit}_{\mathrm{BM},1/2}(D')$.
2. For Eulerian $D$, $|\mathcal{A}| + |\mathcal{B}| = |\mathcal{A} \cup \mathcal{B}| + |\mathcal{A} \cap \mathcal{B}|$. Since $\mathcal{A} \cup \mathcal{B} \subseteq R(\mathcal{A}) \cup C(\mathcal{B})$, subtracting $|\mathcal{A} \cup \mathcal{B}|$ from both sides of Carbon's Neighborhood-Hull Equivalence (`Lemma C3-L1(2)`) gives the first display; decoupling the non-arc contribution into $\tfrac{1}{2}|R(\mathcal{A}) \setminus A| + \tfrac{1}{2}|C(\mathcal{B}) \setminus A|$ gives the second. $\square$

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 6** (`144` random `L-DEL1` deletions verified for both `BMHall` and `($\mathcal{B}_{1/2}^{(m)}$-HALL)`).

---

## §7. `[PROVED]` Theorem `S1-7` — Tournament Dominance-Poset Theory & Interior Concavity Exclusion

**Statement `[PROVED]`:** Let $T = (V, A)$ be any finite tournament ($|V| = n$). Define $x_v := d_T^+(v) - d_T^-(v)$, $L_1(T) := \sum_{v \in V} |x_v|$, and the **dominance relation**
$$P_{\mathrm{dom}}(T) := \{(w, u) \in A : O_u \subseteq O_w\}.$$
Then:
1. **Exact Equivalence & Blowup Law:**
   - $(u, w) \notin H_2(T) \iff w \succ_{\mathrm{dom}} u \iff$ the arc $w \to u$ lies in **$0$ directed $3$-cycles** of $T$.
   - $P_{\mathrm{dom}}(T)$ is a **strict partial order** on $V$, $|H_2(T)| = n(n - 1) - |P_{\mathrm{dom}}(T)|$, and **`M-EQC2` holds on $T$ $\iff |P_{\mathrm{dom}}(T)| \le L_1(T)$**.
   - **Weighted Equivalence:** `M-EQC2` holds on all finite tournaments $\iff$ for every tournament $T$ and every $w \in \Delta_V := \{w \ge 0 : \sum_v w_v = 1\}$,
     $$F_T(w) \;:=\; \sum_{v \in V} w_v\,\bigl|w(O_v) - w(I_v)\bigr| \;-\; \sum_{(a, b) \in P_{\mathrm{dom}}(T)} w_a w_b \;\ge\; 0.$$
2. **Exact Quadratic Dominance Inequality (Sharp on $TT_n$):** Writing $d_P^+(v) := |\{u : v \succ_{\mathrm{dom}} u\}|$ and $d_P^-(v) := |\{w : w \succ_{\mathrm{dom}} v\}|$,
   $$2 \sum_{v \in V} \bigl(d_P^+(v) - d_P^-(v)\bigr) x_v \;\ge\; \sum_{v \in V} \bigl(d_P^+(v)^2 + d_P^-(v)^2\bigr) \;+\; 2|P_{\mathrm{dom}}(T)|,$$
   with **exact equality on every transitive tournament $TT_n$**.
3. **Median-Order Forwardness:** In EVERY median order $(v_1, \dots, v_n)$ of $T$ (maximizing forward arcs), every dominance pair $(w, u) \in P_{\mathrm{dom}}(T)$ is **forward** ($\mathrm{pos}(w) < \mathrm{pos}(u)$).
4. **Weighted Interior Minimizer Exclusion:** At any interior local minimizer $w^* \in \operatorname{int}(\Delta_V)$ of $F_T$ on $\Delta_V$, partition $V = V_+ \sqcup V_0 \sqcup V_-$ by the sign of $s_v(w^*) := w^*(O_v) - w^*(I_v)$. Then:
   - $V_0$ is a **nonempty antichain** of $P_{\mathrm{dom}}(T)$;
   - every arc $(a, b) \in A \cap (V_+ \times V_-)$ MUST be separated by some $z \in V_0$ (either $a \to z \to b$ or $b \to z \to a$).

**Proof:**
1. For $u \ne w$, $(u, w) \notin H_2(T) \iff w \to u$ and there is no $v$ with $u \to v \to w \iff w \to u$ and $O_u \cap I_w = \emptyset \iff w \to u$ and $O_u \subseteq O_w$ (since $T$ is a tournament). Transitivity and asymmetry of $P_{\mathrm{dom}}$ are immediate from $O_u \subsetneq O_w$. For `M-EQC2`, $2\sum_v m_v = \sum_v (n - 1 - |x_v|) = n(n-1) - L_1(T)$, so $2\sum_v m_v \le |H_2(T)| = n(n-1) - |P_{\mathrm{dom}}| \iff |P_{\mathrm{dom}}| \le L_1(T)$. For weighted equivalence: $(\Leftarrow)$ takes $w_v = 1/n$; $(\Rightarrow)$ approximates any $w \in \operatorname{int}(\Delta_V)$ by odd-integer ratios $m_v / \sum m_u$ ($m_v \ge 3$ odd) and blows up each $v$ into an $m_v$-vertex regular tournament $R_v$ (where internal arcs lie in 3-cycles, so $P_{\mathrm{dom}}(\widetilde{T})$ consists precisely of $R_a \times R_b$ for $(a, b) \in P_{\mathrm{dom}}(T)$, and $L_1(\widetilde{T}) = \sum_v m_v |m(O_v) - m(I_v)|$).
2. For each $(w, u) \in P_{\mathrm{dom}}$, $O_w = \{u\} \sqcup O_u \sqcup (O_w \cap I_u)$, so $d_T^+(w) - d_T^+(u) = 1 + |O_w \cap I_u|$, hence $x_w - x_u = 2 + 2|O_w \cap I_u|$. For fixed $w$, every pair $u_1, u_2 \in D^+(w)$ has an arc between them (say $u_1 \to u_2$), placing $u_1 \in O_w \cap I_{u_2}$, so $\sum_{u \in D^+(w)} |O_w \cap I_u| \ge \binom{d_P^+(w)}{2}$. Symmetrically, for fixed $u$, $\sum_{w \in D^-(u)} |O_w \cap I_u| \ge \binom{d_P^-(u)}{2}$. Summing over $w$ and $u$ and adding gives $2\sum_{(w, u) \in P_{\mathrm{dom}}} |O_w \cap I_u| \ge \tfrac{1}{2}\sum_v (d_P^+(v)^2 + d_P^-(v)^2) - |P_{\mathrm{dom}}|$. Substituting into
   $$2 \sum_v (d_P^+(v) - d_P^-(v)) x_v = 2 \sum_{(w, u) \in P_{\mathrm{dom}}} (x_w - x_u) = 4|P_{\mathrm{dom}}| + 4 \sum_{(w, u) \in P_{\mathrm{dom}}} |O_w \cap I_u|$$
   yields the inequality (and equality holds on $TT_n$ since $O_w \cap I_u = D^+(w) \cap I_u = O_w \cap D^-(u)$).
3. Suppose $w \succ_{\mathrm{dom}} u$ has $u = v_a, w = v_b$ with $a < b$, and let $M := \{v_{a+1}, \dots, v_{b-1}\}$. Swapping $u$ and $w$ changes the forward arc count by $1 + (|O_w \cap M| - |O_u \cap M|) + (|I_u \cap M| - |I_w \cap M|) \ge 1 > 0$ (since $O_u \subseteq O_w$ and $I_w \subseteq I_u$), contradicting median-order maximality.
4. If $z_1 \succ_{\mathrm{dom}} z_2$ in $V_0$, then $O_{z_2} \cup \{z_2\} \subseteq O_{z_1}$ and $I_{z_1} \cup \{z_1\} \subseteq I_{z_2}$, forcing $0 = s_{z_1}(w^*) \ge s_{z_2}(w^*) + w_{z_1}^* + w_{z_2}^* > 0$, contradiction; hence $V_0$ is an antichain of $P_{\mathrm{dom}}$. Next, let $a \in V_+, b \in V_-$ with $a \to b$, and suppose no $z \in V_0$ separates $a, b$. Along $w(t) := w^* + t(e_a - e_b)$, $s_z(w(t)) \equiv 0$ for all $z \in V_0$, so near $t = 0$, $F_T(w(t))$ is a smooth quadratic with $t^2$-coefficient $-2(\mathbf{1}[a \to b] - \mathbf{1}[b \to a]) + \mathbf{1}[a \succ_{\mathrm{dom}} b] = -2 + \mathbf{1}[a \succ_{\mathrm{dom}} b] \le -1 < 0$, contradicting local minimality! Finally, if $V_0 = \emptyset$, then $e(V_+, V_-) = 0$, so every $b \in V_-$ beats every $a \in V_+$, yielding $\sum_{a \in V_+} w_a^* s_a(w^*) = -w^*(V_+) w^*(V_-) \le 0 \implies V_+ = \emptyset$ (or $V_- = \emptyset$), whence $\sum_v w_v^* s_v(w^*) = 0$ forces $V_+ = V_- = \emptyset$, impossible! $\square$

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 8** (all `1,024` 5v tournaments + `800` random 6..15v tournaments).

---

## §8. `[OBSTRUCTION]` Sharp Refutations (Proposition `S1-O1` & `Prop C3-O1`)

**Proposition `S1-O1` `[OBSTRUCTION]`:** Three natural strengthening shortcuts are **rigorously false**:
- **(a) 1-Step Row-Hall on Regular Tournaments ($T_{11}^{\mathrm{obs}}$):** There exists an explicit 11-vertex $5$-regular tournament $T_{11}^{\mathrm{obs}}$ (partition $\{u\} \sqcup A(T_3) \sqcup B_2(T_3) \sqcup R_1(2) \sqcup R_2(2)$, built in `build_T11_rowhall_obstruction()`) and $A \subset O_u$ with $|A| = 3$ such that
  $$|O(A) \setminus O_u| = 2 < 3 = |A|,$$
  while $|A \cup O(A)| = 7 \ge 6 = 2|A|$ (`Thm S1-2` holds!). Thus even on regular tournaments, trading inside $A$ is strictly necessary.
- **(b) No Degree-Only Capacity Split on All Tournaments ($T_{20}^{\mathrm{obs}}$):** There exists **NO** function $F : \mathbb{N}^2 \to [0, 1]$ (with $F(d^+(u), d^+(w)) + F(n - 1 - d^+(w), n - 1 - d^+(u)) \le 1$, reversal-symmetric) that validates `BMHall` via $c_P(u, w) = F(d^+(u), d^+(w))$ on all tournaments!
  - *Proof (4 lines):* On $TT_{20}$ (scores $19, 18, \dots, 0$), let $u$ have $d^+(u) = 11$ ($m_u = 8$) and $w$ have $d^+(w) = 10$ ($m_w = 9$). On $TT_{20}$, $H_2^+(u) = \{10, \dots, 0\}$ (size $11$) and $H_2^-(w) = \{19, \dots, 11\}$ (size $9$); since $m_w = 9 = |H_2^-(w)|$, column $w$ MUST receive $c_Q(x, w) = 1$ on EVERY $x \in H_2^-(w)$, forcing $c_P(u, w) = F(11, 10) = 0$! Now consider the valid Landau tournament $T_{20}^{\mathrm{obs}}$ with score sequence $(11, 10^{15}, 8, 7, 7, 7)$ ($\sum = 190 = \binom{20}{2}$, constructed explicitly in **Check 2**). On $T_{20}^{\mathrm{obs}}$, the vertex $u_{11}$ has $m_{u_{11}} = 8$, yet ALL $15$ vertices of score $10$ yield $c_P(u_{11}, w) = F(11, 10) = 0$, leaving at most $19 - 15 = 4 < 8 = m_{u_{11}}$ total capacity on row $u_{11}$! $\square$
- **(c) Uniform $c_P \equiv \tfrac{1}{2}$ on Regular Non-Tournaments & 1-Step Matching `Prop C3-O1`:**
  - On $C_{2L}[r+1, T_{2r+1}]$ (`QFree(2)`) and $C_6[4m, C_5[m]]$ (`QFree(4)` girth 5), every vertex $u$ in the $(4m)$-layer has $|O_u| = 5m$ and $|O(O_u) \setminus O_u| = 4m < 5m$, refuting uniform $c_P \equiv \tfrac{1}{2}$ on regular `QFree(4)` digraphs.
  - Re-verified Carbon's **`Prop C3-O1`** (**Check 6**): 1-step matching $A \to H_2 \setminus A$ fails with deficit $5$ on `D21(2, 5)`, $9$ on `D21(2, 9)` (girth 5), $14$ on `D21(3, 7)`, and $18$ on `Lift_TT4`, while **both `($\mathcal{B}$-HALL)` and `($\mathcal{B}_{1/2}$-HALL)` hold with deficit `0`** on all four!
- *(Additional tested dead-ends documented to prevent duplication):* $|H_2|$-density split $c_P = \mathrm{clamp}(\tfrac{1}{2} + \lambda(\tfrac{m_u}{|H_2^+(u)|} - \tfrac{m_w}{|H_2^-(w)|}))$ failed `64/300` larger tournaments and `G_37`; hybrid poset + half-nonarc static split failed `5/400` non-transitive DAGs; uniform inverse-degree $1/\deg_{\mathcal{H}}(p)$ 1-step flow gave $5/6 < 1$ on $T_7$; proportional split $|P_{++}| \le \tfrac{|V_+|}{n} h$ failed on $TT_2 \to T_5 \to TT_2$ ($11 > 10.89$).

---

## §9. `[CONJECTURE]` Two Zero-Violation Discovery Engines for Cycle 4

### Conjecture `S1-C1` `[CONJECTURE]` — Half-NonArc Decoupled `($\mathcal{B}_{1/2}$-HALL)` & `($\mathcal{B}_{\mathrm{unif},1/2}^{(m)}$-HALL)`
> **Statement:** Every finite $D \in \mathrm{QFree}(2)$ satisfies **`($\mathcal{B}_{1/2}^{(m)}$-HALL)`** and **`($\mathcal{B}_{\mathrm{unif},1/2}^{(m)}$-HALL)`** — i.e., fixing $c_P = c_Q = \tfrac{1}{2}$ on **every non-arc** $(u, w) \in H_2(D) \setminus A$ (coupling $P$ and $Q$ ONLY on the arc set $A$!) STILL admits a saturating fractional flow!

**Why this is a breakthrough structural simplification:**
1. **Unifies ALL FOUR non-TT-free proved infinite families under one roof:** Posets (`Thm S1-1`), Regular Tournaments (`Thm S1-2`), Eulerian $\Delta \le 2$ (`Thm S1-3`), and $d$-Regular `QFree(d)` & `QFree(d-1)` (`Thm S1-4`) ALL satisfy `($\mathcal{B}_{1/2}$-HALL)` unconditionally (while TT-free `Thm 3A-3` uses coupled non-arc AM–GM weights, every TT-free benchmark tested ALSO passes `($\mathcal{B}_{1/2}$-HALL)` with deficit `0`!).
2. **Eliminates $H_2 \setminus A$ coupling completely:** By `Lemma S1-L1`, Eulerian `($\mathcal{B}_{1/2}$-HALL)` is purely an inequality on $\mathcal{A}, \mathcal{B} \subseteq A$:
   $$|\mathcal{A} \cap \mathcal{B}| \;\le\; \bigl|(R_A(\mathcal{A}) \cup C_A(\mathcal{B})) \setminus (\mathcal{A} \cup \mathcal{B})\bigr| \;+\; \frac{1}{2}\sum_u |O(A_u) \setminus O_u| \;+\; \frac{1}{2}\sum_w |I(B_w) \setminus I_w|.$$
   For TT-free Eulerian digraphs ($R_A(\mathcal{A}) = \mathcal{A}$, $C_A(\mathcal{B}) = \mathcal{B}$), this reduces to $|\mathcal{A} \cap \mathcal{B}| \le \tfrac{1}{2}\sum_u |O(A_u) \setminus O_u| + \tfrac{1}{2}\sum_w |I(B_w) \setminus I_w|$ (which equals `EQC(2)` at $\mathcal{A} = \mathcal{B} = A$), and has **`0` violations** across ALL `10,000+` tested graphs (incl. `G_28`, `G_37`, `W3_2`, `D21(2,9)`, `D21(3,13)`, `Lift_TT5`, `Obs1_8v`, `Obs1_12v`, `C_4[5, T_9]`, `C_6[8, C_5[2]]`, all `729` 4v oriented graphs, all `1,024` 5v tournaments, `4,000` 6v tournaments, `1,296` asymmetric 3-block gadgets, `250` random 6..11v tournaments, `80` random DAGs, `40` irregular Eulerian `QFree(4)`, and SA)!
3. **Preserves `L-DEL1` monotonicity (`Thm S1-6`)!**

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 7** (`0` violations across `729` 4v + `1,024` 5v + `10` hard Eulerian + `370` random/QFree(4) graphs).

### Conjecture `S1-C2` `[CONJECTURE]` — Tournament Dominance $L_1$-Contraction & 3-Cycle Matching $R \to N$
> **Statement:** For every finite tournament $T = (V, A)$ with $V_+ := \{v : x_v \ge 0\}$, $V_- := \{v : x_v < 0\}$, $h := \tfrac{1}{2} L_1(T)$:
> - **(a) Dominance $L_1$-Contraction:** $L_1(P_{\mathrm{dom}}(T)) \le L_1(T)$ (immediately implies **`M-EQC2` on all tournaments** by chaining with `Thm S1-1` / Linial–Shoshani: $|P_{\mathrm{dom}}(T)| \le L_1(P_{\mathrm{dom}}(T)) \le L_1(T)$!).
> - **(b) Split Inequalities `(I)` & `(II)` + 3-Cycle Matching:** Since $w \succ_{\mathrm{dom}} u \implies x_w > x_u$, we have $P_{\mathrm{dom}} \cap (V_- \times V_+) = \emptyset$, so $P_{\mathrm{dom}} = P_{++} \sqcup P_{--} \sqcup P_{\mathrm{cross}}$ where $P_{\mathrm{cross}} := P_{\mathrm{dom}} \cap (V_+ \times V_-)$. Both halves satisfy **`(I)`** $|P_{\mathrm{cross}}| \le h$ and **`(II)`** $|P_{++}| + |P_{--}| \le h$ separately! Moreover, `(I)` admits a **1-step combinatorial witness**: in the bipartite graph between reversed cut arcs $R := E_T(V_-, V_+)$ and non-dominating forward cut arcs $N := E_T(V_+, V_-) \setminus P_{\mathrm{dom}}$ where $(u, w) \in R$ is linked to $(w, v) \in N$ or $(v, u) \in N$ whenever $u \to w \to v \to u$ is a 3-cycle, there ALWAYS exists an **$R$-saturating matching** (giving $|R| \le |N| \implies |P_{\mathrm{cross}}| = |E_T(V_+, V_-)| - |N| \le |E_T(V_+, V_-)| - |R| \le h$!).

*Verification:* [verify_cycle3_slot1.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/cycle3_slot1_combinatorial_bhall/verify_cycle3_slot1.py) **Check 8** (`0` violations across all `1,024` 5v + `800` random 6..15v tournaments; `0 / 23,024` incl. SA during exploration).

---

## §10. Lean 4 Formalization Blueprint (Zero Determinants, Zero Linear Algebra)

All five closed theorems (`S1-1`–`S1-5`) and `S1-6` are directly formalizable on top of [BHallAndDetuning.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/BHallAndDetuning.lean) and [MEQC2AndLinialShoshani.lean](file:///c:/Users/briel/OneDrive/Documents/lean-ch/LeanCH/DATG/MEQC2AndLinialShoshani.lean) using only `Finset`, `Fintype`, and Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective` / double-counting):

1. **`six_regular_CH4_unconditional`** (HIGHEST PRIORITY — immediate headline Lean milestone in `MEQC2AndLinialShoshani.lean`!):
   - Add `theorem dRegular_qfree_pred2_eqc2 {n d : ℕ} (hd : 5 ≤ d) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe (d - 2)) (hreg : D.DoublyRegular d) : 2 * arcCount D ≤ twoBallCount D` (exact 4-step proof in §5; ~220 lines of pure `Finset` / cycle arithmetic, mirroring `dRegular_qfree_pred_eqc2`).
   - Chain in 2 lines with `qfree4_eqc2_implies_regular_bound` to obtain:
     `theorem six_regular_CH4_unconditional {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular 6) : 25 ≤ n`.
2. **`poset_bUnifHall_and_bMHall` & `poset_strict_linial_shoshani`** (in `BHallAndDetuning.lean`, ~80 lines): directly formalizes Theorem `S1-1` (6-line reverse topological sort on $U = A_u \cup O(A_u)$).
3. **`regTournament_bHall`** (in `BHallAndDetuning.lean`, ~60 lines): directly formalizes Theorem `S1-2` (5-line degree sum over $B = V \setminus (\{u\} \cup A \cup O(A))$).
4. **`maxDeg2_eulerian_bHall`** & **`dRegular_qfree_pred_bHall`** (in `BHallAndDetuning.lean`, ~180 lines combined): upgrades both `maxDeg2_eulerian_eqc2` and `dRegular_qfree_pred_eqc2` to full `BHallHolds D`!
5. **`bMHall_L_DEL1`** (in `BHallAndDetuning.lean`, ~50 lines): formalizes Theorem `S1-6(1)` directly alongside `meqc2_L_DEL1`.

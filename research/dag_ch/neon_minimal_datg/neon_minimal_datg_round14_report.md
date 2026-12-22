# Neon XHigh Finite-Minimal CH3 Closer — Round 14 Report (Decoupled & Blow-Up-Invariant 4-Weight Pruning $U_{2,4}^{\text{dom}}$, Exact Heterogeneous Blow-Up Invariance, Necessary Sub-Conjectures `B0`/`Hall-Seymour`/`M_ab`, & Sharp Ansatz Barriers)

**Status Ledger (Strike 1, Round 1 of 2 on `Master Conjecture U_{2,4}^{skew}` — Zero Zeno):**
- **Theorem R14-1** (Exact Decoupling of 4-Weight `OAI.Pruning` Eliminating Conflict Coupling $u_{ki} + v_{ik} \le 1$, Dominated Sub-Cone $U_{2,4}^{\text{dom}}(A, x)$ with $0 \le u_4 \le u_2$, Exact Primal-Dual Chain $U_{2,4}^{\text{skew}} \le U_{2,4}^{\text{dec}} \le U_{2,4}^{\text{dom}} \le U_{2,0}^{\text{skew}}$ and $M_{ab} \le U_{2,4}^{\text{dom}}$, and 3-Line Closure of Unrestricted Regular & Irregular `CH(3)` From $U_{2,4}^{\text{dom}}(A, x) \le 0$): **`PROVED`** (exact decoupling, primal-dual identities to `2.78e-17`, and 3-line reduction) / **`CONJECTURED-PROMISING`** ($U_{2,4}^{\text{dom}}(A, x) \le 0$)
- **Theorem R14-2** (Exact Heterogeneous Blow-Up Invariance $U_{2,4}^{\text{dom}}(H[B_1, \dots, B_m], x_{H[B]}) = U_{2,4}^{\text{dom}}(H, x_H)$ for Every Triangle-Free Base $(H, x_H)$ and Arbitrary Regular Triangle-Free Blocks $B_u$ with $a_{B_u}(\text{unif}) = 0$ — Verified to `0.00e+00`–`2.78e-17`, Instantly Collapsing Neon #1's 61-Vertex `Barrier 15(2)` to 7-Vertex $C_7^{1,2}$ with Exact Value $-\frac{3}{244}$ and Collapsing `Astra11v` & `C_4[C_8^{1,3}, C_5, 1, 1]` to 4-Vertex $C_4$!): **`PROVED`**
- **Theorem R14-3** (Exact Necessary Sub-Conjectures via Explicit Gadgets: $C_4[c] \cup H$ Reduction Proving $(U_{2,4}^{\text{skew}} \le 0) \implies \mathbf{B0} \implies \mathbf{\text{Weighted Hall-Seymour (TF)}}$, Plus Zero-Violation Audits of Weighted Hall-Seymour (`0 / 1,167` $|S| \ge 4$ TF circulants $n = 15..27$; `0 / 6,324` wider sweep), `B0` (`0 / 64` strict-positive-$x$ SC TF polytopes; `0 / 324` wider sweep), and Single-Vertex $M_{ab}^{\text{1v}}$ (`0 / 200` extreme-weight SC TF)): **`PROVED`** (gadget reduction) / **`CONJECTURED-PROMISING`** (`Hall-Seymour`, `B0`, $M_{ab}^{\text{1v}}$)
- **Barrier R14-1** (Exact 7-Vertex Integer-Weight Counterexample `H7`, $w = (1, 1, 25, 1, 38, 17, 18)/101$, Falsifying the Proportional Equality Ansatz $u_4 = u_2$ at `+0.07213579 > 0` While $U_{2,4}^{\text{dom}} = 0.000000 \le 0$ and $U_{2,4}^{\text{skew}} = -0.386139 < 0$): **`BARRIER (PROVED)`**
- **Barrier R14-2** (**PROJECT-SAVING CATCH!** Exact 28-Vertex Strongly-Connected Integer-Weight Blow-Up `A7[C_4]`, $w_{\text{base}} = (29, 170, 157, 192, 172, 175, 105)/1000$, Falsifying BOTH the 2-Vertex+1-Vertex Closed-Form Bound $U_{\text{2v1v}} = +0.00145455 > 0$ AND the One-Line Ratio Law $\alpha_+ = +0.130719 > \beta_- = 0$, While $U_{2,4}^{\text{dom}}(A_7[C_4]) = U_{2,4}^{\text{dom}}(A_7) = -\frac{83}{4000} = -0.02075000 < 0$ via the Chordless $C_4$ Witness $u_2 = \frac{1}{4}\mathbf{1}_{\{2,3,4,5\}}, u_4 = \frac{1}{4}\mathbf{1}_{\{2,4,5\}}$!): **`BARRIER (PROVED)`**

---

## 1. Theorem R14-1 (`PROVED` / `CONJECTURED-PROMISING`): Complete Decoupling & Blow-Up-Invariant Sub-Cone $U_{2,4}^{\text{dom}}$

In `Theorem R13-1` (`OAI.Pruning` on $(V_1, V_2, V_3, V_4)$), dropping the single conflict-coupling constraint $u_{ki} + v_{ik} \le 1$ from the dual polytope $\mathcal{P}$ completely decouples $(p, u)$ from $(q, v)$: the optimal $(p, u)$ attains $\sum_i u_2(i)\, a_i(x)$ row by row, while the optimal $(q, v)$ decomposes by tail vertex $i \in V$ into $\sum_i x_i\, a_i(u_4;\; u_2)$, where
$$a_i(u_4;\; u_2) \;:=\; \max_{S^+ \subseteq N^+(i)}\Big[u_4(S^+) - u_2\big(G(i) \cap N^+(S^+)\big)\Big].$$

### Theorem R14-1 (Decoupled & Dominated 4-Weight `OAI.Pruning` — `PROVED`)
For **every** finite triangle-free oriented graph $D = (V, E)$ (nonedges $F$, skew vector $h := (A^T - A)x$) and **every** probability vector $x \in \Delta_n$, define:
$$U_{2,4}^{\text{dec}}(A, x) \;:=\; \min_{\substack{u_2 \in \Delta_n,\; u_4 \ge 0\\ u_2^T h \;\ge\; 0}} \Big[\sum_{i \in V} u_2(i)\, a_i(x) + \sum_{i \in V} x_i\, a_i(u_4;\; u_2) - \sum_{s \in V} u_4(s)\, b_s(x)\Big],$$
$$\mathbf{U_{2,4}^{\text{dom}}(A, x) \;:=\; \min_{\substack{u_2 \in \Delta_n,\; 0 \le u_4 \le u_2\\ u_2^T h \;\ge\; 0}} \Big[\sum_{i \in V} u_2(i)\, a_i(x) + \sum_{i \in V} x_i\, a_i(u_4;\; u_2) - \sum_{s \in V} u_4(s)\, b_s(x)\Big].}$$
Then:
1. **Exact Global Hierarchy & 3-Line Closure of Unrestricted `CH(3)`:**
   $$u_2^{*T}(I + 3A - J)x \;\le\; U_{2,4}^{\text{skew}}(A, x) \;\le\; U_{2,4}^{\text{dec}}(A, x) \;\le\; U_{2,4}^{\text{dom}}(A, x) \;\le\; U_{2,0}^{\text{skew}}(A, x).$$
   In particular, proving **`Conjecture U_{2,4}^{dom}(A, x) <= 0`** immediately proves `Master Conjecture U_{2,4}^{skew}(A, x) <= 0` and closes **unrestricted regular & irregular `CH(3)`** in 3 lines with **zero conflict coupling $u_{ki} + v_{ik} \le 1$**!
2. **Exact Conflict-Free Dual of $U_{2,4}^{\text{dom}}(A, x)$:** Introducing the Lagrange multiplier $w_s \ge 0$ for $u_4(s) \le u_2(s)$ and eliminating $w_s = \big(b_s(x) - \sum_{i \in N^-(s)} x_i q_{is}\big)_+$ yields:
   $$\mathbf{U_{2,4}^{\text{dom}}(A, x) \;=\; \max_{\substack{q \in [0, 1]^E,\; v \in [0, 1]^F,\; \eta \ge 0\\ q_{is} \le v_{ik} \text{ if } i \to s \to k,\, (i, k) \in F}} \min_{i \in V}\Big[a_i(x) - \sum_{k \in G(i)} x_k v_{ki} - \Big(b_i(x) - \sum_{j \in N^-(i)} x_j q_{ji}\Big)_+ - \eta\, h_i\Big].}$$
3. **Unification with $M_{ab}$:** Setting $q \equiv 0, v \equiv 0$ in the dual immediately yields the exact lower bound
   $$M_{ab}(A, x) \;:=\; \min_{\substack{u_2 \in \Delta_n\\ u_2^T h \;\ge\; 0}} u_2^T\big(a(x) - b(x)\big) \;\le\; U_{2,4}^{\text{dom}}(A, x).$$

*Lab Verification (§1, max primal-dual error `2.78e-17`):*

| Benchmark | $U_{2,4}^{\text{skew}}$ | $U_{2,4}^{\text{dec}}$ | $U_{2,4}^{\text{dom}}$ | $U_{2,0}^{\text{skew}}$ | $M_{ab}$ |
|---|---:|---:|---:|---:|---:|
| `H7` (strict `no-Q1`, 7v) | `-0.1606767` | `-0.1606767` | `-0.0791579` | `+0.0000394` | `-0.1706171` |
| `A7` (2v1v killer base, 7v) | `-0.0363214` | `-0.0363214` | `-0.0207500` | `+0.0014545` | `-0.0338364` |
| `Astra11v` (11v) | `-0.0077399` | `-0.0077399` | `-0.0046440` | `+0.0000000` | `-0.0092879` |
| `C4[C8_13, C5, 1, 1]` (15v) | `-0.0400000` | `-0.0400000` | `-0.0400000` | `+0.0000000` | `-0.0800000` |

---

## 2. Theorem R14-2 (`PROVED`): Exact Heterogeneous Blow-Up Invariance of $U_{2,4}^{\text{dom}}$

### Theorem R14-2 (Exact Heterogeneous Blow-Up Invariance — `PROVED`)
Let $(H, x_H)$ be **any** finite triangle-free oriented graph on $m$ vertices, and let $B_1, \dots, B_m$ be **any** regular triangle-free oriented graphs (possibly empty $\overline{K}_r$ or of different sizes/degrees) satisfying $a_{B_u}(\text{unif}) = 0$ and $b_{B_u}(\text{unif}) = 0$ (e.g. $K_1$, $\overline{K}_r$, $C_4$, $C_5$, $C_7^{1,2}$, $C_8^{1,3}$, $C_{3r+1}^{1..r}$, or any regular Abelian Cayley TF block). Let $D := H[B_1, \dots, B_m]$ with block-uniform weights $x_{(u, \alpha)} := x_H(u) / |B_u|$. Then:
$$\mathbf{U_{2,4}^{\text{dom}}\big(H[B_1, \dots, B_m],\; x_{H[B]}\big) \;=\; U_{2,4}^{\text{dom}}(H,\; x_H) \qquad (\text{EXACT EQUALITY!!}).}$$

*5-Line Proof:*
- **($\le$ Primal lift):** Given optimal $(\bar{u}_2, \bar{u}_4)$ on $H$ with $0 \le \bar{u}_4 \le \bar{u}_2$, set $u_2(u, \alpha) := \bar{u}_2(u)/|B_u|$ and $u_4(u, \alpha) := \bar{u}_4(u)/|B_u|$. Since $h^D_{(u,\alpha)} = h^H_u$, $a^D_{(u,\alpha)} = a^H_u$, $b^D_{(u,\alpha)} = b^H_u$, $u_2$ stays skew-feasible and $u_2^T a^D - u_4^T b^D = \bar{u}_2^T a^H - \bar{u}_4^T b^H$. For every $(i, \gamma)$ and $S^+ = S^+_{\text{int}} \sqcup S^+_{\text{ext}} \subseteq N^+_D(i, \gamma)$, internal and external shadows are disjoint: the internal piece is $\frac{\bar{u}_4(i)}{|B_i|}|S^+_{\text{int}}| - \frac{\bar{u}_2(i)}{|B_i|}|G_{B_i}(\gamma) \cap N^+_{B_i}(S^+_{\text{int}})| \le \frac{\bar{u}_2(i)}{|B_i|}(|S^+_{\text{int}}| - |G_{B_i}(\gamma) \cap N^+_{B_i}(S^+_{\text{int}})|) \le 0$ because $\bar{u}_4(i) \le \bar{u}_2(i)$ and $a_{B_i}(\text{unif}) = 0$, while the external piece is $\le a^H_i(\bar{u}_4; \bar{u}_2)$. Hence $U_{2,4}^{\text{dom}}(D, x) \le U_{2,4}^{\text{dom}}(H, x_H)$.
- **($\ge$ Dual lift):** Given optimal $(q^H, v^H, w^H, \eta)$ on $H$, lift by setting $q^D = q^H$ on inter-block arcs, $v^D = v^H$ on inter-block gaps, $w^D_{(u, \alpha)} = w^H_u$, and **$q^D = 0, v^D = 0$ on all internal arcs/gaps**. Every active 2-path $(u, \alpha) \to (s, \beta) \to (k, \gamma)$ has $u \to_H s \to_H k$, which cannot have $u = k$ (since $H$ is oriented), so $(u, k) \in F_H$ and $q^H_{us} \le v^H_{uk}$. Every column and row inequality transfers verbatim, giving $U_{2,4}^{\text{dom}}(D, x) \ge U_{2,4}^{\text{dom}}(H, x_H)$. $\blacksquare$

*Lab Verification (§2, max discrepancy `2.78e-17`):*
- **`Barrier 15(2)` (`61v`) vs `C_7^{1,2}` (`7v`):** BOTH equal exact **`-3/244 = -0.0122950820`** (`diff = 2.26e-17`), matching full `U_{2,4}^{skew}` on Neon #1's 61v killer!
- **`Astra11v` (`11v`) vs `C_4` (`4v`):** BOTH equal `-0.0046439628` (`diff = 0.00e+00`)!
- **`C_4[C_8^{1,3}, C_5, 1, 1]` (`15v`) vs `C_4` (`4v`):** BOTH equal `-0.0400000000` (`diff = 6.94e-18`)!
- **`A7[C_4, C_5, C_7^{1,2}, 1, C_4, 1, 1]` (`23v`) vs `A7` (`7v`):** BOTH equal exact **`-83/4000 = -0.0207500000`** (`diff = 6.94e-18`), attained by the zero-middle-term chordless-$C_4$ witness $u_2 = \frac{1}{4}\mathbf{1}_{\{2,3,4,5\}}, u_4 = \frac{1}{4}\mathbf{1}_{\{2,4,5\}}$ ($x^T a(u_4; u_2) = 0$)!
- **`H7[C_4]` (`28v`) vs `H7` (`7v`):** BOTH equal `-0.0791579158` (`diff = 2.78e-17`), attained by the single-arc witness $(6 \to 1)$ with $u_2 = \frac{1}{2}(e_1 + e_6), u_4 = \frac{1}{2} e_6$!

---

## 3. Theorem R14-3 (`PROVED` / `CONJECTURED-PROMISING`): Exact Necessary Sub-Conjectures

### Theorem R14-3 (Exact Gadget Implication Chain — `PROVED`)
For any triangle-free $(H, x_H)$ with $a^H_v(x_H) > 0$ ($\forall v \in V(H)$), properly partitioning $H$ into $4c$ ($c \ge 2$) nonempty independent sets $I_{j, \alpha}$ and forming $D := C_4[c] \cup H$ with arcs $z_{j, \alpha} \to I_{j, \alpha}$ and weights $x(z_{j, \alpha}) = \frac{1-\epsilon}{4c}$, $x|_H = \epsilon x_H$ ($\epsilon < \frac{1}{4c+1}$) produces a triangle-free graph satisfying $b^D_w(x) = 0$ ($\forall w \in V(D)$), $h_{z_{j, \alpha}} < 0$, and $a^D_v(x) = \epsilon a^H_v(x_H) > 0$ ($\forall v \in H$), hence $U_{2,4}^{\text{skew}}(D, x) = U_{2,0}^{\text{skew}}(D, x) > 0$. By contrapositive:
$$\big(U_{2,4}^{\text{skew}} \le 0\big) \;\Longrightarrow\; \mathbf{B0}\;\big((\forall s,\, b_s(x) = 0) \Rightarrow U_{2,0}^{\text{skew}}(A, x) = 0\big) \;\Longrightarrow\; \mathbf{\text{Weighted Hall-Seymour (TF)}}\;\big(\exists v \in V:\; a_v(x) = 0\big).$$

All three necessary sub-conjectures (plus the stronger single-vertex $M_{ab}^{\text{1v}}$ implied by $U_{2,4}^{\text{dom}} \le 0$ at $q = v = 0$) passed **100% of adversarial tests with 0 violations**:
- **Weighted Hall-Seymour (TF):** `0 / 1,167` violations on $|S| \ge 4$ TF circulants $n = 15..27$ in standalone Lab §3B (`0 / 6,324` across $n = 15..31$, `0 / 954` Abelian Cayley TF, `0 / 750` circulant tournaments, `0 / 150` maximal-dense TF $n = 16..20$ in exploratory sweeps).
- **Conjecture `B0`:** `0 / 64` violations on strict-positive-$x$ ($x_i \ge 10^{-3}$) $b_s(x) = 0$ polytopes of SC TF graphs in Lab §3C (`51` with $\max a > 0$; `0 / 324` in wider sweep).
- **Single-Vertex $M_{ab}^{\text{1v}}$ ($\exists k: h_k \ge 0 \land a_k(x) \le b_k(x)$):** `0 / 200` violations on extreme-weight SC TF graphs in Lab §3D (`max = +0.00e+00`).

---

## 4. Barriers R14-1 & R14-2 (`BARRIER (PROVED)`): Sharp Falsifications Saving Round 15 From False Strengthenings

1. **`Barrier R14-1` (Proportional Equality Ansatz $u_4 = u_2$ Falsified!):**
   On 7-vertex SC TF graph `H7` with exact integer weights $w = (1, 1, 25, 1, 38, 17, 18)/101$, forcing $u_4 = u_2$ yields **`+0.07213579 > 0`** (because vertices with $b_s = 0$ add positive cost to $x^T a(u_4; u_2)$ with zero $-u_4^T b$ credit!), whereas allowing $0 \le u_4 \le u_2$ immediately drops $U_{2,4}^{\text{dom}} = 0.000000 \le 0$ and $U_{2,4}^{\text{skew}} = -0.38613861 < 0$.
2. **`Barrier R14-2` (2-Vertex+1-Vertex Closed-Form $U_{\text{2v1v}} \le 0$ AND Ratio Law $\alpha_+ \le \beta_-$ BOTH Falsified on 28v `A7[C_4]`!):**
   Although $U_{\text{2v1v}} \le 0$ and $\alpha_+ \le \beta_-$ survived `1,000+` unblown strict `no-Q1` SA evaluations (with $\max(\alpha_+/\beta_-) = 0.218$), blowing up base graph `A7` ($w = (29, 170, 157, 192, 172, 175, 105)/1000$) by $C_4$ adds $+\frac{1}{4} x_{\text{base}}(u)$ to $x(N^-(s) \cap N^-(k))$ on every inter-block edge without changing $(h, a, b)$, completely zeroing out $(b_s - \text{common})_+ \equiv 0$ on ALL edges of the 28-vertex strongly-connected TF graph `A7[C_4]`:
   - `U_{2,0}^{skew}(A7[C_4]) = +0.00145455 > 0`,
   - **`U_{2v1v}(A7[C_4]) = +0.00145455 > 0`** (FALSIFIED!),
   - **`alpha_+ = +0.130719 > beta_- = 0.000000`** (FALSIFIED!),
   - **YET `U_{2,4}^{dom}(A7[C_4]) = U_{2,4}^{dom}(A7) = -83/4000 = -0.02075000 < 0`** (`U_{2,4}^{dec} = U_{2,4}^{skew} = -0.02075000 < 0`), saved by `Theorem R14-2`'s chordless-$C_4$ witness!

---

## 5. Conditioned Strict-`no-Q1` Audit & Round 15 Single-Shot Proof Target (Round 2 of 2 Stop-Loss)

Across **362** deterministic extreme-weight SA evaluations strictly inside $U_{2,0}^{\text{skew}} > 10^{-7}$ in Lab §5 (and **> 2,500** total across Probes 1–19), `U_{2,4}^{dom} <= 0`, `U_{2,4}^{dec} <= 0`, and `U_{2,4}^{skew} <= 0` recorded **0 violations** (hardest strict `no-Q1` case: `U20 = +0.000007`, `U24_dom = -0.009699`, `U24_dec = U24_skew = -0.018068`).

- **Standalone Verification Lab:** [neon_minimal_datg_round14_lab.py](research/dag_ch/neon_minimal_datg/neon_minimal_datg_round14_lab.py) — **ALL 5 SECTIONS PASSED WITH 0 VIOLATIONS (`EXIT=0`, `0` warnings under `-W error`, `5.65s`)**.
- **Exact Round 15 Final Strike (Round 2 of 2 on Strike 1):**
  Attack a **direct global $n$-independent proof** of **`Conjecture U_{2,4}^{dom}(A, x) <= 0`** (now completely **conflict-free** and **blow-up-invariant** by Theorems R14-1 & R14-2!) — OR, if it hides a prime high-$n$ counterexample, find it decisively! Specifically:
  1. **Dual Contradiction on $U_{2,4}^{\text{dom}}$ (`Theorem R14-1(2)`):** Prove NO $(q, v) \in [0, 1]^{E \cup F}$ ($q_{is} \le v_{ik}$ on $i \to s \to k, (i, k) \in F$) and $\eta \ge 0$ can satisfy $\forall i \in V:\; a_i(x) - \sum_{k \in G(i)} x_k v_{ki} - (b_i(x) - \sum_{j \in N^-(i)} x_j q_{ji})_+ > \eta h_i$ (first at $q = v = 0$, which is the clean standalone global theorem **$M_{ab}(A, x) \le 0$ / $M_{ab}^{\text{1v}}$**, then lifting to arbitrary $(q, v)$ via threshold rounding $Q_r = \{q_e > r\}$!).
  2. **Vertex-Minimal Prime Reduction + `OAI.Deletion`/`OAI.Pruning`:** Combine `Theorem R14-2` (blow-up invariance $\implies$ prime reduction) with order-/arc-minimal counterexample analysis for **Weighted Hall-Seymour (TF)** and **$U_{2,4}^{\text{dom}}$**!

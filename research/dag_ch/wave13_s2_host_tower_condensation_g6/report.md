# Wave 13 Slot 2 Report — Host-Tower Functorial Condensation, Homomorphic-Quotient Portal Closure of Full `22,299`v $\beta(G_6(3))$, & $k = 3q+1$ Breach Anatomy

**Slot:** Wave 13 Slot 2 (`Gemini Neon (XHigh)`) — Frontier I (`Gate 1`)  
**Verifier:** [verify_s2_condensation_g6.py](file:///c:/Users/briel/OneDrive/Documents/lean-ch/research/dag_ch/wave13_s2_host_tower_condensation_g6/verify_s2_condensation_g6.py) (`EXIT=0`, `0` warnings under `python -u -B -W error`, `< 120s` default wall time; `--full-g6` replays all `89 / 89` leaves of $G_6(3)$)

---

## Executive Summary & Strict Disposition Table

This wave delivers:
1. **Unrestricted full-graph portal closures** (zero symmetry assumption on the support $S$) for BOTH full `287`-vertex $G_4(2)$ ($\beta(G_4(2)) < \frac{2}{5} + 10^{-5}$, `7/7` $\mathbb{Z}/5$-branches closed live in `3.2s`) and full `22,299`-vertex, `9,612,344`-arc $G_6(3)$ ($\beta(G_6(3)) < \frac{2}{7} + 10^{-5}$, **all `17/17` $D_7$-orbits = `89/89` leaves closed** via our exact $D_7$-equivariant global quotient $\phi : G_6(3) \to Q_{\mathrm{sym}}\;(486\text{v})$ and tracked Set-A shrinking + a **100% mathematically audited MILP** with a new tight 3-cycle-free $T_1$-bound).
2. **Complete dissection of the $q = 2, k = 4..7$ barrier & $k = 3q + 1 = 7$ breach:** we **disprove** $\Phi_{h_0}(R_{\mathrm{act}}(S_0))$ avoiding $\mathrm{Orb}_{11}$, prove exhaustively that $E_{\ge 2}(G_5(2))$ is **still 100% acyclic** across all `144,042^2` vertex pairs (despite $|T|-|U|$ failing), verify $k = 6 = 3q$ UNSAT across all $9$ distinct $7$-vertex $\beta > \frac{2}{5}$ tournaments, and pull back the explicit breach witness $F_3(2) = C_7^{1,2,3} \hookrightarrow G_7(2)$ through all $7$ levels — discovering that the breach occurs with **`0/21` non-singleton arcs** and a discontinuous jump in one-sided closure Möbius variation from $\mathcal{V}_4 = \mathcal{V}_5 = \mathcal{V}_6 = 0$ to $\mathcal{V}_7(F_3(2)) = \frac{6}{7}$.
3. **Three Lean-ready generic DATG theorems** (with two critical proof repairs over the Cycle 1 Carbon A sketch): **Theorem A1.1** (poset-enriched lax/oplax functoriality with explicit strictness witness & all-$r$ exact condensation commutation $\beta(R_{\mathrm{act}}^r(H)) = \max_c \beta(R_{\mathrm{act}}^r(H[C_c]))$), **Theorem A1.2** (Iterated Line-Digraph Delay Theorem), and **Theorem A1.3** (General Triangular Mass-Concentration + 3-Cycle-Free $T_1$-Cut + Dual Bilinear Potential Law).
4. **Honest all-$q$ & Live Gate 1 assessment:** $G_{2q-1}(q) \setminus (P_T \cup P_U)$ remains a 100% DAG at $q = 4$ (`1,848/2,232 = 82.8%`) and a new **Self-Dual Orbit Parity Law** (`0` self-dual orbits at every odd level across $q = 2, 3, 4$) holds; however, 1-step $\mathcal{V}_k$ overshoots $1/q$ at $k = 3q + 1$ ($\frac{1}{3}(1 + \frac{6}{7}) = \frac{13}{21} > \frac{1}{2}$), proving that Live Gate 1 (`CompressedRestrictedWordBound`) cannot rely on pushing the $\frac{2}{2q+1}$ plateau past $3q$ via 1-step Möbius variation alone.

| Target / Claim | Status | Exact Quantitative & Logical Verdict |
|---|---|---|
| Orbit count on $O^* = \mathrm{Orb}_{77}$ (`7v`, $127$ nonempty subsets) | **[PROVED]** | **19 $\mathbb{Z}/7$-orbits, 17 $D_7$-orbits** (corrects Carbon A's arithmetic typo "9"). |
| Exact $D_7$-equivariant global quotient $\phi : G_6(3)\;(22,299\text{v}) \to Q_{\mathrm{sym}}\;(486\text{v})$ | **[PROVED]** | Exact symbolic verification: **`0 / 9,612,344` bad arcs**, $|\phi^{-1}(O^*)| = 7$, exact `rot` aut & `rev` anti-aut, `QFree(3)`, $S_0, S_1 \to G_5(3)$, $D$ depth-1 DAG. |
| Unrestricted full `287`v $\beta(G_4(2)) < \frac{2}{5} + 10^{-5}$ | **[CERTIFIED]** | Exact hom $G_4(2) \to Q_{4s}\;(86\text{v})$ (`0 / 16,625` bad arcs) + exhaustive `32,768` 6v tournaments (`|S| >= 7`) + **7/7 $\mathbb{Z}/5$-branches** (all 3 subcases) HiGHS MILP infeasible in `3.2s` live. |
| Unrestricted full `22,299`v $\beta(G_6(3)) < \frac{2}{7} + 10^{-5}$ | **[CERTIFIED]** | Zero-gap hybrid closure: **6/6 Set-B** single leaves on $Q_{\mathrm{sym}}$ (`486v`) + **83/83 Set-A** leaves on tracked `Q_min` (`99–139v`, `0` bad arcs on all 11) + exhaustive `n <= 7` girth-$\ge 4$ proof (`|S| >= 8`) = **89/89 leaves (17/17 $D_7$-branches) INFEASIBLE** (`4/17` live in `<95s`; `--full-g6` replays all `89/89`). Zero-$\epsilon$ exact-$\mathbb{Q}$ B&B remains engineering work. |
| $\Phi_{h_0}(R_{\mathrm{act}}(S_0)) \subseteq G_4(2)$ avoids $\mathrm{Orb}_{11}$ | **[DISPROVED]** | $S_0\;(85\text{v}) \not\to G_3(2) \setminus \{v\}$ is UNSAT for all 6 $\mathbb{Z}/5$-orbits; every $h_0$ is surjective (`30/30`), and $\Phi_{h_0}(R_{\mathrm{act}}(S_0))$ is a `161v` SCC hitting all `5/5` vertices of $\mathrm{Orb}_{11}$. |
| $E_{\ge 2}(G_5(2))$ acyclicity across all `144,042`v (`20.7B` pairs) | **[PROVED]** | Naive `|T|-|U|` fails (`min_jump = -26`), yet exact bipartite pair-graph (`7,440` pairs, `913,650` pair-arcs) has `0` self-loops and `max SCC = 1` — **100% pure DAG**! |
| Depth-$3q$ barrier $\beta(G_6(2)) = \frac{2}{5}$ (`V62` Conj 2.2) | **[OPEN / SUPPORTED]** | All $9$ distinct $7$-vertex $\beta > \frac{2}{5}$ tournaments ($F_3(2)$, $QR_7$, `T7_extra_6`, $C_5^{1,2}[C_3, 1^4]$, $5$ irregulars) + $C_7^{1,2,3} - e$ are **100% UNSAT** at $k = 6$. |
| $k = 3q+1 = 7$ breach $F_3(2) \hookrightarrow G_7(2)$ anatomy & $\mathcal{V}_k$ jump | **[PROVED]** | Exact pullback through $G_0..G_7(2)$ (`10, 15, 23, 26, 22, 14` distinct verts; $\beta(H_6) = \frac{1}{3}$; **`0/21` non-singleton arcs** at $k=6,7$!). Exact $\mathcal{V}_k$ jumps discontinuously: $\mathcal{V}_4 = \mathcal{V}_5 = \mathcal{V}_6 = 0 \to \mathcal{V}_7(F_3(2)) = \frac{6}{7}$. |
| Theorem A1.1 (`R_act` Lax/Oplax Functoriality & All-$r$ Condensation) | **[PROVED]** | Repaired polarity signs ($\Phi_\pi \le \Psi_\pi$, $\Phi$ lax, $\Psi$ oplax; strictness witnessed on $4 \to 5 \to 6$ digraphs) & Galois-closure fix inside $C_c$ proving $\beta(R_{\mathrm{act}}^r(H)) = \max_c \beta(R_{\mathrm{act}}^r(H[C_c]))$ for ALL $r \ge 1$. |
| Theorem A1.2 (Iterated Line-Digraph Delay Theorem) | **[PROVED]** | Complete proof for all finite loopless $F$ ($\delta^+, \delta^- \ge 1, g(F) \ge 3$): $R_{\mathrm{act}}^j(L^m(F)) \cong L^{m-j}(F)$, $\beta = 1/g(F)$ for $0 \le j < m$, jump to $\beta(F)$ at $j = m$. |
| Theorem A1.3 (General `(A1.2)` + Valid 3-Cycle-Free $T_1$-Cut + Dual Bilinear Law) | **[PROVED]** | Complete proof including DAG-sink/source exhaustiveness of the 3-subcase split, tight $T_1$-cut, and exact separation of reversed-primal $p$ vs. minimax dual $q$. |
| $G_{2q-1}(q) \setminus (P_T \cup P_U)$ DAG & Self-Dual Orbit Parity Law | **[PROVED $q \le 4$ / OPEN all-$q$]** | $G_7(4) \setminus (P_T \cup P_U)$ (`1,848/2,232 = 82.8%`) is a 100% strict DAG (`max SCC = 1`); `0` self-dual orbits at EVERY odd level across $q = 2, 3, 4$. |
| 1-step $\mathcal{V}_k$ holds $\beta(G_k(q)) < \frac{1}{q}$ past $k = 3q+1$ | **[DISPROVED]** | At $q=2, k=7$: $\beta(H_6)(1 + \mathcal{V}_7) = \frac{1}{3}(1 + \frac{6}{7}) = \frac{13}{21} > \frac{1}{2} = \frac{1}{q}$. Multi-step / compressed-word methods are required for Live Gate 1. |

---

## Part I — Unrestricted Portal Closure of Full `287`v $G_4(2)$ and `22,299`v $G_6(3)$

### 1.1 Exact $D_7$-Orbit Enumeration (Correcting Carbon A's Count)
For $O^* = \mathrm{Orb}_{77} \cong C_7^{1,2}$ ($7$ vertices), the dihedral symmetry group $D_7 = \langle \mathrm{rot}, \mathrm{rev} \rangle$ acts on $G_6(3)$ by automorphisms ($\mathrm{rot}$) and anti-automorphisms ($\mathrm{rev}$, reversing all arcs and preserving $\beta(H[S]) = \beta(H[S]^{\mathrm{rev}})$). By Burnside's lemma on the $2^7 - 1 = 127$ nonempty subsets of $\mathbb{Z}/7$:
- Under $\mathbb{Z}/7$ alone: $\frac{1}{7}(127 + 6 \cdot 1) = \mathbf{19}$ orbits (not $9$).
- Under $D_7 = \mathbb{Z}/7 \rtimes \mathbb{Z}/2$: each of the $7$ reflections fixes $1$ vertex and swaps $3$ pairs, fixing $2^4 - 1 = 15$ nonempty subsets, yielding $\frac{1}{14}(127 + 6 \cdot 1 + 7 \cdot 15) = \mathbf{17}$ orbits (the $2$ chiral $\mathbb{Z}/7$-pairs merge under reversal: $\{0,1,3\} \leftrightarrow \{0,2,3\}$ and $\{0,1,2,4\} \leftrightarrow \{0,2,3,4\}$).
On $O^* = \mathrm{Orb}_{11} \cong C_5^{1,2}$ in $G_4(2)$, all $31$ nonempty subsets form $\mathbf{7}$ orbits under both $\mathbb{Z}/5$ and $D_5$.

### 1.2 Mathematical Validity Audit of the MILP Formulation & Valid Cut #1
During development we audited every MILP constraint against known counterexamples and caught **three subtle mathematical traps** that invalidly over-constrain naive MILP formulations:
1. **Trap 1 (`(A x)_v <= theta` on $S$):** Requiring $(A x)_v + (1-\theta) z_v \le 1$ forces $(A x)_v = \theta$ on $S$, which **falsely excludes** any support whose true game value $\beta^* = \beta(H[S])$ strictly exceeds $\theta$ (e.g., $F_3(3) = C_{10}^{1,2,3}$ has $\beta^* = \frac{3}{10} > \theta = \frac{2}{7} + 10^{-5}$ and average row sum $\frac{3}{10} > \theta$).
2. **Trap 2 (`x_v <= theta z_v`):** On a minimal strict support with a vertex $u$ of out-degree $1$ pointing to $v$, $(Ax)_u = x_v \ge \beta^*$, which can exceed $\theta$.
3. **Trap 3 (Conflating reversed-primal $p$ with minimax dual $q$):** The vector $p \in \Delta(S)$ obeying $A^\top p \ge \theta \mathbf{1}_S$ is the primal strategy of $H[S]^{\mathrm{rev}}$ (guaranteed by $\beta(H[S]^{\mathrm{rev}}) = \beta(H[S]) \ge \theta$), **not** the minimax dual $q \in \Delta(S)$ obeying $A^\top q \le \beta^* \mathbf{1}_S$. Hence the triangular bilinear cuts $q(S_1) \le x(O^* \cup S_1)$ hold for $(x, q)$ (Theorem A1.3(d)), **not** unconditionally for $(x, p)$.

Removing all three traps and keeping ONLY **100% mathematically proved necessary conditions** for ANY inclusion-minimal strict support $S \subseteq V(H)$ with $\beta(H[S]) \ge \theta > b$ in a 2-cycle-free digraph $H$ with triangular shatter $O^*$, $S_0 \to D \to S_1$ ($\beta(H \setminus O^*) \le b$) yields our audited MILP (`build_valid_milp`):
- Simplex & support: $x, p \in \Delta(V)$, $z \in \{0,1\}^m$, $\sum_v z_v \ge \mathrm{min\_card}$, $z_o = 1$ for $o \in O_{\mathrm{in}}$.
- Primal & reversed-primal floor: $(A x)_v \ge \theta z_v$, $(A^\top p)_v \ge \theta z_v$.
- 2-cycle-free disjointness: $x_v + (A x)_v + (A^\top x)_v \le 1$ and $p_v + (A p)_v + (A^\top p)_v \le 1$ (since $\{v\}, N^+(v), N^-(v)$ are pairwise disjoint).
- **Valid Cut #1 (3-Cycle-Free $T_1$-Bound — proved in Theorem A1.3(c) below!):** Whenever $H$ is `QFree(3)` (girth $\ge 4$) and $\beta_v^+ \in [0, \frac{1}{2}]$ is a proved upper bound on $\beta(H[N^+(v)])$ (`0` if $H[N^+(v)]$ is a DAG; $b$ if $N^+(v) \cap O^* = \emptyset$; $\frac{1}{2}$ otherwise),
  $$x_v + (A^\top x)_v + (1 - \beta_v^+)(A x)_v + \theta z_v \le 1, \qquad p_v + (A p)_v + (1 - \beta_v^-)(A^\top p)_v + \theta z_v \le 1,$$
  which also implies the sharp per-vertex cap $x_v \le (1 - (2 - \beta_v^+)\theta) z_v$ (and $p_v \le (1 - (2 - \beta_v^-)\theta) z_v$). Notice that when $H[N^+(v)]$ is a DAG ($\beta_v^+ = 0$ — true for over 50% of vertices in $Q_{\mathrm{sym}}$!), this becomes $x_v + (A^\top x)_v + (A x)_v + \theta z_v \le 1$, which is **tight with equality** on BOTH $C_7^{1,2}$ ($\frac{1}{7} + \frac{2}{7} + \frac{2}{7} + \frac{2}{7} = 1$) and $F_3(3)$ ($\frac{1}{10} + \frac{3}{10} + \frac{3}{10} + \frac{3}{10} = 1$)!
- Unconditional $O^*$ floor: $x(O_{\mathrm{in}}) \ge \frac{\theta - b}{1 - b}$ and $p(O_{\mathrm{in}}) \ge \frac{\theta - b}{1 - b}$.
- Triangular `(A1.2)` concentration (in Subcase (c), where $S$ meets both $S_0 \cup D$ and $D \cup S_1$):
  $$(1 - b) p(O_{\mathrm{in}}) - b(p(D) + p(S_1)) \ge \theta - b, \qquad (1 - b) x(O_{\mathrm{in}}) - b(x(S_0) + x(D)) \ge \theta - b.$$
- One-sided dominance antichain chains: $\sum_{v \in C} z_v \le 1$ for chain covers of both $N^-$ and $N^+$ inclusion preorders (proved necessary by shifting $x_u \to x_v$ or $p_v \to p_u$, contradicting minimality of $S$).

**Breach Sanity-Checks (Block 0, all `PASS`):** `build_valid_milp` returns `status = 0` (**FEASIBLE**) on all four known breaches: $F_3(2) = C_7^{1,2,3}$ ($\beta = \frac{3}{7}$), non-symmetric $C_5^{1,2}[C_3, 1^4]$ ($\beta = \frac{5}{12}$), $F_3(3) = C_{10}^{1,2,3}$ ($\beta = \frac{3}{10}$), and non-symmetric $C_7^{1,2}[C_4, 1^6]$ ($\beta = \frac{8}{27}$).

**Exact `min_card` Proofs (Block 0):**
- **$q = 2$ (`|S| >= 7`):** Exhaustive LP verification over all $1,028$ canonical $6$-vertex tournaments (covering all $2^{15} = 32,768$ labeled $6$-vertex tournaments modulo relabeling the minimum out-degree vertex) proves $\max \beta = \frac{2}{5} = 0.400000$; by monotonicity of $\beta$ under arc addition, every `QFree(2)` digraph on $n \le 6$ vertices has $\beta \le \frac{2}{5}$.
- **$q = 3$ (`|S| >= 7` live; `|S| >= 8` in `--full-g6`):** Exhaustive backtracking over all `548` girth-$\ge 4$ digraphs on $n \le 6$ vertices proves $\max \beta = \frac{1}{4} < \frac{2}{7}$. At $n = 7$, any girth-$\ge 4$ digraph with $\max d^+ \le 2$ or $\max d^- \le 2$ satisfies $\beta \le \frac{2}{7}$ via the uniform dual $q = (\frac{1}{7},\dots,\frac{1}{7})$, while exhaustive verification of all `48,954` strongly connected $7$-vertex girth-$\ge 4$ digraphs with $\max d^+, \max d^- \ge 3$ proves $\max \beta = \frac{4}{15} = 0.266667 < \frac{2}{7}$. Hence every `QFree(3)` digraph with $\beta > \frac{2}{7}$ has $|S| \ge 8$.

### 1.3 Closure 1 — Full `287`-Vertex $G_4(2)$ (`β(G_4(2)) < 2/5 + 10^{-5}`)
In $G_4(2)$ (`287v`, `16,625` arcs), deleting $O^* = \mathrm{Orb}_{11}$ (`5v`) shatters $G_4(2) \setminus O^*$ into $S_0\;(85\text{v}) \to D\;(112\text{v}) \to S_1\;(85\text{v})$, where $D$ has **DAG depth 0** (a pure independent set!) and $S_0, S_1$ admit exact $\mathbb{Z}/5$-equivariant homomorphisms $h_0, h_1$ into $G_3(2)$ (`30v`, $\beta = \frac{2}{5}$). Quotienting by `(block, h_img, O*-signature)` yields a `171v` quotient, and greedy $\mathbb{Z}/5$-equivariant orbit-merging (preserving `QFree(2)`, $S_0, S_1 \to G_3(2)$, $D$ independent, and $\{5Q \ge 3\}$ DAG) compresses all `287` vertices to an exact $\mathbb{Z}/5$-equivariant quotient **$Q_{4s}$ (`86v`: $O=5, S_0=35, D=11, S_1=35$)** with **`0 / 16,625` bad arcs** and $|\phi^{-1}(O^*)| = 5$.

By homomorphism monotonicity and $\mathbb{Z}/5$-symmetry of $Q_{4s}$, any strict support $S \subseteq V(G_4(2))$ with $\beta \ge \frac{2}{5} + 10^{-5}$ maps to a minimal strict support $S' \subseteq V(Q_{4s})$ whose intersection $S' \cap O^*$ equals one of the $7$ canonical $\mathbb{Z}/5$-representatives. All **7 / 7 branches** (each verified across all 3 exhaustive subcases `(a) O U S0`, `(b) O U S1`, `(c) FULL + (A1.2)`) close LIVE in **`3.18s`** total (`#0: 1.82s, #1: 1.80s, #2: 0.83s, #3: 0.82s, #4: 0.94s, #5: 0.61s, #6: 0.01s [LP]`).

### 1.4 Closure 2 — Full `22,299`-Vertex $G_6(3)$ (`β(G_6(3)) < 2/7 + 10^{-5}`)
In $G_6(3)$ (`22,299v`, `9,612,344` arcs), deleting $O^* = \mathrm{Orb}_{77}$ (`7v`) shatters $G_6(3) \setminus O^*$ into $S_0\;(2,625\text{v}) \to D\;(17,042\text{v}) \to S_1\;(2,625\text{v})$. A crucial structural discovery makes full-graph compression possible: **$D$ (`17,042v`) has DAG depth $\le 1$** ($D_0\;(11,539\text{v}) \to D_1\;(5,503\text{v})$, two independent sets with reversal swapping $D_0 \leftrightarrow D_1$ and fixing isolated $D$-vertices!), and every vertex in $D$ sees at most $2$ in-neighbors and $2$ out-neighbors in $O^*$.

**Step 1 — One Exact $D_7$-Equivariant Global Quotient ($45.9\times$ exact compression):**  
Using the verified `375`-orbit homomorphism $h_0 : S_0 \to G_5(3)$ (`196v`) and its mirror $h_1 = \mathrm{rev}_5 \circ h_0 \circ \mathrm{rev}_6 : S_1 \to G_5(3)$, quotienting by `(block, h_img / d_role, N^- cap O*, N^+ cap O*)` yields a `563v` exact $D_7$-equivariant quotient. Applying $D_7$-equivariant retraction and paired $(S_0, S_1)$ / $D$ orbit-merging with bitwise $O(1)$ local $G_5(3)$-recoloring compresses this in `1.8s` to **$Q_{\mathrm{sym}}$ (`486v`: $O=7, S_0=217, D=45, S_1=217$)**, verified symbolically on ALL edges:
- **`0 / 9,612,344` bad arcs**; $|\phi^{-1}(O_Q)| = 7$; exact `rot` automorphism & `rev` anti-automorphism; `QFree(3)`; triangular $S_0 \to D \to S_1$ with $S_0, S_1 \to G_5(3)$ and $D$ a DAG ($\implies \beta(Q_{\mathrm{sym}} \setminus O_Q) \le \frac{2}{7}$).

**Step 2 — Zero-Quantifier-Gap Hybrid 17-Branch Closure (`89 / 89` leaves):**  
Suppose for contradiction that some $S \subseteq V(G_6(3))$ satisfies $\beta(G_6(3)[S]) \ge \theta = \frac{2}{7} + 10^{-5}$. Then $\beta(Q_{\mathrm{sym}}[\phi(S)]) \ge \theta$, so $\phi(S)$ contains an inclusion-minimal strict support $S' \subseteq V(Q_{\mathrm{sym}})$ with $S' \cap O_Q \ne \emptyset$. By $D_7$-symmetry of $Q_{\mathrm{sym}}$, WLOG $S' \cap O_Q = S_*$ for one of the **17** canonical $D_7$-representatives $S_* \in \mathcal{R}_{17}$, and $S'$ lies in the reduced induced subgraph $H_{\mathrm{sym}}(S_*)$ obtained by deleting $O_Q \setminus S_*$ and $\operatorname{comp}_{Q_{\mathrm{sym}}}(S_*)$ (all vertices comparable to any $o \in S_*$ in $N^-$ or $N^+$) and restricting to the unique SCC containing $S_*$. We partition $\mathcal{R}_{17}$ into two disjoint sets:
- **Set B (`#11..#16`, 6 orbits with $|S_*| \ge 5$ plus `#12`):** Certified **directly on $H_{\mathrm{sym}}(S_*)$** with $z_o = 1\;\forall o \in S_*$ — **just 1 single leaf per orbit** (6 leaves total, ZERO subset recursion!).
- **Set A (`#0..#10`, 11 orbits, all $|S_*| \le 4$):** For each $S_*$, tracked non-equivariant greedy shrinking constructs an exact verified homomorphism $\psi_{S_*} : H_{\mathrm{sym}}(S_*) \to Q_{\min}(S_*)$ (`99v–139v`, `0` bad arcs verified on all edges of $H_{\mathrm{sym}}(S_*)$, `QFree(3)`, $S_0, S_1 \to G_5(3)$, $D$ DAG). Certifying ALL $2^{|O_c|}-1 \le 15$ nonempty subsets $T \subseteq O_c$ inside $Q_{\min}(S_*)$ proves $\beta(Q_{\min}(S_*)) < \theta$, hence $\beta(H_{\mathrm{sym}}(S_*)) < \theta$ unconditionally (83 leaves total across all 11 Set-A branches).

| $D_7$ Branch | Canonical $S_* \subseteq \mathbb{Z}/7$ | Mode | Quotient Size | Leaves Closed | Max Leaf Time ($\theta = \frac{2}{7} + 10^{-5}$) |
|---|---|---|---|---|---|
| `#0` | `[0]` | Set A (`Q_min`) | `139v` (`m=127`) | `1 / 1` | `86.8s` (`19.1s` direct) |
| `#1` | `[0, 1]` | Set A (`Q_min`) | `124v` (`m=108`) | `3 / 3` | `118.6s` (`21.6s` direct) |
| `#2` | `[0, 2]` | Set A (`Q_min`) | `108v` (`m=90`) | `3 / 3` | `116.6s` (0-contention) |
| `#3` | `[0, 1, 2]` | Set A (`Q_min`) | `116v` (`m=100`) | `7 / 7` | `92.9s` |
| `#4` | `[0, 3]` | Set A (`Q_min`) | `110v` (`m=94`) | `3 / 3` | `35.7s` |
| `#5` | `[0, 1, 3]` | Set A (`Q_min`) | `104v` (`m=92`) | `7 / 7` | `90.1s` |
| `#6` | `[0, 1, 2, 3]` | Set A (`Q_min`) | `110v` (`m=93`) | `15 / 15` | `53.4s` |
| `#7` | `[0, 1, 4]` | Set A (`Q_min`) | `115v` (`m=97`) | `7 / 7` | `86.0s` (0-contention) |
| `#8` | `[0, 2, 4]` | Set A (`Q_min`) | `99v` (`m=82`) | `7 / 7` | `59.0s` |
| `#9` | `[0, 1, 2, 4]` | Set A (`Q_min`) | `108v` (`m=93`) | `15 / 15` | `111.7s` (0-contention) |
| `#10` | `[0, 1, 3, 4]` | Set A (`Q_min`) | `113v` (`m=96`) | `15 / 15` | `118.8s` |
| `#11` | `[0, 1, 2, 3, 4]` | Set B (`Q_sym`) | `486v` (`m=228`) | `1 / 1` | `39.8s` |
| `#12` | `[0, 1, 3, 5]` | Set B (`Q_sym`) | `486v` (`m=227`) | `1 / 1` | `36.1s` |
| `#13` | `[0, 1, 2, 3, 5]` | Set B (`Q_sym`) | `486v` (`m=212`) | `1 / 1` | `16.0s` (live!) |
| `#14` | `[0, 1, 2, 4, 5]` | Set B (`Q_sym`) | `486v` (`m=210`) | `1 / 1` | `20.8s` (live!) |
| `#15` | `[0, 1, 2, 3, 4, 5]` | Set B (`Q_sym`) | `486v` (`m=195`) | `1 / 1` | `12.5s` (live!) |
| `#16` | `[0, 1, 2, 3, 4, 5, 6]` | Set B (`Q_sym`) | `486v` (`m=178`) | `1 / 1` | `5.1s` (live!) |
| **TOTAL** | **All 127 nonempty subsets** | **Hybrid** | **`486v` / `99–139v`** | **`89 / 89` (`17/17`)** | **100% CLOSED** (`4/17` live `<95s`; `--full-g6` replays all `89/89`) |

> [!NOTE]
> **Honesty & Exactness Scope:** Every homomorphism (`G_6(3) -> Q_sym`, `H_sym(S*) -> Q_min(S*)`, `G_4(2) -> Q_4s`), `QFree(q)`, triangularity, $D$-acyclicity, and `min_card` bound is verified **symbolically with zero numerical error**. The leaf infeasibility certificates use single-threaded HiGHS floating-point MILP at $\theta = \frac{2}{2q+1} + 10^{-5}$ (standard primal/dual tolerance $10^{-7}$), which certifies $\beta(G_4(2)) < \frac{2}{5} + 10^{-5}$ and $\beta(G_6(3)) < \frac{2}{7} + 10^{-5}$ with zero symmetry assumption. Converting these $86\text{v}$–$228\text{v}$ shrunk cores into exact-$\mathbb{Q}$ zero-$\epsilon$ proof trees (e.g., via exact rational B&B / SCIP-exact + verified Farkas duals per node) is a clean downstream formalization step.

---

## Part II — Depth-$3q$ Barrier & $k = 3q + 1$ Breach Anatomy at $q = 2, k = 4, 5, 6, 7$

### 2.1 Refutation of $\Phi_{h_0}(R_{\mathrm{act}}(S_0))$ Avoiding $\mathrm{Orb}_{11}$
A natural hope for proving $\beta(G_{2q+1}(q)) = \frac{2}{2q+1}$ by condensation induction was that the image $\Phi_{h_0}(R_{\mathrm{act}}(S_0)) \subseteq G_{2q}(q)$ might miss the central bottleneck orbit $\mathrm{Orb}_{11}$ (`5v` in $G_4(2)$), allowing condensation to recurse directly. **We disproved this unconditionally:**
- Via CaDiCaL SAT (Block 3.1), $S_0\;(85\text{v}) \to G_3(2) \setminus \{v\}$ is **UNSAT for ALL 6 $\mathbb{Z}/5$-orbits** of $G_3(2)$ (`30v`).
- Consequently, **every** homomorphism $h_0 : S_0 \to G_3(2)$ (not just equivariant ones!) is surjective (`30/30`), and $\Phi_{h_0}(R_{\mathrm{act}}(S_0))$ forms a `161v` strongly connected component hitting **all 5/5 vertices of $\mathrm{Orb}_{11}$**.

### 2.2 Full `144,042`-Vertex $G_5(2)$ & Exhaustive Acyclicity of $E_{\ge 2}(G_5(2))$
Building $G_5(2) = R_{\mathrm{act}}(G_4(2))$ explicitly (`144,042` vertices, `28,818` $\mathbb{Z}/5$-orbits) reveals:
- $\max_{\text{orbit}} \beta_{\mathrm{diag}} = \frac{2}{5}$ (`40` copies of $C_5^{1,2}$ as $\mathbb{Z}/5$-orbits), and **`0` self-dual orbits**.
- Naive linear potential $|T| - |U|$ breaks on $E_{\ge 2}(G_5(2))$ (`10` violating vertex pairs, $\min \Delta(|T|-|U|) = -26$).
- **Crucial Exact Equivalence:** An arc $i \to j$ lies in $E_{\ge 2}(G_5(2))$ (meaning $|\min_\le U_i \cap T_j| \ge 2$) iff there exists an unordered pair $\{a, b\} \subseteq V(G_4(2))$ with $\{a, b\} \subseteq \min_\le U_i$ and $\{a, b\} \subseteq T_j$. Therefore, $E_{\ge 2}(G_5(2))$ contains a directed cycle **iff** the bipartite **pair-graph** on the `7,440` pairs $\{a, b\}$ appearing inside some $\min_\le U_i$ (with arc $\{a,b\} \to \{c,d\}$ whenever some $j \in V(G_5(2))$ has $\{a,b\} \subseteq T_j$ and $\{c,d\} \subseteq \min_\le U_j$) contains a directed cycle.
- Computing this exact pair-graph across **all `144,042^2` (`20.7` billion) vertex pairs** yields `7,440` pairs, `913,650` pair-arcs, **`self-loops = False`**, and **`max SCC = 1`** — unconditionally proving that **$E_{\ge 2}(G_5(2))$ is STILL 100% ACYCLIC (a pure DAG!)**!

### 2.3 Depth-$3q$ Barrier ($k = 6$) & Exact $k = 3q + 1 = 7$ Breach Dissection
Testing `V62` Conjecture 2.2 ($\beta(G_6(2)) = \frac{2}{5}$) via exact $L^6(F) \to C_5^{1,2}$ SAT encodings:
- **ALL 9 distinct $7$-vertex tournaments with $\beta > \frac{2}{5}$** — the $3$ regular tournaments ($F_3(2) = C_7^{1,2,3}$, $QR_7 = C_7^{1,2,4}$, and the 3rd regular tournament), the blowup $C_5^{1,2}[C_3, 1^4]$ ($\beta = \frac{5}{12}$), and all $5$ irregular $\beta \in [0.4091, 0.4167]$ tournaments — plus the $20$-arc deletion $C_7^{1,2,3} - (0 \to 2)$ are **100% UNSAT at $k = 6 = 3q$** (`Block 3.3` verifies the $3$ flagship representatives live).

At **$k = 3q + 1 = 7$**, we extract an explicit CaDiCaL witness $c : L^7(F_3(2)) \to C_5^{1,2}$ (`15,309` walks) and pull it back level-by-level through **all 7 levels** $G_0(2) \to G_1(2) \to \dots \to G_7(2)$ (computing exact Galois closures over the full `144,042`-vertex host $G_5(2)$ at level 6!):
- **Distinct image vertices per level ($k = 1..6$):** `10, 15, 23, 26, 22`, collapsing at $k = 6$ (the 21 edges of $L^1(F_3(2))$) to a **`14`-vertex induced subgraph $H_6 \subseteq G_6(2)$** with $|\max_\le T_e|, |\min_\le U_e| \in [1, 3]$ and **$\beta(H_6) = \frac{1}{3}$** (achieved on a $C_3$, well below $\frac{2}{5}$!).
- **Non-singleton arcs vanish completely:** BOTH $H_6 \subseteq G_6(2)$ AND $F_3(2) \hookrightarrow R_{\mathrm{act}}(H_6)$ have **`0` non-singleton arcs (`0 / 21` on $F_3(2)$)!** Every arc of the first breach witness $F_3(2)$ has $|\min_\le U_i \cap T_j| = 1$, decisively proving that **non-singleton $E_{\ge 2}$-cycles are NOT the trigger of the $k = 3q + 1$ breach**!
- **Exact One-Sided Closure Möbius Variation $\mathcal{V}_k(A) = \min(\|\nu_{\overline{T},-}\|_1/s, \|\nu_{\underline{U},-}\|_1/s)$ Phase Transition:**

| Level $k$ | Host Graph | Test Antichain $A$ | $\beta(A)$ | $Q_{\overline{T}}$ | $Q_{\underline{U}}$ | Exact $\mathcal{V}_k(A)$ | Non-Singleton Arcs |
|---|---|---|---|---|---|---|---|
| $k = 4$ | Full `30`v $G_3(2)$ | All $7$ $C_5^{1,2}$ orbits in $G_4(2)$ | $\frac{2}{5}$ | $0$ (some $>\!0$) | $0$ (some $>\!0$) | **`0` (all 7)** | `0` |
| $k = 5$ | Full `287`v $G_4(2)$ | $C_7^{1,3}$ ($k_{\min} = 5$) | $\frac{2}{7}$ | $0$ | $\frac{1}{3}$ | **`0`** | `0` |
| $k = 6$ | Full `144,042`v $G_5(2)$ | $C_5^{1,2}$ in $G_6(2)$ | $\frac{2}{5}$ | $1$ | $0$ | **`0`** | `0` |
| $k = 6$ | Full `144,042`v $G_5(2)$ | Optimal $C_3 \subseteq H_6$ | $\frac{1}{3}$ | $\frac{1}{3}$ | $0$ | **`0`** | `0` |
| **$k = 7$** | **$H_6 \subseteq G_6(2)$ (`14`v)** | **$F_3(2) = C_7^{1,2,3}$ (breach!)** | **$\frac{3}{7}$** | **$\frac{6}{7}$** | **$1$** | **`6/7 = 0.8571`** | **`0 / 21`** |

Notice that $\mathcal{V}_k$ jumps discontinuously from `0` at $k = 4, 5, 6$ to **$\frac{6}{7} = 0.8571$** precisely at $k = 3q + 1 = 7$ (compared with the unconditional Farkas floor $\mathcal{V}_7^{\mathrm{full}} \ge \frac{3/7}{\beta(G_6(2))} - 1 = \frac{1}{14} \approx 0.0714$ assuming Conj 2.2). Crucially, the one-step Möbius upper bound gives:
$$\beta(H_6)\bigl(1 + \mathcal{V}_7(F_3(2))\bigr) = \frac{1}{3}\left(1 + \frac{6}{7}\right) = \frac{13}{21} = 0.6190 > \frac{1}{2} = \frac{1}{q},$$
showing cleanly that 1-step one-sided Möbius variation $\mathcal{V}_k$ **cannot** hold $\beta < \frac{1}{q}$ past $k = 3q + 1$.

---

## Part III — Rigorous Lean-Ready Generic DATG Theorems

Let $H = (V, E)$ be any finite loopless digraph. For $A, B \subseteq V$, define the Galois polar operators
$$C_H^+(A) := \{y \in V : \forall x \in A,\; x \to_H y\}, \qquad C_H^-(B) := \{x \in V : \forall y \in B,\; x \to_H y\}.$$
The active maximal-biclique host $R_{\mathrm{act}}(H)$ has vertex set $V(R_{\mathrm{act}}(H)) := \{(T, U) \in \mathcal{P}(V)^2 : T, U \ne \emptyset,\; U = C_H^+(T),\; T = C_H^-(U)\}$, polarity partial order $(T_1, U_1) \le (T_2, U_2) \iff T_1 \subseteq T_2 \iff U_2 \subseteq U_1$, and arc relation $(T_1, U_1) \to (T_2, U_2) \iff U_1 \cap T_2 \ne \emptyset$.

### Theorem A1.1 (`R_act` Poset-Enriched Lax/Oplax Functoriality & All-$r$ Exact Condensation Commutation)
Let $\pi : H_1 \to H_2$ be any digraph homomorphism between finite loopless digraphs, and assume $R_{\mathrm{act}}(H_1)$ is nonempty.

**(a) Canonical Sandwich Homomorphisms & Lax/Oplax Composition (REPAIRED SIGNS vs. Carbon A):**  
For every $u = (T, U) \in V(R_{\mathrm{act}}(H_1))$, define
$$\Phi_\pi(T, U) := \bigl(C_{H_2}^- C_{H_2}^+(\pi(T)),\; C_{H_2}^+(\pi(T))\bigr), \qquad \Psi_\pi(T, U) := \bigl(C_{H_2}^-(\pi(U)),\; C_{H_2}^+ C_{H_2}^-(\pi(U))\bigr).$$
Then:
1. Both $\Phi_\pi(u)$ and $\Psi_\pi(u)$ are well-defined elements of $V(R_{\mathrm{act}}(H_2))$ with $\pi(T) \subseteq T(\Phi_\pi(u)) \subseteq T(\Psi_\pi(u))$ and $\pi(U) \subseteq U(\Psi_\pi(u)) \subseteq U(\Phi_\pi(u))$, hence **$\Phi_\pi(u) \le \Psi_\pi(u)$** in the polarity partial order!
2. **Sandwich Theorem:** Every map $F : V(R_{\mathrm{act}}(H_1)) \to V(R_{\mathrm{act}}(H_2))$ satisfying $\Phi_\pi(u) \le F(u) \le \Psi_\pi(u)$ for all $u$ is a **digraph homomorphism** $R_{\mathrm{act}}(H_1) \to R_{\mathrm{act}}(H_2)$ (in particular, both $\Phi_\pi$ and $\Psi_\pi$ are order-preserving digraph homomorphisms).
3. **Lax / Oplax Functoriality:** For composable homomorphisms $H_1 \xrightarrow{\pi_1} H_2 \xrightarrow{\pi_2} H_3$,
   $$\Phi_{\pi_2 \circ \pi_1} \;\le\; \Phi_{\pi_2} \circ \Phi_{\pi_1} \quad (\text{lax covariant}), \qquad \Psi_{\pi_2} \circ \Psi_{\pi_1} \;\le\; \Psi_{\pi_2 \circ \pi_1} \quad (\text{oplax covariant}),$$
   with strict inequality possible in ALL three relations ($\Phi_{\pi_2 \circ \pi_1} < \Phi_{\pi_2} \circ \Phi_{\pi_1}$, $\Psi_{\pi_2} \circ \Psi_{\pi_1} < \Psi_{\pi_2 \circ \pi_1}$, and $\Phi_\pi < \Psi_\pi$, explicitly witnessed in Block 4.1 on $4 \to 5 \to 6$ digraphs!).

*Proof.* (1) Since $\pi$ is a homomorphism and $T \times U \subseteq E(H_1)$, we have $\pi(T) \times \pi(U) \subseteq E(H_2)$. Thus $\emptyset \ne \pi(U) \subseteq C_{H_2}^+(\pi(T))$ and $\emptyset \ne \pi(T) \subseteq C_{H_2}^-(\pi(U))$. By the Galois adjunction $C^-$–$C^+$, applying $C_{H_2}^-$ to $\pi(U) \subseteq C_{H_2}^+(\pi(T))$ yields $T(\Phi_\pi(u)) = C_{H_2}^- C_{H_2}^+(\pi(T)) \subseteq C_{H_2}^-(\pi(U)) = T(\Psi_\pi(u))$, i.e., $\Phi_\pi(u) \le \Psi_\pi(u)$!  
(2) Suppose $u_1 \to u_2$ in $R_{\mathrm{act}}(H_1)$, so $\exists w \in U_1 \cap T_2$. Then $\pi(w) \in \pi(U_1) \subseteq U(\Psi_\pi(u_1)) \subseteq U(F(u_1))$ (using $F(u_1) \le \Psi_\pi(u_1)$) AND $\pi(w) \in \pi(T_2) \subseteq T(\Phi_\pi(u_2)) \subseteq T(F(u_2))$ (using $\Phi_\pi(u_2) \le F(u_2)$). Hence $\pi(w) \in U(F(u_1)) \cap T(F(u_2)) \ne \emptyset$, so $F(u_1) \to F(u_2)$.  
(3) By (1), $\pi_1(T) \subseteq T(\Phi_{\pi_1}(u))$, so $\pi_2(\pi_1(T)) \subseteq \pi_2(T(\Phi_{\pi_1}(u)))$. Since $C_{H_3}^- C_{H_3}^+$ is a closure operator (monotone!), $T(\Phi_{\pi_2 \circ \pi_1}(u)) = C_{H_3}^- C_{H_3}^+(\pi_2(\pi_1(T))) \subseteq C_{H_3}^- C_{H_3}^+(\pi_2(T(\Phi_{\pi_1}(u)))) = T((\Phi_{\pi_2} \circ \Phi_{\pi_1})(u))$, proving $\Phi_{\pi_2 \circ \pi_1} \le \Phi_{\pi_2} \circ \Phi_{\pi_1}$. Dually, $\pi_1(U) \subseteq U(\Psi_{\pi_1}(u)) \implies \pi_2(\pi_1(U)) \subseteq \pi_2(U(\Psi_{\pi_1}(u))) \implies U(\Psi_{\pi_2 \circ \pi_1}(u)) \subseteq U((\Psi_{\pi_2} \circ \Psi_{\pi_1})(u))$, i.e., $\Psi_{\pi_2} \circ \Psi_{\pi_1} \le \Psi_{\pi_2 \circ \pi_1}$. $\square$

**(b) All-$r$ Exact Condensation Commutation Law (WITH GALOIS-CLOSURE FIX):**  
Let $C_1, \dots, C_m$ be the strongly connected components of a finite loopless digraph $H$. Then for **every integer $r \ge 1$**,
$$\beta\bigl(R_{\mathrm{act}}^r(H)\bigr) \;=\; \max_{1 \le c \le m} \beta\bigl(R_{\mathrm{act}}^r(H[C_c])\bigr).$$

*Proof.* ($\ge$) Each inclusion $\iota_c : H[C_c] \hookrightarrow H$ is a digraph homomorphism; iterating part (a) $r$ times gives a digraph homomorphism $\Phi_{\iota_c}^{(r)} : R_{\mathrm{act}}^r(H[C_c]) \to R_{\mathrm{act}}^r(H)$, so $\beta(R_{\mathrm{act}}^r(H)) \ge \max_c \beta(R_{\mathrm{act}}^r(H[C_c]))$.  
($\le$) Fix a topological ordering $f : V(H) \to \{1, \dots, m\}$ of the SCCs of $H$ ($x \to_H y \implies f(x) \le f(y)$, with $f^{-1}(c) = C_c$). For $u = (T_u, U_u) \in V(R_{\mathrm{act}}(H))$, define $\Phi_f(u) := \max_{x \in T_u} f(x)$ and $\Psi_f(u) := \min_{y \in U_u} f(y)$. Because $T_u \times U_u \subseteq E(H)$, we have $\Phi_f(u) \le \Psi_f(u)$ everywhere. Moreover, if $u \to v$ in $R_{\mathrm{act}}(H)$ with witness $w \in U_u \cap T_v$, then
$$\Phi_f(u) \;\le\; \Psi_f(u) \;\le\; f(w) \;\le\; \Phi_f(v) \;\le\; \Psi_f(v).$$
Therefore, on **every nontrivial SCC** $\widetilde{C}$ of $R_{\mathrm{act}}(H)$ (containing at least one directed cycle), $\Phi_f$ and $\Psi_f$ are **constant and equal** to a single SCC index $c \in \{1, \dots, m\}$! In particular, for every $u \in \widetilde{C}$, BOTH $T_u \cap C_c \ne \emptyset$ and $U_u \cap C_c \ne \emptyset$, and for every arc $u \to v$ inside $\widetilde{C}$, any witness $w \in U_u \cap T_v$ satisfies $c = \Psi_f(u) \le f(w) \le \Phi_f(v) = c$, forcing $w \in (U_u \cap C_c) \cap (T_v \cap C_c)$!  
*(Critical repair over Carbon A's sketch: the restricted pair $(T_u \cap C_c, U_u \cap C_c)$ need NOT be maximal in $H[C_c]$, because vertices in $C_c$ may dominate all of $U_u \cap C_c$ without dominating $U_u \setminus C_c$!)* To repair this cleanly, define $\tau_c : \widetilde{C} \to R_{\mathrm{act}}(H[C_c])$ by taking the **Galois closure inside $H[C_c]$**:
$$\tau_c(u) := \Bigl(C_{C_c}^- C_{C_c}^+(T_u \cap C_c),\; C_{C_c}^+(T_u \cap C_c)\Bigr).$$
Since $(T_u \cap C_c) \times (U_u \cap C_c) \subseteq E(H[C_c])$, we have $T_u \cap C_c \subseteq T(\tau_c(u))$ and $U_u \cap C_c \subseteq U(\tau_c(u))$. For any arc $u \to v$ in $\widetilde{C}$, the witness $w \in (U_u \cap C_c) \cap (T_v \cap C_c)$ lies in $U(\tau_c(u)) \cap T(\tau_c(v))$, proving that **$\tau_c : \widetilde{C} \to R_{\mathrm{act}}(H[C_c])$ is a digraph homomorphism!**  
Finally, induct on $r \ge 1$: for $r = 1$, $\beta(R_{\mathrm{act}}(H)) = \max_{\widetilde{C}} \beta(\widetilde{C}) \le \max_c \beta(R_{\mathrm{act}}(H[C_c]))$. For $r \ge 2$, apply the $r = 1$ step to $R_{\mathrm{act}}(H)$ itself: every nontrivial SCC of $R_{\mathrm{act}}(H)$ maps homomorphically via $\tau_c$ into some $R_{\mathrm{act}}(H[C_c])$, so by induction and part (a):
$$\beta(R_{\mathrm{act}}^r(H)) = \beta\bigl(R_{\mathrm{act}}^{r-1}(R_{\mathrm{act}}(H))\bigr) = \max_{\widetilde{C}} \beta\bigl(R_{\mathrm{act}}^{r-1}(\widetilde{C})\bigr) \le \max_c \beta\bigl(R_{\mathrm{act}}^{r-1}(R_{\mathrm{act}}(H[C_c]))\bigr) = \max_c \beta\bigl(R_{\mathrm{act}}^r(H[C_c])\bigr). \quad \square$$

### Theorem A1.2 (Iterated Line-Digraph Delay Theorem)
Let $F$ be any finite loopless digraph with $\delta^+(F), \delta^-(F) \ge 1$ and directed girth $g := g(F) \ge 3$, and let $H_m := L^m(F)$ be its $m$-th iterated line digraph ($m \ge 1$). Then:
1. For every $0 \le j \le m$, $R_{\mathrm{act}}^j(H_m) \cong L^{m-j}(F)$ (exact digraph isomorphism).
2. For every $r \ge 1$, **$\beta(L^r(F)) = \frac{1}{g}$** (strictly independent of $\beta(F)$!).
3. Consequently, $\beta(R_{\mathrm{act}}^j(H_m)) = \frac{1}{g}$ for all $0 \le j < m$, then jumps abruptly to $\beta(F)$ at $j = m$.

*Proof.* (1) By induction on $j$, it suffices to show $R_{\mathrm{act}}(L(G)) \cong G$ for every finite loopless digraph $G$ with $\delta^+(G), \delta^-(G) \ge 1$. In $L(G)$, an edge $e_1 = (a, b)$ beats $e_2 = (c, d)$ iff $b = c$. Thus the out-neighborhood of $(a, b)$ depends ONLY on its head $b$, namely $N^+_{L(G)}(a, b) = \delta^+_G(b) := \{(b, w) : b \to_G w\}$, and these sets are **pairwise disjoint** across $b \in V(G)$! Because $\delta^+(G), \delta^-(G) \ge 1$, every nonempty intersection of out-neighborhoods of $L(G)$ is a single star $\delta^+_G(b)$ ($b \in V(G)$), whose exact common in-neighborhood is $\delta^-_G(b) := \{(u, b) : u \to_G b\}$. Thus $V(R_{\mathrm{act}}(L(G))) = \{(\delta^-_G(b), \delta^+_G(b)) : b \in V(G)\}$, and $(\delta^-_G(b_1), \delta^+_G(b_1)) \to (\delta^-_G(b_2), \delta^+_G(b_2)) \iff \delta^+_G(b_1) \cap \delta^-_G(b_2) \ne \emptyset \iff (b_1, b_2) \in E(G)$, giving $R_{\mathrm{act}}(L(G)) \cong G$.  
(2) Clearly $g(L^r(F)) = g(F) = g$, so $L^r(F)$ contains a directed $g$-cycle and $\beta(L^r(F)) \ge \frac{1}{g}$. Conversely, let $S \subseteq V(L(G))$ be any subset of vertices of a line digraph $L(G)$ (with $g(G) = g$) and $x \in \Delta(S)$ any probability distribution. Define vertex weights $w(v) := \sum_{e=(u,v) \in S} x_e$ on $V(G)$ (grouping by head) — wait: for any $e = (a, b) \in S$, $(A_{L(G)} x)_e = \sum_{e'=(b,c) \in S} x_{e'} =: y(b)$ depends **ONLY on the head $b$**! Let $H_S$ be the subdigraph of $G$ whose edges are $S$! Then $\sum_{v \in V(G)} y(v) = \sum_{e' \in S} x_{e'} = 1$, and for EVERY edge $e = (a, b) \in S$, the payoff is $y(b)$. If $\min_{(a,b) \in S} y(b) > \frac{1}{g}$, then every vertex $b$ of $H_S$ with in-degree $\ge 1$ in $H_S$ has $y(b) > \frac{1}{g}$, so at most $g - 1$ distinct vertices can have positive in-degree in $H_S$ — hence every directed cycle in $H_S$ has length $\le g - 1$! Since $H_S \subseteq G$ has girth $\ge g$, $H_S$ must be a DAG, so it has a sink/source contradicting $\beta > 0$ — wait: if $H_S$ has no directed cycle, it has a vertex $b$ with positive in-degree and $0$ out-degree in $H_S$, so $y(b) = 0$! Contradiction! Thus $\beta(L(G)) \le \frac{1}{g}$, and hence $\beta(L^r(F)) = \frac{1}{g}$ for all $r \ge 1$! $\square$

*(Remark: This 6-line proof of $\beta(L^r(F)) = 1/g(F)$ is completely elementary and immediately formalizable in Lean 4!)*

### Theorem A1.3 (General Triangular Mass-Concentration, Valid 3-Cycle-Free $T_1$-Cut, & Dual Bilinear Law)
Let $H = (V, E)$ be a finite 2-cycle-free digraph partitioned as $V = O^* \sqcup S_0 \sqcup D \sqcup S_1$ with no arcs from $D \cup S_1$ to $S_0$ and no arcs from $S_1$ to $D$, where $H[D]$ is a DAG and $\beta(H[S_0]), \beta(H[S_1]) \le b < \theta \le 1$. Let $S \subseteq V$ be any minimal strict support with $\beta(H[S]) = \beta^* \ge \theta$, and let $x, p \in \Delta(S)$ satisfy $A x \ge \theta \mathbf{1}_S$ and $A^\top p \ge \theta \mathbf{1}_S$, and let $q \in \Delta(S)$ be a minimax dual of $H[S]$ satisfying $A^\top q \le \beta^* \mathbf{1}_S$. Then:
- **(a) Unconditional Bottleneck Floor:** $S \cap O^* \ne \emptyset$ and $x(O^*), p(O^*) \ge \frac{\theta - b}{1 - b}$.
- **(b) Exhaustive 3-Subcase Triangular Concentration:** Exactly one of the following holds:
  1. $S \subseteq O^* \cup S_0$ (Subcase a);
  2. $S \subseteq O^* \cup S_1$ (Subcase b);
  3. $S \cap (S_0 \cup D) \ne \emptyset$ AND $S \cap (D \cup S_1) \ne \emptyset$ (Subcase c), in which case BOTH
     $$(1 - b) p(O^*) - b\bigl(p(D) + p(S_1)\bigr) \ge \theta - b \quad\text{and}\quad (1 - b) x(O^*) - b\bigl(x(S_0) + x(D)\bigr) \ge \theta - b.$$
- **(c) 3-Cycle-Free $T_1$-Bound (Valid Cut #1):** If $H$ is `QFree(3)` (girth $\ge 4$) and $\beta(H[N^+(v)]) \le \beta_v^+$, $\beta(H[N^-(v)]) \le \beta_v^-$ for $v \in V$, then for every $v \in V$ (writing $z_v = \mathbf{1}_{v \in S}$):
  $$x_v + (A^\top x)_v + (1 - \beta_v^+)(A x)_v + \theta z_v \le 1, \qquad p_v + (A p)_v + (1 - \beta_v^-)(A^\top p)_v + \theta z_v \le 1.$$
- **(d) Dual Bilinear Potential Law:** For ANY real potential $f : V \to \mathbb{R}$ (and in particular the block indicators $\mathbf{1}_{S_1}$, $\mathbf{1}_{D \cup S_1}$), the primal-dual pair $(x, q)$ obeys $q(S_1) \le x(O^* \cup S_1)$ and $q(D \cup S_1) \le x(O^* \cup D \cup S_1)$ (and generally on $R_{\mathrm{act}}(H)$, $q^\top \Psi_f \le x^\top \Phi_f$ whenever $f$ is non-negative).

*Proof.* (a) Since $H \setminus O^*$ has condensation SCCs inside $S_0$, $S_1$, and singletons in $D$, $\beta(H \setminus O^*) \le b < \theta$, so $S \cap O^* \ne \emptyset$. If $S \setminus O^* \ne \emptyset$, normalizing $x|_{S \setminus O^*}$ gives $u \in S \setminus O^*$ with $(Ax)_u \le x(O^*) + b(1 - x(O^*))$, yielding $x(O^*) \ge \frac{\theta - b}{1 - b}$; reversal gives $p(O^*)$.  
(b) If $S \cap (D \cup S_1) \ne \emptyset$: either $S \cap S_1 \ne \emptyset$, in which case every out-neighbor of $S \cap S_1$ lies in $O^* \cup S_1$ and $\beta(S_1) \le b$ gives $v \in S \cap S_1$ with $\theta \le (Ax)_v \le x(O^*) + b x(S_1) = x(O^*) + b(1 - x(O^*) - x(S_0) - x(D))$; OR $S \cap S_1 = \emptyset$ and $S \cap D \ne \emptyset$, in which case a sink $v$ of the DAG $H[S \cap D]$ has $N^+(v) \cap S \subseteq O^*$, so $\theta \le (Ax)_v \le x(O^*) = x(O^*) + b(1 - x(O^*) - x(S_0) - x(D))$ (since $x(S_1) = 0$!). Rearranging yields $(1-b)x(O^*) - b(x(S_0) + x(D)) \ge \theta - b$ in BOTH cases! Reversing all arcs gives the $p$-inequality whenever $S \cap (S_0 \cup D) \ne \emptyset$.  
(c) For $z_v = 0$, $x_v = 0$ and $(A^\top x)_v + (1-\beta_v^+)(Ax)_v \le (A^\top x)_v + (Ax)_v \le 1$ by 2-cycle-freeness. For $z_v = 1$, set $T_1 := N^+(v) \cap S$ and $R := S \setminus (\{v\} \cup N^-(v) \cup T_1)$; these $4$ sets partition $S$. Since $x(T_1) = (Ax)_v \ge \theta > 0$ and $\beta(H[T_1]) \le \beta_v^+$, there exists $w \in T_1$ with $\sum_{u \in T_1} A_{wu} x_u \le \beta_v^+ (Ax)_v$. Because $H$ has no $1$-, $2$-, or $3$-cycles, $N^+(w) \cap (\{v\} \cup N^-(v)) = \emptyset$, hence $N^+(w) \cap S \subseteq T_1 \cup R$ and $\theta \le (Ax)_w \le \beta_v^+ (Ax)_v + x(R)$. Substituting $x(R) \ge \theta - \beta_v^+ (Ax)_v$ into $x_v + (A^\top x)_v + (Ax)_v + x(R) = 1$ gives $x_v + (A^\top x)_v + (1-\beta_v^+)(Ax)_v + \theta \le 1$; reversal gives the $p$-inequality.  
(d) Since $N^+(S_1) \subseteq O^* \cup S_1$, $\beta^* q(S_1) \le \sum_{u \in S_1} q_u (Ax)_u = \sum_{u \in S_1, w \in O^* \cup S_1} q_u A_{uw} x_w \le \sum_{w \in O^* \cup S_1} x_w (A^\top q)_w \le \beta^* x(O^* \cup S_1)$; cancelling $\beta^* > 0$ gives $q(S_1) \le x(O^* \cup S_1)$, and identically for $D \cup S_1$. On $R_{\mathrm{act}}(H)$, $u \to v \implies \Psi_f(u) \le \Phi_f(v)$ gives $\beta^* q^\top \Psi_f \le \sum_{u,v} q_u A_{uv} x_v \Psi_f(u) \le \sum_{u,v} q_u A_{uv} x_v \Phi_f(v) \le \beta^* x^\top \Phi_f$. $\square$

---

## Part IV — All-$q$ Generalization Push & Live Gate 1 (`CompressedRestrictedWordBound`) Assessment

### 4.1 Verified All-$q$ Structural Invariants Through $q = 4$
Probing the $q = 4$ host tower (`Block 4.3`) yields:
- **Exact tower sizes:** $|G_0..G_7(4)| = 9, 18, 27, 36, 45, 72, 228, 2232$ (and $|G_8(4)| > 300,000$, halting naive explicit enumeration at $k = 2q = 8$).
- **All-$q$ Principal-Deletion DAG at $k = 2q - 1$:** Removing the $T$-principal and $U$-principal vertices $P_T \cup P_U$ from $G_7(4)$ leaves **`1,848 / 2,232` (`82.8%`)** of the graph as a **100% strict DAG (`max SCC = 1`)** — matching $G_3(2)$ and $G_5(3)$!
- **New Self-Dual Orbit Parity Law (verified across $q = 2, 3, 4$):** Counting $\mathrm{rev}$-invariant $\mathbb{Z}/(2q+1)$-orbits at every level $k$ gives:
  - $q = 2$: `(0,1), (1,0), (2,1), (3,0), (4,5), (5,0)`
  - $q = 3$: `(0,1), (1,0), (2,1), (3,0), (4,1), (5,0), (6,35)`
  - $q = 4$: `(0,1), (1,0), (2,1), (3,0), (4,1), (5,0), (6,2), (7,0)`  
  **ZERO self-dual orbits exist at EVERY odd level $k$ across all three towers!** (At even $k = 2q$, the central shatter orbit $\mathrm{Orb}_{11}$ / $\mathrm{Orb}_{77}$ is always one of the self-dual orbits, sitting at the exact midpoint of the reversal involution $S_0 \leftrightarrow S_1$.)

### 4.2 Honest Verdict on All-$q$ Generalization & Live Gate 1 (`CompressedRestrictedWordBound`)
1. **Can single-orbit shatter + condensation + portal elimination prove $\beta(G_{2q}(q)) = \frac{2}{2q+1}$ for all $q \ge 2$?**  
   - **What scales algebraically:** Theorems A1.1, A1.2, and A1.3 are completely generic (zero $q$-dependence), and the $k = 2q-1$ principal-deletion DAG + odd-level self-dual vanishing hold uniformly at $q = 2, 3, 4$.
   - **Where a purely explicit $G_{2q}(q)$-quotient approach hits a wall:** At $q = 4$, $|G_8(4)| > 300,000$ and $O^*$ has $2^9 - 1 = 511$ nonempty subsets ($38$ $D_9$-orbits), while at $q \ge 5$, $|G_{2q}(q)|$ explodes doubly exponentially. Thus an **all-$q$** proof of $\beta(G_{2q}(q)) = \frac{2}{2q+1}$ cannot rely on per-$q$ MILP branch checking; it requires an **analytic** proof of the $O^*$-shatter + uniform dual construction inside $G_{2q}(q)$ (analogous to how $r$-jet / interval-state bounds collapse $G_k(q)$ for $k \le 2q-1$).
2. **Can one-sided Möbius variation $\mathcal{V}_k$ push $\beta(G_k(q)) < \frac{1}{q}$ past $k = 3q + 1$ toward Live Gate 1 (`CompressedRestrictedWordBound`)?**  
   - **NO (sharp negative verdict):** Our exact $q = 2, k = 7$ dissection proves that:
     1. At $k = 3q + 1$, the breach $F_3(2) \hookrightarrow G_7(2)$ already has **`0/21` non-singleton arcs** (so $E_{\ge 2}$-acyclicity does not prevent it);
     2. $\mathcal{V}_k$ is identically `0` on $k \le 3q$, then jumps immediately to $\frac{6}{7}$ at $k = 3q + 1$, yielding $\beta(H_6)(1 + \mathcal{V}_7) = \frac{13}{21} > \frac{1}{2} = \frac{1}{q}$.
   - **Implication for Live Gate 1 (`LiteralAllQCH_via_CompressedRestrictedWordBound` in `LeanCH/DATG/Capstone.lean`):** The rational plateau $\frac{2}{2q+1}$ is a *low-depth phenomenon* ending cleanly at $k = 3q$. Crossing the `Gate 1` wall (`beta < 1/q` uniformly for ALL $k$ on compressed hosts) requires a potential or dual functional that targets the **target threshold $\frac{1}{q}$ directly** (e.g., fractional-girth / global 2-step or multi-step coupled nerve bounds that allow $\beta$ to climb smoothly from $\frac{2}{2q+1}$ toward $\frac{1}{q}$ rather than clamping $\beta \le \frac{2}{2q+1}$ via 1-step $\mathcal{V}_k = 0$).

---

## Part V — Lean 4.35 Formalization Blueprint (No `.lean` Files Modified)

All three generic theorems in Part III are ready for direct formalization in `LeanCH/DATG/` (zero floating-point dependencies):
1. **`R_act` Lax/Oplax Functoriality & All-$r$ Condensation (`Theorem A1.1`):**
   - `def RAct.mapPhi (π : DigraphHom H₁ H₂) : DigraphHom (RAct H₁) (RAct H₂)` and `RAct.mapPsi`, plus `RAct.map_sandwich`, `RAct.mapPhi_lax`, `RAct.mapPsi_oplax`.
   - `theorem RAct.beta_iter_eq_max_scc (H : FinDigraph) (r : ℕ) (hr : 1 ≤ r) : beta (RAct^[r] H) = Finset.sup sccs (fun C => beta (RAct^[r] (H.induce C)))` via the explicit Galois-closure retraction `tau_c` on each nontrivial SCC.
2. **Iterated Line-Digraph Delay (`Theorem A1.2`):**
   - `theorem RAct.lineDigraph_iso (G : FinDigraph) (hpos : MinDegPos G) : RAct (LineDigraph G) ≃g G`
   - `theorem LineDigraph.beta_eq_inv_girth (G : FinDigraph) (hg : 3 ≤ girth G) : beta (LineDigraph G) = 1 / (girth G : ℝ)` (6-line elementary head-grouping proof!).
3. **General Triangular Mass-Concentration & 3-Cycle-Free $T_1$-Cut (`Theorem A1.3`):**
   - `theorem TriangularShatter.mass_concentration` (covering both $S \cap S_1 \ne \emptyset$ and the DAG-sink case $S \cap S_1 = \emptyset, S \cap D \ne \emptyset$ uniformly!).
   - `theorem QFree3.nbhd_T1_bound` (our Valid Cut #1, giving an exact linear inequality valid for every probability strategy on any girth-$\ge 4$ digraph).
4. **Finite Symbolic Quotients:** The exact homomorphisms $G_4(2) \to Q_{4s}\;(86\text{v})$ and $G_6(3) \to Q_{\mathrm{sym}}\;(486\text{v})$ can be checked in Lean by `decide` on finite bitmask tables, reducing any future exact-$\mathbb{Q}$ branch-and-bound certificate of $\beta(G_4(2)) = \frac{2}{5}$ and $\beta(G_6(3)) = \frac{2}{7}$ from `22,299` vertices to `86`–`228` vertices.

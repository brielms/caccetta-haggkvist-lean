# Slice Non-Edge-Only SPN and Exact Refutation of Simultaneous Unit-Capped SPN

[SliceNonedgeSPN.lean](DirectCH/SliceNonedgeSPN.lean) formalizes two results separating the $t = W$ slice $M_{\Phi_q}(D) = (J - qA)^\top(J - qA) - I$ from the minimized all-shift matrix $\widetilde{M}_{\Phi_q}(D) = q^2 A^\top (I - \frac{1}{n-1} J) A + (J - I)$, and [check_slice_nonedge_spn.py](check_slice_nonedge_spn.py) reproduces the exact integer refutation and slice checks.

## 1. Simultaneous unit-capped SPN fails even at $q = 2$ ($n = 8$)

[UnitCap.lean](DirectCH/UnitCap.lean) showed that for any fixed sign orthant, a single crossing cut $0 \le N \le J - I$ controls all signed rank-one tests on $\widetilde{M}_{\Phi_q}(D)$ whenever scalar copositivity holds on the fractional box, leaving open whether a single simultaneous unit-capped matrix $0 \le N \le J - I$ can work across all orthants at once ([NonedgeSPN.md](NonedgeSPN.md)).

Take the strongly connected 8-vertex oriented graph with row bitmasks
$$
(14, 56, 104, 240, 165, 193, 19, 71).
$$
It has 27 arcs (a tournament minus the single nonedge $\{1, 2\}$) and Hamiltonian cycle $0 \to 1 \to 4 \to 5 \to 7 \to 2 \to 3 \to 6 \to 0$. At $q = 2$, scalar copositivity $\widetilde{M}_{\Phi_2}(D) \ge_{\mathrm{cop}} 0$ holds unconditionally (`normUsqShift_q2_nonneg`), and ordinary SPN passes (with $N_{12} \approx 1.6177$).

Take the rank-2 PSD witness $G = v_1 v_1^\top + v_2 v_2^\top$ with
$$
v_1 = (-31, -3, -3, -31, -12, -8, -13, -4), \qquad v_2 = (0, 9, -4, 0, -4, 7, -1, 3).
$$
In exact arithmetic:
- $\widetilde{M}_{\Phi_2}(D)[v_1] + \widetilde{M}_{\Phi_2}(D)[v_2] = -\frac{460}{7}$.
- For **every** matrix $N$ with zero diagonal and $0 \le N_{ij} \le 1$ (even without symmetry),
  $$
  v_1^\top N v_1 + v_2^\top N v_2 = \sum_{i \ne j} N_{ij} G_{ij} \ge \sum_{i \ne j} \min(G_{ij}, 0) = -62 = -\frac{434}{7}.
  $$
Hence $\bigl(\widetilde{M}_{\Phi_2}(D)[v_1] - v_1^\top N v_1\bigr) + \bigl(\widetilde{M}_{\Phi_2}(D)[v_2] - v_2^\top N v_2\bigr) \le -\frac{26}{7} < 0$, so **no single unit-capped $N$** satisfies $x^\top N x \le x^\top \widetilde{M}_{\Phi_2}(D) x$ even on $\{v_1, v_2\}$ simultaneously (`exists_not_simultaneous_unitCap_q2_n8`).

## 2. Slice non-edge-only SPN (`SliceNonedgeSPN`)

While [NonedgeSPN.lean](DirectCH/NonedgeSPN.lean) refutes non-edge-only SPN on the minimized all-shift matrix $\widetilde{M}_{\Phi_3}$ (via a 10-vertex prime graph where the minimizing shift $t^* = -5$ opposes $W = +4$), the $t = W$ slice
$$
M_{\Phi_q}(D) = (J - qA)^\top (J - qA) - I \in \mathrm{PSD} + \mathrm{NE}_{\ge 0}
$$
still implies full literal Caccetta–Häggkvist for all $q \ge 3$ and all $r$ (`literal_CH_of_sliceNonedgeSPN`), is support-monotone for all PSD vector families (`vectorNormUsq_support_mono`), and passes Danham's 10-vertex graph (`+1.0911`), the 27-vertex prime antichain (`+0.000249`), all 97 `Contraction-U` failures, the 400 tightest $n = 8$ and 300 tightest $n = 9, 10$ strong 3-free graphs, composite hybrids (`C4[1,1,1,C8(1,2)]`), and adversarial $q \in \{3, 4, 5\}$ searches.

### Exact structural theorems proved in Lean

1. **Parametric Rank-1-Negative Identity (`vectorNormUsq_parametric_identity`):**
   For **every** oriented graph $D$, **every** $q \ge 2$, **every** $\lambda \in \mathbb{R}$, and every vector family $v : V \to \mathbb{R}^d$ with $V_k = \sum_x v_{xk}$:
   $$
   M_{\Phi_q}(D) = (J - \lambda I - qA)^\top(J - \lambda I - qA) + \lambda q\, E + (\lambda q - 1 - \lambda^2) I - \lambda(q - 2) J.
   $$
2. **Unconditional $\mathbf{1}^\perp$ Non-Edge-Only SPN (`vectorNormUsq_meanZero_nonedge_gap`):**
   Taking $\lambda = q / 2$ closes the entire mean-zero hyperplane $\sum_x v_x = 0$ for **every** oriented graph and **every** $q \ge 2$ with explicit strict gap $\frac{q^2}{4} - 1$ ($\frac{5}{4}$ at $q = 3$).
3. **Signed Reverse-Equalizer & In-Regular Closures (`sliceNonedgeSPN_of_reverseEqualizer_gap`, `sliceNonedgeSPN_of_inRegular_gap`):**
   Any oriented graph admitting a nonzero signed vector $a$ with $(\lambda I + q A^\top) a = c \mathbf{1}$ and $\bigl(\lambda(q - 2) n - (\lambda q - 1 - \lambda^2)\bigr)\|a\|_2^2 \le n (\mathbf{1}^\top a - c)^2$ satisfies `SliceNonedgeSPN q D` with explicit $N = \lambda q E$. In particular, at $q = 3, \lambda = 1$, every $r$-in-regular oriented graph with $(n - 3r - 1)^2 \ge n - 1$ satisfies `SliceNonedgeSPN 3 D`.
4. **Unconditional $q = 2$ (`sliceNonedgeSPN_q2`):**
   Immediate specialization at $q = 2, \lambda = 1$ for every oriented graph.
5. **All-$q$ Pure-PSD Transitive Tournaments (`vectorNormUsq_transitiveTournament_gap`, `sliceNonedgeSPN_transitiveTournament`):**
   For every $q \ge 2$ and every $n \ge 2$, $M_{\Phi_q}(T_n) \succeq \frac{q - 2}{q^2 - q + 2} I$ purely PSD ($N = 0$), via the telescoping identities $y_i - y_{i-1} = q v_i$ ($i \ge 1$) and $y_0 + (q - 1) y_{n-1} = q v_0$.

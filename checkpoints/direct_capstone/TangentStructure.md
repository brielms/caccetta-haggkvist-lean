# Structural Laws on `Tangent.Critical`, `Tangent.InverseTest`, and `RowChoice.Core`

[TangentStructure](DirectCH/TangentStructure.lean) proves four suites of exact-`3` and genuinely
3-free structural theorems targeting the unified prime full-support endgame
[Tangent.Critical](DirectCH/TangentThree.lean) (`78103f6`) and the row-switching endgame
[RowChoice.Core](DirectCH/RowThree.lean) (`616719f`), verified alongside exact rational controls in
[check_tangent_structure.py](check_tangent_structure.py).

Write $A$ for adjacency, $E = J - I - A - A^\top$ for non-edges, $K = A - A^\top$,
$B_s = I + (3 - s) A + s A^\top$, $M_s = B_s - J = H - s K$, and $T = I + 3 E$.

## 1. Symmetric–Skew Normal Form, Difference–Skew Energy, & Isotropic 2-Plane

For any oriented graph $D$, $s \in \mathbb{R}$, and $u, v$ with $M_s u = 0$, $v^\top M_s = 0$,
$\mathbf{1}^\top u = \mathbf{1}^\top v = 1$, set $p = \frac{u + v}{2}$, $q = \frac{u - v}{2}$,
and $\gamma = 3 - 2 s$:

* **`nonEdgeShift_isUnit`:** $T = I + 3 E$ is unconditionally invertible ($T \equiv I \pmod 3$).
* **`pair_sym_skew_system`:** $M_s u = 0 \wedge v^\top M_s = 0$ is equivalent to
  $$T p - \gamma K q = \mathbf{1}, \qquad T q = \gamma K p,$$
  with $|q_i| < p_i$ whenever $u, v > 0$, forcing $\gamma |(K p)_i| < p_i + 3 p(E_i)$
  (`pair_skew_entry_bound`).
* **`pair_T_orth_and_energy`:** $p^\top T q = 0$, $p^\top T p = 1 + \frac{\gamma}{2} v^\top K u$,
  $q^\top T q = -\frac{\gamma}{2} v^\top K u$, and the exact difference–skew identity
  $$(u - v)^\top M_0 (u - v) = (3 - 2 s)\, v^\top K u.$$
* **`stationary_isotropic_plane` & `stationary_boundary_isotropic`:** On the stationary branch
  ($v^\top K u = 0$), the entire 2-plane $\operatorname{span}(u, v)$ is totally isotropic for
  every $M_r$ and $A - E$; tilting to $z^+ = u - \lambda_{\min} v$ yields a proper-support
  nonnegative isotropic vector with $M_s z^+ = -\lambda_{\min}(3 - 2 s) K v$ and
  $(z^+)^\top M_s = -(3 - 2 s) (K u)^\top$.
* **`pair_seymour_sign_coincidence`:** $u(E_i) - u(O_i) = (1 - s)(K u)_i$ and
  $u(E_i) - u(I_i) = (2 - s)(K u)_i$, so for $0 \le s < 1$ forward and reverse weighted-Seymour
  vertices for $u$ coincide identically with $\{i : (K u)_i \ge 0\}$.

## 2. Exact 9-Cell 3-Free Arc-Difference Identity & Global Non-Edge Budget

Every linear-algebraic hypothesis of `Tangent.Critical` (including $m_D(t) \equiv 1$,
$v^\top K u = 0$, $v^\top K B_s^{-1} K u = 0$, weighted Seymour, and $\neg\text{Joint}$) is
satisfied by the 3-vertex non-3-free fractional 3-cycle $\operatorname{cyc}(1, 2/3, 1/2)$, so
closing `Tangent.Critical` requires genuine 3-freeness ($I_i \cap O_j = \emptyset$ on arcs $i \to j$).

* **`arc_diff_nine_cell` & `arc_diff_le_nonedge`:** On any 3-free digraph with $M_s u = 0$ and arc
  $i \to j$, subtracting row $j$ from row $i$ cancels $O_i \cap O_j$, $I_i \cap I_j$, $E_i \cap E_j$
  and eliminates $I_i \cap O_j$ by 3-freeness:
  $$(1 - s) u_i + (2 - s) u_j + (3 - 2 s) u(O_i \cap I_j) + (3 - s) u(O_i \cap E_j) + s\, u(I_i \cap E_j)
    = (3 - s) u(E_i \cap O_j) + s\, u(E_i \cap I_j) \le (3 - s) u(E_i).$$
* **`arc_diff_avg_identity` & `global_nonedge_l2_budget`:** Multiplying by $u_j$ and summing over
  $j \in O_i$ cancels $s$ identically out of both positive residual terms, proving (purely from
  `InverseTest` premises, with zero `Skew.First` or `RigidBelow`):
  $$(1 - s) u_i + \frac{3 - 2 s}{2} u(O_i) < (3 - s) u(E_i) \qquad (\forall i \in V)$$
  (violated at every vertex of the fractional 3-cycle $(1, 2/3, 1/2)$) and the sharp global budget
  $$(3 - 2 s)\|u\|_2^2 + \sum_{i \in V} \frac{u_i \bigl(S_{O_i} + 3 E_{O_i} + 2 s\, u|_{O_i}^\top E u|_{I_i}\bigr)}{u(O_i)} \le 1$$
  (exact equality $1 = 1$ on $C_4$ for every $s \in [0, 3/2]$).
* **`outN_sub_floor_and_l2_bound`:** Restricting $u$ to $D[O_i]$ under `F.least` gives
  $(1 - s) u_i + (2 - s) u(O_i) \le (3 - s) u(E_i)$ and $(4 - 3 s)\|u\|_2^2 \le 1$ for all
  $0 \le s < 1$ (hence $\|u\|_2^2 \le 1/4$ at $s = 0$).

## 3. Maximal 3-Free One-Sided Merge & `RigidBelow` Obstructions

* **`oneSidedMerge_isQFree3`:** Contracting any subset $X \subseteq V$ to a single vertex $c$ with
  $I_G(c) = \bigcup_{x \in X}(I_x \setminus X)$ and maximal 3-free out-neighborhood
  $O_G^{\max}(c) = \{z \notin X \cup I_G(c) : O_z \cap I_G(c) = \emptyset\}$ (containing
  $\bigcap_{x \in X}(O_x \setminus X)$) is unconditionally 3-free.
* **`zero_merge_max_bound` & `zero_pair_strict_incomparable`:** At $s = 0$ with no smaller $r = 0$
  live 3-free graph, every $|X| \ge 2$ obeys $u(X) + 3 u(O_G^{\max}(X)) \le 1$; on
  `ShortReturnComplete` graphs every pair $a \ne b$ obeys
  $u_a + u_b + 3 u((O_a \cap O_b) \setminus \{a, b\}) < 1$, forcing $O_a \not\subseteq O_b$ and
  $I_a \not\subseteq I_b$.
* **`rigidBelow_no_oneSided_twins` & `rigidBelow_neighborhood_floors`:** For $0 \le s < 1$ under
  `RigidBelow`, no two distinct vertices share out-neighborhoods ($O_a \setminus \{b\} \ne O_b \setminus \{a\}$)
  or in-neighborhoods ($I_a \setminus \{b\} \ne I_b \setminus \{a\}$) — strictly strengthening `Prime` —
  and every $a \in V$ obeys $(1 - s) u(I_a) < (2 - s) u(E_a)$ and $u_a < (2 - s) u(I_a)$.

## 4. Inverse-Mass Mirror Symmetry, `s = 0` Joint Rigidity, & `RowChoice.Core` Dual Witness

* **`inverseMass_mirror_symm`:** $B_{3 - t} = B_t^\top$, so $\mathbf{1}^\top B_{3 - t}^{-1} \mathbf{1} = \mathbf{1}^\top B_t^{-1} \mathbf{1}$.
* **`joint_implies_inverse_symmetry_zero`:** `StrictE D ∨ StrictE (revAdj D)` forces $u = v$ even at $s = 0$.
* **`core_dual_block_identities` & `core_exists_pureT_dual`:** Exact-`3` matrix identities
  $M_0 = 2 M_1 - M_1^\top$, $M_1^\top = 2 M_1 - M_0$, $M_0^\top = 3 M_1 - 2 M_0$ exclude
  `StrictE (revAdj D)` (`Joint D`) on any `Core`-type split $B = \operatorname{pick}(D, S)$
  ($P = B^{-1} \ge 0$, $(M_1 P)_S \le 0$), and whenever `¬StrictE D` holds yield a pure-$T$
  probability witness $y \in \Delta_T$ with $0 < (y^\top M_1^\top P)_j$ strictly on all of $V$.

# `2-PATH-LOCK` and the unconditional all-$q$ reduction `STAR+(q) ⇒ ONE-VEC-CH(q) ⇒ CH(q)`

[StarPlusReduction.lean](DirectCH/StarPlusReduction.lean) formalizes two advances on top of [DomPriceStructure.lean](DirectCH/DomPriceStructure.lean), verified by exact rational checks in [check_star_plus.py](check_star_plus.py).

## 1. `2-PATH-LOCK` and the universal 4-cycle lemma for $J$

Let $D$ be a maximal $3$-free digraph, and let $J = \{j \in V : \neg\operatorname{ForcedSlack}(D, V, V, j)\}$ be its inclusion-minimal heads.

- `maxFree3_nonEdge_twoPath`: every distinct non-edge $(b, a)$ admits a $2$-path $b \to w \to a$.
- `twoPathLock`: for every $x, h \ge 0$ satisfying the one-sided inequality $E x \le A h$ and every non-edge $(b, a)$,
  \[
    x(O_a \cap I_b) + h(I_b) + h_b \le \sum_{j \in V} h_j.
  \]
- `maxFree_mem_J_fourCycle`: every arc $u \to b$ entering an inclusion-minimal head $b \in J$ lies on a directed $4$-cycle $u \to b \to w \to a \to u$ with $a \in E_b$ and $u \in E_w$.

## 2. Unconditional all-$q$ reduction `STAR+(q) ⇒ QuadOneVec(q) ⇒ Literal CH(q)`

For $q \ge 3$, define the homogeneous weakened quadratic form `QuadOneVec q D`:
\[
  \forall x \ge 0,\quad A^\top x \ge \mathbf{1} \;\Longrightarrow\;
  x^\top E x \ge (q - 2)\!\left(2\sum_{i \in V} x_i - \frac{(\sum_{i \in V} x_i)^2}{q}\right),
\]
equivalently $\Psi_q(x) := x^\top E x + \frac{q-2}{q}(\sum x)^2 - 2(q-2)\sum x \ge 0$ (`quadExcess_nonneg_iff`).

- `quadExcess_neg_of_sum_le` & `literal_CH_of_quadOneVec`: any feasible $x \ge 0$ on a $2$-free digraph with $\sum x \le q$ satisfies $\Psi_q(x) < 0$; hence `QuadOneVec q D` for all $q \ge 3$ immediately implies full literal `CH.CaccettaHaggkvistConjecture` with zero blowup.

On any $q$-free digraph $D$ ($q \ge 3$), consider the bilinear probability inequality **`StarPlus q D`**:
\[
  \forall x \in \Delta_V,\;\exists y \in \Delta_V:\qquad
  (q - 2)\min_{j \in V}(A^\top x)_j + (q - 2)\max_{j \in J}(A^\top y)_j - x^\top E y \le \frac{q - 2}{q}.
\]
Its explicit two-price certificate form **`StarPlusYP q D`** (`∃ y ∈ Δ_V, p ≥ 0` with $E y \ge A p$, $\max_{j \in J}(A^\top y)_j \le \frac{1}{q} + \frac{1}{q-2}(\sum p - (q-2)\min_j(A^\top x)_j)$) implies `StarPlus q D` in three lines (`starPlus_of_starPlusYP`). By finite minimax (`BR.FiniteDual`), **`StarPlus q D`** is implied by the single-vertex linear inequality **`StarPlusDual q D`** (`starPlus_of_starPlusDual`):
\[
  \forall x \in \Delta_V,\;\forall h \in \Delta_J,\;\exists a \in V:\qquad
  (E x)_a - (q - 2)(A h)_a \ge (q - 2)\!\left(\min_{j \in V}(A^\top x)_j - \frac{1}{q}\right).
\]
At $q = 3$, this reduces to the single-vertex neighborhood bound
\[
  \forall x \in \Delta_V,\;\forall h \in \Delta_J,\;\exists a \in V:\qquad
  h(O_a) + x(O_a) + x(I_a) + x_a \le \frac{4}{3} - \min_{j \in V} x(I_j).
\]

### Main theorems

- **`quadOneVec_of_starPlus`**: for every $q \ge 3$, `StarPlus q` on all **maximal $q$-free** digraphs implies `QuadOneVec q` on **all** $q$-free digraphs. The induction on $|V|$ requires **no** strong connectivity, **no** `Rigid`, **no** $J = V$, and **no** $4$-free case split:
  1. Complete $R$ to a maximal $q$-free supergraph $H$ (`DomPrices.complete`), which lowers $\Psi_q$.
  2. Minimize $\Psi_q$ over $\{x \ge 0 : A^\top x \ge \mathbf{1}\}$. If $x$ vanishes at some vertex, restrict to $\operatorname{supp}(x)$ and apply the induction hypothesis.
  3. Otherwise $x > 0$ is an interior minimizer with $\Psi_q(x) < 0$. Its KKT multiplier $\mu \ge 0$ satisfies $E x + (q-2)(\frac{X}{q} - 1)\mathbf{1} = A\mu$, $\operatorname{supp}(\mu) \subseteq J$, and $\sum \mu = \Psi_q(x) + (q-2)X$.
  4. Pairing KKT with `StarPlus q H` at $x / X$ cancels the constant term $(q-2)(1 - X/q)$ identically and forces $M \cdot \Psi_q(x) \ge 0$, hence $M = 0$.
  5. Picking $u \in \operatorname{supp}(y)$ gives $u \not\to J$, hence $(A\mu)_u = 0$, which forces $X \le q$ and keeps $x|_{V \setminus \{u\}}$ feasible on $H - \{u\}$ with sum $\le q$, contradicting induction via `quadExcess_neg_of_sum_le`.
- **`literal_CH_of_starPlus`**, **`literal_CH_of_starPlusDual`**, **`literal_CH_of_starPlusYP`**: full literal `CH.CaccettaHaggkvistConjecture` follows unconditionally from `StarPlus` / `StarPlusDual` / `StarPlusYP` on maximal $q$-free digraphs ($q \ge 3$).

## 3. Immediate unconditional closures of `StarPlus`

- `starPlus_of_source_and_sink`: every digraph with both a source and a sink (in particular every acyclic digraph) satisfies `StarPlus q D` for all $q \ge 3$.
- `starPlusDual_of_diregular`: every $d$-diregular $2$-free digraph with $q d + 1 \le |V|$ satisfies `StarPlusDual q D` (and `StarPlus q D`) for all $q \ge 3$ by uniform averaging over $a \in V$.

## Verification

Run `python checkpoints/direct_capstone/check_star_plus.py` (without `-O`).

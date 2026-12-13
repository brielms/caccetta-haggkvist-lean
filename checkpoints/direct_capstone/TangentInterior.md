# Interior Reduction of `Tangent.Critical`: Eliminating `s = 0`, All-`r` Rigidity, and `det M_r ≠ 0`

[TangentInterior](DirectCH/TangentInterior.lean) upgrades [TangentThree](DirectCH/TangentThree.lean)
by eliminating the boundary parameter `s = 0` completely, upgrading single-parameter rigidity to
all-`r` rigidity across the entire open interval `(0, 1)`, and completely killing the
identically-singular / flat-mass pencil branch (`det M_r ≡ 0`, `φ(r) ≡ 1`).

## Main Theorems

1. **`Tangent.Pair.perturb_single_neg` (Lemma P):** For any `P : Pair D s x y` (`0 ≤ s < 1`)
   and any vertex `k ∈ V`, setting `b_i = 1` (`i ≠ k`), `b_k = -(1 - y_k) / y_k`, and
   `h = (loads D s)⁻¹ *ᵥ b` gives `∑ h = 0`, `game D s *ᵥ h = b`, and strictly positive
   probabilities `z = x + ε • h` (`0 < ε ≤ ε₀`) with `(game D s *ᵥ z) i > 0` for all `i ≠ k`
   and `(game D s *ᵥ z) k < 0`.

2. **`Tangent.Pair.no_nonzero_base_zero` (Theorem T13):** On any prime, strongly connected,
   `Skew.First` digraph, `Pair D 0 x y` excludes every nonzero nonnegative `Base D w`
   (`∀ i, w(holes i) ≤ w(outN i)`).
   - Perturbations `z_k` from Lemma P eliminate Cases 1–3 of `Contact.locate` directly.
   - In Case 4 (`Block D w S f m`), applying `Contact.locate` and `Contact.tally` to `z_k`
     forces the disjoint districts `U a = district D univ S f a` to partition `V`, with every
     `k ∈ U a` satisfying `Represents D S f a k` and the local bound
     `x k + 3 x(children (U a) k) ≤ x(U a)`.
   - Exact equality in `Contact.tally` (`3 d + 1 = 1 + 3 d`) for every choice function `g` with
     `g a ∈ U a` forces `cost_g(v) = d` for all `v ∈ V`, forcing `D u v ↔ step a b` for all
     `a ≠ b, u ∈ U a, v ∈ U b`. Any district of size `≥ 2` is a proper module (contradicting
     `Prime D`), while all singletons make `D` a tight interval circulant `C_{3d+1}(1..d)`
     (contradicting `x ≠ y`).

3. **`Tangent.necessary_interior` (Corollary T14 + Global `OccursAny` Descent):**
   Every `ShiftFailure 3 n` descends to `Tangent.CriticalAll G s u v` with:
   - strictly interior `0 < s < 1` (eliminating `s = 0` via T13 when the upper singularity hits `t = 1`,
     or descending at `t ∈ (0, 1)` when `t < 1`),
   - global open-interval minimality `∀ r ∈ (0, 1), ∀ m < |V|, ¬Occurs r m`, and
   - all-`r` rigidity `∀ r ∈ (0, 1), RigidBelow r |V|`.
   Consequently, `literal_CH3_of_inverse_symmetry_open` reduces full literal `CH(3)` to
   `InverseTestOpen` strictly on the open interval `(0, 1)`.

4. **`Tangent.CriticalAll.no_interior_boundary_null` (T15a) & `no_boundary_superharmonic_above` (T15b):**
   No boundary probability lies in the right or left kernel of `game D r` for any `r ∈ (0, 1)`,
   and no boundary probability satisfies `game D r *ᵥ z ≥ 0` for any `r ∈ [s, 1)`.

5. **`Tangent.CriticalAll.det_pencil_ne_zero` (Theorem T16):**
   Proves `∃ r : ℝ, (game D r).det ≠ 0`. If `(game D r).det = 0` for all `r`, the interior
   positive-pair locus `J ⊆ (0, 1)` is nonempty (`s ∈ J`), open (by invertibility of `loads D r`
   and continuity of `det⁻¹ • adjugate`), and relatively closed (by compactness of `Δ_V × Δ_V`
   and T15a), so connectedness of `(0, 1)` gives `(0, 1) ⊆ J`. Compact endpoint limits at `1`
   and `0` then produce `Base D x₁` alongside `Pair D 0 x₀ y₀`, contradicting Theorem T13.

6. **`Tangent.CriticalAll.no_vertex_deletion_superharmonic` (Theorem T17):**
   No positive vector on any single-vertex deletion `D - a` satisfies `game (D - a) s *ᵥ w ≥ 0`.

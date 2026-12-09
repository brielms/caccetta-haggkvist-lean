# Direct Minimal Capstone for `CH.CaccettaHaggkvistConjecture`

Single self-contained Lean 4 module: [`DirectCHCapstone.lean`](DirectCHCapstone.lean).

- **Imports:** `Mathlib.Tactic` and `LeanCH.BR.CH.Conjecture` only (zero legacy capstone, zero OAI, zero per-degree casework).
- **Axioms:** `[propext, Classical.choice, Quot.sound]` (`#guard_msgs`-checked), 0 `sorry`, 0 `native_decide`, CI-strict clean.

## Direct Literal-`CH` Open Goals

1. **Quadratic Spectral/Dual Obstruction (`literal_CH_of_no_directCHObstruction`):**
   ```lean
   theorem literal_CH_of_no_directCHObstruction
       (hNoObst : ∀ q m : ℕ, ¬ Nonempty (DirectCHObstruction q m)) :
       CH.CaccettaHaggkvistConjecture
   ```
   A `DirectCHObstruction q m` (`3 ≤ q < m`) gives a minimum-order `q`-free digraph `adj` on `Fin m` with:
   - fractional hereditary induction `hIH_frac` on all `2 ≤ k < m`,
   - strict interior minimizer `x > 0`, `∑ x = 1`, `μ = mSubMatForm (adjMat adj) q x < 0`,
   - strict positive dual `g = G 1 - q A x > 0`, `∑ g = G > 1`, `G² ≥ 1 + (m/(m-1))(-μ)`, `‖g‖² ≥ ‖x‖² + (-μ)/(m-1)`,
   - coupled linear KKT: `q A x + g = G 1` and `q Aᵀ g + x = (1 - μ) 1`,
   - global primal PSD `K ⪰ 0` (`hPSD`) and global dual PSD `K^{rev} ⪰ 0` (`hKrev_PSD`),
   - strict invertibility `A v = 0 → v = 0` (`hA_inj`), no in-twins (`hno_in_twins`), no out-twins (`hno_out_twins`),
   - primal (`hdel_v`) and dual (`hdel_rev_v`) single-vertex deletion laws,
   - strict Turán violation `1 - ‖x‖² < q xᵀ A x` (`hturan`).

2. **`q`-th Neighborhood Law (`literal_CH_of_weighted_Tq`):**
   ```lean
   theorem literal_CH_of_weighted_Tq
       (hTq : ∀ q : ℕ, 2 ≤ q → WeightedTq q) :
       CH.CaccettaHaggkvistConjecture
   ```
   Proving `w(B_q(v) \ {v}) ≥ q · w(N⁺(v))` for some `v` in every `q`-free digraph immediately closes full literal `CH` for all `q ≥ 2, r ≥ 1`.

## Quick Compile Check

```bash
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -Dweak.linter.style.whitespace=true -Dlinter.deprecated=true -DwarningAsError=true \
  checkpoints/direct_capstone/DirectCHCapstone.lean
```

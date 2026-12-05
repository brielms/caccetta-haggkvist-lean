import checkpoints.r10_20261128.claude_LawS10m
-- claude: module-path copy of claude_LawS11.lean (the original imports bare oleans).

/-!
# Law S, part 13 (claude, 2 Dec): CV-S for general widths under the shallow-tail condition.

`cvS_shallow`: a general-width prefix (`GP`, `E_{k-1} + r + 1 ≤ q`), the range condition, and **shallow tails**
(every tail of `L P`, `2 ≤ P ≤ k-1`, has a head in the core `Yc (P-1)`) give a clean vertex of `L k`.
No `noLow`, no `floor`, no `tq`: `|Tl ℓ| ≤ e_ℓ` on every layer (`Tl_le_excess`, from `Tl_shallow_card`
by induction), hence the floors and `TS (k-1) ≤ E_{k-1}`, then `cvS_chain`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- `L 1` has no tails, so its closure is empty. -/
theorem Tl_one (H : GP D V L q r k u) : Tl D V L 1 = ∅ := by
  classical
  apply eq_empty_of_forall_notMem
  intro x xT
  obtain ⟨-, y, yL, -, -, yt⟩ := mem_Tl.mp xT
  obtain ⟨-, -, j, j1, j2, -⟩ := H.tail_back le_rfl (by have := H.k2; omega) yL yt
  omega

/-- **Closure bound on every layer** under shallow tails: `|Tl ℓ| + r ≤ |L ℓ|`. -/
theorem Tl_le_excess (H : GP D V L q r k u)
    (shallow : ∀ P, 2 ≤ P → P ≤ k - 1 → ∀ c ∈ L P, ¬ outN D V c ⊆ L P ∪ L (P+1) →
      ∃ w ∈ Yc D V L (P - 1), D c w = true) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card := by
  intro ℓ
  induction ℓ with
  | zero => intro h; omega
  | succ ℓ ih =>
    intro l1 lk
    rcases Nat.eq_zero_or_pos ℓ with e | lpos
    · subst e
      simp only [Nat.zero_add]
      rw [H.Tl_one, card_empty]
      have := H.lo 1 le_rfl lk; omega
    · have prev := ih lpos (by omega)
      have r3 := H.r3
      have Yne : (Yc D V L (ℓ + 1 - 1)).Nonempty := by
        rw [show ℓ + 1 - 1 = ℓ by omega]
        apply card_pos.mp
        unfold Yc
        rw [card_sdiff_of_subset Tl_sub]
        omega
      exact H.Tl_shallow_card (by omega) lk Yne (shallow (ℓ+1) (by omega) lk)

theorem TS_le
    (hT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card) :
    (TS D V L (k - 1) : ℤ) ≤ suffixExcess L r 0 k := by
  unfold TS suffixExcess
  push_cast
  apply sum_le_sum
  intro i hi
  rw [mem_Icc] at hi
  have := hT i hi.1 hi.2
  omega

end LeanCH.BR.ClaudeLawS6.GP

namespace LeanCH.BR.ClaudeLawS11
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS9

/-- **CV-S for general widths, shallow tails.** `GP` (widths `≥ r` on `L 1 … L (k-1)`, `E_{k-1} + r + 1 ≤ q`,
top `≤ r`), the range condition (`C + (k-2) + E_{k-1} ≤ r`, `2 |L ℓ| ≤ C (C+1)`), and every tail of `L P`
(`2 ≤ P ≤ k-1`) having a head in the core `Yc (P-1)`. Then some `z ∈ L k` has all heads in `L (k+1)`. -/
theorem cvS_shallow {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (shallow : ∀ P, 2 ≤ P → P ≤ k - 1 → ∀ c ∈ L P, ¬ outN D V c ⊆ L P ∪ L (P+1) →
      ∃ w ∈ Yc D V L (P - 1), D c w = true)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have hT := H.Tl_le_excess shallow
  have ts := GP.TS_le hT
  have bud := H.budget
  exact cvS_chain H rng big (fun ℓ a b => by have := hT ℓ a b; omega) (by omega) ne

#print axioms GP.Tl_le_excess
#print axioms cvS_shallow

end LeanCH.BR.ClaudeLawS11

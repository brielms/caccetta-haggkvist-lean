import checkpoints.direct_capstone.DirectCH.CycleEquality

/-! # Paired prices on the exceptional pairs of short cycles -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.CycleContacts.Pattern
open Finset
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192


private lemma fa4 (p : Fin (3 + 1) → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> assumption

private lemma ex4 (p : Fin (3 + 1) → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
  rw [← not_forall_not, fa4]
  tauto

private lemma su4 (p : Fin (3 + 1) → ℕ) : (∑ i, p i) = p 0 + p 1 + p 2 + p 3 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem classify4 (P : Pattern 3) [DecidableRel P.L]
    (prior : ∀ i j : Fin (3 + 1), i.val ≤ j.val → P.L 0 j → P.L 0 i)
    (normal : (P.L 0 1 ∧ P.M 0 3) ∨ (P.L 0 2 ∧ P.M 0 2) ∨ (P.L 0 3 ∧ P.M 0 1))
    (one : ∀ i j, P.L 1 i → P.L 1 j → i = j)
    (a : P.L 0 0) (b : P.L 0 1)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (_total : (∑ i, (univ.filter (P.L i)).card) = 5) :
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 0 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 1 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 2 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 0 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 0 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 3 ∧ ¬P.M 0 0 ∧ ¬P.M 0 2 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 3 0 ∧ ¬P.L 3 2 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 3 0 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3) := by
  have m1 : P.M 1 1 := by simpa using P.consecutive (by decide) a (show P.L 0 (0 + 1) by simpa using b)
  have u1 : ¬ P.L 1 1 := by
    intro e
    obtain ⟨z, hz, ne⟩ := P.right m1
    exact ne (one _ _ hz e)
  have outL : ∀ i j, P.L i j → ∃ k, P.M j k ∧ k ≠ i := fun _ _ h => P.left h
  have outM : ∀ j i, P.M j i → ∃ k, P.L i k ∧ k ≠ j := fun _ _ h => P.right h
  have sep : ∀ i j k l, P.L i j → P.M k l → i ≠ l → (j - k).val ≤ (i - l).val :=
    fun _ _ _ _ x y => P.sep x y
  simp +decide only [fa4, ex4, and_true, and_false, false_or, or_false, true_implies, false_implies, imp_true_iff, true_and] at outL outM inL inM sep prior one
  simp only [card_filter, su4] at _total
  have selected :
      (P.L 1 0 ∧ P.L 2 1 ∧ P.L 3 3) ∨
      (P.L 1 0 ∧ P.L 3 1 ∧ P.L 3 3) ∨
      (P.L 1 0 ∧ P.L 3 2 ∧ P.L 3 3) ∨
      (P.L 1 2 ∧ P.L 2 2 ∧ P.L 3 1) ∨
      (P.L 1 2 ∧ P.L 2 2 ∧ P.L 3 3) ∨
      (P.L 1 2 ∧ P.L 3 1 ∧ P.L 3 2) ∨
      (P.L 1 2 ∧ P.L 3 1 ∧ P.L 3 3) := by
    grind (splits := 200) -ring
  rcases selected with h | h | h | h | h | h | h
  · left; grind (splits := 100) -ring
  · right; left; grind (splits := 100) -ring
  · right; right; left; grind (splits := 100) -ring
  · right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; right; right; grind (splits := 100) -ring


private lemma fa5 (p : Fin (4 + 1) → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 ∧ p 4 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i
    fin_cases i <;> assumption

private lemma ex5 (p : Fin (4 + 1) → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 ∨ p 4 := by
  rw [← not_forall_not, fa5]
  tauto

private lemma su5 (p : Fin (4 + 1) → ℕ) : (∑ i, p i) = p 0 + p 1 + p 2 + p 3 + p 4 := by
  simp [Fin.sum_univ_succ, add_assoc]

private theorem classify5 (P : Pattern 4) [DecidableRel P.L]
    (prior : ∀ i j : Fin (4 + 1), i.val ≤ j.val → P.L 0 j → P.L 0 i)
    (normal : (P.L 0 1 ∧ P.M 0 4) ∨ (P.L 0 2 ∧ P.M 0 3) ∨ (P.L 0 3 ∧ P.M 0 2) ∨ (P.L 0 4 ∧ P.M 0 1))
    (one : ∀ i j, P.L 1 i → P.L 1 j → i = j)
    (a : P.L 0 0) (b : P.L 0 1)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (_total : (∑ i, (univ.filter (P.L i)).card) = 6) :
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 2 ∧ ¬P.L 4 3 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 0 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 1 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 1 ∧ ¬P.L 4 2 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 0 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 1 ∧ ¬P.M 4 2 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 1 ∧ ¬P.L 1 2 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 2 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 0 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 1 ∧ ¬P.M 4 2 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 1 ∧ ¬P.L 4 2 ∧ ¬P.L 4 3 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 0 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 0 ∧ ¬P.M 4 1 ∧ ¬P.M 4 2 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 3 ∧ ¬P.L 4 4 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 3 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 0 ∧ ¬P.M 4 1 ∧ ¬P.M 4 2 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 2 ∧ ¬P.L 4 3 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 0 ∧ ¬P.M 4 1 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) ∨
    (¬P.L 0 2 ∧ ¬P.L 0 3 ∧ ¬P.L 0 4 ∧ ¬P.L 1 0 ∧ ¬P.L 1 1 ∧ ¬P.L 1 3 ∧ ¬P.L 1 4 ∧ ¬P.L 2 0 ∧ ¬P.L 2 1 ∧ ¬P.L 2 2 ∧ ¬P.L 2 3 ∧ ¬P.L 2 4 ∧ ¬P.L 3 0 ∧ ¬P.L 3 1 ∧ ¬P.L 3 2 ∧ ¬P.L 3 3 ∧ ¬P.L 3 4 ∧ ¬P.L 4 0 ∧ ¬P.L 4 3 ∧ ¬P.M 0 0 ∧ ¬P.M 0 1 ∧ ¬P.M 0 2 ∧ ¬P.M 0 3 ∧ ¬P.M 1 2 ∧ ¬P.M 1 3 ∧ ¬P.M 1 4 ∧ ¬P.M 2 1 ∧ ¬P.M 2 2 ∧ ¬P.M 2 3 ∧ ¬P.M 2 4 ∧ ¬P.M 3 0 ∧ ¬P.M 3 1 ∧ ¬P.M 3 2 ∧ ¬P.M 3 3 ∧ ¬P.M 3 4 ∧ ¬P.M 4 0 ∧ ¬P.M 4 2 ∧ ¬P.M 4 3 ∧ ¬P.M 4 4) := by
  have m1 : P.M 1 1 := by simpa using P.consecutive (by decide) a (show P.L 0 (0 + 1) by simpa using b)
  have u1 : ¬ P.L 1 1 := by
    intro e
    obtain ⟨z, hz, ne⟩ := P.right m1
    exact ne (one _ _ hz e)
  have outL : ∀ i j, P.L i j → ∃ k, P.M j k ∧ k ≠ i := fun _ _ h => P.left h
  have outM : ∀ j i, P.M j i → ∃ k, P.L i k ∧ k ≠ j := fun _ _ h => P.right h
  have sep : ∀ i j k l, P.L i j → P.M k l → i ≠ l → (j - k).val ≤ (i - l).val :=
    fun _ _ _ _ x y => P.sep x y
  simp +decide only [fa5, ex5, and_true, and_false, false_or, or_false, true_implies, false_implies, imp_true_iff, true_and] at outL outM inL inM sep prior one
  simp only [card_filter, su5] at _total
  have selected :
      (P.L 1 0 ∧ P.L 2 1 ∧ P.L 4 1 ∧ P.L 4 4) ∨
      (P.L 1 0 ∧ P.L 2 1 ∧ P.L 4 3 ∧ P.L 4 4) ∨
      (P.L 1 0 ∧ P.L 4 1 ∧ P.L 4 3 ∧ P.L 4 4) ∨
      (P.L 1 2 ∧ P.L 2 2 ∧ P.L 3 3 ∧ P.L 4 4) ∨
      (P.L 1 2 ∧ P.L 2 2 ∧ P.L 4 1 ∧ P.L 4 2) ∨
      (P.L 1 2 ∧ P.L 2 2 ∧ P.L 4 1 ∧ P.L 4 4) ∨
      (P.L 1 2 ∧ P.L 4 1 ∧ P.L 4 2 ∧ P.L 4 4) := by
    grind (splits := 200) -ring
  rcases selected with h | h | h | h | h | h | h
  · left; grind (splits := 100) -ring
  · right; left; grind (splits := 100) -ring
  · right; right; left; grind (splits := 100) -ring
  · right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; right; left; grind (splits := 100) -ring
  · right; right; right; right; right; right; grind (splits := 100) -ring


private def paid {q : ℕ} (L M : Fin (q + 1) → Fin (q + 1) → Prop)
    [DecidableRel L] [DecidableRel M] (a b c d : Fin (q + 1) → ℕ) : Prop :=
  0 < (∑ i, a i) + (∑ j, b j) ∧
  (∀ i, a i + q * (c i + ∑ j ∈ univ.filter (L i), d j) ≤ (∑ i, a i) + ∑ j, b j) ∧
  (∀ j, b j + q * (d j + ∑ i ∈ univ.filter (M j), c i) ≤ (∑ i, a i) + ∑ j, b j) ∧
  (∀ i, c i + q * (a i + ∑ j ∈ univ.filter (fun j => M j i), b j) ≤ (∑ i, c i) + ∑ j, d j) ∧
  (∀ j, d j + q * (b j + ∑ i ∈ univ.filter (fun i => L i j), a i) ≤ (∑ i, c i) + ∑ j, d j)

private theorem lift {q : ℕ} {P : Pattern q} [DecidableRel P.L] [DecidableRel P.M]
    (L M : Fin (q + 1) → Fin (q + 1) → Prop) [DecidableRel L] [DecidableRel M]
    (a b c d : Fin (q + 1) → ℕ) (cert : paid L M a b c d)
    (sub : (∀ i j, P.L i j → L i j) ∧ ∀ i j, P.M i j → M i j) :
    ∃ a b c d, paid P.L P.M a b c d := by
  obtain ⟨ha, hb⟩ := sub
  have improve (x y : ℕ) (p : Fin (q + 1) → ℕ)
      (R S : Fin (q + 1) → Prop) [DecidablePred R] [DecidablePred S]
      (h : ∀ i, R i → S i) :
      x + q * (y + ∑ i ∈ univ.filter R, p i) ≤ x + q * (y + ∑ i ∈ univ.filter S, p i) := by
    have sub' : univ.filter R ⊆ univ.filter S :=
      fun _ hi => mem_filter.mpr ⟨mem_univ _, h _ (mem_filter.mp hi).2⟩
    exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl (sum_le_sum_of_subset sub')))
  obtain ⟨pos, ho, hi, ho', hi'⟩ := cert
  exact ⟨a, b, c, d, pos,
    fun i => (improve _ _ _ _ _ (ha i)).trans (ho i),
    fun j => (improve _ _ _ _ _ (hb j)).trans (hi j),
    fun i => (improve _ _ _ (fun j => P.M j i) (fun j => M j i) (fun j => hb j i)).trans (ho' i),
    fun j => (improve _ _ _ (fun i => P.L i j) (fun i => L i j) (fun i => ha i j)).trans (hi' j)⟩

private def lookup {n : ℕ} (x : Fin n → ℕ) (i j : Fin n) : Prop :=
  (x i).testBit j.val = true

private instance {n : ℕ} (x : Fin n → ℕ) : DecidableRel (lookup x) :=
  fun i j => inferInstanceAs (Decidable ((x i).testBit j.val = true))


private theorem cert4 (P : Pattern 3) [DecidableRel P.L] [DecidableRel P.M]
    (prior : ∀ i j : Fin (3 + 1), i.val ≤ j.val → P.L 0 j → P.L 0 i)
    (normal : (P.L 0 1 ∧ P.M 0 3) ∨ (P.L 0 2 ∧ P.M 0 2) ∨ (P.L 0 3 ∧ P.M 0 1))
    (one : ∀ i j, P.L 1 i → P.L 1 j → i = j)
    (a : P.L 0 0) (b : P.L 0 1)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (total : (∑ i, (univ.filter (P.L i)).card) = 5) :
    ∃ a b c d, paid P.L P.M a b c d := by
  rcases classify4 P prior normal one a b inL inM total with h | h | h | h | h | h | h
  · apply lift (lookup ![3, 1, 2, 8]) (lookup ![9, 2, 0, 5])
      ![0, 1, 1, 1] ![0, 0, 1, 0] ![0, 1, 1, 1] ![0, 0, 1, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 1, 0, 10]) (lookup ![9, 2, 0, 3])
      ![0, 1, 1, 1] ![0, 0, 1, 0] ![0, 1, 1, 1] ![0, 0, 1, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 1, 0, 12]) (lookup ![9, 2, 2, 1])
      ![3, 2, 4, 4] ![0, 1, 1, 1] ![3, 4, 4, 2] ![0, 1, 1, 1]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 4, 2]) (lookup ![12, 3, 1, 0])
      ![1, 2, 1, 0] ![4, 3, 1, 4] ![1, 0, 1, 2] ![1, 3, 4, 4]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 4, 8]) (lookup ![8, 2, 1, 4])
      ![0, 0, 0, 0] ![1, 1, 1, 1] ![1, 1, 1, 1] ![0, 0, 0, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 0, 6]) (lookup ![10, 3, 1, 0])
      ![0, 0, 1, 0] ![1, 0, 1, 1] ![0, 0, 1, 0] ![1, 0, 1, 1]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 0, 10]) (lookup ![8, 3, 1, 2])
      ![0, 0, 1, 0] ![1, 0, 1, 1] ![0, 0, 1, 0] ![1, 0, 1, 1]
    · unfold paid; decide +kernel
    · simp +decide only [fa4, imp_true_iff, and_true, true_and]
      grind


private theorem cert5 (P : Pattern 4) [DecidableRel P.L] [DecidableRel P.M]
    (prior : ∀ i j : Fin (4 + 1), i.val ≤ j.val → P.L 0 j → P.L 0 i)
    (normal : (P.L 0 1 ∧ P.M 0 4) ∨ (P.L 0 2 ∧ P.M 0 3) ∨ (P.L 0 3 ∧ P.M 0 2) ∨ (P.L 0 4 ∧ P.M 0 1))
    (one : ∀ i j, P.L 1 i → P.L 1 j → i = j)
    (a : P.L 0 0) (b : P.L 0 1)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (total : (∑ i, (univ.filter (P.L i)).card) = 6) :
    ∃ a b c d, paid P.L P.M a b c d := by
  rcases classify5 P prior normal one a b inL inM total with h | h | h | h | h | h | h
  · apply lift (lookup ![3, 1, 2, 0, 18]) (lookup ![17, 2, 0, 0, 5])
      ![0, 1, 0, 1, 1] ![0, 0, 1, 1, 0] ![0, 1, 1, 1, 1] ![0, 0, 1, 0, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 1, 2, 0, 24]) (lookup ![17, 2, 0, 4, 1])
      ![0, 1, 1, 1, 0] ![0, 0, 1, 0, 1] ![0, 1, 1, 1, 1] ![0, 0, 1, 0, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 1, 0, 0, 26]) (lookup ![17, 2, 0, 2, 1])
      ![1, 0, 1, 1, 0] ![0, 0, 1, 1, 0] ![1, 1, 1, 1, 0] ![0, 0, 1, 0, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 4, 8, 16]) (lookup ![16, 2, 1, 4, 8])
      ![0, 0, 0, 0, 0] ![1, 1, 1, 1, 1] ![1, 1, 1, 1, 1] ![0, 0, 0, 0, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 4, 0, 6]) (lookup ![20, 3, 1, 0, 0])
      ![0, 0, 0, 1, 0] ![1, 0, 1, 1, 1] ![0, 1, 0, 1, 0] ![1, 0, 0, 1, 1]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 4, 0, 18]) (lookup ![16, 3, 1, 0, 4])
      ![0, 0, 0, 1, 0] ![1, 1, 0, 1, 1] ![0, 0, 0, 1, 0] ![1, 0, 1, 1, 1]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind
  · apply lift (lookup ![3, 4, 0, 0, 22]) (lookup ![16, 3, 1, 0, 2])
      ![0, 0, 1, 1, 0] ![1, 0, 1, 0, 1] ![0, 1, 1, 1, 1] ![0, 0, 0, 1, 0]
    · unfold paid; decide +kernel
    · simp +decide only [fa5, imp_true_iff, and_true, true_and]
      grind


/-- Paired prices for the two exceptional cycle lengths. Rows are indexed
by tails. Column j is charged at its cycle successor j + 1. -/
theorem small_prices {q : ℕ} {P : Pattern q} {p : Fin (q + 1)} [DecidableRel P.L]
    [DecidableRel P.M] (hq : q = 3 ∨ q = 4)
    (h : P.Full 0 0 p) (_last : ∀ i, p.val < i.val → ¬ ∃ x, P.L i x)
    (inL : ∀ i j, P.L i j → ∃ k, P.M k i ∧ k ≠ j)
    (inM : ∀ j i, P.M j i → ∃ k, P.L k j ∧ k ≠ i)
    (total : (∑ i, (univ.filter (P.L i)).card) = q + 2) :
    ∃ a b c d : Fin (q + 1) → ℕ, 0 < (∑ i, a i) + (∑ j, b j) ∧
      (∀ i, a i + q * (c i + ∑ j ∈ univ.filter (P.L i), d j) ≤ (∑ i, a i) + ∑ j, b j) ∧
      (∀ j, b j + q * (d j + ∑ i ∈ univ.filter (P.M j), c i) ≤ (∑ i, a i) + ∑ j, b j) ∧
      (∀ i, c i + q * (a i + ∑ j ∈ univ.filter (fun j => P.M j i), b j) ≤ (∑ i, c i) + ∑ j, d j) ∧
      (∀ j, d j + q * (b j + ∑ i ∈ univ.filter (fun i => P.L i j), a i) ≤ (∑ i, c i) + ∑ j, d j) := by
  have prior (i j : Fin (q + 1)) (hij : i.val ≤ j.val) (e : P.L 0 j) : P.L 0 i := by
    have u := P.sep e h.1 h.2.1
    rw [sub_zero] at u
    simpa only [zero_add] using h.2.2 i (hij.trans u)
  have b : P.L 0 1 := by simpa only [zero_add] using h.second (by omega)
  have h3 : 3 ≤ q := by omega
  have one (i j) (hi : P.L 1 i) (hj : P.L 1 j) : i = j := by
    classical
    obtain ⟨k, hk, _⟩ := inL _ _ h.first
    have ne : (1 : Fin (q + 1)) ≠ 0 := by
      have h1 := unit h3
      have h0 := Fin.val_zero (n := q + 1)
      omega
    have nf : ¬ P.Full 1 k 0 := fun h' => ne (P.full_unique h3 h' h)
    have bound := P.row_cap hk ne
    rw [ite_eq_right nf, sub_zero, unit h3] at bound
    exact card_le_one.mp bound _ (mem_filter.mpr ⟨mem_univ _, hi⟩)
      _ (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have hit (i : Fin (q + 1)) (he : i = 0 - p) : P.L 0 i := by
    simpa only [zero_add] using h.2.2 i (le_of_eq (congrArg Fin.val he))
  have m0 := h.1
  have n0 := h.2.1
  rcases hq with rfl | rfl
  · have normal : (P.L 0 1 ∧ P.M 0 3) ∨ (P.L 0 2 ∧ P.M 0 2) ∨ (P.L 0 3 ∧ P.M 0 1) := by
      fin_cases p
      · exact (n0 rfl).elim
      · exact Or.inr (Or.inr (⟨hit 3 (by decide), m0⟩))
      · exact Or.inr (Or.inl ⟨hit 2 (by decide), m0⟩)
      · exact Or.inl ⟨hit 1 (by decide), m0⟩
    exact cert4 P prior normal one h.first b inL inM total
  · have normal : (P.L 0 1 ∧ P.M 0 4) ∨ (P.L 0 2 ∧ P.M 0 3) ∨ (P.L 0 3 ∧ P.M 0 2) ∨ (P.L 0 4 ∧ P.M 0 1) := by
      fin_cases p
      · exact (n0 rfl).elim
      · exact Or.inr (Or.inr (Or.inr (⟨hit 4 (by decide), m0⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨hit 3 (by decide), m0⟩))
      · exact Or.inr (Or.inl ⟨hit 2 (by decide), m0⟩)
      · exact Or.inl ⟨hit 1 (by decide), m0⟩
    exact cert5 P prior normal one h.first b inL inM total


end
end LeanCH.DirectCapstone.CycleContacts.Pattern

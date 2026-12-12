import checkpoints.direct_capstone.DirectCH.Primitives

/-! # Counting the two deviations of an ordered outdegree profile

There are m ranks in each class. Count unit intervals between each
rank and its value, once above and once below. Measuring the heights
in steps of L rounds up and costs a factor of at most L.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankPath
open Finset
noncomputable section

variable {I : Type*} [Fintype I]
    {m L k t : ℕ} {e : Equiv.Perm I} {d c : I → ℕ → ℕ}

def grid (I : Type*) [Fintype I] (m : ℕ) : Finset (I × ℕ) :=
  univ ×ˢ range m

def plus (m : ℕ) (d : I → ℕ → ℕ) :=
  ∑ z ∈ grid I m, (d z.1 z.2 - z.2)

def minus (m : ℕ) (d : I → ℕ → ℕ) :=
  ∑ z ∈ grid I m, (z.2 - d z.1 z.2)

def high (m : ℕ) (d : I → ℕ → ℕ) (k : ℕ) :=
  (grid I m).filter fun z => z.2 + k < d z.1 z.2

def low (m : ℕ) (d : I → ℕ → ℕ) (k : ℕ) :=
  (grid I m).filter fun z => d z.1 z.2 + k < z.2

lemma grid_mem {z : I × ℕ} : z ∈ grid I m ↔ z.2 < m := by simp [grid]

lemma high_mem {z : I × ℕ} : z ∈ high m d k ↔ z.2 < m ∧ z.2 + k < d z.1 z.2 := by
  simp [high, grid_mem]

lemma low_mem {z : I × ℕ} : z ∈ low m d k ↔ z.2 < m ∧ d z.1 z.2 + k < z.2 := by
  simp [low, grid_mem]

private lemma swap_count (f : I × ℕ → ℕ) (m L : ℕ) :
    (∑ k ∈ range m, ((grid I m).filter fun z => L * k < f z).card) =
      ∑ z ∈ grid I m, ((range m).filter fun k => L * k < f z).card := by
  simp only [card_filter]
  rw [sum_comm]

private lemma rounded {t : ℕ} (ht : t ≤ m) (pos : 0 < L) :
    t ≤ L * ((range m).filter fun k => L * k < t).card := by
  let A := (range m).filter fun k => L * k < t
  change t ≤ L * A.card
  by_contra! small
  have le := Nat.le_mul_of_pos_left A.card pos
  have sub : range (A.card + 1) ⊆ A := by
    intro k hk
    have h := mem_range.mp hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),
      lt_of_le_of_lt (Nat.mul_le_mul_left L (by omega)) small⟩
  have h := card_le_card sub
  rw [card_range] at h
  omega

private lemma exact_count (f : I × ℕ → ℕ) (m : ℕ) (b : ∀ z ∈ grid I m, f z ≤ m) :
    (∑ k ∈ range m, ((grid I m).filter fun z => k < f z).card) = ∑ z ∈ grid I m, f z := by
  have h := swap_count f m 1
  simp only [one_mul] at h
  rw [h]
  refine sum_congr rfl fun z hz => ?_
  have le := b z hz
  rw [show ((range m).filter fun k => k < f z) = range (f z) by
    ext k; simp only [mem_filter, mem_range]; omega, card_range]

private lemma rounded_count (f : I × ℕ → ℕ) (m : ℕ) (b : ∀ z ∈ grid I m, f z ≤ m)
    (pos : 0 < L) :
    (∑ z ∈ grid I m, f z) ≤
      L * ∑ k ∈ range m, ((grid I m).filter fun z => L * k < f z).card := by
  rw [swap_count, mul_sum]
  exact sum_le_sum fun z hz => rounded (b z hz) pos

lemma high_total (cap : ∀ i x, x < m → d i x ≤ m) :
    (∑ k ∈ range m, (high m d k).card) = plus m d := by
  have h := exact_count (fun z => d z.1 z.2 - z.2) m
    (fun z hz => (Nat.sub_le _ _).trans (cap _ _ (grid_mem.mp hz)))
  simpa only [Nat.lt_sub_iff_add_lt, high, plus, add_comm] using h

lemma low_total (m : ℕ) (d : I → ℕ → ℕ) :
    (∑ k ∈ range m, (low m d k).card) = minus m d := by
  have h := exact_count (fun z : I × ℕ => z.2 - d z.1 z.2) m
    (fun z hz => (Nat.sub_le _ _).trans (grid_mem.mp hz).le)
  simpa only [Nat.lt_sub_iff_add_lt, low, minus, add_comm] using h

lemma high_round (cap : ∀ i x, x < m → d i x ≤ m) (pos : 0 < L) :
    plus m d ≤ L * ∑ k ∈ range m, (high m d (L * k)).card := by
  have h := rounded_count (fun z => d z.1 z.2 - z.2) m
    (fun z hz => (Nat.sub_le _ _).trans (cap _ _ (grid_mem.mp hz))) pos
  simpa only [Nat.lt_sub_iff_add_lt, high, plus, add_comm] using h

lemma low_round (m : ℕ) (d : I → ℕ → ℕ) (pos : 0 < L) :
    minus m d ≤ L * ∑ k ∈ range m, (low m d (L * k)).card := by
  have h := rounded_count (fun z : I × ℕ => z.2 - d z.1 z.2) m
    (fun z hz => (Nat.sub_le _ _).trans (grid_mem.mp hz).le) pos
  simpa only [Nat.lt_sub_iff_add_lt, low, minus, add_comm] using h

end
end LeanCH.DirectCapstone.RankPath

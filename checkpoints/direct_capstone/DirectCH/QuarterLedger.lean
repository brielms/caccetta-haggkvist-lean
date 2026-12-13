import checkpoints.direct_capstone.DirectCH.QuarterSpace

/-! # A simultaneous bound on the unpaid fractions of independent triples -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

variable {r : ℕ}

/-- One account per ordered nonadjacent pair. At a pair that has any
common successor, leave one quarter unspent. -/
def Fits (D : V → V → Prop) [DecidableRel D] (f : V → V → V → ℕ) : Prop :=
  ∀ x, ∀ y ∈ holes D x, (∑ z ∈ pool D x y, f x y z) +
    (if 0 < (core D x y).card then 1 else 0) ≤ 4 * (core D x y).card

def debt (D : V → V → Prop) [DecidableRel D] (f : V → V → V → ℕ) :=
  volume fun x y z => if tri D x y z = 1 then 4 - (f x y z + f y z x + f z x y) else 0

variable {f : V → V → V → ℕ}

theorem Fits.bill (fit : Fits D f) :
    4 * triples D + 3 * shared D ≤ debt D f + 12 * forks D := by
  let v (x y z) := if tri D x y z = 1 then f x y z else 0
  have row (x y z) : 4 * tri D x y z ≤
      (if tri D x y z = 1 then 4 - (f x y z + f y z x + f z x y) else 0) +
      (v x y z + v y z x + v z x y) := by
    by_cases h : y ∈ holes D x ∧ z ∈ pool D x y
    · have flip {u w : V} (g : w ∈ holes D u) : u ∈ holes D w := by
        obtain ⟨_, ne, a, b⟩ := mem_filter.mp g
        exact mem_filter.mpr ⟨mem_univ _, ne.symm, b, a⟩
      obtain ⟨a,b⟩ := mem_inter.mp h.2
      have aa : z ∈ holes D y ∧ x ∈ pool D y z := ⟨b, mem_inter.mpr ⟨flip h.1, flip a⟩⟩
      have bb : x ∈ holes D z ∧ y ∈ pool D z x := ⟨flip a, mem_inter.mpr ⟨flip b,h.1⟩⟩
      simp only [v, tri, h, aa, bb, true_and, ↓reduceIte]
      omega
    simp [tri, h]
  have sum : volume v + shared D ≤ 4 * forks D := by
    unfold volume shared forks
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x _ => ?_
    rw [card_filter, mul_sum, ← univ_inter (holes D x), ← filter_mem_eq_inter,
      sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    by_cases h : y ∈ holes D x
    · simp only [true_and, h, v, tri, ↓reduceIte]
      have b := fit x y h
      rw [← univ_inter (pool D x y), ← filter_mem_eq_inter, sum_filter] at b
      simpa using b
    simp [h, v, tri]
  have charged := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => sum_le_sum (s := univ) fun z _ => row x y z
  rw [← tri_count]
  have same := three v
  simp only [sum_add_distrib, ← mul_sum] at charged
  simp only [volume, debt, sum_add_distrib] at same sum ⊢
  linarith only [charged, same, sum]

theorem Fits.bound [Nonempty V] (fit : Fits D f) (hf : IsQFree D 3)
    (hr : 0 < r) (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    4 * baseline (Fintype.card V) r + 3 * shared D ≤ debt D f + 12 * loss D r := by
  linarith only [fit.bill, balance hf hr deg size]

theorem Fits.exact [Nonempty V] (fit : Fits D f) (hf : IsQFree D 3)
    (hr : 0 < r) (deg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    4 * baseline (Fintype.card V) r + 3 * shared D ≤ debt D f := by
  have b := fit.bill
  rw [regular hf hr deg size] at b
  unfold baseline
  omega

end
end LeanCH.DirectCapstone.Forks

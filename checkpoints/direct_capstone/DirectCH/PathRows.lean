import checkpoints.direct_capstone.DirectCH.PathLift

/-! # Projecting the selected first arcs

At a fixed copy of a tail, count every selected head over its label.
A two-step contact over a nonneighbor then reaches every copy of that
nonneighbor. Thus the same deficit bound works at each copy of a tail.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E X Y U W : Finset (V × V)}
    {w b : V → ℝ}

variable {n : V → ℕ} {a c : Copy n} {Q : Finset (Copy n × Copy n)}

def fiberAll (n : V → ℕ) (S : Finset V) : Finset (Copy n) := univ.filter fun x => x.1 ∈ S

lemma fiberAll_mem {S : Finset V} : a ∈ fiberAll n S ↔ a.1 ∈ S := by simp [fiberAll]

lemma fiberAll_size (n : V → ℕ) (S : Finset V) :
    ((fiberAll n S).card : ℝ) = ∑ i ∈ S, (n i : ℝ) := by
  rw [fiberAll, card_filter, Fintype.sum_sigma, Nat.cast_sum,
    ← univ_inter S, ← filter_mem_eq_inter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h]

theorem row_price (sub : Q ⊆ arrows (liftD D n))
    (bound : Covers D (fun i => (n i : ℝ)) b) (a : Copy n) :
    ((rowSet Q a).card : ℝ) ≤ ((rowSet (second (liftD D n) Q) a).card : ℝ) + b a.1 := by
  let T := (rowSet Q a).image Sigma.fst
  have fit : T ⊆ outN D a.1 := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
    have h := mem_arrows.mp (sub (row_mem.mp hv))
    exact mem_outN.mpr h
  have first : rowSet Q a ⊆ fiberAll n T :=
    fun _ h => fiberAll_mem.mpr (mem_image_of_mem Sigma.fst h)
  have last : fiberAll n (reached D a.1 T) ⊆ rowSet (second (liftD D n) Q) a := by
    intro v hv
    obtain ⟨gap, i, hi, iv⟩ := reach_mem.mp (fiberAll_mem.mp hv)
    obtain ⟨ne, no, back⟩ := mem_gaps.mp gap
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hi
    exact row_mem.mpr (mem_second.mpr
      ⟨mem_gaps.mpr ⟨fun e => ne (congrArg Sigma.fst e), no, back⟩, u, row_mem.mp hu, iv⟩)
  have small := bound _ T fit
  rw [← fiberAll_size, ← fiberAll_size] at small
  exact (Nat.cast_le.mpr (card_le_card first)).trans
    (small.trans (add_le_add_left (Nat.cast_le.mpr (card_le_card last)) _))

theorem copy_price (sub : Q ⊆ arrows (liftD D n))
    (bound : Covers D (fun i => (n i : ℝ)) b) :
    (Q.card : ℝ) ≤ ((second (liftD D n) Q).card : ℝ) + ∑ i, (n i : ℝ) * b i := by
  have h := sum_le_sum (s := univ) fun a _ => row_price sub bound a
  rw [sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum, row_total, row_total,
    Fintype.sum_sigma (fun a : Copy n => b a.1)] at h
  simpa using h

theorem repeat_closed (hf : IsQFree D 3) (n : V → ℕ)
    (closed : ∀ i j k, D i j → D j k → (i, k) ∈ gaps D → (i, k) ∈ E) :
    ∀ a u c : Copy n, liftD D n a u → liftD D n u c →
      (a,c) ∈ gaps (liftD D n) → (a,c) ∈ repeatPairs n E := by
  intro a u c au uc gap
  obtain ⟨_, no, back⟩ := mem_gaps.mp gap
  change D a.1 u.1 at au
  change D u.1 c.1 at uc
  refine repeat_iff.mpr (closed _ _ _ au uc (mem_gaps.mpr ⟨?_, no, back⟩))
  intro eq
  rw [eq] at au
  exact isQFree_asym (by decide : 2 ≤ 3) hf au uc

lemma repeat_mono (n : V → ℕ) (sub : X ⊆ E) : repeatPairs n X ⊆ repeatPairs n E := by
  rintro ⟨x,y⟩ h
  exact repeat_iff.mpr (sub (repeat_iff.mp h))

lemma repeat_separate (n : V → ℕ) (h : separate X Y) :
    separate (repeatPairs n X) (repeatPairs n Y) :=
  fun _ _ l r => h _ _ (repeat_iff.mp l) (repeat_iff.mp r)

end
end LeanCH.DirectCapstone.PathPrune

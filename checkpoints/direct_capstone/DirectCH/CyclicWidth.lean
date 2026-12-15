import checkpoints.direct_capstone.DirectCH.ArcTurns

/-! # One extra unit in the circular width bound at cutoff three -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

namespace Window
open Turns

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {n : ℕ}

theorem law_of_sink (i : V) (sink : ∀ j, ¬ D i j) : Law D := by
  let p (j : V) : ℝ := if i = j then 1 else 0
  refine ⟨p,fun j => by simp [p]; split <;> norm_num,by simp [p],fun j => ?_⟩
  have h : (∑ k ∈ inN D j, p k) = 0 := by simp [p,mem_inN,sink]
  rw [Donor.slack,h]
  unfold p
  split <;> norm_num

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
lemma short_three (pos : V → Fin n) (inj : Function.Injective pos) (hf : IsQFree D 3)
    (f : V → V) (edge : ∀ i, D i (f i))
    (width : ∀ i, 3 * (pos (f i) - pos i).val ≤ n) (i : V) :
    ∑ k ∈ range 3, (pos (f (f^[k] i)) - pos (f^[k] i)).val < n := by
  let a := pos i
  let b := pos (f i)
  let c := pos (f (f i))
  let d := pos (f (f (f i)))
  have ne : a.val ≠ d.val := by
    intro e
    have eq : i = f (f (f i)) := inj (Fin.ext e)
    exact isQFree_no_tri le_rfl hf (edge i) (edge (f i)) (by
      conv_rhs => rw [eq]
      exact edge _)
  have bound : (b - a).val + (c - b).val + (d - c).val ≤ n := by
    have h₀ : 3 * (b - a).val ≤ n := width i
    have h₁ : 3 * (c - b).val ≤ n := width (f i)
    have h₂ : 3 * (d - c).val ≤ n := width (f (f i))
    omega
  have first := distance a b
  have next := distance b c
  have last := distance c d
  simp only [sum_range_succ,range_zero,sum_empty,zero_add,Function.iterate_zero_apply,
    Function.iterate_succ_apply]
  change (b - a).val + (c - b).val + (d - c).val < n
  unfold wrap at first next last
  split_ifs at first next last <;> simp only [one_mul,zero_mul] at first next last <;> omega

theorem law_of_third [Nonempty V] (pos : V → Fin n) (inj : Function.Injective pos)
    (hf : IsQFree D 3) (width : ∀ i j, D i j → 3 * (pos j - pos i).val ≤ n) : Law D := by
  by_cases sink : ∃ i, ∀ j, ¬D i j
  · exact law_of_sink _ sink.choose_spec
  push Not at sink
  have ne (i : V) : (outN D i).Nonempty :=
    ⟨_,mem_outN.mpr (sink i).choose_spec⟩
  choose f edge last using fun i => exists_max_image (outN D i) (fun j =>
    (pos j - pos i).val) (ne i)
  refine Turns.law pos f (fun i j e => ⟨?_,last i j (mem_outN.mpr e)⟩)
    (short_three pos inj hf f (fun i => mem_outN.mp (edge i))
      (fun i => width i _ (mem_outN.mp (edge i))))
  apply Nat.pos_of_ne_zero
  intro zero
  let _ : NeZero n := ⟨by have := (pos i).isLt; omega⟩
  have eq : j = i := inj (sub_eq_zero.mp (Fin.ext zero))
  exact TiedNeighborhoods.no_self hf i (eq ▸ e)

/-- Arbitrarily many omissions are allowed in each row. At order
3r+2 the last two distances interact, and the integer table gives a
common price for all nonnegative vertex weights. -/
theorem law_of_narrow {G : Fin n → Fin n → Prop} [DecidableRel G] (hn : 0 < n)
    (hf : IsQFree G 3) (h : Narrow G) : Law G := by
  by_cases two : n = 2
  · subst n
    by_cases e : G 0 1
    · apply law_of_sink 1
      intro j
      fin_cases j
      · exact TiedNeighborhoods.asym hf e
      exact TiedNeighborhoods.no_self hf _
    apply law_of_sink 0
    intro j
    fin_cases j
    · exact TiedNeighborhoods.no_self hf _
    exact e
  by_cases rem : n % 3 = 2
  · obtain ⟨r,hr,rfl⟩ : ∃ r, 0 < r ∧ n = 3 * r + 2 := ⟨n / 3,by omega,by omega⟩
    exact narrow_law hr hf h
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  apply law_of_third (fun i => i) Function.injective_id hf
  intro i j e
  have := h i j e
  omega

end Window

end
end LeanCH.DirectCapstone.SquareLift

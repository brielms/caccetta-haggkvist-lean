import checkpoints.direct_capstone.DirectCH.LoadGeometry

/-! # Shortest cycles through two vertices by two shortcuts -/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset CycleExterior
noncomputable section
namespace First

variable {V : Type*} [Fintype V] [Nonempty V] {q : ℕ}
    {D : V → V → Prop} [DecidableRel D] {w : V → ℝ} (F : First D q w)
include F

/-- Removing a pair with enough combined mass pays for one step
of the cutoff. A shortest cycle must use both removed vertices. -/
theorem pair_cycle {x y : V} (xy : x ≠ y)
    (heavy : (∑ i, w i) ≤ w x + w y + ((q : ℝ) - 1)) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = q + 1 ∧
      hasWalk D a x y ∧ hasWalk D b y x := by
  classical
  have hq := F.cutoff
  let X := {i : V // i ≠ x}
  let t : X := ⟨y, xy.symm⟩
  let Y := {i : X // i ≠ t}
  let E := bypass D x
  let G := bypass E t
  have ne : Nonempty Y := by
    have sz := F.order
    have card : ({x, y} : Finset V).card < (univ : Finset V).card := by
      simp only [card_univ, card_insert_of_notMem (show x ∉ ({y} : Finset V) by simpa using xy),
        card_singleton]
      omega
    obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card card
    simp only [mem_insert, mem_singleton, not_or] at hz
    exact ⟨⟨⟨z, hz.1⟩, fun eq => hz.2 (congrArg Subtype.val eq)⟩⟩
  let _ : Nonempty Y := ne
  let _ : DecidableRel E := fun _ _ => Classical.propDecidable _
  let _ : DecidableRel G := fun _ _ => Classical.propDecidable _
  have fe : IsQFree E (q - 1) := bypass_free F.free x
  have fg : ¬ IsQFree G (q - 1) := by
    intro fg
    apply F.prior (q - 1) (Fintype.card Y) (.inl (by omega))
    apply failure (by omega : 2 ≤ q - 1) fg (a := fun i : Y => w i.val.val)
      (fun i => F.pos _)
    have re : ∀ i : X, 1 ≤ ∑ j ∈ outN E i, w j.val :=
      bypass_rows (by omega) F.free w F.pos F.fits.2 x
    refine ⟨?_, bypass_rows (by omega) fe (fun i : X => w i.val) (fun i => F.pos _) re t⟩
    have h1 : (∑ i, w i) = w x + ∑ i : X, w i.val := Fintype.sum_eq_add_sum_subtype_ne w x
    have h2 : (∑ i : X, w i.val) = w y + ∑ i : Y, w i.val.val :=
      Fintype.sum_eq_add_sum_subtype_ne (fun i : X => w i.val) t
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    linarith only [h1, h2, heavy]
  unfold IsQFree at fg
  push Not at fg
  obtain ⟨n, hn, nq, i, closed⟩ := fg
  rcases bypass_lift fe t nq closed with old | ⟨a, b, ha, hb, ab, fw, bw⟩
  · exact (fe n hn nq _ old).elim
  have back : hasWalk E (b + a) t t := hasWalk_append bw fw
  rcases bypass_lift F.free x (by omega : b + a ≤ q) back with old | ⟨r, s, hr, hs, rs, yx, xz⟩
  · exact (F.free _ (by omega) (by omega) _ old).elim
  have low : q < s + r := by
    by_contra! le
    exact F.free _ (by omega) le x (hasWalk_append xz yx)
  exact ⟨s, r, hs, hr, by omega, xz, yx⟩

/-- Every pair of successors of a two-out vertex lies together on
a shortest cycle, even when neither points to the other. -/
theorem cycle_of_two {i x y : V} (xy : x ≠ y) [DecidableEq V]
    (row : outN D i = {x, y}) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ a + b = q + 1 ∧
      hasWalk D a x y ∧ hasWalk D b y x := by
  have h := F.fits.2 i
  rw [row, sum_pair xy] at h
  apply F.pair_cycle xy
  linarith only [h, F.fits.1]

end First
end
end LeanCH.DirectCapstone.UnitLoads

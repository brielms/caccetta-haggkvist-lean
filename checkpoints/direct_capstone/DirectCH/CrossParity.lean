import checkpoints.direct_capstone.DirectCH.CrossTwenty

/-! # Reduction of the square and subset checks to two parity classes -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate.Twenty
open Finset

private abbrev V := Fin 20

def move (i : V) : V ≃ V := Equiv.addRight ((⟨i.val % 2, by omega⟩ : V) - i)

lemma rep (i : V) : move i i ∈ ({0, 1} : Finset V) := by
  revert i
  decide +kernel

private lemma parity (i j : V) : (move i j).val % 2 = j.val % 2 := by
  revert i j
  decide +kernel

private lemma dist (i j k : V) : step (move i j) (move i k) = step j k := by
  let d := (⟨i.val % 2, by omega⟩ : V) - i
  change step (j + d) (k + d) = _
  simp only [step, Fin.val_add]
  omega

lemma arc (i j k : V) : edge (move i j) (move i k) ↔ edge j k := by
  simp only [edge, dist]

lemma same (i j : V) : units (move i j) = units j := by
  simp only [units, parity]

private lemma same_price (i j : V) (s : ℕ) : tick (move i j) s = tick j s := by
  simp only [tick, parity]

def reach (i : V) (T : Finset V) :=
  (univ : Finset V).filter fun k => ¬edge i k ∧ ∃ j ∈ T, edge j k

lemma reach_eq (i : V) (T : Finset V) :
    reach (move i i) (T.map (move i).toEmbedding) = (reach i T).map (move i).toEmbedding := by
  ext k
  obtain ⟨j, rfl⟩ := (move i).surjective k
  rw [mem_map_equiv, Equiv.symm_apply_apply]
  simp only [reach, mem_filter, mem_univ, true_and, arc, mem_map]
  constructor
  · rintro ⟨off, x, ⟨y, h, rfl⟩, e⟩
    exact ⟨off, y, h, (arc i _ _).mp e⟩
  rintro ⟨off, x, hx, e⟩
  exact ⟨off, move i x, ⟨x, hx, rfl⟩, (arc i _ _).mpr e⟩

set_option maxHeartbeats 3000000 in
private lemma base_squares : ∀ i ∈ ({0, 1} : Finset V), ∀ j ∈ outN edge i, ∀ k ∈ outN edge j,
    ∀ l ∈ outN edge k, edge l i →
      80000 < left i j + right l k ∧ 40000 * 40000 < left i j * right l k := by
  decide +kernel

theorem squares : ∀ i j, edge i j → ∀ k, edge j k → ∀ l, edge k l → edge l i →
    80000 < left i j + right l k ∧ 40000 * 40000 < left i j * right l k := by
  intro i j ij k jk l kl li
  have h := base_squares _ (rep i) _ (mem_outN.mpr ((arc i _ _).mpr ij)) _ (mem_outN.mpr ((arc i _ _).mpr jk))
    _ (mem_outN.mpr ((arc i _ _).mpr kl)) ((arc i _ _).mpr li)
  simpa only [left, right, dist, same_price] using h


end LeanCH.DirectCapstone.SquareRate.Twenty

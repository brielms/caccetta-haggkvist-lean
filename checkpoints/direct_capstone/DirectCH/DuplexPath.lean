import checkpoints.direct_capstone.DirectCH.DuplexTransfer

/-! # A price on each ordered nonedge and an opposite-arc estimate -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.Duplex
open Finset SquareRate Separation SeymourCuts
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {w : V → ℝ} {h g p : V → V → ℝ} {i j k l : V} {d t : ℝ} {T : V → Finset V}


abbrev Front (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (h : V → V → ℝ) :=
  Prices D (arrows D) (gaps D) w w h

abbrev Back (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (g : V → V → ℝ) :=
  Prices (revAdj D) (flipSet (arrows D)) (gaps D) w w g

lemma arcs_row (D : V → V → Prop) [DecidableRel D] (i : V) :
    rowSet (arrows D) i = outN D i := by ext; simp [row_mem, mem_outN]

lemma reach_eq (D : V → V → Prop) [DecidableRel D] (i : V) (S : Finset V) :
    targets D (gaps D) i S = reached D i S := by
  ext; rw [mem_targets, reach_mem]

theorem move (pw : ∀ i, 0 < w i) (H : Front D w h)
    (i : V) {f u : V → ℝ} (fn : ∀ j ∈ outN D i, 0 ≤ f j)
    (un : ∀ k ∈ rowSet (gaps D) i, 0 ≤ u k)
    (edge : ∀ j ∈ outN D i, ∀ k ∈ rowSet (gaps D) i, D j k → f j ≤ u k) :
    (∑ j ∈ outN D i, w j * h i j * f j) ≤ ∑ k ∈ rowSet (gaps D) i, w k * u k := by
  refine transfer (fun j _ => mul_nonneg (pw j).le ((H i).nn j)) (fun k _ => (pw k).le)
    fn un ?_
  intro S hs
  rw [← arcs_row] at hs
  apply ((H i).dominated pw (cost_submodular D _ (fun k => (pw k).le) i) hs).trans
  apply sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => (pw k).le)
  intro k hk
  obtain ⟨a, j, hj, jk⟩ := mem_targets.mp hk
  exact mem_filter.mpr ⟨row_mem.mpr a, j, hj, edge j
    (mem_outN.mpr (mem_arrows.mp (row_mem.mp (hs hj)))) k (row_mem.mpr a) jk⟩

def via (D : V → V → Prop) [DecidableRel D] (i k : V) := outN D i ∩ inN D k

def quote (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i k : V) :=
  if e : (via D i k).Nonempty then ((via D i k).image (fun j => 1 / h i j)).max' (e.image _) else (0 : ℝ)

lemma low_quote (ij : j ∈ outN D i) (jk : D j k) :
    1 / h i j ≤ quote D h i k := by
  have mem : j ∈ via D i k := mem_inter.mpr ⟨ij, mem_inN.mpr jk⟩
  rw [quote, dite_eq_left (show (via D i k).Nonempty from ⟨_,mem⟩)]
  exact le_max' _ _ (mem_image_of_mem (fun j => 1 / h i j) mem)

lemma quote_cases (D : V → V → Prop) [DecidableRel D] (h : V → V → ℝ) (i k : V) :
    quote D h i k = 0 ∨ ∃ j ∈ outN D i, D j k ∧ quote D h i k = 1 / h i j := by
  unfold quote
  split
  · next ne =>
      obtain ⟨j, hj, eq⟩ := mem_image.mp (max'_mem ((via D i k).image (fun j => 1 / h i j))
        (ne.image _))
      exact .inr ⟨j, (mem_inter.mp hj).1, mem_inN.mp (mem_inter.mp hj).2, eq.symm⟩
  exact .inl rfl

theorem opposite (hf : IsQFree D 3) (pw : ∀ i, 0 < w i)
    (H : Front D w h) (G : Back D w g) (ij : j ∈ outN D i) (jk : D j k) :
    quote D h k i ≤ g j i := by
  rcases quote_cases D h k i with zero | ⟨l, kl, li, eq⟩
  · rw [zero]; exact (G j).nn i
  have a := reciprocal pw pw H G (i := k) (l := j) (by
    intro x y kx jy xy
    have yj := flip_mem.mp jy
    have b := arc_corners hf k x y j kx yj xy jk
    exact ⟨Cost.gap_symm _ _ _ b.1, Cost.gap_symm _ _ _ b.2⟩)
    (mem_arrows.mpr (mem_outN.mp kl)) (flip_mem.mpr (mem_arrows.mpr (mem_outN.mp ij))) li
  have hp : 0 < h k l := ((H k).nn l).lt_of_ne (by intro e; rw [← e, zero_mul] at a; norm_num at a)
  rw [eq, div_le_iff₀ hp, mul_comm]
  exact a

end
end LeanCH.DirectCapstone.PathPrune.Duplex

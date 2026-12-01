import checkpoints.laws_external_20261130.results.ext_l2_far_incidence
import checkpoints.laws_external_20261130.results.ext_row_induction

namespace LeanCH.BR.ExtL2CutDegree
open Finset BRq2 BRq3 ExtL2FarIncidence ExtRowInduction ExtTightDipAndWindow ExtMarkedPuncture

/-- Across the selected cut, price only the targets a particular row can
actually use. Its possible earlier landings share the same per-row budget. -/
theorem cut_price {D : CH.Digraph} {V P B T G : Finset ℕ} {q r m f : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (bv : B ⊆ V) (gb : G ⊆ B)
    (ne : G.Nonempty) (ch : CHdegAt q m) (order : G.card ≤ q*m)
    (deg : ∀ z ∈ G, r ≤ (outN D V z).card)
    (place : ∀ z ∈ G, outN D V z ⊆ P ∪ B ∪ T)
    (budget : ∀ z ∈ G, (outN D (B \ G) z).card+(possible D V P z (q-1)).card ≤ f) :
    r < T.card+f+m := by
  classical
  obtain ⟨z,zg,low⟩ : ∃ z ∈ G, (outN D G z).card<m := by
    by_contra! every
    exact (not_lt_of_ge order) (ch D G ne every (free.mono_set (gb.trans bv)))
  have split : outN D B z ⊆ outN D G z ∪ outN D (B \ G) z := by
    intro x hx
    obtain ⟨xb,zx⟩ := mem_outN.mp hx
    by_cases xg : x ∈ G
    · exact mem_union_left _ (mem_outN.mpr ⟨xg,zx⟩)
    · exact mem_union_right _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨xb,xg⟩,zx⟩)
  have cap := (card_le_card split).trans (card_union_le _ _)
  have price := row_price free q1 (deg z zg) (place z zg)
  have billed := budget z zg
  omega

/-- An order-q subset in the terminal shell bounds the deficit by the
largest combined external cut and far count on any row in that subset. -/
theorem terminal_cut {D : CH.Digraph} {V G : Finset ℕ} {u q r j f : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j+2 ≤ q)
    (deg : ∀ z ∈ V, r ≤ (outN D V z).card) (gb : G ⊆ bfs D V u (j+1))
    (ne : G.Nonempty) (order : G.card ≤ q)
    (budget : ∀ z ∈ G, (outN D (bfs D V u (j+1) \ G) z).card+
      (possible D V (puncture D V u j) z (q-1)).card ≤ f) :
    r ≤ (bfs D V u (j+2)).card+f := by
  have place (z : ℕ) (zg : z ∈ G) : outN D V z ⊆
      puncture D V u j ∪ bfs D V u (j+1) ∪ bfs D V u (j+2) := by
    intro x hx
    have zm : z ∈ puncture D V u (j+1) := by
      rw [puncture_succ]
      exact mem_union_right _ (gb zg)
    have target := puncture_step free hu time zm hx
    rw [puncture_succ,puncture_succ] at target
    exact target
  have pay := cut_price free (by omega) (bfs_sub hu _) gb ne base_one (by simpa using order)
    (fun z zg => deg z (bfs_sub hu _ (gb zg))) place budget
  omega

#print axioms cut_price
/-- info: 'LeanCH.BR.ExtL2CutDegree.terminal_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal_cut
end LeanCH.BR.ExtL2CutDegree

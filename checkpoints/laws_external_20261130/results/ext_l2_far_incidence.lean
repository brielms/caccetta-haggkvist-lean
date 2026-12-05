import checkpoints.laws_external_20261130.results.ext_marked_puncture

namespace LeanCH.BR.ExtL2FarIncidence
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture

noncomputable def possible (D : CH.Digraph) (V P : Finset ℕ) (z t : ℕ) : Finset ℕ := by
  classical exact P.filter (fun x => z ∉ ball D V x t)

/-- An individual row can spend its deficit only in its own shell or
on an earlier vertex whose forward ball still misses that row. -/
theorem row_price {D : CH.Digraph} {V P B T : Finset ℕ} {q r z : ℕ}
    (free : QFree D V q) (q1 : 1 ≤ q) (degree : r ≤ (outN D V z).card)
    (place : outN D V z ⊆ P ∪ B ∪ T) :
    r ≤ T.card+(outN D B z).card+(possible D V P z (q-1)).card := by
  classical
  have cover : outN D V z ⊆ T ∪ outN D B z ∪ possible D V P z (q-1) := by
    intro x h
    obtain ⟨xv,zx⟩ := mem_outN.mp h
    rcases mem_union.mp (place h) with m | t
    · rcases mem_union.mp m with p | b
      · exact mem_union_right _ (mem_filter.mpr ⟨p,fun near => no_back_arc free xv near (by omega) zx⟩)
      exact mem_union_left _ (mem_union_right _ (mem_outN.mpr ⟨b,zx⟩))
    exact mem_union_left _ (mem_union_left _ t)
  have bill := degree.trans ((card_le_card cover).trans (card_union_le _ _))
  have pair := card_union_le T (outN D B z)
  omega

/-- The same pairs counted once from the earlier layer and once from the
current layer. Restricting Z to arbitrary subsets keeps the rowwise constraint. -/
theorem transpose (D : CH.Digraph) (V P Z : Finset ℕ) (t : ℕ) :
    ∑ z ∈ Z, (possible D V P z t).card = ∑ x ∈ P, (Z \ ball D V x t).card := by
  classical
  have left (z : ℕ) : (possible D V P z t).card=∑ x ∈ P, if z ∉ ball D V x t then 1 else 0 := by
    unfold possible
    rw [card_filter]
  have right (x : ℕ) : (Z \ ball D V x t).card=∑ z ∈ Z, if z ∉ ball D V x t then 1 else 0 := by
    rw [show Z \ ball D V x t=Z.filter (fun z => z ∉ ball D V x t) by ext z; simp,card_filter]
  simp_rw [left,right]
  exact sum_comm

/-- Actual BFS version for every selection of top rows and every earlier
history. The cost discounts the individual internal outdegree of each row. -/
theorem terminal_pairs {D : CH.Digraph} {V Z : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (time : j + 2 ≤ q)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card) (zb : Z ⊆ bfs D V u (j + 1)) :
    let B := bfs D V u (j+1)
    let T := bfs D V u (j+2)
    (∑ z ∈ Z, (r-(T.card+(outN D B z).card))) ≤
      ∑ x ∈ puncture D V u j, (Z \ ball D V x (q-1)).card := by
  classical
  let P := puncture D V u j
  let B := bfs D V u (j+1)
  let T := bfs D V u (j+2)
  apply le_trans _ (transpose D V P Z (q-1)).le
  apply sum_le_sum
  intro z zm
  have zb' := zb zm
  have mem : z ∈ puncture D V u (j+1) := by
    rw [puncture_succ]; exact mem_union_right _ zb'
  have loc (x : ℕ) (h : x ∈ outN D V z) : x ∈ P ∪ B ∪ T := by
    have target := puncture_step free hu time mem h
    rw [puncture_succ,puncture_succ] at target
    exact target
  have pay := row_price (P := P) free (by omega) (deg z (bfs_sub hu _ zb')) (fun x hx => loc x hx)
  change r-(T.card+(outN D B z).card) ≤ (possible D V P z (q-1)).card
  omega

#print axioms row_price
#print axioms transpose
#print axioms terminal_pairs
end LeanCH.BR.ExtL2FarIncidence

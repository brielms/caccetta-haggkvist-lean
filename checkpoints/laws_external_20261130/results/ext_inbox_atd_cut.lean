import checkpoints.laws_external_20261130.results.ext_l2_cut_degree

namespace LeanCH.BR.ExtInboxAtdCut
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ExtL2FarIncidence ExtL2CutDegree ShapeClimbRoot

/-- At every price, the best order-q cut is already attained by a singleton. -/
theorem cut_iff_row {D : CH.Digraph} {V P B : Finset ℕ} {q t f : ℕ}
    (free : QFree D V q) (q1 : 1≤q) (sub : B⊆V) :
    (∃ G⊆B, G.Nonempty ∧ G.card≤q ∧ ∀ z∈G,
       (outN D (B\G) z).card+(possible D V P z t).card≤f) ↔
    ∃ z∈B, (outN D B z).card+(possible D V P z t).card≤f := by
  classical
  constructor
  · rintro ⟨G,gb,live,order,cost⟩
    obtain ⟨z,zg,sink⟩ := exists_sink (free.mono_set (gb.trans sub)) live order
    have eq : outN D B z=outN D (B\G) z := by
      ext x
      simp only [mem_outN,mem_sdiff]
      constructor
      · rintro ⟨xb,edge⟩
        exact ⟨⟨xb,fun xg => sink x xg edge⟩,edge⟩
      · rintro ⟨⟨xb,_⟩,edge⟩
        exact ⟨xb,edge⟩
    exact ⟨z,gb zg,eq ▸ cost z zg⟩
  · rintro ⟨z,zb,cost⟩
    refine ⟨{z},singleton_subset_iff.mpr zb,singleton_nonempty _,by simpa using q1,?_⟩
    intro x xm
    obtain rfl := mem_singleton.mp xm
    have subout : outN D (B\{x}) x⊆outN D B x :=
      fun _ hit => mem_outN.mpr ⟨(mem_sdiff.mp (mem_outN.mp hit).1).1,(mem_outN.mp hit).2⟩
    exact (Nat.add_le_add_right (card_le_card subout) _).trans cost

/-- Optimizing the order-q cut in a BFS shell has the same deficit guarantee as this row. -/
theorem terminal_row {D : CH.Digraph} {V : Finset ℕ} {u q r j f : ℕ}
    (free : QFree D V q) (hu : u∈V) (time : j+2≤q)
    (degree : ∀ z∈V,r≤(outN D V z).card)
    (cheap : ∃ z∈bfs D V u (j+1), (outN D (bfs D V u (j+1)) z).card+
        (possible D V (puncture D V u j) z (q-1)).card≤f) :
    r≤(bfs D V u (j+2)).card+f := by
  obtain ⟨G,gb,ne,order,bill⟩ := (cut_iff_row free (by omega) (bfs_sub hu _)).mpr cheap
  exact terminal_cut free hu time degree gb ne order bill

/-- info: 'LeanCH.BR.ExtInboxAtdCut.cut_iff_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cut_iff_row
/-- info: 'LeanCH.BR.ExtInboxAtdCut.terminal_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms terminal_row
end LeanCH.BR.ExtInboxAtdCut

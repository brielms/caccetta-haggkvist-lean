import checkpoints.direct_capstone.DirectCH.DomPriceLists

/-! # A support split for the sharp bound three

The conditions below are incidences and local integer counts. They make
sense at any order. In the last case the head used to collect the third
unit may depend on a positive inner vertex.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DomPrices
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D]

/-- Every excess must be in R, and any unpaid tail must be in Z. -/
def ListTest (D : V → V → Prop) [DecidableRel D] (ys vs R Z : List V) : Prop :=
  (∀ j, 1 < increments (fun i => D i j) ys → j ∈ R) ∧
  (∀ i, i ∉ Z → increments (D i) vs ≤
    increments (fun j => i ≠ j ∧ ¬D i j ∧ ¬D j i) ys)

instance (ys vs R Z : List V) : Decidable (ListTest D ys vs R Z) := by
  unfold ListTest
  infer_instance

private theorem ListTest.apply {ys vs R Z : List V} (t : ListTest D ys vs R Z)
    {P : Finset V} (num : vs.length = 3) (pos : ∀ i ∈ ys, i ∈ P)
    (cap : ∀ i ∈ R, ForcedSlack D P P i) (absent : ∀ i ∈ Z, i ∉ P) :
    ∃ T S : Finset V, T ⊆ P ∧ P ⊆ S ∧ ∃ y v, Cert D T S (fdnConst 3) y v := by
  refine ⟨P, P, le_rfl, le_rfl, weight ys, weight vs, ?_⟩
  rw [show fdnConst 3 = (vs.length : ℝ) by rw [num]; norm_num [fdnConst]]
  exact list_cert ys vs pos (fun j hj => cap j (t.1 j hj))
    (fun i hi => t.2 i (fun h => absent i h hi))

/-- Either a,b,c,d,e,f,g,h are the exterior labels of an interval
substitution with a detour, or the same finite tests can be supplied
by some other configuration. -/
structure Exterior (D : V → V → Prop) [DecidableRel D] (a b c d e f g h z : V) : Prop where
  parentsA : ∀ i, D i a → i = b ∨ i = c
  parentsB : ∀ i, D i b → i = c ∨ i = d
  parentsC : ∀ i, D i c → i = d ∨ i = e
  parentsD : ∀ i, D i d → i = e ∨ i = f ∨ i = g
  edges : D c b ∧ ¬D c c ∧ D d b ∧ D d c ∧ D e c ∧ ¬D e b ∧
    D b z ∧ D b h ∧ D g z ∧ D g h ∧ ¬ D g a
  lift : ∀ j, D j f → j ≠ a → ∃ k, ListTest D [j,c,e] [k,b,e] [] []
  ce : (∀ i, 1 < increments (fun u => D u i) [a,c,e] → False) ∧
    (∀ i, (D i f → i = a) → increments (D i) [c,e,f] ≤
      increments (fun j => i ≠ j ∧ ¬D i j ∧ ¬D j i) [a,c,e])
  cd : ListTest D [c,d] [d,f,f] [b] [a,e]
  acd : ListTest D [a,c,d] [c,e,f] [b] []
  bde : ListTest D [b,d,e] [a,d,g] [c] [c,f]
  bdf : ListTest D [b,d,f] [a,d,f] [] []
  bdg : ListTest D [b,d,g] [a,d,g] [z,h] [f]

theorem Exterior.cover {a b c d e f g h z : V} (W : Exterior D a b c d e f g h z) :
    Covers D (fdnConst 3) := by
  intro P hit
  obtain ⟨cb, cc, db, dc, ec, eb, bz, bh, gz, gh, ga⟩ := W.edges
  have pred (j) : ∃ i ∈ P, D i j := by
    obtain ⟨i, hi⟩ := hit j
    exact ⟨i, (mem_inter.mp hi).2, mem_inN.mp (mem_inter.mp hi).1⟩
  by_cases cp : c ∈ P
  · by_cases ep : e ∈ P
    · by_cases some : ∃ i ∈ P, D i f ∧ i ≠ a
      · obtain ⟨j, jp, jf, ja⟩ := some
        obtain ⟨_, t⟩ := W.lift j jf ja
        exact t.apply rfl (by simp [jp, cp, ep]) (by simp) (by simp)
      · have one (i) (ip : i ∈ P) (hf : D i f) : i = a :=
          Classical.byContradiction fun h => some ⟨i, ip, hf, h⟩
        obtain ⟨j, jp, jf⟩ := pred f
        have ap : a ∈ P := one j jp jf ▸ jp
        refine ⟨P, P, le_rfl, le_rfl, weight [a,c,e], weight [c,e,f], ?_⟩
        rw [show fdnConst 3 = (([c,e,f] : List V).length : ℝ) by norm_num [fdnConst]]
        exact list_cert _ _ (by simp [ap, cp, ep])
          (fun i hi => (W.ce.1 i hi).elim) (fun i ip => W.ce.2 i (one i ip))
    · have dp : d ∈ P := by
        obtain ⟨i, ip, edge⟩ := pred c
        rcases W.parentsC i edge with rfl | rfl
        · exact ip
        exact (ep ip).elim
      have fb : ForcedSlack D P P b := by
        refine force_of_rows (k := c) ?_ cp cb cc
        intro i edge ip
        rcases W.parentsC i edge with rfl | rfl
        · exact db
        exact (ep ip).elim
      by_cases ap : a ∈ P
      · exact W.acd.apply rfl (by simp [ap, cp, dp]) (by simp [fb]) (by simp)
      exact W.cd.apply rfl (by simp [cp, dp]) (by simp [fb]) (by simp [ap, ep])
  · have bp : b ∈ P := by
      obtain ⟨i, ip, edge⟩ := pred a
      rcases W.parentsA i edge with rfl | rfl
      · exact ip
      exact (cp ip).elim
    have dp : d ∈ P := by
      obtain ⟨i, ip, edge⟩ := pred b
      rcases W.parentsB i edge with rfl | rfl
      · exact (cp ip).elim
      exact ip
    by_cases fp : f ∈ P
    · exact W.bdf.apply rfl (by simp [bp, dp, fp]) (by simp) (by simp)
    by_cases ep : e ∈ P
    · have fc : ForcedSlack D P P c := by
        refine force_of_rows (k := b) ?_ ep ec eb
        intro i edge ip
        rcases W.parentsB i edge with rfl | rfl
        · exact (cp ip).elim
        exact dc
      exact W.bde.apply rfl (by simp [bp, dp, ep]) (by simp [fc]) (by simp [cp, fp])
    have gp : g ∈ P := by
      obtain ⟨i, ip, edge⟩ := pred d
      rcases W.parentsD i edge with rfl | rfl | rfl
      · exact (ep ip).elim
      · exact (fp ip).elim
      exact ip
    have force (j) (bj : D b j) (gj : D g j) : ForcedSlack D P P j := by
      refine force_of_rows (k := a) ?_ gp gj ga
      intro i edge ip
      rcases W.parentsA i edge with rfl | rfl
      · exact bj
      exact (cp ip).elim
    exact W.bdg.apply rfl (by simp [bp, dp, gp]) (by simp [force z bz gz, force h bh gh])
      (by simp [fp])

end
end LeanCH.DirectCapstone.DomPrices

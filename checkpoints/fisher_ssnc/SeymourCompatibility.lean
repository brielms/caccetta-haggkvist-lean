import checkpoints.fisher_ssnc.NashClasses
import checkpoints.shen_extension.TiedDual

/-! Compatibility with the project's earlier weighted second-neighborhood theorem.
The Fisher and Nash modules do not depend on this adapter. -/

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

omit [Nonempty I] in
/-- On a finite host the strict failure set in weight space is open. Adding a
small common positive mass proves the corresponding law for weights with zeros. -/
theorem law_of_positive_weights (A : I → I → Prop) (c : ℝ)
    (good : ∀ w : I → ℝ, (∀ i, 0 < w i) → ∃ u,
      (1+c)*weight w (A u) ≤ weight w (Second A u) + c*weight w (fun z => A z u)) : Law A c := by
  classical
  intro w hw
  by_contra! bad
  let w' (t : ℝ) := fun i => w i + t
  let U := {t : ℝ | ∀ u, weight (w' t) (Second A u) + c*weight (w' t) (fun z => A z u) <
    (1+c)*weight (w' t) (A u)}
  have op : IsOpen U := by
    change IsOpen {t : ℝ | ∀ u, _}
    rw [show {t : ℝ | ∀ u, weight (w' t) (Second A u) + c*weight (w' t) (fun z => A z u) <
      (1+c)*weight (w' t) (A u)} =
      ⋂ u, {t : ℝ | weight (w' t) (Second A u) + c*weight (w' t) (fun z => A z u) <
        (1+c)*weight (w' t) (A u)} by ext; simp]
    apply isOpen_iInter_of_finite
    intro u
    apply isOpen_lt <;> unfold weight w' <;> fun_prop
  have zero : (0 : ℝ) ∈ U := by simpa [U,w'] using bad
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp op 0 zero
  have ht : 0 < ε/2 := half_pos hε
  have inside : ε/2 ∈ U := ball (by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht] using half_lt_self hε)
  obtain ⟨u,ok⟩ := good (w' (ε/2)) (fun i => add_pos_of_nonneg_of_pos (hw i) ht)
  exact (not_lt_of_ge ok) (inside u)

/-- Apply the existing positive-real-weight theorem, then extend to the closed
orthant. This also covers arbitrary locally out-tournament digraphs with triangles. -/
theorem weighted_seymour_from_project {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i) :
    Law A 0 := by
  classical
  apply law_of_positive_weights
  intro w hw
  obtain ⟨u,hu⟩ := LeanCH.BR.TwoSeymour.weighted_good_real A
    (OAI.SeymourSecondNeighborhood.IsOriented.of_asymmetric (fun {i j} => ori i j)) w hw
  have first : OAI.SeymourSecondNeighborhood.firstNeighbors A u = univ.filter (A u) := by
    ext z; simp
  have second : OAI.SeymourSecondNeighborhood.secondNeighbors A u = univ.filter (Second A u) := by
    ext z
    simp [Second,ne_comm]
  rw [first,second] at hu
  refine ⟨u,?_⟩
  simpa [sum_filter,weight,bit,mul_ite] using hu

omit [Nonempty I] in
/-- For C_Sey the supported value bound holds on every triangle-free oriented
graph, with no saturation or independence-number hypothesis. -/
theorem sey_equalized_triangle_free {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ}
    (eq : Equalized (seyLoad A) p v) : v ≤ 1 := by
  apply value_le_of_principal (M := seyGain A) _ hp (fun i hi => (sey_gain_load ori hp i).trans (eq i hi))
  apply principal_of_subtype
  intro S hn
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let B := fun i j : S => A i j
  obtain ⟨d,hd,good⟩ := (law_iff_dual B 0).mp (weighted_seymour_from_project (fun i j => ori i j))
  refine ⟨d,hd,fun z => ?_⟩
  have g := good z
  rw [col_entry] at g
  have more : weight d (fun i => Second B i z) ≤ weight d (fun i : S => Missing A i z) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hd.1 i)
    by_cases s : Second B i z
    · obtain ⟨j,ij,jz⟩ := s.2.2
      have miss : Missing A i z := ⟨fun e => s.1 (Subtype.ext e),s.2.1,tri i j z ij jz⟩
      simp [bit,s,miss]
    · by_cases m : Missing A i z <;> simp [bit,s,m]
  change (∑ i : S, d i * (bit (B i z) - bit (Missing A i z))) ≤ 0
  simp only [mul_sub,sum_sub_distrib]
  unfold weight at g more
  linarith only [g,more]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.law_of_positive_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_positive_weights

/-- info: 'LeanCH.Fisher.weighted_seymour_from_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.weighted_seymour_from_project

/-- info: 'LeanCH.Fisher.sey_equalized_triangle_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.sey_equalized_triangle_free

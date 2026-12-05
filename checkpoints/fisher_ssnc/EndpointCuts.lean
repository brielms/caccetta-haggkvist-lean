import checkpoints.fisher_ssnc.GrowthBalls

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Pointwise CH on the proper induced hosts, evaluated at the restriction of w. -/
def ProperEndpointRows (A : V → V → Prop) (c : ℝ) (w : V → ℝ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ u ∈ S,
    w u + c*mass w (S.filter (A u)) ≤ mass w S

/-- The ordinary endpoint certificates on induced children supply the row
hypothesis for any nonnegative ambient weights, including weights with zeros. -/
theorem proper_rows_of_columns {A : V → V → Prop} {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {c : ℝ}
    (child : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ z : S, p z + c*weight p (fun i : S => A i z) ≤ 1) : ProperEndpointRows A c w := by
  classical
  intro S ne small
  let : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  obtain ⟨p,hp,cols⟩ := child S ne small
  let v (i : S) := w i
  let r (i : S) := v i + c*weight v (fun j : S => A i j)
  obtain ⟨u,_,minim⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  have avg := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (minim i (Finset.mem_univ _)) (hp.1 i))
  rw [← Finset.sum_mul,hp.2,one_mul] at avg
  have paid := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (cols i) (hw i))
  have tr := payoff_transpose (fun i j : S => bit (A i j)) v p
  simp only [payoff,row,col,mul_comm (bit _) _] at tr
  change (∑ i,p i*weight v (fun j : S => A i j)) = ∑ i,v i*weight p (fun j : S => A j i) at tr
  have swap (a b : ℝ) : a*(c*b) = c*(a*b) := by ring
  change (∑ i,v i*(p i+c*weight p (fun j : S => A j i))) ≤ ∑ i,v i*1 at paid
  simp only [r,mul_add,swap,mul_one,Finset.sum_add_distrib,← Finset.mul_sum] at paid avg
  have comm : (∑ i,p i*v i) = ∑ i,v i*p i := Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  have upper : v u + c*weight v (fun j : S => A u j) ≤ ∑ i, v i := by
    rw [tr,comm] at avg
    linarith only [avg,paid]
  have transport : weight v (fun j : S => A u j) = mass w (S.filter (A u)) := by
    simp [weight,mass,v,bit,Finset.sum_filter,mul_ite]
    exact Finset.sum_attach S (fun i => if A u i then w i else 0)
  rw [transport] at upper
  exact ⟨u,u.2,by simpa only [v,mass,Finset.sum_coe_sort] using upper⟩

/-- Every proper set in a minimal outgoing equalizer has an external boundary
whose mass pays for the entire gap between its mass and one. -/
theorem endpoint_external_boundary {A : V → V → Prop} {w : V → ℝ} {c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hc : 0 ≤ c) (eq : ∀ i, w i + c * weight w (A i) = 1)
    (proper : ProperEndpointRows A c w) (S : Finset V) (hne : S.Nonempty) (sub : S ≠ Finset.univ) :
    1 ≤ mass w S + c*mass w (image A S \ S) := by
  obtain ⟨u,hu,small⟩ := proper S hne sub
  let D := S.filter (A u)
  let E := image A S \ S
  have dis : Disjoint D E := Finset.disjoint_left.mpr
    (fun _ hd he => (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mp hd).1)
  have cover : Finset.univ.filter (A u) ⊆ D ∪ E := by
    intro j hj
    have arc := (Finset.mem_filter.mp hj).2
    by_cases js : j ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨js,arc⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem_image.mpr ⟨u,hu,arc⟩,js⟩)
  have bound := mass_mono hw cover
  rw [← mass_weight,show mass w (D∪E) = mass w D + mass w E from Finset.sum_union dis] at bound
  change w u+c*mass w D ≤ mass w S at small
  change 1 ≤ mass w S+c*mass w E
  linarith only [small,eq u,mul_le_mul_of_nonneg_left bound hc]

/-- The zero-back-edge cut puts the entire external boundary of N⁺(u)
among the missing neighbors. This gives a simultaneous bound at every vertex. -/
theorem endpoint_missing_cut {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (eq : ∀ i, w i + 3 * weight w (A i) = 1)
    (proper : ProperEndpointRows A 3 w) (u : V) (out : ∃ v, A u v) :
    2+w u ≤ 9*weight w (fun j => Missing A j u) := by
  let S := image A {u}
  have mem {z} : z ∈ S ↔ A u z := by simp [S]
  have exclude : u ∉ S := fun h => ori u u (mem.mp h) (mem.mp h)
  have ne : S.Nonempty := out.elim (fun z hz => ⟨z,mem.mpr hz⟩)
  have cut := endpoint_external_boundary hw (by norm_num) eq proper S ne
    (fun h => exclude (h ▸ Finset.mem_univ u))
  have sub : image A S \ S ⊆ Finset.univ.filter (fun j => Missing A j u) := by
    intro j hj
    obtain ⟨hit,miss⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨z,hz,zj⟩ := mem_image.mp hit
    have uz := mem.mp hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ju => ori u z uz (ju ▸ zj),
      tri u z j uz zj,fun uj => miss (mem.mpr uj)⟩
  have first : mass w S = weight w (A u) := by
    rw [mass_weight]; congr 1; ext z; simp [S]
  rw [first] at cut
  have b := mass_mono hw sub
  rw [← mass_weight] at b
  linarith only [cut,b,eq u]

/-- A quadratic necessary condition for a triangle-free positive endpoint
equalizer on a host with feasible proper subgames. -/
theorem endpoint_cut_moment {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (eq : ∀ i, w i + 3 * weight w (A i) = 1)
    (proper : ProperEndpointRows A 3 w) (out : ∀ u, ∃ v, A u v) :
    8*(∑ i,w i) + 4*(∑ i,w i^2) ≤ 9*(∑ i,w i)^2 := by
  let s := ∑ i,w i
  have bound i : w i*(2+w i) ≤
      9*(w i*s-w i*weight w (A i)-w i*weight w (fun j => A j i)-w i^2) := by
    have cut := endpoint_missing_cut ori tri hw eq proper i (out i)
    have part := missing_weight ori w i
    change _ = s at part
    nlinarith only [mul_le_mul_of_nonneg_left cut (hw i),congrArg (w i * ·) part]
  have moment i : w i^2+3*(w i*weight w (A i))=w i := by
    nlinarith only [congrArg (w i * ·) (eq i)]
  have transpose := payoff_transpose (fun i j => bit (A i j)) w w
  simp only [payoff,row,col,mul_comm (bit _) _] at transpose
  change (∑ i,w i*weight w (A i)) = ∑ i,w i*weight w (fun j => A j i) at transpose
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => moment i)
  simp only [mul_add, ← sq, Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul] at b m
  dsimp only [s] at b
  nlinarith only [b,m,transpose]

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.proper_rows_of_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.proper_rows_of_columns

/-- info: 'LeanCH.Fisher.Growth.endpoint_external_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_external_boundary

/-- info: 'LeanCH.Fisher.Growth.endpoint_missing_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_missing_cut

/-- info: 'LeanCH.Fisher.Growth.endpoint_cut_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_cut_moment

import checkpoints.fisher_ssnc.EndpointCuts

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single vertex selected by the child's endpoint bound pays the external
mass. The same vertex and its exact surplus are retained. -/
theorem endpoint_escape_vertex {A : V → V → Prop} {w r : V → ℝ} {c : ℝ}
    (eq : ∀ i, w i + c*weight w (A i) = 1+r i) (proper : ProperEndpointRows A c w)
    (S : Finset V) (ne : S.Nonempty) (small : S ≠ Finset.univ) :
    ∃ v ∈ S, w v + c*mass w (S.filter (A v)) ≤ mass w S ∧
      1+r v ≤ mass w S + c*mass w ((Finset.univ.filter (A v)) \ S) := by
  obtain ⟨v,hv,h⟩ := proper S ne small
  have split : (Finset.univ.filter (A v)) \ S =
      (Finset.univ.filter (A v)) \ (S.filter (A v)) := by
    ext z
    simp
    tauto
  have sub : S.filter (A v) ⊆ Finset.univ.filter (A v) := fun z hz =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
  refine ⟨v,hv,h,?_⟩
  rw [split,mass_diff w sub,← mass_weight]
  linarith only [eq v,h]

/-- In a triangle-free host the escaping neighbor has an explicit overlap bound,
and its entire external contribution is supported on missing neighbors of u. -/
theorem endpoint_neighbor_escape {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ}
    (hw : ∀ j, 0 ≤ w j) (eq : ∀ j, w j+3*weight w (A j)=1+r j)
    (proper : ProperEndpointRows A 3 w) (u : V) (out : ∃ v, A u v) :
    ∃ v, A u v ∧
      9*weight w (fun j => A u j ∧ A v j) + w u + 3*w v ≤ 1+r u ∧
      2+w u-r u+3*r v ≤ 9*weight w (fun j => A v j ∧ ¬ A u j) ∧
      weight w (fun j => A v j ∧ ¬ A u j) ≤ weight w (fun j => Missing A j u) := by
  let S := Finset.univ.filter (A u)
  have mem {j} : j ∈ S ↔ A u j := by simp [S]
  have ne : S.Nonempty := out.elim (fun v h => ⟨v,mem.mpr h⟩)
  have small : S ≠ Finset.univ := fun h =>
    have a := mem.mp (h ▸ Finset.mem_univ u); ori u u a a
  obtain ⟨v,hv,inside,outside⟩ := endpoint_escape_vertex eq proper S ne small
  have extMass : mass w ((Finset.univ.filter (A v)) \ S) = weight w (fun j => A v j ∧ ¬ A u j) := by
    rw [mass_weight]; congr 1; ext j; simp [S]
  have intMass : mass w (S.filter (A v)) = weight w (fun j => A u j ∧ A v j) := by
    rw [mass_weight]; congr 1; ext j; simp [S]
  have first : mass w S = weight w (A u) := (mass_weight ..).symm
  rw [extMass,first] at outside
  rw [intMass,first] at inside
  refine ⟨v,mem.mp hv,by linarith only [inside,eq u],by linarith only [outside,eq u],?_⟩
  apply Finset.sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (hw j)
  by_cases h : A v j ∧ ¬ A u j
  · have m : Missing A j u :=
      ⟨fun e => ori u v (mem.mp hv) (e ▸ h.1),tri u v j (mem.mp hv) h.1,h.2⟩
    simp [bit,h,m]
  · simp [bit,h]
    positivity

/-- The missing-neighbor inequality holds at every vertex, including every
in-neighbor of a vertex where the load exceeds one. -/
theorem endpoint_surplus_missing {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (eq : ∀ j, w j+3*weight w (A j)=1+r j)
    (proper : ProperEndpointRows A 3 w) (u : V) (out : ∃ v, A u v) :
    2+w u-r u ≤ 9*weight w (fun j => Missing A j u) := by
  obtain ⟨v,_,_,escape,pay⟩ := endpoint_neighbor_escape ori tri hw eq proper u out
  linarith only [hr v,escape,pay]

/-- The localized quadratic cut for an arbitrary nonnegative surplus vector. -/
theorem endpoint_surplus_moment {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (eq : ∀ j, w j+3*weight w (A j)=1+r j)
    (proper : ProperEndpointRows A 3 w) (out : ∀ u, ∃ v, A u v) :
    8*(∑ i,w i) + 4*(∑ i,w i^2) + 5*(∑ i,w i*r i) ≤ 9*(∑ i,w i)^2 := by
  let s := ∑ i,w i
  have bound i : w i*(2+w i-r i) ≤
      9*(w i*s-w i*weight w (A i)-w i*weight w (fun j => A j i)-w i^2) := by
    have cut := endpoint_surplus_missing ori tri hw hr eq proper i (out i)
    have part := missing_weight ori w i
    change _ = s at part
    nlinarith only [mul_le_mul_of_nonneg_left cut (hw i),congrArg (w i * ·) part]
  have moment i : w i^2+3*(w i*weight w (A i))=w i + w i*r i := by
    nlinarith only [congrArg (w i * ·) (eq i)]
  have transpose := payoff_transpose (fun i j => bit (A i j)) w w
  simp only [payoff,row,col,mul_comm (bit _) _] at transpose
  change (∑ i,w i*weight w (A i)) = ∑ i,w i*weight w (fun j => A j i) at transpose
  have b := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  have m := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => moment i)
  simp only [mul_sub,mul_add, ← sq, Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,
    ← Finset.sum_mul] at b m
  dsimp only [s] at b
  nlinarith only [b,m,transpose]

/-- The actual first two positive layers form a proper child. All outgoing
heads from that child avoid the root, so the selected payment is in layer three. -/
theorem endpoint_third_layer {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ}
    (eq : ∀ j, w j+3*weight w (A j)=1+r j) (proper : ProperEndpointRows A 3 w)
    (u : V) (out : ∃ v, A u v) :
    let S := ball A 1 (image A {u})
    u ∉ S ∧ u ∉ image A S ∧ ∃ v ∈ S,
      1+r v ≤ mass w S + 3*mass w ((Finset.univ.filter (A v)) \ S) := by
  let S := ball A 1 (image A {u})
  have mem {z} : z ∈ S ↔ A u z ∨ ∃ v, A u v ∧ A v z := by
    simp [S,ball,mem_image]
  have root : u ∉ S := fun h => (mem.mp h).elim (fun a => ori u u a a)
    (fun ⟨v,uv,vu⟩ => ori u v uv vu)
  have miss : u ∉ image A S := by
    intro h
    obtain ⟨z,hz,zu⟩ := mem_image.mp h
    exact (mem.mp hz).elim (fun uz => ori u z uz zu)
      (fun ⟨v,uv,vz⟩ => tri u v z uv vz zu)
  have ne : S.Nonempty := out.elim (fun v uv => ⟨v,mem.mpr (Or.inl uv)⟩)
  obtain ⟨v,hv,_,cut⟩ := endpoint_escape_vertex eq proper S ne (fun h => root (h ▸ Finset.mem_univ u))
  exact ⟨root,miss,v,hv,cut⟩

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.endpoint_escape_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_escape_vertex

/-- info: 'LeanCH.Fisher.Growth.endpoint_neighbor_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_neighbor_escape

/-- info: 'LeanCH.Fisher.Growth.endpoint_surplus_missing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_surplus_missing

/-- info: 'LeanCH.Fisher.Growth.endpoint_surplus_moment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_surplus_moment

/-- info: 'LeanCH.Fisher.Growth.endpoint_third_layer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_third_layer

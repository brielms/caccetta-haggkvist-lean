import checkpoints.fisher_ssnc.EndpointCuts

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A single vertex selected by the child's endpoint bound pays the external
mass. The same vertex and its exact surplus are retained. -/
theorem endpoint_escape_vertex {A : V → V → Prop} {w r : V → ℝ} {c : ℝ}
    (eq : ∀ i, w i + c * weight w (A i) = 1 + r i) (proper : ProperEndpointRows A c w)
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
    (hw : ∀ j, 0 ≤ w j) (eq : ∀ j, w j + 3 * weight w (A j) = 1 + r j)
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
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (eq : ∀ j, w j + 3 * weight w (A j) = 1 + r j)
    (proper : ProperEndpointRows A 3 w) (u : V) (out : ∃ v, A u v) :
    2+w u-r u ≤ 9*weight w (fun j => Missing A j u) := by
  obtain ⟨v,_,_,escape,pay⟩ := endpoint_neighbor_escape ori tri hw eq proper u out
  linarith only [hr v,escape,pay]

/-- The localized quadratic cut for an arbitrary nonnegative surplus vector. -/
theorem endpoint_surplus_moment {A : V → V → Prop} (ori : ∀ u v, A u v → ¬ A v u)
    (tri : ∀ u v z, A u v → A v z → ¬ A z u) {w r : V → ℝ}
    (hw : ∀ j, 0 ≤ w j) (hr : ∀ j, 0 ≤ r j) (eq : ∀ j, w j + 3 * weight w (A j) = 1 + r j)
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
    (eq : ∀ j, w j + 3 * weight w (A j) = 1 + r j) (proper : ProperEndpointRows A 3 w)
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

/-- A child supplies a single probability distribution that pays the external
boundary for every marked row simultaneously. The surplus and the individual
external neighborhoods remain inside the same average. -/
theorem endpoint_shared_child {I : Type*} {A : V → V → Prop} {c : ℝ}
    (S : Finset V) (child : ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ v : S, p v+c*weight p (fun j : S => A j v) ≤ 1)
    {W : I → V → ℝ} {b : I → ℝ} {r : I → V → ℝ} (nn : ∀ i j,0 ≤ W i j)
    (load : ∀ i v,W i v+c*weight (W i) (A v) = b i+r i v) :
    ∃ p : S → ℝ, p ∈ simplex ∧
      ∀ i, b i + ∑ v : S,p v*r i v ≤
        mass (W i) S + c*∑ v : S,p v*mass (W i) ((Finset.univ.filter (A v)) \ S) := by
  obtain ⟨p,hp,cols⟩ := child
  refine ⟨p,hp,fun i => ?_⟩
  let w (v : S) := W i v
  let extMass (v : S) := mass (W i) ((Finset.univ.filter (A v)) \ S)
  have first (v : S) : weight w (fun j : S => A v j) = mass (W i) (S.filter (A v)) := by
    simp [weight,mass,w,bit,Finset.sum_filter,mul_ite]
    exact Finset.sum_attach S (fun j => if A v j then W i j else 0)
  have split (v : S) : weight (W i) (A v) = weight w (fun j : S => A v j)+extMass v := by
    have sub : S.filter (A v) ⊆ Finset.univ.filter (A v) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
    have diff : (Finset.univ.filter (A v)) \ S =
        (Finset.univ.filter (A v)) \ (S.filter (A v)) := by ext j; simp; tauto
    dsimp only [extMass]
    rw [first,diff,mass_diff _ sub,← mass_weight]
    ring
  have trans := payoff_transpose (fun u v : S => bit (A u v)) w p
  simp only [payoff,row,col,mul_comm (bit _) _] at trans
  change (∑ v,p v*weight w (fun j : S => A v j)) = ∑ v,w v*weight p (fun j : S => A j v) at trans
  have paid := Finset.sum_le_sum (s := Finset.univ) (fun v _ => mul_le_mul_of_nonneg_left (cols v) (nn i v))
  change (∑ v,w v*(p v+c*weight p (fun j : S => A j v))) ≤ ∑ v,w v*1 at paid
  have eq v : w v+c*(weight w (fun j : S => A v j)+extMass v) = b i+r i v := by
    rw [← split]; exact load i v
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => congrArg (p v * ·) (eq v))
  have pull (a z : ℝ) : a*(c*z)=c*(a*z) := by ring
  simp only [mul_add,pull,mul_one,Finset.sum_add_distrib,← Finset.mul_sum] at paid total
  have norm : (∑ v,p v*b i) = b i := by rw [← Finset.sum_mul,hp.2,one_mul]
  have massS : (∑ v : S,w v) = mass (W i) S := Finset.sum_coe_sort S _
  have comm : (∑ v,p v*w v) = ∑ v,w v*p v := Finset.sum_congr rfl (fun _ _ => mul_comm ..)
  rw [norm,comm,trans] at total
  rw [massS] at paid
  change _ ≤ _ + c*∑ v,p v*extMass v
  linarith only [paid,total]

/-- A fixed distribution on the heads of u preserves the surplus term in the
missing-neighbor cut simultaneously for all marked rows. -/
theorem endpoint_shared_neighbor {I : Type*} {A : V → V → Prop}
    (ori : ∀ u v, A u v → ¬ A v u) (tri : ∀ u v z, A u v → A v z → ¬ A z u)
    (u : V) {W : I → V → ℝ} {b : I → ℝ} {r : I → V → ℝ}
    (nn : ∀ i j, 0 ≤ W i j) (load : ∀ i v, W i v + 3 * weight (W i) (A v) = b i + r i v) :
    let S := Finset.univ.filter (A u)
    (∃ p : S → ℝ, p ∈ simplex ∧ ∀ v : S,p v+3*weight p (fun j : S => A j v) ≤ 1) →
    ∃ p : S → ℝ, p ∈ simplex ∧ ∀ i,
      2*b i+W i u-r i u+3*∑ v : S,p v*r i v ≤ 9*weight (W i) (fun j => Missing A j u) := by
  let S := Finset.univ.filter (A u)
  change (∃ p : S → ℝ, _) → _
  intro child
  obtain ⟨p,hp,escape⟩ := endpoint_shared_child S child nn load
  refine ⟨p,hp,fun i => ?_⟩
  have bound (v : S) : mass (W i) ((Finset.univ.filter (A v)) \ S) ≤
      weight (W i) (fun j => Missing A j u) := by
    rw [mass_weight]
    apply mass_mono (nn i)
    intro j hj
    obtain ⟨hit,outside⟩ := Finset.mem_sdiff.mp hj
    have uv := (Finset.mem_filter.mp v.2).2
    have vj := (Finset.mem_filter.mp hit).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun eq => ori u v uv (eq ▸ vj),
      tri u v j uv vj,fun uj => outside (Finset.mem_filter.mpr ⟨Finset.mem_univ _,uj⟩)⟩
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun v _ => mul_le_mul_of_nonneg_left (bound v) (hp.1 v))
  rw [← Finset.sum_mul,hp.2,one_mul] at upper
  have e := escape i
  rw [show mass (W i) S = weight (W i) (A u) from (mass_weight ..).symm] at e
  linarith only [e,upper,load i u]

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

/-- info: 'LeanCH.Fisher.Growth.endpoint_shared_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_shared_child

/-- info: 'LeanCH.Fisher.Growth.endpoint_shared_neighbor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.endpoint_shared_neighbor

import checkpoints.fisher_ssnc.GrowthDeletion
import checkpoints.fisher_ssnc.GrowthRecurrence

/-! Weighted generalized Seymour at every certified shell ratio. The graph
power is used only on the arc-minimal subgraph, with the original weights. -/

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem positive_ball {A : V → V → Prop} {n q : ℕ} (free : ShortFree A q)
    (hn : n < q) (v : V) :
    ball A (n+1) {v} \ {v} = ball A n (image A {v}) := by
  rw [ball_split]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  by_cases eq : x = v
  · subst x
    exact iff_of_false (fun h => h.2 rfl) (free v n hn)
  · simp [eq]

private theorem boundary_step (A : V → V → Prop) (S : Finset V) (k : ℕ) :
    image A (ball A k S) \ ball A k S = ball A (k+1) S \ ball A k S := by
  ext x
  simp only [ball, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Weighted positive-ball growth on a graph with no closed walk of length
at most q. The certificate is an exact polynomial inequality in d. -/
theorem generalized_seymour_of_certificate [Nonempty V] {A : V → V → Prop} {q L m : ℕ}
    {R d : ℝ} (free : ShortFree A q) (hm : 0 < m) (powBound : 2 * m ≤ q) (Lq : L ≤ q)
    (window : 2 * m ≤ L + 1) (hd : 1 < d) (scale : (d - 1) * R = d)
    (cert : ShellCertificate m L d) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u, R * mass w (image A {u}) ≤ mass w (ball A L {u} \ {u}) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show L ≠ 0 by omega)
  by_contra! bad
  have initial : Fails A n R w := by
    intro u
    simpa only [positive_ball free (show n < q by omega)] using bad u
  obtain ⟨B,sub,allBad,least⟩ := minimal_subgraph initial
  have freeB := free.mono sub
  obtain ⟨v, doubled⟩ := power_seymour freeB powBound w hw
  let F k := mass w (ball B k {v})
  have mono : Monotone F := fun i j h => mass_mono hw (ball_time B h {v})
  have radius (k j : ℕ) :
      mass w (ball B (k+j) {v} \ ball B k {v}) = F (k+j)-F k :=
    mass_diff w (ball_time B (by omega) _)
  have unit : mass w (image B {v}) = F 1-F 0 := by
    rw [← radius 0 1]
    exact congrArg (mass w) (positive_ball freeB (show 0 < q by omega) v).symm
  have first := allBad v
  rw [← positive_ball freeB (show n < q by omega), unit] at first
  have first' : F (n+1) - F 0 < R*(F 1-F 0) := by
    rw [mass_diff w (start_mem B (n+1) {v})] at first
    exact first
  apply shell_contradiction hm window hd scale cert F mono first' _ doubled
  intro k
  have h := ball_budget hw allBad least (ball B k {v})
  rw [← ball_add, boundary_step, radius, mass_diff w (ball_step B k {v})] at h
  exact h

private theorem image_ball (A : V → V → Prop) (n : ℕ) (S : Finset V) :
    image A (ball A n S) = ball A n (image A S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change image A (ball A n S ∪ image A (ball A n S)) = _
    rw [image_union, ih]
    rfl

/-- A pointwise weighted ball bound implies a single density bounding all
columns of I + R A + Aᵀ when L is strictly smaller than the girth cutoff. -/
theorem matrix_of_ball [Nonempty V] {A : V → V → Prop} {q L : ℕ} {R : ℝ}
    (free : ShortFree A q) (short : L < q)
    (growth : ∀ w : V → ℝ, (∀ i, 0 ≤ w i) →
      ∃ u, R * mass w (image A {u}) ≤ mass w (ball A L {u} \ {u})) :
    ∃ p ∈ simplex, ∀ z, p z + R*weight p (fun i => A i z) + weight p (A z) ≤ 1 := by
  classical
  let M (i j : V) := 1 - (bit (i = j) + R * bit (A i j) + bit (A j i))
  have rowBound (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ u, 0 ≤ row M w u := by
    obtain ⟨u, h⟩ := growth w hw
    let incoming := Finset.univ.filter (fun i => A i u)
    have dis : Disjoint (ball A L {u}) incoming := by
      apply Finset.disjoint_left.mpr
      intro x hx hxu
      apply free u L short
      rw [← image_ball]
      exact mem_image.mpr ⟨x,hx,(Finset.mem_filter.mp hxu).2⟩
    have total := mass_mono hw (Finset.subset_univ (ball A L {u} ∪ incoming))
    rw [show mass w (ball A L {u} ∪ incoming) = mass w (ball A L {u}) + mass w incoming
      from Finset.sum_union dis] at total
    rw [mass_diff w (start_mem A L {u})] at h
    have outgoing : mass w (image A {u}) = weight w (A u) := by
      rw [mass_weight]
      congr 1
      ext x
      simp
    rw [outgoing] at h
    have bound : w u + R*weight w (A u) + weight w (fun i => A i u) ≤ ∑ i, w i := by
      rw [mass_weight w (fun i => A i u)]
      change w u + R*weight w (A u) + mass w incoming ≤ mass w Finset.univ
      rw [show mass w {u} = w u by simp [mass]] at h
      linarith only [h, total]
    refine ⟨u, ?_⟩
    unfold row M
    simp only [sub_mul, add_mul, one_mul, mul_assoc, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    have diag : (∑ j, bit (u = j) * w j) = w u := by simp [bit, ite_mul]
    rw [diag]
    simpa only [weight, mul_comm (bit _) _, sub_nonneg] using bound
  obtain ⟨p,hp,cols⟩ := (pointwise_iff_dual M).mp rowBound
  refine ⟨p,hp,fun z => ?_⟩
  have hz := cols z
  unfold col M at hz
  simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2] at hz
  have diag : (∑ i, p i * bit (i=z)) = p z := by simp [bit, mul_ite]
  rw [diag] at hz
  have factor : (∑ i, p i * (R*bit (A i z))) = R*weight p (fun i => A i z) := by
    simp only [weight, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [factor] at hz
  exact sub_nonneg.mp hz

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.generalized_seymour_of_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.generalized_seymour_of_certificate

/-- info: 'LeanCH.Fisher.Growth.matrix_of_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.matrix_of_ball

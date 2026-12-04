import checkpoints.fisher_ssnc.Nash

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- Every nonempty principal submatrix has a probability certificate with
nonpositive columns, represented on the ambient vertex set. -/
def PrincipalCertificates (M : I → I → ℝ) : Prop :=
  ∀ S : Finset I, S.Nonempty → ∃ d ∈ simplex, (∀ i, i ∉ S → d i = 0) ∧ ∀ j ∈ S, col M d j ≤ 0

/-- Subtract a positive multiple of a principal certificate until one occupied
coordinate vanishes. Strict column violations survive on the smaller support. -/
theorem supported_small_column {M : I → I → ℝ} (hered : PrincipalCertificates M)
    {p : I → ℝ} (hp : p ∈ simplex) : ∃ j, 0 < p j ∧ col M p j ≤ 0 := by
  classical
  have descend (S : Finset I) : S.Nonempty → ∀ b : I → ℝ, (∀ i, 0 ≤ b i) →
      (∀ i, i ∈ S ↔ 0 < b i) → (∀ j ∈ S, 0 < col M b j) → False := by
    refine Finset.strongInductionOn S ?_
    intro S ih hS b hb supp bad
    obtain ⟨d,hd,zero,good⟩ := hered S hS
    let T := S.filter (fun i => 0 < d i)
    have pos : T.Nonempty := by
      by_contra h
      have dz (i : I) : d i = 0 := by
        by_cases hi : i ∈ S
        · apply le_antisymm _ (hd.1 i)
          exact le_of_not_gt (fun e => h ⟨i,mem_filter.mpr ⟨hi,e⟩⟩)
        · exact zero i hi
      have := hd.2
      simp [dz] at this
    obtain ⟨a,ha,least⟩ := exists_min_image T (fun i => b i / d i) pos
    obtain ⟨haS,da⟩ := mem_filter.mp ha
    let t := b a / d a
    have ht : 0 ≤ t := div_nonneg (hb a) da.le
    let r := fun i => b i - t * d i
    have nn (i : I) : 0 ≤ r i := by
      by_cases hi : 0 < d i
      · have hiS : i ∈ S := by by_contra h; exact (ne_of_gt hi) (zero i h)
        exact sub_nonneg.mpr ((le_div_iff₀ hi).mp (least i (mem_filter.mpr ⟨hiS,hi⟩)))
      · have hi0 := le_antisymm (le_of_not_gt hi) (hd.1 i)
        simpa [r,hi0] using hb i
    have ra : r a = 0 := by simp [r,t,div_mul_cancel₀ _ (ne_of_gt da)]
    have out (i : I) (hi : i ∉ S) : r i = 0 := by
      have bi := le_antisymm (le_of_not_gt (fun h => hi ((supp i).mpr h))) (hb i)
      simp [r,bi,zero i hi]
    have improved (j : I) (hj : j ∈ S) : 0 < col M r j := by
      have he : col M r j = col M b j - t * col M d j := by
        simp only [col,r,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
      rw [he]
      exact lt_of_lt_of_le (bad j hj) (by linarith only [mul_nonpos_of_nonneg_of_nonpos ht (good j hj)])
    let U := S.filter (fun i => 0 < r i)
    have us : U ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _,fun eq =>
      (lt_irrefl (0:ℝ)) (ra ▸ (mem_filter.mp (eq.symm ▸ haS : a ∈ U)).2)⟩
    have su (i : I) : i ∈ U ↔ 0 < r i := by
      constructor
      · intro h; exact (mem_filter.mp h).2
      · intro h
        exact mem_filter.mpr ⟨by by_contra hi; exact (ne_of_gt h) (out i hi), h⟩
    have un : U.Nonempty := by
      by_contra h
      have rz (i : I) : r i = 0 :=
        le_antisymm (le_of_not_gt (fun e => h ⟨i,(su i).mpr e⟩)) (nn i)
      have hpos := improved a haS
      simp [col,rz] at hpos
    exact ih U us un r nn su (fun j hj => improved j ((filter_subset _ _) hj))
  by_contra! h
  let S := univ.filter (fun i => 0 < p i)
  have su (i : I) : i ∈ S ↔ 0 < p i := by simp [S]
  have pos : S.Nonempty := by
    by_contra hn
    have hz (i : I) : p i = 0 :=
      le_antisymm (le_of_not_gt (fun e => hn ⟨i,(su i).mpr e⟩)) (hp.1 i)
    have norm := hp.2
    simp [hz] at norm
  exact descend S pos p hp.1 su (fun j hj => h j ((su j).mp hj))

/-- Certificates on subtype principal matrices can be extended by zero. -/
theorem principal_of_subtype (M : I → I → ℝ)
    (h : ∀ S : Finset I, S.Nonempty → ∃ d : S → ℝ, d ∈ simplex ∧
      ∀ z : S, col (fun u v : S => M u v) d z ≤ 0) : PrincipalCertificates M := by
  intro S hS
  obtain ⟨d,hd,good⟩ := h S hS
  let f : S → I := Subtype.val
  refine ⟨pushWeight f d,pushWeight_mem_simplex f hd,fun i hi => ?_,fun z hz => ?_⟩
  · unfold pushWeight
    apply sum_eq_zero
    intro u _
    have ne : f u ≠ i := fun eq => hi (eq ▸ u.2)
    simp [ne]
  · change (∑ u, pushWeight f d u * M u z) ≤ 0
    calc
      _ = ∑ u : S, d u * M (f u) z := by
        simp only [pushWeight,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro u _
        simp [ite_mul]
      _ ≤ 0 := good ⟨z,hz⟩

/-- A support equalizer of a closed cost has value at most one as soon as
the cost minus the all-ones matrix has principal column certificates. -/
theorem value_le_of_principal {M : I → I → ℝ} (hered : PrincipalCertificates M)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ}
    (eq : ∀ i, 0 < p i → 1 + col M p i = v) : v ≤ 1 := by
  obtain ⟨i,hi,small⟩ := supported_small_column hered hp
  linarith only [small,eq i hi]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.supported_small_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.supported_small_column

/-- info: 'LeanCH.Fisher.principal_of_subtype' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.principal_of_subtype

/-- info: 'LeanCH.Fisher.value_le_of_principal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.value_le_of_principal

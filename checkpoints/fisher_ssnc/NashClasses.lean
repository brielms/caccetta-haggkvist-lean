import checkpoints.fisher_ssnc.PrincipalNash

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

def seyGain (A : I → I → Prop) (u z : I) : ℝ := bit (A u z) - bit (Missing A u z)
def qGain (q : ℕ) (A : I → I → Prop) (u z : I) : ℝ :=
  bit (u = z) + q * bit (A u z) - 1

theorem sey_gain_load {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    {p : I → ℝ} (hp : p ∈ simplex) (z : I) : 1 + col (seyGain A) p z = seyLoad A p z := by
  have h := missing_weight ori p z
  rw [hp.2] at h
  simp only [seyGain,col,mul_sub,sum_sub_distrib]
  change 1 + (weight p (fun i => A i z) - weight p (fun i => Missing A i z)) = _
  unfold seyLoad
  linarith only [h]

theorem q_gain_load (q : ℕ) (A : I → I → Prop) {p : I → ℝ} (hp : p ∈ simplex) (z : I) :
    1 + col (qGain q A) p z = qLoad q A p z := by
  unfold qGain qLoad col weight
  simp only [mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,hp.2]
  have single : (∑ u, p u * bit (u=z)) = p z := by simp [bit]
  rw [single,mul_sum]
  simp only [mul_left_comm (q:ℝ)]
  ring

omit [Fintype I] in
private theorem sub_missing (A : I → I → Prop) (S : Finset I) (u z : S) :
    Missing (fun i j : S => A i j) u z ↔ Missing A u z := by
  constructor
  · rintro ⟨h,e,f⟩
    exact ⟨fun eq => h (Subtype.ext eq),e,f⟩
  · rintro ⟨h,e,f⟩
    exact ⟨fun eq => h (congrArg Subtype.val eq),e,f⟩

private theorem q3_gain_of_laws {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) [Nonempty I] (hS : Law A 0) (hL : Law A 1) :
    (∃ p ∈ simplex, ∀ z, col (seyGain A) p z ≤ 0) ∧
    ∃ p ∈ simplex, ∀ z, col (qGain 3 A) p z ≤ 0 := by
  have mono {p : I → ℝ} (hp : p ∈ simplex) (z : I) :
      weight p (fun i => Second A i z) ≤ weight p (fun i => Missing A i z) := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hp.1 i)
    by_cases e : Second A i z
    · obtain ⟨j,ij,jz⟩ := e.2.2
      have miss : Missing A i z := ⟨e.1,e.2.1,tri _ _ _ ij jz⟩
      simp [bit,e,miss]
    · by_cases h : Missing A i z <;> simp [bit,e,h]
  constructor
  · obtain ⟨p,hp,ok⟩ := (law_iff_dual _ _).mp hS
    refine ⟨p,hp,fun z => ?_⟩
    have g := sey_gain_load ori hp z
    have h := ok z
    rw [col_entry] at h
    have part := missing_weight ori p z
    rw [hp.2] at part
    unfold seyLoad at g
    linarith only [g,h,part,mono hp z]
  · obtain ⟨p,hp,ok⟩ := (law_iff_dual _ _).mp hL
    refine ⟨p,hp,fun z => ?_⟩
    have g := q_gain_load 3 A hp z
    have h := ok z
    rw [col_entry] at h
    have part := missing_weight ori p z
    rw [hp.2] at part
    unfold qLoad at g
    norm_num at g
    linarith only [g,h,part,mono hp z]

/-- On a triangle-free hereditary class satisfying both weighted laws, every
support equalizer of either cost has value at most one, without saturation. -/
theorem equalized_bounds_of_induced_laws {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (laws : ∀ S : Finset I, S.Nonempty → Law (fun i j : S => A i j) 0 ∧
      Law (fun i j : S => A i j) 1) {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ} :
    (Equalized (seyLoad A) p v → v ≤ 1) ∧ (Equalized (qLoad 3 A) p v → v ≤ 1) := by
  have localCert (S : Finset I) (hn : S.Nonempty) := by
    let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
    exact q3_gain_of_laws (A := fun i j : S => A i j) (fun i j => ori i j)
      (fun i j k => tri i j k) (laws S hn).1 (laws S hn).2
  constructor
  · intro eq
    apply value_le_of_principal (M := seyGain A) _ hp (fun i hi => (sey_gain_load ori hp i).trans (eq i hi))
    apply principal_of_subtype
    intro S hn
    obtain ⟨d,hd,h⟩ := (localCert S hn).1
    have e : (fun u v : S => seyGain A u v) = seyGain (fun i j : S => A i j) := by
      funext u v
      simp only [seyGain,sub_missing A S]
    exact ⟨d,hd,by rw [e]; exact h⟩
  · intro eq
    apply value_le_of_principal (M := qGain 3 A) _ hp (fun i hi => (q_gain_load 3 A hp i).trans (eq i hi))
    apply principal_of_subtype
    intro S hn
    obtain ⟨d,hd,h⟩ := (localCert S hn).2
    have e : (fun u v : S => qGain 3 A u v) = qGain 3 (fun i j : S => A i j) := by
      funext u v
      have same : (u = v) ↔ (u.val = v.val) := ⟨congrArg Subtype.val,Subtype.ext⟩
      simp only [qGain,same]
    exact ⟨d,hd,by rw [e]; exact h⟩

private theorem law_of_local_tournament_three [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (fork : ∀ i j k, A i j → A i k → j ≠ k → A j k ∨ A k j) {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  apply law_of_dominated_head ori _ hc
  intro u h
  obtain ⟨z,uz⟩ := h
  let O := univ.filter (A u)
  let t : O := ⟨z,mem_filter.mpr ⟨mem_univ _,uz⟩⟩
  have comp (x y : O) (ne : x ≠ y) : A x y ∨ A y x :=
    fork u x y (mem_filter.mp x.2).2 (mem_filter.mp y.2).2 (fun e => ne (Subtype.ext e))
  obtain ⟨s,hs⟩ := sink_of_triangleFree_missing_star (A := fun i j : O => A i j)
    (fun i j => ori i j) (fun i j k => tri i j k) t
    (fun x y miss => ((comp x y miss.1).elim miss.2.1 miss.2.2).elim)
  refine ⟨s,(mem_filter.mp s.2).2,fun v uv ne => ?_⟩
  let y : O := ⟨v,mem_filter.mpr ⟨mem_univ _,uv⟩⟩
  exact (comp y s (fun e => ne (congrArg Subtype.val e))).resolve_right (hs y)

theorem equalized_bounds_noOutFork {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (fork : ∀ i j k, A i j → A i k → j ≠ k → A j k ∨ A k j)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ} :
    (Equalized (seyLoad A) p v → v ≤ 1) ∧ (Equalized (qLoad 3 A) p v → v ≤ 1) := by
  apply equalized_bounds_of_induced_laws ori tri _ hp
  intro S hn
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  have L {c : ℝ} (hc : 0 ≤ c) : Law (fun i j : S => A i j) c :=
    law_of_local_tournament_three (A := fun i j : S => A i j) (fun i j => ori i j) (fun i j k => tri i j k)
      (fun i j k ij ik ne => fork i j k ij ik (fun e => ne (Subtype.ext e))) hc
  exact ⟨L le_rfl,L zero_le_one⟩

theorem equalized_bounds_missing_matching {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i)
    (matching : ∀ u x y, Missing A u x → Missing A u y → x = y)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ} :
    (Equalized (seyLoad A) p v → v ≤ 1) ∧ (Equalized (qLoad 3 A) p v → v ≤ 1) := by
  apply equalized_bounds_of_induced_laws ori tri _ hp
  intro S hn
  let : Nonempty S := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  have L {c : ℝ} (hc : 0 ≤ c) : Law (fun i j : S => A i j) c :=
    law_of_triangleFree_missing_matching (A := fun i j : S => A i j) (fun i j => ori i j) (fun i j k => tri i j k)
      (fun u x y e f => Subtype.ext (matching u x y ((sub_missing A S u x).mp e)
        ((sub_missing A S u y).mp f))) hc
  exact ⟨L le_rfl,L zero_le_one⟩

theorem equalized_bounds_missing_star {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) (a : I)
    (star : ∀ u x, Missing A u x → u = a ∨ x = a)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ} :
    (Equalized (seyLoad A) p v → v ≤ 1) ∧ (Equalized (qLoad 3 A) p v → v ≤ 1) := by
  apply equalized_bounds_of_induced_laws ori tri _ hp
  intro S hn
  let b : S := if ha : a ∈ S then ⟨a,ha⟩ else ⟨hn.choose,hn.choose_spec⟩
  have sb (u x : S) (miss : Missing (fun i j : S => A i j) u x) : u = b ∨ x = b := by
    rcases star u x ((sub_missing A S u x).mp miss) with e | e
    · have ha : a ∈ S := e ▸ u.2
      exact Or.inl (Subtype.ext (by simpa [b,ha] using e))
    · have ha : a ∈ S := e ▸ x.2
      exact Or.inr (Subtype.ext (by simpa [b,ha] using e))
  have L {c : ℝ} (hc : 0 ≤ c) : Law (fun i j : S => A i j) c :=
    law_of_triangleFree_missing_star (A := fun i j : S => A i j) (fun i j => ori i j) (fun i j k => tri i j k) b sb hc
  exact ⟨L le_rfl,L zero_le_one⟩

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.sey_gain_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.sey_gain_load

/-- info: 'LeanCH.Fisher.q_gain_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_gain_load

/-- info: 'LeanCH.Fisher.equalized_bounds_of_induced_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_bounds_of_induced_laws

/-- info: 'LeanCH.Fisher.equalized_bounds_noOutFork' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_bounds_noOutFork

/-- info: 'LeanCH.Fisher.equalized_bounds_missing_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_bounds_missing_matching

/-- info: 'LeanCH.Fisher.equalized_bounds_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_bounds_missing_star

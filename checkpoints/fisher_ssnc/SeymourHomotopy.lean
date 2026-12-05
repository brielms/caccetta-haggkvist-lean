import checkpoints.fisher_ssnc.SeymourCompatibility
import checkpoints.fisher_ssnc.ForkSupport

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- Incoming-column cost of the Seymour-to-CH interpolation. -/
def mixedLoad (A : I → I → Prop) (t : ℝ) (p : I → ℝ) (z : I) : ℝ :=
  p z + (2+t)*weight p (fun i => A i z) + (1-t)*weight p (A z)

theorem mixedLoad_skew (A : I → I → Prop) (t : ℝ) (p : I → ℝ) (z : I) :
    mixedLoad A t p z = seyLoad A p z + t*(weight p (fun i => A i z)-weight p (A z)) := by
  unfold mixedLoad seyLoad
  ring

theorem mixedLoad_one (A : I → I → Prop) (p : I → ℝ) (z : I) :
    mixedLoad A 1 p z = qLoad 3 A p z := by
  unfold mixedLoad qLoad
  push_cast
  ring

/-- The exact mixed second-neighborhood gain also records the mass of missing
predecessors that cannot reach the column in two steps. -/
theorem mixed_column_identity {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (t : ℝ) {p : I → ℝ} (hp : p ∈ simplex) (z : I) :
    col (payoffEntry A t) p z =
      1 - mixedLoad A t p z -
        (weight p (fun i => Missing A i z) - weight p (fun i => Second A i z)) := by
  have part := missing_weight ori p z
  rw [hp.2] at part
  rw [col_entry]
  unfold mixedLoad
  linarith only [part]

private theorem second_mass_le {A : I → I → Prop}
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (z : I) :
    weight w (fun i => Second A i z) ≤ weight w (fun i => Missing A i z) := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  by_cases h : Second A i z
  · obtain ⟨j,ij,jz⟩ := h.2.2
    have m : Missing A i z := ⟨h.1,h.2.1,tri i j z ij jz⟩
    simp [bit,h,m]
  · by_cases m : Missing A i z <;> simp [bit,h,m]

/-- A single endpoint-feasible density works for the full real interval. -/
theorem mixedLoad_interval {A : I → I → Prop} {p : I → ℝ}
    (sey : ∀ z, seyLoad A p z ≤ 1) (ch : ∀ z, qLoad 3 A p z ≤ 1)
    {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1) (z : I) : mixedLoad A t p z ≤ 1 := by
  have aff : mixedLoad A t p z = (1-t)*seyLoad A p z + t*qLoad 3 A p z := by
    unfold mixedLoad seyLoad qLoad
    push_cast
    ring
  rw [aff]
  nlinarith only [mul_le_mul_of_nonneg_left (sey z) (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_left (ch z) lo]

/-- For a losing density a true Seymour column certificate also bounds the
interpolated cost for every nonnegative parameter, without saturation. -/
theorem mixedLoad_of_losing_seymour {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {p : I → ℝ} (hp : p ∈ simplex)
    (lose : Losing A p) (good : ∀ z, 0 ≤ col (payoffEntry A 0) p z)
    {t : ℝ} (ht : 0 ≤ t) (z : I) : mixedLoad A t p z ≤ 1 := by
  have h := good z
  rw [mixed_column_identity ori 0 hp z,mixedLoad_skew] at h
  rw [mixedLoad_skew]
  linarith only [h,second_mass_le tri hp.1 z,
    mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr (lose z))]

/-- The weighted mixed law supplies its one-hop row at the same vertex. -/
theorem mixed_row_of_law [Nonempty I] {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {t : ℝ} (law : Law A t)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u, mixedLoad (fun i j => A j i) t w u ≤ ∑ i, w i := by
  obtain ⟨u,h⟩ := law w hw
  let R := fun i j => A j i
  have more := second_mass_le (A := R) (fun i j k ij jk => tri k j i jk ij) hw u
  have second (i : I) : Second R i u ↔ Second A u i := by
    simp [R,Second,ne_comm,and_comm]
  simp only [second] at more
  have part := missing_weight (A := R) (fun i j => ori j i) w u
  refine ⟨u,?_⟩
  change w u + (2+t)*weight w (A u) + (1-t)*weight w (fun i => A i u) ≤ _
  change weight w (fun i => Missing R i u) + weight w (fun i => A i u) + weight w (A u) + w u = _ at part
  linarith only [part,h,more]

/-- Any feasible column cost gives the sharp finite-order degree inequality at
unit weight by summing the columns against that weight. -/
theorem degree_of_mixed_columns {A : I → I → Prop} {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 1)
    {p : I → ℝ} (hp : p ∈ simplex) (bound : ∀ z, mixedLoad A t p z ≤ 1)
    {r s : ℕ} (outD : ∀ i, (r : ℝ) ≤ weight (fun _ => 1) (A i))
    (inD : ∀ i, (s : ℝ) ≤ weight (fun _ => 1) (fun j => A j i)) :
    1 + (2+t)*r + (1-t)*s ≤ Fintype.card I := by
  have transpose (B : I → I → Prop) :
      (∑ z, weight p (fun i => B i z)) = ∑ i, p i * weight (fun _ => 1) (B i) := by
    unfold weight
    rw [sum_comm]
    simp only [one_mul,mul_sum]
  have avg (d : ℕ) (f : I → ℝ) (h : ∀ i, (d : ℝ) ≤ f i) : (d : ℝ) ≤ ∑ i,p i*f i := by
    calc
      _ = ∑ i, p i*(d:ℝ) := by rw [← sum_mul,hp.2,one_mul]
      _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)
  have total := sum_le_sum (s := univ) (fun z _ => bound z)
  simp only [mixedLoad,sum_add_distrib,← mul_sum,hp.2,sum_const,card_univ,nsmul_eq_mul,mul_one] at total
  rw [transpose A,transpose (fun i j => A j i)] at total
  linarith only [total,mul_le_mul_of_nonneg_left (avg r _ outD) (by linarith : 0 ≤ 2+t),
    mul_le_mul_of_nonneg_left (avg s _ inD) (sub_nonneg.mpr hi)]

/-- One vertex witnesses the degree bound, even if the two minimum degrees are
attained at different vertices. -/
theorem seymour_degree_vertex [Nonempty I] {A : I → I → Prop} [DecidableRel A]
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i) :
    ∃ u, 1 + 2*(univ.filter (A u)).card + (univ.filter (fun i => A i u)).card ≤ Fintype.card I := by
  obtain ⟨u,h⟩ := mixed_row_of_law ori tri (weighted_seymour_from_project ori)
    (fun _ => 1) (by intros; norm_num)
  have count (P : I → Prop) [DecidablePred P] :
      weight (fun _ => 1) P = ((univ.filter P).card : ℝ) := by
    calc
      _ = ∑ _i ∈ univ.filter P, (1 : ℝ) := by simp [weight,bit]
      _ = _ := by simp
  simp only [mixedLoad,count,add_zero,sub_zero,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact ⟨u,by exact_mod_cast h⟩

theorem ch_three_of_semidegree [Nonempty I] {A : I → I → Prop} [DecidableRel A]
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i) {r s : ℕ}
    (outD : ∀ i, r ≤ (univ.filter (A i)).card)
    (inD : ∀ i, s ≤ (univ.filter (fun j => A j i)).card) :
    2*r+s < Fintype.card I := by
  obtain ⟨u,h⟩ := seymour_degree_vertex ori tri
  have ho := outD u
  have hi := inD u
  omega

theorem ch_three_counterexample_low_indegree [Nonempty I] {A : I → I → Prop} [DecidableRel A]
    (ori : ∀ i j, A i j → ¬ A j i) (tri : ∀ i j k, A i j → A j k → ¬ A k i) {r : ℕ}
    (outD : ∀ i, r ≤ (univ.filter (A i)).card) (bad : Fintype.card I ≤ 3 * r) :
    ∃ i, (univ.filter (fun j => A j i)).card < r := by
  by_contra! h
  have b := ch_three_of_semidegree ori tri outD h
  omega

/-- If a losing Fisher density equalizes a mixed cost on its support, every
supported row agrees with the Seymour endpoint, for arbitrary real parameters. -/
theorem losing_mixed_equalizer_le {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {p : I → ℝ} (hp : p ∈ simplex)
    (lose : Losing A p) {t v : ℝ} (eq : Equalized (mixedLoad A t) p v) : v ≤ 1 := by
  apply sey_equalized_triangle_free ori tri hp
  intro i hi
  have h := eq i hi
  rw [mixedLoad_skew,losing_support_balanced hp.1 lose i hi,sub_self,mul_zero,add_zero] at h
  exact h

/-- Pointwise CH excess at a losing density is controlled by the missing cut
between the unreached vertices and the first in-neighbors of the column. -/
theorem ch_square_le_missingCut {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (tri : ∀ i j k, A i j → A j k → ¬ A k i) {p : I → ℝ} (hp : p ∈ simplex)
    (lose : Losing A p) (z : I) : (max 0 (qLoad 3 A p z - 1))^2 ≤ missingCut A p z := by
  have part := missing_weight ori p z
  rw [hp.2] at part
  have le : qLoad 3 A p z - 1 ≤ weight p (fun i => A i z) - weight p (fun i => Second A i z) := by
    unfold qLoad
    push_cast
    linarith only [part,lose z,second_mass_le tri hp.1 z]
  exact (pow_le_pow_left₀ (le_max_left _ _) (max_le_max_left 0 le) 2).trans
    (fisher_square_defect ori hp.1 lose z)

open LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.BR45 in
/-- The semidegree bound on the project's original vertex finset, with both
degrees evaluated at the same named vertex. -/
theorem qfree_three_degree_vertex {D : CH.Digraph} {V : Finset ℕ}
    (hV : V.Nonempty) (hf : QFree D V 3) :
    ∃ u ∈ V, 1 + 2*(outN D V u).card + (inN D V u).card ≤ V.card := by
  let : Nonempty V := ⟨⟨hV.choose,hV.choose_spec⟩⟩
  let A := fun i j : V => D i j = true
  have ori (i j : V) (e : A i j) : ¬ A j i := digonfree hf (by decide) i.2 j.2 e
  have tri (i j k : V) (ij : A i j) (jk : A j k) (ki : A k i) : False :=
    hf i 3 (by decide) (by decide) (.step j.2 ij (.step k.2 jk (.step i.2 ki (.refl _))))
  obtain ⟨u,hu⟩ := seymour_degree_vertex ori tri
  have count (P : ℕ → Prop) [DecidablePred P] :
      (univ.filter (fun x : V => P x)).card = (V.filter P).card := by
    change (V.attach.filter (fun x : V => P x)).card = _
    rw [filter_attach]
    simp
  refine ⟨u,u.2,?_⟩
  change 1 + 2*(V.filter (fun j => D u j = true)).card + (V.filter (fun j => D j u = true)).card ≤ V.card
  rw [← count (fun j => D u j = true),← count (fun j => D j u = true)]
  simpa only [Fintype.card_coe] using hu

/-- The altered coefficient in the arc-deletion step of the Seymour proof.
The incoming mass of the affected tail is unchanged. -/
theorem mixed_deletion_budget {t s₀ s₁ o₀ o₁ i q b c f₀ f₁ : ℝ}
    (bad : s₀ + t * i < (1 + t) * o₀) (good : (1 + t) * o₁ ≤ s₁ + t * i)
    (first : o₁ + q = o₀) (second : s₁ + c ≤ s₀ + b) (potential : f₁ + b = f₀ + c) :
    f₁ < f₀ + (1+t)*q := by
  rw [← first] at bad
  linarith only [bad,good,second,potential]

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.mixedLoad_skew' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_skew

/-- info: 'LeanCH.Fisher.mixedLoad_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_one

/-- info: 'LeanCH.Fisher.mixed_column_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixed_column_identity

/-- info: 'LeanCH.Fisher.mixedLoad_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_interval

/-- info: 'LeanCH.Fisher.mixedLoad_of_losing_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixedLoad_of_losing_seymour

/-- info: 'LeanCH.Fisher.mixed_row_of_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixed_row_of_law

/-- info: 'LeanCH.Fisher.degree_of_mixed_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.degree_of_mixed_columns

/-- info: 'LeanCH.Fisher.seymour_degree_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.seymour_degree_vertex

/-- info: 'LeanCH.Fisher.ch_three_of_semidegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.ch_three_of_semidegree

/-- info: 'LeanCH.Fisher.ch_three_counterexample_low_indegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.ch_three_counterexample_low_indegree

/-- info: 'LeanCH.Fisher.losing_mixed_equalizer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.losing_mixed_equalizer_le

/-- info: 'LeanCH.Fisher.ch_square_le_missingCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.ch_square_le_missingCut

/-- info: 'LeanCH.Fisher.qfree_three_degree_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.qfree_three_degree_vertex

/-- info: 'LeanCH.Fisher.mixed_deletion_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.mixed_deletion_budget

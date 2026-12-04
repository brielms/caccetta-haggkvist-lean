import checkpoints.fisher_ssnc.Saturation
import checkpoints.fisher_ssnc.NearMatching
import checkpoints.fisher_ssnc.SafeCompletion

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

/-- Equality on occupied strategies, with no requirement on unoccupied strategies. -/
def Equalized (load : (I → ℝ) → I → ℝ) (p : I → ℝ) (v : ℝ) : Prop :=
  ∀ i, 0 < p i → load p i = v

/-- Symmetric Nash equilibrium for a payoff-maximizing population. -/
structure MaxSymNash (load : (I → ℝ) → I → ℝ) (p : I → ℝ) (v : ℝ) : Prop where
  density : p ∈ simplex
  upper : ∀ i, load p i ≤ v
  tight : Equalized load p v

def seyLoad (A : I → I → Prop) (p : I → ℝ) (z : I) : ℝ :=
  p z + weight p (A z) + 2 * weight p (fun u => A u z)

def qLoad (q : ℕ) (A : I → I → Prop) (p : I → ℝ) (z : I) : ℝ :=
  p z + q * weight p (fun u => A u z)

/-- The payoff on the support is the population's quadratic payoff. -/
theorem equalized_value {L : (I → ℝ) → I → ℝ} {p : I → ℝ} {v : ℝ}
    (hp : p ∈ simplex) (eq : Equalized L p v) : ∑ i, p i * L p i = v := by
  calc
    _ = ∑ i, p i * v := by
      apply sum_congr rfl
      intro i _
      rcases (hp.1 i).eq_or_lt with h | h
      · simp [← h]
      · rw [eq i h]
    _ = v := by rw [← sum_mul, hp.2, one_mul]

omit [Fintype I] in
/-- Every strict equalizer violates the one-hop bound at every supported vertex. -/
theorem equalized_support_gt {L : (I → ℝ) → I → ℝ} {p : I → ℝ} {v : ℝ}
    (eq : Equalized L p v) (bad : 1 < v) : ∀ i, 0 < p i → L p i = v ∧ 1 < L p i := by
  intro i hi
  exact ⟨eq i hi,(eq i hi).symm ▸ bad⟩

theorem sey_support_excess {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    {p : I → ℝ} (hp : p ∈ simplex) {v : ℝ} (eq : Equalized (seyLoad A) p v)
    {z : I} (hz : 0 < p z) :
    weight p (fun i => A i z) - weight p (fun i => Missing A i z) = v-1 := by
  have part := missing_weight ori p z
  have h := eq z hz
  unfold seyLoad at h
  linarith only [part, hp.2, h]

theorem q_support_equalizer {A : I → I → Prop} {q : ℕ} {p : I → ℝ} {v : ℝ}
    (eq : Equalized (qLoad q A) p v) {z : I} (hz : 0 < p z) :
    (q : ℝ) * weight p (fun i => A i z) = v-p z := by
  have h := eq z hz
  unfold qLoad at h
  linarith only [h]

theorem saturated_law_of_sey_nash [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (sat : ∀ i j, Second A i j ↔ Missing A i j)
    {p : I → ℝ} {v : ℝ} (hn : MaxSymNash (seyLoad A) p v) (bound : v ≤ 1) : Law A 0 := by
  apply (law_iff_dual _ _).mpr
  refine ⟨p,hn.density,fun z => ?_⟩
  rw [(saturated_columns ori sat hn.density z).1]
  exact sub_nonneg.mpr ((hn.upper z).trans bound)

theorem saturated_law_of_sul_nash [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (sat : ∀ i j, Second A i j ↔ Missing A i j)
    {p : I → ℝ} {v : ℝ} (hn : MaxSymNash (qLoad 3 A) p v) (bound : v ≤ 1) : Law A 1 := by
  apply (law_iff_dual _ _).mpr
  refine ⟨p,hn.density,fun z => ?_⟩
  rw [(saturated_columns ori sat hn.density z).2]
  exact sub_nonneg.mpr ((hn.upper z).trans bound)

open LeanCH.BR.WeightedSD in
/-- A maximizing symmetric equilibrium bounded by one is the repository's
closed-column dual at every q, independent of saturation or girth. -/
theorem smallRow_of_q_nash {D : CH.Digraph} {V : Finset ℕ} {q : ℕ} {p : V → ℝ} {v : ℝ}
    (hn : MaxSymNash (qLoad q (fun i j : V => D i j = true)) p v) (bound : v ≤ 1) :
    SmallRow q D V := by
  apply smallRow_of_realDual (p := realExtendWeight V p)
  refine ⟨fun i hi => ?_, (realMass_extendWeight V p).trans hn.density.2, fun i hi => ?_⟩
  · exact (realExtendWeight_on V p ⟨i,hi⟩).symm ▸ hn.density.1 ⟨i,hi⟩
  · change realCol q D V (realExtendWeight V p) (⟨i,hi⟩ : V) ≤ 1
    rw [realCol, realExtendWeight_on]
    have h : realInW D V (realExtendWeight V p) i = weight p (fun j : V => D j i = true) := by
      rw [realInW, ← Finset.sum_coe_sort]
      simp only [weight, bit, mul_ite, mul_one, mul_zero, realExtendWeight_on]
    rw [h]
    exact (hn.upper ⟨i,hi⟩).trans bound

open LeanCH.BR.BRq3 LeanCH.BR.WeightedSD in
/-- The ordinary CH degree bound follows by testing the rational small row at unit weight. -/
theorem ch_order_of_q_nash {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ} (hV : V.Nonempty)
    (degree : ∀ i ∈ V, r ≤ (outN D V i).card) {p : V → ℝ} {v : ℝ}
    (hn : MaxSymNash (qLoad q (fun i j : V => D i j = true)) p v) (bound : v ≤ 1) :
    q*r < V.card := by
  obtain ⟨u,hu,h⟩ := smallRow_of_q_nash hn bound (fun _ => 1) (by intros; norm_num) hV
  have out : outW D V (fun _ => 1) u = ((outN D V u).card : ℚ) := by
    calc
      _ = ∑ _y ∈ outN D V u, (1 : ℚ) := (sum_filter _ _).symm
      _ = _ := by simp
  have count : 1+q*(outN D V u).card ≤ V.card := by
    simp only [LeanCH.BR.WeightedSD.row,out,mass,sum_const,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  have le := Nat.mul_le_mul_left q (degree u hu)
  omega

/-- If every arc lies in a directed triangle, a single Fisher distribution
certifies both laws even in the presence of missing pairs. -/
theorem law_of_triangle_covered [Nonempty I] {A : I → I → Prop}
    (covered : ∀ i j, A j i → Second A i j) {c : ℝ} (hc : 0 ≤ c) : Law A c := by
  obtain ⟨p,hp,hl⟩ := exists_losing A
  apply (law_iff_dual _ _).mpr
  refine ⟨p,hp,fun z => ?_⟩
  have more : weight p (A z) ≤ weight p (fun u => Second A u z) := by
    apply sum_le_sum
    intro u _
    apply mul_le_mul_of_nonneg_left _ (hp.1 u)
    by_cases e : A z u
    · simp [bit,e,covered _ _ e]
    · by_cases s : Second A u z <;> simp [bit,e,s]
  rw [col_entry]
  exact add_nonneg (sub_nonneg.mpr ((hl z).trans more)) (mul_nonneg hc (sub_nonneg.mpr (hl z)))

theorem saturated_out_sey_of_nash [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (sat : ∀ i j, Second A i j ↔ Missing A i j)
    {p : I → ℝ} {v : ℝ} (hn : MaxSymNash (seyLoad (fun i j => A j i)) p v) (bound : v ≤ 1) :
    Law (fun i j => A j i) 0 := by
  apply saturated_law_of_sey_nash (fun i j => ori j i) _ hn bound
  intro i j
  constructor
  · rintro ⟨ne,no,k,ki,jk⟩
    have m := (sat j i).mp ⟨Ne.symm ne,no,k,jk,ki⟩
    exact ⟨ne,m.2.1,m.2.2⟩
  · rintro ⟨ne,no,rev⟩
    obtain ⟨_,_,k,jk,ki⟩ := (sat j i).mpr ⟨Ne.symm ne,no,rev⟩
    exact ⟨ne,no,k,ki,jk⟩

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.equalized_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_value

/-- info: 'LeanCH.Fisher.equalized_support_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.equalized_support_gt

/-- info: 'LeanCH.Fisher.sey_support_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.sey_support_excess

/-- info: 'LeanCH.Fisher.q_support_equalizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_support_equalizer

/-- info: 'LeanCH.Fisher.saturated_law_of_sey_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.saturated_law_of_sey_nash

/-- info: 'LeanCH.Fisher.saturated_law_of_sul_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.saturated_law_of_sul_nash

/-- info: 'LeanCH.Fisher.smallRow_of_q_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.smallRow_of_q_nash

/-- info: 'LeanCH.Fisher.ch_order_of_q_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.ch_order_of_q_nash

/-- info: 'LeanCH.Fisher.law_of_triangle_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_of_triangle_covered

/-- info: 'LeanCH.Fisher.saturated_out_sey_of_nash' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.saturated_out_sey_of_nash

import checkpoints.fisher_ssnc.AllQGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Finset Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Use the entire even radius 2m on any host whose cutoff is at least 2m. -/
theorem full_radius_row {A : V → V → Prop} {q m : ℕ} (hm : 0 < m) (limit : 2 * m ≤ q)
    (free : ShortFree A q) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u, w u + coefficient (2*m+1) * weight w (A u) ≤ ∑ i, w i := by
  have spec := shellRoot_spec (q := 2*m+1) (by omega)
  have cert : ShellCertificate m (2*m) (shellRoot (2*m+1)) := by
    simp [ShellCertificate,shellRoot_odd m hm]
  obtain ⟨u,hu⟩ := generalized_seymour_of_certificate free hm limit limit (by omega)
    spec.1 (coefficient_scale (by omega)) cert w hw
  have out : mass w (OAI.SeymourSecondNeighborhood.image A {u}) = weight w (A u) := by
    rw [mass_weight]; congr 1; ext; simp
  rw [out,mass_diff w (start_mem A (2*m) {u}),show mass w {u} = w u by simp [mass]] at hu
  have total := mass_mono hw (subset_univ (ball A (2*m) {u}))
  exact ⟨u, by change _ ≤ mass w univ; linarith only [hu,total]⟩

/-- A single probability density bounds all columns of I + R(2m+1) A. -/
theorem full_radius_matrix {A : V → V → Prop} {q m : ℕ} (hm : 0 < m) (limit : 2 * m ≤ q)
    (free : ShortFree A q) :
    ∃ p ∈ simplex, ∀ z, p z + coefficient (2*m+1)*weight p (fun i => A i z) ≤ 1 := by
  let R := coefficient (2*m+1)
  let M (i j : V) := 1 - (bit (i=j) + R*bit (A i j))
  have rows (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ u, 0 ≤ row M w u := by
    obtain ⟨u,h⟩ := full_radius_row hm limit free w hw
    refine ⟨u,?_⟩
    simp only [row,M,sub_mul,add_mul,one_mul,mul_assoc,sum_sub_distrib,sum_add_distrib,
      ← mul_sum,sub_nonneg]
    rw [show (∑ j, bit (u=j)*w j) = w u by simp [bit,ite_mul]]
    simpa only [weight,R,mul_comm (bit _) _] using h
  obtain ⟨p,hp,h⟩ := (pointwise_iff_dual M).mp rows
  refine ⟨p,hp,fun z => ?_⟩
  have hz := h z
  simp only [col,M,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,hp.2,sub_nonneg] at hz
  rw [show (∑ i, p i * bit (i=z)) = p z by simp [bit,mul_ite]] at hz
  simpa only [R,weight,mul_sum,mul_left_comm] using hz

theorem full_radius_coefficient (m : ℕ) (hm : 0 < m) :
    coefficient (2*m+1) = (2:ℝ)^((m:ℝ)⁻¹) / ((2:ℝ)^((m:ℝ)⁻¹)-1) := by
  have spec := shellRoot_spec (q := 2*m+1) (by omega)
  have eq := congrArg (fun x : ℝ => x^((m:ℝ)⁻¹)) (shellRoot_odd m hm)
  rw [Real.pow_rpow_inv_natCast (by linarith [spec.1]) hm.ne'] at eq
  simp only [coefficient,eq]

private theorem log_estimate {d : ℝ} (hd : 1 < d) : 2*(d-1) < (d+1)*Real.log d := by
  let x := (d-1)/(d+1)
  have dp : 0 < d+1 := by linarith
  have hx : 0 < x := div_pos (by linarith) dp
  have small : x < 1 := (div_lt_one dp).mpr (by linarith)
  have back : (1+x)/(1-x) = d := by dsimp [x]; field_simp; ring
  have h := Real.sum_range_le_log_div hx.le small 2
  rw [back] at h
  norm_num [sum_range_succ] at h
  have hlog : 2*x < Real.log d := by nlinarith only [h,pow_pos hx 3]
  have hx' : x*(d+1) = d-1 := div_mul_cancel₀ _ dp.ne'
  linarith only [mul_lt_mul_of_pos_right hlog dp,hx']

theorem log_lt_full_radius_coefficient (m : ℕ) (hm : 0 < m) :
    (m:ℝ)/Real.log 2 + 1/2 < coefficient (2*m+1) := by
  let d := shellRoot (2*m+1)
  have hd : 1 < d := (shellRoot_spec (by omega)).1
  have e : Real.log 2 = m * Real.log d := by rw [← shellRoot_odd m hm,Real.log_pow]
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  change _ < d/(d-1)
  apply (lt_div_iff₀ (sub_pos.mpr hd)).mpr
  apply (mul_lt_mul_iff_left₀ lp).mp
  field_simp
  nlinarith only [mul_lt_mul_of_pos_left (log_estimate hd) mp,e,
    congrArg (· * d) e]

open LeanCH.BR.BRq2 (QFree)
open LeanCH.BR.BRq3 (outN)

/-- Outdegree-only weighted minimax in the project's original QFree notation. -/
theorem qfree_outdegree_matrix {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 2 ≤ q) (hn : W.Nonempty) (free : QFree D W q) :
    ∃ p : W → ℝ, p ∈ simplex ∧ ∀ z : W,
      p z + coefficient (2*(q/2)+1)*weight p (fun i : W => D i z = true) ≤ 1 := by
  let : Nonempty W := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact full_radius_matrix (m := q/2) (by omega) (by omega) (shortFree_of_qfree free)

/-- The exact coefficient and its elementary strict lower bound for positive
minimum outdegree, with no indegree hypothesis. -/
theorem qfree_outdegree_only {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (hq : 2 ≤ q) (hr : 0 < r) (hn : W.Nonempty) (free : QFree D W q)
    (lo : ∀ i ∈ W, r ≤ (outN D W i).card) :
    1 + coefficient (2*(q/2)+1)*r ≤ (W.card : ℝ) ∧
      1 + ((q/2 : ℕ)/Real.log 2 + 1/2)*(r:ℝ) < W.card := by
  let : Nonempty W := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let A (i j : W) := D i j = true
  have hm : 0 < q/2 := by omega
  obtain ⟨u,hu⟩ := full_radius_row hm (by omega : 2*(q/2) ≤ q) (shortFree_of_qfree free)
    (fun _ => 1) (by intro; norm_num)
  have count : weight (fun _ : W => 1) (A u) = (outN D W u).card := by
    rw [mass_weight]
    simp only [mass,sum_const,nsmul_eq_mul,mul_one]
    congr 1
    let : DecidablePred (A u) := fun i => Classical.propDecidable (A u i)
    let e : W ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
    have same : (univ.filter (A u)).map e = outN D W u := by
      ext i
      constructor
      · intro h
        obtain ⟨z,hz,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨z.2,(mem_filter.mp hz).2⟩
      · intro h
        obtain ⟨hi,arc⟩ := mem_filter.mp h
        exact mem_map.mpr ⟨⟨i,hi⟩,mem_filter.mpr ⟨mem_univ _,arc⟩,rfl⟩
    simpa only [card_map] using congrArg Finset.card same
  rw [count] at hu
  simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hu
  have spec := shellRoot_spec (q := 2*(q/2)+1) (by omega)
  have pos : 0 ≤ coefficient (2*(q/2)+1) := div_nonneg (by linarith [spec.1]) (by linarith [spec.1])
  have low : (r:ℝ) ≤ (outN D W u).card := by exact_mod_cast lo u u.2
  have upper : 1 + coefficient (2*(q/2)+1)*r ≤ (W.card:ℝ) := by
    linarith only [hu,mul_le_mul_of_nonneg_left low pos]
  have strict := mul_lt_mul_of_pos_right (log_lt_full_radius_coefficient _ hm)
    (by exact_mod_cast hr : (0:ℝ) < r)
  exact ⟨upper, by linarith only [upper,strict]⟩

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.full_radius_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.full_radius_row

/-- info: 'LeanCH.Fisher.Growth.full_radius_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.full_radius_matrix

/-- info: 'LeanCH.Fisher.Growth.full_radius_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.full_radius_coefficient

/-- info: 'LeanCH.Fisher.Growth.log_lt_full_radius_coefficient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.log_lt_full_radius_coefficient

/-- info: 'LeanCH.Fisher.Growth.qfree_outdegree_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_outdegree_only

/-- info: 'LeanCH.Fisher.Growth.qfree_outdegree_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_outdegree_matrix

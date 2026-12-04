import checkpoints.fisher_ssnc.EndpointDistributions
import checkpoints.fisher_ssnc.EndpointLocalCuts

namespace LeanCH.Fisher
open Finset Classical
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Integer numerator of a corrected inverse entry, with common denominator det(T)². -/
def kernelNumerator (T : Matrix V V ℤ) (i j : V) : ℤ :=
  (T.det - ∑ a, ∑ b, T.adjugate a b) * T.adjugate i j +
    (∑ b, T.adjugate i b) * ∑ a, T.adjugate a j

private theorem adj_cast {R : Type*} [CommRing R] (T : Matrix V V ℤ) (i j : V) :
    (T.adjugate i j : R) = ((T.map (fun z => (z : R))).adjugate i j) := by
  exact congrArg (fun H : Matrix V V R => H i j) ((Int.castRingHom R).map_adjugate T)

/-- All integral CH endpoints have the same corrected-numerator residues.
In particular every off-diagonal entry is a unit modulo q. -/
theorem kernelNumerator_mod (q : ℕ) (A : V → V → Prop) (i j : V) :
    (kernelNumerator (qCostIntegral q A) i j : ZMod q) =
      (1-(Fintype.card V : ZMod q))*(1 : Matrix V V (ZMod q)) i j + 1 := by
  let T := qCostIntegral q A
  have modT : T.map (fun z => (z : ZMod q)) = 1 := qCostIntegral_mod q A
  have adj (a b : V) : (T.adjugate a b : ZMod q) = (1 : Matrix V V (ZMod q)) a b := by
    rw [adj_cast, modT, Matrix.adjugate_one]
  have det : (T.det : ZMod q) = 1 := by rw [Int.cast_det, modT, Matrix.det_one]
  change (kernelNumerator T i j : ZMod q) = _
  simp only [kernelNumerator, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, adj, det]
  simp [Matrix.one_apply]

/-- Recovery of the real corrected inverse from its integer numerator. -/
theorem endpointKernel_scaled (T : Matrix V V ℤ) (nz : T.det ≠ 0) (i j : V) :
    let M := T.map (fun z => (z : ℝ))
    let x a := ∑ b,M⁻¹ a b
    let y b := ∑ a,M⁻¹ a b
    (T.det : ℝ)^2 * endpointKernel M x y i j = (kernelNumerator T i j : ℝ) := by
  let M := T.map (fun z => (z : ℝ))
  let d := (T.det : ℝ)
  have hd : d ≠ 0 := by dsimp [d]; exact_mod_cast nz
  have dm : M.det = d := (Int.cast_det T).symm
  have entry (a b : V) : M⁻¹ a b = (T.adjugate a b : ℝ)/d := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv, dm]
    rw [div_eq_inv_mul, adj_cast]
  change d^2 * ((1-∑ a, ∑ b,M⁻¹ a b)*M⁻¹ i j+(∑ b,M⁻¹ i b)*(∑ a,M⁻¹ a j)) = _
  simp only [entry, ← sum_div, kernelNumerator, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_sum]
  change d^2*((1-_/d)*(_/d)+(_/d)*(_/d))=(d-_)*_+_*_
  field_simp [hd]

/-- No off-diagonal corrected-inverse entry can vanish for a Boolean graph.
The diagonal has the same conclusion when the order differs from 2 modulo q. -/
theorem q_endpointKernel_ne_zero (q : ℕ) (hq : 2 ≤ q) (A : V → V → Prop) (i j : V)
    (pos : i ≠ j ∨ (Fintype.card V : ZMod q) ≠ 2) :
    let M := qCostMatrix q A
    let x a := ∑ b,M⁻¹ a b
    let y b := ∑ a,M⁻¹ a b
    endpointKernel M x y i j ≠ 0 := by
  let : Fact (1<q) := ⟨hq⟩
  let T := qCostIntegral q A
  have det : T.det ≠ 0 := by
    intro h
    apply qCostMatrix_det_ne_zero q hq A
    change (T.map (fun z => (z : ℝ))).det = 0
    rw [← Int.cast_det,h,Int.cast_zero]
  dsimp only
  intro zero
  have h := endpointKernel_scaled T det i j
  change (T.det : ℝ)^2 * endpointKernel (qCostMatrix q A)
    (fun a => ∑ b,(qCostMatrix q A)⁻¹ a b) (fun b => ∑ a,(qCostMatrix q A)⁻¹ a b) i j = _ at h
  rw [zero,mul_zero] at h
  have vanish : kernelNumerator T i j = 0 := by exact_mod_cast h.symm
  have residue := kernelNumerator_mod q A i j
  change (kernelNumerator T i j : ZMod q) = _ at residue
  rw [vanish,Int.cast_zero] at residue
  by_cases eq : i=j
  · have card := pos.resolve_left (fun n => n eq)
    simp [Matrix.one_apply,eq] at residue
    apply card
    linear_combination residue
  · simp [eq] at residue

/-- At a proper set avoiding the exceptional vertex, every restricted child
row has slack congruent to |S|−1 modulo q after clearing the kernel denominator. -/
theorem kernel_child_slack_mod (q : ℕ) (A : V → V → Prop) (i : V) (S : Finset V)
    (avoid : i ∉ S) (v : V) (hv : v ∈ S) :
    let K := kernelNumerator (qCostIntegral q A)
    (((∑ j ∈ S,K i j) - K i v - (q:ℤ)*(∑ j ∈ S.filter (A v),K i j) : ℤ) : ZMod q)
      = (S.card : ZMod q)-1 := by
  dsimp only
  have h j (hj : j ∈ S) : (kernelNumerator (qCostIntegral q A) i j : ZMod q) = 1 := by
    have neq : i ≠ j := fun eq => avoid (eq ▸ hj)
    simp [kernelNumerator_mod,neq]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul,sub_zero,Int.cast_sum]
  rw [sum_congr rfl h,h v hv]
  simp

/-- After multiplying by det(T)² the child slack pays at least the least
nonnegative residue of |S|−1. The same child vertex witnesses both bounds. -/
theorem endpoint_quantized_child (q : ℕ) (hq : 2 ≤ q) (A : V → V → Prop) (i : V)
    (S : Finset V) (ne : S.Nonempty) (avoid : i ∉ S) :
    let M := qCostMatrix q A
    let E := endpointKernel M (fun a => ∑ b,M⁻¹ a b) (fun b => ∑ a,M⁻¹ a b)
    Growth.ProperEndpointRows A (q : ℝ) (E i) → ∃ v ∈ S,
      (((S.card : ZMod q)-1).val : ℝ) ≤ ((qCostIntegral q A).det : ℝ)^2 *
        (Growth.mass (E i) S - E i v - (q:ℝ)*Growth.mass (E i) (S.filter (A v))) := by
  let T := qCostIntegral q A
  let M := qCostMatrix q A
  let E := endpointKernel M (fun a => ∑ b,M⁻¹ a b) (fun b => ∑ a,M⁻¹ a b)
  let K := kernelNumerator T
  let d := (T.det : ℝ)^2
  have det : T.det ≠ 0 := by
    intro h
    apply qCostMatrix_det_ne_zero q hq A
    change (T.map (fun z => (z : ℝ))).det = 0
    rw [← Int.cast_det,h,Int.cast_zero]
  have scale j : d*E i j = (K i j : ℝ) := endpointKernel_scaled T det i j
  have sumK (U : Finset V) : d*Growth.mass (E i) U = ↑(∑ j ∈ U,K i j) := by
    simp only [Growth.mass,mul_sum,scale,Int.cast_sum]
  change Growth.ProperEndpointRows A (q : ℝ) (E i) → _
  intro child
  obtain ⟨v,hv,le⟩ := child S ne (fun eq => avoid (eq ▸ mem_univ i))
  let g : ℤ := (∑ j ∈ S,K i j)-K i v-(q:ℤ)*(∑ j ∈ S.filter (A v),K i j)
  have cleared : d*(Growth.mass (E i) S-E i v-(q:ℝ)*Growth.mass (E i) (S.filter (A v))) = (g:ℝ) := by
    rw [mul_sub,mul_sub,mul_left_comm d (q:ℝ),scale,sumK,sumK]
    simp only [g,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  have nn : 0 ≤ g := by
    have nnR : (0:ℝ) ≤ g := by
      rw [← cleared]
      exact mul_nonneg (sq_nonneg _) (by linarith only [le])
    exact_mod_cast nnR
  have res : (g : ZMod q) = (S.card : ZMod q)-1 := kernel_child_slack_mod q A i S avoid v hv
  have natg : (g.toNat : ℤ) = g := Int.toNat_of_nonneg nn
  have eq : (g.toNat : ZMod q) = (S.card : ZMod q)-1 := by
    rw [← Int.cast_natCast, natg,res]
  have lower : ((S.card : ZMod q)-1).val ≤ g.toNat := by
    rw [← eq,ZMod.val_natCast]
    exact Nat.mod_le _ _
  refine ⟨v,hv,?_⟩
  change _ ≤ d*_
  rw [cleared,← natg]
  exact_mod_cast lower

/-- Congruence forces strict payment by a child of order different from one
modulo q, evaluated on an inverse row whose exceptional vertex is outside it. -/
theorem endpoint_strict_child (q : ℕ) (hq : 2 ≤ q) (A : V → V → Prop) (i : V)
    (S : Finset V) (ne : S.Nonempty) (avoid : i ∉ S) (card : (S.card : ZMod q) ≠ 1) :
    let M := qCostMatrix q A
    let E := endpointKernel M (fun a => ∑ b,M⁻¹ a b) (fun b => ∑ a,M⁻¹ a b)
    Growth.ProperEndpointRows A (q : ℝ) (E i) → ∃ v ∈ S,
      E i v + (q:ℝ)*Growth.mass (E i) (S.filter (A v)) < Growth.mass (E i) S := by
  classical
  let : NeZero q := ⟨by omega⟩
  dsimp only
  intro child
  obtain ⟨v,hv,lower⟩ := endpoint_quantized_child q hq A i S ne avoid child
  have nonzero : ((S.card : ZMod q)-1).val ≠ 0 := by
    intro h
    apply card
    apply sub_eq_zero.mp
    exact (ZMod.val_eq_zero _).mp h
  have pos : (0:ℝ) < ((S.card : ZMod q)-1).val := by exact_mod_cast Nat.pos_of_ne_zero nonzero
  have slack := pos_of_mul_pos_right (pos.trans_le lower) (sq_nonneg _)
  exact ⟨v,hv,by linarith only [slack]⟩

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.kernelNumerator_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.kernelNumerator_mod

/-- info: 'LeanCH.Fisher.endpointKernel_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpointKernel_scaled

/-- info: 'LeanCH.Fisher.q_endpointKernel_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.q_endpointKernel_ne_zero

/-- info: 'LeanCH.Fisher.kernel_child_slack_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.kernel_child_slack_mod

/-- info: 'LeanCH.Fisher.endpoint_strict_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_strict_child

/-- info: 'LeanCH.Fisher.endpoint_quantized_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.endpoint_quantized_child

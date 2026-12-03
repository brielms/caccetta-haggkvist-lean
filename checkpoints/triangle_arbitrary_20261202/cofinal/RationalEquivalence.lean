import checkpoints.triangle_arbitrary_20261202.cofinal.WeightedGrid
import LeanCH.BR.BRWeightedSmallRow
import LeanCH.BR.BRWeightedSDBridge

namespace LeanCH.BR.WeightedGrid
open Finset BRq2 BRq3 CofinalDegrees WeightedSD

/-- Clear the finite set of denominators while retaining all zero coordinates. -/
theorem integer_scale {V : Finset ℕ} (a : ℕ → ℚ) (ha : ∀v∈V,0≤a v) :
    ∃ (m : ℕ) (z : ℕ → ℕ), 0<m ∧ ∀v∈V,(z v : ℚ)=m*a v := by
  let m := ∏v∈V,(a v).den
  let z (v : ℕ) := (m/(a v).den)*(a v).num.toNat
  refine ⟨m,z,Finset.prod_pos (fun v _ => (a v).den_pos),?_⟩
  intro v hv
  have hd : (a v).den ∣ m := dvd_prod_of_mem (fun u => (a u).den) hv
  have he := Nat.div_mul_cancel hd
  have hz : ((a v).num.toNat : ℚ)=((a v).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (ha v hv))
  have hr := (div_eq_iff (show ((a v).den : ℚ)≠0 by exact_mod_cast (a v).den_ne_zero)).mp
    (a v).num_div_den
  change ((m/(a v).den*(a v).num.toNat : ℕ) : ℚ)=_
  rw [Nat.cast_mul,hz,hr]
  calc
    _ = (((m/(a v).den : ℕ) : ℚ)*(a v).den)*a v := by ring
    _ = _ := by rw [←Nat.cast_mul,he]

/-- Full unweighted rungs imply the rational weighted inequality on every
finite carrier. The required degree is the mass after denominator clearing. -/
theorem smallRow_of_all_rungs {q : ℕ} (qp : 0<q) (all : ∀d,0<d → Rung q d)
    {D : CH.Digraph} {V : Finset ℕ} (safe : QFree D V q) : SmallRow q D V := by
  intro a ha live
  obtain ⟨m,z,mp,hz⟩ := integer_scale a ha
  let d := ∑v∈V,z v
  have scaled (S : Finset ℕ) (sub : S⊆V) : ((∑v∈S,z v : ℕ) : ℚ)=m*mass S a := by
    simp only [Nat.cast_sum,mass,mul_sum]
    exact sum_congr rfl (fun v hv => hz v (sub hv))
  have hd : (d : ℚ)=m*mass V a := scaled V Subset.rfl
  by_cases pos : 0<d
  · have total : (∑v∈V,q*z v)=q*d := by rw [←mul_sum]
    obtain ⟨v,hv,_,low⟩ := weighted_row_of_rung qp pos (all d pos) safe (fun i => q*z i) total
    rw [←mul_sum,←Nat.mul_add] at low
    have unscaled := Nat.le_of_mul_le_mul_left low qp
    have hr : (z v : ℚ)+(q : ℚ)*((∑u∈outN D V v,z u : ℕ) : ℚ)≤d := by exact_mod_cast unscaled
    rw [hz v hv,scaled _ outN_subset,hd] at hr
    refine ⟨v,hv,?_⟩
    rw [row,outW_eq_mass]
    apply le_of_mul_le_mul_left (a := (m : ℚ))
    · nlinarith only [hr]
    · exact_mod_cast mp
  · have zero : mass V a=0 := by
      have de : d=0 := by omega
      rw [de,Nat.cast_zero] at hd
      rcases mul_eq_zero.mp hd.symm with e | e
      · exact False.elim ((by exact_mod_cast (Nat.ne_of_gt mp) : (m : ℚ)≠0) e)
      · exact e
    obtain ⟨v,hv⟩ := live
    have allzero := mass_zero_weights ha zero
    refine ⟨v,hv,?_⟩
    rw [row,outW_eq_mass,zero,allzero v hv]
    have empty : mass (outN D V v) a=0 := sum_eq_zero (fun u hu => allzero u (outN_subset hu))
    simp [empty]

/-- Fixed-cutoff equivalence. The weighted universal premise contains exactly
the unrestricted ordinary rungs once graphs of all finite orders are allowed. -/
theorem all_rungs_iff_smallRow {q : ℕ} (qp : 0<q) :
    (∀d,0<d → Rung q d) ↔ ∀(D : CH.Digraph) (V : Finset ℕ), QFree D V q → SmallRow q D V := by
  refine ⟨fun h _ _ safe => smallRow_of_all_rungs qp h safe,?_⟩
  intro law d _ n np nd G loops deg
  by_contra missing
  obtain ⟨v,hv,small⟩ := law G (range n) (qfree_of_noShort loops missing)
    (fun _ => 1) (fun _ _ => by norm_num) ⟨0,mem_range.mpr np⟩
  simp only [row,outW_unit,mass,sum_const,card_range,nsmul_eq_mul,mul_one] at small
  have lower := Nat.mul_le_mul_left q (Compose.FloorSix.out_card deg (mem_range.mp hv))
  have impossible : 1+q*(outN G (range n) v).card≤n := by exact_mod_cast small
  change q*d≤q*(outN G (range n) v).card at lower
  omega

end LeanCH.BR.WeightedGrid

/-- info: 'LeanCH.BR.WeightedGrid.all_rungs_iff_smallRow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.WeightedGrid.all_rungs_iff_smallRow

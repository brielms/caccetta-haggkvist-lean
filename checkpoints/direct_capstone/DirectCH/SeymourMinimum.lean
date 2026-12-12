import checkpoints.direct_capstone.DirectCH.SeymourCap
import LeanCH.BR.BRFiniteDual

/-! # From literal CH to the averaged test on positive global minima

For any feasible x minimize the quadratic on its graph. If the minimizer
has a zero coordinate, pass to a smaller induced graph. Otherwise one
finite game supplies a multiplier. Only the supply of the test probability
at low positive minima remains a hypothesis of the final theorem.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone

open Finset BR.FiniteDual
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {x : V → ℝ}

def FDNMinimum (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) : Prop :=
  ∀ y : V → ℝ, (∀ i, 0 ≤ y i) → (∀ i, 1 ≤ inLoad D y i) →
    nonEdgeQuad D x ≤ nonEdgeQuad D y

theorem fdnMinimum_exists (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i) :
    ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧ (∀ i, 1 ≤ inLoad D w i) ∧ FDNMinimum D w := by
  let K := Set.Icc (0 : V → ℝ) (fun _ => 1) ∩
    ⋂ i, {y : V → ℝ | 1 ≤ inLoad D y i}
  have comp : IsCompact K := isCompact_Icc.inter_right (isClosed_iInter fun i =>
    isClosed_le continuous_const (by unfold inLoad; fun_prop))
  have cap (y : V → ℝ) (hy : ∀ i, 0 ≤ y i) (dy : ∀ i, 1 ≤ inLoad D y i) :
      (fun i => min (y i) 1) ∈ K := by
    have pos (i) := le_min (hy i) zero_le_one
    refine ⟨⟨pos, fun i => min_le_right _ _⟩, Set.mem_iInter.mpr fun i => ?_⟩
    change 1 ≤ ∑ j ∈ inN D i, min (y j) 1
    by_cases h : ∃ j ∈ inN D i, 1 ≤ y j
    · obtain ⟨j, hj, large⟩ := h
      exact (le_min large le_rfl).trans (single_le_sum (fun k _ => pos k) hj)
    push Not at h
    exact (dy i).trans_eq (sum_congr rfl fun j hj => (min_eq_left (h j hj).le).symm)
  have cont : Continuous (nonEdgeQuad D) := by
    unfold nonEdgeQuad
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    split_ifs <;> fun_prop
  obtain ⟨w, hw, least⟩ := comp.exists_isMinOn ⟨_, cap x nn dom⟩ cont.continuousOn
  refine ⟨w, hw.1.1, fun i => Set.mem_iInter.mp hw.2 i, fun y hy dy =>
    (least (cap y hy dy)).trans ?_⟩
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs
  · exact mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (hy j) zero_le_one) (hy i)
  exact le_rfl

private lemma fdn_direction (best : FDNMinimum D x) (nn : ∀ i, 0 ≤ x i)
    (dom : ∀ i, 1 ≤ inLoad D x i) {z : V → ℝ}
    (nz : ∀ i, 0 ≤ z i) (dz : ∀ i, 1 ≤ inLoad D z i) :
    nonEdgeQuad D x ≤ ∑ j, z j * nonEdgeLoad D x j := by
  let g := nonEdgeQuad D x
  let b := ∑ j, z j * nonEdgeLoad D x j
  let c := nonEdgeQuad D z
  by_contra! bad
  have bp : 0 < g - b := sub_pos.mpr bad
  let t := (g-b) / (|c-g|+1)
  have tp : 0 < t := div_pos bp (by positivity)
  have eq : t * (|c-g|+1) = g-b := div_mul_cancel₀ _ (by positivity)
  let y := fun i => x i + t * z i
  have h := best (fun i => (1+t)⁻¹ * y i)
    (fun i => mul_nonneg (by positivity) (add_nonneg (nn i) (mul_nonneg tp.le (nz i))))
    (fun i => by
      rw [inLoad_scale, inv_mul_eq_div, le_div_iff₀ (by positivity : 0 < 1+t), one_mul]
      simp only [inLoad, y, sum_add_distrib, ← mul_sum]
      exact add_le_add (dom i) (by simpa [inLoad] using mul_le_mul_of_nonneg_left (dz i) tp.le))
  rw [nonEdgeQuad_scale, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (by positivity : 0 < (1+t)^2)] at h
  have lin (i) : nonEdgeLoad D y i = nonEdgeLoad D x i + t * nonEdgeLoad D z i := by
    unfold nonEdgeLoad
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp [y]
  have q : nonEdgeQuad D y = g + 2*t*b + t^2*c := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [lin]
    unfold g c b
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad, nonEdgeQuad_eq_sum_nonEdgeLoad, two_mul,
        add_mul]
    conv_rhs =>
      arg 1
      arg 2
      arg 1
      rw [sum_mul_nonEdgeLoad_symm D x z]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold y
    ring
  have lt : t * (c-g) < 2*(g-b) := by nlinarith [le_abs_self (c-g)]
  rw [q] at h
  change g * (1+t)^2 ≤ _ at h
  nlinarith [mul_lt_mul_of_pos_left lt tp]

/-- One game gives the exact multiplier. All rows can be played because
averaging against the minimizer forces the equilibrium to use tight rows. -/
theorem fdnMinimum_kkt [Nonempty V] (best : FDNMinimum D x)
    (nn : ∀ i, 0 ≤ x i) (dom : ∀ i, 1 ≤ inLoad D x i) :
    ∃ μ : V → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 < μ i → inLoad D x i = 1) ∧
      (∀ i, outLoad D μ i ≤ nonEdgeLoad D x i) ∧
      (∀ i, 0 < x i → nonEdgeLoad D x i = outLoad D μ i) ∧
      ∑ i, μ i = nonEdgeQuad D x := by
  let g := nonEdgeQuad D x
  have gn : 0 ≤ g := nonEdgeQuad_nonneg D nn
  let M (i j : V) := nonEdgeLoad D x j - if D j i then g else 0
  have no : ¬ ∃ z ∈ BR.FiniteDual.simplex, ∀ i, row M z i < 0 := by
    rintro ⟨z, hz, bad⟩
    obtain ⟨i, _, least⟩ := exists_min_image univ (inLoad D z) univ_nonempty
    let t := inLoad D z i
    have neg : (∑ j, z j * nonEdgeLoad D x j) < g * t := by
      have r := bad i
      simp only [row, M, sub_mul, ite_mul, zero_mul, sum_sub_distrib, sub_neg] at r
      rw [show t = ∑ j ∈ inN D i, z j from rfl, inN, sum_filter, mul_sum]
      simpa only [mul_ite, mul_zero, mul_comm (z _) (nonEdgeLoad D x _)] using r
    have tp : 0 < t := pos_of_mul_pos_right (lt_of_le_of_lt
      (sum_nonneg fun j _ => mul_nonneg (hz.1 j) (show 0 ≤ nonEdgeLoad D x j from
        sum_nonneg fun k _ => by split_ifs; exact nn k; exact le_rfl)) neg) gn
    have h := fdn_direction best nn dom (z := fun i => t⁻¹ * z i)
      (fun j => mul_nonneg (inv_nonneg.mpr tp.le) (hz.1 j)) (fun j => by
        rw [inLoad_scale, inv_mul_eq_div, one_le_div tp]
        exact least j (mem_univ _))
    simp only [mul_assoc, ← mul_sum] at h
    rw [inv_mul_eq_div, le_div_iff₀ tp] at h
    exact neg.not_ge h
  obtain ⟨p, hp, hc⟩ := fair_of_no_bad M no
  let μ := fun i => p i * g
  have mn (i) := mul_nonneg (hp.1 i) gn
  have tot : ∑ i, μ i = g := by simp only [μ, ← sum_mul, hp.2, one_mul]
  have bound (j) : outLoad D μ j ≤ nonEdgeLoad D x j := by
    have r := hc j
    simp only [col, M, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_nonneg] at r
    simpa only [outLoad, outN, sum_filter, μ, mul_ite, mul_zero] using r
  have low (i) : μ i ≤ μ i * inLoad D x i := by
    simpa using mul_le_mul_of_nonneg_left (dom i) (mn i)
  have high (i) := mul_le_mul_of_nonneg_left (bound i) (nn i)
  have a := sum_le_sum (s := univ) fun i _ => low i
  have b := sum_le_sum (s := univ) fun i _ => high i
  rw [tot, sum_mul_inLoad_eq_outLoad] at a
  rw [← nonEdgeQuad_eq_sum_nonEdgeLoad] at b
  refine ⟨μ, mn, ?_, bound, ?_, tot⟩
  · intro i hi
    by_contra ne
    have lt := sum_lt_sum (fun j (_ : j ∈ univ) => low j) ⟨i, mem_univ _, by
      simpa using mul_lt_mul_of_pos_left ((dom i).lt_of_ne (Ne.symm ne)) hi⟩
    rw [tot, sum_mul_inLoad_eq_outLoad] at lt
    exact lt.not_ge b
  · intro i hi
    by_contra ne
    have lt := sum_lt_sum (fun j (_ : j ∈ univ) => high j) ⟨i, mem_univ _,
      mul_lt_mul_of_pos_left ((bound i).lt_of_ne (Ne.symm ne)) hi⟩
    rw [← nonEdgeQuad_eq_sum_nonEdgeLoad] at lt
    exact lt.not_ge a

theorem fdnMinimum_multiplier [Nonempty V] (best : FDNMinimum D x)
    (pos : ∀ i, 0 < x i) (dom : ∀ i, 1 ≤ inLoad D x i) :
    ∃ μ : V → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 < μ i → inLoad D x i = 1) ∧
      (∀ i, nonEdgeLoad D x i = outLoad D μ i) ∧ ∑ i, μ i = nonEdgeQuad D x := by
  obtain ⟨μ, mn, ht, _, eq, tot⟩ := fdnMinimum_kkt best (fun i => (pos i).le) dom
  exact ⟨μ, mn, ht, fun i => eq i (pos i), tot⟩

/-- Only global minima with positive prices below the target require a certificate.
The cap is one scalar inequality, using the multiplier from that same minimum. -/
def AveragedSeymourAtMin (q : ℕ) : Prop :=
  ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    (R : W → W → Prop) [DecidableRel R], IsQFree R q →
    ∀ w h : W → ℝ, (∀ i, 0 < w i) → (∀ i, 1 ≤ inLoad R w i) → FDNMinimum R w →
    (∀ i, 0 ≤ h i) → (∀ i, 0 < h i → inLoad R w i = 1) →
    (∀ i, nonEdgeLoad R w i = outLoad R h i) →
    (∑ i, h i) = nonEdgeQuad R w → nonEdgeQuad R w < fdnConst q →
    ∃ s : W → ℝ, (∀ i, 0 ≤ s i) ∧ (∑ i, s i = 1) ∧
      (∀ i, ((q : ℝ) - 2) * outLoad R s i ≤ nonEdgeLoad R s i) ∧
      (q : ℝ) * (∑ i, h i * inLoad R s i) ≤ ∑ i, h i

private lemma zero_deficit {q : ℕ} (dom : ∀ i, 1 ≤ inLoad D x i) :
    deficitFDN q D x = nonEdgeQuad D x := by
  have z (i) : max 0 (1 - inLoad D x i) = 0 := max_eq_left (sub_nonpos.mpr (dom i))
  simp [deficitFDN, z]

theorem fracDomNonedge_of_averagedMin {q : ℕ} (hq : 3 ≤ q) (supply : AveragedSeymourAtMin q)
    {W : Type} [Fintype W] [DecidableEq W] [Nonempty W]
    {R : W → W → Prop} [DecidableRel R] (free : IsQFree R q) :
    FracDomNonedge q R := by
  induction card : Fintype.card W using Nat.strong_induction_on generalizing W with
  | h n ih =>
    intro y ny dy
    obtain ⟨w, nn, dom, best⟩ := fdnMinimum_exists ny dy
    refine le_trans ?_ (best y ny dy)
    by_cases pos : ∀ i, 0 < w i
    · by_contra! small
      obtain ⟨h, hn, ht, eq, mass⟩ := fdnMinimum_multiplier best pos dom
      obtain ⟨s, sn, tot, sey, avg⟩ :=
        supply R free w h pos dom best hn ht eq mass small
      exact small.not_ge (fracDomNonedge_of_averagedSeymour hq nn dom hn ht sn tot
        (fun i _ => eq i) (fun i _ => sey i) avg)
    push Not at pos
    obtain ⟨z, hz⟩ := pos
    have zero := le_antisymm hz (nn z)
    let U := {i : W // i ≠ z}
    let T := fun a b : U => R a.1 b.1
    let v := fun a : U => w a.1
    have ex : ∃ i, 0 < w i := by
      by_contra! no
      have le : inLoad R w z ≤ 0 := sum_nonpos fun i _ => no i
      exact not_le_of_gt zero_lt_one ((dom z).trans le)
    obtain ⟨i, hi⟩ := ex
    let _ : Nonempty U := ⟨⟨i, by rintro rfl; exact hi.ne zero.symm⟩⟩
    have lt : Fintype.card U < n := by
      have pn : 0 < Fintype.card W := Fintype.card_pos
      unfold U
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    have dv (a : U) : 1 ≤ inLoad T v a := by
      apply (dom a.1).trans_eq
      unfold inLoad inN T v
      rw [sum_filter, sum_filter]
      rw [← sum_subtype (univ.erase z) (fun j => by simp [mem_erase])
        (fun j => if R j a.1 then w j else 0)]
      exact (sum_subset (erase_subset _ _) fun j _ hj => by
        have : j = z := by simpa using hj
        simp [this, zero]).symm
    have ft : IsQFree T q := isQFree_subtype free (fun j => j ≠ z)
    have child := ih (Fintype.card U) lt ft rfl v (fun a => nn a.1) dv
    have mono := deficitFDN_support_mono (q := q) (by omega) R z zero
    change deficitFDN q T v ≤ deficitFDN q R w at mono
    rw [zero_deficit dv, zero_deficit dom] at mono
    exact child.trans mono

/-- The only remaining premise is the averaged test on positive global minima. -/
theorem literal_CH_of_averagedMin
    (supply : ∀ q, 3 ≤ q → AveragedSeymourAtMin q) : CH.CaccettaHaggkvistConjecture := by
  apply literal_CH_of_fracDomNonedge
  intro q m hq hm R _ hf
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact fracDomNonedge_of_averagedMin hq (supply q hq) hf

end
end LeanCH.DirectCapstone

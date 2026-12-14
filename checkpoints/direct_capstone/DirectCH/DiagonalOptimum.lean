import checkpoints.direct_capstone.DirectCH.DiagonalRaw

/-! # Measuring the price of restoring a prescribed partial orientation -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.DiagonalRepair
open Finset
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D P H : V → V → Prop} {k i : ℕ}


structure Best (D : V → V → Prop) (k : ℕ) (P H : V → V → Prop) : Prop where
  ext : ClosedExt D (k - 1) H
  sub : ∀ x y, P x y → H x y
  least : ∀ J, ClosedExt D (k - 1) J → (∀ x y, P x y → J x y) → phiPsi D k H ≤ phiPsi D k J

theorem exists_best (base : ClosedExt D (k - 1) P) : ∃ H, Best D k P H := by
  classical
  let decRel : (V → V → Bool) → (V → V → Prop) := fun B a b => B a b = true
  let cands : Finset (V → V → Bool) := Finset.univ.filter fun B => ClosedExt D (k - 1) (decRel B) ∧ ∀ x y, P x y → decRel B x y
  let B0 : V → V → Bool := fun a b => decide (P a b)
  have hB0_eq : decRel B0 = P := by funext a b; simp [decRel, B0]
  have hcands_ne : cands.Nonempty :=
    ⟨B0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [hB0_eq]; exact ⟨base,fun _ _ h => h⟩⟩⟩
  obtain ⟨Bmin, hBmin_mem, hBmin_le⟩ :=
    Finset.exists_min_image cands (fun B => phiPsi D k (decRel B)) hcands_ne
  set H : V → V → Prop := decRel Bmin
  obtain ⟨hH_ext, sub⟩ : ClosedExt D (k - 1) H ∧ ∀ x y, P x y → H x y := (Finset.mem_filter.mp hBmin_mem).2
  have hH_min : ∀ H' : V → V → Prop, ClosedExt D (k - 1) H' → (∀ x y, P x y → H' x y) → phiPsi D k H ≤ phiPsi D k H' := by
    intro H' h' sub'
    let B' : V → V → Bool := fun a b => decide (H' a b)
    have hB'_eq : decRel B' = H' := by funext a b; simp [decRel, B']
    have hmem' : B' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_eq ▸ (show ClosedExt D (k - 1) H' ∧ ∀ x y, P x y → H' x y from ⟨h',sub'⟩)⟩
    simpa [H, hB'_eq] using hBmin_le B' hmem'
  refine ⟨H,hH_ext,sub,hH_min⟩

theorem Best.saturated (best : Best D k P H) : SaturatedExt D k H := by
  obtain ⟨hH_ext,sub,hH_min⟩ := best
  have hsat : SaturatedExt D k H := by
    intro u S hS
    let H' : V → V → Prop := fun a b => H a b ∨ (a = u ∧ b ∈ S)
    have hH'_ext : ClosedExt D (k - 1) H' :=
      ⟨fun v => Or.inl (hH_ext.refl v),
       fun a b hab => Or.inl (hH_ext.contains_reach a b hab),
       fun a b hab hba => by
         rcases hab with h1 | ⟨rfl, hbS⟩ <;> rcases hba with h2 | ⟨rfl, haS⟩
         · exact hH_ext.oriented a b h1 h2
         · exact absurd h1 (hS a haS)
         · exact absurd h2 (hS b hbS)
         · rfl⟩
    have hphi_le := hH_min H' hH'_ext (fun x y h => Or.inl (sub x y h))
    have hrow_u : multiRowSet H' u = multiRowSet H u ∪ S := by ext w; simp [H', mem_multiRowSet]
    have hrow_ne : ∀ v : V, v ≠ u → multiRowSet H' v = multiRowSet H v := by
      intro v hv; ext w; simp [H', hv, mem_multiRowSet]
    unfold phiPsi at hphi_le
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hphi_le
    have hsum_eq :
        ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H' v) =
        ∑ v ∈ Finset.univ.erase u, psiQ D k (multiRowSet H v) :=
      Finset.sum_congr rfl fun v hv => by rw [hrow_ne v (Finset.ne_of_mem_erase hv)]
    rw [hsum_eq, hrow_u] at hphi_le
    omega
  exact hsat

def saving (D H : V → V → Prop) (i : ℕ) (v : V) :=
  if (multiResidualSet D H i v).Nonempty then i else 0

def bill (D : V → V → Prop) (k : ℕ) (P H : V → V → Prop) (i : ℕ) (v : V) :=
  extras D k (raw D H i v) (multiRowSet P v)

theorem layer [Nontrivial V] (hk : 3 ≤ k) (free : IsQFree D (k - 1))
    (base : ClosedExt D (k - 1) P) (best : Best D k P H) (drop : Drop D k) (hi : i ≤ k - 1) :
    phiPsi D k H + (∑ v, saving D H i v) ≤ phiResidual D k H i + ∑ v, bill D k P H i v := by
  have ori := raw_oriented (i := i) hk best.ext
  have a := best.least _ (restored base ori)
    (fun x y h => mem_union_left _ (mem_multiRowSet.mpr h))
  have eq (v : V) : multiRowSet (fun x y => y ∈ restore P (raw D H i) x) v =
      restore P (raw D H i) v := by ext; simp
  unfold phiPsi at a ⊢
  simp_rw [eq] at a
  have b := restore_cost D P k ori
  have each (v : V) : psiQ D k (raw D H i v) + saving D H i v ≤
      psiQ D k (multiResidualSet D H i v) := by
    unfold saving
    split
    · next ne => exact steps hk free best.ext drop hi v ne
    next no =>
      have e := not_nonempty_iff_eq_empty.mp no
      have z : raw D H i v = ∅ := by
        unfold raw
        rw [e,closedReachLe_biUnion_singleton]
        simp
      simp [e,z]
  have c := sum_le_sum (s := univ) fun v _ => each v
  rw [sum_add_distrib] at c
  unfold phiResidual bill
  omega

theorem price [Nontrivial V] (hk : 3 ≤ k) (free : IsQFree D (k - 1))
    (base : ClosedExt D (k - 1) P) (best : Best D k P H) (drop : Drop D k) :
    (∑ i ∈ Icc 1 (k - 1), ∑ v, saving D H i v) ≤
      ∑ i ∈ Icc 1 (k - 1), ∑ v, bill D k P H i v := by
  have b := multiResidual_bcct_radius D k (k - 1) (by omega) (by omega)
    (nonAdjCount H) H rfl best.ext best.saturated
  have s := sum_le_sum (s := Icc 1 (k - 1)) fun i hi =>
    layer hk free base best drop (mem_Icc.mp hi).2
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    show (Icc 1 (k - 1)).card = k - 1 by simp] at s
  omega

end
end LeanCH.DirectCapstone.DiagonalRepair

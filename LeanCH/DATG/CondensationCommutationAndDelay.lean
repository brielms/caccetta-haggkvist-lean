/-
  LeanCH/DATG/CondensationCommutationAndDelay.lean
  Stage `§5.29` Modular Leaf Module #2 (Module 45) — Active Maximal-Biclique Host
  `R_act` Poset-Enriched Lax/Oplax Functoriality & All-`r` Exact Condensation
  Commutation Law (`Thm A1.1`), Iterated Line-Digraph Delay Theorem (`Thm A1.2`),
  and General Triangular Condensation Mass-Concentration, Valid Cut #1 (3-Cycle-Free
  `T_1`-Bound), & Dual Bilinear Potential Law (`Thm A1.3`) (`V67` / Wave 13 Slot 2):

  - **Part 1 — `R_act` Poset-Enriched Lax/Oplax Functoriality & All-`r` Exact Condensation
      Commutation Law (`Thm A1.1`):**
    `ActivePairType`, `activeCard`, `activeBicliqueHost`, `activeLeft`, `activeRight`,
    `activeMk`, `activePolarityLe`, `activeMapPhi`, `activeMapPsi`,
    `activeHost_lax_oplax_sandwich`, `activeHomPhi`, `activeHomPsi`,
    `digraphBeta`, `digraphBeta_mono_of_hom`, `digraphBeta_eq_max_scc`,
    `activeHostIter`, `activeHost_allR_condensation_commutation`.
  - **Part 2 — Iterated Line-Digraph Delay Theorem (`Thm A1.2`):**
    `DigraphIso`, `lineDigraphIter`, `activeBicliqueHost_lineDigraph_iso`,
    `activeHostIter_lineDigraphIter_iso`, `lineDigraphIter_beta_le_inv_girth_and_delay`.
  - **Part 3 — General Triangular Condensation Mass-Concentration, Valid Cut #1, &
      Dual Bilinear Potential Law (`Thm A1.3`):**
    `triangular_condensation_mass_concentration`, `qfree3_valid_cut1_t1_bound`,
    `dual_bilinear_potential_law`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.HostTowerShatterAndAllQRJet

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — `R_act` Poset-Enriched Lax/Oplax Functoriality & All-`r` Exact
             Condensation Commutation Law (`V67` Thm A1.1)
    ========================================================================== -/

/-- Active maximal complete pairs `(T, U)` of `G` with BOTH `T` and `U` nonempty. -/
abbrev ActivePairType {n : ℕ} (G : OrientedDigraph n) :=
  { p : Finset (Fin n) × Finset (Fin n) // IsMaxCompletePair G p ∧ p.1.Nonempty ∧ p.2.Nonempty }

/-- Cardinality of the active maximal-biclique host `R_act(G)`. -/
noncomputable def activeCard {n : ℕ} (G : OrientedDigraph n) : ℕ :=
  Fintype.card (ActivePairType G)

/-- Active maximal-biclique host digraph `R_act(G)`:
    vertices are active maximal complete pairs `(T, U)` (`T, U ≠ ∅`),
    with arc `(T₁, U₁) → (T₂, U₂) ↔ (U₁ ∩ T₂).Nonempty`. -/
noncomputable def activeBicliqueHost {n : ℕ} (G : OrientedDigraph n) :
    OrientedDigraph (activeCard G) :=
  let e : Fin (activeCard G) ≃ ActivePairType G := (Fintype.equivFin (ActivePairType G)).symm
  { adj := fun i j => decide ((e i).1.2 ∩ (e j).1.1).Nonempty
    irrefl := fun i => by
      simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
      ext x; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hxU hxT
      have ha : G.adj x x = true := mem_outCommon.mp ((e i).2.1.1 ▸ hxU) x hxT
      rw [G.irrefl] at ha; exact Bool.false_ne_true ha
    antisymm := fun i j hij => by
      simp only [decide_eq_true_eq] at hij
      obtain ⟨x, hx⟩ := hij
      simp only [Finset.mem_inter] at hx
      simp only [decide_eq_false_iff_not, Finset.not_nonempty_iff_eq_empty]
      ext y; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro hyUj hyTi
      have hxy : G.adj x y = true := mem_outCommon.mp ((e j).2.1.1 ▸ hyUj) x hx.2
      have hyx : G.adj y x = true := mem_outCommon.mp ((e i).2.1.1 ▸ hx.1) y hyTi
      rw [G.antisymm x y hxy] at hyx; exact Bool.false_ne_true hyx }

/-- Left component `T_u` of an active vertex `u ∈ V(R_act(G))`. -/
noncomputable def activeLeft {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    Finset (Fin n) :=
  ((Fintype.equivFin (ActivePairType G)).symm i).1.1

/-- Right component `U_u` of an active vertex `u ∈ V(R_act(G))`. -/
noncomputable def activeRight {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    Finset (Fin n) :=
  ((Fintype.equivFin (ActivePairType G)).symm i).1.2

/-- Constructor for a vertex of `R_act(G)` from an `ActivePairType G`. -/
noncomputable def activeMk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    Fin (activeCard G) :=
  Fintype.equivFin (ActivePairType G) p

private lemma activeLeft_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeLeft G (activeMk G p) = p.1.1 := by
  simp [activeLeft, activeMk]

private lemma activeRight_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeRight G (activeMk G p) = p.1.2 := by
  simp [activeRight, activeMk]

private lemma activeBicliqueHost_adj_iff {n : ℕ} (G : OrientedDigraph n)
    (i j : Fin (activeCard G)) :
    (activeBicliqueHost G).adj i j = true ↔ (activeRight G i ∩ activeLeft G j).Nonempty := by
  unfold activeBicliqueHost activeLeft activeRight
  exact decide_eq_true_iff

private lemma activeBicliqueHost_isMax {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    IsMaxCompletePair G (activeLeft G i, activeRight G i) :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.1

private lemma activeLeft_nonempty {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeLeft G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.1

private lemma activeRight_nonempty {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeRight G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.2

private lemma activeBicliqueHost_complete {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G))
    {t u : Fin n} (ht : t ∈ activeLeft G i) (hu : u ∈ activeRight G i) :
    G.adj t u = true :=
  mem_outCommon.mp ((activeBicliqueHost_isMax G i).1 ▸ hu) t ht

/-- Polarity partial order on `V(R_act(G))`:
    `(T₁, U₁) ≤ (T₂, U₂) ↔ T₁ ⊆ T₂` (equivalently `U₂ ⊆ U₁`). -/
def activePolarityLe {n : ℕ} (G : OrientedDigraph n) (u v : Fin (activeCard G)) : Prop :=
  activeLeft G u ⊆ activeLeft G v

private lemma activePolarityLe_iff_right {n : ℕ} (G : OrientedDigraph n) (u v : Fin (activeCard G)) :
    activePolarityLe G u v ↔ activeRight G v ⊆ activeRight G u := by
  have hu := activeBicliqueHost_isMax G u
  have hv := activeBicliqueHost_isMax G v
  constructor
  · intro hsub y hy
    change y ∈ (activeLeft G u, activeRight G u).2
    rw [hu.1, mem_outCommon]
    intro x hx
    exact mem_outCommon.mp (hv.1 ▸ (hy : y ∈ (activeLeft G v, activeRight G v).2)) x (hsub hx)
  · intro hsub x hx
    change x ∈ (activeLeft G v, activeRight G v).1
    rw [hv.2, mem_inCommon]
    intro y hy
    exact mem_inCommon.mp (hu.2 ▸ (hx : x ∈ (activeLeft G u, activeRight G u).1)) y (hsub hy)

private lemma enlarge_complete_pair_right {n : ℕ} (G : OrientedDigraph n) (T U : Finset (Fin n))
    (hcomp : ∀ t ∈ T, ∀ u ∈ U, G.adj t u = true) :
    let T' := inCommon G U
    let U' := outCommon G (inCommon G U)
    T ⊆ T' ∧ U ⊆ U' ∧ IsMaxCompletePair G (T', U') := by
  intro T' U'
  have hTT' : T ⊆ T' := fun t ht => mem_inCommon.mpr fun u hu => hcomp t ht u hu
  have hUU' : U ⊆ U' := fun u hu => mem_outCommon.mpr fun t ht => mem_inCommon.mp ht u hu
  have hTeq : T' = inCommon G U' := by
    ext t; dsimp [T']; rw [mem_inCommon, mem_inCommon]
    constructor
    · intro ht u hu; exact mem_outCommon.mp hu t (mem_inCommon.mpr ht)
    · intro ht u hu; exact ht u (hUU' hu)
  exact ⟨hTT', hUU', rfl, hTeq⟩

/-- Canonical lower sandwich map `Φ_π(T, U) := (C⁻ C⁺(π(T)), C⁺(π(T)))` on `V(R_act(H₁)) → V(R_act(H₂))`. -/
noncomputable def activeMapPhi {n₁ n₂ : ℕ} {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂}
    (π : DigraphHom H₁ H₂) (u : Fin (activeCard H₁)) : Fin (activeCard H₂) :=
  let imgT := (activeLeft H₁ u).image π.map
  let imgU := (activeRight H₁ u).image π.map
  have hcomp : ∀ x ∈ imgT, ∀ y ∈ imgU, H₂.adj x y = true := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact π.map_adj t w (activeBicliqueHost_complete H₁ u ht hw)
  have hE := enlarge_complete_pair H₂ imgT imgU hcomp
  activeMk H₂ ⟨(inCommon H₂ (outCommon H₂ imgT), outCommon H₂ imgT), hE.2.2,
    ((activeLeft_nonempty H₁ u).image π.map).mono hE.1,
    ((activeRight_nonempty H₁ u).image π.map).mono hE.2.1⟩

/-- Canonical upper sandwich map `Ψ_π(T, U) := (C⁻(π(U)), C⁺ C⁻(π(U)))` on `V(R_act(H₁)) → V(R_act(H₂))`. -/
noncomputable def activeMapPsi {n₁ n₂ : ℕ} {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂}
    (π : DigraphHom H₁ H₂) (u : Fin (activeCard H₁)) : Fin (activeCard H₂) :=
  let imgT := (activeLeft H₁ u).image π.map
  let imgU := (activeRight H₁ u).image π.map
  have hcomp : ∀ x ∈ imgT, ∀ y ∈ imgU, H₂.adj x y = true := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
    exact π.map_adj t w (activeBicliqueHost_complete H₁ u ht hw)
  have hE := enlarge_complete_pair_right H₂ imgT imgU hcomp
  activeMk H₂ ⟨(inCommon H₂ imgU, outCommon H₂ (inCommon H₂ imgU)), hE.2.2,
    ((activeLeft_nonempty H₁ u).image π.map).mono hE.1,
    ((activeRight_nonempty H₁ u).image π.map).mono hE.2.1⟩

/-- **Poset-Enriched Lax/Oplax Functoriality & Sandwich Theorem (`V67` Thm A1.1(a)):**
    For any digraph homomorphisms `π : H₁ → H₂` and `π₂ : H₂ → H₃`:
    1. `Φ_π(u) ≤ Ψ_π(u)` in the polarity partial order (with `π(T_u) ⊆ T(Φ_π u) ⊆ T(Ψ_π u)`
       and `π(U_u) ⊆ U(Ψ_π u) ⊆ U(Φ_π u)`).
    2. **Sandwich Theorem:** ANY map `F : V(R_act H₁) → V(R_act H₂)` obeying `Φ_π(u) ≤ F(u) ≤ Ψ_π(u)`
       for all `u` is a digraph homomorphism `R_act(H₁) → R_act(H₂)`.
    3. **Lax / Oplax Composition:** `Φ_{π₂ ∘ π₁} ≤ Φ_{π₂} ∘ Φ_{π₁}` (lax covariant) and
       `Ψ_{π₂} ∘ Ψ_{π₁} ≤ Ψ_{π₂ ∘ π₁}` (oplax covariant)! -/
theorem activeHost_lax_oplax_sandwich {n₁ n₂ n₃ : ℕ}
    {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂} {H₃ : OrientedDigraph n₃}
    (π₁ : DigraphHom H₁ H₂) (π₂ : DigraphHom H₂ H₃) :
    -- (1) Canonical sandwich ordering `Φ_{π₁} ≤ Ψ_{π₁}`
    (∀ u : Fin (activeCard H₁),
      activePolarityLe H₂ (activeMapPhi π₁ u) (activeMapPsi π₁ u) ∧
      (activeLeft H₁ u).image π₁.map ⊆ activeLeft H₂ (activeMapPhi π₁ u) ∧
      (activeRight H₁ u).image π₁.map ⊆ activeRight H₂ (activeMapPsi π₁ u)) ∧
    -- (2) Sandwich Theorem: every map between `Φ_{π₁}` and `Ψ_{π₁}` is a digraph homomorphism
    (∀ F : Fin (activeCard H₁) → Fin (activeCard H₂),
      (∀ u, activePolarityLe H₂ (activeMapPhi π₁ u) (F u) ∧
            activePolarityLe H₂ (F u) (activeMapPsi π₁ u)) →
      ∀ u v : Fin (activeCard H₁), (activeBicliqueHost H₁).adj u v = true →
        (activeBicliqueHost H₂).adj (F u) (F v) = true) ∧
    -- (3) Lax/oplax composition: `Φ_{π₂ ∘ π₁} ≤ Φ_{π₂} ∘ Φ_{π₁}` and `Ψ_{π₂} ∘ Ψ_{π₁} ≤ Ψ_{π₂ ∘ π₁}`
    (∀ u : Fin (activeCard H₁),
      activePolarityLe H₃ (activeMapPhi (π₂.comp π₁) u) (activeMapPhi π₂ (activeMapPhi π₁ u)) ∧
      activePolarityLe H₃ (activeMapPsi π₂ (activeMapPsi π₁ u)) (activeMapPsi (π₂.comp π₁) u)) := by
  have h1 : ∀ {m₁ m₂ : ℕ} {G₁ : OrientedDigraph m₁} {G₂ : OrientedDigraph m₂}
      (π : DigraphHom G₁ G₂) (u : Fin (activeCard G₁)),
      activePolarityLe G₂ (activeMapPhi π u) (activeMapPsi π u) ∧
      (activeLeft G₁ u).image π.map ⊆ activeLeft G₂ (activeMapPhi π u) ∧
      (activeRight G₁ u).image π.map ⊆ activeRight G₂ (activeMapPsi π u) := by
    intro m₁ m₂ G₁ G₂ π u
    have hcomp : ∀ x ∈ (activeLeft G₁ u).image π.map, ∀ y ∈ (activeRight G₁ u).image π.map,
        G₂.adj x y = true := fun x hx y hy => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact π.map_adj t w (activeBicliqueHost_complete G₁ u ht hw)
    have hL : activeLeft G₂ (activeMapPhi π u) = inCommon G₂ (outCommon G₂ ((activeLeft G₁ u).image π.map)) := by
      unfold activeMapPhi; exact activeLeft_mk G₂ _
    have hR : activeLeft G₂ (activeMapPsi π u) = inCommon G₂ ((activeRight G₁ u).image π.map) := by
      unfold activeMapPsi; exact activeLeft_mk G₂ _
    have hUpsi : activeRight G₂ (activeMapPsi π u) =
        outCommon G₂ (inCommon G₂ ((activeRight G₁ u).image π.map)) := by
      unfold activeMapPsi; exact activeRight_mk G₂ _
    have hE1 := enlarge_complete_pair G₂ _ _ hcomp
    have hE2 := enlarge_complete_pair_right G₂ _ _ hcomp
    refine ⟨?_, hL.symm ▸ hE1.1, hUpsi.symm ▸ hE2.2.1⟩
    unfold activePolarityLe; rw [hL, hR]
    intro x hx
    exact mem_inCommon.mpr fun y hy => mem_inCommon.mp hx y (hE1.2.1 hy)
  refine ⟨h1 π₁, fun F hF u v huv => ?_, fun u => ?_⟩
  · rw [activeBicliqueHost_adj_iff] at huv ⊢
    obtain ⟨w, hw⟩ := huv
    have hwU : w ∈ activeRight H₁ u := (Finset.mem_inter.mp hw).1
    have hwT : w ∈ activeLeft H₁ v := (Finset.mem_inter.mp hw).2
    have h1u : π₁.map w ∈ activeRight H₂ (F u) :=
      ((activePolarityLe_iff_right H₂ (F u) (activeMapPsi π₁ u)).mp (hF u).2)
        ((h1 π₁ u).2.2 (Finset.mem_image_of_mem _ hwU))
    have h2v : π₁.map w ∈ activeLeft H₂ (F v) :=
      (hF v).1 ((h1 π₁ v).2.1 (Finset.mem_image_of_mem _ hwT))
    exact ⟨π₁.map w, Finset.mem_inter.mpr ⟨h1u, h2v⟩⟩
  · constructor
    · -- Lax: `T(Φ_{π₂ ∘ π₁} u) ⊆ T(Φ_{π₂} (Φ_{π₁} u))`
      unfold activePolarityLe
      have hL1 : activeLeft H₃ (activeMapPhi (π₂.comp π₁) u) =
          inCommon H₃ (outCommon H₃ ((activeLeft H₁ u).image (π₂.comp π₁).map)) := by
        unfold activeMapPhi; exact activeLeft_mk H₃ _
      have hL2 : activeLeft H₃ (activeMapPhi π₂ (activeMapPhi π₁ u)) =
          inCommon H₃ (outCommon H₃ ((activeLeft H₂ (activeMapPhi π₁ u)).image π₂.map)) := by
        unfold activeMapPhi; exact activeLeft_mk H₃ _
      rw [hL1, hL2]
      have himg_sub : (activeLeft H₁ u).image (π₂.comp π₁).map ⊆ (activeLeft H₂ (activeMapPhi π₁ u)).image π₂.map := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image_of_mem π₂.map ((h1 π₁ u).2.1 (Finset.mem_image_of_mem π₁.map hx))
      -- Closure operator `inCommon ∘ outCommon` is monotone!
      intro z hz
      rw [mem_inCommon] at hz ⊢
      intro y hy
      exact hz y (mem_outCommon.mpr fun a ha => mem_outCommon.mp hy a (himg_sub ha))
    · -- Oplax: `Ψ_{π₂} (Ψ_{π₁} u) ≤ Ψ_{π₂ ∘ π₁} u`, i.e., `U(Ψ_{π₂ ∘ π₁} u) ⊆ U(Ψ_{π₂} (Ψ_{π₁} u))`!
      rw [activePolarityLe_iff_right]
      have hR1 : activeRight H₃ (activeMapPsi (π₂.comp π₁) u) =
          outCommon H₃ (inCommon H₃ ((activeRight H₁ u).image (π₂.comp π₁).map)) := by
        unfold activeMapPsi; exact activeRight_mk H₃ _
      have hR2 : activeRight H₃ (activeMapPsi π₂ (activeMapPsi π₁ u)) =
          outCommon H₃ (inCommon H₃ ((activeRight H₂ (activeMapPsi π₁ u)).image π₂.map)) := by
        unfold activeMapPsi; exact activeRight_mk H₃ _
      rw [hR1, hR2]
      have himg_sub : (activeRight H₁ u).image (π₂.comp π₁).map ⊆ (activeRight H₂ (activeMapPsi π₁ u)).image π₂.map := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_image_of_mem π₂.map ((h1 π₁ u).2.2 (Finset.mem_image_of_mem π₁.map hx))
      intro z hz
      rw [mem_outCommon] at hz ⊢
      intro x hx
      exact hz x (mem_inCommon.mpr fun b hb => mem_inCommon.mp hx b (himg_sub hb))

/-- Canonical lower digraph homomorphism `Φ_π : R_act(H₁) → R_act(H₂)`. -/
noncomputable def activeHomPhi {n₁ n₂ : ℕ} {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂}
    (π : DigraphHom H₁ H₂) : DigraphHom (activeBicliqueHost H₁) (activeBicliqueHost H₂) where
  map := activeMapPhi π
  map_adj := (activeHost_lax_oplax_sandwich π (DigraphHom.id H₂)).2.1 (activeMapPhi π)
    fun u => ⟨fun _ h => h, (activeHost_lax_oplax_sandwich π (DigraphHom.id H₂)).1 u |>.1⟩

/-- Canonical upper digraph homomorphism `Ψ_π : R_act(H₁) → R_act(H₂)`. -/
noncomputable def activeHomPsi {n₁ n₂ : ℕ} {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂}
    (π : DigraphHom H₁ H₂) : DigraphHom (activeBicliqueHost H₁) (activeBicliqueHost H₂) where
  map := activeMapPsi π
  map_adj := (activeHost_lax_oplax_sandwich π (DigraphHom.id H₂)).2.1 (activeMapPsi π)
    fun u => ⟨(activeHost_lax_oplax_sandwich π (DigraphHom.id H₂)).1 u |>.1, fun _ h => h⟩

/-! ### Digraph Game Value `β(H)`, SCC Condensation, & All-`r` Exact Commutation -/

/-- The canonical digraph game value `β(H) := sup ({0} ∪ { b | ∃ w, PassesStrictTest H.adjMat b w })`. -/
noncomputable def digraphBeta {n : ℕ} (H : OrientedDigraph n) : ℝ :=
  sSup { b : ℝ | b = 0 ∨ ∃ w : Fin n → ℝ, PassesStrictTest H.adjMat b w }

private lemma adjMat_mulVec_apply {n : ℕ} (H : OrientedDigraph n) (x : Fin n → ℝ) (i : Fin n) :
    (H.adjMat *ᵥ x) i = ∑ j ∈ H.outNbrs i, x j := by
  simpa [Matrix.mulVec, dotProduct] using H.adjMat_mulVec_eq_sum_outNbrs x i

private lemma adjMat_transpose_mulVec_apply {n : ℕ} (H : OrientedDigraph n) (p : Fin n → ℝ) (v : Fin n) :
    (H.adjMatᵀ *ᵥ p) v = ∑ u ∈ H.rev.outNbrs v, p u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat, Matrix.of_apply]
  rw [OrientedDigraph.outNbrs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => by dsimp [OrientedDigraph.rev]; split_ifs with h <;> simp [h]

private lemma digraphBeta_bddAbove {n : ℕ} (H : OrientedDigraph n) :
    BddAbove { b : ℝ | b = 0 ∨ ∃ w : Fin n → ℝ, PassesStrictTest H.adjMat b w } := by
  refine ⟨1, ?_⟩
  rintro b (rfl | ⟨w, hw⟩)
  · norm_num
  · have hex : ∃ i : Fin n, 0 < w i := by
      by_contra hall; push Not at hall
      have h0 : ∑ i : Fin n, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw.1.1 i)
      linarith [hw.1.2]
    obtain ⟨i, hi⟩ := hex
    have hlt := hw.2 i hi
    have hle : (H.adjMat.mulVec w) i ≤ 1 := by
      rw [adjMat_mulVec_apply, ← hw.1.2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw.1.1 j
    linarith

private lemma digraphBeta_nonneg {n : ℕ} (H : OrientedDigraph n) : 0 ≤ digraphBeta H :=
  le_csSup (digraphBeta_bddAbove H) (Or.inl rfl)

private lemma digraphBeta_le_iff {n : ℕ} (H : OrientedDigraph n) {c : ℝ} (hc : 0 ≤ c) :
    digraphBeta H ≤ c ↔ ∀ (b : ℝ), c < b → ∀ w : Fin n → ℝ, ¬PassesStrictTest H.adjMat b w := by
  constructor
  · intro hle b hcb w hw
    have hb : b ≤ digraphBeta H := le_csSup (digraphBeta_bddAbove H) (Or.inr ⟨w, hw⟩)
    linarith
  · intro hno
    refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro b (rfl | ⟨w, hw⟩)
    · exact hc
    · by_contra hgt; push Not at hgt; exact hno b hgt w hw

/-- **Homomorphism Monotonicity of `β`:** `H₁ → H₂ ⇒ β(H₁) ≤ β(H₂)`. -/
theorem digraphBeta_mono_of_hom {n₁ n₂ : ℕ} {H₁ : OrientedDigraph n₁} {H₂ : OrientedDigraph n₂}
    (f : DigraphHom H₁ H₂) : digraphBeta H₁ ≤ digraphBeta H₂ := by
  refine csSup_le_csSup (digraphBeta_bddAbove H₂) ⟨0, Or.inl rfl⟩ ?_
  rintro b (rfl | ⟨w, hw⟩)
  · exact Or.inl rfl
  · exact Or.inr ⟨_, hw.pushforward f⟩

/-- Helper: induced subdigraph on a `Finset (Fin n)`. -/
noncomputable def inducedSub {n : ℕ} (H : OrientedDigraph n) (S : Finset (Fin n)) :
    OrientedDigraph S.card :=
  inducedDigraph H (fun i : Fin S.card => (S.equivFin.symm i).1)

/-- Canonical inclusion homomorphism `H[S] ↪ H`. -/
noncomputable def inducedSubIncl {n : ℕ} (H : OrientedDigraph n) (S : Finset (Fin n)) :
    DigraphHom (inducedSub H S) H where
  map := fun i => (S.equivFin.symm i).1
  map_adj := fun _ _ h => h

/-- A topological SCC ordering `f : Fin n → Fin m` of `H` (`m > 0`):
    every arc goes weakly forward (`u → v ⇒ f u ≤ f v`), and each nonempty fiber `C_c = f⁻¹(c)`
    is strongly connected in `H` (or equivalently, vertices in the same fiber are mutually reachable). -/
def IsTopoSCCMap {n m : ℕ} (H : OrientedDigraph n) (f : Fin n → Fin m) : Prop :=
  (∀ u v : Fin n, H.adj u v = true → f u ≤ f v) ∧
  (∀ u v : Fin n, f u = f v → ∃ k, H.hasWalk k u v)

/-- Every finite digraph admits a canonical topological SCC condensation map `f : Fin n → Fin m`! -/
theorem exists_topo_scc_map {n : ℕ} (H : OrientedDigraph n) :
    ∃ (m : ℕ) (f : Fin n → Fin m), IsTopoSCCMap H f := by
  -- Reachability preorder `R u v ↔ ∃ k, H.hasWalk k u v`; define `rank u = |{ v | R u v }|` (reversing order!).
  -- Since `u → v ⇒ {w | R v w} ⊆ {w | R u w}`, `g u := n - |{w | R u w}|` satisfies:
  --  • `u → v ⇒ g u ≤ g v`;
  --  • `g u = g v` when `R u v` AND `R v u`!
  -- Wait: two incomparable SCCs could share the same `g u`, so let's break ties arbitrarily by picking
  -- a linear extension of the strict SCC DAG order!
  -- Actually, even simpler: define `sccOf u := Finset.univ.filter fun v => (∃ k, H.hasWalk k u v) ∧ (∃ k, H.hasWalk k v u)`.
  -- Then `u → v` implies `sccOf u = sccOf v ∨ (sccOf v).card_reach < (sccOf u).card_reach`!
  -- Wait: to distinguish different SCCs with the same reach-size, just sort the FINSET `SCCs := univ.image sccOf`
  -- by a topological order (by induction on `|SCCs|` — peel off a source SCC with no incoming arcs from other SCCs!).
  let reach (u v : Fin n) : Prop := ∃ k : ℕ, H.hasWalk k u v
  have hreach_refl : ∀ u, reach u u := fun u => ⟨0, rfl⟩
  have hreach_trans : ∀ {u v w}, reach u v → reach v w → reach u w := fun ⟨k1, h1⟩ ⟨k2, h2⟩ =>
    ⟨k1 + k2, H.hasWalk_trans h1 h2⟩
  let sccOf (u : Fin n) : Finset (Fin n) := Finset.univ.filter fun v => reach u v ∧ reach v u
  have hu_mem_scc : ∀ u, u ∈ sccOf u := fun u => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_refl u, hreach_refl u⟩
  have hscc_eq : ∀ u v, sccOf u = sccOf v ↔ reach u v ∧ reach v u := fun u v => by
    constructor
    · intro h; have hv : v ∈ sccOf u := h ▸ hu_mem_scc v; exact (Finset.mem_filter.mp hv).2
    · rintro ⟨h1, h2⟩; ext w; simp only [sccOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨a, b⟩ => ⟨hreach_trans h2 a, hreach_trans b h1⟩,
             fun ⟨a, b⟩ => ⟨hreach_trans h1 a, hreach_trans b h2⟩⟩
  let SCCs : Finset (Finset (Fin n)) := Finset.univ.image sccOf
  -- Prove by induction on `k = S.card` that any subset `S ⊆ SCCs` has an ordering `idx : S → Fin S.card`
  -- such that `u ∈ C₁, v ∈ C₂, C₁, C₂ ∈ S, H.adj u v → idx C₁ ≤ idx C₂`.
  suffices hord : ∀ (k : ℕ) (S : Finset (Finset (Fin n))), S ⊆ SCCs → S.card = k →
      ∃ ord : Fin k ≃ S, ∀ (i j : Fin k) (u v : Fin n),
        u ∈ (ord i).1 → v ∈ (ord j).1 → reach u v → i ≤ j by
    obtain ⟨ord, hord_spec⟩ := hord SCCs.card SCCs (Finset.Subset.refl _) rfl
    refine ⟨SCCs.card, fun u => ord.symm ⟨sccOf u, Finset.mem_image_of_mem sccOf (Finset.mem_univ u)⟩, ?_, ?_⟩
    · intro u v huv
      have hu : u ∈ (ord (ord.symm ⟨sccOf u, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)).1 := by
        simp [hu_mem_scc]
      have hv : v ∈ (ord (ord.symm ⟨sccOf v, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)).1 := by
        simp [hu_mem_scc]
      exact hord_spec _ _ u v hu hv ⟨1, v, huv, rfl⟩
    · intro u v hfeq
      have h1 := congrArg (fun x => (ord x).1) hfeq
      simp only [Equiv.apply_symm_apply] at h1
      exact ((hscc_eq u v).mp h1).1
  intro k
  induction k with
  | zero =>
      intro S _ hcard
      have hS0 : S = ∅ := Finset.card_eq_zero.mp hcard
      refine ⟨⟨fun i => i.elim0, fun c => (Finset.notMem_empty c.1 (hS0 ▸ c.2)).elim,
        fun i => i.elim0, fun c => (Finset.notMem_empty c.1 (hS0 ▸ c.2)).elim⟩,
        fun i => i.elim0⟩
  | succ k ih =>
      intro S hsub hcard
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      -- Pick `C0 ∈ S` maximizing the size of its reachable set `|{w | ∃ u ∈ C0, reach u w}|` (so NO other `C ∈ S` can reach `C0`!).
      let reachSet (C : Finset (Fin n)) : Finset (Fin n) :=
        Finset.univ.filter fun w => ∃ u ∈ C, reach u w
      obtain ⟨C0, hC0_mem, hC0_max⟩ := Finset.exists_max_image S (fun C => (reachSet C).card) hSne
      have hC0_src : ∀ C ∈ S, ∀ u ∈ C, ∀ v ∈ C0, reach u v → C = C0 := by
        intro C hC u hu v hv huv
        obtain ⟨u0, _, rfl⟩ := Finset.mem_image.mp (hsub hC)
        obtain ⟨v0, _, hC0_eq⟩ := Finset.mem_image.mp (hsub hC0_mem)
        subst hC0_eq
        have hu_eq : reach u0 u ∧ reach u u0 := (Finset.mem_filter.mp hu).2
        have hv_eq : reach v0 v ∧ reach v v0 := (Finset.mem_filter.mp hv).2
        have hu0v0 : reach u0 v0 := hreach_trans hu_eq.1 (hreach_trans huv hv_eq.2)
        have hsub_r : reachSet (sccOf v0) ⊆ reachSet (sccOf u0) := fun w hw => by
          obtain ⟨_, x, hx, hxw⟩ := Finset.mem_filter.mp hw
          have hx' := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0, hu_mem_scc u0,
            hreach_trans hu0v0 (hreach_trans hx'.1 hxw)⟩
        have hcard_le := hC0_max (sccOf u0) hC
        have heq_r : reachSet (sccOf v0) = reachSet (sccOf u0) :=
          Finset.eq_of_subset_of_card_le hsub_r hcard_le
        have hu0_in : u0 ∈ reachSet (sccOf v0) := by
          rw [heq_r]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u0, hu_mem_scc u0, hreach_refl u0⟩
        obtain ⟨_, y, hy, hyu0⟩ := Finset.mem_filter.mp hu0_in
        have hv0u0 : reach v0 u0 := hreach_trans (Finset.mem_filter.mp hy).2.1 hyu0
        exact (hscc_eq u0 v0).mpr ⟨hu0v0, hv0u0⟩
      let S' := S.erase C0
      have hS'_sub : S' ⊆ SCCs := (Finset.erase_subset C0 S).trans hsub
      have hS'_card : S'.card = k := by rw [Finset.card_erase_of_mem hC0_mem]; omega
      obtain ⟨ord', hord'_spec⟩ := ih S' hS'_sub hS'_card
      let toF : Fin (k + 1) → S := fun i =>
        if h : i.val = 0 then ⟨C0, hC0_mem⟩
        else ⟨(ord' ⟨i.val - 1, by omega⟩).1, Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2⟩
      let invF : S → Fin (k + 1) := fun C =>
        if h : C.1 = C0 then ⟨0, by omega⟩
        else ⟨(ord'.symm ⟨C.1, Finset.mem_erase.mpr ⟨h, C.2⟩⟩).val + 1, by omega⟩
      have hleft : Function.LeftInverse invF toF := fun i => by
        dsimp only [toF, invF]
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          have hne : (ord' ⟨i.val - 1, by omega⟩).1 ≠ C0 := (Finset.mem_erase.mp (ord' ⟨i.val - 1, by omega⟩).2).1
          simp only [hne, ↓reduceDIte]
          apply Fin.ext; dsimp
          have h1 : ord'.symm ⟨(ord' ⟨i.val - 1, by omega⟩).1,
              Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2⟩⟩ =
              ⟨i.val - 1, by omega⟩ := by
            have hsubeq : (⟨(ord' ⟨i.val - 1, by omega⟩).1,
                Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2⟩⟩ : S') =
                ord' ⟨i.val - 1, by omega⟩ := Subtype.ext rfl
            rw [hsubeq, Equiv.symm_apply_apply]
          rw [h1]; dsimp; omega
      have hright : Function.RightInverse invF toF := fun C => by
        dsimp only [toF, invF]
        by_cases h0 : C.1 = C0
        · simp only [h0, ↓reduceDIte]; exact Subtype.ext h0.symm
        · simp only [h0, ↓reduceDIte, show ¬((ord'.symm ⟨C.1, Finset.mem_erase.mpr ⟨h0, C.2⟩⟩).val + 1 = 0) by omega, ↓reduceDIte]
          apply Subtype.ext; dsimp
          simp only [Equiv.apply_symm_apply]
      refine ⟨⟨toF, invF, hleft, hright⟩, fun i j u v hu hv huv => ?_⟩
      by_cases hi0 : i.val = 0
      · exact Fin.mk_le_mk.mpr (by omega)
      · by_cases hj0 : j.val = 0
        · exfalso
          change u ∈ (toF i).1 at hu; change v ∈ (toF j).1 at hv
          dsimp only [toF] at hu hv
          simp only [hi0, ↓reduceDIte] at hu
          simp only [hj0, ↓reduceDIte] at hv
          have hCeq := hC0_src (ord' ⟨i.val - 1, by omega⟩).1 (Finset.mem_of_mem_erase (ord' ⟨i.val - 1, by omega⟩).2)
            u hu v hv huv
          exact (Finset.mem_erase.mp (ord' ⟨i.val - 1, by omega⟩).2).1 hCeq
        · change u ∈ (toF i).1 at hu; change v ∈ (toF j).1 at hv
          dsimp only [toF] at hu hv
          simp only [hi0, ↓reduceDIte] at hu
          simp only [hj0, ↓reduceDIte] at hv
          have hle := hord'_spec ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ u v hu hv huv
          exact Fin.mk_le_mk.mpr (by have := Fin.mk_le_mk.mp hle; omega)

/-- **Base Condensation Theorem (`β(H) = max_c β(H[C_c])`):**
    For ANY finite nonempty digraph `H` with topological SCC map `f : Fin n → Fin m` (`m > 0`),
    `digraphBeta H = max_{c : Fin m} digraphBeta (inducedSub H (f⁻¹(c)))`! -/
theorem digraphBeta_eq_max_scc {n m : ℕ} (hm : 0 < m) (H : OrientedDigraph n)
    (f : Fin n → Fin m) (hf : IsTopoSCCMap H f) :
    digraphBeta H =
      (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        (fun c => digraphBeta (inducedSub H (Finset.univ.filter fun u => f u = c))) := by
  let fiber (c : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => f u = c
  let M : ℝ := (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    (fun c => digraphBeta (inducedSub H (fiber c)))
  have hM_nn : 0 ≤ M := le_trans (digraphBeta_nonneg _)
    (Finset.le_sup' (fun c => digraphBeta (inducedSub H (fiber c))) (Finset.mem_univ ⟨0, hm⟩))
  apply le_antisymm
  · -- Upper bound `β(H) ≤ M`: any strict test `w` restricts to its max-`f` fiber `c*`!
    rw [digraphBeta_le_iff H hM_nn]
    intro b hMb w hw
    let S : Finset (Fin n) := Finset.univ.filter fun u => 0 < w u
    have hS_ne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have h0 : ∑ u : Fin n, w u = 0 := Finset.sum_eq_zero fun u _ =>
        le_antisymm (not_lt.mp fun hp => by
          have : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
          rw [h] at this; exact Finset.notMem_empty _ this) (hw.1.1 u)
      linarith [hw.1.2]
    obtain ⟨u0, hu0_S, hu0_max⟩ := Finset.exists_max_image S f hS_ne
    set cstar := f u0
    let Sc : Finset (Fin n) := S ∩ fiber cstar
    have hSc_ne : Sc.Nonempty := ⟨u0, Finset.mem_inter.mpr ⟨hu0_S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have htot_pos : 0 < ∑ u ∈ fiber cstar, w u :=
      lt_of_lt_of_le (Finset.mem_filter.mp hu0_S).2
        (Finset.single_le_sum (fun u _ => hw.1.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))
    let wc : Fin (fiber cstar).card → ℝ := fun i =>
      w ((fiber cstar).equivFin.symm i).1 / ∑ u ∈ fiber cstar, w u
    have hwc_test : PassesStrictTest (inducedSub H (fiber cstar)).adjMat b wc := by
      refine ⟨⟨fun i => div_nonneg (hw.1.1 _) htot_pos.le, ?_⟩, fun i hi => ?_⟩
      · simp only [wc, ← Finset.sum_div]
        have hsum : ∑ i : Fin (fiber cstar).card, w ((fiber cstar).equivFin.symm i).1 =
            ∑ u ∈ fiber cstar, w u := by
          rw [Equiv.sum_comp (fiber cstar).equivFin.symm (fun x : fiber cstar => w x.1),
            Finset.sum_coe_sort (fiber cstar) w]
        rw [hsum, div_self (ne_of_gt htot_pos)]
      · set u := ((fiber cstar).equivFin.symm i).1
        have hu_pos : 0 < w u := by
          have : 0 < w u / ∑ x ∈ fiber cstar, w x := hi
          exact (div_pos_iff_of_pos_right htot_pos).mp this
        have hstr := hw.2 u hu_pos
        rw [adjMat_mulVec_apply] at hstr
        -- Every `v ∈ O_H(u)` with `w v > 0` has `f v ≥ f u = cstar` AND `f v ≤ cstar`, so `v ∈ fiber cstar`!
        have hout_eq : ∑ v ∈ H.outNbrs u, w v = ∑ v ∈ (H.outNbrs u) ∩ fiber cstar, w v := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun v hv hnot => ?_
          by_contra hne
          have hv_pos : 0 < w v := lt_of_le_of_ne (hw.1.1 v) (Ne.symm hne)
          have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_pos⟩
          have hf1 : f u ≤ f v := hf.1 u v (Finset.mem_filter.mp hv).2
          have hf2 : f v ≤ f u0 := hu0_max v hvS
          have hfu : f u = cstar := (Finset.mem_filter.mp ((fiber cstar).equivFin.symm i).2).2
          have hfv : f v = cstar := le_antisymm hf2 (hfu ▸ hf1)
          exact hnot (Finset.mem_inter.mpr ⟨hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfv⟩⟩)
        have hrow_clean : ((inducedSub H (fiber cstar)).adjMat.mulVec wc) i =
            (∑ v ∈ (H.outNbrs u) ∩ fiber cstar, w v) / ∑ x ∈ fiber cstar, w x := by
          rw [adjMat_mulVec_apply]
          simp only [wc, ← Finset.sum_div]
          congr 1
          refine Finset.sum_bij (fun j _ => ((fiber cstar).equivFin.symm j).1)
            (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              ((fiber cstar).equivFin.symm j).2⟩)
            (fun j1 _ j2 _ heq => (fiber cstar).equivFin.symm.injective (Subtype.ext heq))
            (fun v hv => by
              obtain ⟨hvO, hvF⟩ := Finset.mem_inter.mp hv
              exact ⟨(fiber cstar).equivFin ⟨v, hvF⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, u] using (Finset.mem_filter.mp hvO).2⟩,
                by simp⟩)
            (fun _ _ => rfl)
        rw [hrow_clean, ← hout_eq, lt_div_iff₀ htot_pos]
        have htot_le1 : ∑ x ∈ fiber cstar, w x ≤ 1 := by
          rw [← hw.1.2]; exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hw.1.1 x
        have hb_pos : 0 < b := lt_of_le_of_lt hM_nn hMb
        nlinarith
    have hb_le : b ≤ digraphBeta (inducedSub H (fiber cstar)) :=
      le_csSup (digraphBeta_bddAbove _) (Or.inr ⟨wc, hwc_test⟩)
    have hleM : digraphBeta (inducedSub H (fiber cstar)) ≤ M :=
      Finset.le_sup' (fun c => digraphBeta (inducedSub H (fiber c))) (Finset.mem_univ cstar)
    linarith
  · -- Lower bound `M ≤ β(H)`: each fiber includes into `H` via `inducedSubIncl`!
    refine Finset.sup'_le _ _ fun c _ => digraphBeta_mono_of_hom (inducedSubIncl H (fiber c))

/-- Iterated active maximal-biclique host `R_act^r(H)` packaged as a `Σ n, OrientedDigraph n`. -/
noncomputable def activeHostIter : ℕ → (Σ n : ℕ, OrientedDigraph n) → (Σ n : ℕ, OrientedDigraph n)
  | 0, G => G
  | r + 1, G =>
      let prev := activeHostIter r G
      ⟨activeCard prev.2, activeBicliqueHost prev.2⟩

private lemma activeHostIter_hom {r : ℕ} {G₁ G₂ : Σ n : ℕ, OrientedDigraph n}
    (π : DigraphHom G₁.2 G₂.2) :
    Nonempty (DigraphHom (activeHostIter r G₁).2 (activeHostIter r G₂).2) := by
  induction r with
  | zero => exact ⟨π⟩
  | succ r ih =>
      obtain ⟨f⟩ := ih
      exact ⟨activeHomPhi f⟩

/-- **ALL-`r` EXACT CONDENSATION COMMUTATION LAW (`V67` Thm A1.1(b), WITH GALOIS-CLOSURE FIX):**
    For EVERY finite nonempty digraph `H` with topological SCC map `f : Fin n → Fin m` (`m > 0`)
    and **EVERY integer `r ≥ 1`**:
    `β(R_act^r(H)) = max_{c : Fin m} β(R_act^r(H[f⁻¹(c)]))`! -/
theorem activeHost_allR_condensation_commutation {n m : ℕ} (hm : 0 < m)
    (H : OrientedDigraph n) (f : Fin n → Fin m) (hf : IsTopoSCCMap H f) :
    ∀ r : ℕ, 1 ≤ r →
      digraphBeta (activeHostIter r ⟨n, H⟩).2 =
        (Finset.univ : Finset (Fin m)).sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          (fun c => digraphBeta (activeHostIter r ⟨(Finset.univ.filter fun u => f u = c).card,
            inducedSub H (Finset.univ.filter fun u => f u = c)⟩).2) := by
  -- First prove the core `r = 1` Galois-closure SCC homomorphism lemma:
  -- For ANY nontrivial SCC `C̃` of `R_act(H)` (containing at least one internal arc),
  -- there exists `c : Fin m` and a `DigraphHom (inducedSub (activeBicliqueHost H) C̃) (activeBicliqueHost (inducedSub H (fiber c)))`!
  let fiber (c : Fin m) : Finset (Fin n) := Finset.univ.filter fun u => f u = c
  have hscc_hom : ∀ (n₀ m₀ : ℕ) (H₀ : OrientedDigraph n₀) (f₀ : Fin n₀ → Fin m₀)
      (hf₀ : IsTopoSCCMap H₀ f₀) (Ctilde : Finset (Fin (activeCard H₀))),
      (∀ u ∈ Ctilde, ∀ v ∈ Ctilde, ∃ k, (activeBicliqueHost H₀).hasWalk k u v) →
      (∃ u ∈ Ctilde, ∃ v ∈ Ctilde, (activeBicliqueHost H₀).adj u v = true) →
      ∃ c : Fin m₀, Nonempty (DigraphHom (inducedSub (activeBicliqueHost H₀) Ctilde)
        (activeBicliqueHost (inducedSub H₀ (Finset.univ.filter fun x => f₀ x = c)))) := by
    intro n₀ m₀ H₀ f₀ hf₀ Ctilde hsc ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
    let Φ : Fin (activeCard H₀) → ℕ := fun u => (activeLeft H₀ u).sup' (activeLeft_nonempty H₀ u) (fun x => (f₀ x).val)
    let Ψ : Fin (activeCard H₀) → ℕ := fun u => (activeRight H₀ u).inf' (activeRight_nonempty H₀ u) (fun y => (f₀ y).val)
    have hΦ_le_Ψ : ∀ u, Φ u ≤ Ψ u := fun u => by
      dsimp only [Φ, Ψ]
      rw [Finset.sup'_le_iff]
      intro x hx
      rw [Finset.le_inf'_iff]
      intro y hy
      exact Fin.mk_le_mk.mp (hf₀.1 x y (activeBicliqueHost_complete H₀ u hx hy))
    have harc_mono : ∀ u v, (activeBicliqueHost H₀).adj u v = true →
        Ψ u ≤ Φ v ∧ ∀ w ∈ activeRight H₀ u ∩ activeLeft H₀ v, Ψ u ≤ (f₀ w).val ∧ (f₀ w).val ≤ Φ v := fun u v huv => by
      obtain ⟨w0, hw0⟩ := (activeBicliqueHost_adj_iff H₀ u v).mp huv
      have h1 : ∀ w ∈ activeRight H₀ u ∩ activeLeft H₀ v, Ψ u ≤ (f₀ w).val ∧ (f₀ w).val ≤ Φ v := fun w hw =>
        ⟨Finset.inf'_le (fun y => (f₀ y).val) (Finset.mem_inter.mp hw).1,
         Finset.le_sup' (fun x => (f₀ x).val) (Finset.mem_inter.mp hw).2⟩
      exact ⟨le_trans (h1 w0 hw0).1 (h1 w0 hw0).2, h1⟩
    have hwalk_mono : ∀ {k : ℕ} {u v}, (activeBicliqueHost H₀).hasWalk k u v → Φ u ≤ Φ v := fun {k} => by
      induction k with
      | zero => intro u v h; change u = v at h; subst h; exact le_rfl
      | succ k ih =>
          intro u v ⟨z, huz, hzv⟩
          exact le_trans (hΦ_le_Ψ u) (le_trans (harc_mono u z huz).1 (ih hzv))
    -- On `Ctilde`, `Φ` is constant, AND since `u₀ → v₀` inside `Ctilde` and `v₀` reaches `u₀`, `Φ u = Ψ u = c` for all `u ∈ Ctilde`!
    have hΦ_const : ∀ u ∈ Ctilde, Φ u = Φ u₀ := fun u hu => by
      obtain ⟨k1, h1⟩ := hsc u hu u₀ hu₀
      obtain ⟨k2, h2⟩ := hsc u₀ hu₀ u hu
      exact le_antisymm (hwalk_mono h1) (hwalk_mono h2)
    have hΨ_const : ∀ u ∈ Ctilde, Ψ u = Φ u₀ := fun u hu => by
      obtain ⟨k1, h1⟩ := hsc u hu u₀ hu₀
      obtain ⟨k2, h2⟩ := hsc v₀ hv₀ u hu
      have hpos : ∃ z, (activeBicliqueHost H₀).adj u z = true ∧ ∃ k', (activeBicliqueHost H₀).hasWalk k' z u := by
        have hcyc : (activeBicliqueHost H₀).hasWalk (k1 + 1 + k2) u u :=
          (activeBicliqueHost H₀).hasWalk_trans ((activeBicliqueHost H₀).hasWalk_trans h1 ⟨v₀, huv₀, rfl⟩) h2
        rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega] at hcyc
        obtain ⟨z, huz, hzu⟩ := hcyc
        exact ⟨z, huz, k1 + k2, hzu⟩
      obtain ⟨z, huz, _, hzu⟩ := hpos
      have hle1 : Φ u ≤ Ψ u := hΦ_le_Ψ u
      have hle2 : Ψ u ≤ Φ z := (harc_mono u z huz).1
      have hle3 : Φ z ≤ Φ u := hwalk_mono hzu
      have heq := hΦ_const u hu
      omega
    -- Extract the SCC index `c : Fin m₀` realizing `Φ u₀`!
    obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_sup' (activeLeft_nonempty H₀ u₀) (fun x => (f₀ x).val)
    set c : Fin m₀ := f₀ x₀
    have hc_val : c.val = Φ u₀ := hx₀_eq.symm
    let Fc : Finset (Fin n₀) := Finset.univ.filter fun x => f₀ x = c
    let Hc := inducedSub H₀ Fc
    let eFc : Fin Fc.card ≃ Fc := Fc.equivFin.symm
    -- For every `u ∈ Ctilde`, BOTH `T_u ∩ Fc` and `U_u ∩ Fc` are nonempty!
    have hT_ne : ∀ u ∈ Ctilde, (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeLeft H₀ u).Nonempty := fun u hu => by
      obtain ⟨x, hx_mem, hx_eq⟩ := Finset.exists_mem_eq_sup' (activeLeft_nonempty H₀ u) (fun x => (f₀ x).val)
      have hfx : f₀ x = c := Fin.ext (by
        change Φ u = (f₀ x).val at hx_eq
        rw [← hx_eq, hΦ_const u hu, ← hc_val])
      have hxFc : x ∈ Fc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfx⟩
      exact ⟨eFc.symm ⟨x, hxFc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eFc] using hx_mem⟩⟩
    have hU_ne : ∀ u ∈ Ctilde, (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeRight H₀ u).Nonempty := fun u hu => by
      obtain ⟨y, hy_mem, hy_eq⟩ := Finset.exists_mem_eq_inf' (activeRight_nonempty H₀ u) (fun y => (f₀ y).val)
      have hfy : f₀ y = c := Fin.ext (by
        change Ψ u = (f₀ y).val at hy_eq
        rw [← hy_eq, hΨ_const u hu, ← hc_val])
      have hyFc : y ∈ Fc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfy⟩
      exact ⟨eFc.symm ⟨y, hyFc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eFc] using hy_mem⟩⟩
    -- Define the Galois-closure retraction `τ_c : Ctilde → R_act(H₀[Fc])`!
    let τ_map : Fin Ctilde.card → Fin (activeCard Hc) := fun idx =>
      let u := (Ctilde.equivFin.symm idx).1
      let hu := (Ctilde.equivFin.symm idx).2
      let Tu : Finset (Fin Fc.card) := Finset.univ.filter fun i => (eFc i).1 ∈ activeLeft H₀ u
      let Uu : Finset (Fin Fc.card) := Finset.univ.filter fun i => (eFc i).1 ∈ activeRight H₀ u
      have hcomp : ∀ i ∈ Tu, ∀ j ∈ Uu, Hc.adj i j = true := fun i hi j hj =>
        activeBicliqueHost_complete H₀ u (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      have hE := enlarge_complete_pair Hc Tu Uu hcomp
      activeMk Hc ⟨(inCommon Hc (outCommon Hc Tu), outCommon Hc Tu), hE.2.2,
        (hT_ne u hu).mono hE.1, (hU_ne u hu).mono hE.2.1⟩
    refine ⟨c, ⟨⟨τ_map, fun idx1 idx2 hadj => ?_⟩⟩⟩
    set u := (Ctilde.equivFin.symm idx1).1
    set v := (Ctilde.equivFin.symm idx2).1
    have hu : u ∈ Ctilde := (Ctilde.equivFin.symm idx1).2
    have hv : v ∈ Ctilde := (Ctilde.equivFin.symm idx2).2
    have huv : (activeBicliqueHost H₀).adj u v = true := hadj
    obtain ⟨w, hw⟩ := (activeBicliqueHost_adj_iff H₀ u v).mp huv
    have hfw_bounds := (harc_mono u v huv).2 w hw
    have hfw : f₀ w = c := Fin.ext (by
      have h1 := hΨ_const u hu; have h2 := hΦ_const v hv; omega)
    have hwFc : w ∈ Fc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfw⟩
    let jw : Fin Fc.card := eFc.symm ⟨w, hwFc⟩
    rw [activeBicliqueHost_adj_iff]
    refine ⟨jw, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · -- `jw ∈ activeRight Hc (τ_map idx1)`
      dsimp only [τ_map]
      rw [activeRight_mk]
      have hcomp : ∀ i ∈ (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeLeft H₀ u),
          ∀ j ∈ (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeRight H₀ u), Hc.adj i j = true :=
        fun i hi j hj => activeBicliqueHost_complete H₀ u (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact (enlarge_complete_pair Hc _ _ hcomp).2.1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [jw, eFc] using (Finset.mem_inter.mp hw).1⟩)
    · -- `jw ∈ activeLeft Hc (τ_map idx2)`
      dsimp only [τ_map]
      rw [activeLeft_mk]
      have hcomp : ∀ i ∈ (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeLeft H₀ v),
          ∀ j ∈ (Finset.univ.filter fun i : Fin Fc.card => (eFc i).1 ∈ activeRight H₀ v), Hc.adj i j = true :=
        fun i hi j hj => activeBicliqueHost_complete H₀ v (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      exact (enlarge_complete_pair Hc _ _ hcomp).1
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [jw, eFc] using (Finset.mem_inter.mp hw).2⟩)
  -- Helper: if a digraph `G` has NO arcs (`∀ u v, G.adj u v = false`), then `activeHostIter r G` has `β = 0`!
  have hno_arc_beta0 : ∀ (r : ℕ) (k : ℕ) (G : OrientedDigraph k),
      (∀ u v, G.adj u v = false) → digraphBeta (activeHostIter r ⟨k, G⟩).2 = 0 := by
    intro r k G hno
    cases r with
    | zero =>
        apply le_antisymm _ (digraphBeta_nonneg G)
        rw [digraphBeta_le_iff G le_rfl]
        intro b hb w hw
        have hex : ∃ i, 0 < w i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw.1.1 i)
          linarith [hw.1.2]
        obtain ⟨i, hi⟩ := hex
        have hlt := hw.2 i hi
        have hz : (G.adjMat.mulVec w) i = 0 := by
          rw [adjMat_mulVec_apply]
          exact Finset.sum_eq_zero fun j hj => by
            have := (Finset.mem_filter.mp hj).2; rw [hno] at this; cases this
        linarith
    | succ r =>
        have hstep_zero : ∀ {k' : ℕ} (G' : OrientedDigraph k'), k' = 0 → activeCard G' = 0 := by
          intro k' G' hk0
          unfold activeCard; rw [Fintype.card_eq_zero_iff]
          exact ⟨fun p => by obtain ⟨x, _⟩ := p.2.2.1; have := x.isLt; omega⟩
        have hcard0 : ∀ s : ℕ, (activeHostIter (s + 1) ⟨k, G⟩).1 = 0 := by
          intro s; induction s with
          | zero =>
              dsimp only [activeHostIter]
              unfold activeCard; rw [Fintype.card_eq_zero_iff]
              refine ⟨fun p => ?_⟩
              obtain ⟨x, hx⟩ := p.2.2.1
              obtain ⟨y, hy⟩ := p.2.2.2
              have ha : G.adj x y = true := mem_outCommon.mp (p.2.1.1 ▸ hy) x hx
              rw [hno] at ha; cases ha
          | succ s ih =>
              dsimp only [activeHostIter]
              exact hstep_zero (activeHostIter (s + 1) ⟨k, G⟩).2 ih
        have hn0 : (activeHostIter (r + 1) ⟨k, G⟩).1 = 0 := hcard0 r
        apply le_antisymm _ (digraphBeta_nonneg _)
        rw [digraphBeta_le_iff _ le_rfl]
        intro b _ w hw
        have h0 : ∑ i : Fin (activeHostIter (r + 1) ⟨k, G⟩).1, w i = 0 :=
          Finset.sum_eq_zero fun i _ => (by have := i.isLt; omega : False).elim
        linarith [hw.1.2]
  -- Now prove the main statement by induction on `r ≥ 1` (generalized over ALL `(n, m, H, f)`!).
  suffices hgen : ∀ (r : ℕ), 1 ≤ r →
      ∀ {n₀ m₀ : ℕ} (hm₀ : 0 < m₀) (H₀ : OrientedDigraph n₀) (f₀ : Fin n₀ → Fin m₀),
        IsTopoSCCMap H₀ f₀ →
        digraphBeta (activeHostIter r ⟨n₀, H₀⟩).2 =
          (Finset.univ : Finset (Fin m₀)).sup' ⟨⟨0, hm₀⟩, Finset.mem_univ _⟩
            (fun c => digraphBeta (activeHostIter r ⟨(Finset.univ.filter fun u => f₀ u = c).card,
              inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩).2) by
    exact fun r hr => hgen r hr hm H f hf
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    intro n₀ m₀ hm₀ H₀ f₀ hf₀
    let RHS : ℝ := (Finset.univ : Finset (Fin m₀)).sup' ⟨⟨0, hm₀⟩, Finset.mem_univ _⟩
      (fun c => digraphBeta (activeHostIter (r + 1) ⟨(Finset.univ.filter fun u => f₀ u = c).card,
        inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩).2)
    have hge : RHS ≤ digraphBeta (activeHostIter (r + 1) ⟨n₀, H₀⟩).2 := by
      refine Finset.sup'_le _ _ fun c _ => ?_
      obtain ⟨φ⟩ := activeHostIter_hom (r := r + 1)
        (G₁ := ⟨(Finset.univ.filter fun u => f₀ u = c).card, inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩)
        (G₂ := ⟨n₀, H₀⟩) (inducedSubIncl H₀ _)
      exact digraphBeta_mono_of_hom φ
    -- Notice `activeHostIter (r + 1) G = activeHostIter r (R_act G)`!
    have hshift : ∀ (s : ℕ) (G : Σ k : ℕ, OrientedDigraph k),
        activeHostIter (s + 1) G = activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩ := fun s G => by
      induction s with
      | zero => rfl
      | succ s ihs =>
          change (⟨activeCard (activeHostIter (s + 1) G).2, activeBicliqueHost (activeHostIter (s + 1) G).2⟩ : Σ k, OrientedDigraph k) =
            ⟨activeCard (activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩).2,
             activeBicliqueHost (activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩).2⟩
          rw [ihs]
    have hle : digraphBeta (activeHostIter (r + 1) ⟨n₀, H₀⟩).2 ≤ RHS := by
      let G1 := activeBicliqueHost H₀
      obtain ⟨m1, f1, hf1⟩ := exists_topo_scc_map G1
      by_cases hm1 : m1 = 0
      · -- `activeCard H₀ = 0`, so `G1` is empty and has `β = 0 ≤ RHS`!
        have hno : ∀ u v : Fin (activeCard H₀), G1.adj u v = false := fun u => by
          have := (f1 u).isLt; omega
        rw [hshift r ⟨n₀, H₀⟩, hno_arc_beta0 r _ G1 hno]
        exact le_trans (digraphBeta_nonneg _)
          (Finset.le_sup' (fun c => digraphBeta (activeHostIter (r + 1)
            ⟨(Finset.univ.filter fun u => f₀ u = c).card, inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩).2)
            (Finset.mem_univ ⟨0, hm₀⟩))
      · have hm1_pos : 0 < m1 := Nat.pos_of_ne_zero hm1
        have hstep : digraphBeta (activeHostIter r ⟨activeCard H₀, G1⟩).2 =
            (Finset.univ : Finset (Fin m1)).sup' ⟨⟨0, hm1_pos⟩, Finset.mem_univ _⟩
              (fun c1 => digraphBeta (activeHostIter r ⟨(Finset.univ.filter fun u => f1 u = c1).card,
                inducedSub G1 (Finset.univ.filter fun u => f1 u = c1)⟩).2) := by
          cases r with
          | zero => exact digraphBeta_eq_max_scc hm1_pos G1 f1 hf1
          | succ r' => exact ih (by omega) hm1_pos G1 f1 hf1
        rw [hshift r ⟨n₀, H₀⟩, hstep]
        refine Finset.sup'_le _ _ fun c1 _ => ?_
        let Ctilde : Finset (Fin (activeCard H₀)) := Finset.univ.filter fun u => f1 u = c1
        by_cases harc : ∃ u ∈ Ctilde, ∃ v ∈ Ctilde, G1.adj u v = true
        · have hsc_Ctilde : ∀ u ∈ Ctilde, ∀ v ∈ Ctilde, ∃ k, G1.hasWalk k u v := fun u hu v hv =>
            hf1.2 u v ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          obtain ⟨c, ⟨τ⟩⟩ := hscc_hom n₀ m₀ H₀ f₀ hf₀ Ctilde hsc_Ctilde harc
          let Fc : Finset (Fin n₀) := Finset.univ.filter fun u => f₀ u = c
          obtain ⟨φ⟩ := activeHostIter_hom (r := r)
            (G₁ := ⟨Ctilde.card, inducedSub G1 Ctilde⟩)
            (G₂ := ⟨activeCard (inducedSub H₀ Fc), activeBicliqueHost (inducedSub H₀ Fc)⟩) τ
          have h1 := digraphBeta_mono_of_hom φ
          rw [← hshift r ⟨Fc.card, inducedSub H₀ Fc⟩] at h1
          exact h1.trans (Finset.le_sup' (fun c => digraphBeta (activeHostIter (r + 1)
            ⟨(Finset.univ.filter fun u => f₀ u = c).card, inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩).2)
            (Finset.mem_univ c))
        · push Not at harc
          have hno : ∀ i j : Fin Ctilde.card, (inducedSub G1 Ctilde).adj i j = false := fun i j => by
            by_cases h : (inducedSub G1 Ctilde).adj i j = true
            · exact absurd h (harc _ (Ctilde.equivFin.symm i).2 _ (Ctilde.equivFin.symm j).2)
            · exact Bool.eq_false_iff.mpr h
          rw [hno_arc_beta0 r Ctilde.card (inducedSub G1 Ctilde) hno]
          exact le_trans (digraphBeta_nonneg _)
            (Finset.le_sup' (fun c => digraphBeta (activeHostIter (r + 1)
              ⟨(Finset.univ.filter fun u => f₀ u = c).card, inducedSub H₀ (Finset.univ.filter fun u => f₀ u = c)⟩).2)
              (Finset.mem_univ ⟨0, hm₀⟩))
    exact le_antisymm hle hge

/-! ==========================================================================
    Part 2 — Iterated Line-Digraph Delay Theorem (`V67` Thm A1.2)
    ========================================================================== -/

/-- Exact isomorphism of oriented digraphs. -/
structure DigraphIso {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂) where
  equiv : Fin n₁ ≃ Fin n₂
  map_adj_iff : ∀ u v : Fin n₁, D₁.adj u v = true ↔ D₂.adj (equiv u) (equiv v) = true

private def DigraphIso.refl {n : ℕ} (D : OrientedDigraph n) : DigraphIso D D where
  equiv := Equiv.refl _
  map_adj_iff := fun _ _ => Iff.rfl

private def DigraphIso.symm {n₁ n₂ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    (e : DigraphIso D₁ D₂) : DigraphIso D₂ D₁ where
  equiv := e.equiv.symm
  map_adj_iff := fun u v => by
    have h := e.map_adj_iff (e.equiv.symm u) (e.equiv.symm v)
    simpa using h.symm

private def DigraphIso.trans {n₁ n₂ n₃ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    {D₃ : OrientedDigraph n₃} (e₁ : DigraphIso D₁ D₂) (e₂ : DigraphIso D₂ D₃) : DigraphIso D₁ D₃ where
  equiv := e₁.equiv.trans e₂.equiv
  map_adj_iff := fun u v => (e₁.map_adj_iff u v).trans (e₂.map_adj_iff _ _)

private def DigraphIso.toHom {n₁ n₂ : ℕ} {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂}
    (e : DigraphIso D₁ D₂) : DigraphHom D₁ D₂ where
  map := e.equiv
  map_adj := fun u v h => (e.map_adj_iff u v).mp h

/-- Isomorphic digraphs have isomorphic active maximal-biclique hosts `R_act(D₁) ≅ R_act(D₂)`. -/
private noncomputable def activeBicliqueHost_iso_of_iso {n₁ n₂ : ℕ}
    {D₁ : OrientedDigraph n₁} {D₂ : OrientedDigraph n₂} (e : DigraphIso D₁ D₂) :
    DigraphIso (activeBicliqueHost D₁) (activeBicliqueHost D₂) := by
  let mapP : ActivePairType D₁ → ActivePairType D₂ := fun p =>
    ⟨(p.1.1.image e.equiv, p.1.2.image e.equiv),
     ⟨by
        ext y; rw [Finset.mem_image, mem_outCommon]
        constructor
        · rintro ⟨w, hw, rfl⟩ x hx
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          exact (e.map_adj_iff t w).mp (mem_outCommon.mp (p.2.1.1 ▸ hw) t ht)
        · intro hy
          refine ⟨e.equiv.symm y, ?_, e.equiv.apply_symm_apply y⟩
          rw [p.2.1.1, mem_outCommon]
          intro t ht
          have := hy (e.equiv t) (Finset.mem_image_of_mem _ ht)
          rwa [← e.equiv.apply_symm_apply y, ← e.map_adj_iff] at this,
      by
        ext x; rw [Finset.mem_image, mem_inCommon]
        constructor
        · rintro ⟨t, ht, rfl⟩ y hy
          obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
          exact (e.map_adj_iff t w).mp (mem_inCommon.mp (p.2.1.2 ▸ ht) w hw)
        · intro hx
          refine ⟨e.equiv.symm x, ?_, e.equiv.apply_symm_apply x⟩
          rw [p.2.1.2, mem_inCommon]
          intro w hw
          have := hx (e.equiv w) (Finset.mem_image_of_mem _ hw)
          rwa [← e.equiv.apply_symm_apply x, ← e.map_adj_iff] at this⟩,
     p.2.2.1.image _, p.2.2.2.image _⟩
  let invP : ActivePairType D₂ → ActivePairType D₁ := fun q =>
    ⟨(q.1.1.image e.equiv.symm, q.1.2.image e.equiv.symm),
     ⟨by
        ext w; rw [Finset.mem_image, mem_outCommon]
        constructor
        · rintro ⟨y, hy, rfl⟩ t ht
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
          exact (e.symm.map_adj_iff x y).mp (mem_outCommon.mp (q.2.1.1 ▸ hy) x hx)
        · intro hw
          refine ⟨e.equiv w, ?_, e.equiv.symm_apply_apply w⟩
          rw [q.2.1.1, mem_outCommon]
          intro x hx
          have := hw (e.equiv.symm x) (Finset.mem_image_of_mem _ hx)
          rw [← e.equiv.symm_apply_apply w] at this
          exact (e.symm.map_adj_iff x (e.equiv w)).mpr this,
      by
        ext t; rw [Finset.mem_image, mem_inCommon]
        constructor
        · rintro ⟨x, hx, rfl⟩ w hw
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
          exact (e.symm.map_adj_iff x y).mp (mem_inCommon.mp (q.2.1.2 ▸ hx) y hy)
        · intro ht
          refine ⟨e.equiv t, ?_, e.equiv.symm_apply_apply t⟩
          rw [q.2.1.2, mem_inCommon]
          intro y hy
          have := ht (e.equiv.symm y) (Finset.mem_image_of_mem _ hy)
          rw [← e.equiv.symm_apply_apply t] at this
          exact (e.symm.map_adj_iff (e.equiv t) y).mpr this⟩,
     q.2.2.1.image _, q.2.2.2.image _⟩
  have hL : Function.LeftInverse invP mapP := fun p => Subtype.ext (Prod.ext
    (by ext x; simp [mapP, invP]) (by ext x; simp [mapP, invP]))
  have hR : Function.RightInverse invP mapP := fun q => Subtype.ext (Prod.ext
    (by ext y; simp [mapP, invP]) (by ext y; simp [mapP, invP]))
  let eqP : ActivePairType D₁ ≃ ActivePairType D₂ := ⟨mapP, invP, hL, hR⟩
  let eqFin : Fin (activeCard D₁) ≃ Fin (activeCard D₂) :=
    (Fintype.equivFin (ActivePairType D₁)).symm.trans (eqP.trans (Fintype.equivFin (ActivePairType D₂)))
  refine ⟨eqFin, fun u v => ?_⟩
  rw [activeBicliqueHost_adj_iff, activeBicliqueHost_adj_iff]
  have hE_eq : ∀ w : Fin (activeCard D₁),
      (Fintype.equivFin (ActivePairType D₂)).symm (eqFin w) =
        eqP ((Fintype.equivFin (ActivePairType D₁)).symm w) := fun w =>
    Equiv.symm_apply_apply (Fintype.equivFin (ActivePairType D₂))
      (eqP ((Fintype.equivFin (ActivePairType D₁)).symm w))
  have hR_eq : activeRight D₂ (eqFin u) = (activeRight D₁ u).image e.equiv :=
    congrArg (fun p : ActivePairType D₂ => p.1.2) (hE_eq u)
  have hL_eq : activeLeft D₂ (eqFin v) = (activeLeft D₁ v).image e.equiv :=
    congrArg (fun p : ActivePairType D₂ => p.1.1) (hE_eq v)
  rw [hR_eq, hL_eq]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨e.equiv w, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).1,
      Finset.mem_image_of_mem _ (Finset.mem_inter.mp hw).2⟩⟩
  · rintro ⟨z, hz⟩
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
    obtain ⟨w2, hw2, heq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
    have := e.equiv.injective heq
    subst this
    exact ⟨w2, Finset.mem_inter.mpr ⟨hw1, hw2⟩⟩

/-- Iterated directed line digraph `L^m(F)` packaged as a `Σ n, OrientedDigraph n`. -/
noncomputable def lineDigraphIter : ℕ → (Σ n : ℕ, OrientedDigraph n) → (Σ n : ℕ, OrientedDigraph n)
  | 0, G => G
  | m + 1, G =>
      let prev := lineDigraphIter m G
      ⟨arcCard prev.2, lineDigraph prev.2⟩

/-- One-step exact isomorphism `R_act(L¹(F)) ≅ F` for any `F` with `δ⁺, δ⁻ ≥ 1` (`V67` Thm A1.2). -/
theorem activeBicliqueHost_lineDigraph_iso {n : ℕ} (F : OrientedDigraph n)
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true) :
    Nonempty (DigraphIso (activeBicliqueHost (lineDigraph F)) F) := by
  -- Directly upgrade `activeHost_lineDigraph_iso_self` from Module 42!
  obtain ⟨e, he_adj, _⟩ := activeHost_lineDigraph_iso_self F hout hin
  let G := lineDigraph F
  let Active := { b : Fin (maxPairCard G) // (bicliqueLeft G b).Nonempty ∧ (bicliqueRight G b).Nonempty }
  let eqA : Active ≃ ActivePairType G :=
    { toFun := fun b => ⟨(bicliqueLeft G b.1, bicliqueRight G b.1), bicliqueAdj_isMax G b.1, b.2.1, b.2.2⟩
      invFun := fun p => ⟨bicliqueMk G ⟨p.1, p.2.1⟩,
        by rw [bicliqueLeft_mk]; exact p.2.2.1, by rw [bicliqueRight_mk]; exact p.2.2.2⟩
      left_inv := fun b => Subtype.ext (by
        have h1 : (⟨(bicliqueLeft G b.1, bicliqueRight G b.1), bicliqueAdj_isMax G b.1⟩ : MaxPairType G) =
            (Fintype.equivFin (MaxPairType G)).symm b.1 := Subtype.ext (Prod.ext rfl rfl)
        change bicliqueMk G _ = b.1; rw [h1]; unfold bicliqueMk; exact Equiv.apply_symm_apply _ _)
      right_inv := fun p => Subtype.ext (Prod.ext (bicliqueLeft_mk G ⟨p.1, p.2.1⟩) (bicliqueRight_mk G ⟨p.1, p.2.1⟩)) }
  let eqFull : Fin n ≃ Fin (activeCard G) := e.trans (eqA.trans (Fintype.equivFin (ActivePairType G)))
  refine ⟨(DigraphIso.symm ⟨eqFull, fun u v => ?_⟩)⟩
  rw [he_adj u v, bicliqueAdj_adj_iff, activeBicliqueHost_adj_iff]
  have hE_eq : ∀ w : Fin n, (Fintype.equivFin (ActivePairType G)).symm (eqFull w) = eqA (e w) := fun w =>
    Equiv.symm_apply_apply (Fintype.equivFin (ActivePairType G)) (eqA (e w))
  have h1 : activeRight G (eqFull u) = bicliqueRight G (e u).1 :=
    congrArg (fun p : ActivePairType G => p.1.2) (hE_eq u)
  have h2 : activeLeft G (eqFull v) = bicliqueLeft G (e v).1 :=
    congrArg (fun p : ActivePairType G => p.1.1) (hE_eq v)
  rw [h1, h2]

/-- **Iterated Line-Digraph Delay Theorem Part 1 (`V67` Thm A1.2(1)):**
    For EVERY finite `F` with `δ⁺(F) ≥ 1, δ⁻(F) ≥ 1` and ALL `0 ≤ j ≤ m`:
    `R_act^j(L^m(F)) ≅ L^{m - j}(F)`! -/
theorem activeHostIter_lineDigraphIter_iso {n : ℕ} (F : OrientedDigraph n)
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true) :
    ∀ (m j : ℕ), j ≤ m →
      Nonempty (DigraphIso (activeHostIter j (lineDigraphIter m ⟨n, F⟩)).2
        (lineDigraphIter (m - j) ⟨n, F⟩).2) := by
  have hdeg_line : ∀ (r : ℕ),
      (∀ v, ∃ u, (lineDigraphIter r ⟨n, F⟩).2.adj v u = true) ∧
      (∀ v, ∃ u, (lineDigraphIter r ⟨n, F⟩).2.adj u v = true) := by
    intro r; induction r with
    | zero => exact ⟨hout, hin⟩
    | succ r ih =>
        let G := (lineDigraphIter r ⟨n, F⟩).2
        let eA : Fin (arcCard G) ≃ ArcType G := (Fintype.equivFin (ArcType G)).symm
        constructor
        · intro a
          obtain ⟨w, hw⟩ := ih.1 (eA a).1.2
          refine ⟨eA.symm ⟨((eA a).1.2, w), hw⟩, ?_⟩
          change decide ((eA a).1.2 = (eA (eA.symm ⟨((eA a).1.2, w), hw⟩)).1.1) = true
          rw [Equiv.apply_symm_apply]; simp
        · intro a
          obtain ⟨u, hu⟩ := ih.2 (eA a).1.1
          refine ⟨eA.symm ⟨(u, (eA a).1.1), hu⟩, ?_⟩
          change decide ((eA (eA.symm ⟨(u, (eA a).1.1), hu⟩)).1.2 = (eA a).1.1) = true
          rw [Equiv.apply_symm_apply]; simp
  have hshift_act : ∀ (s : ℕ) (G : Σ k : ℕ, OrientedDigraph k),
      activeHostIter (s + 1) G = activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩ := by
    intro s G; induction s with
    | zero => rfl
    | succ s ihs =>
        change (⟨activeCard (activeHostIter (s + 1) G).2, activeBicliqueHost (activeHostIter (s + 1) G).2⟩ : Σ k, OrientedDigraph k) =
          ⟨activeCard (activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩).2,
           activeBicliqueHost (activeHostIter s ⟨activeCard G.2, activeBicliqueHost G.2⟩).2⟩
        rw [ihs]
  have hlift : ∀ (s : ℕ) {n₁ n₂ : ℕ} (D₁ : OrientedDigraph n₁) (D₂ : OrientedDigraph n₂),
      DigraphIso D₁ D₂ → Nonempty (DigraphIso (activeHostIter s ⟨n₁, D₁⟩).2 (activeHostIter s ⟨n₂, D₂⟩).2) := by
    intro s; induction s with
    | zero => intro _ _ _ _ e; exact ⟨e⟩
    | succ s ihs =>
        intro n₁ n₂ D₁ D₂ e
        obtain ⟨e'⟩ := ihs D₁ D₂ e
        exact ⟨activeBicliqueHost_iso_of_iso e'⟩
  intro m j
  induction j generalizing m with
  | zero => intro _; exact ⟨DigraphIso.refl _⟩
  | succ j ih =>
      intro hjm
      cases m with
      | zero => omega
      | succ m =>
          let Gm := lineDigraphIter m ⟨n, F⟩
          have hstep_line : lineDigraphIter (m + 1) ⟨n, F⟩ =
              ⟨arcCard Gm.2, lineDigraph Gm.2⟩ := rfl
          rw [hshift_act j (lineDigraphIter (m + 1) ⟨n, F⟩), hstep_line]
          obtain ⟨e1⟩ := activeBicliqueHost_lineDigraph_iso Gm.2 (hdeg_line m).1 (hdeg_line m).2
          obtain ⟨e2⟩ := hlift j (activeBicliqueHost (lineDigraph Gm.2)) Gm.2 e1
          obtain ⟨e3⟩ := ih m (by omega)
          have hsub : m + 1 - (j + 1) = m - j := by omega
          rw [hsub]
          exact ⟨e2.trans e3⟩

/-- **Iterated Line-Digraph Delay Theorem Part 2 (`V67` Thm A1.2(2)–(3)):**
    For EVERY finite `F` with `δ⁺(F) ≥ 1, δ⁻(F) ≥ 1` and exact girth `g` (`g ≥ 3`, i.e.,
    `¬F.hasDirectedCycleLe (g - 1)` AND `∃ v, F.hasWalk g v v`):
    1. For EVERY `r ≥ 1`, **`digraphBeta (lineDigraphIter r ⟨n, F⟩).2 = 1 / g`** (strictly
       independent of `β(F)`!).
    2. Consequently, for every `m ≥ 1`:
       `digraphBeta (activeHostIter j (lineDigraphIter m ⟨n, F⟩)).2 = 1 / g` for all `0 ≤ j < m`,
       jumping abruptly to `digraphBeta F` at `j = m`! -/
theorem lineDigraphIter_beta_le_inv_girth_and_delay {n g : ℕ} (hg : 3 ≤ g)
    (F : OrientedDigraph n)
    (hout : ∀ v : Fin n, ∃ u, F.adj v u = true) (hin : ∀ v : Fin n, ∃ u, F.adj u v = true)
    (hfree : ¬F.hasDirectedCycleLe (g - 1))
    (hcyc : ∃ v : Fin n, F.hasWalk g v v) :
    -- (1) Exact `β(L^r(F)) = 1 / g` for all `r ≥ 1`
    (∀ r : ℕ, 1 ≤ r → digraphBeta (lineDigraphIter r ⟨n, F⟩).2 = 1 / (g : ℝ)) ∧
    -- (2) Delay & jump: `β(R_act^j(L^m(F))) = 1 / g` (`0 ≤ j < m`) and `= β(F)` (`j = m`)!
    (∀ m : ℕ, 1 ≤ m →
      (∀ j : ℕ, j < m → digraphBeta (activeHostIter j (lineDigraphIter m ⟨n, F⟩)).2 = 1 / (g : ℝ)) ∧
      digraphBeta (activeHostIter m (lineDigraphIter m ⟨n, F⟩)).2 = digraphBeta F) := by
  -- Helper: `lineDigraph` preserves `QFree(g - 1)` AND existence of a closed `g`-walk!
  have hpres : ∀ r : ℕ, ¬(lineDigraphIter r ⟨n, F⟩).2.hasDirectedCycleLe (g - 1) ∧
      ∃ v, (lineDigraphIter r ⟨n, F⟩).2.hasWalk g v v := by
    intro r; induction r with
    | zero => exact ⟨hfree, hcyc⟩
    | succ r ih =>
        let G := (lineDigraphIter r ⟨n, F⟩).2
        refine ⟨(lineDigraph_beta_le_inv_girth (by omega : 1 ≤ g - 1) G ih.1).1, ?_⟩
        obtain ⟨v0, hv0⟩ := ih.2
        -- Extract a `g`-cycle walk function `p : Fin (g + 1) → Fin _` with `p 0 = p g = v0`,
        -- lift its `g` consecutive arcs to a closed `g`-walk in `lineDigraph G`!
        have hfun : ∀ (t : ℕ) (a b : Fin (lineDigraphIter r ⟨n, F⟩).1), G.hasWalk t a b →
            ∃ p : Fin (t + 1) → Fin (lineDigraphIter r ⟨n, F⟩).1,
              p 0 = a ∧ p (Fin.last t) = b ∧ ∀ i : Fin t, G.adj (p i.castSucc) (p i.succ) = true := by
          intro t; induction t with
          | zero => intro a b h; change a = b at h; subst h; exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
          | succ t iht =>
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨p, hp0, hpl, hpa⟩ := iht z b hzb
              refine ⟨Fin.cons a p, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hpl], fun i => ?_⟩
              cases i using Fin.cases with
              | zero => simpa [hp0] using haz
              | succ j => exact hpa j
        obtain ⟨p, hp0, hpl, hpa⟩ := hfun g v0 v0 hv0
        let eA : Fin (arcCard G) ≃ ArcType G := (Fintype.equivFin (ArcType G)).symm
        let arcAt : Fin g → Fin (arcCard G) := fun i => eA.symm ⟨(p i.castSucc, p i.succ), hpa i⟩
        have hstep : ∀ i : Fin g, (lineDigraph G).adj (arcAt i) (arcAt ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩) = true := by
          intro i
          change decide ((eA (arcAt i)).1.2 = (eA (arcAt ⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩)).1.1) = true
          simp only [arcAt, Equiv.apply_symm_apply, decide_eq_true_eq]
          by_cases hlast : i.val + 1 < g
          · have hidx : (⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨i.val + 1, hlast⟩ :=
              Fin.ext (Nat.mod_eq_of_lt hlast)
            rw [hidx]; exact congrArg p (Fin.ext rfl)
          · have hi_eq : i.val + 1 = g := by have := i.isLt; omega
            have hidx : (⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨0, by omega⟩ :=
              Fin.ext (by dsimp; rw [hi_eq, Nat.mod_self])
            rw [hidx]
            have h1 : p i.succ = p (Fin.last g) := congrArg p (Fin.ext (by simp [Fin.last, hi_eq]))
            have h2 : p (⟨0, by omega⟩ : Fin g).castSucc = p 0 := rfl
            exact (h1.trans hpl).trans (hp0.symm.trans h2.symm)
        have hwalk_build : ∀ t : ℕ, (ht : t ≤ g) →
            (lineDigraph G).hasWalk t (arcAt ⟨0, by omega⟩) (arcAt ⟨t % g, Nat.mod_lt _ (by omega)⟩) := fun t => by
          induction t with
          | zero =>
              intro _
              have hidx : (⟨0 % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (Nat.zero_mod g)
              rw [hidx]; rfl
          | succ t iht =>
              intro ht
              have h1 := iht (by omega)
              have h2 := hstep ⟨t, by omega⟩
              have hidx : (⟨t % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨t, by omega⟩ :=
                Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hidx] at h1
              exact (lineDigraph G).hasWalk_trans h1 ⟨_, h2, rfl⟩
        refine ⟨arcAt ⟨0, by omega⟩, ?_⟩
        have hw := hwalk_build g le_rfl
        have hidx : (⟨g % g, Nat.mod_lt _ (by omega)⟩ : Fin g) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self g)
        rwa [hidx] at hw
  -- Helper: any finite digraph `H` with a `g`-cycle (`¬H.hasDirectedCycleLe (g - 1)`) has `1 / g ≤ β(H)`!
  have hbeta_ge : ∀ {k : ℕ} (H : OrientedDigraph k),
      ¬H.hasDirectedCycleLe (g - 1) → (∃ v, H.hasWalk g v v) → 1 / (g : ℝ) ≤ digraphBeta H := by
    intro k H hHfree ⟨v0, hv0⟩
    have hfun : ∀ (t : ℕ) (a b : Fin k), H.hasWalk t a b →
        ∃ p : Fin (t + 1) → Fin k, p 0 = a ∧ p (Fin.last t) = b ∧
          ∀ i : Fin t, H.adj (p i.castSucc) (p i.succ) = true := by
      intro t; induction t with
      | zero => intro a b h; change a = b at h; subst h; exact ⟨fun _ => a, rfl, rfl, fun i => i.elim0⟩
      | succ t iht =>
          intro a b ⟨z, haz, hzb⟩
          obtain ⟨p, hp0, hpl, hpa⟩ := iht z b hzb
          refine ⟨Fin.cons a p, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hpl], fun i => ?_⟩
          cases i using Fin.cases with
          | zero => simpa [hp0] using haz
          | succ j => exact hpa j
    obtain ⟨p, hp0, hpl, hpa⟩ := hfun g v0 v0 hv0
    -- Vertices `p i.castSucc` (`i : Fin g`) are pairwise distinct because `H` is `QFree(g - 1)`!
    have hinj : Function.Injective (fun i : Fin g => p i.castSucc) := by
      have hne_lt : ∀ i j : Fin g, i < j → p i.castSucc ≠ p j.castSucc := fun i j hij heq => by
        let d := j.val - i.val
        have hd1 : 1 ≤ d := by omega
        have hdg : d ≤ g - 1 := by have := j.isLt; omega
        have hwalk_seg : ∀ (s : ℕ) (hs : i.val + s ≤ g), H.hasWalk s (p i.castSucc) (p ⟨i.val + s, by omega⟩) := by
          intro s; induction s with
          | zero => intro _; rfl
          | succ s ihs =>
              intro hs
              have h1 := ihs (by omega)
              have h2 := hpa ⟨i.val + s, by omega⟩
              exact H.hasWalk_trans h1 ⟨_, h2, rfl⟩
        have hw := hwalk_seg d (by have := j.isLt; omega)
        have hend : (⟨i.val + d, by omega⟩ : Fin (g + 1)) = j.castSucc := Fin.ext (by dsimp [d]; omega)
        rw [hend, ← heq] at hw
        exact hHfree ⟨d, hd1, hdg, p i.castSucc, hw⟩
      intro i j heq
      rcases lt_trichotomy i j with h1 | rfl | h2
      · exact absurd heq (hne_lt i j h1)
      · rfl
      · exact absurd heq.symm (hne_lt j i h2)
    let C : Finset (Fin k) := Finset.univ.image (fun i : Fin g => p i.castSucc)
    have hC_card : C.card = g := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    -- Uniform probability law `w` on `C` has `(H.adjMat * w) v ≥ 1 / g` for all `v ∈ C`, so passes strict test for all `b < 1 / g`!
    let w : Fin k → ℝ := fun v => if v ∈ C then 1 / (g : ℝ) else 0
    have hw_law : IsProbLaw w := by
      refine ⟨fun v => by dsimp [w]; split_ifs; positivity; exact le_rfl, ?_⟩
      dsimp only [w]; rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun v => v ∈ C) = C := by ext v; simp
      rw [hf, Finset.sum_const, hC_card, nsmul_eq_mul, mul_one_div_cancel (by positivity : (g : ℝ) ≠ 0)]
    have hw_row : ∀ v : Fin k, 0 < w v → 1 / (g : ℝ) ≤ (H.adjMat.mulVec w) v := fun v hv => by
      have hvC : v ∈ C := by by_contra hnot; simp [w, hnot] at hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
      let nextV : Fin k := p ⟨(i.val + 1) % g, by have := Nat.mod_lt (i.val + 1) (by omega : 0 < g); omega⟩
      have hadj : H.adj (p i.castSucc) nextV = true := by
        by_cases hlast : i.val + 1 < g
        · have heq : nextV = p i.succ := congrArg p (Fin.ext (Nat.mod_eq_of_lt hlast))
          rw [heq]; exact hpa i
        · have hi_eq : i.val + 1 = g := by have := i.isLt; omega
          have h1 : p i.succ = p (Fin.last g) := congrArg p (Fin.ext (by simp [Fin.last, hi_eq]))
          have h2 : nextV = p 0 := congrArg p (Fin.ext (by dsimp; rw [hi_eq, Nat.mod_self]))
          have h3 : p i.succ = nextV := by rw [h1, hpl, ← hp0, ← h2]
          rw [← h3]; exact hpa i
      have hnextC : nextV ∈ C := Finset.mem_image.mpr ⟨⟨(i.val + 1) % g, Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, rfl⟩
      rw [adjMat_mulVec_apply]
      calc (1 / (g : ℝ)) = w nextV := by simp [w, hnextC]
        _ ≤ ∑ u ∈ H.outNbrs (p i.castSucc), w u :=
            Finset.single_le_sum (fun u _ => hw_law.1 u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    by_contra hlt; push Not at hlt
    let b := (digraphBeta H + 1 / (g : ℝ)) / 2
    have hb_pass : PassesStrictTest H.adjMat b w :=
      ⟨hw_law, fun v hv => lt_of_lt_of_le (by dsimp [b]; linarith) (hw_row v hv)⟩
    have hb_le : b ≤ digraphBeta H := le_csSup (digraphBeta_bddAbove H) (Or.inr ⟨w, hb_pass⟩)
    dsimp only [b] at hb_le; linarith
  have h1 : ∀ r : ℕ, 1 ≤ r → digraphBeta (lineDigraphIter r ⟨n, F⟩).2 = 1 / (g : ℝ) := by
    intro r hr
    cases r with
    | zero => omega
    | succ r =>
        apply le_antisymm
        · rw [digraphBeta_le_iff _ (by positivity)]
          intro b hb w hw
          have hno := (lineDigraph_beta_le_inv_girth (by omega : 1 ≤ g - 1)
            (lineDigraphIter r ⟨n, F⟩).2 (hpres r).1).2 w
          have hcast : (((g - 1) + 1 : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast (show g - 1 + 1 = g by omega)
          rw [hcast] at hno
          exact hno ⟨hw.1, fun i hi => lt_trans hb (hw.2 i hi)⟩
        · exact hbeta_ge _ (hpres (r + 1)).1 (hpres (r + 1)).2
  refine ⟨h1, fun m hm => ⟨fun j hjm => ?_, ?_⟩⟩
  · obtain ⟨iso⟩ := activeHostIter_lineDigraphIter_iso F hout hin m j (by omega)
    have heq : digraphBeta (activeHostIter j (lineDigraphIter m ⟨n, F⟩)).2 =
        digraphBeta (lineDigraphIter (m - j) ⟨n, F⟩).2 :=
      le_antisymm (digraphBeta_mono_of_hom iso.toHom) (digraphBeta_mono_of_hom iso.symm.toHom)
    rw [heq, h1 (m - j) (by omega)]
  · obtain ⟨iso⟩ := activeHostIter_lineDigraphIter_iso F hout hin m m le_rfl
    rw [Nat.sub_self] at iso
    exact le_antisymm (digraphBeta_mono_of_hom iso.toHom) (digraphBeta_mono_of_hom iso.symm.toHom)

/-! ==========================================================================
    Part 3 — General Triangular Condensation Mass-Concentration, Valid Cut #1
             (3-Cycle-Free `T_1`-Bound), & Dual Bilinear Potential Law
             (`V67` Thm A1.3)
    ========================================================================== -/

/-- **General Triangular Condensation Mass-Concentration Theorem (`V67` Thm A1.3(a)–(b)):**
    Let `H` be a finite digraph partitioned into `O*, S₀, D, S₁` with NO arcs `D ∪ S₁ → S₀`
    and NO arcs `S₁ → D`, where `H[D]` is acyclic (`¬(inducedSub H D).hasDirectedCycleLe D.card`)
    and `β(H[S₀]), β(H[S₁]) ≤ b < θ ≤ 1`. For ANY support `S` and probability laws `x, p ∈ Δ(S)`
    satisfying `(A x)_v ≥ θ` and `(Aᵀ p)_v ≥ θ` on `S`:
    1. **Unconditional Bottleneck Floor:** `(θ - b) / (1 - b) ≤ x(O*)` AND `≤ p(O*)`.
    2. **Exhaustive 3-Subcase Concentration:** EITHER `S ⊆ O* ∪ S₀`, OR `S ⊆ O* ∪ S₁`, OR BOTH
       `(1 - b) p(O*) - b (p(D) + p(S₁)) ≥ θ - b` AND `(1 - b) x(O*) - b (x(S₀) + x(D)) ≥ θ - b`! -/
theorem triangular_condensation_mass_concentration {n : ℕ} (H : OrientedDigraph n)
    (O S₀ D S₁ : Finset (Fin n))
    (hpart : O ∪ (S₀ ∪ (D ∪ S₁)) = Finset.univ)
    (hdisj_O : Disjoint O (S₀ ∪ (D ∪ S₁)))
    (hdisj_S₀ : Disjoint S₀ (D ∪ S₁))
    (hdisj_D : Disjoint D S₁)
    (hno_to_S₀ : ∀ u ∈ D ∪ S₁, ∀ v ∈ S₀, H.adj u v = false)
    (hno_to_D : ∀ u ∈ S₁, ∀ v ∈ D, H.adj u v = false)
    (hD_dag : ∀ A : Finset (Fin n), A.Nonempty → A ⊆ D →
      (∃ v ∈ A, ∀ u ∈ A, H.adj v u = false) ∧ (∃ v ∈ A, ∀ u ∈ A, H.adj u v = false))
    (b θ : ℝ) (hb0 : 0 ≤ b) (hbθ : b < θ) (hθ1 : θ ≤ 1)
    (hβS₀ : digraphBeta (inducedSub H S₀) ≤ b)
    (hβS₁ : digraphBeta (inducedSub H S₁) ≤ b)
    (hβS₀_rev : digraphBeta (inducedSub H.rev S₀) ≤ b)
    (hβS₁_rev : digraphBeta (inducedSub H.rev S₁) ≤ b)
    (S : Finset (Fin n)) (x p : Fin n → ℝ)
    (hx_nn : ∀ v, 0 ≤ x v) (hx_sum : ∑ v ∈ S, x v = 1) (hx_supp : ∀ v ∉ S, x v = 0)
    (hp_nn : ∀ v, 0 ≤ p v) (hp_sum : ∑ v ∈ S, p v = 1) (hp_supp : ∀ v ∉ S, p v = 0)
    (hAx : ∀ v ∈ S, θ ≤ (H.adjMat.mulVec x) v)
    (hAp : ∀ v ∈ S, θ ≤ (H.adjMat.transpose.mulVec p) v) :
    -- (1) Unconditional bottleneck floor
    ((θ - b) / (1 - b) ≤ ∑ v ∈ O, x v ∧ (θ - b) / (1 - b) ≤ ∑ v ∈ O, p v) ∧
    -- (2) Exhaustive 3-subcase triangular concentration
    (S ⊆ O ∪ S₀ ∨ S ⊆ O ∪ S₁ ∨
      (θ - b ≤ (1 - b) * (∑ v ∈ O, p v) - b * ((∑ v ∈ D, p v) + ∑ v ∈ S₁, p v) ∧
       θ - b ≤ (1 - b) * (∑ v ∈ O, x v) - b * ((∑ v ∈ S₀, x v) + ∑ v ∈ D, x v))) := by
  have h1b_pos : 0 < 1 - b := by linarith
  -- Partition sum identity for any function `f : Fin n → ℝ`:
  have hpart_sum : ∀ f : Fin n → ℝ,
      (∑ v ∈ O, f v) + (∑ v ∈ S₀, f v) + (∑ v ∈ D, f v) + (∑ v ∈ S₁, f v) = ∑ v : Fin n, f v := fun f => by
    rw [← hpart, Finset.sum_union hdisj_O, Finset.sum_union hdisj_S₀, Finset.sum_union hdisj_D]; ring
  have hx_tot : ∑ v : Fin n, x v = 1 := by
    rw [← hx_sum]; symm; exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv => hx_supp v hv
  have hp_tot : ∑ v : Fin n, p v = 1 := by
    rw [← hp_sum]; symm; exact Finset.sum_subset (Finset.subset_univ S) fun v _ hv => hp_supp v hv
  -- Helper: given ANY `B ⊆ Fin n` with `digraphBeta (inducedSub G B) ≤ b`, nonnegative `z` supported on `S`,
  -- and nonempty `S ∩ B`: there exists `v ∈ S ∩ B` with `∑_{u ∈ O_G(v) ∩ B} z u ≤ b * ∑_{u ∈ B} z u`!
  have hlow_on_B : ∀ (G : OrientedDigraph n) (B : Finset (Fin n)) (z : Fin n → ℝ),
      (∀ v, 0 ≤ z v) → (∀ v ∉ S, z v = 0) → digraphBeta (inducedSub G B) ≤ b → (S ∩ B).Nonempty →
      ∃ v ∈ S ∩ B, ∑ u ∈ G.outNbrs v ∩ B, z u ≤ b * ∑ u ∈ B, z u := by
    intro G B z hz hz_supp hβB hne
    by_cases hsum0 : ∑ u ∈ B, z u = 0
    · obtain ⟨v, hv⟩ := hne
      refine ⟨v, hv, ?_⟩
      have h0 : ∑ u ∈ G.outNbrs v ∩ B, z u = 0 :=
        Finset.sum_eq_zero fun u hu => le_antisymm
          (by rw [← hsum0]; exact Finset.single_le_sum (fun y _ => hz y) (Finset.mem_inter.mp hu).2) (hz u)
      rw [h0, hsum0, mul_zero]
    · have hpos : 0 < ∑ u ∈ B, z u := lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hz u) (Ne.symm hsum0)
      by_contra hall; push Not at hall
      let wB : Fin B.card → ℝ := fun i => z (B.equivFin.symm i).1 / ∑ u ∈ B, z u
      have hwB_law : IsProbLaw wB := ⟨fun i => div_nonneg (hz _) hpos.le, by
        simp only [wB, ← Finset.sum_div]
        rw [Equiv.sum_comp B.equivFin.symm (fun x : B => z x.1), Finset.sum_coe_sort B z, div_self (ne_of_gt hpos)]⟩
      let Pos : Finset (Fin B.card) := Finset.univ.filter fun i => 0 < wB i
      have hPos_ne : Pos.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : ∑ i : Fin B.card, wB i = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (not_lt.mp fun hp => by
            have : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [h] at this; exact Finset.notMem_empty _ this) (hwB_law.1 i)
        linarith [hwB_law.2]
      have hrow_gt : ∀ i ∈ Pos, b < ((inducedSub G B).adjMat.mulVec wB) i := fun i hi => by
        set u := (B.equivFin.symm i).1
        have huB : u ∈ B := (B.equivFin.symm i).2
        have hwi : 0 < wB i := (Finset.mem_filter.mp hi).2
        have hzu_pos : 0 < z u := (div_pos_iff_of_pos_right hpos).mp hwi
        have huS : u ∈ S := by by_contra hnot; have := hz_supp u hnot; linarith
        have hgt := hall u (Finset.mem_inter.mpr ⟨huS, huB⟩)
        have hrow_eq : ((inducedSub G B).adjMat.mulVec wB) i =
            (∑ v ∈ G.outNbrs u ∩ B, z v) / ∑ y ∈ B, z y := by
          rw [adjMat_mulVec_apply]
          simp only [wB, ← Finset.sum_div]
          congr 1
          refine Finset.sum_bij (fun j _ => (B.equivFin.symm j).1)
            (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              (B.equivFin.symm j).2⟩)
            (fun j1 _ j2 _ heq => B.equivFin.symm.injective (Subtype.ext heq))
            (fun v hv => by
              obtain ⟨hvO, hvB⟩ := Finset.mem_inter.mp hv
              exact ⟨B.equivFin ⟨v, hvB⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, u] using (Finset.mem_filter.mp hvO).2⟩,
                by simp⟩)
            (fun _ _ => rfl)
        rw [hrow_eq, lt_div_iff₀ hpos]; exact hgt
      obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image Pos
        (fun i => ((inducedSub G B).adjMat.mulVec wB) i) hPos_ne
      let b' := (b + ((inducedSub G B).adjMat.mulVec wB) i0) / 2
      have hbb' : b < b' := by have := hrow_gt i0 hi0_mem; dsimp [b']; linarith
      have hpass : PassesStrictTest (inducedSub G B).adjMat b' wB :=
        ⟨hwB_law, fun i hi => by
          have hiP : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have h1 := hi0_min i hiP
          have h2 := hrow_gt i0 hi0_mem
          dsimp [b']; linarith⟩
      exact (digraphBeta_le_iff (inducedSub G B) hb0).mp hβB b' hbb' wB hpass
  -- Helper: forward `(A1.2)` concentration when `(S ∩ (D ∪ S₁)).Nonempty`!
  have hfwd_conc : (S ∩ (D ∪ S₁)).Nonempty →
      θ - b ≤ (1 - b) * (∑ v ∈ O, x v) - b * ((∑ v ∈ S₀, x v) + ∑ v ∈ D, x v) := by
    intro hne
    by_cases hS1 : (S ∩ S₁).Nonempty
    · obtain ⟨v, hv, hlow⟩ := hlow_on_B H S₁ x hx_nn hx_supp hβS₁ hS1
      have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
      have hvS1 : v ∈ S₁ := (Finset.mem_inter.mp hv).2
      have hAxv := hAx v hvS
      rw [adjMat_mulVec_apply] at hAxv
      have hout_sub : H.outNbrs v ⊆ O ∪ S₁ := fun u hu => by
        have huv : H.adj v u = true := (Finset.mem_filter.mp hu).2
        have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
        rcases Finset.mem_union.mp hmem with hO | hrest
        · exact Finset.mem_union_left _ hO
        · rcases Finset.mem_union.mp hrest with hS0 | hDS1
          · rw [hno_to_S₀ v (Finset.mem_union_right _ hvS1) u hS0] at huv; cases huv
          · rcases Finset.mem_union.mp hDS1 with hD | hS1'
            · rw [hno_to_D v hvS1 u hD] at huv; cases huv
            · exact Finset.mem_union_right _ hS1'
      have hle : ∑ u ∈ H.outNbrs v, x u ≤ (∑ u ∈ O, x u) + ∑ u ∈ H.outNbrs v ∩ S₁, x u := by
        have hsplit : ∑ u ∈ H.outNbrs v, x u =
            (∑ u ∈ H.outNbrs v ∩ O, x u) + (∑ u ∈ H.outNbrs v ∩ S₁, x u) := by
          have hun : H.outNbrs v = (H.outNbrs v ∩ O) ∪ (H.outNbrs v ∩ S₁) := by
            ext u; simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun hu => by rcases Finset.mem_union.mp (hout_sub hu) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
                   fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
          have hdisj : Disjoint (H.outNbrs v ∩ O) (H.outNbrs v ∩ S₁) := Finset.disjoint_left.mpr fun u h1 h2 =>
            Finset.disjoint_left.mp hdisj_O (Finset.mem_inter.mp h1).2
              (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mp h2).2))
          exact (congrArg (fun T => ∑ u ∈ T, x u) hun).trans (Finset.sum_union hdisj)
        rw [hsplit]
        exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hx_nn _) le_rfl
      have hp := hpart_sum x; rw [hx_tot] at hp
      nlinarith
    · -- `S ∩ S₁ = ∅`, so `S ∩ D` is nonempty AND `∑_{u ∈ S₁} x u = 0`!
      have hSD_ne : (S ∩ D).Nonempty := by
        obtain ⟨v, hv⟩ := hne
        obtain ⟨hvS, hvDS⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp hvDS with hvD | hvS1
        · exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvD⟩⟩
        · exact absurd ⟨v, Finset.mem_inter.mpr ⟨hvS, hvS1⟩⟩ hS1
      have hxS1_0 : ∑ u ∈ S₁, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS =>
        hS1 ⟨u, Finset.mem_inter.mpr ⟨huS, hu⟩⟩
      obtain ⟨v, hv, hvsink⟩ := (hD_dag (S ∩ D) hSD_ne Finset.inter_subset_right).1
      have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
      have hvD : v ∈ D := (Finset.mem_inter.mp hv).2
      have hAxv := hAx v hvS
      rw [adjMat_mulVec_apply] at hAxv
      have hle : ∑ u ∈ H.outNbrs v, x u ≤ ∑ u ∈ O, x u := by
        have h1 : ∑ u ∈ H.outNbrs v, x u = ∑ u ∈ H.outNbrs v ∩ O, x u := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
          by_cases huS : u ∈ S
          · exfalso
            have huv : H.adj v u = true := (Finset.mem_filter.mp hu).2
            have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
            rcases Finset.mem_union.mp hmem with hO | hrest
            · exact hnot (Finset.mem_inter.mpr ⟨hu, hO⟩)
            · rcases Finset.mem_union.mp hrest with hS0 | hDS1
              · rw [hno_to_S₀ v (Finset.mem_union_left _ hvD) u hS0] at huv; cases huv
              · rcases Finset.mem_union.mp hDS1 with hD | hS1'
                · rw [hvsink u (Finset.mem_inter.mpr ⟨huS, hD⟩)] at huv; cases huv
                · exact hS1 ⟨u, Finset.mem_inter.mpr ⟨huS, hS1'⟩⟩
          · exact hx_supp u huS
        rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hx_nn _
      have hp := hpart_sum x; rw [hx_tot, hxS1_0] at hp
      nlinarith
  -- Reverse `(A1.2)` concentration when `(S ∩ (S₀ ∪ D)).Nonempty`!
  have hrev_conc : (S ∩ (S₀ ∪ D)).Nonempty →
      θ - b ≤ (1 - b) * (∑ v ∈ O, p v) - b * ((∑ v ∈ D, p v) + ∑ v ∈ S₁, p v) := by
    intro hne
    have hAp_rev : ∀ v ∈ S, θ ≤ ∑ u ∈ H.rev.outNbrs v, p u := fun v hv => by
      have h1 := hAp v hv
      rw [adjMat_transpose_mulVec_apply] at h1
      exact h1
    by_cases hS0 : (S ∩ S₀).Nonempty
    · obtain ⟨v, hv, hlow⟩ := hlow_on_B H.rev S₀ p hp_nn hp_supp hβS₀_rev hS0
      have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
      have hvS0 : v ∈ S₀ := (Finset.mem_inter.mp hv).2
      have hApv := hAp_rev v hvS
      have hin_sub : H.rev.outNbrs v ⊆ O ∪ S₀ := fun u hu => by
        have huv : H.adj u v = true := (Finset.mem_filter.mp hu).2
        have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
        rcases Finset.mem_union.mp hmem with hO | hrest
        · exact Finset.mem_union_left _ hO
        · rcases Finset.mem_union.mp hrest with hS0' | hDS1
          · exact Finset.mem_union_right _ hS0'
          · rw [hno_to_S₀ u hDS1 v hvS0] at huv; cases huv
      have hle : ∑ u ∈ H.rev.outNbrs v, p u ≤ (∑ u ∈ O, p u) + ∑ u ∈ H.rev.outNbrs v ∩ S₀, p u := by
        have hsplit : ∑ u ∈ H.rev.outNbrs v, p u =
            (∑ u ∈ H.rev.outNbrs v ∩ O, p u) + (∑ u ∈ H.rev.outNbrs v ∩ S₀, p u) := by
          have hun : H.rev.outNbrs v = (H.rev.outNbrs v ∩ O) ∪ (H.rev.outNbrs v ∩ S₀) := by
            ext u; simp only [Finset.mem_union, Finset.mem_inter]
            exact ⟨fun hu => by rcases Finset.mem_union.mp (hin_sub hu) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
                   fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
          have hdisj : Disjoint (H.rev.outNbrs v ∩ O) (H.rev.outNbrs v ∩ S₀) := Finset.disjoint_left.mpr fun u h1 h2 =>
            Finset.disjoint_left.mp hdisj_O (Finset.mem_inter.mp h1).2
              (Finset.mem_union_left _ (Finset.mem_inter.mp h2).2)
          exact (congrArg (fun T => ∑ u ∈ T, p u) hun).trans (Finset.sum_union hdisj)
        rw [hsplit]
        exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hp_nn _) le_rfl
      have hp := hpart_sum p; rw [hp_tot] at hp
      nlinarith
    · have hSD_ne : (S ∩ D).Nonempty := by
        obtain ⟨v, hv⟩ := hne
        obtain ⟨hvS, hvSD⟩ := Finset.mem_inter.mp hv
        rcases Finset.mem_union.mp hvSD with hvS0 | hvD
        · exact absurd ⟨v, Finset.mem_inter.mpr ⟨hvS, hvS0⟩⟩ hS0
        · exact ⟨v, Finset.mem_inter.mpr ⟨hvS, hvD⟩⟩
      have hpS0_0 : ∑ u ∈ S₀, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
        hS0 ⟨u, Finset.mem_inter.mpr ⟨huS, hu⟩⟩
      obtain ⟨v, hv, hvsrc⟩ := (hD_dag (S ∩ D) hSD_ne Finset.inter_subset_right).2
      have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
      have hvD : v ∈ D := (Finset.mem_inter.mp hv).2
      have hApv := hAp_rev v hvS
      have hle : ∑ u ∈ H.rev.outNbrs v, p u ≤ ∑ u ∈ O, p u := by
        have h1 : ∑ u ∈ H.rev.outNbrs v, p u = ∑ u ∈ H.rev.outNbrs v ∩ O, p u := by
          symm; refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
          by_cases huS : u ∈ S
          · exfalso
            have huv : H.adj u v = true := (Finset.mem_filter.mp hu).2
            have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
            rcases Finset.mem_union.mp hmem with hO | hrest
            · exact hnot (Finset.mem_inter.mpr ⟨hu, hO⟩)
            · rcases Finset.mem_union.mp hrest with hS0' | hDS1
              · exact hS0 ⟨u, Finset.mem_inter.mpr ⟨huS, hS0'⟩⟩
              · rcases Finset.mem_union.mp hDS1 with hD | hS1'
                · rw [hvsrc u (Finset.mem_inter.mpr ⟨huS, hD⟩)] at huv; cases huv
                · rw [hno_to_D u hS1' v hvD] at huv; cases huv
          · exact hp_supp u huS
        rw [h1]; exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hp_nn _
      have hp := hpart_sum p; rw [hp_tot, hpS0_0] at hp
      nlinarith
  -- Unconditional bottleneck floor for `x` and `p`!
  have hxO_floor : (θ - b) / (1 - b) ≤ ∑ v ∈ O, x v := by
    rw [div_le_iff₀ h1b_pos]
    by_cases h1 : (S ∩ (D ∪ S₁)).Nonempty
    · have h := hfwd_conc h1
      have hnn : 0 ≤ b * ((∑ v ∈ S₀, x v) + ∑ v ∈ D, x v) :=
        mul_nonneg hb0 (add_nonneg (Finset.sum_nonneg fun _ _ => hx_nn _) (Finset.sum_nonneg fun _ _ => hx_nn _))
      linarith
    · by_cases h2 : (S ∩ S₀).Nonempty
      · obtain ⟨v, hv, hlow⟩ := hlow_on_B H S₀ x hx_nn hx_supp hβS₀ h2
        have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
        have hAxv := hAx v hvS
        rw [adjMat_mulVec_apply] at hAxv
        have hxDS1 : (∑ u ∈ D, x u) + (∑ u ∈ S₁, x u) = 0 := by
          have hD0 : ∑ u ∈ D, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left _ hu⟩⟩
          have hS10 : ∑ u ∈ S₁, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ hu⟩⟩
          linarith
        have hle : ∑ u ∈ H.outNbrs v, x u ≤ (∑ u ∈ O, x u) + ∑ u ∈ H.outNbrs v ∩ S₀, x u := by
          have hsplit : ∑ u ∈ H.outNbrs v, x u =
              (∑ u ∈ H.outNbrs v ∩ O, x u) + (∑ u ∈ H.outNbrs v ∩ S₀, x u) := by
            have hsub : ∑ u ∈ H.outNbrs v, x u = ∑ u ∈ H.outNbrs v ∩ (O ∪ S₀), x u := by
              symm; refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
              exact hx_supp u fun huS => by
                have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
                rcases Finset.mem_union.mp hmem with hO | hrest
                · exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_left _ hO⟩)
                · rcases Finset.mem_union.mp hrest with hS0 | hDS1
                  · exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_right _ hS0⟩)
                  · exact h1 ⟨u, Finset.mem_inter.mpr ⟨huS, hDS1⟩⟩
            have hun : H.outNbrs v ∩ (O ∪ S₀) = (H.outNbrs v ∩ O) ∪ (H.outNbrs v ∩ S₀) := Finset.inter_union_distrib_left _ _ _
            have hdisj : Disjoint (H.outNbrs v ∩ O) (H.outNbrs v ∩ S₀) := Finset.disjoint_left.mpr fun u hu1 hu2 =>
              Finset.disjoint_left.mp hdisj_O (Finset.mem_inter.mp hu1).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hu2).2)
            rw [hsub, hun, Finset.sum_union hdisj]
          rw [hsplit]
          exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hx_nn _) le_rfl
        have hp := hpart_sum x; rw [hx_tot] at hp
        nlinarith
      · -- `S ⊆ O` so `x(O) = 1`!
        have hxO1 : ∑ v ∈ O, x v = 1 := by
          have hp := hpart_sum x; rw [hx_tot] at hp
          have hS0 : ∑ u ∈ S₀, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS => h2 ⟨u, Finset.mem_inter.mpr ⟨huS, hu⟩⟩
          have hD0 : ∑ u ∈ D, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left _ hu⟩⟩
          have hS10 : ∑ u ∈ S₁, x u = 0 := Finset.sum_eq_zero fun u hu => hx_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ hu⟩⟩
          linarith
        rw [hxO1]; linarith
  have hpO_floor : (θ - b) / (1 - b) ≤ ∑ v ∈ O, p v := by
    rw [div_le_iff₀ h1b_pos]
    by_cases h1 : (S ∩ (S₀ ∪ D)).Nonempty
    · have h := hrev_conc h1
      have hnn : 0 ≤ b * ((∑ v ∈ D, p v) + ∑ v ∈ S₁, p v) :=
        mul_nonneg hb0 (add_nonneg (Finset.sum_nonneg fun _ _ => hp_nn _) (Finset.sum_nonneg fun _ _ => hp_nn _))
      linarith
    · by_cases h2 : (S ∩ S₁).Nonempty
      · obtain ⟨v, hv, hlow⟩ := hlow_on_B H.rev S₁ p hp_nn hp_supp hβS₁_rev h2
        have hvS : v ∈ S := (Finset.mem_inter.mp hv).1
        have hApv : θ ≤ ∑ u ∈ H.rev.outNbrs v, p u := by
          have h := hAp v hvS
          rw [adjMat_transpose_mulVec_apply] at h
          exact h
        have hpS0D : (∑ u ∈ S₀, p u) + (∑ u ∈ D, p u) = 0 := by
          have hS0 : ∑ u ∈ S₀, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left _ hu⟩⟩
          have hD0 : ∑ u ∈ D, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ hu⟩⟩
          linarith
        have hle : ∑ u ∈ H.rev.outNbrs v, p u ≤ (∑ u ∈ O, p u) + ∑ u ∈ H.rev.outNbrs v ∩ S₁, p u := by
          have hsplit : ∑ u ∈ H.rev.outNbrs v, p u =
              (∑ u ∈ H.rev.outNbrs v ∩ O, p u) + (∑ u ∈ H.rev.outNbrs v ∩ S₁, p u) := by
            have hsub : ∑ u ∈ H.rev.outNbrs v, p u = ∑ u ∈ H.rev.outNbrs v ∩ (O ∪ S₁), p u := by
              symm; refine Finset.sum_subset Finset.inter_subset_left fun u hu hnot => ?_
              exact hp_supp u fun huS => by
                have hmem : u ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ u
                rcases Finset.mem_union.mp hmem with hO | hrest
                · exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_left _ hO⟩)
                · rcases Finset.mem_union.mp hrest with hS0 | hDS1
                  · exact h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left _ hS0⟩⟩
                  · rcases Finset.mem_union.mp hDS1 with hD | hS1'
                    · exact h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ hD⟩⟩
                    · exact hnot (Finset.mem_inter.mpr ⟨hu, Finset.mem_union_right _ hS1'⟩)
            have hun : H.rev.outNbrs v ∩ (O ∪ S₁) = (H.rev.outNbrs v ∩ O) ∪ (H.rev.outNbrs v ∩ S₁) := Finset.inter_union_distrib_left _ _ _
            have hdisj : Disjoint (H.rev.outNbrs v ∩ O) (H.rev.outNbrs v ∩ S₁) := Finset.disjoint_left.mpr fun u hu1 hu2 =>
              Finset.disjoint_left.mp hdisj_O (Finset.mem_inter.mp hu1).2
                (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mp hu2).2))
            rw [hsub, hun, Finset.sum_union hdisj]
          rw [hsplit]
          exact add_le_add (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hp_nn _) le_rfl
        have hp := hpart_sum p; rw [hp_tot] at hp
        nlinarith
      · have hpO1 : ∑ v ∈ O, p v = 1 := by
          have hp := hpart_sum p; rw [hp_tot] at hp
          have hS0 : ∑ u ∈ S₀, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_left _ hu⟩⟩
          have hD0 : ∑ u ∈ D, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
            h1 ⟨u, Finset.mem_inter.mpr ⟨huS, Finset.mem_union_right _ hu⟩⟩
          have hS10 : ∑ u ∈ S₁, p u = 0 := Finset.sum_eq_zero fun u hu => hp_supp u fun huS =>
            h2 ⟨u, Finset.mem_inter.mpr ⟨huS, hu⟩⟩
          linarith
        rw [hpO1]; linarith
  refine ⟨⟨hxO_floor, hpO_floor⟩, ?_⟩
  by_cases hA : (S ∩ (D ∪ S₁)).Nonempty
  · by_cases hB : (S ∩ (S₀ ∪ D)).Nonempty
    · exact Or.inr (Or.inr ⟨hrev_conc hB, hfwd_conc hA⟩)
    · right; left
      intro v hv
      have hmem : v ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ v
      rcases Finset.mem_union.mp hmem with hO | hrest
      · exact Finset.mem_union_left _ hO
      · rcases Finset.mem_union.mp hrest with hS0 | hDS1
        · exfalso; exact hB ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_union_left _ hS0⟩⟩
        · rcases Finset.mem_union.mp hDS1 with hD | hS1
          · exfalso; exact hB ⟨v, Finset.mem_inter.mpr ⟨hv, Finset.mem_union_right _ hD⟩⟩
          · exact Finset.mem_union_right _ hS1
  · left
    intro v hv
    have hmem : v ∈ O ∪ (S₀ ∪ (D ∪ S₁)) := hpart.symm ▸ Finset.mem_univ v
    rcases Finset.mem_union.mp hmem with hO | hrest
    · exact Finset.mem_union_left _ hO
    · rcases Finset.mem_union.mp hrest with hS0 | hDS1
      · exact Finset.mem_union_right _ hS0
      · exfalso; exact hA ⟨v, Finset.mem_inter.mpr ⟨hv, hDS1⟩⟩

/-- **Valid Cut #1 (3-Cycle-Free `T₁`-Bound, `V67` Thm A1.3(c)):**
    On ANY `QFree(3)` digraph `H`, for ANY support `S`, probability law `x ∈ Δ(S)` obeying
    `(A x)_v ≥ θ` on `S` (`0 < θ`), and any vertex `v` with `0 ≤ β_v^+` upper-bounding `β(H[N^+(v)])`:
    `x v + (Aᵀ x)_v + (1 - β_v^+) * (A x)_v + θ * 1_{v ∈ S} ≤ 1`! -/
theorem qfree3_valid_cut1_t1_bound {n : ℕ} (H : OrientedDigraph n) (hfree : ¬H.hasDirectedCycleLe 3)
    (S : Finset (Fin n)) (x : Fin n → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hx_nn : ∀ u, 0 ≤ x u) (hx_sum : ∑ u ∈ S, x u = 1) (hx_supp : ∀ u ∉ S, x u = 0)
    (hAx : ∀ u ∈ S, θ ≤ (H.adjMat.mulVec x) u)
    (v : Fin n) (βv : ℝ) (hβv_nn : 0 ≤ βv) (hβv : digraphBeta (inducedSub H (H.outNbrs v)) ≤ βv) :
    x v + (H.adjMat.transpose.mulVec x) v + (1 - βv) * (H.adjMat.mulVec x) v +
      (if v ∈ S then θ else 0) ≤ 1 := by
  have hx_tot : ∑ u : Fin n, x u = 1 := by
    rw [← hx_sum]; symm; exact Finset.sum_subset (Finset.subset_univ S) fun u _ hu => hx_supp u hu
  have hAx_eq : (H.adjMat.mulVec x) v = ∑ u ∈ H.outNbrs v, x u := adjMat_mulVec_apply H x v
  have hATx_eq : (H.adjMat.transpose.mulVec x) v = ∑ u ∈ H.inNbrs v, x u := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat,
      Matrix.of_apply, OrientedDigraph.inNbrs]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  -- Pairwise disjointness of `{v}`, `H.inNbrs v`, `H.outNbrs v`, and `R = univ \ ({v} ∪ I(v) ∪ O(v))`.
  have hv_notI : v ∉ H.inNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
  have hv_notO : v ∉ H.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [H.irrefl] at this; cases this
  have hIO_disj : Disjoint (H.inNbrs v) (H.outNbrs v) := Finset.disjoint_left.mpr fun u hI hO => by
    have h1 := (Finset.mem_filter.mp hI).2; have h2 := (Finset.mem_filter.mp hO).2
    rw [H.antisymm u v h1] at h2; cases h2
  let T₁ := H.outNbrs v
  let B3 : Finset (Fin n) := insert v (H.inNbrs v ∪ T₁)
  let R : Finset (Fin n) := Finset.univ \ B3
  have hpart4 : x v + (∑ u ∈ H.inNbrs v, x u) + (∑ u ∈ T₁, x u) + (∑ u ∈ R, x u) = 1 := by
    have h1 : (∑ u ∈ B3, x u) + (∑ u ∈ R, x u) = 1 := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ B3), hx_tot]
    have h2 : ∑ u ∈ B3, x u = x v + (∑ u ∈ H.inNbrs v, x u) + (∑ u ∈ T₁, x u) := by
      rw [Finset.sum_insert (by simp [hv_notI, hv_notO, T₁]), Finset.sum_union hIO_disj]; ring
    linarith
  by_cases hvS : v ∈ S
  · simp only [hvS, ↓reduceIte, hAx_eq, hATx_eq]
    have hT1_pos : 0 < ∑ u ∈ T₁, x u := lt_of_lt_of_le hθ (hAx_eq ▸ hAx v hvS)
    -- Find `w ∈ S ∩ T₁` with `∑_{u ∈ O(w) ∩ T₁} x u ≤ βv * ∑_{u ∈ T₁} x u`!
    have hlow : ∃ w ∈ S ∩ T₁, ∑ u ∈ H.outNbrs w ∩ T₁, x u ≤ βv * ∑ u ∈ T₁, x u := by
      by_contra hall; push Not at hall
      let wT : Fin T₁.card → ℝ := fun i => x (T₁.equivFin.symm i).1 / ∑ u ∈ T₁, x u
      have hwT_law : IsProbLaw wT := ⟨fun i => div_nonneg (hx_nn _) hT1_pos.le, by
        simp only [wT, ← Finset.sum_div]
        rw [Equiv.sum_comp T₁.equivFin.symm (fun y : T₁ => x y.1), Finset.sum_coe_sort T₁ x, div_self (ne_of_gt hT1_pos)]⟩
      let Pos : Finset (Fin T₁.card) := Finset.univ.filter fun i => 0 < wT i
      have hPos_ne : Pos.Nonempty := by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : ∑ i : Fin T₁.card, wT i = 0 := Finset.sum_eq_zero fun i _ =>
          le_antisymm (not_lt.mp fun hp => by
            have : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
            rw [h] at this; exact Finset.notMem_empty _ this) (hwT_law.1 i)
        linarith [hwT_law.2]
      have hrow_gt : ∀ i ∈ Pos, βv < ((inducedSub H T₁).adjMat.mulVec wT) i := fun i hi => by
        set w := (T₁.equivFin.symm i).1
        have hwT1 : w ∈ T₁ := (T₁.equivFin.symm i).2
        have hxw : 0 < x w := (div_pos_iff_of_pos_right hT1_pos).mp (Finset.mem_filter.mp hi).2
        have hwS : w ∈ S := by by_contra hnot; have := hx_supp w hnot; linarith
        have hgt := hall w (Finset.mem_inter.mpr ⟨hwS, hwT1⟩)
        have hrow_eq : ((inducedSub H T₁).adjMat.mulVec wT) i =
            (∑ u ∈ H.outNbrs w ∩ T₁, x u) / ∑ u ∈ T₁, x u := by
          rw [adjMat_mulVec_apply]
          simp only [wT, ← Finset.sum_div]; congr 1
          refine Finset.sum_bij (fun j _ => (T₁.equivFin.symm j).1)
            (fun j hj => Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
              (T₁.equivFin.symm j).2⟩)
            (fun j1 _ j2 _ heq => T₁.equivFin.symm.injective (Subtype.ext heq))
            (fun u hu => by
              obtain ⟨huO, huT⟩ := Finset.mem_inter.mp hu
              exact ⟨T₁.equivFin ⟨u, huT⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [inducedSub, inducedDigraph, w] using (Finset.mem_filter.mp huO).2⟩,
                by simp⟩)
            (fun _ _ => rfl)
        rw [hrow_eq, lt_div_iff₀ hT1_pos]; exact hgt
      obtain ⟨i0, hi0_mem, hi0_min⟩ := Finset.exists_min_image Pos
        (fun i => ((inducedSub H T₁).adjMat.mulVec wT) i) hPos_ne
      let b' := (βv + ((inducedSub H T₁).adjMat.mulVec wT) i0) / 2
      have hpass : PassesStrictTest (inducedSub H T₁).adjMat b' wT :=
        ⟨hwT_law, fun i hi => by
          have hiP : i ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
          have h1 := hi0_min i hiP; have h2 := hrow_gt i0 hi0_mem; dsimp [b']; linarith⟩
      exact (digraphBeta_le_iff (inducedSub H T₁) hβv_nn).mp hβv b'
        (by have := hrow_gt i0 hi0_mem; dsimp [b']; linarith) wT hpass
    obtain ⟨w, hw, hw_low⟩ := hlow
    have hwS : w ∈ S := (Finset.mem_inter.mp hw).1
    have hvw : H.adj v w = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2
    -- Since `H` is `QFree(3)` and `v → w`, `H.outNbrs w ⊆ T₁ ∪ R`!
    have hw_sub : H.outNbrs w ⊆ T₁ ∪ R := fun u hu => by
      have hwu : H.adj w u = true := (Finset.mem_filter.mp hu).2
      by_cases huT : u ∈ T₁
      · exact Finset.mem_union_left _ huT
      · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun huB => ?_⟩)
        rcases Finset.mem_insert.mp huB with huv_eq | huIO
        · rw [huv_eq] at hwu; rw [H.antisymm v w hvw] at hwu; cases hwu
        · rcases Finset.mem_union.mp huIO with huI | huT'
          · have huv : H.adj u v = true := (Finset.mem_filter.mp huI).2
            exact hfree ⟨3, by omega, by omega, v, ⟨w, hvw, ⟨u, hwu, ⟨v, huv, rfl⟩⟩⟩⟩
          · exact huT huT'
    have hAxw := hAx w hwS
    rw [adjMat_mulVec_apply] at hAxw
    have hw_le : ∑ u ∈ H.outNbrs w, x u ≤ (∑ u ∈ H.outNbrs w ∩ T₁, x u) + ∑ u ∈ R, x u := by
      have hsplit : ∑ u ∈ H.outNbrs w, x u =
          (∑ u ∈ H.outNbrs w ∩ T₁, x u) + (∑ u ∈ H.outNbrs w ∩ R, x u) := by
        have hun : H.outNbrs w = (H.outNbrs w ∩ T₁) ∪ (H.outNbrs w ∩ R) := by
          ext u; simp only [Finset.mem_union, Finset.mem_inter]
          exact ⟨fun hu => by rcases Finset.mem_union.mp (hw_sub hu) with h | h; exact Or.inl ⟨hu, h⟩; exact Or.inr ⟨hu, h⟩,
                 fun h => by rcases h with ⟨hu, _⟩ | ⟨hu, _⟩ <;> exact hu⟩
        have hdisj : Disjoint (H.outNbrs w ∩ T₁) (H.outNbrs w ∩ R) := Finset.disjoint_left.mpr fun u h1 h2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2
            (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_inter.mp h1).2))
        exact (congrArg (fun T => ∑ u ∈ T, x u) hun).trans (Finset.sum_union hdisj)
      rw [hsplit]
      exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => hx_nn _)
    linarith
  · simp only [hvS, ↓reduceIte, add_zero, hx_supp v hvS, zero_add, hAx_eq, hATx_eq]
    have hR_nn : 0 ≤ ∑ u ∈ R, x u := Finset.sum_nonneg fun _ _ => hx_nn _
    have hT_nn : 0 ≤ ∑ u ∈ T₁, x u := Finset.sum_nonneg fun _ _ => hx_nn _
    have hxv0 : x v = 0 := hx_supp v hvS
    nlinarith

/-- **Dual Bilinear Potential Law (`V67` Thm A1.3(d)):**
    1. **Forward-Closed Set Mass Law:** On ANY digraph `H` with `x, q ≥ 0`, `β* > 0`,
       `∀ u, β* * q u ≤ q u * (A x)_u` and `∀ w, x w * (Aᵀ q)_w ≤ β* * x w`, if every out-neighbor
       of `U` lies in `V_tgt`, then `∑ u ∈ U, q u ≤ ∑ w ∈ V_tgt, x w`!
    2. **General Active-Biclique Bilinear Law (`qᵀ Ψ_f ≤ xᵀ Φ_f`):** On ANY finite family of
       nonempty pairs `(T_i, U_i)` (`i : Fin h`) with intersection adjacency `A_{ij} = 1[(U_i ∩ T_j).Nonempty]`,
       for ANY nonnegative potential `f : Fin m → ℝ`, `Φ_f(i) = max_{T_i} f`, `Ψ_f(i) = min_{U_i} f`,
       and primal-dual pair `(x, q)` (`x, q ≥ 0, β* > 0, A x ≥ β* 1, Aᵀ q ≤ β* 1`),
       `∑ i, q i * Ψ_f i ≤ ∑ i, x i * Φ_f i`! -/
theorem dual_bilinear_potential_law :
    -- (1) Forward-closed set mass law (`q(S₁) ≤ x(O* ∪ S₁)`, `q(D ∪ S₁) ≤ x(O* ∪ D ∪ S₁)`)
    (∀ {n : ℕ} (H : OrientedDigraph n) (x q : Fin n → ℝ) (βstar : ℝ),
      0 < βstar → (∀ u, 0 ≤ x u) → (∀ u, 0 ≤ q u) →
      (∀ u, βstar * q u ≤ q u * (H.adjMat.mulVec x) u) →
      (∀ w, x w * (H.adjMat.transpose.mulVec q) w ≤ βstar * x w) →
      ∀ (U Vtgt : Finset (Fin n)), (∀ u ∈ U, ∀ w : Fin n, H.adj u w = true → w ∈ Vtgt) →
        ∑ u ∈ U, q u ≤ ∑ w ∈ Vtgt, x w) ∧
    -- (2) General biclique bilinear potential law `qᵀ Ψ_f ≤ xᵀ Φ_f`
    (∀ {m h : ℕ} (T U : Fin h → Finset (Fin m))
      (hT : ∀ i : Fin h, (T i).Nonempty) (hU : ∀ i : Fin h, (U i).Nonempty)
      (f : Fin m → ℝ) (_hf : ∀ z : Fin m, 0 ≤ f z)
      (x q : Fin h → ℝ) (βstar : ℝ),
      0 < βstar → (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ q i) →
      (∀ i, βstar * q i ≤ q i * ((bicliquePairAdj T U).mulVec x) i) →
      (∀ j, x j * ((bicliquePairAdj T U).transpose.mulVec q) j ≤ βstar * x j) →
      ∑ i : Fin h, q i * (U i).inf' (hU i) f ≤ ∑ j : Fin h, x j * (T j).sup' (hT j) f) := by
  constructor
  · intro n H x q βstar hβ hx hq hAx hATq U Vtgt hclosed
    have h1 : βstar * ∑ u ∈ U, q u ≤ ∑ u ∈ U, ∑ w ∈ Vtgt, q u * H.adjMat u w * x w := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ U, βstar * q u
          ≤ ∑ u ∈ U, q u * (H.adjMat.mulVec x) u := Finset.sum_le_sum fun u _ => hAx u
        _ = ∑ u ∈ U, ∑ w : Fin n, q u * H.adjMat u w * x w :=
              Finset.sum_congr rfl fun u _ => by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ u ∈ U, ∑ w ∈ Vtgt, q u * H.adjMat u w * x w :=
              Finset.sum_congr rfl fun u hu => by
                symm; refine Finset.sum_subset (Finset.subset_univ Vtgt) fun w _ hw => ?_
                have hno : H.adj u w = false := by
                  by_cases ha : H.adj u w = true
                  · exact absurd (hclosed u hu w ha) hw
                  · exact Bool.eq_false_iff.mpr ha
                simp [OrientedDigraph.adjMat, hno]
    have h2 : ∑ u ∈ U, ∑ w ∈ Vtgt, q u * H.adjMat u w * x w ≤ βstar * ∑ w ∈ Vtgt, x w := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ w ∈ Vtgt, ∑ u ∈ U, q u * H.adjMat u w * x w
          ≤ ∑ w ∈ Vtgt, ∑ u : Fin n, q u * H.adjMat u w * x w :=
              Finset.sum_le_sum fun w _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) fun u _ _ => by
                have hA : 0 ≤ H.adjMat u w := by dsimp [OrientedDigraph.adjMat]; split_ifs <;> norm_num
                exact mul_nonneg (mul_nonneg (hq u) hA) (hx w)
        _ = ∑ w ∈ Vtgt, x w * (H.adjMat.transpose.mulVec q) w :=
              Finset.sum_congr rfl fun w _ => by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ => by ring
        _ ≤ ∑ w ∈ Vtgt, βstar * x w := Finset.sum_le_sum fun w _ => hATq w
    nlinarith
  · intro m h T U hT hU f hf x q βstar hβ hx hq hAx hATq
    let Φ : Fin h → ℝ := fun j => (T j).sup' (hT j) f
    let Ψ : Fin h → ℝ := fun i => (U i).inf' (hU i) f
    have hΨ_nn : ∀ i, 0 ≤ Ψ i := fun i => (Finset.le_inf'_iff _ _).mpr fun z _ => hf z
    have hΦ_nn : ∀ j, 0 ≤ Φ j := fun j => by
      obtain ⟨z, hz⟩ := hT j; exact le_trans (hf z) (Finset.le_sup' f hz)
    have hA_le : ∀ i j : Fin h, bicliquePairAdj T U i j * Ψ i ≤ bicliquePairAdj T U i j * Φ j := fun i j => by
      dsimp only [bicliquePairAdj, Matrix.of_apply]
      split_ifs with hne
      · obtain ⟨w, hw⟩ := hne
        have h1 : Ψ i ≤ f w := Finset.inf'_le f (Finset.mem_inter.mp hw).1
        have h2 : f w ≤ Φ j := Finset.le_sup' f (Finset.mem_inter.mp hw).2
        linarith
      · simp
    have h1 : βstar * ∑ i : Fin h, q i * Ψ i ≤
        ∑ i : Fin h, ∑ j : Fin h, q i * x j * (bicliquePairAdj T U i j * Ψ i) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin h, βstar * (q i * Ψ i)
          = ∑ i : Fin h, (βstar * q i) * Ψ i := Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : Fin h, (q i * ((bicliquePairAdj T U).mulVec x) i) * Ψ i :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hAx i) (hΨ_nn i)
        _ = ∑ i : Fin h, ∑ j : Fin h, q i * x j * (bicliquePairAdj T U i j * Ψ i) :=
              Finset.sum_congr rfl fun i _ => by
                simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ i : Fin h, ∑ j : Fin h, q i * x j * (bicliquePairAdj T U i j * Ψ i) ≤
        ∑ i : Fin h, ∑ j : Fin h, q i * x j * (bicliquePairAdj T U i j * Φ j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hA_le i j) (mul_nonneg (hq i) (hx j))
    have h3 : ∑ i : Fin h, ∑ j : Fin h, q i * x j * (bicliquePairAdj T U i j * Φ j) ≤
        βstar * ∑ j : Fin h, x j * Φ j := by
      rw [Finset.sum_comm, Finset.mul_sum]
      calc ∑ j : Fin h, ∑ i : Fin h, q i * x j * (bicliquePairAdj T U i j * Φ j)
          = ∑ j : Fin h, (x j * ((bicliquePairAdj T U).transpose.mulVec q) j) * Φ j :=
              Finset.sum_congr rfl fun j _ => by
                simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ j : Fin h, (βstar * x j) * Φ j :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hATq j) (hΦ_nn j)
        _ = ∑ j : Fin h, βstar * (x j * Φ j) := Finset.sum_congr rfl fun j _ => by ring
    nlinarith

end DATG.Capstone

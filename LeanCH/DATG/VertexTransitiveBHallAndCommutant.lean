/-
  LeanCH/DATG/VertexTransitiveBHallAndCommutant.lean
  Stage `§5.21` Modular Leaf Module #1 (from Astra Closure Strike 1):
  - **Part 1 — Universal Vertex-Transitive Oriented Closure (`Thm 2` & `Conj C3-NA`):**
    10-line Hamidoune submodular-atom proof with ZERO group theory!
    `vertexTransitive_oriented_hallSucc`, `vertexTransitive_oriented_hallPred`,
    `vertexTransitive_oriented_bHall`, `vertexTransitive_oriented_eqc2`,
    `vertexTransitive_oriented_qfree4_ch4`, `vertexTransitive_oriented_bUnifHalfHall`,
    and `nonabelian_group_qfree2_cayley_hall` (ALL finite groups, both product orders!).
  - **Part 2 — Uniform Half-NonArc Split on ALL TT-Free Oriented Graphs (`Thm 3`):**
    `BUnifHalfHall`, `ttFree_oriented_bUnifHalfHall`, and `ttFree_oriented_bMHall`.
  - **Part 3 — All-Rank, All-Characteristic `Conj 3A-C1b` & All-Rank TT-Free Eulerian
    Sylvester Injectivity (`Lemma 4`, `Thm 5`, `Cor 5.1`):**
    `generic_nilpotent_chain_exists_lt_inDeg`, `eulerian_scaled_commutant_eq_zero`,
    `eulerian_independent_commutant_eq_zero`,
    `ttFree_eulerian_detuned_sylvester_injective`, and
    `ttFree_eulerian_untied_sylvester_injective`
    (plus general loopless `Bool`-digraph versions allowing opposite arcs!).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.SixRegularCH4AndBHall

open scoped BigOperators Classical Pointwise
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.21A. Universal Vertex-Transitive `HallSucc`/`HallPred`/`BHall`/`EQC2`,
            Non-Abelian `C3-NA`, TT-Free Uniform Half-Split, and All-Rank
            All-Characteristic Scaled & Independent Commutants
    ========================================================================== -/

/-! ### Part 1 — Hamidoune Universal Vertex-Transitive Oriented Closure (`Thm 2`) -/

private def vtOutClos {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.biUnion D.outNbrs

private def vtBdry {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) : ℕ :=
  (vtOutClos D S).card - S.card

private lemma vtOutClos_subset {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    S ⊆ vtOutClos D S :=
  Finset.subset_union_left

private lemma vtBdry_eq_sdiff_card {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    vtBdry D S = (vtOutClos D S \ S).card := by
  have h := Finset.card_sdiff_add_card_eq_card (vtOutClos_subset D S)
  unfold vtBdry; omega

private lemma vtBdry_submod {n : ℕ} (D : OrientedDigraph n) (X Y : Finset (Fin n)) :
    vtBdry D (X ∪ Y) + vtBdry D (X ∩ Y) ≤ vtBdry D X + vtBdry D Y := by
  have hU : vtOutClos D (X ∪ Y) = vtOutClos D X ∪ vtOutClos D Y := by
    ext w; simp only [vtOutClos, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro ((hx | hy) | ⟨a, hx | hy, haw⟩)
      · exact Or.inl (Or.inl hx)
      · exact Or.inr (Or.inl hy)
      · exact Or.inl (Or.inr ⟨a, hx, haw⟩)
      · exact Or.inr (Or.inr ⟨a, hy, haw⟩)
    · rintro ((hx | ⟨a, hx, haw⟩) | (hy | ⟨a, hy, haw⟩))
      · exact Or.inl (Or.inl hx)
      · exact Or.inr ⟨a, Or.inl hx, haw⟩
      · exact Or.inl (Or.inr hy)
      · exact Or.inr ⟨a, Or.inr hy, haw⟩
  have hI : vtOutClos D (X ∩ Y) ⊆ vtOutClos D X ∩ vtOutClos D Y := fun w hw => by
    simp only [vtOutClos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hw ⊢
    rcases hw with ⟨hx, hy⟩ | ⟨u, ⟨hx, hy⟩, huw⟩
    · exact ⟨Or.inl hx, Or.inl hy⟩
    · exact ⟨Or.inr ⟨u, hx, huw⟩, Or.inr ⟨u, hy, huw⟩⟩
  have hG1 := Finset.card_union_add_card_inter (vtOutClos D X) (vtOutClos D Y)
  have hG2 := Finset.card_le_card hI
  have hS := Finset.card_union_add_card_inter X Y
  have h1 := Finset.card_le_card (vtOutClos_subset D (X ∪ Y))
  have h2 := Finset.card_le_card (vtOutClos_subset D (X ∩ Y))
  have h3 := Finset.card_le_card (vtOutClos_subset D X)
  have h4 := Finset.card_le_card (vtOutClos_subset D Y)
  have hGU : (vtOutClos D (X ∪ Y)).card = (vtOutClos D X ∪ vtOutClos D Y).card := congrArg Finset.card hU
  unfold vtBdry; omega

private lemma vtBdry_map_aut {n : ℕ} (D : OrientedDigraph n) (σ : Equiv.Perm (Fin n))
    (haut : ∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) (S : Finset (Fin n)) :
    vtBdry D (S.image σ) = vtBdry D S := by
  have hclos : vtOutClos D (S.image σ) = (vtOutClos D S).image σ := by
    ext w; simp only [vtOutClos, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, huw⟩)
      · exact ⟨u, Or.inl hu, rfl⟩
      · refine ⟨σ.symm w, Or.inr ⟨u, hu, ?_⟩, σ.apply_symm_apply w⟩
        have h := haut u (σ.symm w)
        rw [σ.apply_symm_apply] at h; exact h.symm.trans huw
    · rintro ⟨v, hv | ⟨u, hu, huv⟩, rfl⟩
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨σ u, ⟨u, hu, rfl⟩, (haut u v).trans huv⟩
  unfold vtBdry; rw [hclos, Finset.card_image_of_injective _ σ.injective,
    Finset.card_image_of_injective _ σ.injective]

/-- **Hamidoune Universal Vertex-Transitive Oriented Closure (`Astra #1 Thm 2`, Forward):**
    Every finite vertex-transitive `OrientedDigraph n` satisfies `HallSuccHolds D`.
    Zero group theory required! -/
theorem vertexTransitive_oriented_hallSucc {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    HallSuccHolds D := by
  let IsXSet : Fin n → Finset (Fin n) → Prop := fun x S => x ∈ S ∧ Disjoint S (D.inNbrs x)
  let XSets : Fin n → Finset (Finset (Fin n)) := fun x =>
    Finset.univ.filter fun S => IsXSet x S
  have hsingle : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ XSets x := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self x,
      Finset.disjoint_singleton_left.mpr fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩
  have hXne : ∀ x : Fin n, (XSets x).Nonempty := fun x => ⟨{x}, hsingle x⟩
  let m : Fin n → ℕ := fun x => ((XSets x).image (vtBdry D)).min' ((hXne x).image _)
  have hm_le : ∀ x S, IsXSet x S → m x ≤ vtBdry D S := fun x S hS =>
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩))
  let Mins : Fin n → Finset (Finset (Fin n)) := fun x =>
    (XSets x).filter fun S => vtBdry D S = m x
  have hMins_ne : ∀ x : Fin n, (Mins x).Nonempty := fun x => by
    have hmem := Finset.min'_mem ((XSets x).image (vtBdry D)) ((hXne x).image _)
    obtain ⟨S, hSX, hSb⟩ := Finset.mem_image.mp hmem
    exact ⟨S, Finset.mem_filter.mpr ⟨hSX, hSb⟩⟩
  have hchooseK : ∀ x : Fin n, ∃ K ∈ Mins x, ∀ S ∈ Mins x, K.card ≤ S.card := fun x =>
    Finset.exists_min_image (Mins x) Finset.card (hMins_ne x)
  choose K hK_mem hK_min using hchooseK
  have hK_xset : ∀ x : Fin n, IsXSet x (K x) := fun x =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hK_mem x)).1).2
  have hK_bdry : ∀ x : Fin n, vtBdry D (K x) = m x := fun x =>
    (Finset.mem_filter.mp (hK_mem x)).2
  have hK_sub : ∀ x S, IsXSet x S → vtBdry D S = m x → K x ⊆ S := fun x S hS hSb => by
    have hI_xset : IsXSet x (K x ∩ S) :=
      ⟨Finset.mem_inter.mpr ⟨(hK_xset x).1, hS.1⟩,
       (hK_xset x).2.mono_left Finset.inter_subset_left⟩
    have hU_xset : IsXSet x (K x ∪ S) :=
      ⟨Finset.mem_union_left _ (hK_xset x).1,
       Finset.disjoint_union_left.mpr ⟨(hK_xset x).2, hS.2⟩⟩
    have hsub := vtBdry_submod D (K x) S
    have h1 := hm_le x (K x ∪ S) hU_xset
    have h2 := hm_le x (K x ∩ S) hI_xset
    have hIb : vtBdry D (K x ∩ S) = m x := by rw [hK_bdry x, hSb] at hsub; omega
    have hI_mem : K x ∩ S ∈ Mins x :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_xset⟩, hIb⟩
    have hcle := hK_min x (K x ∩ S) hI_mem
    have heq : K x ∩ S = K x := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcle
    rw [← heq]; exact Finset.inter_subset_right
  -- Automorphism transport: `σ (K x) = K (σ x)`, `m x = m y`, `(K x).card = (K y).card`.
  have hmap_xset : ∀ (σ : Equiv.Perm (Fin n)),
      (∀ a b, D.adj (σ a) (σ b) = D.adj a b) → ∀ x S, IsXSet x S ↔ IsXSet (σ x) (S.image σ) :=
    fun σ haut x S => by
      constructor
      · rintro ⟨hx, hdj⟩
        exact ⟨Finset.mem_image_of_mem σ hx, Finset.disjoint_left.mpr fun w hw1 hw2 => by
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
          have hadj : D.adj (σ u) (σ x) = true := (Finset.mem_filter.mp hw2).2
          rw [haut] at hadj
          exact Finset.disjoint_left.mp hdj hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
      · rintro ⟨hx, hdj⟩
        obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx
        have hux : u = x := σ.injective heq; subst hux
        exact ⟨hu, Finset.disjoint_left.mpr fun v hv1 hv2 =>
          Finset.disjoint_left.mp hdj (Finset.mem_image_of_mem σ hv1)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut v u).trans (Finset.mem_filter.mp hv2).2⟩)⟩
  have hm_eq : ∀ x y : Fin n, m x = m y := fun x y => by
    have hle : ∀ a b : Fin n, m b ≤ m a := fun a b => by
      obtain ⟨σ, haut, hσ⟩ := hvt a b
      have h1 : IsXSet b ((K a).image σ) := hσ ▸ (hmap_xset σ haut a (K a)).mp (hK_xset a)
      have h2 := hm_le b ((K a).image σ) h1
      rwa [vtBdry_map_aut D σ haut (K a), hK_bdry a] at h2
    exact le_antisymm (hle y x) (hle x y)
  have hK_map : ∀ (σ : Equiv.Perm (Fin n)),
      (∀ a b, D.adj (σ a) (σ b) = D.adj a b) → ∀ x : Fin n, (K x).image σ = K (σ x) := by
    intro σ haut x
    have h1 : IsXSet (σ x) ((K x).image σ) := (hmap_xset σ haut x (K x)).mp (hK_xset x)
    have h1b : vtBdry D ((K x).image σ) = m (σ x) := by
      rw [vtBdry_map_aut D σ haut (K x), hK_bdry x, hm_eq x (σ x)]
    have hsub1 : K (σ x) ⊆ (K x).image σ := hK_sub (σ x) ((K x).image σ) h1 h1b
    have h2 : IsXSet x ((K (σ x)).image σ.symm) := by
      have haut' : ∀ a b, D.adj (σ.symm a) (σ.symm b) = D.adj a b := fun a b => by
        have h := haut (σ.symm a) (σ.symm b)
        rw [σ.apply_symm_apply, σ.apply_symm_apply] at h; exact h.symm
      simpa using (hmap_xset σ.symm haut' (σ x) (K (σ x))).mp (hK_xset (σ x))
    have h2b : vtBdry D ((K (σ x)).image σ.symm) = m x := by
      have haut' : ∀ a b, D.adj (σ.symm a) (σ.symm b) = D.adj a b := fun a b => by
        have h := haut (σ.symm a) (σ.symm b)
        rw [σ.apply_symm_apply, σ.apply_symm_apply] at h; exact h.symm
      rw [vtBdry_map_aut D σ.symm haut' (K (σ x)), hK_bdry (σ x), hm_eq (σ x) x]
    have hsub2 : K x ⊆ (K (σ x)).image σ.symm := hK_sub x _ h2 h2b
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card hsub2
    rw [Finset.card_image_of_injective _ σ.injective] at hc1
    rw [Finset.card_image_of_injective _ σ.symm.injective] at hc2
    exact (Finset.eq_of_subset_of_card_le hsub1 (by
      rw [Finset.card_image_of_injective _ σ.injective]; omega)).symm
  have hK_card_eq : ∀ x y : Fin n, (K x).card = (K y).card := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    rw [← hK_map σ haut x, Finset.card_image_of_injective _ σ.injective]
  -- Marked arcs `M x y := D.adj x y = true ∧ y ∈ K x`.
  let M : Fin n → Fin n → Prop := fun x y => D.adj x y = true ∧ y ∈ K x
  let dMp : Fin n → ℕ := fun x => (Finset.univ.filter fun y => M x y).card
  let dMm : Fin n → ℕ := fun x => (Finset.univ.filter fun y => M y x).card
  have hdMp_eq : ∀ x y : Fin n, dMp x = dMp y := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    refine Finset.card_bij (fun z _ => σ z)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut x z).trans h1, ?_⟩
        rw [← hK_map σ haut x]; exact Finset.mem_image_of_mem σ h2)
      (fun _ _ _ _ h => σ.injective h)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
        rw [← hK_map σ haut x] at h2
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut x z).symm.trans h1, hz⟩, rfl⟩)
  have hdMm_eq : ∀ x y : Fin n, dMm x = dMm y := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    refine Finset.card_bij (fun z _ => σ z)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut z x).trans h1, ?_⟩
        rw [← hK_map σ haut z]; exact Finset.mem_image_of_mem σ h2)
      (fun _ _ _ _ h => σ.injective h)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
        refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σ.apply_symm_apply w⟩
        · have h := haut (σ.symm w) x; rw [σ.apply_symm_apply] at h; exact h.symm.trans h1
        · have hkm := hK_map σ haut (σ.symm w); rw [σ.apply_symm_apply] at hkm
          rw [← hkm] at h2
          obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp h2
          exact σ.injective hzeq ▸ hz)
  have hdM_bal : ∀ x : Fin n, dMm x = dMp x := fun x => by
    have hsum : ∑ y : Fin n, dMm y = ∑ y : Fin n, dMp y := by
      simp only [dMm, dMp, Finset.card_filter]; exact Finset.sum_comm
    have hL : ∑ y : Fin n, dMm y = n * dMm x := by
      rw [Finset.sum_congr rfl fun y _ => hdMm_eq y x, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    have hR : ∑ y : Fin n, dMp y = n * dMp x := by
      rw [Finset.sum_congr rfl fun y _ => hdMp_eq y x, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [hL, hR] at hsum
    exact Nat.eq_of_mul_eq_mul_left (Fin.pos x) hsum
  -- Key Hamidoune claim: `m x ≥ (D.outNbrs x).card`!
  have hm_ge_deg : ∀ x : Fin n, (D.outNbrs x).card ≤ m x := fun x => by
    let markedIn : Finset (Fin n) := Finset.univ.filter fun y => M y x
    let unmkOut : Finset (Fin n) := (D.outNbrs x).filter fun z => ¬M x z
    have hMI_sub : markedIn ⊆ vtOutClos D (K x) \ K x := fun y hy => by
      obtain ⟨hyx, hxKy⟩ := (Finset.mem_filter.mp hy).2
      have hy_notK : y ∉ K x := fun hyK =>
        Finset.disjoint_left.mp (hK_xset x).2 hyK (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩)
      refine Finset.mem_sdiff.mpr ⟨?_, hy_notK⟩
      by_contra hy_notCl
      have hU_y : IsXSet y (K x ∪ K y) :=
        ⟨Finset.mem_union_right _ (hK_xset y).1,
         Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun z hzK hzIy =>
           hy_notCl (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z, hzK,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hzIy).2⟩⟩)),
           (hK_xset y).2⟩⟩
      have hI_x : IsXSet x (K x ∩ K y) :=
        ⟨Finset.mem_inter.mpr ⟨(hK_xset x).1, hxKy⟩,
         (hK_xset x).2.mono_left Finset.inter_subset_left⟩
      have hsub := vtBdry_submod D (K x) (K y)
      have h1 := hm_le y (K x ∪ K y) hU_y
      have h2 := hm_le x (K x ∩ K y) hI_x
      have hIb : vtBdry D (K x ∩ K y) = m x := by
        rw [hK_bdry x, hK_bdry y, hm_eq y x] at hsub; rw [hm_eq y x] at h1; omega
      have hKx_sub : K x ⊆ K y := hK_sub x (K x ∩ K y) hI_x hIb |>.trans Finset.inter_subset_right
      have hKx_eq : K x = K y := Finset.eq_of_subset_of_card_le hKx_sub (hK_card_eq y x).le
      exact Finset.disjoint_left.mp (hK_xset x).2 (hKx_eq ▸ (hK_xset y).1)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩)
    have hUO_sub : unmkOut ⊆ vtOutClos D (K x) \ K x := fun z hz => by
      obtain ⟨hzO, hnotM⟩ := Finset.mem_filter.mp hz
      have hxz : D.adj x z = true := (Finset.mem_filter.mp hzO).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨x, (hK_xset x).1, hzO⟩), fun hzK => hnotM ⟨hxz, hzK⟩⟩
    have hdisj : Disjoint markedIn unmkOut := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzx := ((Finset.mem_filter.mp h1).2).1
      have hxz := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [D.antisymm z x hzx] at hxz; cases hxz
    have hc := Finset.card_le_card (Finset.union_subset hMI_sub hUO_sub)
    rw [Finset.card_union_of_disjoint hdisj, ← vtBdry_eq_sdiff_card, hK_bdry x] at hc
    have hpart := Finset.card_filter_add_card_filter_not (s := D.outNbrs x) (p := fun z => M x z)
    have hmk_eq : (D.outNbrs x).filter (fun z => M x z) = Finset.univ.filter fun z => M x z := by
      ext z; simp only [Finset.mem_filter, OrientedDigraph.outNbrs, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
    have hbal := hdM_bal x
    change markedIn.card = ((Finset.univ.filter fun z => M x z).card) at hbal
    rw [hmk_eq, ← hbal] at hpart
    change markedIn.card + unmkOut.card = (D.outNbrs x).card at hpart
    change markedIn.card + unmkOut.card ≤ m x at hc
    omega
  -- Apply `m x ≤ vtBdry D (insert x T)` for any `T ⊆ D.outNbrs x`!
  intro x T hT
  have hTx : IsXSet x (insert x T) := by
    refine ⟨Finset.mem_insert_self x T, Finset.disjoint_insert_left.mpr ⟨?_, ?_⟩⟩
    · intro hm; have h1 := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at h1; cases h1
    · exact Finset.disjoint_left.mpr fun w hwT hwI => by
        have h1 := (Finset.mem_filter.mp (hT hwT)).2
        have h2 := (Finset.mem_filter.mp hwI).2
        rw [D.antisymm x w h1] at h2; cases h2
  have hbd_eq : vtOutClos D (insert x T) \ insert x T =
      (D.outNbrs x \ T) ∪ (T.biUnion D.outNbrs \ D.outNbrs x) := by
    ext w; simp only [vtOutClos, Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_biUnion, not_or]
    constructor
    · rintro ⟨(rfl | hwT) | ⟨u, rfl | huT, huw⟩, hwx, hwT'⟩
      · exact absurd rfl hwx
      · exact absurd hwT hwT'
      · exact Or.inl ⟨huw, hwT'⟩
      · by_cases hwO : w ∈ D.outNbrs x
        · exact Or.inl ⟨hwO, hwT'⟩
        · exact Or.inr ⟨⟨u, huT, huw⟩, hwO⟩
    · rintro (⟨hwO, hwnT⟩ | ⟨⟨u, huT, huw⟩, hwnO⟩)
      · refine ⟨Or.inr ⟨x, Or.inl rfl, hwO⟩, fun heq => ?_, hwnT⟩
        subst heq
        have hi := (Finset.mem_filter.mp hwO).2
        rw [D.irrefl] at hi; cases hi
      · refine ⟨Or.inr ⟨u, Or.inr huT, huw⟩, fun heq => ?_, fun hwT => hwnO (hT hwT)⟩
        subst heq
        have h1 := (Finset.mem_filter.mp (hT huT)).2
        have h2 := (Finset.mem_filter.mp huw).2
        rw [D.antisymm w u h1] at h2; cases h2
  have hdisj : Disjoint (D.outNbrs x \ T) (T.biUnion D.outNbrs \ D.outNbrs x) :=
    Finset.disjoint_left.mpr fun w h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  have hle := (hm_ge_deg x).trans (hm_le x (insert x T) hTx)
  rw [vtBdry_eq_sdiff_card, hbd_eq, Finset.card_union_of_disjoint hdisj] at hle
  have hpart := Finset.card_sdiff_add_card_eq_card hT
  omega

/-- **Hamidoune Universal Vertex-Transitive Oriented Closure (`Astra #1 Thm 2`, Backward):**
    Every finite vertex-transitive `OrientedDigraph n` satisfies `HallPredHolds D`. -/
theorem vertexTransitive_oriented_hallPred {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    HallPredHolds D := by
  have hS := vertexTransitive_oriented_hallSucc D.rev fun u v => by
    obtain ⟨σ, haut, hσ⟩ := hvt u v
    exact ⟨σ, fun a b => haut b a, hσ⟩
  intro j S hS'
  have hT : S ⊆ D.rev.outNbrs j := by simpa [OrientedDigraph.rev_outNbrs] using hS'
  have h := hS j S hT
  have hbi : S.biUnion D.rev.outNbrs = S.biUnion D.inNbrs :=
    Finset.biUnion_congr rfl fun u _ => D.rev_outNbrs u
  rwa [hbi, D.rev_outNbrs] at h

/-- **Universal Vertex-Transitive `BHall` (`Astra #1 Thm 2`).** -/
theorem vertexTransitive_oriented_bHall {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    BHallHolds D :=
  hallSucc_implies_bHall D (vertexTransitive_oriented_hallSucc D hvt)

/-- **Universal Vertex-Transitive `EQC(2)` (`Astra #1 Thm 2`).** -/
theorem vertexTransitive_oriented_eqc2 {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    2 * arcCount D ≤ D.twoBallCount :=
  bHall_implies_unweighted_eulerian_eqc2 D (vertexTransitive_oriented_bHall D hvt)

/-- **Universal Vertex-Transitive `QFree(4)` `CH(4)` Corollary (`Astra #1 Thm 2`).** -/
theorem vertexTransitive_oriented_qfree4_ch4 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    4 * D.outDeg ⟨0, hn⟩ + 1 ≤ n ∧ WeightedCHAt 4 D := by
  have hvt' : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      σ u = v ∧ ∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b := fun u v =>
    let ⟨σ, haut, hσ⟩ := hvt u v; ⟨σ, hσ, haut⟩
  have hreg := vertexTransitive_isDoublyRegular hn D hvt'
  have hord := qfree4_eqc2_implies_regular_bound hn D hfree hreg
    (vertexTransitive_oriented_eqc2 D hvt)
  exact ⟨hord, vertexTransitive_weighted_CH_of_order_ge hn D hvt' (by omega)⟩

/-- **`Conj C3-NA` (`Astra #1 Thm 2` — ALL Finite Groups, Abelian OR Non-Abelian, BOTH Product Orders!):**
    For any finite group `Γ`, any `D : Finset Γ` with `1 ∉ D` and `Disjoint D (D.image (·⁻¹))`,
    and any `S ⊆ D`, BOTH `|S| ≤ |(D * S) \ D|` AND `|S| ≤ |(S * D) \ D|`. -/
theorem nonabelian_group_qfree2_cayley_hall {Γ : Type*} [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (D : Finset Γ) (h1 : (1 : Γ) ∉ D) (hanti : Disjoint D (D.image (·⁻¹)))
    (S : Finset Γ) (hS : S ⊆ D) :
    S.card ≤ ((D * S) \ D).card ∧ S.card ≤ ((S * D) \ D).card := by
  let e := Fintype.equivFin Γ
  let G : OrientedDigraph (Fintype.card Γ) :=
    { adj := fun i j => decide ((e.symm i)⁻¹ * e.symm j ∈ D)
      irrefl := fun i => by simp [h1]
      antisymm := fun i j hij => by
        simp only [decide_eq_true_eq] at hij
        simp only [decide_eq_false_iff_not]
        intro hji
        exact Finset.disjoint_left.mp hanti hij
          (Finset.mem_image.mpr ⟨(e.symm j)⁻¹ * e.symm i, hji, by group⟩) }
  have hvt : ∀ u v : Fin (Fintype.card Γ), ∃ σ : Equiv.Perm (Fin (Fintype.card Γ)),
      (∀ a b, G.adj (σ a) (σ b) = G.adj a b) ∧ σ u = v := fun u v => by
    let g : Γ := e.symm v * (e.symm u)⁻¹
    let σ : Equiv.Perm (Fin (Fintype.card Γ)) :=
      e.symm.trans ((Equiv.mulLeft g).trans e)
    refine ⟨σ, fun a b => ?_, ?_⟩
    · simp only [G, σ, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.coe_mulLeft]
      congr 1; group
    · apply e.symm.injective; simp [σ, g]
  have hSD : S.card ≤ ((S * D) \ D).card := by
    let T : Finset (Fin (Fintype.card Γ)) := S.image e
    have hT_sub : T ⊆ G.outNbrs (e 1) := fun j hj => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change decide ((e.symm (e 1))⁻¹ * e.symm (e s) ∈ D) = true
        simp [hS hs]⟩
    have h := vertexTransitive_oriented_hallSucc G hvt (e 1) T hT_sub
    have hT_card : T.card = S.card := Finset.card_image_of_injective S e.injective
    have himg : T.biUnion G.outNbrs \ G.outNbrs (e 1) ⊆ ((S * D) \ D).image e := fun w hw => by
      obtain ⟨hwU, hwN⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨j, hjT, hjw⟩ := Finset.mem_biUnion.mp hwU
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hjT
      have hd : s⁻¹ * e.symm w ∈ D := by
        simpa [G] using (Finset.mem_filter.mp hjw).2
      have hnotD : e.symm w ∉ D := fun hmem =>
        hwN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, hmem]⟩)
      refine Finset.mem_image.mpr ⟨e.symm w, Finset.mem_sdiff.mpr ⟨?_, hnotD⟩, e.apply_symm_apply w⟩
      exact Finset.mem_mul.mpr ⟨s, hs, s⁻¹ * e.symm w, hd, by group⟩
    have hc := (Finset.card_le_card himg).trans_eq (Finset.card_image_of_injective _ e.injective)
    omega
  have hDS : S.card ≤ ((D * S) \ D).card := by
    let T : Finset (Fin (Fintype.card Γ)) := S.image fun s => e s⁻¹
    have hT_sub : T ⊆ G.inNbrs (e 1) := fun j hj => by
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change decide ((e.symm (e s⁻¹))⁻¹ * e.symm (e 1) ∈ D) = true
        simp [hS hs]⟩
    have h := vertexTransitive_oriented_hallPred G hvt (e 1) T hT_sub
    have hT_card : T.card = S.card :=
      Finset.card_image_of_injective S fun _ _ heq => inv_injective (e.injective heq)
    have himg : T.biUnion G.inNbrs \ G.inNbrs (e 1) ⊆ ((D * S) \ D).image fun g => e g⁻¹ := fun w hw => by
      obtain ⟨hwU, hwN⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨j, hjT, hjw⟩ := Finset.mem_biUnion.mp hwU
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hjT
      have hd : (e.symm w)⁻¹ * s⁻¹ ∈ D := by
        simpa [G] using (Finset.mem_filter.mp hjw).2
      have hnotD : (e.symm w)⁻¹ ∉ D := fun hmem =>
        hwN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [G, hmem]⟩)
      refine Finset.mem_image.mpr ⟨(e.symm w)⁻¹, Finset.mem_sdiff.mpr ⟨?_, hnotD⟩, by simp⟩
      exact Finset.mem_mul.mpr ⟨(e.symm w)⁻¹ * s⁻¹, hd, s, hs, by group⟩
    have hc := (Finset.card_le_card himg).trans_eq
      (Finset.card_image_of_injective _ fun _ _ heq => inv_injective (e.injective heq))
    omega
  exact ⟨hDS, hSD⟩

/-! ### Part 2 — Uniform Half-NonArc Split on ALL TT-Free Oriented Graphs (`Thm 3`) -/

/-- **Uniform-Demand Half-NonArc Split Predicate (`S1-C1`):**
    Each arc `i → j` allocates demand `m_i / d_i^+` (for its `P`-copy) and `m_j / d_j^-`
    (for its `Q`-copy) across its star cells, with shared capacity `1` on arcs and separate
    capacities `1/2` per side on non-arcs. -/
def BUnifHalfHall {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ (fP fQ : Fin n × Fin n → Fin n × Fin n → ℝ),
    (∀ e p, 0 ≤ fP e p ∧ 0 ≤ fQ e p) ∧
    (∀ e ∈ arcSet D, ∀ p, fP e p ≠ 0 → p = e ∨ (p.1 = e.1 ∧ D.adj e.2 p.2 = true)) ∧
    (∀ e ∈ arcSet D, ∀ p, fQ e p ≠ 0 → p = e ∨ (p.2 = e.2 ∧ D.adj p.1 e.1 = true)) ∧
    (∀ e ∈ arcSet D,
      ∑ p ∈ twoBallSet D, fP e p =
        (min (D.outNbrs e.1).card (D.inNbrs e.1).card : ℝ) / ((D.outNbrs e.1).card : ℝ)) ∧
    (∀ e ∈ arcSet D,
      ∑ p ∈ twoBallSet D, fQ e p =
        (min (D.outNbrs e.2).card (D.inNbrs e.2).card : ℝ) / ((D.inNbrs e.2).card : ℝ)) ∧
    (∀ p ∈ arcSet D, (∑ e ∈ arcSet D, fP e p) + (∑ e ∈ arcSet D, fQ e p) ≤ 1) ∧
    (∀ p ∈ twoBallSet D \ arcSet D,
      ∑ e ∈ arcSet D, fP e p ≤ 1 / 2 ∧ ∑ e ∈ arcSet D, fQ e p ≤ 1 / 2)

/-- **Uniform Half-NonArc Split ⇒ `BMHallHolds` (for ALL finite oriented digraphs!).** -/
theorem bUnifHalfHall_implies_bMHall {n : ℕ} (D : OrientedDigraph n)
    (hU : BUnifHalfHall D) : BMHallHolds D := by
  obtain ⟨fP, fQ, hnn, hsupP, hsupQ, houtP, houtQ, harc, hnonarc⟩ := hU
  let mv : Fin n → ℝ := fun u => (min (D.outNbrs u).card (D.inNbrs u).card : ℝ)
  let dp : Fin n → ℝ := fun u => ((D.outNbrs u).card : ℝ)
  let dm : Fin n → ℝ := fun u => ((D.inNbrs u).card : ℝ)
  intro W hW
  have hP_to_W : ∀ e ∈ bHallFP D W, ∑ p ∈ W, fP e p = mv e.1 / dp e.1 := fun e he => by
    obtain ⟨heA, heW, hO⟩ := (Finset.mem_filter.mp he).2
    have heArc : e ∈ arcSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩
    rw [← houtP e heArc]
    refine Finset.sum_subset hW fun p _ hpW => ?_
    by_contra hne
    rcases hsupP e heArc p hne with rfl | ⟨h1, hadj⟩
    · exact hpW heW
    · exact hpW (by rw [show p = (e.1, p.2) from Prod.ext h1 rfl]; exact hO p.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
  have hQ_to_W : ∀ e ∈ bHallFQ D W, ∑ p ∈ W, fQ e p = mv e.2 / dm e.2 := fun e he => by
    obtain ⟨heA, heW, hI⟩ := (Finset.mem_filter.mp he).2
    have heArc : e ∈ arcSet D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heA⟩
    rw [← houtQ e heArc]
    refine Finset.sum_subset hW fun p _ hpW => ?_
    by_contra hne
    rcases hsupQ e heArc p hne with rfl | ⟨h2, hadj⟩
    · exact hpW heW
    · exact hpW (by rw [show p = (p.1, e.2) from Prod.ext rfl h2]; exact hI p.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩))
  have hload : ∀ p ∈ W, (∑ e ∈ bHallFP D W, fP e p) + (∑ e ∈ bHallFQ D W, fQ e p) ≤ 1 := fun p hp => by
    have hFP_sub : bHallFP D W ⊆ arcSet D := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
    have hFQ_sub : bHallFQ D W ⊆ arcSet D := fun e he =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2.1⟩
    have hle := add_le_add
      (Finset.sum_le_sum_of_subset_of_nonneg hFP_sub fun e _ _ => (hnn e p).1)
      (Finset.sum_le_sum_of_subset_of_nonneg hFQ_sub fun e _ _ => (hnn e p).2)
    by_cases hpa : p ∈ arcSet D
    · exact hle.trans (harc p hpa)
    · have h := hnonarc p (Finset.mem_sdiff.mpr ⟨hW hp, hpa⟩)
      linarith
  have hP_lb : ∀ u : Fin n,
      ((((bHallFP D W).filter fun p => p.1 = u).card - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤
        ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1) := fun u => by
    let f : ℕ := ((bHallFP D W).filter fun p => p.1 = u).card
    have hf_le : f ≤ (D.outNbrs u).card := Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ (Finset.mem_filter.mp h1).2.1⟩)
      (fun p1 hp1 p2 hp2 heq => Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq)
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], Finset.sum_const, nsmul_eq_mul]
    change ((f - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤ (f : ℝ) * (mv u / dp u)
    by_cases hd0 : (D.outNbrs u).card = 0
    · simp [show f = 0 by omega]
    · have hdp_pos : 0 < dp u := by dsimp only [dp]; exact_mod_cast Nat.pos_of_ne_zero hd0
      by_cases hsub : f ≤ (D.outNbrs u).card - (D.inNbrs u).card
      · rw [Nat.sub_eq_zero_of_le hsub, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by dsimp only [mv]; positivity) hdp_pos.le)
      · push Not at hsub
        have hnat : ((f - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) = (f : ℝ) - (dp u - mv u) := by
          have ht : (D.outNbrs u).card - (D.inNbrs u).card =
              (D.outNbrs u).card - min (D.outNbrs u).card (D.inNbrs u).card := by omega
          rw [Nat.cast_sub hsub.le, ht, Nat.cast_sub (Nat.min_le_left _ _)]
          simp only [dp, mv, Nat.cast_min]
        rw [hnat, show (f : ℝ) * (mv u / dp u) = (f : ℝ) * mv u / dp u by ring, le_div_iff₀ hdp_pos]
        have hfR : (f : ℝ) ≤ dp u := by dsimp only [dp]; exact_mod_cast hf_le
        have hmvR : mv u ≤ dp u := by dsimp only [mv, dp]; exact_mod_cast Nat.min_le_left _ _
        nlinarith
  have hQ_lb : ∀ w : Fin n,
      ((((bHallFQ D W).filter fun p => p.2 = w).card - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤
        ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2) := fun w => by
    let f : ℕ := ((bHallFQ D W).filter fun p => p.2 = w).card
    have hf_le : f ≤ (D.inNbrs w).card := Finset.card_le_card_of_injOn Prod.fst
      (fun p hp => by
        obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ (Finset.mem_filter.mp h1).2.1⟩)
      (fun p1 hp1 p2 hp2 heq => Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm))
    rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2], Finset.sum_const, nsmul_eq_mul]
    change ((f - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤ (f : ℝ) * (mv w / dm w)
    by_cases hd0 : (D.inNbrs w).card = 0
    · simp [show f = 0 by omega]
    · have hdm_pos : 0 < dm w := by dsimp only [dm]; exact_mod_cast Nat.pos_of_ne_zero hd0
      by_cases hsub : f ≤ (D.inNbrs w).card - (D.outNbrs w).card
      · rw [Nat.sub_eq_zero_of_le hsub, Nat.cast_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by dsimp only [mv]; positivity) hdm_pos.le)
      · push Not at hsub
        have hnat : ((f - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) = (f : ℝ) - (dm w - mv w) := by
          have ht : (D.inNbrs w).card - (D.outNbrs w).card =
              (D.inNbrs w).card - min (D.outNbrs w).card (D.inNbrs w).card := by omega
          rw [Nat.cast_sub hsub.le, ht, Nat.cast_sub (Nat.min_le_right _ _)]
          simp only [dm, mv, Nat.cast_min]
        rw [hnat, show (f : ℝ) * (mv w / dm w) = (f : ℝ) * mv w / dm w by ring, le_div_iff₀ hdm_pos]
        have hfR : (f : ℝ) ≤ dm w := by dsimp only [dm]; exact_mod_cast hf_le
        have hmvR : mv w ≤ dm w := by dsimp only [mv, dm]; exact_mod_cast Nat.min_le_right _ _
        nlinarith
  have hpartP : ∑ u : Fin n, ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1) =
      ∑ e ∈ bHallFP D W, (mv e.1 / dp e.1) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by simp
  have hpartQ : ∑ w : Fin n, ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2) =
      ∑ e ∈ bHallFQ D W, (mv e.2 / dm e.2) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => by simp
  have hR : ((((∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
          ((D.outNbrs u).card - (D.inNbrs u).card))) +
        (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
          ((D.inNbrs w).card - (D.outNbrs w).card)))) : ℕ) : ℝ) ≤ (W.card : ℝ) := by
    push_cast
    calc _ ≤ (∑ u : Fin n, ∑ e ∈ (bHallFP D W).filter (fun p => p.1 = u), (mv e.1 / dp e.1)) +
             (∑ w : Fin n, ∑ e ∈ (bHallFQ D W).filter (fun p => p.2 = w), (mv e.2 / dm e.2)) :=
            add_le_add (Finset.sum_le_sum fun u _ => hP_lb u) (Finset.sum_le_sum fun w _ => hQ_lb w)
      _ = (∑ e ∈ bHallFP D W, ∑ p ∈ W, fP e p) + (∑ e ∈ bHallFQ D W, ∑ p ∈ W, fQ e p) := by
            rw [hpartP, hpartQ, Finset.sum_congr rfl hP_to_W, Finset.sum_congr rfl hQ_to_W]
      _ = ∑ p ∈ W, ((∑ e ∈ bHallFP D W, fP e p) + (∑ e ∈ bHallFQ D W, fQ e p)) := by
            rw [Finset.sum_comm (s := bHallFP D W), Finset.sum_comm (s := bHallFQ D W),
              ← Finset.sum_add_distrib]
      _ ≤ ∑ _p ∈ W, (1 : ℝ) := Finset.sum_le_sum hload
      _ = (W.card : ℝ) := by simp
  exact_mod_cast hR

/-- **4-Line Uniform Half-NonArc Split on ALL TT-Free Oriented Graphs (`Astra #1 Thm 3`):**
    No degree assumptions! Uses `p = min(a, d_j^+ / (2 d_i^+))`, `q = min(b, d_i^- / (2 d_j^-))`. -/
theorem ttFree_oriented_bUnifHalfHall {n : ℕ} (D : OrientedDigraph n) (htt : D.IsTTFree) :
    BUnifHalfHall D := by
  let mv : Fin n → ℝ := fun u => (min (D.outNbrs u).card (D.inNbrs u).card : ℝ)
  let dp : Fin n → ℝ := fun u => ((D.outNbrs u).card : ℝ)
  let dm : Fin n → ℝ := fun u => ((D.inNbrs u).card : ℝ)
  let a : Fin n → ℝ := fun u => mv u / dp u
  let b : Fin n → ℝ := fun u => mv u / dm u
  let pS : Fin n → Fin n → ℝ := fun i j => min (a i) (dp j / (2 * dp i))
  let qS : Fin n → Fin n → ℝ := fun i j => min (b j) (dm i / (2 * dm j))
  have ha_nn : ∀ u, 0 ≤ a u := fun u => div_nonneg (by dsimp only [mv]; positivity) (Nat.cast_nonneg _)
  have hb_nn : ∀ u, 0 ≤ b u := fun u => div_nonneg (by dsimp only [mv]; positivity) (Nat.cast_nonneg _)
  have ha_le1 : ∀ u, a u ≤ 1 := fun u => by
    dsimp only [a]; by_cases h : dp u = 0
    · simp [h]
    · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
      dsimp only [mv, dp]; exact_mod_cast Nat.min_le_left _ _
  have hb_le1 : ∀ u, b u ≤ 1 := fun u => by
    dsimp only [b]; by_cases h : dm u = 0
    · simp [h]
    · rw [div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))]
      dsimp only [mv, dm]; exact_mod_cast Nat.min_le_right _ _
  have hp_nn : ∀ i j, 0 ≤ pS i j := fun i j =>
    le_min (ha_nn i) (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hq_nn : ∀ i j, 0 ≤ qS i j := fun i j =>
    le_min (hb_nn j) (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
  have hp_le_a : ∀ i j, pS i j ≤ a i := fun i j => min_le_left _ _
  have hq_le_b : ∀ i j, qS i j ≤ b j := fun i j => min_le_left _ _
  let fP : Fin n × Fin n → Fin n × Fin n → ℝ := fun e x =>
    if x = e then a e.1 - pS e.1 e.2
    else if x.1 = e.1 ∧ D.adj e.2 x.2 = true then pS e.1 e.2 / dp e.2
    else 0
  let fQ : Fin n × Fin n → Fin n × Fin n → ℝ := fun e x =>
    if x = e then b e.2 - qS e.1 e.2
    else if x.2 = e.2 ∧ D.adj x.1 e.1 = true then qS e.1 e.2 / dm e.1
    else 0
  refine ⟨fP, fQ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e x; constructor
    · dsimp only [fP]; split_ifs
      · linarith [hp_le_a e.1 e.2]
      · exact div_nonneg (hp_nn _ _) (Nat.cast_nonneg _)
      · exact le_rfl
    · dsimp only [fQ]; split_ifs
      · linarith [hq_le_b e.1 e.2]
      · exact div_nonneg (hq_nn _ _) (Nat.cast_nonneg _)
      · exact le_rfl
  · intro e _ x hne; dsimp only [fP] at hne; split_ifs at hne with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl hne
  · intro e _ x hne; dsimp only [fQ] at hne; split_ifs at hne with h1 h2
    · exact Or.inl h1
    · exact Or.inr h2
    · exact absurd rfl hne
  · intro ⟨i, j⟩ he
    have hij : D.adj i j = true := (Finset.mem_filter.mp he).2
    have hmem : (i, j) ∈ twoBallSet D := arcSet_subset_twoBallSet D he
    have hsub : (D.outNbrs j).image (fun w => (i, w)) ⊆ (twoBallSet D).erase (i, j) := fun x hx => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      have hjw : D.adj j w = true := (Finset.mem_filter.mp hw).2
      have hne : w ≠ j := fun h => by subst h; rw [D.irrefl] at hjw; cases hjw
      exact Finset.mem_erase.mpr ⟨fun hp => hne (congrArg Prod.snd hp),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff i w).mpr
          (Or.inr ⟨j, hij, w, hjw, rfl⟩)⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 : fP (i, j) (i, j) = a i - pS i j := by simp [fP]
    have h2 : ∑ x ∈ (twoBallSet D).erase (i, j), fP (i, j) x = pS i j := by
      rw [← Finset.sum_subset hsub fun x hx hnot => by
        dsimp only [fP]; rw [ite_eq_right (Finset.mem_erase.mp hx).1]
        split_ifs with hc
        · have hx2 : x.2 ∈ D.outNbrs j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          have hmem_im : x ∈ (D.outNbrs j).image (fun w => (i, w)) :=
            Finset.mem_image.mpr ⟨x.2, hx2, Prod.ext hc.1.symm rfl⟩
          exact absurd hmem_im hnot
        · rfl]
      rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h]
      calc ∑ w ∈ D.outNbrs j, fP (i, j) (i, w)
          = ∑ _w ∈ D.outNbrs j, (pS i j / dp j) := Finset.sum_congr rfl fun w hw => by
              have hjw : D.adj j w = true := (Finset.mem_filter.mp hw).2
              have hne : (i, w) ≠ (i, j) := fun hp => by
                have hsnd : w = j := congrArg Prod.snd hp; rw [hsnd] at hjw; rw [D.irrefl] at hjw; cases hjw
              simp only [fP, hne, ↓reduceIte, hjw, and_self]
        _ = dp j * (pS i j / dp j) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = pS i j := by
              by_cases hdj0 : dp j = 0
              · have hp0 : pS i j = 0 := le_antisymm (by
                  calc pS i j ≤ dp j / (2 * dp i) := min_le_right _ _
                    _ = 0 := by simp [hdj0]) (hp_nn i j)
                rw [hp0, zero_div, mul_zero]
              · exact mul_div_cancel₀ _ hdj0
    rw [h1, h2]; ring
  · intro ⟨i, j⟩ he
    have hij : D.adj i j = true := (Finset.mem_filter.mp he).2
    have hmem : (i, j) ∈ twoBallSet D := arcSet_subset_twoBallSet D he
    have hsub : (D.inNbrs i).image (fun u => (u, j)) ⊆ (twoBallSet D).erase (i, j) := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
      have hui : D.adj u i = true := (Finset.mem_filter.mp hu).2
      have hne : u ≠ i := fun h => by subst h; rw [D.irrefl] at hui; cases hui
      exact Finset.mem_erase.mpr ⟨fun hp => hne (congrArg Prod.fst hp),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff u j).mpr
          (Or.inr ⟨i, hui, j, hij, rfl⟩)⟩⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 : fQ (i, j) (i, j) = b j - qS i j := by simp [fQ]
    have h2 : ∑ x ∈ (twoBallSet D).erase (i, j), fQ (i, j) x = qS i j := by
      rw [← Finset.sum_subset hsub fun x hx hnot => by
        dsimp only [fQ]; rw [ite_eq_right (Finset.mem_erase.mp hx).1]
        split_ifs with hc
        · have hx1 : x.1 ∈ D.inNbrs i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.2⟩
          have hmem_im : x ∈ (D.inNbrs i).image (fun u => (u, j)) :=
            Finset.mem_image.mpr ⟨x.1, hx1, Prod.ext rfl hc.1.symm⟩
          exact absurd hmem_im hnot
        · rfl]
      rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst h]
      calc ∑ u ∈ D.inNbrs i, fQ (i, j) (u, j)
          = ∑ _u ∈ D.inNbrs i, (qS i j / dm i) := Finset.sum_congr rfl fun u hu => by
              have hui : D.adj u i = true := (Finset.mem_filter.mp hu).2
              have hne : (u, j) ≠ (i, j) := fun hp => by
                have hfst : u = i := congrArg Prod.fst hp; rw [hfst] at hui; rw [D.irrefl] at hui; cases hui
              simp only [fQ, hne, ↓reduceIte, hui, and_self]
        _ = dm i * (qS i j / dm i) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = qS i j := by
              by_cases hdi0 : dm i = 0
              · have hq0 : qS i j = 0 := le_antisymm (by
                  calc qS i j ≤ dm i / (2 * dm j) := min_le_right _ _
                    _ = 0 := by simp [hdi0]) (hq_nn i j)
                rw [hq0, zero_div, mul_zero]
              · exact mul_div_cancel₀ _ hdi0
    rw [h1, h2]; ring
  · intro ⟨i, j⟩ hmem
    have hij : D.adj i j = true := (Finset.mem_filter.mp hmem).2
    have hP_arc : ∑ e ∈ arcSet D, fP e (i, j) = a i - pS i j := by
      rw [Finset.sum_eq_single_of_mem (i, j) hmem]
      · simp [fP]
      · intro ⟨i', k'⟩ he hne
        have hik' : D.adj i' k' = true := (Finset.mem_filter.mp he).2
        dsimp only [fP]; rw [ite_eq_right (Ne.symm hne)]
        split_ifs with hc
        · obtain ⟨rfl, hkj⟩ := hc
          have hf := htt i k' j hik' hkj; rw [hij] at hf; cases hf
        · rfl
    have hQ_arc : ∑ e ∈ arcSet D, fQ e (i, j) = b j - qS i j := by
      rw [Finset.sum_eq_single_of_mem (i, j) hmem]
      · simp [fQ]
      · intro ⟨k', j'⟩ he hne
        have hkj' : D.adj k' j' = true := (Finset.mem_filter.mp he).2
        dsimp only [fQ]; rw [ite_eq_right (Ne.symm hne)]
        split_ifs with hc
        · obtain ⟨rfl, hik⟩ := hc
          have hf := htt i k' j hik hkj'; rw [hij] at hf; cases hf
        · rfl
    rw [hP_arc, hQ_arc]
    -- Show `a i + b j - 1 ≤ pS i j + qS i j` without even calling `Real.sqrt`!
    suffices hsum : a i + b j - 1 ≤ pS i j + qS i j by linarith
    by_cases hp_eq : pS i j = a i
    · linarith [hb_le1 j, hq_nn i j]
    · by_cases hq_eq : qS i j = b j
      · linarith [ha_le1 i, hp_nn i j]
      · have hpv : pS i j = dp j / (2 * dp i) := by
          dsimp only [pS] at hp_eq ⊢
          rcases min_choice (a i) (dp j / (2 * dp i)) with h | h
          · exact absurd h hp_eq
          · exact h
        have hqv : qS i j = dm i / (2 * dm j) := by
          dsimp only [qS] at hq_eq ⊢
          rcases min_choice (b j) (dm i / (2 * dm j)) with h | h
          · exact absurd h hq_eq
          · exact h
        have hdpi : 0 < dp i := by
          dsimp only [dp]; exact_mod_cast Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        have hdmj : 0 < dm j := by
          dsimp only [dm]; exact_mod_cast Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
        have hsq : (min (a i) (b j)) ^ 2 ≤ (pS i j + qS i j) ^ 2 := by
          have h1 : (min (a i) (b j)) ^ 2 ≤ a i * b j := by
            rcases le_total (a i) (b j) with h | h
            · rw [min_eq_left h, sq]; exact mul_le_mul_of_nonneg_left h (ha_nn i)
            · rw [min_eq_right h, sq]; exact mul_le_mul_of_nonneg_right h (hb_nn j)
          have h2 : a i * b j ≤ (dp j / dp i) * (dm i / dm j) := by
            have hmi : mv i ≤ dm i := by dsimp only [mv, dm]; exact_mod_cast Nat.min_le_right _ _
            have hmj : mv j ≤ dp j := by dsimp only [mv, dp]; exact_mod_cast Nat.min_le_left _ _
            have h1' : a i ≤ dm i / dp i := div_le_div_of_nonneg_right hmi hdpi.le
            have h2' : b j ≤ dp j / dm j := div_le_div_of_nonneg_right hmj hdmj.le
            calc a i * b j ≤ (dm i / dp i) * (dp j / dm j) :=
                    mul_le_mul h1' h2' (hb_nn j) (div_nonneg (Nat.cast_nonneg _) hdpi.le)
              _ = (dp j / dp i) * (dm i / dm j) := by ring
          have h3 : (dp j / dp i) * (dm i / dm j) = 4 * (pS i j * qS i j) := by
            rw [hpv, hqv]; field_simp [hdpi.ne', hdmj.ne']; ring
          have h4 : 4 * (pS i j * qS i j) ≤ (pS i j + qS i j) ^ 2 := by
            nlinarith [sq_nonneg (pS i j - qS i j)]
          linarith
        have hmin_le : min (a i) (b j) ≤ pS i j + qS i j := by
          have hsum_nn : 0 ≤ pS i j + qS i j := add_nonneg (hp_nn i j) (hq_nn i j)
          nlinarith [le_min (ha_nn i) (hb_nn j)]
        have hsub_le_min : a i + b j - 1 ≤ min (a i) (b j) :=
          le_min (by linarith [hb_le1 j]) (by linarith [ha_le1 i])
        linarith
  · intro ⟨i, k⟩ hmem
    have hik : D.adj i k = false := Bool.eq_false_iff.mpr fun h =>
      (Finset.mem_sdiff.mp hmem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let mid : Finset (Fin n) := D.outNbrs i ∩ D.inNbrs k
    constructor
    · by_cases hdi0 : dp i = 0
      · have hzero : ∀ e ∈ arcSet D, fP e (i, k) = 0 := fun ⟨i', j'⟩ he => by
          have hij' : D.adj i' j' = true := (Finset.mem_filter.mp he).2
          have hne : (i, k) ≠ (i', j') := fun hp => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rw [hik] at hij'; cases hij'
          dsimp only [fP]; rw [ite_eq_right hne]; split_ifs with hc
          · obtain ⟨rfl, _⟩ := hc
            have : 0 < dp i := by dsimp only [dp]; exact_mod_cast Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩⟩
            linarith
          · rfl
        rw [Finset.sum_eq_zero hzero]; norm_num
      · have hdpi : 0 < dp i := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hdi0)
        have hsub : mid.image (fun j => (i, j)) ⊆ arcSet D := fun e he => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩
        rw [← Finset.sum_subset hsub fun ⟨i', j'⟩ he hnot => by
          have hij' : D.adj i' j' = true := (Finset.mem_filter.mp he).2
          have hne : (i, k) ≠ (i', j') := fun hp => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rw [hik] at hij'; cases hij'
          dsimp only [fP]; rw [ite_eq_right hne]; split_ifs with hc
          · obtain ⟨rfl, hjk⟩ := hc
            exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩⟩, rfl⟩) hnot
          · rfl]
        rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h]
        calc ∑ j ∈ mid, fP (i, j) (i, k)
            ≤ ∑ _j ∈ mid, (1 / (2 * dp i)) := Finset.sum_le_sum fun j hj => by
                have hjk : D.adj j k = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
                have hne : (i, k) ≠ (i, j) := fun hp => by
                  have hsnd : k = j := congrArg Prod.snd hp; rw [hsnd] at hjk; rw [D.irrefl] at hjk; cases hjk
                simp only [fP, hne, ↓reduceIte, hjk, and_self]
                by_cases hdj0 : dp j = 0
                · simp only [hdj0, div_zero]; positivity
                · have hdj : 0 < dp j := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hdj0)
                  calc pS i j / dp j ≤ (dp j / (2 * dp i)) / dp j :=
                          div_le_div_of_nonneg_right (min_le_right _ _) hdj.le
                    _ = 1 / (2 * dp i) := by field_simp [hdj.ne', hdpi.ne']
          _ = (mid.card : ℝ) / (2 * dp i) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 / 2 := by
                have hle : (mid.card : ℝ) ≤ dp i := by
                  dsimp only [dp]; exact_mod_cast Finset.card_le_card Finset.inter_subset_left
                rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
    · by_cases hdk0 : dm k = 0
      · have hzero : ∀ e ∈ arcSet D, fQ e (i, k) = 0 := fun ⟨j', k'⟩ he => by
          have hjk' : D.adj j' k' = true := (Finset.mem_filter.mp he).2
          have hne : (i, k) ≠ (j', k') := fun hp => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rw [hik] at hjk'; cases hjk'
          dsimp only [fQ]; rw [ite_eq_right hne]; split_ifs with hc
          · obtain ⟨rfl, _⟩ := hc
            have : 0 < dm k := by dsimp only [dm]; exact_mod_cast Finset.card_pos.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk'⟩⟩
            linarith
          · rfl
        rw [Finset.sum_eq_zero hzero]; norm_num
      · have hdmk : 0 < dm k := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hdk0)
        have hsub : mid.image (fun j => (j, k)) ⊆ arcSet D := fun e he => by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2⟩
        rw [← Finset.sum_subset hsub fun ⟨j', k'⟩ he hnot => by
          have hjk' : D.adj j' k' = true := (Finset.mem_filter.mp he).2
          have hne : (i, k) ≠ (j', k') := fun hp => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp; rw [hik] at hjk'; cases hjk'
          dsimp only [fQ]; rw [ite_eq_right hne]; split_ifs with hc
          · obtain ⟨rfl, hij⟩ := hc
            exact absurd (Finset.mem_image.mpr ⟨j', Finset.mem_inter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk'⟩⟩, rfl⟩) hnot
          · rfl]
        rw [Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst h]
        calc ∑ j ∈ mid, fQ (j, k) (i, k)
            ≤ ∑ _j ∈ mid, (1 / (2 * dm k)) := Finset.sum_le_sum fun j hj => by
                have hij : D.adj i j = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2
                have hne : (i, k) ≠ (j, k) := fun hp => by
                  have hfst : i = j := congrArg Prod.fst hp; rw [hfst] at hij; rw [D.irrefl] at hij; cases hij
                simp only [fQ, hne, ↓reduceIte, hij, and_self]
                by_cases hdj0 : dm j = 0
                · simp only [hdj0, div_zero]; positivity
                · have hdj : 0 < dm j := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hdj0)
                  calc qS j k / dm j ≤ (dm j / (2 * dm k)) / dm j :=
                          div_le_div_of_nonneg_right (min_le_right _ _) hdj.le
                    _ = 1 / (2 * dm k) := by field_simp [hdj.ne', hdmk.ne']
          _ = (mid.card : ℝ) / (2 * dm k) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ 1 / 2 := by
                have hle : (mid.card : ℝ) ≤ dm k := by
                  dsimp only [dm]; exact_mod_cast Finset.card_le_card Finset.inter_subset_right
                rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Immediate corollary: `BMHallHolds D` for all TT-free oriented graphs via the uniform split. -/
theorem ttFree_oriented_bMHall {n : ℕ} (D : OrientedDigraph n) (htt : D.IsTTFree) :
    BMHallHolds D :=
  bUnifHalfHall_implies_bMHall D (ttFree_oriented_bUnifHalfHall D htt)

/-! ### Part 3 — All-Rank, All-Characteristic `Conj 3A-C1b` & All-Rank TT-Free
    Eulerian Sylvester Injectivity (`Astra #1 Lemma 4, Thm 5, Cor 5.1`) -/

/-- Generic zero-diagonal arc matrix for an arbitrary `Bool` relation (allowing opposite arcs!). -/
noncomputable def genericRelArcMat {n : ℕ} (adj : Fin n → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜] :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) 𝕜) :=
  Matrix.of fun i j => if adj i j = true then MvPolynomial.X (i, j) else 0

private lemma exists_det_ne_zero_submatrix_of_mulVec_inj {m s : ℕ} {F : Type*} [Field F]
    (M : Matrix (Fin m) (Fin s) F) (hinj : Function.Injective M.mulVec) :
    ∃ row : Fin s → Fin m, (M.submatrix row id).det ≠ 0 := by
  have hsurj : Function.Surjective M.transpose.mulVec := by
    let g := M.transpose.mulVecLin
    have hspan_top : LinearMap.range g = ⊤ := by
      rw [eq_top_iff]; intro y _
      by_contra hnot
      -- If `range g ≠ ⊤`, pick a nonzero linear functional killing `range g`!
      have hfin : Module.finrank F ↥(LinearMap.range g) < Module.finrank F (Fin s → F) := by
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_top_iff_ne_top.mpr (show LinearMap.range g ≠ ⊤ from
            fun ht => hnot (by rw [ht]; exact Submodule.mem_top)))
        simpa [finrank_top] using hlt
      obtain ⟨φ, hφ_ne, hφ_ker⟩ : ∃ φ : (Fin s → F) →ₗ[F] F, φ ≠ 0 ∧ ∀ v ∈ LinearMap.range g, φ v = 0 := by
        obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range g)
        have hK_pos : 0 < Module.finrank F ↥K := by
          have := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range g) K
          rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot, add_zero] at this
          omega
        let bK := Module.finBasis F ↥K
        let k0 : Fin (Module.finrank F ↥K) := ⟨0, hK_pos⟩
        let pK : (Fin s → F) →ₗ[F] ↥K := Submodule.projectionOnto K (LinearMap.range g) hK.symm
        let φ : (Fin s → F) →ₗ[F] F := (bK.coord k0).comp pK
        refine ⟨φ, fun h0 => ?_, fun v hv => ?_⟩
        · have hv := LinearMap.congr_fun h0 (bK k0).val
          have hp : pK (bK k0).val = bK k0 := Submodule.projectionOnto_apply_left hK.symm (bK k0)
          simp [φ, hp, Module.Basis.coord_apply, Module.Basis.repr_self] at hv
        · have hp : pK v = 0 := Submodule.projectionOnto_apply_right hK.symm ⟨v, hv⟩
          simp [φ, hp]
      let z : Fin s → F := fun j => φ (Pi.single j 1)
      have hz_ne : z ≠ 0 := fun h0 => hφ_ne (LinearMap.ext fun v => by
        have hv : v = ∑ j : Fin s, v j • Pi.single j (1 : F) := by
          ext k; simp [Pi.single_apply]
        rw [hv, map_sum]; exact Finset.sum_eq_zero fun j _ => by
          rw [map_smul, show φ (Pi.single j 1) = z j from rfl,
            show z j = 0 from congrFun h0 j, smul_zero])
      have hMz : M.mulVec z = 0 := by
        ext i
        have hi := hφ_ker (M.transpose.mulVec (Pi.single i 1)) ⟨Pi.single i 1, rfl⟩
        have hexp : M.transpose.mulVec (Pi.single i 1) = ∑ j : Fin s, M i j • Pi.single j (1 : F) := by
          ext k; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.single_apply]
        rw [hexp, map_sum] at hi
        simpa [Matrix.mulVec, dotProduct, z, smul_eq_mul] using hi
      exact hz_ne (hinj (by rw [hMz, Matrix.mulVec_zero]))
    exact LinearMap.range_eq_top.mp hspan_top
  -- Extract a basis of `Fin s → F` from `Set.range M` (rows of `M`).
  have hspan : Submodule.span F (Set.range (fun i : Fin m => M i)) = ⊤ := by
    rw [eq_top_iff]; intro y _
    obtain ⟨x, rfl⟩ := hsurj y
    have heq : M.transpose.mulVec x = ∑ i : Fin m, x i • M i := by
      ext j; simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_apply, mul_comm]
    rw [heq]; exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent F (Set.range (fun i : Fin m => M i))
  have : Fintype t := ((Set.finite_range (fun i : Fin m => M i)).subset ht_sub).fintype
  have ht_top : Submodule.span F t = ⊤ := by rw [ht_span, hspan]
  let b : Module.Basis t F (Fin s → F) := Module.Basis.mk ht_li (by rw [Subtype.range_coe, ht_top])
  have ht_card : Fintype.card t = s := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_pi, Fintype.card_fin] at h; exact h.symm
  let et : Fin s ≃ t := (Fintype.equivFinOfCardEq ht_card).symm
  let row : Fin s → Fin m := fun a => (ht_sub (et a).property).choose
  have hrow_eq : ∀ a : Fin s, M (row a) = (et a).val := fun a =>
    (ht_sub (et a).property).choose_spec
  refine ⟨row, ?_⟩
  by_contra hdet0
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have horth : ∀ x : t, dotProduct x.val v = 0 := fun x => by
    let a := et.symm x
    have ha := congrFun hv0 a
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at ha
    have hx_eq : x.val = M (row a) := by rw [hrow_eq a, et.apply_symm_apply]
    simpa [hx_eq, dotProduct] using ha
  have hall0 : ∀ w : Fin s → F, dotProduct w v = 0 := fun w => by
    have hw : w ∈ Submodule.span F t := ht_top.symm ▸ Submodule.mem_top
    exact Submodule.span_induction (fun x hx => horth ⟨x, hx⟩) (by simp)
      (fun x y _ _ hx hy => by rw [add_dotProduct, hx, hy, add_zero])
      (fun c x _ hx => by rw [smul_dotProduct, hx, smul_zero]) hw
  exact hv_ne (funext fun j => by simpa [dotProduct, Pi.single_apply] using hall0 (Pi.single j 1))

private lemma relMat_pow_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (ψ : R →+* S) (M : Matrix (Fin n) (Fin n) R) (t : ℕ) :
    (M.map ψ) ^ t = (M ^ t).map ψ := by
  induction t with
  | zero => ext i j; by_cases h : i = j <;> simp [h]
  | succ t ih =>
      rw [pow_succ, pow_succ, ih]; ext i j
      simp [Matrix.mul_apply, map_sum, map_mul]

/-- **`Astra #1 Lemma 4` (General `Bool` Digraph, ALL Ranks, ALL Characteristics!):**
    If `B` is the generic arc matrix of ANY relation `adj : Fin n → Fin n → Bool` (even with
    opposite arcs!) over ANY field `𝕜` embedded into ANY field `L`, and `u ≠ 0` satisfies
    `B^k *ᵥ u = 0` (`k ≥ 1`), then some vertex `v ∈ ⋃_{a < k} supp(B^a *ᵥ u)` has strictly
    fewer than `|supp u|` in-neighbors. -/
theorem generic_rel_nilpotent_chain_exists_lt_inDeg {n k : ℕ} (_hk : 1 ≤ k)
    (adj : Fin n → Fin n → Bool) (𝕜 L : Type*) [Field 𝕜] [Field L]
    (φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφ : Function.Injective φ)
    (u : Fin n → L) (hu : u ≠ 0)
    (hnil : (((genericRelArcMat adj 𝕜).map φ) ^ k).mulVec u = 0) :
    ∃ a : ℕ, a < k ∧ ∃ v ∈ vecSupp ((((genericRelArcMat adj 𝕜).map φ) ^ a).mulVec u),
      (Finset.univ.filter fun w : Fin n => adj w v = true).card < (vecSupp u).card := by
  let B : Matrix (Fin n) (Fin n) L := (genericRelArcMat adj 𝕜).map φ
  let S : Finset (Fin n) := vecSupp u
  let s : ℕ := S.card
  let W : Finset (Fin n) := (Finset.range k).biUnion fun a => vecSupp ((B ^ a).mulVec u)
  have hs_pos : 0 < s := by
    obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    exact Finset.card_pos.mpr ⟨i0, mem_vecSupp.mpr hi0⟩
  by_contra hno; push Not at hno
  have hdeg_W : ∀ v ∈ W, s ≤ (Finset.univ.filter fun w : Fin n => adj w v = true).card := fun v hv => by
    obtain ⟨a, ha, hv_supp⟩ := Finset.mem_biUnion.mp hv
    exact hno a (Finset.mem_range.mp ha) v hv_supp
  -- Construct `s × n` Vandermonde matrix `C` over `F = Frac(𝕜[α_1, …, α_n])`!
  let Rα := MvPolynomial (Fin n) 𝕜
  let F := FractionRing Rα
  let ι : Rα →+* F := algebraMap Rα F
  have hι : Function.Injective ι := IsFractionRing.injective Rα F
  let α : Fin n → F := fun i => ι (MvPolynomial.X i)
  have hα_inj : Function.Injective α := fun i j heq => by
    have hX : (MvPolynomial.X i : Rα) = MvPolynomial.X j := hι heq
    have hc := congrArg (fun p : Rα => p.coeff (Finsupp.single i 1)) hX
    simp only [MvPolynomial.X, MvPolynomial.coeff_monomial, ↓reduceIte] at hc
    by_contra hne
    have hne' : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := by
      simp [Finsupp.single_eq_single_iff, Ne.symm hne]
    rw [ite_eq_right hne'] at hc; exact one_ne_zero hc
  let C : Matrix (Fin s) (Fin n) F := Matrix.of fun a i => (α i) ^ a.val
  have hC_det_ne : ∀ g : Fin s → Fin n, Function.Injective g → (C.submatrix id g).det ≠ 0 := fun g hg => by
    have htr : (C.submatrix id g).transpose = Matrix.vandermonde (α ∘ g) := by
      ext i a; simp [C, Matrix.vandermonde]
    rw [← Matrix.det_transpose, htr, Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => by
      have hne : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      exact sub_ne_zero.mpr fun h => hne (hg (hα_inj h)).symm
  -- Specialize `B` to `Bstar` over `F` with `C *ᵥ (Bstar *ᵥ z') = C *ᵥ z'` on `supp(z') ⊆ W`!
  have hcol_choice : ∀ v : Fin n, ∃ c : Fin n → F,
      (v ∈ W → (∀ w : Fin n, adj w v = false → c w = 0) ∧ ∀ a : Fin s, ∑ w : Fin n, C a w * c w = C a v) := by
    intro v
    by_cases hv : v ∈ W
    · obtain ⟨Jv, hJv_sub, hJv_card⟩ := Finset.exists_subset_card_eq (hdeg_W v hv)
      let eJ : Fin s ≃ ↥Jv := (Fintype.equivFinOfCardEq (by simp [hJv_card])).symm
      let g : Fin s → Fin n := fun r => (eJ r).val
      have hg_inj : Function.Injective g := Subtype.val_injective.comp eJ.injective
      let M := C.submatrix id g
      have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hC_det_ne g hg_inj)
      let cv : Fin s → F := M⁻¹.mulVec (fun a => C a v)
      let c : Fin n → F := fun w => if hw : w ∈ Jv then cv (eJ.symm ⟨w, hw⟩) else 0
      refine ⟨c, fun _ => ⟨fun w hw => ?_, fun a => ?_⟩⟩
      · have hnot : w ∉ Jv := fun hm => by
          have := (Finset.mem_filter.mp (hJv_sub hm)).2; rw [hw] at this; cases this
        simp [c, hnot]
      · have hsum : ∑ w : Fin n, C a w * c w = (M.mulVec cv) a := by
          rw [← Finset.sum_subset (Finset.subset_univ Jv) (fun w _ hw => by simp [c, hw])]
          rw [← Finset.sum_coe_sort Jv, ← Equiv.sum_comp eJ]
          simp only [M, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, g, c]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [dite_eq_left (eJ r).property, show eJ.symm ⟨(eJ r).val, (eJ r).property⟩ = r by simp]
        rw [hsum]
        have hm := congrFun (by rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hunit, Matrix.one_mulVec] :
          M.mulVec cv = fun a => C a v) a
        exact hm
    · exact ⟨0, fun hv' => absurd hv' hv⟩
  choose ccol hccol using hcol_choice
  let Bstar' : Matrix (Fin n) (Fin n) F := Matrix.of fun w v => if v ∈ W then ccol v w else 0
  have hBstar'_supp : ∀ w v : Fin n, adj w v = false → Bstar' w v = 0 := fun w v h => by
    dsimp only [Bstar', Matrix.of_apply]; split_ifs with hv
    · exact (hccol v hv).1 w h
    · rfl
  have hCBstar : ∀ z' : Fin n → F, vecSupp z' ⊆ W → C.mulVec (Bstar'.mulVec z') = C.mulVec z' := by
    intro z' hz'
    ext a
    simp only [Matrix.mulVec, dotProduct]
    calc ∑ w : Fin n, C a w * ∑ v : Fin n, Bstar' w v * z' v
        = ∑ w : Fin n, ∑ v : Fin n, C a w * Bstar' w v * z' v :=
            Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v : Fin n, (∑ w : Fin n, C a w * Bstar' w v) * z' v := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun v _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ v : Fin n, C a v * z' v := Finset.sum_congr rfl fun v _ => by
            by_cases hv : v ∈ W
            · have h := (hccol v hv).2 a
              simp only [Bstar', Matrix.of_apply, hv, ↓reduceIte]
              rw [h]
            · have hz0 : z' v = 0 := by by_contra hne; exact hv (hz' (mem_vecSupp.mpr hne))
              simp [hz0]
  -- Build stacked polynomial matrix `Mpoly` representing `(B^a z)_{V \ W} = 0 (a < k)` and `B^k z = 0`.
  let eS : Fin s ≃ ↥S := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let Bpoly := genericRelArcMat adj 𝕜
  let Idx := (Fin k × {v : Fin n // v ∉ W}) ⊕ Fin n
  let eIdx : Fin (Fintype.card Idx) ≃ Idx := (Fintype.equivFin Idx).symm
  let Mpoly : Matrix (Fin (Fintype.card Idx)) (Fin s) (MvPolynomial (Fin n × Fin n) 𝕜) :=
    Matrix.of fun r j =>
      match eIdx r with
      | Sum.inl (a, v) => (Bpoly ^ a.val) v.val (eS j).val
      | Sum.inr v => (Bpoly ^ k) v (eS j).val
  -- Evaluate `Mpoly` at `Bstar'` over `F`!
  let ev : MvPolynomial (Fin n × Fin n) 𝕜 →+* F :=
    MvPolynomial.eval₂Hom (algebraMap 𝕜 F) (fun p => Bstar' p.1 p.2)
  have hBpoly_ev : Bpoly.map ev = Bstar' := by
    ext w v; simp only [Bpoly, genericRelArcMat, Matrix.map_apply, Matrix.of_apply]
    by_cases h : adj w v = true
    · simp [h, ev]
    · simp [h, hBstar'_supp w v (Bool.eq_false_iff.mpr h)]
  have hMev_inj : Function.Injective (Mpoly.map ev).mulVec := by
    intro z1 z2 heq
    have h0 : (Mpoly.map ev).mulVec (z1 - z2) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    let z : Fin s → F := z1 - z2
    let z' : Fin n → F := fun v => if hv : v ∈ S then z (eS.symm ⟨v, hv⟩) else 0
    have hz'_mul : ∀ (t : ℕ) (v : Fin n), ((Bstar' ^ t).mulVec z') v =
        ∑ j : Fin s, (Bstar' ^ t) v (eS j).val * z j := fun t v => by
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by simp [z', hw]]
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      exact Finset.sum_congr rfl fun j _ => by simp [z', (eS j).property]
    have hsupp_in_W : ∀ a : ℕ, a < k → vecSupp ((Bstar' ^ a).mulVec z') ⊆ W := fun a ha v hv => by
      by_contra hvnW
      let r := eIdx.symm (Sum.inl (⟨a, ha⟩, ⟨v, hvnW⟩))
      have hr := congrFun h0 r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Mpoly, Matrix.of_apply, r,
        Equiv.apply_symm_apply, Pi.zero_apply] at hr
      have hpow : ∀ j : Fin s, ev ((Bpoly ^ a) v (eS j).val) = (Bstar' ^ a) v (eS j).val := fun j => by
        rw [← hBpoly_ev, relMat_pow_map ev Bpoly a, Matrix.map_apply]
      simp_rw [hpow] at hr
      change ∑ x : Fin s, (Bstar' ^ a) v (eS x).val * z x = 0 at hr
      rw [← hz'_mul a v] at hr
      exact (mem_vecSupp.mp hv) hr
    have hC_inv : ∀ a : ℕ, a ≤ k → C.mulVec ((Bstar' ^ a).mulVec z') = C.mulVec z' := fun a => by
      induction a with
      | zero => intro _; simp
      | succ a ih =>
          intro ha
          have hstep : (Bstar' ^ (a + 1)).mulVec z' = Bstar'.mulVec ((Bstar' ^ a).mulVec z') := by
            rw [pow_succ', Matrix.mulVec_mulVec]
          rw [hstep, hCBstar _ (hsupp_in_W a (by omega)), ih (by omega)]
    have hBk0 : (Bstar' ^ k).mulVec z' = 0 := by
      ext v
      let r := eIdx.symm (Sum.inr v)
      have hr := congrFun h0 r
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Mpoly, Matrix.of_apply, r,
        Equiv.apply_symm_apply, Pi.zero_apply] at hr
      have hpow : ∀ j : Fin s, ev ((Bpoly ^ k) v (eS j).val) = (Bstar' ^ k) v (eS j).val := fun j => by
        rw [← hBpoly_ev, relMat_pow_map ev Bpoly k, Matrix.map_apply]
      simp_rw [hpow] at hr
      rw [hz'_mul k v]; exact hr
    have hCz0 : C.mulVec z' = 0 := by
      have := hC_inv k le_rfl; rw [hBk0, Matrix.mulVec_zero] at this; exact this.symm
    have hMsub0 : (C.submatrix id (fun j : Fin s => (eS j).val)).mulVec z = 0 := by
      ext a
      have ha := congrFun hCz0 a
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Pi.zero_apply] at ha ⊢
      rw [← ha, ← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by simp [z', hw]]
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
      exact Finset.sum_congr rfl fun j _ => by simp [z', (eS j).property]
    have hdet := hC_det_ne (fun j => (eS j).val) (Subtype.val_injective.comp eS.injective)
    have hz0 : z = 0 := by
      have h1 := congrArg (C.submatrix id (fun j => (eS j).val))⁻¹.mulVec hMsub0
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact h1
    exact sub_eq_zero.mp hz0
  -- Extract a nonzero `s × s` minor over `F`, lift to `MvPolynomial`, map by injective `φ` to `L`!
  obtain ⟨row, hrow_det⟩ := exists_det_ne_zero_submatrix_of_mulVec_inj (Mpoly.map ev) hMev_inj
  have hpoly_det : (Mpoly.submatrix row id).det ≠ 0 := fun h0 => by
    apply hrow_det
    have heq : (Mpoly.map ev).submatrix row id = ev.mapMatrix (Mpoly.submatrix row id) := rfl
    rw [heq, ← RingHom.map_det, h0, map_zero]
  have hL_det : ((Mpoly.map φ).submatrix row id).det ≠ 0 := fun h0 => by
    apply hpoly_det
    apply hφ
    have heq : (Mpoly.map φ).submatrix row id = φ.mapMatrix (Mpoly.submatrix row id) := rfl
    rw [heq, ← RingHom.map_det] at h0; rw [h0, map_zero]
  let zu : Fin s → L := fun j => u (eS j).val
  have hzu_ne : zu ≠ 0 := fun h0 => by
    obtain ⟨i0, hi0⟩ : ∃ i, u i ≠ 0 := by by_contra h; push Not at h; exact hu (funext h)
    have hz := congrFun h0 (eS.symm ⟨i0, mem_vecSupp.mpr hi0⟩)
    simp only [zu, Equiv.apply_symm_apply, Pi.zero_apply] at hz
    exact hi0 hz
  have hzu_ker : ((Mpoly.map φ).submatrix row id).mulVec zu = 0 := by
    ext r
    have hmul_eq : ∀ (t : ℕ) (v : Fin n),
        ∑ j : Fin s, φ ((Bpoly ^ t) v (eS j).val) * zu j = ((B ^ t).mulVec u) v := fun t v => by
      simp only [Matrix.mulVec, dotProduct, zu]
      have hpow : ∀ j : Fin s, φ ((Bpoly ^ t) v (eS j).val) = (B ^ t) v (eS j).val := fun j => by
        rw [show B = Bpoly.map φ from rfl, relMat_pow_map φ Bpoly t, Matrix.map_apply]
      simp_rw [hpow]
      rw [← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by
        have hw0 : u w = 0 := by by_contra hne; exact hw (mem_vecSupp.mpr hne)
        simp [hw0]]
      rw [← Finset.sum_coe_sort S, ← Equiv.sum_comp eS]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
      Mpoly, Matrix.of_apply, Pi.zero_apply]
    cases hr : eIdx (row r) with
    | inl av =>
        rw [hmul_eq av.1.val av.2.val]
        by_contra hne
        exact av.2.property (Finset.mem_biUnion.mpr ⟨av.1.val, Finset.mem_range.mpr av.1.isLt,
          mem_vecSupp.mpr hne⟩)
    | inr v =>
        rw [hmul_eq k v]; exact congrFun hnil v
  have hzu0 : zu = 0 := by
    have h1 := congrArg ((Mpoly.map φ).submatrix row id)⁻¹.mulVec hzu_ker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  exact hzu_ne hzu0

/-- **`Astra #1 Lemma 4` (`OrientedDigraph` API):**
    Specialized wrapper using `genericArcMat D 𝕜`. -/
theorem generic_nilpotent_chain_exists_lt_inDeg {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (𝕜 L : Type*) [Field 𝕜] [Field L]
    (φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L) (hφ : Function.Injective φ)
    (u : Fin n → L) (hu : u ≠ 0)
    (hnil : (((genericArcMat D 𝕜).map φ) ^ k).mulVec u = 0) :
    ∃ a : ℕ, a < k ∧ ∃ v ∈ vecSupp ((((genericArcMat D 𝕜).map φ) ^ a).mulVec u),
      (D.inNbrs v).card < (vecSupp u).card := by
  have h := generic_rel_nilpotent_chain_exists_lt_inDeg hk D.adj 𝕜 L φ hφ u hu hnil
  exact h

private lemma ratFunc_map_poly_eq_sum_range {K : Type*} [Field K]
    (p : Polynomial K) (d : ℕ) (hd : p.natDegree < d) :
    algebraMap (Polynomial K) (RatFunc K) p =
      ∑ a ∈ Finset.range d, (RatFunc.X : RatFunc K) ^ a * algebraMap K (RatFunc K) (p.coeff a) := by
  have hsum : p = ∑ a ∈ Finset.range d, Polynomial.C (p.coeff a) * Polynomial.X ^ a := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
    by_cases hk : k < d
    · simp [hk]
    · simp only [Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  conv_lhs => rw [hsum]
  rw [map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, map_pow, RatFunc.algebraMap_X,
    show algebraMap (Polynomial K) (RatFunc K) (Polynomial.C (p.coeff a)) =
      algebraMap K (RatFunc K) (p.coeff a) from
      (IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K) _).symm, mul_comm]

private lemma mat_map_mul_ringHom {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A B : Matrix (Fin n) (Fin n) R) :
    A.map f * B.map f = (A * B).map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma ratFunc_polyMat_nilpotent {n : ℕ} {K : Type*} [Field K]
    (BK : Matrix (Fin n) (Fin n) K) (Qpoly : Matrix (Fin n) (Fin n) (Polynomial K))
    (hQ_comm : (BK.map Polynomial.C) * Qpoly = (Polynomial.X : Polynomial K) • (Qpoly * (BK.map Polynomial.C))) :
    ∃ h : ℕ, (BK.map (algebraMap K (RatFunc K))) ^ (h + 1) *
      Qpoly.map (algebraMap (Polynomial K) (RatFunc K)) = 0 := by
  let h : ℕ := Finset.univ.sum fun p : Fin n × Fin n => (Qpoly p.1 p.2).natDegree
  let Pcoef : ℕ → Matrix (Fin n) (Fin n) K := fun a => Matrix.of fun i j => (Qpoly i j).coeff a
  have hcoeff_0 : BK * Pcoef 0 = 0 := Matrix.ext fun i j => by
    have hc := congrArg (fun p : Polynomial K => p.coeff 0) (congrFun (congrFun hQ_comm i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_mul_zero] at hc
    simpa [Pcoef, Matrix.mul_apply] using hc
  have hcoeff_succ : ∀ a : ℕ, BK * Pcoef (a + 1) = Pcoef a * BK := fun a => Matrix.ext fun i j => by
    have hc := congrArg (fun p : Polynomial K => p.coeff (a + 1)) (congrFun (congrFun hQ_comm i) j)
    simp only [Matrix.mul_apply, Matrix.map_apply, Polynomial.finsetSum_coeff,
      Polynomial.coeff_C_mul, Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_X_mul,
      Polynomial.coeff_mul_C] at hc
    simpa [Pcoef, Matrix.mul_apply] using hc
  have hBpow_kill : ∀ a : ℕ, BK ^ (a + 1) * Pcoef a = 0 := fun a => by
    induction a with
    | zero => simpa using hcoeff_0
    | succ a ih =>
        calc BK ^ (a + 2) * Pcoef (a + 1)
            = BK ^ (a + 1) * (BK * Pcoef (a + 1)) := by rw [pow_succ, Matrix.mul_assoc]
          _ = BK ^ (a + 1) * (Pcoef a * BK) := by rw [hcoeff_succ a]
          _ = (BK ^ (a + 1) * Pcoef a) * BK := by rw [Matrix.mul_assoc]
          _ = 0 := by rw [ih, Matrix.zero_mul]
  have hsum_Q : Qpoly.map (algebraMap (Polynomial K) (RatFunc K)) =
      ∑ a ∈ Finset.range (h + 1), ((RatFunc.X : RatFunc K) ^ a) • (Pcoef a).map (algebraMap K (RatFunc K)) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Pcoef, Matrix.of_apply]
    have hdeg : (Qpoly i j).natDegree < h + 1 := Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun p : Fin n × Fin n => (Qpoly p.1 p.2).natDegree)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i, j)))
    exact ratFunc_map_poly_eq_sum_range (Qpoly i j) (h + 1) hdeg
  refine ⟨h, ?_⟩
  rw [hsum_Q, Matrix.mul_sum]
  refine Finset.sum_eq_zero fun a ha => ?_
  have ha_le : a ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [Matrix.mul_smul, relMat_pow_map (algebraMap K (RatFunc K)) BK (h + 1),
    mat_map_mul_ringHom (algebraMap K (RatFunc K))]
  have hz : BK ^ (h + 1) * Pcoef a = 0 := by
    rw [show h + 1 = (h - a) + (a + 1) by omega, pow_add, Matrix.mul_assoc, hBpow_kill a, Matrix.mul_zero]
  rw [hz, show (0 : Matrix (Fin n) (Fin n) K).map (algebraMap K (RatFunc K)) = 0 from by ext r c; simp, smul_zero]

private lemma ratFunc_comm_nilpotent {n : ℕ} {K : Type*} [Field K]
    (BK : Matrix (Fin n) (Fin n) K)
    (P : Matrix (Fin n) (Fin n) (RatFunc K))
    (hcomm : BK.map (algebraMap K (RatFunc K)) * P =
      (RatFunc.X : RatFunc K) • (P * BK.map (algebraMap K (RatFunc K)))) :
    ∃ h : ℕ, (BK.map (algebraMap K (RatFunc K))) ^ (h + 1) * P = 0 := by
  let L := RatFunc K
  let B := BK.map (algebraMap K L)
  let t : L := RatFunc.X
  let ιP : Polynomial K →+* L := algebraMap (Polynomial K) L
  have hιP_inj : Function.Injective ιP := IsFractionRing.injective (Polynomial K) L
  have hfrac : ∀ p : Fin n × Fin n, ∃ a b : Polynomial K, b ≠ 0 ∧ ιP b * P p.1 p.2 = ιP a := fun p => by
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Polynomial K) (P p.1 p.2)
    refine ⟨a, b, nonZeroDivisors.ne_zero hb, ?_⟩
    rw [← hab]
    have hbne : ιP b ≠ 0 := fun h0 => nonZeroDivisors.ne_zero hb (hιP_inj (by rw [h0, map_zero]))
    exact mul_div_cancel₀ _ hbne
  choose num den hden_ne hden_eq using hfrac
  let Dden : Polynomial K := ∏ p : Fin n × Fin n, den p
  have hDden_ne : Dden ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => hden_ne p
  have hιD_ne : ιP Dden ≠ 0 := fun h0 => hDden_ne (hιP_inj (by rw [h0, map_zero]))
  let Qpoly : Matrix (Fin n) (Fin n) (Polynomial K) := Matrix.of fun i j =>
    (∏ p ∈ Finset.univ.erase (i, j), den p) * num (i, j)
  have hQ_eq : Qpoly.map ιP = ιP Dden • P := by
    ext i j
    simp only [Qpoly, Matrix.map_apply, Matrix.of_apply, map_mul, Matrix.smul_apply, smul_eq_mul]
    have hsplit : Dden = (∏ p ∈ Finset.univ.erase (i, j), den p) * den (i, j) := by
      rw [mul_comm]; exact (Finset.mul_prod_erase Finset.univ den (Finset.mem_univ (i, j))).symm
    rw [hsplit, map_mul, mul_assoc, hden_eq (i, j)]
  have hQ_comm : (BK.map Polynomial.C) * Qpoly = (Polynomial.X : Polynomial K) • (Qpoly * (BK.map Polynomial.C)) := by
    apply Matrix.ext; intro i j; apply hιP_inj
    have hC_eq : ∀ a b : Fin n, ιP (Polynomial.C (BK a b)) = B a b := fun a b =>
      (IsScalarTower.algebraMap_apply K (Polynomial K) L (BK a b)).symm
    have hX_eq : ιP Polynomial.X = t := RatFunc.algebraMap_X
    have hL : ιP (((BK.map Polynomial.C) * Qpoly) i j) = (B * (ιP Dden • P)) i j := by
      rw [← hQ_eq, Matrix.mul_apply, map_sum, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ => by rw [map_mul, Matrix.map_apply, hC_eq]; rfl
    have hR : ιP (((Polynomial.X : Polynomial K) • (Qpoly * (BK.map Polynomial.C))) i j) =
        (t • ((ιP Dden • P) * B)) i j := by
      rw [← hQ_eq, Matrix.smul_apply, smul_eq_mul, map_mul, hX_eq, Matrix.mul_apply, map_sum,
        Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      congr 1; exact Finset.sum_congr rfl fun r _ => by rw [map_mul, Matrix.map_apply, hC_eq]; rfl
    rw [hL, hR, Matrix.mul_smul, Matrix.smul_mul, smul_comm, hcomm]
  obtain ⟨h, hQ0⟩ := ratFunc_polyMat_nilpotent BK Qpoly hQ_comm
  rw [show Qpoly.map (algebraMap (Polynomial K) (RatFunc K)) = ιP Dden • P from hQ_eq, Matrix.mul_smul] at hQ0
  exact ⟨h, (smul_eq_zero.mp hQ0).resolve_left hιD_ne⟩

/-- **`Astra #1 Theorem 5a` (General `Bool` Digraph — ALL Ranks, ALL Characteristics, Digons Allowed!):**
    On ANY finite Eulerian relation `adj : Fin n → Fin n → Bool`, the ONLY arc-supported `P`
    over `RatFunc (Frac(𝕜[B]))` solving `B * P = t • (P * B)` is `P = 0`. -/
theorem eulerian_rel_scaled_commutant_eq_zero {n : ℕ}
    (adj : Fin n → Fin n → Bool)
    (hEul : ∀ v : Fin n,
      (Finset.univ.filter fun w : Fin n => adj v w = true).card =
      (Finset.univ.filter fun w : Fin n => adj w v = true).card)
    (𝕜 : Type*) [Field 𝕜] :
    let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
    let L := RatFunc K
    let B : Matrix (Fin n) (Fin n) L :=
      ((genericRelArcMat adj 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)).map (algebraMap K L)
    let t : L := RatFunc.X
    ∀ P : Matrix (Fin n) (Fin n) L,
      (∀ i j, adj i j = false → P i j = 0) →
      B * P = t • (P * B) → P = 0 := by
  intro K L B t P hPsupp hcomm
  by_contra hPne
  have ht_ne : t ≠ 0 := RatFunc.X_ne_zero
  let BK : Matrix (Fin n) (Fin n) K :=
    (genericRelArcMat adj 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)
  obtain ⟨hdeg, hB_nil_P⟩ := ratFunc_comm_nilpotent BK P hcomm
  change B ^ (hdeg + 1) * P = 0 at hB_nil_P
  have hcomm_pow : ∀ a : ℕ, B ^ a * P = (t ^ a) • (P * B ^ a) := fun a => by
    induction a with
    | zero => simp
    | succ a ih =>
        calc B ^ (a + 1) * P = B * (B ^ a * P) := by rw [pow_succ', Matrix.mul_assoc]
          _ = (t ^ a) • ((B * P) * B ^ a) := by rw [ih, Matrix.mul_smul, Matrix.mul_assoc]
          _ = (t ^ a) • ((t • (P * B)) * B ^ a) := by rw [hcomm]
          _ = (t ^ (a + 1)) • (P * B ^ (a + 1)) := by
                rw [Matrix.smul_mul, smul_smul, ← pow_succ, Matrix.mul_assoc, ← pow_succ']
  have hP_nil_B : P * B ^ (hdeg + 1) = 0 := by
    have h := hcomm_pow (hdeg + 1)
    rw [hB_nil_P] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ ht_ne)
  -- Active rows and active columns!
  let actR : Finset (Fin n) := Finset.univ.filter fun i => ∃ j, P i j ≠ 0
  let actC : Finset (Fin n) := Finset.univ.filter fun j => ∃ i, P i j ≠ 0
  have hact_ne : (actR ∪ actC).Nonempty := by
    obtain ⟨i0, j0, h0⟩ : ∃ i j, P i j ≠ 0 := by by_contra hall; push Not at hall; exact hPne (Matrix.ext hall)
    exact ⟨i0, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j0, h0⟩)⟩
  let deg : Fin n → ℕ := fun v => (Finset.univ.filter fun w : Fin n => adj w v = true).card
  obtain ⟨v0, hv0_mem, hv0_min⟩ := Finset.exists_min_image (actR ∪ actC) deg hact_ne
  let φ : MvPolynomial (Fin n × Fin n) 𝕜 →+* L :=
    (algebraMap K L).comp (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)
  have hφ : Function.Injective φ := (RingHom.injective (algebraMap K L)).comp (IsFractionRing.injective _ _)
  have hB_eq_φ : B = (genericRelArcMat adj 𝕜).map φ := by ext a b; rfl
  rcases Finset.mem_union.mp hv0_mem with hv0R | hv0C
  · -- Minimum degree occurs at an active row `v0`: transpose and use `rev`!
    obtain ⟨j0, hP0⟩ := (Finset.mem_filter.mp hv0R).2
    let u : Fin n → L := fun j => P v0 j
    have hu_ne : u ≠ 0 := fun h0 => hP0 (congrFun h0 j0)
    have hnilT : ((B.transpose) ^ (hdeg + 1)).mulVec u = 0 := by
      ext j
      have h := congrFun (congrFun hP_nil_B v0) j
      rw [show (B.transpose) ^ (hdeg + 1) = (B ^ (hdeg + 1)).transpose from (Matrix.transpose_pow B (hdeg + 1)).symm]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, u, mul_comm] using h
    let φrev : MvPolynomial (Fin n × Fin n) 𝕜 →+* L :=
      φ.comp (MvPolynomial.rename Prod.swap).toRingHom
    have hφrev : Function.Injective φrev :=
      hφ.comp (MvPolynomial.rename_injective Prod.swap Prod.swap_bijective.injective)
    have hBt_eq : B.transpose = (genericRelArcMat (fun a b => adj b a) 𝕜).map φrev := by
      ext a b
      simp only [B, genericRelArcMat, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
        φ, φrev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      by_cases hab : adj b a = true
      · simp [hab, MvPolynomial.rename_X]
      · simp [hab]
    rw [hBt_eq] at hnilT
    obtain ⟨a, _, w, hw_supp, hw_lt⟩ := generic_rel_nilpotent_chain_exists_lt_inDeg (by omega : 1 ≤ hdeg + 1)
      (fun a b => adj b a) 𝕜 L φrev hφrev u hu_ne hnilT
    rw [← hBt_eq] at hw_supp
    have hw_actC : w ∈ actC := by
      have hne : ((B.transpose ^ a).mulVec u) w ≠ 0 := mem_vecSupp.mp hw_supp
      rw [show (B.transpose) ^ a = (B ^ a).transpose from (Matrix.transpose_pow B a).symm] at hne
      have hent : (P * B ^ a) v0 w ≠ 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, u, mul_comm] using hne
      have hent' : (B ^ a * P) v0 w ≠ 0 := by
        rw [hcomm_pow a, Matrix.smul_apply, smul_eq_mul]
        exact mul_ne_zero (pow_ne_zero a ht_ne) hent
      by_contra hnot
      have hcol0 : ∀ i, P i w = 0 := fun i => by
        by_contra hi; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi⟩)
      exact hent' (by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun i _ => by simp [hcol0 i])
    have hu_le : (vecSupp u).card ≤ deg v0 := by
      rw [show deg v0 = (Finset.univ.filter fun w : Fin n => adj v0 w = true).card from (hEul v0).symm]
      refine Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnot; exact (mem_vecSupp.mp hw) (hPsupp v0 w (Bool.eq_false_iff.mpr hnot))
    have hdeg_w : (Finset.univ.filter fun x : Fin n => adj w x = true).card = deg w := hEul w
    have hmin_le := hv0_min w (Finset.mem_union_right _ hw_actC)
    omega
  · -- Minimum degree occurs at an active column `v0`!
    obtain ⟨i0, hP0⟩ := (Finset.mem_filter.mp hv0C).2
    let u : Fin n → L := fun i => P i v0
    have hu_ne : u ≠ 0 := fun h0 => hP0 (congrFun h0 i0)
    have hnilC : (((genericRelArcMat adj 𝕜).map φ) ^ (hdeg + 1)).mulVec u = 0 := by
      rw [← hB_eq_φ]; ext i
      have h := congrFun (congrFun hB_nil_P i) v0
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u] using h
    obtain ⟨a, _, w, hw_supp, hw_lt⟩ := generic_rel_nilpotent_chain_exists_lt_inDeg (by omega : 1 ≤ hdeg + 1)
      adj 𝕜 L φ hφ u hu_ne hnilC
    rw [← hB_eq_φ] at hw_supp
    have hw_actR : w ∈ actR := by
      have hne : (B ^ a * P) w v0 ≠ 0 := by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, u] using mem_vecSupp.mp hw_supp
      rw [hcomm_pow a, Matrix.smul_apply, smul_eq_mul] at hne
      have hent : (P * B ^ a) w v0 ≠ 0 := right_ne_zero_of_mul hne
      by_contra hnot
      have hrow0 : ∀ j, P w j = 0 := fun j => by
        by_contra hj; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)
      exact hent (by rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun j _ => by simp [hrow0 j])
    have hu_le : (vecSupp u).card ≤ deg v0 :=
      Finset.card_le_card fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hnot; exact (mem_vecSupp.mp hi) (hPsupp i v0 (Bool.eq_false_iff.mpr hnot))⟩
    have hmin_le := hv0_min w (Finset.mem_union_left _ hw_actR)
    change deg w < (vecSupp u).card at hw_lt
    omega

/-- **`Astra #1 Theorem 5a` (`OrientedDigraph` API — ALL Ranks, ALL Characteristics!):** -/
theorem eulerian_scaled_commutant_eq_zero {n : ℕ} (D : OrientedDigraph n)
    (hEul : D.IsEulerian) (𝕜 : Type*) [Field 𝕜] :
    let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
    let L := RatFunc K
    let B : Matrix (Fin n) (Fin n) L :=
      ((genericArcMat D 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)).map (algebraMap K L)
    let t : L := RatFunc.X
    ∀ P : Matrix (Fin n) (Fin n) L,
      (∀ i j, D.adj i j = false → P i j = 0) →
      B * P = t • (P * B) → P = 0 :=
  eulerian_rel_scaled_commutant_eq_zero D.adj (fun v => (hEul v)) 𝕜

/-- **`Astra #1 Theorem 5b` (Independent Generic Matrices `B_X * P = P * B_Y` — ALL Ranks, ALL Characteristics!):** -/
theorem eulerian_independent_commutant_eq_zero {n : ℕ} (D : OrientedDigraph n)
    (hEul : D.IsEulerian) (𝕜 : Type*) [Field 𝕜] :
    let R := MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) 𝕜
    let L := FractionRing R
    let φ : R →+* L := algebraMap R L
    let BX : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
      if D.adj i j = true then φ (MvPolynomial.X (Sum.inl (i, j))) else 0
    let BY : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
      if D.adj i j = true then φ (MvPolynomial.X (Sum.inr (i, j))) else 0
    ∀ P : Matrix (Fin n) (Fin n) L,
      (∀ i j, D.adj i j = false → P i j = 0) →
      BX * P = P * BY → P = 0 := by
  intro R L φ BX BY P hPsupp hcomm
  let A := arcSet D
  let s := A.card
  let eA : Fin s ≃ ↥A := (Fintype.equivFinOfCardEq (by simp [s])).symm
  let eIdx : Fin (Fintype.card (Fin n × Fin n)) ≃ Fin n × Fin n := (Fintype.equivFin _).symm
  let BXp : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    if D.adj i j = true then MvPolynomial.X (Sum.inl (i, j)) else 0
  let BYp : Matrix (Fin n) (Fin n) R := Matrix.of fun i j =>
    if D.adj i j = true then MvPolynomial.X (Sum.inr (i, j)) else 0
  let Mpoly : Matrix (Fin (Fintype.card (Fin n × Fin n))) (Fin s) R := Matrix.of fun r c =>
    let (i, j) := eIdx r
    let (a, b) := (eA c).val
    (if j = b then BXp i a else 0) - (if i = a then BYp b j else 0)
  -- Specialize `B_X ↦ B`, `B_Y ↦ t • B` over `RatFunc (Frac(𝕜[B]))`!
  let K0 := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
  let L0 := RatFunc K0
  let B0 : Matrix (Fin n) (Fin n) L0 :=
    ((genericArcMat D 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K0)).map (algebraMap K0 L0)
  let t0 : L0 := RatFunc.X
  let ev : R →+* L0 := MvPolynomial.eval₂Hom (algebraMap 𝕜 L0) fun
    | Sum.inl p => B0 p.1 p.2
    | Sum.inr p => t0 * B0 p.1 p.2
  have hMev_inj : Function.Injective (Mpoly.map ev).mulVec := by
    intro z1 z2 heq
    have h0 : (Mpoly.map ev).mulVec (z1 - z2) = 0 := by rw [Matrix.mulVec_sub, heq, sub_self]
    let z := z1 - z2
    let Q : Matrix (Fin n) (Fin n) L0 := Matrix.of fun a b =>
      if h : (a, b) ∈ A then z (eA.symm ⟨(a, b), h⟩) else 0
    have hQsupp : ∀ a b, D.adj a b = false → Q a b = 0 := fun a b hab => by
      have hnot : (a, b) ∉ A := fun hm => by have := (Finset.mem_filter.mp hm).2; rw [hab] at this; cases this
      simp [Q, hnot]
    have hQcomm : B0 * Q = t0 • (Q * B0) := Matrix.ext fun i j => by
      have hr := congrFun h0 (eIdx.symm (i, j))
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Mpoly, Matrix.of_apply,
        Equiv.apply_symm_apply, Pi.zero_apply, map_sub, sub_mul, Finset.sum_sub_distrib,
        sub_eq_zero] at hr
      have hL : (B0 * Q) i j = ∑ c : Fin s, ev (if j = (eA c).val.2 then BXp i (eA c).val.1 else 0) * z c := by
        rw [Matrix.mul_apply, show (∑ a : Fin n, B0 i a * Q a j) =
            ∑ p : Fin n × Fin n, if p.2 = j then B0 i p.1 * Q p.1 p.2 else 0 by
          rw [Fintype.sum_prod_type]
          exact Finset.sum_congr rfl fun a _ => by simp]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by simp [Q, hp]]
        rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hjb : j = (eA c).val.2
        · have hb : (eA c).val.2 = j := hjb.symm
          have hBX : ev (BXp i (eA c).val.1) = B0 i (eA c).val.1 := by
            dsimp only [BXp, Matrix.of_apply, B0, genericArcMat]
            by_cases ha : D.adj i (eA c).val.1 = true
            · simp only [ha, ↓reduceIte, Matrix.map_apply, Matrix.of_apply]
              dsimp only [ev]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
              simp only [B0, genericArcMat, Matrix.map_apply, Matrix.of_apply, ha, ↓reduceIte]
            · simp only [ha, Bool.false_eq_true, ↓reduceIte, map_zero, Matrix.map_apply, Matrix.of_apply]
          rw [ite_eq_left hjb, ite_eq_left hb, hBX]
          dsimp only [Q, Matrix.of_apply]; rw [dite_eq_left (eA c).property, Equiv.symm_apply_apply]
        · have hb : (eA c).val.2 ≠ j := Ne.symm hjb
          rw [ite_eq_right hjb, ite_eq_right hb, map_zero, zero_mul]
      have hR : (t0 • (Q * B0)) i j = ∑ c : Fin s, ev (if i = (eA c).val.1 then BYp (eA c).val.2 j else 0) * z c := by
        rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum,
          show (∑ b : Fin n, t0 * (Q i b * B0 b j)) =
            ∑ p : Fin n × Fin n, if p.1 = i then t0 * (Q p.1 p.2 * B0 p.2 j) else 0 by
          rw [Fintype.sum_prod_type]
          calc ∑ b : Fin n, t0 * (Q i b * B0 b j)
              = ∑ a : Fin n, if a = i then ∑ b : Fin n, t0 * (Q a b * B0 b j) else 0 := by
                  simp
            _ = ∑ a : Fin n, ∑ b : Fin n, if a = i then t0 * (Q a b * B0 b j) else 0 :=
                  Finset.sum_congr rfl fun a _ => by split_ifs <;> simp]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by simp [Q, hp]]
        rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hia : i = (eA c).val.1
        · have ha' : (eA c).val.1 = i := hia.symm
          have hBY : ev (BYp (eA c).val.2 j) = t0 * B0 (eA c).val.2 j := by
            dsimp only [BYp, Matrix.of_apply, B0, genericArcMat]
            by_cases hbj : D.adj (eA c).val.2 j = true
            · simp only [hbj, ↓reduceIte, Matrix.map_apply, Matrix.of_apply]
              dsimp only [ev]; rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
              simp only [B0, genericArcMat, Matrix.map_apply, Matrix.of_apply, hbj, ↓reduceIte]
            · simp only [hbj, Bool.false_eq_true, ↓reduceIte, map_zero, Matrix.map_apply, Matrix.of_apply, mul_zero]
          rw [ite_eq_left hia, ite_eq_left ha', hBY]
          dsimp only [Q, Matrix.of_apply]; rw [dite_eq_left (eA c).property, Equiv.symm_apply_apply]; ring
        · have ha' : (eA c).val.1 ≠ i := Ne.symm hia
          rw [ite_eq_right hia, ite_eq_right ha', map_zero, zero_mul]
      rw [hL, hR]; exact hr
    have hQ0 : Q = 0 := eulerian_scaled_commutant_eq_zero D hEul 𝕜 Q hQsupp hQcomm
    have hz0 : z = 0 := funext fun c => by
      have h := congrFun (congrFun hQ0 (eA c).val.1) (eA c).val.2
      simpa [Q, (eA c).property] using h
    exact sub_eq_zero.mp hz0
  obtain ⟨row, hrow_det⟩ := exists_det_ne_zero_submatrix_of_mulVec_inj (Mpoly.map ev) hMev_inj
  have hpoly_det : (Mpoly.submatrix row id).det ≠ 0 := fun h0 => by
    apply hrow_det
    rw [show (Mpoly.map ev).submatrix row id = ev.mapMatrix (Mpoly.submatrix row id) from rfl,
      ← RingHom.map_det, h0, map_zero]
  have hL_det : ((Mpoly.map φ).submatrix row id).det ≠ 0 := fun h0 => by
    apply hpoly_det
    apply IsFractionRing.injective R L
    rw [show (Mpoly.map φ).submatrix row id = φ.mapMatrix (Mpoly.submatrix row id) from rfl,
      ← RingHom.map_det] at h0; rw [h0, map_zero]
  let zP : Fin s → L := fun c => P (eA c).val.1 (eA c).val.2
  have hzP_ker : ((Mpoly.map φ).submatrix row id).mulVec zP = 0 := by
    ext r
    have hpair : ∀ (i j : Fin n),
        (BX * P) i j = ∑ c : Fin s, φ (if j = (eA c).val.2 then BXp i (eA c).val.1 else 0) * zP c ∧
        (P * BY) i j = ∑ c : Fin s, φ (if i = (eA c).val.1 then BYp (eA c).val.2 j else 0) * zP c := fun i j => by
      constructor
      · rw [Matrix.mul_apply, show (∑ a : Fin n, BX i a * P a j) =
            ∑ p : Fin n × Fin n, if p.2 = j then BX i p.1 * P p.1 p.2 else 0 by
          rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun a _ => by simp]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by
          have hfa : D.adj p.1 p.2 = false := Bool.eq_false_iff.mpr fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hPsupp p.1 p.2 hfa]]
        rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hjb : j = (eA c).val.2
        · have hBX : φ (BXp i (eA c).val.1) = BX i (eA c).val.1 := by
            dsimp only [BXp, BX, Matrix.of_apply]; split_ifs <;> simp
          rw [ite_eq_left hjb, ite_eq_left hjb.symm, hBX]
        · rw [ite_eq_right hjb, ite_eq_right (Ne.symm hjb), map_zero, zero_mul]
      · rw [Matrix.mul_apply, show (∑ b : Fin n, P i b * BY b j) =
            ∑ p : Fin n × Fin n, if p.1 = i then P p.1 p.2 * BY p.2 j else 0 by
          rw [Fintype.sum_prod_type]
          calc ∑ b : Fin n, P i b * BY b j
              = ∑ a : Fin n, if a = i then ∑ b : Fin n, P a b * BY b j else 0 := by simp
            _ = ∑ a : Fin n, ∑ b : Fin n, if a = i then P a b * BY b j else 0 :=
                  Finset.sum_congr rfl fun a _ => by split_ifs <;> simp]
        rw [← Finset.sum_subset (Finset.subset_univ A) fun p _ hp => by
          have hfa : D.adj p.1 p.2 = false := Bool.eq_false_iff.mpr fun h => hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hPsupp p.1 p.2 hfa]]
        rw [← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases hia : i = (eA c).val.1
        · have hBY : φ (BYp (eA c).val.2 j) = BY (eA c).val.2 j := by
            dsimp only [BYp, BY, Matrix.of_apply]; split_ifs <;> simp
          rw [ite_eq_left hia, ite_eq_left hia.symm, hBY]; dsimp only [zP]; ring
        · rw [ite_eq_right hia, ite_eq_right (Ne.symm hia), map_zero, zero_mul]
    have hL := (hpair (eIdx (row r)).1 (eIdx (row r)).2).1
    have hR := (hpair (eIdx (row r)).1 (eIdx (row r)).2).2
    have heq := congrFun (congrFun hcomm (eIdx (row r)).1) (eIdx (row r)).2
    have hsub : (∑ c : Fin s, φ (Mpoly (row r) c) * zP c) =
        (∑ c : Fin s, φ (if (eIdx (row r)).2 = (eA c).val.2 then BXp (eIdx (row r)).1 (eA c).val.1 else 0) * zP c) -
        (∑ c : Fin s, φ (if (eIdx (row r)).1 = (eA c).val.1 then BYp (eA c).val.2 (eIdx (row r)).2 else 0) * zP c) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by dsimp only [Mpoly, Matrix.of_apply]; rw [map_sub, sub_mul]
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.map_apply, id_eq,
      Pi.zero_apply, hsub, ← hL, ← hR, heq, sub_self]
  have hzP0 : zP = 0 := by
    have h1 := congrArg ((Mpoly.map φ).submatrix row id)⁻¹.mulVec hzP_ker
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hL_det),
      Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    exact h1
  ext i j
  by_cases hij : D.adj i j = true
  · have hm : (i, j) ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have := congrFun hzP0 (eA.symm ⟨(i, j), hm⟩)
    simpa [zP] using this
  · exact hPsupp i j (Bool.eq_false_iff.mpr hij)

/-- **`Astra #1 Corollary 5.1a` (100% ALL TT-Free Eulerian Digraphs, ALL Ranks, ALL Characteristics!):**
    Unconditionally upgrades `BHallAndDetuning.lean`'s `rank(B^2)=rank(B)` closure to EVERY
    finite TT-free Eulerian `OrientedDigraph n`! -/
theorem ttFree_eulerian_detuned_sylvester_injective {n : ℕ} (D : OrientedDigraph n)
    (hEul : D.IsEulerian) (htt : D.IsTTFree) (𝕜 : Type*) [Field 𝕜] :
    let K := FractionRing (MvPolynomial (Fin n × Fin n) 𝕜)
    let L := RatFunc K
    let B : Matrix (Fin n) (Fin n) L :=
      ((genericArcMat D 𝕜).map (algebraMap (MvPolynomial (Fin n × Fin n) 𝕜) K)).map (algebraMap K L)
    let t : L := RatFunc.X
    ∀ P Q : Matrix (Fin n) (Fin n) L,
      (∀ i j, D.adj i j = false → P i j = 0) →
      (∀ i j, D.adj i j = false → Q i j = 0) →
      P * (1 + t • B) + (1 + B) * Q = 0 → P = 0 ∧ Q = 0 := by
  intro K L B t P Q hP hQ hker
  have hBsupp : ∀ i j, D.adj i j = false → B i j = 0 := fun i j h => by
    simp [B, genericArcMat, h]
  obtain ⟨rfl, hcomm⟩ :=
    (ttFree_detuning_reduces_to_scaled_commutant D htt B P Q t hBsupp hP hQ).mp hker
  have hP0 := eulerian_scaled_commutant_eq_zero D hEul 𝕜 P hP hcomm
  exact ⟨hP0, by simp [hP0]⟩

/-- **`Astra #1 Corollary 5.1b` (Independent Generic Matrices, ALL TT-Free Eulerian Digraphs,
    ALL Ranks, ALL Characteristics!):** -/
theorem ttFree_eulerian_untied_sylvester_injective {n : ℕ} (D : OrientedDigraph n)
    (hEul : D.IsEulerian) (htt : D.IsTTFree) (𝕜 : Type*) [Field 𝕜] :
    let R := MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) 𝕜
    let L := FractionRing R
    let φ : R →+* L := algebraMap R L
    let BX : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
      if D.adj i j = true then φ (MvPolynomial.X (Sum.inl (i, j))) else 0
    let BY : Matrix (Fin n) (Fin n) L := Matrix.of fun i j =>
      if D.adj i j = true then φ (MvPolynomial.X (Sum.inr (i, j))) else 0
    ∀ P Q : Matrix (Fin n) (Fin n) L,
      (∀ i j, D.adj i j = false → P i j = 0) →
      (∀ i j, D.adj i j = false → Q i j = 0) →
      P * (1 + BY) + (1 + BX) * Q = 0 → P = 0 ∧ Q = 0 := by
  intro R L φ BX BY P Q hP hQ hker
  have hprod_zero_on_arc : ∀ (M N : Matrix (Fin n) (Fin n) L),
      (∀ i j, D.adj i j = false → M i j = 0) →
      (∀ i j, D.adj i j = false → N i j = 0) →
      ∀ i j, D.adj i j = true → (M * N) i j = 0 := fun M N hM hN i j hij => by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : D.adj i k = true
    · have hkj : D.adj k j = false := by
        by_contra hnot
        have hf := htt i k j hik (Bool.eq_true_of_not_eq_false hnot); rw [hij] at hf; cases hf
      rw [hN k j hkj, mul_zero]
    · rw [hM i k (Bool.eq_false_iff.mpr hik), zero_mul]
  have hBXsupp : ∀ i j, D.adj i j = false → BX i j = 0 := fun i j h => by simp [BX, h]
  have hBYsupp : ∀ i j, D.adj i j = false → BY i j = 0 := fun i j h => by simp [BY, h]
  have hPQ : P + Q = 0 := Matrix.ext fun i j => by
    by_cases hij : D.adj i j = true
    · have h := congrFun (congrFun hker i) j
      rw [mul_add, mul_one, add_mul, one_mul, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
        hprod_zero_on_arc P BY hP hBYsupp i j hij,
        hprod_zero_on_arc BX Q hBXsupp hQ i j hij] at h
      simpa [add_zero, zero_add] using h
    · have hf := Bool.eq_false_iff.mpr hij; simp [hP i j hf, hQ i j hf]
  have hQeq : Q = -P := eq_neg_of_add_eq_zero_right hPQ
  rw [hQeq, mul_add, mul_one, add_mul, one_mul, mul_neg] at hker
  have hcomm : BX * P = P * BY := eq_of_sub_eq_zero (by
    have heq : P * BY - BX * P = P + P * BY + (-P + -(BX * P)) := by abel
    rw [heq]; exact hker) |>.symm
  have hP0 := eulerian_independent_commutant_eq_zero D hEul 𝕜 P hP hcomm
  exact ⟨hP0, by simp [hQeq, hP0]⟩

end DATG.Capstone

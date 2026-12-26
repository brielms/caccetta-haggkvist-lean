/-
  LeanCH/DATG/AnalyticAllQShatterAndOddTwin3.lean
  Stage `§5.31` Modular Leaf Module #3 (Module 54) — Complete Zero-Gap Analytic
  All-`q` Host Tower Shatter (`∀ q ≥ 2`: `β(G_k(q)) = β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)`),
  Zero Single-Cycle Mod-`(2q+1)` Obstruction, AND Odd-`q` `UNIF-TWIN-3` / `UNIF-4-on-QF3`
  All-`δ⁺` Unrestricted `LiteralCH3` Closures (`V83` / Wave 15 Slot 6):

  - **Part 1 — Complete Analytic All-`q` Host Tower Shatter (`V83` Part A1 & A2.1(1)):**
    `shatterRev`, `hostTower_exact_beta_le_2q_sub_one_analytic` (8-line uniform `R^{2q-1}`-orbit
    dual + full hereditary `digraphBeta (activeHostTower q k).2 = 2 / (2q + 1)` for all `q ≥ 2`,
    `0 ≤ k ≤ 2q - 1`), `shatterW`, `shatterH`, `shatterHStar`,
    `hostTower_levelQ_intervals_baseIso_and_functorialLift` (Lemma A1.2: exact `(k+1)p`
    interval vertices for `0 ≤ k ≤ q`, base isomorphism `h_q : W_q ≃ G_{q-1}(q)`, & 4-line
    functorial lift `h_{k+1}`), `hostTower_master_7clause_induction` (Thm A1.3: 7-clause
    induction `(P1),(P2),(HS),(P3),(Tri),(Exit),(Inter & DAG)` via prefix/suffix shaving),
    `hostTower_depth2q_singleOrbit_shatter_allQ` (Thm A1.4: complete all-`q` single-orbit
    shatter `G_{2q}(q) \ O_{2q}^* = W_{2q} → M_{2q} → rev(W_{2q})` proving
    `digraphBeta = 2 / (2q + 1)` FOR EVERY `q ≥ 2`!), and
    `qfree_singleCycle_zero_mod2q1_obstruction` (Thm A2.1(1)).
  - **Part 2 — Odd-`q` `UNIF-TWIN-3` & `UNIF-4-on-QF3` All-`δ⁺` Unrestricted `LiteralCH3`
      Closures (`V83` Part B, Thms B1–B4 & Row-CS Wall Separation):**
    `unifPlus3_and_unif4OnQF3_implies_literalCH3`,
    `unifPlus3_disjointness_law_ttFree_and_variance` (Thm B1: 6-line universal disjointness
    law, sharp Mantel-variance `n ≥ 4d + Var(d⁻)/d` on TT-free, & `Var(d⁻) ≥ d(d-1)/2`),
    `qfree3_sharp_codegree_and_twoPath_laws` (Thm B2: `λ_out`, `λ_in`, `λ_2`, & joint),
    `unif4OnQF3_Q4_variance_law` (Thm B3: 5-line `Q_4`/Variance/TT law closing ALL `QFree(4)`
    `n ≥ 3d + 2` & bounded-`Q_4` `QFree(3)`),
    `unifTwin3_arbitraryCyclicZ_hub_closures` (Thm B4: exact out-twin/in-twin/`b_j(w)` hub
    identities closing ALL regular & irregular hubs down to `d = 3r_j + 1`), and
    `rowCS_wall_separation_C3d1` (Sec B3: exact `RowCS_3 < 1` vs `RowCS_4 = 1` separation).

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.DoublyRegMengerAndCutFlux
import LeanCH.DATG.TwinCompletedBHGAndRegularHubs

open scoped BigOperators Matrix Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.31I. Part 1 (`V83` Part A1 & A2.1(1)) — Complete Analytic All-`q` Host
            Tower Shatter (`β(G_{2q-1}(q)) = β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)`)
    ========================================================================== -/

/-! ### Helper Infrastructure: Cyclic Shifts, Active-Host Primitives, & Transparent `shatterRev` -/

private def zShift (p : ℕ) (hp : 0 < p) (a : Fin p) (d : ℤ) : Fin p :=
  ⟨(((a.val : ℤ) + d) % (p : ℤ)).toNat, by
    have hnn : 0 ≤ ((a.val : ℤ) + d) % (p : ℤ) := Int.emod_nonneg _ (by omega)
    have hlt : ((a.val : ℤ) + d) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private lemma zShift_val (p : ℕ) (hp : 0 < p) (a : Fin p) (d : ℤ) :
    ((zShift p hp a d).val : ℤ) = ((a.val : ℤ) + d) % (p : ℤ) := by
  dsimp only [zShift]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

private lemma zShift_zero (p : ℕ) (hp : 0 < p) (a : Fin p) : zShift p hp a 0 = a := by
  apply Fin.ext
  have hv := zShift_val p hp a 0
  rw [add_zero, Int.emod_eq_of_lt (by omega) (by exact_mod_cast a.isLt)] at hv
  exact_mod_cast hv

private lemma zShift_add (p : ℕ) (hp : 0 < p) (a : Fin p) (d₁ d₂ : ℤ) :
    zShift p hp (zShift p hp a d₁) d₂ = zShift p hp a (d₁ + d₂) := by
  apply Fin.ext
  have h1 := zShift_val p hp (zShift p hp a d₁) d₂
  have h2 := zShift_val p hp a d₁
  have h3 := zShift_val p hp a (d₁ + d₂)
  rw [h2, Int.add_emod, Int.emod_emod, ← Int.add_emod, add_assoc] at h1
  exact_mod_cast (h1.trans h3.symm)

private lemma zShift_nat (p : ℕ) (hp : 0 < p) (a : Fin p) (t : ℕ) :
    (zShift p hp a (t : ℤ)).val = (a.val + t) % p := by
  have hv := zShift_val p hp a (t : ℤ)
  have hmod : ((a.val : ℤ) + (t : ℤ)) % (p : ℤ) = (((a.val + t) % p : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hmod] at hv; exact_mod_cast hv

private lemma zShift_eq_iff (p : ℕ) (hp : 0 < p) (a : Fin p) (d₁ d₂ : ℤ) :
    zShift p hp a d₁ = zShift p hp a d₂ ↔ d₁ % (p : ℤ) = d₂ % (p : ℤ) := by
  constructor
  · intro h
    have hv := congrArg (fun x : Fin p => (x.val : ℤ)) h
    rw [zShift_val, zShift_val] at hv
    have hsub : (((a.val : ℤ) + d₁) - (a.val : ℤ)) % (p : ℤ) = (((a.val : ℤ) + d₂) - (a.val : ℤ)) % (p : ℤ) := by
      rw [Int.sub_emod, hv, ← Int.sub_emod]
    simpa using hsub
  · intro h
    apply Fin.ext
    have h1 := zShift_val p hp a d₁
    have h2 := zShift_val p hp a d₂
    have heq : ((a.val : ℤ) + d₁) % (p : ℤ) = ((a.val : ℤ) + d₂) % (p : ℤ) := by
      rw [Int.add_emod, h, ← Int.add_emod]
    exact_mod_cast (h1.trans (heq.trans h2.symm))

private lemma zShift_mod_zero (p : ℕ) (hp : 0 < p) (a : Fin p) (k : ℤ) :
    zShift p hp a (k * (p : ℤ)) = a := by
  conv_rhs => rw [← zShift_zero p hp a]
  rw [zShift_eq_iff]; simp [Int.mul_emod_left]

private lemma zShift_sub_cancel (p : ℕ) (hp : 0 < p) (a b : Fin p) :
    zShift p hp a ((b.val : ℤ) - (a.val : ℤ)) = b := by
  apply Fin.ext
  have hv := zShift_val p hp a ((b.val : ℤ) - (a.val : ℤ))
  rw [show (a.val : ℤ) + ((b.val : ℤ) - (a.val : ℤ)) = (b.val : ℤ) by ring,
    Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)] at hv
  exact_mod_cast hv

/-- Cyclic interval `[a, a + s - 1]` of length `s` in `Fin (2 * q + 1)`. -/
noncomputable def cycInt (q : ℕ) (a : Fin (2 * q + 1)) (s : ℕ) : Finset (Fin (2 * q + 1)) :=
  (Finset.range s).image fun t : ℕ => zShift (2 * q + 1) (by omega) a (t : ℤ)

private lemma mem_cycInt_iff (q : ℕ) (a x : Fin (2 * q + 1)) (s : ℕ) :
    x ∈ cycInt q a s ↔ ∃ t < s, x = zShift (2 * q + 1) (by omega) a (t : ℤ) := by
  simp only [cycInt, Finset.mem_image, Finset.mem_range, eq_comm]

private lemma cycInt_card (q : ℕ) (a : Fin (2 * q + 1)) {s : ℕ} (hs : s ≤ 2 * q + 1) :
    (cycInt q a s).card = s := by
  unfold cycInt
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ heq
  simp only [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have hm := (zShift_eq_iff (2 * q + 1) (by omega) a (t₁ : ℤ) (t₂ : ℤ)).mp heq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
  exact_mod_cast hm

private lemma cycInt_subset_iff (q : ℕ) (a a' : Fin (2 * q + 1)) {s s' : ℕ}
    (hs1 : 1 ≤ s) (hs' : s' ≤ 2 * q) :
    cycInt q a s ⊆ cycInt q a' s' ↔
      ∃ d : ℕ, d + s ≤ s' ∧ a = zShift (2 * q + 1) (by omega) a' (d : ℤ) := by
  constructor
  · intro hsub
    have ha_mem : a ∈ cycInt q a' s' := hsub ((mem_cycInt_iff q a a s).mpr ⟨0, by omega, (zShift_zero _ _ a).symm⟩)
    obtain ⟨d, hd, hda⟩ := (mem_cycInt_iff q a' a s').mp ha_mem
    refine ⟨d, ?_, hda⟩
    by_contra hgt; push Not at hgt
    have hstep : s' - d < s := by omega
    let x := zShift (2 * q + 1) (by omega) a ((s' - d : ℕ) : ℤ)
    have hx_in : x ∈ cycInt q a' s' := hsub ((mem_cycInt_iff q a x s).mpr ⟨s' - d, hstep, rfl⟩)
    obtain ⟨t, ht, hxt⟩ := (mem_cycInt_iff q a' x s').mp hx_in
    have heq : zShift (2 * q + 1) (by omega) a' ((d : ℤ) + ((s' - d : ℕ) : ℤ)) =
        zShift (2 * q + 1) (by omega) a' (t : ℤ) := by
      rw [← zShift_add, ← hda]; exact hxt
    have hm := (zShift_eq_iff (2 * q + 1) (by omega) a' _ _).mp heq
    have hds : (d : ℤ) + ((s' - d : ℕ) : ℤ) = (s' : ℤ) := by omega
    rw [hds, Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
    omega
  · rintro ⟨d, hds, rfl⟩ x hx
    obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q _ x s).mp hx
    rw [mem_cycInt_iff]
    exact ⟨d + t, by omega, by rw [zShift_add]; push_cast; rfl⟩

private lemma g0PowAdj_iff_zShift (q m : ℕ) (x y : Fin (2 * q + 1)) :
    g0PowAdj q m x y ↔ ∃ t : ℕ, m ≤ t ∧ t ≤ 2 * m ∧ y = zShift (2 * q + 1) (by omega) x (t : ℤ) := by
  unfold g0PowAdj
  refine exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro h; apply Fin.ext; rw [zShift_nat]; exact h.symm
  · intro h; rw [h, zShift_nat]

private lemma g0Circ_adj_iff_zShift {q : ℕ} (hq : 2 ≤ q) (x y : Fin (2 * q + 1)) :
    (g0Circ q).adj x y = true ↔
      y = zShift (2 * q + 1) (by omega) x 1 ∨ y = zShift (2 * q + 1) (by omega) x 2 := by
  simp only [g0Circ, decide_eq_true_eq]
  have hx := x.isLt; have hy := y.isLt
  constructor
  · rintro (h1 | ⟨h2, _⟩)
    · left; apply Fin.ext; rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, zShift_nat]
      have hsum : (x.val + ((y.val + (2 * q + 1) - x.val) % (2 * q + 1))) % (2 * q + 1) = y.val := by
        rw [Nat.add_mod_mod, show x.val + (y.val + (2 * q + 1) - x.val) = y.val + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [h1] at hsum; exact hsum.symm
    · right; apply Fin.ext; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zShift_nat]
      have hsum : (x.val + ((y.val + (2 * q + 1) - x.val) % (2 * q + 1))) % (2 * q + 1) = y.val := by
        rw [Nat.add_mod_mod, show x.val + (y.val + (2 * q + 1) - x.val) = y.val + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hy]
      rw [h2] at hsum; exact hsum.symm
  · rintro (rfl | rfl)
    · left; rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, zShift_nat]
      have h1 : ((x.val + 1) % (2 * q + 1) + (2 * q + 1) - x.val) % (2 * q + 1) = 1 := by
        by_cases hlt : x.val + 1 < 2 * q + 1
        · rw [Nat.mod_eq_of_lt hlt, show x.val + 1 + (2 * q + 1) - x.val = 1 + (2 * q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · have hx1 : x.val + 1 = 2 * q + 1 := by omega
          rw [hx1, Nat.mod_self, zero_add, show 2 * q + 1 - x.val = 1 by omega, Nat.mod_eq_of_lt (by omega)]
      exact h1
    · right; refine ⟨?_, hq⟩; rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zShift_nat]
      by_cases hlt : x.val + 2 < 2 * q + 1
      · rw [Nat.mod_eq_of_lt hlt, show x.val + 2 + (2 * q + 1) - x.val = 2 + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (x.val + 2) % (2 * q + 1) = x.val + 2 - (2 * q + 1) := by
          have hq1 : x.val + 2 = (x.val + 2 - (2 * q + 1)) + (2 * q + 1) := by omega
          conv_lhs => rw [hq1, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hmod, show x.val + 2 - (2 * q + 1) + (2 * q + 1) - x.val = 2 by omega, Nat.mod_eq_of_lt (by omega)]

-- Active-host local accessors (re-proving the 2-line private helpers from Module 49).
private lemma actL_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeLeft G (activeMk G p) = p.1.1 := by simp [activeLeft, activeMk]

private lemma actR_mk {n : ℕ} (G : OrientedDigraph n) (p : ActivePairType G) :
    activeRight G (activeMk G p) = p.1.2 := by simp [activeRight, activeMk]

private lemma act_adj_iff {n : ℕ} (G : OrientedDigraph n) (i j : Fin (activeCard G)) :
    (activeBicliqueHost G).adj i j = true ↔ (activeRight G i ∩ activeLeft G j).Nonempty := by
  unfold activeBicliqueHost activeLeft activeRight; exact decide_eq_true_iff

private lemma act_isMax {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    IsMaxCompletePair G (activeLeft G i, activeRight G i) :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.1

private lemma actR_eq_outCommon {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    activeRight G i = outCommon G (activeLeft G i) := (act_isMax G i).1

private lemma actL_eq_inCommon {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    activeLeft G i = inCommon G (activeRight G i) := (act_isMax G i).2

private lemma actL_ne {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeLeft G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.1

private lemma actR_ne {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G)) :
    (activeRight G i).Nonempty :=
  ((Fintype.equivFin (ActivePairType G)).symm i).2.2.2

private lemma act_complete {n : ℕ} (G : OrientedDigraph n) (i : Fin (activeCard G))
    {t u : Fin n} (ht : t ∈ activeLeft G i) (hu : u ∈ activeRight G i) : G.adj t u = true :=
  mem_outCommon.mp (actR_eq_outCommon G i ▸ hu) t ht

private lemma act_ext_left {n : ℕ} (G : OrientedDigraph n) {x y : Fin (activeCard G)}
    (hL : activeLeft G x = activeLeft G y) : x = y := by
  have hR : activeRight G x = activeRight G y := by
    rw [actR_eq_outCommon G x, actR_eq_outCommon G y, hL]
  apply (Fintype.equivFin (ActivePairType G)).symm.injective
  exact Subtype.ext (Prod.ext hL hR)

private lemma act_ext_right {n : ℕ} (G : OrientedDigraph n) {x y : Fin (activeCard G)}
    (hR : activeRight G x = activeRight G y) : x = y := by
  have hL : activeLeft G x = activeLeft G y := by
    rw [actL_eq_inCommon G x, actL_eq_inCommon G y, hR]
  exact act_ext_left G hL

private lemma actPol_iff_right {n : ℕ} (G : OrientedDigraph n) (x y : Fin (activeCard G)) :
    activePolarityLe G x y ↔ activeRight G y ⊆ activeRight G x := by
  unfold activePolarityLe
  constructor
  · intro hsub b hb
    rw [actR_eq_outCommon G x, mem_outCommon]
    exact fun a ha => act_complete G y (hsub ha) hb
  · intro hsub a ha
    rw [actL_eq_inCommon G y, mem_inCommon]
    exact fun b hb => act_complete G x ha (hsub hb)

private lemma actPol_antisymm {n : ℕ} (G : OrientedDigraph n) {x y : Fin (activeCard G)}
    (h1 : activePolarityLe G x y) (h2 : activePolarityLe G y x) : x = y :=
  act_ext_left G (Finset.Subset.antisymm h1 h2)

private lemma actPol_mono_adj_left {n : ℕ} (G : OrientedDigraph n) {x y z : Fin (activeCard G)}
    (hle : activePolarityLe G x y) (hyz : (activeBicliqueHost G).adj y z = true) :
    (activeBicliqueHost G).adj x z = true := by
  rw [act_adj_iff] at hyz ⊢
  obtain ⟨w, hw⟩ := hyz
  exact ⟨w, Finset.mem_inter.mpr ⟨(actPol_iff_right G x y).mp hle (Finset.mem_inter.mp hw).1,
    (Finset.mem_inter.mp hw).2⟩⟩

private lemma actPol_mono_adj_right {n : ℕ} (G : OrientedDigraph n) {x y z : Fin (activeCard G)}
    (hxy : (activeBicliqueHost G).adj x y = true) (hle : activePolarityLe G y z) :
    (activeBicliqueHost G).adj x z = true := by
  rw [act_adj_iff] at hxy ⊢
  obtain ⟨w, hw⟩ := hxy
  exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hle (Finset.mem_inter.mp hw).2⟩⟩

/-- Left Galois polarity map `ℓ(x) = (inCommon(O(x)), O(x))` on `R_act(G)`. -/
noncomputable def polarL {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (x : Fin n) : Fin (activeCard G) :=
  let U := G.outNbrs x
  let T := inCommon G U
  have hneU : U.Nonempty := let ⟨u, hu⟩ := hP.1 x; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hxT : x ∈ T := mem_inCommon.mpr fun u hu => (Finset.mem_filter.mp hu).2
  have hUeq : U = outCommon G T := by
    ext u; rw [mem_outCommon]
    exact ⟨fun hu t ht => mem_inCommon.mp ht u hu, fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu x hxT⟩⟩
  activeMk G ⟨(T, U), ⟨hUeq, rfl⟩, ⟨x, hxT⟩, hneU⟩

/-- Right Galois polarity map `r(x) = (I(x), outCommon(I(x)))` on `R_act(G)`. -/
noncomputable def polarR {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (x : Fin n) : Fin (activeCard G) :=
  let T := G.inNbrs x
  let U := outCommon G T
  have hneT : T.Nonempty := let ⟨u, hu⟩ := hP.2.1 x; ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hxU : x ∈ U := mem_outCommon.mpr fun t ht => (Finset.mem_filter.mp ht).2
  have hTeq : T = inCommon G U := by
    ext t; rw [mem_inCommon]
    exact ⟨fun ht u hu => mem_outCommon.mp hu t ht, fun ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht x hxU⟩⟩
  activeMk G ⟨(T, U), ⟨rfl, hTeq⟩, hneT, ⟨x, hxU⟩⟩

private lemma polarL_right {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) (x : Fin n) :
    activeRight G (polarL G hP x) = G.outNbrs x := by simp [polarL, actR_mk]

private lemma polarL_left {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) (x : Fin n) :
    activeLeft G (polarL G hP x) = inCommon G (G.outNbrs x) := by simp [polarL, actL_mk]

private lemma polarR_left {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) (x : Fin n) :
    activeLeft G (polarR G hP x) = G.inNbrs x := by simp [polarR, actL_mk]

private lemma polarR_right {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) (x : Fin n) :
    activeRight G (polarR G hP x) = outCommon G (G.inNbrs x) := by simp [polarR, actR_mk]

private noncomputable def polarL_hom {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) :
    DigraphHom G (activeBicliqueHost G) where
  map := polarL G hP
  map_adj := fun x y hxy => by
    rw [act_adj_iff, polarL_right, polarL_left]
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩,
      mem_inCommon.mpr fun u hu => (Finset.mem_filter.mp hu).2⟩⟩

private noncomputable def polarR_hom {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G) :
    DigraphHom G (activeBicliqueHost G) where
  map := polarR G hP
  map_adj := fun x y hxy => by
    rw [act_adj_iff, polarR_right, polarR_left]
    exact ⟨x, Finset.mem_inter.mpr ⟨mem_outCommon.mpr fun t ht => (Finset.mem_filter.mp ht).2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩⟩

private lemma polarL_left_eq_downset {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (x : Fin (activeCard G)) :
    activeLeft (activeBicliqueHost G) (polarL (activeBicliqueHost G) (activeBicliqueHost_galois_polarity_rigidity G hP).1 x) =
      Finset.univ.filter fun u => activePolarityLe G u x := by
  rw [polarL_left]; ext u
  simp only [mem_inCommon, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := ((activeBicliqueHost_galois_polarity_rigidity G hP).2.1 u x).2
  constructor
  · intro hall
    apply h1.mp; intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v hv⟩
  · intro hle v hv
    exact (Finset.mem_filter.mp (h1.mpr hle hv)).2

private lemma polarR_right_eq_upset {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (x : Fin (activeCard G)) :
    activeRight (activeBicliqueHost G) (polarR (activeBicliqueHost G) (activeBicliqueHost_galois_polarity_rigidity G hP).1 x) =
      Finset.univ.filter fun u => activePolarityLe G x u := by
  rw [polarR_right]; ext u
  simp only [mem_outCommon, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := ((activeBicliqueHost_galois_polarity_rigidity G hP).2.1 x u).1
  constructor
  · intro hall
    apply h1.mp; intro v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v hv⟩
  · intro hle v hv
    exact (Finset.mem_filter.mp (h1.mpr hle hv)).2

private lemma activeLeft_isDownset {n : ℕ} (G : OrientedDigraph n)
    (w : Fin (activeCard (activeBicliqueHost G))) {u v : Fin (activeCard G)}
    (hv : v ∈ activeLeft (activeBicliqueHost G) w) (hle : activePolarityLe G u v) :
    u ∈ activeLeft (activeBicliqueHost G) w := by
  rw [actL_eq_inCommon (activeBicliqueHost G) w, mem_inCommon]
  intro y hy; exact actPol_mono_adj_left G hle (act_complete (activeBicliqueHost G) w hv hy)

private lemma activeRight_isUpset {n : ℕ} (G : OrientedDigraph n)
    (w : Fin (activeCard (activeBicliqueHost G))) {u v : Fin (activeCard G)}
    (hu : u ∈ activeRight (activeBicliqueHost G) w) (hle : activePolarityLe G u v) :
    v ∈ activeRight (activeBicliqueHost G) w := by
  rw [actR_eq_outCommon (activeBicliqueHost G) w, mem_outCommon]
  intro x hx; exact actPol_mono_adj_right G (act_complete (activeBicliqueHost G) w hx hu) hle

private lemma polarR_le_iff_mem_right {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (w : Fin (activeCard (activeBicliqueHost G))) (x : Fin (activeCard G)) :
    activePolarityLe (activeBicliqueHost G) w
      (polarR (activeBicliqueHost G) (activeBicliqueHost_galois_polarity_rigidity G hP).1 x) ↔
      x ∈ activeRight (activeBicliqueHost G) w := by
  rw [actPol_iff_right, polarR_right_eq_upset G hP]
  constructor
  · intro hsub; exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl⟩)
  · intro hx u hu; exact activeRight_isUpset G w hx (Finset.mem_filter.mp hu).2

private lemma polarL_le_iff_mem_left {n : ℕ} (G : OrientedDigraph n) (hP : HasGaloisPolarityRigidity G)
    (w : Fin (activeCard (activeBicliqueHost G))) (x : Fin (activeCard G)) :
    activePolarityLe (activeBicliqueHost G)
      (polarL (activeBicliqueHost G) (activeBicliqueHost_galois_polarity_rigidity G hP).1 x) w ↔
      x ∈ activeLeft (activeBicliqueHost G) w := by
  unfold activePolarityLe
  rw [polarL_left_eq_downset G hP]
  constructor
  · intro hsub; exact hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.rfl⟩)
  · intro hx u hu; exact activeLeft_isDownset G w hx (Finset.mem_filter.mp hu).2

/-- Transparent canonical dihedral anti-automorphism involution `shatterRev q k` on `G_k(q)`. -/
def shatterRev0 (q : ℕ) (x : Fin (2 * q + 1)) : Fin (2 * q + 1) :=
  ⟨(2 * q + 1 - x.val) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩

private lemma shatterRev0_val (q : ℕ) (x : Fin (2 * q + 1)) :
    ((shatterRev0 q x).val : ℤ) = (-(x.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) := by
  dsimp only [shatterRev0]
  have hx := x.isLt
  by_cases h0 : x.val = 0
  · simp [h0]
  · rw [Nat.mod_eq_of_lt (by omega)]
    have h1 : (-(x.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) = ((2 * q + 1 - x.val : ℕ) : ℤ) := by
      have : -(x.val : ℤ) = ((2 * q + 1 - x.val : ℕ) : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by omega
      rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    exact h1.symm

private lemma shatterRev0_zShift (q : ℕ) (a : Fin (2 * q + 1)) (d : ℤ) :
    shatterRev0 q (zShift (2 * q + 1) (by omega) a d) =
      zShift (2 * q + 1) (by omega) (shatterRev0 q a) (-d) := by
  apply Fin.ext
  have h1 := shatterRev0_val q (zShift (2 * q + 1) (by omega) a d)
  have h2 := zShift_val (2 * q + 1) (by omega) a d
  have h3 := zShift_val (2 * q + 1) (by omega) (shatterRev0 q a) (-d)
  have h4 := shatterRev0_val q a
  have hl : (-(zShift (2 * q + 1) (by omega) a d).val : ℤ) % ((2 * q + 1 : ℕ) : ℤ) =
      (-((a.val : ℤ) + d)) % ((2 * q + 1 : ℕ) : ℤ) := by
    rw [h2]
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    have hdiv := Int.emod_add_mul_ediv ((a.val : ℤ) + d) ((2 * q + 1 : ℕ) : ℤ)
    have : -(((a.val : ℤ) + d) % ((2 * q + 1 : ℕ) : ℤ)) - -((a.val : ℤ) + d) =
        ((a.val : ℤ) + d) / ((2 * q + 1 : ℕ) : ℤ) * ((2 * q + 1 : ℕ) : ℤ) := by linarith
    rw [this, Int.mul_emod_left]
  have hr : ((shatterRev0 q a).val + (-d) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) =
      (-((a.val : ℤ) + d)) % ((2 * q + 1 : ℕ) : ℤ) := by
    rw [h4, Int.add_emod, Int.emod_emod, ← Int.add_emod]
    congr 1; ring
  exact_mod_cast (h1.trans (hl.trans (hr.symm.trans h3.symm)))

private lemma shatterRev0_isAnti (q : ℕ) : IsAntiAutoInv (g0Circ q) (shatterRev0 q) := by
  constructor
  · intro x; apply Fin.ext
    have h1 := shatterRev0_val q (shatterRev0 q x)
    have h2 := shatterRev0_val q x
    rw [h2] at h1
    have hneg : (-((-(x.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ))) % ((2 * q + 1 : ℕ) : ℤ) = (x.val : ℤ) := by
      have hx := x.isLt; by_cases h0 : x.val = 0
      · simp [h0]
      · have he : (-(x.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) = ((2 * q + 1 : ℕ) : ℤ) - (x.val : ℤ) := by
          have : -(x.val : ℤ) = (((2 * q + 1 : ℕ) : ℤ) - (x.val : ℤ)) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by ring
          rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [he, show -(((2 * q + 1 : ℕ) : ℤ) - (x.val : ℤ)) = (x.val : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) by ring,
          Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hx)]
    exact_mod_cast (h1.trans hneg)
  · intro x y
    have hdiff : ((shatterRev0 q x).val + (2 * q + 1) - (shatterRev0 q y).val) % (2 * q + 1) =
        (y.val + (2 * q + 1) - x.val) % (2 * q + 1) := by
      have h1 := shatterRev0_val q x; have h2 := shatterRev0_val q y
      have hZ : (((shatterRev0 q x).val + (2 * q + 1) - (shatterRev0 q y).val : ℕ) : ℤ) % ((2 * q + 1 : ℕ) : ℤ) =
          (((y.val + (2 * q + 1) - x.val : ℕ) : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) := by
        have hx := x.isLt; have hy := y.isLt
        have hrx := (shatterRev0 q x).isLt; have hry := (shatterRev0 q y).isLt
        set pZ : ℤ := ((2 * q + 1 : ℕ) : ℤ)
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_add, h1, h2]
        change ((-(x.val : ℤ) % pZ + pZ) - (-(y.val : ℤ)) % pZ) % pZ = ((y.val : ℤ) + pZ - (x.val : ℤ)) % pZ
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have hdx := Int.emod_add_mul_ediv (-(x.val : ℤ)) pZ
        have hdy := Int.emod_add_mul_ediv (-(y.val : ℤ)) pZ
        have hcomb : (-(x.val : ℤ) % pZ + pZ - -(y.val : ℤ) % pZ) - ((y.val : ℤ) + pZ - (x.val : ℤ)) =
            ((-(y.val : ℤ)) / pZ - (-(x.val : ℤ)) / pZ) * pZ := by linarith
        rw [hcomb, Int.mul_emod_left]
      exact_mod_cast hZ
    simp only [g0Circ, hdiff]

private lemma liftAnti_aux {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (p : ActivePairType G) :
    IsMaxCompletePair G (p.1.2.image rev, p.1.1.image rev) ∧
    (p.1.2.image rev).Nonempty ∧ (p.1.1.image rev).Nonempty := by
  refine ⟨⟨?_, ?_⟩, p.2.2.2.image _, p.2.2.1.image _⟩
  · ext y; rw [Finset.mem_image, mem_outCommon]
    constructor
    · rintro ⟨t, ht, rfl⟩ x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
      rw [hrev.2]; exact mem_outCommon.mp (p.2.1.1 ▸ hw) t ht
    · intro hy; refine ⟨rev y, ?_, hrev.1 y⟩; rw [p.2.1.2, mem_inCommon]; intro w hw
      have h := hy (rev w) (Finset.mem_image_of_mem _ hw); rwa [← hrev.1 y, hrev.2] at h
  · ext x; rw [Finset.mem_image, mem_inCommon]
    constructor
    · rintro ⟨w, hw, rfl⟩ y hy; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      rw [hrev.2]; exact mem_inCommon.mp (p.2.1.2 ▸ ht) w hw
    · intro hx; refine ⟨rev x, ?_, hrev.1 x⟩; rw [p.2.1.1, mem_outCommon]; intro t ht
      have h := hx (rev t) (Finset.mem_image_of_mem _ ht); rwa [← hrev.1 x, hrev.2] at h

private noncomputable def liftAnti {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (w : Fin (activeCard G)) : Fin (activeCard G) :=
  let eG := Fintype.equivFin (ActivePairType G)
  activeMk G ⟨((eG.symm w).1.2.image rev, (eG.symm w).1.1.image rev), liftAnti_aux G rev hrev (eG.symm w)⟩

private lemma liftAnti_lr {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) (w : Fin (activeCard G)) :
    activeLeft G (liftAnti G rev hrev w) = (activeRight G w).image rev ∧
    activeRight G (liftAnti G rev hrev w) = (activeLeft G w).image rev :=
  ⟨actL_mk G _, actR_mk G _⟩

private lemma liftAnti_isAnti {n : ℕ} (G : OrientedDigraph n) (rev : Fin n → Fin n)
    (hrev : IsAntiAutoInv G rev) : IsAntiAutoInv (activeBicliqueHost G) (liftAnti G rev hrev) := by
  constructor
  · intro w; apply act_ext_left G
    rw [(liftAnti_lr G rev hrev _).1, (liftAnti_lr G rev hrev _).2]
    ext x; simp only [Finset.mem_image]
    exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, h⟩ => by rw [hrev.1] at h; exact h ▸ ha,
      fun hx => ⟨rev x, ⟨x, hx, rfl⟩, hrev.1 x⟩⟩
  · intro u v; apply Bool.eq_iff_iff.mpr
    rw [act_adj_iff, act_adj_iff, (liftAnti_lr G rev hrev v).2, (liftAnti_lr G rev hrev u).1]
    constructor
    · rintro ⟨x, hx⟩; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h2
      have hab : b = a := by have := congrArg rev hba; rwa [hrev.1, hrev.1] at this
      exact ⟨a, Finset.mem_inter.mpr ⟨hab ▸ hb, ha⟩⟩
    · rintro ⟨a, ha⟩; obtain ⟨h1, h2⟩ := Finset.mem_inter.mp ha
      exact ⟨rev a, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ h2, Finset.mem_image_of_mem _ h1⟩⟩

/-- Canonical transparent anti-automorphism involution `shatterRev q k` on `G_k(q)`. -/
noncomputable def shatterRevAux (q : ℕ) : ∀ k : ℕ,
    { f : Fin (activeHostTower q k).1 → Fin (activeHostTower q k).1 //
      IsAntiAutoInv (activeHostTower q k).2 f }
  | 0 => ⟨shatterRev0 q, shatterRev0_isAnti q⟩
  | k + 1 =>
      let prev := shatterRevAux q k
      ⟨liftAnti (activeHostTower q k).2 prev.1 prev.2, liftAnti_isAnti _ prev.1 prev.2⟩

noncomputable def shatterRev (q k : ℕ) :
    Fin (activeHostTower q k).1 → Fin (activeHostTower q k).1 :=
  (shatterRevAux q k).1

private lemma shatterRev_isAnti (q k : ℕ) :
    IsAntiAutoInv (activeHostTower q k).2 (shatterRev q k) :=
  (shatterRevAux q k).2

private lemma shatterRev_lr (q k : ℕ) (w : Fin (activeHostTower q (k + 1)).1) :
    activeLeft (activeHostTower q k).2 (shatterRev q (k + 1) w) =
      (activeRight (activeHostTower q k).2 w).image (shatterRev q k) ∧
    activeRight (activeHostTower q k).2 (shatterRev q (k + 1) w) =
      (activeLeft (activeHostTower q k).2 w).image (shatterRev q k) :=
  liftAnti_lr (activeHostTower q k).2 (shatterRev q k) (shatterRev_isAnti q k) w

private lemma hostAdj_succ_iff (q k : ℕ) (u v : Fin (activeHostTower q (k + 1)).1) :
    (activeHostTower q (k + 1)).2.adj u v = true ↔
      (activeRight (activeHostTower q k).2 u ∩ activeLeft (activeHostTower q k).2 v).Nonempty :=
  act_adj_iff (activeHostTower q k).2 u v

private lemma hostProjT_succ (q k : ℕ) (w : Fin (activeHostTower q (k + 1)).1) :
    hostProjT q (k + 1) w = (activeLeft (activeHostTower q k).2 w).biUnion (hostProjT q k) := rfl

private lemma hostProjU_succ (q k : ℕ) (w : Fin (activeHostTower q (k + 1)).1) :
    hostProjU q (k + 1) w = (activeRight (activeHostTower q k).2 w).biUnion (hostProjU q k) := rfl

private lemma shatterRev_proj (q : ℕ) : ∀ (k : ℕ) (w : Fin (activeHostTower q k).1),
    hostProjT q k (shatterRev q k w) = (hostProjU q k w).image (shatterRev0 q) ∧
    hostProjU q k (shatterRev q k w) = (hostProjT q k w).image (shatterRev0 q) := by
  intro k; induction k with
  | zero =>
      intro w
      change ({shatterRev0 q w} : Finset (Fin (2 * q + 1))) = ({w} : Finset (Fin (2 * q + 1))).image (shatterRev0 q) ∧
        ({shatterRev0 q w} : Finset (Fin (2 * q + 1))) = ({w} : Finset (Fin (2 * q + 1))).image (shatterRev0 q)
      exact ⟨(Finset.image_singleton _ _).symm, (Finset.image_singleton _ _).symm⟩
  | succ k ih =>
      intro w
      have hlr := shatterRev_lr q k w
      constructor
      · change (activeLeft _ (shatterRev q (k + 1) w)).biUnion (hostProjT q k) = _
        rw [hlr.1]; ext x; simp only [hostProjU, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨v, ⟨u, hu, huv⟩, hx⟩ => by
            subst huv; rw [(ih u).1] at hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx; exact ⟨y, ⟨u, hu, hy⟩, hyx⟩,
          fun ⟨y, ⟨u, hu, hy⟩, hyx⟩ => by
            subst hyx; exact ⟨shatterRev q k u, ⟨u, hu, rfl⟩, (ih u).1 ▸ Finset.mem_image_of_mem _ hy⟩⟩
      · change (activeRight _ (shatterRev q (k + 1) w)).biUnion (hostProjU q k) = _
        rw [hlr.2]; ext x; simp only [hostProjT, Finset.mem_biUnion, Finset.mem_image]
        exact ⟨fun ⟨v, ⟨u, hu, huv⟩, hx⟩ => by
            subst huv; rw [(ih u).2] at hx; obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx; exact ⟨y, ⟨u, hu, hy⟩, hyx⟩,
          fun ⟨y, ⟨u, hu, hy⟩, hyx⟩ => by
            subst hyx; exact ⟨shatterRev q k u, ⟨u, hu, rfl⟩, (ih u).2 ▸ Finset.mem_image_of_mem _ hy⟩⟩

private lemma shatterRev_polarity (q k : ℕ) (x y : Fin (activeHostTower q (k + 1)).1) :
    activePolarityLe (activeHostTower q k).2 (shatterRev q (k + 1) y) (shatterRev q (k + 1) x) ↔
      activePolarityLe (activeHostTower q k).2 x y := by
  rw [actPol_iff_right (activeHostTower q k).2 x y]
  unfold activePolarityLe
  rw [(shatterRev_lr q k y).1, (shatterRev_lr q k x).1]
  have hinv := (shatterRev_isAnti q k).1
  constructor
  · intro hsub z hz
    have hmem : shatterRev q k z ∈ (activeRight _ x).image (shatterRev q k) := hsub (Finset.mem_image_of_mem _ hz)
    obtain ⟨w, hw, hwz⟩ := Finset.mem_image.mp hmem
    have : w = z := by have := congrArg (shatterRev q k) hwz; rwa [hinv, hinv] at this
    exact this ▸ hw
  · intro hsub z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ (hsub hw)

private lemma shatterRev_polarR {q : ℕ} (hq : 2 ≤ q) (k : ℕ) (x : Fin (activeHostTower q k).1) :
    shatterRev q (k + 1) (polarR (activeHostTower q k).2 (hostTower_galois_polarity_rigidity hq k) x) =
      polarL (activeHostTower q k).2 (hostTower_galois_polarity_rigidity hq k) (shatterRev q k x) := by
  apply act_ext_right (activeHostTower q k).2
  rw [(shatterRev_lr q k (polarR (activeHostTower q k).2 (hostTower_galois_polarity_rigidity hq k) x)).2,
    polarR_left, polarL_right]
  have hanti := shatterRev_isAnti q k
  ext u; simp only [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨t, htx, rfl⟩; rwa [hanti.2]
  · intro hux; refine ⟨shatterRev q k u, ?_, hanti.1 u⟩
    have := hanti.2 (shatterRev q k u) x; rw [hanti.1] at this; exact this.symm.trans hux

/-! ### Theorem A1.1 (`V83` — 8-Line Uniform `R^{2q-1}`-Orbit Dual & Exact `β(G_k(q)) = 2/(2q+1)`) -/

private noncomputable def activeToBicliqueHom {n₁ n₂ : ℕ} {H : OrientedDigraph n₁} {G : OrientedDigraph n₂}
    (f : DigraphHom H G) : DigraphHom (activeBicliqueHost H) (bicliqueAdj G) where
  map w :=
    let T0 := (activeLeft H w).image f.map
    let U' := outCommon G T0
    let T' := inCommon G U'
    have hT0_sub : T0 ⊆ T' := fun x hx => mem_inCommon.mpr fun y hy => mem_outCommon.mp hy x hx
    have hUeq : U' = outCommon G T' := by
      ext y; constructor
      · intro hy; exact mem_outCommon.mpr fun x hx => mem_inCommon.mp hx y hy
      · intro hy; exact mem_outCommon.mpr fun x hx => mem_outCommon.mp hy x (hT0_sub hx)
    Fintype.equivFin (MaxPairType G) ⟨(T', U'), ⟨hUeq, rfl⟩⟩
  map_adj u v huv := by
    rw [act_adj_iff] at huv
    obtain ⟨z, hz⟩ := huv
    obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
    change decide (((Fintype.equivFin (MaxPairType G)).symm _).1.2 ∩
      ((Fintype.equivFin (MaxPairType G)).symm _).1.1).Nonempty = true
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, decide_eq_true_eq]
    refine ⟨f.map z, Finset.mem_inter.mpr ⟨mem_outCommon.mpr fun a ha => ?_, mem_inCommon.mpr fun b hb => ?_⟩⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
      exact f.map_adj t z (act_complete H u ht hzU)
    · exact mem_outCommon.mp hb (f.map z) (Finset.mem_image_of_mem _ hzT)

private noncomputable def activeHostToHostTowerHom {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, DigraphHom (activeHostTower q k).2 (hostTower q hq k)
  | 0 =>
      { map := id
        map_adj := fun u v huv => by
          change (g0Circ q).adj u v = true at huv
          change (baseHost q hq).adj u v = true
          simp only [g0Circ, baseHost, decide_eq_true_eq] at huv ⊢
          rcases huv with h1 | ⟨h2, _⟩
          · exact Or.inl h1
          · exact Or.inr h2 }
  | k + 1 => activeToBicliqueHom (activeHostToHostTowerHom hq k)

private lemma digraphBeta_g0Circ_ge {q : ℕ} (hq : 2 ≤ q) :
    (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) ≤ digraphBeta (g0Circ q) := by
  have hp_pos : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by positivity
  by_contra hlt; push Not at hlt
  set b : ℝ := (digraphBeta (g0Circ q) + 2 / ((2 * q + 1 : ℕ) : ℝ)) / 2
  have hb_gt : digraphBeta (g0Circ q) < b := by dsimp [b]; linarith
  have hb_lt : b < 2 / ((2 * q + 1 : ℕ) : ℝ) := by dsimp [b]; linarith
  let unif : Fin (2 * q + 1) → ℝ := fun _ => 1 / ((2 * q + 1 : ℕ) : ℝ)
  have hpass : PassesStrictTest (g0Circ q).adjMat b unif := by
    refine ⟨⟨fun _ => by positivity, ?_⟩, fun i _ => ?_⟩
    · simp only [unif, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hp_pos.ne']
    · change b < ∑ j, (g0Circ q).adjMat i j * unif j
      rw [(g0Circ q).adjMat_mulVec_eq_sum_outNbrs unif i]
      have hcard : ((g0Circ q).outNbrs i).card = 2 := by
        have heq : (g0Circ q).outNbrs i =
            {zShift (2 * q + 1) (by omega) i 1, zShift (2 * q + 1) (by omega) i 2} := by
          ext j; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, g0Circ_adj_iff_zShift hq]
        have hne : zShift (2 * q + 1) (by omega) i 1 ≠ zShift (2 * q + 1) (by omega) i 2 := by
          intro h; have hm := (zShift_eq_iff (2 * q + 1) (by omega) i 1 2).mp h
          rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at hm
          omega
        rw [heq, Finset.card_pair hne]
      simp only [unif, Finset.sum_const, hcard, nsmul_eq_mul]
      have : (2 : ℝ) * (1 / ((2 * q + 1 : ℕ) : ℝ)) = 2 / ((2 * q + 1 : ℕ) : ℝ) := by ring
      linarith
  have hle : b ≤ digraphBeta (g0Circ q) :=
    le_csSup (by
      refine ⟨1, ?_⟩
      rintro c (rfl | ⟨w, hw⟩)
      · norm_num
      · obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
          by_contra hall; push Not at hall
          have h0 : ∑ i, w i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hw.1.1 i)
          linarith [hw.1.2]
        have hlt1 := hw.2 i hi
        have hle1 : ((g0Circ q).adjMat.mulVec w) i ≤ 1 := by
          change ∑ j, (g0Circ q).adjMat i j * w j ≤ 1
          rw [(g0Circ q).adjMat_mulVec_eq_sum_outNbrs, ← hw.1.2]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hw.1.1 j
        linarith) (Or.inr ⟨unif, hpass⟩)
  linarith

/-- **Theorem A1.1 (`V83` — 8-Line All-`q` Uniform `R^{2q-1}`-Orbit Dual & Exact `β(G_k(q)) = 2/(2q+1)`):**
    For EVERY `q ≥ 2`:
    1. The uniform probability vector `y` on the `2q + 1` extremal vertices `{R^{2q-1}(b) : b ∈ Fin (2q + 1)}`
       satisfies `(A_{G_{2q-1}}ᵀ y)_v ≤ 2 / (2q + 1)` for EVERY `v ∈ V(G_{2q-1}(q))` (8-line analytic proof!).
    2. For EVERY `0 ≤ k ≤ 2q - 1`, `digraphBeta (activeHostTower q k).2 = 2 / (2q + 1)`! -/
theorem hostTower_exact_beta_le_2q_sub_one_analytic {q : ℕ} (hq : 2 ≤ q) :
    -- (1) Explicit 8-line uniform `R^{2q-1}`-orbit dual `y` on `G_{2q-1}(q)`
    (∃ y : Fin (activeHostTower q (2 * q - 1)).1 → ℝ,
      IsProbLaw y ∧
      ∀ v : Fin (activeHostTower q (2 * q - 1)).1,
        ((activeHostTower q (2 * q - 1)).2.adjMat.transpose.mulVec y) v ≤
          (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ)) ∧
    -- (2) Exact hereditary game value `β(G_k(q)) = 2 / (2q + 1)` for ALL `0 ≤ k ≤ 2q - 1`
    (∀ k : ℕ, k ≤ 2 * q - 1 →
      digraphBeta (activeHostTower q k).2 = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ)) := by
  have hd := hostTower_diamond_and_exact_G0m_projection hq
  -- Step 1: Induction `cycInt q (b - 2m) (m + 1) ⊆ hostProjT q m (hostExtR q hq m b)` for ALL `m ≥ 0`!
  have hRm_sub : ∀ (m : ℕ) (b : Fin (2 * q + 1)),
      cycInt q (zShift (2 * q + 1) (by omega) b (-(2 * (m : ℤ)))) (m + 1) ⊆
        hostProjT q m (hostExtR q hq m b) := by
    intro m; induction m with
    | zero =>
        intro b x hx
        obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q _ x 1).mp hx
        have ht0 : t = 0 := by omega
        subst ht0
        change zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) b (-(2 * ((0 : ℕ) : ℤ)))) ((0 : ℕ) : ℤ) ∈
          ({b} : Finset (Fin (2 * q + 1)))
        simp [zShift_zero]
    | succ m ih =>
        intro b x hx
        obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q _ x (m + 2)).mp hx
        change zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) b (-(2 * ((m + 1 : ℕ) : ℤ)))) (t : ℤ) ∈
          (activeLeft (activeHostTower q m).2 (hostExtR q hq (m + 1) b)).biUnion (hostProjT q m)
        have hL_eq : activeLeft (activeHostTower q m).2 (hostExtR q hq (m + 1) b) =
            (activeHostTower q m).2.inNbrs (hostExtR q hq m b) := by
          simp only [hostExtR, actL_mk]
        rw [hL_eq, Finset.mem_biUnion]
        have hstep_in : ∀ s : ℤ, (s = 1 ∨ s = 2) →
            hostExtR q hq m (zShift (2 * q + 1) (by omega) b (-s)) ∈
              (activeHostTower q m).2.inNbrs (hostExtR q hq m b) := fun s hs => by
          rw [OrientedDigraph.inNbrs, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ((hd.2.1 m b).2 _).mpr ⟨zShift (2 * q + 1) (by omega) b (-s),
            (hd.2.1 m _).1, (g0Circ_adj_iff_zShift hq _ _).mpr ?_⟩⟩
          rcases hs with rfl | rfl
          · left; rw [zShift_add]; simp [zShift_zero]
          · right; rw [zShift_add]; simp [zShift_zero]
        by_cases ht0 : t = 0
        · refine ⟨hostExtR q hq m (zShift (2 * q + 1) (by omega) b (-2)), hstep_in 2 (Or.inr rfl), ih _ ?_⟩
          rw [mem_cycInt_iff]; refine ⟨0, by omega, ?_⟩
          rw [zShift_add, zShift_add, zShift_add]; congr 1; push_cast; omega
        · refine ⟨hostExtR q hq m (zShift (2 * q + 1) (by omega) b (-1)), hstep_in 1 (Or.inl rfl), ih _ ?_⟩
          rw [mem_cycInt_iff]; refine ⟨t - 1, by omega, ?_⟩
          rw [zShift_add, zShift_add, zShift_add]; congr 1; push_cast; omega
  -- Step 2: Uniform probability vector `y` on `{R^{2q-1}(b) : b ∈ Fin (2q + 1)}` (injective by `hRm_sub`!).
  have hR_inj : Function.Injective (hostExtR q hq (2 * q - 1)) := by
    intro b₁ b₂ heq
    have hmem : b₁ ∈ hostProjU q (2 * q - 1) (hostExtR q hq (2 * q - 1) b₂) := heq ▸ (hd.2.1 (2 * q - 1) b₁).1
    have hdiam := (hd.2.2.1 (2 * q - 1) (hostExtR q hq (2 * q - 1) b₂)).2.2
    -- Every `x ∈ hostProjT q (2q-1) (R^{2q-1}(b₂))` satisfies `g0PowAdj q (2q-1) x b₁`.
    -- Meanwhile `hostProjT q (2q-1) (R^{2q-1}(b₂))` contains `[b₂ - (4q - 2), b₂ - (2q - 1)]` = `ℤ_p \ {b₂ + 3}`!
    have hsub := hRm_sub (2 * q - 1) b₂
    have hforb : ∀ y ∈ hostProjU q (2 * q - 1) (hostExtR q hq (2 * q - 1) b₂),
        zShift (2 * q + 1) (by omega) y 3 ∉ hostProjT q (2 * q - 1) (hostExtR q hq (2 * q - 1) b₂) := fun y hy hxin => by
      obtain ⟨t, ht1, ht2, hmod⟩ := (g0PowAdj_iff_zShift q (2 * q - 1) _ y).mp (hdiam _ hxin y hy)
      rw [zShift_add] at hmod
      have h0 : zShift (2 * q + 1) (by omega) y (3 + (t : ℤ)) = zShift (2 * q + 1) (by omega) y 0 := by
        rw [zShift_zero]; exact hmod.symm
      have hm := (zShift_eq_iff (2 * q + 1) (by omega) y _ _).mp h0
      rw [Int.zero_emod] at hm
      have hdiv : ((2 * q + 1 : ℕ) : ℤ) ∣ (3 + (t : ℤ)) := Int.dvd_of_emod_eq_zero hm
      obtain ⟨k, hk⟩ := hdiv
      have ht2Z : (t : ℤ) ≤ 4 * (q : ℤ) - 2 := by omega
      have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      push_cast at hk
      have hk_gt : 1 ≤ k := by nlinarith
      have hk_lt : k ≤ 2 := by nlinarith
      have : k = 1 ∨ k = 2 := by omega
      rcases this with rfl | rfl <;> omega
    by_contra hne
    have hmem_c : zShift (2 * q + 1) (by omega) b₁ 3 ∈
        cycInt q (zShift (2 * q + 1) (by omega) b₂ (-(2 * ((2 * q - 1 : ℕ) : ℤ)))) (2 * q) := by
      rw [mem_cycInt_iff]
      set diff : ℤ := (((b₁.val : ℤ) + 3) - ((b₂.val : ℤ) - 2 * ((2 * q - 1 : ℕ) : ℤ))) % ((2 * q + 1 : ℕ) : ℤ)
      have hdiff_nn : 0 ≤ diff := Int.emod_nonneg _ (by omega)
      have hdiff_lt : diff < ((2 * q + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
      have hdiff_ne : diff ≠ 2 * q := by
        intro heq2
        apply hne
        have h1 : ((b₁.val : ℤ) - (b₂.val : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
          have : ((b₁.val : ℤ) + 3) - ((b₂.val : ℤ) - 2 * ((2 * q - 1 : ℕ) : ℤ)) =
              (((b₁.val : ℤ) - (b₂.val : ℤ)) + (-1)) + 2 * ((2 * q + 1 : ℕ) : ℤ) := by omega
          have h2 : diff = (((b₁.val : ℤ) - (b₂.val : ℤ)) + (-1)) % ((2 * q + 1 : ℕ) : ℤ) := by
            dsimp only [diff]; rw [this, Int.add_mul_emod_self_right]
          rw [h2] at heq2
          have h3 : ((((b₁.val : ℤ) - (b₂.val : ℤ)) + (-1)) + 1) % ((2 * q + 1 : ℕ) : ℤ) =
              ((2 * q : ℤ) + 1) % ((2 * q + 1 : ℕ) : ℤ) := by
            rw [Int.add_emod, heq2, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 1) (by omega)]
          have hr : ((2 * q : ℤ) + 1) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
            have : (2 * q : ℤ) + 1 = ((2 * q + 1 : ℕ) : ℤ) := by push_cast; ring
            rw [this, Int.emod_self]
          rw [hr] at h3; simpa using h3
        have hb1 := b₁.isLt; have hb2 := b₂.isLt
        have hdvd := Int.dvd_of_emod_eq_zero h1
        obtain ⟨k, hk⟩ := hdvd
        have hk0 : k = 0 := by nlinarith
        subst hk0; apply Fin.ext; omega
      refine ⟨diff.toNat, by omega, ?_⟩
      rw [zShift_add, Int.toNat_of_nonneg hdiff_nn]
      apply Fin.ext
      have h1 := zShift_val (2 * q + 1) (by omega) b₁ 3
      have h2 := zShift_val (2 * q + 1) (by omega) b₂ (-(2 * ((2 * q - 1 : ℕ) : ℤ)) + diff)
      have h3 : ((b₂.val : ℤ) + (-(2 * ((2 * q - 1 : ℕ) : ℤ)) + diff)) % ((2 * q + 1 : ℕ) : ℤ) =
          ((b₁.val : ℤ) + 3) % ((2 * q + 1 : ℕ) : ℤ) := by
        apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
        have hdiv := Int.emod_add_mul_ediv (((b₁.val : ℤ) + 3) - ((b₂.val : ℤ) - 2 * ((2 * q - 1 : ℕ) : ℤ))) ((2 * q + 1 : ℕ) : ℤ)
        have hcomb : ((b₂.val : ℤ) + (-(2 * ((2 * q - 1 : ℕ) : ℤ)) + diff)) - ((b₁.val : ℤ) + 3) =
            (-((((b₁.val : ℤ) + 3) - ((b₂.val : ℤ) - 2 * ((2 * q - 1 : ℕ) : ℤ))) / ((2 * q + 1 : ℕ) : ℤ))) * ((2 * q + 1 : ℕ) : ℤ) := by
          dsimp only [diff]; linarith
        rw [hcomb, Int.mul_emod_left]
      exact_mod_cast (h1.trans (h3.symm.trans h2.symm))
    have hmem_c' : zShift (2 * q + 1) (by omega) b₁ 3 ∈
        cycInt q (zShift (2 * q + 1) (by omega) b₂ (-(2 * ((2 * q - 1 : ℕ) : ℤ)))) (2 * q - 1 + 1) := by
      have : 2 * q - 1 + 1 = 2 * q := by omega
      rwa [this]
    exact hforb b₁ hmem (hsub hmem_c')
  -- Now construct `y` and prove `(Aᵀ y)_v ≤ 2 / (2q + 1)` in 8 lines!
  have h1 : ∃ y : Fin (activeHostTower q (2 * q - 1)).1 → ℝ, IsProbLaw y ∧
      ∀ v : Fin (activeHostTower q (2 * q - 1)).1,
        ((activeHostTower q (2 * q - 1)).2.adjMat.transpose.mulVec y) v ≤
          (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
    let S : Finset (Fin (activeHostTower q (2 * q - 1)).1) := Finset.univ.image (hostExtR q hq (2 * q - 1))
    let y : Fin (activeHostTower q (2 * q - 1)).1 → ℝ :=
      fun u => if u ∈ S then 1 / ((2 * q + 1 : ℕ) : ℝ) else 0
    have hp_pos : (0 : ℝ) < ((2 * q + 1 : ℕ) : ℝ) := by positivity
    have hS_card : S.card = 2 * q + 1 := by
      dsimp only [S]; rw [Finset.card_image_of_injective _ hR_inj, Finset.card_univ, Fintype.card_fin]
    refine ⟨y, ⟨fun u => by dsimp only [y]; split_ifs <;> positivity, ?_⟩, fun v => ?_⟩
    · simp only [y, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, hS_card, nsmul_eq_mul]
      field_simp [hp_pos.ne']
    · -- For any `v`, pick `y0 ∈ hostProjU q (2q-1) v` and set `c := y0 + 3`.
      obtain ⟨y0, hy0⟩ := (hd.2.2.1 (2 * q - 1) v).2.1
      let c : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) y0 3
      have hc_not : c ∉ hostProjT q (2 * q - 1) v := fun hcin => by
        obtain ⟨t, ht1, ht2, hmod⟩ := (g0PowAdj_iff_zShift q (2 * q - 1) c y0).mp
          ((hd.2.2.1 (2 * q - 1) v).2.2 c hcin y0 hy0)
        dsimp only [c] at hmod; rw [zShift_add] at hmod
        have h0 : zShift (2 * q + 1) (by omega) y0 (3 + (t : ℤ)) = zShift (2 * q + 1) (by omega) y0 0 := by
          rw [zShift_zero]; exact hmod.symm
        have hm := (zShift_eq_iff (2 * q + 1) (by omega) y0 _ _).mp h0
        rw [Int.zero_emod] at hm
        obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hm
        have ht2Z : (t : ℤ) ≤ 4 * (q : ℤ) - 2 := by omega
        have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
        push_cast at hk
        have hk1 : 1 ≤ k := by nlinarith
        have hk2 : k ≤ 2 := by nlinarith
        have : k = 1 ∨ k = 2 := by omega
        rcases this with rfl | rfl <;> omega
      -- Show `{b : R^{2q-1}(b) → v} ⊆ {c - 4, c - 5}`!
      have hbad : ∀ b : Fin (2 * q + 1),
          (activeHostTower q (2 * q - 1)).2.adj (hostExtR q hq (2 * q - 1) b) v = true →
          b = zShift (2 * q + 1) (by omega) c (-4) ∨ b = zShift (2 * q + 1) (by omega) c (-5) := by
        intro b hadj
        have hstep_sub : ∀ (m : ℕ) (w : Fin (activeHostTower q (m + 1)).1),
            (activeHostTower q (m + 1)).2.adj (hostExtR q hq (m + 1) b) w = true →
            hostProjT q m (hostExtR q hq m b) ⊆ hostProjT q (m + 1) w := fun m w hadj' => by
          rw [hostAdj_succ_iff] at hadj'
          obtain ⟨z, hz⟩ := hadj'
          obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
          have hR_in_T : hostExtR q hq m b ∈ activeLeft (activeHostTower q m).2 w := by
            rw [actL_eq_inCommon (activeHostTower q m).2 w, mem_inCommon]
            intro u hu
            have hzu : (activeHostTower q m).2.adj z u = true :=
              act_complete (activeHostTower q m).2 w hzT hu
            have hU_eq : activeRight (activeHostTower q m).2 (hostExtR q hq (m + 1) b) =
                outCommon (activeHostTower q m).2
                  ((activeHostTower q m).2.inNbrs (hostExtR q hq m b)) := by
              simp only [hostExtR, actR_mk]
            rw [hU_eq, mem_outCommon] at hzU
            have hin_sub : (activeHostTower q m).2.inNbrs (hostExtR q hq m b) ⊆
                (activeHostTower q m).2.inNbrs z := fun t ht =>
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzU t ht⟩
            have hout_sub := ((hostTower_galois_polarity_rigidity hq m).2.2
              (hostExtR q hq m b) z).mp hin_sub
            exact (Finset.mem_filter.mp (hout_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu⟩))).2
          exact fun x hx => Finset.mem_biUnion.mpr ⟨hostExtR q hq m b, hR_in_T, hx⟩
        have hTsub : hostProjT q (2 * q - 2) (hostExtR q hq (2 * q - 2) b) ⊆ hostProjT q (2 * q - 1) v := by
          have h2q : 2 * q - 1 = (2 * q - 2) + 1 := by omega
          have hgen : ∀ (k : ℕ) (hk : k = (2 * q - 2) + 1) (w : Fin (activeHostTower q k).1),
              (activeHostTower q k).2.adj (hostExtR q hq k b) w = true →
              hostProjT q (2 * q - 2) (hostExtR q hq (2 * q - 2) b) ⊆ hostProjT q k w := by
            rintro _ rfl w hw; exact hstep_sub (2 * q - 2) w hw
          exact hgen (2 * q - 1) h2q v hadj
        -- Therefore `c ∉ cycInt q (b - 2*(2q - 2)) (2q - 1)`, forcing `c ∈ {b + 4, b + 5}`!
        have hc_not_int : c ∉ cycInt q (zShift (2 * q + 1) (by omega) b (-(2 * ((2 * q - 2 : ℕ) : ℤ)))) (2 * q - 1) := by
          intro h
          have h' : c ∈ cycInt q (zShift (2 * q + 1) (by omega) b (-(2 * ((2 * q - 2 : ℕ) : ℤ)))) (2 * q - 2 + 1) := by
            have : 2 * q - 2 + 1 = 2 * q - 1 := by omega
            rwa [this]
          exact hc_not (hTsub (hRm_sub (2 * q - 2) b h'))
        set diff : ℤ := ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) % ((2 * q + 1 : ℕ) : ℤ)
        have hdiff_nn : 0 ≤ diff := Int.emod_nonneg _ (by omega)
        have hdiff_lt : diff < ((2 * q + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
        have hdiff_ge : 2 * q - 1 ≤ diff := by
          by_contra hlt; push Not at hlt
          apply hc_not_int; rw [mem_cycInt_iff]
          refine ⟨diff.toNat, by omega, ?_⟩
          rw [zShift_add, Int.toNat_of_nonneg hdiff_nn]
          apply Fin.ext
          have h1 := zShift_val (2 * q + 1) (by omega) b (-(2 * ((2 * q - 2 : ℕ) : ℤ)) + diff)
          have h2 : ((b.val : ℤ) + (-(2 * ((2 * q - 2 : ℕ) : ℤ)) + diff)) % ((2 * q + 1 : ℕ) : ℤ) = (c.val : ℤ) := by
            have heq : ((b.val : ℤ) + (-(2 * ((2 * q - 2 : ℕ) : ℤ)) + diff)) % ((2 * q + 1 : ℕ) : ℤ) =
                (c.val : ℤ) % ((2 * q + 1 : ℕ) : ℤ) := by
              apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
              have hdiv := Int.emod_add_mul_ediv ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) ((2 * q + 1 : ℕ) : ℤ)
              have hcomb : ((b.val : ℤ) + (-(2 * ((2 * q - 2 : ℕ) : ℤ)) + diff)) - (c.val : ℤ) =
                  (-(((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) / ((2 * q + 1 : ℕ) : ℤ))) * ((2 * q + 1 : ℕ) : ℤ) := by
                dsimp only [diff]; linarith
              rw [hcomb, Int.mul_emod_left]
            rw [heq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast c.isLt)]
          exact_mod_cast (h2.symm.trans h1.symm)
        have hcases : diff = 2 * q - 1 ∨ diff = 2 * q := by omega
        rcases hcases with hd1 | hd2
        · left
          apply Fin.ext
          have h1 := zShift_val (2 * q + 1) (by omega) c (-4)
          have h2 : ((c.val : ℤ) + (-4)) % ((2 * q + 1 : ℕ) : ℤ) = (b.val : ℤ) := by
            have hrel : ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) % ((2 * q + 1 : ℕ) : ℤ) =
                (2 * q - 1 : ℤ) := hd1
            have hsub : (((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) - (2 * q - 1 : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
              rw [Int.sub_emod, hrel, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 2 * (q : ℤ) - 1) (by omega : 2 * (q : ℤ) - 1 < ((2 * q + 1 : ℕ) : ℤ)),
                sub_self, Int.zero_emod]
            have hrew : ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) - (2 * q - 1 : ℤ) =
                (((c.val : ℤ) + (-4)) - (b.val : ℤ)) + 1 * ((2 * q + 1 : ℕ) : ℤ) := by omega
            rw [hrew, Int.add_mul_emod_self_right] at hsub
            have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
            rw [heq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)]
          exact_mod_cast (h2.symm.trans h1.symm)
        · right
          apply Fin.ext
          have h1 := zShift_val (2 * q + 1) (by omega) c (-5)
          have h2 : ((c.val : ℤ) + (-5)) % ((2 * q + 1 : ℕ) : ℤ) = (b.val : ℤ) := by
            have hrel : ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) % ((2 * q + 1 : ℕ) : ℤ) =
                (2 * q : ℤ) := hd2
            have hsub : (((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) - (2 * q : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) = 0 := by
              rw [Int.sub_emod, hrel, Int.emod_eq_of_lt (by omega : (0 : ℤ) ≤ 2 * (q : ℤ)) (by omega : 2 * (q : ℤ) < ((2 * q + 1 : ℕ) : ℤ)),
                sub_self, Int.zero_emod]
            have hrew : ((c.val : ℤ) - ((b.val : ℤ) - 2 * ((2 * q - 2 : ℕ) : ℤ))) - (2 * q : ℤ) =
                (((c.val : ℤ) + (-5)) - (b.val : ℤ)) + 1 * ((2 * q + 1 : ℕ) : ℤ) := by omega
            rw [hrew, Int.add_mul_emod_self_right] at hsub
            have heq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hsub
            rw [heq, Int.emod_eq_of_lt (by omega) (by exact_mod_cast b.isLt)]
          exact_mod_cast (h2.symm.trans h1.symm)
      -- Sum over `u ∈ S`: at most 2 vertices `hostExtR (c - 4)` and `hostExtR (c - 5)` contribute `1 / (2q+1)`!
      let T2 : Finset (Fin (activeHostTower q (2 * q - 1)).1) :=
        {hostExtR q hq (2 * q - 1) (zShift (2 * q + 1) (by omega) c (-4)),
         hostExtR q hq (2 * q - 1) (zShift (2 * q + 1) (by omega) c (-5))}
      have hcard_le : T2.card ≤ 2 := Finset.card_le_two
      have hsum_eq : ((activeHostTower q (2 * q - 1)).2.adjMat.transpose.mulVec y) v =
          ∑ u : Fin (activeHostTower q (2 * q - 1)).1,
            if (activeHostTower q (2 * q - 1)).2.adj u v = true ∧ u ∈ S then 1 / ((2 * q + 1 : ℕ) : ℝ) else 0 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, OrientedDigraph.adjMat,
          Matrix.of_apply, y]
        refine Finset.sum_congr rfl fun u _ => by
          by_cases h1 : (activeHostTower q (2 * q - 1)).2.adj u v = true <;>
          by_cases h2 : u ∈ S <;> simp [h1, h2]
      rw [hsum_eq, ← Finset.sum_filter]
      have hsub : (Finset.univ.filter fun u =>
          (activeHostTower q (2 * q - 1)).2.adj u v = true ∧ u ∈ S) ⊆ T2 := fun u hu => by
        obtain ⟨hadj, huS⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp huS
        rcases hbad b hadj with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      calc ∑ _u ∈ Finset.univ.filter (fun u => (activeHostTower q (2 * q - 1)).2.adj u v = true ∧ u ∈ S),
              (1 / ((2 * q + 1 : ℕ) : ℝ))
          ≤ ∑ _u ∈ T2, (1 / ((2 * q + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ = (T2.card : ℝ) * (1 / ((2 * q + 1 : ℕ) : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (1 / ((2 * q + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
        _ = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by ring
  -- Step 3: Exact hereditary `digraphBeta (activeHostTower q k).2 = 2 / (2q + 1)` for ALL `0 ≤ k ≤ 2q - 1`!
  refine ⟨h1, fun k hk => ?_⟩
  apply le_antisymm
  · -- Upper bound via `activeHostToHostTowerHom` + `hostTower_exact_optimum_le_2q_sub_one`!
    have hmono := digraphBeta_mono_of_hom (activeHostToHostTowerHom hq k)
    have htop : digraphBeta (hostTower q hq k) ≤ (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
      refine csSup_le ⟨0, Or.inl rfl⟩ ?_
      rintro b (rfl | ⟨w, hw⟩)
      · positivity
      · by_contra hgt; push Not at hgt
        exact (hostTower_exact_optimum_le_2q_sub_one hq hk).1 w
          ⟨hw.1, fun i hi => lt_trans hgt (hw.2 i hi)⟩
    exact hmono.trans htop
  · -- Lower bound via iterated `polarL_hom : G_0 → G_1 → ... → G_k`!
    have hhom_le : ∀ m : ℕ, Nonempty (DigraphHom (g0Circ q) (activeHostTower q m).2) := by
      intro m; induction m with
      | zero => exact ⟨DigraphHom.id _⟩
      | succ m ih =>
          obtain ⟨f⟩ := ih
          exact ⟨DigraphHom.comp (polarL_hom (activeHostTower q m).2 (hostTower_galois_polarity_rigidity hq m)) f⟩
    obtain ⟨f⟩ := hhom_le k
    exact (digraphBeta_g0Circ_ge hq).trans (digraphBeta_mono_of_hom f)

/-! ### Lemma A1.2 (`V83` — Exact Level `0 ≤ k ≤ q` Interval Vertices, Base Iso `h_q`, & 4-Line Functorial Lift) -/

/-- Exact 5-line interval characterization of every `G_0^k`-maximal biclique for `0 ≤ k ≤ q`. -/
private lemma maxG0Pow_is_cycInt {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    (A B : Finset (Fin (2 * q + 1))) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hmaxA : ∀ x : Fin (2 * q + 1), x ∈ A ↔ ∀ y ∈ B, g0PowAdj q k x y)
    (hmaxB : ∀ y : Fin (2 * q + 1), y ∈ B ↔ ∀ x ∈ A, g0PowAdj q k x y) :
    ∃ (a : Fin (2 * q + 1)) (s : ℕ), 1 ≤ s ∧ s ≤ k + 1 ∧
      A = cycInt q a s ∧ B = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s) := by
  obtain ⟨y0, hy0⟩ := hBne
  let L0 : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) y0 (-(2 * (k : ℤ)))
  have hA_sub : A ⊆ cycInt q L0 (k + 1) := fun x hx => by
    obtain ⟨t, ht1, ht2, hmod⟩ := (g0PowAdj_iff_zShift q k x y0).mp ((hmaxA x).mp hx y0 hy0)
    rw [mem_cycInt_iff]
    refine ⟨2 * k - t, by omega, ?_⟩
    dsimp only [L0]; rw [zShift_add, hmod, zShift_add]
    have : (t : ℤ) + (-(2 * (k : ℤ)) + ((2 * k - t : ℕ) : ℤ)) = 0 := by omega
    rw [this, zShift_zero]
  let idxSet : Finset ℕ := (Finset.range (k + 1)).filter fun i => zShift (2 * q + 1) (by omega) L0 (i : ℤ) ∈ A
  have hidx_ne : idxSet.Nonempty := by
    obtain ⟨x0, hx0⟩ := hAne
    obtain ⟨i, hi, rfl⟩ := (mem_cycInt_iff q L0 x0 (k + 1)).mp (hA_sub hx0)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx0⟩⟩
  let imin := idxSet.min' hidx_ne
  let imax := idxSet.max' hidx_ne
  have himin_mem := Finset.mem_filter.mp (Finset.min'_mem idxSet hidx_ne)
  have himax_mem := Finset.mem_filter.mp (Finset.max'_mem idxSet hidx_ne)
  have himin_lt : imin < k + 1 := Finset.mem_range.mp himin_mem.1
  have himax_lt : imax < k + 1 := Finset.mem_range.mp himax_mem.1
  have hle_mm : imin ≤ imax := Finset.min'_le idxSet imax (Finset.max'_mem idxSet hidx_ne)
  let a : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) L0 (imin : ℤ)
  let s : ℕ := imax - imin + 1
  have ha_in : a ∈ A := himin_mem.2
  have ha_end_in : zShift (2 * q + 1) (by omega) a ((s - 1 : ℕ) : ℤ) ∈ A := by
    dsimp only [a, s]; rw [zShift_add]
    have : (imin : ℤ) + ((imax - imin + 1 - 1 : ℕ) : ℤ) = (imax : ℤ) := by omega
    rw [this]; exact himax_mem.2
  have hB_eq : B = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s) := by
    ext z; rw [hmaxB z, mem_cycInt_iff]
    constructor
    · intro hall
      obtain ⟨d, hd1, hd2, hza⟩ := (g0PowAdj_iff_zShift q k a z).mp (hall a ha_in)
      obtain ⟨d', hd'1, hd'2, hze⟩ := (g0PowAdj_iff_zShift q k _ z).mp (hall _ ha_end_in)
      rw [zShift_add] at hze
      have hm := (zShift_eq_iff (2 * q + 1) (by omega) a (d : ℤ) (((s - 1 : ℕ) : ℤ) + (d' : ℤ))).mp (hza.symm.trans hze)
      have h1 : (d : ℤ) < (2 * q + 1 : ℕ) := by omega
      have h2 : (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) < (2 * q + 1 : ℕ) ∨
          ((2 * q + 1 : ℕ) : ℤ) ≤ (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) := lt_or_ge _ _
      have hd_eq : d = (s - 1) + d' := by
        rcases h2 with hlt | hge
        · rw [Int.emod_eq_of_lt (by omega) h1, Int.emod_eq_of_lt (by omega) hlt] at hm; omega
        · have hlt2 : (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) - ((2 * q + 1 : ℕ) : ℤ) < ((2 * q + 1 : ℕ) : ℤ) := by omega
          have hmod2 : (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) % ((2 * q + 1 : ℕ) : ℤ) =
              (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) - ((2 * q + 1 : ℕ) : ℤ) := by
            have : (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) =
                ((((s - 1 : ℕ) : ℤ) + (d' : ℤ)) - ((2 * q + 1 : ℕ) : ℤ)) + ((2 * q + 1 : ℕ) : ℤ) := by ring
            have hnn2 : (0 : ℤ) ≤ (((s - 1 : ℕ) : ℤ) + (d' : ℤ)) - ((2 * q + 1 : ℕ) : ℤ) := by omega
            conv_lhs => rw [this, Int.add_emod_right, Int.emod_eq_of_lt hnn2 hlt2]
          rw [Int.emod_eq_of_lt (by omega) h1, hmod2] at hm; omega
      refine ⟨d - (s + k - 1), by omega, ?_⟩
      rw [zShift_add, hza]; congr 1; omega
    · rintro ⟨t, ht, rfl⟩ x hx
      obtain ⟨i, hi, rfl⟩ := (mem_cycInt_iff q L0 x (k + 1)).mp (hA_sub hx)
      have hi_mem : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hx⟩
      have hi_lo : imin ≤ i := Finset.min'_le idxSet i hi_mem
      have hi_hi : i ≤ imax := Finset.le_max' idxSet i hi_mem
      rw [g0PowAdj_iff_zShift]
      refine ⟨(s + k - 1) + t - (i - imin), by omega, by omega, ?_⟩
      dsimp only [a, s, L0]; simp only [zShift_add]
      apply congrArg (zShift (2 * q + 1) (by omega) y0)
      have hge1 : i - imin ≤ (imax - imin + 1 + k - 1) + t := by omega
      have hge2 : 1 ≤ imax - imin + 1 + k := by omega
      rw [Nat.cast_sub hge1, Nat.cast_add, Nat.cast_sub hge2, Nat.cast_sub hi_lo,
        Nat.cast_add, Nat.cast_add]; push_cast; ring
  have hA_eq : A = cycInt q a s := by
    ext x; rw [hmaxA x, hB_eq, mem_cycInt_iff]
    constructor
    · intro hall
      have hxA : x ∈ A := (hmaxA x).mpr (by rw [hB_eq]; exact hall)
      obtain ⟨i, hi, rfl⟩ := (mem_cycInt_iff q L0 x (k + 1)).mp (hA_sub hxA)
      have hi_mem : i ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hxA⟩
      have hi_lo : imin ≤ i := Finset.min'_le idxSet i hi_mem
      have hi_hi : i ≤ imax := Finset.le_max' idxSet i hi_mem
      refine ⟨i - imin, by omega, ?_⟩
      dsimp only [a, L0]; simp only [zShift_add]
      apply congrArg (zShift (2 * q + 1) (by omega) y0)
      rw [Nat.cast_sub hi_lo]; ring
    · rintro ⟨i, hi, rfl⟩ y hy
      obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q _ y (k + 2 - s)).mp hy
      rw [g0PowAdj_iff_zShift]
      refine ⟨(s + k - 1) + t - i, by omega, by omega, ?_⟩
      dsimp only [a, s, L0]; simp only [zShift_add]
      apply congrArg (zShift (2 * q + 1) (by omega) y0)
      have h1 : i ≤ (imax - imin + 1 + k - 1) + t := by omega
      have h2 : 1 ≤ imax - imin + 1 + k := by omega
      rw [Nat.cast_sub h1, Nat.cast_add, Nat.cast_sub h2]; push_cast; ring
  exact ⟨a, s, by omega, by omega, hA_eq, hB_eq⟩

/-- **Lemma A1.2(1) (`V83` — Exact Level `0 ≤ k ≤ q` Interval Classification):**
    For every `q ≥ 2` and every `0 ≤ k ≤ q`, `G_k(q)` consists precisely of the `(k+1)(2q+1)`
    interval vertices `v_k(a, s)` (`a ∈ Fin (2q+1)`, `1 ≤ s ≤ k+1`), uniquely characterized by
    `𝒯_k = [a, a + s - 1]` and `𝒰_k = [a + s + k - 1, a + 2k]`, with exact adjacency
    `v_k(a, s) → v_k(a', s') ↔ [a, a + s - 1] ⊆ [a' - 2, a' + s' - 2]`! -/
theorem hostTower_level_le_q_interval_structure {q : ℕ} (hq : 2 ≤ q) :
    ∀ k : ℕ, k ≤ q →
      -- (a) Every `w ∈ G_k(q)` is an interval vertex `(a, s)` with `1 ≤ s ≤ k + 1`
      (∀ w : Fin (activeHostTower q k).1,
        ∃ (a : Fin (2 * q + 1)) (s : ℕ), 1 ≤ s ∧ s ≤ k + 1 ∧
          hostProjT q k w = cycInt q a s ∧
          hostProjU q k w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s)) ∧
      -- (b) Existence of every `(a, s)` with `1 ≤ s ≤ k + 1`
      (∀ (a : Fin (2 * q + 1)) (s : ℕ), 1 ≤ s → s ≤ k + 1 →
        ∃ w : Fin (activeHostTower q k).1,
          hostProjT q k w = cycInt q a s ∧
          hostProjU q k w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s)) ∧
      -- (c) Uniqueness (`hostProjT` injective on `G_k(q)`)
      (∀ u v : Fin (activeHostTower q k).1, hostProjT q k u = hostProjT q k v → u = v) ∧
      -- (d) Exact adjacency criterion in terms of `hostProjT`
      (∀ u v : Fin (activeHostTower q k).1,
        ∀ (a a' : Fin (2 * q + 1)) (s s' : ℕ), 1 ≤ s → s ≤ k + 1 → 1 ≤ s' → s' ≤ k + 1 →
        hostProjT q k u = cycInt q a s → hostProjT q k v = cycInt q a' s' →
        ((activeHostTower q k).2.adj u v = true ↔
          cycInt q a s ⊆ cycInt q (zShift (2 * q + 1) (by omega) a' (-2)) (s' + 1))) := by
  have hd := hostTower_diamond_and_exact_G0m_projection hq
  -- Helper: Part (a) already holds for ALL `k ≤ q` directly from `maxG0Pow_is_cycInt`!
  have hPartA : ∀ k ≤ q, ∀ w : Fin (activeHostTower q k).1,
      ∃ (a : Fin (2 * q + 1)) (s : ℕ), 1 ≤ s ∧ s ≤ k + 1 ∧
        hostProjT q k w = cycInt q a s ∧
        hostProjU q k w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s) :=
    fun k hk w => maxG0Pow_is_cycInt hq hk _ _ (hd.2.2.1 k w).1 (hd.2.2.1 k w).2.1
      ((hd.2.2.2 k (by omega) w).1) ((hd.2.2.2 k (by omega) w).2)
  intro k; induction k with
  | zero =>
      intro _
      refine ⟨hPartA 0 (by omega), fun a s hs1 hsk => ?_, fun u v h => ?_, fun u v a a' s s' hs1 hsk hs'1 hs'k hu hv => ?_⟩
      · have hs_eq : s = 1 := by omega
        subst hs_eq
        refine ⟨a, ?_, ?_⟩
        · change ({a} : Finset _) = cycInt q a 1
          ext x; simp only [Finset.mem_singleton, mem_cycInt_iff]
          exact ⟨fun h => ⟨0, by omega, by rw [h, Nat.cast_zero, zShift_zero]⟩, fun ⟨t, ht, h⟩ => by
            have ht0 : t = 0 := (by omega); subst ht0; rw [h, Nat.cast_zero, zShift_zero]⟩
        · change ({a} : Finset _) = cycInt q (zShift (2 * q + 1) (by omega) a ((1 + 0 - 1 : ℕ) : ℤ)) 1
          ext x; simp only [Finset.mem_singleton, mem_cycInt_iff]
          exact ⟨fun h => ⟨0, by omega, by rw [h]; simp [zShift_zero]⟩, fun ⟨t, ht, h⟩ => by
            have ht0 : t = 0 := (by omega); subst ht0; rw [h]; simp [zShift_zero]⟩
      · exact Finset.singleton_injective h
      · have hs_eq : s = 1 := by omega
        have hs'_eq : s' = 1 := by omega
        subst hs_eq; subst hs'_eq
        have hua : u = a := by
          have : u ∈ cycInt q a 1 := hu ▸ Finset.mem_singleton_self u
          obtain ⟨t, ht, h⟩ := (mem_cycInt_iff q a u 1).mp this
          have ht0 : t = 0 := (by omega); subst ht0; rwa [Nat.cast_zero, zShift_zero] at h
        have hva' : v = a' := by
          have : v ∈ cycInt q a' 1 := hv ▸ Finset.mem_singleton_self v
          obtain ⟨t, ht, h⟩ := (mem_cycInt_iff q a' v 1).mp this
          have ht0 : t = 0 := (by omega); subst ht0; rwa [Nat.cast_zero, zShift_zero] at h
        subst hua; subst hva'
        let u0 : Fin (2 * q + 1) := u
        let v0 : Fin (2 * q + 1) := v
        change (g0Circ q).adj u0 v0 = true ↔ cycInt q u0 1 ⊆ cycInt q (zShift (2 * q + 1) (by omega) v0 (-2)) 2
        rw [g0Circ_adj_iff_zShift hq u0 v0, cycInt_subset_iff q u0 _ le_rfl (by omega)]
        constructor
        · rintro (rfl | rfl)
          · refine ⟨1, by omega, ?_⟩; rw [zShift_add, zShift_add, show (1 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
          · refine ⟨0, by omega, ?_⟩; rw [zShift_add, zShift_add, show (2 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
        · rintro ⟨d, hd2, hdu⟩
          have : d = 0 ∨ d = 1 := by omega
          rcases this with rfl | rfl
          · right; rw [hdu, zShift_add, zShift_add, show (-2 : ℤ) + (((0 : ℕ) : ℤ) + 2) = 0 by ring, zShift_zero]
          · left; rw [hdu, zShift_add, zShift_add, show (-2 : ℤ) + (((1 : ℕ) : ℤ) + 1) = 0 by ring, zShift_zero]
  | succ k ih =>
      intro hk1
      obtain ⟨ihA, ihB, ihC, ihD⟩ := ih (by omega)
      -- Helper: on level `k`, `𝒰_k(y) ⊆ [a + s + k, a + 2k + 2]` iff `[a, a + s - 1] ⊆ [a' - 2, a' + s' - 2]`!
      have hU_equiv : ∀ (a a' : Fin (2 * q + 1)) (s s' : ℕ),
          1 ≤ s → s ≤ k + 2 → 1 ≤ s' → s' ≤ k + 1 →
          (cycInt q (zShift (2 * q + 1) (by omega) a' ((s' + k - 1 : ℕ) : ℤ)) (k + 2 - s') ⊆
            cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s) ↔
           cycInt q a s ⊆ cycInt q (zShift (2 * q + 1) (by omega) a' (-2)) (s' + 1)) := by
        intro a a' s s' hs1 hsk hs'1 hs'k
        rw [cycInt_subset_iff q _ _ (by omega) (by omega), cycInt_subset_iff q _ _ hs1 (by omega)]
        constructor
        · rintro ⟨d, hds, hda⟩
          -- `a' + (s' + k - 1) = a + (s + k) + d`, so `a - (a' - 2) = s' + 1 - s - d`!
          refine ⟨(s' + 1) - s - d, by omega, ?_⟩
          rw [zShift_add] at hda ⊢
          have heq : zShift (2 * q + 1) (by omega) a (((s + k : ℕ) : ℤ) + (d : ℤ) - ((s' + k - 1 : ℕ) : ℤ)) = a' := by
            rw [show ((s + k : ℕ) : ℤ) + (d : ℤ) - ((s' + k - 1 : ℕ) : ℤ) =
              (((s + k : ℕ) : ℤ) + (d : ℤ)) + (-((s' + k - 1 : ℕ) : ℤ)) by ring,
              ← zShift_add, ← hda, zShift_add]; simp [zShift_zero]
          rw [← heq, zShift_add]; conv_lhs => rw [← zShift_zero (2 * q + 1) (by omega) a]
          rw [zShift_eq_iff]; congr 1; omega
        · rintro ⟨e, hes, hea⟩
          -- `a = a' - 2 + e`, so `a' + (s' + k - 1) = a + (s + k) + ((s' + 1) - s - e)`!
          refine ⟨(s' + 1) - s - e, by omega, ?_⟩
          rw [hea, zShift_add, zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega
      -- Helper: characterize `activeLeft` and `activeRight` of ANY `w ∈ G_{k+1}` by its `(a, s)`!
      have hLR_char : ∀ (w : Fin (activeHostTower q (k + 1)).1) (a : Fin (2 * q + 1)) (s : ℕ),
          1 ≤ s → s ≤ k + 2 → hostProjT q (k + 1) w = cycInt q a s →
          hostProjU q (k + 1) w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s) →
          (∀ x : Fin (activeHostTower q k).1,
            x ∈ activeLeft (activeHostTower q k).2 w ↔ hostProjT q k x ⊆ cycInt q a s) ∧
          (∀ y : Fin (activeHostTower q k).1,
            y ∈ activeRight (activeHostTower q k).2 w ↔
              hostProjU q k y ⊆ cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s)) := by
        intro w a s hs1 hsk hTw hUw
        constructor
        · intro x; constructor
          · intro hx z hz; rw [← hTw]; exact Finset.mem_biUnion.mpr ⟨x, hx, hz⟩
          · intro hsub
            rw [actL_eq_inCommon (activeHostTower q k).2 w, mem_inCommon]
            intro y hy
            obtain ⟨b, r, hr1, hrk, hTx, _⟩ := ihA x
            obtain ⟨a', s', hs'1, hs'k, hTy, hUy⟩ := ihA y
            have hUy_sub : hostProjU q k y ⊆ hostProjU q (k + 1) w := fun z hz =>
              Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
            rw [hUy, hUw] at hUy_sub
            have ha_sub := (hU_equiv a a' s s' hs1 hsk hs'1 hs'k).mp hUy_sub
            exact (ihD x y b a' r s' hr1 hrk hs'1 hs'k hTx hTy).mpr ((hTx ▸ hsub).trans ha_sub)
        · intro y; constructor
          · intro hy z hz; rw [← hUw]; exact Finset.mem_biUnion.mpr ⟨y, hy, hz⟩
          · intro hsub
            rw [actR_eq_outCommon (activeHostTower q k).2 w, mem_outCommon]
            intro x hx
            obtain ⟨b, r, hr1, hrk, hTx, _⟩ := ihA x
            obtain ⟨a', s', hs'1, hs'k, hTy, hUy⟩ := ihA y
            have hTx_sub : hostProjT q k x ⊆ cycInt q a s := fun z hz => by
              rw [← hTw]; exact Finset.mem_biUnion.mpr ⟨x, hx, hz⟩
            rw [hUy] at hsub
            have ha_sub := (hU_equiv a a' s s' hs1 hsk hs'1 hs'k).mp hsub
            exact (ihD x y b a' r s' hr1 hrk hs'1 hs'k hTx hTy).mpr ((hTx ▸ hTx_sub).trans ha_sub)
      -- Now prove (b), (c), (d) at level `k + 1`!
      have hPartC : ∀ u v : Fin (activeHostTower q (k + 1)).1, hostProjT q (k + 1) u = hostProjT q (k + 1) v → u = v := by
        intro u v hT
        obtain ⟨a, s, hs1, hsk, hTu, hUu⟩ := hPartA (k + 1) hk1 u
        have hTv : hostProjT q (k + 1) v = cycInt q a s := hT.symm.trans hTu
        have hUv : hostProjU q (k + 1) v = hostProjU q (k + 1) u := by
          ext y; rw [(hd.2.2.2 (k + 1) (by omega) v).2, (hd.2.2.2 (k + 1) (by omega) u).2, hT]
        have hLu := (hLR_char u a s hs1 hsk hTu (by simpa using hUu)).1
        have hLv := (hLR_char v a s hs1 hsk hTv (by simpa [hUv] using hUu)).1
        apply act_ext_left (activeHostTower q k).2
        ext x; rw [hLu, hLv]
      have hPartB : ∀ (a : Fin (2 * q + 1)) (s : ℕ), 1 ≤ s → s ≤ k + 2 →
          ∃ w : Fin (activeHostTower q (k + 1)).1,
            hostProjT q (k + 1) w = cycInt q a s ∧
            hostProjU q (k + 1) w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s) := by
        intro a s hs1 hsk
        let T : Finset (Fin (activeHostTower q k).1) := Finset.univ.filter fun x => hostProjT q k x ⊆ cycInt q a s
        let U : Finset (Fin (activeHostTower q k).1) :=
          Finset.univ.filter fun y => hostProjU q k y ⊆ cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s)
        have hT_ne : T.Nonempty := by
          obtain ⟨x, hTx, _⟩ := ihB a 1 le_rfl (by omega)
          refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          rw [hTx, cycInt_subset_iff q a a le_rfl (by omega)]; exact ⟨0, by omega, (zShift_zero _ _ a).symm⟩
        have hU_ne : U.Nonempty := by
          by_cases hs_eq : s = 1
          · obtain ⟨y, _, hUy⟩ := ihB (zShift (2 * q + 1) (by omega) a 1) 1 le_rfl (by omega)
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [hUy, zShift_add, cycInt_subset_iff q _ _ (by omega) (by omega)]
            refine ⟨0, by omega, ?_⟩
            rw [Nat.cast_zero, zShift_zero, hs_eq]; congr 1; omega
          · obtain ⟨y, _, hUy⟩ := ihB (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)
            refine ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            rw [hUy, zShift_add, cycInt_subset_iff q _ _ (by omega) (by omega)]
            refine ⟨0, by omega, ?_⟩
            rw [Nat.cast_zero, zShift_zero]; congr 1; omega
        have hpair_adj : ∀ x ∈ T, ∀ y ∈ U, (activeHostTower q k).2.adj x y = true := fun x hx y hy => by
          obtain ⟨b, r, hr1, hrk, hTx, _⟩ := ihA x
          obtain ⟨a', s', hs'1, hs'k, hTy, hUy⟩ := ihA y
          have h1 := (Finset.mem_filter.mp hx).2; rw [hTx] at h1
          have h2 := (Finset.mem_filter.mp hy).2; rw [hUy] at h2
          exact (ihD x y b a' r s' hr1 hrk hs'1 hs'k hTx hTy).mpr
            (h1.trans ((hU_equiv a a' s s' hs1 hsk hs'1 hs'k).mp h2))
        have hU_eq : U = outCommon (activeHostTower q k).2 T := by
          ext y; rw [mem_outCommon]
          constructor
          · exact fun hy x hx => hpair_adj x hx y hy
          · intro hall
            obtain ⟨a', s', hs'1, hs'k, hTy, hUy⟩ := ihA y
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hUy, hU_equiv a a' s s' hs1 hsk hs'1 hs'k]
            -- Every singleton `v_k(c, 1)` for `c ∈ cycInt q a s` lies in `T`, so `c ∈ [a' - 2, a' + s' - 2]`!
            intro c hc
            obtain ⟨x, hTx, _⟩ := ihB c 1 le_rfl (by omega)
            have hxT : x ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [hTx]; intro z hz; obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q c z 1).mp hz
              have ht0 : t = 0 := (by omega); subst ht0; rwa [Nat.cast_zero, zShift_zero]⟩
            have hadj := (ihD x y c a' 1 s' le_rfl (by omega) hs'1 hs'k hTx hTy).mp (hall x hxT)
            exact hadj ((mem_cycInt_iff q c c 1).mpr ⟨0, by omega, (zShift_zero _ _ c).symm⟩)
        have hT_eq : T = inCommon (activeHostTower q k).2 U := by
          ext x; rw [mem_inCommon]
          constructor
          · exact fun hx y hy => hpair_adj x hx y hy
          · intro hall
            obtain ⟨b, r, hr1, hrk, hTx, _⟩ := ihA x
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rw [hTx]
            -- Check against two extreme witnesses in `U`:
            -- (i) `y_R := v_k(a + 2, max 1 (s - 1))` (if `s ≥ 2`, `a' = a + 2, s' = s - 1`, so `[a'-2, a'+s'-2] = [a, a + s - 1]`!!);
            -- (ii) if `s = 1`: `y_1 := v_k(a + 1, 1)` gives `[a - 1, a]` and `y_2 := v_k(a + 2, 1)` gives `[a, a + 1]`, intersection `{a}`!
            by_cases hs_eq : s = 1
            · subst hs_eq
              obtain ⟨y1, hTy1, hUy1⟩ := ihB (zShift (2 * q + 1) (by omega) a 1) 1 le_rfl (by omega)
              obtain ⟨y2, hTy2, hUy2⟩ := ihB (zShift (2 * q + 1) (by omega) a 2) 1 le_rfl (by omega)
              have hy1U : y1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hUy1, zShift_add, cycInt_subset_iff q _ _ (by omega) (by omega)]
                exact ⟨0, by omega, by rw [Nat.cast_zero, zShift_zero]; congr 1; omega⟩⟩
              have hy2U : y2 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hUy2, zShift_add, cycInt_subset_iff q _ _ (by omega) (by omega)]
                exact ⟨1, by omega, by rw [zShift_add]; congr 1; omega⟩⟩
              have hsub1 := (ihD x y1 b _ r 1 hr1 hrk le_rfl (by omega) hTx hTy1).mp (hall y1 hy1U)
              have hsub2 := (ihD x y2 b _ r 1 hr1 hrk le_rfl (by omega) hTx hTy2).mp (hall y2 hy2U)
              intro z hz
              have hz1 := hsub1 hz; have hz2 := hsub2 hz
              obtain ⟨t1, ht1, hz1e⟩ := (mem_cycInt_iff q _ z 2).mp hz1
              obtain ⟨t2, ht2, hz2e⟩ := (mem_cycInt_iff q _ z 2).mp hz2
              rw [zShift_add, zShift_add] at hz1e hz2e
              have hm := (zShift_eq_iff (2 * q + 1) (by omega) a _ _).mp (hz1e.symm.trans hz2e)
              have ht1c : t1 = 0 ∨ t1 = 1 := by omega
              have ht2c : t2 = 0 ∨ t2 = 1 := by omega
              have hza : z = a := by
                rcases ht1c with rfl | rfl <;> rcases ht2c with rfl | rfl
                · rw [show (1 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (-1 : ℤ) by ring,
                      show (2 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (0 : ℤ) by ring] at hm
                  have : (-1 : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (2 * q : ℤ) := by
                    have : (-1 : ℤ) = (2 * q : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by omega
                    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                  rw [this, Int.zero_emod] at hm; omega
                · rw [show (1 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (-1 : ℤ) by ring,
                      show (2 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = (1 : ℤ) by ring] at hm
                  have : (-1 : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (2 * q : ℤ) := by
                    have : (-1 : ℤ) = (2 * q : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by omega
                    rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                  rw [this, Int.emod_eq_of_lt (by omega) (by omega)] at hm; omega
                · rw [hz1e, show (1 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
                · rw [hz1e, show (1 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
              rw [hza, mem_cycInt_iff]; exact ⟨0, by omega, (zShift_zero _ _ a).symm⟩
            · obtain ⟨y, hTy, hUy⟩ := ihB (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)
              have hyU : y ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [hUy, zShift_add, cycInt_subset_iff q _ _ (by omega) (by omega)]
                exact ⟨0, by omega, by rw [Nat.cast_zero, zShift_zero]; congr 1; omega⟩⟩
              have hsub := (ihD x y b _ r (s - 1) hr1 hrk (by omega) (by omega) hTx hTy).mp (hall y hyU)
              rw [zShift_add, show (2 : ℤ) + (-2) = 0 by ring, zShift_zero, show s - 1 + 1 = s by omega] at hsub
              exact hsub
        let w : Fin (activeHostTower q (k + 1)).1 := activeMk (activeHostTower q k).2 ⟨(T, U), ⟨hU_eq, hT_eq⟩, hT_ne, hU_ne⟩
        have hTw : hostProjT q (k + 1) w = cycInt q a s := by
          change (activeLeft _ w).biUnion (hostProjT q k) = cycInt q a s
          rw [show activeLeft _ w = T from actL_mk _ _]
          ext c; simp only [Finset.mem_biUnion]
          constructor
          · rintro ⟨x, hxT, hcx⟩; exact (Finset.mem_filter.mp hxT).2 hcx
          · intro hc
            obtain ⟨x, hTx, _⟩ := ihB c 1 le_rfl (by omega)
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [hTx]; intro z hz; obtain ⟨t, ht, rfl⟩ := (mem_cycInt_iff q c z 1).mp hz
              have ht0 : t = 0 := by omega
              subst ht0; rwa [Nat.cast_zero, zShift_zero]
            · rw [hTx, mem_cycInt_iff]; exact ⟨0, by omega, (zShift_zero _ _ c).symm⟩
        have hUw : hostProjU q (k + 1) w = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s) := by
          obtain ⟨a', s', hs'1, hs'k, hTw', hUw'⟩ := hPartA (k + 1) hk1 w
          have hsame : cycInt q a s = cycInt q a' s' := hTw.symm.trans hTw'
          have hcard : s = s' := by
            have := congrArg Finset.card hsame
            rw [cycInt_card q a (by omega), cycInt_card q a' (by omega)] at this; exact this
          subst hcard
          have ha_eq : a = a' := by
            have h1 := (cycInt_subset_iff q a a' hs1 (by omega)).mp hsame.subset
            obtain ⟨d, hd, hda⟩ := h1; have hd0 : d = 0 := by omega
            subst hd0; rw [Nat.cast_zero, zShift_zero] at hda; exact hda
          subst ha_eq; simpa using hUw'
        exact ⟨w, hTw, hUw⟩
      have hPartD : ∀ u v : Fin (activeHostTower q (k + 1)).1,
          ∀ (a a' : Fin (2 * q + 1)) (s s' : ℕ), 1 ≤ s → s ≤ k + 2 → 1 ≤ s' → s' ≤ k + 2 →
          hostProjT q (k + 1) u = cycInt q a s → hostProjT q (k + 1) v = cycInt q a' s' →
          ((activeHostTower q (k + 1)).2.adj u v = true ↔
            cycInt q a s ⊆ cycInt q (zShift (2 * q + 1) (by omega) a' (-2)) (s' + 1)) := by
        intro u v a a' s s' hs1 hsk hs'1 hs'k hTu hTv
        have hUu : hostProjU q (k + 1) u = cycInt q (zShift (2 * q + 1) (by omega) a ((s + k : ℕ) : ℤ)) (k + 3 - s) := by
          obtain ⟨w, hTw, hUw⟩ := hPartB a s hs1 hsk
          have : u = w := hPartC u w (hTu.trans hTw.symm); rwa [this]
        have hUv : hostProjU q (k + 1) v = cycInt q (zShift (2 * q + 1) (by omega) a' ((s' + k : ℕ) : ℤ)) (k + 3 - s') := by
          obtain ⟨w, hTw, hUw⟩ := hPartB a' s' hs'1 hs'k
          have : v = w := hPartC v w (hTv.trans hTw.symm); rwa [this]
        have hRu := (hLR_char u a s hs1 hsk hTu hUu).2
        have hLv := (hLR_char v a' s' hs'1 hs'k hTv hUv).1
        rw [hostAdj_succ_iff]
        constructor
        · rintro ⟨z, hz⟩
          obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
          rw [hRu] at hzU; rw [hLv] at hzT
          obtain ⟨c, t, ht1, htk, hTz, hUz⟩ := ihA z
          rw [hTz] at hzT; rw [hUz] at hzU
          have hsub1 := (hU_equiv a c s t hs1 hsk ht1 htk).mp hzU
          obtain ⟨d1, hd1, hda1⟩ := (cycInt_subset_iff q a _ hs1 (by omega)).mp hsub1
          obtain ⟨d2, hd2, hda2⟩ := (cycInt_subset_iff q c a' ht1 (by omega)).mp hzT
          rw [cycInt_subset_iff q a _ hs1 (by omega)]
          refine ⟨d1 + d2, by omega, ?_⟩
          rw [hda1, hda2, zShift_add, zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega
        · intro hsub
          obtain ⟨e, hes, hea⟩ := (cycInt_subset_iff q a _ hs1 (by omega)).mp hsub
          -- 3-case explicit witness `z = v_k(c, t) ∈ U(u) ∩ T(v)`:
          by_cases hs'le : s' ≤ k + 1
          · obtain ⟨z, hTz, hUz⟩ := ihB a' s' hs'1 hs'le
            refine ⟨z, Finset.mem_inter.mpr ⟨(hRu z).mpr ?_, (hLv z).mpr (hTz ▸ Subset.rfl)⟩⟩
            rw [hUz, hU_equiv a a' s s' hs1 hsk hs'1 hs'le]; exact hsub
          · have hs'_eq : s' = k + 2 := by omega
            by_cases he0 : e = 0
            · -- `a = a' - 2`: pick `z = v_k(a', k + 1)`!
              obtain ⟨z, hTz, hUz⟩ := ihB a' (k + 1) (by omega) le_rfl
              refine ⟨z, Finset.mem_inter.mpr ⟨(hRu z).mpr ?_, (hLv z).mpr ?_⟩⟩
              · rw [hUz, hU_equiv a a' s (k + 1) hs1 hsk (by omega) le_rfl, cycInt_subset_iff q a _ hs1 (by omega)]
                exact ⟨0, by omega, by rw [hea, he0]⟩
              · rw [hTz, cycInt_subset_iff q a' a' (by omega) (by omega)]
                exact ⟨0, by omega, (zShift_zero _ _ a').symm⟩
            · -- `e ≥ 1`: pick `z = v_k(a' + 1, k + 1)`!
              obtain ⟨z, hTz, hUz⟩ := ihB (zShift (2 * q + 1) (by omega) a' 1) (k + 1) (by omega) le_rfl
              refine ⟨z, Finset.mem_inter.mpr ⟨(hRu z).mpr ?_, (hLv z).mpr ?_⟩⟩
              · rw [hUz, hU_equiv a _ s (k + 1) hs1 hsk (by omega) le_rfl, cycInt_subset_iff q a _ hs1 (by omega)]
                refine ⟨e - 1, by omega, ?_⟩
                rw [hea, zShift_add, zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega
              · rw [hTz, cycInt_subset_iff q _ a' (by omega) (by omega)]
                exact ⟨1, by omega, rfl⟩
      exact ⟨hPartA (k + 1) hk1, hPartB, hPartC, hPartD⟩

/-- Unique interval vertex `intervalVert q hq k a s` in `G_k(q)` (`0 ≤ k ≤ q`, `1 ≤ s ≤ k + 1`). -/
noncomputable def intervalVert {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k + 1) :
    Fin (activeHostTower q k).1 :=
  Classical.choose ((hostTower_level_le_q_interval_structure hq k hk).2.1 a s hs1 hsk)

private lemma intervalVert_proj {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k + 1) :
    hostProjT q k (intervalVert hq hk a s hs1 hsk) = cycInt q a s ∧
    hostProjU q k (intervalVert hq hk a s hs1 hsk) =
      cycInt q (zShift (2 * q + 1) (by omega) a ((s + k - 1 : ℕ) : ℤ)) (k + 2 - s) :=
  Classical.choose_spec ((hostTower_level_le_q_interval_structure hq k hk).2.1 a s hs1 hsk)

private lemma intervalVert_unique {q k : ℕ} (hq : 2 ≤ q) (hk : k ≤ q)
    (w : Fin (activeHostTower q k).1) (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsk : s ≤ k + 1)
    (hTw : hostProjT q k w = cycInt q a s) :
    w = intervalVert hq hk a s hs1 hsk :=
  (hostTower_level_le_q_interval_structure hq k hk).2.2.1 w _ (hTw.trans (intervalVert_proj hq hk a s hs1 hsk).1.symm)

/-- Left-stepped shifted index `qAdd q m = q + m` with `qAdd q 0 = q` and
    `qAdd q (m + 1) = qAdd q m + 1` definitionally (preventing `Nat.add` vs `HAdd.hAdd`
    `whnf` unfolding inside `activeHostTower`). -/
def qAdd (q : ℕ) : ℕ → ℕ
  | 0 => q
  | m + 1 => qAdd q m + 1

private lemma qAdd_eq (q m : ℕ) : qAdd q m = q + m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [qAdd, ih, Nat.add_assoc]

/-- **Recursive Functorial Left-Shatter Subsets `W_{q + m} ⊆ V(G_{q + m}(q))` (`V83` Lemma A1.2(3)):**
    At `m = 0`: `W_q := { w ∈ G_q(q) : |𝒯_q(w)| ≤ q } = G_q(q) \ O_q(q + 1)`.
    At `m + 1`: `W_{q+m+1} := { w ∈ G_{q+m+1}(q) : T(w) ⊆ W_{q+m} ∧ (U(w) ∩ W_{q+m}).Nonempty }`. -/
noncomputable def shatterW (q : ℕ) (hq : 2 ≤ q) :
    ∀ m : ℕ, Finset (Fin (activeHostTower q (qAdd q m)).1)
  | 0 => Finset.univ.filter fun w => (hostProjT q q w).card ≤ q
  | m + 1 => Finset.univ.filter fun w =>
      activeLeft (activeHostTower q (qAdd q m)).2 w ⊆ shatterW q hq m ∧
      (activeRight (activeHostTower q (qAdd q m)).2 w ∩ shatterW q hq m).Nonempty

private lemma shatterW_isDownset {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ) (u v : Fin (activeHostTower q (qAdd q m)).1),
      v ∈ shatterW q hq m →
      (match m with
       | 0 => hostProjT q q u ⊆ hostProjT q q v
       | m' + 1 => activePolarityLe (activeHostTower q (qAdd q m')).2 u v) →
      u ∈ shatterW q hq m := by
  intro m; cases m with
  | zero =>
      intro u v hv hsub
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.card_le_card hsub).trans (Finset.mem_filter.mp hv).2⟩
  | succ m' =>
      intro u v hv hle
      obtain ⟨hvT, hvU⟩ := (Finset.mem_filter.mp hv).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle.trans hvT, ?_⟩
      obtain ⟨y, hy⟩ := hvU
      exact ⟨y, Finset.mem_inter.mpr ⟨(actPol_iff_right _ u v).mp hle (Finset.mem_inter.mp hy).1,
        (Finset.mem_inter.mp hy).2⟩⟩

private lemma hostCast_eq {q k m : ℕ} (h : k = m + 1) :
    Fin (activeHostTower q k).1 = Fin (activeHostTower q (m + 1)).1 := by
  rw [h]

private lemma hostProjT_mem_of_eq {q k m : ℕ} (h : k = m + 1)
    (u : Fin (activeHostTower q k).1) (c : Fin (2 * q + 1)) :
    c ∈ hostProjT q k u ↔
      ∃ z ∈ activeLeft (activeHostTower q m).2 (cast (hostCast_eq h) u), c ∈ hostProjT q m z := by
  subst h; exact Finset.mem_biUnion

private lemma hostProjU_mem_of_eq {q k m : ℕ} (h : k = m + 1)
    (u : Fin (activeHostTower q k).1) (c : Fin (2 * q + 1)) :
    c ∈ hostProjU q k u ↔
      ∃ z ∈ activeRight (activeHostTower q m).2 (cast (hostCast_eq h) u), c ∈ hostProjU q m z := by
  subst h; exact Finset.mem_biUnion

private lemma hostAdj_cast_right_iff {q k m : ℕ} (h : k = m + 1)
    (u : Fin (activeHostTower q k).1) (v : Fin (activeHostTower q (m + 1)).1) :
    (activeHostTower q k).2.adj u (cast (hostCast_eq h).symm v) = true ↔
      (activeRight (activeHostTower q m).2 (cast (hostCast_eq h) u) ∩
        activeLeft (activeHostTower q m).2 v).Nonempty := by
  subst h; exact hostAdj_succ_iff q m u v

private lemma hostAdj_cast_both_iff {q k m : ℕ} (h : k = m + 1)
    (u v : Fin (activeHostTower q (m + 1)).1) :
    (activeHostTower q k).2.adj (cast (hostCast_eq h).symm u) (cast (hostCast_eq h).symm v) = true ↔
      (activeRight (activeHostTower q m).2 u ∩ activeLeft (activeHostTower q m).2 v).Nonempty := by
  subst h; exact hostAdj_succ_iff q m u v

private lemma shatterW_downset_pol {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    {u v : Fin (activeHostTower q (qAdd q m)).1}
    (hv : v ∈ shatterW q hq m)
    (hle : ∀ {k : ℕ} (hk : qAdd q m = k + 1),
      activePolarityLe (activeHostTower q k).2 (cast (hostCast_eq hk) u) (cast (hostCast_eq hk) v)) :
    u ∈ shatterW q hq m := by
  cases m with
  | zero =>
      have hk : qAdd q 0 = (q - 1) + 1 := by simp [qAdd]; omega
      have hpol := hle hk
      have hTsub : hostProjT q q u ⊆ hostProjT q q v := fun x hx => by
        obtain ⟨a, ha, hxa⟩ := (hostProjT_mem_of_eq hk u x).mp hx
        exact (hostProjT_mem_of_eq hk v x).mpr ⟨a, hpol ha, hxa⟩
      exact shatterW_isDownset hq 0 u v hv hTsub
  | succ m' =>
      exact shatterW_isDownset hq (m' + 1) u v hv (hle rfl)

private noncomputable def activeLiftMk {n1 n0 : ℕ} (G1 : OrientedDigraph n1) (G0 : OrientedDigraph n0)
    (W : Finset (Fin n1)) (f : { x // x ∈ W } → Fin n0)
    (hf_adj : ∀ u v : { x // x ∈ W }, G1.adj u.1 v.1 = true → G0.adj (f u) (f v) = true)
    (w : Fin (activeCard G1))
    (hwT : activeLeft G1 w ⊆ W)
    (hwU : (activeRight G1 w ∩ W).Nonempty) :
    Fin (activeCard G0) :=
  let Timg : Finset (Fin n0) := (activeLeft G1 w).attach.image fun x => f ⟨x.1, hwT x.2⟩
  let U' := outCommon G0 Timg
  let T' := inCommon G0 U'
  have hTimg_sub : Timg ⊆ T' := fun a ha => mem_inCommon.mpr fun b hb => mem_outCommon.mp hb a ha
  have hUeq : U' = outCommon G0 T' := by
    ext b; constructor
    · intro hb; exact mem_outCommon.mpr fun a ha => mem_inCommon.mp ha b hb
    · intro hb; exact mem_outCommon.mpr fun a ha => mem_outCommon.mp hb a (hTimg_sub ha)
  have hTne : T'.Nonempty := by
    obtain ⟨x0, hx0⟩ := actL_ne G1 w
    exact ⟨f ⟨x0, hwT hx0⟩, hTimg_sub (Finset.mem_image.mpr ⟨⟨x0, hx0⟩, Finset.mem_attach _ _, rfl⟩)⟩
  have hUne : U'.Nonempty := by
    obtain ⟨y0, hy0⟩ := hwU
    obtain ⟨hy0U, hy0W⟩ := Finset.mem_inter.mp hy0
    refine ⟨f ⟨y0, hy0W⟩, mem_outCommon.mpr fun a ha => ?_⟩
    obtain ⟨⟨x, hxT⟩, _, rfl⟩ := Finset.mem_image.mp ha
    exact hf_adj ⟨x, hwT hxT⟩ ⟨y0, hy0W⟩ (act_complete G1 w hxT hy0U)
  activeMk G0 ⟨(T', U'), ⟨hUeq, rfl⟩, hTne, hUne⟩

private lemma activeLiftMk_left {n1 n0 : ℕ} (G1 : OrientedDigraph n1) (G0 : OrientedDigraph n0)
    (W : Finset (Fin n1)) (f : { x // x ∈ W } → Fin n0)
    (hf_adj : ∀ u v : { x // x ∈ W }, G1.adj u.1 v.1 = true → G0.adj (f u) (f v) = true)
    (w : Fin (activeCard G1)) (hwT : activeLeft G1 w ⊆ W) (hwU : (activeRight G1 w ∩ W).Nonempty) :
    activeLeft G0 (activeLiftMk G1 G0 W f hf_adj w hwT hwU) =
      inCommon G0 (outCommon G0 ((activeLeft G1 w).attach.image fun x => f ⟨x.1, hwT x.2⟩)) :=
  actL_mk G0 _

private lemma activeLiftMk_right {n1 n0 : ℕ} (G1 : OrientedDigraph n1) (G0 : OrientedDigraph n0)
    (W : Finset (Fin n1)) (f : { x // x ∈ W } → Fin n0)
    (hf_adj : ∀ u v : { x // x ∈ W }, G1.adj u.1 v.1 = true → G0.adj (f u) (f v) = true)
    (w : Fin (activeCard G1)) (hwT : activeLeft G1 w ⊆ W) (hwU : (activeRight G1 w ∩ W).Nonempty) :
    activeRight G0 (activeLiftMk G1 G0 W f hf_adj w hwT hwU) =
      outCommon G0 ((activeLeft G1 w).attach.image fun x => f ⟨x.1, hwT x.2⟩) :=
  actR_mk G0 _

private noncomputable def shatterHLiftBase {q : ℕ} (hq : 2 ≤ q) :
    { f : { w : Fin (activeHostTower q (qAdd q 0)).1 // w ∈ shatterW q hq 0 } →
          Fin (activeHostTower q (qAdd q 0 - 1)).1 //
      (∀ w : { w // w ∈ shatterW q hq 0 },
        f w ∈ activeRight (activeHostTower q (qAdd q 0 - 1)).2
          (cast (hostCast_eq (show qAdd q 0 = (qAdd q 0 - 1) + 1 by simp [qAdd]; omega)) w.1)) ∧
      (∀ u v : { w // w ∈ shatterW q hq 0 },
        (activeHostTower q (qAdd q 0)).2.adj u.1 v.1 = true →
        (activeHostTower q (qAdd q 0 - 1)).2.adj (f u) (f v) = true) } :=
  let hq1 : q = (q - 1) + 1 := by omega
  let f0 : { w : Fin (activeHostTower q q).1 // w ∈ shatterW q hq 0 } →
      Fin (activeHostTower q (q - 1)).1 := fun w =>
    let hEx := (hostTower_level_le_q_interval_structure hq q le_rfl).1 w.1
    let a := Classical.choose hEx
    let hEx2 := Classical.choose_spec hEx
    let s := Classical.choose hEx2
    let hsSpec := Classical.choose_spec hEx2
    have hsq : s ≤ q := by
      have hcard := (Finset.mem_filter.mp w.2).2
      rw [hsSpec.2.2.1, cycInt_card q a (by omega)] at hcard; exact hcard
    intervalVert hq (by omega : q - 1 ≤ q) (zShift (2 * q + 1) (by omega) a 1) s hsSpec.1 (by omega)
  ⟨f0,
    fun w => by
      have hEx := (hostTower_level_le_q_interval_structure hq q le_rfl).1 w.1
      set a := Classical.choose hEx
      set hEx2 := Classical.choose_spec hEx
      set s := Classical.choose hEx2
      have hsSpec := Classical.choose_spec hEx2
      have hsq : s ≤ q := by
        have hcard := (Finset.mem_filter.mp w.2).2
        rw [hsSpec.2.2.1, cycInt_card q a (by omega)] at hcard; exact hcard
      have hf_proj := intervalVert_proj hq (by omega : q - 1 ≤ q)
        (zShift (2 * q + 1) (by omega) a 1) s hsSpec.1 (by omega)
      have hTw : hostProjT q q w.1 = cycInt q a s := hsSpec.2.2.1
      change f0 w ∈ activeRight (activeHostTower q (q - 1)).2 (cast (hostCast_eq hq1) w.1)
      rw [actR_eq_outCommon (activeHostTower q (q - 1)).2 _, mem_outCommon]
      intro x hx
      obtain ⟨b, r, hr1, hrk, hTx, _⟩ := (hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).1 x
      have hTx_sub : hostProjT q (q - 1) x ⊆ hostProjT q q w.1 := fun c hc =>
        (hostProjT_mem_of_eq hq1 w.1 c).mpr ⟨x, hx, hc⟩
      rw [hTx, hTw] at hTx_sub
      have hsub2 : cycInt q b r ⊆ cycInt q (zShift (2 * q + 1) (by omega)
          (zShift (2 * q + 1) (by omega) a 1) (-2)) (s + 1) := by
        refine hTx_sub.trans ?_
        rw [zShift_add, cycInt_subset_iff q a _ hsSpec.1 (by omega)]
        exact ⟨1, by omega, by rw [zShift_add]; simp [zShift_zero]⟩
      exact ((hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).2.2.2
        x (f0 w) b (zShift (2 * q + 1) (by omega) a 1) r s hr1 hrk hsSpec.1 (by omega) hTx hf_proj.1).mpr hsub2,
    fun u v huv => by
      have hExu := (hostTower_level_le_q_interval_structure hq q le_rfl).1 u.1
      set au := Classical.choose hExu
      set su := Classical.choose (Classical.choose_spec hExu)
      have hsuSpec := Classical.choose_spec (Classical.choose_spec hExu)
      have hsu_q : su ≤ q := by
        have hc := (Finset.mem_filter.mp u.2).2; rw [hsuSpec.2.2.1, cycInt_card q au (by omega)] at hc; exact hc
      have hExv := (hostTower_level_le_q_interval_structure hq q le_rfl).1 v.1
      set av := Classical.choose hExv
      set sv := Classical.choose (Classical.choose_spec hExv)
      have hsvSpec := Classical.choose_spec (Classical.choose_spec hExv)
      have hsv_q : sv ≤ q := by
        have hc := (Finset.mem_filter.mp v.2).2; rw [hsvSpec.2.2.1, cycInt_card q av (by omega)] at hc; exact hc
      have hsub := ((hostTower_level_le_q_interval_structure hq q le_rfl).2.2.2
        u.1 v.1 au av su sv hsuSpec.1 hsuSpec.2.1 hsvSpec.1 hsvSpec.2.1 hsuSpec.2.2.1 hsvSpec.2.2.1).mp huv
      obtain ⟨d, hds, hda⟩ := (cycInt_subset_iff q au _ hsuSpec.1 (by omega)).mp hsub
      have hfu := (intervalVert_proj hq (by omega : q - 1 ≤ q) (zShift (2 * q + 1) (by omega) au 1) su hsuSpec.1 (by omega)).1
      have hfv := (intervalVert_proj hq (by omega : q - 1 ≤ q) (zShift (2 * q + 1) (by omega) av 1) sv hsvSpec.1 (by omega)).1
      refine ((hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).2.2.2
        (f0 u) (f0 v) _ _ su sv hsuSpec.1 (by omega) hsvSpec.1 (by omega) hfu hfv).mpr ?_
      rw [cycInt_subset_iff q _ _ hsuSpec.1 (by omega)]
      refine ⟨d, hds, ?_⟩
      rw [hda, zShift_add, zShift_add, zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega⟩

private noncomputable def hostLiftStepMk {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
         Fin (activeHostTower q (qAdd q m - 1)).1)
    (hf_adj : ∀ u v : { w // w ∈ shatterW q hq m },
      (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
      (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true)
    (w : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) }) :
    Fin (activeHostTower q ((qAdd q m - 1) + 1)).1 :=
  activeLiftMk (activeHostTower q (qAdd q m)).2 (activeHostTower q (qAdd q m - 1)).2
    (shatterW q hq m) f hf_adj w.1 (Finset.mem_filter.mp w.2).2.1 (Finset.mem_filter.mp w.2).2.2

private lemma hostLiftStepMk_left {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
         Fin (activeHostTower q (qAdd q m - 1)).1)
    (hf_adj : ∀ u v : { w // w ∈ shatterW q hq m },
      (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
      (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true)
    (w : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) }) :
    activeLeft (activeHostTower q (qAdd q m - 1)).2 (hostLiftStepMk hq m f hf_adj w) =
      inCommon (activeHostTower q (qAdd q m - 1)).2
        (outCommon (activeHostTower q (qAdd q m - 1)).2
          ((activeLeft (activeHostTower q (qAdd q m)).2 w.1).attach.image fun x =>
            f ⟨x.1, (Finset.mem_filter.mp w.2).2.1 x.2⟩)) :=
  activeLiftMk_left (activeHostTower q (qAdd q m)).2 (activeHostTower q (qAdd q m - 1)).2
    (shatterW q hq m) f hf_adj w.1 (Finset.mem_filter.mp w.2).2.1 (Finset.mem_filter.mp w.2).2.2

private lemma hostLiftStepMk_right {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
         Fin (activeHostTower q (qAdd q m - 1)).1)
    (hf_adj : ∀ u v : { w // w ∈ shatterW q hq m },
      (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
      (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true)
    (w : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) }) :
    activeRight (activeHostTower q (qAdd q m - 1)).2 (hostLiftStepMk hq m f hf_adj w) =
      outCommon (activeHostTower q (qAdd q m - 1)).2
        ((activeLeft (activeHostTower q (qAdd q m)).2 w.1).attach.image fun x =>
          f ⟨x.1, (Finset.mem_filter.mp w.2).2.1 x.2⟩) :=
  activeLiftMk_right (activeHostTower q (qAdd q m)).2 (activeHostTower q (qAdd q m - 1)).2
    (shatterW q hq m) f hf_adj w.1 (Finset.mem_filter.mp w.2).2.1 (Finset.mem_filter.mp w.2).2.2

private lemma mem_shatterW_succ {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    w ∈ shatterW q hq (m + 1) ↔
      activeLeft (activeHostTower q (qAdd q m)).2 w ⊆ shatterW q hq m ∧
      (activeRight (activeHostTower q (qAdd q m)).2 w ∩ shatterW q hq m).Nonempty := by
  simp only [shatterW, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma shatterHLiftStep_mem {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
         Fin (activeHostTower q (qAdd q m - 1)).1)
    (hf_mem : ∀ w : { w // w ∈ shatterW q hq m },
      f w ∈ activeRight (activeHostTower q (qAdd q m - 1)).2
        (cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)) w.1))
    (hf_adj : ∀ u v : { w // w ∈ shatterW q hq m },
      (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
      (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true)
    (w : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) }) :
    cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)).symm
        (hostLiftStepMk hq m f hf_adj w) ∈
      activeRight (activeHostTower q (qAdd q m)).2 w.1 := by
  have hm1 : qAdd q m = (qAdd q m - 1) + 1 := by rw [qAdd_eq]; omega
  have hwT := ((mem_shatterW_succ hq m w.1).mp w.2).1
  rw [actR_eq_outCommon (activeHostTower q (qAdd q m)).2 w.1, mem_outCommon]
  intro x hx
  rw [hostAdj_cast_right_iff hm1 x (hostLiftStepMk hq m f hf_adj w)]
  refine ⟨f ⟨x, hwT hx⟩, Finset.mem_inter.mpr ⟨hf_mem ⟨x, hwT hx⟩, ?_⟩⟩
  rw [hostLiftStepMk_left]
  exact mem_inCommon.mpr fun b hb => mem_outCommon.mp hb _
    (Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩)

private lemma shatterHLiftStep_adj {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
         Fin (activeHostTower q (qAdd q m - 1)).1)
    (hf_adj : ∀ u v : { w // w ∈ shatterW q hq m },
      (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
      (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true)
    (u v : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) })
    (huv : (activeHostTower q (qAdd q (m + 1))).2.adj u.1 v.1 = true) :
    (activeHostTower q (qAdd q m)).2.adj
      (cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)).symm
        (hostLiftStepMk hq m f hf_adj u))
      (cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)).symm
        (hostLiftStepMk hq m f hf_adj v)) = true := by
  have hm1 : qAdd q m = (qAdd q m - 1) + 1 := by rw [qAdd_eq]; omega
  obtain ⟨z, hz⟩ := (hostAdj_succ_iff q (qAdd q m) u.1 v.1).mp huv
  obtain ⟨hzUu, hzTv⟩ := Finset.mem_inter.mp hz
  have huT := ((mem_shatterW_succ hq m u.1).mp u.2).1
  have hvT := ((mem_shatterW_succ hq m v.1).mp v.2).1
  have hzW : z ∈ shatterW q hq m := hvT hzTv
  rw [hostAdj_cast_both_iff hm1 (hostLiftStepMk hq m f hf_adj u) (hostLiftStepMk hq m f hf_adj v),
    hostLiftStepMk_right, hostLiftStepMk_left]
  refine ⟨f ⟨z, hzW⟩, Finset.mem_inter.mpr ⟨mem_outCommon.mpr fun a ha => ?_,
    mem_inCommon.mpr fun b hb => mem_outCommon.mp hb _
      (Finset.mem_image.mpr ⟨⟨z, hzTv⟩, Finset.mem_attach _ _, rfl⟩)⟩⟩
  obtain ⟨⟨x, hxT⟩, _, rfl⟩ := Finset.mem_image.mp ha
  exact hf_adj ⟨x, huT hxT⟩ ⟨z, hzW⟩ (act_complete (activeHostTower q (qAdd q m)).2 u.1 hxT hzUu)

private noncomputable def shatterHLiftStep {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (prev : { f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
                  Fin (activeHostTower q (qAdd q m - 1)).1 //
              (∀ w : { w // w ∈ shatterW q hq m },
                f w ∈ activeRight (activeHostTower q (qAdd q m - 1)).2
                  (cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)) w.1)) ∧
              (∀ u v : { w // w ∈ shatterW q hq m },
                (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
                (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true) }) :
    { f : { w : Fin (activeHostTower q (qAdd q (m + 1))).1 // w ∈ shatterW q hq (m + 1) } →
          Fin (activeHostTower q (qAdd q (m + 1) - 1)).1 //
      (∀ w : { w // w ∈ shatterW q hq (m + 1) },
        f w ∈ activeRight (activeHostTower q (qAdd q (m + 1) - 1)).2
          (cast (hostCast_eq (show qAdd q (m + 1) = (qAdd q (m + 1) - 1) + 1 by rw [qAdd_eq]; omega)) w.1)) ∧
      (∀ u v : { w // w ∈ shatterW q hq (m + 1) },
        (activeHostTower q (qAdd q (m + 1))).2.adj u.1 v.1 = true →
        (activeHostTower q (qAdd q (m + 1) - 1)).2.adj (f u) (f v) = true) } :=
  ⟨fun w => cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)).symm
      (hostLiftStepMk hq m prev.1 prev.2.2 w),
   fun w => shatterHLiftStep_mem hq m prev.1 prev.2.1 prev.2.2 w,
   fun u v huv => shatterHLiftStep_adj hq m prev.1 prev.2.2 u v huv⟩

/-- **4-Line Functorial Lift `h_{q + m} : W_{q + m} → G_{q + m - 1}(q)` (`V83` Lemma A1.2(2–3)):**
    Simultaneously constructs `h_{q+m}` and proves BOTH:
    (i) `h_{q+m}(w) ∈ activeRight (G_{q+m-1}) w`, AND
    (ii) `u → v ⇒ h_{q+m}(u) → h_{q+m}(v)` for all `u, v ∈ W_{q+m}`! -/
noncomputable def shatterHLift {q : ℕ} (hq : 2 ≤ q) :
    ∀ m : ℕ,
      { f : { w : Fin (activeHostTower q (qAdd q m)).1 // w ∈ shatterW q hq m } →
            Fin (activeHostTower q (qAdd q m - 1)).1 //
        (∀ w : { w // w ∈ shatterW q hq m },
          f w ∈ activeRight (activeHostTower q (qAdd q m - 1)).2
            (cast (hostCast_eq (show qAdd q m = (qAdd q m - 1) + 1 by rw [qAdd_eq]; omega)) w.1)) ∧
        (∀ u v : { w // w ∈ shatterW q hq m },
          (activeHostTower q (qAdd q m)).2.adj u.1 v.1 = true →
          (activeHostTower q (qAdd q m - 1)).2.adj (f u) (f v) = true) }
  | 0 => shatterHLiftBase hq
  | m + 1 => shatterHLiftStep hq m (shatterHLift hq m)

/-- Package `shatterHLift` as an explicit `DigraphHom (inducedSub G_{q+m} W_{q+m}) G_{q+m-1}`! -/
noncomputable def shatterHHom {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    DigraphHom (inducedSub (activeHostTower q (qAdd q m)).2 (shatterW q hq m))
      (activeHostTower q (qAdd q m - 1)).2 where
  map i := (shatterHLift hq m).1 ((shatterW q hq m).equivFin.symm i)
  map_adj _ _ hij := (shatterHLift hq m).2.2 _ _ hij

/-- Dual functorial homomorphism `h*_{q+m} : G_{q+m}[rev(W_{q+m})] → G_{q+m-1}`! -/
noncomputable def shatterHStarHom {q : ℕ} (hq : 2 ≤ q) (m : ℕ) :
    DigraphHom (inducedSub (activeHostTower q (qAdd q m)).2 ((shatterW q hq m).image (shatterRev q (qAdd q m))))
      (activeHostTower q (qAdd q m - 1)).2 where
  map i :=
    let x := (((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm i)
    have hrx : shatterRev q (qAdd q m) x.1 ∈ shatterW q hq m := by
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp x.2
      rw [← hwx, (shatterRev_isAnti q (qAdd q m)).1]; exact hw
    shatterRev q (qAdd q m - 1) ((shatterHLift hq m).1 ⟨shatterRev q (qAdd q m) x.1, hrx⟩)
  map_adj i j hij := by
    have hanti1 := shatterRev_isAnti q (qAdd q m)
    have hanti2 := shatterRev_isAnti q (qAdd q m - 1)
    have hrev_adj : (activeHostTower q (qAdd q m)).2.adj
        (shatterRev q (qAdd q m) ((((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm j).1))
        (shatterRev q (qAdd q m) ((((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm i).1)) = true := by
      rw [hanti1.2]; exact hij
    have hmem_j : shatterRev q (qAdd q m) ((((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm j).1) ∈
        shatterW q hq m := by
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp (((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm j).2
      rw [← hwx, hanti1.1]; exact hw
    have hmem_i : shatterRev q (qAdd q m) ((((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm i).1) ∈
        shatterW q hq m := by
      obtain ⟨w, hw, hwx⟩ := Finset.mem_image.mp (((shatterW q hq m).image (shatterRev q (qAdd q m))).equivFin.symm i).2
      rw [← hwx, hanti1.1]; exact hw
    have hlift := (shatterHLift hq m).2.2 ⟨_, hmem_j⟩ ⟨_, hmem_i⟩ hrev_adj
    dsimp only; rw [hanti2.2]; exact hlift

/-! ### Theorem A1.3 (`V83` — Master 7-Clause All-`q` Induction on `O_k(s)`, `W_k`, `rev(W_k)`, `M_k`) -/

/-- Recursive canonical orbit vertices `o_{q + m}(a, s) ∈ V(G_{q + m}(q))` (`1 ≤ s ≤ q + 1`). -/
noncomputable def orbitVert {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ), Fin (2 * q + 1) → ∀ (s : ℕ), 1 ≤ s → s ≤ q + 1 →
      Fin (activeHostTower q (qAdd q m)).1
  | 0, a, s, hs1, hsq => intervalVert hq le_rfl a s hs1 hsq
  | m + 1, a, s, hs1, hsq =>
      polarR (activeHostTower q (qAdd q m)).2 (hostTower_galois_polarity_rigidity hq (qAdd q m))
        (orbitVert hq m a s hs1 hsq)

private lemma orbitVert_congr {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    {a₁ a₂ : Fin (2 * q + 1)} {s₁ s₂ : ℕ} (ha : a₁ = a₂) (hs : s₁ = s₂)
    {h1 : 1 ≤ s₁} {h2 : s₁ ≤ q + 1} {h1' : 1 ≤ s₂} {h2' : s₂ ≤ q + 1} :
    orbitVert hq m a₁ s₁ h1 h2 = orbitVert hq m a₂ s₂ h1' h2' := by
  subst ha; subst hs; rfl

/-- Target intervals `I_{q+m}(a, s)` and `J(a, s)` for Theorem A1.3. -/
noncomputable def orbitI (q m : ℕ) (a : Fin (2 * q + 1)) (s : ℕ) : Finset (Fin (2 * q + 1)) :=
  cycInt q (zShift (2 * q + 1) (by omega) a (-(2 * (m : ℤ)))) (s + m)

noncomputable def orbitJ (q : ℕ) (a : Fin (2 * q + 1)) (s : ℕ) : Finset (Fin (2 * q + 1)) :=
  cycInt q (zShift (2 * q + 1) (by omega) a ((s + q - 1 : ℕ) : ℤ)) (q + 2 - s)

private lemma orbitI_succ (q m : ℕ) (a : Fin (2 * q + 1)) (s : ℕ) :
    orbitI q (m + 1) a s = orbitI q m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) := by
  unfold orbitI; congr 1
  · rw [zShift_add]; congr 1; push_cast; ring
  · omega

/-- Complement middle layer `M_{q + m} := V(G_{q + m}) \ (W_{q + m} ∪ rev(W_{q + m}))`. -/
noncomputable def shatterM (q : ℕ) (hq : 2 ≤ q) (m : ℕ) :
    Finset (Fin (activeHostTower q (qAdd q m)).1) :=
  Finset.univ \ (shatterW q hq m ∪ (shatterW q hq m).image (shatterRev q (qAdd q m)))

/-- Auxiliary polarity `polLe q k x y` on `G_k(q)` (`k ≥ 1`): `activePolarityLe` on `G_{k-1}`. -/
private def hostPolLe (q : ℕ) {k : ℕ} (hk : 1 ≤ k)
    (x y : Fin (activeHostTower q k).1) : Prop :=
  activePolarityLe (activeHostTower q (k - 1)).2
    (cast (hostCast_eq (show k = (k - 1) + 1 by omega)) x)
    (cast (hostCast_eq (show k = (k - 1) + 1 by omega)) y)

private lemma hostPolLe_refl (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (x : Fin (activeHostTower q k).1) :
    hostPolLe q hk x x := Subset.rfl

private lemma hostPolLe_trans (q : ℕ) {k : ℕ} (hk : 1 ≤ k) {x y z : Fin (activeHostTower q k).1}
    (h1 : hostPolLe q hk x y) (h2 : hostPolLe q hk y z) : hostPolLe q hk x z :=
  Subset.trans h1 h2

private lemma hostPolLe_antisymm (q : ℕ) {k : ℕ} (hk : 1 ≤ k) {x y : Fin (activeHostTower q k).1}
    (h1 : hostPolLe q hk x y) (h2 : hostPolLe q hk y x) : x = y := by
  have heq := actPol_antisymm (activeHostTower q (k - 1)).2 h1 h2
  have hgen : ∀ (n : ℕ) (hn : n = (k - 1) + 1) (u v : Fin (activeHostTower q n).1),
      cast (hostCast_eq hn) u = cast (hostCast_eq hn) v → u = v := by
    rintro _ rfl u v h; exact h
  exact hgen k (by omega) x y heq

private lemma orbitVert_succ {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (a : Fin (2 * q + 1)) (s : ℕ)
    (hs1 : 1 ≤ s) (hsq : s ≤ q + 1) :
    orbitVert hq (m + 1) a s hs1 hsq =
      polarR (activeHostTower q (qAdd q m)).2 (hostTower_galois_polarity_rigidity hq (qAdd q m))
        (orbitVert hq m a s hs1 hsq) := rfl

private lemma hostPolLe_succ_iff (q k : ℕ) (x y : Fin (activeHostTower q (k + 1)).1) :
    hostPolLe q (by omega : 1 ≤ k + 1) x y ↔ activePolarityLe (activeHostTower q k).2 x y := Iff.rfl

private lemma hostPolLe_succ_iff_left (q k : ℕ) (x y : Fin (activeHostTower q (k + 1)).1) :
    hostPolLe q (by omega : 1 ≤ k + 1) x y ↔
      activeLeft (activeHostTower q k).2 x ⊆ activeLeft (activeHostTower q k).2 y := Iff.rfl

private lemma hostPolLe_succ_iff_right (q k : ℕ) (x y : Fin (activeHostTower q (k + 1)).1) :
    hostPolLe q (by omega : 1 ≤ k + 1) x y ↔
      activeRight (activeHostTower q k).2 y ⊆ activeRight (activeHostTower q k).2 x :=
  actPol_iff_right (activeHostTower q k).2 x y

private lemma hostPolLe_rev_iff (q : ℕ) {k : ℕ} (hk : 1 ≤ k) (x y : Fin (activeHostTower q k).1) :
    hostPolLe q hk (shatterRev q k y) (shatterRev q k x) ↔ hostPolLe q hk x y := by
  have hgen : ∀ (n : ℕ) (hn : n = (k - 1) + 1) (hn1 : 1 ≤ n) (u v : Fin (activeHostTower q n).1),
      hostPolLe q hn1 (shatterRev q n v) (shatterRev q n u) ↔ hostPolLe q hn1 u v := by
    rintro _ rfl _ u v
    exact shatterRev_polarity q (k - 1) u v
  exact hgen k (by omega) hk x y

private lemma hostPolLe_inNbrs_iff {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (u v : Fin (activeHostTower q k).1) :
    (∀ t, (activeHostTower q k).2.adj t u = true → (activeHostTower q k).2.adj t v = true) ↔
      hostPolLe q hk u v := by
  have hgen : ∀ (n : ℕ) (hn : n = (k - 1) + 1) (hn1 : 1 ≤ n) (a b : Fin (activeHostTower q n).1),
      (∀ t, (activeHostTower q n).2.adj t a = true → (activeHostTower q n).2.adj t b = true) ↔
        hostPolLe q hn1 a b := by
    rintro _ rfl _ a b
    have hgal := ((activeBicliqueHost_galois_polarity_rigidity (activeHostTower q (k - 1)).2
      (hostTower_galois_polarity_rigidity hq (k - 1))).2.1 a b).1
    refine Iff.trans ?_ hgal
    constructor
    · intro hall t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall t (Finset.mem_filter.mp ht).2⟩
    · intro hsub t ht; exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))).2
  exact hgen k (by omega) hk u v

private lemma hostPolLe_outNbrs_iff {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (u v : Fin (activeHostTower q k).1) :
    (∀ t, (activeHostTower q k).2.adj v t = true → (activeHostTower q k).2.adj u t = true) ↔
      hostPolLe q hk u v := by
  have hgen : ∀ (n : ℕ) (hn : n = (k - 1) + 1) (hn1 : 1 ≤ n) (a b : Fin (activeHostTower q n).1),
      (∀ t, (activeHostTower q n).2.adj b t = true → (activeHostTower q n).2.adj a t = true) ↔
        hostPolLe q hn1 a b := by
    rintro _ rfl _ a b
    have hgal := ((activeBicliqueHost_galois_polarity_rigidity (activeHostTower q (k - 1)).2
      (hostTower_galois_polarity_rigidity hq (k - 1))).2.1 a b).2
    refine Iff.trans ?_ hgal
    constructor
    · intro hall t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall t (Finset.mem_filter.mp ht).2⟩
    · intro hsub t ht; exact (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩))).2
  exact hgen k (by omega) hk u v

private lemma actLeft_isDownset_of_pol {n : ℕ} (G : OrientedDigraph n)
    (w : Fin (activeCard (activeBicliqueHost G))) {a b : Fin (activeCard G)}
    (hb : b ∈ activeLeft (activeBicliqueHost G) w) (h : activePolarityLe G a b) :
    a ∈ activeLeft (activeBicliqueHost G) w := by
  rw [actL_eq_inCommon, mem_inCommon] at hb ⊢
  intro t ht
  obtain ⟨z, hz⟩ := (act_adj_iff G b t).mp (hb t ht)
  exact (act_adj_iff G a t).mpr ⟨z, Finset.mem_inter.mpr
    ⟨(actPol_iff_right G a b).mp h (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩⟩

private lemma actRight_isUpset_of_pol {n : ℕ} (G : OrientedDigraph n)
    (w : Fin (activeCard (activeBicliqueHost G))) {a b : Fin (activeCard G)}
    (ha : a ∈ activeRight (activeBicliqueHost G) w) (h : activePolarityLe G a b) :
    b ∈ activeRight (activeBicliqueHost G) w := by
  rw [actR_eq_outCommon, mem_outCommon] at ha ⊢
  intro t ht
  obtain ⟨z, hz⟩ := (act_adj_iff G t a).mp (ha t ht)
  exact (act_adj_iff G t b).mpr ⟨z, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hz).1, h (Finset.mem_inter.mp hz).2⟩⟩

private lemma hostAdj_of_eq {q k k' : ℕ} (h : k = k' + 1)
    (u v : Fin (activeHostTower q k).1) :
    (activeHostTower q k).2.adj u v = true ↔
      (activeRight (activeHostTower q k').2 (cast (hostCast_eq h) u) ∩
       activeLeft (activeHostTower q k').2 (cast (hostCast_eq h) v)).Nonempty := by
  subst h; exact hostAdj_succ_iff q k' u v

private lemma hostActiveLeft_isDownset {q k : ℕ} (hk : 1 ≤ k)
    (w : Fin (activeHostTower q (k + 1)).1) {u v : Fin (activeHostTower q k).1}
    (hv : v ∈ activeLeft (activeHostTower q k).2 w) (hle : hostPolLe q hk u v) :
    u ∈ activeLeft (activeHostTower q k).2 w := by
  rw [actL_eq_inCommon (activeHostTower q k).2 w, mem_inCommon] at hv ⊢
  intro y hy
  have hk1 : k = (k - 1) + 1 := by omega
  obtain ⟨z, hz⟩ := (hostAdj_of_eq hk1 v y).mp (hv y hy)
  exact (hostAdj_of_eq hk1 u y).mpr ⟨z, Finset.mem_inter.mpr
    ⟨(actPol_iff_right _ _ _).mp hle (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩⟩

private lemma hostActiveRight_isUpset {q k : ℕ} (hk : 1 ≤ k)
    (w : Fin (activeHostTower q (k + 1)).1) {u v : Fin (activeHostTower q k).1}
    (hu : u ∈ activeRight (activeHostTower q k).2 w) (hle : hostPolLe q hk u v) :
    v ∈ activeRight (activeHostTower q k).2 w := by
  rw [actR_eq_outCommon (activeHostTower q k).2 w, mem_outCommon] at hu ⊢
  intro y hy
  have hk1 : k = (k - 1) + 1 := by omega
  obtain ⟨z, hz⟩ := (hostAdj_of_eq hk1 y u).mp (hu y hy)
  exact (hostAdj_of_eq hk1 y v).mpr ⟨z, Finset.mem_inter.mpr
    ⟨(Finset.mem_inter.mp hz).1, hle (Finset.mem_inter.mp hz).2⟩⟩

private lemma hostPolLe_projT_subset {q k : ℕ} (hk : 1 ≤ k) {u v : Fin (activeHostTower q k).1}
    (hle : hostPolLe q hk u v) : hostProjT q k u ⊆ hostProjT q k v := fun c hc => by
  have hk1 : k = (k - 1) + 1 := by omega
  obtain ⟨z, hz, hcz⟩ := (hostProjT_mem_of_eq hk1 u c).mp hc
  exact (hostProjT_mem_of_eq hk1 v c).mpr ⟨z, hle hz, hcz⟩

private lemma hostPolLe_projU_subset {q k : ℕ} (hk : 1 ≤ k) {u v : Fin (activeHostTower q k).1}
    (hle : hostPolLe q hk u v) : hostProjU q k v ⊆ hostProjU q k u := fun c hc => by
  have hk1 : k = (k - 1) + 1 := by omega
  obtain ⟨z, hz, hcz⟩ := (hostProjU_mem_of_eq hk1 v c).mp hc
  exact (hostProjU_mem_of_eq hk1 u c).mpr ⟨z, (actPol_iff_right _ _ _).mp hle hz, hcz⟩

private lemma shatterW_downset_hostPol {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    {u v : Fin (activeHostTower q (qAdd q m)).1}
    (hv : v ∈ shatterW q hq m) (hle : hostPolLe q (by rw [qAdd_eq]; omega : 1 ≤ qAdd q m) u v) :
    u ∈ shatterW q hq m :=
  shatterW_downset_pol hq m hv fun {k0} hk0 => by
    have hk_eq : k0 = qAdd q m - 1 := by omega
    subst hk_eq; exact hle

private lemma qAdd_ge1 {q : ℕ} (hq : 2 ≤ q) (m : ℕ) : 1 ≤ qAdd q m := by
  rw [qAdd_eq]; omega

private lemma hostAdj_qAdd_succ (q m : ℕ) (u v : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    (activeHostTower q (qAdd q (m + 1))).2.adj u v = true ↔
      (activeRight (activeHostTower q (qAdd q m)).2 u ∩
        activeLeft (activeHostTower q (qAdd q m)).2 v).Nonempty :=
  hostAdj_succ_iff q (qAdd q m) u v

private lemma hostPolLe_qAdd_succ_right {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (u v : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    hostPolLe q (qAdd_ge1 hq (m + 1)) u v ↔
      activeRight (activeHostTower q (qAdd q m)).2 v ⊆ activeRight (activeHostTower q (qAdd q m)).2 u :=
  hostPolLe_succ_iff_right q (qAdd q m) u v

private lemma hostPolLe_qAdd_succ_left {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (u v : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    hostPolLe q (qAdd_ge1 hq (m + 1)) u v ↔
      activeLeft (activeHostTower q (qAdd q m)).2 u ⊆ activeLeft (activeHostTower q (qAdd q m)).2 v :=
  hostPolLe_succ_iff_left q (qAdd q m) u v

private lemma hostProjT_qAdd_succ (q m : ℕ) (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    hostProjT q (qAdd q (m + 1)) w =
      (activeLeft (activeHostTower q (qAdd q m)).2 w).biUnion (hostProjT q (qAdd q m)) :=
  hostProjT_succ q (qAdd q m) w

private lemma hostProjU_qAdd_succ (q m : ℕ) (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    hostProjU q (qAdd q (m + 1)) w =
      (activeRight (activeHostTower q (qAdd q m)).2 w).biUnion (hostProjU q (qAdd q m)) :=
  hostProjU_succ q (qAdd q m) w

private lemma shatterRev_lr_qAdd (q m : ℕ) (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    activeLeft (activeHostTower q (qAdd q m)).2 (shatterRev q (qAdd q (m + 1)) w) =
      (activeRight (activeHostTower q (qAdd q m)).2 w).image (shatterRev q (qAdd q m)) ∧
    activeRight (activeHostTower q (qAdd q m)).2 (shatterRev q (qAdd q (m + 1)) w) =
      (activeLeft (activeHostTower q (qAdd q m)).2 w).image (shatterRev q (qAdd q m)) :=
  shatterRev_lr q (qAdd q m) w

private lemma shatterRev_polarR_qAdd {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (x : Fin (activeHostTower q (qAdd q m)).1) :
    shatterRev q (qAdd q (m + 1))
        (polarR (activeHostTower q (qAdd q m)).2 (hostTower_galois_polarity_rigidity hq (qAdd q m)) x) =
      polarL (activeHostTower q (qAdd q m)).2 (hostTower_galois_polarity_rigidity hq (qAdd q m))
        (shatterRev q (qAdd q m) x) :=
  shatterRev_polarR hq (qAdd q m) x

/-- Bundled 7-clause induction predicate for Theorem A1.3 (`0 ≤ m ≤ q - 1`, `k = qAdd q m`). -/
private def Host7ClauseProp {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : m ≤ q - 1) : Prop :=
  let G := (activeHostTower q (qAdd q m)).2
  let revW := (shatterW q hq m).image (shatterRev q (qAdd q m))
  let ck : ℤ := 1 + 2 * (m : ℤ)
  ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      ∀ w : Fin (activeHostTower q (qAdd q m)).1,
        G.adj w (orbitVert hq m a s hs1 (by omega)) = true ↔
          hostPolLe q (qAdd_ge1 hq m) w (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega))) ∧
   (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q m) (orbitVert hq m a s hs1 hsq) = orbitI q m a s ∧
      hostProjU q (qAdd q m) (orbitVert hq m a s hs1 hsq) = orbitJ q a s)) ∧
  ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q + 1 - m),
      shatterRev q (qAdd q m) (orbitVert hq m a s hs1 (by omega)) =
        orbitVert hq m (zShift (2 * q + 1) (by omega) (shatterRev0 q a) ck) (q + 2 - m - s) (by omega) (by omega)) ∧
   (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m),
      ∀ w : Fin (activeHostTower q (qAdd q m)).1,
        G.adj (orbitVert hq m a s (by omega) (by omega)) w = true ↔
          hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)) w)) ∧
  (∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q + 1 - m) (z : Fin (activeHostTower q (qAdd q m)).1),
    (hostPolLe q (qAdd_ge1 hq m) z (orbitVert hq m a t ht1 (by omega)) ↔ hostProjT q (qAdd q m) z ⊆ orbitI q m a t) ∧
    (hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a t ht1 (by omega)) z ↔ hostProjU q (qAdd q m) z ⊆ orbitJ q a t)) ∧
  ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - m),
      orbitVert hq m a s hs1 (by omega) ∈ shatterW q hq m) ∧
   (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m),
      orbitVert hq m a s (by omega) (by omega) ∈ revW) ∧
   (∀ a : Fin (2 * q + 1), orbitVert hq m a 1 le_rfl (by omega) ∉ revW) ∧
   (∀ a : Fin (2 * q + 1), orbitVert hq m a (q + 1 - m) (by omega) (by omega) ∉ shatterW q hq m)) ∧
  (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m)
      (w : Fin (activeHostTower q (qAdd q m)).1),
    hostPolLe q (qAdd_ge1 hq m) w (orbitVert hq m a s (by omega) (by omega)) → w ∈ revW →
    ∃ (t : ℕ) (ht2 : 2 ≤ t) (hts : t ≤ s) (d : ℕ) (_ : d ≤ s - t),
      w = orbitVert hq m (zShift (2 * q + 1) (by omega) a (d : ℤ)) t (by omega) (by omega)) ∧
  ((∀ u v : Fin (activeHostTower q (qAdd q m)).1, u ∈ revW → v ∉ revW → G.adj u v = true →
      ∃ a : Fin (2 * q + 1), v = orbitVert hq m a 1 le_rfl (by omega)) ∧
   (∀ u v : Fin (activeHostTower q (qAdd q m)).1, v ∈ shatterW q hq m → u ∉ shatterW q hq m → G.adj u v = true →
      ∃ a : Fin (2 * q + 1), u = orbitVert hq m a (q + 1 - m) (by omega) (by omega))) ∧
  ((∀ w : Fin (activeHostTower q (qAdd q m)).1, w ∈ shatterW q hq m → w ∈ revW →
      ∃ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q - m),
        w = orbitVert hq m a s (by omega) (by omega)) ∧
   (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q m)).1),
      (∀ i, p i ∈ shatterM q hq m) →
      (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) →
      L < m))

/-- Base case `m = 0` (`k = q`) of Theorem A1.3. -/
private lemma hostTower_master_7clause_base {q : ℕ} (hq : 2 ≤ q) :
    Host7ClauseProp hq 0 (by omega) := by
  unfold Host7ClauseProp
  dsimp only
  have hLvQ := hostTower_level_le_q_interval_structure hq q le_rfl
  have hPolQ : ∀ u v : Fin (activeHostTower q (qAdd q 0)).1,
      hostPolLe q (qAdd_ge1 hq 0) u v ↔ hostProjT q (qAdd q 0) u ⊆ hostProjT q (qAdd q 0) v := fun u v => by
    have hq1 : qAdd q 0 = (q - 1) + 1 := by rw [qAdd_eq]; omega
    constructor
    · exact hostPolLe_projT_subset (qAdd_ge1 hq 0)
    · intro hsub
      change activePolarityLe (activeHostTower q (q - 1)).2 (cast (hostCast_eq hq1) u) (cast (hostCast_eq hq1) v)
      intro z hz
      rw [actL_eq_inCommon (activeHostTower q (q - 1)).2 (cast (hostCast_eq hq1) v), mem_inCommon]
      intro y hy
      obtain ⟨b, r, hr1, hrk, hTz, _⟩ := (hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).1 z
      obtain ⟨a', s', hs'1, hs'k, hTy, hUy⟩ := (hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).1 y
      obtain ⟨av, sv, hsv1, hsvk, hTv, hUv⟩ := hLvQ.1 v
      have hTz_sub : hostProjT q (q - 1) z ⊆ cycInt q av sv := fun c hc => by
        rw [← hTv]; exact hsub ((hostProjT_mem_of_eq hq1 u c).mpr ⟨z, hz, hc⟩)
      have hUy_sub : hostProjU q (q - 1) y ⊆ hostProjU q (qAdd q 0) v := fun c hc =>
        (hostProjU_mem_of_eq hq1 v c).mpr ⟨y, hy, hc⟩
      change hostProjU q (q - 1) y ⊆ hostProjU q q v at hUy_sub
      rw [hUy, hUv] at hUy_sub
      obtain ⟨d, hds, hda⟩ := (cycInt_subset_iff q _ _ (by omega) (by omega)).mp hUy_sub
      have hav_sub : cycInt q av sv ⊆ cycInt q (zShift (2 * q + 1) (by omega) a' (-2)) (s' + 1) := by
        rw [cycInt_subset_iff q av _ hsv1 (by omega)]
        refine ⟨(s' + 1) - sv - d, by omega, ?_⟩
        rw [zShift_add] at hda ⊢
        have heq : zShift (2 * q + 1) (by omega) av (((sv + q - 1 : ℕ) : ℤ) + (d : ℤ) - ((s' + (q - 1) - 1 : ℕ) : ℤ)) = a' := by
          rw [show ((sv + q - 1 : ℕ) : ℤ) + (d : ℤ) - ((s' + (q - 1) - 1 : ℕ) : ℤ) =
            (((sv + q - 1 : ℕ) : ℤ) + (d : ℤ)) + (-((s' + (q - 1) - 1 : ℕ) : ℤ)) by ring,
            ← zShift_add, ← hda, zShift_add]; simp [zShift_zero]
        rw [← heq, zShift_add]; conv_lhs => rw [← zShift_zero (2 * q + 1) (by omega) av]
        rw [zShift_eq_iff]; congr 1; omega
      exact ((hostTower_level_le_q_interval_structure hq (q - 1) (by omega)).2.2.2
        z y b a' r s' hr1 hrk hs'1 hs'k hTz hTy).mpr ((hTz ▸ hTz_sub).trans hav_sub)
  have hProj0 : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq) = orbitI q 0 a s ∧
      hostProjU q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq) = orbitJ q a s := fun a s hs1 hsq => by
    have h := intervalVert_proj hq le_rfl a s hs1 hsq
    refine ⟨?_, ?_⟩
    · change hostProjT q q (intervalVert hq le_rfl a s hs1 hsq) = orbitI q 0 a s
      rw [h.1]; simp [orbitI, zShift_zero]
    · change hostProjU q q (intervalVert hq le_rfl a s hs1 hsq) = orbitJ q a s
      exact h.2
  have hProj0_cyc : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq) = cycInt q a s := fun a s hs1 hsq =>
    (intervalVert_proj hq le_rfl a s hs1 hsq).1
  have hP1 : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q)
      (w : Fin (activeHostTower q (qAdd q 0)).1),
      (activeHostTower q (qAdd q 0)).2.adj w (orbitVert hq 0 a s hs1 (by omega)) = true ↔
        hostPolLe q (qAdd_ge1 hq 0) w (orbitVert hq 0 (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)) := by
    intro a s hs1 hsq w
    obtain ⟨b, r, hr1, hrk, hTw, _⟩ := hLvQ.1 w
    have hTw' : hostProjT q (qAdd q 0) w = cycInt q b r := hTw
    have hadj' : (activeHostTower q (qAdd q 0)).2.adj w (orbitVert hq 0 a s hs1 (by omega)) = true ↔
        cycInt q b r ⊆ cycInt q (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) :=
      hLvQ.2.2.2 w (orbitVert hq 0 a s hs1 (by omega)) b a r s hr1 hrk hs1 (by omega) hTw (hProj0_cyc a s hs1 (by omega))
    rw [hPolQ, hadj', hProj0_cyc _ (s + 1) (by omega) (by omega), hTw']
  have hRev0_eq : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      shatterRev q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq) =
        orbitVert hq 0 (zShift (2 * q + 1) (by omega) (shatterRev0 q a) 1) (q + 2 - s) (by omega) (by omega) := by
    intro a s hs1 hsq
    apply hLvQ.2.2.1
    change hostProjT q (qAdd q 0) (shatterRev q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq)) =
      hostProjT q (qAdd q 0) (orbitVert hq 0 (zShift (2 * q + 1) (by omega) (shatterRev0 q a) 1) (q + 2 - s) (by omega) (by omega))
    rw [(shatterRev_proj q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq)).1, (hProj0 a s hs1 hsq).2,
      hProj0_cyc _ (q + 2 - s) (by omega) (by omega)]
    simp only [orbitJ]
    ext x; simp only [Finset.mem_image, mem_cycInt_iff]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      rw [shatterRev0_zShift, shatterRev0_zShift, zShift_add]
      refine ⟨(q + 1 - s) - t, by omega, ?_⟩
      rw [zShift_add, zShift_eq_iff]
      have hrel : -((s + q - 1 : ℕ) : ℤ) + -(t : ℤ) =
          ((1 : ℤ) + (((q + 1 - s) - t : ℕ) : ℤ)) + (-1) * (2 * q + 1 : ℕ) := by omega
      rw [hrel, Int.add_mul_emod_self_right]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) a ((s + q - 1 : ℕ) : ℤ))
          (((q + 1 - s) - t : ℕ) : ℤ), ⟨(q + 1 - s) - t, by omega, rfl⟩, ?_⟩
      rw [shatterRev0_zShift, shatterRev0_zShift, zShift_add, zShift_add, zShift_eq_iff]
      have hrel : -((s + q - 1 : ℕ) : ℤ) + -(((q + 1 - s) - t : ℕ) : ℤ) =
          ((1 : ℤ) + (t : ℤ)) + (-1) * (2 * q + 1 : ℕ) := by omega
      rw [hrel, Int.add_mul_emod_self_right]
  have hP2_out : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsq : s ≤ q + 1)
      (w : Fin (activeHostTower q (qAdd q 0)).1),
      (activeHostTower q (qAdd q 0)).2.adj (orbitVert hq 0 a s (by omega) hsq) w = true ↔
        hostPolLe q (qAdd_ge1 hq 0) (orbitVert hq 0 (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)) w := by
    intro a s hs2 hsq w
    have hanti := shatterRev_isAnti q (qAdd q 0)
    rw [← hanti.2, hRev0_eq a s (by omega) hsq]
    have hp1 := hP1 (zShift (2 * q + 1) (by omega) (shatterRev0 q a) 1) (q + 2 - s) (by omega) (by omega) (shatterRev q (qAdd q 0) w)
    rw [hp1, ← hostPolLe_rev_iff q (qAdd_ge1 hq 0), hanti.1, hRev0_eq _ (q + 2 - s + 1) (by omega) (by omega)]
    have ha_id : zShift (2 * q + 1) (by omega)
        (shatterRev0 q (zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) (shatterRev0 q a) 1) (-2))) 1 =
        zShift (2 * q + 1) (by omega) a 2 := by
      rw [zShift_add, shatterRev0_zShift, (shatterRev0_isAnti q).1, zShift_add]; congr 1
    have hs_id : q + 2 - (q + 2 - s + 1) = s - 1 := by omega
    rw [orbitVert_congr hq 0 ha_id hs_id]
  have hHS0 : ∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htq : t ≤ q + 1) (z : Fin (activeHostTower q (qAdd q 0)).1),
      (hostPolLe q (qAdd_ge1 hq 0) z (orbitVert hq 0 a t ht1 htq) ↔ hostProjT q (qAdd q 0) z ⊆ orbitI q 0 a t) ∧
      (hostPolLe q (qAdd_ge1 hq 0) (orbitVert hq 0 a t ht1 htq) z ↔ hostProjU q (qAdd q 0) z ⊆ orbitJ q a t) := by
    intro a t ht1 htq z
    constructor
    · rw [hPolQ, (hProj0 a t ht1 htq).1]
    · rw [← hostPolLe_rev_iff q (qAdd_ge1 hq 0), hRev0_eq a t ht1 htq, hPolQ,
        (shatterRev_proj q (qAdd q 0) z).1, (hProj0 _ _ _ _).1]
      have hJ_rev : (orbitJ q a t).image (shatterRev0 q) = orbitI q 0 (zShift (2 * q + 1) (by omega) (shatterRev0 q a) 1) (q + 2 - t) := by
        rw [← (hProj0 a t ht1 htq).2, ← (shatterRev_proj q (qAdd q 0) _).1, hRev0_eq a t ht1 htq, (hProj0 _ _ _ _).1]
      rw [← hJ_rev]
      constructor
      · intro hsub x hx
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hx))
        have : y = x := by have := congrArg (shatterRev0 q) hyx; rwa [(shatterRev0_isAnti q).1, (shatterRev0_isAnti q).1] at this
        exact this ▸ hy
      · intro hsub x hx; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_image_of_mem _ (hsub hy)
  have hRevW0_iff : ∀ w : Fin (activeHostTower q (qAdd q 0)).1,
      w ∈ (shatterW q hq 0).image (shatterRev q (qAdd q 0)) ↔ 2 ≤ (hostProjT q (qAdd q 0) w).card := fun w => by
    obtain ⟨a, s, hs1, hsq, hTw, _⟩ := hLvQ.1 w
    have hweq : w = orbitVert hq 0 a s hs1 hsq := intervalVert_unique hq le_rfl w a s hs1 hsq hTw
    rw [hweq, hProj0_cyc a s hs1 hsq, cycInt_card q a (by omega)]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, hu, huw⟩
      have hu_eq : u = shatterRev q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq) := by
        rw [← huw, (shatterRev_isAnti q (qAdd q 0)).1]
      rw [hu_eq, hRev0_eq a s hs1 hsq] at hu
      have hc := (Finset.mem_filter.mp hu).2
      change (hostProjT q (qAdd q 0) _).card ≤ q at hc
      rw [hProj0_cyc _ _ _ _, cycInt_card q _ (by omega)] at hc; omega
    · intro hs2
      refine ⟨shatterRev q (qAdd q 0) (orbitVert hq 0 a s hs1 hsq), ?_, (shatterRev_isAnti q (qAdd q 0)).1 _⟩
      rw [hRev0_eq a s hs1 hsq]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change (hostProjT q (qAdd q 0) _).card ≤ q
      rw [hProj0_cyc _ _ _ _, cycInt_card q _ (by omega)]; omega
  refine ⟨⟨hP1, hProj0⟩, ⟨fun a s hs1 hsm => by
      have h1 : (1 : ℤ) + 2 * ((0 : ℕ) : ℤ) = 1 := by norm_num
      have h2 : q + 2 - 0 - s = q + 2 - s := by omega
      rw [h1]; exact (hRev0_eq a s hs1 hsm).trans (orbitVert_congr hq 0 rfl h2.symm), hP2_out⟩, hHS0,
    ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro a s hs1 hsm
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change (hostProjT q (qAdd q 0) _).card ≤ q
    rw [hProj0_cyc a s hs1 (by omega), cycInt_card q a (by omega)]; omega
  · intro a s hs2 hsm
    rw [hRevW0_iff, hProj0_cyc a s (by omega) (by omega), cycInt_card q a (by omega)]; omega
  · intro a hmem
    rw [hRevW0_iff, hProj0_cyc a 1 le_rfl (by omega), cycInt_card q a (by omega)] at hmem; omega
  · intro a hmem
    have hc := (Finset.mem_filter.mp hmem).2
    change (hostProjT q (qAdd q 0) _).card ≤ q at hc
    rw [hProj0_cyc a (q + 1 - 0) (by omega) (by omega), cycInt_card q a (by omega)] at hc; omega
  · intro a s hs2 hsq w hle hwR
    obtain ⟨b, t, ht1, htq, hTw, _⟩ := hLvQ.1 w
    change hostProjT q (qAdd q 0) w = cycInt q b t at hTw
    rw [hRevW0_iff, hTw, cycInt_card q b (by omega)] at hwR
    have hsub := ((hHS0 a s (by omega) hsq w).1.mp hle)
    rw [hTw] at hsub; simp only [orbitI, Nat.cast_zero, mul_zero, neg_zero, zShift_zero, add_zero] at hsub
    obtain ⟨d, hds, hdb⟩ := (cycInt_subset_iff q b a ht1 (by omega)).mp hsub
    exact ⟨t, hwR, by omega, d, by omega, intervalVert_unique hq le_rfl w _ t ht1 htq (hdb ▸ hTw)⟩
  · intro u v _ hvR _
    obtain ⟨a, s, hs1, hsq, hTv, _⟩ := hLvQ.1 v
    have hTv' : hostProjT q (qAdd q 0) v = cycInt q a s := hTv
    have hs_eq : s = 1 := by
      by_contra hne; exact hvR ((hRevW0_iff v).mpr (by rw [hTv', cycInt_card q a (by omega)]; omega))
    exact ⟨a, intervalVert_unique hq le_rfl v a 1 le_rfl (by omega) (hs_eq ▸ hTv)⟩
  · intro u v _ huW _
    obtain ⟨a, s, hs1, hsq, hTu, _⟩ := hLvQ.1 u
    have hs_eq : s = q + 1 := by
      by_contra hne
      exact huW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hTu, cycInt_card q a (by omega)]; omega⟩)
    exact ⟨a, intervalVert_unique hq le_rfl u a (q + 1 - 0) (by omega) (by omega) (hs_eq ▸ hTu)⟩
  · intro w hwW hwR
    obtain ⟨a, s, hs1, hsq, hTw, _⟩ := hLvQ.1 w
    have hTw' : hostProjT q (qAdd q 0) w = cycInt q a s := hTw
    have hle := (Finset.mem_filter.mp hwW).2
    rw [hTw, cycInt_card q a (by omega)] at hle
    rw [hRevW0_iff, hTw', cycInt_card q a (by omega)] at hwR
    exact ⟨a, s, hwR, by omega, intervalVert_unique hq le_rfl w a s hs1 hsq hTw⟩
  · intro L p hpM _
    exfalso
    have hp0 := Finset.mem_sdiff.mp (hpM 0)
    obtain ⟨a, s, hs1, hsq, hTp, _⟩ := hLvQ.1 (p 0)
    have hTp' : hostProjT q (qAdd q 0) (p 0) = cycInt q a s := hTp
    apply hp0.2
    by_cases h1 : s = 1
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hTp, cycInt_card q a (by omega)]; omega⟩)
    · exact Finset.mem_union_right _ ((hRevW0_iff (p 0)).mpr (by rw [hTp', cycInt_card q a (by omega)]; omega))

/-- Extracted Step 5 (`(Tri)_{k+1}` prefix/suffix shaving) for `hostTower_master_7clause_step`. -/
private lemma hostTower_master_step_triGen {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega))
    (hT_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) u
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)))
    (hU_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      activeRight (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 hsq) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a s hs1 hsq) u)
    (hHS_left : ∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q - m)
        (z : Fin (activeHostTower q (qAdd q (m + 1))).1),
      hostPolLe q (qAdd_ge1 hq (m + 1)) z (orbitVert hq (m + 1) a t ht1 (by omega)) ↔
        hostProjT q (qAdd q (m + 1)) z ⊆ orbitI q (m + 1) a t) :
    let Gk := (activeHostTower q (qAdd q m)).2
    let revWk := (shatterW q hq m).image (shatterRev q (qAdd q m))
    ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - m)
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      hostPolLe q (qAdd_ge1 hq (m + 1)) w (orbitVert hq (m + 1) a s hs1 (by omega)) →
      (activeLeft Gk w ∩ revWk).Nonempty →
      ∃ (t : ℕ) (ht1 : 1 ≤ t) (hts : t ≤ s) (d : ℕ) (_ : d ≤ s - t),
        w = orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a (d : ℤ)) t ht1 (by omega) := by
  have hd := hostTower_diamond_and_exact_G0m_projection hq
  obtain ⟨⟨_, ihP1_proj⟩, ⟨_, ihP2_out⟩, ihHS, _, ihTri, _, _⟩ := ih
  intro Gk revWk a s hs1 hsm w hle ⟨x0, hx0⟩
  have hk_eq : qAdd q m = q + m := qAdd_eq q m
  have hk1_eq : qAdd q (m + 1) = qAdd q m + 1 := rfl
  obtain ⟨hx0T, hx0R⟩ := Finset.mem_inter.mp hx0
  have hwT_sub : activeLeft Gk w ⊆ Finset.univ.filter fun u =>
      hostPolLe q (qAdd_ge1 hq m) u (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)) := by
    rw [← hT_orbit a s hs1 (by omega)]; exact hle
  have hx0_le := (Finset.mem_filter.mp (hwT_sub hx0T)).2
  obtain ⟨t0, ht0_2, ht0_s, d0, hd0, hx0_eq⟩ := ihTri _ (s + 1) (by omega) (by omega) x0 hx0_le hx0R
  let c0 : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) a (-2)) (d0 : ℤ)
  have hc0_le : hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m c0 2 (by omega) (by omega)) x0 := by
    rw [hx0_eq, (ihHS c0 t0 (by omega) (by omega) _).1, (ihP1_proj c0 2 (by omega) (by omega)).1]
    simp only [orbitI]; rw [cycInt_subset_iff q _ _ (by omega) (by omega)]
    exact ⟨0, by omega, (zShift_zero _ _ _).symm⟩
  have hc0_in_T : orbitVert hq m c0 2 (by omega) (by omega) ∈ activeLeft Gk w :=
    hostActiveLeft_isDownset (qAdd_ge1 hq m) w hx0T hc0_le
  let Lstar : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) a (-2)) (-(2 * (m : ℤ)))
  have hTw_sub : hostProjT q (qAdd q (m + 1)) w ⊆ cycInt q Lstar (s + 1 + m) := by
    have h1 := (hHS_left a s hs1 hsm w).mp hle
    rwa [orbitI_succ] at h1
  have hI0_sub : orbitI q m c0 2 ⊆ hostProjT q (qAdd q (m + 1)) w := fun z hz =>
    Finset.mem_biUnion.mpr ⟨orbitVert hq m c0 2 (by omega) (by omega), hc0_in_T,
      (ihP1_proj c0 2 (by omega) (by omega)).1.symm ▸ hz⟩
  let idxW : Finset ℕ := (Finset.range (s + 1 + m)).filter fun i =>
    zShift (2 * q + 1) (by omega) Lstar (i : ℤ) ∈ hostProjT q (qAdd q (m + 1)) w
  have hd0_in_idx : d0 ∈ idxW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hI0_sub ?_⟩
    simp only [orbitI, mem_cycInt_iff]; refine ⟨0, by omega, ?_⟩
    simp only [Lstar, c0, zShift_add, zShift_eq_iff]; congr 1; push_cast; ring
  have hR0_in_idx : d0 + m + 1 ∈ idxW := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hI0_sub ?_⟩
    simp only [orbitI, mem_cycInt_iff]; refine ⟨m + 1, by omega, ?_⟩
    simp only [Lstar, c0, zShift_add, zShift_eq_iff]; congr 1; push_cast; ring
  have hidx_ne : idxW.Nonempty := ⟨d0, hd0_in_idx⟩
  let imin := idxW.min' hidx_ne
  let imax := idxW.max' hidx_ne
  have himin_in := Finset.mem_filter.mp (Finset.min'_mem idxW hidx_ne)
  have himax_in := Finset.mem_filter.mp (Finset.max'_mem idxW hidx_ne)
  have himin_le : imin ≤ d0 := Finset.min'_le idxW d0 hd0_in_idx
  have himax_ge : d0 + m + 1 ≤ imax := Finset.le_max' idxW (d0 + m + 1) hR0_in_idx
  have himax_lt : imax < s + 1 + m := Finset.mem_range.mp himax_in.1
  let dL : ℕ := d0 - imin
  let dR : ℕ := imax - (d0 + m + 1)
  let Lw : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) Lstar (imin : ℤ)
  let Rw : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) Lstar (imax : ℤ)
  have hLw_in : Lw ∈ hostProjT q (qAdd q (m + 1)) w := himin_in.2
  have hRw_in : Rw ∈ hostProjT q (qAdd q (m + 1)) w := himax_in.2
  let r' : ℕ := imax - imin + 1 - m
  let t' : ℕ := r' - 1
  let a' : Fin (2 * q + 1) := zShift (2 * q + 1) (by omega) a (imin : ℤ)
  have ht'_ge1 : 1 ≤ t' := by omega
  have ht'_le : t' ≤ s := by omega
  have himin_le_st : imin ≤ s - t' := by omega
  have hTw_in_I : hostProjT q (qAdd q (m + 1)) w ⊆ orbitI q (m + 1) a' t' := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (mem_cycInt_iff q Lstar z (s + 1 + m)).mp (hTw_sub hz)
    have hi_mem : i ∈ idxW := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hz⟩
    have hi_lo : imin ≤ i := Finset.min'_le idxW i hi_mem
    have hi_hi : i ≤ imax := Finset.le_max' idxW i hi_mem
    simp only [orbitI, mem_cycInt_iff]
    refine ⟨i - imin, by omega, ?_⟩
    simp only [Lstar, a', zShift_add, zShift_eq_iff]; congr 1
    rw [Nat.cast_sub hi_lo]; push_cast; ring
  have hU_in_up : ∀ y ∈ activeRight Gk w,
      hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a' t' ht'_ge1 (by omega)) y := by
    intro y hy
    have hc0_y : Gk.adj (orbitVert hq m c0 2 (by omega) (by omega)) y = true :=
      act_complete Gk w hc0_in_T hy
    have hy_ge := (ihP2_out c0 2 le_rfl (by omega) y).mp hc0_y
    have hUy_sub := (ihHS (zShift (2 * q + 1) (by omega) c0 2) 1 le_rfl (by omega) y).2.mp hy_ge
    refine (ihHS a' t' ht'_ge1 (by omega) y).2.mpr fun v hv => ?_
    have hv_in : v ∈ orbitJ q (zShift (2 * q + 1) (by omega) c0 2) 1 := hUy_sub hv
    obtain ⟨j, hj, rfl⟩ := (mem_cycInt_iff q _ v (q + 1)).mp hv_in
    have hv_Uw : zShift (2 * q + 1) (by omega)
        (zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) c0 2) ((1 + q - 1 : ℕ) : ℤ)) (j : ℤ) ∈
        hostProjU q (qAdd q (m + 1)) w := Finset.mem_biUnion.mpr ⟨y, hy, hv⟩
    have hforb_gap : ∀ (x z : Fin (2 * q + 1)) (u : ℕ), 2 * m + 2 ≤ u → u ≤ q + m →
        z = zShift (2 * q + 1) (by omega) x (u : ℤ) → ¬g0PowAdj q (qAdd q (m + 1)) x z := by
      intro x z u hu1 hu2 hzx hpow
      have hqAdd1 := qAdd_eq q (m + 1)
      obtain ⟨t, ht1, ht2, hmod⟩ := (g0PowAdj_iff_zShift q (qAdd q (m + 1)) x z).mp hpow
      have hm := (zShift_eq_iff (2 * q + 1) (by omega) x (t : ℤ) (u : ℤ)).mp (hmod.symm.trans hzx)
      have hu_mod : (u : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (u : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hu_mod] at hm
      by_cases hlt : t < 2 * q + 1
      · have ht_mod : (t : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (t : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
        rw [ht_mod] at hm; omega
      · have hsub : (t : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (t : ℤ) - ((2 * q + 1 : ℕ) : ℤ) := by
          have h1 : (t : ℤ) = ((t : ℤ) - ((2 * q + 1 : ℕ) : ℤ)) + 1 * ((2 * q + 1 : ℕ) : ℤ) := by ring
          conv_lhs => rw [h1]
          rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
        rw [hsub] at hm; omega
    have hj_ge : dR ≤ j := by
      by_contra hlt; push Not at hlt
      apply hforb_gap Rw _ (q + m + 1 - (dR - j)) (by omega) (by omega) ?_
        ((hd.2.2.1 (qAdd q (m + 1)) w).2.2 Rw hRw_in _ hv_Uw)
      dsimp only [Rw, Lstar, c0]
      simp only [zShift_add]; rw [zShift_eq_iff]; congr 1; omega
    have hj_le : j ≤ q - dL := by
      by_contra hgt; push Not at hgt
      apply hforb_gap Lw _ (2 * m + 1 + (j + dL - q)) (by omega) (by omega) ?_
        ((hd.2.2.1 (qAdd q (m + 1)) w).2.2 Lw hLw_in _ hv_Uw)
      dsimp only [Lw, Lstar, c0]
      simp only [zShift_add]; rw [zShift_eq_iff]
      have hrel : (-2 + (d0 : ℤ) + 2 + ((1 + q - 1 : ℕ) : ℤ) + (j : ℤ)) =
          (-2 + -(2 * (m : ℤ)) + (imin : ℤ) + ((2 * m + 1 + (j + dL - q) : ℕ) : ℤ)) +
            1 * ((2 * q + 1 : ℕ) : ℤ) := by omega
      rw [hrel, Int.add_mul_emod_self_right]
    simp only [orbitJ, mem_cycInt_iff]
    refine ⟨j - dR, by omega, ?_⟩
    dsimp only [c0, a']
    simp only [zShift_add]; rw [zShift_eq_iff]; congr 1; omega
  have hw_le : hostPolLe q (qAdd_ge1 hq (m + 1)) w (orbitVert hq (m + 1) a' t' ht'_ge1 (by omega)) :=
    (hHS_left a' t' ht'_ge1 (by omega) w).mpr hTw_in_I
  have hw_ge : hostPolLe q (qAdd_ge1 hq (m + 1)) (orbitVert hq (m + 1) a' t' ht'_ge1 (by omega)) w := by
    rw [hostPolLe_qAdd_succ_right hq m, hU_orbit a' t' ht'_ge1 (by omega)]
    exact fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU_in_up y hy⟩
  exact ⟨t', ht'_ge1, ht'_le, imin, himin_le_st, hostPolLe_antisymm q (qAdd_ge1 hq (m + 1)) hw_le hw_ge⟩

/-- Extracted Part 1 (`hT_orbit, hU_orbit, hP1_adj, hP1_proj, hP2_rev, hP2_out`) of `hostTower_master_7clause_step`. -/
private lemma hostTower_master_7clause_step_P1P2 {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega)) :
    let Gk := (activeHostTower q (qAdd q m)).2
    let Gk1 := (activeHostTower q (qAdd q (m + 1))).2
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft Gk (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) u
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega))) ∧
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      activeRight Gk (orbitVert hq (m + 1) a s hs1 hsq) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a s hs1 hsq) u) ∧
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q)
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      Gk1.adj w (orbitVert hq (m + 1) a s hs1 (by omega)) = true ↔
        hostPolLe q (qAdd_ge1 hq (m + 1)) w
          (orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega))) ∧
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitI q (m + 1) a s ∧
      hostProjU q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitJ q a s) ∧
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q + 1 - (m + 1)),
      shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 (by omega)) =
        orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ)))
          (q + 2 - (m + 1) - s) (by omega) (by omega)) ∧
    (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - (m + 1))
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      Gk1.adj (orbitVert hq (m + 1) a s (by omega) (by omega)) w = true ↔
        hostPolLe q (qAdd_ge1 hq (m + 1))
          (orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)) w) := by
  have hd := hostTower_diamond_and_exact_G0m_projection hq
  obtain ⟨⟨ihP1_adj, ihP1_proj⟩, ⟨ihP2_rev, _⟩, _, _, _, _, _⟩ := ih
  intro Gk Gk1
  have hk_eq : qAdd q m = q + m := qAdd_eq q m
  let hPk := hostTower_galois_polarity_rigidity hq (qAdd q m)
  have hT_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft Gk (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) u
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)) := by
    intro a s hs1 hsq
    rw [orbitVert_succ, polarR_left]; ext u
    simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ihP1_adj a s hs1 hsq u
  have hU_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      activeRight Gk (orbitVert hq (m + 1) a s hs1 hsq) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a s hs1 hsq) u := by
    intro a s hs1 hsq
    rw [orbitVert_succ, polarR_right]; ext u
    simp only [mem_outCommon, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hostPolLe_inNbrs_iff hq (qAdd_ge1 hq m) (orbitVert hq m a s hs1 hsq) u
  have hP1_adj : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q)
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      Gk1.adj w (orbitVert hq (m + 1) a s hs1 (by omega)) = true ↔
        hostPolLe q (qAdd_ge1 hq (m + 1)) w
          (orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)) := by
    intro a s hs1 hsq w
    dsimp only [Gk1]
    rw [hostAdj_qAdd_succ q m, hT_orbit a s hs1 hsq, hostPolLe_qAdd_succ_right hq m, hU_orbit]
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxU, hxT⟩ := Finset.mem_inter.mp hx
      have ho_in := hostActiveRight_isUpset (qAdd_ge1 hq m) w hxU (Finset.mem_filter.mp hxT).2
      exact fun y hy => hostActiveRight_isUpset (qAdd_ge1 hq m) w ho_in (Finset.mem_filter.mp hy).2
    · intro hsub
      exact ⟨orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega),
        Finset.mem_inter.mpr ⟨hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hostPolLe_refl q (qAdd_ge1 hq m) _⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hostPolLe_refl q (qAdd_ge1 hq m) _⟩⟩⟩
  have hP1_proj : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitI q (m + 1) a s ∧
      hostProjU q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitJ q a s := by
    intro a s hs1 hsq
    have hU_eq : hostProjU q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitJ q a s := by
      rw [hostProjU_qAdd_succ q m, hU_orbit a s hs1 hsq]
      ext y; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hle, hyu⟩
        exact (ihP1_proj a s hs1 hsq).2 ▸ hostPolLe_projU_subset (qAdd_ge1 hq m) hle hyu
      · intro hy
        exact ⟨orbitVert hq m a s hs1 hsq, hostPolLe_refl q (qAdd_ge1 hq m) _, (ihP1_proj a s hs1 hsq).2.symm ▸ hy⟩
    have hT_eq : hostProjT q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitI q (m + 1) a s := by
      by_cases hsq' : s ≤ q
      · rw [hostProjT_qAdd_succ q m, hT_orbit a s hs1 hsq', orbitI_succ]
        ext x; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨u, hle, hxu⟩
          exact (ihP1_proj _ (s + 1) (by omega) (by omega)).1 ▸ hostPolLe_projT_subset (qAdd_ge1 hq m) hle hxu
        · intro hx
          exact ⟨orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega),
            hostPolLe_refl q (qAdd_ge1 hq m) _, (ihP1_proj _ (s + 1) (by omega) (by omega)).1.symm ▸ hx⟩
      · have hs_eq : s = q + 1 := by omega
        subst hs_eq
        ext x; rw [(hd.2.2.2 (qAdd q (m + 1)) (by rw [qAdd_eq]; omega) _).1, hU_eq]
        simp only [orbitJ, orbitI, mem_cycInt_iff]
        have hsing : ∀ y, (∃ t < q + 2 - (q + 1), y = zShift (2 * q + 1) (by omega)
            (zShift (2 * q + 1) (by omega) a ((q + 1 + q - 1 : ℕ) : ℤ)) (t : ℤ)) ↔
            y = zShift (2 * q + 1) (by omega) a (2 * (q : ℤ)) := fun y => by
          constructor
          · rintro ⟨t, ht, rfl⟩
            have ht0 : t = 0 := by omega
            rw [ht0, zShift_add]; apply congrArg (zShift (2 * q + 1) (by omega) a); omega
          · intro hy; refine ⟨0, by omega, ?_⟩
            rw [hy, zShift_add]; apply congrArg (zShift (2 * q + 1) (by omega) a); omega
        simp_rw [hsing, forall_eq, g0PowAdj_iff_zShift]
        have hqAdd1 : qAdd q (m + 1) = q + (m + 1) := qAdd_eq q (m + 1)
        constructor
        · rintro ⟨t, ht1, ht2, hmod⟩
          refine ⟨2 * qAdd q (m + 1) - t, by omega, ?_⟩
          have hinv : zShift (2 * q + 1) (by omega) (zShift (2 * q + 1) (by omega) a (2 * (q : ℤ))) (-(t : ℤ)) = x := by
            rw [hmod, zShift_add]; simp [zShift_zero]
          rw [← hinv, zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega
        · rintro ⟨i, hi, rfl⟩
          refine ⟨2 * qAdd q (m + 1) - i, by omega, by omega, ?_⟩
          rw [zShift_add, zShift_add, zShift_eq_iff]; congr 1; omega
    exact ⟨hT_eq, hU_eq⟩
  have hP2_rev : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q + 1 - (m + 1)),
      shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 (by omega)) =
        orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ)))
          (q + 2 - (m + 1) - s) (by omega) (by omega) := by
    intro a s hs1 hsm
    let t := q + 2 - m - s
    let b := zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * (m : ℤ))
    have hstep1 : shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 (by omega)) =
        polarL Gk hPk (orbitVert hq m b t (by omega) (by omega)) := by
      rw [orbitVert_succ, shatterRev_polarR_qAdd hq m, ihP2_rev a s hs1 (by omega)]
    rw [hstep1]
    apply act_ext_left Gk
    have hL_polL : activeLeft Gk (polarL Gk hPk (orbitVert hq m b t (by omega) (by omega))) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) u (orbitVert hq m b t (by omega) (by omega)) := by
      rw [polarL_left]; ext u
      simp only [mem_inCommon, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hostPolLe_outNbrs_iff hq (qAdd_ge1 hq m) u (orbitVert hq m b t (by omega) (by omega))
    rw [hL_polL, hT_orbit _ (q + 2 - (m + 1) - s) (by omega) (by omega)]
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hb_eq : zShift (2 * q + 1) (by omega)
        (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ))) (-2) = b := by
      dsimp only [b]; rw [zShift_add, zShift_eq_iff]; congr 1; push_cast; ring
    have ht_eq : q + 2 - (m + 1) - s + 1 = t := by dsimp only [t]; omega
    rw [orbitVert_congr hq m hb_eq ht_eq]
  have hP2_out : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - (m + 1))
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      Gk1.adj (orbitVert hq (m + 1) a s (by omega) (by omega)) w = true ↔
        hostPolLe q (qAdd_ge1 hq (m + 1))
          (orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)) w := by
    intro a s hs2 hsm w
    have hanti := shatterRev_isAnti q (qAdd q (m + 1))
    rw [← hanti.2, hP2_rev a s (by omega) hsm]
    rw [hP1_adj _ (q + 2 - (m + 1) - s) (by omega) (by omega) (shatterRev q (qAdd q (m + 1)) w),
      ← hostPolLe_rev_iff q (qAdd_ge1 hq (m + 1)), hanti.1,
      hP2_rev _ (q + 2 - (m + 1) - s + 1) (by omega) (by omega)]
    have ha_id : zShift (2 * q + 1) (by omega)
        (shatterRev0 q (zShift (2 * q + 1) (by omega)
          (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ))) (-2)))
        (1 + 2 * ((m + 1 : ℕ) : ℤ)) = zShift (2 * q + 1) (by omega) a 2 := by
      rw [zShift_add, shatterRev0_zShift, (shatterRev0_isAnti q).1, zShift_add]; congr 1; ring
    have hs_id : q + 2 - (m + 1) - (q + 2 - (m + 1) - s + 1) = s - 1 := by omega
    rw [orbitVert_congr hq (m + 1) ha_id hs_id]
  exact ⟨hT_orbit, hU_orbit, hP1_adj, hP1_proj, hP2_rev, hP2_out⟩

/-- Extracted Clauses `(revW)`, `(HS)`, and `(P3)` for `hostTower_master_7clause_step`. -/
private lemma hostTower_master_step_HS_P3 {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega))
    (hT_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) u
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)))
    (hU_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      activeRight (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 hsq) =
        Finset.univ.filter fun u => hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a s hs1 hsq) u)
    (hP1_proj : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
      hostProjT q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitI q (m + 1) a s ∧
      hostProjU q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 hsq) = orbitJ q a s)
    (hP2_rev : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q + 1 - (m + 1)),
      shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s hs1 (by omega)) =
        orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ)))
          (q + 2 - (m + 1) - s) (by omega) (by omega)) :
    let Gk := (activeHostTower q (qAdd q m)).2
    let revWk := (shatterW q hq m).image (shatterRev q (qAdd q m))
    let revWk1 := (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1)))
    (∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ revWk1 ↔ activeRight Gk w ⊆ revWk ∧ (activeLeft Gk w ∩ revWk).Nonempty) ∧
    (∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q + 1 - (m + 1))
        (z : Fin (activeHostTower q (qAdd q (m + 1))).1),
      (hostPolLe q (qAdd_ge1 hq (m + 1)) z (orbitVert hq (m + 1) a t ht1 (by omega)) ↔
        hostProjT q (qAdd q (m + 1)) z ⊆ orbitI q (m + 1) a t) ∧
      (hostPolLe q (qAdd_ge1 hq (m + 1)) (orbitVert hq (m + 1) a t ht1 (by omega)) z ↔
        hostProjU q (qAdd q (m + 1)) z ⊆ orbitJ q a t)) ∧
    ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - (m + 1)),
        orbitVert hq (m + 1) a s hs1 (by omega) ∈ shatterW q hq (m + 1)) ∧
     (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - (m + 1)),
        orbitVert hq (m + 1) a s (by omega) (by omega) ∈ revWk1) ∧
     (∀ a : Fin (2 * q + 1), orbitVert hq (m + 1) a 1 le_rfl (by omega) ∉ revWk1) ∧
     (∀ a : Fin (2 * q + 1), orbitVert hq (m + 1) a (q + 1 - (m + 1)) (by omega) (by omega) ∉ shatterW q hq (m + 1))) := by
  have ⟨_, _, ihHS, ⟨ihP3_W, _, ihP3_notRevW, _⟩, _, _, _⟩ := ih
  intro Gk revWk revWk1
  have hrevWk1_iff : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ revWk1 ↔ activeRight Gk w ⊆ revWk ∧ (activeLeft Gk w ∩ revWk).Nonempty := fun w => by
    have hinv1 := (shatterRev_isAnti q (qAdd q (m + 1))).1
    have hinv0 := (shatterRev_isAnti q (qAdd q m)).1
    have hlr := shatterRev_lr_qAdd q m w
    dsimp only [revWk1, revWk]
    rw [Finset.mem_image]
    constructor
    · rintro ⟨u, huW, huw⟩
      have hu_eq : u = shatterRev q (qAdd q (m + 1)) w := by rw [← huw, hinv1]
      rw [hu_eq] at huW
      obtain ⟨hTsub, ⟨y, hy⟩⟩ := (mem_shatterW_succ hq m _).mp huW
      rw [hlr.1] at hTsub; rw [hlr.2] at hy
      obtain ⟨hyL, hyW⟩ := Finset.mem_inter.mp hy
      obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hyL
      refine ⟨fun z hz => ?_, ⟨x, Finset.mem_inter.mpr ⟨hxL, Finset.mem_image.mpr ⟨shatterRev q (qAdd q m) x, hyW, hinv0 x⟩⟩⟩⟩
      exact Finset.mem_image.mpr ⟨shatterRev q (qAdd q m) z, hTsub (Finset.mem_image_of_mem _ hz), hinv0 z⟩
    · rintro ⟨hUsub, ⟨x, hx⟩⟩
      obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
      obtain ⟨x0, hx0W, hxx0⟩ := Finset.mem_image.mp hxR
      refine ⟨shatterRev q (qAdd q (m + 1)) w, (mem_shatterW_succ hq m _).mpr ⟨?_, ?_⟩, hinv1 w⟩
      · rw [hlr.1]; intro z hz; obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨y0, hy0W, hyy0⟩ := Finset.mem_image.mp (hUsub hyU)
        rw [← hyy0, hinv0]; exact hy0W
      · rw [hlr.2]
        exact ⟨x0, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hxL, by rw [← hxx0, hinv0]⟩, hx0W⟩⟩
  have hHS_left : ∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q + 1 - (m + 1))
      (z : Fin (activeHostTower q (qAdd q (m + 1))).1),
      hostPolLe q (qAdd_ge1 hq (m + 1)) z (orbitVert hq (m + 1) a t ht1 (by omega)) ↔
        hostProjT q (qAdd q (m + 1)) z ⊆ orbitI q (m + 1) a t := by
    intro a t ht1 htm z
    rw [hostPolLe_qAdd_succ_left hq m, hT_orbit a t ht1 (by omega), orbitI_succ]
    constructor
    · intro hsub c hc
      obtain ⟨x, hxT, hcx⟩ := Finset.mem_biUnion.mp hc
      exact ((ihHS _ (t + 1) (by omega) (by omega) x).1.mp (Finset.mem_filter.mp (hsub hxT)).2) hcx
    · intro hsub x hxT
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (ihHS _ (t + 1) (by omega) (by omega) x).1.mpr ?_⟩
      intro c hcx; exact hsub (Finset.mem_biUnion.mpr ⟨x, hxT, hcx⟩)
  have hHS : ∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q + 1 - (m + 1))
      (z : Fin (activeHostTower q (qAdd q (m + 1))).1),
      (hostPolLe q (qAdd_ge1 hq (m + 1)) z (orbitVert hq (m + 1) a t ht1 (by omega)) ↔
        hostProjT q (qAdd q (m + 1)) z ⊆ orbitI q (m + 1) a t) ∧
      (hostPolLe q (qAdd_ge1 hq (m + 1)) (orbitVert hq (m + 1) a t ht1 (by omega)) z ↔
        hostProjU q (qAdd q (m + 1)) z ⊆ orbitJ q a t) := by
    intro a t ht1 htm z
    refine ⟨hHS_left a t ht1 htm z, ?_⟩
    rw [← hostPolLe_rev_iff q (qAdd_ge1 hq (m + 1)), hP2_rev a t ht1 htm,
      hHS_left _ (q + 2 - (m + 1) - t) (by omega) (by omega), (shatterRev_proj q (qAdd q (m + 1)) z).1]
    have hJ_img : (orbitJ q a t).image (shatterRev0 q) =
        orbitI q (m + 1) (zShift (2 * q + 1) (by omega) (shatterRev0 q a) (1 + 2 * ((m + 1 : ℕ) : ℤ)))
          (q + 2 - (m + 1) - t) := by
      rw [← (hP1_proj a t ht1 (by omega)).2, ← (shatterRev_proj q (qAdd q (m + 1)) _).1,
        hP2_rev a t ht1 htm, (hP1_proj _ _ _ _).1]
    rw [← hJ_img]
    constructor
    · intro hsub y hy
      obtain ⟨w, hw, hwy⟩ := Finset.mem_image.mp (hsub (Finset.mem_image_of_mem _ hy))
      have : w = y := by have := congrArg (shatterRev0 q) hwy; rwa [(shatterRev0_isAnti q).1, (shatterRev0_isAnti q).1] at this
      exact this ▸ hw
    · intro hsub y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image_of_mem _ (hsub hw)
  have hP3_W : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - (m + 1)),
      orbitVert hq (m + 1) a s hs1 (by omega) ∈ shatterW q hq (m + 1) := by
    intro a s hs1 hsm
    refine (mem_shatterW_succ hq m _).mpr ⟨?_, ?_⟩
    · rw [hT_orbit a s hs1 (by omega)]
      intro x hx
      exact shatterW_downset_hostPol hq m (ihP3_W _ (s + 1) (by omega) (by omega)) (Finset.mem_filter.mp hx).2
    · rw [hU_orbit a s hs1 (by omega)]
      exact ⟨orbitVert hq m a s hs1 (by omega),
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hostPolLe_refl q (qAdd_ge1 hq m) _⟩,
          ihP3_W a s hs1 (by omega)⟩⟩
  have hP3_notRevW : ∀ a : Fin (2 * q + 1), orbitVert hq (m + 1) a 1 le_rfl (by omega) ∉ revWk1 := by
    intro a hmem
    have hUsub := (hrevWk1_iff _).mp hmem |>.1
    rw [hU_orbit a 1 le_rfl (by omega)] at hUsub
    exact ihP3_notRevW a (hUsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hostPolLe_refl q (qAdd_ge1 hq m) _⟩))
  have hP3_revW : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - (m + 1)),
      orbitVert hq (m + 1) a s (by omega) (by omega) ∈ revWk1 := by
    intro a s hs2 hsm
    have hanti := shatterRev_isAnti q (qAdd q (m + 1))
    refine Finset.mem_image.mpr ⟨shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a s (by omega) (by omega)), ?_, hanti.1 _⟩
    rw [hP2_rev a s (by omega) hsm]
    exact hP3_W _ (q + 2 - (m + 1) - s) (by omega) (by omega)
  have hP3_notW : ∀ a : Fin (2 * q + 1), orbitVert hq (m + 1) a (q + 1 - (m + 1)) (by omega) (by omega) ∉ shatterW q hq (m + 1) := by
    intro a hmem
    have hrev_in : shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) a (q + 1 - (m + 1)) (by omega) (by omega)) ∈ revWk1 :=
      Finset.mem_image_of_mem _ hmem
    rw [hP2_rev a (q + 1 - (m + 1)) (by omega) le_rfl] at hrev_in
    have hs1 : q + 2 - (m + 1) - (q + 1 - (m + 1)) = 1 := by omega
    rw [orbitVert_congr hq (m + 1) rfl hs1 (h1' := le_rfl) (h2' := by omega)] at hrev_in
    exact hP3_notRevW _ hrev_in
  exact ⟨hrevWk1_iff, hHS, hP3_W, hP3_revW, hP3_notRevW, hP3_notW⟩

/-- Extracted `z ∈ W_k` contradiction for `(DAG)` in step `m → m + 1` of Theorem A1.3. -/
private lemma hostTower_master_step_DAG_notW {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega))
    (hrevWk1_iff : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1))) ↔
        activeRight (activeHostTower q (qAdd q m)).2 w ⊆
          (shatterW q hq m).image (shatterRev q (qAdd q m)) ∧
        (activeLeft (activeHostTower q (qAdd q m)).2 w ∩
          (shatterW q hq m).image (shatterRev q (qAdd q m))).Nonempty)
    (u : Fin (activeHostTower q (qAdd q (m + 1))).1) (huM : u ∈ shatterM q hq (m + 1))
    (z : Fin (activeHostTower q (qAdd q m)).1)
    (hzU : z ∈ activeRight (activeHostTower q (qAdd q m)).2 u)
    (hzW : z ∈ shatterW q hq m) : False := by
  have ⟨_, ⟨_, ihP2_out⟩, _, ⟨_, ihP3_revW, _, _⟩, _, ⟨_, ihExitW⟩, _⟩ := ih
  let Gk := (activeHostTower q (qAdd q m)).2
  let revWk := (shatterW q hq m).image (shatterRev q (qAdd q m))
  have hpiM := (Finset.mem_sdiff.mp huM).2
  have hnotW : u ∉ shatterW q hq (m + 1) := fun h => hpiM (Finset.mem_union_left _ h)
  have hnotT : ¬activeLeft Gk u ⊆ shatterW q hq m := fun hsub =>
    hnotW ((mem_shatterW_succ hq m _).mpr ⟨hsub, ⟨z, Finset.mem_inter.mpr ⟨hzU, hzW⟩⟩⟩)
  obtain ⟨x, hxT, hxNotW⟩ := Finset.not_subset.mp hnotT
  have hxz : Gk.adj x z = true := act_complete Gk u hxT hzU
  obtain ⟨a, hxa⟩ := ihExitW x z hzW hxNotW hxz
  have hxR : x ∈ revWk := hxa ▸ ihP3_revW a (q + 1 - m) (by omega) le_rfl
  have hUsubR : activeRight Gk u ⊆ revWk := fun y hyU => by
    have hxy : Gk.adj x y = true := act_complete Gk u hxT hyU
    have hyle := (ihP2_out a (q + 1 - m) (by omega) le_rfl y).mp (hxa ▸ hxy)
    have hoR : orbitVert hq m (zShift (2 * q + 1) (by omega) a 2) (q - m) (by omega) (by omega) ∈ revWk :=
      ihP3_revW _ (q - m) (by omega) (by omega)
    have hanti := shatterRev_isAnti q (qAdd q m)
    obtain ⟨u0, hu0W, hu0eq⟩ := Finset.mem_image.mp hoR
    have hcongr : orbitVert hq m (zShift (2 * q + 1) (by omega) a 2) (q + 1 - m - 1) (by omega) (by omega) =
        orbitVert hq m (zShift (2 * q + 1) (by omega) a 2) (q - m) (by omega) (by omega) :=
      orbitVert_congr hq m rfl (by omega)
    have hrev_y_le : hostPolLe q (qAdd_ge1 hq m) (shatterRev q (qAdd q m) y) u0 := by
      have h1 := (hostPolLe_rev_iff q (qAdd_ge1 hq m) _ y).mpr hyle
      rw [hcongr, ← hu0eq, hanti.1] at h1
      exact h1
    exact Finset.mem_image.mpr ⟨shatterRev q (qAdd q m) y, shatterW_downset_hostPol hq m hu0W hrev_y_le, hanti.1 y⟩
  exact hpiM (Finset.mem_union_right _ ((hrevWk1_iff u).mpr
    ⟨hUsubR, ⟨x, Finset.mem_inter.mpr ⟨hxT, hxR⟩⟩⟩))

/-- Extracted `z ∈ rev(W_k)` contradiction for `(DAG)` in step `m → m + 1` of Theorem A1.3. -/
private lemma hostTower_master_step_DAG_notR {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega))
    (hT_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun z => hostPolLe q (qAdd_ge1 hq m) z
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)))
    (hrevWk1_iff : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1))) ↔
        activeRight (activeHostTower q (qAdd q m)).2 w ⊆
          (shatterW q hq m).image (shatterRev q (qAdd q m)) ∧
        (activeLeft (activeHostTower q (qAdd q m)).2 w ∩
          (shatterW q hq m).image (shatterRev q (qAdd q m))).Nonempty)
    (hP3_W : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - (m + 1)),
      orbitVert hq (m + 1) a s hs1 (by omega) ∈ shatterW q hq (m + 1))
    (v : Fin (activeHostTower q (qAdd q (m + 1))).1) (hvM : v ∈ shatterM q hq (m + 1))
    (z : Fin (activeHostTower q (qAdd q m)).1)
    (hzT : z ∈ activeLeft (activeHostTower q (qAdd q m)).2 v)
    (hzR : z ∈ (shatterW q hq m).image (shatterRev q (qAdd q m))) : False := by
  have ⟨⟨ihP1_adj, _⟩, _, _, _, ihTri, ⟨ihExitR, _⟩, _⟩ := ih
  let Gk := (activeHostTower q (qAdd q m)).2
  let revWk := (shatterW q hq m).image (shatterRev q (qAdd q m))
  let revWk1 := (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1)))
  have hpjM := (Finset.mem_sdiff.mp hvM).2
  have hnotR : v ∉ revWk1 := fun h => hpjM (Finset.mem_union_right _ h)
  have hnotU : ¬activeRight Gk v ⊆ revWk := fun hsub =>
    hnotR ((hrevWk1_iff v).mpr ⟨hsub, ⟨z, Finset.mem_inter.mpr ⟨hzT, hzR⟩⟩⟩)
  obtain ⟨y, hyU, hyNotR⟩ := Finset.not_subset.mp hnotU
  have hzy : Gk.adj z y = true := act_complete Gk v hzT hyU
  obtain ⟨a, hya⟩ := ihExitR z y hzR hyNotR hzy
  have hz_le := (ihP1_adj a 1 le_rfl (by omega) z).mp (hya ▸ hzy)
  obtain ⟨t, ht2, hts, d, hd_le, hzeq⟩ := ihTri _ 2 le_rfl (by omega) z hz_le hzR
  have ht_eq : t = 2 := by omega
  have hd_eq : d = 0 := by omega
  subst ht_eq; subst hd_eq; rw [Nat.cast_zero, zShift_zero] at hzeq
  have hpj_eq : v = orbitVert hq (m + 1) a 1 le_rfl (by omega) := by
    have hL : activeLeft Gk v = activeLeft Gk (orbitVert hq (m + 1) a 1 le_rfl (by omega)) := by
      rw [hT_orbit a 1 le_rfl (by omega)]
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huT; exact (ihP1_adj a 1 le_rfl (by omega) u).mp (hya ▸ act_complete Gk v huT hyU)
      · intro hule; exact hostActiveLeft_isDownset (qAdd_ge1 hq m) v hzT (hzeq ▸ hule)
    exact act_ext_left Gk hL
  exact hpjM (Finset.mem_union_left _ (hpj_eq ▸ hP3_W a 1 le_rfl (by omega)))

/-- Extracted `(DAG)` clause of the inductive step `m → m + 1` of Theorem A1.3. -/
private lemma hostTower_master_step_DAG {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega))
    (hT_orbit : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
      activeLeft (activeHostTower q (qAdd q m)).2 (orbitVert hq (m + 1) a s hs1 (by omega)) =
        Finset.univ.filter fun z => hostPolLe q (qAdd_ge1 hq m) z
          (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega)))
    (hrevWk1_iff : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1))) ↔
        activeRight (activeHostTower q (qAdd q m)).2 w ⊆
          (shatterW q hq m).image (shatterRev q (qAdd q m)) ∧
        (activeLeft (activeHostTower q (qAdd q m)).2 w ∩
          (shatterW q hq m).image (shatterRev q (qAdd q m))).Nonempty)
    (hP3_W : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - (m + 1)),
      orbitVert hq (m + 1) a s hs1 (by omega) ∈ shatterW q hq (m + 1)) :
    ∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q (m + 1))).1),
      (∀ i, p i ∈ shatterM q hq (m + 1)) →
      (∀ i : Fin L, (activeHostTower q (qAdd q (m + 1))).2.adj (p i.castSucc) (p i.succ) = true) →
      L < m + 1 := by
  have ihDAG := ih.2.2.2.2.2.2.2
  let Gk := (activeHostTower q (qAdd q m)).2
  intro L p hpM hpath
  cases L with
  | zero => omega
  | succ L' =>
      have hwit : ∀ i : Fin (L' + 1), ∃ z : Fin (activeHostTower q (qAdd q m)).1,
          z ∈ activeRight Gk (p i.castSucc) ∧ z ∈ activeLeft Gk (p i.succ) ∧ z ∈ shatterM q hq m := by
        intro i
        have hadj := (hostAdj_qAdd_succ q m (p i.castSucc) (p i.succ)).mp (hpath i)
        obtain ⟨z, hz⟩ := hadj
        obtain ⟨hzU, hzT⟩ := Finset.mem_inter.mp hz
        refine ⟨z, hzU, hzT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU => ?_⟩⟩
        rcases Finset.mem_union.mp hU with hzW | hzR
        · exact hostTower_master_step_DAG_notW hq m hm1 ih hrevWk1_iff (p i.castSucc) (hpM i.castSucc) z hzU hzW
        · exact hostTower_master_step_DAG_notR hq m hm1 ih hT_orbit hrevWk1_iff hP3_W (p i.succ) (hpM i.succ) z hzT hzR
      choose z hzU hzT hzM using hwit
      have hz_path : ∀ i : Fin L', Gk.adj (z i.castSucc) (z i.succ) = true := fun i =>
        act_complete Gk (p i.castSucc.succ) (hzT i.castSucc) (hzU i.succ)
      have hlt := ihDAG L' z hzM hz_path
      omega

/-- Inductive step `m → m + 1` of Theorem A1.3. -/
private lemma hostTower_master_7clause_step {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm1 : m + 1 ≤ q - 1)
    (ih : Host7ClauseProp hq m (by omega)) :
    Host7ClauseProp hq (m + 1) hm1 := by
  obtain ⟨hT_orbit, hU_orbit, hP1_adj, hP1_proj, hP2_rev, hP2_out⟩ :=
    hostTower_master_7clause_step_P1P2 hq m hm1 ih
  obtain ⟨hrevWk1_iff, hHS, hP3_W, hP3_revW, hP3_notRevW, hP3_notW⟩ :=
    hostTower_master_step_HS_P3 hq m hm1 ih hT_orbit hU_orbit hP1_proj hP2_rev
  have ⟨⟨ihP1_adj, _⟩, _, _, _, ihTri, ⟨ihExitR, _⟩, ⟨ihInter, _⟩⟩ := ih
  unfold Host7ClauseProp; dsimp only
  let Gk := (activeHostTower q (qAdd q m)).2
  let Gk1 := (activeHostTower q (qAdd q (m + 1))).2
  let revWk := (shatterW q hq m).image (shatterRev q (qAdd q m))
  let revWk1 := (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1)))
  have hTri_gen := hostTower_master_step_triGen hq m hm1 ih hT_orbit hU_orbit
    (fun a t ht1 htm z => (hHS a t ht1 (by omega) z).1)
  have hTri : ∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - (m + 1))
      (w : Fin (activeHostTower q (qAdd q (m + 1))).1),
      hostPolLe q (qAdd_ge1 hq (m + 1)) w (orbitVert hq (m + 1) a s (by omega) (by omega)) → w ∈ revWk1 →
      ∃ (t : ℕ) (ht2 : 2 ≤ t) (hts : t ≤ s) (d : ℕ) (_ : d ≤ s - t),
        w = orbitVert hq (m + 1) (zShift (2 * q + 1) (by omega) a (d : ℤ)) t (by omega) (by omega) := by
    intro a s hs2 hsm w hle hwR
    obtain ⟨t, ht1, hts, d, hd_le, hweq⟩ := hTri_gen a s (by omega) (by omega) w hle ((hrevWk1_iff w).mp hwR).2
    have ht2 : 2 ≤ t := by
      by_contra hlt; have ht_eq : t = 1 := by omega
      subst ht_eq; exact hP3_notRevW _ (hweq ▸ hwR)
    exact ⟨t, ht2, hts, d, hd_le, hweq⟩
  have hExitR : ∀ u v : Fin (activeHostTower q (qAdd q (m + 1))).1, u ∈ revWk1 → v ∉ revWk1 → Gk1.adj u v = true →
      ∃ a : Fin (2 * q + 1), v = orbitVert hq (m + 1) a 1 le_rfl (by omega) := by
    intro u v huR hvNotR huv
    have huv' := (hostAdj_qAdd_succ q m u v).mp huv
    obtain ⟨x, hx⟩ := huv'
    obtain ⟨hxU, hxT⟩ := Finset.mem_inter.mp hx
    have hxR : x ∈ revWk := ((hrevWk1_iff u).mp huR).1 hxU
    have hnotU : ¬activeRight Gk v ⊆ revWk := fun hsub =>
      hvNotR ((hrevWk1_iff v).mpr ⟨hsub, ⟨x, Finset.mem_inter.mpr ⟨hxT, hxR⟩⟩⟩)
    obtain ⟨y, hyU, hyNotR⟩ := Finset.not_subset.mp hnotU
    have hxy : Gk.adj x y = true := act_complete Gk v hxT hyU
    obtain ⟨a, hya⟩ := ihExitR x y hxR hyNotR hxy
    have hx_le := (ihP1_adj a 1 le_rfl (by omega) x).mp (hya ▸ hxy)
    obtain ⟨t, ht2, hts, d, hd_le, hxeq⟩ := ihTri _ 2 le_rfl (by omega) x hx_le hxR
    have ht_eq : t = 2 := by omega
    have hd_eq : d = 0 := by omega
    subst ht_eq; subst hd_eq; rw [Nat.cast_zero, zShift_zero] at hxeq
    refine ⟨a, act_ext_left Gk ?_⟩
    rw [hT_orbit a 1 le_rfl (by omega)]
    ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hzT; exact (ihP1_adj a 1 le_rfl (by omega) z).mp (hya ▸ act_complete Gk v hzT hyU)
    · intro hzle; exact hostActiveLeft_isDownset (qAdd_ge1 hq m) v hxT (hxeq ▸ hzle)
  have hExitW : ∀ u v : Fin (activeHostTower q (qAdd q (m + 1))).1,
      v ∈ shatterW q hq (m + 1) → u ∉ shatterW q hq (m + 1) → Gk1.adj u v = true →
      ∃ a : Fin (2 * q + 1), u = orbitVert hq (m + 1) a (q + 1 - (m + 1)) (by omega) (by omega) := by
    intro u v hvW huNotW huv
    have hanti := shatterRev_isAnti q (qAdd q (m + 1))
    have hrvR : shatterRev q (qAdd q (m + 1)) v ∈ revWk1 := Finset.mem_image_of_mem _ hvW
    have hruNotR : shatterRev q (qAdd q (m + 1)) u ∉ revWk1 := fun h => huNotW <| by
      obtain ⟨z, hzW, hzeq⟩ := Finset.mem_image.mp h
      have : z = u := by have := congrArg (shatterRev q (qAdd q (m + 1))) hzeq; rwa [hanti.1, hanti.1] at this
      exact this ▸ hzW
    have hrev_adj : Gk1.adj (shatterRev q (qAdd q (m + 1)) v) (shatterRev q (qAdd q (m + 1)) u) = true := by
      rw [hanti.2]; exact huv
    obtain ⟨b, hru_eq⟩ := hExitR _ _ hrvR hruNotR hrev_adj
    have hu_eq : u = shatterRev q (qAdd q (m + 1)) (orbitVert hq (m + 1) b 1 le_rfl (by omega)) := by
      rw [← hru_eq, hanti.1]
    rw [hP2_rev b 1 le_rfl (by omega)] at hu_eq
    refine ⟨zShift (2 * q + 1) (by omega) (shatterRev0 q b) (1 + 2 * ((m + 1 : ℕ) : ℤ)), ?_⟩
    exact hu_eq.trans (orbitVert_congr hq (m + 1) rfl (by omega))
  have hInter : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1, w ∈ shatterW q hq (m + 1) → w ∈ revWk1 →
      ∃ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q - (m + 1)),
        w = orbitVert hq (m + 1) a s (by omega) (by omega) := by
    intro w hwW hwR
    obtain ⟨y, hy⟩ := ((mem_shatterW_succ hq m w).mp hwW).2
    obtain ⟨hyU, hyW⟩ := Finset.mem_inter.mp hy
    have hyR : y ∈ revWk := ((hrevWk1_iff w).mp hwR).1 hyU
    obtain ⟨a, s, hs2, hsm, hya⟩ := ihInter y hyW hyR
    have hw_le : hostPolLe q (qAdd_ge1 hq (m + 1)) w (orbitVert hq (m + 1) a s (by omega) (by omega)) := by
      rw [hostPolLe_qAdd_succ_right hq m, hU_orbit a s (by omega) (by omega)]
      exact fun z hz => hostActiveRight_isUpset (qAdd_ge1 hq m) w hyU (hya ▸ (Finset.mem_filter.mp hz).2)
    obtain ⟨t, ht2, hts, d, hd_le, hweq⟩ := hTri a s hs2 (by omega) w hw_le hwR
    have htm : t ≤ q - (m + 1) := by
      by_contra hgt
      have hteq : t = q + 1 - (m + 1) := by omega
      subst hteq; exact hP3_notW _ (hweq ▸ hwW)
    exact ⟨zShift (2 * q + 1) (by omega) a (d : ℤ), t, ht2, htm, hweq⟩
  have hDAG := hostTower_master_step_DAG hq m hm1 ih hT_orbit hrevWk1_iff hP3_W
  exact ⟨⟨hP1_adj, hP1_proj⟩, ⟨hP2_rev, hP2_out⟩, hHS,
    ⟨hP3_W, hP3_revW, hP3_notRevW, hP3_notW⟩, hTri, ⟨hExitR, hExitW⟩, ⟨hInter, hDAG⟩⟩

/-- **Theorem A1.3 (`V83` — Master 7-Clause All-`q` Induction on `O_k(s)`, `W_k`, `rev(W_k)`, `M_k`):**
    Simultaneously establishes ALL SEVEN clauses `(P1), (P2), (HS), (P3), (Tri), (Exit), (Inter & DAG)`
    for EVERY `q ≥ 2` and EVERY `0 ≤ m ≤ q - 1` (`k = q + m ∈ [q, 2q - 1]`)! -/
theorem hostTower_master_7clause_induction {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ) (hm : m ≤ q - 1),
      let G := (activeHostTower q (qAdd q m)).2
      let revW := (shatterW q hq m).image (shatterRev q (qAdd q m))
      let ck : ℤ := 1 + 2 * (m : ℤ)
      ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q),
          ∀ w : Fin (activeHostTower q (qAdd q m)).1,
            G.adj w (orbitVert hq m a s hs1 (by omega)) = true ↔
              hostPolLe q (qAdd_ge1 hq m) w (orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) (s + 1) (by omega) (by omega))) ∧
       (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsq : s ≤ q + 1),
          hostProjT q (qAdd q m) (orbitVert hq m a s hs1 hsq) = orbitI q m a s ∧
          hostProjU q (qAdd q m) (orbitVert hq m a s hs1 hsq) = orbitJ q a s)) ∧
      ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q + 1 - m),
          shatterRev q (qAdd q m) (orbitVert hq m a s hs1 (by omega)) =
            orbitVert hq m (zShift (2 * q + 1) (by omega) (shatterRev0 q a) ck) (q + 2 - m - s) (by omega) (by omega)) ∧
       (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m),
          ∀ w : Fin (activeHostTower q (qAdd q m)).1,
            G.adj (orbitVert hq m a s (by omega) (by omega)) w = true ↔
              hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m (zShift (2 * q + 1) (by omega) a 2) (s - 1) (by omega) (by omega)) w)) ∧
      (∀ (a : Fin (2 * q + 1)) (t : ℕ) (ht1 : 1 ≤ t) (htm : t ≤ q + 1 - m) (z : Fin (activeHostTower q (qAdd q m)).1),
        (hostPolLe q (qAdd_ge1 hq m) z (orbitVert hq m a t ht1 (by omega)) ↔ hostProjT q (qAdd q m) z ⊆ orbitI q m a t) ∧
        (hostPolLe q (qAdd_ge1 hq m) (orbitVert hq m a t ht1 (by omega)) z ↔ hostProjU q (qAdd q m) z ⊆ orbitJ q a t)) ∧
      ((∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs1 : 1 ≤ s) (hsm : s ≤ q - m),
          orbitVert hq m a s hs1 (by omega) ∈ shatterW q hq m) ∧
       (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m),
          orbitVert hq m a s (by omega) (by omega) ∈ revW) ∧
       (∀ a : Fin (2 * q + 1), orbitVert hq m a 1 le_rfl (by omega) ∉ revW) ∧
       (∀ a : Fin (2 * q + 1), orbitVert hq m a (q + 1 - m) (by omega) (by omega) ∉ shatterW q hq m)) ∧
      (∀ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q + 1 - m)
          (w : Fin (activeHostTower q (qAdd q m)).1),
        hostPolLe q (qAdd_ge1 hq m) w (orbitVert hq m a s (by omega) (by omega)) → w ∈ revW →
        ∃ (t : ℕ) (ht2 : 2 ≤ t) (hts : t ≤ s) (d : ℕ) (_ : d ≤ s - t),
          w = orbitVert hq m (zShift (2 * q + 1) (by omega) a (d : ℤ)) t (by omega) (by omega)) ∧
      ((∀ u v : Fin (activeHostTower q (qAdd q m)).1, u ∈ revW → v ∉ revW → G.adj u v = true →
          ∃ a : Fin (2 * q + 1), v = orbitVert hq m a 1 le_rfl (by omega)) ∧
       (∀ u v : Fin (activeHostTower q (qAdd q m)).1, v ∈ shatterW q hq m → u ∉ shatterW q hq m → G.adj u v = true →
          ∃ a : Fin (2 * q + 1), u = orbitVert hq m a (q + 1 - m) (by omega) (by omega))) ∧
      ((∀ w : Fin (activeHostTower q (qAdd q m)).1, w ∈ shatterW q hq m → w ∈ revW →
          ∃ (a : Fin (2 * q + 1)) (s : ℕ) (hs2 : 2 ≤ s) (hsm : s ≤ q - m),
            w = orbitVert hq m a s (by omega) (by omega)) ∧
       (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q m)).1),
          (∀ i, p i ∈ shatterM q hq m) →
          (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) →
          L < m)) := by
  intro m; induction m with
  | zero => intro _; exact hostTower_master_7clause_base hq
  | succ m ih => intro hm1; exact hostTower_master_7clause_step hq m hm1 (ih (by omega))

/-! ### Theorem A1.4 (`V83` — COMPLETE ZERO-GAP ANALYTIC ALL-`q` SINGLE-ORBIT SHATTER!) -/

/-- Extracted portal injectivity at level `qAdd q (m + 1)` (`m = q - 1`). -/
private lemma hostTower_depth2q_portal_inj {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : m = q - 1) :
    Function.Injective fun a : Fin (2 * q + 1) =>
      polarR (activeHostTower q (qAdd q m)).2 (hostTower_galois_polarity_rigidity hq (qAdd q m))
        (orbitVert hq m a 1 le_rfl (by omega)) := by
  have hInd := hostTower_master_7clause_induction hq m (by omega)
  obtain ⟨⟨_, hP1_proj⟩, _, hHS, _, _, _, _⟩ := hInd
  let Gk := (activeHostTower q (qAdd q m)).2
  let hPk := hostTower_galois_polarity_rigidity hq (qAdd q m)
  let portal (a : Fin (2 * q + 1)) : Fin (activeHostTower q (qAdd q (m + 1))).1 :=
    polarR Gk hPk (orbitVert hq m a 1 le_rfl (by omega))
  intro a₁ a₂ heq
  dsimp only at heq
  have hU : activeRight Gk (portal a₁) = activeRight Gk (portal a₂) := by
    dsimp only [portal, Gk, hPk]; rw [heq]
  have hU_proj : hostProjU q (qAdd q (m + 1)) (portal a₁) = hostProjU q (qAdd q (m + 1)) (portal a₂) := by
    rw [hostProjU_qAdd_succ q m, hostProjU_qAdd_succ q m, hU]
  have hproj_eq : ∀ a, hostProjU q (qAdd q (m + 1)) (portal a) = orbitJ q a 1 := fun a => by
    rw [hostProjU_qAdd_succ q m]; dsimp only [portal]; rw [polarR_right]
    ext y; simp only [Finset.mem_biUnion, mem_outCommon, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨u, hu, hyu⟩
      have hle := (hostPolLe_inNbrs_iff hq (qAdd_ge1 hq m) (orbitVert hq m a 1 le_rfl (by omega)) u).mp hu
      exact (hHS a 1 le_rfl (by omega) u).2.mp hle hyu
    · intro hy
      exact ⟨orbitVert hq m a 1 le_rfl (by omega), fun t ht => ht, (hP1_proj a 1 le_rfl (by omega)).2.symm ▸ hy⟩
  rw [hproj_eq a₁, hproj_eq a₂] at hU_proj
  obtain ⟨d, hds, hda⟩ := (cycInt_subset_iff q _ _ (by omega) (by omega)).mp hU_proj.subset
  have hd0 : d = 0 := by omega
  subst hd0; rw [Nat.cast_zero, zShift_zero] at hda
  have hsub := congrArg (fun x => zShift (2 * q + 1) (by omega) x (-((1 + q - 1 : ℕ) : ℤ))) hda
  simp only [zShift_add, add_neg_cancel, zShift_zero] at hsub
  exact hsub

/-- Extracted portal & `M_k` exclusion at level `qAdd q (m + 1)` (`m = q - 1`). -/
private lemma hostTower_depth2q_portal_raw {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : m = q - 1) :
    let Gk := (activeHostTower q (qAdd q m)).2
    let Wk := shatterW q hq m
    let revWk := Wk.image (shatterRev q (qAdd q m))
    let Mk := shatterM q hq m
    Disjoint Wk revWk ∧
    (∀ u ∈ Mk, ∀ v ∈ Wk, Gk.adj u v = false) ∧
    (∀ u ∈ revWk, ∀ v ∈ Mk, Gk.adj u v = false) ∧
    (∃ Ostar_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1),
      Ostar_raw.card = 2 * q + 1 ∧
      ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
        w ∈ Ostar_raw ↔ (activeLeft Gk w ∩ revWk).Nonempty ∧ (activeRight Gk w ∩ Wk).Nonempty) := by
  have hInd := hostTower_master_7clause_induction hq m (by omega)
  obtain ⟨⟨hP1_adj, _⟩, ⟨_, _⟩, _,
    ⟨hP3_W, hP3_revW, _, _⟩, hTri, ⟨hExitR, hExitW⟩, ⟨hInter, _⟩⟩ := hInd
  intro Gk Wk revWk Mk
  have hDisj_k : Disjoint Wk revWk := Finset.disjoint_left.mpr fun w hwW hwR => by
    obtain ⟨_, s, hs2, hsm, _⟩ := hInter w hwW hwR; omega
  have hMatch_k : ∀ u v : Fin (activeHostTower q (qAdd q m)).1,
      u ∈ revWk → v ∈ Wk → Gk.adj u v = true →
      ∃ a : Fin (2 * q + 1),
        v = orbitVert hq m a 1 le_rfl (by omega) ∧
        u = orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) 2 (by omega) (by omega) := by
    intro u v huR hvW huv
    have hvNotR : v ∉ revWk := Finset.disjoint_left.mp hDisj_k hvW
    obtain ⟨a, hva⟩ := hExitR u v huR hvNotR huv
    have hule := (hP1_adj a 1 le_rfl (by omega) u).mp (hva ▸ huv)
    obtain ⟨t, ht2, hts, d, hd_le, hueq⟩ := hTri _ 2 le_rfl (by omega) u hule huR
    have ht_eq : t = 2 := by omega
    have hd_eq : d = 0 := by omega
    subst ht_eq; subst hd_eq; rw [Nat.cast_zero, zShift_zero] at hueq
    exact ⟨a, hva, hueq⟩
  have hNo_Mk_Wk : ∀ u ∈ Mk, ∀ v ∈ Wk, Gk.adj u v = false := fun u huM v hvW => by
    by_contra h; have huv : Gk.adj u v = true := Bool.eq_true_of_not_eq_false h
    have huNotW : u ∉ Wk := fun hW => (Finset.mem_sdiff.mp huM).2 (Finset.mem_union_left _ hW)
    obtain ⟨a, hua⟩ := hExitW u v hvW huNotW huv
    have huR : u ∈ revWk := hua ▸ hP3_revW a (q + 1 - m) (by omega) le_rfl
    exact (Finset.mem_sdiff.mp huM).2 (Finset.mem_union_right _ huR)
  have hNo_revWk_Mk : ∀ u ∈ revWk, ∀ v ∈ Mk, Gk.adj u v = false := fun u huR v hvM => by
    by_contra h; have huv : Gk.adj u v = true := Bool.eq_true_of_not_eq_false h
    have hvNotR : v ∉ revWk := fun hR => (Finset.mem_sdiff.mp hvM).2 (Finset.mem_union_right _ hR)
    obtain ⟨a, hva⟩ := hExitR u v huR hvNotR huv
    exact (Finset.mem_sdiff.mp hvM).2 (Finset.mem_union_left _ (hva ▸ hP3_W a 1 le_rfl (by omega)))
  let hPk := hostTower_galois_polarity_rigidity hq (qAdd q m)
  let portal (a : Fin (2 * q + 1)) : Fin (activeHostTower q (qAdd q (m + 1))).1 :=
    polarR Gk hPk (orbitVert hq m a 1 le_rfl (by omega))
  let Ostar_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1) := Finset.univ.image portal
  have hOstar_iff : ∀ w : Fin (activeHostTower q (qAdd q (m + 1))).1,
      w ∈ Ostar_raw ↔ (activeLeft Gk w ∩ revWk).Nonempty ∧ (activeRight Gk w ∩ Wk).Nonempty := by
    intro w; constructor
    · intro hw
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hw
      have hu_in : orbitVert hq m (zShift (2 * q + 1) (by omega) a (-2)) 2 (by omega) (by omega) ∈
          activeLeft Gk (portal a) := by
        dsimp only [portal]; rw [polarR_left, OrientedDigraph.inNbrs, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (hP1_adj a 1 le_rfl (by omega) _).mpr (hostPolLe_refl q (qAdd_ge1 hq m) _)⟩
      have hv_in : orbitVert hq m a 1 le_rfl (by omega) ∈ activeRight Gk (portal a) := by
        dsimp only [portal]; rw [polarR_right, mem_outCommon]
        exact fun t ht => (Finset.mem_filter.mp ht).2
      exact ⟨⟨_, Finset.mem_inter.mpr ⟨hu_in, hP3_revW _ 2 le_rfl (by omega)⟩⟩,
             ⟨_, Finset.mem_inter.mpr ⟨hv_in, hP3_W a 1 le_rfl (by omega)⟩⟩⟩
    · rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      obtain ⟨huT, huR⟩ := Finset.mem_inter.mp hu
      obtain ⟨hvU, hvW⟩ := Finset.mem_inter.mp hv
      have huv : Gk.adj u v = true := act_complete Gk w huT hvU
      obtain ⟨a, hva, hua⟩ := hMatch_k u v huR hvW huv
      refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (act_ext_left Gk ?_).symm⟩
      dsimp only [portal]; rw [polarR_left]
      ext z; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hzT; exact hva ▸ act_complete Gk w hzT hvU
      · intro hz_adj
        have hzle := (hP1_adj a 1 le_rfl (by omega) z).mp hz_adj
        exact hostActiveLeft_isDownset (qAdd_ge1 hq m) w huT (hua ▸ hzle)
  have hOstar_card : Ostar_raw.card = 2 * q + 1 := by
    have hinj : Function.Injective portal := fun a b h => hostTower_depth2q_portal_inj hq m hm h
    dsimp only [Ostar_raw]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  exact ⟨hDisj_k, hNo_Mk_Wk, hNo_revWk_Mk, Ostar_raw, hOstar_card, hOstar_iff⟩

/-- Extracted `W_{2q}` characterization at level `qAdd q (m + 1)`. -/
private lemma hostTower_depth2q_W2_iff {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (hDisj_k : Disjoint (shatterW q hq m) ((shatterW q hq m).image (shatterRev q (qAdd q m))))
    (hNo_Mk_Wk : ∀ u ∈ shatterM q hq m, ∀ v ∈ shatterW q hq m, (activeHostTower q (qAdd q m)).2.adj u v = false)
    (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    w ∈ shatterW q hq (m + 1) ↔
      Disjoint (activeLeft (activeHostTower q (qAdd q m)).2 w) ((shatterW q hq m).image (shatterRev q (qAdd q m))) ∧
      (activeRight (activeHostTower q (qAdd q m)).2 w ∩ shatterW q hq m).Nonempty := by
  let Gk := (activeHostTower q (qAdd q m)).2
  let Wk := shatterW q hq m
  let revWk := Wk.image (shatterRev q (qAdd q m))
  let Mk := shatterM q hq m
  constructor
  · intro hw
    obtain ⟨hTsub, hUne⟩ := (mem_shatterW_succ hq m w).mp hw
    exact ⟨Finset.disjoint_left.mpr fun x hxT hxR => Finset.disjoint_left.mp hDisj_k (hTsub hxT) hxR, hUne⟩
  · rintro ⟨hdisj, ⟨y, hy⟩⟩
    obtain ⟨hyU, hyW⟩ := Finset.mem_inter.mp hy
    refine (mem_shatterW_succ hq m w).mpr ⟨fun x hxT => ?_, ⟨y, hy⟩⟩
    by_contra hxNotW
    have hxNotR : x ∉ revWk := Finset.disjoint_left.mp hdisj hxT
    have hxM : x ∈ Mk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · exact hxNotW h1
      · exact hxNotR h2⟩
    have hxy := act_complete Gk w hxT hyU
    rw [hNo_Mk_Wk x hxM y hyW] at hxy; cases hxy

/-- Extracted `rev(W_{2q})` characterization at level `qAdd q (m + 1)`. -/
private lemma hostTower_depth2q_revW2_iff {q : ℕ} (hq : 2 ≤ q) (m : ℕ)
    (hDisj_k : Disjoint (shatterW q hq m) ((shatterW q hq m).image (shatterRev q (qAdd q m))))
    (hNo_Mk_Wk : ∀ u ∈ shatterM q hq m, ∀ v ∈ shatterW q hq m, (activeHostTower q (qAdd q m)).2.adj u v = false)
    (w : Fin (activeHostTower q (qAdd q (m + 1))).1) :
    w ∈ (shatterW q hq (m + 1)).image (shatterRev q (qAdd q (m + 1))) ↔
      (activeLeft (activeHostTower q (qAdd q m)).2 w ∩ ((shatterW q hq m).image (shatterRev q (qAdd q m)))).Nonempty ∧
      Disjoint (activeRight (activeHostTower q (qAdd q m)).2 w) (shatterW q hq m) := by
  have hW2_iff := hostTower_depth2q_W2_iff hq m hDisj_k hNo_Mk_Wk
  have hinv1 := (shatterRev_isAnti q (qAdd q (m + 1))).1
  have hinv0 := (shatterRev_isAnti q (qAdd q m)).1
  have hlr := shatterRev_lr_qAdd q m w
  rw [Finset.mem_image]
  constructor
  · rintro ⟨u, huW, huw⟩
    have hueq : u = shatterRev q (qAdd q (m + 1)) w := by rw [← huw, hinv1]
    rw [hueq, hW2_iff] at huW
    obtain ⟨hdisj, ⟨y, hy⟩⟩ := huW
    rw [hlr.1] at hdisj; rw [hlr.2] at hy
    obtain ⟨hyL, hyW⟩ := Finset.mem_inter.mp hy
    obtain ⟨x, hxL, rfl⟩ := Finset.mem_image.mp hyL
    refine ⟨⟨x, Finset.mem_inter.mpr ⟨hxL, Finset.mem_image.mpr ⟨shatterRev q (qAdd q m) x, hyW, hinv0 x⟩⟩⟩,
      Finset.disjoint_left.mpr fun z hzU hzW => ?_⟩
    exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ hzU) (Finset.mem_image_of_mem _ hzW)
  · rintro ⟨⟨x, hx⟩, hdisj⟩
    obtain ⟨hxL, hxR⟩ := Finset.mem_inter.mp hx
    obtain ⟨x0, hx0W, hxx0⟩ := Finset.mem_image.mp hxR
    refine ⟨shatterRev q (qAdd q (m + 1)) w, (hW2_iff _).mpr ⟨?_, ?_⟩, hinv1 w⟩
    · rw [hlr.1]; exact Finset.disjoint_left.mpr fun z hzU hzR => by
        obtain ⟨y, hyU, rfl⟩ := Finset.mem_image.mp hzU
        obtain ⟨y0, hy0W, hyy0⟩ := Finset.mem_image.mp hzR
        have hy0eq : y0 = y := by have := congrArg (shatterRev q (qAdd q m)) hyy0; rwa [hinv0, hinv0] at this
        exact Finset.disjoint_left.mp hdisj hyU (hy0eq ▸ hy0W)
    · rw [hlr.2]; exact ⟨x0, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x, hxL, by rw [← hxx0, hinv0]⟩, hx0W⟩⟩

/-- Extracted `(DAG)` bound on `M_{2q}` at level `qAdd q (m + 1)` (`m = q - 1`). -/
private lemma hostTower_depth2q_DAG_raw {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : m = q - 1) :
    let Gk := (activeHostTower q (qAdd q m)).2
    let Wk := shatterW q hq m
    let revWk := Wk.image (shatterRev q (qAdd q m))
    let M2_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1) :=
      Finset.univ.filter fun w => Disjoint (activeLeft Gk w) revWk ∧ Disjoint (activeRight Gk w) Wk
    ∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q (m + 1))).1),
      (∀ i, p i ∈ M2_raw) →
      (∀ i : Fin L, (activeHostTower q (qAdd q (m + 1))).2.adj (p i.castSucc) (p i.succ) = true) →
      L < q := by
  have hDAG := (hostTower_master_7clause_induction hq m (by omega)).2.2.2.2.2.2.2
  intro Gk Wk revWk M2_raw L p hpM hpath
  cases L with
  | zero => omega
  | succ L' =>
      have hwit : ∀ i : Fin (L' + 1), ∃ x : Fin (activeHostTower q (qAdd q m)).1,
          x ∈ activeRight Gk (p i.castSucc) ∧ x ∈ activeLeft Gk (p i.succ) ∧ x ∈ shatterM q hq m := by
        intro i
        have huv := (hostAdj_qAdd_succ q m (p i.castSucc) (p i.succ)).mp (hpath i)
        obtain ⟨x, hx⟩ := huv
        obtain ⟨hxU, hxT⟩ := Finset.mem_inter.mp hx
        refine ⟨x, hxU, hxT, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU => ?_⟩⟩
        rcases Finset.mem_union.mp hU with hxW | hxR
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hpM i.castSucc)).2.2 hxU hxW
        · exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hpM i.succ)).2.1 hxT hxR
      choose z hzU hzT hzM using hwit
      have hlt := hDAG L' z hzM fun i => act_complete Gk (p i.castSucc.succ) (hzT i.castSucc) (hzU i.succ)
      omega

/-- Extracted 4-way structural partition at level `qAdd q (m + 1)` (`m = q - 1`). -/
private lemma hostTower_depth2q_struct_at_succ {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (hm : m = q - 1) :
    let G := (activeHostTower q (qAdd q (m + 1))).2
    let W := shatterW q hq (m + 1)
    let revW := W.image (shatterRev q (qAdd q (m + 1)))
    ∃ Ostar M : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1),
      Ostar.card = 2 * q + 1 ∧
      Disjoint W M ∧ Disjoint W revW ∧ Disjoint M revW ∧
      Finset.univ \ Ostar = W ∪ M ∪ revW ∧
      (∀ u ∈ revW, ∀ v ∈ W, G.adj u v = false) ∧
      (∀ u ∈ revW, ∀ v ∈ M, G.adj u v = false) ∧
      (∀ u ∈ M, ∀ v ∈ W, G.adj u v = false) ∧
      (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q (m + 1))).1),
        (∀ i, p i ∈ M) → (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) → L < q) := by
  obtain ⟨hDisj_k, hNo_Mk_Wk, hNo_revWk_Mk, Ostar_raw, hOstar_card, hOstar_iff⟩ :=
    hostTower_depth2q_portal_raw hq m hm
  have hW2_iff := hostTower_depth2q_W2_iff hq m hDisj_k hNo_Mk_Wk
  have hrevW2_iff := hostTower_depth2q_revW2_iff hq m hDisj_k hNo_Mk_Wk
  let Gk := (activeHostTower q (qAdd q m)).2
  let Gk1 := (activeHostTower q (qAdd q (m + 1))).2
  let Wk := shatterW q hq m
  let revWk := Wk.image (shatterRev q (qAdd q m))
  let Mk := shatterM q hq m
  let W2_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1) := shatterW q hq (m + 1)
  let revW2_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1) :=
    W2_raw.image (shatterRev q (qAdd q (m + 1)))
  let M2_raw : Finset (Fin (activeHostTower q (qAdd q (m + 1))).1) :=
    Finset.univ.filter fun w => Disjoint (activeLeft Gk w) revWk ∧ Disjoint (activeRight Gk w) Wk
  have hD_WM : Disjoint W2_raw M2_raw := Finset.disjoint_left.mpr fun w hwW hwM => by
    obtain ⟨y, hy⟩ := ((hW2_iff w).mp hwW).2
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hwM).2.2 (Finset.mem_inter.mp hy).1 (Finset.mem_inter.mp hy).2
  have hD_WR : Disjoint W2_raw revW2_raw := Finset.disjoint_left.mpr fun w hwW hwR => by
    obtain ⟨x, hx⟩ := ((hrevW2_iff w).mp hwR).1
    exact Finset.disjoint_left.mp ((hW2_iff w).mp hwW).1 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have hD_MR : Disjoint M2_raw revW2_raw := Finset.disjoint_left.mpr fun w hwM hwR => by
    obtain ⟨x, hx⟩ := ((hrevW2_iff w).mp hwR).1
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp hwM).2.1 (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2
  have hPart_raw : Finset.univ \ Ostar_raw = W2_raw ∪ M2_raw ∪ revW2_raw := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
      W2_raw, revW2_raw, hOstar_iff, hW2_iff, hrevW2_iff, M2_raw, Finset.mem_filter,
      Gk, Wk, revWk]
    set A := activeLeft (activeHostTower q (qAdd q m)).2 w
    set B := activeRight (activeHostTower q (qAdd q m)).2 w
    set R := (shatterW q hq m).image (shatterRev q (qAdd q m))
    set W0 := shatterW q hq m
    have h1 : Disjoint A R ↔ ¬(A ∩ R).Nonempty := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty]
    have h2 : Disjoint B W0 ↔ ¬(B ∩ W0).Nonempty := by
      rw [Finset.disjoint_iff_inter_eq_empty, Finset.not_nonempty_iff_eq_empty]
    rw [h1, h2]
    by_cases ha : (A ∩ R).Nonempty <;> by_cases hb : (B ∩ W0).Nonempty <;> simp [ha, hb]
  have hNo_RW : ∀ u ∈ revW2_raw, ∀ v ∈ W2_raw, Gk1.adj u v = false := fun u huR v hvW => by
    by_contra h; have huv := (hostAdj_qAdd_succ q m u v).mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨x, hx⟩ := huv
    have hxU := (Finset.mem_inter.mp hx).1; have hxT := (Finset.mem_inter.mp hx).2
    have hxW : x ∈ Wk := ((mem_shatterW_succ hq m v).mp hvW).1 hxT
    exact Finset.disjoint_left.mp ((hrevW2_iff u).mp huR).2 hxU hxW
  have hNo_RM : ∀ u ∈ revW2_raw, ∀ v ∈ M2_raw, Gk1.adj u v = false := fun u huR v hvM => by
    by_contra h; have huv := (hostAdj_qAdd_succ q m u v).mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨x, hx⟩ := huv
    have hxU := (Finset.mem_inter.mp hx).1; have hxT := (Finset.mem_inter.mp hx).2
    have hxNotW : x ∉ Wk := Finset.disjoint_left.mp ((hrevW2_iff u).mp huR).2 hxU
    have hxNotR : x ∉ revWk := Finset.disjoint_left.mp (Finset.mem_filter.mp hvM).2.1 hxT
    have hxM : x ∈ Mk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hU => by
      rcases Finset.mem_union.mp hU with h1 | h2
      · exact hxNotW h1
      · exact hxNotR h2⟩
    obtain ⟨z, hz⟩ := ((hrevW2_iff u).mp huR).1
    have hzx : Gk.adj z x = true := act_complete Gk u (Finset.mem_inter.mp hz).1 hxU
    rw [hNo_revWk_Mk z (Finset.mem_inter.mp hz).2 x hxM] at hzx; cases hzx
  have hNo_MW : ∀ u ∈ M2_raw, ∀ v ∈ W2_raw, Gk1.adj u v = false := fun u huM v hvW => by
    by_contra h; have huv := (hostAdj_qAdd_succ q m u v).mp (Bool.eq_true_of_not_eq_false h)
    obtain ⟨x, hx⟩ := huv
    have hxW : x ∈ Wk := ((mem_shatterW_succ hq m v).mp hvW).1 (Finset.mem_inter.mp hx).2
    exact Finset.disjoint_left.mp (Finset.mem_filter.mp huM).2.2 (Finset.mem_inter.mp hx).1 hxW
  have hDAG_raw := hostTower_depth2q_DAG_raw hq m hm
  exact ⟨Ostar_raw, M2_raw, hOstar_card, hD_WM, hD_WR, hD_MR, hPart_raw, hNo_RW, hNo_RM, hNo_MW, hDAG_raw⟩

/-- Extracted 4-way structural partition at level `qAdd q q` (`= 2q`) for Theorem A1.4. -/
private lemma hostTower_depth2q_struct_at_qq {q : ℕ} (hq : 2 ≤ q) :
    let G := (activeHostTower q (qAdd q q)).2
    let W := shatterW q hq q
    let revW := W.image (shatterRev q (qAdd q q))
    ∃ Ostar M : Finset (Fin (activeHostTower q (qAdd q q)).1),
      Ostar.card = 2 * q + 1 ∧
      Disjoint W M ∧ Disjoint W revW ∧ Disjoint M revW ∧
      Finset.univ \ Ostar = W ∪ M ∪ revW ∧
      (∀ u ∈ revW, ∀ v ∈ W, G.adj u v = false) ∧
      (∀ u ∈ revW, ∀ v ∈ M, G.adj u v = false) ∧
      (∀ u ∈ M, ∀ v ∈ W, G.adj u v = false) ∧
      (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q q)).1),
        (∀ i, p i ∈ M) → (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) → L < q) := by
  have htrans : ∀ (m0 : ℕ) (hm0 : m0 = (q - 1) + 1),
      let G := (activeHostTower q (qAdd q m0)).2
      let W := shatterW q hq m0
      let revW := W.image (shatterRev q (qAdd q m0))
      ∃ Ostar M : Finset (Fin (activeHostTower q (qAdd q m0)).1),
        Ostar.card = 2 * q + 1 ∧
        Disjoint W M ∧ Disjoint W revW ∧ Disjoint M revW ∧
        Finset.univ \ Ostar = W ∪ M ∪ revW ∧
        (∀ u ∈ revW, ∀ v ∈ W, G.adj u v = false) ∧
        (∀ u ∈ revW, ∀ v ∈ M, G.adj u v = false) ∧
        (∀ u ∈ M, ∀ v ∈ W, G.adj u v = false) ∧
        (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q m0)).1),
          (∀ i, p i ∈ M) → (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) → L < q) := by
    rintro _ rfl
    exact hostTower_depth2q_struct_at_succ hq (q - 1) rfl
  exact htrans q (by omega)

/-- Helper: extremal left lift `hostExtL q hq (qAdd q m) a` always belongs to `shatterW q hq m`. -/
private lemma hostExtL_mem_shatterW {q : ℕ} (hq : 2 ≤ q) :
    ∀ (m : ℕ) (a : Fin (2 * q + 1)), hostExtL q hq (qAdd q m) a ∈ shatterW q hq m := by
  have hd := hostTower_diamond_and_exact_G0m_projection hq
  intro m; induction m with
  | zero =>
      intro a
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hL_sing : ∀ r ≤ q, hostProjT q r (hostExtL q hq r a) = {a} := by
        intro r; induction r with
        | zero => intro _; rfl
        | succ r ihr =>
            intro hr1
            have hIH := ihr (by omega)
            change (activeLeft (activeHostTower q r).2 (hostExtL q hq (r + 1) a)).biUnion (hostProjT q r) = {a}
            ext x; simp only [Finset.mem_biUnion, Finset.mem_singleton]
            constructor
            · rintro ⟨z, hzL, hxz⟩
              have hL_eq : activeLeft (activeHostTower q r).2 (hostExtL q hq (r + 1) a) =
                  inCommon (activeHostTower q r).2 ((activeHostTower q r).2.outNbrs (hostExtL q hq r a)) := by
                simp only [hostExtL, actL_mk]
              rw [hL_eq, mem_inCommon] at hzL
              have hout_sub : (activeHostTower q r).2.outNbrs (hostExtL q hq r a) ⊆
                  (activeHostTower q r).2.outNbrs z := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzL y hy⟩
              obtain ⟨az, sz, hsz1, hszk, hTz, _⟩ := (hostTower_level_le_q_interval_structure hq r (by omega)).1 z
              have hLa_T : hostProjT q r (hostExtL q hq r a) = cycInt q a 1 := by
                rw [hIH]; ext c; simp only [Finset.mem_singleton, mem_cycInt_iff]
                exact ⟨fun h => ⟨0, by omega, by rw [h, Nat.cast_zero, zShift_zero]⟩, fun ⟨t, ht, h⟩ => by
                  have ht0 : t = 0 := by omega
                  rw [ht0, Nat.cast_zero, zShift_zero] at h; exact h⟩
              obtain ⟨y1, hTy1, _⟩ := (hostTower_level_le_q_interval_structure hq r (by omega)).2.1
                (zShift (2 * q + 1) (by omega) a 1) 1 le_rfl (by omega)
              obtain ⟨y2, hTy2, _⟩ := (hostTower_level_le_q_interval_structure hq r (by omega)).2.1
                (zShift (2 * q + 1) (by omega) a 2) 1 le_rfl (by omega)
              have hadj1 : (activeHostTower q r).2.adj (hostExtL q hq r a) y1 = true :=
                ((hostTower_level_le_q_interval_structure hq r (by omega)).2.2.2
                  _ y1 a _ 1 1 le_rfl (by omega) le_rfl (by omega) hLa_T hTy1).mpr
                  ((cycInt_subset_iff q a _ le_rfl (by omega)).mpr ⟨1, by omega, by rw [zShift_add, zShift_add]; simp [zShift_zero]⟩)
              have hadj2 : (activeHostTower q r).2.adj (hostExtL q hq r a) y2 = true :=
                ((hostTower_level_le_q_interval_structure hq r (by omega)).2.2.2
                  _ y2 a _ 1 1 le_rfl (by omega) le_rfl (by omega) hLa_T hTy2).mpr
                  ((cycInt_subset_iff q a _ le_rfl (by omega)).mpr ⟨0, by omega, by rw [zShift_add, zShift_add]; simp [zShift_zero]⟩)
              have hzy1 := (Finset.mem_filter.mp (hout_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj1⟩))).2
              have hzy2 := (Finset.mem_filter.mp (hout_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj2⟩))).2
              have hsub1 := ((hostTower_level_le_q_interval_structure hq r (by omega)).2.2.2
                z y1 az _ sz 1 hsz1 hszk le_rfl (by omega) hTz hTy1).mp hzy1
              have hsub2 := ((hostTower_level_le_q_interval_structure hq r (by omega)).2.2.2
                z y2 az _ sz 1 hsz1 hszk le_rfl (by omega) hTz hTy2).mp hzy2
              rw [hTz] at hxz
              obtain ⟨t1, ht1, hx1⟩ := (mem_cycInt_iff q _ x 2).mp (hsub1 hxz)
              obtain ⟨t2, ht2, hx2⟩ := (mem_cycInt_iff q _ x 2).mp (hsub2 hxz)
              rw [zShift_add, zShift_add] at hx1 hx2
              have hm := (zShift_eq_iff (2 * q + 1) (by omega) a _ _).mp (hx1.symm.trans hx2)
              have ht1c : t1 = 0 ∨ t1 = 1 := by omega
              have ht2c : t2 = 0 ∨ t2 = 1 := by omega
              rcases ht1c with rfl | rfl <;> rcases ht2c with rfl | rfl
              · rw [show (1 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (-1 : ℤ) by ring,
                    show (2 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (0 : ℤ) by ring] at hm
                have : (-1 : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (2 * q : ℤ) := by
                  have : (-1 : ℤ) = (2 * q : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by omega
                  rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                rw [this, Int.zero_emod] at hm; omega
              · rw [show (1 : ℤ) + (-2 + ((0 : ℕ) : ℤ)) = (-1 : ℤ) by ring,
                    show (2 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = (1 : ℤ) by ring] at hm
                have : (-1 : ℤ) % ((2 * q + 1 : ℕ) : ℤ) = (2 * q : ℤ) := by
                  have : (-1 : ℤ) = (2 * q : ℤ) + (-1) * ((2 * q + 1 : ℕ) : ℤ) := by omega
                  rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
                rw [this, Int.emod_eq_of_lt (by omega) (by omega)] at hm; omega
              · rw [hx1, show (1 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
              · rw [hx1, show (1 : ℤ) + (-2 + ((1 : ℕ) : ℤ)) = 0 by ring, zShift_zero]
            · intro hxa; rw [hxa]
              refine ⟨hostExtL q hq r a, ?_, hIH.symm ▸ Finset.mem_singleton_self a⟩
              have hL_eq : activeLeft (activeHostTower q r).2 (hostExtL q hq (r + 1) a) =
                  inCommon (activeHostTower q r).2 ((activeHostTower q r).2.outNbrs (hostExtL q hq r a)) := by
                simp only [hostExtL, actL_mk]
              rw [hL_eq, mem_inCommon]; exact fun u hu => (Finset.mem_filter.mp hu).2
      have hcard1 : (hostProjT q q (hostExtL q hq (qAdd q 0) a)).card = 1 := by
        rw [show hostExtL q hq (qAdd q 0) a = hostExtL q hq q a from rfl, hL_sing q le_rfl, Finset.card_singleton]
      omega
  | succ m ihm =>
      intro a
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro x hx
        have hx' : x ∈ inCommon (activeHostTower q (qAdd q m)).2 ((activeHostTower q (qAdd q m)).2.outNbrs (hostExtL q hq (qAdd q m) a)) := by
          simpa only [qAdd, hostExtL, actL_mk] using hx
        rw [mem_inCommon] at hx'
        have hle := (hostPolLe_outNbrs_iff hq (by rw [qAdd_eq]; omega : 1 ≤ qAdd q m) x (hostExtL q hq (qAdd q m) a)).mp
          fun y hy => hx' y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩)
        exact shatterW_downset_hostPol hq m (ihm a) hle
      · have hR_eq : activeRight (activeHostTower q (qAdd q m)).2 (hostExtL q hq (qAdd q (m + 1)) a) =
            (activeHostTower q (qAdd q m)).2.outNbrs (hostExtL q hq (qAdd q m) a) := by
          simp only [qAdd, hostExtL, actR_mk]
        rw [hR_eq]
        refine ⟨hostExtL q hq (qAdd q m) (zShift (2 * q + 1) (by omega) a 1), Finset.mem_inter.mpr ⟨?_, ihm _⟩⟩
        rw [OrientedDigraph.outNbrs, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ((hd.1 (qAdd q m) a).2 _).mpr
          ⟨zShift (2 * q + 1) (by omega) a 1, (hd.1 (qAdd q m) _).1,
           (g0Circ_adj_iff_zShift hq _ _).mpr (Or.inl rfl)⟩⟩

/-- Extracted `digraphBeta` equality at level `qAdd q q` given the 3-layer shatter partition. -/
private lemma hostTower_depth2q_beta_at_qq {q : ℕ} (hq : 2 ≤ q)
    (Ostar M : Finset (Fin (activeHostTower q (qAdd q q)).1))
    (hPart : Finset.univ \ Ostar = shatterW q hq q ∪ M ∪ (shatterW q hq q).image (shatterRev q (qAdd q q)))
    (hNo_RW : ∀ u ∈ (shatterW q hq q).image (shatterRev q (qAdd q q)), ∀ v ∈ shatterW q hq q, (activeHostTower q (qAdd q q)).2.adj u v = false)
    (hNo_RM : ∀ u ∈ (shatterW q hq q).image (shatterRev q (qAdd q q)), ∀ v ∈ M, (activeHostTower q (qAdd q q)).2.adj u v = false)
    (hNo_MW : ∀ u ∈ M, ∀ v ∈ shatterW q hq q, (activeHostTower q (qAdd q q)).2.adj u v = false)
    (hDAG : ∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (qAdd q q)).1),
      (∀ i, p i ∈ M) → (∀ i : Fin L, (activeHostTower q (qAdd q q)).2.adj (p i.castSucc) (p i.succ) = true) → L < q) :
    digraphBeta (inducedSub (activeHostTower q (qAdd q q)).2 (Finset.univ \ Ostar)) = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
  let S := Finset.univ \ Ostar
  let Gqq := (activeHostTower q (qAdd q q)).2
  let W := shatterW q hq q
  let revW := W.image (shatterRev q (qAdd q q))
  have hbeta_2q1 := (hostTower_exact_beta_le_2q_sub_one_analytic hq).2 (qAdd q q - 1) (by rw [qAdd_eq]; omega)
  apply le_antisymm
  · refine csSup_le ⟨0, Or.inl rfl⟩ ?_
    rintro b (rfl | ⟨w, hw⟩)
    · positivity
    · by_contra hgt; push Not at hgt
      have hb_pos : 0 < b := lt_trans (by positivity) hgt
      have hrestrict_layer : ∀ (A : Finset (Fin (activeHostTower q (qAdd q q)).1)),
          A ⊆ S → (∀ u ∈ A, ∀ v ∈ S, Gqq.adj u v = true → v ∈ A) →
          (∃ i : Fin S.card, (S.equivFin.symm i).1 ∈ A ∧ 0 < w i) →
          b ≤ digraphBeta (inducedSub Gqq A) := fun A hAS hclosed ⟨i0, hi0A, hi0pos⟩ => by
        let wA_raw : Fin A.card → ℝ := fun j => w (S.equivFin ⟨(A.equivFin.symm j).1, hAS (A.equivFin.symm j).2⟩)
        let tot : ℝ := ∑ j : Fin A.card, wA_raw j
        have htot_pos : 0 < tot := by
          let j0 : Fin A.card := A.equivFin ⟨(S.equivFin.symm i0).1, hi0A⟩
          have hj0_eq : wA_raw j0 = w i0 := by
            dsimp only [wA_raw, j0]
            have h1 : (A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm i0).1, hi0A⟩)).1 = (S.equivFin.symm i0).1 :=
              congrArg Subtype.val (A.equivFin.symm_apply_apply _)
            have h2 : (⟨(A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm i0).1, hi0A⟩)).1,
                hAS (A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm i0).1, hi0A⟩)).2⟩ : S) = S.equivFin.symm i0 :=
              Subtype.ext h1
            rw [h2, Equiv.apply_symm_apply]
          exact Finset.sum_pos' (fun j _ => hw.1.1 _) ⟨j0, Finset.mem_univ _, hj0_eq ▸ hi0pos⟩
        let wA : Fin A.card → ℝ := fun j => wA_raw j / tot
        have hpass : PassesStrictTest (inducedSub Gqq A).adjMat b wA := by
          refine ⟨⟨fun j => div_nonneg (hw.1.1 _) htot_pos.le, by
            dsimp only [wA]; rw [← Finset.sum_div, div_self htot_pos.ne']⟩, fun j hj => ?_⟩
          have hj_raw : 0 < wA_raw j := by
            dsimp only [wA] at hj; exact (div_pos_iff_of_pos_right htot_pos).mp hj
          let iS : Fin S.card := S.equivFin ⟨(A.equivFin.symm j).1, hAS (A.equivFin.symm j).2⟩
          have hlt_S := hw.2 iS hj_raw
          have hsum_eq : ((inducedSub Gqq A).adjMat.mulVec wA_raw) j =
              ((inducedSub Gqq S).adjMat.mulVec w) iS := by
            simp only [Matrix.mulVec, dotProduct]
            rw [(inducedSub Gqq A).adjMat_mulVec_eq_sum_outNbrs, (inducedSub Gqq S).adjMat_mulVec_eq_sum_outNbrs]
            refine Finset.sum_bij (fun k _ => S.equivFin ⟨(A.equivFin.symm k).1, hAS (A.equivFin.symm k).2⟩) ?_ ?_ ?_ ?_
            · intro k hk
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              have hadj : Gqq.adj (A.equivFin.symm j).1 (A.equivFin.symm k).1 = true := (Finset.mem_filter.mp hk).2
              dsimp only [inducedSub, inducedDigraph, iS]
              rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
            · intro k₁ _ k₂ _ heq
              have hval := congrArg (fun x => (S.equivFin.symm x).1) heq
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
              exact A.equivFin.symm.injective (Subtype.ext hval)
            · intro r hr
              have hadj : Gqq.adj (A.equivFin.symm j).1 (S.equivFin.symm r).1 = true := by
                have := (Finset.mem_filter.mp hr).2
                dsimp only [inducedSub, inducedDigraph, iS] at this
                rwa [Equiv.symm_apply_apply] at this
              have hrA : (S.equivFin.symm r).1 ∈ A := hclosed _ (A.equivFin.symm j).2 _ (S.equivFin.symm r).2 hadj
              refine ⟨A.equivFin ⟨(S.equivFin.symm r).1, hrA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · dsimp only [inducedSub, inducedDigraph]; rwa [Equiv.symm_apply_apply]
              · have h1 : (⟨(A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm r).1, hrA⟩)).1,
                    hAS (A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm r).1, hrA⟩)).2⟩ : S) = S.equivFin.symm r :=
                  Subtype.ext (show (A.equivFin.symm (A.equivFin ⟨(S.equivFin.symm r).1, hrA⟩)).1 = (S.equivFin.symm r).1 by
                    rw [Equiv.symm_apply_apply])
                rw [h1, Equiv.apply_symm_apply]
            · intro _ _; rfl
          have htot_le1 : tot ≤ 1 := by
            rw [← hw.1.2]
            have hbij : ∑ j : Fin A.card, wA_raw j =
                ∑ i ∈ (Finset.univ : Finset (Fin A.card)).image
                  (fun j => S.equivFin ⟨(A.equivFin.symm j).1, hAS (A.equivFin.symm j).2⟩), w i := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ heq
              have hval := congrArg (fun x => (S.equivFin.symm x).1) heq
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
              exact A.equivFin.symm.injective (Subtype.ext hval)
            dsimp only [tot]; rw [hbij]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hw.1.1 i
          have hmul_div : ((inducedSub Gqq A).adjMat.mulVec wA) j =
              ((inducedSub Gqq A).adjMat.mulVec wA_raw) j / tot := by
            simp only [Matrix.mulVec, dotProduct, wA]
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
          rw [hmul_div, hsum_eq, lt_div_iff₀ htot_pos]
          nlinarith [hlt_S, htot_le1, hb_pos]
        exact le_csSup (by
          refine ⟨1, ?_⟩; rintro c (rfl | ⟨v, hv⟩); norm_num
          obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
            by_contra hall; push Not at hall
            have h0 : ∑ i, v i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hv.1.1 i)
            linarith [hv.1.2]
          have h1 := hv.2 i hi
          have h2 : ((inducedSub Gqq A).adjMat.mulVec v) i ≤ 1 := by
            simp only [Matrix.mulVec, dotProduct]
            rw [(inducedSub Gqq A).adjMat_mulVec_eq_sum_outNbrs, ← hv.1.2]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hv.1.1 j
          linarith) (Or.inr ⟨wA, hpass⟩)
      by_cases hR_pos : ∃ i : Fin S.card, (S.equivFin.symm i).1 ∈ revW ∧ 0 < w i
      · have hle := hrestrict_layer revW (fun x hx => by
            change x ∈ Finset.univ \ Ostar; rw [hPart]; exact Finset.mem_union_right _ hx)
          (fun u huR v hvS huv => by
            change v ∈ Finset.univ \ Ostar at hvS; rw [hPart] at hvS
            rcases Finset.mem_union.mp hvS with hvWM | hvR
            · rcases Finset.mem_union.mp hvWM with hvW | hvM
              · rw [hNo_RW u huR v hvW] at huv; cases huv
              · rw [hNo_RM u huR v hvM] at huv; cases huv
            · exact hvR) hR_pos
        have hhom := digraphBeta_mono_of_hom (shatterHStarHom hq q)
        linarith
      · push Not at hR_pos
        have hw_revW0 : ∀ i : Fin S.card, (S.equivFin.symm i).1 ∈ revW → w i = 0 := fun i hi =>
          le_antisymm (hR_pos i hi) (hw.1.1 i)
        by_cases hM_pos : ∃ i : Fin S.card, (S.equivFin.symm i).1 ∈ M ∧ 0 < w i
        · have hstepM : ∀ u ∈ M, (∃ i : Fin S.card, (S.equivFin.symm i).1 = u ∧ 0 < w i) →
              ∃ v ∈ M, Gqq.adj u v = true ∧ ∃ j : Fin S.card, (S.equivFin.symm j).1 = v ∧ 0 < w j := by
            intro u huM ⟨i, hiu, hi_pos⟩
            have hlt := hw.2 i hi_pos
            have hex : ∃ j ∈ (inducedSub Gqq S).outNbrs i, 0 < w j := by
              by_contra hall; push Not at hall
              have h0 : ((inducedSub Gqq S).adjMat.mulVec w) i = 0 := by
                simp only [Matrix.mulVec, dotProduct]
                rw [(inducedSub Gqq S).adjMat_mulVec_eq_sum_outNbrs]
                exact Finset.sum_eq_zero fun j hj => le_antisymm (hall j hj) (hw.1.1 j)
              linarith
            obtain ⟨j, hjO, hj_pos⟩ := hex
            have huv : Gqq.adj u (S.equivFin.symm j).1 = true := by
              have := (Finset.mem_filter.mp hjO).2
              dsimp only [inducedSub, inducedDigraph] at this; rwa [hiu] at this
            have hvS : (S.equivFin.symm j).1 ∈ W ∪ M ∪ revW := hPart ▸ (S.equivFin.symm j).2
            rcases Finset.mem_union.mp hvS with hvWM | hvR
            · rcases Finset.mem_union.mp hvWM with hvW | hvM
              · rw [hNo_MW u huM _ hvW] at huv; cases huv
              · exact ⟨(S.equivFin.symm j).1, hvM, huv, j, rfl, hj_pos⟩
            · linarith [hw_revW0 j hvR]
          obtain ⟨i0, hi0M, hi0pos⟩ := hM_pos
          let chain : ℕ → { u : Fin (activeHostTower q (qAdd q q)).1 // u ∈ M ∧ ∃ i : Fin S.card, (S.equivFin.symm i).1 = u ∧ 0 < w i } :=
            Nat.rec ⟨(S.equivFin.symm i0).1, hi0M, i0, rfl, hi0pos⟩ fun _ prev =>
              let hNext := hstepM prev.1 prev.2.1 prev.2.2
              ⟨Classical.choose hNext, (Classical.choose_spec hNext).1, (Classical.choose_spec hNext).2.2⟩
          have hchain_adj : ∀ t : ℕ, Gqq.adj (chain t).1 (chain (t + 1)).1 = true := fun t =>
            (Classical.choose_spec (hstepM (chain t).1 (chain t).2.1 (chain t).2.2)).2.1
          have hlt := hDAG q (fun j : Fin (q + 1) => (chain j.val).1)
            (fun j => (chain j.val).2.1) (fun j => hchain_adj j.val)
          omega
        · push Not at hM_pos
          have hW_only : ∀ i : Fin S.card, 0 < w i → (S.equivFin.symm i).1 ∈ W := fun i hi => by
            have hS : (S.equivFin.symm i).1 ∈ W ∪ M ∪ revW := hPart ▸ (S.equivFin.symm i).2
            rcases Finset.mem_union.mp hS with hWM | hR
            · rcases Finset.mem_union.mp hWM with hW | hM
              · exact hW
              · linarith [hM_pos i hM]
            · linarith [hR_pos i hR]
          have hW_sub : W ⊆ S := fun x hx => by
            change x ∈ Finset.univ \ Ostar; rw [hPart]
            exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
          let wW : Fin W.card → ℝ := fun j => w (S.equivFin ⟨(W.equivFin.symm j).1, hW_sub (W.equivFin.symm j).2⟩)
          have hsumW : ∑ j : Fin W.card, wW j = 1 := by
            rw [← hw.1.2]
            have hbij : ∑ j : Fin W.card, wW j =
                ∑ i ∈ (Finset.univ : Finset (Fin W.card)).image
                  (fun j => S.equivFin ⟨(W.equivFin.symm j).1, hW_sub (W.equivFin.symm j).2⟩), w i := by
              rw [Finset.sum_image]
              intro j₁ _ j₂ _ heq
              have hval := congrArg (fun x => (S.equivFin.symm x).1) heq
              rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
              exact W.equivFin.symm.injective (Subtype.ext hval)
            rw [hbij]
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot => ?_
            by_contra hne
            have hpos : 0 < w i := lt_of_le_of_ne (hw.1.1 i) (Ne.symm hne)
            have hiW := hW_only i hpos
            apply hnot
            refine Finset.mem_image.mpr ⟨W.equivFin ⟨(S.equivFin.symm i).1, hiW⟩, Finset.mem_univ _, ?_⟩
            have h1 : (⟨(W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm i).1, hiW⟩)).1,
                hW_sub (W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm i).1, hiW⟩)).2⟩ : S) = S.equivFin.symm i :=
              Subtype.ext (show (W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm i).1, hiW⟩)).1 = (S.equivFin.symm i).1 by
                rw [Equiv.symm_apply_apply])
            rw [h1, Equiv.apply_symm_apply]
          have hpassW : PassesStrictTest (inducedSub Gqq W).adjMat b wW := by
            refine ⟨⟨fun j => hw.1.1 _, hsumW⟩, fun j hj => ?_⟩
            let iS : Fin S.card := S.equivFin ⟨(W.equivFin.symm j).1, hW_sub (W.equivFin.symm j).2⟩
            have hlt := hw.2 iS hj
            have hsum_eq : ((inducedSub Gqq W).adjMat.mulVec wW) j = ((inducedSub Gqq S).adjMat.mulVec w) iS := by
              simp only [Matrix.mulVec, dotProduct]
              rw [(inducedSub Gqq W).adjMat_mulVec_eq_sum_outNbrs, (inducedSub Gqq S).adjMat_mulVec_eq_sum_outNbrs]
              let f : Fin W.card → Fin S.card := fun r => S.equivFin ⟨(W.equivFin.symm r).1, hW_sub (W.equivFin.symm r).2⟩
              have hf_inj : Function.Injective f := fun r₁ r₂ heq => by
                have hval := congrArg (fun x => (S.equivFin.symm x).1) heq
                rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hval
                exact W.equivFin.symm.injective (Subtype.ext hval)
              have hsub_img : ((inducedSub Gqq W).outNbrs j).image f ⊆ (inducedSub Gqq S).outNbrs iS := fun y hy => by
                obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hadj : Gqq.adj (W.equivFin.symm j).1 (W.equivFin.symm r).1 = true := (Finset.mem_filter.mp hr).2
                dsimp only [inducedSub, inducedDigraph, iS, f]
                rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
              rw [← Finset.sum_image (fun r₁ _ r₂ _ h => hf_inj h)]
              refine Finset.sum_subset hsub_img fun r hr hnot => ?_
              by_contra hne
              have hr_pos : 0 < w r := lt_of_le_of_ne (hw.1.1 r) (Ne.symm hne)
              have hrW := hW_only r hr_pos
              apply hnot
              refine Finset.mem_image.mpr ⟨W.equivFin ⟨(S.equivFin.symm r).1, hrW⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
              · have hadj := (Finset.mem_filter.mp hr).2
                dsimp only [inducedSub, inducedDigraph, iS] at hadj ⊢
                rw [Equiv.symm_apply_apply] at hadj; rw [Equiv.symm_apply_apply]; exact hadj
              · dsimp only [f]
                have h1 : (⟨(W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm r).1, hrW⟩)).1,
                    hW_sub (W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm r).1, hrW⟩)).2⟩ : S) = S.equivFin.symm r :=
                  Subtype.ext (show (W.equivFin.symm (W.equivFin ⟨(S.equivFin.symm r).1, hrW⟩)).1 = (S.equivFin.symm r).1 by
                    rw [Equiv.symm_apply_apply])
                rw [h1, Equiv.apply_symm_apply]
            rwa [hsum_eq]
          have hle_W : b ≤ digraphBeta (inducedSub Gqq W) :=
            le_csSup (by
              refine ⟨1, ?_⟩; rintro c (rfl | ⟨v, hv⟩); norm_num
              obtain ⟨i, hi⟩ : ∃ i, 0 < v i := by
                by_contra hall; push Not at hall
                have h0 : ∑ i, v i = 0 := Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (hv.1.1 i)
                linarith [hv.1.2]
              have h1 := hv.2 i hi
              have h2 : ((inducedSub Gqq W).adjMat.mulVec v) i ≤ 1 := by
                simp only [Matrix.mulVec, dotProduct]
                rw [(inducedSub Gqq W).adjMat_mulVec_eq_sum_outNbrs, ← hv.1.2]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hv.1.1 j
              linarith) (Or.inr ⟨wW, hpassW⟩)
          have hhom := digraphBeta_mono_of_hom (shatterHHom hq q)
          linarith
  · have hW_sub : W ⊆ S := fun x hx => by
      change x ∈ Finset.univ \ Ostar; rw [hPart]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
    have hd := hostTower_diamond_and_exact_G0m_projection hq
    let fEmb : DigraphHom (g0Circ q) (inducedSub Gqq S) :=
      { map := fun a => S.equivFin ⟨hostExtL q hq (qAdd q q) a, hW_sub (hostExtL_mem_shatterW hq q a)⟩
        map_adj := fun a b hab => by
          dsimp only [inducedSub, inducedDigraph]
          rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact ((hd.1 (qAdd q q) a).2 _).mpr ⟨b, (hd.1 (qAdd q q) b).1, hab⟩ }
    exact (digraphBeta_g0Circ_ge hq).trans (digraphBeta_mono_of_hom fEmb)

/-- **Theorem A1.4 (`V83` — Complete Analytic All-`q` Single-Orbit Shatter `β(G_{2q}(q) \ O_{2q}^*) = 2/(2q+1)`):**
    For **EVERY** integer `q ≥ 2`, there exists a single `ℤ_{2q+1}`-orbit `O_{2q}^* ⊆ V(G_{2q}(q))`
    of size `|O_{2q}^*| = 2q + 1` such that `G_{2q}(q) \ O_{2q}^*` partitions into three pairwise
    disjoint layers `W_{2q} ⊔ M_{2q} ⊔ rev(W_{2q})` with:
    1. **ZERO backward arcs** (`rev(W_{2q}) → W_{2q}`, `rev(W_{2q}) → M_{2q}`, `M_{2q} → W_{2q}` all empty);
    2. **`M_{2q}` is a strict DAG** with maximum path length `≤ q - 1` (hence zero directed cycles);
    3. **Explicit zero-parameter functorial homomorphisms** `W_{2q} → G_{2q-1}(q)` and `rev(W_{2q}) → G_{2q-1}(q)`;
    4. **EXACT HEREDITARY GAME VALUE:**
       `digraphBeta (inducedSub (activeHostTower q (2 * q)).2 (Finset.univ \ O_{2q}^*)) = 2 / (2q + 1)`! -/
theorem hostTower_depth2q_singleOrbit_shatter_allQ {q : ℕ} (hq : 2 ≤ q) :
    let G2q := (activeHostTower q (2 * q)).2
    let W2q : Finset (Fin (activeHostTower q (2 * q)).1) :=
      cast (by rw [show qAdd q q = 2 * q by rw [qAdd_eq]; omega]) (shatterW q hq q)
    let revW2q : Finset (Fin (activeHostTower q (2 * q)).1) := W2q.image (shatterRev q (2 * q))
    ∃ Ostar M2q : Finset (Fin (activeHostTower q (2 * q)).1),
      Ostar.card = 2 * q + 1 ∧
      Disjoint W2q M2q ∧ Disjoint W2q revW2q ∧ Disjoint M2q revW2q ∧
      Finset.univ \ Ostar = W2q ∪ M2q ∪ revW2q ∧
      (∀ u ∈ revW2q, ∀ v ∈ W2q, G2q.adj u v = false) ∧
      (∀ u ∈ revW2q, ∀ v ∈ M2q, G2q.adj u v = false) ∧
      (∀ u ∈ M2q, ∀ v ∈ W2q, G2q.adj u v = false) ∧
      (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q (2 * q)).1),
        (∀ i, p i ∈ M2q) → (∀ i : Fin L, G2q.adj (p i.castSucc) (p i.succ) = true) → L < q) ∧
      digraphBeta (inducedSub G2q (Finset.univ \ Ostar)) = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
  have hMain : ∀ (n : ℕ) (hn : qAdd q q = n),
      let G := (activeHostTower q n).2
      let W : Finset (Fin (activeHostTower q n).1) := cast (by rw [hn]) (shatterW q hq q)
      let revW := W.image (shatterRev q n)
      ∃ Ostar M : Finset (Fin (activeHostTower q n).1),
        Ostar.card = 2 * q + 1 ∧
        Disjoint W M ∧ Disjoint W revW ∧ Disjoint M revW ∧
        Finset.univ \ Ostar = W ∪ M ∪ revW ∧
        (∀ u ∈ revW, ∀ v ∈ W, G.adj u v = false) ∧
        (∀ u ∈ revW, ∀ v ∈ M, G.adj u v = false) ∧
        (∀ u ∈ M, ∀ v ∈ W, G.adj u v = false) ∧
        (∀ (L : ℕ) (p : Fin (L + 1) → Fin (activeHostTower q n).1),
          (∀ i, p i ∈ M) → (∀ i : Fin L, G.adj (p i.castSucc) (p i.succ) = true) → L < q) ∧
        digraphBeta (inducedSub G (Finset.univ \ Ostar)) = (2 : ℝ) / ((2 * q + 1 : ℕ) : ℝ) := by
    rintro _ rfl
    obtain ⟨Ostar, M, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hostTower_depth2q_struct_at_qq hq
    exact ⟨Ostar, M, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      hostTower_depth2q_beta_at_qq hq Ostar M h5 h6 h7 h8 h9⟩
  exact hMain (2 * q) (by rw [qAdd_eq]; omega)

/-- **Theorem A2.1(1) (`V83` — Zero Single-Cycle Mod-`(2q + 1)` Obstruction on `QFree(q)`):**
    For EVERY `q ≥ 2` and EVERY cycle length `L ≥ q + 1`, there exists an integer winding number
    `W ≥ 1` obeying `L ≤ (2q + 1) * W ≤ 2 * L` (so NO individual cycle in a `QFree(q)` digraph
    can ever trigger a mod-`(2q + 1)` integer-winding conflict!). -/
theorem qfree_singleCycle_zero_mod2q1_obstruction {q L : ℕ} (hq : 2 ≤ q) (hL : q + 1 ≤ L) :
    ∃ W : ℕ, 1 ≤ W ∧ L ≤ (2 * q + 1) * W ∧ (2 * q + 1) * W ≤ 2 * L := by
  let p := 2 * q + 1
  refine ⟨(L + p - 1) / p, ?_, ?_, ?_⟩
  · have hge : p ≤ L + p - 1 := by dsimp only [p]; omega
    exact Nat.div_pos hge (by dsimp only [p]; omega)
  · have hdiv := Nat.div_add_mod (L + p - 1) p
    have hmod := Nat.mod_lt (L + p - 1) (by dsimp only [p]; omega : 0 < p)
    dsimp only [p] at hdiv hmod ⊢; omega
  · by_cases hsmall : L ≤ p
    · have hW1 : (L + p - 1) / p = 1 := by
        apply Nat.div_eq_of_lt_le <;> (dsimp only [p] at hsmall ⊢; omega)
      rw [hW1]; dsimp only [p] at hsmall ⊢; omega
    · have hdiv := Nat.div_add_mod (L + p - 1) p
      have hmod := Nat.mod_lt (L + p - 1) (by dsimp only [p]; omega : 0 < p)
      dsimp only [p] at hsmall hdiv hmod ⊢; omega


/-! ==========================================================================
    §5.31II. Part 2 (`V83` Part B — Odd-`q` `UNIF-TWIN-3` & `UNIF-4-on-QF3`
             All-`δ⁺` Unrestricted `LiteralCH3` Closures & Row-CS Separation)
    ========================================================================== -/

/-- **Symmetric-Union `UNIF-4-on-QF3` Conjecture (`V83` Part B):**
    For every finite nonempty `QFree(3)` oriented digraph `D` with `δ⁺(D) ≥ d`,
    `1ᵀ Ω_4^{twin}(D) 1 ≥ (3 * d + 1) * n`. -/
def Unif4OnQF3Holds : Prop :=
  ∀ (n d : ℕ), 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
    (∀ v : Fin n, d ≤ (D.outNbrs v).card) →
    (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j

private lemma hasDirectedCycleLe_three_iff_triangle {n : ℕ} (D : OrientedDigraph n) :
    D.hasDirectedCycleLe 3 ↔ D.hasDirectedTriangle := by
  constructor
  · rintro ⟨k, hk1, hk3, v, hw⟩
    have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · rcases hw with ⟨u, hvu, huv⟩; change u = v at huv; subst huv
      rw [D.irrefl] at hvu; exact absurd hvu (by decide)
    · rcases hw with ⟨u, hvu, w, huw, hwv⟩; change w = v at hwv; rw [hwv] at huw
      rw [D.antisymm v u hvu] at huw; exact absurd huw (by decide)
    · rcases hw with ⟨u, hvu, w, huw, z, hwz, hzv⟩; change z = v at hzv; rw [hzv] at hwz
      exact ⟨v, u, w, hvu, huw, hwz⟩
  · rintro ⟨u, v, w, huv, hvw, hwu⟩
    exact ⟨3, by omega, le_rfl, u, v, huv, w, hvw, u, hwu, rfl⟩

private lemma literalAllQCH3_iff_literalCH3 : LiteralAllQCH 3 ↔ LiteralCH3 := by
  constructor
  · intro h n hn D hdeg; exact (hasDirectedCycleLe_three_iff_triangle D).mp (h n hn D hdeg)
  · intro h n hn D hdeg; exact (hasDirectedCycleLe_three_iff_triangle D).mpr (h n hn D hdeg)

/-- **2-Line Odd-`q` Bridge (`V83` Part B):**
    1. Entrywise hierarchy `Ω_3^+(D) ≤ Ω_3^{twin}(D) ≤ Ω_4^{twin}(D) ≤ J_n` for EVERY digraph `D`.
    2. `UnifTwinQHolds 3 → Unif4OnQF3Holds → LiteralCH3` (and `LiteralAllQCH 3`)! -/
theorem unifPlus3_and_unif4OnQF3_implies_literalCH3 :
    (∀ {n : ℕ} (D : OrientedDigraph n) (i j : Fin n),
      omegaPlus D 3 i j ≤ omegaTwin D 3 i j ∧
      omegaTwin D 3 i j ≤ omegaTwin D 4 i j ∧
      omegaTwin D 4 i j ≤ 1) ∧
    (UnifTwinQHolds 3 → Unif4OnQF3Holds) ∧
    (Unif4OnQF3Holds → LiteralCH3 ∧ LiteralAllQCH 3) := by
  have hchain : ∀ {n : ℕ} (D : OrientedDigraph n) (i j : Fin n),
      omegaPlus D 3 i j ≤ omegaTwin D 3 i j ∧
      omegaTwin D 3 i j ≤ omegaTwin D 4 i j ∧
      omegaTwin D 4 i j ≤ 1 := by
    intro n D i j
    refine ⟨?_, ?_, ((omegaTwin_bounds_rev_and_bhg_dom D).1 i j).2.2⟩
    · dsimp only [omegaPlus, omegaTwin, Matrix.of_apply]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by tauto)
      · norm_num
      · exact le_rfl
    · dsimp only [omegaTwin, Matrix.of_apply]
      have h12 : D.cumBall 1 j i = true → D.cumBall 2 j i = true := by
        rw [OrientedDigraph.cumBall_eq_true_iff, OrientedDigraph.cumBall_eq_true_iff]
        rintro ⟨m, hm1, hm2, hw⟩; exact ⟨m, hm1, by omega, hw⟩
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2
        rcases h1 with h | h | h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl (h12 h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · norm_num
      · exact le_rfl
  refine ⟨hchain, ?_, ?_⟩
  · intro h3 n d hn D hfree hdeg
    exact (h3 n d hn D hfree hdeg).trans
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hchain D i j).2.1)
  · intro h4
    have hall : LiteralAllQCH 3 := by
      intro n hn D hdeg
      by_contra hfree
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨v0, _, hv0⟩ := Finset.exists_min_image Finset.univ (fun v : Fin n => (D.outNbrs v).card) hne
      set d := (D.outNbrs v0).card
      have hlb := h4 n d hn D hfree (fun v => hv0 v (Finset.mem_univ v))
      have hub : ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j ≤ ((n * n : ℕ) : ℝ) := by
        calc ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j
            ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hchain D i j).2.2
          _ = ((n * n : ℕ) : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul]
      have hnat : (3 * d + 1) * n ≤ n * n := by exact_mod_cast hlb.trans hub
      have h3d : 3 * d + 1 ≤ n := Nat.le_of_mul_le_mul_right hnat hn
      have hdeg0 : n ≤ 3 * d := hdeg v0
      omega
    exact ⟨literalAllQCH3_iff_literalCH3.mp hall, hall⟩

/-! ### Shared Exact Pair-Counting Helpers for `QFree(3)` Digraphs (`Thms B1–B4`) -/

private lemma qfree3_no_2path_back {n : ℕ} {D : OrientedDigraph n} (hfree : ¬D.hasDirectedCycleLe 3)
    {u v w : Fin n} (huv : D.adj u v = true) (hvw : D.adj v w = true) : D.adj w u = false := by
  by_contra h
  have hwu : D.adj w u = true := by cases hc : D.adj w u <;> simp_all
  exact hfree ⟨3, by omega, le_rfl, u, v, huv, w, hvw, u, hwu, rfl⟩

private lemma qfree3_out_in_disjoint {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    Disjoint (D.outNbrs v) (D.inNbrs v) := by
  rw [Finset.disjoint_left]
  intro x hxo hxi
  have h1 : D.adj v x = true := (Finset.mem_filter.mp hxo).2
  have h2 : D.adj x v = true := (Finset.mem_filter.mp hxi).2
  rw [D.antisymm v x h1] at h2; exact absurd h2 (by decide)

private lemma adj_false_of_eq_false {n : ℕ} {D : OrientedDigraph n} {u v : Fin n}
    (h : ¬D.adj u v = true) : D.adj u v = false := by
  cases hc : D.adj u v <;> simp_all

private lemma qfree3_base_pair_count {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 = p.2 ∨ D.adj p.1 p.2 = true ∨ D.adj p.2 p.1 = true).card = (2 * d + 1) * n := by
  let S : Fin n → Finset (Fin n) := fun u => insert u (D.outNbrs u ∪ D.inNbrs u)
  have hcard_eq : ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 = p.2 ∨ D.adj p.1 p.2 = true ∨ D.adj p.2 p.1 = true).card =
      ∑ u : Fin n, (S u).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and] at hp
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter]
      rcases hp with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Sigma.fst h
      have h2 := congrArg Sigma.snd h
      exact Prod.ext h1 h2
    · intro ⟨u, v⟩ h
      simp only [Finset.mem_sigma, Finset.mem_univ, true_and, S, Finset.mem_insert,
        Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter] at h
      refine ⟨(u, v), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
      rcases h with rfl | h | h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  rw [hcard_eq]
  have hS_card : ∀ u : Fin n, (S u).card = 1 + (D.outNbrs u).card + (D.inNbrs u).card := by
    intro u; dsimp only [S]
    have hu_not : u ∉ D.outNbrs u ∪ D.inNbrs u := by
      simp only [Finset.mem_union, OrientedDigraph.outNbrs, OrientedDigraph.inNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, D.irrefl]; decide
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint (qfree3_out_in_disjoint D u)]
    omega
  simp_rw [hS_card, Finset.sum_add_distrib, hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one]
  have hhand : ∑ u : Fin n, (D.inNbrs u).card = n * d := by
    calc ∑ u : Fin n, (D.inNbrs u).card
        = ∑ u : Fin n, ∑ v : Fin n, if D.adj v u = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [OrientedDigraph.inNbrs, Finset.card_filter]
      _ = ∑ v : Fin n, ∑ u : Fin n, if D.adj v u = true then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, (D.outNbrs v).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [OrientedDigraph.outNbrs, Finset.card_filter]
      _ = n * d := by simp [hreg]
  rw [hhand]; ring

private lemma sum_inDeg_eq_nd {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ∑ v : Fin n, ((D.inNbrs v).card : ℝ) = (n : ℝ) * (d : ℝ) := by
  have hnat : ∑ v : Fin n, (D.inNbrs v).card = n * d := by
      calc ∑ u : Fin n, (D.inNbrs u).card
          = ∑ u : Fin n, ∑ v : Fin n, if D.adj v u = true then 1 else 0 :=
              Finset.sum_congr rfl fun u _ => by rw [OrientedDigraph.inNbrs, Finset.card_filter]
        _ = ∑ v : Fin n, ∑ u : Fin n, if D.adj v u = true then 1 else 0 := Finset.sum_comm
        _ = ∑ v : Fin n, (D.outNbrs v).card :=
              Finset.sum_congr rfl fun v _ => by rw [OrientedDigraph.outNbrs, Finset.card_filter]
        _ = n * d := by simp [hreg]
  exact_mod_cast hnat

private lemma sum_inDeg_sq_eq {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ∑ v : Fin n, (((D.inNbrs v).card : ℝ) * (((D.inNbrs v).card : ℝ) - 1)) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
        ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2 := by
  have hs := sum_inDeg_eq_nd D hreg
  have hexp : ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2 =
      ∑ v : Fin n, ((D.inNbrs v).card : ℝ) ^ 2 - 2 * (d : ℝ) * ∑ v : Fin n, ((D.inNbrs v).card : ℝ) +
        (n : ℝ) * (d : ℝ) ^ 2 := by
    simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul : ∑ v : Fin n, 2 * ((D.inNbrs v).card : ℝ) * (d : ℝ) =
        2 * (d : ℝ) * ∑ v : Fin n, ((D.inNbrs v).card : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
    rw [hmul]
  have h2 : ∑ v : Fin n, (((D.inNbrs v).card : ℝ) * (((D.inNbrs v).card : ℝ) - 1)) =
      ∑ v : Fin n, ((D.inNbrs v).card : ℝ) ^ 2 - ∑ v : Fin n, ((D.inNbrs v).card : ℝ) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
  rw [h2, hexp, hs]; ring

private lemma sum_offDiag_outTwin_eq {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) +
        ∑ w : Fin n, (((D.inNbrs w).card : ℝ) - (d : ℝ)) ^ 2 := by
  have hswap : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) =
      ∑ w : Fin n, (((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1)) := by
    have hnat' : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.outNbrs v).card =
        ∑ w : Fin n, (D.inNbrs w).card * ((D.inNbrs w).card - 1) := by
      have hL : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.outNbrs v).card =
          ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
            if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have her : Finset.univ.erase u = Finset.univ.filter (fun v : Fin n => u ≠ v) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
          exact ⟨Ne.symm, Ne.symm⟩
        rw [her, Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp
        · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
          rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.outNbrs]
      rw [hL]
      trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
          if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0)
      · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h1 : ∀ u : Fin n, (∑ v : Fin n,
          if u ≠ v ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0) =
          if u ∈ D.inNbrs w then ((D.inNbrs w).erase u).card else 0 := by
        intro u
        by_cases hu : D.adj u w = true
        · have hmem : u ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
          simp only [hmem, ↓reduceIte, hu, true_and]
          rw [← Finset.card_filter]; congr 1; ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, OrientedDigraph.inNbrs]
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
        · have hmem : u ∉ D.inNbrs w := fun h => hu (Finset.mem_filter.mp h).2
          simp [hmem, hu]
      simp_rw [h1, ← Finset.sum_filter]
      have hf : Finset.univ.filter (fun u => u ∈ D.inNbrs w) = D.inNbrs w := by ext u; simp
      rw [hf]
      calc ∑ u ∈ D.inNbrs w, ((D.inNbrs w).erase u).card
          = ∑ _u ∈ D.inNbrs w, ((D.inNbrs w).card - 1) :=
              Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        _ = (D.inNbrs w).card * ((D.inNbrs w).card - 1) := by
              rw [Finset.sum_const, smul_eq_mul]
    have hcast : ∀ w : Fin n, (((D.inNbrs w).card * ((D.inNbrs w).card - 1) : ℕ) : ℝ) =
        ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) := by
      intro w
      by_cases h0 : (D.inNbrs w).card = 0
      · simp [h0]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)
        = (((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.outNbrs v).card : ℕ) : ℝ)) := by
            push_cast; rfl
      _ = (((∑ w : Fin n, (D.inNbrs w).card * ((D.inNbrs w).card - 1) : ℕ) : ℝ)) := by rw [hnat']
      _ = ∑ w : Fin n, ((D.inNbrs w).card : ℝ) * (((D.inNbrs w).card : ℝ) - 1) := by
            rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun w _ => hcast w
  rw [hswap]; exact sum_inDeg_sq_eq D hreg

private lemma sum_offDiag_inTwin_eq {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
  have hnat : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.inNbrs u ∩ D.inNbrs v).card =
      ∑ w : Fin n, (D.outNbrs w).card * ((D.outNbrs w).card - 1) := by
    have hL : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.inNbrs u ∩ D.inNbrs v).card =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have her : Finset.univ.erase u = Finset.univ.filter (fun v : Fin n => u ≠ v) := by
        ext v; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
        exact ⟨Ne.symm, Ne.symm⟩
      rw [her, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases huv : u = v
      · subst huv; simp
      · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
        rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.inNbrs]
    rw [hL]
    trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
        if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then 1 else 0)
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have h1 : ∀ u : Fin n, (∑ v : Fin n,
        if u ≠ v ∧ D.adj w u = true ∧ D.adj w v = true then 1 else 0) =
        if u ∈ D.outNbrs w then ((D.outNbrs w).erase u).card else 0 := by
      intro u
      by_cases hu : D.adj w u = true
      · have hmem : u ∈ D.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        simp only [hmem, ↓reduceIte, hu, true_and]
        rw [← Finset.card_filter]; congr 1; ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, OrientedDigraph.outNbrs]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      · have hmem : u ∉ D.outNbrs w := fun h => hu (Finset.mem_filter.mp h).2
        simp [hmem, hu]
    simp_rw [h1, ← Finset.sum_filter]
    have hf : Finset.univ.filter (fun u => u ∈ D.outNbrs w) = D.outNbrs w := by ext u; simp
    rw [hf]
    calc ∑ u ∈ D.outNbrs w, ((D.outNbrs w).erase u).card
        = ∑ _u ∈ D.outNbrs w, ((D.outNbrs w).card - 1) :=
            Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
      _ = (D.outNbrs w).card * ((D.outNbrs w).card - 1) := by
            rw [Finset.sum_const, smul_eq_mul]
  have hcast : ∀ w : Fin n, (((D.outNbrs w).card * ((D.outNbrs w).card - 1) : ℕ) : ℝ) =
      (d : ℝ) * ((d : ℝ) - 1) := by
    intro w; rw [hreg w]
    by_cases h0 : d = 0
    · simp [h0]
    · rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero h0), Nat.cast_one]
  calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.inNbrs u ∩ D.inNbrs v).card : ℝ)
      = (((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.inNbrs u ∩ D.inNbrs v).card : ℕ) : ℝ)) := by
          push_cast; rfl
    _ = (((∑ w : Fin n, (D.outNbrs w).card * ((D.outNbrs w).card - 1) : ℕ) : ℝ)) := by rw [hnat]
    _ = ∑ w : Fin n, ((d : ℝ) * ((d : ℝ) - 1)) := by
          rw [Nat.cast_sum]; exact Finset.sum_congr rfl fun w _ => hcast w
    _ = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma sum_offDiag_twoPath_eq {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) =
      (n : ℝ) * (d : ℝ) ^ 2 := by
  have hnat : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.inNbrs v).card = n * d * d := by
    have hdiag0 : ∀ u : Fin n, (D.outNbrs u ∩ D.inNbrs u).card = 0 := fun u =>
      Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp (qfree3_out_in_disjoint D u))
    have hall : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.inNbrs v).card =
        ∑ u : Fin n, ∑ v : Fin n, (D.outNbrs u ∩ D.inNbrs v).card := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), hdiag0 u, zero_add]
    rw [hall]
    calc ∑ u : Fin n, ∑ v : Fin n, (D.outNbrs u ∩ D.inNbrs v).card
        = ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
            if D.adj u w = true ∧ D.adj w v = true then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]; congr 1; ext w
            simp [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs]
      _ = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
            if D.adj u w = true ∧ D.adj w v = true then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ u : Fin n, ∑ w ∈ D.outNbrs u, (D.outNbrs w).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hinner : ∀ w : Fin n, (∑ v : Fin n,
                if D.adj u w = true ∧ D.adj w v = true then 1 else 0) =
                if w ∈ D.outNbrs u then (D.outNbrs w).card else 0 := by
              intro w
              by_cases huw : D.adj u w = true
              · have hmem : w ∈ D.outNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
                simp only [hmem, ↓reduceIte, huw, true_and]
                rw [← Finset.card_filter]; rfl
              · have hmem : w ∉ D.outNbrs u := fun h => huw (Finset.mem_filter.mp h).2
                simp [hmem, huw]
            simp_rw [hinner, ← Finset.sum_filter]
            have hf : Finset.univ.filter (fun w => w ∈ D.outNbrs u) = D.outNbrs u := by ext w; simp
            rw [hf]
      _ = n * d * d := by
            simp_rw [hreg, Finset.sum_const, hreg, smul_eq_mul, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]; ring
  calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)
      = (((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.outNbrs u ∩ D.inNbrs v).card : ℕ) : ℝ)) := by
          push_cast; rfl
    _ = ((n * d * d : ℕ) : ℝ) := by rw [hnat]
    _ = (n : ℝ) * (d : ℝ) ^ 2 := by push_cast; ring

/-- Transitive triangle count `T_3(D) := ∑_{u → v} |N⁺(u) ∩ N⁻(v)|` (equals `∑_{u→v} (AAᵀ)_{uv}` and `∑_{u→v} (AᵀA)_{uv}`). -/
def transTriCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card

private lemma transTriCount_eq_outTwin_on_arcs {n : ℕ} (D : OrientedDigraph n) :
    ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.outNbrs v).card = transTriCount D := by
  dsimp only [transTriCount]
  have h1 : ∀ f : Fin n → Fin n → Fin n → ℕ,
      (∑ u : Fin n, ∑ v ∈ D.outNbrs u, ∑ w : Fin n, f u v w) =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, if D.adj u v = true then f u v w else 0 := by
    intro f; refine Finset.sum_congr rfl fun u _ => ?_
    rw [OrientedDigraph.outNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => by split_ifs <;> simp
  have hL : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.outNbrs v).card =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if D.adj u v = true ∧ D.adj u w = true ∧ D.adj v w = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [OrientedDigraph.outNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : D.adj u v = true
    · simp only [huv, ↓reduceIte, true_and]
      rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.outNbrs]
    · simp [huv]
  have hR : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card =
      ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
        if D.adj u w = true ∧ D.adj u v = true ∧ D.adj v w = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [OrientedDigraph.outNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases huw : D.adj u w = true
    · simp only [huw, ↓reduceIte, true_and]
      rw [← Finset.card_filter]; congr 1; ext v
      simp [OrientedDigraph.inNbrs]
    · simp [huw]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  congr 1; exact propext (by tauto)

private lemma transTriCount_eq_inTwin_on_arcs {n : ℕ} (D : OrientedDigraph n) :
    ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.inNbrs u ∩ D.inNbrs v).card = transTriCount D := by
  dsimp only [transTriCount]
  have hL : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.inNbrs u ∩ D.inNbrs v).card =
      ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
        if D.adj u v = true ∧ D.adj w u = true ∧ D.adj w v = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [OrientedDigraph.outNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : D.adj u v = true
    · simp only [huv, ↓reduceIte, true_and]
      rw [← Finset.card_filter]; congr 1; ext w; simp [OrientedDigraph.inNbrs]
    · simp [huv]
  have hR : ∑ w : Fin n, ∑ v ∈ D.outNbrs w, (D.outNbrs w ∩ D.inNbrs v).card =
      ∑ w : Fin n, ∑ v : Fin n, ∑ u : Fin n,
        if D.adj w v = true ∧ D.adj w u = true ∧ D.adj u v = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [OrientedDigraph.outNbrs, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hwv : D.adj w v = true
    · simp only [hwv, ↓reduceIte, true_and]
      rw [← Finset.card_filter]; congr 1; ext u
      simp [OrientedDigraph.inNbrs]
    · simp [hwv]
  rw [hL, hR]
  trans (∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
      if D.adj u v = true ∧ D.adj w u = true ∧ D.adj w v = true then 1 else 0)
  · exact Finset.sum_congr rfl fun u _ => Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  congr 1; exact propext (by tauto)

private lemma transTriCount_le_choose2 {n d : ℕ} (D : OrientedDigraph n)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    2 * (transTriCount D : ℝ) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
  have hnat : 2 * transTriCount D ≤ n * (d * (d - 1)) := by
    have hsum : transTriCount D = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card := rfl
    rw [hsum, Finset.mul_sum]
    have hper : ∀ u : Fin n, 2 * ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card ≤ d * (d - 1) := by
      intro u
      have hsub : ∀ v ∈ D.outNbrs u, ∀ w ∈ D.outNbrs u,
          (if D.adj w v = true then 1 else 0) + (if D.adj v w = true then 1 else 0) ≤
          if v ≠ w then 1 else 0 := by
        intro v _ w _
        by_cases hvw : v = w
        · subst hvw; simp [D.irrefl]
        · simp only [hvw, ne_eq, not_false_eq_true, ↓reduceIte]
          by_cases h1 : D.adj w v = true
          · simp [h1, D.antisymm w v h1]
          · rw [ite_eq_right h1, zero_add]; split_ifs <;> omega
      have hcard_eq : ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card =
          ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u, if D.adj w v = true then 1 else 0 := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.card_filter]; congr 1; ext w
        simp [OrientedDigraph.inNbrs]
      rw [hcard_eq]
      have h2 : 2 * ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u, (if D.adj w v = true then 1 else 0) =
          ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u,
            ((if D.adj w v = true then 1 else 0) + (if D.adj v w = true then 1 else 0)) := by
        simp_rw [Finset.sum_add_distrib]
        have hswap : ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u, (if D.adj v w = true then 1 else 0) =
            ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u, (if D.adj w v = true then 1 else 0) := Finset.sum_comm
        rw [hswap]; omega
      rw [h2]
      calc ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u,
              ((if D.adj w v = true then 1 else 0) + (if D.adj v w = true then 1 else 0))
          ≤ ∑ v ∈ D.outNbrs u, ∑ w ∈ D.outNbrs u, (if v ≠ w then 1 else 0) :=
              Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => hsub v hv w hw
        _ = ∑ v ∈ D.outNbrs u, ((D.outNbrs u).erase v).card := by
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [← Finset.card_filter]; congr 1; ext w
              simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1.symm⟩⟩
        _ = d * (d - 1) := by
              calc ∑ v ∈ D.outNbrs u, ((D.outNbrs u).erase v).card
                  = ∑ _v ∈ D.outNbrs u, ((D.outNbrs u).card - 1) :=
                      Finset.sum_congr rfl fun v hv => Finset.card_erase_of_mem hv
                _ = d * (d - 1) := by rw [Finset.sum_const, hreg u, smul_eq_mul]
    calc ∑ u : Fin n, 2 * ∑ v ∈ D.outNbrs u, (D.outNbrs u ∩ D.inNbrs v).card
        ≤ ∑ _u : Fin n, d * (d - 1) := Finset.sum_le_sum fun u _ => hper u
      _ = n * (d * (d - 1)) := by simp
  have hcast : ((n * (d * (d - 1)) : ℕ) : ℝ) = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := by
    by_cases hd0 : d = 0
    · simp [hd0]
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hd0), Nat.cast_one]; ring
  calc 2 * (transTriCount D : ℝ) = ((2 * transTriCount D : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ((n * (d * (d - 1)) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) := hcast

private lemma sum_compl_mask_decomp {n : ℕ} (D : OrientedDigraph n) (f : Fin n → Fin n → ℝ)
    (hsym_on_arcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, f u v +
        ∑ u : Fin n, ∑ v ∈ D.inNbrs u, f u v =
      ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (f u v + f v u)) :
    let M := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
      p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false
    ∑ p ∈ M, f p.1 p.2 =
      (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v) -
        ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (f u v + f v u) := by
  intro M
  have hfull : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
      (∑ p ∈ M, f p.1 p.2) +
        (∑ u : Fin n, ∑ v ∈ D.outNbrs u, f u v + ∑ u : Fin n, ∑ v ∈ D.inNbrs u, f u v) := by
    have hsplit : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
        (∑ v ∈ (Finset.univ.erase u).filter (fun v => D.adj u v = false ∧ D.adj v u = false), f u v) +
        (∑ v ∈ D.outNbrs u, f u v + ∑ v ∈ D.inNbrs u, f u v) := by
      intro u
      have hdisj : Disjoint (D.outNbrs u) (D.inNbrs u) := qfree3_out_in_disjoint D u
      rw [← Finset.sum_union hdisj]
      have hsub : D.outNbrs u ∪ D.inNbrs u ⊆ Finset.univ.erase u := by
        intro v hv
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        rintro rfl
        rcases Finset.mem_union.mp hv with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; exact absurd this (by decide)
        · have := (Finset.mem_filter.mp h2).2; rw [D.irrefl] at this; exact absurd this (by decide)
      have hsdiff : (Finset.univ.erase u) \ (D.outNbrs u ∪ D.inNbrs u) =
          (Finset.univ.erase u).filter (fun v => D.adj u v = false ∧ D.adj v u = false) := by
        ext v
        simp only [Finset.mem_sdiff, Finset.mem_union, OrientedDigraph.outNbrs,
          OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨h1, ?_, ?_⟩
          · exact adj_false_of_eq_false (fun h => h2 (Or.inl h))
          · exact adj_false_of_eq_false (fun h => h2 (Or.inr h))
        · rintro ⟨h1, h2, h3⟩; refine ⟨h1, ?_⟩
          rintro (h | h) <;> simp_all
      rw [← hsdiff, Finset.sum_sdiff hsub]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    have her : Finset.univ.erase u = Finset.univ.filter (fun v : Fin n => u ≠ v) := by
      ext v; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
      exact ⟨Ne.symm, Ne.symm⟩
    rw [Finset.sum_filter, her, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases huv : u = v
    · subst huv; simp
    · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
  linarith

private lemma sum_inNbrs_eq_outNbrs_swap {n : ℕ} (D : OrientedDigraph n) (f : Fin n → Fin n → ℝ) :
    ∑ u : Fin n, ∑ v ∈ D.inNbrs u, f u v = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, f v u := by
  calc ∑ u : Fin n, ∑ v ∈ D.inNbrs u, f u v
      = ∑ u : Fin n, ∑ v : Fin n, if D.adj v u = true then f u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => by rw [OrientedDigraph.inNbrs, Finset.sum_filter]
    _ = ∑ v : Fin n, ∑ u : Fin n, if D.adj v u = true then f u v else 0 := Finset.sum_comm
    _ = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, f v u := by
          refine Finset.sum_congr rfl fun u _ => by rw [OrientedDigraph.outNbrs, Finset.sum_filter]

private lemma sum_arcs_add_swap {n : ℕ} (D : OrientedDigraph n) (f : Fin n → Fin n → ℝ) :
    ∑ u : Fin n, ∑ v ∈ D.outNbrs u, f u v + ∑ u : Fin n, ∑ v ∈ D.inNbrs u, f u v =
      ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (f u v + f v u) := by
  rw [sum_inNbrs_eq_outNbrs_swap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => by rw [Finset.sum_add_distrib]

/-- **Theorem B1 (`V83` — 6-Line Universal All-`d` `UNIF-PLUS-3` Disjointness Law):**
    For EVERY `d`-out-regular `QFree(3)` digraph `D` (`d ≥ 1`, `n > 0`, ZERO codegree or in-regularity
    assumptions!), setting `V_in := ∑ v, (d⁻(v) - d)² = n * Var(d⁻)` and `T_3 := transTriCount D`:
    1. **Universal `UNIF-PLUS-3` Lower Bound:**
       `1ᵀ Ω_3^+(D) 1 ≥ (3d + 1)n + n(d - 1) + V_in / d - 3 T_3 / d`!
    2. **Density-Interpolated TT Closure:** `3 T_3 ≤ n d (d - 1) + V_in ⇒ (3d+1)n ≤ 1ᵀ Ω_3^+ 1` (`n ≥ 3d+1`).
    3. **ALL TT-Free `QFree(3)` Sharp Mantel-Variance Bound:**
       `T_3 = 0 ⇒ 1ᵀ Ω_3^+ 1 ≥ 4 d n + V_in / d` (hence `n ≥ 4d + Var(d⁻)/d`, exact on `C_4[I_d]`!).
    4. **4×-Sharper Universal Variance Threshold:** `V_in ≥ n d (d - 1) / 2 ⇒ (3d+1)n ≤ 1ᵀ Ω_3^+ 1` (`n ≥ 3d+1`)! -/
theorem unifPlus3_disjointness_law_ttFree_and_variance {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    let T3 : ℝ := (transTriCount D : ℝ)
    let Vin : ℝ := ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2
    let omP : ℝ := ∑ i : Fin n, ∑ j : Fin n, omegaPlus D 3 i j
    (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) ≤ omP ∧
    (3 * T3 ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ omP ∧ 3 * d + 1 ≤ n) ∧
    (transTriCount D = 0 →
      ((4 * d * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ omP ∧
      (4 * (d : ℝ)) + Vin / ((n : ℝ) * (d : ℝ)) ≤ (n : ℝ)) ∧
    ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) / 2 ≤ Vin →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ omP ∧ 3 * d + 1 ≤ n) := by
  intro T3 Vin omP
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let M : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false
  let Base : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 = p.2 ∨ D.adj p.1 p.2 = true ∨ D.adj p.2 p.1 = true
  let f : Fin n → Fin n → ℝ := fun u v =>
    ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) + ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)
  -- Step 1: Pointwise disjointness bound `f u v ≤ d` for EVERY `u, v`!
  have hf_le_d : ∀ u v : Fin n, f u v ≤ (d : ℝ) := by
    intro u v; dsimp only [f]
    have hdisj : Disjoint (D.outNbrs u ∩ D.outNbrs v) (D.outNbrs u ∩ D.inNbrs v) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (qfree3_out_in_disjoint D v)
    have hsub : (D.outNbrs u ∩ D.outNbrs v) ∪ (D.outNbrs u ∩ D.inNbrs v) ⊆ D.outNbrs u :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hnat : (D.outNbrs u ∩ D.outNbrs v).card + (D.outNbrs u ∩ D.inNbrs v).card ≤ d := by
      rw [← Finset.card_union_of_disjoint hdisj, ← hreg u]
      exact Finset.card_le_card hsub
    exact_mod_cast hnat
  -- Step 2: Every `(u, v) ∈ M` with `f u v > 0` has `omegaPlus D 3 u v = 1`, hence `f u v ≤ d * omegaPlus D 3 u v`!
  have hf_le_om : ∀ p ∈ M, f p.1 p.2 ≤ (d : ℝ) * omegaPlus D 3 p.1 p.2 := by
    intro p _
    by_cases hpos : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card + (D.outNbrs p.1 ∩ D.inNbrs p.2).card
    · have hom1 : omegaPlus D 3 p.1 p.2 = 1 := by
        dsimp only [omegaPlus, Matrix.of_apply]
        have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨ hasOutTwin D p.1 p.2 := by
          by_cases h1 : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
            have hw' := Finset.mem_inter.mp hw
            exact Or.inr (Or.inr (Or.inr ⟨w, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩))
          · have h2 : 0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card := by omega
            obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
            have hw' := Finset.mem_inter.mp hw
            refine Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨2, by omega, le_rfl,
              w, (Finset.mem_filter.mp hw'.1).2, p.2, (Finset.mem_filter.mp hw'.2).2, rfl⟩))
        have h31 : (3 + 1) / 2 = 2 := rfl
        have h32 : 3 / 2 = 1 := rfl
        rw [h31, h32]; simp only [hor, ↓reduceIte]
      rw [hom1, mul_one]; exact hf_le_d p.1 p.2
    · have h0 : f p.1 p.2 = 0 := by
        have h1 : (D.outNbrs p.1 ∩ D.outNbrs p.2).card = 0 := by omega
        have h2 : (D.outNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
        simp [f, h1, h2]
      rw [h0]
      have hom_nn : 0 ≤ omegaPlus D 3 p.1 p.2 := by
        dsimp only [omegaPlus, Matrix.of_apply]; split_ifs <;> norm_num
      exact mul_nonneg (le_of_lt hd_pos) hom_nn
  -- Step 3: Exact sum of `f` over `M`!
  have hsum_M : ∑ p ∈ M, f p.1 p.2 =
      (n : ℝ) * (2 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 3 * T3 := by
    have hd1 := sum_compl_mask_decomp D f (sum_arcs_add_swap D f)
    dsimp only at hd1
    rw [hd1]
    have htot : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, f u v =
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin + (n : ℝ) * (d : ℝ) ^ 2 := by
      simp_rw [f, Finset.sum_add_distrib]
      rw [sum_offDiag_outTwin_eq D hreg, sum_offDiag_twoPath_eq D hreg]
    have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (f u v + f v u) = 3 * T3 := by
      have hback0 : ∀ u : Fin n, ∀ v ∈ D.outNbrs u, (D.outNbrs v ∩ D.inNbrs u).card = 0 := by
        intro u v hv
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have hw' := Finset.mem_inter.mp hw
        have huv : D.adj u v = true := (Finset.mem_filter.mp hv).2
        have hvw : D.adj v w = true := (Finset.mem_filter.mp hw'.1).2
        have hwu : D.adj w u = true := (Finset.mem_filter.mp hw'.2).2
        rw [qfree3_no_2path_back hfree huv hvw] at hwu; exact absurd hwu (by decide)
      have hsym_out : ∀ u v : Fin n, (D.outNbrs v ∩ D.outNbrs u).card = (D.outNbrs u ∩ D.outNbrs v).card :=
        fun u v => by rw [Finset.inter_comm]
      have hterm : ∀ u : Fin n, ∀ v ∈ D.outNbrs u,
          f u v + f v u = 2 * ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) +
            ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) := by
        intro u v hv; dsimp only [f]; rw [hback0 u v hv, hsym_out u v]; push_cast; ring
      calc ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (f u v + f v u)
          = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (2 * ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) +
              ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)) :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => hterm u v hv
        _ = 2 * (∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)) +
              (∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        _ = 3 * T3 := by
              have h1 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) = T3 := by
                dsimp only [T3]; exact_mod_cast transTriCount_eq_outTwin_on_arcs D
              have h2 : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) = T3 := by
                dsimp only [T3, transTriCount]; push_cast; rfl
              rw [h1, h2]; ring
    rw [htot, harcs]; ring
  -- Step 4: Decompose `omP = Base.card + ∑_{p ∈ M} omegaPlus D 3 p.1 p.2`!
  have homP_split : omP = (((2 * d + 1) * n : ℕ) : ℝ) + ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
    have hdisj : Disjoint Base M := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Base, M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h | h <;> simp_all
    have hunion : Base ∪ M = Finset.univ ×ˢ Finset.univ := by
      ext p; simp only [Base, M, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, iff_true]
      by_cases h1 : p.1 = p.2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : D.adj p.1 p.2 = true
        · exact Or.inl (Or.inr (Or.inl h2))
        · by_cases h3 : D.adj p.2 p.1 = true
          · exact Or.inl (Or.inr (Or.inr h3))
          · exact Or.inr ⟨h1, adj_false_of_eq_false h2, adj_false_of_eq_false h3⟩
    have hprod : omP = ∑ p ∈ Finset.univ ×ˢ Finset.univ, omegaPlus D 3 p.1 p.2 := by
      dsimp only [omP]; rw [Finset.sum_product]
    rw [hprod, ← hunion, Finset.sum_union hdisj]
    congr 1
    have hbase1 : ∀ p ∈ Base, omegaPlus D 3 p.1 p.2 = 1 := by
      intro p hp
      simp only [Base, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      dsimp only [omegaPlus, Matrix.of_apply]
      have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨ hasOutTwin D p.1 p.2 := by
        rcases hp with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨1, le_rfl, by omega, p.2, h, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ((D.cumBall_eq_true_iff 1 p.2 p.1).mpr ⟨1, le_rfl, le_rfl, p.1, h, rfl⟩)))
      have h31 : (3 + 1) / 2 = 2 := rfl
      have h32 : 3 / 2 = 1 := rfl
      rw [h31, h32]; simp only [hor, ↓reduceIte]
    rw [Finset.sum_congr rfl hbase1, Finset.sum_const, nsmul_eq_mul, mul_one, qfree3_base_pair_count D hreg]
  have hM_lb : ((n : ℝ) * (2 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 3 * T3) / (d : ℝ) ≤
      ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
    rw [div_le_iff₀ hd_pos, ← hsum_M, mul_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => hf_le_om p hp
  have hmain : (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) ≤ omP := by
    rw [homP_split]
    have halg : (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) =
        (((2 * d + 1) * n : ℕ) : ℝ) + ((n : ℝ) * (2 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 3 * T3) / (d : ℝ) := by
      push_cast; field_simp [hd_pos.ne']; ring
    rw [halg]; linarith
  have homP_ub : omP ≤ ((n * n : ℕ) : ℝ) := by
    calc omP ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).1.trans
              ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.1.trans
                (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.2))
      _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
  have hle_to_ch3 : (((3 * d + 1) * n : ℕ) : ℝ) ≤ omP → 3 * d + 1 ≤ n := fun h => by
    have hnat : (3 * d + 1) * n ≤ n * n := by exact_mod_cast h.trans homP_ub
    exact Nat.le_of_mul_le_mul_right hnat hn
  refine ⟨hmain, ?_, ?_, ?_⟩
  · intro hT3
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ omP := by
      have h0 : 0 ≤ (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) := by
        have hmul : 0 ≤ ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 3 * T3) / (d : ℝ) :=
          div_nonneg (by linarith) (le_of_lt hd_pos)
        have heq : (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) =
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 3 * T3) / (d : ℝ) := by
          field_simp [hd_pos.ne']
        rw [heq]; exact hmul
      linarith
    exact ⟨hge, hle_to_ch3 hge⟩
  · intro hT0
    have hT30 : T3 = 0 := by dsimp only [T3]; rw [hT0]; simp
    have hge : ((4 * d * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ omP := by
      rw [hT30] at hmain
      have halg : ((4 * d * n : ℕ) : ℝ) + Vin / (d : ℝ) =
          (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * 0 / (d : ℝ) := by
        push_cast; ring
      rw [halg]; exact hmain
    refine ⟨hge, ?_⟩
    have h1 : ((4 * d * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      have := hge.trans homP_ub; push_cast at this ⊢; linarith
    have h2 : (4 * (d : ℝ) + Vin / ((n : ℝ) * (d : ℝ))) * (n : ℝ) =
        ((4 * d * n : ℕ) : ℝ) + Vin / (d : ℝ) := by
      push_cast; field_simp [hn_pos.ne', hd_pos.ne']
    nlinarith
  · intro hV
    have hT3_ub := transTriCount_le_choose2 D hreg
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ omP := by
      have h0 : 0 ≤ (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) := by
        have hmul : 0 ≤ ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 3 * T3) / (d : ℝ) :=
          div_nonneg (by linarith) (le_of_lt hd_pos)
        have heq : (n : ℝ) * ((d : ℝ) - 1) + Vin / (d : ℝ) - 3 * T3 / (d : ℝ) =
            ((n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 3 * T3) / (d : ℝ) := by
          field_simp [hd_pos.ne']
        rw [heq]; exact hmul
      linarith
    exact ⟨hge, hle_to_ch3 hge⟩

/-- **Theorem B2 (`V83` — All-`d` Sharp Codegree & 2-Path Multiplicity Laws on `QFree(3)`):**
    For EVERY `d`-out-regular `QFree(3)` digraph `D` (`d ≥ 1`, `n > 0`), `n ≥ 3d + 1` holds
    unconditionally under ANY of:
    1. **Out-codegree (`UNIF-PLUS-3`):** `λ_out * (n d) ≤ n d (d - 1) + V_in - 2 T_3`;
    2. **In-codegree (`UNIF-TWIN-3`):** `λ_in * (n d) ≤ n d (d - 1) - 2 T_3`;
    3. **2-path multiplicity (already Bare `Ω_3`!):** `λ_2 ≤ (d + 1) / 2`;
    4. **Joint `λ_out + λ_2` (ZERO `T_3` hypothesis!):** `(λ_out + λ_2) * (n d) ≤ n d (d + 1) / 2 + V_in`! -/
theorem qfree3_sharp_codegree_and_twoPath_laws {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    let T3 : ℝ := (transTriCount D : ℝ)
    let Vin : ℝ := ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2
    -- (1) Out-codegree law
    (∀ lamOut : ℝ, 0 < lamOut →
      (∀ u v : Fin n, u ≠ v → D.adj u v = false → D.adj v u = false →
        ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) ≤ lamOut) →
      lamOut * ((n : ℝ) * (d : ℝ)) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 2 * T3 →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j ∧ 3 * d + 1 ≤ n) ∧
    -- (2) In-codegree law
    (∀ lamIn : ℝ, 0 < lamIn →
      (∀ u v : Fin n, u ≠ v → D.adj u v = false → D.adj v u = false →
        ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) ≤ lamIn) →
      lamIn * ((n : ℝ) * (d : ℝ)) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 3 i j ∧ 3 * d + 1 ≤ n) ∧
    -- (3) 2-path multiplicity law
    (∀ lam2 : ℝ, 0 < lam2 →
      (∀ u v : Fin n, u ≠ v → D.adj u v = false → D.adj v u = false →
        ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) ≤ lam2) →
      lam2 ≤ ((d : ℝ) + 1) / 2 →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j ∧ 3 * d + 1 ≤ n) ∧
    -- (4) Joint `λ_out + λ_2` law
    (∀ lamJ : ℝ, 0 < lamJ →
      (∀ u v : Fin n, u ≠ v → D.adj u v = false → D.adj v u = false →
        ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) + ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) ≤ lamJ) →
      lamJ * ((n : ℝ) * (d : ℝ)) ≤ (n : ℝ) * (d : ℝ) * ((d : ℝ) + 1) / 2 + Vin →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j ∧ 3 * d + 1 ≤ n) := by
  intro T3 Vin
  let M : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false
  let Base : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 = p.2 ∨ D.adj p.1 p.2 = true ∨ D.adj p.2 p.1 = true
  have hdisjBM : Disjoint Base M := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Base, M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with h | h | h <;> simp_all
  have hunionBM : Base ∪ M = Finset.univ ×ˢ Finset.univ := by
    ext p; simp only [Base, M, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_self, true_and, iff_true]
    by_cases h1 : p.1 = p.2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : D.adj p.1 p.2 = true
      · exact Or.inl (Or.inr (Or.inl h2))
      · by_cases h3 : D.adj p.2 p.1 = true
        · exact Or.inl (Or.inr (Or.inr h3))
        · exact Or.inr ⟨h1, adj_false_of_eq_false h2, adj_false_of_eq_false h3⟩
  have hsplit_op : ∀ (op : Fin n → Fin n → ℝ),
      (∀ p ∈ Base, op p.1 p.2 = 1) →
      (∑ i : Fin n, ∑ j : Fin n, op i j) = (((2 * d + 1) * n : ℕ) : ℝ) + ∑ p ∈ M, op p.1 p.2 := by
    intro op h1
    calc ∑ i : Fin n, ∑ j : Fin n, op i j
        = ∑ p ∈ Finset.univ ×ˢ Finset.univ, op p.1 p.2 := by rw [Finset.sum_product]
      _ = ∑ p ∈ Base, op p.1 p.2 + ∑ p ∈ M, op p.1 p.2 := by rw [← hunionBM, Finset.sum_union hdisjBM]
      _ = (((2 * d + 1) * n : ℕ) : ℝ) + ∑ p ∈ M, op p.1 p.2 := by
            rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, qfree3_base_pair_count D hreg]
  have hbase_omP : ∀ p ∈ Base, omegaPlus D 3 p.1 p.2 = 1 := by
    intro p hp; simp only [Base, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    dsimp only [omegaPlus, Matrix.of_apply]
    have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨ hasOutTwin D p.1 p.2 := by
      rcases hp with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨1, le_rfl, by omega, p.2, h, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ((D.cumBall_eq_true_iff 1 p.2 p.1).mpr ⟨1, le_rfl, le_rfl, p.1, h, rfl⟩)))
    have h31 : (3 + 1) / 2 = 2 := rfl
    have h32 : 3 / 2 = 1 := rfl
    rw [h31, h32]; simp only [hor, ↓reduceIte]
  have hbase_omT : ∀ p ∈ Base, omegaTwin D 3 p.1 p.2 = 1 := fun p hp =>
    le_antisymm ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D p.1 p.2).2.1.trans
      (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D p.1 p.2).2.2)
      ((hbase_omP p hp) ▸ (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D p.1 p.2).1)
  have htoCH3_P : ((((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j) → 3 * d + 1 ≤ n := fun h => by
    have hub : ∑ i : Fin n, ∑ j : Fin n, omegaPlus D 3 i j ≤ ((n * n : ℕ) : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, omegaPlus D 3 i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).1.trans
                ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.1.trans
                  (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.2))
        _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast h.trans hub) hn
  have htoCH3_T : ((((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 3 i j) → 3 * d + 1 ≤ n := fun h => by
    have hub : ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 3 i j ≤ ((n * n : ℕ) : ℝ) := by
      calc ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 3 i j
          ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              ((unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.1.trans
                (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.2)
        _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
    exact Nat.le_of_mul_le_mul_right (by exact_mod_cast h.trans hub) hn
  -- Exact sums on `M` of out-twin, in-twin, and 2-path counts:
  have hM_out : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.outNbrs p.2).card : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 2 * T3 := by
    let g : Fin n → Fin n → ℝ := fun u v => ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)
    have hd1 := sum_compl_mask_decomp D g (sum_arcs_add_swap D g)
    dsimp only at hd1; rw [hd1, sum_offDiag_outTwin_eq D hreg]
    have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u) = 2 * T3 := by
      have h1 : ∀ u v : Fin n, g u v + g v u = 2 * ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) :=
        fun u v => by dsimp only [g]; rw [Finset.inter_comm (D.outNbrs v)]; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hcast : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) = T3 := by
        dsimp only [T3]; exact_mod_cast transTriCount_eq_outTwin_on_arcs D
      rw [hcast]
    rw [harcs]
  have hM_in : ∑ p ∈ M, ((D.inNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) - 2 * T3 := by
    let g : Fin n → Fin n → ℝ := fun u v => ((D.inNbrs u ∩ D.inNbrs v).card : ℝ)
    have hd1 := sum_compl_mask_decomp D g (sum_arcs_add_swap D g)
    dsimp only at hd1; rw [hd1, sum_offDiag_inTwin_eq D hreg]
    have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u) = 2 * T3 := by
      have h1 : ∀ u v : Fin n, g u v + g v u = 2 * ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) :=
        fun u v => by dsimp only [g]; rw [Finset.inter_comm (D.inNbrs v)]; ring
      simp_rw [h1, ← Finset.mul_sum]
      have hcast : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.inNbrs u ∩ D.inNbrs v).card : ℝ) = T3 := by
        dsimp only [T3]; exact_mod_cast transTriCount_eq_inTwin_on_arcs D
      rw [hcast]
    rw [harcs]
  have hM_p2 : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) =
      (n : ℝ) * (d : ℝ) ^ 2 - T3 := by
    let g : Fin n → Fin n → ℝ := fun u v => ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)
    have hd1 := sum_compl_mask_decomp D g (sum_arcs_add_swap D g)
    dsimp only at hd1; rw [hd1, sum_offDiag_twoPath_eq D hreg]
    have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u) = T3 := by
      have hback0 : ∀ u : Fin n, ∀ v ∈ D.outNbrs u, g v u = 0 := by
        intro u v hv; dsimp only [g]
        have : (D.outNbrs v ∩ D.inNbrs u).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw; have hw' := Finset.mem_inter.mp hw
          have hwu := (Finset.mem_filter.mp hw'.2).2
          rw [qfree3_no_2path_back hfree (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw'.1).2] at hwu
          exact absurd hwu (by decide)
        rw [this]; simp
      calc ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u)
          = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, g u v :=
              Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => by rw [hback0 u v hv, add_zero]
        _ = T3 := by dsimp only [g, T3, transTriCount]; push_cast; rfl
    rw [harcs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Out-codegree law
    intro lamOut hlp hcap hcond
    have hM_ge : (n : ℝ) * (d : ℝ) ≤ ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
      have h1 : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.outNbrs p.2).card : ℝ) ≤
          lamOut * ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hc : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
          have hw' := Finset.mem_inter.mp hw
          have hom1 : omegaPlus D 3 p.1 p.2 = 1 := by
            dsimp only [omegaPlus, Matrix.of_apply]
            have h31 : (3 + 1) / 2 = 2 := rfl
            have h32 : 3 / 2 = 1 := rfl
            rw [h31, h32]
            have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨
                hasOutTwin D p.1 p.2 :=
              Or.inr (Or.inr (Or.inr ⟨w, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩))
            simp only [hor, ↓reduceIte]
          rw [hom1, mul_one]; exact hcap p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
        · have h0 : (D.outNbrs p.1 ∩ D.outNbrs p.2).card = 0 := by omega
          rw [h0]; simp only [Nat.cast_zero]
          have hom_nn : 0 ≤ omegaPlus D 3 p.1 p.2 := by
            dsimp only [omegaPlus, Matrix.of_apply]; split_ifs <;> norm_num
          exact mul_nonneg (le_of_lt hlp) hom_nn
      rw [hM_out] at h1; nlinarith
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j := by
      rw [hsplit_op (omegaPlus D 3) hbase_omP]; push_cast at hM_ge ⊢; linarith
    exact ⟨hge, htoCH3_P hge⟩
  · -- (2) In-codegree law
    intro lamIn hlp hcap hcond
    have hM_ge : (n : ℝ) * (d : ℝ) ≤ ∑ p ∈ M, omegaTwin D 3 p.1 p.2 := by
      have h1 : ∑ p ∈ M, ((D.inNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) ≤
          lamIn * ∑ p ∈ M, omegaTwin D 3 p.1 p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hc : 0 < (D.inNbrs p.1 ∩ D.inNbrs p.2).card
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
          have hw' := Finset.mem_inter.mp hw
          have hom1 : omegaTwin D 3 p.1 p.2 = 1 := by
            dsimp only [omegaTwin, Matrix.of_apply]
            have h31 : (3 + 1) / 2 = 2 := rfl
            have h32 : 3 / 2 = 1 := rfl
            rw [h31, h32]
            have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨
                hasOutTwin D p.1 p.2 ∨ hasInTwin D p.1 p.2 :=
              Or.inr (Or.inr (Or.inr (Or.inr ⟨w, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩)))
            simp only [hor, ↓reduceIte]
          rw [hom1, mul_one]; exact hcap p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
        · have h0 : (D.inNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
          rw [h0]; simp only [Nat.cast_zero]
          have hom_nn : 0 ≤ omegaTwin D 3 p.1 p.2 := ((omegaTwin_bounds_rev_and_bhg_dom D).1 p.1 p.2).2.1
          exact mul_nonneg (le_of_lt hlp) hom_nn
      rw [hM_in] at h1; nlinarith
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaTwin D 3 i j := by
      rw [hsplit_op (omegaTwin D 3) hbase_omT]; push_cast at hM_ge ⊢; linarith
    exact ⟨hge, htoCH3_T hge⟩
  · -- (3) 2-path multiplicity law
    intro lam2 hlp hcap hcond
    have hT3_ub := transTriCount_le_choose2 D hreg
    have hM_ge : (n : ℝ) * (d : ℝ) ≤ ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
      have h1 : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) ≤
          lam2 * ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hc : 0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hc
          have hw' := Finset.mem_inter.mp hw
          have hom1 : omegaPlus D 3 p.1 p.2 = 1 := by
            dsimp only [omegaPlus, Matrix.of_apply]
            have h31 : (3 + 1) / 2 = 2 := rfl
            have h32 : 3 / 2 = 1 := rfl
            rw [h31, h32]
            have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨
                hasOutTwin D p.1 p.2 :=
              Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨2, by omega, le_rfl,
                w, (Finset.mem_filter.mp hw'.1).2, p.2, (Finset.mem_filter.mp hw'.2).2, rfl⟩))
            simp only [hor, ↓reduceIte]
          rw [hom1, mul_one]; exact hcap p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
        · have h0 : (D.outNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
          rw [h0]; simp only [Nat.cast_zero]
          have hom_nn : 0 ≤ omegaPlus D 3 p.1 p.2 := by
            dsimp only [omegaPlus, Matrix.of_apply]; split_ifs <;> norm_num
          exact mul_nonneg (le_of_lt hlp) hom_nn
      rw [hM_p2] at h1
      have hnd_nn : (0 : ℝ) ≤ (n : ℝ) * (d : ℝ) := by positivity
      nlinarith
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j := by
      rw [hsplit_op (omegaPlus D 3) hbase_omP]; push_cast at hM_ge ⊢; linarith
    exact ⟨hge, htoCH3_P hge⟩
  · -- (4) Joint `λ_out + λ_2` law
    intro lamJ hlp hcap hcond
    have hT3_ub := transTriCount_le_choose2 D hreg
    have hM_ge : (n : ℝ) * (d : ℝ) ≤ ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
      have h1 : ∑ p ∈ M, (((D.outNbrs p.1 ∩ D.outNbrs p.2).card : ℝ) +
            ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ)) ≤
          lamJ * ∑ p ∈ M, omegaPlus D 3 p.1 p.2 := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2
        by_cases hc : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card + (D.outNbrs p.1 ∩ D.inNbrs p.2).card
        · have hom1 : omegaPlus D 3 p.1 p.2 = 1 := by
            dsimp only [omegaPlus, Matrix.of_apply]
            have h31 : (3 + 1) / 2 = 2 := rfl
            have h32 : 3 / 2 = 1 := rfl
            rw [h31, h32]
            have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 1 p.2 p.1 = true ∨
                hasOutTwin D p.1 p.2 := by
              by_cases h1 : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card
              · obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
                have hw' := Finset.mem_inter.mp hw
                exact Or.inr (Or.inr (Or.inr ⟨w, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩))
              · have h2 : 0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card := by omega
                obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
                have hw' := Finset.mem_inter.mp hw
                exact Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨2, by omega, le_rfl,
                  w, (Finset.mem_filter.mp hw'.1).2, p.2, (Finset.mem_filter.mp hw'.2).2, rfl⟩))
            simp only [hor, ↓reduceIte]
          rw [hom1, mul_one]; exact hcap p.1 p.2 hp'.1 hp'.2.1 hp'.2.2
        · have h0a : (D.outNbrs p.1 ∩ D.outNbrs p.2).card = 0 := by omega
          have h0b : (D.outNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
          rw [h0a, h0b]; simp only [Nat.cast_zero, add_zero]
          have hom_nn : 0 ≤ omegaPlus D 3 p.1 p.2 := by
            dsimp only [omegaPlus, Matrix.of_apply]; split_ifs <;> norm_num
          exact mul_nonneg (le_of_lt hlp) hom_nn
      rw [Finset.sum_add_distrib, hM_out, hM_p2] at h1; nlinarith
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ ∑ i, ∑ j, omegaPlus D 3 i j := by
      rw [hsplit_op (omegaPlus D 3) hbase_omP]; push_cast at hM_ge ⊢; linarith
    exact ⟨hge, htoCH3_P hge⟩

/-- Ordered opposite-pair count `Q_4(D)` on directed 4-cycles: pairs `(u, v)` outside
    `I ∪ E ∪ Eᵀ` with both a 2-path `u → · → v` and a 2-path `v → · → u`. -/
def q4OppPairCount {n : ℕ} (D : OrientedDigraph n) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n =>
    p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false ∧
    0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card ∧ 0 < (D.outNbrs p.2 ∩ D.inNbrs p.1).card).card

/-- **Theorem B3 (`V83` — 5-Line `UNIF-4-on-QF3` Universal `Q_4`/Variance/TT Law, ZERO TT Hypothesis!):**
    For EVERY `d`-out-regular `QFree(3)` digraph `D` (`d ≥ 1`, `n > 0`):
    1. **Exact Master Inequality:**
       `1ᵀ Ω_4^{twin}(D) 1 ≥ (3d + 1)n + n(2d - 1) + V_in / d - 4 T_3 / d - Q_4(D) ≥ (3d + 1)n + n + V_in / d - Q_4(D)`!
    2. **ALL `QFree(4)` Digraphs (`Q_4 = 0`, arbitrary `T_3` up to `n C(d, 2)`):**
       `1ᵀ Ω_4^{twin}(D) 1 ≥ (3d + 2)n + V_in / d`, hence `n ≥ 3d + 2`!
    3. **Bounded 4-Cycle `QFree(3)` Closure:** Whenever `Q_4(D) ≤ n(2d - 1) + V_in / d - 4 T_3 / d`
       (in particular `Q_4(D) ≤ n + V_in / d`), `UNIF-4-on-QF3` and `n ≥ 3d + 1` hold unconditionally! -/
theorem unif4OnQF3_Q4_variance_law {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe 3)
    (hreg : ∀ v : Fin n, (D.outNbrs v).card = d) :
    let T3 : ℝ := (transTriCount D : ℝ)
    let Vin : ℝ := ∑ v : Fin n, (((D.inNbrs v).card : ℝ) - (d : ℝ)) ^ 2
    let Q4 : ℝ := (q4OppPairCount D : ℝ)
    let om4 : ℝ := ∑ i : Fin n, ∑ j : Fin n, omegaTwin D 4 i j
    (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * (2 * (d : ℝ) - 1) + Vin / (d : ℝ) - 4 * T3 / (d : ℝ) - Q4 ≤ om4 ∧
    (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) + Vin / (d : ℝ) - Q4 ≤ om4 ∧
    (¬D.hasDirectedCycleLe 4 →
      (((3 * d + 2) * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ om4 ∧ 3 * d + 2 ≤ n) ∧
    (Q4 ≤ (n : ℝ) * (2 * (d : ℝ) - 1) + Vin / (d : ℝ) - 4 * T3 / (d : ℝ) →
      (((3 * d + 1) * n : ℕ) : ℝ) ≤ om4 ∧ 3 * d + 1 ≤ n) := by
  intro T3 Vin Q4 om4
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let M : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false
  let Base : Finset (Fin n × Fin n) := (Finset.univ ×ˢ Finset.univ).filter fun p =>
    p.1 = p.2 ∨ D.adj p.1 p.2 = true ∨ D.adj p.2 p.1 = true
  let Q4Set : Finset (Fin n × Fin n) := M.filter fun p =>
    0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card ∧ 0 < (D.outNbrs p.2 ∩ D.inNbrs p.1).card
  have hQ4_eq : Q4Set.card = q4OppPairCount D := by
    dsimp only [Q4Set, M, q4OppPairCount]; congr 1; ext p; simp only [Finset.mem_filter]; tauto
  let W : Fin n → Fin n → ℝ := fun u v =>
    ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) +
    ((D.outNbrs u ∩ D.inNbrs v).card : ℝ) +
    ((D.outNbrs v ∩ D.inNbrs u).card : ℝ)
  -- Pointwise bound: `W p.1 p.2 ≤ d * omegaTwin D 4 p.1 p.2 + (if p ∈ Q4Set then d else 0)`!
  have hW_le : ∀ p ∈ M, W p.1 p.2 ≤ (d : ℝ) * omegaTwin D 4 p.1 p.2 + (if p ∈ Q4Set then (d : ℝ) else 0) := by
    intro p hp
    have hdisj_uv : ((D.outNbrs p.1 ∩ D.outNbrs p.2).card : ℝ) + ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) ≤ (d : ℝ) := by
      have hd1 : Disjoint (D.outNbrs p.1 ∩ D.outNbrs p.2) (D.outNbrs p.1 ∩ D.inNbrs p.2) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (qfree3_out_in_disjoint D p.2)
      have hsub : (D.outNbrs p.1 ∩ D.outNbrs p.2) ∪ (D.outNbrs p.1 ∩ D.inNbrs p.2) ⊆ D.outNbrs p.1 :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hnat : (D.outNbrs p.1 ∩ D.outNbrs p.2).card + (D.outNbrs p.1 ∩ D.inNbrs p.2).card ≤ d := by
        rw [← Finset.card_union_of_disjoint hd1, ← hreg p.1]; exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hdisj_vu : ((D.outNbrs p.2 ∩ D.outNbrs p.1).card : ℝ) + ((D.outNbrs p.2 ∩ D.inNbrs p.1).card : ℝ) ≤ (d : ℝ) := by
      have hd1 : Disjoint (D.outNbrs p.2 ∩ D.outNbrs p.1) (D.outNbrs p.2 ∩ D.inNbrs p.1) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right (qfree3_out_in_disjoint D p.1)
      have hsub : (D.outNbrs p.2 ∩ D.outNbrs p.1) ∪ (D.outNbrs p.2 ∩ D.inNbrs p.1) ⊆ D.outNbrs p.2 :=
        Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
      have hnat : (D.outNbrs p.2 ∩ D.outNbrs p.1).card + (D.outNbrs p.2 ∩ D.inNbrs p.1).card ≤ d := by
        rw [← Finset.card_union_of_disjoint hd1, ← hreg p.2]; exact Finset.card_le_card hsub
      exact_mod_cast hnat
    have hp2_le_d : ((D.outNbrs p.2 ∩ D.inNbrs p.1).card : ℝ) ≤ (d : ℝ) := by
      have : (D.outNbrs p.2 ∩ D.inNbrs p.1).card ≤ d := by
        rw [← hreg p.2]; exact Finset.card_le_card Finset.inter_subset_left
      exact_mod_cast this
    by_cases hpos : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card +
        (D.outNbrs p.1 ∩ D.inNbrs p.2).card + (D.outNbrs p.2 ∩ D.inNbrs p.1).card
    · have hom1 : omegaTwin D 4 p.1 p.2 = 1 := by
        dsimp only [omegaTwin, Matrix.of_apply]
        have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 2 p.2 p.1 = true ∨
            hasOutTwin D p.1 p.2 ∨ hasInTwin D p.1 p.2 := by
          by_cases h1 : 0 < (D.outNbrs p.1 ∩ D.outNbrs p.2).card
          · obtain ⟨w, hw⟩ := Finset.card_pos.mp h1
            have hw' := Finset.mem_inter.mp hw
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨w, (Finset.mem_filter.mp hw'.1).2, (Finset.mem_filter.mp hw'.2).2⟩)))
          · by_cases h2 : 0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card
            · obtain ⟨w, hw⟩ := Finset.card_pos.mp h2
              have hw' := Finset.mem_inter.mp hw
              exact Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨2, by omega, le_rfl,
                w, (Finset.mem_filter.mp hw'.1).2, p.2, (Finset.mem_filter.mp hw'.2).2, rfl⟩))
            · have h3 : 0 < (D.outNbrs p.2 ∩ D.inNbrs p.1).card := by omega
              obtain ⟨w, hw⟩ := Finset.card_pos.mp h3
              have hw' := Finset.mem_inter.mp hw
              exact Or.inr (Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.2 p.1).mpr ⟨2, by omega, le_rfl,
                w, (Finset.mem_filter.mp hw'.1).2, p.1, (Finset.mem_filter.mp hw'.2).2, rfl⟩)))
        simp only [hor, ↓reduceIte]
      rw [hom1, mul_one]
      by_cases hq4 : p ∈ Q4Set
      · simp only [hq4, ↓reduceIte]; dsimp only [W]; linarith
      · simp only [hq4, ↓reduceIte, add_zero]
        have hnot : ¬(0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card ∧ 0 < (D.outNbrs p.2 ∩ D.inNbrs p.1).card) :=
          fun h => hq4 (Finset.mem_filter.mpr ⟨hp, h⟩)
        by_cases hA : (D.outNbrs p.2 ∩ D.inNbrs p.1).card = 0
        · dsimp only [W]; rw [hA]; simp only [Nat.cast_zero, add_zero]; exact hdisj_uv
        · have hB : (D.outNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
          dsimp only [W]; rw [hB, Finset.inter_comm (D.outNbrs p.1)]; simp only [Nat.cast_zero, add_zero]
          exact hdisj_vu
    · have h0a : (D.outNbrs p.1 ∩ D.outNbrs p.2).card = 0 := by omega
      have h0b : (D.outNbrs p.1 ∩ D.inNbrs p.2).card = 0 := by omega
      have h0c : (D.outNbrs p.2 ∩ D.inNbrs p.1).card = 0 := by omega
      dsimp only [W]; rw [h0a, h0b, h0c]; simp only [Nat.cast_zero, add_zero]
      have hom_nn : 0 ≤ omegaTwin D 4 p.1 p.2 := ((omegaTwin_bounds_rev_and_bhg_dom D).1 p.1 p.2).2.1
      have hif_nn : (0 : ℝ) ≤ if p ∈ Q4Set then (d : ℝ) else 0 := by split_ifs <;> linarith
      nlinarith
  -- Sum `W` over `M`!
  have hsum_W : ∑ p ∈ M, W p.1 p.2 = (n : ℝ) * (3 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 4 * T3 := by
    have hM_out : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.outNbrs p.2).card : ℝ) =
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) + Vin - 2 * T3 := by
      let g : Fin n → Fin n → ℝ := fun u v => ((D.outNbrs u ∩ D.outNbrs v).card : ℝ)
      have hd1 := sum_compl_mask_decomp D g (sum_arcs_add_swap D g)
      dsimp only at hd1; rw [hd1, sum_offDiag_outTwin_eq D hreg]
      have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u) = 2 * T3 := by
        have h1 : ∀ u v : Fin n, g u v + g v u = 2 * ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) :=
          fun u v => by dsimp only [g]; rw [Finset.inter_comm (D.outNbrs v)]; ring
        simp_rw [h1, ← Finset.mul_sum]
        have hcast : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, ((D.outNbrs u ∩ D.outNbrs v).card : ℝ) = T3 := by
          dsimp only [T3]; exact_mod_cast transTriCount_eq_outTwin_on_arcs D
        rw [hcast]
      rw [harcs]
    have hM_p2 : ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) = (n : ℝ) * (d : ℝ) ^ 2 - T3 := by
      let g : Fin n → Fin n → ℝ := fun u v => ((D.outNbrs u ∩ D.inNbrs v).card : ℝ)
      have hd1 := sum_compl_mask_decomp D g (sum_arcs_add_swap D g)
      dsimp only at hd1; rw [hd1, sum_offDiag_twoPath_eq D hreg]
      have harcs : ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u) = T3 := by
        have hback0 : ∀ u : Fin n, ∀ v ∈ D.outNbrs u, g v u = 0 := by
          intro u v hv; dsimp only [g]
          have : (D.outNbrs v ∩ D.inNbrs u).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; have hw' := Finset.mem_inter.mp hw
            have hwu := (Finset.mem_filter.mp hw'.2).2
            rw [qfree3_no_2path_back hfree (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw'.1).2] at hwu
            exact absurd hwu (by decide)
          rw [this]; simp
        calc ∑ u : Fin n, ∑ v ∈ D.outNbrs u, (g u v + g v u)
            = ∑ u : Fin n, ∑ v ∈ D.outNbrs u, g u v :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => by rw [hback0 u v hv, add_zero]
          _ = T3 := by dsimp only [g, T3, transTriCount]; push_cast; rfl
      rw [harcs]
    have hM_p2_swap : ∑ p ∈ M, ((D.outNbrs p.2 ∩ D.inNbrs p.1).card : ℝ) =
        ∑ p ∈ M, ((D.outNbrs p.1 ∩ D.inNbrs p.2).card : ℝ) := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1.symm, hp.2.2, hp.2.1⟩
      · intro _ _; rfl
    simp_rw [W, Finset.sum_add_distrib]
    rw [hM_out, hM_p2_swap, hM_p2]; ring
  have hom4_split : om4 = (((2 * d + 1) * n : ℕ) : ℝ) + ∑ p ∈ M, omegaTwin D 4 p.1 p.2 := by
    have hdisj : Disjoint Base M := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Base, M, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
      rcases h1 with h | h | h <;> simp_all
    have hunion : Base ∪ M = Finset.univ ×ˢ Finset.univ := by
      ext p; simp only [Base, M, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_univ, and_self, true_and, iff_true]
      by_cases h1 : p.1 = p.2
      · exact Or.inl (Or.inl h1)
      · by_cases h2 : D.adj p.1 p.2 = true
        · exact Or.inl (Or.inr (Or.inl h2))
        · by_cases h3 : D.adj p.2 p.1 = true
          · exact Or.inl (Or.inr (Or.inr h3))
          · exact Or.inr ⟨h1, adj_false_of_eq_false h2, adj_false_of_eq_false h3⟩
    have hprod : om4 = ∑ p ∈ Finset.univ ×ˢ Finset.univ, omegaTwin D 4 p.1 p.2 := by
      dsimp only [om4]; rw [Finset.sum_product]
    rw [hprod, ← hunion, Finset.sum_union hdisj]
    congr 1
    have hbase1 : ∀ p ∈ Base, omegaTwin D 4 p.1 p.2 = 1 := by
      intro p hp
      simp only [Base, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      dsimp only [omegaTwin, Matrix.of_apply]
      have hor : p.1 = p.2 ∨ D.cumBall 2 p.1 p.2 = true ∨ D.cumBall 2 p.2 p.1 = true ∨
          hasOutTwin D p.1 p.2 ∨ hasInTwin D p.1 p.2 := by
        rcases hp with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.1 p.2).mpr ⟨1, le_rfl, by omega, p.2, h, rfl⟩))
        · exact Or.inr (Or.inr (Or.inl ((D.cumBall_eq_true_iff 2 p.2 p.1).mpr ⟨1, le_rfl, by omega, p.1, h, rfl⟩)))
      simp only [hor, ↓reduceIte]
    rw [Finset.sum_congr rfl hbase1, Finset.sum_const, nsmul_eq_mul, mul_one, qfree3_base_pair_count D hreg]
  have hsum_q4 : ∑ p ∈ M, (if p ∈ Q4Set then (d : ℝ) else 0) = (d : ℝ) * Q4 := by
    rw [← Finset.sum_filter]
    have hf : M.filter (fun p => p ∈ Q4Set) = Q4Set := by
      ext p; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro hp; exact (Finset.mem_filter.mp hp).1
    rw [hf, Finset.sum_const, nsmul_eq_mul, hQ4_eq]; ring
  have hM_ineq : (n : ℝ) * (3 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 4 * T3 ≤
      (d : ℝ) * (∑ p ∈ M, omegaTwin D 4 p.1 p.2) + (d : ℝ) * Q4 := by
    rw [← hsum_W, ← hsum_q4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp => hW_le p hp
  have h1 : (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * (2 * (d : ℝ) - 1) + Vin / (d : ℝ) - 4 * T3 / (d : ℝ) - Q4 ≤ om4 := by
    rw [hom4_split]
    have hdiv : ((n : ℝ) * (3 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 4 * T3) / (d : ℝ) - Q4 ≤
        ∑ p ∈ M, omegaTwin D 4 p.1 p.2 := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_pos]; linarith
    have halg : (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) * (2 * (d : ℝ) - 1) + Vin / (d : ℝ) - 4 * T3 / (d : ℝ) - Q4 =
        (((2 * d + 1) * n : ℕ) : ℝ) + (((n : ℝ) * (3 * (d : ℝ) ^ 2 - (d : ℝ)) + Vin - 4 * T3) / (d : ℝ) - Q4) := by
      push_cast; field_simp [hd_pos.ne']; ring
    rw [halg]; linarith
  have hT3_ub := transTriCount_le_choose2 D hreg
  have h2 : (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) + Vin / (d : ℝ) - Q4 ≤ om4 := by
    have h4T : 4 * T3 / (d : ℝ) ≤ 2 * (n : ℝ) * ((d : ℝ) - 1) := by
      rw [div_le_iff₀ hd_pos]; linarith
    linarith
  have hom4_ub : om4 ≤ ((n * n : ℕ) : ℝ) := by
    calc om4 ≤ ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            (unifPlus3_and_unif4OnQF3_implies_literalCH3.1 D i j).2.2
      _ = ((n * n : ℕ) : ℝ) := by simp [Nat.cast_mul]
  refine ⟨h1, h2, ?_, ?_⟩
  · intro hfree4
    have hQ40 : Q4 = 0 := by
      have hcard0 : q4OppPairCount D = 0 := by
        rw [q4OppPairCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
        obtain ⟨w1, hw1⟩ := Finset.card_pos.mp hp.2.2.2.1
        obtain ⟨w2, hw2⟩ := Finset.card_pos.mp hp.2.2.2.2
        have hw1' := Finset.mem_inter.mp hw1
        have hw2' := Finset.mem_inter.mp hw2
        exact hfree4 ⟨4, by omega, le_rfl, p.1, w1, (Finset.mem_filter.mp hw1'.1).2,
          p.2, (Finset.mem_filter.mp hw1'.2).2, w2, (Finset.mem_filter.mp hw2'.1).2,
          p.1, (Finset.mem_filter.mp hw2'.2).2, rfl⟩
      dsimp only [Q4]; rw [hcard0]; simp
    have hge : (((3 * d + 2) * n : ℕ) : ℝ) + Vin / (d : ℝ) ≤ om4 := by
      rw [hQ40] at h2
      have halg : (((3 * d + 2) * n : ℕ) : ℝ) + Vin / (d : ℝ) =
          (((3 * d + 1) * n : ℕ) : ℝ) + (n : ℝ) + Vin / (d : ℝ) - 0 := by push_cast; ring
      rw [halg]; exact h2
    have hVin_nn : 0 ≤ Vin := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnat : (3 * d + 2) * n ≤ n * n := by
      have : (((3 * d + 2) * n : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        have := div_nonneg hVin_nn (le_of_lt hd_pos); linarith
      exact_mod_cast this
    exact ⟨hge, Nat.le_of_mul_le_mul_right hnat hn⟩
  · intro hQ4
    have hge : (((3 * d + 1) * n : ℕ) : ℝ) ≤ om4 := by linarith
    have hnat : (3 * d + 1) * n ≤ n * n := by exact_mod_cast hge.trans hom4_ub
    exact ⟨hge, Nat.le_of_mul_le_mul_right hnat hn⟩

/-- **Theorem B4 (`V83` — All-`d` Arbitrary-Cyclic-`Z_j` Regular & Irregular Hub Identities and
    Closures Down to `d = 3 r_j + 1`!):**
    For any `d`-out-regular `QFree(3)` digraph `D` and any hub `C = D.outNbrs v0` (`|C| = d`):
    1. **Out-twin deficit ceiling (4× sharper than `q = 4`!):** `∀ k r : ℕ, (k*(k-1) - r*k : ℝ) ≥ -(r + 1)^2 / 4`.
    2. **Exact In-Twin Formula & Lower Bound inside `C²`:**
       `|T_new^{(3)} ∩ C²| = d(d - 1) - 2 e(C) - |N_2^+ ∩ C²| ≥ (d(d - 1) - 2 e(C) - Q_4(C²)) / 2`,
       valid even when `C ⊆ V_-` and with arbitrary back-edges `Z → C`!
    3. **Exact `b_j(w)`-Cancellation Identity:**
       `∑_{w ∈ C} (|N_2^+(w)| - d) + |T_new^{(3)} ∩ C²| = ∑_{w ∈ C} |N_2^+(w) \ C| - 2 e(C) - d`!
    4. **All-`d` Closures (`B4a`, `B4b-i`, `B4b-ii`):**
       - **(B4a)** Every regular hub (`e_j = d r`, `Q_{4,j} = 0`) for ALL `r ≥ 1, d ≥ 3r + 1` has
         net surplus `≥ (5 r^2 - 1) / 4 ≥ 1 > 0`!
       - **(B4b-i)** Exact extremal boundary `d = 3r + 1` with 4-cycle hubs (`e_j = d r`,
         `p_j(w) ≥ d - ⌊2r/3⌋`) has net surplus `≥ (9 r^2 - 2 r - 3) / 12 > 0` for ALL `r ≥ 1`!
       - **(B4b-ii)** Arbitrary 4-cycle regular hubs (`Q_{4,j} ≤ d(4r + 1 - d)`) close unconditionally
         whenever `d(d - 3r - 1) > (r + 1)^2 / 4` (all `d ≥ ⌈(3 + √11)/2 * r⌉ + 1`)! -/
theorem unifTwin3_arbitraryCyclicZ_hub_closures :
    -- (1) Out-twin deficit ceiling (4× sharper than `q = 4`)
    (∀ k r : ℕ, -(((r : ℝ) + 1) ^ 2 / 4) ≤ (k : ℝ) * ((k : ℝ) - 1) - (r : ℝ) * (k : ℝ)) ∧
    -- (2) & (3) Exact hub in-twin formula, `Q_4` lower bound, & `b_j(w)`-cancellation identity
    (∀ {n d : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 3 →
      (∀ v : Fin n, (D.outNbrs v).card = d) → ∀ v0 : Fin n,
      let C := D.outNbrs v0
      let N2 : Fin n → Finset (Fin n) := fun w =>
        Finset.univ.filter fun z => z ≠ w ∧ D.adj w z = false ∧ D.adj z w = false ∧
          0 < (D.outNbrs w ∩ D.inNbrs z).card
      let eC : ℕ := ((C ×ˢ C).filter fun p => D.adj p.1 p.2 = true).card
      let n2C : ℕ := ((C ×ˢ C).filter fun p => p.2 ∈ N2 p.1).card
      let q4C : ℕ := ((C ×ˢ C).filter fun p => p.2 ∈ N2 p.1 ∧ p.1 ∈ N2 p.2).card
      let tNew3C : ℕ := ((C ×ˢ C).filter fun p =>
        p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false ∧ p.2 ∉ N2 p.1).card
      ((tNew3C : ℝ) = (d : ℝ) * ((d : ℝ) - 1) - 2 * (eC : ℝ) - (n2C : ℝ)) ∧
      (((d : ℝ) * ((d : ℝ) - 1) - 2 * (eC : ℝ) - (q4C : ℝ)) / 2 ≤ (tNew3C : ℝ)) ∧
      ((∑ w ∈ C, (((N2 w).card : ℝ) - (d : ℝ))) + (tNew3C : ℝ) =
        (∑ w ∈ C, (((N2 w \ C).card : ℝ))) - 2 * (eC : ℝ) - (d : ℝ))) ∧
    -- (4) All-`d` numerical closures (`B4a`, `B4b-i`, `B4b-ii`)
    (∀ r d : ℕ, 1 ≤ r → 3 * r + 1 ≤ d →
      ((5 * (r : ℝ) ^ 2 - 1) / 4 ≤ ((d : ℝ) * ((d : ℝ) - 1) - 2 * (d : ℝ) * (r : ℝ)) / 2 - ((r : ℝ) + 1) ^ 2 / 4) ∧
      (1 ≤ (5 * (r : ℝ) ^ 2 - 1) / 4) ∧
      (0 < (9 * (r : ℝ) ^ 2 - 2 * (r : ℝ) - 3) / 12) ∧
      ((9 * (r : ℝ) ^ 2 - 2 * (r : ℝ) - 3) / 12 ≤
        ((3 * r + 1 : ℕ) : ℝ) * (((3 * r + 1 : ℕ) : ℝ) - (((2 * r) / 3 : ℕ) : ℝ)) -
          2 * ((3 * r + 1 : ℕ) : ℝ) * (r : ℝ) - ((3 * r + 1 : ℕ) : ℝ) - ((r : ℝ) + 1) ^ 2 / 4)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k r
    have hsq : (0 : ℝ) ≤ ((k : ℝ) - ((r : ℝ) + 1) / 2) ^ 2 := sq_nonneg _
    linarith
  · intro n d D hfree hreg v0 C N2 eC n2C q4C tNew3C
    -- Partition off-diagonal `C × C` into `E(C) ⊔ E(C)ᵀ ⊔ N2_C ⊔ Tnew3_C`!
    let OffC := (C ×ˢ C).filter fun p : Fin n × Fin n => p.1 ≠ p.2
    let EC := (C ×ˢ C).filter fun p => D.adj p.1 p.2 = true
    let ECT := (C ×ˢ C).filter fun p => D.adj p.2 p.1 = true
    let N2C := (C ×ˢ C).filter fun p => p.2 ∈ N2 p.1
    let T3C := (C ×ˢ C).filter fun p =>
      p.1 ≠ p.2 ∧ D.adj p.1 p.2 = false ∧ D.adj p.2 p.1 = false ∧ p.2 ∉ N2 p.1
    have hECT_card : ECT.card = eC := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [ECT, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
      · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
    have hOff_card : OffC.card = d * (d - 1) := by
      have h1 : OffC.card = ∑ u ∈ C, (C.erase u).card := by
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp; simp only [OffC, Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_erase.mpr ⟨hp.2.symm, hp.1.2⟩⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
        · intro ⟨u, v⟩ h; simp only [Finset.mem_sigma, Finset.mem_erase] at h
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2⟩, h.2.1.symm⟩, rfl⟩
      rw [h1]
      calc ∑ u ∈ C, (C.erase u).card = ∑ _u ∈ C, (C.card - 1) :=
              Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
        _ = d * (d - 1) := by rw [Finset.sum_const, smul_eq_mul]; simp [C, hreg v0]
    have hpart_nat : eC + eC + n2C + tNew3C = d * (d - 1) := by
      have hU : EC ∪ ECT ∪ N2C ∪ T3C = OffC := by
        ext p
        simp only [EC, ECT, N2C, T3C, OffC, N2, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and]
        constructor
        · rintro (((⟨hp, h1⟩ | ⟨hp, h1⟩) | ⟨hp, hne, _, _, _⟩) | ⟨hp, hne, _, _, _⟩)
          · refine ⟨hp, fun heq => by rw [heq, D.irrefl] at h1; exact absurd h1 (by decide)⟩
          · refine ⟨hp, fun heq => by rw [heq, D.irrefl] at h1; exact absurd h1 (by decide)⟩
          · exact ⟨hp, hne.symm⟩
          · exact ⟨hp, hne⟩
        · rintro ⟨hp, hne⟩
          by_cases h1 : D.adj p.1 p.2 = true
          · exact Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))
          · by_cases h2 : D.adj p.2 p.1 = true
            · exact Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))
            · have hf1 := adj_false_of_eq_false h1
              have hf2 := adj_false_of_eq_false h2
              by_cases h3 : 0 < (D.outNbrs p.1 ∩ D.inNbrs p.2).card
              · exact Or.inl (Or.inr ⟨hp, hne.symm, hf1, hf2, h3⟩)
              · refine Or.inr ⟨hp, hne, hf1, hf2, fun h => h3 h.2.2.2⟩
      have hd12 : Disjoint EC ECT := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have ha := (Finset.mem_filter.mp h1).2
        have hb := (Finset.mem_filter.mp h2).2
        rw [D.antisymm _ _ ha] at hb; exact absurd hb (by decide)
      have hd123 : Disjoint (EC ∪ ECT) N2C := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have hn := (Finset.mem_filter.mp h2).2
        simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at hn
        rcases Finset.mem_union.mp h1 with ha | hb
        · have := (Finset.mem_filter.mp ha).2; rw [hn.2.1] at this; exact absurd this (by decide)
        · have := (Finset.mem_filter.mp hb).2; rw [hn.2.2.1] at this; exact absurd this (by decide)
      have hd1234 : Disjoint (EC ∪ ECT ∪ N2C) T3C := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have ht := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h12 | h3
        · rcases Finset.mem_union.mp h12 with ha | hb
          · have := (Finset.mem_filter.mp ha).2; rw [ht.2.1] at this; exact absurd this (by decide)
          · have := (Finset.mem_filter.mp hb).2; rw [ht.2.2.1] at this; exact absurd this (by decide)
        · exact ht.2.2.2 (Finset.mem_filter.mp h3).2
      have hsum_c := congrArg Finset.card hU
      rw [Finset.card_union_of_disjoint hd1234, Finset.card_union_of_disjoint hd123,
        Finset.card_union_of_disjoint hd12, hECT_card, hOff_card] at hsum_c
      exact hsum_c
    have hd_cast : ((d * (d - 1) : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · rw [Nat.cast_mul, Nat.cast_sub (Nat.pos_of_ne_zero hd0), Nat.cast_one]
    have htEq : (tNew3C : ℝ) = (d : ℝ) * ((d : ℝ) - 1) - 2 * (eC : ℝ) - (n2C : ℝ) := by
      have hcast : (eC : ℝ) + (eC : ℝ) + (n2C : ℝ) + (tNew3C : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hpart_nat
      rw [hd_cast] at hcast; linarith
    -- For (2), `2 * eC + 2 * n2C - q4C ≤ d * (d - 1)` because `N2C ∪ N2Cᵀ` sits inside `OffC \ (EC ∪ ECT)`!
    have hq4_bound : 2 * eC + 2 * n2C ≤ d * (d - 1) + q4C := by
      let N2CT := (C ×ˢ C).filter fun p => p.1 ∈ N2 p.2
      have hN2CT_card : N2CT.card = n2C := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp; simp only [N2CT, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩
      have hInter : (N2C ∩ N2CT).card = q4C := by
        dsimp only [N2C, N2CT, q4C]; congr 1; ext p
        simp only [Finset.mem_inter, Finset.mem_filter]; tauto
      have hUnion_card : (N2C ∪ N2CT).card + q4C = 2 * n2C := by
        have h := Finset.card_union_add_card_inter N2C N2CT
        rw [hN2CT_card, hInter] at h
        change (N2C ∪ N2CT).card + q4C = n2C + n2C at h; omega
      have hsub : EC ∪ ECT ∪ (N2C ∪ N2CT) ⊆ OffC := by
        intro p hp
        simp only [EC, ECT, N2C, N2CT, OffC, N2, Finset.mem_union, Finset.mem_filter,
          Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with (⟨hp, h1⟩ | ⟨hp, h1⟩) | (⟨hp, hne, _⟩ | ⟨hp, hne, _⟩)
        · exact ⟨hp, fun heq => by rw [heq, D.irrefl] at h1; exact absurd h1 (by decide)⟩
        · exact ⟨hp, fun heq => by rw [heq, D.irrefl] at h1; exact absurd h1 (by decide)⟩
        · exact ⟨hp, hne.symm⟩
        · exact ⟨hp, hne⟩
      have hd12 : Disjoint EC ECT := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have ha := (Finset.mem_filter.mp h1).2
        have hb := (Finset.mem_filter.mp h2).2
        rw [D.antisymm _ _ ha] at hb; exact absurd hb (by decide)
      have hd12_u : Disjoint (EC ∪ ECT) (N2C ∪ N2CT) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_union.mp h2 with hn | hn
        · have h := (Finset.mem_filter.mp hn).2
          simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases Finset.mem_union.mp h1 with ha | hb
          · have := (Finset.mem_filter.mp ha).2; rw [h.2.1] at this; exact absurd this (by decide)
          · have := (Finset.mem_filter.mp hb).2; rw [h.2.2.1] at this; exact absurd this (by decide)
        · have h := (Finset.mem_filter.mp hn).2
          simp only [N2, Finset.mem_filter, Finset.mem_univ, true_and] at h
          rcases Finset.mem_union.mp h1 with ha | hb
          · have := (Finset.mem_filter.mp ha).2; rw [h.2.2.1] at this; exact absurd this (by decide)
          · have := (Finset.mem_filter.mp hb).2; rw [h.2.1] at this; exact absurd this (by decide)
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hd12_u, Finset.card_union_of_disjoint hd12,
        hECT_card, hOff_card] at hle
      change eC + eC + (N2C ∪ N2CT).card ≤ d * (d - 1) at hle
      omega
    have htLb : ((d : ℝ) * ((d : ℝ) - 1) - 2 * (eC : ℝ) - (q4C : ℝ)) / 2 ≤ (tNew3C : ℝ) := by
      have hcast : 2 * (eC : ℝ) + 2 * (n2C : ℝ) ≤ ((d * (d - 1) : ℕ) : ℝ) + (q4C : ℝ) := by
        exact_mod_cast hq4_bound
      rw [hd_cast] at hcast; linarith
    -- For (3), `∑_{w ∈ C} |N2 w| = ∑_{w ∈ C} |N2 w \ C| + n2C`!
    have hsplit_N2 : ∑ w ∈ C, ((N2 w).card : ℝ) = (∑ w ∈ C, ((N2 w \ C).card : ℝ)) + (n2C : ℝ) := by
      have hn2_sum : n2C = ∑ w ∈ C, (N2 w ∩ C).card := by
        dsimp only [n2C]
        rw [← Finset.card_sigma]
        refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
          exact Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_inter.mpr ⟨hp.2, hp.1.2⟩⟩
        · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h)
        · intro ⟨u, v⟩ h; simp only [Finset.mem_sigma, Finset.mem_inter] at h
          exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.2⟩, h.2.1⟩, rfl⟩
      have hper : ∀ w : Fin n, ((N2 w).card : ℝ) = ((N2 w \ C).card : ℝ) + ((N2 w ∩ C).card : ℝ) := by
        intro w
        have hnat := Finset.card_sdiff_add_card_inter (N2 w) C
        exact_mod_cast hnat.symm
      simp_rw [hper, Finset.sum_add_distrib]
      congr 1; exact_mod_cast hn2_sum.symm
    have hcancel : (∑ w ∈ C, (((N2 w).card : ℝ) - (d : ℝ))) + (tNew3C : ℝ) =
        (∑ w ∈ C, (((N2 w \ C).card : ℝ))) - 2 * (eC : ℝ) - (d : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsplit_N2, htEq]
      have hCcard : (C.card : ℝ) = (d : ℝ) := by exact_mod_cast hreg v0
      rw [hCcard]; ring
    exact ⟨htEq, htLb, hcancel⟩
  · intro r d hr hd
    have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdR : 3 * (r : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd
    have hfloor : (((2 * r) / 3 : ℕ) : ℝ) ≤ (2 * (r : ℝ)) / 3 := by
      have hnat : 3 * ((2 * r) / 3) ≤ 2 * r := Nat.mul_div_le (2 * r) 3
      have hR : 3 * (((2 * r) / 3 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hnat
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · push_cast; nlinarith

/-- **Section B3 (`V83` — Exact `ℚ` Row Cauchy–Schwarz Tactic-Wall Separation):**
    1. On `C_{3d+1}^{1..d}` (`∀ d ≥ 2`), asymmetric `RowCS_3` stays STRICTLY below `1`
       (`(2d + 1 + 3d(d+1)/(2(2d+1))) / (3d + 1) < 1`, exact `34/35` at `d = 2`),
       whereas symmetric-union `RowCS_4` achieves EXACT `1` for EVERY `d ≥ 1`!
    2. Universal 2-graph Row-CS wall for fixed-weight `M_4(a, b)` (`s = a + b ≥ 0`) on
       `{C_4[C_4], C_7^{1,2}[C_4^1]}`: for EVERY `s ≥ 0`,
       `min(rowCS4_C4C4 s, rowCS4_C7C4 s) < 1` (unique equality at `s = 3/2` vs `s = 5/4`!). -/
theorem rowCS_wall_separation_C3d1 :
    -- (1) Single-graph wall `RowCS_3(C_{3d+1}^{1..d}) < 1` (`∀ d ≥ 2`) vs `RowCS_4 = 1` (`∀ d ≥ 1`)
    (∀ d : ℕ, 1 ≤ d →
      let sum1 : ℝ := ∑ k ∈ Finset.range d, ((d - k : ℕ) : ℝ)
      let sum2 : ℝ := ∑ k ∈ Finset.range d, (((d - k : ℕ) : ℝ) ^ 2)
      let sym1 : ℝ := ∑ k ∈ Finset.range d, (((d - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ))
      let sym2 : ℝ := ∑ k ∈ Finset.range d, ((((d - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ 2)
      (2 * (d : ℝ) + 1 + sym1 ^ 2 / sym2) / (3 * (d : ℝ) + 1) = 1 ∧
      (2 ≤ d → (2 * (d : ℝ) + 1 + sum1 ^ 2 / sum2) / (3 * (d : ℝ) + 1) < 1)) ∧
    -- (2) Universal 2-graph wall for fixed-weight `M_4(a, b)` on `{C_4[C_4], C_7^{1,2}[C_4^1]}`
    (∀ s : ℝ, 0 ≤ s →
      let r1 : ℝ := (11 + ((2 + 4 * s) + 4 * 8) ^ 2 / ((2 + 4 * s) ^ 2 + 4 * 8 ^ 2)) / 16
      let r2 : ℝ := (19 + ((2 + 8 * s) + 8 * 12) ^ 2 / ((2 + 8 * s) ^ 2 + 8 * 12 ^ 2)) / 28
      r1 ≤ 1 ∧ r2 ≤ 1 ∧ (r1 < 1 ∨ r2 < 1)) := by
  constructor
  · intro d hd sum1 sum2 sym1 sym2
    have hsum1 : sum1 = (d : ℝ) * ((d : ℝ) + 1) / 2 := by
      dsimp only [sum1]
      clear sum1 sum2 sym1 sym2 hd
      induction d with
      | zero => simp
      | succ d ih =>
          rw [Finset.sum_range_succ']
          have hshift : ∀ k ∈ Finset.range d, ((d + 1 - (k + 1) : ℕ) : ℝ) = ((d - k : ℕ) : ℝ) :=
            fun k _ => by congr 1; omega
          rw [Finset.sum_congr rfl hshift, ih]
          simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]; ring
    have hsum2 : sum2 = (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 := by
      dsimp only [sum2]
      clear hsum1 sum1 sum2 sym1 sym2 hd
      induction d with
      | zero => simp
      | succ d ih =>
          rw [Finset.sum_range_succ']
          have hshift : ∀ k ∈ Finset.range d, (((d + 1 - (k + 1) : ℕ) : ℝ) ^ 2) = (((d - k : ℕ) : ℝ) ^ 2) :=
            fun k _ => by congr 2; omega
          rw [Finset.sum_congr rfl hshift, ih]
          simp only [Nat.sub_zero, Nat.cast_add, Nat.cast_one]; ring
    have hsym_pt : ∀ k ∈ Finset.range d, ((d - k : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      intro k hk
      have hkd : k ≤ d := le_of_lt (Finset.mem_range.mp hk)
      rw [Nat.cast_sub hkd, Nat.cast_add, Nat.cast_one]; ring
    have hsym1 : sym1 = (d : ℝ) * ((d : ℝ) + 1) := by
      dsimp only [sym1]; rw [Finset.sum_congr rfl hsym_pt, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsym2 : sym2 = (d : ℝ) * ((d : ℝ) + 1) ^ 2 := by
      dsimp only [sym2]
      rw [Finset.sum_congr rfl (fun k hk => by rw [hsym_pt k hk]), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    constructor
    · rw [hsym1, hsym2]; field_simp; ring
    · intro hd2
      have hd2R : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      rw [hsum1, hsum2]
      have hdenom_pos : (0 : ℝ) < (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6 := by positivity
      have h3d_pos : (0 : ℝ) < 3 * (d : ℝ) + 1 := by positivity
      rw [div_lt_one h3d_pos]
      have hfrac : ((d : ℝ) * ((d : ℝ) + 1) / 2) ^ 2 /
          ((d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) / 6) =
          3 * (d : ℝ) * ((d : ℝ) + 1) / (2 * (2 * (d : ℝ) + 1)) := by
        field_simp; ring
      rw [hfrac]
      have h2d_pos : (0 : ℝ) < 2 * (2 * (d : ℝ) + 1) := by positivity
      have hlt : 3 * (d : ℝ) * ((d : ℝ) + 1) / (2 * (2 * (d : ℝ) + 1)) < (d : ℝ) := by
        rw [div_lt_iff₀ h2d_pos]; nlinarith
      linarith
  · intro s hs r1 r2
    have hd1 : (0 : ℝ) < (2 + 4 * s) ^ 2 + 4 * 8 ^ 2 := by positivity
    have hd2 : (0 : ℝ) < (2 + 8 * s) ^ 2 + 8 * 12 ^ 2 := by positivity
    have hr1_le : r1 ≤ 1 := by
      dsimp only [r1]
      have hcs : ((2 + 4 * s) + 4 * 8) ^ 2 ≤ 5 * ((2 + 4 * s) ^ 2 + 4 * 8 ^ 2) := by
        nlinarith [sq_nonneg (4 * s - 6)]
      have hdiv : ((2 + 4 * s) + 4 * 8) ^ 2 / ((2 + 4 * s) ^ 2 + 4 * 8 ^ 2) ≤ 5 :=
        (div_le_iff₀ hd1).mpr (by linarith)
      linarith
    have hr2_le : r2 ≤ 1 := by
      dsimp only [r2]
      have hcs : ((2 + 8 * s) + 8 * 12) ^ 2 ≤ 9 * ((2 + 8 * s) ^ 2 + 8 * 12 ^ 2) := by
        nlinarith [sq_nonneg (8 * s - 10)]
      have hdiv : ((2 + 8 * s) + 8 * 12) ^ 2 / ((2 + 8 * s) ^ 2 + 8 * 12 ^ 2) ≤ 9 :=
        (div_le_iff₀ hd2).mpr (by linarith)
      linarith
    refine ⟨hr1_le, hr2_le, ?_⟩
    by_cases hs1 : s = 3 / 2
    · right; subst hs1; dsimp only [r2]; norm_num
    · left; dsimp only [r1]
      have hne : 4 * s - 6 ≠ 0 := fun h => hs1 (by linarith)
      have hsq : 0 < (4 * s - 6) ^ 2 := sq_pos_of_ne_zero hne
      have hcs : ((2 + 4 * s) + 4 * 8) ^ 2 < 5 * ((2 + 4 * s) ^ 2 + 4 * 8 ^ 2) := by nlinarith
      have hdiv : ((2 + 4 * s) + 4 * 8) ^ 2 / ((2 + 4 * s) ^ 2 + 4 * 8 ^ 2) < 5 :=
        (div_lt_iff₀ hd1).mpr (by linarith)
      linarith

end DATG.Capstone

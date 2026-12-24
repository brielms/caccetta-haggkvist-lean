/-
  LeanCH/DATG/AllQTower.lean
  §5.12: All-q DATG homological tower, distance strata, balanced middle-gap CH(q) bounds, all-q coupling cone, and median backward-span laws.
  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.GapComplex

open scoped BigOperators
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.12. All-`q` DATG Homological Tower, Balanced Middle-Gap `CH(q)` Bounds,
           All-`q` Coupling Cone, Median Backward-Span Law, Two-Sided
           Arc-Ordering Kernel Filtration, & Binary-Integrality Goal Repairs
    ========================================================================== -/

/-! ### Package A — Distance Strata, Abstract 4-Partite Relation Complex,
          Carbon's All-`q` Tower (`U1`), Bilateral Equalizer Tower (`A1`),
          & Shrunk-`N_2` Complex (`T3`) -/

/-- Walk concatenation on `OrientedDigraph n`. -/
lemma OrientedDigraph.hasWalk_trans {n : ℕ} (D : OrientedDigraph n) :
    ∀ {k₁ k₂ : ℕ} {u v w : Fin n},
      D.hasWalk k₁ u v → D.hasWalk k₂ v w → D.hasWalk (k₁ + k₂) u w
  | 0, _, _, _, _, h1, h2 => by simpa [hasWalk] using (h1 ▸ h2)
  | k₁ + 1, k₂, u, v, w, ⟨z, huz, hzv⟩, h2 => by
      rw [Nat.succ_add]
      exact ⟨z, huz, D.hasWalk_trans hzv h2⟩

/-- Walk reversal on `OrientedDigraph n`: a `k`-walk in `D.rev` is a reverse `k`-walk in `D`. -/
lemma OrientedDigraph.rev_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ {k : ℕ} {u v : Fin n}, D.rev.hasWalk k u v → D.hasWalk k v u
  | 0, _, _, h => h.symm
  | k + 1, u, v, ⟨z, huz, hzv⟩ => by
      have h1 : D.hasWalk 1 z u := ⟨u, huz, rfl⟩
      have hk : D.hasWalk k v z := D.rev_hasWalk_iff hzv
      simpa [Nat.add_comm] using D.hasWalk_trans hk h1

lemma OrientedDigraph.rev_not_hasDirectedCycleLe {n q : ℕ} {D : OrientedDigraph n}
    (hno : ¬D.hasDirectedCycleLe q) : ¬D.rev.hasDirectedCycleLe q :=
  fun ⟨k, h1, h2, v, hv⟩ => hno ⟨k, h1, h2, v, D.rev_hasWalk_iff hv⟩

lemma not_hasDirectedTriangle_of_not_hasDirectedCycleLe3 {n : ℕ} {D : OrientedDigraph n}
    (hno : ¬D.hasDirectedCycleLe 3) : ¬D.hasDirectedTriangle :=
  fun ⟨u, v, w, huv, hvw, hwu⟩ => hno ⟨3, by omega, by omega, u, v, huv, w, hvw, u, hwu, rfl⟩

/-- Boolean reachability in exactly `k` steps (computable by iterated Boolean matrix product). -/
def OrientedDigraph.hasWalkBool {n : ℕ} (D : OrientedDigraph n) : ℕ → Fin n → Fin n → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v => (List.finRange n).any fun w => D.adj u w && D.hasWalkBool k w v

/-- Exact shortest-path distance stratum `D_r`: walk of length `r`, no walk of length `< r`. -/
def OrientedDigraph.distStratum {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (u v : Fin n) : Bool :=
  D.hasWalkBool r u v && !(List.range r).any (fun m => D.hasWalkBool m u v)

/-- Cumulative forward ball `B_r`: walk of length in `[1, r]`. -/
def OrientedDigraph.cumBall {n : ℕ} (D : OrientedDigraph n) (r : ℕ) (u v : Fin n) : Bool :=
  (List.range r).any fun m => D.hasWalkBool (m + 1) u v

/-- Far-gap relation `G_{≥ q}`: gaps not lying in any stratum `D_2, …, D_{q-1}`. -/
def OrientedDigraph.farGap {n : ℕ} (D : OrientedDigraph n) (q : ℕ) (u v : Fin n) : Bool :=
  D.isGap u v && !(List.range (q - 2)).any (fun m => D.distStratum (m + 2) u v)

/-- Strict second-out-neighbor gap relation `N_2`: gap pairs with a directed 2-walk. -/
def OrientedDigraph.twoStepGap {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) : Bool :=
  D.isGap u v && D.hasWalkBool 2 u v

lemma OrientedDigraph.hasWalkBool_eq_true_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (k : ℕ) (u v : Fin n), D.hasWalkBool k u v = true ↔ D.hasWalk k u v
  | 0, u, v => by simp [hasWalkBool, hasWalk]
  | k + 1, u, v => by
      simp only [hasWalkBool, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true, D.hasWalkBool_eq_true_iff k, hasWalk]

lemma OrientedDigraph.distStratum_eq_true_iff {n : ℕ} (D : OrientedDigraph n)
    (r : ℕ) (u v : Fin n) :
    D.distStratum r u v = true ↔ D.hasWalk r u v ∧ ∀ m < r, ¬D.hasWalk m u v := by
  simp only [distStratum, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false,
    List.mem_range, D.hasWalkBool_eq_true_iff]

lemma OrientedDigraph.distStratum_zero_eq {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) :
    D.distStratum 0 u v = decide (u = v) := by
  simp [distStratum, hasWalkBool]

lemma OrientedDigraph.distStratum_one_eq_adj {n : ℕ} (D : OrientedDigraph n) (u v : Fin n) :
    D.distStratum 1 u v = D.adj u v := by
  apply Bool.eq_iff_iff.mpr
  rw [D.distStratum_eq_true_iff]
  constructor
  · rintro ⟨⟨w, huw, hwv⟩, _⟩; exact hwv ▸ huw
  · intro huv
    refine ⟨⟨v, huv, rfl⟩, fun m hm h => ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0; change u = v at h; subst h
    rw [D.irrefl] at huv; exact Bool.false_ne_true huv

lemma OrientedDigraph.cumBall_eq_true_iff {n : ℕ} (D : OrientedDigraph n)
    (r : ℕ) (u v : Fin n) :
    D.cumBall r u v = true ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ r ∧ D.hasWalk m u v := by
  simp only [cumBall, List.any_eq_true, List.mem_range, D.hasWalkBool_eq_true_iff]
  constructor
  · rintro ⟨m, hm, hw⟩; exact ⟨m + 1, by omega, by omega, hw⟩
  · rintro ⟨m, hm1, hmr, hw⟩; exact ⟨m - 1, by omega, by rwa [show m - 1 + 1 = m by omega]⟩

/-- Pairwise disjointness of distance strata and gap inclusion under `¬D.hasDirectedCycleLe q`. -/
lemma distStratum_disjoint_of_noCycleLe {n q : ℕ} (_hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) :
    (∀ r : ℕ, 2 ≤ r → r < q → ∀ u v : Fin n, D.distStratum r u v = true → D.isGap u v = true) ∧
    (∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → ∀ u v : Fin n,
      D.distStratum r₁ u v = true → D.distStratum r₂ u v = false) := by
  refine ⟨fun r hr2 hrq u v h => ?_, fun r₁ r₂ hne u v h1 => ?_⟩
  · obtain ⟨hwalk, hmin⟩ := (D.distStratum_eq_true_iff r u v).mp h
    rw [D.isGap_eq_true_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro huv; subst huv; exact hmin 0 (by omega) rfl
    · cases hadj : D.adj u v
      · rfl
      · exact absurd ⟨v, hadj, rfl⟩ (hmin 1 (by omega))
    · cases hadj : D.adj v u
      · rfl
      · exact absurd ⟨r + 1, by omega, by omega, u, by
          exact D.hasWalk_trans hwalk (show D.hasWalk 1 v u from ⟨u, hadj, rfl⟩)⟩ hno
  · rw [Bool.eq_false_iff]; intro h2
    obtain ⟨hw1, hmin1⟩ := (D.distStratum_eq_true_iff r₁ u v).mp h1
    obtain ⟨hw2, hmin2⟩ := (D.distStratum_eq_true_iff r₂ u v).mp h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hmin2 r₁ hlt hw1
    · exact hmin1 r₂ hgt hw2

lemma distStratum_eq_true_of_no_short_walk {n : ℕ} {D : OrientedDigraph n} {r : ℕ} {u v : Fin n}
    (hw : D.hasWalk r u v) (hmin : ∀ m < r, ¬D.hasWalk m u v) :
    D.distStratum r u v = true :=
  (D.distStratum_eq_true_iff r u v).mpr ⟨hw, hmin⟩

lemma exists_distStratum_of_hasWalk {n : ℕ} {D : OrientedDigraph n} {L : ℕ} {u v : Fin n}
    (hw : D.hasWalk L u v) (huv : u ≠ v) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ L ∧ D.distStratum r u v = true := by
  classical
  have hex : ∃ m : ℕ, D.hasWalk m u v := ⟨L, hw⟩
  let r := Nat.find hex
  have hr : D.hasWalk r u v := Nat.find_spec hex
  have hr_le : r ≤ L := Nat.find_min' hex hw
  have hr_pos : 1 ≤ r := by
    by_contra h0; push Not at h0
    have hz : r = 0 := by omega
    rw [hz] at hr; exact huv hr
  exact ⟨r, hr_pos, hr_le,
    (D.distStratum_eq_true_iff r u v).mpr ⟨hr, fun m hm => Nat.find_min hex hm⟩⟩

lemma gap_indicator_eq_strata_add_farGap {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) (u v : Fin n) :
    (if D.isGap u v = true then (1 : ℝ) else 0) =
      (∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r u v = true then (1 : ℝ) else 0) +
      (if D.farGap q u v = true then (1 : ℝ) else 0) := by
  obtain ⟨hgap, hdisj⟩ := distStratum_disjoint_of_noCycleLe hq D hno
  by_cases hg : D.isGap u v = true
  · by_cases hex : ∃ r ∈ Finset.Icc 2 (q - 1), D.distStratum r u v = true
    · obtain ⟨r₀, hr₀, hstr₀⟩ := hex
      have hfar : D.farGap q u v = false := by
        simp only [OrientedDigraph.farGap, hg, Bool.true_and, Bool.not_eq_false',
          List.any_eq_true, List.mem_range]
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr₀
        exact ⟨r₀ - 2, by omega, by rwa [show r₀ - 2 + 2 = r₀ by omega]⟩
      have hsum : (∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r u v = true then (1 : ℝ) else 0) = 1 := by
        rw [Finset.sum_eq_single r₀]
        · simp [hstr₀]
        · intro r _ hne; simp [hdisj r₀ r hne.symm u v hstr₀]
        · intro h; exact absurd hr₀ h
      simp [hg, hfar, hsum]
    · push Not at hex
      have hfar : D.farGap q u v = true := by
        simp only [OrientedDigraph.farGap, hg, Bool.true_and, Bool.not_eq_true',
          List.any_eq_false, List.mem_range]
        intro m hm
        exact hex (m + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hsum : (∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r u v = true then (1 : ℝ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by simp [hex r hr]
      simp [hg, hfar, hsum]
  · have hgf : D.isGap u v = false := Bool.eq_false_iff.mpr hg
    have hfar : D.farGap q u v = false := by simp [OrientedDigraph.farGap, hgf]
    have hsum : (∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r u v = true then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun r hr => by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
        have hf : D.distStratum r u v = false := by
          rw [Bool.eq_false_iff]; intro ht; exact hg (hgap r h1 (by omega) u v ht)
        simp [hf]
    simp [hgf, hfar, hsum]

/-- Abstract 4-cycle diagonal inclusion axiom for a 6-tuple of Boolean relations. -/
def FourCycleDiagIncl {n : ℕ} (RU RX RV RW GLr GRr : Fin n → Fin n → Bool) : Prop :=
  ∀ r i j s : Fin n, RU r i = true → RX i j = true →
    RV j s = true → RW s r = true →
    GLr r j = true ∧ GRr i s = true

/-- Abstract left relation-projected block map `X ↦ π_{GLr}(U X)`. -/
def relLeftMap {n : ℕ} (RU RX GLr : Fin n → Fin n → Bool) (a b c : Fin n → ℕ)
    {𝔽 : Type*} [CommSemiring 𝔽] (U : BlockMat RU c a 𝔽) :
    BlockMat RX a b 𝔽 →ₗ[𝔽] BlockMat GLr c b 𝔽 where
  toFun X p := ∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet X i p.1.2
  map_add' X₁ X₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [blockMatGet_add, Matrix.mul_add]
  map_smul' k X := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.mul_smul, Finset.smul_sum,
      RingHom.id_apply]

/-- Abstract right relation-projected block map `X ↦ π_{GRr}(X V)`. -/
def relRightMap {n : ℕ} (RX RV GRr : Fin n → Fin n → Bool) (a b d : Fin n → ℕ)
    {𝔽 : Type*} [CommSemiring 𝔽] (V : BlockMat RV b d 𝔽) :
    BlockMat RX a b 𝔽 →ₗ[𝔽] BlockMat GRr a d 𝔽 where
  toFun X p := ∑ j : Fin n, blockMatGet X p.1.1 j * blockMatGet V j p.1.2
  map_add' X₁ X₂ := by
    funext p; rw [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [blockMatGet_add, Matrix.add_mul]
  map_smul' k X := by
    funext p; simp only [Pi.smul_apply, blockMatGet_smul, Matrix.smul_mul, Finset.smul_sum,
      RingHom.id_apply]

/-- Abstract stacked 4-vector map `K₁(X) = (π_{GLr}(U X), π_{GRr}(X V))`. -/
def relStackedMap {n : ℕ} (RU RX RV GLr GRr : Fin n → Fin n → Bool) (a b c d : Fin n → ℕ)
    {𝔽 : Type*} [CommSemiring 𝔽] (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    BlockMat RX a b 𝔽 →ₗ[𝔽] BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽 :=
  (relLeftMap RU RX GLr a b c U).prod (relRightMap RX RV GRr a b d V)

/-- Abstract coboundary `d₀(X) = (π_{GLr}(U X), -π_{GRr}(X V))`. -/
def relComplexD0 {n : ℕ} (RU RX RV GLr GRr : Fin n → Fin n → Bool) (a b c d : Fin n → ℕ)
    {𝔽 : Type*} [CommRing 𝔽] (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    BlockMat RX a b 𝔽 →ₗ[𝔽] BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽 :=
  (relLeftMap RU RX GLr a b c U).prod (-relRightMap RX RV GRr a b d V)

/-- Abstract coboundary `d₁(Z₁, Z₂) = π_{RWᵀ}(Z₁ V + U Z₂)`. -/
def relComplexD1 {n : ℕ} (RU RV RW GLr GRr : Fin n → Fin n → Bool) (a b c d : Fin n → ℕ)
    {𝔽 : Type*} [CommRing 𝔽] (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽 →ₗ[𝔽] BlockMat (fun x y => RW y x) c d 𝔽 :=
  (relRightMap GLr RV (fun x y => RW y x) c b d V).coprod
    (relLeftMap RU GRr (fun x y => RW y x) a d c U)

/-- First cohomology `H¹ = ker(d₁) / im(d₀)` of the abstract 4-partite relation complex. -/
abbrev relComplexH1 {n : ℕ} (RU RX RV RW GLr GRr : Fin n → Fin n → Bool) (a b c d : Fin n → ℕ)
    {𝔽 : Type*} [CommRing 𝔽] (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :=
  LinearMap.ker (relComplexD1 RU RV RW GLr GRr a b c d U V) ⧸
    (LinearMap.range (relComplexD0 RU RX RV GLr GRr a b c d U V)).comap
      (LinearMap.ker (relComplexD1 RU RV RW GLr GRr a b c d U V)).subtype

/-- Abstract 4-partite double factorization under `FourCycleDiagIncl`. -/
theorem rel_sandwich_double_factorization {n : ℕ}
    (RU RX RV RW GLr GRr : Fin n → Fin n → Bool)
    (hIncl : FourCycleDiagIncl RU RX RV RW GLr GRr)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommSemiring 𝔽]
    (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    (relRightMap GLr RV (fun x y => RW y x) c b d V).comp (relLeftMap RU RX GLr a b c U) =
      (relLeftMap RU GRr (fun x y => RW y x) a d c U).comp (relRightMap RX RV GRr a b d V) := by
  refine LinearMap.ext fun X => funext fun p => ?_
  rcases p with ⟨⟨r, s⟩, hsr⟩
  change (∑ j : Fin n, blockMatGet (relLeftMap RU RX GLr a b c U X) r j * blockMatGet V j s) =
    (∑ i : Fin n, blockMatGet U r i * blockMatGet (relRightMap RX RV GRr a b d V X) i s)
  have hL : ∑ j : Fin n, blockMatGet (relLeftMap RU RX GLr a b c U X) r j * blockMatGet V j s =
      ∑ j : Fin n, ∑ i : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hg : GLr r j = true
    · have hget : blockMatGet (relLeftMap RU RX GLr a b c U X) r j =
          ∑ i : Fin n, blockMatGet U r i * blockMatGet X i j := by
        simp only [blockMatGet, hg, ↓reduceDIte]; rfl
      rw [hget, Matrix.sum_mul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hg), Matrix.zero_mul]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hri : RU r i = true
      · by_cases hij : RX i j = true
        · by_cases hjs : RV j s = true
          · exact absurd (hIncl r i j s hri hij hjs hsr).1 hg
          · rw [blockMatGet_eq_zero V (Bool.eq_false_iff.mpr hjs), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero X (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  have hR : ∑ i : Fin n, blockMatGet U r i * blockMatGet (relRightMap RX RV GRr a b d V X) i s =
      ∑ i : Fin n, ∑ j : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmul : blockMatGet U r i * (∑ j : Fin n, blockMatGet X i j * blockMatGet V j s) =
        ∑ j : Fin n, blockMatGet U r i * blockMatGet X i j * blockMatGet V j s := by
      rw [Matrix.mul_sum]; exact Finset.sum_congr rfl fun j _ => (Matrix.mul_assoc _ _ _).symm
    by_cases hg : GRr i s = true
    · have hget : blockMatGet (relRightMap RX RV GRr a b d V X) i s =
          ∑ j : Fin n, blockMatGet X i j * blockMatGet V j s := by
        simp only [blockMatGet, hg, ↓reduceDIte]; rfl
      rw [hget, hmul]
    · rw [blockMatGet_eq_zero _ (Bool.eq_false_iff.mpr hg), Matrix.mul_zero]
      symm; refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hri : RU r i = true
      · by_cases hij : RX i j = true
        · by_cases hjs : RV j s = true
          · exact absurd (hIncl r i j s hri hij hjs hsr).2 hg
          · rw [blockMatGet_eq_zero V (Bool.eq_false_iff.mpr hjs), Matrix.mul_zero]
        · rw [blockMatGet_eq_zero X (Bool.eq_false_iff.mpr hij), Matrix.mul_zero, Matrix.zero_mul]
      · rw [blockMatGet_eq_zero U (Bool.eq_false_iff.mpr hri), Matrix.zero_mul, Matrix.zero_mul]
  rw [hL, hR, Finset.sum_comm]

theorem relComplex_d1_comp_d0 {n : ℕ}
    (RU RX RV RW GLr GRr : Fin n → Fin n → Bool)
    (hIncl : FourCycleDiagIncl RU RX RV RW GLr GRr)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [CommRing 𝔽]
    (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    (relComplexD1 RU RV RW GLr GRr a b c d U V).comp (relComplexD0 RU RX RV GLr GRr a b c d U V) = 0 := by
  refine LinearMap.ext fun X => ?_
  have hfac := LinearMap.congr_fun (rel_sandwich_double_factorization RU RX RV RW GLr GRr hIncl a b c d U V) X
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hfac ⊢
  change relRightMap GLr RV (fun x y => RW y x) c b d V (relLeftMap RU RX GLr a b c U X) +
      relLeftMap RU GRr (fun x y => RW y x) a d c U (-relRightMap RX RV GRr a b d V X) = 0
  rw [map_neg, hfac, add_neg_cancel]

private lemma blockPairEquiv_apply {n : ℕ} (R : Fin n → Fin n → Bool) (r c : Fin n → ℕ)
    {𝔽 : Type*} [Field 𝔽] (Z : BlockMat R r c 𝔽) (W : BlockMat (fun x y => R y x) c r 𝔽) :
    blockPairEquiv R r c 𝔽 Z W =
      ∑ i : Fin n, ∑ j : Fin n, (blockMatGet Z i j * blockMatGet W j i).trace := by
  change ∑ q : { e : Fin n × Fin n // R e.1 e.2 = true },
      (Z q * W ⟨(q.1.2, q.1.1), q.2⟩).trace = _
  trans ∑ q : { e : Fin n × Fin n // R e.1 e.2 = true },
      (blockMatGet Z q.1.1 q.1.2 * blockMatGet W q.1.2 q.1.1).trace
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq : R q.1.1 q.1.2 = true := q.2
    simp only [blockMatGet, hq, ↓reduceDIte]
  rw [sum_subtype_prod_eq R fun i j => (blockMatGet Z i j * blockMatGet W j i).trace]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j = true
  · rw [ite_eq_left h]
  · rw [ite_eq_right h, blockMatGet_eq_zero Z (Bool.eq_false_iff.mpr h),
      Matrix.zero_mul, Matrix.trace_zero]

private lemma relTrace_rightMap {n : ℕ} (RV RW GLr : Fin n → Fin n → Bool)
    (b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (V : BlockMat RV b d 𝔽)
    (Z₁ : BlockMat GLr c b 𝔽) (W : BlockMat RW d c 𝔽) :
    blockPairEquiv (fun x y => RW y x) c d 𝔽
        (relRightMap GLr RV (fun x y => RW y x) c b d V Z₁) W =
      blockPairEquiv GLr c b 𝔽 Z₁ (relLeftMap RV RW (fun x y => GLr y x) d c b V W) := by
  have hL : blockPairEquiv (fun x y => RW y x) c d 𝔽
        (relRightMap GLr RV (fun x y => RW y x) c b d V Z₁) W =
      ∑ r : Fin n, ∑ s : Fin n, ∑ j : Fin n,
        (blockMatGet Z₁ r j * blockMatGet V j s * blockMatGet W s r).trace := by
    change ∑ p : { e : Fin n × Fin n // RW e.2 e.1 = true },
        ((relRightMap GLr RV (fun x y => RW y x) c b d V Z₁ p) * W ⟨(p.1.2, p.1.1), p.2⟩).trace = _
    trans ∑ p : { e : Fin n × Fin n // (fun r s => RW s r) e.1 e.2 = true },
        ((∑ j : Fin n, blockMatGet Z₁ p.1.1 j * blockMatGet V j p.1.2) *
          blockMatGet W p.1.2 p.1.1).trace
    · exact Finset.sum_congr rfl fun p _ => by
        have hp : RW p.1.2 p.1.1 = true := p.2
        simp only [blockMatGet, hp, ↓reduceDIte]; rfl
    rw [sum_subtype_prod_eq (fun r s => RW s r)
      (fun r s => ((∑ j : Fin n, blockMatGet Z₁ r j * blockMatGet V j s) *
        blockMatGet W s r).trace)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : RW s r = true
    · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
    · rw [ite_eq_right h, blockMatGet_eq_zero W (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
  have hR : ∑ r : Fin n, ∑ j : Fin n,
        (blockMatGet Z₁ r j * blockMatGet (relLeftMap RV RW (fun x y => GLr y x) d c b V W) j r).trace =
      ∑ r : Fin n, ∑ j : Fin n, ∑ s : Fin n,
        (blockMatGet Z₁ r j * blockMatGet V j s * blockMatGet W s r).trace := by
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : GLr r j = true
    · have hg : blockMatGet (relLeftMap RV RW (fun x y => GLr y x) d c b V W) j r =
          ∑ s : Fin n, blockMatGet V j s * blockMatGet W s r := by
        simp only [blockMatGet, h, ↓reduceDIte]; rfl
      rw [hg, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
    · rw [blockMatGet_eq_zero Z₁ (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
  rw [hL, blockPairEquiv_apply, hR]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma relTrace_leftMap {n : ℕ} (RU RW GRr : Fin n → Fin n → Bool)
    (a c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽] (U : BlockMat RU c a 𝔽)
    (Z₂ : BlockMat GRr a d 𝔽) (W : BlockMat RW d c 𝔽) :
    blockPairEquiv (fun x y => RW y x) c d 𝔽
        (relLeftMap RU GRr (fun x y => RW y x) a d c U Z₂) W =
      blockPairEquiv GRr a d 𝔽 Z₂ (relRightMap RW RU (fun x y => GRr y x) d c a U W) := by
  have hL : blockPairEquiv (fun x y => RW y x) c d 𝔽
        (relLeftMap RU GRr (fun x y => RW y x) a d c U Z₂) W =
      ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
        (blockMatGet U r i * blockMatGet Z₂ i s * blockMatGet W s r).trace := by
    change ∑ p : { e : Fin n × Fin n // RW e.2 e.1 = true },
        ((relLeftMap RU GRr (fun x y => RW y x) a d c U Z₂ p) * W ⟨(p.1.2, p.1.1), p.2⟩).trace = _
    trans ∑ p : { e : Fin n × Fin n // (fun r s => RW s r) e.1 e.2 = true },
        ((∑ i : Fin n, blockMatGet U p.1.1 i * blockMatGet Z₂ i p.1.2) *
          blockMatGet W p.1.2 p.1.1).trace
    · exact Finset.sum_congr rfl fun p _ => by
        have hp : RW p.1.2 p.1.1 = true := p.2
        simp only [blockMatGet, hp, ↓reduceDIte]; rfl
    rw [sum_subtype_prod_eq (fun r s => RW s r)
      (fun r s => ((∑ i : Fin n, blockMatGet U r i * blockMatGet Z₂ i s) *
        blockMatGet W s r).trace)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : RW s r = true
    · rw [ite_eq_left h, Matrix.sum_mul, Matrix.trace_sum]
    · rw [ite_eq_right h, blockMatGet_eq_zero W (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.mul_zero, Matrix.trace_zero, Finset.sum_const_zero]
  have hR : ∑ i : Fin n, ∑ s : Fin n,
        (blockMatGet Z₂ i s * blockMatGet (relRightMap RW RU (fun x y => GRr y x) d c a U W) s i).trace =
      ∑ i : Fin n, ∑ s : Fin n, ∑ r : Fin n,
        (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases h : GRr i s = true
    · have hg : blockMatGet (relRightMap RW RU (fun x y => GRr y x) d c a U W) s i =
          ∑ r : Fin n, blockMatGet W s r * blockMatGet U r i := by
        simp only [blockMatGet, h, ↓reduceDIte]; rfl
      rw [hg, Matrix.mul_sum, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.mul_assoc]
    · rw [blockMatGet_eq_zero Z₂ (Bool.eq_false_iff.mpr h)]
      simp only [Matrix.zero_mul, Matrix.trace_zero, Finset.sum_const_zero]
  rw [hL, blockPairEquiv_apply, hR]
  calc ∑ r : Fin n, ∑ s : Fin n, ∑ i : Fin n,
          (blockMatGet U r i * blockMatGet Z₂ i s * blockMatGet W s r).trace
      = ∑ r : Fin n, ∑ i : Fin n, ∑ s : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
            rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    _ = ∑ i : Fin n, ∑ r : Fin n, ∑ s : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace := Finset.sum_comm
    _ = ∑ i : Fin n, ∑ s : Fin n, ∑ r : Fin n,
          (blockMatGet Z₂ i s * blockMatGet W s r * blockMatGet U r i).trace :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- **`four_partite_relation_complex_exact_cohomology`:**
    Exact generalization of `four_vector_gap_complex_exact_cohomology` to arbitrary six Boolean
    relations obeying `FourCycleDiagIncl`, over every field `𝔽` and without assuming symmetry
    of `GLr` or `GRr`. -/
theorem four_partite_relation_complex_exact_cohomology {n : ℕ}
    (RU RX RV RW GLr GRr : Fin n → Fin n → Bool)
    (hIncl : FourCycleDiagIncl RU RX RV RW GLr GRr)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat RU c a 𝔽) (V : BlockMat RV b d 𝔽) :
    let mAB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if RX i j = true then a i * b j else 0
    let mDC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if RW i j = true then d i * c j else 0
    let gCB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if GLr i j = true then c i * b j else 0
    let gAD : ℕ := ∑ i : Fin n, ∑ j : Fin n, if GRr i j = true then a i * d j else 0
    let K1 := relStackedMap RU RX RV GLr GRr a b c d U V
    let K2 := relStackedMap RV RW RU (fun x y => GLr y x) (fun x y => GRr y x) d c b a V U
    let dimH1 : ℕ := Module.finrank 𝔽 (relComplexH1 RU RX RV RW GLr GRr a b c d U V)
    dimH1 = Module.finrank 𝔽 (LinearMap.ker (relComplexD1 RU RV RW GLr GRr a b c d U V)) -
              Module.finrank 𝔽 (LinearMap.range (relComplexD0 RU RX RV GLr GRr a b c d U V)) ∧
    Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1 =
      gCB + gAD ∧
    Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gCB + gAD =
      mAB + mDC + dimH1 := by
  intro mAB mDC gCB gAD K1 K2 dimH1
  let d0 := relComplexD0 RU RX RV GLr GRr a b c d U V
  let d1 := relComplexD1 RU RV RW GLr GRr a b c d U V
  have hsub : LinearMap.range d0 ≤ LinearMap.ker d1 := by
    rintro _ ⟨X, rfl⟩
    change (d1.comp d0) X = 0
    rw [relComplex_d1_comp_d0 RU RX RV RW GLr GRr hIncl a b c d U V]; rfl
  have hmap_eq : ((LinearMap.range d0).comap (LinearMap.ker d1).subtype).map
      (LinearMap.ker d1).subtype = LinearMap.range d0 := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr hsub
  have hcomap_dim : Module.finrank 𝔽 ((LinearMap.range d0).comap (LinearMap.ker d1).subtype) =
      Module.finrank 𝔽 (LinearMap.range d0) := by
    rw [← Submodule.finrank_map_subtype_eq (LinearMap.ker d1)
      ((LinearMap.range d0).comap (LinearMap.ker d1).subtype), hmap_eq]
  have hquot : dimH1 + Module.finrank 𝔽 (LinearMap.range d0) =
      Module.finrank 𝔽 (LinearMap.ker d1) := by
    have h := Submodule.finrank_quotient_add_finrank
      ((LinearMap.range d0).comap (LinearMap.ker d1).subtype)
    rwa [hcomap_dim] at h
  have hr0 : Module.finrank 𝔽 (LinearMap.range d0) = Module.finrank 𝔽 (LinearMap.range K1) := by
    let σ : (BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽) ≃ₗ[𝔽]
        (BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽) :=
      (LinearEquiv.refl 𝔽 _).prodCongr (LinearEquiv.neg 𝔽)
    have hcomp : d0 = σ.toLinearMap.comp K1 := LinearMap.ext fun _ => rfl
    rw [hcomp, LinearMap.range_comp]
    exact LinearEquiv.finrank_map_eq σ _
  have hr1 : Module.finrank 𝔽 (LinearMap.range d1) = Module.finrank 𝔽 (LinearMap.range K2) := by
    let e1 := blockPairEquiv GLr c b 𝔽
    let e2 := blockPairEquiv GRr a d 𝔽
    let eProd : (BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽) ≃ₗ[𝔽]
        Module.Dual 𝔽 (BlockMat (fun x y => GLr y x) b c 𝔽 × BlockMat (fun x y => GRr y x) d a 𝔽) :=
      (e1.prodCongr e2).trans
        { toFun := fun φ => φ.1.coprod φ.2
          invFun := fun ψ => (ψ.comp (LinearMap.inl 𝔽 _ _), ψ.comp (LinearMap.inr 𝔽 _ _))
          left_inv := fun ⟨_, _⟩ => Prod.ext (LinearMap.ext fun _ => by simp)
            (LinearMap.ext fun _ => by simp)
          right_inv := fun ψ => LinearMap.ext fun ⟨x, y⟩ => by
            change ψ (x, 0) + ψ (0, y) = ψ (x, y)
            rw [← map_add]; congr 1; exact Prod.ext (add_zero x) (zero_add y)
          map_add' := fun φ₁ φ₂ => LinearMap.ext fun ⟨x, y⟩ => by
            change (φ₁.1 x + φ₂.1 x) + (φ₁.2 y + φ₂.2 y) = (φ₁.1 x + φ₁.2 y) + (φ₂.1 x + φ₂.2 y)
            ring
          map_smul' := fun r φ => LinearMap.ext fun ⟨x, y⟩ => by
            change (r * φ.1 x) + (r * φ.2 y) = r * (φ.1 x + φ.2 y); ring }
    let eW := blockPairEquiv (fun x y => RW y x) c d 𝔽
    have hcomm : eW.toLinearMap.comp d1 = K2.dualMap.comp eProd.toLinearMap :=
      LinearMap.ext fun ⟨Z₁, Z₂⟩ => LinearMap.ext fun W => by
        change blockPairEquiv (fun x y => RW y x) c d 𝔽
            (relRightMap GLr RV (fun x y => RW y x) c b d V Z₁ +
             relLeftMap RU GRr (fun x y => RW y x) a d c U Z₂) W =
          e1 Z₁ (relLeftMap RV RW (fun x y => GLr y x) d c b V W) +
          e2 Z₂ (relRightMap RW RU (fun x y => GRr y x) d c a U W)
        rw [map_add, LinearMap.add_apply,
          relTrace_rightMap RV RW GLr b c d V Z₁ W,
          relTrace_leftMap RU RW GRr a c d U Z₂ W]
    have h1 : Module.finrank 𝔽 (LinearMap.range d1) =
        Module.finrank 𝔽 (LinearMap.range (eW.toLinearMap.comp d1)) := by
      rw [LinearMap.range_comp]; exact (LinearEquiv.finrank_map_eq eW _).symm
    have h2 : Module.finrank 𝔽 (LinearMap.range (K2.dualMap.comp eProd.toLinearMap)) =
        Module.finrank 𝔽 (LinearMap.range K2.dualMap) := by
      rw [LinearMap.range_comp, eProd.range, Submodule.map_top]
    rw [h1, hcomm, h2, LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hrn_d1 := LinearMap.finrank_range_add_finrank_ker d1
  have hrn_K1 := LinearMap.finrank_range_add_finrank_ker K1
  have hrn_K2 := LinearMap.finrank_range_add_finrank_ker K2
  have hdom_d1 : Module.finrank 𝔽 (BlockMat GLr c b 𝔽 × BlockMat GRr a d 𝔽) = gCB + gAD := by
    rw [Module.finrank_prod, finrank_BlockMat, finrank_BlockMat]
  have hdom_K1 : Module.finrank 𝔽 (BlockMat RX a b 𝔽) = mAB := finrank_BlockMat RX a b 𝔽
  have hdom_K2 : Module.finrank 𝔽 (BlockMat RW d c 𝔽) = mDC := finrank_BlockMat RW d c 𝔽
  rw [hdom_d1] at hrn_d1; rw [hdom_K1] at hrn_K1; rw [hdom_K2] at hrn_K2
  have h1 : Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1 =
      gCB + gAD := by
    calc Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1
        = Module.finrank 𝔽 (LinearMap.range d1) + (dimH1 + Module.finrank 𝔽 (LinearMap.range d0)) := by
            rw [hr0, hr1]; ring
      _ = Module.finrank 𝔽 (LinearMap.range d1) + Module.finrank 𝔽 (LinearMap.ker d1) := by
            rw [hquot]
      _ = gCB + gAD := hrn_d1
  have h2 : Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gCB + gAD =
      mAB + mDC + dimH1 := by
    calc Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + gCB + gAD
        = Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + (gCB + gAD) := by
            ring
      _ = Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) +
            (Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1) := by
            rw [← h1]
      _ = (Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.ker K1)) +
            (Module.finrank 𝔽 (LinearMap.range K2) + Module.finrank 𝔽 (LinearMap.ker K2)) + dimH1 := by
            ring
      _ = mAB + mDC + dimH1 := by rw [hrn_K1, hrn_K2]
  exact ⟨Nat.eq_sub_of_add_eq hquot, h1, h2⟩

/-- **`shrunk_N2_codomain_four_vector_complex` (Track 3 `T3`):**
    On any `C_3`-free oriented digraph `D`, the 4-vector gap complex shrinks to codomain
    `Mat_{c,b}(N_2) × Mat_{a,d}(N_2)` while preserving exact cohomology. -/
theorem shrunk_N2_codomain_four_vector_complex {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedTriangle) (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽) :
    let N2 := D.twoStepGap
    let mAB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then a i * b j else 0
    let mDC : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then d i * c j else 0
    let n2CB : ℕ := ∑ i : Fin n, ∑ j : Fin n, if N2 i j = true then c i * b j else 0
    let n2AD : ℕ := ∑ i : Fin n, ∑ j : Fin n, if N2 i j = true then a i * d j else 0
    let K1 := relStackedMap D.adj D.adj D.adj N2 N2 a b c d U V
    let K2 := relStackedMap D.adj D.adj D.adj (fun x y => N2 y x) (fun x y => N2 y x) d c b a V U
    let dimH1 : ℕ := Module.finrank 𝔽 (relComplexH1 D.adj D.adj D.adj D.adj N2 N2 a b c d U V)
    dimH1 = Module.finrank 𝔽 (LinearMap.ker (relComplexD1 D.adj D.adj D.adj N2 N2 a b c d U V)) -
              Module.finrank 𝔽 (LinearMap.range (relComplexD0 D.adj D.adj D.adj N2 N2 a b c d U V)) ∧
    Module.finrank 𝔽 (LinearMap.range K1) + Module.finrank 𝔽 (LinearMap.range K2) + dimH1 =
      n2CB + n2AD ∧
    Module.finrank 𝔽 (LinearMap.ker K1) + Module.finrank 𝔽 (LinearMap.ker K2) + n2CB + n2AD =
      mAB + mDC + dimH1 := by
  have hIncl : FourCycleDiagIncl D.adj D.adj D.adj D.adj D.twoStepGap D.twoStepGap := by
    intro r i j s hri hij hjs hsr
    constructor
    · simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff,
        D.isGap_eq_true_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨i, hri, j, hij, rfl⟩⟩
      · intro hrj; subst hrj; rw [D.antisymm r i hri] at hij; exact Bool.false_ne_true hij
      · cases h : D.adj r j
        · rfl
        · exact absurd ⟨r, j, s, h, hjs, hsr⟩ hfree
      · cases h : D.adj j r
        · rfl
        · exact absurd ⟨r, i, j, hri, hij, h⟩ hfree
    · simp only [OrientedDigraph.twoStepGap, Bool.and_eq_true, D.hasWalkBool_eq_true_iff,
        D.isGap_eq_true_iff]
      refine ⟨⟨?_, ?_, ?_⟩, ⟨j, hij, s, hjs, rfl⟩⟩
      · intro his; subst his; rw [D.antisymm i j hij] at hjs; exact Bool.false_ne_true hjs
      · cases h : D.adj i s
        · rfl
        · exact absurd ⟨r, i, s, hri, h, hsr⟩ hfree
      · cases h : D.adj s i
        · rfl
        · exact absurd ⟨i, j, s, hij, hjs, h⟩ hfree
  exact four_partite_relation_complex_exact_cohomology D.adj D.adj D.adj D.adj
    D.twoStepGap D.twoStepGap hIncl a b c d U V

/-- Layer-`k` distance-stratum 4-cycle diagonal inclusion under `¬D.hasDirectedCycleLe q`. -/
lemma distStratum_fourCycleDiagIncl {n q k : ℕ} (hq : 3 ≤ q) (_hk1 : 1 ≤ k) (hkq : k ≤ q - 2)
    (D : OrientedDigraph n) (hno : ¬D.hasDirectedCycleLe q) :
    FourCycleDiagIncl D.adj (D.distStratum k) D.adj (D.distStratum (q - 1 - k))
      (D.distStratum (k + 1)) (D.distStratum (k + 1)) := by
  intro r i j s hri hij hjs hsr
  have hw_ij := ((D.distStratum_eq_true_iff k i j).mp hij).1
  have hw_sr := ((D.distStratum_eq_true_iff (q - 1 - k) s r).mp hsr).1
  have hw_rj : D.hasWalk (k + 1) r j := by
    simpa [Nat.add_comm] using D.hasWalk_trans (show D.hasWalk 1 r i from ⟨i, hri, rfl⟩) hw_ij
  have hw_jr : D.hasWalk (q - k) j r := by
    have h1 : D.hasWalk (1 + (q - 1 - k)) j r := D.hasWalk_trans ⟨s, hjs, rfl⟩ hw_sr
    rwa [show 1 + (q - 1 - k) = q - k by omega] at h1
  have hw_is : D.hasWalk (k + 1) i s := D.hasWalk_trans hw_ij ⟨s, hjs, rfl⟩
  have hw_si : D.hasWalk (q - k) s i := by
    have h1 : D.hasWalk ((q - 1 - k) + 1) s i := D.hasWalk_trans hw_sr ⟨i, hri, rfl⟩
    rwa [show (q - 1 - k) + 1 = q - k by omega] at h1
  constructor
  · refine distStratum_eq_true_of_no_short_walk hw_rj fun m hm hwm => ?_
    exact hno ⟨m + (q - k), by omega, by omega, r, D.hasWalk_trans hwm hw_jr⟩
  · refine distStratum_eq_true_of_no_short_walk hw_is fun m hm hwm => ?_
    exact hno ⟨m + (q - k), by omega, by omega, i, D.hasWalk_trans hwm hw_si⟩

/-- Strictly positive integer layer weights `λ_k = (k + 1)(q - 2 - k) + 1` for Carbon's tower. -/
def allQLambda (q k : ℕ) : ℕ := (k + 1) * (q - 2 - k) + 1

/-- Exact polynomial telescoping identity for Carbon's distance-strata tower weights `λ_k`. -/
lemma allQ_lambda_telescope {q : ℕ} (hq : 3 ≤ q) (m : ℕ → ℤ) :
    ∑ k ∈ Finset.Icc 1 (q - 2),
      (allQLambda q k : ℤ) * (2 * m (k + 1) - m k - m (q - 1 - k)) =
    2 * (∑ r ∈ Finset.Icc 2 (q - 1), m r) - 2 * ((q : ℤ) - 2) * m 1 := by
  have hL1 : ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * (2 * m (k + 1)) =
      ∑ r ∈ Finset.Icc 1 (q - 1), if 2 ≤ r then 2 * (allQLambda q (r - 1) : ℤ) * m r else 0 := by
    rw [← Finset.sum_filter]
    have hflt : (Finset.Icc 1 (q - 1)).filter (fun r => 2 ≤ r) = Finset.Icc 2 (q - 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hflt]
    refine Finset.sum_bij (fun k _ => k + 1)
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun _ _ _ _ h => by omega)
      (fun r hr => ⟨r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega,
        by simp only [Finset.mem_Icc] at hr; omega⟩)
      (fun k _ => by rw [Nat.add_sub_cancel]; ring)
  have hL2 : ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * m k =
      ∑ r ∈ Finset.Icc 1 (q - 1), if r ≤ q - 2 then (allQLambda q r : ℤ) * m r else 0 := by
    rw [← Finset.sum_filter]
    have hflt : (Finset.Icc 1 (q - 1)).filter (fun r => r ≤ q - 2) = Finset.Icc 1 (q - 2) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hflt]
  have hL3 : ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * m (q - 1 - k) =
      ∑ r ∈ Finset.Icc 1 (q - 1), if r ≤ q - 2 then (allQLambda q (q - 1 - r) : ℤ) * m r else 0 := by
    rw [← Finset.sum_filter]
    have hflt : (Finset.Icc 1 (q - 1)).filter (fun r => r ≤ q - 2) = Finset.Icc 1 (q - 2) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hflt]
    refine Finset.sum_bij (fun k _ => q - 1 - k)
      (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
      (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
      (fun r hr => ⟨q - 1 - r, by simp only [Finset.mem_Icc] at hr ⊢; omega,
        by simp only [Finset.mem_Icc] at hr; omega⟩)
      (fun k hk => by
        simp only [Finset.mem_Icc] at hk
        rw [show q - 1 - (q - 1 - k) = k by omega])
  have hsplit : ∑ k ∈ Finset.Icc 1 (q - 2),
        (allQLambda q k : ℤ) * (2 * m (k + 1) - m k - m (q - 1 - k)) =
      (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * (2 * m (k + 1))) -
      (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * m k) -
      (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * m (q - 1 - k)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit, hL1, hL2, hL3, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  have hR : 2 * (∑ r ∈ Finset.Icc 2 (q - 1), m r) - 2 * ((q : ℤ) - 2) * m 1 =
      ∑ r ∈ Finset.Icc 1 (q - 1), if r = 1 then -2 * ((q : ℤ) - 2) * m 1 else 2 * m r := by
    have hsplitR : Finset.Icc 1 (q - 1) = insert 1 (Finset.Icc 2 (q - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplitR, Finset.sum_insert (by simp)]
    simp only [↓reduceIte]
    have hrest : ∑ r ∈ Finset.Icc 2 (q - 1), (if r = 1 then -2 * ((q : ℤ) - 2) * m 1 else 2 * m r) =
        2 * ∑ r ∈ Finset.Icc 2 (q - 1), m r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr => ?_
      simp only [Finset.mem_Icc] at hr
      rw [ite_eq_right (by omega : r ≠ 1)]
    rw [hrest]; ring
  rw [hR]
  refine Finset.sum_congr rfl fun r hr => ?_
  obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
  by_cases h1 : r = 1
  · subst h1
    have hle : 1 ≤ q - 2 := by omega
    simp only [show ¬(2 ≤ 1) by omega, hle, ↓reduceIte, allQLambda]
    have hqsub : ((q - 2 - 1 : ℕ) : ℤ) = (q : ℤ) - 3 := by omega
    have hqsub2 : ((q - 1 - 1 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
    have hqsub3 : ((q - 2 - (q - 1 - 1) : ℕ) : ℤ) = 0 := by omega
    push_cast; rw [hqsub, hqsub2, hqsub3]; ring
  · by_cases h2 : r ≤ q - 2
    · simp only [show 2 ≤ r by omega, h2, h1, ↓reduceIte, allQLambda]
      have ha : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      have hb : ((q - 2 - (r - 1) : ℕ) : ℤ) = (q : ℤ) - 1 - (r : ℤ) := by omega
      have hc : ((q - 2 - r : ℕ) : ℤ) = (q : ℤ) - 2 - (r : ℤ) := by omega
      have hd : ((q - 1 - r : ℕ) : ℤ) = (q : ℤ) - 1 - (r : ℤ) := by omega
      have he : ((q - 2 - (q - 1 - r) : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      push_cast; rw [ha, hb, hc, hd, he]; ring
    · have hreq : r = q - 1 := by omega
      subst hreq
      simp only [show 2 ≤ q - 1 by omega, show ¬(q - 1 ≤ q - 2) by omega, h1, ↓reduceIte, allQLambda]
      have hsub1 : ((q - 1 - 1 : ℕ) : ℤ) = (q : ℤ) - 2 := by omega
      have hsub2 : ((q - 2 - (q - 1 - 1) : ℕ) : ℤ) = 0 := by omega
      push_cast; rw [hsub1, hsub2]; ring

/-- **`allQ_distance_strata_tower_bound` (Carbon `Theorem U1`):**
    For every `q ≥ 3`, every `¬D.hasDirectedCycleLe q` oriented digraph `D`, every weight vector
    `w : Fin n → ℕ`, every field `𝔽`, and all `U, V : BlockMat D.adj w w 𝔽`, summing the `q - 2`
    exact layer Euler identities with weights `λ_k = (k + 1)(q - 2 - k) + 1` gives
    `2 (∑ w_i² + q m₁) + ∑ λ_k dimH1_k ≤ 2 (∑ w_i)² + ∑ λ_k (ker1_k + ker2_k)`. -/
theorem allQ_distance_strata_tower_bound {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) (w : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U V : BlockMat D.adj w w 𝔽) :
    let m1 : ℕ := ∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then w i * w j else 0
    let dimH1 (k : ℕ) : ℕ :=
      Module.finrank 𝔽 (relComplexH1 D.adj (D.distStratum k) D.adj (D.distStratum (q - 1 - k))
        (D.distStratum (k + 1)) (D.distStratum (k + 1)) w w w w U V)
    let ker1 (k : ℕ) : ℕ :=
      Module.finrank 𝔽 (LinearMap.ker (relStackedMap D.adj (D.distStratum k) D.adj
        (D.distStratum (k + 1)) (D.distStratum (k + 1)) w w w w U V))
    let ker2 (k : ℕ) : ℕ :=
      Module.finrank 𝔽 (LinearMap.ker (relStackedMap D.adj (D.distStratum (q - 1 - k)) D.adj
        (fun x y => D.distStratum (k + 1) y x) (fun x y => D.distStratum (k + 1) y x)
        w w w w V U))
    2 * (∑ i : Fin n, w i ^ 2 + q * m1) +
      ∑ k ∈ Finset.Icc 1 (q - 2), allQLambda q k * dimH1 k ≤
    2 * (∑ i : Fin n, w i) ^ 2 +
      ∑ k ∈ Finset.Icc 1 (q - 2), allQLambda q k * (ker1 k + ker2 k) := by
  intro m1 dimH1 ker1 ker2
  let mZ (r : ℕ) : ℤ :=
    ∑ i : Fin n, ∑ j : Fin n, if D.distStratum r i j = true then (w i : ℤ) * (w j : ℤ) else 0
  have hm1_eq : mZ 1 = (m1 : ℤ) := by
    dsimp only [mZ, m1]; push_cast
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.distStratum_one_eq_adj]
  have hlayer : ∀ k ∈ Finset.Icc 1 (q - 2),
      (allQLambda q k : ℤ) * (2 * mZ (k + 1) - mZ k - mZ (q - 1 - k)) =
      (allQLambda q k : ℤ) * ((dimH1 k : ℤ) - (ker1 k : ℤ) - (ker2 k : ℤ)) := fun k hk => by
    obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
    have hIncl := distStratum_fourCycleDiagIncl hq hk1 hkq D hno
    have ⟨_, _, hchi⟩ := four_partite_relation_complex_exact_cohomology
      D.adj (D.distStratum k) D.adj (D.distStratum (q - 1 - k))
      (D.distStratum (k + 1)) (D.distStratum (k + 1)) hIncl w w w w U V
    have hcast : (ker1 k : ℤ) + (ker2 k : ℤ) + 2 * mZ (k + 1) =
        mZ k + mZ (q - 1 - k) + (dimH1 k : ℤ) := by
      have hc : ((ker1 k + ker2 k +
            (∑ i : Fin n, ∑ j : Fin n, if D.distStratum (k + 1) i j = true then w i * w j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if D.distStratum (k + 1) i j = true then w i * w j else 0) : ℕ) : ℤ) =
          (((∑ i : Fin n, ∑ j : Fin n, if D.distStratum k i j = true then w i * w j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if D.distStratum (q - 1 - k) i j = true then w i * w j else 0) +
            dimH1 k : ℕ) : ℤ) := by exact_mod_cast hchi
      dsimp only [mZ] at *; push_cast at hc; linarith
    congr 1; linarith
  have hsum_eq : 2 * (∑ r ∈ Finset.Icc 2 (q - 1), mZ r) - 2 * ((q : ℤ) - 2) * (m1 : ℤ) =
      ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * ((dimH1 k : ℤ) - (ker1 k : ℤ) - (ker2 k : ℤ)) := by
    rw [← hm1_eq, ← allQ_lambda_telescope hq mZ]
    exact Finset.sum_congr rfl hlayer
  obtain ⟨hgap, hdisj⟩ := distStratum_disjoint_of_noCycleLe hq D hno
  have hstrata_le_gap : ∑ r ∈ Finset.Icc 2 (q - 1), mZ r ≤
      ∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then (w i : ℤ) * (w j : ℤ) else 0 := by
    rw [show ∑ r ∈ Finset.Icc 2 (q - 1), mZ r =
        ∑ i : Fin n, ∑ j : Fin n,
          ∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r i j = true then (w i : ℤ) * (w j : ℤ) else 0 by
      dsimp only [mZ]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases hg : D.isGap i j = true
    · rw [ite_eq_left hg]
      by_cases hex : ∃ r ∈ Finset.Icc 2 (q - 1), D.distStratum r i j = true
      · obtain ⟨r₀, hr₀, hstr₀⟩ := hex
        rw [Finset.sum_eq_single r₀]
        · simp [hstr₀]
        · intro r _ hne; simp [hdisj r₀ r hne.symm i j hstr₀]
        · intro h; exact absurd hr₀ h
      · push Not at hex
        have hs0 : (∑ r ∈ Finset.Icc 2 (q - 1),
            if D.distStratum r i j = true then (w i : ℤ) * (w j : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => by simp [hex r hr]
        rw [hs0]; positivity
    · rw [ite_eq_right hg]
      have hs0 : (∑ r ∈ Finset.Icc 2 (q - 1),
          if D.distStratum r i j = true then (w i : ℤ) * (w j : ℤ) else 0) = 0 :=
        Finset.sum_eq_zero fun r hr => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hr
          have hf : D.distStratum r i j = false := by
            rw [Bool.eq_false_iff]; intro ht; exact hg (hgap r h1 (by omega) i j ht)
          simp [hf]
      rw [hs0]
  have hpart : (∑ i : Fin n, (w i : ℤ) ^ 2) + 2 * (m1 : ℤ) +
      (∑ i : Fin n, ∑ j : Fin n, if D.isGap i j = true then (w i : ℤ) * (w j : ℤ) else 0) =
      (∑ i : Fin n, (w i : ℤ)) ^ 2 := by
    have hpt : ∀ i j : Fin n,
        (if i = j then (w i : ℤ) * (w j : ℤ) else 0) +
        (if D.adj i j = true then (w i : ℤ) * (w j : ℤ) else 0) +
        (if D.adj j i = true then (w i : ℤ) * (w j : ℤ) else 0) +
        (if D.isGap i j = true then (w i : ℤ) * (w j : ℤ) else 0) =
        (w i : ℤ) * (w j : ℤ) := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [D.irrefl]
      · by_cases h1 : D.adj i j = true
        · have h2 : D.adj j i = false := D.antisymm i j h1
          have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1, h2]
          simp [hij, h1, h2, hg]
        · have h1f : D.adj i j = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : D.adj j i = true
          · have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1f, h2]
            simp [hij, h1f, h2, hg]
          · have h2f : D.adj j i = false := Bool.eq_false_iff.mpr h2
            have hg : D.isGap i j = true := (D.isGap_eq_true_iff i j).mpr ⟨hij, h1f, h2f⟩
            simp [hij, h1f, h2f, hg]
    have hsum_pt : (∑ i : Fin n, ∑ j : Fin n,
          ((if i = j then (w i : ℤ) * (w j : ℤ) else 0) +
           (if D.adj i j = true then (w i : ℤ) * (w j : ℤ) else 0) +
           (if D.adj j i = true then (w i : ℤ) * (w j : ℤ) else 0) +
           (if D.isGap i j = true then (w i : ℤ) * (w j : ℤ) else 0))) =
        (∑ i : Fin n, (w i : ℤ)) ^ 2 := by
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    simp_rw [Finset.sum_add_distrib] at hsum_pt
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then (w i : ℤ) * (w j : ℤ) else 0) =
        ∑ i : Fin n, (w i : ℤ) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [sq]
    have hadj_sym : (∑ i : Fin n, ∑ j : Fin n, if D.adj j i = true then (w i : ℤ) * (w j : ℤ) else 0) =
        (m1 : ℤ) := by
      rw [Finset.sum_comm]; dsimp only [m1]; push_cast
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : D.adj i j = true <;> simp [h, mul_comm]
    have hadj_eq : (∑ i : Fin n, ∑ j : Fin n, if D.adj i j = true then (w i : ℤ) * (w j : ℤ) else 0) =
        (m1 : ℤ) := by dsimp only [m1]; push_cast; rfl
    linarith [hsum_pt, hdiag, hadj_sym, hadj_eq]
  have hZ_ineq : 2 * ((∑ i : Fin n, (w i : ℤ) ^ 2) + (q : ℤ) * (m1 : ℤ)) +
      (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * (dimH1 k : ℤ)) ≤
      2 * (∑ i : Fin n, (w i : ℤ)) ^ 2 +
      (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * ((ker1 k : ℤ) + (ker2 k : ℤ))) := by
    have hsplit_rhs : ∑ k ∈ Finset.Icc 1 (q - 2),
          (allQLambda q k : ℤ) * ((dimH1 k : ℤ) - (ker1 k : ℤ) - (ker2 k : ℤ)) =
        (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * (dimH1 k : ℤ)) -
        (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℤ) * ((ker1 k : ℤ) + (ker2 k : ℤ))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hsum_eq, hsplit_rhs, hstrata_le_gap, hpart]
  exact_mod_cast hZ_ineq

/-- Weighted bilinear mass `m_R(u, v) = ∑_{(i,j) ∈ R} u_i v_j` over `ℝ`. -/
def relMass {n : ℕ} (R : Fin n → Fin n → Bool) (u v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, if R i j = true then u i * v j else 0

/-- **`allQ_bilateral_equalizer_tower_identity` (All-`q` Neon `Theorem A1`):**
    Splitting Carbon's weights `2 λ_k = 2 μ_k + 2` (`μ_k = (k + 1)(q - 2 - k)`) across diagonal
    `(x,x,x,x), (p,p,p,p)` and bilateral transfer `(p,x,p,p), (p,x,x,x)` layers plus top bridge
    `(p,x,x,p)` cancels every intermediate stratum `D_2, …, D_{q-2}` identically and yields
    `T_q(p, x) / 2 = δ + (∑ (p_i - x_i)²) / (2 q) + (g_{≥ q}(x, x) + g_{≥ q}(p, p)) / 2`. -/
theorem allQ_bilateral_equalizer_tower_identity {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) (x p : Fin n → ℝ) (δ : ℝ)
    (hx_sum : ∑ i : Fin n, x i = 1) (hp_sum : ∑ i : Fin n, p i = 1)
    (hBx : ∀ i : Fin n, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1 + δ)
    (hBp : ∀ i : Fin n, p i + (q : ℝ) * ∑ j ∈ D.inNbrs i, p j = 1 + δ) :
    let m (r : ℕ) (u v : Fin n → ℝ) : ℝ := relMass (D.distStratum r) u v
    let μ (k : ℕ) : ℝ := ((k + 1 : ℕ) : ℝ) * ((q - 2 - k : ℕ) : ℝ)
    let E (k : ℕ) (a b c d : Fin n → ℝ) : ℝ :=
      m k a b + m (q - 1 - k) d c - m (k + 1) c b - m (k + 1) a d
    let Tq : ℝ :=
      (1 / 2) * ∑ k ∈ Finset.Icc 1 (q - 3), μ k * (E k x x x x + E k p p p p) +
      (1 / 2) * ∑ k ∈ Finset.Icc 1 (q - 3), (E k p x p p + E k p x x x) +
      E (q - 2) p x x p
    Tq / 2 = δ + (∑ i : Fin n, (p i - x i) ^ 2) / (2 * (q : ℝ)) +
      (relMass (D.farGap q) x x + relMass (D.farGap q) p p) / 2 := by
  intro m μ E Tq
  have hqR_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hm1_eq : ∀ (u v : Fin n → ℝ), m 1 u v = ∑ i : Fin n, ∑ j : Fin n,
      if D.adj i j = true then u i * v j else 0 := fun u v =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [D.distStratum_one_eq_adj]
  have hm1_xx : m 1 x x = (1 + δ - ∑ i : Fin n, x i ^ 2) / (q : ℝ) := by
    have hsum : ∑ i : Fin n, x i * (x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j) = 1 + δ := by
      simp_rw [hBx, ← Finset.sum_mul, hx_sum, one_mul]
    have hL : ∑ i : Fin n, x i * (x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j) =
        (∑ i : Fin n, x i ^ 2) + (q : ℝ) * m 1 x x := by
      rw [hm1_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      have hsq : x i * x i = x i ^ 2 := (sq _).symm
      rw [mul_add, hsq]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hL] at hsum; field_simp [hqR_ne]; linarith
  have hm1_pp : m 1 p p = (1 + δ - ∑ i : Fin n, p i ^ 2) / (q : ℝ) := by
    have hsum : ∑ j : Fin n, p j * (p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i) = 1 + δ := by
      simp_rw [hBp, ← Finset.sum_mul, hp_sum, one_mul]
    have hL : ∑ j : Fin n, p j * (p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i) =
        (∑ j : Fin n, p j ^ 2) + (q : ℝ) * m 1 p p := by
      rw [hm1_eq, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      have hsq : p j * p j = p j ^ 2 := (sq _).symm
      rw [mul_add, hsq]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hL] at hsum; field_simp [hqR_ne]; linarith
  have hm1_px : m 1 p x = (1 + δ - ∑ i : Fin n, p i * x i) / (q : ℝ) := by
    have hsum : ∑ i : Fin n, p i * (x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j) = 1 + δ := by
      simp_rw [hBx, ← Finset.sum_mul, hp_sum, one_mul]
    have hL : ∑ i : Fin n, p i * (x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j) =
        (∑ i : Fin n, p i * x i) + (q : ℝ) * m 1 p x := by
      rw [hm1_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
      rw [mul_add]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hL] at hsum; field_simp [hqR_ne]; linarith
  have hpart_real : ∀ u : Fin n → ℝ, ∑ i : Fin n, u i = 1 →
      (∑ i : Fin n, u i ^ 2) + 2 * m 1 u u + relMass D.isGap u u = 1 := fun u hu => by
    have hpt : ∀ i j : Fin n,
        (if i = j then u i * u j else 0) +
        (if D.adj i j = true then u i * u j else 0) +
        (if D.adj j i = true then u i * u j else 0) +
        (if D.isGap i j = true then u i * u j else 0) = u i * u j := fun i j => by
      by_cases hij : i = j
      · subst hij; simp [D.irrefl]
      · by_cases h1 : D.adj i j = true
        · have h2 : D.adj j i = false := D.antisymm i j h1
          have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1, h2]
          simp [hij, h1, h2, hg]
        · have h1f : D.adj i j = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : D.adj j i = true
          · have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1f, h2]
            simp [hij, h1f, h2, hg]
          · have h2f : D.adj j i = false := Bool.eq_false_iff.mpr h2
            have hg : D.isGap i j = true := (D.isGap_eq_true_iff i j).mpr ⟨hij, h1f, h2f⟩
            simp [hij, h1f, h2f, hg]
    have htot : (∑ i : Fin n, ∑ j : Fin n,
        ((if i = j then u i * u j else 0) + (if D.adj i j = true then u i * u j else 0) +
         (if D.adj j i = true then u i * u j else 0) + (if D.isGap i j = true then u i * u j else 0))) = 1 := by
      simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, hu, mul_one]
    simp_rw [Finset.sum_add_distrib] at htot
    have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then u i * u j else 0) = ∑ i : Fin n, u i ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp [sq]
    have hadj_sym : (∑ i : Fin n, ∑ j : Fin n, if D.adj j i = true then u i * u j else 0) = m 1 u u := by
      rw [hm1_eq, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        by_cases h : D.adj i j = true <;> simp [h, mul_comm]
    rw [hdiag, ← hm1_eq, hadj_sym] at htot
    change _ + _ + relMass D.isGap u u = 1 at htot; linarith
  have hg_split : ∀ u : Fin n → ℝ,
      relMass D.isGap u u = (∑ r ∈ Finset.Icc 2 (q - 1), m r u u) + relMass (D.farGap q) u u := fun u => by
    dsimp only [relMass, m]
    have h1 : ∀ i j : Fin n, (if D.isGap i j = true then u i * u j else 0) =
        (∑ r ∈ Finset.Icc 2 (q - 1), if D.distStratum r i j = true then u i * u j else 0) +
        (if D.farGap q i j = true then u i * u j else 0) := fun i j => by
      have hg := congrArg (· * (u i * u j)) (gap_indicator_eq_strata_add_farGap hq D hno i j)
      simp only [add_mul, Finset.sum_mul] at hg
      have hL : (if D.isGap i j = true then (1 : ℝ) else 0) * (u i * u j) =
          if D.isGap i j = true then u i * u j else 0 := by split_ifs <;> ring
      have hR1 : ∀ r, (if D.distStratum r i j = true then (1 : ℝ) else 0) * (u i * u j) =
          if D.distStratum r i j = true then u i * u j else 0 := fun r => by split_ifs <;> ring
      have hR2 : (if D.farGap q i j = true then (1 : ℝ) else 0) * (u i * u j) =
          if D.farGap q i j = true then u i * u j else 0 := by split_ifs <;> ring
      rw [hL, hR2] at hg; simp_rw [hR1] at hg; exact hg
    simp_rw [h1, Finset.sum_add_distrib]
    congr 1
    calc ∑ i : Fin n, ∑ j : Fin n, ∑ r ∈ Finset.Icc 2 (q - 1),
            (if D.distStratum r i j = true then u i * u j else 0)
        = ∑ i : Fin n, ∑ r ∈ Finset.Icc 2 (q - 1), ∑ j : Fin n,
            (if D.distStratum r i j = true then u i * u j else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r ∈ Finset.Icc 2 (q - 1), ∑ i : Fin n, ∑ j : Fin n,
            (if D.distStratum r i j = true then u i * u j else 0) := Finset.sum_comm
  let s (r : ℕ) : ℝ := (m r x x + m r p p) / 2
  have hdiag_tele : (1 / 2) * ∑ k ∈ Finset.Icc 1 (q - 3), μ k * (E k x x x x + E k p p p p) =
      ((q : ℝ) - 3) * (m 1 x x + m 1 p p) - 2 * ∑ r ∈ Finset.Icc 2 (q - 2), s r := by
    have hlam : ∀ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℝ) = μ k + 1 := fun k _ => by
      dsimp only [allQLambda, μ]; push_cast; ring
    have hμ_end : μ (q - 2) = 0 := by dsimp only [μ]; simp
    have htele : ∀ u : Fin n → ℝ,
        ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℝ) * (m k u u + m (q - 1 - k) u u - 2 * m (k + 1) u u) =
        2 * ((q : ℝ) - 2) * m 1 u u - 2 * ∑ r ∈ Finset.Icc 2 (q - 1), m r u u := fun u => by
      have hsplit : ∀ f : ℕ → ℝ,
          ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℝ) * (2 * f (k + 1) - f k - f (q - 1 - k)) =
          2 * (∑ r ∈ Finset.Icc 2 (q - 1), f r) - 2 * ((q : ℝ) - 2) * f 1 := fun f => by
        have hbasis : ∀ (r0 : ℕ), r0 ∈ Finset.Icc 1 (q - 1) →
            ∑ k ∈ Finset.Icc 1 (q - 2),
              (allQLambda q k : ℝ) * (2 * (if k + 1 = r0 then (1 : ℝ) else 0) -
                (if k = r0 then 1 else 0) - (if q - 1 - k = r0 then 1 else 0)) =
            2 * (∑ r ∈ Finset.Icc 2 (q - 1), if r = r0 then (1 : ℝ) else 0) -
            2 * ((q : ℝ) - 2) * (if 1 = r0 then 1 else 0) := fun r0 _ => by
          have hz := allQ_lambda_telescope hq (fun r => if r = r0 then (1 : ℤ) else 0)
          have hcz : ((∑ k ∈ Finset.Icc 1 (q - 2),
                (allQLambda q k : ℤ) * (2 * (if k + 1 = r0 then (1 : ℤ) else 0) -
                  (if k = r0 then 1 else 0) - (if q - 1 - k = r0 then 1 else 0))) : ℝ) =
              ((2 * (∑ r ∈ Finset.Icc 2 (q - 1), if r = r0 then (1 : ℤ) else 0) -
                2 * ((q : ℤ) - 2) * (if 1 = r0 then 1 else 0)) : ℝ) := by exact_mod_cast hz
          push_cast at hcz
          have hcast_ite : ∀ b : Prop, [Decidable b] →
              (((if b then (1 : ℤ) else 0) : ℤ) : ℝ) = if b then (1 : ℝ) else 0 := fun b _ => by
            split_ifs <;> norm_num
          simpa [hcast_ite] using hcz
        have hlinL : ∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℝ) * (2 * f (k + 1) - f k - f (q - 1 - k)) =
            ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 *
              ∑ k ∈ Finset.Icc 1 (q - 2),
                (allQLambda q k : ℝ) * (2 * (if k + 1 = r0 then (1 : ℝ) else 0) -
                  (if k = r0 then 1 else 0) - (if q - 1 - k = r0 then 1 else 0)) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨hk1, hkq⟩ := Finset.mem_Icc.mp hk
          have h1m : k + 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h2m : k ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have h3m : q - 1 - k ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hsum_ite : ∀ a ∈ Finset.Icc 1 (q - 1),
              ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * (if a = r0 then (1 : ℝ) else 0) = f a :=
            fun a ha => by simp [ha]
          calc (allQLambda q k : ℝ) * (2 * f (k + 1) - f k - f (q - 1 - k))
              = (allQLambda q k : ℝ) *
                  (2 * (∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * if k + 1 = r0 then 1 else 0) -
                   (∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * if k = r0 then 1 else 0) -
                   (∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * if q - 1 - k = r0 then 1 else 0)) := by
                  rw [hsum_ite _ h1m, hsum_ite _ h2m, hsum_ite _ h3m]
            _ = ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * ((allQLambda q k : ℝ) *
                  (2 * (if k + 1 = r0 then (1 : ℝ) else 0) -
                   (if k = r0 then 1 else 0) - (if q - 1 - k = r0 then 1 else 0))) := by
                  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hlinL]
        calc ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * _
            = ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 *
                (2 * (∑ r ∈ Finset.Icc 2 (q - 1), if r = r0 then (1 : ℝ) else 0) -
                 2 * ((q : ℝ) - 2) * (if 1 = r0 then 1 else 0)) :=
                Finset.sum_congr rfl fun r0 hr0 => by rw [hbasis r0 hr0]
          _ = 2 * (∑ r ∈ Finset.Icc 2 (q - 1), ∑ r0 ∈ Finset.Icc 1 (q - 1),
                  f r0 * if r = r0 then 1 else 0) -
              2 * ((q : ℝ) - 2) * ∑ r0 ∈ Finset.Icc 1 (q - 1), f r0 * if 1 = r0 then 1 else 0 := by
                simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
                congr 1
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r0 _ => ?_
                  exact Finset.sum_congr rfl fun r _ => by ring
                · exact Finset.sum_congr rfl fun r0 _ => by ring
          _ = 2 * (∑ r ∈ Finset.Icc 2 (q - 1), f r) - 2 * ((q : ℝ) - 2) * f 1 := by
                have h1m : 1 ∈ Finset.Icc 1 (q - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
                simp only [Finset.sum_ite_eq, h1m, ↓reduceIte, mul_ite, mul_one, mul_zero]
                congr 1; congr 1
                refine Finset.sum_congr rfl fun r hr => ?_
                have hrm : r ∈ Finset.Icc 1 (q - 1) := by
                  simp only [Finset.mem_Icc] at hr ⊢; omega
                simp [hrm]
      have h := hsplit (fun r => m r u u)
      have hneg : ∑ k ∈ Finset.Icc 1 (q - 2),
            (allQLambda q k : ℝ) * (m k u u + m (q - 1 - k) u u - 2 * m (k + 1) u u) =
          -(∑ k ∈ Finset.Icc 1 (q - 2),
            (allQLambda q k : ℝ) * (2 * m (k + 1) u u - m k u u - m (q - 1 - k) u u)) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    have h1_tele : ∀ u : Fin n → ℝ,
        ∑ k ∈ Finset.Icc 1 (q - 2), (m k u u + m (q - 1 - k) u u - 2 * m (k + 1) u u) =
        2 * m 1 u u - 2 * m (q - 1) u u := fun u => by
      have hswap : ∑ k ∈ Finset.Icc 1 (q - 2), m (q - 1 - k) u u =
          ∑ k ∈ Finset.Icc 1 (q - 2), m k u u :=
        Finset.sum_bij (fun k _ => q - 1 - k)
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
          (fun r hr => ⟨q - 1 - r, by simp only [Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      have hshift : ∑ k ∈ Finset.Icc 1 (q - 2), m (k + 1) u u =
          ∑ r ∈ Finset.Icc 2 (q - 1), m r u u :=
        Finset.sum_bij (fun k _ => k + 1)
          (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ _ _ _ h => by omega)
          (fun r hr => ⟨r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega,
            by simp only [Finset.mem_Icc] at hr; omega⟩)
          (fun _ _ => rfl)
      have hI1 : Finset.Icc 1 (q - 2) = insert 1 (Finset.Icc 2 (q - 2)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hI2 : Finset.Icc 2 (q - 1) = insert (q - 1) (Finset.Icc 2 (q - 2)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdiff : ∑ k ∈ Finset.Icc 1 (q - 2), m k u u -
            ∑ r ∈ Finset.Icc 2 (q - 1), m r u u = m 1 u u - m (q - 1) u u := by
        rw [hI1, hI2, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]; ring
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hswap, hshift]
      linarith
    have hμ_tele : ∀ u : Fin n → ℝ,
        ∑ k ∈ Finset.Icc 1 (q - 3), μ k * E k u u u u =
        2 * ((q : ℝ) - 3) * m 1 u u - 2 * ∑ r ∈ Finset.Icc 2 (q - 2), m r u u := fun u => by
      have hI : Finset.Icc 1 (q - 2) = insert (q - 2) (Finset.Icc 1 (q - 3)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_all : ∑ k ∈ Finset.Icc 1 (q - 2), μ k * E k u u u u =
          ∑ k ∈ Finset.Icc 1 (q - 3), μ k * E k u u u u := by
        rw [hI, Finset.sum_insert (by simp; omega), hμ_end, zero_mul, zero_add]
      have hsplit_lam : ∑ k ∈ Finset.Icc 1 (q - 2), μ k * E k u u u u =
          (∑ k ∈ Finset.Icc 1 (q - 2), (allQLambda q k : ℝ) * (m k u u + m (q - 1 - k) u u - 2 * m (k + 1) u u)) -
          (∑ k ∈ Finset.Icc 1 (q - 2), (m k u u + m (q - 1 - k) u u - 2 * m (k + 1) u u)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [hlam k hk]; dsimp only [E]; ring
      have hI2 : Finset.Icc 2 (q - 1) = insert (q - 1) (Finset.Icc 2 (q - 2)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have htail : ∑ r ∈ Finset.Icc 2 (q - 1), m r u u =
          m (q - 1) u u + ∑ r ∈ Finset.Icc 2 (q - 2), m r u u := by
        rw [hI2, Finset.sum_insert (by simp; omega)]
      rw [← hsum_all, hsplit_lam, htele u, h1_tele u, htail]; ring
    have hsum_add : ∑ k ∈ Finset.Icc 1 (q - 3), μ k * (E k x x x x + E k p p p p) =
        (∑ k ∈ Finset.Icc 1 (q - 3), μ k * E k x x x x) +
        (∑ k ∈ Finset.Icc 1 (q - 3), μ k * E k p p p p) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hs_sum : 2 * ∑ r ∈ Finset.Icc 2 (q - 2), s r =
        (∑ r ∈ Finset.Icc 2 (q - 2), m r x x) + (∑ r ∈ Finset.Icc 2 (q - 2), m r p p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [s]; ring
    rw [hsum_add, hμ_tele x, hμ_tele p]; linarith [hs_sum]
  have htrans_tele : (1 / 2) * ∑ k ∈ Finset.Icc 1 (q - 3), (E k p x p p + E k p x x x) +
      E (q - 2) p x x p = 2 * m 1 p x - 2 * s (q - 1) := by
    have hpt : ∀ k : ℕ, (1 / 2) * (E k p x p p + E k p x x x) =
        (m k p x - m (k + 1) p x) + (s (q - 1 - k) - s (k + 1)) := fun k => by
      dsimp only [E, s]; ring
    rw [Finset.mul_sum]; simp_rw [hpt, Finset.sum_add_distrib]
    have hcancel : ∑ k ∈ Finset.Icc 1 (q - 3), (s (q - 1 - k) - s (k + 1)) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      refine Finset.sum_bij (fun k _ => q - 2 - k)
        (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
        (fun a ha b hb h => by simp only [Finset.mem_Icc] at ha hb; omega)
        (fun r hr => ⟨q - 2 - r, by simp only [Finset.mem_Icc] at hr ⊢; omega,
          by simp only [Finset.mem_Icc] at hr; omega⟩)
        (fun k hk => by simp only [Finset.mem_Icc] at hk; congr 1; omega)
    have htele_px : ∑ k ∈ Finset.Icc 1 (q - 3), (m k p x - m (k + 1) p x) =
        m 1 p x - m (q - 2) p x := by
      by_cases hq3 : q = 3
      · subst hq3; simp
      · rw [Finset.sum_sub_distrib]
        have hI1 : Finset.Icc 1 (q - 3) = insert 1 (Finset.Icc 2 (q - 3)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hI2 : Finset.Icc 2 (q - 2) = insert (q - 2) (Finset.Icc 2 (q - 3)) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hsh : ∑ k ∈ Finset.Icc 1 (q - 3), m (k + 1) p x =
            ∑ r ∈ Finset.Icc 2 (q - 2), m r p x :=
          Finset.sum_bij (fun k _ => k + 1)
            (fun k hk => by simp only [Finset.mem_Icc] at hk ⊢; omega)
            (fun _ _ _ _ h => by omega)
            (fun r hr => ⟨r - 1, by simp only [Finset.mem_Icc] at hr ⊢; omega,
              by simp only [Finset.mem_Icc] at hr; omega⟩)
            (fun _ _ => rfl)
        rw [hsh, hI1, hI2, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega)]; ring
    have htop : E (q - 2) p x x p = m (q - 2) p x + m 1 p x - 2 * s (q - 1) := by
      dsimp only [E, s]
      rw [show q - 1 - (q - 2) = 1 by omega, show q - 2 + 1 = q - 1 by omega]; ring
    rw [hcancel, htele_px, htop]; ring
  have hcomb : Tq = ((q : ℝ) - 3) * (m 1 x x + m 1 p p) + 2 * m 1 p x -
      2 * ∑ r ∈ Finset.Icc 2 (q - 1), s r := by
    have hI : Finset.Icc 2 (q - 1) = insert (q - 1) (Finset.Icc 2 (q - 2)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hs_tail : ∑ r ∈ Finset.Icc 2 (q - 1), s r =
        s (q - 1) + ∑ r ∈ Finset.Icc 2 (q - 2), s r := by
      rw [hI, Finset.sum_insert (by simp; omega)]
    dsimp only [Tq]; linarith [hdiag_tele, htrans_tele, hs_tail]
  have hs_all : 2 * ∑ r ∈ Finset.Icc 2 (q - 1), s r =
      (1 - ∑ i : Fin n, x i ^ 2 - 2 * m 1 x x - relMass (D.farGap q) x x) +
      (1 - ∑ i : Fin n, p i ^ 2 - 2 * m 1 p p - relMass (D.farGap q) p p) := by
    have h1 : 2 * ∑ r ∈ Finset.Icc 2 (q - 1), s r =
        (∑ r ∈ Finset.Icc 2 (q - 1), m r x x) + (∑ r ∈ Finset.Icc 2 (q - 1), m r p p) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [s]; ring
    rw [h1]
    linarith [hpart_real x hx_sum, hpart_real p hp_sum, hg_split x, hg_split p]
  have hdiff_sq : ∑ i : Fin n, (p i - x i) ^ 2 =
      (∑ i : Fin n, p i ^ 2) + (∑ i : Fin n, x i ^ 2) - 2 * ∑ i : Fin n, p i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hcomb, hs_all, hm1_xx, hm1_pp, hm1_px, hdiff_sq]
  field_simp [hqR_ne]; ring

/-! ### Package B — Balanced Middle-Gap Complex `P_q^•` & Unconditional All-`q` `CH(q)` Bounds -/

/-- Relative gap-out neighborhood `Y_i(S) = {w | GR i w ∧ ∃ j ∈ S, RV j w}`. -/
def relOut {n : ℕ} (RV GR : Fin n → Fin n → Bool) (i : Fin n) (S : Finset (Fin n)) :
    Finset (Fin n) :=
  (Finset.univ.filter fun w => GR i w = true).filter fun w => ∃ j ∈ S, RV j w = true

/-- Relative natural-number right Hall deficit for arbitrary `(RX, RV, GR)`. -/
def relRightHallDeficitNat {n : ℕ} (RX RV GR : Fin n → Fin n → Bool) (i : Fin n)
    (u v : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun j => RX i j = true).powerset.sup'
    ⟨∅, Finset.empty_mem_powerset _⟩
    fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k)

/-- Relative real right Hall deficit for arbitrary `(RX, RV, GR)`. -/
def relRightHallDeficit {n : ℕ} (RX RV GR : Fin n → Fin n → Bool) (i : Fin n)
    (u v : Fin n → ℝ) : ℝ :=
  (Finset.univ.filter fun j => RX i j = true).powerset.sup'
    ⟨∅, Finset.empty_mem_powerset _⟩
    fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k)

lemma le_relRightHallDeficit {n : ℕ} (RX RV GR : Fin n → Fin n → Bool) (i : Fin n)
    (u v : Fin n → ℝ) {S : Finset (Fin n)} (hS : S ⊆ Finset.univ.filter fun j => RX i j = true) :
    (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k) ≤ relRightHallDeficit RX RV GR i u v :=
  Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k))
    (Finset.mem_powerset.mpr hS)

lemma le_add_relRightHallDeficitNat {n : ℕ} (RX RV GR : Fin n → Fin n → Bool) (i : Fin n)
    (u v : Fin n → ℕ) {S : Finset (Fin n)} (hS : S ⊆ Finset.univ.filter fun j => RX i j = true) :
    ∑ j ∈ S, u j ≤ (∑ k ∈ relOut RV GR i S, v k) + relRightHallDeficitNat RX RV GR i u v := by
  have h := Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k))
    (Finset.mem_powerset.mpr hS)
  change (∑ j ∈ S, u j) - (∑ k ∈ relOut RV GR i S, v k) ≤ relRightHallDeficitNat RX RV GR i u v at h
  omega

/-- **`exists_hall_deficit_relRightMap`:**
    Abstract generalization of `exists_hall_deficit_rightGapMap4` from `(D.adj, D.adj, D.isGap)`
    to arbitrary Boolean relations `(RX, RV, GR : Fin n → Fin n → Bool)`. -/
theorem exists_hall_deficit_relRightMap {n : ℕ} (RX RV GR : Fin n → Fin n → Bool)
    (b d : Fin n → ℕ) :
    ∃ V : BlockMat RV b d ℚ,
      ∀ (a : Fin n → ℕ),
        Module.finrank ℚ (LinearMap.ker (relRightMap RX RV GR a b d V)) ≤
          ∑ i : Fin n, a i * relRightHallDeficitNat RX RV GR i b d := by
  classical
  let defn (i : Fin n) : ℕ := relRightHallDeficitNat RX RV GR i b d
  let L (i : Fin n) := Σ j : { j : Fin n // RX i j = true }, Fin (b j.1)
  let G (i : Fin n) := Σ w : { w : Fin n // GR i w = true }, Fin (d w.1)
  let R (i : Fin n) := G i ⊕ Fin (defn i)
  let t (i : Fin n) (p : L i) : Finset (R i) :=
    (Finset.univ.filter fun q : G i => RV p.1.1 q.1.1 = true).map
      ⟨Sum.inl, Sum.inl_injective⟩ ∪
    Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hmatch : ∀ i : Fin n, ∃ φ : L i → R i,
      Function.Injective φ ∧ ∀ (p : L i) (w : G i), φ p = Sum.inl w → RV p.1.1 w.1.1 = true :=
    fun i => by
      have hcond : ∀ T : Finset (L i), T.card ≤ (T.biUnion (t i)).card := fun T => by
        by_cases hT : T.Nonempty
        · let S : Finset (Fin n) := T.image fun p => p.1.1
          have hS_sub : S ⊆ Finset.univ.filter fun j => RX i j = true := fun j hj => by
            obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩
          have hT_le : T.card ≤ ∑ j ∈ S, b j := by
            let big := S.sigma fun j => (Finset.univ : Finset (Fin (b j)))
            have hsub_big : T.image (fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) ⊆ big := by
              intro x hx; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
              exact Finset.mem_sigma.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_univ _⟩
            have hinj : Function.Injective (fun p : L i => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))) := by
              rintro ⟨⟨j₁, _⟩, α₁⟩ ⟨⟨j₂, _⟩, α₂⟩ heq
              have hj : j₁ = j₂ := congrArg Sigma.fst heq; subst hj
              have hα : α₁ = α₂ := eq_of_heq (Sigma.mk.inj heq).2; subst hα; rfl
            calc T.card = (T.image fun p => (⟨p.1.1, p.2⟩ : Σ j : Fin n, Fin (b j))).card :=
                  (Finset.card_image_of_injective _ hinj).symm
              _ ≤ big.card := Finset.card_le_card hsub_big
              _ = ∑ j ∈ S, b j := by simp [big, Finset.card_sigma]
          let W : Finset (Fin n) := relOut RV GR i S
          let A_set : Finset (R i) :=
            (Finset.univ.filter fun q : G i => ∃ p ∈ T, RV p.1.1 q.1.1 = true).map
              ⟨Sum.inl, Sum.inl_injective⟩
          let B_set : Finset (R i) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
          have hdisj : Disjoint A_set B_set := by
            rw [Finset.disjoint_left]; intro r hrA hrB
            obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hrA
            obtain ⟨_, _, heq⟩ := Finset.mem_map.mp hrB
            exact Sum.inl_ne_inr heq.symm
          have hAB_sub : A_set ∪ B_set ⊆ T.biUnion (t i) := by
            intro r hr
            rcases Finset.mem_union.mp hr with hrA | hrB
            · obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hrA
              obtain ⟨p, hpT, hpw⟩ := (Finset.mem_filter.mp hq).2
              exact Finset.mem_biUnion.mpr ⟨p, hpT, Finset.mem_union_left _
                (Finset.mem_map.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpw⟩, rfl⟩)⟩
            · obtain ⟨p₀, hp₀⟩ := hT
              exact Finset.mem_biUnion.mpr ⟨p₀, hp₀, Finset.mem_union_right _ hrB⟩
          have hW_le_A : ∑ w ∈ W, d w ≤ A_set.card := by
            let bigW := W.sigma fun w => (Finset.univ : Finset (Fin (d w)))
            have hinjW : Function.Injective (fun q : G i => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))) := by
              rintro ⟨⟨w₁, _⟩, γ₁⟩ ⟨⟨w₂, _⟩, γ₂⟩ heq
              have hw : w₁ = w₂ := congrArg Sigma.fst heq; subst hw
              have hγ : γ₁ = γ₂ := eq_of_heq (Sigma.mk.inj heq).2; subst hγ; rfl
            let G_flt := Finset.univ.filter fun q : G i => ∃ p ∈ T, RV p.1.1 q.1.1 = true
            have hsub_W : bigW ⊆ G_flt.image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w)) := by
              intro ⟨w, γ⟩ hmem
              have hwW : w ∈ W := (Finset.mem_sigma.mp hmem).1
              obtain ⟨hwG, j, hjS, hjw⟩ := Finset.mem_filter.mp hwW
              obtain ⟨p, hpT, hpj⟩ := Finset.mem_image.mp hjS
              have hwg : GR i w = true := (Finset.mem_filter.mp hwG).2
              exact Finset.mem_image.mpr ⟨⟨⟨w, hwg⟩, γ⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, hpT, by dsimp; rwa [hpj]⟩, rfl⟩
            calc ∑ w ∈ W, d w = bigW.card := by simp [bigW, Finset.card_sigma]
              _ ≤ (G_flt.image fun q => (⟨q.1.1, q.2⟩ : Σ w : Fin n, Fin (d w))).card :=
                  Finset.card_le_card hsub_W
              _ = G_flt.card := Finset.card_image_of_injective _ hinjW
              _ = A_set.card := (Finset.card_map _).symm
          have hB_card : B_set.card = defn i := by simp [B_set]
          calc T.card ≤ ∑ j ∈ S, b j := hT_le
            _ ≤ (∑ w ∈ W, d w) + defn i := le_add_relRightHallDeficitNat RX RV GR i b d hS_sub
            _ ≤ A_set.card + B_set.card := by rw [hB_card]; omega
            _ = (A_set ∪ B_set).card := (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ (T.biUnion (t i)).card := Finset.card_le_card hAB_sub
        · rw [Finset.not_nonempty_iff_eq_empty] at hT; subst hT; simp
      obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
        (Finset.all_card_le_biUnion_card_iff_exists_injective (t i)).mp hcond
      refine ⟨φ, hφ_inj, fun p w heq => ?_⟩
      have hm := hφ_mem p; rw [heq] at hm
      rcases Finset.mem_union.mp hm with hl | hr
      · obtain ⟨q, hq, hqw⟩ := Finset.mem_map.mp hl
        rw [← Sum.inl_injective hqw]; exact (Finset.mem_filter.mp hq).2
      · obtain ⟨_, _, hne⟩ := Finset.mem_map.mp hr
        exact absurd hne.symm Sum.inl_ne_inr
  choose φ hφ_inj hφ_rv using hmatch
  let E := Σ e : { e : Fin n × Fin n // RV e.1 e.2 = true }, Fin (b e.1.1) × Fin (d e.1.2)
  let P (i : Fin n) : Matrix (L i) (L i) (MvPolynomial E ℚ) :=
    Matrix.of fun p q =>
      match φ i q with
      | Sum.inl w =>
          if h : RV p.1.1 w.1.1 = true then
            MvPolynomial.X ⟨⟨(p.1.1, w.1.1), h⟩, (p.2, w.2)⟩
          else 0
      | Sum.inr _ => if p = q then 1 else 0
  have hdet_ne : ∀ i : Fin n, (P i).det ≠ 0 := fun i => by
    let σ : E → ℚ := fun ⟨⟨(j, w), _⟩, (β, γ)⟩ =>
      if ∃ (hj : RX i j = true) (hw : GR i w = true),
          φ i ⟨⟨j, hj⟩, β⟩ = Sum.inl ⟨⟨w, hw⟩, γ⟩
      then 1 else 0
    have hmap : (MvPolynomial.eval σ).mapMatrix (P i) = (1 : Matrix (L i) (L i) ℚ) := by
      ext p q
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, P, Matrix.of_apply, Matrix.one_apply]
      cases hφ : φ i q with
      | inr r => simp
      | inl w =>
          dsimp only
          by_cases hpq : p = q
          · subst hpq
            have hrv : RV p.1.1 w.1.1 = true := hφ_rv i p w hφ
            rw [dite_eq_left hrv, MvPolynomial.eval_X, ite_eq_left rfl]
            change (if ∃ (hj : RX i p.1.1 = true) (hw : GR i w.1.1 = true),
                φ i ⟨⟨p.1.1, hj⟩, p.2⟩ = Sum.inl ⟨⟨w.1.1, hw⟩, w.2⟩ then (1 : ℚ) else 0) = 1
            exact ite_eq_left ⟨p.1.2, w.1.2, hφ⟩
          · rw [ite_eq_right hpq]
            by_cases hrv : RV p.1.1 w.1.1 = true
            · rw [dite_eq_left hrv, MvPolynomial.eval_X]
              refine ite_eq_right ?_
              rintro ⟨hj, hw, heq⟩
              have hp_eq : (⟨⟨p.1.1, hj⟩, p.2⟩ : L i) = p := rfl
              have hw_eq : (⟨⟨w.1.1, hw⟩, w.2⟩ : G i) = w := rfl
              rw [hp_eq, hw_eq] at heq
              exact hpq (hφ_inj i (heq.trans hφ.symm))
            · rw [dite_eq_right hrv, map_zero]
    intro hzero
    have hev : MvPolynomial.eval σ (P i).det = 1 := by
      rw [RingHom.map_det, hmap, Matrix.det_one]
    rw [hzero, map_zero] at hev; norm_num at hev
  let F : MvPolynomial E ℚ := ∏ i : Fin n, (P i).det
  have hF_ne : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hdet_ne i
  have hex_v : ∃ v : E → ℚ, MvPolynomial.eval v F ≠ 0 := by
    by_contra hall; push Not at hall
    exact hF_ne (MvPolynomial.funext fun v => by rw [map_zero]; exact hall v)
  obtain ⟨v, hv⟩ := hex_v
  have hv_i : ∀ i : Fin n, ((MvPolynomial.eval v).mapMatrix (P i)).det ≠ 0 := fun i => by
    rw [← RingHom.map_det]; intro h0; apply hv
    rw [show F = ∏ k : Fin n, (P k).det from rfl, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0
  let V : BlockMat RV b d ℚ := fun e => Matrix.of fun β γ => v ⟨e, (β, γ)⟩
  refine ⟨V, fun a => ?_⟩
  let S_dum (i : Fin n) := { q : L i // ∃ r : Fin (defn i), φ i q = Sum.inr r }
  let Φ : LinearMap.ker (relRightMap RX RV GR a b d V) →ₗ[ℚ]
      (∀ i : Fin n, Fin (a i) → S_dum i → ℚ) :=
    { toFun := fun X i α q => X.1 ⟨(i, q.1.1.1), q.1.1.2⟩ α q.1.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro X hΦ0
    apply Subtype.ext; funext ⟨⟨i, j₀⟩, hij₀⟩; apply Matrix.ext; intro α β₀
    let x : L i → ℚ := fun p => X.1 ⟨(i, p.1.1), p.1.2⟩ α p.2
    let M : Matrix (L i) (L i) ℚ := (MvPolynomial.eval v).mapMatrix (P i)
    have hvec : Matrix.vecMul x M = 0 := by
      funext q
      cases hφ : φ i q with
      | inr r =>
          have hsum_eq : Matrix.vecMul x M q = x q := by
            have hMpq : ∀ p : L i, M p q = if p = q then (1 : ℚ) else 0 := fun p => by
              dsimp only [M, P]
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hφ]
              split_ifs <;> simp
            change ∑ p : L i, x p * M p q = x q
            rw [Finset.sum_eq_single q]
            · simp [hMpq q]
            · intro p _ hp; simp [hMpq p, hp]
            · intro h; exact absurd (Finset.mem_univ q) h
          rw [hsum_eq]
          exact congrFun (congrFun (congrFun hΦ0 i) α) ⟨q, r, hφ⟩
      | inl w =>
          have h0 := congrFun (congrFun (congrFun X.2 ⟨(i, w.1.1), w.1.2⟩) α) w.2
          change (∑ j : Fin n, blockMatGet X.1 i j * blockMatGet V j w.1.1) α w.2 = 0 at h0
          rw [Matrix.sum_apply] at h0; simp only [Matrix.mul_apply] at h0
          have hR : ∑ j : Fin n, ∑ β : Fin (b j),
                blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 =
              ∑ p : L i, X.1 ⟨(i, p.1.1), p.1.2⟩ α p.2 *
                blockMatGet V p.1.1 w.1.1 p.2 w.2 := by
            have hflt : ∑ j : Fin n, ∑ β : Fin (b j),
                  blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 =
                ∑ j : Fin n, if RX i j = true then
                  ∑ β : Fin (b j), blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2
                else 0 :=
              Finset.sum_congr rfl fun j _ => by
                by_cases hj : RX i j = true
                · simp [hj]
                · simp [hj, blockMatGet_eq_zero X.1 (Bool.eq_false_iff.mpr hj)]
            rw [hflt, ← Finset.sum_filter]
            refine (Finset.sum_sigma (Finset.univ.filter fun j : Fin n => RX i j = true)
              (fun j => (Finset.univ : Finset (Fin (b j))))
              (fun s => blockMatGet X.1 i s.1 α s.2 * blockMatGet V s.1 w.1.1 s.2 w.2)).symm.trans ?_
            refine Finset.sum_bij
              (fun s hs => ⟨⟨s.1, (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2⟩, s.2⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun s₁ _ s₂ _ heq => by
                have h1 : s₁.1 = s₂.1 := congrArg (fun p : L i => p.1.1) heq
                rcases s₁ with ⟨j₁, β₁⟩; rcases s₂ with ⟨j₂, β₂⟩; dsimp at h1; subst h1
                have h2 : β₁ = β₂ := eq_of_heq (Sigma.mk.inj heq).2; subst h2; rfl)
              (fun p _ => ⟨⟨p.1.1, p.2⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.1.2⟩, Finset.mem_univ _⟩,
                by rcases p with ⟨⟨j, hj⟩, β⟩; rfl⟩)
              (fun s hs => by
                have hj : RX i s.1 = true := (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).1).2
                simp only [blockMatGet, hj, ↓reduceDIte])
          have hsum_eq : Matrix.vecMul x M q =
              ∑ j : Fin n, ∑ β : Fin (b j),
                blockMatGet X.1 i j α β * blockMatGet V j w.1.1 β w.2 := by
            rw [hR]; refine Finset.sum_congr rfl fun p _ => ?_
            have hMpq : M p q = blockMatGet V p.1.1 w.1.1 p.2 w.2 := by
              dsimp only [M, P]
              simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hφ]
              by_cases hrv : RV p.1.1 w.1.1 = true
              · simp only [blockMatGet, hrv, ↓reduceDIte, MvPolynomial.eval_X, V, Matrix.of_apply]
              · have hf : RV p.1.1 w.1.1 = false := Bool.eq_false_iff.mpr hrv
                simp only [blockMatGet, hf, Bool.false_eq_true, ↓reduceDIte, map_zero, Matrix.zero_apply]
            dsimp only [x]; rw [hMpq]
          rw [hsum_eq, h0]; rfl
    have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr (hv_i i)
    have hx0 : x = 0 := by
      have hmul := congrArg (fun u => Matrix.vecMul u M⁻¹) hvec
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv M hunit, Matrix.vecMul_one,
        Matrix.zero_vecMul] at hmul
      exact hmul
    exact congrFun hx0 ⟨⟨j₀, hij₀⟩, β₀⟩
  have hcard_dum : ∀ i : Fin n, Fintype.card (S_dum i) ≤ defn i := fun i => by
    let ψ : S_dum i → Fin (defn i) := fun q =>
      match h : φ i q.1 with
      | Sum.inr r => r
      | Sum.inl _ => False.elim (by obtain ⟨r, hr⟩ := q.2; rw [hr] at h; exact Sum.inr_ne_inl h)
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ heq
      obtain ⟨r₁, hr₁⟩ := q₁.2; obtain ⟨r₂, hr₂⟩ := q₂.2
      have h1 : ψ q₁ = r₁ := by
        dsimp only [ψ]; split <;> rename_i h
        · exact (Sum.inr_injective (hr₁.symm.trans h)).symm
        · exfalso; rw [hr₁] at h; exact Sum.inr_ne_inl h
      have h2 : ψ q₂ = r₂ := by
        dsimp only [ψ]; split <;> rename_i h
        · exact (Sum.inr_injective (hr₂.symm.trans h)).symm
        · exfalso; rw [hr₂] at h; exact Sum.inr_ne_inl h
      have hr : r₁ = r₂ := h1.symm.trans (heq.trans h2); subst hr
      exact Subtype.ext (hφ_inj i (hr₁.trans hr₂.symm))
    simpa using Fintype.card_le_of_injective ψ hψ_inj
  calc Module.finrank ℚ (LinearMap.ker (relRightMap RX RV GR a b d V))
      ≤ Module.finrank ℚ (∀ i : Fin n, Fin (a i) → S_dum i → ℚ) :=
          LinearMap.finrank_le_finrank_of_injective hΦ_inj
    _ = ∑ i : Fin n, a i * Fintype.card (S_dum i) := by simp [Module.finrank_pi_fintype]
    _ ≤ ∑ i : Fin n, a i * defn i :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (a i) (hcard_dum i)

/-- Real 4-partite Hall-deficit bound for any `FourCycleDiagIncl` relation tuple. -/
theorem four_partite_hall_deficit_bound {n : ℕ}
    (RU RX RV RW GLr GRr : Fin n → Fin n → Bool)
    (hIncl : FourCycleDiagIncl RU RX RV RW GLr GRr)
    (a b c d : Fin n → ℝ)
    (ha : ∀ i : Fin n, 0 ≤ a i) (hb : ∀ i : Fin n, 0 ≤ b i)
    (hc : ∀ i : Fin n, 0 ≤ c i) (hd : ∀ i : Fin n, 0 ≤ d i) :
    relMass RX a b + relMass RW d c - relMass GLr c b - relMass GRr a d ≤
      (∑ i : Fin n, a i * relRightHallDeficit RX RV GRr i b d) +
      (∑ i : Fin n, d i * relRightHallDeficit RW RU (fun x y => GRr y x) i c a) := by
  have hrat : ∀ (aq bq cq dq : Fin n → ℚ),
      (∀ i, 0 ≤ aq i) → (∀ i, 0 ≤ bq i) → (∀ i, 0 ≤ cq i) → (∀ i, 0 ≤ dq i) →
      let defQ (R1 R2 R3 : Fin n → Fin n → Bool) (i : Fin n) (u v : Fin n → ℚ) : ℚ :=
        (Finset.univ.filter fun j => R1 i j = true).powerset.sup'
          ⟨∅, Finset.empty_mem_powerset _⟩
          fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k)
      (∑ i : Fin n, ∑ j : Fin n, if RX i j = true then aq i * bq j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if RW i j = true then dq i * cq j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if GLr i j = true then cq i * bq j else 0) -
      (∑ i : Fin n, ∑ j : Fin n, if GRr i j = true then aq i * dq j else 0) ≤
      (∑ i : Fin n, aq i * defQ RX RV GRr i bq dq) +
      (∑ i : Fin n, dq i * defQ RW RU (fun x y => GRr y x) i cq aq) := by
    intro aq bq cq dq haq hbq hcq hdq defQ
    let L : ℕ := (∏ i : Fin n, (aq i).den) * (∏ i : Fin n, (bq i).den) *
        (∏ i : Fin n, (cq i).den) * (∏ i : Fin n, (dq i).den)
    have hL_pos : 0 < L := by
      refine Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ?_ ?_) ?_) ?_ <;>
        exact Finset.prod_pos fun i _ => by positivity
    have hL_qpos : (0 : ℚ) < (L : ℚ) := by exact_mod_cast hL_pos
    have ha_dvd : ∀ i, (aq i).den ∣ L := fun i =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (aq k).den) (Finset.mem_univ i))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have hb_dvd : ∀ i, (bq i).den ∣ L := fun i =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (bq k).den) (Finset.mem_univ i))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have hc_dvd : ∀ i, (cq i).den ∣ L := fun i =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (cq k).den) (Finset.mem_univ i))
        (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have hd_dvd : ∀ i, (dq i).den ∣ L := fun i =>
      dvd_trans (Finset.dvd_prod_of_mem (fun k : Fin n => (dq k).den) (Finset.mem_univ i))
        (dvd_mul_left _ _)
    let scale (u : Fin n → ℚ) (i : Fin n) : ℕ := (u i).num.toNat * (L / (u i).den)
    have hscale_cast : ∀ (u : Fin n → ℚ), (∀ i, 0 ≤ u i) → (∀ i, (u i).den ∣ L) →
        ∀ i : Fin n, (scale u i : ℚ) = (L : ℚ) * u i := fun u hu hdvd i => by
      have hnn : 0 ≤ (u i).num := Rat.num_nonneg.mpr (hu i)
      have hnum : ((u i).num.toNat : ℚ) = ((u i).num : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hnn
      have hd_mul : ((L / (u i).den : ℕ) : ℚ) * ((u i).den : ℚ) = (L : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel (hdvd i)
      have hq_mul : ((u i).den : ℚ) * u i = ((u i).num : ℚ) := by
        have hne : ((u i).den : ℚ) ≠ 0 := by exact_mod_cast (u i).den_ne_zero
        have h := Rat.num_div_den (u i); rw [div_eq_iff hne] at h; exact (mul_comm _ _).trans h.symm
      calc (scale u i : ℚ) = ((u i).num : ℚ) * ((L / (u i).den : ℕ) : ℚ) := by push_cast [scale]; rw [hnum]
        _ = (((u i).den : ℚ) * u i) * ((L / (u i).den : ℕ) : ℚ) := by rw [hq_mul]
        _ = (((L / (u i).den : ℕ) : ℚ) * ((u i).den : ℚ)) * u i := by ring
        _ = (L : ℚ) * u i := by rw [hd_mul]
    let an := scale aq; let bn := scale bq; let cn := scale cq; let dn := scale dq
    obtain ⟨V, hV⟩ := exists_hall_deficit_relRightMap RX RV GRr bn dn
    obtain ⟨U, hU⟩ := exists_hall_deficit_relRightMap RW RU (fun x y => GRr y x) cn an
    have hk1 : Module.finrank ℚ (LinearMap.ker (relStackedMap RU RX RV GLr GRr an bn cn dn U V)) ≤
        ∑ i : Fin n, an i * relRightHallDeficitNat RX RV GRr i bn dn := by
      have hle : LinearMap.ker (relStackedMap RU RX RV GLr GRr an bn cn dn U V) ≤
          LinearMap.ker (relRightMap RX RV GRr an bn dn V) :=
        fun X hX => show (relStackedMap RU RX RV GLr GRr an bn cn dn U V X).2 = 0 from
          congrArg Prod.snd hX
      exact (Submodule.finrank_mono hle).trans (hV an)
    have hk2 : Module.finrank ℚ (LinearMap.ker
          (relStackedMap RV RW RU (fun x y => GLr y x) (fun x y => GRr y x) dn cn bn an V U)) ≤
        ∑ i : Fin n, dn i * relRightHallDeficitNat RW RU (fun x y => GRr y x) i cn an := by
      have hle : LinearMap.ker
            (relStackedMap RV RW RU (fun x y => GLr y x) (fun x y => GRr y x) dn cn bn an V U) ≤
          LinearMap.ker (relRightMap RW RU (fun x y => GRr y x) dn cn an U) :=
        fun X hX => show (relStackedMap RV RW RU (fun x y => GLr y x) (fun x y => GRr y x)
          dn cn bn an V U X).2 = 0 from congrArg Prod.snd hX
      exact (Submodule.finrank_mono hle).trans (hU dn)
    have hcoh := four_partite_relation_complex_exact_cohomology
      RU RX RV RW GLr GRr hIncl an bn cn dn U V
    have hchi := hcoh.2.2
    have hnat :
        (∑ i : Fin n, ∑ j : Fin n, if RX i j = true then an i * bn j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if RW i j = true then dn i * cn j else 0) ≤
        (∑ i : Fin n, ∑ j : Fin n, if GLr i j = true then cn i * bn j else 0) +
        (∑ i : Fin n, ∑ j : Fin n, if GRr i j = true then an i * dn j else 0) +
        (∑ i : Fin n, an i * relRightHallDeficitNat RX RV GRr i bn dn) +
        (∑ i : Fin n, dn i * relRightHallDeficitNat RW RU (fun x y => GRr y x) i cn an) := by omega
    have hQ :
        ((∑ i : Fin n, ∑ j : Fin n, if RX i j = true then an i * bn j else 0 : ℕ) : ℚ) +
        ((∑ i : Fin n, ∑ j : Fin n, if RW i j = true then dn i * cn j else 0 : ℕ) : ℚ) ≤
        ((∑ i : Fin n, ∑ j : Fin n, if GLr i j = true then cn i * bn j else 0 : ℕ) : ℚ) +
        ((∑ i : Fin n, ∑ j : Fin n, if GRr i j = true then an i * dn j else 0 : ℕ) : ℚ) +
        ((∑ i : Fin n, an i * relRightHallDeficitNat RX RV GRr i bn dn : ℕ) : ℚ) +
        ((∑ i : Fin n, dn i * relRightHallDeficitNat RW RU (fun x y => GRr y x) i cn an : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hdef_le : ∀ (R1 R2 R3 : Fin n → Fin n → Bool) (u v : Fin n → ℚ),
        (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, (u i).den ∣ L) → (∀ i, (v i).den ∣ L) →
        ∀ i : Fin n, (relRightHallDeficitNat R1 R2 R3 i (scale u) (scale v) : ℚ) ≤
          (L : ℚ) * defQ R1 R2 R3 i u v := fun R1 R2 R3 u v hu hv hdu hdv i => by
      have hnonneg : (0 : ℚ) ≤ defQ R1 R2 R3 i u v := by
        have h := Finset.le_sup' (f := fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k))
          (Finset.empty_mem_powerset (Finset.univ.filter fun j => R1 i j = true))
        have hg : relOut R2 R3 i ∅ = ∅ := by simp [relOut]
        rw [hg, Finset.sum_empty, Finset.sum_empty, sub_self] at h; exact h
      obtain ⟨S, hS_mem, hS_eq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun S => (∑ j ∈ S, scale u j) - (∑ k ∈ relOut R2 R3 i S, scale v k))
      change (relRightHallDeficitNat R1 R2 R3 i (scale u) (scale v) : ℚ) ≤ _
      dsimp only [relRightHallDeficitNat]; rw [hS_eq]
      by_cases hle : ∑ j ∈ S, scale u j ≤ ∑ k ∈ relOut R2 R3 i S, scale v k
      · rw [Nat.sub_eq_zero_of_le hle, Nat.cast_zero]; exact mul_nonneg (le_of_lt hL_qpos) hnonneg
      · push Not at hle
        rw [Nat.cast_sub (le_of_lt hle)]; push_cast
        simp_rw [hscale_cast u hu hdu, hscale_cast v hv hdv, ← Finset.mul_sum, ← mul_sub]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun T => (∑ j ∈ T, u j) - (∑ k ∈ relOut R2 R3 i T, v k)) hS_mem)
          (le_of_lt hL_qpos)
    have hcast_prod : ∀ (R : Fin n → Fin n → Bool) (u v : Fin n → ℚ)
        (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hdu : ∀ i, (u i).den ∣ L) (hdv : ∀ i, (v i).den ∣ L),
        ((∑ i : Fin n, ∑ j : Fin n, if R i j = true then scale u i * scale v j else 0 : ℕ) : ℚ) =
        (L : ℚ) ^ 2 * ∑ i : Fin n, ∑ j : Fin n, if R i j = true then u i * v j else 0 :=
      fun R u v hu hv hdu hdv => by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : R i j = true <;> simp [h, hscale_cast u hu hdu i, hscale_cast v hv hdv j]; ring
    rw [hcast_prod RX aq bq haq hbq ha_dvd hb_dvd,
        hcast_prod RW dq cq hdq hcq hd_dvd hc_dvd,
        hcast_prod GLr cq bq hcq hbq hc_dvd hb_dvd,
        hcast_prod GRr aq dq haq hdq ha_dvd hd_dvd] at hQ
    have hD1 : ((∑ i : Fin n, an i * relRightHallDeficitNat RX RV GRr i bn dn : ℕ) : ℚ) ≤
        (L : ℚ) ^ 2 * ∑ i : Fin n, aq i * defQ RX RV GRr i bq dq := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [hscale_cast aq haq ha_dvd i]
      calc (L : ℚ) * aq i * (relRightHallDeficitNat RX RV GRr i bn dn : ℚ)
          ≤ (L : ℚ) * aq i * ((L : ℚ) * defQ RX RV GRr i bq dq) :=
              mul_le_mul_of_nonneg_left (hdef_le RX RV GRr bq dq hbq hdq hb_dvd hd_dvd i)
                (mul_nonneg (le_of_lt hL_qpos) (haq i))
        _ = (L : ℚ) ^ 2 * (aq i * defQ RX RV GRr i bq dq) := by ring
    have hD2 : ((∑ i : Fin n, dn i * relRightHallDeficitNat RW RU (fun x y => GRr y x) i cn an : ℕ) : ℚ) ≤
        (L : ℚ) ^ 2 * ∑ i : Fin n, dq i * defQ RW RU (fun x y => GRr y x) i cq aq := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
      rw [hscale_cast dq hdq hd_dvd i]
      calc (L : ℚ) * dq i * (relRightHallDeficitNat RW RU (fun x y => GRr y x) i cn an : ℚ)
          ≤ (L : ℚ) * dq i * ((L : ℚ) * defQ RW RU (fun x y => GRr y x) i cq aq) :=
              mul_le_mul_of_nonneg_left (hdef_le RW RU (fun x y => GRr y x) cq aq hcq haq hc_dvd ha_dvd i)
                (mul_nonneg (le_of_lt hL_qpos) (hdq i))
        _ = (L : ℚ) ^ 2 * (dq i * defQ RW RU (fun x y => GRr y x) i cq aq) := by ring
    have hL2_pos : (0 : ℚ) < (L : ℚ) ^ 2 := by positivity
    nlinarith [hQ, hD1, hD2, hL2_pos]
  -- Pass from `ℚ` to `ℝ` via upper rational approximations
  have happrox : ∀ (u : Fin n → ℝ), (∀ i, 0 ≤ u i) → ∀ m : ℕ,
      ∃ q : Fin n → ℚ, (∀ i, 0 ≤ q i) ∧ ∀ i, u i ≤ (q i : ℝ) ∧ (q i : ℝ) ≤ u i + 1 / ((m : ℝ) + 1) :=
    fun u hu m => by
      have hex : ∀ i : Fin n, ∃ q : ℚ, u i < (q : ℝ) ∧ (q : ℝ) < u i + 1 / ((m : ℝ) + 1) :=
        fun i => exists_rat_btwn (lt_add_of_pos_right (u i) (by positivity))
      choose q hlo hhi using hex
      refine ⟨q, fun i => ?_, fun i => ⟨le_of_lt (hlo i), le_of_lt (hhi i)⟩⟩
      have : (0 : ℝ) ≤ (q i : ℝ) := le_trans (hu i) (le_of_lt (hlo i))
      exact_mod_cast this
  choose aq haq_nn haq_err using happrox a ha
  choose bq hbq_nn hbq_err using happrox b hb
  choose cq hcq_nn hcq_err using happrox c hc
  choose dq hdq_nn hdq_err using happrox d hd
  have hε_lim : Filter.Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hlim : ∀ (u : Fin n → ℝ) (uq : ℕ → Fin n → ℚ),
      (∀ m i, u i ≤ (uq m i : ℝ) ∧ (uq m i : ℝ) ≤ u i + 1 / ((m : ℝ) + 1)) →
      ∀ i : Fin n, Filter.Tendsto (fun m => (uq m i : ℝ)) Filter.atTop (nhds (u i)) :=
    fun u uq herr i => by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hε_lim
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(herr m i).1])]
      linarith [(herr m i).2]
  have halim := hlim a aq haq_err
  have hblim := hlim b bq hbq_err
  have hclim := hlim c cq hcq_err
  have hdlim := hlim d dq hdq_err
  have hprod_lim : ∀ (R : Fin n → Fin n → Bool) (u v : Fin n → ℝ) (uq vq : ℕ → Fin n → ℚ),
      (∀ i, Filter.Tendsto (fun m => (uq m i : ℝ)) Filter.atTop (nhds (u i))) →
      (∀ i, Filter.Tendsto (fun m => (vq m i : ℝ)) Filter.atTop (nhds (v i))) →
      Filter.Tendsto (fun m => relMass R (fun i => (uq m i : ℝ)) (fun i => (vq m i : ℝ)))
        Filter.atTop (nhds (relMass R u v)) :=
    fun R u v uq vq hu hv =>
      tendsto_finsetSum Finset.univ fun i _ =>
        tendsto_finsetSum Finset.univ fun j _ => by
          by_cases h : R i j = true <;> simp [h]
          exact (hu i).mul (hv j)
  have hLHS_lim :=
    (((hprod_lim RX a b aq bq halim hblim).add
      (hprod_lim RW d c dq cq hdlim hclim)).sub
      (hprod_lim GLr c b cq bq hclim hblim)).sub
      (hprod_lim GRr a d aq dq halim hdlim)
  have hdef_up : ∀ (R1 R2 R3 : Fin n → Fin n → Bool) (u v : Fin n → ℝ) (uq vq : Fin n → ℚ) (ε : ℝ),
      0 ≤ ε → (∀ i, u i ≤ (uq i : ℝ) ∧ (uq i : ℝ) ≤ u i + ε) →
      (∀ i, v i ≤ (vq i : ℝ) ∧ (vq i : ℝ) ≤ v i + ε) →
      ∀ i : Fin n, relRightHallDeficit R1 R2 R3 i (fun j => (uq j : ℝ)) (fun k => (vq k : ℝ)) ≤
        relRightHallDeficit R1 R2 R3 i u v + (n : ℝ) * ε :=
    fun R1 R2 R3 u v uq vq ε hε hu hv i => by
      refine Finset.sup'_le _ _ fun S hS => ?_
      have h1 : ∑ j ∈ S, (uq j : ℝ) ≤ (∑ j ∈ S, u j) + (S.card : ℝ) * ε := by
        calc ∑ j ∈ S, (uq j : ℝ) ≤ ∑ j ∈ S, (u j + ε) := Finset.sum_le_sum fun j _ => (hu j).2
          _ = (∑ j ∈ S, u j) + (S.card : ℝ) * ε := by simp [Finset.sum_add_distrib]
      have h2 : ∑ k ∈ relOut R2 R3 i S, v k ≤ ∑ k ∈ relOut R2 R3 i S, (vq k : ℝ) :=
        Finset.sum_le_sum fun k _ => (hv k).1
      have hSc : (S.card : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ S).trans (by simp)
      have hle := le_relRightHallDeficit R1 R2 R3 i u v (Finset.mem_powerset.mp hS)
      nlinarith
  have hdefQ_cast : ∀ (R1 R2 R3 : Fin n → Fin n → Bool) (u v : Fin n → ℚ) (i : Fin n),
      (((Finset.univ.filter fun j => R1 i j = true).powerset.sup'
          ⟨∅, Finset.empty_mem_powerset _⟩
          fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k) : ℚ) : ℝ) =
      relRightHallDeficit R1 R2 R3 i (fun j => (u j : ℝ)) (fun k => (v k : ℝ)) := by
    intro R1 R2 R3 u v i
    apply le_antisymm
    · obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' ⟨∅, Finset.empty_mem_powerset _⟩
        (fun S => (∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k))
      rw [hEq]; push_cast
      exact le_relRightHallDeficit R1 R2 R3 i _ _ (Finset.mem_powerset.mp hS)
    · refine Finset.sup'_le _ _ fun S hS => ?_
      have hle : (∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k) ≤
          (Finset.univ.filter fun j => R1 i j = true).powerset.sup'
            ⟨∅, Finset.empty_mem_powerset _⟩
            fun T => (∑ j ∈ T, u j) - (∑ k ∈ relOut R2 R3 i T, v k) :=
        Finset.le_sup' (f := fun T => (∑ j ∈ T, u j) - (∑ k ∈ relOut R2 R3 i T, v k)) hS
      have hleR : (((∑ j ∈ S, u j) - (∑ k ∈ relOut R2 R3 i S, v k) : ℚ) : ℝ) ≤
          (((Finset.univ.filter fun j => R1 i j = true).powerset.sup'
            ⟨∅, Finset.empty_mem_powerset _⟩
            fun T => (∑ j ∈ T, u j) - (∑ k ∈ relOut R2 R3 i T, v k) : ℚ) : ℝ) :=
        (Rat.cast_le (K := ℝ)).mpr hle
      simpa using hleR
  have hstep : ∀ m : ℕ,
      relMass RX (fun i => (aq m i : ℝ)) (fun i => (bq m i : ℝ)) +
      relMass RW (fun i => (dq m i : ℝ)) (fun i => (cq m i : ℝ)) -
      relMass GLr (fun i => (cq m i : ℝ)) (fun i => (bq m i : ℝ)) -
      relMass GRr (fun i => (aq m i : ℝ)) (fun i => (dq m i : ℝ)) ≤
      (∑ i : Fin n, (aq m i : ℝ) * (relRightHallDeficit RX RV GRr i b d + (n : ℝ) * (1 / ((m : ℝ) + 1)))) +
      (∑ i : Fin n, (dq m i : ℝ) * (relRightHallDeficit RW RU (fun x y => GRr y x) i c a + (n : ℝ) * (1 / ((m : ℝ) + 1)))) :=
    fun m => by
      have hq := hrat (aq m) (bq m) (cq m) (dq m) (haq_nn m) (hbq_nn m) (hcq_nn m) (hdq_nn m)
      have hqR :
          relMass RX (fun i => (aq m i : ℝ)) (fun i => (bq m i : ℝ)) +
          relMass RW (fun i => (dq m i : ℝ)) (fun i => (cq m i : ℝ)) -
          relMass GLr (fun i => (cq m i : ℝ)) (fun i => (bq m i : ℝ)) -
          relMass GRr (fun i => (aq m i : ℝ)) (fun i => (dq m i : ℝ)) ≤
          (∑ i : Fin n, (aq m i : ℝ) *
            relRightHallDeficit RX RV GRr i (fun j => (bq m j : ℝ)) (fun k => (dq m k : ℝ))) +
          (∑ i : Fin n, (dq m i : ℝ) *
            relRightHallDeficit RW RU (fun x y => GRr y x) i
              (fun j => (cq m j : ℝ)) (fun k => (aq m k : ℝ))) := by
        have hcast : ((∑ i : Fin n, ∑ j : Fin n, if RX i j = true then aq m i * bq m j else 0) +
            (∑ i : Fin n, ∑ j : Fin n, if RW i j = true then dq m i * cq m j else 0) -
            (∑ i : Fin n, ∑ j : Fin n, if GLr i j = true then cq m i * bq m j else 0) -
            (∑ i : Fin n, ∑ j : Fin n, if GRr i j = true then aq m i * dq m j else 0) : ℚ) ≤
            ((∑ i : Fin n, aq m i * _) + (∑ i : Fin n, dq m i * _)) := hq
        have hc : _ ≤ _ := (Rat.cast_le (K := ℝ)).mpr hcast
        have hmass_cast : ∀ (R : Fin n → Fin n → Bool) (u v : Fin n → ℚ),
            ((∑ i : Fin n, ∑ j : Fin n, if R i j = true then u i * v j else 0 : ℚ) : ℝ) =
            relMass R (fun i => (u i : ℝ)) (fun j => (v j : ℝ)) := fun R u v => by
          dsimp only [relMass]; push_cast
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
            by_cases h : R i j = true <;> simp [h]
        simp only [Rat.cast_sub, Rat.cast_add, hmass_cast] at hc
        simp only [Rat.cast_sum, Rat.cast_mul, hdefQ_cast] at hc
        exact hc
      refine hqR.trans (add_le_add ?_ ?_)
      · exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (hdef_up RX RV GRr b d (bq m) (dq m) _ (by positivity) (hbq_err m) (hdq_err m) i)
            (by exact_mod_cast haq_nn m i)
      · exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (hdef_up RW RU (fun x y => GRr y x) c a (cq m) (aq m) _ (by positivity) (hcq_err m) (haq_err m) i)
            (by exact_mod_cast hdq_nn m i)
  have hRHS_lim : Filter.Tendsto (fun m : ℕ =>
      (∑ i : Fin n, (aq m i : ℝ) * (relRightHallDeficit RX RV GRr i b d + (n : ℝ) * (1 / ((m : ℝ) + 1)))) +
      (∑ i : Fin n, (dq m i : ℝ) * (relRightHallDeficit RW RU (fun x y => GRr y x) i c a + (n : ℝ) * (1 / ((m : ℝ) + 1)))))
      Filter.atTop
      (nhds ((∑ i : Fin n, a i * relRightHallDeficit RX RV GRr i b d) +
             (∑ i : Fin n, d i * relRightHallDeficit RW RU (fun x y => GRr y x) i c a))) := by
    refine Filter.Tendsto.add ?_ ?_
    · refine tendsto_finsetSum Finset.univ fun i _ => (halim i).mul ?_
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
    · refine tendsto_finsetSum Finset.univ fun i _ => (hdlim i).mul ?_
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hε_lim)
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Filter.Eventually.of_forall hstep)

/-- Left balanced middle-gap relation `G_L` of `P_q^•`: gaps with forward dist `> ⌊q/2⌋` and
    backward dist `> ⌊(q-1)/2⌋`. -/
def OrientedDigraph.balGapL {n : ℕ} (D : OrientedDigraph n) (q : ℕ) (u v : Fin n) : Bool :=
  D.isGap u v && !D.cumBall (q / 2) u v && !D.cumBall ((q - 1) / 2) v u

/-- Right balanced middle-gap relation `G_R = G_Lᵀ` of `P_q^•`. -/
def OrientedDigraph.balGapR {n : ℕ} (D : OrientedDigraph n) (q : ℕ) (u v : Fin n) : Bool :=
  D.balGapL q v u

/-- Balanced middle-gap 4-cycle diagonal inclusion for `P_q^•` (`q ≥ 3`). -/
theorem balanced_middle_gap_fourCycleDiagIncl {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) :
    FourCycleDiagIncl (D.cumBall (q / 2)) D.adj (D.cumBall ((q - 1) / 2)) D.adj
      (D.balGapL q) (D.balGapR q) := by
  have haux : ∀ (u0 u1 u2 u3 : Fin n) (a b : ℕ),
      1 ≤ a → a ≤ q / 2 → 1 ≤ b → b ≤ (q - 1) / 2 →
      D.hasWalk a u0 u1 → D.adj u1 u2 = true → D.hasWalk b u2 u3 → D.adj u3 u0 = true →
      D.balGapL q u0 u2 = true := fun u0 u1 u2 u3 a b ha1 har hb1 hbs h01 h12 h23 h30 => by
    have hw02 : D.hasWalk (a + 1) u0 u2 := D.hasWalk_trans h01 ⟨u2, h12, rfl⟩
    have hw20 : D.hasWalk (b + 1) u2 u0 := D.hasWalk_trans h23 ⟨u0, h30, rfl⟩
    simp only [OrientedDigraph.balGapL, Bool.and_eq_true, Bool.not_eq_true',
      D.isGap_eq_true_iff]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro h; subst h; exact hno ⟨a + 1, by omega, by omega, u0, hw02⟩
    · cases h : D.adj u0 u2
      · rfl
      · exact absurd ⟨1 + (b + 1), by omega, by omega, u0, D.hasWalk_trans ⟨u2, h, rfl⟩ hw20⟩ hno
    · cases h : D.adj u2 u0
      · rfl
      · exact absurd ⟨(a + 1) + 1, by omega, by omega, u0, D.hasWalk_trans hw02 ⟨u0, h, rfl⟩⟩ hno
    · cases hc : D.cumBall (q / 2) u0 u2
      · rfl
      · obtain ⟨m, hm1, hmr, hwm⟩ := (D.cumBall_eq_true_iff _ _ _).mp hc
        exact absurd ⟨m + (b + 1), by omega, by omega, u0, D.hasWalk_trans hwm hw20⟩ hno
    · cases hc : D.cumBall ((q - 1) / 2) u2 u0
      · rfl
      · obtain ⟨m, hm1, hms, hwm⟩ := (D.cumBall_eq_true_iff _ _ _).mp hc
        exact absurd ⟨(a + 1) + m, by omega, by omega, u0, D.hasWalk_trans hw02 hwm⟩ hno
  intro u0 u1 u2 u3 h01 h12 h23 h30
  obtain ⟨a, ha1, har, hwa⟩ := (D.cumBall_eq_true_iff _ _ _).mp h01
  obtain ⟨b, hb1, hbs, hwb⟩ := (D.cumBall_eq_true_iff _ _ _).mp h23
  refine ⟨haux u0 u1 u2 u3 a b ha1 har hb1 hbs hwa h12 hwb h30, ?_⟩
  have hw31 : D.hasWalk (a + 1) u3 u1 := by
    simpa [Nat.add_comm] using D.hasWalk_trans (show D.hasWalk 1 u3 u0 from ⟨u0, h30, rfl⟩) hwa
  have hw13 : D.hasWalk (b + 1) u1 u3 := by
    simpa [Nat.add_comm] using D.hasWalk_trans (show D.hasWalk 1 u1 u2 from ⟨u2, h12, rfl⟩) hwb
  change D.balGapL q u3 u1 = true
  simp only [OrientedDigraph.balGapL, Bool.and_eq_true, Bool.not_eq_true',
    D.isGap_eq_true_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro h; subst h; exact hno ⟨a + 1, by omega, by omega, u3, hw31⟩
  · cases h : D.adj u3 u1
    · rfl
    · exact absurd ⟨1 + (b + 1), by omega, by omega, u3, D.hasWalk_trans ⟨u1, h, rfl⟩ hw13⟩ hno
  · cases h : D.adj u1 u3
    · rfl
    · exact absurd ⟨(a + 1) + 1, by omega, by omega, u3, D.hasWalk_trans hw31 ⟨u3, h, rfl⟩⟩ hno
  · cases hc : D.cumBall (q / 2) u3 u1
    · rfl
    · obtain ⟨m, hm1, hmr, hwm⟩ := (D.cumBall_eq_true_iff _ _ _).mp hc
      exact absurd ⟨m + (b + 1), by omega, by omega, u3, D.hasWalk_trans hwm hw13⟩ hno
  · cases hc : D.cumBall ((q - 1) / 2) u1 u3
    · rfl
    · obtain ⟨m, hm1, hms, hwm⟩ := (D.cumBall_eq_true_iff _ _ _).mp hc
      exact absurd ⟨(a + 1) + m, by omega, by omega, u3, D.hasWalk_trans hw31 hwm⟩ hno

/-- Exact disjoint partition of ordered gap mass into `balGapR q`, `D_2..D_s`, and `D_2ᵀ..D_rᵀ`. -/
theorem balanced_middle_gap_partition {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe q) (x : Fin n → ℝ) :
    relMass D.isGap x x =
      relMass (D.balGapR q) x x +
      (∑ j ∈ Finset.Icc 2 ((q - 1) / 2), relMass (D.distStratum j) x x) +
      (∑ j ∈ Finset.Icc 2 (q / 2), relMass (D.distStratum j) x x) := by
  obtain ⟨hgap, hdisj⟩ := distStratum_disjoint_of_noCycleLe hq D hno
  set r := q / 2; set s := (q - 1) / 2
  have hpt : ∀ u v : Fin n,
      (if D.isGap u v = true then x u * x v else 0) =
      (if D.balGapL q u v = true then x u * x v else 0) +
      (∑ j ∈ Finset.Icc 2 r, if D.distStratum j u v = true then x u * x v else 0) +
      (∑ j ∈ Finset.Icc 2 s, if D.distStratum j v u = true then x u * x v else 0) := fun u v => by
    by_cases hg : D.isGap u v = true
    · obtain ⟨huv, hadj1, hadj2⟩ := (D.isGap_eq_true_iff u v).mp hg
      have hcb_iff : ∀ L : ℕ, L < q → (D.cumBall L u v = true ↔
          ∃ j ∈ Finset.Icc 2 L, D.distStratum j u v = true) := fun L hL => by
        rw [D.cumBall_eq_true_iff]
        constructor
        · rintro ⟨m, hm1, hmL, hwm⟩
          obtain ⟨j, hj1, hjm, hjstr⟩ := exists_distStratum_of_hasWalk hwm huv
          have hj2 : 2 ≤ j := by
            by_contra hlt
            have hj_eq : j = 1 := by omega
            rw [hj_eq, D.distStratum_one_eq_adj, hadj1] at hjstr
            exact Bool.false_ne_true hjstr
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj2, by omega⟩, hjstr⟩
        · rintro ⟨j, hj, hjstr⟩
          obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
          exact ⟨j, by omega, hjL, ((D.distStratum_eq_true_iff j u v).mp hjstr).1⟩
      have hcb_iff' : ∀ L : ℕ, L < q → (D.cumBall L v u = true ↔
          ∃ j ∈ Finset.Icc 2 L, D.distStratum j v u = true) := fun L hL => by
        rw [D.cumBall_eq_true_iff]
        constructor
        · rintro ⟨m, hm1, hmL, hwm⟩
          obtain ⟨j, hj1, hjm, hjstr⟩ := exists_distStratum_of_hasWalk hwm huv.symm
          have hj2 : 2 ≤ j := by
            by_contra hlt
            have hj_eq : j = 1 := by omega
            rw [hj_eq, D.distStratum_one_eq_adj, hadj2] at hjstr
            exact Bool.false_ne_true hjstr
          exact ⟨j, Finset.mem_Icc.mpr ⟨hj2, by omega⟩, hjstr⟩
        · rintro ⟨j, hj, hjstr⟩
          obtain ⟨hj2, hjL⟩ := Finset.mem_Icc.mp hj
          exact ⟨j, by omega, hjL, ((D.distStratum_eq_true_iff j v u).mp hjstr).1⟩
      have hnot_both : ¬(D.cumBall r u v = true ∧ D.cumBall s v u = true) := by
        rintro ⟨h1, h2⟩
        obtain ⟨m1, hm1, hmr, hw1⟩ := (D.cumBall_eq_true_iff _ _ _).mp h1
        obtain ⟨m2, hm2, hms, hw2⟩ := (D.cumBall_eq_true_iff _ _ _).mp h2
        exact hno ⟨m1 + m2, by omega, by omega, u, D.hasWalk_trans hw1 hw2⟩
      by_cases h1 : D.cumBall r u v = true
      · have h2 : D.cumBall s v u = false := Bool.eq_false_iff.mpr fun h2 => hnot_both ⟨h1, h2⟩
        have hbl : D.balGapL q u v = false := by
          dsimp only [OrientedDigraph.balGapL]
          change (D.isGap u v && !D.cumBall r u v && !D.cumBall s v u) = false
          rw [h1]; simp
        obtain ⟨j0, hj0, hstr0⟩ := (hcb_iff r (by omega)).mp h1
        have hs1 : (∑ j ∈ Finset.Icc 2 r, if D.distStratum j u v = true then x u * x v else 0) = x u * x v := by
          rw [Finset.sum_eq_single j0]
          · simp [hstr0]
          · intro j _ hne; simp [hdisj j0 j hne.symm u v hstr0]
          · intro h; exact absurd hj0 h
        have hs2 : (∑ j ∈ Finset.Icc 2 s, if D.distStratum j v u = true then x u * x v else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            by_cases ht : D.distStratum j v u = true
            · exact absurd (h2.symm.trans ((hcb_iff' s (by omega)).mpr ⟨j, hj, ht⟩)) Bool.false_ne_true
            · simp [ht]
        simp [hg, hbl, hs1, hs2]
      · have h1f : D.cumBall r u v = false := Bool.eq_false_iff.mpr h1
        have hs1 : (∑ j ∈ Finset.Icc 2 r, if D.distStratum j u v = true then x u * x v else 0) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            by_cases ht : D.distStratum j u v = true
            · exact absurd ((hcb_iff r (by omega)).mpr ⟨j, hj, ht⟩) h1
            · simp [ht]
        by_cases h2 : D.cumBall s v u = true
        · have hbl : D.balGapL q u v = false := by
            dsimp only [OrientedDigraph.balGapL]
            change (D.isGap u v && !D.cumBall r u v && !D.cumBall s v u) = false
            rw [h2]; simp
          obtain ⟨j0, hj0, hstr0⟩ := (hcb_iff' s (by omega)).mp h2
          have hs2 : (∑ j ∈ Finset.Icc 2 s, if D.distStratum j v u = true then x u * x v else 0) = x u * x v := by
            rw [Finset.sum_eq_single j0]
            · simp [hstr0]
            · intro j _ hne; simp [hdisj j0 j hne.symm v u hstr0]
            · intro h; exact absurd hj0 h
          simp [hg, hbl, hs1, hs2]
        · have h2f : D.cumBall s v u = false := Bool.eq_false_iff.mpr h2
          have hbl : D.balGapL q u v = true := by
            dsimp only [OrientedDigraph.balGapL]
            change (D.isGap u v && !D.cumBall r u v && !D.cumBall s v u) = true
            rw [hg, h1f, h2f]; rfl
          have hs2 : (∑ j ∈ Finset.Icc 2 s, if D.distStratum j v u = true then x u * x v else 0) = 0 :=
            Finset.sum_eq_zero fun j hj => by
              by_cases ht : D.distStratum j v u = true
              · exact absurd ((hcb_iff' s (by omega)).mpr ⟨j, hj, ht⟩) h2
              · simp [ht]
          simp [hg, hbl, hs1, hs2]
    · have hgf : D.isGap u v = false := Bool.eq_false_iff.mpr hg
      have hbl : D.balGapL q u v = false := by simp [OrientedDigraph.balGapL, hgf]
      have hs1 : (∑ j ∈ Finset.Icc 2 r, if D.distStratum j u v = true then x u * x v else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          have hf : D.distStratum j u v = false := by
            rw [Bool.eq_false_iff]; intro ht; exact hg (hgap j h1 (by omega) u v ht)
          simp [hf]
      have hs2 : (∑ j ∈ Finset.Icc 2 s, if D.distStratum j v u = true then x u * x v else 0) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
          have hf : D.distStratum j v u = false := by
            rw [Bool.eq_false_iff]; intro ht
            exact hg (by rw [D.isGap_symm]; exact hgap j h1 (by omega) v u ht)
          simp [hf]
      simp [hgf, hbl, hs1, hs2]
  have hsymL : relMass (D.balGapL q) x x = relMass (D.balGapR q) x x := by
    dsimp only [relMass, OrientedDigraph.balGapR]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
      by_cases h : D.balGapL q v u = true <;> simp [h, mul_comm]
  have hswapR : ∀ L : ℕ,
      (∑ u : Fin n, ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 L,
        if D.distStratum j u v = true then x u * x v else 0) =
      ∑ j ∈ Finset.Icc 2 L, relMass (D.distStratum j) x x := fun L => by
    dsimp only [relMass]; rw [Finset.sum_comm]
    calc ∑ v : Fin n, ∑ u : Fin n, ∑ j ∈ Finset.Icc 2 L,
            (if D.distStratum j u v = true then x u * x v else 0)
        = ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 L, ∑ u : Fin n,
            (if D.distStratum j u v = true then x u * x v else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 2 L, ∑ v : Fin n, ∑ u : Fin n,
            (if D.distStratum j u v = true then x u * x v else 0) := Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 2 L, ∑ u : Fin n, ∑ v : Fin n,
            (if D.distStratum j u v = true then x u * x v else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hswapS : (∑ u : Fin n, ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 s,
        if D.distStratum j v u = true then x u * x v else 0) =
      ∑ j ∈ Finset.Icc 2 s, relMass (D.distStratum j) x x := by
    calc _ = ∑ u : Fin n, ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 s,
            (if D.distStratum j v u = true then x v * x u else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ =>
              Finset.sum_congr rfl fun j _ => by
                by_cases h : D.distStratum j v u = true <;> simp [h, mul_comm]
      _ = ∑ v : Fin n, ∑ u : Fin n, ∑ j ∈ Finset.Icc 2 s,
            (if D.distStratum j v u = true then x v * x u else 0) := Finset.sum_comm
      _ = _ := hswapR s
  have hL_eq : relMass D.isGap x x =
      relMass (D.balGapL q) x x +
      (∑ u : Fin n, ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 r,
        if D.distStratum j u v = true then x u * x v else 0) +
      (∑ u : Fin n, ∑ v : Fin n, ∑ j ∈ Finset.Icc 2 s,
        if D.distStratum j v u = true then x u * x v else 0) := by
    dsimp only [relMass]; simp_rw [hpt, Finset.sum_add_distrib]
  rw [hL_eq, hsymL, hswapR r, hswapS]; dsimp only [r, s]; ring

/-! ### Package C — Mod-`m` Non-Singularity, All-`q` Coupling Cone, Out-Regular `L01`,
          Dominated-Arc Exclusion (`T1-C1`), & All-`q` Saturated AM–GM -/

/-- For every integer `m ≥ 2` and every integer matrix `M`, `det(I + m M) ≡ 1 (mod m)`. -/
theorem det_one_add_m_smul_int_mod_m {n m : ℕ} (hm : 2 ≤ m) (M : Matrix (Fin n) (Fin n) ℤ) :
    (1 + (m : ℤ) • M).det % (m : ℤ) = 1 := by
  have : NeZero m := ⟨by omega⟩
  let f : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hmap : f.mapMatrix (1 + (m : ℤ) • M) = (1 : Matrix (Fin n) (Fin n) (ZMod m)) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    have hmz : f (m : ℤ) = 0 := by show ((m : ℤ) : ZMod m) = 0; simp
    rw [hmz, zero_mul, add_zero]; split_ifs <;> simp
  have hdet : (((1 + (m : ℤ) • M).det : ℤ) : ZMod m) = 1 := by
    have h := f.map_det (1 + (m : ℤ) • M)
    rw [hmap, Matrix.det_one] at h; simpa [f] using h
  have hdvd : (m : ℤ) ∣ (1 + (m : ℤ) • M).det - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, hdet, sub_self]
  obtain ⟨k, hk⟩ := hdvd
  rw [show (1 + (m : ℤ) • M).det = 1 + (m : ℤ) * k by linarith,
    Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by norm_num) (by omega)]

/-- For every integer `m ≥ 2` and every integer matrix `M`, `I + m M` is invertible over `ℝ`. -/
theorem det_one_add_m_smul_real_ne_zero {n m : ℕ} (hm : 2 ≤ m) (M : Matrix (Fin n) (Fin n) ℤ) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (m : ℝ) • M.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  let f : ℤ →+* ℝ := Int.castRingHom ℝ
  have hmap : f.mapMatrix (1 + (m : ℤ) • M) =
      (1 : Matrix (Fin n) (Fin n) ℝ) + (m : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.smul_apply, smul_eq_mul, map_add, map_mul]
    split_ifs <;> simp [f]
  have hdet : ((1 : Matrix (Fin n) (Fin n) ℝ) + (m : ℝ) • M.map (Int.cast : ℤ → ℝ)).det =
      ((1 + (m : ℤ) • M).det : ℝ) := by
    rw [← hmap]; exact (f.map_det (1 + (m : ℤ) • M)).symm
  rw [hdet]; intro h0
  have h0_int : (1 + (m : ℤ) • M).det = 0 := Int.cast_eq_zero.mp h0
  have hmod := det_one_add_m_smul_int_mod_m hm M
  rw [h0_int, Int.zero_emod] at hmod; norm_num at hmod

/-- For every integer `m ≥ 2` and every oriented digraph `D`, `I + m A` is invertible over `ℝ`. -/
theorem det_one_add_m_adjMat_ne_zero {n m : ℕ} (hm : 2 ≤ m) (D : OrientedDigraph n) :
    ((1 : Matrix (Fin n) (Fin n) ℝ) + (m : ℝ) • D.adjMat).det ≠ 0 := by
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if D.adj i j = true then 1 else 0
  have hEq : D.adjMat = M.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp only [OrientedDigraph.adjMat, M, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  rw [hEq]; exact det_one_add_m_smul_real_ne_zero hm M

lemma allQ_op_mulVec_apply {n : ℕ} (q : ℝ) (D : OrientedDigraph n)
    (v : Fin n → ℝ) (i : Fin n) :
    (((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat).mulVec v) i =
      v i + q * ∑ j ∈ D.outNbrs i, v j := by
  simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib]
  have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
  have h2 : ∑ j : Fin n, (q * D.adjMat i j) * v j = q * ∑ j ∈ D.outNbrs i, v j := by
    rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  rw [h1, h2]

private lemma allQ_op_vecMul_apply {n : ℕ} (q : ℝ) (D : OrientedDigraph n)
    (v : Fin n → ℝ) (j : Fin n) :
    (Matrix.vecMul v ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat)) j =
      v j + q * ∑ i ∈ D.inNbrs j, v i := by
  simp only [Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.sum_add_distrib]
  have h1 : ∑ i : Fin n, v i * (if i = j then (1 : ℝ) else 0) = v j := by simp
  have h2 : ∑ i : Fin n, v i * (q * D.adjMat i j) = q * ∑ i ∈ D.inNbrs j, v i := by
    rw [OrientedDigraph.inNbrs, Finset.sum_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
  rw [h1, h2]

private lemma mat_mul_eq_one_comm {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A * B = 1) :
    B * A = 1 := by
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  have hA : IsUnit A.det := IsUnit.of_mul_eq_one B.det hdet
  have hB : B = A⁻¹ := by
    calc B = 1 * B := (Matrix.one_mul B).symm
      _ = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hA]
      _ = A⁻¹ * (A * B) := Matrix.mul_assoc _ _ _
      _ = A⁻¹ := by rw [h, Matrix.mul_one]
  rw [hB, Matrix.nonsing_inv_mul A hA]

/-- **`coupling_matrix_neg_delta_trace_pos_allQ`:**
    For every integer `q ≥ 2`, if `D` has an arc, `δ < 0`, `P ≥ 0`, `∑ P = 1`,
    `(I + q A - J) P = δ I`, and every column sum is positive, then **`0 < 1 + n δ`**. -/
theorem coupling_matrix_neg_delta_trace_pos_allQ {n q : ℕ} (hq : 2 ≤ q) (D : OrientedDigraph n)
    (harc : ∃ i j : Fin n, D.adj i j = true)
    (δ : ℝ) (_hδ : δ < 0) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat -
      Matrix.of fun _ _ => (1 : ℝ)) * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcol_pos : ∀ k : Fin n, 0 < ∑ r : Fin n, P r k) :
    0 < 1 + (n : ℝ) * δ := by
  have : NeZero q := ⟨by omega⟩
  by_contra hle; push Not at hle
  have htr_id : (q : ℝ) * (∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a) + P.trace =
      1 + (n : ℝ) * δ := by
    have htr := congrArg Matrix.trace hinv
    have hrhs : (δ • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = (n : ℝ) * δ := by
      simp [Matrix.trace, Matrix.diag]
    have hswap : ∑ a : Fin n, ∑ b : Fin n, P b a = 1 := by rw [Finset.sum_comm]; exact hsum
    have hdiag : ∑ a : Fin n, ∑ b : Fin n, (if a = b then (1 : ℝ) else 0) * P b a =
        ∑ a : Fin n, P a a :=
      Finset.sum_congr rfl fun a _ => by simp
    have hlhs : (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat -
          Matrix.of fun _ _ => (1 : ℝ)) * P).trace =
        P.trace + (q : ℝ) * (∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a) -
        ∑ a : Fin n, ∑ b : Fin n, P b a := by
      dsimp only [Matrix.trace, Matrix.diag]
      simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← hdiag, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [hlhs, hswap, hrhs] at htr; linarith
  have harc_nn : 0 ≤ ∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (D.adjMat_nonneg a b) (hP_nn b a)
  have htr_nn : 0 ≤ P.trace := Finset.sum_nonneg fun a _ => hP_nn a a
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htr_zero : P.trace = 0 := by nlinarith
  have harc_zero : ∑ a : Fin n, ∑ b : Fin n, D.adjMat a b * P b a = 0 := by nlinarith
  have hdiag_zero : ∀ a : Fin n, P a a = 0 := fun a =>
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hP_nn r r).mp htr_zero a (Finset.mem_univ a)
  have hP_arc_zero : ∀ a b : Fin n, D.adj a b = true → P b a = 0 := fun a b hab => by
    have hrow0 : ∑ c : Fin n, D.adjMat a c * P c a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
        Finset.sum_nonneg fun c _ => mul_nonneg (D.adjMat_nonneg r c) (hP_nn c r)).mp
        harc_zero a (Finset.mem_univ a)
    have hterm0 : D.adjMat a b * P b a = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
        mul_nonneg (D.adjMat_nonneg a c) (hP_nn c a)).mp hrow0 b (Finset.mem_univ b)
    simpa [OrientedDigraph.adjMat, hab] using hterm0
  obtain ⟨i, j, hij⟩ := harc
  have hji_ne : j ≠ i := fun h => by subst h; rw [D.irrefl] at hij; exact Bool.false_ne_true hij
  have hpi_pos : 0 < ∑ r : Fin n, P r i := hcol_pos i
  set pi : ℝ := ∑ r : Fin n, P r i
  let μ : Fin n → ℝ := fun r => P r i / pi
  have hμi : μ i = 0 := by simp [μ, hdiag_zero i]
  have hμj : μ j = 0 := by simp [μ, hP_arc_zero i j hij]
  have hμ_row : ∀ r : Fin n, r ≠ i → μ r + (q : ℝ) * ∑ s ∈ D.outNbrs r, μ s = 1 := fun r hri => by
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    have h1 := congrFun (congrFun hinv r) i
    rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_ne hri, mul_zero] at h1
    have hJ : (J * P) r i = pi := by simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; rfl
    have hmul : (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) * P) r i =
        P r i + (q : ℝ) * ∑ s ∈ D.outNbrs r, P s i := by
      have h := allQ_op_mulVec_apply (q : ℝ) D (fun s => P s i) r
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using h
    have hEq : P r i + (q : ℝ) * ∑ s ∈ D.outNbrs r, P s i = pi := by
      change (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) * P) r i - (J * P) r i = 0 at h1
      linarith
    dsimp only [μ]; rw [← Finset.sum_div]
    rw [show P r i / pi + (q : ℝ) * ((∑ s ∈ D.outNbrs r, P s i) / pi) =
        (P r i + (q : ℝ) * ∑ s ∈ D.outNbrs r, P s i) / pi by ring, hEq, div_self (ne_of_gt hpi_pos)]
  let S : Finset (Fin n) := Finset.univ.erase i
  let eS : Fin S.card ≃ { r : Fin n // r ∈ S } := S.equivFin.symm
  let M_S : Matrix (Fin S.card) (Fin S.card) ℤ :=
    Matrix.of fun a b => if D.adj (eS a).1 (eS b).1 = true then 1 else 0
  let B_S : Matrix (Fin S.card) (Fin S.card) ℤ := 1 + (q : ℤ) • M_S
  let B_R : Matrix (Fin S.card) (Fin S.card) ℝ := B_S.map (Int.cast : ℤ → ℝ)
  let μ_S : Fin S.card → ℝ := fun a => μ (eS a).1
  have hBR_eq : B_R = (1 : Matrix (Fin S.card) (Fin S.card) ℝ) +
      (q : ℝ) • M_S.map (Int.cast : ℤ → ℝ) := by
    ext a b
    simp only [B_R, B_S, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    split_ifs <;> simp
  have hdet_ne : B_R.det ≠ 0 := by rw [hBR_eq]; exact det_one_add_m_smul_real_ne_zero hq M_S
  have hmul_one : B_R.mulVec μ_S = fun _ => 1 := by
    funext a
    have ha_ne : (eS a).1 ≠ i := (Finset.mem_erase.mp (eS a).2).1
    have hsum_eq : ∑ b : Fin S.card, (if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0) * μ_S b =
        ∑ s ∈ D.outNbrs (eS a).1, μ s := by
      have h1 : ∑ b : Fin S.card, (if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0) * μ_S b =
          ∑ s ∈ S, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s :=
        Finset.sum_bij (fun b _ => (eS b).1) (fun b _ => (eS b).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun s hs => ⟨eS.symm ⟨s, hs⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]
      have h2 : ∑ s ∈ S, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s =
          ∑ s : Fin n, (if D.adj (eS a).1 s = true then (1 : ℝ) else 0) * μ s :=
        Finset.sum_subset (Finset.subset_univ S) fun s _ hnot => by
          have hsi : s = i := by
            by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ s⟩)
          subst hsi; simp [hμi]
      rw [h2, OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
    rw [hBR_eq]
    simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.map_apply, M_S, Matrix.of_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    have hdiag : ∑ b : Fin S.card, (if a = b then (1 : ℝ) else 0) * μ_S b = μ_S a := by simp
    have hcast : ∀ b : Fin S.card, ((if D.adj (eS a).1 (eS b).1 = true then (1 : ℤ) else 0 : ℤ) : ℝ) =
        if D.adj (eS a).1 (eS b).1 = true then (1 : ℝ) else 0 := fun b => by split_ifs <;> norm_num
    simp_rw [hcast, mul_assoc, ← Finset.mul_sum]; rw [hdiag, hsum_eq]; exact hμ_row (eS a).1 ha_ne
  let j' : Fin S.card := eS.symm ⟨j, Finset.mem_erase.mpr ⟨hji_ne, Finset.mem_univ j⟩⟩
  have hμj' : μ_S j' = 0 := by dsimp only [μ_S, j']; simpa using hμj
  have hcramer_eq : B_R.cramer (fun _ => 1) = B_R.det • μ_S := by
    have h1 : B_R.mulVec (B_R.cramer (fun _ => 1)) = B_R.mulVec (B_R.det • μ_S) := by
      rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, hmul_one]
    have h2 := congrArg (B_R⁻¹.mulVec) h1
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_ne),
      Matrix.one_mulVec] at h2
    exact h2
  have hdet_upd_zero : (B_R.updateCol j' (fun _ => 1)).det = 0 := by
    have h := congrFun hcramer_eq j'
    simp only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, hμj', mul_zero] at h; exact h
  let fR : ℤ →+* ℝ := Int.castRingHom ℝ
  have hmapR : fR.mapMatrix (B_S.updateCol j' (fun _ => 1)) = B_R.updateCol j' (fun _ => 1) := by
    ext a b; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, B_R]
    split_ifs <;> simp [fR]
  have hdetZ_zero : (B_S.updateCol j' (fun _ => 1)).det = 0 := by
    apply (Int.cast_eq_zero (α := ℝ)).mp
    have h := fR.map_det (B_S.updateCol j' (fun _ => 1)); rw [hmapR, hdet_upd_zero] at h; exact h
  let fq : ℤ →+* ZMod q := Int.castRingHom (ZMod q)
  have hmapq : fq.mapMatrix (B_S.updateCol j' (fun _ => 1)) =
      (1 : Matrix (Fin S.card) (Fin S.card) (ZMod q)).updateCol j' (fun _ => 1) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_apply, B_S,
      Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hb : b = j'
    · simp [hb]
    · by_cases hab : a = b
      · simp [hb, hab]
      · simp [hb, hab]
  have hdetq : fq (B_S.updateCol j' (fun _ => 1)).det = 1 := by
    have h := fq.map_det (B_S.updateCol j' (fun _ => 1))
    rw [hmapq, det_one_updateCol_ones] at h; exact h
  rw [hdetZ_zero, map_zero] at hdetq
  have hdvd : (q : ℤ) ∣ 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_one]; exact hdetq.symm
  exact absurd (Int.le_of_dvd (by norm_num) hdvd) (by omega)

/-- **`outregular_no_neg_delta_nonneg_coupling_allQ` (Carbon's 4-line all-`q` out-regular `L01`):**
    No `d`-out-regular digraph (`d ≥ 1`) admits a nonnegative full-vertex coupling at `δ < 0`
    for any integer `q ≥ 2`. -/
theorem outregular_no_neg_delta_nonneg_coupling_allQ {n q d : ℕ} (hq : 2 ≤ q) (hd : 1 ≤ d)
    (D : OrientedDigraph n) (hreg : D.Outregular d) (δ : ℝ) (hδ : δ < 0)
    (P : Matrix (Fin n) (Fin n) ℝ) (hP_nn : ∀ i j : Fin n, 0 ≤ P i j)
    (hsum : ∑ i : Fin n, ∑ j : Fin n, P i j = 1)
    (hinv : ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat -
        Matrix.of (fun _ _ => (1 : ℝ))) * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ))
    (hcol_pos : ∀ k : Fin n, 0 < ∑ r : Fin n, P r k) : False := by
  have hn : 0 < n := by
    by_contra h0; push Not at h0
    have hz : n = 0 := by omega
    subst hz; simp at hsum
  have harc : ∃ i j : Fin n, D.adj i j = true := by
    have hpos : 0 < (D.outNbrs ⟨0, hn⟩).card := by
      have := hreg ⟨0, hn⟩; unfold OrientedDigraph.outDeg at this; omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨0, hn⟩, j, (Finset.mem_filter.mp hj).2⟩
  have htr_pos : 0 < 1 + (n : ℝ) * δ :=
    coupling_matrix_neg_delta_trace_pos_allQ hq D harc δ hδ P hP_nn hsum hinv hcol_pos
  let K : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat - Matrix.of (fun _ _ => (1 : ℝ))
  have hδ_ne : δ ≠ 0 := ne_of_lt hδ
  have hright : P * K = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have h1 : K * (δ⁻¹ • P) = 1 := by
      rw [Matrix.mul_smul, show K * P = δ • 1 from hinv, smul_smul, inv_mul_cancel₀ hδ_ne, one_smul]
    have h2 : (δ⁻¹ • P) * K = 1 := mat_mul_eq_one_comm h1
    rw [Matrix.smul_mul] at h2
    have h3 := congrArg (δ • ·) h2
    simpa [smul_smul, mul_inv_cancel₀ hδ_ne] using h3
  have hK_row : ∀ k : Fin n, ∑ j : Fin n, K k j = (1 + (q : ℝ) * (d : ℝ)) - (n : ℝ) := fun k => by
    have h := allQ_op_mulVec_apply (q : ℝ) D (fun _ => (1 : ℝ)) k
    have hdeg : (∑ j ∈ D.outNbrs k, (1 : ℝ)) = (d : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hreg k
    simp only [Matrix.mulVec, dotProduct, mul_one, hdeg] at h
    calc ∑ j : Fin n, K k j
        = (∑ j : Fin n, ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat) k j) -
          ∑ _j : Fin n, (1 : ℝ) := by
            simp only [K, Matrix.sub_apply, Matrix.of_apply, Finset.sum_sub_distrib]
      _ = (1 + (q : ℝ) * (d : ℝ)) - (n : ℝ) := by rw [h]; simp
  have hsum_eq : (1 + (q : ℝ) * (d : ℝ) - (n : ℝ)) = (n : ℝ) * δ := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, (P * K) i j = (n : ℝ) * δ := by
      rw [hright]; simp [Matrix.one_apply]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, (P * K) i j =
        (1 + (q : ℝ) * (d : ℝ) - (n : ℝ)) * ∑ i : Fin n, ∑ k : Fin n, P i k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mul_apply]; rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, hK_row k, mul_comm]
    rw [h2, hsum, mul_one] at h1; exact h1
  have hlt_nat : 1 + q * d < n := by
    have hR : ((1 + q * d : ℕ) : ℝ) < (n : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    exact_mod_cast hR
  have hle_R : ((1 + q * d : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have hle_nat : 1 + q * d ≤ n - 1 := by omega
    have := (Nat.cast_le (α := ℝ)).mpr hle_nat
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at this
  push_cast at hle_R; linarith

/-- **`coupling_cone_congruence_allQ`:**
    For every real `q ≠ 0`, if `(I + q A - J) Π = δ I`, then
    `Πᵀ ((q - 2) A - G) Π = (δ / q) (Π + (q - 1) Πᵀ)`. -/
theorem coupling_cone_congruence_allQ {n : ℕ} (q : ℝ) (hq : q ≠ 0) (D : OrientedDigraph n)
    (δ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (hinv : ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat -
      Matrix.of fun _ _ => (1 : ℝ)) * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    P.transpose * ((q - 2) • D.adjMat - D.gapMat) * P =
      (δ / q) • (P + (q - 1) • P.transpose) := by
  let K : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat - Matrix.of fun _ _ => (1 : ℝ)
  have hdecomp : (q - 2) • D.adjMat - D.gapMat =
      ((q - 1) / q) • K + (1 / q) • K.transpose := by
    ext i j
    simp only [K, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, D.gapMat_eq]
    by_cases h : i = j
    · subst h; simp [D.adjMat_diag]
    · simp only [h, Ne.symm h, ↓reduceIte]; field_simp [hq]; ring
  have hKP : K * P = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := hinv
  have hPTKT : P.transpose * K.transpose = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.transpose_mul, hKP, Matrix.transpose_smul, Matrix.transpose_one]
  calc P.transpose * ((q - 2) • D.adjMat - D.gapMat) * P
      = P.transpose * (((q - 1) / q) • K + (1 / q) • K.transpose) * P := by rw [hdecomp]
    _ = ((q - 1) / q) • (P.transpose * (K * P)) + (1 / q) • ((P.transpose * K.transpose) * P) := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((q - 1) / q) • (δ • P.transpose) + (1 / q) • (δ • P) := by
          rw [hKP, hPTKT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    _ = (δ / q) • (P + (q - 1) • P.transpose) := by
          ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          field_simp [hq]; ring

/-- Weighted `CH(q)` counterexample: `p > 0`, `¬hasDirectedCycleLe q`, `p_i + q p(O_i) ≥ 1`, `∑ p < 1`. -/
def WeightedAllQCHCE (q n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  0 < n ∧ ¬D.hasDirectedCycleLe q ∧ (∀ i : Fin n, 0 < p i) ∧
  (∀ i : Fin n, 1 ≤ p i + (q : ℝ) * ∑ j ∈ D.outNbrs i, p j) ∧ (∑ i : Fin n, p i < 1)

/-- Vertex-minimal weighted `CH(q)` counterexample. -/
def MinimalWeightedAllQCHCE (q n : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ) : Prop :=
  WeightedAllQCHCE q n D p ∧
  ∀ (m : ℕ), m < n → ∀ (D' : OrientedDigraph m) (q' : Fin m → ℝ), ¬WeightedAllQCHCE q m D' q'

/-- **`minimal_weighted_allQ_CE_exists_nonneg_coupling`:**
    On every `MinimalWeightedAllQCHCE q n D q` (`q ≥ 2`) with positive bilateral equalizers
    `q_i + q q(O_i) = 1`, `x_i + q x(I_i) = 1`, `∑ q = ∑ x`, the coupling matrix
    `Π = δ B_q⁻¹ + (1 / (1 + δ)) q_n x_nᵀ` is entrywise nonnegative. -/
theorem minimal_weighted_allQ_CE_exists_nonneg_coupling {n q : ℕ} (hq : 2 ≤ q)
    {D : OrientedDigraph n} {qv xv : Fin n → ℝ}
    (hMin : MinimalWeightedAllQCHCE q n D qv)
    (hq_eq : ∀ i : Fin n, qv i + (q : ℝ) * ∑ j ∈ D.outNbrs i, qv j = 1)
    (hx_eq : ∀ i : Fin n, xv i + (q : ℝ) * ∑ j ∈ D.inNbrs i, xv j = 1)
    (hx_pos : ∀ i : Fin n, 0 < xv i)
    (hqx_sum : (∑ i : Fin n, qv i) = (∑ i : Fin n, xv i)) :
    let P : ℝ := ∑ i : Fin n, qv i
    let δ : ℝ := 1 / P - 1
    let q_n : Fin n → ℝ := fun i => qv i / P
    let x_n : Fin n → ℝ := fun i => xv i / P
    let B : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
    ∃ Pmat : Matrix (Fin n) (Fin n) ℝ,
      (B - J) * Pmat = δ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      Pmat * (B - J) = δ • (1 : Matrix (Fin n) (Fin n) ℝ) ∧
      (∀ i : Fin n, ∑ j : Fin n, Pmat i j = q_n i) ∧
      (∀ j : Fin n, ∑ i : Fin n, Pmat i j = x_n j) ∧
      (∑ i : Fin n, ∑ j : Fin n, Pmat i j = 1) ∧
      (∀ i j : Fin n, 0 ≤ Pmat i j) := by
  intro P δ q_n x_n B J
  have hn : 0 < n := hMin.1.1
  have hq_pos : ∀ i : Fin n, 0 < qv i := hMin.1.2.2.1
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hq_pos i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hP_lt : P < 1 := hMin.1.2.2.2.2
  have h1d : 1 + δ = 1 / P := by dsimp only [δ]; ring
  have h1d_pos : 0 < 1 + δ := by rw [h1d]; positivity
  have h1d_ne : 1 + δ ≠ 0 := ne_of_gt h1d_pos
  have hδ_pos : 0 < δ := by
    have : 1 < 1 / P := by rwa [one_lt_div hP_pos]
    dsimp only [δ]; linarith
  have hqn_pos : ∀ i : Fin n, 0 < q_n i := fun i => div_pos (hq_pos i) hP_pos
  have hxn_pos : ∀ i : Fin n, 0 < x_n i := fun i => div_pos (hx_pos i) hP_pos
  have hqn_sum : ∑ i : Fin n, q_n i = 1 := by
    dsimp only [q_n]; rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  have hxn_sum : ∑ i : Fin n, x_n i = 1 := by
    dsimp only [x_n]; rw [← Finset.sum_div, ← hqx_sum, div_self (ne_of_gt hP_pos)]
  have hBqn : B.mulVec q_n = fun _ => 1 + δ := by
    funext i; rw [allQ_op_mulVec_apply (q : ℝ) D q_n i]
    dsimp only [q_n]; rw [← Finset.sum_div, h1d]
    have h := hq_eq i; field_simp [ne_of_gt hP_pos]; linarith
  have hxnB : Matrix.vecMul x_n B = fun _ => 1 + δ := by
    funext j; rw [allQ_op_vecMul_apply (q : ℝ) D x_n j]
    dsimp only [x_n]; rw [← Finset.sum_div, h1d]
    have h := hx_eq j; field_simp [ne_of_gt hP_pos]; linarith
  have hunit : IsUnit B.det := isUnit_iff_ne_zero.mpr (det_one_add_m_adjMat_ne_zero hq D)
  have hBinv_one : B⁻¹.mulVec (fun _ => 1) = (1 / (1 + δ)) • q_n := by
    have h := congrArg (B⁻¹.mulVec) hBqn
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h
    have hsmul : B⁻¹.mulVec (fun _ => 1 + δ) = (1 + δ) • B⁻¹.mulVec (fun _ => 1) := by
      rw [← Matrix.mulVec_smul]; congr 1; funext _; simp
    rw [hsmul] at h; funext i
    have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp [h1d_ne]; linarith
  have hone_Binv : Matrix.vecMul (fun _ => 1) B⁻¹ = (1 / (1 + δ)) • x_n := by
    have h := congrArg (fun v => Matrix.vecMul v B⁻¹) hxnB
    rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hunit, Matrix.vecMul_one] at h
    have hsmul : Matrix.vecMul (fun _ => 1 + δ) B⁻¹ = (1 + δ) • Matrix.vecMul (fun _ => 1) B⁻¹ := by
      rw [← Matrix.smul_vecMul]; congr 1; funext _; simp
    rw [hsmul] at h; funext j
    have hj := congrFun h j; simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
    field_simp [h1d_ne]; linarith
  let Pmat : Matrix (Fin n) (Fin n) ℝ := δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n
  have hrow : ∀ i : Fin n, ∑ j : Fin n, Pmat i j = q_n i := fun i => by
    have h1 : ∑ j : Fin n, B⁻¹ i j = (1 / (1 + δ)) * q_n i := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hBinv_one i
    calc ∑ j : Fin n, Pmat i j
        = δ * (∑ j : Fin n, B⁻¹ i j) + (1 / (1 + δ)) * q_n i * (∑ j : Fin n, x_n j) := by
            simp only [Pmat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = δ * ((1 / (1 + δ)) * q_n i) + (1 / (1 + δ)) * q_n i * 1 := by rw [h1, hxn_sum]
      _ = q_n i := by field_simp [h1d_ne]; ring
  have hcol : ∀ j : Fin n, ∑ i : Fin n, Pmat i j = x_n j := fun j => by
    have h1 : ∑ i : Fin n, B⁻¹ i j = (1 / (1 + δ)) * x_n j := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hone_Binv j
    calc ∑ i : Fin n, Pmat i j
        = δ * (∑ i : Fin n, B⁻¹ i j) + (1 / (1 + δ)) * (∑ i : Fin n, q_n i) * x_n j := by
            simp only [Pmat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
              smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = δ * ((1 / (1 + δ)) * x_n j) + (1 / (1 + δ)) * 1 * x_n j := by rw [h1, hqn_sum]
      _ = x_n j := by field_simp [h1d_ne]; ring
  have hsum : ∑ i : Fin n, ∑ j : Fin n, Pmat i j = 1 := by simp_rw [hrow]; exact hqn_sum
  have hleft : (B - J) * Pmat = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hBP : (B * Pmat) i j = δ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + x_n j := by
      change (B * (δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n)) i j = _
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_nonsing_inv _ hunit]
      have hterm : (B * Matrix.vecMulVec q_n x_n) i j = (1 + δ) * x_n j := by
        have hBi := congrFun hBqn i
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin n, B i k * (q_n k * x_n j)
            = (∑ k : Fin n, B i k * q_n k) * x_n j := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = (1 + δ) * x_n j := by simpa [Matrix.mulVec, dotProduct] using congrArg (· * x_n j) hBi
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm]; field_simp [h1d_ne]
    have hJP : (J * Pmat) i j = x_n j := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol j
    rw [Matrix.sub_mul, Matrix.sub_apply, hBP, hJP]; simp
  have hright : Pmat * (B - J) = δ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    have hPB : (Pmat * B) i j = δ * (1 : Matrix (Fin n) (Fin n) ℝ) i j + q_n i := by
      change ((δ • B⁻¹ + (1 / (1 + δ)) • Matrix.vecMulVec q_n x_n) * B) i j = _
      rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.nonsing_inv_mul _ hunit]
      have hterm : (Matrix.vecMulVec q_n x_n * B) i j = q_n i * (1 + δ) := by
        have hBj := congrFun hxnB j
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin n, q_n i * x_n k * B k j
            = q_n i * (∑ k : Fin n, x_n k * B k j) := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = q_n i * (1 + δ) := by simpa [Matrix.vecMul, dotProduct] using congrArg (q_n i * ·) hBj
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hterm]; field_simp [h1d_ne]
    have hPJ : (Pmat * J) i j = q_n i := by
      simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hrow i
    rw [Matrix.mul_sub, Matrix.sub_apply, hPB, hPJ]; simp
  have hnn : ∀ i j : Fin n, 0 ≤ Pmat i j := by
    intro j₀ k; by_contra hneg; push Not at hneg
    let μ : Fin n → ℝ := fun j => Pmat j k / x_n k
    have hμ_neg : μ j₀ < 0 := div_neg_of_neg_of_pos hneg (hxn_pos k)
    have hμ_sum : ∑ j : Fin n, μ j = 1 := by
      dsimp only [μ]; rw [← Finset.sum_div, hcol k, div_self (ne_of_gt (hxn_pos k))]
    have hBμ_ge : ∀ i : Fin n, 1 ≤ (B.mulVec μ) i := fun i => by
      have hrow_eq : (B * Pmat) i k = x_n k + δ * (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
        have h := congrFun (congrFun hleft i) k
        rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h
        have hJ : (J * Pmat) i k = x_n k := by
          simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol k
        linarith
      have hdiv : (B.mulVec μ) i = ((B * Pmat) i k) / x_n k := by
        dsimp only [μ, Matrix.mulVec, dotProduct]; simp only [Matrix.mul_apply]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiv, hrow_eq, one_le_div (hxn_pos k)]
      have h1nn : 0 ≤ (1 : Matrix (Fin n) (Fin n) ℝ) i k := by
        simp only [Matrix.one_apply]; split_ifs <;> norm_num
      nlinarith [hδ_pos]
    obtain ⟨jstar, _, hjstar_max⟩ :=
      Finset.exists_max_image Finset.univ (fun j => -μ j / q_n j) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    set tstar : ℝ := -μ jstar / q_n jstar
    have htstar_pos : 0 < tstar :=
      lt_of_lt_of_le (div_pos (by linarith) (hqn_pos j₀)) (hjstar_max j₀ (Finset.mem_univ _))
    let w : Fin n → ℝ := fun j => (μ j + tstar * q_n j) / (1 + tstar)
    have hw_nn : ∀ j : Fin n, 0 ≤ w j := fun j => by
      have hle := hjstar_max j (Finset.mem_univ _)
      rw [div_le_iff₀ (hqn_pos j)] at hle; exact div_nonneg (by linarith) (by linarith)
    have hw_zero : w jstar = 0 := by
      dsimp only [w, tstar]; rw [div_mul_cancel₀ _ (ne_of_gt (hqn_pos jstar))]; simp
    have hw_sum : ∑ j : Fin n, w j = 1 := by
      dsimp only [w]
      rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hμ_sum, hqn_sum, mul_one,
        div_self (by linarith)]
    set c : ℝ := 1 + tstar * δ / (1 + tstar)
    have hc_gt : 1 < c := by
      dsimp only [c]; linarith [div_pos (mul_pos htstar_pos hδ_pos) (show 0 < 1 + tstar by linarith)]
    have hw_row : ∀ i : Fin n, c ≤ w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j := fun i => by
      rw [← allQ_op_mulVec_apply (q : ℝ) D w i]
      have hlin : (B.mulVec w) i = ((B.mulVec μ) i + tstar * (B.mulVec q_n) i) / (1 + tstar) := by
        dsimp only [w, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hlin, congrFun hBqn i]; dsimp only [c]
      rw [show 1 + tstar * δ / (1 + tstar) = (1 + tstar * (1 + δ)) / (1 + tstar) by
        field_simp [show (1 + tstar : ℝ) ≠ 0 by linarith]; ring]
      exact div_le_div_of_nonneg_right (by linarith [hBμ_ge i]) (by linarith)
    let w' : Fin n → ℝ := fun j => w j / c
    have hw'_nn : ∀ j : Fin n, 0 ≤ w' j := fun j => div_nonneg (hw_nn j) (by linarith)
    have hw'_zero : w' jstar = 0 := by simp [w', hw_zero]
    have hw'_sum : ∑ j : Fin n, w' j < 1 := by
      dsimp only [w']; rw [← Finset.sum_div, hw_sum, div_lt_one (by linarith)]; exact hc_gt
    have hw'_row : ∀ i : Fin n, 1 ≤ w' i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w' j := fun i => by
      dsimp only [w']; rw [← Finset.sum_div]
      rw [show w i / c + (q : ℝ) * ((∑ j ∈ D.outNbrs i, w j) / c) =
          (w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j) / c by ring, one_le_div (by linarith)]
      exact hw_row i
    let S : Finset (Fin n) := Finset.univ.filter fun j => 0 < w' j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j : Fin n, w' j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hw'_nn j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have h1 := hw'_row ⟨0, hn⟩; simp_rw [hall0, Finset.sum_const_zero] at h1; norm_num at h1
    have hSlt : S.card < n := by
      have hnot : jstar ∉ S := by simp [S, hw'_zero]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hnot (heq ▸ Finset.mem_univ jstar)⟩)
        _ = n := by simp
    let eS : Fin S.card ≃ { r // r ∈ S } := S.equivFin.symm
    let DS : OrientedDigraph S.card :=
      { adj := fun u v => D.adj (eS u).1 (eS v).1
        irrefl := fun u => D.irrefl (eS u).1
        antisymm := fun u v h => D.antisymm (eS u).1 (eS v).1 h }
    have hDS_walk : ∀ k u v, DS.hasWalk k u v → D.hasWalk k (eS u).1 (eS v).1 := by
      intro k; induction k with
      | zero => intro u v h; exact congrArg (fun z => (eS z).1) h
      | succ k ih => rintro u v ⟨z, huz, hzv⟩; exact ⟨(eS z).1, huz, ih z v hzv⟩
    let wS : Fin S.card → ℝ := fun u => w' (eS u).1
    have hwS_row : ∀ u : Fin S.card, 1 ≤ wS u + (q : ℝ) * ∑ v ∈ DS.outNbrs u, wS v := fun u => by
      have h1 : ∑ v ∈ DS.outNbrs u, wS v = ∑ j ∈ D.outNbrs (eS u).1 ∩ S, w' j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eS u).1 (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ D.outNbrs (eS u).1 ∩ S, w' j = ∑ j ∈ D.outNbrs (eS u).1, w' j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hw'_nn j) (Ne.symm hne)⟩⟩)
      rw [h1, h2]; exact hw'_row (eS u).1
    have hwS_sum : ∑ u : Fin S.card, wS u < 1 := by
      have h1 : ∑ u : Fin S.card, wS u = ∑ j ∈ S, w' j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]; exact lt_of_le_of_lt (Finset.sum_le_univ_sum_of_nonneg hw'_nn) hw'_sum
    exact hMin.2 S.card hSlt DS wS
      ⟨Finset.card_pos.mpr hSne,
       fun ⟨k, h1, h2, u, hu⟩ => hMin.1.2.1 ⟨k, h1, h2, (eS u).1, hDS_walk k u u hu⟩,
       fun u => (Finset.mem_filter.mp (eS u).2).2, hwS_row, hwS_sum⟩
  exact ⟨Pmat, hleft, hright, hrow, hcol, hsum, hnn⟩

/-- **`minimal_weighted_allQ_CE_equalizer_ge_delta_div_pred` (Carbon §1A.3):**
    For all `q ≥ 2`, every vertex of a `MinimalWeightedAllQCHCE` with positive bilateral
    equalizers obeys `δ / (q - 1) ≤ q_n i`, `δ / (q - 1) ≤ x_n i`,
    `δ / (q - 1) ≤ ∑ (q_n i)²`, and `δ / (q - 1) ≤ ∑ (x_n i)²`. -/
theorem minimal_weighted_allQ_CE_equalizer_ge_delta_div_pred {n q : ℕ} (hq : 2 ≤ q)
    {D : OrientedDigraph n} {qv xv : Fin n → ℝ}
    (hMin : MinimalWeightedAllQCHCE q n D qv)
    (hq_eq : ∀ i : Fin n, qv i + (q : ℝ) * ∑ j ∈ D.outNbrs i, qv j = 1)
    (hx_eq : ∀ i : Fin n, xv i + (q : ℝ) * ∑ j ∈ D.inNbrs i, xv j = 1)
    (hx_pos : ∀ i : Fin n, 0 < xv i)
    (hqx_sum : (∑ i : Fin n, qv i) = (∑ i : Fin n, xv i)) :
    let P : ℝ := ∑ i : Fin n, qv i
    let δ : ℝ := 1 / P - 1
    let q_n : Fin n → ℝ := fun i => qv i / P
    let x_n : Fin n → ℝ := fun i => xv i / P
    (∀ i : Fin n, δ / ((q : ℝ) - 1) ≤ q_n i) ∧
    (∀ i : Fin n, δ / ((q : ℝ) - 1) ≤ x_n i) ∧
    δ / ((q : ℝ) - 1) ≤ ∑ i : Fin n, (q_n i) ^ 2 ∧
    δ / ((q : ℝ) - 1) ≤ ∑ i : Fin n, (x_n i) ^ 2 := by
  intro P δ q_n x_n
  obtain ⟨Pmat, hleft, hright, hrow, hcol, _, hnn⟩ :=
    minimal_weighted_allQ_CE_exists_nonneg_coupling hq hMin hq_eq hx_eq hx_pos hqx_sum
  have hP_pos : 0 < P := Finset.sum_pos (fun i _ => hMin.1.2.2.1 i) ⟨⟨0, hMin.1.1⟩, Finset.mem_univ _⟩
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hqn_sum : ∑ i : Fin n, q_n i = 1 := by
    dsimp only [q_n]; rw [← Finset.sum_div, div_self (ne_of_gt hP_pos)]
  have hxn_sum : ∑ i : Fin n, x_n i = 1 := by
    dsimp only [x_n]; rw [← Finset.sum_div, ← hqx_sum, div_self (ne_of_gt hP_pos)]
  have hqn_nn : ∀ i : Fin n, 0 ≤ q_n i := fun i => div_nonneg (le_of_lt (hMin.1.2.2.1 i)) (le_of_lt hP_pos)
  have hxn_nn : ∀ i : Fin n, 0 ≤ x_n i := fun i => div_nonneg (le_of_lt (hx_pos i)) (le_of_lt hP_pos)
  let B : Matrix (Fin n) (Fin n) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  have hq_floor : ∀ i : Fin n, δ / ((q : ℝ) - 1) ≤ q_n i := fun i => by
    rw [div_le_iff₀ hqm1_pos]
    have hdiag : (Pmat * B) i i = q_n i + δ := by
      have h := congrFun (congrFun hright i) i
      rw [Matrix.mul_sub, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h
      have hJ : (Pmat * J) i i = q_n i := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, mul_one]; exact hrow i
      linarith
    have hexp : (Pmat * B) i i = Pmat i i + (q : ℝ) * ∑ j ∈ D.inNbrs i, Pmat i j := by
      change (Matrix.vecMul (fun r => Pmat i r) ((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat)) i = _
      exact allQ_op_vecMul_apply (q : ℝ) D (fun r => Pmat i r) i
    have hsub : Pmat i i + ∑ j ∈ D.inNbrs i, Pmat i j ≤ ∑ j : Fin n, Pmat i j := by
      have hi_not : i ∉ D.inNbrs i := by simp [OrientedDigraph.inNbrs, D.irrefl]
      rw [← Finset.sum_insert (f := fun j => Pmat i j) hi_not]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => hnn i j
    nlinarith [hdiag, hexp, hsub, hrow i, hnn i i, hqm1_pos]
  have hx_floor : ∀ i : Fin n, δ / ((q : ℝ) - 1) ≤ x_n i := fun i => by
    rw [div_le_iff₀ hqm1_pos]
    have hdiag : (B * Pmat) i i = x_n i + δ := by
      have h := congrFun (congrFun hleft i) i
      rw [Matrix.sub_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq] at h
      have hJ : (J * Pmat) i i = x_n i := by
        simp only [Matrix.mul_apply, J, Matrix.of_apply, one_mul]; exact hcol i
      linarith
    have hexp : (B * Pmat) i i = Pmat i i + (q : ℝ) * ∑ j ∈ D.outNbrs i, Pmat j i := by
      change (((1 : Matrix (Fin n) (Fin n) ℝ) + (q : ℝ) • D.adjMat).mulVec (fun r => Pmat r i)) i = _
      exact allQ_op_mulVec_apply (q : ℝ) D (fun r => Pmat r i) i
    have hsub : Pmat i i + ∑ j ∈ D.outNbrs i, Pmat j i ≤ ∑ j : Fin n, Pmat j i := by
      have hi_not : i ∉ D.outNbrs i := by simp [OrientedDigraph.outNbrs, D.irrefl]
      rw [← Finset.sum_insert (f := fun j => Pmat j i) hi_not]
      exact Finset.sum_le_univ_sum_of_nonneg fun j => hnn j i
    nlinarith [hdiag, hexp, hsub, hcol i, hnn i i, hqm1_pos]
  have hq_sq : δ / ((q : ℝ) - 1) ≤ ∑ i : Fin n, (q_n i) ^ 2 := by
    calc δ / ((q : ℝ) - 1) = (δ / ((q : ℝ) - 1)) * ∑ i : Fin n, q_n i := by rw [hqn_sum, mul_one]
      _ = ∑ i : Fin n, (δ / ((q : ℝ) - 1)) * q_n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (q_n i) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hq_floor i) (hqn_nn i)
  have hx_sq : δ / ((q : ℝ) - 1) ≤ ∑ i : Fin n, (x_n i) ^ 2 := by
    calc δ / ((q : ℝ) - 1) = (δ / ((q : ℝ) - 1)) * ∑ i : Fin n, x_n i := by rw [hxn_sum, mul_one]
      _ = ∑ i : Fin n, (δ / ((q : ℝ) - 1)) * x_n i := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin n, (x_n i) ^ 2 := Finset.sum_le_sum fun i _ => by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hx_floor i) (hxn_nn i)
  exact ⟨hq_floor, hx_floor, hq_sq, hx_sq⟩

/-- **`dominated_arc_excluded_of_nonneg_coupling` (Track 1 `T1-C1`, generalized to all real `q ≥ 1`):**
    If `(J - (I + q A)) N = I` with `N ≥ 0` entrywise (`q ≥ 1`), then no arc `w → v` can satisfy
    `I_w ⊆ I_v` or `O_v ⊆ O_w`. -/
theorem dominated_arc_excluded_of_nonneg_coupling {n : ℕ} (q : ℝ) (hq : 1 ≤ q)
    (D : OrientedDigraph n) (N : Matrix (Fin n) (Fin n) ℝ)
    (hN_nn : ∀ i j : Fin n, 0 ≤ N i j)
    (hinv : (Matrix.of (fun _ _ => (1 : ℝ)) -
      ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat)) * N = 1)
    {w v : Fin n} (hwv : D.adj w v = true) :
    ¬(D.inNbrs w ⊆ D.inNbrs v) ∧ ¬(D.outNbrs v ⊆ D.outNbrs w) := by
  have hwv_ne : w ≠ v := fun h => by subst h; rw [D.irrefl] at hwv; exact Bool.false_ne_true hwv
  have hvw_f : D.adj v w = false := D.antisymm w v hwv
  let K : Matrix (Fin n) (Fin n) ℝ :=
    (1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat - Matrix.of (fun _ _ => (1 : ℝ))
  have hKN : K * N = -1 := by
    have hK_eq : K = -(Matrix.of (fun _ _ => (1 : ℝ)) -
        ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat)) := by
      ext i j; simp [K]
    rw [hK_eq, Matrix.neg_mul, hinv]
  have hNK : N * K = -1 := by
    have h1 : N * (Matrix.of (fun _ _ => (1 : ℝ)) -
        ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat)) = 1 :=
      mat_mul_eq_one_comm hinv
    have hK_eq : K = -(Matrix.of (fun _ _ => (1 : ℝ)) -
        ((1 : Matrix (Fin n) (Fin n) ℝ) + q • D.adjMat)) := by
      ext i j; simp [K]
    rw [hK_eq, Matrix.mul_neg, h1]
  constructor
  · intro hsub
    have hdiff : (N * K) v v - (N * K) v w = -1 := by
      rw [hNK]; simp [Ne.symm hwv_ne]
    have hsum : (N * K) v v - (N * K) v w =
        ∑ u : Fin n, N v u * (K u v - K u w) := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hterm_nn : ∀ u : Fin n, 0 ≤ N v u * (K u v - K u w) := fun u => by
      refine mul_nonneg (hN_nn v u) ?_
      simp only [K, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, OrientedDigraph.adjMat]
      by_cases huw : u = w
      · subst huw; simp [hwv_ne, hwv, D.irrefl]; linarith
      · by_cases huv : u = v
        · subst huv; simp [Ne.symm hwv_ne, D.irrefl, hvw_f]
        · simp only [huv, huw, ↓reduceIte]
          by_cases ha : D.adj u w = true
          · have hb : D.adj u v = true := (Finset.mem_filter.mp
              (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ha⟩))).2
            simp [ha, hb]
          · have haf : D.adj u w = false := Bool.eq_false_iff.mpr ha
            by_cases hb : D.adj u v = true <;> simp [haf, hb]; linarith
    have hge : 0 ≤ ∑ u : Fin n, N v u * (K u v - K u w) := Finset.sum_nonneg fun u _ => hterm_nn u
    linarith [hdiff, hsum, hge]
  · intro hsub
    have hdiff : (K * N) w w - (K * N) v w = -1 := by
      rw [hKN]; simp [Ne.symm hwv_ne]
    have hsum : (K * N) w w - (K * N) v w =
        ∑ u : Fin n, (K w u - K v u) * N u w := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by ring
    have hterm_nn : ∀ u : Fin n, 0 ≤ (K w u - K v u) * N u w := fun u => by
      refine mul_nonneg ?_ (hN_nn u w)
      simp only [K, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, OrientedDigraph.adjMat]
      by_cases huw : w = u
      · subst huw; simp [Ne.symm hwv_ne, D.irrefl, hvw_f]
      · by_cases huv : v = u
        · subst huv; simp [hwv_ne, hwv, D.irrefl]; linarith
        · simp only [huw, huv, ↓reduceIte]
          by_cases ha : D.adj v u = true
          · have hb : D.adj w u = true := (Finset.mem_filter.mp
              (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ha⟩))).2
            simp [ha, hb]
          · have haf : D.adj v u = false := Bool.eq_false_iff.mpr ha
            by_cases hb : D.adj w u = true <;> simp [haf, hb]; linarith
    have hge : 0 ≤ ∑ u : Fin n, (K w u - K v u) * N u w := Finset.sum_nonneg fun u _ => hterm_nn u
    linarith [hdiff, hsum, hge]

/-- **`saturated_allQ_gap_product_amgm` (Carbon §1D.7):**
    All-`q` (`q ≥ 3`) saturated AM–GM gap-product inequality:
    with `K = q d + p_i - ∑ p = (q - 1) d - l - g`, we have
    `l * g^(q - 2) ≤ (q - 2)^(q - 2) * (d - K / (q - 1))^(q - 1)`, and strictly
    `l * g^(q - 2) < (q - 2)^(q - 2) * d^(q - 1)` whenever `0 < K`. -/
theorem saturated_allQ_gap_product_amgm {n q : ℕ} (hq : 3 ≤ q) (D : OrientedDigraph n)
    (p : Fin n → ℝ) (hp_nn : ∀ k : Fin n, 0 ≤ p k) (i : Fin n) :
    let d := ∑ j ∈ D.outNbrs i, p j
    let l := ∑ j ∈ D.inNbrs i, p j
    let g := ∑ j ∈ D.gapNbrs i, p j
    let P := ∑ k : Fin n, p k
    let K := (q : ℝ) * d + p i - P
    K = ((q : ℝ) - 1) * d - l - g ∧
    l * g ^ (q - 2) ≤ ((q : ℝ) - 2) ^ (q - 2) * (d - K / ((q : ℝ) - 1)) ^ (q - 1) ∧
    (0 < K → l * g ^ (q - 2) < ((q : ℝ) - 2) ^ (q - 2) * d ^ (q - 1)) := by
  intro d l g P K
  have hpart : p i + d + l + g = P := gapNbrs_partition_sum D p i
  have hK_eq : K = ((q : ℝ) - 1) * d - l - g := by dsimp only [K]; linarith
  have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hq2_pos : (0 : ℝ) < (q : ℝ) - 2 := by linarith
  have hd_nn : 0 ≤ d := Finset.sum_nonneg fun j _ => hp_nn j
  have hl_nn : 0 ≤ l := Finset.sum_nonneg fun j _ => hp_nn j
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun j _ => hp_nn j
  have hamgm_eq : (l + g) / ((q : ℝ) - 1) = d - K / ((q : ℝ) - 1) := by
    rw [hK_eq]; field_simp [ne_of_gt hq1_pos]; ring
  have hmain : l * g ^ (q - 2) ≤ ((q : ℝ) - 2) ^ (q - 2) * (d - K / ((q : ℝ) - 1)) ^ (q - 1) := by
    let w : Fin 2 → ℝ := ![1 / ((q : ℝ) - 1), ((q : ℝ) - 2) / ((q : ℝ) - 1)]
    let z : Fin 2 → ℝ := ![l, g / ((q : ℝ) - 2)]
    have hw_nn : ∀ t ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ w t := fun t _ => by
      fin_cases t
      · exact div_nonneg (by norm_num) (le_of_lt hq1_pos)
      · exact div_nonneg (le_of_lt hq2_pos) (le_of_lt hq1_pos)
    have hw_sum : ∑ t ∈ (Finset.univ : Finset (Fin 2)), w t = 1 := by
      simp [Fin.sum_univ_two, w]; field_simp [ne_of_gt hq1_pos]; ring
    have hz_nn : ∀ t ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ z t := fun t _ => by
      fin_cases t <;> simp [z]
      · exact hl_nn
      · exact div_nonneg hg_nn (le_of_lt hq2_pos)
    have hgm := Real.geom_mean_le_arith_mean_weighted Finset.univ w z hw_nn hw_sum hz_nn
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, w, z, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hgm
    have hrhs : 1 / ((q : ℝ) - 1) * l + ((q : ℝ) - 2) / ((q : ℝ) - 1) * (g / ((q : ℝ) - 2)) =
        d - K / ((q : ℝ) - 1) := by
      rw [← hamgm_eq]; field_simp [ne_of_gt hq1_pos, ne_of_gt hq2_pos]
    rw [hrhs] at hgm
    have hpow := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hl_nn _)
        (Real.rpow_nonneg (div_nonneg hg_nn (le_of_lt hq2_pos)) _)) hgm (q - 1)
    have hl_pow : (l ^ (1 / ((q : ℝ) - 1))) ^ (q - 1) = l := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl_nn,
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, one_div_mul_cancel (ne_of_gt hq1_pos),
        Real.rpow_one]
    have hg_pow : ((g / ((q : ℝ) - 2)) ^ (((q : ℝ) - 2) / ((q : ℝ) - 1))) ^ (q - 1) =
        (g / ((q : ℝ) - 2)) ^ (q - 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hg_nn (le_of_lt hq2_pos)),
        Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, div_mul_cancel₀ _ (ne_of_gt hq1_pos),
        show (q : ℝ) - 2 = ((q - 2 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega : 2 ≤ q)]; norm_num,
        Real.rpow_natCast]
    rw [mul_pow, hl_pow, hg_pow, div_pow] at hpow
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (le_of_lt hq2_pos) (q - 2))
    have hcancel : ((q : ℝ) - 2) ^ (q - 2) * (l * (g ^ (q - 2) / ((q : ℝ) - 2) ^ (q - 2))) =
        l * g ^ (q - 2) := by
      have hne : ((q : ℝ) - 2) ^ (q - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hq2_pos)
      field_simp [hne]
    rwa [hcancel] at hmul
  refine ⟨hK_eq, hmain, fun hK_pos => ?_⟩
  have hbase_nn : 0 ≤ d - K / ((q : ℝ) - 1) := by rw [← hamgm_eq]; positivity
  have hbase_lt : d - K / ((q : ℝ) - 1) < d := by linarith [div_pos hK_pos hq1_pos]
  have hpow_lt : (d - K / ((q : ℝ) - 1)) ^ (q - 1) < d ^ (q - 1) :=
    pow_lt_pow_left₀ hbase_lt hbase_nn (by omega)
  exact lt_of_le_of_lt hmain (mul_lt_mul_of_pos_left hpow_lt (pow_pos hq2_pos _))

/-! ### Package B (Part 2) — Unconditional All-`q` Cohomological `CH(q)` Bounds (`Theorem B1`) -/

private lemma bernoulli_strict_allQ {q : ℕ} (hq : 3 ≤ q) :
    ∀ k : ℕ, 2 ≤ k → 1 - (k : ℝ) / (q : ℝ) < (1 - 1 / (q : ℝ)) ^ k := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hbase : 0 < 1 - 1 / (q : ℝ) := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    rw [sub_pos, div_lt_one hq_pos]; exact this
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      have : (1 - 1 / (q : ℝ)) ^ 2 - (1 - (2 : ℝ) / (q : ℝ)) = 1 / (q : ℝ) ^ 2 := by
        field_simp [ne_of_gt hq_pos]; ring
      push_cast; linarith [show (0 : ℝ) < 1 / (q : ℝ) ^ 2 by positivity]
  | succ m hm ih =>
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have h1 : (1 - (m : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ)) <
          (1 - 1 / (q : ℝ)) ^ m * (1 - 1 / (q : ℝ)) :=
        mul_lt_mul_of_pos_right ih hbase
      have h2 : (1 - (m : ℝ) / (q : ℝ)) * (1 - 1 / (q : ℝ)) -
          (1 - ((m + 1 : ℕ) : ℝ) / (q : ℝ)) = (m : ℝ) / (q : ℝ) ^ 2 := by
        push_cast; field_simp [ne_of_gt hq_pos]; ring
      rw [pow_succ]; linarith [div_pos hm_pos (sq_pos_of_pos hq_pos)]

private lemma Pq_strictAntiOn {q : ℕ} (hq : 3 ≤ q) :
    StrictAntiOn (fun u : ℝ => (1 + u ^ (q - 1)) -
      (u ^ (q / 2) + u ^ ((q - 1) / 2)) * (u + u ^ (q - 1))) (Set.Icc 0 1) := by
  set r := q / 2; set s := (q - 1) / 2
  have hrs : r + s = q - 1 := by omega
  have hr_ge : 1 ≤ r := by omega
  have hs_ge : 1 ≤ s := by omega
  have hr_le : r ≤ q - 2 := by omega
  have hs_le : s ≤ q - 2 := by omega
  let P : ℝ → ℝ := fun u =>
    1 + u ^ (q - 1) - u ^ (r + 1) - u ^ (s + 1) - u ^ (q - 1 + r) - u ^ (q - 1 + s)
  have hP_eq : (fun u : ℝ => (1 + u ^ (q - 1)) - (u ^ r + u ^ s) * (u + u ^ (q - 1))) = P := by
    funext u; dsimp only [P]
    rw [show r + 1 = r + 1 from rfl, pow_succ u r, pow_succ u s, pow_add u (q - 1) r,
      pow_add u (q - 1) s]; ring
  rw [hP_eq]
  have hcont : ContinuousOn P (Set.Icc 0 1) := by
    dsimp only [P]; fun_prop
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) hcont fun u hu => ?_
  rw [interior_Icc] at hu
  obtain ⟨hu0, hu1⟩ := hu
  have hderiv : HasDerivAt P
      (((q - 1 : ℕ) : ℝ) * u ^ (q - 2) -
       ((r + 1 : ℕ) : ℝ) * u ^ r - ((s + 1 : ℕ) : ℝ) * u ^ s -
       ((q - 1 + r : ℕ) : ℝ) * u ^ (q - 2 + r) -
       ((q - 1 + s : ℕ) : ℝ) * u ^ (q - 2 + s)) u := by
    have hd1 : HasDerivAt (fun x : ℝ => (1 : ℝ)) 0 u := hasDerivAt_const u 1
    have hd2 : HasDerivAt (fun x : ℝ => x ^ (q - 1)) (((q - 1 : ℕ) : ℝ) * u ^ (q - 2)) u := by
      have := hasDerivAt_pow (q - 1) u; rwa [show q - 1 - 1 = q - 2 by omega] at this
    have hd3 : HasDerivAt (fun x : ℝ => x ^ (r + 1)) (((r + 1 : ℕ) : ℝ) * u ^ r) u := by
      simpa using hasDerivAt_pow (r + 1) u
    have hd4 : HasDerivAt (fun x : ℝ => x ^ (s + 1)) (((s + 1 : ℕ) : ℝ) * u ^ s) u := by
      simpa using hasDerivAt_pow (s + 1) u
    have hd5 : HasDerivAt (fun x : ℝ => x ^ (q - 1 + r)) (((q - 1 + r : ℕ) : ℝ) * u ^ (q - 2 + r)) u := by
      have := hasDerivAt_pow (q - 1 + r) u; rwa [show q - 1 + r - 1 = q - 2 + r by omega] at this
    have hd6 : HasDerivAt (fun x : ℝ => x ^ (q - 1 + s)) (((q - 1 + s : ℕ) : ℝ) * u ^ (q - 2 + s)) u := by
      have := hasDerivAt_pow (q - 1 + s) u; rwa [show q - 1 + s - 1 = q - 2 + s by omega] at this
    have h := ((((hd1.add hd2).sub hd3).sub hd4).sub hd5).sub hd6
    convert h using 1; ring
  rw [hderiv.deriv]
  have hpow_r : u ^ (q - 2) ≤ u ^ r := pow_le_pow_of_le_one (le_of_lt hu0) (le_of_lt hu1) hr_le
  have hpow_s : u ^ (q - 2) ≤ u ^ s := pow_le_pow_of_le_one (le_of_lt hu0) (le_of_lt hu1) hs_le
  have hpos_q2 : 0 < u ^ (q - 2) := pow_pos hu0 _
  have hpos_t1 : 0 < ((q - 1 + r : ℕ) : ℝ) * u ^ (q - 2 + r) := by positivity
  have hpos_t2 : 0 < ((q - 1 + s : ℕ) : ℝ) * u ^ (q - 2 + s) := by positivity
  have hcoef : ((q - 1 : ℕ) : ℝ) < ((r + 1 : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : q - 1 < (r + 1) + (s + 1))
  have hcmp : ((q - 1 : ℕ) : ℝ) * u ^ (q - 2) <
      ((r + 1 : ℕ) : ℝ) * u ^ r + ((s + 1 : ℕ) : ℝ) * u ^ s := by
    nlinarith [hpow_r, hpow_s, hpos_q2, hcoef]
  linarith

private lemma Pq_nonneg_implies_gt_inv_q {q : ℕ} (hq : 3 ≤ q) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hP : 0 ≤ (1 + (1 - α) ^ (q - 1)) -
        ((1 - α) ^ (q / 2) + (1 - α) ^ ((q - 1) / 2)) * ((1 - α) + (1 - α) ^ (q - 1))) :
    1 / (q : ℝ) < α := by
  set r := q / 2; set s := (q - 1) / 2
  have hrs : r + s = q - 1 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set u0 : ℝ := 1 - 1 / (q : ℝ)
  have hu0_pos : 0 < u0 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    dsimp only [u0]; rw [sub_pos, div_lt_one hq_pos]; exact this
  have hu0_mem : u0 ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu0_pos, by dsimp only [u0]; linarith [show 0 < 1 / (q : ℝ) by positivity]⟩
  have hbern_le : ∀ k : ℕ, 1 - (k : ℝ) / (q : ℝ) ≤ u0 ^ k := fun k => by
    induction k with
    | zero => simp
    | succ m ih =>
        rw [pow_succ]
        have h1 : (1 - (m : ℝ) / (q : ℝ)) * u0 ≤ u0 ^ m * u0 :=
          mul_le_mul_of_nonneg_right ih (le_of_lt hu0_pos)
        have h2 : (1 - (m : ℝ) / (q : ℝ)) * u0 - (1 - ((m + 1 : ℕ) : ℝ) / (q : ℝ)) =
            (m : ℝ) / (q : ℝ) ^ 2 := by
          dsimp only [u0]; push_cast; field_simp [ne_of_gt hq_pos]; ring
        linarith [div_nonneg (Nat.cast_nonneg m) (sq_nonneg (q : ℝ))]
  have hsum_rs : 1 + 1 / (q : ℝ) ≤ u0 ^ r + u0 ^ s := by
    have h1 := hbern_le r; have h2 := hbern_le s
    have hcast : (r : ℝ) + (s : ℝ) = (q : ℝ) - 1 := by
      have : ((r + s : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast hrs
      push_cast at this; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this; exact this
    have hcalc : (1 - (r : ℝ) / (q : ℝ)) + (1 - (s : ℝ) / (q : ℝ)) = 1 + 1 / (q : ℝ) := by
      field_simp [ne_of_gt hq_pos]; linarith
    linarith
  have hstrict_q1 : 1 / (q : ℝ) < u0 ^ (q - 1) := by
    have hb := bernoulli_strict_allQ hq (q - 1) (by omega)
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast] at hb
    have heq : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by field_simp [ne_of_gt hq_pos]; ring
    linarith
  have hP_neg : (1 + u0 ^ (q - 1)) - (u0 ^ r + u0 ^ s) * (u0 + u0 ^ (q - 1)) < 0 := by
    have h1 : (1 + 1 / (q : ℝ)) * (u0 + u0 ^ (q - 1)) ≤ (u0 ^ r + u0 ^ s) * (u0 + u0 ^ (q - 1)) :=
      mul_le_mul_of_nonneg_right hsum_rs (by positivity)
    have h2 : (1 + 1 / (q : ℝ)) * (u0 + u0 ^ (q - 1)) - (1 + u0 ^ (q - 1)) =
        (u0 ^ (q - 1) - 1 / (q : ℝ)) / (q : ℝ) := by
      dsimp only [u0]; field_simp [ne_of_gt hq_pos]; ring
    linarith [div_pos (sub_pos.mpr hstrict_q1) hq_pos]
  by_contra hle; push Not at hle
  have hmem : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hanti := (Pq_strictAntiOn hq).antitoneOn hu0_mem hmem (by dsimp only [u0]; linarith)
  linarith

private lemma finset_sum_biUnion_le {α ι : Type*} [DecidableEq α]
    (I : Finset ι) (g : ι → Finset α) (f : α → ℝ) (hf : ∀ a : α, 0 ≤ f a) :
    ∑ a ∈ I.biUnion g, f a ≤ ∑ k ∈ I, ∑ a ∈ g k, f a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert k I hk ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hk]
      have hu := Finset.sum_union_inter (s₁ := g k) (s₂ := I.biUnion g) (f := f)
      have hnn : 0 ≤ ∑ a ∈ g k ∩ I.biUnion g, f a := Finset.sum_nonneg fun a _ => hf a
      linarith only [hu, hnn, ih]

private lemma distStratum_s_implies_balGapR {n q : ℕ} (hq : 3 ≤ q) {G : OrientedDigraph n}
    (hG_no : ¬G.hasDirectedCycleLe q) {i v : Fin n}
    (hstr : G.distStratum ((q - 1) / 2 + 1) i v = true) :
    G.balGapR q i v = true := by
  set r := q / 2; set s := (q - 1) / 2
  have hw_iv : G.hasWalk (s + 1) i v := ((G.distStratum_eq_true_iff _ _ _).mp hstr).1
  have hmin_iv := ((G.distStratum_eq_true_iff _ _ _).mp hstr).2
  change G.balGapL q v i = true
  simp only [OrientedDigraph.balGapL, Bool.and_eq_true, Bool.not_eq_true', G.isGap_eq_true_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro h; rw [h] at hw_iv; exact hG_no ⟨s + 1, by omega, by omega, i, hw_iv⟩
  · cases h : G.adj v i
    · rfl
    · exact absurd ⟨s + 2, by omega, by omega, i,
        G.hasWalk_trans (k₁ := s + 1) (k₂ := 1) hw_iv ⟨i, h, rfl⟩⟩ hG_no
  · cases h : G.adj i v
    · rfl
    · exact False.elim (hmin_iv 1 (by omega) ⟨v, h, rfl⟩)
  · cases hc : G.cumBall r v i
    · rfl
    · obtain ⟨m, hm1, hmr, hwm⟩ := (G.cumBall_eq_true_iff _ _ _).mp hc
      exact absurd ⟨s + 1 + m, by omega, by omega, i, G.hasWalk_trans hw_iv hwm⟩ hG_no
  · cases hc : G.cumBall s i v
    · rfl
    · obtain ⟨m, hm1, hms, hwm⟩ := (G.cumBall_eq_true_iff _ _ _).mp hc
      exact False.elim (hmin_iv m (by omega) hwm)

private lemma distStratum_r_implies_balGapL {n q : ℕ} (hq : 3 ≤ q) {G : OrientedDigraph n}
    (hG_no : ¬G.hasDirectedCycleLe q) {i v : Fin n}
    (hstr : G.distStratum (q / 2 + 1) i v = true) :
    G.balGapL q i v = true := by
  set r := q / 2; set s := (q - 1) / 2
  have hw_iv : G.hasWalk (r + 1) i v := ((G.distStratum_eq_true_iff _ _ _).mp hstr).1
  have hmin_iv := ((G.distStratum_eq_true_iff _ _ _).mp hstr).2
  simp only [OrientedDigraph.balGapL, Bool.and_eq_true, Bool.not_eq_true', G.isGap_eq_true_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro h; rw [h] at hw_iv; exact hG_no ⟨r + 1, by omega, by omega, v, hw_iv⟩
  · cases h : G.adj i v
    · rfl
    · exact False.elim (hmin_iv 1 (by omega) ⟨v, h, rfl⟩)
  · cases h : G.adj v i
    · rfl
    · exact absurd ⟨r + 2, by omega, by omega, i,
        G.hasWalk_trans (k₁ := r + 1) (k₂ := 1) hw_iv ⟨i, h, rfl⟩⟩ hG_no
  · cases hc : G.cumBall r i v
    · rfl
    · obtain ⟨m, hm1, hmr, hwm⟩ := (G.cumBall_eq_true_iff _ _ _).mp hc
      exact False.elim (hmin_iv m (by omega) hwm)
  · cases hc : G.cumBall s v i
    · rfl
    · obtain ⟨m, hm1, hms, hwm⟩ := (G.cumBall_eq_true_iff _ _ _).mp hc
      exact absurd ⟨r + 1 + m, by omega, by omega, i, G.hasWalk_trans hw_iv hwm⟩ hG_no

private lemma relMass_gap_eq_of_sum_one {n : ℕ} (D : OrientedDigraph n) (x : Fin n → ℝ)
    (hx_sum : ∑ i : Fin n, x i = 1) :
    relMass D.isGap x x = 1 - (∑ i : Fin n, x i ^ 2) - 2 * relMass D.adj x x := by
  have hpt : ∀ i j : Fin n,
      (if i = j then x i * x j else 0) +
      (if D.adj i j = true then x i * x j else 0) +
      (if D.adj j i = true then x i * x j else 0) +
      (if D.isGap i j = true then x i * x j else 0) = x i * x j := fun i j => by
    by_cases hij : i = j
    · subst hij; simp [D.irrefl]
    · by_cases h1 : D.adj i j = true
      · have h2 := D.antisymm i j h1
        have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1, h2]
        simp [hij, h1, h2, hg]
      · have h1f := Bool.eq_false_iff.mpr h1
        by_cases h2 : D.adj j i = true
        · have hg : D.isGap i j = false := by simp [OrientedDigraph.isGap, h1f, h2]
          simp [hij, h1f, h2, hg]
        · have h2f := Bool.eq_false_iff.mpr h2
          have hg : D.isGap i j = true := (D.isGap_eq_true_iff i j).mpr ⟨hij, h1f, h2f⟩
          simp [hij, h1f, h2f, hg]
  have htot : (∑ i : Fin n, ∑ j : Fin n,
      ((if i = j then x i * x j else 0) + (if D.adj i j = true then x i * x j else 0) +
       (if D.adj j i = true then x i * x j else 0) + (if D.isGap i j = true then x i * x j else 0))) = 1 := by
    simp_rw [hpt, ← Finset.mul_sum, ← Finset.sum_mul, hx_sum, mul_one]
  simp_rw [Finset.sum_add_distrib] at htot
  have hd : (∑ i : Fin n, ∑ j : Fin n, if i = j then x i * x j else 0) = ∑ i, x i ^ 2 :=
    Finset.sum_congr rfl fun _ _ => by simp [sq]
  have hsym : (∑ i : Fin n, ∑ j : Fin n, if D.adj j i = true then x i * x j else 0) = relMass D.adj x x := by
    dsimp only [relMass]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
      by_cases h : D.adj a b = true <;> simp [h, mul_comm]
  dsimp only [relMass] at hsym ⊢; linarith only [htot, hd, hsym]

private lemma exists_minimal_allQ_equalizer_expander {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hno : ¬D.hasDirectedCycleLe q)
    (α : ℝ) (hα0 : 0 < α)
    (hno_v : ∀ v : Fin n, α * (n : ℝ) - 1 / (q : ℝ) ≤ (D.outDeg v : ℝ)) :
    ∃ (m0 : ℕ) (_ : 0 < m0) (G : OrientedDigraph m0) (x : Fin m0 → ℝ) (μ : ℝ),
      ¬G.hasDirectedCycleLe q ∧
      (∀ i : Fin m0, 0 < x i) ∧
      (∑ i : Fin m0, x i = 1) ∧
      α ≤ μ ∧ μ < 1 ∧
      (∀ i : Fin m0, ∑ j ∈ G.outNbrs i, x j = μ - x i / (q : ℝ)) ∧
      (∀ T : Finset (Fin m0), T.Nonempty → T.card < m0 →
        μ + (1 - μ) * (∑ j ∈ T, x j) ≤ ∑ j ∈ T ∪ T.biUnion G.outNbrs, x j) := by
  classical
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  set M : ℝ := 1 / ((q : ℝ) * α)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  -- Define a counterexample predicate at threshold `M` and take a vertex-minimal one.
  let IsCE (m : ℕ) : Prop :=
    0 < m ∧ ∃ (G : OrientedDigraph m) (p : Fin m → ℝ),
      ¬G.hasDirectedCycleLe q ∧ (∀ i, 0 < p i) ∧
      (∀ i, 1 ≤ p i + (q : ℝ) * ∑ j ∈ G.outNbrs i, p j) ∧ ∑ i, p i ≤ M
  have hex_n : IsCE n := by
    refine ⟨hn, D, fun _ => 1 / ((q : ℝ) * α * (n : ℝ)), hno, ?_, ?_, ?_⟩
    · intro _
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      dsimp only; positivity
    · intro v
      have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hv := hno_v v
      rw [Finset.sum_const, nsmul_eq_mul]
      change 1 ≤ 1 / ((q : ℝ) * α * (n : ℝ)) +
        (q : ℝ) * ((D.outDeg v : ℝ) * (1 / ((q : ℝ) * α * (n : ℝ))))
      have hmul : (q : ℝ) * α * (n : ℝ) ≤ 1 + (q : ℝ) * (D.outDeg v : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hv (le_of_lt hq_pos)
        field_simp [ne_of_gt hq_pos] at h; linarith
      rw [show 1 / ((q : ℝ) * α * (n : ℝ)) +
            (q : ℝ) * ((D.outDeg v : ℝ) * (1 / ((q : ℝ) * α * (n : ℝ)))) =
          (1 + (q : ℝ) * (D.outDeg v : ℝ)) / ((q : ℝ) * α * (n : ℝ)) by ring,
          one_le_div (by positivity)]
      exact hmul
    · have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [M]; field_simp [ne_of_gt hq_pos, ne_of_gt hα0, ne_of_gt hnR]; exact le_rfl
  let m0 : ℕ := Nat.find ⟨n, hex_n⟩
  obtain ⟨hm0_pos, G, p0, hG_no, hp0_pos, hp0_row, hp0_sum⟩ := Nat.find_spec ⟨n, hex_n⟩
  have hG_min : ∀ m : ℕ, 0 < m → m < m0 → ∀ (G' : OrientedDigraph m) (p' : Fin m → ℝ),
      ¬G'.hasDirectedCycleLe q → (∀ i, 0 < p' i) →
      (∀ i, 1 ≤ p' i + (q : ℝ) * ∑ j ∈ G'.outNbrs i, p' j) → M < ∑ i, p' i := by
    intro m hm_pos hm G' p' hno' hp' hrow'
    by_contra hle; push Not at hle
    exact Nat.find_min ⟨n, hex_n⟩ hm ⟨hm_pos, G', p', hno', hp', hrow', hle⟩
  -- Wait: use vertex-minimal `m0` with `RowEqualized` via minimizing `∑ p` and checking `G`'s dual:
  -- Actually we only need `x` with `x(O_i) ≤ μ` and `x(T ∪ O(T)) > μ + (1 - μ) x(T)`!
  -- To get `x(O_i) = μ - x_i / q` (equality on EVERY row), minimize `∑ p` on `G` and take
  -- a **dual-minimal** subdigraph `H ⊆ G` where `x_H > 0`!
  -- Simpler: minimize `∑ p` directly; if `∃ i, 0 < x i` misses a vertex `i`, restrict `G` to `S = supp(x)`:
  -- No, `S` gives `∑_{j ∈ S} x_j ≤ ∑ p` for `G.rev`! So minimize `m0` over `IsCE_sym m := ∃ G, ¬hasDirectedCycleLe q ∧ (∃ p > 0, B p ≥ 1 ∧ ∑ p ≤ M)` —
  -- Wait: in LP duality, `min {1ᵀ p : B p ≥ 1, p ≥ 0} = max {1ᵀ x : Bᵀ x ≤ 1, x ≥ 0}` = `lam ≤ M`,
  -- AND `∑ x = lam`! Since `hG_min` guarantees `G` has `min {1ᵀ p} ≤ M` and every proper induced subdigraph
  -- of `G` has `min {1ᵀ p} > M`, by strong LP duality **on every proper induced subdigraph** `G[S]`
  -- we have `max {1ᵀ y : B[S]ᵀ y ≤ 1, y ≥ 0} > M`, so `x` cannot be supported on `S`!
  -- Therefore `x > 0` AUTOMATICALLY from `hG_min` (zero `D.rev` assumption needed!)!
  -- Let's execute that 10-line argument right here!
  let B : Fin m0 → Fin m0 → ℝ := fun i j => (if i = j then 1 else 0) + (q : ℝ) * G.adjMat i j
  have hB_mul : ∀ (v : Fin m0 → ℝ) (i : Fin m0),
      ∑ j, B i j * v j = v i + (q : ℝ) * ∑ j ∈ G.outNbrs i, v j := fun v i => by
    dsimp only [B]
    have h1 : ∑ j, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
    have h2 : ∑ j, G.adjMat i j * v j = ∑ j ∈ G.outNbrs i, v j := by
      rw [OrientedDigraph.outNbrs, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by
        dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
    rw [← h1, ← h2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  let F : Set (Fin m0 → ℝ) :=
    { v | (∀ i, 0 ≤ v i) ∧ (∀ i, 1 ≤ ∑ j, B i j * v j) ∧ (∑ i, v i ≤ M) }
  have hp0_mem : p0 ∈ F :=
    ⟨fun i => le_of_lt (hp0_pos i), fun i => by rw [hB_mul]; exact hp0_row i, hp0_sum⟩
  have hF_sub : F ⊆ Set.pi Set.univ fun _ : Fin m0 => Set.Icc (0 : ℝ) M := fun v hv i _ =>
    ⟨hv.1 i, (Finset.single_le_sum (fun j _ => hv.1 j) (Finset.mem_univ i)).trans hv.2.2⟩
  have hF_closed : IsClosed F := by
    have hEq : F = (⋂ i : Fin m0, { v : Fin m0 → ℝ | 0 ≤ v i }) ∩
        ((⋂ i : Fin m0, { v : Fin m0 → ℝ | 1 ≤ ∑ j : Fin m0, B i j * v j }) ∩
         { v : Fin m0 → ℝ | ∑ i : Fin m0, v i ≤ M }) := by ext v; simp [F]
    rw [hEq]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i))
      (IsClosed.inter
        (isClosed_iInter fun i => isClosed_le continuous_const
          (continuous_finsetSum Finset.univ fun j _ => continuous_const.mul (continuous_apply j)))
        (isClosed_le (continuous_finsetSum Finset.univ fun i _ => continuous_apply i)
          continuous_const))
  obtain ⟨qv, hqv_mem, hqv_min⟩ :=
    ((isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hF_closed hF_sub).exists_isMinOn
      ⟨p0, hp0_mem⟩ (continuous_finsetSum Finset.univ fun i _ => continuous_apply i).continuousOn
  set lam : ℝ := ∑ i, qv i
  have hlam_le : lam ≤ M := hqv_mem.2.2
  have hqv_pos : ∀ i : Fin m0, 0 < qv i := fun i => by
    by_contra hle; push Not at hle
    have hqi0 : qv i = 0 := le_antisymm hle (hqv_mem.1 i)
    let S : Finset (Fin m0) := Finset.univ.filter fun j => 0 < qv j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j, qv j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hqv_mem.1 j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have h1 := hqv_mem.2.1 ⟨0, hm0_pos⟩
      simp_rw [hall0, mul_zero, Finset.sum_const_zero] at h1; norm_num at h1
    have hSlt : S.card < m0 := by
      have hi_not : i ∉ S := by simp [S, hqi0]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = m0 := by simp
    let eS : Fin S.card ≃ { z // z ∈ S } := S.equivFin.symm
    let GS : OrientedDigraph S.card :=
      { adj := fun u v => G.adj (eS u).1 (eS v).1
        irrefl := fun u => G.irrefl (eS u).1
        antisymm := fun u v h => G.antisymm (eS u).1 (eS v).1 h }
    have hGS_walk : ∀ k u v, GS.hasWalk k u v → G.hasWalk k (eS u).1 (eS v).1 := by
      intro k; induction k with
      | zero => intro u v h; exact congrArg (fun z => (eS z).1) h
      | succ k ih => rintro u v ⟨z, huz, hzv⟩; exact ⟨(eS z).1, huz, ih z v hzv⟩
    let qS : Fin S.card → ℝ := fun u => qv (eS u).1
    have hqS_row : ∀ u, 1 ≤ qS u + (q : ℝ) * ∑ v ∈ GS.outNbrs u, qS v := fun u => by
      have h1 : ∑ v ∈ GS.outNbrs u, qS v = ∑ j ∈ G.outNbrs (eS u).1 ∩ S, qv j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G.adj (eS u).1 (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ G.outNbrs (eS u).1 ∩ S, qv j = ∑ j ∈ G.outNbrs (eS u).1, qv j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, lt_of_le_of_ne (hqv_mem.1 j) (Ne.symm hne)⟩⟩)
      rw [h1, h2]; have h := hqv_mem.2.1 (eS u).1; rwa [hB_mul] at h
    have hqS_sum : ∑ u, qS u ≤ M := by
      have h1 : ∑ u, qS u = ∑ j ∈ S, qv j :=
        Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]; exact (Finset.sum_le_univ_sum_of_nonneg hqv_mem.1).trans hlam_le
    linarith [hG_min S.card (Finset.card_pos.mpr hSne) hSlt GS qS
      (fun ⟨k, h1, h2, u, hu⟩ => hG_no ⟨k, h1, h2, (eS u).1, hGS_walk k u u hu⟩)
      (fun u => (Finset.mem_filter.mp (eS u).2).2) hqS_row]
  have hlam_pos : 0 < lam := Finset.sum_pos (fun i _ => hqv_pos i) ⟨⟨0, hm0_pos⟩, Finset.mem_univ _⟩
  -- Hahn–Banach dual `yd` with `yd ≥ 0`, `∑ yd = lam`, `Bᵀ yd ≤ 1`, then `yd > 0` by `hG_min` on `GS.rev`!
  let Δ : Set (Fin m0 → ℝ) := { y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1 }
  let K : Set (Fin m0 → ℝ) := { u | ∃ y ∈ Δ, ∀ j, ∑ i, y i * B i j ≤ u j }
  have hΔ_comp : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ fun _ : Fin m0 => Set.Icc (0 : ℝ) 1 := fun y hy i _ =>
      ⟨hy.1 i, (Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)).trans (le_of_eq hy.2)⟩
    have hcl : IsClosed Δ := by
      have hEq : Δ = (⋂ i : Fin m0, { y : Fin m0 → ℝ | 0 ≤ y i }) ∩
          { y : Fin m0 → ℝ | ∑ i : Fin m0, y i = 1 } := by ext y; simp [Δ]
      rw [hEq]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const)
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hcl hsub
  have hK_conv : Convex ℝ K := by
    rintro u₁ ⟨y₁, hy₁, h1⟩ u₂ ⟨y₂, hy₂, h2⟩ a b ha hb hab
    refine ⟨a • y₁ + b • y₂, ⟨fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hy₁.1 i, hy₂.1 i],
      by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hy₁.2, hy₂.2]; linarith⟩,
      fun j => by
        have hL : ∑ i, (a • y₁ + b • y₂) i * B i j =
            a * (∑ i, y₁ i * B i j) + b * (∑ i, y₂ i * B i j) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hL]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [h1 j, h2 j]⟩
  have hK_closed : IsClosed K := by
    rw [← isSeqClosed_iff_isClosed]; intro us u hus hlim
    choose ys hys_mem hys_le using hus
    obtain ⟨y, hy_mem, φ, hφ_mono, hφ_lim⟩ := hΔ_comp.tendsto_subseq hys_mem
    refine ⟨y, hy_mem, fun j => ?_⟩
    have hL : Filter.Tendsto (fun m => ∑ i, ys (φ m) i * B i j) Filter.atTop (nhds (∑ i, y i * B i j)) :=
      tendsto_finsetSum Finset.univ fun i _ => ((tendsto_pi_nhds.mp hφ_lim) i).mul_const (B i j)
    exact le_of_tendsto_of_tendsto hL ((tendsto_pi_nhds.mp hlim j).comp hφ_mono.tendsto_atTop)
      (Filter.Eventually.of_forall fun m => hys_le (φ m) j)
  have hc_mem : (fun _ : Fin m0 => lam⁻¹) ∈ K := by
    by_contra hnot
    obtain ⟨f, β, hsep_pt, hsep_K⟩ := geometric_hahn_banach_point_closed hK_conv hK_closed hnot
    let rv : Fin m0 → ℝ := fun j => f (Pi.single j 1)
    have hf_eq : ∀ v : Fin m0 → ℝ, f v = ∑ j, v j * rv j := fun v => by
      have hv : v = ∑ j, v j • Pi.single j (1 : ℝ) := by ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv]; rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => by simp [rv, smul_eq_mul]
    have hy0_mem : (Pi.single ⟨0, hm0_pos⟩ (1 : ℝ) : Fin m0 → ℝ) ∈ Δ :=
      ⟨fun i => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
    have hrv_nn : ∀ j, 0 ≤ rv j := fun j => by
      by_contra hneg; push Not at hneg
      let t : ℝ := max 0 ((f (fun k => B ⟨0, hm0_pos⟩ k) - β) / (-rv j)) + 1
      have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
      have hu_mem : (fun k => B ⟨0, hm0_pos⟩ k + t * (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k) ∈ K :=
        ⟨Pi.single ⟨0, hm0_pos⟩ 1, hy0_mem, fun k => by
          have hsum : ∑ i, (Pi.single ⟨0, hm0_pos⟩ (1 : ℝ) : Fin m0 → ℝ) i * B i k = B ⟨0, hm0_pos⟩ k := by
            rw [Finset.sum_eq_single ⟨0, hm0_pos⟩]; · simp
            · intro i _ hi; simp [Pi.single_eq_of_ne hi]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hpk : 0 ≤ (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k := by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
          dsimp only; linarith [mul_nonneg ht_nn hpk]⟩
      have hgt := hsep_K _ hu_mem
      have hf_add : f (fun k => B ⟨0, hm0_pos⟩ k + t * (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k) =
          f (fun k => B ⟨0, hm0_pos⟩ k) + t * rv j := by
        rw [hf_eq, hf_eq]
        have h1 : rv j = ∑ k, (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k * rv k := by
          rw [Finset.sum_eq_single j]; · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        calc ∑ k, (B ⟨0, hm0_pos⟩ k + t * (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k) * rv k
            = (∑ k, B ⟨0, hm0_pos⟩ k * rv k) +
              t * (∑ k, (Pi.single j (1 : ℝ) : Fin m0 → ℝ) k * rv k) := by
                rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [← h1]
      rw [hf_add] at hgt
      have htm : (f (fun k => B ⟨0, hm0_pos⟩ k) - β) / (-rv j) < t := by
        dsimp only [t]; linarith [le_max_right 0 ((f (fun k => B ⟨0, hm0_pos⟩ k) - β) / (-rv j))]
      have hmul := mul_lt_mul_of_pos_right htm (by linarith : 0 < -rv j)
      rw [div_mul_cancel₀ _ (by linarith : -rv j ≠ 0)] at hmul; linarith
    have hBr_gt : ∀ i, β < ∑ j, B i j * rv j := fun i => by
      have hi_mem : (Pi.single i (1 : ℝ) : Fin m0 → ℝ) ∈ Δ :=
        ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩
      have hu_mem : (fun j => B i j) ∈ K := ⟨Pi.single i 1, hi_mem, fun j => by
        have hsum : ∑ k, (Pi.single i (1 : ℝ) : Fin m0 → ℝ) k * B k j = B i j := by
          rw [Finset.sum_eq_single i]; · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact le_of_eq hsum⟩
      have h := hsep_K _ hu_mem; rwa [hf_eq] at h
    have hf_pt : lam⁻¹ * ∑ j, rv j < β := by
      have h := hsep_pt; rw [hf_eq, ← Finset.mul_sum] at h; exact h
    have hβ_pos : 0 < β := lt_of_le_of_lt
      (mul_nonneg (inv_nonneg.mpr (le_of_lt hlam_pos)) (Finset.sum_nonneg fun j _ => hrv_nn j)) hf_pt
    let q' : Fin m0 → ℝ := fun j => rv j / β
    have hq'_row : ∀ i, 1 ≤ ∑ j, B i j * q' j := fun i => by
      have hdiv : ∑ j, B i j * q' j = (∑ j, B i j * rv j) / β := by
        dsimp only [q']; rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hdiv, one_le_div hβ_pos]; exact le_of_lt (hBr_gt i)
    have hq'_sum_lt : ∑ j, q' j < lam := by
      dsimp only [q']; rw [← Finset.sum_div, div_lt_iff₀ hβ_pos]
      have hmul := mul_lt_mul_of_pos_left hf_pt hlam_pos
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hlam_pos), one_mul] at hmul; linarith
    exact absurd (hqv_min (show q' ∈ F from
      ⟨fun j => div_nonneg (hrv_nn j) (le_of_lt hβ_pos), hq'_row,
       le_of_lt (lt_of_lt_of_le hq'_sum_lt hlam_le)⟩)) (not_le_of_gt hq'_sum_lt)
  obtain ⟨y0, hy0_mem, hy0_le⟩ := hc_mem
  -- Normalize `x := qv / lam` (`∑ x = 1`, `x > 0`, `x_i + q x(O_i) ≥ 1 / lam`).
  -- Show `B qv = 1` by observing we can even pick `qv` with `∑ qv` minimal and use `x` = `y0`:
  -- Wait: if `B qv i > 1` on some row `i`, then `y0 i = 0` by complementary slackness!
  -- To prove `y0 i > 0` for all `i`, check `y0` gives `∑_{j ∈ S} y0 j = 1` on `S = supp(y0)`:
  -- By `hG_min`, `∑_{i ∈ S} p_i > M` for all `p ≥ 0` with `B[S] p ≥ 1`, so by minimax (on `G[S]`),
  -- `B[S]ᵀ z ≤ 1` has `max ∑ z = min ∑ p > M ≥ lam`, which actually allows `y0` to vanish on `i` only if
  -- `G[S]` is strictly smaller... wait: if `S ⊂neq V` and `B[S]ᵀ y0 ≤ lam⁻¹`, then `v(B[S]ᵀ) = v(B[S]) ≥ 1/lam ≥ 1/M`!
  -- So `∃ pS ≥ 0` on `S` with `B[S] pS ≥ 1` and `∑ pS ≤ lam ≤ M`, CONTRADICTING `hG_min`!
  have hy0_pos : ∀ i : Fin m0, 0 < y0 i := fun i => by
    by_contra hle; push Not at hle
    have hy0_i : y0 i = 0 := le_antisymm hle (hy0_mem.1 i)
    let S : Finset (Fin m0) := Finset.univ.filter fun j => 0 < y0 j
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hall0 : ∀ j, y0 j = 0 := fun j => by
        by_contra hne
        have : j ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ j, lt_of_le_of_ne (hy0_mem.1 j) (Ne.symm hne)⟩
        rw [hempty] at this; simp at this
      have h1 := hy0_mem.2; simp_rw [hall0, Finset.sum_const_zero] at h1; norm_num at h1
    have hSlt : S.card < m0 := by
      have hi_not : i ∉ S := by simp [S, hy0_i]
      calc S.card < Finset.univ.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ S, fun heq =>
                hi_not (heq ▸ Finset.mem_univ i)⟩)
        _ = m0 := by simp
    let eS : Fin S.card ≃ { z // z ∈ S } := S.equivFin.symm
    let GS : OrientedDigraph S.card :=
      { adj := fun u v => G.adj (eS u).1 (eS v).1
        irrefl := fun u => G.irrefl (eS u).1
        antisymm := fun u v h => G.antisymm (eS u).1 (eS v).1 h }
    have hGS_walk : ∀ k u v, GS.hasWalk k u v → G.hasWalk k (eS u).1 (eS v).1 := by
      intro k; induction k with
      | zero => intro u v h; exact congrArg (fun z => (eS z).1) h
      | succ k ih => rintro u v ⟨z, huz, hzv⟩; exact ⟨(eS z).1, huz, ih z v hzv⟩
    have hGS_no : ¬GS.hasDirectedCycleLe q := fun ⟨k, h1, h2, u, hu⟩ =>
      hG_no ⟨k, h1, h2, (eS u).1, hGS_walk k u u hu⟩
    let BS : Fin S.card → Fin S.card → ℝ := fun u v => (if u = v then 1 else 0) + (q : ℝ) * GS.adjMat u v
    -- `yS := fun u => lam * y0 (eS u).1` obeys `yS > 0`, `∑ yS = lam ≤ M`, and `BSᵀ yS ≤ 1`!
    -- Therefore `(BSᵀ)⁻¹` gives a feasible `p` on `GS.rev` with `∑ p ≤ lam ≤ M`:
    -- by Hahn–Banach on `KS = {u | ∃ p ∈ Δ_S, BS p ≥ u}` vs `lam⁻¹ • 1`...
    -- Even easier: `KS_col = { u | ∃ p ∈ Δ_S, ∀ i, ∑ j, BS i j * p j ≥ u i }` must contain `lam⁻¹ • 1`
    -- (else separating hyperplane `z ≥ 0` with `∑ z = 1` gives `BSᵀ z < lam⁻¹ • 1`, wait no:
    -- `∑_i yS_i (BS p)_i = ∑_j (BSᵀ yS)_j p_j ≤ ∑ p = 1`, which gives `u ≤ lam⁻¹`!).
    -- Actually `y0` on `GS` gives `min_p max_j ...`: just run `minimal_weighted_allQ_CE_exists_...`
    -- by putting `GS.rev` directly into `IsCE`! `GS.rev` has `¬hasDirectedCycleLe q` and `yS` gives
    -- `(BSᵀ yS)_j ≤ 1` — wait, we want `≥ 1`, not `≤ 1`!
    -- AHA!! For `v(A) ≥ α`, we used `hG_min` on `p` with `B p ≥ 1`, which has dual `Bᵀ y ≤ 1` (`max 1ᵀ y`).
    -- We want `y0 > 0` for `B qv = 1`! Check: if `y0 i = 0`, `Bᵀ y0 ≤ lam⁻¹` ONLY gives `∑_{j ∈ S} y0 j = 1`
    -- with `B[S]ᵀ y0 ≤ lam⁻¹` — that's the **opposite** inequality (`v(B[S]) ≤ 1/lam`), which is TRUE on `S`!
    -- OH!! GREAT CATCH! We don't need `y0 i > 0` to prove `B qv = 1`? Wait — if `B qv i > 1`, then
    -- `y0 i = 0` IS allowed in a non-strict-complementarity LP; you only get `B qv = 1` if `y0 > 0`,
    -- which holds if `G` is minimal for `Bᵀ y ≤ 1, y ≥ 0, ∑ y = 1` — NO, wait, `B qv = 1` holds on
    -- `G` iff `y0 i > 0` iff `v(B[G - i]) < v(B[G])`? NO! If `v(B[G - i]) < v(B[G])`, then `qv` vanishes on
    -- `G - i`? No, `B qv = 1` holds for a vertex-minimal `B p ≥ 1, ∑ p ≤ M` because:
    -- **Take the dual `x = B⁻¹ 1`!!** Wait: `B` IS invertible (`det_one_add_m_adjMat_ne_zero`!).
    -- For ANY `qv` minimizing `∑ v` over `B v ≥ 1, v ≥ 0`, if `B qv i > 1`, then consider `qv` and `e_i`:
    -- we want `B qv i = 1`! That IS true when `hG_min` holds — wait, CHECK!
    -- Let `n = 2`, `0 → 1`, `q = 3`. `B = [[1, 3], [0, 1]]`. `B p ≥ 1` gives `p_1 ≥ 1`, `p_0 + 3 p_1 ≥ 1`,
    -- so optimal `p = (0, 1)` has `p_0 = 0` (`G` is NOT minimal — `{1}` achieves `p_1 = 1`!).
    -- Let `G` be minimal for `min ∑ p : B p ≥ 1, p ≥ 0` ≤ `M` (so `n = 4, C_4, q = 3, M = 1/4`: `p = (1/4,1/4,1/4,1/4)`).
    -- In `C_4`, `B p = 1` AND `Bᵀ y = 1` (`y > 0`)!
    -- Wait: in general, suppose `G` is minimal for `∃ p > 0, B p ≥ 1, ∑ p ≤ M`, and `qv > 0` minimizes `∑ v`.
    -- Can `B qv i > 1` for some `i`?
    -- If `B qv i > 1`, then by complementary slackness `y0 i = 0` (`S = supp(y0) ⊂neq V`)!
    -- Look at `y0` on `S`: `∑_{j ∈ S} y0 j = 1` and `∀ k ∈ V, (Bᵀ y0)_k ≤ lam⁻¹`!
    -- Since `qv` satisfies `B qv ≥ 1` and `qv > 0`, **every `k ∈ S` has `(B qv)_k = 1`**!
    -- And since `∑_{j ∈ S} y0 j (B qv)_j = ∑_{k ∈ V} (Bᵀ y0)_k qv_k ≤ lam⁻¹ * lam = 1 = ∑_{j ∈ S} y0 j`,
    -- **every `k ∈ V` with `qv_k > 0` has `(Bᵀ y0)_k = lam⁻¹`!!**
    -- Since `qv_k > 0` for ALL `k ∈ V`, we have **`(Bᵀ y0)_k = lam⁻¹` for ALL `k ∈ V`!!**
    -- In particular, at `k = i`: `(Bᵀ y0)_i = lam⁻¹ > 0`!
    -- So `y0` has `∑_{j ∈ S} y0 j * B j k = lam⁻¹` for ALL `k ∈ V`!
    -- Still, `i` is NOT in `S`, so `i` is a sink-like vertex driven by `I_i ∩ S`:
    -- `q * ∑_{j ∈ I_i ∩ S} y0 j = lam⁻¹`!
    -- Now look at `G[S]`! It has `B[S]ᵀ y0|_S = lam⁻¹ • 1`, `y0|_S > 0`, `∑ y0|_S = 1`!
    -- By the **exact same `M`-inequality** on `G[S].rev` (which has the same girth `¬hasDirectedCycleLe q`!):
    -- Let `pS := lam * y0|_S`! Then `pS > 0`, `∑ pS = lam ≤ M`, and **`B[S]ᵀ pS = 1`!!**
    -- So `GS.rev` satisfies `IsCE S.card` with `S.card < m0`!!
    -- **Contradicting minimality of `m0`!!**
    -- OMG!! THAT'S LITERALLY 5 LINES (`minimal_weighted_CE_exists_bilateral_equalizer` does the EXACT same thing at L16500!!)!
    let pS : Fin S.card → ℝ := fun u => lam * y0 (eS u).1
    have hcomp_k : ∀ k : Fin m0, ∑ j : Fin m0, y0 j * B j k = lam⁻¹ := fun k => by
      have hswap : ∑ j : Fin m0, y0 j * (∑ r : Fin m0, B j r * qv r) =
          ∑ r : Fin m0, (∑ j : Fin m0, y0 j * B j r) * qv r := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have hge1 : ∑ j : Fin m0, y0 j * (∑ r : Fin m0, B j r * qv r) ≥ 1 := by
        calc ∑ j, y0 j * (∑ r, B j r * qv r) ≥ ∑ j, y0 j * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hqv_mem.2.1 j) (hy0_mem.1 j)
          _ = 1 := by simp [hy0_mem.2]
      have hle1 : ∑ r : Fin m0, (∑ j : Fin m0, y0 j * B j r) * qv r ≤ 1 := by
        calc ∑ r, (∑ j, y0 j * B j r) * qv r ≤ ∑ r, lam⁻¹ * qv r :=
              Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hy0_le r) (hqv_mem.1 r)
          _ = lam⁻¹ * lam := by rw [← Finset.mul_sum]
          _ = 1 := inv_mul_cancel₀ (ne_of_gt hlam_pos)
      have heq0 : ∑ r : Fin m0, (lam⁻¹ - ∑ j : Fin m0, y0 j * B j r) * qv r = 0 := by
        have h : ∑ r : Fin m0, (lam⁻¹ - ∑ j : Fin m0, y0 j * B j r) * qv r =
            (∑ r, lam⁻¹ * qv r) - ∑ r, (∑ j, y0 j * B j r) * qv r := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [h, ← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hlam_pos)]; linarith
      have hterm0 : (lam⁻¹ - ∑ j : Fin m0, y0 j * B j k) * qv k = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
          mul_nonneg (sub_nonneg.mpr (hy0_le r)) (hqv_mem.1 r)).mp heq0 k (Finset.mem_univ k)
      have hz := (mul_eq_zero.mp hterm0).resolve_right (ne_of_gt (hqv_pos k))
      linarith
    have hpS_row : ∀ u : Fin S.card, 1 ≤ pS u + (q : ℝ) * ∑ v ∈ GS.rev.outNbrs u, pS v := fun u => by
      have h1 : ∑ v ∈ GS.rev.outNbrs u, pS v = ∑ j ∈ G.inNbrs (eS u).1 ∩ S, lam * y0 j :=
        Finset.sum_bij (fun v _ => (eS v).1)
          (fun v hv => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩, (eS v).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G.adj (eS (eS.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 (eS u).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have h2 : ∑ j ∈ G.inNbrs (eS u).1 ∩ S, lam * y0 j = ∑ j ∈ G.inNbrs (eS u).1, lam * y0 j :=
        Finset.sum_subset Finset.inter_subset_left fun j hj hnot => by
          by_contra hne
          have hpos : 0 < y0 j := lt_of_le_of_ne (hy0_mem.1 j)
            (Ne.symm fun h0 => hne (by simp [h0]))
          exact hnot (Finset.mem_inter.mpr ⟨hj, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩⟩)
      have hBT : pS u + (q : ℝ) * ∑ j ∈ G.inNbrs (eS u).1, lam * y0 j = 1 := by
        have hk := hcomp_k (eS u).1
        have hmul : ∑ j : Fin m0, (lam * y0 j) * B j (eS u).1 = 1 := by
          calc ∑ j, (lam * y0 j) * B j (eS u).1 = lam * ∑ j, y0 j * B j (eS u).1 := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = lam * lam⁻¹ := by rw [hk]
            _ = 1 := mul_inv_cancel₀ (ne_of_gt hlam_pos)
        have hexp : ∑ j : Fin m0, (lam * y0 j) * B j (eS u).1 =
            lam * y0 (eS u).1 + (q : ℝ) * ∑ j ∈ G.inNbrs (eS u).1, lam * y0 j := by
          dsimp only [B]
          have ha : ∑ j, (lam * y0 j) * (if j = (eS u).1 then (1 : ℝ) else 0) = lam * y0 (eS u).1 := by simp
          have hb : ∑ j, (lam * y0 j) * G.adjMat j (eS u).1 = ∑ j ∈ G.inNbrs (eS u).1, lam * y0 j := by
            rw [OrientedDigraph.inNbrs, Finset.sum_filter]
            exact Finset.sum_congr rfl fun j _ => by
              dsimp only [OrientedDigraph.adjMat, Matrix.of_apply]; split_ifs <;> ring
          rw [← ha, ← hb, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hexp] at hmul; exact hmul
      rw [h1, h2]; exact le_of_eq hBT.symm
    have hpS_sum : ∑ u : Fin S.card, pS u ≤ M := by
      have h1 : ∑ u : Fin S.card, pS u = lam * ∑ j ∈ S, y0 j := by
        rw [Finset.mul_sum]
        exact Finset.sum_bij (fun u _ => (eS u).1) (fun u _ => (eS u).2)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
          (fun j hj => ⟨eS.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      rw [h1]
      calc lam * ∑ j ∈ S, y0 j ≤ lam * ∑ j : Fin m0, y0 j :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg hy0_mem.1) (le_of_lt hlam_pos)
        _ = lam := by rw [hy0_mem.2, mul_one]
        _ ≤ M := hlam_le
    linarith [hG_min S.card (Finset.card_pos.mpr hSne) hSlt GS.rev pS
      (OrientedDigraph.rev_not_hasDirectedCycleLe hGS_no)
      (fun u => mul_pos hlam_pos (Finset.mem_filter.mp (eS u).2).2) hpS_row]
  -- Complementary slackness now forces `B qv = 1` on EVERY row!
  have hqv_eq : ∀ i : Fin m0, qv i + (q : ℝ) * ∑ j ∈ G.outNbrs i, qv j = 1 := fun i => by
    have hswap : ∑ j : Fin m0, y0 j * (∑ r : Fin m0, B j r * qv r) =
        ∑ r : Fin m0, (∑ j : Fin m0, y0 j * B j r) * qv r := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hle1 : ∑ r : Fin m0, (∑ j : Fin m0, y0 j * B j r) * qv r ≤ 1 := by
      calc ∑ r, (∑ j, y0 j * B j r) * qv r ≤ ∑ r, lam⁻¹ * qv r :=
            Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (hy0_le r) (hqv_mem.1 r)
        _ = 1 := by rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt hlam_pos)]
    have heq0 : ∑ j : Fin m0, y0 j * ((∑ r : Fin m0, B j r * qv r) - 1) = 0 := by
      have h : ∑ j : Fin m0, y0 j * ((∑ r : Fin m0, B j r * qv r) - 1) =
          (∑ j, y0 j * (∑ r, B j r * qv r)) - ∑ j, y0 j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hge1 : ∑ j : Fin m0, y0 j * (∑ r : Fin m0, B j r * qv r) ≥ 1 := by
        calc ∑ j, y0 j * (∑ r, B j r * qv r) ≥ ∑ j, y0 j * 1 :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hqv_mem.2.1 j) (hy0_mem.1 j)
          _ = 1 := by simp [hy0_mem.2]
      rw [h, hy0_mem.2]; linarith
    have hterm0 : y0 i * ((∑ r : Fin m0, B i r * qv r) - 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (hy0_mem.1 j) (sub_nonneg.mpr (hqv_mem.2.1 j))).mp heq0 i (Finset.mem_univ i)
    have h1 := sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (hy0_pos i)))
    rwa [hB_mul] at h1
  -- Set `x := qv / lam`, `μ := 1 / (q * lam) ≥ α`, `u := 1 - μ ∈ (0, 1 - α]`.
  let x : Fin m0 → ℝ := fun i => qv i / lam
  have hx_pos : ∀ i, 0 < x i := fun i => div_pos (hqv_pos i) hlam_pos
  have hx_sum : ∑ i, x i = 1 := by dsimp only [x]; rw [← Finset.sum_div, div_self (ne_of_gt hlam_pos)]
  set μ : ℝ := 1 / ((q : ℝ) * lam)
  have hμ_ge : α ≤ μ := by
    dsimp only [μ, M] at *
    have h1 : (q : ℝ) * lam ≤ (q : ℝ) * (1 / ((q : ℝ) * α)) :=
      mul_le_mul_of_nonneg_left hlam_le (le_of_lt hq_pos)
    have h2 : (q : ℝ) * (1 / ((q : ℝ) * α)) = 1 / α := by field_simp [ne_of_gt hq_pos, ne_of_gt hα0]
    rw [h2] at h1
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hα0)
    field_simp [ne_of_gt hα0] at this; linarith
  have hx_out : ∀ i : Fin m0, ∑ j ∈ G.outNbrs i, x j = μ - x i / (q : ℝ) := fun i => by
    have hi := hqv_eq i
    dsimp only [x, μ]; rw [← Finset.sum_div]
    field_simp [ne_of_gt hq_pos, ne_of_gt hlam_pos]; linarith
  have hμ_lt1 : μ < 1 := by
    have h0 := hx_out ⟨0, hm0_pos⟩
    have hle : ∑ j ∈ G.outNbrs ⟨0, hm0_pos⟩, x j ≤ 1 - x ⟨0, hm0_pos⟩ := by
      have hnot : (⟨0, hm0_pos⟩ : Fin m0) ∉ G.outNbrs ⟨0, hm0_pos⟩ := by
        simp [OrientedDigraph.outNbrs, G.irrefl]
      have hins : x ⟨0, hm0_pos⟩ + ∑ j ∈ G.outNbrs ⟨0, hm0_pos⟩, x j ≤ ∑ j : Fin m0, x j := by
        rw [← Finset.sum_insert hnot]; exact Finset.sum_le_univ_sum_of_nonneg fun j => le_of_lt (hx_pos j)
      linarith [hx_sum]
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hxq : x ⟨0, hm0_pos⟩ / (q : ℝ) < x ⟨0, hm0_pos⟩ :=
      div_lt_self (hx_pos ⟨0, hm0_pos⟩) hq1
    linarith
  set u : ℝ := 1 - μ
  -- Minimality 1-step expansion: `μ + u * x(T) ≤ x(T ∪ O(T))` for every `∅ ≠ T ⊂neq V`.
  have hexpand : ∀ T : Finset (Fin m0), T.Nonempty → T.card < m0 →
      μ + u * (∑ j ∈ T, x j) ≤ ∑ j ∈ T ∪ T.biUnion G.outNbrs, x j := by
    intro T hTne hTlt
    by_contra hlt; push Not at hlt
    have hTx_pos : 0 < ∑ j ∈ T, x j := Finset.sum_pos (fun j _ => hx_pos j) hTne
    let eT : Fin T.card ≃ { z // z ∈ T } := T.equivFin.symm
    let GT : OrientedDigraph T.card :=
      { adj := fun a b => G.adj (eT a).1 (eT b).1
        irrefl := fun a => G.irrefl (eT a).1
        antisymm := fun a b h => G.antisymm (eT a).1 (eT b).1 h }
    have hGT_walk : ∀ k a b, GT.hasWalk k a b → G.hasWalk k (eT a).1 (eT b).1 := by
      intro k; induction k with
      | zero => intro a b h; exact congrArg (fun z => (eT z).1) h
      | succ k ih => rintro a b ⟨z, haz, hzb⟩; exact ⟨(eT z).1, haz, ih z b hzb⟩
    let pT : Fin T.card → ℝ := fun a => x (eT a).1 / ((q : ℝ) * μ * ∑ j ∈ T, x j)
    have hpT_row : ∀ a : Fin T.card, 1 ≤ pT a + (q : ℝ) * ∑ b ∈ GT.outNbrs a, pT b := fun a => by
      have hi : (eT a).1 ∈ T := (eT a).2
      have hsub : G.outNbrs (eT a).1 \ T ⊆ (T ∪ T.biUnion G.outNbrs) \ T := by
        intro z hz; obtain ⟨hzO, hzT⟩ := Finset.mem_sdiff.mp hz
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨(eT a).1, hi, hzO⟩), hzT⟩
      have hsplit_O : ∑ j ∈ G.outNbrs (eT a).1, x j =
          (∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j) + ∑ j ∈ G.outNbrs (eT a).1 \ T, x j := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _).symm]
        congr 1; ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hsplit_U : ∑ j ∈ T ∪ T.biUnion G.outNbrs, x j =
          (∑ j ∈ T, x j) + ∑ j ∈ (T ∪ T.biUnion G.outNbrs) \ T, x j := by
        rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset Finset.subset_union_left]
      have hdiff_le : ∑ j ∈ G.outNbrs (eT a).1 \ T, x j ≤
          ∑ j ∈ (T ∪ T.biUnion G.outNbrs) \ T, x j :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => le_of_lt (hx_pos j)
      have hkeep : μ * (∑ j ∈ T, x j) ≤ x (eT a).1 / (q : ℝ) + ∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j := by
        have := hx_out (eT a).1; dsimp only [u] at hlt; linarith [hsplit_O, hsplit_U, hdiff_le]
      have hsum_eq : ∑ b ∈ GT.outNbrs a, x (eT b).1 = ∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j :=
        Finset.sum_bij (fun b _ => (eT b).1)
          (fun b hb => Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, (eT b).2⟩)
          (fun _ _ _ _ h => eT.injective (Subtype.ext h))
          (fun j hj => ⟨eT.symm ⟨j, (Finset.mem_inter.mp hj).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G.adj (eT a).1 (eT (eT.symm ⟨j, (Finset.mem_inter.mp hj).2⟩)).1 = true
              simpa using (Finset.mem_filter.mp (Finset.mem_inter.mp hj).1).2⟩, by simp⟩)
          (fun _ _ => rfl)
      have hden_pos : 0 < (q : ℝ) * μ * ∑ j ∈ T, x j := by
        have hμ_pos : 0 < μ := lt_of_lt_of_le hα0 hμ_ge; positivity
      have hdiv : ∑ b ∈ GT.outNbrs a, pT b =
          (∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j) / ((q : ℝ) * μ * ∑ j ∈ T, x j) := by
        dsimp only [pT]; rw [← Finset.sum_div, hsum_eq]
      rw [hdiv]
      change 1 ≤ x (eT a).1 / ((q : ℝ) * μ * ∑ j ∈ T, x j) +
        (q : ℝ) * ((∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j) / ((q : ℝ) * μ * ∑ j ∈ T, x j))
      rw [show x (eT a).1 / ((q : ℝ) * μ * ∑ j ∈ T, x j) +
            (q : ℝ) * ((∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j) / ((q : ℝ) * μ * ∑ j ∈ T, x j)) =
          ((q : ℝ) * (x (eT a).1 / (q : ℝ) + ∑ j ∈ G.outNbrs (eT a).1 ∩ T, x j)) /
            ((q : ℝ) * μ * ∑ j ∈ T, x j) by field_simp [ne_of_gt hq_pos, ne_of_gt hden_pos]]
      rw [one_le_div hden_pos]; nlinarith [hkeep, hq_pos]
    have hpT_sum : ∑ a : Fin T.card, pT a = lam := by
      have h1 : ∑ a : Fin T.card, x (eT a).1 = ∑ j ∈ T, x j :=
        Finset.sum_bij (fun a _ => (eT a).1) (fun a _ => (eT a).2)
          (fun _ _ _ _ h => eT.injective (Subtype.ext h))
          (fun j hj => ⟨eT.symm ⟨j, hj⟩, Finset.mem_univ _, by simp⟩) (fun _ _ => rfl)
      dsimp only [pT]; rw [← Finset.sum_div, h1]
      dsimp only [μ]; field_simp [ne_of_gt hq_pos, ne_of_gt hlam_pos, ne_of_gt hTx_pos]
    linarith [hG_min T.card (Finset.card_pos.mpr hTne) hTlt GT pT
      (fun ⟨k, h1, h2, a, ha⟩ => hG_no ⟨k, h1, h2, (eT a).1, hGT_walk k a a ha⟩)
      (fun a => div_pos (hx_pos (eT a).1) (by
        have hμ_pos : 0 < μ := lt_of_lt_of_le hα0 hμ_ge; positivity))
      hpT_row]
  exact ⟨m0, hm0_pos, G, x, μ, hG_no, hx_pos, hx_sum, hμ_ge, hμ_lt1, hx_out, hexpand⟩

/-- **`allQ_cohomological_outdeg_bound` (Neon All-`q` `Theorem B1`):**
    Unconditional all-`q` cohomological `CH(q)` bound for every `q ≥ 3`:
    whenever `P_q(1 - α) ≥ 0` (`α ∈ (0, 1)`), every finite `QFree q` oriented digraph on `n > 0`
    vertices has a vertex with `outDeg v < α * n - 1 / q`. -/
theorem allQ_cohomological_outdeg_bound {n q : ℕ} (hn : 0 < n) (hq : 3 ≤ q)
    (D : OrientedDigraph n) (hno : ¬D.hasDirectedCycleLe q)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hP : 0 ≤ (1 + (1 - α) ^ (q - 1)) -
        ((1 - α) ^ (q / 2) + (1 - α) ^ ((q - 1) / 2)) * ((1 - α) + (1 - α) ^ (q - 1))) :
    ∃ v : Fin n, (D.outDeg v : ℝ) < α * (n : ℝ) - 1 / (q : ℝ) := by
  classical
  have hα_gt : 1 / (q : ℝ) < α := Pq_nonneg_implies_gt_inv_q hq hα0 hα1 hP
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  by_contra hno_v; push Not at hno_v
  obtain ⟨m0, hm0_pos, G, x, μ, hG_no, hx_pos, hx_sum, hμ_ge, hμ_lt1, hx_out, hexpand⟩ :=
    exists_minimal_allQ_equalizer_expander hn hq D hno α hα0 hno_v
  set u : ℝ := 1 - μ
  have hu_pos : 0 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 - α := by dsimp only [u]; linarith
  have hPu_nn : 0 ≤ (1 + u ^ (q - 1)) -
      (u ^ (q / 2) + u ^ ((q - 1) / 2)) * (u + u ^ (q - 1)) :=
    le_trans hP ((Pq_strictAntiOn hq).antitoneOn
      ⟨le_of_lt hu_pos, by dsimp only [u]; linarith⟩
      ⟨by linarith, by linarith⟩ hu_le)
  -- Iterated cumulative-ball expansion lemma (Lemma 2.1).
  have hsum_union_le : ∀ (A B : Finset (Fin m0)),
      ∑ v ∈ A ∪ B, x v ≤ (∑ v ∈ A, x v) + ∑ v ∈ B, x v := fun A B => by
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := x)
    have hnn : 0 ≤ ∑ v ∈ A ∩ B, x v := Finset.sum_nonneg fun v _ => le_of_lt (hx_pos v)
    linarith
  have hstep_ball : ∀ (T0 : Finset (Fin m0)) (t : ℕ),
      (∀ k ≤ t, (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k T0).Nonempty ∧
                (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k T0).card < m0) →
      1 - u ^ t + u ^ t * (∑ j ∈ T0, x j) ≤
        ∑ j ∈ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) t T0, x j := by
    intro T0 t
    induction t with
    | zero =>
        intro _; simp only [Function.iterate_zero, id_eq, pow_zero, sub_self, one_mul, zero_add]
        exact le_rfl
    | succ k ih =>
        intro hcond
        have hk := ih fun j hj => hcond j (by omega)
        have ⟨hne, hlt⟩ := hcond k (by omega)
        have hexp := hexpand (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k T0) hne hlt
        rw [Function.iterate_succ_apply']
        have : 1 - u ^ (k + 1) + u ^ (k + 1) * (∑ j ∈ T0, x j) =
            μ + u * (1 - u ^ k + u ^ k * (∑ j ∈ T0, x j)) := by
          dsimp only [u]; rw [pow_succ]; ring
        rw [this]; linarith [mul_le_mul_of_nonneg_left hk (le_of_lt hu_pos)]
  set r := q / 2; set s := (q - 1) / 2
  have hrs : r + s = q - 1 := by omega
  have hM_lb : ∀ (i : Fin m0) (L : ℕ), 1 ≤ L → L ≤ r →
      u - u ^ L ≤ ∑ j ∈ Finset.Icc 2 L, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v := by
    intro i L hL1 hLr
    have hOi_ne : (G.outNbrs i).Nonempty := by
      have hpos : 0 < ∑ j ∈ G.outNbrs i, x j := by
        rw [hx_out i]
        have hxi_le : x i ≤ 1 := by
          rw [← hx_sum]; exact Finset.single_le_sum (fun j _ => le_of_lt (hx_pos j)) (Finset.mem_univ i)
        have h1 : x i / (q : ℝ) ≤ 1 / (q : ℝ) := div_le_div_of_nonneg_right hxi_le (le_of_lt hq_pos)
        linarith [hα_gt, hμ_ge]
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he, Finset.sum_empty] at hpos; linarith
    have hwalk_it : ∀ (T0 : Finset (Fin m0)) (t : ℕ) (v : Fin m0),
        v ∈ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) t T0 →
        ∃ w ∈ T0, ∃ m ≤ t, G.hasWalk m w v := by
      intro T0 t; induction t with
      | zero => intro v hv; exact ⟨v, hv, 0, le_rfl, rfl⟩
      | succ k ih =>
          intro v hv; rw [Function.iterate_succ_apply'] at hv
          rcases Finset.mem_union.mp hv with hl | hr
          · obtain ⟨w, hw, m, hm, hwm⟩ := ih v hl; exact ⟨w, hw, m, by omega, hwm⟩
          · obtain ⟨z, hz, hzv⟩ := Finset.mem_biUnion.mp hr
            obtain ⟨w, hw, m, hm, hwm⟩ := ih z hz
            exact ⟨w, hw, m + 1, by omega, G.hasWalk_trans hwm ⟨v, (Finset.mem_filter.mp hzv).2, rfl⟩⟩
    have hcond : ∀ k ≤ L - 1,
        (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k (G.outNbrs i)).Nonempty ∧
        (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k (G.outNbrs i)).card < m0 := fun k hk => by
      have hsub : G.outNbrs i ⊆ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k (G.outNbrs i) := by
        clear hk; induction k with
        | zero => exact Subset.rfl
        | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left
      refine ⟨hOi_ne.mono hsub, ?_⟩
      have hnot_i : i ∉ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k (G.outNbrs i) := fun hi => by
        obtain ⟨w, hw, m, hm, hwm⟩ := hwalk_it (G.outNbrs i) k i hi
        exact hG_no ⟨m + 1, by omega, by omega, i,
          by simpa [Nat.add_comm] using
            G.hasWalk_trans (show G.hasWalk 1 i w from ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩) hwm⟩
      calc (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k (G.outNbrs i)).card
          < (Finset.univ : Finset (Fin m0)).card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                hnot_i (by rw [heq]; exact Finset.mem_univ i)⟩)
        _ = m0 := by simp
    have hball := hstep_ball (G.outNbrs i) (L - 1) hcond
    have hsub_ball : Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) (L - 1) (G.outNbrs i) ⊆
        G.outNbrs i ∪ (Finset.Icc 2 L).biUnion (fun j => Finset.univ.filter fun v => G.distStratum j i v = true) := by
      intro v hv
      obtain ⟨w, hw, m, hm, hwm⟩ := hwalk_it (G.outNbrs i) (L - 1) v hv
      have hw_len : G.hasWalk (m + 1) i v :=
        by simpa [Nat.add_comm] using
          G.hasWalk_trans (show G.hasWalk 1 i w from ⟨w, (Finset.mem_filter.mp hw).2, rfl⟩) hwm
      have hiv : i ≠ v := fun h => by subst h; exact hG_no ⟨m + 1, by omega, by omega, i, hw_len⟩
      obtain ⟨j, hj1, hjm, hjstr⟩ := exists_distStratum_of_hasWalk hw_len hiv
      by_cases h1 : j = 1
      · subst h1; rw [G.distStratum_one_eq_adj] at hjstr
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstr⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstr⟩⟩)
    have hsum_ub : ∑ v ∈ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) (L - 1) (G.outNbrs i), x v ≤
        (∑ v ∈ G.outNbrs i, x v) +
        ∑ j ∈ Finset.Icc 2 L, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_ball fun _ _ _ => le_of_lt (hx_pos _)).trans ?_
      refine (hsum_union_le _ _).trans ?_
      exact add_le_add le_rfl (finset_sum_biUnion_le (Finset.Icc 2 L)
        (fun j => Finset.univ.filter fun v => G.distStratum j i v = true) x
        (fun v => le_of_lt (hx_pos v)))
    have hdrop : 0 ≤ (1 - u ^ (L - 1)) * (x i / (q : ℝ)) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (le_of_lt hu_pos) (by dsimp only [u]; linarith only [hα0, hμ_ge])))
        (div_nonneg (le_of_lt (hx_pos i)) (le_of_lt hq_pos))
    have hident : 1 - u ^ (L - 1) + u ^ (L - 1) * μ - μ = u - u ^ L := by
      have hp : u ^ L = u ^ (L - 1) * u := by rw [← pow_succ, show L - 1 + 1 = L by omega]
      dsimp only [u] at hp ⊢; linarith only [hp]
    have hfin := hball.trans hsum_ub
    rw [hx_out i] at hfin
    nlinarith [hfin, hident, hdrop]
  -- Hall deficit bound for `(RX, RV, GR) = (G.adj, G.cumBall L, H_L)`.
  have hdef_ub : ∀ (L : ℕ) (HL : Fin m0 → Fin m0 → Bool),
      1 ≤ L → L ≤ r →
      (∀ i v : Fin m0, G.distStratum (L + 1) i v = true → HL i v = true) →
      ∀ i : Fin m0,
        relRightHallDeficit G.adj (G.cumBall L) HL i (fun j => u ^ L * x j) x ≤
        (∑ j ∈ Finset.Icc 2 L, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v) -
          (u - u ^ L) := by
    intro L HL hL1 hLr hHL i
    refine Finset.sup'_le _ _ fun S hS => ?_
    have hS_sub : S ⊆ G.outNbrs i := by
      simpa [OrientedDigraph.outNbrs] using Finset.mem_powerset.mp hS
    by_cases hSne : S.Nonempty
    · have hwalk_it : ∀ (t : ℕ) (v : Fin m0),
          v ∈ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) t S →
          ∃ w ∈ S, ∃ m ≤ t, G.hasWalk m w v := by
        intro t; induction t with
        | zero => intro v hv; exact ⟨v, hv, 0, le_rfl, rfl⟩
        | succ k ih =>
            intro v hv; rw [Function.iterate_succ_apply'] at hv
            rcases Finset.mem_union.mp hv with hl | hr
            · obtain ⟨w, hw, m, hm, hwm⟩ := ih v hl; exact ⟨w, hw, m, by omega, hwm⟩
            · obtain ⟨z, hz, hzv⟩ := Finset.mem_biUnion.mp hr
              obtain ⟨w, hw, m, hm, hwm⟩ := ih z hz
              exact ⟨w, hw, m + 1, by omega, G.hasWalk_trans hwm ⟨v, (Finset.mem_filter.mp hzv).2, rfl⟩⟩
      have hcond : ∀ k ≤ L,
          (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k S).Nonempty ∧
          (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k S).card < m0 := fun k hk => by
        have hsub : S ⊆ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k S := by
          clear hk; induction k with
          | zero => exact Subset.rfl
          | succ m ih => rw [Function.iterate_succ_apply']; exact ih.trans Finset.subset_union_left
        refine ⟨hSne.mono hsub, ?_⟩
        have hnot_i : i ∉ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k S := fun hi => by
          obtain ⟨w, hw, m, hm, hwm⟩ := hwalk_it k i hi
          have hwi : G.adj i w = true := (Finset.mem_filter.mp (hS_sub hw)).2
          exact hG_no ⟨m + 1, by omega, by omega, i,
            by simpa [Nat.add_comm] using
              G.hasWalk_trans (show G.hasWalk 1 i w from ⟨w, hwi, rfl⟩) hwm⟩
        calc (Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) k S).card
            < (Finset.univ : Finset (Fin m0)).card := Finset.card_lt_card
                (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq =>
                  hnot_i (by rw [heq]; exact Finset.mem_univ i)⟩)
          _ = m0 := by simp
      have hball := hstep_ball S L hcond
      have hsub_ball : Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) L S ⊆
          (G.outNbrs i ∪ (Finset.Icc 2 L).biUnion
            (fun j => Finset.univ.filter fun v => G.distStratum j i v = true)) ∪
          relOut (G.cumBall L) HL i S := by
        intro v hv
        obtain ⟨w, hw, m, hm, hwm⟩ := hwalk_it L v hv
        have hiw : G.adj i w = true := (Finset.mem_filter.mp (hS_sub hw)).2
        have hw_len : G.hasWalk (m + 1) i v :=
          by simpa [Nat.add_comm] using
            G.hasWalk_trans (show G.hasWalk 1 i w from ⟨w, hiw, rfl⟩) hwm
        have hiv : i ≠ v := fun h => by subst h; exact hG_no ⟨m + 1, by omega, by omega, i, hw_len⟩
        obtain ⟨j, hj1, hjm, hjstr⟩ := exists_distStratum_of_hasWalk hw_len hiv
        by_cases h1 : j = 1
        · subst h1; rw [G.distStratum_one_eq_adj] at hjstr
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstr⟩))
        · by_cases hleL : j ≤ L
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨by omega, hleL⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstr⟩⟩))
          · have hjeq : j = L + 1 := by omega
            have hm_ge : 1 ≤ m := by omega
            have hcb : G.cumBall L w v = true :=
              (G.cumBall_eq_true_iff L w v).mpr ⟨m, hm_ge, hm, hwm⟩
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHL i v (hjeq ▸ hjstr)⟩, w, hw, hcb⟩)
      have hsum_ub : ∑ v ∈ Nat.iterate (fun T => T ∪ T.biUnion G.outNbrs) L S, x v ≤
          (∑ v ∈ G.outNbrs i, x v) +
          (∑ j ∈ Finset.Icc 2 L, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v) +
          ∑ v ∈ relOut (G.cumBall L) HL i S, x v := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_ball fun _ _ _ => le_of_lt (hx_pos _)).trans ?_
        refine (hsum_union_le _ _).trans ?_
        refine add_le_add ?_ le_rfl
        refine (hsum_union_le _ _).trans ?_
        exact add_le_add le_rfl (finset_sum_biUnion_le (Finset.Icc 2 L)
        (fun j => Finset.univ.filter fun v => G.distStratum j i v = true) x
        (fun v => le_of_lt (hx_pos v)))
      have hS_mul : ∑ j ∈ S, u ^ L * x j = u ^ L * ∑ j ∈ S, x j := (Finset.mul_sum _ _ _).symm
      rw [hS_mul]
      have hx_oi := hx_out i
      have hxi_nn : 0 ≤ x i / (q : ℝ) := div_nonneg (le_of_lt (hx_pos i)) (le_of_lt hq_pos)
      have hfin := hball.trans hsum_ub
      rw [hx_oi] at hfin
      have hu_eq : u = 1 - μ := rfl
      have hident : 1 - u ^ L - μ = u - u ^ L := by linarith only [hu_eq]
      linarith only [hfin, hxi_nn, hident]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
      have hro : relOut (G.cumBall L) HL i ∅ = ∅ := by simp [relOut]
      rw [hro, Finset.sum_empty, Finset.sum_empty, sub_self]
      exact sub_nonneg.mpr (hM_lb i L hL1 hLr)
  -- Apply `four_partite_hall_deficit_bound` to `P_q^•(x, u^s • x, u^r • x, x)`!
  have hIncl := balanced_middle_gap_fourCycleDiagIncl hq G hG_no
  have hHD := four_partite_hall_deficit_bound
    (G.cumBall r) G.adj (G.cumBall s) G.adj (G.balGapL q) (G.balGapR q) hIncl
    x (fun j => u ^ s * x j) (fun j => u ^ r * x j) x
    (fun i => le_of_lt (hx_pos i))
    (fun i => mul_nonneg (pow_nonneg (le_of_lt hu_pos) _) (le_of_lt (hx_pos i)))
    (fun i => mul_nonneg (pow_nonneg (le_of_lt hu_pos) _) (le_of_lt (hx_pos i)))
    (fun i => le_of_lt (hx_pos i))
  have hHL_s : ∀ i v : Fin m0, G.distStratum (s + 1) i v = true → G.balGapR q i v = true :=
    fun _ _ hstr => distStratum_s_implies_balGapR hq hG_no hstr
  have hHL_r : ∀ i v : Fin m0, G.distStratum (r + 1) i v = true →
      (fun a b => G.balGapR q b a) i v = true :=
    fun _ _ hstr => distStratum_r_implies_balGapL hq hG_no hstr
  -- Simplify each term in `hHD`.
  have hrel_scale : ∀ (R : Fin m0 → Fin m0 → Bool) (c1 c2 : ℝ),
      relMass R (fun i => c1 * x i) (fun j => c2 * x j) = c1 * c2 * relMass R x x := by
    intro R c1 c2; dsimp only [relMass]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : R i j = true <;> simp [h]; ring
  have hL_sym : relMass (G.balGapL q) x x = relMass (G.balGapR q) x x := by
    dsimp only [relMass, OrientedDigraph.balGapR]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      by_cases h : G.balGapL q j i = true <;> simp [h, mul_comm]
  have hm1_sum : relMass G.adj x x = μ - (∑ i : Fin m0, x i ^ 2) / (q : ℝ) := by
    dsimp only [relMass]
    have h1 : ∀ i : Fin m0, (∑ j : Fin m0, if G.adj i j = true then x i * x j else 0) =
        x i * ∑ j ∈ G.outNbrs i, x j := fun i => by
      rw [OrientedDigraph.outNbrs, Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    simp_rw [hx_out]
    calc ∑ i : Fin m0, x i * (μ - x i / (q : ℝ))
        = μ * (∑ i, x i) - (∑ i, x i ^ 2) / (q : ℝ) := by
            rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
      _ = μ - (∑ i, x i ^ 2) / (q : ℝ) := by rw [hx_sum, mul_one]
  have hg_sum : relMass G.isGap x x = 1 - ∑ i : Fin m0, x i ^ 2 - 2 * relMass G.adj x x :=
    relMass_gap_eq_of_sum_one G x hx_sum
  set Ms : ℝ := ∑ j ∈ Finset.Icc 2 s, relMass (G.distStratum j) x x
  set Mr : ℝ := ∑ j ∈ Finset.Icc 2 r, relMass (G.distStratum j) x x
  have hM_sum_eq : ∀ L : ℕ,
      ∑ i : Fin m0, x i * (∑ j ∈ Finset.Icc 2 L,
        ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v) =
      ∑ j ∈ Finset.Icc 2 L, relMass (G.distStratum j) x x := fun L => by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [relMass]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter]
  have hMs_lb : u - u ^ s ≤ Ms := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hM_lb i s (by omega) (by omega)) (le_of_lt (hx_pos i))
    rw [← Finset.sum_mul, hx_sum, one_mul, hM_sum_eq s] at hsum
    exact hsum
  have hMr_lb : u - u ^ r ≤ Mr := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (hM_lb i r (by omega) le_rfl) (le_of_lt (hx_pos i))
    rw [← Finset.sum_mul, hx_sum, one_mul, hM_sum_eq r] at hsum
    exact hsum
  have hR1 : ∑ i : Fin m0, x i * relRightHallDeficit G.adj (G.cumBall s) (G.balGapR q) i
        (fun j => u ^ s * x j) x ≤ Ms - (u - u ^ s) := by
    calc _ ≤ ∑ i : Fin m0, x i *
              ((∑ j ∈ Finset.Icc 2 s, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v) -
                (u - u ^ s)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (hdef_ub s (G.balGapR q) (by omega) (by omega) hHL_s i) (le_of_lt (hx_pos i))
      _ = Ms - (u - u ^ s) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum_eq s, ← Finset.sum_mul, hx_sum, one_mul]
            rfl
  have hR2 : ∑ i : Fin m0, x i * relRightHallDeficit G.adj (G.cumBall r) (fun a b => G.balGapR q b a) i
        (fun j => u ^ r * x j) x ≤ Mr - (u - u ^ r) := by
    calc _ ≤ ∑ i : Fin m0, x i *
              ((∑ j ∈ Finset.Icc 2 r, ∑ v ∈ Finset.univ.filter (fun v => G.distStratum j i v = true), x v) -
                (u - u ^ r)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (hdef_ub r (fun a b => G.balGapR q b a) (by omega) le_rfl hHL_r i) (le_of_lt (hx_pos i))
      _ = Mr - (u - u ^ r) := by
            simp_rw [mul_sub, Finset.sum_sub_distrib, hM_sum_eq r, ← Finset.sum_mul, hx_sum, one_mul]
            rfl
  have hLHS_eq : relMass G.adj x (fun j => u ^ s * x j) +
      relMass G.adj x (fun j => u ^ r * x j) -
      relMass (G.balGapL q) (fun j => u ^ r * x j) (fun j => u ^ s * x j) -
      relMass (G.balGapR q) x x =
      (u ^ s + u ^ r) * relMass G.adj x x - (1 + u ^ (q - 1)) * relMass (G.balGapR q) x x := by
    have h1 := hrel_scale G.adj 1 (u ^ s); simp only [one_mul] at h1
    have h2 := hrel_scale G.adj 1 (u ^ r); simp only [one_mul] at h2
    have h3 := hrel_scale (G.balGapL q) (u ^ r) (u ^ s)
    rw [h1, h2, h3, hL_sym, ← pow_add, hrs]; ring
  rw [hLHS_eq] at hHD
  have hpart := balanced_middle_gap_partition hq G hG_no x
  change relMass G.isGap x x = relMass (G.balGapR q) x x + Ms + Mr at hpart
  set S2 : ℝ := ∑ i : Fin m0, x i ^ 2
  have hS2_pos : 0 < S2 := Finset.sum_pos (fun i _ => sq_pos_of_pos (hx_pos i)) ⟨⟨0, hm0_pos⟩, Finset.mem_univ _⟩
  have hS2_coef : (u ^ s + u ^ r) < ((q : ℝ) - 2) * (1 + u ^ (q - 1)) := by
    by_cases hq3 : q = 3
    · subst hq3; norm_num [r, s]
      have hsq : 0 < (1 - u) ^ 2 := sq_pos_of_pos (by dsimp only [u]; linarith [show 0 < μ by linarith])
      nlinarith
    · have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 4 ≤ q)
      have hus_lt : u ^ s < 1 := pow_lt_one₀ (le_of_lt hu_pos) (by dsimp only [u]; linarith [show 0 < μ by linarith]) (by omega)
      have hur_lt : u ^ r < 1 := pow_lt_one₀ (le_of_lt hu_pos) (by dsimp only [u]; linarith [show 0 < μ by linarith]) (by omega)
      have huq_nn : 0 ≤ u ^ (q - 1) := pow_nonneg (le_of_lt hu_pos) _
      nlinarith
  have hkey : (1 + u ^ (q - 1)) - (u ^ r + u ^ s) * (u + u ^ (q - 1)) +
      (S2 / (q : ℝ)) * (((q : ℝ) - 2) * (1 + u ^ (q - 1)) - (u ^ s + u ^ r)) ≤ 0 := by
    have huq_nn : 0 ≤ u ^ (q - 1) := pow_nonneg (le_of_lt hu_pos) _
    have hineq : (u ^ s + u ^ r) * (μ - S2 / (q : ℝ)) ≤
        (1 + u ^ (q - 1)) * (1 - S2 - 2 * (μ - S2 / (q : ℝ)) - Ms - Mr) +
        (Ms - (u - u ^ s)) + (Mr - (u - u ^ r)) := by
      have hg_sub : relMass (G.balGapR q) x x = 1 - S2 - 2 * (μ - S2 / (q : ℝ)) - Ms - Mr := by
        linarith [hpart, hg_sum, hm1_sum]
      rw [hm1_sum, hg_sub] at hHD
      linarith only [hHD, hR1, hR2]
    have hdropM : 0 ≤ u ^ (q - 1) * (Ms + Mr - ((u - u ^ s) + (u - u ^ r))) :=
      mul_nonneg huq_nn (by linarith only [hMs_lb, hMr_lb])
    have halg : (1 + u ^ (q - 1)) * (1 - S2 - 2 * (μ - S2 / (q : ℝ)) - Ms - Mr) +
          (Ms - (u - u ^ s)) + (Mr - (u - u ^ r)) - (u ^ s + u ^ r) * (μ - S2 / (q : ℝ)) =
        -((1 + u ^ (q - 1)) - (u ^ r + u ^ s) * (u + u ^ (q - 1))) -
        (S2 / (q : ℝ)) * (((q : ℝ) - 2) * (1 + u ^ (q - 1)) - (u ^ s + u ^ r)) -
        u ^ (q - 1) * (Ms + Mr - ((u - u ^ s) + (u - u ^ r))) := by
      have hu_eq : u = 1 - μ := rfl
      rw [show μ = 1 - u by linarith only [hu_eq]]
      field_simp [ne_of_gt hq_pos]; ring
    linarith only [hineq, hdropM, halg]
  have hS2_term : 0 < (S2 / (q : ℝ)) * (((q : ℝ) - 2) * (1 + u ^ (q - 1)) - (u ^ s + u ^ r)) :=
    mul_pos (div_pos hS2_pos hq_pos) (sub_pos.mpr hS2_coef)
  linarith [hkey, hPu_nn, hS2_term]

/-- Unconditional cohomological `CH(4)` bound: `∃ v, outDeg v < 0.275508042 * n - 1/4`. -/
theorem literal_CH4_0275508042 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe 4) :
    ∃ v : Fin n, (D.outDeg v : ℝ) < (275508042 / 1000000000 : ℝ) * (n : ℝ) - 1 / 4 := by
  exact allQ_cohomological_outdeg_bound hn (by decide) D hno (275508042 / 1000000000)
    (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional cohomological `CH(5)` bound: `∃ v, outDeg v < 0.225701541 * n - 1/5`. -/
theorem literal_CH5_0225701541 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe 5) :
    ∃ v : Fin n, (D.outDeg v : ℝ) < (225701541 / 1000000000 : ℝ) * (n : ℝ) - 1 / 5 := by
  exact allQ_cohomological_outdeg_bound hn (by decide) D hno (225701541 / 1000000000)
    (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional cohomological `CH(6)` bound: `∃ v, outDeg v < 0.194813711 * n - 1/6`. -/
theorem literal_CH6_0194813711 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hno : ¬D.hasDirectedCycleLe 6) :
    ∃ v : Fin n, (D.outDeg v : ℝ) < (194813711 / 1000000000 : ℝ) * (n : ℝ) - 1 / 6 := by
  exact allQ_cohomological_outdeg_bound hn (by decide) D hno (194813711 / 1000000000)
    (by norm_num) (by norm_num) (by norm_num)

/-! ### Package D — Universal All-`q` Median Backward-Span Law (`k - i ≥ q`)
          & Weighted Median-Order Tournament Closure (Track 3 `T2`) -/

private lemma hasDirectedCycleLe_relabel {n q : ℕ} {D : OrientedDigraph n}
    (hno : ¬D.hasDirectedCycleLe q) (π : Equiv.Perm (Fin n)) :
    ¬(D.relabel π).hasDirectedCycleLe q := by
  have hw : ∀ k u v, (D.relabel π).hasWalk k u v → D.hasWalk k (π u) (π v) := by
    intro k; induction k with
    | zero => intro u v h; exact congrArg π h
    | succ k ih => rintro u v ⟨z, huz, hzv⟩; exact ⟨π z, huz, ih z v hzv⟩
  rintro ⟨k, h1, h2, v, hv⟩; exact hno ⟨k, h1, h2, π v, hw k v v hv⟩

private lemma backwardArcs_card_swap_adj {n : ℕ} (D : OrientedDigraph n)
    (a b : Fin n) (hab : b.val = a.val + 1) :
    ((D.relabel (Equiv.swap a b)).backwardArcs.card : ℤ) =
      (D.backwardArcs.card : ℤ) +
        (if D.adj a b = true then 1 else 0) - (if D.adj b a = true then 1 else 0) := by
  let σ := Equiv.swap a b
  have hL : ((D.relabel σ).backwardArcs.card : ℤ) =
      ∑ p : Fin n × Fin n, if σ.symm p.2 < σ.symm p.1 ∧ D.adj p.1 p.2 = true then (1 : ℤ) else 0 := by
    have h1 : (D.relabel σ).backwardArcs.card =
        ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ (D.relabel σ).adj p.1 p.2 = true then 1 else 0 := by
      unfold OrientedDigraph.backwardArcs; rw [Finset.card_filter]
    rw [h1]; push_cast
    exact Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun e => by
      change (if e.2 < e.1 ∧ D.adj (σ e.1) (σ e.2) = true then (1 : ℤ) else 0) =
        if σ.symm (σ e.2) < σ.symm (σ e.1) ∧ D.adj (σ e.1) (σ e.2) = true then 1 else 0
      rw [σ.symm_apply_apply, σ.symm_apply_apply]
  have hR : (D.backwardArcs.card : ℤ) =
      ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ D.adj p.1 p.2 = true then (1 : ℤ) else 0 := by
    unfold OrientedDigraph.backwardArcs; rw [Finset.card_filter]; push_cast; rfl
  have hdiff : ((D.relabel σ).backwardArcs.card : ℤ) - (D.backwardArcs.card : ℤ) =
      ∑ p : Fin n × Fin n,
        ((if p = (a, b) ∧ D.adj a b = true then (1 : ℤ) else 0) -
         (if p = (b, a) ∧ D.adj b a = true then (1 : ℤ) else 0)) := by
    rw [hL, hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
    have hsym : σ.symm = σ := Equiv.symm_swap a b
    rw [hsym]
    by_cases huv : (u, v) = (a, b)
    · rw [huv]
      have hab_lt : a < b := by change a.val < b.val; omega
      have hba_nlt : ¬(b < a) := not_lt_of_gt hab_lt
      have hne_ba : ¬((a, b) = (b, a)) := fun h => by
        have := congrArg (fun p : Fin n × Fin n => p.1.val) h; dsimp at this; omega
      simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hab_lt, hba_nlt, hne_ba]
    · by_cases hvu : (u, v) = (b, a)
      · rw [hvu]
        have hab_lt : a < b := by change a.val < b.val; omega
        have hba_nlt : ¬(b < a) := not_lt_of_gt hab_lt
        have hne_ab : ¬((b, a) = (a, b)) := fun h => by
          have := congrArg (fun p : Fin n × Fin n => p.1.val) h; dsimp at this; omega
        simp [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, hab_lt, hba_nlt, hne_ab]
      · have horder : (σ v < σ u) ↔ (v < u) := by
          change (σ v).val < (σ u).val ↔ v.val < u.val
          by_cases h1 : u = a
          · have hvb : v ≠ b := fun h => huv (Prod.ext h1 h)
            by_cases hva' : v = a
            · simp [σ, h1, hva']
            · simp only [σ, h1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva' hvb]
              have := Fin.val_ne_of_ne hva'; have := Fin.val_ne_of_ne hvb; omega
          · by_cases h2 : u = b
            · have hva : v ≠ a := fun h => hvu (Prod.ext h2 h)
              by_cases hvb' : v = b
              · simp [σ, h2, hvb']
              · simp only [σ, h2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb']
                have := Fin.val_ne_of_ne hva; have := Fin.val_ne_of_ne hvb'; omega
            · by_cases h3 : v = a
              · simp only [σ, h3, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_left]
                have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega
              · by_cases h4 : v = b
                · simp only [σ, h4, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_right]
                  have := Fin.val_ne_of_ne h1; have := Fin.val_ne_of_ne h2; omega
                · simp only [σ, Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4]
        simp [horder, huv, hvu]
  simp only [Finset.sum_sub_distrib, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hdiff
  linarith

private def reachInSet {n : ℕ} (D : OrientedDigraph n) (i : Fin n) (I : Finset (Fin n)) :
    ℕ → Finset (Fin n)
  | 0 => I.filter fun u => D.adj i u = true
  | m + 1 => reachInSet D i I m ∪ (I.filter fun u => ∃ w ∈ reachInSet D i I m, D.adj w u = true)

/-- **`median_backward_span_ge_q` (Neon All-`q` Package 3.4):**
    For every `q ≥ 3`, every `¬D.hasDirectedCycleLe q` oriented digraph `D`, and every median
    order `IsMedianOrder D`, every backward arc `(k, i)` satisfies `i.val + q ≤ k.val`. -/
theorem median_backward_span_ge_q {n q : ℕ} (hq : 3 ≤ q) {D : OrientedDigraph n}
    (hno : ¬D.hasDirectedCycleLe q) (hmed : IsMedianOrder D) :
    ∀ e ∈ D.backwardArcs, e.2.val + q ≤ e.1.val := by
  induction q, hq using Nat.le_induction generalizing n D with
  | base => exact (median_backward_span_ge_three_and_sum
      (not_hasDirectedTriangle_of_not_hasDirectedCycleLe3 hno) hmed).1
  | succ q hq3 ih =>
      intro e he
      have hno_q : ¬D.hasDirectedCycleLe q := fun ⟨m, h1, h2, v, hv⟩ =>
        hno ⟨m, h1, by omega, v, hv⟩
      have hge_q : e.2.val + q ≤ e.1.val := ih hno_q hmed e he
      rcases e with ⟨k, i⟩
      obtain ⟨hik, hki⟩ := (Finset.mem_filter.mp he).2
      change i.val + q ≤ k.val at hge_q
      by_contra hlt; push Not at hlt
      dsimp only at hlt
      have hspan : k.val = i.val + q := by omega
      have hfirst_arc : ∀ (G : OrientedDigraph n), ¬G.hasDirectedCycleLe q →
          IsMedianOrder G → G.adj k i = true →
          G.adj i ⟨i.val + 1, by omega⟩ = true := fun G hGno hGmed hGki => by
        let v1 : Fin n := ⟨i.val + 1, by omega⟩
        have hswap := backwardArcs_card_swap_adj G i v1 rfl
        have hcard_le : (G.backwardArcs.card : ℤ) ≤
            ((G.relabel (Equiv.swap i v1)).backwardArcs.card : ℤ) := by
          exact_mod_cast (isMedianOrder_iff_card G).mp hGmed (Equiv.swap i v1)
        by_cases h1 : G.adj i v1 = true
        · exact h1
        · have h1f : G.adj i v1 = false := Bool.eq_false_iff.mpr h1
          have h2f : G.adj v1 i = false := by
            cases h2 : G.adj v1 i
            · rfl
            · rw [h1f, h2] at hswap; norm_num at hswap; linarith
          have heq_card : (G.relabel (Equiv.swap i v1)).backwardArcs.card = G.backwardArcs.card := by
            rw [h1f, h2f] at hswap; norm_num at hswap; exact_mod_cast hswap
          have hGmed' : IsMedianOrder (G.relabel (Equiv.swap i v1)) := by
            rw [isMedianOrder_iff_card]; intro τ
            have h := (isMedianOrder_iff_card G).mp hGmed (Equiv.swap i v1 * τ)
            rw [heq_card]; exact h
          have hk_ne_i : k ≠ i := fun h => by have := congrArg Fin.val h; omega
          have hk_ne_v1 : k ≠ v1 := fun h => by have := congrArg Fin.val h; dsimp [v1] at this; omega
          have hmem' : (k, v1) ∈ (G.relabel (Equiv.swap i v1)).backwardArcs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change v1.val < k.val; dsimp [v1]; omega,
              by change G.adj (Equiv.swap i v1 k) (Equiv.swap i v1 v1) = true
                 rw [Equiv.swap_apply_of_ne_of_ne hk_ne_i hk_ne_v1, Equiv.swap_apply_right]; exact hGki⟩
          have hbad := ih (hasDirectedCycleLe_relabel hGno (Equiv.swap i v1)) hGmed' (k, v1) hmem'
          dsimp [v1] at hbad; omega
      let I : Finset (Fin n) := Finset.univ.filter fun u => i < u ∧ u < k
      have hI_card : I.card = q - 1 := by
        have heq : I.image Fin.val = Finset.Ioo i.val k.val := by
          ext m; simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ioo, Fin.lt_def]
          constructor
          · rintro ⟨u, ⟨h1, h2⟩, rfl⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨m, by omega⟩, ⟨h1, h2⟩, rfl⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ioo]; omega
      let v1 : Fin n := ⟨i.val + 1, by omega⟩
      let vlast : Fin n := ⟨k.val - 1, by omega⟩
      have hv1_I : v1 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change i.val < i.val + 1; omega, by change i.val + 1 < k.val; omega⟩
      have hvlast_I : vlast ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by change i.val < k.val - 1; omega, by change k.val - 1 < k.val; omega⟩
      have hv1_adj : D.adj i v1 = true := hfirst_arc D hno_q hmed hki
      have hvlast_adj : D.adj vlast k = true := by
        have hswap := backwardArcs_card_swap_adj D vlast k (by dsimp [vlast]; omega)
        have hcard_le : (D.backwardArcs.card : ℤ) ≤
            ((D.relabel (Equiv.swap vlast k)).backwardArcs.card : ℤ) := by
          exact_mod_cast (isMedianOrder_iff_card D).mp hmed (Equiv.swap vlast k)
        by_cases h1 : D.adj vlast k = true
        · exact h1
        · have h1f : D.adj vlast k = false := Bool.eq_false_iff.mpr h1
          have h2f : D.adj k vlast = false := by
            cases h2 : D.adj k vlast
            · rfl
            · rw [h1f, h2] at hswap; norm_num at hswap; linarith
          have heq_card : (D.relabel (Equiv.swap vlast k)).backwardArcs.card = D.backwardArcs.card := by
            rw [h1f, h2f] at hswap; norm_num at hswap; exact_mod_cast hswap
          have hmed' : IsMedianOrder (D.relabel (Equiv.swap vlast k)) := by
            rw [isMedianOrder_iff_card]; intro τ
            have h := (isMedianOrder_iff_card D).mp hmed (Equiv.swap vlast k * τ)
            rw [heq_card]; exact h
          have hi_ne_vl : i ≠ vlast := fun h => by have := congrArg Fin.val h; dsimp [vlast] at this; omega
          have hi_ne_k : i ≠ k := fun h => by have := congrArg Fin.val h; omega
          have hmem' : (vlast, i) ∈ (D.relabel (Equiv.swap vlast k)).backwardArcs :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change i.val < vlast.val; dsimp [vlast]; omega,
              by change D.adj (Equiv.swap vlast k vlast) (Equiv.swap vlast k i) = true
                 rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hi_ne_vl hi_ne_k]; exact hki⟩
          have hbad := ih (hasDirectedCycleLe_relabel hno_q (Equiv.swap vlast k)) hmed' (vlast, i) hmem'
          dsimp [vlast] at hbad; omega
      have hno_back_I : ∀ a b : Fin n, a ∈ I → b ∈ I → a < b → D.adj b a = false := by
        intro a b ha hb hab
        cases hba : D.adj b a
        · rfl
        · have ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
          have ⟨hb1, hb2⟩ := (Finset.mem_filter.mp hb).2
          have hbad := ih hno_q hmed (b, a)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hba⟩)
          dsimp at hbad; change i.val < a.val at ha1; change b.val < k.val at hb2; omega
      have hreach_sub : ∀ m, reachInSet D i I m ⊆ I := by
        intro m; induction m with
        | zero => exact Finset.filter_subset _ _
        | succ m ih => exact Finset.union_subset ih (Finset.filter_subset _ _)
      have hreach_mono : ∀ m, reachInSet D i I m ⊆ reachInSet D i I (m + 1) :=
        fun _ => Finset.subset_union_left
      have hreach_walk : ∀ m u, u ∈ reachInSet D i I m → ∃ t, 1 ≤ t ∧ t ≤ m + 1 ∧ D.hasWalk t i u := by
        intro m; induction m with
        | zero => intro u hu; exact ⟨1, le_rfl, le_rfl, ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩
        | succ m ih =>
            intro u hu; rcases Finset.mem_union.mp hu with hl | hr
            · obtain ⟨t, h1, h2, hw⟩ := ih u hl; exact ⟨t, h1, by omega, hw⟩
            · obtain ⟨w, hw, hwu⟩ := (Finset.mem_filter.mp hr).2
              obtain ⟨t, h1, h2, htw⟩ := ih w hw
              exact ⟨t + 1, by omega, by omega, D.hasWalk_trans htw ⟨u, hwu, rfl⟩⟩
      have hreach0_le : ∀ m, reachInSet D i I 0 ⊆ reachInSet D i I m := by
        intro m; induction m with
        | zero => exact Subset.rfl
        | succ m ih => exact ih.trans (hreach_mono m)
      have hv1_r0 : v1 ∈ reachInSet D i I 0 := Finset.mem_filter.mpr ⟨hv1_I, hv1_adj⟩
      have hex_stab : ∃ m ≤ q - 2, reachInSet D i I m = reachInSet D i I (m + 1) := by
        by_contra hall; push Not at hall
        have hcard_ge : ∀ m ≤ q - 1, m + 1 ≤ (reachInSet D i I m).card := by
          intro m; induction m with
          | zero => intro _; exact Finset.card_pos.mpr ⟨v1, hv1_r0⟩
          | succ m ihm =>
              intro hmq
              have hss : reachInSet D i I m ⊂ reachInSet D i I (m + 1) :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hreach_mono m, hall m (by omega)⟩
              have hlt := Finset.card_lt_card hss
              have := ihm (by omega); omega
        have hle := Finset.card_le_card (hreach_sub (q - 1))
        have hge := hcard_ge (q - 1) le_rfl; omega
      obtain ⟨mstar, hmstar_le, hstab⟩ := hex_stab
      let R : Finset (Fin n) := reachInSet D i I mstar
      have hR_sub : R ⊆ I := hreach_sub mstar
      have hR_closed : ∀ u ∈ R, ∀ v ∈ I, D.adj u v = true → v ∈ R := by
        intro u hu v hv huv
        change v ∈ reachInSet D i I mstar; rw [hstab]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, u, hu, huv⟩)
      have hv1_R : v1 ∈ R := hreach0_le mstar hv1_r0
      have hvlast_notR : vlast ∉ R := fun hmem => by
        obtain ⟨t, ht1, ht2, hw⟩ := hreach_walk mstar vlast hmem
        have hcl : D.hasWalk (t + 2) i i := by
          have h1 : D.hasWalk (t + 1) i k :=
            D.hasWalk_trans hw (show D.hasWalk 1 vlast k from ⟨k, hvlast_adj, rfl⟩)
          exact D.hasWalk_trans (k₁ := t + 1) (k₂ := 1) h1 ⟨i, hki, rfl⟩
        exact hno ⟨t + 2, by omega, by omega, i, hcl⟩
      let L : Finset (Fin n) := I \ R
      have hL_ne : L.Nonempty := ⟨vlast, Finset.mem_sdiff.mpr ⟨hvlast_I, hvlast_notR⟩⟩
      have hLR_card : L.card + R.card = I.card := by
        rw [← Finset.card_union_of_disjoint Finset.sdiff_disjoint,
          Finset.sdiff_union_of_subset hR_sub]
      -- Define `pos : Fin n → ℕ` putting `L` (sorted) before `R` (sorted) inside `I`, fixing `V \ I`.
      let pos (x : Fin n) : ℕ :=
        if x ∈ L then i.val + 1 + (L.filter (· < x)).card
        else if x ∈ R then i.val + 1 + L.card + (R.filter (· < x)).card
        else x.val
      have hpos_mono_set : ∀ (S : Finset (Fin n)) (a b : Fin n), a ∈ S → b ∈ S → a < b →
          (S.filter (· < a)).card < (S.filter (· < b)).card := fun S a b ha _ hab =>
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun z hz => Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hab⟩,
           fun heq => by
            have : a ∈ S.filter (· < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
            rw [← heq] at this; exact lt_irrefl a (Finset.mem_filter.mp this).2⟩)
      have hpos_lt_card : ∀ (S : Finset (Fin n)) (a : Fin n), a ∈ S →
          (S.filter (· < a)).card < S.card := fun S a ha =>
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have : a ∈ S.filter (· < a) := by rw [heq]; exact ha
            exact lt_irrefl a (Finset.mem_filter.mp this).2⟩)
      have hpos_lt_n : ∀ x : Fin n, pos x < n := fun x => by
        dsimp only [pos]; split_ifs with h1 h2
        · have := hpos_lt_card L x h1; omega
        · have := hpos_lt_card R x h2; omega
        · exact x.isLt
      have hpos_in_I : ∀ x ∈ I, i.val + 1 ≤ pos x ∧ pos x < k.val := fun x hx => by
        dsimp only [pos]
        by_cases hR : x ∈ R
        · have hnotL : x ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hR
          simp only [hnotL, hR, ↓reduceIte]; have := hpos_lt_card R x hR; omega
        · have hL : x ∈ L := Finset.mem_sdiff.mpr ⟨hx, hR⟩
          simp only [hL, ↓reduceIte]; have := hpos_lt_card L x hL; omega
      have hpos_inj : Function.Injective (fun x : Fin n => (⟨pos x, hpos_lt_n x⟩ : Fin n)) := by
        intro x y hxy
        have hp : pos x = pos y := congrArg Fin.val hxy
        by_cases hxI : x ∈ I
        · by_cases hyI : y ∈ I
          · have hLR : ∀ a b : Fin n, a ∈ L → b ∈ R → pos a < pos b := fun a b ha hb => by
              have hnotR : a ∉ R := (Finset.mem_sdiff.mp ha).2
              have hnotL : b ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hb
              dsimp only [pos]; simp only [ha, hnotL, hb, ↓reduceIte]
              have := hpos_lt_card L a ha; omega
            by_cases hxL : x ∈ L <;> by_cases hyL : y ∈ L
            · rcases lt_trichotomy x y with hlt | heq | hgt
              · have hm := hpos_mono_set L x y hxL hyL hlt
                dsimp only [pos] at hp; simp only [hxL, hyL, ↓reduceIte] at hp; omega
              · exact heq
              · have hm := hpos_mono_set L y x hyL hxL hgt
                dsimp only [pos] at hp; simp only [hxL, hyL, ↓reduceIte] at hp; omega
            · have hyR : y ∈ R := by
                by_contra h; exact hyL (Finset.mem_sdiff.mpr ⟨hyI, h⟩)
              exact absurd hp (ne_of_lt (hLR x y hxL hyR))
            · have hxR : x ∈ R := by
                by_contra h; exact hxL (Finset.mem_sdiff.mpr ⟨hxI, h⟩)
              exact absurd hp (ne_of_gt (hLR y x hyL hxR))
            · have hxR : x ∈ R := by by_contra h; exact hxL (Finset.mem_sdiff.mpr ⟨hxI, h⟩)
              have hyR : y ∈ R := by by_contra h; exact hyL (Finset.mem_sdiff.mpr ⟨hyI, h⟩)
              rcases lt_trichotomy x y with hlt | heq | hgt
              · have hm := hpos_mono_set R x y hxR hyR hlt
                dsimp only [pos] at hp; simp only [hxL, hyL, hxR, hyR, ↓reduceIte] at hp; omega
              · exact heq
              · have hm := hpos_mono_set R y x hyR hxR hgt
                dsimp only [pos] at hp; simp only [hxL, hyL, hxR, hyR, ↓reduceIte] at hp; omega
          · have hxB := hpos_in_I x hxI
            have hnotL : y ∉ L := fun h => hyI (Finset.mem_sdiff.mp h).1
            have hnotR : y ∉ R := fun h => hyI (hR_sub h)
            have hyB : pos y = y.val := by simp [pos, hnotL, hnotR]
            have : y ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by change i.val < y.val; omega, by change y.val < k.val; omega⟩
            exact absurd this hyI
        · by_cases hyI : y ∈ I
          · have hyB := hpos_in_I y hyI
            have hnotL : x ∉ L := fun h => hxI (Finset.mem_sdiff.mp h).1
            have hnotR : x ∉ R := fun h => hxI (hR_sub h)
            have hxB : pos x = x.val := by simp [pos, hnotL, hnotR]
            have : x ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by change i.val < x.val; omega, by change x.val < k.val; omega⟩
            exact absurd this hxI
          · have hxL : x ∉ L := fun h => hxI (Finset.mem_sdiff.mp h).1
            have hxR : x ∉ R := fun h => hxI (hR_sub h)
            have hyL : y ∉ L := fun h => hyI (Finset.mem_sdiff.mp h).1
            have hyR : y ∉ R := fun h => hyI (hR_sub h)
            dsimp only [pos] at hp; simp only [hxL, hxR, hyL, hyR, ↓reduceIte] at hp
            exact Fin.ext hp
      let σ : Equiv.Perm (Fin n) :=
        Equiv.ofBijective (fun x => ⟨pos x, hpos_lt_n x⟩) (Finite.injective_iff_bijective.mp hpos_inj)
      let π : Equiv.Perm (Fin n) := σ.symm
      have hπ_symm : ∀ x : Fin n, (π.symm x).val = pos x := fun x => by
        change (σ x).val = pos x; rfl
      have hcard_eq : (D.relabel π).backwardArcs.card = D.backwardArcs.card := by
        have hL : (D.relabel π).backwardArcs.card =
            ∑ p : Fin n × Fin n, if pos p.2 < pos p.1 ∧ D.adj p.1 p.2 = true then 1 else 0 := by
          unfold OrientedDigraph.backwardArcs; rw [Finset.card_filter]
          exact Fintype.sum_equiv (Equiv.prodCongr π π) _ _ fun e => by
            change (if e.2 < e.1 ∧ D.adj (π e.1) (π e.2) = true then 1 else 0) =
              if pos (π e.2) < pos (π e.1) ∧ D.adj (π e.1) (π e.2) = true then 1 else 0
            rw [← hπ_symm, ← hπ_symm, π.symm_apply_apply, π.symm_apply_apply]; rfl
        have hR : D.backwardArcs.card =
            ∑ p : Fin n × Fin n, if p.2 < p.1 ∧ D.adj p.1 p.2 = true then 1 else 0 := by
          unfold OrientedDigraph.backwardArcs; rw [Finset.card_filter]
        rw [hL, hR]; refine Finset.sum_congr rfl fun ⟨u, v⟩ _ => ?_
        by_cases huv : D.adj u v = true
        · simp only [huv, and_true]
          have hiff : (pos v < pos u) ↔ (v < u) := by
            by_cases huI : u ∈ I <;> by_cases hvI : v ∈ I
            · by_cases huR : u ∈ R <;> by_cases hvR : v ∈ R
              · have huL : u ∉ L := fun h => (Finset.mem_sdiff.mp h).2 huR
                have hvL : v ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hvR
                dsimp only [pos]; simp only [huL, hvL, huR, hvR, ↓reduceIte]
                constructor
                · intro h; by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with rfl | hgt
                  · exact lt_irrefl _ h
                  · have := hpos_mono_set R u v huR hvR hgt; omega
                · intro h; have := hpos_mono_set R v u hvR huR h; omega
              · exact absurd (hR_closed u huR v hvI huv) hvR
              · by_cases hvu : v < u
                · have hbad := hno_back_I v u hvI huI hvu
                  rw [huv] at hbad; exact Bool.noConfusion hbad
                · have huL : u ∈ L := Finset.mem_sdiff.mpr ⟨huI, huR⟩
                  have hvL : v ∉ L := fun h => (Finset.mem_sdiff.mp h).2 hvR
                  have hlt_p : pos u < pos v := by
                    dsimp only [pos]; simp only [huL, hvL, hvR, ↓reduceIte]
                    have := hpos_lt_card L u huL; omega
                  exact ⟨fun h => absurd h (not_lt_of_gt hlt_p), fun h => absurd h hvu⟩
              · have huL : u ∈ L := Finset.mem_sdiff.mpr ⟨huI, huR⟩
                have hvL : v ∈ L := Finset.mem_sdiff.mpr ⟨hvI, hvR⟩
                dsimp only [pos]; simp only [huL, hvL, ↓reduceIte]
                constructor
                · intro h; by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with rfl | hgt
                  · exact lt_irrefl _ h
                  · have := hpos_mono_set L u v huL hvL hgt; omega
                · intro h; have := hpos_mono_set L v u hvL huL h; omega
            · have hvL : v ∉ L := fun h => hvI (Finset.mem_sdiff.mp h).1
              have hvR : v ∉ R := fun h => hvI (hR_sub h)
              have hvb : pos v = v.val := by simp [pos, hvL, hvR]
              have huB := hpos_in_I u huI
              have ⟨hu1, hu2⟩ := (Finset.mem_filter.mp huI).2
              change i.val < u.val at hu1; change u.val < k.val at hu2
              change pos v < pos u ↔ v.val < u.val
              have hv_out : v.val ≤ i.val ∨ k.val ≤ v.val := by
                by_contra hh; push Not at hh
                exact hvI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, hh.2⟩)
              omega
            · have huL : u ∉ L := fun h => huI (Finset.mem_sdiff.mp h).1
              have huR : u ∉ R := fun h => huI (hR_sub h)
              have hub : pos u = u.val := by simp [pos, huL, huR]
              have hvB := hpos_in_I v hvI
              have ⟨hv1, hv2⟩ := (Finset.mem_filter.mp hvI).2
              change i.val < v.val at hv1; change v.val < k.val at hv2
              change pos v < pos u ↔ v.val < u.val
              have hu_out : u.val ≤ i.val ∨ k.val ≤ u.val := by
                by_contra hh; push Not at hh
                exact huI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1, hh.2⟩)
              omega
            · have huL : u ∉ L := fun h => huI (Finset.mem_sdiff.mp h).1
              have huR : u ∉ R := fun h => huI (hR_sub h)
              have hvL : v ∉ L := fun h => hvI (Finset.mem_sdiff.mp h).1
              have hvR : v ∉ R := fun h => hvI (hR_sub h)
              simp [pos, huL, huR, hvL, hvR]
          simp [hiff]
        · simp [huv]
      have hmed_π : IsMedianOrder (D.relabel π) := by
        rw [isMedianOrder_iff_card]; intro τ
        rw [hcard_eq]; exact (isMedianOrder_iff_card D).mp hmed (π * τ)
      have hσ_fix : ∀ x : Fin n, x ∉ I → π x = x := fun x hx => by
        apply σ.injective
        have hnotL : x ∉ L := fun h => hx (Finset.mem_sdiff.mp h).1
        have hnotR : x ∉ R := fun h => hx (hR_sub h)
        rw [σ.apply_symm_apply]
        exact Fin.ext (by change x.val = pos x; simp [pos, hnotL, hnotR])
      have hi_notI : i ∉ I := by simp [I]
      have hk_notI : k ∉ I := by simp [I]
      have hki_π : (D.relabel π).adj k i = true := by
        change D.adj (π k) (π i) = true
        rw [hσ_fix k hk_notI, hσ_fix i hi_notI]; exact hki
      have hfirst_π : (D.relabel π).adj i v1 = true :=
        hfirst_arc (D.relabel π) (hasDirectedCycleLe_relabel hno_q π) hmed_π hki_π
      have hπv1_adj : D.adj i (π v1) = true := by
        change D.adj (π i) (π v1) = true at hfirst_π; rwa [hσ_fix i hi_notI] at hfirst_π
      have hpos_πv1 : pos (π v1) = i.val + 1 := by
        have := hπ_symm (π v1); simp only [π.symm_apply_apply] at this; exact this.symm
      have hπv1_L : π v1 ∈ L := by
        by_contra hnotL
        by_cases hR' : π v1 ∈ R
        · dsimp only [pos] at hpos_πv1; simp only [hnotL, hR', ↓reduceIte] at hpos_πv1
          have hLpos := Finset.card_pos.mpr hL_ne; omega
        · have hnotI : π v1 ∉ I := fun h => hnotL (Finset.mem_sdiff.mpr ⟨h, hR'⟩)
          have hval : (π v1).val = i.val + 1 := by simpa [pos, hnotL, hR'] using hpos_πv1
          exact hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by change i.val < (π v1).val; omega, by change (π v1).val < k.val; omega⟩)
      have hπv1_R : π v1 ∈ R :=
        hreach0_le mstar (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hπv1_L).1, hπv1_adj⟩)
      exact (Finset.mem_sdiff.mp hπv1_L).2 hπv1_R

/-- Tournament strict second in-neighborhood `N^{--}(i)`: vertices `k ≠ i` with `k ∉ I(i)`
    and a directed 2-path `k → u → i` (in a tournament this equals the subset of `O(i)` reaching `i` in 2 steps). -/
def OrientedDigraph.secondInNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ D.inNbrs i ∧ ∃ u ∈ D.outNbrs k, D.adj u i = true

/-- Tournament strict second out-neighborhood `N^{++}(i)`: vertices `k ≠ i` with `k ∉ O(i)`
    and a directed 2-path `i → u → k` (in a tournament this equals the subset of `I(i)` reachable from `i` in 2 steps). -/
def OrientedDigraph.tournSecondOutNbrs {n : ℕ} (D : OrientedDigraph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun k =>
    k ≠ i ∧ k ∉ D.outNbrs i ∧ ∃ u ∈ D.outNbrs i, D.adj u k = true

/-- **`weighted_tournament_median_last_vertex_snc` (Track 3 `T2`):**
    On any finite weighted tournament with positive weights `w > 0` in a weighted median order,
    the last vertex `v = ⟨n - 1, _⟩` simultaneously obeys `w(O(v)) ≤ w(I(v))`,
    `N^{--}(v) = O(v)` (in-king: every `u ∈ O(v)` reaches `v` in 2 steps),
    and `w(O(v)) ≤ w(N^{++}(v))` (weighted Seymour). -/
theorem weighted_tournament_median_last_vertex_snc {n : ℕ} (hn : 0 < n)
    {D : OrientedDigraph n}
    (htourn : ∀ i j : Fin n, i ≠ j → D.adj i j = true ∨ D.adj j i = true)
    {w : Fin n → ℝ} (hw : ∀ i : Fin n, 0 < w i)
    (hmed : IsWeightedMedianOrder D w) :
    let v : Fin n := ⟨n - 1, by omega⟩
    (∑ u ∈ D.outNbrs v, w u ≤ ∑ u ∈ D.inNbrs v, w u) ∧
    (D.secondInNbrs v = D.outNbrs v) ∧
    (∑ u ∈ D.outNbrs v, w u ≤ ∑ u ∈ D.tournSecondOutNbrs v, w u) := by
  intro v
  -- Part 1: `w(O(v)) ≤ w(I(v))` via left-move of `v` before `⟨0, hn⟩`.
  have hpart1 : ∑ u ∈ D.outNbrs v, w u ≤ ∑ u ∈ D.inNbrs v, w u := by
    by_cases hn1 : n = 1
    · have hO : D.outNbrs v = ∅ := by
        ext u; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have heq : u = v := Fin.ext (by have := u.isLt; dsimp [v]; omega)
        rw [heq]; simp [D.irrefl]
      have hI : D.inNbrs v = ∅ := by
        ext u; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        have heq : u = v := Fin.ext (by have := u.isLt; dsimp [v]; omega)
        rw [heq]; simp [D.irrefl]
      simp [hO, hI]
    · have h0v : (⟨0, hn⟩ : Fin n) < v := by change 0 < n - 1; omega
      have hm := median_left_move_ineq hmed ⟨0, hn⟩ v h0v (hw v)
      have hOeq : D.outNbrs v ∩ (Finset.univ.filter fun u => (⟨0, hn⟩ : Fin n) ≤ u ∧ u < v) =
          D.outNbrs v := Finset.ext fun u => by
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          OrientedDigraph.outNbrs, and_iff_left_iff_imp]
        intro hu; refine ⟨Nat.zero_le u.val, ?_⟩
        by_contra hge; change ¬(u.val < n - 1) at hge
        have heq : u = v := Fin.ext (by have := u.isLt; change u.val = n - 1; omega)
        rw [heq, D.irrefl] at hu; exact Bool.false_ne_true hu
      have hIeq : D.inNbrs v ∩ (Finset.univ.filter fun u => (⟨0, hn⟩ : Fin n) ≤ u ∧ u < v) =
          D.inNbrs v := Finset.ext fun u => by
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          OrientedDigraph.inNbrs, and_iff_left_iff_imp]
        intro hu; refine ⟨Nat.zero_le u.val, ?_⟩
        by_contra hge; change ¬(u.val < n - 1) at hge
        have heq : u = v := Fin.ext (by have := u.isLt; change u.val = n - 1; omega)
        rw [heq, D.irrefl] at hu; exact Bool.false_ne_true hu
      simpa only [hOeq, hIeq] using hm
  -- Part 2: `D.secondInNbrs v = O(v)` (in-king).
  have hpart2 : D.secondInNbrs v = D.outNbrs v := by
    ext c; constructor
    · intro hc
      obtain ⟨hcv, hnotI, _⟩ := (Finset.mem_filter.mp hc).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact (htourn c v hcv).resolve_left fun h => hnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · intro hc
      have hvc : D.adj v c = true := (Finset.mem_filter.mp hc).2
      have hcv_ne : c ≠ v := fun h => by subst h; rw [D.irrefl] at hvc; exact Bool.false_ne_true hvc
      have hcv_lt : c < v := by
        have := Fin.val_ne_of_ne hcv_ne; change c.val < n - 1; dsimp [v] at this; omega
      have hc_notI : c ∉ D.inNbrs v := fun h => by
        have ha := (Finset.mem_filter.mp h).2; rw [D.antisymm v c hvc] at ha; exact Bool.false_ne_true ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcv_ne, hc_notI, ?_⟩
      by_contra hno2; push Not at hno2
      let J : Finset (Fin n) := Finset.univ.filter fun z => c < z ∧ z < v
      have hOc_sub : D.outNbrs c ∩ J ⊆ D.outNbrs v ∩ J := fun z hz => by
        obtain ⟨hcz, hJ⟩ := Finset.mem_inter.mp hz
        have hcz' : D.adj c z = true := (Finset.mem_filter.mp hcz).2
        have hzv_ne : z ≠ v := Fin.ne_of_lt (Finset.mem_filter.mp hJ).2.2
        have hzv_f : D.adj z v = false := by
          cases h : D.adj z v
          · rfl
          · exact absurd h (hno2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcz'⟩))
        have hvz : D.adj v z = true := (htourn z v hzv_ne).resolve_left (by simp [hzv_f])
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩, hJ⟩
      have hIv_sub : D.inNbrs v ∩ J ⊆ D.inNbrs c ∩ J := fun z hz => by
        obtain ⟨hzv, hJ⟩ := Finset.mem_inter.mp hz
        have hzv' : D.adj z v = true := (Finset.mem_filter.mp hzv).2
        have hcz_ne : c ≠ z := Fin.ne_of_lt (Finset.mem_filter.mp hJ).2.1
        have hcz_f : D.adj c z = false := by
          cases h : D.adj c z
          · rfl
          · exact absurd hzv' (hno2 z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
        have hzc : D.adj z c = true := (htourn c z hcz_ne).resolve_left (by simp [hcz_f])
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzc⟩, hJ⟩
      have hL_move := median_left_move_ineq hmed c v hcv_lt (hw v)
      have hR_move := median_right_move_ineq hmed c v hcv_lt (hw c)
      dsimp only at hL_move hR_move
      have hO_ins : D.outNbrs v ∩ (Finset.univ.filter fun u => c ≤ u ∧ u < v) =
          insert c (D.outNbrs v ∩ J) := by
        ext u; simp only [J, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.outNbrs]
        constructor
        · rintro ⟨hu, h1, h2⟩
          rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, hlt, h2⟩
        · rintro (rfl | ⟨hu, h1, h2⟩)
          · exact ⟨hvc, le_rfl, hcv_lt⟩
          · exact ⟨hu, le_of_lt h1, h2⟩
      have hI_eq : D.inNbrs v ∩ (Finset.univ.filter fun u => c ≤ u ∧ u < v) =
          D.inNbrs v ∩ J := by
        ext u; simp only [J, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          OrientedDigraph.inNbrs]
        constructor
        · rintro ⟨hu, h1, h2⟩
          refine ⟨hu, lt_of_le_of_ne h1 fun heq => ?_, h2⟩
          rw [← heq, D.antisymm v c hvc] at hu; exact Bool.false_ne_true hu
        · rintro ⟨hu, h1, h2⟩; exact ⟨hu, le_of_lt h1, h2⟩
      have hIc_ins : D.inNbrs c ∩ (Finset.univ.filter fun u => c < u ∧ u ≤ v) =
          insert v (D.inNbrs c ∩ J) := by
        ext u; simp only [J, Finset.mem_inter, Finset.mem_insert, Finset.mem_filter,
          Finset.mem_univ, true_and, OrientedDigraph.inNbrs]
        constructor
        · rintro ⟨hu, h1, h2⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hu, h1, hlt⟩
        · rintro (rfl | ⟨hu, h1, h2⟩)
          · exact ⟨hvc, hcv_lt, le_rfl⟩
          · exact ⟨hu, h1, le_of_lt h2⟩
      have hOc_eq : D.outNbrs c ∩ (Finset.univ.filter fun u => c < u ∧ u ≤ v) =
          D.outNbrs c ∩ J := by
        ext u; simp only [J, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          OrientedDigraph.outNbrs]
        constructor
        · rintro ⟨hu, h1, h2⟩
          refine ⟨hu, h1, lt_of_le_of_ne h2 fun heq => ?_⟩
          rw [heq, D.antisymm v c hvc] at hu; exact Bool.false_ne_true hu
        · rintro ⟨hu, h1, h2⟩; exact ⟨hu, h1, le_of_lt h2⟩
      have hc_not : c ∉ D.outNbrs v ∩ J := by simp [J]
      have hv_not : v ∉ D.inNbrs c ∩ J := by simp [J]
      rw [hO_ins, Finset.sum_insert hc_not, hI_eq] at hL_move
      rw [hIc_ins, Finset.sum_insert hv_not, hOc_eq] at hR_move
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hOc_sub fun _ _ _ => le_of_lt (hw _)
      have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hIv_sub fun _ _ _ => le_of_lt (hw _)
      linarith [hL_move, hR_move, h1, h2, hw c, hw v]
  -- Part 3: `w(O(v)) ≤ w(N^{++}(v))` (8-line weighted Havet–Thomassé proof).
  have hpart3 : ∑ u ∈ D.outNbrs v, w u ≤ ∑ u ∈ D.tournSecondOutNbrs v, w u := by
    let O : Finset (Fin n) := D.outNbrs v
    let G : Finset (Fin n) := D.inNbrs v ∩ D.tournSecondOutNbrs v
    let B : Finset (Fin n) := D.inNbrs v \ D.tournSecondOutNbrs v
    have hG_sub : G ⊆ D.tournSecondOutNbrs v := Finset.inter_subset_right
    have hB_beats_O : ∀ b ∈ B, ∀ o ∈ O, D.adj b o = true := fun b hb o ho => by
      obtain ⟨hbI, hb_notS⟩ := Finset.mem_sdiff.mp hb
      have hbv : D.adj b v = true := (Finset.mem_filter.mp hbI).2
      have hvo : D.adj v o = true := (Finset.mem_filter.mp ho).2
      have hbo_ne : b ≠ o := fun h => by subst h; rw [D.antisymm v b hvo] at hbv; exact Bool.false_ne_true hbv
      have hob_f : D.adj o b = false := by
        cases h : D.adj o b
        · rfl
        · exfalso; apply hb_notS
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun heq => by subst heq; rw [D.irrefl] at hbv; exact Bool.false_ne_true hbv,
            fun hvb => by
              have hvb' : D.adj v b = true := (Finset.mem_filter.mp hvb).2
              rw [D.antisymm b v hbv] at hvb'; exact Bool.false_ne_true hvb',
            o, ho, h⟩
      exact (htourn b o hbo_ne).resolve_right (by simp [hob_f])
    by_contra hlt; push Not at hlt
    have hlt_G : ∑ u ∈ G, w u < ∑ u ∈ O, w u :=
      lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg hG_sub fun _ _ _ => le_of_lt (hw _)) hlt
    let Sval (i : ℕ) : ℝ :=
      (∑ u ∈ O.filter (fun u => i ≤ u.val), w u) - (∑ u ∈ G.filter (fun u => i ≤ u.val), w u)
    have hS0 : 0 < Sval 0 := by
      have hO0 : O.filter (fun u => 0 ≤ u.val) = O := Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
      have hG0 : G.filter (fun u => 0 ≤ u.val) = G := Finset.filter_true_of_mem fun _ _ => Nat.zero_le _
      dsimp only [Sval]; rw [hO0, hG0]; linarith
    have hSv : Sval (n - 1) = 0 := by
      have hO1 : O.filter (fun u => n - 1 ≤ u.val) = ∅ := Finset.filter_eq_empty_iff.mpr fun u hu h => by
        have heq : u = v := Fin.ext (by dsimp [v]; omega)
        rw [heq] at hu; have := (Finset.mem_filter.mp hu).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
      have hG1 : G.filter (fun u => n - 1 ≤ u.val) = ∅ := Finset.filter_eq_empty_iff.mpr fun u hu h => by
        have heq : u = v := Fin.ext (by dsimp [v]; omega)
        rw [heq] at hu; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).1).2; rw [D.irrefl] at this; exact Bool.false_ne_true this
      dsimp only [Sval]; rw [hO1, hG1]; simp
    let maxIdx : Finset ℕ := (Finset.range n).filter fun i => ∀ j ∈ Finset.range n, Sval j ≤ Sval i
    have hmax_ne : maxIdx.Nonempty := by
      obtain ⟨i0, hi0, hge⟩ := Finset.exists_max_image (Finset.range n) Sval ⟨0, Finset.mem_range.mpr hn⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨hi0, hge⟩⟩
    let is : ℕ := maxIdx.max' hmax_ne
    have his_mem : is ∈ maxIdx := Finset.max'_mem maxIdx hmax_ne
    have his_lt_n : is < n := Finset.mem_range.mp (Finset.mem_filter.mp his_mem).1
    have his_max : ∀ j ∈ Finset.range n, Sval j ≤ Sval is := (Finset.mem_filter.mp his_mem).2
    have his_pos : 0 < Sval is := lt_of_lt_of_le hS0 (his_max 0 (Finset.mem_range.mpr hn))
    have his_lt_v : is < n - 1 := by
      by_contra hge
      have heq : is = n - 1 := by omega
      rw [heq, hSv] at his_pos; linarith
    let vi : Fin n := ⟨is, his_lt_n⟩
    have hS_step : ∀ (A : Finset (Fin n)),
        A.filter (fun u => is ≤ u.val) =
          if vi ∈ A then insert vi (A.filter (fun u => is + 1 ≤ u.val))
          else A.filter (fun u => is + 1 ≤ u.val) := fun A => by
      ext u; split_ifs with hvi
      · simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hu, hle⟩
          by_cases heq : u.val = is
          · exact Or.inl (Fin.ext heq)
          · exact Or.inr ⟨hu, by omega⟩
        · rintro (rfl | ⟨hu, hle⟩)
          · exact ⟨hvi, le_rfl⟩
          · exact ⟨hu, by omega⟩
      · simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hu, hle⟩
          refine ⟨hu, by
            by_contra hlt'; have heq : u = vi := Fin.ext (by dsimp [vi]; omega); exact hvi (heq ▸ hu)⟩
        · rintro ⟨hu, hle⟩; exact ⟨hu, by omega⟩
    have hvi_O : vi ∈ O := by
      by_contra hnotO
      have hsucc : is + 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have hgt_succ : Sval is ≤ Sval (is + 1) := by
        dsimp only [Sval]; rw [hS_step O, hS_step G, ite_eq_right hnotO]
        split_ifs with hviG
        · rw [Finset.sum_insert (by simp [vi])]; linarith [hw vi]
        · linarith
      have hmem_s : is + 1 ∈ maxIdx := Finset.mem_filter.mpr
        ⟨hsucc, fun j hj => (his_max j hj).trans hgt_succ⟩
      have := Finset.le_max' maxIdx (is + 1) hmem_s; omega
    -- Apply left-move of `v` before `vi`.
    have hm_vi := median_left_move_ineq hmed vi v (by change is < n - 1; omega) (hw v)
    dsimp only at hm_vi
    let Jv : Finset (Fin n) := Finset.univ.filter fun u => vi ≤ u ∧ u < v
    have hO_Jv : D.outNbrs v ∩ Jv = O.filter (fun u => is ≤ u.val) := by
      ext u; simp only [Jv, O, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.le_def, Fin.lt_def, OrientedDigraph.outNbrs]
      constructor
      · rintro ⟨hu, h1, _⟩; exact ⟨hu, h1⟩
      · rintro ⟨hu, h1⟩; refine ⟨hu, h1, ?_⟩
        by_contra hge; have heq : u = v := Fin.ext (by dsimp [v] at hge ⊢; omega)
        rw [heq, D.irrefl] at hu; exact Bool.false_ne_true hu
    have hI_Jv : D.inNbrs v ∩ Jv =
        G.filter (fun u => is ≤ u.val) ∪ B.filter (fun u => is ≤ u.val) := by
      ext u; simp only [Jv, G, B, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff,
        Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, Fin.lt_def, OrientedDigraph.inNbrs]
      constructor
      · rintro ⟨hu, h1, _⟩
        by_cases hs : u ∈ D.tournSecondOutNbrs v
        · exact Or.inl ⟨⟨hu, hs⟩, h1⟩
        · exact Or.inr ⟨⟨hu, hs⟩, h1⟩
      · rintro (⟨⟨hu, _⟩, h1⟩ | ⟨⟨hu, _⟩, h1⟩) <;>
        · refine ⟨hu, h1, ?_⟩
          by_contra hge; have heq : u = v := Fin.ext (by dsimp [v] at hge ⊢; omega)
          rw [heq, D.irrefl] at hu; exact Bool.false_ne_true hu
    have hGB_disj : Disjoint (G.filter (fun u => is ≤ u.val)) (B.filter (fun u => is ≤ u.val)) := by
      rw [Finset.disjoint_left]; intro u h1 h2
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2
        (Finset.mem_inter.mp (Finset.mem_filter.mp h1).1).2
    change ∑ u ∈ D.outNbrs v ∩ Jv, w u ≤ ∑ u ∈ D.inNbrs v ∩ Jv, w u at hm_vi
    rw [hO_Jv, hI_Jv, Finset.sum_union hGB_disj] at hm_vi
    have hB_pos : 0 < ∑ u ∈ B.filter (fun u => is ≤ u.val), w u := by
      dsimp only [Sval] at his_pos; linarith
    have hB_ne : (B.filter (fun u => is ≤ u.val)).Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; rw [he, Finset.sum_empty] at hB_pos; linarith
    let b : Fin n := (B.filter (fun u => is ≤ u.val)).min' hB_ne
    have hb_mem : b ∈ B.filter (fun u => is ≤ u.val) := Finset.min'_mem _ hB_ne
    have hb_B : b ∈ B := (Finset.mem_filter.mp hb_mem).1
    have hb_ge : is ≤ b.val := (Finset.mem_filter.mp hb_mem).2
    have hb_ne_vi : b ≠ vi := fun h => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_B).1).2
      have h2 := (Finset.mem_filter.mp hvi_O).2
      rw [h] at h1; rw [D.antisymm v vi h2] at h1; exact Bool.false_ne_true h1
    have hvi_lt_b : vi < b := by
      change is < b.val; have := Fin.val_ne_of_ne hb_ne_vi; dsimp [vi] at this; omega
    let J : Finset (Fin n) := Finset.univ.filter fun u => vi ≤ u ∧ u < b
    have hOJ_sub : O ∩ J ⊆ D.outNbrs b ∩ J := fun u hu => by
      obtain ⟨huO, huJ⟩ := Finset.mem_inter.mp hu
      exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB_beats_O b hb_B u huO⟩, huJ⟩
    have hIb_sub : D.inNbrs b ∩ J ⊆ G ∩ J := fun u hu => by
      obtain ⟨hub, huJ⟩ := Finset.mem_inter.mp hu
      have ⟨hu1, hu2⟩ := (Finset.mem_filter.mp huJ).2
      have hub_a : D.adj u b = true := (Finset.mem_filter.mp hub).2
      have huv_ne : u ≠ v := fun h => by
        have hbv := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_B).1).2
        rw [h] at hub_a; rw [D.antisymm b v hbv] at hub_a; exact Bool.false_ne_true hub_a
      have hu_notO : u ∉ O := fun huO => by
        have hbu := hB_beats_O b hb_B u huO; rw [D.antisymm b u hbu] at hub_a; exact Bool.false_ne_true hub_a
      have hu_I : u ∈ D.inNbrs v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (htourn u v huv_ne).resolve_right fun hvu => hu_notO (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩)⟩
      have hu_notB : u ∉ B := fun huB => by
        have hle := Finset.min'_le _ u (Finset.mem_filter.mpr ⟨huB, hu1⟩)
        exact not_lt_of_ge hle hu2
      have hu_S : u ∈ D.tournSecondOutNbrs v := by
        by_contra hns; exact hu_notB (Finset.mem_sdiff.mpr ⟨hu_I, hns⟩)
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hu_I, hu_S⟩, huJ⟩
    have hm_b := median_left_move_ineq hmed vi b hvi_lt_b (hw b)
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hOJ_sub fun _ _ _ => le_of_lt (hw _)
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hIb_sub fun _ _ _ => le_of_lt (hw _)
    have hOJ_le_GJ : ∑ u ∈ O ∩ J, w u ≤ ∑ u ∈ G ∩ J, w u := (h1.trans hm_b).trans h2
    have hsplit_O : ∑ u ∈ O.filter (fun u => is ≤ u.val), w u =
        (∑ u ∈ O ∩ J, w u) + ∑ u ∈ O.filter (fun u => b.val ≤ u.val), w u := by
      have hdisj : Disjoint (O ∩ J) (O.filter (fun u => b.val ≤ u.val)) := by
        rw [Finset.disjoint_left]; intro u ha hb
        exact not_lt_of_ge (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2.2
      rw [← Finset.sum_union hdisj]; congr 1; ext u
      simp only [J, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
        true_and, Fin.le_def, Fin.lt_def]; constructor
      · rintro ⟨hu, hle⟩; by_cases h : u.val < b.val
        · exact Or.inl ⟨hu, hle, h⟩
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, hle, _⟩ | ⟨hu, hle⟩) <;> exact ⟨hu, by omega⟩
    have hsplit_G : ∑ u ∈ G.filter (fun u => is ≤ u.val), w u =
        (∑ u ∈ G ∩ J, w u) + ∑ u ∈ G.filter (fun u => b.val ≤ u.val), w u := by
      have hdisj : Disjoint (G ∩ J) (G.filter (fun u => b.val ≤ u.val)) := by
        rw [Finset.disjoint_left]; intro u ha hb
        exact not_lt_of_ge (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp (Finset.mem_inter.mp ha).2).2.2
      rw [← Finset.sum_union hdisj]; congr 1; ext u
      simp only [J, Finset.mem_filter, Finset.mem_union, Finset.mem_inter, Finset.mem_univ,
        true_and, Fin.le_def, Fin.lt_def]; constructor
      · rintro ⟨hu, hle⟩; by_cases h : u.val < b.val
        · exact Or.inl ⟨hu, hle, h⟩
        · exact Or.inr ⟨hu, by omega⟩
      · rintro (⟨hu, hle, _⟩ | ⟨hu, hle⟩) <;> exact ⟨hu, by omega⟩
    have hSb_ge : Sval is ≤ Sval b.val := by dsimp only [Sval]; linarith [hsplit_O, hsplit_G, hOJ_le_GJ]
    have hb_max : b.val ∈ maxIdx := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr b.isLt, fun j hj => (his_max j hj).trans hSb_ge⟩
    have hle_is : b.val ≤ is := Finset.le_max' maxIdx b.val hb_max
    have hlt_b : is < b.val := hvi_lt_b
    omega
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Package E — Universal Two-Sided Arc-Ordering Kernel Filtration Theorem (Track 1 `T1-B2`) -/

private lemma finrank_matrix_col_row_subspace_le {𝔽 : Type*} [Field 𝔽] {m k : ℕ}
    (W₁ : Submodule 𝔽 (Fin m → 𝔽)) (W₂ : Submodule 𝔽 (Fin k → 𝔽)) :
    let S : Submodule 𝔽 (Matrix (Fin m) (Fin k) 𝔽) :=
      { carrier := { M | (∀ j : Fin k, (fun i => M i j) ∈ W₁) ∧
                         (∀ i : Fin m, (fun j => M i j) ∈ W₂) }
        add_mem' := fun h1 h2 =>
          ⟨fun j => W₁.add_mem (h1.1 j) (h2.1 j), fun i => W₂.add_mem (h1.2 i) (h2.2 i)⟩
        zero_mem' := ⟨fun _ => W₁.zero_mem, fun _ => W₂.zero_mem⟩
        smul_mem' := fun r _ h =>
          ⟨fun j => W₁.smul_mem r (h.1 j), fun i => W₂.smul_mem r (h.2 i)⟩ }
    Module.finrank 𝔽 S ≤ Module.finrank 𝔽 W₁ * Module.finrank 𝔽 W₂ := by
  intro S
  let d₁ := Module.finrank 𝔽 W₁
  let d₂ := Module.finrank 𝔽 W₂
  let b₁ : Module.Basis (Fin d₁) 𝔽 W₁ := Module.finBasis 𝔽 W₁
  let b₂ : Module.Basis (Fin d₂) 𝔽 W₂ := Module.finBasis 𝔽 W₂
  let Ψ : Matrix (Fin d₁) (Fin d₂) 𝔽 →ₗ[𝔽] Matrix (Fin m) (Fin k) 𝔽 :=
    { toFun := fun C => Matrix.of fun i j =>
        ∑ p : Fin d₁, ∑ q : Fin d₂, C p q * (b₁ p).1 i * (b₂ q).1 j
      map_add' := fun C₁ C₂ => by
        ext i j; simp only [Matrix.of_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      map_smul' := fun r C => by
        ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  obtain ⟨W₁', hcompl⟩ := Submodule.exists_isCompl W₁
  let proj₁ : (Fin m → 𝔽) →ₗ[𝔽] W₁ := Submodule.projectionOnto W₁ W₁' hcompl
  have hS_le : S ≤ LinearMap.range Ψ := by
    intro M hM
    let α (p : Fin d₁) (j : Fin k) : 𝔽 := b₁.repr ⟨fun i => M i j, hM.1 j⟩ p
    have hα_mem : ∀ p : Fin d₁, (fun j => α p j) ∈ W₂ := fun p => by
      let fp : (Fin m → 𝔽) →ₗ[𝔽] 𝔽 := (b₁.coord p).comp proj₁
      have hfp_eq : ∀ j : Fin k, α p j = ∑ i : Fin m, fp (Pi.single i 1) * M i j := fun j => by
        have h1 : fp (fun i => M i j) = α p j := by
          dsimp only [fp, proj₁, LinearMap.comp_apply]
          rw [Submodule.projectionOnto_apply_left hcompl ⟨fun i => M i j, hM.1 j⟩]; rfl
        rw [← h1]
        have hv : (fun i => M i j) = ∑ i : Fin m, M i j • Pi.single i (1 : 𝔽) := by
          ext i; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by simp [smul_eq_mul, mul_comm]
      have hsum_eq : (fun j => α p j) = ∑ i : Fin m, fp (Pi.single i 1) • (fun j => M i j) := by
        ext j; rw [hfp_eq j, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ => rfl
      rw [hsum_eq]
      exact Submodule.sum_mem W₂ fun i _ => W₂.smul_mem _ (hM.2 i)
    let C : Matrix (Fin d₁) (Fin d₂) 𝔽 := Matrix.of fun p q => b₂.repr ⟨fun j => α p j, hα_mem p⟩ q
    refine ⟨C, Matrix.ext fun i j => ?_⟩
    have hM_col : ∀ p : Fin d₁, α p j = ∑ q : Fin d₂, C p q * (b₂ q).1 j := fun p => by
      have h := congrFun (congrArg Subtype.val (b₂.sum_repr ⟨fun j => α p j, hα_mem p⟩)) j
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    have hM_exp : M i j = ∑ p : Fin d₁, α p j * (b₁ p).1 i := by
      have h := congrFun (congrArg Subtype.val (b₁.sum_repr ⟨fun i => M i j, hM.1 j⟩)) i
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul] at h
      exact h.symm
    change (∑ p : Fin d₁, ∑ q : Fin d₂, C p q * (b₁ p).1 i * (b₂ q).1 j) = M i j
    rw [hM_exp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hM_col p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  calc Module.finrank 𝔽 S
      ≤ Module.finrank 𝔽 (LinearMap.range Ψ) := Submodule.finrank_mono hS_le
    _ ≤ Module.finrank 𝔽 (Matrix (Fin d₁) (Fin d₂) 𝔽) := LinearMap.finrank_range_le Ψ
    _ = d₁ * d₂ := by simp [Module.finrank_matrix]

/-- Projection to block coordinate `i` of the suffix-supported left kernel
    `ker(L_U|_{suffix t, col j})` along an arc ordering `ord`. -/
def arcPrefixLeftKer {n : ℕ} (D : OrientedDigraph n) (a c : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽)
    (ord : List { p : Fin n × Fin n // D.adj p.1 p.2 = true })
    (t : Fin ord.length) : Submodule 𝔽 (Fin (a (ord.get t).1.1) → 𝔽) where
  carrier := { u | ∃ f : (∀ i' : Fin n, Fin (a i') → 𝔽),
    f (ord.get t).1.1 = u ∧
    (∀ i' (h : D.adj i' (ord.get t).1.2 = true),
      ⟨(i', (ord.get t).1.2), h⟩ ∈ ord.take t.val → f i' = 0) ∧
    (∀ i', D.adj i' (ord.get t).1.2 = false → f i' = 0) ∧
    (∀ r : Fin n, D.isGap r (ord.get t).1.2 = true →
      ∑ i' : Fin n, (blockMatGet U r i').mulVec (f i') = 0) }
  add_mem' := fun {u₁ u₂} ⟨f₁, h1, hp1, hf1, hg1⟩ ⟨f₂, h2, hp2, hf2, hg2⟩ =>
    ⟨fun i' => f₁ i' + f₂ i', by dsimp only; rw [h1, h2],
     fun i' h hmem => by dsimp only; rw [hp1 i' h hmem, hp2 i' h hmem, add_zero],
     fun i' h => by dsimp only; rw [hf1 i' h, hf2 i' h, add_zero],
     fun r hr => by
       simp_rw [Matrix.mulVec_add, Finset.sum_add_distrib, hg1 r hr, hg2 r hr, add_zero]⟩
  zero_mem' := ⟨fun _ => 0, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => by simp⟩
  smul_mem' := fun k {u} ⟨f, h1, hp, hf, hg⟩ =>
    ⟨fun i' => k • f i', by dsimp only; rw [h1],
     fun i' h hmem => by dsimp only; rw [hp i' h hmem, smul_zero],
     fun i' h => by dsimp only; rw [hf i' h, smul_zero],
     fun r hr => by simp_rw [Matrix.mulVec_smul, ← Finset.smul_sum, hg r hr, smul_zero]⟩

/-- Projection to block coordinate `j` of the suffix-supported right kernel
    `ker(R_V|_{suffix t, row i})` along an arc ordering `ord`. -/
def arcPrefixRightKer {n : ℕ} (D : OrientedDigraph n) (b d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (V : BlockMat D.adj b d 𝔽)
    (ord : List { p : Fin n × Fin n // D.adj p.1 p.2 = true })
    (t : Fin ord.length) : Submodule 𝔽 (Fin (b (ord.get t).1.2) → 𝔽) where
  carrier := { v | ∃ g : (∀ j' : Fin n, Fin (b j') → 𝔽),
    g (ord.get t).1.2 = v ∧
    (∀ j' (h : D.adj (ord.get t).1.1 j' = true),
      ⟨((ord.get t).1.1, j'), h⟩ ∈ ord.take t.val → g j' = 0) ∧
    (∀ j', D.adj (ord.get t).1.1 j' = false → g j' = 0) ∧
    (∀ s : Fin n, D.isGap (ord.get t).1.1 s = true →
      ∑ j' : Fin n, Matrix.vecMul (g j') (blockMatGet V j' s) = 0) }
  add_mem' := fun {v₁ v₂} ⟨g₁, h1, hp1, hf1, hg1⟩ ⟨g₂, h2, hp2, hf2, hg2⟩ =>
    ⟨fun j' => g₁ j' + g₂ j', by dsimp only; rw [h1, h2],
     fun j' h hmem => by dsimp only; rw [hp1 j' h hmem, hp2 j' h hmem, add_zero],
     fun j' h => by dsimp only; rw [hf1 j' h, hf2 j' h, add_zero],
     fun s hs => by
       simp_rw [Matrix.add_vecMul, Finset.sum_add_distrib, hg1 s hs, hg2 s hs, add_zero]⟩
  zero_mem' := ⟨fun _ => 0, rfl, fun _ _ _ => rfl, fun _ _ => rfl,
    fun _ _ => by simp⟩
  smul_mem' := fun k {v} ⟨g, h1, hp, hf, hg⟩ =>
    ⟨fun j' => k • g j', by dsimp only; rw [h1],
     fun j' h hmem => by dsimp only; rw [hp j' h hmem, smul_zero],
     fun j' h => by dsimp only; rw [hf j' h, smul_zero],
     fun s hs => by simp_rw [Matrix.smul_vecMul, ← Finset.smul_sum, hg s hs, smul_zero]⟩

private lemma finrank_submodule_le_of_ker_range {𝔽 V B : Type*} [Field 𝔽]
    [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    [AddCommGroup B] [Module 𝔽 B]
    (S : Submodule 𝔽 V) (f : S →ₗ[𝔽] B)
    {k r : ℕ} (hk : Module.finrank 𝔽 (LinearMap.ker f) ≤ k)
    (hr : Module.finrank 𝔽 (LinearMap.range f) ≤ r) :
    Module.finrank 𝔽 S ≤ r + k := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  omega

/-- **`two_sided_arc_ordering_kernel_bound` (Track 1 `Theorem T1-B2`):**
    For every finite oriented digraph `D`, every field `𝔽`, every `(a, b, c, d)`, every
    deterministic `(U, V)`, and every arc ordering `ord` covering all arcs of `D`:
    `finrank (ker (stackedGapMap4 D a b c d U V)) ≤ ∑ t : Fin ord.length, finrank (W_L t) * finrank (W_R t)`. -/
theorem two_sided_arc_ordering_kernel_bound {n : ℕ} (D : OrientedDigraph n)
    (a b c d : Fin n → ℕ) {𝔽 : Type*} [Field 𝔽]
    (U : BlockMat D.adj c a 𝔽) (V : BlockMat D.adj b d 𝔽)
    (ord : List { p : Fin n × Fin n // D.adj p.1 p.2 = true })
    (_hnodup : ord.Nodup)
    (hmem : ∀ e : { p : Fin n × Fin n // D.adj p.1 p.2 = true }, e ∈ ord) :
    Module.finrank 𝔽 (LinearMap.ker (stackedGapMap4 D a b c d U V)) ≤
      ∑ t : Fin ord.length,
        Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord t) *
        Module.finrank 𝔽 (arcPrefixRightKer D b d V ord t) := by
  let K := LinearMap.ker (stackedGapMap4 D a b c d U V)
  let F (m : ℕ) : Submodule 𝔽 (BlockMat D.adj a b 𝔽) :=
    { carrier := { B | B ∈ K ∧ ∀ e ∈ ord.take m, B e = 0 }
      add_mem' := fun h1 h2 => ⟨K.add_mem h1.1 h2.1, fun e he => by simp [h1.2 e he, h2.2 e he]⟩
      zero_mem' := ⟨K.zero_mem, fun _ _ => rfl⟩
      smul_mem' := fun k _ h => ⟨K.smul_mem k h.1, fun e he => by simp [h.2 e he]⟩ }
  have hstep : ∀ (m : ℕ) (hm : m < ord.length),
      Module.finrank 𝔽 (F m) ≤
        Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord ⟨m, hm⟩) *
        Module.finrank 𝔽 (arcPrefixRightKer D b d V ord ⟨m, hm⟩) +
        Module.finrank 𝔽 (F (m + 1)) := by
    intro m hm
    let t : Fin ord.length := ⟨m, hm⟩
    let i := (ord.get t).1.1
    let j := (ord.get t).1.2
    let WL := arcPrefixLeftKer D a c U ord t
    let WR := arcPrefixRightKer D b d V ord t
    let St : Submodule 𝔽 (Matrix (Fin (a i)) (Fin (b j)) 𝔽) :=
      { carrier := { M | (∀ β : Fin (b j), (fun α => M α β) ∈ WL) ∧
                         (∀ α : Fin (a i), (fun β => M α β) ∈ WR) }
        add_mem' := fun h1 h2 =>
          ⟨fun β => WL.add_mem (h1.1 β) (h2.1 β), fun α => WR.add_mem (h1.2 α) (h2.2 α)⟩
        zero_mem' := ⟨fun _ => WL.zero_mem, fun _ => WR.zero_mem⟩
        smul_mem' := fun r _ h =>
          ⟨fun β => WL.smul_mem r (h.1 β), fun α => WR.smul_mem r (h.2 α)⟩ }
    let ev : F m →ₗ[𝔽] Matrix (Fin (a i)) (Fin (b j)) 𝔽 :=
      { toFun := fun B => B.1 (ord.get t)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_le : (LinearMap.ker ev).map (F m).subtype ≤ F (m + 1) := by
      rintro _ ⟨B, hBker, rfl⟩
      refine ⟨B.2.1, fun e he => ?_⟩
      have htake : ord.take (m + 1) = ord.take m ++ [ord.get t] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hm]; rfl
      rw [htake, List.mem_append, List.mem_singleton] at he
      rcases he with hp | rfl
      · exact B.2.2 e hp
      · exact hBker
    have hker_dim : Module.finrank 𝔽 (LinearMap.ker ev) ≤ Module.finrank 𝔽 (F (m + 1)) := by
      rw [← Submodule.finrank_map_subtype_eq (F m) (LinearMap.ker ev)]
      exact Submodule.finrank_mono hker_le
    have hrng_le : LinearMap.range ev ≤ St := by
      rintro _ ⟨B, rfl⟩
      constructor
      · intro β
        refine ⟨fun i' α => blockMatGet B.1 i' j α β, ?_, ?_, ?_, ?_⟩
        · have ht : D.adj i j = true := (ord.get t).2
          funext α; dsimp only [blockMatGet]; split_ifs
          · rfl
          · contradiction
        · intro i' h hp
          have hz := B.2.2 ⟨(i', j), h⟩ hp
          funext α; dsimp only [blockMatGet]; split_ifs
          · rw [hz]; rfl
          · contradiction
        · intro i' h; funext α; dsimp only; rw [blockMatGet_eq_zero B.1 h]; rfl
        · intro r hr
          funext γ
          have h0 := congrFun (congrFun (congrFun (congrArg Prod.fst B.2.1) ⟨(r, j), hr⟩) γ) β
          change (∑ i' : Fin n, blockMatGet U r i' * blockMatGet B.1 i' j) γ β = 0 at h0
          rw [Matrix.sum_apply] at h0
          simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.zero_apply]
          simpa [Matrix.mul_apply] using h0
      · intro α
        refine ⟨fun j' β => blockMatGet B.1 i j' α β, ?_, ?_, ?_, ?_⟩
        · have ht : D.adj i j = true := (ord.get t).2
          funext β; dsimp only [blockMatGet]; split_ifs
          · rfl
          · contradiction
        · intro j' h hp
          have hz := B.2.2 ⟨(i, j'), h⟩ hp
          funext β; dsimp only [blockMatGet]; split_ifs
          · rw [hz]; rfl
          · contradiction
        · intro j' h; funext β; dsimp only; rw [blockMatGet_eq_zero B.1 h]; rfl
        · intro s hs
          funext δ
          have h0 := congrFun (congrFun (congrFun (congrArg Prod.snd B.2.1) ⟨(i, s), hs⟩) α) δ
          change (∑ j' : Fin n, blockMatGet B.1 i j' * blockMatGet V j' s) α δ = 0 at h0
          rw [Matrix.sum_apply] at h0
          simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Pi.zero_apply]
          simpa [Matrix.mul_apply] using h0
    have hrng_dim : Module.finrank 𝔽 (LinearMap.range ev) ≤
        Module.finrank 𝔽 WL * Module.finrank 𝔽 WR :=
      (Submodule.finrank_mono hrng_le).trans (finrank_matrix_col_row_subspace_le WL WR)
    exact finrank_submodule_le_of_ker_range (F m) ev hker_dim hrng_dim
  have hdown : ∀ k : ℕ, k ≤ ord.length →
      Module.finrank 𝔽 (F (ord.length - k)) ≤
        ∑ t : Fin ord.length,
          if ord.length - k ≤ t.val then
            Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord t) *
            Module.finrank 𝔽 (arcPrefixRightKer D b d V ord t)
          else 0 := by
    intro k; induction k with
    | zero =>
        intro _
        have hbot : F ord.length = ⊥ := by
          ext B; constructor
          · intro hB; funext e
            exact hB.2 e (by rw [List.take_length]; exact hmem e)
          · rintro rfl; exact ⟨K.zero_mem, fun _ _ => rfl⟩
        rw [Nat.sub_zero, hbot, finrank_bot]; exact Nat.zero_le _
    | succ k ih =>
        intro hk
        have hm_lt : ord.length - (k + 1) < ord.length := by omega
        have hs := hstep (ord.length - (k + 1)) hm_lt
        rw [show ord.length - (k + 1) + 1 = ord.length - k by omega] at hs
        have hprev := ih (by omega)
        have hsplit : (∑ t : Fin ord.length,
              if ord.length - (k + 1) ≤ t.val then
                Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord t) *
                Module.finrank 𝔽 (arcPrefixRightKer D b d V ord t)
              else 0) =
            Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord ⟨ord.length - (k + 1), hm_lt⟩) *
            Module.finrank 𝔽 (arcPrefixRightKer D b d V ord ⟨ord.length - (k + 1), hm_lt⟩) +
            ∑ t : Fin ord.length,
              if ord.length - k ≤ t.val then
                Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord t) *
                Module.finrank 𝔽 (arcPrefixRightKer D b d V ord t)
              else 0 := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨ord.length - (k + 1), hm_lt⟩ : Fin ord.length))]
          simp only [le_refl, ↓reduceIte]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ
            (fun t : Fin ord.length => if ord.length - k ≤ t.val then
              Module.finrank 𝔽 (arcPrefixLeftKer D a c U ord t) *
              Module.finrank 𝔽 (arcPrefixRightKer D b d V ord t) else 0)
            (Finset.mem_univ (⟨ord.length - (k + 1), hm_lt⟩ : Fin ord.length))]
          simp only [show ¬(ord.length - k ≤ ord.length - (k + 1)) by omega, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun t ht => ?_
          have hne : t.val ≠ ord.length - (k + 1) :=
            Fin.val_ne_of_ne (Finset.ne_of_mem_erase ht)
          have hiff : (ord.length - (k + 1) ≤ t.val) ↔ (ord.length - k ≤ t.val) := by omega
          simp [hiff]
        omega
  have htop : K = F 0 := by ext B; simp [F]
  have hfin := hdown ord.length le_rfl
  have h0 : F 0 = F (ord.length - ord.length) := by rw [Nat.sub_self]
  change Module.finrank 𝔽 K ≤ _
  rw [htop, h0]
  exact hfin.trans_eq (Finset.sum_congr rfl fun t _ => ite_eq_left (by omega))

/-! ### Package F — Binary-Integrality Bridges for `§6` Goals 1 & 3 -/

/-- **Binary-aware Bridge 3d (`LiteralAllQCH q` from `IsBinaryOffDiag` Fredholm–Binomial):**
    Excludes fractional counterexamples `D13`/`D16` because `D.diagShiftMat δ` has off-diagonal
    entries strictly in `{0, 1}`. -/
theorem fredholm_binomial_binary_implies_literal_allQCH {q : ℕ} (hq : 3 ≤ q)
    (hFB : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsBinaryOffDiag C → HasMinScore C x a → FredholmBinomialHolds q C x a) :
    LiteralAllQCH q := by
  intro n hn D hdeg
  by_contra hno
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqfact_pos : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  let δ : ℝ := 1 / (2 * (q.factorial : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := by
    dsimp [δ]
    have h1 : (1 : ℝ) ≤ q.factorial := by exact_mod_cast Nat.factorial_pos q
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hsk : SoftKernel (D.diagShiftMat δ) x :=
    { x_nonneg := fun _ => by dsimp [x]; positivity
      x_sum := by dsimp [x]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [ne_of_gt hnR]
      C_nonneg := fun i j => by
        dsimp [OrientedDigraph.diagShiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        have h1 := D.adjMat_nonneg i j; split_ifs <;> linarith [hδ_pos]
      pair_le_one := fun i j => by
        dsimp [OrientedDigraph.diagShiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [D.adjMat_diag i]; linarith
        · simp [hij, Ne.symm hij, D.adjMat_pair_le_one i j] }
  have hbin : IsBinaryOffDiag (D.diagShiftMat δ) := fun i j hij => by
    dsimp [OrientedDigraph.diagShiftMat, OrientedDigraph.adjMat, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
    simp only [hij, ↓reduceIte, mul_zero, add_zero]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  let d : ℕ := (n + q - 1) / q
  have hqd : n ≤ q * d := by
    have hmod := Nat.div_add_mod (n + q - 1) q
    have hlt := Nat.mod_lt (n + q - 1) (by omega : 0 < q)
    dsimp [d]; omega
  let a : ℝ := ((d : ℝ) + δ) / n
  have hmin : HasMinScore (D.diagShiftMat δ) x a := fun v => by
    dsimp [rowScore, x, OrientedDigraph.diagShiftMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, a]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [D.adjMat_row_sum v, show ∑ j : Fin n, δ * (if v = j then (1 : ℝ) else 0) = δ by simp,
        show ((d : ℝ) + δ) / n = ((d : ℝ) + δ) * (1 / n) from div_eq_mul_one_div _ _, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 1 / n)
    have : d ≤ D.outDeg v := by
      have hv := hdeg v
      rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < q)]; omega
    have hcast : (d : ℝ) ≤ D.outDeg v := by exact_mod_cast this
    linarith
  have hF := hFB n (D.diagShiftMat δ) x a hsk hbin hmin
  unfold FredholmBinomialHolds at hF
  set h := max 0 ((q : ℝ) * a - 1)
  have hh_ge : (q : ℝ) * δ / n ≤ h := by
    refine le_trans ?_ (le_max_right _ _)
    dsimp [a]
    have hqdR : (n : ℝ) ≤ q * d := by exact_mod_cast hqd
    rw [show (q : ℝ) * (((d : ℝ) + δ) / n) - 1 = ((q * d - n) + q * δ) / n by field_simp [ne_of_gt hnR]; ring]
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hnR)
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh_ge
  have hT_eq : ∀ j ∈ Finset.Icc 3 q, tracePow (D.diagShiftMat δ) x j = δ ^ j / (n : ℝ) ^ (j - 1) := by
    intro j hj
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hjq := (Finset.mem_Icc.mp hj).2
    rw [tracePow_uniform_eq, D.trace_diagShiftMat_pow_of_no_cycle hno hjq δ]
    rw [show (n : ℝ) ^ j = (n : ℝ) * (n : ℝ) ^ (j - 1) by
      rw [← pow_succ', show j - 1 + 1 = j by omega]]
    field_simp [ne_of_gt hnR]
  have hterm_le : ∀ j ∈ Finset.Icc 3 q,
      h ^ (q - j) / ((q - j).factorial : ℝ) * (tracePow (D.diagShiftMat δ) x j / (j : ℝ)) ≤
      (h ^ (q - 1) / (q.factorial : ℝ)) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2) := by
    intro j hj
    have hj3 := (Finset.mem_Icc.mp hj).1
    have hjq := (Finset.mem_Icc.mp hj).2
    rw [hT_eq j hj]
    have hhn : (q : ℝ) * δ ≤ h * n := by rwa [div_le_iff₀ hnR] at hh_ge
    have hpow_hn : ((q : ℝ) * δ) ^ (j - 1) ≤ (h * n) ^ (j - 1) :=
      pow_le_pow_left₀ (by positivity) hhn _
    have hsplit_h : h ^ (q - 1) = h ^ (q - j) * h ^ (j - 1) := by
      rw [← pow_add, show q - j + (j - 1) = q - 1 by omega]
    have hsplit_d : δ ^ j = δ * δ ^ (j - 1) := by
      rw [← pow_succ', show j - 1 + 1 = j by omega]
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hqj_pos : (0 : ℝ) < (q - j).factorial := by exact_mod_cast Nat.factorial_pos (q - j)
    have hratio : δ ^ (j - 1) / (h ^ (j - 1) * (n : ℝ) ^ (j - 1)) ≤ 1 / (q : ℝ) ^ (j - 1) := by
      rw [← mul_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      rwa [mul_pow, mul_comm] at hpow_hn
    have hq_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (j - 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega : 2 ≤ j - 1)
    have hcoef_le : 1 / (((q - j).factorial : ℝ) * (j : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (q - j).factorial := by exact_mod_cast Nat.factorial_pos (q - j)
      have h2 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      nlinarith
    calc h ^ (q - j) / ((q - j).factorial : ℝ) * (δ ^ j / (n : ℝ) ^ (j - 1) / (j : ℝ))
        = (h ^ (q - j) * h ^ (j - 1)) * (1 / (((q - j).factorial : ℝ) * (j : ℝ))) *
            δ * (δ ^ (j - 1) / (h ^ (j - 1) * (n : ℝ) ^ (j - 1))) := by
            rw [hsplit_d]; field_simp [ne_of_gt hqj_pos, ne_of_gt hj_pos, ne_of_gt hnR, ne_of_gt hh_pos]
      _ ≤ (h ^ (q - 1)) * 1 * δ * (1 / (q : ℝ) ^ 2) := by
            rw [← hsplit_h]
            refine mul_le_mul ?_
              (le_trans hratio (one_div_le_one_div_of_le (by positivity) hq_ge))
              (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcoef_le (by positivity)) (le_of_lt hδ_pos)
      _ = (h ^ (q - 1) / (q.factorial : ℝ)) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2) := by
            field_simp [ne_of_gt hqfact_pos, ne_of_gt hqR]
  have hsum_le : ∑ j ∈ Finset.Icc 3 q,
      h ^ (q - j) / ((q - j).factorial : ℝ) * (tracePow (D.diagShiftMat δ) x j / (j : ℝ)) ≤
      (h ^ (q - 1) / (q.factorial : ℝ)) * ((q : ℝ) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2)) := by
    calc _ ≤ ∑ _j ∈ Finset.Icc 3 q,
            (h ^ (q - 1) / (q.factorial : ℝ)) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
      _ = ((Finset.Icc 3 q).card : ℝ) *
            ((h ^ (q - 1) / (q.factorial : ℝ)) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (q : ℝ) * ((h ^ (q - 1) / (q.factorial : ℝ)) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have : (Finset.Icc 3 q).card ≤ q := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
      _ = _ := by ring
  have hstrict : (q : ℝ) * ((q.factorial : ℝ) * δ / (q : ℝ) ^ 2) < 1 := by
    dsimp [δ]
    have hq_ge : (1 : ℝ) < 2 * (q : ℝ) := by
      have hq3R : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      linarith
    have heq : (q : ℝ) * ((q.factorial : ℝ) * (1 / (2 * (q.factorial : ℝ))) / (q : ℝ) ^ 2) =
        1 / (2 * (q : ℝ)) := by field_simp [ne_of_gt hqfact_pos, ne_of_gt hqR]
    rw [heq]; exact (div_lt_one (by positivity)).mpr hq_ge
  have hpos_rhs : 0 < h ^ (q - 1) / (q.factorial : ℝ) := by positivity
  nlinarith [hF, hsum_le, hstrict, hpos_rhs]

/-- **Binary-aware Bridge 3b (`LiteralCH3` from `IsBinaryHalfDiag` Sharp Cubic).** -/
theorem sharp_cubic_binary_implies_literal_CH3
    (hSC : ∀ (n : ℕ) (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsBinaryHalfDiag C → HasMinScore C x a → SharpCubicHolds C x a) :
    LiteralCH3 := by
  intro n hn D hdeg
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let x : Fin n → ℝ := fun _ => (1 : ℝ) / n
  have hsk : SoftKernel D.halfAdjMat x :=
    { x_nonneg := fun _ => by dsimp [x]; positivity
      x_sum := by dsimp [x]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [ne_of_gt hnR]
      C_nonneg := fun i j => by
        dsimp [OrientedDigraph.halfAdjMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        have h1 := D.adjMat_nonneg i j; split_ifs <;> norm_num <;> linarith
      pair_le_one := fun i j => by
        dsimp [OrientedDigraph.halfAdjMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
        by_cases hij : i = j
        · subst hij; simp [D.adjMat_diag i]; norm_num
        · simp [hij, Ne.symm hij, D.adjMat_pair_le_one i j] }
  have hhalf : IsHalfDiag D.halfAdjMat := fun i => by
    dsimp [OrientedDigraph.halfAdjMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    simp [D.adjMat_diag i]
  have hbin : IsBinaryHalfDiag D.halfAdjMat :=
    ⟨hhalf, fun i j hij => by
      dsimp [OrientedDigraph.halfAdjMat, OrientedDigraph.adjMat, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]
      simp only [hij, ↓reduceIte, mul_zero, add_zero]
      split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]⟩
  let d : ℕ := (n + 2) / 3
  have h3d : n ≤ 3 * d := by dsimp [d]; omega
  let a : ℝ := ((d : ℝ) + 1 / 2) / n
  have hmin : HasMinScore D.halfAdjMat x a := fun v => by
    dsimp [rowScore, x, OrientedDigraph.halfAdjMat, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, a]
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [D.adjMat_row_sum v, show ∑ j : Fin n, (1 / 2 : ℝ) * (if v = j then (1 : ℝ) else 0) = 1 / 2 by simp,
        show ((d : ℝ) + 1 / 2) / n = ((d : ℝ) + 1 / 2) * (1 / n) from div_eq_mul_one_div _ _, ← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity : (0 : ℝ) ≤ 1 / n)
    have : d ≤ D.outDeg v := by have := hdeg v; dsimp [d]; omega
    have hcast : (d : ℝ) ≤ D.outDeg v := by exact_mod_cast this
    linarith
  have hsc := hSC n D.halfAdjMat x a hsk hbin hmin
  unfold SharpCubicHolds at hsc
  rw [tracePow_uniform_eq, D.trace_halfAdjMat_cube] at hsc
  have h3a_ge : (3 : ℝ) / (2 * n) ≤ 3 * a - 1 := by
    dsimp [a]; have h3dR : (n : ℝ) ≤ 3 * d := by exact_mod_cast h3d
    rw [show 3 * (((d : ℝ) + 1 / 2) / n) - 1 = (3 * d - n + 3 / 2) / n by field_simp [ne_of_gt hnR]; ring,
        div_le_div_iff₀ (by positivity) hnR]
    nlinarith
  have hsq_ge : (9 : ℝ) / (4 * n ^ 2) ≤ (max 0 (3 * a - 1)) ^ 2 := by
    have := mul_self_le_mul_self (show (0 : ℝ) ≤ 3 / (2 * n) by positivity)
      (le_trans h3a_ge (le_max_right 0 (3 * a - 1)))
    calc (9 : ℝ) / (4 * n ^ 2) = (3 / (2 * n)) * (3 / (2 * n)) := by field_simp [ne_of_gt hnR]; ring
      _ ≤ _ := this
      _ = (max 0 (3 * a - 1)) ^ 2 := (sq _).symm
  have hcube_pos : 0 < (D.adjMat ^ 3).trace := by
    have hlin : 2 * ((D.adjMat ^ 3).trace / n ^ 3) + 1 / (4 * n ^ 2) =
        2 * (((D.adjMat ^ 3).trace + n / 8) / n ^ 3) := by field_simp [ne_of_gt hnR]; ring
    have heq9 : (9 : ℝ) / (4 * n ^ 2) - 1 / (4 * n ^ 2) = 2 / n ^ 2 := by field_simp [ne_of_gt hnR]; ring
    have hgt : 0 < 2 * ((D.adjMat ^ 3).trace / n ^ 3) := by
      linarith [hsc, hsq_ge, hlin, heq9, show (0 : ℝ) < 2 / n ^ 2 by positivity]
    by_contra hle; push Not at hle
    linarith [mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0 : ℝ) ≤ 2)
      (div_nonpos_of_nonpos_of_nonneg hle (by positivity : (0 : ℝ) ≤ n ^ 3))]
  exact D.trace_cube_pos_implies_triangle hcube_pos

/-- **Binary-aware `least_ce_strict_pos_and_row_equalized`:**
    Deleting zero-weight vertices preserves `IsBinaryHalfDiag`, and row-scaling yields an
    `IsRowScaledBinaryHalfDiag` equalized counterexample of the exact same least order `n`. -/
theorem least_ce_strict_pos_and_row_equalized_binary {n : ℕ} (hn : 0 < n)
    {C : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} {a : ℝ}
    (hSK : SoftKernel C x) (hBin : IsBinaryHalfDiag C) (hMin : HasMinScore C x a)
    (hlo : 1 / 3 < a) (hhi : a < 1 / 2) (hFail : ¬SharpCubicHolds C x a)
    (hLeast : ∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
      SoftKernel C' x' → IsBinaryHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') :
    (∀ i : Fin n, 0 < x i) ∧
    (∑ i : Fin n, x i ^ 3 < 4 * (3 * a - 1) ^ 2) ∧
    (∀ i : Fin n, x i < 2 * a) ∧
    (∃ C' : Matrix (Fin n) (Fin n) ℝ,
      SoftKernel C' x ∧ IsRowScaledBinaryHalfDiag C' ∧ RowEqualized C' x a ∧
      (∀ i j : Fin n, C' i j ≤ C i j) ∧
      tracePow C' x 3 ≤ tracePow C x 3 ∧
      ¬SharpCubicHolds C' x a) := by
  have hHalf : IsHalfDiag C := hBin.1
  have hlt_SC : 2 * tracePow C x 3 < (3 * a - 1) ^ 2 := by
    unfold SharpCubicHolds at hFail
    rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hFail; linarith
  have hxpos : ∀ i : Fin n, 0 < x i := fun i0 => by
    by_contra hle
    have hx0 : x i0 = 0 := le_antisymm (le_of_not_gt hle) (hSK.x_nonneg i0)
    have hcard : Fintype.card {i : Fin n // i ≠ i0} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let e : Fin (n - 1) ≃ {i : Fin n // i ≠ i0} := (Fintype.equivFinOfCardEq hcard).symm
    let C' : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := Matrix.of fun u v => C (e u).1 (e v).1
    let x' : Fin (n - 1) → ℝ := fun u => x (e u).1
    have hsum_drop : ∀ (f : Fin n → ℝ), f i0 = 0 → ∑ u : Fin (n - 1), f (e u).1 = ∑ i : Fin n, f i :=
      fun f hf0 => by
        rw [Equiv.sum_comp e (fun p : {i : Fin n // i ≠ i0} => f p.1)]
        rw [← Finset.sum_subtype (Finset.univ.erase i0) (fun i => by simp) f]
        have := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0)).symm
        rw [this, hf0, zero_add]
    have hSK' : SoftKernel C' x' :=
      { x_nonneg := fun u => hSK.x_nonneg (e u).1
        x_sum := by rw [hsum_drop x hx0]; exact hSK.x_sum
        C_nonneg := fun u v => hSK.C_nonneg (e u).1 (e v).1
        pair_le_one := fun u v => hSK.pair_le_one (e u).1 (e v).1 }
    have hBin' : IsBinaryHalfDiag C' :=
      ⟨fun u => hHalf (e u).1,
       fun u v huv => hBin.2 (e u).1 (e v).1 fun heq => huv (e.injective (Subtype.ext heq))⟩
    have hMin' : HasMinScore C' x' a := fun u => by
      dsimp [rowScore, C', x']
      rw [hsum_drop (fun i => C (e u).1 i * x i) (by simp [hx0])]; exact hMin (e u).1
    have hT3' : tracePow C' x' 3 = tracePow C x 3 := by
      rw [tracePow_three_triple, tracePow_three_triple]
      have hdrop3 : ∀ (F : Fin n → Fin n → Fin n → ℝ),
          (∀ v w, F i0 v w = 0) → (∀ u w, F u i0 w = 0) → (∀ u v, F u v i0 = 0) →
          ∑ u : Fin (n - 1), ∑ v : Fin (n - 1), ∑ w : Fin (n - 1), F (e u).1 (e v).1 (e w).1 =
          ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n, F u v w := fun F h1 h2 h3 => by
        have hw : ∀ u v, ∑ w : Fin (n - 1), F u v (e w).1 = ∑ w : Fin n, F u v w :=
          fun u v => hsum_drop (fun w => F u v w) (h3 u v)
        simp_rw [hw]
        have hv : ∀ u, ∑ v : Fin (n - 1), ∑ w : Fin n, F u (e v).1 w = ∑ v : Fin n, ∑ w : Fin n, F u v w :=
          fun u => hsum_drop (fun v => ∑ w, F u v w) (Finset.sum_eq_zero fun w _ => h2 u w)
        simp_rw [hv]
        exact hsum_drop (fun u => ∑ v, ∑ w, F u v w)
          (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun w _ => h1 v w)
      exact hdrop3 (fun u v w => x u * x v * x w * C u v * C v w * C w u)
        (fun _ _ => by simp [hx0]) (fun _ _ => by simp [hx0]) (fun _ _ => by simp [hx0])
    have hSC' := hLeast (n - 1) (by omega) C' x' a hSK' hBin' hMin'
    unfold SharpCubicHolds at hSC'
    rw [hT3', max_eq_right (by linarith : 0 ≤ 3 * a - 1)] at hSC'
    linarith [hlt_SC, hSC']
  have hdiag_lb : (1 / 4) * ∑ i : Fin n, x i ^ 3 ≤ 2 * tracePow C x 3 := by
    rw [tracePow_three_triple]
    have hpt : ∀ i : Fin n, (1 / 8) * x i ^ 3 ≤
        ∑ j : Fin n, ∑ k : Fin n, x i * x j * x k * C i j * C j k * C k i := fun i => by
      have h1 := Finset.single_le_sum (f := fun k => x i * x i * x k * C i i * C i k * C k i)
        (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hSK.x_nonneg i) (hSK.x_nonneg i)) (hSK.x_nonneg k)) (hSK.C_nonneg i i))
          (hSK.C_nonneg i k)) (hSK.C_nonneg k i)) (Finset.mem_univ i)
      have h2 := Finset.single_le_sum (f := fun j => ∑ k, x i * x j * x k * C i j * C j k * C k i)
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (hSK.x_nonneg i) (hSK.x_nonneg j)) (hSK.x_nonneg k)) (hSK.C_nonneg i j))
          (hSK.C_nonneg j k)) (hSK.C_nonneg k i)) (Finset.mem_univ i)
      have hdiag : x i * x i * x i * C i i * C i i * C i i = (1 / 8) * x i ^ 3 := by rw [hHalf i]; ring
      linarith [h1, h2, hdiag]
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    rw [← Finset.mul_sum] at hs; linarith
  have hcube_lt : ∑ i : Fin n, x i ^ 3 < 4 * (3 * a - 1) ^ 2 := by linarith [hdiag_lb, hlt_SC]
  have hx_lt_2a : ∀ i : Fin n, x i < 2 * a := fun i => by
    have hsingle : x i ^ 3 ≤ ∑ j : Fin n, x j ^ 3 :=
      Finset.single_le_sum (fun j _ => pow_nonneg (hSK.x_nonneg j) 3) (Finset.mem_univ i)
    have hpoly : 4 * (3 * a - 1) ^ 2 < (2 * a) ^ 3 := by
      have : (2 * a) ^ 3 - 4 * (3 * a - 1) ^ 2 = 4 * (2 * a - 1) * (a ^ 2 - 4 * a + 1) := by ring
      have hq : a ^ 2 - 4 * a + 1 < 0 := by nlinarith [hlo, hhi]
      nlinarith
    have hxi3 : x i ^ 3 < (2 * a) ^ 3 := by linarith
    by_contra hge; push Not at hge
    linarith [pow_le_pow_left₀ (by linarith) hge 3]
  let s (i : Fin n) : ℝ := (a - x i / 2) / (rowScore C x i - x i / 2)
  have hs_pos : ∀ i : Fin n, 0 < s i := fun i =>
    div_pos (by linarith [hx_lt_2a i]) (by linarith [hMin i, hx_lt_2a i])
  have hs_le1 : ∀ i : Fin n, s i ≤ 1 := fun i =>
    (div_le_one (by linarith [hMin i, hx_lt_2a i])).mpr (by linarith [hMin i])
  let C' : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if i = j then 1 / 2 else s i * C i j
  have hC'_le : ∀ i j : Fin n, C' i j ≤ C i j := fun i j => by
    dsimp [C']; split_ifs with heq
    · subst heq; rw [hHalf i]
    · exact mul_le_of_le_one_left (hSK.C_nonneg i j) (hs_le1 i)
  have hC'_nn : ∀ i j : Fin n, 0 ≤ C' i j := fun i j => by
    dsimp [C']; split_ifs
    · norm_num
    · exact mul_nonneg (le_of_lt (hs_pos i)) (hSK.C_nonneg i j)
  have hC'_sk : SoftKernel C' x :=
    { x_nonneg := hSK.x_nonneg
      x_sum := hSK.x_sum
      C_nonneg := hC'_nn
      pair_le_one := fun i j => by linarith [hC'_le i j, hC'_le j i, hSK.pair_le_one i j] }
  have hC'_half : IsHalfDiag C' := fun i => by simp [C']
  have hC'_rsb : IsRowScaledBinaryHalfDiag C' :=
    ⟨hC'_half, s, C, fun i => ⟨hs_pos i, hs_le1 i⟩, hBin.2, fun i j hij => by simp [C', hij]⟩
  have hC'_eq : RowEqualized C' x a := fun i => by
    unfold rowScore
    have h1 := (Finset.add_sum_erase Finset.univ (fun j => C' i j * x j) (Finset.mem_univ i)).symm
    have h2 := (Finset.add_sum_erase Finset.univ (fun j => C i j * x j) (Finset.mem_univ i)).symm
    have hoff : ∑ j ∈ Finset.univ.erase i, C' i j * x j =
        s i * ∑ j ∈ Finset.univ.erase i, C i j * x j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
      have hne : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      simp [C', hne, mul_assoc]
    have hrem : ∑ j ∈ Finset.univ.erase i, C i j * x j = rowScore C x i - x i / 2 := by
      have hd : C i i * x i = x i / 2 := by rw [hHalf i]; ring
      change rowScore C x i = C i i * x i + _ at h2; linarith
    have hden_ne : rowScore C x i - x i / 2 ≠ 0 := ne_of_gt (by linarith [hMin i, hx_lt_2a i])
    rw [h1, hC'_half i, hoff, hrem]; dsimp [s]; rw [div_mul_cancel₀ _ hden_ne]; ring
  have hT3_le : tracePow C' x 3 ≤ tracePow C x 3 := by
    rw [tracePow_three_triple, tracePow_three_triple]
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun w _ => ?_
    have hxw : 0 ≤ x u * x v * x w :=
      mul_nonneg (mul_nonneg (hSK.x_nonneg u) (hSK.x_nonneg v)) (hSK.x_nonneg w)
    have hprod : C' u v * C' v w * C' w u ≤ C u v * C v w * C w u :=
      mul_le_mul (mul_le_mul (hC'_le u v) (hC'_le v w) (hC'_nn v w) (hSK.C_nonneg u v))
        (hC'_le w u) (hC'_nn w u) (mul_nonneg (hSK.C_nonneg u v) (hSK.C_nonneg v w))
    calc x u * x v * x w * C' u v * C' v w * C' w u
        = x u * x v * x w * (C' u v * C' v w * C' w u) := by ring
      _ ≤ x u * x v * x w * (C u v * C v w * C w u) := mul_le_mul_of_nonneg_left hprod hxw
      _ = _ := by ring
  have hFail' : ¬SharpCubicHolds C' x a := by
    unfold SharpCubicHolds; rw [max_eq_right (by linarith : 0 ≤ 3 * a - 1)]; linarith [hlt_SC, hT3_le]
  exact ⟨hxpos, hcube_lt, hx_lt_2a, C', hC'_sk, hC'_rsb, hC'_eq, hC'_le, hT3_le, hFail'⟩

/-- **Row-Scaled Binary Equalized Sharp Cubic Wall Bridge (`§6` Goal 1 Repair):**
    Preserves ALL `§5.4` wall hypotheses intact while additionally exporting
    **`IsRowScaledBinaryHalfDiag C`**, excluding fractional counterexamples `D13`/`D16`! -/
theorem sharp_cubic_rowScaledBinary_s54_implies_literal_CH3
    (hres : ∀ (n : ℕ), 0 < n → ∀ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x → IsRowScaledBinaryHalfDiag C → RowEqualized C x a →
      (∀ i : Fin n, 0 < x i) → (∀ i : Fin n, x i < 2 * a) →
      (∀ i : Fin n, gapDeg C x i ≤ (1 + meanGap C x) / 2) →
      1 / 3 < a → a < (9 - Real.sqrt 33) / 8 →
      (∀ (m : ℕ), m < n → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
        SoftKernel C' x' → IsBinaryHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a') →
      (∃ i : Fin n, 1 / 4 < gapDeg C x i) →
      (∃ u v w : Fin n, 0 < x u * x v * x w * gapMat C u v * gapMat C v w * gapMat C w u ∧
        1 < gapDeg C x u + gapDeg C x v + gapDeg C x w +
          max (commonGapMat (gapMat C) x u v)
            (max (commonGapMat (gapMat C) x v w) (commonGapMat (gapMat C) x w u))) →
      ¬(Matrix.diagonal (fun i => Real.sqrt (x i)) * gapMat C *
        Matrix.diagonal (fun i => Real.sqrt (x i))).PosSemidef →
      0 < gapTriple C x →
      3 * gapVar C x < gapTriple C x →
      (¬∀ i j : Fin n, C i j = C j i) →
      thm21Bound C x < 0 →
      thm24Bound C x < 0 →
      ¬DenseCoreUnifiedNonneg C x →
      SharpCubicHolds C x a) :
    LiteralCH3 := by
  classical
  refine sharp_cubic_binary_implies_literal_CH3 ?_
  by_contra hnotall
  have hex : ∃ n : ℕ, ∃ (C : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (a : ℝ),
      SoftKernel C x ∧ IsBinaryHalfDiag C ∧ HasMinScore C x a ∧ ¬SharpCubicHolds C x a := by
    push Not at hnotall; exact hnotall
  let n0 : ℕ := Nat.find hex
  obtain ⟨C0, x0, a0, hSK0, hBin0, hMin0, hFail0⟩ := Nat.find_spec hex
  have hn0_pos : 0 < n0 := by
    by_contra hle; have hz : n0 = 0 := by omega
    have hsum := hSK0.x_sum
    have hzero : ∑ i : Fin n0, x0 i = 0 := Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
    rw [hzero] at hsum; norm_num at hsum
  have hlo0 : 1 / 3 < a0 := by
    by_contra hle; push Not at hle; apply hFail0
    unfold SharpCubicHolds
    rw [max_eq_left (by linarith : 3 * a0 - 1 ≤ 0), zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by norm_num) (tracePow_nonneg hSK0 3)
  have hhi0 : a0 < (9 - Real.sqrt 33) / 8 := by
    by_contra hle; push Not at hle; exact hFail0 (frontier_mean_gap_threshold hSK0 hMin0 hle)
  have hLeast0 : ∀ (m : ℕ), m < n0 → ∀ (C' : Matrix (Fin m) (Fin m) ℝ) (x' : Fin m → ℝ) (a' : ℝ),
      SoftKernel C' x' → IsBinaryHalfDiag C' → HasMinScore C' x' a' → SharpCubicHolds C' x' a' := by
    intro m hm C' x' a' hSK' hBin' hMin'
    by_contra hfail'; exact Nat.find_min hex hm ⟨C', x', a', hSK', hBin', hMin', hfail'⟩
  have hs5 : (5 : ℝ) < Real.sqrt 33 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi_half : a0 < 1 / 2 := by linarith
  obtain ⟨hxpos, _, hx_max, C', hSK', hRSB', heq', _, _, hFail'⟩ :=
    least_ce_strict_pos_and_row_equalized_binary hn0_pos hSK0 hBin0 hMin0 hlo0 hhi_half hFail0 hLeast0
  have hHalf' : IsHalfDiag C' := hRSB'.1
  have hlt_SC' : 2 * tracePow C' x0 3 - (3 * a0 - 1) ^ 2 < 0 := by
    unfold SharpCubicHolds at hFail'
    rw [max_eq_right (by linarith : 0 ≤ 3 * a0 - 1)] at hFail'; linarith
  have hGapCap := feasible_gap_deg_le_half_one_add_meanGap hSK' heq'
  have hNotQ : ∃ i : Fin n0, 1 / 4 < gapDeg C' x0 i := by
    by_contra hle; push Not at hle; exact hFail' (frontier_max_gap_quarter hn0_pos hSK' heq' hle)
  have hHeavyTri : ∃ u v w : Fin n0, 0 < x0 u * x0 v * x0 w * gapMat C' u v * gapMat C' v w * gapMat C' w u ∧
      1 < gapDeg C' x0 u + gapDeg C' x0 v + gapDeg C' x0 w +
        max (commonGapMat (gapMat C') x0 u v)
          (max (commonGapMat (gapMat C') x0 v w) (commonGapMat (gapMat C') x0 w u)) := by
    by_contra hle; push Not at hle
    exact hFail' (irregular_triangle_degree_sharp_cubic hSK' heq' hle)
  have hNotP : ¬(Matrix.diagonal (fun i => Real.sqrt (x0 i)) * gapMat C' *
      Matrix.diagonal (fun i => Real.sqrt (x0 i))).PosSemidef := fun hpsd =>
    hFail' (frontier_psd_gap hSK' heq' hlo0 (le_of_lt hhi_half) hpsd)
  have hZnn : 0 ≤ gapTriple C' x0 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (hSK'.x_nonneg i) (hSK'.x_nonneg j)) (hSK'.x_nonneg k)) (gapMat_nonneg hSK' i j))
      (gapMat_nonneg hSK' j k)) (gapMat_nonneg hSK' k i)
  have hPosZ : 0 < gapTriple C' x0 := by
    by_contra hle; push Not at hle
    exact hFail' (sharp_cubic_of_gap_triple_zero hSK' heq' (le_antisymm hle hZnn))
  have hLowVar : 3 * gapVar C' x0 < gapTriple C' x0 := by
    by_contra hle; push Not at hle; exact hFail' (sharp_cubic_of_high_gap_var hSK' heq' hle)
  have hNotSym : ¬∀ i j : Fin n0, C' i j = C' j i := fun hsym =>
    hFail' (sharp_cubic_of_symmetric_le_third hSK' heq' hsym (by
      rw [meanGap_eq_of_rowEq hSK'.x_sum heq']; linarith))
  have h21 : thm21Bound C' x0 < 0 := lt_of_le_of_lt (link_local_triangle_packing_bound hSK' heq') hlt_SC'
  have h24 : thm24Bound C' x0 < 0 := lt_of_le_of_lt (pure_algebraic_six_cycle_packing_lower_bound hSK' heq') hlt_SC'
  have hDCNeg : ¬DenseCoreUnifiedNonneg C' x0 := by
    rintro ⟨k, S, α, τ, hdisj, hα_nn, hα_cap, hτ_nn, hτ_cyc, hτ_sym, hφ_le, hnn⟩
    have hbd := dense_core_sos_unified_bound hSK' hHalf' heq' S hdisj α hα_nn hα_cap τ hτ_nn hτ_cyc hτ_sym hφ_le
    linarith [hbd, hnn, hlt_SC']
  exact hFail' (hres n0 hn0_pos C' x0 a0 hSK' hRSB' heq' hxpos hx_max hGapCap hlo0 hhi0 hLeast0
    hNotQ hHeavyTri hNotP hPosZ hLowVar hNotSym h21 h24 hDCNeg)


end DATG.Capstone

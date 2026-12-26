import LeanCH.DATG.FundamentalCatCyclicLayerAndPathMass
import LeanCH.DATG.TripleCoverRigidityAndCalibratedDiag

/-! # Finite minimum boundaries, circular rows and directed transport

The game is played on nonempty graphs. All densities of finite kernels in
the symmetry theorems use uniform measure. Prices in the game are arbitrary.
-/

open Finset

namespace DATG.Capstone

section Game

variable {n : ℕ}

/-- Public form of the compactness argument for `pathGameValue` in
`FundamentalCatCyclicLayerAndPathMass`, for comparison at arbitrary levels. -/
theorem binaryGame_attains (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) :
    (∃ w, PathProbability w ∧ ∀ i, pathGameValue q D hn ≤ binaryRowScore q D w i) ∧
    (∀ w, PathProbability w → ∃ i, binaryRowScore q D w i ≤ pathGameValue q D hn) := by
  let r : Fin n := ⟨0, hn⟩
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨r, mem_univ _⟩
  let m (p : Fin n → ℝ) := univ.inf' ne (binaryRowScore q D p)
  let S : Set (Fin n → ℝ) := {p | PathProbability p}
  have sn : S.Nonempty := by
    refine ⟨fun i => if i = r then 1 else 0, fun i => ?_, ?_⟩
    · by_cases e : i = r <;> simp [e]
    · simp
  have closed : IsClosed S := by
    have eq : S = (⋂ i, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p | ∑ i, p i = 1} := by
      ext p
      simp [S, PathProbability]
    rw [eq]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have compact : IsCompact S := by
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)) closed
    intro p hp
    exact ⟨hp.1, fun i => (single_le_sum (f := p) (fun j _ => hp.1 j)
      (mem_univ i)).trans_eq hp.2⟩
  have cont : Continuous m := by
    apply Continuous.finset_inf'_apply (f := fun i p => binaryRowScore q D p i) ne
    intro i _
    unfold binaryRowScore
    fun_prop
  obtain ⟨p, hp, hmax⟩ := compact.exists_isMaxOn sn cont.continuousOn
  have hi : m p ∈ m '' S := ⟨p, hp, rfl⟩
  have hu : ∀ z ∈ m '' S, z ≤ m p := by
    rintro _ ⟨w, hw, rfl⟩
    exact hmax hw
  have eq : pathGameValue q D hn = m p :=
    le_antisymm (csSup_le ⟨_, hi⟩ hu) (le_csSup ⟨m p, hu⟩ hi)
  rw [eq]
  refine ⟨⟨p, hp, fun i => inf'_le _ (mem_univ i)⟩, ?_⟩
  intro w hw
  obtain ⟨i, _, he⟩ := exists_mem_eq_inf' ne (binaryRowScore q D w)
  exact ⟨i, he.ge.trans (hmax hw)⟩

/-- Uniform input and the diagonal give strict positivity. -/
theorem binaryGame_pos (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) :
    0 < pathGameValue q D hn := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let w : Fin n → ℝ := fun _ => 1 / n
  have hw : PathProbability w := by
    refine ⟨fun _ => (one_div_pos.mpr hn').le, ?_⟩
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨i, hi⟩ := (binaryGame_attains q D hn).2 w hw
  exact lt_of_lt_of_le (add_pos_of_pos_of_nonneg (one_div_pos.mpr hn')
    (mul_nonneg (Nat.cast_nonneg q) (sum_nonneg fun j _ => hw.1 j))) hi

end Game

/-! ## Weighted Moser cuts and the exact excess (Pillar 26, Theorem 1)

We use the finite rooted convention. The root belongs to the cut, which
therefore forces its entire row into the closed expansion. The last ball
also contains that atom, giving the extra diagonal term in the game.
-/

namespace MoserExcess

noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {μ : Fin n → ℝ} {x y : Fin n}

def mass (μ : Fin n → ℝ) (A : Finset (Fin n)) : ℝ := ∑ i ∈ A, μ i

def expansion (D : OrientedDigraph n) (A : Finset (Fin n)) :=
  A ∪ A.biUnion D.outNbrs

def boundary (D : OrientedDigraph n) (A : Finset (Fin n)) :=
  expansion D A \ A

def cost (D : OrientedDigraph n) (μ : Fin n → ℝ) (A : Finset (Fin n)) :=
  mass μ (boundary D A)

def Admissible (D : OrientedDigraph n) (x : Fin n) (A : Finset (Fin n)) : Prop :=
  x ∈ A ∧ Disjoint A (D.inNbrs x)

private lemma cost_eq (D : OrientedDigraph n) (μ : Fin n → ℝ) (A : Finset (Fin n)) :
    cost D μ A = mass μ (expansion D A) - mass μ A :=
  sum_sdiff_eq_sub (f := μ) (show A ⊆ expansion D A from subset_union_left)

/-- Submodularity holds for every nonnegative weighting, including zero atoms. -/
theorem cost_submodular (D : OrientedDigraph n) (hμ : ∀ i, 0 ≤ μ i)
    (A B : Finset (Fin n)) :
    cost D μ (A ∪ B) + cost D μ (A ∩ B) ≤ cost D μ A + cost D μ B := by
  have hU : expansion D (A ∪ B) = expansion D A ∪ expansion D B := by
    simp only [expansion, union_biUnion]
    ac_rfl
  have hI : expansion D (A ∩ B) ⊆ expansion D A ∩ expansion D B := by
    intro z hz
    simp only [expansion, mem_union, mem_biUnion, mem_inter] at hz ⊢
    rcases hz with ⟨ha, hb⟩ | ⟨u, ⟨ha, hb⟩, hu⟩
    · exact ⟨Or.inl ha, Or.inl hb⟩
    · exact ⟨Or.inr ⟨u, ha, hu⟩, Or.inr ⟨u, hb, hu⟩⟩
  simp only [cost_eq, hU, mass]
  have hi := sum_le_sum_of_subset_of_nonneg hI (fun z _ _ => hμ z)
  linarith only [hi, sum_union_inter (s₁ := A) (s₂ := B) (f := μ),
    sum_union_inter (s₁ := expansion D A) (s₂ := expansion D B) (f := μ)]

private lemma minimize (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :
    ∃ A, Admissible D x A ∧ ∀ B, Admissible D x B →
      cost D μ A ≤ cost D μ B ∧ (cost D μ B = cost D μ A → A.card ≤ B.card) := by
  classical
  let F := univ.filter (Admissible D x)
  have hF : F.Nonempty := by
    refine ⟨{x}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self _,
      disjoint_singleton_left.mpr ?_⟩⟩
    simp [OrientedDigraph.inNbrs, D.irrefl]
  obtain ⟨A, ha, hmin⟩ := exists_min_image F (cost D μ) hF
  let G := F.filter fun B => cost D μ B = cost D μ A
  obtain ⟨B, hb, hcard⟩ := exists_min_image G Finset.card
    ⟨A, mem_filter.mpr ⟨ha, rfl⟩⟩
  obtain ⟨hb', he⟩ := mem_filter.mp hb
  refine ⟨B, (mem_filter.mp hb').2, fun C hc => ?_⟩
  have hc' : C ∈ F := mem_filter.mpr ⟨mem_univ _, hc⟩
  exact ⟨he.trans_le (hmin C hc'), fun he' =>
    hcard C (mem_filter.mpr ⟨hc', he'.trans he⟩)⟩

/-- The least rooted minimizer. Cardinality breaks ties even at zero mass. -/
def K (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  (minimize D μ x).choose

def κ (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  cost D μ (K D μ x)

theorem K_admissible (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :
    Admissible D x (K D μ x) := (minimize D μ x).choose_spec.1

theorem κ_min (μ : Fin n → ℝ) {A : Finset (Fin n)} (ha : Admissible D x A) :
    κ D μ x ≤ cost D μ A := ((minimize D μ x).choose_spec.2 A ha).1

theorem K_least (hμ : ∀ i, 0 ≤ μ i) {A : Finset (Fin n)} (ha : Admissible D x A)
    (he : cost D μ A = κ D μ x) : K D μ x ⊆ A := by
  have hk := K_admissible D μ x
  have hu : Admissible D x (K D μ x ∪ A) :=
    ⟨mem_union_left _ hk.1, disjoint_union_left.mpr ⟨hk.2, ha.2⟩⟩
  have hi : Admissible D x (K D μ x ∩ A) :=
    ⟨mem_inter.mpr ⟨hk.1, ha.1⟩, hk.2.mono_left inter_subset_left⟩
  have hsub := cost_submodular D hμ (K D μ x) A
  have he' : cost D μ (K D μ x ∩ A) = κ D μ x := by
    unfold κ at he ⊢
    have h1 := κ_min μ hu
    have h2 := κ_min μ hi
    unfold κ at h1 h2
    linarith only [h1, h2, he, hsub]
  have hc : (K D μ x).card ≤ (K D μ x ∩ A).card :=
    ((minimize D μ x).choose_spec.2 _ hi).2 he'
  have hi' : K D μ x ∩ A = K D μ x := eq_of_subset_of_card_le inter_subset_left hc
  exact inter_eq_left.mp hi'

def marked (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  D.outNbrs x ∩ K D μ x

/-- The row at x of the descent relation. -/
def descents (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  (marked D μ x).filter fun y => x ∉ (K D μ y).biUnion D.outNbrs

theorem strict_descent (hμ : ∀ i, 0 ≤ μ i) (hy : y ∈ descents D μ x) :
    K D μ y ⊂ K D μ x := by
  obtain ⟨hm, hn⟩ := mem_filter.mp hy
  obtain ⟨he, hyx⟩ := mem_inter.mp hm
  have hx := K_admissible D μ x
  have hy' := K_admissible D μ y
  have hu : Admissible D x (K D μ x ∪ K D μ y) := by
    refine ⟨mem_union_left _ hx.1, disjoint_union_left.mpr
      ⟨hx.2, disjoint_left.mpr fun z hz hzx => ?_⟩⟩
    exact hn (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzx).2⟩⟩)
  have hi : Admissible D y (K D μ x ∩ K D μ y) :=
    ⟨mem_inter.mpr ⟨hyx, hy'.1⟩, hy'.2.mono_left inter_subset_right⟩
  have heq : cost D μ (K D μ x ∩ K D μ y) = κ D μ y := by
    have h1 := κ_min μ hu
    have h2 := κ_min μ hi
    unfold κ at h1 h2 ⊢
    linarith only [h1, h2, cost_submodular D hμ (K D μ x) (K D μ y)]
  refine ⟨Subset.trans (K_least hμ hi heq) inter_subset_left, fun h => ?_⟩
  exact disjoint_left.mp hy'.2 (h hx.1) (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2⟩)

theorem strict_mass_descent (hμ : ∀ i, 0 ≤ μ i) (hx : 0 < μ x)
    (hy : y ∈ descents D μ x) : mass μ (K D μ y) < mass μ (K D μ x) := by
  have he := (mem_filter.mp (mem_inter.mp (mem_filter.mp hy).1).1).2
  have hn : x ∉ K D μ y := fun h => disjoint_left.mp (K_admissible D μ y).2 h
    (mem_filter.mpr ⟨mem_univ _, he⟩)
  exact sum_lt_sum_of_subset (strict_descent hμ hy).1 (K_admissible D μ x).1 hn hx
    (fun i _ _ => hμ i)

private def chargeOut (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  marked D μ x \ descents D μ x

private def chargeIn (D : OrientedDigraph n) (μ : Fin n → ℝ) (y : Fin n) :=
  univ.filter fun x => y ∈ chargeOut D μ x

/-- Boundary left over after charging the exposed out-neighbors and reverse marks. -/
def L (D : OrientedDigraph n) (μ : Fin n → ℝ) (y : Fin n) :=
  mass μ (boundary D (K D μ y) \ ((D.outNbrs y \ K D μ y) ∪ chargeIn D μ y))

def degreeMass (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  mass μ (D.outNbrs x)

/-- Remaining capacity after the first row and the later minimum increments. -/
def C (q : ℕ) (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) : ℝ :=
  1 - degreeMass D μ x - ((q : ℝ) - 1) * κ D μ x

theorem L_nonneg (D : OrientedDigraph n) (hμ : ∀ i, 0 ≤ μ i) (y : Fin n) :
    0 ≤ L D μ y := sum_nonneg fun i _ => hμ i

private lemma charge_decomposition (D : OrientedDigraph n) (μ : Fin n → ℝ) (y : Fin n) :
    κ D μ y = degreeMass D μ y - mass μ (descents D μ y) + L D μ y +
      (mass μ (chargeIn D μ y) - mass μ (chargeOut D μ y)) := by
  have hk := K_admissible D μ y
  have hmark (x) (hx : x ∈ chargeIn D μ y) :
      D.adj x y = true ∧ x ∈ (K D μ y).biUnion D.outNbrs := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp (mem_filter.mp hx).2
    exact ⟨(mem_filter.mp (mem_inter.mp hm).1).2,
      Classical.byContradiction fun h => hn (mem_filter.mpr ⟨hm, h⟩)⟩
  have hi : chargeIn D μ y ⊆ boundary D (K D μ y) := by
    intro x hx
    obtain ⟨he, hm⟩ := hmark x hx
    exact mem_sdiff.mpr ⟨mem_union_right _ hm, fun h =>
      disjoint_left.mp hk.2 h (mem_filter.mpr ⟨mem_univ _, he⟩)⟩
  have ho : D.outNbrs y \ K D μ y ⊆ boundary D (K D μ y) := by
    intro x hx
    obtain ⟨he, hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨y, hk.1, he⟩), hn⟩
  have hd : Disjoint (D.outNbrs y \ K D μ y) (chargeIn D μ y) := by
    refine disjoint_left.mpr fun x hx hi' => ?_
    have he := (mem_filter.mp (mem_sdiff.mp hx).1).2
    rw [D.antisymm x y (hmark x hi').1] at he
    cases he
  have hd' : descents D μ y ⊆ marked D μ y := filter_subset _ _
  have hs : D.outNbrs y \ K D μ y = D.outNbrs y \ marked D μ y := by
    ext x
    simp only [marked, mem_sdiff, mem_inter]
    tauto
  have hm : marked D μ y ⊆ D.outNbrs y := inter_subset_left
  unfold κ cost degreeMass L mass
  rw [sum_sdiff_eq_sub (union_subset ho hi), sum_union hd, hs, sum_sdiff_eq_sub hm]
  unfold chargeOut
  rw [sum_sdiff_eq_sub hd']
  ring

private lemma charge_swap (D : OrientedDigraph n) (μ : Fin n → ℝ) :
    ∑ y, μ y * mass μ (chargeIn D μ y) = ∑ x, μ x * mass μ (chargeOut D μ x) := by
  calc
    _ = ∑ y, ∑ x, if y ∈ chargeOut D μ x then μ x * μ y else 0 := by
      simp only [mass, chargeIn, sum_filter, mul_sum, mul_ite, mul_zero, mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, show univ.filter (fun y => y ∈ chargeOut D μ x) = chargeOut D μ x
        from by ext; simp]
      exact (mul_sum _ _ _).symm

/-- Weighted edge density of the binary support. -/
def edgeDensity (D : OrientedDigraph n) (μ : Fin n → ℝ) :=
  ∑ x, μ x * degreeMass D μ x

/-- Product mass of the descent relation. -/
def descentMass (D : OrientedDigraph n) (μ : Fin n → ℝ) :=
  ∑ x, μ x * mass μ (descents D μ x)

theorem integrated_minimum (D : OrientedDigraph n) (μ : Fin n → ℝ) :
    ∑ x, μ x * κ D μ x =
      edgeDensity D μ - descentMass D μ + ∑ x, μ x * L D μ x := by
  simp only [charge_decomposition, mul_add, mul_sub, sum_add_distrib,
    sum_sub_distrib, charge_swap, sub_self, add_zero, edgeDensity, descentMass]

/-- The exact excess identity for the ordinary (open-row) density. -/
theorem exact_excess (q : ℕ) (D : OrientedDigraph n) (hp : PathProbability μ) :
    (q : ℝ) * edgeDensity D μ - 1 =
      ((q : ℝ) - 1) * (descentMass D μ - ∑ x, μ x * L D μ x) -
        ∑ x, μ x * C q D μ x := by
  have hC : ∑ x, μ x * C q D μ x =
      1 - edgeDensity D μ - ((q : ℝ) - 1) * ∑ x, μ x * κ D μ x := by
    simp only [C, mul_sub, mul_one, sum_sub_distrib, hp.2, edgeDensity]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [hC, integrated_minimum]
  ring

private lemma ball_walk (D : OrientedDigraph n) (x : Fin n) (k : ℕ) :
    x ∈ intertwinerBall D x k ∧
    ∀ z ∈ intertwinerBall D x k, ∃ t ≤ k, D.hasWalk t x z := by
  induction k with
  | zero =>
    simp only [intertwinerBall, mem_singleton]
    exact ⟨trivial, fun z hz => ⟨0, le_rfl, hz.symm⟩⟩
  | succ k ih =>
    rw [intertwinerBall]
    refine ⟨mem_union_left _ ih.1, fun z hz => ?_⟩
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨t, ht, hw⟩ := ih.2 z hz
      exact ⟨t, Nat.le_succ_of_le ht, hw⟩
    · obtain ⟨u, hu, he⟩ := mem_biUnion.mp hz
      obtain ⟨t, ht, hw⟩ := ih.2 u hu
      exact ⟨t+1, Nat.succ_le_succ ht, binaryWalkAppend hw
        (show D.hasWalk 1 u z from ⟨z, (mem_filter.mp he).2, rfl⟩)⟩

private lemma ball_growth (hf : ¬ D.hasDirectedCycleLe q) (μ : Fin n → ℝ)
    (x : Fin n) (j : ℕ) (hj : j+1 ≤ q) :
    μ x + degreeMass D μ x + (j : ℝ) * κ D μ x ≤
      mass μ (intertwinerBall D x (j+1)) := by
  induction j with
  | zero =>
    have hd : x ∉ D.outNbrs x := by simp [OrientedDigraph.outNbrs, D.irrefl]
    simp [intertwinerBall, mass, degreeMass, sum_insert hd]
  | succ j ih =>
    obtain ⟨hx, hw⟩ := ball_walk D x (j+1)
    have ha : Admissible D x (intertwinerBall D x (j+1)) := by
      refine ⟨hx, disjoint_left.mpr fun z hz he => ?_⟩
      obtain ⟨t, ht, hw'⟩ := hw z hz
      exact hf ⟨t+1, Nat.succ_pos _, by omega, x, binaryWalkAppend hw'
        (show D.hasWalk 1 z x from ⟨x, (mem_filter.mp he).2, rfl⟩)⟩
    have hmin := κ_min μ ha
    rw [cost_eq] at hmin
    rw [intertwinerBall, Nat.cast_succ]
    unfold expansion at hmin
    linarith only [ih (by omega), hmin]

/-- For finite graphs the slack C contains at least the root atom. -/
theorem atom_le_C (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hp : PathProbability μ) (x : Fin n) : μ x ≤ C q D μ x := by
  have hb := ball_growth hf μ x (q-1) (by omega)
  have hu : mass μ (intertwinerBall D x (q-1+1)) ≤ 1 :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp.1 i)).trans_eq hp.2
  rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at hb
  unfold C
  linarith only [hb, hu]

theorem C_nonneg (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hp : PathProbability μ) (x : Fin n) : 0 ≤ C q D μ x :=
  (hp.1 x).trans (atom_le_C hq hf hp x)

/-- Slack after reserving the root, as required by the game's identity matrix. -/
def gameSlack (q : ℕ) (D : OrientedDigraph n) (μ : Fin n → ℝ) (x : Fin n) :=
  C q D μ x - μ x

theorem gameSlack_nonneg (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hp : PathProbability μ) (x : Fin n) : 0 ≤ gameSlack q D μ x :=
  sub_nonneg.mpr (atom_le_C hq hf hp x)

/-- Exact excess for the finite binary game, with the diagonal included. -/
theorem game_excess (q : ℕ) (D : OrientedDigraph n) (hp : PathProbability μ) :
    (∑ x, μ x * binaryRowScore q D μ x) - 1 =
      ((q : ℝ) - 1) * (descentMass D μ - ∑ x, μ x * L D μ x) -
        ∑ x, μ x * gameSlack q D μ x := by
  have hs : ∑ x, μ x * binaryRowScore q D μ x =
      (∑ x, μ x * μ x) + (q : ℝ) * edgeDensity D μ := by
    simp only [binaryRowScore, mul_add, sum_add_distrib, edgeDensity, degreeMass, mass]
    congr 1
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  rw [hs]
  simp only [gameSlack, mul_sub, sum_sub_distrib]
  linarith only [exact_excess q D hp]

private lemma charge_bound (hq : 2 ≤ q) {a b c : ℝ}
    (hb : a ≤ b + 1 / ((q : ℝ) - 1) * c) :
    ((q : ℝ) - 1) * (a - b) - c ≤ 0 := by
  have hq' : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [one_div, inv_mul_eq_div] at hb
  have h := (le_div_iff₀ hq').mp (show a - b ≤ c / ((q : ℝ) - 1) by linarith)
  linarith only [h]

theorem edge_bound_of_balance (hq : 2 ≤ q) (hp : PathProbability μ)
    (hb : descentMass D μ ≤ (∑ x, μ x * L D μ x) +
      1 / ((q : ℝ) - 1) * ∑ x, μ x * C q D μ x) :
    (q : ℝ) * edgeDensity D μ ≤ 1 := by
  exact sub_nonpos.mp ((exact_excess q D hp).trans_le (charge_bound hq hb))

theorem row_bound_of_balance (hq : 2 ≤ q) (hp : PathProbability μ)
    (hb : descentMass D μ ≤ (∑ x, μ x * L D μ x) +
      1 / ((q : ℝ) - 1) * ∑ x, μ x * gameSlack q D μ x) :
    ∃ i, binaryRowScore q D μ i ≤ 1 := by
  obtain ⟨i, hi⟩ := binary_average_witness hp.1 hp.2 (binaryRowScore q D μ)
  exact ⟨i, hi.trans (sub_nonpos.mp ((game_excess q D hp).trans_le (charge_bound hq hb)))⟩

/-- A single maximizing law suffices for the diagonal-corrected test. -/
theorem weightedCH_of_optimal_balance (hn : 0 < n) (hq : 2 ≤ q) (hp : PathProbability μ)
    (hopt : ∀ i, pathGameValue q D hn ≤ binaryRowScore q D μ i)
    (hb : descentMass D μ ≤ (∑ x, μ x * L D μ x) +
      1 / ((q : ℝ) - 1) * ∑ x, μ x * gameSlack q D μ x) :
    WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 := by
  obtain ⟨i, hi⟩ := row_bound_of_balance hq hp hb
  have h := (hopt i).trans hi
  exact ⟨(pathGameValue_le_one_iff hn).mp h, h⟩

/-- Balance of descents against both losses for the probability laws of the game. -/
theorem weightedCH_of_balance (hn : 0 < n) (hq : 2 ≤ q)
    (hb : ∀ μ, PathProbability μ → descentMass D μ ≤ (∑ x, μ x * L D μ x) +
      1 / ((q : ℝ) - 1) * ∑ x, μ x * gameSlack q D μ x) :
    WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 := by
  suffices h : WeightedBinaryCH q D from ⟨h, (pathGameValue_le_one_iff hn).mpr h⟩
  intro w hw
  let W := ∑ j, w j
  rcases (show 0 ≤ W from sum_nonneg fun j _ => hw j).eq_or_lt with hW | hW
  · have hz (i) : w i = 0 := le_antisymm
      ((single_le_sum (fun j _ => hw j) (mem_univ i)).trans_eq hW.symm) (hw i)
    exact ⟨⟨0, hn⟩, by simp [hz]⟩
  have hp : PathProbability (fun i => w i / W) :=
    ⟨fun i => div_nonneg (hw i) hW.le, by rw [← sum_div]; exact div_self hW.ne'⟩
  obtain ⟨i, hi⟩ := row_bound_of_balance hq hp (hb _ hp)
  simp only [binaryRowScore, ← sum_div, ← mul_div_assoc, ← add_div] at hi
  exact ⟨i, (div_le_one hW).mp hi⟩


/-- The open-row balance on one arbitrary law cannot account for the
finite diagonal. In fact every point mass passes it on every graph. -/
theorem point_balance (D : OrientedDigraph n) (hq : 2 ≤ q) (r : Fin n) :
    let p : Fin n → ℝ := fun i => if i = r then 1 else 0
    PathProbability p ∧ descentMass D p ≤ (∑ x, p x * L D p x) +
      1 / ((q : ℝ) - 1) * ∑ x, p x * C q D p x := by
  let p : Fin n → ℝ := fun i => if i = r then 1 else 0
  have hp : PathProbability p := by
    refine ⟨fun i => ?_, by simp [p]⟩
    unfold p
    split <;> norm_num
  have hd : edgeDensity D p = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases e : i = r
    · subst i
      simp [degreeMass, mass, p, OrientedDigraph.outNbrs, D.irrefl]
    · simp [p, e]
  have h := exact_excess q D hp
  rw [hd, mul_zero] at h
  have pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  refine ⟨hp, ?_⟩
  change descentMass D p ≤ (∑ x, p x * L D p x) +
    1 / ((q : ℝ) - 1) * ∑ x, p x * C q D p x
  rw [one_div, inv_mul_eq_div]
  have aux : descentMass D p - (∑ x, p x * L D p x) ≤
      (∑ x, p x * C q D p x) / ((q : ℝ) - 1) := by
    apply (le_div_iff₀ pos).mpr
    linarith only [h]
  linarith only [aux]

/-- The original open-row inequality, tested only at uniform measure. -/
def UniformBalance (q : ℕ) (D : OrientedDigraph n) : Prop :=
  let p := fun _ : Fin n => (1 : ℝ) / n
  descentMass D p ≤ (∑ x, p x * L D p x) +
    1 / ((q : ℝ) - 1) * ∑ x, p x * C q D p x

private lemma uniform_witness (hn : 0 < n) (hq : 2 ≤ q) (hb : UniformBalance q D) :
    ∃ i, q * D.outDeg i ≤ n := by
  let p := fun _ : Fin n => (1 : ℝ) / n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : PathProbability p := by
    refine ⟨fun _ => (one_div_pos.mpr hn').le, ?_⟩
    simp only [p, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  obtain ⟨i, hi⟩ := binary_average_witness hp.1 hp.2 (degreeMass D p)
  have ht := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg q : 0 ≤ (q : ℝ))).trans
    (edge_bound_of_balance hq hp (D := D) hb)
  change (q : ℝ) * (∑ _ ∈ D.outNbrs i, (1 : ℝ) / n) ≤ 1 at ht
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc, mul_one] at ht
  exact ⟨i, by unfold OrientedDigraph.outDeg; exact_mod_cast (div_le_one hn').mp ht⟩

/-- The unmodified balance with C also suffices for the full game when tested
on uniform tight interval substitutions. The scale n+1 makes the integral
price gap strict even after rounding the sizes of all n fibers. -/
theorem weightedCH_of_lifted_balance (hn : 0 < n) (hq : 2 ≤ q)
    (hf : ¬ D.hasDirectedCycleLe q)
    (hb : ∀ d : Fin n → ℕ,
      let E := lexSubstDigraph (s := fun i => q * d i + 1) D
        (fun i => tightIntervalDigraph q (d i))
      ¬ E.hasDirectedCycleLe q → UniformBalance q E) :
    WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 := by
  suffices h : WeightedBinaryCH q D from ⟨h, (pathGameValue_le_one_iff hn).mpr h⟩
  by_contra bad
  obtain ⟨a, _, ha⟩ := weightedBinaryCH_failure_integral hn bad
  let t := n + 1
  let s := fun i => q * (t * a i) + 1
  let H : (i : Fin n) → OrientedDigraph (s i) := fun i => tightIntervalDigraph q (t * a i)
  have hs : ∀ i, 0 < s i := fun _ => Nat.succ_pos _
  have he : ∑ i, s i = q * (t * ∑ j, a j) + n := by
    simp only [s, sum_add_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  have hn' : 0 < ∑ i, s i := by rw [he]; omega
  have hf' : ¬ (lexSubstDigraph D H).hasDirectedCycleLe q :=
    (lexSubstDigraph_qfree_iff D H hs).mpr ⟨hf, fun i => tightInterval_qfree hq _⟩
  obtain ⟨z, hz⟩ := uniform_witness hn' hq (D := lexSubstDigraph D H)
    (hb (fun i => t * a i) hf')
  obtain ⟨i, b, rfl⟩ := lexLeaf_surjective (s := s) z
  rw [lexSubst_outDeg, show (H i).outDeg b = t * a i from (tightInterval_regular hq _).1 b] at hz
  have ht : t * ((∑ j, a j) + 1) ≤ t * a i + ∑ j ∈ D.outNbrs i, s j := by
    refine (Nat.mul_le_mul_left t (ha i)).trans ?_
    rw [Nat.mul_add, Nat.mul_left_comm t q, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add le_rfl (sum_le_sum fun j _ => Nat.le_succ _)
  have hlt : n < q * t := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (Nat.le_mul_of_pos_left t (by omega))
  apply (not_lt_of_ge hz)
  calc
    ∑ j, s j = q * (t * ∑ j, a j) + n := he
    _ < q * (t * ∑ j, a j) + q * t := by omega
    _ = q * (t * ((∑ j, a j) + 1)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left q ht

end

end MoserExcess

/-! ## Symmetric kernels and cyclic rows (Pillar 26, Theorems 2 and 4) -/

namespace FiniteKernel

variable {n q : ℕ} {D : OrientedDigraph n}

noncomputable def floorDegree (W : Fin n → Fin n → ℝ) (hn : 0 < n) : ℝ :=
  univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) fun i => (∑ j, W i j) / n

noncomputable def density (D : OrientedDigraph n) : ℝ :=
  (∑ i, (D.outDeg i : ℝ)) / (n : ℝ)^2

/-- The support bound also gives the weighted inequality with the actual kernel entries. -/
def Conclusion (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n)
    (W : Fin n → Fin n → ℝ) : Prop :=
  floorDegree W hn ≤ density D ∧ density D ≤ 1 / (q : ℝ) ∧
  WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 ∧
  ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) →
    ∃ i, w i + (q : ℝ) * ∑ j, W i j * w j ≤ ∑ j, w j

/-- Positive bistochastic transports need only be given from one root.
The inequality holds for every kernel dominated by this support. -/
theorem of_intertwiners (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (tr : ∀ i, ∃ L, PositiveRootIntertwiner D r i L)
    {W : Fin n → Fin n → ℝ} (hw : ∀ i j, W i j ≤ D.adjMat i j) :
    Conclusion q D hn W := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨ho, _, hc⟩ := positiveRootIntertwiners_weightedCH r tr hf
  have hd := (positiveRootIntertwiners_doublyRegular r tr).1
  have he : density D = (D.outDeg r : ℝ) / n := by
    simp only [density, hd, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  refine ⟨?_, ?_, hc, (pathGameValue_le_one_iff hn).mpr hc, ?_⟩
  · rw [he, ← D.adjMat_row_sum r]
    unfold floorDegree
    apply le_trans (inf'_le _ (mem_univ r))
    exact div_le_div_of_nonneg_right (sum_le_sum fun j _ => hw r j) hn'.le
  · rw [he, div_le_div_iff₀ hn' hq', one_mul, mul_comm]
    exact_mod_cast (show q * D.outDeg r ≤ n by omega)
  · intro w hp
    obtain ⟨i, hi⟩ := hc w hp
    rw [binary_out_sum] at hi
    exact ⟨i, le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw i j) (hp j)) hq'.le)) hi⟩


section Pins

open Matrix

variable {P : Matrix (Fin n) (Fin n) ℝ} {x y : Fin n}

/-- Transport of the incoming and outgoing indicators, as in (8). No
condition on the entry at the two roots is imposed here. -/
structure MatchesPins (D : OrientedDigraph n) (x y : Fin n)
    (P : Matrix (Fin n) (Fin n) ℝ) : Prop where
  ds : P ∈ doublyStochastic ℝ (Fin n)
  fwd : P * D.adjMat = D.adjMat * P
  rev : P * D.adjMatᵀ = D.adjMatᵀ * P
  incoming : ∀ i, (P * D.adjMat) i x = D.adjMat i y
  outgoing : ∀ i, (P * D.adjMatᵀ) i x = D.adjMatᵀ i y

private lemma pin_match (hs : P ∈ doublyStochastic ℝ (Fin n))
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (g : Fin n → ℝ) (hg : ∀ i, g i = 0 ∨ g i = 1)
    (h : ∀ i, ∑ j, P i j * f j = g i) (j : Fin n) :
    ∑ i, g i * P i j = f j := by
  have match_at (i) (hp : 0 < P i j) : g i = f j := by
    rcases hg i with e | e
    · have hh := single_le_sum (s := univ) (f := fun k => P i k * f k)
        (fun k _ => mul_nonneg (hs.1 i k) (hf k).1) (mem_univ j)
      rw [h, e] at hh
      exact e.trans (le_antisymm (hf j).1 (le_of_not_gt fun hpos => (mul_pos hp hpos).not_ge hh))
    · have hh := single_le_sum (s := univ) (f := fun k => P i k * (1 - f k))
        (fun k _ => mul_nonneg (hs.1 i k) (sub_nonneg.mpr (hf k).2)) (mem_univ j)
      have he : ∑ k, P i k * (1 - f k) = 0 := by
        simp only [mul_sub, mul_one, sum_sub_distrib, sum_row_of_mem_doublyStochastic hs,
          h, e, sub_self]
      rw [he] at hh
      have ht : 1 - f j ≤ 0 := le_of_not_gt fun hpos => (mul_pos hp hpos).not_ge hh
      exact e.trans (le_antisymm (sub_nonpos.mp ht) (hf j).2)
  calc
    _ = ∑ i, f j * P i j := sum_congr rfl fun i _ => by
      rcases (hs.1 i j).eq_or_lt with hz | hp
      · simp [← hz]
      · rw [match_at i hp]
    _ = _ := by rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hs, mul_one]

private lemma pin_correction_commutes (A : Matrix (Fin n) (Fin n) ℝ)
    (comm : P * A = A * P) (col : ∀ i, (P * A) i x = A i y)
    (row : ∀ j, ∑ k, A y k * P k j = A x j) (d : ℝ) :
    let u := fun i => (if i = y then 1 else 0) - P i x
    let v := fun j => (if j = x then 1 else 0) - P y j
    (P + d • vecMulVec u v) * A = A * (P + d • vecMulVec u v) := by
  intro u v
  have hu : A *ᵥ u = 0 := by
    ext i
    have e := col i
    rw [comm, Matrix.mul_apply] at e
    simp [mulVec_apply_eq_sum, u, mul_sub, sum_sub_distrib, mul_ite, e]
  have hv : v ᵥ* A = 0 := by
    ext j
    have e : ∑ k, P y k * A k j = A x j := by
      rw [← Matrix.mul_apply, comm, Matrix.mul_apply, row]
    simp [vecMul, dotProduct, v, sub_mul, sum_sub_distrib, ite_mul, e]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul, mul_vecMulVec, hu, hv, comm]
  ext i j
  simp

/-- Fix the two roots by a rank-one correction. It clears the rest of their
row and column, and redistributes the removed mass in a nonnegative rectangle. -/
theorem MatchesPins.rooted (h : MatchesPins D x y P) :
    ∃ L, PositiveRootIntertwiner D x y L := by
  rcases (le_one_of_mem_doublyStochastic h.ds (i := y) (j := x)).eq_or_lt with eq | lt
  · exact ⟨P, h.ds, eq, h.fwd, h.rev⟩
  let d := 1 - P y x
  have hd : 0 < d := sub_pos.mpr lt
  let u := fun i => (if i = y then 1 else 0) - P i x
  let v := fun j => (if j = x then 1 else 0) - P y j
  let L := P + d⁻¹ • vecMulVec u v
  have uy : u y = d := by simp [u, d]
  have vx : v x = d := by simp [v, d]
  have cut (i j) : L i j = P i j + d⁻¹ * (u i * v j) := rfl
  have hy (j) : L y j = if j = x then 1 else 0 := by
    rw [cut, uy, inv_mul_cancel_left₀ hd.ne']
    unfold v
    ring
  have hx (i) : L i x = if i = y then 1 else 0 := by
    rw [cut, vx, mul_comm (u i), inv_mul_cancel_left₀ hd.ne']
    unfold u
    ring
  have nn (i j) : 0 ≤ L i j := by
    by_cases hi : i = y
    · subst i; rw [hy]; split <;> norm_num
    by_cases hj : j = x
    · subst j; rw [hx]; split <;> norm_num
    simp only [cut, u, v, ite_eq_right hi, ite_eq_right hj, zero_sub, neg_mul_neg]
    exact add_nonneg (h.ds.1 i j) (mul_nonneg (inv_pos.mpr hd).le
      (mul_nonneg (h.ds.1 i x) (h.ds.1 y j)))
  have su : ∑ i, u i = 0 := by
    simp [u, sum_sub_distrib, sum_col_of_mem_doublyStochastic h.ds]
  have sv : ∑ j, v j = 0 := by
    simp [v, sum_sub_distrib, sum_row_of_mem_doublyStochastic h.ds]
  have ds : L ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨nn, fun i => ?_, fun j => ?_⟩
    · simp only [cut, sum_add_distrib, ← Finset.mul_sum, sv, mul_zero, add_zero,
        sum_row_of_mem_doublyStochastic h.ds]
    · simp only [cut, sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, su,
        zero_mul, mul_zero, add_zero, sum_col_of_mem_doublyStochastic h.ds]
  have bin (i j) : D.adjMat i j = 0 ∨ D.adjMat i j = 1 := by
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    split <;> simp
  have bd (i j) : 0 ≤ D.adjMat i j ∧ D.adjMat i j ≤ 1 := by
    rcases bin i j with e | e <;> simp [e]
  refine ⟨L, ds, by simp [hy], ?_, ?_⟩
  · exact pin_correction_commutes _ h.fwd h.incoming (pin_match h.ds
      (fun i => D.adjMat x i) (bd x) (fun i => D.adjMat y i) (bin y) h.outgoing) d⁻¹
  · exact pin_correction_commutes _ h.rev h.outgoing (pin_match h.ds
      (fun i => D.adjMat i x) (fun i => bd i x) (fun i => D.adjMat i y)
      (fun i => bin i y) h.incoming) d⁻¹

/-- The two neighborhood pins in (8) suffice without an atom-transport hypothesis. -/
theorem of_matching_pins (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (r : Fin n) (tr : ∀ i, ∃ L, MatchesPins D r i L)
    {W : Fin n → Fin n → ℝ} (hw : ∀ i j, W i j ≤ D.adjMat i j) :
    Conclusion q D hn W := by
  refine of_intertwiners hn hq hf r ?_ hw
  intro i
  obtain ⟨_, h⟩ := tr i
  exact h.rooted

end Pins

/-- No commutativity or conjugation invariance is used. The equivalence labels
all elements of the finite group, and the graph is exactly the positive support. -/
theorem group_convolution {G : Type*} [Group G] (e : Fin n ≃ G)
    (f : G → ℝ) (hu : ∀ g, f g ≤ 1)
    (support : ∀ i j, D.adj i j = true ↔ 0 < f ((e i)⁻¹ * e j))
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) :
    Conclusion q D hn (fun i j => f ((e i)⁻¹ * e j)) := by
  let r : Fin n := ⟨0, hn⟩
  apply of_intertwiners hn hq hf r
  · intro x
    let c := e x * (e r)⁻¹
    let σ := e.trans ((Equiv.mulLeft c).trans e.symm)
    have act (i) : e (σ i) = c * e i := by simp [σ]
    have hr : σ r = x := e.injective (by rw [act]; simp [c])
    have ha (i j) : D.adj (σ i) (σ j) = D.adj i j := by
      apply Bool.eq_iff_iff.mpr
      rw [support, support, act, act, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact ⟨_, positiveRootIntertwiner_of_automorphism σ ha hr⟩
  · intro i j
    simp only [OrientedDigraph.adjMat, Matrix.of_apply]
    split
    · exact hu _
    · rename_i h
      exact le_of_not_gt (fun hpos => h ((support i j).mpr hpos))

/-- The other convention follows by inverting the group coordinates. -/
theorem right_convolution {G : Type*} [Group G] (e : Fin n ≃ G)
    (f : G → ℝ) (hu : ∀ g, f g ≤ 1)
    (support : ∀ i j, D.adj i j = true ↔ 0 < f (e i * (e j)⁻¹))
    (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q) :
    Conclusion q D hn (fun i j => f (e i * (e j)⁻¹)) := by
  let v := e.trans (Equiv.inv G)
  have h (i j) : (v i)⁻¹ * v j = e i * (e j)⁻¹ := by simp [v]
  simpa only [h] using group_convolution v f hu
    (fun i j => by rw [h]; exact support i j) hn hq hf

/-- Read the vertices in any cyclic order. A row may be empty, a linear
interval, or the complement of a linear interval across the cut. -/
def CircularRows (D : OrientedDigraph n) : Prop :=
  ∃ g : ℕ → Fin n, (∀ j, ∃ k < n, g k = j) ∧
    ∀ i, IsNerveArc n ((range n).filter fun k => D.adj i (g k) = true)

/-- A cyclic listing witnesses the successor nerve directly, so its polygon
deficit pays for the diagonal at every price, including prices with zeros. -/
theorem circularRows_weightedCH (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (rows : CircularRows D) : WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 := by
  obtain ⟨g, hg, arcs⟩ := rows
  have nerve : CircularSuccessorNerve D := by
    refine ⟨n, g, fun j => ?_, arcs⟩
    obtain ⟨k, hk, he⟩ := hg j
    exact ⟨k, hk, fun i ha => he.symm ▸ ha⟩
  have h : WeightedBinaryCH q D := circularNerve_implies_weightedCH hn hf nerve
  exact ⟨h, (pathGameValue_le_one_iff hn).mpr h⟩

end FiniteKernel

/-! ## Local bounds from diagonal scaling (Pillar 28, Theorem 3)

Here the scaling factors multiply the game matrix to give a doubly stochastic
matrix. In a factorization of the game matrix itself they must be inverted.
-/

namespace SinkhornGame

open Matrix
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n}
  {u b a : Fin n → ℝ} {S : Matrix (Fin n) (Fin n) ℝ}

def score (q : ℕ) (D : OrientedDigraph n) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (q : ℝ) • D.adjMat

private lemma score_self (q : ℕ) (D : OrientedDigraph n) (i : Fin n) :
    score q D i i = 1 := by simp [score, D.adjMat_diag]

private lemma score_nn (q : ℕ) (D : OrientedDigraph n) (i j : Fin n) :
    0 ≤ score q D i j := by
  simp only [score, Matrix.add_apply, one_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_nonneg (by split <;> norm_num) (mul_nonneg (Nat.cast_nonneg _) (D.adjMat_nonneg i j))

private lemma score_row (q : ℕ) (D : OrientedDigraph n) (w : Fin n → ℝ) (i : Fin n) :
    ∑ j, score q D i j * w j = binaryRowScore q D w i := by
  simp [score, Matrix.one_apply, add_mul, sum_add_distrib, ite_mul, mul_assoc,
    ← Finset.mul_sum, binaryRowScore, binary_out_sum]

/-- Row minima and column maxima use just the positive entries, including the loop. -/
def rowMin (q : ℕ) (D : OrientedDigraph n) (b : Fin n → ℝ) (i : Fin n) : ℝ :=
  (univ.filter fun j => 0 < score q D i j).inf'
    ⟨i, mem_filter.mpr ⟨mem_univ _, by rw [score_self]; norm_num⟩⟩ b

def colMax (q : ℕ) (D : OrientedDigraph n) (u : Fin n → ℝ) (j : Fin n) : ℝ :=
  (univ.filter fun i => 0 < score q D i j).sup'
    ⟨j, mem_filter.mpr ⟨mem_univ _, by rw [score_self]; norm_num⟩⟩ u

def lower (q : ℕ) (D : OrientedDigraph n) (u b : Fin n → ℝ) : ℝ :=
  ∑ i, u i * rowMin q D b i

def upper (q : ℕ) (D : OrientedDigraph n) (u b : Fin n → ℝ) : ℝ :=
  ∑ j, b j * colMax q D u j

/-- A subunit column load bounds the reciprocal from below, and a
superunit row score bounds it from above. -/
theorem reciprocal_bounds (hn : 0 < n) (p z : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hz : ∀ j, 0 < z j)
    (hc : ∀ j, ∑ i, p i * score q D i j ≤ 1)
    (hr : ∀ i, 1 ≤ ∑ j, score q D i j * z j) :
    (∑ i, p i) ≤ 1 / pathGameValue q D hn ∧ 1 / pathGameValue q D hn ≤ ∑ j, z j := by
  have hv := binaryGame_pos q D hn
  obtain ⟨⟨w, hw, hmin⟩, hmax⟩ := binaryGame_attains q D hn
  constructor
  · apply (le_div_iff₀ hv).mpr
    calc
      _ = ∑ i, p i * pathGameValue q D hn := Finset.sum_mul ..
      _ ≤ ∑ i, p i * binaryRowScore q D w i :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hmin i) (hp i)
      _ = ∑ j, (∑ i, p i * score q D i j) * w j := by
        simp only [← score_row, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        rw [sum_comm]
      _ ≤ ∑ j, 1 * w j := sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hw.1 j)
      _ = 1 := by simpa only [one_mul] using hw.2
  · have ht : 0 < ∑ j, z j :=
      sum_pos (fun j _ => hz j) (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    obtain ⟨i, hi⟩ := hmax (fun j => z j / ∑ k, z k) ⟨fun j => (div_pos (hz j) ht).le,
      by rw [← sum_div]; exact div_self ht.ne'⟩
    rw [← score_row] at hi
    simp only [← mul_div_assoc, ← sum_div] at hi
    rw [div_le_iff₀ hv, mul_comm]
    exact (hr i).trans ((div_le_iff₀ ht).mp hi)

/-- The two local factors of (16) bound the reciprocal game value. -/
theorem scaling_bounds (hn : 0 < n) (hu : ∀ i, 0 < u i) (hb : ∀ i, 0 < b i)
    (ds : diagonal u * score q D * diagonal b ∈ doublyStochastic ℝ (Fin n)) :
    lower q D u b ≤ 1 / pathGameValue q D hn ∧ 1 / pathGameValue q D hn ≤ upper q D u b := by
  have entry (i j) : (diagonal u * score q D * diagonal b) i j =
      u i * score q D i j * b j := by rw [mul_diagonal, diagonal_mul]
  apply reciprocal_bounds hn (fun i => u i * rowMin q D b i) (fun j => b j * colMax q D u j)
  · intro i
    apply mul_nonneg (hu i).le
    unfold rowMin
    exact le_inf' _ _ fun j _ => (hb j).le
  · intro j
    apply mul_pos (hb j)
    have h : u j ≤ colMax q D u j :=
      by
        unfold colMax
        apply le_sup' u
        exact mem_filter.mpr ⟨mem_univ _, by rw [score_self]; norm_num⟩
    exact (hu j).trans_le h
  · intro j
    rw [← sum_col_of_mem_doublyStochastic ds j]
    refine sum_le_sum fun i _ => ?_
    rw [entry, mul_right_comm]
    rcases (score_nn q D i j).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (inf'_le b (mem_filter.mpr ⟨mem_univ _, h⟩))
        (mul_nonneg (hu i).le h.le)
  · intro i
    rw [← sum_row_of_mem_doublyStochastic ds i]
    refine sum_le_sum fun j _ => ?_
    rw [entry, mul_assoc (u i), ← mul_assoc (score q D i j), mul_comm _ (colMax q D u j)]
    rcases (score_nn q D i j).eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_right (le_sup' u (mem_filter.mpr ⟨mem_univ _, h⟩))
        (mul_nonneg h.le (hb j).le)

/-- In the convention M = diag(a) S diag(b), apply (16) with reciprocal factors. -/
theorem factorization_bounds (hn : 0 < n) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ds : S ∈ doublyStochastic ℝ (Fin n)) (eq : score q D = diagonal a * S * diagonal b) :
    lower q D a⁻¹ b⁻¹ ≤ 1 / pathGameValue q D hn ∧
      1 / pathGameValue q D hn ≤ upper q D a⁻¹ b⁻¹ := by
  apply scaling_bounds hn (fun i => inv_pos.mpr (ha i)) (fun i => inv_pos.mpr (hb i))
  have e : diagonal a⁻¹ * score q D * diagonal b⁻¹ = S := by
    ext i j
    rw [eq, mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul, Pi.inv_apply, Pi.inv_apply]
    field_simp [(ha i).ne', (hb j).ne']
  change diagonal a⁻¹ * score q D * diagonal b⁻¹ ∈ doublyStochastic ℝ (Fin n)
  rwa [e]

theorem scaling_weightedCH (hn : 0 < n) (hu : ∀ i, 0 < u i) (hb : ∀ i, 0 < b i)
    (ds : diagonal u * score q D * diagonal b ∈ doublyStochastic ℝ (Fin n))
    (test : 1 ≤ lower q D u b) :
    WeightedBinaryCH q D ∧ pathGameValue q D hn ≤ 1 := by
  have h := (le_div_iff₀ (binaryGame_pos q D hn)).mp
    (test.trans (scaling_bounds hn hu hb ds).1)
  rw [one_mul] at h
  exact ⟨(pathGameValue_le_one_iff hn).mp h, h⟩

/-- The bare product test in the factorization convention is automatic. -/
theorem factor_product_ge_one (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (ds : S ∈ doublyStochastic ℝ (Fin n)) (eq : score q D = diagonal a * S * diagonal b)
    (i : Fin n) : 1 ≤ a i * b i := by
  calc
    1 = score q D i i := (score_self q D i).symm
    _ = a i * S i i * b i := by rw [eq, mul_diagonal, diagonal_mul]
    _ ≤ a i * 1 * b i := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_one_of_mem_doublyStochastic ds) (ha i).le) (hb i).le
    _ = _ := by rw [mul_one]

/-- Constant scaling on a doubly regular graph gives the exact value.
It provides small tests of both directions of any proposed scaling estimate. -/
theorem regular_factorization {d : ℕ} (hn : 0 < n) (hd : D.DoublyRegular d) (q : ℕ) :
    let c : ℝ := 1 + (q : ℝ) * d
    (∃ S ∈ doublyStochastic ℝ (Fin n),
      score q D = diagonal (fun _ => c) * S * diagonal (fun _ => 1)) ∧
    1 / pathGameValue q D hn = n / c := by
  let c : ℝ := 1 + (q : ℝ) * d
  have hc : 0 < c := by unfold c; positivity
  have row (i) : ∑ j, score q D i j = c := by
    have h := (hd.1 i)
    unfold OrientedDigraph.outDeg at h
    simpa [binaryRowScore, h, c] using score_row q D (fun _ => 1) i
  have col (j) : ∑ i, score q D i j = c := by
    have h := hd.2 j
    unfold OrientedDigraph.inDeg at h
    have he : ∑ i, D.adjMat i j = (d : ℝ) := by
      simpa [h] using (binary_in_sum D (fun _ => 1) j).symm
    simp [score, Matrix.one_apply, sum_add_distrib, ← Finset.mul_sum, he, c]
  let S := (c⁻¹ : ℝ) • score q D
  have ds : S ∈ doublyStochastic ℝ (Fin n) := by
    refine mem_doublyStochastic_iff_sum.mpr ⟨fun i j => mul_nonneg (inv_pos.mpr hc).le
      (score_nn q D i j), fun i => ?_, fun j => ?_⟩
    · simp only [S, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, row, inv_mul_cancel₀ hc.ne']
    · simp only [S, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, col, inv_mul_cancel₀ hc.ne']
  have eq : score q D = diagonal (fun _ => c) * S * diagonal (fun _ => 1) := by
    ext i j
    rw [mul_diagonal, diagonal_mul]
    simp [S, mul_inv_cancel_left₀ hc.ne']
  have bounds := reciprocal_bounds (q := q) (D := D) hn (fun _ => c⁻¹) (fun _ => c⁻¹)
    (fun _ => (inv_pos.mpr hc).le) (fun _ => inv_pos.mpr hc)
    (fun j => le_of_eq (by rw [← Finset.mul_sum, col, inv_mul_cancel₀ hc.ne']))
    (fun i => le_of_eq (by rw [← Finset.sum_mul, row, mul_inv_cancel₀ hc.ne']))
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← div_eq_mul_inv] at bounds
  exact ⟨⟨S, ds, eq⟩, le_antisymm bounds.2 bounds.1⟩

/-- Two isolated vertices refute the upper product bound at every cutoff. -/
theorem product_upper_counterexample (q : ℕ) :
    ∃ D : OrientedDigraph 2, ¬ D.hasDirectedCycleLe q ∧
      (∃ S ∈ doublyStochastic ℝ (Fin 2), score q D =
        diagonal (fun _ => (1 : ℝ)) * S * diagonal (fun _ => 1)) ∧
      1 / pathGameValue q D (by decide) = 2 := by
  let E : OrientedDigraph 2 := ⟨fun _ _ => false, fun _ => rfl, fun _ _ _ => rfl⟩
  have reg : E.DoublyRegular 0 := by
    simp [OrientedDigraph.DoublyRegular, OrientedDigraph.outDeg, OrientedDigraph.inDeg,
      OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, E]
  refine ⟨E, ?_, by simpa using regular_factorization (by decide : 0 < 2) reg q⟩
  rintro ⟨k, hk, _, i, hi⟩
  cases k with
  | zero => omega
  | succ k =>
    obtain ⟨_, h, _⟩ := hi
    cases h

/-- A directed triangle at cutoff two refutes the lower product bound. -/
theorem product_lower_counterexample :
    ∃ D : OrientedDigraph 3, ¬ D.hasDirectedCycleLe 2 ∧
      (∃ S ∈ doublyStochastic ℝ (Fin 3), score 2 D =
        diagonal (fun _ => (3 : ℝ)) * S * diagonal (fun _ => 1)) ∧
      1 / pathGameValue 2 D (by decide) = 1 := by
  refine ⟨tightIntervalDigraph 2 1, tightInterval_qfree le_rfl 1, ?_⟩
  have h := regular_factorization (by decide : 0 < 2 * 1 + 1)
    (tightInterval_regular (q := 2) le_rfl 1) 2
  norm_num at h ⊢
  exact h

end
end SinkhornGame

/-! ## Round-trip transport (Pillar 28, Theorem 4)

A pair of directed Lipschitz potentials suffices for each affine piece of the
bound. The half-distance potential detects the extra piece for odd girth.
Distances can be infinite. A shipment chooses a walk for every positive entry,
so minimizing its cost also minimizes the lengths of those walks.
-/

namespace ReturnTransport
open scoped ENNReal
noncomputable section

variable {n q : ℕ} {D : OrientedDigraph n} {μ ν : Fin n → ℝ}

/-- Coupling with directed routes on the support. -/
structure Plan (D : OrientedDigraph n) (μ ν : Fin n → ℝ) where
  mass : Fin n → Fin n → ℝ
  length : Fin n → Fin n → ℕ
  nonneg : ∀ i j, 0 ≤ mass i j
  row : ∀ i, ∑ j, mass i j = μ i
  col : ∀ j, ∑ i, mass i j = ν j
  route : ∀ i j, 0 < mass i j → D.hasWalk (length i j) i j

def Plan.cost (P : Plan D μ ν) : ℝ := ∑ i, ∑ j, P.mass i j * P.length i j

/-- Directed Wasserstein distance of order one, infinite for infeasible marginals. -/
def wasserstein (D : OrientedDigraph n) (μ ν : Fin n → ℝ) : ℝ≥0∞ :=
  ⨅ P : Plan D μ ν, ENNReal.ofReal P.cost

def variation (μ ν : Fin n → ℝ) : ℝ := ∑ i, max (μ i - ν i) 0

def imbalance (μ ν : Fin n → ℝ) (hn : 0 < n) : ℝ :=
  (univ : Finset (Fin n)).sup' ⟨⟨0, hn⟩, mem_univ _⟩ fun i => |μ i - ν i|

/-- The grid values for cycles with 2k alternating legs. -/
def grid (q k : ℕ) : ℝ := ↑(max (q + 1) (2 * k))

/-- The upper envelope of three affine functions gives the polygonal interpolant. -/
def polygon (q : ℕ) (m h : ℝ) : ℝ :=
  max (max (((q + 1 : ℕ) : ℝ) * h) (2 * m)) ((((q + 2) / 2 : ℕ) : ℝ) * h + m)

def interpolant (q : ℕ) (t : ℝ) : ℝ := polygon q t 1

private lemma Plan.cost_nonneg (P : Plan D μ ν) : 0 ≤ P.cost :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (P.nonneg i j) (Nat.cast_nonneg _)

private lemma walk_drop (f : Fin n → ℝ)
    (h : ∀ x y, D.adj x y = true → f x - f y ≤ 1) {k : ℕ} {x y : Fin n}
    (w : D.hasWalk k x y) : f x - f y ≤ k := by
  induction k generalizing x with
  | zero => rw [show x = y from w, sub_self, Nat.cast_zero]
  | succ k ih =>
    obtain ⟨z, e, t⟩ := w
    rw [Nat.cast_succ]
    linarith [h x z e, ih t]

private lemma Plan.dual (P : Plan D μ ν) (f : Fin n → ℝ)
    (h : ∀ x y, D.adj x y = true → f x - f y ≤ 1) :
    ∑ i, (μ i - ν i) * f i ≤ P.cost := by
  calc
    _ = (∑ i, ∑ j, P.mass i j * f i) - ∑ j, ∑ i, P.mass i j * f j := by
      simp only [← sum_mul, P.row, P.col, sub_mul, sum_sub_distrib]
    _ = ∑ i, ∑ j, P.mass i j * (f i - f j) := by
      simp only [mul_sub, sum_sub_distrib]
      rw [sum_comm (f := fun j i => P.mass i j * f j)]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rcases (P.nonneg i j).eq_or_lt with hz | hp
      · simp [← hz]
      · exact mul_le_mul_of_nonneg_left (walk_drop f h (P.route i j hp)) hp.le

private lemma paired (P : Plan D μ ν) (Q : Plan D ν μ) (p c : Fin n → ℕ)
    (h : ∀ x y, D.adj x y = true →
      p x ≤ 1 + p y ∧ p x + c y ≤ 1 + p y + c x) :
    ∑ i, (μ i - ν i) * c i ≤ P.cost + Q.cost := by
  have hp := P.dual (fun i => p i) fun x y e => by
    exact sub_le_iff_le_add.mpr (by exact_mod_cast (h x y e).1)
  have hq := Q.dual (fun i => (p i : ℝ) - c i) fun x y e => by
    have hxy : (p x : ℝ) + c y ≤ 1 + p y + c x := by exact_mod_cast (h x y e).2
    linarith
  refine le_trans (le_of_eq ?_) (add_le_add hp hq)
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

private def bit (μ ν : Fin n → ℝ) (i : Fin n) : ℕ := if ν i ≤ μ i then 1 else 0

private lemma bit_le (i : Fin n) : bit μ ν i ≤ 1 := by unfold bit; split <;> omega

private lemma bit_sum :
    ∑ i, (μ i - ν i) * (bit μ ν i : ℝ) = variation μ ν := by
  refine sum_congr rfl fun i _ => ?_
  unfold bit
  split
  · rename_i e
    simp [max_eq_left (sub_nonneg.mpr e)]
  · rename_i e
    simp [max_eq_right (sub_nonpos.mpr (le_of_not_ge e))]

/-- On probability laws this is one minus the common mass. -/
theorem variation_eq (hm : PathProbability μ) (ν : Fin n → ℝ) :
    variation μ ν = 1 - ∑ i, min (μ i) (ν i) := by
  rw [← hm.2, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases le_total (μ i) (ν i) with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

private lemma variation_swap (hm : PathProbability μ) (hn : PathProbability ν) :
    variation ν μ = variation μ ν := by
  apply sub_eq_zero.mp
  unfold variation
  rw [← sum_sub_distrib]
  calc
    _ = ∑ i, (ν i - μ i) := by
      refine sum_congr rfl fun i _ => ?_
      rcases le_total (μ i) (ν i) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
    _ = 0 := by rw [sum_sub_distrib, hm.2, hn.2, sub_self]

private lemma capped (hf : ¬ D.hasDirectedCycleLe q) (r : Fin n) :
    ∃ d : Fin n → ℕ, d r = 0 ∧
      ∀ x y, D.adj x y = true → d y ≤ d x + 1 ∧ (y = r → q ≤ d x) := by
  classical
  have ex (x : Fin n) : ∃ k, k = q + 1 ∨ D.hasWalk k r x := ⟨_, Or.inl rfl⟩
  let d (x : Fin n) := Nat.find (ex x)
  refine ⟨d, Nat.eq_zero_of_le_zero (Nat.find_min' (ex r) (.inr rfl)), ?_⟩
  intro x y e
  rcases (show d x = q + 1 ∨ D.hasWalk (d x) r x from Nat.find_spec (ex x)) with h | h
  · have hy : d y ≤ q + 1 := Nat.find_min' (ex y) (.inl rfl)
    omega
  · have w := binaryWalkAppend h (show D.hasWalk 1 x y from ⟨y, e, rfl⟩)
    refine ⟨Nat.find_min' (ex y) (.inr w), ?_⟩
    rintro rfl
    by_contra! hlt
    exact hf ⟨d x + 1, by omega, hlt, _, w⟩

private lemma two_mass (P : Plan D μ ν) (Q : Plan D ν μ) :
    2 * variation μ ν ≤ P.cost + Q.cost := by
  have H := paired P Q (bit μ ν) (fun i => 2 * bit μ ν i) fun x y _ => by
    have := bit_le (μ := μ) (ν := ν) x
    have := bit_le (μ := μ) (ν := ν) y
    omega
  rw [← bit_sum, mul_sum]
  refine le_trans (le_of_eq ?_) H
  exact sum_congr rfl fun i _ => by push_cast; ring

private lemma peak_charge (hf : ¬ D.hasDirectedCycleLe q) (P : Plan D μ ν)
    (Q : Plan D ν μ) (r : Fin n) :
    ((q + 1 : ℕ) : ℝ) * (μ r - ν r) ≤ P.cost + Q.cost := by
  obtain ⟨d, hd, step⟩ := capped hf r
  have H := paired P Q (fun i => q + 1 - d i) (fun i => if i = r then q + 1 else 0)
    fun x y e => by
      obtain ⟨a, b⟩ := step x y e
      split_ifs <;> subst_vars <;> omega
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at H
  rw [mul_comm] at H
  exact H

private lemma corner_charge (hf : ¬ D.hasDirectedCycleLe q) (P : Plan D μ ν)
    (Q : Plan D ν μ) (r : Fin n) (hr : ν r ≤ μ r) :
    (((q + 2) / 2 : ℕ) : ℝ) * (μ r - ν r) + variation μ ν ≤ P.cost + Q.cost := by
  obtain ⟨d, hd, step⟩ := capped hf r
  let a := (q + 2) / 2
  let p (i : Fin n) := a - (d i + 2 - bit μ ν i) / 2
  let c (i : Fin n) := (if i = r then a else 0) + bit μ ν i
  have br : bit μ ν r = 1 := ite_eq_left hr
  have H := paired P Q p c fun x y e => by
    obtain ⟨hxy, hy⟩ := step x y e
    have bx := bit_le (μ := μ) (ν := ν) x
    have by' := bit_le (μ := μ) (ν := ν) y
    dsimp only [p, c, a]
    split_ifs <;> subst_vars <;> omega
  simp only [c, Nat.cast_add, mul_add, sum_add_distrib, bit_sum] at H
  simp only [Nat.cast_ite, Nat.cast_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true] at H
  rw [mul_comm] at H
  exact H

private lemma one_sign (hf : ¬ D.hasDirectedCycleLe q) (P : Plan D μ ν)
    (Q : Plan D ν μ) (r : Fin n) (hr : ν r ≤ μ r) :
    polygon q (variation μ ν) (μ r - ν r) ≤ P.cost + Q.cost :=
  max_le (max_le (peak_charge hf P Q r) (two_mass P Q)) (corner_charge hf P Q r hr)

/-- Sharp homogeneous polygonal bound, including identical laws and unreachable targets. -/
theorem roundTrip_polygon (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (hm : PathProbability μ) (hv : PathProbability ν) :
    ENNReal.ofReal (polygon q (variation μ ν) (imbalance μ ν hn)) ≤
      wasserstein D μ ν + wasserstein D ν μ := by
  obtain ⟨r, -, hr⟩ := univ.exists_mem_eq_sup' (show (univ : Finset (Fin n)).Nonempty from
    ⟨⟨0, hn⟩, mem_univ _⟩) (fun i => |μ i - ν i|)
  unfold wasserstein
  refine ENNReal.le_iInf_add_iInf fun P Q => ?_
  rw [← ENNReal.ofReal_add P.cost_nonneg Q.cost_nonneg]
  apply ENNReal.ofReal_le_ofReal
  unfold imbalance
  rw [hr]
  rcases le_total (ν r) (μ r) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact one_sign hf P Q r h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), ← variation_swap hm hv, add_comm]
    exact one_sign hf Q P r h

/-- Exact interpolation on every interval, including the half-integral corner. -/
theorem interpolant_grid_segment (q k : ℕ) {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) :
    interpolant q (k + t) = (1 - t) * grid q k + t * grid q (k + 1) := by
  unfold interpolant polygon grid
  simp only [mul_one]
  rcases lt_trichotomy (2*k + 1) (q+1) with h | h | h
  · have ha : 2 * ((k : ℝ) + 1) ≤ (↑(q+1) : ℝ) := by exact_mod_cast (by omega : 2*(k+1) ≤ q+1)
    have hb : (↑((q+2)/2) : ℝ) + ((k : ℝ) + 1) ≤ (↑(q+1) : ℝ) := by
      exact_mod_cast (by omega : (q+2)/2 + (k+1) ≤ q+1)
    rw [max_eq_left (by omega : 2*k ≤ q+1), max_eq_left (by omega : 2*(k+1) ≤ q+1)]
    rw [max_eq_left (by linarith : 2 * ((k : ℝ) + t) ≤ (↑(q+1) : ℝ)), max_eq_left (by linarith)]
    ring
  · have ha : (↑(q+1) : ℝ) = 2 * k + 1 := by exact_mod_cast h.symm
    have hb : (↑((q+2)/2) : ℝ) = (k : ℝ) + 1 := by
      exact_mod_cast (by omega : (q+2)/2 = k+1)
    rw [max_eq_left (by omega : 2*k ≤ q+1), max_eq_right (by omega : q+1 ≤ 2*(k+1))]
    have ht' : max (↑(q+1) : ℝ) (2 * ((k : ℝ) + t)) ≤
        (↑((q+2)/2) : ℝ) + (k + t) := max_le (by linarith) (by linarith)
    rw [max_eq_right ht', ha, hb]
    push_cast
    ring
  · have ha : (↑(q+1) : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : q+1 ≤ 2*k)
    have hb : (↑((q+2)/2) : ℝ) ≤ k := by exact_mod_cast (by omega : (q+2)/2 ≤ k)
    rw [max_eq_right (by omega : q+1 ≤ 2*k), max_eq_right (by omega : q+1 ≤ 2*(k+1))]
    rw [max_eq_right (by linarith : (↑(q+1) : ℝ) ≤ 2 * ((k : ℝ) + t)), max_eq_left (by linarith)]
    push_cast
    ring

/-- The form h times the interpolated cost at m/h, for nonzero imbalance. -/
theorem roundTrip_interpolant (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (hm : PathProbability μ) (hv : PathProbability ν) (hh : 0 < imbalance μ ν hn) :
    ENNReal.ofReal (imbalance μ ν hn * interpolant q (variation μ ν / imbalance μ ν hn)) ≤
      wasserstein D μ ν + wasserstein D ν μ := by
  have he (m h : ℝ) (hp : 0 < h) : h * interpolant q (m / h) = polygon q m h := by
    unfold interpolant polygon
    simp only [mul_one, mul_max_of_nonneg _ _ hp.le, mul_add]
    rw [mul_left_comm h 2, mul_div_cancel₀ m hp.ne', mul_comm h,
      mul_comm h (((q + 2) / 2 : ℕ) : ℝ)]
  rw [he _ _ hh]
  exact roundTrip_polygon hn hf hm hv

/-- The girth times TV bound holds when one excess or deficit accounts for all of TV. -/
theorem roundTrip_single (hn : 0 < n) (hf : ¬ D.hasDirectedCycleLe q)
    (hm : PathProbability μ) (hv : PathProbability ν) (hs : imbalance μ ν hn = variation μ ν) :
    ENNReal.ofReal (((q + 1 : ℕ) : ℝ) * variation μ ν) ≤
      wasserstein D μ ν + wasserstein D ν μ := by
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (roundTrip_polygon hn hf hm hv)
  rw [hs]
  exact le_max_of_le_left (le_max_left _ _)

/-- The optimal universal coefficient when only total variation is given. -/
theorem roundTrip_variation (D : OrientedDigraph n) (μ ν : Fin n → ℝ) :
    ENNReal.ofReal (2 * variation μ ν) ≤ wasserstein D μ ν + wasserstein D ν μ := by
  unfold wasserstein
  refine ENNReal.le_iInf_add_iInf fun P Q => ?_
  rw [← ENNReal.ofReal_add P.cost_nonneg Q.cost_nonneg]
  exact ENNReal.ofReal_le_ofReal (two_mass P Q)

private lemma unit_move {k : ℕ} (hk : 2 ≤ k) {μ ν : Fin (k * 1 + 1) → ℝ}
    (hμ : PathProbability μ) (h : ∀ i, μ i = ν (i + 1)) :
    wasserstein (tightIntervalDigraph k 1) μ ν ≤ ENNReal.ofReal 1 := by
  let P : Plan (tightIntervalDigraph k 1) μ ν :=
    { mass := fun i j => if j = i + 1 then μ i else 0
      length := fun _ _ => 1
      nonneg := fun i j => by split; exact hμ.1 i; exact le_rfl
      row := fun i => by simp
      col := fun j => by
        have he (i : Fin (k * 1 + 1)) : j = i + 1 ↔ i = j - 1 := by
          rw [eq_sub_iff_add_eq, eq_comm]
        simp only [he, sum_ite_eq', mem_univ, ite_true]
        simpa using h (j - 1)
      route := fun i j hp => by
        have hj : j = i + 1 := by
          by_contra he
          simp [he] at hp
        refine ⟨j, (tightInterval_adj hk _ _).mpr ⟨1, by simp, ?_⟩, rfl⟩
        exact hj.trans (congrArg (fun u => i + u)
          (Fin.ext ((Fin.val_one' (k * 1 + 1)).trans (Fin.val_natCast 1 (k * 1 + 1)).symm))) }
  have eq : P.cost = 1 := by
    simp only [Plan.cost, P, Nat.cast_one, mul_one, sum_ite_eq', mem_univ, ite_true, hμ.2]
  exact (iInf_le (fun Q : Plan (tightIntervalDigraph k 1) μ ν =>
    ENNReal.ofReal Q.cost) P).trans (by rw [eq])

/-- For every cutoff the even cycle has alternating laws of TV one with unit
cost in each direction. Girth times TV fails for independently optimized plans. -/
theorem alternating_counterexample (hq : 2 ≤ q) :
    ∃ (n : ℕ) (D : OrientedDigraph n) (μ ν : Fin n → ℝ), ¬ D.hasDirectedCycleLe q ∧
      PathProbability μ ∧ PathProbability ν ∧ variation μ ν = 1 ∧
      wasserstein D μ ν + wasserstein D ν μ = ENNReal.ofReal 2 ∧
      wasserstein D μ ν + wasserstein D ν μ < ENNReal.ofReal ((q + 1 : ℝ) * variation μ ν) := by
  let k := 2*q + 1
  let N := k * 1 + 1
  have hk : 2 ≤ k := by unfold k; omega
  have hn : 0 < N := by unfold N; omega
  let a : ℝ := 2 / N
  have ha : 0 ≤ a := by unfold a; positivity
  let μ (i : Fin N) := if i.val % 2 = 0 then a else 0
  let ν (i : Fin N) := if i.val % 2 = 0 then 0 else a
  have swap (i : Fin N) : μ i = ν (i + 1) ∧ ν i = μ (i + 1) := by
    have parity : (i + 1).val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
      rw [Fin.val_add_one]
      split
      · rename_i hi
        rw [hi, Fin.val_last]
        unfold k
        omega
      · omega
    unfold μ ν
    split_ifs <;> first | exact ⟨rfl, rfl⟩ | tauto
  have same : ∑ i, μ i = ∑ i, ν i :=
    Fintype.sum_equiv (Equiv.addRight (1 : Fin N)) μ ν fun i => (swap i).1
  have total : ∑ i, μ i + ∑ i, ν i = 2 := by
    have hsum (i : Fin N) : μ i + ν i = a := by
      unfold μ ν
      split <;> simp
    rw [← sum_add_distrib]
    simp only [hsum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ (2 : ℝ) (show (N : ℝ) ≠ 0 by exact_mod_cast hn.ne')
  have hm : PathProbability μ :=
    ⟨fun i => by unfold μ; split; exact ha; exact le_rfl, by linarith⟩
  have hv : PathProbability ν :=
    ⟨fun i => by unfold ν; split; exact le_rfl; exact ha, by linarith⟩
  have hm' : variation μ ν = 1 := by
    refine Eq.trans ?_ hm.2
    refine sum_congr rfl fun i _ => ?_
    unfold μ ν
    split
    · rw [sub_zero, max_eq_left ha]
    · exact max_eq_right (sub_nonpos.mpr ha)
  have hf : ¬ (tightIntervalDigraph k 1).hasDirectedCycleLe q := by
    rintro ⟨l, hl, hq', i, w⟩
    exact tightInterval_qfree hk 1 ⟨l, hl, by unfold k; omega, i, w⟩
  refine ⟨N, tightIntervalDigraph k 1, μ, ν, hf, hm, hv, hm', ?_⟩
  have ub := add_le_add (unit_move hk hm (ν := ν) fun i => (swap i).1)
    (unit_move hk hv (ν := μ) fun i => (swap i).2)
  rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1),
    show (1 : ℝ) + 1 = 2 by norm_num] at ub
  have lb := roundTrip_variation (tightIntervalDigraph k 1) μ ν
  rw [hm', mul_one] at lb
  have eq := le_antisymm ub lb
  refine ⟨eq, ?_⟩
  rw [eq, hm', mul_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)]
  exact_mod_cast (by omega : 2 < q + 1)

end
end ReturnTransport

end DATG.Capstone

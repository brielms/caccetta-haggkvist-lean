import OAI.Combinatorics.SecondNeighborhood.Main
import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Basic

/-! Two-layer oriented lift theorem for all even cycle cutoffs q = 2m ≥ 6.

Applying weighted Seymour's second-neighborhood theorem (from the vendored
`OAI.SeymourSecondNeighborhood.exists_goodVertex`) on the oriented two-layer
lift `H(B)` over `V × Bool` with layer weight `γ = (d - 1) / (2 - d)` cancels
the parity boundary term `E(2m - 1)` identically and replaces `AllQGrowth`'s
even-q defining equation `d^m = 2 + (d - 1) / d^(m - 1)` with the strictly
sharper closed-form equation `d^m = 2 d^2 - 4 d + 4`.

Self-contained modulo `OAI.Combinatorics.SecondNeighborhood.Main` and Mathlib.
-/

namespace LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth

open Classical
open OAI.SeymourSecondNeighborhood

noncomputable section

section WeightedSeymour

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Positive-integer weighted Seymour via vertex blowup from `exists_goodVertex`. -/
theorem weighted_good_nat [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    ∃ v, ∑ z ∈ firstNeighbors r v, w z ≤ ∑ z ∈ secondNeighbors r v, w z := by
  classical
  have hne : Nonempty (Σ v : V, Fin (w v)) := ⟨⟨Classical.arbitrary V, ⟨0, hw _⟩⟩⟩
  let R : (Σ v : V, Fin (w v)) → (Σ v : V, Fin (w v)) → Prop := fun a b => r a.1 b.1
  have hR : IsOriented R :=
    ⟨fun a => hr.loopless a.1, fun hab hba => hr.asymmetric hab hba⟩
  obtain ⟨a, good⟩ := exists_goodVertex R hR
  refine ⟨a.1, ?_⟩
  have hfirst : firstNeighbors R a =
      (firstNeighbors r a.1).sigma (fun z => (Finset.univ : Finset (Fin (w z)))) := by
    ext b
    constructor
    · intro hb
      have hab : r a.1 b.1 := (mem_firstNeighbors (r := R)).mp hb
      exact Finset.mem_sigma.mpr ⟨mem_firstNeighbors.mpr hab, Finset.mem_univ _⟩
    · intro hb
      have hab : r a.1 b.1 := mem_firstNeighbors.mp (Finset.mem_sigma.mp hb).1
      exact (mem_firstNeighbors (r := R)).mpr hab
  have hsecond : secondNeighbors R a ⊆
      (secondNeighbors r a.1).sigma (fun z => (Finset.univ : Finset (Fin (w z)))) := by
    intro b hb
    obtain ⟨_, hnot, u, hau, hub⟩ := (mem_secondNeighbors (r := R)).mp hb
    refine Finset.mem_sigma.mpr
      ⟨mem_secondNeighbors.mpr ⟨?_, hnot, u.1, hau, hub⟩, Finset.mem_univ _⟩
    intro heq
    change r u.1 b.1 at hub
    rw [heq] at hub
    exact hr.asymmetric hau hub
  have h1 := congrArg Finset.card hfirst
  have h2 := Finset.card_le_card hsecond
  simp only [Finset.card_sigma, Finset.card_univ, Fintype.card_fin] at h1 h2
  unfold GoodVertex at good
  omega

/-- Positive-real weighted Seymour via scaling and ceiling rounding. -/
theorem weighted_good_real [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    ∃ v, ∑ z ∈ firstNeighbors r v, w z ≤ ∑ z ∈ secondNeighbors r v, w z := by
  classical
  by_contra hno
  have hlt : ∀ v, ∑ z ∈ secondNeighbors r v, w z < ∑ z ∈ firstNeighbors r v, w z := by
    intro v
    by_contra hv
    exact hno ⟨v, not_lt.mp hv⟩
  obtain ⟨v0, -, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun v => ∑ z ∈ firstNeighbors r v, w z - ∑ z ∈ secondNeighbors r v, w z)
    Finset.univ_nonempty
  have hεpos : 0 < ∑ z ∈ firstNeighbors r v0, w z - ∑ z ∈ secondNeighbors r v0, w z :=
    sub_pos.mpr (hlt v0)
  obtain ⟨N, hN⟩ := exists_nat_gt ((Fintype.card V : ℝ) /
    (∑ z ∈ firstNeighbors r v0, w z - ∑ z ∈ secondNeighbors r v0, w z))
  have hNpos : (0 : ℝ) < N :=
    lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hεpos.le) hN
  have hNε : (Fintype.card V : ℝ) <
      N * (∑ z ∈ firstNeighbors r v0, w z - ∑ z ∈ secondNeighbors r v0, w z) := by
    rwa [div_lt_iff₀ hεpos] at hN
  have hw' : ∀ z, 0 < ⌈(N : ℝ) * w z⌉₊ := fun z => Nat.ceil_pos.mpr (mul_pos hNpos (hw z))
  obtain ⟨v, hv⟩ := weighted_good_nat r hr (fun z => ⌈(N : ℝ) * w z⌉₊) hw'
  have hv' : (∑ z ∈ firstNeighbors r v, ((⌈(N : ℝ) * w z⌉₊ : ℕ) : ℝ)) ≤
      ∑ z ∈ secondNeighbors r v, ((⌈(N : ℝ) * w z⌉₊ : ℕ) : ℝ) := by
    exact_mod_cast hv
  have lower : ∑ z ∈ firstNeighbors r v, (N : ℝ) * w z ≤
      ∑ z ∈ firstNeighbors r v, ((⌈(N : ℝ) * w z⌉₊ : ℕ) : ℝ) :=
    Finset.sum_le_sum (fun z _ => Nat.le_ceil _)
  have upper : ∑ z ∈ secondNeighbors r v, ((⌈(N : ℝ) * w z⌉₊ : ℕ) : ℝ) ≤
      ∑ z ∈ secondNeighbors r v, ((N : ℝ) * w z + 1) :=
    Finset.sum_le_sum (fun z _ =>
      (Nat.ceil_lt_add_one (mul_nonneg hNpos.le (hw z).le)).le)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at upper
  have hcard : ((secondNeighbors r v).card : ℝ) ≤ Fintype.card V := by
    exact_mod_cast Finset.card_le_univ _
  rw [← Finset.mul_sum] at lower upper
  have hgap := hmin v (Finset.mem_univ v)
  have hmul := mul_le_mul_of_nonneg_left hgap hNpos.le
  rw [mul_sub] at hmul hNε
  linarith

/-- Nonnegative-real weighted Seymour by openness of the strict failure set. -/
theorem weighted_seymour_nonneg [Nonempty V] (r : V → V → Prop) (hr : IsOriented r)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∃ v, ∑ z ∈ firstNeighbors r v, w z ≤ ∑ z ∈ secondNeighbors r v, w z := by
  classical
  by_contra! bad
  let w' (t : ℝ) := fun i => w i + t
  let U := {t : ℝ | ∀ u, ∑ z ∈ secondNeighbors r u, w' t z < ∑ z ∈ firstNeighbors r u, w' t z}
  have op : IsOpen U := by
    have hEq : U = ⋂ u, {t : ℝ | ∑ z ∈ secondNeighbors r u, w' t z < ∑ z ∈ firstNeighbors r u, w' t z} := by
      ext t; simp [U]
    rw [hEq]
    apply isOpen_iInter_of_finite
    intro u
    apply isOpen_lt <;> dsimp [w'] <;> fun_prop
  have h0 : (0 : ℝ) ∈ U := by simpa [U, w'] using bad
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp op 0 h0
  have ht : 0 < ε / 2 := half_pos hε
  have hin : ε / 2 ∈ U := hball (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht] using half_lt_self hε)
  obtain ⟨u, hu⟩ := weighted_good_real r hr (w' (ε / 2)) (fun i => add_pos_of_nonneg_of_pos (hw i) ht)
  exact (not_lt_of_ge hu) (hin u)

end WeightedSeymour

section BallsAndDeletion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Closed out-ball of radius `k` from a vertex set `S`. -/
def ball (A : V → V → Prop) : ℕ → Finset V → Finset V
  | 0, S => S
  | n + 1, S => ball A n S ∪ image A (ball A n S)

theorem ball_step (A : V → V → Prop) (n : ℕ) (S : Finset V) :
    ball A n S ⊆ ball A (n + 1) S := Finset.subset_union_left

theorem ball_time (A : V → V → Prop) {n k : ℕ} (h : n ≤ k) (S : Finset V) :
    ball A n S ⊆ ball A k S := by
  induction h with
  | refl => exact fun _ hx => hx
  | step _ ih => exact ih.trans (ball_step A _ S)

theorem start_mem (A : V → V → Prop) (n : ℕ) (S : Finset V) : S ⊆ ball A n S :=
  ball_time A (Nat.zero_le n) S

theorem ball_mono {A B : V → V → Prop} (ab : ∀ x y, A x y → B x y)
    {S T : Finset V} (st : S ⊆ T) (n : ℕ) : ball A n S ⊆ ball B n T := by
  induction n with
  | zero => exact st
  | succ n ih =>
    exact Finset.union_subset_union ih ((image_relation_mono ab _).trans (image_mono B ih))

theorem ball_union (A : V → V → Prop) (n : ℕ) (S T : Finset V) :
    ball A n (S ∪ T) = ball A n S ∪ ball A n T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ball, ih, image_union]
    ext x
    simp only [Finset.mem_union]
    tauto

theorem ball_empty (A : V → V → Prop) (n : ℕ) : ball A n ∅ = ∅ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ball, ih]

theorem ball_add (A : V → V → Prop) (n k : ℕ) (S : Finset V) :
    ball A (n + k) S = ball A k (ball A n S) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun U => U ∪ image A U) ih

theorem ball_split (A : V → V → Prop) (n : ℕ) (S : Finset V) :
    ball A (n + 1) S = S ∪ ball A n (image A S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change ball A (n + 1) S ∪ image A (ball A (n + 1) S) = _
    rw [ih, image_union]
    have h := start_mem A n (image A S)
    ext x
    simp only [ball, Finset.mem_union]
    tauto

/-- No positive closed walk of length at most `q`. -/
def ShortFree (A : V → V → Prop) (q : ℕ) : Prop :=
  ∀ v n, n < q → v ∉ ball A n (image A {v})

theorem ShortFree.mono {A B : V → V → Prop} {q : ℕ} (h : ShortFree A q)
    (ba : ∀ x y, B x y → A x y) : ShortFree B q := by
  intro v n hn hv
  exact h v n hn (ball_mono ba (image_relation_mono ba _) n hv)

/-- Directed m-th power excluding the diagonal. -/
def power (A : V → V → Prop) (m : ℕ) (u v : V) : Prop :=
  v ∈ ball A m {u} ∧ v ≠ u

theorem power_oriented {A : V → V → Prop} {m q : ℕ} (free : ShortFree A q)
    (bound : 2 * m ≤ q) : ∀ u v, power A m u v → ¬ power A m v u := by
  intro u v uv vu
  cases m with
  | zero => exact uv.2 (Finset.mem_singleton.mp uv.1)
  | succ k =>
    have hit := uv.1
    rw [ball_split] at hit
    have pos := (Finset.mem_union.mp hit).resolve_left (fun h => uv.2 (Finset.mem_singleton.mp h))
    apply free u (k + (k + 1)) (by omega)
    rw [ball_add]
    exact ball_mono (fun _ _ h => h) (Finset.singleton_subset_iff.mpr pos) _ vu.1

omit [Fintype V] [DecidableEq V] in
def mass (w : V → ℝ) (S : Finset V) : ℝ := ∑ i ∈ S, w i

omit [Fintype V] [DecidableEq V] in
theorem mass_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (h : S ⊆ T) :
    mass w S ≤ mass w T := Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)

omit [Fintype V] in
theorem mass_diff (w : V → ℝ) {S T : Finset V} (st : S ⊆ T) :
    mass w (T \ S) = mass w T - mass w S := by
  unfold mass
  linarith only [Finset.sum_sdiff st (f := w)]

/-- Weighted arc-minimal counterexample predicate at radius `n + 1`. -/
def Fails (A : V → V → Prop) (n : ℕ) (R : ℝ) (w : V → ℝ) : Prop :=
  ∀ u, mass w (ball A n (image A {u})) < R * mass w (image A {u})

def ArcLeast (A : V → V → Prop) (n : ℕ) (R : ℝ) (w : V → ℝ) : Prop :=
  ∀ B : V → V → Prop, (∀ i j, B i j → A i j) → Fails B n R w →
    (arcSet A).card ≤ (arcSet B).card

theorem minimal_subgraph {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (bad : Fails A n R w) : ∃ B : V → V → Prop, (∀ i j, B i j → A i j) ∧
      Fails B n R w ∧ ArcLeast B n R w := by
  classical
  have ex : ∃ k : ℕ, ∃ B : V → V → Prop, (∀ i j, B i j → A i j) ∧
      Fails B n R w ∧ (arcSet B).card = k := ⟨_, A, fun _ _ h => h, bad, rfl⟩
  obtain ⟨B, sub, hb, size⟩ := Nat.find_spec ex
  refine ⟨B, sub, hb, fun C cb hc => ?_⟩
  rw [size]
  exact Nat.find_min' ex ⟨C, fun i j h => sub i j (cb i j h), hc, rfl⟩

private theorem cut_cover {A B : V → V → Prop} (ba : ∀ i j, B i j → A i j)
    {I T X : Finset V} (init : X ⊆ I ∪ T) (step : image B I ⊆ I ∪ T) (n : ℕ) :
    ball B n X ⊆ I ∪ ball A n T := by
  induction n with
  | zero => exact init
  | succ n ih =>
    intro y hy
    rcases Finset.mem_union.mp hy with old | next
    · exact Finset.union_subset_union_right (ball_step A n T) (ih old)
    · obtain ⟨z, hz, zy⟩ := mem_image.mp next
      rcases Finset.mem_union.mp (ih hz) with hI | hT
      · exact Finset.union_subset_union_right (start_mem A (n + 1) T)
          (step (mem_image.mpr ⟨z, hI, zy⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (mem_image.mpr ⟨z, hT, ba z y zy⟩))

private theorem boundary_budget {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (bad : Fails A n R w) (least : ArcLeast A n R w)
    (S : Finset V) :
    image A S \ S = ∅ ∨
      mass w (ball A n (image A S \ S) \ (image A S ∩ S)) < R * mass w (image A S \ S) := by
  classical
  let E := image A S \ S
  let I := image A S ∩ S
  let P (T : Finset V) := ball A n T \ I
  let feasible := E.powerset.filter (fun T => T = ∅ ∨ mass w (P T) < R * mass w T)
  have empty : feasible.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Or.inl rfl⟩⟩
  obtain ⟨T, ht, maximal⟩ := Finset.exists_max_image feasible Finset.card empty
  obtain ⟨hpow, budget⟩ := Finset.mem_filter.mp ht
  have te : T ⊆ E := Finset.mem_powerset.mp hpow
  change E = ∅ ∨ mass w (P E) < R * mass w E
  by_cases eq : T = E
  · simpa only [← eq] using budget
  obtain ⟨z, ze, zt⟩ : ∃ z ∈ E, z ∉ T := by
    by_contra! h
    exact eq (Finset.Subset.antisymm te h)
  obtain ⟨a, ha, az⟩ := mem_image.mp (Finset.mem_sdiff.mp ze).1
  let B i j := A i j ∧ ¬ (i ∈ S ∧ j ∈ E \ T)
  have ba : ∀ i j, B i j → A i j := fun _ _ h => h.1
  have smaller : (arcSet B).card < (arcSet A).card := by
    apply Finset.card_lt_card
    refine ⟨arcSet_mono (fun {i j} => ba i j), fun rev => ?_⟩
    have keep : B a z := mem_arcSet.mp (rev ((mem_arcSet (p := (a, z))).mpr az))
    exact keep.2 ⟨ha, Finset.mem_sdiff.mpr ⟨ze, zt⟩⟩
  have good : ¬ Fails B n R w := fun h => (smaller.not_ge (least B ba h))
  simp only [Fails, not_forall, not_lt] at good
  obtain ⟨u, hu⟩ := good
  let F := image A {u}
  let F' := image B {u}
  have incl : F' ⊆ F := image_relation_mono ba _
  have grow := mass_mono hw (ball_mono ba incl n)
  have lost : ∃ x ∈ F, x ∉ F' := by
    by_contra! h
    have eqF : F = F' := Finset.Subset.antisymm h incl
    have hbad := bad u
    change R * mass w F' ≤ mass w (ball B n F') at hu
    change mass w (ball A n F) < R * mass w F at hbad
    rw [← eqF] at hu
    exact (not_lt_of_ge (hu.trans (by simpa [eqF] using grow))) hbad
  obtain ⟨x, hx, hx'⟩ := lost
  have cut {y} (hy : y ∈ F) (hy' : y ∉ F') : u ∈ S ∧ y ∈ E \ T := by
    by_contra hn
    apply hy'
    rw [show F' = firstNeighbors B u from image_singleton B u]
    exact mem_firstNeighbors.mpr ⟨mem_firstNeighbors.mp (image_singleton A u ▸ hy), hn⟩
  have us := (cut hx hx').1
  let Q := F \ F'
  have qe : Q ⊆ E \ T := fun _ h => (cut (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2).2
  have source : image B S ⊆ I ∪ T := by
    intro y hy
    obtain ⟨i, hi, hiy⟩ := mem_image.mp hy
    have ha' : y ∈ image A S := mem_image.mpr ⟨i, hi, hiy.1⟩
    by_cases ys : y ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨ha', ys⟩)
    · apply Finset.mem_union_right
      by_contra yt
      exact hiy.2 ⟨hi, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨ha', ys⟩, yt⟩⟩
  have cover := cut_cover ba ((image_mono B (Finset.singleton_subset_iff.mpr us)).trans source)
    ((image_mono B (Finset.inter_subset_right (s₁ := image A S) (s₂ := S))).trans source) n
  let loss := P (T ∪ Q) \ P T
  have loss_in : loss ⊆ ball A n F := by
    intro y hy
    obtain ⟨hyU, hyT⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hyBall, hyI⟩ := Finset.mem_sdiff.mp hyU
    rw [ball_union] at hyBall
    rcases Finset.mem_union.mp hyBall with h | h
    · exact (hyT (Finset.mem_sdiff.mpr ⟨h, hyI⟩)).elim
    · exact ball_mono (fun _ _ a => a) Finset.sdiff_subset n h
  have dis : Disjoint loss (ball B n F') := by
    apply Finset.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨hyU, hyT⟩ := Finset.mem_sdiff.mp hy
    have hyI := (Finset.mem_sdiff.mp hyU).2
    rcases Finset.mem_union.mp (cover hy') with h | h
    · exact hyI h
    · exact hyT (Finset.mem_sdiff.mpr ⟨h, hyI⟩)
  have paid := mass_mono hw (Finset.union_subset loss_in (ball_mono ba incl n))
  change mass w (loss ∪ ball B n F') ≤ mass w (ball A n F) at paid
  rw [show mass w (loss ∪ ball B n F') = mass w loss + mass w (ball B n F') from
    Finset.sum_union dis] at paid
  have psub : P T ⊆ P (T ∪ Q) := by
    intro y hy
    exact Finset.mem_sdiff.mpr ⟨ball_mono (fun _ _ h => h) Finset.subset_union_left n
      (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
  have loss_eq := mass_diff w psub
  have q_eq := mass_diff w incl
  have tq : Disjoint T Q := Finset.disjoint_left.mpr
    (fun _ ht' hq => (Finset.mem_sdiff.mp (qe hq)).2 ht')
  have unionMass : mass w (T ∪ Q) = mass w T + mass w Q := Finset.sum_union tq
  have new : T ∪ Q ∈ feasible := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (Finset.union_subset te
      (fun _ h => (Finset.mem_sdiff.mp (qe h)).1)), ?_⟩
    right
    rw [unionMass, mul_add]
    change mass w loss = mass w (P (T ∪ Q)) - mass w (P T) at loss_eq
    change mass w Q = mass w F - mass w F' at q_eq
    change R * mass w F' ≤ mass w (ball B n F') at hu
    have hb : mass w (ball A n F) < R * mass w F := bad u
    have prior : mass w (P T) ≤ R * mass w T := by
      rcases budget with rfl | lt
      · simp [P, ball_empty, mass]
      · exact lt.le
    linarith only [hu, hb, paid, prior, loss_eq, congrArg (R * ·) q_eq]
  have upper := maximal _ new
  rw [Finset.card_union_of_disjoint tq] at upper
  have pos := Finset.card_pos.mpr (show Q.Nonempty from ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx'⟩⟩)
  omega

private theorem positive_cover (A : V → V → Prop) (S : Finset V) (n : ℕ) :
    ball A n (image A S) ⊆ (image A S ∩ S) ∪ ball A n (image A S \ S) := by
  let I := image A S ∩ S
  let E := image A S \ S
  have split : image A S ⊆ I ∪ E := by
    intro x hx
    by_cases hs : x ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx, hs⟩)
  exact cut_cover (fun i j (h : A i j) => h) split
    ((image_mono A (show I ⊆ S from Finset.inter_subset_right)).trans split) n

/-- Arc-minimal subset ball-budget law (`GrowthDeletion.ball_budget`). -/
theorem ball_budget {A : V → V → Prop} {n : ℕ} {R : ℝ} {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (bad : Fails A n R w) (least : ArcLeast A n R w) (S : Finset V) :
    mass w (ball A (n + 1) S \ S) ≤ R * mass w (image A S \ S) := by
  let I := image A S ∩ S
  let E := image A S \ S
  have cover := positive_cover A S n
  have budget : mass w (ball A n E \ I) ≤ R * mass w E := by
    rcases boundary_budget hw bad least S with he | hs
    · change E = ∅ at he
      simp [he, ball_empty, mass]
    · exact hs.le
  apply (mass_mono hw ?_).trans budget
  intro x hx
  obtain ⟨hit, outside⟩ := Finset.mem_sdiff.mp hx
  rw [ball_split] at hit
  have pos := (Finset.mem_union.mp hit).resolve_left outside
  have notI : x ∉ I := fun h => outside (Finset.mem_inter.mp h).2
  exact Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp (cover pos)).resolve_left notI, notI⟩

end BallsAndDeletion

section TwoLayerLift

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two-layer lift of a digraph on `V × Bool`: arcs into layer `false`
traverse positive walks of length at most `m`, while arcs into layer `true`
traverse positive walks of length at most `m - 1`. -/
def twoLayerLift (A : V → V → Prop) (m : ℕ) (x y : V × Bool) : Prop :=
  if y.2 then power A (m - 1) x.1 y.1 else power A m x.1 y.1

private theorem power_mono_radius {A : V → V → Prop} {k m : ℕ} (hkm : k ≤ m) {u v : V}
    (h : power A k u v) : power A m u v :=
  ⟨ball_time A hkm {u} h.1, h.2⟩

/-- On any 2m-free digraph, the two-layer lift is oriented (2-free). -/
theorem twoLayerLift_oriented {A : V → V → Prop} {m : ℕ}
    (free : ShortFree A (2 * m)) :
    IsOriented (twoLayerLift A m) := by
  apply IsOriented.of_asymmetric
  intro x y hxy hyx
  have h1 : power A m x.1 y.1 := by
    unfold twoLayerLift at hxy
    split at hxy
    · exact power_mono_radius (Nat.sub_le m 1) hxy
    · exact hxy
  have h2 : power A m y.1 x.1 := by
    unfold twoLayerLift at hyx
    split at hyx
    · exact power_mono_radius (Nat.sub_le m 1) hyx
    · exact hyx
  exact power_oriented free le_rfl x.1 y.1 h1 h2

private theorem ball_step_compose {A : V → V → Prop} {a b : ℕ} {u v x : V}
    (huv : v ∈ ball A a {u}) (hvx : x ∈ ball A b {v}) :
    x ∈ ball A (a + b) {u} := by
  rw [ball_add]
  exact ball_mono (fun _ _ h => h) (Finset.singleton_subset_iff.mpr huv) b hvx

/-- Weighted two-layer Seymour inequality on any 2m-free digraph: for every
nonnegative vertex weight `w` and layer ratio `γ ≥ 0`, a single vertex `v`
satisfies the weighted convex combination of radii `m` and `m - 1`. -/
theorem twoLayer_seymour [Nonempty V] {A : V → V → Prop} {m : ℕ} (hm : 1 ≤ m)
    (free : ShortFree A (2 * m)) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ∃ v : V,
      (mass w (ball A m {v}) - mass w {v}) +
        γ * (mass w (ball A (m - 1) {v}) - mass w {v}) ≤
      (mass w (ball A (2 * m) {v}) - mass w (ball A m {v})) +
        γ * (mass w (ball A (2 * m - 1) {v}) - mass w (ball A (m - 1) {v})) := by
  let w' : V × Bool → ℝ := fun p => if p.2 then γ * w p.1 else w p.1
  have hw' : ∀ p : V × Bool, 0 ≤ w' p := by
    rintro ⟨u, b⟩
    cases b
    · exact hw u
    · exact mul_nonneg hγ (hw u)
  obtain ⟨⟨v, b⟩, hv⟩ := weighted_seymour_nonneg (twoLayerLift A m)
    (twoLayerLift_oriented free) w' hw'
  have split_sum (S : Finset (V × Bool)) :
      ∑ p ∈ S, w' p =
        mass w (Finset.univ.filter (fun x : V => (x, false) ∈ S)) +
          γ * mass w (Finset.univ.filter (fun x : V => (x, true) ∈ S)) := by
    unfold mass
    calc
      ∑ p ∈ S, w' p = ∑ p : V × Bool, if p ∈ S then w' p else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ∑ x : V, ((if (x, false) ∈ S then w x else 0) +
            (if (x, true) ∈ S then γ * w x else 0)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        simp [w']
        ring
      _ = (∑ x ∈ Finset.univ.filter (fun x : V => (x, false) ∈ S), w x) +
            γ * (∑ x ∈ Finset.univ.filter (fun x : V => (x, true) ∈ S), w x) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, Finset.mul_sum]
  rw [split_sum, split_sum] at hv
  have first_false :
      Finset.univ.filter (fun x : V => (x, false) ∈ firstNeighbors (twoLayerLift A m) (v, b)) =
        ball A m {v} \ {v} := by
    ext x
    simp [mem_firstNeighbors, twoLayerLift, power]
  have first_true :
      Finset.univ.filter (fun x : V => (x, true) ∈ firstNeighbors (twoLayerLift A m) (v, b)) =
        ball A (m - 1) {v} \ {v} := by
    ext x
    simp [mem_firstNeighbors, twoLayerLift, power]
  have second_false :
      Finset.univ.filter (fun x : V => (x, false) ∈ secondNeighbors (twoLayerLift A m) (v, b)) ⊆
        ball A (2 * m) {v} \ ball A m {v} := by
    intro x hx
    obtain ⟨_, hnot, ⟨u, bu⟩, hvu, hux⟩ := mem_secondNeighbors.mp (Finset.mem_filter.mp hx).2
    have hvu' : power A m v u := by
      unfold twoLayerLift at hvu
      split at hvu
      · exact power_mono_radius (Nat.sub_le m 1) hvu
      · exact hvu
    have hux' : power A m u x := by
      simpa [twoLayerLift] using hux
    have hne : x ≠ v := by
      intro heq
      subst x
      exact power_oriented free le_rfl v u hvu' hux'
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, ?_⟩
    · rw [two_mul]
      exact ball_step_compose hvu'.1 hux'.1
    · intro hxm
      exact hnot (by simpa [twoLayerLift, power] using And.intro hxm hne)
  have second_true :
      Finset.univ.filter (fun x : V => (x, true) ∈ secondNeighbors (twoLayerLift A m) (v, b)) ⊆
        ball A (2 * m - 1) {v} \ ball A (m - 1) {v} := by
    intro x hx
    obtain ⟨_, hnot, ⟨u, bu⟩, hvu, hux⟩ := mem_secondNeighbors.mp (Finset.mem_filter.mp hx).2
    have hvu' : power A m v u := by
      unfold twoLayerLift at hvu
      split at hvu
      · exact power_mono_radius (Nat.sub_le m 1) hvu
      · exact hvu
    have hux' : power A (m - 1) u x := by
      simpa [twoLayerLift] using hux
    have hne : x ≠ v := by
      intro heq
      subst x
      exact power_oriented free le_rfl v u hvu' (power_mono_radius (Nat.sub_le m 1) hux')
    apply Finset.mem_sdiff.mpr
    refine ⟨?_, ?_⟩
    · rw [show 2 * m - 1 = m + (m - 1) by omega]
      exact ball_step_compose hvu'.1 hux'.1
    · intro hxm
      exact hnot (by simpa [twoLayerLift, power] using And.intro hxm hne)
  rw [first_false, first_true, mass_diff w (start_mem A m {v}),
    mass_diff w (start_mem A (m - 1) {v})] at hv
  have ub_false :
      mass w (Finset.univ.filter
        (fun x : V => (x, false) ∈ secondNeighbors (twoLayerLift A m) (v, b))) ≤
        mass w (ball A (2 * m) {v}) - mass w (ball A m {v}) :=
    (mass_mono hw second_false).trans_eq (mass_diff w (ball_time A (by omega) {v}))
  have ub_true :
      mass w (Finset.univ.filter
        (fun x : V => (x, true) ∈ secondNeighbors (twoLayerLift A m) (v, b))) ≤
        mass w (ball A (2 * m - 1) {v}) - mass w (ball A (m - 1) {v}) :=
    (mass_mono hw second_true).trans_eq (mass_diff w (ball_time A (by omega) {v}))
  refine ⟨v, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left ub_true hγ
  linarith only [hv, ub_false, hmul]

end TwoLayerLift

section Recurrence

private theorem chain_le {d : ℝ} (hd : 0 ≤ d) (E : ℕ → ℝ) (i h : ℕ)
    (step : ∀ k, i ≤ k → k < i + h → d * E (k + 1) ≤ E k) :
    d ^ h * E (i + h) ≤ E i := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.add_succ, pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (step (i + h) (by omega) (by omega)) (pow_nonneg hd _)).trans
      (ih (fun k lo hi => step k lo (by omega)))

/-- Core algebraic contradiction: with `γ = (d - 1) / (2 - d)`, the parity
term `E(2m - 1)` cancels identically against the two-layer Seymour inequality. -/
theorem twoLayer_shell_contradiction {m : ℕ} {d R : ℝ} (hm : 3 ≤ m)
    (hd1 : 1 < d) (hd2 : d < 2) (scale : (d - 1) * R = d)
    (cert : 2 * d ^ 2 - 4 * d + 4 ≤ d ^ m)
    (F : ℕ → ℝ) (mono : Monotone F)
    (first : F (2 * m - 1) - F 0 < R * (F 1 - F 0))
    (windows : ∀ k, F (k + (2 * m - 1)) - F k ≤ R * (F (k + 1) - F k))
    (lift :
      (F m - F 0) + ((d - 1) / (2 - d)) * (F (m - 1) - F 0) ≤
        (F (2 * m) - F m) + ((d - 1) / (2 - d)) * (F (2 * m - 1) - F (m - 1))) : False := by
  let E k := F (2 * m) - F k
  have hd0 : 0 ≤ d := by linarith
  have hdpos : 0 < d := by linarith
  have hp : 0 < d - 1 := by linarith
  have h2d : 0 < 2 - d := by linarith
  have row (X Y e : ℝ) : (d - 1) * (R * (X - Y) - (X - e)) = X + (d - 1) * e - d * Y := by
    linear_combination (X - Y) * scale
  have steps (k : ℕ) (hk : 1 ≤ k) : d * E (k + 1) ≤ E k := by
    have lim := mono (show 2 * m ≤ k + (2 * m - 1) by omega)
    have h : E k - 0 ≤ R * (E k - E (k + 1)) := by
      dsimp [E]
      linarith only [windows k, lim]
    have pay := mul_nonneg hp.le (sub_nonneg.mpr h)
    rw [row] at pay
    linarith only [pay]
  have head : d * E 1 < E 0 + (d - 1) * E (2 * m - 1) := by
    have h : E 0 - E (2 * m - 1) < R * (E 0 - E 1) := by
      dsimp [E]
      linarith only [first]
    have pay := mul_pos hp (sub_pos.mpr h)
    rw [row] at pay
    linarith only [pay]
  have ch := chain_le hd0 E 1 (m - 2) (fun k lo _ => steps k lo)
  rw [show 1 + (m - 2) = m - 1 by omega] at ch
  have join : d ^ (m - 1) * E (m - 1) < E 0 + (d - 1) * E (2 * m - 1) := by
    have pow_eq : d ^ (m - 1) = d * d ^ (m - 2) := by
      rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]
      ring
    calc
      d ^ (m - 1) * E (m - 1) = d * (d ^ (m - 2) * E (m - 1)) := by rw [pow_eq, mul_assoc]
      _ ≤ d * E 1 := mul_le_mul_of_nonneg_left ch hd0
      _ < E 0 + (d - 1) * E (2 * m - 1) := head
  have step_m : d * E m ≤ E (m - 1) := by
    simpa [show (m - 1) + 1 = m by omega] using steps (m - 1) (by omega)
  have liftE :
      (2 - d) * (E 0 - E m) + (d - 1) * (E 0 - E (m - 1)) ≤
        (2 - d) * E m + (d - 1) * (E (m - 1) - E (2 * m - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left lift h2d.le
    have hdiv : (2 - d) * ((d - 1) / (2 - d)) = d - 1 := mul_div_cancel₀ (d - 1) h2d.ne'
    dsimp [E]
    linear_combination hmul +
      ((F (2 * m - 1) - F (m - 1)) - (F (m - 1) - F 0)) * hdiv
  have bound1 : E 0 + (d - 1) * E (2 * m - 1) ≤ 2 * (2 - d) * E m + 2 * (d - 1) * E (m - 1) := by
    linarith only [liftE]
  have strict1 : d ^ (m - 1) * E (m - 1) < 2 * (2 - d) * E m + 2 * (d - 1) * E (m - 1) :=
    lt_of_lt_of_le join bound1
  have strict2 := mul_lt_mul_of_pos_left strict1 hdpos
  have pow_m : d * d ^ (m - 1) = d ^ m := by
    conv_rhs => rw [show m = (m - 1) + 1 by omega]
    rw [pow_succ, mul_comm]
  have hEm1 : 0 ≤ E (m - 1) := sub_nonneg.mpr (mono (by omega))
  have hcert := mul_le_mul_of_nonneg_right cert hEm1
  have hstep := mul_le_mul_of_nonneg_left step_m (show 0 ≤ 2 * (2 - d) by linarith)
  have hstrict3 : d ^ m * E (m - 1) <
      2 * (2 - d) * (d * E m) + 2 * d * (d - 1) * E (m - 1) := by
    linear_combination strict2 - E (m - 1) * pow_m
  have hident :
      2 * (2 - d) * E (m - 1) + 2 * d * (d - 1) * E (m - 1) =
        (2 * d ^ 2 - 4 * d + 4) * E (m - 1) := by ring
  linarith only [hstrict3, hcert, hstep, hident]

end Recurrence

section RootsAndDominance

/-- Defining polynomial equation of the two-layer even-q lift:
`2 d^2 - 4 d + 4 = d^m`. -/
def EvenLiftEq (m : ℕ) (d : ℝ) : Prop :=
  2 * d ^ 2 - 4 * d + 4 = d ^ m

/-- Defining polynomial equation of `AllQGrowth.lean` at even `q = 2m`:
`2 d^(m - 1) + (d - 1) = d^m * d^(m - 1)`. -/
def AllQEvenRootEq (m : ℕ) (d : ℝ) : Prop :=
  2 * d ^ (m - 1) + (d - 1) = d ^ m * d ^ (m - 1)

/-- Residual function whose unique root in `(1, 2)` determines the new growth factor. -/
def evenLiftRes (m : ℕ) (d : ℝ) : ℝ :=
  d ^ m - (2 * d ^ 2 - 4 * d + 4)

theorem evenLiftRes_strictMono {m : ℕ} (hm : 3 ≤ m) {a b : ℝ} (ha : 1 ≤ a) (hab : a < b) :
    evenLiftRes m a < evenLiftRes m b := by
  unfold evenLiftRes
  have ha0 : 0 ≤ a := by linarith
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpow : b ^ 3 - a ^ 3 ≤ b ^ m - a ^ m := by
    have hsplit_b : b ^ m = b ^ (m - 3) * b ^ 3 := by
      rw [← pow_add, show m - 3 + 3 = m by omega]
    have hsplit_a : a ^ m = a ^ (m - 3) * a ^ 3 := by
      rw [← pow_add, show m - 3 + 3 = m by omega]
    have h1 : 1 ≤ a ^ (m - 3) := one_le_pow₀ ha
    have h2 : a ^ (m - 3) ≤ b ^ (m - 3) := pow_le_pow_left₀ ha0 hab.le _
    have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha0 (by decide)
    have h4 : 0 < b ^ 3 := pow_pos (by linarith) 3
    rw [hsplit_b, hsplit_a]
    nlinarith
  have hquad : 0 < (b - a) * (b ^ 2 + a * b + a ^ 2 - 2 * a - 2 * b + 4) := by
    apply mul_pos hba
    nlinarith [sq_nonneg (a - 1), sq_nonneg (b - 1)]
  nlinarith

theorem evenLiftRoot_exists {m : ℕ} (hm : 3 ≤ m) :
    ∃ d : ℝ, 1 < d ∧ d < 2 ∧ EvenLiftEq m d := by
  have hcont : Continuous (evenLiftRes m) := by
    unfold evenLiftRes
    fun_prop
  have h1 : evenLiftRes m 1 = -1 := by
    unfold evenLiftRes
    norm_num
  have h2 : 0 < evenLiftRes m 2 := by
    unfold evenLiftRes
    have hp : (2 : ℝ) ^ 3 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    norm_num at hp
    linarith
  obtain ⟨d, hd, hroot⟩ := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc (evenLiftRes m 1) (evenLiftRes m 2) from
      ⟨by linarith, h2.le⟩)
  have hgt1 : 1 < d := lt_of_le_of_ne hd.1 (by rintro rfl; linarith)
  have hlt2 : d < 2 := lt_of_le_of_ne hd.2 (by rintro rfl; linarith)
  refine ⟨d, hgt1, hlt2, ?_⟩
  unfold EvenLiftEq
  unfold evenLiftRes at hroot
  linarith

/-- The unique root in `(1, 2)` of `2 d^2 - 4 d + 4 = d^m` for `m ≥ 3`. -/
def evenLiftRoot (m : ℕ) : ℝ :=
  if h : 3 ≤ m then (evenLiftRoot_exists h).choose else 3 / 2

theorem evenLiftRoot_spec {m : ℕ} (hm : 3 ≤ m) :
    1 < evenLiftRoot m ∧ evenLiftRoot m < 2 ∧ EvenLiftEq m (evenLiftRoot m) := by
  simpa only [evenLiftRoot, dite_eq_left hm] using (evenLiftRoot_exists hm).choose_spec

/-- The new weighted growth factor `R_new(2m) = d / (d - 1)` for even `q = 2m ≥ 6`. -/
def evenLiftCoeff (m : ℕ) : ℝ :=
  evenLiftRoot m / (evenLiftRoot m - 1)

theorem evenLiftCoeff_scale {m : ℕ} (hm : 3 ≤ m) :
    (evenLiftRoot m - 1) * evenLiftCoeff m = evenLiftRoot m := by
  unfold evenLiftCoeff
  field_simp [(sub_pos.mpr (evenLiftRoot_spec hm).1).ne']

/-- Helper for concrete lower bounds on `evenLiftCoeff m`: if `evenLiftRes m d > 0`
at some `d > 1`, then `evenLiftRoot m < d` and `d / (d - 1) < evenLiftCoeff m`. -/
theorem evenLiftCoeff_gt_of_res_pos {m : ℕ} (hm : 3 ≤ m) {d : ℝ} (hd1 : 1 < d)
    (hpos : 0 < evenLiftRes m d) : d / (d - 1) < evenLiftCoeff m := by
  have spec := evenLiftRoot_spec hm
  have hr0 : evenLiftRes m (evenLiftRoot m) = 0 := by
    unfold evenLiftRes
    have := spec.2.2
    unfold EvenLiftEq at this
    linarith
  have hlt : evenLiftRoot m < d := by
    by_contra! hge
    rcases lt_or_eq_of_le hge with h | rfl
    · have := evenLiftRes_strictMono hm hd1.le h
      linarith
    · linarith
  unfold evenLiftCoeff
  have h1 : 0 < evenLiftRoot m - 1 := sub_pos.mpr spec.1
  have h2 : 0 < d - 1 := sub_pos.mpr hd1
  rw [div_lt_div_iff₀ h2 h1]
  nlinarith

/-- Strict improvement over `AllQGrowth.lean` at EVERY even cutoff `q = 2m ≥ 6`:
for any root `d0 > 1` of `AllQEvenRootEq m d0`, `d0 / (d0 - 1) < evenLiftCoeff m`. -/
theorem evenLiftCoeff_gt_allQ {m : ℕ} (hm : 3 ≤ m) {d0 : ℝ}
    (hd0_1 : 1 < d0) (hd0_eq : AllQEvenRootEq m d0) :
    d0 / (d0 - 1) < evenLiftCoeff m := by
  unfold AllQEvenRootEq at hd0_eq
  have hpow_pos : 0 < d0 ^ (m - 1) := pow_pos (by linarith) _
  have hbound : 2 * d0 ^ (m - 1) * (d0 - 1) < 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm4
    · have hd0_lt : d0 < 1296 / 1000 := by
        by_contra! hge
        have h2 : (1296 / 1000 : ℝ) ^ 2 ≤ d0 ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
        have h3 : (1296 / 1000 : ℝ) ^ 3 ≤ d0 ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
        have h4 : (1296 / 1000 : ℝ) ^ 4 ≤ d0 ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
        have hfactor :
            (d0 ^ 5 - 2 * d0 ^ 2 - d0 + 1) -
              ((1296 / 1000 : ℝ) ^ 5 - 2 * (1296 / 1000 : ℝ) ^ 2 - (1296 / 1000 : ℝ) + 1) =
            (d0 - 1296 / 1000) *
              (d0 ^ 4 + (1296 / 1000) * d0 ^ 3 + (1296 / 1000) ^ 2 * d0 ^ 2 +
                (1296 / 1000) ^ 3 * d0 + (1296 / 1000) ^ 4 - 2 * d0 - 2 * (1296 / 1000) - 1) := by
          ring
        have hpos_fac :
            0 ≤ d0 ^ 4 + (1296 / 1000) * d0 ^ 3 + (1296 / 1000) ^ 2 * d0 ^ 2 +
              (1296 / 1000) ^ 3 * d0 + (1296 / 1000) ^ 4 - 2 * d0 - 2 * (1296 / 1000) - 1 := by
          norm_num at hge h2 h3 h4 ⊢
          nlinarith
        have hval : (0 : ℝ) <
            (1296 / 1000 : ℝ) ^ 5 - 2 * (1296 / 1000 : ℝ) ^ 2 - (1296 / 1000 : ℝ) + 1 := by
          norm_num
        have hprod := mul_nonneg (sub_nonneg.mpr hge) hpos_fac
        have h5 : d0 ^ 3 * d0 ^ (3 - 1) = d0 ^ 5 := by norm_num; ring
        have h2eq : d0 ^ (3 - 1) = d0 ^ 2 := by norm_num
        rw [h5, h2eq] at hd0_eq
        linarith
      have hd0_sq : d0 ^ 2 < (1296 / 1000 : ℝ) ^ 2 := by nlinarith
      have h2eq : d0 ^ (3 - 1) = d0 ^ 2 := by norm_num
      rw [h2eq]
      nlinarith
    · have hm4' : 4 ≤ m := by omega
      have hd0_lt : d0 < 121 / 100 := by
        by_contra! hge
        have hge4 : d0 ^ 4 ≤ d0 ^ m := pow_le_pow_right₀ hd0_1.le hm4'
        have hge3 : d0 ^ 3 ≤ d0 ^ (m - 1) := pow_le_pow_right₀ hd0_1.le (by omega)
        have h1 : (d0 ^ 4 - 2) * d0 ^ 3 ≤ (d0 ^ m - 2) * d0 ^ (m - 1) := by
          have hpos4 : 0 ≤ d0 ^ 4 - 2 := by
            have : (121 / 100 : ℝ) ^ 4 ≤ d0 ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
            norm_num at this
            linarith
          exact mul_le_mul (by linarith) hge3 (by positivity) (by linarith)
        have h2 : d0 - 1 < (d0 ^ 4 - 2) * d0 ^ 3 := by
          have hfac :
              (d0 ^ 4 - 2) * d0 ^ 3 - (d0 - 1) -
                (((121 / 100 : ℝ) ^ 4 - 2) * (121 / 100 : ℝ) ^ 3 - ((121 / 100 : ℝ) - 1)) =
              (d0 - 121 / 100) *
                (d0 ^ 6 + (121 / 100) * d0 ^ 5 + (121 / 100) ^ 2 * d0 ^ 4 +
                  (121 / 100) ^ 3 * d0 ^ 3 + ((121 / 100) ^ 4 - 2) * d0 ^ 2 +
                  ((121 / 100) ^ 5 - 2 * (121 / 100)) * d0 +
                  ((121 / 100) ^ 6 - 2 * (121 / 100) ^ 2 - 1)) := by
            ring
          have hge2 : (121 / 100 : ℝ) ^ 2 ≤ d0 ^ 2 := pow_le_pow_left₀ (by norm_num) hge 2
          have hge3' : (121 / 100 : ℝ) ^ 3 ≤ d0 ^ 3 := pow_le_pow_left₀ (by norm_num) hge 3
          have hge4' : (121 / 100 : ℝ) ^ 4 ≤ d0 ^ 4 := pow_le_pow_left₀ (by norm_num) hge 4
          have hge5' : (121 / 100 : ℝ) ^ 5 ≤ d0 ^ 5 := pow_le_pow_left₀ (by norm_num) hge 5
          have hge6' : (121 / 100 : ℝ) ^ 6 ≤ d0 ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
          have hbig :
              0 ≤ d0 ^ 6 + (121 / 100) * d0 ^ 5 + (121 / 100) ^ 2 * d0 ^ 4 +
                (121 / 100) ^ 3 * d0 ^ 3 + ((121 / 100) ^ 4 - 2) * d0 ^ 2 +
                ((121 / 100) ^ 5 - 2 * (121 / 100)) * d0 +
                ((121 / 100) ^ 6 - 2 * (121 / 100) ^ 2 - 1) := by
            norm_num at hge hge2 hge3' hge4' hge5' hge6' ⊢
            linarith
          have hval : (0 : ℝ) <
              ((121 / 100 : ℝ) ^ 4 - 2) * (121 / 100 : ℝ) ^ 3 - ((121 / 100 : ℝ) - 1) := by
            norm_num
          have hprod := mul_nonneg (sub_nonneg.mpr hge) hbig
          linarith
        linarith
      have hgt1 : 1 < d0 ^ (m - 1) := one_lt_pow₀ hd0_1 (by omega)
      have hdm : d0 ^ m < d0 + 1 := by
        have hlt_prod : d0 ^ m * d0 ^ (m - 1) < (d0 + 1) * d0 ^ (m - 1) := by nlinarith
        exact lt_of_mul_lt_mul_right hlt_prod hpow_pos.le
      have hdm1 : d0 ^ (m - 1) < 2 := by
        have hsplit : d0 ^ m = d0 * d0 ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        nlinarith
      nlinarith
  have hres_pos : 0 < evenLiftRes m d0 := by
    unfold evenLiftRes
    have hmul : d0 ^ (m - 1) * (d0 ^ m - (2 * d0 ^ 2 - 4 * d0 + 4)) =
        (d0 - 1) * (1 - 2 * d0 ^ (m - 1) * (d0 - 1)) := by
      linear_combination -hd0_eq
    have hrhs : 0 < (d0 - 1) * (1 - 2 * d0 ^ (m - 1) * (d0 - 1)) :=
      mul_pos (sub_pos.mpr hd0_1) (sub_pos.mpr hbound)
    nlinarith
  exact evenLiftCoeff_gt_of_res_pos hm hd0_1 hres_pos

end RootsAndDominance

section MainTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem positive_ball_local {A : V → V → Prop} {n q : ℕ} (free : ShortFree A q)
    (hn : n < q) (v : V) :
    ball A (n + 1) {v} \ {v} = ball A n (image A {v}) := by
  rw [ball_split]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  by_cases eq : x = v
  · subst x
    exact iff_of_false (fun h => h.2 rfl) (free v n hn)
  · simp [eq]

private theorem boundary_step_local (A : V → V → Prop) (S : Finset V) (k : ℕ) :
    image A (ball A k S) \ ball A k S = ball A (k + 1) S \ ball A k S := by
  ext x
  simp only [ball, Finset.mem_sdiff, Finset.mem_union]
  tauto

/-- Main weighted ball-growth theorem for all even cutoffs `q = 2m ≥ 6`,
strictly improving `AllQGrowth` for every `m ≥ 3`. -/
theorem even_two_layer_ball [Nonempty V] {A : V → V → Prop} {m : ℕ} (hm : 3 ≤ m)
    (free : ShortFree A (2 * m)) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u, evenLiftCoeff m * mass w (image A {u}) ≤ mass w (ball A (2 * m - 1) {u} \ {u}) := by
  have spec := evenLiftRoot_spec hm
  set d := evenLiftRoot m
  set R := evenLiftCoeff m
  have hγ : 0 ≤ (d - 1) / (2 - d) := div_nonneg (by linarith [spec.1]) (by linarith [spec.2.1])
  by_contra! bad
  have initial : Fails A (2 * m - 2) R w := by
    intro u
    have hball := positive_ball_local free (show 2 * m - 2 < 2 * m by omega) u
    rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega] at hball
    rw [← hball]
    exact bad u
  obtain ⟨B, sub, allBad, least⟩ := minimal_subgraph initial
  have freeB := free.mono sub
  obtain ⟨v, lift⟩ := twoLayer_seymour (by omega) freeB w hw hγ
  let F k := mass w (ball B k {v})
  have mono : Monotone F := fun i j h => mass_mono hw (ball_time B h {v})
  have radius (k j : ℕ) : mass w (ball B (k + j) {v} \ ball B k {v}) = F (k + j) - F k :=
    mass_diff w (ball_time B (by omega) _)
  have unit : mass w (image B {v}) = F 1 - F 0 := by
    rw [← radius 0 1]
    exact congrArg (mass w) (positive_ball_local freeB (show 0 < 2 * m by omega) v).symm
  have first : F (2 * m - 1) - F 0 < R * (F 1 - F 0) := by
    have hbad := allBad v
    have hball := positive_ball_local freeB (show 2 * m - 2 < 2 * m by omega) v
    rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega] at hball
    rw [← hball, unit, mass_diff w (start_mem B (2 * m - 1) {v})] at hbad
    exact hbad
  have windows : ∀ k, F (k + (2 * m - 1)) - F k ≤ R * (F (k + 1) - F k) := by
    intro k
    have h := ball_budget hw allBad least (ball B k {v})
    rw [show 2 * m - 2 + 1 = 2 * m - 1 by omega] at h
    rw [← ball_add, boundary_step_local, radius, mass_diff w (ball_step B k {v})] at h
    exact h
  exact twoLayer_shell_contradiction hm spec.1 spec.2.1 (evenLiftCoeff_scale hm)
    spec.2.2.le F mono first windows lift

/-- Concrete certified lower bounds at q = 6, 8, 10, 12. -/
theorem evenLiftCoeff_q6_gt : (43829 / 10000 : ℝ) < evenLiftCoeff 3 := by
  have h := evenLiftCoeff_gt_of_res_pos (m := 3) (by decide) (d := 12956 / 10000)
    (by norm_num) (by unfold evenLiftRes; norm_num)
  linarith [show (43829 / 10000 : ℝ) < (12956 / 10000 : ℝ) / ((12956 / 10000 : ℝ) - 1) by norm_num]

theorem evenLiftCoeff_q8_gt : (59739 / 10000 : ℝ) < evenLiftCoeff 4 := by
  have h := evenLiftCoeff_gt_of_res_pos (m := 4) (by decide) (d := 1201046 / 1000000)
    (by norm_num) (by unfold evenLiftRes; norm_num)
  linarith [show (59739 / 10000 : ℝ) < (1201046 / 1000000 : ℝ) / ((1201046 / 1000000 : ℝ) - 1) by norm_num]

theorem evenLiftCoeff_q10_gt : (74891 / 10000 : ℝ) < evenLiftCoeff 5 := by
  have h := evenLiftCoeff_gt_of_res_pos (m := 5) (by decide) (d := 1154104 / 1000000)
    (by norm_num) (by unfold evenLiftRes; norm_num)
  linarith [show (74891 / 10000 : ℝ) < (1154104 / 1000000 : ℝ) / ((1154104 / 1000000 : ℝ) - 1) by norm_num]

theorem evenLiftCoeff_q12_gt : (89754 / 10000 : ℝ) < evenLiftCoeff 6 := by
  have h := evenLiftCoeff_gt_of_res_pos (m := 6) (by decide) (d := 1125385 / 1000000)
    (by norm_num) (by unfold evenLiftRes; norm_num)
  linarith [show (89754 / 10000 : ℝ) < (1125385 / 1000000 : ℝ) / ((1125385 / 1000000 : ℝ) - 1) by norm_num]

end MainTheorems

end
end LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth

/-- info: 'LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.even_two_layer_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.even_two_layer_ball

/-- info: 'LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_gt_allQ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_gt_allQ

/-- info: 'LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_q6_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_q6_gt

/-- info: 'LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_q8_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Breakthroughs20261207.TwoLayerEvenGrowth.evenLiftCoeff_q8_gt

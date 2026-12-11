import checkpoints.direct_capstone.DirectCH.PairedCuts

/-! # Coupling the two weights by directed walks

The row player selects an allowed pair of endpoints. The column player
selects one of the two constraints at one vertex. An equilibrium giving
a nonnegative payoff yields a single distribution with the two prescribed
bounds on the head and tail marginals.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone

open Finset
noncomputable section
namespace Endpoint

open BR.FiniteDual

variable {I J V : Type*} [Fintype I] [Fintype J] [Fintype V]

/-- Rectangular minimax with arbitrary nonnegative prices. Replicate the
matrix on a product type and then sum out each unused coordinate. -/
theorem minimax [Nonempty I] [Nonempty J] (M : I → J → ℝ) :
    (∀ x : J → ℝ, (∀ j, 0 ≤ x j) → ∃ i, 0 ≤ ∑ j, M i j * x j) ↔
    ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ j, 0 ≤ ∑ i, p i * M i j := by
  classical
  constructor
  · intro test
    let A := fun a b : I × J => M a.1 b.2
    have no : ¬ ∃ z ∈ BR.FiniteDual.simplex, ∀ a, row A z a < 0 := by
      rintro ⟨z, hz, bad⟩
      obtain ⟨i, hi⟩ := test (fun j => ∑ k, z (k,j)) (fun j => sum_nonneg fun k _ => hz.1 _)
      have h := bad (i, Classical.arbitrary J)
      rw [row, Fintype.sum_prod_type, sum_comm] at h
      simp only [A, ← mul_sum] at h
      exact hi.not_gt h
    obtain ⟨z, hz, good⟩ := fair_of_no_bad A no
    refine ⟨fun i => ∑ j, z (i,j), fun i => sum_nonneg fun j _ => hz.1 _, ?_, ?_⟩
    · rw [← hz.2, Fintype.sum_prod_type]
    · intro j
      have h := good (Classical.arbitrary I, j)
      rw [col, Fintype.sum_prod_type] at h
      simpa only [A, ← sum_mul] using h
  · rintro ⟨p, hp, h1, h⟩ x hx
    by_contra! bad
    obtain ⟨a, ha, hpa⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ i, p i) ≠ 0 by rw [h1]; norm_num)
    have hn : (∑ i, p i * ∑ j, M i j * x j) < 0 :=
      sum_neg' (fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp i) (bad i).le)
        ⟨a, ha, mul_neg_of_pos_of_neg ((hp a).lt_of_ne hpa.symm) (bad a)⟩
    simp only [mul_sum, ← mul_assoc] at hn
    rw [sum_comm] at hn
    simp only [← sum_mul] at hn
    exact hn.not_ge (sum_nonneg fun j _ => mul_nonneg (h j) (hx j))

variable [DecidableEq V]

/-- Push a distribution on the allowed moves to their heads or tails. -/
def marginal (f : I → V) (z : I → ℝ) (i : V) : ℝ :=
  ∑ a, if f a = i then z a else 0

omit [Fintype V] in
lemma marginal_nonneg (f : I → V) {z : I → ℝ} (hz : ∀ a, 0 ≤ z a) (i : V) :
    0 ≤ marginal f z i := by
  unfold marginal
  exact sum_nonneg fun a _ => by split <;> [exact hz a; exact le_rfl]

lemma marginal_sum (f : I → V) (z : I → ℝ) : ∑ i, marginal f z i = ∑ a, z a := by
  unfold marginal
  rw [sum_comm]
  simp

lemma marginal_eval (f : I → V) (z : I → ℝ) (g : V → ℝ) :
    ∑ i, marginal f z i * g i = ∑ a, z a * g (f a) := by
  unfold marginal
  simp only [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The head is charged its outgoing load and the tail its incoming load. -/
def Test (D : V → V → Prop) [DecidableRel D] (q : ℕ) (s t : I → V) : Prop :=
  ∀ r w : V → ℝ, (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
    ∃ a, r (t a) + (q : ℝ) * (∑ j ∈ outN D (t a), w j) +
      (w (s a) + (q : ℝ) * (∑ i ∈ inN D (s a), r i)) ≤ (∑ i, r i) + ∑ j, w j

/-- A common distribution on the allowed endpoint pairs. -/
def Coupling (D : V → V → Prop) [DecidableRel D] (q : ℕ) (s t : I → V) : Prop :=
  ∃ z : I → ℝ, (∀ a, 0 ≤ z a) ∧ ∑ a, z a = 1 ∧
    (∀ i, marginal t z i + (q : ℝ) * (∑ j ∈ outN D i, marginal s z j) ≤ 1) ∧
    (∀ j, marginal s z j + (q : ℝ) * (∑ i ∈ inN D j, marginal t z i) ≤ 1)

open DegreeProduct

private def matrix (D : V → V → Prop) [DecidableRel D] (q : ℕ) (s t : I → V)
    (a : I) (u : V ⊕ V) : ℝ :=
  gap D q (.inl (t a)) u + gap D q (.inr (s a)) u

omit [Fintype I] in
private lemma matrix_row (D : V → V → Prop) [DecidableRel D] (q : ℕ) (s t : I → V)
    (a : I) (x : V ⊕ V → ℝ) :
    (∑ u, matrix D q s t a u * x u) =
      ((∑ i, x (.inl i)) - x (.inl (t a)) - (q : ℝ) * ∑ j ∈ outN D (t a), x (.inr j)) +
      ((∑ j, x (.inr j)) - x (.inr (s a)) - (q : ℝ) * ∑ i ∈ inN D (s a), x (.inl i)) := by
  simp only [matrix, add_mul, sum_add_distrib]
  exact congrArg₂ (· + ·) (gap_left D q x (t a)) (gap_right D q x (s a))

private lemma matrix_col (D : V → V → Prop) [DecidableRel D] (q : ℕ) (s t : I → V)
    (z : I → ℝ) (u : V ⊕ V) :
    (∑ a, z a * matrix D q s t a u) =
      row (gap D q) (Sum.elim (marginal t z) (marginal s z)) u := by
  rw [← gap_transpose, col, Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, matrix, mul_add, sum_add_distrib]
  exact (congrArg₂ (· + ·) (marginal_eval t z (fun i => gap D q (.inl i) u))
    (marginal_eval s z (fun j => gap D q (.inr j) u))).symm

/-- Exact equivalence of the pointwise price test and a single coupling
working for all constraints. The two endpoint maps can come from any walks. -/
theorem test_iff_coupling [Nonempty V] [Nonempty I] (D : V → V → Prop) [DecidableRel D]
    (q : ℕ) (s t : I → V) : Test D q s t ↔ Coupling D q s t := by
  have rows : Test D q s t ↔
      ∀ x : V ⊕ V → ℝ, (∀ u, 0 ≤ x u) → ∃ a, 0 ≤ ∑ u, matrix D q s t a u * x u := by
    constructor
    · intro h x hx
      obtain ⟨a, ha⟩ := h (fun i => x (.inl i)) (fun j => x (.inr j)) (fun _ => hx _) (fun _ => hx _)
      refine ⟨a, ?_⟩
      rw [matrix_row]
      linarith
    · intro h r w hr hw
      obtain ⟨a, ha⟩ := h (Sum.elim r w) (by intro u; cases u <;> [apply hr; apply hw])
      rw [matrix_row] at ha
      simp only [Sum.elim_inl, Sum.elim_inr] at ha
      exact ⟨a, by linarith⟩
  rw [rows, minimax]
  constructor
  · rintro ⟨z, hz, hz1, good⟩
    refine ⟨z, hz, hz1, ?_, ?_⟩
    · intro i
      have h := good (.inl i)
      rw [matrix_col, gap_left] at h
      simp only [Sum.elim_inl, Sum.elim_inr, marginal_sum, hz1] at h
      linarith
    · intro j
      have h := good (.inr j)
      rw [matrix_col, gap_right] at h
      simp only [Sum.elim_inl, Sum.elim_inr, marginal_sum, hz1] at h
      linarith
  · rintro ⟨z, hz, hz1, ho, hi⟩
    refine ⟨z, hz, hz1, fun u => ?_⟩
    rw [matrix_col]
    cases u with
    | inl i =>
      rw [gap_left]
      simp only [Sum.elim_inl, Sum.elim_inr, marginal_sum, hz1]
      linarith [ho i]
    | inr j =>
      rw [gap_right]
      simp only [Sum.elim_inl, Sum.elim_inr, marginal_sum, hz1]
      linarith [hi j]

theorem Coupling.degreeProduct {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {s t : I → V} (h : Coupling D q s t) (hm : 2 ≤ Fintype.card V) : DegreeProduct D q := by
  obtain ⟨z, hz, hz1, ho, hi⟩ := h
  apply DegreeProduct.of_certificate hm (marginal t z) (marginal s z)
    (marginal_nonneg t hz) (marginal_nonneg s hz)
  · rw [marginal_sum, marginal_sum, hz1]; norm_num
  · rw [marginal_sum, hz1]; exact ho
  · rw [marginal_sum, hz1]; exact hi

end Endpoint

variable {V : Type*} {q : ℕ} {D : V → V → Prop}

/-- An arc is separated in the reverse direction by q-freeness.
For q = 3 this forbids an overlap between the two charged neighborhoods. -/
theorem arc_no_short_return (hf : IsQFree D q) {s t x y : V}
    (ha : D s t) (hx : D t x) (hy : D y s) {k : ℕ} (hk : k + 3 ≤ q) :
    ¬ hasWalk D k x y := by
  intro hw
  have back : hasWalk D 3 y x := ⟨s, hy, t, ha, x, hx, rfl⟩
  exact hf (k + 3) (by omega) hk x (hasWalk_append hw back)

/-- The separation at an arc is also sufficient for freeness once
loops and two-cycles have been excluded. -/
theorem free_of_arc_separation (hloop : ∀ i, ¬ D i i)
    (hasym : ∀ ⦃i j⦄, D i j → ¬ D j i)
    (h : ∀ s t x y, D s t → D t x → D y s →
      ∀ k, k + 3 ≤ q → ¬ hasWalk D k x y) : IsQFree D q := by
  rintro (_ | _ | _ | k) hk hkq y hw
  · omega
  · obtain ⟨s, hys, he⟩ := hw
    exact hloop y ((show s = y from he) ▸ hys)
  · obtain ⟨s, hys, t, hst, he⟩ := hw
    exact hasym hys ((show t = y from he) ▸ hst)
  · obtain ⟨s, hys, t, hst, x, htx, hw⟩ := hw
    exact h s t x y hst htx hys k hkq hw

variable [Fintype V]

/-- A pair of prices is tested on a single directed arc. -/
def ArcTest (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∀ r w : V → ℝ, (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
    ∃ s t, D s t ∧
      r t + (q : ℝ) * (∑ j ∈ outN D t, w j) +
      (w s + (q : ℝ) * (∑ i ∈ inN D s, r i)) ≤ (∑ i, r i) + ∑ j, w j

/-- The two prices need only be tested on actual arcs. Each pair of
constraints can then be paid using the marginals of one arc distribution. -/
theorem arcTest_iff_coupling [DecidableEq V] [Nonempty V] (D : V → V → Prop)
    [DecidableRel D] (q : ℕ) (he : ∃ s t, D s t) :
    ArcTest D q ↔ Endpoint.Coupling D q
      (fun a : {e : V × V // D e.1 e.2} => a.1.1) (fun a => a.1.2) := by
  obtain ⟨s, t, hst⟩ := he
  let _ : Nonempty {e : V × V // D e.1 e.2} := ⟨⟨(s, t), hst⟩⟩
  rw [← Endpoint.test_iff_coupling]
  constructor
  · intro h r w hr hw
    obtain ⟨a, b, hab, hle⟩ := h r w hr hw
    exact ⟨⟨(a, b), hab⟩, hle⟩
  · intro h r w hr hw
    obtain ⟨a, ha⟩ := h r w hr hw
    exact ⟨a.1.1, a.1.2, a.2, ha⟩

theorem ArcTest.degreeProduct [DecidableEq V] [DecidableRel D] (h : ArcTest D q)
    (hm : 2 ≤ Fintype.card V) : DegreeProduct D q := by
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨s, t, hst, _⟩ := h (fun _ => 0) (fun _ => 0) (fun _ => le_rfl) (fun _ => le_rfl)
  exact ((arcTest_iff_coupling D q ⟨s, t, hst⟩).mp h).degreeProduct hm

theorem DegreeProduct.subgraph {E : V → V → Prop} [DecidableRel D] [DecidableRel E]
    (sub : ∀ i j, D i j → E i j) (h : DegreeProduct E q) : DegreeProduct D q := by
  intro w r hw hr
  obtain ⟨i, j, hij⟩ := h w r hw hr
  have out : outN D i ⊆ outN E i := fun a ha => mem_outN.mpr (sub i a (mem_outN.mp ha))
  have ins : inN D j ⊆ inN E j := fun b hb => mem_inN.mpr (sub b j (mem_inN.mp hb))
  have h1 := sum_le_sum_of_subset_of_nonneg out (fun a _ _ => (hw a).le)
  have h2 := sum_le_sum_of_subset_of_nonneg ins (fun b _ _ => (hr b).le)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  exact ⟨i, j, le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hq)
    (mul_le_mul_of_nonneg_left h2 hq) (mul_nonneg hq (sum_nonneg fun b _ => (hr b).le))
    (mul_nonneg hq (sum_nonneg fun a _ => (hw a).le))) hij⟩

/-- Completion is essential here. The price test itself need not descend
to a subgraph, since the selected arc might have just been erased. -/
theorem literal_CH_of_maximal_arcTest
    (h : ∀ q m : ℕ, 3 ≤ q → q < m → ∀ D : Fin m → Fin m → Prop, ∀ [DecidableRel D],
      IsQFree D q → ShortReturnComplete D q → ArcTest D q) :
    CH.CaccettaHaggkvistConjecture := by
  classical
  apply literal_CH_of_degreeProduct
  intro q m hq hm D _ hf
  obtain ⟨E, sub, he, hc⟩ := exists_shortReturnComplete D hf
  exact DegreeProduct.subgraph sub ((h q m hq hm E he hc).degreeProduct
    (by rw [Fintype.card_fin]; omega))

/-- Distant endpoints are exactly the ordered pairs for which adding
s → t does not already have a return walk of length below q. -/
def Distant (D : V → V → Prop) (q : ℕ) (s t : V) : Prop :=
  ¬ ∃ k < q, hasWalk D k t s

omit [Fintype V] in
lemma distant_of_arc (hf : IsQFree D q) {s t : V} (hst : D s t) : Distant D q s t := by
  rintro ⟨k, hk, h⟩
  exact hf (k + 1) (by omega) hk s ⟨t, hst, h⟩

omit [Fintype V] in
lemma distant_iff_arc (hf : IsQFree D q) (hc : ShortReturnComplete D q) (s t : V) :
    Distant D q s t ↔ D s t :=
  ⟨fun h => (hc t s).resolve_right h, distant_of_arc hf⟩

/-- The price inequality before maximal completion. The two endpoints
may be a nonedge, but the distance from t to s must be at least q. -/
def DistanceTest (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop :=
  ∀ r w : V → ℝ, (∀ i, 0 ≤ r i) → (∀ i, 0 ≤ w i) →
    ∃ s t, Distant D q s t ∧
      r t + (q : ℝ) * (∑ j ∈ outN D t, w j) +
      (w s + (q : ℝ) * (∑ i ∈ inN D s, r i)) ≤ (∑ i, r i) + ∑ j, w j

theorem DistanceTest.subgraph {E : V → V → Prop} [DecidableRel D] [DecidableRel E]
    (sub : ∀ i j, D i j → E i j) (h : DistanceTest E q) : DistanceTest D q := by
  intro r w hr hw
  obtain ⟨s, t, hst, he⟩ := h r w hr hw
  have far : Distant D q s t := by
    rintro ⟨k, hk, hwalk⟩
    exact hst ⟨k, hk, hasWalk_mono sub hwalk⟩
  have out : outN D t ⊆ outN E t := fun a ha => mem_outN.mpr (sub t a (mem_outN.mp ha))
  have ins : inN D s ⊆ inN E s := fun b hb => mem_inN.mpr (sub b s (mem_inN.mp hb))
  have le₁ := sum_le_sum_of_subset_of_nonneg out (fun a _ _ => hw a)
  have le₂ := sum_le_sum_of_subset_of_nonneg ins (fun b _ _ => hr b)
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  refine ⟨s, t, far, ?_⟩
  linarith only [he, mul_le_mul_of_nonneg_left le₁ hq, mul_le_mul_of_nonneg_left le₂ hq]

theorem distanceTest_iff_arcTest [DecidableRel D] (hf : IsQFree D q)
    (hc : ShortReturnComplete D q) : DistanceTest D q ↔ ArcTest D q := by
  simp only [DistanceTest, ArcTest, distant_iff_arc hf hc]

/-- Equivalence on one fixed vertex set, with no increase in the order. -/
theorem maximal_arcTest_iff_distanceTest (V : Type*) [Fintype V] (q : ℕ) :
    (∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D q → ShortReturnComplete D q → ArcTest D q) ↔
    (∀ D : V → V → Prop, ∀ [DecidableRel D], IsQFree D q → DistanceTest D q) := by
  classical
  constructor
  · intro h D _ hf
    obtain ⟨E, sub, he, hc⟩ := exists_shortReturnComplete D hf
    exact DistanceTest.subgraph sub ((distanceTest_iff_arcTest he hc).mpr (h E he hc))
  · intro h D _ hf hc
    exact (distanceTest_iff_arcTest hf hc).mp (h D hf)

/-- Having both one-sided overloads in the same graph is already
incompatible with the distance estimate, independently of minimax. -/
theorem DistanceTest.degreeProduct [DecidableRel D] (hm : 2 ≤ Fintype.card V)
    (h : DistanceTest D q) : DegreeProduct D q := by
  by_contra bad
  obtain ⟨w, r, hw, hr, ho, hi⟩ := (DegreeProduct.fail_iff_linear hm).mp bad
  obtain ⟨s, t, _, he⟩ := h r w (fun i => (hr i).le) (fun i => (hw i).le)
  exact he.not_gt (add_lt_add (ho t) (hi s))

/-- A direct, combinatorial sufficient condition for the arc test. There
are more than qd arcs with distinct heads and distinct tails. At most d
of the tails are successors of any vertex, and at most d of the heads are
predecessors of any vertex. Uniform mass on the list is a certificate. -/
theorem arcTest_of_packing [DecidableEq V] [Nonempty V] [DecidableRel D]
    {I : Type*} [Fintype I] {d : ℕ} (hsize : q * d < Fintype.card I)
    (s t : I → V) (hs : Function.Injective s) (ht : Function.Injective t)
    (ha : ∀ i, D (s i) (t i))
    (ho : ∀ v, (univ.filter fun i => D v (s i)).card ≤ d)
    (hi : ∀ v, (univ.filter fun i => D (t i) v).card ≤ d) : ArcTest D q := by
  classical
  let _ : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let m := (Fintype.card I : ℝ)
  have hm : 0 < m := by unfold m; exact_mod_cast Fintype.card_pos
  let z := fun _ : I => m⁻¹
  have hz : ∑ i, z i = 1 := by
    simp only [z, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm.ne'
  have bound (f : I → V) (hf : Function.Injective f) (v : V) :
      Endpoint.marginal f z v ≤ m⁻¹ := by
    by_cases hv : ∃ i, f i = v
    · obtain ⟨i, rfl⟩ := hv
      simp [Endpoint.marginal, hf.eq_iff, z]
    · push Not at hv
      simpa [Endpoint.marginal, hv] using (inv_pos.mpr hm).le
  have count (f : I → V) (A : Finset V) (hc : (univ.filter fun i => f i ∈ A).card ≤ d) :
      (∑ a ∈ A, Endpoint.marginal f z a) ≤ d * m⁻¹ := by
    have h := Endpoint.marginal_eval f z (fun a => if a ∈ A then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter] at h
    rw [h, show (∑ i ∈ univ.filter (fun i => f i ∈ A), z i) =
        ((univ.filter fun i => f i ∈ A).card : ℝ) * m⁻¹ by simp [z]]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (inv_pos.mpr hm).le
  have pay : m⁻¹ + (q : ℝ) * (d * m⁻¹) ≤ 1 := by
    have h : (1 : ℝ) + q * (d : ℝ) ≤ m := by
      unfold m
      exact_mod_cast (by omega : 1 + q * d ≤ Fintype.card I)
    simpa only [add_mul, one_mul, mul_assoc, mul_inv_cancel₀ hm.ne'] using
      mul_le_mul_of_nonneg_right h (inv_pos.mpr hm).le
  have coup : Endpoint.Coupling D q s t := by
    refine ⟨z, fun _ => (inv_pos.mpr hm).le, hz, ?_, ?_⟩
    · intro i
      have he : (univ.filter fun a => s a ∈ outN D i).card ≤ d := by
        simpa only [mem_outN] using ho i
      exact (add_le_add (bound t ht i)
        (mul_le_mul_of_nonneg_left (count s _ he) (Nat.cast_nonneg q))).trans pay
    · intro j
      have he : (univ.filter fun a => t a ∈ inN D j).card ≤ d := by
        simpa only [mem_inN] using hi j
      exact (add_le_add (bound s hs j)
        (mul_le_mul_of_nonneg_left (count t _ he) (Nat.cast_nonneg q))).trans pay
  intro r w hr hw
  obtain ⟨i, h⟩ := (Endpoint.test_iff_coupling D q s t).mpr coup r w hr hw
  exact ⟨s i, t i, ha i, h⟩

end

end LeanCH.DirectCapstone

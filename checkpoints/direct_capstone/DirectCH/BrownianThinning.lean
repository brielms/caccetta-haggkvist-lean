import checkpoints.direct_capstone.DirectCH.NonedgeThinning
import checkpoints.direct_capstone.DirectCH.ArcCoupling

/-! # Unit-capped nonedge thinning on bipartite orientations

The Brownian bridge kernel gives a finite sum of squares for nested
threshold sets of column hits. Subtracting the actual common hits leaves
coefficients in the unit interval. Two opposite row laws chosen by
minimax give explicit thinning weights on the two independent sides.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone

open Finset
noncomputable section

namespace Brownian

variable {I J : Type*} [Fintype I] [Fintype J]

private lemma layer_bound (x : J → ℝ) (t : ℝ) (n : ℕ) (r : J → ℝ) (l : ℝ)
    (hl : 0 ≤ l) (nn : ∀ j, 0 ≤ r j) (cap : ∀ j, r j ≤ l)
    (many : (univ.filter fun j => 0 < r j).card ≤ n) :
    0 ≤ (∑ j, ∑ h, min (r j) (r h) * (x j * x h)) -
      2 * t * (∑ j, r j * x j) + l * t ^ 2 := by
  induction n using Nat.strong_induction_on generalizing r l with
  | h n ih =>
    let S := univ.filter fun j => 0 < r j
    by_cases hs : S.Nonempty
    swap
    · have empty (j : J) : r j = 0 := le_antisymm (not_lt.mp fun e =>
        hs ⟨j, mem_filter.mpr ⟨mem_univ _, e⟩⟩) (nn j)
      simp only [empty, min_self, zero_mul, sum_const_zero, mul_zero, sub_zero, zero_add]
      exact mul_nonneg hl (sq_nonneg t)
    obtain ⟨i, hi, small⟩ := exists_min_image S r hs
    have pos : 0 < r i := (mem_filter.mp hi).2
    let u (j : J) := if 0 < r j then r j - r i else 0
    let z (j : J) := if 0 < r j then x j else 0
    have low (j : J) : 0 ≤ u j := by
      unfold u
      split
      · next e => exact sub_nonneg.mpr (small j (mem_filter.mpr ⟨mem_univ _, e⟩))
      exact le_rfl
    have high (j : J) : u j ≤ l - r i := by
      unfold u
      split
      · exact sub_le_sub_right (cap j) _
      exact sub_nonneg.mpr (cap i)
    have less : (univ.filter fun j => 0 < u j).card < n := by
      apply lt_of_lt_of_le _ many
      refine card_lt_card ⟨?_, ?_⟩
      · intro j hj
        have a := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        by_contra e
        simp [u, e] at a
      intro sub
      have a := (mem_filter.mp (sub hi)).2
      simp [u, pos] at a
    have prev := ih _ less u (l - r i) (sub_nonneg.mpr (cap i)) low high le_rfl
    have one (j : J) : r j * x j = u j * x j + r i * z j := by
      by_cases e : 0 < r j
      · simp only [u, z, e, ↓reduceIte]
        ring
      have eq := le_antisymm (not_lt.mp e) (nn j)
      simp [u, z, eq]
    have pair (j h : J) : min (r j) (r h) * (x j * x h) =
        min (u j) (u h) * (x j * x h) + r i * (z j * z h) := by
      by_cases e : 0 < r j
      swap
      · have eq := le_antisymm (not_lt.mp e) (nn j)
        rw [min_eq_left (eq.le.trans (nn h))]
        have ju : u j = 0 := by simp [u, eq]
        rw [min_eq_left (ju.le.trans (low h)), ju, eq]
        simp [z, eq]
      by_cases f : 0 < r h
      · simp only [u, z, e, f, ↓reduceIte]
        rw [min_sub_sub_right]
        ring
      have eq := le_antisymm (not_lt.mp f) (nn h)
      rw [min_eq_right (eq.le.trans (nn j))]
      have hu : u h = 0 := by simp [u, eq]
      rw [min_eq_right (hu.le.trans (low j)), hu, eq]
      simp [z, eq]
    simp only [pair, one, sum_add_distrib, ← mul_sum, ← sum_mul]
    linear_combination prev + mul_nonneg pos.le (sq_nonneg ((∑ j, z j) - t))

/-- Covariance of indicators of nested threshold sets, evaluated on
an arbitrary signed price vector. -/
theorem min_bound (x r : J → ℝ) {l : ℝ} (hl : 0 < l)
    (nn : ∀ j, 0 ≤ r j) (cap : ∀ j, r j ≤ l) :
    (∑ j, r j * x j) ^ 2 ≤ l * ∑ j, ∑ h, min (r j) (r h) * (x j * x h) := by
  have h := layer_bound x ((∑ j, r j * x j) / l) _ r l hl.le nn cap le_rfl
  field_simp at h
  simp only [mul_assoc] at h
  linarith only [h]

def hit (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (j : J) : ℝ :=
  ∑ i, if M i j then p i else 0

def cohit (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (j h : J) : ℝ :=
  ∑ i, if M i j ∧ M i h then p i else 0

/-- Subtract actual common hits from the overlap of nested thresholds. -/
def weight (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (l : ℝ) (j h : J) : ℝ :=
  (min (hit M p j) (hit M p h) - cohit M p j h) / l

variable {M : I → J → Prop} [DecidableRel M] {p : I → ℝ} {l : ℝ}

omit [Fintype J] in
lemma weight_symm (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (l : ℝ) (j h : J) :
    weight M p l j h = weight M p l h j := by
  have symm : cohit M p j h = cohit M p h j := by simp only [cohit, and_comm]
  rw [weight, weight, min_comm, symm]

omit [Fintype J] in
lemma weight_self (M : I → J → Prop) [DecidableRel M] (p : I → ℝ) (l : ℝ) (j : J) :
    weight M p l j j = 0 := by simp [weight, hit, cohit]

omit [Fintype J] in
lemma weight_miss (p : I → ℝ) (l : ℝ) (j h : J) (none : ∀ i, ¬ M i j)
    (nn : ∀ i, 0 ≤ p i) : weight M p l j h = 0 := by
  have pos : 0 ≤ hit M p h := sum_nonneg fun i _ => by
    split <;> first | exact nn i | exact le_rfl
  have no : hit M p j = 0 := by simp [hit, none]
  rw [weight, no, min_eq_left pos]
  simp [cohit, none]

omit [Fintype J] in
theorem weight_range (nn : ∀ i, 0 ≤ p i) (hl : 0 < l) (cap : ∀ j, hit M p j ≤ l)
    (j h : J) : 0 ≤ weight M p l j h ∧ weight M p l j h ≤ 1 := by
  have le : cohit M p j h ≤ min (hit M p j) (hit M p h) := by
    apply le_min <;> refine sum_le_sum fun i _ => ?_ <;>
      by_cases a : M i j <;> by_cases b : M i h <;> simp [a, b, nn]
  have pos : 0 ≤ cohit M p j h := sum_nonneg fun i _ => by
    split <;> first | exact nn i | exact le_rfl
  exact ⟨div_nonneg (sub_nonneg.mpr le) hl.le, (div_le_iff₀ hl).mpr
    (by rw [one_mul]; exact (sub_le_self _ pos).trans ((min_le_left _ _).trans (cap j)))⟩

def load (M : I → J → Prop) [DecidableRel M] (x : J → ℝ) (i : I) : ℝ :=
  ∑ j, if M i j then x j else 0

private lemma bound (nn : ∀ i, 0 ≤ p i) (hl : 0 < l) (cap : ∀ j, hit M p j ≤ l)
    (x : J → ℝ) :
    (∑ i, p i * load M x i) ^ 2 ≤ l ^ 2 * (∑ j, ∑ h, weight M p l j h * (x j * x h)) +
      l * ∑ i, p i * load M x i ^ 2 := by
  have first : (∑ i, p i * load M x i) = ∑ j, hit M p j * x j := by
    simp only [load, hit, sum_mul, mul_sum]
    rw [sum_comm]
    simp only [mul_ite, ite_mul, mul_zero, zero_mul]
  have second : (∑ i, p i * load M x i ^ 2) = ∑ j, ∑ h, cohit M p j h * (x j * x h) := by
    simp only [load, sq, sum_mul_sum]
    simp only [cohit, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => sum_congr rfl fun i _ => ?_
    by_cases a : M i j <;> by_cases b : M i h <;> simp [a, b]
  rw [first, second]
  have pos (j : J) : 0 ≤ hit M p j := sum_nonneg fun i _ => by
    split <;> first | exact nn i | exact le_rfl
  apply (min_bound x (hit M p) hl pos cap).trans
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => sum_le_sum fun h _ => le_of_eq ?_
  unfold weight
  field_simp
  ring

theorem weighted (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hl : 0 < l) (rows : ∀ i, p i ≤ l) (cols : ∀ j, hit M p j ≤ l)
    (x : J → ℝ) (t : ℝ) :
    3 * (1 - l) * t ^ 2 ≤ l * (1 + 2 * l) *
      ((∑ j, ∑ h, weight M p l j h * (x j * x h)) + 3 * ∑ i, (t - load M x i) ^ 2) := by
  let y := load M x
  let Y := ∑ i, p i * y i
  have variance : Y ^ 2 ≤ ∑ i, p i * y i ^ 2 := by
    have e (i : I) :
        p i * (y i - Y) ^ 2 = p i * y i ^ 2 - 2 * Y * (p i * y i) + Y ^ 2 * p i := by ring
    have h := sum_nonneg (s := univ) fun i _ => mul_nonneg (nn i) (sq_nonneg (y i - Y))
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, total] at h
    unfold Y at *
    linarith only [h]
  have residual : t ^ 2 - 2 * t * Y + (∑ i, p i * y i ^ 2) ≤
      l * ∑ i, (t - y i) ^ 2 := by
    have e (i : I) :
        p i * (t - y i) ^ 2 = t ^ 2 * p i - 2 * t * (p i * y i) + p i * y i ^ 2 := by ring
    have h := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_right (rows i) (sq_nonneg (t - y i))
    simp only [e, sum_add_distrib, sum_sub_distrib, ← mul_sum, total, mul_one] at h
    exact h
  apply le_of_mul_le_mul_left _ hl
  have h : Y ^ 2 ≤ l ^ 2 * (∑ j, ∑ h, weight M p l j h * (x j * x h)) +
      l * ∑ i, p i * y i ^ 2 := bound nn hl cols x
  have pos : 0 < 1 + 2 * l := by positivity
  change _ ≤ l * (_ * (_ + 3 * ∑ i, (t - y i) ^ 2))
  linear_combination (2 * l * (1 + 2 * l)) * variance +
    (3 * l * (1 + 2 * l)) * residual + sq_nonneg ((1 + 2 * l) * Y - 3 * l * t) +
    (1 + 2 * l) * h

private lemma tangent (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (hl : 0 < l) (rows : ∀ i, p i ≤ l) (cols : ∀ j, hit M p j ≤ l)
    (x : J → ℝ) (t : ℝ) :
    (21 - 30 * l) * t ^ 2 ≤ 4 *
      ((∑ j, ∑ h, weight M p l j h * (x j * x h)) + 3 * ∑ i, (t - load M x i) ^ 2) := by
  have base := weighted nn total hl rows cols x t
  have gain := mul_nonneg (mul_nonneg (sq_nonneg (2 * l - 1))
    (show 0 ≤ 15 * l + 12 by positivity)) (sq_nonneg t)
  apply le_of_mul_le_mul_left _ (show 0 < l * (1 + 2 * l) by positivity)
  linear_combination 4 * base + gain

/-- Opposite probability laws on two sides of a rectangular relation. -/
theorem laws [Nonempty I] [Nonempty J] (M : I → J → Prop) [DecidableRel M]
    (N : J → I → Prop) [DecidableRel N] (orient : ∀ i j, M i j → ¬ N j i) :
    ∃ (p : I → ℝ) (q : J → ℝ) (a : ℝ), (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
      (∀ j, 0 ≤ q j) ∧ (∑ j, q j) = 1 ∧
      (∀ j, hit M p j ≤ a) ∧ ∀ i, hit N q i ≤ 1 - a := by
  classical
  let A (i : I) (j : J) : ℝ := if M i j then 1 else 0
  let S : Set ℝ := {b | ∃ p : I → ℝ, (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    ∀ j, (∑ i, p i * A i j) ≤ b}
  have mem : (1 : ℝ) ∈ S := by
    let z := Classical.arbitrary I
    refine ⟨fun i => if z = i then 1 else 0, fun i => by dsimp; split <;> norm_num, by simp, ?_⟩
    intro j
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
    unfold A
    split <;> norm_num
  have bdd : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro b ⟨p, nn, _, le⟩
    apply le_trans _ (le (Classical.arbitrary J))
    exact sum_nonneg fun i _ => mul_nonneg (nn i) (by unfold A; split <;> norm_num)
  let a := sInf S
  have forward (x : J → ℝ) (nx : ∀ j, 0 ≤ x j) :
      ∃ i, 0 ≤ ∑ j, (a - A i j) * x j := by
    rcases (sum_nonneg (s := univ) fun j _ => nx j).eq_or_lt with zero | pos
    · have all (j : J) : x j = 0 := le_antisymm
        ((single_le_sum (f := x) (fun i _ => nx i) (mem_univ j)).trans zero.ge) (nx j)
      exact ⟨Classical.arbitrary I, by simp [all]⟩
    obtain ⟨i, _, low⟩ := exists_min_image univ (fun i => ∑ j, A i j * x j) univ_nonempty
    have le : (∑ j, A i j * x j) / (∑ j, x j) ≤ a := by
      refine le_csInf ⟨1, mem⟩ ?_
      rintro b ⟨p, nn, total, cap⟩
      apply (div_le_iff₀ pos).mpr
      calc
        _ = ∑ h, p h * ∑ j, A i j * x j := by rw [← sum_mul, total, one_mul]
        _ ≤ ∑ h, p h * ∑ j, A h j * x j :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (low h (mem_univ _)) (nn h)
        _ = ∑ j, (∑ h, p h * A h j) * x j := by
          simp only [mul_sum, sum_mul, mul_assoc]
          rw [sum_comm]
        _ ≤ b * ∑ j, x j := by
          rw [mul_sum]
          exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (cap j) (nx j)
    refine ⟨i, ?_⟩
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    exact sub_nonneg.mpr ((div_le_iff₀ pos).mp le)
  have reverse (x : I → ℝ) (nx : ∀ i, 0 ≤ x i) :
      ∃ j, 0 ≤ ∑ i, (A i j - a) * x i := by
    rcases (sum_nonneg (s := univ) fun i _ => nx i).eq_or_lt with zero | pos
    · have all (i : I) : x i = 0 := le_antisymm
        ((single_le_sum (f := x) (fun j _ => nx j) (mem_univ i)).trans zero.ge) (nx i)
      exact ⟨Classical.arbitrary J, by simp [all]⟩
    obtain ⟨j, _, high⟩ := exists_max_image univ (fun j => ∑ i, A i j * x i) univ_nonempty
    have le : a ≤ (∑ i, A i j * x i) / (∑ i, x i) := by
      apply csInf_le bdd
      refine ⟨fun i => x i / ∑ h, x h, fun i => div_nonneg (nx i) pos.le,
        by rw [← sum_div, div_self pos.ne'], ?_⟩
      intro k
      simp only [div_mul_eq_mul_div, ← sum_div]
      apply div_le_div_of_nonneg_right _ pos.le
      apply le_trans _ (high k (mem_univ _))
      exact le_of_eq (sum_congr rfl fun i _ => mul_comm _ _)
    refine ⟨j, ?_⟩
    simp only [sub_mul, sum_sub_distrib, ← mul_sum]
    exact sub_nonneg.mpr ((le_div_iff₀ pos).mp le)
  obtain ⟨p, np, tp, cp⟩ := (Endpoint.minimax (fun i j => a - A i j)).mp forward
  obtain ⟨q, nq, tq, cq⟩ := (Endpoint.minimax (fun j i => A i j - a)).mp reverse
  refine ⟨p, q, a, np, tp, nq, tq, fun j => ?_, fun i => ?_⟩
  · have h := cp j
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, tp, one_mul] at h
    simpa only [hit, A, mul_ite, mul_one, mul_zero] using sub_nonneg.mp h
  have h := cq i
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, tq, one_mul] at h
  apply le_sub_iff_add_le.mpr
  apply le_trans (add_le_add le_rfl (sub_nonneg.mp h))
  rw [hit, ← sum_add_distrib, ← tq]
  refine sum_le_sum fun j _ => ?_
  by_cases e : M i j
  · simp [A, e, orient _ _ e]
  simp only [A, e, ↓reduceIte, mul_zero, add_zero]
  split <;> first | exact le_rfl | exact nq j

variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D]

private lemma side (S T : Finset V) (go : ∀ i ∈ S, ∀ j, D i j → j ∈ T)
    (exit : ∀ i, ∃ j, D i j)
    (p : S → ℝ) (nn : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (cap : ∀ j : T, hit (fun (i : S) (j : T) => D i j) p j ≤ l) :
    ∃ W : V → V → ℝ, (∀ j h, W j h = W h j) ∧
      (∀ j h, 0 ≤ W j h ∧ W j h ≤ 1) ∧ (∀ j, W j j = 0) ∧
      (∀ j h, j ∉ T → W j h = 0) ∧
      (∀ x : V → ℝ, ∀ t : ℝ, (21 - 30 * l) * t ^ 2 ≤ 4 *
        ((∑ j, ∑ h, W j h * (x j * x h)) +
          3 * ∑ i ∈ S, (t - ∑ j ∈ outN D i, x j) ^ 2)) := by
  let B := fun (i : S) (j : V) => D i j
  have rows (i : S) : p i ≤ l := by
    obtain ⟨j, e⟩ := exit i
    have h := single_le_sum (s := univ) (f := fun u : S => if D u j then p u else 0)
      (fun u _ => by split <;> first | exact nn u | exact le_rfl) (mem_univ i)
    rw [ite_eq_left e] at h
    exact h.trans (cap ⟨j, go _ i.property j e⟩)
  obtain ⟨i, _, nz⟩ := exists_ne_zero_of_sum_ne_zero
    (show (∑ i, p i) ≠ 0 by rw [total]; norm_num)
  have hl := lt_of_lt_of_le ((nn i).lt_of_ne nz.symm) (rows i)
  have miss (j : V) (hj : j ∉ T) (u : S) : ¬ B u j := fun e => hj (go _ u.property j e)
  have cols (j : V) : hit B p j ≤ l := by
    by_cases e : j ∈ T
    · exact cap ⟨j, e⟩
    simpa [hit, miss j e] using hl.le
  refine ⟨weight B p l, weight_symm B p l, weight_range nn hl cols, weight_self B p l,
    fun j h e => weight_miss p l j h (miss j e) nn, fun x t => ?_⟩
  have h := tangent nn total hl rows cols x t
  rw [← sum_coe_sort S (fun i => (t - ∑ j ∈ outN D i, x j) ^ 2)]
  simpa only [load, B, sum_outN_eq] using h

end Brownian

open Brownian in
/-- Explicit primal unit-capped thinning for every bipartite orientation. -/
theorem hasNonedgeThinning_bipartite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 2) (L : Finset V)
    (cross : ∀ i j, D i j → (i ∈ L ↔ j ∉ L)) :
    HasNonedgeThinning 3 D := by
  by_cases exit : ∀ i, ∃ j, D i j
  swap
  · push Not at exit
    obtain ⟨s, sink⟩ := exit
    exact hasNonedgeThinning_of_sink (by decide) D s (by ext j; simp [mem_outN, sink])
  let R := Lᶜ
  have toR (i : V) (hi : i ∈ L) (j : V) (e : D i j) : j ∈ R :=
    mem_compl.mpr ((cross i j e).mp hi)
  have toL (i : V) (hi : i ∈ R) (j : V) (e : D i j) : j ∈ L :=
    Classical.byContradiction fun hj => mem_compl.mp hi ((cross i j e).mpr hj)
  have left : L.Nonempty := by
    let i := Classical.arbitrary V
    by_cases hi : i ∈ L
    · exact ⟨i, hi⟩
    obtain ⟨j, e⟩ := exit i
    exact ⟨j, toL i (mem_compl.mpr hi) j e⟩
  let _ : Nonempty L := left.to_subtype
  obtain ⟨a, ha⟩ := left
  obtain ⟨b, edge⟩ := exit a
  let _ : Nonempty R := ⟨⟨b, toR a ha b edge⟩⟩
  obtain ⟨p, q, l, np, tp, nq, tq, cp, cq⟩ := laws
    (fun (i : L) (j : R) => D i j) (fun (j : R) (i : L) => D j i)
    (fun _ _ => isQFree_asym le_rfl hf)
  obtain ⟨U, su, bu, du, mu, hu⟩ := side L R toR exit p np tp cp
  obtain ⟨W, sw, bw, dw, mw, hw⟩ := side R L toL exit q nq tq cq
  refine ⟨fun i j => U i j + W i j, fun i j => congrArg₂ (· + ·) (su i j) (sw i j),
    fun i j => add_nonneg (bu i j).1 (bw i j).1, fun i j => ?_, fun x t => ?_⟩
  · dsimp only
    by_cases eq : i = j
    · subst j
      simp [du, dw]
    by_cases hi : i ∈ L
    · rw [mu i j (fun e => mem_compl.mp e hi), zero_add]
      by_cases hj : j ∈ L
      · rw [ite_eq_left ⟨eq, fun e => (cross _ _ e).mp hi hj, fun e => (cross _ _ e).mp hj hi⟩]
        exact (bw i j).2
      rw [sw, mw _ _ hj]
      split <;> norm_num
    rw [mw _ _ hi, add_zero]
    by_cases hj : j ∈ L
    · rw [su, mu j i (fun e => mem_compl.mp e hj)]
      split <;> norm_num
    rw [ite_eq_left ⟨eq, fun e => hi ((cross _ _ e).mpr hj), fun e => hj ((cross _ _ e).mpr hi)⟩]
    exact (bu i j).2
  have h := add_le_add (hu x t) (hw x t)
  unfold R at h
  unfold nonedgeThinningScalar
  rw [← sum_add_sum_compl L (fun i => (t - ∑ j ∈ outN D i, x j) ^ 2)]
  simp only [add_mul, sum_add_distrib, Nat.cast_ofNat]
  linarith only [h]

/-- Unit-capped nonedge energy for arbitrary signed vector families. -/
theorem nonedgeThinningVec_bipartite {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {D : V → V → Prop} [DecidableRel D] (hf : IsQFree D 2) (L : Finset V)
    (cross : ∀ i j, D i j → (i ∈ L ↔ j ∉ L)) :
    NonedgeThinningVec 3 D :=
  nonedgeThinningVec_of_primal (hasNonedgeThinning_bipartite hf L cross)

end
end LeanCH.DirectCapstone

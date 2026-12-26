import LeanCH.DATG.MoserExcessIntertwinerAndCircularRow

/-!
# Clone covers, pooled out-trees and rank-two positive diagrams

All three certificates are for the binary game with the full diagonal.
The clone lift uses one coordinate per vertex and clone. The pooled
criterion reserves one unit at each root, with closure only in aggregate.
In the last criterion the cyclic list may overlap or repeat.
-/

open Finset

namespace DATG.Capstone

variable {n q : ℕ} {D : OrientedDigraph n}

section CloneCovers

/-- The row at clone `(i,h)` uses just this clone in its own block and
every clone of each open successor. -/
def cloneIncidence {R : Type*} [AddCommMonoid R] (D : OrientedDigraph n)
    (a : Fin n → Fin q → R) (i : Fin n) (h : Fin q) : R :=
  a i h + ∑ j ∈ D.outNbrs i, ∑ k, a j k

def CloneSymbolicCover (D : OrientedDigraph n) (m : ℕ) (a : Fin n → Fin q → ℕ) : Prop :=
  ∀ i h, m ≤ cloneIncidence D a i h

/-- Multiplication of monomials adds exponent vectors and symbolic grades.
Grade zero allows any unused ordinary monomial factor. -/
inductive CloneReesProduct (D : OrientedDigraph n) :
    ℕ → (Fin n → Fin q → ℕ) → Prop
  | base (a) : CloneReesProduct D 0 a
  | step {d m a b} (hd : d = 1 ∨ d = 2) (ha : CloneSymbolicCover D d a)
      (hb : CloneReesProduct D m b) : CloneReesProduct D (d+m) (a+b)

def CloneReesGeneratedTwo (q : ℕ) (D : OrientedDigraph n) : Prop :=
  ∀ m (a : Fin n → Fin q → ℕ), CloneSymbolicCover D m a → CloneReesProduct D m a

/-- Squaring a grade-one cover yields the integral first-grade bound. -/
theorem cloneSymbolic_grade_one_of_two
    (ht : ∀ a : Fin n → Fin q → ℕ, CloneSymbolicCover D 2 a → 2*q + 1 ≤ ∑ i, ∑ h, a i h)
    {a : Fin n → Fin q → ℕ} (ha : CloneSymbolicCover D 1 a) :
    q + 1 ≤ ∑ i, ∑ h, a i h := by
  have h : CloneSymbolicCover D 2 (a+a) := by
    intro i k
    have hh := Nat.add_le_add (ha i k) (ha i k)
    simp only [cloneIncidence, Pi.add_apply, sum_add_distrib] at hh ⊢
    omega
  have := ht _ h
  simp only [Pi.add_apply, sum_add_distrib] at this
  omega

theorem cloneRees_all_grades (hg : CloneReesGeneratedTwo q D)
    (ht : ∀ a : Fin n → Fin q → ℕ, CloneSymbolicCover D 2 a → 2*q + 1 ≤ ∑ i, ∑ h, a i h)
    {m : ℕ} {a : Fin n → Fin q → ℕ} (ha : CloneSymbolicCover D m a) :
    (2*q+1)*m ≤ 2 * ∑ i, ∑ h, a i h := by
  have h := hg _ _ ha
  clear ha
  induction h with
  | base a => simp
  | @step d m a b hd hc _ ih =>
    have gen : (2*q+1)*d ≤ 2 * ∑ i, ∑ h, a i h := by
      rcases hd with rfl | rfl
      · have := cloneSymbolic_grade_one_of_two ht hc
        omega
      · have := ht _ hc
        omega
    simp only [Pi.add_apply, sum_add_distrib, mul_add]
    exact Nat.add_le_add gen ih

/-- Fractional covers of the clone closed-neighborhood hypergraph. -/
def CloneFractionalCover (D : OrientedDigraph n) (a : Fin n → Fin q → ℝ) : Prop :=
  (∀ i h, 0 ≤ a i h) ∧ ∀ i h, 1 ≤ cloneIncidence D a i h

/-- The packing has one variable for each clone row. Column loads are
precisely the clone incidences of the reverse graph. -/
def CloneFractionalPacking (D : OrientedDigraph n) (p : Fin n → Fin q → ℝ) : Prop :=
  (∀ i h, 0 ≤ p i h) ∧ ∀ i h, cloneIncidence (binaryReverse D) p i h ≤ 1

noncomputable def cloneWaldschmidt (q : ℕ) (D : OrientedDigraph n) : ℝ :=
  sInf {c | ∃ a : Fin n → Fin q → ℝ, CloneFractionalCover D a ∧ (∑ i, ∑ h, a i h) = c}

noncomputable def clonePackingValue (q : ℕ) (D : OrientedDigraph n) : ℝ :=
  sSup {c | ∃ p : Fin n → Fin q → ℝ, CloneFractionalPacking D p ∧ (∑ i, ∑ h, p i h) = c}

private lemma clone_pairing (D : OrientedDigraph n) (a p : Fin n → Fin q → ℝ) :
    (∑ i, ∑ h, p i h * cloneIncidence D a i h) =
      ∑ i, ∑ h, cloneIncidence (binaryReverse D) p i h * a i h := by
  simp only [cloneIncidence, mul_add, add_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
  congr 1
  change (∑ i, (∑ h, p i h) * ∑ j ∈ D.outNbrs i, ∑ h, a j h) =
    ∑ j, (∑ i ∈ D.inNbrs j, ∑ h, p i h) * ∑ h, a j h
  let u (x) := ∑ h, a x h
  let v (x) := ∑ h, p x h
  change (∑ i, v i * ∑ j ∈ D.outNbrs i, u j) =
    ∑ j, (∑ i ∈ D.inNbrs j, v i) * u j
  simp only [binary_out_sum, binary_in_sum, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem clonePacking_le_cover {a p : Fin n → Fin q → ℝ}
    (hp : CloneFractionalPacking D p) (ha : CloneFractionalCover D a) :
    (∑ i, ∑ h, p i h) ≤ ∑ i, ∑ h, a i h := by
  calc
    _ ≤ ∑ i, ∑ h, p i h * cloneIncidence D a i h :=
      sum_le_sum fun i _ => sum_le_sum fun h _ => le_mul_of_one_le_right (hp.1 i h) (ha.2 i h)
    _ = _ := clone_pairing D a p
    _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun h _ =>
      mul_le_of_le_one_left (ha.1 i h) (hp.2 i h)

open Matrix in
private lemma clone_dual_law (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) :
    ∃ p, PathProbability p ∧ ∀ j, binaryColumnLoad q D p j ≤ pathGameValue q D hn := by
  let v := pathGameValue q D hn
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    (if i = j then 1 else 0) + q * D.adjMat i j - v
  have row (w : Fin n → ℝ) (i) : (A *ᵥ w) i = binaryRowScore q D w i - v * ∑ j, w j := by
    simp only [A, Matrix.mulVec_apply_eq_sum, Matrix.of_apply, sub_mul, add_mul, mul_assoc,
      ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    simp [binaryRowScore, binary_out_sum]
  have alt (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) : ∃ i, (A *ᵥ w) i ≤ 0 := by
    let W := ∑ i, w i
    rcases (show 0 ≤ W from sum_nonneg fun i _ => hw i).eq_or_lt with h | h
    · have zero (i) : w i = 0 := le_antisymm
        ((single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans_eq h.symm) (hw i)
      exact ⟨⟨0,hn⟩, by simp [row, binaryRowScore, zero]⟩
    have unit : ∑ i, w i / W = 1 := by rw [← sum_div]; exact div_self h.ne'
    obtain ⟨i, hi⟩ := (binaryGame_attains q D hn).2 (fun j => w j / W)
      ⟨fun j => div_nonneg (hw j) h.le, unit⟩
    refine ⟨i, ?_⟩
    rw [row, sub_nonpos]
    simp only [binaryRowScore, ← sum_div, ← mul_div_assoc, ← add_div] at hi
    exact (div_le_iff₀ h).mp hi
  obtain ⟨p, hp, hm, hc⟩ := datgConeDual A alt
  refine ⟨p, ⟨hp, hm⟩, fun j => ?_⟩
  have col : (p ᵥ* A) j = binaryColumnLoad q D p j - v := by
    simp only [A, Matrix.vecMul, dotProduct, Matrix.of_apply, mul_sub, mul_add,
      mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true, ← sum_mul, hm, one_mul, binaryColumnLoad,
      binary_in_sum]
    rw [mul_sum]
    congr 2
    exact sum_congr rfl fun i _ => by ring
  exact sub_nonpos.mp (col ▸ hc j : binaryColumnLoad q D p j - v ≤ 0)


private lemma clone_balanced {v : ℝ} (w : Fin n → ℝ) (i : Fin n) (h : Fin q) :
    cloneIncidence D (fun j _ => w j / v) i h = binaryRowScore q D w i / v := by
  simp only [cloneIncidence, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, ← sum_div, ← mul_div_assoc, ← add_div, binaryRowScore]

private lemma clone_balanced_cost {v : ℝ} {w : Fin n → ℝ} (hw : PathProbability w) :
    (∑ i, ∑ _ : Fin q, w i / v) = q / v := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_div, hw.2]
  ring

/-- Primal and dual optima on the independent clone lift, attained by
balancing a pair of optimal base-game laws within each block. -/
theorem cloneWaldschmidt_eq_game (q : ℕ) (D : OrientedDigraph n) (hn : 0 < n) :
    cloneWaldschmidt q D = q / pathGameValue q D hn ∧
      clonePackingValue q D = q / pathGameValue q D hn := by
  let v := pathGameValue q D hn
  have hv := binaryGame_pos q D hn
  obtain ⟨w, hw, hr⟩ := (binaryGame_attains q D hn).1
  obtain ⟨p, hp, hc⟩ := clone_dual_law q D hn
  let a : Fin n → Fin q → ℝ := fun i _ => w i / v
  let b : Fin n → Fin q → ℝ := fun i _ => p i / v
  have ha : CloneFractionalCover D a := by
    refine ⟨fun i _ => div_nonneg (hw.1 i) hv.le, fun i h => ?_⟩
    unfold a
    rw [clone_balanced]
    exact (one_le_div hv).mpr (hr i)
  have hb : CloneFractionalPacking D b := by
    refine ⟨fun i _ => div_nonneg (hp.1 i) hv.le, fun i h => ?_⟩
    unfold b
    rw [clone_balanced]
    exact (div_le_one hv).mpr (hc i)
  have ca : (∑ i, ∑ h, a i h) = q / v := clone_balanced_cost hw
  have cb : (∑ i, ∑ h, b i h) = q / v := clone_balanced_cost hp
  constructor
  · apply IsLeast.csInf_eq
    refine ⟨⟨a, ha, ca⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact cb.ge.trans (clonePacking_le_cover hb hu)
  · apply IsGreatest.csSup_eq
    refine ⟨⟨b, hb, cb⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact (clonePacking_le_cover hu ha).trans_eq ca

/-- A linear degree floor on every symbolic grade passes to fractional
covers. Ceiling each coordinate of the scaled solution costs at most nq. -/
theorem cloneSymbolic_fractional_floor {c : ℝ}
    (h : ∀ m (b : Fin n → Fin q → ℕ), CloneSymbolicCover D m b →
      m * c ≤ ((∑ i, ∑ k, b i k : ℕ) : ℝ))
    {a : Fin n → Fin q → ℝ} (ha : CloneFractionalCover D a) :
    c ≤ ∑ i, ∑ k, a i k := by
  by_contra! he
  have hp := sub_pos.mpr he
  obtain ⟨m, hm⟩ := exists_nat_gt ((n : ℝ) * q / (c - ∑ i, ∑ k, a i k))
  let b (i : Fin n) (k : Fin q) := ⌈(m : ℝ) * a i k⌉₊
  have below (i k) : (m : ℝ) * a i k ≤ b i k := Nat.le_ceil _
  have above (i k) : (b i k : ℝ) ≤ (m : ℝ) * a i k + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg _) (ha.1 i k))).le
  have cov : CloneSymbolicCover D m b := by
    intro i k
    have low := mul_le_mul_of_nonneg_left (ha.2 i k) (Nat.cast_nonneg (α := ℝ) m)
    simp only [cloneIncidence, mul_one, mul_add, mul_sum] at low
    have hbe := low.trans (add_le_add (below i k)
      (sum_le_sum fun j _ => sum_le_sum fun l _ => below j l))
    unfold cloneIncidence
    exact_mod_cast hbe
  have he' := h _ _ cov
  push_cast at he'
  have cost := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun k _ => above i k
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at cost
  have bad := (div_lt_iff₀ hp).mp hm
  linarith only [he', cost, bad]


/-- The same number is the infimum over all positive symbolic grades
of total degree divided by grade, with no rationality assumption. -/
theorem cloneWaldschmidt_eq_symbolic (q : ℕ) (D : OrientedDigraph n) :
    cloneWaldschmidt q D = sInf {c : ℝ | ∃ m : ℕ, 0 < m ∧ ∃ b : Fin n → Fin q → ℕ,
      CloneSymbolicCover D m b ∧ ((∑ i, ∑ k, b i k : ℕ) : ℝ) / m = c} := by
  let S := {c : ℝ | ∃ m : ℕ, 0 < m ∧ ∃ b : Fin n → Fin q → ℕ,
      CloneSymbolicCover D m b ∧ ((∑ i, ∑ k, b i k : ℕ) : ℝ) / m = c}
  have sb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, _, b, _, rfl⟩
    positivity
  have sn : S.Nonempty := by
    refine ⟨_, 1, Nat.one_pos, fun _ _ => 1, fun i k => ?_, rfl⟩
    exact Nat.le_add_right _ _
  have cb : BddBelow {c | ∃ a : Fin n → Fin q → ℝ, CloneFractionalCover D a ∧
      (∑ i, ∑ h, a i h) = c} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    exact sum_nonneg fun i _ => sum_nonneg fun k _ => ha.1 i k
  change cloneWaldschmidt q D = sInf S
  apply le_antisymm
  · apply le_csInf sn
    rintro _ ⟨m, hm, b, hb, rfl⟩
    have pos : 0 < (m : ℝ) := by exact_mod_cast hm
    apply csInf_le cb
    refine ⟨fun i k => (b i k : ℝ) / m, ⟨fun i k => by positivity, fun i k => ?_⟩, ?_⟩
    · simp only [cloneIncidence, ← sum_div, ← add_div, one_le_div pos]
      have t := hb i k
      unfold cloneIncidence at t
      exact_mod_cast t
    · simp only [← sum_div, Nat.cast_sum]
  · apply le_csInf
    · refine ⟨_, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun i k => ?_⟩, rfl⟩
      unfold cloneIncidence
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one)
    rintro _ ⟨a, ha, rfl⟩
    refine cloneSymbolic_fractional_floor ?_ ha
    intro m b hb
    rcases m.eq_zero_or_pos with rfl | hm
    · rw [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
    rw [mul_comm]
    exact (le_div_iff₀ (by exact_mod_cast hm : 0 < (m : ℝ))).mp
      (csInf_le sb ⟨m, hm, b, hb, rfl⟩)

/-- Generation and the grade-two estimate are separate hypotheses. -/
theorem cloneRees_strict_game (hn : 0 < n) (hg : CloneReesGeneratedTwo q D)
    (ht : ∀ a : Fin n → Fin q → ℕ, CloneSymbolicCover D 2 a → 2*q + 1 ≤ ∑ i, ∑ h, a i h) :
    pathGameValue q D hn ≤ 2*(q : ℝ) / (2*q+1) ∧
      2*(q : ℝ) / (2*q+1) < 1 ∧ WeightedBinaryCH q D := by
  have floor : (2*(q : ℝ)+1)/2 ≤ cloneWaldschmidt q D := by
    apply le_csInf
    · refine ⟨_, fun _ _ => 1, ⟨fun _ _ => zero_le_one, fun i k => ?_⟩, rfl⟩
      unfold cloneIncidence
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => zero_le_one)
    rintro _ ⟨a, ha, rfl⟩
    refine cloneSymbolic_fractional_floor ?_ ha
    intro m b hb
    have bd : (2*(q : ℝ)+1) * m ≤ 2 * ((∑ i, ∑ k, b i k : ℕ) : ℝ) := by
      exact_mod_cast cloneRees_all_grades hg ht hb
    linarith only [bd]
  rw [(cloneWaldschmidt_eq_game q D hn).1] at floor
  have le : pathGameValue q D hn ≤ 2*(q : ℝ) / (2*q+1) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*(q : ℝ)+1)).mpr
    linarith only [(le_div_iff₀ (binaryGame_pos q D hn)).mp floor]
  have lt : 2*(q : ℝ) / (2*q+1) < 1 := (div_lt_one (by positivity : 0 < 2*(q : ℝ)+1)).mpr (by linarith)
  exact ⟨le, lt, (pathGameValue_le_one_iff hn).mp (le.trans lt.le)⟩

/-- A double cover needs at least `2q+1` units. Erase a heaviest block.
Only its own row can then need a supplementary mark in the rooted trace. -/
theorem cloneSymbolic_grade_two (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ i, (D.outNbrs i).Nonempty) {a : Fin n → Fin q → ℕ}
    (ha : CloneSymbolicCover D 2 a) : 2*q + 1 ≤ ∑ i, ∑ h, a i h := by
  let b (i : Fin n) := ∑ h, a i h
  let H (i : Fin n) := ∑ j ∈ D.outNbrs i, b j
  have row (i) : 2*q ≤ b i + q * H i := by
    have e := sum_le_sum (s := univ) fun h _ => ha i h
    simpa only [cloneIncidence, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm q 2, b, H] using e
  by_contra! bad
  have budget : (∑ i, b i) ≤ 2*q := Nat.le_of_lt_succ bad
  obtain ⟨r, _, hmax⟩ := exists_max_image univ b (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  let f (i) := if i = r then 0 else b i
  have total : b r + ∑ i, f i = ∑ i, b i := by
    calc
      _ = ∑ i, ((if i = r then b r else 0) + f i) := by rw [sum_add_distrib]; simp
      _ = _ := sum_congr rfl fun i _ => by by_cases h : i = r <;> simp [f, h]
  have keep (i) (hi : i ∈ rootedTraceCenters q D r) :
      ∑ j ∈ D.outNbrs i, f j = H i := by
    refine sum_congr rfl fun j hj => ite_eq_right ?_
    rintro rfl
    exact rootedTrace_avoids_root hf hi (mem_filter.mp hj).2
  have light (i) (hi : b i < q) : 2 ≤ H i := by
    by_contra! h
    have aux := Nat.mul_le_mul_left q (show H i ≤ 1 by omega)
    rw [mul_one] at aux
    have := row i
    omega
  by_cases small : b r < q
  · have bound := rootedTrace_tau_two hq hf r f (fun i hi => by
      rw [keep i hi]
      exact light i (lt_of_le_of_lt (hmax i (mem_univ i)) small))
    have zero (i) : b i = 0 := by have := hmax i (mem_univ i); omega
    have pos := light r small
    simp [H, zero] at pos
  have other (i) (hi : i ∈ rootedTraceCenters q D r) (ne : i ≠ r) :
      2 ≤ H i := by
    apply light
    have hb : b i + H i ≤ ∑ j, f j := by
      rw [← keep i hi, ← show f i = b i from ite_eq_right ne, ← sum_insert (by
        simp [OrientedDigraph.outNbrs, D.irrefl])]
      exact sum_le_sum_of_subset (subset_univ _)
    have := row i
    by_contra! h
    have he : H i = 0 := by omega
    rw [he, mul_zero] at this
    omega
  obtain ⟨y, hy⟩ := hs r
  have hcy : y ∈ rootedTraceCenters q D r :=
    mem_rootedTraceCenters.mpr ⟨1, hq, y, (mem_filter.mp hy).2, rfl⟩
  have hy' := other y hcy (by rintro rfl; simp [OrientedDigraph.outNbrs, D.irrefl] at hy)
  have hfy : H y ≤ ∑ j, f j := by
    rw [← keep y hcy]
    exact sum_le_sum_of_subset (subset_univ _)
  have hr : 1 ≤ H r := by
    have := row r
    by_contra! h
    rw [show H r = 0 by omega, mul_zero] at this
    omega
  let g (i) := f i + if i = y then 1 else 0
  have bound := rootedTrace_tau_two hq hf r g (fun i hi => by
    simp only [g, sum_add_distrib, keep i hi]
    by_cases ne : i = r
    · subst i
      simpa [hy] using Nat.add_le_add_right hr 1
    · exact (other i hi ne).trans (Nat.le_add_right _ _))
  have eq : ∑ i, g i = (∑ i, f i) + 1 := by simp [g, sum_add_distrib]
  omega


/-- The numeric double-cover test alone cannot imply a strict game bound.
Every directed (q+1)-cycle passes it and has game value exactly one. -/
theorem cloneSymbolic_two_alone_insufficient (hq : 2 ≤ q) :
    let E := tightIntervalDigraph q 1
    (∀ a : Fin (q*1+1) → Fin q → ℕ, CloneSymbolicCover E 2 a →
      2*q + 1 ≤ ∑ i, ∑ k, a i k) ∧ pathGameValue q E (Nat.succ_pos _) = 1 := by
  let E := tightIntervalDigraph q 1
  have deg (i) : (E.outNbrs i).card = 1 := (tightInterval_regular hq 1).1 i
  have hn : 0 < q*1+1 := Nat.succ_pos _
  refine ⟨fun _ h => cloneSymbolic_grade_two hn hq (tightInterval_qfree hq 1)
    (fun i => card_pos.mp (by rw [deg]; decide)) h, ?_⟩
  apply le_antisymm ((pathGameValue_le_one_iff hn).mpr (tightInterval_weightedBinaryCH hq 1))
  let w : Fin (q*1+1) → ℝ := fun _ => 1 / ((q : ℝ)+1)
  have hp : PathProbability w := by
    refine ⟨fun _ => by unfold w; positivity, ?_⟩
    simp only [w, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨i, hi⟩ := (binaryGame_attains q E hn).2 w hp
  apply le_trans _ hi
  simp only [binaryRowScore, w, sum_const, deg, one_smul]
  field_simp
  linarith

/-- Pillar 27, Corollary 5.1. The grade-two estimate is automatic here. -/
theorem cloneRees_sinkless_strict (hn : 0 < n) (hq : 2 ≤ q) (hf : ¬ D.hasDirectedCycleLe q)
    (hs : ∀ i, (D.outNbrs i).Nonempty) (hg : CloneReesGeneratedTwo q D) :
    pathGameValue q D hn ≤ 2*(q : ℝ) / (2*q+1) ∧
      2*(q : ℝ) / (2*q+1) < 1 ∧ WeightedBinaryCH q D :=
  cloneRees_strict_game hn hg (fun _ ha => cloneSymbolic_grade_two hn hq hf hs ha)

end CloneCovers


section PooledTrees

/-- A rooted directed out-tree. The parent is relevant only at nonroot
vertices of the tree. Its depth decreases by exactly one. -/
structure PooledOutTree (q : ℕ) (D : OrientedDigraph n) (r : Fin n) where
  vertices : Finset (Fin n)
  parent : Fin n → Fin n
  depth : Fin n → ℕ
  root : r ∈ vertices
  start : depth r = 0
  bound : ∀ x ∈ vertices, depth x ≤ q
  step : ∀ x ∈ vertices, x ≠ r → parent x ∈ vertices ∧
    D.adj (parent x) x = true ∧ depth x = depth (parent x) + 1

theorem PooledOutTree.walk {r x : Fin n} (T : PooledOutTree q D r)
    (hx : x ∈ T.vertices) : D.hasWalk (T.depth x) r x := by
  suffices ∀ k y, y ∈ T.vertices → T.depth y = k → D.hasWalk k r y from this _ x hx rfl
  intro k
  induction k with
  | zero =>
    intro y hy he
    by_cases h : y = r
    · exact h.symm
    have := (T.step y hy h).2.2
    omega
  | succ k ih =>
    intro y hy he
    have h : y ≠ r := by rintro rfl; have := T.start; omega
    obtain ⟨hp, ep, dp⟩ := T.step y hy h
    exact binaryWalkAppend (ih _ hp (by omega)) (show D.hasWalk 1 (T.parent y) y from
      ⟨y, ep, rfl⟩)

def pooledRootBit (R : Finset (Fin n)) (x : Fin n) : ℝ := if x ∈ R then 1 else 0

variable {ι : Type*} [Fintype ι] {t : ℕ}

/-- Pillar 30 (15). Each state is a set of t distinct roots. Marking a
vertex charges every outgoing arc. The matrix P gives an explicit convex
decomposition of the next aggregate divided by q. -/
structure PooledTreeFamily (q t : ℕ) (D : OrientedDigraph n) (ι : Type*) [Fintype ι] where
  roots : ι → Finset (Fin n)
  size : ∀ i, (roots i).card = t
  tree : ι → ∀ r, PooledOutTree q D r
  mark : ι → Fin n → Fin n → ℝ
  nonneg : ∀ i r x, 0 ≤ mark i r x
  placed : ∀ i r, r ∈ roots i → ∀ x, mark i r x ≠ 0 →
    x ∈ (tree i r).vertices ∧ (tree i r).depth x < q
  demand : ∀ i r, r ∈ roots i → ∑ x, mark i r x = q
  load : ι → Fin n → ℝ
  gather : ∀ i x, load i x = ∑ r ∈ roots i, mark i r x
  capacity : ∀ i y, pooledRootBit (roots i) y + (∑ x ∈ D.inNbrs y, load i x) ≤ t
  P : Matrix ι ι ℝ
  positive : ∀ i j, 0 ≤ P i j
  unit : ∀ i, ∑ j, P i j = 1
  closure : ∀ i x, load i x = q * ∑ j, P i j * pooledRootBit (roots j) x

theorem PooledTreeFamily.no_return (F : PooledTreeFamily q t D ι)
    (hf : ¬ D.hasDirectedCycleLe q) (i : ι) {r x : Fin n} (hr : r ∈ F.roots i)
    (hx : F.mark i r x ≠ 0) : D.adj x r ≠ true := by
  obtain ⟨hm, hd⟩ := F.placed i r hr x hx
  exact rootedTrace_avoids_root hf (mem_rootedTraceCenters.mpr ⟨_, hd, (F.tree i r).walk hm⟩)

/-- Averaging the pooled head capacities at stationarity produces one
simultaneous dual certificate. This implication needs only the aggregate
constraints, even without the geometric restrictions on the placements. -/
theorem PooledTreeFamily.dual [Nonempty ι] (F : PooledTreeFamily q t D ι)
    (ht : 0 < t) : HasCHDualCert q D := by
  classical
  obtain ⟨π, hp, hm, hstat⟩ := datg_stationary_of_constant_rows F.positive F.unit
  rw [one_smul] at hstat
  have stat (j) : ∑ i, π i * F.P i j = π j := congrFun hstat j
  let u (x : Fin n) := ∑ i, π i * pooledRootBit (F.roots i) x
  have pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have total : ∑ x, u x = t := by
    unfold u
    rw [sum_comm]
    have bit (i) : ∑ x, pooledRootBit (F.roots i) x = t := by
      simp [pooledRootBit, F.size]
    simp only [← mul_sum, bit, ← sum_mul, hm, one_mul]
  have mark (x) : ∑ i, π i * F.load i x = q * u x := by
    simp only [F.closure, mul_left_comm (π _) (q : ℝ), ← mul_sum]
    congr 1
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, stat, u]
  refine ⟨fun x => u x / t, fun x => div_nonneg
    (sum_nonneg fun i _ => mul_nonneg (hp i) (by unfold pooledRootBit; split <;> norm_num)) pos.le,
    by rw [← sum_div, total, div_self pos.ne'], fun y => ?_⟩
  rw [← sum_div, ← mul_div_assoc, ← add_div, div_le_one pos]
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (F.capacity i y) (hp i)
  simp only [mul_add, sum_add_distrib, ← sum_mul, hm, one_mul] at h
  have e : (∑ i, π i * ∑ x ∈ D.inNbrs y, F.load i x) =
      (q : ℝ) * ∑ x ∈ D.inNbrs y, u x := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => mark x
  rw [e] at h
  exact h

theorem pooledTrees_weightedCH [Nonempty ι] (F : PooledTreeFamily q t D ι)
    (ht : 0 < t) : WeightedBinaryCH q D :=
  hasCHDualCert_implies_weightedBinaryCH (F.dual ht)

end PooledTrees


section RankTwo

open Matrix

/-- Contravariant transport, with traversal-order multiplication.
The two displayed relations present the square and shortcut disks. -/
structure RankTwoFlat (q : ℕ) (D : OrientedDigraph n) where
  T : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℝ
  positive : ∀ x y, D.adj x y = true → ∀ i j, 0 < T x y i j
  unit : ∀ x y, D.adj x y = true → ∀ j, ∑ i, T x y i j = 1
  square : ∀ x u v y, D.adj x u = true → D.adj u y = true →
    D.adj x v = true → D.adj v y = true → T x u * T u y = T x v * T v y
  shortcut : ∀ x y z p, D.adj x y = true → DirectedEdgeWord D y p z →
    p ≠ [] → p.length < q → D.adj x z = true →
    T x z = T x y * (p.map fun e => T e.1 e.2).prod

/-- Image of the full probability simplex, including its two endpoints. -/
def rankTwoImage (T : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  {u | ∃ p, PathProbability p ∧ T *ᵥ p = u}

/-- The relative interior in rank two is the open segment between the
columns. This definition keeps the point itself when the columns coincide. -/
def rankTwoOpenImage (T : Matrix (Fin 2) (Fin 2) ℝ) : Set (Fin 2 → ℝ) :=
  openSegment ℝ (T.col 0) (T.col 1)

private lemma rankTwo_edge (F : RankTwoFlat q D) {x y : Fin n} (e : D.adj x y = true)
    {p : Fin 2 → ℝ} (hp : PathProbability p) :
    PathProbability (F.T x y *ᵥ p) ∧ ∀ i, 0 < (F.T x y *ᵥ p) i := by
  have pos (i) : 0 < (F.T x y *ᵥ p) i := by
    obtain ⟨j, hj, h⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun j _ => hp.1 j)).mp
      (show 0 < ∑ j, p j by rw [hp.2]; exact zero_lt_one)
    rw [mulVec_apply_eq_sum]
    exact sum_pos' (fun k _ => mul_nonneg (F.positive x y e i k).le (hp.1 k))
      ⟨j, hj, mul_pos (F.positive x y e i j) h⟩
  refine ⟨⟨fun i => (pos i).le, ?_⟩, pos⟩
  simp only [mulVec_apply_eq_sum]
  rw [sum_comm]
  simp only [← sum_mul, F.unit x y e, one_mul, hp.2]

private lemma rankTwo_word (F : RankTwoFlat q D) {x y : Fin n} {l}
    (w : DirectedEdgeWord D x l y) {p : Fin 2 → ℝ} (hp : PathProbability p) :
    PathProbability ((l.map fun e => F.T e.1 e.2).prod *ᵥ p) ∧
      (l ≠ [] → ∀ i, 0 < ((l.map fun e => F.T e.1 e.2).prod *ᵥ p) i) := by
  induction w with
  | nil => simp [hp]
  | cons e _ ih =>
    simp only [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact ⟨(rankTwo_edge F e ih.1).1, fun _ => (rankTwo_edge F e ih.1).2⟩

private lemma rankTwo_word_of_walk {x y : Fin n} {k : ℕ} (h : D.hasWalk k x y) :
    ∃ l, DirectedEdgeWord D x l y ∧ l.length = k := by
  induction k generalizing x with
  | zero =>
    change x = y at h
    subst x
    exact ⟨[], .nil _, rfl⟩
  | succ k ih =>
    obtain ⟨z, e, u⟩ := h
    obtain ⟨l, hl, hk⟩ := ih u
    exact ⟨_, .cons e hl, by simp [hk]⟩

/-- Pillar 32 (24). A nonempty suffix sends every probability into the
strict simplex. Applying the first edge gives a strict convex combination. -/
theorem RankTwoFlat.shortcut_image (F : RankTwoFlat q D) {x y z : Fin n} {k : ℕ}
    (e : D.adj x y = true) (w : D.hasWalk k y z) (hk : 0 < k) (hq : k < q)
    (f : D.adj x z = true) : rankTwoImage (F.T x z) ⊆ rankTwoOpenImage (F.T x y) := by
  obtain ⟨l, hl, he⟩ := rankTwo_word_of_walk w
  have hn : l ≠ [] := by rintro rfl; simp at he; omega
  rintro _ ⟨p, hp, rfl⟩
  rw [F.shortcut x y z l e hl hn (by omega) f, ← mulVec_mulVec]
  let v := (l.map fun e => F.T e.1 e.2).prod *ᵥ p
  obtain ⟨hv, hs⟩ := rankTwo_word F hl hp
  refine ⟨v 0, v 1, hs hn _, hs hn _, ?_, ?_⟩
  · simpa only [Fin.sum_univ_two] using hv.2
  · ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col, Matrix.transpose_apply, mulVec_apply_eq_sum,
      Fin.sum_univ_two, v, mul_comm]


/-- A dual certificate on the induced block, extended by zero. -/
structure RankTwoBlockDual (q : ℕ) (D : OrientedDigraph n) (B : Finset (Fin n))
    (μ : Fin n → ℝ) : Prop where
  law : PathProbability μ
  support : ∀ x, x ∉ B → μ x = 0
  cap : ∀ x ∈ B, binaryColumnLoad q D μ x ≤ 1

/-- A cyclic node in the unlabelled version of (23). The children supply
their own internal dual probabilities. There is no global disjointness,
covering, or injectivity condition on the list. -/
structure RankTwoList (q L : ℕ) [NeZero L] (D : OrientedDigraph n) where
  F : RankTwoFlat q D
  B : ZMod L → Finset (Fin n)
  nonempty : ∀ i, (B i).Nonempty
  join : ∀ i, ∀ x ∈ B i, ∀ y ∈ B (i+1), D.adj x y = true
  separate : ∀ i, ∀ x ∈ B i, ∀ y ∈ B (i+1), ∀ z, D.adj x z = true →
    z ∉ B i → z ∉ B (i+1) → ¬ rankTwoImage (F.T x z) ⊆ rankTwoOpenImage (F.T x y)

/-- A node enriched by the dual probabilities supplied by its children. -/
structure RankTwoCyclic (q L : ℕ) [NeZero L] (D : OrientedDigraph n)
    extends RankTwoList q L D where
  μ : ZMod L → Fin n → ℝ
  child : ∀ i, RankTwoBlockDual q D (B i) (μ i)

namespace RankTwoCyclic

variable {L : ℕ} [NeZero L] (C : RankTwoCyclic q L D)

def exterior (i : ZMod L) := ((C.B i).biUnion D.outNbrs) \ C.B i

private lemma ext_mem {i : ZMod L} {z : Fin n} :
    z ∈ C.exterior i ↔ (∃ x ∈ C.B i, D.adj x z = true) ∧ z ∉ C.B i := by
  simp [exterior, OrientedDigraph.outNbrs]

private lemma joins {k : ℕ} (hk : 0 < k) {i : ZMod L} {x y : Fin n}
    (hx : x ∈ C.B i) (hy : y ∈ C.B (i+k)) : D.hasWalk k x y := by
  induction k generalizing i x with
  | zero => omega
  | succ k ih =>
    by_cases h : k = 0
    · subst k
      exact ⟨y, C.join i x hx y (by simpa using hy), rfl⟩
    obtain ⟨z, hz⟩ := C.nonempty (i+1)
    have e : i + (↑(k+1 : ℕ) : ZMod L) = i + 1 + k := by push_cast; abel
    rw [e] at hy
    exact ⟨z, C.join i x hx z hz, ih (by omega) hz hy⟩

private lemma noBack (hf : ¬ D.hasDirectedCycleLe q) (i : ZMod L) {k : ℕ}
    (hk : k < q) : Disjoint (C.B i) (C.exterior (i+k)) := by
  refine disjoint_left.mpr ?_
  intro z hz he
  obtain ⟨⟨x, hx, e⟩, hn⟩ := (C.ext_mem.mp he)
  by_cases h : k = 0
  · subst k
    exact hn (by simpa using hz)
  have p := C.joins (by omega : 0 < k) hz hx
  exact hf ⟨k+1, by omega, hk, z, binaryWalkAppend p
    (show D.hasWalk 1 x z from ⟨z, e, rfl⟩)⟩

private lemma noOverlap (hf : ¬ D.hasDirectedCycleLe q) (i : ZMod L) {k : ℕ}
    (hk : 0 < k) (h : k < q) : Disjoint (C.exterior i) (C.exterior (i+k)) := by
  refine disjoint_left.mpr ?_
  intro z hz he
  obtain ⟨⟨x, hx, e⟩, hn⟩ := C.ext_mem.mp hz
  obtain ⟨⟨u, hu, f⟩, _⟩ := C.ext_mem.mp he
  have not_next : z ∉ C.B (i+1) := by
    have a := C.noBack hf (i+1) (show k-1 < q by omega)
    rw [show i + 1 + ((k-1 : ℕ) : ZMod L) = i + k by
      rw [Nat.cast_sub hk, Nat.cast_one]; abel] at a
    exact fun h => disjoint_left.mp a h he
  obtain ⟨y, hy, w⟩ : ∃ y ∈ C.B (i+1), D.hasWalk k y z := by
    cases k with
    | zero => omega
    | succ k =>
      by_cases h0 : k = 0
      · subst k
        exact ⟨u, by simpa using hu, z, f, rfl⟩
      obtain ⟨y, hy⟩ := C.nonempty (i+1)
      rw [show i + (↑(k+1 : ℕ) : ZMod L) = i+1+k by push_cast; abel] at hu
      exact ⟨y, hy, binaryWalkAppend (C.joins (by omega : 0 < k) hy hu)
        (show D.hasWalk 1 u z from ⟨z, f, rfl⟩)⟩
  exact C.separate i x hx y hy z e hn not_next
    (C.F.shortcut_image (C.join i x hx y hy) w hk h e)

def window (i : ZMod L) := C.B i ∪ (range q).biUnion fun k => C.exterior (i+k)

/-- The budget in (26), with equality on the actual union. No overlaps
outside a single q-window are discarded. -/
theorem window_mass (hf : ¬ D.hasDirectedCycleLe q) (w : Fin n → ℝ) (i : ZMod L) :
    (∑ z ∈ C.window i, w z) =
      (∑ z ∈ C.B i, w z) + ∑ k ∈ range q, ∑ z ∈ C.exterior (i+k), w z := by
  have db : Disjoint (C.B i) ((range q).biUnion fun k => C.exterior (i+k)) := by
    refine disjoint_left.mpr fun z hz hm => ?_
    obtain ⟨k, hk, he⟩ := mem_biUnion.mp hm
    exact disjoint_left.mp (C.noBack hf i (mem_range.mp hk)) hz he
  have pair {j k : ℕ} (h : j < k) (hk : k < q) :
      Disjoint (C.exterior (i+j)) (C.exterior (i+k)) := by
    have d := C.noOverlap hf (i+j) (by omega : 0 < k-j) (by omega)
    rwa [show i + j + ((k-j : ℕ) : ZMod L) = i + k by
      rw [Nat.cast_sub h.le]; abel] at d
  have de : Set.PairwiseDisjoint (↑(range q) : Set ℕ) (fun k => C.exterior (i+k)) := by
    intro j hj k hk hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact pair h (mem_range.mp hk)
    · exact (pair h (mem_range.mp hj)).symm
  rw [window, sum_union db, sum_biUnion de]


private lemma block_upper (i : ZMod L) (w : Fin n → ℝ) (hw : ∀ z, 0 ≤ w z) :
    (∑ x, C.μ i x * binaryRowScore q D w x) ≤
      (∑ z ∈ C.B i, w z) + q * (∑ z ∈ C.exterior i, w z) := by
  have hc := C.child i
  have col (z : Fin n) : binaryColumnLoad q D (C.μ i) z * w z ≤
      (if z ∈ C.B i then w z else 0) + q * (if z ∈ C.exterior i then w z else 0) := by
    by_cases hz : z ∈ C.B i
    · have ne : z ∉ C.exterior i := fun e => (C.ext_mem.mp e).2 hz
      rw [ite_eq_left hz, ite_eq_right ne, mul_zero, add_zero]
      exact mul_le_of_le_one_left (hw z) (hc.cap z hz)
    rw [binaryColumnLoad, hc.support z hz, ite_eq_right hz, zero_add, zero_add, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    by_cases h : z ∈ C.exterior i
    · rw [ite_eq_left h]
      exact mul_le_of_le_one_left (hw z) ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => hc.law.1 x)).trans_eq hc.law.2)
    have zero : (∑ x ∈ D.inNbrs z, C.μ i x) = 0 := by
      exact sum_eq_zero fun x hx => hc.support x fun e =>
        h (C.ext_mem.mpr ⟨⟨x, e, (mem_filter.mp hx).2⟩, hz⟩)
    rw [ite_eq_right h, zero, zero_mul]
  have bound := sum_le_sum (s := univ) fun z _ => col z
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter] at bound
  unfold binaryRowScore
  rw [binary_score_pairing]
  exact bound

/-- The summand in the slack bound (25), before division by the list length. -/
noncomputable def loss (w : Fin n → ℝ) (i : ZMod L) : ℝ :=
  (∑ z ∈ (C.window i)ᶜ, w z) +
    ((∑ z ∈ C.B i, w z) + q * (∑ z ∈ C.exterior i, w z) -
    ∑ x, C.μ i x * binaryRowScore q D w x)

private lemma loss_sum (hf : ¬ D.hasDirectedCycleLe q) (w : Fin n → ℝ) :
    (∑ i, C.loss w i) = (L : ℝ) * (∑ z, w z) -
      ∑ i, ∑ x, C.μ i x * binaryRowScore q D w x := by
  let E (i : ZMod L) := ∑ z ∈ C.exterior i, w z
  have shift (k : ℕ) : ∑ i : ZMod L, E (i+k) = ∑ i, E i :=
    Equiv.sum_comp (Equiv.addRight (k : ZMod L)) E
  have cyc : (∑ i : ZMod L, ∑ k ∈ range q, E (i+k)) = q * ∑ i, E i := by
    rw [sum_comm]
    simp only [shift, sum_const, card_range, nsmul_eq_mul]
  have pt (i : ZMod L) : C.loss w i =
      (∑ z, w z) - (∑ k ∈ range q, E (i+k)) + q * E i -
      ∑ x, C.μ i x * binaryRowScore q D w x := by
    have e := sum_add_sum_compl (C.window i) w
    rw [C.window_mass hf] at e
    unfold loss E
    linarith only [e]
  simp only [pt, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_sum, cyc]
  ring

/-- The lower bound (25), including nonnegativity of the entire average.
It holds for any common row floor, in particular the minimum row score. -/
theorem slack (hf : ¬ D.hasDirectedCycleLe q) (w : Fin n → ℝ) (hw : ∀ z, 0 ≤ w z)
    {m : ℝ} (hm : ∀ x, m ≤ binaryRowScore q D w x) :
    0 ≤ (∑ i, C.loss w i) / L ∧ (∑ i, C.loss w i) / L ≤ (∑ z, w z) - m := by
  have pos : 0 < (L : ℝ) := by exact_mod_cast NeZero.pos L
  have lower (i : ZMod L) : m ≤ ∑ x, C.μ i x * binaryRowScore q D w x := by
    have h := sum_le_sum (s := univ) fun x _ =>
      mul_le_mul_of_nonneg_left (hm x) ((C.child i).law.1 x)
    rwa [← sum_mul, (C.child i).law.2, one_mul] at h
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => add_nonneg (sum_nonneg fun z _ => hw z)
      (sub_nonneg.mpr (C.block_upper i w hw))) pos.le
  · have h := sum_le_sum (s := univ) fun i _ => lower i
    rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at h
    rw [div_le_iff₀ pos, C.loss_sum hf]
    linarith only [h]

include C in
/-- Rank-two positive-cone criterion for overlapping cyclic lists. -/
theorem weightedCH (hf : ¬ D.hasDirectedCycleLe q) : WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨x, _⟩ := C.nonempty 0
  obtain ⟨r, _, hr⟩ := exists_min_image univ (binaryRowScore q D w) (univ_nonempty_iff.mpr ⟨x⟩)
  have e := C.slack hf w hw (fun i => hr i (mem_univ _))
  exact ⟨r, sub_nonneg.mp (e.1.trans e.2)⟩

end RankTwoCyclic

private lemma rankTwo_extend {B : Finset (Fin n)} (e : Fin B.card ≃ B)
    (h : WeightedBinaryCH q (binaryInduce D fun i => (e i).val)) :
    ∃ μ, RankTwoBlockDual q D B μ := by
  obtain ⟨p, hp, hm, hc⟩ := weightedBinaryCH_implies_hasCHDualCert h
  let μ (x : Fin n) := if hx : x ∈ B then p (e.symm ⟨x, hx⟩) else 0
  have ext0 (x) (hx : x ∉ B) : μ x = 0 := dite_eq_right hx
  have ext1 (i) : μ (e i).val = p i := by simp [μ, (e i).property]
  have hs (f : Fin n → ℝ) : (∑ x, f x * μ x) = ∑ i, f (e i).val * p i := by
    calc
      _ = ∑ x ∈ B, f x * μ x := (sum_subset (subset_univ B)
        (fun x _ hx => by rw [ext0 x hx, mul_zero])).symm
      _ = ∑ i, f (e i).val * μ (e i).val := by
        rw [e.sum_comp (fun i : B => f i * μ i)]
        exact (B.sum_attach (fun x => f x * μ x)).symm
      _ = _ := sum_congr rfl fun i _ => by rw [ext1]
  refine ⟨μ, ⟨⟨fun x => ?_, ?_⟩, ext0, ?_⟩⟩
  · unfold μ
    split
    · exact hp _
    · exact le_rfl
  · simpa only [one_mul, hm] using hs (fun _ => 1)
  intro y hy
  obtain ⟨i, hi⟩ := e.surjective ⟨y, hy⟩
  have he : (e i).val = y := congrArg Subtype.val hi
  rw [← he, binaryColumnLoad, ext1]
  have H := hs (fun x => if D.adj x (e i).val then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at H
  specialize hc i
  rw [OrientedDigraph.inNbrs, sum_filter, H]
  rw [OrientedDigraph.inNbrs, sum_filter] at hc
  exact hc

/-- A finite recursive certificate. The cyclic step takes certificates on
the induced graphs, with separate flat data permitted at every level. -/
inductive RankTwoCertified (q : ℕ) : {n : ℕ} → OrientedDigraph n → Prop
  | sink {n : ℕ} {D : OrientedDigraph n} {x} (h : D.outNbrs x = ∅) : RankTwoCertified q D
  | node {n L : ℕ} [NeZero L] {D : OrientedDigraph n} (C : RankTwoList q L D)
      (e : ∀ i, Fin (C.B i).card ≃ C.B i)
      (child : ∀ i, RankTwoCertified q (binaryInduce D fun j => (e i j).val)) :
      RankTwoCertified q D

theorem RankTwoCertified.weightedCH (h : RankTwoCertified q D)
    (hf : ¬ D.hasDirectedCycleLe q) : WeightedBinaryCH q D := by
  induction h with
  | sink hs => exact weightedBinaryCH_of_sink hs
  | node C e _ ih =>
    choose μ hμ using fun i => rankTwo_extend (e i) (ih i (binaryInduce_qfree hf _))
    exact (RankTwoCyclic.mk C μ hμ).weightedCH hf

end RankTwo

end DATG.Capstone

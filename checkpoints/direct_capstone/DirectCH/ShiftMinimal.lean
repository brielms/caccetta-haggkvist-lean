import checkpoints.direct_capstone.DirectCH.ShiftInverse

/-! # Essential arcs at a first shifted failure

An inverse entry tests whether a given arc can be erased while retaining
strict shifted feasibility. Taking a minimal subgraph makes all reverse
arc entries of the inverse at least the reciprocal of the cutoff.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.UnitLoads
open Finset
open scoped Matrix
noncomputable section

variable {V : Type*} [Fintype V] {D E : V → V → Prop}
    [DecidableRel D] [DecidableRel E] {q : ℕ}

/-- A first shifted failure in which every arc is necessary. -/
structure ShiftMinimal (D : V → V → Prop) [DecidableRel D] (q : ℕ) : Prop
    extends ShiftFirst D q where
  minimal : ∀ (E : V → V → Prop) [DecidableRel E], (∀ i j, E i j → D i j) →
    ShiftFirst E q → ∀ i j, D i j → E i j

namespace ShiftFirst

variable (F : ShiftFirst D q)
include F

/-- Minimize the arc set while retaining the same vertices and cutoff. -/
theorem minimal_subgraph :
    ∃ (E : V → V → Prop) (_ : DecidableRel E),
      (∀ i j, E i j → D i j) ∧ ShiftMinimal E q := by
  classical
  let arcs (G : V → V → Prop) [DecidableRel G] :=
    univ.filter fun p : V × V => G p.1 p.2
  have ex : ∃ n : ℕ, ∃ (G : V → V → Prop) (_ : DecidableRel G),
      (∀ i j, G i j → D i j) ∧ ShiftFirst G q ∧ (arcs G).card = n :=
    ⟨_, D, inferInstance, fun _ _ h => h, F, rfl⟩
  obtain ⟨G, _, sub, first, count⟩ := Nat.find_spec ex
  refine ⟨G, inferInstance, sub, first, ?_⟩
  intro B _ bg fail i j ij
  by_contra miss
  have lt : arcs B ⊂ arcs G := by
    refine ⟨fun p h => mem_filter.mpr ⟨mem_univ _, bg _ _ (mem_filter.mp h).2⟩, ?_⟩
    exact fun inc => miss (mem_filter.mp (inc (show (i, j) ∈ arcs G from
      mem_filter.mpr ⟨mem_univ _, ij⟩))).2
  have bound : Nat.find ex ≤ (arcs B).card :=
    Nat.find_min' ex ⟨B, inferInstance, fun _ _ h => sub _ _ (bg _ _ h), fail, rfl⟩
  exact (card_lt_card lt).not_ge (count ▸ bound)

/-- Any extension preserving freeness is again a first shifted failure. -/
theorem extend (sub : ∀ i j, D i j → E i j) (free : IsQFree E q) :
    ShiftFirst E q := by
  obtain ⟨w, pos, rows⟩ := F.strict
  refine ⟨F.hq, free, F.prior, F.least, w, pos, fun i => (rows i).trans_le ?_⟩
  have inc : outN D i ⊆ outN E i :=
    fun j h => mem_outN.mpr (sub i j (mem_outN.mp h))
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg inc (fun j _ _ => (pos j).le)) (Nat.cast_nonneg _)) _

variable [Nonempty V] [DecidableEq V]

/-- If the reverse entry is small, increasing the slack at the tail
pays for deleting the arc. -/
theorem erase_arc {i j : V} (ij : D i j)
    (small : (q : ℝ) * shiftInverse D q j i < 1) :
    let E := fun u v => D u v ∧ (u ≠ i ∨ v ≠ j)
    let _ : DecidableRel E := fun u v => inferInstanceAs
      (Decidable (D u v ∧ (u ≠ i ∨ v ≠ j)))
    ShiftFirst E q := by
  let B := fun u v => D u v ∧ (u ≠ i ∨ v ≠ j)
  let _ : DecidableRel B := fun u v => inferInstanceAs
    (Decidable (D u v ∧ (u ≠ i ∨ v ≠ j)))
  obtain ⟨w, pos, rows⟩ := F.strict
  let p := fun a => shiftInverse D q a i
  let t := (q : ℝ) * w j / (1 - (q : ℝ) * p j)
  have den : 0 < 1 - (q : ℝ) * p j := sub_pos.mpr small
  have tp : 0 ≤ t := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pos j).le) den.le
  let z := fun a => w a + t * p a
  have cost : (q : ℝ) * z j = t := by
    have eq : t * (1 - (q : ℝ) * p j) = (q : ℝ) * w j :=
      div_mul_cancel₀ _ den.ne'
    unfold z
    linarith only [eq]
  change ShiftFirst B q
  refine ⟨F.hq, isQFree_mono (fun _ _ h => h.1) F.free, F.prior, F.least, z,
    fun a => add_pos_of_pos_of_nonneg (pos a) (mul_nonneg tp (F.inverse_nonneg a i)), ?_⟩
  intro a
  have slack : (∑ b, z b) + (if a = i then t else 0) <
      z a + (q : ℝ) * ∑ b ∈ outN D a, z b := by
    have col : p a + (q : ℝ) * (∑ b ∈ outN D a, p b) - ∑ b, p b =
        (if a = i then 1 else 0) := F.column a i
    have weighted := congrArg (fun r : ℝ => t * r) col
    simp only [mul_ite, mul_one, mul_zero] at weighted
    simp only [z, sum_add_distrib, ← mul_sum]
    linarith only [rows a, weighted]
  by_cases e : a = i
  · subst a
    have eq : outN B i = (outN D i).erase j := by
      ext b
      simp [mem_outN, B, and_comm]
    rw [eq]
    rw [ite_eq_left rfl] at slack
    have cut := sum_erase_add _ z (show j ∈ outN D i from mem_outN.mpr ij)
    rw [← cut] at slack
    linarith only [cost, slack]
  have eq : outN B a = outN D a := by ext b; simp [mem_outN, B, e]
  simpa only [eq, ite_eq_right e, add_zero] using slack

/-- Adding an arc to a first shifted failure, possibly together with
other arcs, places its new reverse entry strictly below the threshold. -/
theorem added_arc_bound (G : ShiftFirst E q) (sub : ∀ i j, E i j → D i j)
    {i j : V} (ij : D i j) (miss : ¬ E i j) :
    (q : ℝ) * shiftInverse D q j i < 1 := by
  let p := fun a => shiftInverse E q a i
  let c := 1 + (q : ℝ) * p j
  have nn (a) : 0 ≤ p a := G.inverse_nonneg a i
  have inc (a) : outN E a ⊆ outN D a :=
    fun b h => mem_outN.mpr (sub a b (mem_outN.mp h))
  have weak (a) : c * (if a = i then 1 else 0) ≤ (shiftMat D q *ᵥ p) a := by
    have col : p a + (q : ℝ) * (∑ b ∈ outN E a, p b) - ∑ b, p b =
        (if a = i then 1 else 0) := G.column a i
    rw [shiftMat_load]
    by_cases e : a = i
    · subst a
      have inside : insert j (outN E i) ⊆ outN D i :=
        insert_subset (mem_outN.mpr ij) (inc i)
      have add := sum_le_sum_of_subset_of_nonneg inside (fun b _ _ => nn b)
      rw [sum_insert (by simp [mem_outN, miss])] at add
      rw [ite_eq_left rfl] at col ⊢
      unfold c
      linarith only [col, mul_le_mul_of_nonneg_left add (Nat.cast_nonneg (α := ℝ) q)]
    rw [ite_eq_right e] at col ⊢
    have add := sum_le_sum_of_subset_of_nonneg (inc a) (fun b _ _ => nn b)
    linarith only [col, mul_le_mul_of_nonneg_left add (Nat.cast_nonneg (α := ℝ) q)]
  have back := F.signed_nonneg (p - c • fun a => shiftInverse D q a i) (by
    intro a
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [shiftMat_load D q (fun b => shiftInverse D q b i), F.column]
    exact sub_nonneg.mpr (weak a)) j
  change 0 ≤ p j - c * shiftInverse D q j i at back
  have ne : j ≠ i := fun e => isQFree_irrefl (by have := F.hq; omega) F.free i (e ▸ ij)
  have positive := F.offdiag_pos ne
  unfold c at back
  by_contra! large
  linarith only [positive, back, mul_le_mul_of_nonneg_right large (nn j)]

end ShiftFirst

/-- A literal failure gives a first shifted failure with no removable arc. -/
theorem shiftMinimal_of_not_CH (h : ¬ CH.CaccettaHaggkvistConjecture) :
    ∃ q m, 0 < m ∧ ∃ (D : Fin m → Fin m → Prop) (_ : DecidableRel D),
      ShiftMinimal D q := by
  obtain ⟨q, m, pos, D, _, F, _⟩ := shiftFirst_of_not_CH h
  obtain ⟨E, _, _, G⟩ := F.minimal_subgraph
  exact ⟨q, m, pos, E, inferInstance, G⟩

namespace ShiftMinimal
variable [Nonempty V] [DecidableEq V] (F : ShiftMinimal D q)
include F

/-- Every reverse arc entry costs at least one unit after scaling by q. -/
theorem arc_bound {i j : V} (ij : D i j) :
    1 ≤ (q : ℝ) * shiftInverse D q j i := by
  by_contra! small
  have G := F.toShiftFirst.erase_arc ij small
  have h := F.minimal _ (fun _ _ e => e.1) G i j ij
  exact h.2.elim (fun e => e rfl) (fun e => e rfl)

/-- Minimality of the arc set persists on reversing all arcs. -/
theorem reverse : ShiftMinimal (revAdj D) q := by
  refine ⟨F.toShiftFirst.reverse, ?_⟩
  intro E _ sub first i j ij
  exact F.minimal (revAdj E) (fun u v h => sub v u h) first.reverse j i ij

/-- Scaling an inverse column combination by q covers all the
incoming slack at every vertex. -/
theorem incoming_le (u : V → ℝ) (nn : ∀ i, 0 ≤ u i) (j : V) :
    (∑ i ∈ inN D j, u i) ≤ (q : ℝ) * (shiftInverse D q *ᵥ u) j := by
  change _ ≤ (q : ℝ) * ∑ i, shiftInverse D q j i * u i
  rw [mul_sum]
  refine le_trans (b := ∑ i ∈ inN D j, (q : ℝ) * (shiftInverse D q j i * u i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    rw [← mul_assoc]
    exact le_mul_of_one_le_left (nn i) (F.arc_bound (mem_inN.mp hi))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (F.toShiftFirst.inverse_nonneg j i) (nn i))

/-- The transpose inequality covers all outgoing slack. -/
theorem outgoing_le (v : V → ℝ) (nn : ∀ i, 0 ≤ v i) (j : V) :
    (∑ i ∈ outN D j, v i) ≤ (q : ℝ) * ((shiftInverse D q)ᵀ *ᵥ v) j := by
  have h := F.reverse.incoming_le v nn j
  rw [shiftInverse_reverse] at h
  exact h

end ShiftMinimal

end
end LeanCH.DirectCapstone.UnitLoads

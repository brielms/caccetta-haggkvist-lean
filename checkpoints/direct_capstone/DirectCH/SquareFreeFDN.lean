import checkpoints.direct_capstone.DirectCH.SeymourMinimum

/-! # The full fractional nonedge floor three in the absence of directed squares -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone
open Finset
noncomputable section
namespace SquareFreeFDN

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {x h : V → ℝ}

omit [Fintype V] [DecidableEq V] in
/-- Pull a restricted sum back to the original vertex set. -/
private lemma restrict_sum (S : Finset V) (f : V → ℝ) :
    (∑ i : S, f i.1) = ∑ i ∈ S, f i :=
  (sum_subtype S (fun _ => Iff.rfl) f).symm

omit [DecidableEq V] in
private lemma keep (S : Finset V) (f : V → ℝ) (zero : ∀ i, i ∉ S → f i = 0) :
    (∑ i : S, f i.1) = ∑ i, f i := by
  rw [restrict_sum]
  exact sum_subset (subset_univ S) fun i _ => zero i

theorem induced (nn : ∀ i, 0 ≤ x i) (S : Finset V) :
    nonEdgeQuad (fun i j : S => D i.1 j.1) (fun i => x i.1) ≤ nonEdgeQuad D x := by
  have bound (i : S) :
      nonEdgeLoad (fun i j : S => D i.1 j.1) (fun k => x k.1) i ≤
        nonEdgeLoad D x i.1 := by
    unfold nonEdgeLoad
    simp only [ne_eq, Subtype.ext_iff]
    rw [restrict_sum S (fun j => if i.1 ≠ j ∧ ¬D i.1 j ∧ ¬D j i.1 then x j else 0)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => by
      split_ifs
      · exact nn _
      · exact le_rfl
  rw [nonEdgeQuad_eq_sum_nonEdgeLoad, nonEdgeQuad_eq_sum_nonEdgeLoad]
  apply le_trans (b := ∑ i : S, x i.1 * nonEdgeLoad D x i.1)
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (nn _)
  rw [restrict_sum S (fun i => x i * nonEdgeLoad D x i)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    mul_nonneg (nn i) (sum_nonneg fun j _ => by split_ifs; exact nn _; exact le_rfl)

omit [DecidableEq V] in
theorem floor_on (S : Finset V) (dom : ∀ i, 1 ≤ inLoad D x i)
    (closed : ∀ i ∈ S, ∀ j, D j i → j ∉ S → x j = 0) :
    ∀ i : S, 1 ≤ inLoad (fun j k : S => D j.1 k.1) (fun j => x j.1) i := by
  intro i
  apply (dom i.1).trans_eq
  unfold inLoad
  rw [sum_inN_eq, sum_inN_eq]
  symm
  exact keep S (fun j => if D j i.1 then x j else 0) fun j hj => by
    split_ifs with e
    · exact closed i.1 i.2 j e hj
    · rfl

/-- Homogeneous form of the two-path estimate. -/
theorem two_paths (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (pos : 0 < ∑ i, x i) {c : ℝ} (floor : ∀ i, c ≤ inLoad D x i) :
    6 * c * (∑ i, x i) ≤ (∑ i, x i) ^ 2 + 2 * nonEdgeQuad D x := by
  let M := ∑ i, x i
  have mp : 0 < M := pos
  have z := fourFree_oneVecCH_q3_sharp hf
    (p := fun i => M⁻¹ * x i) (c := M⁻¹ * c)
    (fun i => mul_nonneg (inv_nonneg.mpr mp.le) (nn i))
    (by rw [← mul_sum]; exact inv_mul_cancel₀ mp.ne')
    (fun i => by rw [inLoad_scale]; exact mul_le_mul_of_nonneg_left (floor i) (by positivity))
  rw [nonEdgeQuad_scale] at z
  have b : M⁻¹ * c ≤ 1 / 6 + 1 / 3 * (M⁻¹ ^ 2 * nonEdgeQuad D x) :=
    le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (sum_nonneg fun _ _ => sq_nonneg _))) z
  change 6 * c * M ≤ M ^ 2 + 2 * nonEdgeQuad D x
  field_simp at b
  linarith

/-- The floor in the reverse application is only required on positive coordinates. -/
theorem support_paths (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (pos : 0 < ∑ i, x i) {c : ℝ} (floor : ∀ i, 0 < x i → c ≤ inLoad D x i) :
    6 * c * (∑ i, x i) ≤ (∑ i, x i) ^ 2 + 2 * nonEdgeQuad D x := by
  let S := univ.filter fun i => 0 < x i
  have zero (i) (hi : i ∉ S) : x i = 0 :=
    le_antisymm (not_lt.mp fun p => hi (mem_filter.mpr ⟨mem_univ _, p⟩)) (nn i)
  have total := keep S x zero
  have floor' (i : S) : c ≤ inLoad (fun j k : S => D j.1 k.1) (fun j => x j.1) i := by
    refine (floor i.1 (mem_filter.mp i.2).2).trans_eq ?_
    unfold inLoad
    rw [sum_inN_eq, sum_inN_eq]
    exact (keep S (fun j => if D j i.1 then x j else 0)
      fun j hj => by simp [zero j hj]).symm
  have t := two_paths (isQFree_subtype hf (fun i => i ∈ S)) (fun i => nn i.1)
    (by rw [total]; exact pos) floor'
  rw [total] at t
  linarith [induced (D := D) nn S]

/-- A positive member of a neighborhood with small internal out-load. -/
theorem small_internal (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (S : Finset V) (sp : 0 < ∑ i ∈ S, x i) :
    ∃ j ∈ S, 0 < x j ∧ (∑ k ∈ outN D j ∩ S, x k) ≤ (∑ i ∈ S, x i) / 3 := by
  let T := S.filter fun i => 0 < x i
  let M := ∑ i ∈ S, x i
  have mp : 0 < M := sp
  have same (F : V → Prop) [DecidablePred F] :
      (∑ i : T, if F i.1 then x i.1 else 0) = ∑ i ∈ S, if F i then x i else 0 := by
    rw [restrict_sum T (fun i => if F i then x i else 0)]
    refine sum_subset (filter_subset _ _) fun i hi h => ?_
    have z := le_antisymm (not_lt.mp fun p => h (mem_filter.mpr ⟨hi,p⟩)) (nn i)
    simp [z]
  have total : (∑ i : T, x i.1) = M := by simpa [M] using same (fun _ => True)
  obtain ⟨j, hj⟩ := weighted_CH3_of_fourFree (isQFree_subtype hf (fun i => i ∈ T))
    (q := fun i => M⁻¹ * x i.1) (fun i => mul_nonneg (by positivity) (nn i.1))
    (by rw [← mul_sum, total, inv_mul_cancel₀ mp.ne'])
  refine ⟨j.1, (mem_filter.mp j.2).1, (mem_filter.mp j.2).2, ?_⟩
  unfold outLoad at hj
  rw [← mul_sum, inv_mul_eq_div, div_le_iff₀ mp, sum_outN_eq, same (D j.1)] at hj
  have eq : outN D j.1 ∩ S = S.filter (D j.1) := by
    ext i
    simp [mem_outN, and_comm]
  rw [eq, sum_filter]
  change _ ≤ M / 3
  linarith


private lemma gap_flip (D : V → V → Prop) [DecidableRel D] (w : V → ℝ) (i : V) :
    nonEdgeLoad (revAdj D) w i = nonEdgeLoad D w i := by
  unfold nonEdgeLoad revAdj
  exact sum_congr rfl fun j _ => by simp [and_comm]

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma no_loop (hf : IsQFree D 4) (i) : ¬D i i :=
  fun e => hf 1 (by decide) (by decide) i ⟨_, e, rfl⟩

omit [Fintype V] [DecidableEq V] [DecidableRel D] in
private lemma second_gap (hf : IsQFree D 4) {i j k : V} (ij : D i j)
    (jk : D j k) (miss : ¬D i k) : i ≠ k ∧ ¬D i k ∧ ¬D k i := by
  refine ⟨?_, miss, fun ki => hf 3 (by decide) (by decide) i ⟨j, ij, k, jk, i, ki, rfl⟩⟩
  rintro rfl
  exact hf 2 (by decide) (by decide) i ⟨j, ij, i, jk, rfl⟩

private lemma exit_bound (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    {i j} (ij : D i j) :
    outLoad D x j ≤ (∑ k ∈ outN D j ∩ outN D i, x k) + nonEdgeLoad D x i := by
  have eq : outN D j ∩ outN D i = univ.filter (fun k => D j k ∧ D i k) := by
    ext
    simp [mem_outN]
  unfold outLoad nonEdgeLoad
  rw [eq, sum_outN_eq, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  by_cases jk : D j k
  · by_cases ik : D i k
    · simp [jk, ik]
    · simp [jk, ik, second_gap hf ij jk ik]
  simp only [jk, false_and, ↓reduceIte, zero_add]
  split_ifs
  · exact nn _
  exact le_rfl

private lemma parent_bound (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    {i j} (ij : D i j) :
    x i + inLoad D x i ≤ inLoad D x j + nonEdgeLoad D x j := by
  have main := exit_bound (isQFree_revAdj hf) nn (i := j) (j := i) ij
  rw [gap_flip] at main
  change inLoad D x i ≤ (∑ k ∈ inN D i ∩ inN D j, x k) + nonEdgeLoad D x j at main
  have sub : insert i (inN D i ∩ inN D j) ⊆ inN D j :=
    insert_subset (mem_inN.mpr ij) inter_subset_right
  have b := sum_le_sum_of_subset_of_nonneg (f := x) sub (fun k _ _ => nn k)
  rw [sum_insert (fun hi => no_loop hf i (mem_inN.mp (mem_inter.mp hi).1))] at b
  unfold inLoad at *
  linarith

/-- Every tight head sees at least two thirds of a unit of missing mass. -/
theorem tight_gap (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (dom : ∀ i, 1 ≤ inLoad D x i) {i} (hi : inLoad D x i = 1) :
    2 / 3 ≤ nonEdgeLoad D x i := by
  have rev := isQFree_revAdj hf
  have pos : 0 < ∑ j ∈ outN (revAdj D) i, x j := zero_lt_one.trans_le (dom i)
  obtain ⟨j, hj, _, small⟩ := small_internal rev nn _ pos
  have bound := exit_bound rev nn (mem_outN.mp hj)
  rw [gap_flip] at bound
  have lo : 1 ≤ outLoad (revAdj D) x j := dom j
  change (∑ k ∈ outN (revAdj D) j ∩ outN (revAdj D) i, x k) ≤ inLoad D x i / 3 at small
  linarith

/-- Reverse pricing at the same vertex pays for its entire incoming load
and its own price. -/
theorem row_bound (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i) (hn : ∀ i, 0 ≤ h i)
    (tight : ∀ i, 0 < h i → inLoad D x i = 1)
    (eq : ∀ i, nonEdgeLoad D x i = outLoad D h i)
    (i : V) (gp : 0 < nonEdgeLoad D x i) :
    x i + inLoad D x i ≤ 1 + nonEdgeLoad D x i / 3 + nonEdgeLoad D h i := by
  rw [eq] at gp
  obtain ⟨j, hj, hp, small⟩ := small_internal hf hn (outN D i) gp
  have edge := mem_outN.mp hj
  have par := parent_bound hf nn edge
  rw [tight j hp, eq] at par
  rw [eq]
  change _ ≤ outLoad D h i / 3 at small
  linarith [exit_bound hf hn edge]

/-- The two applications pin the same mass to disjoint intervals below three. -/
theorem scalar {M G B : ℝ} (m : 2 < M) (g : 0 < G)
    (primal : 6 * M ≤ M ^ 2 + 2 * G) (dual : 4 * G + 4 * B ≤ 3 * G ^ 2)
    (upper : M ^ 2 ≤ 2 * M + 5 * G / 3 + 2 * B) : 3 < G := by
  by_contra! bad
  have b : B ≤ 15 / 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr bad) (show 0 ≤ 3 * G + 5 by positivity)]
  have sm : M < 47 / 10 := by
    by_contra! h
    nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr sm.le) (sub_nonneg.mpr m.le)]

theorem positive (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (dom : ∀ i, 1 ≤ inLoad D x i) (paid : ∀ i, 0 < nonEdgeLoad D x i)
    (hn : ∀ i, 0 ≤ h i) (tight : ∀ i, 0 < h i → inLoad D x i = 1)
    (eq : ∀ i, nonEdgeLoad D x i = outLoad D h i)
    (tot : ∑ i, h i = nonEdgeQuad D x) (mp : 0 < ∑ i, x i)
    (gp : 0 < nonEdgeQuad D x) : 3 < nonEdgeQuad D x := by
  have hf2 : IsQFree D 2 := fun k hk le => hf k hk (by omega)
  let M := ∑ i, x i
  let G := nonEdgeQuad D x
  let B := ∑ i, h i * outLoad D h i
  let L := ∑ i, x i * inLoad D x i
  let X := ∑ i, (x i) ^ 2
  have xn : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have part : M ^ 2 = X + 2 * L + G := by
    unfold M X L G
    rw [sum_mul_inLoad_eq_outLoad]
    exact oriented_quad_partition hf2 x
  have arc : M ≤ L := sum_le_sum fun i _ => by
    simpa using mul_le_mul_of_nonneg_left (dom i) (nn i)
  have large : 2 < M := by
    change 0 < M at mp
    change 0 < G at gp
    nlinarith
  have low := two_paths hf nn mp dom
  have rev := support_paths (isQFree_revAdj hf) hn (tot.trans_gt gp)
    (c := 2 / 3) (fun j hj => (tight_gap hf nn dom (tight j hj)).trans_eq (eq j))
  have flip : nonEdgeQuad (revAdj D) h = nonEdgeQuad D h := by
    rw [nonEdgeQuad_eq_sum_nonEdgeLoad, nonEdgeQuad_eq_sum_nonEdgeLoad]
    simp_rw [gap_flip]
  rw [flip, tot] at rev
  have dual : 4 * G + 4 * B ≤ 3 * G ^ 2 := by
    have hp := oriented_quad_partition hf2 h
    rw [tot] at hp
    have hs : 0 ≤ ∑ i, (h i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    unfold G B
    linarith
  have cross : (∑ i, x i * nonEdgeLoad D h i) = B := by
    rw [sum_mul_nonEdgeLoad_symm]
    simp_rw [eq]
    rfl
  have upper : X + L ≤ M + G / 3 + B := by
    have r := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (row_bound hf nn hn tight eq i (paid i)) (nn i)
    simp only [mul_add, sum_add_distrib, ← mul_div_assoc, ← sum_div, mul_one, ← sq] at r
    rw [← nonEdgeQuad_eq_sum_nonEdgeLoad, cross] at r
    exact r
  refine scalar (B := B) large gp ?_ dual ?_
  · simpa using low
  · change M ^ 2 ≤ 2 * M + 5 * G / 3 + 2 * B
    linarith


private lemma lacks_gap (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (dom : ∀ i, 1 ≤ inLoad D x i)
    (bad : ¬ ((∀ i, 0 < x i) ∧ ∀ i, 0 < nonEdgeLoad D x i)) :
    ∃ S : Finset V, S.Nonempty ∧ S.card < Fintype.card V ∧
      ∀ i : S, 1 ≤ inLoad (fun j k : S => D j.1 k.1) (fun j => x j.1) i := by
  by_cases pos : ∀ i, 0 < x i
  · obtain ⟨i, hi⟩ := not_forall.mp (fun h => bad ⟨pos,h⟩)
    have ne : (inN D i).Nonempty := by
      by_contra! emp
      have h := dom i
      norm_num [inLoad, emp] at h
    refine ⟨inN D i, ne, card_lt_univ_of_notMem
      (fun h => no_loop hf i (mem_inN.mp h)), floor_on _ dom ?_⟩
    intro j hj k kj outside
    have miss : ¬D k i := fun e => outside (mem_inN.mpr e)
    have ji : D j i := mem_inN.mp hj
    have gap := second_gap (isQFree_revAdj hf) (i := i) (j := j) (k := k) ji kj miss
    have term : x k ≤ nonEdgeLoad (revAdj D) x i := by
      unfold nonEdgeLoad
      apply le_trans (b := if i ≠ k ∧ ¬ revAdj D i k ∧ ¬ revAdj D k i then x k else 0)
      · rw [ite_eq_left gap]
      exact single_le_sum (f := fun a => if i ≠ a ∧ ¬ revAdj D i a ∧ ¬ revAdj D a i then x a else 0)
        (fun a _ => by split_ifs; exact nn a; exact le_rfl) (mem_univ k)
    rw [gap_flip] at term
    exact (hi ((pos k).trans_le term)).elim
  · push Not at pos
    obtain ⟨i, hi⟩ := pos
    let S := univ.filter fun j => 0 < x j
    have zero (j) (h : j ∉ S) : x j = 0 :=
      le_antisymm (not_lt.mp fun p => h (mem_filter.mpr ⟨mem_univ _, p⟩)) (nn j)
    have ne : S.Nonempty := by
      by_contra no
      have le : inLoad D x i ≤ 0 := sum_nonpos fun j _ => (zero j fun h => no ⟨j,h⟩).le
      linarith [dom i]
    exact ⟨S, ne, card_lt_univ_of_notMem (fun h => hi.not_gt (mem_filter.mp h).2),
      floor_on S dom (fun _ _ j _ => zero j)⟩

theorem strict [Nonempty V] (hf : IsQFree D 4) (nn : ∀ i, 0 ≤ x i)
    (dom : ∀ i, 1 ≤ inLoad D x i) : 3 < nonEdgeQuad D x := by
  induction card : Fintype.card V using Nat.strong_induction_on generalizing V with
  | h n ih =>
    obtain ⟨w, wn, dw, best⟩ := fdnMinimum_exists nn dom
    apply lt_of_lt_of_le _ (best x nn dom)
    by_cases h : (∀ i, 0 < w i) ∧ ∀ i, 0 < nonEdgeLoad D w i
    · obtain ⟨μ, mn, ht, eq, tot⟩ := fdnMinimum_multiplier best h.1 dw
      have wp : 0 < ∑ i, w i := sum_pos (fun i _ => h.1 i) univ_nonempty
      have gp : 0 < nonEdgeQuad D w := by
        rw [nonEdgeQuad_eq_sum_nonEdgeLoad]
        exact sum_pos (fun i _ => mul_pos (h.1 i) (h.2 i)) univ_nonempty
      exact positive hf wn dw h.2 mn ht eq tot wp gp
    obtain ⟨S, ne, lt, feasible⟩ := lacks_gap hf wn dw h
    let _ : Nonempty S := ⟨⟨ne.choose,ne.choose_spec⟩⟩
    have child := ih S.card (lt.trans_eq card) (isQFree_subtype hf (fun i => i ∈ S))
      (fun i => wn i.1) feasible (Fintype.card_coe S)
    exact child.trans_le (induced wn S)

end SquareFreeFDN

/-- Strict cutoff-three fractional nonedge bound on every nonempty 4-free graph. -/
theorem fracDomNonedge_three_of_fourFree {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {R : W → W → Prop} [DecidableRel R] (hf : IsQFree R 4) :
    FracDomNonedge 3 R := by
  intro w nn dom
  exact le_trans (by norm_num [fdnConst] : fdnConst 3 ≤ 3) (SquareFreeFDN.strict hf nn dom).le
end
end LeanCH.DirectCapstone

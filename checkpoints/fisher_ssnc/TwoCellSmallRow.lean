import checkpoints.fisher_ssnc.SeymourHomotopy
import LeanCH.BR.BRWeightedRealDual
import LeanCH.BR.BRWeightedSmallRow

/-! Weighted triangle cutoff for partitions with two equitable cells. -/

namespace LeanCH.Fisher.TwoCell
open Finset LeanCH.BR.BRq2 LeanCH.BR.BRq3 LeanCH.BR.BR45 LeanCH.BR.WeightedSD

/-- The outdegree from a source vertex into the target cell is constant, and the
indegree of a target vertex from the source cell is constant. -/
def EquitableBlock (D : CH.Digraph) (S T : Finset ℕ) : Prop :=
  (∀ u ∈ S, ∀ v ∈ S, (outN D T u).card = (outN D T v).card) ∧
  (∀ u ∈ T, ∀ v ∈ T, (inN D S u).card = (inN D S v).card)

private def entry (D : CH.Digraph) (u v : ℕ) : ℝ :=
  (if u = v then 1 else 0) + 3 * (if D u v = true then 1 else 0) - 1

private theorem sum_entry (D : CH.Digraph) (T : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) :
    (∑ j ∈ T, entry D u j * w j) =
      (if u ∈ T then w u else 0) + 3 * realOutW D T w u - realMass T w := by
  simp [entry, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib,
    mul_sum, mul_ite, realOutW, realMass]

private theorem sum_entry_transpose (D : CH.Digraph) (T : Finset ℕ) (w : ℕ → ℝ) (u : ℕ) :
    (∑ j ∈ T, entry D j u * w j) =
      (if u ∈ T then w u else 0) + 3 * realInW D T w u - realMass T w := by
  simp [entry, sub_mul, add_mul, ite_mul, sum_sub_distrib, sum_add_distrib,
    mul_sum, mul_ite, realInW, realMass]

/-- A weighted Seymour row in the payoff 2K + Kᵀ, where K = I + 3A − J. -/
private theorem mixed_small {D : CH.Digraph} {V : Finset ℕ} (hV : V.Nonempty)
    (free : QFree D V 3) (w : ℕ → ℝ) (nonneg : ∀ v ∈ V, 0 ≤ w v) :
    ∃ u ∈ V, (∑ j ∈ V, (2 * entry D u j + entry D j u) * w j) ≤ 0 := by
  classical
  let : Nonempty V := ⟨⟨hV.choose, hV.choose_spec⟩⟩
  let A := fun i j : V => D i j = true
  have ori (i j : V) (e : A i j) : ¬ A j i := digonfree free (by decide) i.2 j.2 e
  have tri (i j k : V) (ij : A i j) (jk : A j k) (ki : A k i) : False :=
    free i 3 (by decide) (by decide) (.step j.2 ij (.step k.2 jk (.step i.2 ki (.refl _))))
  obtain ⟨u, h⟩ := mixed_row_of_law ori tri (weighted_seymour_from_project ori)
    (fun i : V => w i) (fun i => nonneg i i.2)
  have restrictWeight (P : ℕ → Prop) [DecidablePred P] :
      weight (fun i : V => w i) (fun i => P i) = ∑ j ∈ V, if P j then w j else 0 := by
    calc
      _ = ∑ j ∈ V, w j * bit (P j) := Finset.sum_attach V (fun j => w j * bit (P j))
      _ = _ := by simp [bit, mul_ite]
  change w u + (2 + 0) * weight (fun i : V => w i) (fun i => D u i = true) +
    (1 - 0) * weight (fun i : V => w i) (fun i => D i u = true) ≤ ∑ i : V, w i at h
  rw [restrictWeight (fun j => D u j = true), restrictWeight (fun j => D j u = true),
    Finset.sum_coe_sort] at h
  change w u + (2 + 0) * realOutW D V w u + (1 - 0) * realInW D V w u ≤ realMass V w at h
  refine ⟨u, u.2, ?_⟩
  simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, sum_entry, sum_entry_transpose,
    ite_eq_left u.2]
  linarith only [h]

/-- A block of the payoff kernel has the same mean on every row and on every column. -/
private structure BlockMean (D : CH.Digraph) (S T : Finset ℕ) (a : ℝ) : Prop where
  rows : ∀ u ∈ S, ∑ j ∈ T, entry D u j = (T.card : ℝ) * a
  cols : ∀ j ∈ T, ∑ u ∈ S, entry D u j = (S.card : ℝ) * a

private theorem block_mean {D : CH.Digraph} {S T : Finset ℕ} (hne : S.Nonempty)
    (hne' : T.Nonempty) (htype : S = T ∨ Disjoint S T) (h : EquitableBlock D S T) :
    ∃ a, BlockMean D S T a := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨t, ht⟩ := hne'
  have membership {U W : Finset ℕ} (htype : U = W ∨ Disjoint U W)
      {i j : ℕ} (hi : i ∈ U) (hj : j ∈ U) : (i ∈ W) ↔ (j ∈ W) := by
    rcases htype with rfl | dis
    · exact ⟨fun _ => hj, fun _ => hi⟩
    · exact ⟨fun h => (Finset.disjoint_left.mp dis hi h).elim,
        fun h => (Finset.disjoint_left.mp dis hj h).elim⟩
  have rowForm (u : ℕ) : (∑ j ∈ T, entry D u j) =
      (if u ∈ T then (1 : ℝ) else 0) + 3 * (outN D T u).card - T.card := by
    simpa [realOutW, realMass, outN] using sum_entry D T (fun _ => 1) u
  have colForm (j : ℕ) : (∑ u ∈ S, entry D u j) =
      (if j ∈ S then (1 : ℝ) else 0) + 3 * (inN D S j).card - S.card := by
    simpa [realInW, realMass, inN] using sum_entry_transpose D S (fun _ => 1) j
  let R := ∑ j ∈ T, entry D s j
  let C := ∑ u ∈ S, entry D u t
  have rows (i) (hi : i ∈ S) : ∑ j ∈ T, entry D i j = R := by
    dsimp [R]
    rw [rowForm i, rowForm s, h.1 i hi s hs]
    simp only [membership htype hi hs]
  have cols (j) (hj : j ∈ T) : ∑ u ∈ S, entry D u j = C := by
    dsimp [C]
    have rev : T = S ∨ Disjoint T S := htype.imp Eq.symm (fun h => h.symm)
    rw [colForm j, colForm t, h.2 j hj t ht]
    simp only [membership rev hj ht]
  have balance : (S.card : ℝ) * R = (T.card : ℝ) * C := calc
    _ = ∑ _i ∈ S, R := by simp
    _ = ∑ i ∈ S, ∑ j ∈ T, entry D i j := sum_congr rfl fun i hi => (rows i hi).symm
    _ = ∑ j ∈ T, ∑ i ∈ S, entry D i j := sum_comm
    _ = ∑ _j ∈ T, C := sum_congr rfl cols
    _ = _ := by simp
  have pos : (0 : ℝ) < T.card := by exact_mod_cast Finset.card_pos.mpr ⟨t, ht⟩
  refine ⟨R / T.card, ⟨fun i hi => ?_, fun j hj => ?_⟩⟩
  · rw [rows i hi]; field_simp
  · rw [cols j hj]; field_simp; linarith only [balance]

private theorem BlockMean.weighted_sum {D : CH.Digraph} {S T : Finset ℕ} {a : ℝ}
    (h : BlockMean D S T a) (w : ℕ → ℝ) :
    (∑ u ∈ S, ∑ j ∈ T, entry D u j * w j) = (S.card : ℝ) * a * realMass T w := by
  rw [sum_comm]
  simp_rw [← sum_mul]
  unfold realMass
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [h.cols j hj]

private theorem BlockMean.mixed_sum {D : CH.Digraph} {S T : Finset ℕ} {a b p : ℝ}
    (h : BlockMean D S T a) (rev : BlockMean D T S b) (hne : T.Nonempty)
    {u : ℕ} (hu : u ∈ S) {w : ℕ → ℝ} (constant : ∀ j ∈ T, w j = p / T.card) :
    (∑ j ∈ T, (2 * entry D u j + entry D j u) * w j) = (2*a+b)*p := by
  calc
    _ = (∑ j ∈ T, (2 * entry D u j + entry D j u)) * (p / T.card) := by
      rw [sum_mul]
      exact sum_congr rfl fun j hj => by rw [constant j hj]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, h.rows u hu, rev.cols u hu]
      have pos : (0 : ℝ) < T.card := by exact_mod_cast hne.card_pos
      field_simp

private theorem diagonal_nonpos {D : CH.Digraph} {S : Finset ℕ} {a : ℝ}
    (hne : S.Nonempty) (free : QFree D S 3) (h : BlockMean D S S a) : a ≤ 0 := by
  obtain ⟨u, hu, small⟩ := mixed_small hne free (fun _ => 1) (by intros; norm_num)
  have pos : (0 : ℝ) < S.card := by exact_mod_cast hne.card_pos
  rw [h.mixed_sum (p := (S.card : ℝ)) h hne hu (by intros; simp [pos.ne'])] at small
  by_contra! bad
  exact (not_lt_of_ge small) (mul_pos (by linarith : 0 < 2*a+a) pos)

/-- Averaging strict rows over the source cell keeps the inequality strict. -/
private theorem positive_block_row {D : CH.Digraph} {U S T : Finset ℕ} {a b : ℝ}
    (he : U.Nonempty) (hd : Disjoint S T) (left : BlockMean D U S a)
    (right : BlockMean D U T b) (w : ℕ → ℝ)
    (bad : ∀ u ∈ U, 0 < ∑ j ∈ S ∪ T, entry D u j * w j) :
    0 < a * realMass S w + b * realMass T w := by
  have h := sum_pos bad he
  simp_rw [sum_union hd] at h
  rw [sum_add_distrib, left.weighted_sum, right.weighted_sum] at h
  have pos : (0 : ℝ) < U.card := by exact_mod_cast he.card_pos
  by_contra! hn
  have h' := mul_nonpos_of_nonneg_of_nonpos pos.le hn
  linarith only [h, show (U.card : ℝ) * (a * realMass S w + b * realMass T w) =
      (U.card : ℝ)*a*realMass S w + (U.card : ℝ)*b*realMass T w by ring, h']

/-- Transfer a strict two-row witness to the mixed payoff. The gap between the
two off-diagonal products, after clearing denominators, is 2(s − t)². -/
private theorem strict_transfer (r₁ r₂ s t x y : ℝ)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : r₁*x < s*y) (h₂ : r₂*y < t*x) :
    ∃ X Y : ℝ, 0 < X ∧ 0 < Y ∧
      3*r₁*X < (2*s+t)*Y ∧ 3*r₂*Y < (s+2*t)*X := by
  rcases eq_or_lt_of_le hx with hx0 | hxpos
  · rw [← hx0, mul_zero] at h₂
    exact (not_lt_of_ge (mul_nonneg hr₂ hy) h₂).elim
  rcases eq_or_lt_of_le hy with hy0 | hypos
  · rw [← hy0, mul_zero] at h₁
    exact (not_lt_of_ge (mul_nonneg hr₁ hxpos.le) h₁).elim
  have hsy := lt_of_le_of_lt (mul_nonneg hr₁ hxpos.le) h₁
  have htx := lt_of_le_of_lt (mul_nonneg hr₂ hypos.le) h₂
  have hs : 0 < s := by
    by_contra! hs
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs hypos.le)) hsy
  have ht : 0 < t := by
    by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht hxpos.le)) htx
  have hxy : (r₁*r₂)*(x*y) < (s*t)*(x*y) := calc
    _ = (r₁*x)*(r₂*y) := by ring
    _ ≤ (s*y)*(r₂*y) := mul_le_mul_of_nonneg_right h₁.le (mul_nonneg hr₂ hypos.le)
    _ < (s*y)*(t*x) := mul_lt_mul_of_pos_left h₂ hsy
    _ = _ := by ring
  have hst : r₁*r₂ < s*t := by
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right h (mul_pos hxpos hypos).le)) hxy
  let u := 2*s+t
  let v := s+2*t
  have hu : 0 < u := by dsimp [u]; linarith
  have hv : 0 < v := by dsimp [v]; linarith
  have hp : 0 < u*v-9*r₁*r₂ := by
    dsimp [u, v]
    nlinarith only [hst, sq_nonneg (s-t)]
  refine ⟨u*(v+3*r₂), v*(u+3*r₁), mul_pos hu (by linarith),
    mul_pos hv (by linarith), ?_, ?_⟩
  · change 3*r₁*(u*(v+3*r₂)) < u*(v*(u+3*r₁))
    nlinarith only [mul_pos hu hp]
  · change 3*r₂*(v*(u+3*r₁)) < v*(u*(v+3*r₂))
    nlinarith only [mul_pos hv hp]

private theorem real_smallRow_of_two_nonempty_cells {D : CH.Digraph} {S T : Finset ℕ}
    (hS : S.Nonempty) (hT : T.Nonempty) (dis : Disjoint S T) (free : QFree D (S ∪ T) 3)
    (ss : EquitableBlock D S S) (st : EquitableBlock D S T)
    (ts : EquitableBlock D T S) (tt : EquitableBlock D T T)
    (w : ℕ → ℝ) (nonneg : ∀ u ∈ S ∪ T, 0 ≤ w u) :
    ∃ u ∈ S ∪ T, realRow 3 D (S ∪ T) w u ≤ realMass (S ∪ T) w := by
  obtain ⟨a, A⟩ := block_mean hS hS (Or.inl rfl) ss
  obtain ⟨s, B⟩ := block_mean hS hT (Or.inr dis) st
  obtain ⟨t, C⟩ := block_mean hT hS (Or.inr dis.symm) ts
  obtain ⟨d, E⟩ := block_mean hT hT (Or.inl rfl) tt
  have ha := diagonal_nonpos hS (free.mono_set Finset.subset_union_left) A
  have hd := diagonal_nonpos hT (free.mono_set Finset.subset_union_right) E
  by_contra! bad
  have gain (u) (hu : u ∈ S ∪ T) : 0 < ∑ j ∈ S ∪ T, entry D u j * w j := by
    rw [sum_entry, ite_eq_left hu]
    have h := bad u hu
    change realMass (S ∪ T) w < w u + (3 : ℝ) * realOutW D (S ∪ T) w u at h
    linarith only [h]
  have top := positive_block_row hS dis A B w (fun u hu => gain u (mem_union_left _ hu))
  have bot := positive_block_row hT dis C E w (fun u hu => gain u (mem_union_right _ hu))
  have x0 : 0 ≤ realMass S w := sum_nonneg fun u hu => nonneg u (mem_union_left _ hu)
  have y0 : 0 ≤ realMass T w := sum_nonneg fun u hu => nonneg u (mem_union_right _ hu)
  obtain ⟨X, Y, hX, hY, top', bot'⟩ := strict_transfer (-a) (-d) s t
    (realMass S w) (realMass T w) (neg_nonneg.mpr ha) (neg_nonneg.mpr hd) x0 y0
    (by linarith only [top]) (by linarith only [bot])
  let z (j : ℕ) : ℝ := if j ∈ S then X / S.card else Y / T.card
  have zS (j) (hj : j ∈ S) : z j = X / S.card := ite_eq_left hj
  have zT (j) (hj : j ∈ T) : z j = Y / T.card :=
    ite_eq_right (fun hs => Finset.disjoint_left.mp dis hs hj)
  have nz (j) (hj : j ∈ S ∪ T) : 0 ≤ z j := by
    rcases mem_union.mp hj with hs | ht
    · rw [zS j hs]; exact div_nonneg hX.le (Nat.cast_nonneg _)
    · rw [zT j ht]; exact div_nonneg hY.le (Nat.cast_nonneg _)
  obtain ⟨u, hu, small⟩ := mixed_small (hS.mono Finset.subset_union_left) free z nz
  rw [sum_union dis] at small
  rcases mem_union.mp hu with hs | ht
  · rw [A.mixed_sum A hS hs zS, B.mixed_sum C hT hs zT] at small
    linarith only [small, top']
  · rw [C.mixed_sum B hS ht zS, E.mixed_sum E hT ht zT] at small
    linarith only [small, bot']

private theorem real_smallRow_of_one_cell {D : CH.Digraph} {S : Finset ℕ}
    (hn : S.Nonempty) (free : QFree D S 3) (ss : EquitableBlock D S S)
    (w : ℕ → ℝ) (nonneg : ∀ u ∈ S, 0 ≤ w u) :
    ∃ u ∈ S, realRow 3 D S w u ≤ realMass S w := by
  obtain ⟨a, A⟩ := block_mean hn hn (Or.inl rfl) ss
  have ha := diagonal_nonpos hn free A
  by_contra! bad
  have gain (u) (hu : u ∈ S) : 0 < ∑ j ∈ S, entry D u j * w j := by
    rw [sum_entry, ite_eq_left hu]
    exact sub_pos.mpr (bad u hu)
  have strict := sum_pos gain hn
  rw [A.weighted_sum] at strict
  have m : 0 ≤ realMass S w := sum_nonneg nonneg
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg S.card) ha) m)) strict

/-- On a nonempty triangle-free host with at most two equitable cells, every
nonnegative real weighting has a vertex whose weight plus three times its
outgoing weight is at most the total. The cells can have different sizes. -/
theorem real_smallRow_of_two_equitable_cells {D : CH.Digraph} {S T : Finset ℕ}
    (hn : (S ∪ T).Nonempty) (dis : Disjoint S T) (free : QFree D (S ∪ T) 3)
    (ss : EquitableBlock D S S) (st : EquitableBlock D S T)
    (ts : EquitableBlock D T S) (tt : EquitableBlock D T T)
    (w : ℕ → ℝ) (nonneg : ∀ u ∈ S ∪ T, 0 ≤ w u) :
    ∃ u ∈ S ∪ T, realRow 3 D (S ∪ T) w u ≤ realMass (S ∪ T) w := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp only [empty_union] at hn free nonneg ⊢
    exact real_smallRow_of_one_cell hn free tt w nonneg
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp only [union_empty] at hn free nonneg ⊢
    exact real_smallRow_of_one_cell hn free ss w nonneg
  exact real_smallRow_of_two_nonempty_cells hS hT dis free ss st ts tt w nonneg

/-- Repository small-row form, usable on the quotient or any fiber of a substitution. -/
theorem smallRow_of_two_equitable_cells {D : CH.Digraph} {S T : Finset ℕ}
    (dis : Disjoint S T) (free : QFree D (S ∪ T) 3)
    (ss : EquitableBlock D S S) (st : EquitableBlock D S T)
    (ts : EquitableBlock D T S) (tt : EquitableBlock D T T) : SmallRow 3 D (S ∪ T) := by
  intro w hw hn
  obtain ⟨u, hu, bound⟩ := real_smallRow_of_two_equitable_cells hn dis free ss st ts tt
    (fun i => (w i : ℝ)) (fun i hi => by exact_mod_cast hw i hi)
  rw [realRow_rat, realMass_rat] at bound
  exact ⟨u, hu, by exact_mod_cast bound⟩

/-- The triangle cutoff at every order and minimum outdegree in this family. -/
theorem three_mul_min_out_lt_card {D : CH.Digraph} {S T : Finset ℕ} {r : ℕ}
    (hn : (S ∪ T).Nonempty) (dis : Disjoint S T) (free : QFree D (S ∪ T) 3)
    (ss : EquitableBlock D S S) (st : EquitableBlock D S T)
    (ts : EquitableBlock D T S) (tt : EquitableBlock D T T)
    (degree : ∀ u ∈ S ∪ T, r ≤ (outN D (S ∪ T) u).card) : 3*r < (S ∪ T).card := by
  obtain ⟨u, hu, bound⟩ := real_smallRow_of_two_equitable_cells hn dis free ss st ts tt
    (fun _ => 1) (by intros; norm_num)
  have count : (1 : ℝ) + 3 * (outN D (S ∪ T) u).card ≤ (S ∪ T).card := by
    simpa [realRow, realOutW, realMass, outN] using bound
  have hb : 1 + 3 * (outN D (S ∪ T) u).card ≤ (S ∪ T).card := by exact_mod_cast count
  have hu' := degree u hu
  omega

end LeanCH.Fisher.TwoCell

/-- info: 'LeanCH.Fisher.TwoCell.real_smallRow_of_two_equitable_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.TwoCell.real_smallRow_of_two_equitable_cells

/-- info: 'LeanCH.Fisher.TwoCell.smallRow_of_two_equitable_cells' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.TwoCell.smallRow_of_two_equitable_cells

/-- info: 'LeanCH.Fisher.TwoCell.three_mul_min_out_lt_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.TwoCell.three_mul_min_out_lt_card

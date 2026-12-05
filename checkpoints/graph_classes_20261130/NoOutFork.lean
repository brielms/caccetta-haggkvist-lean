import LeanCH.BR.BRWeightedRealDual
import LeanCH.BR.BR45Base
import LeanCH.BR.BRWeightedSmallRow
import checkpoints.shen_extension.ShortestCycleWeights

namespace LeanCH.BR.OutFork
open Finset BRq2 BRq3 WeightedSD

variable {D : CH.Digraph} {V : Finset ℕ}

/-- No out-fork inside `V`. -/
def NoOutFork (D : CH.Digraph) (V : Finset ℕ) : Prop :=
  ∀ v ∈ V, ∀ a ∈ V, ∀ b ∈ V, a ≠ b → D v a = true → D v b = true → D a b = true ∨ D b a = true

theorem exists_sink (free : QFree D V 3) (hout : NoOutFork D V) {v : ℕ} (hv : v ∈ V)
    (hne : (outN D V v).Nonempty) :
    ∃ s ∈ outN D V v, ∀ t ∈ outN D V v, ¬ D s t = true := by
  obtain ⟨s, sA, smax⟩ := exists_max_image (outN D V v) (fun z => (BR45.inN D (outN D V v) z).card) hne
  refine ⟨s, sA, fun t tA st => ?_⟩
  have sV := (mem_outN.mp sA).1
  have tV := (mem_outN.mp tA).1
  have sub : insert s (BR45.inN D (outN D V v) s) ⊆ BR45.inN D (outN D V v) t := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact BR45.mem_inN.mpr ⟨sA, st⟩
    · obtain ⟨zA, zs⟩ := BR45.mem_inN.mp hz
      have zV := (mem_outN.mp zA).1
      have zt : z ≠ t := by rintro rfl; exact digonfree free (by norm_num) sV zV st zs
      rcases hout v hv z zV t tV zt (mem_outN.mp zA).2 (mem_outN.mp tA).2 with h | h
      · exact BR45.mem_inN.mpr ⟨zA, h⟩
      · exact (free z 3 (by norm_num) le_rfl (.step sV zs (.step tV st (.step zV h (.refl z))))).elim
  have sn : s ∉ BR45.inN D (outN D V v) s := fun h => loopfree free (by norm_num) sV (BR45.mem_inN.mp h).2
  have := card_le_card sub
  rw [card_insert_of_notMem sn] at this
  have := smax t tA
  omega

theorem row_cast (q : ℕ) (D : CH.Digraph) (V : Finset ℕ) (w : ℕ → ℚ) (v : ℕ) :
    ((WeightedSD.row q D V w v : ℚ) : ℝ) = realRow q D V (fun y => (w y : ℝ)) v := by
  simp [WeightedSD.row, WeightedSD.outW, realRow, realOutW, apply_ite (fun t : ℚ => (t : ℝ))]

theorem mass_cast (V : Finset ℕ) (w : ℕ → ℚ) :
    ((WeightedSD.mass V w : ℚ) : ℝ) = realMass V (fun y => (w y : ℝ)) := by
  simp [WeightedSD.mass, realMass]

/-- The summation step: rows above `W` everywhere contradict a packing avoiding a `w`-maximal `t`. -/
theorem packing_contra {q : ℕ} (hq : 1 ≤ q) (w : ℕ → ℝ) (w0 : ∀ v ∈ V, 0 ≤ w v)
    (hcon : ∀ v ∈ V, realMass V w < realRow q D V w v) {t : ℕ} (tV : t ∈ V) (hmax : ∀ v ∈ V, w v ≤ w t)
    (u : ℕ → ℕ) (uV : ∀ i < q, u i ∈ V) (ha : ∀ i < q, t ∉ outN D V (u i))
    (hd : ∀ i < q, ∀ j < q, i ≠ j → Disjoint (outN D V (u i)) (outN D V (u j))) : False := by
  have hγ : ∀ v, realOutW D V w v = ∑ y ∈ outN D V v, w y := fun v => (sum_filter _ _).symm
  have hpd : (range q : Set ℕ).PairwiseDisjoint (fun i => outN D V (u i)) := by
    intro i hi j hj hij
    simp only [coe_range, Set.mem_Iio] at hi hj
    exact hd i hi j hj hij
  have h3 : ∑ i ∈ range q, realOutW D V w (u i) =
      ∑ y ∈ (range q).biUnion (fun i => outN D V (u i)), w y := by
    rw [sum_biUnion hpd]; exact sum_congr rfl fun i _ => hγ _
  have hnot : t ∉ (range q).biUnion (fun i => outN D V (u i)) := by
    simp only [mem_biUnion, mem_range, not_exists, not_and]
    exact fun i hi h => ha i hi h
  have h4 : w t + ∑ i ∈ range q, realOutW D V w (u i) ≤ realMass V w := by
    rw [h3, ← sum_insert hnot, realMass]
    exact sum_le_sum_of_subset_of_nonneg
      (insert_subset tV (biUnion_subset.mpr fun i _ => outN_subset)) (fun y hy _ => w0 y hy)
  have hq1 : (range q).Nonempty := nonempty_range_iff.mpr (by omega)
  have h1 : ∑ i ∈ range q, realMass V w < ∑ i ∈ range q, realRow q D V w (u i) :=
    sum_lt_sum_of_nonempty hq1 (fun i hi => hcon _ (uV i (mem_range.mp hi)))
  have h2 : ∑ i ∈ range q, w (u i) ≤ ∑ i ∈ range q, w t :=
    sum_le_sum fun i hi => hmax _ (uV i (mem_range.mp hi))
  simp only [realRow, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h1 h2
  have h5 := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α := ℝ) q)
  nlinarith

/-- `u_0, …, u_{q-1}` with `u_{i+1}` a sink of `D[A_{u_i}]`. -/
def IsSinkChain (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) (u : ℕ → ℕ) : Prop :=
  (∀ i < q, u i ∈ V) ∧
    ∀ i, i + 1 < q → u (i + 1) ∈ outN D V (u i) ∧ ∀ t ∈ outN D V (u i), ¬ D (u (i + 1)) t = true

/-- (S1) sinks exist; (S2) along sink chains, out-neighbourhoods two or more steps apart are disjoint. -/
def SinkChainProperty (D : CH.Digraph) (V : Finset ℕ) (q : ℕ) : Prop :=
  (∀ v ∈ V, (outN D V v).Nonempty → ∃ s ∈ outN D V v, ∀ t ∈ outN D V v, ¬ D s t = true) ∧
    ∀ u, IsSinkChain D V q u → ∀ j k, 2 ≤ k → j + k < q →
      Disjoint (outN D V (u (j + k))) (outN D V (u j))

private theorem chain_walk {q : ℕ} {u : ℕ → ℕ} (hc : IsSinkChain D V q u) :
    ∀ j k, j + k < q → Walk D V (u j) (u (j + k)) k := by
  intro j k hjk
  induction k with
  | zero => exact .refl _
  | succ k ih =>
    have := (hc.2 (j + k) (by omega)).1
    exact (ih (by omega)).snoc (hc.1 _ (by omega)) (mem_outN.mp this).2

/-- `SinkChainProperty` (with `QFree D V q`) gives a small row. -/
theorem sinkChain_row {q : ℕ} (hq : 1 ≤ q) (free : QFree D V q) (hsc : SinkChainProperty D V q)
    (w : ℕ → ℝ) (w0 : ∀ v ∈ V, 0 ≤ w v) (hne : V.Nonempty) :
    ∃ v ∈ V, realRow q D V w v ≤ realMass V w := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have hγ : ∀ v, realOutW D V w v = ∑ y ∈ outN D V v, w y := fun v => (sum_filter _ _).symm
  have hneA : ∀ v ∈ V, (outN D V v).Nonempty := by
    intro v hv
    by_contra he
    rw [not_nonempty_iff_eq_empty] at he
    have h := hcon v hv
    rw [realRow, hγ, he, sum_empty, mul_zero, add_zero, realMass] at h
    exact absurd (single_le_sum (fun y hy => w0 y hy) hv) (not_le.mpr h)
  choose! sk hskA hsk using fun v hv => hsc.1 v hv (hneA v hv)
  obtain ⟨u0, u0V, hmax⟩ := exists_max_image V w hne
  set u : ℕ → ℕ := fun i => sk^[i] u0 with hu
  have usucc : ∀ i, u (i + 1) = sk (u i) := fun i => Function.iterate_succ_apply' sk i u0
  have uV : ∀ i, u i ∈ V := by
    intro i
    induction i with
    | zero => exact u0V
    | succ i ih => rw [usucc]; exact (mem_outN.mp (hskA _ ih)).1
  have hc : IsSinkChain D V q u :=
    ⟨fun i _ => uV i, fun i _ => by rw [usucc]; exact ⟨hskA _ (uV i), hsk _ (uV i)⟩⟩
  have ha : ∀ i < q, u0 ∉ outN D V (u i) := by
    intro i hi h
    have w0' := chain_walk hc 0 i (by omega)
    rw [zero_add] at w0'
    exact free u0 (i + 1) (by omega) (by omega) (w0'.snoc u0V (mem_outN.mp h).2)
  have disj : ∀ j k, 1 ≤ k → j + k < q → Disjoint (outN D V (u (j + k))) (outN D V (u j)) := by
    intro j k hk hjk
    by_cases hk1 : k = 1
    · subst hk1
      rw [disjoint_left]
      intro h h1 h2
      exact (hc.2 j hjk).2 h h2 (mem_outN.mp h1).2
    · exact hsc.2 u hc j k (by omega) hjk
  refine packing_contra hq w w0 hcon u0V hmax u (fun i _ => uV i) ha fun i hi j hj hij => ?_
  rcases lt_or_gt_of_ne hij with h | h
  · have := disj i (j - i) (by omega) (by omega)
    rw [show i + (j - i) = j by omega] at this
    exact this.symm
  · have := disj j (i - j) (by omega) (by omega)
    rw [show j + (i - j) = i by omega] at this
    exact this

/-- The sink-chain overlap argument uses comparability only inside the
earlier out-neighborhood. -/
theorem sinkChain_of_noOutFork {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (q3 : 3 ≤ q) (free : QFree D V q) (noFork : NoOutFork D V) : SinkChainProperty D V q := by
  have free3 : QFree D V 3 := fun x n n1 n3 => free x n n1 (by omega)
  refine ⟨fun x xm ne => OutFork.exists_sink free3 noFork xm ne,?_⟩
  intro u chain j k k2 bound
  apply disjoint_left.mpr
  intro y later early
  have step := chain.2 j (by omega)
  have sinkV := (mem_outN.mp step.1).1
  have path (m : ℕ) (cap : j+1+m<q) : Walk D V (u (j+1)) (u (j+1+m)) m := by
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      have edge := (chain.2 (j+1+m) (by omega)).1
      exact (ih (by omega)).snoc (mem_outN.mp edge).1 (mem_outN.mp edge).2
  have walk := path (k-1) (by omega)
  rw [show j+1+(k-1)=j+k by omega] at walk
  obtain ⟨yv,toY⟩ := mem_outN.mp later
  have back := walk.snoc yv toY
  by_cases eq : y=u (j+1)
  · rw [eq] at back
    exact free _ _ (by omega) (by omega) back
  obtain incoming | outgoing := noFork _ (chain.1 _ (by omega)) y yv _ sinkV eq (mem_outN.mp early).2
    (mem_outN.mp step.1).2
  · exact free _ _ (by omega) (by omega) (back.snoc sinkV incoming)
  · exact step.2 _ early outgoing

/-- Any q-free host with q≥3 and no induced out-fork satisfies the
capstone's rational small-row conclusion. -/
theorem smallRow_of_noOutFork {D : CH.Digraph} {V : Finset ℕ} {q : ℕ}
    (q3 : 3 ≤ q) (free : QFree D V q) (noFork : NoOutFork D V) : SmallRow q D V := by
  intro w w0 ne
  obtain ⟨v,vm,row⟩ := sinkChain_row (by omega) free (sinkChain_of_noOutFork q3 free noFork)
    (fun x => (w x : ℝ)) (fun x xm => by exact_mod_cast w0 x xm) ne
  refine ⟨v,vm,?_⟩
  rw [← OutFork.row_cast,← OutFork.mass_cast] at row
  exact_mod_cast row

#print axioms sinkChain_of_noOutFork
#print axioms smallRow_of_noOutFork

theorem order_of_noOutFork {D : CH.Digraph} {V : Finset ℕ} {q r : ℕ}
    (q3 : 3 ≤ q) (free : QFree D V q) (noFork : NoOutFork D V) (ne : V.Nonempty)
    (deg : ∀ x ∈ V, r ≤ (outN D V x).card) : q*r<V.card := by
  obtain ⟨v,vm,ineq⟩ := smallRow_of_noOutFork q3 free noFork (fun _ => 1) (by intros; norm_num) ne
  have out : outW D V (fun _ => 1) v = ((outN D V v).card : ℚ) := by
    calc
      _ = ∑ _y ∈ outN D V v, (1 : ℚ) := (sum_filter _ _).symm
      _ = _ := by simp
  have count : 1+q*(outN D V v).card ≤ V.card := by
    simp only [row,out,mass,sum_const,nsmul_eq_mul,mul_one] at ineq
    exact_mod_cast ineq
  exact lt_of_le_of_lt (Nat.mul_le_mul_left q (deg v vm)) (by omega)

open Closure.ShortestCycleWeights in
theorem strict_model_has_outFork {q b : ℕ} (model : Model q b) (q3 : 3 ≤ q) :
    ¬ NoOutFork model.D model.V := fun noFork =>
  (smallRow_of_noOutFork q3 model.free noFork).no_strict model.live _ (fun _ _ => Nat.cast_nonneg _) model.strict

#print axioms order_of_noOutFork
#print axioms strict_model_has_outFork
end LeanCH.BR.OutFork

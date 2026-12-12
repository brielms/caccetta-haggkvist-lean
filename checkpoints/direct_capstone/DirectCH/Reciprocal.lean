import checkpoints.direct_capstone.DirectCH.Primitives

/-! # A reciprocal outdegree bound on directed girth

We use the potential from Aharoni, Berger, Chudnovsky, Guo and Zerbib,
*Non-uniform degrees and rainbow versions of the Caccetta–Häggkvist
conjecture*, Theorem 2.2, https://arxiv.org/abs/2110.11183.
A deletion with nonnegative saving is possible until all outdegrees
are one. Independent copies and rounding then give the weighted bound.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Reciprocal

open Finset Filter Topology
noncomputable section

variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {q : ℕ}

private def fee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private def debit (n : ℕ) : ℝ := fee n / n

private def deg (D : V → V → Prop) [DecidableRel D] (S : Finset V) (i : V) :=
  (S.filter (D i)).card

private def cost (D : V → V → Prop) [DecidableRel D] (S : Finset V) :=
  ∑ i ∈ S, fee (deg D S i)

private def loss (D : V → V → Prop) [DecidableRel D] (S : Finset V) (v : V) :=
  ∑ i ∈ S, if D i v then debit (deg D S i) else 0

private lemma fee_succ (n : ℕ) : fee n = fee (n + 1) + debit (n + 1) := by
  unfold debit fee
  push_cast
  field_simp

private lemma loss_sum {S : Finset V} (live : ∀ i ∈ S, 0 < deg D S i) :
    ∑ v ∈ S, loss D S v = cost D S := by
  unfold loss cost
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hp : (deg D S i : ℝ) ≠ 0 := by exact_mod_cast (live i hi).ne'
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (deg D S i : ℝ) * (fee (deg D S i) / deg D S i) = _
  exact mul_div_cancel₀ _ hp

private lemma exists_deletion {S : Finset V} (live : ∀ i ∈ S, 0 < deg D S i)
    (large : ∃ i ∈ S, 1 < deg D S i) :
    ∃ v ∈ S, loss D S v ≤ fee (deg D S v) ∧
      (loss D S v < fee (deg D S v) ∨ 1 < deg D S v) := by
  by_contra! bad
  obtain ⟨j, hj, big⟩ := large
  have weak (i : V) (hi : i ∈ S) : fee (deg D S i) ≤ loss D S i := by
    by_contra! lt
    exact (bad i hi lt.le).1.not_gt lt
  have strict : fee (deg D S j) < loss D S j := by
    by_contra! le
    exact big.not_ge (bad j hj le).2
  exact (sum_lt_sum weak ⟨j, hj, strict⟩).ne (loss_sum live).symm

variable [DecidableEq V]

private lemma erase_deg (S : Finset V) (i v : V) :
    deg D S i = deg D (S.erase v) i + if D i v ∧ v ∈ S then 1 else 0 := by
  unfold deg
  rw [filter_erase]
  split
  next h => exact (card_erase_add_one (mem_filter.mpr ⟨h.2, h.1⟩)).symm
  next h =>
    rw [erase_eq_of_notMem (show v ∉ S.filter (D i) by
      intro hv
      exact h (mem_filter.mp hv).symm), add_zero]

private lemma still_live {S : Finset V} (live : ∀ i ∈ S, 0 < deg D S i)
    {v : V} (hv : v ∈ S) (weak : loss D S v ≤ fee (deg D S v))
    (good : loss D S v < fee (deg D S v) ∨ 1 < deg D S v) (i : V) (hi : i ∈ S.erase v) :
    0 < deg D (S.erase v) i := by
  have hi' := (mem_erase.mp hi).2
  by_contra! stop
  have old := live i hi'
  have eq := erase_deg (D := D) S i v
  have edge : D i v := by
    by_contra miss
    simp [miss] at eq
    omega
  have one : deg D S i = 1 := by
    rw [ite_eq_left ⟨edge, hv⟩] at eq
    omega
  have half : 1 / 2 ≤ loss D S v := by
    have part := single_le_sum (f := fun u => if D u v then debit (deg D S u) else 0)
      (fun u _ => by unfold debit fee; split <;> positivity) hi'
    rw [ite_eq_left edge, one] at part
    exact le_trans (by norm_num [debit, fee]) part
  have pos : (1 : ℝ) ≤ deg D S v := by exact_mod_cast (show 1 ≤ deg D S v from live v hv)
  rcases good with lt | big
  · have cap : fee (deg D S v) ≤ 1 / 2 := by
      unfold fee
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < deg D S v + 1)]
      linarith
    exact lt.not_ge (cap.trans half)
  · have gt : (1 : ℝ) < deg D S v := by exact_mod_cast big
    have cap : fee (deg D S v) < 1 / 2 := by
      unfold fee
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < deg D S v + 1)]
      linarith
    exact cap.not_ge (half.trans weak)

private lemma delete_cost {S : Finset V} {v : V} (hv : v ∈ S)
    (weak : loss D S v ≤ fee (deg D S v)) :
    cost D (S.erase v) ≤ cost D S := by
  have eq (i : V) :
      fee (deg D (S.erase v) i) =
      fee (deg D S i) + if D i v then debit (deg D S i) else 0 := by
    rw [erase_deg (D := D) S i v]
    by_cases iv : D i v
    · simpa only [iv, hv, and_self, ite_true] using fee_succ (deg D (S.erase v) i)
    · simp [iv]
  unfold cost
  rw [sum_congr rfl (fun i (_ : i ∈ S.erase v) => eq i), sum_add_distrib,
    ← sum_erase_add _ _ hv]
  exact add_le_add_right ((sum_le_sum_of_subset_of_nonneg (erase_subset v S)
    (fun i _ _ => by unfold debit fee; split <;> positivity)).trans weak) _

omit [DecidableEq V] in
private lemma order_bound {S : Finset V} (hf : IsQFree D q)
    (ne : S.Nonempty) (live : ∀ i ∈ S, 0 < deg D S i) : q + 1 ≤ S.card := by
  by_contra! small
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  have free := isQFree_subtype hf (fun i => i ∈ S)
  obtain ⟨v, hv⟩ := exists_sink_of_isQFree (card_pos.mpr ne)
    (Nat.le_of_lt_succ small) (isQFree_transport e free)
  obtain ⟨x, hx⟩ := card_pos.mp (live (e.symm v) (e.symm v).property)
  obtain ⟨xs, ix⟩ := mem_filter.mp hx
  have no := hv (e ⟨x, xs⟩)
  rw [e.symm_apply_apply] at no
  exact no ix

private lemma on_set (hf : IsQFree D q) (S : Finset V) (ne : S.Nonempty)
    (live : ∀ i ∈ S, 0 < deg D S i) : (q : ℝ) + 1 ≤ 2 * cost D S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : ∃ i ∈ S, 1 < deg D S i
    · obtain ⟨v, hv, weak, good⟩ := exists_deletion live big
      have large : 1 < S.card := by
        obtain ⟨i, _, hi⟩ := big
        exact lt_of_lt_of_le hi (card_filter_le _ _)
      have left : (S.erase v).Nonempty := by
        rw [← card_pos, card_erase_of_mem hv]
        omega
      exact (ih (S.erase v) (erase_ssubset hv) left (still_live live hv weak good)).trans
        (mul_le_mul_of_nonneg_left (delete_cost hv weak) (by norm_num))
    push Not at big
    have one (i : V) (hi : i ∈ S) : fee (deg D S i) = 1 / 2 := by
      rw [le_antisymm (big i hi) (live i hi)]
      norm_num [fee]
    have size : (q : ℝ) + 1 ≤ S.card := by exact_mod_cast order_bound hf ne live
    unfold cost
    rw [sum_congr rfl one, sum_const, nsmul_eq_mul]
    linarith

variable [Fintype V]

/-- The unweighted reciprocal inequality with the closed outdegrees. -/
theorem unweighted [Nonempty V] (hf : IsQFree D q)
    (pos : ∀ i, 0 < (outN D i).card) :
    (q : ℝ) + 1 ≤ 2 * ∑ i, 1 / (((outN D i).card : ℝ) + 1) := by
  exact on_set hf univ univ_nonempty (fun i _ => pos i)

omit [DecidableRel D] [DecidableEq V] [Fintype V] in
private lemma copies (hf : IsQFree D q) (w : V → ℕ) :
    IsQFree (fun x y : Σ i : V, Fin (w i) => D x.1 y.1) q := by
  have lift (n : ℕ) (x y : Σ i : V, Fin (w i))
      (p : hasWalk (fun x y : Σ i : V, Fin (w i) => D x.1 y.1) n x y) :
      hasWalk D n x.1 y.1 := by
    induction n generalizing x with
    | zero => exact congrArg Sigma.fst p
    | succ n ih =>
      obtain ⟨z, e, path⟩ := p
      exact ⟨z.1, e, ih z path⟩
  exact fun n hn hi x p => hf n hn hi x.1 (lift n x x p)

/-- Independent copies of each vertex implement positive integer prices. -/
theorem of_nat [Nonempty V] (hf : IsQFree D q) (w : V → ℕ) (pw : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < (outN D i).card) :
    (q : ℝ) + 1 ≤ 2 * ∑ i, (w i : ℝ) / ((∑ j ∈ outN D i, (w j : ℝ)) + 1) := by
  let V' := Σ i : V, Fin (w i)
  let R : V' → V' → Prop := fun x y => D x.1 y.1
  let : DecidableRel R := fun x y => inferInstanceAs (Decidable (D x.1 y.1))
  let : Nonempty V' := ⟨⟨Classical.arbitrary V, ⟨0, pw _⟩⟩⟩
  have degree (x : V') : (outN R x).card = ∑ j ∈ outN D x.1, w j := by
    have row : outN R x =
        (outN D x.1).sigma (fun j => (univ : Finset (Fin (w j)))) := by
      ext y
      rw [mem_outN, mem_sigma]
      simp [mem_outN, R]
    rw [row, card_sigma]
    simp
  have live (x : V') : 0 < (outN R x).card := by
    rw [degree]
    exact sum_pos (fun j _ => pw j) (card_pos.mp (pos x.1))
  have result := unweighted (D := R) (copies hf w) live
  simp_rw [degree, Nat.cast_sum] at result
  rw [Fintype.sum_sigma] at result
  simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, ← mul_div_assoc, mul_one]
    using result

/-- The reciprocal weighted outdegree bound. The weights need not
sum to one and no uniform outdegree assumption is used. -/
theorem weighted [Nonempty V] (hf : IsQFree D q) (w : V → ℝ) (pw : ∀ i, 0 < w i)
    (pos : ∀ i, 0 < ∑ j ∈ outN D i, w j) :
    (q : ℝ) + 1 ≤ 2 * ∑ i, w i / (∑ j ∈ outN D i, w j) := by
  let n (k : ℕ) (i : V) := ⌈((k : ℝ) + 1) * w i⌉₊
  let extra (k : ℕ) := 1 / ((k : ℝ) + 1)
  let v (k : ℕ) (i : V) := (n k i : ℝ) / ((k : ℝ) + 1)
  have cp (k : ℕ) : 0 < (k : ℝ) + 1 := by positivity
  have up (k : ℕ) (i : V) : w i ≤ v k i := by
    unfold v n
    rw [le_div_iff₀ (cp k), mul_comm]
    exact Nat.le_ceil _
  have lim (i : V) : Tendsto (fun k => v k i) atTop (𝓝 (w i)) := by
    have h : Tendsto (fun k => w i + extra k) atTop (𝓝 (w i)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := w i)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun k => up k i) ?_
    intro k
    unfold v extra n
    rw [div_le_iff₀ (cp k), add_mul (w i), div_mul_cancel₀ _ (cp k).ne', mul_comm (w i)]
    exact (Nat.ceil_lt_add_one (mul_nonneg (cp k).le (pw i).le)).le
  have live (i : V) : 0 < (outN D i).card := by
    by_contra! h
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simpa [e] using pos i
  have each (k : ℕ) : (q : ℝ) + 1 ≤ 2 * ∑ i, v k i / (∑ j ∈ outN D i, v k j) := by
    have np (i : V) : 0 < n k i := Nat.ceil_pos.mpr (mul_pos (cp k) (pw i))
    refine (of_nat hf (n k) np live).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine sum_le_sum fun i _ => ?_
    have sp : 0 < ∑ j ∈ outN D i, (n k j : ℝ) :=
      sum_pos (fun j _ => Nat.cast_pos.mpr (np j)) (card_pos.mp (live i))
    unfold v
    rw [← sum_div, div_div_div_cancel_right₀ (cp k).ne']
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) sp (by linarith)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds
    (Tendsto.const_mul 2 (tendsto_finsetSum _ fun i _ =>
      (lim i).div (tendsto_finsetSum _ fun j _ => lim j) (pos i).ne')) each

/-- Restrict the reciprocal estimate to the induced graph on a set. -/
theorem weightedSet (hf : IsQFree D q) (w : V → ℝ) (pw : ∀ i, 0 < w i)
    (T : Finset V) (ne : T.Nonempty)
    (pos : ∀ i ∈ T, 0 < ∑ j ∈ outN D i ∩ T, w j) :
    (q : ℝ) + 1 ≤ 2 * ∑ i ∈ T, w i / (∑ j ∈ outN D i ∩ T, w j) := by
  let : Nonempty T := ⟨⟨ne.choose, ne.choose_spec⟩⟩
  let R : T → T → Prop := fun i j => D i j
  let : DecidableRel R := fun i j => inferInstanceAs (Decidable (D i.val j.val))
  have mass (i : T) :
      (∑ j ∈ outN R i, w j.val) = ∑ j ∈ outN D i.val ∩ T, w j := by
    refine sum_bij (fun j _ => j.val) ?_ (fun _ _ _ _ e => Subtype.ext e) ?_
      (fun _ _ => rfl)
    · intro j hj
      exact mem_inter.mpr ⟨mem_outN.mpr ((mem_outN (adj := R)).mp hj), j.property⟩
    · intro j hj
      obtain ⟨ij, jt⟩ := mem_inter.mp hj
      exact ⟨⟨j, jt⟩, mem_outN.mpr ((mem_outN (adj := D)).mp ij), rfl⟩
  have sub := weighted (D := R) (isQFree_subtype hf (· ∈ T)) (fun i : T => w i)
    (fun i => pw i) (fun i => by rw [mass]; exact pos i i.property)
  simp_rw [mass] at sub
  rw [← sum_attach T (fun i => w i / (∑ j ∈ outN D i ∩ T, w j))]
  exact sub

/-- The weighted small-row consequence on an arbitrary nonempty subset. -/
theorem smallRow (hf : IsQFree D q) (w : V → ℝ) (pw : ∀ i, 0 < w i)
    (T : Finset V) (ne : T.Nonempty) :
    ∃ i ∈ T, ((q : ℝ) + 1) * (∑ j ∈ outN D i ∩ T, w j) ≤ 2 * ∑ j ∈ T, w j := by
  by_contra! high
  have tot := sum_pos (s := T) (fun i _ => pw i) ne
  have cp : 0 < (q : ℝ) + 1 := by positivity
  have live (i : V) (hi : i ∈ T) : 0 < ∑ j ∈ outN D i ∩ T, w j :=
    pos_of_mul_pos_right (lt_trans (by positivity) (high i hi)) cp.le
  have h := weightedSet hf w pw T ne live
  have upper : ∀ i ∈ T,
      2 * (w i / (∑ j ∈ outN D i ∩ T, w j)) * (∑ j ∈ T, w j) < ((q : ℝ) + 1) * w i := by
    intro i hi
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_lt_iff₀ (live i hi)]
    linarith only [mul_lt_mul_of_pos_right (high i hi) (pw i)]
  have bet := sum_lt_sum_of_nonempty ne upper
  rw [← sum_mul, ← mul_sum, ← mul_sum] at bet
  exact bet.not_ge (mul_le_mul_of_nonneg_right h tot.le)

end
end LeanCH.DirectCapstone.Reciprocal

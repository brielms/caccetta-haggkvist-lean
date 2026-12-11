import checkpoints.direct_capstone.DirectCH.StructuredClasses

/-! # Equality and branching among the low-indegree vertices

For the score F = I + 2A + Aᵀ - J, a nonnegative forward load forces
a probability in the left kernel. Positive reverse column sums outside a
set L prevent this probability from being constant on L. We track the
same probability through the induced graph on L.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SeymourDeletion

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- In a 3-free graph a positive price with nonnegative forward loads
forces an exact left kernel, supported on the rows where the load vanishes. -/
theorem left_kernel_of_nonneg_load [Nonempty V] (hf : IsQFree D 3)
    (w : V → ℝ) (hw : ∀ j, 0 < w j)
    (hload : ∀ i, 0 ≤ ∑ j, score D i j * w j) :
    ∃ p : V → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, 0 < ∑ j, score D i j * w j → p i = 0) ∧
      ∀ j, ∑ i, p i * score D i j = 0 := by
  obtain ⟨p, hp, hp1, hc⟩ := reverse_dual (revAdj D) (isQFree_revAdj hf)
  have hcol (j : V) : ∑ i, p i * score D i j ≤ 0 := by
    simpa only [score_rev, mul_comm] using hc j
  have hpair : (∑ i, p i * ∑ j, score D i j * w j) =
      ∑ j, (∑ i, p i * score D i j) * w j := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hpos (i : V) := mul_nonneg (hp i) (hload i)
  have hneg (j : V) := mul_nonpos_of_nonpos_of_nonneg (hcol j) (hw j).le
  have hz : ∑ i, p i * ∑ j, score D i j * w j = 0 := by
    refine le_antisymm ?_ (sum_nonneg fun i _ => hpos i)
    rw [hpair]
    exact sum_nonpos fun j _ => hneg j
  refine ⟨p, hp, hp1, ?_, ?_⟩
  · intro i hi
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (fun k _ => hpos k)).mp hz i
      (mem_univ i))).resolve_right hi.ne'
  · intro j
    rw [hpair] at hz
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos (fun k _ => hneg k)).mp hz j
      (mem_univ j))).resolve_right (hw j).ne'

/-- Removing any set L with nonempty complement exposes a
column where the contribution of L covers the entire margin. -/
theorem exists_exterior_column (hf : IsQFree D 3) (L : Finset V) (hne : Lᶜ.Nonempty)
    (b : V → ℝ) (hb : ∀ i, 0 < b i) :
    ∃ j ∉ L, (∑ i, b i * score D i j) ≤ ∑ i ∈ L, b i * score D i j := by
  let H := Lᶜ
  let E := fun i j : H => D i.1 j.1
  let : Nonempty H := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨j, hj⟩ := weighted_witness (revAdj E)
    (isQFree_revAdj (isQFree_subtype hf (fun i => i ∈ H))) (fun i => b i.1) (fun i => hb i.1)
  have he (i : H) : score (revAdj E) j i = score D i.1 j.1 :=
    (score_rev E j i).trans (score_subtype D i j)
  refine ⟨j.1, mem_compl.mp j.2, ?_⟩
  have hsum : (∑ i ∈ H, b i * score D i j.1) ≤ 0 := by
    rw [← sum_coe_sort]
    simpa only [he, mul_comm] using hj
  rw [← sum_add_sum_compl L]
  exact add_le_of_nonpos_right hsum

/-- At the given exterior column the positive and negative contributions of
L must cancel at p, despite a strictly positive excess at b. -/
theorem kernel_not_proportional (hf : IsQFree D 3) (L : Finset V) (hne : Lᶜ.Nonempty)
    (b : V → ℝ) (hb : ∀ i, 0 < b i)
    (hc : ∀ j ∉ L, 0 < ∑ i, b i * score D i j)
    (p : V → ℝ) (hk : ∀ j, ∑ i, p i * score D i j = 0)
    (hs : ∀ i ∉ L, p i = 0) (c : ℝ) (hcpos : 0 < c) :
    ¬ ∀ i ∈ L, p i = c * b i := by
  intro h
  obtain ⟨j, hj, hle⟩ := exists_exterior_column hf L hne b hb
  have hzero : c * (∑ i ∈ L, b i * score D i j) = 0 := by
    rw [mul_sum, ← hk j, ← sum_subset (subset_univ L) (f := fun i => p i * score D i j)
      (fun i _ hi => by rw [hs i hi, zero_mul])]
    exact sum_congr rfl fun i hi => by rw [h i hi, mul_assoc]
  exact (mul_pos hcpos ((hc j hj).trans_le hle)).ne' hzero

private lemma column_balance {p : V → ℝ} (hp1 : ∑ i, p i = 1)
    (hk : ∀ j, ∑ i, p i * score D i j = 0) (j : V) :
    p j + 2 * (∑ i ∈ inN D j, p i) + ∑ i ∈ outN D j, p i = 1 := by
  have e := hk j
  simp only [score, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib,
    mul_ite, mul_one, mul_zero, hp1] at e
  simp only [inN, outN, sum_filter, mul_sum, mul_ite, mul_zero]
  simpa [mul_comm, sub_eq_zero] using e

/-- If each vertex of L has at most one successor there, the balance equations
force every vertex in L to have exactly one such successor and predecessor.
Along each resulting cycle the equation is 2p(prev) + p + p(next) = 1. -/
theorem constant_of_functional_support (L : Finset V) (hsink : ∀ i, ∃ j, D i j)
    (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hk : ∀ j, ∑ i, p i * score D i j = 0) (hs : ∀ i ∉ L, p i = 0)
    (hfun : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, D i j → D i k → j = k) :
    ∀ i ∈ L, p i = 1 / 4 := by
  have bal := column_balance hp1 hk
  have arc {i j : V} (hij : D i j) : 2 * p i + p j ≤ 1 := by
    have hle : p i ≤ ∑ x ∈ inN D j, p x :=
      single_le_sum (fun x _ => hp x) (mem_inN.mpr hij)
    have hnn : 0 ≤ ∑ x ∈ outN D j, p x := sum_nonneg fun x _ => hp x
    linarith [bal j]
  have small (i : V) : p i < 1 := by
    obtain ⟨j, hij⟩ := hsink i
    linarith [hp j, arc hij]
  have out_eq {i j : V} (hi : i ∈ L) (hj : j ∈ L) (hij : D i j) :
      ∑ x ∈ outN D i, p x = p j := by
    refine sum_eq_single_of_mem j (mem_outN.mpr hij) ?_
    intro k hk' hne
    exact hs k fun hkl => hne (hfun i hi k hkl j hj (mem_outN.mp hk') hij)
  have parent (j : L) : ∃ i : L, D i.1 j.1 := by
    by_contra hn
    have hin : ∑ i ∈ inN D j.1, p i = 0 :=
      sum_eq_zero fun i hi => hs i fun hil => hn ⟨⟨i, hil⟩, mem_inN.mp hi⟩
    have e := bal j.1
    rw [hin] at e
    have hpos : 0 < ∑ x ∈ outN D j.1, p x := by linarith [small j.1]
    obtain ⟨k, hkout, hpk⟩ := exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hkl : k ∈ L := Classical.byContradiction fun h => hpk (hs k h)
    rw [out_eq j.2 hkl (mem_outN.mp hkout)] at e
    linarith [arc (mem_outN.mp hkout), small k]
  choose f hf using parent
  have hinj : Function.Injective f := by
    intro i j h
    exact Subtype.ext (hfun (f i).1 (f i).2 i.1 i.2 j.1 j.2 (hf i) (by rw [h]; exact hf j))
  let e : L ≃ L := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  have step (j : L) : D (e j).1 j.1 := hf j
  have back (j : L) : D j.1 (e.symm j).1 := by simpa using step (e.symm j)
  let a : L → ℝ := fun i => p i.1
  have recu (j : L) : a j + 2 * a (e j) + a (e.symm j) = 1 := by
    have hin : ∑ i ∈ inN D j.1, p i = p (e j).1 := by
      refine sum_eq_single_of_mem (e j).1 (mem_inN.mpr (step j)) ?_
      intro k hk' hne
      apply hs
      intro hkl
      let v : L := ⟨k, hkl⟩
      have he : e.symm v = j :=
        Subtype.ext (hfun k hkl _ (e.symm v).2 _ j.2 (back v) (mem_inN.mp hk'))
      exact hne (congrArg Subtype.val (e.symm_apply_eq.mp he))
    have h := bal j.1
    rw [hin, out_eq j.2 (e.symm j).2 (back j)] at h
    exact h
  intro i hi
  have hne : (univ : Finset L).Nonempty := ⟨⟨i, hi⟩, mem_univ _⟩
  obtain ⟨u, _, hu⟩ := exists_max_image univ a hne
  obtain ⟨v, _, hv⟩ := exists_min_image univ a hne
  have hmax (k : L) := hu k (mem_univ k)
  have hmin (k : L) := hv k (mem_univ k)
  have shift (k : L) : a (e.symm k) + 2 * a k + a (e.symm (e.symm k)) = 1 := by
    simpa only [Equiv.apply_symm_apply] using recu (e.symm k)
  have eq : 2 * a u + 2 * a v = 1 := by
    linarith [shift u, shift v, hmin (e.symm u), hmin (e.symm (e.symm u)),
      hmax (e.symm v), hmax (e.symm (e.symm v))]
  change a ⟨i, hi⟩ = 1 / 4
  linarith [shift u, shift (e.symm u), hmin (e.symm u), hmin (e.symm (e.symm u)),
    hmax (e.symm (e.symm (e.symm u))), hmax ⟨i, hi⟩, hmin ⟨i, hi⟩]

/-- The same set L contains two distinct heads of one of its own vertices.
Outside L both forward and reverse loads are strictly positive. -/
theorem fork_of_nonneg_load [Nonempty V] (hf : IsQFree D 3) (hsink : ∀ i, ∃ j, D i j)
    (L : Finset V) (hne : Lᶜ.Nonempty)
    (w : V → ℝ) (hw : ∀ j, 0 < w j)
    (hload : ∀ i, 0 ≤ ∑ j, score D i j * w j)
    (hrow : ∀ i ∉ L, 0 < ∑ j, score D i j * w j)
    (hcol : ∀ j ∉ L, 0 < ∑ i, score D i j) :
    ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, D i j ∧ D i k ∧ j ≠ k := by
  obtain ⟨p, hp, hp1, hzero, hk⟩ := left_kernel_of_nonneg_load hf w hw hload
  have hs : ∀ i ∉ L, p i = 0 := fun i hi => hzero i (hrow i hi)
  by_contra bad
  have hfun : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, D i j → D i k → j = k :=
    fun i hi j hj k hk' hij hik => Classical.byContradiction fun h =>
      bad ⟨i, hi, j, hj, k, hk', hij, hik, h⟩
  have he := constant_of_functional_support L hsink p hp hp1 hk hs hfun
  apply kernel_not_proportional hf L hne (fun _ => 1) (fun _ => zero_lt_one)
    (by simpa only [one_mul] using hcol) p hk hs (1 / 4) (by norm_num)
  simpa only [mul_one] using he

/-- The low vertices at the target degree r. -/
def low (D : V → V → Prop) [DecidableRel D] (r : ℕ) : Finset V :=
  univ.filter fun i => (inN D i).card < r

omit [DecidableEq V] in
@[simp] lemma mem_low {i : V} {r : ℕ} : i ∈ low D r ↔ (inN D i).card < r := by
  simp [low]

lemma high_nonempty [Nonempty V] {r : ℕ} (ho : ∀ v, r ≤ (outN D v).card) :
    (low D r)ᶜ.Nonempty := by
  by_contra hn
  have h : ∀ i, (inN D i).card < (outN D i).card := by
    intro i
    apply lt_of_lt_of_le _ (ho i)
    by_contra hi
    exact hn ⟨i, mem_compl.mpr (mt mem_low.mp hi)⟩
  have hlt := sum_lt_sum_of_nonempty (s := univ) univ_nonempty (fun i _ => h i)
  exact hlt.ne (sum_inN_card_eq_sum_outN_card D)

/-- A 3-free graph at the conjectured threshold must have a vertex strictly
below the Seymour degree bound or an internal fork among the low vertices. -/
theorem strict_or_low_fork [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r) :
    (∃ i, 1 + 2 * (outN D i).card + (inN D i).card < Fintype.card V) ∨
    ∃ i ∈ low D r, ∃ j ∈ low D r, ∃ k ∈ low D r, D i j ∧ D i k ∧ j ≠ k := by
  by_cases h : ∃ i, 1 + 2 * (outN D i).card + (inN D i).card < Fintype.card V
  · exact Or.inl h
  push Not at h
  have hsink (i : V) : ∃ j, D i j := by
    obtain ⟨j, hj⟩ := card_pos.mp (hr.trans_le (ho i))
    exact ⟨j, mem_outN.mp hj⟩
  refine Or.inr (fork_of_nonneg_load hf hsink (low D r) (high_nonempty ho)
    (fun _ => 1) (fun _ => zero_lt_one) ?_ ?_ ?_)
  · intro i
    simp only [mul_one, score_row_sum, sub_nonneg]
    exact_mod_cast h i
  · intro i hi
    simp only [mem_low, not_lt] at hi
    simp only [mul_one, score_row_sum, sub_pos]
    exact_mod_cast (by have := ho i; omega :
      Fintype.card V < 1 + 2 * (outN D i).card + (inN D i).card)
  · intro j hj
    simp only [mem_low, not_lt] at hj
    rw [score_column_sum, sub_pos]
    exact_mod_cast (by have := ho j; omega :
      Fintype.card V < 1 + 2 * (inN D j).card + (outN D j).card)

/-- CH at cutoff three for arbitrary degree when the indegree is at least r−1
and each vertex of indegree below r has at most one such successor. -/
theorem order_of_functional_low [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hi : ∀ i, r ≤ (inN D i).card + 1)
    (hfun : ∀ i ∈ low D r, ∀ j ∈ low D r, ∀ k ∈ low D r, D i j → D i k → j = k) :
    3 * r < Fintype.card V := by
  by_contra! hn
  rcases strict_or_low_fork hf hr ho hn with ⟨i, h⟩ | ⟨i, hil, j, hjl, k, hkl, hij, hik, hne⟩
  · have := ho i
    have := hi i
    omega
  · exact hne (hfun i hil j hjl k hkl hij hik)

omit [DecidableEq V] [DecidableRel D] [Fintype V] in
/-- A predecessor in T for every member of T and a fork in L require at least
five vertices in L. The fork's tail need not lie in T. -/
theorem five_of_predecessors_and_fork (hf : IsQFree D 3) (L T : Finset V)
    (hT : T.Nonempty) (hsub : T ⊆ L) (hpred : ∀ v ∈ T, ∃ u ∈ T, D u v)
    (hfork : ∃ i ∈ L, ∃ j ∈ L, ∃ k ∈ L, D i j ∧ D i k ∧ j ≠ k) :
    5 ≤ L.card := by
  classical
  have ne {a b : V} (h : D a b) : a ≠ b := by
    rintro rfl
    exact isQFree_irrefl (by decide) hf _ h
  have ne2 {a b c : V} (h : D a b) (h' : D b c) : a ≠ c := by
    rintro rfl
    exact isQFree_asym (by decide) hf h h'
  have ne3 {a b c d : V} (h : D a b) (h' : D b c) (h'' : D c d) : a ≠ d := by
    rintro rfl
    exact isQFree_no_tri le_rfl hf h h' h''
  obtain ⟨i, hi, j, hj, k, hk, hij, hik, hjk⟩ := hfork
  by_cases ht : i ∈ T
  · obtain ⟨a, ha, hai⟩ := hpred i ht
    obtain ⟨b, hb, hba⟩ := hpred a ha
    have cover : ({b, a, i, j, k} : Finset V) ⊆ L := by
      simp [insert_subset_iff, hsub hb, hsub ha, hi, hj, hk]
    have size : ({b, a, i, j, k} : Finset V).card = 5 := by
      simp [ne hba, ne hai, ne hij, ne hik, hjk, ne2 hba hai,
        ne2 hai hij, ne2 hai hik, ne3 hba hai hij, ne3 hba hai hik]
    exact size.ge.trans (card_le_card cover)
  · obtain ⟨a, ha⟩ := hT
    obtain ⟨b, hb, hba⟩ := hpred a ha
    obtain ⟨c, hc, hcb⟩ := hpred b hb
    obtain ⟨d, hd, hdc⟩ := hpred c hc
    have cover : ({d, c, b, a} : Finset V) ⊆ T := by
      simp [insert_subset_iff, hd, hc, hb, ha]
    have size : ({d, c, b, a} : Finset V).card = 4 := by
      simp [ne hdc, ne hcb, ne hba, ne2 hdc hcb, ne2 hcb hba, ne3 hdc hcb hba]
    have hlt := card_lt_card (show T ⊂ L from ⟨hsub, fun h => ht (h hi)⟩)
    have := card_le_card cover
    omega

/-- Under the nonnegative load hypothesis, the forward zero rows contain
a nonempty set T in which every vertex has a predecessor. -/
theorem zero_load_predecessors [Nonempty V] (hf : IsQFree D 3)
    (hsink : ∀ i, ∃ j, D i j) (w : V → ℝ) (hw : ∀ j, 0 < w j)
    (hload : ∀ i, 0 ≤ ∑ j, score D i j * w j) :
    ∃ T : Finset V, T.Nonempty ∧ (∀ v ∈ T, ∑ j, score D v j * w j = 0) ∧
      ∀ v ∈ T, ∃ u ∈ T, D u v := by
  have orient : OAI.SeymourSecondNeighborhood.IsOriented D :=
    ⟨isQFree_irrefl (by decide) hf, isQFree_asym (by decide) hf⟩
  have gap := score_row_le_gap D hf w (fun i => (hw i).le)
  obtain ⟨T, ht, he, hp⟩ := BR.TwoSeymour.tied_cycle D orient hsink w hw
    (fun v => sub_nonneg.mp ((hload v).trans (gap v)))
  refine ⟨T, ht, ?_, hp⟩
  intro v hv
  have h := gap v
  rw [he v hv, sub_self] at h
  exact le_antisymm h (hload v)

/-- At the CH(3) threshold, a reverse degree loss of at most one forces
at least five low vertices, a fork on the low vertices, and a nonempty
subset with internal predecessors. The latter vertices are tight in both
degree constraints. -/
theorem near_regular_structure [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r)
    (hi : ∀ i, r ≤ (inN D i).card + 1) :
    Fintype.card V = 3 * r ∧ 5 ≤ (low D r).card ∧
    (∃ i ∈ low D r, ∃ j ∈ low D r, ∃ k ∈ low D r, D i j ∧ D i k ∧ j ≠ k) ∧
    ∃ T : Finset V, T.Nonempty ∧ T ⊆ low D r ∧
      (∀ v ∈ T, (outN D v).card = r ∧ (inN D v).card + 1 = r) ∧
      ∀ v ∈ T, ∃ u ∈ T, D u v := by
  have hsink (i : V) : ∃ j, D i j := by
    obtain ⟨j, hj⟩ := card_pos.mp (hr.trans_le (ho i))
    exact ⟨j, mem_outN.mp hj⟩
  have hload (i : V) : 0 ≤ ∑ j, score D i j * (1 : ℝ) := by
    simp only [mul_one, score_row_sum, sub_nonneg]
    exact_mod_cast (by have := ho i; have := hi i; omega :
      Fintype.card V ≤ 1 + 2 * (outN D i).card + (inN D i).card)
  obtain ⟨T, ht, he, hp⟩ := zero_load_predecessors hf hsink (fun _ => 1)
    (fun _ => zero_lt_one) hload
  have tight (v : V) (hv : v ∈ T) :
      Fintype.card V = 3 * r ∧ (outN D v).card = r ∧ (inN D v).card + 1 = r := by
    have h := he v hv
    simp only [mul_one, score_row_sum, sub_eq_zero] at h
    have e : 1 + 2 * (outN D v).card + (inN D v).card = Fintype.card V := by exact_mod_cast h
    have := ho v
    have := hi v
    omega
  have hsub : T ⊆ low D r := by
    intro v hv
    exact mem_low.mpr (by have := tight v hv; omega)
  have fork := (strict_or_low_fork hf hr ho hn).resolve_left (by
    rintro ⟨v, h⟩
    have := ho v
    have := hi v
    omega)
  exact ⟨(tight ht.choose ht.choose_spec).1, five_of_predecessors_and_fork hf _ _ ht hsub hp fork,
    fork, T, ht, hsub, fun v hv => (tight v hv).2, hp⟩

end

end LeanCH.DirectCapstone.SeymourDeletion

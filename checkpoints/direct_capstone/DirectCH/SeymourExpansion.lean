import checkpoints.direct_capstone.DirectCH.SeymourSupport

/-! # Two predecessors across every cut containing the low vertices

At the cutoff-three threshold, start with any proper set K containing the
vertices of indegree below r. If each outside vertex has at most one parent
in K, the reverse score on the outside has nonnegative row sums. Its zero
rows have one parent in K and point to the rest of K. The probability
on those rows forces a common parent and then a strict degree increase.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.SeymourDeletion

open Finset

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

omit [Fintype V] in
private lemma partial_column (hf : IsQFree D 3) (K : Finset V) (j : V) (hj : j ∉ K)
    (hu : ∀ a ∈ K, ∀ b ∈ K, D a j → D b j → a = b) :
    (∑ i ∈ K, score D i j) ≤ 1 ∧
    (1 ≤ ∑ i ∈ K, score D i j →
      ∃ a ∈ K, D a j ∧ ∀ b ∈ K, b ≠ a → D j b) := by
  have hne (i : V) (hi : i ∈ K) : i ≠ j := fun h => hj (h ▸ hi)
  have hc (i : V) (hi : i ∈ K) (hn : ¬D i j) : score D i j ≤ 0 := by
    by_cases h : D j i <;> norm_num [score, hne i hi, hn, h]
  by_cases h : ∃ a ∈ K, D a j
  · obtain ⟨a, ha, haj⟩ := h
    have htop : score D a j = 1 := by
      norm_num [score, hne a ha, haj, isQFree_asym (by decide) hf haj]
    have hrest (i : V) (hi : i ∈ K.erase a) : score D i j ≤ 0 := by
      obtain ⟨hn, hm⟩ := mem_erase.mp hi
      exact hc i hm (fun hij => hn (hu i hm a ha hij haj))
    have hs := sum_nonpos hrest
    rw [← add_sum_erase K _ ha, htop]
    refine ⟨by linarith, fun ht => ⟨a, ha, haj, ?_⟩⟩
    intro b hb hba
    have hz : ∑ i ∈ K.erase a, score D i j = 0 := by linarith
    have hbz := (sum_eq_zero_iff_of_nonpos hrest).mp hz b (mem_erase.mpr ⟨hba, hb⟩)
    have hbj : ¬D b j := fun hij => hba (hu b hb a ha hij haj)
    by_contra hnot
    norm_num [score, hne b hb, hbj, hnot] at hbz
  · have hs : ∑ i ∈ K, score D i j ≤ 0 :=
      sum_nonpos fun i hi => hc i hi (fun hij => h ⟨i, hi, hij⟩)
    exact ⟨by linarith, fun ht => False.elim (by linarith)⟩

omit [Fintype V] in
private lemma score_estimates (hf : IsQFree D 3) (x y : V) :
    score D x y ≤ 1 ∧ (¬D x y → score D x y ≤ 0) ∧
    (x ≠ y → ¬D x y → ¬D y x → score D x y = -1) := by
  by_cases h : x = y
  · subst y
    norm_num [score, isQFree_irrefl (by decide) hf x]
  by_cases a : D x y
  · norm_num [score, h, a, isQFree_asym (by decide) hf a]
  by_cases b : D y x <;> norm_num [score, h, a, b]

/-- In an exact right kernel the support cannot be partitioned into
nonempty parts with no arcs between them. -/
theorem kernel_support_connected (hf : IsQFree D 3) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hk : ∀ i, ∑ j, score D i j * z j = 0)
    (C : V → Prop)
    (hcut : ∀ i j, 0 < z i → 0 < z j → D i j → (C i ↔ C j))
    {x y : V} (hx : 0 < z x) (hy : 0 < z y) (hcx : C x) : C y := by
  by_contra hcy
  let f := fun j => (score D x j + score D y j) * z j
  have hn (j : V) (_ : j ∈ univ) : f j ≤ 0 := by
    rcases (hz j).eq_or_lt with hj | hj
    · simp [f, ← hj]
    have off : ∀ i k, 0 < z i → 0 < z k → C i → ¬C k → score D i k = -1 := by
      intro i k hi hk' ci ck
      exact (score_estimates hf i k).2.2 (fun e => ck (e ▸ ci))
        (fun e => ck ((hcut i k hi hk' e).mp ci))
        (fun e => ck ((hcut k i hk' hi e).mpr ci))
    apply mul_nonpos_of_nonpos_of_nonneg _ hj.le
    by_cases cj : C j
    · have ey := (score_estimates hf y j).2.2 (fun e => hcy (e.symm ▸ cj))
        (fun e => hcy ((hcut y j hy hj e).mpr cj))
        (fun e => hcy ((hcut j y hj hy e).mp cj))
      linarith [(score_estimates hf x j).1]
    · linarith [off x j hx hj hcx cj, (score_estimates hf y j).1]
  have sum : ∑ j, f j = 0 := by simp only [f, add_mul, sum_add_distrib, hk, add_zero]
  have zero := (sum_eq_zero_iff_of_nonpos hn).mp sum x (mem_univ x)
  have ey := (score_estimates hf y x).2.2 (fun e => hcy (e.symm ▸ hcx))
    (fun e => hcy ((hcut y x hy hx e).mpr hcx))
    (fun e => hcy ((hcut x y hx hy e).mp hcx))
  have ex := (score_estimates hf x x).2.1 (isQFree_irrefl (by decide) hf x)
  exact (mul_neg_of_neg_of_pos (by linarith : score D x x + score D y x < 0) hx).ne zero

/-- A row with no arc to positive mass must receive from the entire support
except possibly itself. -/
theorem kernel_all_parents (hf : IsQFree D 3) (z : V → ℝ)
    (hz : ∀ i, 0 ≤ z i) (hk : ∀ i, ∑ j, score D i j * z j = 0)
    {x : V} (hmiss : ∀ j, 0 < z j → ¬D x j) {y : V} (hy : 0 < z y)
    (hne : x ≠ y) : D y x := by
  have hn (j : V) (_ : j ∈ univ) : score D x j * z j ≤ 0 := by
    rcases (hz j).eq_or_lt with hj | hj
    · simp [← hj]
    exact mul_nonpos_of_nonpos_of_nonneg ((score_estimates hf x j).2.1 (hmiss j hj)) hj.le
  have he := (sum_eq_zero_iff_of_nonpos hn).mp (hk x) y (mem_univ _)
  by_contra h
  rw [(score_estimates hf x y).2.2 hne (hmiss y hy) h] at he
  linarith

/-- If all exterior vertices have twice their indegree plus r at least
the order, two distinct members of K have a common exterior successor.
That successor has nonpositive reverse score on the complement of K. -/
theorem two_parents_across_cut (hf : IsQFree D 3) {r : ℕ}
    (ho : ∀ i, r ≤ (outN D i).card)
    (K : Finset V) (hK : 2 ≤ K.card) (hH : Kᶜ.Nonempty)
    (hi : ∀ j ∉ K, Fintype.card V ≤ 2 * (inN D j).card + r) :
    ∃ j ∉ K, (∑ i ∈ Kᶜ, score D i j) ≤ 0 ∧
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ D a j ∧ D b j := by
  classical
  by_contra hbad
  let H := Kᶜ
  let E := fun i j : H => D i.1 j.1
  have hfree : IsQFree E 3 := isQFree_subtype hf (fun i => i ∈ H)
  have hne (j : H) : j.1 ∉ K := mem_compl.mp j.2
  let s := fun j : H => ∑ i ∈ H, score D i j.1
  have col (j : H) (hj : s j ≤ 0) :
      s j = 0 ∧ (outN D j.1).card = r ∧
      ∃ a ∈ K, D a j.1 ∧ ∀ b ∈ K, b ≠ a → D j.1 b := by
    have hu (a : V) (ha : a ∈ K) (b : V) (hb : b ∈ K) (haj : D a j.1) (hbj : D b j.1) :
        a = b := by
      by_contra hab
      exact hbad ⟨j.1, hne j, hj, a, ha, b, hb, hab, haj, hbj⟩
    obtain ⟨hp, hshape⟩ := partial_column hf K j.1 (hne j) hu
    have he : (∑ i ∈ K, score D i j.1) + s j =
        1 + 2 * ((inN D j.1).card : ℝ) + ((outN D j.1).card : ℝ) - Fintype.card V :=
      (sum_add_sum_compl K _).trans (score_column_sum D j.1)
    have hi' : (Fintype.card V : ℝ) ≤ 2 * (inN D j.1).card + r := by
      exact_mod_cast hi _ (hne j)
    have ho' : (r : ℝ) ≤ (outN D j.1).card := by exact_mod_cast ho _
    refine ⟨by linarith, ?_, hshape (by linarith)⟩
    exact_mod_cast (show ((outN D j.1).card : ℝ) = r by linarith)
  have nonneg (j : H) : 0 ≤ s j := by
    by_contra! h
    exact h.ne (col j h.le).1
  let : Nonempty H := ⟨⟨hH.choose, hH.choose_spec⟩⟩
  have sum (j : H) : (∑ i, score (revAdj E) j i * (1 : ℝ)) = s j := by
    have he (i : H) : score (revAdj E) j i = score D i.1 j.1 :=
      (score_rev E j i).trans (score_subtype D i j)
    simp only [mul_one, he, s]
    exact sum_coe_sort H (fun i => score D i j.1)
  obtain ⟨z, hz, hz1, hzero, he⟩ := left_kernel_of_nonneg_load (isQFree_revAdj hfree)
    (fun _ => 1) (fun _ => zero_lt_one) (fun j => (sum j).symm ▸ nonneg j)
  have hk (i : H) : ∑ j, score E i j * z j = 0 := by
    simpa only [score_rev, mul_comm] using he i
  have shape (j : H) (hj : 0 < z j) : (outN D j.1).card = r ∧
      ∃ a ∈ K, D a j.1 ∧ ∀ b ∈ K, b ≠ a → D j.1 b := by
    have hle : s j ≤ 0 := by
      by_contra! h
      exact hj.ne' (hzero j (by simpa only [sum] using h))
    exact (col j hle).2
  obtain ⟨x, _, hx0⟩ := exists_ne_zero_of_sum_ne_zero (show (∑ j, z j) ≠ 0 by rw [hz1]; norm_num)
  have hx : 0 < z x := lt_of_le_of_ne (hz x) (Ne.symm hx0)
  obtain ⟨dx, a, ha, hax, hout⟩ := shape x hx
  -- An arc between two positive vertices forces their parents in K to agree.
  have same (u v : H) (hu : 0 < z u) (hv : 0 < z v) (huv : E u v) :
      D a u.1 ↔ D a v.1 := by
    obtain ⟨_, b, hb, hbu, hub⟩ := shape u hu
    obtain ⟨_, c, hc, hcv, hvc⟩ := shape v hv
    have e : b = c := by
      by_contra h
      exact isQFree_no_tri le_rfl hf hbu huv (hvc b hb h)
    subst c
    by_cases h : a = b
    · subst b
      exact iff_of_true hbu hcv
    · exact iff_of_false (isQFree_asym (by decide) hf (hub a ha h))
        (isQFree_asym (by decide) hf (hvc a ha h))
  have shared (j : H) (hj : 0 < z j) : D a j.1 :=
    kernel_support_connected hfree z hz hk (fun i => D a i.1) same hx hj hax
  obtain ⟨b, hb, hba⟩ : ∃ b ∈ K, b ≠ a := by
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (by omega : 1 < K.card)
    by_cases h : u = a
    · exact ⟨v, hv, h ▸ huv.symm⟩
    · exact ⟨u, hu, h⟩
  have all (j : H) (hj : 0 < z j) : D j.1 b := by
    obtain ⟨_, c, hc, hcj, hjc⟩ := shape j hj
    have h : a = c := by
      by_contra h
      exact isQFree_asym (by decide) hf (shared j hj) (hjc a ha h)
    exact hjc b hb (h ▸ hba)
  -- Every positive vertex sees b and all successors of b.
  have hxb := all x hx
  have hsub : insert b (outN D b) ⊆ outN D x.1 := by
    intro i hi'
    rw [mem_outN]
    rcases mem_insert.mp hi' with rfl | hbi
    · exact hxb
    have hbi' := mem_outN.mp hbi
    by_cases him : i ∈ K
    · exact hout i him (fun h => isQFree_no_tri le_rfl hf hax hxb (h ▸ hbi'))
    let u : H := ⟨i, mem_compl.mpr him⟩
    have miss (j : H) (hj : 0 < z j) : ¬ E u j :=
      isQFree_no_tri le_rfl hf (all j hj) hbi'
    have une : u ≠ x := fun h => isQFree_asym (by decide) hf hxb
      (show D b x.1 from h ▸ (show D b u.1 from hbi'))
    exact kernel_all_parents hfree z hz hk miss hx une
  have hc := card_le_card hsub
  rw [card_insert_of_notMem (fun h => isQFree_irrefl (by decide) hf b (mem_outN.mp h)), dx] at hc
  have := ho b
  omega

/-- No atom of an exact left-kernel probability can have mass one half.
At such an atom a, every other positive row would have to point to a. -/
theorem kernel_no_half (hf : IsQFree D 3)
    {p : V → ℝ} (hp : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1)
    (hk : ∀ j, ∑ i, p i * score D i j = 0) (a : V) : p a ≠ 1 / 2 := by
  intro ha
  have diag (j : V) : score D j j = 0 := by
    norm_num [score, isQFree_irrefl (by decide) hf j]
  have bound (i j : V) : |score D i j| ≤ 1 := by
    by_cases h : i = j
    · simp [h, diag]
    by_cases f : D i j
    · norm_num [score, h, f, isQFree_asym (by decide) hf f]
    by_cases b : D j i <;> norm_num [score, h, f, b]
  have mass : ∑ i ∈ univ.erase a, p i = 1 / 2 := by
    rw [sum_erase_eq_sub (mem_univ a), hp1, ha]
    norm_num
  have edge (j : V) (hj : j ∈ univ.erase a) (hpos : 0 < p j) : D j a := by
    by_contra no
    have hne := (mem_erase.mp hj).1
    have ab : |score D a j| = 1 := by
      by_cases h : D a j <;> norm_num [score, hne.symm, no, h]
    have hlt : |∑ i ∈ univ.erase a, p i * score D i j| < 1 / 2 := by
      rw [← mass]
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      refine sum_lt_sum (fun i _ => ?_) ⟨j, hj, ?_⟩
      · rw [abs_mul, abs_of_nonneg (hp i)]
        simpa using mul_le_mul_of_nonneg_left (bound i j) (hp i)
      · rw [diag, mul_zero, abs_zero]; exact hpos
    rw [sum_erase_eq_sub (mem_univ a), hk j, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg (hp a), ab, ha, mul_one] at hlt
    exact lt_irrefl _ hlt
  have hsum : (∑ i ∈ univ.erase a, p i * score D i a) = ∑ i ∈ univ.erase a, p i := by
    apply sum_congr rfl
    intro i hi
    rcases (hp i).eq_or_lt with hz | hz
    · simp [← hz]
    have e := edge i hi hz
    norm_num [score, (mem_erase.mp hi).1, e, isQFree_asym (by decide) hf e]
  rw [sum_erase_eq_sub (mem_univ a), hk a, diag, mass] at hsum
  norm_num at hsum

/-- With only one possible negative row, of size at most one, that row
and all zero rows cannot share a common successor. Double its price and
use the resulting kernel to force an atom of mass one half. -/
theorem no_unique_exception_at_head [Nonempty V] (hf : IsQFree D 3) (a y : V) (hay : D a y)
    (ha : -1 ≤ ∑ j, score D a j)
    (hrest : ∀ i, i ≠ a → (0 ≤ ∑ j, score D i j) ∧
      ((∑ j, score D i j) < 1 → D i y)) : False := by
  let w : V → ℝ := fun j => 1 + if j = y then 1 else 0
  have hw (j : V) : 0 < w j := by unfold w; split <;> norm_num
  have step (i : V) : (∑ j, score D i j * w j) = (∑ j, score D i j) + score D i y := by
    simp [w, mul_add, sum_add_distrib]
  have top (i : V) (h : D i y) : score D i y = 1 := by
    have ne : i ≠ y := by rintro rfl; exact isQFree_irrefl (by decide) hf _ h
    norm_num [score, ne, h, isQFree_asym (by decide) hf h]
  have lower (i : V) : -1 ≤ score D i y := by
    unfold score
    split_ifs <;> norm_num
  have good (i : V) (hi : i ≠ a) :
      0 < ∑ j, score D i j * w j ∨ score D i y = -1 := by
    rw [step]
    obtain ⟨h, h'⟩ := hrest i hi
    rcases lt_or_ge (∑ j, score D i j) 1 with ht | ht
    · left
      rw [top i (h' ht)]
      linarith
    · rcases (lower i).eq_or_lt with he | he
      · exact Or.inr he.symm
      · left; linarith
  have load (i : V) : 0 ≤ ∑ j, score D i j * w j := by
    by_cases hi : i = a
    · rw [hi, step, top a hay]; linarith
    rcases good i hi with h | h
    · exact h.le
    · have h1 : 1 ≤ ∑ j, score D i j := by
        by_contra! he
        linarith [top i ((hrest i hi).2 he)]
      rw [step, h]; linarith
  obtain ⟨p, hp, hp1, hz, hk⟩ := left_kernel_of_nonneg_load hf w hw load
  have sum : (∑ i ∈ univ.erase a, p i * score D i y) = ∑ i ∈ univ.erase a, -p i := by
    apply sum_congr rfl
    intro i hi
    rcases good i (mem_erase.mp hi).1 with h | h
    · simp [hz i h]
    · simp [h]
  rw [sum_erase_eq_sub (mem_univ a), hk y, top a hay, sum_neg_distrib,
    sum_erase_eq_sub (mem_univ a), hp1] at sum
  exact kernel_no_half hf hp hp1 hk a (by linarith)

/-- Double the price at a common successor of all low vertices. At most
one row can be short by one, and the other rows must be nonnegative. -/
theorem order_of_common_successor [Nonempty V] (hf : IsQFree D 3) {r : ℕ}
    (ho : ∀ i, r ≤ (outN D i).card) (a y : V) (hay : D a y)
    (ha : Fintype.card V ≤ 2 * r + (inN D a).card + 2)
    (hi : ∀ i, i ≠ a → Fintype.card V ≤ 2 * r + (inN D i).card + 1)
    (hy : ∀ i ∈ low D r, D i y) : 3 * r < Fintype.card V := by
  by_contra! hn
  apply no_unique_exception_at_head hf a y hay
  · rw [score_row_sum]
    have e : (Fintype.card V : ℝ) ≤ 1 + 2 * (outN D a).card + (inN D a).card + 1 := by
      exact_mod_cast (by have := ho a; omega :
        Fintype.card V ≤ 1 + 2 * (outN D a).card + (inN D a).card + 1)
    linarith
  intro i hia
  rw [score_row_sum]
  have := ho i
  have := hi i hia
  constructor
  · rw [sub_nonneg]
    exact_mod_cast (by omega : Fintype.card V ≤ 1 + 2 * (outN D i).card + (inN D i).card)
  · intro hlt
    apply hy i
    rw [mem_low]
    have h : 1 + 2 * (outN D i).card + (inN D i).card < 1 + Fintype.card V := by
      exact_mod_cast (sub_lt_iff_lt_add.mp hlt)
    omega

theorem two_le_card_low [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r) :
    2 ≤ (low D r).card := by
  have hs (i : V) : ∃ j, D i j := by
    obtain ⟨j, hj⟩ := card_pos.mp (hr.trans_le (ho i))
    exact ⟨j, mem_outN.mp hj⟩
  obtain ⟨a, b, hab, ha, hb⟩ := two_forward_degree_witnesses D hf hs
  exact one_lt_card.mpr ⟨a, mem_low.mpr (by have := ho a; omega),
    b, mem_low.mpr (by have := ho b; omega), hab⟩

/-- Every proper set containing all the low vertices admits another vertex with two distinct parents in the set. -/
theorem extend_from_low [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r)
    (K : Finset V) (hsub : low D r ⊆ K) (hK : K ≠ univ) :
    ∃ j ∉ K, (∑ i ∈ Kᶜ, score D i j) ≤ 0 ∧
      ∃ a ∈ K, ∃ b ∈ K, a ≠ b ∧ D a j ∧ D b j := by
  have hH : Kᶜ.Nonempty := by
    by_contra he
    apply hK
    exact eq_univ_iff_forall.mpr fun i => Classical.byContradiction fun h =>
      he ⟨i, mem_compl.mpr h⟩
  have hc := (two_le_card_low hf hr ho hn).trans (card_le_card hsub)
  apply two_parents_across_cut hf ho K hc hH
  intro i hi
  have h : r ≤ (inN D i).card := le_of_not_gt (fun h => hi (hsub (mem_low.mpr h)))
  omega

/-- The loss in indegree grows by two units per missing vertex below 3r.
The two basic degree witnesses each cost at least 1 + 3r − n units.
The equality and common-successor arguments force two additional units. -/
theorem total_deficit_bound [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r) :
    4 + 2 * (3 * r - Fintype.card V) ≤ ∑ i, (r - (inN D i).card) := by
  by_contra! small
  let L := low D r
  let f := fun i => r - (inN D i).card
  let d := 1 + (3 * r - Fintype.card V)
  have hd : 1 ≤ d := by unfold d; omega
  have hle : ∑ i ∈ L, f i ≤ 2 * d + 1 := by
    have hlt : ∑ i ∈ L, f i < 4 + 2 * (3 * r - Fintype.card V) :=
      lt_of_le_of_lt (sum_le_sum_of_subset (subset_univ L)) small
    unfold d
    omega
  have hs (i : V) : ∃ j, D i j := by
    obtain ⟨j, hj⟩ := card_pos.mp (hr.trans_le (ho i))
    exact ⟨j, mem_outN.mp hj⟩
  obtain ⟨u, v, huv, hu, hv⟩ := two_forward_degree_witnesses D hf hs
  have fu : d ≤ f u := by unfold d f; have := ho u; omega
  have fv : d ≤ f v := by unfold d f; have := ho v; omega
  have cost (a b : V) (hab : a ≠ b) (fa : d ≤ f a) (fb : d ≤ f b) :
      f a + f b + (L.card - 2) ≤ 2 * d + 1 := by
    have hal : a ∈ L := mem_low.mpr (by unfold f at fa; omega)
    have hbl : b ∈ L.erase a :=
      mem_erase.mpr ⟨hab.symm, mem_low.mpr (by unfold f at fb; omega)⟩
    let S := (L.erase a).erase b
    have hS : S.card ≤ ∑ i ∈ S, f i := by
      calc
        S.card = ∑ _i ∈ S, 1 := by simp
        _ ≤ _ := sum_le_sum fun i hi => by
          have := mem_low.mp (mem_erase.mp (mem_erase.mp hi).2).2
          unfold f
          omega
    have eq : S.card = L.card - 2 := by
      unfold S
      rw [card_erase_of_mem hbl, card_erase_of_mem hal]
      omega
    rw [← add_sum_erase L f hal, ← add_sum_erase (L.erase a) f hbl] at hle
    change f a + (f b + ∑ i ∈ S, f i) ≤ _ at hle
    omega
  have hl : L.card ≤ 3 := by have := cost u v huv fu fv; omega
  -- If there is no strict row, both the predecessor set and the fork lie in L.
  obtain ⟨a, fa⟩ : ∃ i, d < f i := by
    by_contra! hall
    have rows (i : V) : Fintype.card V ≤ 1 + 2 * (outN D i).card + (inN D i).card := by
      have h := hall i
      unfold d f at h
      have := ho i
      omega
    have hload (i : V) : 0 ≤ ∑ j, score D i j * (1 : ℝ) := by
      simp only [mul_one, score_row_sum, sub_nonneg]
      exact_mod_cast rows i
    obtain ⟨T, ht, he, hp⟩ := zero_load_predecessors hf hs (fun _ => 1)
      (fun _ => zero_lt_one) hload
    have hsub : T ⊆ L := by
      intro i hi
      have h := he i hi
      simp only [mul_one, score_row_sum, sub_eq_zero] at h
      have e : 1 + 2 * (outN D i).card + (inN D i).card = Fintype.card V := by exact_mod_cast h
      exact mem_low.mpr (by have := ho i; omega)
    have fork := (strict_or_low_fork hf hr ho hn).resolve_left (by
      rintro ⟨i, hi⟩
      exact hi.not_ge (rows i))
    exact (five_of_predecessors_and_fork hf L T ht hsub hp fork).not_gt (by omega)
  obtain ⟨b, hab, fb⟩ : ∃ b, a ≠ b ∧ d ≤ f b := by
    by_cases h : a = u
    · exact ⟨v, h ▸ huv, fv⟩
    · exact ⟨u, h, fu⟩
  have he := cost a b hab fa.le fb
  have hcard : L.card ≤ 2 := by omega
  have hne : L ≠ univ := by
    obtain ⟨x, hx⟩ := high_nonempty ho
    exact fun h => (mem_compl.mp hx) (show x ∈ L by rw [h]; exact mem_univ _)
  have hal : a ∈ L := mem_low.mpr (by unfold f at fa; omega)
  have hbl : b ∈ L := mem_low.mpr (by unfold f at fb; omega)
  have pair (x y : V) (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) : L = {x, y} :=
    (eq_of_subset_of_card_le (show ({x, y} : Finset V) ⊆ L by simp [insert_subset_iff, hx, hy])
      (by rw [card_pair hxy]; exact hcard)).symm
  obtain ⟨y, _, _, i, hil, j, hjl, hij, hiy, hjy⟩ := extend_from_low hf hr ho hn L Subset.rfl hne
  have both (x : V) (hxl : x ∈ L) : D x y := by
    rw [pair i j hil hjl hij, mem_insert, mem_singleton] at hxl
    rcases hxl with rfl | rfl <;> assumption
  have ha : Fintype.card V ≤ 2 * r + (inN D a).card + 2 := by
    have e : f a ≤ d + 1 := by omega
    unfold d f at e
    omega
  have hi (x : V) (hxa : x ≠ a) : Fintype.card V ≤ 2 * r + (inN D x).card + 1 := by
    by_cases hxl : x ∈ L
    · rw [pair a b hal hbl hab, mem_insert, mem_singleton] at hxl
      have e : f b ≤ d := by omega
      unfold f d at e
      rw [hxl.resolve_left hxa]
      omega
    · have hni := mt mem_low.mpr hxl
      omega
  exact hn.not_gt (order_of_common_successor hf ho a y (both a hal) ha hi both)

/-- Uniform consequence, independent of the order slack. -/
theorem four_le_total_deficit [Nonempty V] (hf : IsQFree D 3) {r : ℕ} (hr : 0 < r)
    (ho : ∀ i, r ≤ (outN D i).card) (hn : Fintype.card V ≤ 3 * r) :
    4 ≤ ∑ i, (r - (inN D i).card) := by
  exact le_trans (Nat.le_add_right _ _) (total_deficit_bound hf hr ho hn)

end

end LeanCH.DirectCapstone.SeymourDeletion

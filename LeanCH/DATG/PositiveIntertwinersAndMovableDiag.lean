import LeanCH.DATG.Core
import LeanCH.DATG.OperadAndTightTwinEquiv

/-!
# Positive intertwiners, fractional packings and movable diagonals

The common row game is `I + q A`. Root transport uses both adjacency
directions and finite level sets. Stationary averaging yields column
certificates for packings and cell selectors. The last reduction uses one
protected maximum in either orientation of a minimum weighted obstruction.

Sources: DATG 2 §2, DATG 6 §5.1, and DATG 15 §§6, 8.
-/

open Finset

namespace DATG.Capstone

/-! ### Positive intertwiners and rooted cuts

An entry of positive mass matches every color obtained by counting forwards and
backwards. We take *all* support-invariant colors at once. Their classes give
the equitable partition directly, without a stopping-time argument. -/

section RootTransport
open Matrix
variable {n : ℕ} {D : OrientedDigraph n} {x y : Fin n}
  {L : Matrix (Fin n) (Fin n) ℝ}

/-- A doubly stochastic transport taking the unit mass at x to y.
Both adjacency directions are included for non-normal matrices. -/
structure PositiveRootIntertwiner (D : OrientedDigraph n) (x y : Fin n)
    (L : Matrix (Fin n) (Fin n) ℝ) : Prop where
  stochastic : L ∈ doublyStochastic ℝ (Fin n)
  root : L y x = 1
  forward : L * D.adjMat = D.adjMat * L
  backward : L * D.adjMatᵀ = D.adjMatᵀ * L

/-- Vertex transitivity supplies a transport by taking the inverse permutation matrix. -/
theorem positiveRootIntertwiner_of_automorphism (σ : Equiv.Perm (Fin n))
    (hσ : ∀ i j, D.adj (σ i) (σ j) = D.adj i j) (hx : σ x = y) :
    PositiveRootIntertwiner D x y (Equiv.Perm.permMatrix ℝ σ.symm) := by
  have hc (A : Matrix (Fin n) (Fin n) ℝ) (ha : ∀ i j, A (σ i) (σ j) = A i j) :
      Equiv.Perm.permMatrix ℝ σ.symm * A = A * Equiv.Perm.permMatrix ℝ σ.symm := by
    unfold Equiv.Perm.permMatrix
    rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    change A (σ.symm i) j = A i (σ j)
    simpa only [σ.apply_symm_apply] using (ha (σ.symm i) j).symm
  have ha (i j : Fin n) : D.adjMat (σ i) (σ j) = D.adjMat i j := by
    simp [OrientedDigraph.adjMat, hσ]
  refine ⟨permMatrix_mem_doublyStochastic, ?_, hc _ ha, hc _ (fun i j => ha j i)⟩
  simp [Equiv.Perm.permMatrix, ← hx]

/-- The one-sided forward inequality suffices, by conservation of total mass. -/
theorem positiveRootIntertwiner_of_le (hs : L ∈ doublyStochastic ℝ (Fin n))
    (hr : L y x = 1) (hf : ∀ i j, (L * D.adjMat) i j ≤ (D.adjMat * L) i j)
    (hb : L * D.adjMatᵀ = D.adjMatᵀ * L) : PositiveRootIntertwiner D x y L := by
  refine ⟨hs, hr, ?_, hb⟩
  have ht : ∑ i, ∑ j, (L * D.adjMat) i j = ∑ i, ∑ j, (D.adjMat * L) i j := by
    simp only [Matrix.mul_apply]
    calc
      _ = ∑ j, ∑ i, D.adjMat i j := by
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        simp [← sum_mul, sum_col_of_mem_doublyStochastic hs]
      _ = ∑ i, ∑ j, D.adjMat i j := sum_comm (f := fun j i => D.adjMat i j)
      _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm (s := univ) (t := univ) (f := fun j k => D.adjMat i k * L k j)]
        simp [← mul_sum, sum_row_of_mem_doublyStochastic hs]
  ext i j
  exact (sum_eq_sum_iff_of_le (fun j _ => hf i j)).mp
    ((sum_eq_sum_iff_of_le fun i _ => sum_le_sum fun j _ => hf i j).mp ht i (mem_univ _))
    j (mem_univ _)

private def rtMatch (L : Matrix (Fin n) (Fin n) ℝ) (f g : Fin n → ℝ) : Prop :=
  ∀ i j, 0 < L i j → f i = g j

private lemma rt_mul_of_match (hs : L ∈ doublyStochastic ℝ (Fin n))
    {f g : Fin n → ℝ} (h : rtMatch L f g) : L *ᵥ g = f := by
  funext i
  rw [mulVec_apply_eq_sum]
  calc
    _ = ∑ j, L i j * f i := sum_congr rfl fun j _ => by
      rcases (nonneg_of_mem_doublyStochastic hs (i := i) (j := j)).eq_or_lt with hz | hp
      · rw [← hz, zero_mul, zero_mul]
      · rw [h i j hp]
    _ = _ := by rw [← sum_mul, sum_row_of_mem_doublyStochastic hs, one_mul]

private lemma rt_match_of_mul (hs : L ∈ doublyStochastic ℝ (Fin n))
    {f g : Fin n → ℝ} (hf : L *ᵥ g = f) (hg : Lᵀ *ᵥ f = g) : rtMatch L f g := by
  have hzero : ∑ i, ∑ j, L i j * (f i - g j)^2 = 0 := by
    calc
      _ = ∑ i, ∑ j, (f i * (L i j * f i - L i j * g j) +
            g j * (L i j * g j - L i j * f i)) := by
              exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun i j => g j * (L i j * g j - L i j * f i))]
        have hf' (i : Fin n) : ∑ j, L i j * g j = f i := congrFun hf i
        have hg' (j : Fin n) : ∑ i, L i j * f i = g j := congrFun hg j
        simp [← mul_sum, sum_sub_distrib, ← sum_mul, hf', hg',
          sum_col_of_mem_doublyStochastic hs, sum_row_of_mem_doublyStochastic hs]
  have hnn (i j : Fin n) := mul_nonneg (nonneg_of_mem_doublyStochastic hs (i := i) (j := j))
    (sq_nonneg (f i - g j))
  intro i j hp
  have he := (sum_eq_zero_iff_of_nonneg (fun j _ => hnn i j)).mp
    ((sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg fun j _ => hnn i j)).mp hzero i
      (mem_univ _)) j (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left hp.ne'))

private lemma rt_match_adj (hs : L ∈ doublyStochastic ℝ (Fin n))
    {A : Matrix (Fin n) (Fin n) ℝ} (hf : L * A = A * L) (hb : L * Aᵀ = Aᵀ * L)
    {f g : Fin n → ℝ} (h : rtMatch L f g) : rtMatch L (A *ᵥ f) (A *ᵥ g) := by
  have hT : Lᵀ * A = A * Lᵀ := by simpa using congrArg Matrix.transpose hb.symm
  have h' : rtMatch Lᵀ g f := fun i j hpos => (h j i hpos).symm
  apply rt_match_of_mul hs
  · rw [mulVec_mulVec, hf, ← mulVec_mulVec, rt_mul_of_match hs h]
  · rw [mulVec_mulVec, hT, ← mulVec_mulVec,
      rt_mul_of_match (transpose_mem_doublyStochastic_iff.mpr hs) h']

private def rtSets (L : Matrix (Fin n) (Fin n) ℝ) (B C : Finset (Fin n)) : Prop :=
  ∀ i j, 0 < L i j → (i ∈ B ↔ j ∈ C)

private noncomputable def rtInd (B : Finset (Fin n)) (i : Fin n) : ℝ :=
  if i ∈ B then 1 else 0

private lemma rt_match_ind {B C : Finset (Fin n)} (hm : rtSets L B C) :
    rtMatch L (rtInd B) (rtInd C) := by
  intro i j hp
  simp [rtInd, hm i j hp]

private lemma rt_match_card (hs : L ∈ doublyStochastic ℝ (Fin n))
    {B C : Finset (Fin n)} (hm : rtSets L B C) : B.card = C.card := by
  have h : ∑ i, rtInd B i = ∑ j, rtInd C j := by
    rw [← rt_mul_of_match hs (rt_match_ind hm), sum_mulVec_of_mem_doublyStochastic hs]
  simp only [rtInd, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

private lemma rt_match_root (h : PositiveRootIntertwiner D x y L) :
    rtSets L {y} {x} := by
  have hu (a : Fin n → ℝ) (k : Fin n) (hn : ∀ i, 0 ≤ a i)
      (ha : ∑ i, a i = 1) (hk : a k = 1) (i : Fin n) (hi : 0 < a i) : i = k := by
    by_contra hne
    have hle := single_le_sum (f := a) (fun j _ => hn j)
      (mem_erase.mpr ⟨hne, mem_univ i⟩)
    have := sum_erase_add _ a (mem_univ k)
    linarith
  intro i j hp
  simp only [mem_singleton]
  constructor
  · intro he
    subst i
    exact hu (L y) x (fun _ => nonneg_of_mem_doublyStochastic h.stochastic)
      (sum_row_of_mem_doublyStochastic h.stochastic _) h.root j hp
  · intro he
    subst j
    exact hu (fun k => L k x) y (fun _ => nonneg_of_mem_doublyStochastic h.stochastic)
      (sum_col_of_mem_doublyStochastic h.stochastic _) h.root i hp

private lemma rt_adj_out (D : OrientedDigraph n) (S : Finset (Fin n)) (i : Fin n) :
    (D.adjMat *ᵥ rtInd S) i = ((S.filter fun j => D.adj i j = true).card : ℝ) := by
  rw [mulVec_apply_eq_sum]
  simp only [rtInd, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  change ∑ j ∈ S, (if D.adj i j then (1 : ℝ) else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private lemma rt_adj_in (D : OrientedDigraph n) (S : Finset (Fin n)) (i : Fin n) :
    (D.adjMatᵀ *ᵥ rtInd S) i = ((S.filter fun j => D.adj j i = true).card : ℝ) := by
  rw [mulVec_apply_eq_sum]
  simp only [rtInd, mul_ite, mul_one, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  change ∑ j ∈ S, (if D.adj j i then (1 : ℝ) else 0) = _
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]

private noncomputable def rtBlock (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun j => ∀ f g, rtMatch L f g → f i = g j

private noncomputable def rtSide (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    Finset (Fin n) := by
  classical
  exact univ.filter fun j => ∀ f g, rtMatch L f g → f i = f j

private lemma rt_block_iff {i j : Fin n} :
    j ∈ rtBlock L i ↔ ∀ f g, rtMatch L f g → f i = g j := by
  classical
  simp [rtBlock]

private lemma rt_side_iff {i j : Fin n} :
    j ∈ rtSide L i ↔ ∀ f g, rtMatch L f g → f i = f j := by
  classical
  simp [rtSide]

private lemma rt_side_self (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    i ∈ rtSide L i := rt_side_iff.mpr fun _ _ _ => rfl

private lemma rt_side_match (L : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rtSets L (rtSide L i) (rtBlock L i) := by
  intro j k hp
  rw [rt_side_iff, rt_block_iff]
  exact ⟨fun h f g hm => (h f g hm).trans (hm j k hp),
    fun h f g hm => (h f g hm).trans (hm j k hp).symm⟩

private lemma rt_block_card (hs : L ∈ doublyStochastic ℝ (Fin n)) (i : Fin n) :
    0 < (rtBlock L i).card := by
  rw [← rt_match_card hs (rt_side_match L i)]
  exact card_pos.mpr ⟨i, rt_side_self L i⟩

private lemma rt_count_out (h : PositiveRootIntertwiner D x y L)
    {B C : Finset (Fin n)} (hm : rtSets L B C) {i u : Fin n} (hu : u ∈ rtBlock L i) :
    (B.filter fun j => D.adj i j = true).card = (C.filter fun v => D.adj u v = true).card := by
  have hh := (rt_block_iff.mp hu) _ _
    (rt_match_adj h.stochastic h.forward h.backward (rt_match_ind hm))
  simpa only [rt_adj_out, Nat.cast_inj] using hh

private lemma rt_count_in (h : PositiveRootIntertwiner D x y L)
    {B C : Finset (Fin n)} (hm : rtSets L B C) {i u : Fin n} (hu : u ∈ rtBlock L i) :
    (B.filter fun j => D.adj j i = true).card = (C.filter fun v => D.adj v u = true).card := by
  have hh := (rt_block_iff.mp hu) _ _
    (rt_match_adj h.stochastic h.backward h.forward
      (rt_match_ind hm))
  simpa only [rt_adj_in, Nat.cast_inj] using hh

/-- Integer layer heights, with a common denominator divisible by every class size. -/
private noncomputable def rtHeight (L : Matrix (Fin n) (Fin n) ℝ)
    (S : Finset (Fin n)) (i : Fin n) : ℕ :=
  (S ∩ rtBlock L i).card * (n.factorial / (rtBlock L i).card)

private lemma rt_scale (hs : L ∈ doublyStochastic ℝ (Fin n)) (i : Fin n) :
    (rtBlock L i).card * (n.factorial / (rtBlock L i).card) = n.factorial :=
  Nat.mul_div_cancel' (Nat.dvd_factorial (rt_block_card hs i)
    (by simpa using card_le_univ (rtBlock L i)))

private lemma rt_height_le (hs : L ∈ doublyStochastic ℝ (Fin n))
    (S : Finset (Fin n)) (i : Fin n) : rtHeight L S i ≤ n.factorial :=
  (Nat.mul_le_mul_right _ (card_le_card (inter_subset_right (s₁ := S)
    (s₂ := rtBlock L i)))).trans (rt_scale hs i).le

private lemma rt_height_sum (hs : L ∈ doublyStochastic ℝ (Fin n))
    (S : Finset (Fin n)) : ∑ i, rtHeight L S i = S.card * n.factorial := by
  classical
  have hcol (u : Fin n) : ∑ i, (if u ∈ rtBlock L i then
      n.factorial / (rtBlock L i).card else 0) = n.factorial := by
    obtain ⟨k, hk⟩ : ∃ k, 0 < L k u := by
      by_contra! h
      have hzero := sum_nonpos (s := univ) fun i _ => h i
      rw [sum_col_of_mem_doublyStochastic hs] at hzero
      exact (zero_lt_one' ℝ).not_ge hzero
    have he (i : Fin n) : u ∈ rtBlock L i ↔ i ∈ rtSide L k := by
      rw [rt_block_iff, rt_side_iff]
      exact ⟨fun h f g hm => (hm k u hk).trans (h f g hm).symm,
        fun h f g hm => (h f g hm).symm.trans (hm k u hk)⟩
    have heq (i : Fin n) (hi : i ∈ rtSide L k) : rtBlock L i = rtBlock L k := by
      ext j
      rw [rt_block_iff, rt_block_iff]
      exact ⟨fun h f g hm => (rt_side_iff.mp hi f g hm).trans (h f g hm),
        fun h f g hm => (rt_side_iff.mp hi f g hm).symm.trans (h f g hm)⟩
    simp_rw [he]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_congr rfl (fun i hi => congrArg (fun T : Finset (Fin n) => n.factorial / T.card)
      (heq i hi)), sum_const, smul_eq_mul, rt_match_card hs (rt_side_match L k)]
    exact rt_scale hs k
  calc
    _ = ∑ i, ∑ u ∈ S, if u ∈ rtBlock L i then n.factorial / (rtBlock L i).card else 0 :=
      sum_congr rfl fun i _ => by
        rw [← sum_filter, filter_mem_eq_inter, sum_const, smul_eq_mul]; rfl
    _ = _ := by rw [sum_comm]; simp [hcol]

private def rtClosure (D : OrientedDigraph n) (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ S.biUnion D.outNbrs

private lemma rt_edge_count (D : OrientedDigraph n) (S T : Finset (Fin n)) :
    ∑ u ∈ S, (T.filter fun v => D.adj u v = true).card =
      ∑ v ∈ T, (S.filter fun u => D.adj u v = true).card := by
  simp only [card_filter]
  exact sum_comm

private lemma rt_height_arc (h : PositiveRootIntertwiner D x y L) (S : Finset (Fin n))
    {i j : Fin n} (hij : D.adj i j = true) : rtHeight L S i ≤ rtHeight L (rtClosure D S) j := by
  let a := ((rtSide L j).filter fun t => D.adj i t = true).card
  let b := ((rtSide L i).filter fun t => D.adj t j = true).card
  have ha : 0 < a := card_pos.mpr ⟨j, mem_filter.mpr ⟨rt_side_self L j, hij⟩⟩
  have hout (U : Finset (Fin n)) (hu : U ⊆ rtBlock L i) :
      U.card * a = ∑ u ∈ U, ((rtBlock L j).filter fun v => D.adj u v = true).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun u hmem => rt_count_out h (rt_side_match L j) (hu hmem)
  have hin (V : Finset (Fin n)) (hv : V ⊆ rtBlock L j) :
      V.card * b = ∑ v ∈ V, ((rtBlock L i).filter fun u => D.adj u v = true).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun v hmem => rt_count_in h (rt_side_match L i) (hv hmem)
  have hbal : (rtBlock L i).card * a = (rtBlock L j).card * b := by
    rw [hout _ (Subset.refl _), hin _ (Subset.refl _), rt_edge_count D]
  let U := S ∩ rtBlock L i
  let V := rtClosure D S ∩ rtBlock L j
  have hsub : U.card * a ≤ V.card * b := by
    rw [hout _ inter_subset_right, hin _ inter_subset_right]
    calc
      _ = ∑ u ∈ U, (V.filter fun v => D.adj u v = true).card := by
        refine sum_congr rfl fun u hu => congrArg Finset.card ?_
        ext v
        simp only [V, mem_filter, mem_inter]
        exact ⟨fun hv => ⟨⟨mem_union_right _ (mem_biUnion.mpr
          ⟨u, (mem_inter.mp hu).1, mem_filter.mpr ⟨mem_univ _, hv.2⟩⟩), hv.1⟩, hv.2⟩,
          fun hv => ⟨hv.1.2, hv.2⟩⟩
      _ ≤ _ := by
        rw [rt_edge_count D]
        exact sum_le_sum fun v _ => card_le_card (filter_subset_filter _ inter_subset_right)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.mul_pos (rt_block_card h.stochastic i) ha)
  calc
    _ = U.card * a * ((rtBlock L i).card * (n.factorial / (rtBlock L i).card)) := by
      unfold rtHeight U
      ac_rfl
    _ ≤ V.card * b * ((rtBlock L j).card * (n.factorial / (rtBlock L j).card)) := by
      rw [rt_scale h.stochastic, rt_scale h.stochastic]
      exact Nat.mul_le_mul_right _ hsub
    _ = _ := by rw [hbal]; unfold rtHeight V; ac_rfl

private noncomputable def rtLevel (L : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (k : ℕ) : Finset (Fin n) := univ.filter fun i => k < rtHeight L S i

private lemma rt_level_sum (hs : L ∈ doublyStochastic ℝ (Fin n)) (S : Finset (Fin n)) :
    ∑ k ∈ range n.factorial, (rtLevel L S k).card = S.card * n.factorial := by
  simp only [rtLevel, card_filter]
  rw [sum_comm, ← rt_height_sum hs S]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_filter]
  have he : (range n.factorial).filter (fun k => k < rtHeight L S i) =
      range (rtHeight L S i) := by
    ext k
    simp only [mem_filter, mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le (rt_height_le hs S i), h⟩⟩
  rw [he, card_range]

private lemma rt_level_closure (h : PositiveRootIntertwiner D x y L)
    (S : Finset (Fin n)) (k : ℕ) :
    rtClosure D (rtLevel L S k) ⊆ rtLevel L (rtClosure D S) k := by
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rcases mem_union.mp hj with hj | hj
  · apply ((mem_filter.mp hj).2).trans_le
    unfold rtHeight
    exact Nat.mul_le_mul_right _ (card_le_card (inter_subset_inter subset_union_left
      (Subset.refl _)))
  · obtain ⟨i, hi, hij⟩ := mem_biUnion.mp hj
    exact ((mem_filter.mp hi).2).trans_le (rt_height_arc h S (mem_filter.mp hij).2)

private def rtMoser (D : OrientedDigraph n) (x : Fin n) (S : Finset (Fin n)) : Prop :=
  x ∈ S ∧ Disjoint S (D.inNbrs x)

private lemma rt_level_moser (h : PositiveRootIntertwiner D x y L) {S : Finset (Fin n)}
    (hs : rtMoser D x S) {k : ℕ} (hk : k ∈ range n.factorial) :
    rtMoser D y (rtLevel L S k) := by
  constructor
  · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hsub : rtBlock L y ⊆ S := by
      intro j hj
      have he := rt_block_iff.mp hj _ _ (rt_match_ind (rt_match_root h))
      have : j = x := by simpa [rtInd] using he.symm
      exact this.symm ▸ hs.1
    rw [rtHeight, inter_eq_right.mpr hsub, rt_scale h.stochastic]
    exact mem_range.mp hk
  · refine disjoint_left.mpr fun i hi hiy => ?_
    have hp := (mem_filter.mp hi).2
    have hne : (S ∩ rtBlock L i).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      simp [rtHeight, hempty] at hp
    obtain ⟨u, hu⟩ := hne
    have he := rt_count_out h (rt_match_root h) (mem_inter.mp hu).2
    have hui : D.adj u x = true := by
      have hp' : 0 < (({x} : Finset (Fin n)).filter fun j => D.adj u j = true).card := by
        rw [← he]
        exact card_pos.mpr ⟨y, mem_filter.mpr ⟨mem_singleton_self _, (mem_filter.mp hiy).2⟩⟩
      obtain ⟨j, hj⟩ := card_pos.mp hp'
      obtain ⟨hj, ha⟩ := mem_filter.mp hj
      exact (mem_singleton.mp hj) ▸ ha
    exact disjoint_left.mp hs.2 (mem_inter.mp hu).1 (mem_filter.mpr ⟨mem_univ _, hui⟩)

private def rtBdry (D : OrientedDigraph n) (S : Finset (Fin n)) : ℕ :=
  (rtClosure D S \ S).card

private lemma rt_bdry_count (D : OrientedDigraph n) (S : Finset (Fin n)) :
    rtBdry D S + S.card = (rtClosure D S).card := card_sdiff_add_card_eq_card subset_union_left

private def rtPrice (D : OrientedDigraph n) (S : Finset (Fin n)) : ℕ :=
  (n + 1) * rtBdry D S + S.card

private lemma rt_transfer (h : PositiveRootIntertwiner D x y L)
    {S : Finset (Fin n)} (hs : rtMoser D x S) :
    ∃ T, rtMoser D y T ∧ rtPrice D T ≤ rtPrice D S := by
  have hb : ∑ k ∈ range n.factorial, rtBdry D (rtLevel L S k) ≤ rtBdry D S * n.factorial := by
    suffices (∑ k ∈ range n.factorial, rtBdry D (rtLevel L S k)) + S.card * n.factorial ≤
        rtBdry D S * n.factorial + S.card * n.factorial from Nat.le_of_add_le_add_right this
    conv_rhs => rw [← add_mul, rt_bdry_count]
    rw [← rt_level_sum h.stochastic S, ← sum_add_distrib, ← rt_level_sum h.stochastic (rtClosure D S)]
    exact sum_le_sum fun k _ => (rt_bdry_count D _).le.trans (card_le_card (rt_level_closure h S k))
  by_contra! hall
  have hl : ∑ _k ∈ range n.factorial, rtPrice D S <
      ∑ k ∈ range n.factorial, rtPrice D (rtLevel L S k) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (Nat.factorial_pos n).ne')
      fun k hk => hall _ (rt_level_moser h hs hk)
  rw [sum_const, card_range, smul_eq_mul, mul_comm] at hl
  unfold rtPrice at hl
  rw [sum_add_distrib, ← mul_sum, rt_level_sum h.stochastic, add_mul, mul_assoc] at hl
  exact hl.not_ge (Nat.add_le_add_right (Nat.mul_le_mul_left _ hb) _)

theorem positiveRootIntertwiner_transpose (h : PositiveRootIntertwiner D x y L) :
    PositiveRootIntertwiner D y x Lᵀ := by
  refine ⟨transpose_mem_doublyStochastic_iff.mpr h.stochastic, h.root, ?_, ?_⟩
  · simpa using congrArg Matrix.transpose h.backward.symm
  · simpa using congrArg Matrix.transpose h.forward.symm

private lemma rt_price_le (D : OrientedDigraph n) {S T : Finset (Fin n)}
    (h : rtPrice D S ≤ rtPrice D T) :
    rtBdry D S ≤ rtBdry D T ∧ (rtBdry D S = rtBdry D T → S.card ≤ T.card) := by
  unfold rtPrice at h
  constructor
  · by_contra! hlt
    have hb := Nat.mul_le_mul_left (n+1) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hb
    have ht : T.card ≤ n := by simpa using card_le_univ T
    omega
  · intro he
    rw [he] at h
    omega

private lemma rt_optimal (D : OrientedDigraph n) (r : Fin n)
    (h : ∀ y, ∃ L, PositiveRootIntertwiner D r y L) :
    ∃ K : Fin n → Finset (Fin n), (∀ i, rtMoser D i (K i)) ∧
      ∀ i j S, rtMoser D j S → rtPrice D (K i) ≤ rtPrice D S := by
  classical
  let C := univ.filter (rtMoser D r)
  have hn : C.Nonempty := ⟨{r}, mem_filter.mpr ⟨mem_univ _, mem_singleton_self r,
    disjoint_singleton_left.mpr fun hm => by
      have := (mem_filter.mp hm).2
      rw [D.irrefl] at this; cases this⟩⟩
  obtain ⟨R, hR, hmin⟩ := exists_min_image C (rtPrice D) hn
  have hex (i : Fin n) : ∃ T, rtMoser D i T ∧ rtPrice D T ≤ rtPrice D R := by
    obtain ⟨L, hi⟩ := h i
    exact rt_transfer hi (mem_filter.mp hR).2
  choose K hk hc using hex
  refine ⟨K, hk, fun i j S hj => ?_⟩
  obtain ⟨L, hL⟩ := h j
  obtain ⟨T, ht, hle⟩ := rt_transfer (positiveRootIntertwiner_transpose hL) hj
  exact (hc i).trans ((hmin T (mem_filter.mpr ⟨mem_univ _, ht⟩)).trans hle)

private lemma rt_submod (D : OrientedDigraph n) (X Y : Finset (Fin n)) :
    rtBdry D (X ∪ Y) + rtBdry D (X ∩ Y) ≤ rtBdry D X + rtBdry D Y := by
  have hU : rtClosure D (X ∪ Y) = rtClosure D X ∪ rtClosure D Y := by
    simp only [rtClosure, union_biUnion]
    ac_rfl
  have hI : rtClosure D (X ∩ Y) ⊆ rtClosure D X ∩ rtClosure D Y := by
    intro w hw
    simp only [rtClosure, mem_union, mem_biUnion, mem_inter] at hw ⊢
    rcases hw with ⟨hx, hy⟩ | ⟨u, ⟨hx, hy⟩, huw⟩
    · exact ⟨Or.inl hx, Or.inl hy⟩
    · exact ⟨Or.inr ⟨u, hx, huw⟩, Or.inr ⟨u, hy, huw⟩⟩
  have h1 := rt_bdry_count D (X ∪ Y)
  rw [hU] at h1
  have h2 := card_le_card hI
  have h3 := card_union_add_card_inter (rtClosure D X) (rtClosure D Y)
  have h4 := card_union_add_card_inter X Y
  have h5 := rt_bdry_count D (X ∩ Y)
  have h6 := rt_bdry_count D X
  have h7 := rt_bdry_count D Y
  omega

private lemma rt_charge (K : Fin n → Finset (Fin n)) (hk : ∀ i, rtMoser D i (K i))
    (hc : ∀ i j S, rtMoser D j S → rtPrice D (K i) ≤ rtPrice D S)
    (i : Fin n) :
    (univ.filter fun j => D.adj j i = true ∧ i ∈ K j).card + D.outDeg i ≤
      rtBdry D (K i) + (univ.filter fun j => D.adj i j = true ∧ j ∈ K i).card := by
  let I := univ.filter fun j => D.adj j i = true ∧ i ∈ K j
  let O := D.outNbrs i \ K i
  have hI : I ⊆ rtClosure D (K i) \ K i := by
    intro j hj
    obtain ⟨ha, hm⟩ := (mem_filter.mp hj).2
    have hjn : j ∉ K i :=
      fun hj' => disjoint_left.mp (hk i).2 hj' (mem_filter.mpr ⟨mem_univ _, ha⟩)
    refine mem_sdiff.mpr ⟨?_, hjn⟩
    by_contra hnot
    have hU : rtMoser D j (K i ∪ K j) :=
      ⟨mem_union_right _ (hk j).1, disjoint_union_left.mpr
        ⟨disjoint_left.mpr fun z hz hzz => hnot (mem_union_right _
          (mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hzz).2⟩⟩)),
          (hk j).2⟩⟩
    have hX : rtMoser D i (K i ∩ K j) :=
      ⟨mem_inter.mpr ⟨(hk i).1, hm⟩, (hk i).2.mono_left inter_subset_left⟩
    have hu := (rt_price_le D (hc j j _ hU)).1
    obtain ⟨hx, hx'⟩ := rt_price_le D (hc i i _ hX)
    have hsub := rt_submod D (K i) (K j)
    have hcard := hx' (by omega)
    have hjc := rt_price_le D (hc j i _ (hk i))
    have hic := rt_price_le D (hc i j _ (hk j))
    have hle : (K j).card ≤ (K i).card := hjc.2 (le_antisymm hjc.1 hic.1)
    have he := eq_of_subset_of_card_le inter_subset_right (hle.trans hcard)
    exact hjn (mem_inter.mp (he.symm ▸ (hk j).1)).1
  have hO : O ⊆ rtClosure D (K i) \ K i := by
    intro j hj
    obtain ⟨ha, hm⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨mem_union_right _ (mem_biUnion.mpr ⟨i, (hk i).1, ha⟩), hm⟩
  have hdis : Disjoint I O := by
    refine disjoint_left.mpr fun j hj ho => ?_
    have ha := (mem_filter.mp (mem_sdiff.mp ho).1).2
    rw [D.antisymm j i (mem_filter.mp hj).2.1] at ha
    cases ha
  have hb := card_le_card (union_subset hI hO)
  rw [card_union_of_disjoint hdis] at hb
  have he : (univ.filter fun j => D.adj i j = true ∧ j ∈ K i) = D.outNbrs i ∩ K i := by
    ext j
    simp [OrientedDigraph.outNbrs]
  rw [he]
  change I.card + (D.outNbrs i).card ≤ (rtClosure D (K i) \ K i).card + _
  have hc' : O.card + (D.outNbrs i ∩ K i).card = (D.outNbrs i).card :=
    card_sdiff_add_card_inter _ _
  omega

/-- A single root reaching all vertices forces both degree sequences to be constant. -/
theorem positiveRootIntertwiners_doublyRegular (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L) : D.DoublyRegular (D.outDeg r) := by
  have hp (i : Fin n) : D.outDeg i = D.outDeg r ∧ D.inDeg i = D.inDeg r := by
    obtain ⟨L, hi⟩ := h i
    have hm : rtSets L univ univ := fun _ _ _ => iff_of_true (mem_univ _) (mem_univ _)
    have hr : r ∈ rtBlock L i :=
      rt_block_iff.mpr fun _ _ hh => hh i r (by rw [hi.root]; exact zero_lt_one)
    exact ⟨rt_count_out hi hm hr, rt_count_in hi hm hr⟩
  have he : ∑ i, D.outDeg i = ∑ i, D.inDeg i := rt_edge_count D univ univ
  rw [sum_congr rfl fun i _ => (hp i).1, sum_congr rfl fun i _ => (hp i).2,
    sum_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at he
  exact ⟨fun i => (hp i).1, fun i => (hp i).2.trans
    (Nat.eq_of_mul_eq_mul_left (Fin.pos r) he).symm⟩

/-- Every rooted Moser cut has boundary at least the common degree. -/
theorem positiveRootIntertwiners_boundary (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L)
    (v : Fin n) (S : Finset (Fin n)) (hv : v ∈ S) (hd : Disjoint S (D.inNbrs v)) :
    D.outDeg r ≤ ((S ∪ S.biUnion D.outNbrs) \ S).card := by
  obtain ⟨K, hk, hc⟩ := rt_optimal D r h
  have hdg := (positiveRootIntertwiners_doublyRegular r h).1
  let I := fun i => (univ.filter fun j => D.adj j i = true ∧ i ∈ K j).card
  let O := fun i => (univ.filter fun j => D.adj i j = true ∧ j ∈ K i).card
  have he : ∑ i, I i = ∑ i, O i := by
    simp only [I, O, card_filter]
    exact sum_comm
  have hh (i : Fin n) : I i + D.outDeg r ≤ rtBdry D S + O i := by
    rw [← hdg i]
    exact (rt_charge K hk hc i).trans
      (Nat.add_le_add_right (rt_price_le D (hc i v S ⟨hv, hd⟩)).1 _)
  have hs := sum_le_sum (s := univ) fun i _ => hh i
  rw [sum_add_distrib, sum_add_distrib, he, add_comm (∑ i, O i), sum_const, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hs
  exact Nat.le_of_mul_le_mul_left (Nat.le_of_add_le_add_right hs) (Fin.pos r)

/-- Forward metric ball built by iterating the closed out-neighborhood. -/
def intertwinerBall (D : OrientedDigraph n) (r : Fin n) : ℕ → Finset (Fin n)
  | 0 => {r}
  | k + 1 => intertwinerBall D r k ∪ (intertwinerBall D r k).biUnion D.outNbrs

private lemma rt_ball_match (h : PositiveRootIntertwiner D x y L) (k : ℕ) :
    rtSets L (intertwinerBall D y k) (intertwinerBall D x k) := by
  induction k with
  | zero => exact rt_match_root h
  | succ k ih =>
    intro i j hp
    have hj : j ∈ rtBlock L i := rt_block_iff.mpr fun _ _ hm => hm i j hp
    have hcard := rt_count_in h ih hj
    have hiff := (congrArg (fun m : ℕ => 0 < m) hcard).to_iff
    simp only [card_pos, Finset.Nonempty, mem_filter] at hiff
    simp only [intertwinerBall, mem_union, mem_biUnion, OrientedDigraph.outNbrs, mem_filter,
      mem_univ, true_and]
    exact or_congr (ih i j hp) hiff

/-- The intertwiner matches both balls and shells on its entire positive support. -/
theorem positiveRootIntertwiner_ball_shell (h : PositiveRootIntertwiner D x y L) (k : ℕ) :
    let B := intertwinerBall D
    (∀ i j, 0 < L i j → (i ∈ B y k ↔ j ∈ B x k) ∧
      (i ∈ B y (k+1) \ B y k ↔ j ∈ B x (k+1) \ B x k)) ∧
    (B y k).card = (B x k).card ∧ (B y (k+1) \ B y k).card = (B x (k+1) \ B x k).card := by
  have hm := rt_ball_match h k
  have hs : rtSets L (intertwinerBall D y (k+1) \ intertwinerBall D y k)
      (intertwinerBall D x (k+1) \ intertwinerBall D x k) := by
    intro i j hp
    rw [mem_sdiff, mem_sdiff, hm i j hp, rt_ball_match h (k+1) i j hp]
  exact ⟨fun i j hp => ⟨hm i j hp, hs i j hp⟩, rt_match_card h.stochastic hm,
    rt_match_card h.stochastic hs⟩

private lemma rt_append {i j u : Fin n} {k : ℕ} (hw : D.hasWalk k i j)
    (ha : D.adj j u = true) : D.hasWalk (k+1) i u := by
  induction k generalizing i with
  | zero => change i = j at hw; subst i; exact ⟨u, ha, rfl⟩
  | succ k ih =>
    obtain ⟨z, hz, hw⟩ := hw
    exact ⟨z, hz, ih hw⟩

private lemma rt_ball_walk (D : OrientedDigraph n) (v : Fin n) (k : ℕ) :
    v ∈ intertwinerBall D v k ∧ ∀ i ∈ intertwinerBall D v k, ∃ t ≤ k, D.hasWalk t v i := by
  induction k with
  | zero =>
    simp only [intertwinerBall, mem_singleton]
    exact ⟨trivial, fun i hi => ⟨0, le_rfl, hi.symm⟩⟩
  | succ k ih =>
    rw [intertwinerBall]
    refine ⟨mem_union_left _ ih.1, fun i hi => ?_⟩
    rcases mem_union.mp hi with hi | hi
    · obtain ⟨t, ht, hw⟩ := ih.2 i hi
      exact ⟨t, Nat.le_succ_of_le ht, hw⟩
    · obtain ⟨j, hj, ha⟩ := mem_biUnion.mp hi
      obtain ⟨t, ht, hw⟩ := ih.2 j hj
      exact ⟨t+1, Nat.succ_le_succ ht, rt_append hw (mem_filter.mp ha).2⟩

/-- Shell growth up to the cutoff, at every root. -/
theorem positiveRootIntertwiners_shell_growth {q : ℕ} (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L) (hf : ¬ D.hasDirectedCycleLe q)
    (v : Fin n) {k : ℕ} (hk : k < q) :
    D.outDeg r ≤ (intertwinerBall D v (k+1) \ intertwinerBall D v k).card := by
  obtain ⟨hv, hw⟩ := rt_ball_walk D v k
  refine positiveRootIntertwiners_boundary r h v _ hv (disjoint_left.mpr fun j hj ha => ?_)
  obtain ⟨t, ht, hw⟩ := hw j hj
  exact hf ⟨t+1, Nat.succ_pos _, Nat.succ_le_of_lt (ht.trans_lt hk), v,
    rt_append hw (mem_filter.mp ha).2⟩

theorem positiveRootIntertwiners_order {q : ℕ} (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L) (hf : ¬ D.hasDirectedCycleLe q) :
    q * D.outDeg r + 1 ≤ n := by
  have hb (k : ℕ) (hk : k ≤ q) : k * D.outDeg r + 1 ≤ (intertwinerBall D r k).card := by
    induction k with
    | zero => simp [intertwinerBall]
    | succ k ih =>
      have hs := positiveRootIntertwiners_shell_growth r h hf r hk
      have hsub : intertwinerBall D r k ⊆ intertwinerBall D r (k+1) := subset_union_left
      have he := card_sdiff_add_card_eq_card hsub
      have hi := ih (Nat.le_of_succ_le hk)
      rw [Nat.succ_mul]
      omega
  exact (hb q le_rfl).trans (by simpa using card_le_univ (intertwinerBall D r q))

/-- The uniform row law certifies the sharp order bound at the weighted level. -/
theorem positiveRootIntertwiners_uniform_dual {q : ℕ} (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L) (hf : ¬ D.hasDirectedCycleLe q) :
    let p : Fin n → ℝ := fun _ => 1 / n
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      ∀ j, p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i ≤ 1 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos r
  have ho : (q : ℝ) * D.outDeg r + 1 ≤ n := by
    exact_mod_cast positiveRootIntertwiners_order r h hf
  refine ⟨fun _ => by dsimp; positivity, ?_, fun j => ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · have hd : (D.inNbrs j).card = D.outDeg r :=
      (positiveRootIntertwiners_doublyRegular r h).2 j
    simp only [sum_const, nsmul_eq_mul, hd, ← mul_div_assoc, ← add_div]
    exact (div_le_iff₀ hn).mpr (by linarith)

/-- Transport from a single root suffices, even if the root was not chosen by
minimizing a cut. Its uniform dual law works for all nonnegative weights. -/
theorem positiveRootIntertwiners_weightedCH {q : ℕ} (r : Fin n)
    (h : ∀ i, ∃ L, PositiveRootIntertwiner D r i L) (hf : ¬ D.hasDirectedCycleLe q) :
    q * D.outDeg r + 1 ≤ n ∧ HasCHDualCert q D ∧ WeightedBinaryCH q D := by
  have hc : HasCHDualCert q D := ⟨fun _ => 1 / n, positiveRootIntertwiners_uniform_dual r h hf⟩
  exact ⟨positiveRootIntertwiners_order r h hf, hc,
    hasCHDualCert_implies_weightedBinaryCH hc⟩

end RootTransport

/-! ### Stochastic selectors and movable diagonals -/

section Selector

open Matrix

variable {ι κ : Type*} [Fintype ι] {P : Matrix ι ι ℝ} {ε ε' β : ℝ}

/-- A selector on the active cells. -/
structure DATGSelector (P : Matrix ι ι ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  rows : ∀ i, ∑ j, P i j = 1

lemma DATGSelector.mul {L : Matrix ι ι ℝ} (hl : DATGSelector L) (hp : DATGSelector P) :
    DATGSelector (L * P) := by
  constructor
  · intro i j
    exact sum_nonneg fun k _ => mul_nonneg (hl.nonneg i k) (hp.nonneg k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← Finset.mul_sum, hp.rows, mul_one, hl.rows]

lemma DATGSelector.bound (hp : DATGSelector P) {B : Matrix ι κ ℝ}
    (hb : ∀ i j, B i j ≤ β) (i : ι) (j : κ) : (P * B) i j ≤ β := by
  calc
    _ ≤ ∑ k, P i k * β := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hb k j) (hp.nonneg i k)
    _ = β := by rw [← Finset.sum_mul, hp.rows, one_mul]

variable [DecidableEq ι]

/-- A minimum principle proves positivity of the resolvent without a limiting argument. -/
private lemma selector_minimum (hp : DATGSelector P) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ ((1 - (1-s) • P) *ᵥ v) i) (i : ι) : 0 ≤ v i := by
  obtain ⟨r, _, hr⟩ := exists_min_image univ v (univ_nonempty_iff.mpr ⟨i⟩)
  have hmin : v r ≤ (P *ᵥ v) r := by
    calc
      _ = ∑ j, P r j * v r := by rw [← Finset.sum_mul, hp.rows, one_mul]
      _ ≤ _ := sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hr j (mem_univ _)) (hp.nonneg r j)
  specialize hv r
  rw [sub_mulVec, one_mulVec, smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv
  refine le_trans ?_ (hr i (mem_univ _))
  exact nonneg_of_mul_nonneg_right (by
    linarith only [hv, mul_le_mul_of_nonneg_left hmin (sub_nonneg.mpr hs1)] :
      0 ≤ s * v r) hs

private lemma selector_resolvent_unit (hp : DATGSelector P) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) : IsUnit (1 - (1-s) • P).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  funext i
  apply le_antisymm
  · exact sub_nonneg.mp (selector_minimum hp hs hs1 (v-u)
      (by rw [mulVec_sub, he, sub_self]; exact fun _ => le_rfl) i)
  · exact sub_nonneg.mp (selector_minimum hp hs hs1 (u-v)
      (by rw [mulVec_sub, he, sub_self]; exact fun _ => le_rfl) i)

noncomputable def selectorResolvent (s : ℝ) (P : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  s • (1 - (1-s) • P)⁻¹

theorem selectorResolvent_stochastic (hp : DATGSelector P) {s : ℝ}
    (hs : 0 < s) (hs1 : s ≤ 1) : DATGSelector (selectorResolvent s P) := by
  let C := 1 - (1-s) • P
  let L := selectorResolvent s P
  have hu : IsUnit C.det := selector_resolvent_unit hp hs hs1
  have hcl : C * L = s • (1 : Matrix ι ι ℝ) := by
    change C * (s • C⁻¹) = _
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ hu]
  have hlc : L * C = s • (1 : Matrix ι ι ℝ) := by
    change (s • C⁻¹) * C = _
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ hu]
  constructor
  · intro i j
    refine selector_minimum hp hs hs1 (fun k => L k j) (fun r => ?_) i
    change 0 ≤ (C * L) r j
    rw [hcl, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp [hs.le]
  · intro i
    have hrow (k : ι) : ∑ j, C k j = s := by
      simp only [C, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, sum_sub_distrib,
        ← Finset.mul_sum, hp.rows, Matrix.one_apply]
      simp
    have he := congrArg (fun A : Matrix ι ι ℝ => ∑ j, A i j) hlc
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply] at he
    rw [sum_comm] at he
    simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul] at he
    apply mul_right_cancel₀ hs.ne'
    simpa [L, ← Finset.mul_sum] using he

/-- `E` extends the active identity by zero columns. It can also mark individual targets. -/
def DiagonalAllocation (P : Matrix ι ι ℝ) (B E : Matrix ι κ ℝ) (ε β : ℝ) : Prop :=
  DATGSelector P ∧ 0 < ε ∧ ε ≤ 1 ∧ ∀ i j, (P * B + ε • (E - P * E)) i j ≤ β

theorem movableDiag_monotone {B E : Matrix ι κ ℝ}
    (h : DiagonalAllocation P B E ε β) (hp' : 0 < ε') (hle : ε' ≤ ε) :
    let L := selectorResolvent (ε' / ε) P
    DATGSelector L ∧ DiagonalAllocation (L * P) B E ε' β := by
  obtain ⟨hp, he, he1, hb⟩ := h
  let s := ε' / ε
  let L := selectorResolvent s P
  have hs : 0 < s := div_pos hp' he
  have hs1 : s ≤ 1 := (div_le_one he).mpr hle
  have hL : DATGSelector L := selectorResolvent_stochastic hp hs hs1
  have hid : L * (1 - (1-s) • P) = s • (1 : Matrix ι ι ℝ) := by
    unfold L selectorResolvent
    rw [Matrix.smul_mul, Matrix.nonsing_inv_mul _ (selector_resolvent_unit hp hs hs1)]
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul] at hid
  have hE : L * E - L * (P * E) = s • (E - L * (P * E)) := by
    have ht := congrArg (fun A : Matrix ι ι ℝ => A * E) hid
    simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_assoc] at ht
    ext i j
    have ha := congrArg (fun A : Matrix ι κ ℝ => A i j) ht
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at ha ⊢
    linarith only [ha]
  have hprod : L * (P * B + ε • (E - P * E)) =
      L * P * B + ε' • (E - L * P * E) := by
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, hE, smul_smul,
      show ε * s = ε' by dsimp [s]; field_simp, Matrix.mul_assoc, Matrix.mul_assoc L P E]
  refine ⟨hL, hL.mul hp, hp', hle.trans he1, fun i j => ?_⟩
  rw [← hprod]
  exact hL.bound hb i j

end Selector

/-! ### Fractional row packing and the exact average slack -/

section Packing

open Matrix

variable {n q : ℕ} {D : OrientedDigraph n} {T : Matrix (Fin n) (Fin n) ℝ}
  {π : Fin n → ℝ}

/-- The load at a target when rows are sampled according to `p`. -/
noncomputable def binaryColumnLoad (q : ℕ) (D : OrientedDigraph n) (p : Fin n → ℝ)
    (j : Fin n) : ℝ := p j + (q : ℝ) * ∑ i ∈ D.inNbrs j, p i

noncomputable def binaryRowScore (q : ℕ) (D : OrientedDigraph n) (w : Fin n → ℝ)
    (i : Fin n) : ℝ := w i + (q : ℝ) * ∑ j ∈ D.outNbrs i, w j

/-- One row of a fractional packing of mass `q`, with the root column excluded. -/
structure FractionalRootPacking (q : ℕ) (D : OrientedDigraph n) (x : Fin n)
    (u : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ u i
  mass : ∑ i, u i = q
  cap : ∀ z, ∑ y, u y * D.adjMat y z ≤ if x = z then 0 else 1

def FractionalRowPacking (q : ℕ) (D : OrientedDigraph n) (T : Matrix (Fin n) (Fin n) ℝ) :
    Prop := ∀ x, FractionalRootPacking q D x (T x)

structure PackingStationary (q : ℕ) (T : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ π i
  mass : ∑ i, π i = 1
  stationary : π ᵥ* T = (q : ℝ) • π

/-- At a maximum price only one packing row is needed. -/
theorem fractionalPacking_at_maximum (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    {x : Fin n} (hmax : ∀ i, w i ≤ w x) {u : Fin n → ℝ} (hu : FractionalRootPacking q D x u) :
    ∃ i, binaryRowScore q D w i ≤ ∑ j, w j := by
  have hprice : ∑ i, u i * (∑ j ∈ D.outNbrs i, w j) ≤ (∑ j, w j) - w x := by
    calc
      _ = ∑ j, (∑ i, u i * D.adjMat i j) * w j := by
        simp only [OrientedDigraph.outNbrs, sum_filter, Finset.mul_sum, Finset.sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by
          simp [OrientedDigraph.adjMat, mul_ite, ite_mul]
      _ ≤ ∑ j, ((if x = j then 0 else 1 : ℝ) * w j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hu.cap j) (hw j)
      _ = _ := by
        have he (j) : (if x = j then 0 else 1 : ℝ) * w j =
            w j - (if x = j then w j else 0) := by split <;> simp
        simp [he, sum_sub_distrib]
  obtain ⟨i, _, hi⟩ := exists_min_image univ (fun i => ∑ j ∈ D.outNbrs i, w j)
    (univ_nonempty_iff.mpr ⟨x⟩)
  have hl : (q : ℝ) * (∑ j ∈ D.outNbrs i, w j) ≤ (∑ j, w j) - w x := by
    rw [← hu.mass, Finset.sum_mul]
    exact le_trans (sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (hi k (mem_univ _)) (hu.nonneg k)) hprice
  refine ⟨i, ?_⟩
  unfold binaryRowScore
  linarith only [hl, hmax i]

private lemma packing_column_slack (hπ : PackingStationary q T π) (D : OrientedDigraph n)
    (z : Fin n) :
    ∑ x, π x * ((if x = z then 0 else 1) - (T * D.adjMat) x z) =
      1 - binaryColumnLoad q D π z := by
  have ha : ∑ x, π x * (T * D.adjMat) x z =
      (q : ℝ) * ∑ i ∈ D.inNbrs z, π i := by
    change (π ᵥ* (T * D.adjMat)) z = _
    rw [← vecMul_vecMul, hπ.stationary, smul_vecMul, Pi.smul_apply, smul_eq_mul]
    simp [Matrix.vecMul, dotProduct, OrientedDigraph.inNbrs, sum_filter,
      OrientedDigraph.adjMat, mul_ite]
  have he (x) : π x * (if x = z then 0 else 1) = π x - (if x = z then π x else 0) := by
    split <;> simp
  simp only [mul_sub, sum_sub_distrib, ha, he, sum_ite_eq', mem_univ, ↓reduceIte, hπ.mass,
    binaryColumnLoad]
  ring

theorem fractionalPacking_stationary_load (ht : FractionalRowPacking q D T)
    (hπ : PackingStationary q T π) (z : Fin n) : binaryColumnLoad q D π z ≤ 1 := by
  rw [← sub_nonneg, ← packing_column_slack hπ]
  exact sum_nonneg fun x _ => mul_nonneg (hπ.nonneg x) (sub_nonneg.mpr ((ht x).cap z))

/-- The outer average of the unused capacity, measured at the prices `w`. -/
noncomputable def packingSlack (D : OrientedDigraph n) (T : Matrix (Fin n) (Fin n) ℝ)
    (π w : Fin n → ℝ) : ℝ :=
  ∑ x, π x * ∑ z, ((if x = z then 0 else 1) - (T * D.adjMat) x z) * w z

theorem packingSlack_eq (hπ : PackingStationary q T π) (D : OrientedDigraph n)
    (w : Fin n → ℝ) :
    packingSlack D T π w = (∑ z, w z) - ∑ z, binaryColumnLoad q D π z * w z := by
  unfold packingSlack
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← Finset.sum_mul, packing_column_slack hπ, sub_mul, one_mul, sum_sub_distrib]

theorem packingSlack_nonneg (ht : FractionalRowPacking q D T)
    (hπ : PackingStationary q T π) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ packingSlack D T π w :=
  sum_nonneg fun x _ => mul_nonneg (hπ.nonneg x) (sum_nonneg fun z _ =>
    mul_nonneg (sub_nonneg.mpr ((ht x).cap z)) (hw z))

end Packing

/-! ### Cell partitions and stationary mixtures -/

section CellLaws

open Matrix

variable {n m q : ℕ} {D : OrientedDigraph n} {ε β : ℝ}
  {R : Finset (Fin m)} {P : Matrix R R ℝ} {π : R → ℝ}

/-- Active rows of the cell identity, with all target cells retained. -/
noncomputable def activeCellId (R : Finset (Fin m)) : Matrix R (Fin m) ℝ :=
  Matrix.of fun i j => if i.val = j then 1 else 0

/-- A partition given by a cell map, with probabilities on the active cells.
The last two fields specify the actual maximum, including partial joins. -/
structure MovableDiagCert (q : ℕ) (D : OrientedDigraph n) (cell : Fin n → Fin m)
    (R : Finset (Fin m)) (u : R → Fin n → ℝ) (B : Matrix R (Fin m) ℝ)
    (P : Matrix R R ℝ) (ε β : ℝ) : Prop where
  active : R.Nonempty
  nonneg : ∀ i v, 0 ≤ u i v
  mass : ∀ i, ∑ v, u i v = 1
  support : ∀ i v, cell v ≠ i.val → u i v = 0
  allocation : DiagonalAllocation P B (activeCellId R) ε β
  upper : ∀ i v, binaryColumnLoad q D (u i) v ≤ B i (cell v)
  attained : ∀ i j, ∃ v, cell v = j ∧ binaryColumnLoad q D (u i) v = B i j

structure SelectorStationary (P : Matrix R R ℝ) (π : R → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ π i
  mass : ∑ i, π i = 1
  stationary : π ᵥ* P = π

variable {cell : Fin n → Fin m} {u : R → Fin n → ℝ} {B : Matrix R (Fin m) ℝ}

theorem MovableDiagCert.monotone (h : MovableDiagCert q D cell R u B P ε β)
    {ε' : ℝ} (hp : 0 < ε') (hle : ε' ≤ ε) :
    MovableDiagCert q D cell R u B (selectorResolvent (ε'/ε) P * P) ε' β :=
  { h with allocation := (movableDiag_monotone h.allocation hp hle).2 }

private lemma movable_cell_bound (h : DiagonalAllocation P B (activeCellId R) ε β)
    (hπ : SelectorStationary P π) (j : Fin m) : (π ᵥ* B) j ≤ β := by
  let E := activeCellId R
  have he : π ᵥ* (P * B + ε • (E - P * E)) = π ᵥ* B := by
    rw [vecMul_add, vecMul_smul, vecMul_sub, ← vecMul_vecMul, ← vecMul_vecMul,
      hπ.stationary, sub_self, smul_zero, add_zero]
  rw [← he]
  calc
    _ ≤ ∑ i, π i * β := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h.2.2.2 i j) (hπ.nonneg i)
    _ = β := by rw [← Finset.sum_mul, hπ.mass, one_mul]

noncomputable def movableMixture (π : R → ℝ) (u : R → Fin n → ℝ) (v : Fin n) : ℝ :=
  ∑ i, π i * u i v

private lemma movable_load (π : R → ℝ) (u : R → Fin n → ℝ) (D : OrientedDigraph n)
    (q : ℕ) (v : Fin n) :
    binaryColumnLoad q D (movableMixture π u) v = ∑ i, π i * binaryColumnLoad q D (u i) v := by
  simp only [binaryColumnLoad, movableMixture, mul_add, sum_add_distrib]
  rw [sum_comm (s := D.inNbrs v), Finset.mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← Finset.mul_sum, mul_left_comm]

/-- The mixture realizes the dual bound at level β. -/
theorem movableDiag_dual_bound (h : MovableDiagCert q D cell R u B P ε β)
    (hπ : SelectorStationary P π) :
    (∀ v, 0 ≤ movableMixture π u v) ∧ ∑ v, movableMixture π u v = 1 ∧
    ∀ v, binaryColumnLoad q D (movableMixture π u) v ≤ β := by
  refine ⟨fun v => sum_nonneg fun i _ => mul_nonneg (hπ.nonneg i) (h.nonneg i v), ?_, ?_⟩
  · unfold movableMixture
    rw [sum_comm]
    simp only [← Finset.mul_sum, h.mass, mul_one, hπ.mass]
  · intro v
    rw [movable_load]
    exact le_trans (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (h.upper i v) (hπ.nonneg i))
      (movable_cell_bound h.allocation hπ (cell v))

end CellLaws

section WeightedBridges

variable {n m q : ℕ} {D : OrientedDigraph n} {T : Matrix (Fin n) (Fin n) ℝ}
  {π : Fin n → ℝ}

theorem fractionalPacking_stationary_dual (ht : FractionalRowPacking q D T)
    (hπ : PackingStationary q T π) : HasCHDualCert q D ∧ WeightedBinaryCH q D := by
  have hc : HasCHDualCert q D :=
    ⟨π, hπ.nonneg, hπ.mass, fractionalPacking_stationary_load ht hπ⟩
  exact ⟨hc, hasCHDualCert_implies_weightedBinaryCH hc⟩

/-- The averaged slack is exact before replacing the average score by its minimum. -/
theorem fractionalPacking_stationary_slack (ht : FractionalRowPacking q D T)
    (hπ : PackingStationary q T π) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hn : 0 < n) :
    packingSlack D T π w = (∑ j, w j) - ∑ i, π i * binaryRowScore q D w i ∧
    0 ≤ packingSlack D T π w ∧
    packingSlack D T π w ≤ (∑ j, w j) -
      univ.inf' (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩) (binaryRowScore q D w) := by
  have he : packingSlack D T π w = (∑ j, w j) - ∑ i, π i * binaryRowScore q D w i := by
    rw [packingSlack_eq hπ]
    unfold binaryColumnLoad binaryRowScore
    rw [binary_score_pairing]
  refine ⟨he, packingSlack_nonneg ht hπ hw, ?_⟩
  rw [he]
  apply sub_le_sub_left
  obtain ⟨i, hi⟩ := binary_average_witness hπ.nonneg hπ.mass (binaryRowScore q D w)
  exact (inf'_le _ (mem_univ i)).trans hi

/-- Row packings also give a direct proof for each price, with no stationary law. -/
theorem fractionalPacking_weightedBinaryCH (hn : 0 < n) (ht : FractionalRowPacking q D T) :
    WeightedBinaryCH q D := by
  intro w hw
  obtain ⟨x, _, hx⟩ := exists_max_image univ w (univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  exact fractionalPacking_at_maximum w hw (fun i => hx i (mem_univ _)) (ht x)

variable {R : Finset (Fin m)} {P : Matrix R R ℝ} {ρ : R → ℝ}
  {cell : Fin n → Fin m} {u : R → Fin n → ℝ} {B : Matrix R (Fin m) ℝ} {ε β : ℝ}

/-- The level-β bound in the primal game, homogeneous in the input prices. -/
theorem movableDiag_implies_weightedCH_bound (h : MovableDiagCert q D cell R u B P ε β)
    (hρ : SelectorStationary P ρ) (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ i, binaryRowScore q D w i ≤ β * ∑ j, w j := by
  obtain ⟨hp, hmass, hc⟩ := movableDiag_dual_bound h hρ
  obtain ⟨i, hi⟩ := binary_average_witness hp hmass (binaryRowScore q D w)
  refine ⟨i, hi.trans ?_⟩
  unfold binaryRowScore
  rw [binary_score_pairing, Finset.mul_sum]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (hw j)

theorem movableDiag_unit (h : MovableDiagCert q D cell R u B P ε 1)
    (hρ : SelectorStationary P ρ) : HasCHDualCert q D ∧ WeightedBinaryCH q D := by
  have hc : HasCHDualCert q D := ⟨movableMixture ρ u, movableDiag_dual_bound h hρ⟩
  exact ⟨hc, hasCHDualCert_implies_weightedBinaryCH hc⟩

end WeightedBridges

/-! ### One protected maximum -/

section ProtectedMaximum

variable {n q : ℕ} {D : OrientedDigraph n} {ε : ℝ} {r : Fin n}
  {x y u : Fin n → ℝ}

/-- Protect one target column by spending ε of its diagonal allowance. -/
def HasProtectedMaxCert (q : ℕ) {n : ℕ} (D : OrientedDigraph n) (ε : ℝ) (r : Fin n) : Prop :=
  ∃ u : Fin n → ℝ, (∀ i, 0 ≤ u i) ∧ ∑ i, u i = 1 ∧
    ∀ j, (1 - ε) * u j + (q : ℝ) * ∑ i ∈ D.inNbrs j, u i ≤
      1 - (if j = r then ε else 0)

def PositiveBinaryEqualizer (q : ℕ) (D : OrientedDigraph n) (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∀ i, binaryRowScore q D x i = 1

theorem binaryEqualizer_mass (hx : PositiveBinaryEqualizer q D x)
    (hy : PositiveBinaryEqualizer q (binaryReverse D) y) : ∑ i, x i = ∑ i, y i := by
  have hx' : ∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1 := hx.2
  have hy' : ∀ j, y j + (q : ℝ) * ∑ i ∈ D.inNbrs j, y i = 1 := hy.2
  simpa only [hx', hy', one_mul, mul_one] using (binary_score_pairing D q y x).symm

/-- The estimate holds for each feasible row law, before taking any optimum. -/
theorem protectedMaxCert_slack (hx : PositiveBinaryEqualizer q D x)
    (he : 0 < ε) (hr : ∀ i, x i ≤ x r) (hu : ∀ i, 0 ≤ u i) (hm : ∑ i, u i = 1)
    (hc : ∀ j, (1 - ε) * u j + (q : ℝ) * ∑ i ∈ D.inNbrs j, u i ≤
      1 - (if j = r then ε else 0)) :
    1 ≤ 1 + ε * (x r - ∑ i, u i * x i) ∧
    1 + ε * (x r - ∑ i, u i * x i) ≤ ∑ i, x i := by
  have hmax : ∑ i, u i * x i ≤ x r := by
    calc
      _ ≤ ∑ i, u i * x r := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hu i)
      _ = _ := by rw [← Finset.sum_mul, hm, one_mul]
  refine ⟨le_add_of_nonneg_right (mul_nonneg he.le (sub_nonneg.mpr hmax)), ?_⟩
  have hx' : ∀ i, x i + (q : ℝ) * ∑ j ∈ D.outNbrs i, x j = 1 := hx.2
  have hbound : (1 : ℝ) ≤ ∑ j, (x j - (if j = r then ε * x j else 0) + ε * (u j * x j)) := by
    calc
      1 = ∑ j, (u j + (q : ℝ) * ∑ i ∈ D.inNbrs j, u i) * x j := by
        rw [← binary_score_pairing]
        simp only [hx', mul_one, hm]
      _ ≤ _ := by
        refine sum_le_sum fun j _ => ?_
        have h := mul_le_mul_of_nonneg_right (hc j) (hx.1 j).le
        by_cases hj : j = r <;> simp only [hj, ↓reduceIte] at h ⊢ <;> linarith only [h]
  rw [sum_add_distrib, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _),
    ← Finset.mul_sum] at hbound
  linarith only [hbound]

theorem protectedMaxCert_implies_weightedCH_on_posEqualizer
    (hx : PositiveBinaryEqualizer q D x) (hy : PositiveBinaryEqualizer q (binaryReverse D) y)
    (he : 0 < ε) (hr : ∀ i, x i ≤ x r) (hc : HasProtectedMaxCert q D ε r) :
    1 ≤ ∑ i, x i ∧
    (let p := fun j => y j / ∑ i, y i
     (∀ j, 0 ≤ p j) ∧ ∑ i, p i = 1 ∧ ∀ j, binaryColumnLoad q D p j ≤ 1) ∧
    HasCHDualCert q D ∧ WeightedBinaryCH q D := by
  obtain ⟨u, hu, hm, hc⟩ := hc
  obtain ⟨ha, hb⟩ := protectedMaxCert_slack hx he hr hu hm hc
  have hs := ha.trans hb
  have hs' : 1 ≤ ∑ i, y i := hs.trans_eq (binaryEqualizer_mass hx hy)
  have hp := zero_lt_one.trans_le hs'
  let p := fun j => y j / ∑ i, y i
  have hdual : (∀ j, 0 ≤ p j) ∧ ∑ i, p i = 1 ∧ ∀ j, binaryColumnLoad q D p j ≤ 1 := by
    refine ⟨fun j => (div_pos (hy.1 j) hp).le, ?_, ?_⟩
    · unfold p
      rw [← sum_div, div_self hp.ne']
    · intro j
      have hy' : y j + (q : ℝ) * ∑ i ∈ D.inNbrs j, y i = 1 := hy.2 j
      unfold binaryColumnLoad p
      rw [← sum_div, ← mul_div_assoc, ← add_div, hy', div_le_one hp]
      exact hs'
  have hcert : HasCHDualCert q D := ⟨p, hdual⟩
  exact ⟨hs, hdual, hcert, hasCHDualCert_implies_weightedBinaryCH hcert⟩

/-- Either orientation may supply the protected maximum. No total-mass
condition is placed on the equalizers. -/
def OneProtectedMaximumHolds (q : ℕ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (D : OrientedDigraph n), DATGStrong D →
    ¬ D.hasDirectedCycleLe q → BinaryPrime D →
    (∀ d, ¬ D.Outregular d) → (∀ d, ¬ (binaryReverse D).Outregular d) →
    ¬ HasOutDomination D → ¬ HasOutDomination (binaryReverse D) →
    ∀ x y, PositiveBinaryEqualizer q D x → PositiveBinaryEqualizer q (binaryReverse D) y →
      (∃ r, (∀ i, x i ≤ x r) ∧ HasProtectedMaxCert q D (1 / n) r) ∨
      (∃ r, (∀ i, y i ≤ y r) ∧ HasProtectedMaxCert q (binaryReverse D) (1 / n) r)

theorem oneProtectedMaximum_implies_literalAllQCH (hq : 2 ≤ q)
    (h : OneProtectedMaximumHolds q) : LiteralAllQCH q := by
  by_contra hf
  obtain ⟨n, D, hmin, hirr, hirr'⟩ := exists_irregular_minimalBinaryFailure hq hf
  have hrev := minimalBinaryFailure_reverse hmin
  obtain ⟨x, hx, hxe, hxs⟩ := minimalBinaryFailure_equalizer hmin
  obtain ⟨y, hy, hye, hys⟩ := minimalBinaryFailure_equalizer hrev
  have px : PositiveBinaryEqualizer q D x := ⟨hx, hxe⟩
  have py : PositiveBinaryEqualizer q (binaryReverse D) y := ⟨hy, hye⟩
  obtain ⟨hout, hin⟩ := minimalBinaryFailure_antichains hq hmin
  have he : 0 < (1 : ℝ) / n := one_div_pos.mpr (by exact_mod_cast hmin.pos)
  rcases h n hmin.pos D (minimalBinaryFailure_strong hmin) hmin.free
    (minimalBinaryFailure_prime hmin) hirr hirr' hout hin x y px py with
    ⟨r, hr, hc⟩ | ⟨r, hr, hc⟩
  · exact hxs.not_ge (protectedMaxCert_implies_weightedCH_on_posEqualizer px py he hr hc).1
  · exact hys.not_ge (protectedMaxCert_implies_weightedCH_on_posEqualizer py px he hr hc).1

end ProtectedMaximum

/-! ### Existence of the stationary laws -/

section StationaryExistence

open Matrix

/-- At a maximum of `w`, the matrix `T - c I` has a nonpositive score.
The separating law is subinvariant, hence invariant by total mass. -/
theorem datg_stationary_of_constant_rows {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {T : Matrix ι ι ℝ} {c : ℝ}
    (hp : ∀ i j, 0 ≤ T i j) (hm : ∀ i, ∑ j, T i j = c) :
    ∃ p : ι → ℝ, (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ p ᵥ* T = c • p := by
  have h (w : ι → ℝ) (_ : ∀ i, 0 ≤ w i) : ∃ i, ((T - c • 1) *ᵥ w) i ≤ 0 := by
    obtain ⟨i, _, hi⟩ := exists_max_image univ w univ_nonempty
    refine ⟨i, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      sub_nonpos, ← hm i, Finset.sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (hp i j)
  obtain ⟨p, hp', hm', hc⟩ := datgConeDual _ h
  have hl (j : ι) : (p ᵥ* T) j ≤ (c • p) j := by
    specialize hc j
    rwa [vecMul_sub, vecMul_smul, vecMul_one, Pi.sub_apply, sub_nonpos] at hc
  have he : ∑ j, (p ᵥ* T) j = ∑ j, (c • p) j := by
    simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← Finset.mul_sum, hm, ← Finset.sum_mul, hm', one_mul, mul_one]
  exact ⟨p, hp', hm', funext fun j =>
    (sum_eq_sum_iff_of_le fun i _ => hl i).mp he j (mem_univ _)⟩

theorem fractionalPacking_exists_stationary {n q : ℕ} {D : OrientedDigraph n}
    {T : Matrix (Fin n) (Fin n) ℝ} (hn : 0 < n) (ht : FractionalRowPacking q D T) :
    ∃ π, PackingStationary q T π := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨p, hp, hm, hc⟩ := datg_stationary_of_constant_rows
    (fun i => (ht i).nonneg) (fun i => (ht i).mass)
  exact ⟨p, hp, hm, hc⟩

theorem movableDiag_exists_stationary {m : ℕ} {R : Finset (Fin m)}
    {P : Matrix R R ℝ} (hr : R.Nonempty) (hp : DATGSelector P) :
    ∃ π, SelectorStationary P π := by
  obtain ⟨i, hi⟩ := hr
  have : Nonempty R := ⟨⟨i, hi⟩⟩
  obtain ⟨p, hn, hm, hc⟩ := datg_stationary_of_constant_rows hp.nonneg hp.rows
  exact ⟨p, hn, hm, by simpa only [one_smul] using hc⟩

theorem movableDiag_weightedBinaryCH {m n q : ℕ} {D : OrientedDigraph n}
    {R : Finset (Fin m)} {P : Matrix R R ℝ} {cell : Fin n → Fin m} {ε : ℝ}
    {u : R → Fin n → ℝ} {B : Matrix R (Fin m) ℝ}
    (h : MovableDiagCert q D cell R u B P ε 1) : HasCHDualCert q D ∧ WeightedBinaryCH q D := by
  obtain ⟨π, hπ⟩ := movableDiag_exists_stationary h.active h.allocation.1
  exact movableDiag_unit h hπ

end StationaryExistence

end DATG.Capstone

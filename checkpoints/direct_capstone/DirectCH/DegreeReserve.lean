import checkpoints.direct_capstone.DirectCH.DegreeThirdExit
import checkpoints.direct_capstone.DirectCH.VertexPivot

/-! # The exact replacement budget at every smaller order -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
    {n : ℕ} {C : ℝ}

/-- The least inverse mass gives a sharp lower bound even for new
graphs of the same order and prices with zero entries. -/
theorem global_floor [Nonempty V] (F : ShiftFirst D 3)
    (least : ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass D ≤ mass E) :
    Sharp (Fintype.card V) (cost D) := by
  intro U _ _ card G _ free w nn h lo
  by_contra! less
  let e := Fintype.equivOfCardEq card
  let E (i j : V) := G (e.symm i) (e.symm j)
  let _ : DecidableRel E := fun i j => inferInstanceAs (Decidable (G (e.symm i) (e.symm j)))
  have hf : IsQFree E 3 := isQFree_transport e free
  let y (i : V) := w (e.symm i)
  have sy : (∑ i, y i) = ∑ i, w i := e.symm.sum_comp w
  have low (i) : h ≤ load E y i := by
    rw [load,outN,sum_filter]
    rw [e.symm.sum_comp (fun j => if G (e.symm i) j then w j else 0)]
    simpa only [load,outN,sum_filter] using lo (e.symm i)
  have big : 0 < mass D := sum_pos (fun i _ => weights_positive F i) univ_nonempty
  have npos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  let a := (cost D * h - ∑ i, w i) / (2 * Fintype.card V)
  have ap : 0 < a := div_pos (sub_pos.mpr less) (by positivity)
  let x (i : V) := y i + a
  have xp (i) : 0 < x i := add_pos_of_nonneg_of_pos (nn _) ap
  have xs : 0 < ∑ i, x i := sum_pos (fun i _ => xp i) univ_nonempty
  have small : (∑ i, x i) < cost D * h := by
    simp only [x,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sy,a]
    field_simp
    linarith only [less]
  let b := mass D / (∑ i, x i)
  have bp : 0 < b := div_pos big xs
  have strict (i) : mass D + 1 < b * x i + ((3 : ℕ) : ℝ) * ∑ j ∈ outN E i, b * x j := by
    have le (j) : y j ≤ x j := le_add_of_nonneg_right ap.le
    have paid : h ≤ load E x i := (low i).trans (add_le_add (le i) (mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => le j) (by norm_num)))
    have gt : mass D + 1 < b * h := by
      unfold cost at small
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity : 0 < mass D + 1),mul_comm] at small
      unfold b
      rw [div_mul_eq_mul_div,lt_div_iff₀ xs]
      exact small
    have g := gt.trans_le (mul_le_mul_of_nonneg_left paid bp.le)
    rw [load,mul_add,mul_left_comm b 3,mul_sum] at g
    simpa only [Nat.cast_ofNat] using g
  have better : Improves E 3 (mass D) :=
    ⟨hf,fun i => b * x i,fun i => mul_pos bp (xp i), by
      rw [← mul_sum]; exact div_mul_cancel₀ _ xs.ne',fun i => (strict i).le,
      Classical.arbitrary V,strict _⟩
  obtain ⟨g,bad⟩ := better.cheaper F
  exact bad.not_ge (least E g)

/-- Charge only the missing amount at the new row. The price of that
amount is divided by three because a successor can receive it. -/
theorem TwoLevels.reserve (p : TwoLevels n C) (card : Fintype.card V = n)
    (free : IsQFree D 3) {X : Finset V} {z : V → ℝ} {t : ℝ}
    (ne : X.Nonempty) (nn : ∀ i, 0 ≤ z i) (tp : 0 ≤ t)
    (old : ∀ i, 1 ≤ load D z i + 3 * t)
    (high : ∀ i, near D X i → 1 ≤ load D z i) :
    C ≤ (∑ i, z i) + t + max 0 ((1 - t) / 3 - ∑ i ∈ X, z i) := by
  have lev : Levels D X z (1 - 3 * t) 1 :=
    ⟨ne,nn,by linarith only [tp],fun i => by linarith only [old i],high⟩
  rcases p V card D free X z _ _ lev with e | e
  · linarith only [e,le_max_left (0 : ℝ) ((1 - t) / 3 - ∑ i ∈ X, z i)]
  linarith only [e,le_max_right (0 : ℝ) ((1 - t) / 3 - ∑ i ∈ X, z i)]

/-- One deletion makes space for the extra vertex at the same order.
Two or more make space at a strictly smaller order. -/
theorem all_smaller [Nonempty V] (F : ShiftFirst D 3)
    (least : ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass D ≤ mass E)
    (lt : n < Fintype.card V) :
    TwoLevels n (if n + 1 = Fintype.card V then cost D else 1) := by
  split
  · next e =>
      apply Sharp.twoLevels
      rw [e]
      exact global_floor F least
  exact two_deletions F (by omega)

/-- Continue the linear response beyond the first zero. Raising a
negative coordinate to zero can only increase the loads. -/
def clipped (u d : V → ℝ) (t : ℝ) (i : V) := max 0 (u i - t * d i)

theorem clipped_floor {u d : V → ℝ} {L : Finset V} {t : ℝ}
    (flat : ∀ i, load D u i = 1)
    (resp : Response D L d) (tp : 0 < t)
    (support : (univ.filter fun i => 0 < clipped u d t i).card = n)
    (p : TwoLevels n C) (free : IsQFree D 3)
    (X : Finset V) (ne : X.Nonempty)
    (live : ∀ i ∈ X, 0 < clipped u d t i)
    (high : ∀ i, near D X i → 0 < clipped u d t i → 1 ≤ load D (clipped u d t) i) :
    C ≤ (∑ i, clipped u d t i) + t +
      max 0 ((1 - t) / 3 - ∑ i ∈ X, clipped u d t i) := by
  classical
  let y := clipped u d t
  let S := univ.filter fun i => 0 < y i
  let G (i j : S) := D i j
  let _ : DecidableRel G := fun i j => inferInstanceAs (Decidable (D i j))
  let A := univ.filter fun i : S => i.val ∈ X
  let w (i : S) := y i
  have sp (i : S) : 0 < w i := (mem_filter.mp i.property).2
  have sub : X ⊆ S := fun i hi => mem_filter.mpr ⟨mem_univ _,live i hi⟩
  have za (i) (no : i ∉ S) : y i = 0 := le_antisymm
    (le_of_not_gt fun g => no (mem_filter.mpr ⟨mem_univ _,g⟩)) (le_max_left _ _)
  have s : (∑ i, w i) = ∑ i, y i := by
    rw [sum_coe_sort S y]
    exact sum_subset (subset_univ _) fun i _ h => za _ h
  have xa : (∑ i ∈ A, w i) = ∑ i ∈ X, y i := by
    rw [show A = univ.filter (fun i : S => i.val ∈ X) from rfl,sum_filter,
      sum_coe_sort S (fun i => if i ∈ X then y i else 0),sum_ite_mem,inter_eq_right.mpr sub]
  have eq (i : S) : load G w i = load D y i := by
    rw [load,load,outN,outN,sum_filter,sum_filter,
      sum_coe_sort S (fun j => if D i j then y j else 0)]
    rw [sum_subset (subset_univ S) (fun j _ h => by simp [za j h])]
  have lower (i : V) : 1 ≤ load D y i + 3 * t := by
    have e : load D (remain u d t) i = 1 - t * (if i ∈ L then 3 else 0) := by
      rw [← resp i,← flat i]
      simp only [load,remain,sum_sub_distrib,← mul_sum]
      ring
    have inc (j) : remain u d t j ≤ y j := le_max_right _ _
    have cmp : load D (remain u d t) i ≤ load D y i := add_le_add (inc i)
      (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => inc j) (by norm_num))
    rw [e] at cmp
    split at cmp <;> linarith only [cmp,tp]
  obtain ⟨i,hi⟩ := ne
  have nn : A.Nonempty := ⟨⟨i,sub hi⟩,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have up (i : S) (ni : near G A i) : 1 ≤ load G w i := by
    rw [eq]
    apply high _ _ (sp i)
    rcases ni with h | ⟨j,hj,e⟩
    · exact Or.inl (mem_filter.mp h).2
    exact Or.inr ⟨j,(mem_filter.mp hj).2,e⟩
  have ans := p.reserve (show Fintype.card S = n by rw [Fintype.card_coe]; exact support)
    (D := G) (isQFree_subtype free (· ∈ S)) nn (fun i => (sp i).le) tp.le
    (fun i => by rw [eq]; exact lower _) up
  rw [s,xa] at ans
  exact ans

/-- Continue any response until at least one label disappears. At two
or more zeros the smaller order pays the full bound of one. -/
def Sweep (D : V → V → Prop) [DecidableRel D] (u : V → ℝ) : Prop :=
  ∃ (L : Finset V) (d : V → ℝ) (t : ℝ), Response D L d ∧ 0 < t ∧
    let y := clipped u d t
    let m := (univ.filter fun i => 0 < y i).card
    m < Fintype.card V ∧ (room D y).Nonempty ∧
    (∑ i, y i) + t + max 0 ((1 - t) / 3 - ∑ i ∈ room D y, y i) <
      if m + 1 = Fintype.card V then ∑ i, u i else 1

theorem no_sweep [Nonempty V] (F : ShiftFirst D 3)
    (least : ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass D ≤ mass E) :
    ¬ Sweep D (norm D) := by
  rintro ⟨L,d,t,resp,tp,lt,ne,bad⟩
  let y := clipped (norm D) d t
  have high (i) (hi : near D (room D y) i) (pi : 0 < y i) : 1 ≤ load D y i := by
    by_contra! fail
    have h : i ∈ need D y := mem_filter.mpr ⟨mem_univ _,pi,fail⟩
    rcases hi with r | ⟨j,hj,ji⟩
    · exact (mem_filter.mp r).2.2.1 h
    exact (mem_filter.mp hj).2.2.2 i h ji
  rw [total] at bad
  exact bad.not_ge (clipped_floor (flat F).2 resp tp rfl (all_smaller F least lt)
    F.free (room D y) ne (fun i h => (mem_filter.mp h).2.1) high)

theorem of_failure (bad : ¬CaccettaHaggkvistFixedQ 3) :
    ∃ m : ℕ, 0 < m ∧ ∃ (G : Fin m → Fin m → Prop) (_ : DecidableRel G),
      ShiftFirst G 3 ∧ ShortReturnComplete G 3 ∧ TiedNeighborhoods.Prime G ∧
      ∀ (E : Fin m → Fin m → Prop) [DecidableRel E], ShiftFirst E 3 → mass G ≤ mass E := by
  unfold CaccettaHaggkvistFixedQ at bad
  push Not at bad
  obtain ⟨n,r,G,hn,_,size,loop,deg,no⟩ := bad
  have free : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop no
  have fail : ShiftFailure 3 n := by
    refine ⟨hn,chAdj G n,inferInstance,free,fun _ => 1,fun _ => one_pos,?_⟩
    intro i
    have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
      have := ch_minOutdeg_to_finset_card deg i
      omega
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  obtain ⟨m,hm,_,_,_,first,_⟩ := PathPrune.first_three fail
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨D,_,F,sat,least⟩ := minimum first
  exact ⟨m,hm,D,inferInstance,F,sat,F.prime,least⟩

end
end LeanCH.DirectCapstone.VertexExchange

namespace LeanCH.DirectCapstone
open VertexExchange SquareRate UnitLoads TiedNeighborhoods

theorem literal_CH3_of_sweep
    (test : ∀ m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      ∀ u v, FlatPair D u v →
        Sweep D u ∨ Sweep (revAdj D) v ∨ Pass D u v ∨ Pass (revAdj D) v u) :
    CaccettaHaggkvistFixedQ 3 := by
  by_contra bad
  obtain ⟨m,hm,D,_,F,sat,prime,least⟩ := VertexExchange.of_failure bad
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  rcases test m hm D F.free sat prime _ _ (asymmetric F) with p | p | p
  · exact no_sweep F least p
  · apply no_sweep F.reverse _ p
    intro E _ h
    rw [show mass (revAdj D) = mass D from weights_total D 3]
    exact least E h
  exact no_pair F least p

end LeanCH.DirectCapstone

import checkpoints.direct_capstone.DirectCH.TransportStable
import checkpoints.direct_capstone.DirectCH.PathFirst
import checkpoints.direct_capstone.DirectCH.TransportPrime
import checkpoints.direct_capstone.DirectCH.ShiftContact

/-! # A single boundary vector for arbitrary replacement of one vertex -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D E : V → V → Prop} [DecidableRel D] [DecidableRel E]
    {y : V → ℝ} {k : V} {t T : ℝ}

def load (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) (i : V) :=
  y i + 3 * ∑ j ∈ outN D i, y j

/-- The vertices that actually need an edge to the new vertex. -/
def need (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) : Finset V :=
  univ.filter fun i => 0 < y i ∧ load D y i < 1

/-- All remaining legal targets, computed after the zero coordinates disappear. -/
def room (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) : Finset V :=
  univ.filter fun i => 0 < y i ∧ i ∉ need D y ∧ ∀ j ∈ need D y, ¬D i j

/-- Reuse a vanished label for a vertex of mass t. The graph on the
surviving old labels stays unchanged. -/
structure Offer (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) (t : ℝ) : Prop where
  nn : ∀ i, 0 ≤ y i
  pos : 0 < t
  old : ∀ i, 0 < y i → 1 ≤ load D y i + 3 * t
  new : 1 ≤ t + 3 * ∑ j ∈ room D y, y j

def Saves (D : V → V → Prop) [DecidableRel D] (T : ℝ) : Prop :=
  ∃ (y : V → ℝ) (t : ℝ) (k : V), y k = 0 ∧ Offer D y t ∧ (∑ i, y i) + t < T

private def put (k : V) (y : V → ℝ) (t : ℝ) (i : V) := if i = k then t else y i

private def edit (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) (k i j : V) : Prop :=
  if i = k then j ∈ room D y else if j = k then i ∈ need D y else D i j

private instance (D : V → V → Prop) [DecidableRel D] (y : V → ℝ) (k : V) :
    DecidableRel (edit D y k) := fun i j => by unfold edit; infer_instance

private lemma free_edit (hf : IsQFree D 3) (zero : y k = 0) :
    IsQFree (edit D y k) 3 := by
  have out : k ∉ room D y := fun h => (mem_filter.mp h).2.1.ne' zero
  have sep {i} (h : i ∈ room D y) := (mem_filter.mp h).2.2.1
  have avoid {i j} (h : i ∈ room D y) (g : j ∈ need D y) := (mem_filter.mp h).2.2.2 j g
  have irr (i) : ¬edit D y k i i := by
    by_cases hi : i = k
    · simpa [edit, hi] using out
    simpa [edit, hi] using isQFree_irrefl (by decide : 1 ≤ 3) hf i
  have anti (i j) (a : edit D y k i j) (b : edit D y k j i) : False := by
    by_cases hi : i = k <;> by_cases hj : j = k <;> simp [edit,hi,hj,out] at a b
    · exact sep a b
    · exact sep b a
    exact isQFree_asym (by decide) hf a b
  have cycle (i j l) (a : edit D y k i j) (b : edit D y k j l) (c : edit D y k l i) : False := by
    by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hl : l = k <;>
      simp [edit,hi,hj,hl,out] at a b c
    · exact avoid a c b
    · exact avoid b a c
    · exact avoid c b a
    exact isQFree_no_tri le_rfl hf a b c
  intro n lo hi i h
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl
  · obtain ⟨j,a,b⟩ := h
    subst j
    exact irr _ a
  · obtain ⟨j,a,l,b,c⟩ := h
    subst l
    exact anti _ _ a b
  obtain ⟨j,a,l,b,x,c,d⟩ := h
  subst x
  exact cycle _ _ _ a b c

private lemma put_sum (zero : y k = 0) (t : ℝ) :
    (∑ i, put k y t i) = (∑ i, y i) + t := by
  have eq (i) : put k y t i = y i + if i = k then t else 0 := by
    by_cases h : i = k <;> simp [put,h,zero]
  simp [eq, sum_add_distrib]

private lemma edit_load (zero : y k = 0) (h : Offer D y t) (i) (pos : 0 < put k y t i) :
    1 ≤ load (edit D y k) (put k y t) i := by
  by_cases ik : i = k
  · subst i
    have eq : outN (edit D y k) k = room D y := by ext; simp [mem_outN,edit]
    have old (j) (hj : j ∈ room D y) : put k y t j = y j := by
      have ne : j ≠ k := fun e => (mem_filter.mp hj).2.1.ne' (e.symm ▸ zero)
      simp [put,ne]
    rw [load,eq,sum_congr rfl old]
    simpa [put] using h.new
  have eq : put k y t i = y i := ite_eq_right ik
  rw [eq] at pos
  have each (j : V) : (if edit D y k i j then put k y t j else 0) =
      (if D i j then y j else 0) + if j = k then (if i ∈ need D y then t else 0) else 0 := by
    by_cases jk : j = k <;> simp [jk,edit,ik,put,zero]
  rw [load,eq,outN,sum_filter]
  simp only [each,sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte,← sum_filter]
  by_cases b : i ∈ need D y
  · rw [ite_eq_left b, mul_add, ← add_assoc]
    exact h.old i pos
  rw [ite_eq_right b,add_zero]
  exact le_of_not_gt fun g => b (mem_filter.mpr ⟨mem_univ _,pos,g⟩)

omit [DecidableEq V] in
/-- A better normalized load on a proper support would itself be
a smaller shifted failure. -/
private theorem full (F : ShiftFirst D 3) (hf : IsQFree E 3)
    (nn : ∀ i, 0 ≤ y i) (live : ∃ i, 0 < y i)
    (win : ∀ i, 0 < y i → (∑ j, y j) < load E y i) : ∀ i, 0 < y i := by
  classical
  intro k
  by_contra bad
  let S := univ.filter fun i => 0 < y i
  obtain ⟨a,ha⟩ := live
  let _ : Nonempty S := ⟨⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩⟩
  have lt : Fintype.card S < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card ⟨subset_univ _,fun h => bad (mem_filter.mp (h (mem_univ k))).2⟩
  have keep (f : V → ℝ) (h : ∀ i, y i = 0 → f i = 0) : (∑ i ∈ S, f i) = ∑ i, f i :=
    sum_subset (subset_univ _) fun i _ off =>
      h i (le_antisymm (le_of_not_gt fun g => off (mem_filter.mpr ⟨mem_univ _,g⟩)) (nn i))
  let G (i j : S) := E i j
  let _ : DecidableRel G := fun i j => inferInstanceAs (Decidable (E i j))
  apply F.least _ lt
  apply shiftFailure (D := G) (isQFree_subtype hf (fun i => i ∈ S)) (fun i => y i)
    (fun i => (mem_filter.mp i.property).2)
  intro i
  rw [sum_coe_sort S y,keep _ (fun _ h => h),outN,sum_filter,
    sum_coe_sort S (fun j => if E i j then y j else 0),keep _ (fun j h => by simp [h])]
  simpa only [load,outN,sum_filter,Nat.cast_ofNat] using win i (mem_filter.mp i.property).2

theorem realize (hf : IsQFree D 3) (s : Saves D T) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E) (x : V → ℝ) (k : V),
      IsQFree E 3 ∧ (∀ i, i ≠ k → ∀ j, j ≠ k → (E i j ↔ D i j)) ∧
      (∀ i, 0 ≤ x i) ∧ 0 < x k ∧ (∑ i, x i) < T ∧ ∀ i, 0 < x i → 1 ≤ load E x i := by
  obtain ⟨y,t,k,zero,h,less⟩ := s
  refine ⟨edit D y k,inferInstance,put k y t,k,free_edit hf zero,?_,?_,?_,?_,edit_load zero h⟩
  · intro i hi j hj
    simp [edit,hi,hj]
  · intro i
    unfold put
    split <;> first | exact h.pos.le | exact h.nn _
  · simpa [put] using h.pos
  rwa [put_sum zero]

def mass (D : V → V → Prop) [DecidableRel D] := ∑ i, weights D 3 i
def cost (D : V → V → Prop) [DecidableRel D] := mass D / (mass D + 1)

theorem cheaper [Nonempty V] (F : ShiftFirst D 3) (s : Saves D (cost D)) :
    ∃ (E : V → V → Prop) (_ : DecidableRel E) (k : V),
      (∀ i, i ≠ k → ∀ j, j ≠ k → (E i j ↔ D i j)) ∧ ShiftFirst E 3 ∧ mass E < mass D := by
  obtain ⟨E,_,x,k,hf,keep,nn,pos,less,lo⟩ := realize F.free s
  have big : 0 < mass D := sum_pos (fun i _ => weights_positive F i) univ_nonempty
  have under : cost D < 1 := (div_lt_one (by positivity : 0 < mass D + 1)).mpr (by linarith)
  have xp := full F hf nn ⟨k,pos⟩ (fun i h => (less.trans under).trans_le (lo i h))
  have xt := sum_pos (s := univ) (fun i _ => xp i) univ_nonempty
  let b := mass D / (∑ i, x i)
  have bp : 0 < b := div_pos big xt
  have bgt : mass D + 1 < b := by
    unfold cost at less
    rw [lt_div_iff₀ (by positivity : 0 < mass D + 1),mul_comm] at less
    exact (lt_div_iff₀ xt).mpr less
  have all (i) : mass D + 1 < b * x i + ((3 : ℕ) : ℝ) * (∑ j ∈ outN E i, b * x j) := by
    have h := mul_le_mul_of_nonneg_left (lo i (xp i)) bp.le
    unfold load at h
    rw [mul_one,mul_add,mul_left_comm b 3,mul_sum] at h
    simpa only [Nat.cast_ofNat] using bgt.trans_le h
  have better : Improves E 3 (mass D) :=
    ⟨hf,fun i => b * x i,fun i => mul_pos bp (xp i), by
      rw [← mul_sum]; exact div_mul_cancel₀ _ xt.ne',fun i => (all i).le,k,all k⟩
  exact ⟨E,inferInstance,k,keep,better.cheaper F⟩


/-- Conversely, a change of the arcs at one vertex needs only the
parents that fall below one without it. All its old targets survive
the corresponding test for available successors. -/
theorem of_edit {x : V → ℝ} (hf : IsQFree E 3)
    (same : ∀ i, i ≠ k → ∀ j, j ≠ k → (E i j ↔ D i j))
    (pos : ∀ i, 0 < x i) (lt : (∑ i, x i) < T) (pay : ∀ i, 1 ≤ load E x i) :
    Saves D T := by
  let y (i : V) := if i = k then 0 else x i
  have zero : y k = 0 := ite_eq_left rfl
  have nn (i) : 0 ≤ y i := by unfold y; split <;> first | exact le_rfl | exact (pos i).le
  have eq (i) (ne : i ≠ k) : y i = x i := ite_eq_right ne
  have cmp (i) (ne : i ≠ k) : 1 ≤ load D y i + 3 * (if E i k then x k else 0) := by
    have point (j : V) : (if E i j then x j else 0) = (if D i j then y j else 0) +
        if j = k then (if E i k then x k else 0) else 0 := by
      by_cases h : j = k
      · simp [h,zero]
      simp [same i ne j h,eq j h,h]
    have h := pay i
    rw [load,outN,sum_filter] at h
    rw [sum_congr rfl (fun j _ => point j),sum_add_distrib,sum_ite_eq',
      ite_eq_left (mem_univ k),mul_add,← add_assoc] at h
    rw [load,outN,sum_filter,eq i ne]
    exact h
  have req (j) (hj : j ∈ need D y) : E j k := by
    obtain ⟨p,b⟩ := (mem_filter.mp hj).2
    have h := cmp j fun e => p.ne' (e.symm ▸ zero)
    by_contra no
    exact b.not_ge (by simpa [no] using h)
  have sub : outN E k ⊆ room D y := by
    intro i hi
    have e := mem_outN.mp hi
    have ne : i ≠ k := by rintro rfl; exact isQFree_irrefl (by decide) hf i e
    refine mem_filter.mpr ⟨mem_univ _,(eq i ne).symm ▸ pos i,
      fun h => isQFree_asym (by decide) hf e (req i h),?_⟩
    intro j hj d
    have jk : j ≠ k := fun h => (mem_filter.mp hj).2.1.ne' (h.symm ▸ zero)
    exact isQFree_no_tri le_rfl hf e ((same i ne j jk).mpr d) (req j hj)
  refine ⟨y,x k,k,zero,⟨nn,pos k,?_,?_⟩,?_⟩
  · intro i hi
    exact (cmp i fun e => hi.ne' (e.symm ▸ zero)).trans (by split <;> linarith only [pos k])
  · have h : (∑ j ∈ outN E k, x j) = ∑ j ∈ outN E k, y j := by
      apply sum_congr rfl
      intro j hj
      apply (eq j ?_).symm
      rintro rfl
      exact isQFree_irrefl (by decide) hf _ (mem_outN.mp hj)
    exact (pay k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (h.trans_le (sum_le_sum_of_subset_of_nonneg sub fun j _ _ => nn j)) (by norm_num)))
  have back : put k y (x k) = x := by
    funext i
    by_cases h : i = k <;> simp [h,put,y]
  rwa [← put_sum zero,back]

def norm (D : V → V → Prop) [DecidableRel D] (i : V) := weights D 3 i / (mass D + 1)

theorem total (D : V → V → Prop) [DecidableRel D] : (∑ i, norm D i) = cost D := by
  simp only [norm, ← sum_div, cost, mass]

theorem flat [Nonempty V] (F : ShiftFirst D 3) :
    (∀ i, 0 < norm D i) ∧ ∀ i, load D (norm D) i = 1 := by
  have big : 0 < mass D := sum_pos (fun i _ => weights_positive F i) univ_nonempty
  refine ⟨fun i => div_pos (weights_positive F i) (by positivity : 0 < mass D + 1),fun i => ?_⟩
  have h : weights D 3 i + 3 * (∑ j ∈ outN D i, weights D 3 j) - mass D = 1 := by
    simpa only [weights,mass,Nat.cast_ofNat] using F.row_sum i
  simp only [norm,load,← sum_div,← mul_div_assoc,← add_div]
  rw [div_eq_iff (by positivity : mass D + 1 ≠ 0)]
  linarith only [h]

/-- This search is exact for all improvements by changing one vertex,
including all reorientations of a single arc. -/
theorem saves_iff [Nonempty V] (F : ShiftFirst D 3) :
    Saves D (cost D) ↔ ∃ (E : V → V → Prop) (_ : DecidableRel E) (k : V),
      (∀ i, i ≠ k → ∀ j, j ≠ k → (E i j ↔ D i j)) ∧ ShiftFirst E 3 ∧ mass E < mass D := by
  refine ⟨cheaper F,?_⟩
  rintro ⟨E,_,k,keep,G,lt⟩
  have big : 0 < mass E := sum_pos (fun i _ => weights_positive G i) univ_nonempty
  have pos : 0 < mass D := big.trans lt
  apply of_edit G.free keep (flat G).1 _ (fun i => ((flat G).2 i).ge)
  rw [total,cost,cost,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [lt]

end
end LeanCH.DirectCapstone.VertexExchange

import checkpoints.direct_capstone.DirectCH.PaymentBlocks
import checkpoints.direct_capstone.DirectCH.PeriodStrong

/-! # A price-independent distribution on the stationary counterexamples -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SharedPayment
open Finset
open scoped Classical
noncomputable section

open PeriodFour

variable {t : ℕ}

private lemma bands {i j : Vertex t} :
    band 2 i j ↔ graph t i j ∨ second (graph t) i j := by
  have dis : Disjoint (outN (graph t) i) (ResidualFlow.secondOutN (graph t) i) :=
    disjoint_left.mpr fun _ h k => (ResidualFlow.mem_secondOutN.mp k).2.1 (mem_outN.mp h)
  have eq : outN (graph t) i ∪ ResidualFlow.secondOutN (graph t) i = outN (band 2) i := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      rcases mem_union.mp hy with h|h
      · exact mem_outN.mpr (wider (mem_outN.mp h))
      obtain ⟨_,_,z,a,b⟩ := ResidualFlow.mem_secondOutN.mp h
      exact mem_outN.mpr (two a b)
    rw [card_union_of_disjoint dis,second_exact]
  rw [← mem_outN (adj := band 2) (u := i) (v := j),← eq,mem_union,mem_outN,ResidualFlow.mem_secondOutN]
  rfl

private def rate (t : ℕ) (i : Fin 4) := (1 : ℝ) / (12*t+4) / width i

/-- Every slot receives the same total mass regardless of its width. -/
def slotLaw (t : ℕ) (v : Vertex t) := rate t (kind v)

private lemma flat (t : ℕ) (i : Fin 4) :
    sizeSum (rate t) i = 1 / ((12:ℝ)*t+4) := by
  have pos : (0 : ℝ) < width i :=
    by exact_mod_cast (show 0 < width i from lt_of_le_of_lt (Nat.zero_le _) (widths i))
  unfold sizeSum rate
  rw [mul_div_cancel₀ _ pos.ne']

theorem slot_law (t : ℕ) : Law (slotLaw t) := by
  refine ⟨fun i => by unfold slotLaw rate; positivity,?_⟩
  unfold slotLaw
  rw [sum_by_type]
  unfold period
  simp only [flat]
  push_cast
  field_simp
  ring

private lemma flat_count (rev : Bool) {m : ℕ} (hm : m ≤ 2) (x : Vertex t) :
    (∑ y, if link rev m x y then slotLaw t y else 0) =
      m * ((inner (kind x) : ℝ) * slotLaw t x + (4*t+1) / (12*t+4 : ℝ)) := by
  unfold slotLaw
  rw [link_sum rev hm]
  simp only [period,flat,sum_const,card_range,nsmul_eq_mul]
  push_cast
  ring

/-- Both transfers vanish in every column. No restriction on prices
is needed in this example. -/
theorem slot_columns (x : Vertex t) :
    col (drift (graph t)) (slotLaw t) x = 0 ∧ col (diff (graph t)) (slotLaw t) x = 0 := by
  have a := flat_count false (show 1 ≤ 2 by decide) x
  have b := flat_count true (show 1 ≤ 2 by decide) x
  have c := flat_count true (le_refl 2) x
  simp only [link,Bool.false_eq_true,ite_false,ite_true, Nat.cast_one,one_mul,
    Nat.cast_ofNat] at a b c
  have expand (y : Vertex t) (_ : y ∈ univ) :
      (if band 2 y x then slotLaw t y else 0) =
      (if graph t y x then slotLaw t y else 0) +
      (if second (graph t) y x then slotLaw t y else 0) := by
    simp only [bands]
    by_cases e : graph t y x <;> simp [e,second]
  rw [sum_congr rfl expand,sum_add_distrib] at c
  unfold col drift diff
  simp only [mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib]
  unfold graph at *
  constructor <;> linarith only [a,b,c]

theorem slot_margin (t : ℕ) (w : Vertex t → ℝ) :
    margin (graph t) (slotLaw t) w = 0 := by
  simp [margin,fun j : Vertex t => (slot_columns j).1,fun j : Vertex t => (slot_columns j).2]

theorem slot_exact (t : ℕ) (w x : Vertex t → ℝ) :
    ∑ i, slotLaw t i * score (graph t) w x i = 0 := by
  rw [interchange]
  simp [fun j : Vertex t => (slot_columns j).1,fun j : Vertex t => (slot_columns j).2]

/-- This covers the full order range of the stationary counterexamples,
including arbitrary signed changes of the target prices. -/
theorem slot_separation (ht : 2 ≤ t) :
    (∀ p, ResidualFlow.IsStationary (graph t) (28*t+8) p →
      ¬ ResidualFlow.TargetC (graph t) (28*t+8) p) ∧
    ∃ p, Law p ∧ ∀ w x, ∑ i, p i * score (graph t) w x i = 0 :=
  ⟨stationary_fails ht,slotLaw t,slot_law t,slot_exact t⟩

/-- Each slot may contain arbitrary further blocks, and only the
weighted total of all internal margins needs to be nonnegative. -/
theorem slot_order {V : Vertex t → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {C : Sigma V → Sigma V → Prop} [DecidableRel C] (free : IsQFree C 3)
    {H : ∀ i, V i → V i → Prop} (blocks : Blocks C (graph t) H)
    {q : ∀ i, V i → ℝ} (hq : ∀ i, Law (q i))
    (ok : 0 ≤ ∑ i, slotLaw t i * margin (H i) (q i) (fun _ => 1))
    {r : ℕ} (deg : ∀ v, r ≤ (outN C v).card) : 3 * r < Fintype.card (Sigma V) := by
  refine blocks.order_of_total free (slot_law t) hq ?_ deg
  rwa [slot_margin,zero_add]

end
end LeanCH.DirectCapstone.SharedPayment

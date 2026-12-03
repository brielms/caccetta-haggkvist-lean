import OAI.Combinatorics.SecondNeighborhood.Main
import LeanCH.CHWeightSeparation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Convert

namespace CH.CompromiseGeneric.WeightedSeymour
open scoped Classical BigOperators

/-- Adapted from the CH corpus NaturalWeightedSupport proof. Weighted Seymour with the positive-support witness retained from the
multiplicity construction. Positive mass is required and the selected vertex
has positive weight. This permits adaptive weights supported on changed rows;
it does not require or construct an altered endpoint. -/
theorem exists_goodVertex {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (r : V→V→Prop) (loopless : ∀v,¬r v v)
    (asymmetric : ∀{u v},r u v→¬r v u) (weight : V→Nat)
    (present : ∃v,0<weight v) :
    ∃v,0<weight v ∧ (∑u∈(Finset.univ : Finset V).filter (r v),weight u)≤
      ∑u∈(Finset.univ : Finset V).filter (fun u =>
        u≠v ∧ ¬r v u ∧ ∃m,r v m ∧ r m u),weight u := by
  classical
  obtain ⟨v,positive⟩ := present
  let : Nonempty (Σu : V,Fin (weight u)) := ⟨⟨v,⟨0,positive⟩⟩⟩
  let edge := fun x y : (Σu : V,Fin (weight u)) => r x.1 y.1
  have noLoop (x : (Σu : V,Fin (weight u))) : ¬edge x x := loopless x.1
  have noDigon {x y : (Σu : V,Fin (weight u))} (xy : edge x y) : ¬edge y x := asymmetric xy
  obtain ⟨x,gain⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex edge ⟨noLoop,noDigon⟩
  have count (p : V→Prop) :
      ((Finset.univ : Finset (Σu : V,Fin (weight u))).filter (fun y => p y.1)).card=
        ∑u∈(Finset.univ : Finset V).filter p,weight u := by
    rw [Finset.sum_filter]
    calc
      _ = ∑y : (Σu : V,Fin (weight u)),if p y.1 then (1:Nat) else 0 := by
        simp only [Finset.sum_boole,Nat.cast_id]
      _ = ∑u : V,∑_i : Fin (weight u),if p u then (1:Nat) else 0 := by
        exact Fintype.sum_sigma (fun y : (Σu : V,Fin (weight u)) =>
          if p y.1 then (1:Nat) else 0)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases h : p u <;> simp [h]
  let second := fun u : V => u≠x.1 ∧ ¬r x.1 u ∧ ∃m,r x.1 m ∧ r m u
  have subset :
      ((Finset.univ : Finset (Σu : V,Fin (weight u))).filter (fun y =>
        y≠x ∧ ¬edge x y ∧ ∃m,edge x m ∧ edge m y))⊆
      Finset.univ.filter (fun y => second y.1) := by
    intro y member
    obtain ⟨_,notEdge,m,first,last⟩ := (Finset.mem_filter.mp member).2
    have different : y.1≠x.1 := by
      intro equal
      exact asymmetric first (by simpa only [edge,equal] using last)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,different,notEdge,m.1,first,last⟩
  have upper := Finset.card_le_card subset
  have firstCount : ((Finset.univ : Finset (Σu : V,Fin (weight u))).filter (edge x)).card=
      ∑u∈(Finset.univ : Finset V).filter (r x.1),weight u := by
    simpa only [edge] using count (r x.1)
  refine ⟨x.1,Nat.zero_lt_of_lt x.2.isLt,?_⟩
  calc
    _ = ((Finset.univ : Finset (Σu : V,Fin (weight u))).filter (edge x)).card := firstCount.symm
    _ ≤ _ := by simpa only [OAI.SeymourSecondNeighborhood.GoodVertex, OAI.SeymourSecondNeighborhood.firstNeighbors, OAI.SeymourSecondNeighborhood.secondNeighbors] using gain
    _ ≤ _ := upper
    _ = _ := by
      have h := count second
      convert h using 1 <;> congr 1 <;> ext y <;> simp [second]

open Finset CH.CompromiseSeven CH.CompromiseWeighted

/-- A supported witness comparing two subset sums passes from integral multiplicities
to nonnegative real weights for any two finite set systems. -/
theorem real_of_natural {V : Type*} [Fintype V] (F G : V → Finset V)
    (integral : ∀ μ : V → ℕ, (∃ v, 0<μ v) →
      ∃ v, 0<μ v ∧ ∑ u∈F v, μ u ≤ ∑ u∈G v, μ u)
    (w : V → ℝ) (nonneg : ∀ v, 0≤w v) (live : ∃ v, 0<w v) :
    ∃ v, 0<w v ∧ ∑ u∈F v, w u ≤ ∑ u∈G v, w u := by
  classical
  by_contra! bad
  obtain ⟨a,ha⟩ := live
  let gap := fun v => (∑ u∈F v, w u) - ∑ u∈G v, w u
  let S := univ.filter (fun v => 0<w v)
  have mem (v : V) : v∈S ↔ 0<w v := by simp [S]
  obtain ⟨b,hb,least⟩ := S.exists_min_image gap ⟨a,(mem a).mpr ha⟩
  let δ := min (w a) (gap b)
  have pos : 0<δ := lt_min ha (sub_pos.mpr (bad b ((mem b).mp hb)))
  obtain ⟨K,hK⟩ := exists_nat_gt (((Fintype.card V : ℝ)+1)/δ)
  have scale := (div_lt_iff₀ pos).mp hK
  let μ := fun v => ⌊(K : ℝ)*w v⌋₊
  have bounds (v : V) : (μ v : ℝ) ≤ K*w v := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (nonneg v))
  have near (v : V) : (K:ℝ)*w v ≤ (μ v:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have at_a : (K:ℝ)*δ ≤ K*w a := mul_le_mul_of_nonneg_left (min_le_left ..) (Nat.cast_nonneg _)
  have present : 0<μ a := by
    by_contra! zero
    have z : μ a=0 := Nat.eq_zero_of_le_zero zero
    have l := near a
    rw [z,Nat.cast_zero] at l
    linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card V)]
  obtain ⟨v,hv,gain⟩ := integral μ ⟨a,present⟩
  have positive : 0<w v := by
    by_contra! nonpos
    have z := le_antisymm nonpos (nonneg v)
    have hi := bounds v
    simpa [z] using (lt_of_lt_of_le (by exact_mod_cast hv : (0:ℝ)<μ v) hi)
  have gap_le : δ≤gap v := (min_le_right ..).trans (least v ((mem v).mpr positive))
  have large := mul_le_mul_of_nonneg_left gap_le (Nat.cast_nonneg (α:=ℝ) K)
  have hf := sum_le_sum (s:=F v) (fun u _ => near u)
  have hg := sum_le_sum (s:=G v) (fun u _ => bounds u)
  have hg' : (∑ u∈F v, (μ u:ℝ)) ≤ ∑ u∈G v, (μ u:ℝ) := by exact_mod_cast gain
  simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at hf hg
  have size : ((F v).card:ℝ)≤Fintype.card V := by exact_mod_cast card_le_univ (F v)
  dsimp only [gap] at large
  linarith only [scale,large,hf,hg,hg',size,mul_sub (K:ℝ) (∑ u∈F v,w u) (∑ u∈G v,w u)]

theorem real_good {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (A : V → V → Prop) [DecidableRel A] (di : ∀ u v, A u v → ¬A v u)
    (w : V → ℝ) (nonneg : ∀ v, 0≤w v) (live : ∃ v, 0<w v) :
    ∃ v, 0<w v ∧ outWeight A w v ≤ secondWeight A w v := by
  classical
  apply real_of_natural (outN A) (second A) _ w nonneg live
  intro μ present
  obtain ⟨v,hv,bound⟩ := exists_goodVertex A (fun v h => di v v h h) (fun {u v} => di u v) μ present
  refine ⟨v,hv,?_⟩
  convert bound using 2 <;> ext u <;> simp

theorem separated_order {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] (A : V → V → Prop)
    [DecidableRel A] (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v z, A u v → A v z → ¬A z u)
    (deleted : CH.LinearProgram.DeletedLP A) (reverse : CH.LinearProgram.DeletedLP (fun a b => A b a))
    (w p : V → ℝ) (hw : w∈CH.CompromiseGame.simplex) (hp : p∈CH.CompromiseGame.simplex) (t : ℝ)
    (row : ∀ v, w v+3*outWeight A w v=t) (col : ∀ v, p v+3*inWeight A p v=t) :
    ((Fintype.card V:ℝ)+2)*(t-1)≤2 := by
  have live : ∃ v, 0<w v := by
    by_contra! zero
    have total := sum_eq_zero (s:=(univ:Finset V)) (fun v _ => (zero v).antisymm (hw.1 v))
    linarith [hw.2]
  obtain ⟨v,_,good⟩ := real_good A di w hw.1 live
  exact CH.WeightSeparation.strengthened_order_bound A di tri deleted reverse w p hw hp t row col ⟨v,good⟩

end CH.CompromiseGeneric.WeightedSeymour

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.exists_goodVertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.exists_goodVertex

/-- info: 'CH.CompromiseGeneric.WeightedSeymour.separated_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.WeightedSeymour.separated_order

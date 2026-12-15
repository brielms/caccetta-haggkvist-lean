import checkpoints.direct_capstone.DirectCH.Q3ClosureCore
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # Choosing the stationary threshold after seeing the graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryLevel
open Finset
open scoped Classical
noncomputable section

open ResidualFlow

variable {V : Type*} [Fintype V] {p f : V → ℝ}

/-- A tie in the potential never splits the selected vertices. -/
def Pays (p f : V → ℝ) : Prop :=
  ∃ u, 0 ≤ ∑ i ∈ univ.filter (fun i => p u ≤ p i), f i

/-- Any nonnegative increasing transform can certify the existence of
a single paying level. Subtract the positive minimum on the support. -/
theorem of_transform {g : V → ℝ} (nn : ∀ i, 0 ≤ g i) (nz : ∃ i, 0 < g i)
    (mono : ∀ i j, p i ≤ p j → g i ≤ g j)
    (pay : 0 ≤ ∑ i, g i * f i) : Pays p f := by
  suffices ∀ S : Finset V, ∀ a : V → ℝ, S = univ.filter (fun i => 0 < a i) →
      S.Nonempty → (∀ i, 0 ≤ a i) → (∀ i j, p i ≤ p j → a i ≤ a j) →
      0 ≤ ∑ i, a i * f i → Pays p f by
    obtain ⟨i,hi⟩ := nz
    exact this _ g rfl ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ nn mono pay
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a eq ne ha inc ok
    have mem (i) : i ∈ S ↔ 0 < a i := by rw [eq]; simp
    obtain ⟨u,hu,least⟩ := exists_min_image S p ne
    have pu := (mem u).mp hu
    have cut : univ.filter (fun i => p u ≤ p i) = S := by
      ext i
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun h => (mem i).mpr (pu.trans_le (inc u i h)),least i⟩
    by_cases win : 0 ≤ ∑ i ∈ S, f i
    · exact ⟨u,by rw [cut]; exact win⟩
    let b (i : V) := max 0 (a i - a u)
    let T := univ.filter (fun i => 0 < b i)
    have dec : T ⊂ S := by
      have sub : T ⊆ S := by
        intro i hi
        have h : 0 < max 0 (a i - a u) := (mem_filter.mp hi).2
        exact (mem i).mpr (pu.trans (sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))))
      exact (ssubset_iff_of_subset sub).mpr ⟨u,hu,by simp [T,b]⟩
    have row (i) (_ : i ∈ univ) : b i * f i =
        a i * f i - a u * (if i ∈ S then f i else 0) := by
      by_cases hi : i ∈ S
      · rw [ite_eq_left hi,show b i = a i - a u from
          max_eq_right (sub_nonneg.mpr (inc u i (least i hi))),sub_mul]
      have az := le_antisymm (not_lt.mp (mt (mem i).mpr hi)) (ha i)
      simp [b,az,hi,pu.le]
    have pos : 0 < ∑ i, b i * f i := by
      rw [sum_congr rfl row,sum_sub_distrib,← mul_sum,← sum_filter,filter_mem_eq_inter,univ_inter]
      exact sub_pos.mpr ((mul_neg_of_pos_of_neg pu (not_le.mp win)).trans_le ok)
    have live : T.Nonempty := by
      by_contra fail
      have all (i) : b i = 0 := le_antisymm
        (not_lt.mp fun h => fail ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩) (le_max_left _ _)
      simp [all] at pos
    exact ih T dec b rfl live (fun _ => le_max_left _ _)
      (fun i j h => max_le_max le_rfl (sub_le_sub (inc i j h) le_rfl)) pos.le

theorem iff_transform :
    Pays p f ↔ ∃ g : V → ℝ, (∀ i, 0 ≤ g i) ∧ (∃ i, 0 < g i) ∧
      (∀ i j, p i ≤ p j → g i ≤ g j) ∧ 0 ≤ ∑ i, g i * f i := by
  constructor
  · rintro ⟨u,h⟩
    refine ⟨fun i => if p u ≤ p i then 1 else 0,fun _ => by dsimp only; split <;> norm_num,
      ⟨u,by simp⟩,?_,?_⟩
    · intro i j le
      dsimp only
      split_ifs <;> linarith
    simpa [sum_filter,ite_mul] using h
  rintro ⟨g,nn,nz,inc,ok⟩
  exact of_transform nn nz inc ok

section
variable [DecidableEq V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}

def surplus (D : V → V → Prop) [DecidableRel D] (r : ℕ) (i : V) :=
  ((inN D i).card : ℝ) + (ResidualFlow.secondOutN D i).card - 2 * r

theorem of_target (st : IsStationary D r p) (old : TargetC D r p) :
    Pays p (surplus D r) := by
  have nz : ∃ i, 0 < p i := by
    by_contra! bad
    have zero : ∀ i, p i = 0 := fun i => le_antisymm (bad i) (st.1 i)
    have := st.2.1
    simp [zero] at this
  apply of_transform st.1 nz (fun _ _ h => h)
  simp only [surplus, mul_sub, sum_sub_distrib, ← sum_mul, st.2.1, one_mul]
  exact sub_nonneg.mpr old

theorem order (free : IsQFree D 3) (reg : IsOutRegular D r)
    (win : Pays p (surplus D r)) : 3 * r < Fintype.card V := by
  by_contra! small
  obtain ⟨u,ok⟩ := win
  have neg (i : V) : surplus D r i < 0 := by
    have h := card_four_layers_le_of_isQFree3 free i
    rw [reg i] at h
    unfold surplus
    rw [sub_neg]
    exact_mod_cast (show (inN D i).card + (ResidualFlow.secondOutN D i).card < 2 * r by omega)
  exact ok.not_gt (sum_neg (fun i _ => neg i) ⟨u,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩)
end

end
end LeanCH.DirectCapstone.StationaryLevel

namespace LeanCH.DirectCapstone
open Finset StationaryLevel Q3ClosureCore ResidualFlow

/-- The strongest version only needs a paying level on first failures.
The level may depend on the stationary distribution and the graph. -/
theorem literal_CH3_of_stationary_level
    (test : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D], Fintype.card V ≤ 3 * r → IsQFree D 3 → IsOutRegular D r →
        IsStronglyConnected D →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card) →
        ∀ p, IsStationary D r p → Pays p (surplus D r)) :
    CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn hr small loop deg
  have close : ∀ (n r : ℕ) (G : CH.Digraph), 0 < n → 0 < r → n ≤ 3 * r →
      CH.Loopless G n → CH.MinOutdegreeAtLeast G n r →
      CH.HasDirectedCycleAtMost G n (CH.ceilDiv n r) := by
    apply literal_CH3_of_poisson_core_3r
    intro k hk V _ _ _ D _ size hf reg sc child p st
    exact False.elim ((StationaryLevel.order hf reg
      (test k hk V D size hf reg sc child p st)).not_ge size)
  obtain ⟨vs,cyc,len⟩ := close n r G hn hr small loop deg
  refine ⟨vs,cyc,len.trans ?_⟩
  unfold CH.ceilDiv
  exact (Nat.div_le_iff_le_mul_add_pred hr).mpr (by omega)

end LeanCH.DirectCapstone

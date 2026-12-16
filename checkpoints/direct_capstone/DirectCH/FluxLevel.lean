import checkpoints.direct_capstone.DirectCH.FluxBound
import checkpoints.direct_capstone.DirectCH.StationaryLevel

/-! # Stationary levels restricted to one incoming neighborhood -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryFlux
open Finset
open scoped Classical
noncomputable section

open ResidualFlow StationaryLevel
variable {V : Type*} [Fintype V] {D : V → V → Prop} [DecidableRel D] {r : ℕ}
    {f p y : V → ℝ} {H T : Finset V}

/-- Retain exactly one upper level among the predecessors of one vertex.
The threshold is shared by all the predecessors and does not split ties. -/
def LocalPays (D : V → V → Prop) [DecidableRel D] (p f : V → ℝ) : Prop :=
  ∃ (b : ℝ) (j : V), ((inN D j).filter fun i => b < p i).Nonempty ∧
    0 ≤ ∑ i ∈ (inN D j).filter (fun i => b < p i), f i

/-- A price on targets gives an actual single target, even if some targets
are outside the level and some incoming neighborhoods miss it entirely. -/
theorem local_of_price {b : ℝ} (level : H = univ.filter fun i => b < p i)
    (nn : ∀ j ∈ T, 0 ≤ y j) (nz : 0 < ∑ i ∈ H, loadOn D T y i)
    (pay : 0 ≤ ∑ i ∈ H, f i * loadOn D T y i) : LocalPays D p f := by
  have col (v : V → ℝ) (j : V) : loadOn (revAdj D) H v j =
      ∑ i ∈ (inN D j).filter (fun i => b < p i), v i := by
    change (∑ i ∈ H, if D i j then v i else 0) = _
    rw [← sum_filter,level,inN,filter_filter,filter_filter]
    simp only [and_comm]
  rw [← transfer] at pay
  have z : 0 < ∑ j ∈ T, loadOn (revAdj D) H (fun _ => 1) j * y j := by
    rw [transfer]
    simpa using nz
  obtain ⟨j,hj,pos⟩ : ∃ j ∈ T, 0 < loadOn (revAdj D) H (fun _ => 1) j * y j := by
    by_contra! h
    exact z.not_ge (sum_nonpos h)
  by_contra fail
  have nonpos (k) (hk : k ∈ T) :
      loadOn (revAdj D) H f k * y k ≤ 0 := by
    rw [col]
    apply mul_nonpos_of_nonpos_of_nonneg _ (nn _ hk)
    rcases ((inN D k).filter (fun i => b < p i)).eq_empty_or_nonempty with e | ne
    · simp [e]
    exact (not_le.mp fun h => fail ⟨b,k,ne,h⟩).le
  have yp := pos_of_mul_pos_left pos (nn _ hj)
  have jp := pos_of_mul_pos_right pos yp.le
  have live : ((inN D j).filter fun i => b < p i).Nonempty := by
    rw [col] at yp
    exact nonempty_of_ne_empty (fun h => by simp [h] at yp)
  have neg : loadOn (revAdj D) H f j * y j < 0 := by
    rw [col]
    exact mul_neg_of_neg_of_pos (not_le.mp fun h => fail ⟨b,j,live,h⟩) jp
  exact pay.not_gt (sum_neg' nonpos ⟨j,hj,neg⟩)

/-- Take unit target prices on the same level. -/
theorem local_of_internal {b : ℝ} (level : H = univ.filter fun i => b < p i)
    (nz : 0 < ∑ i ∈ H, ((H.filter (D i)).card : ℝ))
    (pay : 0 ≤ ∑ i ∈ H, f i * ((H.filter (D i)).card : ℝ)) : LocalPays D p f := by
  refine local_of_price (D := D) (T := H) (y := fun _ => 1) level
    (fun _ _ => zero_le_one) ?_ ?_
  · simpa [loadOn,← sum_filter] using nz
  · simpa [loadOn,← sum_filter] using pay

/-- A paying global level is enough by using all targets. -/
theorem local_of_global (reg : IsOutRegular D r) (hr : 0 < r)
    (win : Pays p f) : LocalPays D p f := by
  obtain ⟨u,ok⟩ := win
  let H := univ.filter fun i => p u ≤ p i
  obtain ⟨b,hb⟩ : ∃ b : ℝ, H = univ.filter fun i => b < p i := by
    let L := univ.filter fun i => p i < p u
    rcases L.eq_empty_or_nonempty with e | live
    · refine ⟨p u - 1,?_⟩
      ext i
      have h : p u ≤ p i := le_of_not_gt fun hi =>
        notMem_empty i (e ▸ (show i ∈ L from mem_filter.mpr ⟨mem_univ _,hi⟩) : i ∈ (∅ : Finset V))
      simp [H,h,show p u - 1 < p i by linarith]
    obtain ⟨i,hi,best⟩ := exists_max_image L p live
    refine ⟨p i,?_⟩
    ext j
    simp only [H,mem_filter,mem_univ,true_and]
    exact ⟨(mem_filter.mp hi).2.trans_le,fun h =>
      le_of_not_gt fun lt => h.not_ge (best j (mem_filter.mpr ⟨mem_univ _,lt⟩))⟩
  have row (i : V) : loadOn D univ (fun _ => 1) i = r := by
    rw [loadOn,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact congrArg Nat.cast (reg i)
  have rp : 0 < (r : ℝ) := by exact_mod_cast hr
  refine local_of_price (D := D) (y := fun _ => 1) (T := univ) hb
    (fun _ _ => zero_le_one) ?_ ?_
  · exact sum_pos (fun i _ => rp.trans_eq (row i).symm)
      ⟨u,mem_filter.mpr ⟨mem_univ _,le_rfl⟩⟩
  · simp only [row,← sum_mul]
    exact mul_nonneg ok rp.le

variable [DecidableEq V]

theorem order (free : IsQFree D 3) (reg : IsOutRegular D r)
    (win : LocalPays D p (surplus D r)) : 3 * r < Fintype.card V := by
  by_contra! small
  obtain ⟨b,j,live,ok⟩ := win
  have neg (i : V) : surplus D r i < 0 := by
    have h := card_four_layers_le_of_isQFree3 free i
    rw [reg i] at h
    unfold surplus
    rw [sub_neg]
    exact_mod_cast (show (inN D i).card + (ResidualFlow.secondOutN D i).card < 2 * r by omega)
  exact ok.not_gt (sum_neg (fun i _ => neg i) live)

end
end LeanCH.DirectCapstone.StationaryFlux

namespace LeanCH.DirectCapstone
open Finset Q3ClosureCore StationaryFlux StationaryLevel ResidualFlow

/-- One stationary threshold on the incoming neighborhood of one vertex
suffices, only in a first failure of CH(3). -/
theorem literal_CH3_of_stationary_head
    (test : ∀ (r : ℕ), 0 < r →
      ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (D : V → V → Prop)
        [DecidableRel D], Fintype.card V ≤ 3 * r → IsQFree D 3 → IsOutRegular D r →
        IsStronglyConnected D →
        (∀ X : Finset V, X.Nonempty → X.card < Fintype.card V →
          ∃ y ∈ X, 3 * (outN D y ∩ X).card + 1 ≤ X.card) →
        ∀ p, IsStationary D r p → LocalPays D p (surplus D r)) :
    CaccettaHaggkvistFixedQ 3 := by
  refine literal_CH3_of_stationary_level fun r hr V _ _ _ D _ small free reg strong prior p st => ?_
  exact (small.not_gt (StationaryFlux.order free reg
    (test r hr V D small free reg strong prior p st))).elim

end LeanCH.DirectCapstone

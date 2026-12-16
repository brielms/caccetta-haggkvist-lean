import checkpoints.direct_capstone.DirectCH.FluxPeel

/-! # A quantitative stationary cut bound for 3-free graphs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.StationaryFlux
open Finset
open scoped Classical
noncomputable section

open ResidualFlow
variable {V : Type*} {D : V → V → Prop} [DecidableRel D] {S : Finset V}
    {p y : V → ℝ} {r : ℕ}

private lemma cauchy (w : V → ℝ) (S : Finset V) :
    (∑ i ∈ S, w i) ^ 2 ≤ S.card * ∑ i ∈ S, w i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) w

/-- Use the same top r coordinates to bound every row and to pay
for a second copy of the squared mass on the remaining coordinates. -/
private lemma top_rows [Fintype V] (reg : IsOutRegular D r)
    (sz : 2 * S.card ≤ 3 * r) (nn : ∀ i, 0 ≤ y i) :
    ∃ B : ℝ, 0 ≤ B ∧ B ≤ (∑ i ∈ S, y i) ∧ (∀ i ∈ S, loadOn D S y i ≤ B) ∧
      (B = 0 → (∑ i ∈ S, y i) = 0) ∧ B ^ 2 + 2 * ((∑ i ∈ S, y i) - B) ^ 2 ≤ r * ∑ i ∈ S, y i ^ 2 := by
  let k := min r S.card
  have ks : k ≤ S.card := min_le_right _ _
  obtain ⟨T,hT,best⟩ := exists_max_image (S.powersetCard k) (fun U => ∑ j ∈ U, y j)
    (powersetCard_nonempty.mpr ks)
  obtain ⟨ts,tk⟩ := mem_powersetCard.mp hT
  refine ⟨∑ j ∈ T, y j, sum_nonneg (fun i _ => nn i),
    sum_le_sum_of_subset_of_nonneg ts (fun i _ _ => nn i),?_,?_,?_⟩
  · intro i _
    let J := S.filter (D i)
    have js : J ⊆ S := filter_subset _ _
    have jo : J ⊆ outN D i := fun j hj => mem_outN.mpr (mem_filter.mp hj).2
    have jk : J.card ≤ k := le_min ((card_le_card jo).trans_eq (reg i)) (card_le_card js)
    obtain ⟨U,ju,us,uk⟩ := exists_subsuperset_card_eq js jk ks
    rw [loadOn,← sum_filter]
    exact (sum_le_sum_of_subset_of_nonneg ju (fun j _ _ => nn j)).trans
      (best U (mem_powersetCard.mpr ⟨us,uk⟩))
  · intro zero
    apply sum_eq_zero
    intro i hi
    have hr : 1 ≤ k := le_min
      (by have := card_pos.mpr (show S.Nonempty from ⟨i,hi⟩); omega)
      (card_pos.mpr ⟨i,hi⟩)
    obtain ⟨U,sub,us,uk⟩ := exists_subsuperset_card_eq (singleton_subset_iff.mpr hi)
      (by simpa using hr : ({i} : Finset V).card ≤ k) ks
    have u := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => nn j)
    rw [sum_singleton] at u
    exact le_antisymm ((u.trans (best U (mem_powersetCard.mpr ⟨us,uk⟩))).trans_eq zero) (nn i)
  · have tl : (T.card : ℝ) ≤ r := by exact_mod_cast tk.le.trans (min_le_left r S.card)
    have cl : 2 * ((S \ T).card : ℝ) ≤ r := by
      exact_mod_cast show 2 * (S \ T).card ≤ r from by
        rw [card_sdiff_of_subset ts,tk]
        unfold k
        omega
    have h := (cauchy y T).trans (mul_le_mul_of_nonneg_right tl
      (sum_nonneg fun j _ => sq_nonneg (y j)))
    have l := mul_le_mul_of_nonneg_right cl (sum_nonneg (s := S \ T) fun j _ => sq_nonneg (y j))
    rw [show (∑ j ∈ S, y j) - ∑ j ∈ T, y j = ∑ j ∈ S \ T, y j by
      linarith only [sum_sdiff (f := y) ts],← sum_sdiff (f := fun j => y j ^ 2) ts, mul_add]
    linarith only [h,l,cauchy y (S \ T)]

/-- Interchange the source and target of the summation. -/
lemma transfer (D : V → V → Prop) [DecidableRel D] (S T : Finset V) (x y : V → ℝ) :
    (∑ j ∈ T, loadOn (revAdj D) S x j * y j) =
      ∑ i ∈ S, x i * loadOn D T y i := by
  change (∑ j ∈ T, (∑ i ∈ S, if D i j then x i else 0) * y j) = _
  simp only [loadOn,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

/-- The same bound B controls the largest row and gives a lower
bound on the difference between r times the squared norm and internal
arc mass. Keeping this difference will permit individual row prices. -/
theorem reserve [Fintype V] (free : IsQFree D 3) (reg : IsOutRegular D r)
    (sz : 2 * S.card ≤ 3 * r) (nn : ∀ i, 0 ≤ y i) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ i ∈ S, loadOn D S y i ≤ B) ∧
      (B = 0 → (∑ i ∈ S, y i) = 0) ∧
      B * (∑ i ∈ S, y i) ≤ 4 * (r * (∑ i ∈ S, y i ^ 2) -
        ∑ i ∈ S, y i * loadOn D S y i) := by
  obtain ⟨B,bn,le,cap,bz,cost⟩ := top_rows reg sz nn
  have peel := internal_energy free nn bn le cap
  let Y := ∑ i ∈ S, y i
  have lower : 4 * B * Y + (2 * B - 5 * (Y - B)) ^ 2 + 3 * (Y - B) ^ 2 ≤
      16 * (r * (∑ i ∈ S, y i ^ 2) - ∑ i ∈ S, y i * loadOn D S y i) := by
    unfold Y
    linarith only [cost,peel]
  have bound : B * Y ≤ 4 * (r * (∑ i ∈ S, y i ^ 2) -
      ∑ i ∈ S, y i * loadOn D S y i) := by
    linarith only [lower,sq_nonneg (2 * B - 5 * (Y - B)),sq_nonneg (Y - B)]
  refine ⟨B,bn,cap,?_,bound⟩
  intro zero
  exact bz zero

/-- Unnormalized incoming mass of a cut. One step of the stationary walk
moves this mass divided by r into S, and the same amount out of S. -/
def enter [Fintype V] [DecidableEq V] (D : V → V → Prop) [DecidableRel D]
    (p : V → ℝ) (S : Finset V) : ℝ :=
  ∑ j ∈ S, loadOn (revAdj D) Sᶜ p j

variable [Fintype V] [DecidableEq V]

lemma arrivals (st : IsStationary D r p) (S : Finset V) (i : V) :
    loadOn (revAdj D) S p i + loadOn (revAdj D) Sᶜ p i = r * p i := by
  change (∑ j ∈ S, if D j i then p j else 0) +
    (∑ j ∈ Sᶜ, if D j i then p j else 0) = _
  rw [sum_add_sum_compl,← sum_filter]
  exact st.2.2 i

/-- Every cut of size at most 3r/2 receives at least one fifth of its
stationary mass from outside in one step. No positivity or connectivity
assumption on the stationary distribution or graph is required. -/
theorem fifth (free : IsQFree D 3) (reg : IsOutRegular D r) (st : IsStationary D r p)
    (sz : 2 * S.card ≤ 3 * r) : r * (∑ i ∈ S, p i) ≤ 5 * enter D p S := by
  let y := loadOn (revAdj D) S p
  let z := loadOn (revAdj D) Sᶜ p
  have nn (T : Finset V) (i : V) : 0 ≤ loadOn (revAdj D) T p i :=
    sum_nonneg fun j _ => by split <;> [exact st.1 j; exact le_rfl]
  have bal (i) : y i + z i = r * p i := arrivals st S i
  obtain ⟨B,bn,cap,bz,lower⟩ := reserve free reg sz (nn S)
  have upper : r * (∑ j ∈ S, y j ^ 2) ≤
      (∑ i ∈ S, y i * loadOn D S y i) + (∑ i ∈ S, z i) * B := by
    calc
      _ = r * ∑ j ∈ S, loadOn (revAdj D) S p j * y j := by simp [y,sq]
      _ = ∑ i ∈ S, (y i + z i) * loadOn D S y i := by
        rw [transfer,mul_sum]
        exact sum_congr rfl fun i _ => by rw [bal,mul_assoc]
      _ ≤ _ := by
        simp only [add_mul,sum_add_distrib,sum_mul]
        exact add_le_add le_rfl (sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (cap j hj) (nn Sᶜ j))
  have le : (∑ i ∈ S, y i) ≤ 4 * ∑ i ∈ S, z i := by
    rcases bn.eq_or_lt with eq | pos
    · rw [show (∑ i ∈ S, y i) = 0 from bz eq.symm]
      exact mul_nonneg (by norm_num) (sum_nonneg fun i _ => nn Sᶜ i)
    apply le_of_mul_le_mul_left _ pos
    change B * (∑ i ∈ S, y i) ≤ 4 * (r * (∑ i ∈ S, y i ^ 2) -
      ∑ i ∈ S, y i * loadOn D S y i) at lower
    linarith only [upper,lower]
  have total : (∑ i ∈ S, y i) + ∑ i ∈ S, z i = r * ∑ i ∈ S, p i := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => bal i
  rw [← total]
  change _ ≤ 5 * ∑ i ∈ S, z i
  linarith only [le]

end
end LeanCH.DirectCapstone.StationaryFlux

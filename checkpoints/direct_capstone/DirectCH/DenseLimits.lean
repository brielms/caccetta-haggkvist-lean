import checkpoints.direct_capstone.DirectCH.DenseForce
import checkpoints.direct_capstone.DirectCH.PathDegree

/-! # Density limits from the sizes and girths of the forced neighborhoods -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.RankOrder
open Finset UnitLoads
noncomputable section

open SeymourCuts
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {B : Finset V} {w : V → ℝ}

open PathPrune
variable {r u q : ℕ}

private lemma witness {S : Finset V} {d : ℕ}
    (hi : ∀ j ∈ S, d < (outN D j ∩ S).card) (x : S) :
    d + 1 ≤ (outN (fun i j : S => D i j) x).card := by
  refine (hi x x.property).trans_eq ?_
  symm
  apply card_bij (fun y _ => y.val)
  · intro y hy
    have a := mem_outN.mp hy
    exact mem_inter.mpr ⟨mem_outN.mpr a, y.property⟩
  · exact fun _ _ _ _ he => Subtype.ext he
  intro y hy
  exact ⟨⟨y, (mem_inter.mp hy).2⟩, mem_outN.mpr (show D x y from mem_outN.mp
    (mem_inter.mp hy).1), rfl⟩

/-- Each row pays for its own excess above r. The bound therefore
uses r even if a center has many more successors. -/
theorem limit (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (ne : B.Nonempty) (rate : Rate D B q)
    (parents : ∀ i ∈ B, u ≤ (inN D i \ B).card) :
    (B.card + 2 * r + u - (Fintype.card V + 171351 * (r - 1) / 500000))^2 ≤
      q * holesInside D B := by
  by_contra! dense
  obtain ⟨i, hi, live, large⟩ := force hf deg ne rate parents dense
  let T := outN D i \ B
  let _ : Nonempty T := live.to_subtype
  have pos := deg i
  have par := parents i hi
  have cap : T.card ≤ (outN D i).card := card_le_card sdiff_subset
  let d := 171351 * (r - 1) / 500000 + ((outN D i).card - r)
  have m (j) (hj : j ∈ T) : d < (outN D j ∩ T).card := by
    have h := large j hj
    unfold d T
    omega
  have bound := order_342702 (isQFree_subtype hf (· ∈ T)) (witness m)
  rw [Fintype.card_coe] at bound
  unfold d at bound
  omega

theorem rim_limit {k : ℕ} (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (ne : B.Nonempty) (rate : Rate D B q)
    (parents : ∀ i ∈ B, u ≤ (inN D i \ B).card) (hk : 0 < k)
    (avoid : ∀ i ∈ B, IsQFree (fun x y : ↥(outN D i \ B) => D x y) (k + 10)) :
    (B.card + 2 * r + u - (Fintype.card V + r / k)) ^ 2 ≤ q * holesInside D B := by
  by_contra! dense
  obtain ⟨i, hi, live, large⟩ := force hf deg ne rate parents dense
  let T := outN D i \ B
  let _ : Nonempty T := live.to_subtype
  have pos := deg i
  have par := parents i hi
  have cap : T.card ≤ (outN D i).card := card_le_card sdiff_subset
  let d := r / k + ((outN D i).card - r)
  have m (j) (hj : j ∈ T) : d < (outN D j ∩ T).card := by
    have h := large j hj
    unfold d T
    omega
  have bound := ShortCycle.order_add_ten (avoid i hi) (Nat.succ_pos d) (witness m)
  rw [Fintype.card_coe, Nat.add_mul] at bound
  have grow : (outN D i).card - r ≤ k * ((outN D i).card - r) :=
    Nat.le_mul_of_pos_left _ hk
  have next : r < k * (r / k + 1) := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hk]
    omega
  unfold d at bound
  rw [Nat.mul_succ, Nat.mul_add] at bound
  unfold T at cap
  rw [Nat.mul_add] at next
  omega

theorem feedback_limit [Nonempty V] (hf : IsQFree D 3) (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (rate : Rate D B q)
    (peel : Peel D (univ \ B) (fun _ => 0)) :
    (max 1 (B.card + 2 * r - Fintype.card V))^2 ≤ q * holesInside D B := by
  have nz := Fintype.card_pos (α := V)
  have hr : 0 < r := by omega
  have sink : B.card ≤ r → ∃ x, x ∉ B ∧ B = outN D x := by
    intro small
    have lt : r < Fintype.card V := by
      obtain ⟨v⟩ := ‹Nonempty V›
      exact (deg v).trans_lt (card_lt_univ_of_notMem
        (fun h => isQFree_irrefl (by decide) hf v (mem_outN.mp h)))
    have n : (univ \ B).Nonempty := sdiff_nonempty.mpr fun h => by
      have := card_le_card h
      rw [card_univ] at this
      omega
    obtain ⟨x, hx, low⟩ := peel _ (by exact le_rfl) n
    have inc : outN D x ⊆ B := by
      intro i hi
      by_contra off
      have := card_pos.mpr (show (outN D x ∩ (univ \ B)).Nonempty from
        ⟨i, mem_inter.mpr ⟨hi, mem_sdiff.mpr ⟨mem_univ _, off⟩⟩⟩)
      exact this.not_ge low
    have eq := eq_of_subset_of_card_le inc (small.trans (deg x))
    exact ⟨x, (mem_sdiff.mp hx).2, eq.symm⟩
  have ne : B.Nonempty := by
    have br : r ≤ B.card := by
      by_contra! less
      obtain ⟨x, _, eq⟩ := sink less.le
      rw [eq] at less
      exact less.not_ge (deg x)
    exact card_pos.mp (hr.trans_le br)
  let u : ℕ := if B.card ≤ r then 1 else 0
  have parents (i) (hi : i ∈ B) : u ≤ (inN D i \ B).card := by
    unfold u
    split
    · next le =>
      obtain ⟨x, off, inc⟩ := sink le
      exact card_pos.mpr ⟨x, mem_sdiff.mpr ⟨mem_inN.mpr (mem_outN.mp (inc ▸ hi)), off⟩⟩
    exact Nat.zero_le _
  have big : max 1 (B.card + 2 * r - Fintype.card V) ≤
      B.card + 2 * r + u - (Fintype.card V + 0) := by
    by_cases h : B.card ≤ r
    · obtain ⟨x, _, e⟩ := sink h
      have eq : r ≤ B.card := e.symm ▸ deg x
      simp only [u, h, ↓reduceIte]
      omega
    omega
  by_contra! bad
  obtain ⟨i, _, live, all⟩ := force_core hf deg ne rate parents
    (bad.trans_le (Nat.pow_le_pow_left big 2))
  obtain ⟨j, hj, small⟩ := peel (outN D i \ B) (sdiff_subset_sdiff (subset_univ _) (by exact le_rfl)) live
  exact (all j hj).not_ge small

end
end LeanCH.DirectCapstone.RankOrder

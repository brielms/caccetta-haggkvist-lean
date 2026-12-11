import checkpoints.direct_capstone.DirectCH.ExteriorBeyond

/-! # Charging immediate cubic rows against singleton chains

A cubic row whose unique incoming chain has length zero overdraws its
length budget by one. If each such row determines a different chain
start with at least one spare unit, the total budget is respected.
The relation R packages the geometric information used to tell the
chain starts apart.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone.CycleExterior
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} {q : ℕ}

omit [Fintype V] [DecidableEq V] in
private theorem same_start (L : Finset V) (f : V → V)
    (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    {k : ℕ} {x u v : V}
    (hu : hasWalk (fun a b => b ∈ L ∧ D b a) k x u)
    (hv : hasWalk (fun a b => b ∈ L ∧ D b a) k x v) : u = v := by
  induction k generalizing x with
  | zero => exact (show x = u from hu).symm.trans hv
  | succ k ih =>
    obtain ⟨a, ⟨ha, eax⟩, wa⟩ := hu
    obtain ⟨b, ⟨_, ebx⟩, wb⟩ := hv
    have eq : b = a := col a ha b (by rwa [(row a ha x).mp eax])
    subst b
    exact ih wa wb

omit [Fintype V] in
private theorem chain_value (L : Finset V) (f : V → V)
    (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j) (d : V → ℕ)
    (zero : ∀ i ∉ L.image f, d i = 0)
    (step : ∀ i ∈ L, d (f i) = d i + 1)
    {k : ℕ} {x u : V} (hu : u ∉ L.image f)
    (walk : hasWalk (fun a b => b ∈ L ∧ D b a) k x u) : d x = k := by
  induction k generalizing x with
  | zero =>
    rw [show x = u from walk]
    exact zero u hu
  | succ k ih =>
    obtain ⟨a, ⟨ha, eax⟩, wa⟩ := walk
    rw [← (row a ha x).mp eax, step a ha, ih wa]

/-- Total excess is at most the number of singleton rows whenever each
uncharged cubic vertex selects a different chain with spare capacity. -/
theorem charge_chains [DecidableRel D] (hf : IsQFree D q)
    (L : Finset V) (mem : ∀ i, i ∈ L ↔ (outN D i).card ≤ 1) (f : V → V)
    (row : ∀ i ∈ L, ∀ j, D i j ↔ f i = j)
    (col : ∀ i ∈ L, ∀ j, D j (f i) → j = i)
    (hl : L.card ≤ q)
    (cap : ∀ x s k, s ∉ L.image f → k ≤ L.card →
      hasWalk (fun a b => b ∈ L ∧ D b a) k x s →
      (outN D x).card ≤ k + 2 + (if k = 0 then 1 else 0))
    (R : V → V → Prop) (inj : ∀ x y j, R x j → R y j → x = y)
    (save : ∀ x, x ∉ L.image f → (outN D x).card = 3 →
      ∃ j z n, R x j ∧ j ∉ L.image f ∧ z ∉ L ∧
        hasWalk (fun a b => b ∈ L ∧ D b a) n z j ∧ (outN D z).card ≤ n + 1) :
    (∑ x, ((outN D x).card - 2)) ≤ L.card := by
  classical
  obtain ⟨d, bound, zero, step, chains, total⟩ := chain_lengths hf L hl f row col
  let e (x : V) := (outN D x).card - 2
  let debt := Lᶜ.filter (fun x => d x < e x)
  let spare := Lᶜ.filter (fun x => e x < d x)
  have hcap (x : V) : e x ≤ d x + 1 ∧
      (d x < e x → x ∉ L.image f ∧ (outN D x).card = 3) := by
    obtain ⟨s, hs, w⟩ := chains x
    have hc := cap x s (d x) hs (bound x) w
    unfold e
    by_cases hz : d x = 0
    · rw [ite_eq_left hz] at hc
      rw [hz] at w
      have hx : x ∉ L.image f := fun h => hs ((show x = s from w) ▸ h)
      exact ⟨by omega, fun _ => ⟨hx, by omega⟩⟩
    rw [ite_eq_right hz] at hc
    omega
  choose root hn path using chains
  have transfer (x : V) (hx : x ∈ debt) : ∃ z ∈ spare, R x (root z) := by
    obtain ⟨outside, three⟩ := (hcap x).2 (mem_filter.mp hx).2
    obtain ⟨j, z, n, rx, hj, hz, walk, size⟩ := save x outside three
    have he : d z = n := chain_value L f row d zero step hj walk
    have hs : e z < d z := by
      have : 1 < (outN D z).card := lt_of_not_ge fun h => hz ((mem z).mpr h)
      unfold e
      omega
    refine ⟨z, mem_filter.mpr ⟨mem_compl.mpr hz, hs⟩, ?_⟩
    have hr : root z = j := same_start L f row col (path z) (by rwa [he])
    rwa [hr]
  have hsize : debt.card ≤ spare.card := by
    choose g hg hR using transfer
    exact card_le_card_of_injOn (fun x => if h : x ∈ debt then g x h else x)
      (by
        intro x hx
        simp only [dite_eq_left (show x ∈ debt from hx)]
        exact hg x hx)
      (by
        intro x hx y hy hxy
        simp only [dite_eq_left (show x ∈ debt from hx), dite_eq_left (show y ∈ debt from hy)] at hxy
        apply inj x y (root (g x hx)) (hR x hx)
        rw [hxy]
        exact hR y hy)
  have sums : (∑ x ∈ Lᶜ, e x) + spare.card ≤ (∑ x ∈ Lᶜ, d x) + debt.card := by
    unfold debt spare
    rw [card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_le_sum fun x _ => by have := (hcap x).1; split_ifs <;> omega
  have outside : (∑ x ∈ Lᶜ, e x) = ∑ x, e x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    exact Nat.sub_eq_zero_of_le (le_trans ((mem x).mp (notMem_compl.mp hx)) (by decide))
  change (∑ x, e x) ≤ L.card
  omega

end

end LeanCH.DirectCapstone.CycleExterior

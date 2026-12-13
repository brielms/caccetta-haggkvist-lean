import checkpoints.direct_capstone.DirectCH.PoolSpread

/-! # A global bound and a local test on the undirected graph of missing pairs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]


def allowance (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℝ :=
  room D x y z + adjustment D x y z + adjustment D y z x + adjustment D z x y

def BalancedPools (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x, ∀ y ∈ holes D x, ∀ z ∈ pool D x y,
    5 * widest D x y z + (extra D x y z).card ≤ 2 * combined D x y z + 3

variable {r : ℕ}

theorem global_bound [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r) :
    totalOn D (allowance D) + 2 * baseline (Fintype.card V) r ≤ 6 * (loss D r : ℝ) := by
  have u : totalOn D (allowance D) ≤ totalOn D (margin D) := by
    rw [totalOn_rows, totalOn_rows]
    exact sum_le_sum fun x _ => sum_le_sum fun _ hy =>
      sum_le_sum fun _ hz => room_le deg size hy hz
  have b : 3 * (forks D : ℝ) + baseline (Fintype.card V) r ≤
      triples D + 3 * (loss D r : ℝ) := by exact_mod_cast balance hf hr deg size
  linarith only [u, b, total_margin hf]

theorem regular_bound [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (reg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    totalOn D (allowance D) + 2 * baseline (Fintype.card V) r ≤ 0 := by
  simpa [loss, reg] using global_bound hf hr (fun i => (reg i).ge) size

lemma BalancedPools.nonneg (bal : BalancedPools D) : 0 ≤ totalOn D (room D) := by
  rw [totalOn_rows]
  refine sum_nonneg fun x _ => sum_nonneg fun y hy => sum_nonneg fun z hz => ?_
  have hp : 0 < (widest D x y z : ℝ) := by
    have a := card_pos.mpr (show (pool D x y).Nonempty from ⟨z, hz⟩)
    exact_mod_cast a.trans_le (le_max_left _ _ : (pool D x y).card ≤ widest D x y z)
  unfold room
  rw [sub_nonneg, le_div_iff₀ hp, le_sub_iff_add_le]
  exact_mod_cast bal x y hy z hz

theorem unbalanced [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (deg : ∀ i, r ≤ (outN D i).card) (size : Fintype.card V ≤ 3 * r)
    (good : 3 * loss D r < baseline (Fintype.card V) r) : ¬ BalancedPools D := by
  intro bal
  have u : totalOn D (room D) ≤ totalOn D (margin D) := by
    rw [totalOn_rows, totalOn_rows]
    exact sum_le_sum fun x _ => sum_le_sum fun _ hy =>
      sum_le_sum fun _ hz => basic_room_le deg size hy hz
  have b : 3 * (forks D : ℝ) < triples D := by
    exact_mod_cast (show 3 * forks D < triples D from by
      have := balance hf hr deg size
      omega)
  linarith only [u, b, total_margin hf, bal.nonneg]

theorem regular_unbalanced [Nonempty V] (hf : IsQFree D 3) (hr : 0 < r)
    (reg : ∀ i, (outN D i).card = r) (size : Fintype.card V ≤ 3 * r) :
    ¬ BalancedPools D := by
  apply unbalanced hf hr (fun i => (reg i).ge) size
  have hn := Fintype.card_pos (α := V)
  simp only [loss, reg, Nat.sub_self, zero_mul, sum_const_zero, mul_zero, baseline]
  positivity

end
end LeanCH.DirectCapstone.Forks

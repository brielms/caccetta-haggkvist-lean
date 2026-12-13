import checkpoints.direct_capstone.DirectCH.ForkLiteral

/-! # Dividing an independent triple among its three pairs -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.Forks
open Finset SeymourCuts
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

/-- The available amount above the incoming degree in a common pool
is h + g + 1 - b. Charge in quarters, using breakpoints at one and
two thirds of g + 3. -/
def coins (h b g : ℕ) : ℕ :=
  if h + g < b then 0
  else if 3 * h + 2 * g < 3 * b then 1
  else if 3 * h + g < 3 * b + 3 then 2
  else if h < b + 2 then 3
  else 4

lemma coins_cap (h b g : ℕ) : coins h b g ≤ 4 := by
  unfold coins
  split_ifs <;> decide

private lemma share {u v w a b c g : ℕ} (s : a + b + c ≤ u + v + w + 2 * g) :
    4 ≤ coins u a g + coins v b g + coins w c g := by
  unfold coins
  split_ifs <;> omega

def pay (D : V → V → Prop) [DecidableRel D] (x y z : V) : ℕ :=
  coins (core D x y).card (blind D x y z).card (extra D x y z).card

variable {r : ℕ}

/-- No bound on the number of extensions is needed for coverage. -/
theorem paid_in_full (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) (x y z : V) :
    4 ≤ pay D x y z + pay D y z x + pay D z x y := by
  unfold pay
  rw [← extra_rot D y z x, ← extra_rot D x y z]
  apply share
  have h := cover D x y z
  have a := deg x
  have b := deg y
  have c := deg z
  omega

def spent (D : V → V → Prop) [DecidableRel D] (x y : V) :=
  ∑ z ∈ pool D x y, pay D x y z

private def charge (D : V → V → Prop) [DecidableRel D] (x y z : V) :=
  if y ∈ holes D x ∧ z ∈ pool D x y then pay D x y z else 0

private lemma rotate {x y z : V} (h : y ∈ holes D x ∧ z ∈ pool D x y) :
    z ∈ holes D y ∧ x ∈ pool D y z := by
  have flip {u v : V} (g : v ∈ holes D u) : u ∈ holes D v := by
    obtain ⟨_, ne, a, b⟩ := mem_filter.mp g
    exact mem_filter.mpr ⟨mem_univ _, ne.symm, b, a⟩
  exact ⟨(mem_inter.mp h.2).2, mem_inter.mpr ⟨flip h.1, flip (mem_inter.mp h.2).1⟩⟩

theorem total_payment (deg : ∀ i, r ≤ (outN D i).card)
    (size : Fintype.card V ≤ 3 * r) :
    4 * triples D ≤ 3 * ∑ x, ∑ y ∈ holes D x, spent D x y := by
  have row (x y z) : 4 * tri D x y z ≤
      charge D x y z + charge D y z x + charge D z x y := by
    by_cases h : y ∈ holes D x ∧ z ∈ pool D x y
    · have h' := rotate h
      have h'' := rotate h'
      simp only [tri, charge, h, h', h'']
      exact paid_in_full deg size x y z
    simp only [tri, h, ↓reduceIte, mul_zero]
    exact Nat.zero_le _
  have eq : volume (charge D) = ∑ x, ∑ y ∈ holes D x, spent D x y := by
    unfold volume spent
    refine sum_congr rfl fun x _ => ?_
    rw [← univ_inter (holes D x), ← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : y ∈ holes D x
    · simp only [charge, h, true_and, ↓reduceIte]
      rw [← univ_inter (pool D x y), ← filter_mem_eq_inter, sum_filter]
      simp only [mem_filter, mem_univ, true_and]
    simp [charge, h]
  rw [← eq, ← three, ← tri_count]
  unfold volume
  simp only [mul_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun y _ => sum_le_sum fun z _ => row x y z

end
end LeanCH.DirectCapstone.Forks

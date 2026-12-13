import checkpoints.direct_capstone.DirectCH.TransportLimit

/-! # Geometric closure of the endpoint loads on the directed graph -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Joint
open UnitLoads
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {q : ℕ}
    {w : V → ℝ} {h g : ℕ → V × V → ℝ}

structure Pair (D : V → V → Prop) [DecidableRel D] (q : ℕ)
    (h g : ℕ → V × V → ℝ) : Prop where
  hn : ∀ t ∈ positions q, ∀ e, 0 ≤ h t e
  gn : ∀ t ∈ positions q, ∀ z, 0 ≤ g t z
  link : ∀ t ∈ positions q, ∀ e ∈ arrows D, ∀ z ∈ arrows D,
    partners D q t e z → 1 ≤ h t e * g t z

def loads (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (h g : ℕ → V × V → ℝ) : V ⊕ V → ℝ
  | .inl i => pressure D q true w h i / allowance D q w i
  | .inr j => pressure D q false w g j / allowance D q w j

def feasible (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (p : V ⊕ V → ℝ) : Prop :=
  ∃ h g, Pair D q h g ∧ p = loads D q w h g

def midpoint (h k : ℕ → V × V → ℝ) (t : ℕ) (e : V × V) : ℝ :=
  √(h t e * k t e)

omit [DecidableEq V] in
theorem Pair.mid {h' g' : ℕ → V × V → ℝ} (u : Pair D q h g) (v : Pair D q h' g') :
    Pair D q (midpoint h h') (midpoint g g') := by
  refine ⟨fun _ _ _ => Real.sqrt_nonneg _, fun _ _ _ => Real.sqrt_nonneg _, ?_⟩
  intro t ht e he z hz link
  unfold midpoint
  rw [← Real.sqrt_mul (mul_nonneg (u.hn _ ht _) (v.hn _ ht _)), mul_mul_mul_comm]
  exact Real.one_le_sqrt.mpr (one_le_mul_of_one_le_of_one_le
    (u.link _ ht _ he _ hz link) (v.link _ ht _ he _ hz link))

private lemma mid_pressure (pw : ∀ i, 0 < w i) (side : Bool)
    (hn : ∀ t ∈ positions q, ∀ e, 0 ≤ h t e)
    (gn : ∀ t ∈ positions q, ∀ e, 0 ≤ g t e) (i : V) :
    pressure D q side w (midpoint h g) i ^ 2 ≤
    pressure D q side w h i * pressure D q side w g i := by
  have cost (e : V × V) : 0 ≤ bill side w e := by
    unfold bill
    split <;> exact (pw _).le
  unfold pressure
  refine sum_square _ _ _ _ (fun t ht => sum_nonneg fun e _ => mul_nonneg (cost _) (hn t ht _))
    (fun t ht => sum_nonneg fun e _ => mul_nonneg (cost _) (gn t ht _))
    (fun t ht => ?_) (fun t _ => sum_nonneg fun e _ => mul_nonneg (cost _) (Real.sqrt_nonneg _))
  refine sum_square _ _ _ _ (fun e _ => mul_nonneg (cost _) (hn t ht _))
    (fun e _ => mul_nonneg (cost _) (gn t ht _)) (fun e _ => ?_)
    (fun e _ => mul_nonneg (cost _) (Real.sqrt_nonneg _))
  rw [mul_pow, midpoint, Real.sq_sqrt (mul_nonneg (hn t ht e) (gn t ht e))]
  exact le_of_eq (by ring)

theorem closed (D : V → V → Prop) [DecidableRel D] (q : ℕ) (pw : ∀ i, 0 < w i) :
    Closed (feasible D q w) := by
  rintro _ _ ⟨h, g, a, rfl⟩ ⟨h', g', b, rfl⟩
  refine ⟨_, ⟨_, _, a.mid b, rfl⟩, ?_⟩
  rintro (i | i)
  · rw [loads, loads, loads, div_pow, div_mul_div_comm, ← sq]
    exact div_le_div_of_nonneg_right (mid_pressure pw true a.hn b.hn i) (sq_nonneg _)
  rw [loads, loads, loads, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (mid_pressure pw false a.gn b.gn i) (sq_nonneg _)

def left (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (x : V ⊕ V → ℝ) (i : V) := x (.inl i) / allowance D q w i

def right (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (x : V ⊕ V → ℝ) (i : V) := x (.inr i) / allowance D q w i

theorem loads_cost (D : V → V → Prop) [DecidableRel D] (q : ℕ) (w : V → ℝ)
    (x : V ⊕ V → ℝ) (h g : ℕ → V × V → ℝ) :
    (∑ i, x i * loads D q w h g i) = ∑ t ∈ positions q,
      ((∑ e ∈ arrows D, request (left D q w x) w e * h t e) +
       ∑ z ∈ arrows D, request w (right D q w x) z * g t z) := by
  rw [Fintype.sum_sum_type, sum_add_distrib]
  have split (side : Bool) (a : V → ℝ) (H : ℕ → V × V → ℝ) :
      (∑ i, a i * (pressure D q side w H i / allowance D q w i)) =
        ∑ t ∈ positions q, ∑ e ∈ arrows D,
          a (lead side e) / allowance D q w (lead side e) * bill side w e * H t e := by
    simp only [pressure, div_eq_mul_inv, sum_filter, mul_sum, sum_mul,
      mul_ite, ite_mul, mul_zero, zero_mul]
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm (s := univ)]
    refine sum_congr rfl fun e _ => ?_
    simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    ring
  simp only [loads]
  rw [split true (fun i => x (.inl i)) h, split false (fun i => x (.inr i)) g]
  simp only [lead, bill, request, left, right, Bool.false_eq_true, ↓reduceIte]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Joint

end
end LeanCH.DirectCapstone.SquareRate

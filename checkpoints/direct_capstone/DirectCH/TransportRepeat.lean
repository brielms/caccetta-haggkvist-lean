import checkpoints.direct_capstone.DirectCH.TransportThreshold

/-! # Lifting equal-mass endpoint certificates through repeated blocks -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section

namespace Repeat
variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {A : U → U → Prop} [DecidableRel A] {D : V → V → Prop} [DecidableRel D]
    {a b w : V → ℝ} {q t : ℕ}

def adj (A : U → U → Prop) (D : V → V → Prop) (x y : U × V) :=
  A x.1 y.1 ∨ (x.1 = y.1 ∧ D x.2 y.2)

instance decAdj (A : U → U → Prop) [DecidableRel A] (D : V → V → Prop) [DecidableRel D] :
    DecidableRel (adj A D) := fun x y => by unfold adj; infer_instance

def copy (v : V → ℝ) (x : U × V) := v x.2

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableRel A] [DecidableRel D] in
private lemma inner {i j : V} (x : U) (p : hasWalk D t i j) :
    hasWalk (adj A D) t (x, i) (x, j) := by
  induction t generalizing i with
  | zero => exact congrArg (fun k => (x, k)) (show i = j from p)
  | succ t ih =>
    obtain ⟨k, e, h⟩ := p
    exact ⟨(x, k), .inr ⟨rfl, e⟩, ih h⟩

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableRel A] [DecidableRel D] in
private lemma outer {x y : U} (i j : V) (pos : 0 < t) (p : hasWalk A t x y) :
    hasWalk (adj A D) t (x, i) (y, j) := by
  cases t with
  | zero => omega
  | succ t =>
    induction t generalizing x i with
    | zero =>
      obtain ⟨z, xz, rfl⟩ := p
      exact ⟨(z, j), .inl xz, rfl⟩
    | succ t ih =>
      obtain ⟨z, xz, zy⟩ := p
      exact ⟨(z, i), .inl xz, ih i (by omega) zy⟩

def inside (h : (U × V) × (U × V) → ℝ) (x : U) (e : V × V) :=
  h ((x, e.1), (x, e.2))

def between (h : (U × V) × (U × V) → ℝ) (e : U × U) (z : V × V) :=
  h ((e.1, z.1), (e.2, z.2))

omit [DecidableEq V] in
theorem split (free : ∀ i, ¬ A i i) (D : V → V → Prop) [DecidableRel D]
    (a b : V → ℝ) (h : (U × V) × (U × V) → ℝ) :
    (∑ e ∈ arrows (adj A D), request (copy a) (copy b) e * h e) =
      (∑ i, ∑ z ∈ arrows D, request a b z * inside h i z) +
        ∑ e ∈ arrows A, ∑ z, request a b z * between h e z := by
  simp only [arrows, sum_filter, Fintype.sum_prod_type]
  simp only [request, copy, inside, between, adj]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun x j =>
    ∑ y, if A i j ∨ i = j ∧ D x y then a x * b y * h ((i, x), (j, y)) else 0)]
  let f := fun x y => a x * b y * h ((i, x), (i, y))
  have one : (∑ x, ∑ y, if D x y then f x y else 0) =
      ∑ j : U, if j = i then (∑ x, ∑ y, if D x y then f x y else 0) else 0 := by simp
  rw [show (∑ x, ∑ y, if D x y then a x * b y * h ((i, x), (i, y)) else 0) = _ from one,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : i = j
  · subst j
    simp [free, f]
  by_cases e : A i j <;> simp [e, ij, Ne.symm ij]

omit [DecidableEq V] in
private lemma unit_request {a b : V → ℝ} (ha : ∑ i, a i = 1) (hb : ∑ i, b i = 1) :
    ∑ e, request a b e = 1 := by
  simp only [Fintype.sum_prod_type, request, ← mul_sum, hb, mul_one, ha]

omit [Fintype U] [DecidableEq U] in
private lemma average {α β : Type*} [Fintype α] [Fintype β]
    {f h : α → ℝ} {g k : β → ℝ} (fn : ∀ x, 0 ≤ f x) (gn : ∀ y, 0 ≤ g y)
    (fu : ∑ x, f x = 1) (gu : ∑ y, g y = 1) (ok : ∀ x y, 1 ≤ h x * k y) :
    1 ≤ (∑ x, f x * h x) * ∑ y, g y * k y := by
  calc
    1 = (∑ x, f x) * ∑ y, g y := by rw [fu, gu, one_mul]
    _ ≤ _ := by
      rw [sum_mul, sum_mul]
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun y _ => ?_
      rw [mul_mul_mul_comm (f x) (h x)]
      exact le_mul_of_one_le_right (mul_nonneg (fn x) (gn y)) (ok x y)

omit [DecidableEq V] in
/-- The outer payment uses unit prices. The inner payment uses
arbitrary probability vectors, shared by all blocks. -/
theorem pays {d e : ℝ} (free : ∀ i, ¬ A i i) (ht : t ∈ positions q)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (wn : ∀ i, 0 ≤ w i)
    (au : ∑ i, a i = 1) (bu : ∑ i, b i = 1) (wu : ∑ i, w i = 1)
    (p : EndpointPays D q t a w w b d)
    (r : EndpointPays A q t (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) e) :
    EndpointPays (adj A D) q t (copy a) (copy w) (copy w) (copy b)
      (Fintype.card U * d + e) := by
  intro h g hn gn link
  have cell (x : U) : d ≤ (∑ z ∈ arrows D, request a w z * inside h x z) +
      ∑ z ∈ arrows D, request w b z * inside g x z := by
    apply p _ _ (fun _ => hn _) (fun _ => gn _)
    rintro ⟨i, j⟩ ij ⟨k, l⟩ kl ⟨jk, li⟩
    exact link ((x, i), (x, j)) (mem_arrows.mpr (.inr ⟨rfl, mem_arrows.mp ij⟩))
      ((x, k), (x, l)) (mem_arrows.mpr (.inr ⟨rfl, mem_arrows.mp kl⟩)) ⟨inner x jk, inner x li⟩
  have whole := sum_le_sum (s := univ) fun x _ => cell x
  rw [sum_const, card_univ, nsmul_eq_mul, sum_add_distrib] at whole
  let H (x : U × U) := ∑ z, request a w z * between h x z
  let G (x : U × U) := ∑ z, request w b z * between g x z
  have ln (z : V × V) : 0 ≤ request a w z := mul_nonneg (an _) (wn _)
  have rn (z : V × V) : 0 ≤ request w b z := mul_nonneg (wn _) (bn _)
  have ext := r H G (fun x => sum_nonneg fun z _ => mul_nonneg (ln z) (hn _))
    (fun x => sum_nonneg fun z _ => mul_nonneg (rn z) (gn _)) (by
      rintro ⟨i, j⟩ ij ⟨k, l⟩ kl ⟨jk, li⟩
      obtain ⟨lo, hi⟩ := positions_mem.mp ht
      apply average ln rn (unit_request au wu) (unit_request wu bu)
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      exact link ((i, a₁), (j, a₂)) (mem_arrows.mpr (.inl (mem_arrows.mp ij)))
        ((k, b₁), (l, b₂)) (mem_arrows.mpr (.inl (mem_arrows.mp kl)))
        ⟨outer a₂ b₁ lo jk, outer b₂ a₁ (by omega) li⟩)
  simp only [request, one_mul] at ext
  rw [split free, split free, add_add_add_comm]
  exact add_le_add whole ext

private lemma charge_arcs (D : V → V → Prop) [DecidableRel D] (q : ℕ) (a w : V → ℝ) :
    charge (allowance D q w) a = (q - 1 : ℝ) * crossMass a w (arrows D) -
      crossMass w a (arrows D) := by
  have flip : arrows (revAdj D) = flipSet (arrows D) := by
    ext ⟨i, j⟩
    rw [mem_arrows, flip_mem, mem_arrows]
    rfl
  rw [← flip_mass a w (arrows D), ← flip, cross_arrows, cross_arrows, mul_sum, ← sum_sub_distrib]
  unfold charge
  refine sum_congr rfl fun i _ => ?_
  change a i * ((q - 1 : ℝ) * (∑ j ∈ outN D i, w j) - ∑ j ∈ inN D i, w j) =
    (q - 1 : ℝ) * (a i * ∑ j ∈ outN D i, w j) - a i * ∑ j ∈ inN D i, w j
  ring

omit [DecidableEq V] in
private lemma cross (free : ∀ i, ¬ A i i) (D : V → V → Prop) [DecidableRel D]
    (au : ∑ i, a i = 1) (wu : ∑ i, w i = 1) :
    crossMass (copy a) (copy w) (arrows (adj A D)) =
      Fintype.card U * crossMass a w (arrows D) + (arrows A).card := by
  have b := split free D a w (fun _ => 1)
  simp only [inside, between, mul_one, unit_request au wu, sum_const, card_univ,
    nsmul_eq_mul] at b
  simpa only [crossMass, request, mul_one] using b

theorem charge_copy (free : ∀ i, ¬ A i i) (D : V → V → Prop) [DecidableRel D]
    (q : ℕ) (au : ∑ i, a i = 1) (wu : ∑ i, w i = 1) :
    charge (allowance (adj A D) q (copy w)) (copy a) =
      Fintype.card U * charge (allowance D q w) a + (q - 2 : ℝ) * (arrows A).card := by
  rw [charge_arcs, charge_arcs, cross free D au wu, cross free D wu au]
  ring

/-- The inner surplus is replicated once per block, and the outer
surplus is added once. Regularity of the outer graph is unnecessary. -/
theorem radius_bound [Nonempty U] [Nonempty V] {d e : ℕ → ℝ}
    (free : ∀ i, ¬ A i i) (sp : ∀ i, 0 < allowance (adj A D) q (copy w) i)
    (an : ∀ i, 0 ≤ a i) (bn : ∀ i, 0 ≤ b i) (wn : ∀ i, 0 ≤ w i)
    (au : ∑ i, a i = 1) (bu : ∑ i, b i = 1) (wu : ∑ i, w i = 1)
    (p : ∀ t ∈ positions q, EndpointPays D q t a w w b (d t))
    (r : ∀ t ∈ positions q, EndpointPays A q t (fun _ => 1) (fun _ => 1)
      (fun _ => 1) (fun _ => 1) (e t)) :
    (Fintype.card U * (∑ t ∈ positions q, d t) + ∑ t ∈ positions q, e t) /
      (Fintype.card U * (charge (allowance D q w) a + charge (allowance D q w) b) +
        2 * (q - 2 : ℝ) * (arrows A).card) ≤ Joint.radius (Joint.feasible (adj A D) q (copy w)) := by
  have some : ∃ i : U × V, 0 < copy a i + copy b i := by
    obtain ⟨u⟩ := ‹Nonempty U›
    have z : ∃ v, 0 < a v := by
      by_contra! no
      exact one_pos.not_ge (au ▸ sum_nonpos (s := univ) (f := a) fun i _ => no i)
    obtain ⟨v, hv⟩ := z
    exact ⟨(u, v), add_pos_of_pos_of_nonneg hv (bn v)⟩
  have pay := Joint.lower sp (a := copy a) (b := copy b)
    (d := fun t => Fintype.card U * d t + e t)
    (fun i => an i.2) (fun i => bn i.2) some
    (fun t ht => pays free ht an bn wn au bu wu (p t ht) (r t ht))
  rw [sum_add_distrib, ← mul_sum, charge_copy free D q au wu, charge_copy free D q bu wu] at pay
  apply le_trans _ pay
  exact le_of_eq (by congr 1; ring)

end Repeat

end
end LeanCH.DirectCapstone.SquareRate

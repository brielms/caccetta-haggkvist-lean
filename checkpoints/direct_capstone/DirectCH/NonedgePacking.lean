import checkpoints.direct_capstone.DirectCH.EnergyClosure
import checkpoints.direct_capstone.DirectCH.IntervalPacking

/-! # Lower bounds on nonedge mass from disjoint outgoing neighborhoods

If x covers the price of all other labels in every row, the target is
q(q−2) times the mass of ordered distinct pairs of the second price z.
Two families of permutations suffice. For each label, one packs q rows
avoiding the label, the other packs q−2 rows inside its nonneighbors.
All rows must be used equally often across labels.
-/

set_option autoImplicit false
namespace LeanCH.DirectCapstone.NonedgeEnergy

open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
  {D : V → V → Prop} [DecidableRel D] {x z : V → ℝ}

/-- Each label must see at least the z-mass outside itself. -/
def Covers (D : V → V → Prop) [DecidableRel D] (x z : V → ℝ) : Prop :=
  ∀ i, (∑ j, z j) - z i ≤ ∑ j ∈ outN D i, x j

def PairBound (q : ℕ) (D : V → V → Prop) [DecidableRel D] : Prop :=
  ∀ x z : V → ℝ, (∀ i, 0 ≤ x i) → (∀ i, 0 ≤ z i) → Covers D x z →
    (q : ℝ) * ((q : ℝ) - 2) * DegreeProduct.pairMass z ≤ missingMass D x

def noneAt (D : V → V → Prop) [DecidableRel D] (i : V) : Finset V :=
  univ.filter fun j => i ≠ j ∧ ¬ D i j ∧ ¬ D j i

lemma missing_eq (D : V → V → Prop) [DecidableRel D] (x : V → ℝ) :
    missingMass D x = ∑ i, x i * ∑ j ∈ noneAt D i, x j := by
  simp only [missingMass, noneAt, sum_filter, mul_sum, mul_ite, mul_zero]

omit [DecidableEq V] in
private lemma mix {k : ℕ} (f : Fin k → Equiv.Perm V) (z : V → ℝ) :
    ∑ i, ∑ a, z (f a i) = (k : ℝ) * ∑ i, z i := by
  rw [sum_comm]
  simp_rw [fun a => Equiv.sum_comp (f a) z]
  simp

omit [DecidableEq V] in
private lemma mixed_products {k m : ℕ} (f : Fin k → Equiv.Perm V)
    (g : Fin m → Equiv.Perm V) (z : V → ℝ) :
    (∑ i, (∑ a, z (f a i)) * ∑ b, z (g b i)) ≤ (k : ℝ) * (m : ℝ) * ∑ i, z i ^ 2 := by
  have one (a : Fin k) (b : Fin m) :
      (∑ i, z (f a i) * z (g b i)) ≤ ∑ i, z i ^ 2 := by
    have h := sum_le_sum (s := univ) fun i _ =>
      show 2 * (z (f a i) * z (g b i)) ≤ z (f a i) ^ 2 + z (g b i) ^ 2 by
        nlinarith only [sq_nonneg (z (f a i) - z (g b i))]
    rw [← mul_sum, sum_add_distrib, Equiv.sum_comp (f a) (fun i => z i ^ 2),
      Equiv.sum_comp (g b) (fun i => z i ^ 2)] at h
    linarith only [h]
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  have b := sum_le_sum (s := univ) fun a _ =>
    sum_le_sum (s := univ) fun b _ => one a b
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  conv_lhs =>
    arg 2
    ext a
    rw [sum_comm]
  rw [sum_comm] at b
  simpa only [mul_assoc, ← mul_sum] using b

/-- The estimate uses only two upper bounds on row deficits. These may
depend on both prices. -/
theorem bound_of_two_estimates (hq : 2 ≤ q) (hx : ∀ i, 0 ≤ x i) (hz : ∀ i, 0 ≤ z i)
    (p : Fin q → Equiv.Perm V) (r : Fin (q - 2) → Equiv.Perm V)
    (label : ∀ i, x i ≤ (∑ j, x j) - (q : ℝ) * (∑ j, z j) + ∑ a, z (p a i))
    (bank : ∀ i, ((q : ℝ) - 2) * (∑ j, z j) ≤
      (∑ j ∈ noneAt D i, x j) + ∑ b, z (r b i)) :
    (q : ℝ) * ((q : ℝ) - 2) * DegreeProduct.pairMass z ≤ missingMass D x := by
  have b := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (bank i) (hx i)
  simp only [mul_add, sum_add_distrib] at b
  rw [← sum_mul, ← missing_eq] at b
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right (label i)
    (sum_nonneg (s := univ) fun a _ => hz (r a i))
  simp only [add_mul, sum_add_distrib] at h
  rw [← mul_sum, mix, Nat.cast_sub hq, Nat.cast_ofNat] at h
  have u := mixed_products p r z
  rw [Nat.cast_sub hq, Nat.cast_ofNat] at u
  unfold DegreeProduct.pairMass
  linarith only [b, h, u]

private lemma pack_sum {k : ℕ} (hx : ∀ i, 0 ≤ x i) (cover : Covers D x z)
    (f : Fin k → V) (S : Finset V)
    (apart : Pairwise fun a b => Disjoint (outN D (f a)) (outN D (f b)))
    (inside : ∀ a, outN D (f a) ⊆ S) :
    (k : ℝ) * (∑ j, z j) ≤ (∑ j ∈ S, x j) + ∑ a, z (f a) := by
  have incl : univ.biUnion (fun a => outN D (f a)) ⊆ S := by
    intro i hi
    obtain ⟨a, _, h⟩ := mem_biUnion.mp hi
    exact inside a h
  have h := sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => hx i)
  rw [sum_biUnion (fun _ _ _ _ ne => apart ne)] at h
  have b := sum_le_sum (s := univ) fun a _ => cover (f a)
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at b
  exact sub_le_iff_le_add.mp (b.trans h)

theorem pairBound_of_packing (hq : 2 ≤ q)
    (p : Fin q → Equiv.Perm V) (r : Fin (q - 2) → Equiv.Perm V)
    (apart : ∀ i, Pairwise fun a b => Disjoint (outN D (p a i)) (outN D (p b i)))
    (avoid : ∀ i a, i ∉ outN D (p a i))
    (other : ∀ i, Pairwise fun a b => Disjoint (outN D (r a i)) (outN D (r b i)))
    (inside : ∀ i b, outN D (r b i) ⊆ noneAt D i) : PairBound q D := by
  intro x z hx hz cover
  apply bound_of_two_estimates hq hx hz p r
  · intro i
    have h := pack_sum hx cover (fun a => p a i) (univ.erase i) (apart i)
      (fun a j hj => mem_erase.mpr ⟨fun eq => avoid i a (eq ▸ hj), mem_univ _⟩)
    rw [sum_erase_eq_sub (mem_univ i)] at h
    linarith only [h]
  intro i
  have h := pack_sum hx cover (fun b => r b i) (noneAt D i) (other i) (inside i)
  rwa [Nat.cast_sub hq, Nat.cast_ofNat] at h

/-- This applies at every larger order as well as the sharp circulant. -/
theorem pairBound_interval {n r : ℕ} (hq : 3 ≤ q) (hn : q * r + 1 ≤ n) [NeZero n] :
    PairBound q (intervalCirculant n r) := by
  obtain ⟨p, apart, avoid, inside⟩ := interval_pack hq hn
  have le : q - 2 ≤ q := Nat.sub_le _ _
  apply pairBound_of_packing (by omega : 2 ≤ q) p (fun b => p (b.castLE le)) apart avoid
  · exact fun i _ _ ne => apart i (fun e => ne (Fin.castLE_injective le e))
  exact fun i b j hj => mem_filter.mpr ⟨mem_univ _, inside i b j hj⟩

end
end LeanCH.DirectCapstone.NonedgeEnergy

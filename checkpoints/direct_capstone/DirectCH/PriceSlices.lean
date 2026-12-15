import checkpoints.direct_capstone.DirectCH.PathRatio

/-! # One family of weighted copies for an arbitrary finite set of real prices -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune.ArcLayer
open Finset
open scoped Classical
noncomputable section

private lemma distribution (S : Finset ℝ) (nn : ∀ x ∈ S, 0 ≤ x) :
    ∃ p : ℝ → ℝ, (∀ x, 0 ≤ p x) ∧
      (∀ x ∈ S, (∑ r ∈ S, if r ≤ x then p r else 0) = x) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0,fun _ => le_rfl,by simp⟩
    obtain ⟨z,hz,mx⟩ := exists_max_image S id ne
    let T := S.erase z
    obtain ⟨p,hp,eq⟩ := ih T (erase_ssubset hz)
      (fun r hr => nn r (mem_of_mem_erase hr))
    have top : ∑ r ∈ T, p r ≤ z := by
      rcases T.eq_empty_or_nonempty with e | ne'
      · rw [e,sum_empty]; exact nn z hz
      obtain ⟨y,hy,high⟩ := exists_max_image T id ne'
      calc
        _ = ∑ r ∈ T, if r ≤ y then p r else 0 :=
          sum_congr rfl fun r hr => (ite_eq_left (show r ≤ y from high r hr)).symm
        _ = y := eq _ hy
        _ ≤ z := mx _ (mem_of_mem_erase hy)
    let q r := if r = z then z - ∑ t ∈ T, p t else p r
    refine ⟨q,fun r => ?_,fun x hx => ?_⟩
    · unfold q
      split <;> [exact sub_nonneg.mpr top; exact hp _]
    rw [← add_sum_erase _ _ hz]
    have same : (∑ r ∈ S.erase z, if r ≤ x then q r else 0) =
        ∑ r ∈ T, if r ≤ x then p r else 0 :=
      sum_congr rfl fun r hr => by rw [show q r = p r from ite_eq_right (mem_erase.mp hr).1]
    rw [same]
    by_cases xz : x = z
    · subst x
      rw [ite_eq_left le_rfl, show q z = z - ∑ t ∈ T, p t from ite_eq_left rfl]
      have all : (∑ r ∈ T, if r ≤ z then p r else 0) = ∑ r ∈ T, p r :=
        sum_congr rfl fun r hr => ite_eq_left (show r ≤ z from mx r (mem_of_mem_erase hr))
      rw [all,sub_add_cancel]
    have lt : x < z := lt_of_le_of_ne (mx x hx) xz
    rw [ite_eq_right lt.not_ge,zero_add,eq _ (mem_erase.mpr ⟨xz,hx⟩)]

structure Scale where
  levels : Finset ℝ
  value : levels → ℝ
  nn : ∀ r, 0 ≤ value r
  at_price : ∀ x ∈ levels, (∑ r : levels, if r.val ≤ x then value r else 0) = x

theorem scale_of (S : Finset ℝ) (nn : ∀ x ∈ S, 0 ≤ x) :
    ∃ L : Scale, L.levels = S := by
  obtain ⟨p,hp,eq⟩ := distribution S nn
  refine ⟨⟨S,fun r => p r,fun r => hp _,?_⟩,rfl⟩
  intro x hx
  exact (sum_coe_sort S (fun r => if r ≤ x then p r else 0)).trans (eq _ hx)

namespace Scale
variable (L : Scale) {V : Type} [Fintype V] [DecidableEq V]

abbrev Node (V : Type) := V × L.levels

def price (x : L.Node V) := L.value x.2

def block (S : Finset V) (u : V → ℝ) : Finset (L.Node V) :=
  univ.filter fun x => x.1 ∈ S ∧ x.2.val ≤ u x.1

theorem block_sum (S : Finset V) (u : V → ℝ) (mem : ∀ i ∈ S, u i ∈ L.levels) :
    (∑ x ∈ L.block S u, L.price x) = ∑ i ∈ S, u i := by
  rw [block,sum_filter,Fintype.sum_prod_type]
  have e : (∑ i ∈ S, u i) = ∑ i, if i ∈ S then u i else 0 := by
    rw [← sum_filter]; simp
  rw [e]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · simpa only [hi,true_and,ite_true,price] using L.at_price _ (mem i hi)
  simp [hi]

def mask (S : Finset (V × V)) (f g : V → V → ℝ) :
    Finset (L.Node V × L.Node V) :=
  univ.filter fun x => (x.1.1,x.2.1) ∈ S ∧ x.1.2.val ≤ f x.1.1 x.2.1 ∧
    x.2.2.val ≤ g x.1.1 x.2.1

theorem mem_mask {S : Finset (V × V)} {f g : V → V → ℝ} {x y : L.Node V} :
    (x,y) ∈ L.mask S f g ↔ (x.1,y.1) ∈ S ∧ x.2.val ≤ f x.1 y.1 ∧ y.2.val ≤ g x.1 y.1 := by
  simp [mask]

theorem mask_sum (S : Finset (V × V)) (f g : V → V → ℝ)
    (ok : ∀ i j, (i, j) ∈ S → f i j ∈ L.levels ∧ g i j ∈ L.levels) :
    pairMass L.price (L.mask S f g) = ∑ x ∈ S, f x.1 x.2 * g x.1 x.2 := by
  have all : (∑ x ∈ S, f x.1 x.2 * g x.1 x.2) =
      ∑ i : V, ∑ j : V, if (i, j) ∈ S then f i j * g i j else 0 := by
    rw [← Fintype.sum_prod_type' (f := fun i j => if (i, j) ∈ S then f i j * g i j else 0),
      ← sum_filter]; simp
  rw [all,pair_rows,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [rowSet,sum_filter,Fintype.sum_prod_type,mem_mask,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases ij : (i, j) ∈ S
  · obtain ⟨a,b⟩ := ok i j ij
    conv_rhs => rw [ite_eq_left ij, ← L.at_price _ a, ← L.at_price _ b, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [price,ij,true_and]
    by_cases r : x.val ≤ f i j <;> by_cases t : y.val ≤ g i j <;> simp [r,t]
  simp [ij]

end Scale

end
end LeanCH.DirectCapstone.PathPrune.ArcLayer

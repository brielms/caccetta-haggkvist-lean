import checkpoints.direct_capstone.DirectCH.PathWeighted

/-! # Two prices in the pruning inequality

Use one copy of the ground set for both ends of a two-step path
and one for its middle point. The starting pairs go from the first
copy to the second. The two masks live on different copies.
-/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.PathPrune
open Finset
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {i j y : V} {E F S U : Finset (V × V)}

variable {u v b : V → ℝ}

def crossMass (u v : V → ℝ) (S : Finset (V × V)) : ℝ :=
  ∑ p ∈ S, u p.1 * v p.2

def TwoPrices (D : V → V → Prop) [DecidableRel D] (S E : Finset (V × V))
    (u v b : V → ℝ) : Prop :=
  ∀ i, ∀ T ⊆ rowSet S i, (∑ j ∈ T, v j) ≤ (∑ j ∈ targets D E i T, u j) + b i

private def place (a : Bool) : V ↪ V × Bool :=
  ⟨fun i => (i, a), fun _ _ e => congrArg Prod.fst e⟩

private def tagged (a c : Bool) (S : Finset (V × V)) :=
  S.map (Function.Embedding.prodMap (place a) (place c))

private def price (u v : V → ℝ) (x : V × Bool) : ℝ := if x.2 then v x.1 else u x.1

private def step (D : V → V → Prop) (x y : V × Bool) : Prop := D x.1 y.1

private instance instStep (D : V → V → Prop) [DecidableRel D] : DecidableRel (step D) :=
  fun x y => inferInstanceAs (Decidable (D x.1 y.1))

omit [Fintype V] [DecidableEq V] in
private lemma tagged_mem {a c : Bool} {x y : V × Bool} :
    (x, y) ∈ tagged a c S ↔ (x.1, y.1) ∈ S ∧ x.2 = a ∧ y.2 = c := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩, t, e⟩ := mem_map.mp h
    change ((i,a),(j,c)) = (x,y) at e
    cases e
    exact ⟨t, rfl, rfl⟩
  rintro ⟨h, rfl, rfl⟩
  exact mem_map.mpr ⟨(x.1,y.1), h, rfl⟩

private lemma tagged_bound (bound : TwoPrices D S E u v b) :
    RowBound (step D) (tagged false true S) (tagged false false E)
      (price u v) (price b (fun _ => 0)) := by
  intro x T sub
  have props (j) (t : j ∈ T) := tagged_mem.mp (row_mem.mp (sub t))
  rcases x with ⟨i, _ | _⟩
  · let R := T.image Prod.fst
    have sr : R ⊆ rowSet S i := by
      intro j hj
      obtain ⟨z, hz, rfl⟩ := mem_image.mp hj
      exact row_mem.mpr (props z hz).1
    have first : T = R.map (place true) := by
      ext ⟨j,c⟩
      constructor
      · intro t
        have hc : c = true := (props _ t).2.2
        exact mem_map.mpr ⟨j, mem_image_of_mem Prod.fst t, by subst c; rfl⟩
      intro t
      obtain ⟨z, hz, ez⟩ := mem_map.mp t
      rw [← ez]
      obtain ⟨⟨r,l⟩, tr, rfl⟩ := mem_image.mp hz
      have hl : l = true := (props _ tr).2.2
      subst l
      exact tr
    have last : targets (step D) (tagged false false E) (i,false) T =
        (targets D E i R).map (place false) := by
      ext ⟨j,c⟩
      constructor
      · intro t
        obtain ⟨edge, z, hz, e⟩ := mem_targets.mp t
        obtain ⟨gap, _, hc⟩ := tagged_mem.mp edge
        change c = false at hc
        exact mem_map.mpr ⟨j, mem_targets.mpr
          ⟨gap, z.1, mem_image_of_mem Prod.fst hz, e⟩, by subst c; rfl⟩
      intro t
      obtain ⟨z, hz, ez⟩ := mem_map.mp t
      rw [← ez]
      obtain ⟨gap, l, hl, e⟩ := mem_targets.mp hz
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hl
      exact mem_targets.mpr ⟨tagged_mem.mpr ⟨gap, rfl, rfl⟩, x, hx, e⟩
    rw [last, first, sum_map, sum_map]
    exact bound i R sr
  · have empty : T = ∅ := eq_empty_of_forall_notMem fun j t => Bool.noConfusion (props j t).2.1
    simp [empty, targets, price]

theorem Corners.two_prices (h : Corners D S E F) (sym : ∀ i j, (i, j) ∈ E → (j, i) ∈ E)
    (nu : ∀ i, 0 ≤ u i) (nv : ∀ i, 0 ≤ v i) (bound : TwoPrices D S E u v b) :
    2 * crossMass u v S ≤ pairMass u E + pairMass v F + 2 * budget u b := by
  have g : Corners (step D) (tagged false true S) (tagged false false E) (tagged true true F) := by
    intro i j k l ij kl jk li
    obtain ⟨a, bi, bj⟩ := tagged_mem.mp ij
    obtain ⟨c, bk, bl⟩ := tagged_mem.mp kl
    obtain ⟨e, f⟩ := h i.1 j.1 k.1 l.1 a c jk li
    exact ⟨tagged_mem.mpr ⟨e, bk, bi⟩, tagged_mem.mpr ⟨f, bj, bl⟩⟩
  have rev (i j) (t : (i,j) ∈ tagged false false E) : (j,i) ∈ tagged false false E := by
    obtain ⟨a, b, c⟩ := tagged_mem.mp t
    exact tagged_mem.mpr ⟨sym _ _ a, c, b⟩
  have nn (i : V × Bool) : 0 ≤ price u v i := by
    rcases i with ⟨x, _ | _⟩
    · exact nu x
    exact nv x
  have total : budget (price u v) (price b (fun _ => 0)) = budget u b := by
    rw [budget, Fintype.sum_prod_type]
    simp [price, budget]
  have c := g.weighted rev nn (tagged_bound bound)
  rw [total, pairMass, pairMass, pairMass, tagged, tagged, tagged, sum_map, sum_map, sum_map] at c
  exact c

end
end LeanCH.DirectCapstone.PathPrune

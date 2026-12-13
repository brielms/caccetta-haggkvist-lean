import checkpoints.direct_capstone.DirectCH.TransportRepeat

/-! # Asymmetric pruning with independent root weights -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareRate
open Finset PathPrune
noncomputable section


namespace CrossCut
variable {V : Type*} [Fintype V] [DecidableEq V] {L R E F : Finset (V × V)}
    {P Q : V → V → Prop} [DecidableRel P] [DecidableRel Q]
    {a c w b d : V → ℝ}

private def put (s : Bool) : V ↪ V × Bool :=
  ⟨fun i => (i, s), fun _ _ e => congrArg Prod.fst e⟩

omit [Fintype V] [DecidableEq V] in
private lemma put_apply (s : Bool) (i : V) : put s i = (i, s) := rfl

private def tag (s t : Bool) (L : Finset (V × V)) :=
  L.map (Function.Embedding.prodMap (put s) (put t))

private def mix (a c : V → ℝ) (x : V × Bool) : ℝ := if x.2 then c x.1 else a x.1

private def block (L R : Finset (V × V)) := tag false false L ∪ tag true true R
private def across (E : Finset (V × V)) := tag false true E ∪ tag true false (flipSet E)
private def step (P Q : V → V → Prop) (x y : V × Bool) :=
  x.2 ≠ y.2 ∧ (if x.2 then Q else P) x.1 y.1

private instance decStep (P Q : V → V → Prop) [DecidableRel P] [DecidableRel Q] :
    DecidableRel (step P Q) := fun x y => by unfold step; split <;> infer_instance

omit [Fintype V] [DecidableEq V] in
private lemma tagged {s t : Bool} {x y : V × Bool} :
    (x, y) ∈ tag s t L ↔ (x.1, y.1) ∈ L ∧ x.2 = s ∧ y.2 = t := by
  constructor
  · intro h
    obtain ⟨⟨i, j⟩, p, e⟩ := mem_map.mp h
    change ((i, s),(j, t)) = (x, y) at e
    cases e
    exact ⟨p, rfl, rfl⟩
  rintro ⟨p, rfl, rfl⟩
  exact mem_map.mpr ⟨(x.1, y.1), p, rfl⟩

omit [Fintype V] [DecidableEq V] in
private lemma apart (s t : Bool) : Disjoint (tag false s L) (tag true t R) := by
  apply disjoint_left.mpr
  rintro ⟨x, y⟩ h k
  exact Bool.noConfusion ((tagged.mp h).2.1.symm.trans (tagged.mp k).2.1)

omit [Fintype V] in
private lemma bill (L R : Finset (V × V)) (w a c : V → ℝ) :
    crossMass (mix w w) (mix a c) (block L R) = crossMass w a L + crossMass w c R := by
  rw [crossMass, block, sum_union (apart _ _), tag, tag, sum_map, sum_map]
  rfl

omit [Fintype V] in
private lemma space (E : Finset (V × V)) (a c : V → ℝ) :
    pairMass (mix a c) (across E) = 2 * crossMass a c E := by
  rw [pairMass, across, sum_union (apart _ _), tag, tag, sum_map, sum_map]
  change crossMass a c E + crossMass c a (flipSet E) = _
  rw [flip_mass, two_mul]

private lemma rows (left : TwoPrices P L E w a b)
    (right : TwoPrices Q R (flipSet E) w c d) :
    TwoPrices (step P Q) (block L R) (across E) (mix w w) (mix a c) (mix b d) := by
  rintro ⟨i, s⟩ T sub
  let S := T.image Prod.fst
  have side (x : V × Bool) (h : x ∈ T) : x.2 = s := by
    rcases mem_union.mp (row_mem.mp (sub h)) with l | r
    · exact (tagged.mp l).2.2.trans (tagged.mp l).2.1.symm
    exact (tagged.mp r).2.2.trans (tagged.mp r).2.1.symm
  have eq : T = S.map (put s) := by
    ext x
    constructor
    · intro hx
      exact mem_map.mpr ⟨x.1, mem_image_of_mem Prod.fst hx, by rw [← side x hx]; rfl⟩
    intro hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
    rw [← side y hy]
    exact hy
  rw [eq] at sub ⊢
  cases s
  · have sl : S ⊆ rowSet L i := by
      intro j hj
      have t := row_mem.mp (sub (mem_map.mpr ⟨j, hj, rfl⟩))
      simpa [block, tagged, put_apply, row_mem] using t
    have hit : targets (step P Q) (across E) (i, false) (S.map (put false)) =
        (targets P E i S).map (put true) := by
      ext ⟨y, t⟩
      cases t <;> simp [mem_targets, across, tagged, put_apply, step, mem_map, flip_mem]
    rw [hit, sum_map, sum_map]
    exact left i S sl
  have sr : S ⊆ rowSet R i := by
    intro j hj
    have t := row_mem.mp (sub (mem_map.mpr ⟨j, hj, rfl⟩))
    simpa [block, tagged, put_apply, row_mem] using t
  have hit : targets (step P Q) (across E) (i, true) (S.map (put true)) =
      (targets Q (flipSet E) i S).map (put false) := by
    ext ⟨y, t⟩
    cases t <;> simp [mem_targets, across, tagged, put_apply, step, mem_map, flip_mem]
  rw [hit, sum_map, sum_map]
  exact right i S sr

/-- A left row and a right row may use different transition relations
and different source prices. The common target mask is counted once. -/
theorem bound (nw : ∀ i, 0 ≤ w i) (na : ∀ i, 0 ≤ a i) (nc : ∀ i, 0 ≤ c i)
    (left : TwoPrices P L E w a b) (right : TwoPrices Q R (flipSet E) w c d)
    (corner : ∀ j i l k, (j, i) ∈ L → (l, k) ∈ R → P i l → Q k j →
      (j, l) ∈ E ∧ (i, k) ∈ F) :
    crossMass w a L + crossMass w c R ≤
      pairMass w E + crossMass a c F + budget w b + budget w d := by
  have sym (i j) (h : (i, j) ∈ across E) : (j, i) ∈ across E := by
    simp only [across, mem_union, tagged, flip_mem] at h ⊢
    tauto
  have corners : Corners (step P Q) (block L R) (across E) (across F) := by
    rintro ⟨j, s⟩ ⟨i, t⟩ ⟨l, u⟩ ⟨k, v⟩ p r h g
    change ((j, s),(i, t)) ∈ block L R at p
    simp only [block, mem_union, tagged] at p r
    rcases p with x | x <;> rcases r with y | y <;>
      obtain ⟨X, rfl, rfl⟩ := x <;> obtain ⟨Y, rfl, rfl⟩ := y <;>
      simp [step] at h g
    · obtain ⟨e, f⟩ := corner j i l k X Y h g
      simp [across, tagged, flip_mem, e, f]
    obtain ⟨e, f⟩ := corner l k j i Y X g h
    simp [across, tagged, flip_mem, e, f]
  have nn {u v : V → ℝ} (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (x) : 0 ≤ mix u v x := by
    unfold mix
    split
    · exact hv _
    exact hu _
  have t := corners.two_prices sym (nn nw nw) (nn na nc) (rows left right)
  have budget_eq : budget (mix w w) (mix b d) = budget w b + budget w d := by
    rw [budget, Fintype.sum_prod_type]
    simp [mix, budget, sum_add_distrib, add_comm]
  rw [bill, space, space, budget_eq, show crossMass w w E = pairMass w E from rfl] at t
  linarith only [t]

end CrossCut

end
end LeanCH.DirectCapstone.SquareRate

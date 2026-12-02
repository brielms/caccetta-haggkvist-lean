import checkpoints.compromise_generic_20261201.cg_MomentReplay

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven BudgetTable PairMoment
open CH.CompromiseEleven.Flags (mode allowedArc)
variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

theorem excludes_root_adjusted (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y : V) (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5 ≤ Fintype.card V)
    (split : Bool) (weights : ℕ → Row) (factors : ℕ → Factors)
    (extra : Finset V → ℤ) (correction : FullFour.Score)
    (checked : ∀ p : Fin 256, FullFour.checkPalette
      (fun a b c d ab ac ad bc bd cd => netScore (rootShape adj y split) weights (fun p => dot (factors p)) a b c d ab ac ad bc bd cd + correction a b c d ab ac ad bc bd cd)
      (admit (rootShape adj y split)) p.val = true)
    (nonpositive : (∑ T ∈ (univ.erase y).powersetCard 4, extra T) ≤ 0)
    (on_four : ∀ a b c e : V, a≠b → a≠c → a≠e → b≠c → b≠e → c≠e →
      extra {a,b,c,e} = correction (tag adj y split a) (tag adj y split b) (tag adj y split c)
        (tag adj y split e) (mode adj a b) (mode adj a c) (mode adj a e)
        (mode adj b c) (mode adj b e) (mode adj c e)) : False := by
  classical
  let B : Finset V := univ.erase y
  let A := outN adj y
  let Z := neutral adj y
  let K := available adj y
  let s := rootShape adj y split
  let col := tag adj y split
  have sizes := partition_sizes loops digon y
  have cap (i : ℕ) (hi : i < 4) : (B.filter (fun u => col u = i)).card = size s i :=
    tag_capacities loops digon y split i hi
  have count : B.card = s.degree+s.neutrals+s.maxIn := by
    dsimp [B,s,rootShape]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
  have large : 4 ≤ B.card := by dsimp [B]; rw [card_erase_of_mem (mem_univ y),card_univ]; omega
  have bound (u : V) : col u < 4 := by dsimp [col,tag]; split_ifs <;> decide
  have row (u : V) : col u = 0 ↔ u ∈ A := (tag_zero y u split).trans (mem_outN _ _ _).symm
  have par (u : V) : col u = 3 ↔ u ∈ inN adj y := (tag_three digon y u split).trans (mem_inN _ _ _).symm
  apply PairMoment.excludes_adjusted s weights factors extra correction checked B col count large (fun u _ => bound u) cap loops digon triangle _ _ nonpositive on_four
  · intro u hu v hv uv
    have ban₁ : ¬(col u = 0 ∧ col v = 3) := fun h =>
      triangle y u v ((mem_outN _ _ _).mp ((row _).mp h.1)) uv ((mem_inN _ _ _).mp ((par _).mp h.2))
    have ban₂ : ¬(col u = 2 ∧ col v = 0) := by
      intro h
      have nz := (tag_two y u split (mem_erase.mp hu).1).mp h.1
      have hit : (outN adj u ∩ outN adj y).Nonempty := ⟨v,mem_inter.mpr ⟨(mem_outN _ _ _).mpr uv,(row _).mp h.2⟩⟩
      exact (mem_sdiff.mp nz).2 (mem_filter.mpr ⟨(mem_sdiff.mp nz).1,Or.inr hit⟩)
    simp [allowedArc]
    tauto
  exact fun u _ w => root_population_le loops digon triangle d regular small y largest split u w

theorem excludes_root_squares (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y : V) (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5 ≤ Fintype.card V)
    (split : Bool) (weights : ℕ → Row) (factors : ℕ → Factors)
    (checked : ∀ p : Fin 256, FullFour.checkPalette
      (netScore (rootShape adj y split) weights (fun p => dot (factors p)))
      (admit (rootShape adj y split)) p.val = true) : False := by
  apply excludes_root_adjusted loops digon triangle d regular small y largest room split weights factors
    (fun _ => 0) (fun _ _ _ _ _ _ _ _ _ _ => 0) _ (by simp) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  simpa only [add_zero] using checked

end CH.CompromiseGeneric.MaxRoot

/-- info: 'CH.CompromiseGeneric.MaxRoot.excludes_root_squares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.MaxRoot.excludes_root_squares

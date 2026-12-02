import checkpoints.compromise_generic_20261201.cg_RootColours
import checkpoints.compromise_generic_20261201.cg_BudgetArithmetic
import checkpoints.compromise_generic_20261201.cg_BudgetReplay

namespace CH.CompromiseGeneric.MaxRoot
open Finset CH.CompromiseSeven BudgetTable Four
open CH.CompromiseEleven.Flags (mode allowedArc)

variable {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

theorem root_population_le (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y : V) (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card)
    (split : Bool) (u : V) (w : Row) :
    bias (rootShape adj y split) (tag adj y split u) w +
      ∑ x ∈ univ.erase y, rate (rootShape adj y split) (tag adj y split u) (tag adj y split x)
        (mode adj u x) w ≤ 0 := by
  classical
  let B : Finset V := univ.erase y
  let A := outN adj y
  let Z := neutral adj y
  let K := available adj y
  let s := rootShape adj y split
  let col := tag adj y split
  have cap (i : ℕ) (hi : i < 4) : (B.filter (fun u => col u = i)).card = size s i :=
    tag_capacities loops digon y split i hi
  have row (u : V) : col u = 0 ↔ u ∈ A := (tag_zero y u split).trans (mem_outN _ _ _).symm
  have par (u : V) : col u = 3 ↔ u ∈ inN adj y := (tag_three digon y u split).trans (mem_inN _ _ _).symm
  have avail (u : V) (hu : u ∈ B) : col u ≠ 3 ↔ u ∈ K := by
    change _ ↔ u ∈ B \ inN adj y
    simp only [mem_sdiff,hu,true_and]
    exact not_congr (par u)
  have one (x : V) : mode adj u x = 1 ↔ adj u x := by unfold mode; split_ifs <;> simp_all
  have two (x : V) : mode adj u x = 2 ↔ adj x u := by unfold mode; split_ifs <;> simp_all
  have out : B.filter (fun x => mode adj u x = 1) = (outN adj u).erase y := by
    ext x; simp [B,one,mem_outN]
  have inc : B.filter (fun x => mode adj u x = 2) = (inN adj u).erase y := by
    ext x; simp [B,two,mem_inN]
  have br : A ⊆ B := (rows_available digon y).trans (sdiff_subset : K ⊆ B)
  have heads : B.filter (fun x => mode adj u x = 1 ∧ col x = 0) = outN adj u ∩ A := by
    ext x
    simp only [mem_filter,one,row,mem_inter,mem_outN]
    exact ⟨And.right,fun h => ⟨br h.2,h⟩⟩
  have parents : B.filter (fun x => mode adj u x = 2 ∧ col x ≠ 3) = inN adj u ∩ K := by
    ext x
    simp only [mem_filter,two,mem_inter,mem_inN]
    exact ⟨fun h => ⟨h.2.1,(avail _ h.1).mp h.2.2⟩,fun h => by
      have xb : x ∈ B := (sdiff_subset : K ⊆ B) h.2
      exact ⟨xb,h.1,(avail _ xb).mpr h.2⟩⟩
  have here (act : active s (col u) = true) : u ∈ K ∧ (outN adj u ∩ A).Nonempty := by
    simp only [active,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at act
    rcases act with ⟨isRow,room'⟩ | ⟨marked,splitOn⟩
    · have m := (row _).mp isRow
      refine ⟨rows_available digon y m,?_⟩
      by_contra! empty
      have sub : outN adj u ⊆ Z := by
        intro x hx
        exact mem_sdiff.mpr ⟨row_heads_available digon triangle y m hx,fun a =>
          notMem_empty x (empty ▸ (mem_inter.mpr ⟨hx,a⟩ : x ∈ outN adj u ∩ A))⟩
      have h := card_le_card sub
      change Z.card < A.card at room'
      rw [regular] at h
      have nA : A.card = d := regular y
      omega
    · have mr := (tag_one y u split).mp marked
      have nz := (mem_filter.mp mr).1
      refine ⟨(mem_sdiff.mp nz).1,?_⟩
      rcases (mem_filter.mp mr).2 with no | yes
      · change split = true at splitOn
        simp [no] at splitOn
      · exact yes
  apply population_le s B col (mode adj u) (col u) w (fun i hi => cap i (by omega))
  · rw [out]
    have deg : s.degree = d := regular y
    rw [deg]
    by_cases pp : col u = 3
    · have mem : y ∈ outN adj u := (mem_outN _ _ _).mpr ((mem_inN _ _ _).mp ((par _).mp pp))
      rw [card_erase_of_mem mem,regular,ite_eq_left pp]
      have pos := card_pos.mpr ⟨y,mem⟩
      rw [regular] at pos
      omega
    · have no : y ∉ outN adj u := fun m => pp ((par _).mpr ((mem_inN _ _ _).mpr ((mem_outN _ _ _).mp m)))
      rw [erase_eq_of_notMem no,regular,ite_eq_right pp]; simp
  · rw [inc]
    have big := largest u
    change _ ≤ ((inN adj y).card : ℤ)
    by_cases rr : col u = 0
    · have mem : y ∈ inN adj u := (mem_inN _ _ _).mpr ((mem_outN _ _ _).mp ((row _).mp rr))
      rw [card_erase_of_mem mem,ite_eq_left rr]
      have pos := card_pos.mpr ⟨y,mem⟩
      omega
    · have no : y ∉ inN adj u := fun m => rr ((row _).mpr ((mem_outN _ _ _).mpr ((mem_inN _ _ _).mp m)))
      rw [erase_eq_of_notMem no,ite_eq_right rr]; omega
  · intro act
    obtain ⟨inside,hit⟩ := here act
    rw [parents,heads]
    have b := budget loops digon triangle d regular small y u hit
    rw [ite_eq_left inside] at b
    exact_mod_cast b
  · intro act
    rw [heads]
    exact_mod_cast card_pos.mpr (here act).2

theorem excludes_root_forms (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u) (y : V) (room : 5 ≤ Fintype.card V)
    (split : Bool) (forms : Forms)
    (checked : ∀ p : Fin 256, checkPalette (affineTerm (extensions (rootShape adj y split)) forms)
      (admit (rootShape adj y split)) p.val = true)
    (valid : ∀ T ∈ (univ.erase y).powersetCard 3, ∀ u ∈ T,
      forms.bias (CH.CompromiseEleven.Flags.sampleKey adj (tag adj y split) T u) (tag adj y split u) +
      (∑ x ∈ univ.erase y, forms.rate (CH.CompromiseEleven.Flags.sampleKey adj (tag adj y split) T u)
        (tag adj y split u) (tag adj y split x) (mode adj u x)) ≤ 0) : False := by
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
  apply BudgetTable.excludes_forms s forms checked B col count large (fun u _ => bound u) cap loops digon triangle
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
  exact valid

theorem excludes_root (loops : ∀ v, ¬ adj v v) (digon : ∀ u v, adj u v → ¬ adj v u)
    (triangle : ∀ u v w, adj u v → adj v w → ¬ adj w u)
    (d : ℕ) (regular : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d)
    (y : V) (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5 ≤ Fintype.card V)
    (split : Bool) (weights : Nat → Row)
    (checked : ∀ p : Fin 256, checkPalette (term (rootShape adj y split) weights)
      (admit (rootShape adj y split)) p.val = true) : False := by
  exact excludes_root_forms loops digon triangle y room split
    ⟨fun k a => bias (rootShape adj y split) a (weights k),
      fun k a b m => rate (rootShape adj y split) a b m (weights k)⟩ checked
    (fun _ _ u _ => root_population_le loops digon triangle d regular small y largest split u _)

end CH.CompromiseGeneric.MaxRoot

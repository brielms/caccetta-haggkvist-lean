import checkpoints.compromise_generic_20261201.cg_TwoGroupArithmetic
import checkpoints.compromise_generic_20261201.cg_TripleWitness
import checkpoints.compromise_generic_20261201.cg_SecondBudget
import checkpoints.compromise_generic_20261201.cg_RootReplay

namespace CH.CompromiseGeneric.TwoGroup
open Finset CH.CompromiseSeven BudgetTable MaxRoot Four
open CH.CompromiseEleven.Flags (mode sampleKey)

private theorem filter_inter {V : Type*} [DecidableEq V] (B S C : Finset V) (incl : C ⊆ B)
    (p q : V → Prop) [DecidablePred p] [DecidablePred q]
    (ps : ∀ x, p x ↔ x ∈ S) (qc : ∀ x ∈ B, q x ↔ x ∈ C) :
    B.filter (fun x => p x ∧ q x) = S ∩ C := by
  ext x
  simp only [mem_filter,mem_inter]
  exact ⟨fun h => ⟨(ps _).mp h.2.1,(qc _ h.1).mp h.2.2⟩,
    fun h => ⟨incl h.2,(ps _).mpr h.1,(qc _ (incl h.2)).mpr h.2⟩⟩

theorem excludes_no_return {V : Type*} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]
    (lo : ∀ u, ¬ adj u u) (di : ∀ u v, adj u v → ¬ adj v u)
    (tri : ∀ u v w, adj u v → adj v w → ¬ adj w u) (d : ℕ)
    (reg : ∀ v, (outN adj v).card = d) (small : SmallUpTo adj d) (y : V)
    (largest : ∀ v, (inN adj v).card ≤ (inN adj y).card) (room : 5 ≤ Fintype.card V)
    (tight : (neutral adj y).card < d) (none : mark adj y true = ∅) (w : Nat → Weights)
    (checked : ∀ p : Fin 256,
      checkPalette (affineTerm (extensions (rootShape adj y true)) (forms (rootShape adj y true) w))
        (admit (rootShape adj y true)) p.val = true) : False := by
  classical
  let B : Finset V := univ.erase y
  let A := outN adj y
  let K := available adj y
  let Z := neutral adj y
  let P := inN adj y
  let F := farSide adj y
  let col := tag adj y true
  let s := rootShape adj y true
  have row (x : V) : col x = 0 ↔ x ∈ A := (tag_zero y x true).trans (mem_outN _ _ _).symm
  have par (x : V) : col x = 3 ↔ x ∈ P := (tag_three di y x true).trans (mem_inN _ _ _).symm
  have nz (x : V) (hx : x ∈ B) : col x = 2 ↔ x ∈ Z := by
    simpa only [none,sdiff_empty] using tag_two (adj := adj) y x true (mem_erase.mp hx).1
  have inside (x : V) (hx : x ∈ B) : col x ≠ 3 ↔ x ∈ K := by
    change _ ↔ x ∈ B \ P
    simp only [mem_sdiff,hx,true_and]
    exact not_congr (par x)
  have far (x : V) (hx : x ∈ B) : col x ≠ 0 ↔ x ∈ F := by
    change _ ↔ x ∈ Z ∪ P
    rw [mem_union]
    constructor
    · intro no
      by_cases hp : x ∈ P
      · exact Or.inr hp
      · exact Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hp⟩,fun a => no ((row _).mpr a)⟩)
    · rintro (z | p) eq
      · exact (mem_sdiff.mp z).2 ((row _).mp eq)
      · exact (mem_sdiff.mp (rows_available di y ((row _).mp eq))).2 p
  have kb : K ⊆ B := sdiff_subset
  have zb : Z ⊆ B := (sdiff_subset : Z ⊆ K).trans kb
  have fb : F ⊆ B := by
    apply union_subset zb
    intro x hx
    exact mem_erase.mpr ⟨by rintro rfl; exact lo _ ((mem_inN _ _ _).mp hx),mem_univ _⟩
  apply excludes_root_forms lo di tri y room true (forms s w) checked
  intro T ht u hu
  obtain ⟨sub,three⟩ := mem_powersetCard.mp ht
  let key := sampleKey adj col T u
  let a := col u
  have ub : u ∈ B := sub hu
  have bound (v : V) (_ : v ∈ T) : col v < 4 := by dsimp [col,tag]; split_ifs <;> decide
  have witness {i : ℕ} (h : sees key i = true) := actual_head di col T three bound hu h
  have one (x : V) : mode adj u x = 1 ↔ x ∈ outN adj u := by simp only [mem_outN]; unfold mode; split_ifs <;> simp_all
  have two (x : V) : mode adj u x = 2 ↔ x ∈ inN adj u := by simp only [mem_inN]; unfold mode; split_ifs <;> simp_all
  apply joint_sum B col (mode adj u) s key a (w key)
  · exact root_population_le lo di tri d reg small y largest true u (w key).basic
  · intro pos
    have active : a = 0 ∨ sees key 0 = true := by
      by_contra! off
      simp [rowWeight,off] at pos
    have hits : (outN adj u ∩ A).Nonempty := by
      rcases active with r | h
      · exact row_hits_row di tri d reg y ((row _).mp r) tight
      · obtain ⟨v,_,arc,colour⟩ := witness h
        exact ⟨v,mem_inter.mpr ⟨(mem_outN _ _ _).mpr arc,(row _).mp colour⟩⟩
    rw [filter_inter B (inN adj u) K kb _ _ two inside,
      filter_inter B (outN adj u) A ((rows_available di y).trans kb) _ _ one (fun x _ => row x)]
    have b := budget lo di tri d reg small y u hits
    have side : (if u ∈ K then 4 else 1) = (if a = 3 then 1 else 4) := by
      by_cases h : a = 3
      · rw [ite_eq_right (fun ok => (inside _ ub).mpr ok h),ite_eq_left h]
      · rw [ite_eq_left ((inside _ ub).mp h),ite_eq_right h]
    rw [side] at b
    exact_mod_cast b
  · intro pos
    have active : a = 0 ∨ sees key 2 = true := by
      by_contra! off
      simp [neutralWeight,off] at pos
    have hits : (outN adj u ∩ Z).Nonempty := by
      rcases active with r | h
      · exact row_hits_neutral lo di tri d reg y ((row _).mp r)
      · obtain ⟨v,hv,arc,colour⟩ := witness h
        exact ⟨v,mem_inter.mpr ⟨(mem_outN _ _ _).mpr arc,(nz _ (sub hv)).mp colour⟩⟩
    rw [filter_inter B (inN adj u) F fb _ _ two far,filter_inter B (outN adj u) Z zb _ _ one nz]
    have b := neutral_budget lo di tri d reg small y u none tight.le hits
    have side : (if u ∈ F then 4 else 1) = (if a = 0 then 1 else 4) := by
      by_cases h : a = 0
      · rw [ite_eq_right (fun ok => (far _ ub).mpr ok h),ite_eq_left h]
      · rw [ite_eq_left ((far _ ub).mp h),ite_eq_right h]
    rw [side] at b
    change _ + 3*((outN adj y).card : ℤ) ≤ _
    rw [reg]
    exact_mod_cast b
  · intro pos
    have isRow : a = 0 := by by_contra no; simp [ceilingWeight,no] at pos
    have yu := (mem_outN _ _ _).mp ((row _).mp isRow)
    have mem : y ∈ inN adj u := (mem_inN _ _ _).mpr yu
    have pred : B.filter (fun x => mode adj u x = 2) = (inN adj u).erase y := by
      ext x; simp [B,two]
    rw [pred,card_erase_of_mem mem]
    have cp := row_ceiling lo di tri d reg small y none tight ((row _).mp isRow)
    change _ ≤ (((6*(neutral adj y).card+3*(inN adj y).card-5*(outN adj y).card-2)/3 : ℕ) : ℤ)
    rw [reg]
    have positive := card_pos.mpr ⟨y,mem⟩
    omega

end CH.CompromiseGeneric.TwoGroup

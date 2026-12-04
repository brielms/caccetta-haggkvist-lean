import checkpoints.compromise_generic_20261201.cg_TagSamples
import checkpoints.compromise_generic_20261201.cg_IndependentPacking

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

set_option maxHeartbeats 600000 in
theorem Context.legal_strong_sample (H : Context A s y) (F : ℕ → V) (root : F 4=y)
    (inj : ∀ i<5, ∀ j<5, F i=F j → i=j) :
    let c := tagCol A s y
    let m := mode A
    legal s false (c (F 0)) (c (F 1)) (c (F 2)) (c (F 3))
      (m (F 0) (F 1)) (m (F 0) (F 2)) (m (F 0) (F 3)) (m (F 1) (F 2)) (m (F 1) (F 3)) (m (F 2) (F 3))=true := by
  let col := tagCol A s y
  let c := sampleCol F col
  let m := sampleMode F (mode A)
  have away (i : ℕ) (hi : i<4) : F i≠y := by intro h; have := inj i (by omega) 4 (by decide) (h.trans root.symm); omega
  have ce (i : ℕ) (hi : i<4) : c i=col (F i) := col_four F col hi
  have me (i j : ℕ) (hi : i<4) (hj : j<4) : m i j=mode A (F i) (F j) := H.mode_four F hi hj
  have edge (i j : ℕ) (hi : i<5) (hj : j<5) : edge5 c m i j=true ↔ A (F i) (F j) := by
    by_cases pi : i=4 <;> by_cases pj : j=4
    · simp [edge5,pi,pj,root,H.loop]
    · have jl : j<4 := by omega
      simp [edge5,pi,pj,ce j jl,col,tag_row,root]
    · have il : i<4 := by omega
      simp [edge5,pi,pj,ce i il,col,H.tag_par,root]
    · simp [edge5,pi,pj,me i j (by omega) (by omega),H.one]
  have high (i : ℕ) (hi : i<5) : high5 c i=true ↔ (inN A (F i)).card=s.h := by
    by_cases p : i=4
    · simp [high5,p,root,H.full]
    · simp [high5,p,ce i (by omega),col,tag_rich]
  have weak := H.legal_sample F root inj
  dsimp only at weak ⊢
  unfold legal at weak ⊢
  rw [Bool.and_eq_true] at weak ⊢
  refine ⟨weak.1,List.all_eq_true.mpr ?_⟩
  intro i li; apply List.all_eq_true.mpr; intro j lj
  have old := List.all_eq_true.mp (List.all_eq_true.mp weak.2 i li) j lj
  have hi := List.mem_range.mp li
  have hj := List.mem_range.mp lj
  change localPair s true c m i j=true at old
  change localPair s false c m i j=true
  simp only [localPair,Bool.false_or,Bool.true_or,Bool.true_and,Bool.and_true,
    Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at old ⊢
  constructor
  · apply Bool.eq_false_iff.mpr
    change ¬(_ = true)
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq]
    rintro ⟨⟨⟨⟨⟨⟨ir,jr⟩,pa⟩,nz⟩,ri⟩,ar⟩,impossible⟩
    have wi : i<4 := by omega
    have wj : j<4 := by omega
    rw [ce i wi] at pa
    rw [ce j wj] at nz
    have cap := parent_neutral_capacity H.reg (H.zero _ H.full) ((H.tag_par _).mp pa)
      ((tag_neut _ (away j wj)).mp nz) ((edge i j hi hj).mp ar)
    rw [(high i hi).mp ri,H.neut,H.full] at cap
    omega
  by_cases inner : ((i=j ∨ high5 c i=false) ∨ (edge5 c m i j=true ∨ edge5 c m j i=true))
  · exact Or.inl inner
  obtain ⟨dense,miss⟩ := old.resolve_left inner
  refine Or.inr ⟨dense,List.all_eq_true.mpr ?_⟩
  intro x lx
  have hx := List.mem_range.mp lx
  have apart := List.all_eq_true.mp miss x lx
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,decide_eq_true_eq]
  refine ⟨by simpa only [Bool.not_eq_true'] using apart,?_⟩
  by_contra bad
  simp only [not_or] at bad inner
  obtain ⟨⟨⟨⟨⟨nfalse,short⟩,xi⟩,xj⟩,noIX⟩,noJX⟩ := bad
  have ri : high5 c i=true := by cases e : high5 c i <;> first | rfl | exact False.elim (inner.1.2 e)
  have rj : high5 c j=true := by cases e : high5 c j <;> first | rfl | exact False.elim (nfalse e)
  have diff {a b : ℕ} (ha : a<5) (hb : b<5) (dab : a≠b) : F a≠F b := fun eq => dab (inj _ ha _ hb eq)
  have ij : i≠j := inner.1.1
  have ix : i≠x := Ne.symm xi
  have jx : j≠x := Ne.symm xj
  have lift {a b : ℕ} (ha : a<5) (hb : b<5) (no : (¬edge5 c m a b=true) ∧ (¬edge5 c m b a=true)) :
      ¬(A (F a) (F b) ∨ A (F b) (F a)) :=
    fun rel => rel.elim (fun h => no.1 ((edge a b ha hb).mpr h)) (fun h => no.2 ((edge b a hb ha).mpr h))
  have ni := lift hi hj inner.2
  have nx := lift hi hx noIX
  have ny := lift hj hx noJX
  have bound := independent_three H.loop (diff hi hj ij) (diff hi hx ix) (diff hj hx jx)
    (H.zero _ ((high i hi).mp ri)) (H.zero _ ((high j hj).mp rj)) ni nx ny
  rw [H.reg.degree,H.reg.degree,H.reg.degree,H.order] at bound
  exact short (by omega)

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.legal_strong_sample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.legal_strong_sample
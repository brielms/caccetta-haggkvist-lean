import checkpoints.compromise_generic_20261201.cg_TagFrame

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode reverse_mode allowedArc allowedPair permitted)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

theorem Context.allowed (H : Context A s y) {u v : V} (uy : u≠y) (uv : A u v) :
    allowedArc (base (tagCol A s y u)) (base (tagCol A s y v))=true := by
  have miss : ¬(group (tagCol A s y u)=1 ∧ group (tagCol A s y v)=0) := by
    rintro ⟨uz,va⟩
    have m : u∈mark A y true := mem_filter.mpr ⟨(tag_neut u uy).mp uz,Or.inr
      ⟨v,mem_inter.mpr ⟨(mem_outN ..).mpr uv,(mem_outN ..).mpr ((tag_row v).mp va)⟩⟩⟩
    simp [H.zero y H.full] at m
  have ban := H.reg.triangle y u v
  simp only [allowedArc,base,tag_group] at *
  split_ifs <;> simp_all

theorem Context.pair (H : Context A s y) {u v : V} (uy : u≠y) (vy : v≠y) :
    allowedPair (base (tagCol A s y u)) (base (tagCol A s y v)) (mode A u v)=true := by
  have a := H.allowed (u:=u) (v:=v) uy
  have b := H.allowed (u:=v) (v:=u) vy
  by_cases p : A u v <;> by_cases q : A v u <;> simp_all [allowedPair,H.one,H.two]

def sampleCol (F : ℕ → V) (col : V → ℕ) := colour (col (F 0)) (col (F 1)) (col (F 2)) (col (F 3))

def sampleMode (F : ℕ → V) (m : V → V → ℕ) := modes (m (F 0) (F 1)) (m (F 0) (F 2)) (m (F 0) (F 3))
    (m (F 1) (F 2)) (m (F 1) (F 3)) (m (F 2) (F 3))

omit [Fintype V] [DecidableEq V] in
theorem col_four (F : ℕ → V) (col : V → ℕ) {i : ℕ} (hi : i<4) : sampleCol F col i=col (F i) := by
  interval_cases i <;> rfl

theorem Context.mode_four (H : Context A s y) (F : ℕ → V) {i j : ℕ} (hi : i<4) (hj : j<4) :
    sampleMode F (mode A) i j=mode A (F i) (F j) := by
  have self (v : V) : mode A v v=0 := by simp [mode,H.loop]
  interval_cases i <;> interval_cases j <;> simp [sampleMode,modes,reverse_mode H.reg.digon,self]

theorem Context.dense_shared (H : Context A s y) {u v : V} (uy : u≠y) (vy : v≠y)
    (eq : group (tagCol A s y u)=group (tagCol A s y v))
    (dense : group (tagCol A s y u)=2 ∨
      (if group (tagCol A s y u)=0 then s.d+s.z<2*s.d else s.z+s.h<2*s.d)) :
    (outN A u∩outN A v).Nonempty := by
  rcases dense with p | dens
  · exact ⟨y,mem_inter.mpr ⟨(mem_outN ..).mpr ((H.tag_par u).mp p),(mem_outN ..).mpr ((H.tag_par v).mp (eq ▸ p))⟩⟩
  have n := H.order
  unfold Frame.pop at n
  by_cases p : group (tagCol A s y u)=0
  · have m := row_overlap H.reg ((mem_outN ..).mpr ((tag_row u).mp p))
        ((mem_outN ..).mpr ((tag_row v).mp (eq ▸ p)))
    rw [H.full] at m; simp [p] at dens; apply card_pos.mp; omega
  by_cases pp : group (tagCol A s y u)=2
  · exact ⟨y,mem_inter.mpr ⟨(mem_outN ..).mpr ((H.tag_par u).mp pp),(mem_outN ..).mpr ((H.tag_par v).mp (eq ▸ pp))⟩⟩
  have z : group (tagCol A s y u)=1 := by rw [tag_group] at *; split_ifs at * <;> simp_all
  have m := neutral_overlap H.reg (H.zero y H.full) ((tag_neut u uy).mp z) ((tag_neut v vy).mp (eq ▸ z))
  simp [p] at dens; apply card_pos.mp; omega

theorem Context.legal_sample (H : Context A s y) (F : ℕ → V) (root : F 4=y)
    (inj : ∀ i<5, ∀ j<5, F i=F j → i=j) :
    let c := tagCol A s y
    let m := mode A
    legal s true (c (F 0)) (c (F 1)) (c (F 2)) (c (F 3))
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
  dsimp only
  unfold legal
  rw [Bool.and_eq_true]
  constructor
  · simp (disch := apply away <;> decide) only [permitted,H.pair,BudgetTable.triangle_modes H.reg.digon H.reg.triangle,Bool.true_and]
  apply List.all_eq_true.mpr; intro i hi; apply List.all_eq_true.mpr; intro j hj
  replace hi := List.mem_range.mp hi
  replace hj := List.mem_range.mp hj
  change localPair s true c m i j=true
  simp only [localPair,Bool.true_or,Bool.true_and,Bool.and_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',beq_iff_eq]
  by_cases ij : i=j
  · exact Or.inl (Or.inl (Or.inl ij))
  by_cases rich_ : high5 c i=true
  · by_cases related : A (F i) (F j) ∨ A (F j) (F i)
    · exact Or.inl (Or.inr (related.imp ((edge i j hi hj).mpr) ((edge j i hj hi).mpr)))
    right
    have ne : F i≠F j := fun e => ij (inj i hi j hj e)
    have zero := H.zero _ ((high i hi).mp rich_)
    have empty : ¬(outN A (F i)∩outN A (F j)).Nonempty := fun h => related (comparable_of_shared ne zero h)
    constructor
    · apply Bool.eq_false_iff.mpr
      intro den
      simp only [sameDense,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at den
      obtain ⟨⟨⟨ir,jr⟩,same⟩,dense⟩ := den
      have il : i<4 := by omega
      have jl : j<4 := by omega
      rw [ce i il,ce j jl] at same
      rw [ce i il] at dense
      apply empty (H.dense_shared (away i il) (away j jl) same ?_)
      change group (col (F i))=2 ∨ (if group (col (F i))=0 then _ else _)
      by_cases row : group (col (F i))=0 <;> simpa [row] using dense
    · apply List.all_eq_true.mpr
      intro x hx
      have xl := List.mem_range.mp hx
      simp only [Bool.not_eq_true',Bool.and_eq_false_imp]
      intro ix
      apply Bool.eq_false_iff.mpr; intro jx
      exact empty ⟨F x,mem_inter.mpr ⟨(mem_outN ..).mpr ((edge i x hi xl).mp ix),(mem_outN ..).mpr ((edge j x hj xl).mp jx)⟩⟩
  · exact Or.inl (Or.inl (Or.inr (Bool.eq_false_iff.mpr rich_)))

end CH.CompromiseGeneric.Tagged
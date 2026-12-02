import checkpoints.compromise_generic_20261201.cg_TagSamples
import checkpoints.compromise_generic_20261201.cg_TagRates

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven
open CH.CompromiseEleven.Flags (mode sorted_four)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y : V}

/-- Reindex the four labels in the checked coefficient by their actual vertices. -/
theorem Context.reindex (H : Context A s y) (F : ℕ → V) (col : V → ℕ)
    (w : ℕ → Weights) (g : PairMoment.Gram) (fee : ℕ) :
    score s w g fee (col (F 0)) (col (F 1)) (col (F 2)) (col (F 3))
      (mode A (F 0) (F 1)) (mode A (F 0) (F 2)) (mode A (F 0) (F 3))
      (mode A (F 1) (F 2)) (mode A (F 1) (F 3)) (mode A (F 2) (F 3))=
      sum4 (point s w g fee col (mode A)) (F 0) (F 1) (F 2) (F 3) := by
  have eq (i j k l : ℕ) (hi : i<4) (hj : j<4) (hk : k<4) (hl : l<4) :
      point s w g fee (sampleCol F col) (sampleMode F (mode A)) i j k l=
      point s w g fee col (mode A) (F i) (F j) (F k) (F l) := by
    simp (disch := omega) only [point,affine,charge,square,triple,extension,col_four,H.mode_four]
  change sum4 (point s w g fee (sampleCol F col) (sampleMode F (mode A))) 0 1 2 3=_
  simp (disch := decide) only [sum4,eq]

private def labels (a b c d y : V) : ℕ → V | 0=>a | 1=>b | 2=>c | 3=>d | _=>y

/-- A positive coefficient on every legal tagged sample excludes a zero-return
regular frame. All frame sizes, the affine forms and the Gram factors are free. -/
theorem Context.excludes (H : Context A s y) (room : 4≤s.pop) (w : ℕ → Weights)
    (g : PairMoment.Gram) (fs : ℕ → PairMoment.Factors) (idx : ℕ → ℕ → ℕ)
    (gram_ok : ∀ p x z, g p x z=PairMoment.dot (fs p) (idx p x) (idx p z))
    (checks : ∀ a b c d, a≤b → b≤c → c≤d → d<6 → palette s true (score s w g 0) a b c d=true) : False := by
  let B : Finset V := univ.erase y
  let col := tagCol A s y
  let m := mode A
  let f := point s w g 0 col m
  have pop : B.card=s.pop := H.size
  have pos (T : Finset V) (ht : T∈B.powersetCard 4) : 0<ordered T f := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,c1,c2,c3,shape⟩ := sorted_four T col sz
    have avoid (x : V) (hx : x∈T) : x≠y := (mem_erase.mp (sub hx)).1
    have ay := avoid a (shape ▸ by simp)
    have by_ := avoid b (shape ▸ by simp)
    have cy := avoid c (shape ▸ by simp)
    have dy := avoid d (shape ▸ by simp)
    let F := labels a b c d y
    have inj : ∀ i<5, ∀ j<5, F i=F j → i=j := by
      intro i hi j hj; interval_cases i <;> interval_cases j <;> simp_all [F,labels] <;> exact Ne.symm (by assumption)
    have legal_ := H.legal_sample F rfl inj
    have digit (u v : V) : mode A u v<3 := by unfold mode; split_ifs <;> decide
    have positive_ := positive s true (score s w g 0) _ _ _ _ _ _ _ _ _ _
      (checks _ _ _ _ c1 c2 c3 (tag_lt d)) ⟨digit _ _,digit _ _,digit _ _,digit _ _,digit _ _,digit _ _⟩ legal_
    rw [shape,ordered_four _ _ _ _ _ ab ac ad bc bd cd]
    exact (H.reindex F col w g 0) ▸ positive_
  have weight := Finset.sum_pos pos (powersetCard_nonempty.mpr (show 4≤B.card by omega))
  let tr := triple col m
  have le := triple_nonpos B (fun u b c => bias s (tr u b c) (w (key (tr u b c))))
    (fun u b c x => rate s (tr u b c) (w (key (tr u b c))) (extension col m u b c x))
    (fun _ hu _ hb _ hc _ _ _ => H.rates_le (mem_erase.mp hu).1 (mem_erase.mp hb).1 (mem_erase.mp hc).1 _)
  rw [pop] at le
  change (∑ T∈B.powersetCard 4,ordered T (affine s w col m))≤0 at le
  have sq := square_nonneg B fs idx col m
  have ident : g=(fun p x z => PairMoment.dot (fs p) (idx p x) (idx p z)) := funext fun p => funext fun x => funext (gram_ok p x)
  rw [←ident,pop] at sq
  simp only [f,point,ordered,Nat.cast_zero,zero_mul,add_zero,sum_sub_distrib,←mul_sum] at weight
  unfold ordered at le sq
  linarith only [le,sq,weight]

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.excludes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.excludes
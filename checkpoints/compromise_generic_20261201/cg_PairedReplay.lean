import checkpoints.compromise_generic_20261201.cg_PairedInterval
import checkpoints.compromise_generic_20261201.cg_PairedRates
import checkpoints.compromise_generic_20261201.cg_TagSamples

namespace CH.CompromiseGeneric.Paired
open Finset CH.CompromiseSeven MaxRoot
open Tagged (Context Frame ordered)
open CH.CompromiseEleven.Flags (mode permitted sorted_four)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {s : Frame} {y a : V}

def Certificate (s : Frame) (t : Nat) : Prop := ∃ w : Nat → Row, ∀ b c e f, b≤c → c≤e → e≤f → f<6 →
  palette (score s t w) b c e f=true

theorem sample_legal (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    {b c e f : V} (hb : b∈domain y a) (hc : c∈domain y a) (he : e∈domain y a) (hf : f∈domain y a) :
    let co := cell A y a
    legal (co b) (co c) (co e) (co f) (mode A b c) (mode A b e) (mode A b f) (mode A c e) (mode A c f) (mode A e f)=true := by
  have ok (j : Bool) :
      let co := fun x => side j (cell A y a x)
      permitted (co b) (co c) (co e) (co f) (mode A b c) (mode A b e) (mode A b f) (mode A c e) (mode A c f) (mode A e f)=true := by
    let v := root y a j
    have Hv : LocalMax A s v := by cases j <;> first | exact H | exact H.at_maximum full
    have pair {x z : V} (hx : x∈domain y a) (hz : z∈domain y a) :
        CH.CompromiseEleven.Flags.allowedPair (side j (cell A y a x)) (side j (cell A y a z)) (mode A x z)=true := by
      rw [axis_code H narrow edge full hx,axis_code H narrow edge full hz,code_eq (s:=s),code_eq (s:=s)]
      rw [domain_axis (y:=y) (a:=a) j] at hx hz
      exact Hv.pair (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp (mem_erase.mp hz).2).1
    simp only [permitted,pair hb hc,pair hb he,pair hb hf,pair hc he,pair hc hf,pair he hf,
      BudgetTable.triangle_modes H.reg.digon H.reg.triangle,Bool.true_and]
  simp only [legal,ok false,ok true,Bool.true_and]

theorem score_on_labels (H : LocalMax A s y) (F : Nat → V) (col : V → Nat) (k : Nat) (w : Nat → Row) :
    score s k w (col (F 0)) (col (F 1)) (col (F 2)) (col (F 3))
      (mode A (F 0) (F 1)) (mode A (F 0) (F 2)) (mode A (F 0) (F 3))
      (mode A (F 1) (F 2)) (mode A (F 1) (F 3)) (mode A (F 2) (F 3))=
      Tagged.sum4 (term s k w col (mode A)) (F 0) (F 1) (F 2) (F 3) := by
  have eq (i j l m : Nat) (hi : i<4) (hj : j<4) (hl : l<4) (hm : m<4) :
      term s k w (Tagged.sampleCol F col) (Tagged.sampleMode F (mode A)) i j l m=
      term s k w col (mode A) (F i) (F j) (F l) (F m) := by
    simp (disch := omega) only [term,Tagged.triple,Tagged.col_four,H.mode_four]
  change Tagged.sum4 (term s k w (Tagged.sampleCol F col) (Tagged.sampleMode F (mode A))) 0 1 2 3=_
  simp (disch := decide) only [Tagged.sum4,eq]

/-- The data for a pair of adjacent zero-return maxima suffice at every degree.
A checked positive score on all four-label samples contradicts the graph budgets. -/
theorem excludes (H : LocalMax A s y) (narrow : s.z<s.d) (edge : A y a) (full : Good A s a)
    (room : 5≤s.pop) (cert : Certificate s (outN A y∩outN A a).card) : False := by
  obtain ⟨w,checks⟩ := cert
  let B := domain y a
  let col := cell A y a
  let k := (outN A y∩outN A a).card
  have ya : a≠y := by rintro rfl; exact H.loop _ edge
  have pop : B.card=s.pop-1 := by
    dsimp only [B,domain]; rw [card_erase_of_mem (mem_erase.mpr ⟨ya,mem_univ _⟩),H.size]
  let tr := Tagged.triple col (mode A)
  have upper := Tagged.triple_nonpos B (fun u b c => bias s k (tr u b c) (w (Tagged.key (tr u b c))))
    (fun u b c x => rate (tr u b c) (w (Tagged.key (tr u b c))) (col x) (mode A u x))
    (fun _ hu _ hb _ hc _ _ _ => rates_le H narrow edge full hu hb hc _)
  rw [show B.card-3=s.pop-4 by omega] at upper
  change (∑ T∈B.powersetCard 4,ordered T (term s k w col (mode A)))≤0 at upper
  apply upper.not_gt
  apply sum_pos _ (powersetCard_nonempty.mpr (show 4≤B.card by omega))
  intro T ht
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
  obtain ⟨b,c,e,f,bc,be,bf,ce,cf,ef,c1,c2,c3,shape⟩ := sorted_four T col sz
  have hb : b∈B := sub (shape ▸ by simp)
  have hc : c∈B := sub (shape ▸ by simp)
  have he : e∈B := sub (shape ▸ by simp)
  have hf : f∈B := sub (shape ▸ by simp)
  have digit (u v : V) : mode A u v<3 := by unfold mode; split_ifs <;> decide
  have positive_ := positive (score s k w) _ _ _ _ _ _ _ _ _ _
    (checks _ _ _ _ c1 c2 c3 (cell_lt f)) ⟨digit _ _,digit _ _,digit _ _,digit _ _,digit _ _,digit _ _⟩
    (sample_legal H narrow edge full hb hc he hf)
  let F : Nat → V | 0=>b | 1=>c | 2=>e | _=>f
  rw [shape,Tagged.ordered_four _ _ _ _ _ bc be bf ce cf ef]
  exact (score_on_labels H F col k w) ▸ positive_

theorem excludes_zero (H : Context A s y) (pos : 0<s.d) (first : s.h=s.d+1) (narrow : s.z<s.d)
    (room : 5≤s.pop) (order : Fintype.card V≤3*s.d)
    (proofs : ∀ t, 3*(s.d-s.z)<t → t+3*(s.d-s.z)<s.d → Certificate s t) : False := by
  obtain ⟨u,v,hi,hv,uv⟩ := H.maximum_arc pos first order
  have U := H.at_maximum hi
  have interval := U.paired_interval narrow uv hv
  exact excludes (LocalMax.from_context U) narrow uv ⟨hv,H.zero v hv⟩ room (proofs _ interval.1 interval.2)

end CH.CompromiseGeneric.Paired

/-- info: 'CH.CompromiseGeneric.Paired.excludes_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Paired.excludes_zero

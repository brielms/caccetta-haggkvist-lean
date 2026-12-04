import checkpoints.compromise_eighteen_20261202.max20.ZeroMaxima
import checkpoints.compromise_generic_20261201.cg_TagExclusion
import checkpoints.compromise_generic_20261201.cg_StrongTags

namespace CH.CompromiseGeneric.Tagged
open Finset CH.CompromiseSeven MaxRoot
open CH.CompromiseEleven.Flags (mode sorted_four)
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]
variable {s : Frame} {y : V}

/-- A vertex adjacent to a maximum has strictly smaller indegree when the
interval for adjacent zero-return maxima is empty. -/
theorem Context.incident_below (H : Context A s y) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) {v : V} (edge : A y v ∨ A v y) : (inN A v).card<s.h := by
  by_contra! large
  have full := le_antisymm (H.cap v) large
  have localY := Paired.LocalMax.from_context H
  have good : Paired.Good A s v := ⟨full,H.zero v full⟩
  rcases edge with e | e
  · exact Paired.no_arc_of_width localY narrow width good e
  · exact Paired.no_arc_of_width (localY.at_maximum good) narrow width ⟨H.full,H.zero y H.full⟩ e

theorem Context.tag_away_from_odd_ends (H : Context A s y) (narrow : s.z<s.d)
    (width : s.d≤6*(s.d-s.z)+1) (v : V) : tagCol A s y v≠1 ∧ tagCol A s y v≠5 := by
  by_cases head : A y v
  · have lt := H.incident_below narrow width (Or.inl head)
    simp [tagCol,head,lt.ne]
  by_cases parent : A v y
  · have lt := H.incident_below narrow width (Or.inr parent)
    simp [tagCol,head,parent,lt.ne]
  · simp only [tagCol,head,parent,ite_false]
    split_ifs <;> decide

/-- It suffices to check a tagged score on palettes attained by four
distinct nonroot vertices. Population identities and pair squares still use
all four-sets. -/
theorem Context.excludes_on (H : Context A s y) (room : 4≤s.pop)
    (w : ℕ → Weights) (g : PairMoment.Gram) (fs : ℕ → PairMoment.Factors) (idx : ℕ → ℕ → ℕ)
    (gram_ok : ∀ p x z, g p x z=PairMoment.dot (fs p) (idx p x) (idx p z))
    (positive_ : ∀ a b c d : V, a≠b → a≠c → a≠d → b≠c → b≠d → c≠d →
      a≠y → b≠y → c≠y → d≠y →
      let col := tagCol A s y
      col a≤col b → col b≤col c → col c≤col d →
      0<score s w g 0 (col a) (col b) (col c) (col d) (mode A a b)
        (mode A a c) (mode A a d) (mode A b c) (mode A b d) (mode A c d)) : False := by
  let B : Finset V := univ.erase y
  let col := tagCol A s y
  let m := mode A
  let f := point s w g 0 col m
  have pop : B.card=s.pop := H.size
  have pos (T : Finset V) (ht : T∈B.powersetCard 4) : 0<ordered T f := by
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp ht
    obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,c1,c2,c3,shape⟩ := sorted_four T col sz
    have avoid (x : V) (hx : x∈T) : x≠y := (mem_erase.mp (sub hx)).1
    have val := positive_ a b c d ab ac ad bc bd cd (avoid a (shape ▸ by simp))
      (avoid b (shape ▸ by simp)) (avoid c (shape ▸ by simp)) (avoid d (shape ▸ by simp)) c1 c2 c3
    let F : ℕ → V | 0 => a | 1 => b | 2 => c | _ => d
    rw [shape,ordered_four _ _ _ _ _ ab ac ad bc bd cd]
    exact (H.reindex F col w g 0) ▸ val
  have weight := Finset.sum_pos pos (powersetCard_nonempty.mpr (show 4≤B.card by omega))
  let tr := triple col m
  have le := triple_nonpos B (fun u b c => bias s (tr u b c) (w (key (tr u b c))))
    (fun u b c x => rate s (tr u b c) (w (key (tr u b c))) (extension col m u b c x))
    (fun _ hu _ hb _ hc _ _ _ => H.rates_le (mem_erase.mp hu).1 (mem_erase.mp hb).1 (mem_erase.mp hc).1 _)
  rw [pop] at le
  change (∑ T∈B.powersetCard 4,ordered T (affine s w col m))≤0 at le
  have sq := square_nonneg B fs idx col m
  have ident : g=(fun p x z => PairMoment.dot (fs p) (idx p x) (idx p z)) :=
    funext fun p => funext fun x => funext (gram_ok p x)
  rw [←ident,pop] at sq
  simp only [f,point,Nat.cast_zero,zero_mul,add_zero,ordered,sum_sub_distrib,←mul_sum] at weight
  unfold ordered at le sq
  linarith only [le,sq,weight]

end CH.CompromiseGeneric.Tagged

/-- info: 'CH.CompromiseGeneric.Tagged.Context.excludes_on' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.Tagged.Context.excludes_on

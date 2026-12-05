import checkpoints.shen_extension.ReturnRectangleDensity

/-!
The isolated crossed returns and both exterior blockers can coexist with
global degree balance. For each t ≥ 18 this constructs a directed graph
on 3*t labels with the required degrees at all nine marked vertices.
Vertex 9 exhibits exactly where the minimum-outdegree hypothesis fails.
-/
namespace LeanCH.BR.CrossedReturnRepairBoundaryTest
open Finset BRq2 BRq3 BR45 BRsGen

-- In order: x,a,b,h,k,u,v,w,z. All other arcs on these nine are missing.
def seed (i j : ℕ) : Bool := decide ((i,j) ∈
  [(1,0),(2,0),(0,3),(0,4),(1,3),(2,4),(3,5),(5,2),
   (4,6),(6,1),(7,5),(7,6),(5,8),(6,8)])
def target (t v : ℕ) := if v = 0 then t-1 else t
def dOut (v : ℕ) := (outN seed (range 9) v).card
def dIn (v : ℕ) := (inN seed (range 9) v).card

def pad (t i j : ℕ) : Bool :=
  if i < 9 ∧ j < 9 then seed i j else decide (
    (i < 9 ∧ 9+t ≤ j ∧ j < 9+t+(target t i - dOut i)) ∨
    (j < 9 ∧ 9 ≤ i ∧ i < 9+(target t j - dIn j)))

theorem keeps_seed {t i j} (hi : i < 9) (hj : j < 9) : pad t i j = seed i j := by
  simp [pad,hi,hj]

theorem internal {t i j k} (ij : pad t i j = true) (jk : pad t j k = true) : j < 9 := by
  by_contra! high
  have joff : ¬ j < 9 := by omega
  simp [pad,joff] at ij jk
  have cost : target t k ≤ t := by unfold target; split <;> omega
  omega

private theorem degree_bound : ∀ v : Fin 9, dOut v ≤ 3 ∧ dIn v ≤ 3 := by decide

theorem marked_degrees {t v} (size : 9 ≤ t) (anchor : v < 9) :
    (outN (pad t) (range (3*t)) v).card = target t v ∧
    (inN (pad t) (range (3*t)) v).card = target t v := by
  have deg := degree_bound ⟨v,anchor⟩
  change dOut v ≤ 3 ∧ dIn v ≤ 3 at deg
  have floor : 3 ≤ target t v := by unfold target; split <;> omega
  have cap : target t v ≤ t := by unfold target; split <;> omega
  let O := outN seed (range 9) v
  let I := inN seed (range 9) v
  let sinks := Ico (9+t) (9+t+(target t v - dOut v))
  let sources := Ico 9 (9+(target t v - dIn v))
  have outgoing : outN (pad t) (range (3*t)) v = O ∪ sinks := by
    ext j
    by_cases hj : j < 9
    · simp [O,sinks,mem_outN,keeps_seed anchor hj,show j<3*t by omega,hj,show ¬9+t≤j by omega]
    · simp [O,sinks,mem_outN,pad,anchor,hj,show ¬9≤v by omega]
      omega
  have incoming : inN (pad t) (range (3*t)) v = I ∪ sources := by
    ext j
    by_cases hj : j < 9
    · simp [I,sources,mem_inN,keeps_seed hj anchor,show j<3*t by omega,hj,show ¬9≤j by omega]
    · simp [I,sources,mem_inN,pad,anchor,hj]
      omega
  have od : Disjoint O sinks := disjoint_left.mpr (fun j hm hs => by
    have small := mem_range.mp (outN_subset hm)
    have big := (mem_Ico.mp hs).1
    omega)
  have idis : Disjoint I sources := disjoint_left.mpr (fun j hm hs => by
    have small := mem_range.mp (mem_inN.mp hm).1
    have big := (mem_Ico.mp hs).1
    omega)
  rw [outgoing,incoming,card_union_of_disjoint od,card_union_of_disjoint idis]
  change dOut v + sinks.card = _ ∧ dIn v + sources.card = _
  simp only [sinks,sources,Nat.card_Ico]
  omega

private theorem seed_safe : (∀ a : Fin 9, seed a a ≠ true) ∧
    (∀ a b : Fin 9, seed a b = true → seed b a ≠ true) ∧
    (∀ a b c : Fin 9, seed a b = true → seed b c = true → seed c a ≠ true) := by decide

theorem isolated {t j} :
    (pad t 3 j = true ∧ pad t j 2 = true ↔ j = 5) ∧
    (pad t 4 j = true ∧ pad t j 1 = true ↔ j = 6) := by
  constructor <;> constructor
  · rintro ⟨p,q⟩
    have small := internal p q
    rw [keeps_seed (by decide) small] at p
    rw [keeps_seed small (by decide)] at q
    interval_cases j <;> simp_all [seed]
  · rintro rfl
    simp [pad,seed]
  · rintro ⟨p,q⟩
    have small := internal p q
    rw [keeps_seed (by decide) small] at p
    rw [keeps_seed small (by decide)] at q
    interval_cases j <;> simp_all [seed]
  · rintro rfl
    simp [pad,seed]

open CrossedReturnRepair FragmentScoreEquality
def labels : Labels := ⟨1,2,3,4,5,6⟩

theorem routed {t} (size : 9 ≤ t) : Routed (pad t) (range (3*t)) t 0 labels := by
  have here : ∀ i, i < 9 → i < 3*t := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [labels,mem_inN,pad,seed,here 1 (by decide),here 2 (by decide)]
  · simp [labels,mem_outN,pad,seed,here 3 (by decide),here 4 (by decide)]
  · exact ⟨(marked_degrees size (v := 1) (by decide)).1,
        (marked_degrees size (v := 2) (by decide)).1⟩
  · exact ⟨(marked_degrees size (v := 3) (by decide)).1,
        (marked_degrees size (v := 4) (by decide)).1⟩
  · simp [labels,pad,seed]
  · simp [labels,turnInterior,mem_inN,mem_outN,pad,seed,here 5 (by decide),here 6 (by decide)]
  · simp [labels,pad,seed]
  · decide

theorem no_extra {t} : ¬ extraReturn (pad t) (range (3*t)) 0 labels := by
  rintro ⟨i,mem,returns⟩
  have h := (mem_sdiff.mp (mem_inter.mp mem).1).2
  rcases returns with r | r
  · have eq := (isolated (t := t)).1.mp r
    subst i
    exact h (by simp [labels])
  · have eq := (isolated (t := t)).2.mp r
    subst i
    exact h (by simp [labels])

/-- Reflect the nine labels in a second copy, leaving the two banks fixed.
Overlaying the reversed copy balances every bank vertex. -/
def offset (t : ℕ) := 9+2*t
def swap (t i : ℕ) :=
  if i < 9 then offset t+i
  else if offset t ≤ i ∧ i < offset t+9 then i-offset t else i

theorem inv (t i) : swap t (swap t i) = i := by
  unfold swap offset
  split_ifs <;> omega

def doubled (t i j : ℕ) := pad t i j || pad t (swap t j) (swap t i)

theorem reflects {t i j} : doubled t (swap t i) (swap t j) = doubled t j i := by
  simp [doubled,inv,Bool.or_comm]

private theorem endpoints {t i j} (e : pad t i j = true) :
    (i < 9 ∨ j < 9) ∧ i < offset t ∧ j < offset t := by
  have ai : target t i ≤ t := by unfold target; split <;> omega
  have aj : target t j ≤ t := by unfold target; split <;> omega
  unfold pad at e
  split at e <;> simp_all [offset] <;> omega

private theorem reflected_off {t i j} (e : pad t (swap t j) (swap t i) = true) :
    9 ≤ i ∧ 9 ≤ j := by
  obtain ⟨_,a,b⟩ := endpoints e
  unfold swap at a b
  split_ifs at a b <;> omega

private theorem fixed_row {t i j} (hi : i < 9 ∨ j < 9) : doubled t i j = pad t i j := by
  have off : pad t (swap t j) (swap t i) ≠ true := fun e => by
    obtain ⟨a,b⟩ := reflected_off e
    omega
  simp [doubled,Bool.eq_false_iff.mpr off]

theorem lifted_anchor {t i} (_size : 18 ≤ t) (hi : i < 9) :
    outN (doubled t) (range (3*t)) i = outN (pad t) (range (3*t)) i ∧
    inN (doubled t) (range (3*t)) i = inN (pad t) (range (3*t)) i := by
  constructor
  · ext j; simp [mem_outN,fixed_row (Or.inl hi)]
  · ext j; simp [mem_inN,fixed_row (Or.inr hi)]

private theorem swap_room {t i} (size : 18 ≤ t) (hi : i < 3*t) : swap t i < 3*t := by
  unfold swap offset
  split_ifs <;> omega

private theorem mirror_card {t i} (size : 18 ≤ t) :
    (inN (doubled t) (range (3*t)) (swap t i)).card =
      (outN (doubled t) (range (3*t)) i).card := by
  have image_eq : (outN (doubled t) (range (3*t)) i).image (swap t) =
      inN (doubled t) (range (3*t)) (swap t i) := by
    ext j
    constructor
    · rintro hj
      obtain ⟨k,km,rfl⟩ := mem_image.mp hj
      obtain ⟨ku,arc⟩ := mem_outN.mp km
      exact mem_inN.mpr ⟨mem_range.mpr (swap_room size (mem_range.mp ku)),reflects.trans arc⟩
    · intro hj
      obtain ⟨ju,arc⟩ := mem_inN.mp hj
      refine mem_image.mpr ⟨swap t j, mem_outN.mpr ⟨mem_range.mpr (swap_room size (mem_range.mp ju)),?_⟩,inv ..⟩
      have eq := reflects (t := t) (i := swap t i) (j := j)
      rw [inv] at eq
      exact eq.trans arc
  rw [←image_eq,card_image_of_injective _ (Function.LeftInverse.injective (inv t))]

theorem global_balance {t} (size : 18 ≤ t) (i : ℕ) :
    (inN (doubled t) (range (3*t)) i).card = (outN (doubled t) (range (3*t)) i).card := by
  have old {k} (hk : k < 9) :
      (inN (doubled t) (range (3*t)) k).card = (outN (doubled t) (range (3*t)) k).card := by
    obtain ⟨o,n⟩ := lifted_anchor size hk
    rw [o,n]
    obtain ⟨a,b⟩ := marked_degrees (by omega : 9 ≤ t) hk
    exact b.trans a.symm
  by_cases first : i < 9
  · exact old first
  by_cases second : offset t ≤ i ∧ i < offset t+9
  · have small : swap t i < 9 := by simp [swap,first,second]; omega
    have p := mirror_card (i := i) size
    have q := mirror_card (i := swap t i) size
    rw [inv] at q
    exact q.trans ((old small).symm.trans p)
  · simpa [swap,first,second] using mirror_card (i := i) size

private theorem pad_loop {t a} (h : pad t a a = true) : False := by
  have ha := internal h h
  exact seed_safe.1 ⟨_,ha⟩ (keeps_seed ha ha ▸ h)

private theorem pad_digon {t a b} (p : pad t a b = true) (q : pad t b a = true) : False := by
  have ha := internal q p
  have hb := internal p q
  exact seed_safe.2.1 ⟨_,ha⟩ ⟨_,hb⟩ (keeps_seed ha hb ▸ p) (keeps_seed hb ha ▸ q)

private theorem pad_triangle {t a b c} (p : pad t a b = true) (q : pad t b c = true)
    (r : pad t c a = true) : False := by
  have ha := internal r p
  have hb := internal p q
  have hc := internal q r
  exact seed_safe.2.2 ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩ (keeps_seed ha hb ▸ p)
    (keeps_seed hb hc ▸ q) (keeps_seed hc ha ▸ r)

private theorem mixed {t a b c d} (p : pad t a b = true)
    (q : pad t (swap t a) (swap t c) = true) (r : pad t (swap t d) (swap t b) = true) : False := by
  have := (endpoints p).1
  have := (reflected_off q).2
  have := (reflected_off r).1
  omega

private theorem dual_mixed {t a b c d} (p : pad t (swap t b) (swap t a) = true)
    (q : pad t c a = true) (r : pad t b d = true) : False := by
  have split := (endpoints p).1
  have ca := (endpoints q).2.2
  have cb := (endpoints r).2.1
  unfold swap offset at split
  unfold offset at ca cb
  split_ifs at split <;> omega

theorem doubled_safe {t} : QFree (doubled t) (range (3*t)) 3 := by
  intro a k pos lim walk
  have cs : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases cs with rfl | rfl | rfl
  · cases walk with | step _ e rest =>
      cases rest
      simp only [doubled,Bool.or_eq_true] at e
      exact e.elim pad_loop pad_loop
  · cases walk with | step _ e rest =>
      cases rest with | step _ f last =>
        cases last
        simp only [doubled,Bool.or_eq_true] at e f
        rcases e with e|e <;> rcases f with f|f
        · exact pad_digon e f
        · exact mixed e f f
        · exact mixed f e e
        · exact pad_digon e f
  · cases walk with | step _ e rest =>
      cases rest with | step _ f more =>
        cases more with | step _ g last =>
          cases last
          simp only [doubled,Bool.or_eq_true] at e f g
          rcases e with e|e <;> rcases f with f|f <;> rcases g with g|g
          all_goals first | exact pad_triangle e f g | exact pad_triangle g f e |
            exact mixed e g f | exact mixed g f e | exact mixed f e g |
            exact dual_mixed e g f | exact dual_mixed g f e | exact dual_mixed f e g

private theorem from_anchor {t i j} (hi : i < 9) : doubled t i j = pad t i j :=
  fixed_row (Or.inl hi)
private theorem into_anchor {t i j} (hj : j < 9) : doubled t i j = pad t i j :=
  fixed_row (Or.inr hj)

theorem doubled_site {t} (size : 18 ≤ t) :
    Routed (doubled t) (range (3*t)) t 0 labels ∧ ¬ extraReturn (doubled t) (range (3*t)) 0 labels ∧
    BlockedRow (doubled t) (range (3*t)) t 0 5 6 7 ∧
    BlockedRow (fun i j => doubled t j i) (range (3*t)) t 0 5 6 8 := by
  have s : 9 ≤ t := by omega
  have r := routed s
  have banks := lifted_anchor size (i := 0) (by decide)
  have neutral : turnInterior (doubled t) (range (3*t)) 0 = turnInterior (pad t) (range (3*t)) 0 := by
    simp [turnInterior,banks]
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨banks.2 ▸ r.parents, banks.1 ▸ r.heads,?_,?_,?_,neutral ▸ r.neutral,?_,r.distinct⟩
    · simpa only [(lifted_anchor size (i := 1) (by decide)).1, (lifted_anchor size (i := 2) (by decide)).1,
        labels] using (show _ from r.parentDegrees)
    · simpa only [(lifted_anchor size (i := 3) (by decide)).1, (lifted_anchor size (i := 4) (by decide)).1,
        labels] using (show _ from r.headDegrees)
    · simp [labels,from_anchor (by decide : 1 < 9),from_anchor (by decide : 2 < 9),pad,seed]
    · simp [labels,from_anchor (by decide : 3 < 9),from_anchor (by decide : 4 < 9),
        from_anchor (by decide : 5 < 9),from_anchor (by decide : 6 < 9),pad,seed]
  · simpa only [extraReturn,labels,neutral,from_anchor (by decide : 3 < 9),from_anchor (by decide : 4 < 9),
      into_anchor (by decide : 1 < 9),into_anchor (by decide : 2 < 9)] using (no_extra (t := t))
  · refine Or.inr ⟨?_,?_,?_,?_⟩
    · simp [mem_inN,from_anchor (by decide : 7 < 9),pad,seed]
    · exact (congrArg Finset.card (lifted_anchor size (i := 7) (by decide)).1).trans
        (marked_degrees s (v := 7) (by decide)).1
    all_goals simp [from_anchor (by decide : 7 < 9),pad,seed]
  · refine Or.inr ⟨?_,?_,?_,?_⟩
    · simp [mem_inN,into_anchor (by decide : 8 < 9),pad,seed]
    · exact (congrArg Finset.card (lifted_anchor size (i := 8) (by decide)).2).trans
        (marked_degrees s (v := 8) (by decide)).2
    all_goals simp [into_anchor (by decide : 8 < 9),pad,seed]

theorem low_exterior {t} (size : 18 ≤ t) : (outN (doubled t) (range (3*t)) 9).card ≤ 9 := by
  have off (j : ℕ) : pad t j 9 = false := by
    simp [pad,show ¬9+t ≤ 9 by omega]
  have fix9 : swap t 9 = 9 := by simp [swap,offset,show ¬9+2*t ≤ 9 by omega]
  have sub : outN (doubled t) (range (3*t)) 9 ⊆ range 9 := by
    intro j hj
    obtain ⟨_,e⟩ := mem_outN.mp hj
    simp [doubled,fix9,off] at e
    exact mem_range.mpr ((endpoints e).1.resolve_left (by decide))
  simpa using card_le_card sub

theorem opposed_site {t} (size : 18 ≤ t) : Opposed (doubled t) (range (3*t)) t 0 labels := by
  obtain ⟨_,_,forward,backward⟩ := doubled_site size
  refine ⟨7,?_,8,?_,by decide,forward,backward,?_,?_⟩
  · simp [exterior,survivors,labels,show 7 < 3*t by omega]
  · simp [exterior,survivors,labels,show 8 < 3*t by omega]
  · have sub : ({5,6} : Finset ℕ) ⊆ outN (doubled t) {0,5,6} 7 := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_) <;>
        simp [mem_outN,from_anchor (by decide : 7 < 9),pad,seed]
    exact le_trans (by decide : 2 ≤ ({5,6} : Finset ℕ).card) (card_le_card sub)
  · have sub : ({5,6} : Finset ℕ) ⊆ inN (doubled t) {0,5,6} 8 := by
      refine insert_subset ?_ (singleton_subset_iff.mpr ?_) <;>
        simp [mem_inN,into_anchor (by decide : 8 < 9),pad,seed]
    exact le_trans (by decide : 2 ≤ ({5,6} : Finset ℕ).card) (card_le_card sub)

/-- A symbolic control for arguments restricted to the marked degrees,
the two routes, both blocked rows and global balance. -/
theorem balanced_example {t} (size : 18 ≤ t) :
    ∃ D : CH.Digraph, QFree D (range (3*t)) 3 ∧
      (∀ i ∈ range (3*t), (inN D (range (3*t)) i).card = (outN D (range (3*t)) i).card) ∧
      (∀ i < 9, (outN D (range (3*t)) i).card = target t i) ∧
      Routed D (range (3*t)) t 0 labels ∧ ¬ extraReturn D (range (3*t)) 0 labels ∧
      Opposed D (range (3*t)) t 0 labels ∧
      ¬ OneShortCarrier D (range (3*t)) 3 t 0 := by
  obtain ⟨routed,isolated,_,_⟩ := doubled_site size
  refine ⟨doubled t,doubled_safe,fun i _ => global_balance size i,?_,
    routed,isolated,opposed_site size,?_⟩
  · intro i hi
    rw [(lifted_anchor size hi).1]
    exact (marked_degrees (by omega) hi).1
  · intro carrier
    have low := low_exterior size
    have high := carrier.other 9 (mem_range.mpr (by omega)) (by decide)
    omega

#print axioms balanced_example
open ReturnPruning

private theorem high_in_core {t i W} (size : 18 ≤ t)
    (ip : t ≤ (outN (doubled t) W i).card) :
    i ∈ range 9 ∪ Ico (offset t) (offset t+9) := by
  have slim (j : ℕ) : target t j ≤ t := by unfold target; split <;> omega
  have lift {j} (sm : swap t j < 9) : j ∈ Ico (offset t) (offset t+9) := by
    unfold swap at sm
    simp only [mem_Ico]
    unfold offset at *
    split_ifs at sm <;> omega
  by_contra off
  have old : ¬i < 9 := fun hi => off (mem_union_left _ (mem_range.mpr hi))
  have mir : ¬(offset t ≤ i ∧ i < offset t+9) := fun hi => off (mem_union_right _ (mem_Ico.mpr hi))
  have fix : swap t i = i := by simp [swap,old,mir]
  have fromBank {v j : ℕ} (high : ¬v < 9) (arc : pad t v j = true) :
      j < 9 ∧ v < 9+t := by
    simp [pad,high] at arc
    exact ⟨arc.1,by have := slim j; omega⟩
  have intoBank {j v : ℕ} (high : ¬v < 9) (arc : pad t j v = true) :
      j < 9 ∧ 9+t ≤ v := by
    simp [pad,high] at arc
    exact ⟨arc.1,arc.2.1⟩
  by_cases source : i < 9+t
  · have sub : outN (doubled t) W i ⊆ range 9 := by
      intro j jm
      have edge := (mem_outN.mp jm).2
      simp only [doubled,fix,Bool.or_eq_true] at edge
      rcases edge with arc|arc
      · exact mem_range.mpr (fromBank old arc).1
      · exact False.elim ((Nat.not_le_of_gt source) (intoBank old arc).2)
    have b := card_le_card sub
    rw [card_range] at b
    omega
  · have sub : outN (doubled t) W i ⊆ Ico (offset t) (offset t+9) := by
      intro j jm
      have edge := (mem_outN.mp jm).2
      simp only [doubled,fix,Bool.or_eq_true] at edge
      rcases edge with arc|arc
      · exact False.elim (source (fromBank old arc).2)
      · exact lift (intoBank old arc).1
    have b := card_le_card sub
    simp only [Nat.card_Ico,Nat.add_sub_cancel_left] at b
    omega

/-- The balanced isolated-return control from the preceding repair fails
the new two-round conclusion throughout its unbounded parameter range. -/
theorem control_fails_pruning {t} (size : 18 ≤ t) :
    peel (doubled t) (peel (doubled t) ((range (3*t)).erase 0) t) t = ∅ ∧
    ¬ Law (doubled t) (range (3*t)) t 0 := by
  let K := range 9 ∪ Ico (offset t) (offset t+9)
  let W := (range (3*t)).erase 0
  let C := peel (doubled t) W t
  have lim : K.card ≤ 18 := by
    have u := card_union_le (range 9) (Ico (offset t) (offset t+9))
    simp only [card_range,Nat.card_Ico,Nat.add_sub_cancel_left] at u
    exact u
  have stay : C ⊆ K := fun i hi => high_in_core size (mem_filter.mp hi).2
  have cx : 0 ∉ C := fun h => (mem_erase.mp (peel_sub h)).1 rfl
  have zero : 0 ∈ K := mem_union_left _ (mem_range.mpr (by decide))
  have ccap := card_le_card (show C ⊆ K.erase 0 from fun i hi =>
    mem_erase.mpr ⟨fun eq => cx (eq ▸ hi),stay hi⟩)
  have := card_erase_add_one zero
  have empty : peel (doubled t) C t = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v vm
    have high := (mem_filter.mp vm).2
    have low := card_le_card (outN_subset : outN (doubled t) C v ⊆ C)
    omega
  refine ⟨empty,?_⟩
  intro law
  have heads := law.exact_heads
  change peel (doubled t) C t = _ at heads
  rw [empty] at heads
  obtain ⟨site,_,_,_⟩ := doubled_site size
  have hit := site.heads.1
  rw [← heads] at hit
  exact notMem_empty _ hit

private theorem seed_parents : ∀ a : Fin 9, seed a 0 = true → (a:ℕ)=1 ∨ (a:ℕ)=2 := by decide
private theorem seed_heads : ∀ a : Fin 9, seed 0 a = true → (a:ℕ)=3 ∨ (a:ℕ)=4 := by decide

/-- In this balanced family every missing cell with two tight endpoints
has a unique intermediate, even though there are repeated cells elsewhere. -/
theorem tight_cells_unique {t p h} (size : 18 ≤ t) (pm : p ∈ inN (doubled t) (range (3*t)) 0)
    (hm : h ∈ outN (doubled t) (range (3*t)) 0)
    (pd : (outN (doubled t) (range (3*t)) p).card=t)
    (hd : (outN (doubled t) (range (3*t)) h).card=t) (miss : doubled t p h ≠ true) :
    ∃! j, doubled t h j=true ∧ doubled t j p=true := by
  have pa := (mem_inN.mp pm).2
  have ha := (mem_outN.mp hm).2
  rw [into_anchor (by decide : 0 < 9)] at pa
  rw [from_anchor (by decide : 0 < 9)] at ha
  have small {i} (core : i ∈ range 9 ∪ Ico (offset t) (offset t+9)) (off : i < offset t) : i < 9 :=
    (mem_union.mp core).elim mem_range.mp (fun bound => False.elim (off.not_ge (mem_Ico.mp bound).1))
  have pi := small (high_in_core size pd.ge) (endpoints pa).2.1
  have hi := small (high_in_core size hd.ge) (endpoints ha).2.2
  rw [keeps_seed pi (by decide)] at pa
  rw [keeps_seed (by decide) hi] at ha
  have ps : p=1 ∨ p=2 := seed_parents ⟨p,pi⟩ pa
  have hs : h=3 ∨ h=4 := seed_heads ⟨h,hi⟩ ha
  rcases ps with rfl|rfl <;> rcases hs with rfl|rfl
  · exact False.elim (miss (by simp [from_anchor (by decide : 1 < 9),pad,seed]))
  · refine ⟨6,?_,?_⟩
    · simpa only [from_anchor (by decide : 4 < 9),into_anchor (by decide : 1 < 9)] using
        (isolated (t := t) (j := 6)).2.mpr rfl
    · intro j ret
      rw [from_anchor (by decide : 4 < 9),into_anchor (by decide : 1 < 9)] at ret
      exact (isolated (t := t)).2.mp ret
  · refine ⟨5,?_,?_⟩
    · simpa only [from_anchor (by decide : 3 < 9),into_anchor (by decide : 2 < 9)] using
        (isolated (t := t) (j := 5)).1.mpr rfl
    · intro j ret
      rw [from_anchor (by decide : 3 < 9),into_anchor (by decide : 2 < 9)] at ret
      exact (isolated (t := t)).1.mp ret
  · exact False.elim (miss (by simp [from_anchor (by decide : 2 < 9),pad,seed]))

theorem control_repeats {t} (size : 18 ≤ t) : ReturnRectangles.Repeats (doubled t) (range (3*t)) 0 := by
  let h := 9+t
  have within : h < 3*t := by dsimp [h]; omega
  have staysP : swap t 9 = 9 := by simp [swap,offset,show ¬9+2*t ≤ 9 by omega]
  have staysH : swap t h = h := by
    simp [h,swap,offset,show ¬9+t < 9 by omega,show ¬9+2*t ≤ 9+t by omega]
  have sink (a) (ha : a < 9) : pad t a h=true := by
    have deg := (degree_bound ⟨a,ha⟩).1
    change dOut a ≤ 3 at deg
    have tg : 3 < target t a := by unfold target; split <;> omega
    simp [pad,h,ha,show ¬9+t < 9 by omega]
    omega
  have source (a) (ha : a < 9) : pad t 9 a=true := by
    have deg := (degree_bound ⟨a,ha⟩).2
    change dIn a ≤ 3 at deg
    have tg : 3 < target t a := by unfold target; split <;> omega
    simp [pad,ha]
    omega
  have pm : 9 ∈ inN (doubled t) (range (3*t)) 0 := mem_inN.mpr
    ⟨mem_range.mpr (by omega), (into_anchor (by decide) : doubled t 9 0=pad t 9 0).trans (source 0 (by decide))⟩
  have hm : h ∈ outN (doubled t) (range (3*t)) 0 := mem_outN.mpr
    ⟨mem_range.mpr within,(from_anchor (by decide) : doubled t 0 h=pad t 0 h).trans (sink 0 (by decide))⟩
  have miss : doubled t 9 h ≠ true := by simp [doubled,staysP,staysH,pad,h,show ¬9+t < 9 by omega]
  have relay (a) (ha : a < 9) :
      offset t+a ∈ turnInterior (doubled t) (range (3*t)) 0 ∧
      (9,h) ∈ ReturnRectangles.rectangle (doubled t) (range (3*t)) 0 (offset t+a) := by
    let j := offset t+a
    have large : offset t ≤ j := by dsimp [j]; omega
    have jn : j < 3*t := by dsimp [j,offset]; omega
    have jhi : ¬j < 9 := by dsimp [j,offset]; omega
    have mirror : swap t j = a := by simp [j,swap,offset,show ¬9+2*t+a < 9 by omega,ha]
    have ox : pad t j 0 ≠ true := fun e => (endpoints e).2.1.not_ge large
    have xo : pad t 0 j ≠ true := fun e => (endpoints e).2.2.not_ge large
    refine ⟨mem_sdiff.mpr ⟨mem_range.mpr jn,?_⟩,mem_product.mpr ⟨mem_outN.mpr ⟨pm,?_⟩,mem_inN.mpr ⟨hm,?_⟩⟩⟩
    · change j ∉ insert 0 (inN (doubled t) (range (3*t)) 0 ∪ outN (doubled t) (range (3*t)) 0)
      simp [mem_inN,mem_outN,into_anchor (by decide : 0 < 9),from_anchor (by decide : 0 < 9),ox,xo,
        show j ≠ 0 by omega]
    · change doubled t j 9 = true
      simp [doubled,mirror,staysP,source a ha]
    · change doubled t h j = true
      simp [doubled,mirror,staysH,sink a ha]
  have r0 := relay 0 (by decide)
  have r1 := relay 1 (by decide)
  exact ⟨(9,h),mem_filter.mpr ⟨mem_product.mpr ⟨pm,hm⟩,miss⟩,_,r0.1,_,r1.1,by omega,r0.2,r1.2⟩

#print axioms tight_cells_unique
#print axioms control_repeats
#print axioms control_fails_pruning
end LeanCH.BR.CrossedReturnRepairBoundaryTest

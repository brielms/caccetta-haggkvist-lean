import checkpoints.shen_extension.FlatParentColumns
import checkpoints.shen_extension.FlatTurnMatrix
import checkpoints.shen_extension.JointShortcut

namespace LeanCH.BR.CrossedReturnRepair
open Finset BRq2 BRq3 BR45 BRsGen FragmentScoreEquality JointShortcut BypassRepair

structure Labels where
  a : ℕ
  b : ℕ
  h : ℕ
  k : ℕ
  u : ℕ
  v : ℕ

structure Routed (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) (L : Labels) : Prop where
  parents : L.a ∈ inN D U x ∧ L.b ∈ inN D U x
  heads : L.h ∈ outN D U x ∧ L.k ∈ outN D U x
  parentDegrees : (outN D U L.a).card = t ∧ (outN D U L.b).card = t
  headDegrees : (outN D U L.h).card = t ∧ (outN D U L.k).card = t
  table : D L.a L.h = true ∧ D L.b L.h ≠ true ∧ D L.b L.k = true ∧ D L.a L.k ≠ true
  neutral : L.u ∈ turnInterior D U x ∧ L.v ∈ turnInterior D U x
  paths : (D L.h L.u = true ∧ D L.u L.b = true) ∧ (D L.k L.v = true ∧ D L.v L.a = true)
  distinct : L.u ≠ L.v

theorem route {D U t x} (cross : CrossedTightParents D U t x) (turns : TurnTable D U x) :
    ∃ L, Routed D U t x L := by
  obtain ⟨a, am, b, bm, h, hm, k, km, ah, bh, bk, ak⟩ := cross
  obtain ⟨ap, ad⟩ := mem_filter.mp am
  obtain ⟨bp, bd⟩ := mem_filter.mp bm
  obtain ⟨hh, hd⟩ := mem_filter.mp hm
  obtain ⟨kh, kd⟩ := mem_filter.mp km
  obtain ⟨u, um, hu, ub⟩ := (turns.entry b bp h hh).mp bh
  obtain ⟨v, vm, kv, va⟩ := (turns.entry a ap k kh).mp ak
  refine ⟨⟨a,b,h,k,u,v⟩, ⟨ap,bp⟩, ⟨hh,kh⟩, ⟨ad,bd⟩, ⟨hd,kd⟩,
    ⟨ah,bh,bk,ak⟩, ⟨um,vm⟩, ⟨⟨hu,ub⟩,kv,va⟩, ?_⟩
  change u ≠ v
  rintro rfl
  exact ((turns.entry b bp k kh).mpr ⟨u,um,kv,ub⟩) bk

/-- A missing column becomes usable precisely when the survivor set contains
no return of length two. The old common intermediate is x. -/
noncomputable def opened (D : CH.Digraph) (U W : Finset ℕ) (x p : ℕ) : Finset ℕ := by
  classical
  exact (outN D U x).filter (fun h => h ∈ W ∧ D p h ≠ true ∧ ¬ Walk D W h p 2)

noncomputable def patches (D : CH.Digraph) (U W : Finset ℕ) (x : ℕ) : Finset Arc := by
  classical
  exact ((inN D U x ×ˢ W).filter (fun j => j.2 ∈ opened D U W x j.1))

private theorem patch_mem {D U W x p h} :
    (p,h) ∈ patches D U W x ↔ p ∈ inN D U x ∧ h ∈ opened D U W x p := by
  classical
  simp only [patches, mem_filter, mem_product]
  constructor
  · rintro ⟨⟨pm,_⟩,hm⟩
    exact ⟨pm,hm⟩
  · rintro ⟨pm,hm⟩
    exact ⟨⟨pm,(mem_filter.mp hm).2.1⟩,hm⟩

theorem patches_safe {D U W x} (free : QFree D U 3) (sub : W ⊆ U) (xm : x ∈ U) :
    QFree (install D (patches D U W x)) W 3 := by
  classical
  have data (j : Arc) (jm : j ∈ patches D U W x) :=
    patch_mem.mp (show (j.1,j.2) ∈ patches D U W x from jm)
  apply (kin_iff free (by decide) sub (fun _ _ e => e)
    (fun j jm => (mem_filter.mp (data j jm).2).2.1)
    (fun _ => x) (fun _ => 0) (fun _ _ => xm)
    (fun j jm => (mem_outN.mp (mem_filter.mp (data j jm).2).1).2)
    (fun _ _ j jm _ => (mem_inN.mp (data j jm).1).2)).mpr
  exact fun j jm => (mem_filter.mp (data j jm).2).2.2.2

/-- Completeness within the same edit: old arcs stay installed and all fresh
arcs run from a parent of x to a surviving head of x. -/
theorem patches_maximal {D U W x} {F : Finset Arc}
    (safe : QFree (install D F) W 3)
    (sites : ∀ j ∈ F, j.1 ∈ W ∧ j.1 ∈ inN D U x ∧ j.2 ∈ W ∧
      j.2 ∈ outN D U x ∧ D j.1 j.2 ≠ true) : F ⊆ patches D U W x := by
  classical
  intro j jm
  obtain ⟨pw,pm,hw,hh,off⟩ := sites j jm
  refine patch_mem.mpr ⟨pm,mem_filter.mpr ⟨hh,hw,off,?_⟩⟩
  intro ret
  have path := walk_sub (fun i k => @install_old D F i k) ret
  exact safe j.1 3 (by decide) le_rfl (.step hw (install_new jm) path)

theorem patched_row {D U W x p} :
    (outN (install D (patches D U W x)) W p).card =
      (outN D W p).card + (if p ∈ inN D U x then (opened D U W x p).card else 0) := by
  classical
  let A := opened D U W x p
  by_cases pm : p ∈ inN D U x
  · have row : outN (install D (patches D U W x)) W p = outN D W p ∪ A := by
      ext h
      simp only [mem_outN, mem_union, JointShortcut.install, Bool.or_eq_true,
        decide_eq_true_eq, patch_mem, pm, true_and, A]
      constructor
      · rintro ⟨hw,old | fresh⟩
        · exact Or.inl ⟨hw,old⟩
        · exact Or.inr fresh
      · rintro (⟨hw,old⟩ | fresh)
        · exact ⟨hw,Or.inl old⟩
        · exact ⟨(mem_filter.mp fresh).2.1,Or.inr fresh⟩
    have dis : Disjoint (outN D W p) A := disjoint_left.mpr
      (fun _ old fresh => (mem_filter.mp fresh).2.2.1 (mem_outN.mp old).2)
    rw [row,card_union_of_disjoint dis,ite_eq_left pm]
  · have row : outN (install D (patches D U W x)) W p = outN D W p := by
      ext h
      simp [mem_outN, JointShortcut.install, patch_mem, pm]
    simp [row,pm]

def survivors (U : Finset ℕ) (x u v : ℕ) := U.erase x \ {u,v}

/-- The parent bill counts every distinct newly available head. Off the
parent bank only a tight common predecessor can miss the reduced quota. -/
def BlockedRow (D : CH.Digraph) (U : Finset ℕ) (t x u v w : ℕ) : Prop :=
  (w ∈ inN D U x ∧ (outN D U w).card + (opened D U (survivors U x u v) x w).card <
    t + (outN D {u,v} w).card) ∨
  (w ∉ inN D U x ∧ (outN D U w).card = t ∧ D w u = true ∧ D w v = true)

private theorem neutral_erase {D U x z} (zm : z ∈ turnInterior D U x) : z ∈ U.erase x :=
  mem_erase.mpr ⟨fun eq => (mem_sdiff.mp zm).2 (mem_insert.mpr (.inl eq)),(mem_sdiff.mp zm).1⟩

theorem row_iff {D U t x u v w} (xm : x ∈ U) (um : u ∈ U.erase x) (vm : v ∈ U.erase x)
    (ne : u ≠ v) (wm : w ∈ survivors U x u v) (degree : t ≤ (outN D U w).card) :
    (outN (install D (patches D U (survivors U x u v) x)) (survivors U x u v) w).card < t-1 ↔
      BlockedRow D U t x u v w := by
  classical
  have wu := mem_of_mem_erase (mem_sdiff.mp wm).1
  have sub : ({u,v} : Finset ℕ) ⊆ U.erase x := insert_subset um (singleton_subset_iff.mpr vm)
  have split := card_outN_union (D := D)
    (show Disjoint {u,v} (survivors U x u v) from disjoint_sdiff) w
  rw [show {u,v} ∪ survivors U x u v = U.erase x from union_sdiff_of_subset sub] at split
  have size : ({u,v} : Finset ℕ).card = 2 := by simp [ne]
  have bound := card_le_card (outN_subset : outN D {u,v} w ⊆ {u,v})
  rw [size] at bound
  have both : (outN D {u,v} w).card = 2 ↔ D w u = true ∧ D w v = true := by
    constructor
    · intro eq
      have same := eq_of_subset_of_card_le (outN_subset : outN D {u,v} w ⊆ {u,v}) (by omega)
      exact ⟨(mem_outN.mp (same ▸ (by simp : u ∈ ({u,v} : Finset ℕ)))).2,
        (mem_outN.mp (same ▸ (by simp : v ∈ ({u,v} : Finset ℕ)))).2⟩
    · rintro ⟨a,b⟩
      have same : ({u,v} : Finset ℕ) ⊆ outN D {u,v} w := insert_subset
        (mem_outN.mpr ⟨by simp,a⟩) (singleton_subset_iff.mpr (mem_outN.mpr ⟨by simp,b⟩))
      have := card_le_card same
      omega
  rw [patched_row]
  unfold BlockedRow
  by_cases parent : w ∈ inN D U x
  · have hit := mem_outN.mpr ⟨xm,(mem_inN.mp parent).2⟩
    have erase := card_erase_add_one (s := outN D U w) hit
    rw [outN_erase] at split
    simp only [parent,true_and,not_true_eq_false,false_and,or_false,ite_true]
    omega
  · have off : x ∉ outN D U w := fun hit => parent (mem_inN.mpr ⟨wu,(mem_outN.mp hit).2⟩)
    rw [outN_erase,erase_eq_of_notMem off] at split
    simp only [parent,false_and,not_false_eq_true,true_and,false_or,ite_false,Nat.add_zero,← both]
    omega

/-- If deletion and the common-parent shortcuts leave no blocker, the edited
graph itself witnesses the lower-quota host. -/
theorem repaired_host {D U t x u v} (carrier : OneShortCarrier D U 3 t x)
    (room : U.card ≤ 3 * t) (um : u ∈ U.erase x) (vm : v ∈ U.erase x) (ne : u ≠ v)
    (live : (survivors U x u v).Nonempty)
    (clear : ∀ w ∈ survivors U x u v, ¬ BlockedRow D U t x u v w) :
    ¬ NoHost 3 (t-1) := by
  let W := survivors U x u v
  have sub : ({u,v} : Finset ℕ) ⊆ U.erase x := insert_subset um (singleton_subset_iff.mpr vm)
  have diff := card_sdiff_of_subset sub
  have erase := card_erase_add_one carrier.marked
  have size : ({u,v} : Finset ℕ).card = 2 := by simp [ne]
  intro lower
  apply lower (install D (patches D U W x)) W live (by dsimp [W,survivors]; omega)
    (patches_safe carrier.free (sdiff_subset.trans (erase_subset x U)) carrier.marked)
  intro w wm
  have old := mem_erase.mp (mem_sdiff.mp wm).1
  exact Nat.le_of_not_gt (fun low => clear w wm
    ((row_iff carrier.marked um vm ne wm (carrier.other w old.2 old.1)).mp low))

#print axioms patches_safe
#print axioms patches_maximal
#print axioms row_iff
#print axioms repaired_host

/-- This parent needs one replacement, yet every head it misses still has
a two-step return through a surviving neutral label. -/
def DetourBill (D : CH.Digraph) (U W : Finset ℕ) (x p lost : ℕ) : Prop :=
  D p lost = true ∧ ∀ h ∈ outN D U x, D p h ≠ true →
    ∃ z ∈ W ∩ turnInterior D U x, D h z = true ∧ D z p = true

private theorem endpoint_bill {D U t x u v p lost other}
    (free : QFree D U 3) (xm : x ∈ U) (pm : p ∈ inN D U x)
    (degree : (outN D U p).card = t) (off : D p other ≠ true)
    (order : ({u,v} : Finset ℕ) = {lost,other})
    (heads : outN D U x ⊆ survivors U x u v) (blocked : BlockedRow D U t x u v p) :
    DetourBill D U (survivors U x u v) x p lost := by
  classical
  obtain ⟨_,bill⟩ := blocked.resolve_right (fun bad => bad.1 pm)
  rw [degree,order] at bill
  have sub : outN D {lost,other} p ⊆ {lost} := by
    intro z hz
    rcases mem_insert.mp (outN_subset hz) with eq | eq
    · exact mem_singleton.mpr eq
    · exact False.elim (off ((mem_singleton.mp eq) ▸ (mem_outN.mp hz).2))
  have cap := card_le_card sub
  rw [card_singleton] at cap
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (outN D {lost,other} p).card by omega)
  refine ⟨mem_singleton.mp (sub hi) ▸ (mem_outN.mp hi).2, ?_⟩
  intro h hh miss
  have ret : Walk D (survivors U x u v) h p 2 := by
    by_contra absent
    have hit : h ∈ opened D U (survivors U x u v) x p := mem_filter.mpr ⟨hh,heads hh,miss,absent⟩
    have := card_pos.mpr ⟨h,hit⟩
    omega
  obtain ⟨z,w,_,zp⟩ := ret.unsnoc
  cases w with
  | step zw hz rest =>
    cases rest
    have zu := mem_of_mem_erase (mem_sdiff.mp zw).1
    exact ⟨z,mem_inter.mpr ⟨zw,interior_neutral free xm hh pm zu (.step zu hz (.refl _))
      (.step (mem_inN.mp pm).1 zp (.refl _)) (by decide) (by decide) (by decide)⟩,hz,zp⟩

def ExternalOrDetour (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) (L : Labels) : Prop :=
  let W := survivors U x L.u L.v
  (∃ w ∈ W, w ≠ L.a ∧ w ≠ L.b ∧ w ≠ L.h ∧ w ≠ L.k ∧ BlockedRow D U t x L.u L.v w) ∨
  DetourBill D U W x L.a L.u ∨ DetourBill D U W x L.b L.v

theorem routed_obstruction {D U t x L} (carrier : OneShortCarrier D U 3 t x)
    (room : U.card ≤ 3 * t) (lower : NoHost 3 (t - 1)) (r : Routed D U t x L) :
    ExternalOrDetour D U t x L := by
  classical
  have free := carrier.free
  have xm := carrier.marked
  have um := neutral_erase r.neutral.1
  have vm := neutral_erase r.neutral.2
  have inU {i} (hi : i ∈ turnInterior D U x) := (mem_sdiff.mp hi).1
  have heads : outN D U x ⊆ survivors U x L.u L.v := by
    intro y hy
    have off {z} (hn : z ∈ turnInterior D U x) : y ≠ z := fun eq =>
      (mem_sdiff.mp hn).2 (mem_insert.mpr (.inr (mem_union_right _ (eq ▸ hy))))
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => loopfree free (by decide) xm
      (eq ▸ (mem_outN.mp hy).2),outN_subset hy⟩,by simp [off r.neutral.1,off r.neutral.2]⟩
  have unpaid : ∃ w ∈ survivors U x L.u L.v, BlockedRow D U t x L.u L.v w := by
    by_contra! clear
    exact repaired_host carrier room um vm r.distinct ⟨L.h,heads r.heads.1⟩ clear lower
  obtain ⟨w,wm,bill⟩ := unpaid
  by_cases a : w = L.a
  · subst w
    exact Or.inr (.inl (endpoint_bill free xm r.parents.1 r.parentDegrees.1
      (digonfree free (by decide) (inU r.neutral.2) (mem_inN.mp r.parents.1).1 r.paths.2.2)
      rfl heads bill))
  by_cases b : w = L.b
  · subst w
    exact Or.inr (.inr (endpoint_bill free xm r.parents.2 r.parentDegrees.2
      (digonfree free (by decide) (inU r.neutral.1) (mem_inN.mp r.parents.2).1 r.paths.1.2)
      (Finset.pair_comm _ _) heads bill))
  have nonhead {y z p} (hh : y ∈ outN D U x) (zz : z ∈ U) (pp : p ∈ U)
      (zp : D z p = true) (py : D p y = true) (yz : D y z = true) : False :=
    free y 3 (by decide) le_rfl (.step zz yz (.step pp zp (.step (outN_subset hh) py (.refl _))))
  have outside {y} (hh : y ∈ outN D U x) (eq : w = y) :
      D y L.u = true ∧ D y L.v = true := by
    subst w
    have notParent : y ∉ inN D U x := fun pm => digonfree free (by decide) xm (outN_subset hh)
      (mem_outN.mp hh).2 (mem_inN.mp pm).2
    exact (bill.resolve_left (fun bad => notParent bad.1)).2.2
  exact Or.inl ⟨w,wm,a,b,
    fun eq => nonhead r.heads.1 (inU r.neutral.2) (mem_inN.mp r.parents.1).1
      r.paths.2.2 r.table.1 (outside r.heads.1 eq).2,
    fun eq => nonhead r.heads.2 (inU r.neutral.1) (mem_inN.mp r.parents.2).1
      r.paths.1.2 r.table.2.2.1 (outside r.heads.2 eq).1,bill⟩

/-- The unedited exterior can stand the deletion. Each marked parent
either avoids its extra loss or has lost all returns from its opposite head. -/
def LocalCut (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ L, Routed D U t x L ∧
    let W := survivors U x L.u L.v
    (∀ w ∈ W, w ≠ L.a → w ≠ L.b → w ≠ L.h → w ≠ L.k → t-1 ≤ (outN D W w).card) ∧
    (D L.a L.u ≠ true ∨ ¬ Walk D W L.k L.a 2) ∧
    (D L.b L.v ≠ true ∨ ¬ Walk D W L.h L.b 2)

theorem local_cut_host {D U t x} (carrier : OneShortCarrier D U 3 t x)
    (room : U.card ≤ 3 * t) (site : LocalCut D U t x) : ¬ NoHost 3 (t-1) := by
  obtain ⟨L,rt,paid,left,right⟩ := site
  intro lower
  let W := survivors U x L.u L.v
  have clash {p h lost} (hh : h ∈ outN D U x)
      (fresh : D p h ≠ true) (surv : p ∈ W) (gate : D p lost ≠ true ∨ ¬ Walk D W h p 2)
      (bill : DetourBill D U W x p lost) : False := by
    obtain ⟨z,zm,hz,zp⟩ := bill.2 h hh fresh
    exact (gate.resolve_left (fun off => off bill.1)) (.step (mem_inter.mp zm).1 hz (.step surv zp (.refl p)))
  have parents : inN D U x ⊆ W := by
    intro p pm
    have off {z} (zm : z ∈ turnInterior D U x) : p ≠ z := fun eq =>
      (mem_sdiff.mp zm).2 (mem_insert.mpr (.inr (mem_union_left _ (eq ▸ pm))))
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun eq => loopfree carrier.free (by decide) carrier.marked
      (eq ▸ (mem_inN.mp pm).2),(mem_inN.mp pm).1⟩,by simp [off rt.neutral.1,off rt.neutral.2]⟩
  rcases routed_obstruction carrier room lower rt with ⟨w,wm,wa,wb,wh,wk,bill⟩ | bad | bad
  · have deg := paid w wm wa wb wh wk
    have old := mem_erase.mp (mem_sdiff.mp wm).1
    have low := (row_iff carrier.marked (neutral_erase rt.neutral.1) (neutral_erase rt.neutral.2)
      rt.distinct wm (carrier.other w old.2 old.1)).mpr bill
    rw [patched_row] at low
    omega
  · exact clash rt.heads.2 rt.table.2.2.2 (parents rt.parents.1) left bad
  · exact clash rt.heads.1 rt.table.2.1 (parents rt.parents.2) right bad

def Labels.flip (L : Labels) : Labels := ⟨L.k,L.h,L.b,L.a,L.u,L.v⟩

private theorem flipped {D U t x L} (r : Routed D U t x L)
    (balance : ∀ w ∈ U, (inN D U w).card = (outN D U w).card) :
    Routed (fun i j => D j i) U t x L.flip := by
  have same : turnInterior (fun i j => D j i) U x = turnInterior D U x := by
    change U \ insert x (outN D U x ∪ inN D U x) = U \ insert x (inN D U x ∪ outN D U x)
    rw [union_comm]
  refine ⟨⟨r.heads.2,r.heads.1⟩,⟨r.parents.2,r.parents.1⟩,
    ⟨(balance _ (outN_subset r.heads.2)).trans r.headDegrees.2,
      (balance _ (outN_subset r.heads.1)).trans r.headDegrees.1⟩,
    ⟨(balance _ (mem_inN.mp r.parents.2).1).trans r.parentDegrees.2,
      (balance _ (mem_inN.mp r.parents.1).1).trans r.parentDegrees.1⟩,
    ⟨r.table.2.2.1,r.table.2.1,r.table.1,r.table.2.2.2⟩, ?_,
    ⟨⟨r.paths.1.2,r.paths.1.1⟩,r.paths.2.2,r.paths.2.1⟩,r.distinct⟩
  rw [same]
  exact r.neutral

def exterior (U : Finset ℕ) (x : ℕ) (L : Labels) :=
  survivors U x L.u L.v \ {L.a,L.b,L.h,L.k}

def extraReturn (D : CH.Digraph) (U : Finset ℕ) (x : ℕ) (L : Labels) : Prop :=
  ∃ z ∈ survivors U x L.u L.v ∩ turnInterior D U x,
    (D L.h z = true ∧ D z L.b = true) ∨ (D L.k z = true ∧ D z L.a = true)

private theorem second_loss {D U t x L} (carrier : OneShortCarrier D U 3 t x)
    (r : Routed D U t x L) (ob : ExternalOrDetour D U t x L) :
    extraReturn D U x L ∨ ∃ w ∈ exterior U x L, BlockedRow D U t x L.u L.v w ∧
      2 ≤ (outN D {x,L.u,L.v} w).card := by
  rcases ob with ⟨w,wm,wa,wb,wh,wk,bill⟩ | ba | bb
  · right
    refine ⟨w,mem_sdiff.mpr ⟨wm,by simp [wa,wb,wh,wk]⟩,bill,?_⟩
    let B : Finset ℕ := {x,L.u,L.v}
    have bu : B ⊆ U := insert_subset carrier.marked (insert_subset (mem_sdiff.mp r.neutral.1).1
      (singleton_subset_iff.mpr (mem_sdiff.mp r.neutral.2).1))
    have same : survivors U x L.u L.v = U \ B := by
      ext y
      simp [survivors,B]
      tauto
    have split := card_outN_union (D := D) (show Disjoint B (U \ B) from disjoint_sdiff) w
    rw [union_sdiff_of_subset bu,← same] at split
    have old := mem_erase.mp (mem_sdiff.mp wm).1
    have degree := carrier.other w old.2 old.1
    have low := (row_iff carrier.marked (neutral_erase r.neutral.1) (neutral_erase r.neutral.2)
      r.distinct wm degree).mpr bill
    rw [patched_row] at low
    change 2 ≤ (outN D B w).card
    omega
  · obtain ⟨z,zm,kz,za⟩ := ba.2 L.k r.heads.2 r.table.2.2.2
    exact Or.inl ⟨z,zm,Or.inr ⟨kz,za⟩⟩
  · obtain ⟨z,zm,hz,zb⟩ := bb.2 L.h r.heads.1 r.table.2.1
    exact Or.inl ⟨z,zm,Or.inl ⟨hz,zb⟩⟩

/-- Two distinct exterior rows block the edits in opposite orientations.
The degree bills and both incidences refer to the same erased triple. -/
def Opposed (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) (L : Labels) : Prop :=
  ∃ w ∈ exterior U x L, ∃ z ∈ exterior U x L, w ≠ z ∧
    BlockedRow D U t x L.u L.v w ∧ BlockedRow (fun i j => D j i) U t x L.u L.v z ∧
    2 ≤ (outN D {x,L.u,L.v} w).card ∧ 2 ≤ (inN D {x,L.u,L.v} z).card

theorem extra_or_opposed {D U t x L} (carrier : OneShortCarrier D U 3 t x)
    (balance : ∀ w ∈ U, (inN D U w).card = (outN D U w).card)
    (room : U.card ≤ 3 * t) (lower : NoHost 3 (t - 1)) (r : Routed D U t x L) :
    extraReturn D U x L ∨ Opposed D U t x L := by
  let E : CH.Digraph := fun i j => D j i
  have reverse : OneShortCarrier E U 3 t x :=
    ⟨carrier.free.reverse,carrier.marked,fun w wm off => (carrier.other w wm off).trans_eq
      (balance w wm).symm,carrier.remaining⟩
  rcases second_loss carrier r (routed_obstruction carrier room lower r) with alt | ⟨w,wm,wb,wc⟩
  · exact Or.inl alt
  have rr := flipped r balance
  rcases second_loss reverse rr (routed_obstruction reverse room lower rr) with ⟨z,zm,ar⟩ | ⟨z,zm,zb,zc⟩
  · left
    have neutral : turnInterior E U x = turnInterior D U x := by
      change U \ insert x (outN D U x ∪ inN D U x) = U \ insert x (inN D U x ∪ outN D U x)
      rw [union_comm]
    refine ⟨z,mem_inter.mpr ⟨(mem_inter.mp zm).1,neutral ▸ (mem_inter.mp zm).2⟩,?_⟩
    rcases ar with ⟨uz,zu⟩ | ⟨uz,zu⟩
    · exact Or.inl ⟨zu,uz⟩
    · exact Or.inr ⟨zu,uz⟩
  · right
    have ez : z ∈ exterior U x L := by
      obtain ⟨surv,off⟩ := mem_sdiff.mp zm
      refine mem_sdiff.mpr ⟨surv,?_⟩
      simp only [Labels.flip,mem_insert,mem_singleton] at off ⊢
      tauto
    refine ⟨w,wm,z,ez,?_,wb,zb,wc,zc⟩
    rintro rfl
    let B : Finset ℕ := {x,L.u,L.v}
    have bu : B ⊆ U := insert_subset carrier.marked (insert_subset (mem_sdiff.mp r.neutral.1).1
      (singleton_subset_iff.mpr (mem_sdiff.mp r.neutral.2).1))
    have wu := mem_of_mem_erase (mem_sdiff.mp (mem_sdiff.mp wm).1).1
    have dis : Disjoint (outN D B w) (inN D B w) := disjoint_left.mpr (fun y hy iy =>
      digonfree carrier.free (by decide) wu (bu (outN_subset hy)) (mem_outN.mp hy).2 (mem_inN.mp iy).2)
    have bound : (outN D B w ∪ inN D B w).card ≤ B.card := card_le_card (union_subset (outN_subset : outN D B w ⊆ B)
      (filter_subset (fun y => D y w = true) B : inN D B w ⊆ B))
    rw [card_union_of_disjoint dis] at bound
    have size : B.card ≤ 3 := (card_insert_le ..).trans
      (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
    change 2 ≤ (inN D B w).card at zc
    change 2 ≤ (outN D B w).card at wc
    omega

/-- Every choice of the two intermediates is tested on its own survivor set. -/
structure Frontier (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop where
  routes : ∃ L, Routed D U t x L
  obstruction : ∀ L, Routed D U t x L → ExternalOrDetour D U t x L
  attachments : ∀ L, Routed D U t x L → extraReturn D U x L ∨ Opposed D U t x L
  excludes_local : ¬ LocalCut D U t x

@[aesop safe forward (immediate := [cell, flat, carrier, cross, turns, lower]) (rule_sets := [CHGraphFamilies])]
theorem on_bank {q r} {X : ShenMinimumOrder.Source q r} {m : BypassBankReplay.Cell}
    (cell : BypassBankReplay.Marked X m) (flat : FlatErasure X.D (X.V \ m.bank) q (r - 1) m.x)
    (carrier : OneShortCarrier X.D (X.V \ m.bank) q (r - 1) m.x)
    (cross : CrossedTightParents X.D (X.V \ m.bank) (r - 1) m.x)
    (turns : TurnTable X.D (X.V \ m.bank) m.x) (lower : NoHost q (r - 2)) :
    Frontier X.D (X.V \ m.bank) (r-1) m.x := by
  have cut := flat.cutoff_eq
  subst q
  have host : NoHost 3 (r-1-1) := by simpa only [show r-1-1 = r-2 by omega] using lower
  have room := room_of_bank cell rfl
  exact ⟨route cross turns, fun _ rt => routed_obstruction carrier room host rt,
    fun _ rt => extra_or_opposed carrier flat.balanced room host rt,
    fun site => local_cut_host carrier room site host⟩

attribute [aesop safe forward (immediate := [self]) (rule_sets := [CHGraphFamilies])] Frontier.excludes_local

/-- An isolated pair of turns with no two distinct exterior labels making
double contacts in opposite directions with the deleted triple. -/
def UnsupportedCut (D : CH.Digraph) (U : Finset ℕ) (t x : ℕ) : Prop :=
  ∃ L, Routed D U t x L ∧ ¬ extraReturn D U x L ∧
    ∀ w ∈ exterior U x L, ∀ z ∈ exterior U x L,
      2 ≤ (outN D {x,L.u,L.v} w).card → 2 ≤ (inN D {x,L.u,L.v} z).card → w = z

@[aesop safe forward (immediate := [front]) (rule_sets := [CHGraphFamilies])]
theorem excludes_unsupported {D U t x} (front : Frontier D U t x) :
    ¬ UnsupportedCut D U t x := by
  rintro ⟨L,r,isolated,single⟩
  obtain ⟨w,wm,z,zm,ne,_,_,outward,inward⟩ := (front.attachments L r).resolve_left isolated
  exact ne (single w wm z zm outward inward)

#print axioms routed_obstruction
#print axioms local_cut_host
#print axioms extra_or_opposed
#print axioms on_bank
#print axioms excludes_unsupported
end LeanCH.BR.CrossedReturnRepair

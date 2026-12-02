import checkpoints.compromise_generic_20261201.cg_CompleteIndegree
import checkpoints.compromise_generic_20261201.cg_InductiveRungs

namespace LeanCH.BR.MaximumExclusion
open Finset BRq2 BypassRepair CH.CompromiseGeneric CH.CompromiseSeven

/-- One lower rung suffices to find a light row in an induced set of
the appropriate size on an arbitrary finite vertex type. -/
theorem light_on_induced {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u) {d : ℕ}
    (lower : NoHost 3 d) (S : Finset V) (nonempty : S.Nonempty) (width : S.card≤3*d) :
    ∃ u∈S, (outN A u∩S).card<d := by
  classical
  by_contra! large
  obtain ⟨a,ha⟩ := nonempty
  let e := Fintype.equivFin V
  let label := fun v : V => (e v).val
  let read := fun i : ℕ => if h : i<Fintype.card V then e.symm ⟨i,h⟩ else a
  have decode (v : V) : read (label v)=v := by simp [read,label,(e v).isLt]
  have inj : Function.Injective label := fun _ _ h => e.injective (Fin.ext h)
  let D : CH.Digraph := fun i j => decide (A (read i) (read j))
  let U := S.image label
  have free : QFree D U 3 := by
    intro v m pos cap w
    rcases (show m=1 ∨ m=2 ∨ m=3 by omega) with rfl|rfl|rfl
    · cases w with | step _ e1 rest => cases rest; have h := of_decide_eq_true e1; exact di _ _ h h
    · cases w with | step _ e1 rest =>
        cases rest with | step _ e2 last =>
          cases last; exact di _ _ (of_decide_eq_true e1) (of_decide_eq_true e2)
    · cases w with | step _ e1 rest =>
        cases rest with | step _ e2 next =>
          cases next with | step _ e3 last =>
            cases last; exact tri _ _ _ (of_decide_eq_true e1) (of_decide_eq_true e2) (of_decide_eq_true e3)
  have size : U.card=S.card := card_image_of_injective _ inj
  apply lower D U
    ⟨label a,mem_image.mpr ⟨a,ha,rfl⟩⟩ (by omega) free
  intro i hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  have sub : ((outN A v∩S).image label) ⊆ BRq3.outN D U (label v) := by
    intro j hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hj
    obtain ⟨arc,member⟩ := mem_inter.mp hw
    exact BRq3.mem_outN.mpr ⟨mem_image.mpr ⟨w,member,rfl⟩,by simp [D,decode,(mem_outN ..).mp arc]⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj] at le
  have := large v hv
  omega

/-- Lower rungs supply the induced-set test for every orientation on every
finite label type, including orientations produced by changing outgoing rows. -/
theorem universal_small {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (di : ∀ u v, A u v → ¬A v u) (tri : ∀ u v w, A u v → A v w → ¬A w u) {k : ℕ}
    (lower : ∀ t, 0<t → t≤(k-1)/3+1 → NoHost 3 t) : SmallUpTo A k := by
  intro S nonempty width
  have live := card_pos.mpr nonempty
  obtain ⟨u,hu,light⟩ := light_on_induced A di tri (lower ((S.card-1)/3+1) (by omega) (by omega))
    S nonempty (by omega)
  exact ⟨u,hu,by omega⟩

theorem second_bound_of_prefix {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop}
    [DecidableRel A] {d : ℕ} (g : RowReplacement.Regular A d) (two : 2≤d) (room : Fintype.card V≤3*d)
    (lower : ∀ t, 0<t → t≤(d-1)/3+1 → CofinalDegrees.Rung 3 t) (y : V) :
    5*d < 7*(second A y).card+2 :=
  RowReplacement.second_seven g two room (fun E _ clean => universal_small E clean.digon clean.triangle
    (fun t hp ht => noHost_of_rung (by decide) (lower t hp ht))) y

end LeanCH.BR.MaximumExclusion

/-- info: 'LeanCH.BR.MaximumExclusion.second_bound_of_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.MaximumExclusion.second_bound_of_prefix

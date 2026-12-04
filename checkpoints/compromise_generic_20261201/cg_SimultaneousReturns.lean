import checkpoints.compromise_generic_20261201.cg_CompletedReturns

namespace CH.CompromiseGeneric.RowReplacement
open Finset CH.CompromiseSeven MaxRoot
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- Safe individual switches can run simultaneously when every new head lies
outside the set of donors. A directed cycle of length at most three can then
use at most one new arc. -/
theorem switch_rows (g : Regular A d) (pos : 0 < d) (T : Finset V) (head : V → V)
    (outside : ∀ u ∈ T, head u ∉ T)
    (safe : ∀ u ∈ T, u ∈ eligible A (head u) ∧ ¬ A u (head u)) :
    ∃ (E : V → V → Prop) (_dec : DecidableRel E), Regular E d ∧
      (∀ u ∈ T, E u (head u)) ∧ (∀ u, u ∉ T → ∀ v, E u v ↔ A u v) ∧
      (∀ u v, E u v → A u v ∨ (u ∈ T ∧ v = head u)) := by
  classical
  have live (u : V) : (outN A u).Nonempty := card_pos.mp (by rw [g.degree]; exact pos)
  choose b hb using live
  let E (u v : V) := if u ∈ T then replace A u (b u) (head u) u v else A u v
  have on (u v : V) (hu : u ∈ T) : E u v ↔ v = head u ∨ (v ≠ b u ∧ A u v) := by
    simp [E,hu,replace]
  have off (u v : V) (hu : u ∉ T) : E u v ↔ A u v := by simp [E,hu]
  have sub (u v : V) (e : E u v) : A u v ∨ (u ∈ T ∧ v = head u) := by
    by_cases hu : u ∈ T
    · rcases (on u v hu).mp e with hit | old
      · exact Or.inr ⟨hu,hit⟩
      · exact Or.inl old.2
    · exact Or.inl ((off u v hu).mp e)
  have blocked (u : V) (hu : u ∈ T) := (eligible_iff (head u) u).mp (safe u hu).1
  have clean : Regular E d := by
    refine ⟨?_,?_,?_⟩
    · intro u v uv vu
      rcases sub u v uv with old | ⟨hu,rfl⟩
      · rcases sub v u vu with back | ⟨hv,rfl⟩
        · exact g.digon u v old back
        · exact (blocked v hv).2.1 old
      · exact (blocked u hu).2.1 ((off (head u) u (outside u hu)).mp vu)
    · intro u v w uv vw wu
      rcases sub u v uv with a | ⟨hu,rfl⟩
      · rcases sub v w vw with b' | ⟨hv,rfl⟩
        · rcases sub w u wu with c | ⟨hw,rfl⟩
          · exact g.triangle u v w a b' c
          · exact (blocked w hw).2.2 v a b'
        · exact (blocked v hv).2.2 u ((off (head v) u (outside v hv)).mp wu) a
      · have b' := (off (head u) w (outside u hu)).mp vw
        rcases sub w u wu with c | ⟨hw,eq⟩
        · exact (blocked u hu).2.2 w b' c
        · exact outside w hw (eq ▸ hu)
    · intro u
      by_cases hu : u ∈ T
      · have eq : outN E u = outN (replace A u (b u) (head u)) u := by ext v; simp [E,hu]
        rw [eq]
        exact (regular_replace g ((mem_outN ..).mp (hb u)) (safe u hu).2
          (blocked u hu).1 (blocked u hu).2.1 (blocked u hu).2.2).degree u
      · have eq : outN E u = outN A u := by ext v; simp [E,hu]
        rw [eq,g.degree]
  exact ⟨E,inferInstance,clean,fun u hu => (on u _ hu).mpr (Or.inl rfl),
    fun u hu v => off u v hu,sub⟩

/-- All currently nonreturning neutral vertices admitting a safe switch into
the outgoing row can be made to return in one regular graph, keeping the
root's indegree and every previously returning vertex. -/
theorem return_budget {h t : ℕ} (g : Regular A d) (pos : 0 < d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      ∀ y, (inN E y).card = h → (mark E y true).card ≤ t)
    (y : V) (full : (inN A y).card = h) (T : Finset V)
    (donors : T ⊆ neutral A y \ mark A y true)
    (target : ∀ u ∈ T, ∃ a ∈ outN A y, u ∈ eligible A a) :
    (mark A y true).card + T.card ≤ t := by
  classical
  let head (u : V) := if hu : u ∈ T then (target u hu).choose else y
  have pick (u : V) (hu : u ∈ T) : head u ∈ outN A y ∧ u ∈ eligible A (head u) := by
    simpa only [head,dite_eq_left hu] using (target u hu).choose_spec
  have neutralT (u : V) (hu : u ∈ T) := (mem_sdiff.mp (donors hu)).1
  have inT (a : V) (ha : a ∈ outN A y) : a ∉ T :=
    fun e => (neutral_iff y a).mp (neutralT a e) |>.2.2 ((mem_outN ..).mp ha)
  have untouched : y ∉ T := fun hy => ((neutral_iff y y).mp (neutralT y hy)).1 rfl
  have safe (u : V) (hu : u ∈ T) : u ∈ eligible A (head u) ∧ ¬ A u (head u) := by
    refine ⟨(pick u hu).2,?_⟩
    intro arc
    exact (mem_sdiff.mp (donors hu)).2 (mem_filter.mpr ⟨neutralT u hu,Or.inr
      ⟨head u,mem_inter.mpr ⟨(mem_outN ..).mpr arc,(pick u hu).1⟩⟩⟩)
  obtain ⟨E,dec,clean,edges,off,sub⟩ := switch_rows g pos T head (fun u hu => inT _ (pick u hu).1) safe
  let _ := dec
  have rootOut : outN E y = outN A y := by ext z; simp only [mem_outN]; exact off y untouched z
  have rootIn : inN E y = inN A y := by
    ext u
    simp only [mem_inN]
    by_cases hu : u ∈ T
    · have old := ((neutral_iff y u).mp (neutralT u hu)).2.1
      refine iff_of_false (fun e => ?_) old
      rcases sub u y e with old' | ⟨_,eq⟩
      · exact old old'
      · have arc := (mem_outN ..).mp (pick u hu).1
        rw [← eq] at arc
        exact g.digon y y arc arc
    · exact off u hu y
  have neut : neutral E y = neutral A y := by simp only [neutral,available,rootIn,rootOut]
  have take : mark A y true ∪ T ⊆ mark E y true := by
    intro u hu
    simp only [mark,mem_filter,Bool.true_eq_false,false_or,neut,rootOut]
    rcases mem_union.mp hu with old | donor
    · have outside : u ∉ T := fun e => (mem_sdiff.mp (donors e)).2 old
      have row : outN E u = outN A u := by ext v; simp only [mem_outN]; exact off u outside v
      rw [row]
      simpa only [mark,mem_filter,Bool.true_eq_false,false_or] using old
    · exact ⟨neutralT _ donor,head u,mem_inter.mpr ⟨(mem_outN ..).mpr (edges u donor),(pick u donor).1⟩⟩
  have dis : Disjoint (mark A y true) T := disjoint_left.mpr (fun _ x t' => (mem_sdiff.mp (donors t')).2 x)
  have estimate := (card_le_card take).trans (bound E clean y (by rw [rootIn,full]))
  rwa [card_union_of_disjoint dis] at estimate

/-- At least the neutral population minus the return budget consists of
nonreturning vertices that every first neighbor reaches in one or two steps. -/
theorem forced_neutrals {h t : ℕ} (g : Regular A d) (pos : 0 < d)
    (bound : ∀ (E : V → V → Prop) [DecidableRel E], Regular E d →
      ∀ u, (inN E u).card = h → (mark E u true).card ≤ t)
    (y : V) (full : (inN A y).card = h) :
    ∃ B ⊆ neutral A y \ mark A y true, (neutral A y).card ≤ B.card + t ∧
      ∀ x ∈ B, ∀ a ∈ outN A y, A a x ∨ ∃ m, A a m ∧ A m x := by
  classical
  let U := neutral A y \ mark A y true
  let T := U.filter (fun x => ∃ a ∈ outN A y, x ∈ eligible A a)
  have sub : T ⊆ U := filter_subset _ _
  have budget := return_budget g pos bound y full T sub (fun _ hx => (mem_filter.mp hx).2)
  have size := card_sdiff_add_card_eq_card sub
  have marks : mark A y true ⊆ neutral A y := filter_subset _ _
  have pop := card_sdiff_add_card_eq_card marks
  change U.card + (mark A y true).card = (neutral A y).card at pop
  refine ⟨U \ T,sdiff_subset,by omega,?_⟩
  intro x hx a ha
  have mem := (mem_sdiff.mp hx).1
  have neutralX := (mem_sdiff.mp mem).1
  by_contra! miss
  have different : x ≠ a := by
    intro eq
    apply ((neutral_iff y x).mp neutralX).2.2
    simpa only [eq] using (mem_outN ..).mp ha
  have safe : x ∈ eligible A a := (eligible_iff a x).mpr ⟨different,miss.1,miss.2⟩
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem,a,ha,safe⟩)


end CH.CompromiseGeneric.RowReplacement

/-- info: 'CH.CompromiseGeneric.RowReplacement.return_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.return_budget

/-- info: 'CH.CompromiseGeneric.RowReplacement.forced_neutrals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.CompromiseGeneric.RowReplacement.forced_neutrals

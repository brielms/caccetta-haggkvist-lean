import LeanCH.CompromiseSeven

open Finset CH.CompromiseSeven

namespace CH.CompromiseGeneric.Cyclic

variable {I V : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

abbrev inside (layer : V → I) (adj : V → V → Prop) (x z : V) : Prop :=
  layer x = layer z ∧ adj x z

abbrev block (layer : V → I) (i : I) : Finset V := univ.filter (fun x => layer x = i)

/-- Signed difference between the two sides of the compromise inequality. -/
def slack (adj : V → V → Prop) [DecidableRel adj] (x : V) : ℤ :=
  ((second adj x).card : ℤ) + (inN adj x).card - 2 * (outN adj x).card

/-- The difference of successive values is the contribution of the other layers. -/
def potential (layer : V → I) (p : Equiv.Perm I) (i : I) : ℤ :=
  ((block layer (p i)).card : ℤ) - (block layer i).card - (block layer (p.symm i)).card

/-- Complete arcs to the successor layer, arbitrary arcs inside each layer. -/
theorem slack_step (layer : V → I) (p : Equiv.Perm I)
    (step : ∀ i, p i ≠ i) (two : ∀ i, p (p i) ≠ i)
    (occupied : Function.Surjective layer)
    (adj : V → V → Prop) [DecidableRel adj]
    (cross : ∀ x z, layer z ≠ layer x → (adj x z ↔ layer z = p (layer x)))
    (x : V) :
    slack adj x = slack (inside layer adj) x +
      potential layer p (p (layer x)) - potential layer p (layer x) := by
  classical
  let i := layer x
  have arc (v w : V) : adj v w ↔ inside layer adj v w ∨ layer w = p (layer v) := by
    by_cases h : layer w = layer v
    · simp [inside, h, Ne.symm (step (layer v))]
    · rw [cross v w h]
      simp [inside, Ne.symm h]
  have fibre (j : I) (v : V) : v ∈ block layer j ↔ layer v = j := by simp [block]
  have outEq : outN adj x = outN (inside layer adj) x ∪ block layer (p i) := by
    ext z
    simp only [mem_outN, mem_union, fibre]
    exact arc x z
  have inEq : inN adj x = inN (inside layer adj) x ∪ block layer (p.symm i) := by
    ext z
    simp only [mem_inN, mem_union, fibre, arc z x]
    exact or_congr_right ⟨fun h => (p.symm_apply_eq.mpr h).symm,
      fun h => p.symm_apply_eq.mp h.symm⟩
  have lies {z : V} (hz : z ∈ second (inside layer adj) x) : layer z = i := by
    obtain ⟨_, _, w, hxw, hwz⟩ := (mem_second _ _ _).mp hz
    exact (hxw.1.trans hwz.1).symm
  have secEq : second adj x = second (inside layer adj) x ∪ block layer (p (p i)) := by
    ext z
    rw [mem_union, fibre]
    constructor
    · intro h
      obtain ⟨ne, no, w, xw, wz⟩ := (mem_second _ _ _).mp h
      have ns : layer z ≠ p i := fun e => no ((arc x z).mpr (Or.inr e))
      rcases (arc x w).mp xw with hw | hw <;> rcases (arc w z).mp wz with hz | hz
      · exact Or.inl ((mem_second _ _ _).mpr ⟨ne, fun e => no e.2, w, hw, hz⟩)
      · exact (ns (hz.trans (congrArg p hw.1.symm))).elim
      · exact (ns (hz.1.symm.trans hw)).elim
      · exact Or.inr (hz.trans (congrArg p hw))
    · rintro (h | h)
      · obtain ⟨ne, no, w, xw, wz⟩ := (mem_second _ _ _).mp h
        exact (mem_second _ _ _).mpr ⟨ne, fun e => no ⟨xw.1.trans wz.1, e⟩, w, xw.2, wz.2⟩
      · obtain ⟨w, hw⟩ := occupied (p i)
        have same : layer z ≠ i := h ▸ two i
        have next : layer z ≠ p i := h ▸ step (p i)
        refine (mem_second _ _ _).mpr ⟨fun e => same (congrArg layer e), ?_, w,
          (arc x w).mpr (Or.inr hw), (arc w z).mpr (Or.inr (h.trans (congrArg p hw.symm)))⟩
        exact fun e => ((arc x z).mp e).elim (fun u => same u.1.symm) next
  have hdOut : Disjoint (outN (inside layer adj) x) (block layer (p i)) := by
    apply disjoint_left.mpr
    intro z hz hb
    exact step i (((fibre _ _).mp hb).symm.trans ((mem_outN _ _ _).mp hz).1.symm)
  have hdIn : Disjoint (inN (inside layer adj) x) (block layer (p.symm i)) := by
    apply disjoint_left.mpr
    intro z hz hb
    have eq := ((fibre _ _).mp hb).symm.trans ((mem_inN _ _ _).mp hz).1
    exact step i ((p.symm_apply_eq.mp eq).symm)
  have hdSec : Disjoint (second (inside layer adj) x) (block layer (p (p i))) := by
    apply disjoint_left.mpr
    intro z hz hb
    exact two i (((fibre _ _).mp hb).symm.trans (lies hz))
  unfold slack potential
  rw [outEq, inEq, secEq, card_union_of_disjoint hdOut, card_union_of_disjoint hdIn,
    card_union_of_disjoint hdSec, p.symm_apply_apply]
  dsimp only [i]
  push_cast
  ring

/-- A cyclic composition inherits a compromise witness when every layer has one. -/
theorem exists_nonnegative [Fintype I] [Nonempty I] (layer : V → I) (p : Equiv.Perm I)
    (step : ∀ i, p i ≠ i) (two : ∀ i, p (p i) ≠ i)
    (occupied : Function.Surjective layer)
    (adj : V → V → Prop) [DecidableRel adj]
    (cross : ∀ x z, layer z ≠ layer x → (adj x z ↔ layer z = p (layer x)))
    (good : ∀ i, ∃ x, layer x = i ∧ 0 ≤ slack (inside layer adj) x) :
    ∃ x, 0 ≤ slack adj x := by
  obtain ⟨i, _, least⟩ := exists_min_image univ (potential layer p) univ_nonempty
  obtain ⟨x, hx, nonneg⟩ := good i
  have h := slack_step layer p step two occupied adj cross x
  rw [hx] at h
  have := least (p i) (mem_univ _)
  exact ⟨x, by omega⟩

end CH.CompromiseGeneric.Cyclic

/-- info: 'CH.CompromiseGeneric.Cyclic.exists_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms CH.CompromiseGeneric.Cyclic.exists_nonnegative

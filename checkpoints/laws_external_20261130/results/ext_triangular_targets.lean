import checkpoints.laws_external_20261130.results.ext_seventh_wide

namespace LeanCH.BR.ExtTriangularTargets
open Finset BRq2 BRq3

/-- A lower bound on the number of first-layer vertices already reaching
a target, as long as some vertex is still missing it. -/
def gain (a c : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => gain a c t+(min t c-a)

private noncomputable def missing (D : CH.Digraph) (V A Z : Finset ℕ) (t : ℕ) : Finset ℕ := by
  classical exact A.filter fun x => ¬ ∃ z ∈ Z, ∃ l ≤ t, Walk D V x z l

/-- When at least min(t,c) middle vertices reach a target in t steps,
the first layer gains at least min(t,c)−a vertices on its next step.
Here a bounds how far the width of the middle layer exceeds r. -/
theorem every_reaches_set {D : CH.Digraph} {V A W Z : Finset ℕ} {q r a c b : ℕ}
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (av : A ⊆ V) (aq : A.card ≤ q) (size : W.card ≤ r + a)
    (inside : ∀ v ∈ A, outN D V v ⊆ A ∪ W)
    (targets : ∀ t, ∃ S ⊆ W, S.card = min t c ∧ ∀ y ∈ S, ∃ z ∈ Z, ∃ l ≤ t, Walk D V y z l)
    (price : A.card ≤ gain a c b) :
    ∀ x ∈ A, ∃ z ∈ Z, ∃ l ≤ b, Walk D V x z l := by
  classical
  let F := missing D V A Z
  have spec {x t : ℕ} : x ∈ F t ↔ x ∈ A ∧ ¬ ∃ z ∈ Z, ∃ l ≤ t, Walk D V x z l := by
    simp only [F,missing,mem_filter]
  have mono (t : ℕ) : F (t+1) ⊆ F t := by
    intro x xt
    obtain ⟨xa,no⟩ := spec.mp xt
    exact spec.mpr ⟨xa,fun ⟨z,zm,l,le,h⟩ => no ⟨z,zm,l,by omega,h⟩⟩
  have count (t : ℕ) (ne : (F t).Nonempty) : gain a c t+(F t).card ≤ A.card := by
    induction t with
    | zero => simpa only [gain,Nat.zero_add] using (card_le_card (show F 0 ⊆ A from fun _ hx => (spec.mp hx).1))
    | succ t ih =>
      let E := F (t+1)
      have ea : E ⊆ A := fun _ hx => (spec.mp hx).1
      obtain ⟨v,ve,sink⟩ := exists_sink (free.mono_set (ea.trans av)) ne ((card_le_card ea).trans aq)
      obtain ⟨S,sw,sc,short⟩ := targets t
      have cannot {y} (yo : y ∈ outN D V v) (hit : ∃ z ∈ Z, ∃ l ≤ t, Walk D V y z l) : False := by
        obtain ⟨z,zm,l,step,path⟩ := hit
        exact (spec.mp ve).2 ⟨z,zm,l+1,by omega,.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 path⟩
      have cover : outN D V v ⊆ (F t \ E) ∪ (W \ S) := by
        intro y yo
        rcases mem_union.mp (inside v (ea ve) yo) with ya | yw
        · exact mem_union_left _ (mem_sdiff.mpr ⟨spec.mpr ⟨ya,cannot yo⟩,fun ye =>
            sink y ye (mem_outN.mp yo).2⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨yw,fun ys => cannot yo (short y ys)⟩)
      have lim := (degree v (av (ea ve))).trans ((card_le_card cover).trans (card_union_le _ _))
      have removed := card_sdiff_add_card_eq_card (mono t)
      have ext := card_sdiff_add_card_eq_card sw
      have previous := ih (ne.mono (mono t))
      change (F t \ E).card+E.card=(F t).card at removed
      change gain a c t+(min t c-a)+E.card ≤ A.card
      omega
  intro x xa
  by_contra fail
  have fm : x ∈ F b := spec.mpr ⟨xa,fail⟩
  have nonempty : (F b).Nonempty := ⟨x,fm⟩
  have := count b nonempty
  have := card_pos.mpr nonempty
  omega

/-- The zero-offset target estimate. -/
theorem every_reaches {D : CH.Digraph} {V A W : Finset ℕ} {q r a c z b : ℕ}
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (av : A ⊆ V) (aq : A.card ≤ q) (size : W.card ≤ r + a)
    (inside : ∀ v ∈ A, outN D V v ⊆ A ∪ W)
    (targets : ∀ t, ∃ S ⊆ W, S.card = min t c ∧ ∀ y ∈ S, ∃ l ≤ t, Walk D V y z l)
    (price : A.card ≤ gain a c b) :
    ∀ x ∈ A, ∃ l ≤ b, Walk D V x z l := by
  simpa using every_reaches_set (Z := {z}) free degree av aq size inside (by simpa using targets) price

/-- A middle core with one unit of reverse target growth per step supplies
the triangular bound directly on a BFS prefix. -/
theorem through_core {D : CH.Digraph} {V A W C N : Finset ℕ} {q r a b z : ℕ}
    (free : QFree D V q) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (av : A ⊆ V) (wv : W ⊆ V) (nv : N ⊆ V) (cw : C ⊆ W)
    (aq : A.card ≤ q) (wide : W.card ≤ q + 1) (size : W.card ≤ r + a)
    (inside : ∀ v ∈ A, outN D V v ⊆ A ∪ W) (next : N.card ≤ r)
    (rows : ∀ v ∈ C, outN D V v ⊆ C ∪ N) (zn : z ∈ N) (parent : ∃ y ∈ W, D y z = true)
    (price : A.card ≤ gain a C.card b) :
    ∀ x ∈ A, ∃ l ≤ b, Walk D V x z l := by
  apply every_reaches free degree av aq size inside _ price
  intro t
  obtain ⟨S,sc,pc,paths⟩ := ExtSeventhWide.target_growth free degree wv nv cw wide next rows zn parent
    (min_le_right t C.card)
  exact ⟨S,sc.trans cw,pc,fun y ym => by
    obtain ⟨l,lim,walk⟩ := paths y ym
    exact ⟨l,lim.trans (min_le_left _ _),walk⟩⟩

#print axioms every_reaches
#print axioms through_core
end LeanCH.BR.ExtTriangularTargets

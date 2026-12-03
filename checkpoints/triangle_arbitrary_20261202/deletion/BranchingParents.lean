import checkpoints.shen_extension.JointBankFreshRepair

namespace LeanCH.BR.TriangleDeletion.BranchingParents
open Finset BRq2 BRq3 BR45 JointFreshRepair

/-- Repair the common parents of p and h simultaneously. If every original
parent of b is p or h, b has no incoming edge after this edit and can then
be deleted at no cost. The target z must differ from b for that reason. -/
theorem repair_and_erase {D : CH.Digraph} {W : Finset ℕ} {r b p h z e : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (hr : 2≤r)
    (pv : p∈W) (hv : h∈W) (ph : p≠h) (zv : z∈W) (zb : z≠b)
    (pz : D p z=true) (hz : D h z=true)
    (covered : inN D W b ⊆ {p,h})
    (fresh : ∀ x∈inN D W p ∩ inN D W h, D x z≠true)
    (cost : ∀ w∈outN D (W\{p,h}) z, w≠e →
      (outN D (W\{p,h}) w ∩ (inN D W p ∩ inN D W h)).card≤1) :
    ∃ E : CH.Digraph, QFree E ((W\{p,h}).erase b) 3 ∧
      ∀ x∈(W\{p,h}).erase b, r-1≤(outN E ((W\{p,h}).erase b) x).card := by
  classical
  let J := inN D W p ∩ inN D W h
  let U := W\{p,h}
  let E := edit D J z e
  obtain ⟨safe,short⟩ := repair_deleted_pair (J:=J) free reg hr pv hv ph zv pz hz Subset.rfl fresh cost
  change U.filter (fun u => (outN E U u).card<r-1)=J\J at short
  have full (x : ℕ) (xu : x∈U) : r-1≤(outN E U x).card := by
    by_contra! bad
    have hit : x∈U.filter (fun u => (outN E U u).card<r-1) := mem_filter.mpr ⟨xu,bad⟩
    rw [short] at hit
    exact (mem_sdiff.mp hit).2 (mem_sdiff.mp hit).1
  refine ⟨E,safe.mono_set (erase_subset b U),?_⟩
  intro x hx
  have xu := mem_of_mem_erase hx
  have old : D x b≠true := fun xb =>
    (mem_sdiff.mp xu).2 (covered (mem_inN.mpr ⟨(mem_sdiff.mp xu).1,xb⟩))
  have none : E x b≠true := by
    intro arc
    rcases of_decide_eq_true arc with added|kept
    · exact zb added.2.symm
    · exact old kept.1
  have eq : outN E (U.erase b) x=outN E U x := by
    ext v
    simp only [mem_outN,mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun eq => none (eq ▸ h.2),h.1⟩,h.2⟩⟩
  rw [eq]
  exact full x xu

/-- At n=3r, if the third deleted vertex has all its parents inside the two
anchors, failure costs either a repeated incoming arc to z, or two distinct
successors of z with two or more arcs each into the common-parent set. -/
theorem top_obstruction {D : CH.Digraph} {W : Finset ℕ} {r b p h z : ℕ}
    (free : QFree D W 3) (reg : OutEq r D W) (hr : 2≤r)
    (prior : BypassRepair.NoHost 3 (r-1)) (order : W.card=3*r)
    (bv : b∈W) (pv : p∈W) (hv : h∈W) (ph : p≠h) (bp : b≠p) (bh : b≠h)
    (zv : z∈W) (zb : z≠b) (pz : D p z=true) (hz : D h z=true)
    (covered : inN D W b ⊆ {p,h}) :
    let J := inN D W p ∩ inN D W h
    (∃ x∈J, D x z=true) ∨
    2≤((outN D (W\{p,h}) z).filter (fun w => 2≤(outN D (W\{p,h}) w ∩ J).card)).card := by
  classical
  let J := inN D W p ∩ inN D W h
  let U := W\{p,h}
  let K := (outN D U z).filter (fun w => 2≤(outN D U w ∩ J).card)
  by_cases seen : ∃ x∈J, D x z=true
  · exact Or.inl seen
  right
  change 2≤K.card
  by_contra! small
  have exception : ∃ e : ℕ, ∀ w∈K, w=e := by
    by_cases ne : K.Nonempty
    · obtain ⟨e,he⟩ := ne
      exact ⟨e,fun w hw => card_le_one.mp (by omega : K.card≤1) w hw e he⟩
    · exact ⟨z,fun w hw => False.elim (ne ⟨w,hw⟩)⟩
  obtain ⟨e,except⟩ := exception
  have cost (w : ℕ) (wz : w∈outN D U z) (we : w≠e) : (outN D U w ∩ J).card≤1 := by
    by_contra! high
    exact we (except w (mem_filter.mpr ⟨wz,high⟩))
  obtain ⟨E,safe,rows⟩ := repair_and_erase free reg hr pv hv ph zv zb pz hz covered
    (fun x hx arc => seen ⟨x,hx,arc⟩) cost
  have cut := card_sdiff_add_card_eq_card (insert_subset pv (singleton_subset_iff.mpr hv))
  rw [card_pair ph] at cut
  have bu : b∈U := mem_sdiff.mpr ⟨bv,by simp [bp,bh]⟩
  have size := card_erase_of_mem bu
  change U.card+2=W.card at cut
  exact prior E (U.erase b) (card_pos.mp (by omega)) (by omega) safe rows

end LeanCH.BR.TriangleDeletion.BranchingParents

/-- info: 'LeanCH.BR.TriangleDeletion.BranchingParents.top_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BranchingParents.top_obstruction
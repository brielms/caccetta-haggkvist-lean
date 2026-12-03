import checkpoints.triangle_arbitrary_20261202.deletion.BlockerTriples
import checkpoints.shen_extension.BypassCloneCover

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- Reuse a vacant label for a copy of h. One copy simultaneously pays
every short row if its shortfall is one and it points to h. -/
theorem copy_one_head {D : CH.Digraph} {V : Finset ℕ} {q e a h : ℕ}
    (safe : QFree D V q) (fresh : a∉V) (hv : h∈V)
    (cost : ∀ x∈V, e ≤ (outN D V x).card + (if D x h=true then 1 else 0)) :
    ∃ E : CH.Digraph, QFree E (insert a V) q ∧ ∀ x∈insert a V, e≤(outN E (insert a V) x).card := by
  classical
  let U := insert a V
  let S : Finset ℕ := {a}
  let f := fun _ : ℕ => h
  have diff : U \ S=V := by ext x; simp [U,S]; grind
  have sub : S⊆U := singleton_subset_iff.mpr (mem_insert_self ..)
  have dest : ∀ j∈S, f j ∈ U \ S := fun _ _ => diff.symm ▸ hv
  have clean : QFree D (U \ S) q := by rw [diff]; exact safe
  refine ⟨BypassCloneCover.copies D S f,BypassCloneCover.copy_free clean dest,
    (BypassCloneCover.copy_quota_iff sub dest).mpr ?_⟩
  rw [diff]
  intro x xv
  by_cases edge : D x h=true <;> simpa [S,f,edge] using cost x xv

/-- Either a third low row follows a and its tight parent p out of this
side, or replacing a by a copy of a surviving head of p repairs the side. -/
theorem guarded_clone_or_triple {D : CH.Digraph} {U : Finset ℕ} {q e a p : ℕ}
    (safe : QFree D U q) (two : 2≤e) (au : a∈U) (pu : p∈U.erase a)
    (weak : (outN D U a).card<e) (tight : (outN D U p).card=e) (parent : D p a=true) :
    LowTriple D U e ∨ ∃ E : CH.Digraph, QFree E U q ∧ ∀ x∈U, e≤(outN E U x).card := by
  classical
  by_cases move : LowTriple D U e
  · exact Or.inl move
  right
  let V := U.erase a
  have pr := delete_count (D:=D) au p
  simp only [parent,ite_true] at pr
  have positive : 0<(outN D V p).card := by change 0<(outN D (U.erase a) p).card; omega
  obtain ⟨h,ph⟩ := card_pos.mp positive
  have cost (y) (yv : y∈V) : e ≤ (outN D V y).card + (if D y h=true then 1 else 0) := by
    by_cases yp : y=p
    · subst y
      simp only [(mem_outN.mp ph).2,ite_true]
      exact (pr.trans tight).ge
    have old := delete_count (D:=D) au y
    have next := delete_count (D:=D) pu y
    change (outN D V y).card + _ = _ at old
    change (outN D (V.erase p) y).card + _ = (outN D V y).card at next
    by_contra! fail
    have low : (outN D U y).card ≤ e := by split_ifs at old <;> omega
    exact move ⟨a,au,p,pu,y,mem_erase.mpr ⟨yp,yv⟩,weak,tight.le,by omega,low,by change (outN D (V.erase p) y).card<e; omega⟩
  obtain ⟨E,ok,rows⟩ := copy_one_head (safe.mono_set (erase_subset ..)) (notMem_erase a U)
    (mem_outN.mp ph).1 cost
  simpa only [V,insert_erase au] using (show ∃ E : CH.Digraph, QFree E (insert a V) q ∧
    ∀ x∈insert a V, e≤(outN E (insert a V) x).card from ⟨E,ok,rows⟩)

/-- Induction on degree excludes the repaired side. At every positive split
with both targets at least two one can reach a split with three low rows
that can move together. No bound on either degree is used. -/
theorem all_splits_transfer {D : CH.Digraph} {W S : Finset ℕ} {d e : ℕ}
    (safe : QFree D W 3) (dp : 2≤d) (ep : 2≤e)
    (order : W.card=3*(d+e)) (sw : S⊆W) (ss : S.card=3*d)
    (rows : ∀ x∈W, d+e≤(outN D W x).card)
    (prior : ∀ k, 0<k → k<d+e → BypassRepair.NoHost 3 k) :
    ∃ T ⊆ W, T.card=3*d ∧ Exchanges D W d e S T ∧
      (LowTriple D T d ∨ LowTriple D (W \ T) e) := by
  classical
  obtain dense | ⟨T,tw,sz,path,⟨a,atT,wa⟩,⟨b,bu,wb⟩,_,block⟩ :=
    settle (q:=3) (by decide) (by omega) (by omega) order sw ss rows
  · obtain ⟨A,aw,live,_,k,kp,kr,sizeA,floor⟩ := dense
    exact (prior k kp kr D A live sizeA (safe.mono_set aw) floor).elim
  refine ⟨T,tw,sz,path,?_⟩
  have two := block a atT wa b bu wb
  by_cases g : (guards D T d a b).Nonempty
  · obtain ⟨p,hp⟩ := g
    obtain ⟨pt,tight,pa,_⟩ := mem_filter.mp hp
    have ne : p≠a := fun eq => loopfree safe (by decide) (tw atT) (eq ▸ pa)
    rcases guarded_clone_or_triple (safe.mono_set tw) dp atT (mem_erase.mpr ⟨ne,pt⟩)
        wa tight pa with move | ⟨E,ok,floor⟩
    · exact Or.inl move
    · exact (prior d (by omega) (by omega) E T ⟨a,atT⟩ sz.le ok floor).elim
  rw [not_nonempty_iff_eq_empty.mp g,empty_union] at two
  obtain ⟨p,pg,x,xg,ne⟩ := one_lt_card.mp (show 1<(guards D (W \ T) e b a).card by omega)
  obtain ⟨pu,pt,pb,_⟩ := mem_filter.mp pg
  obtain ⟨xu,xt,xb,_⟩ := mem_filter.mp xg
  exact Or.inr (two_parents_move (safe.mono_set sdiff_subset) bu pu xu ne wb pt xt pb xb)

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.all_splits_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.all_splits_transfer

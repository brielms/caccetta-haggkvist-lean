import checkpoints.triangle_arbitrary_20261202.deletion.CloneTransfer

namespace LeanCH.BR.TriangleDeletion.BlockerExchange
open Finset BRq2 BRq3 BR45

/-- A side that supplies no low triple needs a second weak vertex distinct
from any prescribed first one. This uses only the quota and the clone repair. -/
theorem second_short_row {D : CH.Digraph} {U : Finset ℕ} {b q e : ℕ}
    (safe : QFree D U q) (room : 2≤U.card) (small : U.card≤q*e)
    (prior : BypassRepair.NoHost q e) (ep : 2≤e) (bu : b∈U)
    (no : ¬LowTriple D U e) :
    ∃ a∈U.erase b, (outN D U a).card<e := by
  classical
  by_contra! other
  have weak : (outN D U b).card<e := by
    by_contra! paid
    apply prior D U ⟨b,bu⟩ small safe
    intro x xu
    by_cases eq : x=b
    · exact eq ▸ paid
    · exact other x (mem_erase.mpr ⟨eq,xu⟩)
  have card := card_erase_of_mem bu
  obtain ⟨h,hu⟩ := card_pos.mp (show 0<(U.erase b).card by omega)
  obtain ⟨p,pu,ne,pb,tight,_⟩ := BypassCloneCover.misses_copy prior small safe bu
    (mem_of_mem_erase hu) (mem_erase.mp hu).1 (fun x xu ne => other x (mem_erase.mpr ⟨ne,xu⟩))
  rcases guarded_clone_or_triple safe ep bu (mem_erase.mpr ⟨ne,pu⟩) weak tight pb with path |
    ⟨E,ok,rows⟩
  · exact no path
  · exact prior E U ⟨b,bu⟩ small ok rows

/-- Specify both labels to exchange. When the new arrival has an extra
head in U and the outgoing label is weak, U or the exchanged side permits
a triple of initially low or tight vertices. -/
theorem directed_exchange {D : CH.Digraph} {U : Finset ℕ} {q e b z : ℕ}
    (safe : QFree D (insert z U) q) (room : 2≤U.card) (small : U.card≤q*e)
    (prior : BypassRepair.NoHost q e) (ep : 2≤e) (bu : b∈U) (zu : z∉U)
    (weak : (outN D U b).card<e) (arrival : e<(outN D U z).card) :
    LowTriple D U e ∨ LowTriple D (insert z (U.erase b)) e := by
  classical
  by_cases path : LowTriple D U e
  · exact Or.inl path
  right
  obtain ⟨a,au,wa⟩ := second_short_row (safe.mono_set (subset_insert ..)) room small prior ep bu path
  let V := U.erase b
  let S := insert z V
  have zv : z∉V := fun h => zu (mem_of_mem_erase h)
  have sz : S.card=U.card := by
    rw [show S=insert z (U.erase b) from rfl,card_insert_of_notMem zv,card_erase_of_mem bu]
    omega
  have ss : S⊆insert z U := insert_subset_insert _ (erase_subset ..)
  have mono (x) : (outN D V x).card≤(outN D S x).card := card_le_card fun _ h =>
    mem_outN.mpr ⟨mem_insert_of_mem (mem_outN.mp h).1,(mem_outN.mp h).2⟩
  have one (x) (xs : x∈S.erase a) : e≤(outN D S x).card := by
    obtain ⟨xa,xs⟩ := mem_erase.mp xs
    have cut := delete_count (D:=D) bu x
    change (outN D V x).card+_=_ at cut
    apply (mono x).trans'
    rcases mem_insert.mp xs with rfl | xv
    · split_ifs at cut <;> omega
    · by_contra! lost
      have ac := delete_count (D:=D) bu a
      have xc := delete_count (D:=D) au x
      have old : (outN D U x).card≤e := by split_ifs at cut <;> omega
      exact path ⟨b,bu,a,au,x,mem_erase.mpr ⟨xa,xv⟩,weak,wa.le,by omega,old,
        by dsimp [V] at lost; omega⟩
  by_contra no
  obtain ⟨x,xs,low⟩ := second_short_row (safe.mono_set ss) (sz ▸ room) (sz ▸ small)
    prior ep (mem_insert_of_mem au : a∈S) no
  exact (not_lt_of_ge (one x xs)) low

/-- At every exact degree split, a funded batch can leave a prescribed
side, directly or after swapping any prescribed pair of deficient vertices.
Only the induction hypothesis at the donor's degree enters the proof. -/
theorem at_directed_split {D : CH.Digraph} {W T : Finset ℕ} {d e b z : ℕ}
    (safe : QFree D W 3) (tw : T⊆W) (sz : T.card=3*d) (order : W.card=3*(d+e))
    (rows : ∀ x∈W, d+e≤(outN D W x).card) (ep : 2≤e) (prior : BypassRepair.NoHost 3 e)
    (bu : b∈W \ T) (zt : z∈T) (weak : (outN D (W \ T) b).card<e)
    (wz : (outN D T z).card<d) :
    ∃ U⊆W, (U=W \ T ∨ U=insert z ((W \ T).erase b)) ∧ U.card=3*e ∧
      ∃ C⊆U, C.card=3 ∧ ∀ x∈C, (outN D U x).card≤e ∧
        d+1≤(outN D ((W \ U)∪C) x).card := by
  let U := W \ T
  have uw : U⊆W := sdiff_subset
  have total := card_sdiff_add_card_eq_card tw
  have size : U.card=3*e := by change (W \ T).card=_; omega
  have zw := tw zt
  have zu : z∉U := fun hz => (mem_sdiff.mp hz).2 zt
  have split := card_outN_union (D:=D) (show Disjoint T U from disjoint_sdiff) z
  rw [show T∪U=W from union_sdiff_of_subset tw] at split
  have quota := rows z zw
  rcases directed_exchange (safe.mono_set (insert_subset zw uw)) (by omega) size.le
    prior ep bu zu weak (by omega) with path | path
  · exact ⟨U,uw,Or.inl rfl,size,path.funded uw rows⟩
  · have sub : insert z (U.erase b)⊆W := insert_subset zw ((erase_subset ..).trans uw)
    have zs : z∉U.erase b := fun h => zu (mem_of_mem_erase h)
    refine ⟨_,sub,Or.inr rfl,?_,path.funded sub rows⟩
    rw [card_insert_of_notMem zs,card_erase_of_mem (show b∈U from bu),size]
    omega

end LeanCH.BR.TriangleDeletion.BlockerExchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.directed_exchange' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.directed_exchange

/-- info: 'LeanCH.BR.TriangleDeletion.BlockerExchange.at_directed_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms LeanCH.BR.TriangleDeletion.BlockerExchange.at_directed_split

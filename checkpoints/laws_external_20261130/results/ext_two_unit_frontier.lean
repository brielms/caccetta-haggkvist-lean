import checkpoints.laws_external_20261130.results.ext_qplus2_floor
import checkpoints.shen_extension.ShapeClimbDead4

namespace LeanCH.BR.ExtTwoUnitFrontier
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtReturnShield ClaudeLawS6
open ShapeClimbDead ShapeClimbX

/-- A prefix of order at most 2r+1 has three-step access to its exterior.
When its order exceeds 2r, erase a vertex other than the starting vertex.
Every row loses at most one head. -/
theorem escape_one_extra {D : CH.Digraph} {V A W : Finset ℕ} {q r y : ℕ}
    (free : QFree D V q) (r4 : 4 ≤ r) (rq : r ≤ q)
    (av : A ⊆ V) (wv : W ⊆ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (small : A.card ≤ 2 * r + 1) (stay : ∀ x ∈ A, outN D V x ⊆ A ∪ W)
    (ya : y ∈ A) : ∃ w ∈ W, ∃ n ≤ 3, Walk D V y w n := by
  classical
  by_cases short : A.card ≤ 2*r
  · obtain ⟨w,hw,n,hn,road⟩ := escape_two free (by omega) (by omega) rq av deg short stay ya
    exact ⟨w,hw,n,by omega,road⟩
  have ec := card_erase_of_mem ya
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < (A.erase y).card)
  obtain ⟨ty,ta⟩ := mem_erase.mp ht
  have ac := card_erase_of_mem ta
  apply ExtQPlusTwo.escape_three free r4 rq (union_subset ((erase_subset t A).trans av) wv)
    (by omega) _ (mem_erase.mpr ⟨Ne.symm ty,ya⟩)
  intro v hv
  have va := (erase_subset t A) hv
  have cover : outN D V v ⊆ insert t (outN D (A.erase t ∪ W) v) := by
    intro x hx
    by_cases eq : x = t
    · exact mem_insert.mpr (Or.inl eq)
    apply mem_insert_of_mem
    apply mem_outN.mpr ⟨_,(mem_outN.mp hx).2⟩
    rcases mem_union.mp (stay v va hx) with xa | xw
    · exact mem_union_left _ (mem_erase.mpr ⟨eq,xa⟩)
    · exact mem_union_right _ xw
  have cnt := (card_le_card cover).trans (card_insert_le _ _)
  have := deg v (av va)
  omega

/-- A proper tail in a q+1 shell preceding a strict shortage is empty.
Consequently every vertex of the shell reaches every vertex of its successor. -/
theorem fan_of_proper {D : CH.Digraph} {V : Finset ℕ} {u q r j : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (q2 : 2 ≤ q) (proper : (Tl D V (bfs D V u) j).card < (bfs D V u j).card)
    (wide : (bfs D V u j).card = q + 1) (narrow : (bfs D V u (j + 1)).card + 1 ≤ r) :
    ∀ w ∈ bfs D V u j, ∀ z ∈ bfs D V u (j+1), D w z=true := by
  classical
  obtain lb := ExtLayerTailBounds.core_order_at_shortage free hu deg
    (ExtRowInduction.base_one (q := q)) narrow proper
  let W := bfs D V u j
  let N := bfs D V u (j+1)
  let T := Tl D V (bfs D V u) j
  change q*1+T.card<W.card at lb
  change W.card=q+1 at wide
  have empty : T=∅ := card_eq_zero.mp (by omega)
  have heads : ∀ w ∈ W, outN D V w ⊆ W ∪ N := by
    intro w hw
    by_contra bad
    have mt : w ∈ T := mem_Tl.mpr ⟨hw,w,hw,0,.refl _,bad⟩
    rw [empty] at mt
    exact notMem_empty _ mt
  have sub : W ∪ N ⊆ V := union_subset (bfs_sub hu _) (bfs_sub hu _)
  obtain ⟨fan,_⟩ := ExtLawSF2Diag.nw_local (bfs_disj j (j+1) (by omega))
    (free.mono_set sub) (by omega) wide narrow (by
      intro w hw
      apply (deg w (bfs_sub hu _ hw)).trans (card_le_card ?_)
      exact fun x hx => mem_outN.mpr ⟨heads w hw hx,(mem_outN.mp hx).2⟩)
  exact fun w hw z hz => (mem_outN.mp (fan w hw hz)).2

/-- Restart after a q+1 shell when the preceding puncture has one extra
vertex. The extra step used to reach the wide shell costs k+4≤q. -/
theorem returned_suffix_one_extra {D : CH.Digraph} {V : Finset ℕ} {u q r a k : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (k2 : 2 ≤ k) (kr : k + 1 ≤ r)
    (range : a + 2 + k+1 ≤ q) (length : k + 4 ≤ q)
    (early : (puncture D V u (a + 1)).card ≤ 2 * r + 1) (wide : (bfs D V u (a + 2)).card = q + 1)
    (ne : (bfs D V u (a + 3)).Nonempty) (narrow : (bfs D V u (a + 3)).card + 1 ≤ r)
    (flat : ∀ i, 2 ≤ i → i < k → (bfs D V u (a + 2 + i)).card = r)
    (top : (bfs D V u (a + 2 + k)).card ≤ r) : r ≤ (bfs D V u (a+2+k+1)).card := by
  classical
  let A := puncture D V u (a+1)
  let W := bfs D V u (a+2)
  have av : A ⊆ V := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i hi
  have wv : W ⊆ V := bfs_sub hu _
  have stay : ∀ v ∈ A, outN D V v ⊆ A ∪ W := by
    intro v hv x hx
    exact puncture_succ ▸ puncture_step (k := a+1) free hu (by omega) hv hx
  have proper := proper_at_four (a := a) free hu deg (by omega) rq (by omega)
    (by omega) (by omega)
  have fan := fan_of_proper free hu deg (by omega) proper wide narrow
  have down (i : ℕ) (ip : 1 ≤ i) :
      ∀ w ∈ W, ∀ z ∈ bfs D V u (a+2+i), Walk D V w z i := by
    induction i with
    | zero => omega
    | succ i ih =>
      intro w hw z hz
      by_cases zero : i=0
      · subst i
        exact .step (bfs_sub hu _ hz) (fan w hw z hz) (.refl _)
      obtain ⟨p,hp,pz⟩ := ExtFlatTopTail.bfs_parent hu (by omega : 1 ≤ a+2+i) hz
      exact (ih (by omega) w hw p hp).snoc (bfs_sub hu _ hz) pz
  obtain ⟨g,hg⟩ := card_pos.mp (by omega : 0 < (bfs D V u (a+2)).card)
  apply restart_floor free hu deg (by omega) rq k2 kr hg ne narrow (fan g hg)
    (fun i hi => down i hi g hg) _ flat top
  intro i i1 ik v hv x hx
  obtain ⟨j,upper,xj⟩ := bfs_step free hu (a+2+i) (by omega) (by omega) v hv x hx
  have high : a+2<j := by
    by_contra! low
    by_cases root : j=0
    · subst j
      rw [bfs_zero,mem_singleton] at xj
      subst x
      exact free u _ (by omega) (by omega) ((bfs_depth _ v hv).snoc hu (mem_outN.mp hx).2)
    obtain ⟨w,hw,n,n3,road⟩ : ∃ w ∈ W, ∃ n ≤ 3, Walk D V x w n := by
      by_cases atWide : j=a+2
      · exact ⟨x,by simpa only [W,atWide] using xj,0,by decide,.refl _⟩
      exact escape_one_extra free (by omega) rq av wv deg early stay
        (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨by omega,by omega⟩,xj⟩)
    exact free x (n+i+1) (by omega) (by omega)
      ((road.append (down i i1 w hw v hv)).snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  exact ⟨j-(a+2),by omega,by omega,by rwa [show a+2+(j-(a+2))=j by omega]⟩

#print axioms escape_one_extra
#print axioms returned_suffix_one_extra

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

/-- Test a q+1 or q+2 shell followed by a shortage and a flat suffix.
The last entry may be the upper bound passed by the climb. -/
def ReturnPattern (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let w := width ws last
  r ≤ q ∧ ∃ a ∈ range ws.length, ∃ k ∈ range (ws.length+1),
    2 ≤ k ∧ k+1 ≤ r ∧ a+2+k+1 ≤ q ∧ a+2+k ≤ ws.length ∧
    1 ≤ w (a+3) ∧ w (a+3)+1 ≤ r ∧ (∀ i ∈ Ico 2 k, w (a+2+i)=r) ∧
    w (a+2+k) ≤ r ∧ w (a+2+k+1) < r ∧
    ((11 ≤ r ∧ w (a+2)=q+1 ∧ k+4 ≤ q ∧ (∑ i ∈ Icc 1 (a+1), w i) ≤ 2*r+1) ∨
     (12 ≤ r ∧ w (a+2)=q+2 ∧ k+6 ≤ q ∧ (∑ i ∈ Icc 1 (a+1), w i) ≤ 2*r))

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (ReturnPattern q r ws last) := by
  unfold ReturnPattern
  infer_instance

def returnPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (ReturnPattern q r ws last)

theorem returnPat_sound (q r : ℕ) : SoundX q r (returnPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,a,_,k,_,k2,kr,room,kl,pos,dip,mids,top,short,cases⟩ := of_decide_eq_true hit
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=width ws last i := by
    have inside : i-1 < ws.length := by omega
    have row := observed (i-1) inside
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
  have upper {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length+1) :
      (bfs D V u i).card ≤ width ws last i := by
    by_cases full : i ≤ ws.length
    · exact (exactWidth i1 full).le
    have eq : i=ws.length+1 := by omega
    subst i
    simpa [bfs_pos (Nat.succ_ne_zero _),width,slot,List.getD_eq_default] using bound
  have order : (puncture D V u (a+1)).card=∑ i ∈ Icc 1 (a+1), width ws last i := by
    rw [puncture_card]
    exact sum_congr rfl (fun i hi => exactWidth (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by omega)))
  have cw := exactWidth (i := a+2) (by omega) (by omega)
  have cn := exactWidth (i := a+3) (by omega) (by omega)
  have ne := card_pos.mp (cn.ge.trans_lt' (show 0<width ws last (a+3) from pos))
  have narrow : (bfs D V u (a+3)).card+1 ≤ r := by rwa [cn]
  have flat (i : ℕ) (i2 : 2 ≤ i) (ik : i < k) : (bfs D V u (a+2+i)).card = r :=
    (exactWidth (by omega) (by omega)).trans (mids i (mem_Ico.mpr ⟨i2,ik⟩))
  have ct := (exactWidth (i := a+2+k) (by omega) kl).le.trans top
  have pay : r ≤ (bfs D V u (a+2+k+1)).card := by
    rcases cases with ⟨r11,wide,time,early⟩ | ⟨r12,wide,time,early⟩
    · exact returned_suffix_one_extra free hu deg r11 rq k2 kr room time (order.le.trans early)
        (cw.trans wide) ne narrow flat ct
    · exact ExtQPlusTwo.returned_suffix_plus_two free hu deg r12 rq k2 kr room time (order.le.trans early)
        (cw.trans wide) ne narrow flat ct
  exact short.not_ge (pay.trans (upper (by omega) (by omega)))

#print axioms returnPat_sound
-- The next upper bound can already be raised to r-1 on both measured inputs.
example : returnPat 13 13 [13,14,14,12,13] 12 = true := by decide
example : returnPat 13 13 [13,15,12,13,13] 12 = true := by decide
end LeanCH.BR.ExtTwoUnitFrontier

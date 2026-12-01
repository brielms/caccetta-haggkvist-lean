import checkpoints.laws_external_20261130.results.ext_inbox_atd_cut
import checkpoints.laws_external_20261130.results.ext_l1_landing_cone
import checkpoints.laws_external_20261130.results.ext_wide_top_core
import LeanCH.BR.BRCyclicRowCap

namespace LeanCH.BR.ExtInboxAtdPredecessor
open Finset BRq2 BRq3 ExtWideTopCore ExtTightDipAndWindow ExtMarkedPuncture
open ExtL2FarIncidence ExtRowInduction

/-- Count the prefix rows still missing a short terminal ancestor after t rounds.
Each round which leaves a row unhit contributes at least m new rows. -/
theorem far_count {D : CH.Digraph} {V P B : Finset ℕ} {q r b d h m t : ℕ}
    (free : QFree D V q) (pv : P⊆V) (bv : B⊆V) (bm : b∈B)
    (rows : ∀ x∈P, outN D V x⊆P∪B) (deg : ∀ x∈P, r≤(outN D V x).card)
    (ch : CHdegAt q d) (order : P.card≤q*d)
    (cone : h+1≤(ancestors D B b).card) (clock : t+h+1≤q)
    (price : B.card+d+m≤r+h+2) : (possible D V P b (q-1)).card≤P.card-m*t := by
  classical
  let Z := nearbyAncestors D B b h
  have zb : Z⊆B := fun _ hit => (mem_nearbyAncestors.mp hit).1
  have band := nearbyAncestors_growth (D:=D) bm h
  rw [min_eq_right cone] at band
  change h+1≤Z.card at band
  have rest := card_sdiff_add_card_eq_card zb
  let R (s : ℕ) := P.filter (fun x => ∃ z∈Z, ∃ j≤s, Walk D V x z j)
  have sub (s) : R s⊆P := filter_subset _ _
  have inc (s) : R s⊆R (s+1) := by
    intro x xm
    obtain ⟨xp,z,zm,j,js,w⟩ := mem_filter.mp xm
    exact mem_filter.mpr ⟨xp,z,zm,j,by omega,w⟩
  have count (s) : min P.card (m*s)≤(R s).card := by
    induction s with
    | zero => simp
    | succ s ih =>
      by_cases eq : R (s+1)=P
      · rw [eq]; exact min_le_left _ _
      let F := P\R (s+1)
      have ne : F.Nonempty := by
        by_contra! empty
        exact eq (Subset.antisymm (sub _) (sdiff_eq_empty_iff_subset.mp empty))
      obtain ⟨x,xf,small⟩ : ∃ x∈F, (outN D F x).card<d := by
        by_contra! big
        exact (not_lt_of_ge ((card_le_card (sdiff_subset : F⊆P)).trans order))
          (ch D F ne big (free.mono_set (sdiff_subset.trans pv)))
      obtain ⟨xp,late⟩ := mem_sdiff.mp xf
      have cover : outN D V x⊆(outN D F x∪(R (s+1)\R s))∪(B\Z) := by
        intro y hit
        obtain ⟨yv,xy⟩ := mem_outN.mp hit
        have yz : y∉Z := fun yz => late (mem_filter.mpr ⟨xp,y,yz,1,by omega,.step yv xy (.refl _)⟩)
        have ys : y∉R s := by
          intro ym
          obtain ⟨_,z,zm,j,js,w⟩ := mem_filter.mp ym
          exact late (mem_filter.mpr ⟨xp,z,zm,j+1,by omega,.step yv xy w⟩)
        rcases mem_union.mp (rows x xp hit) with yp | yb
        · by_cases next : y∈R (s+1)
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨next,ys⟩))
          exact mem_union_left _ (mem_union_left _ (mem_outN.mpr ⟨mem_sdiff.mpr ⟨yp,next⟩,xy⟩))
        exact mem_union_right _ (mem_sdiff.mpr ⟨yb,yz⟩)
      have bill := (card_le_card cover).trans (card_union_le _ _)
      have split := card_union_le (outN D F x) (R (s+1)\R s)
      have add := card_sdiff_add_card_eq_card (inc s)
      have n := deg x xp
      have limit := card_le_card (sub s)
      rw [Nat.mul_succ]
      omega
  have includeFar : possible D V P b (q-1)⊆P\R t := by
    intro x far
    obtain ⟨xp,miss⟩ := mem_filter.mp far
    refine mem_sdiff.mpr ⟨xp,?_⟩
    intro near
    obtain ⟨_,z,zm,j,jt,w⟩ := mem_filter.mp near
    obtain ⟨_,n,nh,path⟩ := mem_nearbyAncestors.mp zm
    exact miss (mem_ball_of_walk (w.append (path.mono bv)) (by omega) (bv bm))
  have room := card_sdiff_add_card_eq_card (sub t)
  have many := count t
  have lim := card_le_card includeFar
  omega

/-- A long in-shell ancestry and a certified sparse prefix suffice to make
every vertex of the prefix a near partner of the specified terminal row. -/
theorem full_reach_of_ancestors {D : CH.Digraph} {V P B : Finset ℕ} {q r b d h m t : ℕ}
    (free : QFree D V q) (pv : P⊆V) (bv : B⊆V) (bm : b∈B)
    (rows : ∀ x∈P, outN D V x⊆P∪B) (deg : ∀ x∈P, r≤(outN D V x).card)
    (ch : CHdegAt q d) (order : P.card≤q*d) (cap : P.card≤m*t)
    (cone : h+1≤(ancestors D B b).card) (clock : t+h+1≤q)
    (price : B.card+d+m≤r+h+2) : possible D V P b (q-1)=∅ := by
  have lim := far_count free pv bv bm rows deg ch order cone clock price
  exact card_eq_zero.mp (by omega)

/-- Every on-cycle row gives the full singleton cut at shell price |B|-q
when the prefix orders satisfy the two reach inequalities. -/
theorem cyclic_row_cut {D : CH.Digraph} {V P B : Finset ℕ} {q r b d h m t f l : ℕ}
    (free : QFree D V q) (pv : P⊆V) (bv : B⊆V) (bm : b∈B)
    (rows : ∀ x∈P, outN D V x⊆P∪B) (deg : ∀ x∈P, r≤(outN D V x).card)
    (ch : CHdegAt q d) (order : P.card≤q*d)
    (clock : t+h+1≤q) (price : B.card+d+m≤r+h+2) (width : B.card+(P.card-m*t)≤q+f)
    (pos : 0<l) (cyc : Walk D B b b l) :
    (outN D B b).card+(possible D V P b (q-1)).card≤f := by
  classical
  have inner := free.mono_set bv
  have q1 : 1≤q := by omega
  have lift {x y n} (w : Walk D B x y n) : (∃ j, Walk D B y b j) →
      Walk D (ancestors D B b) x y n := by
    induction w with
    | refl => exact fun _ => .refl _
    | step ym edge rest ih =>
      rintro ⟨j,tail⟩
      exact .step (mem_filter.mpr ⟨ym,_,rest.append tail⟩) edge (ih ⟨j,tail⟩)
  have av : ancestors D B b⊆B := filter_subset _ _
  have big := BRsGen.cyclic_row_degree_cap q1 (inner.mono_set av) pos (lift cyc ⟨0,.refl b⟩)
  have far := far_count free pv bv bm rows deg ch order (by omega) clock price
  have heads := BRsGen.cyclic_row_degree_cap q1 inner pos cyc
  omega

/-- Raw BFS form. At a first cumulative failure with nonnegative preceding
excess, the width condition holds with f equal to terminal excess minus slack. -/
theorem cyclic_terminal_floor {D : CH.Digraph} {V : Finset ℕ} {u q r j b d h m t f l : ℕ}
    (free : QFree D V q) (hu : u∈V) (time : j+2≤q)
    (degree : ∀ x∈V, r≤(outN D V x).card) (ch : CHdegAt q d)
    (order : (puncture D V u j).card≤q*d)
    (clock : t+h+1≤q) (price : (bfs D V u (j+1)).card+d+m≤r+h+2)
    (width : (bfs D V u (j+1)).card+((puncture D V u j).card-m*t)≤q+f)
    (bm : b∈bfs D V u (j+1))
    (pos : 0<l) (cyc : Walk D (bfs D V u (j+1)) b b l) :
    r≤(bfs D V u (j+2)).card+f := by
  have pv : puncture D V u j⊆V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i xi
  have rows (x : ℕ) (xp : x∈puncture D V u j) :
      outN D V x⊆puncture D V u j∪bfs D V u (j+1) := by
    rw [← puncture_succ]
    exact fun _ hit => puncture_step free hu (by omega) xp hit
  exact ExtInboxAtdCut.terminal_row free hu time degree ⟨b,bm,
    cyclic_row_cut free pv (bfs_sub hu _) bm rows (fun x xp => degree x (pv xp))
      ch order clock price width pos cyc⟩

/-- A sufficiently narrow nonempty shell pays the deficit using a sink. The
widths and the actual preceding order are the only shape information used. -/
theorem narrow_terminal_floor {D : CH.Digraph} {V : Finset ℕ} {u q r j d m f : ℕ}
    (free : QFree D V q) (hu : u∈V) (time : j+2≤q)
    (degree : ∀ x∈V, r≤(outN D V x).card) (ch : CHdegAt q d)
    (order : (puncture D V u j).card≤q*d)
    (budget : (puncture D V u j).card≤f+m*(q-1))
    (width : (bfs D V u (j+1)).card≤q) (ne : (bfs D V u (j+1)).Nonempty)
    (price : (bfs D V u (j+1)).card+d+m≤r+2) :
    r≤(bfs D V u (j+2)).card+f := by
  classical
  let B := bfs D V u (j+1)
  let P := puncture D V u j
  have pv : P⊆V := by
    intro x hx
    obtain ⟨i,_,xi⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i xi
  have bv : B⊆V := bfs_sub hu _
  have rows (x : ℕ) (xp : x∈P) : outN D V x⊆P∪B := by
    change outN D V x⊆puncture D V u j∪bfs D V u (j+1)
    rw [← puncture_succ]
    exact fun _ hit => puncture_step free hu (by omega) xp hit
  obtain ⟨b,bm,sink⟩ := exists_sink (free.mono_set bv) ne width
  have self : b∈ancestors D B b := mem_filter.mpr ⟨bm,0,.refl b⟩
  have lim := far_count free pv bv bm rows (fun x xp => degree x (pv xp)) ch order
    (h:=0) (m:=m) (t:=q-1) (card_pos.mpr ⟨b,self⟩) (by omega) price
  have empty : outN D B b=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx =>
    sink x (mem_outN.mp hx).1 (mem_outN.mp hx).2)
  apply ExtInboxAtdCut.terminal_row free hu time degree
  refine ⟨b,bm,?_⟩
  change (outN D B b).card+(possible D V P b (q-1)).card≤f
  change P.card≤f+m*(q-1) at budget
  rw [empty,card_empty,Nat.zero_add]
  omega

/-- info: 'LeanCH.BR.ExtInboxAtdPredecessor.far_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms far_count

/-- info: 'LeanCH.BR.ExtInboxAtdPredecessor.full_reach_of_ancestors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms full_reach_of_ancestors
/-- info: 'LeanCH.BR.ExtInboxAtdPredecessor.cyclic_row_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cyclic_row_cut
/-- info: 'LeanCH.BR.ExtInboxAtdPredecessor.cyclic_terminal_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cyclic_terminal_floor
/-- info: 'LeanCH.BR.ExtInboxAtdPredecessor.narrow_terminal_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms narrow_terminal_floor
end LeanCH.BR.ExtInboxAtdPredecessor

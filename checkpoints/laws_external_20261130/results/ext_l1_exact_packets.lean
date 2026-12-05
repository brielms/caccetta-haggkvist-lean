import checkpoints.laws_external_20261130.results.ext_l1_spill_bank

namespace LeanCH.BR.ExtL1ExactPackets
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtL1Geometry

theorem fan_sink {D : CH.Digraph} {V A B : Finset ℕ} {q r : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (small : A.card ≤ q) (bs : B.card ≤ r)
    (heads : ∀ x ∈ A, r ≤ (outN D V x).card ∧ outN D V x ⊆ A ∪ B) :
    ∀ x ∈ A, ∃ t ∈ A, ∃ n, n+1 ≤ A.card ∧ Walk D V x t n ∧ B=outN D V t := by
  classical
  obtain ⟨rank,up⟩ := exists_rank A (free.mono_set av) small
  intro x xm
  obtain ⟨t,tm,⟨n,nt,path⟩,dead⟩ := ExtUniformFar.Rch_sink av up xm
  have ta := ExtUniformFar.Rch_sub tm
  have cnt := card_le_card (ExtUniformFar.Rch_sub (D := D) (P := A) (w := x))
  have rne := card_pos.mpr (show (ExtUniformFar.Rch D A x).Nonempty from ⟨t,tm⟩)
  have row := heads t ta
  refine ⟨t,ta,n,by omega,path,(eq_of_subset_of_card_le ?_ (bs.trans row.1)).symm⟩
  intro z zo
  exact (mem_union.mp (row.2 zo)).resolve_left (fun za => dead z za (mem_outN.mp zo).2)

/-- A first full fan, two consecutive packets of size r, and a final
smaller packet cannot support the required rows. An earlier source
chooses any sink in the intermediate packet using its complete fan. -/
theorem two_full {D : CH.Digraph} {V C S X Y Z N : Finset ℕ} {q g r : ℕ} {F : ℕ → ℕ}
    (c : Circuit D V C q g F) (sc : S ⊆ C) (many : 3 + (g - q) < S.card)
    (time : r + 1 ≤ q) (q4 : 4 ≤ q) (r1 : 1 ≤ r)
    (xv : X ⊆ V) (yv : Y ⊆ V) (zv : Z ⊆ V) (xn : X.Nonempty)
    (sizeX : X.card ≤ r - 1) (sizeY : Y.card = r) (sizeZ : Z.card = r) (last : N.card < r)
    (paid : ∀ a ∈ S, ∀ x ∈ X, D a x = true)
    (rowX : ∀ x ∈ X, r ≤ (outN D V x).card ∧ outN D V x ⊆ (X ∪ Y) ∪ C)
    (rowY : ∀ y ∈ Y, r ≤ (outN D V y).card ∧ outN D V y ⊆ ((X ∪ Y) ∪ Z) ∪ C)
    (rowZ : ∀ z ∈ Z, r ≤ (outN D V z).card ∧ outN D V z ⊆ (((X ∪ Y) ∪ Z) ∪ N) ∪ C) : False := by
  classical
  have reachX (x : ℕ) (xm : x ∈ X) (a : ℕ) (am : a ∈ S) : Walk D V a x 1 :=
    .step (xv xm) (paid a am x xm) (.refl _)
  have cleanX (x : ℕ) (xm : x ∈ X) : r ≤ (outN D V x).card ∧ outN D V x ⊆ X ∪ Y := by
    have blind := c.blind sc (by omega : 1+(g-q)<S.card) (by omega : 1+1 ≤ q) (reachX x xm)
    exact ⟨(rowX x xm).1,fun z zo => (mem_union.mp ((rowX x xm).2 zo)).resolve_right
      (fun zc => blind z zc (mem_outN.mp zo).2)⟩
  have fanX := fan_sink c.free xv (by omega) sizeY.le cleanX
  obtain ⟨x,xm⟩ := xn
  obtain ⟨s,sm,_,_,_,sell⟩ := fanX x xm
  have reachY (y : ℕ) (ym : y ∈ Y) (a : ℕ) (am : a ∈ S) : Walk D V a y 2 :=
    (reachX s sm a am).snoc (yv ym) (mem_outN.mp (sell ▸ ym)).2
  have xToY (x : ℕ) (xm : x ∈ X) (y : ℕ) (ym : y ∈ Y) :
      ∃ n ≤ X.card, Walk D V x y n := by
    obtain ⟨s,_,l,le,p,all⟩ := fanX x xm
    exact ⟨l+1,le,p.snoc (yv ym) (mem_outN.mp (all ▸ ym)).2⟩
  have cleanY (y : ℕ) (ym : y ∈ Y) : r ≤ (outN D V y).card ∧ outN D V y ⊆ Y ∪ Z := by
    have blind := c.blind sc (by omega : 2+(g-q)<S.card) (by omega : 2+1 ≤ q) (reachY y ym)
    refine ⟨(rowY y ym).1,?_⟩
    intro z zo
    have edge := (mem_outN.mp zo).2
    have go := (mem_union.mp ((rowY y ym).2 zo)).resolve_right (fun zc => blind z zc edge)
    rcases mem_union.mp go with xy | zz
    · rcases mem_union.mp xy with zx | zy
      · obtain ⟨n,nt,path⟩ := xToY z zx y ym
        exact (c.free z _ (by omega) (by omega) (path.snoc (xv zx) edge)).elim
      exact mem_union_left _ zy
    exact mem_union_right _ zz
  have fanY := fan_sink c.free yv (by omega) sizeZ.le cleanY
  obtain ⟨y,ym⟩ := card_pos.mp (by omega : 0<Y.card)
  obtain ⟨t,tm,_,_,_,tall⟩ := fanY y ym
  have reachZ (z : ℕ) (zm : z ∈ Z) (a : ℕ) (am : a ∈ S) : Walk D V a z 3 :=
    (reachY t tm a am).snoc (zv zm) (mem_outN.mp (tall ▸ zm)).2
  obtain ⟨z,zm,dead⟩ := exists_sink (c.free.mono_set zv) (card_pos.mp (by omega : 0<Z.card)) (by omega)
  have blind := c.blind sc many q4 (reachZ z zm)
  have remain : outN D V z ⊆ N := by
    intro w wo
    have edge := (mem_outN.mp wo).2
    have go := (mem_union.mp ((rowZ z zm).2 wo)).resolve_right (fun wc => blind w wc edge)
    rcases mem_union.mp go with xyz | wn
    · rcases mem_union.mp xyz with xy | wz
      · rcases mem_union.mp xy with wx | wy
        · obtain ⟨l,lt,path⟩ := xToY w wx t tm
          exact (c.free w _ (by omega) (by omega) ((path.snoc (zv zm) (mem_outN.mp (tall ▸ zm)).2).snoc (xv wx) edge)).elim
        obtain ⟨s,_,l,ls,path,all⟩ := fanY w wy
        exact (c.free w _ (by omega) (by omega) ((path.snoc (zv zm) (mem_outN.mp (all ▸ zm)).2).snoc (yv wy) edge)).elim
      exact (dead w wz edge).elim
    exact wn
  exact (Nat.not_le_of_gt last) ((rowZ z zm).1.trans (card_le_card remain))

#print axioms two_full
end LeanCH.BR.ExtL1ExactPackets

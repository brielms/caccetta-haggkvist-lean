import checkpoints.laws_external_20261130.results.ext_wide_top_core
import checkpoints.laws_external_20261130.results.ext_tail_escape

namespace LeanCH.BR.ExtL2TriangleReturn
open Finset BRq2 BRq3 ExtUniformFar ExtTightDipAndWindow

def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n + (n+1)

/-- A whole shell flowing to b cannot return to a ranked predecessor core
without paying for a triangular family of distinct rows in that core.
A parent of b accounts for one additional row outside the reached set. -/
theorem single_return {D : CH.Digraph} {V A B : Finset ℕ} {a b q r e h : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V)
    (rank : ℕ → ℕ) (up : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (closed : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (width : B.card ≤ r + e) (allReach : ∀ x ∈ B, ∃ j, Walk D B x b j)
    (am : a ∈ A) (bm : b ∈ B) (back : D b a = true)
    (parent : ∃ p ∈ A, D p b = true) (hr : h ≤ r) (time : e + h + 1 ≤ q) (room : h + 2 ≤ q) :
    triangle h+2 ≤ A.card := by
  classical
  let R := A.filter fun x => Near D A a h x
  have rk (j n x : ℕ) (jn : j+n=h) (xm : x ∈ A) (road : Walk D A a x j) :
      triangle n ≤ (above rank R x).card := by
    induction n generalizing j x with
    | zero => simp [triangle]
    | succ n ih =>
      obtain ⟨Z,zb,large,short⟩ :=
        ExtWideTopCore.short_ancestor_set bm allReach (n := min B.card (e+(n+1))) (min_le_left _ _)
      have split : outN D V x ⊆ outN D A x ∪ (B \ Z) := by
        intro y yo
        rcases mem_union.mp (closed x xm yo) with ya | yb
        · exact mem_union_left _ (mem_outN.mpr ⟨ya,(mem_outN.mp yo).2⟩)
        apply mem_union_right
        refine mem_sdiff.mpr ⟨yb,?_⟩
        intro yz
        obtain ⟨i,small,path⟩ := short y yz
        have cycle := (((road.mono av).snoc (bv yb) (mem_outN.mp yo).2).append
          (path.mono bv)).snoc (av am) back
        exact free a _ (by omega) (by omega) cycle
      have rc := card_sdiff_add_card_eq_card zb
      have cnt := (deg x xm).trans ((card_le_card split).trans (card_union_le _ _))
      have many : n+1 ≤ (outN D A x).card := by omega
      have ins (z : ℕ) (hz : z ∈ outN D A x) : z ∈ R :=
        mem_filter.mpr ⟨(mem_outN.mp hz).1,j+1,by omega,road.snoc (mem_outN.mp hz).1 (mem_outN.mp hz).2⟩
      obtain ⟨y,ym,drop⟩ := exists_head rank (X := R) (fun y hy => ins y hy)
        (card_pos.mp (by omega : 0 < (outN D A x).card))
        (fun y hy => up x xm y (mem_outN.mp hy).1 (mem_outN.mp hy).2)
      have yy := mem_outN.mp ym
      have rest := ih (j+1) y (by omega) yy.1 (road.snoc yy.1 yy.2)
      simp only [triangle]
      omega
  have init : a ∈ R := mem_filter.mpr ⟨am,0,by omega,.refl _⟩
  have cnt := rk 0 h a (by omega) am (.refl a)
  have bigger := above_card_lt (h := rank) init
  obtain ⟨p,pa,pb⟩ := parent
  have outside : p ∉ R := by
    intro pr
    obtain ⟨_,j,jh,pw⟩ := mem_filter.mp pr
    exact free a _ (by omega) (by omega) (((pw.mono av).snoc (bv bm) pb).snoc (av am) back)
  have increase := card_erase_add_one pa
  have bound := card_le_card (show R ⊆ A.erase p from fun x xr =>
    mem_erase.mpr ⟨fun eq => outside (eq ▸ xr),(mem_filter.mp xr).1⟩)
  omega

#print axioms single_return

/-- At the second BFS shell all its vertices reach the same return if it
is entirely tail closure and has just one raw tail. -/
theorem second_shell {D : CH.Digraph} {V : Finset ℕ} {u q r e h b : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ x ∈ V, r ≤ (outN D V x).card)
    (rq : r ≤ q) (q3 : 3 ≤ q) (first : (bfs D V u 1).card = r)
    (width : (bfs D V u 2).card = r + e)
    (full : bfs D V u 2 ⊆ ClaudeLawS6.Tl D V (bfs D V u) 2)
    (bm : b ∈ bfs D V u 2) (bad : ¬outN D V b ⊆ bfs D V u 2 ∪ bfs D V u 3)
    (sole : ∀ z ∈ bfs D V u 2, (¬outN D V z ⊆ bfs D V u 2 ∪ bfs D V u 3) → z = b)
    (hr : h ≤ r) (clock : e + h + 1 ≤ q) (room : h + 2 ≤ q) :
    triangle h+2 ≤ r := by
  obtain ⟨j,lo,hi,a,am,ba⟩ := ExtTailEscape.raw_head free hu (i := 2) (by decide) q3 bm bad
  have idx : j=1 := by omega
  subst j
  have av := bfs_sub (D := D) hu 1
  obtain ⟨rank,up⟩ := ExtTightDipAndWindow.exists_rank (bfs D V u 1) (free.mono_set av) (first.le.trans rq)
  have closed (x : ℕ) (xm : x ∈ bfs D V u 1) :
      outN D V x ⊆ bfs D V u 1 ∪ bfs D V u 2 := by
    by_contra notClosed
    obtain ⟨j,j1,j0,_⟩ := ExtTailEscape.raw_head free hu (i := 1) (by decide) (by omega) xm notClosed
    omega
  have reaches (x : ℕ) (xm : x ∈ bfs D V u 2) : ∃ j, Walk D (bfs D V u 2) x b j := by
    obtain ⟨_,z,zm,n,path,raw⟩ := ClaudeLawS6.mem_Tl.mp (full xm)
    exact ⟨n,sole z zm raw ▸ path⟩
  rw [←first]
  exact single_return free av (bfs_sub hu 2) rank up closed (fun x xm => deg x (av xm))
    width.le reaches am bm ba (ExtFlatTopTail.bfs_parent hu (i := 1) (by decide) bm) hr clock room

#print axioms second_shell

private theorem triangle_grow (t n : ℕ) : triangle t+n ≤ triangle (t+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    change triangle t+(n+1) ≤ triangle (t+n)+(t+n+1)
    omega

/-- At the measured terminal budget, a sole return shared by the entire
shell cannot land in a ranked preceding core with a parent of that return.
The cutoff 31 for a core of size at most r is attained from below at 30. -/
theorem terminal_22 {D : CH.Digraph} {V A B : Finset ℕ} {a b q r : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (bv : B ⊆ V) (rq : r ≤ q)
    (rank : ℕ → ℕ) (up : ∀ x ∈ A, ∀ y ∈ A, D x y = true → rank x < rank y)
    (closed : ∀ x ∈ A, outN D V x ⊆ A ∪ B) (deg : ∀ x ∈ A, r ≤ (outN D V x).card)
    (width : B.card ≤ r + 22) (allReach : ∀ x ∈ B, ∃ j, Walk D B x b j)
    (am : a ∈ A) (bm : b ∈ B) (back : D b a = true) (parent : ∃ p ∈ A, D p b = true)
    (size : (31 ≤ r ∧ A.card ≤ r) ∨ (33 ≤ r ∧ A.card ≤ r + 22)) : False := by
  have r31 : 31 ≤ r := by rcases size with s | s <;> omega
  have need := single_return (e := 22) (h := r-23) free av bv rank up closed deg width
    allReach am bm back parent (by omega) (by omega) (by omega)
  rcases size with s | s
  · have lb := triangle_grow 8 (r-31)
    rw [show 8+(r-31)=r-23 by omega] at lb
    have base : triangle 8=36 := by decide
    omega
  · have lb := triangle_grow 10 (r-33)
    rw [show 10+(r-33)=r-23 by omega] at lb
    have base : triangle 10=55 := by decide
    omega

#print axioms terminal_22
end LeanCH.BR.ExtL2TriangleReturn

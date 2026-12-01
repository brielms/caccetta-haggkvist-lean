import checkpoints.laws_external_20261130.results.ext_l1_landing_cone
import checkpoints.laws_external_20261130.results.ext_flat_top_tail

namespace LeanCH.BR.ExtL2SignedForward
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtRowInduction ClaudeLawS6

/-- A fixed earlier vertex viewed as a source. -/
noncomputable def missed (D : CH.Digraph) (V : Finset ℕ) (x t : ℕ) (B : Finset ℕ) :=
  (B \ ball D V x t).card

/-- Order of the starting core prices the first forward step, allowing
an arbitrary target subset and a certified internal degree m. -/
theorem seed {D : CH.Digraph} {V A B : Finset ℕ} {q r x t m h : ℕ}
    (free : QFree D V q) (av : A ⊆ V) (xa : x ∈ A)
    (rows : ∀ a ∈ A, outN D V a ⊆ A ∪ B) (deg : ∀ a ∈ A, r ≤ (outN D V a).card)
    (ch : CHdegAt q m) (order : A.card ≤ q*m) (clock : A.card ≤ (h+1)*t)
    (bv : B ⊆ V) :
    missed D V x t B+r+1 ≤ B.card+m+h := by
  classical
  let Z := B \ ball D V x t
  have diff := card_sdiff_add_card_eq_card (show Z ⊆ B from sdiff_subset)
  change Z.card+r+1 ≤ B.card+m+h
  by_contra! bad
  have sparse : ∀ S ⊆ A, S.Nonempty → ∃ a ∈ S, (outN D S a).card < m := by
    intro S sa ne
    by_contra! all
    have gt := ch D S ne all (free.mono_set (sa.trans av))
    have bound := (card_le_card sa).trans order
    omega
  obtain ⟨z,zz,n,nt,path⟩ := ExtL1LandingCone.reaches_targets (Z := Z) rows deg sparse
    (by omega : (B \ Z).card+m+(h+1) ≤ r+1) clock x xa
  exact (mem_sdiff.mp zz).2 (mem_ball.mpr ⟨bv (mem_sdiff.mp zz).1,n,nt,path⟩)

/-- One step from the reached part of the clean core. When the exceptional
q+1 vertices are all reached, every next-shell vertex has a reached parent. -/
theorem spread {D : CH.Digraph} {V L A B : Finset ℕ} {q r x t : ℕ}
    (free : QFree D V q) (av : A ⊆ L) (lv : L ⊆ V) (bv : B ⊆ V)
    (width : L.card ≤ q+1) (rows : ∀ a ∈ A, outN D V a ⊆ A ∪ B)
    (deg : ∀ a ∈ A, r ≤ (outN D V a).card)
    (parent : ∀ y ∈ B, ∃ a ∈ L, D a y=true)
    (floor : missed D V x t L < A.card) :
    missed D V x (t+1) B=0 ∨ missed D V x (t+1) B+r ≤ B.card+missed D V x t L := by
  classical
  let S := A ∩ ball D V x t
  have sa : S ⊆ A := inter_subset_left
  have sl := sa.trans av
  have ast := card_sdiff_add_card_inter A (ball D V x t)
  have miss := card_le_card (sdiff_subset_sdiff_left av (u := ball D V x t))
  change (L \ ball D V x t).card < A.card at floor
  have ne : S.Nonempty := card_pos.mp (by change 0 < (A ∩ ball D V x t).card; omega)
  have arrive {a y : ℕ} (hit : a ∈ ball D V x t) (yv : y ∈ V) (edge : D a y=true) :
      y ∈ ball D V x (t+1) := by
    obtain ⟨_,n,nt,path⟩ := mem_ball.mp hit
    exact mem_ball.mpr ⟨yv,n+1,by omega,path.snoc yv edge⟩
  by_cases size : S.card ≤ q
  · right
    obtain ⟨a,asm,sink⟩ := exists_sink (free.mono_set (sl.trans lv)) ne size
    have cover : outN D V a ⊆ (L \ ball D V x t) ∪ (B ∩ ball D V x (t+1)) := by
      intro y yo
      obtain ⟨yv,edge⟩ := mem_outN.mp yo
      rcases mem_union.mp (rows a (sa asm) yo) with ya | yb
      · exact mem_union_left _ (mem_sdiff.mpr ⟨av ya,fun reached => sink y (mem_inter.mpr ⟨ya,reached⟩) edge⟩)
      exact mem_union_right _ (mem_inter.mpr ⟨yb,arrive (mem_inter.mp asm).2 yv edge⟩)
    have bill := (deg a (sa asm)).trans ((card_le_card cover).trans (card_union_le _ _))
    have sum := card_sdiff_add_card_inter B (ball D V x (t+1))
    unfold missed
    omega
  left
  have eq : S=L := eq_of_subset_of_card_le sl (by omega)
  apply card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr ?_)
  intro y yb
  obtain ⟨a,al,edge⟩ := parent y yb
  have asm : a ∈ S := eq.symm ▸ al
  exact arrive (mem_inter.mp asm).2 (bv yb) edge

/-- Signed widths telescope for the *same* source through every reached
core. Only the order threshold of each intervening core is needed. -/
theorem chain {D : CH.Digraph} {V : Finset ℕ} {q r u x j n t C : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ a ∈ V, r ≤ (outN D V a).card)
    (j1 : 1 ≤ j) (base : missed D V x t (bfs D V u j) ≤ E j+C)
    (account : ∀ h<n, E (j+h)+(bfs D V u (j+h+1)).card=E (j+h+1)+r)
    (width : ∀ h<n, (bfs D V u (j+h)).card ≤ q+1)
    (floor : ∀ h<n, E (j+h)+C < (Yc D V (bfs D V u) (j+h)).card) :
    missed D V x (t+n) (bfs D V u (j+n)) ≤ E (j+n)+C := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    have prev := ih (fun h lt => account h (by omega)) (fun h lt => width h (by omega)) (fun h lt => floor h (by omega))
    let A := Yc D V (bfs D V u) (j+n)
    have sub : A ⊆ bfs D V u (j+n) := sdiff_subset
    have pa : ∀ y ∈ bfs D V u (j+n+1), ∃ a ∈ bfs D V u (j+n), D a y=true := by
      intro y yb
      exact ExtFlatTopTail.bfs_parent hu (by omega) yb
    have step := spread (x := x) (t := t+n) free sub (bfs_sub hu _) (bfs_sub hu _) (width n (by omega))
      (fun a xa => Yc_closed xa) (fun a xa => deg a (bfs_sub hu _ (sub xa))) pa (prev.trans_lt (floor n (by omega)))
    have bill := account n (by omega)
    change missed D V x (t+n+1) (bfs D V u (j+n+1)) ≤ E (j+n+1)+C
    omega

/-- A clean landing reaches all but E(k)+C terminal vertices in the given
clock. The first step spends its own core order; every later step charges
only the signed change in excess, even across narrow layers. -/
theorem landing {D : CH.Digraph} {V : Finset ℕ} {q r u x j n t C : ℕ} (E : ℕ → ℕ)
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ a ∈ V, r ≤ (outN D V a).card)
    (rq : r ≤ q) (q1 : 1 ≤ q) (xc : x ∈ Yc D V (bfs D V u) j)
    (initial : (bfs D V u j).card ≤ r+E j) (wi : (bfs D V u j).card ≤ q+1)
    (clock : (Yc D V (bfs D V u) j).card ≤ (C+1)*t)
    (start : E j+(bfs D V u (j+1)).card=E (j+1)+r)
    (account : ∀ h<n, E (j+1+h)+(bfs D V u (j+1+h+1)).card=E (j+1+h+1)+r)
    (width : ∀ h<n, (bfs D V u (j+1+h)).card ≤ q+1)
    (floor : ∀ h<n, E (j+1+h)+C < (Yc D V (bfs D V u) (j+1+h)).card) :
    missed D V x (t+n) (bfs D V u (j+1+n)) ≤ E (j+1+n)+C := by
  let A := Yc D V (bfs D V u) j
  have sub : A ⊆ bfs D V u j := sdiff_subset
  have av := sub.trans (bfs_sub hu j)
  have wc := card_le_card sub
  have rows (a : ℕ) (ha : a ∈ A) := Yc_closed ha
  have quota (a : ℕ) (ha : a ∈ A) := deg a (av ha)
  apply chain E free hu deg (by omega) _ account width floor
  by_cases small : A.card ≤ q
  · have bill := seed free av xc rows quota base_one (by simpa using small) clock (bfs_sub hu (j+1))
    omega
  have bill := seed free av xc rows quota (base_two q1) (by omega) clock (bfs_sub hu (j+1))
  omega

/-- If at most one terminal vertex is still missed at radius q−2, the
returning row has no incoming arc from the terminal shell. -/
theorem isolated_return {D : CH.Digraph} {V B : Finset ℕ} {x z t q : ℕ}
    (free : QFree D V q) (bv : B ⊆ V) (xv : x ∈ V) (zb : z ∈ B)
    (zx : D z x=true) (time : t+2 ≤ q) (one : missed D V x t B ≤ 1) :
    ∀ y ∈ B, D y z ≠ true := by
  classical
  intro y yb yz
  have zn : z ∉ ball D V x t := fun hit => no_back_arc free xv hit (by omega) zx
  have yn : y ∉ ball D V x t := by
    intro hit
    obtain ⟨_,l,lt,path⟩ := mem_ball.mp hit
    exact free x _ (by omega) (by omega) ((path.snoc (bv zb) yz).snoc xv zx)
  have diff : y ≠ z := by rintro rfl; exact loopfree free (by omega) (bv yb) yz
  have two : ({y,z} : Finset ℕ) ⊆ B \ ball D V x t :=
    insert_subset (mem_sdiff.mpr ⟨yb,yn⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨zb,zn⟩))
  have cap := card_le_card two
  rw [card_pair diff] at cap
  unfold missed at one
  omega

#print axioms seed
#print axioms spread
#print axioms chain
/-- info: 'LeanCH.BR.ExtL2SignedForward.landing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms landing
#print axioms isolated_return
end LeanCH.BR.ExtL2SignedForward



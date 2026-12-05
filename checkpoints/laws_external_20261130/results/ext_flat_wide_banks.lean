import checkpoints.laws_external_20261130.results.ext_early_donor_discount

namespace LeanCH.BR.ExtFlatWideBanks
open Finset BRq2 BRq3 ExtMarkedPuncture ExtTightDipAndWindow ExtTailVector ClaudeLawS6

/-- Overloaded first-shell rows can be deleted alongside a nonadjacent
closed-core slice. Only the second slice pays its cardinality as local loss. -/
theorem high_separated_floor {D : CH.Digraph} {V : Finset ℕ} {u q r i k p s d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (i3 : 3 ≤ i) (ik : i < k) (kq : k + 2 ≤ q)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r)
    (pr : p ≤ r) (pt : p + k ≤ q) (dt : d + k ≤ q)
    (small : (bfs D V u i).card ≤ q) (after : (bfs D V u (i + 1)).card ≤ r)
    (core : s ≤ ExtShellPacking.capacity q r i (puncture D V u (i - 2)).card
      (bfs D V u (i - 1)).card (bfs D V u i).card)
    (st : s + (k - i) + 1 ≤ q) (sd : s + d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - (p + s) + h + h*(d - (e + 1)) + ((bfs D V u (k + 1)).card - q) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let L := bfs D V u
  let C := Yc D V L i
  have cw : C ⊆ L i := sdiff_subset
  have cv := cw.trans (bfs_sub hu i)
  obtain ⟨P,pa,enough,limited,pblind⟩ :=
    ExtOneRiseGap.high_first_bank free hu degree rq (by omega) kq pr (by omega) pt dt d1 one two
  have cap := certified_closure_cap (k := i-2) free hu (by omega) rq degree
  rw [show i-2+1=i-1 by omega,show i-2+2=i by omega] at cap
  have cut := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := i))
  change C.card+(Tl D V L i).card=(L i).card at cut
  simp only [ExtShellPacking.capacity,ite_eq_right (show i ≠ 1 by omega)] at core
  have enoughC : s ≤ C.card := by dsimp [L] at cut; omega
  obtain ⟨G,gc,gs,gblind⟩ := ExtFirstShellDiscount.protected_in_core free hu degree cw
    (free.mono_set cv) (by omega) ((card_le_card cw).trans small) enoughC
    (fun _ xc => Yc_closed xc) after
  have gw := gc.trans cw
  have dis := (bfs_disj (D := D) (V := V) (u := u) 1 i (by omega)).mono pa gw
  have size := card_union_of_disjoint dis
  rw [gs] at size
  have loc {j} (lo : 1 ≤ j) (jk : j ≤ k) : L j ⊆ puncture D V u k :=
    fun _ xm => mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨lo,jk⟩,xm⟩
  apply ExtRowWideDiscount.row_floor (H := P∪G) free hu degree kq _ d1 h1 allow
    (union_subset (pa.trans (loc (by decide : 1 ≤ 1) (by omega))) (gw.trans (loc (by omega) ik.le)))
    rfl _ top keep fit ch (by omega)
  · intro j lo jk v vj kept
    by_cases first : j=1
    · subst j
      have cover : outN D (P∪G) v ⊆ outN D P v := by
        intro y yh
        obtain ⟨ym,edge⟩ := mem_outN.mp yh
        rcases mem_union.mp ym with yp | yg
        · exact mem_outN.mpr ⟨yp,edge⟩
        · obtain ⟨a,le,ya⟩ := bfs_step free hu 1 le_rfl (by omega) v vj y (mem_outN.mpr ⟨cv (gc yg),edge⟩)
          exact (disjoint_left.mp (bfs_disj a i (by omega)) ya (gw yg)).elim
      exact (Nat.add_le_add_left (card_le_card cover) d).trans (limited v vj (fun vp => kept (mem_union_left _ vp)))
    · have cover : outN D (P∪G) v ⊆ G := by
        intro y yh
        obtain ⟨ym,edge⟩ := mem_outN.mp yh
        exact (mem_union.mp ym).resolve_left (fun yp => pblind j (by omega) (by omega) v vj y yp edge)
      have lim := card_le_card cover
      omega
  · intro j lo hi v vj x xh
    rcases mem_union.mp xh with xp | xg
    · exact pblind j (by omega) hi v vj x xp
    · exact gblind j (by omega) (by omega) v vj x xg

/-- A protected first-shell slice can make the later donor core proper
when the raw closure budget falls short. -/
theorem shielded_donor_floor {D : CH.Digraph} {V : Finset ℕ} {u q r m p b f t s k d h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ v ∈ V, r ≤ (outN D V v).card)
    (rq : r ≤ q) (m1 : 1 ≤ m) (mk : m + 2 < k) (kq : k + 2 ≤ q)
    (one : (bfs D V u 1).card = r) (two : (bfs D V u 2).card ≤ r)
    (pRoom : p + b ≤ r) (pTime : p + m + 1 ≤ q) (b1 : 1 ≤ b) (f1 : 1 ≤ f)
    (fsize : f ≤ (bfs D V u (m + 2)).card) (ffit : (bfs D V u (m + 2)).card + b ≤ r + f)
    (smaller : ExtRowInduction.CHdegAt q b)
    (coreBill : (puncture D V u (m + 1)).card - p + f*b ≤ q * b)
    (narrow : (bfs D V u (m + 3)).card < r) (size : (bfs D V u (m + 2)).card ≤ 2 * q)
    (exceptions : 2 * (bfs D V u (m + 2)).card ≤ 2 * q+2+t) (live : 1 ≤ r - t) (s2 : 2 ≤ s)
    (small : (puncture D V u (m + 1)).card ≤ 2 * (r - t) ∨ (8 ≤ r - t ∧ s ≤ 2 + (r - t) / 4 ∧
      (puncture D V u (m + 1)).card ≤ s * (r - t)))
    (time : k + t + s ≤ q + m) (dr : d ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (allow : (bfs D V u (k + 1)).card ≤ q ∨ 1 ≤ e) (top : (bfs D V u (k + 1)).card ≤ 2 * q)
    (keep : h ≤ (bfs D V u (k + 1)).card) (fit : (bfs D V u (k + 1)).card + d ≤ r + h)
    (ch : ExtRowInduction.CHdegAt q d)
    (price : (puncture D V u k).card - (puncture D V u (m + 2)).card + h + h*(d - (e + 1))+
      ((bfs D V u (k + 1)).card - q) ≤ q * d) : r ≤ (bfs D V u (k+2)).card+e := by
  obtain ⟨P,pa,pc,blind⟩ := ExtFirstShellDiscount.protected_first_vertices free hu degree rq
    (by omega) one two (by omega : p ≤ r)
  have proper := ExtNextReturn.proper_discount (k := m+1) (d := b) (h := f) free hu degree
    (by omega) pRoom b1 f1
    (fun x xp => mem_biUnion.mpr ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,pa xp⟩) pc
    (fun j lo hi v vj x xp => blind j (by omega) (by omega) v vj x xp)
    fsize ffit smaller coreBill
  have access := ExtEarlyDonor.shifted_access free hu degree rq (by omega) proper
    narrow size exceptions live s2 small
  exact ExtEarlyDonor.whole_prefix_floor free hu degree mk kq (by omega) access dr d1 h1
    allow top keep fit ch price

#print axioms high_separated_floor
#print axioms shielded_donor_floor
end LeanCH.BR.ExtFlatWideBanks

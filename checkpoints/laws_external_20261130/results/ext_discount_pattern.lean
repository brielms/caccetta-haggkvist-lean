import checkpoints.shen_extension.ShapeClimbDead4
import checkpoints.laws_external_20261130.results.ext_second_rise_discount
import checkpoints.laws_external_20261130.results.ext_last_width_keys

namespace LeanCH.BR.ExtDiscountPattern
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtMarkedPuncture ClaudeLawS6 ShapeClimbDead ShapeClimbX

/-- Four terminal vertices can be selected after an initial rise in layer two.
The shield may be used at any later depth within its return budget. -/
theorem second_shell_floor {D : CH.Digraph} {V : Finset ℕ} {u q r k d p h e : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (r11 : 11 ≤ r) (rq : r ≤ q) (k4 : 4 ≤ k) (kq : k + 2 ≤ q)
    (p4 : p ≤ 4) (protect : p + k ≤ q + 1) (room : d + p ≤ r) (d1 : 1 ≤ d) (h1 : 1 ≤ h)
    (one : (bfs D V u 1).card = r) (wide : (bfs D V u 2).card = r + 1)
    (mid : (bfs D V u 3).card = r) (afterMid : (bfs D V u 4).card ≤ r)
    (ns : (bfs D V u (k + 1)).card ≤ q) (hs : h ≤ (bfs D V u (k + 1)).card)
    (fit : (bfs D V u (k + 1)).card + d ≤ r + h) (ch : ExtRowInduction.CHdegAt q d)
    (bill : (puncture D V u k).card - p + h+h*(d - (e + 1)) ≤ q * d) :
    r ≤ (bfs D V u (k+2)).card+e := by
  classical
  let L := bfs D V u
  let Y (j : ℕ) := Yc D V L j
  have sub (m : ℕ) : Y m ⊆ L m := sdiff_subset
  have shield {m g} (m2 : 2 ≤ m) (m3 : m ≤ 3) (g1 : 1 ≤ g) (ac : QFree D (Y m) g)
      (size : (Y m).card ≤ g) (four : 4 ≤ (Y m).card) (next : (L (m+1)).card ≤ r) :
      r ≤ (bfs D V u (k+2)).card+e := by
    obtain ⟨H,hy,hc,blind⟩ := ExtFirstShellDiscount.protected_in_core free hu deg (sub m) ac g1 size
      (p4.trans four) (fun _ vm => Yc_closed vm) next
    exact ExtFirstShellDiscount.shielded_floor free hu deg kq room d1 h1
      (fun x hx => mem_biUnion.mpr ⟨m,mem_Icc.mpr ⟨by omega,by omega⟩,sub m (hy hx)⟩)
      hc (fun j hj hi => blind j (by omega) (by omega)) ns hs fit ch bill
  by_cases ac : QFree D (L 2) (r+1)
  · exact shield (m := 2) (by decide) (by decide) (by omega) (ac.mono_set (sub _))
      ((card_le_card (sub _)).trans wide.le) (ExtWideTopCore.second_wide_core_four free hu deg r11 rq one wide) mid.le
  have flat (i : ℕ) (i1 : 1 ≤ i) (ik : i<2) : (bfs D V u i).card=r := by rwa [show i=1 by omega]
  have tails := (ExtSeparatedCycle.cyclic_wide_separated_floor free hu deg (by omega) rq
    (by decide : 2 ≤ 2) (by omega) flat wide mid ac).1
  change 2*(Tl D V L 3).card ≤ r+1 at tails
  have part : (Y 3).card+(Tl D V L 3).card=(L 3).card := card_sdiff_add_card_eq_card Tl_sub
  change (L 3).card=r at mid
  exact shield (m := 3) (by decide) (by decide) (by omega : 1 ≤ q)
    (free.mono_set ((sub 3).trans (bfs_sub hu _))) ((card_le_card (sub _)).trans (mid.le.trans rq))
    (by omega) afterMid

private def width (ws : List ℕ) (last i : ℕ) := slot ws last (i-1)

/-- Both shields use the same order inequality. The degree and the last
exact layer are searched; an upper bound may occupy the following slot. -/
def Discount (q r : ℕ) (ws : List ℕ) (last : ℕ) : Prop :=
  let W := width ws last
  r ≤ q ∧ W 1=r ∧ ∃ k ∈ Icc 2 (ws.length-1), k+1 ≤ ws.length ∧ k+2 ≤ q ∧
    W (k+1) ≤ q ∧ W (k+2)<r ∧ ∃ d ∈ Icc 2 r, 2*d-5 ≤ q ∧
    let second := r < W 2
    let p := if second then min 4 (min (r-d) (q+1-k)) else min (r-d) (q-k)
    let h := max 1 (W (k+1)+d-r)
    let e := r-1-W (k+2)
    (second → 11 ≤ r ∧ 4 ≤ k ∧ W 2=r+1 ∧ W 3=r ∧ W 4 ≤ r) ∧
    h ≤ W (k+1) ∧ (∑ i ∈ Icc 1 k, W i)-p+h+h*(d-(e+1)) ≤ q*d

instance (q r : ℕ) (ws : List ℕ) (last : ℕ) : Decidable (Discount q r ws last) := by
  unfold Discount
  infer_instance

def discountPat (q r : ℕ) (ws : List ℕ) (last : ℕ) := decide (Discount q r ws last)

theorem discountPat_sound (q r : ℕ) : SoundX q r (discountPat q r) := by
  intro D V u ws last free deg hu _ observed bound hit
  obtain ⟨rq,one,k,km,kl,kq,top,short,d,dm,window,side,keep,bill⟩ := of_decide_eq_true hit
  obtain ⟨k2,_⟩ := mem_Icc.mp km
  obtain ⟨d2,dr⟩ := mem_Icc.mp dm
  let W := width ws last
  let p := if r < W 2 then min 4 (min (r-d) (q+1-k)) else min (r-d) (q-k)
  let h := max 1 (W (k+1)+d-r)
  let e := r-1-W (k+2)
  change (r<W 2 → 11 ≤ r ∧ 4 ≤ k ∧ W 2=r+1 ∧ W 3=r ∧ W 4 ≤ r) at side
  change h ≤ W (k+1) at keep
  change (∑ i ∈ Icc 1 k, W i)-p+h+h*(d-(e+1)) ≤ q*d at bill
  have exactWidth {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length) :
      (bfs D V u i).card=W i := by
    have inside : i-1 < ws.length := by omega
    have row := observed (i-1) inside
    rw [show i-1+1=i by omega] at row
    rw [bfs_pos (by omega),row]
    simp [W,width,slot,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside]
  have upper {i : ℕ} (i1 : 1 ≤ i) (il : i ≤ ws.length+1) :
      (bfs D V u i).card ≤ W i := by
    by_cases full : i ≤ ws.length
    · exact (exactWidth i1 full).le
    have eq : i=ws.length+1 := by omega
    subst i
    simpa [bfs_pos (Nat.succ_ne_zero _),W,width,slot,List.getD_eq_default] using bound
  have order : (puncture D V u k).card=∑ i ∈ Icc 1 k, W i := by
    rw [puncture_card]
    exact sum_congr rfl (fun i hi => exactWidth (mem_Icc.mp hi).1 ((mem_Icc.mp hi).2.trans (by omega)))
  rw [← order] at bill
  have topEq := exactWidth (i := k+1) (by omega) kl
  change W (k+1) ≤ q at top
  change W (k+2) < r at short
  have ch := ExtCapstoneDegree.capstone_degree d2 (dr.trans rq) window
  have fit : (bfs D V u (k+1)).card+d ≤ r+h := by dsimp [h]; omega
  have h1 : 1 ≤ h := le_max_left _ _
  have first := (exactWidth (i := 1) le_rfl (by omega)).trans one
  have pay : r ≤ (bfs D V u (k+2)).card+e := by
    by_cases big : r<W 2
    · obtain ⟨r11,k4,w2,w3,w4⟩ := side big
      have hp : p=min 4 (min (r-d) (q+1-k)) := ite_eq_left big
      exact second_shell_floor free hu deg r11 rq k4 kq (by omega) (by omega) (by omega)
        (by omega) h1 first ((exactWidth (by omega) (by omega)).trans w2)
        ((exactWidth (by omega) (by omega)).trans w3) ((exactWidth (by omega) (by omega)).le.trans w4)
        (topEq.le.trans top) (keep.trans topEq.ge) fit ch bill
    · have hp : p=min (r-d) (q-k) := ite_eq_right big
      exact ExtFirstShellDiscount.discounted_floor free hu deg rq k2 kq (by omega) (by omega)
        (by omega) h1 first ((exactWidth (by omega) (by omega)).le.trans (Nat.le_of_not_gt big))
        (topEq.le.trans top) (keep.trans topEq.ge) fit ch bill
  have boundNext := upper (i := k+2) (by omega) (by omega)
  dsimp [e] at pay
  omega

#print axioms second_shell_floor
#print axioms discountPat_sound
end LeanCH.BR.ExtDiscountPattern


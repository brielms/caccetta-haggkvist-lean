import checkpoints.laws_external_20261130.results.ext_p1_wide_step
import checkpoints.laws_external_20261130.results.ext_tail_mass

namespace LeanCH.BR.ExtP1BoundedMass
open Finset BRq2 BRq3 ExtTightDipAndWindow ExtUniformFar ClaudeLawS6

/-- The flat and wide steps supply their own preceding tail bounds by
induction. The total positive allowance is free. -/
theorem tail_floor_on_gp_source {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    ∀ P, 1 ≤ P → P < K → r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card := by
  classical
  let L := bfs D V u
  let Y := Yc D V L
  have time := H.kq
  intro P
  induction P using Nat.strong_induction_on with
  | h P ih =>
    intro p1 pk
    have cores (m : ℕ) (hm : 1 ≤ m) (mp : m < P) : r ≤ (Y m).card := by
      have tail := ih m mp hm (by omega)
      have count := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := m))
      change r+(Tl D V L m).card ≤ (L m).card at tail
      change r ≤ (L m \ Tl D V L m).card
      omega
    have localMass (a : ℕ) (aK : a ≤ K) : suffixExcess L r 0 a ≤ (X:ℤ) :=
      (H.suffix_le (m := 0) aK).trans mass
    by_cases wide : r < (L P).card
    · apply ExtP1WideWindow.wide_from_earlier_source (X := X) (C := C) hu degree H root p1
        (by omega) wide (fun m m1 mp => ih m mp m1 (by omega)) mass ?_ tri fit (by omega) slack long
      intro B b1 bp j j1 jb x xt
      have bound := ExtTailMass.priorTails_le (D := D) (V := V) (u := u) (r := r) (k := B) (X := X)
        (fun m m1 mb => cores m m1 (by omega)) (localMass B (by omega))
      have mem : x ∈ ExtTailEscape.priorTails D V u B := mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨j1,by omega⟩,xt⟩
      obtain ⟨a,a1,deep,y,ys,n,nt,xy⟩ := ExtTailEscape.earlier_escape H.free hu
        (by omega : B ≤ q) (bound.trans (by omega)) mem
      exact ⟨a,a1,deep,y,ys,n,nt.trans bound,xy⟩
    have zero : Tl D V L P=∅ := by
      by_cases one : P=1
      · subst P
        apply eq_empty_iff_forall_notMem.mpr
        intro x xt
        obtain ⟨_,y,ym,_,_,raw⟩ := mem_Tl.mp xt
        obtain ⟨j,j1,jl,_⟩ := ExtTailEscape.raw_head H.free hu le_rfl (by omega) ym raw
        omega
      exact ExtTailMass.flat_top_of_source_mass (X := X) (C := C) H.free hu degree
        (by omega) (by omega) (by change (L P).card ≤ r; omega) cores (localMass P pk.le)
        (by omega) tri fit (by omega)
    change r+(Tl D V L P).card ≤ (L P).card
    rw [zero,card_empty,Nat.add_zero]
    exact H.lo P p1 (by omega)

theorem tail_floor_on_gp {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    ∀ P, 1 ≤ P → P < K → r+(Tl D V (bfs D V u) P).card ≤ (bfs D V u P).card :=
  tail_floor_on_gp_source hu degree H root mass ((Nat.mul_le_mul_left 2 (Nat.le_add_right r X)).trans tri) fit slack long clock

/-- The previous layer has a nonempty acyclic closed core and therefore
contains a sink whose full row is in the next shell. -/
theorem gp_next_floor_source {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    r ≤ (bfs D V u K).card := by
  let L := bfs D V u
  let Y := Yc D V L (K-1)
  have hk := H.k2
  have r3 := H.r3
  have tf := tail_floor_on_gp_source hu degree H root mass tri fit slack long clock (K-1) (by omega) (by omega)
  have sum := card_sdiff_add_card_eq_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := K-1))
  change Y.card+(Tl D V L (K-1)).card=(L (K-1)).card at sum
  change r+(Tl D V L (K-1)).card ≤ (L (K-1)).card at tf
  have small := H.width_le (j := K-1) (by omega) le_rfl
  have yl : Y ⊆ L (K-1) := sdiff_subset
  have yv := yl.trans (bfs_sub hu (K-1))
  obtain ⟨s,sy,sink⟩ := BRq3.exists_sink (H.free.mono_set yv) (card_pos.mp (by omega : 0 < Y.card))
    ((card_le_card yl).trans (by change (bfs D V u (K-1)).card ≤ q; omega))
  apply (degree s (yv sy)).trans (card_le_card ?_)
  intro z zo
  have row := Yc_closed (D := D) (L := L) (ℓ := K-1) sy zo
  rw [show K-1+1=K by omega] at row
  exact (mem_union.mp row).resolve_left (fun zy => sink z zy (mem_outN.mp zo).2)

theorem gp_next_floor {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (H : GP D V (bfs D V u) q r K u) (root : (bfs D V u 1).card = r)
    (mass : suffixExcess (bfs D V u) r 0 K ≤ (X : ℤ))
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    r ≤ (bfs D V u K).card :=
  gp_next_floor_source hu degree H root mass ((Nat.mul_le_mul_left 2 (Nat.le_add_right r X)).trans tri) fit slack long clock

#print axioms tail_floor_on_gp
#print axioms gp_next_floor

/-- No position in a positive-mass prefix can repay its earlier rises
by dropping below degree. The proof tests the first possible short shell. -/
theorem no_dip_of_source_mass {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * r ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  classical
  let L := bfs D V u
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro i1 ik
    by_cases one : i=1
    · simp [one,root]
    by_contra! narrow
    have lows (j : ℕ) (j1 : 1 ≤ j) (ji : j ≤ i-1) : r ≤ (L j).card := ih j (by omega) j1 (by omega)
    have cost := (sum_le_sum_of_subset_of_nonneg (f := fun j => (bfs D V u j).card-r)
      (Icc_subset_Icc le_rfl (show i-1 ≤ K-1 by omega))
      (fun _ _ _ => Nat.zero_le _)).trans mass
    have exactMass : suffixExcess L r 0 i ≤ (X:ℤ) := by
      have convert : ((∑ j ∈ Icc 1 (i-1), ((L j).card-r):ℕ):ℤ) = suffixExcess L r 0 i := by
        rw [Nat.cast_sum]
        exact sum_congr rfl (fun j hj => Nat.cast_sub (lows j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2))
      rw [←convert]
      exact_mod_cast cost
    have H : GP D V L q r i u := by
      refine ⟨free,bfs_sub hu,r3,by omega,by omega,fun j _ => bfs_depth j,lows,?_,narrow.le,
        fun j _ _ v vm => degree v (bfs_sub hu j vm),fun j j1 ji => bfs_step free hu j j1 (by omega),bfs_disj⟩
      omega
    exact narrow.not_ge (gp_next_floor_source hu degree H root exactMass tri fit slack long (by omega))

theorem no_dip_of_mass {D : CH.Digraph} {V : Finset ℕ} {u q r K X C : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (r3 : 3 ≤ r) (root : (bfs D V u 1).card = r) (time : K + 1 ≤ q)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ X)
    (tri : 2 * (r + X) ≤ C * (C + 1)) (fit : C + X ≤ r)
    (slack : r + X + 1 ≤ q) (long : r + 2 * X ≤ q + 1) (clock : K - 2 + C+2*X ≤ q) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  no_dip_of_source_mass free hu degree r3 root time mass ((Nat.mul_le_mul_left 2 (Nat.le_add_right r X)).trans tri) fit slack long clock

/-- The entire two-unit budget reaches ceiling half-depth at slack at least
three, degree at least ten and cutoff at least thirteen. -/
theorem two_units_half_all {D : CH.Digraph} {V : Finset ℕ} {u q r K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 10 ≤ r) (slack : r + 3 ≤ q) (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ 2) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card := by
  let t := r/2
  let c := if r=11 then 5 else t-1
  have cTri : 2*r ≤ c*(c+1) := by
    by_cases small : r=11
    · rw [show c=5 by simp [c,small]]; omega
    by_cases ten : r=10
    · simp [c,t,ten]
    have t6 : 6 ≤ t := by dsimp [t]; omega
    have split : r ≤ 2*t+1 := by dsimp [t]; omega
    have step := Nat.mul_le_mul_left (t-1) (show 6 ≤ t by omega)
    have step' := Nat.mul_le_mul_right t (show 5 ≤ t-1 by omega)
    have eq : t-1+1=t := by omega
    simp only [c,ite_eq_right small,eq]
    by_cases six : t=6
    · rw [six]; omega
    omega
  apply no_dip_of_source_mass (C := c) free hu degree (by omega) root (by omega) mass cTri
    (by dsimp [c,t]; split <;> omega) (by omega) (by omega)
  dsimp [c,t]
  split <;> omega

theorem two_units_half {D : CH.Digraph} {V : Finset ℕ} {u q r K : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (degree : ∀ x ∈ V, r ≤ (outN D V x).card)
    (hr : 10 ≤ r) (_hq : 14 ≤ q) (slack : r + 3 ≤ q) (half : K ≤ q - q / 2) (root : (bfs D V u 1).card = r)
    (mass : (∑ i ∈ Icc 1 (K - 1), ((bfs D V u i).card - r)) ≤ 2) :
    ∀ i, 1 ≤ i → i ≤ K → r ≤ (bfs D V u i).card :=
  two_units_half_all free hu degree hr slack half root mass

#print axioms tail_floor_on_gp_source
#print axioms no_dip_of_source_mass
#print axioms two_units_half_all
#print axioms no_dip_of_mass
#print axioms two_units_half
end LeanCH.BR.ExtP1BoundedMass

import checkpoints.shen_extension.DipCost

/-!
# The delayed unit dip

True BFS layers, `q`-free, `r < q`: `L 0 … L (g-1)` flat (width `r`), `B = L g` of width `r + 1`,
`C_t = L (g+t)` of width `r` for `1 ≤ t ≤ b`, then `|L (g+b+1)| ≤ r - 1`. Impossible
(`delayed_dip_false`) when `r + b + 2 ≤ q`, `g + b + 3 ≤ q`; `b = 0` is `DipCost.unit_dip_false`.

* `growth_ex`: funnel growth in a layer of arbitrary width `≤ q`; the width above `r` is lost.
* `funnel_false` (generic): layers `X j … X n` with heads in `X m ∪ X (m+1)`, every sink of `X m`
  reaching `x` within `n - m + c` steps, `x → y ∈ X j`, `|X m| ≤ r + ex m`. Impossible when
  `r + c + Σ_{m=j}^{n} ex m ≤ q` and `q - (n - j) - c ≥ max 2 (ex m + 1)`.
* `wide_reach`: in the unit-wide layer `B`, every `A`-sink reaches every row of `C_1` within `3`
  steps and every row of `B` reaches every row of `C_1` within `r + 2` steps.
* `delayed_dip_false`: by induction on `t`, rows of `C_t` keep their heads in `C_t ∪ C_{t+1}`
  (returns into `C_{t'}`: funnel with `c = 1`; into `B`: closed walk `≤ r + t + 2`; into the flat
  layers: funnel ending at `A` with `c = t + 2`). A sink of `C_b` then heads `r` rows of the dip.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.DelayedDip
open Finset BRq2 BRq3 BR45 BRsGen SinkReturnAncestors SinkDepthReturn FlatPersist DipCost

theorem walk_zero {D : CH.Digraph} {W : Finset ℕ} {a b : ℕ} (w : Walk D W a b 0) : a = b := by
  cases w; rfl

/-- The last arc of a walk of positive length inside `W` starts in `W` (or at the start). -/
theorem walk_last {D : CH.Digraph} {W : Finset ℕ} {a b m : ℕ} (am : a ∈ W) (w : Walk D W a b m)
    (pos : 0 < m) : ∃ p ∈ W, D p b = true := by
  obtain ⟨p, wp, -, arc⟩ := (show Walk D W a b (m - 1 + 1) by rwa [Nat.sub_add_cancel pos]).unsnoc
  rcases wp.end_mem_or with e | e
  · exact ⟨p, e ▸ am, arc⟩
  · exact ⟨p, e, arc⟩

/-- **Growth, any width.** As `FlatPersist.growth` with `|X| = r` replaced by `|X| ≤ q`; the
conclusion is `|G| + (a-1) + r ≤ |G'| + |X|`. -/
theorem growth_ex {V X Y G G' : Finset ℕ} {q r a : ℕ} {D : CH.Digraph}
    (free : QFree D V q) (xv : X ⊆ V) (small : X.card ≤ q) (ha : 1 ≤ a)
    (gx : G ⊆ X) (ne : G.Nonempty) (deep : ∀ z ∈ G, Deep D X a z)
    (quota : ∀ z ∈ G, r ≤ (outN D V z).card)
    (keep : ∀ z ∈ G, outN D V z ⊆ X ∪ Y)
    (next : ∀ z ∈ G, ∀ w ∈ Y, D z w = true → w ∈ G') : G.card + (a - 1) + r ≤ G'.card + X.card := by
  classical
  have fx : QFree D X q := free.mono_set xv
  have gq : G.card ≤ q := (card_le_card gx).trans small
  obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (gx.trans xv)) ne gq
  let K := X.filter (Deep D X (a - 1))
  have gk : G ⊆ K := fun z zm => mem_filter.mpr ⟨gx zm, (deep z zm).mono (by omega)⟩
  have cover : outN D V s ⊆ (K \ G) ∪ G' := by
    intro w wm
    have arc := (mem_outN.mp wm).2
    rcases mem_union.mp (keep s sm wm) with wx | wy
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨wx, ?_⟩, fun wg => stop w wg arc⟩)
      exact head_deep (t := a - 1) ((deep s sm).mono (by omega)) wx arc
    · exact mem_union_right _ (next s sm w wy arc)
  have c1 := (quota s sm).trans ((card_le_card cover).trans (card_union_le _ _))
  have c2 := card_sdiff_add_card_eq_card gk
  have bound := deep_card_of (G := K) (t := a - 1) fx small (filter_subset _ _)
    (fun z zm => (mem_filter.mp zm).2) ⟨s, gk sm⟩
  omega

/-- **Funnel (generic).** Layers `X j … X n` with `|X m| ≤ min q (r + ex m)`; for `m < n` rows of
`X m` have `≥ r` heads, all in `X m ∪ X (m+1)`; every sink of `X m` reaches `x` within `n - m + c`
steps; `x → y ∈ X j`. Impossible when `a = q - (n-j) - c` satisfies `a ≥ 2`, `a ≥ ex m + 1`
(`m < n`) and `r + c + Σ_{m=j}^{n} ex m ≤ q`. -/
theorem funnel_false {D : CH.Digraph} {V : Finset ℕ} {q r c j n x y : ℕ} (X : ℕ → Finset ℕ)
    (ex : ℕ → ℕ) (free : QFree D V q) (jn : j ≤ n) (sub : ∀ m, X m ⊆ V)
    (small : ∀ m, j ≤ m → m ≤ n → (X m).card ≤ q)
    (width : ∀ m, j ≤ m → m ≤ n → (X m).card ≤ r + ex m)
    (quota : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, r ≤ (outN D V v).card)
    (keep : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, outN D V v ⊆ X m ∪ X (m + 1))
    (reach : ∀ m, j ≤ m → m ≤ n → ∀ σ ∈ X m, Sink D (X m) σ →
      ∃ k, k ≤ n - m + c ∧ Walk D V σ x k)
    (arc : D x y = true) (ym : y ∈ X j)
    (deepEnough : 2 + (n - j) + c ≤ q)
    (exEnough : ∀ m, j ≤ m → m < n → ex m + 1 + (n - j) + c ≤ q)
    (budget : r + c + ∑ m ∈ Ico j (n + 1), ex m ≤ q) : False := by
  classical
  set a := q - (n - j) - c with ha
  let G : ℕ → Finset ℕ := fun m => (X m).filter (fun z => Walk D V y z (m - j))
  have gdeep : ∀ m, j ≤ m → m ≤ n → ∀ z ∈ G m, Deep D (X m) a z := by
    intro m jm mn z zm σ σm stop k' w
    by_contra! short
    obtain ⟨k, kle, w2⟩ := reach m jm mn σ σm stop
    have zw := (mem_filter.mp zm).2
    have loop := ((zw.append (w.mono (sub m))).append w2).snoc (sub j ym) arc
    exact free y (m - j + k' + k + 1) (by omega) (by omega) loop
  have grow : ∀ m, j ≤ m → m < n → (G m).Nonempty →
      (G m).card + (a - 1) ≤ (G (m+1)).card + ex m := by
    intro m jm mn ne
    have g : (G m).card + (a - 1) + r ≤ (G (m+1)).card + (X m).card :=
      growth_ex (r := r) (a := a) (Y := X (m+1)) (G' := G (m+1)) free (sub m)
      (small m jm mn.le) (by omega) (filter_subset _ _) ne
      (gdeep m jm mn.le) (fun z zm => quota m jm mn z (mem_filter.mp zm).1)
      (fun z zm => keep m jm mn z (mem_filter.mp zm).1)
      (fun z zm w wm arc' => mem_filter.mpr ⟨wm, by
        have p := ((mem_filter.mp zm).2).snoc (sub _ wm) arc'
        rwa [show m - j + 1 = m + 1 - j by omega] at p⟩)
    have := width m jm mn.le
    omega
  have count : ∀ d, j + d ≤ n →
      d + 1 ≤ (G (j+d)).card + ∑ m ∈ Ico j (j+d), ex m ∧ (G (j+d)).Nonempty := by
    intro d
    induction d with
    | zero =>
      intro _
      have hy : y ∈ G j := mem_filter.mpr ⟨ym, by simpa using (Walk.refl y : Walk D V y y 0)⟩
      simp only [Nat.add_zero, Ico_self, sum_empty]
      exact ⟨by have := card_pos.mpr ⟨y, hy⟩; omega, ⟨y, hy⟩⟩
    | succ d ihd =>
      intro lt
      obtain ⟨prev, ne⟩ := ihd (by omega)
      have g := grow (j+d) (by omega) (by omega) ne
      have pos := card_pos.mpr ne
      have ex1 := exEnough (j+d) (by omega) (by omega)
      rw [show j + (d+1) = j + d + 1 by omega, sum_Ico_succ_top (by omega : j ≤ j + d)]
      refine ⟨by omega, card_pos.mp (by omega)⟩
  obtain ⟨last, ne⟩ := count (n - j) (by omega)
  rw [show j + (n - j) = n by omega] at last ne
  have bound := deep_card_of (G := G n) (t := a) (free.mono_set (sub n)) (small n jn le_rfl)
    (filter_subset _ _) (gdeep n jn le_rfl) ne
  have w := width n jn le_rfl
  rw [sum_Ico_succ_top jn] at budget
  omega

/-- **Reach through a unit-wide layer.** Flat `L 0 … L (g-1)` (`1 ≤ g`), `|L g| = r + 1`,
`|L (g+1)| = r`, `r + 2 ≤ q`, `g + 2 ≤ q`. Every sink of `A = L (g-1)` reaches every row of
`L (g+1)` within `3` steps, and every row of `B = L g` within `r + 2` steps. -/
theorem wide_reach {D V q r g} (L : ℕ → Finset ℕ) (free : QFree D V q)
    (hr : 0 < r) (hq : r + 2 ≤ q) (time : g + 2 ≤ q) (g1 : 1 ≤ g)
    (sub : ∀ (i : ℕ), L i ⊆ V) (size : ∀ (i : ℕ), i < g → (L i).card = r)
    (wide : (L g).card = r + 1) (flat1 : (L (g + 1)).card = r)
    (quota : ∀ (i : ℕ), i ≤ g → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ (i : ℕ), i ≤ g → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ (j : ℕ), j ≤ i + 1 ∧ x ∈ L j)
    (par : 1 ≤ g → ∀ x ∈ L g, ∃ p ∈ L (g - 1), D p x = true) :
    (∀ σ ∈ L (g-1), Sink D (L (g-1)) σ → ∀ w ∈ L (g+1), ∃ k, k ≤ 3 ∧ Walk D V σ w k) ∧
    (∀ z ∈ L g, ∀ w ∈ L (g+1), ∃ k, k ≤ r + 2 ∧ Walk D V z w k) := by
  classical
  have far := far_return_free L free hr hq time sub size quota step par
  have keepA := flat_keep (h := g) L free hr (by omega) (by omega) sub size
    (fun i hi => quota i hi.le) (fun i hi => step i hi.le) (g-1) (by omega)
  rw [Nat.sub_add_cancel g1] at keepA
  set A := L (g-1) with hA
  set B := L g with hB
  set C := L (g+1) with hC
  have cardA : A.card = r := size _ (by omega)
  have qA : ∀ v ∈ A, r ≤ (outN D V v).card := quota _ (by omega)
  have qB : ∀ v ∈ B, r ≤ (outN D V v).card := quota _ le_rfl
  have aV : A ⊆ V := sub _
  have bV : B ⊆ V := sub _
  have cV : C ⊆ V := sub _
  have sinkB : ∀ σ ∈ A, Sink D A σ → outN D V σ ⊆ B := fun σ sm stop w wm =>
    (mem_union.mp (keepA σ sm wm)).resolve_left (fun wa => stop w wa (mem_outN.mp wm).2)
  have miss : ∀ σ ∈ A, Sink D A σ → ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
      D σ z ≠ true → D σ z' ≠ true → False := by
    intro σ sm stop z zb z' zb' ne h1 h2
    have sub2 : outN D V σ ⊆ (B.erase z).erase z' := by
      intro w wm
      have wb := sinkB σ sm stop wm
      have arc := (mem_outN.mp wm).2
      refine mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), wb⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, zb'⟩), card_erase_of_mem zb, wide] at c1
    have := qA σ sm
    omega
  have toSink : ∀ y ∈ A, ∃ σ ∈ A, Sink D A σ ∧ ∃ k, k < r ∧ Walk D A y σ k := by
    intro y ym
    by_contra! none
    have deep : Deep D A r y := fun σ sm stop k w => by
      by_contra! lt
      exact none σ sm stop k lt w
    have := deep_card_of (G := {y}) (t := r) (free.mono_set aV) (by omega)
      (singleton_subset_iff.mpr ym) (fun z zm => by rw [mem_singleton.mp zm]; exact deep)
      (singleton_nonempty y)
    simp at this
    omega
  have key : ∀ z ∈ B, ∀ y ∈ A, D z y = true →
      ∃ σ ∈ A, Sink D A σ ∧ D σ z ≠ true ∧ (∀ z' ∈ B, D z' z ≠ true) ∧
        ∃ k, k < r ∧ Walk D A y σ k := by
    intro z zb y ya zy
    obtain ⟨σ, sm, stop, k, kr, w⟩ := toSink y ya
    have notz : D σ z ≠ true := by
      intro sz
      have loop := ((w.mono aV).snoc (bV zb) sz).snoc (aV ya) zy
      exact free y (k+1+1) (by omega) (by omega) loop
    refine ⟨σ, sm, stop, notz, fun z' zb' arc => ?_, k, kr, w⟩
    by_cases e : z' = z
    · subst e
      exact loopfree free (by omega) (bV zb) arc
    have sz' : D σ z' = true := by
      by_contra h
      exact miss σ sm stop z zb z' zb' (Ne.symm e) notz h
    have loop := (((w.mono aV).snoc (bV zb') sz').snoc (bV zb) arc).snoc (aV ya) zy
    exact free y (k+1+1+1) (by omega) (by omega) loop
  -- good sinks: sinks of `B` with no head in `A`; they head all of `C`
  have goodC : ∀ β ∈ B, Sink D B β → (∀ y ∈ A, D β y ≠ true) → C ⊆ outN D V β := by
    intro β βb stop noA
    have s2 : outN D V β ⊆ C := fun w wm => by
      have arc := (mem_outN.mp wm).2
      rcases far β βb w wm with h | h | h
      · exact absurd arc (noA w h)
      · exact absurd arc (stop w h)
      · exact h
    exact (eq_of_subset_of_card_le s2 (by rw [flat1]; exact qB β βb)).symm.subset
  have toGood : ∀ b ∈ B, (∀ y ∈ A, D b y ≠ true) →
      ∃ β ∈ B, Sink D B β ∧ (∀ y ∈ A, D β y ≠ true) ∧ ∃ m, m ≤ r ∧ Walk D B b β m := by
    intro b bb noA
    obtain ⟨β, βb, stop, m, ml, w⟩ := reach_sink_of_card (free.mono_set bV) (by rw [wide]; omega) bb
    refine ⟨β, βb, stop, ?_, m, by rw [wide] at ml; omega, w⟩
    rcases Nat.eq_zero_or_pos m with m0 | mpos
    · subst m0
      rw [← walk_zero w]
      exact noA
    · obtain ⟨p, pb, arc⟩ := walk_last bb w mpos
      intro y ya βy
      obtain ⟨σ, -, -, -, none, -⟩ := key β βb y ya βy
      exact none p pb arc
  have goodEx : ∃ β ∈ B, Sink D B β ∧ ∀ y ∈ A, D β y ≠ true := by
    by_cases h : ∃ b ∈ B, ∀ y ∈ A, D b y ≠ true
    · obtain ⟨b, bb, noA⟩ := h
      obtain ⟨β, βb, stop, noA', -⟩ := toGood b bb noA
      exact ⟨β, βb, stop, noA'⟩
    · push Not at h
      exfalso
      have pick : ∀ z ∈ B, ∃ σ ∈ A, Sink D A σ ∧ D σ z ≠ true := fun z zb => by
        obtain ⟨y, ya, zy⟩ := h z zb
        obtain ⟨σ, sm, stop, notz, -⟩ := key z zb y ya zy
        exact ⟨σ, sm, stop, notz⟩
      let f : ℕ → ℕ := fun z => if h : z ∈ B then (pick z h).choose else 0
      have fspec : ∀ z ∈ B, f z ∈ A ∧ Sink D A (f z) ∧ D (f z) z ≠ true := by
        intro z zb
        simp only [f, zb, dite_true]
        exact (pick z zb).choose_spec
      obtain ⟨z, zb, z', zb', ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
        (s := B) (t := A) (f := f) (by rw [cardA, wide]; omega) (fun z zb => (fspec z zb).1)
      obtain ⟨fa, fs, fz⟩ := fspec z zb
      obtain ⟨-, -, fz'⟩ := fspec z' zb'
      rw [← eq] at fz'
      exact miss (f z) fa fs z zb z' zb' ne fz fz'
  refine ⟨fun σ sm stop w wc => ?_, fun z zb w wc => ?_⟩
  · obtain ⟨β0, β0b, β0s, β0A⟩ := goodEx
    by_cases hit : ∃ β ∈ B, Sink D B β ∧ (∀ y ∈ A, D β y ≠ true) ∧ D σ β = true
    · obtain ⟨β, βb, βs, βA, sβ⟩ := hit
      have βw := goodC β βb βs βA wc
      exact ⟨1 + 1, by omega, (Walk.step (bV βb) sβ (.refl β)).snoc (cV wc) (mem_outN.mp βw).2⟩
    push Not at hit
    have σβ0 := hit β0 β0b β0s β0A
    by_cases inb : ∃ b ∈ B, D b β0 = true
    · obtain ⟨b, bb, arc⟩ := inb
      have ne : b ≠ β0 := fun e => loopfree free (by omega) (bV bb) (by rw [e] at arc ⊢; exact arc)
      have σb : D σ b = true := by
        by_contra h'
        exact miss σ sm stop b bb β0 β0b ne h' σβ0
      have βw := goodC β0 β0b β0s β0A wc
      exact ⟨1 + 1 + 1, le_rfl,
        ((Walk.step (bV bb) σb (.refl b)).snoc (bV β0b) arc).snoc (cV wc) (mem_outN.mp βw).2⟩
    push Not at inb
    exfalso
    have inZ : ∀ z ∈ B, z ≠ β0 → ∃ y ∈ A, D z y = true := by
      intro z zb ne
      by_contra! noA
      obtain ⟨β, βb, βs, βA, m, -, w⟩ := toGood z zb noA
      have σβ := hit β βb βs βA
      by_cases e : β = β0
      · rw [e] at w
        rcases Nat.eq_zero_or_pos m with m0 | mpos
        · subst m0
          exact ne (walk_zero w)
        · obtain ⟨p, pb, arc⟩ := walk_last zb w mpos
          exact inb p pb arc
      · exact miss σ sm stop β βb β0 β0b e σβ σβ0
    have pick : ∀ z ∈ B.erase β0, ∃ σ' ∈ A.erase σ, Sink D A σ' ∧ D σ' z ≠ true := by
      intro z zm
      obtain ⟨ne, zb⟩ := mem_erase.mp zm
      obtain ⟨y, ya, zy⟩ := inZ z zb ne
      obtain ⟨σ', sm', stop', notz, -⟩ := key z zb y ya zy
      refine ⟨σ', mem_erase.mpr ⟨fun e => ?_, sm'⟩, stop', notz⟩
      rw [e] at notz
      exact miss σ sm stop z zb β0 β0b ne notz σβ0
    let f : ℕ → ℕ := fun z => if h : z ∈ B.erase β0 then (pick z h).choose else 0
    have fspec : ∀ z ∈ B.erase β0, f z ∈ A.erase σ ∧ Sink D A (f z) ∧ D (f z) z ≠ true := by
      intro z zm
      simp only [f, zm, dite_true]
      exact (pick z zm).choose_spec
    have cB : (B.erase β0).card = r := by rw [card_erase_of_mem β0b, wide]; omega
    have cA : (A.erase σ).card = r - 1 := by rw [card_erase_of_mem sm, cardA]
    obtain ⟨z, zm, z', zm', ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := B.erase β0) (t := A.erase σ) (f := f) (by omega) (fun z zm => (fspec z zm).1)
    obtain ⟨fa, fs, fz⟩ := fspec z zm
    obtain ⟨-, -, fz'⟩ := fspec z' zm'
    rw [← eq] at fz'
    exact miss (f z) (mem_erase.mp fa).2 fs z (mem_erase.mp zm).2 z' (mem_erase.mp zm').2 ne fz fz'
  · by_cases hz : ∃ y ∈ A, D z y = true
    · obtain ⟨y, ya, zy⟩ := hz
      obtain ⟨σ, sm, stop, notz, -, k, kr, wk⟩ := key z zb y ya zy
      obtain ⟨β0, β0b, β0s, β0A⟩ := goodEx
      have ne : z ≠ β0 := fun e => β0A y ya (e ▸ zy)
      have σβ : D σ β0 = true := by
        by_contra h'
        exact miss σ sm stop z zb β0 β0b ne notz h'
      have βw := goodC β0 β0b β0s β0A wc
      exact ⟨k + 1 + 1 + 1, by omega,
        ((Walk.step (aV ya) zy (wk.mono aV)).snoc (bV β0b) σβ).snoc (cV wc) (mem_outN.mp βw).2⟩
    · push Not at hz
      obtain ⟨β, βb, βs, βA, m, ml, w⟩ := toGood z zb hz
      have βw := goodC β βb βs βA wc
      exact ⟨m + 1, by omega, (w.mono bV).snoc (cV wc) (mem_outN.mp βw).2⟩

/-- `funnel_false` with flat layers (`ex = 0`). -/
theorem funnel_flat {D : CH.Digraph} {V : Finset ℕ} {q r c j n x y : ℕ} (X : ℕ → Finset ℕ)
    (free : QFree D V q) (jn : j ≤ n) (sub : ∀ m, X m ⊆ V)
    (small : ∀ m, j ≤ m → m ≤ n → (X m).card ≤ q)
    (width : ∀ m, j ≤ m → m ≤ n → (X m).card ≤ r)
    (quota : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, r ≤ (outN D V v).card)
    (keep : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, outN D V v ⊆ X m ∪ X (m + 1))
    (reach : ∀ m, j ≤ m → m ≤ n → ∀ σ ∈ X m, Sink D (X m) σ →
      ∃ k, k ≤ n - m + c ∧ Walk D V σ x k)
    (arc : D x y = true) (ym : y ∈ X j)
    (deepEnough : 2 + (n - j) + c ≤ q) (budget : r + c ≤ q) : False :=
  funnel_false X (fun _ => 0) free jn sub small (fun m h1 h2 => by simpa using width m h1 h2)
    quota keep reach arc ym deepEnough (fun m _ _ => by simp; omega) (by simpa using budget)

/-- **The delayed unit dip.** True BFS layers (`par`, `step`), `q`-free: `L 0 … L (g-1)` of width
`r` (`1 ≤ g`), `|L g| = r + 1`, `|L (g+t)| = r` for `1 ≤ t ≤ b` (`1 ≤ b`), `|L (g+b+1)| ≤ r - 1`.
Impossible when `r + b + 2 ≤ q` and `g + b + 3 ≤ q`. -/
theorem delayed_dip_false {D V q r g b} (L : ℕ → Finset ℕ) (free : QFree D V q)
    (hr : 0 < r) (hq : r + b + 2 ≤ q) (time : g + b + 3 ≤ q) (g1 : 1 ≤ g) (b1 : 1 ≤ b)
    (sub : ∀ (i : ℕ), L i ⊆ V) (size : ∀ (i : ℕ), i < g → (L i).card = r)
    (wide : (L g).card = r + 1) (flat : ∀ t, 1 ≤ t → t ≤ b → (L (g + t)).card = r)
    (dip : (L (g + b + 1)).card + 1 ≤ r)
    (quota : ∀ (i : ℕ), i ≤ g + b → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ (i : ℕ), i ≤ g + b → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ (j : ℕ), j ≤ i + 1 ∧ x ∈ L j)
    (par : ∀ x ∈ L g, ∃ p ∈ L (g - 1), D p x = true) : False := by
  classical
  obtain ⟨reachA, reachB⟩ := wide_reach L free hr (by omega) (by omega) g1 sub size wide
    (flat 1 le_rfl b1) (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) (fun _ => par)
  have hq' : r < q := by omega
  have keepF := flat_keep (h := g) L free hr hq' (by omega) sub size
    (fun i hi => quota i (by omega)) (fun i hi => step i (by omega))
  have sinksF : ∀ i, i + 1 < g → ∀ s ∈ L i, Sink D (L i) s → L (i+1) ⊆ outN D V s :=
    fun i hi s sm stop => flat_sinks (h := g) L free hr hq' (by omega) sub size
      (fun i hi => quota i (by omega)) (fun i hi => step i (by omega)) hi s sm stop
  have cardC : ∀ i, g + 1 ≤ i → i ≤ g + b → (L i).card = r := fun i i1 i2 => by
    obtain ⟨d, rfl⟩ : ∃ d, i = g + d := ⟨i - g, by omega⟩
    exact flat d (by omega) (by omega)
  have keepC : ∀ t, 1 ≤ t → t ≤ b → ∀ v ∈ L (g+t), outN D V v ⊆ L (g+t) ∪ L (g+t+1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
    intro t1 tb x xm y ym
    have arc := (mem_outN.mp ym).2
    have sinkC : ∀ i, g + 1 ≤ i → i < g + t → ∀ s ∈ L i, Sink D (L i) s →
        L (i+1) ⊆ outN D V s := by
      intro i i1 i2 s sm stop
      obtain ⟨d, rfl⟩ : ∃ d, i = g + d := ⟨i - g, by omega⟩
      have s2 : outN D V s ⊆ L (g+d+1) := fun w wm =>
        (mem_union.mp (ih d (by omega) (by omega) (by omega) s sm wm)).resolve_left
          (fun h => stop w h (mem_outN.mp wm).2)
      exact (eq_of_subset_of_card_le s2 (by
        rw [cardC (g+d+1) (by omega) (by omega)]; exact quota _ (by omega) s sm)).symm.subset
    have toX : ∀ v K, (∀ w ∈ L (g+1), ∃ k, k ≤ K ∧ Walk D V v w k) →
        ∃ k, k ≤ K + (t - 1) ∧ Walk D V v x k := by
      intro v K hv
      rcases Nat.lt_or_ge 1 t with lt | ge
      · obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub (g+1)))
          (card_pos.mp (by rw [cardC (g+1) le_rfl (by omega)]; exact hr))
          (by rw [cardC (g+1) le_rfl (by omega)]; omega)
        obtain ⟨k, kK, w⟩ := hv s sm
        have tail := EqualLayerTransit.from_sink L free sub (a := g+1) (g+t)
          (fun i i1 i2 => by rw [cardC i (by omega) (by omega)]; omega)
          (fun i i1 i2 => card_pos.mp (by rw [cardC i (by omega) (by omega)]; exact hr))
          (fun i i1 i2 => sinkC i i1 i2) (by omega) sm stop xm
        exact ⟨k + (g + t - (g+1)), by omega, w.append tail⟩
      · obtain rfl : t = 1 := by omega
        obtain ⟨k, kK, w⟩ := hv x xm
        exact ⟨k, by omega, w⟩
    have fromC : ∀ m, g + 1 ≤ m → m < g + t → ∀ σ ∈ L m, Sink D (L m) σ →
        Walk D V σ x (g + t - m) :=
      fun m m1 m2 σ σm stop => EqualLayerTransit.from_sink L free sub (a := m) (g+t)
          (fun i i1 i2 => by rw [cardC i (by omega) (by omega)]; omega)
          (fun i i1 i2 => card_pos.mp (by rw [cardC i (by omega) (by omega)]; exact hr))
          (fun i i1 i2 => sinkC i (by omega) i2) m2 σm stop xm
    obtain ⟨j, jle, yj⟩ := step (g+t) (by omega) x xm y ym
    rcases (by omega : j = g + t + 1 ∨ j = g + t ∨ (g + 1 ≤ j ∧ j < g + t) ∨ j = g ∨ j < g)
      with e | e | ⟨j1, j2⟩ | e | e
    · rw [show g + t + 1 = j from e.symm]; exact mem_union_right _ yj
    · rw [show g + t = j from e.symm]; exact mem_union_left _ yj
    · exfalso
      exact funnel_flat (j := j) (n := g + t - 1) (c := 1) (r := r) L free (by omega) sub
        (fun m m1 m2 => by rw [cardC m (by omega) (by omega)]; omega)
        (fun m m1 m2 => (cardC m (by omega) (by omega)).le)
        (fun m m1 m2 => quota m (by omega))
        (fun m m1 m2 v vm => by
          obtain ⟨d, rfl⟩ : ∃ d, m = g + d := ⟨m - g, by omega⟩
          exact ih d (by omega) (by omega) (by omega) v vm)
        (fun m m1 m2 σ σm stop => ⟨g + t - m, by omega, fromC m (by omega) (by omega) σ σm stop⟩)
        arc yj (by omega) (by omega)
    · exfalso
      rw [e] at yj
      obtain ⟨k, kK, w⟩ := toX y (r+2) (reachB y yj)
      exact free x (k + 1) (by omega) (by omega) (Walk.step (sub g yj) arc w)
    · exfalso
      obtain ⟨σA, σAm, σAs⟩ := exists_sink (free.mono_set (sub (g-1)))
        (card_pos.mp (by rw [size _ (by omega)]; exact hr)) (by rw [size _ (by omega)]; omega)
      exact funnel_flat (j := j) (n := g - 1) (c := t + 2) (r := r) L free (by omega) sub
        (fun m m1 m2 => by rw [size m (by omega)]; omega)
        (fun m m1 m2 => (size m (by omega)).le)
        (fun m m1 m2 => quota m (by omega))
        (fun m m1 m2 => keepF m (by omega))
        (fun m m1 m2 σ σm stop => by
          rcases Nat.lt_or_ge m (g-1) with lt | ge
          · have w1 := EqualLayerTransit.from_sink L free sub (a := m) (g-1)
              (fun i i1 i2 => by rw [size i (by omega)]; omega)
              (fun i i1 i2 => card_pos.mp (by rw [size i (by omega)]; exact hr))
              (fun i i1 i2 => sinksF i (by omega)) lt σm stop σAm
            obtain ⟨k, kK, w2⟩ := toX σA 3 (reachA σA σAm σAs)
            exact ⟨g - 1 - m + k, by omega, w1.append w2⟩
          · obtain rfl : m = g - 1 := by omega
            obtain ⟨k, kK, w2⟩ := toX σ 3 (reachA σ σm stop)
            exact ⟨k, by omega, w2⟩)
        arc yj (by omega) (by omega)
  obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub (g+b)))
    (card_pos.mp (by rw [cardC (g+b) (by omega) le_rfl]; exact hr))
    (by rw [cardC (g+b) (by omega) le_rfl]; omega)
  have bound : outN D V s ⊆ L (g+b+1) := fun w wm =>
    (mem_union.mp (keepC b b1 le_rfl s sm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
  have := (quota (g+b) le_rfl s sm).trans (card_le_card bound)
  omega

/-! ### Funnels through the wide layer -/

/-- **Growth with a leak.** Heads of `G` lie in `X ∪ Y ∪ Z`; the leak `Z` is lost. -/
theorem growth_leak {V X Y Z G G' : Finset ℕ} {q r a : ℕ} {D : CH.Digraph}
    (free : QFree D V q) (xv : X ⊆ V) (small : X.card ≤ q) (ha : 1 ≤ a)
    (gx : G ⊆ X) (ne : G.Nonempty) (deep : ∀ z ∈ G, Deep D X a z)
    (quota : ∀ z ∈ G, r ≤ (outN D V z).card)
    (keep : ∀ z ∈ G, outN D V z ⊆ X ∪ Y ∪ Z)
    (next : ∀ z ∈ G, ∀ w ∈ Y, D z w = true → w ∈ G') :
    G.card + (a - 1) + r ≤ G'.card + X.card + Z.card := by
  classical
  have fx : QFree D X q := free.mono_set xv
  have gq : G.card ≤ q := (card_le_card gx).trans small
  obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (gx.trans xv)) ne gq
  let K := X.filter (Deep D X (a - 1))
  have gk : G ⊆ K := fun z zm => mem_filter.mpr ⟨gx zm, (deep z zm).mono (by omega)⟩
  have cover : outN D V s ⊆ (K \ G) ∪ G' ∪ Z := by
    intro w wm
    have arc := (mem_outN.mp wm).2
    rcases mem_union.mp (keep s sm wm) with wxy | wz
    · rcases mem_union.mp wxy with wx | wy
      · refine mem_union_left _ (mem_union_left _
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨wx, ?_⟩, fun wg => stop w wg arc⟩))
        exact head_deep (t := a - 1) ((deep s sm).mono (by omega)) wx arc
      · exact mem_union_left _ (mem_union_right _ (next s sm w wy arc))
    · exact mem_union_right _ wz
  have c0 := card_le_card cover
  have u1 := card_union_le ((K \ G) ∪ G') Z
  have u2 := card_union_le (K \ G) G'
  have c2 := card_sdiff_add_card_eq_card gk
  have bound := deep_card_of (G := K) (t := a - 1) fx small (filter_subset _ _)
    (fun z zm => (mem_filter.mp zm).2) ⟨s, gk sm⟩
  have := quota s sm
  omega

/-- **Funnel with leaks (generic).** Levels `X j … X n`; rows of `X m` (`m < n`) have `≥ r` heads in
`X m ∪ X (m+1) ∪ Z m`; every sink of `X m` reaches the target `y ∈ X j` by a walk of length
`1 … n - m + c`. Widths: `|X j| ≤ r + ex j` and `|X (m+1)| + |Z m| ≤ r + ex (m+1)` (a leak is paid
back by a narrower next level). With `a = q + 1 - (n-j) - c ≥ 2`, the leak condition (the leak cannot
swallow a funnel) and `r + c + Σ_{m=j}^{n} ex m ≤ q + 1`: impossible. -/
theorem funnel_leak {D : CH.Digraph} {V : Finset ℕ} {q r c j n y : ℕ} (X Z : ℕ → Finset ℕ)
    (ex : ℕ → ℕ) (free : QFree D V q) (jn : j ≤ n) (sub : ∀ m, X m ⊆ V)
    (small : ∀ m, j ≤ m → m ≤ n → (X m).card ≤ q)
    (widthJ : (X j).card ≤ r + ex j)
    (widthUp : ∀ m, j ≤ m → m < n → (X (m + 1)).card + (Z m).card ≤ r + ex (m + 1))
    (quota : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, r ≤ (outN D V v).card)
    (keep : ∀ m, j ≤ m → m < n → ∀ v ∈ X m, outN D V v ⊆ X m ∪ X (m + 1) ∪ Z m)
    (reach : ∀ m, j ≤ m → m ≤ n → ∀ σ ∈ X m, Sink D (X m) σ →
      ∃ k, 1 ≤ k ∧ k ≤ n - m + c ∧ Walk D V σ y k)
    (ym : y ∈ X j) (deepEnough : 1 + (n - j) + c ≤ q)
    (leak : ∀ m, j ≤ m → m < n → ∀ G ⊆ X m, G.Nonempty →
      (∀ z ∈ G, Deep D (X m) (q + 1 - (n - j) - c) z) →
      (X m).card + (Z m).card < G.card + (q - (n - j) - c) + r)
    (budget : r + c + ∑ m ∈ Ico j (n + 1), ex m ≤ q + 1) : False := by
  classical
  set a := q + 1 - (n - j) - c with ha
  let G : ℕ → Finset ℕ := fun m => (X m).filter (fun z => Walk D V y z (m - j))
  have gdeep : ∀ m, j ≤ m → m ≤ n → ∀ z ∈ G m, Deep D (X m) a z := by
    intro m jm mn z zm σ σm stop k' w
    by_contra! short
    obtain ⟨k, k1, kle, w2⟩ := reach m jm mn σ σm stop
    have zw := (mem_filter.mp zm).2
    have loop := (zw.append (w.mono (sub m))).append w2
    exact free y (m - j + k' + k) (by omega) (by omega) loop
  have grow : ∀ m, j ≤ m → m < n → (G m).Nonempty →
      (G m).card + (a - 1) + r ≤ (G (m+1)).card + (X m).card + (Z m).card := fun m jm mn ne =>
    growth_leak (Y := X (m+1)) free (sub m) (small m jm mn.le) (by omega) (filter_subset _ _) ne
      (gdeep m jm mn.le) (fun z zm => quota m jm mn z (mem_filter.mp zm).1)
      (fun z zm => keep m jm mn z (mem_filter.mp zm).1)
      (fun z zm w wm arc' => mem_filter.mpr ⟨wm, by
        have p := ((mem_filter.mp zm).2).snoc (sub _ wm) arc'
        rwa [show m - j + 1 = m + 1 - j by omega] at p⟩)
  have count : ∀ d, j + d ≤ n →
      d + 1 + (X (j+d)).card ≤ (G (j+d)).card + r + ∑ m ∈ Ico j (j+d+1), ex m ∧
        (G (j+d)).Nonempty := by
    intro d
    induction d with
    | zero =>
      intro _
      have hy : y ∈ G j := mem_filter.mpr ⟨ym, by simpa using (Walk.refl y : Walk D V y y 0)⟩
      simp only [Nat.add_zero]
      rw [sum_Ico_succ_top le_rfl, Ico_self, sum_empty]
      exact ⟨by have := card_pos.mpr ⟨y, hy⟩; omega, ⟨y, hy⟩⟩
    | succ d ihd =>
      intro lt
      obtain ⟨prev, ne⟩ := ihd (by omega)
      have g := grow (j+d) (by omega) (by omega) ne
      have l := leak (j+d) (by omega) (by omega) (G (j+d)) (filter_subset _ _) ne
        (gdeep (j+d) (by omega) (by omega))
      have w := widthUp (j+d) (by omega) (by omega)
      rw [show j + (d+1) = j + d + 1 by omega, sum_Ico_succ_top (by omega : j ≤ j + d + 1)]
      refine ⟨by omega, card_pos.mp (by omega)⟩
  obtain ⟨last, ne⟩ := count (n - j) (by omega)
  rw [show j + (n - j) = n by omega] at last ne
  have bound := deep_card_of (G := G n) (t := a) (free.mono_set (sub n)) (small n jn le_rfl)
    (filter_subset _ _) (gdeep n jn le_rfl) ne
  omega

open scoped Classical in
/-- **Sink count.** A nonempty set `G` of `a`-deep rows (`a ≥ 1`) of a `q`-free `X`, `|X| ≤ q`:
`#sinks(X) + (a - 1) + |G| ≤ |X|` (the last `a - 1` non-sink rows of a shortest sink path). -/
theorem sink_count {D : CH.Digraph} {X : Finset ℕ} {q a : ℕ} (free : QFree D X q)
    (size : X.card ≤ q) (ha : 1 ≤ a) {G : Finset ℕ} (gx : G ⊆ X)
    (deep : ∀ z ∈ G, Deep D X a z) (ne : G.Nonempty) :
    (X.filter (Sink D X)).card + (a - 1) + G.card ≤ X.card := by
  classical
  obtain ⟨x0, x0g⟩ := ne
  obtain ⟨p⟩ := exists_shortest_sink_path free size (gx x0g)
  have len := (deep_iff_len p).mp (deep x0 x0g)
  let f := fun j => p.vertex (p.len - 1 - j)
  let S := (range (a - 1)).image f
  have inj : Set.InjOn f (range (a-1)) := by
    intro i hi j hj eq
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have e := p.injective free size (x₁ := p.len - 1 - i) (x₂ := p.len - 1 - j)
      (by simp only [coe_range, Set.mem_Iio]; omega) (by simp only [coe_range, Set.mem_Iio]; omega) eq
    omega
  have cardS : S.card = a - 1 := by
    dsimp only [S]; rw [card_image_of_injOn inj, card_range]
  have sX : S ⊆ X := fun v vm => by
    obtain ⟨j, jm, rfl⟩ := mem_image.mp vm
    have := mem_range.mp jm
    exact p.mem _ (by omega)
  have sNot : ∀ v ∈ S, ¬ Sink D X v ∧ ¬ Deep D X a v := by
    intro v vm
    obtain ⟨j, jm, rfl⟩ := mem_image.mp vm
    have jt := mem_range.mp jm
    refine ⟨fun stop => stop _ (p.mem (p.len - 1 - j + 1) (by omega))
      (p.edge (p.len - 1 - j) (by omega)), fun dv => ?_⟩
    have walk := p.walk (i := p.len - 1 - j) (j := p.len) (by omega) le_rfl
    have bound := dv _ (p.mem _ le_rfl) (fun z zm => p.sink z zm) _ walk
    omega
  have sinkNot : ∀ v ∈ X, Sink D X v → ¬ Deep D X a v := fun v vm stop dv => by
    have := dv v vm stop 0 (.refl v)
    omega
  let T := X.filter (Sink D X)
  have d1 : Disjoint T S := disjoint_left.mpr fun v vt vs => (sNot v vs).1 (mem_filter.mp vt).2
  have d2 : Disjoint (T ∪ S) G := disjoint_left.mpr fun v vts vg => by
    rcases mem_union.mp vts with vt | vs
    · exact sinkNot v (mem_filter.mp vt).1 (mem_filter.mp vt).2 (deep v vg)
    · exact (sNot v vs).2 (deep v vg)
  have hsub : T ∪ S ∪ G ⊆ X := union_subset (union_subset (filter_subset _ _) sX) gx
  have := card_le_card hsub
  rw [card_union_of_disjoint d2, card_union_of_disjoint d1, cardS] at this
  omega

open scoped Classical in
/-- **The split of a unit-wide layer.** `Z` = rows of `B = L g` with a head in `A = L (g-1)`. Then
`|Z| ≤ #sinks(A)` and `B \ Z` keeps its heads in `(B \ Z) ∪ L (g+1)`. -/
theorem wide_split {D V q r g} (L : ℕ → Finset ℕ) (Z : Finset ℕ) (free : QFree D V q)
    (hr : 0 < r) (hq : r + 2 ≤ q) (time : g + 2 ≤ q) (g1 : 1 ≤ g)
    (sub : ∀ (i : ℕ), L i ⊆ V) (size : ∀ (i : ℕ), i < g → (L i).card = r)
    (wide : (L g).card = r + 1)
    (quota : ∀ (i : ℕ), i ≤ g → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ (i : ℕ), i ≤ g → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ (j : ℕ), j ≤ i + 1 ∧ x ∈ L j)
    (par : 1 ≤ g → ∀ x ∈ L g, ∃ p ∈ L (g - 1), D p x = true)
    (hZ : ∀ z, z ∈ Z ↔ z ∈ L g ∧ ∃ y ∈ L (g - 1), D z y = true) :
    Z.card ≤ ((L (g-1)).filter (Sink D (L (g-1)))).card ∧
    (∀ v ∈ L g \ Z, outN D V v ⊆ (L g \ Z) ∪ L (g+1)) := by
  classical
  have far := far_return_free L free hr hq time sub size quota step par
  have keepA := flat_keep (h := g) L free hr (by omega) (by omega) sub size
    (fun i hi => quota i hi.le) (fun i hi => step i hi.le) (g-1) (by omega)
  rw [Nat.sub_add_cancel g1] at keepA
  set A := L (g-1) with hA
  set B := L g with hB
  have cardA : A.card = r := size _ (by omega)
  have qA : ∀ v ∈ A, r ≤ (outN D V v).card := quota _ (by omega)
  have aV : A ⊆ V := sub _
  have bV : B ⊆ V := sub _
  have sinkB : ∀ σ ∈ A, Sink D A σ → outN D V σ ⊆ B := fun σ sm stop w wm =>
    (mem_union.mp (keepA σ sm wm)).resolve_left (fun wa => stop w wa (mem_outN.mp wm).2)
  have miss : ∀ σ ∈ A, Sink D A σ → ∀ z ∈ B, ∀ z' ∈ B, z ≠ z' →
      D σ z ≠ true → D σ z' ≠ true → False := by
    intro σ sm stop z zb z' zb' ne h1 h2
    have sub2 : outN D V σ ⊆ (B.erase z).erase z' := by
      intro w wm
      have wb := sinkB σ sm stop wm
      have arc := (mem_outN.mp wm).2
      refine mem_erase.mpr ⟨fun e => h2 (e ▸ arc), mem_erase.mpr ⟨fun e => h1 (e ▸ arc), wb⟩⟩
    have c1 := card_le_card sub2
    rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm, zb'⟩), card_erase_of_mem zb, wide] at c1
    have := qA σ sm
    omega
  have toSink : ∀ y ∈ A, ∃ σ ∈ A, Sink D A σ ∧ ∃ k, k < r ∧ Walk D A y σ k := by
    intro y ym
    by_contra! none
    have deep : Deep D A r y := fun σ sm stop k w => by
      by_contra! lt
      exact none σ sm stop k lt w
    have := deep_card_of (G := {y}) (t := r) (free.mono_set aV) (by omega)
      (singleton_subset_iff.mpr ym) (fun z zm => by rw [mem_singleton.mp zm]; exact deep)
      (singleton_nonempty y)
    simp at this
    omega
  have key : ∀ z ∈ B, ∀ y ∈ A, D z y = true →
      ∃ σ ∈ A, Sink D A σ ∧ D σ z ≠ true ∧ (∀ z' ∈ B, D z' z ≠ true) := by
    intro z zb y ya zy
    obtain ⟨σ, sm, stop, k, kr, w⟩ := toSink y ya
    have notz : D σ z ≠ true := by
      intro sz
      have loop := ((w.mono aV).snoc (bV zb) sz).snoc (aV ya) zy
      exact free y (k+1+1) (by omega) (by omega) loop
    refine ⟨σ, sm, stop, notz, fun z' zb' arc => ?_⟩
    by_cases e : z' = z
    · subst e
      exact loopfree free (by omega) (bV zb) arc
    have sz' : D σ z' = true := by
      by_contra h
      exact miss σ sm stop z zb z' zb' (Ne.symm e) notz h
    have loop := (((w.mono aV).snoc (bV zb') sz').snoc (bV zb) arc).snoc (aV ya) zy
    exact free y (k+1+1+1) (by omega) (by omega) loop
  refine ⟨?_, ?_⟩
  · by_contra! big
    have pick : ∀ z ∈ Z, ∃ σ ∈ A.filter (Sink D A), D σ z ≠ true := fun z zm => by
      obtain ⟨zb, y, ya, zy⟩ := (hZ z).mp zm
      obtain ⟨σ, sm, stop, notz, -⟩ := key z zb y ya zy
      exact ⟨σ, mem_filter.mpr ⟨sm, stop⟩, notz⟩
    let f : ℕ → ℕ := fun z => if h : z ∈ Z then (pick z h).choose else 0
    have fspec : ∀ z ∈ Z, f z ∈ A.filter (Sink D A) ∧ D (f z) z ≠ true := by
      intro z zm
      simp only [f, zm, dite_true]
      exact (pick z zm).choose_spec
    obtain ⟨z, zm, z', zm', ne, eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Z) (t := A.filter (Sink D A)) (f := f) big (fun z zm => (fspec z zm).1)
    obtain ⟨fa, fz⟩ := fspec z zm
    obtain ⟨-, fz'⟩ := fspec z' zm'
    rw [← eq] at fz'
    exact miss (f z) (mem_filter.mp fa).1 (mem_filter.mp fa).2 z ((hZ z).mp zm).1 z'
      ((hZ z').mp zm').1 ne fz fz'
  · intro v vm w wm
    obtain ⟨vb, vz⟩ := mem_sdiff.mp vm
    have arc := (mem_outN.mp wm).2
    rcases far v vb w wm with h | h | h
    · exact absurd ((hZ v).mpr ⟨vb, w, h, arc⟩) vz
    · refine mem_union_left _ (mem_sdiff.mpr ⟨h, fun wz => ?_⟩)
      obtain ⟨-, y, ya, wy⟩ := (hZ w).mp wz
      obtain ⟨σ, -, -, -, none⟩ := key w h y ya wy
      exact none v vb arc
    · exact mem_union_right _ h

open scoped Classical in
/-- **The delayed dip, generic core.** Flat `L 0 … L (g-1)`; the level `L g` is split as `B0 ∪ Z` with
`|B0| + |Z| ≤ r + E`, `B0` keeping its heads in `B0 ∪ L (g+1)`, rows of `Z` returning into
`A = L (g-1)`, `|Z| ≤ #sinks(A)`, and every `A`-sink reaching every row of `L (g+1)` within `K` steps;
then `C_t = L (g+t)` flat for `1 ≤ t ≤ b`, `|L (g+b+1)| ≤ r - 1`. Impossible under the displayed
inequalities. For `g = 0` take `Z = ∅` (the `A`-hypotheses are then vacuous). -/
theorem delayed_core {D V q r g b E K} (L : ℕ → Finset ℕ) (B0 Z : Finset ℕ) (free : QFree D V q)
    (hr : 0 < r) (b1 : 1 ≤ b) (hK : 2 ≤ K)
    (hqE : r + K + E ≤ q) (deepF : g + b + K + E ≤ q) (deepZ : b + K + E + 2 ≤ q)
    (leakF : r + 2 * (g + b + K) ≤ 2 * q + 3) (leakZ : r + 2 * (b + K) + 1 ≤ 2 * q)
    (sub : ∀ i, L i ⊆ V) (size : ∀ i, i < g → (L i).card = r)
    (flat : ∀ t, 1 ≤ t → t ≤ b → (L (g + t)).card = r)
    (dip : (L (g + b + 1)).card + 1 ≤ r)
    (quota : ∀ i, i ≤ g + b → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, i ≤ g + b → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j)
    (b0sub : B0 ⊆ L g) (split : ∀ v ∈ L g, v ∈ B0 ∨ v ∈ Z)
    (width : B0.card + Z.card ≤ r + E)
    (keepF : ∀ m, m + 1 < g → ∀ v ∈ L m, outN D V v ⊆ L m ∪ L (m + 1))
    (keepA : 1 ≤ g → ∀ v ∈ L (g - 1), outN D V v ⊆ L (g - 1) ∪ B0 ∪ Z)
    (keepB : ∀ v ∈ B0, outN D V v ⊆ B0 ∪ L (g + 1))
    (zret : ∀ z ∈ Z, 1 ≤ g ∧ ∃ y ∈ L (g - 1), D z y = true)
    (zsinks : Z.card ≤ ((L (g - 1)).filter (Sink D (L (g - 1)))).card)
    (reachA : 1 ≤ g → ∀ σ ∈ L (g - 1), Sink D (L (g - 1)) σ → ∀ w ∈ L (g + 1),
      ∃ k, k ≤ K ∧ Walk D V σ w k) : False := by
  classical
  have cardC : ∀ i, g + 1 ≤ i → i ≤ g + b → (L i).card = r := fun i i1 i2 => by
    obtain ⟨d, rfl⟩ : ∃ d, i = g + d := ⟨i - g, by omega⟩
    exact flat d (by omega) (by omega)
  have sinksF : ∀ m, m + 1 < g → ∀ s ∈ L m, Sink D (L m) s → L (m+1) ⊆ outN D V s := by
    intro m hm s sm stop
    have s2 : outN D V s ⊆ L (m+1) := fun w wm =>
      (mem_union.mp (keepF m hm s sm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
    exact (eq_of_subset_of_card_le s2 (by
      rw [size (m+1) hm]; exact quota m (by omega) s sm)).symm.subset
  have sinkB : ∀ β ∈ B0, Sink D B0 β → L (g+1) ⊆ outN D V β := by
    intro β βm stop
    have s2 : outN D V β ⊆ L (g+1) := fun w wm =>
      (mem_union.mp (keepB β βm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
    exact (eq_of_subset_of_card_le s2 (by
      rw [cardC (g+1) le_rfl (by omega)]; exact quota g (by omega) β (b0sub βm))).symm.subset
  let X : ℕ → Finset ℕ := fun m => if m = g then B0 else L m
  let Zf : ℕ → Finset ℕ := fun m => if m + 1 = g then Z else ∅
  let exf : ℕ → ℕ := fun m => if m = g then E else 0
  have hXg : X g = B0 := by simp [X]
  have hX : ∀ m, m ≠ g → X m = L m := fun m h => by simp [X, h]
  have Zf_ne : ∀ m, m + 1 ≠ g → Zf m = ∅ := fun m h => by simp [Zf, h]
  have Zf_eq : ∀ m, m + 1 = g → Zf m = Z := fun m h => by simp [Zf, h]
  have exf_g : exf g = E := by simp [exf]
  have exf_ne : ∀ m, m ≠ g → exf m = 0 := fun m h => by simp [exf, h]
  have Xsub : ∀ m, X m ⊆ V := fun m => by
    by_cases h : m = g
    · rw [h, hXg]; exact b0sub.trans (sub g)
    · rw [hX m h]; exact sub m
  have sumEx : ∀ j n, ∑ m ∈ Ico j (n+1), exf m ≤ E := by
    intro j n
    calc ∑ m ∈ Ico j (n+1), exf m ≤ ∑ m ∈ ({g} : Finset ℕ), exf m := by
          apply sum_le_sum_of_ne_zero
          intro m _ hm
          rw [mem_singleton]
          by_contra h
          exact hm (exf_ne m h)
      _ = E := by rw [sum_singleton, exf_g]
  have quotaX : ∀ m, m ≤ g + b → ∀ v ∈ X m, r ≤ (outN D V v).card := fun m hm v vm => by
    by_cases e : m = g
    · rw [e, hXg] at vm; exact quota g (by omega) v (b0sub vm)
    · rw [hX m e] at vm; exact quota m hm v vm
  have widthX : ∀ m, m ≤ g + b → (X m).card ≤ r + exf m := fun m hm => by
    by_cases e : m = g
    · rw [e, hXg, exf_g]; omega
    · rw [hX m e, exf_ne m e]
      rcases Nat.lt_or_ge m g with lt | ge
      · have := size m lt; omega
      · have := cardC m (by omega) hm; omega
  have smallX : ∀ m, m ≤ g + b → (X m).card ≤ q := fun m hm => by
    have := widthX m hm
    by_cases e : m = g
    · rw [e]; rw [e, exf_g] at this; omega
    · rw [exf_ne m e] at this; omega
  have widthUpX : ∀ m, m + 1 ≤ g + b → (X (m+1)).card + (Zf m).card ≤ r + exf (m+1) := by
    intro m hm
    by_cases e : m + 1 = g
    · rw [e, hXg, exf_g, Zf_eq m e]; omega
    · rw [hX (m+1) e, exf_ne (m+1) e, Zf_ne m e, card_empty]
      rcases Nat.lt_or_ge (m+1) g with lt | ge
      · have := size (m+1) lt; omega
      · have := cardC (m+1) (by omega) hm; omega
  have leakX : ∀ m (a : ℕ), m ≤ g + b → 2 ≤ a → (m = g → E + 1 ≤ a) →
      (m + 1 = g → r + 1 ≤ 2 * a) → ∀ G ⊆ X m, G.Nonempty → (∀ z ∈ G, Deep D (X m) a z) →
      (X m).card + (Zf m).card < G.card + (a - 1) + r := by
    intro m a hm a2 hg hg1 G gx ne deep
    have pos := card_pos.mpr ne
    by_cases e : m = g
    · have := hg e
      rw [e, hXg, Zf_ne g (by omega), card_empty]
      omega
    by_cases e1 : m + 1 = g
    · have := hg1 e1
      obtain rfl : m = g - 1 := by omega
      rw [hX (g-1) e] at gx deep ⊢
      rw [Zf_eq (g-1) e1]
      have sc := sink_count (free.mono_set (sub (g-1))) (by rw [size _ (by omega)]; omega)
        (by omega : 1 ≤ a) gx deep ne
      rw [size _ (by omega)] at sc ⊢
      omega
    · rw [hX m e, Zf_ne m e1, card_empty]
      rcases Nat.lt_or_ge m g with lt | ge
      · have := size m lt; omega
      · have := cardC m (by omega) hm; omega
  have keepC : ∀ t, 1 ≤ t → t ≤ b → ∀ v ∈ L (g+t), outN D V v ⊆ L (g+t) ∪ L (g+t+1) := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
    intro t1 tb x xm y ym
    have arc := (mem_outN.mp ym).2
    have xV := sub _ xm
    have sinkC : ∀ i, g + 1 ≤ i → i < g + t → ∀ s ∈ L i, Sink D (L i) s →
        L (i+1) ⊆ outN D V s := by
      intro i i1 i2 s sm stop
      obtain ⟨d, rfl⟩ : ∃ d, i = g + d := ⟨i - g, by omega⟩
      have s2 : outN D V s ⊆ L (g+d+1) := fun w wm =>
        (mem_union.mp (ih d (by omega) (by omega) (by omega) s sm wm)).resolve_left
          (fun h => stop w h (mem_outN.mp wm).2)
      exact (eq_of_subset_of_card_le s2 (by
        rw [cardC (g+d+1) (by omega) (by omega)]; exact quota _ (by omega) s sm)).symm.subset
    have toX : ∀ v K', (∀ w ∈ L (g+1), ∃ k, k ≤ K' ∧ Walk D V v w k) →
        ∃ k, k ≤ K' + (t - 1) ∧ Walk D V v x k := by
      intro v K' hv
      rcases Nat.lt_or_ge 1 t with lt | ge
      · obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub (g+1)))
          (card_pos.mp (by rw [cardC (g+1) le_rfl (by omega)]; exact hr))
          (by rw [cardC (g+1) le_rfl (by omega)]; omega)
        obtain ⟨k, kK, w⟩ := hv s sm
        have tail := EqualLayerTransit.from_sink L free sub (a := g+1) (g+t)
          (fun i i1 i2 => by rw [cardC i (by omega) (by omega)]; omega)
          (fun i i1 i2 => card_pos.mp (by rw [cardC i (by omega) (by omega)]; exact hr))
          (fun i i1 i2 => sinkC i i1 i2) (by omega) sm stop xm
        exact ⟨k + (g + t - (g+1)), by omega, w.append tail⟩
      · obtain rfl : t = 1 := by omega
        obtain ⟨k, kK, w⟩ := hv x xm
        exact ⟨k, by omega, w⟩
    have fromC : ∀ m, g + 1 ≤ m → m < g + t → ∀ σ ∈ L m, Sink D (L m) σ →
        Walk D V σ x (g + t - m) :=
      fun m m1 m2 σ σm stop => EqualLayerTransit.from_sink L free sub (a := m) (g+t)
          (fun i i1 i2 => by rw [cardC i (by omega) (by omega)]; omega)
          (fun i i1 i2 => card_pos.mp (by rw [cardC i (by omega) (by omega)]; exact hr))
          (fun i i1 i2 => sinkC i (by omega) i2) m2 σm stop xm
    have reachUp : ∀ m, g ≤ m → m < g + t → ∀ σ ∈ X m, Sink D (X m) σ →
        Walk D V σ x (g + t - m) := by
      intro m m1 m2 σ σm stop
      by_cases e : m = g
      · rw [e, hXg] at σm stop
        rw [e]
        have full := sinkB σ σm stop
        rcases Nat.lt_or_ge 1 t with lt | ge
        · obtain ⟨s, sm, sstop⟩ := exists_sink (free.mono_set (sub (g+1)))
            (card_pos.mp (by rw [cardC (g+1) le_rfl (by omega)]; exact hr))
            (by rw [cardC (g+1) le_rfl (by omega)]; omega)
          have tail := EqualLayerTransit.from_sink L free sub (a := g+1) (g+t)
            (fun i i1 i2 => by rw [cardC i (by omega) (by omega)]; omega)
            (fun i i1 i2 => card_pos.mp (by rw [cardC i (by omega) (by omega)]; exact hr))
            (fun i i1 i2 => sinkC i i1 i2) (by omega) sm sstop xm
          have w := Walk.step (sub _ sm) (mem_outN.mp (full sm)).2 tail
          rwa [show g + t - (g + 1) + 1 = g + t - g by omega] at w
        · obtain rfl : t = 1 := by omega
          have w := Walk.step xV (mem_outN.mp (full xm)).2 (.refl x)
          simpa using w
      · rw [hX m e] at σm stop
        exact fromC m (by omega) m2 σ σm stop
    have reachLow : ∀ m, m < g → ∀ σ ∈ X m, Sink D (X m) σ →
        ∃ k, k ≤ g - 1 - m + K + (t - 1) ∧ Walk D V σ x k := by
      intro m mg σ σm stop
      rw [hX m (by omega)] at σm stop
      have g1 : 1 ≤ g := by omega
      obtain ⟨σA, σAm, σAs⟩ := exists_sink (free.mono_set (sub (g-1)))
        (card_pos.mp (by rw [size _ (by omega)]; exact hr)) (by rw [size _ (by omega)]; omega)
      have toA : ∃ τ ∈ L (g-1), Sink D (L (g-1)) τ ∧ Walk D V σ τ (g - 1 - m) := by
        rcases Nat.lt_or_ge m (g-1) with lt | ge
        · exact ⟨σA, σAm, σAs, EqualLayerTransit.from_sink L free sub (a := m) (g-1)
            (fun i i1 i2 => by rw [size i (by omega)]; omega)
            (fun i i1 i2 => card_pos.mp (by rw [size i (by omega)]; exact hr))
            (fun i i1 i2 => sinksF i (by omega)) lt σm stop σAm⟩
        · obtain rfl : m = g - 1 := by omega
          exact ⟨σ, σm, stop, by simpa using (Walk.refl σ : Walk D V σ σ 0)⟩
      obtain ⟨τ, τm, τs, w1⟩ := toA
      obtain ⟨k, kK, w2⟩ := toX τ K (reachA g1 τ τm τs)
      exact ⟨g - 1 - m + k, by omega, w1.append w2⟩
    have reachTail : ∀ ys ℓ c j0, Walk D V x ys ℓ → 1 ≤ ℓ → ℓ + 1 ≤ c → (j0 < g → K + ℓ ≤ c + 1) →
        ∀ m, j0 ≤ m → m ≤ g + t - 1 → ∀ σ ∈ X m, Sink D (X m) σ →
          ∃ k, 1 ≤ k ∧ k ≤ g + t - 1 - m + c ∧ Walk D V σ ys k := by
      intro ys ℓ c j0 tail ℓ1 c1 c2 m jm hm σ σm stop
      rcases Nat.lt_or_ge m g with lt | ge
      · obtain ⟨k, kK, w⟩ := reachLow m lt σ σm stop
        have := c2 (by omega)
        exact ⟨k + ℓ, by omega, by omega, w.append tail⟩
      · exact ⟨g + t - m + ℓ, by omega, by omega,
          (reachUp m ge (by omega) σ σm stop).append tail⟩
    have keepX : ∀ m, m < g + t - 1 → ∀ v ∈ X m, outN D V v ⊆ X m ∪ X (m+1) ∪ Zf m := by
      intro m hm v vm
      by_cases e : m = g
      · rw [e, hXg] at vm
        rw [e, hXg, hX (g+1) (by omega), Zf_ne g (by omega)]
        exact (keepB v vm).trans subset_union_left
      by_cases e1 : m + 1 = g
      · obtain rfl : m = g - 1 := by omega
        rw [hX (g-1) e] at vm
        rw [hX (g-1) e, e1, hXg, Zf_eq (g-1) e1]
        exact keepA (by omega) v vm
      rw [hX m e] at vm
      rw [hX m e, hX (m+1) e1, Zf_ne m e1]
      rcases Nat.lt_or_ge m g with lt | ge
      · exact (keepF m (by omega) v vm).trans subset_union_left
      · obtain ⟨d, rfl⟩ : ∃ d, m = g + d := ⟨m - g, by omega⟩
        exact (ih d (by omega) (by omega) (by omega) v vm).trans subset_union_left
    have oneArc : Walk D V x y 1 := Walk.step (mem_outN.mp ym).1 arc (.refl y)
    obtain ⟨j, jle, yj⟩ := step (g+t) (by omega) x xm y ym
    rcases (by omega : j = g + t + 1 ∨ j = g + t ∨ g + 1 ≤ j ∧ j < g + t ∨ j = g ∨ j < g)
      with e | e | ⟨j1, j2⟩ | e | e
    · rw [show g + t + 1 = j from e.symm]; exact mem_union_right _ yj
    · rw [show g + t = j from e.symm]; exact mem_union_left _ yj
    · -- a return into an earlier `C` layer
      exfalso
      refine funnel_leak (j := j) (n := g + t - 1) (c := 2) (y := y) (r := r) X Zf exf free
        (by omega) Xsub (fun m _ hm => smallX m (by omega)) (widthX j (by omega))
        (fun m _ hm => widthUpX m (by omega)) (fun m _ hm => quotaX m (by omega))
        (fun m _ hm => keepX m hm)
        (fun m jm hm => reachTail y 1 2 j oneArc le_rfl le_rfl (fun h => by omega) m jm hm)
        (by rw [hX j (by omega)]; exact yj) (by omega)
        (fun m jm hm G gx ne deep => by
          have := leakX m (q + 1 - (g + t - 1 - j) - 2) (by omega) (by omega)
            (fun h => by omega) (fun h => by omega) G gx ne deep
          omega)
        (by have := sumEx j (g + t - 1); omega)
    · rw [e] at yj
      rcases split y yj with yb | yz
      · -- a return into `B0`
        exfalso
        refine funnel_leak (j := g) (n := g + t - 1) (c := 2) (y := y) (r := r) X Zf exf free
          (by omega) Xsub (fun m _ hm => smallX m (by omega)) (widthX g (by omega))
          (fun m _ hm => widthUpX m (by omega)) (fun m _ hm => quotaX m (by omega))
          (fun m _ hm => keepX m hm)
          (fun m jm hm => reachTail y 1 2 g oneArc le_rfl le_rfl (fun h => by omega) m jm hm)
          (by rw [hXg]; exact yb) (by omega)
          (fun m jm hm G gx ne deep => by
            have := leakX m (q + 1 - (g + t - 1 - g) - 2) (by omega) (by omega)
              (fun h => by omega) (fun h => by omega) G gx ne deep
            omega)
          (by have := sumEx g (g + t - 1); omega)
      · -- a return into `Z`: continue to its head in `A`
        exfalso
        obtain ⟨g1, y', y'm, yy'⟩ := zret y yz
        have tail : Walk D V x y' 2 :=
          Walk.step (sub g yj) arc (Walk.step (sub _ y'm) yy' (.refl y'))
        refine funnel_leak (j := g - 1) (n := g + t - 1) (c := K + 1) (y := y') (r := r) X Zf exf
          free (by omega) Xsub (fun m _ hm => smallX m (by omega)) (widthX (g-1) (by omega))
          (fun m _ hm => widthUpX m (by omega)) (fun m _ hm => quotaX m (by omega))
          (fun m _ hm => keepX m hm)
          (fun m jm hm => reachTail y' 2 (K+1) (g-1) tail (by omega) (by omega)
            (fun h => by omega) m jm hm)
          (by rw [hX (g-1) (by omega)]; exact y'm) (by omega)
          (fun m jm hm G gx ne deep => by
            have := leakX m (q + 1 - (g + t - 1 - (g - 1)) - (K + 1)) (by omega) (by omega)
              (fun h => by omega) (fun h => by omega) G gx ne deep
            omega)
          (by have := sumEx (g-1) (g + t - 1); omega)
    · -- a return into a flat layer
      exfalso
      refine funnel_leak (j := j) (n := g + t - 1) (c := K) (y := y) (r := r) X Zf exf free
        (by omega) Xsub (fun m _ hm => smallX m (by omega)) (widthX j (by omega))
        (fun m _ hm => widthUpX m (by omega)) (fun m _ hm => quotaX m (by omega))
        (fun m _ hm => keepX m hm)
        (fun m jm hm => reachTail y 1 K j oneArc le_rfl (by omega) (fun h => by omega) m jm hm)
        (by rw [hX j (by omega)]; exact yj) (by omega)
        (fun m jm hm G gx ne deep => by
          have := leakX m (q + 1 - (g + t - 1 - j) - K) (by omega) (by omega)
            (fun h => by omega) (fun h => by omega) G gx ne deep
          omega)
        (by have := sumEx j (g + t - 1); omega)
  obtain ⟨s, sm, stop⟩ := exists_sink (free.mono_set (sub (g+b)))
    (card_pos.mp (by rw [cardC (g+b) (by omega) le_rfl]; exact hr))
    (by rw [cardC (g+b) (by omega) le_rfl]; omega)
  have bound : outN D V s ⊆ L (g+b+1) := fun w wm =>
    (mem_union.mp (keepC b b1 le_rfl s sm wm)).resolve_left (fun h => stop w h (mem_outN.mp wm).2)
  have := (quota (g+b) le_rfl s sm).trans (card_le_card bound)
  omega

#print axioms delayed_core
#print axioms growth_ex
#print axioms funnel_false
#print axioms funnel_flat
#print axioms wide_reach
#print axioms delayed_dip_false
#print axioms growth_leak
#print axioms funnel_leak
#print axioms sink_count
#print axioms wide_split
end LeanCH.BR.DelayedDip

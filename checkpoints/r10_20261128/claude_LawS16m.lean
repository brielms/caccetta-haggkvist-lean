import checkpoints.r10_20261128.claude_LawS15m
-- claude: module-path copy of claude_LawS16.lean (the original imports bare oleans).

/-!
# Law S, part 18 (claude, 4 Dec): `LP.cvS_cycle_gen2`, all low cycle budgets relaxed by one.

Engine `H''`: `D` minus one-layer-up arcs from non-clean vertices, and a tail (a vertex with a head in a
lower layer) keeps only its arcs to lower layers. Shortest `H''`-cycle `C`, length `g ≥ q + 1`, lowest layer `b`:
* `b ≥ 3`: `g ≤ bud b ≤ q`.
* `b = 2`: `g = q + 1`, `L 2 ⊆ C` has no tails, so `L 2` is complete to `Z = L 3 \ C`; a sink `z` of `Z` has no
  head in `C`, `L 2`, `Z`, and none in `L 1` (walk inside `L 1` to a vertex with a head in `L 2`, at most
  `|L 1| - r` steps, via `sink_reach`); so its heads lie in `L 4 \ C`, of size `≤ r - 1` (or `z` is clean).
* `b = 1`, layer 3 tight: `missOne` with `A = L 1 ∩ C`, `Z = (L 1 ∪ L 2) \ C`, `Y = L 3 \ C`.
* `b = 1`, one unit of slack at layer 3 (`g = q + 1`, all else tight): every sink of `L 2 \ C` is complete to
  `Z3 = L 3 \ C` (`|Z3| = r`), and a sink of `Z3` has all heads in `L 4 \ C`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS16
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10 LeanCH.BR.ClaudeLawS14 LeanCH.BR.ClaudeLawS15

namespace LP
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Range-free top step, low budgets relaxed by one.** -/
theorem cvS_cycle_gen2 (H : LP D V L q r k u) (ne : (L k).Nonempty) (k3 : 3 ≤ k)
    (l1 : r ≤ (L 1).card) (w1 : (L 1).card ≤ q) (l18 : 8 ≤ (L 1).card) (l2 : 3 ≤ (L 2).card)
    (e1 : (L 1).card + 3 ≤ q + r)
    (bud1 : (L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 2)
    (bud2 : (L 2).card + ∑ ℓ ∈ Ioc 2 k, ((L ℓ).card + 1 - r) ≤ q + 1)
    (bud : ∀ b, 3 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have r3 := H.r3; have kq := H.kq; have k2 := H.k2
  by_cases hz : ∃ z ∈ L k, outN D V z ⊆ L (k + 1)
  · obtain ⟨z, zL, hz⟩ := hz
    exact ⟨z, zL, hz, (H.quota k (by omega) le_rfl z zL).trans (card_le_card hz)⟩
  exfalso
  have hz' : ∀ z ∈ L k, ¬ outN D V z ⊆ L (k + 1) := fun z zL h => hz ⟨z, zL, h⟩
  let cl : ℕ → Prop := fun a => ∃ ℓ, a ∈ L ℓ ∧ outN D V a ⊆ L (ℓ+1)
  let up : ℕ → ℕ → Prop := fun a b => ∃ ℓ, a ∈ L ℓ ∧ b ∈ L (ℓ+1)
  let tl : ℕ → Prop := fun a => ∃ ℓ, a ∈ L ℓ ∧ ∃ x ∈ outN D V a, ∃ j, j < ℓ ∧ x ∈ L j
  let lw : ℕ → ℕ → Prop := fun a b => ∃ ℓ, a ∈ L ℓ ∧ ∃ j, j < ℓ ∧ b ∈ L j
  let Hd : CH.Digraph := fun a b =>
    D a b && (if up a b then decide (cl a) else true) && (if tl a then decide (lw a b) else true)
  have hiff : ∀ a b, Hd a b = true ↔ D a b = true ∧ (up a b → cl a) ∧ (tl a → lw a b) := by
    intro a b
    by_cases hu : up a b <;> by_cases ht : tl a <;> simp [Hd, hu, ht, and_assoc]
  have hs : ∀ a b, Hd a b = true → D a b = true := fun a b h => ((hiff a b).mp h).1
  have Hup : ∀ a b, up a b → Hd a b = true → cl a := fun a b hu h => ((hiff a b).mp h).2.1 hu
  have Htl : ∀ a b, tl a → Hd a b = true → lw a b := fun a b ht h => ((hiff a b).mp h).2.2 ht
  have notup : ∀ a b ℓ j, a ∈ L ℓ → b ∈ L j → j ≤ ℓ → ¬ up a b := by
    rintro a b ℓ j aL bL jl ⟨m, am, bm⟩
    have := H.uniq aL am; subst this
    have := H.uniq bL bm; omega
  have cl_ntl : ∀ a ℓ, a ∈ L ℓ → outN D V a ⊆ L (ℓ + 1) → ¬ tl a := by
    rintro a ℓ aL c ⟨ℓ', aL', x, xo, j, jl, xj⟩
    have := H.uniq aL aL'; subst this
    have := H.uniq (c xo) xj; omega
  set W := (Icc 1 k).biUnion L with hWdef
  have inW : ∀ {x ℓ}, 1 ≤ ℓ → ℓ ≤ k → x ∈ L ℓ → x ∈ W := fun l1' lk xL =>
    mem_biUnion.mpr ⟨_, mem_Icc.mpr ⟨l1', lk⟩, xL⟩
  have layW : ∀ x ∈ W, ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ x ∈ L ℓ := by
    intro x xW
    obtain ⟨ℓ, lm, xL⟩ := mem_biUnion.mp xW
    rw [mem_Icc] at lm
    exact ⟨ℓ, lm.1, lm.2, xL⟩
  have WV : W ⊆ V := by
    intro x xW
    obtain ⟨ℓ, -, -, xL⟩ := layW x xW
    exact H.sub ℓ xL
  have freeH : QFree Hd W q := fun a ℓ h1 hl w => H.free a ℓ h1 hl (walk_dsub hs (w.mono WV))
  have nosink : ∀ v ∈ W, ∃ z ∈ W, Hd v z = true := by
    intro v vW
    obtain ⟨ℓ, l1', lk, vL⟩ := layW v vW
    by_cases ht : tl v
    · obtain ⟨ℓ', vL', x, xo, j, jl, xj⟩ := ht
      have := H.uniq vL vL'; subst this
      have j0 : j ≠ 0 := by
        rintro rfl; exact H.noRoot l1' lk vL xo xj
      exact ⟨x, inW (by omega) (by omega) xj, (hiff v x).mpr ⟨(mem_outN.mp xo).2,
        fun hu => absurd hu (notup v x _ j vL xj (by omega)), fun _ => ⟨_, vL, j, jl, xj⟩⟩⟩
    by_cases c : outN D V v ⊆ L (ℓ+1)
    · have clv : cl v := ⟨ℓ, vL, c⟩
      rcases (show ℓ + 1 ≤ k ∨ ℓ = k by omega) with h1 | h1
      · obtain ⟨z, zo⟩ := card_pos.mp (show 0 < (outN D V v).card by
          have := H.quota ℓ l1' lk v vL; omega)
        exact ⟨z, inW (by omega) h1 (c zo), (hiff v z).mpr ⟨(mem_outN.mp zo).2, fun _ => clv, fun h => absurd h ht⟩⟩
      · rw [h1] at vL c; exact absurd c (hz' v vL)
    · obtain ⟨x, xo, xn⟩ := not_subset.mp c
      obtain ⟨j, jle, xj⟩ := H.step ℓ l1' lk v vL x xo
      have j0 : j ≠ 0 := by
        rintro rfl; exact H.noRoot l1' lk vL xo xj
      have jl : j ≤ ℓ := by
        by_contra h'
        have e : j = ℓ + 1 := by omega
        rw [e] at xj; exact xn xj
      exact ⟨x, inW (by omega) (by omega) xj, (hiff v x).mpr ⟨(mem_outN.mp xo).2,
        fun hu => absurd hu (notup v x ℓ j vL xj jl), fun h => absurd h ht⟩⟩
  have hneW : W.Nonempty := by
    obtain ⟨x, xL⟩ := ne
    exact ⟨x, inW (by omega) le_rfl xL⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk Hd W c c g := by
    by_contra hno'
    have fr : QFree Hd W W.card := fun a ℓ h1 _ w => hno' ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hneW le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk Hd W c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk Hd W c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have q1 : 1 ≤ q := by omega
  have gq : q + 1 ≤ g := by
    by_contra h
    exact freeH c g g1 (by omega) wc
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk Hd W c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have memF : ∀ n, F n ∈ W := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Fmod : ∀ n, F (n % g) = F n := by
    intro n
    have := F_per_mul per (n / g) (n % g)
    rw [Nat.mod_add_div] at this
    exact this.symm
  have Fmod1 : ∀ n, F (n % g + 1) = F (n + 1) := by
    intro n
    have := F_per_mul per (n / g) (n % g + 1)
    rw [Nat.add_right_comm, Nat.mod_add_div] at this
    exact this.symm
  have exB : ∃ ℓ, ∃ n, n < g ∧ F n ∈ L ℓ := by
    obtain ⟨ℓ, -, -, h⟩ := layW _ (memF 0)
    exact ⟨ℓ, 0, by omega, h⟩
  set b := Nat.find exB with hb
  obtain ⟨i0, i0g, i0b⟩ := Nat.find_spec exB
  have low : ∀ n ℓ, F n ∈ L ℓ → b ≤ ℓ := by
    intro n ℓ h
    by_contra hl
    push Not at hl
    exact Nat.find_min exB hl ⟨n % g, Nat.mod_lt _ (by omega), by rw [Fmod]; exact h⟩
  obtain ⟨b', b1, bk, hb'⟩ := layW _ (memF i0)
  have bb : b' = b := H.uniq hb' i0b
  subst bb
  have cross : ∀ ℓ, b < ℓ → ℓ ≤ k → (C ∩ L ℓ).card ≤ (L ℓ).card + 1 - r := by
    intro ℓ bl lk
    rcases (C ∩ L ℓ).eq_empty_or_nonempty with e | ⟨x, xm⟩
    · rw [e, card_empty]; omega
    obtain ⟨xC, xL⟩ := mem_inter.mp xm
    obtain ⟨j1, j1m, rfl⟩ := mem_image.mp xC
    have j1g := mem_range.mp j1m
    have exQ : ∃ n, ∃ ℓ', ℓ ≤ ℓ' ∧ F (i0 + n) ∈ L ℓ' :=
      ⟨j1 + g - i0, ℓ, le_rfl, by rw [show i0 + (j1 + g - i0) = j1 + g by omega, per]; exact xL⟩
    set m := Nat.find exQ with hm
    obtain ⟨ℓ', ll', cur⟩ := Nat.find_spec exQ
    have m0 : m ≠ 0 := by
      intro e
      rw [← hm, e, Nat.add_zero] at cur
      have := H.uniq cur i0b; omega
    obtain ⟨ℓ'', l1'', lP'', prev⟩ := layW _ (memF (i0 + (m - 1)))
    have l''l : ℓ'' < ℓ := by
      by_contra h
      exact Nat.find_min exQ (show m - 1 < m by omega) ⟨ℓ'', by omega, prev⟩
    have arc := hs _ _ (arcF (i0 + (m - 1))).2
    rw [show i0 + (m - 1) + 1 = i0 + m by omega] at arc
    obtain ⟨jj, jjle, jjm⟩ := H.step ℓ'' l1'' (by omega) _ prev _ (mem_outN.mpr ⟨WV (memF _), arc⟩)
    have := H.uniq cur jjm
    have e1 : ℓ' = ℓ := by omega
    have e2 : ℓ'' + 1 = ℓ := by omega
    rw [e1] at cur
    set i' := i0 + (m - 1) with hi'
    have upH : up (F i') (F (i' + 1)) := ⟨ℓ'', prev, by rw [show i' + 1 = i0 + m by omega, e2]; exact cur⟩
    obtain ⟨ℓ3, l3m, clo⟩ := Hup _ _ upH (arcF i').2
    have := H.uniq l3m prev; subst this
    rw [e2] at clo
    set i := i' % g with hi
    have ig : i < g := Nat.mod_lt _ (by omega)
    have Fi : F i = F i' := Fmod i'
    set S := outN D V (F i) with hS
    have Sr : r ≤ S.card := by rw [hS, Fi]; exact H.quota ℓ3 l1'' (by omega) _ prev
    have SL : S ⊆ L ℓ := by rw [hS, Fi]; exact clo
    have one : S ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wS, wC⟩ := mem_inter.mp wm
      obtain ⟨jj2, jm, rfl⟩ := mem_image.mp wC
      have clo' : outN D V (F i) ⊆ L (ℓ3 + 1) := by rw [Fi, e2]; exact clo
      have prev' : F i ∈ L ℓ3 := by rw [Fi]; exact prev
      have hd : Hd (F i) (F jj2) = true := (hiff _ _).mpr ⟨(mem_outN.mp wS).2,
        fun _ => ⟨ℓ3, prev', clo'⟩, fun ht => absurd ht (cl_ntl _ ℓ3 prev' clo')⟩
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ⟨jj2, mem_range.mp jm, rfl⟩
        (.step (memF jj2) hd (.refl _)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have sp := card_inter_add_card_sdiff S C
    have off : S \ C ⊆ L ℓ \ C := sdiff_subset_sdiff SL (Subset.refl _)
    have c2 := card_le_card off
    have sp2 := card_inter_add_card_sdiff (L ℓ) C
    rw [inter_comm] at sp2
    omega
  have CW : C ⊆ W := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have CV : C ⊆ V := CW.trans WV
  have Csub : C ⊆ (C ∩ L b) ∪ (Ioc b k).biUnion (fun ℓ => C ∩ L ℓ) := by
    intro x xC
    obtain ⟨ℓ, l1', lk, xL⟩ := layW x (CW xC)
    obtain ⟨n, -, hn⟩ := mem_image.mp xC
    have bl := low n ℓ (by rw [hn]; exact xL)
    rcases eq_or_lt_of_le bl with e | lt
    · rw [← e] at xL; exact mem_union_left _ (mem_inter.mpr ⟨xC, xL⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨ℓ, mem_Ioc.mpr ⟨lt, lk⟩, mem_inter.mpr ⟨xC, xL⟩⟩)
  have c3 : C.card ≤ (C ∩ L b).card + ∑ ℓ ∈ Ioc b k, (C ∩ L ℓ).card :=
    (card_le_card Csub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have c4 : ∑ ℓ ∈ Ioc b k, (C ∩ L ℓ).card ≤ ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) :=
    sum_le_sum (fun ℓ hl => cross ℓ (mem_Ioc.mp hl).1 (mem_Ioc.mp hl).2)
  have c5 := card_le_card (inter_subset_right (s₁ := C) (s₂ := L b))
  rw [Ccard] at c3
  -- no tails on the lowest layer of the cycle
  have noTailLow : ∀ n, F n ∈ L b → ¬ tl (F n) := by
    intro n hn ht
    obtain ⟨ℓ, Ln, j, jl, xj⟩ := Htl _ _ ht (arcF n).2
    have := H.uniq hn Ln
    have := low (n + 1) j xj
    omega
  -- chords of the cycle (in `D`) skip at most `g - q - 1` vertices
  have chord : ∀ i, i < g → ∀ x ∈ C, D (F i) x = true → ∃ e, 1 ≤ e ∧ e ≤ g - q ∧ F (i + e) = x := by
    intro i ig x xC arc
    obtain ⟨j, jm, rfl⟩ := mem_image.mp xC
    have jg := mem_range.mp jm
    obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
      by_cases h : i < j
      · exact ⟨j, h, by omega, rfl⟩
      · exact ⟨j + g, by omega, by omega, per j⟩
    by_cases h : j' ≤ i + (g - q)
    · exact ⟨j' - i, by omega, by omega, by rw [show i + (j' - i) = j' by omega]; exact e⟩
    · exfalso
      have back := F_walk arcF j' (i + g - j')
      rw [show j' + (i + g - j') = i + g by omega, per i] at back
      have cl := (walk_dsub hs (back.mono WV)).snoc (WV (memF j)) arc
      rw [← e] at cl
      exact H.free _ _ (by omega) (by omega) cl
  -- forward reach along the cycle
  have reachC : ∀ y ∈ C, ∀ S ⊆ C, ∀ m, m < g → g ≤ m + S.card → ∃ x ∈ S, ∃ d ≤ m, Walk D V y x d := by
    intro y yC S SC m mg hm
    obtain ⟨j0, -, rfl⟩ := mem_image.mp yC
    by_contra hno
    push Not at hno
    have notS : ∀ d, d ≤ m → F (j0 + d) ∉ S := fun d dm h =>
      hno _ h d dm (walk_dsub hs ((F_walk arcF j0 d).mono WV))
    have inj : Set.InjOn (fun d => F (j0 + d)) (range (m + 1) : Set ℕ) := by
      intro a am b' bm e
      have am' := mem_range.mp am; have bm' := mem_range.mp bm
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact F_inj arcF minw (show j0 + a < j0 + b' by omega) (by omega) e
      · exact F_inj arcF minw (show j0 + b' < j0 + a by omega) (by omega) e.symm
    have im : (range (m + 1)).image (fun d => F (j0 + d)) ⊆ C \ S := by
      intro w wm
      obtain ⟨d, dm, rfl⟩ := mem_image.mp wm
      refine mem_sdiff.mpr ⟨?_, notS d (by have := mem_range.mp dm; omega)⟩
      rw [← Fmod]; exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
    have c1 := card_le_card im
    rw [card_image_of_injOn inj, card_range] at c1
    have := card_sdiff_add_card_eq_card SC
    omega
  have L3W : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → L ℓ ⊆ V := fun ℓ _ _ => H.sub ℓ
  rcases (show 3 ≤ b ∨ b = 2 ∨ b = 1 by omega) with b3 | hb2 | hb1
  · have := bud b b3 bk; omega
  · ------------------------------------------------------------------ b = 2
    rw [hb2] at c3 c4 c5 cross noTailLow
    have hg : g = q + 1 := by omega
    have hC2 : (C ∩ L 2).card = (L 2).card := by omega
    have eqs : ∀ ℓ ∈ Ioc 2 k, (C ∩ L ℓ).card = (L ℓ).card + 1 - r :=
      (sum_eq_sum_iff_of_le (fun ℓ hl => cross ℓ (mem_Ioc.mp hl).1 (mem_Ioc.mp hl).2)).mp (by omega)
    have L2C : L 2 ⊆ C := by
      have := eq_of_subset_of_card_le (inter_subset_right (s₁ := C) (s₂ := L 2)) (by omega)
      intro x xL; rw [← this] at xL; exact (mem_inter.mp xL).1
    have ntl2 : ∀ v ∈ L 2, ¬ tl v := by
      intro v vL
      obtain ⟨n, -, rfl⟩ := mem_image.mp (L2C vL)
      exact noTailLow n vL
    have head2 : ∀ v ∈ L 2, ∀ x ∈ outN D V v, x ∈ L 2 ∨ x ∈ L 3 := by
      intro v vL x xo
      obtain ⟨j, jle, xj⟩ := H.step 2 (by omega) (by omega) v vL x xo
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
      · exact absurd xj (H.noRoot (by omega) (by omega) vL xo)
      · exact absurd ⟨2, vL, x, xo, 1, by omega, xj⟩ (ntl2 v vL)
      · exact Or.inl xj
      · exact Or.inr xj
    have Zle : (L 3 \ C).card + 1 ≤ r := by
      have e3 := eqs 3 (mem_Ioc.mpr ⟨by omega, k3⟩)
      have := card_inter_add_card_sdiff (L 3) C
      rw [inter_comm] at this
      omega
    set Z := L 3 \ C with hZ
    have complete : ∀ v ∈ L 2, Z ⊆ outN D V v ∧ r ≤ Z.card + 1 := by
      intro v vL
      obtain ⟨i, im, hi⟩ := mem_image.mp (L2C vL)
      have ig := mem_range.mp im
      set N := outN D V v with hN
      have sub : N ⊆ insert (F (i + 1)) (N ∩ Z) := by
        intro x xN
        by_cases xs : x = F (i + 1)
        · exact mem_insert.mpr (Or.inl xs)
        · have xC : x ∉ C := by
            intro xC
            obtain ⟨e, e1', e2', ex⟩ := chord i ig x xC (by rw [hi]; exact (mem_outN.mp xN).2)
            obtain rfl : e = 1 := by omega
            exact xs ex.symm
          rcases head2 v vL x xN with h | h
          · exact absurd (L2C h) xC
          · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨xN, mem_sdiff.mpr ⟨h, xC⟩⟩))
      have := (card_le_card sub).trans (card_insert_le _ _)
      have qv : r ≤ N.card := H.quota 2 (by omega) (by omega) v vL
      have iz := card_le_card (inter_subset_right (s₁ := N) (s₂ := Z))
      have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := N) (s₂ := Z)) (by omega)
      refine ⟨fun z zZ => ?_, by omega⟩
      rw [← eq] at zZ; exact (mem_inter.mp zZ).1
    obtain ⟨v0, v0L⟩ := card_pos.mp (show 0 < (L 2).card by omega)
    have Zc : Z.card + 1 = r := by have := (complete v0 v0L).2; omega
    have Zne : Z.Nonempty := card_pos.mp (by omega)
    have ZV : Z ⊆ V := sdiff_subset.trans (H.sub 3)
    obtain ⟨z, zZ, zsink⟩ := exists_sink (H.free.mono_set ZV) Zne (by omega)
    obtain ⟨zL, zC⟩ := mem_sdiff.mp zZ
    have zV := H.sub 3 zL
    have offC : ∀ y ∈ outN D V z, y ∉ C := by
      intro y yo yC
      obtain ⟨x, xL, d, dle, wk⟩ := reachC y yC (L 2) L2C (q - 2) (by omega) (by omega)
      have cyc := (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk).snoc zV
        (mem_outN.mp ((complete x xL).1 zZ)).2
      exact H.free z _ (by omega) (by omega) cyc
    have noL1 : ∀ y ∈ outN D V z, y ∉ L 1 := by
      intro y yo yL
      set S := (L 1).filter (fun x => ∀ v ∈ outN D V x, v ∉ L 2) with hS
      have get : ∃ m t v, m + 3 ≤ q ∧ Walk D V y t m ∧ v ∈ outN D V t ∧ v ∈ L 2 := by
        by_cases yS : y ∈ S
        · have SV : S ⊆ V := (filter_subset _ _).trans (H.sub 1)
          have Sq : S.card ≤ q := (card_le_card (filter_subset _ _)).trans w1
          obtain ⟨s, sS, ssink, m, mle, ws⟩ := sink_reach H.free S SV Sq y yS
          obtain ⟨sL, sno⟩ := mem_filter.mp sS
          have sout : outN D V s ⊆ L 1 \ S := by
            intro x xo
            obtain ⟨j, jle, xj⟩ := H.step 1 le_rfl (by omega) s sL x xo
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
            · exact absurd xj (H.noRoot le_rfl (by omega) sL xo)
            · exact mem_sdiff.mpr ⟨xj, fun xS => ssink x xS (mem_outN.mp xo).2⟩
            · exact absurd xj (sno x xo)
          have cs := card_le_card sout
          have qs := H.quota 1 le_rfl (by omega) s sL
          have sp : (L 1 \ S).card + S.card = (L 1).card := card_sdiff_add_card_eq_card (filter_subset _ _)
          obtain ⟨t, tO⟩ := card_pos.mp (show 0 < (outN D V s).card by omega)
          obtain ⟨tL, tS⟩ := mem_sdiff.mp (sout tO)
          have : ¬ ∀ v ∈ outN D V t, v ∉ L 2 := fun h => tS (mem_filter.mpr ⟨tL, h⟩)
          push Not at this
          obtain ⟨v, vo, vL⟩ := this
          exact ⟨m + 1, t, v, by omega, (ws.mono SV).snoc (mem_outN.mp tO).1 (mem_outN.mp tO).2, vo, vL⟩
        · have : ¬ ∀ v ∈ outN D V y, v ∉ L 2 := fun h => yS (mem_filter.mpr ⟨yL, h⟩)
          push Not at this
          obtain ⟨v, vo, vL⟩ := this
          exact ⟨0, y, v, by omega, .refl y, vo, vL⟩
      obtain ⟨m, t, v, mq, wk, vo, vL⟩ := get
      have cyc := ((Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk).snoc (mem_outN.mp vo).1
        (mem_outN.mp vo).2).snoc zV (mem_outN.mp ((complete v vL).1 zZ)).2
      exact H.free z _ (by omega) (by omega) cyc
    have zheads : outN D V z ⊆ L 4 \ C := by
      intro y yo
      obtain ⟨j, jle, yj⟩ := H.step 3 (by omega) k3 z zL y yo
      have yC := offC y yo
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · exact absurd yj (H.noRoot (by omega) k3 zL yo)
      · exact absurd yj (noL1 y yo)
      · exfalso
        have back := mem_outN.mp ((complete y yj).1 zZ)
        exact H.free z 2 (by omega) (by omega)
          (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (Walk.step zV back.2 (.refl z)))
      · exact absurd (mem_outN.mp yo).2 (zsink y (mem_sdiff.mpr ⟨yj, yC⟩))
      · exact mem_sdiff.mpr ⟨yj, yC⟩
    rcases (show k = 3 ∨ 4 ≤ k by omega) with e | k4
    · subst e
      exact hz' z zL (zheads.trans sdiff_subset)
    have e4 := eqs 4 (mem_Ioc.mpr ⟨by omega, k4⟩)
    have c6 := card_le_card zheads
    have c7 := card_inter_add_card_sdiff (L 4) C
    rw [inter_comm] at c7
    have qz := H.quota 3 (by omega) k3 z zL
    omega
  · ------------------------------------------------------------------ b = 1
    rw [hb1] at c3 c4 c5 cross
    have hsum : ∑ ℓ ∈ Ioc 1 k, (C ∩ L ℓ).card + ∑ ℓ ∈ Ioc 1 k, (((L ℓ).card + 1 - r) - (C ∩ L ℓ).card) =
        ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl (fun ℓ hl => by have := cross ℓ (mem_Ioc.mp hl).1 (mem_Ioc.mp hl).2; omega)
    have pair : ∀ a a', 2 ≤ a → a < a' → a' ≤ k →
        (((L a).card + 1 - r) - (C ∩ L a).card) + (((L a').card + 1 - r) - (C ∩ L a').card) ≤
          ∑ ℓ ∈ Ioc 1 k, (((L ℓ).card + 1 - r) - (C ∩ L ℓ).card) := by
      intro a a' a2 aa a'k
      have h := sum_le_sum_of_subset_of_nonneg (f := fun ℓ => ((L ℓ).card + 1 - r) - (C ∩ L ℓ).card)
        (s := {a, a'}) (t := Ioc 1 k) (by
          intro x hx
          rcases mem_insert.mp hx with rfl | h
          · rw [mem_Ioc]; omega
          · rw [mem_singleton.mp h, mem_Ioc]; omega) (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair (by omega)] at h
      exact h
    have p23 := pair 2 3 le_rfl (by omega) k3
    have c3' := cross 3 (by omega) k3
    have c2' := cross 2 (by omega) (by omega)
    have sp1 := card_inter_add_card_sdiff (L 1) C
    rw [inter_comm] at sp1
    have sp2 := card_inter_add_card_sdiff (L 2) C
    rw [inter_comm] at sp2
    have sp3 := card_inter_add_card_sdiff (L 3) C
    rw [inter_comm] at sp3
    have q3 : 3 ≤ q := by omega
    have ZV12 : (L 1 ∪ L 2) \ C ⊆ V := sdiff_subset.trans (union_subset (H.sub 1) (H.sub 2))
    have head1 : ∀ v ∈ L 1, ∀ x ∈ outN D V v, x ∈ L 1 ∨ x ∈ L 2 := by
      intro v vL x xo
      obtain ⟨j, jle, xj⟩ := H.step 1 le_rfl (by omega) v vL x xo
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact absurd xj (H.noRoot le_rfl (by omega) vL xo)
      · exact Or.inl xj
      · exact Or.inr xj
    by_cases t3 : (L 3).card + 1 - r ≤ (C ∩ L 3).card
    · ---------------------------------------------------------------- layer 3 tight: miss-one
      have d12 : Disjoint (L 1 \ C) (L 2 \ C) :=
        disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset (H.disj 1 2 (by omega)))
      have Zcard : ((L 1 ∪ L 2) \ C).card = (L 1 \ C).card + (L 2 \ C).card := by
        rw [union_sdiff_distrib, card_union_of_disjoint d12]
      have AC : L 1 ∩ C ⊆ C := inter_subset_right
      have Acard : (L 1 ∩ C).card = (C ∩ L 1).card := by rw [inter_comm]
      obtain ⟨z, zZ, zY⟩ := missOne (Y := L 3 \ C) H.free ZV12 AC q3 gq reachC
        (by
          intro x xA
          obtain ⟨xL, xC⟩ := mem_inter.mp xA
          obtain ⟨i, im, hi⟩ := mem_image.mp xC
          have ig := mem_range.mp im
          set N := outN D V x with hN
          have sub : N ⊆ (Icc 1 (g - q)).image (fun e => F (i + e)) ∪ (N ∩ ((L 1 ∪ L 2) \ C)) := by
            intro y yN
            by_cases yC : y ∈ C
            · obtain ⟨e, e1', e2', ey⟩ := chord i ig y yC (by rw [hi]; exact (mem_outN.mp yN).2)
              exact mem_union_left _ (mem_image.mpr ⟨e, mem_Icc.mpr ⟨e1', e2'⟩, ey⟩)
            · refine mem_union_right _ (mem_inter.mpr ⟨yN, mem_sdiff.mpr ⟨?_, yC⟩⟩)
              rcases head1 x xL y yN with h | h
              · exact mem_union_left _ h
              · exact mem_union_right _ h
          have c1 := (card_le_card sub).trans (card_union_le _ _)
          have c2 := (card_image_le (s := Icc 1 (g - q)) (f := fun e => F (i + e)))
          rw [Nat.card_Icc] at c2
          have qx : r ≤ N.card := H.quota 1 le_rfl (by omega) x xL
          have sp := card_sdiff_add_card_inter ((L 1 ∪ L 2) \ C) N
          rw [inter_comm] at sp
          omega)
        (by
          intro z zZ y yo
          obtain ⟨zL12, zC⟩ := mem_sdiff.mp zZ
          by_cases yC : y ∈ C
          · exact mem_union_left _ (mem_union_left _ yC)
          have hy : y ∈ L 1 ∨ y ∈ L 2 ∨ y ∈ L 3 := by
            rcases mem_union.mp zL12 with h | h
            · rcases head1 z h y yo with h' | h'
              · exact Or.inl h'
              · exact Or.inr (Or.inl h')
            · obtain ⟨j, jle, yj⟩ := H.step 2 (by omega) (by omega) z h y yo
              rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
              · exact absurd yj (H.noRoot (by omega) (by omega) h yo)
              · exact Or.inl yj
              · exact Or.inr (Or.inl yj)
              · exact Or.inr (Or.inr yj)
          rcases hy with h | h | h
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_left _ h, yC⟩))
          · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_union_right _ h, yC⟩))
          · exact mem_union_right _ (mem_sdiff.mpr ⟨h, yC⟩))
        (by omega) (by omega) (by omega)
      obtain ⟨zL12, -⟩ := mem_sdiff.mp zZ
      have qz : r ≤ (outN D V z).card := by
        rcases mem_union.mp zL12 with h | h
        · exact H.quota 1 le_rfl (by omega) z h
        · exact H.quota 2 (by omega) (by omega) z h
      have := card_le_card zY
      omega
    · ---------------------------------------------------------------- one unit of slack at layer 3
      have hg : g = q + 1 := by omega
      have hC1 : (C ∩ L 1).card = (L 1).card := by omega
      have L1C : L 1 ⊆ C := by
        have := eq_of_subset_of_card_le (inter_subset_right (s₁ := C) (s₂ := L 1)) (by omega)
        intro x xL; rw [← this] at xL; exact (mem_inter.mp xL).1
      set Z := L 2 \ C with hZ
      set Z3 := L 3 \ C with hZ3
      have Z3c : Z3.card = r := by omega
      have complete : ∀ v ∈ L 1, Z ⊆ outN D V v ∧ r ≤ Z.card + 1 := by
        intro v vL
        obtain ⟨i, im, hi⟩ := mem_image.mp (L1C vL)
        have ig := mem_range.mp im
        set N := outN D V v with hN
        have sub : N ⊆ insert (F (i + 1)) (N ∩ Z) := by
          intro x xN
          by_cases xs : x = F (i + 1)
          · exact mem_insert.mpr (Or.inl xs)
          · have xC : x ∉ C := by
              intro xC
              obtain ⟨e, e1', e2', ex⟩ := chord i ig x xC (by rw [hi]; exact (mem_outN.mp xN).2)
              obtain rfl : e = 1 := by omega
              exact xs ex.symm
            rcases head1 v vL x xN with h | h
            · exact absurd (L1C h) xC
            · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨xN, mem_sdiff.mpr ⟨h, xC⟩⟩))
        have := (card_le_card sub).trans (card_insert_le _ _)
        have qv : r ≤ N.card := H.quota 1 le_rfl (by omega) v vL
        have iz := card_le_card (inter_subset_right (s₁ := N) (s₂ := Z))
        have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := N) (s₂ := Z)) (by omega)
        refine ⟨fun z zZ => ?_, by omega⟩
        rw [← eq] at zZ; exact (mem_inter.mp zZ).1
      have ZV : Z ⊆ V := sdiff_subset.trans (H.sub 2)
      have Z3V : Z3 ⊆ V := sdiff_subset.trans (H.sub 3)
      have offC2 : ∀ z ∈ Z, ∀ y ∈ outN D V z, y ∉ C := by
        intro z zZ y yo yC
        obtain ⟨x, xL, d, dle, wk⟩ := reachC y yC (L 1) L1C (q - 2) (by omega) (by omega)
        have cyc := (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk).snoc (ZV zZ)
          (mem_outN.mp ((complete x xL).1 zZ)).2
        exact H.free z _ (by omega) (by omega) cyc
      have heads2 : ∀ z ∈ Z, outN D V z ⊆ Z ∪ Z3 := by
        intro z zZ y yo
        have zL := (mem_sdiff.mp zZ).1
        have yC := offC2 z zZ y yo
        obtain ⟨j, jle, yj⟩ := H.step 2 (by omega) (by omega) z zL y yo
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
        · exact absurd yj (H.noRoot (by omega) (by omega) zL yo)
        · exact absurd (L1C yj) yC
        · exact mem_union_left _ (mem_sdiff.mpr ⟨yj, yC⟩)
        · exact mem_union_right _ (mem_sdiff.mpr ⟨yj, yC⟩)
      have sinkFull : ∀ s ∈ Z, (∀ y ∈ Z, ¬ D s y = true) → Z3 ⊆ outN D V s := by
        intro s sZ ssink
        have sub : outN D V s ⊆ Z3 := by
          intro y yo
          rcases mem_union.mp (heads2 s sZ yo) with h | h
          · exact absurd (mem_outN.mp yo).2 (ssink y h)
          · exact h
        have qs := H.quota 2 (by omega) (by omega) s (mem_sdiff.mp sZ).1
        have := eq_of_subset_of_card_le sub (by omega)
        rw [this]
      obtain ⟨v0, v0L⟩ := card_pos.mp (show 0 < (L 1).card by omega)
      have Zc : Z.card + 1 = r := by
        have := (complete v0 v0L).2
        omega
      obtain ⟨s0, s0Z, s0sink⟩ := exists_sink (H.free.mono_set ZV) (card_pos.mp (by omega)) (by omega)
      obtain ⟨z3, z3Z, z3sink⟩ := exists_sink (H.free.mono_set Z3V) (card_pos.mp (by omega)) (by omega)
      obtain ⟨z3L, z3C⟩ := mem_sdiff.mp z3Z
      have z3V := H.sub 3 z3L
      have zheads : outN D V z3 ⊆ L 4 \ C := by
        intro y yo
        have yV := (mem_outN.mp yo).1
        have zy := (mem_outN.mp yo).2
        by_cases yC : y ∈ C
        · exfalso
          obtain ⟨x, xL, d, dle, wk⟩ := reachC y yC (L 1) L1C (q - 3) (by omega) (by omega)
          have xs := mem_outN.mp ((complete x xL).1 s0Z)
          have sz := mem_outN.mp (sinkFull s0 s0Z s0sink z3Z)
          have cyc := ((Walk.step yV zy wk).snoc xs.1 xs.2).snoc sz.1 sz.2
          exact H.free z3 _ (by omega) (by omega) cyc
        obtain ⟨j, jle, yj⟩ := H.step 3 (by omega) k3 z3 z3L y yo
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · exact absurd yj (H.noRoot (by omega) k3 z3L yo)
        · exact absurd (L1C yj) yC
        · exfalso
          have yZ : y ∈ Z := mem_sdiff.mpr ⟨yj, yC⟩
          obtain ⟨s, sZ, ssink, m, mle, ws⟩ := sink_reach H.free Z ZV (by omega) y yZ
          have sz := mem_outN.mp (sinkFull s sZ ssink z3Z)
          have cyc := (Walk.step yV zy (ws.mono ZV)).snoc sz.1 sz.2
          exact H.free z3 _ (by omega) (by omega) cyc
        · exact absurd zy (z3sink y (mem_sdiff.mpr ⟨yj, yC⟩))
        · exact mem_sdiff.mpr ⟨yj, yC⟩
      rcases (show k = 3 ∨ 4 ≤ k by omega) with e | k4
      · subst e
        exact hz' z3 z3L (zheads.trans sdiff_subset)
      have p34 := pair 3 4 (by omega) (by omega) k4
      have c4' := cross 4 (by omega) k4
      have c6 := card_le_card zheads
      have c7 := card_inter_add_card_sdiff (L 4) C
      rw [inter_comm] at c7
      have qz := H.quota 3 (by omega) k3 z3 z3L
      omega

end LP

/-- **CV-S, best of the engines (relaxed cycle budgets).** The two alternatives of `cvS_best`, or the relaxed
cycle budgets of `LP.cvS_cycle_gen2`. -/
theorem cvS_best2 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) (ne : (L k).Nonempty)
    (h : ((∃ C : ℕ, (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r ∧
          (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1)) ∧
          (∀ P, 4 ≤ P → P ≤ k - 1 → r < (L P).card →
            suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q)) ∨
        ((L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 1 ∧
          ∀ b, 2 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q)) ∨
        (3 ≤ k ∧ 8 ≤ (L 1).card ∧ 3 ≤ (L 2).card ∧ (L 1).card + 3 ≤ q + r ∧
          (L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 2 ∧
          (L 2).card + ∑ ℓ ∈ Ioc 2 k, ((L ℓ).card + 1 - r) ≤ q + 1 ∧
          ∀ b, 3 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  rcases h with h | ⟨k3, l8, l2, e1, b1, b2, b3⟩
  · exact cvS_best H ne h
  · have k2 := H.k2
    exact LP.cvS_cycle_gen2 H.toLP ne k3 (H.lo 1 le_rfl (by omega))
      (by have := H.width_le (j := 1) le_rfl (by omega); omega) l8 l2 e1 b1 b2 b3

#print axioms LP.cvS_cycle_gen2
#print axioms cvS_best2

end LeanCH.BR.ClaudeLawS16

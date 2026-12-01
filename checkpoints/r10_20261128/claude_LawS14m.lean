import checkpoints.r10_20261128.claude_LawS13m
-- claude: module-path copy of claude_LawS14.lean (the original imports bare oleans).

/-!
# Law S, part 16 (claude, 3 Dec): the range-free top step `cvS_cycle` (layered shortest cycle at the top).

`LP` is `GP` without the width conditions (`lo`, `budget`, `narrow`): any layer widths, narrow prefix
layers allowed. With `f ℓ = |L ℓ| + 1 - r` (natural subtraction, i.e. `max 0 (e_ℓ + 1)`):

`LP.cvS_cycle_gen`: if no vertex of `L k` is clean, run the shortest-cycle engine on `W = L 1 ∪ … ∪ L k` in
`H = D` minus one-layer-up arcs from non-clean vertices. A shortest `H`-cycle `C` with lowest layer `b` meets
`L b` in `≤ |L b|` and `L ℓ` (`ℓ > b`) in `≤ f ℓ` vertices (a layer narrower than `r` cannot be entered from
below at all). So `|C| ≤ |L b| + ∑_{b<ℓ≤k} f ℓ`, which contradicts `q`-freeness under
* `bud`  : `|L b| + ∑_{b<ℓ≤k} f ℓ ≤ q` for `2 ≤ b ≤ k`;
* `bud1` : `|L 1| + ∑_{1<ℓ≤k} f ℓ ≤ q + 1` (one more than the plain count): the tight case `|C| = q + 1`,
  `b = 1` is excluded by the chordless-cycle argument (`L 1 ⊆ C`, `L 1` complete to `Z = L 2 \ C`,
  `|Z| = r - 1`, a sink of `Z` has its `≥ r` heads in `L 3 \ C`, of size `≤ r - 1`; for `k = 2` it is clean).

`cvS_cycle_top` (GP): `E + r + (k-2) + f k ≤ q + 1`. `cvS_cycle` (GP): `E + r + (k-1) ≤ q + 1`.
No range condition, no closures.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS14
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10

/-- BFS layers with no width conditions: `GP` minus `lo`, `budget`, `narrow`. -/
structure LP (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r k u : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  r3 : 3 ≤ r
  kq : k + 1 ≤ q
  k2 : 2 ≤ k
  depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i
  quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card
  step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ j, j ≤ i + 1 ∧ x ∈ L j
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)

theorem _root_.LeanCH.BR.ClaudeLawS6.GP.toLP {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) : LP D V L q r k u :=
  ⟨H.free, H.sub, H.r3, H.kq, H.k2, H.depth, H.quota, H.step, H.disj⟩

namespace LP
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem uniq (H : LP D V L q r k u) {i j x : ℕ} (xi : x ∈ L i) (xj : x ∈ L j) : i = j := by
  by_contra h; exact disjoint_left.mp (H.disj i j h) xi xj

theorem noRoot (H : LP D V L q r k u) {i v y : ℕ} (i1 : 1 ≤ i) (ik : i ≤ k) (vm : v ∈ L i)
    (ym : y ∈ outN D V v) : y ∉ L 0 := by
  intro y0
  have e := BRq3.walk_zero (H.depth 0 (by omega) y y0)
  have wk := H.depth i ik v vm
  rw [e] at wk
  have := H.kq
  exact H.free y (i+1) (by omega) (by omega) (wk.snoc (mem_outN.mp ym).1 (mem_outN.mp ym).2)

/-- **Range-free top step, general widths.** -/
theorem cvS_cycle_gen (H : LP D V L q r k u) (ne : (L k).Nonempty)
    (l1 : r ≤ (L 1).card) (w1 : (L 1).card ≤ q)
    (bud1 : (L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 1)
    (bud : ∀ b, 2 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q) :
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
  let Hd : CH.Digraph := fun a b => D a b && (if up a b then decide (cl a) else true)
  have hs : ∀ a b, Hd a b = true → D a b = true := fun a b h => ((Bool.and_eq_true _ _).mp h).1
  have Hup : ∀ a b, up a b → Hd a b = true → cl a := by
    intro a b hu h
    have h2 := ((Bool.and_eq_true _ _).mp h).2
    simp only [hu, ↓reduceIte] at h2
    exact of_decide_eq_true h2
  have HD : ∀ a b, D a b = true → (up a b → cl a) → Hd a b = true := by
    intro a b hab hc
    by_cases hu : up a b
    · have := hc hu
      simp [Hd, hu, hab, this]
    · simp [Hd, hu, hab]
  have notup : ∀ a b ℓ j, a ∈ L ℓ → b ∈ L j → j ≤ ℓ → ¬ up a b := by
    rintro a b ℓ j aL bL jl ⟨m, am, bm⟩
    have := H.uniq aL am; subst this
    have := H.uniq bL bm; omega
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
    by_cases c : outN D V v ⊆ L (ℓ+1)
    · have clv : cl v := ⟨ℓ, vL, c⟩
      rcases (show ℓ + 1 ≤ k ∨ ℓ = k by omega) with h1 | h1
      · obtain ⟨z, zo⟩ := card_pos.mp (show 0 < (outN D V v).card by
          have := H.quota ℓ l1' lk v vL; omega)
        exact ⟨z, inW (by omega) h1 (c zo), HD v z (mem_outN.mp zo).2 (fun _ => clv)⟩
      · rw [h1] at vL c; exact absurd c (hz' v vL)
    · obtain ⟨x, xo, xn⟩ := not_subset.mp c
      obtain ⟨j, jle, xj⟩ := H.step ℓ l1' lk v vL x xo
      have j0 : j ≠ 0 := by
        rintro rfl; exact H.noRoot l1' lk vL xo xj
      have jl : j ≤ ℓ := by
        by_contra h'
        have e : j = ℓ + 1 := by omega
        rw [e] at xj; exact xn xj
      exact ⟨x, inW (by omega) (by omega) xj, HD v x (mem_outN.mp xo).2 (fun hu => absurd hu (notup v x ℓ j vL xj jl))⟩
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
  -- the lowest layer `b` met by the cycle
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
  -- crossing bound for layers above `b` (natural subtraction: narrow layers are never entered)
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
    have Fi1 : F (i + 1) = F (i' + 1) := Fmod1 i'
    set S := outN D V (F i) with hS
    have Sr : r ≤ S.card := by rw [hS, Fi]; exact H.quota ℓ3 l1'' (by omega) _ prev
    have SL : S ⊆ L ℓ := by rw [hS, Fi]; exact clo
    have one : S ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wS, wC⟩ := mem_inter.mp wm
      obtain ⟨jj2, jm, rfl⟩ := mem_image.mp wC
      have hd : Hd (F i) (F jj2) = true := HD _ _ (mem_outN.mp wS).2 (fun _ => ⟨ℓ3, by rw [Fi]; exact prev, by rw [Fi]; rw [e2]; exact clo⟩)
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
  rcases (show 2 ≤ b ∨ b = 1 by omega) with b2 | hb1
  · have := bud b b2 bk; omega
  -- the tight case: lowest layer `1`, `|C| = q + 1`
  rw [hb1] at c3 c4 c5 cross
  have hg : g = q + 1 := by omega
  have hC1 : (C ∩ L 1).card = (L 1).card := by omega
  have eqs : ∀ ℓ ∈ Ioc 1 k, (C ∩ L ℓ).card = (L ℓ).card + 1 - r :=
    (sum_eq_sum_iff_of_le (fun ℓ hl => cross ℓ (mem_Ioc.mp hl).1 (mem_Ioc.mp hl).2)).mp (by omega)
  have chordD : ∀ i, i < g → ∀ x ∈ C, D (F i) x = true → x = F (i + 1) := by
    intro i ig x xC arc
    obtain ⟨j, jm, rfl⟩ := mem_image.mp xC
    have jg := mem_range.mp jm
    obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
      by_cases h : i < j
      · exact ⟨j, h, by omega, rfl⟩
      · exact ⟨j + g, by omega, by omega, per j⟩
    rcases (show j' = i + 1 ∨ i + 2 ≤ j' by omega) with h | h
    · rw [← e, h]
    · exfalso
      have back := F_walk arcF j' (i + g - j')
      rw [show j' + (i + g - j') = i + g by omega, per i] at back
      have cl := (walk_dsub hs (back.mono WV)).snoc (WV (memF j)) arc
      rw [← e] at cl
      exact H.free _ _ (by omega) (by omega) cl
  have L1C : L 1 ⊆ C := by
    have := eq_of_subset_of_card_le (inter_subset_right (s₁ := C) (s₂ := L 1)) (by omega)
    intro x xL; rw [← this] at xL; exact (mem_inter.mp xL).1
  have Zle : (L 2 \ C).card + 1 ≤ r := by
    have e2 := eqs 2 (mem_Ioc.mpr ⟨by omega, k2⟩)
    have := card_inter_add_card_sdiff (L 2) C
    rw [inter_comm] at this
    omega
  set Z := L 2 \ C with hZ
  have head1 : ∀ v ∈ L 1, ∀ x ∈ outN D V v, x ∈ L 1 ∨ x ∈ L 2 := by
    intro v vL x xo
    obtain ⟨j, jle, xj⟩ := H.step 1 le_rfl (by omega) v vL x xo
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact absurd xj (H.noRoot le_rfl (by omega) vL xo)
    · exact Or.inl xj
    · exact Or.inr xj
  have complete : ∀ v ∈ L 1, Z ⊆ outN D V v ∧ r ≤ Z.card + 1 := by
    intro v vL
    obtain ⟨i, im, hi⟩ := mem_image.mp (L1C vL)
    have ig := mem_range.mp im
    set N := outN D V v with hN
    have sub : N ⊆ insert (F (i + 1)) (N ∩ Z) := by
      intro x xN
      by_cases xs : x = F (i + 1)
      · exact mem_insert.mpr (Or.inl xs)
      · have xC : x ∉ C := fun xC => xs (chordD i ig x xC (by rw [hi]; exact (mem_outN.mp xN).2))
        rcases head1 v vL x xN with h | h
        · exact absurd (L1C h) xC
        · exact mem_insert.mpr (Or.inr (mem_inter.mpr ⟨xN, mem_sdiff.mpr ⟨h, xC⟩⟩))
    have := (card_le_card sub).trans (card_insert_le _ _)
    have qv : r ≤ N.card := H.quota 1 le_rfl (by omega) v vL
    have iz := card_le_card (inter_subset_right (s₁ := N) (s₂ := Z))
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := N) (s₂ := Z)) (by omega)
    refine ⟨fun z zZ => ?_, by omega⟩
    rw [← eq] at zZ; exact (mem_inter.mp zZ).1
  obtain ⟨v0, v0L⟩ := card_pos.mp (show 0 < (L 1).card by omega)
  have Zc : Z.card + 1 = r := by have := (complete v0 v0L).2; omega
  have Zne : Z.Nonempty := card_pos.mp (by omega)
  have ZV : Z ⊆ V := sdiff_subset.trans (H.sub 2)
  obtain ⟨z, zZ, zsink⟩ := exists_sink (H.free.mono_set ZV) Zne (by omega)
  obtain ⟨zL, zC⟩ := mem_sdiff.mp zZ
  have zV := H.sub 2 zL
  have offC : ∀ y ∈ outN D V z, y ∉ C := by
    intro y yo yC
    obtain ⟨j0, j0m, rfl⟩ := mem_image.mp yC
    have j0g := mem_range.mp j0m
    obtain ⟨d, dle, dL⟩ : ∃ d, d ≤ g - r ∧ F (j0 + d) ∈ L 1 := by
      by_contra hno2
      push Not at hno2
      have inj : Set.InjOn (fun d => F (j0 + d)) (range (g - r + 1) : Set ℕ) := by
        intro a am b' bm e
        have am' := mem_range.mp am; have bm' := mem_range.mp bm
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · exact F_inj arcF minw (show j0 + a < j0 + b' by omega) (by omega) e
        · exact F_inj arcF minw (show j0 + b' < j0 + a by omega) (by omega) e.symm
      have im : (range (g - r + 1)).image (fun d => F (j0 + d)) ⊆ C \ L 1 := by
        intro w wm
        obtain ⟨d, dm, rfl⟩ := mem_image.mp wm
        refine mem_sdiff.mpr ⟨?_, hno2 d (by have := mem_range.mp dm; omega)⟩
        rw [← Fmod]; exact mem_image.mpr ⟨_, mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩
      have c1 := card_le_card im
      rw [card_image_of_injOn inj, card_range] at c1
      have := card_inter_add_card_sdiff C (L 1)
      omega
    have wk := walk_dsub hs ((F_walk arcF j0 d).mono WV)
    have cyc := (Walk.step (WV (memF j0)) (mem_outN.mp yo).2 wk).snoc zV (mem_outN.mp ((complete _ dL).1 zZ)).2
    exact H.free z _ (by omega) (by omega) cyc
  have Nsub : outN D V z ⊆ L 3 \ C := by
    intro y yo
    obtain ⟨j, jle, yj⟩ := H.step 2 (by omega) k2 z zL y yo
    have yC := offC y yo
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
    · exact absurd yj (H.noRoot (by omega) k2 zL yo)
    · exfalso
      have back := mem_outN.mp ((complete y yj).1 zZ)
      exact H.free z 2 (by omega) (by omega)
        (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (Walk.step zV back.2 (.refl z)))
    · exact absurd (mem_outN.mp yo).2 (zsink y (mem_sdiff.mpr ⟨yj, yC⟩))
    · exact mem_sdiff.mpr ⟨yj, yC⟩
  rcases (show k = 2 ∨ 3 ≤ k by omega) with e | k3
  · -- `z` is a clean vertex of the top layer
    rw [e] at hz'
    exact hz' z (by rw [← e] at zL ⊢; exact zL) (Nsub.trans sdiff_subset)
  have e3 := eqs 3 (mem_Ioc.mpr ⟨by omega, k3⟩)
  have c6 := card_le_card Nsub
  have c7 := card_inter_add_card_sdiff (L 3) C
  rw [inter_comm] at c7
  have qz := H.quota 2 (by omega) k2 z zL
  omega

end LP

/-- Excess bookkeeping: the cycle budget at lowest layer `b` against the prefix excess. -/
theorem _root_.LeanCH.BR.ClaudeLawS6.GP.sum_top {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) {b : ℕ} (b1 : 1 ≤ b) (bk : b ≤ k - 1) :
    ((L b).card : ℤ) + ((∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) : ℕ) : ℤ) ≤
      r + suffixExcess L r 0 k + ((k - 1 - b : ℕ) : ℤ) + (((L k).card + 1 - r : ℕ) : ℤ) := by
  have k2 := H.k2
  have e : ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) = ∑ ℓ ∈ Ioc b (k-1), ((L ℓ).card + 1 - r) + ((L k).card + 1 - r) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [sum_Ioc_succ_top bk, show k - 1 + 1 = k by omega]
  have e2 : ((∑ ℓ ∈ Ioc b (k-1), ((L ℓ).card + 1 - r) : ℕ) : ℤ) =
      ∑ ℓ ∈ Ioc b (k-1), (((L ℓ).card : ℤ) - r) + ((k - 1 - b : ℕ) : ℤ) := by
    push_cast
    rw [show ((k - 1 - b : ℕ) : ℤ) = ∑ ℓ ∈ Ioc b (k-1), (1 : ℤ) by simp, ← sum_add_distrib]
    refine sum_congr rfl (fun ℓ hl => ?_)
    rw [mem_Ioc] at hl
    have := H.lo ℓ (by omega) hl.2
    omega
  have e3 : ((L b).card : ℤ) - r + ∑ ℓ ∈ Ioc b (k-1), (((L ℓ).card : ℤ) - r) ≤ suffixExcess L r 0 k := by
    unfold suffixExcess
    rw [← sum_insert (f := fun m => ((L m).card : ℤ) - (r : ℤ)) left_notMem_Ioc, Ioc_insert_left bk]
    refine sum_le_sum_of_subset_of_nonneg (fun i hi => by rw [mem_Icc] at hi ⊢; omega) ?_
    intro i hi _
    rw [mem_Icc] at hi
    have := H.lo i (by omega) (by omega)
    omega
  rw [e]; push_cast; push_cast at e2; omega

end LeanCH.BR.ClaudeLawS14

namespace LeanCH.BR.ClaudeLawS14
open LeanCH.BR.ClaudeLawS6
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar

/-- **CV-S at the top, range-free (refined).** `GP` and `E + r + (k-2) + (|L k| + 1 - r) ≤ q + 1`. -/
theorem cvS_cycle_top {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) (ne : (L k).Nonempty)
    (bud : suffixExcess L r 0 k + (r : ℤ) + ((k - 2 : ℕ) : ℤ) + (((L k).card + 1 - r : ℕ) : ℤ) ≤ q + 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have k2 := H.k2
  have E0 := H.suffix_nonneg (m := 0) (t := k) le_rfl
  have nar := H.narrow
  have bg := H.budget
  have w1 := H.width_le (j := 1) le_rfl (by omega)
  refine H.toLP.cvS_cycle_gen ne (H.lo 1 le_rfl (by omega)) (by omega) ?_ ?_
  · have := H.sum_top (b := 1) le_rfl (by omega)
    omega
  · intro b b2 bk
    rcases (show b ≤ k - 1 ∨ b = k by omega) with h | h
    · have := H.sum_top (b := b) (by omega) h
      omega
    · rw [h, Ioc_self, sum_empty]; omega

/-- **CV-S at the top, range-free.** `GP` and `E + r + (k-1) ≤ q + 1`. -/
theorem cvS_cycle {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) (ne : (L k).Nonempty)
    (bud : suffixExcess L r 0 k + (r : ℤ) + ((k - 1 : ℕ) : ℤ) ≤ q + 1) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have k2 := H.k2
  have nar := H.narrow
  exact cvS_cycle_top H ne (by omega)

/-- **CV-S, best of both engines.** Either the far-engine conditions of `cvS_layered3` (some `C` with the
range condition, `big`, and the depth budget at wide `P ≥ 4`), or the cycle budgets of `LP.cvS_cycle_gen`. -/
theorem cvS_best {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : GP D V L q r k u) (ne : (L k).Nonempty)
    (h : (∃ C : ℕ, (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r ∧
          (∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1)) ∧
          (∀ P, 4 ≤ P → P ≤ k - 1 → r < (L P).card →
            suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q)) ∨
        ((L 1).card + ∑ ℓ ∈ Ioc 1 k, ((L ℓ).card + 1 - r) ≤ q + 1 ∧
          ∀ b, 2 ≤ b → b ≤ k → (L b).card + ∑ ℓ ∈ Ioc b k, ((L ℓ).card + 1 - r) ≤ q)) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  rcases h with ⟨C, rng, big, deep⟩ | ⟨b1, b2⟩
  · exact LeanCH.BR.ClaudeLawS13.cvS_layered3 H rng big deep ne
  · have k2 := H.k2
    exact H.toLP.cvS_cycle_gen ne (H.lo 1 le_rfl (by omega))
      (by have := H.width_le (j := 1) le_rfl (by omega); omega) b1 b2

#print axioms cvS_best
#print axioms LP.cvS_cycle_gen
#print axioms cvS_cycle_top
#print axioms cvS_cycle
end LeanCH.BR.ClaudeLawS14

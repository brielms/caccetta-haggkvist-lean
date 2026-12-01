import checkpoints.r10_20261128.claude_LawS18m

/-!
# Law S, part 22 (claude, 30 Nov): window tail floor without depth term, height two.

* `Tl_window1`: `Tl_window` with depth term `P - bot - 1` instead of `P - bot` (any `P ≥ bot + 2`).
  Proof: the shortest `Hd`-cycle `C` of `Tl_window` has `g = q + 1` and every count tight, so `L bot ⊆ C`,
  `|L ℓ \ C| = r - 1` for `ℓ > bot`, and `C` is chordless in `D`. Each `a ∈ L bot` is then complete to
  `R = L (bot+1) \ C`; a sink `z` of `R` has no head in `L bot` (2-cycle), none in `R`, and at most `r - 1`
  in `L (bot+2) \ C`, so a head `y ∈ C`; `y` reaches `L bot` along `C` in `≤ q - 2` steps (`|L bot| ≥ 3`):
  a closed walk of length `≤ q` through `z`.
* `Tl_wtf2`: WTF at height two (`P = bot + 2`, budget `Σ_{[bot,P]} e + r + 1 ≤ q`).
* `Tl_three`: GP budget, window `[P-2, P]` closed below ⇒ clean core vertex of `L (P-1)` missing `Tl P`.
  (For height `≥ 3` WTF is false without BFS predecessors: abstract window `(3,6) [3,3,3,5]`, lsw/sat15.)
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10
  LeanCH.BR.ClaudeLawS14 LeanCH.BR.ClaudeLawS17 LeanCH.BR.ClaudeLawS18
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Window closure bound, depth term reduced by one.** For `P = bot + 2` this is the window tail floor with no depth term. -/
theorem Tl_window1 (H : GP D V L q r k u) {bot P : ℕ} (a1 : 1 ≤ bot) (hP : bot + 2 ≤ P) (Pk : P ≤ k - 1)
    (nolow : ∀ ℓ, bot ≤ ℓ → ℓ ≤ P → ∀ v ∈ L ℓ, ∀ x ∈ outN D V v, ∀ j, j < bot → x ∉ L j)
    (bud : ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + (r : ℤ) + ((P - bot - 1 : ℕ) : ℤ) ≤ q) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
  have aP : bot < P := by omega
  have P2 : 2 ≤ P := by omega
  have ja : ∀ ℓ v w j, bot ≤ ℓ → ℓ ≤ P → v ∈ L ℓ → w ∈ outN D V v → w ∈ L j → bot ≤ j :=
    fun ℓ v w j h1 h2 vL wo wj => by by_contra h; exact nolow ℓ h1 h2 v vL w wo j (by omega) wj
  have r3 := H.r3; have kq := H.kq
  by_contra hno
  have hit : ∀ σ ∈ L (P-1), outN D V σ ⊆ L P → ∃ x ∈ Tl D V L P, D σ x = true := by
    intro σ σL hσ
    by_contra h
    apply hno
    refine ⟨σ, mem_sdiff.mpr ⟨σL, H.clean_notTl (by omega) (by omega) σL (by rwa [show P - 1 + 1 = P by omega])⟩, ?_⟩
    intro x xo
    exact mem_sdiff.mpr ⟨hσ xo, fun xT => h ⟨x, xT, (mem_outN.mp xo).2⟩⟩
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
  set W := (Icc bot (P-1)).biUnion L ∪ Tl D V L P with hWdef
  have inW : ∀ {x ℓ}, bot ≤ ℓ → ℓ ≤ P - 1 → x ∈ L ℓ → x ∈ W := fun l1 lP xL =>
    mem_union_left _ (mem_biUnion.mpr ⟨_, mem_Icc.mpr ⟨l1, lP⟩, xL⟩)
  have layW : ∀ x ∈ W, ∃ ℓ, bot ≤ ℓ ∧ ℓ ≤ P ∧ x ∈ L ℓ := by
    intro x xW
    rcases mem_union.mp xW with h | h
    · obtain ⟨ℓ, lm, xL⟩ := mem_biUnion.mp h
      rw [mem_Icc] at lm
      exact ⟨ℓ, lm.1, by omega, xL⟩
    · exact ⟨P, by omega, le_rfl, Tl_sub h⟩
  have WV : W ⊆ V := by
    intro x xW
    obtain ⟨ℓ, -, -, xL⟩ := layW x xW
    exact H.sub ℓ xL
  have freeH : QFree Hd W q := fun a ℓ h1 hl w => H.free a ℓ h1 hl (walk_dsub hs (w.mono WV))
  have nosink : ∀ v ∈ W, ∃ z ∈ W, Hd v z = true := by
    intro v vW
    rcases mem_union.mp vW with h | vT
    · obtain ⟨ℓ, lm, vL⟩ := mem_biUnion.mp h
      rw [mem_Icc] at lm
      by_cases c : outN D V v ⊆ L (ℓ+1)
      · have clv : cl v := ⟨ℓ, vL, c⟩
        rcases (show ℓ + 1 ≤ P - 1 ∨ ℓ = P - 1 by omega) with h1 | h1
        · obtain ⟨z, zo⟩ := card_pos.mp (show 0 < (outN D V v).card by
            have := H.quota ℓ (by omega) (by omega) v vL; omega)
          exact ⟨z, inW (by omega) h1 (c zo), HD v z (mem_outN.mp zo).2 (fun _ => clv)⟩
        · subst h1
          obtain ⟨x, xT, a⟩ := hit v vL (by rwa [show P - 1 + 1 = P by omega] at c)
          exact ⟨x, mem_union_right _ xT, HD v x a (fun _ => clv)⟩
      · by_cases vT : v ∈ Tl D V L ℓ
        · rcases Tl_step vT with ⟨x, xT, a⟩ | ⟨-, vt⟩
          · exact ⟨x, inW lm.1 lm.2 (Tl_sub xT), HD v x a (fun hu => absurd hu (notup v x ℓ ℓ vL (Tl_sub xT) le_rfl))⟩
          · obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back (by omega) (by omega) vL vt
            exact ⟨w, inW (ja ℓ v w j lm.1 (by omega) vL wo wj) (by omega) wj, HD v w (mem_outN.mp wo).2 (fun hu => absurd hu (notup v w ℓ j vL wj (by omega)))⟩
        · obtain ⟨z, zo, zn⟩ := not_subset.mp c
          have zY := Yc_closed (D := D) (V := V) (L := L) (mem_sdiff.mpr ⟨vL, vT⟩) zo
          rcases mem_union.mp zY with zY | zL
          · exact ⟨z, inW lm.1 lm.2 (Yc_sub zY), HD v z (mem_outN.mp zo).2 (fun hu => absurd hu (notup v z ℓ ℓ vL (Yc_sub zY) le_rfl))⟩
          · exact absurd zL zn
    · rcases Tl_step vT with ⟨x, xT, a⟩ | ⟨vL, vt⟩
      · exact ⟨x, mem_union_right _ xT, HD v x a (fun hu => absurd hu (notup v x P P (Tl_sub vT) (Tl_sub xT) le_rfl))⟩
      · obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back (by omega) (by omega) vL vt
        exact ⟨w, inW (ja P v w j aP.le le_rfl vL wo wj) (by omega) wj, HD v w (mem_outN.mp wo).2 (fun hu => absurd hu (notup v w P j vL wj (by omega)))⟩
  have hneW : W.Nonempty := by
    obtain ⟨x, xL⟩ := card_pos.mp (show 0 < (L bot).card by have := H.lo bot a1 (by omega); omega)
    exact ⟨x, inW le_rfl (by omega) xL⟩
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
  obtain ⟨b', b1, bP, hb'⟩ := layW _ (memF i0)
  have bb : b' = b := H.uniq hb' i0b
  subst bb
  -- crossing bound for layers above `b`
  have cross : ∀ ℓ, b < ℓ → ℓ ≤ P → ((C ∩ L ℓ).card : ℤ) ≤ ((L ℓ).card : ℤ) - r + 1 := by
    intro ℓ bl lP
    rcases (C ∩ L ℓ).eq_empty_or_nonempty with e | ⟨x, xm⟩
    · rw [e, card_empty]
      have := H.lo ℓ (by omega) (by omega); push_cast; omega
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
    obtain ⟨jj, jjle, jjm⟩ := H.step ℓ'' (by omega) (by omega) _ prev _ (mem_outN.mpr ⟨WV (memF _), arc⟩)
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
    have Sr : r ≤ S.card := by rw [hS, Fi]; exact H.quota ℓ3 (by omega) (by omega) _ prev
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
  -- lower layers are empty, the lowest is bounded by its width
  have below : ∀ ℓ, ℓ < b → C ∩ L ℓ = ∅ := by
    intro ℓ lb
    apply eq_empty_of_forall_notMem
    intro x xm
    obtain ⟨xC, xL⟩ := mem_inter.mp xm
    obtain ⟨n, -, rfl⟩ := mem_image.mp xC
    have := low n ℓ xL; omega
  have CW : C ⊆ W := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have Csub : C ⊆ (Icc bot P).biUnion (fun ℓ => C ∩ L ℓ) := by
    intro x xC
    obtain ⟨ℓ, l1, lP, xL⟩ := layW x (CW xC)
    exact mem_biUnion.mpr ⟨ℓ, mem_Icc.mpr ⟨l1, lP⟩, mem_inter.mpr ⟨xC, xL⟩⟩
  have c3 : C.card ≤ ∑ ℓ ∈ Icc bot P, (C ∩ L ℓ).card := (card_le_card Csub).trans card_biUnion_le
  have bnd : ∀ ℓ ∈ Icc bot P, ((C ∩ L ℓ).card : ℤ) ≤
      (((L ℓ).card : ℤ) - r + 1) + (if ℓ = b then ((r : ℤ) - 1) else 0) := by
    intro ℓ lm
    rw [mem_Icc] at lm
    have lo := H.lo ℓ (by omega) (by omega)
    rcases lt_trichotomy ℓ b with h | h | h
    · have hne : ℓ ≠ b := by omega
      rw [below ℓ h, card_empty]; simp only [hne, ↓reduceIte]; push_cast; omega
    · have := card_le_card (inter_subset_right (s₁ := C) (s₂ := L ℓ))
      simp only [h, ↓reduceIte] at this ⊢
      omega
    · have hne : ℓ ≠ b := by omega
      simp only [hne, ↓reduceIte]
      have := cross ℓ h lm.2
      omega
  have s1 := sum_le_sum bnd
  have hbm : b ∈ Icc bot P := mem_Icc.mpr ⟨b1, bP⟩
  have s2 : ∑ ℓ ∈ Icc bot P, (if ℓ = b then ((r : ℤ) - 1) else 0) = (r : ℤ) - 1 := by
    rw [sum_ite_eq']; simp [hbm]
  have s3 : ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r + 1) = ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + ((P + 1 - bot : ℕ) : ℤ) := by
    rw [sum_add_distrib]; simp
  have sB : ∑ ℓ ∈ Icc bot P, ((((L ℓ).card : ℤ) - r + 1) + (if ℓ = b then ((r : ℤ) - 1) else 0)) =
      ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + ((P - bot - 1 : ℕ) : ℤ) + 2 + ((r : ℤ) - 1) := by
    rw [sum_add_distrib, s2, s3, show P + 1 - bot = (P - bot - 1) + 2 by omega]; push_cast; ring
  have c4 : (C.card : ℤ) ≤ ∑ ℓ ∈ Icc bot P, ((C ∩ L ℓ).card : ℤ) := by exact_mod_cast c3
  rw [Ccard] at c4
  have gq' : (q : ℤ) + 1 ≤ g := by exact_mod_cast gq
  have hg : g = q + 1 := by
    have : (g : ℤ) ≤ q + 1 := by linarith
    omega
  have tight := (sum_eq_sum_iff_of_le bnd).mp (by linarith)
  -- the lowest layer is `bot`
  have hbb : b = bot := by
    by_contra hne
    have bl : bot < b := by omega
    have t0 := tight bot (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [below bot bl, card_empty] at t0
    have hne' : bot ≠ b := by omega
    simp only [hne', ↓reduceIte] at t0
    have := H.lo bot (by omega) (by omega)
    push_cast at t0
    omega
  have tl : ∀ ℓ, bot < ℓ → ℓ ≤ P → ((C ∩ L ℓ).card : ℤ) = ((L ℓ).card : ℤ) - r + 1 := by
    intro ℓ h1 h2
    have t := tight ℓ (mem_Icc.mpr ⟨by omega, h2⟩)
    have hne : ℓ ≠ b := by omega
    simp only [hne, ↓reduceIte] at t
    linarith
  have Lbot : L bot ⊆ C := by
    have t := tight bot (mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [hbb] at t; simp only [↓reduceIte] at t
    have e : (C ∩ L bot).card = (L bot).card := by
      have : ((C ∩ L bot).card : ℤ) = (L bot).card := by linarith
      exact_mod_cast this
    have := eq_of_subset_of_card_le (inter_subset_right (s₁ := C) (s₂ := L bot)) (by omega)
    intro x xL; rw [← this] at xL; exact (mem_inter.mp xL).1
  -- `C` is chordless in `D`
  have chord : ∀ i, ∀ x ∈ C, D (F i) x = true → x = F (i + 1) := by
    intro i x xC arc
    obtain ⟨j, jm, rfl⟩ := mem_image.mp xC
    have jg := mem_range.mp jm
    have Fi : F (i % g) = F i := Fmod i
    have ilt := Nat.mod_lt i (show 0 < g by omega)
    obtain ⟨j', ij', j'i, e⟩ : ∃ j', i % g < j' ∧ j' ≤ i % g + g ∧ F j' = F j := by
      by_cases h : i % g < j
      · exact ⟨j, h, by omega, rfl⟩
      · exact ⟨j + g, by omega, by omega, per j⟩
    by_cases h : j' ≤ i % g + 1
    · have : j' = i % g + 1 := by omega
      rw [← e, this, Fmod1]
    · exfalso
      have back := F_walk arcF j' (i % g + g - j')
      rw [show j' + (i % g + g - j') = i % g + g by omega, per (i % g), Fi] at back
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
  -- off-cycle parts of the two upper layers
  have offc : ∀ ℓ, bot < ℓ → ℓ ≤ P → (L ℓ \ C).card + 1 = r := by
    intro ℓ h1 h2
    have t := tl ℓ h1 h2
    have sp := card_inter_add_card_sdiff (L ℓ) C
    rw [inter_comm] at sp
    have := H.lo ℓ (by omega) (by omega)
    have t' : (C ∩ L ℓ).card + r = (L ℓ).card + 1 := by
      have : ((C ∩ L ℓ).card : ℤ) + r = (L ℓ).card + 1 := by linarith
      exact_mod_cast this
    omega
  set R := L (bot + 1) \ C with hR
  have Rc : R.card + 1 = r := offc (bot + 1) (by omega) (by omega)
  have Yc' : (L (bot + 2) \ C).card + 1 = r := offc (bot + 2) (by omega) hP
  -- every vertex of `L bot` is complete to `R`
  have comp : ∀ a ∈ L bot, R ⊆ outN D V a := by
    intro a aL
    obtain ⟨i, -, rfl⟩ := mem_image.mp (Lbot aL)
    have oc : outN D V (F i) ∩ C ⊆ {F (i + 1)} := by
      intro x xm
      exact mem_singleton.mpr (chord i x (mem_inter.mp xm).2 (mem_outN.mp (mem_inter.mp xm).1).2)
    have os : outN D V (F i) \ C ⊆ R := by
      intro x xm
      obtain ⟨xo, xC⟩ := mem_sdiff.mp xm
      obtain ⟨j, jle, xj⟩ := H.step bot (by omega) (by omega) _ aL x xo
      have jb := ja bot _ x j le_rfl (by omega) aL xo xj
      rcases (show j = bot ∨ j = bot + 1 by omega) with e | e
      · rw [e] at xj; exact absurd (Lbot xj) xC
      · rw [e] at xj; exact mem_sdiff.mpr ⟨xj, xC⟩
    have q1 := H.quota bot (by omega) (by omega) _ aL
    have c1 := (card_le_card oc).trans (card_singleton _).le
    have sp := card_inter_add_card_sdiff (outN D V (F i)) C
    have := eq_of_subset_of_card_le os (by omega)
    rw [← this]; exact sdiff_subset
  -- a sink of `R`
  have RV : R ⊆ V := sdiff_subset.trans (H.sub _)
  have rq : r + 1 ≤ q := by
    have := H.budget; have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega
  obtain ⟨z, zR, zs⟩ := exists_sink (H.free.mono_set RV) (card_pos.mp (by omega)) (by omega)
  have zV := RV zR
  have zL : z ∈ L (bot + 1) := (mem_sdiff.mp zR).1
  have hz : ∃ y ∈ outN D V z, y ∈ C ∧ y ∉ L bot := by
    by_contra hno
    push Not at hno
    have sub : outN D V z ⊆ L (bot + 2) \ C := by
      intro y yo
      obtain ⟨j, jle, yj⟩ := H.step (bot + 1) (by omega) (by omega) _ zL y yo
      have jb := ja (bot + 1) _ y j (by omega) (by omega) zL yo yj
      rcases (show j = bot ∨ j = bot + 1 ∨ j = bot + 2 by omega) with e | e | e
      · rw [e] at yj
        have cyc : Walk D V z z 2 := .step (mem_outN.mp yo).1 (mem_outN.mp yo).2
          (.step zV (mem_outN.mp (comp y yj zR)).2 (.refl z))
        exact absurd cyc (H.free z 2 (by omega) (by omega))
      · rw [e] at yj
        by_cases yC : y ∈ C
        · exact absurd (H.uniq (hno y yo yC) yj) (by omega)
        · exact absurd (mem_outN.mp yo).2 (zs y (mem_sdiff.mpr ⟨yj, yC⟩))
      · rw [e] at yj
        by_cases yC : y ∈ C
        · exact absurd (H.uniq (hno y yo yC) yj) (by omega)
        · exact mem_sdiff.mpr ⟨yj, yC⟩
    have := card_le_card sub
    have := H.quota (bot + 1) (by omega) (by omega) _ zL
    omega
  obtain ⟨y, yo, yC, -⟩ := hz
  have lb := H.lo bot (by omega) (by omega)
  obtain ⟨a, aL, d, dle, wk⟩ := reachC y yC (L bot) Lbot (q - 2) (by omega) (by omega)
  have cyc := (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 wk).snoc zV (mem_outN.mp (comp a aL zR)).2
  exact H.free z _ (by omega) (by omega) cyc

/-- **WTF, height two.** Window `[bot, bot+2]` closed below, `Σ_{[bot,bot+2]} e + r + 1 ≤ q`. -/
theorem Tl_wtf2 (H : GP D V L q r k u) {bot P : ℕ} (a1 : 1 ≤ bot) (hP : P = bot + 2) (Pk : P ≤ k - 1)
    (nolow : ∀ ℓ, bot ≤ ℓ → ℓ ≤ P → ∀ v ∈ L ℓ, ∀ x ∈ outN D V v, ∀ j, j < bot → x ∉ L j)
    (bud : ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + (r : ℤ) + 1 ≤ q) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  refine H.Tl_window1 a1 (by omega) Pk nolow ?_
  rw [show P - bot - 1 = 1 by omega]; push_cast; exact bud

/-- **Three-layer window under the GP budget.** If no vertex of `L (P-2)`, `L (P-1)`, `L P` has a head below
`L (P-2)`, the plain GP budget gives a clean core vertex of `L (P-1)` missing `Tl P`. (Generalises `Tl_two`:
tails of `L (P-1)` into `L (P-2)` and arcs from `L P` into `L (P-2)` are allowed.) -/
theorem Tl_three (H : GP D V L q r k u) {P : ℕ} (P3 : 3 ≤ P) (Pk : P ≤ k - 1)
    (nolow : ∀ ℓ, P - 2 ≤ ℓ → ℓ ≤ P → ∀ v ∈ L ℓ, ∀ x ∈ outN D V v, ∀ j, j < P - 2 → x ∉ L j) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
  refine H.Tl_wtf2 (bot := P - 2) (by omega) (by omega) Pk nolow ?_
  have sub : ∑ ℓ ∈ Icc (P - 2) P, (((L ℓ).card : ℤ) - r) ≤ ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx; rw [mem_Icc] at hx ⊢; omega
    · intro i hi _
      rw [mem_Icc] at hi
      have := H.lo i (by omega) (by omega)
      omega
  have sE : ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) ≤ suffixExcess L r 0 k := by
    have h := H.suffix_le (m := 0) (t := P + 1) (by omega)
    unfold suffixExcess at h ⊢
    simpa using h
  have bud := H.budget
  linarith

end LeanCH.BR.ClaudeLawS6.GP

open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_window1
open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_wtf2
open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_three

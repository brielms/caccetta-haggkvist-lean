import checkpoints.r10_20261128.claude_LawS12m
-- claude: module-path copy of claude_LawS13.lean (the original imports bare oleans).

/-!
# Law S, part 15 (claude, 2 Dec): depth 2 at spare 0 — the closure bound at `L 3` under the plain budget.

`GP.Tl_layered3`: with only the `GP` budget `E + r + 1 ≤ q`, some clean core vertex of `L 2` misses `Tl 3`.
The layered count of `Tl_layered` is short by one exactly when the shortest cycle `C` has lowest layer `1`;
then every bound is tight: `|C| = q + 1`, `L 1 ⊆ C`, `|C ∩ L 2| = e_2 + 1`, `|C ∩ L 3| = e_3 + 1`. Being of
length `q + 1`, `C` has no `D`-chord, so every vertex of `L 1` is complete to `Z = L 2 \ C` (`|Z| = r - 1`).
A sink `z` of `Z` has no head in `L 1` (2-cycle), none on `C` (it would return to `L 1` within `g - r` steps
and close a cycle of length `≤ q + 3 - r`), none in `Z`; so its `≥ r` heads lie in `L 3 \ C`, of size `r - 1`.

`cvS_layered3`: `cvS_layered` with the depth budget required only at wide layers `P ≥ 4`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Closure bound at `L 3` under the plain budget.** -/
theorem Tl_layered3 (H : GP D V L q r k u) {P : ℕ} (hP : P = 3) (Pk : P ≤ k - 1) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  have P2 : 2 ≤ P := by omega
  classical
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
  set W := (Icc 1 (P-1)).biUnion L ∪ Tl D V L P with hWdef
  have inW : ∀ {x ℓ}, 1 ≤ ℓ → ℓ ≤ P - 1 → x ∈ L ℓ → x ∈ W := fun l1 lP xL =>
    mem_union_left _ (mem_biUnion.mpr ⟨_, mem_Icc.mpr ⟨l1, lP⟩, xL⟩)
  have layW : ∀ x ∈ W, ∃ ℓ, 1 ≤ ℓ ∧ ℓ ≤ P ∧ x ∈ L ℓ := by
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
            have := H.quota ℓ lm.1 (by omega) v vL; omega)
          exact ⟨z, inW (by omega) h1 (c zo), HD v z (mem_outN.mp zo).2 (fun _ => clv)⟩
        · subst h1
          obtain ⟨x, xT, a⟩ := hit v vL (by rwa [show P - 1 + 1 = P by omega] at c)
          exact ⟨x, mem_union_right _ xT, HD v x a (fun _ => clv)⟩
      · by_cases vT : v ∈ Tl D V L ℓ
        · rcases Tl_step vT with ⟨x, xT, a⟩ | ⟨-, vt⟩
          · exact ⟨x, inW lm.1 lm.2 (Tl_sub xT), HD v x a (fun hu => absurd hu (notup v x ℓ ℓ vL (Tl_sub xT) le_rfl))⟩
          · obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back lm.1 (by omega) vL vt
            exact ⟨w, inW j1 (by omega) wj, HD v w (mem_outN.mp wo).2 (fun hu => absurd hu (notup v w ℓ j vL wj (by omega)))⟩
        · obtain ⟨z, zo, zn⟩ := not_subset.mp c
          have zY := Yc_closed (D := D) (V := V) (L := L) (mem_sdiff.mpr ⟨vL, vT⟩) zo
          rcases mem_union.mp zY with zY | zL
          · exact ⟨z, inW lm.1 lm.2 (Yc_sub zY), HD v z (mem_outN.mp zo).2 (fun hu => absurd hu (notup v z ℓ ℓ vL (Yc_sub zY) le_rfl))⟩
          · exact absurd zL zn
    · rcases Tl_step vT with ⟨x, xT, a⟩ | ⟨vL, vt⟩
      · exact ⟨x, mem_union_right _ xT, HD v x a (fun hu => absurd hu (notup v x P P (Tl_sub vT) (Tl_sub xT) le_rfl))⟩
      · obtain ⟨w, wo, j, j1, jl, wj⟩ := H.tail_back (by omega) (by omega) vL vt
        exact ⟨w, inW j1 (by omega) wj, HD v w (mem_outN.mp wo).2 (fun hu => absurd hu (notup v w P j vL wj (by omega)))⟩
  have hneW : W.Nonempty := by
    obtain ⟨x, xL⟩ := card_pos.mp (show 0 < (L 1).card by have := H.lo 1 le_rfl (by omega); omega)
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
  have Csub : C ⊆ (Icc 1 P).biUnion (fun ℓ => C ∩ L ℓ) := by
    intro x xC
    obtain ⟨ℓ, l1, lP, xL⟩ := layW x (CW xC)
    exact mem_biUnion.mpr ⟨ℓ, mem_Icc.mpr ⟨l1, lP⟩, mem_inter.mpr ⟨xC, xL⟩⟩
  -- the three layers
  have bud := H.budget
  have L3 : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P → ℓ = 1 ∨ ℓ = 2 ∨ ℓ = P := by intro ℓ a b; omega
  have Csub3 : C ⊆ (C ∩ L 1) ∪ (C ∩ L 2) ∪ (C ∩ L P) := by
    intro x xC
    obtain ⟨ℓ, l1, lP, xL⟩ := layW x (CW xC)
    rcases L3 ℓ l1 lP with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨xC, xL⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨xC, xL⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨xC, xL⟩)
  have cC := (card_le_card Csub3).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Ccard] at cC
  have trip : ((L 1).card : ℤ) - r + (((L 2).card : ℤ) - r) + (((L P).card : ℤ) - r) ≤ suffixExcess L r 0 k := by
    unfold suffixExcess
    have hs : ({1, 2, P} : Finset ℕ) ⊆ Icc (0+1) (k-1) := by
      intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_Icc]; omega
    have := sum_le_sum_of_subset_of_nonneg (f := fun m => ((L m).card : ℤ) - (r : ℤ)) hs (by
      intro i hi _; rw [mem_Icc] at hi; have := H.lo i (by omega) (by omega); omega)
    rw [sum_insert (by simp; omega), sum_pair (show (2 : ℕ) ≠ P by omega)] at this
    linarith
  have lo1 := H.lo 1 le_rfl (by omega)
  have lo2 := H.lo 2 (by omega) (by omega)
  have loP := H.lo P (by omega) Pk
  have i1 := card_le_card (inter_subset_right (s₁ := C) (s₂ := L 1))
  have i2 := card_le_card (inter_subset_right (s₁ := C) (s₂ := L 2))
  have iP := card_le_card (inter_subset_right (s₁ := C) (s₂ := L P))
  rcases (show b = 1 ∨ b = 2 ∨ b = P by omega) with hb1 | hb2 | hb3
  rotate_left
  · have e1 := below 1 (by omega)
    have c3 := cross P (by omega) le_rfl
    rw [e1, card_empty] at cC
    omega
  · have e1 := below 1 (by omega)
    have e2 := below 2 (by omega)
    rw [e1, e2, card_empty] at cC
    omega
  -- the tight case: lowest layer `1`
  have c2 := cross 2 (by omega) (by omega)
  have c3 := cross P (by omega) le_rfl
  have hg : g = q + 1 := by omega
  have hC1 : (C ∩ L 1).card = (L 1).card := by omega
  have hC2 : ((C ∩ L 2).card : ℤ) = (L 2).card - r + 1 := by omega
  have hC3 : ((C ∩ L P).card : ℤ) = (L P).card - r + 1 := by omega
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
  have Zc : ((L 2 \ C).card : ℤ) = r - 1 := by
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
  have complete : ∀ v ∈ L 1, Z ⊆ outN D V v := by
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
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁ := N) (s₂ := Z)) (by omega)
    intro z zZ; rw [← eq] at zZ; exact (mem_inter.mp zZ).1
  have Zne : Z.Nonempty := card_pos.mp (by omega)
  have ZV : Z ⊆ V := sdiff_subset.trans (H.sub 2)
  obtain ⟨z, zZ, zsink⟩ := exists_sink (H.free.mono_set ZV) Zne (by have := card_le_card (sdiff_subset (s := L 2) (t := C)); have := H.width_le (j := 2) (by omega) (by omega); omega)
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
    have cyc := (Walk.step (WV (memF j0)) (mem_outN.mp yo).2 wk).snoc zV (mem_outN.mp (complete _ dL zZ)).2
    exact H.free z _ (by omega) (by omega) cyc
  have Nsub : outN D V z ⊆ L P \ C := by
    intro y yo
    obtain ⟨j, jle, yj⟩ := H.step 2 (by omega) (by omega) z zL y yo
    have yC := offC y yo
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = P by omega) with rfl | rfl | rfl | rfl
    · exact absurd yj (H.noRoot (by omega) (by omega) zL yo)
    · exfalso
      have back := mem_outN.mp (complete y yj zZ)
      exact H.free z 2 (by omega) (by omega)
        (Walk.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (Walk.step zV back.2 (.refl z)))
    · exact absurd (mem_outN.mp yo).2 (zsink y (mem_sdiff.mpr ⟨yj, yC⟩))
    · exact mem_sdiff.mpr ⟨yj, yC⟩
  have c5 := card_le_card Nsub
  have c6 := card_inter_add_card_sdiff (L P) C
  rw [inter_comm] at c6
  have qz := H.quota 2 (by omega) (by omega) z zL
  omega


/-- Closure bound on every layer from a clean miss at every wide layer. -/
theorem Tl_le_gen (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (wideOK : ∀ P, 2 ≤ P → P ≤ k - 1 → r < (L P).card →
      ∃ σ ∈ Yc D V L (P - 1), outN D V σ ⊆ L P \ Tl D V L P) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card := by
  classical
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ P ih =>
  intro P1 Pk
  have lo := H.lo P P1 Pk
  rcases (show P = 1 ∨ 2 ≤ P by omega) with e | P2
  · subst e; rw [H.Tl_one, card_empty]; omega
  rcases (show r < (L P).card ∨ (L P).card = r by omega) with w | f
  · obtain ⟨σ, σY, hσ⟩ := wideOK P P2 Pk w
    have := (H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)).trans (card_le_card hσ)
    rw [card_sdiff_of_subset Tl_sub] at this
    have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := P))
    omega
  · -- flat layer: no tails at all
    have hT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card :=
      fun ℓ a b => ih ℓ (by omega) a (by omega)
    have ts := H.TS_le_pre (P := P) (by omega) hT
    have bud := H.budget
    have flo : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → r ≤ (Yc D V L ℓ).card + 1 := by
      intro ℓ a b
      have := hT ℓ a b
      unfold Yc; rw [card_sdiff_of_subset Tl_sub]; omega
    rcases (Tl D V L P).eq_empty_or_nonempty with e | ⟨x, xT⟩
    · rw [e, card_empty]; omega
    exfalso
    obtain ⟨-, y, yL, -, -, yt⟩ := mem_Tl.mp xT
    have fc := H.fan_chain_card rng big P2 Pk flo (by omega) yL yt
    have yR : y ∈ Rm D L P y := mem_Rm.mpr ⟨yL, 0, .refl y⟩
    have := card_pos.mpr ⟨y, yR⟩
    omega

/-- Closure bound on every layer; the depth budget is needed only at wide layers `P ≥ 4`. -/
theorem Tl_le_layered3 (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (deep : ∀ P, 4 ≤ P → P ≤ k - 1 → r < (L P).card →
      suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q) :
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card := by
  have bud := H.budget
  refine H.Tl_le_gen rng big ?_
  intro P P2 Pk w
  rcases (show P = 2 ∨ P = 3 ∨ 4 ≤ P by omega) with e | e | e
  · exact H.Tl_layered P2 Pk (by subst e; push_cast; omega)
  · exact H.Tl_layered3 e Pk
  · exact H.Tl_layered P2 Pk (deep P e Pk w)

end LeanCH.BR.ClaudeLawS6.GP

namespace LeanCH.BR.ClaudeLawS13
open LeanCH.BR.ClaudeLawS6
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS9

/-- **CV-S for general widths, depth budget only from `L 4` on.** `GP` (`E_{k-1} + r + 1 ≤ q`), the range
condition, and `E_{k-1} + r + (P-1) ≤ q` at every wide layer `L P` with `4 ≤ P ≤ k-1`. Then some `z ∈ L k`
has all heads in `L (k+1)`, so `|L (k+1)| ≥ r`. For `k ≤ 4` no hypothesis beyond `GP`, `rng`, `big`. -/
theorem cvS_layered3 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (deep : ∀ P, 4 ≤ P → P ≤ k - 1 → r < (L P).card →
      suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have hT := H.Tl_le_layered3 rng big deep
  have ts := GP.TS_le hT
  have bud := H.budget
  exact cvS_chain H rng big (fun ℓ a b => by have := hT ℓ a b; omega) (by omega) ne

#print axioms GP.Tl_layered3
#print axioms GP.Tl_le_layered3
#print axioms cvS_layered3
end LeanCH.BR.ClaudeLawS13

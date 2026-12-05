import checkpoints.r10_20261128.claude_LawS11m
-- claude: module-path copy of claude_LawS12.lean (the original imports bare oleans).

/-!
# Law S, part 14 (claude, 2 Dec): the closure bound for ALL tails under a depth budget (layered shortest cycle).

`GP.Tl_layered`: for `2 ≤ P ≤ k-1` with `E_{k-1} + r + (P-1) ≤ q`, some clean core vertex of `L (P-1)` misses all
of `Tl P`, so `|Tl P| ≤ e_P`. No shallow condition, no range condition, no floors.
Proof: otherwise, in `H` = `D` minus every arc going one layer up from a vertex that is not clean
(clean = all heads in the next layer), every vertex of `W = L 1 ∪ … ∪ L (P-1) ∪ Tl P` has a successor in `W`.
A shortest `H`-cycle `C` climbs only through clean vertices, and a clean vertex on `C` has exactly one head on
`C`; so each layer above the lowest layer `b` of `C` meets `C` in `≤ e_ℓ + 1` vertices, and `L b` in `≤ |L b|`.
Hence `|C| ≤ r + E + P - 1 ≤ q`, a contradiction.

`cvS_layered`: GP + range + `E + r + (P-1) ≤ q` at every wide `L P` (`2 ≤ P ≤ k-1`) ⇒ clean vertex in `L k`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

theorem uniq (H : GP D V L q r k u) {i j x : ℕ} (xi : x ∈ L i) (xj : x ∈ L j) : i = j := by
  by_contra h; exact disjoint_left.mp (H.disj i j h) xi xj

/-- A vertex with all heads in the next layer is not in the tail closure. -/
theorem clean_notTl (H : GP D V L q r k u) {ℓ v : ℕ} (l1 : 1 ≤ ℓ) (lk : ℓ ≤ k) (vL : v ∈ L ℓ)
    (c : outN D V v ⊆ L (ℓ + 1)) : v ∉ Tl D V L ℓ := by
  intro vT
  have hne : (outN D V v).Nonempty := card_pos.mp (by have := H.quota ℓ l1 lk v vL; have := H.r3; omega)
  rcases Tl_step vT with ⟨x, xT, a⟩ | ⟨-, vt⟩
  · have := c (mem_outN.mpr ⟨H.sub _ (Tl_sub xT), a⟩)
    exact disjoint_left.mp (H.disj ℓ (ℓ+1) (by omega)) (Tl_sub xT) this
  · exact vt (c.trans subset_union_right)

/-- **Layered closure bound.** -/
theorem Tl_layered (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (bud : suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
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
  have c3 : C.card ≤ ∑ ℓ ∈ Icc 1 P, (C ∩ L ℓ).card := (card_le_card Csub).trans card_biUnion_le
  have bnd : ∀ ℓ ∈ Icc 1 P, ((C ∩ L ℓ).card : ℤ) ≤
      (((L ℓ).card : ℤ) - r + 1) + (if ℓ = b then ((r : ℤ) - 1) else 0) := by
    intro ℓ lm
    rw [mem_Icc] at lm
    have lo := H.lo ℓ lm.1 (by omega)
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
  rw [sum_add_distrib] at s1
  have hbm : b ∈ Icc 1 P := mem_Icc.mpr ⟨b1, bP⟩
  have s2 : ∑ ℓ ∈ Icc 1 P, (if ℓ = b then ((r : ℤ) - 1) else 0) = (r : ℤ) - 1 := by
    rw [sum_ite_eq']; simp [hbm]
  have s3 : ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r + 1) = ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) + P := by
    rw [sum_add_distrib]; simp
  have sE : ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) ≤ suffixExcess L r 0 k := by
    have h := H.suffix_le (m := 0) (t := P + 1) (by omega)
    unfold suffixExcess at h ⊢
    simpa using h
  rw [s2, s3] at s1
  have c4 : (C.card : ℤ) ≤ ∑ ℓ ∈ Icc 1 P, ((C ∩ L ℓ).card : ℤ) := by exact_mod_cast c3
  rw [Ccard] at c4
  omega

/-- Prefix closure sum against the prefix excess. -/
theorem TS_le_pre (H : GP D V L q r k u) {P : ℕ} (Pk : P ≤ k)
    (hT : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → (Tl D V L ℓ).card + r ≤ (L ℓ).card) :
    (TS D V L (P - 1) : ℤ) ≤ suffixExcess L r 0 k := by
  have h := H.suffix_le (m := 0) (t := P) Pk
  refine le_trans ?_ h
  unfold TS suffixExcess
  push_cast
  apply sum_le_sum
  intro i hi
  rw [mem_Icc] at hi
  have := hT i hi.1 hi.2
  omega

/-- **Closure bound on every layer** under the depth budget at wide layers. -/
theorem Tl_le_layered (H : GP D V L q r k u) {C : ℕ}
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (deep : ∀ P, 2 ≤ P → P ≤ k - 1 → r < (L P).card →
      suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q) :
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
  · obtain ⟨σ, σY, hσ⟩ := H.Tl_layered P2 Pk (deep P P2 Pk w)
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

end LeanCH.BR.ClaudeLawS6.GP

namespace LeanCH.BR.ClaudeLawS12
open LeanCH.BR.ClaudeLawS6
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS9

/-- **CV-S for general widths with a depth budget.** `GP`, the range condition, and at every wide layer
`L P` (`2 ≤ P ≤ k-1`, `|L P| > r`) the depth budget `E_{k-1} + r + (P-1) ≤ q`. Then some `z ∈ L k` has all
heads in `L (k+1)`, so `|L (k+1)| ≥ r`. No `noLow`, `floor`, `tq` or shallow hypothesis. -/
theorem cvS_layered {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u C : ℕ}
    (H : GP D V L q r k u)
    (rng : (C : ℤ) + ((k - 2 : ℕ) : ℤ) + suffixExcess L r 0 k ≤ r)
    (big : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k - 1 → 2 * (L ℓ).card ≤ C * (C + 1))
    (deep : ∀ P, 2 ≤ P → P ≤ k - 1 → r < (L P).card →
      suffixExcess L r 0 k + (r : ℤ) + ((P - 1 : ℕ) : ℤ) ≤ q)
    (ne : (L k).Nonempty) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have hT := H.Tl_le_layered rng big deep
  have ts := GP.TS_le hT
  have bud := H.budget
  exact cvS_chain H rng big (fun ℓ a b => by have := hT ℓ a b; omega) (by omega) ne

#print axioms GP.Tl_layered
#print axioms GP.Tl_le_layered
#print axioms cvS_layered
end LeanCH.BR.ClaudeLawS12

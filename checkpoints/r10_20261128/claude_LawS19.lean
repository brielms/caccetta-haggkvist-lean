import checkpoints.r10_20261128.claude_LawS18m

/-!
# Law S, part 21 (claude, 30 Nov): the tail floor at the first wide layer, with no depth budget.

* `Tl_window`: `Tl_layered` on a window of layers `[bot, P]`. If no arc leaves `L bot ∪ … ∪ L P` below
  `L bot`, then `Σ_{ℓ ∈ [bot, P]} e_ℓ + r + (P - bot) ≤ q` gives a clean core vertex of `L (P-1)` missing `Tl P`.
  (`bot = 1` is `Tl_layered`.)
* `flat_reach`: across a run of closed layers of width `≤ r` below a target `s` (in a layer of width `≤ r`),
  every vertex of the bottom layer reaches `s` within `t` steps once `t ≥ (run length) + 1` and `t ≥ r`
  (far-set DP `far_dp` + closed form `nb_flat`).
* `Tl_flat` (**tail floor at the first wide layer**): GP, `L 1 … L (P-1)` of width `r`, BFS predecessors in
  `L (P-1)` for `L P`, `r + 2 ≤ q`. Then some clean core vertex of `L (P-1)` misses `Tl P`, so `|Tl P| ≤ e_P`.
  No depth budget: flat layers below `P` carry no tail, a tail of `L P` has its back head in `L (P-1)`, and the
  window `[P-1, P]` closes with `e_P + r + 1 ≤ q`.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9 LeanCH.BR.ClaudeLawS10
  LeanCH.BR.ClaudeLawS14 LeanCH.BR.ClaudeLawS17 LeanCH.BR.ClaudeLawS18
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- **Window closure bound.** -/
theorem Tl_window (H : GP D V L q r k u) {bot P : ℕ} (a1 : 1 ≤ bot) (aP : bot < P) (Pk : P ≤ k - 1)
    (nolow : ∀ ℓ, bot ≤ ℓ → ℓ ≤ P → ∀ v ∈ L ℓ, ∀ x ∈ outN D V v, ∀ j, j < bot → x ∉ L j)
    (bud : ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + (r : ℤ) + ((P - bot : ℕ) : ℤ) ≤ q) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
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
  rw [sum_add_distrib] at s1
  have hbm : b ∈ Icc bot P := mem_Icc.mpr ⟨b1, bP⟩
  have s2 : ∑ ℓ ∈ Icc bot P, (if ℓ = b then ((r : ℤ) - 1) else 0) = (r : ℤ) - 1 := by
    rw [sum_ite_eq']; simp [hbm]
  have s3 : ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r + 1) = ∑ ℓ ∈ Icc bot P, (((L ℓ).card : ℤ) - r) + ((P + 1 - bot : ℕ) : ℤ) := by
    rw [sum_add_distrib]; simp
  have e1 : ((P + 1 - bot : ℕ) : ℤ) = ((P - bot : ℕ) : ℤ) + 1 := by
    rw [show P + 1 - bot = (P - bot) + 1 by omega]; push_cast; ring
  rw [s2, s3] at s1
  have c4 : (C.card : ℤ) ≤ ∑ ℓ ∈ Icc bot P, ((C ∩ L ℓ).card : ℤ) := by exact_mod_cast c3
  rw [Ccard] at c4
  omega


/-- **Flat reach.** Closed layers `L j … L (i-1)` of width `≤ r` below a target `s ∈ L i`, `|L i| ≤ r`:
every vertex of `L j` reaches `s` within `t` steps when `i - j + 1 ≤ t` and `r ≤ t`. -/
theorem flat_reach (H : GP D V L q r k u) {i j s t : ℕ} (j1 : 1 ≤ j) (ji : j < i) (ik : i ≤ k)
    (sL : s ∈ L i) (wi : (L i).card ≤ r)
    (flat : ∀ m, j ≤ m → m < i → (L m).card ≤ r)
    (closed : ∀ m, j ≤ m → m < i → ∀ v ∈ L m, outN D V v ⊆ L m ∪ L (m + 1))
    (tK : i - j + 1 ≤ t) (rt : r ≤ t) :
    ∀ x ∈ L j, ReachLe D V x s t := by
  classical
  have rq : r + 1 ≤ q := by
    have := H.budget; have := H.suffix_nonneg (m := 0) (t := k) le_rfl; omega
  set K := i - j with hK
  have K1 : 1 ≤ K := by omega
  set d := t - K with hd
  have bound := far_dp (D := D) (V := V) (L := L) (Y := fun m => L (i - m)) (s := s) (r := r)
    (c := (L i).card - 1) (i := i) (K := K) (w := fun m => (L (i - m)).card) (τ := fun _ => 0)
    (by omega)
    (fun d' => top_plain (D := D) (V := V) sL d')
    (fun m h1 h2 => LeanCH.BR.ExtUniformFar.exists_rank (D := D) (L (i - m)) ((H.free).mono_set (H.sub (i - m)))
      (by have := flat (i - m) (by omega) (by omega); omega))
    (fun m h1 h2 v vL => by
      have := closed (i - m) (by omega) (by omega) v vL
      simpa using this)
    (fun m h1 h2 v vL => H.quota (i - m) (by omega) (by omega) v vL)
    (fun m _ _ => Subset.refl _) (fun m _ _ => le_rfl) (fun m _ _ => by simp)
    d K le_rfl
  have hb := nb_flat (r := r) (c := (L i).card - 1) (w := fun m => (L (i - m)).card)
    (by have := card_pos.mpr ⟨s, sL⟩; omega) d K
    (fun m h1 h2 => flat (i - m) (by omega) (by omega))
  have hc := choose_ge_self K1 d (by omega)
  have hm : min r (Nat.choose (K + d) d) = r := by apply min_eq_left; omega
  intro x xL
  by_contra hx
  have xfar : x ∈ farSet D V s (L (i - K)) (K + d) := by
    rw [mem_farSet, show i - K = j by omega, show K + d = t by omega]; exact ⟨xL, hx⟩
  have := card_pos.mpr ⟨x, xfar⟩
  omega

/-- **Tail floor at the first wide layer (no depth budget).** -/
theorem Tl_flat (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (flat : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → (L ℓ).card = r)
    (pred : ∀ z ∈ L P, ∃ y ∈ L (P - 1), D y z = true)
    (rq : r + 2 ≤ q) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
  have kq := H.kq
  -- (1) flat layers below `P` carry no tail
  have notail : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ P - 1 → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1) := by
    intro ℓ
    induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
    intro l1 lP v vL x xo
    obtain ⟨j, jle, xj⟩ := H.step ℓ l1 (by omega) v vL x xo
    rcases (show j < ℓ ∨ j = ℓ ∨ j = ℓ + 1 by omega) with h | h | h
    · exfalso
      have j1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with e | e
        · rw [e] at xj; exact absurd xj (H.noRoot l1 (by omega) vL xo)
        · exact e
      have rch := H.flat_reach (i := ℓ) (j := j) (s := v) (t := q - 1) j1 h (by omega) vL
        (by rw [flat ℓ l1 lP])
        (fun m h1 h2 => by rw [flat m (by omega) (by omega)])
        (fun m h1 h2 => ih m (by omega) (by omega) (by omega))
        (by omega) (by omega) x xj
      obtain ⟨m, mle, wk⟩ := rch
      exact H.free v (m + 1) (by omega) (by omega) (.step (mem_outN.mp xo).1 (mem_outN.mp xo).2 wk)
    · rw [h] at xj; exact mem_union_left _ xj
    · rw [h] at xj; exact mem_union_right _ xj
  -- (2) every back head of a vertex of `L P` lies in `L (P-1)`
  have nodeep : ∀ c ∈ L P, ∀ w ∈ outN D V c, ∀ j, j < P - 1 → w ∉ L j := by
    intro c cL w wo j jP wj
    have j1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with e | e
      · rw [e] at wj; exact absurd wj (H.noRoot (by omega) (by omega) cL wo)
      · exact e
    obtain ⟨y, yL, yc⟩ := pred c cL
    have rch := H.flat_reach (i := P - 1) (j := j) (s := y) (t := q - 2) j1 jP (by omega) yL
      (by rw [flat (P - 1) (by omega) le_rfl])
      (fun m h1 h2 => by rw [flat m (by omega) (by omega)])
      (fun m h1 h2 => notail m (by omega) (by omega))
      (by omega) (by omega) w wj
    obtain ⟨m, mle, wk⟩ := rch
    have cV : c ∈ V := H.sub P cL
    exact H.free c (m + 2) (by omega) (by omega)
      (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (wk.snoc cV yc))
  -- (3) the window `[P-1, P]`
  refine H.Tl_window (bot := P - 1) (by omega) (by omega) Pk ?_ ?_
  · intro ℓ l1 lP v vL x xo j jl xj
    rcases (show ℓ = P - 1 ∨ ℓ = P by omega) with e | e
    · subst e
      rcases mem_union.mp (notail (P - 1) (by omega) le_rfl v vL xo) with h | h
      · have := H.uniq h xj; omega
      · have := H.uniq h xj; omega
    · subst e
      exact nodeep v vL x xo j jl xj
  · have sub : ∑ ℓ ∈ Icc (P - 1) P, (((L ℓ).card : ℤ) - r) ≤ ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) := by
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
    have e : P - (P - 1) = 1 := by omega
    rw [e]
    push_cast
    linarith

/-- **Two-layer window.** If `L (P-1)` has no tail and no vertex of `L P` has a head below `L (P-1)`, the GP
budget alone (no depth term) gives a clean core vertex of `L (P-1)` missing `Tl P`. This isolates the only
missing step of the general tail floor at a layer above a flat one: "no deep arc out of `L P`". -/
theorem Tl_two (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (tf : ∀ v ∈ L (P - 1), outN D V v ⊆ L (P - 1) ∪ L P)
    (nodeep : ∀ c ∈ L P, ∀ w ∈ outN D V c, ∀ j, j < P - 1 → w ∉ L j) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
  refine H.Tl_window (bot := P - 1) (by omega) (by omega) Pk ?_ ?_
  · intro ℓ l1 lP v vL x xo j jl xj
    rcases (show ℓ = P - 1 ∨ ℓ = P by omega) with e | e
    · subst e
      rcases mem_union.mp (tf v vL xo) with h | h
      · have := H.uniq h xj; omega
      · have := H.uniq h xj; omega
    · subst e
      exact nodeep v vL x xo j jl xj
  · have sub : ∑ ℓ ∈ Icc (P - 1) P, (((L ℓ).card : ℤ) - r) ≤ ∑ ℓ ∈ Icc 1 P, (((L ℓ).card : ℤ) - r) := by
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
    have e : P - (P - 1) = 1 := by omega
    rw [e]
    push_cast
    linarith

end LeanCH.BR.ClaudeLawS6.GP

open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_window
open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.flat_reach
open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_flat
open LeanCH.BR.ClaudeLawS6 in
#print axioms GP.Tl_two

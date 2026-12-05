import checkpoints.r10_20261128.claude_LawS20

namespace LeanCH.BR.ExtL1Cycle
open Finset BRq2 BRq3 ExtUniformFar ClaudeLawS6 ClaudeLawS6.GP ClaudeLawS8 ClaudeLawS9 ClaudeLawS10 ClaudeLawS14 ClaudeLawS17 ClaudeLawS18
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- Local hypotheses on a closed window. There are no degree or width
assumptions on any earlier shell. -/
structure Window (D : CH.Digraph) (V : Finset ℕ) (L : ℕ → Finset ℕ) (q r B P : ℕ) : Prop where
  free : QFree D V q
  sub : ∀ i, L i ⊆ V
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)
  lo : ∀ i, B ≤ i → i ≤ P → r ≤ (L i).card
  quota : ∀ i, B ≤ i → i ≤ P → ∀ x ∈ L i, r ≤ (outN D V x).card
  step : ∀ i, B ≤ i → i ≤ P → ∀ x ∈ L i, ∀ y ∈ outN D V x, ∃ j, B ≤ j ∧ j ≤ i+1 ∧ y ∈ L j

theorem Window.uniq {B P i j x : ℕ} (w : Window D V L q r B P) (xi : x ∈ L i) (xj : x ∈ L j) : i=j := by
  by_contra ne
  exact disjoint_left.mp (w.disj i j ne) xi xj

theorem Window.tail_back {B P i x : ℕ} (w : Window D V L q r B P) (bi : B ≤ i) (ip : i ≤ P)
    (xi : x ∈ L i) (raw : ¬outN D V x ⊆ L i ∪ L (i+1)) :
    ∃ z ∈ outN D V x, ∃ j, B ≤ j ∧ j < i ∧ z ∈ L j := by
  obtain ⟨z,zo,out⟩ := not_subset.mp raw
  obtain ⟨j,bj,ji,zj⟩ := w.step i bi ip x xi z zo
  refine ⟨z,zo,j,bj,?_,zj⟩
  by_contra! back
  rcases (show j=i ∨ j=i+1 by omega) with h | h
  · exact out (mem_union_left _ (h ▸ zj))
  exact out (mem_union_right _ (h ▸ zj))

theorem Window.closed {B P : ℕ} (w : Window D V L q r B P) (i : ℕ) (bi : B ≤ i) (ip : i ≤ P)
    (v : ℕ) (vi : v ∈ L i) (x : ℕ) (xo : x ∈ outN D V v) (j : ℕ) (jb : j < B) (xj : x ∈ L j) : False := by
  obtain ⟨t,bt,_,xt⟩ := w.step i bi ip v vi x xo
  have := w.uniq xt xj
  omega

theorem Window.clean_notTl {B P i x : ℕ} (w : Window D V L q r B P)
    (clean : outN D V x ⊆ L (i + 1)) : x ∉ Tl D V L i := by
  intro xt
  rcases Tl_step xt with ⟨y,yt,edge⟩ | ⟨_,bad⟩
  · exact disjoint_left.mp (w.disj i (i+1) (by omega)) (Tl_sub yt)
      (clean (mem_outN.mpr ⟨w.sub _ (Tl_sub yt),edge⟩))
  exact bad (clean.trans subset_union_right)

theorem Window.of_gp {B P : ℕ} (H : GP D V L q r k u) (b1 : 1 ≤ B) (pk : P ≤ k - 1)
    (closed : ∀ i, B ≤ i → i ≤ P → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∀ j, j < B → x ∉ L j) :
    Window D V L q r B P := by
  refine ⟨H.free,H.sub,H.disj,fun i bi ip => H.lo i (by omega) (by omega),
    fun i bi ip => H.quota i (by omega) (by omega),?_⟩
  intro i bi ip v vi x xo
  obtain ⟨j,ji,xj⟩ := H.step i (by omega) (by omega) _ vi _ xo
  exact ⟨j,by by_contra! low; exact closed i bi ip v vi x xo j low xj,ji,xj⟩

/-- The shortest cycle of the window graph has excess length at most two.
Above its lowest layer there are at least r−1 vertices away from the cycle. -/
theorem window_cycle_general {bot P : ℕ} (H : Window D V L q r bot P) (r3 : 3 ≤ r) (q1 : 1 ≤ q)
    (a1 : 1 ≤ bot) (hP : bot + 2 ≤ P)
    (hno : ¬∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P) :
    ∃ (g b : ℕ) (F : ℕ → ℕ) (C : Finset ℕ), q < g ∧ (∀ n, F (n+g)=F n) ∧
      (∀ n, F (n+1) ∈ V ∧ D (F n) (F (n+1))=true) ∧ C=(range g).image F ∧
      (∀ n, F n ∈ C) ∧ C.card=g ∧ bot ≤ b ∧ b ≤ P ∧
      (∀ j, j < b → Disjoint C (L j)) ∧ (∀ j, b < j → j ≤ P → r ≤ (L j \ C).card+1) ∧
      g+(∑ j ∈ Icc bot P, (L j \ C).card) ≤ ∑ j ∈ Icc bot P, (L j).card := by
  classical
  have aP : bot < P := by omega
  have P2 : 2 ≤ P := by omega
  have ja : ∀ ℓ v w j, bot ≤ ℓ → ℓ ≤ P → v ∈ L ℓ → w ∈ outN D V v → w ∈ L j → bot ≤ j :=
    fun ℓ v w j h1 h2 vL wo wj => by by_contra h; exact H.closed ℓ h1 h2 v vL w wo j (by omega) wj
  have hit : ∀ σ ∈ L (P-1), outN D V σ ⊆ L P → ∃ x ∈ Tl D V L P, D σ x = true := by
    intro σ σL hσ
    by_contra h
    apply hno
    refine ⟨σ, mem_sdiff.mpr ⟨σL, H.clean_notTl (by rwa [show P - 1 + 1 = P by omega])⟩, ?_⟩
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
    obtain ⟨x, xL⟩ := card_pos.mp (show 0 < (L bot).card by have := H.lo bot le_rfl (by omega); omega)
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
    obtain ⟨jj, _,jjle, jjm⟩ := H.step ℓ'' (by omega) (by omega) _ prev _ (mem_outN.mpr ⟨WV (memF _), arc⟩)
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
  have hcap (j : ℕ) := card_inter_add_card_sdiff (L j) C
  refine ⟨g,b,F,C,by omega,per,fun n => ⟨WV (memF _),hs _ _ (arcF n).2⟩,hC,?_,Ccard,b1,bP,?_,?_,?_⟩
  · intro n
    exact mem_image.mpr ⟨n%g,mem_range.mpr (Nat.mod_lt _ (by omega)),Fmod n⟩
  · intro j jb
    exact disjoint_iff_inter_eq_empty.mpr (below j jb)
  · intro j bj jp
    have bound := cross j bj jp
    have eq := hcap j
    rw [inter_comm] at eq
    omega
  have total : (∑ j ∈ Icc bot P, (C ∩ L j).card) + (∑ j ∈ Icc bot P, (L j \ C).card) =
      ∑ j ∈ Icc bot P, (L j).card := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    simpa only [inter_comm (L j) C] using hcap j
  rw [Ccard] at c3
  omega

theorem window_cycle_local {bot P : ℕ} (H : Window D V L q r bot P) (r3 : 3 ≤ r) (q1 : 1 ≤ q)
    (a1 : 1 ≤ bot) (height : P = bot + 3)
    (bud : (∑ j ∈ Icc bot P, (((L j).card : ℤ) - r)) + r + 1 ≤ q)
    (hno : ¬∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P) :
    ∃ (g b : ℕ) (F : ℕ → ℕ) (C : Finset ℕ), q < g ∧ (∀ n, F (n+g)=F n) ∧
      (∀ n, F (n+1) ∈ V ∧ D (F n) (F (n+1))=true) ∧ C=(range g).image F ∧
      (∀ n, F n ∈ C) ∧ C.card=g ∧ bot ≤ b ∧ b ≤ P ∧
      (∀ j, j < b → Disjoint C (L j)) ∧ (∀ j, b < j → j ≤ P → r ≤ (L j \ C).card+1) ∧
      g+(L bot \ C).card+(L (bot+1) \ C).card+(L (bot+2) \ C).card+(L (bot+3) \ C).card+1 ≤ q+3*r := by
  obtain ⟨g,b,F,C,gq,per,arc,pts,members,card,base,top,below,cross,order⟩ :=
    window_cycle_general H r3 q1 a1 (by omega) hno
  refine ⟨g,b,F,C,gq,per,arc,pts,members,card,base,top,below,cross,?_⟩
  rw [height,sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega)] at bud
  simp only [Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at bud
  rw [height] at order
  simp only [sum_Icc_succ_top (by omega : bot ≤ bot+3),sum_Icc_succ_top (by omega : bot ≤ bot+2),
    sum_Icc_succ_top (by omega : bot ≤ bot+1),Icc_self,sum_singleton,Nat.add_assoc,Nat.reduceAdd] at order
  omega

theorem window_cycle (H : GP D V L q r k u) {bot P : ℕ} (a1 : 1 ≤ bot) (height : P = bot + 3) (Pk : P ≤ k - 1)
    (nolow : ∀ ℓ, bot ≤ ℓ → ℓ ≤ P → ∀ v ∈ L ℓ, ∀ x ∈ outN D V v, ∀ j, j < bot → x ∉ L j)
    (bud : (∑ j ∈ Icc bot P, (((L j).card : ℤ) - r)) + r + 1 ≤ q)
    (hno : ¬∃ s ∈ Yc D V L (P-1), outN D V s ⊆ L P \ Tl D V L P) :
    ∃ (g b : ℕ) (F : ℕ → ℕ) (C : Finset ℕ), q < g ∧ (∀ n, F (n+g)=F n) ∧
      (∀ n, F (n+1) ∈ V ∧ D (F n) (F (n+1))=true) ∧ C=(range g).image F ∧
      (∀ n, F n ∈ C) ∧ C.card=g ∧ bot ≤ b ∧ b ≤ P ∧
      (∀ j, j < b → Disjoint C (L j)) ∧ (∀ j, b < j → j ≤ P → r ≤ (L j \ C).card+1) ∧
      g+(L bot \ C).card+(L (bot+1) \ C).card+(L (bot+2) \ C).card+(L (bot+3) \ C).card+1 ≤ q+3*r :=
  window_cycle_local (Window.of_gp H a1 Pk nolow) H.r3 (by have := H.kq; omega) a1 height bud hno

#print axioms window_cycle_general
#print axioms window_cycle_local
#print axioms window_cycle
end LeanCH.BR.ExtL1Cycle

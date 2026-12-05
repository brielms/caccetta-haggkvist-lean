import checkpoints.shen_extension.EqualLayerTransit

/-!
# Chvátal–Szemerédi (1983), High-Excess Law (HX), Two-Degree Boost, and Full Radius-3 Floor
## (Brief 3, Deliverables A.1, A.2, A.3, A.5, A.6)

Generic in `q`, `r`, `k`, `d`, `t`, `D`, `V`, `L`. Self-contained (imports only
`checkpoints.shen_extension.EqualLayerTransit`), zero `sorry`, zero `native_decide`.

## Main results

1. **Exact Chvátal–Szemerédi (1983) (Deliverable A.1):**
   - `chvatal_szemeredi`: Every nonempty `q`-free digraph on `V` with `∀ v ∈ V, d ≤ |outN D V v|`
     (`1 ≤ d`) satisfies **`(q + 1) * (d + 1) ≤ 2 * V.card`** (strictly stronger than
     `q * (d + 1) < 2 * V.card` by `d + 1`).
   - `chvatal_szemeredi_sub` & `chvatal_szemeredi_brief3`: Arbitrary vertex subset `W ⊆ V` with
     heads counted inside `W`: `2 * W.card < (q + 1) * (d + 1)` (or `2 * W.card ≤ q * (d + 1)`)
     refutes `QFree D V q`.

2. **One-step average-degree / two-degree boost (Deliverable A.5):**
   - `chvatal_szemeredi_boost`: If `3 ≤ q`, `1 ≤ d`, `∀ v ∈ V, d ≤ |outN D V v|`, and
     `V.card * (d_in - 1) < ∑ v ∈ V, |outN D V v|`, then
     `(q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * V.card`.
   - `chvatal_szemeredi_two_deg`: Specialized to `W = A ∪ B` (disjoint) with out-degree `≥ r` on
     `A` and `≥ d` on `B`.

3. **Abstract inductive HX & suffix HX (Deliverable A.6):**
   - `ShortCycle N d ℓ`, `hx_abstract`, `hx_abstract_suffix`, and non-trivial unconditional
     instance `shortCycle_of_cs` from `chvatal_szemeredi`.

4. **Layered High-Excess Law HX (Deliverable A.2):**
   - `hx_floor` & climb-ready `hx_no_dip`: No flatness, no shape, no `keep`, no range condition,
     works on the diagonal: if `k + 1 ≤ q`, `t + 1 ≤ r`, and
     `2 * (∑ i ∈ Icc 1 k, |L i|) < (q + 1) * (t + 2)`, then
     `∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t`.
   - `hx_two_deg_no_dip`: Sharper two-degree HX using `chvatal_szemeredi_two_deg`.

5. **Full Unconditional Radius-3 Floor for ALL `4 ≤ r ≤ q` (Deliverable A.3):**
   - `radius3_floor_all_r4` & `ball3_floor_all_r4`: Because our exact Chvátal–Szemerédi constant
     `(q + 1)(d + 1) ≤ 2 |W|` kills `a ≥ 3` even at `r = 4, 5`, and `chvatal_szemeredi_boost`
     kills `|L 2| = q + 2` for ALL `4 ≤ r ≤ q` without needing `lcv3`, we prove unconditionally:
     **For ALL `4 ≤ r ≤ q` (zero exceptions, including `r = 4` and `r = 5`!), every root has
     `2 * r ≤ (L 2).card + (L 3).card`, i.e., `1 + 3 * r ≤ 1 + |L 1| + |L 2| + |L 3|`.**
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ExtHX
open Finset BRq2 BRq3

/-- A set with no closed walk of length `1..q` inside it and at most `q` vertices has a rank
increasing along its arcs. -/
theorem exists_rank {D : CH.Digraph} {q : ℕ} : ∀ (W : Finset ℕ), QFree D W q → W.card ≤ q →
    ∃ h : ℕ → ℕ, ∀ x ∈ W, ∀ w ∈ W, D x w = true → h x < h w := by
  classical
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro free small
    rcases W.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => 0, by simp⟩
    obtain ⟨s, sm, stop⟩ := exists_sink free ne small
    obtain ⟨h', hh'⟩ := ih (W.erase s) (erase_ssubset sm) (free.mono_set (erase_subset _ _))
      ((card_le_card (erase_subset _ _)).trans small)
    refine ⟨fun x => if x = s then (W.erase s).sup h' + 1 else h' x, ?_⟩
    intro x xm w wm arc
    have xs : x ≠ s := by rintro rfl; exact stop w wm arc
    by_cases ws : w = s
    · simp only [xs, ws, ite_true, ite_false]
      have := le_sup (f := h') (mem_erase.mpr ⟨xs, xm⟩)
      omega
    · simp only [xs, ws, ite_false]
      exact hh' x (mem_erase.mpr ⟨xs, xm⟩) w (mem_erase.mpr ⟨ws, wm⟩) arc


theorem walk_zero {D : CH.Digraph} {V : Finset ℕ} {a b : ℕ} (w : Walk D V a b 0) : a = b := by
  cases w; rfl



section Cycle
variable {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}

/-- Along a periodic arc sequence `F`, a walk of length `d` from `F n` to `F (n + d)`. -/
theorem F_walk (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true) :
    ∀ n d, Walk D W (F n) (F (n + d)) d := by
  intro n d
  induction d with
  | zero => simpa using (Walk.refl (D := D) (W := W) (F n))
  | succ d ih =>
    have := ih.snoc (arcF (n + d)).1 (arcF (n + d)).2
    simpa [Nat.add_assoc] using this

/-- `F` is injective on windows shorter than the minimal closed-walk length `g`. -/
theorem F_inj (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) {x y : ℕ} (xy : x < y) (yx : y < x + g) :
    F x ≠ F y := by
  intro e
  have w := F_walk arcF x (y - x)
  rw [show x + (y - x) = y by omega, ← e] at w
  exact minw _ _ (by omega) (by omega) w

/-- Equal values of `F` at indices `≤ g + 1` differ by `0` or `g`. -/
theorem F_eq (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n) (g2 : 2 ≤ g)
    {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) :
    x = y ∨ x = y + g ∨ y = x + g := by
  have key : ∀ a b, a < b → b ≤ g + 1 → F a = F b → b = a + g := by
    intro a b ab hb hab
    by_cases h : b < a + g
    · exact absurd hab (F_inj arcF minw ab h)
    · have pb : F b = F (b - g) := by
        have := per (b - g); rwa [show b - g + g = b by omega] at this
      rw [pb] at hab
      rcases lt_trichotomy a (b - g) with h1 | h1 | h1
      · exact absurd hab (F_inj arcF minw h1 (by omega))
      · omega
      · exact absurd hab.symm (F_inj arcF minw h1 (by omega))
  rcases lt_trichotomy x y with h | h | h
  · exact Or.inr (Or.inr (key x y h hy e))
  · exact Or.inl h
  · exact Or.inr (Or.inl (key y x h hx e.symm))

/-- **Reach along the cycle.** If `F i` reaches a cycle vertex `w` by a walk of length `ℓ ≥ 1`,
then `w = F (i + d)` for some `1 ≤ d ≤ ℓ`. -/
theorem F_reach (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    {i ℓ w : ℕ} (ig : i < g) (wc : ∃ j, j < g ∧ F j = w) (wk : Walk D W (F i) w ℓ) (l1 : 1 ≤ ℓ) :
    ∃ d, 1 ≤ d ∧ d ≤ ℓ ∧ F (i + d) = w := by
  obtain ⟨j, jg, rfl⟩ := wc
  obtain ⟨j', ij', j'i, e⟩ : ∃ j', i < j' ∧ j' ≤ i + g ∧ F j' = F j := by
    by_cases h : i < j
    · exact ⟨j, h, by omega, rfl⟩
    · exact ⟨j + g, by omega, by omega, per j⟩
  have back := F_walk arcF j' (i + g - j')
  rw [show j' + (i + g - j') = i + g by omega, per i, e] at back
  have cl := back.append wk
  refine ⟨j' - i, by omega, ?_, by rw [show i + (j' - i) = j' by omega, e]⟩
  by_contra h
  exact minw _ _ (by omega) (by omega) cl

end Cycle

/-- **Local clean-vertex lemma.** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q`, every `a ∈ A` with `≥ r` heads in `A ∪ B`, and every
`b ∈ B` with a head in `A ∪ B`. -/
theorem local_cv {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (hA : A.card = r) (hB : B.card ≤ q)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, (outN D (A ∪ B) b).Nonempty) : False := by
  classical
  have hWc : (A ∪ B).card = r + B.card := by rw [card_union_of_disjoint disj, hA]
  have nosink : ∀ v ∈ A ∪ B, ∃ z ∈ A ∪ B, D v z = true := by
    intro v vm
    rcases mem_union.mp vm with h | h
    · obtain ⟨z, zm⟩ := card_pos.mp (by have := degA v h; omega : 0 < (outN D (A ∪ B) v).card)
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
    · obtain ⟨z, zm⟩ := degB v h
      exact ⟨z, (mem_outN.mp zm).1, (mem_outN.mp zm).2⟩
  have hne : (A ∪ B).Nonempty := by
    obtain ⟨a, am⟩ := card_pos.mp (by omega : 0 < A.card)
    exact ⟨a, mem_union_left _ am⟩
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g := by
    by_contra hno
    have fr : QFree D (A ∪ B) (A ∪ B).card := fun a ℓ h1 _ w => hno ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hne le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk D (A ∪ B) c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk D (A ∪ B) c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) wc
  have g2 : 2 ≤ g := by omega
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  set F : ℕ → ℕ := fun n => f (n % g) with hFdef
  have per : ∀ n, F (n + g) = F n := by intro n; simp [hFdef, Nat.add_mod_right]
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true := by
    intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [hFdef, e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [hFdef, e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  have memF : ∀ n, F n ∈ A ∪ B := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per g2 e hx hy
  -- the cycle `C`
  set C := (range g).image F with hC
  have Csub : C ⊆ A ∪ B := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  have memC : ∀ w, w ∈ C ↔ ∃ j, j < g ∧ F j = w := by
    intro w; simp [hC, mem_image, mem_range]
  have Ccard : C.card = g := by
    rw [hC, card_image_of_injOn, card_range]
    intro x hx y hy e
    have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
    rcases Feq e (by omega) (by omega) with h | h | h <;> omega
  set O := (A ∪ B) \ C with hO
  have Ocard : O.card + g = r + B.card := by
    rw [hO, card_sdiff_of_subset Csub, Ccard]; have := card_le_card Csub; omega
  -- the cycle meets `A`
  have meetA : ∃ a ∈ A, a ∈ C := by
    by_contra h
    push Not at h
    have : C ⊆ B := by
      intro w wm
      rcases mem_union.mp (Csub wm) with h1 | h1
      · exact absurd wm (h w h1)
      · exact h1
    have := card_le_card this
    omega
  -- each vertex of `A` on the cycle has all of `O` among its heads, and `|O| = r - 1`
  have Oin : ∀ a ∈ A, a ∈ C → O ⊆ outN D (A ∪ B) a ∧ O.card + 1 = r := by
    intro a am ac
    obtain ⟨i, ig, rfl⟩ := (memC _).mp ac
    have one : outN D (A ∪ B) (F i) ∩ C ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ((memC w).mp wC)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    have c1 := (card_le_card one).trans (card_singleton _).le
    have split := card_inter_add_card_sdiff (outN D (A ∪ B) (F i)) C
    have sd : outN D (A ∪ B) (F i) \ C ⊆ O := by
      intro w wm
      obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
      exact mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩
    have dA := degA _ am
    have hOle : O.card ≤ r - 1 := by omega
    have eqO : outN D (A ∪ B) (F i) \ C = O :=
      eq_of_subset_of_card_le sd (by omega)
    refine ⟨fun w wm => (mem_sdiff.mp (eqO ▸ wm : w ∈ outN D (A ∪ B) (F i) \ C)).1, ?_⟩
    have := card_le_card sd
    omega
  obtain ⟨a0, a0A, a0C⟩ := meetA
  have Ocr : O.card + 1 = r := (Oin a0 a0A a0C).2
  -- a sink `o` of `G[O]`
  have Osub : O ⊆ A ∪ B := sdiff_subset
  obtain ⟨o, om, ostop⟩ := exists_sink (free.mono_set Osub)
    (card_pos.mp (by omega)) (by omega)
  have oW := Osub om
  -- two-step law: a head `w ∈ C` of a vertex `x ∈ O` lies one or two steps after every
  -- vertex of `A` on the cycle
  have two : ∀ i, i < g → F i ∈ A → ∀ x ∈ O, ∀ w ∈ outN D (A ∪ B) x, w ∈ C →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig iA x xm w wo wC
    have ax : D (F i) x = true :=
      (mem_outN.mp ((Oin _ iA ((memC _).mpr ⟨i, ig, rfl⟩)).1 xm)).2
    exact F_reach arcF minw per ig ((memC w).mp wC)
      (.step (Osub xm) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w))) (by omega)
  have oC : ∀ w ∈ outN D (A ∪ B) o, w ∈ C := by
    intro w wo
    by_contra wC
    exact ostop w (mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩) (mem_outN.mp wo).2
  have AC := card_inter_add_card_sdiff A C
  have AsubO : A \ C ⊆ O := by
    intro x xm
    obtain ⟨xA, xC⟩ := mem_sdiff.mp xm
    exact mem_sdiff.mpr ⟨mem_union_left _ xA, xC⟩
  obtain ⟨i0, i0g, hi0⟩ := (memC _).mp a0C
  by_cases hp1 : (A \ C).card = r - 1
  · -- `O ⊆ A`, so the sink `o` has `≥ r ≥ 3` heads, all one or two steps after `a0`
    have eqO : A \ C = O := eq_of_subset_of_card_le AsubO (by omega)
    have oA : o ∈ A := (mem_sdiff.mp (eqO ▸ om : o ∈ A \ C)).1
    have sub2 : outN D (A ∪ B) o ⊆ {F (i0 + 1), F (i0 + 2)} := by
      intro w wo
      obtain ⟨d, d1, d2, e⟩ := two i0 i0g (hi0 ▸ a0A) o om w wo (oC w wo)
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    have := (card_le_card sub2).trans card_le_two
    have := degA o oA
    omega
  · have p2 : 1 < (A ∩ C).card := by have := card_le_card AsubO; omega
    obtain ⟨a1, a1m, a2, a2m, a12⟩ := one_lt_card.mp p2
    obtain ⟨i1, i1g, h1⟩ := (memC _).mp (mem_inter.mp a1m).2
    obtain ⟨i2, i2g, h2⟩ := (memC _).mp (mem_inter.mp a2m).2
    have i12 : i1 ≠ i2 := by rintro rfl; exact a12 (h1 ▸ h2)
    have A1 : F i1 ∈ A := h1 ▸ (mem_inter.mp a1m).1
    have A2 : F i2 ∈ A := h2 ▸ (mem_inter.mp a2m).1
    by_cases hx : (A \ C).Nonempty
    · -- a vertex `x ∈ A` off the cycle has two heads on the cycle, each one or two steps after
      -- both `a1` and `a2`: impossible
      obtain ⟨x, xm⟩ := hx
      have xO := AsubO xm
      have xA := (mem_sdiff.mp xm).1
      have noloop : ¬ D x x = true := fun h =>
        free x 1 le_rfl (by omega) (.step (Osub xO) h (.refl x))
      have inO : outN D (A ∪ B) x \ C ⊆ O.erase x := by
        intro w wm
        obtain ⟨wo, wC⟩ := mem_sdiff.mp wm
        refine mem_erase.mpr ⟨?_, mem_sdiff.mpr ⟨(mem_outN.mp wo).1, wC⟩⟩
        rintro rfl; exact noloop (mem_outN.mp wo).2
      have c2 := card_le_card inO
      rw [card_erase_of_mem xO] at c2
      have sp := card_inter_add_card_sdiff (outN D (A ∪ B) x) C
      have dx := degA x xA
      obtain ⟨w1, w1m, w2, w2m, w12⟩ := one_lt_card.mp (show 1 < (outN D (A ∪ B) x ∩ C).card by
        omega)
      obtain ⟨w1o, w1C⟩ := mem_inter.mp w1m
      obtain ⟨w2o, w2C⟩ := mem_inter.mp w2m
      obtain ⟨d11, a11, b11, e11⟩ := two i1 i1g A1 x xO w1 w1o w1C
      obtain ⟨d21, a21, b21, e21⟩ := two i2 i2g A2 x xO w1 w1o w1C
      obtain ⟨d12, a12', b12, e12⟩ := two i1 i1g A1 x xO w2 w2o w2C
      obtain ⟨d22, a22, b22, e22⟩ := two i2 i2g A2 x xO w2 w2o w2C
      have r1 := Feq (e11.trans e21.symm) (by omega) (by omega)
      have r2 := Feq (e12.trans e22.symm) (by omega) (by omega)
      have dne : d11 ≠ d12 := by
        rintro rfl; exact w12 (e11.symm.trans e12)
      omega
    · -- `A ⊆ C`: three vertices of `A` on the cycle all lie one or two steps before a head of `o`
      have AC' : A ⊆ C := by
        intro a am
        by_contra h
        exact hx ⟨a, mem_sdiff.mpr ⟨am, h⟩⟩
      have p3 : 2 < (A ∩ C).card := by
        rw [inter_eq_left.mpr AC']; omega
      obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp p3
      obtain ⟨j1, j1g, k1⟩ := (memC _).mp (mem_inter.mp b1m).2
      obtain ⟨j2, j2g, k2⟩ := (memC _).mp (mem_inter.mp b2m).2
      obtain ⟨j3, j3g, k3⟩ := (memC _).mp (mem_inter.mp b3m).2
      have j12 : j1 ≠ j2 := by rintro rfl; exact b12 (k1 ▸ k2)
      have j13 : j1 ≠ j3 := by rintro rfl; exact b13 (k1 ▸ k3)
      have j23 : j2 ≠ j3 := by rintro rfl; exact b23 (k2 ▸ k3)
      obtain ⟨w, wW, ow⟩ := nosink o oW
      have wo : w ∈ outN D (A ∪ B) o := mem_outN.mpr ⟨wW, ow⟩
      obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g (k1 ▸ (mem_inter.mp b1m).1) o om w wo (oC w wo)
      obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g (k2 ▸ (mem_inter.mp b2m).1) o om w wo (oC w wo)
      obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g (k3 ▸ (mem_inter.mp b3m).1) o om w wo (oC w wo)
      have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
      have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
      have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
      omega



/-- **LCV(a).** `A ∪ B` (disjoint) with no closed walk of length `1..q`, `|A| = r + a ≤ q`,
`3 ≤ r`, `|B| ≤ q`, every vertex of `A` with `≥ r` heads in `A ∪ B`, every vertex of `B` with
`≥ a + 1` heads in `A ∪ B`: impossible. -/
theorem local_lcv {D : CH.Digraph} {q r : ℕ} {B : Finset ℕ} (r3 : 3 ≤ r) (rq : r ≤ q)
    (hB : B.card ≤ q) :
    ∀ a (A : Finset ℕ), Disjoint A B → QFree D (A ∪ B) q → A.card = r + a → A.card ≤ q →
      (∀ x ∈ A, r ≤ (outN D (A ∪ B) x).card) →
      (∀ b ∈ B, a + 1 ≤ (outN D (A ∪ B) b).card) → False := by
  classical
  intro a
  induction a with
  | zero =>
    intro A disj free hA _ degA degB
    exact local_cv disj free r3 rq (by simpa using hA) hB degA
      (fun b bm => card_pos.mp (by have := degB b bm; omega))
  | succ a ih =>
    intro A disj free hA hAq degA degB
    -- a source `z` of `G[A]`: no arc from `A` into `z`
    obtain ⟨h, hh⟩ := exists_rank A (free.mono_set subset_union_left) hAq
    obtain ⟨z, zm, zmin⟩ := exists_min_image A h (card_pos.mp (by omega))
    have noin : ∀ x ∈ A, ¬ D x z = true := by
      intro x xm arc
      have := hh x xm z zm arc
      have := zmin x xm
      omega
    have sub' : A.erase z ∪ B ⊆ A ∪ B := union_subset_union (erase_subset _ _) subset_rfl
    refine ih (A.erase z) (disjoint_of_subset_left (erase_subset _ _) disj)
      (free.mono_set sub') (by rw [card_erase_of_mem zm]; omega)
      ((card_le_card (erase_subset _ _)).trans hAq) ?_ ?_
    · intro x xm
      have xA := mem_of_mem_erase xm
      refine (degA x xA).trans (card_le_card ?_)
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      refine mem_outN.mpr ⟨?_, arc⟩
      rcases mem_union.mp yW with h1 | h1
      · refine mem_union_left _ (mem_erase.mpr ⟨?_, h1⟩)
        rintro rfl; exact noin x xA arc
      · exact mem_union_right _ h1
    · intro b bm
      have := degB b bm
      have sub2 : (outN D (A ∪ B) b).erase z ⊆ outN D (A.erase z ∪ B) b := by
        intro y ym
        obtain ⟨yz, yo⟩ := mem_erase.mp ym
        obtain ⟨yW, arc⟩ := mem_outN.mp yo
        refine mem_outN.mpr ⟨?_, arc⟩
        rcases mem_union.mp yW with h1 | h1
        · exact mem_union_left _ (mem_erase.mpr ⟨yz, h1⟩)
        · exact mem_union_right _ h1
      have := card_le_card sub2
      have := pred_card_le_card_erase (s := outN D (A ∪ B) b) (a := z)
      omega



theorem outN_erase {D : CH.Digraph} {W : Finset ℕ} {x z : ℕ} :
    outN D (W.erase z) x = (outN D W x).erase z := by
  ext y; simp only [mem_outN, mem_erase]; tauto

/-- A closed walk of length `g ≥ 2` as a `g`-periodic arc sequence. -/
theorem periodic_of_closed {D : CH.Digraph} {X : Finset ℕ} {c g : ℕ} (g2 : 2 ≤ g)
    (wc : Walk D X c c g) :
    ∃ F : ℕ → ℕ, F 0 = c ∧ (∀ n, F (n + g) = F n) ∧
      ∀ n, F (n+1) ∈ X ∧ D (F n) (F (n+1)) = true := by
  obtain ⟨f, f0, fg, hf⟩ := wc.toFun
  refine ⟨fun n => f (n % g), by simp [f0], ?_, ?_⟩
  · intro n; simp [Nat.add_mod_right]
  · intro n
    have hlt : n % g < g := Nat.mod_lt _ (by omega)
    have h1 : (n + 1) % g = (n % g + 1) % g := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < g by omega)]
    by_cases h : n % g + 1 < g
    · have e : (n + 1) % g = n % g + 1 := by rw [h1, Nat.mod_eq_of_lt h]
      simp only [e]
      exact hf (n % g) hlt
    · have e1 : n % g + 1 = g := by omega
      have e : (n + 1) % g = 0 := by rw [h1, e1, Nat.mod_self]
      simp only [e]
      have := hf (n % g) hlt
      rw [e1, fg, ← f0] at this
      exact this

/-- A periodic arc sequence with no shorter closed walk: its first `g` values are distinct. -/
theorem cycle_card {D : CH.Digraph} {W : Finset ℕ} {F : ℕ → ℕ} {g : ℕ}
    (arcF : ∀ n, F (n + 1) ∈ W ∧ D (F n) (F (n + 1)) = true)
    (minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D W c c ℓ) (per : ∀ n, F (n + g) = F n)
    (g2 : 2 ≤ g) : ((range g).image F).card = g := by
  rw [card_image_of_injOn, card_range]
  intro x hx y hy e
  have hx' := mem_range.mp hx; have hy' := mem_range.mp hy
  rcases F_eq arcF minw per g2 e (by omega) (by omega) with h | h | h <;> omega

/-- **LCV2 (degree form).** No digraph on `A ∪ B` (disjoint) has: no closed walk of length
`1..q`, `|A| = r`, `3 ≤ r ≤ q`, `|B| ≤ q + 1`, every `a ∈ A` with `≥ d` heads in `A ∪ B` where
`r ≤ d` and (`4 ≤ r` or `r + 1 ≤ d`), and every `b ∈ B` with `≥ 2` heads in `A ∪ B`.
Proof: if `G[B]` has a source `b0`, delete it and apply `local_lcv` (at `r - 1`, excess `1`, or
at `r`, excess `0`). Otherwise `G[B]` is a Hamiltonian `(q+1)`-cycle; every `b ∈ B` has a head
in `A`; a vertex of `A` entered from the cycle has at most two heads on it (two-step law) and
receives at most two arcs from it; at most `r + 2 - d` such vertices exist (acyclic `G[A]`); so
`q + 1 ≤ 2 (r + 2 - d) ≤ 4`. -/
theorem lcv2g {D : CH.Digraph} {q r d : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r3 : 3 ≤ r) (rq : r ≤ q) (rd : r ≤ d) (hr : 4 ≤ r ∨ r + 1 ≤ d)
    (hA : A.card = r) (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, d ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False := by
  classical
  by_cases src : ∃ b0 ∈ B, ∀ b ∈ B, ¬ D b b0 = true
  · obtain ⟨b0, b0B, hb0⟩ := src
    have b0A : b0 ∉ A := disjoint_right.mp disj b0B
    have eW : A ∪ B.erase b0 = (A ∪ B).erase b0 := by
      ext y; simp only [mem_union, mem_erase]; constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨fun e => b0A (e ▸ h), Or.inl h⟩
        · exact ⟨h1, Or.inr h2⟩
      · rintro ⟨h1, h | h⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, h⟩
    have degA' : ∀ x ∈ A, d - 1 ≤ (outN D (A ∪ B.erase b0) x).card := by
      intro x xA
      rw [eW, outN_erase]
      have := degA x xA
      have := pred_card_le_card_erase (s := outN D (A ∪ B) x) (a := b0)
      omega
    have degB' : ∀ b ∈ B.erase b0, 2 ≤ (outN D (A ∪ B.erase b0) b).card := by
      intro b bm
      obtain ⟨-, bB⟩ := mem_erase.mp bm
      rw [eW, outN_erase, erase_eq_of_notMem]
      · exact degB b bB
      · intro h; exact hb0 b bB (mem_outN.mp h).2
    have disj' : Disjoint A (B.erase b0) := disjoint_of_subset_right (erase_subset _ _) disj
    have free' := free.mono_set (union_subset_union subset_rfl (erase_subset b0 B))
    have hB' : (B.erase b0).card ≤ q := by rw [card_erase_of_mem b0B]; omega
    by_cases hd : r + 1 ≤ d
    · exact local_lcv (r := r) (q := q) (B := B.erase b0) r3 rq hB' 0 A disj' free'
        (by omega) (by omega) (fun x xA => by have := degA' x xA; omega)
        (fun b bm => by have := degB' b bm; omega)
    · exact local_lcv (r := r - 1) (q := q) (B := B.erase b0) (by omega) (by omega) hB' 1 A
        disj' free' (by omega) (by omega) (fun x xA => by have := degA' x xA; omega) degB'
  push Not at src
  -- `|B| ≥ r`: a sink of `G[A]` has all its heads in `B`
  have Bbig : r ≤ B.card := by
    obtain ⟨t, tA, ht⟩ := exists_sink (free.mono_set subset_union_left)
      (card_pos.mp (by omega)) (by omega : A.card ≤ q)
    have s : outN D (A ∪ B) t ⊆ B := by
      intro y ym
      obtain ⟨yW, arc⟩ := mem_outN.mp ym
      rcases mem_union.mp yW with h | h
      · exact absurd arc (ht y h)
      · exact h
    have := card_le_card s; have := degA t tA; omega
  -- `G[B]` has a closed walk
  have notfree : ¬ QFree D B B.card := by
    intro fB
    obtain ⟨h, hh⟩ := exists_rank B fB le_rfl
    obtain ⟨z, zm, zmin⟩ := exists_min_image B h (card_pos.mp (by omega))
    obtain ⟨b, bB, arc⟩ := src z zm
    have := hh b bB z zm arc; have := zmin b bB; omega
  obtain ⟨c, g, g1, gB, wc⟩ : ∃ c g, 1 ≤ g ∧ g ≤ B.card ∧ Walk D B c c g := by
    by_contra h; push Not at h
    exact notfree (fun a ℓ h1 h2 w => h a ℓ h1 h2 w)
  have gq : q + 1 ≤ g := by
    by_contra h
    exact free c g g1 (by omega) (wc.mono subset_union_right)
  have Bc : B.card = g := by omega
  obtain ⟨F, -, per, arcB⟩ := periodic_of_closed (by omega) wc
  have arcF : ∀ n, F (n+1) ∈ A ∪ B ∧ D (F n) (F (n+1)) = true :=
    fun n => ⟨mem_union_right _ (arcB n).1, (arcB n).2⟩
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk D (A ∪ B) c c ℓ :=
    fun c ℓ h1 h2 w => free c ℓ h1 (by omega) w
  have memFB : ∀ n, F n ∈ B := by
    intro n
    have := (arcB (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have Feq := fun {x y : ℕ} (e : F x = F y) (hx : x ≤ g + 1) (hy : y ≤ g + 1) =>
    F_eq arcF minw per (by omega) e hx hy
  have CB : (range g).image F = B := by
    refine eq_of_subset_of_card_le ?_ (by rw [cycle_card arcF minw per (by omega)]; omega)
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memFB n
  have memB : ∀ w, w ∈ B → ∃ j, j < g ∧ F j = w := by
    intro w wm
    rw [← CB] at wm
    obtain ⟨n, nm, e⟩ := mem_image.mp wm
    exact ⟨n, mem_range.mp nm, e⟩
  -- (i) a cycle vertex has one head on the cycle, so a head in `A`
  have hdA : ∀ b ∈ B, ∃ x ∈ A, D b x = true := by
    intro b bB
    obtain ⟨i, ig, rfl⟩ := memB b bB
    have one : outN D (A ∪ B) (F i) ∩ B ⊆ {F (i + 1)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig (memB w wB)
        (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)) le_rfl
      obtain rfl : d = 1 := by omega
      exact mem_singleton.mpr e.symm
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) (F i) ⊆ outN D (A ∪ B) (F i) ∩ B := by
      intro w wm
      refine mem_inter.mpr ⟨wm, ?_⟩
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact absurd (mem_outN.mp wm).2 (h w h1)
      · exact h1
    have := (card_le_card (sub.trans one)).trans (card_singleton _).le
    have := degB (F i) bB
    omega
  -- (ii) two-step law
  have two : ∀ i, i < g → ∀ x ∈ A, D (F i) x = true → ∀ w ∈ outN D (A ∪ B) x, w ∈ B →
      ∃ d, 1 ≤ d ∧ d ≤ 2 ∧ F (i + d) = w := by
    intro i ig x xA ax w wo wB
    exact F_reach arcF minw per ig (memB w wB)
      (.step (mem_union_left _ xA) ax (.step (mem_outN.mp wo).1 (mem_outN.mp wo).2 (.refl w)))
      (by omega)
  -- (iii) every `x ∈ A` has a head on the cycle, hence at most two in-neighbours on it
  have noloop : ∀ x ∈ A ∪ B, ¬ D x x = true := fun x xm h =>
    free x 1 le_rfl (by omega) (.step xm h (.refl x))
  have hdB : ∀ x ∈ A, ∃ w ∈ outN D (A ∪ B) x, w ∈ B := by
    intro x xA
    by_contra h
    push Not at h
    have sub : outN D (A ∪ B) x ⊆ A.erase x := by
      intro w wm
      refine mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact noloop w (mem_union_left _ xA) (mem_outN.mp wm).2
      · rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
        · exact h1
        · exact absurd h1 (h w wm)
    have := card_le_card sub
    rw [card_erase_of_mem xA] at this
    have := degA x xA
    omega
  have inle : ∀ x ∈ A, (B.filter (fun b => D b x = true)).card ≤ 2 := by
    intro x xA
    obtain ⟨w, wo, wB⟩ := hdB x xA
    by_contra hc
    push Not at hc
    obtain ⟨b1, b1m, b2, b2m, b3, b3m, b12, b13, b23⟩ := two_lt_card.mp hc
    obtain ⟨b1B, a1⟩ := mem_filter.mp b1m
    obtain ⟨b2B, a2⟩ := mem_filter.mp b2m
    obtain ⟨b3B, a3⟩ := mem_filter.mp b3m
    obtain ⟨j1, j1g, rfl⟩ := memB b1 b1B
    obtain ⟨j2, j2g, rfl⟩ := memB b2 b2B
    obtain ⟨j3, j3g, rfl⟩ := memB b3 b3B
    have j12 : j1 ≠ j2 := by rintro rfl; exact b12 rfl
    have j13 : j1 ≠ j3 := by rintro rfl; exact b13 rfl
    have j23 : j2 ≠ j3 := by rintro rfl; exact b23 rfl
    obtain ⟨d1, x1, y1, e1⟩ := two j1 j1g x xA a1 w wo wB
    obtain ⟨d2, x2, y2, e2⟩ := two j2 j2g x xA a2 w wo wB
    obtain ⟨d3, x3, y3, e3⟩ := two j3 j3g x xA a3 w wo wB
    have r12 := Feq (e1.trans e2.symm) (by omega) (by omega)
    have r13 := Feq (e1.trans e3.symm) (by omega) (by omega)
    have r23 := Feq (e2.trans e3.symm) (by omega) (by omega)
    omega
  -- (iv) the vertices of `A` with at most two cycle heads: at most two of them
  set X2 := A.filter (fun x => (outN D (A ∪ B) x ∩ B).card ≤ 2) with hX2
  have X2sub : X2 ⊆ A := filter_subset _ _
  have X2c : X2.Nonempty → X2.card + d ≤ r + 2 := by
    intro hne
    obtain ⟨t, tm, ht⟩ := exists_sink (free.mono_set (X2sub.trans subset_union_left))
      hne ((card_le_card X2sub).trans (by omega))
    have tA := X2sub tm
    have sA : outN D (A ∪ B) t ∩ A ⊆ A \ X2 := by
      intro w wm
      obtain ⟨wo, wA⟩ := mem_inter.mp wm
      exact mem_sdiff.mpr ⟨wA, fun wX => ht w wX (mem_outN.mp wo).2⟩
    have sp : outN D (A ∪ B) t ⊆ (outN D (A ∪ B) t ∩ A) ∪ (outN D (A ∪ B) t ∩ B) := by
      intro w wm
      rcases mem_union.mp (mem_outN.mp wm).1 with h1 | h1
      · exact mem_union_left _ (mem_inter.mpr ⟨wm, h1⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨wm, h1⟩)
    have c1 := (card_le_card sp).trans (card_union_le _ _)
    have c2 := card_le_card sA
    rw [card_sdiff_of_subset X2sub] at c2
    have c3 := (mem_filter.mp tm).2
    have := degA t tA
    have := card_le_card X2sub
    omega
  -- (v) pigeonhole
  choose! fA hfA1 hfA2 using hdA
  have img : B.image fA ⊆ X2 := by
    intro x xm
    obtain ⟨b, bB, rfl⟩ := mem_image.mp xm
    obtain ⟨i, ig, rfl⟩ := memB b bB
    refine mem_filter.mpr ⟨hfA1 _ bB, ?_⟩
    have sub : outN D (A ∪ B) (fA (F i)) ∩ B ⊆ {F (i + 1), F (i + 2)} := by
      intro w wm
      obtain ⟨wo, wB⟩ := mem_inter.mp wm
      obtain ⟨d, d1, d2, e⟩ := two i ig _ (hfA1 _ bB) (hfA2 _ bB) w wo wB
      rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
      · rw [← e]; exact mem_insert_self _ _
      · rw [← e]; exact mem_insert_of_mem (mem_singleton_self _)
    exact (card_le_card sub).trans card_le_two
  have fib : ∀ x ∈ B.image fA, (B.filter (fun b => fA b = x)).card ≤ 2 := by
    intro x xm
    have xA := X2sub (img xm)
    refine (card_le_card ?_).trans (inle x xA)
    intro b bm
    obtain ⟨bB, e⟩ := mem_filter.mp bm
    exact mem_filter.mpr ⟨bB, e ▸ hfA2 b bB⟩
  have h1 := card_le_mul_card_image B 2 fib
  have h2 := card_le_card img
  rcases X2.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at h2; omega
  · have := X2c hne; omega

/-- **LCV2.** `lcv2g` at `d = r`, `4 ≤ r`. -/
theorem lcv2 {D : CH.Digraph} {q r : ℕ} {A B : Finset ℕ} (disj : Disjoint A B)
    (free : QFree D (A ∪ B) q) (r4 : 4 ≤ r) (rq : r ≤ q) (hA : A.card = r)
    (hB : B.card ≤ q + 1)
    (degA : ∀ a ∈ A, r ≤ (outN D (A ∪ B) a).card)
    (degB : ∀ b ∈ B, 2 ≤ (outN D (A ∪ B) b).card) : False :=
  lcv2g disj free (by omega) rq le_rfl (Or.inl r4) hA hB degA degB





/-! ## Deliverable A.1: Exact Chvátal–Szemerédi (1983): `(q + 1) * (d + 1) ≤ 2 * |V|` -/

/-- In-neighborhood of `u` inside `V`. -/
def inN (D : CH.Digraph) (V : Finset ℕ) (u : ℕ) : Finset ℕ :=
  V.filter (fun x => D x u = true)

theorem mem_inN {D : CH.Digraph} {V : Finset ℕ} {u x : ℕ} :
    x ∈ inN D V u ↔ x ∈ V ∧ D x u = true := by
  simp [inN]

/-- Handshaking lemma inside `V`: sum of in-degrees equals sum of out-degrees. -/
theorem sum_inN_eq_sum_outN (D : CH.Digraph) (V : Finset ℕ) :
    ∑ u ∈ V, (inN D V u).card = ∑ v ∈ V, (outN D V v).card := by
  have h1 : ∀ u ∈ V, (inN D V u).card = ∑ x ∈ V, if D x u = true then 1 else 0 := fun u _ => by
    rw [inN, Finset.card_filter]
  have h2 : ∀ v ∈ V, (outN D V v).card = ∑ y ∈ V, if D v y = true then 1 else 0 := fun v _ => by
    have heq : outN D V v = V.filter (fun y => D v y = true) := by
      ext y; simp [mem_outN]
    rw [heq, Finset.card_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

/-- Pigeonhole on vertex averages: if `|V| * m < ∑_{v ∈ V} f v` and `V` is nonempty,
some `u ∈ V` has `m + 1 ≤ f u`. -/
theorem exists_ge_of_sum_gt {V : Finset ℕ} {f : ℕ → ℕ} {m : ℕ} (_ne : V.Nonempty)
    (hsum : V.card * m < ∑ v ∈ V, f v) : ∃ u ∈ V, m + 1 ≤ f u := by
  by_contra h
  push Not at h
  have hle : ∑ v ∈ V, f v ≤ ∑ _v ∈ V, m :=
    Finset.sum_le_sum (fun v hv => Nat.le_of_lt_succ (h v hv))
  simp only [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Every positive-length walk inside `V` ends at a vertex in `V`. -/
theorem walk_end_mem {D : CH.Digraph} {V : Finset ℕ} {a b m : ℕ} (hm : 1 ≤ m)
    (w : Walk D V a b m) : b ∈ V := by
  induction w with
  | refl _ => omega
  | @step x y z n hy _ rest ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases rest; exact hy
    · exact ih hn

/-- Monotonicity of `Walk` when enlarging both the arc relation and the vertex set. -/
theorem walk_mono {D D' : CH.Digraph} {V V' : Finset ℕ} {a b m : ℕ}
    (hV : V ⊆ V') (hD : ∀ x y, D x y = true → D' x y = true)
    (w : Walk D V a b m) : Walk D' V' a b m := by
  induction w with
  | refl x => exact .refl x
  | step hy arc _ ih => exact .step (hV hy) (hD _ _ arc) ih

/-- Helper: split a walk in the shortcut digraph `D'` inside `V'` at its first non-`D` arc. -/
theorem walk_split_new {D : CH.Digraph} {V' : Finset ℕ} {P : ℕ → Prop} {U : Finset ℕ}
    [DecidablePred P]
    {a b m : ℕ} (ha : a ∈ V')
    (w : Walk (fun x y => decide (D x y = true ∨ (P x ∧ y ∈ U))) V' a b m) :
    Walk D V' a b m ∨
      ∃ (p s x y : ℕ), p + 1 + s = m ∧ x ∈ V' ∧ y ∈ V' ∧
        Walk D V' a x p ∧ P x ∧ y ∈ U ∧
        Walk (fun x y => decide (D x y = true ∨ (P x ∧ y ∈ U))) V' y b s := by
  induction w with
  | refl x => exact Or.inl (.refl x)
  | @step x y z n hy arc rest ih =>
    have hdisj : D x y = true ∨ (P x ∧ y ∈ U) := by simpa [decide_eq_true_eq] using arc
    by_cases hold : D x y = true
    · rcases ih hy with hrest | ⟨p, s, x', y', hlen, hx', hy', w1, hPx', hy'U, w2⟩
      · exact Or.inl (.step hy hold hrest)
      · exact Or.inr ⟨p + 1, s, x', y', by omega, hx', hy', .step hy hold w1, hPx', hy'U, w2⟩
    · rcases hdisj with h1 | ⟨hPx, hyU⟩
      · exact (hold h1).elim
      · exact Or.inr ⟨0, n, x, y, by omega, ha, hy, .refl x, hPx, hyU, rest⟩

/-- **Chvátal–Szemerédi one-step reduction:** Given a `q`-free digraph (`3 ≤ q`) on `V` with
minimum out-degree `≥ d` (`1 ≤ d`) and a vertex `u ∈ V` of in-degree `≥ d_in`, deleting
`W = {u} ∪ inN D V u` (`|W| ≥ d_in + 1`) and shortcutting arcs entering `inN D V u` to `outN D V u`
yields a nonempty `(q - 2)`-free digraph `D'` on `V' = V \ W` with minimum out-degree `≥ d` and
`|V'| + d_in + 1 ≤ |V|`. -/
theorem cs_reduction_step {D : CH.Digraph} {V : Finset ℕ} {q d d_in u : ℕ}
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (free : QFree D V q)
    (deg : ∀ v ∈ V, d ≤ (outN D V v).card)
    (uV : u ∈ V) (hu_in : d_in ≤ (inN D V u).card) :
    ∃ (D' : CH.Digraph) (V' : Finset ℕ),
      V'.Nonempty ∧ V'.card + d_in + 1 ≤ V.card ∧
      (∀ x ∈ V', d ≤ (outN D' V' x).card) ∧ QFree D' V' (q - 2) := by
  classical
  set W := insert u (inN D V u) with hWdef
  set V' := V \ W with hV'def
  have hWV : W ⊆ V := insert_subset uV (filter_subset _ _)
  have hu_not_in : u ∉ inN D V u := by
    intro hm
    exact free u 1 le_rfl (by omega) (.step uV (mem_inN.mp hm).2 (.refl u))
  have hWcard : d_in + 1 ≤ W.card := by
    rw [hWdef, card_insert_of_notMem hu_not_in]; omega
  have hV'card : V'.card + d_in + 1 ≤ V.card := by
    have := card_sdiff_add_card_eq_card hWV
    rw [← hV'def] at this
    omega
  have hout_sub : outN D V u ⊆ V' := by
    intro y yo
    obtain ⟨yV, uy⟩ := mem_outN.mp yo
    refine mem_sdiff.mpr ⟨yV, ?_⟩
    rw [hWdef, mem_insert]
    rintro (rfl | yin)
    · exact free y 1 le_rfl (by omega) (.step yV uy (.refl y))
    · exact free u 2 (by omega) (by omega) (.step yV uy (.step uV (mem_inN.mp yin).2 (.refl u)))
  have hV'ne : V'.Nonempty := by
    have : d ≤ V'.card := (deg u uV).trans (card_le_card hout_sub)
    exact card_pos.mp (by omega)
  let hitW : ℕ → Prop := fun x => ∃ w ∈ inN D V u, D x w = true
  let D' : CH.Digraph := fun x y => decide (D x y = true ∨ (hitW x ∧ y ∈ outN D V u))
  refine ⟨D', V', hV'ne, hV'card, ?_, ?_⟩
  · -- Minimum out-degree `≥ d` on `V'`
    intro x xV'
    have xV : x ∈ V := (mem_sdiff.mp xV').1
    have xW : x ∉ W := (mem_sdiff.mp xV').2
    by_cases hx : hitW x
    · refine (deg u uV).trans (card_le_card ?_)
      intro y yo
      exact mem_outN.mpr ⟨hout_sub yo, by simp [D', hx, yo]⟩
    · refine (deg x xV).trans (card_le_card ?_)
      intro y yo
      obtain ⟨yV, xy⟩ := mem_outN.mp yo
      have yW : y ∉ W := by
        rw [hWdef, mem_insert]
        rintro (rfl | yin)
        · exact xW (by rw [hWdef]; exact mem_insert_of_mem (mem_inN.mpr ⟨xV, xy⟩))
        · exact hx ⟨y, yin, xy⟩
      exact mem_outN.mpr ⟨mem_sdiff.mpr ⟨yV, yW⟩, by simp [D', xy]⟩
  · -- `QFree D' V' (q - 2)`
    by_contra hnot
    unfold QFree at hnot
    push Not at hnot
    obtain ⟨c0, ℓ0, hℓ0_1, hℓ0_q, wk0⟩ := hnot
    have hex : ∃ ℓ, 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := ⟨ℓ0, hℓ0_1, c0, wk0⟩
    let ℓ := Nat.find hex
    have hℓ_spec : 1 ≤ ℓ ∧ ∃ c, Walk D' V' c c ℓ := Nat.find_spec hex
    have hℓ_le : ℓ ≤ q - 2 := (Nat.find_min' hex ⟨hℓ0_1, c0, wk0⟩).trans hℓ0_q
    obtain ⟨c, wk⟩ := hℓ_spec.2
    have hcV' : c ∈ V' := walk_end_mem hℓ_spec.1 wk
    have hV'sub : V' ⊆ V := sdiff_subset
    rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hcV' wk with
      hold | ⟨p, s, x, y, hlen, hxV', hyV', w1, hx_hit, hy_out, w2⟩
    · -- 0 new arcs -> closed walk in `D` of length `ℓ ≤ q - 2`
      exact free c ℓ hℓ_spec.1 (by omega) (walk_mono hV'sub (fun _ _ h => h) hold)
    · -- At least 1 new arc `x → y`; split the tail `w2 : y ⇝ c`
      rcases walk_split_new (D := D) (V' := V') (P := hitW) (U := outN D V u) hyV' w2 with
        hrest | ⟨p', s', x', y', hlen', _hx'V', hy'V', _w2a, _hx'_hit, hy'_out, w2b⟩
      · -- Exactly 1 new arc `x → y`: lift to `u → y ⇝ c ⇝ x → w → u` of length `ℓ + 2 ≤ q`
        obtain ⟨w, hw_in, hxw⟩ := hx_hit
        have wV : w ∈ V := (mem_inN.mp hw_in).1
        have wu : D w u = true := (mem_inN.mp hw_in).2
        have yV : y ∈ V := (mem_outN.mp hy_out).1
        have uy : D u y = true := (mem_outN.mp hy_out).2
        have wyx : Walk D V y x (s + p) :=
          (walk_mono hV'sub (fun _ _ h => h) hrest).append
            (walk_mono hV'sub (fun _ _ h => h) w1)
        have wloop : Walk D V u u (s + p + 3) :=
          .step yV uy (wyx.append (.step wV hxw (.step uV wu (.refl u))))
        exact free u (s + p + 3) (by omega) (by omega) wloop
      · -- At least 2 new arcs (`x → y` and `x' → y'`): shortcut `x → y'` gives length `< ℓ`!
        have hxy' : D' x y' = true := by simp [D', hx_hit, hy'_out]
        have w1' : Walk D' V' c x p := walk_mono subset_rfl (fun _ _ h => by simp [D', h]) w1
        have wshort : Walk D' V' y' y' (s' + p + 1) :=
          (w2b.append w1').append (.step hy'V' hxy' (.refl y'))
        have hlt : s' + p + 1 < ℓ := by omega
        exact Nat.find_min hex hlt ⟨by omega, y', wshort⟩

/-- **Exact Chvátal–Szemerédi (1983) Theorem (Deliverable A.1):**
Every nonempty `q`-free digraph on `V` with minimum out-degree `≥ d` (`1 ≤ d`) satisfies
**`(q + 1) * (d + 1) ≤ 2 * V.card`**. -/
theorem chvatal_szemeredi :
    ∀ q (D : CH.Digraph) (V : Finset ℕ) (d : ℕ),
      V.Nonempty → 1 ≤ d → (∀ v ∈ V, d ≤ (outN D V v).card) → QFree D V q →
      (q + 1) * (d + 1) ≤ 2 * V.card := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro D V d ne d1 deg free
    rcases q with _ | _ | _ | q'
    · -- `q = 0`
      obtain ⟨v, hv⟩ := ne
      have h1 : d ≤ V.card := (deg v hv).trans (card_le_card (fun _ hy => (mem_outN.mp hy).1))
      have h2 : 1 ≤ V.card := card_pos.mpr ⟨v, hv⟩
      omega
    · -- `q = 1` (loopless: `d + 1 ≤ |V|`)
      obtain ⟨v, hv⟩ := ne
      have hsub : outN D V v ⊆ V.erase v := by
        intro y yo
        obtain ⟨yV, vy⟩ := mem_outN.mp yo
        refine mem_erase.mpr ⟨?_, yV⟩
        rintro rfl
        exact free y 1 le_rfl le_rfl (.step yV vy (.refl y))
      have h1 : d ≤ V.card - 1 := (deg v hv).trans ((card_le_card hsub).trans (by rw [card_erase_of_mem hv]))
      have h2 : 1 ≤ V.card := card_pos.mpr ⟨v, hv⟩
      omega
    · -- `q = 2` (oriented: `2 * d + 1 ≤ |V|`, so `3 * (d + 1) ≤ 4 * d + 2 ≤ 2 * |V|`)
      have hsum_out : V.card * d ≤ ∑ v ∈ V, (outN D V v).card := by
        have := Finset.sum_le_sum (fun v hv => deg v hv)
        simpa [Finset.sum_const, smul_eq_mul] using this
      have hsum_in : V.card * d ≤ ∑ v ∈ V, (inN D V v).card := by
        rwa [sum_inN_eq_sum_outN]
      have hpair : ∀ v ∈ V, (outN D V v).card + (inN D V v).card ≤ V.card - 1 := by
        intro v hv
        have hdj : Disjoint (outN D V v) (inN D V v) := by
          rw [disjoint_left]
          intro y yo yi
          exact free v 2 (by omega) le_rfl
            (.step (mem_outN.mp yo).1 (mem_outN.mp yo).2 (.step hv (mem_inN.mp yi).2 (.refl v)))
        have hsub : outN D V v ∪ inN D V v ⊆ V.erase v := by
          intro y hy
          rcases mem_union.mp hy with yo | yi
          · refine mem_erase.mpr ⟨?_, (mem_outN.mp yo).1⟩
            rintro rfl
            exact free y 1 le_rfl (by omega) (.step hv (mem_outN.mp yo).2 (.refl y))
          · refine mem_erase.mpr ⟨?_, (mem_inN.mp yi).1⟩
            rintro rfl
            exact free y 1 le_rfl (by omega) (.step hv (mem_inN.mp yi).2 (.refl y))
        have hc := card_le_card hsub
        rw [card_union_of_disjoint hdj, card_erase_of_mem hv] at hc
        exact hc
      have htot : 2 * (V.card * d) ≤ V.card * (V.card - 1) := by
        have h1 : ∑ v ∈ V, ((outN D V v).card + (inN D V v).card) ≤ ∑ _v ∈ V, (V.card - 1) :=
          Finset.sum_le_sum hpair
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at h1
        omega
      have hVpos : 1 ≤ V.card := card_pos.mpr ne
      have h2d : 2 * d ≤ V.card - 1 := by
        by_contra hc
        have hlt : V.card * (V.card - 1) < V.card * (2 * d) := Nat.mul_lt_mul_of_pos_left (by omega) hVpos
        have hcomm : V.card * (2 * d) = 2 * (V.card * d) := by ring
        omega
      have : 2 * d + 1 ≤ V.card := by omega
      omega
    · -- `q = q' + 3 ≥ 3`: pick `u ∈ V` with `d ≤ |inN D V u|` and apply `cs_reduction_step`
      have hsum_in : V.card * (d - 1) < ∑ u ∈ V, (inN D V u).card := by
        rw [sum_inN_eq_sum_outN]
        have h1 : V.card * d ≤ ∑ v ∈ V, (outN D V v).card := by
          have := Finset.sum_le_sum (fun v hv => deg v hv)
          simpa [Finset.sum_const, smul_eq_mul] using this
        have hVpos : 1 ≤ V.card := card_pos.mpr ne
        have hlt : V.card * (d - 1) < V.card * d := Nat.mul_lt_mul_of_pos_left (by omega) hVpos
        omega
      obtain ⟨u, uV, hu_in⟩ := exists_ge_of_sum_gt ne hsum_in
      have hu_in' : d ≤ (inN D V u).card := by omega
      obtain ⟨D', V', hV'ne, hV'card, hdeg', hfree'⟩ :=
        cs_reduction_step (by omega) d1 free deg uV hu_in'
      have hih := ih (q' + 1) (by omega) D' V' d hV'ne d1 hdeg' (by simpa using hfree')
      have hmul : (q' + 1 + 1 + 1 + 1) * (d + 1) = (q' + 1 + 1) * (d + 1) + 2 * (d + 1) := by ring
      omega

/-- **Chvátal–Szemerédi on an arbitrary subset `W ⊆ V` (Deliverable A.1, exact constant).** -/
theorem chvatal_szemeredi_sub {D : CH.Digraph} {V W : Finset ℕ} {q d : ℕ}
    (WV : W ⊆ V) (ne : W.Nonempty) (d1 : 1 ≤ d)
    (deg : ∀ v ∈ W, d ≤ (outN D W v).card)
    (hN : 2 * W.card < (q + 1) * (d + 1)) : ¬ QFree D V q := by
  intro free
  have := chvatal_szemeredi q D W d ne d1 deg (free.mono_set WV)
  omega

/-- **Chvátal–Szemerédi on `W ⊆ V` in Brief 3's exact `2 |W| ≤ q (d + 1)` form.** -/
theorem chvatal_szemeredi_brief3 {D : CH.Digraph} {V W : Finset ℕ} {q d : ℕ}
    (WV : W ⊆ V) (ne : W.Nonempty) (d1 : 1 ≤ d)
    (deg : ∀ v ∈ W, d ≤ (outN D W v).card)
    (hN : 2 * W.card ≤ q * (d + 1)) : ¬ QFree D V q :=
  chvatal_szemeredi_sub WV ne d1 deg (by
    have : (q + 1) * (d + 1) = q * (d + 1) + (d + 1) := by ring
    omega)

/-! ## Deliverable A.5: One-Step Average-Degree & Two-Degree Boost to Chvátal–Szemerédi -/

/-- **Boosted Chvátal–Szemerédi (Deliverable A.5):** If `3 ≤ q`, `1 ≤ d`, `∀ v ∈ V, d ≤ |outN D V v|`,
and the average out-degree exceeds `d_in - 1` (`|V| * (d_in - 1) < ∑ |outN|`), then
`(q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * V.card`. -/
theorem chvatal_szemeredi_boost {D : CH.Digraph} {V : Finset ℕ} {q d d_in : ℕ}
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (d_in1 : 1 ≤ d_in) (ne : V.Nonempty)
    (deg : ∀ v ∈ V, d ≤ (outN D V v).card)
    (havg : V.card * (d_in - 1) < ∑ v ∈ V, (outN D V v).card)
    (free : QFree D V q) :
    (q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * V.card := by
  have hsum_in : V.card * (d_in - 1) < ∑ u ∈ V, (inN D V u).card := by
    rwa [sum_inN_eq_sum_outN]
  obtain ⟨u, uV, hu_in⟩ := exists_ge_of_sum_gt ne hsum_in
  have hu_in' : d_in ≤ (inN D V u).card := by omega
  obtain ⟨D', V', hV'ne, hV'card, hdeg', hfree'⟩ :=
    cs_reduction_step q3 d1 free deg uV hu_in'
  have hcs := chvatal_szemeredi (q - 2) D' V' d hV'ne d1 hdeg' hfree'
  have hqeq : q - 2 + 1 = q - 1 := by omega
  rw [hqeq] at hcs
  omega

/-- **Two-degree Chvátal–Szemerédi (Deliverable A.5):** On `W = A ∪ B` (disjoint) with out-degree
`≥ r` on `A` and `≥ d` on `B` (`1 ≤ d ≤ r`), any `d_in ≥ 1` with
`|W| * (d_in - 1) < |A| * r + |B| * d` forces `(q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * |W|`. -/
theorem chvatal_szemeredi_two_deg {D : CH.Digraph} {V A B : Finset ℕ} {q r d d_in : ℕ}
    (disj : Disjoint A B) (AV : A ⊆ V) (BV : B ⊆ V)
    (q3 : 3 ≤ q) (d1 : 1 ≤ d) (dr : d ≤ r) (d_in1 : 1 ≤ d_in) (ne : (A ∪ B).Nonempty)
    (degA : ∀ v ∈ A, r ≤ (outN D (A ∪ B) v).card)
    (degB : ∀ v ∈ B, d ≤ (outN D (A ∪ B) v).card)
    (havg : (A.card + B.card) * (d_in - 1) < A.card * r + B.card * d)
    (free : QFree D V q) :
    (q - 1) * (d + 1) + 2 * (d_in + 1) ≤ 2 * (A.card + B.card) := by
  set W := A ∪ B with hWdef
  have hWcard : W.card = A.card + B.card := card_union_of_disjoint disj
  have hdeg : ∀ v ∈ W, d ≤ (outN D W v).card := by
    intro v hv
    rcases mem_union.mp hv with hA | hB
    · exact dr.trans (degA v hA)
    · exact degB v hB
  have hsum : A.card * r + B.card * d ≤ ∑ v ∈ W, (outN D W v).card := by
    rw [hWdef, Finset.sum_union disj]
    have hA : A.card * r ≤ ∑ v ∈ A, (outN D (A ∪ B) v).card := by
      have := Finset.sum_le_sum (fun v hv => degA v hv)
      simpa [Finset.sum_const, smul_eq_mul] using this
    have hB : B.card * d ≤ ∑ v ∈ B, (outN D (A ∪ B) v).card := by
      have := Finset.sum_le_sum (fun v hv => degB v hv)
      simpa [Finset.sum_const, smul_eq_mul] using this
    omega
  have hres := chvatal_szemeredi_boost q3 d1 d_in1 ne hdeg (by rw [hWcard]; omega)
    (free.mono_set (union_subset AV BV))
  rwa [hWcard] at hres

/-! ## Deliverable A.6: Abstract Inductive HX (`ShortCycle` + `hx_abstract` + Suffix HX) -/

/-- Abstract short-cycle bound: every nonempty digraph on at most `N` vertices with minimum
out-degree `≥ d` contains a directed cycle of length at most `ℓ` (`¬ QFree D W ℓ`).
Plugs in Chvátal–Szemerédi (`shortCycle_of_cs`), or CH itself at smaller degree `d < r`. -/
def ShortCycle (N d ℓ : ℕ) : Prop :=
  ∀ (D : CH.Digraph) (W : Finset ℕ), W.Nonempty → W.card ≤ N →
    (∀ v ∈ W, d ≤ (outN D W v).card) → ¬ QFree D W ℓ

/-- Non-trivial unconditional instance of `ShortCycle` from `chvatal_szemeredi`. -/
theorem shortCycle_of_cs {N d q : ℕ} (d1 : 1 ≤ d) (hN : 2 * N < (q + 1) * (d + 1)) :
    ShortCycle N d q := fun D W ne hW deg free => by
  have := chvatal_szemeredi q D W d ne d1 deg free
  omega

/-- **Abstract Suffix High-Excess Law (`hx_abstract_suffix`, Deliverable A.5 + A.6):**
Given a forward-closed suffix `L j … L k` (`1 ≤ j ≤ k`, `t + 1 ≤ r`) with `ShortCycle` at
`N = ∑_{i=j}^k |L i|`, `d = t + 1`, `ℓ = q`, some `z ∈ L k` has at most `t` heads outside `L (k + 1)`,
so `r ≤ |L (k + 1)| + t`. -/
theorem hx_abstract_suffix {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r j k t : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (jk : j ≤ k) (_j1 : 1 ≤ j) (tr : t + 1 ≤ r)
    (quota : ∀ i, j ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, j ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, j ≤ m ∧ m ≤ i + 1 ∧ x ∈ L m)
    (ne : (L k).Nonempty)
    (sc : ShortCycle (∑ i ∈ Icc j k, (L i).card) (t + 1) q) :
    ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t := by
  classical
  set W := (Icc j k).biUnion L with hWdef
  have hWV : W ⊆ V := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    exact sub i hi
  have hWcard : W.card ≤ ∑ i ∈ Icc j k, (L i).card := card_biUnion_le
  have hWne : W.Nonempty := by
    obtain ⟨z, zm⟩ := ne
    exact ⟨z, mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨jk, le_rfl⟩, zm⟩⟩
  have hex : ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t := by
    by_contra h
    push Not at h
    refine sc D W hWne hWcard ?_ (free.mono_set hWV)
    intro v hv
    obtain ⟨i, hiIcc, vi⟩ := mem_biUnion.mp hv
    obtain ⟨ji, ik⟩ := mem_Icc.mp hiIcc
    by_cases eik : i = k
    · subst eik
      have hv_gt : t + 1 ≤ (outN D V v \ L (i + 1)).card := h v vi
      refine hv_gt.trans (card_le_card ?_)
      intro y hy
      obtain ⟨yo, ynot⟩ := mem_sdiff.mp hy
      obtain ⟨m, jm, mle, ym⟩ := step i ji le_rfl v vi y yo
      have hmk : m ≤ i := by
        by_contra hc
        have : m = i + 1 := by omega
        subst this; exact ynot ym
      exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨jm, hmk⟩, ym⟩, (mem_outN.mp yo).2⟩
    · refine tr.trans ((quota i ji ik v vi).trans (card_le_card ?_))
      intro y yo
      obtain ⟨m, jm, mle, ym⟩ := step i ji ik v vi y yo
      exact mem_outN.mpr ⟨mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨jm, by omega⟩, ym⟩, (mem_outN.mp yo).2⟩
  obtain ⟨z, zm, hz⟩ := hex
  have hpay : r ≤ (L (k + 1)).card + t := by
    have hq := quota k jk le_rfl z zm
    have hsp : outN D V z ⊆ (outN D V z \ L (k + 1)) ∪ L (k + 1) := fun w hw => by
      by_cases h1 : w ∈ L (k + 1)
      · exact mem_union_right _ h1
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hw, h1⟩)
    have c1 := card_le_card hsp
    have c2 := card_union_le (outN D V z \ L (k + 1)) (L (k + 1))
    omega
  exact ⟨z, zm, hz, hpay⟩

/-- **Abstract High-Excess Law (`hx_abstract`, Deliverable A.6):**
No flatness, no shape, no `keep`, no range condition, works on the diagonal (`k + 1 ≤ q`). -/
theorem hx_abstract {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k t u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q) (tr : t + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m)
    (ne : (L k).Nonempty)
    (sc : ShortCycle (∑ i ∈ Icc 1 k, (L i).card) (t + 1) q) :
    ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t := by
  refine hx_abstract_suffix free sub k1 le_rfl tr quota ?_ ne sc
  intro i i1 ik v vi x xo
  obtain ⟨m, mle, xm⟩ := step i i1 ik v vi x xo
  rcases Nat.eq_zero_or_pos m with rfl | mpos
  · have e := walk_zero (depth 0 (by omega) x xm)
    have wk := depth i ik v vi
    rw [e] at wk
    exact (free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)).elim
  · exact ⟨m, mpos, mle, xm⟩

/-! ## Deliverable A.2: Concrete High-Excess Law (`hx_floor`, `hx_no_dip`, `hx_two_deg_no_dip`) -/

/-- **High-Excess Law (`hx_floor`, Deliverable A.2):**
In the layered vocabulary of `CumFloorLaw` (no flatness, no shape, no `keep`, no range condition,
works on the diagonal!): if `k + 1 ≤ q`, `t + 1 ≤ r`, and
`2 * (∑ i ∈ Icc 1 k, (L i).card) < (q + 1) * (t + 2)`, then some `z ∈ L k` has at most `t` heads
outside `L (k + 1)`, so **`r ≤ (L (k + 1)).card + t`**. -/
theorem hx_floor {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k t u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q) (tr : t + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m)
    (ne : (L k).Nonempty)
    (hsum : 2 * (∑ i ∈ Icc 1 k, (L i).card) < (q + 1) * (t + 2)) :
    ∃ z ∈ L k, (outN D V z \ L (k + 1)).card ≤ t ∧ r ≤ (L (k + 1)).card + t :=
  hx_abstract free sub k1 kq tr depth quota step ne
    (shortCycle_of_cs (by omega) (by simpa [Nat.add_assoc] using hsum))

/-- **Climb-ready High-Excess Law (`hx_no_dip`, Deliverable A.2):**
Refutes `(L (k + 1)).card + t + 1 ≤ r` whenever `2 * (∑_{i=1}^k |L i|) < (q + 1) * (t + 2)`
(including Brief 3's `2 * (∑ |L i|) ≤ q * (t + 2)`). In particular, setting `t = E_k` kills any
profile `(w_1..w_k | next ≤ r - E_k - 1)` when `2 * Σ w_i < (q + 1) * (E_k + 2)`. -/
theorem hx_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k t u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q) (tr : t + 1 ≤ r)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m)
    (ne : (L k).Nonempty)
    (hsum : 2 * (∑ i ∈ Icc 1 k, (L i).card) < (q + 1) * (t + 2))
    (hdip : (L (k + 1)).card + t + 1 ≤ r) : False := by
  obtain ⟨_, _, _, hpay⟩ := hx_floor free sub k1 kq tr depth quota step ne hsum
  omega

/-- **Two-Degree High-Excess Law (`hx_two_deg_no_dip`, Deliverable A.5 + A.2):**
Uses the higher out-degree `≥ r` on the lower layers `A = L 1 ∪ … ∪ L (k - 1)` versus `≥ t + 1`
on `L k` via `chvatal_szemeredi_two_deg` to shrink the open excess window. -/
theorem hx_two_deg_no_dip {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k t d_in u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (k1 : 1 ≤ k) (kq : k + 1 ≤ q) (q3 : 3 ≤ q)
    (tr : t + 1 ≤ r) (d_in1 : 1 ≤ d_in)
    (depth : ∀ i, i ≤ k → ∀ x ∈ L i, Walk D V u x i)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m)
    (ne : (L k).Nonempty)
    (havg : (∑ i ∈ Icc 1 k, (L i).card) * (d_in - 1) <
      (∑ i ∈ Icc 1 (k - 1), (L i).card) * r + (L k).card * (t + 1))
    (hbound : 2 * (∑ i ∈ Icc 1 k, (L i).card) < (q - 1) * (t + 2) + 2 * (d_in + 1))
    (hdip : (L (k + 1)).card + t + 1 ≤ r) : False := by
  classical
  set A := (Icc 1 (k - 1)).biUnion L with hAdef
  set B := L k with hBdef
  have hdisjAB : Disjoint A B := by
    rw [hAdef, Finset.disjoint_biUnion_left]
    intro i hi
    obtain ⟨_, hik⟩ := mem_Icc.mp hi
    exact disj i k (by omega)
  have hAcard : A.card = ∑ i ∈ Icc 1 (k - 1), (L i).card :=
    card_biUnion (fun i _ j _ hij => disj i j hij)
  have hSumSplit : ∑ i ∈ Icc 1 k, (L i).card = A.card + B.card := by
    rw [hAcard, hBdef]
    have hmem : k ∈ Icc 1 k := mem_Icc.mpr ⟨k1, le_rfl⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have her : (Icc 1 k).erase k = Icc 1 (k - 1) := by
      ext x; simp only [mem_erase, mem_Icc]; omega
    rw [her]; omega
  have hAV : A ⊆ V := by
    intro v hv; obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv; exact sub i hi
  have hBV : B ⊆ V := sub k
  have hnoRoot : ∀ i, 1 ≤ i → i ≤ k → ∀ v ∈ L i, ∀ x ∈ outN D V v, x ∉ L 0 := by
    intro i i1 ik v vi x xo x0
    have e := walk_zero (depth 0 (by omega) x x0)
    have wk := depth i ik v vi
    rw [e] at wk
    exact free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
  have hdegA : ∀ v ∈ A, r ≤ (outN D (A ∪ B) v).card := by
    intro v hv
    obtain ⟨i, hi, vi⟩ := mem_biUnion.mp hv
    obtain ⟨i1, ik1⟩ := mem_Icc.mp hi
    refine (quota i i1 (by omega) v vi).trans (card_le_card ?_)
    intro y yo
    obtain ⟨m, mle, ym⟩ := step i i1 (by omega) v vi y yo
    rcases Nat.eq_zero_or_pos m with rfl | mpos
    · exact (hnoRoot i i1 (by omega) v vi y yo ym).elim
    · refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      by_cases hmk : m = k
      · subst hmk; exact mem_union_right _ ym
      · exact mem_union_left _ (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨mpos, by omega⟩, ym⟩)
  have hdegB : ∀ v ∈ B, t + 1 ≤ (outN D (A ∪ B) v).card := by
    intro v vi
    have hq := quota k k1 le_rfl v vi
    have hsp : outN D V v ⊆ outN D (A ∪ B) v ∪ L (k + 1) := by
      intro y yo
      obtain ⟨m, mle, ym⟩ := step k k1 le_rfl v vi y yo
      rcases Nat.eq_zero_or_pos m with rfl | mpos
      · exact (hnoRoot k k1 le_rfl v vi y yo ym).elim
      · by_cases hmk1 : m = k + 1
        · subst hmk1; exact mem_union_right _ ym
        · refine mem_union_left _ (mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩)
          by_cases hmk : m = k
          · subst hmk; exact mem_union_right _ ym
          · exact mem_union_left _ (mem_biUnion.mpr ⟨m, mem_Icc.mpr ⟨mpos, by omega⟩, ym⟩)
    have c1 := card_le_card hsp
    have c2 := card_union_le (outN D (A ∪ B) v) (L (k + 1))
    omega
  have hne : (A ∪ B).Nonempty := by obtain ⟨z, zm⟩ := ne; exact ⟨z, mem_union_right _ zm⟩
  have hres := chvatal_szemeredi_two_deg hdisjAB hAV hBV q3 (by omega) tr d_in1 hne hdegA hdegB
    (by rw [← hSumSplit, hAcard]; exact havg) free
  rw [← hSumSplit] at hres
  have : t + 1 + 1 = t + 2 := by omega
  rw [this] at hres
  omega

/-! ## Deliverable A.3: Full Unconditional Radius-3 Floor for ALL `4 ≤ r ≤ q` -/

/-- **Full Unconditional Radius-3 Floor (`radius3_floor_all_r4`, Deliverable A.3):**
For **ALL `4 ≤ r ≤ q`** (zero exceptions — covers `r = 4` and `r = 5` as well as `r ≥ 6`, on the
diagonal and above!), every root `u` of every `q`-free digraph with `|L 1| = r` and out-degree
`≥ r` on `L 1 ∪ L 2` satisfies **`2 * r ≤ (L 2).card + (L 3).card`**!

Proof splits cleanly into 5 exhaustive cases:
1. `|L 2| = r` → `local_cv` gives `|L 3| ≥ r`.
2. `r + 1 ≤ |L 2| ≤ q + 1` → `lcv2` gives `|L 3| ≥ r - 1`.
3. `|L 2| = q + 2` → `hx_two_deg_no_dip` (`chvatal_szemeredi_boost`!) gives `|L 3| ≥ 2 * r - (q + 2)`.
4. `q + 3 ≤ |L 2| ≤ 2 * r - 1` → `hx_no_dip` (exact `chvatal_szemeredi`!) gives `|L 3| ≥ 2 * r - |L 2|`.
5. `2 * r ≤ |L 2|` → trivial. -/
theorem radius3_floor_all_r4 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (hL1 : (L 1).card = r)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m) :
    2 * r ≤ (L 2).card + (L 3).card := by
  classical
  have hnoRoot : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, x ∉ L 0 := by
    intro i i1 i2 v vi x xo x0
    have e := walk_zero (depth 0 (by omega) x x0)
    have wk := depth i i2 v vi
    rw [e] at wk
    exact free x (i + 1) (by omega) (by omega) (wk.snoc (mem_outN.mp xo).1 (mem_outN.mp xo).2)
  -- First, `|L 2| ≥ r` because `L 1` is acyclic of size `r ≤ q` so its sink sends all `≥ r` heads to `L 2`
  have hL2_ge : r ≤ (L 2).card := by
    obtain ⟨h, hh⟩ := exists_rank (D := D) (L 1) (free.mono_set (sub 1)) (by omega)
    obtain ⟨s, s1, smax⟩ := exists_max_image (L 1) h (card_pos.mp (by omega))
    have hsub : outN D V s ⊆ L 2 := by
      intro y yo
      obtain ⟨m, mle, ym⟩ := step 1 le_rfl (by omega) s s1 y yo
      rcases Nat.eq_zero_or_pos m with rfl | mpos
      · exact (hnoRoot 1 le_rfl (by omega) s s1 y yo ym).elim
      · by_cases hm1 : m = 1
        · subst hm1
          have := hh s s1 y ym (mem_outN.mp yo).2
          have := smax y ym
          omega
        · have : m = 2 := by omega
          rwa [← this]
    exact (quota 1 le_rfl (by omega) s s1).trans (card_le_card hsub)
  have hL2_ne : (L 2).Nonempty := card_pos.mp (by omega)
  have hWsub : L 1 ∪ L 2 ⊆ V := union_subset (sub 1) (sub 2)
  have hdeg1 : ∀ a ∈ L 1, r ≤ (outN D (L 1 ∪ L 2) a).card := by
    intro a a1
    refine (quota 1 le_rfl (by omega) a a1).trans (card_le_card ?_)
    intro y yo
    obtain ⟨m, mle, ym⟩ := step 1 le_rfl (by omega) a a1 y yo
    rcases Nat.eq_zero_or_pos m with rfl | mpos
    · exact (hnoRoot 1 le_rfl (by omega) a a1 y yo ym).elim
    · refine mem_outN.mpr ⟨?_, (mem_outN.mp yo).2⟩
      rcases (show m = 1 ∨ m = 2 by omega) with rfl | rfl
      · exact mem_union_left _ ym
      · exact mem_union_right _ ym
  have hL2_split : ∀ b ∈ L 2, outN D V b ⊆ outN D (L 1 ∪ L 2) b ∪ L 3 := by
    intro b b2 y yo
    obtain ⟨m, mle, ym⟩ := step 2 (by omega) le_rfl b b2 y yo
    rcases Nat.eq_zero_or_pos m with rfl | mpos
    · exact (hnoRoot 2 (by omega) le_rfl b b2 y yo ym).elim
    · rcases (show m = 1 ∨ m = 2 ∨ m = 3 by omega) with rfl | rfl | rfl
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_left _ ym, (mem_outN.mp yo).2⟩)
      · exact mem_union_left _ (mem_outN.mpr ⟨mem_union_right _ ym, (mem_outN.mp yo).2⟩)
      · exact mem_union_right _ ym
  -- Case 5: `2 * r ≤ |L 2|`
  by_cases hbig : 2 * r ≤ (L 2).card
  · omega
  -- Case 1: `|L 2| = r` -> `local_cv` gives `|L 3| ≥ r`
  by_cases hflat : (L 2).card = r
  · by_contra hlt
    have hdeg2 : ∀ b ∈ L 2, (outN D (L 1 ∪ L 2) b).Nonempty := by
      intro b b2
      have c1 := card_le_card (hL2_split b b2)
      have c2 := card_union_le (outN D (L 1 ∪ L 2) b) (L 3)
      have := quota 2 (by omega) le_rfl b b2
      exact card_pos.mp (by omega)
    exact local_cv (disj 1 2 (by omega)) (free.mono_set hWsub) (by omega) rq hL1 (by omega)
      hdeg1 hdeg2
  -- Case 2: `r + 1 ≤ |L 2| ≤ q + 1` -> `lcv2` gives `|L 3| ≥ r - 1`
  by_cases hmid : (L 2).card ≤ q + 1
  · by_contra hlt
    have hdeg2 : ∀ b ∈ L 2, 2 ≤ (outN D (L 1 ∪ L 2) b).card := by
      intro b b2
      have c1 := card_le_card (hL2_split b b2)
      have c2 := card_union_le (outN D (L 1 ∪ L 2) b) (L 3)
      have := quota 2 (by omega) le_rfl b b2
      omega
    exact lcv2 (disj 1 2 (by omega)) (free.mono_set hWsub) r4 rq hL1 hmid hdeg1 hdeg2
  -- Remaining cases: `q + 2 ≤ |L 2| ≤ 2 * r - 1`. Set `t = |L 2| - r` (`q - r + 2 ≤ t ≤ r - 1`).
  by_contra hlt
  set t := (L 2).card - r with htdef
  have hsum_eq : ∑ i ∈ Icc 1 2, (L i).card = r + (L 2).card := by
    have h12 : Icc 1 2 = {1, 2} := by decide
    rw [h12, sum_pair (by omega), hL1]
  have hsum1 : ∑ i ∈ Icc 1 (2 - 1), (L i).card = r := by
    have h11 : Icc 1 (2 - 1) = {1} := by decide
    rw [h11, sum_singleton, hL1]
  -- Case 3: diagonal `q = r` with `|L 2| = r + 2` (`t = 2`) -> `hx_two_deg_no_dip` with `d_in = 4`!
  by_cases hdiag2 : q = r ∧ (L 2).card = r + 2
  · obtain ⟨hqr, hL2r2⟩ := hdiag2
    have ht2 : t = 2 := by omega
    refine hx_two_deg_no_dip free sub (by omega) (by omega) (by omega) (by omega) (by omega)
      depth disj quota step hL2_ne (d_in := 4) (t := 2) ?_ ?_ (by show (L 3).card + 2 + 1 ≤ r; omega)
    · rw [hsum_eq, hsum1, hL2r2]
      have h4r : 4 * r ≤ r * r := Nat.mul_le_mul_right r r4
      omega
    · rw [hsum_eq, hL2r2, hqr]; omega
  · -- Case 4: either `q ≥ r + 1, |L 2| ≥ q + 2`, or `q = r, |L 2| ≥ r + 3` -> `t ≥ 3` -> exact `hx_no_dip`!
    refine hx_no_dip free sub (by omega) (by omega) (by omega) depth quota step hL2_ne (t := t)
      ?_ (by show (L 3).card + t + 1 ≤ r; omega)
    rw [hsum_eq]
    have ht3 : 3 ≤ t := by omega
    have h1 : (r + 1) * (t + 2) ≤ (q + 1) * (t + 2) := Nat.mul_le_mul_right (t + 2) (by omega)
    have h2 : 3 * r ≤ t * r := Nat.mul_le_mul_right r ht3
    have h3 : (r + 1) * (t + 2) = t * r + 2 * r + t + 2 := by ring
    omega

/-- **Radius-3 Ball Floor (`ball3_floor_all_r4`, Deliverable A.3):**
For all `4 ≤ r ≤ q`, `1 + 3 * r ≤ 1 + (L 1).card + (L 2).card + (L 3).card`. -/
theorem ball3_floor_all_r4 {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r u : ℕ}
    (free : QFree D V q) (sub : ∀ i, L i ⊆ V) (r4 : 4 ≤ r) (rq : r ≤ q)
    (depth : ∀ i, i ≤ 2 → ∀ x ∈ L i, Walk D V u x i)
    (hL1 : (L 1).card = r)
    (disj : ∀ i j, i ≠ j → Disjoint (L i) (L j))
    (quota : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, r ≤ (outN D V v).card)
    (step : ∀ i, 1 ≤ i → i ≤ 2 → ∀ v ∈ L i, ∀ x ∈ outN D V v, ∃ m, m ≤ i + 1 ∧ x ∈ L m) :
    1 + 3 * r ≤ 1 + (L 1).card + (L 2).card + (L 3).card := by
  have h := radius3_floor_all_r4 free sub r4 rq depth hL1 disj quota step
  omega

#print axioms chvatal_szemeredi
#print axioms chvatal_szemeredi_sub
#print axioms chvatal_szemeredi_boost
#print axioms chvatal_szemeredi_two_deg
#print axioms hx_abstract
#print axioms hx_floor
#print axioms hx_no_dip
#print axioms hx_two_deg_no_dip
#print axioms radius3_floor_all_r4
#print axioms ball3_floor_all_r4

end LeanCH.BR.ExtHX

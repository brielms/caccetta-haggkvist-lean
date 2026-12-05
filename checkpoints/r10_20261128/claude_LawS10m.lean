import checkpoints.r10_20261128.claude_LawS9m
-- claude: module-path copy of claude_LawS10.lean (the original imports bare oleans).

/-!
# Law S, part 12 (claude, 2 Dec): the closure bound `|Tl P| ≤ e_P` for shallow tails (shortest cycle).

`sink_misses` (local): `Y`, `A` disjoint, `T ⊆ A`, `Y ∪ A` q-free with `|Y| + |A| + 1 ≤ q + r`; every sink of `Y`
(no head in `Y`) has `≥ r` heads in `A`; every `t ∈ T` has a head in `T` or in `Y`. Then some sink of `Y` has
no head in `T`.
Proof: otherwise, in the digraph `H` = `D` minus the arcs from non-sinks of `Y` into `A`, every vertex of
`Y ∪ T` has a successor; a shortest `H`-cycle passes from `Y` to `T` at a sink `σ`; `σ` has exactly one head
on the cycle, so `≥ r - 1` heads of `σ` in `A` are off it and the cycle has `≤ |Y| + |A| - r + 1 ≤ q` vertices.

`GP.Tl_shallow`: if every tail of `L P` has a head in the core `Yc (P-1)` and that core is nonempty, then
`|Tl P| + r ≤ |L P|`. No range condition, no floors below, no fan.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS10
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS9

theorem walk_dsub {D H : CH.Digraph} {W : Finset ℕ} (hs : ∀ a b, H a b = true → D a b = true) {a b m : ℕ}
    (w : Walk H W a b m) : Walk D W a b m := by
  induction w with
  | refl a => exact .refl a
  | step hb hab _ ih => exact .step hb (hs _ _ hab) ih

theorem F_per_mul {F : ℕ → ℕ} {g : ℕ} (per : ∀ n, F (n + g) = F n) : ∀ k m, F (m + g * k) = F m := by
  intro k
  induction k with
  | zero => intro m; simp
  | succ k ih => intro m; rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]

/-- **Sink misses the closure (local shortest-cycle lemma).** -/
theorem sink_misses {D : CH.Digraph} {q r : ℕ} {Y A T : Finset ℕ} (disj : Disjoint Y A) (TA : T ⊆ A)
    (free : QFree D (Y ∪ A) q) (hY : Y.card ≤ q) (hA : A.card ≤ q) (hW : Y.card + A.card + 1 ≤ q + r)
    (sinkDeg : ∀ σ ∈ Y, (∀ y ∈ Y, ¬ D σ y = true) → r ≤ (A.filter (fun x => D σ x = true)).card)
    (Tstep : ∀ t ∈ T, (∃ x ∈ T, D t x = true) ∨ (∃ y ∈ Y, D t y = true))
    (hne : Y.Nonempty) :
    ∃ σ ∈ Y, (∀ y ∈ Y, ¬ D σ y = true) ∧ ∀ x ∈ T, ¬ D σ x = true := by
  classical
  by_contra hno
  have hit : ∀ σ ∈ Y, (∀ y ∈ Y, ¬ D σ y = true) → ∃ x ∈ T, D σ x = true := by
    intro σ σY sk
    by_contra h
    exact hno ⟨σ, σY, sk, fun x xT a => h ⟨x, xT, a⟩⟩
  let ns : ℕ → Prop := fun a => a ∈ Y ∧ ∃ y ∈ Y, D a y = true
  let H : CH.Digraph := fun a b => D a b && (if ns a then decide (b ∈ Y) else true)
  have hs : ∀ a b, H a b = true → D a b = true := fun a b h => ((Bool.and_eq_true _ _).mp h).1
  have Hns : ∀ a b, ns a → H a b = true → b ∈ Y := by
    intro a b hn h
    have h2 := ((Bool.and_eq_true _ _).mp h).2
    simp only [hn, ↓reduceIte] at h2
    exact of_decide_eq_true h2
  have HD : ∀ a b, ¬ ns a → D a b = true → H a b = true := by
    intro a b hn hab
    show (D a b && (if ns a then decide (b ∈ Y) else true)) = true
    simp [hn, hab]
  have HY : ∀ a b, D a b = true → b ∈ Y → H a b = true := by
    intro a b hab hb
    by_cases hn : ns a
    · show (D a b && (if ns a then decide (b ∈ Y) else true)) = true
      simp [hn, hab, hb]
    · exact HD a b hn hab
  have TY : ∀ x ∈ T, x ∉ Y := fun x xT xY => disjoint_left.mp disj xY (TA xT)
  set W := Y ∪ T with hWdef
  have WA : W ⊆ Y ∪ A := union_subset_union (Subset.refl _) TA
  have freeH : QFree H W q := fun a ℓ h1 hl w => free a ℓ h1 hl (walk_dsub hs (w.mono WA))
  have nosink : ∀ v ∈ W, ∃ z ∈ W, H v z = true := by
    intro v vm
    rcases mem_union.mp vm with vY | vT
    · by_cases hn : ns v
      · obtain ⟨-, y, yY, a⟩ := hn
        exact ⟨y, mem_union_left _ yY, HY v y a yY⟩
      · obtain ⟨x, xT, a⟩ := hit v vY (fun y yY a => hn ⟨vY, y, yY, a⟩)
        exact ⟨x, mem_union_right _ xT, HD v x hn a⟩
    · have hn : ¬ ns v := fun h => TY v vT h.1
      rcases Tstep v vT with ⟨x, xT, a⟩ | ⟨y, yY, a⟩
      · exact ⟨x, mem_union_right _ xT, HD v x hn a⟩
      · exact ⟨y, mem_union_left _ yY, HY v y a yY⟩
  have hneW : W.Nonempty := hne.mono subset_union_left
  have ex : ∃ g, ∃ c, 1 ≤ g ∧ Walk H W c c g := by
    by_contra hno'
    have fr : QFree H W W.card := fun a ℓ h1 _ w => hno' ⟨ℓ, a, h1, w⟩
    obtain ⟨t, tm, ht⟩ := exists_sink fr hneW le_rfl
    obtain ⟨z, zm, hz⟩ := nosink t tm
    exact ht z zm hz
  obtain ⟨g, ⟨c, g1, wc⟩, gmin⟩ : ∃ g, (∃ c, 1 ≤ g ∧ Walk H W c c g) ∧
      ∀ ℓ, ℓ < g → ∀ c, 1 ≤ ℓ → ¬ Walk H W c c ℓ :=
    ⟨Nat.find ex, Nat.find_spec ex, fun ℓ hl c h1 w => Nat.find_min ex hl ⟨c, h1, w⟩⟩
  have gq : q + 1 ≤ g := by
    by_contra h
    exact freeH c g g1 (by omega) wc
  have q1 : 1 ≤ q := by have := card_pos.mpr hne; omega
  obtain ⟨F, -, per, arcF⟩ := periodic_of_closed (by omega) wc
  have minw : ∀ c ℓ, 1 ≤ ℓ → ℓ < g → ¬ Walk H W c c ℓ :=
    fun c ℓ h1 hl w => gmin ℓ hl c h1 w
  set C := (range g).image F with hC
  have Ccard : C.card = g := cycle_card arcF minw per (by omega)
  have memF : ∀ n, F n ∈ W := by
    intro n
    have := (arcF (n + g - 1)).1
    rwa [show n + g - 1 + 1 = n + g by omega, per] at this
  have CW : C ⊆ W := by
    intro w wm
    obtain ⟨n, -, rfl⟩ := mem_image.mp wm
    exact memF n
  obtain ⟨j, jg, jT⟩ : ∃ j, j < g ∧ F j ∈ T := by
    by_contra h
    have : C ⊆ Y := by
      intro w wm
      obtain ⟨n, nm, rfl⟩ := mem_image.mp wm
      rcases mem_union.mp (memF n) with h1 | h1
      · exact h1
      · exact absurd ⟨n, mem_range.mp nm, h1⟩ h
    have := card_le_card this
    omega
  obtain ⟨j', j'g, j'Y⟩ : ∃ j, j < g ∧ F j ∈ Y := by
    by_contra h
    have : C ⊆ A := by
      intro w wm
      obtain ⟨n, nm, rfl⟩ := mem_image.mp wm
      rcases mem_union.mp (memF n) with h1 | h1
      · exact absurd ⟨n, mem_range.mp nm, h1⟩ h
      · exact TA h1
    have := card_le_card this
    omega
  have exT : ∃ n, F (j' + n) ∈ T := ⟨j + g - j', by rw [show j' + (j + g - j') = j + g by omega, per]; exact jT⟩
  set m := Nat.find exT with hm
  have mT : F (j' + m) ∈ T := Nat.find_spec exT
  have m0 : m ≠ 0 := by
    intro e; rw [e, Nat.add_zero] at mT; exact TY _ mT j'Y
  have mY : F (j' + (m - 1)) ∈ Y := by
    have nT : F (j' + (m - 1)) ∉ T := Nat.find_min exT (show m - 1 < m by omega)
    rcases mem_union.mp (memF (j' + (m - 1))) with h1 | h1
    · exact h1
    · exact absurd h1 nT
  set i' := j' + (m - 1) with hi'
  have i'1 : i' + 1 = j' + m := by omega
  set i := i' % g with hi
  have ig : i < g := Nat.mod_lt _ (by omega)
  have Fi : F i = F i' := by
    have := F_per_mul per (i' / g) (i' % g)
    rw [Nat.mod_add_div] at this
    exact this.symm
  have Fi1 : F (i + 1) = F (i' + 1) := by
    have := F_per_mul per (i' / g) (i' % g + 1)
    rw [Nat.add_right_comm, Nat.mod_add_div] at this
    exact this.symm
  have σY : F i ∈ Y := by rw [Fi]; exact mY
  have σ1T : F (i + 1) ∈ T := by rw [Fi1, i'1]; exact mT
  have nsσ : ¬ ns (F i) := fun hn => TY _ σ1T (Hns _ _ hn (arcF i).2)
  have sk : ∀ y ∈ Y, ¬ D (F i) y = true := fun y yY a => nsσ ⟨σY, y, yY, a⟩
  set S := A.filter (fun x => D (F i) x = true) with hS
  have Sr : r ≤ S.card := sinkDeg _ σY sk
  have one : S ∩ C ⊆ {F (i + 1)} := by
    intro w wm
    obtain ⟨wS, wC⟩ := mem_inter.mp wm
    obtain ⟨wA, wa⟩ := mem_filter.mp wS
    obtain ⟨jj, jm, rfl⟩ := mem_image.mp wC
    obtain ⟨d, d1, d2, e⟩ := F_reach arcF minw per ig ⟨jj, mem_range.mp jm, rfl⟩
      (.step (memF jj) (HD _ _ nsσ wa) (.refl _)) le_rfl
    obtain rfl : d = 1 := by omega
    exact mem_singleton.mpr e.symm
  have c1 := (card_le_card one).trans (card_singleton _).le
  have sp := card_inter_add_card_sdiff S C
  have off : S \ C ⊆ A \ C := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
  have c2 := card_le_card off
  have sp2 := card_inter_add_card_sdiff A C
  have Csub : C ⊆ Y ∪ (A ∩ C) := by
    intro w wC
    rcases mem_union.mp (CW wC) with h1 | h1
    · exact mem_union_left _ h1
    · exact mem_union_right _ (mem_inter.mpr ⟨TA h1, wC⟩)
  have c3 := (card_le_card Csub).trans (card_union_le _ _)
  rw [Ccard] at c3
  omega

end LeanCH.BR.ClaudeLawS10

namespace LeanCH.BR.ClaudeLawS6.GP
open Finset BRq2 BRq3 LeanCH.BR.ExtUniformFar LeanCH.BR.ClaudeLawS6 LeanCH.BR.ClaudeLawS8 LeanCH.BR.ClaudeLawS10
variable {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}

/-- A closure vertex steps inside the closure or is itself a tail. -/
theorem Tl_step {ℓ t : ℕ} (tT : t ∈ Tl D V L ℓ) :
    (∃ x ∈ Tl D V L ℓ, D t x = true) ∨ (t ∈ L ℓ ∧ ¬ outN D V t ⊆ L ℓ ∪ L (ℓ+1)) := by
  obtain ⟨tL, x, xL, n, wk, xt⟩ := mem_Tl.mp tT
  cases wk with
  | refl => exact Or.inr ⟨tL, xt⟩
  | step hb hab w => exact Or.inl ⟨_, mem_Tl.mpr ⟨hb, x, xL, _, w, xt⟩, hab⟩

/-- **Closure bound for shallow tails.** If the core `Yc (P-1)` is nonempty and every tail of `L P` has a head in
it, a clean core vertex of `L (P-1)` misses all of `Tl P`, so `|Tl P| + r ≤ |L P|` (i.e. `|Tl P| ≤ e_P`). -/
theorem Tl_shallow (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (Yne : (Yc D V L (P - 1)).Nonempty)
    (shallow : ∀ c ∈ L P, ¬ outN D V c ⊆ L P ∪ L (P+1) → ∃ w ∈ Yc D V L (P - 1), D c w = true) :
    ∃ σ ∈ Yc D V L (P-1), outN D V σ ⊆ L P \ Tl D V L P := by
  classical
  have bud := H.budget
  have pe := H.pair_excess P2 Pk
  have w1 := H.width_le (j := P-1) (by omega) (by omega)
  have w2 := H.width_le (j := P) (by omega) Pk
  have Yle := card_le_card (Yc_sub (D := D) (V := V) (L := L) (ℓ := P-1))
  have dj : Disjoint (Yc D V L (P-1)) (L P) :=
    disjoint_of_subset_left Yc_sub (H.disj (P-1) P (by omega))
  have clean : ∀ σ ∈ Yc D V L (P-1), (∀ y ∈ Yc D V L (P-1), ¬ D σ y = true) → outN D V σ ⊆ L P := by
    intro σ σY sk x xo
    rcases mem_union.mp (Yc_closed σY xo) with h1 | h1
    · exact absurd (mem_outN.mp xo).2 (sk x h1)
    · rwa [show P - 1 + 1 = P by omega] at h1
  obtain ⟨σ, σY, sk, miss⟩ := sink_misses (D := D) (q := q) (r := r) dj Tl_sub
    (H.free.mono_set (union_subset (Yc_sub.trans (H.sub _)) (H.sub _)))
    (by omega) (by omega) (by omega)
    (by
      intro σ σY sk
      have hq := H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)
      refine hq.trans (card_le_card fun x xo => mem_filter.mpr ⟨clean σ σY sk xo, (mem_outN.mp xo).2⟩))
    (by
      intro t tT
      rcases Tl_step tT with h | ⟨tL, tt⟩
      · exact Or.inl h
      · obtain ⟨w, wY, a⟩ := shallow t tL tt
        exact Or.inr ⟨w, wY, a⟩)
    Yne
  exact ⟨σ, σY, fun x xo => mem_sdiff.mpr ⟨clean σ σY sk xo, fun xT => miss x xT (mem_outN.mp xo).2⟩⟩

/-- Count form: `|Tl P| + r ≤ |L P|`. -/
theorem Tl_shallow_card (H : GP D V L q r k u) {P : ℕ} (P2 : 2 ≤ P) (Pk : P ≤ k - 1)
    (Yne : (Yc D V L (P - 1)).Nonempty)
    (shallow : ∀ c ∈ L P, ¬ outN D V c ⊆ L P ∪ L (P+1) → ∃ w ∈ Yc D V L (P - 1), D c w = true) :
    (Tl D V L P).card + r ≤ (L P).card := by
  obtain ⟨σ, σY, hσ⟩ := H.Tl_shallow P2 Pk Yne shallow
  have := (H.quota (P-1) (by omega) (by omega) σ (Yc_sub σY)).trans (card_le_card hσ)
  rw [card_sdiff_of_subset Tl_sub] at this
  have := card_le_card (Tl_sub (D := D) (V := V) (L := L) (ℓ := P))
  omega

end LeanCH.BR.ClaudeLawS6.GP

namespace LeanCH.BR.ClaudeLawS10
open LeanCH.BR.ClaudeLawS6
#print axioms sink_misses
#print axioms GP.Tl_shallow
#print axioms GP.Tl_shallow_card
end LeanCH.BR.ClaudeLawS10

import checkpoints.r10_20261128.claude_LawS16m
-- claude: module-path copy of claude_LawS17.lean (the original imports bare oleans).

/-!
# Law S, part 19 (claude, 30 Nov): the far-set recurrence `far_rec`.

Fix a target `s`. For a finite set `X` and a budget `t`, `farSet D V s X t` is the set of `v ∈ X` with no walk
`v ⇝ s` of length `≤ t`. One layer step: if `Y` is acyclic (rank `h`), closed (heads in `Y ∪ U`) and every vertex
of `Y` has `≥ r` heads, then the last far vertex of `Y` (in rank order) has its in-layer heads in
`far(Y, t) \ far(Y, t+1)` and its other heads in `far(U, t)`, so
`|far(Y, t+1)| + r ≤ |far(Y, t)| + |far(U, t)|` whenever `far(Y, t+1)` is nonempty.
-/

set_option linter.style.longLine false
namespace LeanCH.BR.ClaudeLawS17
open Finset BRq2 BRq3

/-- `v` reaches `s` by a walk of length at most `t`. -/
def ReachLe (D : CH.Digraph) (V : Finset ℕ) (v s t : ℕ) : Prop := ∃ m, m ≤ t ∧ Walk D V v s m

/-- The vertices of `X` that do not reach `s` within `t` steps. -/
noncomputable def farSet (D : CH.Digraph) (V : Finset ℕ) (s : ℕ) (X : Finset ℕ) (t : ℕ) : Finset ℕ := by
  classical exact X.filter (fun v => ¬ ReachLe D V v s t)

theorem mem_farSet {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} {X : Finset ℕ} {t v : ℕ} :
    v ∈ farSet D V s X t ↔ v ∈ X ∧ ¬ ReachLe D V v s t := by
  classical
  unfold farSet; simp

theorem ReachLe.mono {D : CH.Digraph} {V : Finset ℕ} {v s t t' : ℕ} (h : ReachLe D V v s t) (le : t ≤ t') :
    ReachLe D V v s t' := by
  obtain ⟨m, mt, w⟩ := h; exact ⟨m, mt.trans le, w⟩

theorem farSet_anti {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} {X : Finset ℕ} {t t' : ℕ} (le : t ≤ t') :
    farSet D V s X t' ⊆ farSet D V s X t := by
  intro v hv
  rw [mem_farSet] at hv ⊢
  exact ⟨hv.1, fun h => hv.2 (h.mono le)⟩

theorem farSet_sub {D : CH.Digraph} {V : Finset ℕ} {s : ℕ} {X : Finset ℕ} {t : ℕ} :
    farSet D V s X t ⊆ X := fun _ hv => (mem_farSet.mp hv).1

/-- An arc `v → w` with `w` reaching `s` within `t` gives `v` reaching `s` within `t + 1`. -/
theorem ReachLe.pre {D : CH.Digraph} {V : Finset ℕ} {v w s t : ℕ} (hw : w ∈ outN D V v)
    (h : ReachLe D V w s t) : ReachLe D V v s (t + 1) := by
  obtain ⟨m, mt, wk⟩ := h
  exact ⟨m + 1, by omega, .step (mem_outN.mp hw).1 (mem_outN.mp hw).2 wk⟩

/-- **Far-set recurrence, one layer.** `Y` acyclic under the rank `h`, closed into `Y ∪ U`, out-degree `≥ r`
on `Y`. If some vertex of `Y` misses `s` within `t + 1` steps then
`|far(Y, t+1)| + r ≤ |far(Y, t)| + |far(U, t)|`. -/
theorem far_rec {D : CH.Digraph} {V : Finset ℕ} {s r t : ℕ} {Y U : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → h a < h b)
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ U)
    (quota : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (ne : (farSet D V s Y (t + 1)).Nonempty) :
    (farSet D V s Y (t + 1)).card + r ≤ (farSet D V s Y t).card + (farSet D V s U t).card := by
  classical
  set N1 := farSet D V s Y (t + 1)
  set N0 := farSet D V s Y t
  set NU := farSet D V s U t
  obtain ⟨v, vN, vmax⟩ := N1.exists_max_image h ne
  have vY : v ∈ Y := farSet_sub vN
  have vfar : ¬ ReachLe D V v s (t + 1) := (mem_farSet.mp vN).2
  have sub : outN D V v ⊆ (N0 \ N1) ∪ NU := by
    intro w hw
    have wfar : ¬ ReachLe D V w s t := fun h' => vfar (h'.pre hw)
    rcases mem_union.mp (closed v vY hw) with wY | wU
    · refine mem_union_left _ (mem_sdiff.mpr ⟨mem_farSet.mpr ⟨wY, wfar⟩, fun wN1 => ?_⟩)
      have := vmax w wN1
      have := hr v vY w wY (mem_outN.mp hw).2
      omega
    · exact mem_union_right _ (mem_farSet.mpr ⟨wU, wfar⟩)
  have c1 := (quota v vY).trans (card_le_card sub)
  have c2 := card_union_le (N0 \ N1) NU
  have c3 : (N0 \ N1).card = N0.card - N1.card := card_sdiff_of_subset (farSet_anti (Nat.le_succ t))
  have c4 : N1.card ≤ N0.card := card_le_card (farSet_anti (Nat.le_succ t))
  omega

/-- One layer of the DP: the far set of `L` is the tails plus the far set of the closed core `Y`. -/
theorem far_layer {D : CH.Digraph} {V : Finset ℕ} {s r t A B τ : ℕ} {Y P U : Finset ℕ} {h : ℕ → ℕ}
    (hr : ∀ a ∈ Y, ∀ b ∈ Y, D a b = true → h a < h b)
    (closed : ∀ v ∈ Y, outN D V v ⊆ Y ∪ U)
    (quota : ∀ v ∈ Y, r ≤ (outN D V v).card)
    (hU : (farSet D V s U t).card ≤ A) (hY : (farSet D V s Y t).card ≤ B)
    (hT : (P \ Y).card ≤ τ) :
    (farSet D V s P (t + 1)).card ≤ τ + (A + B - r) := by
  classical
  have sub : farSet D V s P (t + 1) ⊆ (P \ Y) ∪ farSet D V s Y (t + 1) := by
    intro v hv
    rw [mem_farSet] at hv
    by_cases vY : v ∈ Y
    · exact mem_union_right _ (mem_farSet.mpr ⟨vY, hv.2⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hv.1, vY⟩)
  have c1 := (card_le_card sub).trans (card_union_le _ _)
  rcases (farSet D V s Y (t + 1)).eq_empty_or_nonempty with e | ne
  · rw [e, card_empty] at c1; omega
  · have := far_rec hr closed quota ne
    omega

/-- The numeric DP. `nb d k` bounds the far set of the layer `k` below the target layer at budget `k + d`;
`c` bounds the target layer, `w k` the width and `τ k` the non-core part of the layer `k` below. -/
def nb (r c : ℕ) (w τ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => c
  | 0, k + 1 => τ (k + 1) + (nb r c w τ 0 k + w (k + 1) - r)
  | d + 1, k + 1 => τ (k + 1) + (nb r c w τ (d + 1) k + nb r c w τ d (k + 1) - r)

/-- **Far-set DP.** Layers `L (i - k)`, `1 ≤ k ≤ K`, below a target layer `L i` with closed acyclic cores
`Y k` (heads in `Y k ∪ L (i - k + 1)`, out-degree `≥ r`). Then the far set of `L (i - k)` at budget
`k + d` has at most `nb r c w τ d k` vertices. -/
theorem far_dp {D : CH.Digraph} {V : Finset ℕ} {L Y : ℕ → Finset ℕ} {s r c i K : ℕ} {w τ : ℕ → ℕ}
    (Ki : K ≤ i)
    (top : ∀ d, (farSet D V s (L i) d).card ≤ c)
    (rank : ∀ k, 1 ≤ k → k ≤ K → ∃ h : ℕ → ℕ, ∀ a ∈ Y k, ∀ b ∈ Y k, D a b = true → h a < h b)
    (closed : ∀ k, 1 ≤ k → k ≤ K → ∀ v ∈ Y k, outN D V v ⊆ Y k ∪ L (i - k + 1))
    (quota : ∀ k, 1 ≤ k → k ≤ K → ∀ v ∈ Y k, r ≤ (outN D V v).card)
    (YL : ∀ k, 1 ≤ k → k ≤ K → Y k ⊆ L (i - k))
    (wid : ∀ k, 1 ≤ k → k ≤ K → (L (i - k)).card ≤ w k)
    (tl : ∀ k, 1 ≤ k → k ≤ K → (L (i - k) \ Y k).card ≤ τ k) :
    ∀ d k, k ≤ K → (farSet D V s (L (i - k)) (k + d)).card ≤ nb r c w τ d k := by
  classical
  have step : ∀ k t A B, k + 1 ≤ K → (farSet D V s (L (i - k)) t).card ≤ A →
      (farSet D V s (Y (k + 1)) t).card ≤ B →
      (farSet D V s (L (i - (k + 1))) (t + 1)).card ≤ τ (k + 1) + (A + B - r) := by
    intro k t A B hk hA hB
    obtain ⟨h, hh⟩ := rank (k + 1) (by omega) hk
    have cl : ∀ v ∈ Y (k + 1), outN D V v ⊆ Y (k + 1) ∪ L (i - k) := by
      have e : i - (k + 1) + 1 = i - k := by omega
      intro v hv; have := closed (k + 1) (by omega) hk v hv; rwa [e] at this
    exact far_layer hh cl (quota (k + 1) (by omega) hk) hA hB (tl (k + 1) (by omega) hk)
  intro d
  induction d with
  | zero =>
    intro k
    induction k with
    | zero => intro _; simpa [nb] using top 0
    | succ k ih =>
      intro hk
      have hY : (farSet D V s (Y (k + 1)) (k + 0)).card ≤ w (k + 1) :=
        (card_le_card (farSet_sub.trans (YL (k + 1) (by omega) hk))).trans (wid (k + 1) (by omega) hk)
      have := step k (k + 0) _ _ hk (ih (by omega)) hY
      simpa [nb, show k + 1 + 0 = k + 0 + 1 by omega] using this
  | succ d ihd =>
    intro k
    induction k with
    | zero => intro _; simpa [nb] using top (0 + (d + 1))
    | succ k ih =>
      intro hk
      have hY : (farSet D V s (Y (k + 1)) (k + 1 + d)).card ≤ nb r c w τ d (k + 1) :=
        (card_le_card (by
          intro v hv
          rw [mem_farSet] at hv ⊢
          exact ⟨YL (k + 1) (by omega) hk hv.1, hv.2⟩)).trans (ihd (k + 1) hk)
      have hA := ih (by omega)
      rw [show k + (d + 1) = k + 1 + d by omega] at hA
      have := step k (k + 1 + d) _ _ hk hA hY
      rw [show k + 1 + d + 1 = k + 1 + (d + 1) by omega] at this
      simpa [nb] using this

open LeanCH.BR.ClaudeLawS14 in
/-- **Clean top vertex from the far-set DP.** In an `LP` layering with every layer of size `≤ q`: if for every
pair `1 ≤ j < i ≤ k` the DP (target = a tail of the lowest tailed layer `L i`, no tails below, `c = |L i| - 1`)
gives `nb … (q - 1 - (i - j)) (i - j) = 0`, then some top vertex is clean. -/
theorem cvS_dp {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : LP D V L q r k u) (ne : (L k).Nonempty)
    (wq : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → (L ℓ).card ≤ q)
    (dp : ∀ i j, 1 ≤ j → j < i → i ≤ k →
      nb r ((L i).card - 1) (fun m => (L (i - m)).card) (fun _ => 0) (q - 1 - (i - j)) (i - j) = 0) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  classical
  have kq := H.kq; have k2 := H.k2
  by_cases hz : ∃ z ∈ L k, outN D V z ⊆ L (k + 1)
  · obtain ⟨z, zL, hz⟩ := hz
    exact ⟨z, zL, hz, (H.quota k (by omega) le_rfl z zL).trans (card_le_card hz)⟩
  exfalso
  have rk : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → ∃ h : ℕ → ℕ, ∀ a ∈ L ℓ, ∀ b ∈ L ℓ, D a b = true → h a < h b :=
    fun ℓ h1 h2 => LeanCH.BR.ExtUniformFar.exists_rank (D := D) (L ℓ) ((H.free).mono_set (H.sub ℓ)) (wq ℓ h1 h2)
  -- a tail exists (in the top layer)
  have ex : ∃ i, 1 ≤ i ∧ i ≤ k ∧ ∃ v ∈ L i, ∃ x ∈ outN D V v, ∃ j, j < i ∧ x ∈ L j := by
    obtain ⟨h, hh⟩ := rk k (by omega) le_rfl
    obtain ⟨z, zL, zmax⟩ := (L k).exists_max_image h ne
    obtain ⟨x, xo, xn⟩ := not_subset.mp (fun hs => hz ⟨z, zL, hs⟩)
    obtain ⟨j, jle, xj⟩ := H.step k (by omega) le_rfl z zL x xo
    refine ⟨k, by omega, le_rfl, z, zL, x, xo, j, ?_, xj⟩
    rcases (show j < k ∨ j = k ∨ j = k + 1 by omega) with h1 | h1 | h1
    · exact h1
    · subst h1
      have := hh z zL x xj (mem_outN.mp xo).2
      have := zmax x xj; omega
    · subst h1; exact absurd xj xn
  obtain ⟨i1, ik, s, sL, x, xo, j, ji, xj⟩ := Nat.find_spec ex
  have below : ∀ ℓ, 1 ≤ ℓ → ℓ < Nat.find ex → ∀ v ∈ L ℓ, outN D V v ⊆ L ℓ ∪ L (ℓ + 1) := by
    intro ℓ l1 li v vL y yo
    obtain ⟨j', jle, yj⟩ := H.step ℓ l1 (by omega) v vL y yo
    rcases (show j' < ℓ ∨ j' = ℓ ∨ j' = ℓ + 1 by omega) with h1 | h1 | h1
    · exact absurd ⟨l1, by omega, v, vL, y, yo, j', h1, yj⟩ (Nat.find_min ex li)
    · subst h1; exact mem_union_left _ yj
    · subst h1; exact mem_union_right _ yj
  generalize hi : Nat.find ex = i at i1 ik sL xo ji below
  have j1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    subst this; exact H.noRoot i1 ik sL xo xj
  set K := i - j with hK
  have bound := far_dp (D := D) (V := V) (L := L) (Y := fun m => L (i - m)) (s := s) (r := r)
    (c := (L i).card - 1) (i := i) (K := K) (w := fun m => (L (i - m)).card) (τ := fun _ => 0)
    (by omega)
    (fun d => by
      have sub : farSet D V s (L i) d ⊆ (L i).erase s := by
        intro v hv
        rw [mem_farSet] at hv
        refine mem_erase.mpr ⟨fun e => hv.2 ?_, hv.1⟩
        subst e; exact ⟨0, Nat.zero_le _, .refl _⟩
      have := card_le_card sub
      rwa [card_erase_of_mem sL] at this)
    (fun m h1 h2 => rk (i - m) (by omega) (by omega))
    (fun m h1 h2 v vL => by
      have := below (i - m) (by omega) (by omega) v vL
      simpa using this)
    (fun m h1 h2 v vL => H.quota (i - m) (by omega) (by omega) v vL)
    (fun m _ _ => Subset.refl _) (fun m _ _ => le_rfl) (fun m _ _ => by simp)
    (q - 1 - K) K le_rfl
  rw [dp i j j1 ji ik] at bound
  have xV : x ∈ V := (mem_outN.mp xo).1
  have xfar : x ∈ farSet D V s (L (i - K)) (K + (q - 1 - K)) := by
    rw [mem_farSet, show i - K = j by omega]
    refine ⟨xj, ?_⟩
    rintro ⟨m, mle, wk⟩
    exact H.free x (m + 1) (by omega) (by omega) (wk.snoc xV (mem_outN.mp xo).2)
  have := card_pos.mpr ⟨x, xfar⟩
  omega

/-- Closed form of the DP on flat layers: the reached part grows like `choose (k + d) d`. -/
theorem nb_flat {r c : ℕ} {w : ℕ → ℕ} (hc : c + 1 ≤ r) :
    ∀ d k, (∀ m, 1 ≤ m → m ≤ k → w m ≤ r) →
      nb r c w (fun _ => 0) d k + min r (Nat.choose (k + d) d) ≤ r := by
  intro d
  induction d with
  | zero =>
    intro k
    induction k with
    | zero => intro _; simp [nb]; omega
    | succ k ih =>
      intro hw
      have := ih (fun m h1 h2 => hw m h1 (by omega))
      have := hw (k + 1) (by omega) le_rfl
      simp only [nb, Nat.choose_zero_right] at *
      omega
  | succ d ihd =>
    intro k
    induction k with
    | zero => intro _; simp [nb]; omega
    | succ k ih =>
      intro hw
      have hA := ih (fun m h1 h2 => hw m h1 (by omega))
      have hB := ihd (k + 1) hw
      have e : Nat.choose (k + 1 + (d + 1)) (d + 1) =
          Nat.choose (k + (d + 1)) (d + 1) + Nat.choose (k + 1 + d) d := by
        rw [show k + 1 + (d + 1) = (k + 1 + d) + 1 by omega, Nat.choose_succ_succ,
          show k + 1 + d = k + (d + 1) by omega, add_comm]
      simp only [nb]
      rw [e]
      have m1 := min_le_left r (Nat.choose (k + (d + 1)) (d + 1))
      have m2 := min_le_left r (Nat.choose (k + 1 + d) d)
      omega

theorem choose_ge_self {K : ℕ} (K1 : 1 ≤ K) : ∀ d, 1 ≤ d → K + d ≤ Nat.choose (K + d) d := by
  intro d d1
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; simp
    · have := ih h
      have p : 0 < Nat.choose (K + d) (d + 1) := Nat.choose_pos (by omega)
      have e := Nat.choose_succ_succ' (K + d) d
      rw [show K + (d + 1) = (K + d) + 1 by omega, e]
      omega

open LeanCH.BR.ClaudeLawS14 in
/-- **Litmus (i): flat prefix law at every depth from the DP.** All layers `L 1 … L k` of size `r`,
`r + 1 ≤ q`, depth `k + 1 ≤ q` (from `LP`): some top vertex is clean. -/
theorem cvS_flat {D : CH.Digraph} {V : Finset ℕ} {L : ℕ → Finset ℕ} {q r k u : ℕ}
    (H : LP D V L q r k u) (ne : (L k).Nonempty) (rq : r + 1 ≤ q)
    (flat : ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → (L ℓ).card = r) :
    ∃ z ∈ L k, outN D V z ⊆ L (k + 1) ∧ r ≤ (L (k + 1)).card := by
  have kq := H.kq; have r3 := H.r3
  refine cvS_dp H ne (fun ℓ h1 h2 => by rw [flat ℓ h1 h2]; omega) ?_
  intro i j j1 ji ik
  have hb := nb_flat (r := r) (c := (L i).card - 1) (w := fun m => (L (i - m)).card)
    (by rw [flat i (by omega) ik]; omega) (q - 1 - (i - j)) (i - j)
    (fun m h1 h2 => by rw [flat (i - m) (by omega) (by omega)])
  have hc := choose_ge_self (K := i - j) (by omega) (q - 1 - (i - j)) (by omega)
  have : min r (Nat.choose (i - j + (q - 1 - (i - j))) (q - 1 - (i - j))) = r := by
    apply min_eq_left; omega
  omega

end LeanCH.BR.ClaudeLawS17

open LeanCH.BR.ClaudeLawS17 in
#print axioms far_rec
open LeanCH.BR.ClaudeLawS17 in
#print axioms far_dp
open LeanCH.BR.ClaudeLawS17 in
#print axioms cvS_dp
open LeanCH.BR.ClaudeLawS17 in
#print axioms cvS_flat

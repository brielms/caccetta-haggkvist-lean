/-
  LeanCH/DATG/MengerCycleFlowerAndRegularPB.lean
  Stage `§5.28B` Modular Leaf Module #2 (Module 41) — Bellman–Ford Layer-Cake,
  Menger Cycle-Flower Integral Packing, All-`k` / All-`q` Vertex-Transitive Closure,
  Unrestricted `δ⁻ ≤ 4` & `5`-Regular `HallPred`, `4`-Regular `PB(5)` / `CH(6)`,
  and Irregular Weighted Shannon / Adaptive-`θ` Rényi-2 Closures (`V59` + `V60`):

  - **Part 1 (`V59` §2) — Bellman–Ford Layer-Cake, Menger Cycle-Flower Integral Packing,
    and Complete All-`k` / All-`q` Vertex-Transitive Closure:**
    1. `revHamidouneConn`, `fwdHamidouneConn`,
       `bellmanFord_layerCake_kappa_le_tauStar` (Menger-free finite `Finset.sort`
       layer-cake telescoping proving `κ⁻(v) ≤ ∑_{B_k⁻(v)} w` for every fractional
       transversal `w` of `ℋ_k⁻(v)`);
    2. `konigOre_cycleFlower_disjoint_kPaths` (exact König–Ore / Hall extraction of
       `κ⁻(v)` pairwise vertex-disjoint backward `k`-paths in `ℋ_k⁻(v)`, giving
       `κ⁻(v) ≤ ν(ℋ_k⁻(v)) ≤ τ*(ℋ_k⁻(v))` and `k * κ⁻(v) ≤ |B_k⁻(v)|`);
    3. `vertexTransitive_revHamidouneConn_eq_inDeg`,
       `vertexTransitive_qfree_allK_integral_packing_and_pbK`,
       `vertexTransitive_qfree_allQ_CH` (ALL finite vertex-transitive `QFree(k)`
       digraphs obey `κ⁻ = ν = τ* = d` and unweighted `PB(k)` for ALL `k ≥ 1`, and
       ALL finite vertex-transitive `QFree(q)` digraphs obey `CH(q)` for ALL `q ≥ 2`!).

  - **Part 2 (`V59` §§3–4) — Strict Submodularity of Minimal `x`-Sets, Universal
    `δ⁺ ≥ 2` Two-Cycle Flower, Unrestricted `δ⁻ ≤ 4` `HallPred`, and All-`n`
    `5`-Regular `QFree(2)` `HallPred`:**
    4. `strict_submodularity_minimal_xset`, `minOutDeg_ge2_exists_kappa_ge2`,
       `twoRegular_qfree_allK_integral_packing`;
    5. `fourVertex_minInDeg_ge1_arc`, `minInDeg_le4_reverse_snc`,
       `allD_sink_domination`, `minInDeg_le4_hallPred` (unrestricted `δ⁻ ≤ 4`!);
    6. `fiveRegular_qfree2_hallPred` (all-`n` `5`-regular `QFree(2)` `HallPred` &
       `|B_2⁻(v)| ≥ 10`, breaking past `d = 4`!).

  - **Part 3 (`V59` §5) — Universal `2|E|` High-Vertex Theorem, All-`m` Pointwise `+1`,
    Pointwise `|B_5⁺| ≥ 15` on `δ⁺ ≥ 3` `QFree(5)`, and All-`n` `4`-Regular `PB(5)`/`CH(6)`:**
    7. `universal_twoE_high_vertex`, `minOutDeg_ge2_CH_via_twoE`,
       `allM_universal_pointwise_plus_one`;
    8. `cyclic_interval_intersection_bound`, `tenVertex_qfree5_deg3_le5`,
       `deltaOutGe3_qfree5_fiveBall_ge_fifteen`, `fourRegular_qfree5_pb5_and_ch6`.

  - **Part 4 (`V60` §§5–6) — Irregular Weighted Shannon `(2.1)`, Weighted-Eulerian
    `k`-Shortcut-Free `τ*`, Weighted Half-Hall Lemma, and Adaptive-`θ` Rényi-2
    Closure of ALL Irregular Unweighted Tournaments:**
    9. `exactInReach`, `KShortcutFree`, `irregular_weighted_shannon_kShortcutFree`,
       `minInDeg_kShortcutFree_weighted_tauStar`;
    10. `weighted_halfHall_lemma`, `adaptiveTheta_renyi2_irregular_tournaments`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.FourRegPBAndSharpWindowDAG
import LeanCH.DATG.VertexTransitiveBHallAndCommutant

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    Part 1 — Bellman–Ford Layer-Cake, Menger Cycle-Flower Integral Packing,
             and All-`k` / All-`q` Vertex-Transitive Closure (`V59` §2)
    ========================================================================== -/

/-! ### Section 1.1 — Reverse/Forward Hamidoune Connectivity & Basic Walk Helpers -/

/-- Reverse boundary of a vertex subset `R`: `I_D(R) \ R`. -/
def revBdry {n : ℕ} (D : OrientedDigraph n) (R : Finset (Fin n)) : Finset (Fin n) :=
  R.biUnion D.inNbrs \ R

/-- Reverse Hamidoune connectivity at `v`:
    `κ⁻(v) := min { |I_D(R) \ R| : v ∈ R, R ∩ O_D(v) = ∅ }`. -/
noncomputable def revHamidouneConn {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : ℕ := by
  classical
  let Adm : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun R => v ∈ R ∧ Disjoint R (D.outNbrs v)
  have hne : Adm.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_singleton_self v, Finset.disjoint_singleton_left.mpr fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩⟩
  exact (Adm.image (fun R => (revBdry D R).card)).min' (hne.image _)

/-- Forward Hamidoune connectivity at `v`:
    `κ⁺(v) := min { |O_D(R) \ R| : v ∈ R, R ∩ I_D(v) = ∅ }`. -/
noncomputable def fwdHamidouneConn {n : ℕ} (D : OrientedDigraph n) (v : Fin n) : ℕ := by
  classical
  let Adm : Finset (Finset (Fin n)) :=
    Finset.univ.filter fun R => v ∈ R ∧ Disjoint R (D.inNbrs v)
  have hne : Adm.Nonempty := ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_singleton_self v, Finset.disjoint_singleton_left.mpr fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩⟩
  exact (Adm.image (fun R => (outBdry D R).card)).min' (hne.image _)

private lemma revHamidouneConn_le {n : ℕ} (D : OrientedDigraph n) (v : Fin n)
    (R : Finset (Fin n)) (hv : v ∈ R) (hdisj : Disjoint R (D.outNbrs v)) :
    revHamidouneConn D v ≤ (revBdry D R).card := by
  classical
  unfold revHamidouneConn
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hdisj⟩))

private lemma revHamidouneConn_le_inDeg {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    revHamidouneConn D v ≤ (D.inNbrs v).card := by
  have hdisj : Disjoint ({v} : Finset (Fin n)) (D.outNbrs v) :=
    Finset.disjoint_singleton_left.mpr fun hm => by
      have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this
  have h1 := revHamidouneConn_le D v {v} (Finset.mem_singleton_self v) hdisj
  have h2 : revBdry D {v} = D.inNbrs v := by
    ext u; simp only [revBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton,
      exists_eq_left, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.1, fun h => ⟨h, fun hvu => by rw [hvu, D.irrefl] at h; cases h⟩⟩
  rwa [h2] at h1

private lemma fwdHamidouneConn_le {n : ℕ} (D : OrientedDigraph n) (v : Fin n)
    (R : Finset (Fin n)) (hv : v ∈ R) (hdisj : Disjoint R (D.inNbrs v)) :
    fwdHamidouneConn D v ≤ (outBdry D R).card := by
  classical
  unfold fwdHamidouneConn
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hdisj⟩))

private def m41Rev {n : ℕ} (D : OrientedDigraph n) : OrientedDigraph n where
  adj := fun u v => D.adj v u
  irrefl := fun u => D.irrefl u
  antisymm := fun u v h => D.antisymm v u h

private lemma m41Rev_outNbrs {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    (m41Rev D).outNbrs v = D.inNbrs v := rfl

private lemma m41Rev_inNbrs {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    (m41Rev D).inNbrs v = D.outNbrs v := rfl

private lemma m41Rev_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (a b : Fin n), (m41Rev D).hasWalk t a b ↔ D.hasWalk t b a := by
  intro t; induction t with
  | zero => intro a b; exact eq_comm
  | succ t ih =>
      intro a b
      constructor
      · rintro ⟨z, haz, hzb⟩
        exact D.hasWalk_trans ((ih z b).mp hzb) (show D.hasWalk 1 z a from ⟨a, haz, rfl⟩)
      · intro hba
        have hlast : ∀ (s : ℕ) (x y : Fin n), D.hasWalk (s + 1) x y →
            ∃ z, D.hasWalk s x z ∧ D.adj z y = true := by
          intro s; induction s with
          | zero =>
              intro x y ⟨z, hxz, hzy⟩; change z = y at hzy; subst hzy
              exact ⟨x, rfl, hxz⟩
          | succ s ihs =>
              intro x y ⟨u, hxu, huy⟩
              obtain ⟨z, huz, hzy⟩ := ihs u y huy
              exact ⟨z, ⟨u, hxu, huz⟩, hzy⟩
        obtain ⟨z, hbz, hza⟩ := hlast t b a hba
        exact ⟨z, hza, (ih z b).mpr hbz⟩

private lemma m41Rev_not_hasDirectedCycleLe {n k : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe k) : ¬(m41Rev D).hasDirectedCycleLe k := by
  rintro ⟨t, ht1, htk, v, hw⟩
  exact hfree ⟨t, ht1, htk, v, (m41Rev_hasWalk_iff D t v v).mp hw⟩

private lemma m41Rev_kInBall {n k : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    (m41Rev D).kInBall k v = D.kOutBall k v := by
  ext u
  simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.mem_filter,
    Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
  constructor <;> rintro ⟨t, h1, h2, hw⟩
  · exact ⟨t, h1, h2, (m41Rev_hasWalk_iff D t u v).mp hw⟩
  · exact ⟨t, h1, h2, (m41Rev_hasWalk_iff D t u v).mpr hw⟩

private lemma m41Rev_kOutBall {n k : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    (m41Rev D).kOutBall k v = D.kInBall k v := by
  ext u
  simp only [OrientedDigraph.kInBall, OrientedDigraph.kOutBall, Finset.mem_filter,
    Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
  constructor <;> rintro ⟨t, h1, h2, hw⟩
  · exact ⟨t, h1, h2, (m41Rev_hasWalk_iff D t v u).mp hw⟩
  · exact ⟨t, h1, h2, (m41Rev_hasWalk_iff D t v u).mpr hw⟩

private lemma m41Rev_fwdHamidouneConn {n : ℕ} (D : OrientedDigraph n) (v : Fin n) :
    fwdHamidouneConn (m41Rev D) v = revHamidouneConn D v := rfl

private lemma m41Rev_DoublyRegular {n d : ℕ} {D : OrientedDigraph n} (hreg : D.DoublyRegular d) :
    (m41Rev D).DoublyRegular d :=
  ⟨hreg.2, hreg.1⟩

private lemma m41_outCard_reg {n d : ℕ} {D : OrientedDigraph n} (hreg : D.DoublyRegular d) (v : Fin n) :
    (D.outNbrs v).card = d := hreg.1 v

private lemma m41_inCard_reg {n d : ℕ} {D : OrientedDigraph n} (hreg : D.DoublyRegular d) (v : Fin n) :
    (D.inNbrs v).card = d := hreg.2 v

private lemma m41_fun_of_hasWalk {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (x y : Fin n), D.hasWalk t x y →
      ∃ f : Fin (t + 1) → Fin n,
        f 0 = x ∧ f (Fin.last t) = y ∧ ∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true := by
  intro t; induction t with
  | zero =>
      intro x y h; change x = y at h; subst h
      exact ⟨fun _ => x, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ t ih =>
      intro x y ⟨z, hxz, hzy⟩
      obtain ⟨g, hg0, hgl, hga⟩ := ih z y hzy
      refine ⟨Fin.cons x g, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hgl], fun i => ?_⟩
      cases i using Fin.cases with
      | zero => simpa [hg0] using hxz
      | succ j => exact hga j

private lemma m41_hasWalk_of_fun {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (f : Fin (t + 1) → Fin n),
      (∀ i : Fin t, D.adj (f i.castSucc) (f i.succ) = true) →
      D.hasWalk t (f 0) (f (Fin.last t)) := by
  intro t; induction t with
  | zero => intro f _; rfl
  | succ t ih =>
      intro f hf
      refine ⟨f ⟨1, by omega⟩, hf 0, ?_⟩
      exact ih (fun i => f i.succ) (fun i => hf i.succ)

private lemma m41_walk_nodup_of_qfree {n k : ℕ} {D : OrientedDigraph n}
    (hfree : ¬D.hasDirectedCycleLe k) {r : ℕ} (hr : r ≤ k)
    (f : Fin (r + 1) → Fin n) (hf : ∀ i : Fin r, D.adj (f i.castSucc) (f i.succ) = true) :
    Function.Injective f := by
  have hlt_absurd : ∀ i j : Fin (r + 1), i < j → f i = f j → False := fun i j hlt hij => by
    let d := j.val - i.val
    have hd1 : 1 ≤ d := by omega
    have hdk : d ≤ k := by omega
    let g : Fin (d + 1) → Fin n := fun t => f ⟨i.val + t.val, by omega⟩
    have hg : ∀ t : Fin d, D.adj (g t.castSucc) (g t.succ) = true := fun t => by
      have h1 := hf ⟨i.val + t.val, by omega⟩
      have hidx : (⟨i.val + t.val, by omega⟩ : Fin r).succ = ⟨i.val + (t.val + 1), by omega⟩ :=
        Fin.ext (by simp [Fin.succ]; omega)
      dsimp [g, Fin.castSucc, Fin.succ]
      rwa [Fin.castSucc, hidx] at h1
    have hw : D.hasWalk d (g 0) (g (Fin.last d)) := m41_hasWalk_of_fun D d g hg
    have hg0 : g 0 = f i := by simp [g]
    have hgl : g (Fin.last d) = f j := by
      have hidx : (⟨i.val + d, by omega⟩ : Fin (r + 1)) = j := Fin.ext (by dsimp [d]; omega)
      simpa [g, Fin.last] using congrArg f hidx
    rw [hg0, hgl, ← hij] at hw
    exact hfree ⟨d, hd1, hdk, f i, hw⟩
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd hij (hlt_absurd i j hlt)
  · rfl
  · exact absurd hij.symm (hlt_absurd j i hgt)

/-! ### Section 1.2 — Bellman–Ford Layer-Cake Potential Inequality (`V59` Thm 1A) -/

private lemma list_zipWith_congr_left (b a₁ a₂ : ℝ) :
    ∀ (L : List ℝ), (∀ u ∈ L, a₁ ≤ u) → (∀ u ∈ L, a₂ ≤ u) →
      List.zipWith (fun u v => if a₁ ≤ u ∧ v ≤ b then v - u else 0) L L.tail =
      List.zipWith (fun u v => if a₂ ≤ u ∧ v ≤ b then v - u else 0) L L.tail := by
  intro L; induction L with
  | nil => intros; simp
  | cons p ps ih =>
      cases ps with
      | nil => intros; simp
      | cons q qs =>
          intro h1 h2
          simp only [List.tail_cons, List.zipWith_cons_cons]
          have hp1 : a₁ ≤ p := h1 p (by simp)
          have hp2 : a₂ ≤ p := h2 p (by simp)
          have hhead : (if a₁ ≤ p ∧ q ≤ b then q - p else 0) = (if a₂ ≤ p ∧ q ≤ b then q - p else 0) := by
            by_cases hqb : q ≤ b <;> simp [hp1, hp2, hqb]
          rw [hhead]; congr 1
          exact ih (fun u hu => h1 u (List.mem_cons_of_mem _ hu))
            (fun u hu => h2 u (List.mem_cons_of_mem _ hu))

private lemma list_zipWith_subinterval_le (b : ℝ) :
    ∀ (L : List ℝ) (a : ℝ), a ≤ b → L.Pairwise (· ≤ ·) →
      (List.zipWith (fun x y => if a ≤ x ∧ y ≤ b then y - x else 0) L L.tail).sum ≤ b - a := by
  intro L; induction L with
  | nil => intro a hab _; simp; linarith
  | cons x xs ih =>
      cases xs with
      | nil => intro a hab _; simp; linarith
      | cons y rest =>
          intro a hab hpw
          rw [List.pairwise_cons] at hpw
          have hxy : x ≤ y := hpw.1 y (by simp)
          have hpw_y : (y :: rest).Pairwise (· ≤ ·) := hpw.2
          simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
          by_cases hcond : a ≤ x ∧ y ≤ b
          · simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
            have hge_y : ∀ u ∈ (y :: rest), y ≤ u := fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hm
              · exact le_rfl
              · exact (List.pairwise_cons.mp hpw_y).1 u hm
            have hcongr := list_zipWith_congr_left b a y (y :: rest)
              (fun u hu => hcond.1.trans (hxy.trans (hge_y u hu))) hge_y
            simp only [List.tail_cons] at hcongr
            rw [hcongr]
            have hrec := ih y hcond.2 hpw_y
            simp only [List.tail_cons] at hrec
            linarith
          · simp only [hcond, ↓reduceIte, zero_add]
            by_cases hyb : y ≤ b
            · have hrec := ih a hab hpw_y; simp only [List.tail_cons] at hrec; exact hrec
            · have hzero : ∀ (M : List ℝ), (∀ u ∈ M, b < u) →
                  (List.zipWith (fun u v => if a ≤ u ∧ v ≤ b then v - u else 0) M M.tail).sum = 0 := by
                intro M; induction M with
                | nil => intros; simp
                | cons p ps ihM =>
                    cases ps with
                    | nil => intros; simp
                    | cons q qs =>
                        intro hgt
                        simp only [List.tail_cons, List.zipWith_cons_cons, List.sum_cons]
                        have hqb : ¬(q ≤ b) := not_le.mpr (hgt q (by simp))
                        simp only [hqb, and_false, ↓reduceIte, zero_add]
                        have htail := ihM (fun u hu => hgt u (List.mem_cons_of_mem _ hu))
                        simp only [List.tail_cons] at htail; exact htail
              have hgt_y : ∀ u ∈ (y :: rest), b < u := fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hm
                · exact lt_of_not_ge hyb
                · exact lt_of_lt_of_le (lt_of_not_ge hyb) ((List.pairwise_cons.mp hpw_y).1 u hm)
              have hz := hzero (y :: rest) hgt_y
              simp only [List.tail_cons] at hz
              linarith

private lemma list_zipWith_diff_sum :
    ∀ (x : ℝ) (xs : List ℝ),
      (List.zipWith (fun u v => v - u) (x :: xs) xs).sum = (x :: xs).getLast (List.cons_ne_nil _ _) - x := by
  intro x xs
  induction xs generalizing x with
  | nil => simp
  | cons y rest ih =>
      simp only [List.zipWith_cons_cons, List.sum_cons, List.getLast_cons (List.cons_ne_nil y rest)]
      rw [ih y]; ring

private lemma list_zipWith_mem_of_lt {L : List ℝ} (hpw : L.Pairwise (· ≤ ·)) (z : ℝ) (hz : z ∈ L) :
    ∀ (x y : ℝ), (x, y) ∈ List.zip L L.tail → z < y → z ≤ x := by
  induction L with
  | nil => intro x y h; simp at h
  | cons a as ih =>
      cases as with
      | nil => intro x y h; simp at h
      | cons b rest =>
          intro x y hmem hzy
          simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hmem
          rw [List.pairwise_cons] at hpw
          rcases hmem with ⟨rfl, rfl⟩ | htail
          · rcases List.mem_cons.mp hz with rfl | hz_in
            · exact le_rfl
            · rcases List.mem_cons.mp hz_in with rfl | hz_rest
              · exact absurd hzy (lt_irrefl _)
              · have hbz : y ≤ z := (List.pairwise_cons.mp hpw.2).1 z hz_rest
                linarith
          · rcases List.mem_cons.mp hz with rfl | hz_in
            · have hx_in : x ∈ (b :: rest) := (List.of_mem_zip htail).1
              exact hpw.1 x hx_in
            · exact ih hpw.2 hz_in x y htail hzy

private lemma list_map_zip_eq_zipWith {α β γ : Type*} (f : α → β → γ) :
    ∀ (l1 : List α) (l2 : List β),
      (List.zip l1 l2).map (fun p => f p.1 p.2) = List.zipWith f l1 l2
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: as, b :: bs => by
      simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons,
        list_map_zip_eq_zipWith f as bs]

private noncomputable def bfDP {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0, u => if u = v then 0 else 1
  | t + 1, u =>
      (insert (bfDP D v w0 t u) ((D.outNbrs u).image fun y => w0 u + bfDP D v w0 t y)).min'
        (Finset.insert_nonempty _ _)

private lemma bfDP_bounds {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ)
    (hw0_nn : ∀ u, 0 ≤ w0 u) :
    ∀ t u, 0 ≤ bfDP D v w0 t u ∧ bfDP D v w0 t u ≤ 1 := by
  intro t; induction t with
  | zero => intro u; dsimp [bfDP]; split_ifs <;> norm_num
  | succ t ih =>
      intro u; refine ⟨?_, ?_⟩
      · dsimp [bfDP]; rw [Finset.le_min'_iff]
        intro r hr
        rcases Finset.mem_insert.mp hr with rfl | hmem
        · exact (ih u).1
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hmem
          linarith [hw0_nn u, (ih y).1]
      · exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (ih u).2

private lemma bfDP_mono {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ) (t : ℕ) (u : Fin n) :
    bfDP D v w0 (t + 1) u ≤ bfDP D v w0 t u := by
  dsimp only [bfDP]
  exact Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private lemma bfDP_step {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ)
    (t : ℕ) (u y : Fin n) (huy : D.adj u y = true) :
    bfDP D v w0 (t + 1) u ≤ w0 u + bfDP D v w0 t y := by
  dsimp only [bfDP]
  exact Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem (fun z => w0 u + bfDP D v w0 t z)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)))

private lemma bfDP_v {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ)
    (hw0_nn : ∀ u, 0 ≤ w0 u) :
    ∀ t, bfDP D v w0 t v = 0 := by
  intro t; induction t with
  | zero => simp [bfDP]
  | succ t ih =>
      exact le_antisymm ((bfDP_mono D v w0 t v).trans (le_of_eq ih)) (bfDP_bounds D v w0 hw0_nn (t + 1) v).1

private lemma bfDP_le_walk {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ)
    (hw0_nn : ∀ u, 0 ≤ w0 u) :
    ∀ (t r : ℕ) (f : Fin (r + 1) → Fin n), r ≤ t → f (Fin.last r) = v →
      (∀ i : Fin r, D.adj (f i.castSucc) (f i.succ) = true) →
      bfDP D v w0 t (f 0) ≤ ∑ i : Fin r, w0 (f i.castSucc) := by
  intro t; induction t with
  | zero =>
      intro r f hr hfv _
      have hr0 : r = 0 := by omega
      subst hr0; have : f 0 = v := hfv; rw [this, bfDP_v D v w0 hw0_nn 0]; simp
  | succ t ih =>
      intro r f hr hfv hfa
      by_cases hrt : r ≤ t
      · exact (bfDP_mono D v w0 t (f 0)).trans (ih r f hrt hfv hfa)
      · have hreq : r = t + 1 := by omega
        subst hreq
        have hstep := bfDP_step D v w0 t (f 0) (f ⟨1, by omega⟩) (hfa 0)
        let g : Fin (t + 1) → Fin n := fun i => f i.succ
        have hrec := ih t g le_rfl (by simpa [g, Fin.succ_last] using hfv) (fun i => hfa i.succ)
        have hsum : ∑ i : Fin (t + 1), w0 (f i.castSucc) = w0 (f 0) + ∑ i : Fin t, w0 (g i.castSucc) := by
          rw [Fin.sum_univ_succ]; rfl
        have hg0 : g 0 = f ⟨1, by omega⟩ := rfl
        rw [hg0] at hrec; linarith

private lemma bfDP_witness {n : ℕ} (D : OrientedDigraph n) (v : Fin n) (w0 : Fin n → ℝ)
    (hw0_nn : ∀ u, 0 ≤ w0 u) :
    ∀ t u, bfDP D v w0 t u < 1 →
      ∃ (r : ℕ) (f : Fin (r + 1) → Fin n), r ≤ t ∧ f 0 = u ∧ f (Fin.last r) = v ∧
        (∀ i : Fin r, D.adj (f i.castSucc) (f i.succ) = true) ∧
        bfDP D v w0 t u = ∑ i : Fin r, w0 (f i.castSucc) := by
  intro t; induction t with
  | zero =>
      intro u hlt
      have huv : u = v := by dsimp [bfDP] at hlt; split_ifs at hlt with h <;> [exact h; linarith]
      subst huv
      exact ⟨0, fun _ => u, le_rfl, rfl, rfl, fun i => Fin.elim0 i, by simp [bfDP]⟩
  | succ t ih =>
      intro u hlt
      have hdef : bfDP D v w0 (t + 1) u =
          (insert (bfDP D v w0 t u) ((D.outNbrs u).image fun y => w0 u + bfDP D v w0 t y)).min'
            (Finset.insert_nonempty _ _) := rfl
      have hmem := Finset.min'_mem
        (insert (bfDP D v w0 t u) ((D.outNbrs u).image fun y => w0 u + bfDP D v w0 t y))
        (Finset.insert_nonempty _ _)
      rw [← hdef] at hmem
      rcases Finset.mem_insert.mp hmem with hprev | himg
      · obtain ⟨r, f, hr, hf0, hfv, hfa, hval⟩ := ih u (hprev ▸ hlt)
        exact ⟨r, f, by omega, hf0, hfv, hfa, hprev.trans hval⟩
      · obtain ⟨y, hy, heq⟩ := Finset.mem_image.mp himg
        have huy : D.adj u y = true := (Finset.mem_filter.mp hy).2
        have hylt : bfDP D v w0 t y < 1 := by linarith [hw0_nn u]
        obtain ⟨r, f, hr, hf0, hfv, hfa, hval⟩ := ih y hylt
        refine ⟨r + 1, Fin.cons u f, by omega, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hfv],
          fun i => ?_, ?_⟩
        · cases i using Fin.cases with
          | zero => simpa [hf0] using huy
          | succ j => exact hfa j
        · rw [Fin.sum_univ_succ]; simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ,
            Fin.cons_succ]; linarith

private lemma bellmanFord_potential_exists {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (v : Fin n)
    (w : Fin n → ℝ) (hw : IsFracTransversal (backWalkVertexSets D k v) w) :
    let w0 : Fin n → ℝ := fun u => if u ∈ D.kInBall k v then w u else 0
    ∃ φ : Fin n → ℝ,
      (∀ u, 0 ≤ φ u ∧ φ u ≤ 1) ∧ φ v = 0 ∧
      (∀ u ∈ D.outNbrs v, φ u = 1) ∧
      (∀ x y : Fin n, D.adj x y = true → φ x ≤ w0 x + φ y) := by
  classical
  intro w0
  have hw0_nn : ∀ u, 0 ≤ w0 u := fun u => by
    dsimp [w0]; split_ifs
    · exact hw.1 u
    · exact le_rfl
  let dp := bfDP D v w0
  have hdp_bounds := bfDP_bounds D v w0 hw0_nn
  have hdp_step := bfDP_step D v w0
  have hdp_v := bfDP_v D v w0 hw0_nn
  have hdp_le_walk := bfDP_le_walk D v w0 hw0_nn
  have hdp_witness := bfDP_witness D v w0 hw0_nn
  refine ⟨dp (k - 1), hdp_bounds (k - 1), hdp_v (k - 1), ?_, ?_⟩
  · intro u hu
    apply le_antisymm (hdp_bounds (k - 1) u).2
    by_contra hlt
    obtain ⟨r, f, hr, hf0, hfv, hfa, _⟩ := hdp_witness (k - 1) u (lt_of_not_ge hlt)
    have hvu : D.adj v u = true := (Finset.mem_filter.mp hu).2
    have hwalk : D.hasWalk r u v := hf0 ▸ hfv ▸ m41_hasWalk_of_fun D r f hfa
    exact hfree ⟨r + 1, by omega, by omega, v, ⟨u, hvu, hwalk⟩⟩
  · intro x y hxy
    by_cases hy1 : dp (k - 1) y = 1
    · linarith [(hdp_bounds (k - 1) x).2, hw0_nn x]
    · have hylt : dp (k - 1) y < 1 := lt_of_le_of_ne (hdp_bounds (k - 1) y).2 hy1
      obtain ⟨r, f, hr, hf0, hfv, hfa, hval⟩ := hdp_witness (k - 1) y hylt
      by_cases hrl : r < k - 1
      · have hk2 : 2 ≤ k := by omega
        have hstep : dp ((k - 2) + 1) x ≤ w0 x + dp (k - 2) y := hdp_step (k - 2) x y hxy
        have hsub : (k - 2) + 1 = k - 1 := by omega
        rw [hsub] at hstep
        have hle := hdp_le_walk (k - 2) r f (by omega) hfv hfa
        rw [hf0] at hle; linarith
      · have hreq : r = k - 1 := by omega
        subst hreq
        let g : Fin (k + 1) → Fin n := fun i =>
          if hi : i.val = 0 then x else f ⟨i.val - 1, by omega⟩
        have hg_adj : ∀ i : Fin k, D.adj (g i.castSucc) (g i.succ) = true := fun i => by
          by_cases hi0 : i.val = 0
          · have h0 : g i.castSucc = x := by
              dsimp only [g]; split_ifs with h
              · rfl
              · exact absurd hi0 h
            have h1 : g i.succ = f 0 := by
              dsimp only [g]; split_ifs with h
              · simp [Fin.succ] at h
              · exact congrArg f (Fin.ext (by simp [Fin.succ, hi0]))
            rw [h0, h1, hf0]; exact hxy
          · have h0 : g i.castSucc = f ⟨i.val - 1, by omega⟩ := by
              dsimp only [g]; split_ifs with h
              · exact absurd h hi0
              · rfl
            have h1 : g i.succ = f ⟨i.val, by omega⟩ := by
              dsimp only [g]; split_ifs with h
              · simp [Fin.succ] at h
              · exact congrArg f (Fin.ext (by simp [Fin.succ]))
            rw [h0, h1]
            have hfa' := hfa ⟨i.val - 1, by omega⟩
            have hidx : (⟨i.val - 1, by omega⟩ : Fin (k - 1)).succ = ⟨i.val, by omega⟩ :=
              Fin.ext (by simp [Fin.succ]; omega)
            rwa [Fin.castSucc, hidx] at hfa'
        have hg_last : g (Fin.last k) = v := by
          have hk0 : k ≠ 0 := by omega
          have h1 : g (Fin.last k) = f (Fin.last (k - 1)) := by simp [g, Fin.last, hk0]
          rw [h1, hfv]
        let E : Finset (Fin n) := Finset.univ.image (fun i : Fin k => g i.castSucc)
        have hE_mem : E ∈ backWalkVertexSets D k v :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg_last, hg_adj, rfl⟩
        have hg_inj : Function.Injective g := m41_walk_nodup_of_qfree hfree le_rfl g hg_adj
        have hg_sub_inj : Function.Injective (fun i : Fin k => g i.castSucc) :=
          hg_inj.comp (fun _ _ h => Fin.castSucc_inj.mp h)
        have hE_in_ball : ∀ u ∈ E, u ∈ D.kInBall k v := fun u hu => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k _ v).mpr ?_⟩
          let d := k - i.val
          let p : Fin (d + 1) → Fin n := fun t => g ⟨i.val + t.val, by omega⟩
          have hp : ∀ t : Fin d, D.adj (p t.castSucc) (p t.succ) = true := fun t => by
            have ha := hg_adj ⟨i.val + t.val, by omega⟩
            have hidx : (⟨i.val + t.val, by omega⟩ : Fin k).succ = ⟨i.val + (t.val + 1), by omega⟩ :=
              Fin.ext (by simp [Fin.succ]; omega)
            dsimp [p, Fin.castSucc, Fin.succ]; rwa [Fin.castSucc, hidx] at ha
          have hw_p := m41_hasWalk_of_fun D d p hp
          have hp0 : p 0 = g i.castSucc := congrArg g (Fin.ext (by simp [Fin.castSucc]))
          have hpl : p (Fin.last d) = v := by
            have hidx : (⟨i.val + (Fin.last d).val, by omega⟩ : Fin (k + 1)) = Fin.last k :=
              Fin.ext (by simp only [Fin.val_last, d]; omega)
            change g ⟨i.val + (Fin.last d).val, by omega⟩ = v
            rw [hidx]; exact hg_last
          rw [hp0, hpl] at hw_p
          exact ⟨d, by omega, by omega, hw_p⟩
        have hsumE : ∑ u ∈ E, w u = w0 x + ∑ i : Fin (k - 1), w0 (f i.castSucc) := by
          have h1 : ∑ u ∈ E, w u = ∑ u ∈ E, w0 u :=
            Finset.sum_congr rfl fun u hu => by simp [w0, hE_in_ball u hu]
          rw [h1, Finset.sum_image (fun a _ b _ h => hg_sub_inj h)]
          have hsplit : ∑ i : Fin k, w0 (g i.castSucc) =
              w0 (g 0) + ∑ j : Fin (k - 1), w0 (g ⟨j.val + 1, by omega⟩) := by
            have hkeq : k = (k - 1) + 1 := by omega
            let heqv : Fin k ≃ Fin ((k - 1) + 1) := finCongr hkeq
            rw [← Equiv.sum_comp heqv.symm, Fin.sum_univ_succ]
            exact congrArg₂ (· + ·)
              (congrArg (fun t => w0 (g t)) (Fin.ext (by simp [heqv])))
              (Finset.sum_congr rfl fun j _ =>
                congrArg (fun t => w0 (g t)) (Fin.ext (by simp [heqv, Fin.succ])))
          rw [hsplit]
          have hg0 : g 0 = x := by simp [g]
          rw [hg0]
          exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => by
            have hgj : g ⟨j.val + 1, by omega⟩ = f j.castSucc := by
              change (if hi : j.val + 1 = 0 then x else f ⟨j.val + 1 - 1, by omega⟩) = f j.castSucc
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
              exact congrArg f (Fin.ext (by simp))
            rw [hgj])
        have hge1 : (1 : ℝ) ≤ ∑ u ∈ E, w u := hw.2 E hE_mem
        linarith [(hdp_bounds (k - 1) x).2]

/-- **Bellman–Ford Layer-Cake Potential Inequality (`V59` Thm 1A, Menger-Free):**
    For ALL `k ≥ 1`, ALL `QFree(k)` digraphs `D`, ALL vertices `v : Fin n`, and EVERY
    fractional transversal `w : Fin n → ℝ` of `ℋ_k⁻(v) = backWalkVertexSets D k v`,
    `κ⁻(v) ≤ ∑_{u ∈ B_k⁻(v)} w u`! -/
theorem bellmanFord_layerCake_kappa_le_tauStar {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (v : Fin n)
    (w : Fin n → ℝ) (hw : IsFracTransversal (backWalkVertexSets D k v) w) :
    (revHamidouneConn D v : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u := by
  classical
  let w0 : Fin n → ℝ := fun u => if u ∈ D.kInBall k v then w u else 0
  have hw0_nn : ∀ u, 0 ≤ w0 u := fun u => by
    dsimp [w0]; split_ifs
    · exact hw.1 u
    · exact le_rfl
  have hw0_sum : ∑ u : Fin n, w0 u = ∑ u ∈ D.kInBall k v, w u := by
    dsimp [w0]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  obtain ⟨φ, hφ_bounds, hφ_v, hφ_out, hφ_relax⟩ :=
    bellmanFord_potential_exists hk D hfree v w hw
  -- Finite layer-cake telescoping over `L = vals.sort (· ≤ ·)`.
  let vals : Finset ℝ := insert 0 (insert 1 (Finset.univ.image φ))
  let L : List ℝ := vals.sort (· ≤ ·)
  have hL_pw : L.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
  have hL_mem : ∀ r, r ∈ L ↔ r ∈ vals := fun r => Finset.mem_sort (· ≤ ·)
  have h0_mem : (0 : ℝ) ∈ L := (hL_mem 0).mpr (Finset.mem_insert_self 0 _)
  have h1_mem : (1 : ℝ) ∈ L := (hL_mem 1).mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _))
  have hL_range : ∀ r ∈ L, 0 ≤ r ∧ r ≤ 1 := fun r hr => by
    rcases Finset.mem_insert.mp ((hL_mem r).mp hr) with rfl | h1
    · exact ⟨le_rfl, by norm_num⟩
    · rcases Finset.mem_insert.mp h1 with rfl | himg
      · exact ⟨by norm_num, le_rfl⟩
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp himg
        exact hφ_bounds u
  cases hL_eq : L with
  | nil => rw [hL_eq] at h0_mem; simp at h0_mem
  | cons a rest =>
      have ha0 : a = 0 := by
        have h0le : 0 ≤ a := (hL_range a (by rw [hL_eq]; simp)).1
        have ha_le0 : a ≤ 0 := by
          rw [hL_eq] at h0_mem hL_pw
          rcases List.mem_cons.mp h0_mem with rfl | hm
          · exact le_rfl
          · exact (List.pairwise_cons.mp hL_pw).1 0 hm
        linarith
      have hlast1 : (a :: rest).getLast (List.cons_ne_nil a rest) = 1 := by
        have hlast_mem : (a :: rest).getLast (List.cons_ne_nil a rest) ∈ L := by
          rw [hL_eq]; exact List.getLast_mem _
        have hle1 : (a :: rest).getLast (List.cons_ne_nil a rest) ≤ 1 := (hL_range _ hlast_mem).2
        have h1le : 1 ≤ (a :: rest).getLast (List.cons_ne_nil a rest) := by
          have : ∀ (M : List ℝ) (hM : M ≠ []), M.Pairwise (· ≤ ·) → ∀ z ∈ M, z ≤ M.getLast hM := by
            intro M; induction M with
            | nil => intro h; exact absurd rfl h
            | cons p ps ihM =>
                cases ps with
                | nil => intro _ _ z hz; simp at hz; subst hz; exact le_rfl
                | cons q qs =>
                    intro _ hpw z hz
                    rw [List.getLast_cons (List.cons_ne_nil q qs)]
                    rw [List.pairwise_cons] at hpw
                    rcases List.mem_cons.mp hz with rfl | hzm
                    · exact (hpw.1 q (by simp)).trans (ihM (List.cons_ne_nil q qs) hpw.2 q (by simp))
                    · exact ihM (List.cons_ne_nil q qs) hpw.2 z hzm
          exact this (a :: rest) (List.cons_ne_nil a rest) (hL_eq ▸ hL_pw) 1 (hL_eq ▸ h1_mem)
        linarith
      -- Define pairs `P := List.zip (a :: rest) rest`
      let P : List (ℝ × ℝ) := List.zip (a :: rest) rest
      have hP_sum : (P.map fun p => p.2 - p.1).sum = 1 := by
        have : P.map (fun p => p.2 - p.1) = List.zipWith (fun u v => v - u) (a :: rest) rest :=
          list_map_zip_eq_zipWith (fun u v => v - u) (a :: rest) rest
        rw [this, list_zipWith_diff_sum a rest, hlast1, ha0, sub_zero]
      -- For every `(t0, t1) ∈ P`, `R(t1) = {u | φ u < t1}` gives `(t1 - t0) * κ⁻(v) ≤ (t1 - t0) * |revBdry D (R t1)|`.
      let Rset : ℝ → Finset (Fin n) := fun t1 => Finset.univ.filter fun u => φ u < t1
      have hpair_bd : ∀ p ∈ P,
          (revHamidouneConn D v : ℝ) * (p.2 - p.1) ≤
            ((revBdry D (Rset p.2)).card : ℝ) * (p.2 - p.1) := fun p hp => by
        have hp_le : p.1 ≤ p.2 := by
          have hmem_zip : ∀ (M : List ℝ), M.Pairwise (· ≤ ·) → ∀ q ∈ List.zip M M.tail, q.1 ≤ q.2 := by
            intro M; induction M with
            | nil => intros; simp_all
            | cons x xs ihM =>
                cases xs with
                | nil => intros; simp_all
                | cons y ys =>
                    intro hpw q hq
                    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq
                    rw [List.pairwise_cons] at hpw
                    rcases hq with rfl | ht
                    · exact hpw.1 y (by simp)
                    · exact ihM hpw.2 q ht
          exact hmem_zip (a :: rest) (hL_eq ▸ hL_pw) p hp
        by_cases heq : p.1 = p.2
        · simp [heq]
        · have hlt : p.1 < p.2 := lt_of_le_of_ne hp_le heq
          have hp1_nn : 0 ≤ p.1 := (hL_range p.1 (by rw [hL_eq]; exact (List.of_mem_zip hp).1)).1
          have hp2_le1 : p.2 ≤ 1 :=
            (hL_range p.2 (by rw [hL_eq]; exact List.mem_cons_of_mem a (List.of_mem_zip hp).2)).2
          have hv_mem : v ∈ Rset p.2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hφ_v]⟩
          have hdisj : Disjoint (Rset p.2) (D.outNbrs v) := Finset.disjoint_left.mpr fun u hu1 hu2 => by
            have := (Finset.mem_filter.mp hu1).2
            rw [hφ_out u hu2] at this; linarith
          have hκ := revHamidouneConn_le D v (Rset p.2) hv_mem hdisj
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hκ) (by linarith)
      have h1 : (revHamidouneConn D v : ℝ) ≤
          (P.map fun p => ((revBdry D (Rset p.2)).card : ℝ) * (p.2 - p.1)).sum := by
        calc (revHamidouneConn D v : ℝ)
            = (revHamidouneConn D v : ℝ) * (P.map fun p => p.2 - p.1).sum := by rw [hP_sum, mul_one]
          _ = (P.map fun p => (revHamidouneConn D v : ℝ) * (p.2 - p.1)).sum := by
                rw [List.sum_map_mul_left]
          _ ≤ (P.map fun p => ((revBdry D (Rset p.2)).card : ℝ) * (p.2 - p.1)).sum :=
                List.sum_le_sum hpair_bd
      -- Rewrite RHS by exchanging `P` and `x : Fin n`:
      have hswap : (P.map fun p => ((revBdry D (Rset p.2)).card : ℝ) * (p.2 - p.1)).sum =
          ∑ x : Fin n, (P.map fun p => if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0).sum := by
        have hstep : ∀ M : List (ℝ × ℝ),
            (M.map fun p => ((revBdry D (Rset p.2)).card : ℝ) * (p.2 - p.1)).sum =
              ∑ x : Fin n, (M.map fun p => if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0).sum := by
          intro M; induction M with
          | nil => simp
          | cons q qs ihM =>
              simp only [List.map_cons, List.sum_cons, ihM]
              rw [Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        exact hstep P
      -- For each `x : Fin n`, bound the `P`-sum by `w0 x` via `list_zipWith_subinterval_le`!
      have hx_bound : ∀ x : Fin n,
          (P.map fun p => if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0).sum ≤ w0 x := fun x => by
        have hpt : ∀ p ∈ P,
            (if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0) ≤
              (if φ x - w0 x ≤ p.1 ∧ p.2 ≤ φ x then p.2 - p.1 else 0) := fun p hp => by
          have hp_le : p.1 ≤ p.2 := by
            have hmem_zip : ∀ (M : List ℝ), M.Pairwise (· ≤ ·) → ∀ q ∈ List.zip M M.tail, q.1 ≤ q.2 := by
              intro M; induction M with
              | nil => intros; simp_all
              | cons u us ihM =>
                  cases us with
                  | nil => intros; simp_all
                  | cons u2 us2 =>
                      intro hpw q hq
                      simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at hq
                      rw [List.pairwise_cons] at hpw
                      rcases hq with rfl | ht
                      · exact hpw.1 u2 (by simp)
                      · exact ihM hpw.2 q ht
            exact hmem_zip (a :: rest) (hL_eq ▸ hL_pw) p hp
          split_ifs with h1 h2 h2
          · exact le_rfl
          · exfalso; apply h2
            obtain ⟨hxIn, hxNot⟩ := Finset.mem_sdiff.mp h1
            have hφx_ge : p.2 ≤ φ x := by
              have hnot : ¬(φ x < p.2) := fun hlt =>
                hxNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              linarith
            obtain ⟨y, hyR, hxy_in⟩ := Finset.mem_biUnion.mp hxIn
            have hxy : D.adj x y = true := (Finset.mem_filter.mp hxy_in).2
            have hφy_lt : φ y < p.2 := (Finset.mem_filter.mp hyR).2
            have hφy_mem : φ y ∈ L := (hL_mem (φ y)).mpr
              (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ (Finset.mem_univ y))))
            have hφy_le : φ y ≤ p.1 :=
              list_zipWith_mem_of_lt hL_pw (φ y) hφy_mem p.1 p.2 (by rwa [hL_eq]) hφy_lt
            have hrel := hφ_relax x y hxy
            exact ⟨by linarith, hφx_ge⟩
          · linarith
          · exact le_rfl
        calc (P.map fun p => if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0).sum
            ≤ (P.map fun p => if φ x - w0 x ≤ p.1 ∧ p.2 ≤ φ x then p.2 - p.1 else 0).sum :=
              List.sum_le_sum hpt
          _ = (List.zipWith (fun u v => if φ x - w0 x ≤ u ∧ v ≤ φ x then v - u else 0)
                (a :: rest) rest).sum :=
              congrArg List.sum (list_map_zip_eq_zipWith
                (fun u v => if φ x - w0 x ≤ u ∧ v ≤ φ x then v - u else 0) (a :: rest) rest)
          _ ≤ φ x - (φ x - w0 x) :=
              list_zipWith_subinterval_le (φ x) (a :: rest) (φ x - w0 x) (by linarith [hw0_nn x])
                (hL_eq ▸ hL_pw)
          _ = w0 x := by ring
      calc (revHamidouneConn D v : ℝ)
          ≤ ∑ x : Fin n, (P.map fun p => if x ∈ revBdry D (Rset p.2) then p.2 - p.1 else 0).sum := by
              rwa [← hswap]
        _ ≤ ∑ x : Fin n, w0 x := Finset.sum_le_sum fun x _ => hx_bound x
        _ = ∑ u ∈ D.kInBall k v, w u := hw0_sum

/-! ### Section 1.3 — Exact König–Ore Cycle-Flower Integral Packing (`V59` Thm 1B) -/

/-- Pure finite-graph path-extraction lemma for König–Ore cycle-flower packing:
    given a partial matching `f : Fin n → Option (Fin n)` (injective where `some`) on
    `V \ {v} = I ⊔ O ⊔ M` where `f x = some y` implies `x = y ∈ M` or `(y → x)` in `D`,
    `dom(f) ⊆ I ∪ M`, `rng(f) ⊆ O ∪ M`, we can extract `≥ |dom(f)| - |M|` pairwise
    vertex-disjoint directed paths in `D - v` starting in `O` and ending in `I`! -/
private def pmChain {n : ℕ} (f : Fin n → Option (Fin n)) (x0 : Fin n) : ℕ → Option (Fin n)
  | 0 => some x0
  | t + 1 => (pmChain f x0 t).bind f

private lemma partial_matching_extract_O_to_I_paths {n : ℕ} (D : OrientedDigraph n)
    (v : Fin n) (hOI : Disjoint (D.outNbrs v) (D.inNbrs v)) :
    ∀ (m : ℕ) (S M : Finset (Fin n)) (_hS : S.card = m)
      (f : Fin n → Option (Fin n)),
      (∀ x ∈ S, f x ≠ none) →
      (∀ x, x ∉ S → f x = none) →
      (∀ x ∈ S, x ∈ D.inNbrs v ∨ x ∈ M) →
      (∀ x y, f x = some y → y ∈ D.outNbrs v ∨ y ∈ M) →
      Disjoint M (D.inNbrs v) →
      Disjoint M (D.outNbrs v) →
      v ∉ M →
      (∀ x y, f x = some y → x ≠ v ∧ y ≠ v) →
      (∀ x y, f x = some y → x = y ∨ D.adj y x = true) →
      (∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) →
      ∃ P : Finset (Finset (Fin n)),
        S.card ≤ M.card + P.card ∧
        (∀ E ∈ P, ∀ u ∈ E, u ∈ S ∨ ∃ x ∈ S, f x = some u) ∧
        (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
        (∀ E ∈ P, ∃ (len : ℕ) (g : Fin (len + 1) → Fin n),
          Function.Injective g ∧
          g 0 ∈ D.outNbrs v ∧ g (Fin.last len) ∈ D.inNbrs v ∧
          (∀ i : Fin (len + 1), g i ≠ v) ∧
          (∀ i : Fin len, D.adj (g i.castSucc) (g i.succ) = true) ∧
          E = Finset.univ.image g) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro S M hScard f hS_some hS_none hS_dom hS_rng hMI hMO hvM hne_v hadj hinj
      by_cases hSI : (S ∩ D.inNbrs v).Nonempty
      · obtain ⟨x0, hx0⟩ := hSI
        have hx0S : x0 ∈ S := (Finset.mem_inter.mp hx0).1
        have hx0I : x0 ∈ D.inNbrs v := (Finset.mem_inter.mp hx0).2
        have hy_notI : ∀ x y, f x = some y → y ∉ D.inNbrs v := fun x y hxy hyI => by
          rcases hS_rng x y hxy with hyO | hyM
          · exact Finset.disjoint_left.mp hOI hyO hyI
          · exact Finset.disjoint_left.mp hMI hyM hyI
        let chain := pmChain f x0
        have hchain_ne_x0 : ∀ t, 1 ≤ t → chain t ≠ some x0 := fun t ht heq => by
          cases t with
          | zero => omega
          | succ t =>
              change (chain t).bind f = some x0 at heq
              cases hct : chain t with
              | none => rw [hct] at heq; simp at heq
              | some u =>
                  rw [hct] at heq; simp only [Option.bind_some] at heq
                  exact hy_notI u x0 heq hx0I
        have hchain_inj : ∀ a b u, chain a = some u → chain b = some u → a = b := by
          intro a; induction a with
          | zero =>
              intro b u ha hb
              change some x0 = some u at ha; injection ha with heq; subst heq
              cases b with
              | zero => rfl
              | succ b => exact absurd hb (hchain_ne_x0 (b + 1) (by omega))
          | succ a iha =>
              intro b u ha hb
              cases b with
              | zero =>
                  change some x0 = some u at hb; injection hb with heq; subst heq
                  exact absurd ha (hchain_ne_x0 (a + 1) (by omega))
              | succ b =>
                  change (chain a).bind f = some u at ha
                  change (chain b).bind f = some u at hb
                  cases hca : chain a with
                  | none => rw [hca] at ha; simp at ha
                  | some ua =>
                      cases hcb : chain b with
                      | none => rw [hcb] at hb; simp at hb
                      | some ub =>
                          rw [hca] at ha; rw [hcb] at hb
                          simp only [Option.bind_some] at ha hb
                          have hu : ua = ub := hinj ua ub u ha hb
                          exact congrArg Nat.succ (iha b ua hca (hu ▸ hcb))
        have hex_end : ∃ L : ℕ, (∀ t ≤ L, (chain t).isSome) ∧ chain (L + 1) = none := by
          have hex_none : ∃ t ≤ n, chain t = none := by
            by_contra hall; push Not at hall
            have hinj_fin : Function.Injective (fun t : Fin (n + 1) =>
                Option.get (chain t.val) (Option.isSome_iff_ne_none.mpr (hall t.val (by omega)))) := by
              intro a b heq
              have ha : chain a.val = some (Option.get (chain a.val) (Option.isSome_iff_ne_none.mpr (hall a.val (by omega)))) :=
                (Option.some_get _).symm
              have hb : chain b.val = some (Option.get (chain b.val) (Option.isSome_iff_ne_none.mpr (hall b.val (by omega)))) :=
                (Option.some_get _).symm
              dsimp only at heq
              rw [heq] at ha
              exact Fin.ext (hchain_inj a.val b.val _ ha hb)
            have hc := Fintype.card_le_of_injective _ hinj_fin
            simp at hc
          let Nset := (Finset.range (n + 1)).filter fun t => chain t = none
          have hNne : Nset.Nonempty := by
            obtain ⟨t, ht, htn⟩ := hex_none
            exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), htn⟩⟩
          let t0 := Nset.min' hNne
          have ht0_mem : chain t0 = none := (Finset.mem_filter.mp (Finset.min'_mem Nset hNne)).2
          have ht0_pos : 1 ≤ t0 := by
            cases ht0 : t0 with
            | zero => rw [ht0] at ht0_mem; simp [chain, pmChain] at ht0_mem
            | succ _ => omega
          refine ⟨t0 - 1, fun t ht => ?_, by rwa [Nat.sub_add_cancel ht0_pos]⟩
          rw [Option.isSome_iff_ne_none]
          intro hnone
          have ht0_lt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.min'_mem Nset hNne)).1
          have hle := Finset.min'_le Nset t
            (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hnone⟩)
          omega
        obtain ⟨L, hL_some, hL_end⟩ := hex_end
        have hL_pos : 1 ≤ L := by
          cases hL : L with
          | zero =>
              rw [hL] at hL_end
              change f x0 = none at hL_end
              exact absurd hL_end (hS_some x0 hx0S)
          | succ _ => omega
        let cval : Fin (L + 1) → Fin n := fun i =>
          Option.get (chain i.val) (hL_some i.val (by omega))
        have hcval_eq : ∀ i : Fin (L + 1), chain i.val = some (cval i) := fun i =>
          (Option.some_get _).symm
        have hcval_0 : cval 0 = x0 := by
          have h0 := hcval_eq 0; change some x0 = some (cval 0) at h0; exact (Option.some.inj h0).symm
        have hcval_inj : Function.Injective cval := fun i j hij =>
          Fin.ext (hchain_inj i.val j.val (cval i) (hcval_eq i) (hij ▸ hcval_eq j))
        have hcval_step : ∀ i : Fin L, f (cval i.castSucc) = some (cval i.succ) := fun i => by
          have h1 := hcval_eq i.succ
          change (chain i.castSucc.val).bind f = some (cval i.succ) at h1
          rw [hcval_eq i.castSucc, Option.bind_some] at h1; exact h1
        have hcval_adj : ∀ i : Fin L, D.adj (cval i.succ) (cval i.castSucc) = true := fun i => by
          rcases hadj _ _ (hcval_step i) with heq | ha
          · have : i.castSucc = i.succ := hcval_inj heq
            have := congrArg Fin.val this; simp at this
          · exact ha
        have hcval_inS : ∀ i : Fin L, cval i.castSucc ∈ S := fun i => by
          by_contra hnot
          have := hS_none _ hnot; rw [hcval_step i] at this; cases this
        have hcval_last_notS : cval (Fin.last L) ∉ S := fun hmem => by
          have h1 : f (cval (Fin.last L)) = none := by
            have h2 : (chain (Fin.last L).val).bind f = none := hL_end
            rw [hcval_eq (Fin.last L), Option.bind_some] at h2; exact h2
          exact hS_some _ hmem h1
        have hcval_mid_M : ∀ i : Fin L, 1 ≤ i.val → cval i.castSucc ∈ M := fun i hi1 => by
          have hstep := hcval_step ⟨i.val - 1, by omega⟩
          have hsucc : (⟨i.val - 1, by omega⟩ : Fin L).succ = i.castSucc :=
            Fin.ext (by simp [Fin.succ, Fin.castSucc]; omega)
          rw [hsucc] at hstep
          have hnotI : cval i.castSucc ∉ D.inNbrs v := hy_notI _ _ hstep
          rcases hS_dom _ (hcval_inS i) with hI | hM
          · exact absurd hI hnotI
          · exact hM
        let Cset : Finset (Fin n) := Finset.univ.image fun i : Fin L => cval i.castSucc
        have hCset_sub : Cset ⊆ S := fun u hu => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu; exact hcval_inS i
        have hCset_card : Cset.card = L := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.castSucc_inj.mp (hcval_inj h)),
            Finset.card_univ, Fintype.card_fin]
        let Eset : Finset (Fin n) := Finset.univ.image cval
        have hEset_mem : ∀ u ∈ Eset, u ∈ S ∨ ∃ x ∈ S, f x = some u := fun u hu => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          by_cases hil : i.val < L
          · exact Or.inl (hcval_inS ⟨i.val, hil⟩)
          · have hiL : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
            rw [hiL]
            have hst := hcval_step ⟨L - 1, by omega⟩
            have hsu : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L :=
              Fin.ext (by simp [Fin.last]; omega)
            rw [hsu] at hst
            exact Or.inr ⟨cval (⟨L - 1, by omega⟩ : Fin L).castSucc, hcval_inS ⟨L - 1, by omega⟩, hst⟩
        let S' := S \ Cset
        let M' := M \ Eset
        let f' : Fin n → Option (Fin n) := fun x => if x ∈ S' then f x else none
        have hS'_card_add : S'.card + L = S.card := by
          rw [← hCset_card]; exact Finset.card_sdiff_add_card_eq_card hCset_sub
        have hS'_lt : S'.card < m := by omega
        -- Check `f'` never lands in `Eset`:
        have hf'_not_Eset : ∀ x y, f' x = some y → y ∉ Eset := fun x y hxy hyE => by
          dsimp [f'] at hxy; split_ifs at hxy with hxS'
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hyE
          by_cases hi0 : i.val = 0
          · have : i = 0 := Fin.ext hi0; rw [this, hcval_0] at hxy
            exact hy_notI x x0 hxy hx0I
          · have hst := hcval_step ⟨i.val - 1, by omega⟩
            have hsu : (⟨i.val - 1, by omega⟩ : Fin L).succ = i :=
              Fin.ext (by simp [Fin.succ]; omega)
            rw [hsu] at hst
            have hxeq := hinj x _ (cval i) hxy hst
            exact (Finset.mem_sdiff.mp hxS').2 (hxeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hS'_not_Eset : ∀ x ∈ S', x ∉ Eset := fun x hx hxE => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxE
          by_cases hil : i.val < L
          · exact (Finset.mem_sdiff.mp hx).2
              (Finset.mem_image.mpr ⟨⟨i.val, hil⟩, Finset.mem_univ _, rfl⟩)
          · have hiL : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
            rw [hiL] at hx
            exact hcval_last_notS (Finset.mem_sdiff.mp hx).1
        -- Invoke IH on `(S', M', f')`!
        obtain ⟨P', hP'_card, hP'_sub, hP'_disj, hP'_paths⟩ := ih S'.card hS'_lt S' M' rfl f'
          (fun x hx => by simp only [f', hx, ↓reduceIte]; exact hS_some x (Finset.mem_sdiff.mp hx).1)
          (fun x hx => by simp [f', hx])
          (fun x hx => by
            rcases hS_dom x (Finset.mem_sdiff.mp hx).1 with hI | hM
            · exact Or.inl hI
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hM, hS'_not_Eset x hx⟩))
          (fun x y hxy => by
            have hy_notE := hf'_not_Eset x y hxy
            dsimp [f'] at hxy; split_ifs at hxy with hxS'
            rcases hS_rng x y hxy with hO | hM
            · exact Or.inl hO
            · exact Or.inr (Finset.mem_sdiff.mpr ⟨hM, hy_notE⟩))
          (hMI.mono_left Finset.sdiff_subset)
          (hMO.mono_left Finset.sdiff_subset)
          (fun hv => hvM (Finset.mem_sdiff.mp hv).1)
          (fun x y hxy => by dsimp [f'] at hxy; split_ifs at hxy with hxS'; exact hne_v x y hxy)
          (fun x y hxy => by dsimp [f'] at hxy; split_ifs at hxy with hxS'; exact hadj x y hxy)
          (fun x₁ x₂ y h1 h2 => by
            dsimp [f'] at h1 h2
            split_ifs at h1 with hx1
            split_ifs at h2 with hx2
            exact hinj x₁ x₂ y h1 h2)
        have hP'_disj_Eset : ∀ E ∈ P', Disjoint E Eset := fun E hE =>
          Finset.disjoint_left.mpr fun u huE huEset => by
            rcases hP'_sub E hE u huE with huS' | ⟨x, hxS', hfx⟩
            · exact hS'_not_Eset u huS' huEset
            · exact hf'_not_Eset x u hfx huEset
        have hP'_sub_orig : ∀ E ∈ P', ∀ u ∈ E, u ∈ S ∨ ∃ x ∈ S, f x = some u := fun E hE u hu => by
          rcases hP'_sub E hE u hu with huS' | ⟨x, hxS', hfx⟩
          · exact Or.inl (Finset.mem_sdiff.mp huS').1
          · dsimp [f'] at hfx; simp only [hxS', ↓reduceIte] at hfx
            exact Or.inr ⟨x, (Finset.mem_sdiff.mp hxS').1, hfx⟩
        -- Count `(M ∩ Eset).card`: at least `L - 1` (the interior vertices `1..L-1`), and `L` if `cval L ∈ M`!
        let Mid : Finset (Fin n) := (Finset.univ.filter fun i : Fin L => 1 ≤ i.val).image
          fun i : Fin L => cval i.castSucc
        have hMid_sub : Mid ⊆ M ∩ Eset := fun u hu => by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
          exact Finset.mem_inter.mpr ⟨hcval_mid_M i (Finset.mem_filter.mp hi).2,
            Finset.mem_image_of_mem cval (Finset.mem_univ _)⟩
        have hMid_card : Mid.card = L - 1 := by
          rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.castSucc_inj.mp (hcval_inj h))]
          have h1 : (Finset.univ.filter fun i : Fin L => 1 ≤ i.val) = Finset.univ.erase ⟨0, by omega⟩ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
            omega
          rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        have hM_split : M'.card + (M ∩ Eset).card = M.card := by
          have : M \ (M ∩ Eset) = M' := by ext u; simp [M']
          rw [← this]; exact Finset.card_sdiff_add_card_eq_card Finset.inter_subset_left
        -- Check whether `cval (Fin.last L) ∈ D.outNbrs v` or `∈ M`!
        have hlast_step := hcval_step ⟨L - 1, by omega⟩
        have hsu_last : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
        rw [hsu_last] at hlast_step
        rcases hS_rng _ _ hlast_step with hlastO | hlastM
        · -- Case 1: `cval (Fin.last L) ∈ O_D(v)`, so `Eset` is a valid `O → I` path!
          have hEset_not_P' : Eset ∉ P' := fun hmem => by
            have hd := hP'_disj_Eset Eset hmem
            exact Finset.disjoint_left.mp hd (Finset.mem_image_of_mem cval (Finset.mem_univ 0))
              (Finset.mem_image_of_mem cval (Finset.mem_univ 0))
          have hMid_le : L - 1 ≤ (M ∩ Eset).card := hMid_card ▸ Finset.card_le_card hMid_sub
          refine ⟨insert Eset P', ?_, ?_, ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hEset_not_P']; omega
          · intro E hE u hu
            rcases Finset.mem_insert.mp hE with rfl | hE'
            · exact hEset_mem u hu
            · exact hP'_sub_orig E hE' u hu
          · intro E₁ h1 E₂ h2 hne
            rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
            rcases Finset.mem_insert.mp h2 with rfl | h2'
            · exact absurd rfl hne
            · exact (hP'_disj_Eset E₂ h2').symm
            · exact hP'_disj_Eset E₁ h1'
            · exact hP'_disj E₁ h1' E₂ h2' hne
          · intro E hE
            rcases Finset.mem_insert.mp hE with rfl | hE'
            · -- Reverse `cval` to get forward `O → I` path `g`:
              let g : Fin (L + 1) → Fin n := fun i => cval ⟨L - i.val, by omega⟩
              refine ⟨L, g, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro i j hij
                have := hcval_inj hij
                have hval := congrArg Fin.val this; dsimp at hval
                exact Fin.ext (by omega)
              · have : g 0 = cval (Fin.last L) := by simp [g, Fin.last]
                rw [this]; exact hlastO
              · have : g (Fin.last L) = x0 := by
                  have h1 : (⟨L - (Fin.last L).val, by omega⟩ : Fin (L + 1)) = 0 :=
                    Fin.ext (by simp [Fin.last])
                  change cval ⟨L - (Fin.last L).val, by omega⟩ = x0
                  rw [h1, hcval_0]
                rw [this]; exact hx0I
              · intro i
                let j : Fin (L + 1) := ⟨L - i.val, by omega⟩
                by_cases hjl : j.val < L
                · exact (hne_v _ _ (hcval_step ⟨j.val, hjl⟩)).1
                · have hjL : j = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
                  change cval j ≠ v; rw [hjL]; exact (hne_v _ _ hlast_step).2
              · intro i
                have ha := hcval_adj ⟨L - 1 - i.val, by omega⟩
                have h1 : (⟨L - 1 - i.val, by omega⟩ : Fin L).succ = ⟨L - i.castSucc.val, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, Fin.castSucc]; omega)
                have h2 : (⟨L - 1 - i.val, by omega⟩ : Fin L).castSucc = ⟨L - i.succ.val, by omega⟩ :=
                  Fin.ext (by simp [Fin.succ, Fin.castSucc]; omega)
                rw [h1, h2] at ha; exact ha
              · ext u; simp only [Eset, g, Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨i, rfl⟩
                  refine ⟨⟨L - i.val, by omega⟩, congrArg cval (Fin.ext (by dsimp; omega))⟩
                · rintro ⟨i, rfl⟩; exact ⟨⟨L - i.val, by omega⟩, rfl⟩
            · exact hP'_paths E hE'
        · -- Case 2: `cval (Fin.last L) ∈ M`! Then `insert (cval (Fin.last L)) Mid ⊆ M ∩ Eset` has card `L`!
          have hlast_not_Mid : cval (Fin.last L) ∉ Mid := fun hm => by
            obtain ⟨i, _, heq⟩ := Finset.mem_image.mp hm
            have := congrArg Fin.val (hcval_inj heq); simp [Fin.last] at this; omega
          have hsub_L : insert (cval (Fin.last L)) Mid ⊆ M ∩ Eset := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hm
            · exact Finset.mem_inter.mpr ⟨hlastM, Finset.mem_image_of_mem cval (Finset.mem_univ _)⟩
            · exact hMid_sub hm
          have hcard_L : L ≤ (M ∩ Eset).card := by
            have hc := Finset.card_le_card hsub_L
            rw [Finset.card_insert_of_notMem hlast_not_Mid, hMid_card] at hc; omega
          exact ⟨P', by omega, hP'_sub_orig, hP'_disj, hP'_paths⟩
      · -- Base case: `S ∩ D.inNbrs v = ∅`, so `S ⊆ M` directly!
        have hSM : S ⊆ M := fun x hx => by
          rcases hS_dom x hx with hI | hM
          · exact absurd ⟨x, Finset.mem_inter.mpr ⟨hx, hI⟩⟩ hSI
          · exact hM
        exact ⟨∅, by have := Finset.card_le_card hSM; simp; omega,
          fun _ h => by simp at h, fun _ h => by simp at h, fun _ h => by simp at h⟩

/-- **Exact König–Ore Cycle-Flower Integral Packing (`V59` Thm 1B):**
    For ALL `k ≥ 1`, ALL `QFree(k)` digraphs `D`, and ALL vertices `v : Fin n`,
    there exists a family `P ⊆ backWalkVertexSets D k v` of **pairwise vertex-disjoint**
    backward `k`-paths with:
    1. `revHamidouneConn D v ≤ P.card`;
    2. `(P.card : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u` for EVERY fractional transversal `w` of `ℋ_k⁻(v)`;
    3. `k * revHamidouneConn D v ≤ k * P.card` and `k * P.card ≤ (D.kInBall k v).card`! -/
theorem konigOre_cycleFlower_disjoint_kPaths {n k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (v : Fin n) :
    ∃ P : Finset (Finset (Fin n)),
      P ⊆ backWalkVertexSets D k v ∧
      (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
      revHamidouneConn D v ≤ P.card ∧
      (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
        (P.card : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
      k * P.card ≤ (D.kInBall k v).card := by
  classical
  -- Helper: from ANY pairwise disjoint `P ⊆ backWalkVertexSets D k v`, the transversal & ball bounds follow immediately!
  have hfinish : ∀ P : Finset (Finset (Fin n)),
      P ⊆ backWalkVertexSets D k v →
      (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) →
      revHamidouneConn D v ≤ P.card →
      ∃ P' : Finset (Finset (Fin n)),
        P' ⊆ backWalkVertexSets D k v ∧
        (∀ E₁ ∈ P', ∀ E₂ ∈ P', E₁ ≠ E₂ → Disjoint E₁ E₂) ∧
        revHamidouneConn D v ≤ P'.card ∧
        (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
          (P'.card : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
        k * P'.card ≤ (D.kInBall k v).card := by
    intro P hPsub hPdisj hPge
    have hE_info : ∀ E ∈ P, E.card = k ∧ E ⊆ D.kInBall k v := fun E hE => by
      obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp (hPsub hE)).2
      have hinj : Function.Injective (fun i : Fin k => f i.castSucc) := fun _ _ h => Fin.castSucc_inj.mp (m41_walk_nodup_of_qfree hfree le_rfl f hfa h)
      refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin], fun u hu => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k _ v).mpr ?_⟩
      let d := k - i.val
      let p : Fin (d + 1) → Fin n := fun t => f ⟨i.val + t.val, by omega⟩
      have hp : ∀ t : Fin d, D.adj (p t.castSucc) (p t.succ) = true := fun t => by
        have h := hfa ⟨i.val + t.val, by omega⟩
        have h1 : (⟨i.val + t.val, by omega⟩ : Fin k).castSucc = ⟨i.val + t.castSucc.val, by omega⟩ :=
          Fin.ext (by simp [Fin.castSucc])
        have h2 : (⟨i.val + t.val, by omega⟩ : Fin k).succ = ⟨i.val + t.succ.val, by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [h1, h2] at h; exact h
      have hw := m41_hasWalk_of_fun D d p hp
      have hp0 : p 0 = f i.castSucc := congrArg f (Fin.ext (by simp [Fin.castSucc]))
      have hpl : p (Fin.last d) = v := by
        have : (⟨i.val + (Fin.last d).val, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [Fin.last]; omega)
        change f ⟨i.val + (Fin.last d).val, by omega⟩ = v
        rw [this]; exact hfv
      rw [hp0, hpl] at hw
      exact ⟨d, by omega, by omega, hw⟩
    refine ⟨P, hPsub, hPdisj, hPge, fun w hw => ?_, ?_⟩
    · have hU_sub : P.biUnion id ⊆ D.kInBall k v := by
        intro u hu; obtain ⟨E, hE, huE⟩ := Finset.mem_biUnion.mp hu
        exact (hE_info E hE).2 huE
      calc (P.card : ℝ) = ∑ _E ∈ P, (1 : ℝ) := by simp
        _ ≤ ∑ E ∈ P, ∑ u ∈ E, w u := Finset.sum_le_sum fun E hE => hw.2 E (hPsub hE)
        _ = ∑ u ∈ P.biUnion id, w u := (Finset.sum_biUnion (fun E₁ h1 E₂ h2 hne => hPdisj E₁ h1 E₂ h2 hne)).symm
        _ ≤ ∑ u ∈ D.kInBall k v, w u := Finset.sum_le_sum_of_subset_of_nonneg hU_sub fun u _ _ => hw.1 u
    · have hU_sub : P.biUnion id ⊆ D.kInBall k v := by
        intro u hu; obtain ⟨E, hE, huE⟩ := Finset.mem_biUnion.mp hu
        exact (hE_info E hE).2 huE
      have hU_card : (P.biUnion id).card = ∑ E ∈ P, E.card :=
        Finset.card_biUnion (fun E₁ h1 E₂ h2 hne => hPdisj E₁ h1 E₂ h2 hne)
      have hsum : ∑ E ∈ P, E.card = k * P.card := by
        rw [Finset.sum_congr rfl fun E hE => (hE_info E hE).1, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [← hsum, ← hU_card]; exact Finset.card_le_card hU_sub
  -- Case `k = 1`: singletons `{x}` for `x ∈ D.inNbrs v`.
  by_cases hk1 : k = 1
  · subst hk1
    let P : Finset (Finset (Fin n)) := (D.inNbrs v).image fun x => {x}
    refine hfinish P ?_ ?_ ?_
    · intro E hE
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hE
      let f : Fin 2 → Fin n := ![x, v]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, rfl, fun i => ?_, ?_⟩
      · fin_cases i; exact (Finset.mem_filter.mp hx).2
      · ext u; simp [f]
    · intro E₁ h1 E₂ h2 hne
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.disjoint_singleton.mpr fun heq => hne (by rw [heq])
    · rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h)]
      exact revHamidouneConn_le_inDeg D v
  · -- Case `k ≥ 2`: König–Ore bipartite matching via Hall's theorem with `defic = d⁻(v) - κ⁻(v)` dummy targets!
    have hk2 : 2 ≤ k := by omega
    have hOI : Disjoint (D.outNbrs v) (D.inNbrs v) := Finset.disjoint_left.mpr fun u huO huI => by
      have h1 : D.adj v u = true := (Finset.mem_filter.mp huO).2
      have h2 : D.adj u v = true := (Finset.mem_filter.mp huI).2
      rw [D.antisymm v u h1] at h2; cases h2
    let I := D.inNbrs v
    let O := D.outNbrs v
    let M := ((Finset.univ : Finset (Fin n)).erase v \ I) \ O
    let X := I ∪ M
    let Y := O ∪ M
    have hv_notI : v ∉ I := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hv_notO : v ∉ O := fun h => by have := (Finset.mem_filter.mp h).2; rw [D.irrefl] at this; cases this
    have hv_notM : v ∉ M := fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1).1 rfl
    have hMI : Disjoint M I := Finset.disjoint_left.mpr fun u huM huI =>
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp huM).1).2 huI
    have hMO : Disjoint M O := Finset.disjoint_left.mpr fun u huM huO =>
      (Finset.mem_sdiff.mp huM).2 huO
    have hX_eq : X = (Finset.univ.erase v) \ O := by
      ext u; simp only [X, M, Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro (huI | ⟨⟨huv, _⟩, huO⟩)
        · exact ⟨fun h => hv_notI (h ▸ huI), fun huO => Finset.disjoint_left.mp hOI huO huI⟩
        · exact ⟨huv, huO⟩
      · rintro ⟨huv, huO⟩
        by_cases huI : u ∈ I
        · exact Or.inl huI
        · exact Or.inr ⟨⟨huv, huI⟩, huO⟩
    have hX_card : X.card = I.card + M.card := Finset.card_union_of_disjoint hMI.symm
    let κ := revHamidouneConn D v
    have hκ_le : κ ≤ I.card := revHamidouneConn_le_inDeg D v
    let defic := I.card - κ
    -- Bipartite neighborhood `N_B(x) = {y ∈ Y : x = y ∨ y → x}` padded with `Fin defic`:
    let NB : Fin n → Finset (Fin n) := fun x => Y.filter fun y => x = y ∨ D.adj y x = true
    let padN : X → Finset (Fin n ⊕ Fin defic) := fun x =>
      (NB x.1).image Sum.inl ∪ Finset.univ.image Sum.inr
    -- Verify Hall's condition `s.card ≤ (s.biUnion padN).card` for EVERY `s : Finset X`:
    have hHall : ∀ s : Finset X, s.card ≤ (s.biUnion padN).card := fun s => by
      by_cases hs : s = ∅
      · subst hs; simp
      · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
        let R' : Finset (Fin n) := s.image Subtype.val
        have hR'_card : R'.card = s.card := Finset.card_image_of_injective _ Subtype.val_injective
        have hR'_sub : R' ⊆ X := fun u hu => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact x.2
        have hv_notR' : v ∉ R' := fun hv => by
          have := hX_eq ▸ hR'_sub hv
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp this).1).1 rfl
        let R := insert v R'
        have hR_disjO : Disjoint R O := Finset.disjoint_insert_left.mpr
          ⟨hv_notO, Finset.disjoint_left.mpr fun u huR' huO =>
            (Finset.mem_sdiff.mp (hX_eq ▸ hR'_sub huR')).2 huO⟩
        have hκ_R : κ ≤ (revBdry D R).card := revHamidouneConn_le D v R (Finset.mem_insert_self v R') hR_disjO
        -- Disjoint union identity: `R ∪ I_D(R) = {v} ⊔ I ⊔ (R'.biUnion NB)`!
        have hU_eq : R ∪ R.biUnion D.inNbrs = insert v (I ∪ R'.biUnion NB) := by
          ext u
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_biUnion, R, NB, Finset.mem_filter]
          constructor
          · rintro ((rfl | huR') | ⟨x, rfl | hxR', hux⟩)
            · exact Or.inl rfl
            · by_cases huI : u ∈ I
              · exact Or.inr (Or.inl huI)
              · have huX := hR'_sub huR'
                have huM : u ∈ M := by
                  rcases Finset.mem_union.mp huX with h | h
                  · exact absurd h huI
                  · exact h
                exact Or.inr (Or.inr ⟨u, huR', Finset.mem_union_right _ huM, Or.inl rfl⟩)
            · exact Or.inr (Or.inl hux)
            · by_cases huv : u = v
              · exact Or.inl huv
              · by_cases huI : u ∈ I
                · exact Or.inr (Or.inl huI)
                · have huY : u ∈ Y := by
                    by_cases huO : u ∈ O
                    · exact Finset.mem_union_left _ huO
                    · exact Finset.mem_union_right _
                        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩, huI⟩, huO⟩)
                  exact Or.inr (Or.inr ⟨x, hxR', huY, Or.inr (Finset.mem_filter.mp hux).2⟩)
          · rintro (rfl | huI | ⟨x, hxR', _, rfl | hux⟩)
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr ⟨v, Or.inl rfl, huI⟩
            · exact Or.inl (Or.inr hxR')
            · exact Or.inr ⟨x, Or.inr hxR', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
        have hdisj_I_NB : Disjoint I (R'.biUnion NB) := Finset.disjoint_left.mpr fun u huI huNB => by
          obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp huNB
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hmem).1 with huO | huM
          · exact Finset.disjoint_left.mp hOI huO huI
          · exact Finset.disjoint_left.mp hMI huM huI
        have hv_not_NB : v ∉ R'.biUnion NB := fun hv => by
          obtain ⟨_, _, hmem⟩ := Finset.mem_biUnion.mp hv
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hmem).1 with hO | hM
          · exact hv_notO hO
          · exact hv_notM hM
        have hLHS_card : (R ∪ R.biUnion D.inNbrs).card = 1 + R'.card + (revBdry D R).card := by
          have h1 : R ∪ R.biUnion D.inNbrs = R ∪ revBdry D R := by ext u; simp [revBdry]
          have hdisj_R : Disjoint R (revBdry D R) := Finset.disjoint_sdiff
          rw [h1, Finset.card_union_of_disjoint hdisj_R]
          dsimp only [R]; rw [Finset.card_insert_of_notMem hv_notR']; omega
        have hRHS_card : (insert v (I ∪ R'.biUnion NB)).card = 1 + I.card + (R'.biUnion NB).card := by
          rw [Finset.card_insert_of_notMem (by simp [hv_notI, hv_not_NB]),
            Finset.card_union_of_disjoint hdisj_I_NB]; omega
        have hbd_eq : (revBdry D R).card + R'.card = I.card + (R'.biUnion NB).card := by
          have := congrArg Finset.card hU_eq; rw [hLHS_card, hRHS_card] at this; omega
        -- Relate `(s.biUnion padN).card` to `(R'.biUnion NB).card + defic`:
        have hbiU_eq : s.biUnion padN = (R'.biUnion NB).image Sum.inl ∪ Finset.univ.image Sum.inr := by
          ext z; cases z with
          | inl y =>
              simp only [Finset.mem_biUnion, padN, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
                true_and, Sum.inl.injEq, reduceCtorEq, exists_false, or_false, R']
              constructor
              · rintro ⟨x, hx, y', hy', rfl⟩; exact ⟨y', ⟨x.1, ⟨x, hx, rfl⟩, hy'⟩, rfl⟩
              · rintro ⟨y', ⟨u, ⟨x, hx, rfl⟩, hy'⟩, rfl⟩; exact ⟨x, hx, y', hy', rfl⟩
          | inr d =>
              obtain ⟨x0, hx0⟩ := hsne
              constructor
              · intro _
                exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))
              · intro _
                exact Finset.mem_biUnion.mpr ⟨x0, hx0,
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ d))⟩
        have hdisj_lr : Disjoint ((R'.biUnion NB).image Sum.inl)
            ((Finset.univ : Finset (Fin defic)).image Sum.inr) :=
          Finset.disjoint_left.mpr fun z h1 h2 => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
        rw [hbiU_eq, Finset.card_union_of_disjoint hdisj_lr,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
        omega
    obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective padN).mp hHall
    -- Restrict `φ` to `S := {x ∈ X : (φ x).isLeft}`:
    let S_good : Finset X := Finset.univ.filter fun x : X => (φ x).isLeft
    let S_bad : Finset X := Finset.univ.filter fun x : X => !(φ x).isLeft
    have hbad_le : S_bad.card ≤ defic := by
      have h1 : S_bad.card ≤ ((Finset.univ : Finset (Fin defic)).image (Sum.inr : Fin defic → Fin n ⊕ Fin defic)).card := by
        refine Finset.card_le_card_of_injOn φ (fun x hx => ?_) (fun a _ b _ h => hφ_inj h)
        have hnotL : (φ x).isLeft = false := by
          have := (Finset.mem_filter.mp hx).2; simpa using this
        cases hfx : φ x with
        | inl _ => rw [hfx] at hnotL; simp at hnotL
        | inr d => exact Finset.mem_image_of_mem Sum.inr (Finset.mem_univ d)
      rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    have hsplit : S_good.card + S_bad.card = X.card := by
      have hdisj : Disjoint S_good S_bad := Finset.disjoint_left.mpr fun x h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
        simp [a] at b
      have hu : S_good ∪ S_bad = Finset.univ := by
        ext x; simp only [S_good, S_bad, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases (φ x).isLeft <;> simp
      rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_coe]
    let S : Finset (Fin n) := S_good.image Subtype.val
    have hS_card : S.card = S_good.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS_ge : M.card + κ ≤ S.card := by omega
    let f : Fin n → Option (Fin n) := fun x =>
      if hx : x ∈ X then
        match φ ⟨x, hx⟩ with
        | Sum.inl y => some y
        | Sum.inr _ => none
      else none
    have hS_some : ∀ x ∈ S, f x ≠ none := fun x hx => by
      obtain ⟨⟨x', hx'⟩, hxg, rfl⟩ := Finset.mem_image.mp hx
      have hL : (φ ⟨x', hx'⟩).isLeft = true := (Finset.mem_filter.mp hxg).2
      dsimp [f]; simp only [hx', ↓reduceDIte]
      cases hfx : φ ⟨x', hx'⟩ with
      | inl y => simp
      | inr _ => rw [hfx] at hL; simp at hL
    have hS_none : ∀ x, x ∉ S → f x = none := fun x hx => by
      dsimp [f]; split_ifs with hxX
      · cases hfx : φ ⟨x, hxX⟩ with
        | inl y =>
            exfalso; apply hx
            exact Finset.mem_image.mpr ⟨⟨x, hxX⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hfx]⟩, rfl⟩
        | inr _ => rfl
      · rfl
    have hfx_mem : ∀ x y, f x = some y → x ∈ X ∧ y ∈ NB x := fun x y hxy => by
      dsimp [f] at hxy; split_ifs at hxy with hxX
      cases hfx : φ ⟨x, hxX⟩ with
      | inl y' =>
          rw [hfx] at hxy; injection hxy with hy; subst hy
          have hmem := hφ_mem ⟨x, hxX⟩
          rw [hfx] at hmem
          rcases Finset.mem_union.mp hmem with hL | hR
          · obtain ⟨y2, hy2, heq⟩ := Finset.mem_image.mp hL
            injection heq with hy2eq; exact ⟨hxX, hy2eq ▸ hy2⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hR; cases heq
      | inr _ => rw [hfx] at hxy; cases hxy
    obtain ⟨P0, hP0_card, _, hP0_disj, hP0_paths⟩ :=
      partial_matching_extract_O_to_I_paths D v hOI S.card S M rfl f
        hS_some hS_none
        (fun x hx => by
          obtain ⟨⟨x', hx'⟩, _, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_union.mp hx')
        (fun x y hxy => Finset.mem_union.mp (Finset.mem_filter.mp (hfx_mem x y hxy).2).1)
        hMI hMO hv_notM
        (fun x y hxy => by
          obtain ⟨hxX, hyNB⟩ := hfx_mem x y hxy
          refine ⟨fun h => ?_, fun h => ?_⟩
          · rcases Finset.mem_union.mp hxX with hI | hM
            · exact hv_notI (h ▸ hI)
            · exact hv_notM (h ▸ hM)
          · rcases Finset.mem_union.mp (Finset.mem_filter.mp hyNB).1 with hO | hM
            · exact hv_notO (h ▸ hO)
            · exact hv_notM (h ▸ hM))
        (fun x y hxy => (Finset.mem_filter.mp (hfx_mem x y hxy).2).2)
        (fun x₁ x₂ y h1 h2 => by
          dsimp [f] at h1 h2
          split_ifs at h1 with hx1
          split_ifs at h2 with hx2
          cases hfx1 : φ ⟨x₁, hx1⟩ with
          | inr _ => rw [hfx1] at h1; cases h1
          | inl y1 =>
              cases hfx2 : φ ⟨x₂, hx2⟩ with
              | inr _ => rw [hfx2] at h2; cases h2
              | inl y2 =>
                  rw [hfx1] at h1; rw [hfx2] at h2
                  injection h1 with hy1; injection h2 with hy2
                  have heq : φ ⟨x₁, hx1⟩ = φ ⟨x₂, hx2⟩ := by rw [hfx1, hfx2, hy1, hy2]
                  exact congrArg Subtype.val (hφ_inj heq))
    -- Each path `E ∈ P0` goes `g 0 ∈ O_D(v) → ... → g len ∈ I_D(v)` in `D - v`, so closing with `v`
    -- gives a cycle of length `len + 2 ≥ k + 1`, hence `len + 1 ≥ k`! Take its terminal `k`-suffix!
    have hsuf_exists : ∀ E ∈ P0, ∃ E' ∈ backWalkVertexSets D k v, E' ⊆ E := fun E hE => by
      obtain ⟨len, g, _, hg0, hgl, _, hga, rfl⟩ := hP0_paths E hE
      have hlen_ge : k - 1 ≤ len := by
        by_contra hlt
        have hw : D.hasWalk len (g 0) (g (Fin.last len)) := m41_hasWalk_of_fun D len g hga
        have hv0 : D.adj v (g 0) = true := (Finset.mem_filter.mp hg0).2
        have hlv : D.adj (g (Fin.last len)) v = true := (Finset.mem_filter.mp hgl).2
        have hcyc : D.hasWalk (len + 2) v v :=
          ⟨g 0, hv0, D.hasWalk_trans hw (show D.hasWalk 1 (g (Fin.last len)) v from ⟨v, hlv, rfl⟩)⟩
        exact hfree ⟨len + 2, by omega, by omega, v, hcyc⟩
      let h : Fin (k + 1) → Fin n := fun i =>
        if hi : i.val < k then g ⟨len + 1 - k + i.val, by omega⟩ else v
      have hh_last : h (Fin.last k) = v := by simp [h, Fin.last]
      have hh_adj : ∀ i : Fin k, D.adj (h i.castSucc) (h i.succ) = true := fun i => by
        by_cases hi1 : i.val + 1 < k
        · have h1 : h i.castSucc = g ⟨len + 1 - k + i.val, by omega⟩ := by
            simp [h, Fin.castSucc, i.isLt]
          have h2 : h i.succ = g ⟨len + 1 - k + i.val + 1, by omega⟩ := by
            have : len + 1 - k + (i.val + 1) = len + 1 - k + i.val + 1 := by omega
            simp [h, Fin.succ, hi1, this]
          rw [h1, h2]
          have ha := hga ⟨len + 1 - k + i.val, by omega⟩
          have hidx : (⟨len + 1 - k + i.val, by omega⟩ : Fin len).succ = ⟨len + 1 - k + i.val + 1, by omega⟩ :=
            Fin.ext (by simp [Fin.succ])
          rwa [Fin.castSucc, hidx] at ha
        · have hik : i.val = k - 1 := by omega
          have h1 : h i.castSucc = g (Fin.last len) := by
            have hidx : (⟨len + 1 - k + i.val, by omega⟩ : Fin (len + 1)) = Fin.last len :=
              Fin.ext (by simp [Fin.last]; omega)
            simp [h, Fin.castSucc, i.isLt, hidx]
          have h2 : h i.succ = v := by simp [h, Fin.succ, hi1]
          rw [h1, h2]; exact (Finset.mem_filter.mp hgl).2
      let E' : Finset (Fin n) := Finset.univ.image fun i : Fin k => h i.castSucc
      refine ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh_last, hh_adj, rfl⟩, fun u hu => ?_⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      have hi : h i.castSucc = g ⟨len + 1 - k + i.val, by omega⟩ := by simp [h, Fin.castSucc, i.isLt]
      rw [hi]; exact Finset.mem_image_of_mem g (Finset.mem_univ _)
    choose suf hsuf_mem hsuf_sub using hsuf_exists
    let P : Finset (Finset (Fin n)) := P0.attach.image fun e => suf e.1 e.2
    have hP_inj : Function.Injective (fun e : P0 => suf e.1 e.2) := by
      intro e₁ e₂ heq
      by_contra hne
      have hd : Disjoint e₁.1 e₂.1 := hP0_disj e₁.1 e₁.2 e₂.1 e₂.2 (fun h => hne (Subtype.ext h))
      have hne_suf : (suf e₁.1 e₁.2).Nonempty := by
        obtain ⟨f, _, _, hfeq⟩ := (Finset.mem_filter.mp (hsuf_mem e₁.1 e₁.2)).2
        exact ⟨f (⟨0, by omega⟩ : Fin k).castSucc, hfeq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      obtain ⟨u, hu⟩ := hne_suf
      dsimp only at heq
      have hu2 : u ∈ suf e₂.1 e₂.2 := by rwa [← heq]
      exact Finset.disjoint_left.mp hd (hsuf_sub e₁.1 e₁.2 hu) (hsuf_sub e₂.1 e₂.2 hu2)
    refine hfinish P ?_ ?_ ?_
    · intro E hE
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hE; exact hsuf_mem e.1 e.2
    · intro E₁ h1 E₂ h2 hne
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp h2
      have hne' : e₁.1 ≠ e₂.1 := fun h => hne (by have : e₁ = e₂ := Subtype.ext h; subst this; rfl)
      exact (hP0_disj e₁.1 e₁.2 e₂.1 e₂.2 hne').mono (hsuf_sub e₁.1 e₁.2) (hsuf_sub e₂.1 e₂.2)
    · rw [Finset.card_image_of_injective _ hP_inj, Finset.card_attach]; omega

/-! ### Section 1.4 — Complete All-`k` / All-`q` Vertex-Transitive Closure (`V59` Cor 1) -/

private lemma vt_fwdHamidouneConn_eq_outDeg {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v) :
    ∀ x : Fin n, fwdHamidouneConn D x = (D.outNbrs x).card := by
  classical
  -- Exact Hamidoune submodular-atom proof (same 8-line argument as `VertexTransitiveBHallAndCommutant`,
  -- recording `m x ≥ d⁺(x)` directly rather than only `HallSucc`!).
  let IsXSet : Fin n → Finset (Fin n) → Prop := fun x S => x ∈ S ∧ Disjoint S (D.inNbrs x)
  let XSets : Fin n → Finset (Finset (Fin n)) := fun x => Finset.univ.filter fun S => IsXSet x S
  have hsingle : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ XSets x := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self x,
      Finset.disjoint_singleton_left.mpr fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩
  have hXne : ∀ x : Fin n, (XSets x).Nonempty := fun x => ⟨{x}, hsingle x⟩
  let b : Finset (Fin n) → ℕ := fun S => (outBdry D S).card
  have hb_submod : ∀ X Y : Finset (Fin n), b (X ∪ Y) + b (X ∩ Y) ≤ b X + b Y := by
    intro X Y
    have hclos : ∀ S : Finset (Fin n), b S + S.card = (S ∪ S.biUnion D.outNbrs).card := fun S => by
      have h1 : S ∪ outBdry D S = S ∪ S.biUnion D.outNbrs := by ext w; simp [outBdry]
      rw [← h1, add_comm]
      exact (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Subset.rfl)).symm
    have hU : (X ∪ Y) ∪ (X ∪ Y).biUnion D.outNbrs =
        (X ∪ X.biUnion D.outNbrs) ∪ (Y ∪ Y.biUnion D.outNbrs) := by
      ext w; simp only [Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ((hx | hy) | ⟨u, hx | hy, huw⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr (Or.inl hy)
        · exact Or.inl (Or.inr ⟨u, hx, huw⟩)
        · exact Or.inr (Or.inr ⟨u, hy, huw⟩)
      · rintro ((hx | ⟨u, hx, huw⟩) | (hy | ⟨u, hy, huw⟩))
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨u, Or.inl hx, huw⟩
        · exact Or.inl (Or.inr hy)
        · exact Or.inr ⟨u, Or.inr hy, huw⟩
    have hI : (X ∩ Y) ∪ (X ∩ Y).biUnion D.outNbrs ⊆
        (X ∪ X.biUnion D.outNbrs) ∩ (Y ∪ Y.biUnion D.outNbrs) := fun w hw => by
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hw ⊢
      rcases hw with ⟨hx, hy⟩ | ⟨u, ⟨hx, hy⟩, huw⟩
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inr ⟨u, hx, huw⟩, Or.inr ⟨u, hy, huw⟩⟩
    have hG1 := Finset.card_union_add_card_inter (X ∪ X.biUnion D.outNbrs) (Y ∪ Y.biUnion D.outNbrs)
    have hG2 := Finset.card_le_card hI
    have hGU := congrArg Finset.card hU
    have hS := Finset.card_union_add_card_inter X Y
    have h1 := hclos (X ∪ Y); have h2 := hclos (X ∩ Y); have h3 := hclos X; have h4 := hclos Y
    omega
  have hb_aut : ∀ (σ : Equiv.Perm (Fin n)), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
      ∀ S : Finset (Fin n), b (S.image σ) = b S := fun σ haut S => by
    have heq : outBdry D (S.image σ) = (outBdry D S).image σ := by
      ext w
      simp only [outBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_image,
        OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, ⟨u, hu, rfl⟩, huw⟩, hnot⟩
        refine ⟨σ.symm w, ⟨⟨u, hu, ?_⟩, fun hm => hnot ⟨σ.symm w, hm, σ.apply_symm_apply w⟩⟩,
          σ.apply_symm_apply w⟩
        have h := haut u (σ.symm w); rw [σ.apply_symm_apply] at h; exact h.symm.trans huw
      · rintro ⟨v, ⟨⟨u, hu, huv⟩, hvS⟩, rfl⟩
        exact ⟨⟨σ u, ⟨u, hu, rfl⟩, (haut u v).trans huv⟩, fun ⟨u', hu', heq⟩ => hvS (σ.injective heq ▸ hu')⟩
    dsimp [b]; rw [heq, Finset.card_image_of_injective _ σ.injective]
  let m : Fin n → ℕ := fun x => fwdHamidouneConn D x
  have hm_le : ∀ x S, IsXSet x S → m x ≤ b S := fun x S hS => fwdHamidouneConn_le D x S hS.1 hS.2
  let Mins : Fin n → Finset (Finset (Fin n)) := fun x => (XSets x).filter fun S => b S = m x
  have hMins_ne : ∀ x : Fin n, (Mins x).Nonempty := fun x => by
    have hmem : m x ∈ (XSets x).image b := Finset.min'_mem _ ((hXne x).image _)
    obtain ⟨S, hSX, hSb⟩ := Finset.mem_image.mp hmem
    exact ⟨S, Finset.mem_filter.mpr ⟨hSX, hSb⟩⟩
  have hchooseK : ∀ x : Fin n, ∃ K ∈ Mins x, ∀ S ∈ Mins x, K.card ≤ S.card := fun x =>
    Finset.exists_min_image (Mins x) Finset.card (hMins_ne x)
  choose K hK_mem hK_min using hchooseK
  have hK_xset : ∀ x : Fin n, IsXSet x (K x) := fun x =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hK_mem x)).1).2
  have hK_bdry : ∀ x : Fin n, b (K x) = m x := fun x => (Finset.mem_filter.mp (hK_mem x)).2
  have hK_sub : ∀ x S, IsXSet x S → b S = m x → K x ⊆ S := fun x S hS hSb => by
    have hIx : IsXSet x (K x ∩ S) :=
      ⟨Finset.mem_inter.mpr ⟨(hK_xset x).1, hS.1⟩, (hK_xset x).2.mono_left Finset.inter_subset_left⟩
    have hUx : IsXSet x (K x ∪ S) :=
      ⟨Finset.mem_union_left _ (hK_xset x).1, Finset.disjoint_union_left.mpr ⟨(hK_xset x).2, hS.2⟩⟩
    have hsub := hb_submod (K x) S
    have h1 := hm_le x (K x ∪ S) hUx
    have h2 := hm_le x (K x ∩ S) hIx
    have hIb : b (K x ∩ S) = m x := by rw [hK_bdry x, hSb] at hsub; omega
    have hcle := hK_min x (K x ∩ S) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIx⟩, hIb⟩)
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hcle
    rw [← heq]; exact Finset.inter_subset_right
  have hmap_xset : ∀ (σ : Equiv.Perm (Fin n)), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
      ∀ x S, IsXSet x S ↔ IsXSet (σ x) (S.image σ) := fun σ haut x S => by
    constructor
    · rintro ⟨hx, hdj⟩
      exact ⟨Finset.mem_image_of_mem σ hx, Finset.disjoint_left.mpr fun w hw1 hw2 => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw1
        have hadj := (Finset.mem_filter.mp hw2).2; rw [haut] at hadj
        exact Finset.disjoint_left.mp hdj hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)⟩
    · rintro ⟨hx, hdj⟩
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hx
      have hux : u = x := σ.injective heq; subst hux
      exact ⟨hu, Finset.disjoint_left.mpr fun v hv1 hv2 =>
        Finset.disjoint_left.mp hdj (Finset.mem_image_of_mem σ hv1)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut v u).trans (Finset.mem_filter.mp hv2).2⟩)⟩
  have hm_eq : ∀ x y : Fin n, m x = m y := fun x y => by
    have hle : ∀ a b : Fin n, m b ≤ m a := fun a b => by
      obtain ⟨σ, haut, hσ⟩ := hvt a b
      have h1 : IsXSet b ((K a).image σ) := hσ ▸ (hmap_xset σ haut a (K a)).mp (hK_xset a)
      have h2 := hm_le b ((K a).image σ) h1
      rwa [hb_aut σ haut (K a), hK_bdry a] at h2
    exact le_antisymm (hle y x) (hle x y)
  have hK_map : ∀ (σ : Equiv.Perm (Fin n)), (∀ a b, D.adj (σ a) (σ b) = D.adj a b) →
      ∀ x : Fin n, (K x).image σ = K (σ x) := fun σ haut x => by
    have h1 : IsXSet (σ x) ((K x).image σ) := (hmap_xset σ haut x (K x)).mp (hK_xset x)
    have h1b : b ((K x).image σ) = m (σ x) := by rw [hb_aut σ haut (K x), hK_bdry x, hm_eq x (σ x)]
    have hsub1 : K (σ x) ⊆ (K x).image σ := hK_sub (σ x) ((K x).image σ) h1 h1b
    have haut' : ∀ a b, D.adj (σ.symm a) (σ.symm b) = D.adj a b := fun a b => by
      have h := haut (σ.symm a) (σ.symm b); rw [σ.apply_symm_apply, σ.apply_symm_apply] at h; exact h.symm
    have h2 : IsXSet x ((K (σ x)).image σ.symm) := by
      simpa using (hmap_xset σ.symm haut' (σ x) (K (σ x))).mp (hK_xset (σ x))
    have h2b : b ((K (σ x)).image σ.symm) = m x := by
      rw [hb_aut σ.symm haut' (K (σ x)), hK_bdry (σ x), hm_eq (σ x) x]
    have hc1 := Finset.card_le_card hsub1
    have hc2 := Finset.card_le_card (hK_sub x _ h2 h2b)
    rw [Finset.card_image_of_injective _ σ.injective] at hc1
    rw [Finset.card_image_of_injective _ σ.symm.injective] at hc2
    exact (Finset.eq_of_subset_of_card_le hsub1 (by rw [Finset.card_image_of_injective _ σ.injective]; omega)).symm
  have hK_card_eq : ∀ x y : Fin n, (K x).card = (K y).card := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    rw [← hK_map σ haut x, Finset.card_image_of_injective _ σ.injective]
  -- Marked arcs `M x y := D.adj x y = true ∧ y ∈ K x` have equal in- and out-degree!
  let M : Fin n → Fin n → Prop := fun x y => D.adj x y = true ∧ y ∈ K x
  let dMp : Fin n → ℕ := fun x => (Finset.univ.filter fun y => M x y).card
  let dMm : Fin n → ℕ := fun x => (Finset.univ.filter fun y => M y x).card
  have hdMp_eq : ∀ x y : Fin n, dMp x = dMp y := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    refine Finset.card_bij (fun z _ => σ z)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut x z).trans h1, ?_⟩
        rw [← hK_map σ haut x]; exact Finset.mem_image_of_mem σ h2)
      (fun _ _ _ _ h => σ.injective h)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
        rw [← hK_map σ haut x] at h2
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h2
        exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut x z).symm.trans h1, hz⟩, rfl⟩)
  have hdMm_eq : ∀ x y : Fin n, dMm x = dMm y := fun x y => by
    obtain ⟨σ, haut, rfl⟩ := hvt x y
    refine Finset.card_bij (fun z _ => σ z)
      (fun z hz => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hz).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (haut z x).trans h1, ?_⟩
        rw [← hK_map σ haut z]; exact Finset.mem_image_of_mem σ h2)
      (fun _ _ _ _ h => σ.injective h)
      (fun w hw => by
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hw).2
        refine ⟨σ.symm w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, σ.apply_symm_apply w⟩
        · have h := haut (σ.symm w) x; rw [σ.apply_symm_apply] at h; exact h.symm.trans h1
        · have hkm := hK_map σ haut (σ.symm w); rw [σ.apply_symm_apply] at hkm
          rw [← hkm] at h2; obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp h2
          exact σ.injective hzeq ▸ hz)
  intro x
  have hn_pos : 0 < n := Fin.pos x
  have hdM_bal : dMm x = dMp x := by
    have hsum : ∑ y : Fin n, dMm y = ∑ y : Fin n, dMp y := by
      simp only [dMm, dMp, Finset.card_filter]; exact Finset.sum_comm
    have hL : ∑ y : Fin n, dMm y = n * dMm x := by
      rw [Finset.sum_congr rfl fun y _ => hdMm_eq y x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hR : ∑ y : Fin n, dMp y = n * dMp x := by
      rw [Finset.sum_congr rfl fun y _ => hdMp_eq y x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hL, hR] at hsum; exact Nat.eq_of_mul_eq_mul_left hn_pos hsum
  -- Every marked predecessor `y` of `x` (`y → x, x ∈ K y`) lies in `outBdry D (K x) \ D.outNbrs x`!
  let MarkedPred : Finset (Fin n) := Finset.univ.filter fun y => M y x
  let UnmarkedSucc : Finset (Fin n) := D.outNbrs x \ K x
  have hMP_sub : MarkedPred ⊆ outBdry D (K x) := fun y hy => by
    obtain ⟨hyx, hxKy⟩ := (Finset.mem_filter.mp hy).2
    have hy_notKx : y ∉ K x := fun hyKx =>
      Finset.disjoint_left.mp (hK_xset x).2 hyKx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩)
    refine Finset.mem_sdiff.mpr ⟨?_, hy_notKx⟩
    by_contra hy_notOut
    -- Then `K x` is disjoint from `D.inNbrs y`!
    have hKx_disj_Iy : Disjoint (K x) (D.inNbrs y) := Finset.disjoint_left.mpr fun u huKx huIy =>
      hy_notOut (Finset.mem_biUnion.mpr ⟨u, huKx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huIy).2⟩⟩)
    have hU_y : IsXSet y (K x ∪ K y) :=
      ⟨Finset.mem_union_right _ (hK_xset y).1, Finset.disjoint_union_left.mpr ⟨hKx_disj_Iy, (hK_xset y).2⟩⟩
    have hI_x : IsXSet x (K x ∩ K y) :=
      ⟨Finset.mem_inter.mpr ⟨(hK_xset x).1, hxKy⟩, (hK_xset x).2.mono_left Finset.inter_subset_left⟩
    have hsub := hb_submod (K x) (K y)
    have h1 := hm_le y (K x ∪ K y) hU_y
    have h2 := hm_le x (K x ∩ K y) hI_x
    have hIb : b (K x ∩ K y) = m x := by rw [hK_bdry x, hK_bdry y] at hsub; omega
    have hKx_sub_Ky : K x ⊆ K y := (hK_sub x (K x ∩ K y) hI_x hIb).trans Finset.inter_subset_right
    have heq : K x = K y := Finset.eq_of_subset_of_card_le hKx_sub_Ky (by rw [hK_card_eq x y])
    exact hy_notKx (heq ▸ (hK_xset y).1)
  have hUS_sub : UnmarkedSucc ⊆ outBdry D (K x) := fun z hz => by
    obtain ⟨hzO, hzK⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, (hK_xset x).1, hzO⟩, hzK⟩
  have hdisj_MU : Disjoint MarkedPred UnmarkedSucc := Finset.disjoint_left.mpr fun z hz1 hz2 => by
    have hzx : D.adj z x = true := (Finset.mem_filter.mp hz1).2.1
    have hxz : D.adj x z = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz2).1).2
    rw [D.antisymm x z hxz] at hzx; cases hzx
  have hle_b : MarkedPred.card + UnmarkedSucc.card ≤ b (K x) := by
    rw [← Finset.card_union_of_disjoint hdisj_MU]
    exact Finset.card_le_card (Finset.union_subset hMP_sub hUS_sub)
  have hout_split : dMp x + UnmarkedSucc.card = (D.outNbrs x).card := by
    have h1 : Finset.univ.filter (fun y => M x y) = D.outNbrs x ∩ K x := by
      ext y; simp [M, OrientedDigraph.outNbrs]
    have h2 := Finset.card_sdiff_add_card_inter (D.outNbrs x) (K x)
    dsimp [dMp, UnmarkedSucc]; rw [h1]; omega
  have hge : (D.outNbrs x).card ≤ m x := by
    have hMP_eq : MarkedPred.card = dMm x := rfl
    rw [hK_bdry x] at hle_b; omega
  have hle_deg : m x ≤ (D.outNbrs x).card := by
    have h1 := hm_le x {x} (Finset.mem_filter.mp (hsingle x)).2
    have h2 : outBdry D {x} = D.outNbrs x := by
      ext u; simp only [outBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_singleton,
        exists_eq_left, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.1, fun h => ⟨h, fun hux => by rw [hux, D.irrefl] at h; cases h⟩⟩
    dsimp [b] at h1; rwa [h2] at h1
  exact le_antisymm hle_deg hge

/-- **Vertex-Transitive Exact Reverse Connectivity (`V59` Cor 1, Step 1):**
    In every finite vertex-transitive `OrientedDigraph n`, `revHamidouneConn D v = (D.inNbrs v).card`
    at EVERY vertex `v : Fin n`! -/
theorem vertexTransitive_revHamidouneConn_eq_inDeg {n : ℕ} (D : OrientedDigraph n)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v)
    (v : Fin n) :
    revHamidouneConn D v = (D.inNbrs v).card := by
  have hvt_rev : ∀ x y : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, (m41Rev D).adj (σ a) (σ b) = (m41Rev D).adj a b) ∧ σ x = y := fun x y => by
    obtain ⟨σ, haut, hσ⟩ := hvt x y
    exact ⟨σ, fun a b => haut b a, hσ⟩
  exact vt_fwdHamidouneConn_eq_outDeg (m41Rev D) hvt_rev v

/-- **ALL-`k` Vertex-Transitive Exact Integral Packing & Unweighted `PB(k)` (`V59` Cor 1):**
    Every finite vertex-transitive `QFree(k)` digraph `D` (`k ≥ 1`) of degree `d` satisfies at
    **EVERY** vertex `v : Fin n`:
    1. `revHamidouneConn D v = d`;
    2. `∃ P ⊆ backWalkVertexSets D k v` of `d` **pairwise vertex-disjoint** backward `k`-paths;
    3. Every fractional transversal `w` of `ℋ_k⁻(v)` obeys `(d : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u`;
    4. Unweighted `PB(k)` holds pointwise: `k * d ≤ (D.kInBall k v).card` and `k * d ≤ (D.kOutBall k v).card`!
    Simultaneously breaks BOTH dyadic `k = 2^m` (`P33`) and `k = 2` (`P50`) for ALL `k ≥ 1`! -/
theorem vertexTransitive_qfree_allK_integral_packing_and_pbK {n d k : ℕ} (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v)
    (hdeg : ∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d)
    (v : Fin n) :
    revHamidouneConn D v = d ∧
    (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
      (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ P.card = d) ∧
    (∀ w : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k v) w →
      (d : ℝ) ≤ ∑ u ∈ D.kInBall k v, w u) ∧
    k * d ≤ (D.kInBall k v).card ∧
    k * d ≤ (D.kOutBall k v).card := by
  have hκ : revHamidouneConn D v = d := by
    rw [vertexTransitive_revHamidouneConn_eq_inDeg D hvt v, (hdeg v).2]
  obtain ⟨P, hPsub, hPdisj, hPge, hPtr, hPball⟩ := konigOre_cycleFlower_disjoint_kPaths hk D hfree v
  have hPle : P.card ≤ d := by
    let wI : Fin n → ℝ := fun u => if u ∈ D.inNbrs v then 1 else 0
    have hwI : IsFracTransversal (backWalkVertexSets D k v) wI := by
      refine ⟨fun u => by dsimp [wI]; split_ifs <;> norm_num, fun E hE => ?_⟩
      obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
      let idx : Fin k := ⟨k - 1, by omega⟩
      have hmemE : f idx.castSucc ∈ Finset.univ.image (fun i : Fin k => f i.castSucc) :=
        Finset.mem_image_of_mem _ (Finset.mem_univ idx)
      have hmemI : f idx.castSucc ∈ D.inNbrs v := by
        have ha := hfa idx
        have hl : idx.succ = Fin.last k := Fin.ext (by simp [idx, Fin.succ, Fin.last]; omega)
        rw [hl, hfv] at ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      calc (1 : ℝ) = wI (f idx.castSucc) := by simp [wI, hmemI]
        _ ≤ ∑ u ∈ Finset.univ.image (fun i : Fin k => f i.castSucc), wI u :=
            Finset.single_le_sum (fun u _ => by dsimp [wI]; split_ifs <;> norm_num) hmemE
    have hI_sub : D.inNbrs v ⊆ D.kInBall k v := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff k y v).mpr ⟨1, le_rfl, hk, ⟨v, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
    have hsum : ∑ u ∈ D.kInBall k v, wI u = (d : ℝ) := by
      dsimp [wI]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI_sub, Finset.sum_const, nsmul_eq_mul,
        mul_one, (hdeg v).2]
    have h1 := hPtr wI hwI; rw [hsum] at h1; exact_mod_cast h1
  have hPeq : P.card = d := le_antisymm hPle (hκ ▸ hPge)
  -- Out-ball via `m41Rev D`!
  have hvt_rev : ∀ x y : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, (m41Rev D).adj (σ a) (σ b) = (m41Rev D).adj a b) ∧ σ x = y := fun x y => by
    obtain ⟨σ, haut, hσ⟩ := hvt x y; exact ⟨σ, fun a b => haut b a, hσ⟩
  obtain ⟨P', _, _, hP'ge, _, hP'ball⟩ :=
    konigOre_cycleFlower_disjoint_kPaths hk (m41Rev D) (m41Rev_not_hasDirectedCycleLe D hfree) v
  have hκ_rev : revHamidouneConn (m41Rev D) v = d := by
    rw [vertexTransitive_revHamidouneConn_eq_inDeg (m41Rev D) hvt_rev v, m41Rev_inNbrs, (hdeg v).1]
  have hout_ball : k * d ≤ (D.kOutBall k v).card := by
    rw [← m41Rev_kInBall D v]
    exact (Nat.mul_le_mul_left k (hκ_rev ▸ hP'ge)).trans hP'ball
  exact ⟨hκ, ⟨P, hPsub, hPdisj, hPeq⟩, fun w hw => hκ ▸ bellmanFord_layerCake_kappa_le_tauStar hk D hfree v w hw,
    hPeq ▸ hPball, hout_ball⟩

/-- **ALL-`q` Vertex-Transitive Caccetta–Häggkvist Theorem (`V59` Cor 1):**
    Every finite nonempty vertex-transitive `QFree(q)` digraph (`q ≥ 2`) of degree `d` satisfies
    `q * d + 1 ≤ n`! (Covers ALL Abelian AND non-Abelian Cayley and all non-Cayley VT digraphs!) -/
theorem vertexTransitive_qfree_allQ_CH {n d q : ℕ} (hn : 0 < n) (hq : 2 ≤ q)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe q)
    (hvt : ∀ u v : Fin n, ∃ σ : Equiv.Perm (Fin n),
      (∀ a b : Fin n, D.adj (σ a) (σ b) = D.adj a b) ∧ σ u = v)
    (hdeg : ∀ v : Fin n, (D.outNbrs v).card = d ∧ (D.inNbrs v).card = d) :
    q * d + 1 ≤ n := by
  let v : Fin n := ⟨0, hn⟩
  have hfree_q1 : ¬D.hasDirectedCycleLe (q - 1) := fun ⟨t, ht1, htq, u, hw⟩ =>
    hfree ⟨t, ht1, by omega, u, hw⟩
  have hball := (vertexTransitive_qfree_allK_integral_packing_and_pbK (by omega : 1 ≤ q - 1)
    D hfree_q1 hvt hdeg v).2.2.2.1
  have hdisj : Disjoint (insert v (D.outNbrs v)) (D.kInBall (q - 1) v) :=
    Finset.disjoint_left.mpr fun u hu1 hu2 => by
      obtain ⟨t, ht1, htq, hwu⟩ := (D.cumBall_eq_true_iff (q - 1) u v).mp (Finset.mem_filter.mp hu2).2
      rcases Finset.mem_insert.mp hu1 with rfl | huO
      · exact hfree ⟨t, ht1, by omega, v, hwu⟩
      · exact hfree ⟨t + 1, by omega, by omega, v, ⟨u, (Finset.mem_filter.mp huO).2, hwu⟩⟩
  have hv_notO : v ∉ D.outNbrs v := fun hm => by
    have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this
  have htot := Finset.card_le_univ (insert v (D.outNbrs v) ∪ D.kInBall (q - 1) v)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hv_notO,
    (hdeg v).1, Fintype.card_fin] at htot
  have hmul : (q - 1) * d + d = q * d := by
    calc (q - 1) * d + d = ((q - 1) + 1) * d := by ring
      _ = q * d := by rw [Nat.sub_add_cancel (by omega)]
  omega

/-! ==========================================================================
    Part 2 — Strict Submodularity, Universal `δ⁺ ≥ 2` Two-Cycle Flower,
             Unrestricted `δ⁻ ≤ 4` `HallPred`, & All-`n` `5`-Regular `HallPred`
    ========================================================================== -/

/-! ### Section 2.1 — Strict Submodularity & Universal `δ⁺ ≥ 2` Two-Cycle Flower (`V59` Thm 2A–2B) -/

/-- **Strict Submodularity of Minimal `x`-Sets (`V59` Thm 2A):**
    On any finite nonempty `OrientedDigraph n`, let `K : Fin n → Finset (Fin n)` pick the unique
    inclusion-minimal `x`-set minimizing `|(outBdry D S)|` (`b(K x) = fwdHamidouneConn D x`), and
    choose `x*` minimizing `(K x).card`. Then for EVERY `y ∈ D.outNbrs x* ∩ K x*`:
    1. `x* ∈ outBdry D (K y)`;
    2. `(outBdry D (K y ∪ K x*)).card + 2 ≤ (outBdry D (K x*)).card`! -/
theorem strict_submodularity_minimal_xset {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n) :
    ∃ (K : Fin n → Finset (Fin n)) (xStar : Fin n),
      (∀ x, x ∈ K x ∧ Disjoint (K x) (D.inNbrs x) ∧ (outBdry D (K x)).card = fwdHamidouneConn D x) ∧
      (∀ x, (K xStar).card ≤ (K x).card) ∧
      ∀ y ∈ D.outNbrs xStar, y ∈ K xStar →
        xStar ∈ outBdry D (K y) ∧
        (outBdry D (K y ∪ K xStar)).card + 2 ≤ (outBdry D (K xStar)).card := by
  classical
  let IsXSet : Fin n → Finset (Fin n) → Prop := fun x S => x ∈ S ∧ Disjoint S (D.inNbrs x)
  let XSets : Fin n → Finset (Finset (Fin n)) := fun x => Finset.univ.filter fun S => IsXSet x S
  have hsingle : ∀ x : Fin n, ({x} : Finset (Fin n)) ∈ XSets x := fun x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self x,
      Finset.disjoint_singleton_left.mpr fun hm => by
        have := (Finset.mem_filter.mp hm).2; rw [D.irrefl] at this; cases this⟩
  let b : Finset (Fin n) → ℕ := fun S => (outBdry D S).card
  let Γ : Finset (Fin n) → Finset (Fin n) := fun S => S ∪ S.biUnion D.outNbrs
  have hclos : ∀ S : Finset (Fin n), b S + S.card = (Γ S).card := fun S => by
    have h1 : S ∪ outBdry D S = Γ S := by ext w; simp [outBdry, Γ]
    rw [← h1, add_comm]
    exact (Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Subset.rfl)).symm
  have hsubmod_exact : ∀ X Y : Finset (Fin n),
      b (X ∪ Y) + b (X ∩ Y) + ((Γ X ∩ Γ Y) \ Γ (X ∩ Y)).card = b X + b Y := fun X Y => by
    have hU : Γ (X ∪ Y) = Γ X ∪ Γ Y := by
      ext w; simp only [Γ, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ((hx | hy) | ⟨u, hx | hy, huw⟩)
        · exact Or.inl (Or.inl hx)
        · exact Or.inr (Or.inl hy)
        · exact Or.inl (Or.inr ⟨u, hx, huw⟩)
        · exact Or.inr (Or.inr ⟨u, hy, huw⟩)
      · rintro ((hx | ⟨u, hx, huw⟩) | (hy | ⟨u, hy, huw⟩))
        · exact Or.inl (Or.inl hx)
        · exact Or.inr ⟨u, Or.inl hx, huw⟩
        · exact Or.inl (Or.inr hy)
        · exact Or.inr ⟨u, Or.inr hy, huw⟩
    have hI : Γ (X ∩ Y) ⊆ Γ X ∩ Γ Y := fun w hw => by
      simp only [Γ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_inter] at hw ⊢
      rcases hw with ⟨hx, hy⟩ | ⟨u, ⟨hx, hy⟩, huw⟩
      · exact ⟨Or.inl hx, Or.inl hy⟩
      · exact ⟨Or.inr ⟨u, hx, huw⟩, Or.inr ⟨u, hy, huw⟩⟩
    have hG1 := Finset.card_union_add_card_inter (Γ X) (Γ Y)
    have hΔ := Finset.card_sdiff_add_card_eq_card hI
    have hGU := congrArg Finset.card hU
    have hS := Finset.card_union_add_card_inter X Y
    have h1 := hclos (X ∪ Y); have h2 := hclos (X ∩ Y); have h3 := hclos X; have h4 := hclos Y
    omega
  let Mins : Fin n → Finset (Finset (Fin n)) := fun x =>
    (XSets x).filter fun S => b S = fwdHamidouneConn D x
  have hMins_ne : ∀ x : Fin n, (Mins x).Nonempty := fun x => by
    have hne : (XSets x).Nonempty := ⟨{x}, hsingle x⟩
    have hmem : fwdHamidouneConn D x ∈ (XSets x).image b := Finset.min'_mem _ (hne.image _)
    obtain ⟨S, hSX, hSb⟩ := Finset.mem_image.mp hmem
    exact ⟨S, Finset.mem_filter.mpr ⟨hSX, hSb⟩⟩
  have hchooseK : ∀ x : Fin n, ∃ K ∈ Mins x, ∀ S ∈ Mins x, K.card ≤ S.card := fun x =>
    Finset.exists_min_image (Mins x) Finset.card (hMins_ne x)
  choose K hK_mem hK_min using hchooseK
  have hK_xset : ∀ x : Fin n, IsXSet x (K x) := fun x =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (hK_mem x)).1).2
  have hK_bdry : ∀ x : Fin n, b (K x) = fwdHamidouneConn D x := fun x => (Finset.mem_filter.mp (hK_mem x)).2
  have hK_strict : ∀ x S, IsXSet x S → S ⊂ K x → b (K x) + 1 ≤ b S := fun x S hS hss => by
    have hle : b (K x) ≤ b S := hK_bdry x ▸ fwdHamidouneConn_le D x S hS.1 hS.2
    by_contra hlt
    have heq : b S = fwdHamidouneConn D x := by rw [← hK_bdry x]; omega
    have hcard := hK_min x S (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS⟩, heq⟩)
    have hltc := Finset.card_lt_card hss; omega
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨xStar, _, hxStar_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun x => (K x).card) huniv_ne
  refine ⟨K, xStar, fun x => ⟨(hK_xset x).1, (hK_xset x).2, hK_bdry x⟩, fun x => hxStar_min x (Finset.mem_univ x), ?_⟩
  intro y hyO hyKx
  have hxy : D.adj xStar y = true := (Finset.mem_filter.mp hyO).2
  have hx_notKy : xStar ∉ K y := fun hm =>
    Finset.disjoint_left.mp (hK_xset y).2 hm (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
  -- Part 1: `xStar ∈ outBdry D (K y)`!
  have hx_in_bdry : xStar ∈ outBdry D (K y) := by
    refine Finset.mem_sdiff.mpr ⟨?_, hx_notKy⟩
    by_contra hx_notOut
    have hKy_disj_Ix : Disjoint (K y) (D.inNbrs xStar) := Finset.disjoint_left.mpr fun u huKy huIx =>
      hx_notOut (Finset.mem_biUnion.mpr ⟨u, huKy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp huIx).2⟩⟩)
    have hU_x : IsXSet xStar (K y ∪ K xStar) :=
      ⟨Finset.mem_union_right _ (hK_xset xStar).1, Finset.disjoint_union_left.mpr ⟨hKy_disj_Ix, (hK_xset xStar).2⟩⟩
    have hI_y : IsXSet y (K y ∩ K xStar) :=
      ⟨Finset.mem_inter.mpr ⟨(hK_xset y).1, hyKx⟩, (hK_xset y).2.mono_left Finset.inter_subset_left⟩
    have hsub := hsubmod_exact (K y) (K xStar)
    have h1 := hK_bdry xStar ▸ fwdHamidouneConn_le D xStar (K y ∪ K xStar) hU_x.1 hU_x.2
    have h2 := hK_bdry y ▸ fwdHamidouneConn_le D y (K y ∩ K xStar) hI_y.1 hI_y.2
    have hIb : b (K y ∩ K xStar) = fwdHamidouneConn D y := by rw [← hK_bdry y]; dsimp [b] at *; omega
    have hcle := hK_min y (K y ∩ K xStar) (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hI_y⟩, hIb⟩)
    have hss : K y ∩ K xStar ⊂ K xStar :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
        hx_notKy ((Finset.mem_inter.mp (heq ▸ (hK_xset xStar).1)).1)⟩
    have hlt := Finset.card_lt_card hss
    have hmin := hxStar_min y (Finset.mem_univ y)
    omega
  -- Part 2: `xStar ∈ (Γ (K y) ∩ Γ (K xStar)) \ Γ (K y ∩ K xStar)` gives `Δ ≥ 1`, and `K y ∩ K xStar ⊂ K y` gives `b(I) ≥ b(K y) + 1`!
  have hΔ_ge1 : 1 ≤ ((Γ (K y) ∩ Γ (K xStar)) \ Γ (K y ∩ K xStar)).card := by
    refine Finset.card_pos.mpr ⟨xStar, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mp hx_in_bdry).1
    · exact Finset.mem_union_left _ (hK_xset xStar).1
    · intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact hx_notKy (Finset.mem_inter.mp h1).1
      · obtain ⟨u, huI, hux⟩ := Finset.mem_biUnion.mp h2
        exact Finset.disjoint_left.mp (hK_xset xStar).2 (Finset.mem_inter.mp huI).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hux).2⟩)
  have hI_y : IsXSet y (K y ∩ K xStar) :=
    ⟨Finset.mem_inter.mpr ⟨(hK_xset y).1, hyKx⟩, (hK_xset y).2.mono_left Finset.inter_subset_left⟩
  have hss_y : K y ∩ K xStar ⊂ K y := by
    have hss_x : K y ∩ K xStar ⊂ K xStar :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, fun heq =>
        hx_notKy ((Finset.mem_inter.mp (heq ▸ (hK_xset xStar).1)).1)⟩
    have hlt := Finset.card_lt_card hss_x
    have hmin := hxStar_min y (Finset.mem_univ y)
    exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left, fun heq => by rw [heq] at hlt; omega⟩
  have hstrict := hK_strict y (K y ∩ K xStar) hI_y hss_y
  have hsub := hsubmod_exact (K y) (K xStar)
  dsimp [b] at hstrict hsub
  exact ⟨hx_in_bdry, by omega⟩

/-- **Universal `δ⁺ ≥ 2` Two-Cycle Flower Theorem (`V59` Thm 2B — Zero Regularity!):**
    Every finite nonempty `OrientedDigraph n` with `∀ v, 2 ≤ (D.outNbrs v).card` contains a vertex
    `v : Fin n` with `2 ≤ fwdHamidouneConn D v`! -/
theorem minOutDeg_ge2_exists_kappa_ge2 {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hdeg : ∀ v : Fin n, 2 ≤ (D.outNbrs v).card) :
    ∃ v : Fin n, 2 ≤ fwdHamidouneConn D v := by
  classical
  -- Take a sink strongly connected component `C` (minimal nonempty closed-under-outNbrs subset of `Fin n`)!
  let Closed := (Finset.univ : Finset (Finset (Fin n))).filter fun C =>
    C.Nonempty ∧ ∀ u ∈ C, D.outNbrs u ⊆ C
  have hCne : Closed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image Closed Finset.card hCne
  obtain ⟨hC_nonempty, hC_closed⟩ := (Finset.mem_filter.mp hCmem).2
  -- `C` is strongly connected (any vertex `u ∈ C` reaches all of `C`, since `Reach(u)` is nonempty & closed!):
  have hC_sc : ∀ u v : Fin n, u ∈ C → v ∈ C → ∃ t : ℕ, D.hasWalk t u v := fun u v hu hv => by
    let R : Finset (Fin n) := C.filter fun w => ∃ t : ℕ, D.hasWalk t u w
    have hR_ne : R.Nonempty := ⟨u, Finset.mem_filter.mpr ⟨hu, 0, rfl⟩⟩
    have hR_closed : ∀ a ∈ R, D.outNbrs a ⊆ R := fun a ha b hb => by
      obtain ⟨haC, t, hwt⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_filter.mpr ⟨hC_closed a haC hb, t + 1,
        D.hasWalk_trans hwt (show D.hasWalk 1 a b from ⟨b, (Finset.mem_filter.mp hb).2, rfl⟩)⟩
    have hR_le := hCmin R (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR_ne, hR_closed⟩)
    have hR_eq : R = C := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ C) hR_le
    rw [← hR_eq] at hv; exact (Finset.mem_filter.mp hv).2
  let eC : Fin C.card ≃ C := C.equivFin.symm
  let H : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).1)
  have hH_deg : ∀ i : Fin C.card, 2 ≤ (H.outNbrs i).card := fun i => by
    have hbij : (H.outNbrs i).card = (D.outNbrs (eC i).1).card := by
      refine Finset.card_bij (fun j _ => (eC j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun w hw => ⟨eC.symm ⟨w, hC_closed (eC i).1 (eC i).2 hw⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change D.adj (eC i).1 (eC (eC.symm ⟨w, _⟩)).1 = true
            rw [eC.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
          by rw [eC.apply_symm_apply]⟩)
    rw [hbij]; exact hdeg (eC i).1
  -- In `H`, every `x`-set `S` has `1 ≤ (outBdry H S).card` (since `H` is SC and `|H| ≥ 2` as `δ⁺ ≥ 2`!).
  have hH_ge1 : ∀ x : Fin C.card, 1 ≤ fwdHamidouneConn H x := fun x => by
    have hne : (H.inNbrs x).Nonempty := by
      -- Since `C` has `|C| ≥ 2` (as `δ⁺ ≥ 2`), pick `y ≠ x`, reach `x` from `y`!
      obtain ⟨z, hz⟩ : (H.outNbrs x).Nonempty := Finset.card_pos.mp (by have := hH_deg x; omega)
      have hzx : z ≠ x := fun h => by
        have := (Finset.mem_filter.mp hz).2; rw [h, H.irrefl] at this; cases this
      obtain ⟨t, hwt⟩ := hC_sc (eC z).1 (eC x).1 (eC z).2 (eC x).2
      have ht1 : 1 ≤ t := by
        cases t with
        | zero => change (eC z).1 = (eC x).1 at hwt; exact absurd (eC.injective (Subtype.ext hwt)) hzx
        | succ _ => omega
      -- Peel last arc of `hwt`:
      have hlast : ∀ (s : ℕ) (a b : Fin n), a ∈ C → D.hasWalk (s + 1) a b →
          ∃ u ∈ C, D.adj u b = true := by
        intro s; induction s with
        | zero => intro a b ha ⟨w, haw, hwb⟩; change w = b at hwb; subst hwb; exact ⟨a, ha, haw⟩
        | succ s ihs =>
            intro a b ha ⟨w, haw, hwb⟩
            exact ihs w b (hC_closed a ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw⟩)) hwb
      obtain ⟨u, huC, hux⟩ := hlast (t - 1) (eC z).1 (eC x).1 (eC z).2 (by rwa [Nat.sub_add_cancel ht1])
      exact ⟨eC.symm ⟨u, huC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj (eC (eC.symm ⟨u, huC⟩)).1 (eC x).1 = true
        rw [eC.apply_symm_apply]; exact hux⟩⟩
    -- Any `x`-set `S` is nonempty (`x ∈ S`) and avoids `H.inNbrs x`, hence `S ≠ Finset.univ`; by SC `outBdry H S ≠ ∅`!
    obtain ⟨w, hwI⟩ := hne
    have hbdry_pos : ∀ S : Finset (Fin C.card), x ∈ S → Disjoint S (H.inNbrs x) → 1 ≤ (outBdry H S).card := by
      intro S hxS hdisj
      have hw_notS : w ∉ S := fun hm => Finset.disjoint_left.mp hdisj hm hwI
      obtain ⟨t, hwt⟩ := hC_sc (eC x).1 (eC w).1 (eC x).2 (eC w).2
      have hcross : ∀ (s : ℕ) (a b : Fin C.card), a ∈ S → b ∉ S → D.hasWalk s (eC a).1 (eC b).1 →
          ∃ p ∈ S, ∃ q ∉ S, H.adj p q = true := by
        intro s; induction s with
        | zero =>
            intro a b ha hb h; change (eC a).1 = (eC b).1 at h
            exact absurd (eC.injective (Subtype.ext h) ▸ ha) hb
        | succ s ihs =>
            intro a b ha hb ⟨z, haz, hzb⟩
            have hzC : z ∈ C := hC_closed (eC a).1 (eC a).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haz⟩)
            let z' : Fin C.card := eC.symm ⟨z, hzC⟩
            have hz'_eq : (eC z').1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hzC⟩)
            by_cases hzS : z' ∈ S
            · exact ihs z' b hzS hb (by rwa [hz'_eq])
            · exact ⟨a, ha, z', hzS, by change D.adj (eC a).1 (eC z').1 = true; rwa [hz'_eq]⟩
      obtain ⟨p, hpS, q, hqS, hpq⟩ := hcross t x w hxS hw_notS hwt
      exact Finset.card_pos.mpr ⟨q, Finset.mem_sdiff.mpr
        ⟨Finset.mem_biUnion.mpr ⟨p, hpS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩⟩, hqS⟩⟩
    unfold fwdHamidouneConn
    rw [Finset.le_min'_iff]
    intro m hm
    obtain ⟨S, hSX, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hxS, hdj⟩ := (Finset.mem_filter.mp hSX).2
    exact hbdry_pos S hxS hdj
  -- Now apply `strict_submodularity_minimal_xset` to `H`!
  obtain ⟨K, xStar, hKinfo, _, hstrict⟩ := strict_submodularity_minimal_xset hC_nonempty.card_pos H
  have hge2_H : ∃ i : Fin C.card, 2 ≤ fwdHamidouneConn H i := by
    by_contra hall; push Not at hall
    have hx1 : (outBdry H (K xStar)).card = 1 := by
      have h1 := hH_ge1 xStar; have h2 := hall xStar; have h3 := (hKinfo xStar).2.2; omega
    -- Since `|H.outNbrs xStar| ≥ 2 > 1 = |outBdry H (K xStar)|`, some `y ∈ H.outNbrs xStar` lies in `K xStar`!
    have hex_y : ∃ y ∈ H.outNbrs xStar, y ∈ K xStar := by
      by_contra hnone; push Not at hnone
      have hsub : H.outNbrs xStar ⊆ outBdry H (K xStar) := fun y hy =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨xStar, (hKinfo xStar).1, hy⟩, hnone y hy⟩
      have hc := Finset.card_le_card hsub; have hd := hH_deg xStar; omega
    obtain ⟨y, hyO, hyK⟩ := hex_y
    have hdrop := (hstrict y hyO hyK).2
    omega
  obtain ⟨i, hi2⟩ := hge2_H
  refine ⟨(eC i).1, hi2.trans ?_⟩
  -- Compare `fwdHamidouneConn H i ≤ fwdHamidouneConn D (eC i).1` (intersect any `D`-admissible set with `C`)!
  unfold fwdHamidouneConn
  rw [Finset.le_min'_iff]
  intro m hm
  obtain ⟨R, hRX, rfl⟩ := Finset.mem_image.mp hm
  obtain ⟨hiR, hRdisj⟩ := (Finset.mem_filter.mp hRX).2
  let R' : Finset (Fin C.card) := Finset.univ.filter fun j => (eC j).1 ∈ R
  have hiR' : i ∈ R' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiR⟩
  have hR'disj : Disjoint R' (H.inNbrs i) := Finset.disjoint_left.mpr fun j hj1 hj2 =>
    Finset.disjoint_left.mp hRdisj (Finset.mem_filter.mp hj1).2
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj2).2⟩)
  have hleH : fwdHamidouneConn H i ≤ (outBdry H R').card := fwdHamidouneConn_le H i R' hiR' hR'disj
  have hcard_le : (outBdry H R').card ≤ (outBdry D R).card := by
    refine Finset.card_le_card_of_injOn (fun j => (eC j).1) (fun j hj => ?_)
      (fun _ _ _ _ h => eC.injective (Subtype.ext h))
    obtain ⟨hjOut, hjNot⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨p, hpR', hpj⟩ := Finset.mem_biUnion.mp hjOut
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eC p).1, (Finset.mem_filter.mp hpR').2,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpj).2⟩⟩,
      fun hmem => hjNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)⟩
  exact hleH.trans hcard_le

/-- **All-`k` `2`-Regular Exact Integral Packing (`V59` Thm 2B, strictly upgrading `P43`):**
    Every finite nonempty doubly `2`-regular `QFree(k)` digraph (`k ≥ 1`) has a vertex `v` with
    `revHamidouneConn D v = 2`, `2` pairwise vertex-disjoint backward `k`-paths in `ℋ_k⁻(v)`,
    and `2 * k ≤ (D.kInBall k v).card`! -/
theorem twoRegular_qfree_allK_integral_packing {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hreg : D.DoublyRegular 2) :
    ∃ v : Fin n, revHamidouneConn D v = 2 ∧
      (∃ P : Finset (Finset (Fin n)), P ⊆ backWalkVertexSets D k v ∧
        (∀ E₁ ∈ P, ∀ E₂ ∈ P, E₁ ≠ E₂ → Disjoint E₁ E₂) ∧ P.card = 2) ∧
      2 * k ≤ (D.kInBall k v).card := by
  obtain ⟨v, hv2⟩ := minOutDeg_ge2_exists_kappa_ge2 hn (m41Rev D) (fun u => by rw [m41Rev_outNbrs]; exact le_of_eq (hreg.2 u).symm)
  have hκ2 : revHamidouneConn D v = 2 :=
    le_antisymm (by have := revHamidouneConn_le_inDeg D v; change revHamidouneConn D v ≤ D.inDeg v at this; rw [hreg.2 v] at this; exact this) hv2
  obtain ⟨P, hPsub, hPdisj, hPge, hPtr, hPball⟩ := konigOre_cycleFlower_disjoint_kPaths hk D hfree v
  have hPle : P.card ≤ 2 := by
    let wI : Fin n → ℝ := fun u => if u ∈ D.inNbrs v then 1 else 0
    have hwI : IsFracTransversal (backWalkVertexSets D k v) wI := by
      refine ⟨fun u => by dsimp [wI]; split_ifs <;> norm_num, fun E hE => ?_⟩
      obtain ⟨f, hfv, hfa, rfl⟩ := (Finset.mem_filter.mp hE).2
      let idx : Fin k := ⟨k - 1, by omega⟩
      have hmemI : f idx.castSucc ∈ D.inNbrs v := by
        have ha := hfa idx
        have hl : idx.succ = Fin.last k := Fin.ext (by simp [idx, Fin.succ, Fin.last]; omega)
        rw [hl, hfv] at ha; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      calc (1 : ℝ) = wI (f idx.castSucc) := by simp [wI, hmemI]
        _ ≤ ∑ u ∈ Finset.univ.image (fun i : Fin k => f i.castSucc), wI u :=
            Finset.single_le_sum (fun u _ => by dsimp [wI]; split_ifs <;> norm_num)
              (Finset.mem_image_of_mem _ (Finset.mem_univ idx))
    have hI_sub : D.inNbrs v ⊆ D.kInBall k v := fun y hy =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff k y v).mpr ⟨1, le_rfl, hk, ⟨v, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
    have hsum : ∑ u ∈ D.kInBall k v, wI u = (2 : ℝ) := by
      dsimp [wI]
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI_sub, Finset.sum_const, nsmul_eq_mul,
        mul_one, m41_inCard_reg hreg v]; norm_num
    have h1 := hPtr wI hwI; rw [hsum] at h1; exact_mod_cast h1
  have hPeq : P.card = 2 := le_antisymm hPle (hκ2 ▸ hPge)
  exact ⟨v, hκ2, ⟨P, hPsub, hPdisj, hPeq⟩, by rw [hPeq, mul_comm] at hPball; exact hPball⟩

/-! ### Section 2.2 — Unrestricted `δ⁻ ≤ 4` `HallPred` & All-`n` `5`-Regular `HallPred` (`V59` Thms 3–4) -/

private lemma oriented_arc_count_le_choose2 {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n)) :
    2 * (∑ x ∈ S, (S.filter fun y => D.adj y x = true).card) ≤ S.card * (S.card - 1) := by
  have h1 : ∑ x ∈ S, (S.filter fun y => D.adj y x = true).card +
      ∑ x ∈ S, (S.filter fun y => D.adj x y = true).card =
      ∑ x ∈ S, ((S.filter fun y => D.adj y x = true).card + (S.filter fun y => D.adj x y = true).card) :=
    (Finset.sum_add_distrib).symm
  have hswap : ∑ x ∈ S, (S.filter fun y => D.adj x y = true).card =
      ∑ x ∈ S, (S.filter fun y => D.adj y x = true).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hpt : ∀ x ∈ S, (S.filter fun y => D.adj y x = true).card +
      (S.filter fun y => D.adj x y = true).card ≤ S.card - 1 := fun x hx => by
    have hdisj : Disjoint (S.filter fun y => D.adj y x = true) (S.filter fun y => D.adj x y = true) :=
      Finset.disjoint_left.mpr fun y h1 h2 => by
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        rw [D.antisymm y x a1] at a2; cases a2
    have hsub : (S.filter fun y => D.adj y x = true) ∪ (S.filter fun y => D.adj x y = true) ⊆ S.erase x := by
      intro y hy; rcases Finset.mem_union.mp hy with h | h
      · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this),
          (Finset.mem_filter.mp h).1⟩
      · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this),
          (Finset.mem_filter.mp h).1⟩
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hx])
  have hsum := Finset.sum_le_sum hpt
  rw [Finset.sum_const, smul_eq_mul] at hsum
  omega

/-- **4-Vertex `δ⁻ ≥ 1` Arc Lemma (`V59` Thm 3A):**
    Every `4`-vertex `OrientedDigraph` with `δ⁻ ≥ 1` contains an arc `c → a` with
    `d⁻(a) = d⁻(c) = 1`. -/
theorem fourVertex_minInDeg_ge1_arc {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hS4 : S.card = 4) (hmin : ∀ x ∈ S, 1 ≤ (S.filter fun y => D.adj y x = true).card) :
    ∃ c ∈ S, ∃ a ∈ S, D.adj c a = true ∧
      (S.filter fun y => D.adj y a = true).card = 1 ∧
      (S.filter fun y => D.adj y c = true).card = 1 := by
  let dIn : Fin n → ℕ := fun x => (S.filter fun y => D.adj y x = true).card
  let dOut : Fin n → ℕ := fun x => (S.filter fun y => D.adj x y = true).card
  let S1 := S.filter fun x => dIn x = 1
  let S2 := S.filter fun x => 2 ≤ dIn x
  have hsum_le : ∑ x ∈ S, dIn x ≤ 6 := by
    have h := oriented_arc_count_le_choose2 D S; rw [hS4] at h; dsimp [dIn]; omega
  have hpart : S1.card + S2.card = 4 := by
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hu : S1 ∪ S2 = S := by
      ext x; simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx; have := hmin x hx; by_cases h1 : dIn x = 1 <;> [exact Or.inl ⟨hx, h1⟩; exact Or.inr ⟨hx, by dsimp [dIn] at h1 ⊢; omega⟩]
    rw [← Finset.card_union_of_disjoint hdisj, hu, hS4]
  have hsum_ge : 4 + S2.card ≤ ∑ x ∈ S, dIn x := by
    have h1 : ∑ x ∈ S, (if dIn x = 1 then 1 else 2) ≤ ∑ x ∈ S, dIn x :=
      Finset.sum_le_sum fun x hx => by
        split_ifs with h
        · omega
        · have := hmin x hx; dsimp [dIn] at h ⊢; omega
    have h2 : ∑ x ∈ S, (if dIn x = 1 then 1 else 2) = S1.card + 2 * S2.card := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun x => dIn x = 1)]
      have hL : ∑ x ∈ S1, (if dIn x = 1 then 1 else 2) = S1.card := by
        calc ∑ x ∈ S1, (if dIn x = 1 then 1 else 2) = ∑ _x ∈ S1, 1 :=
              Finset.sum_congr rfl fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp [h]
          _ = S1.card := by simp
      have hS2_eq : S2 = S.filter (fun x => ¬(dIn x = 1)) := by
        ext x; simp only [S2, Finset.mem_filter]
        exact ⟨fun ⟨hx, h2⟩ => ⟨hx, by omega⟩, fun ⟨hx, hne⟩ => ⟨hx, by have := hmin x hx; dsimp [dIn] at hne ⊢; omega⟩⟩
      have hR : ∑ x ∈ S.filter (fun x => ¬(dIn x = 1)), (if dIn x = 1 then 1 else 2) = 2 * S2.card := by
        calc ∑ x ∈ S.filter (fun x => ¬(dIn x = 1)), (if dIn x = 1 then 1 else 2) =
              ∑ _x ∈ S.filter (fun x => ¬(dIn x = 1)), 2 :=
              Finset.sum_congr rfl fun x hx => by have h := (Finset.mem_filter.mp hx).2; simp [h]
          _ = 2 * S2.card := by rw [Finset.sum_const, smul_eq_mul, ← hS2_eq, mul_comm]
      exact congrArg₂ (· + ·) hL hR
    omega
  have hS2_le2 : S2.card ≤ 2 := by omega
  by_cases h0 : S2.card = 0
  · -- Every vertex in `S` has `dIn = 1`.
    have hS1_eq : S1 = S := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
    obtain ⟨a, haS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := hmin a haS; omega : 0 < (S.filter fun y => D.adj y a = true).card)
    obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
    exact ⟨c, hcS, a, haS, hca, (by rw [← hS1_eq] at haS; exact (Finset.mem_filter.mp haS).2), (by rw [← hS1_eq] at hcS; exact (Finset.mem_filter.mp hcS).2)⟩
  · by_cases h1 : S2.card = 1
    · -- Unique `b ∈ S2` has `dIn b ≥ 2`, so `dOut b ≤ 1`; `|S1| = 3`, so some `a ∈ S1` is not out-adjacent from `b`!
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp h1
      have hbS2 : b ∈ S2 := hb_eq ▸ Finset.mem_singleton_self b
      have hbS : b ∈ S := (Finset.mem_filter.mp hbS2).1
      have hbdIn : 2 ≤ dIn b := (Finset.mem_filter.mp hbS2).2
      have hbdOut : dOut b ≤ 1 := by
        have hdisj : Disjoint (S.filter fun y => D.adj y b = true) (S.filter fun y => D.adj b y = true) :=
          Finset.disjoint_left.mpr fun y h1 h2 => by
            have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
            rw [D.antisymm y b a1] at a2; cases a2
        have hsub : (S.filter fun y => D.adj y b = true) ∪ (S.filter fun y => D.adj b y = true) ⊆ S.erase b := by
          intro y hy; rcases Finset.mem_union.mp hy with h | h
          · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩
          · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hbS, hS4] at hc
        dsimp [dIn, dOut] at hbdIn ⊢; omega
      have hex_a : ∃ a ∈ S1, D.adj b a = false := by
        by_contra hall; push Not at hall
        have hsub : S1 ⊆ S.filter fun y => D.adj b y = true := fun y hy =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, by cases h : D.adj b y <;> [exact absurd h (hall y hy); rfl]⟩
        have hc := Finset.card_le_card hsub; dsimp [dOut] at hbdOut; omega
      obtain ⟨a, haS1, hba⟩ := hex_a
      have haS : a ∈ S := (Finset.mem_filter.mp haS1).1
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := hmin a haS; omega : 0 < (S.filter fun y => D.adj y a = true).card)
      obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
      have hcb : c ≠ b := fun heq => by rw [heq, hba] at hca; cases hca
      have hcS1 : c ∈ S1 := by
        by_contra hnot
        have hcS2 : c ∈ S2 := Finset.mem_filter.mpr ⟨hcS, by
          have := hmin c hcS
          have hne1 : dIn c ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hcS, h⟩)
          dsimp [dIn] at hne1 ⊢; omega⟩
        rw [hb_eq, Finset.mem_singleton] at hcS2; exact hcb hcS2
      exact ⟨c, hcS, a, haS, hca, (Finset.mem_filter.mp haS1).2, (Finset.mem_filter.mp hcS1).2⟩
    · -- `S2.card = 2`, so `S1.card = 2` and `∑ dIn = 6` (tournament on `S`!), hence an arc exists between the two vertices of `S1`!
      have hS2_2 : S2.card = 2 := by omega
      have hS1_2 : S1.card = 2 := by omega
      have hsum_6 : ∑ x ∈ S, dIn x = 6 := by omega
      obtain ⟨u, v, huv, hS1_eq⟩ := Finset.card_eq_two.mp hS1_2
      have huS1 : u ∈ S1 := hS1_eq ▸ Finset.mem_insert_self u {v}
      have hvS1 : v ∈ S1 := hS1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
      have huS : u ∈ S := (Finset.mem_filter.mp huS1).1
      have hvS : v ∈ S := (Finset.mem_filter.mp hvS1).1
      -- Must have `D.adj u v = true ∨ D.adj v u = true`, else sum of `dIn + dOut` on `S` is `≤ 10`, contradicting `2 * 6 = 12`!
      have hadj_uv : D.adj u v = true ∨ D.adj v u = true := by
        by_contra hno; push Not at hno
        have h1 : D.adj u v = false := Bool.eq_false_iff.mpr hno.1
        have h2 : D.adj v u = false := Bool.eq_false_iff.mpr hno.2
        have hpt : ∀ x ∈ S, dIn x + dOut x ≤ 3 := fun x hx => by
          have hdisj : Disjoint (S.filter fun y => D.adj y x = true) (S.filter fun y => D.adj x y = true) :=
            Finset.disjoint_left.mpr fun y ha hb => by
              have h1' := (Finset.mem_filter.mp ha).2; have h2' := (Finset.mem_filter.mp hb).2
              rw [D.antisymm y x h1'] at h2'; cases h2'
          have hsub : (S.filter fun y => D.adj y x = true) ∪ (S.filter fun y => D.adj x y = true) ⊆ S.erase x := by
            intro y hy; rcases Finset.mem_union.mp hy with h | h
            · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩
            · exact Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hx, hS4] at hc; exact hc
        have hu_le2 : dIn u + dOut u ≤ 2 := by
          have hdisj : Disjoint (S.filter fun y => D.adj y u = true) (S.filter fun y => D.adj u y = true) :=
            Finset.disjoint_left.mpr fun y ha hb => by
              have h1' := (Finset.mem_filter.mp ha).2; have h2' := (Finset.mem_filter.mp hb).2
              rw [D.antisymm y u h1'] at h2'; cases h2'
          have hsub : (S.filter fun y => D.adj y u = true) ∪ (S.filter fun y => D.adj u y = true) ⊆ (S.erase u).erase v := by
            intro y hy; rcases Finset.mem_union.mp hy with h | h
            · refine Finset.mem_erase.mpr ⟨(fun hvy => by have h' := (Finset.mem_filter.mp h).2; rw [hvy, h2] at h'; cases h'),
                Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩⟩
            · refine Finset.mem_erase.mpr ⟨(fun hvy => by have h' := (Finset.mem_filter.mp h).2; rw [hvy, h1] at h'; cases h'),
                Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp h).2; rw [heq, D.irrefl] at this; cases this), (Finset.mem_filter.mp h).1⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hvS⟩),
            Finset.card_erase_of_mem huS, hS4] at hc; exact hc
        have htot : ∑ x ∈ S, (dIn x + dOut x) ≤ 11 := by
          rw [← Finset.add_sum_erase S (fun x => dIn x + dOut x) huS]
          have hrest : ∑ x ∈ S.erase u, (dIn x + dOut x) ≤ ∑ _x ∈ S.erase u, 3 :=
            Finset.sum_le_sum fun x hx => hpt x (Finset.mem_of_mem_erase hx)
          rw [Finset.sum_const, Finset.card_erase_of_mem huS, hS4, smul_eq_mul] at hrest
          omega
        have hswap : ∑ x ∈ S, dOut x = ∑ x ∈ S, dIn x := by
          simp only [dOut, dIn, Finset.card_filter]; exact Finset.sum_comm
        rw [Finset.sum_add_distrib, hswap] at htot; omega
      rcases hadj_uv with huv_a | hvu_a
      · exact ⟨u, huS, v, hvS, huv_a, (Finset.mem_filter.mp hvS1).2, (Finset.mem_filter.mp huS1).2⟩
      · exact ⟨v, hvS, u, huS, hvu_a, (Finset.mem_filter.mp huS1).2, (Finset.mem_filter.mp hvS1).2⟩

/-- Helper: in any `OrientedDigraph n`, `kInBall 2 u = I_D(u) ∪ (I_D(u).biUnion I_D) \ {u}` (in fact `u ∉ I_D(I_D(u))`!). -/
private lemma kInBall2_eq_union {n : ℕ} (D : OrientedDigraph n) (u : Fin n) :
    D.kInBall 2 u = D.inNbrs u ∪ (D.inNbrs u).biUnion D.inNbrs := by
  ext x
  simp only [OrientedDigraph.kInBall, Finset.mem_filter, Finset.mem_univ, true_and,
    OrientedDigraph.cumBall_eq_true_iff, Finset.mem_union, Finset.mem_biUnion, OrientedDigraph.inNbrs]
  constructor
  · rintro ⟨t, ht1, ht2, hw⟩
    have hcases : t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl
    · obtain ⟨z, hxz, hzu⟩ := hw; change z = u at hzu; rw [← hzu]; exact Or.inl hxz
    · obtain ⟨y, hxy, z, hyz, hzu⟩ := hw; change z = u at hzu; subst hzu
      exact Or.inr ⟨y, hyz, hxy⟩
  · rintro (hxu | ⟨y, hyu, hxy⟩)
    · exact ⟨1, le_rfl, by omega, ⟨u, hxu, rfl⟩⟩
    · exact ⟨2, by omega, le_rfl, ⟨y, hxy, u, hyu, rfl⟩⟩

private lemma kInBall2_card_eq {n : ℕ} (D : OrientedDigraph n) (u : Fin n) :
    (D.kInBall 2 u).card = (D.inNbrs u).card + ((D.inNbrs u).biUnion D.inNbrs \ D.inNbrs u).card := by
  rw [kInBall2_eq_union]
  have h : D.inNbrs u ∪ (D.inNbrs u).biUnion D.inNbrs =
      D.inNbrs u ∪ ((D.inNbrs u).biUnion D.inNbrs \ D.inNbrs u) := by ext x; simp
  rw [h, Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_left Subset.rfl)]

/-- **Unrestricted `δ⁻ ≤ 4` Minimum-In-Degree Reverse `SNC` (`V59` Thm 3B):**
    Every finite nonempty `OrientedDigraph n` with `δ⁻ = d ≤ 4` contains a vertex `v` of
    in-degree `d` with `2 * d ≤ (D.kInBall 2 v).card`! -/
theorem minInDeg_le4_reverse_snc {n d : ℕ} (_hn : 0 < n) (hd : d ≤ 4)
    (D : OrientedDigraph n) (hmin : ∀ u : Fin n, d ≤ (D.inNbrs u).card)
    (hex : ∃ u : Fin n, (D.inNbrs u).card = d) :
    ∃ v : Fin n, (D.inNbrs v).card = d ∧ 2 * d ≤ (D.kInBall 2 v).card := by
  by_cases hd0 : d = 0
  · obtain ⟨u, hu⟩ := hex; exact ⟨u, hu, by omega⟩
  · by_cases hd1 : d = 1
    · obtain ⟨u, hu⟩ := hex
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (D.inNbrs u).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by have := hmin x; omega : 0 < (D.inNbrs x).card)
      have hy_not : y ∉ D.inNbrs u := fun hm => by
        have h1 : D.inNbrs u = {x} := Finset.card_eq_one.mp (by rw [hu, hd1]) |>.elim fun z hz => by
          have : x = z := by rw [hz, Finset.mem_singleton] at hx; exact hx
          rwa [← this] at hz
        rw [h1, Finset.mem_singleton] at hm
        have := (Finset.mem_filter.mp hy).2; rw [hm, D.irrefl] at this; cases this
      have hpos : 1 ≤ ((D.inNbrs u).biUnion D.inNbrs \ D.inNbrs u).card :=
        Finset.card_pos.mpr ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hy⟩, hy_not⟩⟩
      exact ⟨u, hu, by rw [kInBall2_card_eq]; omega⟩
    · by_cases hd2 : d = 2
      · obtain ⟨u, hu⟩ := hex
        obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp (by omega : (D.inNbrs u).card = 2)
        have h2 := oriented_arc_count_le_choose2 D (D.inNbrs u)
        rw [hu, hd2] at h2
        -- Sum of internal in-degrees in `I(u)` is `≤ 1`, so `e(T, I(u)) ≥ 3`, forcing `|T| ≥ 2`!
        let S := D.inNbrs u
        let T := S.biUnion D.inNbrs \ S
        have hcount : ∑ a ∈ S, (D.inNbrs a).card =
            ∑ a ∈ S, (S.filter fun z => D.adj z a = true).card +
            ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have hdisj : Disjoint (S.filter fun z => D.adj z a = true) (T.filter fun z => D.adj z a = true) :=
            Finset.disjoint_left.mpr fun z h1 h2 =>
              (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
          rw [← Finset.card_union_of_disjoint hdisj]
          congr 1; ext z
          simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_biUnion,
            OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
          constructor
          · intro hza
            by_cases hzS : z ∈ S
            · exact Or.inl ⟨hzS, hza⟩
            · exact Or.inr ⟨⟨⟨a, ha, hza⟩, hzS⟩, hza⟩
          · rintro (⟨_, hza⟩ | ⟨_, hza⟩) <;> exact hza
        have hS2 : S.card = 2 := by dsimp [S]; omega
        have hT_le : ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card ≤ 2 * T.card := by
          have hle : ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card ≤ ∑ _a ∈ S, T.card :=
            Finset.sum_le_sum fun a _ => Finset.card_le_card (Finset.filter_subset _ T)
          rw [Finset.sum_const, smul_eq_mul, hS2] at hle; exact hle
        have hge : 4 ≤ ∑ a ∈ S, (D.inNbrs a).card := by
          have := Finset.sum_le_sum fun a (_ : a ∈ S) => hmin a
          rw [Finset.sum_const, smul_eq_mul, hS2, hd2] at this; exact this
        have hS_arc : 2 * (∑ a ∈ S, (S.filter fun z => D.adj z a = true).card) ≤ 2 := by
          have := oriented_arc_count_le_choose2 D S; rw [hS2] at this; exact this
        have hT2 : 2 ≤ T.card := by omega
        exact ⟨u, hu, by rw [kInBall2_card_eq]; dsimp [T, S] at hT2; omega⟩
      · by_cases hd3 : d = 3
        · -- `d = 3`: suppose all `d⁻ = 3` vertices have `|T| ≤ 2`. Pick `u` with `d⁻(u) = 3`.
          by_contra hall; push Not at hall
          obtain ⟨u, hu⟩ := hex
          let S := D.inNbrs u
          let T := S.biUnion D.inNbrs \ S
          have hT_le2 : T.card ≤ 2 := by have := hall u hu; rw [kInBall2_card_eq] at this; dsimp [T, S]; omega
          have hS_arc := oriented_arc_count_le_choose2 D S
          have hS3 : S.card = 3 := by dsimp [S]; omega
          rw [hS3] at hS_arc
          have hcount : ∑ a ∈ S, (D.inNbrs a).card =
              ∑ a ∈ S, (S.filter fun z => D.adj z a = true).card +
              ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a ha => ?_
            have hdisj : Disjoint (S.filter fun z => D.adj z a = true) (T.filter fun z => D.adj z a = true) :=
              Finset.disjoint_left.mpr fun z h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext z
            simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_biUnion,
              OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
            constructor
            · intro hza
              by_cases hzS : z ∈ S
              · exact Or.inl ⟨hzS, hza⟩
              · exact Or.inr ⟨⟨⟨a, ha, hza⟩, hzS⟩, hza⟩
            · rintro (⟨_, hza⟩ | ⟨_, hza⟩) <;> exact hza
          have hge9 : 9 ≤ ∑ a ∈ S, (D.inNbrs a).card := by
            have := Finset.sum_le_sum fun a (_ : a ∈ S) => hmin a
            rw [Finset.sum_const, smul_eq_mul, hS3] at this; omega
          have hT_cap : ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card ≤ 3 * T.card := by
            have := Finset.sum_le_sum fun a (_ : a ∈ S) => Finset.card_le_card (Finset.filter_subset (fun z => D.adj z a = true) T)
            rw [Finset.sum_const, smul_eq_mul, hS3] at this; exact this
          have hT2 : T.card = 2 := by omega
          have hT_all : ∀ a ∈ S, (T.filter fun z => D.adj z a = true).card = 2 := fun a ha => by
            by_contra hne
            have hle1 : (T.filter fun z => D.adj z a = true).card ≤ 1 := by
              have := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z a = true) T); omega
            have hsum_lt : ∑ x ∈ S, (T.filter fun z => D.adj z x = true).card ≤ 5 := by
              rw [← Finset.add_sum_erase S _ ha]
              have hrest : ∑ x ∈ S.erase a, (T.filter fun z => D.adj z x = true).card ≤ ∑ _x ∈ S.erase a, 2 :=
                Finset.sum_le_sum fun x _ => (Finset.card_le_card (Finset.filter_subset _ T)).trans (by omega)
              rw [Finset.sum_const, Finset.card_erase_of_mem ha, hS3, smul_eq_mul] at hrest; omega
            omega
          have hS_all1 : ∀ a ∈ S, (S.filter fun z => D.adj z a = true).card = 1 ∧ (D.inNbrs a).card = 3 := fun a ha => by
            have h1 : (D.inNbrs a).card = (S.filter fun z => D.adj z a = true).card +
                (T.filter fun z => D.adj z a = true).card := by
              have hdisj : Disjoint (S.filter fun z => D.adj z a = true) (T.filter fun z => D.adj z a = true) :=
                Finset.disjoint_left.mpr fun z h1 h2 =>
                  (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext z
              simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_biUnion,
                OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
              exact ⟨fun hza => if hzS : z ∈ S then Or.inl ⟨hzS, hza⟩ else Or.inr ⟨⟨⟨a, ha, hza⟩, hzS⟩, hza⟩,
                fun h => h.elim (fun x => x.2) (fun x => x.2)⟩
            have hmin_a := hmin a
            have hTa := hT_all a ha
            have hSa_ge1 : 1 ≤ (S.filter fun z => D.adj z a = true).card := by omega
            have hSa_eq1 : (S.filter fun z => D.adj z a = true).card = 1 := by
              by_contra hne
              have hge2 : 2 ≤ (S.filter fun z => D.adj z a = true).card := by omega
              have hsum_ge4 : 4 ≤ ∑ x ∈ S, (S.filter fun z => D.adj z x = true).card := by
                rw [← Finset.add_sum_erase S _ ha]
                have hrest : ∑ x ∈ S.erase a, (S.filter fun z => D.adj z x = true).card ≥ ∑ _x ∈ S.erase a, 1 := by
                  refine Finset.sum_le_sum fun x hx => ?_
                  have hxS := Finset.mem_of_mem_erase hx
                  have hTx := hT_all x hxS
                  have h1x : (D.inNbrs x).card = (S.filter fun z => D.adj z x = true).card +
                      (T.filter fun z => D.adj z x = true).card := by
                    have hdisj : Disjoint (S.filter fun z => D.adj z x = true) (T.filter fun z => D.adj z x = true) :=
                      Finset.disjoint_left.mpr fun z h1 h2 =>
                        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
                    rw [← Finset.card_union_of_disjoint hdisj]
                    congr 1; ext z
                    simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_biUnion,
                      OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
                    exact ⟨fun hzx => if hzS : z ∈ S then Or.inl ⟨hzS, hzx⟩ else Or.inr ⟨⟨⟨x, hxS, hzx⟩, hzS⟩, hzx⟩,
                      fun h => h.elim (fun k => k.2) (fun k => k.2)⟩
                  have := hmin x; omega
                rw [Finset.sum_const, Finset.card_erase_of_mem ha, hS3, smul_eq_mul] at hrest; omega
              omega
            exact ⟨hSa_eq1, by omega⟩
          -- Pick any `a ∈ S`, its unique in-neighbor `c ∈ S`: `I(a) = {c} ⊔ T` and `e({c}, T) = 0`!
          obtain ⟨a, haS⟩ : S.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := (hS_all1 a haS).1; omega : 0 < (S.filter fun z => D.adj z a = true).card)
          obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
          have hT_dom : ∀ x ∈ S, ∀ t ∈ T, D.adj t x = true := fun x hx t ht => by
            have heq : T.filter (fun z => D.adj z x = true) = T :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (by rw [hT_all x hx, hT2])
            rw [← heq] at ht; exact (Finset.mem_filter.mp ht).2
          have hIa_eq : D.inNbrs a = insert c T := by
            have hsub : insert c T ⊆ D.inNbrs a := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hzT
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_dom a haS z hzT⟩
            have hc_notT : c ∉ T := fun hm => (Finset.mem_sdiff.mp hm).2 hcS
            exact (Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_insert_of_notMem hc_notT, hT2, (hS_all1 a haS).2])).symm
          -- Now `Ta := I(I(a)) \ I(a)` has `|Ta| ≤ 2`, yet `e({c}, T) = 0`, so every `t ∈ T` has `I(t) ⊆ T ∪ Ta`!
          -- Wait: `6 ≤ ∑_{t ∈ T} d⁻(t) = e(T, T) + e(Ta, T) ≤ 1 + 2|Ta| → |Ta| ≥ 3`! Contradiction!
          let Ta := (D.inNbrs a).biUnion D.inNbrs \ D.inNbrs a
          have hTa_le2 : Ta.card ≤ 2 := by
            have := hall a (by rw [(hS_all1 a haS).2, hd3]); rw [kInBall2_card_eq, (hS_all1 a haS).2] at this; dsimp [Ta]; omega
          have hT_arc := oriented_arc_count_le_choose2 D T
          rw [hT2] at hT_arc
          have hT_in : ∀ t ∈ T, D.inNbrs t ⊆ T ∪ Ta := fun t ht z hz => by
            have hzt : D.adj z t = true := (Finset.mem_filter.mp hz).2
            have hz_ne_c : z ≠ c := fun hzc => by
              have htc := hT_dom c hcS t ht
              rw [hzc, D.antisymm t c htc] at hzt; cases hzt
            by_cases hzT : z ∈ T
            · exact Finset.mem_union_left _ hzT
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ?_, hz⟩, ?_⟩)
              · rw [hIa_eq]; exact Finset.mem_insert_of_mem ht
              · rw [hIa_eq, Finset.mem_insert]; push Not; exact ⟨hz_ne_c, hzT⟩
          have hT_sum_le : ∑ t ∈ T, (D.inNbrs t).card ≤
              ∑ t ∈ T, (T.filter fun z => D.adj z t = true).card +
              ∑ t ∈ T, (Ta.filter fun z => D.adj z t = true).card := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun t ht => ?_
            have hsub : D.inNbrs t ⊆ (T.filter fun z => D.adj z t = true) ∪ (Ta.filter fun z => D.adj z t = true) := fun z hz => by
              rcases Finset.mem_union.mp (hT_in t ht hz) with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp hz).2⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, (Finset.mem_filter.mp hz).2⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hge6 : 6 ≤ ∑ t ∈ T, (D.inNbrs t).card := by
            have := Finset.sum_le_sum fun t (_ : t ∈ T) => hmin t
            rw [Finset.sum_const, smul_eq_mul, hT2] at this; omega
          have hTa_cap : ∑ t ∈ T, (Ta.filter fun z => D.adj z t = true).card ≤ 2 * Ta.card := by
            have := Finset.sum_le_sum fun t (_ : t ∈ T) => Finset.card_le_card (Finset.filter_subset (fun z => D.adj z t = true) Ta)
            rw [Finset.sum_const, smul_eq_mul, hT2] at this; exact this
          omega
        · -- `d = 4`: exact Theorem 3B proof using `fourVertex_minInDeg_ge1_arc`!
          have hd4 : d = 4 := by omega
          by_contra hall; push Not at hall
          obtain ⟨u, hu⟩ := hex
          let S := D.inNbrs u
          let T := S.biUnion D.inNbrs \ S
          have hS4 : S.card = 4 := by dsimp [S]; omega
          have hT_le3 : T.card ≤ 3 := by have := hall u hu; rw [kInBall2_card_eq] at this; dsimp [T, S] at *; omega
          have hS_arc := oriented_arc_count_le_choose2 D S
          rw [hS4] at hS_arc
          have hsplit_a : ∀ a ∈ S, (D.inNbrs a).card =
              (S.filter fun z => D.adj z a = true).card + (T.filter fun z => D.adj z a = true).card := fun a ha => by
            have hdisj : Disjoint (S.filter fun z => D.adj z a = true) (T.filter fun z => D.adj z a = true) :=
              Finset.disjoint_left.mpr fun z h1 h2 =>
                (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext z
            simp only [Finset.mem_union, Finset.mem_filter, T, Finset.mem_sdiff, Finset.mem_biUnion,
              OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
            exact ⟨fun hza => if hzS : z ∈ S then Or.inl ⟨hzS, hza⟩ else Or.inr ⟨⟨⟨a, ha, hza⟩, hzS⟩, hza⟩,
              fun h => h.elim (fun k => k.2) (fun k => k.2)⟩
          have hge16 : 16 ≤ ∑ a ∈ S, (D.inNbrs a).card := by
            have := Finset.sum_le_sum fun a (_ : a ∈ S) => hmin a
            rw [Finset.sum_const, smul_eq_mul, hS4] at this; omega
          have hsum_eq : ∑ a ∈ S, (D.inNbrs a).card =
              ∑ a ∈ S, (S.filter fun z => D.adj z a = true).card +
              ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card := by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit_a
          have hT_cap : ∑ a ∈ S, (T.filter fun z => D.adj z a = true).card ≤ 4 * T.card := by
            have := Finset.sum_le_sum fun a (_ : a ∈ S) => Finset.card_le_card (Finset.filter_subset (fun z => D.adj z a = true) T)
            rw [Finset.sum_const, smul_eq_mul, hS4] at this; exact this
          have hT3 : T.card = 3 := by omega
          have hS_min1 : ∀ x ∈ S, 1 ≤ (S.filter fun z => D.adj z x = true).card := fun x hx => by
            have h1 := hsplit_a x hx
            have h2 := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z x = true) T)
            have h3 := hmin x; omega
          obtain ⟨c, hcS, a, haS, hca, ha1, hc1⟩ := fourVertex_minInDeg_ge1_arc D S hS4 hS_min1
          obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter fun z => D.adj z c = true).card)
          obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hp
          have hpa : p ≠ a := fun h => by rw [h, D.antisymm c a hca] at hpc; cases hpc
          have hpc_ne : p ≠ c := fun h => by rw [h, D.irrefl] at hpc; cases hpc
          have ha_deg : (D.inNbrs a).card = 4 ∧ (T.filter fun z => D.adj z a = true).card = 3 := by
            have h1 := hsplit_a a haS
            have h2 := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z a = true) T)
            have h3 := hmin a; omega
          have hc_deg : (D.inNbrs c).card = 4 ∧ (T.filter fun z => D.adj z c = true).card = 3 := by
            have h1 := hsplit_a c hcS
            have h2 := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z c = true) T)
            have h3 := hmin c; omega
          have hT_dom_a : ∀ t ∈ T, D.adj t a = true := fun t ht => by
            have heq : T.filter (fun z => D.adj z a = true) = T :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (by omega)
            rw [← heq] at ht; exact (Finset.mem_filter.mp ht).2
          have hT_dom_c : ∀ t ∈ T, D.adj t c = true := fun t ht => by
            have heq : T.filter (fun z => D.adj z c = true) = T :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ T) (by omega)
            rw [← heq] at ht; exact (Finset.mem_filter.mp ht).2
          have hIa_eq : D.inNbrs a = insert c T := by
            have hsub : insert c T ⊆ D.inNbrs a := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hzT
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_dom_a z hzT⟩
            have hc_notT : c ∉ T := fun hm => (Finset.mem_sdiff.mp hm).2 hcS
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_insert_of_notMem hc_notT, hT3, ha_deg.1])).symm
          let Ta := (D.inNbrs a).biUnion D.inNbrs \ D.inNbrs a
          have hTa_le3 : Ta.card ≤ 3 := by
            have := hall a (by omega); rw [kInBall2_card_eq, ha_deg.1] at this; dsimp [Ta]; omega
          have hT_arc := oriented_arc_count_le_choose2 D T
          rw [hT3] at hT_arc
          have hT_in : ∀ t ∈ T, D.inNbrs t ⊆ T ∪ Ta := fun t ht z hz => by
            have hzt : D.adj z t = true := (Finset.mem_filter.mp hz).2
            have hz_ne_c : z ≠ c := fun hzc => by
              rw [hzc, D.antisymm t c (hT_dom_c t ht)] at hzt; cases hzt
            by_cases hzT : z ∈ T
            · exact Finset.mem_union_left _ hzT
            · refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨t, ?_, hz⟩, ?_⟩)
              · rw [hIa_eq]; exact Finset.mem_insert_of_mem ht
              · rw [hIa_eq, Finset.mem_insert]; push Not; exact ⟨hz_ne_c, hzT⟩
          have hT_sum_le : ∑ t ∈ T, (D.inNbrs t).card ≤
              ∑ t ∈ T, (T.filter fun z => D.adj z t = true).card +
              ∑ t ∈ T, (Ta.filter fun z => D.adj z t = true).card := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun t ht => ?_
            have hsub : D.inNbrs t ⊆ (T.filter fun z => D.adj z t = true) ∪ (Ta.filter fun z => D.adj z t = true) := fun z hz => by
              rcases Finset.mem_union.mp (hT_in t ht hz) with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, (Finset.mem_filter.mp hz).2⟩)
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, (Finset.mem_filter.mp hz).2⟩)
            exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hge12 : 12 ≤ ∑ t ∈ T, (D.inNbrs t).card := by
            have := Finset.sum_le_sum fun t (_ : t ∈ T) => hmin t
            rw [Finset.sum_const, smul_eq_mul, hT3] at this; omega
          have hTa_cap : ∑ t ∈ T, (Ta.filter fun z => D.adj z t = true).card ≤ 3 * Ta.card := by
            have := Finset.sum_le_sum fun t (_ : t ∈ T) => Finset.card_le_card (Finset.filter_subset (fun z => D.adj z t = true) Ta)
            rw [Finset.sum_const, smul_eq_mul, hT3] at this; exact this
          have hTa3 : Ta.card = 3 := by omega
          have hTa_dom_T : ∀ z ∈ Ta, ∀ t ∈ T, D.adj z t = true := fun z hz t ht => by
            have hfull : (Ta.filter fun w => D.adj w t = true).card = 3 := by
              by_contra hne
              have hle2 : (Ta.filter fun w => D.adj w t = true).card ≤ 2 := by
                have := Finset.card_le_card (Finset.filter_subset (fun w => D.adj w t = true) Ta); omega
              have hsum_lt : ∑ x ∈ T, (Ta.filter fun w => D.adj w x = true).card ≤ 8 := by
                rw [← Finset.add_sum_erase T _ ht]
                have hrest : ∑ x ∈ T.erase t, (Ta.filter fun w => D.adj w x = true).card ≤ ∑ _x ∈ T.erase t, 3 :=
                  Finset.sum_le_sum fun x _ => (Finset.card_le_card (Finset.filter_subset _ Ta)).trans (by omega)
                rw [Finset.sum_const, Finset.card_erase_of_mem ht, hT3, smul_eq_mul] at hrest; omega
              omega
            have heq : Ta.filter (fun w => D.adj w t = true) = Ta :=
              Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Ta) (by omega)
            rw [← heq] at hz; exact (Finset.mem_filter.mp hz).2
          -- `p ∈ Ta` (since `p → c ∈ I(a)` and `p ∉ {c} ⊔ T`), so `p` dominates `T`, hence `d_T⁻(p) = 0`, forcing `d_S⁻(p) = 4 ≤ 3`!
          have hp_Ta : p ∈ Ta := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩, ?_⟩
            · rw [hIa_eq]; exact Finset.mem_insert_self c T
            · rw [hIa_eq, Finset.mem_insert]; push Not
              exact ⟨hpc_ne, fun hm => (Finset.mem_sdiff.mp hm).2 hpS⟩
          have hp_T0 : (T.filter fun z => D.adj z p = true).card = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro t ht; rw [D.antisymm p t (hTa_dom_T p hp_Ta t ht)]; simp
          have hp_S_le3 : (S.filter fun z => D.adj z p = true).card ≤ 3 := by
            have hsub : S.filter (fun z => D.adj z p = true) ⊆ S.erase p := fun z hz =>
              Finset.mem_erase.mpr ⟨(fun heq => by have := (Finset.mem_filter.mp hz).2; rw [heq, D.irrefl] at this; cases this),
                (Finset.mem_filter.mp hz).1⟩
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hpS, hS4])
          have hp_sp := hsplit_a p hpS
          have hp_min := hmin p
          omega

private lemma m41_card_ge3_of_2mul_le {k : ℕ} (hk : 0 < k) (h : 2 * k ≤ k * (k - 1)) : 3 ≤ k := by
  rcases k with _ | _ | _ | k <;> omega

private lemma m41_card_ge5_of_4mul_le {k : ℕ} (hk : 0 < k) (h : 4 * k ≤ k * (k - 1)) : 5 ≤ k := by
  rcases k with _ | _ | _ | _ | _ | k <;> omega

/-- **All-`d` Sink-Domination Lemma (`V59` Thm 4A):**
    Let `D : OrientedDigraph n` have `δ⁻ ≥ d`, and `a : Fin n` have `D.inNbrs a = insert c Y`
    with `c ∉ Y`, `Y.card = d - 1`, and `∀ y ∈ Y, D.adj c y = false`. Let `Sa ⊆ D.inNbrs a` be
    Hall-violating (`(Sa.biUnion D.inNbrs \ D.inNbrs a).card < Sa.card`). Then:
    1. If `c ∉ Sa`, then `5 ≤ Sa.card`;
    2. If `c ∈ Sa`, then `4 ≤ Sa.card`, and if moreover `∃ p ∈ D.inNbrs c \ D.inNbrs a` with
       `∀ y ∈ Y, D.adj p y = false`, then `6 ≤ Sa.card`! -/
theorem allD_sink_domination {n d : ℕ} (hd : 1 ≤ d) (D : OrientedDigraph n)
    (hmin : ∀ u : Fin n, d ≤ (D.inNbrs u).card)
    (a c : Fin n) (Y : Finset (Fin n)) (hcY : c ∉ Y) (hYcard : Y.card = d - 1)
    (hIa : D.inNbrs a = insert c Y) (hc_noY : ∀ y ∈ Y, D.adj c y = false)
    (Sa : Finset (Fin n)) (hSa_sub : Sa ⊆ D.inNbrs a)
    (hviol : (Sa.biUnion D.inNbrs \ D.inNbrs a).card < Sa.card) :
    (c ∉ Sa → 5 ≤ Sa.card) ∧
    (c ∈ Sa → 4 ≤ Sa.card ∧
      ((∃ p ∈ D.inNbrs c \ D.inNbrs a, ∀ y ∈ Y, D.adj p y = false) → 6 ≤ Sa.card)) := by
  let Ta := Sa.biUnion D.inNbrs \ D.inNbrs a
  have hTa_lt : Ta.card < Sa.card := hviol
  have hY_in_split : ∀ y ∈ Y, ∀ S' : Finset (Fin n), S' ⊆ Y → y ∈ S' → S' ⊆ Sa →
      (D.inNbrs y).card ≤ (S'.filter fun z => D.adj z y = true).card + (Y \ S').card +
        (Ta.filter fun z => D.adj z y = true).card := fun y hyY S' hS'Y hyS' hS'Sa => by
    have hsub : D.inNbrs y ⊆ (S'.filter fun z => D.adj z y = true) ∪ (Y \ S') ∪
        (Ta.filter fun z => D.adj z y = true) := fun z hz => by
      have hzy : D.adj z y = true := (Finset.mem_filter.mp hz).2
      by_cases hzS' : z ∈ S'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS', hzy⟩))
      · by_cases hzY : z ∈ Y
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzY, hzS'⟩))
        · have hzc : z ≠ c := fun h => by rw [h, hc_noY y hyY] at hzy; cases hzy
          have hz_notIa : z ∉ D.inNbrs a := by rw [hIa, Finset.mem_insert]; push Not; exact ⟨hzc, hzY⟩
          have hzTa : z ∈ Ta := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨y, hS'Sa hyS', hz⟩, hz_notIa⟩
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzTa, hzy⟩)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  refine ⟨fun hc_not => ?_, fun hc_in => ?_⟩
  · have hSaY : Sa ⊆ Y := fun y hy => by
      have := hSa_sub hy; rw [hIa, Finset.mem_insert] at this
      rcases this with rfl | hY
      · exact absurd hy hc_not
      · exact hY
    have hdeg2 : ∀ y ∈ Sa, 2 ≤ (Sa.filter fun z => D.adj z y = true).card := fun y hy => by
      have h1 := hY_in_split y (hSaY hy) Sa hSaY hy Subset.rfl
      have h2 := Finset.card_sdiff_add_card_eq_card hSaY
      have h3 := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z y = true) Ta)
      have h4 := hmin y; omega
    have hsum : 2 * Sa.card ≤ ∑ y ∈ Sa, (Sa.filter fun z => D.adj z y = true).card := by
      have := Finset.sum_le_sum hdeg2; rw [Finset.sum_const, smul_eq_mul, mul_comm] at this; exact this
    have hch := oriented_arc_count_le_choose2 D Sa
    have hpos : 0 < Sa.card := by omega
    exact m41_card_ge5_of_4mul_le (k := Sa.card) hpos (by omega)
  · let S' := Sa.erase c
    have hS'Y : S' ⊆ Y := fun y hy => by
      obtain ⟨hneq, hySa⟩ := Finset.mem_erase.mp hy
      have := hSa_sub hySa; rw [hIa, Finset.mem_insert] at this
      exact this.resolve_left hneq
    have hS'card : S'.card + 1 = Sa.card := by rw [Finset.card_erase_of_mem hc_in]; have := Finset.card_pos.mpr ⟨c, hc_in⟩; omega
    have hdeg1 : ∀ y ∈ S', 1 ≤ (S'.filter fun z => D.adj z y = true).card := fun y hy => by
      have h1 := hY_in_split y (hS'Y hy) S' hS'Y hy (Finset.erase_subset c Sa)
      have h2 := Finset.card_sdiff_add_card_eq_card hS'Y
      have h3 := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z y = true) Ta)
      have h4 := hmin y; dsimp [Ta] at h1 h3 hTa_lt ⊢; omega
    have hS'ge3 : 3 ≤ S'.card := by
      have hsum : S'.card ≤ ∑ y ∈ S', (S'.filter fun z => D.adj z y = true).card := by
        have := Finset.sum_le_sum hdeg1; rw [Finset.sum_const, smul_eq_mul, mul_one] at this; exact this
      have hch := oriented_arc_count_le_choose2 D S'
      by_cases h0 : S'.card = 0
      · -- Wait: `S' = ∅` means `Sa = {c}`, so `Ta.card = 0`, contradicting `c` having `d` in-neighbors (at most `d-1` in `Y`, so `≥ 1` in `Ta`)!
        have hSa1 : Sa.card = 1 := by omega
        have hTa0 : Ta.card = 0 := by omega
        have hc_in_le : (D.inNbrs c).card ≤ Y.card := by
          have hsub : D.inNbrs c ⊆ Y := fun z hz => by
            by_contra hzY
            have hzc : z ≠ c := fun h => by have := (Finset.mem_filter.mp hz).2; rw [h, D.irrefl] at this; cases this
            have hzIa : z ∉ D.inNbrs a := by rw [hIa, Finset.mem_insert]; push Not; exact ⟨hzc, hzY⟩
            have hzTa : z ∈ Ta := Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨c, hc_in, hz⟩, hzIa⟩
            have := Finset.card_pos.mpr ⟨z, hzTa⟩; omega
          exact Finset.card_le_card hsub
        have := hmin c; omega
      · exact m41_card_ge3_of_2mul_le (k := S'.card) (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    rintro ⟨p, hp, hp_noY⟩
    have hpTa : p ∈ Ta := Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨c, hc_in, (Finset.mem_sdiff.mp hp).1⟩, (Finset.mem_sdiff.mp hp).2⟩
    have hdeg2 : ∀ y ∈ S', 2 ≤ (S'.filter fun z => D.adj z y = true).card := fun y hy => by
      have h1 := hY_in_split y (hS'Y hy) S' hS'Y hy (Finset.erase_subset c Sa)
      have h2 := Finset.card_sdiff_add_card_eq_card hS'Y
      have h3 : (Ta.filter fun z => D.adj z y = true).card ≤ Ta.card - 1 := by
        have hsub : Ta.filter (fun z => D.adj z y = true) ⊆ Ta.erase p := fun z hz =>
          Finset.mem_erase.mpr ⟨(fun hzp => by
            have := (Finset.mem_filter.mp hz).2; rw [hzp, hp_noY y (hS'Y hy)] at this; cases this),
            (Finset.mem_filter.mp hz).1⟩
        exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem hpTa])
      have h4 := hmin y; dsimp [Ta] at h1 h3 hTa_lt ⊢; omega
    have hsum : 2 * S'.card ≤ ∑ y ∈ S', (S'.filter fun z => D.adj z y = true).card := by
      have := Finset.sum_le_sum hdeg2; rw [Finset.sum_const, smul_eq_mul, mul_comm] at this; exact this
    have hch := oriented_arc_count_le_choose2 D S'
    have h5 := m41_card_ge5_of_4mul_le (k := S'.card) (by omega) (by omega)
    omega

private lemma hallViolator_card_ge3 {n d : ℕ} (D : OrientedDigraph n)
    (hmin : ∀ u : Fin n, d ≤ (D.inNbrs u).card)
    (v : Fin n) (hv : (D.inNbrs v).card = d)
    (S : Finset (Fin n)) (hS_sub : S ⊆ D.inNbrs v)
    (hviol : (S.biUnion D.inNbrs \ D.inNbrs v).card < S.card) :
    3 ≤ S.card := by
  let T := S.biUnion D.inNbrs \ D.inNbrs v
  have hdeg1 : ∀ x ∈ S, 1 ≤ (S.filter fun z => D.adj z x = true).card := fun x hx => by
    have hsub : D.inNbrs x ⊆ (S.filter fun z => D.adj z x = true) ∪ (D.inNbrs v \ S) ∪ T := fun z hz => by
      by_cases hzS : z ∈ S
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzS, (Finset.mem_filter.mp hz).2⟩))
      · by_cases hzI : z ∈ D.inNbrs v
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzI, hzS⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hx, hz⟩, hzI⟩)
    have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have h2 := Finset.card_sdiff_add_card_eq_card hS_sub
    have h3 := hmin x; dsimp [T] at *; omega
  have hsum : S.card ≤ ∑ x ∈ S, (S.filter fun z => D.adj z x = true).card := by
    have := Finset.sum_le_sum hdeg1; rw [Finset.sum_const, smul_eq_mul, mul_one] at this; exact this
  have hch := oriented_arc_count_le_choose2 D S
  have hpos : 0 < S.card := by omega
  exact m41_card_ge3_of_2mul_le hpos (by omega)

/-- **Unrestricted `δ⁻ ≤ 4` `HallPred` Theorem (`V59` Thm 3C — Zero Regularity or Eulerianity!):**
    Every finite nonempty `OrientedDigraph n` with `δ⁻ = d ≤ 4` contains a vertex `v` with
    `(D.inNbrs v).card = d` satisfying `HallPredAt D v`! -/
theorem minInDeg_le4_hallPred {n d : ℕ} (hn : 0 < n) (hd : d ≤ 4)
    (D : OrientedDigraph n) (hmin : ∀ u : Fin n, d ≤ (D.inNbrs u).card)
    (hex : ∃ u : Fin n, (D.inNbrs u).card = d) :
    ∃ v : Fin n, (D.inNbrs v).card = d ∧ HallPredAt D v := by
  by_cases hd2 : d ≤ 2
  · obtain ⟨v, hv⟩ := hex
    refine ⟨v, hv, fun S hS => ?_⟩
    by_contra hlt
    have h3 := hallViolator_card_ge3 D hmin v hv S hS (by omega)
    have hle := Finset.card_le_card hS; omega
  · by_cases hd3 : d = 3
    · obtain ⟨v, hv, hball⟩ := minInDeg_le4_reverse_snc hn hd D hmin hex
      refine ⟨v, hv, fun S hS => ?_⟩
      by_contra hlt
      have h3 := hallViolator_card_ge3 D hmin v hv S hS (by omega)
      have hle := Finset.card_le_card hS
      have hSeq : S = D.inNbrs v := Finset.eq_of_subset_of_card_le hS (by omega)
      rw [hSeq] at hlt; rw [kInBall2_card_eq] at hball; omega
    · -- `d = 4`: if any `d⁻ = 4` vertex has a size-3 Hall-violator, `allD_sink_domination` kills it;
      -- otherwise every `d⁻ = 4` vertex only fails at size 4, contradicting `minInDeg_le4_reverse_snc`!
      have hd4 : d = 4 := by omega
      by_contra hall; push Not at hall
      by_cases hex3 : ∃ v : Fin n, (D.inNbrs v).card = 4 ∧
          ∃ S ⊆ D.inNbrs v, S.card = 3 ∧ (S.biUnion D.inNbrs \ D.inNbrs v).card < 3
      · obtain ⟨v, hv, Sv, hSv_sub, hSv3, hviol3⟩ := hex3
        let T := Sv.biUnion D.inNbrs \ D.inNbrs v
        let Y := (D.inNbrs v \ Sv) ∪ T
        have hdisj_YT : Disjoint (D.inNbrs v \ Sv) T := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hY_le3 : Y.card ≤ 3 := by
          rw [Finset.card_union_of_disjoint hdisj_YT]
          have := Finset.card_sdiff_add_card_eq_card hSv_sub; dsimp [T] at *; omega
        have hSv_arc := oriented_arc_count_le_choose2 D Sv
        rw [hSv3] at hSv_arc
        have hsplit : ∀ x ∈ Sv, (D.inNbrs x).card =
            (Sv.filter fun z => D.adj z x = true).card + (Y.filter fun z => D.adj z x = true).card := fun x hx => by
          have hdisj : Disjoint (Sv.filter fun z => D.adj z x = true) (Y.filter fun z => D.adj z x = true) :=
            Finset.disjoint_left.mpr fun z h1 h2 => by
              rcases Finset.mem_union.mp (Finset.mem_filter.mp h2).1 with ha | hb
              · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp h1).1
              · exact (Finset.mem_sdiff.mp hb).2 (hSv_sub (Finset.mem_filter.mp h1).1)
          rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext z
          simp only [Finset.mem_union, Finset.mem_filter, Y, T, Finset.mem_sdiff, Finset.mem_biUnion,
            OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
          constructor
          · intro hzx
            by_cases hzS : z ∈ Sv
            · exact Or.inl ⟨hzS, hzx⟩
            · by_cases hzI : D.adj z v = true
              · exact Or.inr ⟨Or.inl ⟨hzI, hzS⟩, hzx⟩
              · exact Or.inr ⟨Or.inr ⟨⟨x, hx, hzx⟩, hzI⟩, hzx⟩
          · rintro (⟨_, hzx⟩ | ⟨_, hzx⟩) <;> exact hzx
        have hge12 : 12 ≤ ∑ x ∈ Sv, (D.inNbrs x).card := by
          have := Finset.sum_le_sum fun x (_ : x ∈ Sv) => hmin x
          rw [Finset.sum_const, smul_eq_mul, hSv3] at this; omega
        have hsum_eq : ∑ x ∈ Sv, (D.inNbrs x).card =
            ∑ x ∈ Sv, (Sv.filter fun z => D.adj z x = true).card +
            ∑ x ∈ Sv, (Y.filter fun z => D.adj z x = true).card := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
        have hY_cap : ∑ x ∈ Sv, (Y.filter fun z => D.adj z x = true).card ≤ 3 * Y.card := by
          have := Finset.sum_le_sum fun x (_ : x ∈ Sv) => Finset.card_le_card (Finset.filter_subset (fun z => D.adj z x = true) Y)
          rw [Finset.sum_const, smul_eq_mul, hSv3] at this; exact this
        have hY3 : Y.card = 3 := by omega
        have hY_dom : ∀ x ∈ Sv, ∀ y ∈ Y, D.adj y x = true := fun x hx y hy => by
          have hfull : (Y.filter fun z => D.adj z x = true).card = 3 := by
            by_contra hne
            have hle2 : (Y.filter fun z => D.adj z x = true).card ≤ 2 := by
              have := Finset.card_le_card (Finset.filter_subset (fun z => D.adj z x = true) Y); omega
            have hsum_lt : ∑ w ∈ Sv, (Y.filter fun z => D.adj z w = true).card ≤ 8 := by
              rw [← Finset.add_sum_erase Sv _ hx]
              have hrest : ∑ w ∈ Sv.erase x, (Y.filter fun z => D.adj z w = true).card ≤ ∑ _w ∈ Sv.erase x, 3 :=
                Finset.sum_le_sum fun w _ => (Finset.card_le_card (Finset.filter_subset _ Y)).trans (by omega)
              rw [Finset.sum_const, Finset.card_erase_of_mem hx, hSv3, smul_eq_mul] at hrest; omega
            omega
          have heq : Y.filter (fun z => D.adj z x = true) = Y :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Y) (by omega)
          rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
        have hSv_all1 : ∀ x ∈ Sv, (Sv.filter fun z => D.adj z x = true).card = 1 ∧ (D.inNbrs x).card = 4 := fun x hx => by
          have hsp := hsplit x hx
          have hYx : (Y.filter fun z => D.adj z x = true).card = 3 := by
            have heq : Y.filter (fun z => D.adj z x = true) = Y :=
              Finset.filter_true_of_mem fun y hy => hY_dom x hx y hy
            rw [heq, hY3]
          have hge1 : 1 ≤ (Sv.filter fun z => D.adj z x = true).card := by have := hmin x; omega
          have heq1 : (Sv.filter fun z => D.adj z x = true).card = 1 := by
            by_contra hne
            have hge2 : 2 ≤ (Sv.filter fun z => D.adj z x = true).card := by omega
            have hsum4 : 4 ≤ ∑ w ∈ Sv, (Sv.filter fun z => D.adj z w = true).card := by
              rw [← Finset.add_sum_erase Sv _ hx]
              have hrest : ∑ w ∈ Sv.erase x, (Sv.filter fun z => D.adj z w = true).card ≥ ∑ _w ∈ Sv.erase x, 1 := by
                refine Finset.sum_le_sum fun w hw => ?_
                have hwS := Finset.mem_of_mem_erase hw
                have hspw := hsplit w hwS
                have hYw : (Y.filter fun z => D.adj z w = true).card = 3 := by
                  rw [Finset.filter_true_of_mem fun y hy => hY_dom w hwS y hy, hY3]
                have := hmin w; omega
              rw [Finset.sum_const, Finset.card_erase_of_mem hx, hSv3, smul_eq_mul] at hrest; omega
            omega
          exact ⟨heq1, by omega⟩
        obtain ⟨a, haS⟩ : Sv.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := (hSv_all1 a haS).1; omega : 0 < (Sv.filter fun z => D.adj z a = true).card)
        obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := (hSv_all1 c hcS).1; omega : 0 < (Sv.filter fun z => D.adj z c = true).card)
        obtain ⟨hbS, hbc⟩ := Finset.mem_filter.mp hb
        have hba : b ≠ a := fun h => by rw [h, D.antisymm c a hca] at hbc; cases hbc
        have hbc_ne : b ≠ c := fun h => by rw [h, D.irrefl] at hbc; cases hbc
        have hSv_disj_Y : Disjoint Sv Y := Finset.disjoint_left.mpr fun z hzS hzY => by
          rcases Finset.mem_union.mp hzY with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 hzS
          · exact (Finset.mem_sdiff.mp h2).2 (hSv_sub hzS)
        have hIa : D.inNbrs a = insert c Y := by
          have hsub : insert c Y ⊆ D.inNbrs a := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | hzY
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_dom a haS z hzY⟩
          exact (Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hSv_disj_Y hcS), hY3, (hSv_all1 a haS).2])).symm
        have hnotH : ¬HallPredAt D a := hall a (by have := (hSv_all1 a haS).2; omega)
        unfold HallPredAt at hnotH; push Not at hnotH
        obtain ⟨Sa, hSa_sub, hSa_viol⟩ := hnotH
        have hdom := allD_sink_domination (by omega) D hmin a c Y (Finset.disjoint_left.mp hSv_disj_Y hcS) (by omega) hIa
          (fun y hy => D.antisymm y c (hY_dom c hcS y hy)) Sa hSa_sub hSa_viol
        by_cases hcSa : c ∈ Sa
        · have hb_mem : b ∈ D.inNbrs c \ D.inNbrs a := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, by
              rw [hIa, Finset.mem_insert]; push Not
              exact ⟨hbc_ne, Finset.disjoint_left.mp hSv_disj_Y hbS⟩⟩
          have h6 := (hdom.2 hcSa).2 ⟨b, hb_mem, fun y hy => D.antisymm y b (hY_dom b hbS y hy)⟩
          have hle := Finset.card_le_card hSa_sub; rw [(hSv_all1 a haS).2] at hle; omega
        · have h5 := hdom.1 hcSa
          have hle := Finset.card_le_card hSa_sub; rw [(hSv_all1 a haS).2] at hle; omega
      · -- No `d⁻ = 4` vertex has a size-3 violator → every `d⁻ = 4` vertex fails at size 4 → `|B_2⁻| ≤ 7`!
        obtain ⟨v, hv, hball⟩ := minInDeg_le4_reverse_snc hn hd D hmin hex
        have hnotH := hall v hv
        unfold HallPredAt at hnotH; push Not at hnotH
        obtain ⟨S, hS_sub, hS_viol⟩ := hnotH
        have hge3 := hallViolator_card_ge3 D hmin v hv S hS_sub hS_viol
        have hle4 := Finset.card_le_card hS_sub
        have hS4 : S.card = 4 := by
          by_contra hne
          exact hex3 ⟨v, by omega, S, hS_sub, by omega, by omega⟩
        have hSeq : S = D.inNbrs v := Finset.eq_of_subset_of_card_le hS_sub (by omega)
        rw [hSeq] at hS_viol; rw [kInBall2_card_eq] at hball; omega

private lemma m41_not_cycle2 {n : ℕ} (D : OrientedDigraph n) : ¬D.hasDirectedCycleLe 2 := by
  rintro ⟨r, hr1, hr2, v, hw⟩
  have h12 : r = 1 ∨ r = 2 := by omega
  rcases h12 with rfl | rfl
  · obtain ⟨u, hvu, h⟩ := hw; subst h; rw [D.irrefl] at hvu; cases hvu
  · obtain ⟨u, hvu, w, huw, h⟩ := hw; subst h; rw [D.antisymm w u hvu] at huw; cases huw

private lemma m41_hasWalk_snoc {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (a b c : Fin n), D.hasWalk t a b → D.adj b c = true → D.hasWalk (t + 1) a c
  | 0, a, b, c, hab, hbc => by
      change a = b at hab; subst hab
      exact ⟨c, hbc, rfl⟩
  | t + 1, a, b, c, ⟨z, haz, hzb⟩, hbc =>
      ⟨z, haz, m41_hasWalk_snoc D t z b c hzb hbc⟩

private lemma m41_dRegular_exists_sc_component {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hreg : D.DoublyRegular d) :
    ∃ C : Finset (Fin n), C.Nonempty ∧
      (∀ u ∈ C, ∀ w : Fin n, D.adj u w = true → w ∈ C) ∧
      (∀ u ∈ C, ∀ w : Fin n, D.adj w u = true → w ∈ C) ∧
      (inducedDigraph D (fun i : Fin C.card => (C.equivFin.symm i).1)).DoublyRegular d ∧
      (∀ a b : Fin C.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧
        (inducedDigraph D (fun i : Fin C.card => (C.equivFin.symm i).1)).hasWalk t a b) := by
  let Closed := (Finset.univ : Finset (Finset (Fin n))).filter fun S =>
    S.Nonempty ∧ ∀ u ∈ S, ∀ w : Fin n, D.adj u w = true → w ∈ S
  have hne : Closed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image Closed Finset.card hne
  obtain ⟨hCne, hCout⟩ := (Finset.mem_filter.mp hCmem).2
  -- By `d`-regularity, sum of out-degrees in `C` equals sum of in-degrees in `C`, forcing `C` to be in-closed too!
  have hCin : ∀ u ∈ C, ∀ w : Fin n, D.adj w u = true → w ∈ C := by
    have hsum_out : ∑ u ∈ C, (C.filter fun w => D.adj u w = true).card = d * C.card := by
      have heq : ∀ u ∈ C, (C.filter fun w => D.adj u w = true) = D.outNbrs u := fun u hu => by
        ext w; simp only [Finset.mem_filter, OrientedDigraph.outNbrs, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hCout u hu w h, h⟩⟩
      rw [Finset.sum_congr rfl fun u hu => congrArg Finset.card (heq u hu)]
      rw [Finset.sum_congr rfl fun u _ => m41_outCard_reg hreg u, Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ u ∈ C, (C.filter fun w => D.adj u w = true).card =
        ∑ u ∈ C, (C.filter fun w => D.adj w u = true).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hsum_in_le : ∀ u ∈ C, (C.filter fun w => D.adj w u = true).card ≤ d := fun u _ => by
      have hsub : C.filter (fun w => D.adj w u = true) ⊆ D.inNbrs u := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      exact (Finset.card_le_card hsub).trans (by rw [m41_inCard_reg hreg u])
    intro u hu w hwu
    have hfull : (C.filter fun z => D.adj z u = true).card = d := by
      by_contra hlt
      have hle : (C.filter fun z => D.adj z u = true).card + 1 ≤ d := by have := hsum_in_le u hu; omega
      have htot : ∑ x ∈ C, (C.filter fun z => D.adj z x = true).card + 1 ≤ d * C.card := by
        rw [← Finset.add_sum_erase C _ hu]
        have hrest : ∑ x ∈ C.erase u, (C.filter fun z => D.adj z x = true).card ≤ ∑ _x ∈ C.erase u, d :=
          Finset.sum_le_sum fun x hx => hsum_in_le x (Finset.mem_of_mem_erase hx)
        rw [Finset.sum_const, Finset.card_erase_of_mem hu, smul_eq_mul] at hrest
        have hpos : 1 ≤ C.card := hCne.card_pos
        have hmul : (C.card - 1) * d + d = d * C.card := by
          rw [mul_comm (C.card - 1) d, ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        omega
      omega
    have heq : C.filter (fun z => D.adj z u = true) = D.inNbrs u :=
      Finset.eq_of_subset_of_card_le (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩)
        (by rw [m41_inCard_reg hreg u, hfull])
    have hwI : w ∈ D.inNbrs u := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩
    rw [← heq] at hwI; exact (Finset.mem_filter.mp hwI).1
  let eC : Fin C.card ≃ C := C.equivFin.symm
  let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).1)
  have hGreg : G.DoublyRegular d := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change (G.outNbrs i).card = d
      have hbij : (G.outNbrs i).card = (D.outNbrs (eC i).1).card :=
        Finset.card_bij (fun j _ => (eC j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => eC.injective (Subtype.ext h))
          (fun w hw => ⟨eC.symm ⟨w, hCout (eC i).1 (eC i).2 w (Finset.mem_filter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eC i).1 (eC (eC.symm ⟨w, _⟩)).1 = true
              rw [eC.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
            by rw [eC.apply_symm_apply]⟩)
      rw [hbij, m41_outCard_reg hreg (eC i).1]
    · change (G.inNbrs i).card = d
      have hbij : (G.inNbrs i).card = (D.inNbrs (eC i).1).card :=
        Finset.card_bij (fun j _ => (eC j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => eC.injective (Subtype.ext h))
          (fun w hw => ⟨eC.symm ⟨w, hCin (eC i).1 (eC i).2 w (Finset.mem_filter.mp hw).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change D.adj (eC (eC.symm ⟨w, _⟩)).1 (eC i).1 = true
              rw [eC.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
            by rw [eC.apply_symm_apply]⟩)
      rw [hbij, m41_inCard_reg hreg (eC i).1]
  have hGsc : ∀ a b : Fin C.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b := by
    intro a b hab
    let R : Finset (Fin n) := C.filter fun w => ∃ t : ℕ, D.hasWalk t (eC a).1 w
    have hRsub : R ⊆ C := Finset.filter_subset _ C
    have hRne : R.Nonempty := ⟨(eC a).1, Finset.mem_filter.mpr ⟨(eC a).2, 0, rfl⟩⟩
    have hRout : ∀ u ∈ R, ∀ w : Fin n, D.adj u w = true → w ∈ R := fun u hu w huw => by
      obtain ⟨huC, t, hwt⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨hCout u huC w huw, t + 1, m41_hasWalk_snoc D t (eC a).1 u w hwt huw⟩
    have hRmem : R ∈ Closed := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRne, hRout⟩
    have hReq : R = C := Finset.eq_of_subset_of_card_le hRsub (hCmin R hRmem)
    have hbR : (eC b).1 ∈ R := hReq.symm ▸ (eC b).2
    obtain ⟨t, hwt⟩ := (Finset.mem_filter.mp hbR).2
    have ht1 : 1 ≤ t := by
      cases t with
      | zero => exact absurd (eC.injective (Subtype.ext hwt)) hab
      | succ _ => omega
    have hlift : ∀ (s : ℕ) (x y : Fin C.card), D.hasWalk s (eC x).1 (eC y).1 → G.hasWalk s x y := by
      intro s; induction s with
      | zero => intro x y h; exact eC.injective (Subtype.ext h)
      | succ s ihs =>
          intro x y ⟨z, hxz, hzy⟩
          let iz : Fin C.card := eC.symm ⟨z, hCout (eC x).1 (eC x).2 z hxz⟩
          have hiz : (eC iz).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, _⟩)
          exact ⟨iz, by change D.adj (eC x).1 (eC iz).1 = true; rwa [hiz], ihs iz y (by rwa [hiz])⟩
    exact ⟨t, ht1, hlift t a b hwt⟩
  exact ⟨C, hCne, hCout, hCin, hGreg, hGsc⟩

/-- **All-`n` `5`-Regular `QFree(2)` `HallPred` Theorem (`V59` Thm 4B–C):**
    Every finite nonempty doubly `5`-regular `OrientedDigraph n` has a vertex `v` satisfying
    `HallPredAt D v` (equivalently `τ*(ℋ_2⁻(v)) = 5`) and `10 ≤ (D.kInBall 2 v).card`!
    Breaks past `V55`'s `d = 4` ceiling! -/
theorem fiveRegular_qfree2_hallPred {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hreg : D.DoublyRegular 5) :
    ∃ v : Fin n, HallPredAt D v ∧ 10 ≤ (D.kInBall 2 v).card := by
  -- Pass to a strongly connected component `C` (still `5`-regular!).
  suffices hsc : ∀ (m : ℕ) (G : OrientedDigraph m), 0 < m → G.DoublyRegular 5 →
      (∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b) →
      ∃ v : Fin m, HallPredAt G v ∧ 10 ≤ (G.kInBall 2 v).card by
    obtain ⟨C, hCne, _, _, hGreg, hGsc⟩ := m41_dRegular_exists_sc_component hn D hreg
    let eC : Fin C.card ≃ C := C.equivFin.symm
    let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).1)
    obtain ⟨v0, hv0H, hv0B⟩ := hsc C.card G hCne.card_pos hGreg hGsc
    -- Because `G` and `D` are BOTH `5`-regular and `eC` embeds `G` into `D`, `D.inNbrs (eC i).1 = (G.inNbrs i).image eC`!
    have hIn_eq : ∀ i : Fin C.card, D.inNbrs (eC i).1 = (G.inNbrs i).image (fun j => (eC j).1) := fun i => by
      have hsub : (G.inNbrs i).image (fun j => (eC j).1) ⊆ D.inNbrs (eC i).1 := fun w hw => by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ (fun _ _ h => eC.injective (Subtype.ext h)), m41_inCard_reg hGreg i, m41_inCard_reg hreg (eC i).1])).symm
    refine ⟨(eC v0).1, fun S hS => ?_, ?_⟩
    · rw [hIn_eq v0] at hS ⊢
      let S0 : Finset (Fin C.card) := (G.inNbrs v0).filter fun j => (eC j).1 ∈ S
      have hS_eq : S = S0.image (fun j => (eC j).1) := by
        ext w; simp only [S0, Finset.mem_image, Finset.mem_filter]
        constructor
        · intro hw; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hS hw); exact ⟨j, ⟨hj, hw⟩, rfl⟩
        · rintro ⟨j, ⟨_, hw⟩, rfl⟩; exact hw
      rw [hS_eq, Finset.card_image_of_injective _ (fun _ _ h => eC.injective (Subtype.ext h))]
      have hG := hv0H S0 (Finset.filter_subset _ _)
      refine hG.trans (Finset.card_le_card_of_injOn (fun j => (eC j).1) (fun j hj => ?_)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)))
      obtain ⟨hjU, hjNot⟩ := Finset.mem_sdiff.mp hj
      obtain ⟨a, haS0, hja⟩ := Finset.mem_biUnion.mp hjU
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eC a).1,
        Finset.mem_image_of_mem _ haS0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hja).2⟩⟩, ?_⟩
      intro hm; obtain ⟨j', hj', heq⟩ := Finset.mem_image.mp hm
      exact hjNot (eC.injective (Subtype.ext heq) ▸ hj')
    · exact hv0B.trans (Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => by
        obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 2 a v0).mp (Finset.mem_filter.mp ha).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 (eC a).1 (eC v0).1).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D (fun i => (eC i).1) t a v0 hw⟩⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h)))
  -- Now assume `G` is strongly connected, `5`-regular on `m` vertices!
  intro m G hm hregG hscG
  have hmin5 : ∀ u : Fin m, 5 ≤ (G.inNbrs u).card := fun u => by rw [m41_inCard_reg hregG u]
  by_contra hall; push Not at hall
  have hfail : ∀ v : Fin m, ¬HallPredAt G v := fun v hH => by
    have h2 := (k2_hypergraph_transversal_iff_hallPred G (m41_not_cycle2 G) v).2.2 hH
    rw [m41_inCard_reg hregG v] at h2
    have hlt := hall v hH; omega
  -- **Step 1: Eliminate `|S_v| = 3`!**
  have hno3 : ∀ v : Fin m, ∀ S ⊆ G.inNbrs v, S.card = 3 → 3 ≤ (S.biUnion G.inNbrs \ G.inNbrs v).card := by
    intro v Sv hSv_sub hSv3
    by_contra hlt
    let T := Sv.biUnion G.inNbrs \ G.inNbrs v
    let Y := (G.inNbrs v \ Sv) ∪ T
    have hdisj_YT : Disjoint (G.inNbrs v \ Sv) T := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hY_le4 : Y.card ≤ 4 := by
      rw [Finset.card_union_of_disjoint hdisj_YT]
      have := Finset.card_sdiff_add_card_eq_card hSv_sub; rw [m41_inCard_reg hregG v] at this; dsimp [T] at *; omega
    have hSv_arc := oriented_arc_count_le_choose2 G Sv; rw [hSv3] at hSv_arc
    have hsplit : ∀ x ∈ Sv, (G.inNbrs x).card =
        (Sv.filter fun z => G.adj z x = true).card + (Y.filter fun z => G.adj z x = true).card := fun x hx => by
      have hdisj : Disjoint (Sv.filter fun z => G.adj z x = true) (Y.filter fun z => G.adj z x = true) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h2).1 with ha | hb
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_sdiff.mp hb).2 (hSv_sub (Finset.mem_filter.mp h1).1)
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext z
      simp only [Finset.mem_union, Finset.mem_filter, Y, T, Finset.mem_sdiff, Finset.mem_biUnion,
        OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
      exact ⟨fun hzx => if hzS : z ∈ Sv then Or.inl ⟨hzS, hzx⟩
        else if hzI : G.adj z v = true then Or.inr ⟨Or.inl ⟨hzI, hzS⟩, hzx⟩
        else Or.inr ⟨Or.inr ⟨⟨x, hx, hzx⟩, hzI⟩, hzx⟩,
        fun h => h.elim (fun k => k.2) (fun k => k.2)⟩
    have hsum15 : ∑ x ∈ Sv, (G.inNbrs x).card = 15 := by
      rw [Finset.sum_congr rfl fun x _ => m41_inCard_reg hregG x, Finset.sum_const, smul_eq_mul, hSv3]
    have hsum_eq : ∑ x ∈ Sv, (G.inNbrs x).card =
        ∑ x ∈ Sv, (Sv.filter fun z => G.adj z x = true).card +
        ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
    have hY_cap : ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card ≤ 3 * Y.card := by
      have := Finset.sum_le_sum fun x (_ : x ∈ Sv) => Finset.card_le_card (Finset.filter_subset (fun z => G.adj z x = true) Y)
      rw [Finset.sum_const, smul_eq_mul, hSv3] at this; exact this
    have hY4 : Y.card = 4 := by omega
    have hY_dom : ∀ x ∈ Sv, ∀ y ∈ Y, G.adj y x = true := fun x hx y hy => by
      have hfull : (Y.filter fun z => G.adj z x = true).card = 4 := by
        by_contra hne
        have hle3 : (Y.filter fun z => G.adj z x = true).card ≤ 3 := by
          have := Finset.card_le_card (Finset.filter_subset (fun z => G.adj z x = true) Y); omega
        have hsum_lt : ∑ w ∈ Sv, (Y.filter fun z => G.adj z w = true).card ≤ 11 := by
          rw [← Finset.add_sum_erase Sv _ hx]
          have hrest : ∑ w ∈ Sv.erase x, (Y.filter fun z => G.adj z w = true).card ≤ ∑ _w ∈ Sv.erase x, 4 :=
            Finset.sum_le_sum fun w _ => (Finset.card_le_card (Finset.filter_subset _ Y)).trans (by omega)
          rw [Finset.sum_const, Finset.card_erase_of_mem hx, hSv3, smul_eq_mul] at hrest; omega
        omega
      have heq : Y.filter (fun z => G.adj z x = true) = Y :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Y) (by omega)
      rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
    have hSv_all1 : ∀ x ∈ Sv, (Sv.filter fun z => G.adj z x = true).card = 1 := fun x hx => by
      have hsp := hsplit x hx
      have hYx : (Y.filter fun z => G.adj z x = true).card = 4 := by
        rw [Finset.filter_true_of_mem fun y hy => hY_dom x hx y hy, hY4]
      rw [m41_inCard_reg hregG x] at hsp; omega
    obtain ⟨a, haS⟩ : Sv.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by have := hSv_all1 a haS; omega : 0 < (Sv.filter fun z => G.adj z a = true).card)
    obtain ⟨hcS, hca⟩ := Finset.mem_filter.mp hc
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by have := hSv_all1 c hcS; omega : 0 < (Sv.filter fun z => G.adj z c = true).card)
    obtain ⟨hbS, hbc⟩ := Finset.mem_filter.mp hb
    have hbc_ne : b ≠ c := fun h => by rw [h, G.irrefl] at hbc; cases hbc
    have hSv_disj_Y : Disjoint Sv Y := Finset.disjoint_left.mpr fun z hzS hzY => by
      rcases Finset.mem_union.mp hzY with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hzS
      · exact (Finset.mem_sdiff.mp h2).2 (hSv_sub hzS)
    have hIa : G.inNbrs a = insert c Y := by
      have hsub : insert c Y ⊆ G.inNbrs a := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzY
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_dom a haS z hzY⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hSv_disj_Y hcS), hY4, m41_inCard_reg hregG a])).symm
    have hnotH := hfail a; unfold HallPredAt at hnotH; push Not at hnotH
    obtain ⟨Sa, hSa_sub, hSa_viol⟩ := hnotH
    have hdom := allD_sink_domination (by omega) G hmin5 a c Y (Finset.disjoint_left.mp hSv_disj_Y hcS) (by omega) hIa
      (fun y hy => G.antisymm y c (hY_dom c hcS y hy)) Sa hSa_sub hSa_viol
    by_cases hcSa : c ∈ Sa
    · have hb_mem : b ∈ G.inNbrs c \ G.inNbrs a := Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩, by
          rw [hIa, Finset.mem_insert]; push Not
          exact ⟨hbc_ne, Finset.disjoint_left.mp hSv_disj_Y hbS⟩⟩
      have h6 := (hdom.2 hcSa).2 ⟨b, hb_mem, fun y hy => G.antisymm y b (hY_dom b hbS y hy)⟩
      have hle := Finset.card_le_card hSa_sub; rw [m41_inCard_reg hregG a] at hle; omega
    · have h5 := hdom.1 hcSa
      have hSaY : Sa ⊆ Y := fun z hz => by
        have := hSa_sub hz; rw [hIa, Finset.mem_insert] at this; exact this.resolve_left (fun h => hcSa (h ▸ hz))
      have hle := Finset.card_le_card hSaY; omega
  -- **Step 2: Eliminate `|S_v| = 4`!**
  have hno4 : ∀ v : Fin m, ∀ S ⊆ G.inNbrs v, S.card = 4 → 4 ≤ (S.biUnion G.inNbrs \ G.inNbrs v).card := by
    intro v Sv hSv_sub hSv4
    by_contra hlt
    let T := Sv.biUnion G.inNbrs \ G.inNbrs v
    let Y := (G.inNbrs v \ Sv) ∪ T
    have hdisj_YT : Disjoint (G.inNbrs v \ Sv) T := Finset.disjoint_left.mpr fun z h1 h2 =>
      (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
    have hdiff1 : (G.inNbrs v \ Sv).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hSv_sub; rw [m41_inCard_reg hregG v] at this; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hdiff1
    have hwI : w ∈ G.inNbrs v := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).1
    have hwY : w ∈ Y := Finset.mem_union_left _ (hw_eq ▸ Finset.mem_singleton_self w)
    have hY_le4 : Y.card ≤ 4 := by rw [Finset.card_union_of_disjoint hdisj_YT, hdiff1]; dsimp [T] at *; omega
    have hSv_arc := oriented_arc_count_le_choose2 G Sv; rw [hSv4] at hSv_arc
    have hsplit : ∀ x ∈ Sv, (G.inNbrs x).card =
        (Sv.filter fun z => G.adj z x = true).card + (Y.filter fun z => G.adj z x = true).card := fun x hx => by
      have hdisj : Disjoint (Sv.filter fun z => G.adj z x = true) (Y.filter fun z => G.adj z x = true) :=
        Finset.disjoint_left.mpr fun z h1 h2 => by
          rcases Finset.mem_union.mp (Finset.mem_filter.mp h2).1 with ha | hb
          · exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mp h1).1
          · exact (Finset.mem_sdiff.mp hb).2 (hSv_sub (Finset.mem_filter.mp h1).1)
      rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext z
      simp only [Finset.mem_union, Finset.mem_filter, Y, T, Finset.mem_sdiff, Finset.mem_biUnion,
        OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
      exact ⟨fun hzx => if hzS : z ∈ Sv then Or.inl ⟨hzS, hzx⟩
        else if hzI : G.adj z v = true then Or.inr ⟨Or.inl ⟨hzI, hzS⟩, hzx⟩
        else Or.inr ⟨Or.inr ⟨⟨x, hx, hzx⟩, hzI⟩, hzx⟩,
        fun h => h.elim (fun k => k.2) (fun k => k.2)⟩
    have hsum20 : ∑ x ∈ Sv, (G.inNbrs x).card = 20 := by
      rw [Finset.sum_congr rfl fun x _ => m41_inCard_reg hregG x, Finset.sum_const, smul_eq_mul, hSv4]
    have hsum_eq : ∑ x ∈ Sv, (G.inNbrs x).card =
        ∑ x ∈ Sv, (Sv.filter fun z => G.adj z x = true).card +
        ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl hsplit
    have hY_cap : ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card ≤ 4 * Y.card := by
      have := Finset.sum_le_sum fun x (_ : x ∈ Sv) => Finset.card_le_card (Finset.filter_subset (fun z => G.adj z x = true) Y)
      rw [Finset.sum_const, smul_eq_mul, hSv4] at this; exact this
    have hY4 : Y.card = 4 := by omega
    have heYS_ge14 : 14 ≤ ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card := by omega
    -- Out-degree count from `Y`: `e(Y, Y) + e(Y, Sv) + 1 ≤ 20 → e(Y, Y) ≤ 5`!
    have hSv_disj_Y : Disjoint Sv Y := Finset.disjoint_left.mpr fun z hzS hzY => by
      rcases Finset.mem_union.mp hzY with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hzS
      · exact (Finset.mem_sdiff.mp h2).2 (hSv_sub hzS)
    have hv_not_Sv : v ∉ Sv := fun hm => by
      have := (Finset.mem_filter.mp (hSv_sub hm)).2; rw [G.irrefl] at this; cases this
    have hv_not_Y : v ∉ Y := fun hm => by
      rcases Finset.mem_union.mp hm with h1 | h2
      · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2; rw [G.irrefl] at this; cases this
      · obtain ⟨x, hxS, hvx⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp h2).1
        have hxv := (Finset.mem_filter.mp (hSv_sub hxS)).2
        have hvx' := (Finset.mem_filter.mp hvx).2
        rw [G.antisymm x v hxv] at hvx'; cases hvx'
    have heYY_le5 : ∑ y ∈ Y, (Y.filter fun z => G.adj z y = true).card ≤ 5 := by
      have hswap1 : ∑ y ∈ Y, (Y.filter fun z => G.adj z y = true).card =
          ∑ y ∈ Y, (Y.filter fun z => G.adj y z = true).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hswap2 : ∑ x ∈ Sv, (Y.filter fun z => G.adj z x = true).card =
          ∑ y ∈ Y, (Sv.filter fun x => G.adj y x = true).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hpt : ∀ y ∈ Y, (Y.filter fun z => G.adj y z = true).card +
          (Sv.filter fun x => G.adj y x = true).card + (if y = w then 1 else 0) ≤ 5 := fun y hy => by
        have h1 : Disjoint (Y.filter fun z => G.adj y z = true) (Sv.filter fun x => G.adj y x = true) :=
          hSv_disj_Y.symm.mono (Finset.filter_subset _ Y) (Finset.filter_subset _ Sv)
        have hsub : (Y.filter fun z => G.adj y z = true) ∪ (Sv.filter fun x => G.adj y x = true) ⊆
            if y = w then (G.outNbrs y).erase v else G.outNbrs y := by
          intro z hz
          have hyz : G.adj y z = true := by
            rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).2
          have hz_ne_v : z ≠ v := fun h => by
            rcases Finset.mem_union.mp hz with h' | h'
            · exact hv_not_Y (h ▸ (Finset.mem_filter.mp h').1)
            · exact hv_not_Sv (h ▸ (Finset.mem_filter.mp h').1)
          split_ifs
          · exact Finset.mem_erase.mpr ⟨hz_ne_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyz⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint h1] at hc
        split_ifs at hc with hyw
        · subst hyw
          have hvO : v ∈ G.outNbrs y := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hwI).2⟩
          simp only [↓reduceIte]
          rw [Finset.card_erase_of_mem hvO, m41_outCard_reg hregG y] at hc; omega
        · simp only [hyw, ↓reduceIte]
          rw [m41_outCard_reg hregG y] at hc; omega
      have hsum := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hwY, ↓reduceIte, Finset.sum_const, smul_eq_mul, hY4] at hsum
      omega
    -- Apply `fourVertex_minInDeg_ge1_arc` on `Sv`!
    have hSv_min1 : ∀ x ∈ Sv, 1 ≤ (Sv.filter fun z => G.adj z x = true).card := fun x hx => by
      have hsp := hsplit x hx; rw [m41_inCard_reg hregG x] at hsp
      have := Finset.card_le_card (Finset.filter_subset (fun z => G.adj z x = true) Y); omega
    obtain ⟨c, hcS, a, haS, hca, ha1, hc1⟩ := fourVertex_minInDeg_ge1_arc G Sv hSv4 hSv_min1
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (Sv.filter fun z => G.adj z c = true).card)
    obtain ⟨hpS, hpc⟩ := Finset.mem_filter.mp hp
    have hpc_ne : p ≠ c := fun h => by rw [h, G.irrefl] at hpc; cases hpc
    have hY_dom_a : ∀ y ∈ Y, G.adj y a = true := fun y hy => by
      have hsp := hsplit a haS; rw [m41_inCard_reg hregG a, ha1] at hsp
      have heq : Y.filter (fun z => G.adj z a = true) = Y :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Y) (by omega)
      rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
    have hY_dom_c : ∀ y ∈ Y, G.adj y c = true := fun y hy => by
      have hsp := hsplit c hcS; rw [m41_inCard_reg hregG c, hc1] at hsp
      have heq : Y.filter (fun z => G.adj z c = true) = Y :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Y) (by omega)
      rw [← heq] at hy; exact (Finset.mem_filter.mp hy).2
    have hIa : G.inNbrs a = insert c Y := by
      have hsub : insert c Y ⊆ G.inNbrs a := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hzY
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY_dom_a z hzY⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem (Finset.disjoint_left.mp hSv_disj_Y hcS), hY4, m41_inCard_reg hregG a])).symm
    have hnotH := hfail a; unfold HallPredAt at hnotH; push Not at hnotH
    obtain ⟨Sa, hSa_sub, hSa_viol⟩ := hnotH
    have hdom := allD_sink_domination (by omega) G hmin5 a c Y (Finset.disjoint_left.mp hSv_disj_Y hcS) (by omega) hIa
      (fun y hy => G.antisymm y c (hY_dom_c y hy)) Sa hSa_sub hSa_viol
    by_cases hcSa : c ∈ Sa
    · have hge4 := (hdom.2 hcSa).1
      have hle5 := Finset.card_le_card hSa_sub; rw [m41_inCard_reg hregG a] at hle5
      by_cases hSa4 : Sa.card = 4
      · -- `|Sa| = 4`, `S' = Sa \ {c} ⊆ Y` (`|S'| = 3`), `|Ta| ≤ 3` → every `y ∈ S'` has `d_Y⁻(y) ≥ 2` → `e(Y, Y) ≥ 6 > 5`!
        let S' := Sa.erase c
        let Ta := Sa.biUnion G.inNbrs \ G.inNbrs a
        have hS'Y : S' ⊆ Y := fun y hy => by
          obtain ⟨hneq, hySa⟩ := Finset.mem_erase.mp hy
          have := hSa_sub hySa; rw [hIa, Finset.mem_insert] at this; exact this.resolve_left hneq
        have hS'3 : S'.card = 3 := by rw [Finset.card_erase_of_mem hcSa]; omega
        have hy_deg2 : ∀ y ∈ S', 2 ≤ (Y.filter fun z => G.adj z y = true).card := fun y hy => by
          have hsub : G.inNbrs y ⊆ (Y.filter fun z => G.adj z y = true) ∪ Ta := fun z hz => by
            by_cases hzY : z ∈ Y
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzY, (Finset.mem_filter.mp hz).2⟩)
            · have hzc : z ≠ c := fun h => by
                have := (Finset.mem_filter.mp hz).2
                rw [h, G.antisymm y c (hY_dom_c y (hS'Y hy))] at this; cases this
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_biUnion.mpr ⟨y, Finset.mem_of_mem_erase hy, hz⟩, by rw [hIa, Finset.mem_insert]; push Not; exact ⟨hzc, hzY⟩⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [m41_inCard_reg hregG y] at hc; dsimp [Ta] at *; omega
        have h6 : 6 ≤ ∑ y ∈ Y, (Y.filter fun z => G.adj z y = true).card := by
          calc 6 = ∑ _y ∈ S', 2 := by rw [Finset.sum_const, smul_eq_mul, hS'3]
            _ ≤ ∑ y ∈ S', (Y.filter fun z => G.adj z y = true).card := Finset.sum_le_sum hy_deg2
            _ ≤ ∑ y ∈ Y, (Y.filter fun z => G.adj z y = true).card :=
                Finset.sum_le_sum_of_subset_of_nonneg hS'Y fun _ _ _ => Nat.zero_le _
        omega
      · -- `|Sa| = 5`, so `Sa = I(a) = insert c Y`, `|Ta| ≤ 4`, `p ∈ Ta` has `d_Y⁺(p) ≤ 1`, giving `20 ≤ 5 + 1 + 12 = 18`!
        have hSa5 : Sa.card = 5 := by omega
        have hSa_eq : Sa = G.inNbrs a := Finset.eq_of_subset_of_card_le hSa_sub (by rw [m41_inCard_reg hregG a, hSa5])
        let Ta := Sa.biUnion G.inNbrs \ G.inNbrs a
        have hTa_le4 : Ta.card ≤ 4 := by dsimp [Ta]; omega
        have hpTa : p ∈ Ta := Finset.mem_sdiff.mpr
          ⟨Finset.mem_biUnion.mpr ⟨c, hcSa, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩⟩,
           by rw [hIa, Finset.mem_insert]; push Not; exact ⟨hpc_ne, Finset.disjoint_left.mp hSv_disj_Y hpS⟩⟩
        have hp_Sv_le2 : (Sv.filter fun z => G.adj z p = true).card ≤ 2 := by
          have hsub : Sv.filter (fun z => G.adj z p = true) ⊆ (Sv.erase p).erase c := fun z hz => by
            have hzp := (Finset.mem_filter.mp hz).2
            refine Finset.mem_erase.mpr ⟨(fun hzc => by rw [hzc, G.antisymm p c hpc] at hzp; cases hzp),
              Finset.mem_erase.mpr ⟨(fun hzp' => by rw [hzp', G.irrefl] at hzp; cases hzp), (Finset.mem_filter.mp hz).1⟩⟩
          exact (Finset.card_le_card hsub).trans (by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hpc_ne, hcS⟩),
              Finset.card_erase_of_mem hpS, hSv4])
        have hp_Y_ge3 : 3 ≤ (Y.filter fun z => G.adj z p = true).card := by
          have hsp := hsplit p hpS; rw [m41_inCard_reg hregG p] at hsp; omega
        have hp_Yout_le1 : (Y.filter fun y => G.adj p y = true).card ≤ 1 := by
          have hdisj : Disjoint (Y.filter fun z => G.adj z p = true) (Y.filter fun y => G.adj p y = true) :=
            Finset.disjoint_left.mpr fun z h1 h2 => by
              have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
              rw [G.antisymm z p h1'] at h2'; cases h2'
          have hc := Finset.card_le_card (Finset.union_subset
            (Finset.filter_subset (fun z => G.adj z p = true) Y)
            (Finset.filter_subset (fun y => G.adj p y = true) Y))
          rw [Finset.card_union_of_disjoint hdisj, hY4] at hc; omega
        have hY_sum : ∑ y ∈ Y, (G.inNbrs y).card ≤
            ∑ y ∈ Y, (Y.filter fun z => G.adj z y = true).card +
            (Y.filter fun y => G.adj p y = true).card +
            ∑ y ∈ Y, ((Ta.erase p).filter fun z => G.adj z y = true).card := by
          have hp_sum : (Y.filter fun y => G.adj p y = true).card =
              ∑ y ∈ Y, (if G.adj p y = true then 1 else 0) := by rw [Finset.card_filter]
          rw [hp_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun y hy => ?_
          have hsub : G.inNbrs y ⊆ (Y.filter fun z => G.adj z y = true) ∪
              (if G.adj p y = true then {p} else ∅) ∪ ((Ta.erase p).filter fun z => G.adj z y = true) := fun z hz => by
            have hzy := (Finset.mem_filter.mp hz).2
            by_cases hzY : z ∈ Y
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hzY, hzy⟩))
            · by_cases hzp : z = p
              · subst hzp; simp only [hzy, ↓reduceIte]
                exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self z))
              · have hzc : z ≠ c := fun h => by rw [h, G.antisymm y c (hY_dom_c y hy)] at hzy; cases hzy
                have hzTa : z ∈ Ta := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_biUnion.mpr ⟨y, hSa_eq ▸ (hIa ▸ Finset.mem_insert_of_mem hy), hz⟩,
                   by rw [hIa, Finset.mem_insert]; push Not; exact ⟨hzc, hzY⟩⟩
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzp, hzTa⟩, hzy⟩)
          have hc := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have hite : (if G.adj p y = true then ({p} : Finset (Fin m)) else ∅).card =
              if G.adj p y = true then 1 else 0 := by split_ifs <;> simp
          rwa [hite] at hc
        have h20 : ∑ y ∈ Y, (G.inNbrs y).card = 20 := by
          rw [Finset.sum_congr rfl fun y _ => m41_inCard_reg hregG y, Finset.sum_const, smul_eq_mul, hY4]
        have hTa_rest : ∑ y ∈ Y, ((Ta.erase p).filter fun z => G.adj z y = true).card ≤ 12 := by
          have := Finset.sum_le_sum fun y (_ : y ∈ Y) =>
            (Finset.card_le_card (Finset.filter_subset (fun z => G.adj z y = true) (Ta.erase p))).trans
              (by rw [Finset.card_erase_of_mem hpTa]; omega : (Ta.erase p).card ≤ 3)
          rw [Finset.sum_const, smul_eq_mul, hY4] at this; exact this
        omega
    · have h5 := hdom.1 hcSa
      have hSaY : Sa ⊆ Y := fun z hz => by
        have := hSa_sub hz; rw [hIa, Finset.mem_insert] at this; exact this.resolve_left (fun h => hcSa (h ▸ hz))
      have hle := Finset.card_le_card hSaY; omega
  -- **Step 3: Every `v` has `|B_2⁻(v)| ≤ 9`! Use global minimum reverse cut `1 ≤ κ⁻ ≤ 4`!**
  have hB2_le9 : ∀ v : Fin m, (G.kInBall 2 v).card ≤ 9 := fun v => by
    have hnotH := hfail v; unfold HallPredAt at hnotH; push Not at hnotH
    obtain ⟨S, hS_sub, hS_viol⟩ := hnotH
    have hge3 := hallViolator_card_ge3 G hmin5 v (m41_inCard_reg hregG v) S hS_sub hS_viol
    have hle5 := Finset.card_le_card hS_sub; rw [m41_inCard_reg hregG v] at hle5
    have hS5 : S.card = 5 := by
      by_contra hne
      have h34 : S.card = 3 ∨ S.card = 4 := by omega
      rcases h34 with h3 | h4
      · have := hno3 v S hS_sub h3; omega
      · have := hno4 v S hS_sub h4; omega
    have hSeq : S = G.inNbrs v := Finset.eq_of_subset_of_card_le hS_sub (by rw [m41_inCard_reg hregG v, hS5])
    rw [hSeq] at hS_viol; rw [kInBall2_card_eq, m41_inCard_reg hregG v] at *; omega
  -- `m ≥ 11` since `|I(v)| = |O(v)| = 5` disjoint from `{v}`!
  have hm11 : 11 ≤ m := by
    let v0 : Fin m := ⟨0, hm⟩
    have hdisj : Disjoint (G.outNbrs v0) (G.inNbrs v0) := Finset.disjoint_left.mpr fun u h1 h2 => by
      have h1' := (Finset.mem_filter.mp h1).2; have h2' := (Finset.mem_filter.mp h2).2
      rw [G.antisymm v0 u h1'] at h2'; cases h2'
    have hv_not : v0 ∉ G.outNbrs v0 ∪ G.inNbrs v0 := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2 <;>
        [have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2] <;>
        rw [G.irrefl] at this <;> cases this
    have hc := Finset.card_le_univ (insert v0 (G.outNbrs v0 ∪ G.inNbrs v0))
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
      m41_outCard_reg hregG v0, m41_inCard_reg hregG v0, Fintype.card_fin] at hc; exact hc
  -- Reverse fragments `A`: nonempty with nonempty exterior `Finset.univ \ (A ∪ revBdry G A)`.
  let RevFrags := (Finset.univ : Finset (Finset (Fin m))).filter fun A =>
    A.Nonempty ∧ (Finset.univ \ (A ∪ revBdry G A)).Nonempty
  have hRF_ne : RevFrags.Nonempty := by
    let v0 : Fin m := ⟨0, hm⟩
    let F := insert v0 (G.inNbrs v0)
    have hF_clos : F ∪ revBdry G F = insert v0 (G.kInBall 2 v0) := by
      ext u; simp only [F, revBdry, kInBall2_eq_union, Finset.mem_union, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ((rfl | huI) | ⟨⟨x, rfl | hxI, hux⟩, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl huI)
        · exact Or.inr (Or.inl hux)
        · exact Or.inr (Or.inr ⟨x, hxI, hux⟩)
      · rintro (rfl | huI | ⟨x, hxI, hux⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr huI)
        · by_cases hmem : u = v0 ∨ u ∈ G.inNbrs v0
          · exact Or.inl hmem
          · exact Or.inr ⟨⟨x, Or.inr hxI, hux⟩, by simpa using hmem⟩
    have hcard_lt : (F ∪ revBdry G F).card < m := by
      rw [hF_clos]
      exact (Finset.card_insert_le v0 (G.kInBall 2 v0)).trans_lt (by have := hB2_le9 v0; omega)
    have hex_ext : (Finset.univ \ (F ∪ revBdry G F)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v0, Finset.mem_insert_self _ _⟩, hex_ext⟩⟩
  obtain ⟨A, hA_mem, hA_min⟩ := Finset.exists_min_image RevFrags (fun X => (revBdry G X).card) hRF_ne
  obtain ⟨hA_ne, hT_ne⟩ := (Finset.mem_filter.mp hA_mem).2
  let Cneg := revBdry G A
  let Tneg := Finset.univ \ (A ∪ Cneg)
  let κ := Cneg.card
  have hκ_le4 : κ ≤ 4 := by
    let v0 : Fin m := ⟨0, hm⟩
    let F := insert v0 (G.inNbrs v0)
    have hF_clos : F ∪ revBdry G F = insert v0 (G.kInBall 2 v0) := by
      ext u; simp only [F, revBdry, kInBall2_eq_union, Finset.mem_union, Finset.mem_insert,
        Finset.mem_sdiff, Finset.mem_biUnion]
      constructor
      · rintro ((rfl | huI) | ⟨⟨x, rfl | hxI, hux⟩, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl huI)
        · exact Or.inr (Or.inl hux)
        · exact Or.inr (Or.inr ⟨x, hxI, hux⟩)
      · rintro (rfl | huI | ⟨x, hxI, hux⟩)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr huI)
        · by_cases hmem : u = v0 ∨ u ∈ G.inNbrs v0
          · exact Or.inl hmem
          · exact Or.inr ⟨⟨x, Or.inr hxI, hux⟩, by simpa using hmem⟩
    have hF_in : F ∈ RevFrags := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v0, Finset.mem_insert_self _ _⟩, ?_⟩
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hF_clos]
      have := Finset.card_insert_le v0 (G.kInBall 2 v0); have := hB2_le9 v0; omega
    have hle := hA_min F hF_in
    have hF_bdry : revBdry G F ⊆ (G.inNbrs v0).biUnion G.inNbrs \ G.inNbrs v0 := fun u hu => by
      obtain ⟨huU, huF⟩ := Finset.mem_sdiff.mp hu
      obtain ⟨x, hxF, hux⟩ := Finset.mem_biUnion.mp huU
      rcases Finset.mem_insert.mp hxF with rfl | hxI
      · exact absurd (Finset.mem_insert_of_mem hux) huF
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxI, hux⟩, fun h => huF (Finset.mem_insert_of_mem h)⟩
    have hcb := Finset.card_le_card hF_bdry
    have hB9 := hB2_le9 v0; rw [kInBall2_card_eq, m41_inCard_reg hregG v0] at hB9
    exact hle.trans (hcb.trans (by omega))
  -- `e(Tneg, A) = 0`, so `5 * |Tneg| = e(Tneg, Tneg) + e(Tneg, Cneg) ≤ |Tneg|*(|Tneg|-1)/2 + κ*|Tneg|` → `|Tneg| + 2κ ≥ 11`!
  have hT_noA : ∀ t ∈ Tneg, ∀ a ∈ A, G.adj t a = false := fun t ht a ha => by
    by_contra h
    have hta : G.adj t a = true := by cases h1 : G.adj t a <;> simp_all
    have htNot := (Finset.mem_sdiff.mp ht).2
    have htNotA : t ∉ A := fun h1 => htNot (Finset.mem_union_left _ h1)
    exact htNot (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
      ⟨Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hta⟩⟩, htNotA⟩))
  have hT_ge : 11 ≤ Tneg.card + 2 * κ := by
    have hsum : ∑ t ∈ Tneg, (G.outNbrs t).card ≤
        ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj t z = true).card +
        ∑ t ∈ Tneg, (Cneg.filter fun z => G.adj t z = true).card := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht => ?_
      have hsub : G.outNbrs t ⊆ (Tneg.filter fun z => G.adj t z = true) ∪ (Cneg.filter fun z => G.adj t z = true) := fun z hz => by
        have htz := (Finset.mem_filter.mp hz).2
        by_cases hzA : z ∈ A
        · rw [hT_noA t ht z hzA] at htz; cases htz
        · by_cases hzC : z ∈ Cneg
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, htz⟩)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzA, hzC]⟩, htz⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h5T : ∑ t ∈ Tneg, (G.outNbrs t).card = 5 * Tneg.card := by
      rw [Finset.sum_congr rfl fun t _ => m41_outCard_reg hregG t, Finset.sum_const, smul_eq_mul, mul_comm]
    have hswap : ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj t z = true).card =
        ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj z t = true).card := by
      simp only [Finset.card_filter]; exact Finset.sum_comm
    have hT_arc := oriented_arc_count_le_choose2 G Tneg
    have hC_cap : ∑ t ∈ Tneg, (Cneg.filter fun z => G.adj t z = true).card ≤ Tneg.card * κ := by
      have := Finset.sum_le_sum fun t (_ : t ∈ Tneg) => Finset.card_le_card (Finset.filter_subset (fun z => G.adj t z = true) Cneg)
      rw [Finset.sum_const, smul_eq_mul] at this; exact this
    have hTpos : 0 < Tneg.card := hT_ne.card_pos
    have hmul : Tneg.card * 10 ≤ Tneg.card * (Tneg.card - 1 + 2 * κ) := by
      rw [Nat.mul_add]
      have h2 : Tneg.card * (2 * κ) = 2 * (Tneg.card * κ) := by ring
      omega
    have h10 := Nat.le_of_mul_le_mul_left hmul hTpos
    omega
  -- Induced digraph `H := G[A]` has `f(u) = |I_G(u) ∩ Cneg|`, `fmax ≥ 1` (by SC), so `δ⁻(H) = 5 - fmax ≤ 4`!
  let eA : Fin A.card ≃ A := A.equivFin.symm
  let H : OrientedDigraph A.card := inducedDigraph G (fun i => (eA i).1)
  have hH_in_eq : ∀ i : Fin A.card, (H.inNbrs i).card + (Cneg.filter fun c => G.adj c (eA i).1 = true).card = 5 := fun i => by
    have h1 : (H.inNbrs i).card = (A.filter fun z => G.adj z (eA i).1 = true).card := by
      refine Finset.card_bij (fun j _ => (eA j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨(eA j).2, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eA.injective (Subtype.ext h))
        (fun w hw => ⟨eA.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change G.adj (eA (eA.symm ⟨w, _⟩)).1 (eA i).1 = true
            rw [eA.apply_symm_apply]; exact (Finset.mem_filter.mp hw).2⟩,
          by rw [eA.apply_symm_apply]⟩)
    have hdisj : Disjoint (A.filter fun z => G.adj z (eA i).1 = true)
        (Cneg.filter fun z => G.adj z (eA i).1 = true) :=
      Finset.disjoint_left.mpr fun z h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mp h1).1
    have hu : (A.filter fun z => G.adj z (eA i).1 = true) ∪ (Cneg.filter fun z => G.adj z (eA i).1 = true) =
        G.inNbrs (eA i).1 := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, OrientedDigraph.inNbrs, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hz
        by_cases hzA : z ∈ A
        · exact Or.inl ⟨hzA, hz⟩
        · exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨(eA i).1, (eA i).2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩, hzA⟩, hz⟩
    rw [h1, ← Finset.card_union_of_disjoint hdisj, hu, m41_inCard_reg hregG (eA i).1]
  have hCneg_ne : Cneg.Nonempty := by
    obtain ⟨a0, ha0⟩ := hA_ne; obtain ⟨t0, ht0⟩ := hT_ne
    have ht0_notA : t0 ∉ A := fun h => (Finset.mem_sdiff.mp ht0).2 (Finset.mem_union_left _ h)
    obtain ⟨t, _, hwt⟩ := hscG t0 a0 (fun h => ht0_notA (h ▸ ha0))
    have hcross : ∀ (s : ℕ) (x y : Fin m), x ∉ A → y ∈ A → G.hasWalk s x y →
        ∃ c ∉ A, ∃ a ∈ A, G.adj c a = true := by
      intro s; induction s with
      | zero => intro x y hx hy h; change x = y at h; exact absurd (h ▸ hy) hx
      | succ s ihs =>
          intro x y hx hy ⟨z, hxz, hzy⟩
          by_cases hzA : z ∈ A
          · exact ⟨x, hx, z, hzA, hxz⟩
          · exact ihs z y hzA hy hzy
    obtain ⟨c, hcA, a, haA, hca⟩ := hcross t t0 a0 ht0_notA ha0 hwt
    exact ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hca⟩⟩, hcA⟩⟩
  let degImg : Finset ℕ := (Finset.univ : Finset (Fin A.card)).image fun i => (H.inNbrs i).card
  have hdegImg_ne : degImg.Nonempty :=
    (Finset.univ_nonempty_iff.mpr (⟨⟨0, hA_ne.card_pos⟩⟩ : Nonempty (Fin A.card))).image _
  let dHmin := degImg.min' hdegImg_ne
  have hdHmin_le : ∀ i : Fin A.card, dHmin ≤ (H.inNbrs i).card := fun i =>
    Finset.min'_le degImg _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hdHmin_ex : ∃ i : Fin A.card, (H.inNbrs i).card = dHmin := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem degImg hdegImg_ne)
    exact ⟨i, hi⟩
  have hdHmin_le4 : dHmin ≤ 4 := by
    obtain ⟨c, hc⟩ := hCneg_ne
    obtain ⟨a, haA, hca⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hc).1
    let i0 : Fin A.card := eA.symm ⟨a, haA⟩
    have hi0_eq : (eA i0).1 = a := congrArg Subtype.val (eA.apply_symm_apply ⟨a, haA⟩)
    have hpos : 1 ≤ (Cneg.filter fun z => G.adj z (eA i0).1 = true).card :=
      Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, by rw [hi0_eq]; exact (Finset.mem_filter.mp hca).2⟩⟩
    have h5 := hH_in_eq i0; have hle := hdHmin_le i0; omega
  obtain ⟨uStar, huStar_deg, huStar_ball⟩ :=
    minInDeg_le4_reverse_snc hA_ne.card_pos hdHmin_le4 H hdHmin_le hdHmin_ex
  let u := (eA uStar).1
  let R := Cneg.filter fun c => G.adj c u = true
  let f := R.card
  have hf_eq : dHmin + f = 5 := by have := hH_in_eq uStar; dsimp [f, R, u]; omega
  have hf_le_κ : f ≤ κ := Finset.card_le_card (Finset.filter_subset _ Cneg)
  -- Subcase 1: `f ≤ Tneg.card`!
  by_cases hfT : f ≤ Tneg.card
  · let Qset := G.kInBall 2 u ∩ Tneg
    have hq_ge_f : f ≤ Qset.card := by
      by_contra hlt
      let A' := A ∪ R
      have hA'_ne : A'.Nonempty := hA_ne.mono Finset.subset_union_left
      have hbdry_sub : revBdry G A' ⊆ (Cneg \ R) ∪ Qset := fun z hz => by
        obtain ⟨hzU, hzNotA'⟩ := Finset.mem_sdiff.mp hz
        obtain ⟨x, hxA', hzx⟩ := Finset.mem_biUnion.mp hzU
        have hzNotA : z ∉ A := fun h => hzNotA' (Finset.mem_union_left _ h)
        have hzNotR : z ∉ R := fun h => hzNotA' (Finset.mem_union_right _ h)
        rcases Finset.mem_union.mp hxA' with hxA | hxR
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxA, hzx⟩, hzNotA⟩, hzNotR⟩)
        · by_cases hzC : z ∈ Cneg
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hzC, hzNotR⟩)
          · have hzT : z ∈ Tneg := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzNotA, hzC]⟩
            have hxu : G.adj x u = true := (Finset.mem_filter.mp hxR).2
            have hzB2 : z ∈ G.kInBall 2 u := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 2 z u).mpr ⟨2, by omega, le_rfl, ⟨x, (Finset.mem_filter.mp hzx).2, u, hxu, rfl⟩⟩⟩
            exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzB2, hzT⟩)
      have hT_ext : (Finset.univ \ (A' ∪ revBdry G A')).Nonempty := by
        have hsub : Tneg \ Qset ⊆ Finset.univ \ (A' ∪ revBdry G A') := fun t ht => by
          obtain ⟨htT, htNotQ⟩ := Finset.mem_sdiff.mp ht
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
          rcases Finset.mem_union.mp hm with hA' | hB'
          · rcases Finset.mem_union.mp hA' with hA | hR
            · exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_left _ hA)
            · exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_right _ (Finset.mem_filter.mp hR).1)
          · rcases Finset.mem_union.mp (hbdry_sub hB') with hCR | hQ
            · exact (Finset.mem_sdiff.mp htT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hCR).1)
            · exact htNotQ hQ
        have hpos : 0 < (Tneg \ Qset).card := by
          have := Finset.card_sdiff_add_card_inter Tneg Qset
          have hle := Finset.card_le_card (Finset.inter_subset_right (s₁ := Tneg) (s₂ := Qset)); omega
        exact (Finset.card_pos.mp hpos).mono hsub
      have hmin_le := hA_min A' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA'_ne, hT_ext⟩)
      have hcb := (Finset.card_le_card hbdry_sub).trans (Finset.card_union_le _ _)
      have hCR := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun c => G.adj c u = true) Cneg)
      dsimp [f, R, κ, Cneg] at hlt hCR hcb hmin_le ⊢; omega
    -- Disjoint pieces inside `G.kInBall 2 u`: `H.kInBall 2 uStar` (in `A`), `R` (in `Cneg`), `Qset` (in `Tneg`)!
    let BA := (H.kInBall 2 uStar).image (fun i => (eA i).1)
    have hBA_sub_B2 : BA ⊆ G.kInBall 2 u := fun w hw => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨t, h1, h2, hw'⟩ := (H.cumBall_eq_true_iff 2 i uStar).mp (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.cumBall_eq_true_iff 2 (eA i).1 u).mpr ⟨t, h1, h2, inducedDigraph_hasWalk G (fun j => (eA j).1) t i uStar hw'⟩⟩
    have hR_sub_B2 : R ⊆ G.kInBall 2 u := fun c hc =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.cumBall_eq_true_iff 2 c u).mpr ⟨1, le_rfl, by omega, ⟨u, (Finset.mem_filter.mp hc).2, rfl⟩⟩⟩
    have hBA_A : BA ⊆ A := fun w hw => by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw; exact (eA i).2
    have hdisj1 : Disjoint BA R := Finset.disjoint_left.mpr fun w h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (hBA_A h1)
    have hdisj2 : Disjoint (BA ∪ R) Qset := Finset.disjoint_left.mpr fun w h1 h2 => by
      have hwT := (Finset.mem_inter.mp h2).2
      rcases Finset.mem_union.mp h1 with hBA | hR
      · exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_union_left _ (hBA_A hBA))
      · exact (Finset.mem_sdiff.mp hwT).2 (Finset.mem_union_right _ (Finset.mem_filter.mp hR).1)
    have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hBA_sub_B2 hR_sub_B2)
      (Finset.inter_subset_left : Qset ⊆ G.kInBall 2 u))
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
      Finset.card_image_of_injective _ (fun _ _ h => eA.injective (Subtype.ext h))] at hc
    have h9 := hB2_le9 u
    omega
  · -- Subcase 2: `f > Tneg.card`! Forced `κ = 4, Tneg.card = 3, f = 4`!
    have hκ4 : κ = 4 := by omega
    have hT3 : Tneg.card = 3 := by omega
    have hf4 : f = 4 := by omega
    -- `Tneg` dominates `Cneg`: `15 = e(Tneg, Tneg) + e(Tneg, Cneg) ≤ 3 + 12 = 15`!
    have hT_dom_C : ∀ t ∈ Tneg, ∀ c ∈ Cneg, G.adj t c = true := by
      have hsum : ∑ t ∈ Tneg, (G.outNbrs t).card ≤
          ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj t z = true).card +
          ∑ t ∈ Tneg, (Cneg.filter fun z => G.adj t z = true).card := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t ht => ?_
        have hsub : G.outNbrs t ⊆ (Tneg.filter fun z => G.adj t z = true) ∪ (Cneg.filter fun z => G.adj t z = true) := fun z hz => by
          have htz := (Finset.mem_filter.mp hz).2
          by_cases hzA : z ∈ A
          · rw [hT_noA t ht z hzA] at htz; cases htz
          · by_cases hzC : z ∈ Cneg
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, htz⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzA, hzC]⟩, htz⟩)
        exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h5T : ∑ t ∈ Tneg, (G.outNbrs t).card = 15 := by
        rw [Finset.sum_congr rfl fun t _ => m41_outCard_reg hregG t, Finset.sum_const, smul_eq_mul, hT3]
      have hswap : ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj t z = true).card =
          ∑ t ∈ Tneg, (Tneg.filter fun z => G.adj z t = true).card := by
        simp only [Finset.card_filter]; exact Finset.sum_comm
      have hT_arc := oriented_arc_count_le_choose2 G Tneg; rw [hT3] at hT_arc
      intro t ht c hc
      have hfull : (Cneg.filter fun z => G.adj t z = true).card = 4 := by
        by_contra hne
        have hle3 : (Cneg.filter fun z => G.adj t z = true).card ≤ 3 := by
          have := Finset.card_le_card (Finset.filter_subset (fun z => G.adj t z = true) Cneg); omega
        have hsum_lt : ∑ w ∈ Tneg, (Cneg.filter fun z => G.adj w z = true).card ≤ 11 := by
          rw [← Finset.add_sum_erase Tneg _ ht]
          have hrest : ∑ w ∈ Tneg.erase t, (Cneg.filter fun z => G.adj w z = true).card ≤ ∑ _w ∈ Tneg.erase t, 4 :=
            Finset.sum_le_sum fun w _ => (Finset.card_le_card (Finset.filter_subset _ Cneg)).trans (by omega)
          rw [Finset.sum_const, Finset.card_erase_of_mem ht, hT3, smul_eq_mul] at hrest; omega
        omega
      have heq : Cneg.filter (fun z => G.adj t z = true) = Cneg :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Cneg) (by omega)
      rw [← heq] at hc; exact (Finset.mem_filter.mp hc).2
    -- `Q := {z ∈ A : Cneg ⊆ G.inNbrs z}` contains `u`!
    let Q := A.filter fun z => Cneg ⊆ G.inNbrs z
    have hu_Q : u ∈ Q := by
      have hR_eq : R = Cneg := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Cneg) (by omega)
      exact Finset.mem_filter.mpr ⟨(eA uStar).2, fun c hc =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (by rw [← hR_eq] at hc; exact (Finset.mem_filter.mp hc).2)⟩⟩
    -- Every `x ∈ Q` has a unique `π(x) ∈ A` with `π(x) → x`, and `π(x) ∈ Q`, and `I_G(Cneg) ∩ A ⊆ Q`!
    have hQ_step : ∀ x ∈ Q, ∃ y ∈ A, G.adj y x = true ∧ y ∈ Q ∧
        (A.filter fun z => ∃ c ∈ Cneg, G.adj z c = true) ⊆ Q := by
      intro x hxQ
      have hxA : x ∈ A := (Finset.mem_filter.mp hxQ).1
      have hCsub : Cneg ⊆ G.inNbrs x := (Finset.mem_filter.mp hxQ).2
      have hx_A1 : (A.filter fun z => G.adj z x = true).card = 1 := by
        let ix : Fin A.card := eA.symm ⟨x, hxA⟩
        have hix_eq : (eA ix).1 = x := congrArg Subtype.val (eA.apply_symm_apply ⟨x, hxA⟩)
        have hsp := hH_in_eq ix
        have hCx : (Cneg.filter fun c => G.adj c (eA ix).1 = true).card = 4 := by
          rw [hix_eq, Finset.filter_true_of_mem fun c hc => (Finset.mem_filter.mp (hCsub hc)).2]
          exact hκ4
        have hbij : (H.inNbrs ix).card = (A.filter fun z => G.adj z x = true).card := by
          refine Finset.card_bij (fun j _ => (eA j).1)
            (fun j hj => Finset.mem_filter.mpr ⟨(eA j).2, by rw [← hix_eq]; exact (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ _ _ h => eA.injective (Subtype.ext h))
            (fun w hw => ⟨eA.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change G.adj (eA (eA.symm ⟨w, _⟩)).1 (eA ix).1 = true
                rw [eA.apply_symm_apply, hix_eq]; exact (Finset.mem_filter.mp hw).2⟩,
              by rw [eA.apply_symm_apply]⟩)
        omega
      obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hx_A1
      have hy_mem : y ∈ A.filter (fun z => G.adj z x = true) := by rw [hy_eq]; exact Finset.mem_singleton_self y
      have hyA : y ∈ A := (Finset.mem_filter.mp hy_mem).1
      have hyx : G.adj y x = true := (Finset.mem_filter.mp hy_mem).2
      have hy_ne_x : y ≠ x := fun h => by rw [h, G.irrefl] at hyx; cases hyx
      let Lx : Finset (Fin m) := (A.filter fun z => z ≠ x ∧ z ≠ y ∧
        (G.adj z y = true ∨ ∃ c ∈ Cneg, G.adj z c = true))
      -- Disjoint pieces in `G.kInBall 2 x`: `Cneg` (4), `Tneg` (3), `{y}` (1), `Lx`!
      have hLx_le1 : Lx.card ≤ 1 := by
        have hC_sub : Cneg ⊆ G.kInBall 2 x := fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 c x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp (hCsub hc)).2, rfl⟩⟩⟩
        have hT_sub : Tneg ⊆ G.kInBall 2 x := fun t ht => by
          obtain ⟨c0, hc0⟩ := hCneg_ne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 t x).mpr ⟨2, by omega, le_rfl,
              ⟨c0, hT_dom_C t ht c0 hc0, x, (Finset.mem_filter.mp (hCsub hc0)).2, rfl⟩⟩⟩
        have hy_sub : ({y} : Finset (Fin m)) ⊆ G.kInBall 2 x := Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 y x).mpr ⟨1, le_rfl, by omega, ⟨x, hyx, rfl⟩⟩⟩)
        have hL_sub : Lx ⊆ G.kInBall 2 x := fun z hz => by
          rcases (Finset.mem_filter.mp hz).2.2.2 with hzy | ⟨c, hcC, hzc⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 2 z x).mpr ⟨2, by omega, le_rfl, ⟨y, hzy, x, hyx, rfl⟩⟩⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (G.cumBall_eq_true_iff 2 z x).mpr ⟨2, by omega, le_rfl, ⟨c, hzc, x, (Finset.mem_filter.mp (hCsub hcC)).2, rfl⟩⟩⟩
        have hdisj_CT : Disjoint Cneg Tneg := Finset.disjoint_left.mpr fun z h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
        have hdisj_y : Disjoint (Cneg ∪ Tneg) {y} := Finset.disjoint_singleton_right.mpr fun h => by
          rcases Finset.mem_union.mp h with hC | hT
          · exact (Finset.mem_sdiff.mp hC).2 hyA
          · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ hyA)
        have hdisj_L : Disjoint (Cneg ∪ Tneg ∪ {y}) Lx := Finset.disjoint_left.mpr fun z h1 h2 => by
          have hzA := (Finset.mem_filter.mp h2).1
          have hzy := (Finset.mem_filter.mp h2).2.2.1
          rcases Finset.mem_union.mp h1 with hCT | hy'
          · rcases Finset.mem_union.mp hCT with hC | hT
            · exact (Finset.mem_sdiff.mp hC).2 hzA
            · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ hzA)
          · exact hzy (Finset.mem_singleton.mp hy')
        have hC4 : Cneg.card = 4 := hκ4
        have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hC_sub hT_sub) hy_sub) hL_sub)
        rw [Finset.card_union_of_disjoint hdisj_L, Finset.card_union_of_disjoint hdisj_y,
          Finset.card_union_of_disjoint hdisj_CT, Finset.card_singleton, hC4, hT3] at hc
        have h9 := hB2_le9 x; omega
      -- Every `z ∈ A` with `z → y` lies in `Lx` (since `z ≠ y` and `z ≠ x` by `QFree(2)`!).
      have hAy_sub_Lx : (A.filter fun z => G.adj z y = true) ⊆ Lx := fun z hz => by
        obtain ⟨hzA, hzy⟩ := Finset.mem_filter.mp hz
        refine Finset.mem_filter.mpr ⟨hzA, ?_, ?_, Or.inl hzy⟩
        · intro hzx; rw [hzx, G.antisymm y x hyx] at hzy; cases hzy
        · intro hzy'; rw [hzy', G.irrefl] at hzy; cases hzy
      have hy_A_le1 : (A.filter fun z => G.adj z y = true).card ≤ 1 :=
        (Finset.card_le_card hAy_sub_Lx).trans hLx_le1
      -- Hence `y ∈ Q` and `|A.filter (· → y)| = 1`, so `Lx = A.filter (· → y)`!
      let iy : Fin A.card := eA.symm ⟨y, hyA⟩
      have hiy_eq : (eA iy).1 = y := congrArg Subtype.val (eA.apply_symm_apply ⟨y, hyA⟩)
      have hsp_y := hH_in_eq iy
      have hbij_y : (H.inNbrs iy).card = (A.filter fun z => G.adj z y = true).card := by
        refine Finset.card_bij (fun j _ => (eA j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨(eA j).2, by rw [← hiy_eq]; exact (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => eA.injective (Subtype.ext h))
          (fun w hw => ⟨eA.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G.adj (eA (eA.symm ⟨w, _⟩)).1 (eA iy).1 = true
              rw [eA.apply_symm_apply, hiy_eq]; exact (Finset.mem_filter.mp hw).2⟩,
            by rw [eA.apply_symm_apply]⟩)
      have hCy_le4 : (Cneg.filter fun c => G.adj c y = true).card ≤ 4 :=
        (Finset.card_le_card (Finset.filter_subset _ Cneg)).trans (by omega)
      have hCy_eq4 : (Cneg.filter fun c => G.adj c y = true).card = 4 := by
        rw [hiy_eq] at hsp_y; omega
      have hAy_eq1 : (A.filter fun z => G.adj z y = true).card = 1 := by
        rw [hiy_eq] at hsp_y; omega
      have hy_Q : y ∈ Q := by
        have heq : Cneg.filter (fun c => G.adj c y = true) = Cneg :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Cneg) (by omega)
        exact Finset.mem_filter.mpr ⟨hyA, fun c hc =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← heq] at hc; exact (Finset.mem_filter.mp hc).2⟩⟩
      -- Also `Lx = A.filter (· → y)` (both have size `1`!), so its unique element `w` is ALSO in `Q`!
      have hLx_eq : A.filter (fun z => G.adj z y = true) = Lx :=
        Finset.eq_of_subset_of_card_le hAy_sub_Lx (by omega)
      -- Wait: apply the same deduction to `y ∈ Q` to see that `w ∈ Q`!
      -- Even shorter: just observe `z ∈ A` with `z → c ∈ Cneg` cannot be `x` or `y` (both in `Q`!),
      -- so `z ∈ Lx = A.filter (· → y)`, so `z → y`! And by repeating the same `hLx_le1` argument on `y ∈ Q`,
      -- `z` is the unique in-neighbor of `y` in `A`, hence `z ∈ Q` — contradicting `z → c`!
      -- Let's prove `e(A, Cneg) = 0` directly right after!
      refine ⟨y, hyA, hyx, hy_Q, ?_⟩
      intro z hz
      obtain ⟨hzA, c, hcC, hzc⟩ := Finset.mem_filter.mp hz
      have hzx : z ≠ x := fun h => by
        rw [h, G.antisymm c x (Finset.mem_filter.mp (hCsub hcC)).2] at hzc; cases hzc
      have hzy : z ≠ y := fun h => by
        have hCy := (Finset.mem_filter.mp hy_Q).2 hcC
        rw [h, G.antisymm c y (Finset.mem_filter.mp hCy).2] at hzc; cases hzc
      have hzLx : z ∈ Lx := Finset.mem_filter.mpr ⟨hzA, hzx, hzy, Or.inr ⟨c, hcC, hzc⟩⟩
      have hzy_adj : G.adj z y = true := by rw [← hLx_eq] at hzLx; exact (Finset.mem_filter.mp hzLx).2
      -- Now apply the exact `y ∈ Q` step to `y`: `z` is the unique `A`-in-neighbor of `y`!
      -- Prove `z ∈ Q` directly using `Ly` on `y`:
      have hCy_sub : Cneg ⊆ G.inNbrs y := (Finset.mem_filter.mp hy_Q).2
      let Ly : Finset (Fin m) := A.filter fun w => w ≠ y ∧ w ≠ z ∧ G.adj w z = true
      have hLy_le1 : Ly.card ≤ 1 := by
        have hC_sub : Cneg ⊆ G.kInBall 2 y := fun c' hc' =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 c' y).mpr ⟨1, le_rfl, by omega, ⟨y, (Finset.mem_filter.mp (hCy_sub hc')).2, rfl⟩⟩⟩
        have hT_sub : Tneg ⊆ G.kInBall 2 y := fun t ht => by
          obtain ⟨c0, hc0⟩ := hCneg_ne
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 t y).mpr ⟨2, by omega, le_rfl,
              ⟨c0, hT_dom_C t ht c0 hc0, y, (Finset.mem_filter.mp (hCy_sub hc0)).2, rfl⟩⟩⟩
        have hz_sub : ({z} : Finset (Fin m)) ⊆ G.kInBall 2 y := Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 z y).mpr ⟨1, le_rfl, by omega, ⟨y, hzy_adj, rfl⟩⟩⟩)
        have hL_sub : Ly ⊆ G.kInBall 2 y := fun w hw =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (G.cumBall_eq_true_iff 2 w y).mpr ⟨2, by omega, le_rfl, ⟨z, (Finset.mem_filter.mp hw).2.2.2, y, hzy_adj, rfl⟩⟩⟩
        have hdisj_CT : Disjoint Cneg Tneg := Finset.disjoint_left.mpr fun w h1 h2 =>
          (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ h1)
        have hdisj_z : Disjoint (Cneg ∪ Tneg) {z} := Finset.disjoint_singleton_right.mpr fun h => by
          rcases Finset.mem_union.mp h with hC | hT
          · exact (Finset.mem_sdiff.mp hC).2 hzA
          · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ hzA)
        have hdisj_L : Disjoint (Cneg ∪ Tneg ∪ {z}) Ly := Finset.disjoint_left.mpr fun w h1 h2 => by
          have hwA := (Finset.mem_filter.mp h2).1
          have hwz := (Finset.mem_filter.mp h2).2.2.1
          rcases Finset.mem_union.mp h1 with hCT | hz'
          · rcases Finset.mem_union.mp hCT with hC | hT
            · exact (Finset.mem_sdiff.mp hC).2 hwA
            · exact (Finset.mem_sdiff.mp hT).2 (Finset.mem_union_left _ hwA)
          · exact hwz (Finset.mem_singleton.mp hz')
        have hC4 : Cneg.card = 4 := hκ4
        have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset (Finset.union_subset hC_sub hT_sub) hz_sub) hL_sub)
        rw [Finset.card_union_of_disjoint hdisj_L, Finset.card_union_of_disjoint hdisj_z,
          Finset.card_union_of_disjoint hdisj_CT, Finset.card_singleton, hC4, hT3] at hc
        have h9 := hB2_le9 y; omega
      have hAz_sub : (A.filter fun w => G.adj w z = true) ⊆ Ly := fun w hw => by
        obtain ⟨hwA, hwz⟩ := Finset.mem_filter.mp hw
        refine Finset.mem_filter.mpr ⟨hwA, ?_, ?_, hwz⟩
        · intro hwy; rw [hwy, G.antisymm z y hzy_adj] at hwz; cases hwz
        · intro hwz'; rw [hwz', G.irrefl] at hwz; cases hwz
      have hz_A_le1 : (A.filter fun w => G.adj w z = true).card ≤ 1 :=
        (Finset.card_le_card hAz_sub).trans hLy_le1
      let iz : Fin A.card := eA.symm ⟨z, hzA⟩
      have hiz_eq : (eA iz).1 = z := congrArg Subtype.val (eA.apply_symm_apply ⟨z, hzA⟩)
      have hsp_z := hH_in_eq iz
      have hbij_z : (H.inNbrs iz).card = (A.filter fun w => G.adj w z = true).card := by
        refine Finset.card_bij (fun j _ => (eA j).1)
          (fun j hj => Finset.mem_filter.mpr ⟨(eA j).2, by rw [← hiz_eq]; exact (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => eA.injective (Subtype.ext h))
          (fun w hw => ⟨eA.symm ⟨w, (Finset.mem_filter.mp hw).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              change G.adj (eA (eA.symm ⟨w, _⟩)).1 (eA iz).1 = true
              rw [eA.apply_symm_apply, hiz_eq]; exact (Finset.mem_filter.mp hw).2⟩,
            by rw [eA.apply_symm_apply]⟩)
      have hCz_eq4 : (Cneg.filter fun c' => G.adj c' z = true).card = 4 := by
        have hle := Finset.card_le_card (Finset.filter_subset (fun c' => G.adj c' z = true) Cneg)
        rw [hiz_eq] at hsp_z; dsimp [κ] at hκ4; omega
      have heq : Cneg.filter (fun c' => G.adj c' z = true) = Cneg :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ Cneg) (by dsimp [κ] at hκ4; omega)
      exact Finset.mem_filter.mpr ⟨hzA, fun c' hc' =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← heq] at hc'; exact (Finset.mem_filter.mp hc').2⟩⟩
    obtain ⟨_, _, _, _, hAC_sub_Q⟩ := hQ_step u hu_Q
    -- Hence `e(A, Cneg) = 0`: every `c ∈ Cneg` has `I_G(c) ⊆ Tneg ∪ Cneg`, giving `e(Cneg, Cneg) = 8 > 6`!
    have hAC0 : ∀ a ∈ A, ∀ c ∈ Cneg, G.adj a c = false := fun a ha c hc => by
      by_contra h
      have hac : G.adj a c = true := by cases h1 : G.adj a c <;> simp_all
      have haQ : a ∈ Q := hAC_sub_Q (Finset.mem_filter.mpr ⟨ha, c, hc, hac⟩)
      have hca := (Finset.mem_filter.mp ((Finset.mem_filter.mp haQ).2 hc)).2
      rw [G.antisymm c a hca] at hac; cases hac
    have hC_deg2 : ∀ c ∈ Cneg, 2 ≤ (Cneg.filter fun z => G.adj z c = true).card := fun c hc => by
      have hsub : G.inNbrs c ⊆ Tneg ∪ (Cneg.filter fun z => G.adj z c = true) := fun z hz => by
        have hzc := (Finset.mem_filter.mp hz).2
        by_cases hzA : z ∈ A
        · rw [hAC0 z hzA c hc] at hzc; cases hzc
        · by_cases hzC : z ∈ Cneg
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hzC, hzc⟩)
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzA, hzC]⟩)
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [m41_inCard_reg hregG c, hT3] at h1; omega
    have hC_card4 : Cneg.card = 4 := hκ4
    have hsum8 : 8 ≤ ∑ c ∈ Cneg, (Cneg.filter fun z => G.adj z c = true).card := by
      have := Finset.sum_le_sum hC_deg2; rw [Finset.sum_const, smul_eq_mul, hC_card4] at this; exact this
    have hC_arc := oriented_arc_count_le_choose2 G Cneg; rw [hC_card4] at hC_arc
    omega

/-! ============================================================================
    PART 3: UNIVERSAL `2|E|` HIGH-VERTEX THEOREM, ALL-`m` POINTWISE `+1` LEMMA,
            AND ALL-`n` `4`-REGULAR `PB(5)` / `CH(6)` (`V59` Thms 5–6)
    ============================================================================ -/

/-- Backward cyclic interval `I_ℓ(j) = {x ∈ Fin L : 1 ≤ (j - x) mod L ≤ ℓ}`. -/
def cyclicInterval (L ℓ : ℕ) (j : Fin L) : Finset (Fin L) :=
  Finset.univ.filter fun x =>
    1 ≤ (j.val + L - x.val) % L ∧ (j.val + L - x.val) % L ≤ ℓ

private lemma mod_sub_of_ge {L x : ℕ} (h1 : L ≤ x) (h2 : x < 2 * L) : x % L = x - L := by
  have h := Nat.sub_add_cancel h1
  conv_lhs => rw [← h]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private lemma mod_sub_add_cancel {L a b : ℕ} (hL : 0 < L) (ha : a < L) (hb : b < L) :
    ((a + L - b) % L + (b + L - a) % L) % L = 0 := by
  by_cases hab : b ≤ a
  · have h1 : (a + L - b) % L = a - b := by
      rw [mod_sub_of_ge (L := L) (x := a + L - b) (by omega) (by omega)]; omega
    by_cases heq : a = b
    · subst heq; simp
    · have h2 : (b + L - a) % L = b + L - a := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2]; have : (a - b) + (b + L - a) = L := by omega
      rw [this, Nat.mod_self]
  · have h1 : (a + L - b) % L = a + L - b := Nat.mod_eq_of_lt (by omega)
    have h2 : (b + L - a) % L = b - a := by
      rw [mod_sub_of_ge (L := L) (x := b + L - a) (by omega) (by omega)]; omega
    rw [h1, h2]; have : (a + L - b) + (b - a) = L := by omega
    rw [this, Nat.mod_self]

private lemma mod_sub_eq_of_add {L a t : ℕ} (hL : 0 < L) (ha : a < L) (ht1 : 1 ≤ t) (htL : t < L) :
    (a + L - ((a + t) % L)) % L = L - t := by
  by_cases hsum : a + t < L
  · rw [Nat.mod_eq_of_lt hsum]
    have : a + L - (a + t) = L - t := by omega
    rw [this, Nat.mod_eq_of_lt (by omega)]
  · have hm : (a + t) % L = a + t - L := mod_sub_of_ge (by omega) (by omega)
    rw [hm]
    have hge := mod_sub_of_ge (L := L) (x := a + L - (a + t - L)) (by omega) (by omega)
    rw [hge]; omega

private lemma mod_pos_shift {L x0 j t : ℕ} (hL : 0 < L) (hx0 : x0 < L) (_hj : j < L)
    (hsum : (j + L - x0) % L + t < L) :
    (((j + t) % L) + L - x0) % L = (j + L - x0) % L + t := by
  have h1 : (((j + t) % L) + L - x0) % L = ((j + L - x0) % L + t) % L := by
    have hlt : x0 ≤ (j + t) % L + L := by omega
    have hmod : (((j + t) % L) + L - x0 + x0) % L = (j + t) % L := by
      rw [Nat.sub_add_cancel hlt, Nat.add_mod_right, Nat.mod_mod]
    have hmod2 : (((j + L - x0) % L + t) + x0) % L = (j + t) % L := by
      calc (((j + L - x0) % L + t) + x0) % L
          = (((j + L - x0) % L + x0) + t) % L := by ring_nf
        _ = (((j + L - x0) % L + x0) % L + t % L) % L := Nat.add_mod _ t L
        _ = ((j + L - x0 + x0) % L + t % L) % L := by
            congr 1; congr 1; exact Nat.mod_add_mod _ _ _
        _ = ((j + L - x0 + x0) + t) % L := (Nat.add_mod _ t L).symm
        _ = ((j + L) + t) % L := by rw [Nat.sub_add_cancel (by omega)]
        _ = ((j + t) + L) % L := by ring_nf
        _ = (j + t) % L := Nat.add_mod_right _ L
    set A := ((j + t) % L + L - x0) % L
    set B := ((j + L - x0) % L + t) % L
    have hA : A < L := Nat.mod_lt _ hL
    have hB : B < L := Nat.mod_lt _ hL
    have hAB : (A + x0) % L = (B + x0) % L := by
      calc (A + x0) % L = (((j + t) % L + L - x0) + x0) % L := Nat.mod_add_mod _ _ _
        _ = (j + t) % L := hmod
        _ = (((j + L - x0) % L + t) + x0) % L := hmod2.symm
        _ = (B + x0) % L := (Nat.mod_add_mod _ _ _).symm
    by_cases hAx : A + x0 < L <;> by_cases hBx : B + x0 < L
    · rw [Nat.mod_eq_of_lt hAx, Nat.mod_eq_of_lt hBx] at hAB; omega
    · rw [Nat.mod_eq_of_lt hAx, mod_sub_of_ge (by omega) (by omega)] at hAB; omega
    · rw [Nat.mod_eq_of_lt hBx, mod_sub_of_ge (by omega) (by omega)] at hAB; omega
    · rw [mod_sub_of_ge (by omega) (by omega), mod_sub_of_ge (by omega) (by omega)] at hAB; omega
  rw [h1, Nat.mod_eq_of_lt hsum]

/-- **Cyclic-Interval Intersection Lemma (`V59` Lem 6.0):**
    For any `L ≥ 2`, `1 ≤ ℓ ≤ L - 1`, and nonempty `Q ⊆ Fin L`, the intersection
    `I_inter = ⋂_{j ∈ Q} I_ℓ(j)` satisfies `I_inter.card ≤ ℓ + 1 - Q.card` (and whenever
    `I_inter` is nonempty, `I_inter.card + Q.card ≤ ℓ + 1`). -/
theorem cyclic_interval_intersection_bound {L ℓ : ℕ} (hL : 2 ≤ L) (hℓ1 : 1 ≤ ℓ) (_hℓL : ℓ ≤ L - 1)
    (Q : Finset (Fin L)) (hQne : Q.Nonempty) :
    let I_inter := Finset.univ.filter fun x : Fin L => ∀ j ∈ Q, x ∈ cyclicInterval L ℓ j
    (I_inter.Nonempty → I_inter.card + Q.card ≤ ℓ + 1) ∧ I_inter.card ≤ ℓ + 1 - Q.card := by
  intro I_inter
  have hmain : I_inter.Nonempty → I_inter.card + Q.card ≤ ℓ + 1 := fun ⟨x0, hx0⟩ => by
    let pos : Fin L → ℕ := fun z => (z.val + L - x0.val) % L
    have hpos_Q : ∀ j ∈ Q, 1 ≤ pos j ∧ pos j ≤ ℓ := fun j hj =>
      (Finset.mem_filter.mp ((Finset.mem_filter.mp hx0).2 j hj)).2
    obtain ⟨jmax, hjmax_Q, hjmax_max⟩ := Finset.exists_max_image Q pos hQne
    have hM_bd : 1 ≤ pos jmax ∧ pos jmax ≤ ℓ := hpos_Q jmax hjmax_Q
    let Tail : Finset (Fin L) :=
      (Finset.Icc 1 (L - ℓ - 1)).image fun t => ⟨(jmax.val + t) % L, Nat.mod_lt _ (by omega)⟩
    have hTail_card : Tail.card = L - ℓ - 1 := by
      have hinj : Set.InjOn (fun t : ℕ => (⟨(jmax.val + t) % L, Nat.mod_lt _ (by omega)⟩ : Fin L))
          (Finset.Icc 1 (L - ℓ - 1) : Set ℕ) := by
        intro a ha b hb heq
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb
        have hv : (jmax.val + a) % L = (jmax.val + b) % L := congrArg Fin.val heq
        have h1 := mod_sub_eq_of_add (by omega) jmax.isLt ha'.1 (by omega : a < L)
        have h2 := mod_sub_eq_of_add (by omega) jmax.isLt hb'.1 (by omega : b < L)
        rw [hv] at h1; omega
      rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]; omega
    have hdisj_IQ : Disjoint I_inter Q := Finset.disjoint_left.mpr fun x hxI hxQ => by
      have h := (Finset.mem_filter.mp ((Finset.mem_filter.mp hxI).2 x hxQ)).2.1
      have : (x.val + L - x.val) % L = 0 := by
        have : x.val + L - x.val = L := by omega
        rw [this, Nat.mod_self]
      omega
    have hdisj_QT : Disjoint Q Tail := Finset.disjoint_left.mpr fun z hzQ hzT => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzT
      have ht' := Finset.mem_Icc.mp ht
      have hp : pos ⟨(jmax.val + t) % L, Nat.mod_lt _ (by omega)⟩ = pos jmax + t :=
        mod_pos_shift (by omega) x0.isLt jmax.isLt (by dsimp [pos] at hM_bd; omega)
      have hle := hjmax_max _ hzQ
      omega
    have hdisj_IT : Disjoint I_inter Tail := Finset.disjoint_left.mpr fun z hzI hzT => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hzT
      have ht' := Finset.mem_Icc.mp ht
      have hmem := (Finset.mem_filter.mp ((Finset.mem_filter.mp hzI).2 jmax hjmax_Q)).2.2
      have hsub := mod_sub_eq_of_add (by omega) jmax.isLt ht'.1 (by omega : t < L)
      dsimp at hmem; omega
    have hc := Finset.card_le_univ (I_inter ∪ Q ∪ Tail)
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_IT, hdisj_QT⟩),
      Finset.card_union_of_disjoint hdisj_IQ, hTail_card, Fintype.card_fin] at hc
    omega
  refine ⟨hmain, ?_⟩
  by_cases hne : I_inter.Nonempty
  · have := hmain hne; omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

/-- Helper: every finite nonempty `OrientedDigraph` with `δ⁺ ≥ 1` contains a shortest directed
    cycle `c : Fin L → Fin n` (`3 ≤ L ≤ n`, `¬H.hasDirectedCycleLe (L - 1)`). -/
private lemma exists_shortest_directedCycle {n : ℕ} (hn : 0 < n) (H : OrientedDigraph n)
    (hmin : ∀ u : Fin n, 1 ≤ (H.outNbrs u).card) :
    ∃ (L : ℕ) (_hL3 : 3 ≤ L) (c : Fin L → Fin n),
      Function.Injective c ∧
      (∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true) ∧
      ¬H.hasDirectedCycleLe (L - 1) := by
  classical
  -- First show `∃ L ∈ [1..n], H.hasDirectedCycleLe L` by following out-neighbors `n + 1` steps!
  have hex_step : ∀ u : Fin n, ∃ w : Fin n, H.adj u w = true := fun u => by
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := hmin u; omega : 0 < (H.outNbrs u).card)
    exact ⟨w, (Finset.mem_filter.mp hw).2⟩
  choose nxt hnxt using hex_step
  have hex_cyc : ∃ L : ℕ, 1 ≤ L ∧ L ≤ n ∧ ∃ v : Fin n, H.hasWalk L v v := by
    let seq : Fin (n + 1) → Fin n := fun t => nxt^[t.val] ⟨0, hn⟩
    have hnot_inj : ¬Function.Injective seq := fun hinj => by
      have := Fintype.card_le_of_injective seq hinj; simp at this
    unfold Function.Injective at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by omega)
    have hwalk : ∀ d : ℕ, ∀ x : Fin n, H.hasWalk d x (nxt^[d] x) := by
      intro d; induction d with
      | zero => intro x; rfl
      | succ d ih =>
          intro x; rw [Function.iterate_succ_apply]
          exact ⟨nxt x, hnxt x, ih (nxt x)⟩
    have hbw : H.hasWalk (b.val - a.val) (seq a) (seq a) := by
      have heq : nxt^[b.val - a.val] (seq a) = seq b := by
        dsimp [seq]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
      have hw := hwalk (b.val - a.val) (seq a)
      rwa [heq, ← hab] at hw
    exact ⟨b.val - a.val, by omega, by omega, seq a, hbw⟩
  let CycLens : Finset ℕ := (Finset.Icc 1 n).filter fun L => ∃ v : Fin n, H.hasWalk L v v
  have hCL_ne : CycLens.Nonempty := by
    obtain ⟨L, h1, h2, v, hw⟩ := hex_cyc
    exact ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, v, hw⟩⟩
  let L := CycLens.min' hCL_ne
  have hL_mem := Finset.mem_filter.mp (Finset.min'_mem CycLens hCL_ne)
  have hL_Icc := Finset.mem_Icc.mp hL_mem.1
  obtain ⟨v0, hv0_walk⟩ := hL_mem.2
  have hfree : ¬H.hasDirectedCycleLe (L - 1) := by
    rintro ⟨r, hr1, hr2, v, hw⟩
    have hrmem : r ∈ CycLens := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, by omega⟩, v, hw⟩
    have hle := Finset.min'_le CycLens r hrmem; omega
  have hL3 : 3 ≤ L := by
    by_contra hlt
    have hle2 : L ≤ 2 := by omega
    have hnot2 := m41_not_cycle2 H
    exact hnot2 ⟨L, hL_Icc.1, hle2, v0, hv0_walk⟩
  obtain ⟨f, hf0, hfl, hfa⟩ := m41_fun_of_hasWalk H L v0 v0 hv0_walk
  let c : Fin L → Fin n := fun i => f i.castSucc
  have hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true := fun i => by
    by_cases hlast : i.val + 1 = L
    · have hmod : (i.val + 1) % L = 0 := by rw [hlast, Nat.mod_self]
      have hsu : i.succ = Fin.last L := Fin.ext (by simp [Fin.succ, Fin.last, hlast])
      have hc0 : c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ = v0 :=
        (congrArg f (Fin.ext (by simp [Fin.castSucc, hmod]))).trans hf0
      rw [hc0]; have h := hfa i; rw [hsu, hfl] at h; exact h
    · have hlt : i.val + 1 < L := by omega
      have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlt
      have heq : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L).castSucc = i.succ :=
        Fin.ext (by simp [Fin.castSucc, Fin.succ, hmod])
      change H.adj (f i.castSucc) (f (⟨(i.val + 1) % L, _⟩ : Fin L).castSucc) = true
      rw [heq]; exact hfa i
  have hc_inj : Function.Injective c := by
    have hlt_absurd : ∀ a b : Fin L, a.val < b.val → c a = c b → False := fun a b hlt hab => by
      let r := b.val - a.val
      let p : Fin (r + 1) → Fin n := fun t => f ⟨a.val + t.val, by omega⟩
      have hp : ∀ t : Fin r, H.adj (p t.castSucc) (p t.succ) = true := fun t => by
        have h := hfa ⟨a.val + t.val, by omega⟩
        have h1 : (⟨a.val + t.val, by omega⟩ : Fin L).castSucc = ⟨a.val + t.castSucc.val, by omega⟩ :=
          Fin.ext (by simp [Fin.castSucc])
        have h2 : (⟨a.val + t.val, by omega⟩ : Fin L).succ = ⟨a.val + t.succ.val, by omega⟩ :=
          Fin.ext (by simp [Fin.succ]; omega)
        rw [h1, h2] at h; exact h
      have hw := m41_hasWalk_of_fun H r p hp
      have hp0 : p 0 = c a := congrArg f (Fin.ext (by simp [Fin.castSucc]))
      have hpl : p (Fin.last r) = c b := congrArg f (Fin.ext (by simp [Fin.last, Fin.castSucc, r]; omega))
      rw [hp0, hpl, ← hab] at hw
      exact hfree ⟨r, by omega, by omega, c a, hw⟩
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
    · exact hlt_absurd a b hlt hab
    · exact hlt_absurd b a hlt hab.symm
  exact ⟨L, hL3, c, hc_inj, hc_adj, hfree⟩

/-- Helper: cycle walk of length `(j - i) mod L` along `c : Fin L → Fin n`. -/
private lemma cycle_walk_mod {n L : ℕ} (hL : 0 < L) (H : OrientedDigraph n) (c : Fin L → Fin n)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩) = true) :
    ∀ (d : ℕ) (i : Fin L), H.hasWalk d (c i) (c ⟨(i.val + d) % L, Nat.mod_lt _ hL⟩) := by
  intro d; induction d with
  | zero =>
      intro i
      have : (⟨(i.val + 0) % L, Nat.mod_lt _ hL⟩ : Fin L) = i :=
        Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
      rw [this]; rfl
  | succ d ih =>
      intro i
      let j : Fin L := ⟨(i.val + 1) % L, Nat.mod_lt _ hL⟩
      have hj : (j.val + d) % L = (i.val + (d + 1)) % L := by
        dsimp [j]; rw [Nat.add_mod ((i.val + 1) % L), Nat.mod_mod, ← Nat.add_mod]; ring_nf
      have hw := ih j
      have hfin : (⟨(j.val + d) % L, Nat.mod_lt _ hL⟩ : Fin L) =
          ⟨(i.val + (d + 1)) % L, Nat.mod_lt _ hL⟩ := Fin.ext hj
      rw [hfin] at hw
      exact ⟨c j, hc_adj i, hw⟩

/-- Helper: bounce-interval law on a shortest cycle `c : Fin L → Fin n`. If `c i → t`, `t`
    reaches `s` in `p` steps (`p + 2 ≤ L - 1`), and `s → c j`, then `i ∈ cyclicInterval L (p + 2) j`! -/
private lemma cycle_bounce_mem_cyclicInterval {n L p : ℕ} (hL : 2 ≤ L) (hpL : p + 2 ≤ L - 1)
    (H : OrientedDigraph n) (c : Fin L → Fin n)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hfree : ¬H.hasDirectedCycleLe (L - 1))
    {t s : Fin n} (hwalk : H.hasWalk p t s) {i j : Fin L}
    (hit : H.adj (c i) t = true) (hsj : H.adj s (c j) = true) :
    i ∈ cyclicInterval L (p + 2) j := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · by_contra h0
    have hmod0 : (j.val + L - i.val) % L = 0 := by omega
    have hij : i = j := by
      by_cases hle : i.val ≤ j.val
      · have : (j.val + L - i.val) % L = j.val - i.val := by
          have : j.val + L - i.val = (j.val - i.val) + L := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        exact Fin.ext (by omega)
      · have : (j.val + L - i.val) % L = j.val + L - i.val := Nat.mod_eq_of_lt (by omega)
        omega
    subst hij
    have hw1 : H.hasWalk (p + 1) t (c i) := m41_hasWalk_snoc H p t s (c i) hwalk hsj
    exact hfree ⟨p + 2, by omega, hpL, c i, ⟨t, hit, hw1⟩⟩
  · by_contra hgt
    let d := (i.val + L - j.val) % L
    have hd_lt : d + p + 2 ≤ L - 1 := by
      have hsum := mod_sub_add_cancel (by omega : 0 < L) j.isLt i.isLt
      have h1lt : (j.val + L - i.val) % L < L := Nat.mod_lt _ (by omega)
      have h2lt : d < L := Nat.mod_lt _ (by omega)
      have hpos1 : 1 ≤ (j.val + L - i.val) % L := by omega
      have hsum_eq : (j.val + L - i.val) % L + d = L := by
        by_cases hltL : (j.val + L - i.val) % L + d < L
        · rw [Nat.mod_eq_of_lt hltL] at hsum; omega
        · have := mod_sub_of_ge (L := L) (x := (j.val + L - i.val) % L + d) (by omega) (by omega)
          rw [this] at hsum; omega
      omega
    have hcw := cycle_walk_mod (by omega : 0 < L) H c hc_adj d j
    have hjd : (⟨(j.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp [d]
      have h1 : (j.val + (i.val + L - j.val) % L) % L = i.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (i.val + L - j.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      exact h1
    rw [hjd] at hcw
    have hw_concat : ∀ (a b : ℕ) (x y z : Fin n), H.hasWalk a x y → H.hasWalk b y z → H.hasWalk (a + b) x z := by
      intro a; induction a with
      | zero => intro b x y z h1 h2; change x = y at h1; subst h1; simpa using h2
      | succ a iha =>
          intro b x y z ⟨u, hxu, huy⟩ h2
          have : a + 1 + b = (a + b) + 1 := by omega
          rw [this]; exact ⟨u, hxu, iha b u y z huy h2⟩
    have hw1 : H.hasWalk (p + 2) (c i) (c j) := ⟨t, hit, m41_hasWalk_snoc H p t s (c j) hwalk hsj⟩
    have hcyc := hw_concat (p + 2) d (c i) (c j) (c i) hw1 hcw
    exact hfree ⟨p + 2 + d, by omega, by omega, c i, hcyc⟩

/-- **Universal `2|E|` High-Vertex Theorem (`V59` Thm 5A):**
    Let `H : OrientedDigraph n` have `δ⁺ ≥ 1`, let `c : Fin L → Fin n` (`L ≥ 2`) be a shortest
    directed cycle (`¬H.hasDirectedCycleLe (L - 1)`), and let `E := univ \ C` have `r := E.card ≤ L - 2`.
    Then `|{v : 2 ≤ d⁺(v)}| ≤ 2 * r`! -/
theorem universal_twoE_high_vertex {n L : ℕ} (hL : 2 ≤ L) (H : OrientedDigraph n)
    (hmin : ∀ u : Fin n, 1 ≤ (H.outNbrs u).card)
    (c : Fin L → Fin n) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hfree : ¬H.hasDirectedCycleLe (L - 1)) :
    let C := Finset.univ.image c
    let E := Finset.univ \ C
    E.card ≤ L - 2 →
    (Finset.univ.filter fun v : Fin n => 2 ≤ (H.outNbrs v).card).card ≤ 2 * E.card := by
  classical
  intro C E hr
  -- `C` is chordless: if `c i → c j` then `j = (i + 1) % L`!
  have hC_chordless : ∀ i j : Fin L, H.adj (c i) (c j) = true → j.val = (i.val + 1) % L := by
    intro i j hij
    by_contra hne
    let d := (i.val + L - j.val) % L
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hmod0 : (i.val + L - j.val) % L = 0 := by omega
      have heq : i = j := by
        by_cases hle : j.val ≤ i.val
        · have : (i.val + L - j.val) % L = i.val - j.val := by
            have : i.val + L - j.val = (i.val - j.val) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          exact Fin.ext (by omega)
        · have : (i.val + L - j.val) % L = i.val + L - j.val := Nat.mod_eq_of_lt (by omega)
          omega
      subst heq; rw [H.irrefl] at hij; cases hij
    have hd_lt : d ≤ L - 2 := by
      have hlt : d < L := Nat.mod_lt _ (by omega)
      by_contra hge
      have hd_eq : d = L - 1 := by omega
      have hjd : (j.val + d) % L = i.val := by
        dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (i.val + L - j.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [hd_eq] at hjd
      have : j.val = (i.val + 1) % L := by
        by_cases hj0 : j.val = 0
        · rw [hj0] at hjd; simp [Nat.mod_eq_of_lt (by omega : L - 1 < L)] at hjd
          rw [← hjd, Nat.sub_add_cancel (by omega), Nat.mod_self, hj0]
        · have h1 : (j.val + (L - 1)) % L = j.val - 1 := by
            have : j.val + (L - 1) = (j.val - 1) + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1] at hjd; rw [← hjd, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.isLt]
      exact hne this
    have hcw := cycle_walk_mod (by omega : 0 < L) H c hc_adj d j
    have hjd : (⟨(j.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      apply Fin.ext; dsimp [d]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : j.val + (i.val + L - j.val) = i.val + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rw [hjd] at hcw
    exact hfree ⟨d + 1, by omega, by omega, c i, ⟨c j, hij, hcw⟩⟩
  -- Build functional spanning in-forest `nxtE : Fin n → Fin n` on `E` fixing sinks `E1`!
  let E1 : Finset (Fin n) := E.filter fun s => (E.filter fun w => H.adj s w = true) = ∅
  let nxtE : Fin n → Fin n := fun t =>
    if h : (E.filter fun w => H.adj t w = true).Nonempty then h.choose else t
  have hnxtE_E : ∀ t ∈ E, nxtE t ∈ E := fun t ht => by
    dsimp only [nxtE]; split_ifs with h
    · exact (Finset.mem_filter.mp h.choose_spec).1
    · exact ht
  have hnxtE_adj : ∀ t ∈ E, t ∉ E1 → H.adj t (nxtE t) = true := fun t ht ht1 => by
    have hne : (E.filter fun w => H.adj t w = true).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      exact ht1 (Finset.mem_filter.mpr ⟨ht, hemp⟩)
    dsimp only [nxtE]; simp only [hne, ↓reduceDIte]
    exact (Finset.mem_filter.mp hne.choose_spec).2
  have hnxtE_fix : ∀ s ∈ E1, nxtE s = s := fun s hs => by
    have hemp := (Finset.mem_filter.mp hs).2
    dsimp only [nxtE]; split_ifs with h
    · exact absurd hemp (Finset.nonempty_iff_ne_empty.mp h)
    · rfl
  have hiter_E : ∀ (m : ℕ) (t : Fin n), t ∈ E → nxtE^[m] t ∈ E := by
    intro m; induction m with
    | zero => intro t ht; exact ht
    | succ m ih => intro t ht; rw [Function.iterate_succ_apply]; exact ih _ (hnxtE_E t ht)
  have hiter_fix : ∀ (m : ℕ) (s : Fin n), s ∈ E1 → nxtE^[m] s = s := by
    intro m; induction m with
    | zero => intros; rfl
    | succ m ih => intro s hs; rw [Function.iterate_succ_apply, hnxtE_fix s hs]; exact ih s hs
  -- Every `t ∈ E` reaches a sink in `≤ E.card` steps (since `H[E]` is acyclic as `|E| < L`)!
  have hreach_E1 : ∀ t ∈ E, nxtE^[E.card] t ∈ E1 := fun t ht => by
    by_contra hnot
    -- If `nxtE^[E.card] t ∉ E1`, then NONE of `nxtE^[0] t, ..., nxtE^[E.card] t` lies in `E1`!
    have hnone : ∀ m ≤ E.card, nxtE^[m] t ∉ E1 := fun m hm hm1 => by
      have : nxtE^[E.card] t = nxtE^[m] t := by
        have hsub : E.card = (E.card - m) + m := by omega
        rw [hsub, Function.iterate_add_apply]; exact hiter_fix _ _ hm1
      exact hnot (this.symm ▸ hm1)
    let f : Fin (E.card + 1) → E := fun m => ⟨nxtE^[m.val] t, hiter_E m.val t ht⟩
    have hnot_inj : ¬Function.Injective f := fun hinj => by
      have hc := Fintype.card_le_of_injective f hinj
      simp only [Fintype.card_fin, Fintype.card_coe] at hc; omega
    unfold Function.Injective at hnot_inj; push Not at hnot_inj
    obtain ⟨a, b, hab, hne⟩ := hnot_inj
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hne.symm (by omega)
    have hwalk : ∀ d : ℕ, ∀ m : ℕ, m + d ≤ E.card →
        H.hasWalk d (nxtE^[m] t) (nxtE^[m + d] t) := by
      intro d; induction d with
      | zero => intro m _; rfl
      | succ d ih =>
          intro m hm
          have h1 : H.adj (nxtE^[m] t) (nxtE^[m + 1] t) = true := by
            rw [Nat.add_comm m 1, Function.iterate_add_apply, Function.iterate_one]
            exact hnxtE_adj _ (hiter_E m t ht) (hnone m (by omega))
          have h2 := ih (m + 1) (by omega)
          rw [show m + 1 + d = m + (d + 1) by omega] at h2
          exact ⟨nxtE^[m + 1] t, h1, h2⟩
    have hcyc := hwalk (b.val - a.val) a.val (by omega)
    rw [Nat.add_sub_of_le (by omega)] at hcyc
    have hval_eq : nxtE^[a.val] t = nxtE^[b.val] t := congrArg Subtype.val hab
    rw [← hval_eq] at hcyc
    exact hfree ⟨b.val - a.val, by omega, by omega, nxtE^[a.val] t, hcyc⟩
  let sinkOf : Fin n → Fin n := fun t => nxtE^[E.card] t
  let Ts : Fin n → Finset (Fin n) := fun s => E.filter fun t => sinkOf t = s
  have hsink_mem : ∀ s ∈ E1, ∀ t ∈ Ts s, ∃ p : ℕ, p + 1 ≤ (Ts s).card ∧ H.hasWalk p t s := by
    intro s hs t ht
    have htE : t ∈ E := (Finset.mem_filter.mp ht).1
    have hts : sinkOf t = s := (Finset.mem_filter.mp ht).2
    -- Minimal `p ≤ E.card` with `nxtE^[p] t = s`:
    let Pset := (Finset.range (E.card + 1)).filter fun m => nxtE^[m] t = s
    have hPne : Pset.Nonempty := ⟨E.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hts⟩⟩
    let p := Pset.min' hPne
    have hp_mem := Finset.mem_filter.mp (Finset.min'_mem Pset hPne)
    have hp_le : p ≤ E.card := by have := Finset.mem_range.mp hp_mem.1; omega
    have hp_eq : nxtE^[p] t = s := hp_mem.2
    -- All `nxtE^[0] t, ..., nxtE^[p] t` lie in `Ts s` and are pairwise distinct!
    have hseg_Ts : ∀ m ≤ p, nxtE^[m] t ∈ Ts s := fun m hm => by
      refine Finset.mem_filter.mpr ⟨hiter_E m t htE, ?_⟩
      dsimp only [sinkOf]
      have h1 : nxtE^[E.card] (nxtE^[m] t) = nxtE^[E.card + m] t := (Function.iterate_add_apply _ _ _ _).symm
      rw [h1, show E.card + m = (E.card + m - p) + p by omega, Function.iterate_add_apply, hp_eq]
      exact hiter_fix _ s hs
    have hseg_notE1 : ∀ m < p, nxtE^[m] t ∉ E1 := fun m hm hm1 => by
      have heq : nxtE^[p] t = nxtE^[m] t := by
        rw [show p = (p - m) + m by omega, Function.iterate_add_apply]; exact hiter_fix _ _ hm1
      rw [hp_eq] at heq
      have hmin := Finset.min'_le Pset m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq.symm⟩)
      omega
    have hseg_walk : ∀ d : ℕ, ∀ m : ℕ, m + d ≤ p → H.hasWalk d (nxtE^[m] t) (nxtE^[m + d] t) := by
      intro d; induction d with
      | zero => intro m _; rfl
      | succ d ih =>
          intro m hm
          have h1 : H.adj (nxtE^[m] t) (nxtE^[m + 1] t) = true := by
            rw [Nat.add_comm m 1, Function.iterate_add_apply, Function.iterate_one]
            exact hnxtE_adj _ (hiter_E m t htE) (hseg_notE1 m (by omega))
          have h2 := ih (m + 1) (by omega)
          rw [show m + 1 + d = m + (d + 1) by omega] at h2
          exact ⟨nxtE^[m + 1] t, h1, h2⟩
    have hinj : Function.Injective (fun m : Fin (p + 1) => nxtE^[m.val] t) := by
      have hlt_absurd : ∀ a b : Fin (p + 1), a.val < b.val → nxtE^[a.val] t = nxtE^[b.val] t → False :=
        fun a b hlt hab => by
          have hcyc := hseg_walk (b.val - a.val) a.val (by omega)
          rw [Nat.add_sub_of_le (by omega), ← hab] at hcyc
          exact hfree ⟨b.val - a.val, by omega, by omega, nxtE^[a.val] t, hcyc⟩
      intro a b hab; dsimp only at hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
      · exact hlt_absurd a b hlt hab
      · exact hlt_absurd b a hlt hab.symm
    have hcard : p + 1 ≤ (Ts s).card := by
      have hsub : (Finset.univ : Finset (Fin (p + 1))).image (fun m => nxtE^[m.val] t) ⊆ Ts s := fun u hu => by
        obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hu; exact hseg_Ts m.val (by omega)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at hc; exact hc
    have hwp := hseg_walk p 0 (by omega)
    rw [zero_add, hp_eq] at hwp
    exact ⟨p, hcard, hwp⟩
  -- For each sink `s ∈ E1`, bound `|P(T_s)| + |High(T_s)| ≤ 2 * |T_s|`!
  let High := Finset.univ.filter fun v : Fin n => 2 ≤ (H.outNbrs v).card
  let Pset : Fin n → Finset (Fin L) := fun s =>
    Finset.univ.filter fun i : Fin L => ∃ t ∈ Ts s, H.adj (c i) t = true
  have hs_bound : ∀ s ∈ E1, (Pset s).card + (High ∩ Ts s).card ≤ 2 * (Ts s).card := fun s hs => by
    have hsE : s ∈ E := (Finset.mem_filter.mp hs).1
    have hs_noE : (E.filter fun w => H.adj s w = true) = ∅ := (Finset.mem_filter.mp hs).2
    let Qs : Finset (Fin L) := Finset.univ.filter fun j : Fin L => H.adj s (c j) = true
    have hQs_card : Qs.card = (H.outNbrs s).card := by
      refine Finset.card_bij (fun j _ => c j)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => hc_inj h)
        (fun w hw => ?_)
      have hsw := (Finset.mem_filter.mp hw).2
      have hwC : w ∈ C := by
        by_contra hwNotC
        have hwE : w ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwNotC⟩
        have hm : w ∈ E.filter (fun z => H.adj s z = true) := Finset.mem_filter.mpr ⟨hwE, hsw⟩
        rw [hs_noE] at hm; simp at hm
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwC
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsw⟩, rfl⟩
    have hQs_ne : Qs.Nonempty := Finset.card_pos.mp (by rw [hQs_card]; exact hmin s)
    have hTs_le : (Ts s).card ≤ E.card := Finset.card_le_card (Finset.filter_subset _ E)
    have hTs_pos : 1 ≤ (Ts s).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsE, hiter_fix E.card s hs⟩⟩
    have hP_sub : Pset s ⊆ Finset.univ.filter fun i : Fin L =>
        ∀ j ∈ Qs, i ∈ cyclicInterval L ((Ts s).card + 1) j := fun i hi => by
      obtain ⟨t, ht, hit⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨p, hp, hwalk⟩ := hsink_mem s hs t ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have hmem := cycle_bounce_mem_cyclicInterval hL (by omega) H c hc_adj hfree hwalk hit
        (Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hmem).2.1, ?_⟩
      have := (Finset.mem_filter.mp hmem).2.2; omega
    have hP_bd := (cyclic_interval_intersection_bound (L := L) (ℓ := (Ts s).card + 1) hL (by omega) (by omega) Qs hQs_ne).2
    have hP_le : (Pset s).card ≤ (Ts s).card + 2 - Qs.card :=
      (Finset.card_le_card hP_sub).trans hP_bd
    by_cases hQ1 : Qs.card = 1
    · have hs_notHigh : s ∉ High := fun h => by
        have := (Finset.mem_filter.mp h).2; omega
      have hs_Ts : s ∈ Ts s := Finset.mem_filter.mpr ⟨hsE, hiter_fix E.card s hs⟩
      have hH_sub : High ∩ Ts s ⊆ (Ts s).erase s := fun u hu =>
        Finset.mem_erase.mpr ⟨fun heq => hs_notHigh (heq ▸ (Finset.mem_inter.mp hu).1), (Finset.mem_inter.mp hu).2⟩
      have hH_le : (High ∩ Ts s).card ≤ (Ts s).card - 1 :=
        (Finset.card_le_card hH_sub).trans (by rw [Finset.card_erase_of_mem hs_Ts])
      omega
    · have hQ2 : 2 ≤ Qs.card := by have := hQs_ne.card_pos; omega
      have hH_le : (High ∩ Ts s).card ≤ (Ts s).card := Finset.card_le_card Finset.inter_subset_right
      omega
  -- Split `High = (High ∩ C) ⊔ (High ∩ E)`, cover `High ∩ C` by `⋃_{s ∈ E1} c '' Pset s`, and sum!
  have hHC_sub : High ∩ C ⊆ (E1.biUnion Pset).image c := fun v hv => by
    obtain ⟨hvH, hvC⟩ := Finset.mem_inter.mp hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvC
    have hge2 : 2 ≤ (H.outNbrs (c i)).card := (Finset.mem_filter.mp hvH).2
    have hex_E : ∃ t ∈ E, H.adj (c i) t = true := by
      by_contra hno; push Not at hno
      have hsub : H.outNbrs (c i) ⊆ {c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := fun w hw => by
        have hiw := (Finset.mem_filter.mp hw).2
        have hwC : w ∈ C := by
          by_contra hwNotC
          have := hno w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwNotC⟩)
          rw [hiw] at this; exact this rfl
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwC
        exact Finset.mem_singleton.mpr (congrArg c (Fin.ext (hC_chordless i j hiw)))
      have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
    obtain ⟨t, htE, hit⟩ := hex_E
    exact Finset.mem_image_of_mem c (Finset.mem_biUnion.mpr
      ⟨sinkOf t, hreach_E1 t htE, Finset.mem_filter.mpr ⟨Finset.mem_univ _, t, Finset.mem_filter.mpr ⟨htE, rfl⟩, hit⟩⟩)
  have hHC_le : (High ∩ C).card ≤ ∑ s ∈ E1, (Pset s).card :=
    (Finset.card_le_card hHC_sub).trans ((Finset.card_image_le).trans Finset.card_biUnion_le)
  have hHE_eq : (High ∩ E).card = ∑ s ∈ E1, (High ∩ Ts s).card := by
    have hu : E1.biUnion (fun s => High ∩ Ts s) = High ∩ E := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_inter, Ts, Finset.mem_filter]
      constructor
      · rintro ⟨s, _, hvH, hvE, _⟩; exact ⟨hvH, hvE⟩
      · rintro ⟨hvH, hvE⟩; exact ⟨sinkOf v, hreach_E1 v hvE, hvH, hvE, rfl⟩
    rw [← hu, Finset.card_biUnion]
    intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun v h1 h2 =>
      hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2.symm.trans
        (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2)
  have hE_sum : ∑ s ∈ E1, (Ts s).card = E.card := by
    have hu : E1.biUnion Ts = E := by
      ext v; simp only [Finset.mem_biUnion, Ts, Finset.mem_filter]
      exact ⟨fun ⟨_, _, hvE, _⟩ => hvE, fun hvE => ⟨sinkOf v, hreach_E1 v hvE, hvE, rfl⟩⟩
    rw [← hu, Finset.card_biUnion]
    intro s₁ _ s₂ _ hne
    exact Finset.disjoint_left.mpr fun v h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hH_split : High.card = (High ∩ C).card + (High ∩ E).card := by
    have hdisj : Disjoint (High ∩ C) (High ∩ E) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hu : (High ∩ C) ∪ (High ∩ E) = High := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter, E, Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1),
        fun hv => if hvC : v ∈ C then Or.inl ⟨hv, hvC⟩ else Or.inr ⟨hv, hvC⟩⟩
    rw [← Finset.card_union_of_disjoint hdisj, hu]
  have htot := Finset.sum_le_sum hs_bound
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hE_sum] at htot
  dsimp only [High] at hH_split hHC_le hHE_eq htot; omega

/-- **3-Line All-`k` `δ⁺ ≥ 2` `CH(k)` (`V59` Cor 5A):**
    Every nonempty `QFree(k)` digraph (`k ≥ 2`) with `δ⁺ ≥ 2` has `2 * k + 1 ≤ n`! -/
theorem minOutDeg_ge2_CH_via_twoE {n k : ℕ} (hn : 0 < n) (_hk : 2 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k)
    (hmin2 : ∀ u : Fin n, 2 ≤ (D.outNbrs u).card) :
    2 * k + 1 ≤ n := by
  by_contra hlt
  obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ :=
    exists_shortest_directedCycle hn D (fun u => by have := hmin2 u; omega)
  have hLk : k + 1 ≤ L := by
    by_contra hle
    have hw := cycle_walk_mod (by omega : 0 < L) D c hc_adj L ⟨0, by omega⟩
    have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by
      apply Fin.ext; simp
    rw [h0] at hw
    exact hfree ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hE_card : E.card = n - L := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC_card]
  have h2E := universal_twoE_high_vertex (by omega) D (fun u => by have := hmin2 u; omega) c hc_inj hc_adj hLfree (by dsimp only [E, C] at hE_card; omega)
  have hHigh_all : (Finset.univ.filter fun v : Fin n => 2 ≤ (D.outNbrs v).card) = Finset.univ :=
    Finset.filter_true_of_mem fun v _ => hmin2 v
  rw [hHigh_all, Finset.card_univ, Fintype.card_fin] at h2E
  dsimp only [E, C] at hE_card h2E; omega

/-- **Self-Contained All-`m` `δ⁺ ≥ 2` Pointwise Ball Growth (`|B_m⁺(w)| ≥ 2m`):**
    Proved directly from `universal_twoE_high_vertex` + `minOutDeg_ge2_CH_via_twoE` with zero
    extra imports! -/
theorem deltaOutGe2_allM_kOutBall_ge_twoM :
    ∀ (m : ℕ), 1 ≤ m → ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe m →
      (∀ u : Fin n, 2 ≤ (D.outNbrs u).card) → ∀ w : Fin n, 2 * m ≤ (D.kOutBall m w).card := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm1 n D hfree hmin2 w
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        have hsub : D.outNbrs w ⊆ D.kOutBall 1 w := fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 1 w u).mpr
            ⟨1, le_rfl, le_rfl, ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
        have := hmin2 w; exact (by omega : 2 * 1 ≤ (D.outNbrs w).card).trans (Finset.card_le_card hsub)
      · have hm2 : 2 ≤ m := by omega
        have hfree_m1 : ¬D.hasDirectedCycleLe (m - 1) := fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩
        have hXm : 2 * (m - 1) ≤ (D.kOutBall (m - 1) w).card := ih (m - 1) (by omega) (by omega) D hfree_m1 hmin2 w
        have hXm_sub : D.kOutBall (m - 1) w ⊆ D.kOutBall m w := fun u hu => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff (m - 1) w u).mp (Finset.mem_filter.mp hu).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff m w u).mpr ⟨t, h1, by omega, hw⟩⟩
        have hstep_sub : ∀ x ∈ D.kOutBall (m - 1) w, D.outNbrs x ⊆ D.kOutBall m w := fun x hx y hy => by
          obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff (m - 1) w x).mp (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff m w y).mpr ⟨t + 1, by omega, by omega, m41_hasWalk_snoc D t w x y hw (Finset.mem_filter.mp hy).2⟩⟩
        by_contra hlt
        let Xm := D.kOutBall (m - 1) w
        let Sm := D.kOutBall m w \ Xm
        have hcard_split : Sm.card + Xm.card = (D.kOutBall m w).card := Finset.card_sdiff_add_card_eq_card hXm_sub
        have hSm_le1 : Sm.card ≤ 1 := by dsimp [Xm] at hcard_split; omega
        have hXm_pos : 0 < Xm.card := by dsimp [Xm]; omega
        let eX : Fin Xm.card ≃ Xm := Xm.equivFin.symm
        let H : OrientedDigraph Xm.card := inducedDigraph D (fun i => (eX i).1)
        have hH_free : ¬H.hasDirectedCycleLe m := fun ⟨t, h1, h2, v, hw⟩ =>
          hfree ⟨t, h1, h2, (eX v).1, inducedDigraph_hasWalk D (fun i => (eX i).1) t v v hw⟩
        have hH_out : ∀ i : Fin Xm.card, (D.outNbrs (eX i).1).card ≤ (H.outNbrs i).card + Sm.card := fun i => by
          have hsub : D.outNbrs (eX i).1 ⊆ (H.outNbrs i).image (fun j => (eX j).1) ∪ Sm := fun y hy => by
            by_cases hyX : y ∈ Xm
            · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨eX.symm ⟨y, hyX⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)⟩)
              change D.adj (eX i).1 (eX (eX.symm ⟨y, hyX⟩)).1 = true
              rw [congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)]; exact (Finset.mem_filter.mp hy).2
            · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hstep_sub (eX i).1 (eX i).2 hy, hyX⟩)
          have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          rw [Finset.card_image_of_injective _ (fun _ _ h => eX.injective (Subtype.ext h))] at hc; exact hc
        by_cases hSm0 : Sm.card = 0
        · have hH_min2 : ∀ i : Fin Xm.card, 2 ≤ (H.outNbrs i).card := fun i => by
            have := hH_out i; have := hmin2 (eX i).1; omega
          have hge := minOutDeg_ge2_CH_via_twoE hXm_pos hm2 H hH_free hH_min2
          omega
        · have hSm1 : Sm.card = 1 := by omega
          have hXm_eq : Xm.card = 2 * (m - 1) := by dsimp [Xm] at hcard_split ⊢; omega
          have hH_min1 : ∀ i : Fin Xm.card, 1 ≤ (H.outNbrs i).card := fun i => by
            have := hH_out i; have := hmin2 (eX i).1; omega
          obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle hXm_pos H hH_min1
          have hLm : m + 1 ≤ L := by
            by_contra hle
            have hw := cycle_walk_mod (by omega : 0 < L) H c hc_adj L ⟨0, by omega⟩
            have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
            rw [h0] at hw; exact hH_free ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
          have hL_le : L ≤ Xm.card := by
            have := Fintype.card_le_of_injective c hc_inj; simpa using this
          by_cases hm_eq2 : m = 2
          · omega
          · have hXm2 : 2 * (m - 2) ≤ (D.kOutBall (m - 2) w).card :=
              ih (m - 2) (by omega) (by omega) D (fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩) hmin2 w
            have hXm2_sub : D.kOutBall (m - 2) w ⊆ Xm := fun u hu => by
              obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff (m - 2) w u).mp (Finset.mem_filter.mp hu).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff (m - 1) w u).mpr ⟨t, h1, by omega, hw⟩⟩
            have hHigh_ge : (D.kOutBall (m - 2) w).card ≤ (Finset.univ.filter fun i : Fin Xm.card => 2 ≤ (H.outNbrs i).card).card := by
              refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ Xm then eX.symm ⟨x, hx⟩ else ⟨0, hXm_pos⟩)
                (fun x hx => ?_) (fun a ha b hb heq => ?_)
              · have hxX : x ∈ Xm := hXm2_sub hx
                simp only [hxX, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hall_in : D.outNbrs x ⊆ (H.outNbrs (eX.symm ⟨x, hxX⟩)).image (fun j => (eX j).1) := fun y hy => by
                  obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff (m - 2) w x).mp (Finset.mem_filter.mp hx).2
                  have hyX : y ∈ Xm := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (D.cumBall_eq_true_iff (m - 1) w y).mpr ⟨t + 1, by omega, by omega, m41_hasWalk_snoc D t w x y hw (Finset.mem_filter.mp hy).2⟩⟩
                  refine Finset.mem_image.mpr ⟨eX.symm ⟨y, hyX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                    congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)⟩
                  change D.adj (eX (eX.symm ⟨x, hxX⟩)).1 (eX (eX.symm ⟨y, hyX⟩)).1 = true
                  rw [congrArg Subtype.val (eX.apply_symm_apply ⟨x, hxX⟩),
                    congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)]
                  exact (Finset.mem_filter.mp hy).2
                have hc := Finset.card_le_card hall_in
                rw [Finset.card_image_of_injective _ (fun _ _ h => eX.injective (Subtype.ext h))] at hc
                have := hmin2 x; omega
              · have haX := hXm2_sub ha; have hbX := hXm2_sub hb
                dsimp only at heq; simp only [haX, hbX, ↓reduceDIte] at heq
                exact congrArg Subtype.val (eX.symm.injective heq)
            let C := Finset.univ.image c
            let E := Finset.univ \ C
            have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
            have hE_card : E.card = Xm.card - L := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC_card]
            have h2E := universal_twoE_high_vertex (by omega) H hH_min1 c hc_inj hc_adj hLfree (by dsimp only [E, C] at hE_card; omega)
            dsimp only [E, C] at hE_card h2E; omega

/-- **Self-Contained All-`m` Universal Pointwise `+1` Lemma (`V59` Thm 5B):**
    For EVERY `m ≥ 1`, every finite `QFree(m + 1)` digraph `H`, and every vertex `w` with
    `3 ≤ d⁺(w)` and `∀ x ∈ B_{m-1}⁺(w), 2 ≤ d⁺(x)`, we have `2 * m + 1 ≤ |B_m⁺(w)|`! -/
theorem allM_universal_pointwise_plus_one :
    ∀ (m : ℕ), 1 ≤ m → ∀ {n : ℕ} (H : OrientedDigraph n), ¬H.hasDirectedCycleLe (m + 1) →
      ∀ w : Fin n, 3 ≤ (H.outNbrs w).card →
        (∀ x ∈ H.kOutBall (m - 1) w, 2 ≤ (H.outNbrs x).card) →
        2 * m + 1 ≤ (H.kOutBall m w).card := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro hm1 n H hfree w hw3 hball2
      by_cases hm_eq1 : m = 1
      · subst hm_eq1
        have hsub : H.outNbrs w ⊆ H.kOutBall 1 w := fun u hu =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 1 w u).mpr
            ⟨1, le_rfl, le_rfl, ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
        exact (by omega : 2 * 1 + 1 ≤ (H.outNbrs w).card).trans (Finset.card_le_card hsub)
      · by_cases hm_eq2 : m = 2
        · subst hm_eq2
          have hS1_sub : H.outNbrs w ⊆ H.kOutBall 2 w := fun u hu =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 w u).mpr
              ⟨1, le_rfl, by omega, ⟨u, (Finset.mem_filter.mp hu).2, rfl⟩⟩⟩
          have hS1_mem : ∀ x ∈ H.outNbrs w, x ∈ H.kOutBall 1 w := fun x hx =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 1 w x).mpr
              ⟨1, le_rfl, le_rfl, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
          by_cases hge5 : 5 ≤ (H.outNbrs w).card
          · exact hge5.trans (Finset.card_le_card hS1_sub)
          · by_cases h4 : (H.outNbrs w).card = 4
            · -- `e(S1, S1) ≤ 6 < 8`, so some `x ∈ S1` sends an arc outside `S1` (and `≠ w` by `QFree(3)`)!
              have hsum8 : 8 ≤ ∑ x ∈ H.outNbrs w, (H.outNbrs x).card := by
                have := Finset.sum_le_sum fun x hx => hball2 x (hS1_mem x hx)
                rw [Finset.sum_const, smul_eq_mul, h4] at this; exact this
              have hS1_arc := oriented_arc_count_le_choose2 H (H.outNbrs w)
              rw [h4] at hS1_arc
              have hswap : ∑ x ∈ H.outNbrs w, ((H.outNbrs w).filter fun y => H.adj x y = true).card =
                  ∑ x ∈ H.outNbrs w, ((H.outNbrs w).filter fun y => H.adj y x = true).card := by
                simp only [Finset.card_filter]; exact Finset.sum_comm
              have hex : ∃ x ∈ H.outNbrs w, ((H.outNbrs w).filter fun y => H.adj x y = true).card < (H.outNbrs x).card := by
                by_contra hall; push Not at hall
                have := Finset.sum_le_sum hall; omega
              obtain ⟨x, hxS1, hlt⟩ := hex
              have hex_y : ∃ y ∈ H.outNbrs x, y ∉ H.outNbrs w := by
                by_contra hall; push Not at hall
                have hsub : H.outNbrs x ⊆ (H.outNbrs w).filter fun y => H.adj x y = true := fun y hy =>
                  Finset.mem_filter.mpr ⟨hall y hy, (Finset.mem_filter.mp hy).2⟩
                have := Finset.card_le_card hsub; omega
              obtain ⟨y, hyx, hyNotS1⟩ := hex_y
              have hyB2 : y ∈ H.kOutBall 2 w := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (H.cumBall_eq_true_iff 2 w y).mpr ⟨2, by omega, le_rfl,
                  ⟨x, (Finset.mem_filter.mp hxS1).2, y, (Finset.mem_filter.mp hyx).2, rfl⟩⟩⟩
              have hc := Finset.card_le_card (Finset.insert_subset hyB2 hS1_sub)
              rw [Finset.card_insert_of_notMem hyNotS1, h4] at hc; exact hc
            · -- `(H.outNbrs w).card = 3`: `H[S1]` is acyclic (`QFree(3)`), so it has a sink sending `≥ 2` arcs outside `S1`!
              have h3 : (H.outNbrs w).card = 3 := by omega
              have hex_sink : ∃ s ∈ H.outNbrs w, ((H.outNbrs w).filter fun y => H.adj s y = true).card = 0 := by
                by_contra hno; push Not at hno
                obtain ⟨a, ha⟩ : (H.outNbrs w).Nonempty := Finset.card_pos.mp (by omega)
                obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hno a ha))
                obtain ⟨hbS, hab⟩ := Finset.mem_filter.mp hb
                obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hno b hbS))
                obtain ⟨hcS, hbc⟩ := Finset.mem_filter.mp hc
                have hca_ne : c ≠ a := fun h => by rw [h, H.antisymm a b hab] at hbc; cases hbc
                have hcb_ne : c ≠ b := fun h => by rw [h, H.irrefl] at hbc; cases hbc
                have hab_ne : a ≠ b := fun h => by rw [h, H.irrefl] at hab; cases hab
                have hS_eq : ({a, b, c} : Finset (Fin n)) = H.outNbrs w :=
                  Finset.eq_of_subset_of_card_le (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
                    (by rw [Finset.card_insert_of_notMem (by simp [hab_ne, Ne.symm hca_ne]),
                          Finset.card_insert_of_notMem (by simp [Ne.symm hcb_ne]), Finset.card_singleton, h3])
                obtain ⟨d, hd⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (hno c hcS))
                obtain ⟨hdS, hcd⟩ := Finset.mem_filter.mp hd
                rw [← hS_eq] at hdS; simp only [Finset.mem_insert, Finset.mem_singleton] at hdS
                rcases hdS with h | h | h
                · rw [h] at hcd; exact hfree ⟨3, by omega, le_rfl, a, ⟨b, hab, c, hbc, a, hcd, rfl⟩⟩
                · rw [h, H.antisymm b c hbc] at hcd; cases hcd
                · rw [h, H.irrefl] at hcd; cases hcd
              obtain ⟨s, hsS1, hs0⟩ := hex_sink
              have hdisj : Disjoint (H.outNbrs w) (H.outNbrs s) := Finset.disjoint_left.mpr fun y hy1 hy2 => by
                have hm : y ∈ (H.outNbrs w).filter (fun z => H.adj s z = true) :=
                  Finset.mem_filter.mpr ⟨hy1, (Finset.mem_filter.mp hy2).2⟩
                rw [Finset.card_eq_zero.mp hs0] at hm; simp at hm
              have hOs_sub : H.outNbrs s ⊆ H.kOutBall 2 w := fun y hy =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 w y).mpr
                  ⟨2, by omega, le_rfl, ⟨s, (Finset.mem_filter.mp hsS1).2, y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩
              have hc := Finset.card_le_card (Finset.union_subset hS1_sub hOs_sub)
              rw [Finset.card_union_of_disjoint hdisj, h3] at hc
              have := hball2 s (hS1_mem s hsS1); omega
        · -- `m ≥ 3`: induction gives `|X_{m-1}| ≥ 2m - 1` and `|X_{m-2}| ≥ 2m - 3`!
          have hm3 : 3 ≤ m := by omega
          have hsub_le : ∀ a b : ℕ, a ≤ b → H.kOutBall a w ⊆ H.kOutBall b w := fun a b hab u hu => by
            obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff a w u).mp (Finset.mem_filter.mp hu).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff b w u).mpr ⟨t, h1, by omega, hw⟩⟩
          have hXm1 : 2 * (m - 1) + 1 ≤ (H.kOutBall (m - 1) w).card :=
            ih (m - 1) (by omega) (by omega) H (fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩)
              w hw3 (fun x hx => hball2 x (hsub_le (m - 1 - 1) (m - 1) (by omega) hx))
          have hXm2 : 2 * (m - 2) + 1 ≤ (H.kOutBall (m - 2) w).card :=
            ih (m - 2) (by omega) (by omega) H (fun ⟨t, h1, h2, v, hw⟩ => hfree ⟨t, h1, by omega, v, hw⟩)
              w hw3 (fun x hx => hball2 x (hsub_le (m - 2 - 1) (m - 1) (by omega) hx))
          by_contra hlt
          let Xm1 := H.kOutBall (m - 1) w
          let Sm := H.kOutBall m w \ Xm1
          have hcard_split : Sm.card + Xm1.card = (H.kOutBall m w).card :=
            Finset.card_sdiff_add_card_eq_card (hsub_le (m - 1) m (by omega))
          have hSm_le1 : Sm.card ≤ 1 := by dsimp [Xm1] at hcard_split; omega
          have hstep_sub : ∀ x ∈ Xm1, H.outNbrs x ⊆ H.kOutBall m w := fun x hx y hy => by
            obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff (m - 1) w x).mp (Finset.mem_filter.mp hx).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (H.cumBall_eq_true_iff m w y).mpr ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t w x y hw (Finset.mem_filter.mp hy).2⟩⟩
          have hXm1_pos : 0 < Xm1.card := by dsimp [Xm1]; omega
          let eX : Fin Xm1.card ≃ Xm1 := Xm1.equivFin.symm
          let Hstar : OrientedDigraph Xm1.card := inducedDigraph H (fun i => (eX i).1)
          have hHs_free : ¬Hstar.hasDirectedCycleLe (m + 1) := fun ⟨t, h1, h2, v, hw⟩ =>
            hfree ⟨t, h1, h2, (eX v).1, inducedDigraph_hasWalk H (fun i => (eX i).1) t v v hw⟩
          have hHs_out : ∀ i : Fin Xm1.card, (H.outNbrs (eX i).1).card ≤ (Hstar.outNbrs i).card + Sm.card := fun i => by
            have hsub : H.outNbrs (eX i).1 ⊆ (Hstar.outNbrs i).image (fun j => (eX j).1) ∪ Sm := fun y hy => by
              by_cases hyX : y ∈ Xm1
              · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨eX.symm ⟨y, hyX⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)⟩)
                change H.adj (eX i).1 (eX (eX.symm ⟨y, hyX⟩)).1 = true
                rw [congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)]; exact (Finset.mem_filter.mp hy).2
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hstep_sub (eX i).1 (eX i).2 hy, hyX⟩)
            have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            rw [Finset.card_image_of_injective _ (fun _ _ h => eX.injective (Subtype.ext h))] at hc; exact hc
          by_cases hSm0 : Sm.card = 0
          · have hHs_min2 : ∀ i : Fin Xm1.card, 2 ≤ (Hstar.outNbrs i).card := fun i => by
              have := hHs_out i; have := hball2 (eX i).1 (eX i).2; omega
            have hge := minOutDeg_ge2_CH_via_twoE hXm1_pos (by omega) Hstar hHs_free hHs_min2
            omega
          · have hSm1 : Sm.card = 1 := by omega
            have hXm1_eq : Xm1.card = 2 * m - 1 := by dsimp [Xm1] at hcard_split ⊢; omega
            have hHs_min1 : ∀ i : Fin Xm1.card, 1 ≤ (Hstar.outNbrs i).card := fun i => by
              have := hHs_out i; have := hball2 (eX i).1 (eX i).2; omega
            obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle hXm1_pos Hstar hHs_min1
            have hLm : m + 2 ≤ L := by
              by_contra hle
              have hw := cycle_walk_mod (by omega : 0 < L) Hstar c hc_adj L ⟨0, by omega⟩
              have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
              rw [h0] at hw; exact hHs_free ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
            have hL_le : L ≤ Xm1.card := by have := Fintype.card_le_of_injective c hc_inj; simpa using this
            have hHigh_ge : (H.kOutBall (m - 2) w).card ≤
                (Finset.univ.filter fun i : Fin Xm1.card => 2 ≤ (Hstar.outNbrs i).card).card := by
              refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ Xm1 then eX.symm ⟨x, hx⟩ else ⟨0, hXm1_pos⟩)
                (fun x hx => ?_) (fun a ha b hb heq => ?_)
              · have hxX : x ∈ Xm1 := hsub_le (m - 2) (m - 1) (by omega) hx
                simp only [hxX, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                have hall_in : H.outNbrs x ⊆ (Hstar.outNbrs (eX.symm ⟨x, hxX⟩)).image (fun j => (eX j).1) := fun y hy => by
                  obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff (m - 2) w x).mp (Finset.mem_filter.mp hx).2
                  have hyX : y ∈ Xm1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (H.cumBall_eq_true_iff (m - 1) w y).mpr ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t w x y hw (Finset.mem_filter.mp hy).2⟩⟩
                  refine Finset.mem_image.mpr ⟨eX.symm ⟨y, hyX⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                    congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)⟩
                  change H.adj (eX (eX.symm ⟨x, hxX⟩)).1 (eX (eX.symm ⟨y, hyX⟩)).1 = true
                  rw [congrArg Subtype.val (eX.apply_symm_apply ⟨x, hxX⟩),
                    congrArg Subtype.val (eX.apply_symm_apply ⟨y, hyX⟩)]
                  exact (Finset.mem_filter.mp hy).2
                have hc := Finset.card_le_card hall_in
                rw [Finset.card_image_of_injective _ (fun _ _ h => eX.injective (Subtype.ext h))] at hc
                have := hball2 x hxX; omega
              · have haX : a ∈ Xm1 := hsub_le (m - 2) (m - 1) (by omega) ha
                have hbX : b ∈ Xm1 := hsub_le (m - 2) (m - 1) (by omega) hb
                dsimp only at heq; simp only [haX, hbX, ↓reduceDIte] at heq
                exact congrArg Subtype.val (eX.symm.injective heq)
            let C := Finset.univ.image c
            let E := Finset.univ \ C
            have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
            have hE_card : E.card = Xm1.card - L := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC_card]
            have h2E := universal_twoE_high_vertex (by omega) Hstar hHs_min1 c hc_inj hc_adj hLfree (by dsimp only [E, C] at hE_card; omega)
            dsimp only [E, C] at hE_card h2E; omega

/-! ============================================================================
    PART 4: UNCONDITIONAL IRREGULAR WEIGHTED SHANNON `(2.1)` ON `k`-SHORTCUT-FREE
            DIGRAPHS, WEIGHTED HALF-HALL, & ADAPTIVE-`θ` RÉNYI-2 TOURNAMENTS (`V60`)
    ============================================================================ -/

/-- Exact `t`-step backward reach set `R_t⁻(v) = {u : ∃ walk u →^t v}`. -/
noncomputable def exactInReach {n : ℕ} (D : OrientedDigraph n) (t : ℕ) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun u => D.hasWalk t u v

/-- A digraph `D` is `k`-shortcut-free if for every `v`, the exact backward reach sets
    `R_1⁻(v), ..., R_k⁻(v)` are pairwise disjoint (at `k = 2`, literally `TT-free`!). -/
def KShortcutFree {n : ℕ} (D : OrientedDigraph n) (k : ℕ) : Prop :=
  ∀ (v : Fin n) (s t : ℕ), 1 ≤ s → s < t → t ≤ k → Disjoint (exactInReach D s v) (exactInReach D t v)

/-- Weighted Shannon entropy `H_1^(w)(ν) = - ∑_{u : ν u ≠ 0} ν u * log (ν u / w u)` relative
    to positive vertex weights `w : Fin n → ℝ`. -/
noncomputable def weightedShannonEntropy {n : ℕ} (w ν : Fin n → ℝ) : ℝ :=
  - ∑ u : Fin n, if ν u = 0 then 0 else ν u * Real.log (ν u / w u)

/-- Power of a real kernel `P : Fin n → Fin n → ℝ`. -/
noncomputable def kernelPow {n : ℕ} (P : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, u, v => if u = v then 1 else 0
  | t + 1, u, v => ∑ x : Fin n, kernelPow P t u x * P x v

private lemma kernelPow_nn {n : ℕ} (P : Fin n → Fin n → ℝ) (hP : ∀ u v, 0 ≤ P u v) :
    ∀ t u v, 0 ≤ kernelPow P t u v := by
  intro t; induction t with
  | zero => intro u v; dsimp [kernelPow]; split_ifs <;> norm_num
  | succ t ih => intro u v; exact Finset.sum_nonneg fun x _ => mul_nonneg (ih u x) (hP x v)

private lemma kernelPow_row {n : ℕ} (P : Fin n → Fin n → ℝ) (hrow : ∀ u, ∑ v, P u v = 1) :
    ∀ t u, ∑ v, kernelPow P t u v = 1 := by
  intro t; induction t with
  | zero => intro u; simp [kernelPow]
  | succ t ih =>
      intro u; dsimp [kernelPow]; rw [Finset.sum_comm]
      calc ∑ x : Fin n, ∑ v : Fin n, kernelPow P t u x * P x v
          = ∑ x : Fin n, kernelPow P t u x * ∑ v : Fin n, P x v :=
            Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : Fin n, kernelPow P t u x := Finset.sum_congr rfl fun x _ => by rw [hrow x, mul_one]
        _ = 1 := ih u

private lemma kernelPow_stat {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Fin n → ℝ)
    (hstat : ∀ v, ∑ u, π u * P u v = π v) :
    ∀ t v, ∑ u, π u * kernelPow P t u v = π v := by
  intro t; induction t with
  | zero => intro v; simp [kernelPow]
  | succ t ih =>
      intro v; dsimp [kernelPow]
      calc ∑ u : Fin n, π u * ∑ x : Fin n, kernelPow P t u x * P x v
          = ∑ u : Fin n, ∑ x : Fin n, (π u * kernelPow P t u x) * P x v :=
            Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = ∑ x : Fin n, (∑ u : Fin n, π u * kernelPow P t u x) * P x v := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ x : Fin n, π x * P x v := Finset.sum_congr rfl fun x _ => by rw [ih x]
        _ = π v := hstat v

private lemma kernelPow_pos_implies_walk {n : ℕ} (D : OrientedDigraph n) (P : Fin n → Fin n → ℝ)
    (hsupp : ∀ u v, 0 < P u v → D.adj u v = true) (hnn : ∀ u v, 0 ≤ P u v) :
    ∀ t u v, 0 < kernelPow P t u v → D.hasWalk t u v := by
  intro t; induction t with
  | zero =>
      intro u v hpos; dsimp [kernelPow] at hpos; split_ifs at hpos with h
      · exact h
      · linarith
  | succ t ih =>
      intro u v hpos
      have hex : ∃ x : Fin n, 0 < kernelPow P t u x * P x v := by
        by_contra hall; push Not at hall
        have hle : ∑ x : Fin n, kernelPow P t u x * P x v ≤ 0 := Finset.sum_nonpos fun x _ => hall x
        exact not_lt_of_ge hle hpos
      obtain ⟨x, hxp⟩ := hex
      have h1 : 0 < kernelPow P t u x := by
        by_contra hle
        have h0 : kernelPow P t u x = 0 := le_antisymm (not_lt.mp hle) (kernelPow_nn P hnn t u x)
        rw [h0, zero_mul] at hxp; linarith
      have h2 : 0 < P x v := by
        by_contra hle
        have h0 : P x v = 0 := le_antisymm (not_lt.mp hle) (hnn x v)
        rw [h0, mul_zero] at hxp; linarith
      exact m41_hasWalk_snoc D t u x v (ih u x h1) (hsupp x v h2)

/-- **10-Line Unconditional Irregular Weighted Shannon `(2.1)` on ALL `k`-Shortcut-Free Digraphs (`V60` Thm 4A):**
    For EVERY `k ≥ 1`, EVERY finite nonempty `k`-shortcut-free `QFree(k)` digraph `D` with arbitrary
    positive vertex weights `w : Fin n → ℝ`, there exists `v : Fin n` and a backward `k`-walk
    marginal `ν` supported in `D.kInBall k v` (when `d_w⁺(v) > 0`) such that
    `k * ∑ u ∈ D.outNbrs v, w u ≤ Real.exp (weightedShannonEntropy w ν) ≤ ∑ u ∈ D.kInBall k v, w u`!
    In particular, EVERY weighted `TT-free` `QFree(2)` digraph obeys irregular weighted Shannon `(2.1)`! -/
theorem irregular_weighted_shannon_kShortcutFree {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (D : OrientedDigraph n) (_hfree : ¬D.hasDirectedCycleLe k) (hsf : KShortcutFree D k)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u) :
    ∃ v : Fin n,
      ((∑ u ∈ D.outNbrs v, w u = 0) ∨
        ∃ ν : Fin n → ℝ, (∀ u, 0 ≤ ν u) ∧ (∑ u, ν u = 1) ∧
          (∀ u, 0 < ν u → u ∈ D.kInBall k v) ∧
          (k : ℝ) * (∑ u ∈ D.outNbrs v, w u) ≤ Real.exp (weightedShannonEntropy w ν) ∧
          Real.exp (weightedShannonEntropy w ν) ≤ ∑ u ∈ D.kInBall k v, w u) := by
  classical
  -- Step 1: Pass to an inclusion-minimal nonempty out-closed set `C` (terminal SCC)!
  let Closed := (Finset.univ : Finset (Finset (Fin n))).filter fun S =>
    S.Nonempty ∧ ∀ u ∈ S, ∀ z : Fin n, D.adj u z = true → z ∈ S
  have hClosed_ne : Closed.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨⟨0, hn⟩, Finset.mem_univ _⟩, fun _ _ _ _ => Finset.mem_univ _⟩⟩
  obtain ⟨C, hCmem, hCmin⟩ := Finset.exists_min_image Closed Finset.card hClosed_ne
  obtain ⟨hCne, hCout⟩ := (Finset.mem_filter.mp hCmem).2
  by_cases hC1 : C.card = 1
  · obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hC1
    have hvC : v ∈ C := hv_eq ▸ Finset.mem_singleton_self v
    have hno : D.outNbrs v = ∅ := by
      ext z; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false]
      intro hvz
      have hzC := hCout v hvC z hvz
      rw [hv_eq, Finset.mem_singleton] at hzC; subst hzC; rw [D.irrefl] at hvz; cases hvz
    exact ⟨v, Or.inl (by rw [hno, Finset.sum_empty])⟩
  · -- `|C| ≥ 2` and `H := D[C]` has `HasNoSinkCut H`!
    let eC : Fin C.card ≃ C := C.equivFin.symm
    let H : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).1)
    have hH_noSink : HasNoSinkCut H := by
      intro S hSne hSlt
      by_contra hno; push Not at hno
      have hSclosed : ∀ u ∈ S, ∀ v : Fin C.card, H.adj u v = true → v ∈ S := fun u hu v huv => by
        by_contra hvS; exact absurd huv (hno u hu v hvS)
      let SC : Finset (Fin n) := S.image (fun i => (eC i).1)
      have hSC_ne : SC.Nonempty := hSne.image _
      have hSC_out : ∀ u ∈ SC, ∀ z : Fin n, D.adj u z = true → z ∈ SC := fun u hu z huz => by
        obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.mp hu
        have hzC : z ∈ C := hCout (eC i).1 (eC i).2 z huz
        let j : Fin C.card := eC.symm ⟨z, hzC⟩
        have hj : (eC j).1 = z := congrArg Subtype.val (eC.apply_symm_apply ⟨z, hzC⟩)
        have hij : H.adj i j = true := by change D.adj (eC i).1 (eC j).1 = true; rwa [hj]
        exact Finset.mem_image.mpr ⟨j, hSclosed i hiS j hij, hj⟩
      have hminC := hCmin SC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSC_ne, hSC_out⟩)
      have hSC_card : SC.card = S.card :=
        Finset.card_image_of_injective _ (fun _ _ h => eC.injective (Subtype.ext h))
      omega
    have hH_out_pos : ∀ i : Fin C.card, (H.outNbrs i).Nonempty := fun i => by
      have hC2 : 1 < C.card := by have := hCne.card_pos; omega
      obtain ⟨u, hu, v, _, huv⟩ := hH_noSink {i} (Finset.singleton_nonempty i) (by simp [hC2])
      rw [Finset.mem_singleton.mp hu] at huv
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
    let wH : Fin C.card → ℝ := fun i => w (eC i).1
    have hwH : ∀ i, 0 < wH i := fun i => hw (eC i).1
    let dw : Fin C.card → ℝ := fun i => ∑ j ∈ H.outNbrs i, wH j
    have hdw_pos : ∀ i, 0 < dw i := fun i => Finset.sum_pos (fun j _ => hwH j) (hH_out_pos i)
    let P : Fin C.card → Fin C.card → ℝ := fun i j => if H.adj i j = true then wH j / dw i else 0
    have hP_nn : ∀ i j, 0 ≤ P i j := fun i j => by
      dsimp only [P]; split_ifs
      · exact div_nonneg (le_of_lt (hwH j)) (le_of_lt (hdw_pos i))
      · exact le_rfl
    have hP_row : ∀ i, ∑ j : Fin C.card, P i j = 1 := fun i => by
      dsimp only [P]
      rw [← Finset.sum_filter, show Finset.univ.filter (fun j => H.adj i j = true) = H.outNbrs i from rfl,
        ← Finset.sum_div, div_self (ne_of_gt (hdw_pos i))]
    obtain ⟨π, hπ_nn, hπ_sum, hstat⟩ := exists_stationary_dist_of_stochastic hCne.card_pos P hP_nn hP_row
    have hπ_pos : ∀ i : Fin C.card, 0 < π i :=
      stationary_dist_pos_of_noSinkCut H hH_noSink P hP_nn
        (fun i j hij => by dsimp only [P]; simp only [hij, ↓reduceIte]; exact div_pos (hwH j) (hdw_pos i))
        π hπ_nn hπ_sum hstat
    -- Step 2: 3-line KL proof that for ALL `t ≥ 1`, `H_1^(w)(X_t | X_0) ≥ ∑ x, π x * log (dw x)`!
    have hEnt_t : ∀ t : ℕ, 1 ≤ t →
        ∑ x : Fin C.card, π x * Real.log (dw x) ≤
          - ∑ u : Fin C.card, ∑ v : Fin C.card,
              if kernelPow P t u v = 0 then 0
              else π u * kernelPow P t u v * Real.log (kernelPow P t u v / wH v) := by
      intro t ht
      obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
      -- Every `(u, x, v)` with `kernelPow P r u x > 0` and `P x v > 0` obeys `log(P x v / P^{r+1} u v) ≥ 1 - P^{r+1} u v / P x v`!
      have hterm : ∀ u x v : Fin C.card,
          (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
           else π u * kernelPow P r u x * P x v * Real.log (P x v / kernelPow P (r + 1) u v)) ≥
          π u * kernelPow P r u x * P x v - π u * kernelPow P r u x * kernelPow P (r + 1) u v := fun u x v => by
        by_cases h0 : kernelPow P r u x = 0 ∨ P x v = 0
        · simp only [h0, ↓reduceIte]
          rcases h0 with h1 | h2
          · rw [h1]; simp
          · rw [h2, mul_zero, zero_sub]
            exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (hπ_nn u) (kernelPow_nn P hP_nn r u x)) (kernelPow_nn P hP_nn (r + 1) u v))
        · simp only [h0, ↓reduceIte]
          push Not at h0
          have h1pos : 0 < kernelPow P r u x := lt_of_le_of_ne (kernelPow_nn P hP_nn r u x) (Ne.symm h0.1)
          have h2pos : 0 < P x v := lt_of_le_of_ne (hP_nn x v) (Ne.symm h0.2)
          have h3pos : 0 < kernelPow P (r + 1) u v := by
            have hle : kernelPow P r u x * P x v ≤ ∑ z : Fin C.card, kernelPow P r u z * P z v :=
              Finset.single_le_sum (fun z _ => mul_nonneg (kernelPow_nn P hP_nn r u z) (hP_nn z v)) (Finset.mem_univ x)
            exact lt_of_lt_of_le (mul_pos h1pos h2pos) hle
          have hlog := Real.log_le_sub_one_of_pos (div_pos h3pos h2pos)
          have hinv : Real.log (P x v / kernelPow P (r + 1) u v) = - Real.log (kernelPow P (r + 1) u v / P x v) := by
            rw [← Real.log_inv, inv_div]
          have hlog' : 1 - kernelPow P (r + 1) u v / P x v ≤ Real.log (P x v / kernelPow P (r + 1) u v) := by linarith
          have hmul := mul_le_mul_of_nonneg_left hlog' (mul_nonneg (mul_nonneg (hπ_nn u) (le_of_lt h1pos)) (le_of_lt h2pos))
          have hsimp : π u * kernelPow P r u x * P x v * (1 - kernelPow P (r + 1) u v / P x v) =
              π u * kernelPow P r u x * P x v - π u * kernelPow P r u x * kernelPow P (r + 1) u v := by
            field_simp [ne_of_gt h2pos]
          linarith
      have hsum_nn : 0 ≤ ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card,
          (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
           else π u * kernelPow P r u x * P x v * Real.log (P x v / kernelPow P (r + 1) u v)) := by
        have h1 : ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card,
            (π u * kernelPow P r u x * P x v - π u * kernelPow P r u x * kernelPow P (r + 1) u v) = 0 := by
          simp_rw [Finset.sum_sub_distrib]
          have hA : ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card, π u * kernelPow P r u x * P x v = 1 := by
            calc ∑ u, ∑ v, ∑ x, π u * kernelPow P r u x * P x v
                = ∑ u, ∑ v, π u * kernelPow P (r + 1) u v :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                    dsimp [kernelPow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
              _ = ∑ u, π u * ∑ v, kernelPow P (r + 1) u v := Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ u, π u := Finset.sum_congr rfl fun u _ => by rw [kernelPow_row P hP_row (r + 1) u, mul_one]
              _ = 1 := hπ_sum
          have hB : ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card,
              π u * kernelPow P r u x * kernelPow P (r + 1) u v = 1 := by
            calc ∑ u, ∑ v, ∑ x, π u * kernelPow P r u x * kernelPow P (r + 1) u v
                = ∑ u, ∑ v, (π u * kernelPow P (r + 1) u v) * ∑ x, kernelPow P r u x :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
              _ = ∑ u, ∑ v, π u * kernelPow P (r + 1) u v :=
                  Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [kernelPow_row P hP_row r u, mul_one]
              _ = ∑ u, π u * ∑ v, kernelPow P (r + 1) u v := Finset.sum_congr rfl fun u _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ u, π u := Finset.sum_congr rfl fun u _ => by rw [kernelPow_row P hP_row (r + 1) u, mul_one]
              _ = 1 := hπ_sum
          linarith
        calc (0 : ℝ) = ∑ u, ∑ v, ∑ x, (π u * kernelPow P r u x * P x v - π u * kernelPow P r u x * kernelPow P (r + 1) u v) := h1.symm
          _ ≤ _ := Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => hterm u x v
      -- Now split `log(P x v / P^{r+1} u v) = - log (dw x) - log (P^{r+1} u v / wH v)`!
      have hsplit : ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card,
          (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
           else π u * kernelPow P r u x * P x v * Real.log (P x v / kernelPow P (r + 1) u v)) =
          (- ∑ x : Fin C.card, π x * Real.log (dw x)) -
          (∑ u : Fin C.card, ∑ v : Fin C.card,
            if kernelPow P (r + 1) u v = 0 then 0
            else π u * kernelPow P (r + 1) u v * Real.log (kernelPow P (r + 1) u v / wH v)) := by
        have hinner : ∀ u v : Fin C.card,
            ∑ x : Fin C.card, (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
              else π u * kernelPow P r u x * P x v * Real.log (P x v / kernelPow P (r + 1) u v)) =
            (∑ x : Fin C.card, - (π u * kernelPow P r u x * P x v * Real.log (dw x))) -
            (if kernelPow P (r + 1) u v = 0 then 0
             else π u * kernelPow P (r + 1) u v * Real.log (kernelPow P (r + 1) u v / wH v)) := fun u v => by
          by_cases h0 : kernelPow P (r + 1) u v = 0
          · have hall0 : ∀ x : Fin C.card, kernelPow P r u x = 0 ∨ P x v = 0 := fun x => by
              have hle : kernelPow P r u x * P x v ≤ ∑ z, kernelPow P r u z * P z v :=
                Finset.single_le_sum (fun z _ => mul_nonneg (kernelPow_nn P hP_nn r u z) (hP_nn z v)) (Finset.mem_univ x)
              have heq0 : kernelPow P r u x * P x v = 0 :=
                le_antisymm (hle.trans (le_of_eq h0)) (mul_nonneg (kernelPow_nn P hP_nn r u x) (hP_nn x v))
              exact mul_eq_zero.mp heq0
            simp only [h0, ↓reduceIte, sub_zero]
            have hL : ∑ x : Fin C.card, (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
                else π u * kernelPow P r u x * P x v * Real.log (P x v / 0)) = 0 :=
              Finset.sum_eq_zero fun x _ => by simp only [hall0 x, ↓reduceIte]
            have hR : ∑ x : Fin C.card, - (π u * kernelPow P r u x * P x v * Real.log (dw x)) = 0 :=
              Finset.sum_eq_zero fun x _ => (hall0 x).elim (fun h1 => by simp [h1]) (fun h2 => by simp [h2])
            linarith
          · simp only [h0, ↓reduceIte]
            have h3pos : 0 < kernelPow P (r + 1) u v :=
              lt_of_le_of_ne (kernelPow_nn P hP_nn (r + 1) u v) (Ne.symm h0)
            have hterm_eq : ∀ x : Fin C.card,
                (if kernelPow P r u x = 0 ∨ P x v = 0 then (0 : ℝ)
                 else π u * kernelPow P r u x * P x v * Real.log (P x v / kernelPow P (r + 1) u v)) =
                - (π u * kernelPow P r u x * P x v * Real.log (dw x)) -
                π u * kernelPow P r u x * P x v * Real.log (kernelPow P (r + 1) u v / wH v) := fun x => by
              by_cases hx : kernelPow P r u x = 0 ∨ P x v = 0
              · simp only [hx, ↓reduceIte]
                exact hx.elim (fun h1 => by simp [h1]) (fun h2 => by simp [h2])
              · simp only [hx, ↓reduceIte]; push Not at hx
                have hPxv : P x v = wH v / dw x := by
                  dsimp only [P]; split_ifs with hadj
                  · rfl
                  · exfalso; apply hx.2; dsimp only [P]; simp [hadj]
                have hratio : P x v / kernelPow P (r + 1) u v =
                    (dw x)⁻¹ / (kernelPow P (r + 1) u v / wH v) := by
                  rw [hPxv]; field_simp [ne_of_gt (hdw_pos x), ne_of_gt (hwH v), ne_of_gt h3pos]
                rw [hratio, Real.log_div (ne_of_gt (inv_pos.mpr (hdw_pos x))) (ne_of_gt (div_pos h3pos (hwH v))),
                  Real.log_inv]
                ring
            rw [Finset.sum_congr rfl fun x _ => hterm_eq x, Finset.sum_sub_distrib]
            congr 1
            rw [← Finset.sum_mul]; congr 1
            dsimp [kernelPow]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
        rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hinner u v]
        simp_rw [Finset.sum_sub_distrib]
        congr 1
        simp_rw [Finset.sum_neg_distrib]
        exact congrArg Neg.neg (by
          calc ∑ u : Fin C.card, ∑ v : Fin C.card, ∑ x : Fin C.card, π u * kernelPow P r u x * P x v * Real.log (dw x)
              = ∑ u, ∑ x, ∑ v, (π u * kernelPow P r u x * Real.log (dw x)) * P x v :=
                Finset.sum_congr rfl fun u _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun v _ => by ring
            _ = ∑ u, ∑ x, π u * kernelPow P r u x * Real.log (dw x) :=
                Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => by
                  rw [← Finset.mul_sum, hP_row x, mul_one]
            _ = ∑ x, (∑ u, π u * kernelPow P r u x) * Real.log (dw x) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => (Finset.sum_mul _ _ _).symm
            _ = ∑ x, π x * Real.log (dw x) := Finset.sum_congr rfl fun x _ => by rw [kernelPow_stat P π hstat r x])
      linarith
    -- Step 3: For each `v : Fin C.card`, define `νH v u := (1/k) * ∑ t ∈ Icc 1 k, π u * kernelPow P t u v / π v`!
    let revP : ℕ → Fin C.card → Fin C.card → ℝ := fun t v u => π u * kernelPow P t u v / π v
    let νH : Fin C.card → Fin C.card → ℝ := fun v u => (∑ t ∈ Finset.Icc 1 k, revP t v u) / (k : ℝ)
    have hrevP_nn : ∀ t v u, 0 ≤ revP t v u := fun t v u =>
      div_nonneg (mul_nonneg (hπ_nn u) (kernelPow_nn P hP_nn t u v)) (le_of_lt (hπ_pos v))
    have hrevP_sum : ∀ t v, ∑ u : Fin C.card, revP t v u = 1 := fun t v => by
      dsimp only [revP]; rw [← Finset.sum_div, kernelPow_stat P π hstat t v, div_self (ne_of_gt (hπ_pos v))]
    -- By `KShortcutFree D k`, for fixed `(v, u)`, AT MOST ONE `t ∈ Icc 1 k` has `revP t v u > 0`!
    have hdisj_t : ∀ v u : Fin C.card, ∀ s t : ℕ, s ∈ Finset.Icc 1 k → t ∈ Finset.Icc 1 k →
        s ≠ t → revP s v u = 0 ∨ revP t v u = 0 := fun v u s t hs ht hne => by
      by_contra hboth; push Not at hboth
      have hs_pos : 0 < kernelPow P s u v := by
        by_contra hle
        have h0 : kernelPow P s u v = 0 := le_antisymm (not_lt.mp hle) (kernelPow_nn P hP_nn s u v)
        exact hboth.1 (by dsimp [revP]; rw [h0, mul_zero, zero_div])
      have ht_pos : 0 < kernelPow P t u v := by
        by_contra hle
        have h0 : kernelPow P t u v = 0 := le_antisymm (not_lt.mp hle) (kernelPow_nn P hP_nn t u v)
        exact hboth.2 (by dsimp [revP]; rw [h0, mul_zero, zero_div])
      have hsuppP : ∀ a b, 0 < P a b → H.adj a b = true := fun a b h => by
        dsimp only [P] at h; split_ifs at h with ha
        · exact ha
        · linarith
      have hws : D.hasWalk s (eC u).1 (eC v).1 :=
        inducedDigraph_hasWalk D (fun i => (eC i).1) s u v (kernelPow_pos_implies_walk H P hsuppP hP_nn s u v hs_pos)
      have hwt : D.hasWalk t (eC u).1 (eC v).1 :=
        inducedDigraph_hasWalk D (fun i => (eC i).1) t u v (kernelPow_pos_implies_walk H P hsuppP hP_nn t u v ht_pos)
      have hsI := Finset.mem_Icc.mp hs; have htI := Finset.mem_Icc.mp ht
      by_cases hlt : s < t
      · exact Finset.disjoint_left.mp (hsf (eC v).1 s t hsI.1 hlt htI.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩)
      · exact Finset.disjoint_left.mp (hsf (eC v).1 t s htI.1 (by omega) hsI.2)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hws⟩)
    -- Therefore `weightedShannonEntropy wH (νH v) = log k + (1/k) * ∑ t ∈ Icc 1 k, (- ∑ u, revP t v u * log(revP t v u / wH u))`!
    have hEnt_ν : ∀ v : Fin C.card,
        weightedShannonEntropy wH (νH v) =
          Real.log (k : ℝ) + (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k,
            (- ∑ u : Fin C.card, if revP t v u = 0 then 0 else revP t v u * Real.log (revP t v u / wH u)) := fun v => by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hterm : ∀ u : Fin C.card,
          (if νH v u = 0 then (0 : ℝ) else νH v u * Real.log (νH v u / wH u)) =
          (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k,
            (if revP t v u = 0 then 0 else revP t v u * (Real.log (revP t v u / wH u) - Real.log (k : ℝ))) := fun u => by
        by_cases hex : ∃ t0 ∈ Finset.Icc 1 k, revP t0 v u ≠ 0
        · obtain ⟨t0, ht0, hne0⟩ := hex
          have hother : ∀ t ∈ Finset.Icc 1 k, t ≠ t0 → revP t v u = 0 := fun t ht hne =>
            (hdisj_t v u t t0 ht ht0 hne).resolve_right hne0
          have hν_eq : νH v u = revP t0 v u / (k : ℝ) := by
            dsimp only [νH]; congr 1
            rw [Finset.sum_eq_single t0 (fun t ht hne => hother t ht hne) (fun h => absurd ht0 h)]
          have hν_ne : νH v u ≠ 0 := by rw [hν_eq]; exact div_ne_zero hne0 (ne_of_gt hk_pos)
          have hr_pos : 0 < revP t0 v u := lt_of_le_of_ne (hrevP_nn t0 v u) (Ne.symm hne0)
          simp only [hν_ne, ↓reduceIte]
          rw [Finset.sum_eq_single t0 (fun t ht hne => by simp only [hother t ht hne, ↓reduceIte])
            (fun h => absurd ht0 h)]
          simp only [hne0, ↓reduceIte, hν_eq]
          have hdiv : revP t0 v u / (k : ℝ) / wH u = (revP t0 v u / wH u) / (k : ℝ) := by ring
          rw [hdiv, Real.log_div (ne_of_gt (div_pos hr_pos (hwH u))) (ne_of_gt hk_pos)]
          ring
        · push Not at hex
          have hν0 : νH v u = 0 := by
            dsimp only [νH]; rw [Finset.sum_eq_zero fun t ht => hex t ht, zero_div]
          simp only [hν0, ↓reduceIte]
          rw [Finset.sum_eq_zero fun t ht => by simp only [hex t ht, ↓reduceIte], mul_zero]
      dsimp only [weightedShannonEntropy]
      rw [Finset.sum_congr rfl fun u _ => hterm u, ← Finset.mul_sum, Finset.sum_comm]
      have hsub : ∑ t ∈ Finset.Icc 1 k, ∑ u : Fin C.card,
          (if revP t v u = 0 then (0 : ℝ) else revP t v u * (Real.log (revP t v u / wH u) - Real.log (k : ℝ))) =
          (∑ t ∈ Finset.Icc 1 k, ∑ u : Fin C.card,
            if revP t v u = 0 then (0 : ℝ) else revP t v u * Real.log (revP t v u / wH u)) -
          (k : ℝ) * Real.log (k : ℝ) := by
        have h1 : ∀ t ∈ Finset.Icc 1 k,
            ∑ u : Fin C.card, (if revP t v u = 0 then (0 : ℝ) else revP t v u * (Real.log (revP t v u / wH u) - Real.log (k : ℝ))) =
            (∑ u : Fin C.card, if revP t v u = 0 then (0 : ℝ) else revP t v u * Real.log (revP t v u / wH u)) -
            Real.log (k : ℝ) := fun t _ => by
          have heq : ∀ u : Fin C.card,
              (if revP t v u = 0 then (0 : ℝ) else revP t v u * (Real.log (revP t v u / wH u) - Real.log (k : ℝ))) =
              (if revP t v u = 0 then (0 : ℝ) else revP t v u * Real.log (revP t v u / wH u)) -
              revP t v u * Real.log (k : ℝ) := fun u => by
            split_ifs with h
            · simp [h]
            · ring
          rw [Finset.sum_congr rfl fun u _ => heq u, Finset.sum_sub_distrib, ← Finset.sum_mul, hrevP_sum t v, one_mul]
        rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      rw [hsub, Finset.sum_neg_distrib]; field_simp [ne_of_gt hk_pos]; ring
    -- Step 4: Average `weightedShannonEntropy wH (νH v) - log (k * dw v)` over `v ~ π`: `≥ 0`!
    have havg : 0 ≤ ∑ v : Fin C.card, π v * (weightedShannonEntropy wH (νH v) - Real.log ((k : ℝ) * dw v)) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      -- Time-reversal entropy identity: `∑ v π v * H_1^(w)(X_{-t} | X_0 = v) = H_1^(w)(X_t | X_0)`!
      have hrev_eq : ∀ t : ℕ,
          ∑ v : Fin C.card, π v * (- ∑ u : Fin C.card,
            if revP t v u = 0 then 0 else revP t v u * Real.log (revP t v u / wH u)) =
          - ∑ u : Fin C.card, ∑ v : Fin C.card,
            if kernelPow P t u v = 0 then 0
            else π u * kernelPow P t u v * Real.log (kernelPow P t u v / wH v) := fun t => by
        -- Compare `- ∑ v ∑ u π v * revP t v u * log(revP t v u / wH u)` and `- ∑ u ∑ v π u * P^t u v * log(P^t u v / wH v)`:
        -- `revP t v u / wH u = (P^t u v / wH v) * ((π u / wH u) / (π v / wH v))`!
        have hpt : ∀ u v : Fin C.card,
            (if revP t v u = 0 then (0 : ℝ) else π v * revP t v u * Real.log (revP t v u / wH u)) =
            (if kernelPow P t u v = 0 then (0 : ℝ) else π u * kernelPow P t u v * Real.log (kernelPow P t u v / wH v)) +
            π u * kernelPow P t u v * (Real.log (π u / wH u) - Real.log (π v / wH v)) := fun u v => by
          have hiff : revP t v u = 0 ↔ kernelPow P t u v = 0 := by
            dsimp only [revP]
            constructor
            · intro h; rcases div_eq_zero_iff.mp h with h1 | h2
              · exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt (hπ_pos u))
              · exact absurd h2 (ne_of_gt (hπ_pos v))
            · intro h; rw [h, mul_zero, zero_div]
          by_cases h0 : kernelPow P t u v = 0
          · have h0' : revP t v u = 0 := hiff.mpr h0
            simp only [h0, h0', ↓reduceIte, mul_zero, zero_mul, add_zero]
          · have h0' : revP t v u ≠ 0 := fun h => h0 (hiff.mp h)
            simp only [h0, h0', ↓reduceIte]
            have hpt_pos : 0 < kernelPow P t u v := lt_of_le_of_ne (kernelPow_nn P hP_nn t u v) (Ne.symm h0)
            have hcancel : π v * revP t v u = π u * kernelPow P t u v := by
              dsimp only [revP]; field_simp [ne_of_gt (hπ_pos v)]
            have hratio : revP t v u / wH u = (kernelPow P t u v / wH v) * ((π u / wH u) / (π v / wH v)) := by
              dsimp only [revP]; field_simp [ne_of_gt (hπ_pos v), ne_of_gt (hwH u), ne_of_gt (hwH v)]
            rw [hcancel, hratio, Real.log_mul (ne_of_gt (div_pos hpt_pos (hwH v)))
              (ne_of_gt (div_pos (div_pos (hπ_pos u) (hwH u)) (div_pos (hπ_pos v) (hwH v)))),
              Real.log_div (ne_of_gt (div_pos (hπ_pos u) (hwH u))) (ne_of_gt (div_pos (hπ_pos v) (hwH v)))]
            ring
        have hzero : ∑ u : Fin C.card, ∑ v : Fin C.card,
            π u * kernelPow P t u v * (Real.log (π u / wH u) - Real.log (π v / wH v)) = 0 := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hA : ∑ u : Fin C.card, ∑ v : Fin C.card, π u * kernelPow P t u v * Real.log (π u / wH u) =
              ∑ u : Fin C.card, π u * Real.log (π u / wH u) :=
            Finset.sum_congr rfl fun u _ => by
              calc ∑ v, π u * kernelPow P t u v * Real.log (π u / wH u)
                  = (π u * Real.log (π u / wH u)) * ∑ v, kernelPow P t u v := by
                    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun v _ => by ring
                _ = π u * Real.log (π u / wH u) := by rw [kernelPow_row P hP_row t u, mul_one]
          have hB : ∑ u : Fin C.card, ∑ v : Fin C.card, π u * kernelPow P t u v * Real.log (π v / wH v) =
              ∑ v : Fin C.card, π v * Real.log (π v / wH v) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_mul, kernelPow_stat P π hstat t v]
          linarith
        have hsum_eq : ∑ v : Fin C.card, ∑ u : Fin C.card,
            (if revP t v u = 0 then (0 : ℝ) else π v * revP t v u * Real.log (revP t v u / wH u)) =
            ∑ u : Fin C.card, ∑ v : Fin C.card,
            (if kernelPow P t u v = 0 then (0 : ℝ) else π u * kernelPow P t u v * Real.log (kernelPow P t u v / wH v)) := by
          rw [Finset.sum_comm]
          rw [Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpt u v]
          simp_rw [Finset.sum_add_distrib]; linarith
        calc ∑ v, π v * (- ∑ u, if revP t v u = 0 then (0 : ℝ) else revP t v u * Real.log (revP t v u / wH u))
            = - ∑ v, ∑ u, if revP t v u = 0 then (0 : ℝ) else π v * revP t v u * Real.log (revP t v u / wH u) := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun v _ => ?_
              rw [mul_neg, Finset.mul_sum]; congr 1
              exact Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
          _ = - ∑ u, ∑ v, if kernelPow P t u v = 0 then (0 : ℝ) else π u * kernelPow P t u v * Real.log (kernelPow P t u v / wH v) :=
              congrArg Neg.neg hsum_eq
      have hterm_avg : ∑ v : Fin C.card, π v * (weightedShannonEntropy wH (νH v) - Real.log ((k : ℝ) * dw v)) =
          (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k,
            ((∑ v : Fin C.card, π v * (- ∑ u : Fin C.card,
              if revP t v u = 0 then 0 else revP t v u * Real.log (revP t v u / wH u))) -
            ∑ x : Fin C.card, π x * Real.log (dw x)) := by
        have h1 : ∀ v : Fin C.card,
            π v * (weightedShannonEntropy wH (νH v) - Real.log ((k : ℝ) * dw v)) =
            (1 / (k : ℝ)) * ∑ t ∈ Finset.Icc 1 k,
              (π v * (- ∑ u : Fin C.card, if revP t v u = 0 then 0 else revP t v u * Real.log (revP t v u / wH u))) -
            π v * Real.log (dw v) := fun v => by
          rw [hEnt_ν v, Real.log_mul (ne_of_gt hk_pos) (ne_of_gt (hdw_pos v)), ← Finset.mul_sum]; ring
        rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm]
        rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
        simp only [Nat.add_sub_cancel, nsmul_eq_mul]
        field_simp [ne_of_gt hk_pos]
      rw [hterm_avg]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t ht => ?_)
      rw [hrev_eq t]; linarith [hEnt_t t (Finset.mem_Icc.mp ht).1]
    -- Step 5: Pick `v0 : Fin C.card` with `Real.log (k * dw v0) ≤ weightedShannonEntropy wH (νH v0)` and lift to `D`!
    have hex_v0 : ∃ v0 : Fin C.card, Real.log ((k : ℝ) * dw v0) ≤ weightedShannonEntropy wH (νH v0) := by
      by_contra hall; push Not at hall
      have hneg : ∑ v : Fin C.card, π v * (weightedShannonEntropy wH (νH v) - Real.log ((k : ℝ) * dw v)) < 0 :=
        Finset.sum_neg (fun v _ => mul_neg_of_pos_of_neg (hπ_pos v) (by linarith [hall v]))
          (Finset.univ_nonempty_iff.mpr ⟨⟨0, hCne.card_pos⟩⟩)
      linarith
    obtain ⟨v0, hv0⟩ := hex_v0
    let v : Fin n := (eC v0).1
    let ν : Fin n → ℝ := fun u => if hu : u ∈ C then νH v0 (eC.symm ⟨u, hu⟩) else 0
    have hν_nn : ∀ u, 0 ≤ ν u := fun u => by
      dsimp only [ν]; split_ifs with hu
      · exact div_nonneg (Finset.sum_nonneg fun t _ => hrevP_nn t v0 _) (by positivity)
      · exact le_rfl
    have hν_sum : ∑ u : Fin n, ν u = 1 := by
      have hsumC : ∑ u : Fin n, ν u = ∑ i : Fin C.card, νH v0 i := by
        calc ∑ u : Fin n, ν u = ∑ u ∈ C, ν u :=
              (Finset.sum_subset (Finset.subset_univ C) fun u _ hu => by dsimp [ν]; simp [hu]).symm
          _ = ∑ i : Fin C.card, ν (eC i).1 := by
              refine (Finset.sum_bij (fun i _ => (eC i).1) (fun i _ => (eC i).2)
                (fun _ _ _ _ h => eC.injective (Subtype.ext h))
                (fun u hu => ⟨eC.symm ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (eC.apply_symm_apply ⟨u, hu⟩)⟩)
                (fun _ _ => rfl)).symm
          _ = ∑ i : Fin C.card, νH v0 i := Finset.sum_congr rfl fun i _ => by
              dsimp only [ν]; simp only [(eC i).2, ↓reduceDIte]
              congr 1; exact eC.symm_apply_apply i
      rw [hsumC]; dsimp only [νH]; rw [← Finset.sum_div, Finset.sum_comm]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [Finset.sum_congr rfl fun t _ => hrevP_sum t v0, Finset.sum_const, Nat.card_Icc]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, mul_one, div_self (ne_of_gt hk_pos)]
    have hν_supp : ∀ u : Fin n, 0 < ν u → u ∈ D.kInBall k v := fun u hpos => by
      have huC : u ∈ C := by by_contra h; dsimp [ν] at hpos; simp [h] at hpos
      dsimp only [ν] at hpos; simp only [huC, ↓reduceDIte] at hpos
      have hsum_pos : 0 < ∑ t ∈ Finset.Icc 1 k, revP t v0 (eC.symm ⟨u, huC⟩) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        exact (div_pos_iff_of_pos_right hk_pos).mp hpos
      have hex_t : ∃ t ∈ Finset.Icc 1 k, 0 < revP t v0 (eC.symm ⟨u, huC⟩) := by
        by_contra hall; push Not at hall
        have := Finset.sum_nonpos fun t ht => hall t ht; linarith
      obtain ⟨t, ht, hrt⟩ := hex_t
      have ht_pos : 0 < kernelPow P t (eC.symm ⟨u, huC⟩) v0 := by
        by_contra hle
        have h0 : kernelPow P t (eC.symm ⟨u, huC⟩) v0 = 0 :=
          le_antisymm (not_lt.mp hle) (kernelPow_nn P hP_nn t _ _)
        dsimp [revP] at hrt; rw [h0, mul_zero, zero_div] at hrt; linarith
      have hsuppP : ∀ a b, 0 < P a b → H.adj a b = true := fun a b h => by
        dsimp only [P] at h; split_ifs at h with ha
        · exact ha
        · linarith
      have hwH' := kernelPow_pos_implies_walk H P hsuppP hP_nn t (eC.symm ⟨u, huC⟩) v0 ht_pos
      have hwD := inducedDigraph_hasWalk D (fun i => (eC i).1) t (eC.symm ⟨u, huC⟩) v0 hwH'
      rw [congrArg Subtype.val (eC.apply_symm_apply ⟨u, huC⟩)] at hwD
      have htI := Finset.mem_Icc.mp ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff k u v).mpr ⟨t, htI.1, htI.2, hwD⟩⟩
    have hEnt_eq : weightedShannonEntropy w ν = weightedShannonEntropy wH (νH v0) := by
      dsimp only [weightedShannonEntropy]; congr 1
      calc ∑ u : Fin n, (if ν u = 0 then (0 : ℝ) else ν u * Real.log (ν u / w u))
          = ∑ u ∈ C, (if ν u = 0 then (0 : ℝ) else ν u * Real.log (ν u / w u)) :=
            (Finset.sum_subset (Finset.subset_univ C) fun u _ hu => by dsimp [ν]; simp [hu]).symm
        _ = ∑ i : Fin C.card, (if ν (eC i).1 = 0 then (0 : ℝ) else ν (eC i).1 * Real.log (ν (eC i).1 / w (eC i).1)) :=
            (Finset.sum_bij (fun i _ => (eC i).1) (fun i _ => (eC i).2)
              (fun _ _ _ _ h => eC.injective (Subtype.ext h))
              (fun u hu => ⟨eC.symm ⟨u, hu⟩, Finset.mem_univ _, congrArg Subtype.val (eC.apply_symm_apply ⟨u, hu⟩)⟩)
              (fun _ _ => rfl)).symm
        _ = ∑ i : Fin C.card, (if νH v0 i = 0 then (0 : ℝ) else νH v0 i * Real.log (νH v0 i / wH i)) :=
            Finset.sum_congr rfl fun i _ => by
              have hνi : ν (eC i).1 = νH v0 i := by
                dsimp only [ν]; simp only [(eC i).2, ↓reduceDIte]; congr 1; exact eC.symm_apply_apply i
              rw [hνi]
    have hdw_eq : dw v0 = ∑ u ∈ D.outNbrs v, w u := by
      refine Finset.sum_bij (fun j _ => (eC j).1)
        (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h => eC.injective (Subtype.ext h))
        (fun u hu => ?_) (fun _ _ => rfl)
      have hvu := (Finset.mem_filter.mp hu).2
      have huC : u ∈ C := hCout v (eC v0).2 u hvu
      exact ⟨eC.symm ⟨u, huC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change D.adj v (eC (eC.symm ⟨u, huC⟩)).1 = true
        rw [congrArg Subtype.val (eC.apply_symm_apply ⟨u, huC⟩)]; exact hvu⟩,
        congrArg Subtype.val (eC.apply_symm_apply ⟨u, huC⟩)⟩
    have hlow : (k : ℝ) * (∑ u ∈ D.outNbrs v, w u) ≤ Real.exp (weightedShannonEntropy w ν) := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [← hdw_eq, ← Real.exp_log (mul_pos hk_pos (hdw_pos v0)), hEnt_eq]
      exact Real.exp_le_exp.mpr hv0
    -- Upper bound `exp (H_1^(w)(ν)) ≤ ∑_{u ∈ B_k⁻(v)} w u` via `log(w u / ν u) ≤ w u / ν u - 1`!
    have hup : Real.exp (weightedShannonEntropy w ν) ≤ ∑ u ∈ D.kInBall k v, w u := by
      have hB_pos : 0 < ∑ u ∈ D.kInBall k v, w u := by
        have hex_u : ∃ u, 0 < ν u := by
          by_contra hall; push Not at hall
          have h0 : ∑ u : Fin n, ν u = 0 := Finset.sum_eq_zero fun u _ => le_antisymm (hall u) (hν_nn u)
          linarith [hν_sum]
        obtain ⟨u, hu⟩ := hex_u
        exact Finset.sum_pos (fun x _ => hw x) ⟨u, hν_supp u hu⟩
      rw [← Real.exp_log hB_pos]
      refine Real.exp_le_exp.mpr ?_
      have hle : weightedShannonEntropy w ν - Real.log (∑ u ∈ D.kInBall k v, w u) ≤ 0 := by
        have h1 : ∀ u : Fin n,
            (if ν u = 0 then (0 : ℝ) else - (ν u * Real.log (ν u / w u)) - ν u * Real.log (∑ x ∈ D.kInBall k v, w x)) ≤
            (if u ∈ D.kInBall k v then w u / (∑ x ∈ D.kInBall k v, w x) else 0) - ν u := fun u => by
          by_cases h0 : ν u = 0
          · simp only [h0, ↓reduceIte, sub_zero]; split_ifs
            · exact div_nonneg (le_of_lt (hw u)) (le_of_lt hB_pos)
            · exact le_rfl
          · simp only [h0, ↓reduceIte]
            have hpos : 0 < ν u := lt_of_le_of_ne (hν_nn u) (Ne.symm h0)
            have huB : u ∈ D.kInBall k v := hν_supp u hpos
            simp only [huB, ↓reduceIte]
            have hlog := Real.log_le_sub_one_of_pos (div_pos (div_pos (hw u) hB_pos) hpos)
            have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hpos)
            have hL : ν u * Real.log ((w u / ∑ x ∈ D.kInBall k v, w x) / ν u) =
                - (ν u * Real.log (ν u / w u)) - ν u * Real.log (∑ x ∈ D.kInBall k v, w x) := by
              rw [Real.log_div (ne_of_gt (div_pos (hw u) hB_pos)) (ne_of_gt hpos),
                Real.log_div (ne_of_gt (hw u)) (ne_of_gt hB_pos),
                Real.log_div (ne_of_gt hpos) (ne_of_gt (hw u))]
              ring
            have hR : ν u * ((w u / ∑ x ∈ D.kInBall k v, w x) / ν u - 1) =
                w u / ∑ x ∈ D.kInBall k v, w x - ν u := by field_simp [ne_of_gt hpos]
            linarith
        have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => h1 u
        have hL_eq : ∑ u : Fin n, (if ν u = 0 then (0 : ℝ) else - (ν u * Real.log (ν u / w u)) - ν u * Real.log (∑ x ∈ D.kInBall k v, w x)) =
            weightedShannonEntropy w ν - Real.log (∑ x ∈ D.kInBall k v, w x) := by
          have heq : ∀ u : Fin n,
              (if ν u = 0 then (0 : ℝ) else - (ν u * Real.log (ν u / w u)) - ν u * Real.log (∑ x ∈ D.kInBall k v, w x)) =
              - (if ν u = 0 then (0 : ℝ) else ν u * Real.log (ν u / w u)) - ν u * Real.log (∑ x ∈ D.kInBall k v, w x) := fun u => by
            split_ifs with h <;> simp [h]
          rw [Finset.sum_congr rfl fun u _ => heq u, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
            ← Finset.sum_mul, hν_sum, one_mul]; rfl
        have hR_eq : ∑ u : Fin n, ((if u ∈ D.kInBall k v then w u / ∑ x ∈ D.kInBall k v, w x else 0) - ν u) = 0 := by
          rw [Finset.sum_sub_distrib, hν_sum, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
            div_self (ne_of_gt hB_pos), sub_self]
        linarith
      linarith
    exact ⟨v, Or.inr ⟨ν, hν_nn, hν_sum, hν_supp, hlow, hup⟩⟩

/-- **4-Line Min-In-Degree Weighted `τ*` Closure on ALL `k`-Shortcut-Free Digraphs (`V60` Thm 4D):**
    If `D` is `k`-shortcut-free (`k ≥ 1`) with positive weights `w > 0` and every vertex has positive
    weighted in-degree, then at a minimum weighted in-degree vertex `v*`, every fractional
    transversal `z` of `ℋ_k⁻(v*)` satisfies `d_w⁻(v*) ≤ ∑ u ∈ B_k⁻(v*), w u * z u`!
    In particular, every weighted-Eulerian `k`-shortcut-free digraph satisfies weighted `τ*` / `HallPred`! -/
theorem minInDeg_kShortcutFree_weighted_tauStar {n k : ℕ} (hn : 0 < n) (_hk : 1 ≤ k)
    (D : OrientedDigraph n) (hfree : ¬D.hasDirectedCycleLe k) (hsf : KShortcutFree D k)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 < w u)
    (hin : ∀ u : Fin n, (D.inNbrs u).Nonempty) :
    ∃ vStar : Fin n,
      (∀ u : Fin n, ∑ x ∈ D.inNbrs vStar, w x ≤ ∑ x ∈ D.inNbrs u, w x) ∧
      ∀ z : Fin n → ℝ, IsFracTransversal (backWalkVertexSets D k vStar) z →
        ∑ x ∈ D.inNbrs vStar, w x ≤ ∑ u ∈ D.kInBall k vStar, w u * z u := by
  classical
  let dInW : Fin n → ℝ := fun u => ∑ x ∈ D.inNbrs u, w x
  have hdInW_pos : ∀ u, 0 < dInW u := fun u => Finset.sum_pos (fun x _ => hw x) (hin u)
  obtain ⟨vStar, _, hvStar_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin n)) dInW (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  refine ⟨vStar, fun u => hvStar_min u (Finset.mem_univ u), fun z hz => ?_⟩
  let Q : Fin n → Fin n → ℝ := fun u y => if D.adj y u = true then w y / dInW u else 0
  have hQ_nn : ∀ u y, 0 ≤ Q u y := fun u y => by
    dsimp only [Q]; split_ifs
    · exact div_nonneg (le_of_lt (hw y)) (le_of_lt (hdInW_pos u))
    · exact le_rfl
  have hQ_row : ∀ u, ∑ y : Fin n, Q u y = 1 := fun u => by
    dsimp only [Q]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun y => D.adj y u = true) = D.inNbrs u from rfl,
      ← Finset.sum_div, div_self (ne_of_gt (hdInW_pos u))]
  -- By induction on `t ≥ 1`, `kernelPow Q t vStar u ≤ w u / dInW vStar`!
  have hQ_bound : ∀ t : ℕ, 1 ≤ t → ∀ u : Fin n, kernelPow Q t vStar u ≤ w u / dInW vStar := fun t ht u => by
    obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
    dsimp only [kernelPow]
    calc ∑ y : Fin n, kernelPow Q r vStar y * Q y u
        ≤ ∑ y : Fin n, kernelPow Q r vStar y * (w u / dInW vStar) := by
          refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (kernelPow_nn Q hQ_nn r vStar y)
          dsimp only [Q]; split_ifs
          · exact div_le_div_of_nonneg_left (le_of_lt (hw u)) (hdInW_pos vStar) (hvStar_min y (Finset.mem_univ y))
          · exact div_nonneg (le_of_lt (hw u)) (le_of_lt (hdInW_pos vStar))
      _ = (∑ y : Fin n, kernelPow Q r vStar y) * (w u / dInW vStar) := (Finset.sum_mul _ _ _).symm
      _ = w u / dInW vStar := by rw [kernelPow_row Q hQ_row r vStar, one_mul]
  -- Support of `kernelPow Q t vStar u` lies in `exactInReach D t vStar`!
  have hQ_supp : ∀ t u, 0 < kernelPow Q t vStar u → D.hasWalk t u vStar := by
    intro t; induction t with
    | zero =>
        intro u hpos; dsimp [kernelPow] at hpos; split_ifs at hpos with h
        · exact h.symm
        · linarith
    | succ t ih =>
        intro u hpos
        have hex : ∃ y, 0 < kernelPow Q t vStar y * Q y u := by
          by_contra hall; push Not at hall
          have hsum : ∑ y : Fin n, kernelPow Q t vStar y * Q y u ≤ 0 := Finset.sum_nonpos fun y _ => hall y
          dsimp [kernelPow] at hpos; linarith
        obtain ⟨y, hy⟩ := hex
        have h1 : 0 < kernelPow Q t vStar y := by
          by_contra hle
          have h0 : kernelPow Q t vStar y = 0 := le_antisymm (not_lt.mp hle) (kernelPow_nn Q hQ_nn t vStar y)
          rw [h0, zero_mul] at hy; linarith
        have h2 : 0 < Q y u := by
          by_contra hle
          have h0 : Q y u = 0 := le_antisymm (not_lt.mp hle) (hQ_nn y u)
          rw [h0, mul_zero] at hy; linarith
        have huy : D.adj u y = true := by
          dsimp [Q] at h2; split_ifs at h2 with h
          · exact h
          · linarith
        exact ⟨y, huy, ih y h1⟩
  -- For any `k`-walk `f` ending at `vStar`, `∑_{t=1}^k z (f (k - t)) ≥ 1`, so integrating over the `k`-step `Q`-walk gives:
  -- `1 ≤ ∑_{t=1}^k ∑ u, kernelPow Q t vStar u * z u`!
  have hQ_expect : (1 : ℝ) ≤ ∑ t ∈ Finset.Icc 1 k, ∑ u : Fin n, kernelPow Q t vStar u * z u := by
    -- Expand `∑_{f : Fin (k + 1) → Fin n} (if f k = vStar then ∏ i, Q (f (i+1)) (f i) else 0) * (∑ i : Fin k, z (f i))`:
    let Wk : Finset (Fin (k + 1) → Fin n) := Finset.univ.filter fun f =>
      f (Fin.last k) = vStar ∧ ∀ i : Fin k, D.adj (f i.castSucc) (f i.succ) = true
    let prob : (Fin (k + 1) → Fin n) → ℝ := fun f =>
      if f (Fin.last k) = vStar then ∏ i : Fin k, Q (f i.succ) (f i.castSucc) else 0
    have hprob_nn : ∀ f, 0 ≤ prob f := fun f => by
      dsimp only [prob]; split_ifs
      · exact Finset.prod_nonneg fun i _ => hQ_nn _ _
      · exact le_rfl
    have hprob_zero : ∀ f, f ∉ Wk → prob f = 0 := fun f hf => by
      dsimp only [prob]; split_ifs with hlast
      · have hex : ∃ i : Fin k, D.adj (f i.castSucc) (f i.succ) = false := by
          by_contra hall; push Not at hall
          exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlast, fun i => by
            cases h1 : D.adj (f i.castSucc) (f i.succ)
            · exact absurd h1 (hall i)
            · rfl⟩)
        obtain ⟨i0, hi0⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i0) (by dsimp [Q]; simp [hi0])
      · rfl
    -- Inductive marginal of `prob` at coordinate `r` (distance `k - r` from `vStar`)!
    have hmarg : ∀ (m : ℕ) (g : Fin m → Fin n → ℝ) (y : Fin n),
        (∑ f : Fin (m + 1) → Fin n, (if f (Fin.last m) = y then ∏ i : Fin m, Q (f i.succ) (f i.castSucc) else 0)) = 1 ∧
        ∀ (j : Fin m),
          (∑ f : Fin (m + 1) → Fin n,
            (if f (Fin.last m) = y then ∏ i : Fin m, Q (f i.succ) (f i.castSucc) else 0) * g j (f j.castSucc)) =
          ∑ u : Fin n, kernelPow Q (m - j.val) y u * g j u := by
      intro m; induction m with
      | zero =>
          intro g y
          refine ⟨?_, fun j => Fin.elim0 j⟩
          have h1 : (Finset.univ : Finset (Fin 1 → Fin n)).filter (fun f => f 0 = y) = {fun _ => y} := by
            ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => by rw [h]⟩
          rw [← Finset.sum_filter, show Fin.last 0 = 0 from rfl, h1, Finset.sum_singleton]
          simp
      | succ m ih =>
          intro g y
          -- Split `Fin (m + 2) → Fin n` into `(x0 : Fin n, tail : Fin (m + 1) → Fin n)` via `Fin.cons`!
          let eF : (Fin n × (Fin (m + 1) → Fin n)) ≃ (Fin (m + 2) → Fin n) :=
            { toFun := fun p => Fin.cons p.1 p.2
              invFun := fun f => (f 0, fun i => f i.succ)
              left_inv := fun ⟨x0, tl⟩ => by ext <;> simp
              right_inv := fun f => by ext i; cases i using Fin.cases <;> simp }
          have hprod_split : ∀ p : Fin n × (Fin (m + 1) → Fin n),
              (if eF p (Fin.last (m + 1)) = y then ∏ i : Fin (m + 1), Q (eF p i.succ) (eF p i.castSucc) else 0) =
              (if p.2 (Fin.last m) = y then ∏ i : Fin m, Q (p.2 i.succ) (p.2 i.castSucc) else 0) * Q (p.2 0) p.1 := fun p => by
            have hlast : eF p (Fin.last (m + 1)) = p.2 (Fin.last m) := by
              dsimp [eF]; rw [← Fin.succ_last, Fin.cons_succ]
            rw [hlast]; split_ifs
            · rw [Fin.prod_univ_succ]; simp [eF, mul_comm]
            · simp
          refine ⟨?_, fun j => ?_⟩
          · rw [← Equiv.sum_comp eF, Finset.sum_congr rfl fun p _ => hprod_split p, Fintype.sum_prod_type_right]
            calc ∑ tl : Fin (m + 1) → Fin n, ∑ x0 : Fin n,
                  (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * Q (tl 0) x0
                = ∑ tl : Fin (m + 1) → Fin n,
                  (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * ∑ x0, Q (tl 0) x0 :=
                  Finset.sum_congr rfl fun tl _ => (Finset.mul_sum _ _ _).symm
              _ = ∑ tl : Fin (m + 1) → Fin n,
                  (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) :=
                  Finset.sum_congr rfl fun tl _ => by rw [hQ_row (tl 0), mul_one]
              _ = 1 := (ih (fun _ _ => 0) y).1
          · rw [← Equiv.sum_comp eF, Finset.sum_congr rfl fun p _ => by rw [hprod_split p], Fintype.sum_prod_type_right]
            cases j using Fin.cases with
            | zero =>
                have h0 : ∀ p : Fin n × (Fin (m + 1) → Fin n), eF p (0 : Fin (m + 1)).castSucc = p.1 := fun _ => rfl
                simp_rw [h0]
                have hinner : ∀ tl : Fin (m + 1) → Fin n,
                    ∑ x0 : Fin n, (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * Q (tl 0) x0 * g 0 x0 =
                    (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * ∑ x0 : Fin n, Q (tl 0) x0 * g 0 x0 := fun tl => by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x0 _ => by ring
                rw [Finset.sum_congr rfl fun tl _ => hinner tl]
                by_cases hm0 : m = 0
                · subst hm0
                  have h1 : (Finset.univ : Finset (Fin 1 → Fin n)).filter (fun tl => tl 0 = y) = {fun _ => y} := by
                    ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
                    exact ⟨fun h => funext fun i => by fin_cases i; exact h, fun h => by rw [h]⟩
                  have hlast0 : Fin.last 0 = (0 : Fin 1) := rfl
                  calc ∑ tl : Fin 1 → Fin n, (if tl (Fin.last 0) = y then ∏ i : Fin 0, Q (tl i.succ) (tl i.castSucc) else 0) * ∑ x0, Q (tl 0) x0 * g 0 x0
                      = ∑ tl ∈ (Finset.univ : Finset (Fin 1 → Fin n)).filter (fun tl => tl 0 = y), ∑ x0, Q (tl 0) x0 * g 0 x0 := by
                        rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun tl _ => by rw [hlast0]; split_ifs <;> simp
                    _ = ∑ x0, Q y x0 * g 0 x0 := by rw [h1, Finset.sum_singleton]
                    _ = ∑ u, kernelPow Q 1 y u * g 0 u := Finset.sum_congr rfl fun u _ => by simp [kernelPow]
                · have ih0 := (ih (fun _ z => ∑ x0, Q z x0 * g 0 x0) y).2 ⟨0, by omega⟩
                  have hsub : m - (⟨0, by omega⟩ : Fin m).val = m := Nat.sub_zero m
                  rw [hsub] at ih0
                  have hcast0 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := Fin.ext rfl
                  rw [hcast0] at ih0; rw [ih0]
                  dsimp [kernelPow]; simp_rw [Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun u _ => by
                    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
            | succ j' =>
                have hj : ∀ p : Fin n × (Fin (m + 1) → Fin n), eF p j'.succ.castSucc = p.2 j'.castSucc := fun _ => rfl
                simp_rw [hj]
                calc ∑ tl : Fin (m + 1) → Fin n, ∑ x0 : Fin n,
                      (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * Q (tl 0) x0 * g j'.succ (tl j'.castSucc)
                    = ∑ tl : Fin (m + 1) → Fin n,
                      ((if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * g j'.succ (tl j'.castSucc)) * ∑ x0, Q (tl 0) x0 :=
                      Finset.sum_congr rfl fun tl _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x0 _ => by ring
                  _ = ∑ tl : Fin (m + 1) → Fin n,
                      (if tl (Fin.last m) = y then ∏ i : Fin m, Q (tl i.succ) (tl i.castSucc) else 0) * g j'.succ (tl j'.castSucc) :=
                      Finset.sum_congr rfl fun tl _ => by rw [hQ_row (tl 0), mul_one]
                  _ = ∑ u : Fin n, kernelPow Q (m - j'.val) y u * g j'.succ u :=
                      (ih (fun i u => g i.succ u) y).2 j'
                  _ = ∑ u : Fin n, kernelPow Q (m + 1 - j'.succ.val) y u * g j'.succ u := by
                      simp [Fin.succ]
    have hsum1 : ∑ f : Fin (k + 1) → Fin n, prob f = 1 := (hmarg k (fun _ => z) vStar).1
    have hsum_ge : ∑ f : Fin (k + 1) → Fin n, prob f ≤
        ∑ f : Fin (k + 1) → Fin n, prob f * ∑ j : Fin k, z (f j.castSucc) := by
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases hfW : f ∈ Wk
      · obtain ⟨hlast, hadj⟩ := (Finset.mem_filter.mp hfW).2
        have hEmem : Finset.univ.image (fun i : Fin k => f i.castSucc) ∈ backWalkVertexSets D k vStar :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hlast, hadj, rfl⟩
        have hinj : Function.Injective (fun i : Fin k => f i.castSucc) :=
          fun _ _ h => Fin.castSucc_inj.mp (m41_walk_nodup_of_qfree hfree le_rfl f hadj h)
        have hz1 : (1 : ℝ) ≤ ∑ j : Fin k, z (f j.castSucc) := by
          have := hz.2 _ hEmem
          rwa [Finset.sum_image (fun a _ b _ h => hinj h)] at this
        calc prob f = prob f * 1 := (mul_one _).symm
          _ ≤ prob f * ∑ j : Fin k, z (f j.castSucc) := mul_le_mul_of_nonneg_left hz1 (hprob_nn f)
      · rw [hprob_zero f hfW, zero_mul]
    have hLHS_eq : ∑ f : Fin (k + 1) → Fin n, prob f * ∑ j : Fin k, z (f j.castSucc) =
        ∑ t ∈ Finset.Icc 1 k, ∑ u : Fin n, kernelPow Q t vStar u * z u := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [Finset.sum_congr rfl fun j _ => (hmarg k (fun _ => z) vStar).2 j]
      refine Finset.sum_bij (fun j _ => k - j.val)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun a _ b _ h => Fin.ext (by omega))
        (fun t ht => ⟨⟨k - t, by have := Finset.mem_Icc.mp ht; omega⟩, Finset.mem_univ _,
          by have := Finset.mem_Icc.mp ht; dsimp; omega⟩)
        (fun _ _ => rfl)
    linarith
  -- By `KShortcutFree D k`, for every `u`, at most ONE `t ∈ Icc 1 k` has `kernelPow Q t vStar u > 0`!
  have hsum_le : ∑ t ∈ Finset.Icc 1 k, ∑ u : Fin n, kernelPow Q t vStar u * z u ≤
      ∑ u ∈ D.kInBall k vStar, (w u / dInW vStar) * z u := by
    rw [Finset.sum_comm]
    calc ∑ u : Fin n, ∑ t ∈ Finset.Icc 1 k, kernelPow Q t vStar u * z u
        = ∑ u ∈ D.kInBall k vStar, ∑ t ∈ Finset.Icc 1 k, kernelPow Q t vStar u * z u := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_).symm
          refine Finset.sum_eq_zero fun t ht => ?_
          have h0 : kernelPow Q t vStar u = 0 := by
            by_contra hne
            have hpos := lt_of_le_of_ne (kernelPow_nn Q hQ_nn t vStar u) (Ne.symm hne)
            have htI := Finset.mem_Icc.mp ht
            exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff k u vStar).mpr ⟨t, htI.1, htI.2, hQ_supp t u hpos⟩⟩)
          rw [h0, zero_mul]
      _ ≤ ∑ u ∈ D.kInBall k vStar, (w u / dInW vStar) * z u := by
          refine Finset.sum_le_sum fun u _ => ?_
          by_cases hex : ∃ t0 ∈ Finset.Icc 1 k, kernelPow Q t0 vStar u ≠ 0
          · obtain ⟨t0, ht0, hne0⟩ := hex
            have hother : ∀ t ∈ Finset.Icc 1 k, t ≠ t0 → kernelPow Q t vStar u = 0 := fun t ht hne => by
              by_contra hne'
              have h1 := hQ_supp t0 u (lt_of_le_of_ne (kernelPow_nn Q hQ_nn t0 vStar u) (Ne.symm hne0))
              have h2 := hQ_supp t u (lt_of_le_of_ne (kernelPow_nn Q hQ_nn t vStar u) (Ne.symm hne'))
              have ht0I := Finset.mem_Icc.mp ht0; have htI := Finset.mem_Icc.mp ht
              by_cases hlt : t < t0
              · exact Finset.disjoint_left.mp (hsf vStar t t0 htI.1 hlt ht0I.2)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
              · exact Finset.disjoint_left.mp (hsf vStar t0 t ht0I.1 (by omega) htI.2)
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
            rw [Finset.sum_eq_single t0 (fun t ht hne => by rw [hother t ht hne, zero_mul]) (fun h => absurd ht0 h)]
            exact mul_le_mul_of_nonneg_right (hQ_bound t0 (Finset.mem_Icc.mp ht0).1 u) (hz.1 u)
          · push Not at hex
            rw [Finset.sum_eq_zero fun t ht => by rw [hex t ht, zero_mul]]
            exact mul_nonneg (div_nonneg (le_of_lt (hw u)) (le_of_lt (hdInW_pos vStar))) (hz.1 u)
  have hfinal : (1 : ℝ) ≤ (∑ u ∈ D.kInBall k vStar, w u * z u) / dInW vStar := by
    calc (1 : ℝ) ≤ ∑ u ∈ D.kInBall k vStar, (w u / dInW vStar) * z u := hQ_expect.trans hsum_le
      _ = (∑ u ∈ D.kInBall k vStar, w u * z u) / dInW vStar := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun u _ => by ring
  exact (one_le_div (hdInW_pos vStar)).mp hfinal

/-- **Exact Weighted Half-Hall Lemma on ALL Finite Weighted Tournaments (`V60` Thm 5C(2)):**
    Let `T` be a finite nonempty tournament with nonnegative weights `w : Fin n → ℝ`, and pick
    `v* ∈ argmax_u (d_w⁻(u) + (1/2) w u)`. Then `d_w⁺(v*) ≤ d_w⁻(v*)`, AND for EVERY nonempty
    subset `X ⊆ O_T(v*)`: `(1/2) w(X) + (1/2) w(v*) ≤ w(O_T(X) ∩ I_T(v*))`! -/
theorem weighted_halfHall_lemma {n : ℕ} (hn : 0 < n) (T : OrientedDigraph n) (hT : IsTournament T)
    (w : Fin n → ℝ) (hw : ∀ u : Fin n, 0 ≤ w u) :
    ∃ vStar : Fin n,
      ∑ u ∈ T.outNbrs vStar, w u ≤ ∑ u ∈ T.inNbrs vStar, w u ∧
      ∀ X : Finset (Fin n), X ⊆ T.outNbrs vStar → X.Nonempty →
        (1 / 2 : ℝ) * (∑ x ∈ X, w x) + (1 / 2 : ℝ) * w vStar ≤
          ∑ y ∈ (T.inNbrs vStar).filter (fun y => ∃ x ∈ X, T.adj x y = true), w y := by
  classical
  let score : Fin n → ℝ := fun u => (∑ y ∈ T.inNbrs u, w y) + (1 / 2 : ℝ) * w u
  obtain ⟨vStar, _, hvStar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin n)) score (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  -- Helper: tournament sum identity `∑_{x ∈ S} w x * (∑_{y ∈ S, y → x} w y + (1/2) w x) = (1/2) * (∑_{x ∈ S} w x)^2`!
  have htour_quad : ∀ S : Finset (Fin n),
      ∑ x ∈ S, w x * ((∑ y ∈ S.filter (fun y => T.adj y x = true), w y) + (1 / 2 : ℝ) * w x) =
        (1 / 2 : ℝ) * (∑ x ∈ S, w x) ^ 2 := fun S => by
    have hpair : ∀ x ∈ S, ∀ y ∈ S,
        (if T.adj y x = true then w x * w y else 0) + (if T.adj x y = true then w x * w y else 0) +
        (if x = y then w x * w y else 0) = w x * w y := fun x _ y _ => by
      by_cases hxy : x = y
      · subst hxy; simp [T.irrefl]
      · rcases hT x y hxy with h1 | h2
        · simp only [h1, T.antisymm x y h1, hxy, ↓reduceIte, add_zero]; simp
        · simp only [h2, T.antisymm y x h2, hxy, ↓reduceIte, add_zero]; simp
    have hsum_all : (∑ x ∈ S, ∑ y ∈ S, if T.adj y x = true then w x * w y else 0) +
        (∑ x ∈ S, ∑ y ∈ S, if T.adj x y = true then w x * w y else 0) +
        (∑ x ∈ S, ∑ y ∈ S, if x = y then w x * w y else 0) = (∑ x ∈ S, w x) ^ 2 := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      calc ∑ x ∈ S, ((∑ y ∈ S, if T.adj y x = true then w x * w y else 0) +
              (∑ y ∈ S, if T.adj x y = true then w x * w y else 0) +
              (∑ y ∈ S, if x = y then w x * w y else 0))
          = ∑ x ∈ S, ∑ y ∈ S, w x * w y :=
            Finset.sum_congr rfl fun x hx => by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun y hy => hpair x hx y hy
        _ = (∑ x ∈ S, w x) ^ 2 := by
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    have hsym : (∑ x ∈ S, ∑ y ∈ S, if T.adj y x = true then w x * w y else 0) =
        (∑ x ∈ S, ∑ y ∈ S, if T.adj x y = true then w x * w y else 0) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
        split_ifs <;> ring
    have hdiag : (∑ x ∈ S, ∑ y ∈ S, if x = y then w x * w y else 0) = ∑ x ∈ S, w x * w x :=
      Finset.sum_congr rfl fun x hx => by simp [hx]
    have hLHS : ∑ x ∈ S, w x * ((∑ y ∈ S.filter (fun y => T.adj y x = true), w y) + (1 / 2 : ℝ) * w x) =
        (∑ x ∈ S, ∑ y ∈ S, if T.adj y x = true then w x * w y else 0) + (1 / 2 : ℝ) * ∑ x ∈ S, w x * w x := by
      calc ∑ x ∈ S, w x * ((∑ y ∈ S.filter (fun y => T.adj y x = true), w y) + (1 / 2 : ℝ) * w x)
          = (∑ x ∈ S, w x * ∑ y ∈ S.filter (fun y => T.adj y x = true), w y) +
            (∑ x ∈ S, (1 / 2 : ℝ) * (w x * w x)) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => by ring
        _ = (∑ x ∈ S, ∑ y ∈ S, if T.adj y x = true then w x * w y else 0) + (1 / 2 : ℝ) * ∑ x ∈ S, w x * w x :=
              congrArg₂ (· + ·)
                (Finset.sum_congr rfl fun x _ => by
                  rw [Finset.mul_sum, Finset.sum_filter])
                (Finset.mul_sum _ _ _).symm
    linarith
  -- Step 1: `d_w⁺(v*) ≤ d_w⁻(v*)`: since `score v* ≥ (1/2) * ∑ w`!
  have hvStar_ge_half : (1 / 2 : ℝ) * (∑ u : Fin n, w u) ≤ score vStar := by
    have htot := htour_quad Finset.univ
    have hle : ∑ x : Fin n, w x * score x ≤ (∑ x : Fin n, w x) * score vStar := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hvStar_max x (Finset.mem_univ x)) (hw x)
    have heq : ∀ x : Fin n, (∑ y ∈ Finset.univ.filter (fun y => T.adj y x = true), w y) + (1 / 2 : ℝ) * w x = score x :=
      fun _ => rfl
    simp_rw [heq] at htot
    by_cases hW0 : ∑ u : Fin n, w u = 0
    · rw [hW0, mul_zero]; exact add_nonneg (Finset.sum_nonneg fun y _ => hw y) (by linarith [hw vStar])
    · have hWpos : 0 < ∑ u : Fin n, w u := lt_of_le_of_ne (Finset.sum_nonneg fun u _ => hw u) (Ne.symm hW0)
      nlinarith
  have hpart_v : ∑ u : Fin n, w u = (∑ u ∈ T.inNbrs vStar, w u) + w vStar + (∑ u ∈ T.outNbrs vStar, w u) := by
    have hd1 : Disjoint (T.inNbrs vStar) {vStar} := Finset.disjoint_singleton_right.mpr fun h => by
      have := (Finset.mem_filter.mp h).2; rw [T.irrefl] at this; cases this
    have hd2 : Disjoint (T.inNbrs vStar ∪ {vStar}) (T.outNbrs vStar) := Finset.disjoint_left.mpr fun u h1 h2 => by
      rcases Finset.mem_union.mp h1 with hI | hv
      · have a := (Finset.mem_filter.mp hI).2; have b := (Finset.mem_filter.mp h2).2
        rw [T.antisymm u vStar a] at b; cases b
      · rw [Finset.mem_singleton.mp hv] at h2; have := (Finset.mem_filter.mp h2).2; rw [T.irrefl] at this; cases this
    have hu : (T.inNbrs vStar ∪ {vStar}) ∪ T.outNbrs vStar = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_singleton, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases huv : u = vStar
      · exact Or.inl (Or.inr huv)
      · rcases hT u vStar huv with h1 | h2
        · exact Or.inl (Or.inl h1)
        · exact Or.inr h2
    rw [← hu, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  refine ⟨vStar, by dsimp [score] at hvStar_ge_half; linarith, fun X hXsub hXne => ?_⟩
  -- Step 2: Pick `x0 ∈ X` with `d_{T[X],w}⁻(x0) + (1/2) w x0 ≥ (1/2) w(X)`!
  let sX : Fin n → ℝ := fun x => (∑ y ∈ X.filter (fun y => T.adj y x = true), w y) + (1 / 2 : ℝ) * w x
  obtain ⟨x0, hx0X, hx0_max⟩ := Finset.exists_max_image X sX hXne
  have hx0_ge : (1 / 2 : ℝ) * (∑ x ∈ X, w x) ≤ sX x0 := by
    have hq := htour_quad X
    have hle : ∑ x ∈ X, w x * sX x ≤ (∑ x ∈ X, w x) * sX x0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hx0_max x hx) (hw x)
    by_cases hX0 : ∑ x ∈ X, w x = 0
    · rw [hX0, mul_zero]; exact add_nonneg (Finset.sum_nonneg fun y _ => hw y) (by linarith [hw x0])
    · have hXpos : 0 < ∑ x ∈ X, w x := lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hw x) (Ne.symm hX0)
      nlinarith
  -- Disjoint pieces inside `T.inNbrs x0`: `{vStar}`, `I \ N_I(X)`, and `X.filter (· → x0)`!
  let NI := (T.inNbrs vStar).filter fun y => ∃ x ∈ X, T.adj x y = true
  have hsub_in : {vStar} ∪ (T.inNbrs vStar \ NI) ∪ (X.filter fun y => T.adj y x0 = true) ⊆ T.inNbrs x0 := by
    intro y hy
    rcases Finset.mem_union.mp hy with h1 | hX
    · rcases Finset.mem_union.mp h1 with hv | hI
      · rw [Finset.mem_singleton.mp hv]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hXsub hx0X)).2⟩
      · obtain ⟨hyI, hyNot⟩ := Finset.mem_sdiff.mp hI
        have hnot_x0y : T.adj x0 y = false := by
          by_contra h; have h1' : T.adj x0 y = true := by cases h2 : T.adj x0 y <;> simp_all
          exact hyNot (Finset.mem_filter.mpr ⟨hyI, x0, hx0X, h1'⟩)
        have hne : x0 ≠ y := fun heq => by
          have a := (Finset.mem_filter.mp (hXsub hx0X)).2
          have b := (Finset.mem_filter.mp hyI).2
          rw [← heq, T.antisymm vStar x0 a] at b; cases b
        have hyx0 : T.adj y x0 = true := (hT x0 y hne).resolve_left (by rw [hnot_x0y]; decide)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx0⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hX).2⟩
  have hd1 : Disjoint ({vStar} : Finset (Fin n)) (T.inNbrs vStar \ NI) :=
    Finset.disjoint_singleton_left.mpr fun h => by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2; rw [T.irrefl] at this; cases this
  have hd2 : Disjoint ({vStar} ∪ (T.inNbrs vStar \ NI)) (X.filter fun y => T.adj y x0 = true) :=
    Finset.disjoint_left.mpr fun y h1 h2 => by
      have hyO : y ∈ T.outNbrs vStar := hXsub (Finset.mem_filter.mp h2).1
      rcases Finset.mem_union.mp h1 with hv | hI
      · rw [Finset.mem_singleton.mp hv] at hyO; have := (Finset.mem_filter.mp hyO).2; rw [T.irrefl] at this; cases this
      · have a := (Finset.mem_filter.mp hyO).2; have b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hI).1).2
        rw [T.antisymm vStar y a] at b; cases b
  have hsum_in := Finset.sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => hw u
  rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton] at hsum_in
  have hI_split : (∑ y ∈ T.inNbrs vStar \ NI, w y) + (∑ y ∈ NI, w y) = ∑ y ∈ T.inNbrs vStar, w y :=
    Finset.sum_sdiff (Finset.filter_subset _ _)
  have hmax_x0 := hvStar_max x0 (Finset.mem_univ x0)
  dsimp [score, sX] at hmax_x0 hx0_ge
  linarith

/-- **Adaptive-`θ` Rényi-2 `(2.1-θ)` Closure of ALL Irregular Unweighted Tournaments (`V60` Thm 5C(1)):**
    Every finite non-regular unweighted tournament `T` on `n > 0` vertices contains a maximum
    in-degree vertex `v*` satisfying `2 * (T.outNbrs v*).card ≤ (exactInReach T 2 v*).card`
    (so taking `θ = (0, 1)` and the uniform measure on `exactInReach T 2 v*` achieves
    `e^{H_2(ν^(0,1))} = |R_2⁻(v*)| ≥ 2 d⁺(v*)` unconditionally)! -/
theorem adaptiveTheta_renyi2_irregular_tournaments {n : ℕ} (hn : 0 < n)
    (T : OrientedDigraph n) (hT : IsTournament T)
    (hirreg : ¬∃ d : ℕ, T.DoublyRegular d) :
    ∃ vStar : Fin n,
      (∀ u : Fin n, (T.inNbrs u).card ≤ (T.inNbrs vStar).card) ∧
      2 * (T.outNbrs vStar).card ≤ (exactInReach T 2 vStar).card ∧
      ((T.outNbrs vStar).card = 0 ∨
        ∃ ν : Fin n → ℝ, (∀ u, 0 ≤ ν u) ∧ (∑ u, ν u = 1) ∧
          (∀ u, 0 < ν u → u ∈ exactInReach T 2 vStar) ∧
          (2 * (T.outNbrs vStar).card : ℝ) * (∑ u : Fin n, (ν u) ^ 2) ≤ 1) := by
  classical
  obtain ⟨vStar, _, hvStar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun u => (T.inNbrs u).card) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
  -- For every vertex `u`, `d⁻(u) + d⁺(u) = n - 1`!
  have hdeg_sum : ∀ u : Fin n, (T.inNbrs u).card + (T.outNbrs u).card = n - 1 := fun u => by
    have hdisj : Disjoint (T.inNbrs u) (T.outNbrs u) := Finset.disjoint_left.mpr fun x h1 h2 => by
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2
      rw [T.antisymm x u a] at b; cases b
    have hu : T.inNbrs u ∪ T.outNbrs u = Finset.univ.erase u := by
      ext x; simp only [Finset.mem_union, OrientedDigraph.inNbrs, OrientedDigraph.outNbrs,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · rintro (h | h) <;> intro heq <;> subst heq <;> rw [T.irrefl] at h <;> cases h
      · intro hne; exact hT x u hne
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
  -- Non-regularity forces `2 * d⁻(v*) ≥ n` (hence `2 * d⁺(v*) ≤ n - 2`)!
  have h2d_ge : n ≤ 2 * (T.inNbrs vStar).card := by
    by_contra hlt
    have htot : 2 * ∑ u : Fin n, (T.inNbrs u).card = n * (n - 1) := by
      have hswap : ∑ u : Fin n, (T.inNbrs u).card = ∑ u : Fin n, (T.outNbrs u).card := by
        simp only [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]
        exact Finset.sum_comm
      have hadd : ∑ u : Fin n, ((T.inNbrs u).card + (T.outNbrs u).card) = n * (n - 1) := by
        rw [Finset.sum_congr rfl fun u _ => hdeg_sum u, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [Finset.sum_add_distrib] at hadd; omega
    have hmax_le : 2 * (T.inNbrs vStar).card ≤ n - 1 := by omega
    have hsum_le : 2 * ∑ u : Fin n, (T.inNbrs u).card ≤ n * (2 * (T.inNbrs vStar).card) := by
      have h1 := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) => hvStar_max u (Finset.mem_univ u)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
      calc 2 * ∑ u : Fin n, (T.inNbrs u).card ≤ 2 * (n * (T.inNbrs vStar).card) := Nat.mul_le_mul_left 2 h1
        _ = n * (2 * (T.inNbrs vStar).card) := by ring
    have h2eq : 2 * (T.inNbrs vStar).card = n - 1 := by
      have hmul : n * (n - 1) ≤ n * (2 * (T.inNbrs vStar).card) := by omega
      have hge := Nat.le_of_mul_le_mul_left hmul hn; omega
    -- Every vertex must have `(T.inNbrs u).card = (T.inNbrs vStar).card`, contradicting `hirreg`!
    have hall_eq : ∀ u : Fin n, (T.inNbrs u).card = (T.inNbrs vStar).card := fun u => by
      by_contra hne
      have hlt_u : (T.inNbrs u).card + 1 ≤ (T.inNbrs vStar).card := by have := hvStar_max u (Finset.mem_univ u); omega
      have hrest : ∑ x ∈ Finset.univ.erase u, (T.inNbrs x).card ≤ (n - 1) * (T.inNbrs vStar).card := by
        have := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ.erase u) => hvStar_max x (Finset.mem_univ x)
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
          Fintype.card_fin, smul_eq_mul] at this; exact this
      have hsum_lt : ∑ x : Fin n, (T.inNbrs x).card + 1 ≤ n * (T.inNbrs vStar).card := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        have : (T.inNbrs vStar).card + (n - 1) * (T.inNbrs vStar).card = n * (T.inNbrs vStar).card := by
          rw [add_comm, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hn]
        omega
      have h2_eq : n * (2 * (T.inNbrs vStar).card) = 2 * (n * (T.inNbrs vStar).card) := by ring
      rw [h2eq] at h2_eq; omega
    exact hirreg ⟨(T.inNbrs vStar).card,
      fun u => by change (T.outNbrs u).card = (T.inNbrs vStar).card; have := hdeg_sum u; have := hall_eq u; omega,
      fun u => hall_eq u⟩
  have h2out_le : 2 * (T.outNbrs vStar).card ≤ n - 2 := by have := hdeg_sum vStar; omega
  -- Every `x ∈ O_T(v*)` lies in `exactInReach T 2 v*` (else `I(v*) ∪ {v*} ⊆ I(x)`, contradicting maximality of `v*`)!
  have hO_sub : T.outNbrs vStar ⊆ exactInReach T 2 vStar := fun x hx => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_contra hno
    have hsub : insert vStar (T.inNbrs vStar) ⊆ T.inNbrs x := fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | hyI
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
      · have hne : y ≠ x := fun heq => by
          subst heq; have a := (Finset.mem_filter.mp hx).2; have b := (Finset.mem_filter.mp hyI).2
          rw [T.antisymm vStar y a] at b; cases b
        rcases hT y x hne with hyx | hxy
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
        · exact absurd ⟨y, hxy, vStar, (Finset.mem_filter.mp hyI).2, rfl⟩ hno
    have hv_notI : vStar ∉ T.inNbrs vStar := fun h => by have := (Finset.mem_filter.mp h).2; rw [T.irrefl] at this; cases this
    have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hv_notI] at hc
    have := hvStar_max x (Finset.mem_univ x); omega
  -- In `T[I_T(v*)]`, AT MOST ONE vertex has `0` out-neighbors in `I_T(v*)` (since it's a tournament!),
  -- so EVERY other vertex of `I_T(v*)` lies in `exactInReach T 2 v*`!
  let SinksI := (T.inNbrs vStar).filter fun x => x ∉ exactInReach T 2 vStar
  have hSinks_le1 : SinksI.card ≤ 1 := by
    by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < SinksI.card)
    have haI := (Finset.mem_filter.mp ha).1; have haNot := (Finset.mem_filter.mp ha).2
    have hbI := (Finset.mem_filter.mp hb).1; have hbNot := (Finset.mem_filter.mp hb).2
    rcases hT a b hab with h1 | h2
    · exact haNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨b, h1, vStar, (Finset.mem_filter.mp hbI).2, rfl⟩⟩)
    · exact hbNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨a, h2, vStar, (Finset.mem_filter.mp haI).2, rfl⟩⟩)
  have hR2_ge : n - 2 ≤ (exactInReach T 2 vStar).card := by
    have hdisj : Disjoint (T.outNbrs vStar) (T.inNbrs vStar \ SinksI) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
        rw [T.antisymm vStar x a] at b; cases b
    have hsub : T.outNbrs vStar ∪ (T.inNbrs vStar \ SinksI) ⊆ exactInReach T 2 vStar :=
      Finset.union_subset hO_sub fun x hx => by
        by_contra hnot
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hnot⟩)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at hc
    have hsplit := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x ∉ exactInReach T 2 vStar) (T.inNbrs vStar))
    have hd := hdeg_sum vStar
    dsimp [SinksI] at hsplit hSinks_le1 hc; omega
  refine ⟨vStar, fun u => hvStar_max u (Finset.mem_univ u), by omega, ?_⟩
  by_cases ho0 : (T.outNbrs vStar).card = 0
  · exact Or.inl ho0
  · right
    have hR2_pos : 0 < (exactInReach T 2 vStar).card := by omega
    have hR2_posR : (0 : ℝ) < ((exactInReach T 2 vStar).card : ℝ) := by exact_mod_cast hR2_pos
    let ν : Fin n → ℝ := fun u => if u ∈ exactInReach T 2 vStar then 1 / ((exactInReach T 2 vStar).card : ℝ) else 0
    refine ⟨ν, fun u => by dsimp [ν]; split_ifs <;> positivity, ?_, fun u hu => by
        dsimp [ν] at hu; split_ifs at hu with h
        · exact h
        · linarith, ?_⟩
    · dsimp only [ν]; rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel (ne_of_gt hR2_posR)]
    · have hsq : ∑ u : Fin n, (ν u) ^ 2 = 1 / ((exactInReach T 2 vStar).card : ℝ) := by
        have heq : ∀ u : Fin n, (ν u) ^ 2 =
            if u ∈ exactInReach T 2 vStar then (1 / ((exactInReach T 2 vStar).card : ℝ)) ^ 2 else 0 := fun u => by
          dsimp [ν]; split_ifs <;> simp
        rw [Finset.sum_congr rfl fun u _ => heq u, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
        field_simp [ne_of_gt hR2_posR]
      rw [hsq, mul_one_div, div_le_one hR2_posR]
      exact_mod_cast (by omega : 2 * (T.outNbrs vStar).card ≤ (exactInReach T 2 vStar).card)

/-! ============================================================================
    PART 5: SHARP 10-VERTEX `QFree(5)` LEMMA, POINTWISE `|B_5⁺(u)| ≥ 15` ON
            `δ⁺ ≥ 3` `QFree(5)`, AND ALL-`n` `4`-REGULAR `PB(5)` & `CH(6)` (`V59` Thm 6)
    ============================================================================ -/

/-- Any subset `E` smaller than the girth `L` is acyclic (every nonempty `T ⊆ E` has a sink in `T`). -/
private lemma m41_subset_dag_of_card_lt_girth {n L : ℕ} (H : OrientedDigraph n)
    (hLfree : ¬H.hasDirectedCycleLe (L - 1)) {E : Finset (Fin n)} (hE_lt : E.card < L) :
    ∀ T : Finset (Fin n), T ⊆ E → T.Nonempty → ∃ s ∈ T, ∀ y ∈ T, H.adj s y = false := by
  intro T hTE hTne
  by_contra hno; push Not at hno
  let eT : Fin T.card ≃ T := T.equivFin.symm
  let GT : OrientedDigraph T.card := inducedDigraph H (fun i => (eT i).1)
  have hGT_min1 : ∀ i : Fin T.card, 1 ≤ (GT.outNbrs i).card := fun i => by
    obtain ⟨y, hyT, hiy⟩ := hno (eT i).1 (eT i).2
    have hmem : eT.symm ⟨y, hyT⟩ ∈ GT.outNbrs i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      change H.adj (eT i).1 (eT (eT.symm ⟨y, hyT⟩)).1 = true
      rw [eT.apply_symm_apply]; exact Bool.eq_true_of_not_eq_false hiy
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  obtain ⟨r, hr3, c, hc_inj, hc_adj, _⟩ := exists_shortest_directedCycle hTne.card_pos GT hGT_min1
  have hr_le : r ≤ T.card := by
    have h1 := Finset.card_le_univ (Finset.univ.image c)
    simpa [Finset.card_image_of_injective _ hc_inj] using h1
  have hw := cycle_walk_mod (by omega : 0 < r) GT c hc_adj r ⟨0, by omega⟩
  have h0 : (⟨(0 + r) % r, Nat.mod_lt _ (by omega)⟩ : Fin r) = ⟨0, by omega⟩ := by apply Fin.ext; simp
  rw [h0] at hw
  have hwH := inducedDigraph_hasWalk H (fun i => (eT i).1) r (c ⟨0, by omega⟩) (c ⟨0, by omega⟩) hw
  have hTLE : T.card ≤ E.card := Finset.card_le_card hTE
  exact hLfree ⟨r, by omega, by omega, (eT (c ⟨0, by omega⟩)).1, hwH⟩

/-- Reverse topological ordering of a DAG subset `E` (`H.adj (t i) (t j) = true → j < i`). -/
private lemma m41_dag_revTopOrder {n : ℕ} (H : OrientedDigraph n) :
    ∀ (r : ℕ) (E : Finset (Fin n)), E.card = r →
      (∀ T : Finset (Fin n), T ⊆ E → T.Nonempty → ∃ s ∈ T, ∀ y ∈ T, H.adj s y = false) →
      ∃ t : Fin r → Fin n, Function.Injective t ∧ Finset.univ.image t = E ∧
        ∀ i j : Fin r, H.adj (t i) (t j) = true → j.val < i.val := by
  intro r; induction r with
  | zero =>
      intro E hcard _
      refine ⟨Fin.elim0, fun i => i.elim0, ?_, fun i => i.elim0⟩
      rw [Finset.card_eq_zero.mp hcard]; ext x; simp
  | succ r ih =>
      intro E hcard hdag
      obtain ⟨s, hsE, hssink⟩ := hdag E (Finset.Subset.refl E) (Finset.card_pos.mp (by omega))
      have hEr_card : (E.erase s).card = r := by rw [Finset.card_erase_of_mem hsE, hcard]; omega
      obtain ⟨t', ht'_inj, ht'_img, ht'_ord⟩ :=
        ih (E.erase s) hEr_card (fun T hT hTne => hdag T (hT.trans (Finset.erase_subset s E)) hTne)
      let t : Fin (r + 1) → Fin n := Fin.cases s t'
      have ht_mem : ∀ j : Fin r, t' j ∈ E.erase s := fun j => by
        rw [← ht'_img]; exact Finset.mem_image_of_mem t' (Finset.mem_univ j)
      have ht_inj : Function.Injective t := by
        intro i j hij
        refine Fin.cases (motive := fun i => t i = t j → i = j) ?_ (fun i' => ?_) i hij
        · refine Fin.cases (motive := fun j => t 0 = t j → 0 = j) (fun _ => rfl) (fun j' h => ?_) j
          exfalso; have hm := ht_mem j'; change s = t' j' at h; rw [← h] at hm
          exact (Finset.mem_erase.mp hm).1 rfl
        · refine Fin.cases (motive := fun j => t i'.succ = t j → i'.succ = j) (fun h => ?_) (fun j' h => ?_) j
          · exfalso; have hm := ht_mem i'; change t' i' = s at h; rw [h] at hm
            exact (Finset.mem_erase.mp hm).1 rfl
          · exact congrArg Fin.succ (ht'_inj h)
      have ht_img : Finset.univ.image t = E := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          refine Fin.cases hsE (fun j => Finset.erase_subset s E (ht_mem j)) i
        · intro hx
          by_cases hxs : x = s
          · exact ⟨0, hxs.symm⟩
          · have hx' : x ∈ E.erase s := Finset.mem_erase.mpr ⟨hxs, hx⟩
            rw [← ht'_img] at hx'
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx'
            exact ⟨j.succ, rfl⟩
      have ht_ord : ∀ i j : Fin (r + 1), H.adj (t i) (t j) = true → j.val < i.val := by
        intro i j hij
        refine Fin.cases (motive := fun i => H.adj (t i) (t j) = true → j.val < i.val) ?_ (fun i' => ?_) i hij
        · intro h
          have hjE : t j ∈ E := by rw [← ht_img]; exact Finset.mem_image_of_mem t (Finset.mem_univ j)
          have hf := hssink (t j) hjE; change H.adj s (t j) = true at h
          rw [hf] at h; cases h
        · refine Fin.cases (motive := fun j => H.adj (t i'.succ) (t j) = true → j.val < i'.succ.val)
            (fun _ => Nat.succ_pos i'.val) (fun j' h => Nat.succ_lt_succ (ht'_ord i' j' h)) j
      exact ⟨t, ht_inj, ht_img, ht_ord⟩

/-- Cycle-bounce lemma: if `c : Fin L → Fin n` is a shortest cycle (`L ≥ 3`), `H.hasWalk p t s`
    with `p + 2 < L`, `c i → t`, and `s → c j`, then `i ∈ cyclicInterval L (p + 2) j`! -/
private lemma m41_cycle_bounce_mem_cyclicInterval {n L p : ℕ} (hL3 : 3 ≤ L) (hpL : p + 2 < L)
    (H : OrientedDigraph n) (c : Fin L → Fin n)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe (L - 1))
    {t s : Fin n} (hw : H.hasWalk p t s) {i j : Fin L}
    (hi : H.adj (c i) t = true) (hj : H.adj s (c j) = true) :
    i ∈ cyclicInterval L (p + 2) j := by
  have hne : i ≠ j := by
    intro heq; subst heq
    have hts : H.hasWalk (p + 1) t (c i) := m41_hasWalk_snoc H p t s (c i) hw hj
    exact hLfree ⟨p + 2, by omega, by omega, c i, ⟨t, hi, hts⟩⟩
  let d := (i.val + L - j.val) % L
  have hd_pos : 1 ≤ d := by
    dsimp only [d]
    by_cases hji : j.val ≤ i.val
    · rw [mod_sub_of_ge (L := L) (x := i.val + L - j.val) (by omega) (by omega)]
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hd_lt : d < L := Nat.mod_lt _ (by omega)
  have hwalk_d : H.hasWalk d (c j) (c i) := by
    have h1 := cycle_walk_mod (by omega : 0 < L) H c hc_adj d j
    have hidx : (⟨(j.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
      have hiL := i.isLt; have hjL := j.isLt
      apply Fin.ext; dsimp only [d]
      by_cases hji : j.val ≤ i.val
      · rw [mod_sub_of_ge (L := L) (x := i.val + L - j.val) (by omega) (by omega)]
        have : j.val + (i.val + L - j.val - L) = i.val := by omega
        rw [this, Nat.mod_eq_of_lt hiL]
      · rw [Nat.mod_eq_of_lt (by omega : i.val + L - j.val < L)]
        have : j.val + (i.val + L - j.val) = i.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hiL]
    rw [hidx] at h1; exact h1
  have hcyc_ge : L ≤ p + 2 + d := by
    by_contra hlt
    have hts : H.hasWalk (p + 1) t (c j) := m41_hasWalk_snoc H p t s (c j) hw hj
    have hfull : H.hasWalk (p + 2 + d) (c i) (c i) :=
      H.hasWalk_trans (k₁ := p + 2) (k₂ := d) ⟨t, hi, hts⟩ hwalk_d
    exact hLfree ⟨p + 2 + d, by omega, by omega, c i, hfull⟩
  have hsumL : (j.val + L - i.val) % L + d = L := by
    have h0 := mod_sub_add_cancel (by omega : 0 < L) j.isLt i.isLt
    have hpos_ji : 1 ≤ (j.val + L - i.val) % L := by
      by_cases hij : i.val ≤ j.val
      · rw [mod_sub_of_ge (L := L) (x := j.val + L - i.val) (by omega) (by omega)]
        have : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hlt_ji : (j.val + L - i.val) % L < L := Nat.mod_lt _ (by omega)
    have hlt2L : (j.val + L - i.val) % L + d < 2 * L := by omega
    by_cases hgeL : L ≤ (j.val + L - i.val) % L + d
    · rw [mod_sub_of_ge hgeL hlt2L] at h0; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩

/-- Chordless shortest cycle: every `c j` with `d⁺(c j) ≥ 3` sends `≥ 2` arcs into `E = univ \ C`. -/
private lemma m41_cycle_deg3_two_to_E {n L : ℕ} (hL3 : 3 ≤ L) (H : OrientedDigraph n)
    (c : Fin L → Fin n) (_hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe (L - 1)) :
    let C := Finset.univ.image c
    let E := Finset.univ \ C
    ∀ j : Fin L, 3 ≤ (H.outNbrs (c j)).card →
      2 ≤ (E.filter fun t => H.adj (c j) t = true).card := by
  intro C E j hj3
  have hchord : ∀ a : Fin L, H.adj (c j) (c a) = true → a = ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
    intro a hja
    have hne : a ≠ j := fun h => by subst h; rw [H.irrefl] at hja; cases hja
    by_contra hnot
    let d := (j.val + L - a.val) % L
    have hd_lt : d < L - 1 := by
      dsimp only [d]
      by_cases haj : a.val ≤ j.val
      · rw [mod_sub_of_ge (L := L) (x := j.val + L - a.val) (by omega) (by omega)]
        have : a.val + 1 ≠ j.val + L := by omega
        have hnot1 : a.val ≠ (j.val + 1) % L := fun h => hnot (Fin.ext h)
        by_cases hjL : j.val + 1 < L
        · rw [Nat.mod_eq_of_lt hjL] at hnot1; omega
        · have : j.val + 1 = L := by omega
          rw [this, Nat.mod_self] at hnot1; omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        have hnot1 : a.val ≠ (j.val + 1) % L := fun h => hnot (Fin.ext h)
        have hjL : j.val + 1 < L := by omega
        rw [Nat.mod_eq_of_lt hjL] at hnot1; omega
    have hwd := cycle_walk_mod (by omega : 0 < L) H c hc_adj d a
    have hidx : (⟨(a.val + d) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
      have haL := a.isLt; have hjL := j.isLt
      apply Fin.ext; dsimp only [d]
      by_cases haj : a.val ≤ j.val
      · rw [mod_sub_of_ge (L := L) (x := j.val + L - a.val) (by omega) (by omega)]
        have : a.val + (j.val + L - a.val - L) = j.val := by omega
        rw [this, Nat.mod_eq_of_lt hjL]
      · rw [Nat.mod_eq_of_lt (by omega : j.val + L - a.val < L)]
        have : a.val + (j.val + L - a.val) = j.val + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hjL]
    rw [hidx] at hwd
    exact hLfree ⟨d + 1, by omega, by omega, c j, ⟨c a, hja, hwd⟩⟩
  have hC_out : (H.outNbrs (c j) ∩ C).card ≤ 1 := by
    have hsub : H.outNbrs (c j) ∩ C ⊆ {c ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩} := by
      intro x hx
      obtain ⟨hxO, hxC⟩ := Finset.mem_inter.mp hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hxC
      rw [Finset.mem_singleton, hchord a (Finset.mem_filter.mp hxO).2]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hE_eq : E.filter (fun t => H.adj (c j) t = true) = H.outNbrs (c j) \ C := by
    ext x; simp only [E, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, OrientedDigraph.outNbrs]
    tauto
  have hsplit := Finset.card_sdiff_add_card_inter (H.outNbrs (c j)) C
  rw [hE_eq]; omega

/-- Double-counting `2 * |H_3 ∩ C| ≤ ∑_{t ∈ E} |P_t|` on a shortest cycle `C`. -/
private lemma m41_two_b_le_sum_P {n L r : ℕ} (hL3 : 3 ≤ L) (H : OrientedDigraph n)
    (c : Fin L → Fin n) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin L, H.adj (c i) (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe (L - 1))
    (t : Fin r → Fin n) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c) :
    2 * (Finset.univ.filter fun j : Fin L => 3 ≤ (H.outNbrs (c j)).card).card ≤
      ∑ k : Fin r, (Finset.univ.filter fun j : Fin L => H.adj (c j) (t k) = true).card := by
  let B := Finset.univ.filter fun j : Fin L => 3 ≤ (H.outNbrs (c j)).card
  let E := Finset.univ \ Finset.univ.image c
  have h1 : 2 * B.card ≤ ∑ j ∈ B, (E.filter fun x => H.adj (c j) x = true).card := by
    calc 2 * B.card = ∑ _j ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ B, (E.filter fun x => H.adj (c j) x = true).card :=
        Finset.sum_le_sum fun j hj => m41_cycle_deg3_two_to_E hL3 H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
  have h2 : ∑ j ∈ B, (E.filter fun x => H.adj (c j) x = true).card ≤
      ∑ j : Fin L, (E.filter fun x => H.adj (c j) x = true).card :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have h3 : ∑ j : Fin L, (E.filter fun x => H.adj (c j) x = true).card =
      ∑ k : Fin r, (Finset.univ.filter fun j : Fin L => H.adj (c j) (t k) = true).card := by
    have hrew : ∀ j : Fin L, (E.filter fun x => H.adj (c j) x = true).card =
        ∑ k : Fin r, if H.adj (c j) (t k) = true then 1 else 0 := fun j => by
      dsimp only [E]
      rw [Finset.card_filter, ← ht_img, Finset.sum_image (fun a _ b _ h => ht_inj h)]
    simp_rw [hrew]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => (Finset.card_filter _ _).symm
  dsimp only [B, E] at h1 h2 h3; omega

/-- Auxiliary `Fin 6` cyclic-interval facts (decidable, zero `native_decide`). -/
private lemma m41_adj_of_mem_outNbrs {n : ℕ} {D : OrientedDigraph n} {a b : Fin n}
    (h : b ∈ D.outNbrs a) : D.adj a b = true := (Finset.mem_filter.mp h).2

private lemma m41_fin6_mem_I2_m1 :
    ∀ a : Fin 6, ⟨(a.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ ∈ cyclicInterval 6 2 a := by decide

private lemma m41_fin6_mem_I2_m2 :
    ∀ a : Fin 6, ⟨(a.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ cyclicInterval 6 2 a := by decide

private lemma m41_fin6_I2_card : ∀ q : Fin 6, (cyclicInterval 6 2 q).card = 2 := by decide

private lemma m41_fin6_union_I2_I3_le3 :
    ∀ q1 q2 : Fin 6, 2 ≤ (cyclicInterval 6 3 q1 ∩ cyclicInterval 6 3 q2).card →
      (cyclicInterval 6 2 q1 ∪ cyclicInterval 6 2 q2 ∪
        (cyclicInterval 6 3 q1 ∩ cyclicInterval 6 3 q2)).card ≤ 3 := by decide

private lemma m41_fin6_no_3_and_5_I2 :
    ∀ q : Fin 6, ¬((⟨3, by omega⟩ : Fin 6) ∈ cyclicInterval 6 2 q ∧
      (⟨5, by omega⟩ : Fin 6) ∈ cyclicInterval 6 2 q) := by decide

private lemma m41_fin6_no_3_and_5_I3 :
    ∀ q : Fin 6, q ≠ ⟨0, by omega⟩ → ¬((⟨3, by omega⟩ : Fin 6) ∈ cyclicInterval 6 3 q ∧
      (⟨5, by omega⟩ : Fin 6) ∈ cyclicInterval 6 3 q) := by decide

private lemma m41_mem_of_eq {α : Type*} {s t : Finset α} {x : α} (heq : s = t) (hx : x ∈ t) : x ∈ s :=
  heq.symm ▸ hx

private lemma m41_fin6_mem_of_I2 :
    ∀ x q : Fin 6, x ∈ cyclicInterval 6 2 q →
      q = ⟨(x.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ ∨ q = ⟨(x.val + 2) % 6, Nat.mod_lt _ (by omega)⟩ := by decide

private lemma m41_fin6_mem_of_m1_m2 :
    ∀ j q : Fin 6,
      ⟨(j.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ ∈ cyclicInterval 6 3 q →
      ⟨(j.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ cyclicInterval 6 3 q →
      q = j ∨ q = ⟨(j.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by decide

private lemma m41_fin6_inter_I2_eq_m1 :
    ∀ j3 x : Fin 6,
      x ∈ cyclicInterval 6 2 j3 →
      x ∈ cyclicInterval 6 2 ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ →
      x = ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ := by decide

private lemma m41_fin6_P3_disj45 :
    ∀ q3 x : Fin 6,
      (2 : Fin 6) ∈ cyclicInterval 6 2 q3 →
      x ∈ cyclicInterval 6 2 q3 → x ≠ 4 ∧ x ≠ 5 := by decide

private lemma m41_fin6_I2_0_sub :
    ∀ x : Fin 6, x ∈ cyclicInterval 6 2 0 → x ∈ ({4, 5} : Finset (Fin 6)) := by decide

private lemma m41_fin6_I3_0_sub :
    ∀ x : Fin 6, x ∈ cyclicInterval 6 3 0 → x ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide

private lemma m41_fin6_I4_0_sub :
    ∀ (p : Fin 3) (x : Fin 6), x ∈ cyclicInterval 6 (p.val + 2) 0 → x ∈ ({2, 3, 4, 5} : Finset (Fin 6)) := by decide

private lemma m41_fin6_I3_34_sub :
    ∀ x : Fin 6, x ∈ cyclicInterval 6 3 3 → x ∈ cyclicInterval 6 3 4 → x ∈ ({1, 2} : Finset (Fin 6)) := by decide

private lemma m41_fin6_not_I2_j3p1 :
    ∀ j3 : Fin 6, ⟨(j3.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∉
      cyclicInterval 6 2 ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by decide

private lemma m41_fin6_I3_j3m2_sub :
    ∀ j3 q : Fin 6, ⟨(j3.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ cyclicInterval 6 3 q →
      q = ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ ∨ q = j3 ∨ q = ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ := by decide

private lemma m41_fin6_I2_3_sub :
    ∀ q : Fin 6, (3 : Fin 6) ∈ cyclicInterval 6 2 q → q = 4 ∨ q = 5 := by decide

private lemma m41_fin4_eq (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

private lemma m41_fin6_Q_of_I2_card2 {x : Fin 6} {Q : Finset (Fin 6)} (hQ2 : 2 ≤ Q.card)
    (hx : ∀ q ∈ Q, x ∈ cyclicInterval 6 2 q) :
    Q = {⟨(x.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, ⟨(x.val + 2) % 6, Nat.mod_lt _ (by omega)⟩} := by
  let S : Finset (Fin 6) := {⟨(x.val + 1) % 6, Nat.mod_lt _ (by omega)⟩, ⟨(x.val + 2) % 6, Nat.mod_lt _ (by omega)⟩}
  have hsub : Q ⊆ S := fun q hq => by
    rcases m41_fin6_mem_of_I2 x q (hx q hq) with rfl | rfl <;> simp [S]
  have hScard : S.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  dsimp only [S] at hScard
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

private lemma m41_fin6_P_of_I2_card2 {q : Fin 6} {P : Finset (Fin 6)} (hP2 : 2 ≤ P.card)
    (hP : P ⊆ cyclicInterval 6 2 q) : P = cyclicInterval 6 2 q := by
  have hIcard : (cyclicInterval 6 2 q).card = 2 := m41_fin6_I2_card q
  exact Finset.eq_of_subset_of_card_le hP (by omega)

private lemma m41_fin6_Q_of_P2_I3 {j : Fin 6} {Q : Finset (Fin 6)} (hQ2 : 2 ≤ Q.card)
    (hsub : cyclicInterval 6 2 j ⊆ Finset.univ.filter fun x => ∀ q ∈ Q, x ∈ cyclicInterval 6 3 q) :
    Q = {j, ⟨(j.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} := by
  let S : Finset (Fin 6) := {j, ⟨(j.val + 1) % 6, Nat.mod_lt _ (by omega)⟩}
  have hQS : Q ⊆ S := fun q hq => by
    have h1 : ∀ x ∈ cyclicInterval 6 2 j, x ∈ cyclicInterval 6 3 q := fun x hx =>
      (Finset.mem_filter.mp (hsub hx)).2 q hq
    have hm1 := h1 ⟨(j.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ (m41_fin6_mem_I2_m1 j)
    have hm2 := h1 ⟨(j.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ (m41_fin6_mem_I2_m2 j)
    rcases m41_fin6_mem_of_m1_m2 j q hm1 hm2 with rfl | rfl <;> simp [S]
  have hScard : S.card = 2 := Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
  dsimp only [S] at hScard
  exact Finset.eq_of_subset_of_card_le hQS (by omega)

private lemma m41_outDeg_split_CE {n L r : ℕ} (H : OrientedDigraph n)
    (c : Fin L → Fin n) (hc_inj : Function.Injective c)
    (t : Fin r → Fin n) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c) (k : Fin r) :
    (H.outNbrs (t k)).card =
      (Finset.univ.filter fun j : Fin L => H.adj (t k) (c j) = true).card +
      (Finset.univ.filter fun m : Fin r => H.adj (t k) (t m) = true).card := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  have hdisj : Disjoint (H.outNbrs (t k) ∩ C) (H.outNbrs (t k) ∩ E) := Finset.disjoint_left.mpr fun x h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have hu : (H.outNbrs (t k) ∩ C) ∪ (H.outNbrs (t k) ∩ E) = H.outNbrs (t k) := by
    ext x; by_cases hx : x ∈ C <;> simp [E, hx]
  have hCeq : (H.outNbrs (t k) ∩ C).card = (Finset.univ.filter fun j : Fin L => H.adj (t k) (c j) = true).card := by
    refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp hx).2)) ?_ ?_ ?_
    · intro x hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hx).2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩
    · intro x1 hx1 x2 hx2 h
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hx1).2)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hx2).2)).2
      rw [← h1, ← h2, h]
    · intro j hj
      have hmem : c j ∈ H.outNbrs (t k) ∩ C := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
          Finset.mem_image_of_mem c (Finset.mem_univ j)⟩
      refine ⟨c j, hmem, hc_inj (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp hmem).2)).2⟩
  have hEeq : (H.outNbrs (t k) ∩ E).card = (Finset.univ.filter fun m : Fin r => H.adj (t k) (t m) = true).card := by
    have hE_im : ∀ x, x ∈ E → x ∈ Finset.univ.image t := fun x hx => ht_img.symm ▸ hx
    refine Finset.card_bij (fun x hx => Classical.choose (Finset.mem_image.mp (hE_im x (Finset.mem_inter.mp hx).2))) ?_ ?_ ?_
    · intro x hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp (hE_im x (Finset.mem_inter.mp hx).2))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.2.symm ▸ (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2⟩
    · intro x1 hx1 x2 hx2 h
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (hE_im x1 (Finset.mem_inter.mp hx1).2))).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (hE_im x2 (Finset.mem_inter.mp hx2).2))).2
      rw [← h1, ← h2, h]
    · intro m hm
      have hmem : t m ∈ H.outNbrs (t k) ∩ E := Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩,
          by have hm' : t m ∈ Finset.univ.image t := Finset.mem_image_of_mem t (Finset.mem_univ m)
             rw [ht_img] at hm'; exact hm'⟩
      refine ⟨t m, hmem, ht_inj (Classical.choose_spec (Finset.mem_image.mp (hE_im (t m) (Finset.mem_inter.mp hmem).2))).2⟩
  rw [← hu, Finset.card_union_of_disjoint hdisj, hCeq, hEeq]

private lemma m41_fin_lt_card {r : ℕ} (k : Fin r) :
    (Finset.univ.filter fun m : Fin r => m.val < k.val).card = k.val := by
  refine (Finset.card_bij (fun m _ => m.val)
    (fun m hm => Finset.mem_range.mpr (Finset.mem_filter.mp hm).2)
    (fun _ _ _ _ h => Fin.ext h)
    (fun i hi => ⟨⟨i, lt_trans (Finset.mem_range.mp hi) k.isLt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)).trans
    (Finset.card_range k.val)

/-- Case `L = 7` of the 10-vertex `QFree(5)` lemma (`|H_3| ≤ 4`). -/
private lemma m41_tenVertex_L7 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 7 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 7, H.adj (c i) (c ⟨(i.val + 1) % 7, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 6) :
    (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card).card ≤ 5 := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  have hC_card : C.card = 7 := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
  have hE_card : E.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC_card]
  obtain ⟨t, ht_inj, ht_img, ht_ord⟩ :=
    m41_dag_revTopOrder H 3 E hE_card (m41_subset_dag_of_card_lt_girth (L := 7) H hLfree (by omega))
  let P : Fin 3 → Finset (Fin 7) := fun k => Finset.univ.filter fun j : Fin 7 => H.adj (c j) (t k) = true
  let Q : Fin 3 → Finset (Fin 7) := fun k => Finset.univ.filter fun j : Fin 7 => H.adj (t k) (c j) = true
  have hdeg_split : ∀ k : Fin 3, (H.outNbrs (t k)).card =
      (Q k).card + (Finset.univ.filter fun m : Fin 3 => H.adj (t k) (t m) = true).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 3, (Finset.univ.filter fun m : Fin 3 => H.adj (t k) (t m) = true).card ≤ k.val := fun k => by
    have hsub : (Finset.univ.filter fun m : Fin 3 => H.adj (t k) (t m) = true) ⊆
        Finset.univ.filter fun m : Fin 3 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce : ∀ (k m : Fin 3) (p : ℕ), p ≤ 2 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 7 => ∀ q ∈ Q m, x ∈ cyclicInterval 7 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq =>
        m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hq).2⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  -- Every vertex `t k` reaches some `t m` with `m ≤ k` and `(Q m).Nonempty` in `≤ k.val - m.val` steps!
  have hQ0_ne : (Q 0).Nonempty := by
    have h1 := hmin1 (t 0); have h2 := hdeg_split 0; have h3 := hEout_le 0
    exact Finset.card_pos.mp (by omega)
  have hP0_le : (P 0).card ≤ 2 := by
    have := hbounce 0 0 0 (Nat.zero_le _) rfl hQ0_ne; have := hQ0_ne.card_pos; omega
  have hP1_le : (P 1).card ≤ 3 := by
    by_cases hQ1 : (Q 1).Nonempty
    · have := hbounce 1 1 0 (Nat.zero_le _) rfl hQ1; have := hQ1.card_pos; omega
    · have h1 := hmin1 (t 1); have h2 := hdeg_split 1
      have hQ10 : (Q 1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ1)
      have hex : (Finset.univ.filter fun m : Fin 3 => H.adj (t 1) (t m) = true).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨m, hm⟩ := hex
      have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
      subst hm0
      have := hbounce 1 0 1 (by omega) ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩ hQ0_ne
      have := hQ0_ne.card_pos; omega
  have hP2_le : (P 2).card ≤ 4 := by
    by_cases hQ2 : (Q 2).Nonempty
    · have := hbounce 2 2 0 (Nat.zero_le _) rfl hQ2; have := hQ2.card_pos; omega
    · have h1 := hmin1 (t 2); have h2 := hdeg_split 2
      have hQ20 : (Q 2).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ2)
      obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m : Fin 3 => H.adj (t 2) (t m) = true).card)
      have hm_lt := ht_ord 2 m (Finset.mem_filter.mp hm).2
      have hadj2m := (Finset.mem_filter.mp hm).2
      by_cases hm0 : m = 0
      · subst hm0; have := hbounce 2 0 1 (by omega) ⟨t 0, hadj2m, rfl⟩ hQ0_ne; have := hQ0_ne.card_pos; omega
      · have hm1 : m = 1 := Fin.ext (by have : m.val ≠ 0 := fun h => hm0 (Fin.ext h); omega)
        subst hm1
        by_cases hQ1 : (Q 1).Nonempty
        · have := hbounce 2 1 1 (by omega) ⟨t 1, hadj2m, rfl⟩ hQ1; have := hQ1.card_pos; omega
        · have h1' := hmin1 (t 1); have h2' := hdeg_split 1
          have hQ10 : (Q 1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ1)
          obtain ⟨m', hm'⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m' : Fin 3 => H.adj (t 1) (t m') = true).card)
          have hm'0 : m' = 0 := Fin.ext (by have := ht_ord 1 m' (Finset.mem_filter.mp hm').2; omega)
          subst hm'0
          have := hbounce 2 0 2 le_rfl ⟨t 1, hadj2m, ⟨t 0, (Finset.mem_filter.mp hm').2, rfl⟩⟩ hQ0_ne
          have := hQ0_ne.card_pos; omega
  -- If `t 0 ∈ H3`, then `|Q 0| ≥ 3`, `|P 0| = 0`, `|P 1| ≤ 2`, `|P 2| ≤ 3`!
  have ht0_H3 : 3 ≤ (H.outNbrs (t 0)).card → (P 0).card = 0 ∧ (P 1).card ≤ 2 ∧ (P 2).card ≤ 3 := fun h0 => by
    have hQ0_3 : 3 ≤ (Q 0).card := by have := hdeg_split 0; have := hEout_le 0; omega
    have hp0 : (P 0).card = 0 := by have := hbounce 0 0 0 (Nat.zero_le _) rfl hQ0_ne; omega
    have hp1 : (P 1).card ≤ 2 := by
      by_cases hQ1 : (Q 1).Nonempty
      · have := hbounce 1 1 0 (Nat.zero_le _) rfl hQ1; have := hQ1.card_pos; omega
      · have h1 := hmin1 (t 1); have h2 := hdeg_split 1
        have hQ10 : (Q 1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ1)
        obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m : Fin 3 => H.adj (t 1) (t m) = true).card)
        have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
        subst hm0
        have := hbounce 1 0 1 (by omega) ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩ hQ0_ne; omega
    have hp2 : (P 2).card ≤ 3 := by
      by_cases hQ2 : (Q 2).Nonempty
      · have := hbounce 2 2 0 (Nat.zero_le _) rfl hQ2; have := hQ2.card_pos; omega
      · have h1 := hmin1 (t 2); have h2 := hdeg_split 2
        have hQ20 : (Q 2).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ2)
        obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m : Fin 3 => H.adj (t 2) (t m) = true).card)
        have hm_lt := ht_ord 2 m (Finset.mem_filter.mp hm).2
        have hadj2m := (Finset.mem_filter.mp hm).2
        by_cases hm0 : m = 0
        · subst hm0; have := hbounce 2 0 1 (by omega) ⟨t 0, hadj2m, rfl⟩ hQ0_ne; omega
        · have hm1 : m = 1 := Fin.ext (by have : m.val ≠ 0 := fun h => hm0 (Fin.ext h); omega)
          subst hm1
          by_cases hQ1 : (Q 1).Nonempty
          · have := hbounce 2 1 1 (by omega) ⟨t 1, hadj2m, rfl⟩ hQ1; have := hQ1.card_pos; omega
          · have h1' := hmin1 (t 1); have h2' := hdeg_split 1
            have hQ10 : (Q 1).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ1)
            obtain ⟨m', hm'⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m' : Fin 3 => H.adj (t 1) (t m') = true).card)
            have hm'0 : m' = 0 := Fin.ext (by have := ht_ord 1 m' (Finset.mem_filter.mp hm').2; omega)
            subst hm'0
            have := hbounce 2 0 2 le_rfl ⟨t 1, hadj2m, ⟨t 0, (Finset.mem_filter.mp hm').2, rfl⟩⟩ hQ0_ne; omega
    exact ⟨hp0, hp1, hp2⟩
  have ht1_H3 : 3 ≤ (H.outNbrs (t 1)).card → (P 1).card ≤ 1 ∧ (P 2).card ≤ 3 := fun h1 => by
    have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; omega
    have hQ1_ne : (Q 1).Nonempty := Finset.card_pos.mp (by omega)
    have hp1 : (P 1).card ≤ 1 := by have := hbounce 1 1 0 (Nat.zero_le _) rfl hQ1_ne; omega
    have hp2 : (P 2).card ≤ 3 := by
      by_cases hQ2 : (Q 2).Nonempty
      · have := hbounce 2 2 0 (Nat.zero_le _) rfl hQ2; have := hQ2.card_pos; omega
      · have hm1 := hmin1 (t 2); have h2 := hdeg_split 2
        have hQ20 : (Q 2).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ2)
        obtain ⟨m, hm⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun m : Fin 3 => H.adj (t 2) (t m) = true).card)
        have hm_lt := ht_ord 2 m (Finset.mem_filter.mp hm).2
        have hadj2m := (Finset.mem_filter.mp hm).2
        by_cases hm0 : m = 0
        · subst hm0; have := hbounce 2 0 1 (by omega) ⟨t 0, hadj2m, rfl⟩ hQ0_ne; have := hQ0_ne.card_pos; omega
        · have hm1 : m = 1 := Fin.ext (by have : m.val ≠ 0 := fun h => hm0 (Fin.ext h); omega)
          subst hm1; have := hbounce 2 1 1 (by omega) ⟨t 1, hadj2m, rfl⟩ hQ1_ne; omega
    exact ⟨hp1, hp2⟩
  have ht2_H3 : 3 ≤ (H.outNbrs (t 2)).card → (P 2).card ≤ 2 := fun h2 => by
    have hQ2_1 : 1 ≤ (Q 2).card := by have := hdeg_split 2; have := hEout_le 2; omega
    have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Count `|H3| = a + b`!
  let Aset := Finset.univ.filter fun k : Fin 3 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 7 => 3 ≤ (H.outNbrs (c j)).card
  have h2b := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hsumP : ∑ k : Fin 3, (P k).card = (P 0).card + (P 1).card + (P 2).card := by
    rw [Fin.sum_univ_three]
  have hAcard : Aset.card = (if 3 ≤ (H.outNbrs (t 0)).card then 1 else 0) +
      (if 3 ≤ (H.outNbrs (t 1)).card then 1 else 0) + (if 3 ≤ (H.outNbrs (t 2)).card then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_three]
  have hH3_eq : (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card).card = Aset.card + Bset.card := by
    have hdisj : Disjoint (Aset.image t) (Bset.image c) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hmemE : t k ∈ E := by rw [← ht_img]; exact Finset.mem_image_of_mem t (Finset.mem_univ k)
      exact (Finset.mem_sdiff.mp hmemE).2 (hj ▸ Finset.mem_image_of_mem c (Finset.mem_univ j))
    have hu : Aset.image t ∪ Bset.image c = Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card := by
      ext v; simp only [Finset.mem_union, Finset.mem_image, Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hv
        by_cases hvC : v ∈ C
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC; exact Or.inr ⟨j, hv, rfl⟩
        · have hvE : v ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
          rw [← ht_img] at hvE; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvE
          exact Or.inl ⟨k, hv, rfl⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ht_inj,
      Finset.card_image_of_injective _ hc_inj]
  rw [hH3_eq]
  -- Case split on the 8 boolean combinations of `t 0, t 1, t 2 ∈ H3`: every single one gives `a + b ≤ 4 ≤ 5`!
  by_cases h0 : 3 ≤ (H.outNbrs (t 0)).card <;>
  by_cases h1 : 3 ≤ (H.outNbrs (t 1)).card <;>
  by_cases h2 : 3 ≤ (H.outNbrs (t 2)).card
  · have := ht0_H3 h0; have := ht1_H3 h1; have := ht2_H3 h2
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht0_H3 h0; have := ht1_H3 h1
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht0_H3 h0; have := ht2_H3 h2
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht0_H3 h0
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht1_H3 h1; have := ht2_H3 h2
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht1_H3 h1
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · have := ht2_H3 h2
    simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega
  · simp only [h0, h1, h2, ↓reduceIte] at hAcard; dsimp only [P, Bset] at *; omega

private lemma m41_L6_a_le3 (H : OrientedDigraph 10) (_hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card) :
    (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3 := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  -- FIRST: Eliminate `Aset.card = 4` (`a = 4`, so `b ≥ 2`, `∑ |P| ≥ 4`) for ALL `E1`!
  have ha_lt4 : Aset.card ≤ 3 := by
    by_contra ha4
    have hA_le4 : Aset.card ≤ 4 := (Finset.card_le_univ Aset).trans (by simp)
    have hallH3 : ∀ k : Fin 4, 3 ≤ (H.outNbrs (t k)).card := fun k => by
      have hEq : Aset = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_univ, Fintype.card_fin]; omega)
      have : k ∈ Aset := hEq ▸ Finset.mem_univ k
      exact (Finset.mem_filter.mp this).2
    have hQ0_3 : 3 ≤ (Q 0).card := by have := hdeg_split 0; have := hEout_le 0; have := hallH3 0; omega
    have hP0_0 : (P 0).card = 0 := by have := hbounce 0 0 0 (Nat.zero_le _) rfl ⟨0, h0_in_Q0⟩; omega
    have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := hallH3 1; omega
    have hP1_1 : (P 1).card ≤ 1 := by have := hbounce 1 1 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hP2_1 : (P 2).card ≤ 1 := by
      by_cases hQ2 : 2 ≤ (Q 2).card
      · have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      · have hE2 : (Eout 2).card = 2 := by have := hdeg_split 2; have := hEout_le 2; have := hallH3 2; omega
        have hsub : Eout 2 ⊆ {0, 1} := fun m hm => by
          have := ht_ord 2 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
        have hEq : Eout 2 = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by rw [hE2]; decide)
        have h20 : H.adj (t 2) (t 0) = true := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1}); exact (Finset.mem_filter.mp hmem).2)
        have := hbounce 2 0 1 (by omega) ⟨t 0, h20, rfl⟩ ⟨0, h0_in_Q0⟩; omega
    have hP3_2 : (P 3).card ≤ 2 := by
      by_cases hQ3 : (Q 3).Nonempty
      · have := hbounce 3 3 0 (Nat.zero_le _) rfl hQ3; have := hQ3.card_pos; omega
      · have hE3 : (Eout 3).card = 3 := by
          have := hdeg_split 3; have := hEout_le 3; have := hallH3 3
          have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3); omega
        have hsub : Eout 3 ⊆ {0, 1, 2} := fun m hm => by
          have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
        have hEq : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hE3]; decide)
        have h30 : H.adj (t 3) (t 0) = true := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1, 2}); exact (Finset.mem_filter.mp hmem).2)
        have := hbounce 3 0 1 (by omega) ⟨t 0, h30, rfl⟩ ⟨0, h0_in_Q0⟩; omega
    have hsumP : ∑ k : Fin 4, (P k).card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
      rw [Fin.sum_univ_four]
    -- Tight equality forces `|P 3| = 2`, `|P 1| = |P 2| = 1`, `Bset.card = 2`, `|Q 3| = 1`, `t 3 → t 1, t 2`, `t 3 ↛ t 0`!
    have hP3_eq2 : (P 3).card = 2 := by omega
    have hP1_eq1 : (P 1).card = 1 := by omega
    have hP2_eq1 : (P 2).card = 1 := by omega
    have hQ3_eq1 : (Q 3).card = 1 := by
      by_contra hne1
      by_cases hQ3_0 : (Q 3).card = 0
      · have hE3 : (Eout 3).card = 3 := by have := hdeg_split 3; have := hEout_le 3; have := hallH3 3; omega
        have hsub : Eout 3 ⊆ {0, 1, 2} := fun m hm => by
          have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
        have hEq : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hE3]; decide)
        have h30 : H.adj (t 3) (t 0) = true := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1, 2}); exact (Finset.mem_filter.mp hmem).2)
        have := hbounce 3 0 1 (by omega) ⟨t 0, h30, rfl⟩ ⟨0, h0_in_Q0⟩; omega
      · have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    obtain ⟨j3, hj3Q⟩ := Finset.card_eq_one.mp hQ3_eq1
    have hP3_eq : P 3 = cyclicInterval 6 2 j3 :=
      m41_fin6_P_of_I2_card2 (by omega) fun x hx =>
        hbounce_set 3 3 0 (Nat.zero_le _) rfl x hx j3 (hj3Q ▸ Finset.mem_singleton_self j3)
    have h30_false : H.adj (t 3) (t 0) = false := by
      by_contra h30
      have := hbounce 3 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h30, rfl⟩ ⟨0, h0_in_Q0⟩; omega
    have hE3_eq : Eout 3 = {1, 2} := by
      have hE3_2 : 2 ≤ (Eout 3).card := by have := hdeg_split 3; have := hallH3 3; omega
      have hsub : Eout 3 ⊆ {1, 2} := fun m hm => by
        have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
        have hne0 : m ≠ 0 := fun h0 => by subst h0; have hm2 := (Finset.mem_filter.mp hm).2; rw [h30_false] at hm2; exact absurd hm2 (by decide)
        fin_cases m <;> simp_all
      exact Finset.eq_of_subset_of_card_le hsub (by rw [show ({1, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h31 : H.adj (t 3) (t 1) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_self 1 {2}); exact (Finset.mem_filter.mp hmem).2)
    have h32 : H.adj (t 3) (t 2) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)
    have hQ1_eq : Q 1 = {j3, ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} :=
      m41_fin6_Q_of_P2_I3 hQ1_2 fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq =>
        hbounce_set 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ x (hP3_eq ▸ hx) q hq⟩
    have hP1_eq : P 1 = {⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩} := by
      have hsub : P 1 ⊆ {⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩} := fun x hx => by
        have hm1 := hbounce_set 1 1 0 (Nat.zero_le _) rfl x hx j3 (hQ1_eq ▸ Finset.mem_insert_self _ _)
        have hm2 := hbounce_set 1 1 0 (Nat.zero_le _) rfl x hx ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
          (hQ1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        exact Finset.mem_singleton.mpr (m41_fin6_inter_I2_eq_m1 j3 x hm1 hm2)
      exact Finset.eq_of_subset_of_card_le hsub (by simp [hP1_eq1])
    -- Both elements of `P 3` must lie in `Bset`, hence `P 2` must cover `⟨(j3+4)%6⟩`!
    have hB_eq : Bset = P 3 := by
      have hsub : Bset ⊆ P 3 := fun j hj => by
        by_contra hnot3
        have hhit := hB_hit2 j hj
        have hsub2 : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {1, 2} := fun k hk => by
          have hjk := (Finset.mem_filter.mp hk).2
          rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
          · exfalso; rw [Finset.card_eq_zero.mp hP0_0] at hjk; exact Finset.notMem_empty j hjk
          · simp
          · simp
          · exact absurd hjk hnot3
        have h12 : j ∈ P 1 ∧ j ∈ P 2 := by
          have heq := Finset.eq_of_subset_of_card_le hsub2 (by rw [show ({1, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
          exact ⟨(by have hmem := m41_mem_of_eq heq (Finset.mem_insert_self 1 {2}); exact (Finset.mem_filter.mp hmem).2),
            (by have hmem := m41_mem_of_eq heq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)⟩
        have hP1P2 : P 1 = P 2 := by
          have : {j} ⊆ P 1 := Finset.singleton_subset_iff.mpr h12.1
          have : {j} ⊆ P 2 := Finset.singleton_subset_iff.mpr h12.2
          rw [← Finset.eq_of_subset_of_card_le ‹{j} ⊆ P 1› (by simp [hP1_eq1]),
            ← Finset.eq_of_subset_of_card_le ‹{j} ⊆ P 2› (by simp [hP2_eq1])]
        have hj_in_P1 := h12.1
        rw [hP1_eq, Finset.mem_singleton] at hj_in_P1
        have : j ∈ P 3 := by rw [hP3_eq, hj_in_P1]; exact m41_fin6_mem_I2_m1 j3
        exact hnot3 this
      exact Finset.eq_of_subset_of_card_le hsub (by rw [hP3_eq2]; omega)
    have hj4_P2 : ⟨(j3.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ P 2 := by
      have hj4_B : ⟨(j3.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ Bset := by
        rw [hB_eq, hP3_eq]; exact m41_fin6_mem_I2_m2 j3
      have hhit := hB_hit2 _ hj4_B
      by_contra hnot2
      have hsub2 : (Finset.univ.filter fun k : Fin 4 => ⟨(j3.val + 4) % 6, Nat.mod_lt _ (by omega)⟩ ∈ P k) ⊆ {3} := fun k hk => by
        have hjk := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exfalso; rw [Finset.card_eq_zero.mp hP0_0] at hjk; exact Finset.notMem_empty _ hjk
        · exfalso; rw [hP1_eq, Finset.mem_singleton] at hjk; fin_cases j3 <;> simp_all
        · exact absurd hjk hnot2
        · simp
      have := (Finset.card_le_card hsub2).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
    by_cases hQ2_2 : 2 ≤ (Q 2).card
    · have hQ2_eq : Q 2 = {j3, ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩} :=
        m41_fin6_Q_of_P2_I3 hQ2_2 fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq =>
          hbounce_set 3 2 1 (by omega) ⟨t 2, h32, rfl⟩ x (hP3_eq ▸ hx) q hq⟩
      have hm := hbounce_set 2 2 0 (Nat.zero_le _) rfl _ hj4_P2 ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩
        (hQ2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      exact m41_fin6_not_I2_j3p1 j3 hm
    · have hE2 : Eout 2 = {0, 1} := by
        have hE2_2 : (Eout 2).card = 2 := by have := hdeg_split 2; have := hEout_le 2; have := hallH3 2; omega
        have hsub : Eout 2 ⊆ {0, 1} := fun m hm => by
          have := ht_ord 2 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hE2_2]; decide)
      have h20 : H.adj (t 2) (t 0) = true := (by have hmem := m41_mem_of_eq hE2 (Finset.mem_insert_self 0 {1}); exact (Finset.mem_filter.mp hmem).2)
      -- Every `q ∈ Q 0` has `(j3+4)%6 ∈ I_3(q)` (since `t 2 → t 0`), forcing `Q 0 = {j3-1, j3, j3+1}`, so `j3-1 ∈ Q 0`!
      have hjm1_Q0 : ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ ∈ Q 0 := by
        let S3 : Finset (Fin 6) := {⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩, j3, ⟨(j3.val + 1) % 6, Nat.mod_lt _ (by omega)⟩}
        have hQ0_sub : Q 0 ⊆ S3 := fun q hq => by
          have hm := hbounce_set 2 0 1 (by omega) ⟨t 0, h20, rfl⟩ _ hj4_P2 q hq
          rcases m41_fin6_I3_j3m2_sub j3 q hm with rfl | rfl | rfl <;> simp [S3]
        have hS3_card : S3.card = 3 := by
          dsimp only [S3]
          rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            refine ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩),
            Finset.card_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
        have hQ0_eq : Q 0 = S3 := Finset.eq_of_subset_of_card_le hQ0_sub (by omega)
        rw [hQ0_eq]; exact Finset.mem_insert_self _ _
      -- 4-cycle `c (j3+5) → t 3 → t 2 → t 0 → c (j3+5)` contradicts `hLfree`!
      have hjm1_P3 : H.adj (c ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩) (t 3) = true := by
        have hm : ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩ ∈ P 3 := by rw [hP3_eq]; exact m41_fin6_mem_I2_m1 j3
        exact (Finset.mem_filter.mp hm).2
      exact hLfree ⟨4, by omega, by omega, c ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩,
        ⟨t 3, hjm1_P3, ⟨t 2, h32, ⟨t 0, h20, ⟨c ⟨(j3.val + 5) % 6, Nat.mod_lt _ (by omega)⟩,
          (Finset.mem_filter.mp hjm1_Q0).2, rfl⟩⟩⟩⟩⟩
  exact ha_lt4

private lemma m41_L6_E1_ge3 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_ge3 : 3 ≤ (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card) :
    False := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_ge3 : 3 ≤ E1.card := hE1_ge3
  -- Case 1: `E1.card = 4` (every `k` is a sink!)
  by_cases hE1_4 : E1.card = 4
  · have hE1_all : E1 = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [hE1_4])
    have hsum_le : ∑ k : Fin 4, (P k).card ≤ 2 * (4 - Aset.card) := by
      have h1 := Finset.sum_le_sum fun (k : Fin 4) (_ : k ∈ Finset.univ) => hsink_P k (hE1_all ▸ Finset.mem_univ k)
      have h2 : ∑ k : Fin 4, (if k ∈ Aset then 0 else 2) = 2 * (Finset.univ \ Aset).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
        have : ∀ k : Fin 4, (if k ∈ Aset then 0 else 2) = 2 * (if k ∈ Aset then 0 else 1) := fun k => by split_ifs <;> omega
        simp_rw [this, ← Finset.mul_sum]
        congr 1
        have hsp : (∑ k : Fin 4, if k ∈ Aset then 1 else 0) + (∑ k : Fin 4, if k ∈ Aset then 0 else 1) = 4 := by
          rw [← Finset.sum_add_distrib]; exact (Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl).trans (by simp)
        rw [← Finset.card_filter, show Finset.univ.filter (fun k : Fin 4 => k ∈ Aset) = Aset by ext x; simp] at hsp
        simp only [Finset.card_univ, Fintype.card_fin]; omega
      rw [h2, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h1
      exact h1
    omega
  -- Case 2: `E1.card = 3` (3 sinks + 1 non-sink `w`)
  by_cases hE1_3 : E1.card = 3
  · have hcomp_card : (Finset.univ \ E1).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hE1_3]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcomp_card
    have hw_notE1 : w ∉ E1 := (Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)).2
    have hEw_ne : (Eout w).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hw_notE1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    have hEw_sub : Eout w ⊆ E1 := fun m hm => by
      by_contra hnot
      have hm_w : m = w := Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      subst hm_w; have := (Finset.mem_filter.mp hm).2; rw [H.irrefl] at this; cases this
    have hPw_le3 : (P w).card ≤ 3 := by
      obtain ⟨s, hs⟩ := hEw_ne
      have := hbounce w s 1 (by omega) ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩ (hsink_Qne s (hEw_sub hs))
      have := (hsink_Qne s (hEw_sub hs)).card_pos; omega
    let A1 := E1 ∩ Aset
    have hsumE1 : ∑ s ∈ E1, (P s).card ≤ 2 * (3 - A1.card) := by
      have h1 := Finset.sum_le_sum fun s hs => hsink_P s hs
      have h2 : ∑ s ∈ E1, (if s ∈ Aset then 0 else 2) = 2 * (E1 \ A1).card := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left]
        have : ∀ s ∈ E1, (if s ∈ Aset then 0 else 2) = 2 * (if s ∈ A1 then 0 else 1) := fun s hs => by
          by_cases h : s ∈ Aset
          · have h' : s ∈ A1 := Finset.mem_inter.mpr ⟨hs, h⟩; simp [h, h']
          · have h' : s ∉ A1 := fun hm => h (Finset.mem_inter.mp hm).2; simp [h, h']
        rw [Finset.sum_congr rfl this, ← Finset.mul_sum]; congr 1
        have hsp : (∑ s ∈ E1, if s ∈ A1 then 1 else 0) + (∑ s ∈ E1, if s ∈ A1 then 0 else 1) = E1.card := by
          rw [← Finset.sum_add_distrib]; exact (Finset.sum_congr rfl fun s _ => by split_ifs <;> rfl).trans (by simp)
        have hf : (∑ s ∈ E1, if s ∈ A1 then 1 else 0) = A1.card := by
          rw [← Finset.card_filter, show E1.filter (fun s => s ∈ A1) = A1 by ext x; simp [A1]]
        have hA1_le : A1.card ≤ E1.card := Finset.card_le_card Finset.inter_subset_left
        change (∑ s ∈ E1, if s ∈ A1 then 0 else 1) = E1.card - A1.card
        omega
      rw [h2, Finset.card_sdiff_of_subset Finset.inter_subset_left, hE1_3] at h1; exact h1
    have hsum_all : ∑ k : Fin 4, (P k).card = (P w).card + ∑ s ∈ E1, (P s).card := by
      have hdisj : Disjoint ({w} : Finset (Fin 4)) E1 := Finset.disjoint_singleton_left.mpr hw_notE1
      have hu : {w} ∪ E1 = Finset.univ := by rw [← hw_eq, Finset.sdiff_union_of_subset (Finset.subset_univ _)]
      rw [← hu, Finset.sum_union hdisj, Finset.sum_singleton]
    have hAsplit : Aset.card = A1.card + (if w ∈ Aset then 1 else 0) := by
      have hdisj : Disjoint A1 (Aset ∩ {w}) := Finset.disjoint_left.mpr fun x h1 h2 =>
        hw_notE1 (Finset.mem_singleton.mp (Finset.mem_inter.mp h2).2 ▸ (Finset.mem_inter.mp h1).1)
      have hu : A1 ∪ (Aset ∩ {w}) = Aset := by
        ext x; simp only [Finset.mem_union, A1, Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> exact h
        · intro hx; by_cases hxE : x ∈ E1
          · exact Or.inl ⟨hxE, hx⟩
          · exact Or.inr ⟨hx, Finset.mem_singleton.mp (hw_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxE⟩)⟩
      conv_lhs => rw [← hu]
      rw [Finset.card_union_of_disjoint hdisj]
      congr 1; by_cases hwA : w ∈ Aset
      · rw [Finset.inter_singleton_of_mem hwA, Finset.card_singleton, ite_eq_left hwA]
      · have hem : Aset ∩ {w} = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hwA (Finset.mem_singleton.mp (Finset.mem_inter.mp hx).2 ▸ (Finset.mem_inter.mp hx).1)
        rw [hem, Finset.card_empty, ite_eq_right hwA]
    by_cases hwA : w ∈ Aset
    · simp only [hwA, ↓reduceIte] at hAsplit
      by_cases hA1_0 : A1.card = 0
      · omega
      · have hPw_le2 : (P w).card ≤ 2 := by
          by_cases hQw : (Q w).Nonempty
          · have := hbounce w w 0 (Nat.zero_le _) rfl hQw; have := hQw.card_pos; omega
          · have hEw3 : (Eout w).card = 3 := by
              have := hdeg_split w; have := (Finset.mem_filter.mp hwA).2
              have h0 : (Q w).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQw)
              have hle : (Eout w).card ≤ 3 := (Finset.card_le_card hEw_sub).trans (le_of_eq hE1_3); omega
            have hEw_eq : Eout w = E1 := Finset.eq_of_subset_of_card_le hEw_sub (by omega)
            obtain ⟨s, hsA1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
            have hsE1 := (Finset.mem_inter.mp hsA1).1
            have hsA := (Finset.mem_inter.mp hsA1).2
            have hQs3 : 3 ≤ (Q s).card := by
              have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hsE1).2]; rfl
              have := (Finset.mem_filter.mp hsA).2; omega
            have := hbounce w s 1 (by omega) ⟨t s, (by have hmem := m41_mem_of_eq hEw_eq (hsE1); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s hsE1)
            omega
        omega
    · simp only [hwA, ↓reduceIte] at hAsplit
      omega
  have hE1_le4 : E1.card ≤ 4 := (Finset.card_le_univ E1).trans (by simp)
  omega

private lemma m41_L6_E1_eq2 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_2 : (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card = 2) :
    False := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_2 : E1.card = 2 := hE1_2
  have hcomp_card : (Finset.univ \ E1).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hE1_2]
  obtain ⟨s1, s2, hs12, hE1_eq⟩ := Finset.card_eq_two.mp hE1_2
  obtain ⟨u0, v0, huv0, hcomp_eq⟩ := Finset.card_eq_two.mp hcomp_card
  let u := if u0.val < v0.val then u0 else v0
  let v := if u0.val < v0.val then v0 else u0
  have huv_lt : u.val < v.val := by
    dsimp only [u, v]; split_ifs with h
    · exact h
    · have : u0.val ≠ v0.val := fun heq => huv0 (Fin.ext heq); omega
  have hcomp_uv : Finset.univ \ E1 = {u, v} := by
    rw [hcomp_eq]; dsimp only [u, v]; split_ifs
    · rfl
    · exact Finset.pair_comm u0 v0
  have hs1_E1 : s1 ∈ E1 := hE1_eq ▸ Finset.mem_insert_self s1 {s2}
  have hs2_E1 : s2 ∈ E1 := hE1_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s2)
  have hu_notE1 : u ∉ E1 := (Finset.mem_sdiff.mp (hcomp_uv ▸ Finset.mem_insert_self u {v})).2
  have hv_notE1 : v ∉ E1 := (Finset.mem_sdiff.mp (hcomp_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v))).2
  have huv_ne : u ≠ v := fun h => by rw [h] at huv_lt; omega
  have hEu_sub : Eout u ⊆ {s1, s2} := fun m hm => by
    rw [← hE1_eq]; by_contra hnot
    have hm_uv := Finset.mem_insert.mp (hcomp_uv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
    have hord := ht_ord u m (Finset.mem_filter.mp hm).2
    rcases hm_uv with rfl | hm_v
    · omega
    · rw [Finset.mem_singleton.mp hm_v] at hord; omega
  have hEv_sub : Eout v ⊆ {s1, s2, u} := fun m hm => by
    have hord := ht_ord v m (Finset.mem_filter.mp hm).2
    by_cases hmE : m ∈ E1
    · rw [hE1_eq] at hmE; rcases Finset.mem_insert.mp hmE with rfl | h2
      · simp
      · rw [Finset.mem_singleton.mp h2]; simp
    · have hm_uv := Finset.mem_insert.mp (hcomp_uv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmE⟩)
      rcases hm_uv with rfl | hm_v
      · simp
      · rw [Finset.mem_singleton.mp hm_v] at hord; omega
  have hEu_ne : (Eout u).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hu_notE1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hEv_ne : (Eout v).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => hv_notE1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hPu_le3 : (P u).card ≤ 3 := by
    obtain ⟨s, hs⟩ := hEu_ne
    have hsE1 : s ∈ E1 := hE1_eq ▸ hEu_sub hs
    have := hbounce u s 1 (by omega) ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩ (hsink_Qne s hsE1)
    have := (hsink_Qne s hsE1).card_pos; omega
  have hPv_le4 : (P v).card ≤ 4 := by
    obtain ⟨m, hm⟩ := hEv_ne
    by_cases hmE : m ∈ E1
    · have := hbounce v m 1 (by omega) ⟨t m, (Finset.mem_filter.mp hm).2, rfl⟩ (hsink_Qne m hmE)
      have := (hsink_Qne m hmE).card_pos; omega
    · have hmu : m = u := by
        have := Finset.mem_insert.mp (hcomp_uv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmE⟩)
        rcases this with h | h
        · exact h
        · rw [Finset.mem_singleton.mp h] at hm; have := ht_ord v v (Finset.mem_filter.mp hm).2; omega
      subst hmu
      obtain ⟨s, hs⟩ := hEu_ne
      have hsE1 : s ∈ E1 := hE1_eq ▸ hEu_sub hs
      have := hbounce v s 2 (by omega) ⟨t u, (Finset.mem_filter.mp hm).2, ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩⟩ (hsink_Qne s hsE1)
      have := (hsink_Qne s hsE1).card_pos; omega
  have hsum_uv : ∑ k : Fin 4, (P k).card = (P s1).card + (P s2).card + (P u).card + (P v).card := by
    have hdisj : Disjoint E1 ({u, v} : Finset (Fin 4)) := Finset.disjoint_right.mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hu_notE1
      · exact Finset.mem_singleton.mp hx2 ▸ hv_notE1
    have hu_all : E1 ∪ {u, v} = Finset.univ := by rw [← hcomp_uv, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [← hu_all, Finset.sum_union hdisj, hE1_eq, Finset.sum_pair hs12, Finset.sum_pair huv_ne]; omega
  have hA_uv : Aset.card = (if s1 ∈ Aset then 1 else 0) + (if s2 ∈ Aset then 1 else 0) +
      (if u ∈ Aset then 1 else 0) + (if v ∈ Aset then 1 else 0) := by
    have hdisj : Disjoint E1 ({u, v} : Finset (Fin 4)) := Finset.disjoint_right.mpr fun x hx => by
      rcases Finset.mem_insert.mp hx with rfl | hx2
      · exact hu_notE1
      · exact Finset.mem_singleton.mp hx2 ▸ hv_notE1
    have hu_all : E1 ∪ {u, v} = Finset.univ := by rw [← hcomp_uv, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
    rw [Finset.card_filter, ← hu_all, Finset.sum_union hdisj, hE1_eq, Finset.sum_pair hs12, Finset.sum_pair huv_ne]
    simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hPs1 := hsink_P s1 hs1_E1; have hPs2 := hsink_P s2 hs2_E1
  -- Subcase `s1 ∈ Aset ∧ s2 ∈ Aset`:
  by_cases hs1A : s1 ∈ Aset <;> by_cases hs2A : s2 ∈ Aset
  · simp only [hs1A, hs2A, ↓reduceIte] at hPs1 hPs2 hA_uv
    have hPu_1 : (P u).card ≤ 1 := by
      obtain ⟨s, hs⟩ := hEu_ne
      have hsE1 : s ∈ E1 := hE1_eq ▸ hEu_sub hs
      have hsA : s ∈ Aset := by
        rcases Finset.mem_insert.mp (hEu_sub hs) with rfl | h2
        · exact hs1A
        · exact Finset.mem_singleton.mp h2 ▸ hs2A
      have hQs3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hsE1).2]; rfl
        have := (Finset.mem_filter.mp hsA).2; omega
      have := hbounce u s 1 (by omega) ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩ (hsink_Qne s hsE1); omega
    have hPv_2 : (P v).card ≤ 2 := by
      obtain ⟨m, hm⟩ := hEv_ne
      by_cases hmE : m ∈ E1
      · have hmA : m ∈ Aset := by
          rcases Finset.mem_insert.mp (hE1_eq ▸ hmE) with rfl | h2
          · exact hs1A
          · exact Finset.mem_singleton.mp h2 ▸ hs2A
        have hQm3 : 3 ≤ (Q m).card := by
          have := hdeg_split m; have h0 : (Eout m).card = 0 := by rw [(Finset.mem_filter.mp hmE).2]; rfl
          have := (Finset.mem_filter.mp hmA).2; omega
        have := hbounce v m 1 (by omega) ⟨t m, (Finset.mem_filter.mp hm).2, rfl⟩ (hsink_Qne m hmE); omega
      · have hmu : m = u := by
          rcases Finset.mem_insert.mp (hcomp_uv ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hmE⟩) with h | h
          · exact h
          · rw [Finset.mem_singleton.mp h] at hm; have := ht_ord v v (Finset.mem_filter.mp hm).2; omega
        subst hmu; obtain ⟨s, hs⟩ := hEu_ne
        have hsE1 : s ∈ E1 := hE1_eq ▸ hEu_sub hs
        have hsA : s ∈ Aset := by
          rcases Finset.mem_insert.mp (hEu_sub hs) with rfl | h2
          · exact hs1A
          · exact Finset.mem_singleton.mp h2 ▸ hs2A
        have hQs3 : 3 ≤ (Q s).card := by
          have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hsE1).2]; rfl
          have := (Finset.mem_filter.mp hsA).2; omega
        have := hbounce v s 2 (by omega) ⟨t u, (Finset.mem_filter.mp hm).2, ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩⟩ (hsink_Qne s hsE1); omega
    have hPv_A : v ∈ Aset → (P v).card ≤ 1 := fun hvA => by
      by_cases hQv2 : 2 ≤ (Q v).card
      · have := hbounce v v 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      · have hEv2 : 2 ≤ (Eout v).card := by have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2; omega
        have hex : ∃ s ∈ Eout v, s ∈ E1 := by
          by_contra hall; push Not at hall
          have hsub : Eout v ⊆ {u} := fun m hm => by
            have := hEv_sub hm; rcases Finset.mem_insert.mp this with rfl | h2
            · exact absurd hs1_E1 (hall _ hm)
            · rcases Finset.mem_insert.mp h2 with rfl | h3
              · exact absurd hs2_E1 (hall _ hm)
              · exact h3
          have := (Finset.card_le_card hsub).trans (by simp : ({u} : Finset (Fin 4)).card ≤ 1); omega
        obtain ⟨s, hs, hsE1⟩ := hex
        have hsA : s ∈ Aset := by
          rcases Finset.mem_insert.mp (hE1_eq ▸ hsE1) with rfl | h2
          · exact hs1A
          · exact Finset.mem_singleton.mp h2 ▸ hs2A
        have hQs3 : 3 ≤ (Q s).card := by
          have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hsE1).2]; rfl
          have := (Finset.mem_filter.mp hsA).2; omega
        have := hbounce v s 1 (by omega) ⟨t s, (Finset.mem_filter.mp hs).2, rfl⟩ (hsink_Qne s hsE1); omega
    by_cases hvA : v ∈ Aset
    · have := hPv_A hvA; simp only [hvA, ↓reduceIte] at hA_uv; omega
    · simp only [hvA, ↓reduceIte] at hA_uv; omega
  -- Subcase `a' = 1` (`s1 ∈ Aset, s2 ∉ Aset`, and symmetrically `s1 ∉ Aset, s2 ∈ Aset`) — unified via a single helper!
  · -- `s1 ∈ Aset`, `s2 ∉ Aset`:
    simp only [hs1A, hs2A, ↓reduceIte] at hPs1 hPs2 hA_uv
    have hQs1_3 : 3 ≤ (Q s1).card := by
      have := hdeg_split s1; have h0 : (Eout s1).card = 0 := by rw [(Finset.mem_filter.mp hs1_E1).2]; rfl
      have := (Finset.mem_filter.mp hs1A).2; omega
    have hPu_A : u ∈ Aset → (P u).card ≤ 1 := fun huA => by
      by_cases hQu2 : 2 ≤ (Q u).card
      · have := hbounce u u 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      · have hEu2 : (Eout u).card = 2 := by
          have := hdeg_split u; have := (Finset.mem_filter.mp huA).2
          have hle := (Finset.card_le_card hEu_sub).trans (by rw [Finset.card_pair hs12]); omega
        have hEq : Eout u = {s1, s2} := Finset.eq_of_subset_of_card_le hEu_sub (by rw [Finset.card_pair hs12]; omega)
        have := hbounce u s1 1 (by omega) ⟨t s1, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s1 hs1_E1); omega
    have hPv_A : v ∈ Aset → (P v).card ≤ 2 := fun hvA => by
      by_cases hQv : (Q v).Nonempty
      · have := hbounce v v 0 (Nat.zero_le _) rfl hQv; have := hQv.card_pos; omega
      · have hEv3 : (Eout v).card = 3 := by
          have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2
          have h0 : (Q v).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQv)
          have hle : (Eout v).card ≤ 3 := (Finset.card_le_card hEv_sub).trans (by
            have : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 := by
              exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            omega)
          omega
        have hEq : Eout v = {s1, s2, u} := Finset.eq_of_subset_of_card_le hEv_sub (by
          have hle : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          omega)
        have := hbounce v s1 1 (by omega) ⟨t s1, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s1 hs1_E1); omega
    by_cases huA : u ∈ Aset <;> by_cases hvA : v ∈ Aset
    · have := hPu_A huA; have := hPv_A hvA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · have := hPu_A huA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · have := hPv_A hvA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
  · -- `s1 ∉ Aset`, `s2 ∈ Aset` (identical, swapping `s1 ↔ s2`):
    simp only [hs1A, hs2A, ↓reduceIte] at hPs1 hPs2 hA_uv
    have hQs2_3 : 3 ≤ (Q s2).card := by
      have := hdeg_split s2; have h0 : (Eout s2).card = 0 := by rw [(Finset.mem_filter.mp hs2_E1).2]; rfl
      have := (Finset.mem_filter.mp hs2A).2; omega
    have hPu_A : u ∈ Aset → (P u).card ≤ 1 := fun huA => by
      by_cases hQu2 : 2 ≤ (Q u).card
      · have := hbounce u u 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      · have hEu2 : (Eout u).card = 2 := by
          have := hdeg_split u; have := (Finset.mem_filter.mp huA).2
          have hle := (Finset.card_le_card hEu_sub).trans (by rw [Finset.card_pair hs12]); omega
        have hEq : Eout u = {s1, s2} := Finset.eq_of_subset_of_card_le hEu_sub (by rw [Finset.card_pair hs12]; omega)
        have := hbounce u s2 1 (by omega) ⟨t s2, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s2 hs2_E1); omega
    have hPv_A : v ∈ Aset → (P v).card ≤ 2 := fun hvA => by
      by_cases hQv : (Q v).Nonempty
      · have := hbounce v v 0 (Nat.zero_le _) rfl hQv; have := hQv.card_pos; omega
      · have hEv3 : (Eout v).card = 3 := by
          have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2
          have h0 : (Q v).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQv)
          have hle : (Eout v).card ≤ 3 := (Finset.card_le_card hEv_sub).trans
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
          omega
        have hEq : Eout v = {s1, s2, u} := Finset.eq_of_subset_of_card_le hEv_sub (by
          have hle : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          omega)
        have := hbounce v s2 1 (by omega) ⟨t s2, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s2 hs2_E1); omega
    by_cases huA : u ∈ Aset <;> by_cases hvA : v ∈ Aset
    · have := hPu_A huA; have := hPv_A hvA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · have := hPu_A huA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · have := hPv_A hvA; simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
    · simp only [huA, hvA, ↓reduceIte] at hA_uv; omega
  -- Subcase `a' = 0` (`s1 ∉ Aset, s2 ∉ Aset`):
  · simp only [hs1A, hs2A, ↓reduceIte] at hPs1 hPs2 hA_uv
    -- Helper: if some `x ∈ {u, v}` reaches BOTH `s1, s2` in 1 step and `2 ≤ |P x|`,
    -- then `P s1, P s2, P x ⊆ I_2(q1) ∪ I_2(q2) ∪ (I_3(q1) ∩ I_3(q2))` of size `≤ 3`, forcing `Bset.card ≤ 3`!
    have hcollapse3 : ∀ x : Fin 4, x ≠ s1 → x ≠ s2 →
        H.adj (t x) (t s1) = true → H.adj (t x) (t s2) = true →
        2 ≤ (P x).card → Bset.card ≤ 3 := fun x hxs1 hxs2 h1 h2 hpx => by
      obtain ⟨q1, hq1⟩ := hsink_Qne s1 hs1_E1
      obtain ⟨q2, hq2⟩ := hsink_Qne s2 hs2_E1
      have hPs1_sub : P s1 ⊆ cyclicInterval 6 2 q1 := fun z hz => hbounce_set s1 s1 0 (Nat.zero_le _) rfl z hz q1 hq1
      have hPs2_sub : P s2 ⊆ cyclicInterval 6 2 q2 := fun z hz => hbounce_set s2 s2 0 (Nat.zero_le _) rfl z hz q2 hq2
      have hPx_sub : P x ⊆ cyclicInterval 6 3 q1 ∩ cyclicInterval 6 3 q2 := fun z hz =>
        Finset.mem_inter.mpr ⟨hbounce_set x s1 1 (by omega) ⟨t s1, h1, rfl⟩ z hz q1 hq1,
          hbounce_set x s2 1 (by omega) ⟨t s2, h2, rfl⟩ z hz q2 hq2⟩
      have hI3_ge2 : 2 ≤ (cyclicInterval 6 3 q1 ∩ cyclicInterval 6 3 q2).card := hpx.trans (Finset.card_le_card hPx_sub)
      let U := cyclicInterval 6 2 q1 ∪ cyclicInterval 6 2 q2 ∪ (cyclicInterval 6 3 q1 ∩ cyclicInterval 6 3 q2)
      have hU_le3 : U.card ≤ 3 := m41_fin6_union_I2_I3_le3 q1 q2 hI3_ge2
      have hex_y : ∃ y : Fin 4, y ≠ s1 ∧ y ≠ s2 ∧ y ≠ x := by
        have hlt : ({s1, s2, x} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
          have hle : ({s1, s2, x} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          simp; omega
        obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨y, fun h => hy (by simp [h]), fun h => hy (by simp [h]), fun h => hy (by simp [h])⟩
      obtain ⟨y, hys1, hys2, hyx⟩ := hex_y
      have hsub3 : ∀ k : Fin 4, k ≠ y → P k ⊆ U := fun k hky => by
        have hmem : k ∈ ({s1, s2, x} : Finset (Fin 4)) := by
          by_contra hnot
          have h1 : ({s1, s2, x, y} : Finset (Fin 4)).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hs12, hxs1.symm, hys1.symm]),
              Finset.card_insert_of_notMem (by simp [hxs2.symm, hys2.symm]),
              Finset.card_pair hyx.symm]
          have hEq : ({s1, s2, x, y} : Finset (Fin 4)) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp [h1])
          have hk4 : k ∈ ({s1, s2, x, y} : Finset (Fin 4)) := hEq ▸ Finset.mem_univ k
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk4 hnot
          rcases hk4 with rfl | rfl | rfl | rfl <;> tauto
        rcases Finset.mem_insert.mp hmem with rfl | h2
        · exact hPs1_sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        · rcases Finset.mem_insert.mp h2 with rfl | h3
          · exact hPs2_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)
          · rw [Finset.mem_singleton.mp h3]; exact hPx_sub.trans Finset.subset_union_right
      exact (hB_le_union3 y U hsub3).trans hU_le3
    by_cases huA : u ∈ Aset <;> by_cases hvA : v ∈ Aset
    · -- `a = 2` (`u, v ∈ Aset`, `Bset.card ≥ 4`, `∑ |P| ≥ 8`)
      simp only [huA, hvA, ↓reduceIte] at hA_uv
      have hPu_2 : (P u).card ≤ 2 := by
        have hQu1 : (Q u).Nonempty := Finset.card_pos.mp (by
          have := hdeg_split u; have := (Finset.mem_filter.mp huA).2
          have hle := (Finset.card_le_card hEu_sub).trans (by rw [Finset.card_pair hs12]); omega)
        have := hbounce u u 0 (Nat.zero_le _) rfl hQu1; have := hQu1.card_pos; omega
      by_cases hQv : (Q v).Nonempty
      · have hPv_2 : (P v).card ≤ 2 := by have := hbounce v v 0 (Nat.zero_le _) rfl hQv; have := hQv.card_pos; omega
        have hpu : (P u).card = 2 := by omega
        have hQu_1 : (Q u).card = 1 := by
          have hQu1 : (Q u).Nonempty := Finset.card_pos.mp (by
            have := hdeg_split u; have := (Finset.mem_filter.mp huA).2
            have hle := (Finset.card_le_card hEu_sub).trans (by rw [Finset.card_pair hs12]); omega)
          have := hbounce u u 0 (Nat.zero_le _) rfl hQu1; have := hQu1.card_pos; omega
        have hEu_eq : Eout u = {s1, s2} := Finset.eq_of_subset_of_card_le hEu_sub (by
          have := hdeg_split u; have := (Finset.mem_filter.mp huA).2; rw [Finset.card_pair hs12]; omega)
        have hB3 := hcollapse3 u (fun h => hu_notE1 (h ▸ hs1_E1)) (fun h => hu_notE1 (h ▸ hs2_E1))
          (by have hmem := m41_mem_of_eq hEu_eq (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2)
          (by have hmem := m41_mem_of_eq hEu_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); exact (Finset.mem_filter.mp hmem).2)
          (by omega)
        omega
      · have hEv3 : Eout v = {s1, s2, u} := Finset.eq_of_subset_of_card_le hEv_sub (by
          have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2
          have h0 : (Q v).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQv)
          have hle : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
          omega)
        have hv1 : H.adj (t v) (t s1) = true := (by have hmem := m41_mem_of_eq hEv3 (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2)
        have hv2 : H.adj (t v) (t s2) = true := (by have hmem := m41_mem_of_eq hEv3 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)); exact (Finset.mem_filter.mp hmem).2)
        have hB3 := hcollapse3 v (fun h => hv_notE1 (h ▸ hs1_E1)) (fun h => hv_notE1 (h ▸ hs2_E1))
          hv1 hv2 (by omega)
        omega
    · -- `a = 1`, `u ∈ Aset`, `v ∉ Aset` (`Bset.card ≥ 5`, `∑ |P| ≥ 10`)
      simp only [huA, hvA, ↓reduceIte] at hA_uv
      have hQu1 : (Q u).Nonempty := Finset.card_pos.mp (by
        have := hdeg_split u; have := (Finset.mem_filter.mp huA).2
        have hle := (Finset.card_le_card hEu_sub).trans (by rw [Finset.card_pair hs12]); omega)
      have hPu_2 : (P u).card ≤ 2 := by have := hbounce u u 0 (Nat.zero_le _) rfl hQu1; have := hQu1.card_pos; omega
      have hpu : (P u).card = 2 := by omega
      have hQu_1 : (Q u).card = 1 := by have := hbounce u u 0 (Nat.zero_le _) rfl hQu1; have := hQu1.card_pos; omega
      have hEu_eq : Eout u = {s1, s2} := Finset.eq_of_subset_of_card_le hEu_sub (by
        have := hdeg_split u; have := (Finset.mem_filter.mp huA).2; rw [Finset.card_pair hs12]; omega)
      have hB3 := hcollapse3 u (fun h => hu_notE1 (h ▸ hs1_E1)) (fun h => hu_notE1 (h ▸ hs2_E1))
        (by have hmem := m41_mem_of_eq hEu_eq (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2)
        (by have hmem := m41_mem_of_eq hEu_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)); exact (Finset.mem_filter.mp hmem).2)
        (by omega)
      omega
    · -- `a = 1`, `u ∉ Aset`, `v ∈ Aset` (`Bset.card ≥ 5`, `∑ |P| ≥ 10`)
      simp only [huA, hvA, ↓reduceIte] at hA_uv
      have hPv_3 : (P v).card ≤ 3 := by
        by_cases hQv : (Q v).Nonempty
        · have := hbounce v v 0 (Nat.zero_le _) rfl hQv; have := hQv.card_pos; omega
        · have hEv3 : Eout v = {s1, s2, u} := Finset.eq_of_subset_of_card_le hEv_sub (by
            have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2
            have h0 : (Q v).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQv)
            have hle : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
            omega)
          have := hbounce v s1 1 (by omega) ⟨t s1, (by have hmem := m41_mem_of_eq hEv3 (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2), rfl⟩ (hsink_Qne s1 hs1_E1)
          have := (hsink_Qne s1 hs1_E1).card_pos; omega
      have hpv : (P v).card = 3 := by omega
      have hQv0 : (Q v).card = 0 := by
        by_contra hne0; have := hbounce v v 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hEv3 : Eout v = {s1, s2, u} := Finset.eq_of_subset_of_card_le hEv_sub (by
        have := hdeg_split v; have := (Finset.mem_filter.mp hvA).2
        have hle : ({s1, s2, u} : Finset (Fin 4)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        omega)
      have hB3 := hcollapse3 v (fun h => hv_notE1 (h ▸ hs1_E1)) (fun h => hv_notE1 (h ▸ hs2_E1))
        (by have hmem := m41_mem_of_eq hEv3 (Finset.mem_insert_self _ _); exact (Finset.mem_filter.mp hmem).2)
        (by have hmem := m41_mem_of_eq hEv3 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)); exact (Finset.mem_filter.mp hmem).2)
        (by omega)
      omega
    · -- `a = 0`, `Bset.card = 6` (`∑ |P| ≥ 12`): cannot happen because `2 + 2 + 3 + 4 = 11 < 12`!
      simp only [huA, hvA, ↓reduceIte] at hA_uv
      omega

private lemma m41_L6_E1_eq1_0A_and_Q0 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_1 : (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card = 1) :
    (0 : Fin 4) ∉ (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card) ∧
    (Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true).card = 1 := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_1 : E1.card = 1 := hE1_1
  -- Case 4: `E1.card = 1` (unique sink `0 ∈ E1`)!
  have hE1_eq1 : E1 = {0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_E1) (by simp [hE1_1])).symm
  -- Every `k : Fin 4` reaches `t 0` in `≤ k.val` steps!
  have hreach0 : ∀ k : Fin 4, ∃ p : ℕ, p ≤ k.val ∧ H.hasWalk p (t k) (t 0) := fun k => by
    have h10 : H.adj (t 1) (t 0) = true := by
      have hne : (Eout 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (1 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
      exact hm0 ▸ (Finset.mem_filter.mp hm).2
    have h20_ex : ∃ p : ℕ, p ≤ 2 ∧ H.hasWalk p (t 2) (t 0) := by
      have hne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, le_rfl, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · omega
      · omega
    rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨1, le_rfl, ⟨t 0, h10, rfl⟩⟩
    · exact h20_ex
    · have hne : (Eout 3).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (3 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, by omega, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · obtain ⟨p2, hp2, hw2⟩ := h20_ex
        exact ⟨p2 + 1, by omega, ⟨t 2, (Finset.mem_filter.mp hm).2, hw2⟩⟩
      · omega
  -- Hence NO `q ∈ Q 0` can belong to ANY `P k`, so `Bset` is disjoint from `Q 0` (`Bset.card ≤ 6 - |Q 0|`)!
  have hQ0_disj_P : ∀ (k : Fin 4) (q : Fin 6), q ∈ Q 0 → q ∉ P k := fun k q hq hp => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have hm := hbounce_set k 0 p (by omega) hw q hp q hq
    have hbd := (Finset.mem_filter.mp hm).2.1
    have : (q.val + 6 - q.val) % 6 = 0 := by
      have : q.val + 6 - q.val = 6 := by omega
      rw [this, Nat.mod_self]
    omega
  have hB_le_6subQ0 : Bset.card + (Q 0).card ≤ 6 := by
    have hdisj : Disjoint Bset (Q 0) := Finset.disjoint_left.mpr fun q hB hQ => by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun k : Fin 4 => q ∈ P k).card by have := hB_hit2 q hB; omega)
      exact hQ0_disj_P k q hQ (Finset.mem_filter.mp hk).2
    have := Finset.card_le_univ (Bset ∪ Q 0)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
  have hP_le_gen : ∀ k : Fin 4, (P k).card ≤ k.val + 3 - (Q 0).card := fun k => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have := hbounce k 0 p (by omega) hw ⟨0, h0_in_Q0⟩; omega
  have h10 : H.adj (t 1) (t 0) = true := by
    obtain ⟨p, hp, hw⟩ := hreach0 1
    rcases p with _ | p
    · exfalso; exact absurd (ht_inj hw) (by decide)
    · rcases p with _ | p
      · obtain ⟨y, h1, h2⟩ := hw; change y = t 0 at h2; exact h2 ▸ h1
      · omega
  have hsum4 : ∑ k : Fin 4, (P k).card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
    rw [Fin.sum_univ_four]
  have hA4 : Aset.card = (if (0 : Fin 4) ∈ Aset then 1 else 0) + (if (1 : Fin 4) ∈ Aset then 1 else 0) +
      (if (2 : Fin 4) ∈ Aset then 1 else 0) + (if (3 : Fin 4) ∈ Aset then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Subcase 4a: `0 ∈ Aset` (`|Q 0| ≥ 3`, `Bset.card ≤ 3`, `Aset.card ≤ 3`, so `a = 3, b = 3, ∑ |P| ≥ 6`)
  by_cases h0A : (0 : Fin 4) ∈ Aset
  · have hQ0_3 : 3 ≤ (Q 0).card := by
      have := hdeg_split 0; have := hEout_le 0; have := (Finset.mem_filter.mp h0A).2; omega
    have hP0_0 : (P 0).card = 0 := by have := hP_le_gen 0; omega
    have hP1_1 : (P 1).card ≤ 1 := by have := hP_le_gen 1; omega
    have hP2_2 : (P 2).card ≤ 2 := by have := hP_le_gen 2; omega
    have hP3_3 : (P 3).card ≤ 3 := by have := hP_le_gen 3; omega
    by_cases h3A : (3 : Fin 4) ∈ Aset
    · have hP3_2 : (P 3).card ≤ 2 := by
        by_cases hQ3 : (Q 3).Nonempty
        · have := hbounce 3 3 0 (Nat.zero_le _) rfl hQ3; have := hQ3.card_pos; omega
        · have hE3 : (Eout 3).card = 3 := by
            have := hdeg_split 3; have := hEout_le 3; have := (Finset.mem_filter.mp h3A).2
            have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3); omega
          have hsub : Eout 3 ⊆ {0, 1, 2} := fun m hm => by
            have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
          have hEq : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hE3]; decide)
          have := hbounce 3 0 1 (by omega) ⟨t 0, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1, 2}); exact (Finset.mem_filter.mp hmem).2), rfl⟩ ⟨0, h0_in_Q0⟩; omega
      omega
    · -- `3 ∉ Aset`, so `0, 1, 2 ∈ Aset` (`a = 3`), forcing `|P 2| ≤ 1`!
      have h2A : (2 : Fin 4) ∈ Aset := by
        simp only [h0A, h3A, ↓reduceIte] at hA4; by_contra h; simp only [h, ↓reduceIte] at hA4; split_ifs at hA4 <;> omega
      have hP2_1 : (P 2).card ≤ 1 := by
        by_cases hQ2 : 2 ≤ (Q 2).card
        · have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
        · have hE2 : (Eout 2).card = 2 := by have := hdeg_split 2; have := hEout_le 2; have := (Finset.mem_filter.mp h2A).2; omega
          have hsub : Eout 2 ⊆ {0, 1} := fun m hm => by
            have := ht_ord 2 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
          have hEq : Eout 2 = {0, 1} := Finset.eq_of_subset_of_card_le hsub (by rw [hE2]; decide)
          have := hbounce 2 0 1 (by omega) ⟨t 0, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1}); exact (Finset.mem_filter.mp hmem).2), rfl⟩ ⟨0, h0_in_Q0⟩; omega
      omega
  -- Subcase 4b: `0 ∉ Aset` and `2 ≤ (Q 0).card`!
  by_cases hQ0_ge2 : 2 ≤ (Q 0).card
  · have hP0_1 : (P 0).card ≤ 1 := by have := hP_le_gen 0; omega
    have hP1_2 : (P 1).card ≤ 2 := by have := hP_le_gen 1; omega
    have hP2_3 : (P 2).card ≤ 3 := by have := hP_le_gen 2; omega
    have hP3_4 : (P 3).card ≤ 4 := by have := hP_le_gen 3; omega
    have hP1_A : (1 : Fin 4) ∈ Aset → (P 1).card ≤ 1 := fun h1A => by
      have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
      have := hbounce 1 1 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hP2_A : (2 : Fin 4) ∈ Aset → (P 2).card ≤ 2 := fun h2A => by
      have hQ2_1 : 1 ≤ (Q 2).card := by have := hdeg_split 2; have := hEout_le 2; have := (Finset.mem_filter.mp h2A).2; omega
      have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hP3_A : (3 : Fin 4) ∈ Aset → (P 3).card ≤ 2 := fun h3A => by
      by_cases hQ3 : (Q 3).Nonempty
      · have := hbounce 3 3 0 (Nat.zero_le _) rfl hQ3; have := hQ3.card_pos; omega
      · have hE3 : (Eout 3).card = 3 := by
          have := hdeg_split 3; have := hEout_le 3; have := (Finset.mem_filter.mp h3A).2
          have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3); omega
        have hsub : Eout 3 ⊆ {0, 1, 2} := fun m hm => by
          have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all
        have hEq : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le hsub (by rw [hE3]; decide)
        have := hbounce 3 0 1 (by omega) ⟨t 0, (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 0 {1, 2}); exact (Finset.mem_filter.mp hmem).2), rfl⟩ ⟨0, h0_in_Q0⟩; omega
    -- Helper: if `|P 0| = 1`, `|P 1| ≤ 1`, `|P 2| = 2`, `2 ∈ Aset`, then `P 0 ∪ P 1 ∪ P 2` has size `≤ 2`, forcing `Bset.card ≤ 2`!
    have hcollapse2 : (P 0).card = 1 → (2 : Fin 4) ∈ Aset → (P 2).card = 2 → Bset.card ≤ 2 := fun hp0 h2A hp2 => by
      have hQ2_1 : (Q 2).card = 1 := by
        have h1 : 1 ≤ (Q 2).card := by have := hdeg_split 2; have := hEout_le 2; have := (Finset.mem_filter.mp h2A).2; omega
        have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hE2_eq : Eout 2 = {0, 1} := Finset.eq_of_subset_of_card_le (fun m hm => by
        have := ht_ord 2 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all) (by
        have := hdeg_split 2; have := (Finset.mem_filter.mp h2A).2; rw [show ({0, 1} : Finset (Fin 4)).card = 2 by decide]; omega)
      have h20 : H.adj (t 2) (t 0) = true := (by have hmem := m41_mem_of_eq hE2_eq (Finset.mem_insert_self 0 {1}); exact (Finset.mem_filter.mp hmem).2)
      -- `P 0, P 1, P 2 ⊆ ⋂_{q ∈ Q 0} I_3(q)` has size `≤ 3 + 1 - |Q 0| ≤ 2`!
      let U := Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q 0, x ∈ cyclicInterval 6 3 q
      have hU_le2 : U.card ≤ 2 := by
        have := (cyclic_interval_intersection_bound (L := 6) (ℓ := 3) (by omega) (by omega) (by omega) (Q 0) ⟨0, h0_in_Q0⟩).2
        dsimp only [U]; omega
      have hsub : ∀ k : Fin 4, k ≠ 3 → P k ⊆ U := fun k hk3 => by
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => by
            have := hbounce_set 0 0 0 (Nat.zero_le _) rfl x hx q hq; simp only [cyclicInterval, Finset.mem_filter, Finset.mem_univ, true_and] at this ⊢; omega⟩
        · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq =>
            hbounce_set 1 0 1 (by omega) ⟨t 0, h10, rfl⟩ x hx q hq⟩
        · exact fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq =>
            hbounce_set 2 0 1 (by omega) ⟨t 0, h20, rfl⟩ x hx q hq⟩
        · exact absurd rfl hk3
      exact (hB_le_union3 3 U hsub).trans hU_le2
    by_cases h1A : (1 : Fin 4) ∈ Aset <;> by_cases h2A : (2 : Fin 4) ∈ Aset <;> by_cases h3A : (3 : Fin 4) ∈ Aset
    · have := hP1_A h1A; have := hP2_A h2A; have := hP3_A h3A
      simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4
      have hp0 : (P 0).card = 1 := by omega
      have hp2 : (P 2).card = 2 := by omega
      have := hcollapse2 hp0 h2A hp2; omega
    · have := hP1_A h1A; have := hP2_A h2A
      simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4
      have hp0 : (P 0).card = 1 := by omega
      have hp2 : (P 2).card = 2 := by omega
      have := hcollapse2 hp0 h2A hp2; omega
    · have := hP1_A h1A; have := hP3_A h3A
      simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · have := hP1_A h1A; simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · have := hP2_A h2A; have := hP3_A h3A
      simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · have := hP2_A h2A; simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · have := hP3_A h3A; simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
  have hQ0_pos : 1 ≤ (Q 0).card := Finset.card_pos.mpr ⟨0, h0_in_Q0⟩
  exact ⟨h0A, by change (Q 0).card = 1; omega⟩

private lemma m41_L6_E1_eq1_a2 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_1 : (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card = 1)
    (h0A : (0 : Fin 4) ∉ (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card))
    (hQ0_1 : (Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true).card = 1) :
    (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card = 3 := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_1 : E1.card = 1 := hE1_1
  have h0A : (0 : Fin 4) ∉ Aset := h0A
  have hQ0_1' : (Q 0).card = 1 := hQ0_1
  -- Case 4: `E1.card = 1` (unique sink `0 ∈ E1`)!
  have hE1_eq1 : E1 = {0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_E1) (by simp [hE1_1])).symm
  -- Every `k : Fin 4` reaches `t 0` in `≤ k.val` steps!
  have hreach0 : ∀ k : Fin 4, ∃ p : ℕ, p ≤ k.val ∧ H.hasWalk p (t k) (t 0) := fun k => by
    have h10 : H.adj (t 1) (t 0) = true := by
      have hne : (Eout 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (1 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
      exact hm0 ▸ (Finset.mem_filter.mp hm).2
    have h20_ex : ∃ p : ℕ, p ≤ 2 ∧ H.hasWalk p (t 2) (t 0) := by
      have hne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, le_rfl, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · omega
      · omega
    rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨1, le_rfl, ⟨t 0, h10, rfl⟩⟩
    · exact h20_ex
    · have hne : (Eout 3).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (3 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, by omega, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · obtain ⟨p2, hp2, hw2⟩ := h20_ex
        exact ⟨p2 + 1, by omega, ⟨t 2, (Finset.mem_filter.mp hm).2, hw2⟩⟩
      · omega
  -- Hence NO `q ∈ Q 0` can belong to ANY `P k`, so `Bset` is disjoint from `Q 0` (`Bset.card ≤ 6 - |Q 0|`)!
  have hQ0_disj_P : ∀ (k : Fin 4) (q : Fin 6), q ∈ Q 0 → q ∉ P k := fun k q hq hp => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have hm := hbounce_set k 0 p (by omega) hw q hp q hq
    have hbd := (Finset.mem_filter.mp hm).2.1
    have : (q.val + 6 - q.val) % 6 = 0 := by
      have : q.val + 6 - q.val = 6 := by omega
      rw [this, Nat.mod_self]
    omega
  have hB_le_6subQ0 : Bset.card + (Q 0).card ≤ 6 := by
    have hdisj : Disjoint Bset (Q 0) := Finset.disjoint_left.mpr fun q hB hQ => by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun k : Fin 4 => q ∈ P k).card by have := hB_hit2 q hB; omega)
      exact hQ0_disj_P k q hQ (Finset.mem_filter.mp hk).2
    have := Finset.card_le_univ (Bset ∪ Q 0)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
  have hP_le_gen : ∀ k : Fin 4, (P k).card ≤ k.val + 3 - (Q 0).card := fun k => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have := hbounce k 0 p (by omega) hw ⟨0, h0_in_Q0⟩; omega
  have h10 : H.adj (t 1) (t 0) = true := by
    obtain ⟨p, hp, hw⟩ := hreach0 1
    rcases p with _ | p
    · exfalso; exact absurd (ht_inj hw) (by decide)
    · rcases p with _ | p
      · obtain ⟨y, h1, h2⟩ := hw; change y = t 0 at h2; exact h2 ▸ h1
      · omega
  have hsum4 : ∑ k : Fin 4, (P k).card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
    rw [Fin.sum_univ_four]
  have hA4 : Aset.card = (if (0 : Fin 4) ∈ Aset then 1 else 0) + (if (1 : Fin 4) ∈ Aset then 1 else 0) +
      (if (2 : Fin 4) ∈ Aset then 1 else 0) + (if (3 : Fin 4) ∈ Aset then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Subcase 4c: `0 ∉ Aset` and `(Q 0).card = 1`, so `Q 0 = {0}`!
  have hQ0_eq : Q 0 = {0} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_Q0) (by simp [hQ0_1'])).symm
  have hP0_sub : P 0 ⊆ {4, 5} := fun x hx =>
    m41_fin6_I2_0_sub x (hbounce_set 0 0 0 (Nat.zero_le _) rfl x hx 0 h0_in_Q0)
  have hP1_sub : P 1 ⊆ {3, 4, 5} := fun x hx =>
    m41_fin6_I3_0_sub x (hbounce_set 1 0 1 (by omega) ⟨t 0, h10, rfl⟩ x hx 0 h0_in_Q0)
  have hP2_sub : P 2 ⊆ {2, 3, 4, 5} := fun x hx => by
    obtain ⟨p, hp, hw⟩ := hreach0 2
    exact m41_fin6_I4_0_sub ⟨p, by omega⟩ x (hbounce_set 2 0 p (by omega) hw x hx 0 h0_in_Q0)
  -- Neither `0` nor `1` can lie in `Bset`, so `Bset ⊆ {2, 3, 4, 5}` (`Bset.card ≤ 4`)!
  have hB_sub4 : Bset ⊆ {2, 3, 4, 5} := fun j hj => by
    have hhit := hB_hit2 j hj
    have hne0 : j ≠ 0 := fun h => by
      subst h; obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 4 => (0 : Fin 6) ∈ P k).card)
      exact hQ0_disj_P k 0 h0_in_Q0 (Finset.mem_filter.mp hk).2
    have hne1 : j ≠ 1 := fun h => by
      subst h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (1 : Fin 6) ∈ P k) ⊆ {3} := fun k hk => by
        have h1k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exact absurd (hP0_sub h1k) (by decide)
        · exact absurd (hP1_sub h1k) (by decide)
        · exact absurd (hP2_sub h1k) (by decide)
        · simp
      have := (Finset.card_le_card hsub).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
    fin_cases j <;> simp_all
  have hB_le4 : Bset.card ≤ 4 := (Finset.card_le_card hB_sub4).trans (by decide)
  -- Since `0 ∉ Aset`, `Aset.card ≤ 3`; `6 ≤ Aset.card + Bset.card` forces `Aset.card ∈ {2, 3}`!
  have hA_ge2 : 2 ≤ Aset.card := by omega
  have hP0_le2 : (P 0).card ≤ 2 := (Finset.card_le_card hP0_sub).trans (by decide)
  have hP1_le3 : (P 1).card ≤ 3 := (Finset.card_le_card hP1_sub).trans (by decide)
  have hP1_A : (1 : Fin 4) ∈ Aset → (P 1).card ≤ 1 := fun h1A => by
    have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
    have := hbounce 1 1 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Key lemma: if `2 ∈ Bset`, then `2 ∈ P 2 ∩ P 3`, `t 2 ↛ t 0`, `t 3 ↛ t 0`, `t 2 → t 1`, `d_E^+(t 2) = 1`, `d_E^+(t 3) ≤ 2`!
  have h2_facts : (2 : Fin 6) ∈ Bset →
      (2 : Fin 6) ∈ P 2 ∧ (2 : Fin 6) ∈ P 3 ∧ H.adj (t 2) (t 0) = false ∧ H.adj (t 3) (t 0) = false ∧
      H.adj (t 2) (t 1) = true ∧ (Eout 2).card = 1 ∧ (Eout 3).card ≤ 2 := fun h2B => by
    have hhit := hB_hit2 2 h2B
    have hsub : (Finset.univ.filter fun k : Fin 4 => (2 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h2k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h2k) (by decide)
      · exact absurd (hP1_sub h2k) (by decide)
      · simp
      · simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h2P2 : (2 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h2P3 : (2 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    have h20f : H.adj (t 2) (t 0) = false := by
      by_contra h; have hm := hbounce_set 2 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P2 0 h0_in_Q0
      exact absurd hm (by decide)
    have h30f : H.adj (t 3) (t 0) = false := by
      by_contra h; have hm := hbounce_set 3 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P3 0 h0_in_Q0
      exact absurd hm (by decide)
    have hE2_sub : Eout 2 ⊆ {1} := fun m hm => by
      have hord := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h20f] at hm2; exact absurd hm2 (by decide)
      · simp
      · omega
      · omega
    have hE2_ne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
      have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
    have hE2_eq : Eout 2 = {1} := Finset.eq_of_subset_of_card_le hE2_sub (by have := hE2_ne.card_pos; simp; omega)
    have h21 : H.adj (t 2) (t 1) = true := (by have hmem := m41_mem_of_eq hE2_eq (Finset.mem_singleton_self 1); exact (Finset.mem_filter.mp hmem).2)
    have hE3_sub : Eout 3 ⊆ {1, 2} := fun m hm => by
      have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h30f] at hm2; exact absurd hm2 (by decide)
      · simp
      · simp
      · omega
    exact ⟨h2P2, h2P3, h20f, h30f, h21, by rw [hE2_eq]; rfl, (Finset.card_le_card hE3_sub).trans (by decide)⟩
  -- Split `Aset.card = 2` vs `Aset.card = 3`!
  by_cases hA_eq2 : Aset.card = 2
  · -- `a = 2` forces `Bset.card = 4`, so `Bset = {2, 3, 4, 5}`, in particular `2 ∈ Bset`!
    have hB_eq4 : Bset = {2, 3, 4, 5} := Finset.eq_of_subset_of_card_le hB_sub4 (by rw [show ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 by decide]; omega)
    obtain ⟨h2P2, h2P3, _, _, h21, hE2_1, hE3_le2⟩ := h2_facts (hB_eq4 ▸ Finset.mem_insert_self 2 _)
    have hP2_A : (2 : Fin 4) ∈ Aset → P 2 = {2} ∧ Q 2 = {3, 4} := fun h2A => by
      have hQ2_2 : 2 ≤ (Q 2).card := by have := hdeg_split 2; have := (Finset.mem_filter.mp h2A).2; omega
      have hP2_1 : (P 2).card ≤ 1 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hP2_eq : P 2 = {2} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h2P2) (by simp; omega)).symm
      have hQ2_eq : Q 2 = {3, 4} := m41_fin6_Q_of_I2_card2 hQ2_2 fun q hq => hbounce_set 2 2 0 (Nat.zero_le _) rfl 2 h2P2 q hq
      exact ⟨hP2_eq, hQ2_eq⟩
    have hP3_A : (3 : Fin 4) ∈ Aset → (P 3).card ≤ 2 := fun h3A => by
      have hQ3_1 : 1 ≤ (Q 3).card := by have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; omega
      have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    by_cases h1A : (1 : Fin 4) ∈ Aset <;> by_cases h2A : (2 : Fin 4) ∈ Aset <;> by_cases h3A : (3 : Fin 4) ∈ Aset
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · -- `1, 2 ∈ Aset, 3 ∉ Aset`:
      obtain ⟨hP2_eq, hQ2_eq⟩ := hP2_A h2A
      have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
      have hP1_1 : (P 1).card ≤ 1 := hP1_A h1A
      -- Wait: `3 ∈ Bset`, `3 ∉ P 0`, `3 ∉ P 2` (`P 2 = {2}`), so `3 ∈ P 1 ∩ P 3`!
      have h3_P1 : (3 : Fin 6) ∈ P 1 := by
        have hhit := hB_hit2 3 (hB_eq4 ▸ by decide)
        by_contra hnot1
        have hsub : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {3} := fun k hk => by
          have h3k := (Finset.mem_filter.mp hk).2
          rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
          · exact absurd (hP0_sub h3k) (by decide)
          · exact absurd h3k hnot1
          · rw [hP2_eq, Finset.mem_singleton] at h3k; exact absurd h3k (by decide)
          · simp
        have := (Finset.card_le_card hsub).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
      have hQ1_eq : Q 1 = {4, 5} := m41_fin6_Q_of_I2_card2 hQ1_2 fun q hq => hbounce_set 1 1 0 (Nat.zero_le _) rfl 3 h3_P1 q hq
      have hP1_eq : P 1 = {3} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3_P1) (by simp; omega)).symm
      -- `4 ∈ Bset`, `4 ∉ P 1`, `4 ∉ P 2`, so `4 ∈ P 0 ∩ P 3`!
      have h4_P3 : (4 : Fin 6) ∈ P 3 := by
        have hhit := hB_hit2 4 (hB_eq4 ▸ by decide)
        by_contra hnot3
        have hsub : (Finset.univ.filter fun k : Fin 4 => (4 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
          have h4k := (Finset.mem_filter.mp hk).2
          rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
          · simp
          · rw [hP1_eq, Finset.mem_singleton] at h4k; exact absurd h4k (by decide)
          · rw [hP2_eq, Finset.mem_singleton] at h4k; exact absurd h4k (by decide)
          · exact absurd h4k hnot3
        have := (Finset.card_le_card hsub).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
      -- Since `3 ∉ E1`, `t 3` hits `t 1` or `t 2`, and `4 ∈ Q 1 ∩ Q 2`, creating 3-cycle `c 4 → t 3 → t i → c 4`!
      have hE3_ne : (Eout 3).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (3 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hE3_ne
      have hm_ord := ht_ord 3 m (Finset.mem_filter.mp hm).2
      have h30f : H.adj (t 3) (t 0) = false := (h2_facts (hB_eq4 ▸ Finset.mem_insert_self 2 _)).2.2.2.1
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h30f] at hm2; exact absurd hm2 (by decide)
      · exact False.elim (hLfree ⟨3, by omega, by omega, c 4, ⟨t 3, (Finset.mem_filter.mp h4_P3).2,
          ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨c 4, (by have hmem := m41_mem_of_eq hQ1_eq (Finset.mem_insert_self 4 {5}); exact (Finset.mem_filter.mp hmem).2), rfl⟩⟩⟩⟩)
      · exact False.elim (hLfree ⟨3, by omega, by omega, c 4, ⟨t 3, (Finset.mem_filter.mp h4_P3).2,
          ⟨t 2, (Finset.mem_filter.mp hm).2, ⟨c 4, (by have hmem := m41_mem_of_eq hQ2_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 4)); exact (Finset.mem_filter.mp hmem).2), rfl⟩⟩⟩⟩)
      · omega
    · -- `1, 3 ∈ Aset, 2 ∉ Aset`: `t 2 → t 1` and `|Q 1| ≥ 2` gives `|P 2| ≤ 2`, so `∑ |P| ≤ 2 + 1 + 2 + 2 = 7 < 8`!
      have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
      have hP1_1 := hP1_A h1A
      have hP2_2 : (P 2).card ≤ 2 := by have := hbounce 2 1 1 (by omega) ⟨t 1, h21, rfl⟩ (Finset.card_pos.mp (by omega)); omega
      have hP3_2 := hP3_A h3A
      omega
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · -- `2, 3 ∈ Aset, 1 ∉ Aset`: `P 2 = {2}, Q 2 = {3, 4}`, `∑ |P| ≤ 2 + 3 + 1 + 2 = 8` forces `|P 3| = 2`,
      -- `|Q 3| = 1`, `d_E^+(t 3) = 2` ⇒ `t 3 → t 2` ⇒ `P 3 ⊆ I_3(3) ∩ I_3(4) = {1, 2}`!
      -- Yet `1 ∉ Bset` and `∑_{k} |P_k ∩ Bset| ≥ 8` forces `P 3 ⊆ Bset = {2, 3, 4, 5}`, contradiction!
      obtain ⟨hP2_eq, hQ2_eq⟩ := hP2_A h2A
      have hP3_2 := hP3_A h3A
      have hsumB : 2 * Bset.card ≤ (P 0 ∩ Bset).card + (P 1 ∩ Bset).card + (P 2 ∩ Bset).card + (P 3 ∩ Bset).card := by
        have h1 : 2 * Bset.card ≤ ∑ j ∈ Bset, (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
          calc 2 * Bset.card = ∑ _j ∈ Bset, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun j hj => hB_hit2 j hj
        have h2 : ∑ j ∈ Bset, (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card =
            ∑ k : Fin 4, (P k ∩ Bset).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by
            rw [← Finset.card_filter]; congr 1; ext j; simp [Finset.mem_inter, and_comm]
        rw [h2, Fin.sum_univ_four] at h1; exact h1
      have hP0B : (P 0 ∩ Bset).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hP0_le2
      have hP1B : (P 1 ∩ Bset).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans hP1_le3
      have hP2B : (P 2 ∩ Bset).card ≤ 1 := by rw [hP2_eq]; exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)
      have hP3B : (P 3 ∩ Bset).card = 2 := by
        have hle := (Finset.card_le_card (s := P 3 ∩ Bset) Finset.inter_subset_left).trans hP3_2
        have hB4 : Bset.card = 4 := by rw [hB_eq4]; decide
        omega
      have hP3_eq2 : (P 3).card = 2 := by
        have hge := Finset.card_le_card (Finset.inter_subset_left : P 3 ∩ Bset ⊆ P 3); omega
      have hQ3_1 : (Q 3).card = 1 := by
        have h1 : 1 ≤ (Q 3).card := by have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; omega
        have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hE3_eq : Eout 3 = {1, 2} := by
        have hE3_2 : 2 ≤ (Eout 3).card := by have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; omega
        have h30f : H.adj (t 3) (t 0) = false := (h2_facts (hB_eq4 ▸ Finset.mem_insert_self 2 _)).2.2.2.1
        have hsub : Eout 3 ⊆ {1, 2} := fun m hm => by
          have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
          rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
          · have hm2 := (Finset.mem_filter.mp hm).2; rw [h30f] at hm2; exact absurd hm2 (by decide)
          · simp
          · simp
          · omega
        exact Finset.eq_of_subset_of_card_le hsub (by rw [show ({1, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
      have h32 : H.adj (t 3) (t 2) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)
      have hP3_sub12 : P 3 ⊆ {1, 2} := fun x hx =>
        m41_fin6_I3_34_sub x
          (hbounce_set 3 2 1 (by omega) ⟨t 2, h32, rfl⟩ x hx 3 (hQ2_eq ▸ Finset.mem_insert_self 3 {4}))
          (hbounce_set 3 2 1 (by omega) ⟨t 2, h32, rfl⟩ x hx 4 (hQ2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 4)))
      have hP3B_sub2 : P 3 ∩ Bset ⊆ {2} := fun x hx => by
        have h1 := hP3_sub12 (Finset.mem_inter.mp hx).1
        have h2 := hB_sub4 (Finset.mem_inter.mp hx).2
        fin_cases x <;> simp_all
      have := (Finset.card_le_card hP3B_sub2).trans (by simp : ({2} : Finset (Fin 6)).card ≤ 1); omega
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
    · simp only [h0A, h1A, h2A, h3A, ↓reduceIte] at hA4; omega
  change Aset.card = 3; omega

private lemma m41_L6_E1_eq1_a3_not5P1 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_1 : (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card = 1)
    (h0A : (0 : Fin 4) ∉ (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card))
    (hQ0_1 : (Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true).card = 1)
    (hA_eq3 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card = 3)
    (h2B : (2 : Fin 6) ∉ Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card)
    (h5_P1 : (5 : Fin 6) ∉ Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t 1) = true) :
    False := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_1 : E1.card = 1 := hE1_1
  have h0A : (0 : Fin 4) ∉ Aset := h0A
  have hQ0_1' : (Q 0).card = 1 := hQ0_1
  have hA_eq3 : Aset.card = 3 := hA_eq3
  -- Case 4: `E1.card = 1` (unique sink `0 ∈ E1`)!
  have hE1_eq1 : E1 = {0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_E1) (by simp [hE1_1])).symm
  -- Every `k : Fin 4` reaches `t 0` in `≤ k.val` steps!
  have hreach0 : ∀ k : Fin 4, ∃ p : ℕ, p ≤ k.val ∧ H.hasWalk p (t k) (t 0) := fun k => by
    have h10 : H.adj (t 1) (t 0) = true := by
      have hne : (Eout 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (1 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
      exact hm0 ▸ (Finset.mem_filter.mp hm).2
    have h20_ex : ∃ p : ℕ, p ≤ 2 ∧ H.hasWalk p (t 2) (t 0) := by
      have hne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, le_rfl, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · omega
      · omega
    rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨1, le_rfl, ⟨t 0, h10, rfl⟩⟩
    · exact h20_ex
    · have hne : (Eout 3).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (3 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, by omega, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · obtain ⟨p2, hp2, hw2⟩ := h20_ex
        exact ⟨p2 + 1, by omega, ⟨t 2, (Finset.mem_filter.mp hm).2, hw2⟩⟩
      · omega
  -- Hence NO `q ∈ Q 0` can belong to ANY `P k`, so `Bset` is disjoint from `Q 0` (`Bset.card ≤ 6 - |Q 0|`)!
  have hQ0_disj_P : ∀ (k : Fin 4) (q : Fin 6), q ∈ Q 0 → q ∉ P k := fun k q hq hp => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have hm := hbounce_set k 0 p (by omega) hw q hp q hq
    have hbd := (Finset.mem_filter.mp hm).2.1
    have : (q.val + 6 - q.val) % 6 = 0 := by
      have : q.val + 6 - q.val = 6 := by omega
      rw [this, Nat.mod_self]
    omega
  have hB_le_6subQ0 : Bset.card + (Q 0).card ≤ 6 := by
    have hdisj : Disjoint Bset (Q 0) := Finset.disjoint_left.mpr fun q hB hQ => by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun k : Fin 4 => q ∈ P k).card by have := hB_hit2 q hB; omega)
      exact hQ0_disj_P k q hQ (Finset.mem_filter.mp hk).2
    have := Finset.card_le_univ (Bset ∪ Q 0)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
  have hP_le_gen : ∀ k : Fin 4, (P k).card ≤ k.val + 3 - (Q 0).card := fun k => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have := hbounce k 0 p (by omega) hw ⟨0, h0_in_Q0⟩; omega
  have h10 : H.adj (t 1) (t 0) = true := by
    obtain ⟨p, hp, hw⟩ := hreach0 1
    rcases p with _ | p
    · exfalso; exact absurd (ht_inj hw) (by decide)
    · rcases p with _ | p
      · obtain ⟨y, h1, h2⟩ := hw; change y = t 0 at h2; exact h2 ▸ h1
      · omega
  have hsum4 : ∑ k : Fin 4, (P k).card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
    rw [Fin.sum_univ_four]
  have hA4 : Aset.card = (if (0 : Fin 4) ∈ Aset then 1 else 0) + (if (1 : Fin 4) ∈ Aset then 1 else 0) +
      (if (2 : Fin 4) ∈ Aset then 1 else 0) + (if (3 : Fin 4) ∈ Aset then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Subcase 4c: `0 ∉ Aset` and `(Q 0).card = 1`, so `Q 0 = {0}`!
  have hQ0_eq : Q 0 = {0} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_Q0) (by simp [hQ0_1'])).symm
  have hP0_sub : P 0 ⊆ {4, 5} := fun x hx =>
    m41_fin6_I2_0_sub x (hbounce_set 0 0 0 (Nat.zero_le _) rfl x hx 0 h0_in_Q0)
  have hP1_sub : P 1 ⊆ {3, 4, 5} := fun x hx =>
    m41_fin6_I3_0_sub x (hbounce_set 1 0 1 (by omega) ⟨t 0, h10, rfl⟩ x hx 0 h0_in_Q0)
  have hP2_sub : P 2 ⊆ {2, 3, 4, 5} := fun x hx => by
    obtain ⟨p, hp, hw⟩ := hreach0 2
    exact m41_fin6_I4_0_sub ⟨p, by omega⟩ x (hbounce_set 2 0 p (by omega) hw x hx 0 h0_in_Q0)
  -- Neither `0` nor `1` can lie in `Bset`, so `Bset ⊆ {2, 3, 4, 5}` (`Bset.card ≤ 4`)!
  have hB_sub4 : Bset ⊆ {2, 3, 4, 5} := fun j hj => by
    have hhit := hB_hit2 j hj
    have hne0 : j ≠ 0 := fun h => by
      subst h; obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 4 => (0 : Fin 6) ∈ P k).card)
      exact hQ0_disj_P k 0 h0_in_Q0 (Finset.mem_filter.mp hk).2
    have hne1 : j ≠ 1 := fun h => by
      subst h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (1 : Fin 6) ∈ P k) ⊆ {3} := fun k hk => by
        have h1k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exact absurd (hP0_sub h1k) (by decide)
        · exact absurd (hP1_sub h1k) (by decide)
        · exact absurd (hP2_sub h1k) (by decide)
        · simp
      have := (Finset.card_le_card hsub).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
    fin_cases j <;> simp_all
  have hB_le4 : Bset.card ≤ 4 := (Finset.card_le_card hB_sub4).trans (by decide)
  -- Since `0 ∉ Aset`, `Aset.card ≤ 3`; `6 ≤ Aset.card + Bset.card` forces `Aset.card ∈ {2, 3}`!
  have hA_ge2 : 2 ≤ Aset.card := by omega
  have hP0_le2 : (P 0).card ≤ 2 := (Finset.card_le_card hP0_sub).trans (by decide)
  have hP1_le3 : (P 1).card ≤ 3 := (Finset.card_le_card hP1_sub).trans (by decide)
  have hP1_A : (1 : Fin 4) ∈ Aset → (P 1).card ≤ 1 := fun h1A => by
    have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
    have := hbounce 1 1 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Key lemma: if `2 ∈ Bset`, then `2 ∈ P 2 ∩ P 3`, `t 2 ↛ t 0`, `t 3 ↛ t 0`, `t 2 → t 1`, `d_E^+(t 2) = 1`, `d_E^+(t 3) ≤ 2`!
  have h2_facts : (2 : Fin 6) ∈ Bset →
      (2 : Fin 6) ∈ P 2 ∧ (2 : Fin 6) ∈ P 3 ∧ H.adj (t 2) (t 0) = false ∧ H.adj (t 3) (t 0) = false ∧
      H.adj (t 2) (t 1) = true ∧ (Eout 2).card = 1 ∧ (Eout 3).card ≤ 2 := fun h2B => by
    have hhit := hB_hit2 2 h2B
    have hsub : (Finset.univ.filter fun k : Fin 4 => (2 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h2k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h2k) (by decide)
      · exact absurd (hP1_sub h2k) (by decide)
      · simp
      · simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h2P2 : (2 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h2P3 : (2 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    have h20f : H.adj (t 2) (t 0) = false := by
      by_contra h; have hm := hbounce_set 2 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P2 0 h0_in_Q0
      exact absurd hm (by decide)
    have h30f : H.adj (t 3) (t 0) = false := by
      by_contra h; have hm := hbounce_set 3 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P3 0 h0_in_Q0
      exact absurd hm (by decide)
    have hE2_sub : Eout 2 ⊆ {1} := fun m hm => by
      have hord := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h20f] at hm2; exact absurd hm2 (by decide)
      · simp
      · omega
      · omega
    have hE2_ne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
      have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
    have hE2_eq : Eout 2 = {1} := Finset.eq_of_subset_of_card_le hE2_sub (by have := hE2_ne.card_pos; simp; omega)
    have h21 : H.adj (t 2) (t 1) = true := (by have hmem := m41_mem_of_eq hE2_eq (Finset.mem_singleton_self 1); exact (Finset.mem_filter.mp hmem).2)
    have hE3_sub : Eout 3 ⊆ {1, 2} := fun m hm => by
      have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h30f] at hm2; exact absurd hm2 (by decide)
      · simp
      · simp
      · omega
    exact ⟨h2P2, h2P3, h20f, h30f, h21, by rw [hE2_eq]; rfl, (Finset.card_le_card hE3_sub).trans (by decide)⟩
  -- Subcase `Aset.card = 3` (`1, 2, 3 ∈ Aset`, `Bset.card ≥ 3`)!
  have h1A : (1 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4 <;> omega
  have h2A : (2 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4 <;> omega
  have h3A : (3 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4; omega
  have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
  have hP1_1 : (P 1).card ≤ 1 := hP1_A h1A
  have hQ2_1 : 1 ≤ (Q 2).card := by have := hdeg_split 2; have := hEout_le 2; have := (Finset.mem_filter.mp h2A).2; omega
  have hP2_2 : (P 2).card ≤ 2 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Sub-subcase `2 ∈ Bset`:
  have hB_eq345 : Bset = {3, 4, 5} := by
    have hsub : Bset ⊆ {3, 4, 5} := fun x hx => by
      rcases Finset.mem_insert.mp (hB_sub4 hx) with rfl | h
      · exact absurd hx h2B
      · exact h
    exact Finset.eq_of_subset_of_card_le hsub (by rw [show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide]; omega)
  -- Universal fact: NEITHER `P 2` NOR `P 3` can contain BOTH `3` and `5`!
  have hno35_P2 : ¬((3 : Fin 6) ∈ P 2 ∧ (5 : Fin 6) ∈ P 2) := fun ⟨h3, h5⟩ => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q 2).card)
    exact m41_fin6_no_3_and_5_I2 q ⟨hbounce_set 2 2 0 (Nat.zero_le _) rfl 3 h3 q hq, hbounce_set 2 2 0 (Nat.zero_le _) rfl 5 h5 q hq⟩
  have hno35_P3 : ¬((3 : Fin 6) ∈ P 3 ∧ (5 : Fin 6) ∈ P 3) := fun ⟨h3, h5⟩ => by
    by_cases hQ3 : (Q 3).Nonempty
    · obtain ⟨q, hq⟩ := hQ3
      exact m41_fin6_no_3_and_5_I2 q ⟨hbounce_set 3 3 0 (Nat.zero_le _) rfl 3 h3 q hq, hbounce_set 3 3 0 (Nat.zero_le _) rfl 5 h5 q hq⟩
    · have hE3 : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le (fun m hm => by
        have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all) (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
        have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3)
        rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]; omega)
      have h31 : H.adj (t 3) (t 1) = true := (by have hmem := m41_mem_of_eq hE3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {2})); exact (Finset.mem_filter.mp hmem).2)
      obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Q 1, q ≠ (0 : Fin 6) := by
        by_contra hall; push Not at hall
        have : Q 1 ⊆ {0} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
        have := (Finset.card_le_card this).trans (by simp : ({0} : Finset (Fin 6)).card ≤ 1); omega
      exact m41_fin6_no_3_and_5_I3 q hq0
        ⟨hbounce_set 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ 3 h3 q hq,
         hbounce_set 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ 5 h5 q hq⟩
  have hP3_le2 : (P 3).card ≤ 2 := by
    by_cases hQ3 : (Q 3).Nonempty
    · have := hbounce 3 3 0 (Nat.zero_le _) rfl hQ3; have := hQ3.card_pos; omega
    · have hE3 : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le (fun m hm => by
        have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all) (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
        have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3)
        rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]; omega)
      have h31 : H.adj (t 3) (t 1) = true := (by have hmem := m41_mem_of_eq hE3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {2})); exact (Finset.mem_filter.mp hmem).2)
      have := hbounce 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ (Finset.card_pos.mp (by omega)); omega
  -- Helper: if `3 ∉ P 1` and `5 ∉ P 1`, then `3 ∈ P 2 ∩ P 3` forces `5 ∉ P 2` and `5 ∉ P 3`, so `5` gets `≤ 1` hit!
  have hkill_not35 : (3 : Fin 6) ∉ P 1 → (5 : Fin 6) ∉ P 1 → False := fun h3n1 h5n1 => by
    have h3_hit := hB_hit2 3 (hB_eq345 ▸ by decide)
    have hsub3 : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h3k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h3k) (by decide)
      · exact absurd h3k h3n1
      · simp
      · simp
    have hEq3 := Finset.eq_of_subset_of_card_le hsub3 (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h3P2 : (3 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h3P3 : (3 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    have h5n2 : (5 : Fin 6) ∉ P 2 := fun h5 => hno35_P2 ⟨h3P2, h5⟩
    have h5n3 : (5 : Fin 6) ∉ P 3 := fun h5 => hno35_P3 ⟨h3P3, h5⟩
    have h5_hit := hB_hit2 5 (hB_eq345 ▸ by decide)
    have hsub5 : (Finset.univ.filter fun k : Fin 4 => (5 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
      have h5k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · simp
      · exact absurd h5k h5n1
      · exact absurd h5k h5n2
      · exact absurd h5k h5n3
    have := (Finset.card_le_card hsub5).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
  -- Case split on `3 ∈ P 1`, `5 ∈ P 1`, or neither!
  by_cases h3_P1 : (3 : Fin 6) ∈ P 1
  · -- `P 1 = {3}`, `Q 1 = {4, 5}`!
    have hP1_eq : P 1 = {3} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3_P1) (by simp; omega)).symm
    have hQ1_eq : Q 1 = {4, 5} := m41_fin6_Q_of_I2_card2 hQ1_2 fun q hq => hbounce_set 1 1 0 (Nat.zero_le _) rfl 3 h3_P1 q hq
    -- Any `x ∈ {2, 3}` hitting `t 1` satisfies `4 ∉ P x ∧ 5 ∉ P x` (since `4 ∉ I_3(4)` and `5 ∉ I_3(5)`)!
    have hhit1_no45 : ∀ x : Fin 4, H.adj (t x) (t 1) = true → (4 : Fin 6) ∉ P x ∧ (5 : Fin 6) ∉ P x := fun x hx1 =>
      ⟨fun h4 => absurd (hbounce_set x 1 1 (by omega) ⟨t 1, hx1, rfl⟩ 4 h4 4 (hQ1_eq ▸ by decide)) (by decide),
       fun h5 => absurd (hbounce_set x 1 1 (by omega) ⟨t 1, hx1, rfl⟩ 5 h5 5 (hQ1_eq ▸ by decide)) (by decide)⟩
    -- Notice: every `j ∈ {3, 4, 5}` must belong to `P 2 ∪ P 3` (since `3 ∉ P 0`, `4, 5 ∉ P 1`)!
    have h3_in23 : (3 : Fin 6) ∈ P 2 ∨ (3 : Fin 6) ∈ P 3 := by
      have hhit := hB_hit2 3 (hB_eq345 ▸ by decide)
      by_contra h; push Not at h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {1} := fun k hk => by
        have h3k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exact absurd (hP0_sub h3k) (by decide)
        · simp
        · exact absurd h3k h.1
        · exact absurd h3k h.2
      have := (Finset.card_le_card hsub).trans (by simp : ({1} : Finset (Fin 4)).card ≤ 1); omega
    have h4_in23 : (4 : Fin 6) ∈ P 2 ∨ (4 : Fin 6) ∈ P 3 := by
      have hhit := hB_hit2 4 (hB_eq345 ▸ by decide)
      by_contra h; push Not at h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (4 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
        have h4k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · simp
        · rw [hP1_eq, Finset.mem_singleton] at h4k; exact absurd h4k (by decide)
        · exact absurd h4k h.1
        · exact absurd h4k h.2
      have := (Finset.card_le_card hsub).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
    have h5_in23 : (5 : Fin 6) ∈ P 2 ∨ (5 : Fin 6) ∈ P 3 := by
      have hhit := hB_hit2 5 (hB_eq345 ▸ by decide)
      by_contra h; push Not at h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (5 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
        have h5k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · simp
        · rw [hP1_eq, Finset.mem_singleton] at h5k; exact absurd h5k (by decide)
        · exact absurd h5k h.1
        · exact absurd h5k h.2
      have := (Finset.card_le_card hsub).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
    by_cases h21 : H.adj (t 2) (t 1) = true
    · have h2_no45 := hhit1_no45 2 h21
      have h4P3 : (4 : Fin 6) ∈ P 3 := h4_in23.elim (fun h => absurd h h2_no45.1) id
      have h5P3 : (5 : Fin 6) ∈ P 3 := h5_in23.elim (fun h => absurd h h2_no45.2) id
      have h31f : H.adj (t 3) (t 1) = false := by
        by_contra h; exact (hhit1_no45 3 (Bool.eq_true_of_not_eq_false h)).1 h4P3
      have hP3_eq45 : P 3 = {4, 5} := (Finset.eq_of_subset_of_card_le (by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | h5
        · exact h4P3
        · exact Finset.mem_singleton.mp h5 ▸ h5P3)
        (by rw [show ({4, 5} : Finset (Fin 6)).card = 2 by decide]; omega)).symm
      have hP3_card2 : (P 3).card = 2 := by rw [hP3_eq45]; decide
      have h3P2 : (3 : Fin 6) ∈ P 2 := h3_in23.elim id fun h => by rw [hP3_eq45] at h; exact absurd h (by decide)
      have hE3_sub : Eout 3 ⊆ {0, 2} := fun m hm => by
        have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
        rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
        · simp
        · have hm2 := (Finset.mem_filter.mp hm).2; rw [h31f] at hm2; exact absurd hm2 (by decide)
        · simp
        · omega
      have hQ3_eq1 : (Q 3).card = 1 := by
        have h1 : 1 ≤ (Q 3).card := by
          have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
          have hle := (Finset.card_le_card hE3_sub).trans (by decide : ({0, 2} : Finset (Fin 4)).card ≤ 2); omega
        have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hE3_eq : Eout 3 = {0, 2} := Finset.eq_of_subset_of_card_le hE3_sub (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; rw [show ({0, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
      have h32 : H.adj (t 3) (t 2) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)
      obtain ⟨q2, hq2⟩ := Finset.card_pos.mp (by omega : 0 < (Q 2).card)
      have hq2_in45 : q2 = 4 ∨ q2 = 5 :=
        m41_fin6_I2_3_sub q2 (hbounce_set 2 2 0 (Nat.zero_le _) rfl 3 h3P2 q2 hq2)
      rcases hq2_in45 with rfl | rfl
      · exact hLfree ⟨3, by omega, by omega, c 4, ⟨t 3, (Finset.mem_filter.mp h4P3).2,
          ⟨t 2, h32, ⟨c 4, (Finset.mem_filter.mp hq2).2, rfl⟩⟩⟩⟩
      · exact hLfree ⟨3, by omega, by omega, c 5, ⟨t 3, (Finset.mem_filter.mp h5P3).2,
          ⟨t 2, h32, ⟨c 5, (Finset.mem_filter.mp hq2).2, rfl⟩⟩⟩⟩
    · -- `t 2 ↛ t 1` ⇒ `d_E^+(t 2) ≤ 1`, `|Q 2| ≥ 2`, `|P 2| ≤ 1`!
      have hE2_le1 : (Eout 2).card ≤ 1 := by
        have hsub : Eout 2 ⊆ {0} := fun m hm => by
          have hord := ht_ord 2 m (Finset.mem_filter.mp hm).2
          rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
          · simp
          · exact absurd (Finset.mem_filter.mp hm).2 h21
          · omega
          · omega
        exact (Finset.card_le_card hsub).trans (by simp)
      have hQ2_2 : 2 ≤ (Q 2).card := by have := hdeg_split 2; have := (Finset.mem_filter.mp h2A).2; omega
      have hP2_1 : (P 2).card ≤ 1 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      -- Since `{3, 4, 5} ⊆ P 2 ∪ P 3` and `|P 2| ≤ 1`, `|P 3| ≤ 2`, we must have `|P 2| = 1`, `|P 3| = 2`,
      -- and `P 3 ⊆ {3, 4, 5}` (disjoint from `P 2`)! Since `¬(3 ∈ P 3 ∧ 5 ∈ P 3)`, `4 ∈ P 3`!
      have hcov : ({3, 4, 5} : Finset (Fin 6)) ⊆ P 2 ∪ P 3 := fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | h45
        · exact h3_in23.elim (Finset.mem_union_left (P 3)) (Finset.mem_union_right (P 2))
        · rcases Finset.mem_insert.mp h45 with rfl | h5
          · exact h4_in23.elim (Finset.mem_union_left (P 3)) (Finset.mem_union_right (P 2))
          · rw [Finset.mem_singleton.mp h5]; exact h5_in23.elim (Finset.mem_union_left (P 3)) (Finset.mem_union_right (P 2))
      have hP23_card : 3 ≤ (P 2 ∪ P 3).card := (by decide : 3 ≤ ({3, 4, 5} : Finset (Fin 6)).card).trans (Finset.card_le_card hcov)
      have hun_le := Finset.card_union_le (P 2) (P 3)
      have hP2_eq1 : (P 2).card = 1 := by omega
      have hP3_eq2 : (P 3).card = 2 := by omega
      have hP23_eq : P 2 ∪ P 3 = {3, 4, 5} := (Finset.eq_of_subset_of_card_le hcov (by rw [show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide]; omega)).symm
      have h4_P3 : (4 : Fin 6) ∈ P 3 := by
        by_contra hnot4
        have hsub : P 3 ⊆ {3, 5} := fun x hx => by
          have := hP23_eq ▸ Finset.mem_union_right (P 2) hx
          rcases Finset.mem_insert.mp this with rfl | h45
          · simp
          · rcases Finset.mem_insert.mp h45 with rfl | h5
            · exact absurd hx hnot4
            · rw [Finset.mem_singleton.mp h5]; simp
        have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [show ({3, 5} : Finset (Fin 6)).card = 2 by decide]; omega)
        exact hno35_P3 ⟨hEq ▸ Finset.mem_insert_self 3 {5}, hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self 5)⟩
      -- Since `4 ∈ P 3`, `t 3 ↛ t 1`, so `|Q 3| = 1`, `Eout 3 = {0, 2}`, hence `t 3 → t 2`!
      have h31f : H.adj (t 3) (t 1) = false := by
        by_contra h; exact (hhit1_no45 3 (Bool.eq_true_of_not_eq_false h)).1 h4_P3
      have hE3_sub : Eout 3 ⊆ {0, 2} := fun m hm => by
        have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
        rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
        · simp
        · have hm2 := (Finset.mem_filter.mp hm).2; rw [h31f] at hm2; exact absurd hm2 (by decide)
        · simp
        · omega
      have hQ3_eq1 : (Q 3).card = 1 := by
        have h1 : 1 ≤ (Q 3).card := by
          have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
          have hle := (Finset.card_le_card hE3_sub).trans (by decide : ({0, 2} : Finset (Fin 4)).card ≤ 2); omega
        have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
      have hE3_eq : Eout 3 = {0, 2} := Finset.eq_of_subset_of_card_le hE3_sub (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; rw [show ({0, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
      have h32 : H.adj (t 3) (t 2) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)
      -- Now `P 2` is `{3}` or `{5}`!
      have h35_P2 : (3 : Fin 6) ∈ P 2 ∨ (5 : Fin 6) ∈ P 2 := by
        by_contra h; push Not at h
        have h3P3 : (3 : Fin 6) ∈ P 3 := h3_in23.elim (fun h1 => absurd h1 h.1) id
        have h5P3 : (5 : Fin 6) ∈ P 3 := h5_in23.elim (fun h1 => absurd h1 h.2) id
        exact hno35_P3 ⟨h3P3, h5P3⟩
      rcases h35_P2 with h3P2 | h5P2
      · have hQ2_eq : Q 2 = {4, 5} := m41_fin6_Q_of_I2_card2 hQ2_2 fun q hq => hbounce_set 2 2 0 (Nat.zero_le _) rfl 3 h3P2 q hq
        exact hLfree ⟨3, by omega, by omega, c 4, ⟨t 3, (Finset.mem_filter.mp h4_P3).2,
          ⟨t 2, h32, ⟨c 4, (by have hmem := m41_mem_of_eq hQ2_eq (Finset.mem_insert_self 4 {5}); exact (Finset.mem_filter.mp hmem).2), rfl⟩⟩⟩⟩
      · have hP2_eq : P 2 = {5} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h5P2) (by simp; omega)).symm
        have hQ2_eq : Q 2 = {0, 1} := m41_fin6_Q_of_I2_card2 hQ2_2 fun q hq => hbounce_set 2 2 0 (Nat.zero_le _) rfl 5 h5P2 q hq
        have h3P3 : (3 : Fin 6) ∈ P 3 := h3_in23.elim (fun h => by rw [hP2_eq, Finset.mem_singleton] at h; exact absurd h (by decide)) id
        -- 5-cycle `c 3 → t 3 → t 2 → c 1 → c 2 → c 3`!
        have h12 : H.adj (c 1) (c 2) = true := hc_adj 1
        have h23 : H.adj (c 2) (c 3) = true := hc_adj 2
        exact hLfree ⟨5, by omega, by omega, c 3, ⟨t 3, (Finset.mem_filter.mp h3P3).2,
          ⟨t 2, h32, ⟨c 1, (by have hmem := m41_mem_of_eq hQ2_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)); exact (Finset.mem_filter.mp hmem).2),
            ⟨c 2, h12, ⟨c 3, h23, rfl⟩⟩⟩⟩⟩⟩
  · exact hkill_not35 h3_P1 h5_P1

private lemma m41_L6_E1_eq1_a3 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c : Fin 6 → Fin 10) (hc_inj : Function.Injective c)
    (hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5)
    (t : Fin 4 → Fin 10) (ht_inj : Function.Injective t)
    (ht_img : Finset.univ.image t = Finset.univ \ Finset.univ.image c)
    (ht_ord : ∀ i j : Fin 4, H.adj (t i) (t j) = true → j.val < i.val)
    (h0_in_Q0 : (0 : Fin 6) ∈ Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true)
    (hgt : 5 < (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card +
      (Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card).card)
    (ha_lt4 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card ≤ 3)
    (hE1_1 : (Finset.univ.filter fun k : Fin 4 => (Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true) = ∅).card = 1)
    (h0A : (0 : Fin 4) ∉ (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card))
    (hQ0_1 : (Finset.univ.filter fun j : Fin 6 => H.adj (t 0) (c j) = true).card = 1)
    (hA_eq3 : (Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card).card = 3) :
    False := by
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have hsink_P : ∀ s ∈ E1, (P s).card ≤ if s ∈ Aset then 0 else 2 := fun s hs => by
    have hQne := hsink_Qne s hs
    split_ifs with hA
    · have hQ3 : 3 ≤ (Q s).card := by
        have := hdeg_split s; have h0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
        have := (Finset.mem_filter.mp hA).2; omega
      have := hbounce s s 0 (Nat.zero_le _) rfl hQne; omega
    · have := hbounce s s 0 (Nat.zero_le _) rfl hQne; have := hQne.card_pos; omega
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := h0_in_Q0
  have hgt : 5 < Aset.card + Bset.card := hgt
  have ha_lt4 : Aset.card ≤ 3 := ha_lt4
  have hE1_1 : E1.card = 1 := hE1_1
  have h0A : (0 : Fin 4) ∉ Aset := h0A
  have hQ0_1' : (Q 0).card = 1 := hQ0_1
  have hA_eq3 : Aset.card = 3 := hA_eq3
  -- Case 4: `E1.card = 1` (unique sink `0 ∈ E1`)!
  have hE1_eq1 : E1 = {0} :=
    (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_E1) (by simp [hE1_1])).symm
  -- Every `k : Fin 4` reaches `t 0` in `≤ k.val` steps!
  have hreach0 : ∀ k : Fin 4, ∃ p : ℕ, p ≤ k.val ∧ H.hasWalk p (t k) (t 0) := fun k => by
    have h10 : H.adj (t 1) (t 0) = true := by
      have hne : (Eout 1).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (1 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hm0 : m = 0 := Fin.ext (by have := ht_ord 1 m (Finset.mem_filter.mp hm).2; omega)
      exact hm0 ▸ (Finset.mem_filter.mp hm).2
    have h20_ex : ∃ p : ℕ, p ≤ 2 ∧ H.hasWalk p (t 2) (t 0) := by
      have hne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, le_rfl, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · omega
      · omega
    rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨1, le_rfl, ⟨t 0, h10, rfl⟩⟩
    · exact h20_ex
    · have hne : (Eout 3).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
        have : (3 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
      obtain ⟨m, hm⟩ := hne
      have hlt := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, ⟨t 0, (Finset.mem_filter.mp hm).2, rfl⟩⟩
      · exact ⟨2, by omega, ⟨t 1, (Finset.mem_filter.mp hm).2, ⟨t 0, h10, rfl⟩⟩⟩
      · obtain ⟨p2, hp2, hw2⟩ := h20_ex
        exact ⟨p2 + 1, by omega, ⟨t 2, (Finset.mem_filter.mp hm).2, hw2⟩⟩
      · omega
  -- Hence NO `q ∈ Q 0` can belong to ANY `P k`, so `Bset` is disjoint from `Q 0` (`Bset.card ≤ 6 - |Q 0|`)!
  have hQ0_disj_P : ∀ (k : Fin 4) (q : Fin 6), q ∈ Q 0 → q ∉ P k := fun k q hq hp => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have hm := hbounce_set k 0 p (by omega) hw q hp q hq
    have hbd := (Finset.mem_filter.mp hm).2.1
    have : (q.val + 6 - q.val) % 6 = 0 := by
      have : q.val + 6 - q.val = 6 := by omega
      rw [this, Nat.mod_self]
    omega
  have hB_le_6subQ0 : Bset.card + (Q 0).card ≤ 6 := by
    have hdisj : Disjoint Bset (Q 0) := Finset.disjoint_left.mpr fun q hB hQ => by
      obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (Finset.univ.filter fun k : Fin 4 => q ∈ P k).card by have := hB_hit2 q hB; omega)
      exact hQ0_disj_P k q hQ (Finset.mem_filter.mp hk).2
    have := Finset.card_le_univ (Bset ∪ Q 0)
    rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this; exact this
  have hP_le_gen : ∀ k : Fin 4, (P k).card ≤ k.val + 3 - (Q 0).card := fun k => by
    obtain ⟨p, hp_le, hw⟩ := hreach0 k
    have := hbounce k 0 p (by omega) hw ⟨0, h0_in_Q0⟩; omega
  have h10 : H.adj (t 1) (t 0) = true := by
    obtain ⟨p, hp, hw⟩ := hreach0 1
    rcases p with _ | p
    · exfalso; exact absurd (ht_inj hw) (by decide)
    · rcases p with _ | p
      · obtain ⟨y, h1, h2⟩ := hw; change y = t 0 at h2; exact h2 ▸ h1
      · omega
  have hsum4 : ∑ k : Fin 4, (P k).card = (P 0).card + (P 1).card + (P 2).card + (P 3).card := by
    rw [Fin.sum_univ_four]
  have hA4 : Aset.card = (if (0 : Fin 4) ∈ Aset then 1 else 0) + (if (1 : Fin 4) ∈ Aset then 1 else 0) +
      (if (2 : Fin 4) ∈ Aset then 1 else 0) + (if (3 : Fin 4) ∈ Aset then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]; simp only [Aset, Finset.mem_filter, Finset.mem_univ, true_and]
  -- Subcase 4c: `0 ∉ Aset` and `(Q 0).card = 1`, so `Q 0 = {0}`!
  have hQ0_eq : Q 0 = {0} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h0_in_Q0) (by simp [hQ0_1'])).symm
  have hP0_sub : P 0 ⊆ {4, 5} := fun x hx =>
    m41_fin6_I2_0_sub x (hbounce_set 0 0 0 (Nat.zero_le _) rfl x hx 0 h0_in_Q0)
  have hP1_sub : P 1 ⊆ {3, 4, 5} := fun x hx =>
    m41_fin6_I3_0_sub x (hbounce_set 1 0 1 (by omega) ⟨t 0, h10, rfl⟩ x hx 0 h0_in_Q0)
  have hP2_sub : P 2 ⊆ {2, 3, 4, 5} := fun x hx => by
    obtain ⟨p, hp, hw⟩ := hreach0 2
    exact m41_fin6_I4_0_sub ⟨p, by omega⟩ x (hbounce_set 2 0 p (by omega) hw x hx 0 h0_in_Q0)
  -- Neither `0` nor `1` can lie in `Bset`, so `Bset ⊆ {2, 3, 4, 5}` (`Bset.card ≤ 4`)!
  have hB_sub4 : Bset ⊆ {2, 3, 4, 5} := fun j hj => by
    have hhit := hB_hit2 j hj
    have hne0 : j ≠ 0 := fun h => by
      subst h; obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun k : Fin 4 => (0 : Fin 6) ∈ P k).card)
      exact hQ0_disj_P k 0 h0_in_Q0 (Finset.mem_filter.mp hk).2
    have hne1 : j ≠ 1 := fun h => by
      subst h
      have hsub : (Finset.univ.filter fun k : Fin 4 => (1 : Fin 6) ∈ P k) ⊆ {3} := fun k hk => by
        have h1k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · exact absurd (hP0_sub h1k) (by decide)
        · exact absurd (hP1_sub h1k) (by decide)
        · exact absurd (hP2_sub h1k) (by decide)
        · simp
      have := (Finset.card_le_card hsub).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
    fin_cases j <;> simp_all
  have hB_le4 : Bset.card ≤ 4 := (Finset.card_le_card hB_sub4).trans (by decide)
  -- Since `0 ∉ Aset`, `Aset.card ≤ 3`; `6 ≤ Aset.card + Bset.card` forces `Aset.card ∈ {2, 3}`!
  have hA_ge2 : 2 ≤ Aset.card := by omega
  have hP0_le2 : (P 0).card ≤ 2 := (Finset.card_le_card hP0_sub).trans (by decide)
  have hP1_le3 : (P 1).card ≤ 3 := (Finset.card_le_card hP1_sub).trans (by decide)
  have hP1_A : (1 : Fin 4) ∈ Aset → (P 1).card ≤ 1 := fun h1A => by
    have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
    have := hbounce 1 1 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Key lemma: if `2 ∈ Bset`, then `2 ∈ P 2 ∩ P 3`, `t 2 ↛ t 0`, `t 3 ↛ t 0`, `t 2 → t 1`, `d_E^+(t 2) = 1`, `d_E^+(t 3) ≤ 2`!
  have h2_facts : (2 : Fin 6) ∈ Bset →
      (2 : Fin 6) ∈ P 2 ∧ (2 : Fin 6) ∈ P 3 ∧ H.adj (t 2) (t 0) = false ∧ H.adj (t 3) (t 0) = false ∧
      H.adj (t 2) (t 1) = true ∧ (Eout 2).card = 1 ∧ (Eout 3).card ≤ 2 := fun h2B => by
    have hhit := hB_hit2 2 h2B
    have hsub : (Finset.univ.filter fun k : Fin 4 => (2 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h2k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h2k) (by decide)
      · exact absurd (hP1_sub h2k) (by decide)
      · simp
      · simp
    have hEq := Finset.eq_of_subset_of_card_le hsub (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h2P2 : (2 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h2P3 : (2 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    have h20f : H.adj (t 2) (t 0) = false := by
      by_contra h; have hm := hbounce_set 2 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P2 0 h0_in_Q0
      exact absurd hm (by decide)
    have h30f : H.adj (t 3) (t 0) = false := by
      by_contra h; have hm := hbounce_set 3 0 1 (by omega) ⟨t 0, Bool.eq_true_of_not_eq_false h, rfl⟩ 2 h2P3 0 h0_in_Q0
      exact absurd hm (by decide)
    have hE2_sub : Eout 2 ⊆ {1} := fun m hm => by
      have hord := ht_ord 2 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h20f] at hm2; exact absurd hm2 (by decide)
      · simp
      · omega
      · omega
    have hE2_ne : (Eout 2).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h => by
      have : (2 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [hE1_eq1, Finset.mem_singleton] at this; exact absurd this (by decide)
    have hE2_eq : Eout 2 = {1} := Finset.eq_of_subset_of_card_le hE2_sub (by have := hE2_ne.card_pos; simp; omega)
    have h21 : H.adj (t 2) (t 1) = true := (by have hmem := m41_mem_of_eq hE2_eq (Finset.mem_singleton_self 1); exact (Finset.mem_filter.mp hmem).2)
    have hE3_sub : Eout 3 ⊆ {1, 2} := fun m hm => by
      have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h30f] at hm2; exact absurd hm2 (by decide)
      · simp
      · simp
      · omega
    exact ⟨h2P2, h2P3, h20f, h30f, h21, by rw [hE2_eq]; rfl, (Finset.card_le_card hE3_sub).trans (by decide)⟩
  -- Subcase `Aset.card = 3` (`1, 2, 3 ∈ Aset`, `Bset.card ≥ 3`)!
  have h1A : (1 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4 <;> omega
  have h2A : (2 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4 <;> omega
  have h3A : (3 : Fin 4) ∈ Aset := by by_contra h; simp only [h0A, h, ↓reduceIte] at hA4; split_ifs at hA4; omega
  have hQ1_2 : 2 ≤ (Q 1).card := by have := hdeg_split 1; have := hEout_le 1; have := (Finset.mem_filter.mp h1A).2; omega
  have hP1_1 : (P 1).card ≤ 1 := hP1_A h1A
  have hQ2_1 : 1 ≤ (Q 2).card := by have := hdeg_split 2; have := hEout_le 2; have := (Finset.mem_filter.mp h2A).2; omega
  have hP2_2 : (P 2).card ≤ 2 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
  -- Sub-subcase `2 ∈ Bset`:
  by_cases h2B : (2 : Fin 6) ∈ Bset
  · obtain ⟨h2P2, h2P3, _, _, _, hE2_1, hE3_le2⟩ := h2_facts h2B
    have hQ2_2 : 2 ≤ (Q 2).card := by have := hdeg_split 2; have := (Finset.mem_filter.mp h2A).2; omega
    have hP2_1 : (P 2).card ≤ 1 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hP2_eq : P 2 = {2} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h2P2) (by simp; omega)).symm
    have hQ3_ne : (Q 3).Nonempty := Finset.card_pos.mp (by have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; omega)
    obtain ⟨q3, hq3⟩ := hQ3_ne
    have hP3_sub : P 3 ⊆ cyclicInterval 6 2 q3 := fun x hx => hbounce_set 3 3 0 (Nat.zero_le _) rfl x hx q3 hq3
    -- Since `2 ∈ P 3 ⊆ I_2(q3)`, `q3 ∈ {3, 4}`, so `P 3 ∩ {4, 5} = ∅`!
    have hP3_disj45 : ∀ x ∈ P 3, x ≠ 4 ∧ x ≠ 5 := fun x hx => by
      have hm2 := hP3_sub h2P3; have hmx := hP3_sub hx
      exact m41_fin6_P3_disj45 q3 x hm2 hmx
    -- Therefore any `x ∈ Bset ∩ {4, 5}` can ONLY lie in `P 0` and `P 1`, so `x ∈ P 1` (`|P 1| ≤ 1`)!
    -- Hence `|Bset ∩ {3, 4, 5}| ≤ |Bset ∩ {3}| + |Bset ∩ {4, 5}|`: wait, even better, every `x ∈ Bset ∩ {3, 4, 5}`:
    -- `3` is NOT in `P 0` and NOT in `P 2` (`P 2 = {2}`), so if `3 ∈ Bset`, `3 ∈ P 1 ∩ P 3`!
    -- Therefore `Bset ∩ {3, 4, 5} ⊆ P 1` (since `4, 5 ∉ P 2` and `4, 5 ∉ P 3`, any `4` or `5 ∈ Bset` must ALSO lie in `P 1`!)!
    have hB345_sub_P1 : Bset ∩ {3, 4, 5} ⊆ P 1 := fun x hx => by
      have hxB := (Finset.mem_inter.mp hx).1
      have hx345 := (Finset.mem_inter.mp hx).2
      have hhit := hB_hit2 x hxB
      by_contra hnot1
      rcases Finset.mem_insert.mp hx345 with rfl | hx45
      · have hsub : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {3} := fun k hk => by
          have h3k := (Finset.mem_filter.mp hk).2
          rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
          · exact absurd (hP0_sub h3k) (by decide)
          · exact absurd h3k hnot1
          · rw [hP2_eq, Finset.mem_singleton] at h3k; exact absurd h3k (by decide)
          · simp
        have := (Finset.card_le_card hsub).trans (by simp : ({3} : Finset (Fin 4)).card ≤ 1); omega
      · have hne2 : x ≠ 2 := by
          rcases Finset.mem_insert.mp hx45 with rfl | h5
          · decide
          · rw [Finset.mem_singleton.mp h5]; decide
        have hnot3 : x ∉ P 3 := fun hx3 => by
          have := hP3_disj45 x hx3
          rcases Finset.mem_insert.mp hx45 with rfl | h5
          · exact this.1 rfl
          · exact this.2 (Finset.mem_singleton.mp h5)
        have hsub : (Finset.univ.filter fun k : Fin 4 => x ∈ P k) ⊆ {0} := fun k hk => by
          have hxk := (Finset.mem_filter.mp hk).2
          rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
          · simp
          · exact absurd hxk hnot1
          · rw [hP2_eq, Finset.mem_singleton] at hxk; exact absurd hxk hne2
          · exact absurd hxk hnot3
        have := (Finset.card_le_card hsub).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
    have hB_le2 : Bset.card ≤ 2 := by
      have hsub : Bset ⊆ insert 2 (Bset ∩ {3, 4, 5}) := fun x hx => by
        have hx4 := hB_sub4 hx
        rcases Finset.mem_insert.mp hx4 with rfl | hx345
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hx, hx345⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hc2 := (Finset.card_le_card hB345_sub_P1).trans hP1_1; omega
    omega
  -- Sub-subcase `2 ∉ Bset`: `Bset = {3, 4, 5}`!
  have hB_eq345 : Bset = {3, 4, 5} := by
    have hsub : Bset ⊆ {3, 4, 5} := fun x hx => by
      rcases Finset.mem_insert.mp (hB_sub4 hx) with rfl | h
      · exact absurd hx h2B
      · exact h
    exact Finset.eq_of_subset_of_card_le hsub (by rw [show ({3, 4, 5} : Finset (Fin 6)).card = 3 by decide]; omega)
  -- Universal fact: NEITHER `P 2` NOR `P 3` can contain BOTH `3` and `5`!
  have hno35_P2 : ¬((3 : Fin 6) ∈ P 2 ∧ (5 : Fin 6) ∈ P 2) := fun ⟨h3, h5⟩ => by
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (Q 2).card)
    exact m41_fin6_no_3_and_5_I2 q ⟨hbounce_set 2 2 0 (Nat.zero_le _) rfl 3 h3 q hq, hbounce_set 2 2 0 (Nat.zero_le _) rfl 5 h5 q hq⟩
  have hno35_P3 : ¬((3 : Fin 6) ∈ P 3 ∧ (5 : Fin 6) ∈ P 3) := fun ⟨h3, h5⟩ => by
    by_cases hQ3 : (Q 3).Nonempty
    · obtain ⟨q, hq⟩ := hQ3
      exact m41_fin6_no_3_and_5_I2 q ⟨hbounce_set 3 3 0 (Nat.zero_le _) rfl 3 h3 q hq, hbounce_set 3 3 0 (Nat.zero_le _) rfl 5 h5 q hq⟩
    · have hE3 : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le (fun m hm => by
        have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all) (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
        have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3)
        rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]; omega)
      have h31 : H.adj (t 3) (t 1) = true := (by have hmem := m41_mem_of_eq hE3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {2})); exact (Finset.mem_filter.mp hmem).2)
      obtain ⟨q, hq, hq0⟩ : ∃ q ∈ Q 1, q ≠ (0 : Fin 6) := by
        by_contra hall; push Not at hall
        have : Q 1 ⊆ {0} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
        have := (Finset.card_le_card this).trans (by simp : ({0} : Finset (Fin 6)).card ≤ 1); omega
      exact m41_fin6_no_3_and_5_I3 q hq0
        ⟨hbounce_set 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ 3 h3 q hq,
         hbounce_set 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ 5 h5 q hq⟩
  have hP3_le2 : (P 3).card ≤ 2 := by
    by_cases hQ3 : (Q 3).Nonempty
    · have := hbounce 3 3 0 (Nat.zero_le _) rfl hQ3; have := hQ3.card_pos; omega
    · have hE3 : Eout 3 = {0, 1, 2} := Finset.eq_of_subset_of_card_le (fun m hm => by
        have := ht_ord 3 m (Finset.mem_filter.mp hm).2; fin_cases m <;> simp_all) (by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
        have h0 : (Q 3).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hQ3)
        rw [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide]; omega)
      have h31 : H.adj (t 3) (t 1) = true := (by have hmem := m41_mem_of_eq hE3 (Finset.mem_insert_of_mem (Finset.mem_insert_self 1 {2})); exact (Finset.mem_filter.mp hmem).2)
      have := hbounce 3 1 1 (by omega) ⟨t 1, h31, rfl⟩ (Finset.card_pos.mp (by omega)); omega
  -- Helper: if `3 ∉ P 1` and `5 ∉ P 1`, then `3 ∈ P 2 ∩ P 3` forces `5 ∉ P 2` and `5 ∉ P 3`, so `5` gets `≤ 1` hit!
  have hkill_not35 : (3 : Fin 6) ∉ P 1 → (5 : Fin 6) ∉ P 1 → False := fun h3n1 h5n1 => by
    have h3_hit := hB_hit2 3 (hB_eq345 ▸ by decide)
    have hsub3 : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h3k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h3k) (by decide)
      · exact absurd h3k h3n1
      · simp
      · simp
    have hEq3 := Finset.eq_of_subset_of_card_le hsub3 (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h3P2 : (3 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h3P3 : (3 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    have h5n2 : (5 : Fin 6) ∉ P 2 := fun h5 => hno35_P2 ⟨h3P2, h5⟩
    have h5n3 : (5 : Fin 6) ∉ P 3 := fun h5 => hno35_P3 ⟨h3P3, h5⟩
    have h5_hit := hB_hit2 5 (hB_eq345 ▸ by decide)
    have hsub5 : (Finset.univ.filter fun k : Fin 4 => (5 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
      have h5k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · simp
      · exact absurd h5k h5n1
      · exact absurd h5k h5n2
      · exact absurd h5k h5n3
    have := (Finset.card_le_card hsub5).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
  -- Case split on `3 ∈ P 1`, `5 ∈ P 1`, or neither!
  by_cases h5_P1 : (5 : Fin 6) ∈ P 1
  · -- `P 1 = {5}`, `Q 1 = {0, 1}`!
    have hP1_eq : P 1 = {5} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h5_P1) (by simp; omega)).symm
    have hQ1_eq : Q 1 = {0, 1} := m41_fin6_Q_of_I2_card2 hQ1_2 fun q hq => hbounce_set 1 1 0 (Nat.zero_le _) rfl 5 h5_P1 q hq
    have h3_hit := hB_hit2 3 (hB_eq345 ▸ by decide)
    have hsub3 : (Finset.univ.filter fun k : Fin 4 => (3 : Fin 6) ∈ P k) ⊆ {2, 3} := fun k hk => by
      have h3k := (Finset.mem_filter.mp hk).2
      rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
      · exact absurd (hP0_sub h3k) (by decide)
      · rw [hP1_eq, Finset.mem_singleton] at h3k; exact absurd h3k (by decide)
      · simp
      · simp
    have hEq3 := Finset.eq_of_subset_of_card_le hsub3 (by rw [show ({2, 3} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h3P2 : (3 : Fin 6) ∈ P 2 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_self 2 {3}); exact (Finset.mem_filter.mp hmem).2)
    have h3P3 : (3 : Fin 6) ∈ P 3 := (by have hmem := m41_mem_of_eq hEq3 (Finset.mem_insert_of_mem (Finset.mem_singleton_self 3)); exact (Finset.mem_filter.mp hmem).2)
    -- Since `3 ∉ I_3(1)`, NEITHER `t 2` NOR `t 3` can hit `t 1`!
    have h21f : H.adj (t 2) (t 1) = false := by
      by_contra h; have hm := hbounce_set 2 1 1 (by omega) ⟨t 1, Bool.eq_true_of_not_eq_false h, rfl⟩ 3 h3P2 1 (hQ1_eq ▸ by decide)
      exact absurd hm (by decide)
    have h31f : H.adj (t 3) (t 1) = false := by
      by_contra h; have hm := hbounce_set 3 1 1 (by omega) ⟨t 1, Bool.eq_true_of_not_eq_false h, rfl⟩ 3 h3P3 1 (hQ1_eq ▸ by decide)
      exact absurd hm (by decide)
    have hE2_le1 : (Eout 2).card ≤ 1 := by
      have hsub : Eout 2 ⊆ {0} := fun m hm => by
        have hord := ht_ord 2 m (Finset.mem_filter.mp hm).2
        rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
        · simp
        · have hm2 := (Finset.mem_filter.mp hm).2; rw [h21f] at hm2; exact absurd hm2 (by decide)
        · omega
        · omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hQ2_2 : 2 ≤ (Q 2).card := by have := hdeg_split 2; have := (Finset.mem_filter.mp h2A).2; omega
    have hP2_1 : (P 2).card ≤ 1 := by have := hbounce 2 2 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hP2_eq : P 2 = {3} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr h3P2) (by simp; omega)).symm
    have hQ2_eq : Q 2 = {4, 5} := m41_fin6_Q_of_I2_card2 hQ2_2 fun q hq => hbounce_set 2 2 0 (Nat.zero_le _) rfl 3 h3P2 q hq
    -- Now `4 ∈ Bset` and `4 ∉ P 1`, `4 ∉ P 2`, so `4 ∈ P 3`!
    have h4_P3 : (4 : Fin 6) ∈ P 3 := by
      have h4_hit := hB_hit2 4 (hB_eq345 ▸ by decide)
      by_contra hnot3
      have hsub : (Finset.univ.filter fun k : Fin 4 => (4 : Fin 6) ∈ P k) ⊆ {0} := fun k hk => by
        have h4k := (Finset.mem_filter.mp hk).2
        rcases m41_fin4_eq k with rfl | rfl | rfl | rfl
        · simp
        · rw [hP1_eq, Finset.mem_singleton] at h4k; exact absurd h4k (by decide)
        · rw [hP2_eq, Finset.mem_singleton] at h4k; exact absurd h4k (by decide)
        · exact absurd h4k hnot3
      have := (Finset.card_le_card hsub).trans (by simp : ({0} : Finset (Fin 4)).card ≤ 1); omega
    have hP3_card2 : 2 ≤ (P 3).card := Finset.one_lt_card.mpr ⟨3, h3P3, 4, h4_P3, by decide⟩
    have hE3_sub : Eout 3 ⊆ {0, 2} := fun m hm => by
      have hord := ht_ord 3 m (Finset.mem_filter.mp hm).2
      rcases m41_fin4_eq m with rfl | rfl | rfl | rfl
      · simp
      · have hm2 := (Finset.mem_filter.mp hm).2; rw [h31f] at hm2; exact absurd hm2 (by decide)
      · simp
      · omega
    have hQ3_eq1 : (Q 3).card = 1 := by
      have h1 : 1 ≤ (Q 3).card := by
        have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2
        have hle := (Finset.card_le_card hE3_sub).trans (by decide : ({0, 2} : Finset (Fin 4)).card ≤ 2); omega
      have := hbounce 3 3 0 (Nat.zero_le _) rfl (Finset.card_pos.mp (by omega)); omega
    have hE3_eq : Eout 3 = {0, 2} := Finset.eq_of_subset_of_card_le hE3_sub (by
      have := hdeg_split 3; have := (Finset.mem_filter.mp h3A).2; rw [show ({0, 2} : Finset (Fin 4)).card = 2 by decide]; omega)
    have h32 : H.adj (t 3) (t 2) = true := (by have hmem := m41_mem_of_eq hE3_eq (Finset.mem_insert_of_mem (Finset.mem_singleton_self 2)); exact (Finset.mem_filter.mp hmem).2)
    exact hLfree ⟨3, by omega, by omega, c 4, ⟨t 3, (Finset.mem_filter.mp h4_P3).2,
      ⟨t 2, h32, ⟨c 4, (by have hmem := m41_mem_of_eq hQ2_eq (Finset.mem_insert_self 4 {5}); exact (Finset.mem_filter.mp hmem).2), rfl⟩⟩⟩⟩
  exact m41_L6_E1_eq1_a3_not5P1 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 hE1_1 h0A hQ0_1 hA_eq3 h2B h5_P1


/-- Case `L = 6` (`r = 4`) of the 10-vertex `QFree(5)` lemma (`|H_3| ≤ 5`). -/
private lemma m41_tenVertex_L6 (H : OrientedDigraph 10) (hmin1 : ∀ u, 1 ≤ (H.outNbrs u).card)
    (c0 : Fin 6 → Fin 10) (hc0_inj : Function.Injective c0)
    (hc0_adj : ∀ i : Fin 6, H.adj (c0 i) (c0 ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true)
    (hLfree : ¬H.hasDirectedCycleLe 5) :
    (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card).card ≤ 5 := by
  -- First pick reverse topological ordering of `E = univ \ C`, then rotate `c0` so `0 ∈ Q(t 0)`!
  let C0 := Finset.univ.image c0
  let E0 := Finset.univ \ C0
  have hC0_card : C0.card = 6 := by rw [Finset.card_image_of_injective _ hc0_inj, Finset.card_univ, Fintype.card_fin]
  have hE0_card : E0.card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC0_card]
  obtain ⟨t, ht_inj, ht_img0, ht_ord⟩ :=
    m41_dag_revTopOrder H 4 E0 hE0_card (m41_subset_dag_of_card_lt_girth (L := 6) H hLfree (by omega))
  -- Since `t 0` is a sink in `E0`, it has an out-neighbor `c0 shift` on the cycle!
  have hshift_ex : ∃ sh : Fin 6, H.adj (t 0) (c0 sh) = true := by
    have hpos : 0 < (H.outNbrs (t 0)).card := by have := hmin1 (t 0); omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hadj := (Finset.mem_filter.mp hy).2
    by_cases hyC : y ∈ C0
    · obtain ⟨sh, _, rfl⟩ := Finset.mem_image.mp hyC; exact ⟨sh, hadj⟩
    · exfalso
      have hyE : y ∈ E0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyC⟩
      rw [← ht_img0] at hyE; obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hyE
      have := ht_ord 0 m hadj; omega
  obtain ⟨sh, hsh⟩ := hshift_ex
  let c : Fin 6 → Fin 10 := fun i => c0 ⟨(i.val + sh.val) % 6, Nat.mod_lt _ (by omega)⟩
  have hc_inj : Function.Injective c := fun a b hab => by
    have h1 := congrArg Fin.val (hc0_inj hab); dsimp only at h1
    apply Fin.ext; omega
  have hc_adj : ∀ i : Fin 6, H.adj (c i) (c ⟨(i.val + 1) % 6, Nat.mod_lt _ (by omega)⟩) = true := fun i => by
    have h1 := hc0_adj ⟨(i.val + sh.val) % 6, Nat.mod_lt _ (by omega)⟩
    have hidx : (⟨((i.val + sh.val) % 6 + 1) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) =
        ⟨((i.val + 1) % 6 + sh.val) % 6, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext; dsimp only; omega
    rw [hidx] at h1; exact h1
  have hC_eq : Finset.univ.image c = C0 := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, C0]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨⟨(j.val + 6 - sh.val) % 6, Nat.mod_lt _ (by omega)⟩, congrArg c0 (Fin.ext (by dsimp only; omega))⟩
  let C := Finset.univ.image c
  let E := Finset.univ \ C
  have ht_img : Finset.univ.image t = E := by rw [ht_img0]; dsimp only [E, E0, C]; rw [hC_eq]
  let P : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (c j) (t k) = true
  let Q : Fin 4 → Finset (Fin 6) := fun k => Finset.univ.filter fun j : Fin 6 => H.adj (t k) (c j) = true
  let Eout : Fin 4 → Finset (Fin 4) := fun k => Finset.univ.filter fun m : Fin 4 => H.adj (t k) (t m) = true
  have h0_in_Q0 : (0 : Fin 6) ∈ Q 0 := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have : c 0 = c0 sh := congrArg c0 (Fin.ext (by simp [Nat.mod_eq_of_lt sh.isLt]))
    rw [this]; exact hsh
  have hdeg_split : ∀ k : Fin 4, (H.outNbrs (t k)).card = (Q k).card + (Eout k).card := fun k =>
    m41_outDeg_split_CE H c hc_inj t ht_inj ht_img k
  have hEout_le : ∀ k : Fin 4, (Eout k).card ≤ k.val := fun k => by
    have hsub : Eout k ⊆ Finset.univ.filter fun m : Fin 4 => m.val < k.val := fun m hm =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k m (Finset.mem_filter.mp hm).2⟩
    exact (Finset.card_le_card hsub).trans (le_of_eq (m41_fin_lt_card k))
  have hbounce_set : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) →
      ∀ j ∈ P k, ∀ q ∈ Q m, j ∈ cyclicInterval 6 (p + 2) q := fun k m p hp hw j hj q hq =>
    m41_cycle_bounce_mem_cyclicInterval (by omega) (by omega) H c hc_adj hLfree hw
      (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hq).2
  have hbounce : ∀ (k m : Fin 4) (p : ℕ), p ≤ 3 → H.hasWalk p (t k) (t m) → (Q m).Nonempty →
      (P k).card ≤ p + 3 - (Q m).card := fun k m p hp hw hQne => by
    have hsub : P k ⊆ Finset.univ.filter fun x : Fin 6 => ∀ q ∈ Q m, x ∈ cyclicInterval 6 (p + 2) q := fun x hx =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q hq => hbounce_set k m p hp hw x hx q hq⟩
    exact (Finset.card_le_card hsub).trans (cyclic_interval_intersection_bound (by omega) (by omega) (by omega) (Q m) hQne).2
  -- Set up `Aset`, `Bset`, and `hH3_eq`!
  let Aset := Finset.univ.filter fun k : Fin 4 => 3 ≤ (H.outNbrs (t k)).card
  let Bset := Finset.univ.filter fun j : Fin 6 => 3 ≤ (H.outNbrs (c j)).card
  have h2b : 2 * Bset.card ≤ ∑ k : Fin 4, (P k).card := m41_two_b_le_sum_P (by omega) H c hc_inj hc_adj hLfree t ht_inj ht_img
  have hB_hit2 : ∀ j ∈ Bset, 2 ≤ (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := fun j hj => by
    have h1 : 2 ≤ (E.filter fun x => H.adj (c j) x = true).card := m41_cycle_deg3_two_to_E (by omega) H c hc_inj hc_adj hLfree j (Finset.mem_filter.mp hj).2
    have h2 : (E.filter fun x => H.adj (c j) x = true).card =
        (Finset.univ.filter fun k : Fin 4 => j ∈ P k).card := by
      have : E.filter (fun x => H.adj (c j) x = true) = (Finset.univ.filter fun k : Fin 4 => j ∈ P k).image t := by
        ext x; simp only [E, C, ← ht_img, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, P]
        exact ⟨fun ⟨⟨k, hk⟩, ha⟩ => ⟨k, hk ▸ ha, hk⟩, fun ⟨k, ha, hk⟩ => ⟨⟨k, hk⟩, hk ▸ ha⟩⟩
      rw [this, Finset.card_image_of_injective _ ht_inj]
    omega
  have hH3_eq : (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card).card = Aset.card + Bset.card := by
    have hdisj : Disjoint (Aset.image t) (Bset.image c) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
      have hmemE : t k ∈ E := by rw [← ht_img]; exact Finset.mem_image_of_mem t (Finset.mem_univ k)
      exact (Finset.mem_sdiff.mp hmemE).2 (hj ▸ Finset.mem_image_of_mem c (Finset.mem_univ j))
    have hu : Aset.image t ∪ Bset.image c = Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card := by
      ext v; simp only [Finset.mem_union, Finset.mem_image, Aset, Bset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨k, hk, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
      · intro hv
        by_cases hvC : v ∈ C
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hvC; exact Or.inr ⟨j, hv, rfl⟩
        · have hvE : v ∈ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvC⟩
          rw [← ht_img] at hvE; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hvE
          exact Or.inl ⟨k, hv, rfl⟩
    rw [← hu, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ht_inj,
      Finset.card_image_of_injective _ hc_inj]
  rw [hH3_eq]
  by_contra hgt; push Not at hgt
  -- Helper: every `k : Fin 4` reaches a sink `s` in `≤ k.val - s.val` steps, and every sink has `(Q s).Nonempty`.
  let E1 := Finset.univ.filter fun k : Fin 4 => Eout k = ∅
  have hsink_Qne : ∀ s ∈ E1, (Q s).Nonempty := fun s hs => by
    have h1 := hmin1 (t s); have h2 := hdeg_split s
    have hE0 : (Eout s).card = 0 := by rw [(Finset.mem_filter.mp hs).2]; rfl
    exact Finset.card_pos.mp (by omega)
  have h0_in_E1 : (0 : Fin 4) ∈ E1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.card_eq_zero.mp (by have := hEout_le 0; omega)⟩
  -- Helper: from `hB_hit2`, `Bset` cannot exceed the size of any union covering at least 3 of `{P 0, P 1, P 2, P 3}`!
  have hB_le_union3 : ∀ (k0 : Fin 4) (U : Finset (Fin 6)),
      (∀ k : Fin 4, k ≠ k0 → P k ⊆ U) → Bset.card ≤ U.card := fun k0 U hU => by
    have hsub : Bset ⊆ U := fun j hj => by
      have h2 := hB_hit2 j hj
      have hex : ∃ k : Fin 4, k ≠ k0 ∧ j ∈ P k := by
        by_contra hall; push Not at hall
        have hs : (Finset.univ.filter fun k : Fin 4 => j ∈ P k) ⊆ {k0} := fun k hk => by
          rw [Finset.mem_singleton]; by_contra hne; exact hall k hne (Finset.mem_filter.mp hk).2
        have := (Finset.card_le_card hs).trans (by simp : ({k0} : Finset (Fin 4)).card ≤ 1); omega
      obtain ⟨k, hne, hjk⟩ := hex; exact hU k hne hjk
    exact Finset.card_le_card hsub
  have ha_lt4 : Aset.card ≤ 3 :=
    m41_L6_a_le3 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt
  have hE1_pos : 1 ≤ E1.card := Finset.card_pos.mpr ⟨0, h0_in_E1⟩
  by_cases h3 : 3 ≤ E1.card
  · exact m41_L6_E1_ge3 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 h3
  · by_cases h2 : E1.card = 2
    · exact m41_L6_E1_eq2 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 h2
    · have h1 : E1.card = 1 := by omega
      obtain ⟨h0A, hQ0_1⟩ := m41_L6_E1_eq1_0A_and_Q0 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 h1
      have hA3 := m41_L6_E1_eq1_a2 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 h1 h0A hQ0_1
      exact m41_L6_E1_eq1_a3 H hmin1 c hc_inj hc_adj hLfree t ht_inj ht_img ht_ord h0_in_Q0 hgt ha_lt4 h1 h0A hQ0_1 hA3

/-- **Sharp 10-Vertex `QFree(5)` Lemma (`V59` Lem 6.1):**
    Every `10`-vertex `QFree(5)` digraph `H` with `δ⁺(H) ≥ 1` has at most `5` vertices of
    out-degree `≥ 3`! -/
theorem tenVertex_qfree5_deg3_le5 (H : OrientedDigraph 10)
    (hfree : ¬H.hasDirectedCycleLe 5) (hmin1 : ∀ u : Fin 10, 1 ≤ (H.outNbrs u).card) :
    (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card).card ≤ 5 := by
  obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle (by omega) H hmin1
  have hL6 : 6 ≤ L := by
    by_contra hlt
    have hw := cycle_walk_mod (by omega : 0 < L) H c hc_adj L ⟨0, by omega⟩
    have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
    rw [h0] at hw
    exact hfree ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
  have hL10 : L ≤ 10 := by
    have h := Finset.card_le_univ (Finset.univ.image c)
    simpa [Finset.card_image_of_injective _ hc_inj] using h
  by_cases hL8 : 8 ≤ L
  · let C := Finset.univ.image c
    let E := Finset.univ \ C
    have hC_card : C.card = L := by rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    have hE_card : E.card = 10 - L := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hC_card]
    have h2E := universal_twoE_high_vertex (by omega) H hmin1 c hc_inj hc_adj hLfree (by dsimp only [E, C] at hE_card; omega)
    have hsub : (Finset.univ.filter fun v : Fin 10 => 3 ≤ (H.outNbrs v).card) ⊆
        Finset.univ.filter fun v : Fin 10 => 2 ≤ (H.outNbrs v).card := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hv).2; omega⟩
    have hle := (Finset.card_le_card hsub).trans h2E
    dsimp only [E, C] at hE_card hle; omega
  · by_cases hL7 : L = 7
    · subst hL7; exact m41_tenVertex_L7 H hmin1 c hc_inj hc_adj hLfree
    · have hL6_eq : L = 6 := by omega
      subst hL6_eq; exact m41_tenVertex_L6 H hmin1 c hc_inj hc_adj hLfree

/-- Helper: in any `QFree(5)` digraph `H'` with `δ⁺(H') ≥ 2`, every `v` with `3 ≤ d⁺(v)` and
    `|B_4⁺(v)| = 9` yields a 2-path `a* → b* → c*` inside `L_2 = {x : d⁺(x) = 2}` with
    `a* ∈ O(v)`, `b* ∈ S_2(v)`, `c* ∈ S_3(v)`, and pairwise disjoint out-sets
    `O(a*) = S_2(v)`, `O(b*) = S_3(v)`, `O(c*) = S_4(v)`! -/
private lemma m41_Q9_twoPath_in_L2 {m : ℕ} (H : OrientedDigraph m)
    (hfree5 : ¬H.hasDirectedCycleLe 5) (hmin2 : ∀ x : Fin m, 2 ≤ (H.outNbrs x).card)
    {v : Fin m} (hv3 : 3 ≤ (H.outNbrs v).card) (hB4_eq9 : (H.kOutBall 4 v).card = 9) :
    ∃ a b c : Fin m,
      a ∈ H.outNbrs v ∧ b ∈ H.outNbrs a ∧ c ∈ H.outNbrs b ∧
      (H.outNbrs a).card = 2 ∧ (H.outNbrs b).card = 2 ∧ (H.outNbrs c).card = 2 ∧
      H.outNbrs a = H.kOutBall 2 v \ H.outNbrs v ∧
      H.outNbrs b = H.kOutBall 3 v \ H.kOutBall 2 v ∧
      H.outNbrs c = H.kOutBall 4 v \ H.kOutBall 3 v ∧
      (∀ s ∈ H.outNbrs v, (∀ y ∈ H.outNbrs v, H.adj s y = false) → (H.outNbrs s).card = 2) ∧
      (∀ x ∈ H.outNbrs v, H.outNbrs x ⊆ H.outNbrs v ∪ H.outNbrs a) ∧
      (H.outNbrs v).card = 3 ∧ Disjoint (H.outNbrs v) (H.outNbrs a) ∧
      b ∉ H.outNbrs v ∧ c ∉ H.outNbrs v ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  have hfree4 : ¬H.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, x, hw⟩ => hfree5 ⟨t, h1, by omega, x, hw⟩
  have hfree3 : ¬H.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, x, hw⟩ => hfree5 ⟨t, h1, by omega, x, hw⟩
  let S1 := H.outNbrs v
  let X2 := H.kOutBall 2 v
  let S2 := X2 \ S1
  let X3 := H.kOutBall 3 v
  let S3 := X3 \ X2
  let X4 := H.kOutBall 4 v
  let S4 := X4 \ X3
  have hS1_eq : H.kOutBall 1 v = S1 := by
    ext x; simp only [OrientedDigraph.kOutBall, S1, OrientedDigraph.outNbrs, Finset.mem_filter,
      Finset.mem_univ, true_and, OrientedDigraph.cumBall_eq_true_iff]
    constructor
    · rintro ⟨t, h1, h2, hw⟩
      have : t = 1 := by omega
      subst this; obtain ⟨y, hvy, hyx⟩ := hw; change y = x at hyx; exact hyx ▸ hvy
    · intro h; exact ⟨1, le_rfl, le_rfl, ⟨x, h, rfl⟩⟩
  have hS1_X2 : S1 ⊆ X2 := fun x hx => by
    rw [← hS1_eq] at hx
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 1 v x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 v x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hX2_X3 : X2 ⊆ X3 := fun x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 v x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 v x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hX3_X4 : X3 ⊆ X4 := fun x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 3 v x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 4 v x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hX2_ge5 : 5 ≤ X2.card := allM_universal_pointwise_plus_one 2 (by omega) H hfree3 v hv3 (fun x _ => hmin2 x)
  have hX3_ge7 : 7 ≤ X3.card := allM_universal_pointwise_plus_one 3 (by omega) H hfree4 v hv3 (fun x _ => hmin2 x)
  have hno_back : ∀ x ∈ X4, H.adj x v = false := fun x hx => by
    by_contra h
    obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 4 v x).mp (Finset.mem_filter.mp hx).2
    exact hfree5 ⟨t + 1, by omega, by omega, v, m41_hasWalk_snoc H t v x v hw (Bool.eq_true_of_not_eq_false h)⟩
  -- Helper: cannot have `S_k.card ≤ 1` for `k = 4` (if `|X_3| ≤ 9`) or `k = 3` (if `|X_2| ≤ 7`)!
  have hX3_eq7 : X3.card = 7 := by
    have hs4_add : S4.card + X3.card = X4.card := Finset.card_sdiff_add_card_eq_card hX3_X4
    have hX3_le : X3.card ≤ 9 := by dsimp only [X4] at hs4_add; omega
    by_contra hne7
    -- Either `S4.card = 0` (violates `minOutDeg_ge2_CH_via_twoE` on `X3`, `|X3| ≥ 11 > 9`)
    -- or `S4.card = 1` (`|X3| = 8`, violates `universal_twoE_high_vertex` on `X3`: `L ≥ 6`, `r ≤ 2`, `|High| ≤ 4 < 5 ≤ |X2|`)!
    let e3 : Fin X3.card ≃ X3 := X3.equivFin.symm
    let H3 : OrientedDigraph X3.card := inducedDigraph H (fun i => (e3 i).1)
    have hH3_free5 : ¬H3.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe H (fun i => (e3 i).1) hfree5
    have hout_X3 : ∀ x ∈ X2, H.outNbrs x ⊆ X3 := fun x hx y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 v x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 v y).mpr
        ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v x y hw (Finset.mem_filter.mp hy).2⟩⟩
    have hout_X4 : ∀ x ∈ X3, H.outNbrs x ⊆ X4 := fun x hx y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 3 v x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 4 v y).mpr
        ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v x y hw (Finset.mem_filter.mp hy).2⟩⟩
    by_cases hs4_0 : S4.card = 0
    · have hH3_min2 : ∀ i : Fin X3.card, 2 ≤ (H3.outNbrs i).card := fun i => by
        have hsub : H.outNbrs (e3 i).1 ⊆ X3 := fun y hy => by
          have hy4 := hout_X4 (e3 i).1 (e3 i).2 hy
          by_contra hnot3
          have : y ∈ S4 := Finset.mem_sdiff.mpr ⟨hy4, hnot3⟩
          rw [Finset.card_eq_zero.mp hs4_0] at this; exact Finset.notMem_empty y this
        have hinj : (H.outNbrs (e3 i).1).card ≤ (H3.outNbrs i).card :=
          Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy3 := hsub hy; simp only [hy3, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change H.adj (e3 i).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
              rw [e3.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha3 := hsub ha; have hb3 := hsub hb
              dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e3.symm.injective heq))
        exact (hmin2 (e3 i).1).trans hinj
      have hge11 := minOutDeg_ge2_CH_via_twoE (by omega : 0 < X3.card) (by omega : 2 ≤ 5) H3 hH3_free5 hH3_min2
      omega
    · have hs4_1 : S4.card = 1 := by dsimp only [X4] at hs4_add; omega
      have hX3_8 : X3.card = 8 := by dsimp only [X4] at hs4_add; omega
      have hH3_min1 : ∀ i : Fin X3.card, 1 ≤ (H3.outNbrs i).card := fun i => by
        have hsub : H.outNbrs (e3 i).1 \ S4 ⊆ X3 := fun y hy => by
          obtain ⟨hyO, hyn4⟩ := Finset.mem_sdiff.mp hy
          by_contra hnot3; exact hyn4 (Finset.mem_sdiff.mpr ⟨hout_X4 (e3 i).1 (e3 i).2 hyO, hnot3⟩)
        have hdiff_pos : 1 ≤ (H.outNbrs (e3 i).1 \ S4).card := by
          have := Finset.card_sdiff_add_card_inter (H.outNbrs (e3 i).1) S4
          have hle := Finset.card_le_card (Finset.inter_subset_right : H.outNbrs (e3 i).1 ∩ S4 ⊆ S4)
          have := hmin2 (e3 i).1; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (H.outNbrs (e3 i).1 \ S4).card)
        have hy3 := hsub hy
        have hmem : e3.symm ⟨y, hy3⟩ ∈ H3.outNbrs i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change H.adj (e3 i).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
          rw [e3.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle (by omega : 0 < X3.card) H3 hH3_min1
      have hL6 : 6 ≤ L := by
        by_contra hlt
        have hw := cycle_walk_mod (by omega : 0 < L) H3 c hc_adj L ⟨0, by omega⟩
        have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
        rw [h0] at hw; exact hH3_free5 ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
      have hE_card : (Finset.univ \ Finset.univ.image c).card = X3.card - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hc_inj]
        simp
      have h2E := universal_twoE_high_vertex (by omega) H3 hH3_min1 c hc_inj hc_adj hLfree (by omega)
      have hHigh_ge5 : X2.card ≤ (Finset.univ.filter fun i : Fin X3.card => 2 ≤ (H3.outNbrs i).card).card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X3 then e3.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
          (fun x hx2 => by
            have hx3 := hX2_X3 hx2; simp only [hx3, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hinj : (H.outNbrs x).card ≤ (H3.outNbrs (e3.symm ⟨x, hx3⟩)).card :=
              Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else ⟨0, by omega⟩)
                (fun y hy => by
                  have hy3 := hout_X3 x hx2 hy; simp only [hy3, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  change H.adj (e3 (e3.symm ⟨x, hx3⟩)).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
                  rw [e3.apply_symm_apply, e3.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
                (fun a ha b hb heq => by
                  have ha3 := hout_X3 x hx2 ha; have hb3 := hout_X3 x hx2 hb
                  dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
                  exact congrArg Subtype.val (e3.symm.injective heq))
            exact (hmin2 x).trans hinj)
          (fun a ha b hb heq => by
            have ha3 := hX2_X3 ha; have hb3 := hX2_X3 hb
            dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e3.symm.injective heq))
      omega
  have hX2_eq5 : X2.card = 5 := by
    have hs3_add : S3.card + X2.card = X3.card := Finset.card_sdiff_add_card_eq_card hX2_X3
    by_contra hne5
    let e2 : Fin X2.card ≃ X2 := X2.equivFin.symm
    let H2 : OrientedDigraph X2.card := inducedDigraph H (fun i => (e2 i).1)
    have hH2_free5 : ¬H2.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe H (fun i => (e2 i).1) hfree5
    have hout_X3 : ∀ x ∈ X2, H.outNbrs x ⊆ X3 := fun x hx y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff 2 v x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 v y).mpr
        ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v x y hw (Finset.mem_filter.mp hy).2⟩⟩
    by_cases hs3_0 : S3.card = 0
    · have hH2_min2 : ∀ i : Fin X2.card, 2 ≤ (H2.outNbrs i).card := fun i => by
        have hsub : H.outNbrs (e2 i).1 ⊆ X2 := fun y hy => by
          have hy3 := hout_X3 (e2 i).1 (e2 i).2 hy
          by_contra hnot2
          have : y ∈ S3 := Finset.mem_sdiff.mpr ⟨hy3, hnot2⟩
          rw [Finset.card_eq_zero.mp hs3_0] at this; exact Finset.notMem_empty y this
        have hinj : (H.outNbrs (e2 i).1).card ≤ (H2.outNbrs i).card :=
          Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X2 then e2.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy2 := hsub hy; simp only [hy2, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change H.adj (e2 i).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
              rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha2 := hsub ha; have hb2 := hsub hb
              dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e2.symm.injective heq))
        exact (hmin2 (e2 i).1).trans hinj
      have hge11 := minOutDeg_ge2_CH_via_twoE (by omega : 0 < X2.card) (by omega : 2 ≤ 5) H2 hH2_free5 hH2_min2
      omega
    · have hs3_1 : S3.card = 1 := by omega
      have hX2_6 : X2.card = 6 := by omega
      have hH2_min1 : ∀ i : Fin X2.card, 1 ≤ (H2.outNbrs i).card := fun i => by
        have hsub : H.outNbrs (e2 i).1 \ S3 ⊆ X2 := fun y hy => by
          obtain ⟨hyO, hyn3⟩ := Finset.mem_sdiff.mp hy
          by_contra hnot2; exact hyn3 (Finset.mem_sdiff.mpr ⟨hout_X3 (e2 i).1 (e2 i).2 hyO, hnot2⟩)
        have hdiff_pos : 1 ≤ (H.outNbrs (e2 i).1 \ S3).card := by
          have := Finset.card_sdiff_add_card_inter (H.outNbrs (e2 i).1) S3
          have hle := Finset.card_le_card (Finset.inter_subset_right : H.outNbrs (e2 i).1 ∩ S3 ⊆ S3)
          have := hmin2 (e2 i).1; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (H.outNbrs (e2 i).1 \ S3).card)
        have hy2 := hsub hy
        have hmem : e2.symm ⟨y, hy2⟩ ∈ H2.outNbrs i := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          change H.adj (e2 i).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
          rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        exact Finset.card_pos.mpr ⟨_, hmem⟩
      obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle (by omega : 0 < X2.card) H2 hH2_min1
      have hL6 : 6 ≤ L := by
        by_contra hlt
        have hw := cycle_walk_mod (by omega : 0 < L) H2 c hc_adj L ⟨0, by omega⟩
        have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
        rw [h0] at hw; exact hH2_free5 ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
      have hLle : L ≤ 6 := by
        have h := Finset.card_le_univ (Finset.univ.image c)
        have h' : L ≤ X2.card := by simpa [Finset.card_image_of_injective _ hc_inj] using h
        omega
      have hE_card : (Finset.univ \ Finset.univ.image c).card = X2.card - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hc_inj]
        simp
      have h2E := universal_twoE_high_vertex (by omega) H2 hH2_min1 c hc_inj hc_adj hLfree (by omega)
      -- Every `x ∈ S1` has `H.outNbrs x ⊆ X2`, so `S1` gives `≥ 3` high vertices in `H2`, contradicting `≤ 2 * 0 = 0`!
      have hout_X2 : ∀ x ∈ S1, H.outNbrs x ⊆ X2 := fun x hx y hy =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 v y).mpr
          ⟨2, by omega, by omega, ⟨x, (Finset.mem_filter.mp hx).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
      obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by dsimp only [S1]; omega : 0 < S1.card)
      have hx0_2 := hS1_X2 hx0
      have hhi : 2 ≤ (H2.outNbrs (e2.symm ⟨x0, hx0_2⟩)).card := by
        have hinj : (H.outNbrs x0).card ≤ (H2.outNbrs (e2.symm ⟨x0, hx0_2⟩)).card :=
          Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X2 then e2.symm ⟨y, hy⟩ else e2.symm ⟨x0, hx0_2⟩)
            (fun y hy => by
              have hy2 := hout_X2 x0 hx0 hy; simp only [hy2, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change H.adj (e2 (e2.symm ⟨x0, hx0_2⟩)).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
              rw [e2.apply_symm_apply, e2.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha2 := hout_X2 x0 hx0 ha; have hb2 := hout_X2 x0 hx0 hb
              dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e2.symm.injective heq))
        exact (hmin2 x0).trans hinj
      have hpos : 1 ≤ (Finset.univ.filter fun i : Fin X2.card => 2 ≤ (H2.outNbrs i).card).card :=
        Finset.card_pos.mpr ⟨e2.symm ⟨x0, hx0_2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hhi⟩⟩
      omega
  -- Now `|X2| = 5`, `|X3| = 7`, `|X4| = 9`, so `|S3| = 2`, `|S4| = 2`! Also `|S1| = 3` and `|S2| = 2`!
  have hS3_eq2 : S3.card = 2 := by have : S3.card + X2.card = X3.card := Finset.card_sdiff_add_card_eq_card hX2_X3; omega
  have hS4_eq2 : S4.card = 2 := by have : S4.card + X3.card = X4.card := Finset.card_sdiff_add_card_eq_card hX3_X4; dsimp only [X4] at this; omega
  have hS1_dag := m41_subset_dag_of_card_lt_girth (L := 6) H hfree5 (by
    have := Finset.card_le_card hS1_X2; omega : S1.card < 6)
  have hS1_eq3 : S1.card = 3 := by
    obtain ⟨s0, hs0, hs0_sink⟩ := hS1_dag S1 (Finset.Subset.refl S1) (Finset.card_pos.mp (by dsimp only [S1]; omega))
    have hsub : H.outNbrs s0 ⊆ S2 := fun y hy => by
      have hy2 : y ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 v y).mpr
        ⟨2, by omega, by omega, ⟨s0, (Finset.mem_filter.mp hs0).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
      have hyn1 : y ∉ S1 := fun hy1 => by have := (Finset.mem_filter.mp hy).2; rw [hs0_sink y hy1] at this; cases this
      exact Finset.mem_sdiff.mpr ⟨hy2, hyn1⟩
    have hS2_ge2 : 2 ≤ S2.card := (hmin2 s0).trans (Finset.card_le_card hsub)
    have : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_X2; dsimp only [S1] at *; omega
  have hS2_eq2 : S2.card = 2 := by have : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_X2; omega
  -- Layer 1: every sink `s` of `S1` has `O(s) = S2` (size 2), and every `x ∈ S1` reaches every `y ∈ S2` in `≤ 3` steps!
  have hsink_S1 : ∀ s ∈ S1, (∀ y ∈ S1, H.adj s y = false) → H.outNbrs s = S2 := fun s hs hsink => by
    have hsub : H.outNbrs s ⊆ S2 := fun y hy => by
      have hy2 : y ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 v y).mpr
        ⟨2, by omega, by omega, ⟨s, (Finset.mem_filter.mp hs).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
      have hyn1 : y ∉ S1 := fun hy1 => by have := (Finset.mem_filter.mp hy).2; rw [hsink y hy1] at this; cases this
      exact Finset.mem_sdiff.mpr ⟨hy2, hyn1⟩
    exact Finset.eq_of_subset_of_card_le hsub (by have := hmin2 s; omega)
  obtain ⟨a, haS1, ha_sink⟩ := hS1_dag S1 (Finset.Subset.refl S1) (Finset.card_pos.mp (by omega))
  have hOa : H.outNbrs a = S2 := hsink_S1 a haS1 ha_sink
  -- Every `x ∈ S1` reaches SOME sink of `S1` in `≤ 2` steps (since `S1` is a 3v DAG!), hence reaches EVERY `y ∈ S2` in `≤ 3` steps!
  have hS1_reach_S2 : ∀ x ∈ S1, ∀ y ∈ S2, ∃ p, 1 ≤ p ∧ p ≤ 3 ∧ H.hasWalk p x y := fun x hx y hy => by
    by_cases hx_sink : ∀ z ∈ S1, H.adj x z = false
    · exact ⟨1, le_rfl, by omega, ⟨y, m41_adj_of_mem_outNbrs ((hsink_S1 x hx hx_sink).symm ▸ hy), rfl⟩⟩
    · push Not at hx_sink; obtain ⟨z1, hz1, hxz1⟩ := hx_sink
      have hxz1_t := Bool.eq_true_of_not_eq_false hxz1
      by_cases hz1_sink : ∀ z ∈ S1, H.adj z1 z = false
      · exact ⟨2, by omega, by omega, ⟨z1, hxz1_t, ⟨y, m41_adj_of_mem_outNbrs ((hsink_S1 z1 hz1 hz1_sink).symm ▸ hy), rfl⟩⟩⟩
      · push Not at hz1_sink; obtain ⟨z2, hz2, hz12⟩ := hz1_sink
        have hz12_t := Bool.eq_true_of_not_eq_false hz12
        have hz2_sink : ∀ z ∈ S1, H.adj z2 z = false := fun z hz => by
          by_contra h; have h2z := Bool.eq_true_of_not_eq_false h
          have hne01 : x ≠ z1 := fun heq => by subst heq; rw [H.irrefl] at hxz1_t; cases hxz1_t
          have hne12 : z1 ≠ z2 := fun heq => by subst heq; rw [H.irrefl] at hz12_t; cases hz12_t
          have hne02 : x ≠ z2 := fun heq => by subst heq; rw [H.antisymm x z1 hxz1_t] at hz12_t; cases hz12_t
          have hEq : ({x, z1, z2} : Finset (Fin m)) = S1 := Finset.eq_of_subset_of_card_le (fun w hw => by
            rcases Finset.mem_insert.mp hw with rfl | h'
            · exact hx
            · rcases Finset.mem_insert.mp h' with rfl | h''
              · exact hz1
              · exact Finset.mem_singleton.mp h'' ▸ hz2) (by
            rw [Finset.card_insert_of_notMem (by simp [hne01, hne02]), Finset.card_pair hne12]; omega)
          rw [← hEq] at hz
          rcases Finset.mem_insert.mp hz with hzx | h'
          · rw [hzx] at h2z
            exact hfree3 ⟨3, by omega, by omega, x, ⟨z1, hxz1_t, ⟨z2, hz12_t, ⟨x, h2z, rfl⟩⟩⟩⟩
          · rcases Finset.mem_insert.mp h' with hzz1 | h''
            · rw [hzz1, H.antisymm z1 z2 hz12_t] at h2z; cases h2z
            · rw [Finset.mem_singleton.mp h'', H.irrefl] at h2z; cases h2z
        exact ⟨3, by omega, le_rfl, ⟨z1, hxz1_t, ⟨z2, hz12_t, ⟨y, m41_adj_of_mem_outNbrs ((hsink_S1 z2 hz2 hz2_sink).symm ▸ hy), rfl⟩⟩⟩⟩
  have he_S2_S1 : ∀ y ∈ S2, ∀ x ∈ S1, H.adj y x = false := fun y hy x hx => by
    by_contra h
    obtain ⟨p, hp1, hp3, hw⟩ := hS1_reach_S2 x hx y hy
    exact hfree5 ⟨p + 1, by omega, by omega, x, m41_hasWalk_snoc H p x y x hw (Bool.eq_true_of_not_eq_false h)⟩
  -- Layer 2: pick a sink `b` of the 2v DAG `S2`; then `O(b) = S3` (size 2), `a → b`, and `e(S3, S1 ∪ S2) = 0`!
  have hS2_dag := m41_subset_dag_of_card_lt_girth (L := 6) H hfree5 (by omega : S2.card < 6)
  obtain ⟨b, hbS2, hb_sink⟩ := hS2_dag S2 (Finset.Subset.refl S2) (Finset.card_pos.mp (by omega))
  have hOb : H.outNbrs b = S3 := by
    have hsub : H.outNbrs b ⊆ S3 := fun z hz => by
      have hz3 : z ∈ X3 := by
        obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 v b).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hbS2).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 v z).mpr
          ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v b z hw (Finset.mem_filter.mp hz).2⟩⟩
      have hzn2 : z ∉ X2 := fun hz2 => by
        by_cases hz1 : z ∈ S1
        · have := (Finset.mem_filter.mp hz).2; rw [he_S2_S1 b hbS2 z hz1] at this; cases this
        · have := (Finset.mem_filter.mp hz).2; rw [hb_sink z (Finset.mem_sdiff.mpr ⟨hz2, hz1⟩)] at this; cases this
      exact Finset.mem_sdiff.mpr ⟨hz3, hzn2⟩
    exact Finset.eq_of_subset_of_card_le hsub (by have := hmin2 b; omega)
  have he_S3_S1 : ∀ z ∈ S3, ∀ x ∈ S1, H.adj z x = false := fun z hz x hx => by
    by_contra h
    obtain ⟨p, hp1, hp3, hw⟩ := hS1_reach_S2 x hx b hbS2
    have hbz : H.adj b z = true := m41_adj_of_mem_outNbrs (hOb.symm ▸ hz)
    exact hfree5 ⟨p + 2, by omega, by omega, x,
      m41_hasWalk_snoc H (p + 1) x z x (m41_hasWalk_snoc H p x b z hw hbz) (Bool.eq_true_of_not_eq_false h)⟩
  have he_S3_S2 : ∀ z ∈ S3, ∀ y ∈ S2, H.adj z y = false := fun z hz y hy => by
    by_contra h
    have hbz : H.adj b z = true := m41_adj_of_mem_outNbrs (hOb.symm ▸ hz)
    by_cases hyb : y = b
    · rw [hyb] at h; rw [H.antisymm b z hbz] at h; exact h rfl
    · have hS2_eq : ({b, y} : Finset (Fin m)) = S2 := Finset.eq_of_subset_of_card_le (fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | h'
        · exact hbS2
        · exact Finset.mem_singleton.mp h' ▸ hy)
        (by rw [Finset.card_pair (Ne.symm hyb)]; omega)
      -- Wait: `y` reaches `b` in `1` step OR `y` is ALSO a sink of `S2` (so `y → z` directly)!
      by_cases hyb_adj : H.adj y b = true
      · exact hfree3 ⟨3, by omega, by omega, y, ⟨b, hyb_adj, ⟨z, hbz, ⟨y, Bool.eq_true_of_not_eq_false h, rfl⟩⟩⟩⟩
      · have hy_sink : ∀ w ∈ S2, H.adj y w = false := fun w hw => by
          rw [← hS2_eq] at hw; rcases Finset.mem_insert.mp hw with rfl | h'
          · exact Bool.eq_false_iff.mpr hyb_adj
          · rw [Finset.mem_singleton.mp h']; exact H.irrefl y
        have hOy : H.outNbrs y = S3 := by
          have hsub : H.outNbrs y ⊆ S3 := fun u hu => by
            have hu3 : u ∈ X3 := by
              obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 2 v y).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 v u).mpr
                ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v y u hw (Finset.mem_filter.mp hu).2⟩⟩
            have hun2 : u ∉ X2 := fun hu2 => by
              by_cases hu1 : u ∈ S1
              · have := (Finset.mem_filter.mp hu).2; rw [he_S2_S1 y hy u hu1] at this; cases this
              · have := (Finset.mem_filter.mp hu).2; rw [hy_sink u (Finset.mem_sdiff.mpr ⟨hu2, hu1⟩)] at this; cases this
            exact Finset.mem_sdiff.mpr ⟨hu3, hun2⟩
          exact Finset.eq_of_subset_of_card_le hsub (by have := hmin2 y; omega)
        have hyz : H.adj y z = true := m41_adj_of_mem_outNbrs (hOy.symm ▸ hz)
        rw [H.antisymm y z hyz] at h; exact h rfl
  -- Layer 3: pick a sink `c` of the 2v DAG `S3`; then `O(c) = S4` (size 2) and `b → c`!
  have hS3_dag := m41_subset_dag_of_card_lt_girth (L := 6) H hfree5 (by omega : S3.card < 6)
  obtain ⟨c, hcS3, hc_sink⟩ := hS3_dag S3 (Finset.Subset.refl S3) (Finset.card_pos.mp (by omega))
  have hOc : H.outNbrs c = S4 := by
    have hsub : H.outNbrs c ⊆ S4 := fun u hu => by
      have hu4 : u ∈ X4 := by
        obtain ⟨t, ht1, ht2, hw⟩ := (H.cumBall_eq_true_iff 3 v c).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp hcS3).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 4 v u).mpr
          ⟨t + 1, by omega, by omega, m41_hasWalk_snoc H t v c u hw (Finset.mem_filter.mp hu).2⟩⟩
      have hun3 : u ∉ X3 := fun hu3 => by
        by_cases hu1 : u ∈ S1
        · have := (Finset.mem_filter.mp hu).2; rw [he_S3_S1 c hcS3 u hu1] at this; cases this
        · by_cases hu2 : u ∈ X2
          · have := (Finset.mem_filter.mp hu).2; rw [he_S3_S2 c hcS3 u (Finset.mem_sdiff.mpr ⟨hu2, hu1⟩)] at this; cases this
          · have := (Finset.mem_filter.mp hu).2; rw [hc_sink u (Finset.mem_sdiff.mpr ⟨hu3, hu2⟩)] at this; cases this
      exact Finset.mem_sdiff.mpr ⟨hu4, hun3⟩
    exact Finset.eq_of_subset_of_card_le hsub (by have := hmin2 c; omega)
  refine ⟨a, b, c, haS1, hOa.symm ▸ hbS2, hOb.symm ▸ hcS3, by rw [hOa]; exact hS2_eq2,
    by rw [hOb]; exact hS3_eq2, by rw [hOc]; exact hS4_eq2, hOa, hOb, hOc,
    fun s hs hsink => by rw [hsink_S1 s hs hsink]; exact hS2_eq2,
    fun x hx y hy => by
      rw [hOa]
      have hy2 : y ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 v y).mpr
        ⟨2, by omega, by omega, ⟨x, (Finset.mem_filter.mp hx).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
      by_cases hy1 : y ∈ S1
      · exact Finset.mem_union_left _ hy1
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hy2, hy1⟩),
    hS1_eq3, by rw [hOa]; exact Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 h1,
    (Finset.mem_sdiff.mp hbS2).2,
    fun hc1 => (Finset.mem_sdiff.mp hcS3).2 (hS1_X2 hc1),
    fun hab => (Finset.mem_sdiff.mp hbS2).2 (hab ▸ haS1),
    fun hbc => (Finset.mem_sdiff.mp hcS3).2 (hbc ▸ (Finset.mem_sdiff.mp hbS2).1),
    fun hac => (Finset.mem_sdiff.mp hcS3).2 (hac ▸ hS1_X2 haS1)⟩

/-- **Pointwise `|B_5⁺(u)| ≥ 15` on ALL `δ⁺ ≥ 3` `QFree(5)` Digraphs & Self-Contained `δ⁺ ≥ 3` `CH(6)` (`V59` Thm 6A):**
    1. For EVERY finite `QFree(5)` digraph `D` with `δ⁺(D) ≥ 3` and EVERY `u : Fin n`,
       `15 ≤ (D.kOutBall 5 u).card`!
    2. Consequently, every finite nonempty `QFree(6)` digraph with `δ⁺(D) ≥ 3` has `19 ≤ n`! -/
theorem deltaOutGe3_qfree5_fiveBall_ge_fifteen :
    (∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → ∀ u : Fin n, 15 ≤ (D.kOutBall 5 u).card) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 6 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → 19 ≤ n) := by
  have hmain : ∀ {n : ℕ} (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 →
      (∀ v : Fin n, 3 ≤ (D.outNbrs v).card) → ∀ u : Fin n, 15 ≤ (D.kOutBall 5 u).card := by
    intro n D hfree5 hmin3 u
    have hfree4 : ¬D.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, v, hw⟩ => hfree5 ⟨t, h1, by omega, v, hw⟩
    have hfree3 : ¬D.hasDirectedCycleLe 3 := fun ⟨t, h1, h2, v, hw⟩ => hfree5 ⟨t, h1, by omega, v, hw⟩
    let S1 := D.outNbrs u
    let X2 := D.kOutBall 2 u
    let S2 := X2 \ S1
    let X3 := D.kOutBall 3 u
    let S3 := X3 \ X2
    let X4 := D.kOutBall 4 u
    let S4 := X4 \ X3
    let X5 := D.kOutBall 5 u
    let S5 := X5 \ X4
    have hS1_X2 : S1 ⊆ X2 := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 2 u x).mpr ⟨1, le_rfl, by omega, ⟨x, (Finset.mem_filter.mp hx).2, rfl⟩⟩⟩
    have hX2_X3 : X2 ⊆ X3 := fun x hx => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 2 u x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 3 u x).mpr ⟨t, h1, by omega, hw⟩⟩
    have hX3_X4 : X3 ⊆ X4 := fun x hx => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 3 u x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 4 u x).mpr ⟨t, h1, by omega, hw⟩⟩
    have hX4_X5 : X4 ⊆ X5 := fun x hx => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff 4 u x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 5 u x).mpr ⟨t, h1, by omega, hw⟩⟩
    have hX4_ge12 : 12 ≤ X4.card := deltaOutGe3_qfree4_fourBall_ge_twelve D hfree4 hmin3 u
    have hX3_ge9 : 9 ≤ X3.card := deltaOutGe3_qfree3_threeBall_ge_nine D hfree3 hmin3 u
    have hX2_ge6 : 6 ≤ X2.card := by
      have hS1_3 : 3 ≤ S1.card := hmin3 u
      have hc12 : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_X2
      by_cases h6 : 6 ≤ S1.card
      · omega
      · have hS1_dag := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S1.card < 6)
        obtain ⟨s, hs, hsink⟩ := hS1_dag S1 (Finset.Subset.refl S1) (Finset.card_pos.mp (by omega))
        have hsub : D.outNbrs s ⊆ S2 := fun y hy => by
          have hy2 : y ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 2 u y).mpr
            ⟨2, by omega, by omega, ⟨s, (Finset.mem_filter.mp hs).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
          exact Finset.mem_sdiff.mpr ⟨hy2, fun hy1 => by have := (Finset.mem_filter.mp hy).2; rw [hsink y hy1] at this; cases this⟩
        have := (hmin3 s).trans (Finset.card_le_card hsub); omega
    -- Helper: any `QFree(5)` digraph `G` on `m > 0` vertices with `δ⁺ ≥ 3` has `16 ≤ m`!
    have hmin3_ge16 : ∀ {m : ℕ} (G : OrientedDigraph m), 0 < m → ¬G.hasDirectedCycleLe 5 →
        (∀ x : Fin m, 3 ≤ (G.outNbrs x).card) → 16 ≤ m := fun {m} G hm hGf hGm3 => by
      have hsum_eq : ∑ x : Fin m, (G.inNbrs x).card = ∑ x : Fin m, (G.outNbrs x).card := by
        simp_rw [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
      have h3m : 3 * m ≤ ∑ x : Fin m, (G.inNbrs x).card := by
        rw [hsum_eq]; calc 3 * m = ∑ _x : Fin m, 3 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun x _ => hGm3 x
      have hex : ∃ w : Fin m, 3 ≤ (G.inNbrs w).card := by
        by_contra hall; push Not at hall
        have hle : ∑ x : Fin m, (G.inNbrs x).card ≤ 2 * m := by
          calc ∑ x : Fin m, (G.inNbrs x).card ≤ ∑ _x : Fin m, 2 := Finset.sum_le_sum fun x _ => by have := hall x; omega
            _ = 2 * m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
        omega
      obtain ⟨w, hw3⟩ := hex
      have hB4 : 12 ≤ (G.kOutBall 4 w).card := deltaOutGe3_qfree4_fourBall_ge_twelve G
        (fun ⟨t, h1, h2, v, hw⟩ => hGf ⟨t, h1, by omega, v, hw⟩) hGm3 w
      have hdisj : Disjoint (G.inNbrs w) (G.kOutBall 4 w) := Finset.disjoint_left.mpr fun x h1 h2 => by
        obtain ⟨t, ht1, ht4, hw⟩ := (G.cumBall_eq_true_iff 4 w x).mp (Finset.mem_filter.mp h2).2
        exact hGf ⟨t + 1, by omega, by omega, w, m41_hasWalk_snoc G t w x w hw (Finset.mem_filter.mp h1).2⟩
      have hw_not : w ∉ G.inNbrs w ∪ G.kOutBall 4 w := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; rw [G.irrefl] at this; cases this
        · obtain ⟨t, ht1, ht4, hw⟩ := (G.cumBall_eq_true_iff 4 w w).mp (Finset.mem_filter.mp h2).2
          exact hGf ⟨t, ht1, by omega, w, hw⟩
      have hc := Finset.card_le_univ (insert w (G.inNbrs w ∪ G.kOutBall 4 w))
      rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc; omega
    -- Helper: `H_k = D[X_k]` out-degree helper: for `x ∈ X_k`, `D.outNbrs x ⊆ X_{k+1}`!
    have hout_step : ∀ (k : ℕ) (x : Fin n), x ∈ D.kOutBall k u → D.outNbrs x ⊆ D.kOutBall (k + 1) u := fun k x hx y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (D.cumBall_eq_true_iff k u x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff (k + 1) u y).mpr
        ⟨t + 1, by omega, by omega, m41_hasWalk_snoc D t u x y hw (Finset.mem_filter.mp hy).2⟩⟩
    by_contra hlt15; push Not at hlt15
    have hX4_add : S5.card + X4.card = X5.card := Finset.card_sdiff_add_card_eq_card hX4_X5
    have hX5_le14 : X5.card ≤ 14 := by dsimp only [X5]; omega
    -- Case `S5.card = 0` (`|X4| ≤ 14` with `δ⁺(D[X4]) ≥ 3`): impossible since `16 ≤ |X4|`!
    by_cases hs5_0 : S5.card = 0
    · let e4 : Fin X4.card ≃ X4 := X4.equivFin.symm
      let H4 : OrientedDigraph X4.card := inducedDigraph D (fun i => (e4 i).1)
      have hH4_m3 : ∀ i : Fin X4.card, 3 ≤ (H4.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e4 i).1 ⊆ X4 := fun y hy => by
          have hy5 := hout_step 4 (e4 i).1 (e4 i).2 hy
          by_contra hn4
          have : y ∈ S5 := Finset.mem_sdiff.mpr ⟨hy5, hn4⟩
          rw [Finset.card_eq_zero.mp hs5_0] at this; exact Finset.notMem_empty y this
        exact (hmin3 (e4 i).1).trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X4 then e4.symm ⟨y, hy⟩ else i)
          (fun y hy => by
            have hy4 := hsub hy; simp only [hy4, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (e4 i).1 (e4 (e4.symm ⟨y, hy4⟩)).1 = true
            rw [e4.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
          (fun a ha b hb heq => by
            have ha4 := hsub ha; have hb4 := hsub hb
            dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e4.symm.injective heq)))
      have := hmin3_ge16 H4 (by omega) (inducedDigraph_not_hasDirectedCycleLe D _ hfree5) hH4_m3; omega
    -- Case `S5.card = 1` (`|X4| ∈ {12, 13}`):
    by_cases hs5_1 : S5.card = 1
    · let e4 : Fin X4.card ≃ X4 := X4.equivFin.symm
      let H4 : OrientedDigraph X4.card := inducedDigraph D (fun i => (e4 i).1)
      have hH4_free5 : ¬H4.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe D _ hfree5
      have hH4_free4 : ¬H4.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, x, hw⟩ => hH4_free5 ⟨t, h1, by omega, x, hw⟩
      have hH4_min2 : ∀ i : Fin X4.card, 2 ≤ (H4.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e4 i).1 \ S5 ⊆ X4 := fun y hy => by
          obtain ⟨hyO, hyn5⟩ := Finset.mem_sdiff.mp hy
          by_contra hn4; exact hyn5 (Finset.mem_sdiff.mpr ⟨hout_step 4 (e4 i).1 (e4 i).2 hyO, hn4⟩)
        have hdiff : 2 ≤ (D.outNbrs (e4 i).1 \ S5).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNbrs (e4 i).1) S5
          have hle := Finset.card_le_card (Finset.inter_subset_right : D.outNbrs (e4 i).1 ∩ S5 ⊆ S5)
          have := hmin3 (e4 i).1; omega
        exact hdiff.trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X4 then e4.symm ⟨y, hy⟩ else i)
          (fun y hy => by
            have hy4 := hsub hy; simp only [hy4, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (e4 i).1 (e4 (e4.symm ⟨y, hy4⟩)).1 = true
            rw [e4.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
          (fun a ha b hb heq => by
            have ha4 := hsub ha; have hb4 := hsub hb
            dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e4.symm.injective heq)))
      let H3set := Finset.univ.filter fun i : Fin X4.card => 3 ≤ (H4.outNbrs i).card
      have hH3_ge9 : X3.card ≤ H3set.card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X4 then e4.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
          (fun x hx3 => by
            have hx4 : x ∈ X4 := hX3_X4 hx3; simp only [hx4, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmin3 x).trans ?_⟩
            exact Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X4 then e4.symm ⟨y, hy⟩ else ⟨0, by omega⟩)
              (fun y hy => by
                have hy4 : y ∈ X4 := hout_step 3 x hx3 hy; simp only [hy4, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                change D.adj (e4 (e4.symm ⟨x, hx4⟩)).1 (e4 (e4.symm ⟨y, hy4⟩)).1 = true
                rw [e4.apply_symm_apply, e4.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
              (fun a ha b hb heq => by
                have ha4 : a ∈ X4 := hout_step 3 x hx3 ha; have hb4 : b ∈ X4 := hout_step 3 x hx3 hb
                dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
                exact congrArg Subtype.val (e4.symm.injective heq)))
          (fun a ha b hb heq => by
            have ha4 : a ∈ X4 := hX3_X4 ha; have hb4 : b ∈ X4 := hX3_X4 hb
            dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e4.symm.injective heq))
      -- Every `v : Fin X4.card` has `|B_4⁺(v)| + d⁻(v) + 1 ≤ X4.card`!
      have hin_ball : ∀ v : Fin X4.card, (H4.inNbrs v).card + (H4.kOutBall 4 v).card + 1 ≤ X4.card := fun v => by
        have hdisj : Disjoint (H4.inNbrs v) (H4.kOutBall 4 v) := Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨t, ht1, ht4, hw⟩ := (H4.cumBall_eq_true_iff 4 v x).mp (Finset.mem_filter.mp h2).2
          exact hH4_free5 ⟨t + 1, by omega, by omega, v, m41_hasWalk_snoc H4 t v x v hw (Finset.mem_filter.mp h1).2⟩
        have hv_not : v ∉ H4.inNbrs v ∪ H4.kOutBall 4 v := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; rw [H4.irrefl] at this; cases this
          · obtain ⟨t, ht1, ht4, hw⟩ := (H4.cumBall_eq_true_iff 4 v v).mp (Finset.mem_filter.mp h2).2
            exact hH4_free5 ⟨t, ht1, by omega, v, hw⟩
        have hc := Finset.card_le_univ (insert v (H4.inNbrs v ∪ H4.kOutBall 4 v))
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc; omega
      have hB4_ge8 : ∀ v : Fin X4.card, 8 ≤ (H4.kOutBall 4 v).card := fun v =>
        deltaOutGe2_allM_kOutBall_ge_twoM 4 (by omega) H4 hH4_free4 hH4_min2 v
      have hB4_ge9_H3 : ∀ v ∈ H3set, 9 ≤ (H4.kOutBall 4 v).card := fun v hv =>
        allM_universal_pointwise_plus_one 4 (by omega) H4 hH4_free5 v (Finset.mem_filter.mp hv).2 (fun x _ => hH4_min2 x)
      have hsum_deg : ∑ v : Fin X4.card, (H4.outNbrs v).card = ∑ v : Fin X4.card, (H4.inNbrs v).card := by
        simp_rw [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.card_filter]; exact Finset.sum_comm
      have hsum_out_lb : 2 * X4.card + H3set.card ≤ ∑ v : Fin X4.card, (H4.outNbrs v).card := by
        have hpt : ∀ v : Fin X4.card, 2 + (if v ∈ H3set then 1 else 0) ≤ (H4.outNbrs v).card := fun v => by
          split_ifs with h
          · exact (Finset.mem_filter.mp h).2
          · exact hH4_min2 v
        have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
          ← Finset.card_filter, show Finset.univ.filter (fun v => v ∈ H3set) = H3set by ext x; simp] at hs
        exact hs
      -- Subcase `|X4| = 12`:
      by_cases hX4_12 : X4.card = 12
      · have hsum_in_ub : ∑ v : Fin X4.card, (H4.inNbrs v).card ≤ 3 * X4.card - H3set.card := by
          have hpt : ∀ v : Fin X4.card, (H4.inNbrs v).card + (if v ∈ H3set then 1 else 0) ≤ 3 := fun v => by
            have := hin_ball v; split_ifs with h
            · have := hB4_ge9_H3 v h; omega
            · have := hB4_ge8 v; omega
          have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
            ← Finset.card_filter, show Finset.univ.filter (fun v => v ∈ H3set) = H3set by ext x; simp] at hs
          omega
        omega
      -- Subcase `|X4| = 13`:
      have hX4_13 : X4.card = 13 := by omega
      let L2 := Finset.univ \ H3set
      let Q9 := H3set.filter fun v => (H4.kOutBall 4 v).card = 9
      have hL2_card : L2.card = 13 - H3set.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]; omega
      have hL2_deg2 : ∀ w ∈ L2, (H4.outNbrs w).card = 2 := fun w hw => by
        have hnot3 : ¬(3 ≤ (H4.outNbrs w).card) := fun h3 =>
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩)
        have := hH4_min2 w; omega
      have hsum_in_ub : ∑ v : Fin X4.card, (H4.inNbrs v).card ≤ 2 * H3set.card + Q9.card + 4 * L2.card := by
        have hpt : ∀ v : Fin X4.card, (H4.inNbrs v).card ≤
            (if v ∈ H3set then 2 else 4) + (if v ∈ Q9 then 1 else 0) := fun v => by
          have := hin_ball v; by_cases hH : v ∈ H3set
          · have h9 := hB4_ge9_H3 v hH; by_cases hQ : v ∈ Q9
            · simp only [hH, hQ, ↓reduceIte]; omega
            · have hne9 : (H4.kOutBall 4 v).card ≠ 9 := fun heq => hQ (Finset.mem_filter.mpr ⟨hH, heq⟩)
              simp only [hH, hQ, ↓reduceIte]; omega
          · have hnotQ : v ∉ Q9 := fun hQ => hH (Finset.mem_filter.mp hQ).1
            have h8 := hB4_ge8 v; simp only [hH, hnotQ, ↓reduceIte]; omega
        have hs := Finset.sum_le_sum (s := Finset.univ) fun v _ => hpt v
        rw [Finset.sum_add_distrib] at hs
        have h1 : (∑ v : Fin X4.card, if v ∈ H3set then 2 else 4) = 2 * H3set.card + 4 * L2.card := by
          have hdisj : Disjoint H3set L2 := Finset.disjoint_sdiff
          have hu : H3set ∪ L2 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          rw [← hu, Finset.sum_union hdisj]
          have ha : ∑ v ∈ H3set, (if v ∈ H3set then 2 else 4) = 2 * H3set.card := by
            rw [Finset.sum_congr rfl fun v hv => ite_eq_left hv, Finset.sum_const, smul_eq_mul, mul_comm]
          have hb : ∑ v ∈ L2, (if v ∈ H3set then 2 else 4) = 4 * L2.card := by
            rw [Finset.sum_congr rfl fun v hv => ite_eq_right (Finset.mem_sdiff.mp hv).2, Finset.sum_const, smul_eq_mul, mul_comm]
          omega
        have h2 : (∑ v : Fin X4.card, if v ∈ Q9 then 1 else 0) = Q9.card := by
          rw [← Finset.card_filter, show Finset.univ.filter (fun v => v ∈ Q9) = Q9 by ext x; simp]
        omega
      have hH3_le13 : H3set.card ≤ 13 := (Finset.card_le_univ H3set).trans (by simp [hX4_13])
      have h3q_bound : 3 * H3set.card ≤ 26 + Q9.card := by omega
      -- Every `v ∈ Q9` yields a 2-path `a → b → c` in `L2`!
      have hQ9_struct : ∀ v ∈ Q9, ∃ a b c : Fin X4.card,
          a ∈ H4.outNbrs v ∧ b ∈ H4.outNbrs a ∧ c ∈ H4.outNbrs b ∧
          a ∈ L2 ∧ b ∈ L2 ∧ c ∈ L2 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
          b ∉ H4.outNbrs v ∧ c ∉ H4.outNbrs v ∧
          Disjoint (H4.outNbrs a) (H4.outNbrs b) ∧ Disjoint (H4.outNbrs b) (H4.outNbrs c) ∧
          Disjoint (H4.outNbrs a) (H4.outNbrs c) ∧
          (∀ s ∈ H4.outNbrs v, (∀ y ∈ H4.outNbrs v, H4.adj s y = false) → s ∈ L2) ∧
          (∀ x ∈ H4.outNbrs v, H4.outNbrs x ⊆ H4.outNbrs v ∪ H4.outNbrs a) ∧
          (H4.outNbrs v).card = 3 ∧ Disjoint (H4.outNbrs v) (H4.outNbrs a) := fun v hvQ => by
        obtain ⟨a, b, c, haO, hbO, hcO, ha2, hb2, hc2, hOa, hOb, hOc, hsinkL2, hxsub, hv_card3, hdisj_va,
          hbnv, hcnv, hab, hbc, hac⟩ :=
          m41_Q9_twoPath_in_L2 H4 hH4_free5 hH4_min2 (Finset.mem_filter.mp (Finset.mem_filter.mp hvQ).1).2
            (Finset.mem_filter.mp hvQ).2
        have hmemL2 : ∀ z : Fin X4.card, (H4.outNbrs z).card = 2 → z ∈ L2 := fun z hz2 =>
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h3 => by have := (Finset.mem_filter.mp h3).2; omega⟩
        have hd1 : Disjoint (H4.outNbrs a) (H4.outNbrs b) := by
          rw [hOa, hOb]; exact Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hd2 : Disjoint (H4.outNbrs b) (H4.outNbrs c) := by
          rw [hOb, hOc]; exact Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
        have hd3 : Disjoint (H4.outNbrs a) (H4.outNbrs c) := by
          rw [hOa, hOc]; exact Finset.disjoint_left.mpr fun z h1 h2 =>
            (Finset.mem_sdiff.mp h2).2 (by
              obtain ⟨t, ht1, ht2, hw⟩ := (H4.cumBall_eq_true_iff 2 v z).mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H4.cumBall_eq_true_iff 3 v z).mpr ⟨t, ht1, by omega, hw⟩⟩)
        exact ⟨a, b, c, haO, hbO, hcO, hmemL2 a ha2, hmemL2 b hb2, hmemL2 c hc2, hab, hbc, hac,
          hbnv, hcnv, hd1, hd2, hd3, fun s hs hsk => hmemL2 s (hsinkL2 s hs hsk), hxsub, hv_card3, hdisj_va⟩
      -- Sub-subcase `11 ≤ H3set.card` (`|L2| ≤ 2`, so `Q9 = ∅`, contradicting `33 ≤ 26`!):
      by_cases hq11 : 11 ≤ H3set.card
      · have hQ9_0 : Q9.card = 0 := by
          by_contra hne; obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < Q9.card)
          obtain ⟨a, b, c, _, _, _, haL, hbL, hcL, hab, hbc, hac, _⟩ := hQ9_struct v hv
          have hsub : ({a, b, c} : Finset (Fin X4.card)) ⊆ L2 := fun z hz => by
            rcases Finset.mem_insert.mp hz with rfl | h'
            · exact haL
            · rcases Finset.mem_insert.mp h' with rfl | h''
              · exact hbL
              · exact Finset.mem_singleton.mp h'' ▸ hcL
          have hc3 : 3 ≤ L2.card := by
            have := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at this; exact this
          omega
        omega
      -- Sub-subcase `H3set.card = 10` (`|L2| = 3`, `4 ≤ Q9.card`):
      by_cases hq10 : H3set.card = 10
      · have hQ9_ge4 : 4 ≤ Q9.card := by omega
        obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Q9.card)
        obtain ⟨a0, b0, c0, ha0O, hb0, hc0, ha0L, hb0L, hc0L, hab0, hbc0, hac0, hb0nv, hc0nv, _, _, _,
          hsinkL2, hxsub, hv0_card3, _⟩ := hQ9_struct v0 hv0
        have hL2_eq : L2 = {a0, b0, c0} := (Finset.eq_of_subset_of_card_le (fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | h'
          · exact ha0L
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact hb0L
            · exact Finset.mem_singleton.mp h'' ▸ hc0L)
          (by rw [Finset.card_insert_of_notMem (by simp [hab0, hac0]), Finset.card_pair hbc0]; omega)).symm
        have hpath_start_a0 : ∀ a b c : Fin X4.card, a ∈ L2 → b ∈ L2 → c ∈ L2 →
            H4.adj a b = true → H4.adj b c = true → a = a0 := fun a b c haL hbL hcL h1 h2 => by
          have hab0' := (Finset.mem_filter.mp hb0).2; have hbc0' := (Finset.mem_filter.mp hc0).2
          have ha3 := hL2_eq ▸ haL; have hb3 := hL2_eq ▸ hbL; have hc3 := hL2_eq ▸ hcL
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha3 hb3 hc3
          rcases ha3 with ha_eq | ha_eq | ha_eq
          · exact ha_eq
          · exfalso; rw [ha_eq] at h1
            rcases hb3 with hb_eq | hb_eq | hb_eq
            · rw [hb_eq] at h1; rw [H4.antisymm a0 b0 hab0'] at h1; cases h1
            · rw [hb_eq, H4.irrefl] at h1; cases h1
            · rw [hb_eq] at h2
              rcases hc3 with hc_eq | hc_eq | hc_eq
              · rw [hc_eq] at h2; exact hH4_free5 ⟨3, by omega, by omega, a0, ⟨b0, hab0', ⟨c0, hbc0', ⟨a0, h2, rfl⟩⟩⟩⟩
              · rw [hc_eq] at h2; rw [H4.antisymm b0 c0 hbc0'] at h2; cases h2
              · rw [hc_eq, H4.irrefl] at h2; cases h2
          · exfalso; rw [ha_eq] at h1
            rcases hb3 with hb_eq | hb_eq | hb_eq
            · rw [hb_eq] at h1; exact hH4_free5 ⟨3, by omega, by omega, a0, ⟨b0, hab0', ⟨c0, hbc0', ⟨a0, h1, rfl⟩⟩⟩⟩
            · rw [hb_eq] at h1; rw [H4.antisymm b0 c0 hbc0'] at h1; cases h1
            · rw [hb_eq, H4.irrefl] at h1; cases h1
        have hQ9_sub_in_a0 : Q9 ⊆ H4.inNbrs a0 := fun v hv => by
          obtain ⟨a, b, c, haO, hbO, hcO, haL, hbL, hcL, _⟩ := hQ9_struct v hv
          have ha_eq := hpath_start_a0 a b c haL hbL hcL (Finset.mem_filter.mp hbO).2 (Finset.mem_filter.mp hcO).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq ▸ (Finset.mem_filter.mp haO).2⟩
        have hin_a0_le4 : (H4.inNbrs a0).card ≤ 4 := by have := hin_ball a0; have := hB4_ge8 a0; omega
        have hQ9_eq_in_a0 : Q9 = H4.inNbrs a0 := Finset.eq_of_subset_of_card_le hQ9_sub_in_a0 (by omega)
        have hdag_v0 := m41_subset_dag_of_card_lt_girth (L := 6) H4 hH4_free5 (by omega : (H4.outNbrs v0).card < 6)
        obtain ⟨x2, hx2_mem, hx2_sink_rest⟩ := hdag_v0 (H4.outNbrs v0 \ {a0}) Finset.sdiff_subset
          (Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha0O), Finset.card_singleton]; omega))
        have hx2_O : x2 ∈ H4.outNbrs v0 := (Finset.mem_sdiff.mp hx2_mem).1
        have hx2_ne : x2 ≠ a0 := fun h => (Finset.mem_sdiff.mp hx2_mem).2 (Finset.mem_singleton.mpr h)
        have hx2_to_a0 : H4.adj x2 a0 = true := by
          by_contra hno
          have hx2_all : ∀ y ∈ H4.outNbrs v0, H4.adj x2 y = false := fun y hy => by
            by_cases hya : y = a0
            · exact hya ▸ Bool.eq_false_iff.mpr hno
            · exact hx2_sink_rest y (Finset.mem_sdiff.mpr ⟨hy, fun hm => hya (Finset.mem_singleton.mp hm)⟩)
          have hx2_L2 := hL2_eq ▸ hsinkL2 x2 hx2_O hx2_all
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx2_L2
          rcases hx2_L2 with h | h | h
          · exact hx2_ne h
          · exact hb0nv (h ▸ hx2_O)
          · exact hc0nv (h ▸ hx2_O)
        have hx2_Q9 : x2 ∈ Q9 := hQ9_eq_in_a0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_to_a0⟩
        obtain ⟨a2, b2, c2, _, hb2O, hc2O, ha2L, hb2L, hc2L, _, _, _, _, _, _, _, _, _, _, _, hdisj_x2⟩ :=
          hQ9_struct x2 hx2_Q9
        have ha2_eq : a2 = a0 := hpath_start_a0 a2 b2 c2 ha2L hb2L hc2L (Finset.mem_filter.mp hb2O).2 (Finset.mem_filter.mp hc2O).2
        rw [ha2_eq] at hdisj_x2
        have hsub2 : H4.outNbrs x2 ⊆ (H4.outNbrs v0).erase x2 := fun y hy => by
          have hne : y ≠ x2 := fun h => by subst h; have := (Finset.mem_filter.mp hy).2; rw [H4.irrefl] at this; cases this
          rcases Finset.mem_union.mp (hxsub x2 hx2_O hy) with hy1 | hy2
          · exact Finset.mem_erase.mpr ⟨hne, hy1⟩
          · exact absurd hy2 (Finset.disjoint_left.mp hdisj_x2 hy)
        have hx2_deg3 : 3 ≤ (H4.outNbrs x2).card := (Finset.mem_filter.mp (Finset.mem_filter.mp hx2_Q9).1).2
        have hle2 := Finset.card_le_card hsub2
        rw [Finset.card_erase_of_mem hx2_O] at hle2; omega
      -- Sub-subcase `H3set.card = 9` (`X3.card = 9`, `L2 = S4` of size `4`, `Q9.card ≥ 1`):
      have hq9 : H3set.card = 9 := by omega
      have hQ9_ge1 : 1 ≤ Q9.card := by omega
      have hX3_eq9 : X3.card = 9 := by omega
      have hL2_eq4 : L2.card = 4 := by omega
      have hX3_to_H3 : ∀ i : Fin X4.card, i ∈ H3set ↔ (e4 i).1 ∈ X3 := by
        let X3_img : Finset (Fin X4.card) := Finset.univ.filter fun i => (e4 i).1 ∈ X3
        have hsub : X3_img ⊆ H3set := fun i hi => by
          have hx3 := (Finset.mem_filter.mp hi).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmin3 (e4 i).1).trans ?_⟩
          exact Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X4 then e4.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy4 : y ∈ X4 := hout_step 3 (e4 i).1 hx3 hy; simp only [hy4, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change D.adj (e4 i).1 (e4 (e4.symm ⟨y, hy4⟩)).1 = true
              rw [e4.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha4 : a ∈ X4 := hout_step 3 (e4 i).1 hx3 ha; have hb4 : b ∈ X4 := hout_step 3 (e4 i).1 hx3 hb
              dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e4.symm.injective heq))
        have hcard : X3_img.card = 9 := by
          have : X3.card ≤ X3_img.card := Finset.card_le_card_of_injOn
            (fun x => if hx : x ∈ X4 then e4.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
            (fun x hx3 => by
              have hx4 := hX3_X4 hx3; simp only [hx4, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rw [e4.apply_symm_apply]; exact hx3)
            (fun a ha b hb heq => by
              have ha4 := hX3_X4 ha; have hb4 := hX3_X4 hb
              dsimp only at heq; simp only [ha4, hb4, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e4.symm.injective heq))
          have hle := Finset.card_le_card hsub; omega
        have hEq : X3_img = H3set := Finset.eq_of_subset_of_card_le hsub (by omega)
        intro i; rw [← hEq]; simp [X3_img]
      let S3_img : Finset (Fin X4.card) := Finset.univ.filter fun i => (e4 i).1 ∈ S3
      have hS3_le3 : S3_img.card ≤ 3 := by
        have hcard : S3_img.card ≤ S3.card := Finset.card_le_card_of_injOn (fun i => (e4 i).1)
          (fun i hi => (Finset.mem_filter.mp hi).2) (fun a _ b _ h => e4.injective (Subtype.ext h))
        have : S3.card + X2.card = X3.card := Finset.card_sdiff_add_card_eq_card hX2_X3; omega
      -- No vertex of `X2` sends an arc into `L2` (`S4`)!
      have he_H3_L2_from_S3 : ∀ i ∈ H3set, ∀ w ∈ L2, H4.adj i w = true → i ∈ S3_img := fun i hi w hw hiw => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨(hX3_to_H3 i).mp hi, fun hi2 => ?_⟩⟩
        have hw3 : (e4 w).1 ∈ X3 := hout_step 2 (e4 i).1 hi2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiw⟩)
        exact (Finset.mem_sdiff.mp hw).2 ((hX3_to_H3 w).mpr hw3)
      have hQ9_sub_S3 : Q9 ⊆ S3_img := fun v hv => by
        obtain ⟨a, _, _, haO, _, _, haL, _⟩ := hQ9_struct v hv
        exact he_H3_L2_from_S3 v (Finset.mem_filter.mp hv).1 a haL (Finset.mem_filter.mp haO).2
      -- Every `v ∈ Q9` misses `b, c ∈ L2`, so `|O(v) ∩ L2| ≤ 2`!
      have hQ9_deg_L2 : ∀ v ∈ Q9, (H4.outNbrs v ∩ L2).card ≤ 2 := fun v hv => by
        obtain ⟨_, b, c, _, _, _, _, hbL, hcL, _, hbc, _, hbnv, hcnv, _⟩ := hQ9_struct v hv
        have hsub : H4.outNbrs v ∩ L2 ⊆ L2 \ {b, c} := fun z hz =>
          Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).2, fun hbc' => by
            rcases Finset.mem_insert.mp hbc' with rfl | hc'
            · exact hbnv (Finset.mem_inter.mp hz).1
            · exact hcnv (Finset.mem_singleton.mp hc' ▸ (Finset.mem_inter.mp hz).1)⟩
        have hbc_sub : ({b, c} : Finset (Fin X4.card)) ⊆ L2 := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hc'
          · exact hbL
          · exact Finset.mem_singleton.mp hc' ▸ hcL
        have := Finset.card_sdiff_of_subset hbc_sub
        rw [Finset.card_pair hbc] at this
        exact (Finset.card_le_card hsub).trans (by omega)
      -- Count `e(H3set, L2) ≤ 2 * |Q9| + 4 * (|S3_img| - |Q9|) ≤ 12 - 2 * |Q9|`!
      have he_H3_L2 : ∑ v ∈ H3set, (H4.outNbrs v ∩ L2).card ≤ 12 - 2 * Q9.card := by
        have hzero : ∀ v ∈ H3set, v ∉ S3_img → (H4.outNbrs v ∩ L2).card = 0 := fun v hv hnS3 =>
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
            hnS3 (he_H3_L2_from_S3 v hv w (Finset.mem_inter.mp hw).2 (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2))
        have hS3_sub_H3 : S3_img ⊆ H3set := fun v hv => (hX3_to_H3 v).mpr (Finset.mem_sdiff.mp (Finset.mem_filter.mp hv).2).1
        have hsum_eq : ∑ v ∈ H3set, (H4.outNbrs v ∩ L2).card = ∑ v ∈ S3_img, (H4.outNbrs v ∩ L2).card :=
          (Finset.sum_subset hS3_sub_H3 hzero).symm
        rw [hsum_eq]
        have hdisj : Disjoint Q9 (S3_img \ Q9) := Finset.disjoint_sdiff
        have hu : Q9 ∪ (S3_img \ Q9) = S3_img := Finset.union_sdiff_of_subset hQ9_sub_S3
        rw [← hu, Finset.sum_union hdisj]
        have h1 : ∑ v ∈ Q9, (H4.outNbrs v ∩ L2).card ≤ 2 * Q9.card :=
          (Finset.sum_le_sum fun v hv => hQ9_deg_L2 v hv).trans (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        have h2 : ∑ v ∈ S3_img \ Q9, (H4.outNbrs v ∩ L2).card ≤ 4 * (S3_img \ Q9).card :=
          (Finset.sum_le_sum fun v _ => (Finset.card_le_card Finset.inter_subset_right).trans (by omega : L2.card ≤ 4)).trans
            (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
        have hsplit := Finset.card_sdiff_add_card_eq_card hQ9_sub_S3; omega
      -- Count `e(L2, L2) ≤ 5`: fix `v0 ∈ Q9` with `a0, b0, c0 ∈ L2` having pairwise disjoint out-sets!
      have he_L2_L2 : ∑ w ∈ L2, (H4.outNbrs w ∩ L2).card ≤ 5 := by
        obtain ⟨v0, hv0⟩ := Finset.card_pos.mp (by omega : 0 < Q9.card)
        obtain ⟨a0, b0, c0, _, hb0, hc0, ha0L, hb0L, hc0L, hab0, hbc0, hac0, _, _, hd1, hd2, hd3, _⟩ := hQ9_struct v0 hv0
        have h3_sub : ({a0, b0, c0} : Finset (Fin X4.card)) ⊆ L2 := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | h'
          · exact ha0L
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact hb0L
            · exact Finset.mem_singleton.mp h'' ▸ hc0L
        have hrem_card : (L2 \ {a0, b0, c0}).card = 1 := by
          rw [Finset.card_sdiff_of_subset h3_sub, Finset.card_insert_of_notMem (by simp [hab0, hac0]), Finset.card_pair hbc0]; omega
        obtain ⟨d0, hd0_eq⟩ := Finset.card_eq_one.mp hrem_card
        have hd0L : d0 ∈ L2 := (Finset.mem_sdiff.mp (hd0_eq ▸ Finset.mem_singleton_self d0)).1
        have hd0_not3 : d0 ∉ ({a0, b0, c0} : Finset (Fin X4.card)) := (Finset.mem_sdiff.mp (hd0_eq ▸ Finset.mem_singleton_self d0)).2
        have hu : ({a0, b0, c0} : Finset (Fin X4.card)) ∪ {d0} = L2 := by
          rw [← hd0_eq, Finset.union_sdiff_of_subset h3_sub]
        have hdisj : Disjoint ({a0, b0, c0} : Finset (Fin X4.card)) {d0} := Finset.disjoint_singleton_right.mpr hd0_not3
        rw [← hu, Finset.sum_union hdisj, Finset.sum_singleton,
          Finset.sum_insert (by simp [hab0, hac0]), Finset.sum_pair hbc0]
        -- `O(a0)∩L2`, `O(b0)∩L2`, `O(c0)∩L2` are pairwise disjoint subsets of `L2 \ {a0}` (wait: can `a0 ∈ O(c0)`? No, 3-cycle `a0→b0→c0→a0`!),
        -- so their union lies in `{b0, c0, d0}` of size `3`!
        have ha0_not_Oa : a0 ∉ H4.outNbrs a0 := fun h => by have := (Finset.mem_filter.mp h).2; rw [H4.irrefl] at this; cases this
        have ha0_not_Ob : a0 ∉ H4.outNbrs b0 := fun h => by
          have h1 := (Finset.mem_filter.mp hb0).2; have h2 := (Finset.mem_filter.mp h).2
          rw [H4.antisymm a0 b0 h1] at h2; cases h2
        have ha0_not_Oc : a0 ∉ H4.outNbrs c0 := fun h =>
          hH4_free5 ⟨3, by omega, by omega, a0, ⟨b0, (Finset.mem_filter.mp hb0).2,
            ⟨c0, (Finset.mem_filter.mp hc0).2, ⟨a0, (Finset.mem_filter.mp h).2, rfl⟩⟩⟩⟩
        have hsum3 : (H4.outNbrs a0 ∩ L2).card + (H4.outNbrs b0 ∩ L2).card + (H4.outNbrs c0 ∩ L2).card ≤ 3 := by
          have hd12 : Disjoint (H4.outNbrs a0 ∩ L2) (H4.outNbrs b0 ∩ L2) :=
            Finset.disjoint_left.mpr fun z h1 h2 => Finset.disjoint_left.mp hd1 (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
          have hd123 : Disjoint ((H4.outNbrs a0 ∩ L2) ∪ (H4.outNbrs b0 ∩ L2)) (H4.outNbrs c0 ∩ L2) :=
            Finset.disjoint_left.mpr fun z h1 h2 => by
              rcases Finset.mem_union.mp h1 with ha | hb
              · exact Finset.disjoint_left.mp hd3 (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp h2).1
              · exact Finset.disjoint_left.mp hd2 (Finset.mem_inter.mp hb).1 (Finset.mem_inter.mp h2).1
          have hsub : (H4.outNbrs a0 ∩ L2) ∪ (H4.outNbrs b0 ∩ L2) ∪ (H4.outNbrs c0 ∩ L2) ⊆ L2.erase a0 := fun z hz => by
            simp only [Finset.mem_union, Finset.mem_inter] at hz
            rcases hz with (⟨h1, hL⟩ | ⟨h1, hL⟩) | ⟨h1, hL⟩
            · exact Finset.mem_erase.mpr ⟨fun heq => ha0_not_Oa (heq ▸ h1), hL⟩
            · exact Finset.mem_erase.mpr ⟨fun heq => ha0_not_Ob (heq ▸ h1), hL⟩
            · exact Finset.mem_erase.mpr ⟨fun heq => ha0_not_Oc (heq ▸ h1), hL⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, Finset.card_erase_of_mem ha0L] at hc; omega
        have hd0_le2 : (H4.outNbrs d0 ∩ L2).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq (hL2_deg2 d0 hd0L))
        rw [hu]; omega
      -- Combine: `35 ≤ ∑ d⁺ = ∑_{H3} d⁻ + ∑_{L2} d⁻ ≤ (18 + |Q9|) + (17 - 2|Q9|) = 35 - |Q9|`, contradicting `|Q9| ≥ 1`!
      have hQ9_le3 : Q9.card ≤ 3 := (Finset.card_le_card hQ9_sub_S3).trans hS3_le3
      have hsum_L2_in : ∑ w ∈ L2, (H4.inNbrs w).card ≤ 17 - 2 * Q9.card := by
        have hrew : ∑ w ∈ L2, (H4.inNbrs w).card =
            ∑ v ∈ H3set, (H4.outNbrs v ∩ L2).card + ∑ w ∈ L2, (H4.outNbrs w ∩ L2).card := by
          have h1 : ∀ w ∈ L2, (H4.inNbrs w).card = ∑ v : Fin X4.card, if H4.adj v w = true then 1 else 0 := fun w _ => by
            rw [OrientedDigraph.inNbrs, Finset.card_filter]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          have hdisj : Disjoint H3set L2 := Finset.disjoint_sdiff
          have hu : H3set ∪ L2 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
          rw [← hu, Finset.sum_union hdisj]
          have heq_row : ∀ v : Fin X4.card, (∑ w ∈ L2, if H4.adj v w = true then 1 else 0) = (H4.outNbrs v ∩ L2).card := fun v => by
            rw [← Finset.card_filter]
            congr 1; ext w; simp [OrientedDigraph.outNbrs, Finset.mem_inter, and_comm]
          rw [Finset.sum_congr rfl fun v _ => heq_row v, Finset.sum_congr rfl fun w _ => heq_row w]
        omega
      have hsum_H3_in : ∑ v ∈ H3set, (H4.inNbrs v).card ≤ 18 + Q9.card := by
        have hpt : ∀ v ∈ H3set, (H4.inNbrs v).card ≤ 2 + (if v ∈ Q9 then 1 else 0) := fun v hv => by
          have := hin_ball v; have := hB4_ge9_H3 v hv
          split_ifs with hQ
          · omega
          · have hne9 : (H4.kOutBall 4 v).card ≠ 9 := fun heq => hQ (Finset.mem_filter.mpr ⟨hv, heq⟩); omega
        have hs := Finset.sum_le_sum hpt
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm, ← Finset.card_filter,
          show H3set.filter (fun v => v ∈ Q9) = Q9 by ext x; simp [Q9]] at hs; omega
      have hsum_in_split : ∑ v : Fin X4.card, (H4.inNbrs v).card =
          ∑ v ∈ H3set, (H4.inNbrs v).card + ∑ w ∈ L2, (H4.inNbrs w).card := by
        have hdisj : Disjoint H3set L2 := Finset.disjoint_sdiff
        have hu : H3set ∪ L2 = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        rw [← hu, Finset.sum_union hdisj]
      omega
    -- Case `S5.card = 2`, `|X4| = 12`:
    have hs5_2 : S5.card = 2 := by omega
    have hX4_12 : X4.card = 12 := by omega
    have hX3_add : S4.card + X3.card = X4.card := Finset.card_sdiff_add_card_eq_card hX3_X4
    -- Split on `S4.card ∈ {0, 1, 2, 3}` (`|X3| ∈ {12, 11, 10, 9}`):
    by_cases hs4_0 : S4.card = 0
    · let e3 : Fin X3.card ≃ X3 := X3.equivFin.symm
      let H3 : OrientedDigraph X3.card := inducedDigraph D (fun i => (e3 i).1)
      have hH3_m3 : ∀ i : Fin X3.card, 3 ≤ (H3.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e3 i).1 ⊆ X3 := fun y hy => by
          have hy4 := hout_step 3 (e3 i).1 (e3 i).2 hy
          by_contra hn3; have : y ∈ S4 := Finset.mem_sdiff.mpr ⟨hy4, hn3⟩
          rw [Finset.card_eq_zero.mp hs4_0] at this; exact Finset.notMem_empty y this
        exact (hmin3 (e3 i).1).trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else i)
          (fun y hy => by
            have hy3 := hsub hy; simp only [hy3, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (e3 i).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
            rw [e3.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
          (fun a ha b hb heq => by
            have ha3 := hsub ha; have hb3 := hsub hb
            dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e3.symm.injective heq)))
      have := hmin3_ge16 H3 (by omega) (inducedDigraph_not_hasDirectedCycleLe D _ hfree5) hH3_m3; omega
    by_cases hs4_1 : S4.card = 1
    · have hX3_11 : X3.card = 11 := by omega
      let e3 : Fin X3.card ≃ X3 := X3.equivFin.symm
      let H3 : OrientedDigraph X3.card := inducedDigraph D (fun i => (e3 i).1)
      have hH3_free5 : ¬H3.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe D _ hfree5
      have hH3_free4 : ¬H3.hasDirectedCycleLe 4 := fun ⟨t, h1, h2, x, hw⟩ => hH3_free5 ⟨t, h1, by omega, x, hw⟩
      have hH3_min2 : ∀ i : Fin X3.card, 2 ≤ (H3.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e3 i).1 \ S4 ⊆ X3 := fun y hy => by
          obtain ⟨hyO, hyn4⟩ := Finset.mem_sdiff.mp hy
          by_contra hn3; exact hyn4 (Finset.mem_sdiff.mpr ⟨hout_step 3 (e3 i).1 (e3 i).2 hyO, hn3⟩)
        have hdiff : 2 ≤ (D.outNbrs (e3 i).1 \ S4).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNbrs (e3 i).1) S4
          have hle := Finset.card_le_card (Finset.inter_subset_right : D.outNbrs (e3 i).1 ∩ S4 ⊆ S4)
          have := hmin3 (e3 i).1; omega
        exact hdiff.trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else i)
          (fun y hy => by
            have hy3 := hsub hy; simp only [hy3, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change D.adj (e3 i).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
            rw [e3.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
          (fun a ha b hb heq => by
            have ha3 := hsub ha; have hb3 := hsub hb
            dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e3.symm.injective heq)))
      let H3_hi := Finset.univ.filter fun i : Fin X3.card => 3 ≤ (H3.outNbrs i).card
      have hhi_ge6 : X2.card ≤ H3_hi.card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X3 then e3.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
          (fun x hx2 => by
            have hx3 := hX2_X3 hx2; simp only [hx3, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmin3 x).trans ?_⟩
            exact Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else ⟨0, by omega⟩)
              (fun y hy => by
                have hy3 : y ∈ X3 := hout_step 2 x hx2 hy; simp only [hy3, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                change D.adj (e3 (e3.symm ⟨x, hx3⟩)).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
                rw [e3.apply_symm_apply, e3.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
              (fun a ha b hb heq => by
                have ha3 : a ∈ X3 := hout_step 2 x hx2 ha; have hb3 : b ∈ X3 := hout_step 2 x hx2 hb
                dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
                exact congrArg Subtype.val (e3.symm.injective heq)))
          (fun a ha b hb heq => by
            have ha3 := hX2_X3 ha; have hb3 := hX2_X3 hb
            dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e3.symm.injective heq))
      have hin_le2 : ∀ v : Fin X3.card, (H3.inNbrs v).card ≤ 2 := fun v => by
        have hB4 := deltaOutGe2_allM_kOutBall_ge_twoM 4 (by omega) H3 hH3_free4 hH3_min2 v
        have hdisj : Disjoint (H3.inNbrs v) (H3.kOutBall 4 v) := Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨t, ht1, ht4, hw⟩ := (H3.cumBall_eq_true_iff 4 v x).mp (Finset.mem_filter.mp h2).2
          exact hH3_free5 ⟨t + 1, by omega, by omega, v, m41_hasWalk_snoc H3 t v x v hw (Finset.mem_filter.mp h1).2⟩
        have hv_not : v ∉ H3.inNbrs v ∪ H3.kOutBall 4 v := fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; rw [H3.irrefl] at this; cases this
          · obtain ⟨t, ht1, ht4, hw⟩ := (H3.cumBall_eq_true_iff 4 v v).mp (Finset.mem_filter.mp h2).2
            exact hH3_free5 ⟨t, ht1, by omega, v, hw⟩
        have hc := Finset.card_le_univ (insert v (H3.inNbrs v ∪ H3.kOutBall 4 v))
        rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc; omega
      have hsum_eq : ∑ v : Fin X3.card, (H3.outNbrs v).card = ∑ v : Fin X3.card, (H3.inNbrs v).card := by
        simp_rw [OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.card_filter]; exact Finset.sum_comm
      have hlb : 2 * X3.card + H3_hi.card ≤ ∑ v : Fin X3.card, (H3.outNbrs v).card := by
        have hs := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
          (show 2 + (if v ∈ H3_hi then 1 else 0) ≤ (H3.outNbrs v).card by
            split_ifs with h
            · exact (Finset.mem_filter.mp h).2
            · exact hH3_min2 v)
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
          ← Finset.card_filter, show Finset.univ.filter (fun v => v ∈ H3_hi) = H3_hi by ext x; simp] at hs; exact hs
      have hub : ∑ v : Fin X3.card, (H3.inNbrs v).card ≤ 2 * X3.card :=
        (Finset.sum_le_sum fun v _ => hin_le2 v).trans (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
      omega
    by_cases hs4_2 : S4.card = 2
    · -- `|X3| = 10`, directly contradicting `tenVertex_qfree5_deg3_le5` (`6 ≤ |X2| ≤ |H_3(D[X3])| ≤ 5`)!
      have hX3_10 : X3.card = 10 := by omega
      let e3 : Fin 10 ≃ X3 := (Fin.castOrderIso hX3_10.symm).toEquiv.trans X3.equivFin.symm
      let H10 : OrientedDigraph 10 := inducedDigraph D (fun i => (e3 i).1)
      have hH10_min1 : ∀ i : Fin 10, 1 ≤ (H10.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e3 i).1 \ S4 ⊆ X3 := fun y hy => by
          obtain ⟨hyO, hyn4⟩ := Finset.mem_sdiff.mp hy
          by_contra hn3; exact hyn4 (Finset.mem_sdiff.mpr ⟨hout_step 3 (e3 i).1 (e3 i).2 hyO, hn3⟩)
        have hdiff : 1 ≤ (D.outNbrs (e3 i).1 \ S4).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNbrs (e3 i).1) S4
          have hle := Finset.card_le_card (Finset.inter_subset_right : D.outNbrs (e3 i).1 ∩ S4 ⊆ S4)
          have := hmin3 (e3 i).1; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNbrs (e3 i).1 \ S4).card)
        have hy3 := hsub hy
        refine Finset.card_pos.mpr ⟨e3.symm ⟨y, hy3⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change D.adj (e3 i).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
        rw [e3.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      have hle5 := tenVertex_qfree5_deg3_le5 H10 (inducedDigraph_not_hasDirectedCycleLe D _ hfree5) hH10_min1
      have hge6 : X2.card ≤ (Finset.univ.filter fun i : Fin 10 => 3 ≤ (H10.outNbrs i).card).card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X3 then e3.symm ⟨x, hx⟩ else 0)
          (fun x hx2 => by
            have hx3 := hX2_X3 hx2; simp only [hx3, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmin3 x).trans ?_⟩
            exact Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X3 then e3.symm ⟨y, hy⟩ else 0)
              (fun y hy => by
                have hy3 : y ∈ X3 := hout_step 2 x hx2 hy; simp only [hy3, ↓reduceDIte]
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                change D.adj (e3 (e3.symm ⟨x, hx3⟩)).1 (e3 (e3.symm ⟨y, hy3⟩)).1 = true
                rw [e3.apply_symm_apply, e3.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
              (fun a ha b hb heq => by
                have ha3 : a ∈ X3 := hout_step 2 x hx2 ha; have hb3 : b ∈ X3 := hout_step 2 x hx2 hb
                dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
                exact congrArg Subtype.val (e3.symm.injective heq)))
          (fun a ha b hb heq => by
            have ha3 := hX2_X3 ha; have hb3 := hX2_X3 hb
            dsimp only at heq; simp only [ha3, hb3, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e3.symm.injective heq))
      omega
    -- Final case: `S4.card = 3`, `|X3| = 9` (`|X2| ∈ {6, 7, 8, 9}`)!
    have hs4_3 : S4.card = 3 := by omega
    have hX3_9 : X3.card = 9 := by omega
    have hX2_add : S3.card + X2.card = X3.card := Finset.card_sdiff_add_card_eq_card hX2_X3
    have hX2_eq6 : X2.card = 6 := by
      by_contra hne6
      let e2 : Fin X2.card ≃ X2 := X2.equivFin.symm
      let H2 : OrientedDigraph X2.card := inducedDigraph D (fun i => (e2 i).1)
      have hH2_free5 : ¬H2.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe D _ hfree5
      by_cases hs3_0 : S3.card = 0
      · have hH2_m3 : ∀ i : Fin X2.card, 3 ≤ (H2.outNbrs i).card := fun i => by
          have hsub : D.outNbrs (e2 i).1 ⊆ X2 := fun y hy => by
            have hy3 := hout_step 2 (e2 i).1 (e2 i).2 hy
            by_contra hn2; have : y ∈ S3 := Finset.mem_sdiff.mpr ⟨hy3, hn2⟩
            rw [Finset.card_eq_zero.mp hs3_0] at this; exact Finset.notMem_empty y this
          exact (hmin3 (e2 i).1).trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X2 then e2.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy2 := hsub hy; simp only [hy2, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change D.adj (e2 i).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
              rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha2 := hsub ha; have hb2 := hsub hb
              dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e2.symm.injective heq)))
        have := hmin3_ge16 H2 (by omega) hH2_free5 hH2_m3; omega
      by_cases hs3_1 : S3.card = 1
      · have hH2_m2 : ∀ i : Fin X2.card, 2 ≤ (H2.outNbrs i).card := fun i => by
          have hsub : D.outNbrs (e2 i).1 \ S3 ⊆ X2 := fun y hy => by
            obtain ⟨hyO, hyn3⟩ := Finset.mem_sdiff.mp hy
            by_contra hn2; exact hyn3 (Finset.mem_sdiff.mpr ⟨hout_step 2 (e2 i).1 (e2 i).2 hyO, hn2⟩)
          have hdiff : 2 ≤ (D.outNbrs (e2 i).1 \ S3).card := by
            have := Finset.card_sdiff_add_card_inter (D.outNbrs (e2 i).1) S3
            have hle := Finset.card_le_card (Finset.inter_subset_right : D.outNbrs (e2 i).1 ∩ S3 ⊆ S3)
            have := hmin3 (e2 i).1; omega
          exact hdiff.trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X2 then e2.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy2 := hsub hy; simp only [hy2, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change D.adj (e2 i).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
              rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2)
            (fun a ha b hb heq => by
              have ha2 := hsub ha; have hb2 := hsub hb
              dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e2.symm.injective heq)))
        have := minOutDeg_ge2_CH_via_twoE (by omega : 0 < X2.card) (by omega : 2 ≤ 5) H2 hH2_free5 hH2_m2; omega
      -- `S3.card = 2`, `X2.card = 7`: `δ⁺(H2) ≥ 1`, shortest cycle `L ≥ 6`, `r ≤ 1`, `|High| ≤ 2 < 3 ≤ |S1|`!
      have hs3_2 : S3.card = 2 := by omega
      have hX2_7 : X2.card = 7 := by omega
      have hH2_m1 : ∀ i : Fin X2.card, 1 ≤ (H2.outNbrs i).card := fun i => by
        have hsub : D.outNbrs (e2 i).1 \ S3 ⊆ X2 := fun y hy => by
          obtain ⟨hyO, hyn3⟩ := Finset.mem_sdiff.mp hy
          by_contra hn2; exact hyn3 (Finset.mem_sdiff.mpr ⟨hout_step 2 (e2 i).1 (e2 i).2 hyO, hn2⟩)
        have hdiff : 1 ≤ (D.outNbrs (e2 i).1 \ S3).card := by
          have := Finset.card_sdiff_add_card_inter (D.outNbrs (e2 i).1) S3
          have hle := Finset.card_le_card (Finset.inter_subset_right : D.outNbrs (e2 i).1 ∩ S3 ⊆ S3)
          have := hmin3 (e2 i).1; omega
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (D.outNbrs (e2 i).1 \ S3).card)
        have hy2 := hsub hy
        refine Finset.card_pos.mpr ⟨e2.symm ⟨y, hy2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        change D.adj (e2 i).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
        rw [e2.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      obtain ⟨L, hL3, c, hc_inj, hc_adj, hLfree⟩ := exists_shortest_directedCycle (by omega : 0 < X2.card) H2 hH2_m1
      have hL6 : 6 ≤ L := by
        by_contra hlt
        have hw := cycle_walk_mod (by omega : 0 < L) H2 c hc_adj L ⟨0, by omega⟩
        have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
        rw [h0] at hw; exact hH2_free5 ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
      have hE_card : (Finset.univ \ Finset.univ.image c).card = X2.card - L := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hc_inj]
        simp
      have h2E := universal_twoE_high_vertex (by omega) H2 hH2_m1 c hc_inj hc_adj hLfree (by omega)
      have hHigh_ge3 : S1.card ≤ (Finset.univ.filter fun i : Fin X2.card => 2 ≤ (H2.outNbrs i).card).card := by
        refine Finset.card_le_card_of_injOn (fun x => if hx : x ∈ X2 then e2.symm ⟨x, hx⟩ else ⟨0, by omega⟩)
          (fun x hx1 => by
            have hx2 := hS1_X2 hx1; simp only [hx2, ↓reduceDIte]
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hsub : D.outNbrs x ⊆ X2 := fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, by omega, ⟨x, (Finset.mem_filter.mp hx1).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
            have hinj : (D.outNbrs x).card ≤ (H2.outNbrs (e2.symm ⟨x, hx2⟩)).card :=
              Finset.card_le_card_of_injOn (fun y => if hy : y ∈ X2 then e2.symm ⟨y, hy⟩ else ⟨0, by omega⟩)
                (fun y hy => by
                  have hy2 := hsub hy; simp only [hy2, ↓reduceDIte]
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  change D.adj (e2 (e2.symm ⟨x, hx2⟩)).1 (e2 (e2.symm ⟨y, hy2⟩)).1 = true
                  rw [e2.apply_symm_apply, e2.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
                (fun a ha b hb heq => by
                  have ha2 := hsub ha; have hb2 := hsub hb
                  dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
                  exact congrArg Subtype.val (e2.symm.injective heq))
            have := hmin3 x; omega)
          (fun a ha b hb heq => by
            have ha2 := hS1_X2 ha; have hb2 := hS1_X2 hb
            dsimp only at heq; simp only [ha2, hb2, ↓reduceDIte] at heq
            exact congrArg Subtype.val (e2.symm.injective heq))
      have := hmin3 u; dsimp only [S1] at *; omega
    -- Exact profile `(s1, s2, s3, s4, s5) = (3, 3, 3, 3, 2)` — run the 4-layer sink cascade!
    have hS3_eq3 : S3.card = 3 := by omega
    have hS1_eq3 : S1.card = 3 := by
      have hc12 : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_X2
      have hS1_le : S1.card ≤ 6 := Finset.card_le_card hS1_X2 |>.trans (by omega)
      by_contra hne3
      by_cases hS1_6 : S1.card = 6
      · have hS1_eq : S1 = X2 := Finset.eq_of_subset_of_card_le hS1_X2 (by omega)
        -- Every `x ∈ S1` has `D.outNbrs x ⊆ X2 = S1`, giving `δ⁺(D[S1]) ≥ 3` and `16 ≤ 6`, impossible!
        let e1 : Fin S1.card ≃ S1 := S1.equivFin.symm
        let H1 : OrientedDigraph S1.card := inducedDigraph D (fun i => (e1 i).1)
        have hH1_m3 : ∀ i : Fin S1.card, 3 ≤ (H1.outNbrs i).card := fun i => by
          have hsub : D.outNbrs (e1 i).1 ⊆ S1 := fun y hy => hS1_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, by omega, ⟨(e1 i).1, (Finset.mem_filter.mp (e1 i).2).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
          exact (hmin3 (e1 i).1).trans (Finset.card_le_card_of_injOn (fun y => if hy : y ∈ S1 then e1.symm ⟨y, hy⟩ else i)
            (fun y hy => by
              have hy1 := hsub hy; simp only [hy1, ↓reduceDIte]
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              change D.adj (e1 i).1 (e1 (e1.symm ⟨y, hy1⟩)).1 = true
              rw [e1.apply_symm_apply]; exact (Finset.mem_filter.mp hy).2)
            (fun a ha b hb heq => by
              have ha1 := hsub ha; have hb1 := hsub hb
              dsimp only at heq; simp only [ha1, hb1, ↓reduceDIte] at heq
              exact congrArg Subtype.val (e1.symm.injective heq)))
        have := hmin3_ge16 H1 (by omega) (inducedDigraph_not_hasDirectedCycleLe D _ hfree5) hH1_m3; omega
      · have hdag := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S1.card < 6)
        obtain ⟨s, hs, hsink⟩ := hdag S1 (Finset.Subset.refl S1) (Finset.card_pos.mp (by have := hmin3 u; dsimp only [S1]; omega))
        have hsub : D.outNbrs s ⊆ S2 := fun y hy => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, by omega, ⟨s, (Finset.mem_filter.mp hs).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩,
          fun hy1 => by have := (Finset.mem_filter.mp hy).2; rw [hsink y hy1] at this; cases this⟩
        have := (hmin3 s).trans (Finset.card_le_card hsub); have := hmin3 u; dsimp only [S1] at *; omega
    have hS2_eq3 : S2.card = 3 := by have : S2.card + S1.card = X2.card := Finset.card_sdiff_add_card_eq_card hS1_X2; omega
    -- Helper: in ANY 3v DAG `A`, every vertex reaches some sink of `A` in `≤ 2` steps, AND at least 2 vertices reach some sink in `≤ 1` step!
    have h3dag_reach : ∀ (A : Finset (Fin n)), A.card = 3 →
        (∀ x ∈ A, ∃ s ∈ A, (∀ z ∈ A, D.adj s z = false) ∧ ∃ p, p ≤ 2 ∧ D.hasWalk p x s) ∧
        (Finset.filter (fun x => ∃ s ∈ A, (∀ z ∈ A, D.adj s z = false) ∧ (x = s ∨ D.adj x s = true)) A).card ≥ 2 := fun A hA3 => by
      have hdag := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : A.card < 6)
      obtain ⟨t, ht_inj, ht_img, ht_ord⟩ := m41_dag_revTopOrder D 3 A hA3 hdag
      have ht_mem : ∀ i : Fin 3, t i ∈ A := fun i => ht_img ▸ Finset.mem_image_of_mem t (Finset.mem_univ i)
      have hs0 : ∀ z ∈ A, D.adj (t 0) z = false := fun z hz => by
        rw [← ht_img] at hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
        by_contra h; have := ht_ord 0 j (Bool.eq_true_of_not_eq_false h); omega
      have hreach_i : ∀ i : Fin 3, ∃ s ∈ A, (∀ z ∈ A, D.adj s z = false) ∧ ∃ p, p ≤ i.val ∧ D.hasWalk p (t i) s := by
        intro i; fin_cases i
        · exact ⟨t 0, ht_mem 0, hs0, 0, le_rfl, rfl⟩
        · by_cases h10 : D.adj (t 1) (t 0) = true
          · exact ⟨t 0, ht_mem 0, hs0, 1, le_rfl, ⟨t 0, h10, rfl⟩⟩
          · refine ⟨t 1, ht_mem 1, fun z hz => ?_, 0, by omega, rfl⟩
            rw [← ht_img] at hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
            by_contra h; have hj := ht_ord 1 j (Bool.eq_true_of_not_eq_false h)
            have hj0 : j = 0 := Fin.ext (by omega)
            exact h10 (hj0 ▸ Bool.eq_true_of_not_eq_false h)
        · by_cases h20 : D.adj (t 2) (t 0) = true
          · exact ⟨t 0, ht_mem 0, hs0, 1, by dsimp only; omega, ⟨t 0, h20, rfl⟩⟩
          · by_cases h21 : D.adj (t 2) (t 1) = true
            · by_cases h10 : D.adj (t 1) (t 0) = true
              · exact ⟨t 0, ht_mem 0, hs0, 2, le_rfl, ⟨t 1, h21, ⟨t 0, h10, rfl⟩⟩⟩
              · refine ⟨t 1, ht_mem 1, fun z hz => ?_, 1, by dsimp only; omega, ⟨t 1, h21, rfl⟩⟩
                rw [← ht_img] at hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
                by_contra h; have hj := ht_ord 1 j (Bool.eq_true_of_not_eq_false h)
                have hj0 : j = 0 := Fin.ext (by omega)
                exact h10 (hj0 ▸ Bool.eq_true_of_not_eq_false h)
            · refine ⟨t 2, ht_mem 2, fun z hz => ?_, 0, by dsimp only; omega, rfl⟩
              rw [← ht_img] at hz; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
              by_contra h; have hj := ht_ord 2 j (Bool.eq_true_of_not_eq_false h)
              fin_cases j
              · exact h20 (Bool.eq_true_of_not_eq_false h)
              · exact h21 (Bool.eq_true_of_not_eq_false h)
              · dsimp only at hj; omega
      refine ⟨fun x hx => ?_, ?_⟩
      · rw [← ht_img] at hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨s, hs, hsk, p, hp, hw⟩ := hreach_i i
        exact ⟨s, hs, hsk, p, by omega, hw⟩
      · have hsub : ({t 0, t 1} : Finset (Fin n)) ⊆
            Finset.filter (fun x => ∃ s ∈ A, (∀ z ∈ A, D.adj s z = false) ∧ (x = s ∨ D.adj x s = true)) A := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | h1
          · exact Finset.mem_filter.mpr ⟨ht_mem 0, t 0, ht_mem 0, hs0, Or.inl rfl⟩
          · rw [Finset.mem_singleton.mp h1]
            obtain ⟨s, hs, hsk, p, hp, hw⟩ := hreach_i 1
            refine Finset.mem_filter.mpr ⟨ht_mem 1, s, hs, hsk, ?_⟩
            rcases p with _ | p
            · exact Or.inl hw
            · have hp0 : p = 0 := by omega
              subst hp0; obtain ⟨y, h1y, hys⟩ := hw; change y = s at hys; exact Or.inr (hys ▸ h1y)
        exact (by rw [Finset.card_pair (fun h => absurd (ht_inj h) (by decide))] : 2 ≤ ({t 0, t 1} : Finset (Fin n)).card).trans
          (Finset.card_le_card hsub)
    -- Step 1: Every sink of `S1` dominates `S2`; hence `e(S2, S1) = 0`!
    have hS1_sink_dom : ∀ a ∈ S1, (∀ z ∈ S1, D.adj a z = false) → D.outNbrs a = S2 := fun a ha hsk => by
      have hsub : D.outNbrs a ⊆ S2 := fun y hy => Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_eq_true_iff 2 u y).mpr ⟨2, by omega, by omega, ⟨a, (Finset.mem_filter.mp ha).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩,
        fun hy1 => by have := (Finset.mem_filter.mp hy).2; rw [hsk y hy1] at this; cases this⟩
      exact Finset.eq_of_subset_of_card_le hsub (by have := hmin3 a; omega)
    have he_S2_S1 : ∀ y ∈ S2, ∀ x ∈ S1, D.adj y x = false := fun y hy x hx => by
      by_contra h
      obtain ⟨a, ha, hask, p, hp, hw⟩ := (h3dag_reach S1 hS1_eq3).1 x hx
      have hay : D.adj a y = true := m41_adj_of_mem_outNbrs ((hS1_sink_dom a ha hask).symm ▸ hy)
      exact hfree5 ⟨p + 2, by omega, by omega, x,
        m41_hasWalk_snoc D (p + 1) x y x (m41_hasWalk_snoc D p x a y hw hay) (Bool.eq_true_of_not_eq_false h)⟩
    -- Step 2: Every sink of `S2` dominates `S3`; hence `e(S3, S2) = 0` and `e(S3, S1) = 0`!
    have hS2_sink_dom : ∀ b ∈ S2, (∀ z ∈ S2, D.adj b z = false) → D.outNbrs b = S3 := fun b hb hsk => by
      have hsub : D.outNbrs b ⊆ S3 := fun z hz => Finset.mem_sdiff.mpr ⟨hout_step 2 b (Finset.mem_sdiff.mp hb).1 hz,
        fun hz2 => by
          by_cases hz1 : z ∈ S1
          · have := (Finset.mem_filter.mp hz).2; rw [he_S2_S1 b hb z hz1] at this; cases this
          · have := (Finset.mem_filter.mp hz).2; rw [hsk z (Finset.mem_sdiff.mpr ⟨hz2, hz1⟩)] at this; cases this⟩
      exact Finset.eq_of_subset_of_card_le hsub (by have := hmin3 b; omega)
    have he_S3_S2 : ∀ z ∈ S3, ∀ y ∈ S2, D.adj z y = false := fun z hz y hy => by
      by_contra h
      obtain ⟨b, hb, hbsk, p, hp, hw⟩ := (h3dag_reach S2 hS2_eq3).1 y hy
      have hbz : D.adj b z = true := m41_adj_of_mem_outNbrs ((hS2_sink_dom b hb hbsk).symm ▸ hz)
      exact hfree5 ⟨p + 2, by omega, by omega, y,
        m41_hasWalk_snoc D (p + 1) y z y (m41_hasWalk_snoc D p y b z hw hbz) (Bool.eq_true_of_not_eq_false h)⟩
    have he_S3_S1 : ∀ z ∈ S3, ∀ x ∈ S1, D.adj z x = false := fun z hz x hx => by
      by_contra h
      obtain ⟨a, ha, hask, p, hp, hw⟩ := (h3dag_reach S1 hS1_eq3).1 x hx
      obtain ⟨b, hb, hbsk⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S2.card < 6)
        S2 (Finset.Subset.refl S2) (Finset.card_pos.mp (by omega))
      have hab : D.adj a b = true := m41_adj_of_mem_outNbrs ((hS1_sink_dom a ha hask).symm ▸ hb)
      have hbz : D.adj b z = true := m41_adj_of_mem_outNbrs ((hS2_sink_dom b hb hbsk).symm ▸ hz)
      exact hfree5 ⟨p + 3, by omega, by omega, x,
        m41_hasWalk_snoc D (p + 2) x z x
          (m41_hasWalk_snoc D (p + 1) x b z (m41_hasWalk_snoc D p x a b hw hab) hbz) (Bool.eq_true_of_not_eq_false h)⟩
    -- Step 3: Every sink of `S3` dominates `S4`; hence `e(S4, S3) = 0`, `e(S4, S2) = 0`, AND `e(S4, S1) = 0`!
    have hS3_sink_dom : ∀ c ∈ S3, (∀ z ∈ S3, D.adj c z = false) → D.outNbrs c = S4 := fun c hc hsk => by
      have hsub : D.outNbrs c ⊆ S4 := fun w hw => Finset.mem_sdiff.mpr ⟨hout_step 3 c (Finset.mem_sdiff.mp hc).1 hw,
        fun hw3 => by
          by_cases hw1 : w ∈ S1
          · have := (Finset.mem_filter.mp hw).2; rw [he_S3_S1 c hc w hw1] at this; cases this
          · by_cases hw2 : w ∈ X2
            · have := (Finset.mem_filter.mp hw).2; rw [he_S3_S2 c hc w (Finset.mem_sdiff.mpr ⟨hw2, hw1⟩)] at this; cases this
            · have := (Finset.mem_filter.mp hw).2; rw [hsk w (Finset.mem_sdiff.mpr ⟨hw3, hw2⟩)] at this; cases this⟩
      exact Finset.eq_of_subset_of_card_le hsub (by have := hmin3 c; omega)
    have he_S4_S3 : ∀ w ∈ S4, ∀ z ∈ S3, D.adj w z = false := fun w hw z hz => by
      by_contra h
      obtain ⟨c, hc, hcsk, p, hp, hwk⟩ := (h3dag_reach S3 hS3_eq3).1 z hz
      have hcw : D.adj c w = true := m41_adj_of_mem_outNbrs ((hS3_sink_dom c hc hcsk).symm ▸ hw)
      exact hfree5 ⟨p + 2, by omega, by omega, z,
        m41_hasWalk_snoc D (p + 1) z w z (m41_hasWalk_snoc D p z c w hwk hcw) (Bool.eq_true_of_not_eq_false h)⟩
    have he_S4_S2 : ∀ w ∈ S4, ∀ y ∈ S2, D.adj w y = false := fun w hw y hy => by
      by_contra h
      obtain ⟨b, hb, hbsk, p, hp, hwk⟩ := (h3dag_reach S2 hS2_eq3).1 y hy
      obtain ⟨c, hc, hcsk⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S3.card < 6)
        S3 (Finset.Subset.refl S3) (Finset.card_pos.mp (by omega))
      have hbc : D.adj b c = true := m41_adj_of_mem_outNbrs ((hS2_sink_dom b hb hbsk).symm ▸ hc)
      have hcw : D.adj c w = true := m41_adj_of_mem_outNbrs ((hS3_sink_dom c hc hcsk).symm ▸ hw)
      exact hfree5 ⟨p + 3, by omega, by omega, y,
        m41_hasWalk_snoc D (p + 2) y w y
          (m41_hasWalk_snoc D (p + 1) y c w (m41_hasWalk_snoc D p y b c hwk hbc) hcw) (Bool.eq_true_of_not_eq_false h)⟩
    have he_S4_S1 : ∀ w ∈ S4, ∀ x ∈ S1, D.adj w x = false := fun w hw x hx => by
      by_contra h
      obtain ⟨c, hc, hcsk⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S3.card < 6)
        S3 (Finset.Subset.refl S3) (Finset.card_pos.mp (by omega))
      have hcw : D.adj c w = true := m41_adj_of_mem_outNbrs ((hS3_sink_dom c hc hcsk).symm ▸ hw)
      by_cases hdist1 : ∃ a ∈ S1, (∀ z ∈ S1, D.adj a z = false) ∧ ∃ p, p ≤ 1 ∧ D.hasWalk p x a
      · obtain ⟨a, ha, hask, p, hp, hwk⟩ := hdist1
        obtain ⟨b, hb, hbsk⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S2.card < 6)
          S2 (Finset.Subset.refl S2) (Finset.card_pos.mp (by omega))
        have hab : D.adj a b = true := m41_adj_of_mem_outNbrs ((hS1_sink_dom a ha hask).symm ▸ hb)
        have hbc : D.adj b c = true := m41_adj_of_mem_outNbrs ((hS2_sink_dom b hb hbsk).symm ▸ hc)
        exact hfree5 ⟨p + 4, by omega, by omega, x,
          m41_hasWalk_snoc D (p + 3) x w x
            (m41_hasWalk_snoc D (p + 2) x c w (m41_hasWalk_snoc D (p + 1) x b c (m41_hasWalk_snoc D p x a b hwk hab) hbc) hcw)
            (Bool.eq_true_of_not_eq_false h)⟩
      · obtain ⟨a, ha, hask⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S1.card < 6)
          S1 (Finset.Subset.refl S1) (Finset.card_pos.mp (by omega))
        have hxa_ne : x ≠ a := fun heq => hdist1 ⟨a, ha, hask, 0, by omega, heq⟩
        have hxa_f : D.adj x a = false := by
          by_contra h1; exact hdist1 ⟨a, ha, hask, 1, le_rfl, ⟨a, Bool.eq_true_of_not_eq_false h1, rfl⟩⟩
        have hS1_out_le1 : (D.outNbrs x ∩ S1).card ≤ 1 := by
          have hsub : D.outNbrs x ∩ S1 ⊆ (S1.erase x).erase a := fun z hz => by
            have hzO := (Finset.mem_inter.mp hz).1; have hz1 := (Finset.mem_inter.mp hz).2
            have hne_a : z ≠ a := fun heq => by subst heq; have := (Finset.mem_filter.mp hzO).2; rw [hxa_f] at this; cases this
            have hne_x : z ≠ x := fun heq => by subst heq; have := (Finset.mem_filter.mp hzO).2; rw [D.irrefl] at this; cases this
            exact Finset.mem_erase.mpr ⟨hne_a, Finset.mem_erase.mpr ⟨hne_x, hz1⟩⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxa_ne.symm, ha⟩), Finset.card_erase_of_mem hx] at hc; omega
        have hS2_out_ge2 : 2 ≤ (D.outNbrs x ∩ S2).card := by
          have hsub : D.outNbrs x ⊆ (D.outNbrs x ∩ S1) ∪ (D.outNbrs x ∩ S2) := fun z hz => by
            have hz2 : z ∈ X2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (D.cumBall_eq_true_iff 2 u z).mpr ⟨2, by omega, by omega, ⟨x, (Finset.mem_filter.mp hx).2, ⟨z, (Finset.mem_filter.mp hz).2, rfl⟩⟩⟩⟩
            by_cases hz1 : z ∈ S1
            · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hz1⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, Finset.mem_sdiff.mpr ⟨hz2, hz1⟩⟩)
          have := (hmin3 x).trans ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)); omega
        let GoodS2 := S2.filter fun y => ∃ b' ∈ S2, (∀ z ∈ S2, D.adj b' z = false) ∧ (y = b' ∨ D.adj y b' = true)
        have hGood2 : 2 ≤ GoodS2.card := (h3dag_reach S2 hS2_eq3).2
        have hinter_ne : ((D.outNbrs x ∩ S2) ∩ GoodS2).Nonempty := by
          by_contra hem
          have hdisj : Disjoint (D.outNbrs x ∩ S2) GoodS2 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
          have hsub : (D.outNbrs x ∩ S2) ∪ GoodS2 ⊆ S2 := Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
          have := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj] at this; omega
        obtain ⟨y, hy⟩ := hinter_ne
        have hxy : D.adj x y = true := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy).1).1).2
        obtain ⟨b', hb', hb'sk, hor⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2
        have hb'c : D.adj b' c = true := m41_adj_of_mem_outNbrs ((hS2_sink_dom b' hb' hb'sk).symm ▸ hc)
        rcases hor with rfl | hyb'
        · exact hfree5 ⟨4, by omega, by omega, x, ⟨y, hxy, ⟨c, hb'c, ⟨w, hcw, ⟨x, Bool.eq_true_of_not_eq_false h, rfl⟩⟩⟩⟩⟩
        · exact hfree5 ⟨5, by omega, by omega, x, ⟨y, hxy, ⟨b', hyb', ⟨c, hb'c, ⟨w, hcw, ⟨x, Bool.eq_true_of_not_eq_false h, rfl⟩⟩⟩⟩⟩⟩
    -- Step 4: Any sink `d*` of the 3v DAG `S4` sends all `≥ 3` out-arcs into `S5`, contradicting `S5.card = 2`!
    obtain ⟨dStar, hdS4, hd_sink⟩ := m41_subset_dag_of_card_lt_girth (L := 6) D hfree5 (by omega : S4.card < 6)
      S4 (Finset.Subset.refl S4) (Finset.card_pos.mp (by omega))
    have hd_to_S5 : D.outNbrs dStar ⊆ S5 := fun z hz => Finset.mem_sdiff.mpr ⟨hout_step 4 dStar (Finset.mem_sdiff.mp hdS4).1 hz,
      fun hz4 => by
        by_cases hz1 : z ∈ S1
        · have := (Finset.mem_filter.mp hz).2; rw [he_S4_S1 dStar hdS4 z hz1] at this; cases this
        · by_cases hz2 : z ∈ X2
          · have := (Finset.mem_filter.mp hz).2; rw [he_S4_S2 dStar hdS4 z (Finset.mem_sdiff.mpr ⟨hz2, hz1⟩)] at this; cases this
          · by_cases hz3 : z ∈ X3
            · have := (Finset.mem_filter.mp hz).2; rw [he_S4_S3 dStar hdS4 z (Finset.mem_sdiff.mpr ⟨hz3, hz2⟩)] at this; cases this
            · have := (Finset.mem_filter.mp hz).2; rw [hd_sink z (Finset.mem_sdiff.mpr ⟨hz4, hz3⟩)] at this; cases this⟩
    have := (hmin3 dStar).trans (Finset.card_le_card hd_to_S5); omega
  refine ⟨hmain, fun {n} hn D hfree6 hmin3 => ?_⟩
  -- Self-contained `δ⁺ ≥ 3` `CH(6)`: pick `w` with `3 ≤ (D.inNbrs w).card`; `1 + 3 + 15 = 19 ≤ n`!
  have hsum_eq : ∑ x : Fin n, (D.inNbrs x).card = ∑ x : Fin n, (D.outNbrs x).card := by
    simp_rw [OrientedDigraph.inNbrs, OrientedDigraph.outNbrs, Finset.card_filter]; exact Finset.sum_comm
  have h3n : 3 * n ≤ ∑ x : Fin n, (D.inNbrs x).card := by
    rw [hsum_eq]; calc 3 * n = ∑ _x : Fin n, 3 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hmin3 x
  have hex : ∃ w : Fin n, 3 ≤ (D.inNbrs w).card := by
    by_contra hall; push Not at hall
    have hle : ∑ x : Fin n, (D.inNbrs x).card ≤ 2 * n := by
      calc ∑ x : Fin n, (D.inNbrs x).card ≤ ∑ _x : Fin n, 2 := Finset.sum_le_sum fun x _ => by have := hall x; omega
        _ = 2 * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    omega
  obtain ⟨w, hw3⟩ := hex
  have hB5 : 15 ≤ (D.kOutBall 5 w).card := hmain D (fun ⟨t, h1, h2, v, hw⟩ => hfree6 ⟨t, h1, by omega, v, hw⟩) hmin3 w
  have hdisj : Disjoint (D.inNbrs w) (D.kOutBall 5 w) := Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨t, ht1, ht5, hw⟩ := (D.cumBall_eq_true_iff 5 w x).mp (Finset.mem_filter.mp h2).2
    exact hfree6 ⟨t + 1, by omega, by omega, w, m41_hasWalk_snoc D t w x w hw (Finset.mem_filter.mp h1).2⟩
  have hw_not : w ∉ D.inNbrs w ∪ D.kOutBall 5 w := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
    · obtain ⟨t, ht1, ht5, hw⟩ := (D.cumBall_eq_true_iff 5 w w).mp (Finset.mem_filter.mp h2).2
      exact hfree6 ⟨t, ht1, by omega, w, hw⟩
  have hc := Finset.card_le_univ (insert w (D.inNbrs w ∪ D.kOutBall 5 w))
  rw [Finset.card_insert_of_notMem hw_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc; omega

/-- Submodularity of forward vertex boundary `outBdry` on any oriented digraph. -/
private lemma m41_outBdry_submod {n : ℕ} (D : OrientedDigraph n) (A B : Finset (Fin n)) :
    (outBdry D (A ∩ B)).card + (outBdry D (A ∪ B)).card ≤ (outBdry D A).card + (outBdry D B).card := by
  have h1 : ∀ x : Fin n,
      (if x ∈ outBdry D (A ∩ B) then 1 else 0) + (if x ∈ outBdry D (A ∪ B) then 1 else 0) ≤
      (if x ∈ outBdry D A then 1 else 0) + (if x ∈ outBdry D B then 1 else 0) := fun x => by
    have hmem : ∀ S : Finset (Fin n), x ∈ outBdry D S ↔ x ∉ S ∧ ∃ u ∈ S, D.adj u x = true := fun S => by
      simp only [outBdry, Finset.mem_sdiff, Finset.mem_biUnion, OrientedDigraph.outNbrs, Finset.mem_filter,
        Finset.mem_univ, true_and]; tauto
    have hIU_A : x ∈ outBdry D (A ∩ B) → x ∈ outBdry D (A ∪ B) → x ∈ outBdry D A := fun hI hU => by
      obtain ⟨hxU, _⟩ := (hmem (A ∪ B)).mp hU; obtain ⟨_, u, huI, hux⟩ := (hmem (A ∩ B)).mp hI
      exact (hmem A).mpr ⟨fun h => hxU (Finset.mem_union_left B h), u, (Finset.mem_inter.mp huI).1, hux⟩
    have hIU_B : x ∈ outBdry D (A ∩ B) → x ∈ outBdry D (A ∪ B) → x ∈ outBdry D B := fun hI hU => by
      obtain ⟨hxU, _⟩ := (hmem (A ∪ B)).mp hU; obtain ⟨_, u, huI, hux⟩ := (hmem (A ∩ B)).mp hI
      exact (hmem B).mpr ⟨fun h => hxU (Finset.mem_union_right A h), u, (Finset.mem_inter.mp huI).2, hux⟩
    have hI_or : x ∈ outBdry D (A ∩ B) → x ∈ outBdry D A ∨ x ∈ outBdry D B := fun hI => by
      obtain ⟨hxI, u, huI, hux⟩ := (hmem (A ∩ B)).mp hI
      by_cases hxA : x ∈ A
      · exact Or.inr ((hmem B).mpr ⟨fun hxB => hxI (Finset.mem_inter.mpr ⟨hxA, hxB⟩), u, (Finset.mem_inter.mp huI).2, hux⟩)
      · exact Or.inl ((hmem A).mpr ⟨hxA, u, (Finset.mem_inter.mp huI).1, hux⟩)
    have hU_or : x ∈ outBdry D (A ∪ B) → x ∈ outBdry D A ∨ x ∈ outBdry D B := fun hU => by
      obtain ⟨hxU, u, huU, hux⟩ := (hmem (A ∪ B)).mp hU
      rcases Finset.mem_union.mp huU with huA | huB
      · exact Or.inl ((hmem A).mpr ⟨fun h => hxU (Finset.mem_union_left B h), u, huA, hux⟩)
      · exact Or.inr ((hmem B).mpr ⟨fun h => hxU (Finset.mem_union_right A h), u, huB, hux⟩)
    by_cases hA : x ∈ outBdry D A <;> by_cases hB : x ∈ outBdry D B <;>
    by_cases hI : x ∈ outBdry D (A ∩ B) <;> by_cases hU : x ∈ outBdry D (A ∪ B) <;>
    simp only [hA, hB, hI, hU, ↓reduceIte] <;> try omega
    all_goals tauto
  have hs := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => h1 x
  simp only [Finset.sum_add_distrib, ← Finset.card_filter,
    show ∀ S : Finset (Fin n), Finset.univ.filter (fun x => x ∈ S) = S by intro S; ext x; simp] at hs
  exact hs

private lemma m41_fourReg5_small_frag {m : ℕ} (G : OrientedDigraph m) (hm21 : 21 ≤ m)
    (hfreeG : ¬G.hasDirectedCycleLe 5) (hregG : G.DoublyRegular 4)
    (hscG : ∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b)
    (hall : ∀ u : Fin m, (G.kOutBall 5 u).card < 20) (u : Fin m) :
    ∃ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) ∧
      outBdry G (insert u (G.kOutBall (j - 1) u)) = G.kOutBall j u \ G.kOutBall (j - 1) u ∧
      outClos G (insert u (G.kOutBall (j - 1) u)) = insert u (G.kOutBall j u) ∧
      1 ≤ (outBdry G (insert u (G.kOutBall (j - 1) u))).card ∧
      (outBdry G (insert u (G.kOutBall (j - 1) u))).card ≤ 3 ∧
      (extSet G (insert u (G.kOutBall (j - 1) u))).Nonempty := by
  have hu_not5 : u ∉ G.kOutBall 5 u := fun h => by
    obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 5 u u).mp (Finset.mem_filter.mp h).2
    exact hfreeG ⟨t, h1, h2, u, hw⟩
  have hsub_le : ∀ a b : ℕ, a ≤ b → G.kOutBall a u ⊆ G.kOutBall b u := fun a b hab x hx => by
    obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff a u x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff b u x).mpr ⟨t, h1, by omega, hw⟩⟩
  have hB1 : G.kOutBall 1 u = G.outNbrs u := by
    ext x; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
      true_and, OrientedDigraph.cumBall_eq_true_iff]
    constructor
    · rintro ⟨t, h1, h2, hw⟩
      have : t = 1 := by omega
      subst this; obtain ⟨y, huy, hyx⟩ := hw; change y = x at hyx; exact hyx ▸ huy
    · intro h; exact ⟨1, le_rfl, le_rfl, ⟨x, h, rfl⟩⟩
  have hlayer : ∀ j : ℕ, 2 ≤ j → j ≤ 5 →
      outBdry G (insert u (G.kOutBall (j - 1) u)) = G.kOutBall j u \ G.kOutBall (j - 1) u ∧
      outClos G (insert u (G.kOutBall (j - 1) u)) = insert u (G.kOutBall j u) := fun j hj2 hj5 => by
    have hu_notj : u ∉ G.kOutBall j u := fun h => hu_not5 (hsub_le j 5 hj5 h)
    have hbdry : outBdry G (insert u (G.kOutBall (j - 1) u)) = G.kOutBall j u \ G.kOutBall (j - 1) u := by
      ext x; simp only [outBdry, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert,
        OrientedDigraph.outNbrs, OrientedDigraph.kOutBall, Finset.mem_filter, Finset.mem_univ, true_and,
        OrientedDigraph.cumBall_eq_true_iff]
      constructor
      · rintro ⟨⟨a, ha, hax⟩, hxn⟩
        refine ⟨?_, fun h => hxn (Or.inr h)⟩
        rcases ha with hau | ⟨t, ht1, ht2, hw⟩
        · rw [hau] at hax; exact ⟨1, le_rfl, by omega, ⟨x, hax, rfl⟩⟩
        · exact ⟨t + 1, by omega, by omega, m41_hasWalk_snoc G t u a x hw hax⟩
      · rintro ⟨⟨t, ht1, ht2, hw⟩, hxnj⟩
        refine ⟨?_, ?_⟩
        · have hlast : ∀ (r : ℕ) (w z : Fin m), G.hasWalk (r + 1) w z →
              ∃ a : Fin m, (r = 0 ∧ a = w ∨ 1 ≤ r ∧ G.hasWalk r w a) ∧ G.adj a z = true := by
            intro r; induction r with
            | zero => intro w z ⟨a, hwa, haz⟩; change a = z at haz; subst a; exact ⟨w, Or.inl ⟨rfl, rfl⟩, hwa⟩
            | succ r ih =>
                intro w z ⟨a, hwa, haz⟩
                obtain ⟨b, hb, hbz⟩ := ih a z haz
                rcases hb with ⟨h0, hba⟩ | ⟨hr1, hwb⟩
                · exact ⟨a, Or.inr ⟨by omega, h0 ▸ ⟨a, hwa, rfl⟩⟩, hba ▸ hbz⟩
                · exact ⟨b, Or.inr ⟨by omega, ⟨a, hwa, hwb⟩⟩, hbz⟩
          rcases t with _ | r
          · omega
          · obtain ⟨a, ha, hax⟩ := hlast r u x hw
            rcases ha with ⟨_, hau⟩ | ⟨hr1, hwa⟩
            · exact ⟨u, Or.inl rfl, hau ▸ hax⟩
            · exact ⟨a, Or.inr ⟨r, hr1, by omega, hwa⟩, hax⟩
        · rintro (hxu | h)
          · rw [hxu] at hw
            exact hu_notj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff j u u).mpr ⟨t, ht1, ht2, hw⟩⟩)
          · exact hxnj h
    have hclos : outClos G (insert u (G.kOutBall (j - 1) u)) = insert u (G.kOutBall j u) := by
      have hdisj1 : Disjoint (insert u (G.kOutBall (j - 1) u)) (outBdry G (insert u (G.kOutBall (j - 1) u))) :=
        Finset.disjoint_sdiff
      have hu1 : outClos G (insert u (G.kOutBall (j - 1) u)) =
          insert u (G.kOutBall (j - 1) u) ∪ outBdry G (insert u (G.kOutBall (j - 1) u)) := by
        ext x; simp only [outClos, outBdry, Finset.mem_union, Finset.mem_sdiff]; tauto
      rw [hu1, hbdry]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff]
      constructor
      · rintro ((rfl | h) | ⟨h, _⟩)
        · exact Or.inl rfl
        · exact Or.inr (hsub_le (j - 1) j (by omega) h)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact Or.inl (Or.inl rfl)
        · by_cases h' : x ∈ G.kOutBall (j - 1) u
          · exact Or.inl (Or.inr h')
          · exact Or.inr ⟨h, h'⟩
    exact ⟨hbdry, hclos⟩
  have hne_layer : ∀ j : ℕ, 2 ≤ j → j ≤ 5 → 1 ≤ (G.kOutBall j u \ G.kOutBall (j - 1) u).card := fun j hj2 hj5 => by
    by_contra h0
    have heq0 : (G.kOutBall j u \ G.kOutBall (j - 1) u).card = 0 := by omega
    have hclos_lt : (insert u (G.kOutBall j u)).card < m := by
      have hle := Finset.card_le_card (hsub_le j 5 hj5)
      rw [Finset.card_insert_of_notMem (fun h => hu_not5 (hsub_le j 5 hj5 h))]; have := hall u; omega
    obtain ⟨z, _, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert u (G.kOutBall j u)) (t := Finset.univ) (by simpa using hclos_lt)
    have hne_zu : u ≠ z := fun heq => hz_not (heq ▸ Finset.mem_insert_self u (G.kOutBall j u))
    obtain ⟨t, ht1, hwalk⟩ := hscG u z hne_zu
    -- Walk from `u ∈ F` to `z ∉ F` must cross `outBdry G F = ∅`, impossible!
    have hcross : ∀ (r : ℕ) (a : Fin m), G.hasWalk r a z → a ∈ insert u (G.kOutBall (j - 1) u) → False := by
      intro r; induction r with
      | zero => intro a h1 h2; change a = z at h1; subst h1
                exact hz_not (by
                  rcases Finset.mem_insert.mp h2 with rfl | h'
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (hsub_le (j - 1) j (by omega) h'))
      | succ r ih =>
          intro a ⟨b, hab, hbz⟩ haF
          by_cases hbF : b ∈ insert u (G.kOutBall (j - 1) u)
          · exact ih b hbz hbF
          · have hb_bdry : b ∈ outBdry G (insert u (G.kOutBall (j - 1) u)) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨a, haF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩, hbF⟩
            rw [(hlayer j hj2 hj5).1, Finset.card_eq_zero.mp heq0] at hb_bdry; exact Finset.notMem_empty b hb_bdry
    exact hcross t u hwalk (Finset.mem_insert_self _ _)
  have hs12 := Finset.card_sdiff_add_card_eq_card (hsub_le 1 2 (by omega))
  have hs23 := Finset.card_sdiff_add_card_eq_card (hsub_le 2 3 (by omega))
  have hs34 := Finset.card_sdiff_add_card_eq_card (hsub_le 3 4 (by omega))
  have hs45 := Finset.card_sdiff_add_card_eq_card (hsub_le 4 5 (by omega))
  have h1_eq4 : (G.kOutBall 1 u).card = 4 := by rw [hB1]; exact m41_outCard_reg hregG u
  have h5_le19 := hall u
  have hsmall : (G.kOutBall 2 u \ G.kOutBall 1 u).card ≤ 3 ∨
      (G.kOutBall 3 u \ G.kOutBall 2 u).card ≤ 3 ∨
      (G.kOutBall 4 u \ G.kOutBall 3 u).card ≤ 3 ∨
      (G.kOutBall 5 u \ G.kOutBall 4 u).card ≤ 3 := by omega
  have hmake : ∀ j : ℕ, (j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) → (G.kOutBall j u \ G.kOutBall (j - 1) u).card ≤ 3 →
      let F := insert u (G.kOutBall (j - 1) u)
      outBdry G F = G.kOutBall j u \ G.kOutBall (j - 1) u ∧
      outClos G F = insert u (G.kOutBall j u) ∧
      1 ≤ (outBdry G F).card ∧ (outBdry G F).card ≤ 3 ∧ (extSet G F).Nonempty := fun j hj hle3 => by
    have hj2 : 2 ≤ j := by omega
    have hj5 : j ≤ 5 := by omega
    obtain ⟨hb, hc⟩ := hlayer j hj2 hj5
    refine ⟨hb, hc, by rw [hb]; exact hne_layer j hj2 hj5, by rw [hb]; exact hle3, ?_⟩
    rw [extSet, hc]
    have hlt : (insert u (G.kOutBall j u)).card < m := by
      have hle := Finset.card_le_card (hsub_le j 5 hj5)
      rw [Finset.card_insert_of_notMem (fun h => hu_not5 (hsub_le j 5 hj5 h))]; omega
    obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := insert u (G.kOutBall j u)) (t := Finset.univ) (by simpa using hlt)
    exact ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩⟩
  rcases hsmall with h | h | h | h
  · exact ⟨2, Or.inl rfl, hmake 2 (Or.inl rfl) h⟩
  · exact ⟨3, Or.inr (Or.inl rfl), hmake 3 (Or.inr (Or.inl rfl)) h⟩
  · exact ⟨4, Or.inr (Or.inr (Or.inl rfl)), hmake 4 (Or.inr (Or.inr (Or.inl rfl))) h⟩
  · exact ⟨5, Or.inr (Or.inr (Or.inr rfl)), hmake 5 (Or.inr (Or.inr (Or.inr rfl))) h⟩

private lemma m41_fourReg5_lift {m : ℕ} (G : OrientedDigraph m)
    (S : Finset (Fin m)) (hS_ne : S.Nonempty) (κ : ℕ) (hB_card : (outBdry G S).card = κ)
    (hκ_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → κ ≤ (outBdry G X).card)
    (i : Fin S.card)
    (h4e : 4 * (G.outNbrs (S.equivFin.symm i).1 ∩ outBdry G S).card ≤ (extSet G S).card) :
    ((inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).kOutBall 5 i).card +
      5 * (G.outNbrs (S.equivFin.symm i).1 ∩ outBdry G S).card ≤
      (G.kOutBall 5 (S.equivFin.symm i).1).card := by
  let B := outBdry G S
  let T := extSet G S
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let H : OrientedDigraph S.card := inducedDigraph G (fun r => (eS r).1)
  let R0 := G.outNbrs (eS i).1 ∩ B
  let u := (eS i).1
  let Y : ℕ → Finset (Fin m) := fun t =>
    if t = 0 then ∅ else T.filter fun w => ∃ r ∈ R0, G.cumBall t r w = true
  have hY_sub_T : ∀ t, Y t ⊆ T := fun t => by
    dsimp only [Y]
    split_ifs
    · exact Finset.empty_subset _
    · exact Finset.filter_subset _ _
  have hY_mono : ∀ t, Y t ⊆ Y (t + 1) := fun t w hw => by
    dsimp only [Y] at hw ⊢
    split_ifs at hw with ht
    · exact absurd hw (Finset.notMem_empty w)
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      obtain ⟨hwT, r, hr, hball⟩ := Finset.mem_filter.mp hw
      obtain ⟨s, hs1, hs2, hwk⟩ := (G.cumBall_eq_true_iff t r w).mp hball
      exact Finset.mem_filter.mpr ⟨hwT, r, hr, (G.cumBall_eq_true_iff (t + 1) r w).mpr ⟨s, hs1, by omega, hwk⟩⟩
  have hY_step : ∀ t : ℕ, 4 * R0.card ≤ (Y 4).card := fun _ => by
    by_contra hlt
    have hs01 : (Y 1 \ Y 0).card + (Y 0).card = (Y 1).card := Finset.card_sdiff_add_card_eq_card (hY_mono 0)
    have hs12 : (Y 2 \ Y 1).card + (Y 1).card = (Y 2).card := Finset.card_sdiff_add_card_eq_card (hY_mono 1)
    have hs23 : (Y 3 \ Y 2).card + (Y 2).card = (Y 3).card := Finset.card_sdiff_add_card_eq_card (hY_mono 2)
    have hs34 : (Y 4 \ Y 3).card + (Y 3).card = (Y 4).card := Finset.card_sdiff_add_card_eq_card (hY_mono 3)
    have hY0 : (Y 0).card = 0 := by simp [Y]
    have hex_r : ∃ r : ℕ, r ≤ 3 ∧ (Y (r + 1) \ Y r).card < R0.card := by
      by_contra hall; push Not at hall
      have h0 : R0.card ≤ (Y 1 \ Y 0).card := hall 0 (by omega)
      have h1 : R0.card ≤ (Y 2 \ Y 1).card := hall 1 (by omega)
      have h2 : R0.card ≤ (Y 3 \ Y 2).card := hall 2 (by omega)
      have h3 : R0.card ≤ (Y 4 \ Y 3).card := hall 3 (by omega)
      have hlt' : (Y 4).card < 4 * R0.card := Nat.lt_of_not_le hlt
      omega
    obtain ⟨r, hr3, hdiff_lt⟩ := hex_r
    let S' := S ∪ R0 ∪ Y r
    have hS'_ne : S'.Nonempty := hS_ne.mono (Finset.subset_union_left.trans Finset.subset_union_left)
    -- `outBdry G S' ⊆ (B \ R0) ∪ (Y (r + 1) \ Y r)`!
    have hbdry_sub : outBdry G S' ⊆ (B \ R0) ∪ (Y (r + 1) \ Y r) := fun y hy => by
      obtain ⟨hyO, hynS'⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hxS', hxy⟩ := Finset.mem_biUnion.mp hyO
      have hxy_t := (Finset.mem_filter.mp hxy).2
      have hynS : y ∉ S := fun h => hynS' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
      have hynR : y ∉ R0 := fun h => hynS' (Finset.mem_union_left _ (Finset.mem_union_right _ h))
      have hynYr : y ∉ Y r := fun h => hynS' (Finset.mem_union_right _ h)
      by_cases hyB : y ∈ B
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hyB, hynR⟩)
      · have hyT : y ∈ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => by
          rcases Finset.mem_union.mp hc with hS | hO
          · exact hynS hS
          · exact hyB (Finset.mem_sdiff.mpr ⟨hO, hynS⟩)⟩
        refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨?_, hynYr⟩)
        rcases Finset.mem_union.mp hxS' with hxSR | hxYr
        · rcases Finset.mem_union.mp hxSR with hxS | hxR
          · exfalso; exact hyB (Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxS, hxy⟩, hynS⟩)
          · dsimp only [Y]; simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            exact Finset.mem_filter.mpr ⟨hyT, x, hxR, (G.cumBall_eq_true_iff (r + 1) x y).mpr ⟨1, le_rfl, by omega, ⟨y, hxy_t, rfl⟩⟩⟩
        · dsimp only [Y] at hxYr ⊢
          split_ifs at hxYr with hr0
          · exact absurd hxYr (Finset.notMem_empty x)
          · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
            obtain ⟨_, r0, hr0R, hball⟩ := Finset.mem_filter.mp hxYr
            obtain ⟨s, hs1, hs2, hwk⟩ := (G.cumBall_eq_true_iff r r0 x).mp hball
            exact Finset.mem_filter.mpr ⟨hyT, r0, hr0R, (G.cumBall_eq_true_iff (r + 1) r0 y).mpr
              ⟨s + 1, by omega, by omega, m41_hasWalk_snoc G s r0 x y hwk hxy_t⟩⟩
    have hT'_ne : (extSet G S').Nonempty := by
      have hY4_lt : (Y (r + 1)).card < T.card := by
        have hle : (Y (r + 1)).card ≤ (Y 4).card := by
          have hmono : ∀ a b, a ≤ b → Y a ⊆ Y b := fun a b hab => by
            induction hab with
            | refl => exact Finset.Subset.refl _
            | step _ ih => exact ih.trans (hY_mono _)
          exact Finset.card_le_card (hmono (r + 1) 4 (by omega))
        have h4e' : 4 * R0.card ≤ T.card := h4e
        have hlt' : (Y 4).card < 4 * R0.card := Nat.lt_of_not_le hlt
        omega
      obtain ⟨w, hwT, hwnY⟩ := Finset.exists_mem_notMem_of_card_lt_card hY4_lt
      refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl => ?_⟩⟩
      have hw_notS : w ∉ S := fun h => (Finset.mem_sdiff.mp hwT).2 (Finset.mem_union_left _ h)
      have hw_notB : w ∉ B := fun h => (Finset.mem_sdiff.mp hwT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp h).1)
      have hw_notR : w ∉ R0 := fun h => hw_notB (Finset.mem_inter.mp h).2
      have hw_notYr : w ∉ Y r := fun h => hwnY (hY_mono r h)
      have hw_notS' : w ∉ S' := fun h => by
        rcases Finset.mem_union.mp h with hSR | hYr
        · rcases Finset.mem_union.mp hSR with hS | hR
          · exact hw_notS hS
          · exact hw_notR hR
        · exact hw_notYr hYr
      have hw_bdry : w ∈ outBdry G S' := Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hcl).elim (fun h => absurd h hw_notS') id, hw_notS'⟩
      rcases Finset.mem_union.mp (hbdry_sub hw_bdry) with h1 | h2
      · exact hw_notB (Finset.mem_sdiff.mp h1).1
      · exact hwnY (Finset.mem_sdiff.mp h2).1
    have hbdry_lt : (outBdry G S').card < κ := by
      have hc1 := (Finset.card_le_card hbdry_sub).trans (Finset.card_union_le _ _)
      have hc2 : (B \ R0).card + R0.card = B.card := Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_right : R0 ⊆ B)
      have hB_eq : B.card = κ := hB_card
      omega
    have := hκ_min S' hS'_ne hT'_ne; omega
  -- Now `(H.kOutBall 5 i).image eS ⊆ S`, `R0 ⊆ B`, `Y 4 ⊆ T` are pairwise disjoint subsets of `G.kOutBall 5 u`!
  let A1 := (H.kOutBall 5 i).image (fun j => (eS j).1)
  have hA1_sub : A1 ⊆ G.kOutBall 5 u := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs1, hs5, hw⟩ := (H.cumBall_eq_true_iff 5 i j).mp (Finset.mem_filter.mp hj).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 u (eS j).1).mpr
      ⟨s, hs1, hs5, inducedDigraph_hasWalk G (fun k => (eS k).1) s i j hw⟩⟩
  have hR0_sub : R0 ⊆ G.kOutBall 5 u := fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (G.cumBall_eq_true_iff 5 u r).mpr ⟨1, le_rfl, by omega, ⟨r, (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2, rfl⟩⟩⟩
  have hY4_sub : Y 4 ⊆ G.kOutBall 5 u := fun w hw => by
    dsimp only [Y] at hw; simp only [OfNat.ofNat_ne_zero, ↓reduceIte] at hw
    obtain ⟨_, r, hr, hball⟩ := Finset.mem_filter.mp hw
    obtain ⟨s, hs1, hs4, hw'⟩ := (G.cumBall_eq_true_iff 4 r w).mp hball
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 u w).mpr
      ⟨s + 1, by omega, by omega, ⟨r, (Finset.mem_filter.mp (Finset.mem_inter.mp hr).1).2, hw'⟩⟩⟩
  have hA1_S : A1 ⊆ S := fun x hx => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx; exact (eS j).2
  have hd1 : Disjoint A1 R0 := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (hA1_S h1)
  have hd2 : Disjoint (A1 ∪ R0) (Y 4) := Finset.disjoint_left.mpr fun x h1 h2 => by
    have hxT := hY_sub_T 4 h2
    rcases Finset.mem_union.mp h1 with hA | hR
    · exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_left _ (hA1_S hA))
    · exact (Finset.mem_sdiff.mp hxT).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hR).2).1)
  have htot := Finset.card_le_card (Finset.union_subset (Finset.union_subset hA1_sub hR0_sub) hY4_sub)
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_image_of_injective _ (fun _ _ h => eS.injective (Subtype.ext h))] at htot
  have hY4_ge := hY_step 0
  change (H.kOutBall 5 i).card + 5 * R0.card ≤ (G.kOutBall 5 u).card
  omega

private lemma m41_fourReg5_kappa3_atom {m : ℕ} (G : OrientedDigraph m) (hm21 : 21 ≤ m)
    (hfreeG : ¬G.hasDirectedCycleLe 5) (hregG : G.DoublyRegular 4)
    (hscG : ∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b)
    (hall : ∀ u : Fin m, (G.kOutBall 5 u).card < 20)
    (S : Finset (Fin m)) (hS_ne : S.Nonempty) (hT_ne : (extSet G S).Nonempty)
    (hB_card : (outBdry G S).card = 3) (hT_ge9 : 9 ≤ (extSet G S).card)
    (hκ_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → 3 ≤ (outBdry G X).card)
    (hS_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → (outBdry G X).card = 3 → S.card ≤ X.card) :
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let H : OrientedDigraph S.card := inducedDigraph G (fun r => (eS r).1)
    (∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t a b) ∧
    (∀ i : Fin S.card, 1 ≤ (H.outNbrs i).card) ∧
    6 ≤ S.card ∧
    (∀ i : Fin S.card, (H.kOutBall 5 i).card + (G.kOutBall 5 (eS i).1 ∩ outBdry G S).card ≤ 10) := by
  intro eS H
  let κ : ℕ := 3
  let B := outBdry G S
  let T := extSet G S
  have hH_free5 : ¬H.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe G _ hfreeG
  have hsmall_frag := m41_fourReg5_small_frag G hm21 hfreeG hregG hscG hall
  -- Step 1: `H = G[S]` is strongly connected and `6 ≤ S.card`!
  have hH_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ H.hasWalk t a b := by
    intro a b hab
    -- Let `R` be `{x ∈ S : x = a ∨ ∃ t ≥ 1, H.hasWalk t a x}`; if `b ∉ R`, `R ⊂neq S` is a smaller fragment with `outBdry G R ⊆ B`!
    let R : Finset (Fin m) := S.filter fun x => ∃ i : Fin S.card, (eS i).1 = x ∧ (i = a ∨ ∃ t, 1 ≤ t ∧ H.hasWalk t a i)
    have haR : (eS a).1 ∈ R := Finset.mem_filter.mpr ⟨(eS a).2, a, rfl, Or.inl rfl⟩
    have hRS : R ⊆ S := Finset.filter_subset _ _
    by_contra hno
    have hb_notR : (eS b).1 ∉ R := fun hbR => by
      obtain ⟨_, i, hi, hor⟩ := Finset.mem_filter.mp hbR
      have hib : i = b := eS.injective (Subtype.ext hi); subst hib
      exact hor.elim (fun h => hab h.symm) hno
    have hR_lt : R.card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hRS, fun h => hb_notR (m41_mem_of_eq h (eS b).2)⟩)
    have hR_bdry : outBdry G R ⊆ B := fun y hy => by
      obtain ⟨hyO, hynR⟩ := Finset.mem_sdiff.mp hy
      obtain ⟨x, hxR, hxy⟩ := Finset.mem_biUnion.mp hyO
      have hxS := hRS hxR
      by_cases hyS : y ∈ S
      · exfalso; apply hynR
        obtain ⟨_, i, hi, hor⟩ := Finset.mem_filter.mp hxR
        have hiy : H.adj i (eS.symm ⟨y, hyS⟩) = true := by
          change G.adj (eS i).1 (eS (eS.symm ⟨y, hyS⟩)).1 = true
          rw [hi, eS.apply_symm_apply]; exact (Finset.mem_filter.mp hxy).2
        refine Finset.mem_filter.mpr ⟨hyS, eS.symm ⟨y, hyS⟩, congrArg Subtype.val (eS.apply_symm_apply _), Or.inr ?_⟩
        rcases hor with rfl | ⟨t, ht1, hw⟩
        · exact ⟨1, le_rfl, ⟨_, hiy, rfl⟩⟩
        · exact ⟨t + 1, by omega, m41_hasWalk_snoc H t a i _ hw hiy⟩
      · exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨x, hxS, hxy⟩, hyS⟩
    have hT_sub_extR : T ⊆ extSet G R := fun w hw => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hcl => by
      rcases Finset.mem_union.mp hcl with hwR | hwO
      · exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ (hRS hwR))
      · obtain ⟨x, hxR, hxw⟩ := Finset.mem_biUnion.mp hwO
        exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hRS hxR, hxw⟩))⟩
    have hRb_ge : κ ≤ (outBdry G R).card := hκ_min R ⟨_, haR⟩ (hT_ne.mono hT_sub_extR)
    have hRb_le : (outBdry G R).card ≤ κ := (Finset.card_le_card hR_bdry).trans (le_of_eq hB_card)
    have hR_min := hS_min R ⟨_, haR⟩ (hT_ne.mono hT_sub_extR) (by omega); omega
  have hS_ge2 : 2 ≤ S.card := by
    by_contra hlt2
    obtain ⟨x, hxS⟩ := hS_ne
    have hS_eq : S = {x} := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hxS) (by simp; omega)).symm
    have hb4 : (outBdry G {x}).card = 4 := by
      have : outBdry G {x} = G.outNbrs x := by
        ext y; simp only [outBdry, Finset.mem_sdiff, Finset.singleton_biUnion, Finset.mem_singleton, OrientedDigraph.outNbrs,
          Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.1, fun h => ⟨h, fun heq => by subst heq; rw [G.irrefl] at h; cases h⟩⟩
      rw [this]; exact m41_outCard_reg hregG x
    rw [hS_eq] at hB_card; omega
  have hH_min1 : ∀ i : Fin S.card, 1 ≤ (H.outNbrs i).card := fun i => by
    obtain ⟨j, hji⟩ : ∃ j : Fin S.card, i ≠ j := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    obtain ⟨t, ht1, hw⟩ := hH_sc i j hji
    rcases t with _ | t
    · omega
    · obtain ⟨y, hiy, _⟩ := hw
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiy⟩⟩
  have hS_ge6 : 6 ≤ S.card := by
    obtain ⟨L, _, c, hc_inj, hc_adj, _⟩ := exists_shortest_directedCycle (by omega : 0 < S.card) H hH_min1
    have hL6 : 6 ≤ L := by
      by_contra hlt
      have hw := cycle_walk_mod (by omega : 0 < L) H c hc_adj L ⟨0, by omega⟩
      have h0 : (⟨(0 + L) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, by omega⟩ := by apply Fin.ext; simp
      rw [h0] at hw; exact hH_free5 ⟨L, by omega, by omega, c ⟨0, by omega⟩, hw⟩
    have h := Finset.card_le_univ (Finset.univ.image c)
    have h' : L ≤ S.card := by simpa [Finset.card_image_of_injective _ hc_inj] using h
    omega
  -- Step 2: Universal Atom Inequality: `|B_5^{H,+}(i)| + |B_5^+(eS i) ∩ B| ≤ 10` for EVERY `i : Fin S.card`!
  have hatom : ∀ i : Fin S.card, (H.kOutBall 5 i).card + (G.kOutBall 5 (eS i).1 ∩ B).card ≤ 10 := fun i => by
    let u := (eS i).1
    obtain ⟨j, hj, hF_bdry, hF_clos, _, hF_le3, hF_Tne⟩ := hsmall_frag u
    let F := insert u (G.kOutBall (j - 1) u)
    -- Pick an in-neighbor `w ∈ S` of `u` in `H` (exists by `hH_sc`); `w ∉ F` by `QFree(5)`!
    obtain ⟨k, hki⟩ : ∃ k : Fin S.card, k ≠ i := by
      by_cases h0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
    obtain ⟨t0, ht0_1, hw0⟩ := hH_sc k i hki
    have hex_in : ∃ w : Fin S.card, H.adj w i = true := by
      have hlast : ∀ (r : ℕ) (a : Fin S.card), H.hasWalk (r + 1) a i → ∃ w, H.adj w i = true := by
        intro r; induction r with
        | zero => intro a ⟨y, hay, hyi⟩; change y = i at hyi; exact ⟨a, hyi ▸ hay⟩
        | succ r ih => intro a ⟨y, _, hyi⟩; exact ih y hyi
      rcases t0 with _ | r
      · omega
      · exact hlast r k hw0
    obtain ⟨w, hwi⟩ := hex_in
    have hw_notF : (eS w).1 ∉ F := fun hwF => by
      rcases Finset.mem_insert.mp hwF with heq | hball
      · have : w = i := eS.injective (Subtype.ext heq); subst this; rw [H.irrefl] at hwi; cases hwi
      · obtain ⟨t, ht1, ht2, hwk⟩ := (G.cumBall_eq_true_iff (j - 1) u (eS w).1).mp (Finset.mem_filter.mp hball).2
        exact hfreeG ⟨t + 1, by omega, by omega, u, m41_hasWalk_snoc G t u (eS w).1 u hwk hwi⟩
    have hSF_lt : (S ∩ F).card < S.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_left,
        fun h => hw_notF (Finset.mem_inter.mp (m41_mem_of_eq h (eS w).2)).2⟩)
    have hSF_ne : (S ∩ F).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨(eS i).2, Finset.mem_insert_self _ _⟩⟩
    have hSF_ext : (extSet G (S ∩ F)).Nonempty := by
      refine hT_ne.mono fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hc => ?_⟩
      rcases Finset.mem_union.mp hc with h1 | h2
      · exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (Finset.mem_inter.mp h1).1)
      · obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp h2
        exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, (Finset.mem_inter.mp hx).1, hxz⟩))
    have hSF_bdry : 4 ≤ (outBdry G (S ∩ F)).card := by
      have hge3 : 3 ≤ (outBdry G (S ∩ F)).card := by have := hκ_min (S ∩ F) hSF_ne hSF_ext; omega
      by_contra hlt4
      have := hS_min (S ∩ F) hSF_ne hSF_ext (by omega); omega
    have hsubm := m41_outBdry_submod G S F
    have hF_le3' : (outBdry G F).card ≤ 3 := hF_le3
    have hSUF_bdry : (outBdry G (S ∪ F)).card ≤ 2 := by omega
    -- Hence `extSet G (S ∪ F) = ∅` (else contradicts `κ = 3`), forcing `T ⊆ G.kOutBall 5 u`!
    have hT_sub_B5 : T ⊆ G.kOutBall 5 u := fun z hzT => by
      have hnot_ext : ¬(extSet G (S ∪ F)).Nonempty := fun hne => by
        have := hκ_min (S ∪ F) (hS_ne.mono Finset.subset_union_left) hne; omega
      have hz_cl : z ∈ outClos G (S ∪ F) := by
        by_contra hnot; exact hnot_ext ⟨z, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩⟩
      have hz_not_clS : z ∉ outClos G S := (Finset.mem_sdiff.mp hzT).2
      have hz_clF : z ∈ outClos G F := by
        rcases Finset.mem_union.mp hz_cl with h1 | h2
        · rcases Finset.mem_union.mp h1 with hS | hF
          · exact absurd (Finset.mem_union_left _ hS) hz_not_clS
          · exact Finset.mem_union_left _ hF
        · obtain ⟨x, hx, hxz⟩ := Finset.mem_biUnion.mp h2
          rcases Finset.mem_union.mp hx with hS | hF
          · exact absurd (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hS, hxz⟩)) hz_not_clS
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hF, hxz⟩)
      rw [hF_clos] at hz_clF
      rcases Finset.mem_insert.mp hz_clF with rfl | hzB
      · exact absurd (Finset.mem_union_left _ (eS i).2) hz_not_clS
      · obtain ⟨t, ht1, ht2, hw⟩ := (G.cumBall_eq_true_iff j u z).mp (Finset.mem_filter.mp hzB).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 u z).mpr ⟨t, ht1, by omega, hw⟩⟩
    let A1 := (H.kOutBall 5 i).image (fun k => (eS k).1)
    have hA1_sub : A1 ⊆ G.kOutBall 5 u := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨s, hs1, hs5, hw⟩ := (H.cumBall_eq_true_iff 5 i k).mp (Finset.mem_filter.mp hk).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 u (eS k).1).mpr
        ⟨s, hs1, hs5, inducedDigraph_hasWalk G (fun r => (eS r).1) s i k hw⟩⟩
    have hA1_S : A1 ⊆ S := fun x hx => by obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact (eS k).2
    have hd1 : Disjoint A1 (G.kOutBall 5 u ∩ B) := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (hA1_S h1)
    have hd2 : Disjoint (A1 ∪ (G.kOutBall 5 u ∩ B)) T := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_union.mp h1 with hA | hB'
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ (hA1_S hA))
      · exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp (Finset.mem_inter.mp hB').2).1)
    have htot := Finset.card_le_card (Finset.union_subset
      (Finset.union_subset hA1_sub (Finset.inter_subset_left : G.kOutBall 5 u ∩ B ⊆ G.kOutBall 5 u)) hT_sub_B5)
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injective _ (fun _ _ h => eS.injective (Subtype.ext h))] at htot
    have hT_ge9' : 9 ≤ T.card := hT_ge9
    have hu_lt := hall u
    change (H.kOutBall 5 i).card + (G.kOutBall 5 u ∩ B).card ≤ 10
    omega
  exact ⟨hH_sc, hH_min1, hS_ge6, hatom⟩

private lemma m41_fourReg5_kappa3_W_no_A1 {m : ℕ} (G : OrientedDigraph m)
    (S : Finset (Fin m)) (hB_card : (outBdry G S).card = 3)
    (hH_free5 : ¬(inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).hasDirectedCycleLe 5)
    (hdeg_S : ∀ i : Fin S.card, ((inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).outNbrs i).card +
      (G.outNbrs (S.equivFin.symm i).1 ∩ outBdry G S).card = 4)
    (hH_sc : ∀ a b : Fin S.card, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ (inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).hasWalk t a b)
    (hH_min1 : ∀ i : Fin S.card, 1 ≤ ((inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).outNbrs i).card)
    (hS_ge6 : 6 ≤ S.card)
    (hatom : ∀ i : Fin S.card, ((inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).kOutBall 5 i).card +
      (G.kOutBall 5 (S.equivFin.symm i).1 ∩ outBdry G S).card ≤ 10)
    (hcut_le12 : ∑ i : Fin S.card, (G.outNbrs (S.equivFin.symm i).1 ∩ outBdry G S).card ≤ 12) :
    let eS : Fin S.card ≃ S := S.equivFin.symm
    let H : OrientedDigraph S.card := inducedDigraph G (fun r => (eS r).1)
    ∀ x ∈ Finset.univ.filter (fun i : Fin S.card => 3 ≤ (H.outNbrs i).card),
      ∀ u0 ∈ Finset.univ.filter (fun i : Fin S.card => (H.outNbrs i).card = 1),
        x ≠ u0 ∧ u0 ∉ H.kOutBall 4 x := by
  intro eS H
  let B := outBdry G S
  let A1 := Finset.univ.filter fun i : Fin S.card => (H.outNbrs i).card = 1
  let W := Finset.univ.filter fun i : Fin S.card => 3 ≤ (H.outNbrs i).card
  have hB_card' : B.card = 3 := hB_card
  have hdeg_S' : ∀ i : Fin S.card, (H.outNbrs i).card + (G.outNbrs (eS i).1 ∩ B).card = 4 := hdeg_S
  have hH_min1' : ∀ i : Fin S.card, 1 ≤ (H.outNbrs i).card := hH_min1
  have hatom' : ∀ i : Fin S.card, (H.kOutBall 5 i).card + (G.kOutBall 5 (eS i).1 ∩ B).card ≤ 10 := hatom
  have hcut_le12' : ∑ i : Fin S.card, (G.outNbrs (eS i).1 ∩ B).card ≤ 12 := hcut_le12
  have hW_no_A1 : ∀ x ∈ W, ∀ u0 ∈ A1, x ≠ u0 ∧ u0 ∉ H.kOutBall 4 x := fun x hxW u0 hu0 => by
    have hx3 := (Finset.mem_filter.mp hxW).2
    have hu0_1 := (Finset.mem_filter.mp hu0).2
    refine ⟨fun h => by subst h; omega, fun hu0_ball => ?_⟩
    -- Every `b ∈ B` is an out-neighbor of `eS u0`, hence `B ⊆ G.kOutBall 5 (eS x).1`!
    have hB_u0 : G.outNbrs (eS u0).1 ∩ B = B := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by have := hdeg_S' u0; omega)
    have hB_sub : B ⊆ G.kOutBall 5 (eS x).1 := fun b hb => by
      have hub : G.adj (eS u0).1 b = true := m41_adj_of_mem_outNbrs (Finset.mem_inter.mp (hB_u0.symm ▸ hb)).1
      obtain ⟨t, ht1, ht4, hwk⟩ := (H.cumBall_eq_true_iff 4 x u0).mp (Finset.mem_filter.mp hu0_ball).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 (eS x).1 b).mpr
        ⟨t + 1, by omega, by omega, m41_hasWalk_snoc G t (eS x).1 (eS u0).1 b
          (inducedDigraph_hasWalk G (fun r => (eS r).1) t x u0 hwk) hub⟩⟩
    have hB5_le7 : (H.kOutBall 5 x).card ≤ 7 := by
      have := hatom' x
      have hB3 : (G.kOutBall 5 (eS x).1 ∩ B).card = 3 := by
        rw [Finset.inter_eq_right.mpr hB_sub]; omega
      omega
    have hex_in_x : ∃ w : Fin S.card, H.adj w x = true := by
      obtain ⟨k, hkx⟩ : ∃ k : Fin S.card, k ≠ x := by
        by_cases h0 : x.val = 0
        · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
        · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp only at this; omega⟩
      obtain ⟨t0, ht0_1, hw0⟩ := hH_sc k x hkx
      have hlast : ∀ (r : ℕ) (a : Fin S.card), H.hasWalk (r + 1) a x → ∃ w, H.adj w x = true := by
        intro r; induction r with
        | zero => intro a ⟨y, hay, hyx⟩; change y = x at hyx; exact ⟨a, hyx ▸ hay⟩
        | succ r ih => intro a ⟨y, _, hyx⟩; exact ih y hyx
      rcases t0 with _ | r
      · omega
      · exact hlast r k hw0
    obtain ⟨wx, hwx⟩ := hex_in_x
    have hwx_not4 : wx ∉ insert x (H.kOutBall 4 x) := fun h => by
      rcases Finset.mem_insert.mp h with rfl | hb
      · rw [H.irrefl] at hwx; cases hwx
      · obtain ⟨t, ht1, ht4, hwk⟩ := (H.cumBall_eq_true_iff 4 x wx).mp (Finset.mem_filter.mp hb).2
        exact hH_free5 ⟨t + 1, by omega, by omega, x, m41_hasWalk_snoc H t x wx x hwk hwx⟩
    have hHsub : ∀ a b : ℕ, a ≤ b → H.kOutBall a x ⊆ H.kOutBall b x := fun a b hab y hy => by
      obtain ⟨t, h1, h2, hw⟩ := (H.cumBall_eq_true_iff a x y).mp (Finset.mem_filter.mp hy).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff b x y).mpr ⟨t, h1, by omega, hw⟩⟩
    have hne_Hlayer : ∀ k : ℕ, 2 ≤ k → k ≤ 5 → 1 ≤ (H.kOutBall k x \ H.kOutBall (k - 1) x).card := fun k hk2 hk5 => by
      by_contra h0
      have heq0 : (H.kOutBall k x \ H.kOutBall (k - 1) x).card = 0 := by omega
      have hwx_ne : x ≠ wx := fun h => hwx_not4 (h ▸ Finset.mem_insert_self _ _)
      obtain ⟨t, _, hwalk⟩ := hH_sc x wx hwx_ne
      have hcross : ∀ (r : ℕ) (a : Fin S.card), H.hasWalk r a wx → a ∈ insert x (H.kOutBall (k - 1) x) → False := by
        intro r; induction r with
        | zero => intro a h1 h2; change a = wx at h1; subst h1
                  exact hwx_not4 (by
                    rcases Finset.mem_insert.mp h2 with rfl | h'
                    · exact Finset.mem_insert_self _ _
                    · exact Finset.mem_insert_of_mem (hHsub (k - 1) 4 (by omega) h'))
        | succ r ih =>
            intro a ⟨b, hab, hbw⟩ haF
            by_cases hbF : b ∈ insert x (H.kOutBall (k - 1) x)
            · exact ih b hbw hbF
            · have hb_in_k : b ∈ H.kOutBall k x := by
                rcases Finset.mem_insert.mp haF with hax | haB
                · rw [hax] at hab
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff k x b).mpr ⟨1, le_rfl, by omega, ⟨b, hab, rfl⟩⟩⟩
                · obtain ⟨s, hs1, hs2, hws⟩ := (H.cumBall_eq_true_iff (k - 1) x a).mp (Finset.mem_filter.mp haB).2
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff k x b).mpr
                    ⟨s + 1, by omega, by omega, m41_hasWalk_snoc H s x a b hws hab⟩⟩
              have hb_diff : b ∈ H.kOutBall k x \ H.kOutBall (k - 1) x :=
                Finset.mem_sdiff.mpr ⟨hb_in_k, fun h => hbF (Finset.mem_insert_of_mem h)⟩
              rw [Finset.card_eq_zero.mp heq0] at hb_diff; exact Finset.notMem_empty b hb_diff
      exact hcross t x hwalk (Finset.mem_insert_self _ _)
    have hHB1 : H.kOutBall 1 x = H.outNbrs x := by
      ext y; simp only [OrientedDigraph.kOutBall, OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ,
        true_and, OrientedDigraph.cumBall_eq_true_iff]
      constructor
      · rintro ⟨t, h1, h2, hw⟩
        have : t = 1 := by omega
        subst this; obtain ⟨z, hxz, hzy⟩ := hw; change z = y at hzy; exact hzy ▸ hxz
      · intro h; exact ⟨1, le_rfl, le_rfl, ⟨y, h, rfl⟩⟩
    have hs12 := Finset.card_sdiff_add_card_eq_card (hHsub 1 2 (by omega))
    have hs23 := Finset.card_sdiff_add_card_eq_card (hHsub 2 3 (by omega))
    have hs34 := Finset.card_sdiff_add_card_eq_card (hHsub 3 4 (by omega))
    have hs45 := Finset.card_sdiff_add_card_eq_card (hHsub 4 5 (by omega))
    have hL2 : 1 ≤ (H.kOutBall 2 x \ H.kOutBall 1 x).card := hne_Hlayer 2 (by omega) (by omega)
    have hL3 : 1 ≤ (H.kOutBall 3 x \ H.kOutBall 2 x).card := hne_Hlayer 3 (by omega) (by omega)
    have hL4 : 1 ≤ (H.kOutBall 4 x \ H.kOutBall 3 x).card := hne_Hlayer 4 (by omega) (by omega)
    have hL5 : 1 ≤ (H.kOutBall 5 x \ H.kOutBall 4 x).card := hne_Hlayer 5 (by omega) (by omega)
    -- Forces exact profile `(3, 1, 1, 1, 1)`!
    have hB1_eq : (H.kOutBall 1 x).card = (H.outNbrs x).card := congrArg Finset.card hHB1
    have hx_deg3 : (H.outNbrs x).card = 3 := by omega
    have hS2_1 : (H.kOutBall 2 x \ H.kOutBall 1 x).card = 1 := by omega
    have hS3_1 : (H.kOutBall 3 x \ H.kOutBall 2 x).card = 1 := by omega
    obtain ⟨b2, hb2_eq⟩ := Finset.card_eq_one.mp hS2_1
    obtain ⟨b3, hb3_eq⟩ := Finset.card_eq_one.mp hS3_1
    obtain ⟨t, ht_inj, ht_img, ht_ord⟩ := m41_dag_revTopOrder H 3 (H.outNbrs x) hx_deg3
      (m41_subset_dag_of_card_lt_girth (L := 6) H hH_free5 (by omega))
    have ht_mem : ∀ k : Fin 3, t k ∈ H.outNbrs x := fun k => ht_img ▸ Finset.mem_image_of_mem t (Finset.mem_univ k)
    have ht_out_le : ∀ k : Fin 3, (H.outNbrs (t k)).card ≤ k.val + 1 := fun k => by
      have hsub : H.outNbrs (t k) ⊆ insert b2 ((Finset.univ.filter fun j : Fin 3 => j.val < k.val).image t) := fun y hy => by
        have hy2 : y ∈ H.kOutBall 2 x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 x y).mpr
          ⟨2, by omega, by omega, ⟨t k, (Finset.mem_filter.mp (ht_mem k)).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
        by_cases hy1 : y ∈ H.kOutBall 1 x
        · rw [hHB1, ← ht_img] at hy1; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy1
          exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ord k j (Finset.mem_filter.mp hy).2⟩))
        · have hyb2 : y = b2 := Finset.mem_singleton.mp (hb2_eq ▸ Finset.mem_sdiff.mpr ⟨hy2, hy1⟩)
          exact hyb2 ▸ Finset.mem_insert_self _ _
      have hc := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hc2 : ((Finset.univ.filter fun j : Fin 3 => j.val < k.val).image t).card = k.val := by
        rw [Finset.card_image_of_injective _ ht_inj]; exact m41_fin_lt_card k
      omega
    -- Every `t k` reaches `b2` in `≤ 3` steps (since `t 0` is a sink of `S1`, so `t 0 → b2`, and any `t k` reaches a sink of `S1` in `≤ 2` steps)!
    have hreach_b2 : ∀ k : Fin 3, ∃ p, 1 ≤ p ∧ p ≤ 3 ∧ H.hasWalk p (t k) b2 := fun k => by
      have hsink_to_b2 : ∀ j : Fin 3, (∀ r : Fin 3, H.adj (t j) (t r) = false) → H.adj (t j) b2 = true := fun j hsk => by
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (H.outNbrs (t j)).card by have := hH_min1' (t j); omega)
        have hy2 : y ∈ H.kOutBall 2 x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 2 x y).mpr
          ⟨2, by omega, by omega, ⟨t j, (Finset.mem_filter.mp (ht_mem j)).2, ⟨y, (Finset.mem_filter.mp hy).2, rfl⟩⟩⟩⟩
        have hyn1 : y ∉ H.kOutBall 1 x := fun hy1 => by
          rw [hHB1, ← ht_img] at hy1; obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy1
          have hy_adj := (Finset.mem_filter.mp hy).2; rw [hsk r] at hy_adj; exact absurd hy_adj (by decide)
        have hyb2 : y = b2 := Finset.mem_singleton.mp (hb2_eq ▸ Finset.mem_sdiff.mpr ⟨hy2, hyn1⟩)
        exact hyb2 ▸ (Finset.mem_filter.mp hy).2
      have h0sk : ∀ r : Fin 3, H.adj (t 0) (t r) = false := fun r => by
        by_contra h; have := ht_ord 0 r (Bool.eq_true_of_not_eq_false h); omega
      fin_cases k
      · exact ⟨1, le_rfl, by omega, ⟨b2, hsink_to_b2 0 h0sk, rfl⟩⟩
      · by_cases h10 : H.adj (t 1) (t 0) = true
        · exact ⟨2, by omega, by omega, ⟨t 0, h10, ⟨b2, hsink_to_b2 0 h0sk, rfl⟩⟩⟩
        · have h1sk : ∀ r : Fin 3, H.adj (t 1) (t r) = false := fun r => by
            by_contra h; have hr := ht_ord 1 r (Bool.eq_true_of_not_eq_false h)
            have hr0 : r = 0 := Fin.ext (by omega); exact h10 (hr0 ▸ Bool.eq_true_of_not_eq_false h)
          exact ⟨1, le_rfl, by omega, ⟨b2, hsink_to_b2 1 h1sk, rfl⟩⟩
      · by_cases h20 : H.adj (t 2) (t 0) = true
        · exact ⟨2, by omega, by omega, ⟨t 0, h20, ⟨b2, hsink_to_b2 0 h0sk, rfl⟩⟩⟩
        · by_cases h21 : H.adj (t 2) (t 1) = true
          · by_cases h10 : H.adj (t 1) (t 0) = true
            · exact ⟨3, by omega, le_rfl, ⟨t 1, h21, ⟨t 0, h10, ⟨b2, hsink_to_b2 0 h0sk, rfl⟩⟩⟩⟩
            · have h1sk : ∀ r : Fin 3, H.adj (t 1) (t r) = false := fun r => by
                by_contra h; have hr := ht_ord 1 r (Bool.eq_true_of_not_eq_false h)
                have hr0 : r = 0 := Fin.ext (by omega); exact h10 (hr0 ▸ Bool.eq_true_of_not_eq_false h)
              exact ⟨2, by omega, by omega, ⟨t 1, h21, ⟨b2, hsink_to_b2 1 h1sk, rfl⟩⟩⟩
          · have h2sk : ∀ r : Fin 3, H.adj (t 2) (t r) = false := fun r => by
              by_contra h; have hr := ht_ord 2 r (Bool.eq_true_of_not_eq_false h)
              fin_cases r <;> dsimp only at *
              · exact h20 (Bool.eq_true_of_not_eq_false h)
              · exact h21 (Bool.eq_true_of_not_eq_false h)
              · omega
            exact ⟨1, le_rfl, by omega, ⟨b2, hsink_to_b2 2 h2sk, rfl⟩⟩
    have hb2_out : H.outNbrs b2 = {b3} := by
      have hsub : H.outNbrs b2 ⊆ {b3} := fun y hy => by
        have hb2_2 : b2 ∈ H.kOutBall 2 x := (Finset.mem_sdiff.mp (hb2_eq ▸ Finset.mem_singleton_self b2)).1
        have hy3 : y ∈ H.kOutBall 3 x := by
          obtain ⟨s, hs1, hs2, hw⟩ := (H.cumBall_eq_true_iff 2 x b2).mp (Finset.mem_filter.mp hb2_2).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 3 x y).mpr
            ⟨s + 1, by omega, by omega, m41_hasWalk_snoc H s x b2 y hw (Finset.mem_filter.mp hy).2⟩⟩
        have hyn2 : y ∉ H.kOutBall 2 x := fun hy2 => by
          by_cases hy1 : y ∈ H.kOutBall 1 x
          · rw [hHB1, ← ht_img] at hy1; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨p, hp1, hp3, hwk⟩ := hreach_b2 k
            exact hH_free5 ⟨p + 1, by omega, by omega, t k, m41_hasWalk_snoc H p (t k) b2 (t k) hwk (Finset.mem_filter.mp hy).2⟩
          · have : y = b2 := Finset.mem_singleton.mp (hb2_eq ▸ Finset.mem_sdiff.mpr ⟨hy2, hy1⟩)
            subst this; have := (Finset.mem_filter.mp hy).2; rw [H.irrefl] at this; cases this
        exact hb3_eq ▸ Finset.mem_sdiff.mpr ⟨hy3, hyn2⟩
      exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hH_min1' b2)
    have hb2_b3 : H.adj b2 b3 = true := m41_adj_of_mem_outNbrs (hb2_out.symm ▸ Finset.mem_singleton_self b3)
    have hb3_deg1 : (H.outNbrs b3).card = 1 := by
      have hS4_1 : (H.kOutBall 4 x \ H.kOutBall 3 x).card = 1 := by omega
      have hsub : H.outNbrs b3 ⊆ H.kOutBall 4 x \ H.kOutBall 3 x := fun y hy => by
        have hb3_3 : b3 ∈ H.kOutBall 3 x := (Finset.mem_sdiff.mp (hb3_eq ▸ Finset.mem_singleton_self b3)).1
        have hy4 : y ∈ H.kOutBall 4 x := by
          obtain ⟨s, hs1, hs3, hw⟩ := (H.cumBall_eq_true_iff 3 x b3).mp (Finset.mem_filter.mp hb3_3).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 4 x y).mpr
            ⟨s + 1, by omega, by omega, m41_hasWalk_snoc H s x b3 y hw (Finset.mem_filter.mp hy).2⟩⟩
        have hyn3 : y ∉ H.kOutBall 3 x := fun hy3 => by
          by_cases hy1 : y ∈ H.kOutBall 1 x
          · rw [hHB1, ← ht_img] at hy1; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy1
            obtain ⟨p, hp1, hp3, hwk⟩ := hreach_b2 k
            exact hH_free5 ⟨p + 2, by omega, by omega, t k,
              m41_hasWalk_snoc H (p + 1) (t k) b3 (t k) (m41_hasWalk_snoc H p (t k) b2 b3 hwk hb2_b3) (Finset.mem_filter.mp hy).2⟩
          · by_cases hy2 : y ∈ H.kOutBall 2 x
            · have hyb2 : y = b2 := Finset.mem_singleton.mp (hb2_eq ▸ Finset.mem_sdiff.mpr ⟨hy2, hy1⟩)
              rw [hyb2] at hy; have := (Finset.mem_filter.mp hy).2; rw [H.antisymm b2 b3 hb2_b3] at this; cases this
            · have hyb3 : y = b3 := Finset.mem_singleton.mp (hb3_eq ▸ Finset.mem_sdiff.mpr ⟨hy3, hy2⟩)
              rw [hyb3] at hy; have := (Finset.mem_filter.mp hy).2; rw [H.irrefl] at this; cases this
        exact Finset.mem_sdiff.mpr ⟨hy4, hyn3⟩
      have hle := (Finset.card_le_card hsub).trans (le_of_eq hS4_1); have := hH_min1' b3; omega
    -- Sum `e(v) = 4 - d_H^+(v)` over the 6 distinct vertices `{x, t 0, t 1, t 2, b2, b3}`: `≥ 1 + 3 + 2 + 1 + 3 + 3 = 13 > 12`!
    let Six : Finset (Fin S.card) := {x, t 0, t 1, t 2, b2, b3}
    have hne_xt : ∀ k : Fin 3, x ≠ t k := fun k h => by have := (Finset.mem_filter.mp (ht_mem k)).2; rw [← h, H.irrefl] at this; cases this
    have hne_xb2 : x ≠ b2 := fun h => by
      have hb2_2 := (Finset.mem_sdiff.mp (hb2_eq ▸ Finset.mem_singleton_self b2)).1
      obtain ⟨s, hs1, hs2, hw⟩ := (H.cumBall_eq_true_iff 2 x b2).mp (Finset.mem_filter.mp hb2_2).2
      exact hH_free5 ⟨s, hs1, by omega, x, h ▸ hw⟩
    have hne_xb3 : x ≠ b3 := fun h => by
      have hb3_3 := (Finset.mem_sdiff.mp (hb3_eq ▸ Finset.mem_singleton_self b3)).1
      obtain ⟨s, hs1, hs3, hw⟩ := (H.cumBall_eq_true_iff 3 x b3).mp (Finset.mem_filter.mp hb3_3).2
      exact hH_free5 ⟨s, hs1, by omega, x, h ▸ hw⟩
    have hne_tb2 : ∀ k : Fin 3, t k ≠ b2 := fun k h =>
      (Finset.mem_sdiff.mp (hb2_eq ▸ Finset.mem_singleton_self b2)).2 (hHB1.symm ▸ (h ▸ ht_mem k))
    have hne_tb3 : ∀ k : Fin 3, t k ≠ b3 := fun k h =>
      (Finset.mem_sdiff.mp (hb3_eq ▸ Finset.mem_singleton_self b3)).2 (hHsub 1 2 (by omega) (hHB1.symm ▸ (h ▸ ht_mem k)))
    have hne_b23 : b2 ≠ b3 := fun h => by rw [h, H.irrefl] at hb2_b3; cases hb2_b3
    have ht01 : t 0 ≠ t 1 := fun h => absurd (ht_inj h) (by decide)
    have ht02 : t 0 ≠ t 2 := fun h => absurd (ht_inj h) (by decide)
    have ht12 : t 1 ≠ t 2 := fun h => absurd (ht_inj h) (by decide)
    have hsum6 : ∑ i ∈ Six, (G.outNbrs (eS i).1 ∩ B).card ≤ 12 :=
      (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans hcut_le12'
    rw [show Six = {x, t 0, t 1, t 2, b2, b3} from rfl,
      Finset.sum_insert (by simp [hne_xt 0, hne_xt 1, hne_xt 2, hne_xb2, hne_xb3]),
      Finset.sum_insert (by simp [ht01, ht02, hne_tb2 0, hne_tb3 0]),
      Finset.sum_insert (by simp [ht12, hne_tb2 1, hne_tb3 1]),
      Finset.sum_insert (by simp [hne_tb2 2, hne_tb3 2]),
      Finset.sum_pair hne_b23] at hsum6
    have hd_x := hdeg_S' x; have hd_0 := hdeg_S' (t 0); have hd_1 := hdeg_S' (t 1); have hd_2 := hdeg_S' (t 2)
    have hd_b2 := hdeg_S' b2; have hd_b3 := hdeg_S' b3
    have ho0 := ht_out_le 0; have ho1 := ht_out_le 1; have ho2 := ht_out_le 2
    have hob2 : (H.outNbrs b2).card = 1 := by rw [hb2_out]; rfl
    omega
  exact hW_no_A1

private lemma m41_fourReg5_kappa3_false {m : ℕ} (G : OrientedDigraph m) (hm21 : 21 ≤ m)
    (hfreeG : ¬G.hasDirectedCycleLe 5) (hregG : G.DoublyRegular 4)
    (hscG : ∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b)
    (hall : ∀ u : Fin m, (G.kOutBall 5 u).card < 20)
    (S : Finset (Fin m)) (hS_ne : S.Nonempty) (hT_ne : (extSet G S).Nonempty)
    (hB_card : (outBdry G S).card = 3) (hT_ge9 : 9 ≤ (extSet G S).card)
    (hκ_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → 3 ≤ (outBdry G X).card)
    (hS_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → (outBdry G X).card = 3 → S.card ≤ X.card)
    (hdeg_S : ∀ i : Fin S.card, ((inducedDigraph G (fun r : Fin S.card => (S.equivFin.symm r).1)).outNbrs i).card +
      (G.outNbrs (S.equivFin.symm i).1 ∩ outBdry G S).card = 4)
    (hex_outB : ∃ i0 : Fin S.card, 1 ≤ (G.outNbrs (S.equivFin.symm i0).1 ∩ outBdry G S).card) : False := by
  let B := outBdry G S
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let H : OrientedDigraph S.card := inducedDigraph G (fun i => (eS i).1)
  have hH_free5 : ¬H.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe G _ hfreeG
  have hB_card' : B.card = 3 := hB_card
  have hdeg_S' : ∀ i : Fin S.card, (H.outNbrs i).card + (G.outNbrs (eS i).1 ∩ B).card = 4 := hdeg_S
  obtain ⟨hH_sc, hH_min1, hS_ge6, hatom⟩ :=
    m41_fourReg5_kappa3_atom G hm21 hfreeG hregG hscG hall S hS_ne hT_ne hB_card hT_ge9 hκ_min hS_min
  have hH_min1' : ∀ i : Fin S.card, 1 ≤ (H.outNbrs i).card := hH_min1
  have hatom' : ∀ i : Fin S.card, (H.kOutBall 5 i).card + (G.kOutBall 5 (eS i).1 ∩ B).card ≤ 10 := hatom
  -- Step 3: `A1 = {i : (H.outNbrs i).card = 1}` is nonempty!
  let A1 := Finset.univ.filter fun i : Fin S.card => (H.outNbrs i).card = 1
  have hA1_ne : A1.Nonempty := by
    by_contra hem
    have hH_m2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
      have h1 := hH_min1' i
      have hne1 : (H.outNbrs i).card ≠ 1 := fun h => hem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
      omega
    obtain ⟨i0, hi0⟩ := hex_outB
    have hi0' : 1 ≤ (G.outNbrs (eS i0).1 ∩ B).card := hi0
    have h10 := deltaOutGe2_allM_kOutBall_ge_twoM 5 (by omega) H hH_free5 hH_m2 i0
    have hB1 : 1 ≤ (G.kOutBall 5 (eS i0).1 ∩ B).card := hi0'.trans (Finset.card_le_card fun b hb =>
      Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 (eS i0).1 b).mpr
        ⟨1, le_rfl, by omega, ⟨b, (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2, rfl⟩⟩⟩, (Finset.mem_inter.mp hb).2⟩)
    have := hatom' i0; omega
  -- Helper: total cut `∑ i : Fin S.card, (G.outNbrs (eS i).1 ∩ B).card ≤ 12`!
  have hcut_le12 : ∑ i : Fin S.card, (G.outNbrs (eS i).1 ∩ B).card ≤ 12 := by
    have hrew : ∑ i : Fin S.card, (G.outNbrs (eS i).1 ∩ B).card =
        ∑ b ∈ B, (Finset.univ.filter fun i : Fin S.card => G.adj (eS i).1 b = true).card := by
      have h1 : ∀ i : Fin S.card, (G.outNbrs (eS i).1 ∩ B).card = ∑ b ∈ B, if G.adj (eS i).1 b = true then 1 else 0 := fun i => by
        rw [← Finset.card_filter]; congr 1; ext b; simp [OrientedDigraph.outNbrs, Finset.mem_inter, and_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => (Finset.card_filter _ _).symm
    rw [hrew]
    have hle4 : ∀ b ∈ B, (Finset.univ.filter fun i : Fin S.card => G.adj (eS i).1 b = true).card ≤ 4 := fun b _ => by
      have hinj : (Finset.univ.filter fun i : Fin S.card => G.adj (eS i).1 b = true).card ≤ (G.inNbrs b).card :=
        Finset.card_le_card_of_injOn (fun i => (eS i).1)
          (fun i hi => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
      have := m41_inCard_reg hregG b; omega
    exact (Finset.sum_le_sum hle4).trans (by rw [Finset.sum_const, smul_eq_mul, hB_card'])
  let W := Finset.univ.filter fun i : Fin S.card => 3 ≤ (H.outNbrs i).card
  have hW_no_A1 := m41_fourReg5_kappa3_W_no_A1 G S hB_card hH_free5 hdeg_S hH_sc hH_min1 hS_ge6 hatom hcut_le12
  -- Second: `W = ∅`!
  have hW_empty : W = ∅ := by
    by_contra hWne
    obtain ⟨v0, hv0W⟩ := Finset.nonempty_iff_ne_empty.mpr hWne
    obtain ⟨u0, hu0A1⟩ := hA1_ne
    have hv0_ne : v0 ≠ u0 := (hW_no_A1 v0 hv0W u0 hu0A1).1
    obtain ⟨t, _, hwalk⟩ := hH_sc v0 u0 hv0_ne
    have hex_arc : ∃ v ∈ W, ∃ r : Fin S.card, r ∉ W ∧ H.adj v r = true := by
      have hgo : ∀ (s : ℕ) (a : Fin S.card), H.hasWalk s a u0 → a ∈ W → ∃ v ∈ W, ∃ r, r ∉ W ∧ H.adj v r = true := by
        intro s; induction s with
        | zero => intro a h1 h2; change a = u0 at h1; exact absurd h1 (hW_no_A1 a h2 u0 hu0A1).1
        | succ s ih =>
            intro a ⟨b, hab, hbu⟩ haW
            by_cases hbW : b ∈ W
            · exact ih b hbu hbW
            · exact ⟨a, haW, b, hbW, hab⟩
      exact hgo t v0 hwalk hv0W
    obtain ⟨v, hvW, r, hrnW, hvr⟩ := hex_arc
    have hr_notA1 : r ∉ A1 := fun hrA1 =>
      (hW_no_A1 v hvW r hrA1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (H.cumBall_eq_true_iff 4 v r).mpr ⟨1, le_rfl, by omega, ⟨r, hvr, rfl⟩⟩⟩)
    have hr_deg2 : (H.outNbrs r).card = 2 := by
      have h1 := hH_min1' r
      have hne1 : (H.outNbrs r).card ≠ 1 := fun h => hr_notA1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hn3 : ¬(3 ≤ (H.outNbrs r).card) := fun h => hrnW (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      omega
    have hr_e2 : (G.outNbrs (eS r).1 ∩ B).card = 2 := by have := hdeg_S' r; omega
    have hB_v_ge2 : 2 ≤ (G.kOutBall 5 (eS v).1 ∩ B).card := by
      have hsub : G.outNbrs (eS r).1 ∩ B ⊆ G.kOutBall 5 (eS v).1 ∩ B := fun b hb =>
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (G.cumBall_eq_true_iff 5 (eS v).1 b).mpr
          ⟨2, by omega, by omega, ⟨(eS r).1, hvr, ⟨b, (Finset.mem_filter.mp (Finset.mem_inter.mp hb).1).2, rfl⟩⟩⟩⟩,
          (Finset.mem_inter.mp hb).2⟩
      exact hr_e2 ▸ Finset.card_le_card hsub
    have hB4_le8 : (H.kOutBall 4 v).card ≤ 8 := by
      have hle : (H.kOutBall 4 v).card ≤ (H.kOutBall 5 v).card := Finset.card_le_card fun y hy => by
        obtain ⟨s, hs1, hs4, hw⟩ := (H.cumBall_eq_true_iff 4 v y).mp (Finset.mem_filter.mp hy).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (H.cumBall_eq_true_iff 5 v y).mpr ⟨s, hs1, by omega, hw⟩⟩
      have := hatom' v; omega
    have hball2 : ∀ y ∈ H.kOutBall 3 v, 2 ≤ (H.outNbrs y).card := fun y hy => by
      have h1 := hH_min1' y
      have hne1 : (H.outNbrs y).card ≠ 1 := fun h => by
        have hyA1 : y ∈ A1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        obtain ⟨s, hs1, hs3, hw⟩ := (H.cumBall_eq_true_iff 3 v y).mp (Finset.mem_filter.mp hy).2
        exact (hW_no_A1 v hvW y hyA1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (H.cumBall_eq_true_iff 4 v y).mpr ⟨s, hs1, by omega, hw⟩⟩)
      omega
    have hB4_ge9 := allM_universal_pointwise_plus_one 4 (by omega) H hH_free5 v (Finset.mem_filter.mp hvW).2 hball2
    omega
  -- Step 5: `W = ∅` ⇒ every `i : Fin S.card` has `2 ≤ e(i)` and `u0 ∈ A1` has `e(u0) = 3` ⇒ `2 * S.card + 1 ≤ 12 ⇒ S.card ≤ 5 < 6`!
  obtain ⟨u0, hu0⟩ := hA1_ne
  have hpt : ∀ i : Fin S.card, 2 + (if i = u0 then 1 else 0) ≤ (G.outNbrs (eS i).1 ∩ B).card := fun i => by
    have hd := hdeg_S' i
    have hn3 : ¬(3 ≤ (H.outNbrs i).card) := fun h3 => by
      have : i ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
      rw [hW_empty] at this; exact Finset.notMem_empty i this
    split_ifs with h
    · subst h; have := (Finset.mem_filter.mp hu0).2; omega
    · omega
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm,
    Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ u0)] at hs
  omega

private lemma m41_fourReg5_sc_fwd (m : ℕ) (G : OrientedDigraph m) (hm : 0 < m)
    (hfreeG : ¬G.hasDirectedCycleLe 5) (hregG : G.DoublyRegular 4)
    (hscG : ∀ a b : Fin m, a ≠ b → ∃ t : ℕ, 1 ≤ t ∧ G.hasWalk t a b) :
    ∃ u : Fin m, 20 ≤ (G.kOutBall 5 u).card := by
  have hm21 : 21 ≤ m := fourRegular_qfree4_unweighted_pb4_and_ch5.2 hm G hfreeG hregG
  by_contra hall; push Not at hall
  have hsmall_frag := m41_fourReg5_small_frag G hm21 hfreeG hregG hscG hall
  have hκ_ex : ∃ k : ℕ, ∃ X : Finset (Fin m), X.Nonempty ∧ (extSet G X).Nonempty ∧ (outBdry G X).card = k := by
    let u0 : Fin m := ⟨0, hm⟩
    obtain ⟨j, _, _, _, _, _, hTne⟩ := hsmall_frag u0
    let X0 : Finset (Fin m) := insert u0 (G.kOutBall (j - 1) u0)
    refine ⟨(outBdry G X0).card, X0, Finset.insert_nonempty u0 _, ?_, rfl⟩
    exact hTne
  let κ := @Nat.find _ (Classical.decPred _) hκ_ex
  have hκ_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → κ ≤ (outBdry G X).card := fun X hX hT =>
    @Nat.find_min' _ (Classical.decPred _) hκ_ex _ ⟨X, hX, hT, rfl⟩
  have hκ_le3 : κ ≤ 3 := by
    let u0 : Fin m := ⟨0, hm⟩
    obtain ⟨j, _, _, _, _, hb3, hTne⟩ := hsmall_frag u0
    exact (hκ_min _ (Finset.insert_nonempty u0 _) hTne).trans hb3
  have hS_ex : ∃ s : ℕ, ∃ X : Finset (Fin m), X.Nonempty ∧ (extSet G X).Nonempty ∧ (outBdry G X).card = κ ∧ X.card = s := by
    obtain ⟨X, hX, hT, hB⟩ := @Nat.find_spec _ (Classical.decPred _) hκ_ex
    exact ⟨X.card, X, hX, hT, hB, rfl⟩
  obtain ⟨S, hS_ne, hT_ne, hB_card, hS_card⟩ := @Nat.find_spec _ (Classical.decPred _) hS_ex
  have hS_min : ∀ X : Finset (Fin m), X.Nonempty → (extSet G X).Nonempty → (outBdry G X).card = κ → S.card ≤ X.card :=
    fun X hX hT hB => hS_card ▸ @Nat.find_min' _ (Classical.decPred _) hS_ex _ ⟨X, hX, hT, hB, rfl⟩
  have hκ_ge1 : 1 ≤ κ := by
    obtain ⟨a, ha⟩ := hS_ne; obtain ⟨z, hz⟩ := hT_ne
    have haz : a ≠ z := fun heq => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (heq ▸ ha))
    obtain ⟨t, _, hwalk⟩ := hscG a z haz
    by_contra h0
    have hcross : ∀ (r : ℕ) (x : Fin m), G.hasWalk r x z → x ∈ S → False := by
      intro r; induction r with
      | zero => intro x h1 h2; change x = z at h1; exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (h1 ▸ h2))
      | succ r ih =>
          intro x ⟨y, hxy, hyz⟩ hxS
          by_cases hyS : y ∈ S
          · exact ih y hyz hyS
          · have hyB : y ∈ outBdry G S := Finset.mem_sdiff.mpr
              ⟨Finset.mem_biUnion.mpr ⟨x, hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩⟩, hyS⟩
            have := Finset.card_pos.mpr ⟨y, hyB⟩; dsimp only [κ] at h0 hB_card; omega
    exact hcross t a hwalk ha
  let B := outBdry G S
  let T := extSet G S
  have hT_ext_bd : 60 ≤ 4 * T.card + 8 * κ :=
    dRegular_qfree_exterior_bound (d := 4) (k := 5) (a := κ) (by omega) (by omega) G hfreeG hregG S hκ_ge1 (by omega) hB_card hT_ne
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let H : OrientedDigraph S.card := inducedDigraph G (fun i => (eS i).1)
  have hH_free5 : ¬H.hasDirectedCycleLe 5 := inducedDigraph_not_hasDirectedCycleLe G _ hfreeG
  have hdeg_S : ∀ i : Fin S.card, (H.outNbrs i).card + (G.outNbrs (eS i).1 ∩ B).card = 4 := fun i => by
    have hdisj : Disjoint (G.outNbrs (eS i).1 ∩ S) (G.outNbrs (eS i).1 ∩ B) := Finset.disjoint_left.mpr fun y h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have hu : (G.outNbrs (eS i).1 ∩ S) ∪ (G.outNbrs (eS i).1 ∩ B) = G.outNbrs (eS i).1 := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter, B, outBdry, Finset.mem_sdiff, Finset.mem_biUnion]
      exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1), fun hy =>
        if hyS : y ∈ S then Or.inl ⟨hy, hyS⟩ else Or.inr ⟨hy, ⟨(eS i).1, (eS i).2, hy⟩, hyS⟩⟩
    have hHeq : (H.outNbrs i).card = (G.outNbrs (eS i).1 ∩ S).card := by
      refine Finset.card_bij (fun j _ => (eS j).1) (fun j hj => Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, (eS j).2⟩)
        (fun _ _ _ _ h => eS.injective (Subtype.ext h)) (fun y hy => ⟨eS.symm ⟨y, (Finset.mem_inter.mp hy).2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change G.adj (eS i).1 (eS (eS.symm ⟨y, (Finset.mem_inter.mp hy).2⟩)).1 = true
            rw [eS.apply_symm_apply]; exact (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2⟩,
          congrArg Subtype.val (eS.apply_symm_apply _)⟩)
    rw [hHeq, ← Finset.card_union_of_disjoint hdisj, hu]; exact m41_outCard_reg hregG (eS i).1
  have hlift : ∀ (i : Fin S.card), 4 * (G.outNbrs (eS i).1 ∩ B).card ≤ T.card → (H.kOutBall 5 i).card + 5 * (G.outNbrs (eS i).1 ∩ B).card ≤ (G.kOutBall 5 (eS i).1).card := fun i h4e =>
    m41_fourReg5_lift G S hS_ne κ hB_card hκ_min i h4e
  have hex_outB : ∃ i0 : Fin S.card, 1 ≤ (G.outNbrs (eS i0).1 ∩ B).card := by
    obtain ⟨b, hbB⟩ := Finset.card_pos.mp (show 0 < B.card by change 0 < (outBdry G S).card; omega)
    obtain ⟨x, hxS, hxb⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hbB).1
    refine ⟨eS.symm ⟨x, hxS⟩, Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr ⟨?_, hbB⟩⟩⟩
    rw [eS.apply_symm_apply]; exact hxb
  have hB_eq : B.card = κ := hB_card
  by_cases hκ1 : κ = 1
  · have hH_m3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by
      have := hdeg_S i; have hle := Finset.card_le_card (Finset.inter_subset_right : G.outNbrs (eS i).1 ∩ B ⊆ B)
      omega
    obtain ⟨i0, hi0⟩ := hex_outB
    have h15 := deltaOutGe3_qfree5_fiveBall_ge_fifteen.1 H hH_free5 hH_m3 i0
    have hle1 : (G.outNbrs (eS i0).1 ∩ B).card ≤ 1 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega : B.card ≤ 1)
    have h20 := hlift i0 (by omega)
    have := hall (eS i0).1; omega
  by_cases hκ2 : κ = 2
  · have hH_m2 : ∀ i : Fin S.card, 2 ≤ (H.outNbrs i).card := fun i => by
      have := hdeg_S i; have hle := Finset.card_le_card (Finset.inter_subset_right : G.outNbrs (eS i).1 ∩ B ⊆ B)
      omega
    by_cases hex2 : ∃ i0 : Fin S.card, 2 ≤ (G.outNbrs (eS i0).1 ∩ B).card
    · obtain ⟨i0, hi0⟩ := hex2
      have hle2 : (G.outNbrs (eS i0).1 ∩ B).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans (by omega : B.card ≤ 2)
      have h10 := deltaOutGe2_allM_kOutBall_ge_twoM 5 (by omega) H hH_free5 hH_m2 i0
      have h20 := hlift i0 (by omega); have := hall (eS i0).1; omega
    · push Not at hex2
      have hH_m3 : ∀ i : Fin S.card, 3 ≤ (H.outNbrs i).card := fun i => by have := hdeg_S i; have := hex2 i; omega
      obtain ⟨i0, hi0⟩ := hex_outB
      have h15 := deltaOutGe3_qfree5_fiveBall_ge_fifteen.1 H hH_free5 hH_m3 i0
      have hle1 : (G.outNbrs (eS i0).1 ∩ B).card ≤ 1 := by have := hex2 i0; omega
      have h20 := hlift i0 (by omega); have := hall (eS i0).1; omega
  have hκ3 : κ = 3 := by omega
  have hT_ge9 : 9 ≤ (extSet G S).card := by change 9 ≤ T.card; omega
  exact m41_fourReg5_kappa3_false G hm21 hfreeG hregG hscG hall S hS_ne hT_ne (hB_card.trans hκ3) hT_ge9
    (fun X hX hT => hκ3 ▸ hκ_min X hX hT) (fun X hX hT hB => hS_min X hX hT (hB.trans hκ3.symm)) hdeg_S hex_outB

/-- **All-`n` `4`-Regular `QFree(5)` Unweighted `PB(5)` & Self-Contained `4`-Regular `CH(6)` (`V59` Thm 6B):**
    1. Every finite nonempty doubly `4`-regular `QFree(5)` digraph `D` satisfies unweighted `PB(5)`:
       `(∃ u, 20 ≤ (D.kOutBall 5 u).card) ∧ (∃ v, 20 ≤ (D.kInBall 5 v).card)`;
    2. Every finite nonempty doubly `4`-regular `QFree(6)` digraph has order `25 ≤ n`! -/
theorem fourRegular_qfree5_pb5_and_ch6 :
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 → D.DoublyRegular 4 →
      (∃ u : Fin n, 20 ≤ (D.kOutBall 5 u).card) ∧ (∃ v : Fin n, 20 ≤ (D.kInBall 5 v).card)) ∧
    (∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 6 → D.DoublyRegular 4 → 25 ≤ n) := by
  have hfwd : ∀ {n : ℕ}, 0 < n → ∀ (D : OrientedDigraph n), ¬D.hasDirectedCycleLe 5 → D.DoublyRegular 4 →
      ∃ u : Fin n, 20 ≤ (D.kOutBall 5 u).card := fun {n} hn D hfree hreg => by
    obtain ⟨C, hCne, _, _, hGreg, hGsc⟩ := m41_dRegular_exists_sc_component hn D hreg
    let eC : Fin C.card ≃ C := C.equivFin.symm
    let G : OrientedDigraph C.card := inducedDigraph D (fun i => (eC i).1)
    obtain ⟨u0, hu0⟩ := m41_fourReg5_sc_fwd C.card G hCne.card_pos
      (inducedDigraph_not_hasDirectedCycleLe D (fun i => (eC i).1) hfree) hGreg hGsc
    refine ⟨(eC u0).1, hu0.trans (Finset.card_le_card_of_injOn (fun a => (eC a).1) (fun a ha => ?_)
      (fun _ _ _ _ h => eC.injective (Subtype.ext h)))⟩
    obtain ⟨t, h1, h2, hw⟩ := (G.cumBall_eq_true_iff 5 u0 a).mp (Finset.mem_filter.mp ha).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (D.cumBall_eq_true_iff 5 (eC u0).1 (eC a).1).mpr ⟨t, h1, h2, inducedDigraph_hasWalk D (fun i => (eC i).1) t u0 a hw⟩⟩
  refine ⟨fun hn D hfree hreg => ⟨hfwd hn D hfree hreg, ?_⟩, fun hn D hfree6 hreg => ?_⟩
  · have hreg_rev : D.rev.DoublyRegular 4 :=
      ⟨fun w => by unfold OrientedDigraph.outDeg; rw [OrientedDigraph.rev_outNbrs]; exact m41_inCard_reg hreg w,
       fun w => by unfold OrientedDigraph.inDeg; rw [OrientedDigraph.rev_inNbrs]; exact m41_outCard_reg hreg w⟩
    obtain ⟨v, hv⟩ := hfwd hn D.rev
      (fun ⟨t, h1, h2, w, hw⟩ => hfree ⟨t, h1, h2, w, (m41Rev_hasWalk_iff D t w w).mp hw⟩) hreg_rev
    refine ⟨v, hv.trans (Finset.card_le_card fun x hx => ?_)⟩
    obtain ⟨t, ht1, ht5, hw⟩ := (D.rev.cumBall_eq_true_iff 5 v x).mp (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 5 x v).mpr ⟨t, ht1, ht5, (m41Rev_hasWalk_iff D t v x).mp hw⟩⟩
  · have hreg_rev : D.rev.DoublyRegular 4 :=
      ⟨fun w => by unfold OrientedDigraph.outDeg; rw [OrientedDigraph.rev_outNbrs]; exact m41_inCard_reg hreg w,
       fun w => by unfold OrientedDigraph.inDeg; rw [OrientedDigraph.rev_inNbrs]; exact m41_outCard_reg hreg w⟩
    obtain ⟨v, hv⟩ := hfwd hn D.rev
      (fun ⟨t, h1, h2, w, hw⟩ => hfree6 ⟨t, h1, by omega, w, (m41Rev_hasWalk_iff D t w w).mp hw⟩) hreg_rev
    have hB5 : 20 ≤ (D.kInBall 5 v).card := hv.trans (Finset.card_le_card fun x hx => by
      obtain ⟨t, ht1, ht5, hw⟩ := (D.rev.cumBall_eq_true_iff 5 v x).mp (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_eq_true_iff 5 x v).mpr ⟨t, ht1, ht5, (m41Rev_hasWalk_iff D t v x).mp hw⟩⟩)
    have hdisj : Disjoint (D.outNbrs v) (D.kInBall 5 v) := Finset.disjoint_left.mpr fun x h1 h2 => by
      obtain ⟨t, ht1, ht5, hw⟩ := (D.cumBall_eq_true_iff 5 x v).mp (Finset.mem_filter.mp h2).2
      exact hfree6 ⟨t + 1, by omega, by omega, v, ⟨x, (Finset.mem_filter.mp h1).2, hw⟩⟩
    have hv_not : v ∉ D.outNbrs v ∪ D.kInBall 5 v := fun h => by
      rcases Finset.mem_union.mp h with h1 | h2
      · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
      · obtain ⟨t, ht1, ht5, hw⟩ := (D.cumBall_eq_true_iff 5 v v).mp (Finset.mem_filter.mp h2).2
        exact hfree6 ⟨t, ht1, by omega, v, hw⟩
    have hc := Finset.card_le_univ (insert v (D.outNbrs v ∪ D.kInBall 5 v))
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hc
    have := m41_outCard_reg hreg v; omega

end DATG.Capstone



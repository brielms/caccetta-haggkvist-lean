/-
  LeanCH/DATG/SixRegularCH4AndBHall.lean
  Stage `§5.20` (Cycle 3) Modular Leaf Module #1:
  - **Part 1 — Capacity-Split & Exact Integral Matching Equivalences (`Lemma S1-0` & `Prop C3-P1`):**
    `bHall_of_capacity_split`, `bMHall_of_capacity_split`, `HasBMHallMatching`,
    `bMHallHolds_iff_hasBMHallMatching`, `HallPredHolds`, `HallSuccHolds`,
    `hallPred_implies_bHall`, `hallSucc_implies_bHall`,
    `hallPred_implies_bMHall`, `hallSucc_implies_bMHall`.
  - **Part 2 — Unconditional All-`n` `6`-Regular `CH(4)` (`Thm S1-5`):**
    `dRegular_qfree_pred2_eqc2` (`∀ d ≥ 5`, `d`-reg `QFree(d - 2)` ⇒ `EQC(2)`),
    `five_regular_qfree3_eqc2`, and `six_regular_CH4_unconditional` (`25 ≤ n`).
  - **Part 3 — Universal Abelian Cayley `BHall`, `EQC(2)`, `CH(4)` & Regular Closures (`Slot 2 Thms 1–3`):**
    `abelian_qfree2_sumset_hall` (20-line Kneser induction via `kneser_two`),
    `abelianCayleyDigraph`, `abelian_qfree2_cayley_bHall`, `abelian_qfree2_cayley_eqc2`,
    `abelian_qfree4_cayley_CH4` (exact order bound `4|S| + 1 ≤ |G|`, `WeightedCHAt 4 D`,
    and uniform-Eulerian `EQC(2)` / quadratic `CH(4)` bound),
    `dInRegular_acyclicNbr_hallPred_and_bHall`, `dOutRegular_acyclicNbr_hallSucc_and_bHall`,
    `dRegular_qfree_d_bHall`, `IsTournament`, and `regTournament_le9_hallPred`.
  - **Part 4 — Combinatorial `BHall`/`BMHall` Family Closures & `L-DEL1` (`Thms S1-1..S1-4(b), S1-6(1)`):**
    `poset_bUnifHall_and_bMHall`, `poset_bMHall`, `poset_strict_linial_shoshani`,
    `regTournament_bHall`, `maxDeg2_eulerian_bHall`, `dRegular_qfree_pred_bHall`,
    and `bMHall_L_DEL1`.

  Part of the modularized `DATG.Capstone` theorem catalog.
-/
import LeanCH.DATG.BHallAndDetuning
import LeanCH.DATG.AllQComplementaryGames

open scoped BigOperators Classical
open Finset

namespace DATG.Capstone

/-! ==========================================================================
    §5.20A. Unconditional `6`-Regular `CH(4)`, Universal Abelian Cayley
            `BHall` / `EQC(2)` / `CH(4)`, Combinatorial Family Closures,
            and `BMHall` `L-DEL1`
    ========================================================================== -/

/-! ### Part 0 — Basic `rev`, Cycle Extraction, and Capacity-Split Helpers -/

private lemma s20_rev_hasWalk_iff {n : ℕ} (D : OrientedDigraph n) :
    ∀ (t : ℕ) (u v : Fin n), D.rev.hasWalk t u v ↔ D.hasWalk t v u := by
  intro t; induction t with
  | zero => intro u v; exact ⟨fun h => h.symm, fun h => h.symm⟩
  | succ t ih =>
      intro u v; constructor
      · rintro ⟨w, huw, hwv⟩
        exact D.hasWalk_trans ((ih w v).mp hwv) ⟨u, huw, rfl⟩
      · intro hw
        have hlast : ∀ (s : ℕ) (a b : Fin n), D.hasWalk (s + 1) a b →
            ∃ z : Fin n, D.hasWalk s a z ∧ D.adj z b = true := by
          intro s; induction s with
          | zero => intro a b ⟨z, haz, hzb⟩; change z = b at hzb; subst z; exact ⟨a, rfl, haz⟩
          | succ s ihs =>
              intro a b ⟨z, haz, hzb⟩
              obtain ⟨w, hzw, hwb⟩ := ihs z b hzb
              exact ⟨w, ⟨z, haz, hzw⟩, hwb⟩
        obtain ⟨z, hvz, hzu⟩ := hlast t v u hw
        exact ⟨z, hzu, (ih z v).mpr hvz⟩

private lemma s20_rev_twoBallSet {n : ℕ} (D : OrientedDigraph n) :
    ∀ p : Fin n × Fin n, p ∈ twoBallSet D.rev ↔ (p.2, p.1) ∈ twoBallSet D := fun ⟨u, v⟩ => by
  simp only [twoBallSet, Finset.mem_filter, Finset.mem_univ, true_and,
    OrientedDigraph.cumBall_eq_true_iff]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    s20_rev_hasWalk_iff D t u v

private lemma s20_rev_bHall_iff {n : ℕ} (D : OrientedDigraph n) :
    BHallHolds D.rev ↔ BHallHolds D := by
  have haux : ∀ (E : OrientedDigraph n), BHallHolds E → BHallHolds E.rev := fun E hE W hW => by
    let W' : Finset (Fin n × Fin n) := W.image Prod.swap
    have hW'_sub : W' ⊆ twoBallSet E := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (s20_rev_twoBallSet E q).mp (hW hq)
    have hW'_card : W'.card = W.card :=
      Finset.card_image_of_injective W Prod.swap_injective
    have hFP : (bHallFP E.rev W).card = (bHallFQ E W').card := by
      refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro ⟨u, v⟩ hp
        obtain ⟨huv, hmem, hout⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv,
          Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩,
          fun w hw => Finset.mem_image.mpr ⟨(u, w), hout w (by simpa [OrientedDigraph.rev_outNbrs] using hw), rfl⟩⟩
      · intro ⟨v, u⟩ hp
        obtain ⟨huv, hmem, hin⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨⟨a, b⟩, hab, hsw⟩ := Finset.mem_image.mp hmem
        simp only [Prod.swap, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hab, fun w hw => ?_⟩, rfl⟩
        have hw' : w ∈ E.inNbrs b := by simpa [OrientedDigraph.rev_outNbrs] using hw
        obtain ⟨⟨c, d⟩, hcd, hsw2⟩ := Finset.mem_image.mp (hin w hw')
        simp only [Prod.swap, Prod.mk.injEq] at hsw2
        rcases hsw2 with ⟨rfl, rfl⟩; exact hcd
    have hFQ : (bHallFQ E.rev W).card = (bHallFP E W').card := by
      refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro ⟨v, w⟩ hp
        obtain ⟨hvw, hmem, hin⟩ := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw,
          Finset.mem_image.mpr ⟨(v, w), hmem, rfl⟩,
          fun u hu => Finset.mem_image.mpr ⟨(u, w), hin u (by simpa [OrientedDigraph.rev_inNbrs] using hu), rfl⟩⟩
      · intro ⟨w, v⟩ hp
        obtain ⟨hvw, hmem, hout⟩ := (Finset.mem_filter.mp hp).2
        obtain ⟨⟨a, b⟩, hab, hsw⟩ := Finset.mem_image.mp hmem
        simp only [Prod.swap, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hab, fun u hu => ?_⟩, rfl⟩
        have hu' : u ∈ E.outNbrs a := by simpa [OrientedDigraph.rev_inNbrs] using hu
        obtain ⟨⟨c, d⟩, hcd, hsw2⟩ := Finset.mem_image.mp (hout u hu')
        simp only [Prod.swap, Prod.mk.injEq] at hsw2
        rcases hsw2 with ⟨rfl, rfl⟩; exact hcd
    rw [hFP, hFQ, add_comm, ← hW'_card]
    exact hE W' hW'_sub
  have hrr : D.rev.rev = D := by cases D; rfl
  exact ⟨fun h => hrr ▸ haux D.rev h, haux D⟩

private lemma s20_rev_bMHall_iff {n : ℕ} (D : OrientedDigraph n) :
    BMHallHolds D.rev ↔ BMHallHolds D := by
  have haux : ∀ (E : OrientedDigraph n), BMHallHolds E → BMHallHolds E.rev := fun E hE W hW => by
    let W' : Finset (Fin n × Fin n) := W.image Prod.swap
    have hW'_sub : W' ⊆ twoBallSet E := fun p hp => by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      exact (s20_rev_twoBallSet E q).mp (hW hq)
    have hW'_card : W'.card = W.card :=
      Finset.card_image_of_injective W Prod.swap_injective
    have hFPu : ∀ u : Fin n,
        ((bHallFP E.rev W).filter fun p => p.1 = u).card =
        ((bHallFQ E W').filter fun p => p.2 = u).card := fun u => by
      refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro ⟨a, b⟩ hp
        obtain ⟨hpF, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hab, hmem, hout⟩ := (Finset.mem_filter.mp hpF).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab,
          Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩,
          fun w hw => Finset.mem_image.mpr ⟨(a, w), hout w (by simpa [OrientedDigraph.rev_outNbrs] using hw), rfl⟩⟩, rfl⟩
      · intro ⟨b, a⟩ hp
        obtain ⟨hpF, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hab, hmem, hin⟩ := (Finset.mem_filter.mp hpF).2
        obtain ⟨⟨c, d⟩, hcd, hsw⟩ := Finset.mem_image.mp hmem
        simp only [Prod.swap, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hcd, fun w hw => ?_⟩, rfl⟩, rfl⟩
        obtain ⟨⟨x, y⟩, hxy, hsw2⟩ := Finset.mem_image.mp (hin w (by simpa [OrientedDigraph.rev_outNbrs] using hw))
        simp only [Prod.swap, Prod.mk.injEq] at hsw2
        rcases hsw2 with ⟨rfl, rfl⟩; exact hxy
    have hFQw : ∀ w : Fin n,
        ((bHallFQ E.rev W).filter fun p => p.2 = w).card =
        ((bHallFP E W').filter fun p => p.1 = w).card := fun w => by
      refine Finset.card_bij (fun p _ => p.swap) ?_ (fun _ _ _ _ h => Prod.swap_injective h) ?_
      · intro ⟨a, b⟩ hp
        obtain ⟨hpF, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hab, hmem, hin⟩ := (Finset.mem_filter.mp hpF).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab,
          Finset.mem_image.mpr ⟨(a, b), hmem, rfl⟩,
          fun u hu => Finset.mem_image.mpr ⟨(u, b), hin u (by simpa [OrientedDigraph.rev_inNbrs] using hu), rfl⟩⟩, rfl⟩
      · intro ⟨b, a⟩ hp
        obtain ⟨hpF, rfl⟩ := Finset.mem_filter.mp hp
        obtain ⟨hab, hmem, hout⟩ := (Finset.mem_filter.mp hpF).2
        obtain ⟨⟨c, d⟩, hcd, hsw⟩ := Finset.mem_image.mp hmem
        simp only [Prod.swap, Prod.mk.injEq] at hsw
        rcases hsw with ⟨rfl, rfl⟩
        refine ⟨(c, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hcd, fun u hu => ?_⟩, rfl⟩, rfl⟩
        obtain ⟨⟨x, y⟩, hxy, hsw2⟩ := Finset.mem_image.mp (hout u (by simpa [OrientedDigraph.rev_inNbrs] using hu))
        simp only [Prod.swap, Prod.mk.injEq] at hsw2
        rcases hsw2 with ⟨rfl, rfl⟩; exact hxy
    simp_rw [hFPu, hFQw, OrientedDigraph.rev_outNbrs, OrientedDigraph.rev_inNbrs]
    rw [add_comm, ← hW'_card]
    exact hE W' hW'_sub
  have hrr : D.rev.rev = D := by cases D; rfl
  exact ⟨fun h => hrr ▸ haux D.rev h, haux D⟩

private lemma s20_has_sink_of_qfree {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (S : Finset (Fin n)) (hS : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ v ∈ S, ∀ w ∈ S, D.adj v w = false := by
  by_contra hno; push Not at hno
  obtain ⟨k, hk1, hkle, v, hv⟩ := exists_cycle_of_min_outdeg_pos D S hS
    (fun v hv => let ⟨w, hw, hadj⟩ := hno v hv; ⟨w, hw, Bool.eq_true_of_not_eq_false hadj⟩)
  exact hfree ⟨k, hk1, hkle.trans hcard, v, hv⟩

private lemma s20_has_source_of_qfree {n q : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe q) (S : Finset (Fin n)) (hS : S.Nonempty) (hcard : S.card ≤ q) :
    ∃ u ∈ S, ∀ w ∈ S, D.adj w u = false :=
  s20_has_sink_of_qfree D.rev (D.rev_not_hasDirectedCycleLe hfree) S hS hcard

private lemma s20_walk_len_eq_card_mod {n k : ℕ} (hk : 0 < k) (D : OrientedDigraph n)
    (f : Fin k → Fin n)
    (hcyc : ∀ i : Fin k, D.adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩) = true) :
    ∀ (t : ℕ) (a : Fin k), D.hasWalk t (f a) (f ⟨(a.val + t) % k, Nat.mod_lt _ hk⟩) := by
  intro t; induction t with
  | zero => intro a; simp only [add_zero, Nat.mod_eq_of_lt a.isLt, Fin.eta]; rfl
  | succ t ih =>
      intro a
      have h1 : D.hasWalk 1 (f a) (f ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩) :=
        ⟨f ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩, hcyc a, rfl⟩
      have h2 := ih ⟨(a.val + 1) % k, Nat.mod_lt _ hk⟩
      have h3 := D.hasWalk_trans h1 h2
      have hmod : ((a.val + 1) % k + t) % k = (a.val + (t + 1)) % k := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, Nat.add_comm 1 t]
      rw [show 1 + t = t + 1 by omega] at h3
      convert h3 using 2
      exact Fin.ext hmod.symm

private lemma s20_mod_step_eq (k a b : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) :
    (b + (a + k - b) % k) % k = a := by
  by_cases hle : b ≤ a
  · rw [show a + k - b = (a - b) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show a - b < k by omega),
      show b + (a - b) = a by omega, Nat.mod_eq_of_lt ha]
  · rw [Nat.mod_eq_of_lt (show a + k - b < k by omega),
      show b + (a + k - b) = a + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

private lemma s20_mod_diff_zero_iff (k a b : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) :
    (b + k - a) % k = 0 ↔ a = b := by
  constructor
  · intro hz
    by_cases hle : a ≤ b
    · rw [show b + k - a = (b - a) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hz; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
  · rintro rfl; rw [show a + k - a = k by omega, Nat.mod_self]

private lemma s20_mod_diff_eq_iff (k a b r : ℕ) (hk : 0 < k) (ha : a < k) (hb : b < k) (hr : r < k) :
    (b + k - a) % k = r ↔ b = (a + r) % k := by
  constructor
  · intro h
    have hstep := s20_mod_step_eq k b a hk hb ha
    rw [h] at hstep; exact hstep.symm
  · rintro rfl
    by_cases hlt : a + r < k
    · rw [Nat.mod_eq_of_lt hlt, show a + r + k - a = r + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hr]
    · rw [show a + r = (a + r - k) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show a + r - k < k by omega),
        show a + r - k + k - a = r by omega, Nat.mod_eq_of_lt hr]

/-! ### Part 1 — Capacity-Split Reduction (`Lemma S1-0`), Exact Matching, & `Prop C3-P1` -/

/-- **Capacity-Split Reduction (`Lemma S1-0`, Eulerian / Full-Demand Form):**
    Any nonnegative split `cP + cQ ≤ 1` on `H_2(D)` satisfying row Hall for `cP` and column Hall
    for `cQ` proves `BHallHolds D` directly (no max-flow needed!). -/
theorem bHall_of_capacity_split {n : ℕ} (D : OrientedDigraph n)
    (cP cQ : Fin n × Fin n → ℝ)
    (hnn : ∀ p ∈ twoBallSet D, 0 ≤ cP p ∧ 0 ≤ cQ p ∧ cP p + cQ p ≤ 1)
    (hrow : ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ D.outNbrs u →
      (A.card : ℝ) ≤ ∑ w ∈ A ∪ A.biUnion D.outNbrs, cP (u, w))
    (hcol : ∀ w : Fin n, ∀ B : Finset (Fin n), B ⊆ D.inNbrs w →
      (B.card : ℝ) ≤ ∑ u ∈ B ∪ B.biUnion D.inNbrs, cQ (u, w)) :
    BHallHolds D := by
  intro W hW
  have hP_sum : ((bHallFP D W).card : ℝ) ≤ ∑ p ∈ W, cP p := by
    have hsplit : ((bHallFP D W).card : ℝ) =
        ∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card : ℝ) := by
      exact_mod_cast (by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (bHallFP D W).card = ∑ _p ∈ bHallFP D W, 1 := by simp
          _ = ∑ p ∈ bHallFP D W, ∑ u : Fin n, if p.1 = u then 1 else 0 :=
                Finset.sum_congr rfl fun p _ => by simp)
    have hWsplit : ∑ p ∈ W, cP p = ∑ u : Fin n, ∑ p ∈ W.filter (fun p => p.1 = u), cP p := by
      rw [← Finset.sum_biUnion]
      · refine congrArg (fun S => ∑ p ∈ S, cP p) ?_; ext p; simp
      · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit, hWsplit]
    refine Finset.sum_le_sum fun u _ => ?_
    let A : Finset (Fin n) := ((bHallFP D W).filter fun p => p.1 = u).image Prod.snd
    have hA_card : A.card = ((bHallFP D W).filter fun p => p.1 = u).card :=
      Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq =>
        Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
    have hA_sub : A ⊆ D.outNbrs u := fun v hv => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    have himg_sub : (A ∪ A.biUnion D.outNbrs).image (fun w => (u, w)) ⊆
        W.filter (fun p => p.1 = u) := fun p hp => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      rcases Finset.mem_union.mp hw with hwA | hwO
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hwA
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.1
      · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvA
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.2 w hvw
    rw [← hA_card]
    calc (A.card : ℝ)
        ≤ ∑ w ∈ A ∪ A.biUnion D.outNbrs, cP (u, w) := hrow u A hA_sub
      _ = ∑ p ∈ (A ∪ A.biUnion D.outNbrs).image (fun w => (u, w)), cP p :=
            (Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h).symm
      _ ≤ ∑ p ∈ W.filter (fun p => p.1 = u), cP p :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ =>
              (hnn p (hW (Finset.mem_filter.mp hp).1)).1
  have hQ_sum : ((bHallFQ D W).card : ℝ) ≤ ∑ p ∈ W, cQ p := by
    have hsplit : ((bHallFQ D W).card : ℝ) =
        ∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card : ℝ) := by
      exact_mod_cast (by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (bHallFQ D W).card = ∑ _p ∈ bHallFQ D W, 1 := by simp
          _ = ∑ p ∈ bHallFQ D W, ∑ w : Fin n, if p.2 = w then 1 else 0 :=
                Finset.sum_congr rfl fun p _ => by simp)
    have hWsplit : ∑ p ∈ W, cQ p = ∑ w : Fin n, ∑ p ∈ W.filter (fun p => p.2 = w), cQ p := by
      rw [← Finset.sum_biUnion]
      · refine congrArg (fun S => ∑ p ∈ S, cQ p) ?_; ext p; simp
      · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hsplit, hWsplit]
    refine Finset.sum_le_sum fun w _ => ?_
    let B : Finset (Fin n) := ((bHallFQ D W).filter fun p => p.2 = w).image Prod.fst
    have hB_card : B.card = ((bHallFQ D W).filter fun p => p.2 = w).card :=
      Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq =>
        Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
    have hB_sub : B ⊆ D.inNbrs w := fun v hv => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    have himg_sub : (B ∪ B.biUnion D.inNbrs).image (fun u => (u, w)) ⊆
        W.filter (fun p => p.2 = w) := fun p hp => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      rcases Finset.mem_union.mp hu with huB | huI
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp huB
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.1
      · obtain ⟨v, hvB, huv⟩ := Finset.mem_biUnion.mp huI
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvB
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.2 u huv
    rw [← hB_card]
    calc (B.card : ℝ)
        ≤ ∑ u ∈ B ∪ B.biUnion D.inNbrs, cQ (u, w) := hcol w B hB_sub
      _ = ∑ p ∈ (B ∪ B.biUnion D.inNbrs).image (fun u => (u, w)), cQ p :=
            (Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst h).symm
      _ ≤ ∑ p ∈ W.filter (fun p => p.2 = w), cQ p :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ =>
              (hnn p (hW (Finset.mem_filter.mp hp).1)).2.1
  have htot : ((bHallFP D W).card : ℝ) + ((bHallFQ D W).card : ℝ) ≤ (W.card : ℝ) := by
    calc _ ≤ (∑ p ∈ W, cP p) + (∑ p ∈ W, cQ p) := add_le_add hP_sum hQ_sum
      _ = ∑ p ∈ W, (cP p + cQ p) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _p ∈ W, (1 : ℝ) := Finset.sum_le_sum fun p hp => (hnn p (hW hp)).2.2
      _ = (W.card : ℝ) := by simp
  exact_mod_cast htot

/-- **Capacity-Split Reduction (`Lemma S1-0`, Non-Eulerian `BMHall` Form).** -/
theorem bMHall_of_capacity_split {n : ℕ} (D : OrientedDigraph n)
    (cP cQ : Fin n × Fin n → ℝ)
    (hnn : ∀ p ∈ twoBallSet D, 0 ≤ cP p ∧ 0 ≤ cQ p ∧ cP p + cQ p ≤ 1)
    (hrow : ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ D.outNbrs u →
      ((A.card - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤
        ∑ w ∈ A ∪ A.biUnion D.outNbrs, cP (u, w))
    (hcol : ∀ w : Fin n, ∀ B : Finset (Fin n), B ⊆ D.inNbrs w →
      ((B.card - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤
        ∑ u ∈ B ∪ B.biUnion D.inNbrs, cQ (u, w)) :
    BMHallHolds D := by
  intro W hW
  have hP_sum :
      (∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
          ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ) ≤ ∑ p ∈ W, cP p := by
    have hWsplit : ∑ p ∈ W, cP p = ∑ u : Fin n, ∑ p ∈ W.filter (fun p => p.1 = u), cP p := by
      rw [← Finset.sum_biUnion]
      · refine congrArg (fun S => ∑ p ∈ S, cP p) ?_; ext p; simp
      · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hWsplit]; refine Finset.sum_le_sum fun u _ => ?_
    let A : Finset (Fin n) := ((bHallFP D W).filter fun p => p.1 = u).image Prod.snd
    have hA_card : A.card = ((bHallFP D W).filter fun p => p.1 = u).card :=
      Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq =>
        Prod.ext ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm) heq
    have hA_sub : A ⊆ D.outNbrs u := fun v hv => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    have himg_sub : (A ∪ A.biUnion D.outNbrs).image (fun w => (u, w)) ⊆
        W.filter (fun p => p.1 = u) := fun p hp => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      rcases Finset.mem_union.mp hw with hwA | hwO
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hwA
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.1
      · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvA
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.2 w hvw
    rw [← hA_card]
    calc ((A.card - ((D.outNbrs u).card - (D.inNbrs u).card) : ℕ) : ℝ)
        ≤ ∑ w ∈ A ∪ A.biUnion D.outNbrs, cP (u, w) := hrow u A hA_sub
      _ = ∑ p ∈ (A ∪ A.biUnion D.outNbrs).image (fun w => (u, w)), cP p :=
            (Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h).symm
      _ ≤ ∑ p ∈ W.filter (fun p => p.1 = u), cP p :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ =>
              (hnn p (hW (Finset.mem_filter.mp hp).1)).1
  have hQ_sum :
      (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
          ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ) ≤ ∑ p ∈ W, cQ p := by
    have hWsplit : ∑ p ∈ W, cQ p = ∑ w : Fin n, ∑ p ∈ W.filter (fun p => p.2 = w), cQ p := by
      rw [← Finset.sum_biUnion]
      · refine congrArg (fun S => ∑ p ∈ S, cQ p) ?_; ext p; simp
      · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
          huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hWsplit]; refine Finset.sum_le_sum fun w _ => ?_
    let B : Finset (Fin n) := ((bHallFQ D W).filter fun p => p.2 = w).image Prod.fst
    have hB_card : B.card = ((bHallFQ D W).filter fun p => p.2 = w).card :=
      Finset.card_image_of_injOn fun p1 hp1 p2 hp2 heq =>
        Prod.ext heq ((Finset.mem_filter.mp hp1).2.trans (Finset.mem_filter.mp hp2).2.symm)
    have hB_sub : B ⊆ D.inNbrs w := fun v hv => by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
    have himg_sub : (B ∪ B.biUnion D.inNbrs).image (fun u => (u, w)) ⊆
        W.filter (fun p => p.2 = w) := fun p hp => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
      refine Finset.mem_filter.mpr ⟨?_, rfl⟩
      rcases Finset.mem_union.mp hu with huB | huI
      · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp huB
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.1
      · obtain ⟨v, hvB, huv⟩ := Finset.mem_biUnion.mp huI
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvB
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact (Finset.mem_filter.mp hF).2.2.2 u huv
    rw [← hB_card]
    calc ((B.card - ((D.inNbrs w).card - (D.outNbrs w).card) : ℕ) : ℝ)
        ≤ ∑ u ∈ B ∪ B.biUnion D.inNbrs, cQ (u, w) := hcol w B hB_sub
      _ = ∑ p ∈ (B ∪ B.biUnion D.inNbrs).image (fun u => (u, w)), cQ p :=
            (Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst h).symm
      _ ≤ ∑ p ∈ W.filter (fun p => p.2 = w), cQ p :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ =>
              (hnn p (hW (Finset.mem_filter.mp hp).1)).2.1
  have htot :
      ((∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
          ((D.outNbrs u).card - (D.inNbrs u).card))) +
       (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
          ((D.inNbrs w).card - (D.outNbrs w).card))) : ℝ) ≤ (W.card : ℝ) := by
    push_cast
    calc _ ≤ (∑ p ∈ W, cP p) + (∑ p ∈ W, cQ p) := add_le_add hP_sum hQ_sum
      _ = ∑ p ∈ W, (cP p + cQ p) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _p ∈ W, (1 : ℝ) := Finset.sum_le_sum fun p hp => (hnn p (hW hp)).2.2
      _ = (W.card : ℝ) := by simp
  exact_mod_cast htot

/-- Exact integral two-sided `BMHall` matching of total size `2 ∑ min(d⁺(v), d⁻(v))`
    into `H_2(D)` respecting every `P`-star and `Q`-star. -/
def HasBMHallMatching {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∃ (SP SQ : Finset (Fin n × Fin n)) (φP φQ : Fin n × Fin n → Fin n × Fin n),
    SP ⊆ arcSet D ∧ SQ ⊆ arcSet D ∧
    (∀ u : Fin n, (SP.filter fun e => e.1 = u).card = min (D.outNbrs u).card (D.inNbrs u).card) ∧
    (∀ w : Fin n, (SQ.filter fun e => e.2 = w).card = min (D.outNbrs w).card (D.inNbrs w).card) ∧
    (∀ e ∈ SP, (φP e).1 = e.1 ∧ ((φP e).2 = e.2 ∨ D.adj e.2 (φP e).2 = true)) ∧
    (∀ e ∈ SQ, (φQ e).2 = e.2 ∧ ((φQ e).1 = e.1 ∨ D.adj (φQ e).1 e.1 = true)) ∧
    Set.InjOn φP (SP : Set (Fin n × Fin n)) ∧
    Set.InjOn φQ (SQ : Set (Fin n × Fin n)) ∧
    Disjoint (SP.image φP) (SQ.image φQ)

/-- **Exact Integral Hall Equivalence for `BMHall`:** `BMHallHolds D ↔ HasBMHallMatching D`! -/
theorem bMHallHolds_iff_hasBMHallMatching {n : ℕ} (D : OrientedDigraph n) :
    BMHallHolds D ↔ HasBMHallMatching D := by
  constructor
  · intro hBM
    let tP : Fin n → ℕ := fun u => (D.outNbrs u).card - (D.inNbrs u).card
    let tQ : Fin n → ℕ := fun w => (D.inNbrs w).card - (D.outNbrs w).card
    let L := {e : Fin n × Fin n // e ∈ arcSet D} ⊕ {e : Fin n × Fin n // e ∈ arcSet D}
    let R := (Fin n × Fin n) ⊕ ((u : Fin n) × Fin (tP u)) ⊕ ((w : Fin n) × Fin (tQ w))
    let nbr : L → Finset R := fun x =>
      match x with
      | Sum.inl ⟨e, _⟩ =>
          ((Finset.univ.filter fun p : Fin n × Fin n =>
              p.1 = e.1 ∧ (p.2 = e.2 ∨ D.adj e.2 p.2 = true)).image Sum.inl) ∪
          (Finset.univ.image fun k : Fin (tP e.1) => Sum.inr (Sum.inl ⟨e.1, k⟩))
      | Sum.inr ⟨e, _⟩ =>
          ((Finset.univ.filter fun p : Fin n × Fin n =>
              p.2 = e.2 ∧ (p.1 = e.1 ∨ D.adj p.1 e.1 = true)).image Sum.inl) ∪
          (Finset.univ.image fun k : Fin (tQ e.2) => Sum.inr (Sum.inr ⟨e.2, k⟩))
    have hHall : ∀ s : Finset L, s.card ≤ (s.biUnion nbr).card := fun s => by
      let XP : Finset (Fin n × Fin n) :=
        (s.filter fun x => x.isLeft).biUnion fun x => match x with
          | Sum.inl ⟨e, _⟩ => {e}
          | Sum.inr _ => ∅
      let XQ : Finset (Fin n × Fin n) :=
        (s.filter fun x => x.isRight).biUnion fun x => match x with
          | Sum.inl _ => ∅
          | Sum.inr ⟨e, _⟩ => {e}
      let W : Finset (Fin n × Fin n) := Finset.univ.filter fun p => Sum.inl p ∈ s.biUnion nbr
      have hW_sub : W ⊆ twoBallSet D := fun p hp => by
        obtain ⟨x, _, hpx⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hp).2
        rcases x with ⟨⟨u, v⟩, he⟩ | ⟨⟨v, w⟩, he⟩
        · have huv : D.adj u v = true := (Finset.mem_filter.mp he).2
          rcases Finset.mem_union.mp hpx with h1 | h2
          · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h1
            have hqp : q = p := Sum.inl.inj heq; subst hqp
            obtain ⟨h1', h2' | hvw⟩ := (Finset.mem_filter.mp hq).2
            · have hq_eq : q = (u, v) := Prod.ext h1' h2'
              rw [hq_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff u v).mpr (Or.inl huv)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff q.1 q.2).mpr (Or.inr ⟨v, h1'.symm ▸ huv, q.2, hvw, rfl⟩)⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; cases heq
        · have hvw : D.adj v w = true := (Finset.mem_filter.mp he).2
          rcases Finset.mem_union.mp hpx with h1 | h2
          · obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h1
            have hqp : q = p := Sum.inl.inj heq; subst hqp
            obtain ⟨h2', h1' | huv⟩ := (Finset.mem_filter.mp hq).2
            · have hq_eq : q = (v, w) := Prod.ext h1' h2'
              rw [hq_eq]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (D.cumBall_two_eq_true_iff v w).mpr (Or.inl hvw)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (D.cumBall_two_eq_true_iff q.1 q.2).mpr (Or.inr ⟨v, huv, q.2, h2'.symm ▸ hvw, rfl⟩)⟩
          · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2; cases heq
      have hXP_sub : XP ⊆ bHallFP D W := fun ⟨u, v⟩ he => by
        obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp he
        rcases x with ⟨e, heA⟩ | _
        · have heq : (u, v) = e := Finset.mem_singleton.mp hmem
          subst heq
          have hxS : Sum.inl ⟨(u, v), heA⟩ ∈ s := (Finset.mem_filter.mp hx).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heA).2, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨_, hxS,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩, rfl⟩)⟩⟩
          · intro w hw
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨_, hxS,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, w),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr (Finset.mem_filter.mp hw).2⟩, rfl⟩)⟩⟩
        · simp at hmem
      have hXQ_sub : XQ ⊆ bHallFQ D W := fun ⟨v, w⟩ he => by
        obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp he
        rcases x with _ | ⟨e, heA⟩
        · simp at hmem
        · have heq : (v, w) = e := Finset.mem_singleton.mp hmem
          subst heq
          have hxS : Sum.inr ⟨(v, w), heA⟩ ∈ s := (Finset.mem_filter.mp hx).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp heA).2, ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨_, hxS,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, w),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩, rfl⟩)⟩⟩
          · intro u hu
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨_, hxS,
              Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, w),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr (Finset.mem_filter.mp hu).2⟩, rfl⟩)⟩⟩
      have hcard_s : s.card = XP.card + XQ.card := by
        have hpart := Finset.card_filter_add_card_filter_not (s := s) (p := fun x => x.isLeft)
        have hR : (s.filter fun x => ¬x.isLeft = true) = s.filter fun x => x.isRight = true := by
          ext x; cases x <;> simp
        have hL_eq : XP.card = (s.filter fun x => x.isLeft).card := by
          refine Finset.card_bij (fun e _ => Sum.inl ⟨e, ?_⟩) ?_ ?_ ?_
          · -- e ∈ arcSet D
            have : e ∈ XP := by assumption
            obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp this
            rcases x with ⟨e', he'⟩ | _
            · exact (Finset.mem_singleton.mp hx) ▸ he'
            · simp at hx
          · intro e he
            obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp he
            rcases x with ⟨e', he'⟩ | _
            · have : e = e' := Finset.mem_singleton.mp hmem; subst this; exact hx
            · simp at hmem
          · intro e1 _ e2 _ h; exact congrArg Subtype.val (Sum.inl.inj h)
          · intro x hx
            rcases x with ⟨e, he⟩ | _
            · exact ⟨e, Finset.mem_biUnion.mpr ⟨Sum.inl ⟨e, he⟩, hx, Finset.mem_singleton_self e⟩, rfl⟩
            · simp at hx
        have hQ_eq : XQ.card = (s.filter fun x => x.isRight).card := by
          refine Finset.card_bij (fun e _ => Sum.inr ⟨e, ?_⟩) ?_ ?_ ?_
          · have : e ∈ XQ := by assumption
            obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp this
            rcases x with _ | ⟨e', he'⟩
            · simp at hx
            · exact (Finset.mem_singleton.mp hx) ▸ he'
          · intro e he
            obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp he
            rcases x with _ | ⟨e', he'⟩
            · simp at hmem
            · have : e = e' := Finset.mem_singleton.mp hmem; subst this; exact hx
          · intro e1 _ e2 _ h; exact congrArg Subtype.val (Sum.inr.inj h)
          · intro x hx
            rcases x with _ | ⟨e, he⟩
            · simp at hx
            · exact ⟨e, Finset.mem_biUnion.mpr ⟨Sum.inr ⟨e, he⟩, hx, Finset.mem_singleton_self e⟩, rfl⟩
        rw [hL_eq, hQ_eq, ← hR]; exact hpart.symm
      let UP : Finset (Fin n) := Finset.univ.filter fun u => (XP.filter fun e => e.1 = u).Nonempty
      let UQ : Finset (Fin n) := Finset.univ.filter fun w => (XQ.filter fun e => e.2 = w).Nonempty
      have hXP_bd : XP.card ≤
          (∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card - tP u)) +
          ∑ u ∈ UP, tP u := by
        have hsp : XP.card = ∑ u : Fin n, (XP.filter fun e => e.1 = u).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          calc XP.card = ∑ _e ∈ XP, 1 := by simp
            _ = ∑ e ∈ XP, ∑ u : Fin n, if e.1 = u then 1 else 0 := Finset.sum_congr rfl fun e _ => by simp
        rw [hsp, show ∑ u ∈ UP, tP u = ∑ u : Fin n, if u ∈ UP then tP u else 0 by
          simp,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hne : (XP.filter fun e => e.1 = u).Nonempty
        · have hu : u ∈ UP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin n × Fin n => e.1 = u) hXP_sub)
          rw [ite_eq_left hu]; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hXQ_bd : XQ.card ≤
          (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card - tQ w)) +
          ∑ w ∈ UQ, tQ w := by
        have hsp : XQ.card = ∑ w : Fin n, (XQ.filter fun e => e.2 = w).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          calc XQ.card = ∑ _e ∈ XQ, 1 := by simp
            _ = ∑ e ∈ XQ, ∑ w : Fin n, if e.2 = w then 1 else 0 := Finset.sum_congr rfl fun e _ => by simp
        rw [hsp, show ∑ w ∈ UQ, tQ w = ∑ w : Fin n, if w ∈ UQ then tQ w else 0 by
          simp,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun w _ => ?_
        by_cases hne : (XQ.filter fun e => e.2 = w).Nonempty
        · have hw : w ∈ UQ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
          have hle := Finset.card_le_card (Finset.filter_subset_filter (fun e : Fin n × Fin n => e.2 = w) hXQ_sub)
          rw [ite_eq_left hw]; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      have hN_sub :
          (W.image Sum.inl) ∪
          (UP.sigma (fun u => (Finset.univ : Finset (Fin (tP u))))).image (fun p => Sum.inr (Sum.inl p)) ∪
          (UQ.sigma (fun w => (Finset.univ : Finset (Fin (tQ w))))).image (fun p => Sum.inr (Sum.inr p)) ⊆
          s.biUnion nbr := fun r hr => by
        rcases Finset.mem_union.mp hr with h12 | h3
        · rcases Finset.mem_union.mp h12 with h1 | h2
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
            exact (Finset.mem_filter.mp hp).2
          · obtain ⟨⟨u, k⟩, hsig, rfl⟩ := Finset.mem_image.mp h2
            have hu : u ∈ UP := (Finset.mem_sigma.mp hsig).1
            obtain ⟨e, heXP⟩ := (Finset.mem_filter.mp hu).2
            obtain ⟨heX, he1⟩ := Finset.mem_filter.mp heXP
            obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp heX
            rcases x with ⟨e', he'⟩ | _
            · have heq : e = e' := Finset.mem_singleton.mp hmem
              subst heq; subst he1
              exact Finset.mem_biUnion.mpr ⟨Sum.inl ⟨e, he'⟩, (Finset.mem_filter.mp hx).1,
                Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
            · simp at hmem
        · obtain ⟨⟨w, k⟩, hsig, rfl⟩ := Finset.mem_image.mp h3
          have hw : w ∈ UQ := (Finset.mem_sigma.mp hsig).1
          obtain ⟨e, heXQ⟩ := (Finset.mem_filter.mp hw).2
          obtain ⟨heX, he2⟩ := Finset.mem_filter.mp heXQ
          obtain ⟨x, hx, hmem⟩ := Finset.mem_biUnion.mp heX
          rcases x with _ | ⟨e', he'⟩
          · simp at hmem
          · have heq : e = e' := Finset.mem_singleton.mp hmem
            subst heq; subst he2
            exact Finset.mem_biUnion.mpr ⟨Sum.inr ⟨e, he'⟩, (Finset.mem_filter.mp hx).1,
              Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩)⟩
      have hcard_N : W.card + (∑ u ∈ UP, tP u) + (∑ w ∈ UQ, tQ w) ≤ (s.biUnion nbr).card := by
        have hle := Finset.card_le_card hN_sub
        have hd1 : Disjoint (W.image (Sum.inl : Fin n × Fin n → R))
            ((UP.sigma fun u => (Finset.univ : Finset (Fin (tP u)))).image (fun p => Sum.inr (Sum.inl p))) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
        have hd2 : Disjoint
            (W.image (Sum.inl : Fin n × Fin n → R) ∪
              (UP.sigma fun u => (Finset.univ : Finset (Fin (tP u)))).image (fun p => Sum.inr (Sum.inl p)))
            ((UQ.sigma fun w => (Finset.univ : Finset (Fin (tQ w)))).image (fun p => Sum.inr (Sum.inr p))) :=
          Finset.disjoint_left.mpr fun _ h1 h2 => by
            obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
            rcases Finset.mem_union.mp h1 with h1a | h1b
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h1a; rw [← h'] at h; cases h
            · obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h1b; rw [← h'] at h; cases h
        rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h)),
          Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),
          Finset.card_sigma, Finset.card_sigma] at hle
        simpa [Fintype.card_fin] using hle
      have hBM_W := hBM W hW_sub
      change (∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card - tP u)) +
        (∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card - tQ w)) ≤ W.card at hBM_W
      omega
    obtain ⟨ψ, hψ_inj, hψ_mem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
    let SP0 : Finset (Fin n × Fin n) := (arcSet D).filter fun e =>
      ∃ he : e ∈ arcSet D, (ψ (Sum.inl ⟨e, he⟩)).isLeft
    let SQ0 : Finset (Fin n × Fin n) := (arcSet D).filter fun e =>
      ∃ he : e ∈ arcSet D, (ψ (Sum.inr ⟨e, he⟩)).isLeft
    have hSP0_ge : ∀ u : Fin n, min (D.outNbrs u).card (D.inNbrs u).card ≤
        (SP0.filter fun e => e.1 = u).card := fun u => by
      let Au := (arcSet D).filter fun e => e.1 = u
      let slack := Au.filter fun e => ∃ he : e ∈ arcSet D, ¬(ψ (Sum.inl ⟨e, he⟩)).isLeft
      have hAu_card : Au.card = (D.outNbrs u).card := by
        refine Finset.card_bij (fun e _ => e.2)
          (fun e he => by
            obtain ⟨heA, he1⟩ := Finset.mem_filter.mp he
            have := (Finset.mem_filter.mp heA).2; rw [he1] at this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
          (fun _ h1 _ h2 heq => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
          (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩)
      have hslack_le : slack.card ≤ tP u := by
        let target : Finset R := Finset.univ.image fun k : Fin (tP u) => Sum.inr (Sum.inl ⟨u, k⟩)
        have htcard : target.card = tP u := by
          rw [Finset.card_image_of_injective _ (fun k1 k2 h => by
            have := (Sigma.mk.inj_iff.mp (Sum.inl.inj (Sum.inr.inj h)))
            exact eq_of_heq this.2), Finset.card_fin]
        rw [← htcard]
        refine Finset.card_le_card_of_injOn
          (fun e => if he : e ∈ arcSet D then ψ (Sum.inl ⟨e, he⟩) else Sum.inl (u, u))
          (fun e he => by
            obtain ⟨heAu, heA, hnl⟩ := Finset.mem_filter.mp he
            have he1 : e.1 = u := (Finset.mem_filter.mp heAu).2
            simp only [dite_eq_left heA]
            rcases Finset.mem_union.mp (hψ_mem (Sum.inl ⟨e, heA⟩)) with h1 | h2
            · obtain ⟨_, _, hq⟩ := Finset.mem_image.mp h1
              rw [← hq] at hnl; simp at hnl
            · rwa [he1] at h2)
          (fun e1 h1 e2 h2 heq => by
            obtain ⟨_, he1A, _⟩ := Finset.mem_filter.mp h1
            obtain ⟨_, he2A, _⟩ := Finset.mem_filter.mp h2
            simp only [dite_eq_left he1A, dite_eq_left he2A] at heq
            exact congrArg Subtype.val (Sum.inl.inj (hψ_inj heq)))
      have hpart : (SP0.filter fun e => e.1 = u).card + slack.card = Au.card := by
        have h1 : SP0.filter (fun e => e.1 = u) = Au.filter fun e =>
            ∃ he : e ∈ arcSet D, (ψ (Sum.inl ⟨e, he⟩)).isLeft := by
          ext e; simp only [SP0, Au, Finset.mem_filter]; tauto
        have h2 : slack = Au.filter fun e => ¬(∃ he : e ∈ arcSet D, (ψ (Sum.inl ⟨e, he⟩)).isLeft) := by
          ext e; simp only [slack, Finset.mem_filter]; constructor
          · rintro ⟨ha, he, hn⟩; exact ⟨ha, fun ⟨_, hl⟩ => hn hl⟩
          · rintro ⟨ha, hn⟩; have he := (Finset.mem_filter.mp ha).1
            exact ⟨ha, he, fun hl => hn ⟨he, hl⟩⟩
        rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
      dsimp only [tP] at hslack_le; omega
    have hSQ0_ge : ∀ w : Fin n, min (D.outNbrs w).card (D.inNbrs w).card ≤
        (SQ0.filter fun e => e.2 = w).card := fun w => by
      let Bw := (arcSet D).filter fun e => e.2 = w
      let slack := Bw.filter fun e => ∃ he : e ∈ arcSet D, ¬(ψ (Sum.inr ⟨e, he⟩)).isLeft
      have hBw_card : Bw.card = (D.inNbrs w).card := by
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => by
            obtain ⟨heA, he2⟩ := Finset.mem_filter.mp he
            have := (Finset.mem_filter.mp heA).2; rw [he2] at this
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this⟩)
          (fun _ h1 _ h2 heq => Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
          (fun u hu => ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
      have hslack_le : slack.card ≤ tQ w := by
        let target : Finset R := Finset.univ.image fun k : Fin (tQ w) => Sum.inr (Sum.inr ⟨w, k⟩)
        have htcard : target.card = tQ w := by
          rw [Finset.card_image_of_injective _ (fun k1 k2 h => by
            have := (Sigma.mk.inj_iff.mp (Sum.inr.inj (Sum.inr.inj h)))
            exact eq_of_heq this.2), Finset.card_fin]
        rw [← htcard]
        refine Finset.card_le_card_of_injOn
          (fun e => if he : e ∈ arcSet D then ψ (Sum.inr ⟨e, he⟩) else Sum.inl (w, w))
          (fun e he => by
            obtain ⟨heBw, heA, hnl⟩ := Finset.mem_filter.mp he
            have he2 : e.2 = w := (Finset.mem_filter.mp heBw).2
            simp only [dite_eq_left heA]
            rcases Finset.mem_union.mp (hψ_mem (Sum.inr ⟨e, heA⟩)) with h1 | h2
            · obtain ⟨_, _, hq⟩ := Finset.mem_image.mp h1
              rw [← hq] at hnl; simp at hnl
            · rwa [he2] at h2)
          (fun e1 h1 e2 h2 heq => by
            obtain ⟨_, he1A, _⟩ := Finset.mem_filter.mp h1
            obtain ⟨_, he2A, _⟩ := Finset.mem_filter.mp h2
            simp only [dite_eq_left he1A, dite_eq_left he2A] at heq
            exact congrArg Subtype.val (Sum.inr.inj (hψ_inj heq)))
      have hpart : (SQ0.filter fun e => e.2 = w).card + slack.card = Bw.card := by
        have h1 : SQ0.filter (fun e => e.2 = w) = Bw.filter fun e =>
            ∃ he : e ∈ arcSet D, (ψ (Sum.inr ⟨e, he⟩)).isLeft := by
          ext e; simp only [SQ0, Bw, Finset.mem_filter]; tauto
        have h2 : slack = Bw.filter fun e => ¬(∃ he : e ∈ arcSet D, (ψ (Sum.inr ⟨e, he⟩)).isLeft) := by
          ext e; simp only [slack, Finset.mem_filter]; constructor
          · rintro ⟨ha, he, hn⟩; exact ⟨ha, fun ⟨_, hl⟩ => hn hl⟩
          · rintro ⟨ha, hn⟩; have he := (Finset.mem_filter.mp ha).1
            exact ⟨ha, he, fun hl => hn ⟨he, hl⟩⟩
        rw [h1, h2]; exact Finset.card_filter_add_card_filter_not _
      dsimp only [tQ] at hslack_le; omega
    -- Trim each row of SP0 and each column of SQ0 to exact size `min(d⁺, d⁻)`.
    have hex_SPu : ∀ u : Fin n, ∃ s : Finset (Fin n × Fin n),
        s ⊆ SP0.filter (fun e => e.1 = u) ∧ s.card = min (D.outNbrs u).card (D.inNbrs u).card :=
      fun u => Finset.exists_subset_card_eq (hSP0_ge u)
    have hex_SQw : ∀ w : Fin n, ∃ s : Finset (Fin n × Fin n),
        s ⊆ SQ0.filter (fun e => e.2 = w) ∧ s.card = min (D.outNbrs w).card (D.inNbrs w).card :=
      fun w => Finset.exists_subset_card_eq (hSQ0_ge w)
    choose SPu hSPu_sub hSPu_card using hex_SPu
    choose SQw hSQw_sub hSQw_card using hex_SQw
    let SP : Finset (Fin n × Fin n) := Finset.univ.biUnion SPu
    let SQ : Finset (Fin n × Fin n) := Finset.univ.biUnion SQw
    let φP : Fin n × Fin n → Fin n × Fin n := fun e =>
      if he : e ∈ arcSet D then
        match ψ (Sum.inl ⟨e, he⟩) with | Sum.inl p => p | Sum.inr _ => e
      else e
    let φQ : Fin n × Fin n → Fin n × Fin n := fun e =>
      if he : e ∈ arcSet D then
        match ψ (Sum.inr ⟨e, he⟩) with | Sum.inl p => p | Sum.inr _ => e
      else e
    have hSP_sub0 : SP ⊆ SP0 := fun e he => by
      obtain ⟨u, _, hu⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_filter.mp (hSPu_sub u hu)).1
    have hSQ_sub0 : SQ ⊆ SQ0 := fun e he => by
      obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp he; exact (Finset.mem_filter.mp (hSQw_sub w hw)).1
    have hφP_eq : ∀ e (he : e ∈ SP0), Sum.inl (φP e) = ψ (Sum.inl ⟨e, (Finset.mem_filter.mp he).1⟩) := by
      intro e he
      have heA : e ∈ arcSet D := (Finset.mem_filter.mp he).1
      obtain ⟨_, hl⟩ := (Finset.mem_filter.mp he).2
      simp only [φP, dite_eq_left heA]
      cases hval : ψ (Sum.inl ⟨e, heA⟩) with
      | inl p => rfl
      | inr _ => rw [hval] at hl; simp at hl
    have hφQ_eq : ∀ e (he : e ∈ SQ0), Sum.inl (φQ e) = ψ (Sum.inr ⟨e, (Finset.mem_filter.mp he).1⟩) := by
      intro e he
      have heA : e ∈ arcSet D := (Finset.mem_filter.mp he).1
      obtain ⟨_, hl⟩ := (Finset.mem_filter.mp he).2
      simp only [φQ, dite_eq_left heA]
      cases hval : ψ (Sum.inr ⟨e, heA⟩) with
      | inl p => rfl
      | inr _ => rw [hval] at hl; simp at hl
    refine ⟨SP, SQ, φP, φQ, hSP_sub0.trans (Finset.filter_subset _ _),
      hSQ_sub0.trans (Finset.filter_subset _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      have heq : SP.filter (fun e => e.1 = u) = SPu u := by
        ext e; simp only [SP, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨u', hu'⟩, he1⟩
          have heu' := (Finset.mem_filter.mp (hSPu_sub u' hu')).2
          have : u' = u := heu'.symm.trans he1; rwa [← this]
        · intro hu; exact ⟨⟨u, hu⟩, (Finset.mem_filter.mp (hSPu_sub u hu)).2⟩
      rw [heq, hSPu_card u]
    · intro w
      have heq : SQ.filter (fun e => e.2 = w) = SQw w := by
        ext e; simp only [SQ, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨w', hw'⟩, he2⟩
          have hew' := (Finset.mem_filter.mp (hSQw_sub w' hw')).2
          have : w' = w := hew'.symm.trans he2; rwa [← this]
        · intro hw; exact ⟨⟨w, hw⟩, (Finset.mem_filter.mp (hSQw_sub w hw)).2⟩
      rw [heq, hSQw_card w]
    · intro e he
      have he0 := hSP_sub0 he
      have hmem := hψ_mem (Sum.inl ⟨e, (Finset.mem_filter.mp he0).1⟩)
      rw [← hφP_eq e he0] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h1
        rw [← Sum.inl.inj hpe]; exact (Finset.mem_filter.mp hp).2
      · obtain ⟨_, _, hq⟩ := Finset.mem_image.mp h2; cases hq
    · intro e he
      have he0 := hSQ_sub0 he
      have hmem := hψ_mem (Sum.inr ⟨e, (Finset.mem_filter.mp he0).1⟩)
      rw [← hφQ_eq e he0] at hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨p, hp, hpe⟩ := Finset.mem_image.mp h1
        rw [← Sum.inl.inj hpe]; exact (Finset.mem_filter.mp hp).2
      · obtain ⟨_, _, hq⟩ := Finset.mem_image.mp h2; cases hq
    · intro e1 h1 e2 h2 heq
      have h10 := hSP_sub0 h1; have h20 := hSP_sub0 h2
      have h := (hφP_eq e1 h10).symm.trans ((congrArg Sum.inl heq).trans (hφP_eq e2 h20))
      exact congrArg Subtype.val (Sum.inl.inj (hψ_inj h))
    · intro e1 h1 e2 h2 heq
      have h10 := hSQ_sub0 h1; have h20 := hSQ_sub0 h2
      have h := (hφQ_eq e1 h10).symm.trans ((congrArg Sum.inl heq).trans (hφQ_eq e2 h20))
      exact congrArg Subtype.val (Sum.inr.inj (hψ_inj h))
    · refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      obtain ⟨e1, h1, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨e2, h2, hpe⟩ := Finset.mem_image.mp hp2
      have h10 := hSP_sub0 h1; have h20 := hSQ_sub0 h2
      have h := (hφP_eq e1 h10).symm.trans ((congrArg Sum.inl hpe.symm).trans (hφQ_eq e2 h20))
      cases hψ_inj h
  · rintro ⟨SP, SQ, φP, φQ, hSP_sub, hSQ_sub, hSP_c, hSQ_c, hφP_st, hφQ_st, hφP_inj, hφQ_inj, hdisj⟩
    intro W hW
    have hP_le : ∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
        ((D.outNbrs u).card - (D.inNbrs u).card)) ≤ ((bHallFP D W ∩ SP).image φP).card := by
      rw [Finset.card_image_of_injOn (hφP_inj.mono (Finset.inter_subset_right))]
      have hsp : (bHallFP D W ∩ SP).card = ∑ u : Fin n, ((bHallFP D W ∩ SP).filter fun e => e.1 = u).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (bHallFP D W ∩ SP).card = ∑ _e ∈ bHallFP D W ∩ SP, 1 := by simp
          _ = ∑ e ∈ bHallFP D W ∩ SP, ∑ u : Fin n, if e.1 = u then 1 else 0 :=
                Finset.sum_congr rfl fun e _ => by simp
      rw [hsp]; refine Finset.sum_le_sum fun u _ => ?_
      let Au := (bHallFP D W).filter fun e => e.1 = u
      let Su := SP.filter fun e => e.1 = u
      let Tu := (arcSet D).filter fun e => e.1 = u
      have hTu : Tu.card = (D.outNbrs u).card := by
        refine Finset.card_bij (fun e _ => e.2)
          (fun e he => by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            rw [(Finset.mem_filter.mp he).2] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (fun _ h1 _ h2 heq => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq)
          (fun v hv => ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hv).2⟩, rfl⟩, rfl⟩)
      have hun_sub : Au ∪ Su ⊆ Tu := Finset.union_subset
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1⟩, (Finset.mem_filter.mp he).2⟩)
        (fun e he => Finset.mem_filter.mpr ⟨hSP_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
      have hcard_un := Finset.card_union_add_card_inter Au Su
      have hle_Tu := Finset.card_le_card hun_sub
      have hint_eq : Au ∩ Su = (bHallFP D W ∩ SP).filter fun e => e.1 = u := by
        ext e; simp only [Au, Su, Finset.mem_inter, Finset.mem_filter]; tauto
      rw [← hint_eq]; have := hSP_c u; dsimp only [Au, Su] at *; omega
    have hQ_le : ∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
        ((D.inNbrs w).card - (D.outNbrs w).card)) ≤ ((bHallFQ D W ∩ SQ).image φQ).card := by
      rw [Finset.card_image_of_injOn (hφQ_inj.mono (Finset.inter_subset_right))]
      have hsp : (bHallFQ D W ∩ SQ).card = ∑ w : Fin n, ((bHallFQ D W ∩ SQ).filter fun e => e.2 = w).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc (bHallFQ D W ∩ SQ).card = ∑ _e ∈ bHallFQ D W ∩ SQ, 1 := by simp
          _ = ∑ e ∈ bHallFQ D W ∩ SQ, ∑ w : Fin n, if e.2 = w then 1 else 0 :=
                Finset.sum_congr rfl fun e _ => by simp
      rw [hsp]; refine Finset.sum_le_sum fun w _ => ?_
      let Bw := (bHallFQ D W).filter fun e => e.2 = w
      let Sw := SQ.filter fun e => e.2 = w
      let Tw := (arcSet D).filter fun e => e.2 = w
      have hTw : Tw.card = (D.inNbrs w).card := by
        refine Finset.card_bij (fun e _ => e.1)
          (fun e he => by
            have h := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
            rw [(Finset.mem_filter.mp he).2] at h; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          (fun _ h1 _ h2 heq => Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
          (fun u hu => ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
      have hun_sub : Bw ∪ Sw ⊆ Tw := Finset.union_subset
        (fun e he => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1⟩, (Finset.mem_filter.mp he).2⟩)
        (fun e he => Finset.mem_filter.mpr ⟨hSQ_sub (Finset.mem_filter.mp he).1, (Finset.mem_filter.mp he).2⟩)
      have hcard_un := Finset.card_union_add_card_inter Bw Sw
      have hle_Tw := Finset.card_le_card hun_sub
      have hint_eq : Bw ∩ Sw = (bHallFQ D W ∩ SQ).filter fun e => e.2 = w := by
        ext e; simp only [Bw, Sw, Finset.mem_inter, Finset.mem_filter]; tauto
      rw [← hint_eq]; have := hSQ_c w; dsimp only [Bw, Sw] at *; omega
    have hsubW_P : (bHallFP D W ∩ SP).image φP ⊆ W := fun p hp => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heF, heS⟩ := Finset.mem_inter.mp he
      obtain ⟨_, heW, hO⟩ := (Finset.mem_filter.mp heF).2
      obtain ⟨h1, h2 | hadj⟩ := hφP_st e heS
      · have : φP e = e := Prod.ext h1 h2; rwa [this]
      · have : φP e = (e.1, (φP e).2) := Prod.ext h1 rfl
        rw [this]; exact hO _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    have hsubW_Q : (bHallFQ D W ∩ SQ).image φQ ⊆ W := fun p hp => by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨heF, heS⟩ := Finset.mem_inter.mp he
      obtain ⟨_, heW, hI⟩ := (Finset.mem_filter.mp heF).2
      obtain ⟨h2, h1 | hadj⟩ := hφQ_st e heS
      · have : φQ e = e := Prod.ext h1 h2; rwa [this]
      · have : φQ e = ((φQ e).1, e.2) := Prod.ext rfl h2
        rw [this]; exact hI _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩)
    have hdisj' : Disjoint ((bHallFP D W ∩ SP).image φP) ((bHallFQ D W ∩ SQ).image φQ) :=
      hdisj.mono (Finset.image_subset_image Finset.inter_subset_right)
        (Finset.image_subset_image Finset.inter_subset_right)
    have hunW := Finset.card_le_card (Finset.union_subset hsubW_P hsubW_Q)
    rw [Finset.card_union_of_disjoint hdisj'] at hunW
    omega

/-- In-Predecessor Hall predicate (`Prop C3-P1`). -/
def HallPredHolds {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ j : Fin n, ∀ S : Finset (Fin n), S ⊆ D.inNbrs j →
    S.card ≤ (S.biUnion D.inNbrs \ D.inNbrs j).card

/-- Out-Successor Hall predicate (`Prop C3-P1`, dual). -/
def HallSuccHolds {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ i : Fin n, ∀ T : Finset (Fin n), T ⊆ D.outNbrs i →
    T.card ≤ (T.biUnion D.outNbrs \ D.outNbrs i).card

/-- **`Prop C3-P1` (In-Predecessor Hall ⇒ `BHallHolds`, even non-Eulerian!):** -/
theorem hallPred_implies_bHall {n : ℕ} (D : OrientedDigraph n) (hH : HallPredHolds D) :
    BHallHolds D := by
  have hex_pi : ∀ j : Fin n, ∃ π : {u : Fin n // u ∈ D.inNbrs j} → Fin n,
      Function.Injective π ∧ ∀ u, π u ∈ D.inNbrs u.1 \ D.inNbrs j := fun j => by
    let fam : {u : Fin n // u ∈ D.inNbrs j} → Finset (Fin n) := fun u => D.inNbrs u.1 \ D.inNbrs j
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective fam).mp fun s => ?_
    let S : Finset (Fin n) := s.image Subtype.val
    have hS_sub : S ⊆ D.inNbrs j := fun u hu => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu; exact x.2
    have hS_card : S.card = s.card := Finset.card_image_of_injective s Subtype.val_injective
    have hU_eq : s.biUnion fam = S.biUnion D.inNbrs \ D.inNbrs j := by
      ext w; simp only [fam, S, Finset.mem_biUnion, Finset.mem_sdiff, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hw1, hw2⟩; exact ⟨⟨x.1, ⟨x, hx, rfl⟩, hw1⟩, hw2⟩
      · rintro ⟨⟨u, ⟨x, hx, rfl⟩, hw1⟩, hw2⟩; exact ⟨x, hx, hw1, hw2⟩
    rw [hU_eq, ← hS_card]; exact hH j S hS_sub
  choose π hπ_inj hπ_mem using hex_pi
  refine bHall_of_capacity_split D
    (fun p => if D.adj p.1 p.2 = true then 1 else 0)
    (fun p => if D.adj p.1 p.2 = true then 0 else 1)
    (fun p _ => by by_cases h : D.adj p.1 p.2 = true <;> simp [h]) ?_ ?_
  · intro u A hA
    have hsub : A ⊆ A ∪ A.biUnion D.outNbrs := Finset.subset_union_left
    calc (A.card : ℝ)
        = ∑ w ∈ A, (if D.adj u w = true then (1 : ℝ) else 0) := by
            rw [Finset.sum_congr rfl fun w hw => ite_eq_left (Finset.mem_filter.mp (hA hw)).2]; simp
      _ ≤ ∑ w ∈ A ∪ A.biUnion D.outNbrs, (if D.adj u w = true then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by split_ifs <;> norm_num
  · intro w B hB
    let img : Finset (Fin n) := (B.attach).image fun v => π w ⟨v.1, hB v.2⟩
    have himg_card : img.card = B.card := by
      rw [Finset.card_image_of_injective _ fun v1 v2 heq => by
        have hsub : (⟨v1.1, hB v1.2⟩ : {u // u ∈ D.inNbrs w}) = ⟨v2.1, hB v2.2⟩ := hπ_inj w heq
        exact Subtype.ext (congrArg (Subtype.val : {u // u ∈ D.inNbrs w} → Fin n) hsub), Finset.card_attach]
    have himg_sub : img ⊆ B ∪ B.biUnion D.inNbrs := fun u hu => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
      have hm := (Finset.mem_sdiff.mp (hπ_mem w ⟨v.1, hB v.2⟩)).1
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v.1, v.2, hm⟩)
    calc (B.card : ℝ) = (img.card : ℝ) := by exact_mod_cast himg_card.symm
      _ = ∑ u ∈ img, (if D.adj u w = true then (0 : ℝ) else 1) := by
            have h1 : ∑ u ∈ img, (if D.adj u w = true then (0 : ℝ) else 1) = ∑ _u ∈ img, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu => by
                obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hu
                have hnot := (Finset.mem_sdiff.mp (hπ_mem w ⟨v.1, hB v.2⟩)).2
                have hfa : ¬(D.adj (π w ⟨v.1, hB v.2⟩) w = true) := fun ha =>
                  hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
                exact ite_eq_right hfa
            rw [h1]; simp
      _ ≤ ∑ u ∈ B ∪ B.biUnion D.inNbrs, (if D.adj u w = true then (0 : ℝ) else 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by split_ifs <;> norm_num

/-- **`Prop C3-P1` (Out-Successor Hall ⇒ `BHallHolds`).** -/
theorem hallSucc_implies_bHall {n : ℕ} (D : OrientedDigraph n) (hH : HallSuccHolds D) :
    BHallHolds D := by
  rw [← s20_rev_bHall_iff D]
  refine hallPred_implies_bHall D.rev fun i T hT => ?_
  have hT' : T ⊆ D.outNbrs i := by simpa [OrientedDigraph.rev_inNbrs] using hT
  have hbi : T.biUnion D.rev.inNbrs = T.biUnion D.outNbrs :=
    Finset.biUnion_congr rfl fun u _ => D.rev_inNbrs u
  rw [hbi, D.rev_inNbrs]; exact hH i T hT'

theorem hallPred_implies_bMHall {n : ℕ} (D : OrientedDigraph n) (hH : HallPredHolds D) :
    BMHallHolds D := fun W hW => by
  have h1 : ∑ u : Fin n, (((bHallFP D W).filter fun p => p.1 = u).card -
      ((D.outNbrs u).card - (D.inNbrs u).card)) ≤ (bHallFP D W).card := by
    refine (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq ?_
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ p ∈ bHallFP D W, ∑ u : Fin n, (if p.1 = u then 1 else 0)
        = ∑ _p ∈ bHallFP D W, 1 := Finset.sum_congr rfl fun p _ => by simp
      _ = (bHallFP D W).card := by simp
  have h2 : ∑ w : Fin n, (((bHallFQ D W).filter fun p => p.2 = w).card -
      ((D.inNbrs w).card - (D.outNbrs w).card)) ≤ (bHallFQ D W).card := by
    refine (Finset.sum_le_sum fun _ _ => Nat.sub_le _ _).trans_eq ?_
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    calc ∑ p ∈ bHallFQ D W, ∑ w : Fin n, (if p.2 = w then 1 else 0)
        = ∑ _p ∈ bHallFQ D W, 1 := Finset.sum_congr rfl fun p _ => by simp
      _ = (bHallFQ D W).card := by simp
  exact (add_le_add h1 h2).trans (hallPred_implies_bHall D hH W hW)

theorem hallSucc_implies_bMHall {n : ℕ} (D : OrientedDigraph n) (hH : HallSuccHolds D) :
    BMHallHolds D := by
  rw [← s20_rev_bMHall_iff D]
  refine hallPred_implies_bMHall D.rev fun i T hT => ?_
  have hT' : T ⊆ D.outNbrs i := by simpa [OrientedDigraph.rev_inNbrs] using hT
  have hbi : T.biUnion D.rev.inNbrs = T.biUnion D.outNbrs :=
    Finset.biUnion_congr rfl fun u _ => D.rev_inNbrs u
  rw [hbi, D.rev_inNbrs]; exact hH i T hT'

/-! ### Part 2 — `Thm S1-5`: `d`-Regular `QFree(d - 2)` (`d ≥ 5`) ⇒ `EQC(2)` & Unconditional `6`-Regular `CH(4)`! -/

private lemma s20_shortest_cycle_in_set {n : ℕ} (D : OrientedDigraph n) (S : Finset (Fin n))
    (hS : S.Nonempty) (hdeg : ∀ v ∈ S, ∃ w ∈ S, D.adj v w = true) :
    ∃ (k : ℕ) (hk : 1 ≤ k) (_ : k ≤ S.card) (f : Fin k → Fin n),
      Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (∀ i : Fin k, D.adj (f i) (f ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) = true) ∧
      (∀ t : ℕ, 1 ≤ t → t < k → ∀ v ∈ S, ¬∃ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ S) ∧ p 0 = v ∧ p (Fin.last t) = v ∧
        ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true) := by
  let P : ℕ → Prop := fun k => 1 ≤ k ∧ ∃ p : Fin (k + 1) → Fin n,
    (∀ i, p i ∈ S) ∧ p 0 = p (Fin.last k) ∧ ∀ i : Fin k, D.adj (p i.castSucc) (p i.succ) = true
  have hex : ∃ k, P k := by
    obtain ⟨v0, hv0⟩ := hS
    have hwalk : ∀ t : ℕ, ∃ p : Fin (t + 1) → Fin n,
        (∀ i, p i ∈ S) ∧ ∀ i : Fin t, D.adj (p i.castSucc) (p i.succ) = true := by
      intro t; induction t with
      | zero => exact ⟨fun _ => v0, fun _ => hv0, fun i => Fin.elim0 i⟩
      | succ t ih =>
          obtain ⟨p, hpS, hpA⟩ := ih
          obtain ⟨w, hwS, hpw⟩ := hdeg (p (Fin.last t)) (hpS _)
          exact ⟨Fin.snoc p w,
            fun i => Fin.lastCases (by simpa using hwS) (fun j => by simpa using hpS j) i,
            fun i => Fin.lastCases (by
              rw [show (Fin.last t).succ = Fin.last (t + 1) from rfl, Fin.snoc_last, Fin.snoc_castSucc]; exact hpw)
              (fun j => by rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hpA j) i⟩
    obtain ⟨p, hpS, hpA⟩ := hwalk S.card
    have hni : ¬Function.Injective p := fun hi => by
      have hc := Fintype.card_le_of_injective (fun i : Fin (S.card + 1) => (⟨p i, hpS i⟩ : S))
        (fun a b h => hi (congrArg Subtype.val h))
      simp [Fintype.card_fin] at hc
    unfold Function.Injective at hni; push Not at hni
    obtain ⟨i, j, hpij, hij⟩ := hni
    have hsub : ∀ (a b : ℕ) (hba : a < b) (hb : b ≤ S.card), p ⟨a, by omega⟩ = p ⟨b, by omega⟩ → P (b - a) :=
      fun a b hba hb heq =>
        ⟨by omega, fun r => p ⟨a + r.val, by omega⟩, fun r => hpS _,
          heq.trans (congrArg p (Fin.ext (by dsimp; omega))), fun r => hpA ⟨a + r.val, by omega⟩⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.val - i.val, hsub i.val j.val hlt (by omega) hpij⟩
    · exact ⟨i.val - j.val, hsub j.val i.val hgt (by omega) hpij.symm⟩
  let k := Nat.find hex
  obtain ⟨hk1, p, hpS, hp_end, hpA⟩ := Nat.find_spec hex
  have hmin : ∀ t : ℕ, 1 ≤ t → t < k → ∀ q : Fin (t + 1) → Fin n,
      (∀ i, q i ∈ S) → q 0 = q (Fin.last t) → ¬∀ i : Fin t, D.adj (q i.castSucc) (q i.succ) = true :=
    fun t ht1 htk q hqS hqend hqA => Nat.find_min hex htk ⟨ht1, q, hqS, hqend, hqA⟩
  have hfinj : Function.Injective (fun i : Fin k => p i.castSucc) := fun i j heq => by
    by_contra hne
    have hcut : ∀ (a b : ℕ) (hba : a < b) (hb : b < k), p ⟨a, by omega⟩ ≠ p ⟨b, by omega⟩ :=
      fun a b hba hb he => hmin (b - a) (by omega) (by omega)
        (fun r => p ⟨a + r.val, by omega⟩) (fun r => hpS _)
        (he.trans (congrArg p (Fin.ext (by dsimp; omega)))) (fun r => hpA ⟨a + r.val, by omega⟩)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hcut i.val j.val hlt j.isLt heq
    · exact hcut j.val i.val hgt i.isLt heq.symm
  have hk_le : k ≤ S.card := by
    have hc := Fintype.card_le_of_injective (fun i : Fin k => (⟨p i.castSucc, hpS i.castSucc⟩ : S))
      (fun a b h => hfinj (congrArg Subtype.val h))
    simpa [Fintype.card_fin] using hc
  refine ⟨k, hk1, hk_le, fun i => p i.castSucc, hfinj, fun i => hpS i.castSucc, fun i => ?_,
    fun t ht1 htk v _ ⟨q, hqS, hq0, hqt, hqA⟩ => hmin t ht1 htk q hqS (hq0.trans hqt.symm) hqA⟩
  by_cases hlast : i.val + 1 = k
  · have hm : (i.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
    have h1 := hpA i
    rw [show i.succ = Fin.last k from Fin.ext (by simp [hlast]), ← hp_end] at h1
    have h0 : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc = 0 := Fin.ext (by simp [hm])
    dsimp only; rwa [h0]
  · have hm : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have h1 := hpA i
    have hs : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k).castSucc = i.succ := Fin.ext (by simp [hm])
    dsimp only; rwa [hs]

/-- **Theorem `S1-5` (All `d`-Regular `QFree(d - 2)` Digraphs Satisfy `EQC(2)` for ALL `d ≥ 5`):** -/
theorem dRegular_qfree_pred2_eqc2 {n d : ℕ} (hd : 5 ≤ d) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (d - 2)) (hreg : D.DoublyRegular d) :
    2 * arcCount D ≤ D.twoBallCount := by
  let Y : Fin n → Finset (Fin n) := fun u =>
    Finset.univ.filter fun w => D.cumBall 2 u w = true ∧ D.adj u w = false
  let d2 : Fin n → ℕ := fun u => (Y u).card
  let Sneg : Finset (Fin n) := Finset.univ.filter fun u => d2 u ≤ d - 1
  let Spos : Finset (Fin n) := Finset.univ.filter fun v => d + 1 ≤ d2 v
  have hdisj : Disjoint Sneg Spos := Finset.disjoint_left.mpr fun v h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have h3free : ¬D.hasDirectedCycleLe 3 := fun ⟨k, h1, h2, v, hw⟩ => hfree ⟨k, h1, by omega, v, hw⟩
  -- For any `u ∈ Sneg`, establish the full 4-step structural characterization!
  have hstruct : ∀ u ∈ Sneg,
      d2 u = d - 1 ∧
      (∀ v ∈ D.outNbrs u, v ∈ Spos ∨
        (d ≤ d2 v ∧ (∀ w ∈ (D.outNbrs u).erase v, w ∈ Spos ∧ (D.inNbrs w ∩ Sneg).card ≤ d - 2))) := by
    intro u hu
    have hdu2 : d2 u ≤ d - 1 := (Finset.mem_filter.mp hu).2
    let H := D.outNbrs u
    have hH_card : H.card = d := hreg.1 u
    have hOext_sub_Y : ∀ v ∈ H, D.outNbrs v \ H ⊆ Y u := fun v hv w hw => by
      obtain ⟨hwO, hwnH⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (D.cumBall_two_eq_true_iff u w).mpr
          (Or.inr ⟨v, (Finset.mem_filter.mp hv).2, w, (Finset.mem_filter.mp hwO).2, rfl⟩),
        by by_contra h; exact hwnH (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h⟩)⟩
    have hO_out_pos : ∀ v ∈ H, ∃ w ∈ H, D.adj v w = true := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : D.outNbrs v ⊆ Y u := fun w hw =>
        hOext_sub_Y v hv (Finset.mem_sdiff.mpr ⟨hw, fun hm =>
          hno w hm (Finset.mem_filter.mp hw).2⟩)
      have hc := Finset.card_le_card hsub; rw [show (D.outNbrs v).card = d from hreg.1 v] at hc; change (Y u).card ≤ d - 1 at hdu2; omega
    let G : Finset (Fin n) := H.filter fun v => (D.outNbrs v ∩ H).card = 1
    -- Common Step 1 output: `G.Nonempty`, `e(H) ≤ 2d - 2`, every `w ∈ H \ G` points to `G`,
    -- and every `v ∈ H \ G` either has a 2-step vertex in `H` outside `O(v)` OR is B1b!
    have hstep1 :
        G.Nonempty ∧
        (∑ v ∈ H, (D.outNbrs v ∩ H).card ≤ 2 * d - 2) ∧
        (∀ w ∈ H, w ∉ G → ∃ g ∈ G, D.adj w g = true) ∧
        (∀ v ∈ H,
          (∃ z ∈ H, D.cumBall 2 v z = true ∧ D.adj v z = false) ∨
          (∀ w ∈ H.erase v, D.adj v w = true ∧ w ∈ G ∧ ∃ w' ∈ H.erase v, D.adj w' w = true)) := by
      have hHasDCyc : (∃ f : Fin d → Fin n, Function.Injective f ∧ (∀ i, f i ∈ H) ∧
          ∀ i : Fin d, D.adj (f i) (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = true) →
          G.Nonempty ∧
          (∑ v ∈ H, (D.outNbrs v ∩ H).card ≤ 2 * d - 2) ∧
          (∀ w ∈ H, w ∉ G → ∃ g ∈ G, D.adj w g = true) ∧
          (∀ v ∈ H,
            (∃ z ∈ H, D.cumBall 2 v z = true ∧ D.adj v z = false) ∨
            (∀ w ∈ H.erase v, D.adj v w = true ∧ w ∈ G ∧ ∃ w' ∈ H.erase v, D.adj w' w = true)) := by
        rintro ⟨f, hfinj, hfH, hfc⟩
        have hwalk : ∀ (t : ℕ) (a : Fin d), D.hasWalk t (f a) (f ⟨(a.val + t) % d, Nat.mod_lt _ (by omega)⟩) :=
          s20_walk_len_eq_card_mod (by omega) D f hfc
        have hchord : ∀ i j : Fin d, D.adj (f i) (f j) = true → (j.val + d - i.val) % d ≤ 2 := by
          intro i j hij; by_contra hgt; push Not at hgt
          have hi := i.isLt; have hj := j.isLt
          have hlt1 : (j.val + d - i.val) % d < d := Nat.mod_lt _ (by omega)
          have hlt2 : (i.val + d - j.val) % d < d := Nat.mod_lt _ (by omega)
          have hpos_i : 0 < (i.val + d - j.val) % d := by
            by_contra h0
            have := (s20_mod_diff_zero_iff d j.val i.val (by omega) hj hi).mp (by omega)
            have heq : i = j := Fin.ext this.symm; subst heq; rw [D.irrefl] at hij; cases hij
          have hsum_eq : (j.val + d - i.val) % d + (i.val + d - j.val) % d = d := by
            have hsum : ((j.val + d - i.val) % d + (i.val + d - j.val) % d) % d = 0 := by
              rw [Nat.add_mod_mod, Nat.mod_add_mod]
              by_cases h1 : i.val ≤ j.val
              · rw [show j.val + d - i.val = (j.val - i.val) + d by omega,
                  show (j.val - i.val) + d + (i.val + d - j.val) = 2 * d by omega,
                  show 2 * d = 0 + d * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
              · rw [show i.val + d - j.val = (i.val - j.val) + d by omega,
                  show j.val + d - i.val + ((i.val - j.val) + d) = 2 * d by omega,
                  show 2 * d = 0 + d * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
            by_cases hlt : (j.val + d - i.val) % d + (i.val + d - j.val) % d < d
            · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
            · rw [show (j.val + d - i.val) % d + (i.val + d - j.val) % d =
                ((j.val + d - i.val) % d + (i.val + d - j.val) % d - d) + d by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum; omega
          have hw := hwalk ((i.val + d - j.val) % d) j
          have hw' : D.hasWalk ((i.val + d - j.val) % d) (f j) (f i) := by
            convert hw using 2; exact Fin.ext (s20_mod_step_eq d i.val j.val (by omega) hi hj).symm
          exact hfree ⟨1 + (i.val + d - j.val) % d, by omega, by omega, f i,
            D.hasWalk_trans ⟨f j, hij, rfl⟩ hw'⟩
        have hH_eq : H = Finset.univ.image f := (Finset.eq_of_subset_of_card_le
          (fun x hx => let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hfH i)
          (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hH_card])).symm
        let idx : ℕ → Fin d := fun t => ⟨t % d, Nat.mod_lt _ (by omega)⟩
        let Ch : Finset (Fin d) := Finset.univ.filter fun i => D.adj (f i) (f (idx (i.val + 2))) = true
        have hO_eq : ∀ i : Fin d, D.outNbrs (f i) ∩ H =
            if i ∈ Ch then {f (idx (i.val + 1)), f (idx (i.val + 2))} else {f (idx (i.val + 1))} := by
          intro i; refine Finset.Subset.antisymm ?_ ?_
          · intro w hw
            obtain ⟨hwO, hwH⟩ := Finset.mem_inter.mp hw
            have hiw := (Finset.mem_filter.mp hwO).2
            rw [hH_eq] at hwH; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hwH
            have hle2 := hchord i j hiw
            have hne0 : (j.val + d - i.val) % d ≠ 0 := fun h0 => by
              have := (s20_mod_diff_zero_iff d i.val j.val (by omega) i.isLt j.isLt).mp h0
              have heq : i = j := Fin.ext this; subst heq; rw [D.irrefl] at hiw; cases hiw
            rcases (show (j.val + d - i.val) % d = 1 ∨ (j.val + d - i.val) % d = 2 by omega) with h1 | h2
            · have hj : j = idx (i.val + 1) := Fin.ext ((s20_mod_diff_eq_iff d i.val j.val 1 (by omega) i.isLt j.isLt (by omega)).mp h1)
              subst hj; split_ifs <;> simp
            · have hj : j = idx (i.val + 2) := Fin.ext ((s20_mod_diff_eq_iff d i.val j.val 2 (by omega) i.isLt j.isLt (by omega)).mp h2)
              subst hj; simp [Ch, hiw]
          · intro w hw; split_ifs at hw with hi
            · rcases Finset.mem_insert.mp hw with rfl | h2
              · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩, hfH _⟩
              · rw [Finset.mem_singleton.mp h2]
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩, hfH _⟩
            · rw [Finset.mem_singleton.mp hw]
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩, hfH _⟩
        have hidx_ne : ∀ a b : ℕ, a % d ≠ b % d → f (idx a) ≠ f (idx b) := fun a b hab heq =>
          hab (congrArg Fin.val (hfinj heq))
        have hcard_O : ∀ i : Fin d, (D.outNbrs (f i) ∩ H).card = if i ∈ Ch then 2 else 1 := fun i => by
          rw [hO_eq i]; split_ifs with hi
          · refine Finset.card_pair (hidx_ne (i.val + 1) (i.val + 2) ?_)
            have := i.isLt; by_cases h1 : i.val + 2 < d
            · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h1]; omega
            · by_cases h2 : i.val + 1 < d
              · rw [Nat.mod_eq_of_lt h2, show i.val + 2 = d by omega, Nat.mod_self]; omega
              · rw [show i.val + 1 = d by omega, Nat.mod_self,
                  show i.val + 2 = 1 + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
          · simp
        have hG_iff : ∀ i : Fin d, f i ∈ G ↔ i ∉ Ch := fun i => by
          simp only [G, Finset.mem_filter, hfH i, true_and, hcard_O i]; split_ifs with hi <;> simp [hi]
        have hCh_adj : ∀ i ∈ Ch, ∀ j ∈ Ch, i ≠ j →
            (j.val + d - i.val) % d = 1 ∨ (j.val + d - i.val) % d = d - 1 := by
          intro i hi j hj hne
          set r := (j.val + d - i.val) % d
          have hr_lt : r < d := Nat.mod_lt _ (by omega)
          have hr_pos : 0 < r := by
            by_contra h0
            exact hne (Fin.ext ((s20_mod_diff_zero_iff d i.val j.val (by omega) i.isLt j.isLt).mp (by omega)))
          by_contra hbad; push Not at hbad
          have hj_eq : j = idx (i.val + r) := Fin.ext ((s20_mod_diff_eq_iff d i.val j.val r (by omega) i.isLt j.isLt hr_lt).mp rfl)
          have hw1 : D.hasWalk 1 (f i) (f (idx (i.val + 2))) := ⟨_, (Finset.mem_filter.mp hi).2, rfl⟩
          have hw2 : D.hasWalk (r - 2) (f (idx (i.val + 2))) (f j) := by
            have hw := hwalk (r - 2) (idx (i.val + 2))
            have hidx_eq : (⟨((idx (i.val + 2)).val + (r - 2)) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = j := by
              rw [hj_eq]; apply Fin.ext; dsimp only [idx]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show i.val + 2 + (r - 2) = i.val + r by omega]
            rwa [hidx_eq] at hw
          have hw3 : D.hasWalk 1 (f j) (f (idx (j.val + 2))) := ⟨_, (Finset.mem_filter.mp hj).2, rfl⟩
          have hw4 : D.hasWalk (d - r - 2) (f (idx (j.val + 2))) (f i) := by
            have hw := hwalk (d - r - 2) (idx (j.val + 2))
            convert hw using 2; apply Fin.ext; dsimp only [idx]
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.val = (i.val + r) % d from congrArg Fin.val hj_eq,
              show (i.val + r) % d + 2 + (d - r - 2) = (i.val + r) % d + (d - r) by omega,
              Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
              show i.val + r + (d - r) = i.val + d by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          have htot := D.hasWalk_trans (D.hasWalk_trans hw1 hw2) (D.hasWalk_trans hw3 hw4)
          exact hfree ⟨d - 2, by omega, le_rfl, f i, (show 1 + (r - 2) + (1 + (d - r - 2)) = d - 2 by omega) ▸ htot⟩
        have hCh_le2 : Ch.card ≤ 2 := by
          by_contra hgt; push Not at hgt
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Ch.card)
          have hrem : ((Ch.erase a).erase b).Nonempty := Finset.card_pos.mp (by
            have h1 : b ∈ Ch.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
            rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]; omega)
          obtain ⟨c, hc⟩ := hrem
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hcC : c ∈ Ch := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
          have h1 := hCh_adj a ha b hb hab
          have h2 := hCh_adj a ha c hcC hca.symm
          have h3 := hCh_adj b hb c hcC hcb.symm
          have hdif_ne : ∀ x y : Fin d, x ≠ y → (x.val + d - a.val) % d ≠ (y.val + d - a.val) % d :=
            fun x y hxy h => hxy (Fin.ext (by
              have hx := (s20_mod_diff_eq_iff d a.val x.val ((x.val + d - a.val) % d) (by omega) a.isLt x.isLt (Nat.mod_lt _ (by omega))).mp rfl
              have hy := (s20_mod_diff_eq_iff d a.val y.val ((y.val + d - a.val) % d) (by omega) a.isLt y.isLt (Nat.mod_lt _ (by omega))).mp rfl
              rw [hx, hy, h]))
          rcases h1 with hb1 | hb1 <;> rcases h2 with hc1 | hc1
          · exact hdif_ne b c hcb.symm (hb1.trans hc1.symm)
          · have hb' : b.val = (a.val + 1) % d := (s20_mod_diff_eq_iff d a.val b.val 1 (by omega) a.isLt b.isLt (by omega)).mp hb1
            have hc' : c.val = (a.val + (d - 1)) % d := (s20_mod_diff_eq_iff d a.val c.val (d - 1) (by omega) a.isLt c.isLt (by omega)).mp hc1
            have hcb_val : (c.val + d - b.val) % d = d - 2 :=
              (s20_mod_diff_eq_iff d b.val c.val (d - 2) (by omega) b.isLt c.isLt (by omega)).mpr (by
                rw [hb', hc', show ((a.val + 1) % d + (d - 2)) % d = (a.val + 1 + (d - 2)) % d by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
                  show a.val + 1 + (d - 2) = a.val + (d - 1) by omega])
            omega
          · have hb' : b.val = (a.val + (d - 1)) % d := (s20_mod_diff_eq_iff d a.val b.val (d - 1) (by omega) a.isLt b.isLt (by omega)).mp hb1
            have hc' : c.val = (a.val + 1) % d := (s20_mod_diff_eq_iff d a.val c.val 1 (by omega) a.isLt c.isLt (by omega)).mp hc1
            have hcb_val : (c.val + d - b.val) % d = 2 :=
              (s20_mod_diff_eq_iff d b.val c.val 2 (by omega) b.isLt c.isLt (by omega)).mpr (by
                rw [hb', hc', show ((a.val + (d - 1)) % d + 2) % d = (a.val + (d - 1) + 2) % d by
                  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod],
                  show a.val + (d - 1) + 2 = (a.val + 1) + d by omega, Nat.add_mod_right])
            omega
          · exact hdif_ne b c hcb.symm (hb1.trans hc1.symm)
        have hG_ne : G.Nonempty := by
          obtain ⟨i, hi⟩ : ∃ i : Fin d, i ∉ Ch := by
            by_contra hall; push Not at hall
            have h := Finset.eq_univ_iff_forall.mpr hall
            rw [h, Finset.card_univ, Fintype.card_fin] at hCh_le2; omega
          exact ⟨f i, (hG_iff i).mpr hi⟩
        have heH_le : ∑ v ∈ H, (D.outNbrs v ∩ H).card ≤ 2 * d - 2 := by
          have h1 : ∑ v ∈ H, (D.outNbrs v ∩ H).card = ∑ i : Fin d, (D.outNbrs (f i) ∩ H).card := by
            conv_lhs => arg 1; rw [hH_eq]
            exact Finset.sum_image (f := fun v => (D.outNbrs v ∩ H).card) (fun _ _ _ _ h => hfinj h)
          rw [h1, Finset.sum_congr rfl fun i _ => hcard_O i]
          have hsum_eq : ∑ i : Fin d, (if i ∈ Ch then 2 else 1) = d + Ch.card := by
            have : ∀ i : Fin d, (if i ∈ Ch then 2 else 1) = 1 + if i ∈ Ch then 1 else 0 := fun i => by split_ifs <;> omega
            simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_filter]
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
            congr 1; exact congrArg Finset.card (by ext i; simp)
          omega
        have htoG : ∀ w ∈ H, w ∉ G → ∃ g ∈ G, D.adj w g = true := by
          intro w hw hwnG; rw [hH_eq] at hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
          have hiC : i ∈ Ch := by by_contra h; exact hwnG ((hG_iff i).mpr h)
          by_cases h1 : idx (i.val + 1) ∉ Ch
          · exact ⟨f (idx (i.val + 1)), (hG_iff _).mpr h1, hfc i⟩
          · push Not at h1
            have h2 : idx (i.val + 2) ∉ Ch := fun h2C => by
              have hne_idx : ∀ s t : ℕ, s < t → t < d → idx (i.val + s) ≠ idx (i.val + t) :=
                fun s t hst htd heq => by
                  have h1' : (i.val + s) % d = (i.val + t) % d := congrArg Fin.val heq
                  have h2' := congrArg (fun z => (z + d - i.val) % d) h1'
                  have hs := (s20_mod_diff_eq_iff d i.val ((i.val + s) % d) s (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                  have ht := (s20_mod_diff_eq_iff d i.val ((i.val + t) % d) t (by omega) i.isLt (Nat.mod_lt _ (by omega)) htd).mpr rfl
                  rw [hs, ht] at h2'; omega
              have h0eq : idx (i.val + 0) = i := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i.isLt])
              have h01 : i ≠ idx (i.val + 1) := fun h => hne_idx 0 1 (by omega) (by omega) (h0eq.trans h)
              have h02 : i ≠ idx (i.val + 2) := fun h => hne_idx 0 2 (by omega) (by omega) (h0eq.trans h)
              have h12 : idx (i.val + 1) ≠ idx (i.val + 2) := hne_idx 1 2 (by omega) (by omega)
              have hsub3 : ({i, idx (i.val + 1), idx (i.val + 2)} : Finset (Fin d)) ⊆ Ch := fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl <;> assumption
              have hc3 : ({i, idx (i.val + 1), idx (i.val + 2)} : Finset (Fin d)).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
                  Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
              have := Finset.card_le_card hsub3; omega
            exact ⟨f (idx (i.val + 2)), (hG_iff _).mpr h2, (Finset.mem_filter.mp hiC).2⟩
        have hstep3_A : ∀ v ∈ H, ∃ z ∈ H, D.cumBall 2 v z = true ∧ D.adj v z = false := by
          intro v hv; rw [hH_eq] at hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
          have hmod_add : ∀ a b : ℕ, ((a % d) + b) % d = (a + b) % d := fun a b => by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hnot_in : ∀ (t : ℕ), 2 ≤ t → t ≤ 3 → (t = 2 → i ∉ Ch) →
              D.adj (f i) (f (idx (i.val + t))) = false := fun t ht2 ht3 hni => by
            by_contra htrue
            have hmem : f (idx (i.val + t)) ∈ D.outNbrs (f i) ∩ H :=
              Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩, hfH _⟩
            rw [hO_eq i] at hmem
            have hneq : ∀ s : ℕ, s ≤ 2 → s < t → idx (i.val + t) ≠ idx (i.val + s) := fun s hs hst heq => by
              have h1' : (i.val + t) % d = (i.val + s) % d := congrArg Fin.val heq
              have h2' := congrArg (fun z => (z + d - i.val) % d) h1'
              have ht' := (s20_mod_diff_eq_iff d i.val ((i.val + t) % d) t (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
              have hs' := (s20_mod_diff_eq_iff d i.val ((i.val + s) % d) s (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
              rw [ht', hs'] at h2'; omega
            split_ifs at hmem with hiC
            · rcases Finset.mem_insert.mp hmem with h1 | h2
              · exact hneq 1 (by omega) (by omega) (hfinj h1)
              · by_cases hteq : t = 2
                · exact hni hteq hiC
                · exact hneq 2 (by omega) (by omega) (hfinj (Finset.mem_singleton.mp h2))
            · exact hneq 1 (by omega) (by omega) (hfinj (Finset.mem_singleton.mp hmem))
          by_cases hiC : i ∈ Ch
          · refine ⟨f (idx (i.val + 3)), hfH _, (D.cumBall_two_eq_true_iff _ _).mpr
              (Or.inr ⟨f (idx (i.val + 2)), (Finset.mem_filter.mp hiC).2, f (idx (i.val + 3)), ?_, rfl⟩),
              hnot_in 3 (by omega) le_rfl (by omega)⟩
            have hc := hfc (idx (i.val + 2))
            have heq : (⟨((idx (i.val + 2)).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = idx (i.val + 3) :=
              Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
            rwa [heq] at hc
          · refine ⟨f (idx (i.val + 2)), hfH _, (D.cumBall_two_eq_true_iff _ _).mpr
              (Or.inr ⟨f (idx (i.val + 1)), hfc i, f (idx (i.val + 2)), ?_, rfl⟩),
              hnot_in 2 le_rfl (by omega) (fun _ => hiC)⟩
            have hc := hfc (idx (i.val + 1))
            have heq : (⟨((idx (i.val + 1)).val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = idx (i.val + 2) :=
              Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
            rwa [heq] at hc
        exact ⟨hG_ne, heH_le, htoG, fun v hv => Or.inl (hstep3_A v hv)⟩
      by_cases hA : ∃ f : Fin d → Fin n, Function.Injective f ∧ (∀ i, f i ∈ H) ∧
          ∀ i : Fin d, D.adj (f i) (f ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩) = true
      · exact hHasDCyc hA
      · -- Case B: NO spanning `d`-cycle in `H`! Shortest cycle has exact length `d - 1`.
        have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨k, hk1, hk_le, f, hfinj, hfH, hfc, _⟩ := s20_shortest_cycle_in_set D H hH_ne hO_out_pos
        have hk_ge : d - 1 ≤ k := by
          by_contra hlt
          exact hfree ⟨k, hk1, by omega, f ⟨0, by omega⟩, by
            have hw := s20_walk_len_eq_card_mod (by omega) D f hfc k ⟨0, by omega⟩
            simpa [Nat.mod_self] using hw⟩
        have hk_eq : k = d - 1 := by
          by_contra hne; have hkd : k = d := by omega
          subst hkd; exact hA ⟨f, hfinj, hfH, hfc⟩
        subst hk_eq
        have hwalk : ∀ (t : ℕ) (a : Fin (d - 1)),
            D.hasWalk t (f a) (f ⟨(a.val + t) % (d - 1), Nat.mod_lt _ (by omega)⟩) :=
          s20_walk_len_eq_card_mod (by omega) D f hfc
        let idx : ℕ → Fin (d - 1) := fun t => ⟨t % (d - 1), Nat.mod_lt _ (by omega)⟩
        have hmod_add : ∀ a b : ℕ, ((a % (d - 1)) + b) % (d - 1) = (a + b) % (d - 1) := fun a b => by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        let C : Finset (Fin n) := Finset.univ.image f
        have hC_card : C.card = d - 1 := by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
        have hC_sub : C ⊆ H := fun z hz => let ⟨i, _, hi⟩ := Finset.mem_image.mp hz; hi ▸ hfH i
        have hdiff_card : (H \ C).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hC_sub; omega
        obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have hx_mem : x ∈ H \ C := hx_eq ▸ Finset.mem_singleton_self x
        have hxH : x ∈ H := (Finset.mem_sdiff.mp hx_mem).1
        have hx_notC : x ∉ C := (Finset.mem_sdiff.mp hx_mem).2
        have hH_eq : H = insert x C := by
          ext z; constructor
          · intro hz; by_cases hC : z ∈ C
            · exact Finset.mem_insert_of_mem hC
            · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨hz, hC⟩)))
          · intro hz; rcases Finset.mem_insert.mp hz with rfl | hC; exact hxH; exact hC_sub hC
        have hC_chordless : ∀ i j : Fin (d - 1), D.adj (f i) (f j) = true → j = idx (i.val + 1) := by
          intro i j hij
          have hi := i.isLt; have hj := j.isLt
          have hne0 : (j.val + (d - 1) - i.val) % (d - 1) ≠ 0 := fun h0 => by
            have := (s20_mod_diff_zero_iff (d - 1) i.val j.val (by omega) hi hj).mp h0
            have heq : i = j := Fin.ext this; subst heq; rw [D.irrefl] at hij; cases hij
          have hle1 : (j.val + (d - 1) - i.val) % (d - 1) ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hlt1 := Nat.mod_lt (j.val + (d - 1) - i.val) (show 0 < d - 1 by omega)
            have hlt2 := Nat.mod_lt (i.val + (d - 1) - j.val) (show 0 < d - 1 by omega)
            have hpos_i : 0 < (i.val + (d - 1) - j.val) % (d - 1) := by
              by_contra h0
              have := (s20_mod_diff_zero_iff (d - 1) j.val i.val (by omega) hj hi).mp (by omega)
              have heq : i = j := Fin.ext this.symm; subst heq; rw [D.irrefl] at hij; cases hij
            have hsum_eq : (j.val + (d - 1) - i.val) % (d - 1) + (i.val + (d - 1) - j.val) % (d - 1) = d - 1 := by
              have hsum : ((j.val + (d - 1) - i.val) % (d - 1) + (i.val + (d - 1) - j.val) % (d - 1)) % (d - 1) = 0 := by
                rw [Nat.add_mod_mod, Nat.mod_add_mod]
                by_cases h1 : i.val ≤ j.val
                · rw [show j.val + (d - 1) - i.val = (j.val - i.val) + (d - 1) by omega,
                    show (j.val - i.val) + (d - 1) + (i.val + (d - 1) - j.val) = 2 * (d - 1) by omega,
                    show 2 * (d - 1) = 0 + (d - 1) * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
                · rw [show i.val + (d - 1) - j.val = (i.val - j.val) + (d - 1) by omega,
                    show j.val + (d - 1) - i.val + ((i.val - j.val) + (d - 1)) = 2 * (d - 1) by omega,
                    show 2 * (d - 1) = 0 + (d - 1) * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
              by_cases hlt : (j.val + (d - 1) - i.val) % (d - 1) + (i.val + (d - 1) - j.val) % (d - 1) < d - 1
              · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
              · rw [show (j.val + (d - 1) - i.val) % (d - 1) + (i.val + (d - 1) - j.val) % (d - 1) =
                  ((j.val + (d - 1) - i.val) % (d - 1) + (i.val + (d - 1) - j.val) % (d - 1) - (d - 1)) + (d - 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum; omega
            have hw := hwalk ((i.val + (d - 1) - j.val) % (d - 1)) j
            have hw' : D.hasWalk ((i.val + (d - 1) - j.val) % (d - 1)) (f j) (f i) := by
              convert hw using 2; exact Fin.ext (s20_mod_step_eq (d - 1) i.val j.val (by omega) hi hj).symm
            exact hfree ⟨1 + (i.val + (d - 1) - j.val) % (d - 1), by omega, by omega, f i,
              D.hasWalk_trans ⟨f j, hij, rfl⟩ hw'⟩
          exact Fin.ext ((s20_mod_diff_eq_iff (d - 1) i.val j.val 1 (by omega) hi hj (by omega)).mp (by omega))
        have hO_fi_C : ∀ i : Fin (d - 1), D.outNbrs (f i) ∩ C = {f (idx (i.val + 1))} := fun i => by
          ext z; simp only [Finset.mem_inter, Finset.mem_singleton, OrientedDigraph.outNbrs,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hi, hC⟩; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hC
            exact congrArg f (hC_chordless i j hi)
          · rintro rfl; exact ⟨hfc i, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
        have hOx_eq : D.outNbrs x ∩ H = D.outNbrs x ∩ C := by
          ext z; rw [hH_eq]; constructor
          · intro hz; obtain ⟨hzO, hzH⟩ := Finset.mem_inter.mp hz
            rcases Finset.mem_insert.mp hzH with rfl | hC
            · have := (Finset.mem_filter.mp hzO).2; rw [D.irrefl] at this; cases this
            · exact Finset.mem_inter.mpr ⟨hzO, hC⟩
          · intro hz; exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1, Finset.mem_insert_of_mem (Finset.mem_inter.mp hz).2⟩
        have hOx_ne : (D.outNbrs x ∩ C).Nonempty := by
          obtain ⟨w, hwH, hxw⟩ := hO_out_pos x hxH
          have : w ∈ D.outNbrs x ∩ H := Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw⟩, hwH⟩
          rw [hOx_eq] at this; exact ⟨w, this⟩
        by_cases hIx : ∃ a : Fin (d - 1), D.adj (f a) x = true
        · -- Subcase B2: `I_x ∩ C ≠ ∅`! Inserting `x` kills `s = 1` via `hA`.
          have hpair_gap : ∀ a b : Fin (d - 1), D.adj (f a) x = true → D.adj x (f b) = true →
              b = idx (a.val + 2) := by
            intro a b hax hxb
            set s := (b.val + (d - 1) - a.val) % (d - 1)
            have hs_lt : s < d - 1 := Nat.mod_lt _ (by omega)
            have hne0 : s ≠ 0 := fun h0 => by
              have := (s20_mod_diff_zero_iff (d - 1) a.val b.val (by omega) a.isLt b.isLt).mp h0
              have heq : a = b := Fin.ext this; subst heq
              rw [D.antisymm _ _ hax] at hxb; cases hxb
            have hne1 : s ≠ 1 := fun h1 => by
              have hb_eq : b = idx (a.val + 1) := Fin.ext
                ((s20_mod_diff_eq_iff (d - 1) a.val b.val 1 (by omega) a.isLt b.isLt (by omega)).mp h1)
              let g : Fin d → Fin n := fun t =>
                if t.val = 0 then f a else if t.val = 1 then x else f (idx (a.val + (t.val - 1)))
              have hginj : Function.Injective g := fun t1 t2 heq => by
                have hfa_eq : f a = f (idx (a.val + 0)) := congrArg f (Fin.ext (by simp [idx, Nat.mod_eq_of_lt a.isLt]))
                have hne_fx : ∀ r : Fin (d - 1), f r ≠ x := fun r hr => hx_notC (hr ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
                by_cases h10 : t1.val = 0 <;> by_cases h20 : t2.val = 0
                · exact Fin.ext (by omega)
                · by_cases h21 : t2.val = 1
                  · simp only [g, h10, h21, ↓reduceIte, one_ne_zero] at heq; exact absurd heq (hne_fx a)
                  · simp only [g, h10, h20, h21, ↓reduceIte] at heq
                    have hv := congrArg (fun z => (z + (d - 1) - a.val) % (d - 1)) (congrArg Fin.val (hfinj (hfa_eq.symm.trans heq)))
                    have h0' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + 0) % (d - 1)) 0 (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    have h2' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + (t2.val - 1)) % (d - 1)) (t2.val - 1) (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    rw [h0', h2'] at hv; omega
                · by_cases h11 : t1.val = 1
                  · simp only [g, h11, h20, ↓reduceIte, one_ne_zero] at heq; exact absurd heq.symm (hne_fx a)
                  · simp only [g, h10, h11, h20, ↓reduceIte] at heq
                    have hv := congrArg (fun z => (z + (d - 1) - a.val) % (d - 1)) (congrArg Fin.val (hfinj (hfa_eq.symm.trans heq.symm)))
                    have h0' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + 0) % (d - 1)) 0 (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    have h1' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + (t1.val - 1)) % (d - 1)) (t1.val - 1) (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    rw [h0', h1'] at hv; omega
                · by_cases h11 : t1.val = 1 <;> by_cases h21 : t2.val = 1
                  · exact Fin.ext (by omega)
                  · simp only [g, h11, h20, h21, ↓reduceIte] at heq; exact absurd heq.symm (hne_fx _)
                  · simp only [g, h10, h11, h21, ↓reduceIte] at heq; exact absurd heq (hne_fx _)
                  · simp only [g, h10, h11, h20, h21, ↓reduceIte] at heq
                    have hv := congrArg (fun z => (z + (d - 1) - a.val) % (d - 1)) (congrArg Fin.val (hfinj heq))
                    have h1' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + (t1.val - 1)) % (d - 1)) (t1.val - 1) (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    have h2' := (s20_mod_diff_eq_iff (d - 1) a.val ((a.val + (t2.val - 1)) % (d - 1)) (t2.val - 1) (by omega) a.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                    rw [h1', h2'] at hv; omega
              apply hA; refine ⟨g, hginj, fun t => by dsimp only [g]; split_ifs <;> first | exact hfH _ | exact hxH, fun t => ?_⟩
              have ht := t.isLt
              by_cases h0 : t.val = 0
              · simpa [g, h0, Nat.mod_eq_of_lt (show 1 < d by omega)] using hax
              · by_cases h1' : t.val = 1
                · have hmod : (1 + 1) % d = 2 := Nat.mod_eq_of_lt (by omega)
                  simp only [g, h1', one_ne_zero, ↓reduceIte]
                  rw [hmod]
                  simpa [show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (2 : ℕ) - 1 = 1 by rfl, ← hb_eq] using hxb
                · by_cases hl : t.val + 1 = d
                  · have hmod : (t.val + 1) % d = 0 := by rw [hl, Nat.mod_self]
                    simp only [g, h0, h1', hmod, ↓reduceIte]
                    have hc := hfc (idx (a.val + (t.val - 1)))
                    have heq : (⟨((idx (a.val + (t.val - 1))).val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = a :=
                      Fin.ext (by dsimp only [idx]; rw [hmod_add, show a.val + (t.val - 1) + 1 = a.val + (d - 1) by omega,
                        Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
                    rwa [heq] at hc
                  · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt (by omega)
                    simp only [g, h0, h1', hmod, show t.val + 1 ≠ 0 by omega, show t.val + 1 ≠ 1 by omega, ↓reduceIte]
                    have hc := hfc (idx (a.val + (t.val - 1)))
                    have heq : (⟨((idx (a.val + (t.val - 1))).val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) =
                        idx (a.val + (t.val + 1 - 1)) :=
                      Fin.ext (by dsimp only [idx]; rw [hmod_add, show a.val + (t.val - 1) + 1 = a.val + (t.val + 1 - 1) by omega])
                    rwa [heq] at hc
            have hle2 : s ≤ 2 := by
              by_contra hge3; push Not at hge3
              have hback_len : (a.val + (d - 1) - b.val) % (d - 1) = d - 1 - s :=
                (s20_mod_diff_eq_iff (d - 1) b.val a.val (d - 1 - s) (by omega) b.isLt a.isLt (by omega)).mpr (by
                  have hsum : b.val = (a.val + s) % (d - 1) :=
                    (s20_mod_diff_eq_iff (d - 1) a.val b.val s (by omega) a.isLt b.isLt hs_lt).mp rfl
                  rw [hsum, hmod_add, show a.val + s + (d - 1 - s) = a.val + (d - 1) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt])
              have hw := hwalk (d - 1 - s) b
              have hstep := s20_mod_step_eq (d - 1) a.val b.val (by omega) a.isLt b.isLt
              rw [hback_len] at hstep
              have hw' : D.hasWalk (d - 1 - s) (f b) (f a) := by convert hw using 2; exact Fin.ext hstep.symm
              exact hfree ⟨2 + (d - 1 - s), by omega, by omega, f a,
                D.hasWalk_trans ⟨x, hax, ⟨f b, hxb, rfl⟩⟩ hw'⟩
            exact Fin.ext ((s20_mod_diff_eq_iff (d - 1) a.val b.val 2 (by omega) a.isLt b.isLt (by omega)).mp (by omega))
          obtain ⟨a0, ha0⟩ := hIx
          obtain ⟨w0, hw0⟩ := hOx_ne
          obtain ⟨hb0_adj, hb0C⟩ := Finset.mem_inter.mp hw0
          obtain ⟨b0, _, rfl⟩ := Finset.mem_image.mp hb0C
          have hb0_x : D.adj x (f b0) = true := (Finset.mem_filter.mp hb0_adj).2
          have hb0_eq : b0 = idx (a0.val + 2) := hpair_gap a0 b0 ha0 hb0_x
          have huniq_a : ∀ a : Fin (d - 1), D.adj (f a) x = true → a = a0 := fun a ha => by
            have h1 := hpair_gap a b0 ha hb0_x
            have h2 : (a.val + 2) % (d - 1) = (a0.val + 2) % (d - 1) := congrArg Fin.val (h1.symm.trans hb0_eq)
            have h3 := congrArg (fun z => (z + (d - 1) - 2) % (d - 1)) h2
            have ha' : ((a.val + 2) % (d - 1) + (d - 1) - 2) % (d - 1) = a.val := by
              rw [show (a.val + 2) % (d - 1) + (d - 1) - 2 = (a.val + 2) % (d - 1) + (d - 3) by omega,
                hmod_add, show a.val + 2 + (d - 3) = a.val + (d - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]
            have ha0' : ((a0.val + 2) % (d - 1) + (d - 1) - 2) % (d - 1) = a0.val := by
              rw [show (a0.val + 2) % (d - 1) + (d - 1) - 2 = (a0.val + 2) % (d - 1) + (d - 3) by omega,
                hmod_add, show a0.val + 2 + (d - 3) = a0.val + (d - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt a0.isLt]
            exact Fin.ext (by rw [ha', ha0'] at h3; exact h3)
          have hOx_sing : D.outNbrs x ∩ H = {f (idx (a0.val + 2))} := by
            rw [hOx_eq]; ext z; simp only [Finset.mem_inter, Finset.mem_singleton,
              OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hxz, hC⟩; obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hC
              exact congrArg f (hpair_gap a0 b ha0 hxz)
            · rintro rfl; exact ⟨hb0_eq ▸ hb0_x, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
          have hOf_eq : ∀ i : Fin (d - 1), D.outNbrs (f i) ∩ H =
              if i = a0 then {f (idx (i.val + 1)), x} else {f (idx (i.val + 1))} := fun i => by
            ext z; rw [hH_eq]; constructor
            · intro hz; obtain ⟨hzO, hzH⟩ := Finset.mem_inter.mp hz
              rcases Finset.mem_insert.mp hzH with rfl | hC
              · have := huniq_a i (Finset.mem_filter.mp hzO).2; subst this; simp
              · have hm : z ∈ D.outNbrs (f i) ∩ C := Finset.mem_inter.mpr ⟨hzO, hC⟩
                rw [hO_fi_C i, Finset.mem_singleton] at hm; subst hm; split_ifs <;> simp
            · intro hz; split_ifs at hz with hi
              · rcases Finset.mem_insert.mp hz with rfl | hx'
                · exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩,
                    Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩
                · rw [Finset.mem_singleton.mp hx']
                  exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi ▸ ha0⟩,
                    Finset.mem_insert_self _ _⟩
              · rw [Finset.mem_singleton.mp hz]
                exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩,
                  Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩
          have hxG : x ∈ G := Finset.mem_filter.mpr ⟨hxH, by rw [hOx_sing, Finset.card_singleton]⟩
          have hcard_Of : ∀ i : Fin (d - 1), (D.outNbrs (f i) ∩ H).card = if i = a0 then 2 else 1 := fun i => by
            rw [hOf_eq i]; split_ifs
            · exact Finset.card_pair fun h => hx_notC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
            · simp
          have hfiG : ∀ i : Fin (d - 1), i ≠ a0 → f i ∈ G := fun i hne =>
            Finset.mem_filter.mpr ⟨hfH i, by rw [hcard_Of i, ite_eq_right hne]⟩
          have heH_le : ∑ v ∈ H, (D.outNbrs v ∩ H).card ≤ 2 * d - 2 := by
            rw [hH_eq, Finset.sum_insert hx_notC, show (D.outNbrs x ∩ insert x C).card = 1 by
              rw [← hH_eq, hOx_sing, Finset.card_singleton],
              Finset.sum_image (fun _ _ _ _ h => hfinj h)]
            have hsum_eq : ∑ i : Fin (d - 1), (D.outNbrs (f i) ∩ insert x C).card = d := by
              have : ∀ i : Fin (d - 1), (D.outNbrs (f i) ∩ insert x C).card = 1 + if i = a0 then 1 else 0 :=
                fun i => by rw [← hH_eq, hcard_Of i]; split_ifs <;> omega
              simp_rw [this, Finset.sum_add_distrib]; simp [Fintype.card_fin]; omega
            omega
          have htoG : ∀ w ∈ H, w ∉ G → ∃ g ∈ G, D.adj w g = true := fun w hw hwnG => by
            rw [hH_eq] at hw; rcases Finset.mem_insert.mp hw with rfl | hC
            · exact absurd hxG hwnG
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              by_cases hi : i = a0
              · subst hi; exact ⟨x, hxG, ha0⟩
              · exact absurd (hfiG i hi) hwnG
          have hstep3_B2 : ∀ v ∈ H, ∃ z ∈ H, D.cumBall 2 v z = true ∧ D.adj v z = false := fun v hv => by
            rw [hH_eq] at hv; rcases Finset.mem_insert.mp hv with hvx | hC
            · rw [hvx]; refine ⟨f (idx (a0.val + 3)), hfH _, (D.cumBall_two_eq_true_iff _ _).mpr
                (Or.inr ⟨f (idx (a0.val + 2)), hb0_eq ▸ hb0_x, f (idx (a0.val + 3)), ?_, rfl⟩), ?_⟩
              · have hc := hfc (idx (a0.val + 2))
                have heq : (⟨((idx (a0.val + 2)).val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = idx (a0.val + 3) :=
                  Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
                rwa [heq] at hc
              · by_contra htrue
                have hm : f (idx (a0.val + 3)) ∈ D.outNbrs x ∩ H :=
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩, hfH _⟩
                rw [hOx_sing, Finset.mem_singleton] at hm
                have h23 := congrArg (fun z => (z + (d - 1) - a0.val) % (d - 1)) (congrArg Fin.val (hfinj hm))
                have h3' := (s20_mod_diff_eq_iff (d - 1) a0.val ((a0.val + 3) % (d - 1)) 3 (by omega) a0.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                have h2' := (s20_mod_diff_eq_iff (d - 1) a0.val ((a0.val + 2) % (d - 1)) 2 (by omega) a0.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                rw [h3', h2'] at h23; omega
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
              refine ⟨f (idx (i.val + 2)), hfH _, (D.cumBall_two_eq_true_iff _ _).mpr
                (Or.inr ⟨f (idx (i.val + 1)), hfc i, f (idx (i.val + 2)), ?_, rfl⟩), ?_⟩
              · have hc := hfc (idx (i.val + 1))
                have heq : (⟨((idx (i.val + 1)).val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = idx (i.val + 2) :=
                  Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
                rwa [heq] at hc
              · by_contra htrue
                have hm : f (idx (i.val + 2)) ∈ D.outNbrs (f i) ∩ H :=
                  Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩, hfH _⟩
                rw [hOf_eq i] at hm
                have h12 : idx (i.val + 2) ≠ idx (i.val + 1) := fun heq => by
                  have h' := congrArg (fun z => (z + (d - 1) - i.val) % (d - 1)) (congrArg Fin.val heq)
                  have h2' := (s20_mod_diff_eq_iff (d - 1) i.val ((i.val + 2) % (d - 1)) 2 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                  have h1' := (s20_mod_diff_eq_iff (d - 1) i.val ((i.val + 1) % (d - 1)) 1 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
                  rw [h2', h1'] at h'; omega
                split_ifs at hm with hi
                · rcases Finset.mem_insert.mp hm with h1 | h2
                  · exact h12 (hfinj h1)
                  · exact hx_notC ((Finset.mem_singleton.mp h2) ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
                · exact h12 (hfinj (Finset.mem_singleton.mp hm))
          exact ⟨⟨x, hxG⟩, heH_le, htoG, fun v hv => Or.inl (hstep3_B2 v hv)⟩
        · -- Subcase B1: `I_x ∩ C = ∅`! Every `f i ∈ G`!
          push Not at hIx
          have hOf_eq : ∀ i : Fin (d - 1), D.outNbrs (f i) ∩ H = {f (idx (i.val + 1))} := fun i => by
            ext z; rw [hH_eq]; constructor
            · intro hz; obtain ⟨hzO, hzH⟩ := Finset.mem_inter.mp hz
              rcases Finset.mem_insert.mp hzH with rfl | hC
              · exact absurd (Finset.mem_filter.mp hzO).2 (hIx i)
              · have hm : z ∈ D.outNbrs (f i) ∩ C := Finset.mem_inter.mpr ⟨hzO, hC⟩
                rwa [hO_fi_C i] at hm
            · intro hz; rw [Finset.mem_singleton.mp hz]
              exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩,
                Finset.mem_insert_of_mem (Finset.mem_image_of_mem f (Finset.mem_univ _))⟩
          have hC_G : ∀ i : Fin (d - 1), f i ∈ G := fun i =>
            Finset.mem_filter.mpr ⟨hfH i, by rw [hOf_eq i, Finset.card_singleton]⟩
          have heH_le : ∑ v ∈ H, (D.outNbrs v ∩ H).card ≤ 2 * d - 2 := by
            rw [hH_eq, Finset.sum_insert hx_notC, Finset.sum_image (fun _ _ _ _ h => hfinj h)]
            have h1 : (D.outNbrs x ∩ insert x C).card ≤ d - 1 := by
              rw [← hH_eq, hOx_eq, ← hC_card]; exact Finset.card_le_card Finset.inter_subset_right
            have h2 : ∑ i : Fin (d - 1), (D.outNbrs (f i) ∩ insert x C).card = d - 1 := by
              simp_rw [← hH_eq, hOf_eq, Finset.card_singleton]; simp [Fintype.card_fin]
            omega
          have htoG : ∀ w ∈ H, w ∉ G → ∃ g ∈ G, D.adj w g = true := fun w hw hwnG => by
            rw [hH_eq] at hw; rcases Finset.mem_insert.mp hw with rfl | hC
            · obtain ⟨g, hg⟩ := hOx_ne
              obtain ⟨hxg, hgC⟩ := Finset.mem_inter.mp hg
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hgC
              exact ⟨f i, hC_G i, (Finset.mem_filter.mp hxg).2⟩
            · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC; exact absurd (hC_G i) hwnG
          refine ⟨⟨f ⟨0, by omega⟩, hC_G _⟩, heH_le, htoG, fun v hv => ?_⟩
          rw [hH_eq] at hv; rcases Finset.mem_insert.mp hv with hvx | hC
          · rw [hvx]; by_cases hfull : ∀ i : Fin (d - 1), D.adj x (f i) = true
            · refine Or.inr fun w hw => ?_
              have hwC : w ∈ C := by
                have := (Finset.mem_erase.mp hw).2
                rw [hH_eq] at this
                exact (Finset.mem_insert.mp this).resolve_left (Finset.mem_erase.mp hw).1
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hwC
              let prev : Fin (d - 1) := idx (i.val + (d - 2))
              have hprev_adj : D.adj (f prev) (f i) = true := by
                have hc := hfc prev
                have heq : (⟨(prev.val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = i :=
                  Fin.ext (by dsimp only [prev, idx]; rw [hmod_add, show i.val + (d - 2) + 1 = i.val + (d - 1) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
                rwa [heq] at hc
              have hprev_ne_x : f prev ≠ x := fun h => hx_notC (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ _))
              exact ⟨hfull i, hC_G i, f prev, Finset.mem_erase.mpr ⟨hprev_ne_x, hfH prev⟩, hprev_adj⟩
            · push Not at hfull
              obtain ⟨j0, hj0⟩ := hfull
              obtain ⟨w0, hw0⟩ := hOx_ne
              obtain ⟨hxw0, hw0C⟩ := Finset.mem_inter.mp hw0
              obtain ⟨i0, _, rfl⟩ := Finset.mem_image.mp hw0C
              have hex_step : ∃ i : Fin (d - 1), D.adj x (f i) = true ∧ D.adj x (f (idx (i.val + 1))) = false := by
                by_contra hno; push Not at hno
                have hiter : ∀ t : ℕ, D.adj x (f (idx (i0.val + t))) = true := fun t => by
                  induction t with
                  | zero =>
                      have : idx (i0.val + 0) = i0 := Fin.ext (by simp [idx, Nat.mod_eq_of_lt i0.isLt])
                      rw [this]; exact (Finset.mem_filter.mp hxw0).2
                  | succ t ih =>
                      have h1 := Bool.eq_true_of_not_eq_false (hno _ ih)
                      have heq : idx ((idx (i0.val + t)).val + 1) = idx (i0.val + (t + 1)) :=
                        Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
                      rwa [heq] at h1
                have h := hiter ((j0.val + (d - 1) - i0.val) % (d - 1))
                have hjeq : idx (i0.val + (j0.val + (d - 1) - i0.val) % (d - 1)) = j0 :=
                  Fin.ext (s20_mod_step_eq (d - 1) j0.val i0.val (by omega) j0.isLt i0.isLt)
                rw [hjeq] at h; exact hj0 h
              obtain ⟨i, hiT, hiF⟩ := hex_step
              exact Or.inl ⟨f (idx (i.val + 1)), hfH _,
                (D.cumBall_two_eq_true_iff _ _).mpr (Or.inr ⟨f i, hiT, f (idx (i.val + 1)), hfc i, rfl⟩), hiF⟩
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
            refine Or.inl ⟨f (idx (i.val + 2)), hfH _, (D.cumBall_two_eq_true_iff _ _).mpr
              (Or.inr ⟨f (idx (i.val + 1)), hfc i, f (idx (i.val + 2)), ?_, rfl⟩), ?_⟩
            · have hc := hfc (idx (i.val + 1))
              have heq : (⟨((idx (i.val + 1)).val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = idx (i.val + 2) :=
                Fin.ext (by dsimp only [idx]; rw [hmod_add, add_assoc])
              rwa [heq] at hc
            · by_contra htrue
              have hm : f (idx (i.val + 2)) ∈ D.outNbrs (f i) ∩ H :=
                Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩, hfH _⟩
              rw [hOf_eq i, Finset.mem_singleton] at hm
              have h' := congrArg (fun z => (z + (d - 1) - i.val) % (d - 1)) (congrArg Fin.val (hfinj hm))
              have h2' := (s20_mod_diff_eq_iff (d - 1) i.val ((i.val + 2) % (d - 1)) 2 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
              have h1' := (s20_mod_diff_eq_iff (d - 1) i.val ((i.val + 1) % (d - 1)) 1 (by omega) i.isLt (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl
              rw [h2', h1'] at h'; omega
    obtain ⟨hG_ne, heH_le, htoG, hstep3_dich⟩ := hstep1
    -- Step 2: `|Y u| = d - 1`, `∀ g ∈ G, O g \ H = Y u`, `e(Y u, H) = 0`, and `D[Y u]` is acyclic!
    have hOext_card : ∀ v ∈ H, (D.outNbrs v \ H).card = d - (D.outNbrs v ∩ H).card := fun v _ => by
      have h := Finset.card_sdiff_add_card_inter (D.outNbrs v) H
      have hd_v : (D.outNbrs v).card = d := hreg.1 v; omega
    have hYu_card : (Y u).card = d - 1 := by
      obtain ⟨g0, hg0⟩ := hG_ne
      have hg0H : g0 ∈ H := (Finset.mem_filter.mp hg0).1
      have hg01 : (D.outNbrs g0 ∩ H).card = 1 := (Finset.mem_filter.mp hg0).2
      have hle := Finset.card_le_card (hOext_sub_Y g0 hg0H)
      rw [hOext_card g0 hg0H, hg01] at hle; change (Y u).card ≤ d - 1 at hdu2; omega
    have hOg_eq_Y : ∀ g ∈ G, D.outNbrs g \ H = Y u := fun g hg =>
      Finset.eq_of_subset_of_card_le (hOext_sub_Y g (Finset.mem_filter.mp hg).1)
        (by rw [hOext_card g (Finset.mem_filter.mp hg).1, (Finset.mem_filter.mp hg).2, hYu_card])
    have hno_back : ∀ y ∈ Y u, ∀ w ∈ H, D.adj y w = false := fun y hy w hw => by
      by_contra htrue; have hyw := Bool.eq_true_of_not_eq_false htrue
      by_cases hwG : w ∈ G
      · have hwy : D.adj w y = true := by
          rw [← hOg_eq_Y w hwG] at hy; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        rw [D.antisymm w y hwy] at hyw; cases hyw
      · obtain ⟨g, hgG, hwg⟩ := htoG w hw hwG
        have hgy : D.adj g y = true := by
          rw [← hOg_eq_Y g hgG] at hy; exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
        exact h3free ⟨3, by omega, le_rfl, y, ⟨w, hyw, ⟨g, hwg, ⟨y, hgy, rfl⟩⟩⟩⟩
    have hY_acyclic : ∀ Z : Finset (Fin n), Z ⊆ Y u → Z.Nonempty →
        ∃ yStar ∈ Z, ∀ z ∈ Z, D.adj yStar z = false := fun Z hZY hZne => by
      by_contra hno; push Not at hno
      have hdegZ : ∀ y ∈ Z, ∃ z ∈ Z, D.adj y z = true :=
        fun y hy => let ⟨z, hz, ha⟩ := hno y hy; ⟨z, hz, Bool.eq_true_of_not_eq_false ha⟩
      obtain ⟨t, ht1, htle, fY, hfinjY, hfZ, hfYc, _⟩ := s20_shortest_cycle_in_set D Z hZne hdegZ
      have hZY_card : Z.card ≤ d - 1 := (Finset.card_le_card hZY).trans_eq hYu_card
      have ht_ge : d - 1 ≤ t := by
        by_contra hlt
        exact hfree ⟨t, ht1, by omega, fY ⟨0, by omega⟩, by
          have hw := s20_walk_len_eq_card_mod (by omega) D fY hfYc t ⟨0, by omega⟩
          simpa [Nat.mod_self] using hw⟩
      have ht_eq : t = d - 1 := by omega
      subst ht_eq
      have hY_img : Y u = Finset.univ.image fY := (Finset.eq_of_subset_of_card_le
        (fun z hz => let ⟨i, _, hi⟩ := Finset.mem_image.mp hz; hi ▸ hZY (hfZ i))
        (by rw [Finset.card_image_of_injective _ hfinjY, Finset.card_fin, hYu_card])).symm
      -- Every `y ∈ Y u` has an in-neighbor in `Y u`, so `|I_y ∩ H| ≤ d - 1`!
      have he_upper : ∑ v ∈ H, (D.outNbrs v ∩ Y u).card ≤ (d - 1) * (d - 1) := by
        have hswap : ∑ v ∈ H, (D.outNbrs v ∩ Y u).card = ∑ y ∈ Y u, (D.inNbrs y ∩ H).card := by
          calc ∑ v ∈ H, (D.outNbrs v ∩ Y u).card
              = ∑ v ∈ H, ∑ y ∈ Y u, if D.adj v y = true then 1 else 0 :=
                  Finset.sum_congr rfl fun v _ => by
                    rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
                    congr 1; ext y; simp [OrientedDigraph.outNbrs, and_comm]
            _ = ∑ y ∈ Y u, ∑ v ∈ H, if D.adj v y = true then 1 else 0 := Finset.sum_comm
            _ = ∑ y ∈ Y u, (D.inNbrs y ∩ H).card :=
                  Finset.sum_congr rfl fun y _ => by
                    rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]
                    congr 1; ext v; simp [OrientedDigraph.inNbrs, and_comm]
        rw [hswap]
        calc ∑ y ∈ Y u, (D.inNbrs y ∩ H).card
            ≤ ∑ _y ∈ Y u, (d - 1) := Finset.sum_le_sum fun y hy => by
                rw [hY_img] at hy; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
                let prev : Fin (d - 1) := ⟨(i.val + (d - 2)) % (d - 1), Nat.mod_lt _ (by omega)⟩
                have hprev_adj : D.adj (fY prev) (fY i) = true := by
                  have hc := hfYc prev
                  have heq : (⟨(prev.val + 1) % (d - 1), Nat.mod_lt _ (by omega)⟩ : Fin (d - 1)) = i :=
                    Fin.ext (by dsimp only [prev]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
                      show i.val + (d - 2) + 1 = i.val + (d - 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
                  rwa [heq] at hc
                have hprev_notH : fY prev ∉ H := fun hpH => by
                  have h1 : D.adj u (fY prev) = true := (Finset.mem_filter.mp hpH).2
                  have h2 : D.adj u (fY prev) = false := (Finset.mem_filter.mp (hZY (hfZ prev))).2.2
                  rw [h1] at h2; cases h2
                have hsub : D.inNbrs (fY i) ∩ H ⊆ (D.inNbrs (fY i)).erase (fY prev) := fun w hw =>
                  Finset.mem_erase.mpr ⟨fun heq => hprev_notH (heq ▸ (Finset.mem_inter.mp hw).2), (Finset.mem_inter.mp hw).1⟩
                have hpm : fY prev ∈ D.inNbrs (fY i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev_adj⟩
                calc (D.inNbrs (fY i) ∩ H).card ≤ ((D.inNbrs (fY i)).erase (fY prev)).card := Finset.card_le_card hsub
                  _ = d - 1 := by rw [Finset.card_erase_of_mem hpm, show (D.inNbrs (fY i)).card = d from hreg.2 (fY i)]
          _ = (d - 1) * (d - 1) := by rw [Finset.sum_const, smul_eq_mul, hYu_card]
      have he_lower : d * d - (2 * d - 2) ≤ ∑ v ∈ H, (D.outNbrs v ∩ Y u).card := by
        have hsum_eq : ∑ v ∈ H, (D.outNbrs v ∩ Y u).card + ∑ v ∈ H, (D.outNbrs v ∩ H).card = d * d := by
          rw [← Finset.sum_add_distrib]
          calc ∑ v ∈ H, ((D.outNbrs v ∩ Y u).card + (D.outNbrs v ∩ H).card)
              = ∑ _v ∈ H, d := Finset.sum_congr rfl fun v hv => by
                  have heq : D.outNbrs v ∩ Y u = D.outNbrs v \ H := by
                    ext w; constructor
                    · intro hw; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1, fun hwH => by
                        have hnot : D.adj u w = false := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2.2
                        have ha : D.adj u w = true := (Finset.mem_filter.mp hwH).2
                        rw [ha] at hnot; cases hnot⟩
                    · intro hw; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hOext_sub_Y v hv hw⟩
                  rw [heq, Finset.card_sdiff_add_card_inter, show (D.outNbrs v).card = d from hreg.1 v]
            _ = d * d := by rw [Finset.sum_const, smul_eq_mul, hH_card]
        omega
      have hbad : (d - 1) * (d - 1) < d * d - (2 * d - 2) := by
        have h5d : 5 * d ≤ d * d := Nat.mul_le_mul_right d hd
        have hle1 : 2 * d - 2 ≤ d * d := by omega
        zify [show 1 ≤ d by omega, hle1, show 2 ≤ 2 * d by omega]
        nlinarith
      omega
    -- Step 3: For every `v ∈ H`, `|Y v| ≥ d` via a sink `y* ∈ O(v) ∩ Y(u)`; and `v ∈ Spos` if `∃ z ∈ H ∩ Y v`!
    have hYv_ge_d : ∀ v ∈ H, d ≤ d2 v ∧
        ((∃ z ∈ H, D.cumBall 2 v z = true ∧ D.adj v z = false) → v ∈ Spos) := fun v hv => by
      let Z := D.outNbrs v ∩ Y u
      have hZne : Z.Nonempty := by
        have hlt : (D.outNbrs v ∩ H).card ≤ d - 1 := by
          have hsub : D.outNbrs v ∩ H ⊆ H.erase v := fun w hw =>
            Finset.mem_erase.mpr ⟨(fun heq => by
              subst heq; have := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).1).2
              rw [D.irrefl] at this; cases this), (Finset.mem_inter.mp hw).2⟩
          have hc := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hv, hH_card] at hc; exact hc
        have heqZ : Z = D.outNbrs v \ H := by
          ext w; constructor
          · intro hw; exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).1, fun hwH => by
              have hnot : D.adj u w = false := (Finset.mem_filter.mp (Finset.mem_inter.mp hw).2).2.2
              have ha : D.adj u w = true := (Finset.mem_filter.mp hwH).2
              rw [ha] at hnot; cases hnot⟩
          · intro hw; exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hw).1, hOext_sub_Y v hv hw⟩
        exact Finset.card_pos.mp (by rw [heqZ, hOext_card v hv]; omega)
      obtain ⟨yStar, hyZ, hysink⟩ := hY_acyclic Z Finset.inter_subset_right hZne
      have hvy : D.adj v yStar = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hyZ).1).2
      have hyY : yStar ∈ Y u := (Finset.mem_inter.mp hyZ).2
      have hOy_sub_Yv : D.outNbrs yStar ⊆ Y v := fun w hw => by
        have hyw := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (D.cumBall_two_eq_true_iff v w).mpr (Or.inr ⟨yStar, hvy, w, hyw, rfl⟩), ?_⟩
        by_contra htrue; have hvw := Bool.eq_true_of_not_eq_false htrue
        by_cases hwH : w ∈ H
        · have := hno_back yStar hyY w hwH; rw [hyw] at this; cases this
        · have hwY : w ∈ Y u := hOext_sub_Y v hv (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, hwH⟩)
          have := hysink w (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩, hwY⟩)
          rw [hyw] at this; cases this
      have hOy_disj_H : ∀ z ∈ H, z ∉ D.outNbrs yStar := fun z hzH hzO => by
        have := hno_back yStar hyY z hzH; rw [(Finset.mem_filter.mp hzO).2] at this; cases this
      refine ⟨by have hc := Finset.card_le_card hOy_sub_Yv; rw [show (D.outNbrs yStar).card = d from hreg.1 yStar] at hc; exact hc,
        fun ⟨z, hzH, hz2, hzn1⟩ => ?_⟩
      have hzYv : z ∈ Y v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz2, hzn1⟩
      have hsub : insert z (D.outNbrs yStar) ⊆ Y v := Finset.insert_subset hzYv hOy_sub_Yv
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (hOy_disj_H z hzH), show (D.outNbrs yStar).card = d from hreg.1 yStar] at hc
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change d + 1 ≤ (Y v).card; exact hc⟩
    refine ⟨hYu_card, fun v hv => ?_⟩
    rcases hstep3_dich v hv with hpos_wit | hB1b
    · exact Or.inl ((hYv_ge_d v hv).2 hpos_wit)
    · refine Or.inr ⟨(hYv_ge_d v hv).1, fun w hw => ?_⟩
      have hwH : w ∈ H := (Finset.mem_erase.mp hw).2
      obtain ⟨hvw, _, w', hw'_er, hw'w⟩ := hB1b w hw
      have hw'_H : w' ∈ H := (Finset.mem_erase.mp hw'_er).2
      have hB1b_pos : ∀ z ∈ H.erase v, z ∈ Spos := fun z hz => by
        have hzH : z ∈ H := (Finset.mem_erase.mp hz).2
        have hzG : z ∈ G := (hB1b z hz).2.1
        have hz1 : (D.outNbrs z ∩ H).card = 1 := (Finset.mem_filter.mp hzG).2
        obtain ⟨z', hz'⟩ := Finset.card_eq_one.mp hz1
        have hz'mem : z' ∈ D.outNbrs z ∩ H := hz' ▸ Finset.mem_singleton_self z'
        have hzz' : D.adj z z' = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hz'mem).1).2
        have hz'H : z' ∈ H := (Finset.mem_inter.mp hz'mem).2
        obtain ⟨z'', hz''H, hz'z''⟩ := hO_out_pos z' hz'H
        have hz''_ne_z' : z'' ≠ z' := fun heq => by
          subst heq; rw [D.irrefl] at hz'z''; cases hz'z''
        have hzn2 : D.adj z z'' = false := by
          by_contra htrue
          have hm : z'' ∈ D.outNbrs z ∩ H :=
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false htrue⟩, hz''H⟩
          rw [hz', Finset.mem_singleton] at hm; exact hz''_ne_z' hm
        exact (hYv_ge_d z hzH).2 ⟨z'', hz''H, (D.cumBall_two_eq_true_iff z z'').mpr (Or.inr ⟨z', hzz', z'', hz'z'', rfl⟩), hzn2⟩
      have hw_pos : w ∈ Spos := hB1b_pos w hw
      have hw'_pos : w' ∈ Spos := hB1b_pos w' hw'_er
      refine ⟨hw_pos, ?_⟩
      have hv_not_neg : v ∉ Sneg := fun h => by have := (Finset.mem_filter.mp h).2; have := (hYv_ge_d v hv).1; omega
      have hw'_not_neg : w' ∉ Sneg := Finset.disjoint_right.mp hdisj hw'_pos
      have hv_ne_w' : v ≠ w' := (Finset.mem_erase.mp hw'_er).1.symm
      have hsub : D.inNbrs w ∩ Sneg ⊆ ((D.inNbrs w).erase v).erase w' := fun a ha => by
        obtain ⟨haI, haN⟩ := Finset.mem_inter.mp ha
        exact Finset.mem_erase.mpr ⟨fun h => hw'_not_neg (h ▸ haN),
          Finset.mem_erase.mpr ⟨fun h => hv_not_neg (h ▸ haN), haI⟩⟩
      have hvI : v ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩
      have hw'I : w' ∈ (D.inNbrs w).erase v := Finset.mem_erase.mpr ⟨hv_ne_w'.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw'w⟩⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw'I, Finset.card_erase_of_mem hvI, show (D.inNbrs w).card = d from hreg.2 w] at hc
      omega
  -- Step 4: Two-tier integer fractional charging `Sneg → Spos` (weights `d - 1` vs `d`)!
  let Sneg1 : Finset (Fin n) := Sneg.filter fun u => ∀ v ∈ D.outNbrs u, v ∈ Spos
  let Sneg2 : Finset (Fin n) := Sneg \ Sneg1
  let wt : Fin n → Fin n → ℕ := fun u v =>
    if D.adj u v = true ∧ u ∈ Sneg ∧ v ∈ Spos then
      if u ∈ Sneg1 then d - 1 else d
    else 0
  have hrow_sum : ∀ u ∈ Sneg, ∑ v ∈ Spos, wt u v = d * (d - 1) := fun u hu => by
    by_cases h1 : u ∈ Sneg1
    · have hall : ∀ v ∈ D.outNbrs u, v ∈ Spos := (Finset.mem_filter.mp h1).2
      have hfilt : (Spos.filter fun v => D.adj u v = true) = D.outNbrs u := by
        ext v; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hall v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩), h⟩⟩
      calc ∑ v ∈ Spos, wt u v
          = ∑ v ∈ Spos, if D.adj u v = true then d - 1 else 0 :=
              Finset.sum_congr rfl fun v hv => by dsimp only [wt]; simp [hu, hv, h1]
        _ = (Spos.filter fun v => D.adj u v = true).card * (d - 1) := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = d * (d - 1) := by rw [hfilt, show (D.outNbrs u).card = d from hreg.1 u]
    · have hnotall : ∃ v ∈ D.outNbrs u, v ∉ Spos := by
        by_contra hall; push Not at hall; exact h1 (Finset.mem_filter.mpr ⟨hu, hall⟩)
      obtain ⟨v0, hv0O, hv0_np⟩ := hnotall
      have hv0_p := ((hstruct u hu).2 v0 hv0O).resolve_left hv0_np
      have hfilt : (Spos.filter fun v => D.adj u v = true) = (D.outNbrs u).erase v0 := by
        ext v; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        constructor
        · rintro ⟨hvP, huv⟩; exact ⟨fun heq => hv0_np (heq ▸ hvP), huv⟩
        · rintro ⟨hne, huv⟩; exact ⟨(hv0_p.2 v (Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)).1, huv⟩
      calc ∑ v ∈ Spos, wt u v
          = ∑ v ∈ Spos, if D.adj u v = true then d else 0 :=
              Finset.sum_congr rfl fun v hv => by dsimp only [wt]; simp [hu, hv, h1]
        _ = (Spos.filter fun v => D.adj u v = true).card * d := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = (d - 1) * d := by rw [hfilt, Finset.card_erase_of_mem hv0O, show (D.outNbrs u).card = d from hreg.1 u]
        _ = d * (d - 1) := mul_comm _ _
  have hcol_sum : ∀ v ∈ Spos, ∑ u ∈ Sneg, wt u v ≤ d * (d - 1) := fun v hv => by
    by_cases h2 : ∃ u ∈ Sneg2, D.adj u v = true
    · obtain ⟨u0, hu02, hu0v⟩ := h2
      have hu0 : u0 ∈ Sneg := (Finset.mem_sdiff.mp hu02).1
      have hnot1 : u0 ∉ Sneg1 := (Finset.mem_sdiff.mp hu02).2
      have hnotall : ∃ x ∈ D.outNbrs u0, x ∉ Spos := by
        by_contra hall; push Not at hall; exact hnot1 (Finset.mem_filter.mpr ⟨hu0, hall⟩)
      obtain ⟨x0, hx0O, hx0_np⟩ := hnotall
      have hx0_p := ((hstruct u0 hu0).2 x0 hx0O).resolve_left hx0_np
      have hv_er : v ∈ (D.outNbrs u0).erase x0 :=
        Finset.mem_erase.mpr ⟨fun heq => hx0_np (heq ▸ hv), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu0v⟩⟩
      have hdeg_le : (D.inNbrs v ∩ Sneg).card ≤ d - 2 := (hx0_p.2 v hv_er).2
      calc ∑ u ∈ Sneg, wt u v
          ≤ ∑ u ∈ Sneg, if D.adj u v = true then d else 0 :=
              Finset.sum_le_sum fun u hu => by
                dsimp only [wt]; simp only [hu, hv, and_true]; split_ifs <;> omega
        _ = (Sneg.filter fun u => D.adj u v = true).card * d := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ = (D.inNbrs v ∩ Sneg).card * d := by
              congr 2; ext u; simp [OrientedDigraph.inNbrs, and_comm]
        _ ≤ (d - 2) * d := Nat.mul_le_mul_right d hdeg_le
        _ ≤ (d - 1) * d := Nat.mul_le_mul_right d (by omega)
        _ = d * (d - 1) := mul_comm _ _
    · push Not at h2
      calc ∑ u ∈ Sneg, wt u v
          ≤ ∑ u ∈ Sneg, if D.adj u v = true then d - 1 else 0 :=
              Finset.sum_le_sum fun u hu => by
                by_cases huv : D.adj u v = true
                · have hu1 : u ∈ Sneg1 := by
                    by_contra hn1
                    have := h2 u (Finset.mem_sdiff.mpr ⟨hu, hn1⟩)
                    exact this huv
                  simp [wt, huv, hu, hv, hu1]
                · simp [wt, huv]
        _ = (Sneg.filter fun u => D.adj u v = true).card * (d - 1) := by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        _ ≤ d * (d - 1) := Nat.mul_le_mul_right (d - 1) (by
              have hsub : Sneg.filter (fun u => D.adj u v = true) ⊆ D.inNbrs v := fun u hu =>
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
              exact (Finset.card_le_card hsub).trans_eq (hreg.2 v))
  have hSneg_le_Spos : Sneg.card ≤ Spos.card := by
    have hmul : Sneg.card * (d * (d - 1)) ≤ Spos.card * (d * (d - 1)) :=
      calc Sneg.card * (d * (d - 1))
          = ∑ u ∈ Sneg, ∑ v ∈ Spos, wt u v := by
              rw [Finset.sum_congr rfl hrow_sum, Finset.sum_const, smul_eq_mul]
        _ = ∑ v ∈ Spos, ∑ u ∈ Sneg, wt u v := Finset.sum_comm
        _ ≤ ∑ _v ∈ Spos, d * (d - 1) := Finset.sum_le_sum hcol_sum
        _ = Spos.card * (d * (d - 1)) := by rw [Finset.sum_const, smul_eq_mul]
    have hpos : 0 < d * (d - 1) := Nat.mul_pos (by omega) (by omega)
    exact Nat.le_of_mul_le_mul_right hmul hpos
  rw [two_mul_arcCount_le_twoBallCount_iff]
  have hsum_d2 : ∑ v : Fin n, d2 v =
      ∑ i : Fin n, ∑ j : Fin n, if D.cumBall 2 i j = true ∧ D.adj i j = false then 1 else 0 :=
    Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
  have hsum_A : arcCount D = d * n := by
    rw [arcCount_eq_sum_ite]
    calc _ = ∑ v : Fin n, (D.outNbrs v).card := Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
      _ = ∑ _v : Fin n, d := Finset.sum_congr rfl fun v _ => hreg.1 v
      _ = d * n := by simp [mul_comm]
  rw [← hsum_d2, hsum_A]
  have hpart : ∀ v : Fin n, (d2 v : ℤ) ≥ (d : ℤ) + (if v ∈ Spos then 1 else 0) - (if v ∈ Sneg then 1 else 0) := by
    intro v
    by_cases hp : v ∈ Spos
    · have hn : v ∉ Sneg := Finset.disjoint_right.mp hdisj hp
      have := (Finset.mem_filter.mp hp).2; simp [hp, hn]; omega
    · by_cases hn : v ∈ Sneg
      · have := (hstruct v hn).1; simp [hp, hn]; omega
      · have : ¬(d2 v ≤ d - 1) := by simpa [Sneg] using hn
        simp [hp, hn]; omega
  have hsumZ : (d * n : ℤ) ≤ ∑ v : Fin n, (d2 v : ℤ) := by
    have h1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hpart v
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    have hSp : (Finset.univ.filter fun v => v ∈ Spos).card = Spos.card := by simp
    have hSn : (Finset.univ.filter fun v => v ∈ Sneg).card = Sneg.card := by simp
    rw [hSp, hSn] at h1
    have hleZ : (Sneg.card : ℤ) ≤ (Spos.card : ℤ) := by exact_mod_cast hSneg_le_Spos
    linarith
  exact_mod_cast hsumZ

/-- **Corollary (`Thm S1-5` at `d = 5`):** Every `5`-regular `QFree(3)` oriented digraph satisfies `EQC(2)`. -/
theorem five_regular_qfree3_eqc2 {n : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 3) (hreg : D.DoublyRegular 5) :
    2 * arcCount D ≤ D.twoBallCount :=
  dRegular_qfree_pred2_eqc2 (by omega) D hfree hreg

/-- **HEADLINE (`Thm S1-5`): UNCONDITIONAL ALL-`n` `6`-REGULAR `CH(4)`!**
    Every `6`-regular `QFree(4)` oriented digraph on `n > 0` vertices satisfies `25 ≤ n`
    (i.e., `6 ≤ (n - 1) / 4`). -/
theorem six_regular_CH4_unconditional {n : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe 4) (hreg : D.DoublyRegular 6) :
    25 ≤ n := by
  have heqc := dRegular_qfree_pred2_eqc2 (by omega) D hfree hreg
  exact qfree4_eqc2_implies_regular_bound hn D hfree hreg heqc

/-! ### Part 3 — Universal Abelian Cayley `BHall` / `EQC(2)` / `CH(4)` & Regular Closures (`Slot 2 Thms 1–3`) -/

private lemma s20_card_qfree2_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (h0 : (0 : G) ∉ D) (hanti : ∀ d ∈ D, -d ∉ D) :
    2 * D.card + 1 ≤ Fintype.card G := by
  let Dneg := D.image Neg.neg
  have hDneg_card : Dneg.card = D.card := Finset.card_image_of_injective D neg_injective
  have hd1 : Disjoint D Dneg := Finset.disjoint_left.mpr fun x hx1 hx2 => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx2
    exact hanti d hd hx1
  have h0_not : (0 : G) ∉ D ∪ Dneg := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · exact h0 h1
    · obtain ⟨d, hd, hnd⟩ := Finset.mem_image.mp h2
      exact h0 ((neg_eq_zero.mp hnd) ▸ hd)
  have hle := Finset.card_le_univ (insert (0 : G) (D ∪ Dneg))
  rw [Finset.card_insert_of_notMem h0_not, Finset.card_union_of_disjoint hd1, hDneg_card] at hle
  omega

private theorem abelian_qfree2_sumset_hall_aux.{u} :
    ∀ (m : ℕ) {G : Type u} [AddCommGroup G] [Fintype G] [DecidableEq G],
      Fintype.card G ≤ m →
      ∀ (D : Finset G), (0 : G) ∉ D → (∀ d ∈ D, -d ∉ D) →
      ∀ (S : Finset G), S ⊆ D → S.card ≤ (addFinset D S \ D).card := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro G _ _ _ hm D h0 hanti S hSD
    by_cases hSe : S = ∅
    · subst hSe; simp
    have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
    have h2D : 2 * D.card + 1 ≤ Fintype.card G := s20_card_qfree2_le D h0 hanti
    have hS_pos : 1 ≤ S.card := hSne.card_pos
    have hS_le_D : S.card ≤ D.card := Finset.card_le_card hSD
    have hm3 : 3 ≤ Fintype.card G := by omega
    by_contra hlt; push Not at hlt
    let A : Finset G := insert 0 D
    have hA_card : A.card = D.card + 1 := by rw [Finset.card_insert_of_notMem h0]
    have hA_ne : A.Nonempty := ⟨0, Finset.mem_insert_self 0 D⟩
    have hAS_eq : addFinset A S = addFinset D S ∪ S := by
      ext x; simp only [A, mem_addFinset, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨a, rfl | ha, s, hs, rfl⟩
        · exact Or.inr (by simpa using hs)
        · exact Or.inl ⟨a, ha, s, hs, rfl⟩
      · rintro (⟨a, ha, s, hs, rfl⟩ | hx)
        · exact ⟨a, Or.inr ha, s, hs, rfl⟩
        · exact ⟨0, Or.inl rfl, x, hx, by abel⟩
    have hAS_sub : addFinset A S ⊆ D ∪ (addFinset D S \ D) := fun x hx => by
      rw [hAS_eq] at hx; rcases Finset.mem_union.mp hx with h1 | h2
      · by_cases hxD : x ∈ D
        · exact Finset.mem_union_left _ hxD
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h1, hxD⟩)
      · exact Finset.mem_union_left _ (hSD h2)
    have hAS_le : (addFinset A S).card ≤ D.card + S.card - 1 := by
      have h1 := Finset.card_le_card hAS_sub
      have h2 := Finset.card_union_le D (addFinset D S \ D)
      omega
    let H : AddSubgroup G := addStab (addFinset A S)
    let Hf : Finset G := Finset.univ.filter fun g : G => g ∈ H
    have hmem_addStab : ∀ (T : Finset G) (g : G), g ∈ addStab T ↔ ∀ x : G, x ∈ T → x + g ∈ T := fun T g => by
      constructor
      · intro hg x hx; exact (hg (x + g)).mpr (by simpa using hx)
      · intro h x; refine ⟨fun hx => ?_, fun hx => by simpa using h (x - g) hx⟩
        have hsub : T.image (· + g) ⊆ T := fun y hy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy; exact h a ha
        have heq : T.image (· + g) = T := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ (add_left_injective g)])
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (heq.symm ▸ hx)
        simpa using ha
    have hsub_cl : ∀ (T : Finset G), T ⊆ cosetClos T H := fun T x hx =>
      mem_addFinset.mpr ⟨x, hx, 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩, by abel⟩
    have hkn : (cosetClos A H).card + (cosetClos S H).card ≤ (addFinset A S).card + Hf.card :=
      kneser_two A S hA_ne hSne
    have hA_le_cl : A.card ≤ (cosetClos A H).card := Finset.card_le_card (hsub_cl A)
    have hS_le_cl : S.card ≤ (cosetClos S H).card := Finset.card_le_card (hsub_cl S)
    have hAH_gap : (cosetClos A H).card + 2 ≤ A.card + Hf.card := by omega
    have hH_ge2 : 2 ≤ Hf.card := by omega
    have hH_card_eq : Fintype.card H = Hf.card := by
      rw [← Fintype.card_coe]; refine Fintype.card_congr
        { toFun := fun x => ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
          invFun := fun y => ⟨y.val, (Finset.mem_filter.mp y.property).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hH_le_AS : Hf.card ≤ (addFinset A S).card := by
      obtain ⟨s0, hs0⟩ := hSne
      refine Finset.card_le_card_of_injOn (fun g => s0 + g) ?_ (fun _ _ _ _ h => add_left_cancel h)
      intro g hg
      have hs0AS : s0 ∈ addFinset A S := mem_addFinset.mpr ⟨0, Finset.mem_insert_self 0 D, s0, hs0, by abel⟩
      exact (hmem_addStab (addFinset A S) g).mp (Finset.mem_filter.mp hg).2 s0 hs0AS
    have hH_lt_G : Fintype.card H < Fintype.card G := by omega
    have hQ_lt_G : Fintype.card (G ⧸ H) < Fintype.card G := by
      have hmul : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
        simpa [mul_comm] using (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H)
      have hQpos : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos_iff.mpr ⟨0⟩
      rw [hmul]; exact lt_mul_of_one_lt_right hQpos (by omega)
    have hmem_AS_stab : ∀ x g : G, x ∈ addFinset A S → g ∈ H → x + g ∈ addFinset A S :=
      fun x g hx hg => (hmem_addStab (addFinset A S) g).mp hg x hx
    -- Inside `H`: define `D0`, note `2|D0| + 1 ≤ |H|` and `2|H \ A| ≥ |H| - 1`.
    let D0 : Finset H := Finset.univ.filter fun h : H => h.val ∈ D
    have hD0_0 : (0 : H) ∉ D0 := fun h => h0 (Finset.mem_filter.mp h).2
    have hD0_anti : ∀ d ∈ D0, -d ∉ D0 := fun d hd hnd =>
      hanti d.val (Finset.mem_filter.mp hd).2 (Finset.mem_filter.mp hnd).2
    have h2D0 : 2 * D0.card + 1 ≤ Hf.card := by
      rw [← hH_card_eq]; exact s20_card_qfree2_le D0 hD0_0 hD0_anti
    have hDH_card : (D.filter fun x => x ∈ H).card = D0.card := by
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).1⟩)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun h hh => ⟨h.val, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hh).2, h.property⟩, rfl⟩)
    have hHdiffA_card : 2 * (Hf \ A).card ≥ Hf.card - 1 := by
      have hinter : Hf ∩ A = insert 0 (D.filter fun x => x ∈ H) := by
        ext x; simp only [Hf, A, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hxH, rfl | hxD⟩; exact Or.inl rfl; exact Or.inr ⟨hxD, hxH⟩
        · rintro (rfl | ⟨hxD, hxH⟩); exact ⟨H.zero_mem, Or.inl rfl⟩; exact ⟨hxH, Or.inr hxD⟩
      have h0_not_DH : (0 : G) ∉ D.filter (fun x => x ∈ H) := fun h => h0 (Finset.mem_filter.mp h).1
      have hc := Finset.card_sdiff_add_card_inter Hf A
      rw [hinter, Finset.card_insert_of_notMem h0_not_DH, hDH_card] at hc; omega
    -- Quotient `π : G →+ G ⧸ H` and Claim: `Dbar := π(D \ H)` is `QFree(2)`!
    let π := QuotientAddGroup.mk' H
    let Dbar : Finset (G ⧸ H) := (D.filter fun x => x ∉ H).image π
    have hDbar_0 : (0 : G ⧸ H) ∉ Dbar := fun h => by
      obtain ⟨x, hx, hxz⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hx).2 ((QuotientAddGroup.eq_zero_iff x).mp hxz)
    have hDbar_anti : ∀ xb ∈ Dbar, -xb ∉ Dbar := by
      intro xb hxb hnxb
      obtain ⟨x1, hx1, hπ1⟩ := Finset.mem_image.mp hxb
      obtain ⟨x2, hx2, hπ2⟩ := Finset.mem_image.mp hnxb
      have hx1D : x1 ∈ D := (Finset.mem_filter.mp hx1).1
      have hx1H : x1 ∉ H := (Finset.mem_filter.mp hx1).2
      have hx2D : x2 ∈ D := (Finset.mem_filter.mp hx2).1
      have hx2H : x2 ∉ H := (Finset.mem_filter.mp hx2).2
      let C1 : Finset G := Hf.image (x1 + ·)
      let C2 : Finset G := Hf.image (x2 + ·)
      have hC1_card : C1.card = Hf.card := Finset.card_image_of_injective _ (add_right_injective x1)
      have hC2_card : C2.card = Hf.card := Finset.card_image_of_injective _ (add_right_injective x2)
      have hC1_sub : C1 ⊆ cosetClos A H := fun y hy => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        exact mem_addFinset.mpr ⟨x1, Finset.mem_insert_of_mem hx1D, h, hh, rfl⟩
      have hC2_sub : C2 ⊆ cosetClos A H := fun y hy => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        exact mem_addFinset.mpr ⟨x2, Finset.mem_insert_of_mem hx2D, h, hh, rfl⟩
      have hH_sub : Hf ⊆ cosetClos A H := fun h hh =>
        mem_addFinset.mpr ⟨0, Finset.mem_insert_self 0 D, h, hh, by abel⟩
      have hC1_disj_H : Disjoint C1 Hf := Finset.disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp h1
        have := H.sub_mem (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hh).2
        rw [add_sub_cancel_right] at this; exact hx1H this
      have hC2_disj_H : Disjoint C2 Hf := Finset.disjoint_left.mpr fun y h1 h2 => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp h1
        have := H.sub_mem (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hh).2
        rw [add_sub_cancel_right] at this; exact hx2H this
      have hneg_C1_C2 : ∀ y ∈ C1, -y ∈ C2 := fun y hy => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        have hsum_mem : -(x1 + x2) ∈ H := by
          have : π (x1 + x2) = 0 := by rw [map_add, hπ1, hπ2, add_neg_cancel]
          have : x1 + x2 ∈ H := (QuotientAddGroup.eq_zero_iff _).mp this
          exact H.neg_mem this
        refine Finset.mem_image.mpr ⟨-(x1 + x2) - h,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.sub_mem hsum_mem (Finset.mem_filter.mp hh).2⟩, by abel⟩
      have hdiff_eq : (cosetClos A H).card - A.card = (cosetClos A H \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card (hsub_cl A); omega
      have hcl_A_ge : Hf.card ≤ (cosetClos A H \ A).card := by
        by_cases hself : xb = -xb
        · -- `C1 = C2` closed under negation!
          have hC1_neg : ∀ y ∈ C1, -y ∈ C1 := fun y hy => by
            have h := hneg_C1_C2 y hy
            obtain ⟨g, hg, heq⟩ := Finset.mem_image.mp h
            have hdiff : x2 - x1 ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (show π x2 = π x1 by rw [hπ2, hπ1]; exact hself.symm)
            exact Finset.mem_image.mpr ⟨x2 - x1 + g,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.add_mem hdiff (Finset.mem_filter.mp hg).2⟩, by
                rw [← heq]; abel⟩
          have hneg_inj : (C1 ∩ D).card ≤ (C1 \ D).card :=
            Finset.card_le_card_of_injOn Neg.neg
              (fun y hy => Finset.mem_sdiff.mpr ⟨hC1_neg y (Finset.mem_inter.mp hy).1,
                hanti y (Finset.mem_inter.mp hy).2⟩)
              (fun _ _ _ _ h => neg_injective h)
          have hC1D_eq : C1 ∩ A = C1 ∩ D := by
            ext y; simp only [A, Finset.mem_inter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left fun hy0 =>
              Finset.disjoint_left.mp hC1_disj_H (hy0 ▸ h1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩)⟩,
              fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
          have hC1s_eq : C1 \ A = C1 \ D := by
            ext y; simp only [A, Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Or.inr hd)⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun h => h.elim (fun hy0 =>
                Finset.disjoint_left.mp hC1_disj_H (hy0 ▸ h1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩)) h2⟩⟩
          have hpart1 := Finset.card_sdiff_add_card_inter C1 D
          have h2C1 : Hf.card ≤ 2 * (C1 \ A).card := by rw [hC1s_eq]; omega
          have hsub : (C1 \ A) ∪ (Hf \ A) ⊆ cosetClos A H \ A := Finset.union_subset
            (Finset.sdiff_subset_sdiff hC1_sub Subset.rfl) (Finset.sdiff_subset_sdiff hH_sub Subset.rfl)
          have hdj : Disjoint (C1 \ A) (Hf \ A) := hC1_disj_H.mono Finset.sdiff_subset Finset.sdiff_subset
          have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj] at hc; omega
        · -- `C1` and `C2` are disjoint!
          have hC1_disj_C2 : Disjoint C1 C2 := Finset.disjoint_left.mpr fun y h1 h2 => by
            obtain ⟨g1, hg1, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨g2, hg2, heq⟩ := Finset.mem_image.mp h2
            have : π (x1 + g1) = π (x2 + g2) := congrArg π heq.symm
            have h1z : π g1 = 0 := (QuotientAddGroup.eq_zero_iff g1).mpr (Finset.mem_filter.mp hg1).2
            have h2z : π g2 = 0 := (QuotientAddGroup.eq_zero_iff g2).mpr (Finset.mem_filter.mp hg2).2
            rw [map_add, map_add, h1z, h2z, add_zero, add_zero, hπ1, hπ2] at this
            exact hself this
          have hneg_inj : (C1 ∩ D).card ≤ (C2 \ D).card :=
            Finset.card_le_card_of_injOn Neg.neg
              (fun y hy => Finset.mem_sdiff.mpr ⟨hneg_C1_C2 y (Finset.mem_inter.mp hy).1,
                hanti y (Finset.mem_inter.mp hy).2⟩)
              (fun _ _ _ _ h => neg_injective h)
          have hC1s : C1 \ A = C1 \ D := by
            ext y; simp only [A, Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Or.inr hd)⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun h => h.elim (fun hy0 =>
                Finset.disjoint_left.mp hC1_disj_H (hy0 ▸ h1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩)) h2⟩⟩
          have hC2s : C2 \ A = C2 \ D := by
            ext y; simp only [A, Finset.mem_sdiff, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun hd => h2 (Or.inr hd)⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun h => h.elim (fun hy0 =>
                Finset.disjoint_left.mp hC2_disj_H (hy0 ▸ h1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩)) h2⟩⟩
          have hpart1 := Finset.card_sdiff_add_card_inter C1 D
          have hsub : (C1 \ A) ∪ (C2 \ A) ⊆ cosetClos A H \ A := Finset.union_subset
            (Finset.sdiff_subset_sdiff hC1_sub Subset.rfl) (Finset.sdiff_subset_sdiff hC2_sub Subset.rfl)
          have hdj : Disjoint (C1 \ A) (C2 \ A) := hC1_disj_C2.mono Finset.sdiff_subset Finset.sdiff_subset
          have hc := Finset.card_le_card hsub; rw [Finset.card_union_of_disjoint hdj, hC1s, hC2s] at hc; omega
      omega
    -- Split `S = S0 ∪ S1` inside/outside `H`.
    let S0 : Finset G := S.filter fun x => x ∈ H
    let S1 : Finset G := S.filter fun x => x ∉ H
    have hS_split : S0.card + S1.card = S.card := Finset.card_filter_add_card_filter_not _
    let Sbar : Finset (G ⧸ H) := S1.image π
    have hSbar_sub : Sbar ⊆ Dbar := Finset.image_subset_image (Finset.filter_subset_filter _ hSD)
    by_cases hS1e : S1 = ∅
    · -- Case 1: `S ⊆ D ∩ H`, induct on `H`!
      have hS_inH : ∀ x ∈ S, x ∈ H := fun x hx => by
        by_contra hnot
        have : x ∈ S1 := Finset.mem_filter.mpr ⟨hx, hnot⟩
        rw [hS1e] at this; exact Finset.notMem_empty x this
      let S0H : Finset H := Finset.univ.filter fun h : H => h.val ∈ S
      have hS0H_sub : S0H ⊆ D0 := fun h hh =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSD (Finset.mem_filter.mp hh).2⟩
      have hS0H_card : S0H.card = S.card := by
        refine Finset.card_bij (fun h _ => h.val) (fun _ hh => (Finset.mem_filter.mp hh).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun x hx => ⟨⟨x, hS_inH x hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      have hih := ih (Fintype.card H) (by omega) le_rfl D0 hD0_0 hD0_anti S0H hS0H_sub
      have hmap_sub : (addFinset D0 S0H \ D0).image Subtype.val ⊆ addFinset D S \ D := fun y hy => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hy
        obtain ⟨hsum, hnot⟩ := Finset.mem_sdiff.mp hh
        obtain ⟨d, hd, s, hs, hds⟩ := mem_addFinset.mp hsum
        refine Finset.mem_sdiff.mpr ⟨mem_addFinset.mpr ⟨d.val, (Finset.mem_filter.mp hd).2,
          s.val, (Finset.mem_filter.mp hs).2, congrArg Subtype.val hds⟩, fun hvD =>
          hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvD⟩)⟩
      have hc := Finset.card_le_card hmap_sub
      rw [Finset.card_image_of_injective _ Subtype.val_injective] at hc
      omega
    · -- Case 2: `Sbar ≠ ∅`, induct on `G ⧸ H`!
      have hSbar_ne : Sbar.Nonempty := (Finset.nonempty_iff_ne_empty.mpr hS1e).image π
      have hih := ih (Fintype.card (G ⧸ H)) (by omega) le_rfl Dbar hDbar_0 hDbar_anti Sbar hSbar_sub
      let Wbar : Finset (G ⧸ H) := addFinset Dbar Sbar \ Dbar
      have h0_not_W : (0 : G ⧸ H) ∉ Wbar := fun h => by
        obtain ⟨db, hdb, sb, hsb, heq⟩ := mem_addFinset.mp (Finset.mem_sdiff.mp h).1
        have : -db = sb := by
          have := congrArg (· - db) heq; rw [show db + sb - db = sb by abel, zero_sub] at this; exact this.symm
        exact hDbar_anti db hdb (this ▸ hSbar_sub hsb)
      let outH : Finset G := (addFinset D S \ D).filter fun x => x ∉ H
      have houtH_ge : Wbar.card * Hf.card ≤ outH.card := by
        let big := Wbar.biUnion fun q => Finset.univ.filter fun x : G => π x = q
        have hbig_card : big.card = Wbar.card * Hf.card := by
          rw [Finset.card_biUnion]
          · have hfib : ∀ q : G ⧸ H, (Finset.univ.filter fun x : G => π x = q).card = Hf.card := fun q => by
              refine QuotientAddGroup.induction_on q fun g => ?_
              refine Finset.card_bij (fun x _ => x - g)
                (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  QuotientAddGroup.eq_iff_sub_mem.mp (Finset.mem_filter.mp hx).2⟩)
                (fun _ _ _ _ h => sub_left_injective h)
                (fun h hh => ⟨h + g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  have hz : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr (Finset.mem_filter.mp hh).2
                  rw [map_add, hz, zero_add]; rfl⟩, by abel⟩)
            rw [Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul]
          · intro q1 _ q2 _ hne; exact Finset.disjoint_left.mpr fun x h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hbig_sub : big ⊆ outH := fun z hz => by
          obtain ⟨q, hqW, hzfib⟩ := Finset.mem_biUnion.mp hz
          have hπz : π z = q := (Finset.mem_filter.mp hzfib).2
          obtain ⟨hqDS, hqnD⟩ := Finset.mem_sdiff.mp hqW
          obtain ⟨db, hdb, sb, hsb, hqeq⟩ := mem_addFinset.mp hqDS
          obtain ⟨d, hd, hπd⟩ := Finset.mem_image.mp hdb
          obtain ⟨s, hs, hπs⟩ := Finset.mem_image.mp hsb
          have hz_notH : z ∉ H := fun hzH => h0_not_W (by
            have hzz : π z = 0 := (QuotientAddGroup.eq_zero_iff z).mpr hzH
            rw [hπz] at hzz; exact hzz ▸ hqW)
          have hz_notD : z ∉ D := fun hzD => hqnD (by
            rw [← hπz]; exact Finset.mem_image_of_mem π (Finset.mem_filter.mpr ⟨hzD, hz_notH⟩))
          have hdiff : z - (d + s) ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (show π z = π (d + s) by
            rw [hπz, ← hqeq, map_add, hπd, hπs])
          have hdsAS : d + s ∈ addFinset A S := mem_addFinset.mpr
            ⟨d, Finset.mem_insert_of_mem (Finset.mem_filter.mp hd).1, s, (Finset.mem_filter.mp hs).1, rfl⟩
          have hzAS : z ∈ addFinset A S := by
            have := hmem_AS_stab (d + s) (z - (d + s)) hdsAS hdiff
            rwa [add_sub_cancel] at this
          rw [hAS_eq] at hzAS
          have hzDS : z ∈ addFinset D S := (Finset.mem_union.mp hzAS).resolve_right fun hzS => hz_notD (hSD hzS)
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hzDS, hz_notD⟩, hz_notH⟩
        rw [← hbig_card]; exact Finset.card_le_card hbig_sub
      have hS1_le_mul : S1.card ≤ Sbar.card * Hf.card := by
        have hsub : S1 ⊆ Sbar.biUnion fun q => Finset.univ.filter fun x : G => π x = q := fun s hs =>
          Finset.mem_biUnion.mpr ⟨π s, Finset.mem_image_of_mem π hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        calc S1.card ≤ (Sbar.biUnion fun q => Finset.univ.filter fun x : G => π x = q).card := Finset.card_le_card hsub
          _ ≤ ∑ q ∈ Sbar, (Finset.univ.filter fun x : G => π x = q).card := Finset.card_biUnion_le
          _ = Sbar.card * Hf.card := by
                have hfib : ∀ q : G ⧸ H, (Finset.univ.filter fun x : G => π x = q).card = Hf.card := fun q => by
                  refine QuotientAddGroup.induction_on q fun g => ?_
                  refine Finset.card_bij (fun x _ => x - g)
                    (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      QuotientAddGroup.eq_iff_sub_mem.mp (Finset.mem_filter.mp hx).2⟩)
                    (fun _ _ _ _ h => sub_left_injective h)
                    (fun h hh => ⟨h + g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                      have hz : π h = 0 := (QuotientAddGroup.eq_zero_iff h).mpr (Finset.mem_filter.mp hh).2
                      rw [map_add, hz, zero_add]; rfl⟩, by abel⟩)
                rw [Finset.sum_congr rfl fun q _ => hfib q, Finset.sum_const, smul_eq_mul]
      have hS1_le_out : S1.card ≤ outH.card := hS1_le_mul.trans ((Nat.mul_le_mul_right Hf.card hih).trans houtH_ge)
      by_cases hS0e : S0 = ∅
      · have : S0.card = 0 := by rw [hS0e, Finset.card_empty]
        have : outH.card ≤ (addFinset D S \ D).card := Finset.card_le_card (Finset.filter_subset _ _)
        omega
      · obtain ⟨s0, hs0⟩ := Finset.nonempty_iff_ne_empty.mpr hS0e
        have hs0S : s0 ∈ S := (Finset.mem_filter.mp hs0).1
        have hs0H : s0 ∈ H := (Finset.mem_filter.mp hs0).2
        have hs0AS : s0 ∈ addFinset A S := mem_addFinset.mpr ⟨0, Finset.mem_insert_self 0 D, s0, hs0S, by abel⟩
        let inH : Finset G := (addFinset D S \ D).filter fun x => x ∈ H
        have hHdiff_sub : Hf \ D ⊆ inH := fun h hh => by
          obtain ⟨hhH, hhnD⟩ := Finset.mem_sdiff.mp hh
          have hhAS : h ∈ addFinset A S := by
            have := hmem_AS_stab s0 (h - s0) hs0AS (H.sub_mem (Finset.mem_filter.mp hhH).2 hs0H)
            rwa [add_sub_cancel] at this
          rw [hAS_eq] at hhAS
          exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_union.mp hhAS).resolve_right fun hhS => hhnD (hSD hhS), hhnD⟩,
            (Finset.mem_filter.mp hhH).2⟩
        have hS0_le_D0 : S0.card ≤ D0.card := by
          rw [← hDH_card]; exact Finset.card_le_card (Finset.filter_subset_filter _ hSD)
        have hinH_ge : S0.card + 1 ≤ inH.card := by
          have hc := Finset.card_le_card hHdiff_sub
          have hpart := Finset.card_sdiff_add_card_inter Hf D
          have hinter : Hf ∩ D = D.filter fun x => x ∈ H := by ext x; simp [Hf, and_comm]
          rw [hinter, hDH_card] at hpart; omega
        have htot_eq : inH.card + outH.card = (addFinset D S \ D).card :=
          Finset.card_filter_add_card_filter_not _
        omega

/-- **`Theorem C3-AB` (Universal Finite Abelian `QFree(2)` Sumset Hall Inequality):**
    For any finite `AddCommGroup G` and any `QFree(2)` subset `D : Finset G` (`0 ∉ D`,
    `Disjoint D (-D)`), every `S ⊆ D` satisfies `|S| ≤ |(D + S) \ D|`. -/
theorem abelian_qfree2_sumset_hall {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (D : Finset G) (h0 : (0 : G) ∉ D) (hanti : ∀ d ∈ D, -d ∉ D)
    (S : Finset G) (hS : S ⊆ D) :
    S.card ≤ (addFinset D S \ D).card :=
  abelian_qfree2_sumset_hall_aux (Fintype.card G) le_rfl D h0 hanti S hS

/-- Canonical finite Abelian `QFree(2)` Cayley oriented digraph `Cay(G, S)`
    (matching `AutoReversalL02.lean`). -/
noncomputable def abelianQFree2Cayley {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S) :
    OrientedDigraph (Fintype.card G) :=
  let e := Fintype.equivFin G
  { adj := fun i j => decide (e.symm j - e.symm i ∈ S)
    irrefl := fun i => by simp [h0]
    antisymm := fun i j hij => by
      simp only [decide_eq_true_eq] at hij
      simp only [decide_eq_false_iff_not]
      rw [show e.symm i - e.symm j = -(e.symm j - e.symm i) by abel]
      exact hanti _ hij }

/-- **`Theorem C3-AB` (`BHall`):** Every finite Abelian `QFree(2)` Cayley digraph satisfies `BHallHolds`! -/
theorem abelian_qfree2_cayley_bHall {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S) :
    BHallHolds (abelianQFree2Cayley S h0 hanti) := by
  let e := Fintype.equivFin G
  let D := abelianQFree2Cayley S h0 hanti
  refine hallSucc_implies_bHall D fun i T hT => ?_
  let TS : Finset G := T.image fun j => e.symm j - e.symm i
  have hTS_sub : TS ⊆ S := fun g hg => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hg
    simpa [D, abelianQFree2Cayley] using (Finset.mem_filter.mp (hT hj)).2
  have hTS_card : TS.card = T.card :=
    Finset.card_image_of_injective T fun j1 j2 h => e.symm.injective (sub_left_injective h)
  have hkn := abelian_qfree2_sumset_hall S h0 hanti TS hTS_sub
  have himg_sub : (addFinset S TS \ S).image (fun g => e (e.symm i + g)) ⊆
      T.biUnion D.outNbrs \ D.outNbrs i := fun w hw => by
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨hgsum, hgnS⟩ := Finset.mem_sdiff.mp hg
    obtain ⟨s1, hs1, s2, hs2, hss⟩ := mem_addFinset.mp hgsum
    obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hs2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hjT,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, fun hwO => ?_⟩
    · change decide (e.symm (e (e.symm i + g)) - e.symm j ∈ S) = true
      rw [Equiv.symm_apply_apply, decide_eq_true_eq, ← hss]
      rwa [show e.symm i + (s1 + (e.symm j - e.symm i)) - e.symm j = s1 by abel]
    · have hmem : e.symm (e (e.symm i + g)) - e.symm i ∈ S :=
        of_decide_eq_true (Finset.mem_filter.mp hwO).2
      rw [Equiv.symm_apply_apply, add_sub_cancel_left] at hmem
      exact hgnS hmem
  have hc := Finset.card_le_card himg_sub
  rw [Finset.card_image_of_injective _ (fun g1 g2 h => add_left_cancel (e.injective h))] at hc
  omega

/-- **`Theorem C3-AB` (`EQC(2)`):** Every finite Abelian `QFree(2)` Cayley digraph satisfies `2|A| ≤ |H_2|`. -/
theorem abelian_qfree2_cayley_eqc2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S) :
    let D := abelianQFree2Cayley S h0 hanti
    2 * arcCount D ≤ D.twoBallCount :=
  bHall_implies_unweighted_eulerian_eqc2 _ (abelian_qfree2_cayley_bHall S h0 hanti)

/-- **`Theorem C3-AB` (`CH(4)` Corollary):**
    Every finite Abelian `QFree(4)` Cayley digraph `D = Cay(G, S)` satisfies:
    1. the exact regular `CH(4)` bound `4 * |S| + 1 ≤ |G|`;
    2. full vertex-weighted `WeightedCHAt 4 D` (`∀ p ∈ Δ_G, p > 0 → ∃ i, p_i + 4 p(O_i) ≤ 1`);
    3. the uniform-Eulerian `EQC(2)` / quadratic `CH(4)` bound `(∑ x_i²) + 4 xᵀ A x ≤ 1` at `x = 1/|G|`.
    *(Note: non-uniform subgraph-supported Eulerian `x` on `Cay(G, S)` embeds arbitrary
    Eulerian `QFree(4)` digraphs and therefore coincides with full open Weighted-Eulerian `CH(4)`.)* -/
theorem abelian_qfree4_cayley_CH4 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hanti : ∀ s ∈ S, -s ∉ S)
    (hfree : ¬(abelianQFree2Cayley S h0 hanti).hasDirectedCycleLe 4) :
    let D := abelianQFree2Cayley S h0 hanti
    4 * S.card + 1 ≤ Fintype.card G ∧
    WeightedCHAt 4 D ∧
    (∑ _i : Fin (Fintype.card G), ((1 : ℝ) / (Fintype.card G : ℝ)) ^ 2) +
      4 * (∑ i : Fin (Fintype.card G), ∑ j : Fin (Fintype.card G),
        ((1 : ℝ) / (Fintype.card G : ℝ)) * D.adjMat i j * ((1 : ℝ) / (Fintype.card G : ℝ))) ≤ 1 := by
  let e := Fintype.equivFin G
  let D := abelianQFree2Cayley S h0 hanti
  have hn : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨0⟩
  have hout : ∀ i : Fin (Fintype.card G), (D.outNbrs i).card = S.card := fun i => by
    refine Finset.card_bij (fun j _ => e.symm j - e.symm i)
      (fun j hj => by simpa [D, abelianQFree2Cayley] using (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => e.symm.injective (sub_left_injective h))
      (fun s hs => ⟨e (e.symm i + s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change decide (e.symm (e (e.symm i + s)) - e.symm i ∈ S) = true
        rw [Equiv.symm_apply_apply, add_sub_cancel_left]; exact decide_eq_true hs⟩, by simp⟩)
  have hin : ∀ j : Fin (Fintype.card G), (D.inNbrs j).card = S.card := fun j => by
    refine Finset.card_bij (fun i _ => e.symm j - e.symm i)
      (fun i hi => by simpa [D, abelianQFree2Cayley] using (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => e.symm.injective (sub_right_injective h))
      (fun s hs => ⟨e (e.symm j - s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change decide (e.symm j - e.symm (e (e.symm j - s)) ∈ S) = true
        rw [Equiv.symm_apply_apply, sub_sub_cancel]; exact decide_eq_true hs⟩, by simp⟩)
  have hreg : D.DoublyRegular S.card := ⟨hout, hin⟩
  have heqc := abelian_qfree2_cayley_eqc2 S h0 hanti
  have hord : 4 * S.card + 1 ≤ Fintype.card G := qfree4_eqc2_implies_regular_bound hn D hfree hreg heqc
  have hwch : WeightedCHAt 4 D := abelianCayley_weighted_CH_of_order_ge S h0 hanti (by omega)
  have hunif :
      (∑ _i : Fin (Fintype.card G), ((1 : ℝ) / (Fintype.card G : ℝ)) ^ 2) +
        4 * (∑ i : Fin (Fintype.card G), ∑ j : Fin (Fintype.card G),
          ((1 : ℝ) / (Fintype.card G : ℝ)) * D.adjMat i j * ((1 : ℝ) / (Fintype.card G : ℝ))) ≤ 1 := by
    have hnR : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hn
    have hA : ∑ i : Fin (Fintype.card G), ∑ j : Fin (Fintype.card G),
        ((1 : ℝ) / (Fintype.card G : ℝ)) * D.adjMat i j * ((1 : ℝ) / (Fintype.card G : ℝ)) =
        (arcCount D : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
      rw [arcCount_eq_sum_ite]
      simp only [OrientedDigraph.adjMat, Matrix.of_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    have hsq : ∑ _i : Fin (Fintype.card G), ((1 : ℝ) / (Fintype.card G : ℝ)) ^ 2 = (1 : ℝ) / (Fintype.card G : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hnR.ne']
    have hAc : arcCount D = S.card * Fintype.card G := by
      rw [arcCount_eq_sum_ite]
      calc _ = ∑ v, (D.outNbrs v).card := Finset.sum_congr rfl fun v _ => (Finset.card_filter _ _).symm
        _ = ∑ _v, S.card := Finset.sum_congr rfl fun v _ => hout v
        _ = S.card * Fintype.card G := by simp [mul_comm]
    rw [hsq, hA, hAc]; push_cast
    have hordR : 4 * (S.card : ℝ) + 1 ≤ (Fintype.card G : ℝ) := by exact_mod_cast hord
    field_simp [hnR.ne']; linarith
  exact ⟨hord, hwch, hunif⟩

/-- **`Theorem 3(a)` (`d`-In-Regular Acyclic-Neighborhood ⇒ `HallPred` & `BHall`):** -/
theorem dInRegular_acyclicNbr_hallPred_and_bHall {n d : ℕ} (D : OrientedDigraph n)
    (hin : ∀ v : Fin n, (D.inNbrs v).card = d)
    (hacyc : ∀ j : Fin n, ∀ S : Finset (Fin n), S ⊆ D.inNbrs j → S.Nonempty →
      ∃ u ∈ S, ∀ w ∈ S, D.adj w u = false) :
    HallPredHolds D ∧ BHallHolds D := by
  have hHP : HallPredHolds D := fun j S hS => by
    by_cases hSne : S.Nonempty
    · obtain ⟨u, huS, hsrc⟩ := hacyc j S hS hSne
      have hdisj : Disjoint S (D.inNbrs u ∩ D.inNbrs j) := Finset.disjoint_left.mpr fun w hwS hwi => by
        have := hsrc w hwS; rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hwi).1).2] at this; cases this
      have hun_sub : S ∪ (D.inNbrs u ∩ D.inNbrs j) ⊆ D.inNbrs j :=
        Finset.union_subset hS Finset.inter_subset_right
      have h1 := Finset.card_le_card hun_sub
      rw [Finset.card_union_of_disjoint hdisj, hin j] at h1
      have h2 := Finset.card_sdiff_add_card_inter (D.inNbrs u) (D.inNbrs j)
      rw [hin u] at h2
      have hsub : D.inNbrs u \ D.inNbrs j ⊆ S.biUnion D.inNbrs \ D.inNbrs j :=
        Finset.sdiff_subset_sdiff (fun w hw => Finset.mem_biUnion.mpr ⟨u, huS, hw⟩) Subset.rfl
      have h3 := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp
  exact ⟨hHP, hallPred_implies_bHall D hHP⟩

/-- **`Theorem 3(a)` dual (`d`-Out-Regular Acyclic-Neighborhood ⇒ `HallSucc` & `BHall`):** -/
theorem dOutRegular_acyclicNbr_hallSucc_and_bHall {n d : ℕ} (D : OrientedDigraph n)
    (hout : ∀ v : Fin n, (D.outNbrs v).card = d)
    (hacyc : ∀ i : Fin n, ∀ T : Finset (Fin n), T ⊆ D.outNbrs i → T.Nonempty →
      ∃ v ∈ T, ∀ w ∈ T, D.adj v w = false) :
    HallSuccHolds D ∧ BHallHolds D := by
  have ⟨hHP, hBH⟩ := dInRegular_acyclicNbr_hallPred_and_bHall D.rev
    (fun v => by simpa [OrientedDigraph.rev_inNbrs] using hout v)
    (fun i T hT hTne => hacyc i T (by simpa [OrientedDigraph.rev_inNbrs] using hT) hTne)
  exact ⟨fun i T hT => by
      have hT' : T ⊆ D.rev.inNbrs i := by simpa [OrientedDigraph.rev_inNbrs] using hT
      have h := hHP i T hT'
      have hbi : T.biUnion D.rev.inNbrs = T.biUnion D.outNbrs :=
        Finset.biUnion_congr rfl fun u _ => D.rev_inNbrs u
      rwa [hbi, D.rev_inNbrs] at h,
    (s20_rev_bHall_iff D).mp hBH⟩

/-- **`Theorem 3(a)` / `Thm S1-4(a)`:** Every `d`-regular `QFree(d)` digraph satisfies `BHallHolds`! -/
theorem dRegular_qfree_d_bHall {n d : ℕ} (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe d) (hreg : D.DoublyRegular d) :
    BHallHolds D :=
  (dInRegular_acyclicNbr_hallPred_and_bHall D hreg.2 fun j S hS hSne =>
    s20_has_source_of_qfree D hfree S hSne ((Finset.card_le_card hS).trans_eq (hreg.2 j))).2

/-- Predicate for a finite tournament (oriented complete digraph). -/
def IsTournament {n : ℕ} (D : OrientedDigraph n) : Prop :=
  ∀ u v : Fin n, u ≠ v → D.adj u v = true ∨ D.adj v u = true

private lemma s20_regTournament_card {n d : ℕ} (hn : 0 < n) (D : OrientedDigraph n)
    (hT : IsTournament D) (hreg : D.DoublyRegular d) : n = 2 * d + 1 := by
  let v0 : Fin n := ⟨0, hn⟩
  have hpart : insert v0 (D.outNbrs v0 ∪ D.inNbrs v0) = Finset.univ := by
    ext w; simp only [Finset.mem_insert, Finset.mem_union, OrientedDigraph.outNbrs,
      OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h : w = v0; exact Or.inl h; exact Or.inr (hT v0 w (Ne.symm h))
  have hd : Disjoint (D.outNbrs v0) (D.inNbrs v0) := Finset.disjoint_left.mpr fun w h1 h2 => by
    have := D.antisymm v0 w (Finset.mem_filter.mp h1).2
    rw [(Finset.mem_filter.mp h2).2] at this; cases this
  have hnot : v0 ∉ D.outNbrs v0 ∪ D.inNbrs v0 := fun hm => by
    rcases Finset.mem_union.mp hm with h1 | h2
    · have := (Finset.mem_filter.mp h1).2; rw [D.irrefl] at this; cases this
    · have := (Finset.mem_filter.mp h2).2; rw [D.irrefl] at this; cases this
  have hc := congrArg Finset.card hpart
  rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hd,
    show (D.outNbrs v0).card = d from hreg.1 v0, show (D.inNbrs v0).card = d from hreg.2 v0,
    Finset.card_univ, Fintype.card_fin] at hc; omega

/-- **`Theorem 3(b)`:** Every regular tournament on `n ≤ 9` vertices (`d ≤ 4`) satisfies `HallPredHolds`! -/
theorem regTournament_le9_hallPred {n d : ℕ} (hn : n ≤ 9) (D : OrientedDigraph n)
    (hT : IsTournament D) (hreg : D.DoublyRegular d) :
    HallPredHolds D := by
  intro j S hS
  by_cases hSne : S.Nonempty
  · have hnp : 0 < n := Fin.pos j
    have hn_eq : n = 2 * d + 1 := s20_regTournament_card hnp D hT hreg
    have hd_le4 : d ≤ 4 := by omega
    by_contra hlt; push Not at hlt
    have hsub_O : S.biUnion D.inNbrs \ D.inNbrs j ⊆ D.outNbrs j := fun w hw => by
      obtain ⟨hwI, hwnI⟩ := Finset.mem_sdiff.mp hw
      obtain ⟨u, huS, hwu⟩ := Finset.mem_biUnion.mp hwI
      have huj : D.adj u j = true := (Finset.mem_filter.mp (hS huS)).2
      have hwu' : D.adj w u = true := (Finset.mem_filter.mp hwu).2
      have hne : w ≠ j := fun heq => by subst heq; rw [D.antisymm u w huj] at hwu'; cases hwu'
      rcases hT j w (Ne.symm hne) with h1 | h2
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, h1⟩
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩ : w ∈ D.inNbrs j) hwnI
    let K : Finset (Fin n) := D.outNbrs j \ (S.biUnion D.inNbrs \ D.inNbrs j)
    have hK_card : K.card = d - (S.biUnion D.inNbrs \ D.inNbrs j).card := by
      have := Finset.card_sdiff_add_card_eq_card hsub_O
      change K.card + (S.biUnion D.inNbrs \ D.inNbrs j).card = (D.outNbrs j).card at this
      rw [show (D.outNbrs j).card = d from hreg.1 j] at this; omega
    have hS_le_d : S.card ≤ d := (Finset.card_le_card hS).trans_eq (hreg.2 j)
    have hK_ge1 : 1 ≤ K.card := by omega
    have hSK : ∀ u ∈ S, ∀ w ∈ K, D.adj u w = true := fun u hu w hw => by
      have hwO : w ∈ D.outNbrs j := (Finset.mem_sdiff.mp hw).1
      have hwnI : w ∉ S.biUnion D.inNbrs \ D.inNbrs j := (Finset.mem_sdiff.mp hw).2
      have hne : u ≠ w := fun heq => by
        subst heq; have := D.antisymm u j (Finset.mem_filter.mp (hS hu)).2
        rw [(Finset.mem_filter.mp hwO).2] at this; cases this
      rcases hT u w hne with h1 | h2
      · exact h1
      · exfalso; apply hwnI
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩, ?_⟩
        intro hwI
        have := D.antisymm j w (Finset.mem_filter.mp hwO).2
        rw [(Finset.mem_filter.mp hwI).2] at this; cases this
    have htourn_deg : ∀ (A : Finset (Fin n)),
        2 * (∑ w ∈ A, (D.inNbrs w ∩ A).card) = A.card * (A.card - 1) := fun A => by
      have h1 : ∑ w ∈ A, ((D.inNbrs w ∩ A).card + (D.outNbrs w ∩ A).card) = A.card * (A.card - 1) := by
        calc ∑ w ∈ A, ((D.inNbrs w ∩ A).card + (D.outNbrs w ∩ A).card)
            = ∑ w ∈ A, (A.erase w).card := Finset.sum_congr rfl fun w hw => by
                have hdj : Disjoint (D.inNbrs w ∩ A) (D.outNbrs w ∩ A) :=
                  Finset.disjoint_left.mpr fun z hz1 hz2 => by
                    have := D.antisymm z w (Finset.mem_filter.mp (Finset.mem_inter.mp hz1).1).2
                    rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hz2).1).2] at this; cases this
                rw [← Finset.card_union_of_disjoint hdj]
                congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.inNbrs,
                  OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                constructor
                · rintro (⟨hzw, hzA⟩ | ⟨hwz, hzA⟩)
                  · exact ⟨(fun h => by subst h; rw [D.irrefl] at hzw; cases hzw), hzA⟩
                  · exact ⟨(fun h => by subst h; rw [D.irrefl] at hwz; cases hwz), hzA⟩
                · rintro ⟨hne, hzA⟩
                  rcases hT z w hne with h | h
                  · exact Or.inl ⟨h, hzA⟩
                  · exact Or.inr ⟨h, hzA⟩
          _ = A.card * (A.card - 1) := by
                rw [Finset.sum_congr rfl fun w hw => Finset.card_erase_of_mem hw, Finset.sum_const, smul_eq_mul]
      have hswap : ∑ w ∈ A, (D.outNbrs w ∩ A).card = ∑ w ∈ A, (D.inNbrs w ∩ A).card := by
        calc ∑ w ∈ A, (D.outNbrs w ∩ A).card
            = ∑ w ∈ A, ∑ z ∈ A, if D.adj w z = true then 1 else 0 := Finset.sum_congr rfl fun w _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext z
                simp [OrientedDigraph.outNbrs, and_comm]
          _ = ∑ z ∈ A, ∑ w ∈ A, if D.adj w z = true then 1 else 0 := Finset.sum_comm
          _ = ∑ z ∈ A, (D.inNbrs z ∩ A).card := Finset.sum_congr rfl fun z _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext w
                simp [OrientedDigraph.inNbrs, and_comm]
      rw [Finset.sum_add_distrib, hswap] at h1; omega
    have hK_bd : 2 * S.card + K.card ≤ 2 * d - 1 := by
      have hpt : ∀ w ∈ K, (D.inNbrs w ∩ K).card + S.card + 1 ≤ d := fun w hw => by
        have hdj1 : Disjoint (D.inNbrs w ∩ K) S := Finset.disjoint_left.mpr fun u h1 h2 => by
          have := D.antisymm u j (Finset.mem_filter.mp (hS h2)).2
          have huO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1).2
          rw [this] at huO; cases huO
        have hnotj : j ∉ (D.inNbrs w ∩ K) ∪ S := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · have h1O : D.adj j j = true := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1).2
            rw [D.irrefl] at h1O; cases h1O
          · have := (Finset.mem_filter.mp (hS h2)).2; rw [D.irrefl] at this; cases this
        have hsub : insert j ((D.inNbrs w ∩ K) ∪ S) ⊆ D.inNbrs w := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | h12
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2⟩
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (Finset.mem_inter.mp h1).1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSK z h2 w hw⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotj, Finset.card_union_of_disjoint hdj1,
          show (D.inNbrs w).card = d from hreg.2 w] at hc; omega
      have hsum : ∑ w ∈ K, ((D.inNbrs w ∩ K).card + S.card + 1) ≤ K.card * d :=
        (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one] at hsum
      have ht := htourn_deg K
      have hmul : K.card * (K.card - 1) + 2 * K.card * S.card + 2 * K.card ≤ 2 * K.card * d := by nlinarith
      zify [hK_ge1, show 1 ≤ d by omega] at hmul
      by_contra hgt
      have hgtZ : (2 * (d : ℤ) - 1) < 2 * (S.card : ℤ) + (K.card : ℤ) := by omega
      nlinarith
    have hS_bd : S.card + 2 * K.card ≤ 2 * d - 1 := by
      have hpt : ∀ u ∈ S, (D.outNbrs u ∩ S).card + K.card + 1 ≤ d := fun u hu => by
        have hdj1 : Disjoint (D.outNbrs u ∩ S) K := Finset.disjoint_left.mpr fun w h1 h2 => by
          have hwO := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
          have hwu := (Finset.mem_filter.mp (hS (Finset.mem_inter.mp h1).2)).2
          rw [D.antisymm j w hwO] at hwu; cases hwu
        have hnotj : j ∉ (D.outNbrs u ∩ S) ∪ K := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · have := (Finset.mem_filter.mp (hS (Finset.mem_inter.mp h1).2)).2; rw [D.irrefl] at this; cases this
          · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; rw [D.irrefl] at this; cases this
        have hsub : insert j ((D.outNbrs u ∩ S) ∪ K) ⊆ D.outNbrs u := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | h12
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hS hu)).2⟩
          · rcases Finset.mem_union.mp h12 with h1 | h2
            · exact (Finset.mem_inter.mp h1).1
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSK u hu z h2⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotj, Finset.card_union_of_disjoint hdj1,
          show (D.outNbrs u).card = d from hreg.1 u] at hc; omega
      have hsum : ∑ u ∈ S, ((D.outNbrs u ∩ S).card + K.card + 1) ≤ S.card * d :=
        (Finset.sum_le_sum hpt).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, mul_one] at hsum
      have hswap : ∑ u ∈ S, (D.outNbrs u ∩ S).card = ∑ u ∈ S, (D.inNbrs u ∩ S).card := by
        calc ∑ u ∈ S, (D.outNbrs u ∩ S).card
            = ∑ u ∈ S, ∑ z ∈ S, if D.adj u z = true then 1 else 0 := Finset.sum_congr rfl fun u _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext z
                simp [OrientedDigraph.outNbrs, and_comm]
          _ = ∑ z ∈ S, ∑ u ∈ S, if D.adj u z = true then 1 else 0 := Finset.sum_comm
          _ = ∑ z ∈ S, (D.inNbrs z ∩ S).card := Finset.sum_congr rfl fun z _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext u
                simp [OrientedDigraph.inNbrs, and_comm]
      rw [hswap] at hsum
      have ht := htourn_deg S
      have hS1 : 1 ≤ S.card := hSne.card_pos
      have hmul : S.card * (S.card - 1) + 2 * S.card * K.card + 2 * S.card ≤ 2 * S.card * d := by nlinarith
      zify [hS1, show 1 ≤ d by omega] at hmul
      by_contra hgt
      have hgtZ : (2 * (d : ℤ) - 1) < (S.card : ℤ) + 2 * (K.card : ℤ) := by omega
      nlinarith
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]; simp

/-! ### Part 4 — Combinatorial `BHall` / `BMHall` Family Closures & `L-DEL1` (`Thms S1-1..S1-4(b), S1-6(1)`) -/

private lemma s20_poset_rev_isTransitive {n : ℕ} {P : OrientedDigraph n} (htr : P.IsTransitive) :
    P.rev.IsTransitive := fun u v w huv hvw => htr w v u hvw huv

private lemma s20_poset_acyclic {n : ℕ} {P : OrientedDigraph n} (htr : P.IsTransitive) :
    ∀ k : ℕ, 1 ≤ k → ∀ v : Fin n, ¬P.hasWalk k v v := by
  have hwalk_adj : ∀ k : ℕ, 1 ≤ k → ∀ u v : Fin n, P.hasWalk k u v → P.adj u v = true := by
    intro k hk; induction k with
    | zero => omega
    | succ k ih =>
        intro u v ⟨w, huw, hwv⟩
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · change w = v at hwv; subst hwv; exact huw
        · exact htr u w v huw (ih hkpos w v hwv)
  intro k hk v hw; have := hwalk_adj k hk v v hw; rw [P.irrefl] at this; cases this

private lemma s20_poset_low_outdeg_count {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive) :
    ∀ (m : ℕ) (U : Finset (Fin n)), U.card ≤ m →
      ∀ k : ℕ, min U.card k ≤ (U.filter fun w => (P.outNbrs w ∩ U).card < k).card := by
  intro m; induction m with
  | zero =>
      intro U hU k
      have h0 : U.card = 0 := by omega
      rw [h0]; simp
  | succ m ih =>
      intro U hU k
      by_cases hUe : U = ∅
      · subst hUe; simp
      by_cases hk0 : k = 0
      · subst hk0; simp
      have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr hUe
      have hsink : ∃ w0 ∈ U, ∀ z ∈ U, P.adj w0 z = false := by
        by_contra hno; push Not at hno
        obtain ⟨t, ht1, _, v, hv⟩ := exists_cycle_of_min_outdeg_pos P U hUne
          (fun v hv => let ⟨z, hz, ha⟩ := hno v hv; ⟨z, hz, Bool.eq_true_of_not_eq_false ha⟩)
        exact s20_poset_acyclic htr t ht1 v hv
      obtain ⟨w0, hw0U, hw0sink⟩ := hsink
      let U' := U.erase w0
      have hU'_card : U'.card = U.card - 1 := Finset.card_erase_of_mem hw0U
      have hih := ih U' (by omega) (k - 1)
      have hw0_in : w0 ∈ U.filter (fun w => (P.outNbrs w ∩ U).card < k) := by
        refine Finset.mem_filter.mpr ⟨hw0U, ?_⟩
        have he : P.outNbrs w0 ∩ U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
          have := hw0sink z (Finset.mem_inter.mp hz).2
          rw [(Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2] at this; cases this
        rw [he, Finset.card_empty]; omega
      have hsub : insert w0 (U'.filter fun w => (P.outNbrs w ∩ U').card < k - 1) ⊆
          U.filter (fun w => (P.outNbrs w ∩ U).card < k) := fun w hw => by
        rcases Finset.mem_insert.mp hw with rfl | hmem
        · exact hw0_in
        · obtain ⟨hwU', hdeg⟩ := Finset.mem_filter.mp hmem
          refine Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hwU').2, ?_⟩
          have hs : P.outNbrs w ∩ U ⊆ insert w0 (P.outNbrs w ∩ U') := fun z hz => by
            by_cases hzw : z = w0
            · exact hzw ▸ Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr
                ⟨(Finset.mem_inter.mp hz).1, Finset.mem_erase.mpr ⟨hzw, (Finset.mem_inter.mp hz).2⟩⟩)
          have hc := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
          omega
      have hw0_not : w0 ∉ U'.filter (fun w => (P.outNbrs w ∩ U').card < k - 1) :=
        fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw0_not] at hc; omega

/-- **`Theorem S1-1` (All Finite Posets — Row/Column Hall into Strictly Disjoint `E_P ⊔ E_Q`,
    Uniform `BMHall`, `BMHallHolds`, and Strict Linial–Shoshani Inequality):** -/
theorem poset_bUnifHall_and_bMHall {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive) :
    BMHallHolds P ∧
    (∀ W : Finset (Fin n × Fin n), W ⊆ twoBallSet P →
      (∑ e ∈ bHallFP P W, ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ))) +
      (∑ e ∈ bHallFQ P W, ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ))) ≤
        (W.card : ℝ)) ∧
    2 * (∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card) +
      ((arcSet P).filter fun p => (P.inNbrs p.1).card = (P.outNbrs p.2).card).card ≤ arcCount P := by
  let cP : Fin n × Fin n → ℝ := fun p =>
    if P.adj p.1 p.2 = true ∧ (P.outNbrs p.2).card < (P.inNbrs p.1).card then 1 else 0
  let cQ : Fin n × Fin n → ℝ := fun p =>
    if P.adj p.1 p.2 = true ∧ (P.inNbrs p.1).card < (P.outNbrs p.2).card then 1 else 0
  have hnn : ∀ p ∈ twoBallSet P, 0 ≤ cP p ∧ 0 ≤ cQ p ∧ cP p + cQ p ≤ 1 := fun p _ => by
    dsimp only [cP, cQ]; split_ifs with h1 h2
    · omega
    · norm_num
    · norm_num
    · norm_num
  have hrow_min : ∀ (Q : OrientedDigraph n), Q.IsTransitive →
      ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ Q.outNbrs u →
      min A.card (Q.inNbrs u).card ≤
        ((A ∪ A.biUnion Q.outNbrs).filter fun w => (Q.outNbrs w).card < (Q.inNbrs u).card).card := by
    intro Q hQtr u A hA
    let U := A ∪ A.biUnion Q.outNbrs
    have hU_sub : U ⊆ Q.outNbrs u := fun w hw => by
      rcases Finset.mem_union.mp hw with hwA | hwO
      · exact hA hwA
      · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hQtr u v w (Finset.mem_filter.mp (hA hvA)).2 (Finset.mem_filter.mp hvw).2⟩
    have hU_closed : ∀ w ∈ U, Q.outNbrs w ∩ U = Q.outNbrs w := fun w hw =>
      Finset.inter_eq_left.mpr fun z hz => Finset.mem_union_right _ (by
        rcases Finset.mem_union.mp hw with hwA | hwO
        · exact Finset.mem_biUnion.mpr ⟨w, hwA, hz⟩
        · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
          exact Finset.mem_biUnion.mpr ⟨v, hvA, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hQtr v w z (Finset.mem_filter.mp hvw).2 (Finset.mem_filter.mp hz).2⟩⟩)
    have hcnt := s20_poset_low_outdeg_count Q hQtr U.card U le_rfl (Q.inNbrs u).card
    have heq : (U.filter fun w => (Q.outNbrs w ∩ U).card < (Q.inNbrs u).card) =
        (U.filter fun w => (Q.outNbrs w).card < (Q.inNbrs u).card) :=
      Finset.filter_congr fun w hw => by rw [hU_closed w hw]
    rw [heq] at hcnt
    have hAU : A.card ≤ U.card := Finset.card_le_card Finset.subset_union_left
    exact (min_le_min_right _ hAU).trans hcnt
  have hrow_sum_eq : ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ P.outNbrs u →
      ∑ w ∈ A ∪ A.biUnion P.outNbrs, cP (u, w) =
        (((A ∪ A.biUnion P.outNbrs).filter fun w => (P.outNbrs w).card < (P.inNbrs u).card).card : ℝ) := by
    intro u A hA
    have hU_sub : A ∪ A.biUnion P.outNbrs ⊆ P.outNbrs u := fun w hw => by
      rcases Finset.mem_union.mp hw with hwA | hwO
      · exact hA hwA
      · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htr u v w (Finset.mem_filter.mp (hA hvA)).2 (Finset.mem_filter.mp hvw).2⟩
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have huw : P.adj u w = true := (Finset.mem_filter.mp (hU_sub hw)).2
    simp [cP, huw]
  have hcol_sum_eq : ∀ w : Fin n, ∀ B : Finset (Fin n), B ⊆ P.inNbrs w →
      ∑ u ∈ B ∪ B.biUnion P.inNbrs, cQ (u, w) =
        (((B ∪ B.biUnion P.inNbrs).filter fun u => (P.inNbrs u).card < (P.outNbrs w).card).card : ℝ) := by
    intro w B hB
    have hU_sub : B ∪ B.biUnion P.inNbrs ⊆ P.inNbrs w := fun u hu => by
      rcases Finset.mem_union.mp hu with huB | huI
      · exact hB huB
      · obtain ⟨v, hvB, huv⟩ := Finset.mem_biUnion.mp huI
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          htr u v w (Finset.mem_filter.mp huv).2 (Finset.mem_filter.mp (hB hvB)).2⟩
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have huw : P.adj u w = true := (Finset.mem_filter.mp (hU_sub hu)).2
    simp [cQ, huw]
  have hBM : BMHallHolds P := bMHall_of_capacity_split P cP cQ hnn
    (fun u A hA => by
      rw [hrow_sum_eq u A hA]
      have hmin := hrow_min P htr u A hA
      have hle : A.card ≤ (P.outNbrs u).card := Finset.card_le_card hA
      exact_mod_cast (show A.card - ((P.outNbrs u).card - (P.inNbrs u).card) ≤
        ((A ∪ A.biUnion P.outNbrs).filter fun w => (P.outNbrs w).card < (P.inNbrs u).card).card by omega))
    (fun w B hB => by
      rw [hcol_sum_eq w B hB]
      have hmin := hrow_min P.rev (s20_poset_rev_isTransitive htr) w B
        (by simpa [OrientedDigraph.rev_outNbrs] using hB)
      have hset_eq : (B ∪ B.biUnion P.rev.outNbrs).filter (fun u => (P.rev.outNbrs u).card < (P.rev.inNbrs w).card) =
          (B ∪ B.biUnion P.inNbrs).filter (fun u => (P.inNbrs u).card < (P.outNbrs w).card) := by
        ext u; constructor
        · intro h; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨by simpa [P.rev_outNbrs] using h1, by simpa [P.rev_outNbrs, P.rev_inNbrs] using h2⟩
        · intro h; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨by simpa [P.rev_outNbrs] using h1, by simpa [P.rev_outNbrs, P.rev_inNbrs] using h2⟩
      rw [hset_eq] at hmin
      rw [show (P.rev.inNbrs w).card = (P.outNbrs w).card from congrArg Finset.card (P.rev_inNbrs w)] at hmin
      have hle : B.card ≤ (P.inNbrs w).card := Finset.card_le_card hB
      exact_mod_cast (show B.card - ((P.inNbrs w).card - (P.outNbrs w).card) ≤
        ((B ∪ B.biUnion P.inNbrs).filter fun u => (P.inNbrs u).card < (P.outNbrs w).card).card by omega))
  have hUnif : ∀ W : Finset (Fin n × Fin n), W ⊆ twoBallSet P →
      (∑ e ∈ bHallFP P W, ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ))) +
      (∑ e ∈ bHallFQ P W, ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ))) ≤
        (W.card : ℝ) := fun W hW => by
    have hP_le : ∑ e ∈ bHallFP P W, ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ)) ≤
        ∑ p ∈ W, cP p := by
      have hsplitL : ∑ e ∈ bHallFP P W, ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ)) =
          ∑ u : Fin n, (((bHallFP P W).filter fun p => p.1 = u).card : ℝ) *
            ((min (P.outNbrs u).card (P.inNbrs u).card : ℝ) / ((P.outNbrs u).card : ℝ)) := by
        have hWsp : ∑ e ∈ bHallFP P W, ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ)) =
            ∑ u : Fin n, ∑ e ∈ (bHallFP P W).filter (fun p => p.1 = u),
              ((min (P.outNbrs e.1).card (P.inNbrs e.1).card : ℝ) / ((P.outNbrs e.1).card : ℝ)) := by
          rw [← Finset.sum_biUnion]
          · exact Finset.sum_congr (by ext p; simp) fun _ _ => rfl
          · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
              huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hWsp]; refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
          Finset.sum_const, nsmul_eq_mul]
      have hsplitR : ∑ p ∈ W, cP p = ∑ u : Fin n, ∑ p ∈ W.filter (fun p => p.1 = u), cP p := by
        rw [← Finset.sum_biUnion]
        · refine congrArg (fun S => ∑ p ∈ S, cP p) ?_; ext p; simp
        · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
            huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsplitL, hsplitR]; refine Finset.sum_le_sum fun u _ => ?_
      let A : Finset (Fin n) := ((bHallFP P W).filter fun p => p.1 = u).image Prod.snd
      have hA_card : A.card = ((bHallFP P W).filter fun p => p.1 = u).card :=
        Finset.card_image_of_injOn fun _ h1 _ h2 heq =>
          Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
      have hA_sub : A ⊆ P.outNbrs u := fun v hv => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
      have himg_sub : (A ∪ A.biUnion P.outNbrs).image (fun w => (u, w)) ⊆ W.filter (fun p => p.1 = u) := fun p hp => by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        rcases Finset.mem_union.mp hw with hwA | hwO
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hwA
          obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab; exact (Finset.mem_filter.mp hF).2.2.1
        · obtain ⟨v, hvA, hvw⟩ := Finset.mem_biUnion.mp hwO
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvA
          obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab; exact (Finset.mem_filter.mp hF).2.2.2 w hvw
      have hval_le : (A.card : ℝ) * ((min (P.outNbrs u).card (P.inNbrs u).card : ℝ) / ((P.outNbrs u).card : ℝ)) ≤
          (min A.card (P.inNbrs u).card : ℝ) := by
        by_cases hd0 : (P.outNbrs u).card = 0
        · have : A.card = 0 := Nat.le_zero.mp ((Finset.card_le_card hA_sub).trans_eq hd0)
          simp [this]
        · have hdpos : (0 : ℝ) < ((P.outNbrs u).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have h1 : (min (P.outNbrs u).card (P.inNbrs u).card : ℝ) ≤ ((P.outNbrs u).card : ℝ) := by exact_mod_cast Nat.min_le_left _ _
          have h2 : (A.card : ℝ) ≤ ((P.outNbrs u).card : ℝ) := by exact_mod_cast Finset.card_le_card hA_sub
          have h3 : (min (P.outNbrs u).card (P.inNbrs u).card : ℝ) ≤ ((P.inNbrs u).card : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          have hle1 : (A.card : ℝ) * ((min (P.outNbrs u).card (P.inNbrs u).card : ℝ) / ((P.outNbrs u).card : ℝ)) ≤ (A.card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hdpos]; nlinarith
          have hle2 : (A.card : ℝ) * ((min (P.outNbrs u).card (P.inNbrs u).card : ℝ) / ((P.outNbrs u).card : ℝ)) ≤ ((P.inNbrs u).card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hdpos]; nlinarith
          exact le_min hle1 hle2
      rw [← hA_card]
      calc (A.card : ℝ) * ((min (P.outNbrs u).card (P.inNbrs u).card : ℝ) / ((P.outNbrs u).card : ℝ))
          ≤ (min A.card (P.inNbrs u).card : ℝ) := hval_le
        _ ≤ ∑ w ∈ A ∪ A.biUnion P.outNbrs, cP (u, w) := by
              rw [hrow_sum_eq u A hA_sub]; exact_mod_cast hrow_min P htr u A hA_sub
        _ = ∑ p ∈ (A ∪ A.biUnion P.outNbrs).image (fun w => (u, w)), cP p :=
              (Finset.sum_image fun _ _ _ _ h => congrArg Prod.snd h).symm
        _ ≤ ∑ p ∈ W.filter (fun p => p.1 = u), cP p :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => (hnn p (hW (Finset.mem_filter.mp hp).1)).1
    have hQ_le : ∑ e ∈ bHallFQ P W, ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ)) ≤
        ∑ p ∈ W, cQ p := by
      have hsplitL : ∑ e ∈ bHallFQ P W, ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ)) =
          ∑ w : Fin n, (((bHallFQ P W).filter fun p => p.2 = w).card : ℝ) *
            ((min (P.outNbrs w).card (P.inNbrs w).card : ℝ) / ((P.inNbrs w).card : ℝ)) := by
        have hWsp : ∑ e ∈ bHallFQ P W, ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ)) =
            ∑ w : Fin n, ∑ e ∈ (bHallFQ P W).filter (fun p => p.2 = w),
              ((min (P.outNbrs e.2).card (P.inNbrs e.2).card : ℝ) / ((P.inNbrs e.2).card : ℝ)) := by
          rw [← Finset.sum_biUnion]
          · exact Finset.sum_congr (by ext p; simp) fun _ _ => rfl
          · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
              huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        rw [hWsp]; refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.mp he).2],
          Finset.sum_const, nsmul_eq_mul]
      have hsplitR : ∑ p ∈ W, cQ p = ∑ w : Fin n, ∑ p ∈ W.filter (fun p => p.2 = w), cQ p := by
        rw [← Finset.sum_biUnion]
        · refine congrArg (fun S => ∑ p ∈ S, cQ p) ?_; ext p; simp
        · intro u _ v _ huv; exact Finset.disjoint_left.mpr fun p h1 h2 =>
            huv ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [hsplitL, hsplitR]; refine Finset.sum_le_sum fun w _ => ?_
      let B : Finset (Fin n) := ((bHallFQ P W).filter fun p => p.2 = w).image Prod.fst
      have hB_card : B.card = ((bHallFQ P W).filter fun p => p.2 = w).card :=
        Finset.card_image_of_injOn fun _ h1 _ h2 heq =>
          Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      have hB_sub : B ⊆ P.inNbrs w := fun v hv => by
        obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hF).2.1⟩
      have himg_sub : (B ∪ B.biUnion P.inNbrs).image (fun u => (u, w)) ⊆ W.filter (fun p => p.2 = w) := fun p hp => by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hp
        refine Finset.mem_filter.mpr ⟨?_, rfl⟩
        rcases Finset.mem_union.mp hu with huB | huI
        · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp huB
          obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab; exact (Finset.mem_filter.mp hF).2.2.1
        · obtain ⟨v, hvB, huv⟩ := Finset.mem_biUnion.mp huI
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hvB
          obtain ⟨hF, rfl⟩ := Finset.mem_filter.mp hab; exact (Finset.mem_filter.mp hF).2.2.2 u huv
      have hval_le : (B.card : ℝ) * ((min (P.outNbrs w).card (P.inNbrs w).card : ℝ) / ((P.inNbrs w).card : ℝ)) ≤
          (min B.card (P.outNbrs w).card : ℝ) := by
        by_cases hd0 : (P.inNbrs w).card = 0
        · have : B.card = 0 := Nat.le_zero.mp ((Finset.card_le_card hB_sub).trans_eq hd0)
          simp [this]
        · have hdpos : (0 : ℝ) < ((P.inNbrs w).card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd0
          have h1 : (min (P.outNbrs w).card (P.inNbrs w).card : ℝ) ≤ ((P.inNbrs w).card : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          have h2 : (B.card : ℝ) ≤ ((P.inNbrs w).card : ℝ) := by exact_mod_cast Finset.card_le_card hB_sub
          have h3 : (min (P.outNbrs w).card (P.inNbrs w).card : ℝ) ≤ ((P.outNbrs w).card : ℝ) := by exact_mod_cast Nat.min_le_left _ _
          have hle1 : (B.card : ℝ) * ((min (P.outNbrs w).card (P.inNbrs w).card : ℝ) / ((P.inNbrs w).card : ℝ)) ≤ (B.card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hdpos]; nlinarith
          have hle2 : (B.card : ℝ) * ((min (P.outNbrs w).card (P.inNbrs w).card : ℝ) / ((P.inNbrs w).card : ℝ)) ≤ ((P.outNbrs w).card : ℝ) := by
            rw [← mul_div_assoc, div_le_iff₀ hdpos]; nlinarith
          exact le_min hle1 hle2
      rw [← hB_card]
      calc (B.card : ℝ) * ((min (P.outNbrs w).card (P.inNbrs w).card : ℝ) / ((P.inNbrs w).card : ℝ))
          ≤ (min B.card (P.outNbrs w).card : ℝ) := hval_le
        _ ≤ ∑ u ∈ B ∪ B.biUnion P.inNbrs, cQ (u, w) := by
              rw [hcol_sum_eq w B hB_sub]
              have hm := hrow_min P.rev (s20_poset_rev_isTransitive htr) w B
                (by simpa [OrientedDigraph.rev_outNbrs] using hB_sub)
              simp only [OrientedDigraph.rev_outNbrs, OrientedDigraph.rev_inNbrs] at hm
              exact_mod_cast hm
        _ = ∑ p ∈ (B ∪ B.biUnion P.inNbrs).image (fun u => (u, w)), cQ p :=
              (Finset.sum_image fun _ _ _ _ h => congrArg Prod.fst h).symm
        _ ≤ ∑ p ∈ W.filter (fun p => p.2 = w), cQ p :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => (hnn p (hW (Finset.mem_filter.mp hp).1)).2.1
    calc _ ≤ (∑ p ∈ W, cP p) + (∑ p ∈ W, cQ p) := add_le_add hP_le hQ_le
      _ = ∑ p ∈ W, (cP p + cQ p) := (Finset.sum_add_distrib).symm
      _ ≤ ∑ _p ∈ W, (1 : ℝ) := Finset.sum_le_sum fun p hp => (hnn p (hW hp)).2.2
      _ = (W.card : ℝ) := by simp
  have hLS : 2 * (∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card) +
      ((arcSet P).filter fun p => (P.inNbrs p.1).card = (P.outNbrs p.2).card).card ≤ arcCount P := by
    let EP := (arcSet P).filter fun p => (P.outNbrs p.2).card < (P.inNbrs p.1).card
    let EQ := (arcSet P).filter fun p => (P.inNbrs p.1).card < (P.outNbrs p.2).card
    let Ties := (arcSet P).filter fun p => (P.inNbrs p.1).card = (P.outNbrs p.2).card
    have hP_ge : ∑ u : Fin n, min (P.outNbrs u).card (P.inNbrs u).card ≤ EP.card := by
      have hsp : EP.card = ∑ u : Fin n, (EP.filter fun p => p.1 = u).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc EP.card = ∑ _p ∈ EP, 1 := by simp
          _ = ∑ p ∈ EP, ∑ u : Fin n, if p.1 = u then 1 else 0 := Finset.sum_congr rfl fun p _ => by simp
      rw [hsp]; refine Finset.sum_le_sum fun u _ => ?_
      have hm := hrow_min P htr u (P.outNbrs u) Subset.rfl
      have hcl : P.outNbrs u ∪ (P.outNbrs u).biUnion P.outNbrs = P.outNbrs u :=
        Finset.union_eq_left.mpr fun w hw => by
          obtain ⟨v, hv, hvw⟩ := Finset.mem_biUnion.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr u v w (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hvw).2⟩
      rw [hcl] at hm
      refine hm.trans (Finset.card_le_card_of_injOn (fun w => (u, w))
        (fun w hw => by
          obtain ⟨hwO, hlt⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp hwO).2⟩, hlt⟩, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.snd h))
    have hQ_ge : ∑ w : Fin n, min (P.outNbrs w).card (P.inNbrs w).card ≤ EQ.card := by
      have hsp : EQ.card = ∑ w : Fin n, (EQ.filter fun p => p.2 = w).card := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc EQ.card = ∑ _p ∈ EQ, 1 := by simp
          _ = ∑ p ∈ EQ, ∑ w : Fin n, if p.2 = w then 1 else 0 := Finset.sum_congr rfl fun p _ => by simp
      rw [hsp]; refine Finset.sum_le_sum fun w _ => ?_
      have hm := hrow_min P.rev (s20_poset_rev_isTransitive htr) w (P.inNbrs w)
        (by simp [OrientedDigraph.rev_outNbrs])
      have hset_eq : (P.inNbrs w ∪ (P.inNbrs w).biUnion P.rev.outNbrs).filter
            (fun u => (P.rev.outNbrs u).card < (P.rev.inNbrs w).card) =
          (P.inNbrs w).filter fun u => (P.inNbrs u).card < (P.outNbrs w).card := by
        ext u; constructor
        · intro h; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          refine Finset.mem_filter.mpr ⟨?_, by simpa [P.rev_outNbrs, P.rev_inNbrs] using h2⟩
          rcases Finset.mem_union.mp h1 with hI | hbi
          · exact hI
          · obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hbi
            rw [P.rev_outNbrs] at huv
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htr u v w (Finset.mem_filter.mp huv).2 (Finset.mem_filter.mp hv).2⟩
        · intro h; obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ h1, by simpa [P.rev_outNbrs, P.rev_inNbrs] using h2⟩
      rw [hset_eq, show (P.rev.inNbrs w).card = (P.outNbrs w).card from congrArg Finset.card (P.rev_inNbrs w)] at hm
      have hm' : min (P.outNbrs w).card (P.inNbrs w).card ≤
          ((P.inNbrs w).filter fun u => (P.inNbrs u).card < (P.outNbrs w).card).card := by
        rwa [min_comm] at hm
      refine hm'.trans (Finset.card_le_card_of_injOn (fun u => (u, w))
        (fun u hu => by
          obtain ⟨huI, hlt⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp huI).2⟩, hlt⟩, rfl⟩)
        (fun _ _ _ _ h => congrArg Prod.fst h))
    have hd1 : Disjoint EP EQ := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hd2 : Disjoint (EP ∪ EQ) Ties := Finset.disjoint_left.mpr fun p h1 h2 => by
      have ht := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h <;> (have := (Finset.mem_filter.mp h).2; omega)
    have hsub : (EP ∪ EQ) ∪ Ties ⊆ arcSet P := Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, arcSet_card_eq] at hc
    change 2 * (∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card) + Ties.card ≤ arcCount P
    omega
  exact ⟨hBM, hUnif, hLS⟩

theorem poset_bMHall {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive) : BMHallHolds P :=
  (poset_bUnifHall_and_bMHall P htr).1

theorem poset_strict_linial_shoshani {n : ℕ} (P : OrientedDigraph n) (htr : P.IsTransitive) :
    2 * (∑ v : Fin n, min (P.outNbrs v).card (P.inNbrs v).card) +
      ((arcSet P).filter fun p => (P.inNbrs p.1).card = (P.outNbrs p.2).card).card ≤ arcCount P :=
  (poset_bUnifHall_and_bMHall P htr).2.2

/-- **`Theorem S1-2` (All Regular Tournaments — 5-Line Uniform Half-Split `BHall`):** -/
theorem regTournament_bHall {n d : ℕ} (D : OrientedDigraph n)
    (hT : IsTournament D) (hreg : D.DoublyRegular d) : BHallHolds D := by
  have hrow : ∀ (E : OrientedDigraph n), IsTournament E → E.DoublyRegular d →
      ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ E.outNbrs u →
      2 * A.card ≤ (A ∪ A.biUnion E.outNbrs).card := by
    intro E hTE hregE u A hA
    by_cases hAe : A = ∅
    · subst hAe; simp
    have hn_eq : n = 2 * d + 1 := s20_regTournament_card (Fin.pos u) E hTE hregE
    let R := A ∪ A.biUnion E.outNbrs
    have hu_notR : u ∉ R := fun huR => by
      rcases Finset.mem_union.mp huR with h1 | h2
      · have := (Finset.mem_filter.mp (hA h1)).2; rw [E.irrefl] at this; cases this
      · obtain ⟨a, ha, hau⟩ := Finset.mem_biUnion.mp h2
        have := E.antisymm u a (Finset.mem_filter.mp (hA ha)).2
        rw [(Finset.mem_filter.mp hau).2] at this; cases this
    let B : Finset (Fin n) := Finset.univ \ insert u R
    have hB_card : B.card = 2 * d - R.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert u R))
      change B.card + (insert u R).card = (Finset.univ : Finset (Fin n)).card at hc
      rw [Finset.card_insert_of_notMem hu_notR, Finset.card_univ, Fintype.card_fin] at hc; omega
    by_contra hlt; push Not at hlt
    change R.card < 2 * A.card at hlt
    have hR_le : R.card ≤ 2 * d := by
      have hc := Finset.card_le_univ (insert u R)
      rw [Finset.card_insert_of_notMem hu_notR, Fintype.card_fin] at hc; omega
    have hAk_le_d : A.card ≤ d := (Finset.card_le_card hA).trans_eq (show (E.outNbrs u).card = d from hregE.1 u)
    have hB_ge : 2 * (d - A.card) + 1 ≤ B.card := by omega
    have hBA : ∀ w ∈ B, ∀ a ∈ A, E.adj w a = true := fun w hw a ha => by
      have hwn : w ∉ insert u R := (Finset.mem_sdiff.mp hw).2
      have hne : w ≠ a := fun h => hwn (Finset.mem_insert_of_mem (Finset.mem_union_left _ (h ▸ ha)))
      rcases hTE w a hne with h1 | h2
      · exact h1
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, ha, (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h2⟩ : w ∈ E.outNbrs a)⟩))) hwn
    let B1 := B ∩ E.outNbrs u
    let B2 := B ∩ E.inNbrs u
    have hB_part : B1.card + B2.card = B.card := by
      have hdj : Disjoint B1 B2 := Finset.disjoint_left.mpr fun w h1 h2 => by
        have := E.antisymm u w (Finset.mem_filter.mp (Finset.mem_inter.mp h1).2).2
        rw [(Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2] at this; cases this
      rw [← Finset.card_union_of_disjoint hdj]
      congr 1; ext w; simp only [B1, B2, Finset.mem_union, Finset.mem_inter,
        OrientedDigraph.outNbrs, OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hw; have hne : w ≠ u := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ Finset.mem_insert_self _ _)
        rcases hTE u w (Ne.symm hne) with h | h; exact Or.inl ⟨hw, h⟩; exact Or.inr ⟨hw, h⟩
    have hsum_BB : 2 * (∑ w ∈ B, (E.outNbrs w ∩ B).card) = B.card * (B.card - 1) := by
      have h1 : ∑ w ∈ B, ((E.outNbrs w ∩ B).card + (E.inNbrs w ∩ B).card) = B.card * (B.card - 1) := by
        calc ∑ w ∈ B, ((E.outNbrs w ∩ B).card + (E.inNbrs w ∩ B).card)
            = ∑ w ∈ B, (B.erase w).card := Finset.sum_congr rfl fun w hw => by
                have hdj : Disjoint (E.outNbrs w ∩ B) (E.inNbrs w ∩ B) :=
                  Finset.disjoint_left.mpr fun z h1 h2 => by
                    have := E.antisymm w z (Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2
                    rw [(Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2] at this; cases this
                rw [← Finset.card_union_of_disjoint hdj]
                congr 1; ext z; simp only [Finset.mem_union, Finset.mem_inter, OrientedDigraph.outNbrs,
                  OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
                constructor
                · rintro (⟨h, hz⟩ | ⟨h, hz⟩)
                  · exact ⟨(fun heq => by subst heq; rw [E.irrefl] at h; cases h), hz⟩
                  · exact ⟨(fun heq => by subst heq; rw [E.irrefl] at h; cases h), hz⟩
                · rintro ⟨hne, hz⟩; rcases hTE w z (Ne.symm hne) with h | h; exact Or.inl ⟨h, hz⟩; exact Or.inr ⟨h, hz⟩
          _ = B.card * (B.card - 1) := by
                rw [Finset.sum_congr rfl fun w hw => Finset.card_erase_of_mem hw, Finset.sum_const, smul_eq_mul]
      have hsw : ∑ w ∈ B, (E.inNbrs w ∩ B).card = ∑ w ∈ B, (E.outNbrs w ∩ B).card := by
        calc ∑ w ∈ B, (E.inNbrs w ∩ B).card
            = ∑ w ∈ B, ∑ z ∈ B, if E.adj z w = true then 1 else 0 := Finset.sum_congr rfl fun w _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext z
                simp [OrientedDigraph.inNbrs, and_comm]
          _ = ∑ z ∈ B, ∑ w ∈ B, if E.adj z w = true then 1 else 0 := Finset.sum_comm
          _ = ∑ z ∈ B, (E.outNbrs z ∩ B).card := Finset.sum_congr rfl fun z _ => by
                rw [← Finset.sum_filter]; simp only [Finset.sum_const, smul_eq_mul, mul_one]; congr 1; ext w
                simp [OrientedDigraph.outNbrs, and_comm]
      rw [Finset.sum_add_distrib, hsw] at h1; omega
    have hdeg_lb : ∑ w ∈ B, (A.card + (E.outNbrs w ∩ B).card + if w ∈ B2 then 1 else 0) ≤ B.card * d := by
      calc _ ≤ ∑ w ∈ B, (E.outNbrs w).card := Finset.sum_le_sum fun w hw => by
              have hAB : Disjoint A (E.outNbrs w ∩ B) := Finset.disjoint_left.mpr fun a ha hwb =>
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp hwb).2).2
                  (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))
              have hsub : A ∪ (E.outNbrs w ∩ B) ⊆ E.outNbrs w := Finset.union_subset
                (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBA w hw a ha⟩)
                Finset.inter_subset_left
              by_cases hw2 : w ∈ B2
              · have hu_not : u ∉ A ∪ (E.outNbrs w ∩ B) := fun hm => by
                  rcases Finset.mem_union.mp hm with h1 | h2
                  · have := (Finset.mem_filter.mp (hA h1)).2; rw [E.irrefl] at this; cases this
                  · exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_insert_self _ _)
                have hc : (insert u (A ∪ (E.outNbrs w ∩ B))).card ≤ (E.outNbrs w).card :=
                  Finset.card_le_card (Finset.insert_subset
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp (Finset.mem_inter.mp hw2).2).2⟩ : u ∈ E.outNbrs w) hsub)
                rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hAB] at hc
                rw [ite_eq_left hw2]; omega
              · have hc : (A ∪ (E.outNbrs w ∩ B)).card ≤ (E.outNbrs w).card := Finset.card_le_card hsub
                rw [Finset.card_union_of_disjoint hAB] at hc
                rw [ite_eq_right hw2]; omega
        _ = B.card * d := by rw [Finset.sum_congr rfl fun w _ => show (E.outNbrs w).card = d from hregE.1 w, Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      ← Finset.sum_filter, show B.filter (fun w => w ∈ B2) = B2 by ext w; simp [B2]] at hdeg_lb
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hdeg_lb
    have hB2_zero : B2.card = 0 := by
      have hmul : B.card * (B.card - 1) + 2 * B.card * A.card + 2 * B2.card ≤ 2 * B.card * d := by nlinarith
      have hB1 : 1 ≤ B.card := by omega
      zify [hB1, show 1 ≤ d by omega] at hmul
      by_contra hne0
      have h1Z : (1 : ℤ) ≤ (B2.card : ℤ) := by omega
      have hgeZ : 2 * ((d : ℤ) - (A.card : ℤ)) + 1 ≤ (B.card : ℤ) := by omega
      nlinarith
    have hB1_le : B1.card ≤ d - A.card := by
      have hsub : B1 ⊆ E.outNbrs u \ A := fun w hw =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hwA =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwA))⟩
      have hc := Finset.card_le_card hsub
      have hpart := Finset.card_sdiff_add_card_eq_card hA
      rw [show (E.outNbrs u).card = d from hregE.1 u] at hpart; omega
    omega
  refine bHall_of_capacity_split D (fun _ => 1 / 2) (fun _ => 1 / 2) (fun _ _ => by norm_num) ?_ ?_
  · intro u A hA; rw [Finset.sum_const, nsmul_eq_mul]
    have h := hrow D hT hreg u A hA
    have hR : 2 * (A.card : ℝ) ≤ ((A ∪ A.biUnion D.outNbrs).card : ℝ) := by exact_mod_cast h
    linarith
  · intro w B hB; rw [Finset.sum_const, nsmul_eq_mul]
    have hT_rev : IsTournament D.rev := fun u v hne => (hT v u hne.symm)
    have hreg_rev : D.rev.DoublyRegular d :=
      ⟨fun v => show (D.rev.outNbrs v).card = d by rw [D.rev_outNbrs]; exact hreg.2 v,
       fun v => show (D.rev.inNbrs v).card = d by rw [D.rev_inNbrs]; exact hreg.1 v⟩
    have h := hrow D.rev hT_rev hreg_rev w B (by simpa [OrientedDigraph.rev_outNbrs] using hB)
    have hbi : B ∪ B.biUnion D.rev.outNbrs = B ∪ B.biUnion D.inNbrs := rfl
    rw [hbi] at h
    have hR : 2 * (B.card : ℝ) ≤ ((B ∪ B.biUnion D.inNbrs).card : ℝ) := by exact_mod_cast h
    linarith

/-- **`Theorem S1-3` (All Eulerian `Δ ≤ 2` `QFree(2)` Digraphs Satisfy `BHallHolds`):** -/
theorem maxDeg2_eulerian_bHall {n : ℕ} (D : OrientedDigraph n)
    (heul : D.IsEulerian) (hmax : ∀ v : Fin n, (D.outNbrs v).card ≤ 2) :
    BHallHolds D := by
  let cP : Fin n × Fin n → ℝ := fun p =>
    1 / 2 + if D.adj p.1 p.2 = true then ((D.outNbrs p.1).card - (D.outNbrs p.2).card : ℝ) / 4 else 0
  let cQ : Fin n × Fin n → ℝ := fun p => 1 - cP p
  have hrow_aux : ∀ (E : OrientedDigraph n), E.IsEulerian → (∀ v, (E.outNbrs v).card ≤ 2) →
      ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ E.outNbrs u →
      (A.card : ℝ) ≤ ∑ w ∈ A ∪ A.biUnion E.outNbrs,
        (1 / 2 + if E.adj u w = true then ((E.outNbrs u).card - (E.outNbrs w).card : ℝ) / 4 else 0) := by
    intro E heulE hmaxE u A hA
    let cf : Fin n → ℝ := fun w =>
      1 / 2 + if E.adj u w = true then ((E.outNbrs u).card - (E.outNbrs w).card : ℝ) / 4 else 0
    have hcf_nn : ∀ w : Fin n, 0 ≤ cf w := fun w => by
      dsimp only [cf]; split_ifs with h
      · have h1 : 1 ≤ (E.outNbrs u).card := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have h2 : 1 ≤ (E.outNbrs w).card := by
          rw [heulE w]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have h3 := hmaxE u; have h4 := hmaxE w
        have : (-1 : ℝ) ≤ ((E.outNbrs u).card : ℝ) - ((E.outNbrs w).card : ℝ) := by
          have : (1 : ℝ) ≤ (E.outNbrs u).card := by exact_mod_cast h1
          have : ((E.outNbrs w).card : ℝ) ≤ 2 := by exact_mod_cast h4
          linarith
        linarith
      · norm_num
    have hdu_le := hmaxE u
    have hA_le : A.card ≤ (E.outNbrs u).card := Finset.card_le_card hA
    by_cases hA0 : A.card = 0
    · rw [hA0, Nat.cast_zero]; exact Finset.sum_nonneg fun w _ => hcf_nn w
    by_cases hA1 : A.card = 1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hA1
      have huv : E.adj u v = true := (Finset.mem_filter.mp (hA (Finset.mem_singleton_self v))).2
      have hdv_pos : 1 ≤ (E.outNbrs v).card := by
        rw [heulE v]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      have hdv_le := hmaxE v
      have hv_not_O : v ∉ E.outNbrs v := fun h => by have := (Finset.mem_filter.mp h).2; rw [E.irrefl] at this; cases this
      have hU_eq : ({v} : Finset (Fin n)) ∪ ({v} : Finset (Fin n)).biUnion E.outNbrs = insert v (E.outNbrs v) := by
        ext w; simp
      rw [Finset.card_singleton, Nat.cast_one, hU_eq, Finset.sum_insert hv_not_O]
      by_cases hdu1 : (E.outNbrs u).card = 1
      · have hnon : ∀ w ∈ E.outNbrs v, cf w = 1 / 2 := fun w hw => by
          have hvw := (Finset.mem_filter.mp hw).2
          have hnw : E.adj u w ≠ true := fun huw => by
            have hne : v ≠ w := fun heq => by subst heq; rw [E.irrefl] at hvw; cases hvw
            have hsub2 : ({v, w} : Finset (Fin n)) ⊆ E.outNbrs u := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h2
              · exact hA (Finset.mem_singleton_self _)
              · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
            have hc := Finset.card_le_card hsub2; rw [Finset.card_pair hne] at hc; omega
          simp [cf, hnw]
        rw [Finset.sum_congr rfl hnon, Finset.sum_const, nsmul_eq_mul]
        rw [ite_eq_left huv, hdu1]
        have hdvR : (1 : ℝ) ≤ (E.outNbrs v).card := by exact_mod_cast hdv_pos
        have hdvR2 : ((E.outNbrs v).card : ℝ) ≤ 2 := by exact_mod_cast hdv_le
        push_cast; nlinarith
      · have hdu2 : (E.outNbrs u).card = 2 := by omega
        have hge_half : ∀ w ∈ E.outNbrs v, (1 / 2 : ℝ) ≤ cf w := fun w hw => by
          dsimp only [cf]; split_ifs with huw
          · have : ((E.outNbrs w).card : ℝ) ≤ 2 := by exact_mod_cast hmaxE w
            rw [hdu2]; push_cast; linarith
          · norm_num
        have hv_ge : (1 / 2 : ℝ) ≤ cf v := by
          dsimp only [cf]; rw [ite_eq_left huv, hdu2]
          have : ((E.outNbrs v).card : ℝ) ≤ 2 := by exact_mod_cast hdv_le
          push_cast; linarith
        have hsum_ge : (1 / 2 : ℝ) ≤ ∑ w ∈ E.outNbrs v, cf w := by
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (by omega : 0 < (E.outNbrs v).card)
          calc (1 / 2 : ℝ) ≤ cf w0 := hge_half w0 hw0
            _ ≤ ∑ w ∈ E.outNbrs v, cf w := Finset.single_le_sum (fun w _ => hcf_nn w) hw0
        change (1 : ℝ) ≤ cf v + ∑ w ∈ E.outNbrs v, cf w; linarith
    · -- `A.card = 2`, hence `d(u) = 2` and `A = {v1, v2}`!
      have hA2 : A.card = 2 := by omega
      have hdu2 : (E.outNbrs u).card = 2 := by omega
      obtain ⟨v1, v2, h12, hAeq⟩ := Finset.card_eq_two.mp hA2
      have hAeq' : A = {v1, v2} := hAeq
      subst hAeq'
      have hu1 : E.adj u v1 = true := (Finset.mem_filter.mp (hA (by simp))).2
      have hu2 : E.adj u v2 = true := (Finset.mem_filter.mp (hA (by simp))).2
      have hd1_pos : 1 ≤ (E.outNbrs v1).card := by
        rw [heulE v1]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1⟩⟩
      have hd2_pos : 1 ≤ (E.outNbrs v2).card := by
        rw [heulE v2]; exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu2⟩⟩
      have hge_half : ∀ w : Fin n, (1 / 2 : ℝ) ≤ cf w := fun w => by
        dsimp only [cf]; split_ifs with huw
        · have : ((E.outNbrs w).card : ℝ) ≤ 2 := by exact_mod_cast hmaxE w
          rw [hdu2]; push_cast; linarith
        · norm_num
      have hcard_pair : ({v1, v2} : Finset (Fin n)).card = 2 := Finset.card_pair h12
      rw [hcard_pair]; push_cast
      by_cases harc : E.adj v1 v2 = true ∨ E.adj v2 v1 = true
      · have hcase : ∀ a b : Fin n, a ≠ b → E.adj u a = true → E.adj u b = true → E.adj a b = true →
            ({a, b} : Finset (Fin n)) = {v1, v2} →
            (2 : ℝ) ≤ ∑ w ∈ ({v1, v2} : Finset (Fin n)) ∪ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, cf w := by
          intro a b hab hua hub hab_e hset
          rw [← hset]
          have hb_in2 : 2 ≤ (E.outNbrs b).card := by
            rw [heulE b]
            have hsub2 : ({u, a} : Finset (Fin n)) ⊆ E.inNbrs b := fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | h2
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hub⟩
              · rw [Finset.mem_singleton.mp h2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab_e⟩
            have hua_ne : u ≠ a := fun h => by subst h; rw [E.irrefl] at hua; cases hua
            exact (Finset.card_pair hua_ne) ▸ Finset.card_le_card hsub2
          have hdj : Disjoint ({a, b} : Finset (Fin n)) (E.outNbrs b) := Finset.disjoint_left.mpr fun w h1 h2 => by
            have hbw := (Finset.mem_filter.mp h2).2
            rcases Finset.mem_insert.mp h1 with rfl | h1'
            · rw [E.antisymm w b hab_e] at hbw; cases hbw
            · rw [Finset.mem_singleton.mp h1', E.irrefl] at hbw; cases hbw
          have hsub : ({a, b} : Finset (Fin n)) ∪ E.outNbrs b ⊆
              ({a, b} : Finset (Fin n)) ∪ ({a, b} : Finset (Fin n)).biUnion E.outNbrs :=
            Finset.union_subset_union Subset.rfl fun w hw => Finset.mem_biUnion.mpr ⟨b, by simp, hw⟩
          have hc : 4 ≤ ({a, b} ∪ E.outNbrs b).card := by
            rw [Finset.card_union_of_disjoint hdj, Finset.card_pair hab]; omega
          calc (2 : ℝ) ≤ (({a, b} ∪ E.outNbrs b).card : ℝ) * (1 / 2) := by
                  have : (4 : ℝ) ≤ (({a, b} ∪ E.outNbrs b).card : ℝ) := by exact_mod_cast hc
                  linarith
            _ = ∑ _w ∈ {a, b} ∪ E.outNbrs b, (1 / 2 : ℝ) := by simp
            _ ≤ ∑ w ∈ {a, b} ∪ E.outNbrs b, cf w := Finset.sum_le_sum fun w _ => hge_half w
            _ ≤ ∑ w ∈ {a, b} ∪ ({a, b} : Finset (Fin n)).biUnion E.outNbrs, cf w :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => hcf_nn w
        rcases harc with h | h
        · exact hcase v1 v2 h12 hu1 hu2 h rfl
        · exact hcase v2 v1 h12.symm hu2 hu1 h (Finset.pair_comm v2 v1)
      · push Not at harc
        have hdj : Disjoint ({v1, v2} : Finset (Fin n)) (({v1, v2} : Finset (Fin n)).biUnion E.outNbrs) :=
          Finset.disjoint_left.mpr fun w h1 h2 => by
            obtain ⟨a, ha, haw⟩ := Finset.mem_biUnion.mp h2
            have haw' := (Finset.mem_filter.mp haw).2
            rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
              rcases Finset.mem_insert.mp ha with rfl | ha'
            · rw [E.irrefl] at haw'; cases haw'
            · rw [Finset.mem_singleton.mp ha'] at haw'; exact harc.2 haw'
            · rw [Finset.mem_singleton.mp h1'] at haw'; exact harc.1 haw'
            · rw [Finset.mem_singleton.mp h1', Finset.mem_singleton.mp ha', E.irrefl] at haw'; cases haw'
        rw [Finset.sum_union hdj, Finset.sum_pair h12]
        by_cases hbig : 2 ≤ (E.outNbrs v1).card ∨ 2 ≤ (E.outNbrs v2).card
        · have hbi_card : 2 ≤ (({v1, v2} : Finset (Fin n)).biUnion E.outNbrs).card := by
            rcases hbig with h1 | h2
            · exact h1.trans (Finset.card_le_card fun w hw => Finset.mem_biUnion.mpr ⟨v1, by simp, hw⟩)
            · exact h2.trans (Finset.card_le_card fun w hw => Finset.mem_biUnion.mpr ⟨v2, by simp, hw⟩)
          have hbi_ge : (1 : ℝ) ≤ ∑ w ∈ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, cf w := by
            calc (1 : ℝ) ≤ (({v1, v2} : Finset (Fin n)).biUnion E.outNbrs).card * (1 / 2) := by
                    have : (2 : ℝ) ≤ (({v1, v2} : Finset (Fin n)).biUnion E.outNbrs).card := by exact_mod_cast hbi_card
                    linarith
              _ = ∑ _w ∈ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, (1 / 2 : ℝ) := by simp
              _ ≤ _ := Finset.sum_le_sum fun w _ => hge_half w
          change (2 : ℝ) ≤ cf v1 + cf v2 + ∑ w ∈ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, cf w
          linarith [hge_half v1, hge_half v2]
        · push Not at hbig
          have hd1_eq : (E.outNbrs v1).card = 1 := by omega
          have hd2_eq : (E.outNbrs v2).card = 1 := by omega
          have hbi_ne : (({v1, v2} : Finset (Fin n)).biUnion E.outNbrs).Nonempty :=
            (Finset.card_pos.mp (by omega : 0 < (E.outNbrs v1).card)).mono
              (fun w hw => Finset.mem_biUnion.mpr ⟨v1, by simp, hw⟩)
          obtain ⟨w0, hw0⟩ := hbi_ne
          have hbi_ge : (1 / 2 : ℝ) ≤ ∑ w ∈ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, cf w :=
            (hge_half w0).trans (Finset.single_le_sum (fun w _ => hcf_nn w) hw0)
          have hc1 : cf v1 = 3 / 4 := by dsimp only [cf]; rw [ite_eq_left hu1, hdu2, hd1_eq]; norm_num
          have hc2 : cf v2 = 3 / 4 := by dsimp only [cf]; rw [ite_eq_left hu2, hdu2, hd2_eq]; norm_num
          change (2 : ℝ) ≤ cf v1 + cf v2 + ∑ w ∈ ({v1, v2} : Finset (Fin n)).biUnion E.outNbrs, cf w
          linarith
  have hnn : ∀ p ∈ twoBallSet D, 0 ≤ cP p ∧ 0 ≤ cQ p ∧ cP p + cQ p ≤ 1 := fun p _ => by
    have hbd : 0 ≤ cP p ∧ cP p ≤ 1 := by
      dsimp only [cP]; split_ifs with h
      · have h1 : 1 ≤ (D.outNbrs p.1).card := Finset.card_pos.mpr ⟨p.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have h2 : 1 ≤ (D.outNbrs p.2).card := by
          rw [heul p.2]; exact Finset.card_pos.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
        have h3 := hmax p.1; have h4 := hmax p.2
        have h1R : (1 : ℝ) ≤ (D.outNbrs p.1).card := by exact_mod_cast h1
        have h2R : (1 : ℝ) ≤ (D.outNbrs p.2).card := by exact_mod_cast h2
        have h3R : ((D.outNbrs p.1).card : ℝ) ≤ 2 := by exact_mod_cast h3
        have h4R : ((D.outNbrs p.2).card : ℝ) ≤ 2 := by exact_mod_cast h4
        constructor <;> linarith
      · norm_num
    exact ⟨hbd.1, by dsimp only [cQ]; linarith, by dsimp only [cQ]; linarith⟩
  refine bHall_of_capacity_split D cP cQ hnn (hrow_aux D heul hmax) fun w B hB => ?_
  have hrev_eul : D.rev.IsEulerian := fun v => by
    rw [OrientedDigraph.rev_outNbrs, OrientedDigraph.rev_inNbrs, heul v]
  have hrev_max : ∀ v, (D.rev.outNbrs v).card ≤ 2 := fun v => by
    rw [OrientedDigraph.rev_outNbrs, ← heul v]; exact hmax v
  have h := hrow_aux D.rev hrev_eul hrev_max w B (by simpa [OrientedDigraph.rev_outNbrs] using hB)
  simp only [OrientedDigraph.rev_outNbrs] at h
  refine h.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
  dsimp only [cQ, cP, OrientedDigraph.rev]
  rw [← heul w, ← heul u]
  by_cases ha : D.adj u w = true <;> simp [ha] <;> ring

/-- **`Theorem S1-4(b)` (All `d`-Regular `QFree(d - 1)` Digraphs Satisfy `BHallHolds`, `d ≥ 3`):** -/
theorem dRegular_qfree_pred_bHall {n d : ℕ} (hd : 3 ≤ d) (D : OrientedDigraph n)
    (hfree : ¬D.hasDirectedCycleLe (d - 1)) (hreg : D.DoublyRegular d) :
    BHallHolds D := by
  let d2p : OrientedDigraph n → Fin n → ℕ := fun E u =>
    (Finset.univ.filter fun w => E.cumBall 2 u w = true ∧ E.adj u w = false).card
  let Sneg : OrientedDigraph n → Finset (Fin n) := fun E => Finset.univ.filter fun u => d2p E u ≤ d - 1
  -- Structural lemma: if `u ∈ Sneg E` on `d`-regular `QFree(d - 1)`, then `|Y u| = d - 1`
  -- and EVERY `v ∈ O_E(u)` has `d2p E.rev v ≥ d + 1` (hence `v ∉ Sneg E.rev`)!
  have hstruct : ∀ (E : OrientedDigraph n), ¬E.hasDirectedCycleLe (d - 1) → E.DoublyRegular d →
      ∀ u ∈ Sneg E, d2p E u = d - 1 ∧ ∀ v ∈ E.outNbrs u, d + 1 ≤ d2p E.rev v := by
    intro E hEf hEr u hu
    have hdu2 : d2p E u ≤ d - 1 := (Finset.mem_filter.mp hu).2
    let H := E.outNbrs u
    let Y := Finset.univ.filter fun w => E.cumBall 2 u w = true ∧ E.adj u w = false
    have hH_card : H.card = d := hEr.1 u
    have hO_out_pos : ∀ v ∈ H, ∃ w ∈ H, E.adj v w = true := fun v hv => by
      by_contra hno; push Not at hno
      have hsub : E.outNbrs v ⊆ Y := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (E.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨v, (Finset.mem_filter.mp hv).2, w, (Finset.mem_filter.mp hw).2, rfl⟩),
          by by_contra h; exact hno w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h⟩) (Finset.mem_filter.mp hw).2⟩
      have hc := Finset.card_le_card hsub
      rw [show (E.outNbrs v).card = d from hEr.1 v] at hc
      change Y.card ≤ d - 1 at hdu2; omega
    have hH_ne : H.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨k, hk1, hk_le, f, hfinj, hfH, hfc, _⟩ := s20_shortest_cycle_in_set E H hH_ne hO_out_pos
    have hk_eq : k = d := by
      by_contra hne
      exact hEf ⟨k, hk1, by omega, f ⟨0, by omega⟩, by
        have hw := s20_walk_len_eq_card_mod (by omega) E f hfc k ⟨0, by omega⟩
        simpa [Nat.mod_self] using hw⟩
    subst k
    have hH_eq : H = Finset.univ.image f := (Finset.eq_of_subset_of_card_le
      (fun x hx => let ⟨i, _, hi⟩ := Finset.mem_image.mp hx; hi ▸ hfH i)
      (by rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin, hH_card])).symm
    let idx : ℕ → Fin d := fun t => ⟨t % d, Nat.mod_lt _ (by omega)⟩
    have hmod_add : ∀ a b : ℕ, ((a % d) + b) % d = (a + b) % d := fun a b => by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have huniq_out : ∀ i j : Fin d, E.adj (f i) (f j) = true → j = idx (i.val + 1) := by
      intro i j hij; by_contra hne
      have hi := i.isLt; have hj := j.isLt
      have hne0 : (j.val + d - i.val) % d ≠ 0 := fun h0 => by
        have := (s20_mod_diff_zero_iff d i.val j.val (by omega) hi hj).mp h0
        have heq : i = j := Fin.ext this; subst heq; rw [E.irrefl] at hij; cases hij
      have hne1 : (j.val + d - i.val) % d ≠ 1 := fun h1 =>
        hne (Fin.ext ((s20_mod_diff_eq_iff d i.val j.val 1 (by omega) hi hj (by omega)).mp h1))
      have hpos_i : 0 < (i.val + d - j.val) % d := by
        by_contra h0
        have := (s20_mod_diff_zero_iff d j.val i.val (by omega) hj hi).mp (by omega)
        have heq : i = j := Fin.ext this.symm; subst heq; rw [E.irrefl] at hij; cases hij
      have hlt1 := Nat.mod_lt (j.val + d - i.val) (show 0 < d by omega)
      have hlt2 := Nat.mod_lt (i.val + d - j.val) (show 0 < d by omega)
      have hsum_eq : (j.val + d - i.val) % d + (i.val + d - j.val) % d = d := by
        have hsum : ((j.val + d - i.val) % d + (i.val + d - j.val) % d) % d = 0 := by
          rw [Nat.add_mod_mod, Nat.mod_add_mod]
          by_cases h1 : i.val ≤ j.val
          · rw [show j.val + d - i.val = (j.val - i.val) + d by omega,
              show (j.val - i.val) + d + (i.val + d - j.val) = 2 * d by omega,
              show 2 * d = 0 + d * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
          · rw [show i.val + d - j.val = (i.val - j.val) + d by omega,
              show j.val + d - i.val + ((i.val - j.val) + d) = 2 * d by omega,
              show 2 * d = 0 + d * 2 by ring, Nat.add_mul_mod_self_left, Nat.zero_mod]
        by_cases hlt : (j.val + d - i.val) % d + (i.val + d - j.val) % d < d
        · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
        · rw [show (j.val + d - i.val) % d + (i.val + d - j.val) % d =
            ((j.val + d - i.val) % d + (i.val + d - j.val) % d - d) + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsum; omega
      have hw := s20_walk_len_eq_card_mod (by omega) E f hfc ((i.val + d - j.val) % d) j
      have hw' : E.hasWalk ((i.val + d - j.val) % d) (f j) (f i) := by
        convert hw using 2; exact Fin.ext (s20_mod_step_eq d i.val j.val (by omega) hi hj).symm
      exact hEf ⟨1 + (i.val + d - j.val) % d, by omega, by omega, f i,
        E.hasWalk_trans ⟨f j, hij, rfl⟩ hw'⟩
    have hOext_sub : ∀ i : Fin d, (E.outNbrs (f i)).erase (f (idx (i.val + 1))) ⊆ Y := fun i w hw => by
      obtain ⟨hw_ne, hwO⟩ := Finset.mem_erase.mp hw
      have hiw := (Finset.mem_filter.mp hwO).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (E.cumBall_two_eq_true_iff u w).mpr (Or.inr ⟨f i, (Finset.mem_filter.mp (hfH i)).2, w, hiw, rfl⟩), ?_⟩
      by_contra h
      have hm : w ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Bool.eq_true_of_not_eq_false h⟩
      rw [hH_eq] at hm; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
      exact hw_ne (congrArg f (huniq_out i j hiw))
    have hOext_card : ∀ i : Fin d, ((E.outNbrs (f i)).erase (f (idx (i.val + 1)))).card = d - 1 := fun i => by
      have hmem : f (idx (i.val + 1)) ∈ E.outNbrs (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfc i⟩
      rw [Finset.card_erase_of_mem hmem, show (E.outNbrs (f i)).card = d from hEr.1 (f i)]
    have hY_card : Y.card = d - 1 := by
      have h1 := Finset.card_le_card (hOext_sub ⟨0, by omega⟩)
      rw [hOext_card] at h1; change Y.card ≤ d - 1 at hdu2; omega
    have hOext_eq : ∀ i : Fin d, (E.outNbrs (f i)).erase (f (idx (i.val + 1))) = Y := fun i =>
      Finset.eq_of_subset_of_card_le (hOext_sub i) (by rw [hOext_card i, hY_card])
    refine ⟨hY_card, fun v hv => ?_⟩
    change v ∈ H at hv; rw [hH_eq] at hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    let p1 : Fin d := idx (i.val + (d - 1))
    let p2 : Fin d := idx (i.val + (d - 2))
    have hp1_adj : E.adj (f p1) (f i) = true := by
      have hc := hfc p1
      have heq : (⟨(p1.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = i := Fin.ext (by
        dsimp only [p1, idx]; rw [hmod_add, show i.val + (d - 1) + 1 = i.val + d by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
      rwa [heq] at hc
    have hp2_adj : E.adj (f p2) (f p1) = true := by
      have hc := hfc p2
      have heq : (⟨(p2.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = p1 := Fin.ext (by
        dsimp only [p2, p1, idx]; rw [hmod_add, show i.val + (d - 2) + 1 = i.val + (d - 1) by omega])
      rwa [heq] at hc
    let X := (E.inNbrs (f i)).erase (f p1)
    have hX_card : X.card = d - 1 := by
      have hmem : f p1 ∈ E.inNbrs (f i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1_adj⟩
      change ((E.inNbrs (f i)).erase (f p1)).card = d - 1
      rw [Finset.card_erase_of_mem hmem, show (E.inNbrs (f i)).card = d from hEr.2 (f i)]
    obtain ⟨zStar, hzX, hsrc⟩ := s20_has_source_of_qfree E hEf X
      (Finset.card_pos.mp (by omega)) (by omega)
    have hz_ne_p1 : zStar ≠ f p1 := (Finset.mem_erase.mp hzX).1
    have hz_i : E.adj zStar (f i) = true := (Finset.mem_filter.mp (Finset.mem_erase.mp hzX).2).2
    have hz_not_Y : zStar ∉ Y := fun hzY => by
      rw [← hOext_eq i] at hzY
      have := (Finset.mem_filter.mp (Finset.mem_erase.mp hzY).2).2
      rw [E.antisymm _ _ this] at hz_i; cases hz_i
    have hz_ne_fi : zStar ≠ f i := fun heq => by subst heq; rw [E.irrefl] at hz_i; cases hz_i
    have hIz_sub : E.inNbrs zStar ⊆
        Finset.univ.filter (fun w => E.rev.cumBall 2 (f i) w = true ∧ E.rev.adj (f i) w = false) := fun w hw => by
      have hwz := (Finset.mem_filter.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (E.rev.cumBall_two_eq_true_iff (f i) w).mpr (Or.inr ⟨zStar, hz_i, w, hwz, rfl⟩), ?_⟩
      by_contra htrue; have hwi := Bool.eq_true_of_not_eq_false htrue
      by_cases hwp : w = f p1
      · subst hwp
        have hstep_eq : idx (p1.val + 1) = i := Fin.ext (by
          dsimp only [p1, idx]; rw [hmod_add, show i.val + (d - 1) + 1 = i.val + d by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
        have hzY : zStar ∈ Y := by
          rw [← hOext_eq p1]
          exact Finset.mem_erase.mpr ⟨hstep_eq.symm ▸ hz_ne_fi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwz⟩⟩
        exact hz_not_Y hzY
      · have := hsrc w (Finset.mem_erase.mpr ⟨hwp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩⟩)
        rw [hwz] at this; cases this
    have hp2_mem : f p2 ∈
        Finset.univ.filter (fun w => E.rev.cumBall 2 (f i) w = true ∧ E.rev.adj (f i) w = false) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (E.rev.cumBall_two_eq_true_iff (f i) (f p2)).mpr (Or.inr ⟨f p1, hp1_adj, f p2, hp2_adj, rfl⟩), ?_⟩
      by_contra htrue
      have hidx_eq := huniq_out p2 i (Bool.eq_true_of_not_eq_false htrue)
      have h' := congrArg (fun z => (z + d - i.val) % d) (congrArg Fin.val hidx_eq)
      have h0' := (s20_mod_diff_eq_iff d i.val i.val 0 (by omega) i.isLt i.isLt (by omega)).mpr
        (by simp [Nat.mod_eq_of_lt i.isLt])
      have h1' : (idx (p2.val + 1)).val = (i.val + (d - 1)) % d := by
        dsimp only [p2, idx]; rw [hmod_add, show i.val + (d - 2) + 1 = i.val + (d - 1) by omega]
      rw [h0', h1', (s20_mod_diff_eq_iff d i.val ((i.val + (d - 1)) % d) (d - 1) (by omega) i.isLt
        (Nat.mod_lt _ (by omega)) (by omega)).mpr rfl] at h'; omega
    have hp2_not_Iz : f p2 ∉ E.inNbrs zStar := fun hm => by
      have hstep_eq : idx (p2.val + 1) = p1 := Fin.ext (by
        dsimp only [p2, p1, idx]; rw [hmod_add, show i.val + (d - 2) + 1 = i.val + (d - 1) by omega])
      have hzY : zStar ∈ Y := by
        rw [← hOext_eq p2]
        exact Finset.mem_erase.mpr ⟨hstep_eq.symm ▸ hz_ne_p1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hm).2⟩⟩
      exact hz_not_Y hzY
    have hc := Finset.card_le_card (Finset.insert_subset hp2_mem hIz_sub)
    rw [Finset.card_insert_of_notMem hp2_not_Iz, show (E.inNbrs zStar).card = d from hEr.2 zStar] at hc; exact hc
  let cP : Fin n × Fin n → ℝ := fun p =>
    1 / 2 + if D.adj p.1 p.2 = true then
      ((if p.1 ∈ Sneg D then (1 : ℝ) else 0) - (if p.2 ∈ Sneg D.rev then (1 : ℝ) else 0)) / (2 * (d : ℝ))
    else 0
  let cQ : Fin n × Fin n → ℝ := fun p => 1 - cP p
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hrow_aux : ∀ (E : OrientedDigraph n), ¬E.hasDirectedCycleLe (d - 1) → E.DoublyRegular d →
      ∀ u : Fin n, ∀ A : Finset (Fin n), A ⊆ E.outNbrs u →
      (A.card : ℝ) ≤ ∑ w ∈ A ∪ A.biUnion E.outNbrs,
        (1 / 2 + if E.adj u w = true then
          ((if u ∈ Sneg E then (1 : ℝ) else 0) - (if w ∈ Sneg E.rev then (1 : ℝ) else 0)) / (2 * (d : ℝ))
        else 0) := by
    intro E hEf hEr u A hA
    let cf : Fin n → ℝ := fun w =>
      1 / 2 + if E.adj u w = true then
        ((if u ∈ Sneg E then (1 : ℝ) else 0) - (if w ∈ Sneg E.rev then (1 : ℝ) else 0)) / (2 * (d : ℝ))
      else 0
    have hcf_ge : ∀ w : Fin n, 1 / 2 - 1 / (2 * (d : ℝ)) ≤ cf w := fun w => by
      dsimp only [cf]
      have hpos : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
      have hinv : (↑d : ℝ)⁻¹ * (1 / 2) = 1 / (2 * (d : ℝ)) := by ring
      have hneg : (-1 : ℝ) / (2 * (d : ℝ)) = -(1 / (2 * (d : ℝ))) := neg_div _ _
      by_cases h : E.adj u w = true
      · rw [ite_eq_left h]
        by_cases hu : u ∈ Sneg E <;> by_cases hw : w ∈ Sneg E.rev <;> simp [hu, hw] <;> linarith
      · rw [ite_eq_right h]; linarith
    have hcf_nn : ∀ w : Fin n, 0 ≤ cf w := fun w => by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
      have : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      linarith [hcf_ge w]
    have hcf_ge_loss : ∀ w : Fin n, (1 / 2 : ℝ) - (if E.adj u w = true then 1 / (2 * (d : ℝ)) else 0) ≤ cf w := fun w => by
      dsimp only [cf]
      have hpos : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
      have hinv : (↑d : ℝ)⁻¹ * (1 / 2) = 1 / (2 * (d : ℝ)) := by ring
      have hneg : (-1 : ℝ) / (2 * (d : ℝ)) = -(1 / (2 * (d : ℝ))) := neg_div _ _
      by_cases h : E.adj u w = true
      · rw [ite_eq_left h, ite_eq_left h]
        by_cases hu : u ∈ Sneg E <;> by_cases hw : w ∈ Sneg E.rev <;> simp [hu, hw] <;> linarith
      · rw [ite_eq_right h, ite_eq_right h]; linarith
    have hsum_ge_card : ∀ (U : Finset (Fin n)), (U.card : ℝ) / 2 - 1 / 2 ≤ ∑ w ∈ U, cf w := fun U => by
      have h1 : ∑ w ∈ U, ((1 / 2 : ℝ) - (if E.adj u w = true then 1 / (2 * (d : ℝ)) else 0)) ≤ ∑ w ∈ U, cf w :=
        Finset.sum_le_sum fun w _ => hcf_ge_loss w
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul] at h1
      have hfle : (U.filter fun w => E.adj u w = true).card ≤ d := by
        rw [← hEr.1 u]; exact Finset.card_le_card fun w hw => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩
      have hfleR : ((U.filter fun w => E.adj u w = true).card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hfle
      have hterm : ((U.filter fun w => E.adj u w = true).card : ℝ) * (1 / (2 * (d : ℝ))) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_right hfleR (show 0 ≤ 1 / (2 * (d : ℝ)) by positivity)
        have hsimp : (d : ℝ) * (1 / (2 * (d : ℝ))) = 1 / 2 := by field_simp [hdR_pos.ne']
        linarith
      linarith
    by_cases hAe : A = ∅
    · subst hAe; simp only [Finset.card_empty, Nat.cast_zero]; exact Finset.sum_nonneg fun w _ => hcf_nn w
    have hA_le_d : A.card ≤ d := (Finset.card_le_card hA).trans_eq (hEr.1 u)
    by_cases hlt : A.card ≤ d - 1
    · obtain ⟨vStar, hvA, hvsink⟩ := s20_has_sink_of_qfree E hEf A (Finset.nonempty_iff_ne_empty.mpr hAe) hlt
      have hdj : Disjoint A (E.outNbrs vStar) := Finset.disjoint_left.mpr fun w h1 h2 => by
        have := hvsink w h1; rw [(Finset.mem_filter.mp h2).2] at this; cases this
      have hsub : A ∪ E.outNbrs vStar ⊆ A ∪ A.biUnion E.outNbrs :=
        Finset.union_subset_union Subset.rfl fun w hw => Finset.mem_biUnion.mpr ⟨vStar, hvA, hw⟩
      have hU_ge : 2 * A.card + 1 ≤ (A ∪ A.biUnion E.outNbrs).card := by
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdj, show (E.outNbrs vStar).card = d from hEr.1 vStar] at hc; omega
      have hUR : 2 * (A.card : ℝ) + 1 ≤ ((A ∪ A.biUnion E.outNbrs).card : ℝ) := by exact_mod_cast hU_ge
      linarith [hsum_ge_card (A ∪ A.biUnion E.outNbrs)]
    · have hA_eq : A = E.outNbrs u := Finset.eq_of_subset_of_card_le hA
        (by rw [show (E.outNbrs u).card = d from hEr.1 u]; omega)
      subst hA_eq
      let Y := Finset.univ.filter fun w => E.cumBall 2 u w = true ∧ E.adj u w = false
      have hU_eq : E.outNbrs u ∪ (E.outNbrs u).biUnion E.outNbrs = E.outNbrs u ∪ Y := by
        ext w; simp only [Finset.mem_union, Finset.mem_biUnion, OrientedDigraph.outNbrs, Y,
          Finset.mem_filter, Finset.mem_univ, true_and, E.cumBall_two_eq_true_iff]
        constructor
        · rintro (huw | ⟨v, huv, hvw⟩); exact Or.inl huw
          by_cases h : E.adj u w = true; exact Or.inl h
          exact Or.inr ⟨Or.inr ⟨v, huv, w, hvw, rfl⟩, Bool.eq_false_iff.mpr h⟩
        · rintro (huw | ⟨huw | ⟨v, huv, w', hvw, rfl⟩, hnot⟩)
          · exact Or.inl huw
          · rw [huw] at hnot; cases hnot
          · exact Or.inr ⟨v, huv, hvw⟩
      have hdj : Disjoint (E.outNbrs u) Y := Finset.disjoint_left.mpr fun w h1 h2 => by
        have h2' := (Finset.mem_filter.mp h2).2.2
        rw [(Finset.mem_filter.mp h1).2] at h2'; cases h2'
      change ((E.outNbrs u).card : ℝ) ≤ ∑ w ∈ E.outNbrs u ∪ (E.outNbrs u).biUnion E.outNbrs, cf w
      rw [hU_eq, Finset.sum_union hdj, show (E.outNbrs u).card = d from hEr.1 u]
      have hY_sum : ∑ w ∈ Y, cf w = (Y.card : ℝ) / 2 := by
        rw [Finset.sum_congr rfl fun w hw => show cf w = 1 / 2 by simp [cf, (Finset.mem_filter.mp hw).2.2],
          Finset.sum_const, nsmul_eq_mul]; ring
      rw [hY_sum]
      by_cases huN : u ∈ Sneg E
      · obtain ⟨hYc, hall_not⟩ := hstruct E hEf hEr u huN
        have hO_sum : ∑ w ∈ E.outNbrs u, cf w = (d : ℝ) / 2 + 1 / 2 := by
          rw [Finset.sum_congr rfl fun w hw => show cf w = 1 / 2 + 1 / (2 * (d : ℝ)) by
            have hwn : w ∉ Sneg E.rev := fun h => by
              have := (Finset.mem_filter.mp h).2; have := hall_not w hw; omega
            simp [cf, (Finset.mem_filter.mp hw).2, huN, hwn],
            Finset.sum_const, nsmul_eq_mul, show (E.outNbrs u).card = d from hEr.1 u]
          field_simp [hdR_pos.ne']
        have hYc' : Y.card = d - 1 := hYc
        rw [hO_sum, hYc', Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; linarith
      · by_cases hexN : ∃ w0 ∈ E.outNbrs u, w0 ∈ Sneg E.rev
        · obtain ⟨w0, hw0O, hw0N⟩ := hexN
          have hrr : E.rev.rev = E := by cases E; rfl
          have hdu_ge : d + 1 ≤ d2p E u := by
            have h := (hstruct E.rev (E.rev_not_hasDirectedCycleLe hEf)
              ⟨fun v => show (E.rev.outNbrs v).card = d by rw [E.rev_outNbrs]; exact hEr.2 v,
               fun v => show (E.rev.inNbrs v).card = d by rw [E.rev_inNbrs]; exact hEr.1 v⟩
              w0 hw0N).2 u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hw0O).2⟩)
            rwa [hrr] at h
          have hU_ge : 2 * d + 1 ≤ (E.outNbrs u ∪ Y).card := by
            rw [Finset.card_union_of_disjoint hdj, show (E.outNbrs u).card = d from hEr.1 u]
            change d + 1 ≤ Y.card at hdu_ge; omega
          have hUR : 2 * (d : ℝ) + 1 ≤ ((E.outNbrs u ∪ Y).card : ℝ) := by exact_mod_cast hU_ge
          rw [← hY_sum, ← Finset.sum_union hdj]; linarith [hsum_ge_card (E.outNbrs u ∪ Y)]
        · push Not at hexN
          have hO_sum : ∑ w ∈ E.outNbrs u, cf w = (d : ℝ) / 2 := by
            rw [Finset.sum_congr rfl fun w hw => show cf w = 1 / 2 by
              simp [cf, (Finset.mem_filter.mp hw).2, huN, hexN w hw],
              Finset.sum_const, nsmul_eq_mul, show (E.outNbrs u).card = d from hEr.1 u]; ring
          have hY_ge : d ≤ Y.card := by
            have hnot : ¬(Y.card ≤ d - 1) := fun h => huN (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            omega
          have hYR : (d : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast hY_ge
          rw [hO_sum]; linarith
  have hnn : ∀ p ∈ twoBallSet D, 0 ≤ cP p ∧ 0 ≤ cQ p ∧ cP p + cQ p ≤ 1 := fun p _ => by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    have hbd : 0 ≤ cP p ∧ cP p ≤ 1 := by
      dsimp only [cP]
      have h3 : 1 / (2 * (d : ℝ)) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h3p : 0 ≤ 1 / (2 * (d : ℝ)) := by positivity
      have hinv : (↑d : ℝ)⁻¹ * (1 / 2) = 1 / (2 * (d : ℝ)) := by ring
      have hneg : (-1 : ℝ) / (2 * (d : ℝ)) = -(1 / (2 * (d : ℝ))) := neg_div _ _
      by_cases h : D.adj p.1 p.2 = true
      · rw [ite_eq_left h]
        by_cases h1 : p.1 ∈ Sneg D <;> by_cases h2 : p.2 ∈ Sneg D.rev <;> simp [h1, h2] <;>
          (try constructor) <;> linarith
      · rw [ite_eq_right h]; norm_num
    exact ⟨hbd.1, by dsimp only [cQ]; linarith, by dsimp only [cQ]; linarith⟩
  refine bHall_of_capacity_split D cP cQ hnn (hrow_aux D hfree hreg) fun w B hB => ?_
  have hrev_reg : D.rev.DoublyRegular d :=
    ⟨fun v => show (D.rev.outNbrs v).card = d by rw [D.rev_outNbrs]; exact hreg.2 v,
     fun v => show (D.rev.inNbrs v).card = d by rw [D.rev_inNbrs]; exact hreg.1 v⟩
  have h := hrow_aux D.rev (D.rev_not_hasDirectedCycleLe hfree) hrev_reg w B
    (by simpa [OrientedDigraph.rev_outNbrs] using hB)
  have hbi : B ∪ B.biUnion D.rev.outNbrs = B ∪ B.biUnion D.inNbrs := rfl
  rw [hbi] at h
  have hrr : D.rev.rev = D := by cases D; rfl
  have hiff_u : ∀ u : Fin n, (u ∈ Sneg D.rev.rev) ↔ (u ∈ Sneg D) := fun u => by simp [Sneg, d2p, hrr]
  refine h.trans_eq (Finset.sum_congr rfl fun u _ => ?_)
  dsimp only [cQ, cP, OrientedDigraph.rev]
  by_cases ha : D.adj u w = true
  · have hdu := hiff_u u
    by_cases h1 : u ∈ Sneg D <;> by_cases h2 : w ∈ Sneg D.rev <;>
      simp [ha, hdu.mpr, hdu.mp, h1] <;> ring
  · simp [ha]; ring

/-- **`Theorem S1-6(1)` (Universal `L-DEL1` Arc-Deletion Monotonicity for `BMHall`):**
    Deleting an arc `(u0, v0)` with `d⁺(u0) > d⁻(u0)` and `d⁻(v0) > d⁺(v0)` preserves
    `BMHallHolds` backwards (`BMHallHolds (D - e) → BMHallHolds D`). -/
theorem bMHall_L_DEL1 {n : ℕ} (D : OrientedDigraph n)
    (u0 v0 : Fin n) (huv : D.adj u0 v0 = true)
    (hu : (D.inNbrs u0).card < (D.outNbrs u0).card)
    (hv : (D.outNbrs v0).card < (D.inNbrs v0).card)
    (hBM' : BMHallHolds (D.delArcs {(u0, v0)})) :
    BMHallHolds D := by
  let D' := D.delArcs {(u0, v0)}
  have hsub : ∀ a b, D'.adj a b = true → D.adj a b = true := fun a b h => (Bool.and_eq_true _ _ |>.mp h).1
  have huv_ne : u0 ≠ v0 := fun h => by subst h; rw [D.irrefl] at huv; cases huv
  have hmin_eq : ∀ w : Fin n,
      min (D'.outNbrs w).card (D'.inNbrs w).card = min (D.outNbrs w).card (D.inNbrs w).card := fun w => by
    by_cases hwu : w = u0
    · subst hwu
      have ho : D'.outNbrs w = (D.outNbrs w).erase v0 := by
        ext z; simp only [OrientedDigraph.outNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase, D', OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_singleton, Prod.mk.injEq, true_and]; exact and_comm
      have hi : D'.inNbrs w = D.inNbrs w := by ext z; simp [OrientedDigraph.inNbrs, D', OrientedDigraph.delArcs, huv_ne]
      have hmem : v0 ∈ D.outNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      rw [ho, hi, Finset.card_erase_of_mem hmem]; omega
    · by_cases hwv : w = v0
      · subst hwv
        have ho : D'.outNbrs w = D.outNbrs w := by ext z; simp [OrientedDigraph.outNbrs, D', OrientedDigraph.delArcs, Ne.symm huv_ne]
        have hi : D'.inNbrs w = (D.inNbrs w).erase u0 := by
          ext z; simp only [OrientedDigraph.inNbrs, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, D', OrientedDigraph.delArcs, Bool.and_eq_true, decide_eq_true_eq,
            Finset.mem_singleton, Prod.mk.injEq, and_true]; exact and_comm
        have hmem : u0 ∈ D.inNbrs w := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        rw [ho, hi, Finset.card_erase_of_mem hmem]; omega
      · have ho : D'.outNbrs w = D.outNbrs w := by ext z; simp [OrientedDigraph.outNbrs, D', OrientedDigraph.delArcs, hwu]
        have hi : D'.inNbrs w = D.inNbrs w := by ext z; simp [OrientedDigraph.inNbrs, D', OrientedDigraph.delArcs, hwv]
        rw [ho, hi]
  obtain ⟨SP, SQ, φP, φQ, hSP, hSQ, hSPc, hSQc, hφPs, hφQs, hφPi, hφQi, hdisj⟩ :=
    (bMHallHolds_iff_hasBMHallMatching D').mp hBM'
  refine (bMHallHolds_iff_hasBMHallMatching D).mpr
    ⟨SP, SQ, φP, φQ,
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub e.1 e.2 (Finset.mem_filter.mp (hSP he)).2⟩,
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub e.1 e.2 (Finset.mem_filter.mp (hSQ he)).2⟩,
      fun u => (hSPc u).trans (hmin_eq u),
      fun w => (hSQc w).trans (hmin_eq w),
      fun e he => let ⟨h1, h2⟩ := hφPs e he; ⟨h1, h2.imp id (hsub _ _)⟩,
      fun e he => let ⟨h1, h2⟩ := hφQs e he; ⟨h1, h2.imp id (hsub _ _)⟩,
      hφPi, hφQi, hdisj⟩

end DATG.Capstone

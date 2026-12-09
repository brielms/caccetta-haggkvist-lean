import Mathlib.Tactic
import LeanCH.BR.CH.Conjecture
import OAI.Combinatorics.SecondNeighborhood.Main
import checkpoints.breakthroughs_20261207.FullCHDirectWiring
import checkpoints.breakthroughs_20261207.AllQRkSeymour
import checkpoints.breakthroughs_20261207.SubSPNTowerClosure
import checkpoints.breakthroughs_20261207.DegCH3Closure

/-! # All-`r` Non-Regular Literal `CH(3)` Bound (`3 n ≥ 8 r + 5`) & Zero-Casework `CH(3, r ≤ 4)`

Proves the unconditional all-`r` non-regular `CH(3)` master polynomial via OAI Seymour Peeling
(`OAI.SeymourSecondNeighborhood.exists_goodVertex`) + 5-set arc inclusion–exclusion on transitive
triangles, wired directly to literal `CH.Digraph` / `CH.HasDirectedCycleAtMost G n 3`:

1. **Lemma 1 (`arc_inclusion_exclusion_triangles`):**
   For any 3-free `r`-out-regular digraph on `n` vertices, counting transitive triangles `T` via
   5-set inclusion–exclusion on each arc `u → v` gives `3 T ≥ (4 r - n) r n`.
2. **Lemma 2 (`seymour_peeling_nonedges`):**
   By induction on `k` using `OAI.SeymourSecondNeighborhood.exists_goodVertex`, EVERY 3-free
   digraph `H` with `∀ u, k ≤ d⁺(u)` has at least `k * (k + 1) / 2` unordered non-edges
   (i.e. `2 * E(H) + k * (k + 1) ≤ |H| * (|H| - 1)`).
3. **Master Theorem (`ch3_nonregular_oai_seymour_poly`):**
   For EVERY loopless `CH.Digraph` on `n ≤ 3 r` vertices (`r ≥ 1`) with `MinOutdegreeAtLeast G n r`
   and `¬ HasDirectedCycleAtMost G n 3`:
     `32 r^2 - 20 r n + 3 n^2 + 30 r - 9 n + 6 ≤ 0`!
4. **Immediate 1-Line Corollaries:**
   - **`ch3_literal_nonregular_3n_ge_8r_plus_4`**: `3 n ≤ 8 r + 3 → HasDirectedCycleAtMost G n 3` (ALL `r ≥ 1`).
   - **`ch3_literal_nonregular_3n_ge_8r_plus_5`**: `3 n ≤ 8 r + 4 → HasDirectedCycleAtMost G n 3` (ALL `r ≥ 2`).
   - **`ch3_literal_r_le_4_zero_casework`**: FULL non-regular literal `CH(3, r)` for ALL `1 ≤ r ≤ 4`
     (`n ≤ 3 r → HasDirectedCycleAtMost G n 3`) with ZERO casework!
-/

set_option autoImplicit false

namespace LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds

open scoped BigOperators
open Finset
open LeanCH.Breakthroughs20261207.RegularAvgSecondNbhd (outN inN mem_outN mem_inN)
open LeanCH.Breakthroughs20261207.GlobalNonlinearLoopedClosure (matVec)
open LeanCH.Breakthroughs20261207.GlobalLoopedTowerClosure (hasWalk IsQFree)
open LeanCH.Breakthroughs20261207.FullCHDirectWiring
  (chAdj ch_noCycle_to_isQFree ch_minOutdeg_to_finset_card)
open LeanCH.Breakthroughs20261207.AllQRkSeymour (isQFree_subtype)
open LeanCH.Breakthroughs20261207.SubSPNTowerClosure (adjMat sum_matVec_adjMat)
open LeanCH.Breakthroughs20261207.DegCH3Closure (exists_outregular_subgraph)

noncomputable section

/-! ### Part 1: Lemma 2 — OAI Seymour Peeling Non-Edge Bound (`2 E(H) + k(k+1) ≤ |H|(|H|-1)`) -/

/-- **OAI Seymour Peeling Lemma (`2 * E(H) + k * (k + 1) ≤ |V| * (|V| - 1)`):**
For EVERY 3-free digraph `H` on `V` with `∀ u, k ≤ d⁺(u)`, iteratively peeling a Seymour
vertex `w` (`d⁺⁺(w) ≥ d⁺(w) ≥ k`, giving `≥ k` non-edges incident to `w` by 3-freeness!)
gives `2 * (∑ u, d⁺(u)) + k * (k + 1) ≤ |V| * (|V| - 1)`! -/
theorem seymour_peeling_nonedges :
    ∀ (k : ℕ) {V : Type*} [Fintype V] [DecidableEq V]
      (adj : V → V → Prop) [DecidableRel adj],
      IsQFree adj 3 → k ≤ Fintype.card V → (∀ u : V, k ≤ (outN adj u).card) →
      2 * (∑ u : V, (outN adj u).card) + k * (k + 1) ≤ Fintype.card V * (Fintype.card V - 1) := by
  intro k
  induction k with
  | zero =>
      intro V _ _ adj _ hfree _ _
      -- In any oriented graph, `d⁺(u) + d⁻(u) ≤ |V| - 1`, so `2 * E ≤ |V| * (|V| - 1)`.
      have hdeg : ∀ u : V, (outN adj u).card + (inN adj u).card ≤ Fintype.card V - 1 := by
        intro u
        have hdisj : Disjoint (outN adj u) (inN adj u) := by
          rw [Finset.disjoint_left]; intro v h1 h2
          exact hfree 2 (by omega) (by omega) u ⟨v, mem_outN.mp h1, ⟨u, mem_inN.mp h2, rfl⟩⟩
        have hsub : outN adj u ∪ inN adj u ⊆ Finset.univ.erase u := by
          intro v hv; rw [Finset.mem_erase]; refine ⟨?_, Finset.mem_univ v⟩
          intro heq; subst heq; rw [Finset.mem_union] at hv
          rcases hv with h1 | h2
          · exact hfree 1 (by omega) (by omega) v ⟨v, mem_outN.mp h1, rfl⟩
          · exact hfree 1 (by omega) (by omega) v ⟨v, mem_inN.mp h2, rfl⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ] at hc
        exact hc
      have hsum_eq : ∑ u : V, (inN adj u).card = ∑ u : V, (outN adj u).card := by
        have hr := sum_matVec_adjMat adj (fun _ => 1)
        have hmv : ∀ u : V, matVec (adjMat adj) (fun _ => 1) u = ((outN adj u).card : ℝ) := by
          intro u; dsimp [matVec, adjMat]; simp only [mul_one, Finset.sum_boole]
          have hset : Finset.univ.filter (fun v : V => adj u v) = outN adj u := by ext v; simp [mem_outN]
          rw [hset]
        simp_rw [hmv, mul_one] at hr
        have hcast : ((∑ u : V, (inN adj u).card : ℕ) : ℝ) = ((∑ u : V, (outN adj u).card : ℕ) : ℝ) := by
          push_cast; exact hr.symm
        exact_mod_cast hcast
      have htot := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun u _ => hdeg u)
      rw [Finset.sum_add_distrib, hsum_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at htot
      omega
  | succ k ih =>
      intro V _ _ adj _ hfree hk_le hout
      have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      have hori : OAI.SeymourSecondNeighborhood.IsOriented adj :=
        ⟨fun v h => hfree 1 (by omega) (by omega) v ⟨v, h, rfl⟩,
         fun huv hvu => hfree 2 (by omega) (by omega) _ ⟨_, huv, ⟨_, hvu, rfl⟩⟩⟩
      obtain ⟨w, hw⟩ := OAI.SeymourSecondNeighborhood.exists_goodVertex adj hori
      -- `w` has `d⁺(w) + d⁻(w) + d⁺⁺(w) ≤ |V| - 1` and `d⁺⁺(w) ≥ d⁺(w) ≥ k + 1`!
      let F := OAI.SeymourSecondNeighborhood.firstNeighbors adj w
      let S2 := OAI.SeymourSecondNeighborhood.secondNeighbors adj w
      let I := inN adj w
      have hFeq : F = outN adj w := by
        classical ext v; simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, outN]
      have hS2_ge : k + 1 ≤ S2.card := (by rw [hFeq]; exact hout w : k + 1 ≤ F.card).trans hw
      have hd_FS : Disjoint F S2 := by
        classical rw [Finset.disjoint_left]; intro v hvF hvS
        simp only [F, S2, OAI.SeymourSecondNeighborhood.firstNeighbors,
          OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvF hvS
        exact hvS.2.2.1 hvF.2
      have hd_FI : Disjoint F I := by
        classical rw [Finset.disjoint_left]; intro v hvF hvI
        simp only [F, OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter] at hvF
        exact hori.asymmetric hvF.2 (mem_inN.mp hvI)
      have hd_SI : Disjoint S2 I := by
        classical rw [Finset.disjoint_left]; intro v hvS hvI
        simp only [S2, OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvS
        obtain ⟨z, hwz, hzv⟩ := hvS.2.2.2
        exact hfree 3 (by omega) (by omega) w ⟨z, hwz, ⟨v, hzv, ⟨w, mem_inN.mp hvI, rfl⟩⟩⟩
      have hw_not : w ∉ F ∪ S2 ∪ I := by
        classical simp only [Finset.mem_union, not_or]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless w]
        · simp [S2, OAI.SeymourSecondNeighborhood.secondNeighbors]
        · intro h; exact hori.loopless w (mem_inN.mp h)
      have hdeg_w : (outN adj w).card + (inN adj w).card + (k + 1) ≤ Fintype.card V - 1 := by
        have hc := Finset.card_le_card (Finset.subset_univ (insert w (F ∪ S2 ∪ I)))
        rw [Finset.card_insert_of_notMem hw_not,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_FI, hd_SI⟩),
          Finset.card_union_of_disjoint hd_FS, Finset.card_univ, hFeq] at hc
        dsimp [I] at hc; omega
      -- Apply IH to `H' = D - w` on `S := univ.erase w`!
      let S : Finset V := Finset.univ.erase w
      let adjS : {x : V // x ∈ S} → {x : V // x ∈ S} → Prop := fun a b => adj a.1 b.1
      have hfreeS : IsQFree adjS 3 := isQFree_subtype hfree S
      have hdegS_eq : ∀ a : {x : V // x ∈ S},
          (outN adjS a).card + (if adj a.1 w then 1 else 0) = (outN adj a.1).card := by
        intro a
        have hbij : (outN adjS a).card = (outN adj a.1 \ {w}).card := by
          refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
          · intro b hb; rw [Finset.mem_sdiff, Finset.mem_singleton]
            exact ⟨mem_outN (A := adj).mpr (mem_outN (A := adjS).mp hb), (Finset.mem_erase.mp b.2).1⟩
          · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
          · intro y hy; rw [Finset.mem_sdiff, Finset.mem_singleton] at hy
            exact ⟨⟨y, Finset.mem_erase.mpr ⟨hy.2, Finset.mem_univ y⟩⟩,
              mem_outN (A := adjS).mpr (mem_outN (A := adj).mp hy.1), rfl⟩
        rw [hbij]
        by_cases hto : adj a.1 w
        · simp only [hto, ite_true]
          have hmem : w ∈ outN adj a.1 := mem_outN.mpr hto
          rw [Finset.sdiff_singleton_eq_erase]
          exact Finset.card_erase_add_one hmem
        · simp only [hto, ite_false, add_zero]
          have hnot : w ∉ outN adj a.1 := fun h => hto (mem_outN.mp h)
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hnot]
      have houtS : ∀ a : {x : V // x ∈ S}, k ≤ (outN adjS a).card := by
        intro a; have h1 := hout a.1; have h2 := hdegS_eq a; split_ifs at h2 <;> omega
      have hS_card : Fintype.card {x : V // x ∈ S} = Fintype.card V - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ]
      have hIH := ih adjS hfreeS (by rw [hS_card]; omega) houtS
      rw [hS_card] at hIH
      -- Sum `hdegS_eq` over `S`: `E(H') + d⁻(w) + d⁺(w) = E(H)`!
      have hsum_split : ∑ u : V, (outN adj u).card =
          (∑ a : {x : V // x ∈ S}, (outN adjS a).card) + (inN adj w).card + (outN adj w).card := by
        have htot := Finset.add_sum_erase Finset.univ (fun u : V => (outN adj u).card) (Finset.mem_univ w)
        have hS_sum : ∑ u ∈ S, (outN adj u).card =
            (∑ a : {x : V // x ∈ S}, (outN adjS a).card) + (inN adj w).card := by
          have hs := Finset.sum_congr rfl (fun a (_ : a ∈ (Finset.univ : Finset {x : V // x ∈ S})) => hdegS_eq a)
          rw [Finset.sum_add_distrib] at hs
          have hright : ∑ a : {x : V // x ∈ S}, (outN adj a.1).card = ∑ u ∈ S, (outN adj u).card := by
            rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u => (outN adj u).card)]
          have hind : ∑ a : {x : V // x ∈ S}, (if adj a.1 w then 1 else 0) = (inN adj w).card := by
            rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u => if adj u w then 1 else 0)]
            have hsp := Finset.add_sum_erase Finset.univ (fun u : V => if adj u w then 1 else 0) (Finset.mem_univ w)
            simp only [hori.loopless w, ite_false, zero_add] at hsp
            rw [hsp, Finset.sum_boole, Nat.cast_id]
            have hset : Finset.univ.filter (fun u : V => adj u w) = inN adj w := by ext u; simp [mem_inN]
            rw [hset]
          linarith
        linarith
      have hV_ge2 : 2 ≤ Fintype.card V := by omega
      -- `(V - 1) * (V - 2) + 2 * (V - 1) = V * (V - 1)`!
      have hV_id : (Fintype.card V - 1) * (Fintype.card V - 1 - 1) + 2 * (Fintype.card V - 1) =
          Fintype.card V * (Fintype.card V - 1) := by
        set m := Fintype.card V - 2
        have h1 : Fintype.card V = m + 2 := by dsimp [m]; omega
        rw [h1]
        have h2 : m + 2 - 1 = m + 1 := by omega
        have h3 : m + 1 - 1 = m := by omega
        rw [h2, h3]; ring
      have hk_id : k * (k + 1) + 2 * (k + 1) = (k + 1) * (k + 1 + 1) := by ring
      omega

/-! ### Part 2: Master Theorem — All-`r` Non-Regular `CH(3)` Polynomial & Corollaries -/

/-- **Master Theorem (`ch3_nonregular_oai_seymour_poly`):**
Every loopless 3-free `CH.Digraph` on `n ≤ 3 r` vertices (`r ≥ 1`) with `MinOutdegreeAtLeast G n r`
satisfies `32 r^2 - 20 r n + 3 n^2 + 30 r - 9 n + 6 ≤ 0`! -/
theorem ch3_nonregular_oai_seymour_poly {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hn3r : n ≤ 3 * r)
    (hno : ¬ CH.HasDirectedCycleAtMost G n 3) :
    32 * (r : ℝ) ^ 2 - 20 * (r : ℝ) * (n : ℝ) + 3 * (n : ℝ) ^ 2 +
      30 * (r : ℝ) - 9 * (n : ℝ) + 6 ≤ 0 := by
  have hfree := ch_noCycle_to_isQFree hloop hno
  have hout := ch_minOutdeg_to_finset_card hdeg
  -- Prune to an exact `r`-out-regular 3-free spanning subgraph `adj'` on `Fin n`!
  obtain ⟨adj', _, hsub, hout_eq⟩ := exists_outregular_subgraph (chAdj G n) hout
  have hfree' : IsQFree adj' 3 := by
    intro k hk1 hk3 u hwalk
    have hlift : ∀ {t : ℕ} {a b : Fin n}, hasWalk adj' t a b → hasWalk (chAdj G n) t a b := by
      intro t; induction t with
      | zero => intro _ _ h; exact h
      | succ t' ih => intro _ _ ⟨c, hac, hcb⟩; exact ⟨c, hsub _ _ hac, ih hcb⟩
    exact hfree k hk1 hk3 u (hlift hwalk)
  have hori : OAI.SeymourSecondNeighborhood.IsOriented adj' :=
    ⟨fun v h => hfree' 1 (by omega) (by omega) v ⟨v, h, rfl⟩,
     fun huv hvu => hfree' 2 (by omega) (by omega) _ ⟨_, huv, ⟨_, hvu, rfl⟩⟩⟩
  -- Define transitive triangle count `T := ∑ u, ∑ v ∈ outN u, ∑ w ∈ outN u, 1[adj' v w]`!
  let T : ℕ := ∑ u : Fin n, ∑ v ∈ outN adj' u, (outN adj' u ∩ outN adj' v).card
  -- Step 1: 5-set arc inclusion–exclusion gives `3 * T ≥ (4 r - n) * r * n` (in `ℝ`)!
  have harc_ie : ∀ u v : Fin n, adj' u v →
      (inN adj' u).card + (outN adj' u).card + (inN adj' v).card + (outN adj' v).card ≤
      n + (inN adj' u ∩ inN adj' v).card + (outN adj' u ∩ outN adj' v).card +
        (outN adj' u ∩ inN adj' v).card := by
    intro u v huv
    -- Count how many of the 4 sets `{inN u, outN u, inN v, outN v}` each vertex `x` belongs to!
    -- Since `adj'` is 3-free:
    --   * `inN u ∩ outN u = ∅`, `inN v ∩ outN v = ∅` (2-free);
    --   * `inN u ∩ outN v = ∅` (3-free: `x → u → v → x` forbidden!);
    --   * At `x = u`: `u ∉ inN u, u ∉ outN u, u ∉ outN v` (2-free), `u ∈ inN v` → count = 1;
    --   * At `x = v`: `v ∈ outN u`, `v ∉ inN u, v ∉ inN v, v ∉ outN v` → count = 1.
    -- Thus for EVERY `x : Fin n`, `1_{inN u} + 1_{outN u} + 1_{inN v} + 1_{outN v} ≤ 1 + 1_{inN u ∩ inN v} + 1_{outN u ∩ outN v} + 1_{outN u ∩ inN v}`!
    have hpt : ∀ x : Fin n,
        (if x ∈ inN adj' u then 1 else 0) + (if x ∈ outN adj' u then 1 else 0) +
        (if x ∈ inN adj' v then 1 else 0) + (if x ∈ outN adj' v then 1 else 0) ≤
        1 + (if x ∈ inN adj' u ∩ inN adj' v then 1 else 0) +
            (if x ∈ outN adj' u ∩ outN adj' v then 1 else 0) +
            (if x ∈ outN adj' u ∩ inN adj' v then 1 else 0) := by
      intro x
      by_cases h1 : adj' x u <;> by_cases h2 : adj' u x <;>
        by_cases h3 : adj' x v <;> by_cases h4 : adj' v x
      all_goals
        simp only [mem_inN, mem_outN, Finset.mem_inter, h1, h2, h3, h4,
          and_true, and_false, ite_true, ite_false]
      all_goals
        first
        | omega
        | exact False.elim (hori.asymmetric h1 h2)
        | exact False.elim (hori.asymmetric h3 h4)
        | exact False.elim (hfree' 3 (by omega) (by omega) u ⟨v, huv, ⟨x, h4, ⟨u, h1, rfl⟩⟩⟩)
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun x _ => hpt x)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
    exact hsum
  -- Sum `harc_ie` over all arcs `(u, v)` (`adj' u v`)!
  have hT_a : ∑ u : Fin n, ∑ v ∈ outN adj' u, (inN adj' u ∩ inN adj' v).card = T := by
    -- Both equal `|{ (a, b, c) | a → b, a → c, b → c }|`!
    have hlhs : ∑ u : Fin n, ∑ v ∈ outN adj' u, (inN adj' u ∩ inN adj' v).card =
        ∑ u : Fin n, ∑ v : Fin n, ∑ x : Fin n,
          if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : Fin n, (if adj' u v then (inN adj' u ∩ inN adj' v).card else 0) =
          ∑ x : Fin n, if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0 := by
        intro v; by_cases huv : adj' u v
        · simp only [huv, true_and, ite_true, Finset.sum_boole]
          congr 1; ext x; simp [mem_inN]
        · simp [huv]
      calc ∑ v ∈ outN adj' u, (inN adj' u ∩ inN adj' v).card
          = ∑ v : Fin n, if adj' u v then (inN adj' u ∩ inN adj' v).card else 0 := by
              rw [← Finset.sum_filter]; congr 1
        _ = ∑ v : Fin n, ∑ x : Fin n, if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => h1 v
    have hrhs : T = ∑ x : Fin n, ∑ u : Fin n, ∑ v : Fin n,
          if adj' x u ∧ adj' x v ∧ adj' u v then 1 else 0 := by
      dsimp [T]; refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ u : Fin n, (if adj' x u then (outN adj' x ∩ outN adj' u).card else 0) =
          ∑ v : Fin n, if adj' x u ∧ adj' x v ∧ adj' u v then 1 else 0 := by
        intro u; by_cases hxu : adj' x u
        · simp only [hxu, true_and, ite_true, Finset.sum_boole]
          congr 1; ext v; simp [mem_outN]
        · simp [hxu]
      calc ∑ u ∈ outN adj' x, (outN adj' x ∩ outN adj' u).card
          = ∑ u : Fin n, if adj' x u then (outN adj' x ∩ outN adj' u).card else 0 := by
              rw [← Finset.sum_filter]; congr 1
        _ = ∑ u : Fin n, ∑ v : Fin n, if adj' x u ∧ adj' x v ∧ adj' u v then 1 else 0 :=
              Finset.sum_congr rfl fun u _ => h1 u
    rw [hlhs, hrhs]
    calc ∑ u : Fin n, ∑ v : Fin n, ∑ x : Fin n, (if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0)
        = ∑ u : Fin n, ∑ x : Fin n, ∑ v : Fin n, (if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0) :=
            Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = ∑ x : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if adj' u v ∧ adj' x u ∧ adj' x v then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ x : Fin n, ∑ u : Fin n, ∑ v : Fin n, (if adj' x u ∧ adj' x v ∧ adj' u v then 1 else 0) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ =>
              Finset.sum_congr rfl fun v _ => by by_cases h1 : adj' u v <;> by_cases h2 : adj' x u <;> by_cases h3 : adj' x v <;> simp [h1, h2, h3]
  have hT_c : ∑ u : Fin n, ∑ v ∈ outN adj' u, (outN adj' u ∩ inN adj' v).card = T := by
    have hlhs : ∑ u : Fin n, ∑ v ∈ outN adj' u, (outN adj' u ∩ inN adj' v).card =
        ∑ u : Fin n, ∑ v : Fin n, ∑ w : Fin n,
          if adj' u v ∧ adj' u w ∧ adj' w v then 1 else 0 := by
      refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ v : Fin n, (if adj' u v then (outN adj' u ∩ inN adj' v).card else 0) =
          ∑ w : Fin n, if adj' u v ∧ adj' u w ∧ adj' w v then 1 else 0 := by
        intro v; by_cases huv : adj' u v
        · simp only [huv, true_and, ite_true, Finset.sum_boole]
          congr 1; ext w; simp [mem_outN, mem_inN]
        · simp [huv]
      calc ∑ v ∈ outN adj' u, (outN adj' u ∩ inN adj' v).card
          = ∑ v : Fin n, if adj' u v then (outN adj' u ∩ inN adj' v).card else 0 := by
              rw [← Finset.sum_filter]; congr 1
        _ = ∑ v : Fin n, ∑ w : Fin n, if adj' u v ∧ adj' u w ∧ adj' w v then 1 else 0 :=
              Finset.sum_congr rfl fun v _ => h1 v
    have hrhs : T = ∑ u : Fin n, ∑ w : Fin n, ∑ v : Fin n,
          if adj' u w ∧ adj' u v ∧ adj' w v then 1 else 0 := by
      dsimp [T]; refine Finset.sum_congr rfl fun u _ => ?_
      have h1 : ∀ w : Fin n, (if adj' u w then (outN adj' u ∩ outN adj' w).card else 0) =
          ∑ v : Fin n, if adj' u w ∧ adj' u v ∧ adj' w v then 1 else 0 := by
        intro w; by_cases huw : adj' u w
        · simp only [huw, true_and, ite_true, Finset.sum_boole]
          congr 1; ext v; simp [mem_outN]
        · simp [huw]
      calc ∑ w ∈ outN adj' u, (outN adj' u ∩ outN adj' w).card
          = ∑ w : Fin n, if adj' u w then (outN adj' u ∩ outN adj' w).card else 0 := by
              rw [← Finset.sum_filter]; congr 1
        _ = ∑ w : Fin n, ∑ v : Fin n, if adj' u w ∧ adj' u v ∧ adj' w v then 1 else 0 :=
              Finset.sum_congr rfl fun w _ => h1 w
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => by
      by_cases h1 : adj' u v <;> by_cases h2 : adj' u w <;> by_cases h3 : adj' w v <;> simp [h1, h2, h3]
  have hsum_in : ∑ v : Fin n, (inN adj' v).card = n * r := by
    have hr' := sum_matVec_adjMat adj' (fun _ => 1)
    have hmv : ∀ u : Fin n, matVec (adjMat adj') (fun _ => 1) u = (r : ℝ) := by
      intro u; dsimp [matVec, adjMat]; simp only [mul_one, Finset.sum_boole]
      have hset : Finset.univ.filter (fun v : Fin n => adj' u v) = outN adj' u := by ext v; simp [mem_outN]
      rw [hset, hout_eq u]
    simp_rw [hmv, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr'
    have hcast : ((∑ v : Fin n, (inN adj' v).card : ℕ) : ℝ) = ((n * r : ℕ) : ℝ) := by
      push_cast; exact hr'.symm
    exact_mod_cast hcast
  have hsum_arc_in_v : ∑ u : Fin n, ∑ v ∈ outN adj' u, (inN adj' v).card =
      ∑ v : Fin n, (inN adj' v).card ^ 2 := by
    calc ∑ u : Fin n, ∑ v ∈ outN adj' u, (inN adj' v).card
        = ∑ u : Fin n, ∑ v : Fin n, if adj' u v then (inN adj' v).card else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]; congr 1
      _ = ∑ v : Fin n, ∑ u : Fin n, if adj' u v then (inN adj' v).card else 0 := Finset.sum_comm
      _ = ∑ v : Fin n, (inN adj' v).card ^ 2 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]; rfl
  have hT_lower : (4 * (r : ℝ) - (n : ℝ)) * (r : ℝ) * (n : ℝ) ≤ 3 * (T : ℝ) := by
    have hsum_ie := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) fun u _ =>
      Finset.sum_le_sum (s := outN adj' u) fun v hv => harc_ie u v (mem_outN.mp hv)
    simp only [Finset.sum_add_distrib, hout_eq, Finset.sum_const, smul_eq_mul,
      Finset.card_univ, Fintype.card_fin] at hsum_ie
    rw [hsum_arc_in_v, hT_a, hT_c] at hsum_ie
    have hsum_in_r : ∑ u : Fin n, r * (inN adj' u).card = r * (n * r) := by
      rw [← Finset.mul_sum, hsum_in]
    rw [hsum_in_r] at hsum_ie
    -- Cauchy–Schwarz: `(∑ d⁻(v))^2 ≤ n * ∑ d⁻(v)^2`, i.e., `r^2 * n ≤ ∑ d⁻(v)^2`!
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n => (1 : ℝ)) (fun v : Fin n => ((inN adj' v).card : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs_raw
    have hsum_in_real : ∑ v : Fin n, ((inN adj' v).card : ℝ) = (n : ℝ) * (r : ℝ) := by
      exact_mod_cast hsum_in
    rw [hsum_in_real] at hcs_raw
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcs : (r : ℝ) ^ 2 * (n : ℝ) ≤ ∑ v : Fin n, ((inN adj' v).card : ℝ) ^ 2 := by
      nlinarith
    have hreal_ie : ((r * (n * r) + n * (r * r) + ∑ v : Fin n, (inN adj' v).card ^ 2 + n * (r * r) : ℕ) : ℝ) ≤
        ((n * (r * n) + T + T + T : ℕ) : ℝ) := by exact_mod_cast hsum_ie
    push_cast at hreal_ie
    linarith
  -- Step 2: Apply `seymour_peeling_nonedges` to `D[outN adj' u]` for EVERY `u : Fin n`!
  let k_u : Fin n → ℕ := fun u => r - (OAI.SeymourSecondNeighborhood.secondNeighbors adj' u).card
  have htu_upper : ∀ u : Fin n,
      2 * (∑ v ∈ outN adj' u, (outN adj' u ∩ outN adj' v).card) + k_u u * (k_u u + 1) ≤ r * (r - 1) := by
    intro u
    let H := outN adj' u
    let adjH : {x : Fin n // x ∈ H} → {x : Fin n // x ∈ H} → Prop := fun a b => adj' a.1 b.1
    have hfreeH : IsQFree adjH 3 := isQFree_subtype hfree' H
    have hdegH : ∀ a : {x : Fin n // x ∈ H},
        (outN adjH a).card = (outN adj' u ∩ outN adj' a.1).card := by
      intro a
      refine Finset.card_bij (fun b _ => b.1) ?_ ?_ ?_
      · intro b hb; exact Finset.mem_inter.mpr ⟨b.2, mem_outN.mpr (mem_outN (A := adjH).mp hb)⟩
      · intro b₁ _ b₂ _ heq; exact Subtype.ext heq
      · intro y hy; obtain ⟨hyH, hyOut⟩ := Finset.mem_inter.mp hy
        exact ⟨⟨y, hyH⟩, mem_outN (A := adjH).mpr (mem_outN (A := adj').mp hyOut), rfl⟩
    -- Every `x ∈ outN adj' a.1` lies in `outN adj' u ∪ secondNeighbors adj' u` (since `a.1 ∈ outN u` and 2-free!)
    have houtH : ∀ a : {x : Fin n // x ∈ H}, k_u u ≤ (outN adjH a).card := by
      intro a
      rw [hdegH a]
      have hsub_a : outN adj' a.1 ⊆ (outN adj' u ∩ outN adj' a.1) ∪
          OAI.SeymourSecondNeighborhood.secondNeighbors adj' u := by
        intro y hy
        by_cases hyH : y ∈ outN adj' u
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hyH, hy⟩)
        · refine Finset.mem_union_right _ ?_
          rw [OAI.SeymourSecondNeighborhood.mem_secondNeighbors]
          refine ⟨?_, fun h => hyH (mem_outN.mpr h), a.1, mem_outN.mp a.2, mem_outN.mp hy⟩
          intro heq; subst heq
          exact hori.asymmetric (mem_outN.mp a.2) (mem_outN.mp hy)
      have hc := (Finset.card_le_card hsub_a).trans (Finset.card_union_le _ _)
      rw [hout_eq a.1] at hc
      dsimp [k_u]; omega
    have hcardH : Fintype.card {x : Fin n // x ∈ H} = r := by rw [Fintype.card_coe]; exact hout_eq u
    have hpeel := seymour_peeling_nonedges (k_u u) adjH hfreeH (by rw [hcardH]; dsimp [k_u]; omega) houtH
    have hsumH : ∑ a : {x : Fin n // x ∈ H}, (outN adjH a).card =
        ∑ v ∈ outN adj' u, (outN adj' u ∩ outN adj' v).card := by
      simp_rw [hdegH]
      rw [Finset.univ_eq_attach, Finset.sum_attach H (fun v => (outN adj' u ∩ outN adj' v).card)]
    rw [hcardH, hsumH] at hpeel
    exact hpeel
  -- Step 3: `1 + r + d⁻(u) + d⁺⁺(u) ≤ n` gives `∑ k_u ≥ (3 r + 1 - n) * n`!
  have hku_lb : ∀ u : Fin n, 2 * r + (inN adj' u).card + 1 ≤ n + k_u u := by
    intro u
    let F := OAI.SeymourSecondNeighborhood.firstNeighbors adj' u
    let S2 := OAI.SeymourSecondNeighborhood.secondNeighbors adj' u
    let I := inN adj' u
    have hFeq : F = outN adj' u := by
      classical ext v; simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, outN]
    have hd_FS : Disjoint F S2 := by
      classical rw [Finset.disjoint_left]; intro v hvF hvS
      simp only [F, S2, OAI.SeymourSecondNeighborhood.firstNeighbors,
        OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvF hvS
      exact hvS.2.2.1 hvF.2
    have hd_FI : Disjoint F I := by
      classical rw [Finset.disjoint_left]; intro v hvF hvI
      simp only [F, OAI.SeymourSecondNeighborhood.firstNeighbors, Finset.mem_filter] at hvF
      exact hori.asymmetric hvF.2 (mem_inN.mp hvI)
    have hd_SI : Disjoint S2 I := by
      classical rw [Finset.disjoint_left]; intro v hvS hvI
      simp only [S2, OAI.SeymourSecondNeighborhood.secondNeighbors, Finset.mem_filter] at hvS
      obtain ⟨w, huw, hwv⟩ := hvS.2.2.2
      exact hfree' 3 (by omega) (by omega) u ⟨w, huw, ⟨v, hwv, ⟨u, mem_inN.mp hvI, rfl⟩⟩⟩
    have hu_not : u ∉ F ∪ S2 ∪ I := by
      classical simp only [Finset.mem_union, not_or]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [F, OAI.SeymourSecondNeighborhood.firstNeighbors, hori.loopless u]
      · simp [S2, OAI.SeymourSecondNeighborhood.secondNeighbors]
      · intro h; exact hori.loopless u (mem_inN.mp h)
    have hc := Finset.card_le_card (Finset.subset_univ (insert u (F ∪ S2 ∪ I)))
    rw [Finset.card_insert_of_notMem hu_not,
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_FI, hd_SI⟩),
      Finset.card_union_of_disjoint hd_FS, Finset.card_univ, Fintype.card_fin, hFeq, hout_eq u] at hc
    dsimp [k_u, I, S2] at hc ⊢; omega
  -- Sum `htu_upper` and `hku_lb` over all `u : Fin n`, apply Cauchy–Schwarz to `∑ k_u^2`, and combine!
  have hsum_tu := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => htu_upper u)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_tu
  have hsum_ku_nat := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun u _ => hku_lb u)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, hsum_in] at hsum_ku_nat
  -- Cast to `ℝ`:
  set K : ℝ := ∑ u : Fin n, (k_u u : ℝ)
  set K2 : ℝ := ∑ u : Fin n, (k_u u : ℝ) ^ 2
  have hK_lb : (3 * (r : ℝ) + 1 - (n : ℝ)) * (n : ℝ) ≤ K := by
    have hreal : ((n * (2 * r) + n * r + n : ℕ) : ℝ) ≤ ((n * n + ∑ u : Fin n, k_u u : ℕ) : ℝ) := by
      exact_mod_cast hsum_ku_nat
    push_cast at hreal
    dsimp [K]; linarith
  have hK_pos : 0 ≤ (3 * (r : ℝ) + 1 - (n : ℝ)) * (n : ℝ) := by
    have h1 : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hn3r
    have h2 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  have hcs_K : (3 * (r : ℝ) + 1 - (n : ℝ)) ^ 2 * (n : ℝ) ≤ K2 := by
    have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun _ : Fin n => (1 : ℝ)) (fun u : Fin n => (k_u u : ℝ))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs_raw
    have hsq : ((3 * (r : ℝ) + 1 - (n : ℝ)) * (n : ℝ)) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ hK_pos hK_lb 2
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp [K, K2] at hsq hcs_raw ⊢
    nlinarith
  have hT_upper : 2 * (T : ℝ) + K2 + K ≤ (n : ℝ) * (r : ℝ) * ((r : ℝ) - 1) := by
    have hsum_tu' : 2 * T + ∑ u : Fin n, k_u u * (k_u u + 1) ≤ n * (r * (r - 1)) := by
      dsimp [T]; nlinarith [hsum_tu]
    have hreal : ((2 * T + ∑ u : Fin n, k_u u * (k_u u + 1) : ℕ) : ℝ) ≤ ((n * (r * (r - 1)) : ℕ) : ℝ) := by
      exact_mod_cast hsum_tu'
    push_cast [Nat.cast_sub hr] at hreal
    have hkk : ∑ u : Fin n, (k_u u : ℝ) * ((k_u u : ℝ) + 1) = K2 + K := by
      have ht : ∀ u : Fin n, (k_u u : ℝ) * ((k_u u : ℝ) + 1) = (k_u u : ℝ) ^ 2 + (k_u u : ℝ) :=
        fun u => by ring
      simp_rw [ht, Finset.sum_add_distrib]; rfl
    rw [hkk] at hreal
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Combine `2 * hT_lower` and `3 * hT_upper` and divide by `n > 0`!
  have hcomb : (n : ℝ) * (32 * (r : ℝ) ^ 2 - 20 * (r : ℝ) * (n : ℝ) + 3 * (n : ℝ) ^ 2 +
      30 * (r : ℝ) - 9 * (n : ℝ) + 6) ≤ 0 := by
    nlinarith [hT_lower, hT_upper, hK_lb, hcs_K]
  nlinarith

/-! ### Part 3: Immediate 1-Line Corollaries (`3 n ≥ 8 r + 4`, `3 n ≥ 8 r + 5`, and FULL `CH(3, r ≤ 4)`) -/

/-- **All-`r` Non-Regular Literal `CH(3)` Bound (`r ≥ 1`):** `3 * n ≤ 8 * r + 3 → HasDirectedCycleAtMost G n 3`! -/
theorem ch3_literal_nonregular_3n_ge_8r_plus_4 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 1 ≤ r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (h3n : 3 * n ≤ 8 * r + 3) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hpoly := ch3_nonregular_oai_seymour_poly hn hr hloop hdeg (by omega) hno
  have h1 : 3 * (n : ℝ) ≤ 8 * (r : ℝ) + 3 := by exact_mod_cast h3n
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  -- `3 * poly = (3 n - (8 r + 3)) * (3 n - (12 r + 6)) + 24 r + ...`
  -- Wait: since `3 n ≤ 8 r + 3`, let `d := 8 r + 3 - 3 n ≥ 0`:
  -- `3 * poly = d^2 + (4 r + 3) * d + 6 r + 9 > 0`!
  set d : ℝ := 8 * (r : ℝ) + 3 - 3 * (n : ℝ)
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hid : 3 * (32 * (r : ℝ) ^ 2 - 20 * (r : ℝ) * (n : ℝ) + 3 * (n : ℝ) ^ 2 +
      30 * (r : ℝ) - 9 * (n : ℝ) + 6) =
      d ^ 2 + (4 * (r : ℝ) + 3) * d + 6 * (r : ℝ) := by dsimp [d]; ring
  nlinarith

/-- **Sharp All-`r` Non-Regular Literal `CH(3)` Bound (`r ≥ 2`):** `3 * n ≤ 8 * r + 4 → HasDirectedCycleAtMost G n 3`! -/
theorem ch3_literal_nonregular_3n_ge_8r_plus_5 {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr : 2 ≤ r)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (h3n : 3 * n ≤ 8 * r + 4) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hpoly := ch3_nonregular_oai_seymour_poly hn (by omega) hloop hdeg (by omega) hno
  have h1 : 3 * (n : ℝ) ≤ 8 * (r : ℝ) + 4 := by exact_mod_cast h3n
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  set d : ℝ := 8 * (r : ℝ) + 4 - 3 * (n : ℝ)
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hid : 3 * (32 * (r : ℝ) ^ 2 - 20 * (r : ℝ) * (n : ℝ) + 3 * (n : ℝ) ^ 2 +
      30 * (r : ℝ) - 9 * (n : ℝ) + 6) =
      d ^ 2 + (4 * (r : ℝ) + 1) * d + (2 * (r : ℝ) - 2) := by dsimp [d]; ring
  nlinarith

/-- **FULL Literal Non-Regular `CH(3, r ≤ 4)` with ZERO Casework:**
Every loopless `CH.Digraph` on `n ≤ 3 r` vertices with `1 ≤ r ≤ 4` and `MinOutdegreeAtLeast G n r`
has a literal directed cycle of length `≤ 3`! -/
theorem ch3_literal_r_le_4_zero_casework {n r : ℕ} {G : CH.Digraph}
    (hn : 0 < n) (hr1 : 1 ≤ r) (hr4 : r ≤ 4)
    (hloop : CH.Loopless G n) (hdeg : CH.MinOutdegreeAtLeast G n r) (hn3r : n ≤ 3 * r) :
    CH.HasDirectedCycleAtMost G n 3 := by
  by_contra hno
  have hpoly := ch3_nonregular_oai_seymour_poly hn hr1 hloop hdeg hn3r hno
  have hn_le : (n : ℝ) ≤ 3 * (r : ℝ) := by exact_mod_cast hn3r
  have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hr4' : (r : ℝ) ≤ 4 := by exact_mod_cast hr4
  set s : ℝ := 3 * (r : ℝ) - (n : ℝ)
  have hs_nn : 0 ≤ s := by dsimp [s]; linarith
  have hid : 32 * (r : ℝ) ^ 2 - 20 * (r : ℝ) * (n : ℝ) + 3 * (n : ℝ) ^ 2 +
      30 * (r : ℝ) - 9 * (n : ℝ) + 6 =
      3 * s ^ 2 + (2 * (r : ℝ) + 9) * s + ((r : ℝ) * (3 - (r : ℝ)) + 6) := by dsimp [s]; ring
  -- For `1 ≤ r ≤ 4`, `r * (3 - r) + 6 ≥ 4 * (-1) + 6 = 2 > 0`!
  nlinarith [sq_nonneg ((r : ℝ) - 5 / 2)]

end

end LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds

/-! ### Axiom Verification (`#guard_msgs`) -/

/--
info: 'LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.seymour_peeling_nonedges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.seymour_peeling_nonedges

/--
info: 'LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_nonregular_oai_seymour_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_nonregular_oai_seymour_poly

/--
info: 'LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_literal_nonregular_3n_ge_8r_plus_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_literal_nonregular_3n_ge_8r_plus_5

/--
info: 'LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_literal_r_le_4_zero_casework' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LeanCH.Breakthroughs20261207.NonRegularCH3EightThirds.ch3_literal_r_le_4_zero_casework

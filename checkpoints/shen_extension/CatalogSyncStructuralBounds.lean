import checkpoints.fisher_ssnc.InRound
import checkpoints.fisher_ssnc.SeymourHomotopy
import checkpoints.fisher_ssnc.SafeCompletion
import checkpoints.graph_classes_20261130.NoOutFork
import LeanCH.BR.BRWeightedRealDual

namespace LeanCH.BR.CatalogSync
open Finset BRq2 BRq3 BR45 WeightedSD

theorem oriented {D V q} (free : QFree D V q) (hq : 2 ≤ q) :
    ∀ i j : V, D i j = true → ¬ D j i = true :=
  fun i j => digonfree free hq i.2 j.2

theorem triangle_free {D V q} (free : QFree D V q) (hq : 3 ≤ q) :
    ∀ i j k : V, D i j = true → D j k = true → ¬ D k i = true :=
  fun i j k ij jk ki => free i 3 (by decide) hq (.step j.2 ij (.step k.2 jk (.step i.2 ki (.refl _))))

/-- Cyclic distances order the two heads of every out-fork on these original labels. -/
theorem noOutFork_of_inRound {D : CH.Digraph} {n q : ℕ} (hq : 1 ≤ q)
    (free : QFree D (range n) q) (ord : Fisher.InRoundOrder (fun i j : Fin n => D i j = true)) :
    OutFork.NoOutFork D (range n) := by
  intro i hi a ha b hb ne ia ib
  let I : Fin n := ⟨i, mem_range.mp hi⟩
  let A : Fin n := ⟨a, mem_range.mp ha⟩
  let B : Fin n := ⟨b, mem_range.mp hb⟩
  let _ : NeZero n := ⟨(lt_of_le_of_lt (Nat.zero_le i) (mem_range.mp hi)).ne'⟩
  have ai : A ≠ I := fun e => loopfree free hq hi (show D i i = true by rwa [show a = i from congrArg Fin.val e] at ia)
  have bi : B ≠ I := fun e => loopfree free hq hi (show D i i = true by rwa [show b = i from congrArg Fin.val e] at ib)
  have distinct : (A-I).val ≠ (B-I).val := fun e => ne (congrArg Fin.val (sub_left_inj.mp (Fin.ext e)))
  rcases lt_or_gt_of_ne distinct with h | h
  · exact Or.inl (ord I B A ib ai h)
  · exact Or.inr (ord I A B ia bi h)

/-- The missing-star sink has no available out-neighbor on this same host. -/
theorem missing_star_false {D V q r} (free : QFree D V q) (hq : 3 ≤ q) (hr : 0 < r)
    (degree : ∀ u ∈ V, r ≤ (outN D V u).card) {a : V}
    (star : ∀ u v : V, Fisher.Missing (fun i j : V => D i j = true) u v → u = a ∨ v = a) : False := by
  obtain ⟨u,sink⟩ := Fisher.sink_of_triangleFree_missing_star (oriented free (by omega))
    (triangle_free free hq) a star
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (hr.trans_le (degree u u.2))
  exact sink ⟨z,(mem_outN.mp hz).1⟩ (mem_outN.mp hz).2

theorem missing_matching_law {D V q} (free : QFree D V q) (hq : 3 ≤ q) (ne : V.Nonempty)
    (matching : ∀ u v w : V, Fisher.Missing (fun i j : V => D i j = true) u v →
      Fisher.Missing (fun i j : V => D i j = true) u w → v = w) :
    Fisher.Law (fun i j : V => D i j = true) 1 := by
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  exact Fisher.law_of_triangleFree_missing_matching (oriented free (by omega)) (triangle_free free hq)
    matching (by norm_num)

/-- Evaluate the Fisher law on the same labelled rational weights as the small row. -/
theorem smallRow_three_of_law {D V} (free : QFree D V 3)
    (law : Fisher.Law (fun i j : V => D i j = true) 1) : SmallRow 3 D V := by
  intro w hw ne
  let _ : Nonempty V := ⟨⟨ne.choose,ne.choose_spec⟩⟩
  have nonneg (i : V) : (0 : ℝ) ≤ w i := by exact_mod_cast hw i i.2
  obtain ⟨u,bill⟩ := Fisher.mixed_row_of_law (oriented free (by decide)) (triangle_free free (by decide))
    law (fun i : V => (w i : ℝ)) nonneg
  refine ⟨u,u.2,?_⟩
  have castBill : realRow 3 D V (fun i => (w i : ℝ)) u ≤ realMass V (fun i => (w i : ℝ)) := by
    unfold realRow realOutW realMass
    rw [← Finset.sum_coe_sort V (fun z => if D u z = true then (w z : ℝ) else 0),
      ← Finset.sum_coe_sort V (fun z => (w z : ℝ))]
    simpa [Fisher.mixedLoad, Fisher.weight, Fisher.bit, mul_ite, show (2 : ℝ)+1 = 3 by norm_num] using bill
  rw [realRow_rat, realMass_rat] at castBill
  exact_mod_cast castBill

/-- info: 'LeanCH.BR.CatalogSync.oriented' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms oriented

/-- info: 'LeanCH.BR.CatalogSync.triangle_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms triangle_free

/-- info: 'LeanCH.BR.CatalogSync.noOutFork_of_inRound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms noOutFork_of_inRound

/-- info: 'LeanCH.BR.CatalogSync.missing_star_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missing_star_false

/-- info: 'LeanCH.BR.CatalogSync.missing_matching_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms missing_matching_law

/-- info: 'LeanCH.BR.CatalogSync.smallRow_three_of_law' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smallRow_three_of_law

end LeanCH.BR.CatalogSync

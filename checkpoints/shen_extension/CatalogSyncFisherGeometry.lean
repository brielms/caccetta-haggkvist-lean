import checkpoints.shen_extension.CatalogRuleRegistration
import checkpoints.fisher_ssnc.Circle
import checkpoints.fisher_ssnc.GrowthBalls
import checkpoints.fisher_ssnc.PruningSeeds
import checkpoints.fisher_ssnc.SullivanBridge
import checkpoints.fisher_ssnc.FiveOrbit

namespace LeanCH.Fisher.CatalogGeometry
open Finset BR.BRq2 BR.FiniteDual Classical
open OAI.SeymourSecondNeighborhood OAI.SeymourSecondNeighborhood.Pruning OAI.SeymourSecondNeighborhood.Extremal
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I]

-- Fix the relation, seed sets, and radii at inputs of the current proof.
-- A subset emitted for one ball never supplies a new nonempty seed.
theorem ball_step_on {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {S : Finset I} (_seed : S.Nonempty) :
    Growth.ball A q S ⊆ Growth.ball A (q+1) S := Growth.ball_step A q S

theorem ball_time_on {A : I → I → Prop} {q n} (_free : Growth.ShortFree A q)
    {S : Finset I} (_seed : S.Nonempty) (bound : n ≤ q) :
    Growth.ball A n S ⊆ Growth.ball A q S := Growth.ball_time A bound S

theorem ball_contains_seed {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {S : Finset I} (_seed : S.Nonempty) : S ⊆ Growth.ball A q S := Growth.start_mem A q S

theorem ball_mono_on {A B : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    (arcs : ∀ i j, A i j → B i j) {S T : Finset I} (_s : S.Nonempty) (_t : T.Nonempty)
    (sub : S ⊆ T) : Growth.ball A q S ⊆ Growth.ball B q T := Growth.ball_mono arcs sub q

theorem ball_union_on {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {S T : Finset I} (_s : S.Nonempty) (_t : T.Nonempty) :
    Growth.ball A q (S ∪ T) = Growth.ball A q S ∪ Growth.ball A q T := Growth.ball_union A q S T

theorem ball_empty_on {A : I → I → Prop} {q} (_free : Growth.ShortFree A q) :
    Growth.ball A q ∅ = ∅ := Growth.ball_empty A q

theorem ball_add_on {A : I → I → Prop} {q n} (_free : Growth.ShortFree A q)
    {S : Finset I} (_seed : S.Nonempty) (_bound : n ≤ q) :
    Growth.ball A (n+q) S = Growth.ball A q (Growth.ball A n S) := Growth.ball_add A n q S

theorem ball_split_on {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {S : Finset I} (_seed : S.Nonempty) :
    Growth.ball A (q+1) S = S ∪ Growth.ball A q (OAI.SeymourSecondNeighborhood.image A S) :=
  Growth.ball_split A q S

omit [DecidableEq I] in
theorem mass_on_subset {p : I → ℝ} (hp : p ∈ simplex) {S T : Finset I} (sub : S ⊆ T) :
    Growth.mass p S ≤ Growth.mass p T := Growth.mass_mono hp.1 sub

theorem mass_on_diff {p : I → ℝ} (_hp : p ∈ simplex) {S T : Finset I} (sub : S ⊆ T) :
    Growth.mass p (T \ S) = Growth.mass p T - Growth.mass p S := Growth.mass_diff p sub

theorem outgoing_weight {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {p : I → ℝ} (_hp : p ∈ simplex) (i : I) :
    weight p (A i) = Growth.mass p (univ.filter (A i)) := Growth.mass_weight p (A i)

theorem column_entries {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {p : I → ℝ} (_hp : p ∈ simplex) (c : ℝ) (z : I) :
    col (payoffEntry A c) p z = weight p (fun u => Second A u z) - weight p (fun u => A u z) +
      c * (weight p (A z) - weight p (fun u => A u z)) := col_entry A c p z

theorem row_entries {A : I → I → Prop} {q} (_free : Growth.ShortFree A q)
    {p : I → ℝ} (_hp : p ∈ simplex) (c : ℝ) (z : I) :
    row (payoffEntry A c) p z = weight p (Second A z) - weight p (A z) +
      c * (weight p (fun u => A u z) - weight p (A z)) := row_entry A c p z

-- Only a certified source distribution and a supplied map can transport mass.
variable [Fintype J]
omit [DecidableEq I] in
theorem pushed_simplex {f : I → J} (_surj : Function.Surjective f) {A : I → I → Prop}
    {c : ℝ} {p : I → ℝ} (hp : p ∈ simplex) (_good : ∀ z, 0 ≤ col (payoffEntry A c) p z) :
    pushWeight f p ∈ simplex := pushWeight_mem_simplex f hp

omit [DecidableEq I] in
theorem pushed_sum {f : I → J} (_surj : Function.Surjective f) {A : I → I → Prop}
    {c : ℝ} {p : I → ℝ} (_good : ∀ z, 0 ≤ col (payoffEntry A c) p z) (g : J → ℝ) :
    (∑ z, pushWeight f p z * g z) = ∑ i, p i * g (f i) := sum_push f p g

theorem permutation_candidates (f : I ≃ I) (_long : ∀ i, f (f i) ≠ i) (P Q : Finset (I × I)) :
    let A i j := f i = j
    H A (leftCandidate A Q) (rightCandidate A P) = uncovered A P Q :=
  Seeds.permutation_H f P Q

variable {F : I → Type*} [∀ i, Fintype (F i)]
omit [DecidableEq I] in
theorem subst_at_distinct {A : I → I → Prop} {H : ∀ i, F i → F i → Prop} {c : ℝ}
    (_base : Law A c) (_blocks : ∀ i, Law (H i) c) {i j : I} (diff : i ≠ j) (x : F i) (y : F j) :
    substGraph A H ⟨i,x⟩ ⟨j,y⟩ ↔ A i j := subst_cross A H diff x y

omit [DecidableEq I] in
theorem subst_at_vertex {A : I → I → Prop} {H : ∀ i, F i → F i → Prop} {c : ℝ}
    (_base : Law A c) (_blocks : ∀ i, Law (H i) c) (i : I) (x y : F i) :
    substGraph A H ⟨i,x⟩ ⟨i,y⟩ ↔ H i x y := subst_same A H i x y

theorem second_shell_on {D V q} (_free : QFree D V q) {u : ℕ} (hu : u ∈ V) (z : ℕ) :
    z ∈ BR.BRq2.ball D V u 2 \ BR.BRq2.ball D V u 1 ↔
      z ∈ V ∧ z ≠ u ∧ D u z ≠ true ∧ ∃ y ∈ V, D u y = true ∧ D y z = true :=
  mem_second_shell hu

ch_catalog_forward ball_step_on [_free, _seed]
ch_catalog_forward ball_time_on [_free, _seed, bound]
ch_catalog_forward ball_contains_seed [_free, _seed]
ch_catalog_forward ball_mono_on [_free, arcs, _s, _t, sub]
ch_catalog_forward ball_union_on [_free, _s, _t]
ch_catalog_forward ball_empty_on [_free]
ch_catalog_forward ball_add_on [_free, _seed, _bound]
ch_catalog_forward ball_split_on [_free, _seed]
ch_catalog_forward mass_on_subset [hp, sub]
ch_catalog_forward mass_on_diff [_hp, sub]
ch_catalog_forward outgoing_weight [_free, _hp]
ch_catalog_forward column_entries [_free, _hp]
ch_catalog_forward row_entries [_free, _hp]
ch_catalog_forward pushed_simplex [_surj, hp, _good]
ch_catalog_forward pushed_sum [_surj, _good]
ch_catalog_forward permutation_candidates [_long]
ch_catalog_forward subst_at_distinct [_base, _blocks, diff]
ch_catalog_forward subst_at_vertex [_base, _blocks]
ch_catalog_forward second_shell_on [_free, hu]
ch_catalog_forward LeanCH.Fisher.law_circleArc [inj, range, radius, hc]
ch_catalog_forward LeanCH.Fisher.Five.triangle_of_certificate [gt, gs, cuts, negative]
ch_catalog_forward LeanCH.Fisher.Five.triangle_of_catalog [gt, gs, reps, scans]

end
end LeanCH.Fisher.CatalogGeometry

namespace LeanCH.Fisher.CatalogFlags
open Five

theorem finite_oriented {n : ℕ} {G : CH.Digraph} (loop : CH.Loopless G n)
    (free : ¬CH.HasDirectedCycleAtMost G n 3) : Oriented (n := n) G := (noShort_laws loop free).1

theorem finite_triangle_free {n : ℕ} {G : CH.Digraph} (loop : CH.Loopless G n)
    (free : ¬CH.HasDirectedCycleAtMost G n 3) : NoTriangle (n := n) G := (noShort_laws loop free).2

theorem diagonal_relation {n : ℕ} {G : CH.Digraph} (_oriented : Oriented (n := n) G) (u : Fin n) :
    rel G u u = R.same := rel_diag G u

-- Interpret certificate sums on the vertex type of their current finite host.
theorem gram_on_graph {n : ℕ} {G : CH.Digraph} (_oriented : Oriented (n := n) G)
    {g : Gram} (valid : g.ok = true) (f : Fin n → ℕ) :
    0 ≤ ∑ a, ∑ b, g.eval (f a) (f b) := gram_sum g valid f

theorem factors_on_graph {n : ℕ} {G : CH.Digraph} (_oriented : Oriented (n := n) G)
    {g : Gram} (_valid : g.ok = true) (f : Fin n → ℕ) :
    0 ≤ ∑ a, ∑ b, cross g.factors (f a) (f b) := cross_sum g.factors f

ch_catalog_forward finite_oriented [loop, free]
ch_catalog_forward finite_triangle_free [loop, free]
ch_catalog_forward diagonal_relation [_oriented]
ch_catalog_forward gram_on_graph [_oriented, valid]
ch_catalog_forward factors_on_graph [_oriented, _valid]
ch_catalog_forward LeanCH.Fisher.Five.rel_rev [ho]
ch_catalog_forward LeanCH.Fisher.Five.rel_edge [ho]
ch_catalog_forward LeanCH.Fisher.Five.graph_tri [ho, ht]
ch_catalog_forward LeanCH.Fisher.Five.mem_allQ [h]
ch_catalog_forward LeanCH.Fisher.Five.mem_allE [h]
ch_catalog_forward LeanCH.Fisher.Five.graphQ_valid [ho, ht]
ch_catalog_forward LeanCH.Fisher.Five.graphE_valid [ho, ht]
ch_catalog_forward LeanCH.Fisher.Five.action_sum [hl, hd, hr, hf, ih, ok]
ch_catalog_forward LeanCH.Fisher.Five.atoms_sum [hl, hd, hr, hf, ih, ok]
ch_catalog_forward LeanCH.Fisher.Five.get_flag [ho]
ch_catalog_forward LeanCH.Fisher.Five.turn_flag [ho]
ch_catalog_forward LeanCH.Fisher.Five.total_negative [hn, ho, ht, h]
ch_catalog_forward LeanCH.Fisher.Five.local_of_cover [hrep, hc, hs]

end LeanCH.Fisher.CatalogFlags

import checkpoints.fisher_ssnc.GeneralizedSeymour
import checkpoints.fisher_ssnc.GrowthCoefficient
import LeanCH.BR.BRq2Ball

/-! All-q generalized Seymour and its weighted minimax consequence. The
project-facing statements use the original walk ball, out-neighborhood, and
QFree predicate on an arbitrary nonempty vertex finset. -/

namespace LeanCH.Fisher.Growth
open OAI.SeymourSecondNeighborhood LeanCH.BR.FiniteDual Classical
noncomputable section

/-- The full-radius generalized Seymour inequality for arbitrary real
nonnegative weights, with the exact coefficient at every q ≥ 3. -/
theorem all_q_ball {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : V → V → Prop} {q : ℕ} (hq : 3 ≤ q) (free : ShortFree A q)
    (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ u, coefficient q * mass w (image A {u}) ≤ mass w (ball A (q-1) {u} \ {u}) := by
  have spec := shellRoot_spec hq
  exact generalized_seymour_of_certificate (m := q/2) free (by omega) (by omega) (by omega)
    (by omega) spec.1 (coefficient_scale hq) spec.2.2.le w hw

/-- With rows pointing out, a common probability density bounds every
column of I + R(q) A + Aᵀ. -/
theorem all_q_matrix {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {A : V → V → Prop} {q : ℕ} (hq : 3 ≤ q) (free : ShortFree A q) :
    ∃ p ∈ simplex, ∀ z, p z + coefficient q * weight p (fun i => A i z) + weight p (A z) ≤ 1 :=
  matrix_of_ball free (show q-1 < q by omega) (all_q_ball hq free)

open LeanCH.BR.BRq2 (Walk QFree)
open LeanCH.BR.BRq3 (outN)
open LeanCH.BR.BR45 (inN)

private theorem walk_of_hit {D : CH.Digraph} {W : Finset ℕ} (S : Finset W) {x : W} (k : ℕ)
    (h : x ∈ ball (fun i j : W => D i j = true) k S) :
    ∃ y ∈ S, ∃ j ≤ k, Walk D W y x j := by
  induction k generalizing x with
  | zero => exact ⟨x,h,0,le_rfl,.refl _⟩
  | succ k ih =>
    rcases Finset.mem_union.mp h with old | step
    · obtain ⟨y,hy,j,hj,path⟩ := ih old
      exact ⟨y,hy,j,by omega,path⟩
    · obtain ⟨z,hz,zx⟩ := mem_image.mp step
      obtain ⟨y,hy,j,hj,path⟩ := ih hz
      exact ⟨y,hy,j+1,by omega,path.snoc x.2 zx⟩

theorem shortFree_of_qfree {D : CH.Digraph} {W : Finset ℕ} {q : ℕ} (free : QFree D W q) :
    ShortFree (fun i j : W => D i j = true) q := by
  intro u k hk hit
  obtain ⟨y,hy,j,hj,path⟩ := walk_of_hit _ k hit
  have uy : D u y = true := by simpa using hy
  exact free u (j+1) (by omega) (by omega) (.step y.2 uy path)

/-- The weighted growth theorem in the original graph's walk and vertex
set notation. Vertices at distance zero do not count toward growth. -/
theorem qfree_weighted_growth {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : QFree D W q) (w : ℕ → ℝ)
    (hw : ∀ i ∈ W, 0 ≤ w i) :
    ∃ u ∈ W, coefficient q * (∑ i ∈ outN D W u, w i) ≤
      ∑ i ∈ (LeanCH.BR.BRq2.ball D W u (q-1)).erase u, w i := by
  let : Nonempty W := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  let A (i j : W) := D i j = true
  let emb : W ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  obtain ⟨u,good⟩ := all_q_ball hq (shortFree_of_qfree free) (fun i : W => w i) (fun i => hw i i.2)
  have out : (image A {u}).map emb = outN D W u := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_filter.mpr ⟨x.2,by simpa [A,emb] using hx⟩
    · intro h
      obtain ⟨hz,arc⟩ := Finset.mem_filter.mp h
      exact Finset.mem_map.mpr ⟨⟨z,hz⟩, by simpa [A] using arc, rfl⟩
  let T := (ball A (q-1) {u} \ {u}).map emb
  have sub : T ⊆ (LeanCH.BR.BRq2.ball D W u (q-1)).erase u := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hit,ne⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨y,hy,j,hj,path⟩ := walk_of_hit {u} _ hit
    have yu := Finset.mem_singleton.mp hy
    subst y
    exact Finset.mem_erase.mpr ⟨fun he => ne (Finset.mem_singleton.mpr (Subtype.ext he)),
      LeanCH.BR.BRq2.mem_ball.mpr ⟨x.2,j,hj,path⟩⟩
  have lift : coefficient q * (∑ i ∈ outN D W u, w i) ≤ ∑ i ∈ T, w i := by
    rw [← out]
    simpa only [T, Finset.sum_map, emb, Function.Embedding.coeFn_mk, mass, A] using good
  exact ⟨u,u.2,lift.trans (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => hw i (LeanCH.BR.BRq2.ball_subset (Finset.mem_erase.mp hi).2)))⟩

/-- A shorter admissible radius uses the coefficient for its own cutoff. -/
theorem qfree_weighted_growth_at_radius {D : CH.Digraph} {W : Finset ℕ} {q L : ℕ}
    (hL : 2 ≤ L) (Lq : L < q) (hn : W.Nonempty) (free : QFree D W q) (w : ℕ → ℝ)
    (hw : ∀ i ∈ W, 0 ≤ w i) :
    ∃ u ∈ W, coefficient (L+1) * (∑ i ∈ outN D W u, w i) ≤
      ∑ i ∈ (LeanCH.BR.BRq2.ball D W u L).erase u, w i := by
  have short : QFree D W (L+1) := fun a k lo hi => free a k lo (by omega)
  simpa using qfree_weighted_growth (show 3 ≤ L+1 by omega) hn short w hw

/-- Generalized Seymour in cardinality form. -/
theorem qfree_generalized_seymour {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : QFree D W q) :
    ∃ u ∈ W, coefficient q * (outN D W u).card ≤
      ((LeanCH.BR.BRq2.ball D W u (q-1)).erase u).card := by
  simpa using qfree_weighted_growth hq hn free (fun _ => 1) (by intros; norm_num)

/-- Weighted minimax bound on a project QFree host, with the diagonal term
and both arc directions explicit. -/
theorem qfree_matrix {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : QFree D W q) :
    ∃ p : W → ℝ, p ∈ simplex ∧ ∀ z : W,
      p z + coefficient q * weight p (fun i : W => D i z = true) +
        weight p (fun i : W => D z i = true) ≤ 1 := by
  let : Nonempty W := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact all_q_matrix hq (shortFree_of_qfree free)

/-- Both degree terms are attained at the same vertex. -/
theorem qfree_degree_vertex {D : CH.Digraph} {W : Finset ℕ} {q : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : QFree D W q) :
    ∃ u ∈ W, 1 + coefficient q * (outN D W u).card + (inN D W u).card ≤ (W.card : ℝ) := by
  obtain ⟨u,hu,growth⟩ := qfree_generalized_seymour hq hn free
  let B := LeanCH.BR.BRq2.ball D W u (q-1)
  have dis : Disjoint B (inN D W u) := Finset.disjoint_left.mpr (fun _ hb hi =>
    LeanCH.BR.BRq2.no_back_arc free hu hb (by omega) (Finset.mem_filter.mp hi).2)
  have sub : B ∪ inN D W u ⊆ W := Finset.union_subset LeanCH.BR.BRq2.ball_subset (Finset.filter_subset _ _)
  have size := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis] at size
  have split : (B.erase u).card + 1 = B.card :=
    Finset.card_erase_add_one (LeanCH.BR.BRq2.self_mem_ball hu)
  change coefficient q * (outN D W u).card ≤ ((B.erase u).card : ℝ) at growth
  exact ⟨u,hu,by
    have a : ((B.erase u).card : ℝ) + 1 = B.card := by exact_mod_cast split
    have b : (B.card : ℝ) + (inN D W u).card ≤ W.card := by exact_mod_cast size
    linarith only [growth,a,b]⟩

/-- In particular, a common lower bound r on the out- and in-degrees
satisfies the exact finite-order inequality (R(q)+1)r < |W|. -/
theorem qfree_semidegree {D : CH.Digraph} {W : Finset ℕ} {q r : ℕ}
    (hq : 3 ≤ q) (hn : W.Nonempty) (free : QFree D W q)
    (lo : ∀ u ∈ W, r ≤ (outN D W u).card) (li : ∀ u ∈ W, r ≤ (inN D W u).card) :
    (coefficient q + 1) * r < (W.card : ℝ) := by
  obtain ⟨u,hu,deg⟩ := qfree_degree_vertex hq hn free
  have root := (shellRoot_spec hq).1
  have pos : 0 ≤ coefficient q := div_nonneg (by linarith) (by linarith)
  have a : (r : ℝ) ≤ (outN D W u).card := by exact_mod_cast lo u hu
  have b : (r : ℝ) ≤ (inN D W u).card := by exact_mod_cast li u hu
  linarith only [deg,b,mul_le_mul_of_nonneg_left a pos]

end
end LeanCH.Fisher.Growth

/-- info: 'LeanCH.Fisher.Growth.all_q_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.all_q_ball

/-- info: 'LeanCH.Fisher.Growth.all_q_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.all_q_matrix

/-- info: 'LeanCH.Fisher.Growth.shortFree_of_qfree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.shortFree_of_qfree

/-- info: 'LeanCH.Fisher.Growth.qfree_weighted_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_weighted_growth

/-- info: 'LeanCH.Fisher.Growth.qfree_weighted_growth_at_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_weighted_growth_at_radius

/-- info: 'LeanCH.Fisher.Growth.qfree_generalized_seymour' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_generalized_seymour

/-- info: 'LeanCH.Fisher.Growth.qfree_matrix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_matrix

/-- info: 'LeanCH.Fisher.Growth.qfree_degree_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_degree_vertex

/-- info: 'LeanCH.Fisher.Growth.qfree_semidegree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.Growth.qfree_semidegree

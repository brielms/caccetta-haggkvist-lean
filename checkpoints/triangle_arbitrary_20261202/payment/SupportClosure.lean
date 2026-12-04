import checkpoints.compromise_generic_20261201.cg_SeymourThree

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- A balanced distribution on full neutral rows induces an outgoing-closed
set of vertices hit by the support. Every member is hit in both layers. -/
theorem supported_heads_closed (di : ∀ u v, A u v → ¬A v u)
    (tri : ∀ u v w, A u v → A v w → ¬A w u)
    (p : V → ℝ) (nn : ∀ u, 0≤p u)
    (bal : ∀ x, incomingMass (outN A) p x=incomingMass (second A) p x)
    (full : ∀ u, 0<p u → second A u=neutral A u)
    (live : ∃ u, 0<p u ∧ (outN A u).Nonempty) :
    ∃ K : Finset V, K.Nonempty ∧ (∀ v, v∈K ↔ ∃ u, 0<p u ∧ A u v) ∧
      (∀ v∈K, ∃ u, 0<p u ∧ v∈second A u) ∧ (∀ v∈K, ∀ x, A v x → x∈K) := by
  classical
  let K := univ.filter (fun v => ∃ u, 0<p u ∧ A u v)
  have membership (v : V) : v∈K ↔ ∃ u, 0<p u ∧ A u v := by simp [K]
  obtain ⟨a,pa,x,hx⟩ := live
  refine ⟨K,⟨x,(membership x).mpr ⟨a,pa,(mem_outN ..).mp hx⟩⟩,membership,?_,?_⟩
  · intro v hv
    obtain ⟨u,pu,uv⟩ := (membership v).mp hv
    exact transfer_support (outN A) (second A) p nn (fun x => (bal x).le) pu ((mem_outN ..).mpr uv)
  · intro v hv z vz
    obtain ⟨u,pu,uv⟩ := (membership v).mp hv
    by_contra outside
    have noHead : ¬A u z := fun uz => outside ((membership z).mpr ⟨u,pu,uz⟩)
    have noNeutral : z∉neutral A u := by
      intro hz
      have hs := (full u pu).symm ▸ hz
      obtain ⟨t,pt,hit⟩ := transfer_support (second A) (outN A) p nn (fun x => (bal x).ge) pu hs
      exact outside ((membership z).mpr ⟨t,pt,(mem_outN ..).mp hit⟩)
    have zu : z≠u := fun e => di u v uv (e ▸ vz)
    exact noNeutral ((RowReplacement.neutral_iff ..).mpr ⟨zu,tri _ _ _ uv vz,noHead⟩)

/-- If the indegree floor is tight enough to make every neutral class small,
then in a graph with no proper nonempty outgoing-closed set, every vertex has
both a parent and a strict two-step predecessor attaining the exact floor. -/
theorem floor_hits_every_vertex [Nonempty V] {d : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (floor : ∀ u, Fintype.card V≤1+2*d+(inN A u).card)
    (irreducible : ∀ K : Finset V, K.Nonempty → (∀ v∈K, ∀ x, A v x → x∈K) → K=univ) :
    ∀ v, (∃ u, 1+2*d+(inN A u).card=Fintype.card V ∧ second A u=neutral A u ∧ A u v) ∧
         (∃ u, 1+2*d+(inN A u).card=Fintype.card V ∧ second A u=neutral A u ∧ v∈second A u) := by
  classical
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card=Fintype.card V := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card≤(outN A u).card := by
    rw [g.degree]; have := parts u; have := floor u; omega
  have sub := second_subset_neutral g.triangle
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A g.digon (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pu : 0<p u) : second A u=neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have tight (u : V) (pu : 0<p u) : 1+2*d+(inN A u).card=Fintype.card V := by
    have e := good u pu
    rw [full u pu,g.degree] at e
    rw [←parts u,e]; omega
  have live : ∃ u, 0<p u ∧ (outN A u).Nonempty := by
    obtain ⟨u,_,pu⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
      (show 0<∑ x,p x by rw [hp.2]; norm_num)
    exact ⟨u,pu,card_pos.mp ((g.degree u).symm ▸ pos)⟩
  obtain ⟨K,ne,first,secondHit,closed⟩ := supported_heads_closed g.digon g.triangle p hp.1 bal full live
  have all := irreducible K ne closed
  intro v
  have hv : v∈K := all ▸ mem_univ v
  obtain ⟨u,pu,uv⟩ := (first v).mp hv
  obtain ⟨t,pt,tv⟩ := secondHit v hv
  exact ⟨⟨u,tight u pu,full u pu,uv⟩,⟨t,tight t pt,full t pt,tv⟩⟩

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.floor_hits_every_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.floor_hits_every_vertex

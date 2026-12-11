import checkpoints.direct_capstone.DirectCH.CubicFork

/-! # Four selected rows and columns at cutoff three

The first-layer and terminal patterns occupy all eight vertices.
Four column neighborhoods are pairwise disjoint. The choice of four
rows with pairwise disjoint neighborhoods depends on a single arc.
Their indicators give paired integer certificates.
-/

set_option autoImplicit false

namespace LeanCH.DirectCapstone
open Finset
noncomputable section

namespace CycleExterior
variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]

private def Apart (D : V → V → Prop) (a b : V) : Prop :=
  ∀ z, D a z → D b z → False

private lemma four_apart (out : ∀ u, ∃ v, D u v) {a b c d : V}
    (ab : Apart D a b) (ac : Apart D a c) (ad : Apart D a d)
    (bc : Apart D b c) (bd : Apart D b d) (cd : Apart D c d) :
    ∃ R : Finset V, R.card = 4 ∧ ∀ z, (inN D z ∩ R).card ≤ 1 := by
  have ne {u v : V} (h : Apart D u v) : u ≠ v := by
    intro eq
    obtain ⟨z, ez⟩ := out u
    exact h z ez (eq ▸ ez)
  refine ⟨{a, b, c, d}, by simp [ne ab, ne ac, ne ad, ne bc, ne bd, ne cd], ?_⟩
  intro z
  refine card_le_one.mpr fun u hu v hv => ?_
  obtain ⟨eu, hu⟩ := mem_inter.mp hu
  obtain ⟨ev, hv⟩ := mem_inter.mp hv
  have uz := mem_inN.mp eu
  have vz := mem_inN.mp ev
  simp only [mem_insert, mem_singleton] at hu hv
  unfold Apart at ab ac ad bc bd cd
  grind

private lemma four_certificate (hm : 2 ≤ Fintype.card V)
    (rows : ∃ R : Finset V, R.card = 4 ∧ ∀ z, (inN D z ∩ R).card ≤ 1)
    (cols : ∃ C : Finset V, C.card = 4 ∧ ∀ z, (outN D z ∩ C).card ≤ 1) :
    DegreeProduct D 3 := by
  obtain ⟨R, hR, hr⟩ := rows
  obtain ⟨C, hC, hc⟩ := cols
  let w := fun (S : Finset V) (i : V) => if i ∈ S then 1 else 0
  have mass (N S : Finset V) : ∑ i ∈ N, w S i = (N ∩ S).card := by
    unfold w
    rw [← sum_filter, filter_mem_eq_inter]
    simp
  have one (S : Finset V) (i : V) : w S i ≤ 1 := by unfold w; split <;> omega
  refine DegreeProduct.of_integer_certificate hm (w R) (w C) (by simp [mass, hR, hC]) ?_ ?_
  · intro i
    rw [mass, mass, univ_inter, hR]
    have := hc i
    have := one R i
    omega
  intro j
  rw [mass, mass, univ_inter, hC]
  have := hr j
  have := one C j
  omega

namespace Ends
variable {x h t j p b u v : V}

private lemma cover (F : Ends D 3 x h t j p b b p u v) (z : V) :
    z = x ∨ z = h ∨ z = t ∨ z = j ∨ z = p ∨ z = b ∨ z = u ∨ z = v := by
  obtain ⟨i, hi, hz⟩ := F.all z
  interval_cases i
  · exact Or.inl (show x = z from (mem_cycleLayer.mp hz).1).symm
  · have e := mem_outN.mpr ((first_layer_iff F.hq F.free F.all).mp hz)
    rw [F.heads, mem_insert, mem_insert, mem_singleton] at e
    tauto
  · rw [F.pair, mem_insert, mem_singleton] at hz
    tauto
  have e := mem_inN.mpr ((last_layer_iff F.all F.free).mp hz)
  rw [F.pred, mem_insert, mem_singleton] at e
  tauto

private lemma initial_rows (F : Ends D 3 x h t j p b b p u v) :
    (∀ z, D h z → z = t ∨ z = p) ∧
    (∀ z, D z t → z = x ∨ z = h) ∧
    (¬ D b p → ∀ z, D b z → z = h ∨ z = u) := by
  have xh : D x h := mem_outN.mp (by simp [F.heads])
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  have irr := isQFree_irrefl (by decide : 1 ≤ 3) F.free
  have asym (a c : V) (e : D a c) : ¬ D c a := isQFree_asym (by decide) F.free e
  have tri (a c d : V) (e : D a c) (f : D c d) : ¬ D d a := isQFree_no_tri (by decide) F.free e f
  have bt : ¬ D b t := fun e => tri _ _ _ e F.tj F.jB
  refine ⟨?_, ?_, ?_⟩
  · intro z e
    rcases F.cover z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (asym _ _ xh e).elim
    · exact (irr _ e).elim
    · exact Or.inl rfl
    · exact (F.miss e).elim
    · exact Or.inr rfl
    · exact (asym _ _ F.bh e).elim
    · exact (tri _ _ _ xh e F.ux).elim
    exact (tri _ _ _ xh e F.vx).elim
  · intro z e
    rcases F.cover z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (irr _ e).elim
    · exact (asym _ _ F.tj e).elim
    · exact (asym _ _ F.tA e).elim
    · exact (bt e).elim
    · exact ((F.top _ F.ux).2 e).elim
    exact ((F.top _ F.vx).2 e).elim
  intro no z e
  rcases F.cover z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (tri _ _ _ xj F.jB e).elim
  · exact Or.inl rfl
  · exact (bt e).elim
  · exact (asym _ _ F.jB e).elim
  · exact (no e).elim
  · exact (irr _ e).elim
  · exact Or.inr rfl
  exact (F.notBV e).elim

/-- The selected columns are b,t,x,u. If b points to p, select the
rows j,h,v,p. Otherwise select j,h,b,u. -/
theorem three_certificate (F : Ends D 3 x h t j p b b p u v)
    (hm : 2 ≤ Fintype.card V) : DegreeProduct D 3 := by
  have xh : D x h := mem_outN.mp (by simp [F.heads])
  have xj : D x j := mem_outN.mp (by simp [F.heads])
  have irr := isQFree_irrefl (by decide : 1 ≤ 3) F.free
  have asym {a c : V} (e : D a c) : ¬ D c a := isQFree_asym (by decide) F.free e
  have tri {a c d : V} (e : D a c) (f : D c d) : ¬ D d a := isQFree_no_tri (by decide) F.free e f
  have ne {a c : V} (e : D a c) : c ≠ a := by intro eq; subst c; exact irr _ e
  have tb : t ≠ b := by
    intro eq
    have e := F.tj
    rw [eq] at e
    exact asym e F.jB
  have xb : x ≠ b := by
    intro eq
    rw [eq] at xj
    exact asym xj F.jB
  have ub := ne F.bu
  have other (a : V) : ∃ c, a ≠ c := by
    by_cases eq : a = t
    · exact ⟨b, eq ▸ tb⟩
    exact ⟨t, eq⟩
  have out (a : V) : ∃ c, D a c := by
    obtain ⟨r, nr⟩ := other a
    obtain ⟨c, e, _⟩ := F.sep a r nr
    exact ⟨c, e⟩
  have inc (a : V) : ∃ c, revAdj D a c := by
    obtain ⟨r, nr⟩ := other a
    obtain ⟨c, e, _⟩ := F.rev a r nr
    exact ⟨c, e⟩
  have only (z : V) (e : D j z) : z = b := by
    have h := mem_outN.mpr e
    rwa [F.jrow, mem_singleton] at h
  have alone (z : V) (e : D z b) : z = j := by
    by_contra nj
    obtain ⟨r, er, nr⟩ := F.sep j z (Ne.symm nj)
    exact nr ((only r er).symm ▸ e)
  have disj (a c : V) (e : D a c) (nc : c ≠ b) : Apart D j a := by
    intro z jz az
    have aj := alone a ((only z jz) ▸ az)
    exact nc (only c (aj ▸ e))
  have disj' (a : V) (na : a ≠ b) : Apart (revAdj D) b a := by
    intro z bz az
    exact na (only a ((alone z bz) ▸ (show D z a from az)))
  obtain ⟨hr, tc, br⟩ := F.initial_rows
  have hu : Apart D h u := by
    intro z hz uz
    rcases hr z hz with rfl | rfl
    · exact (F.top _ F.ux).2 uz
    exact asym F.pu uz
  have hp : Apart D h p := by
    intro z hz pz
    rcases hr z hz with rfl | rfl
    · exact asym F.tA pz
    exact irr _ pz
  have tx : Apart (revAdj D) t x := by
    intro z tz xz
    exact (F.top _ xz).2 tz
  have tu : Apart (revAdj D) t u := by
    intro z tz uz
    rcases tc z tz with rfl | rfl
    · exact asym F.ux uz
    exact tri F.ux xh uz
  have xu : Apart (revAdj D) x u := by
    intro z xz uz
    have h := mem_inN.mpr (show D z x from xz)
    rw [F.pred, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl
    · exact irr _ uz
    exact asym F.uv uz
  refine four_certificate hm ?_ (four_apart inc (disj' t tb) (disj' x xb)
    (disj' u ub) tx tu xu)
  by_cases bp : D b p
  · have hv : Apart D h v := by
      intro z hz vz
      have h := mem_outN.mpr vz
      rw [F.vrow, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact asym xh hz
      exact F.miss hz
    have vp : Apart D v p := by
      intro z vz pz
      have h := mem_outN.mpr vz
      rw [F.vrow, mem_insert, mem_singleton] at h
      rcases h with rfl | rfl
      · exact tri xh F.hA pz
      exact tri F.jB bp pz
    exact four_apart out (disj h p F.hA F.pb) (disj v x F.vx xb) (disj p u F.pu ub) hv hp vp
  have hb : Apart D h b := by
    intro z hz bz
    rcases hr z hz with rfl | rfl
    · exact tri F.tj F.jB bz
    exact bp bz
  have bu : Apart D b u := by
    intro z bz uz
    rcases br bp z bz with rfl | rfl
    · exact (F.top _ F.ux).1 uz
    exact irr _ uz
  exact four_apart out (disj h p F.hA F.pb) (disj b u F.bu ub) (disj u x F.ux xb) hb hu bu

end Ends
end CycleExterior
/-- No maximal critical obstruction at cutoff three has the two
terminal pairs and first-layer fork. -/
theorem PurePSDCriticalObstruction.no_ends_three {q m : ℕ}
    (P : PurePSDCriticalObstruction q m) (hq : q = 3) (hm : m = 2 * q + 2)
    {x h t j A B b p u v : Fin m}
    (F : let _ := P.decAdj; CycleExterior.Ends P.adj q x h t j A B b p u v) : False := by
  subst q
  let _ := P.decAdj
  dsimp only at F
  have ap : A = p := F.viaA
  have bb : B = b := F.viaB
  subst A
  subst B
  exact P.toPurePSDCriticalCore.not_degreeProduct (F.three_certificate (by simp; omega))

end

end LeanCH.DirectCapstone

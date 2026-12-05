import checkpoints.laws_external_20261130.results.ext_return_shield

namespace LeanCH.BR.ExtNearCycle
open Finset BRq2 BRq3 ExtLawSF2Diag

/-- In a positive-outdegree q-free graph on at most q+2 vertices every
vertex reaches an internal outdegree-one vertex in at most three steps. -/
theorem reach_one {D : CH.Digraph} {C : Finset ℕ} {q : ℕ}
    (free : QFree D C q) (q4 : 4 ≤ q) (size : C.card ≤ q + 2)
    (pos : ∀ v ∈ C, 1 ≤ (outN D C v).card) {v : ℕ} (vc : v ∈ C) :
    ∃ z ∈ C, (outN D C z).card=1 ∧ ∃ n ≤ 3, Walk D C v z n := by
  classical
  have existsWalk : ∃ n, ∃ c, 1 ≤ n ∧ Walk D C c c n := by
    by_contra! absent
    have all : QFree D C C.card := fun c n n1 _ => absent n c n1
    obtain ⟨s,sc,stop⟩ := exists_sink all ⟨v,vc⟩ le_rfl
    obtain ⟨y,hy⟩ := card_pos.mp (pos s sc)
    exact stop y (mem_outN.mp hy).1 (mem_outN.mp hy).2
  let g := Nat.find existsWalk
  obtain ⟨c,g1,w⟩ := Nat.find_spec existsWalk
  change 1 ≤ g at g1
  change Walk D C c c g at w
  have minimal : ∀ z n, 1 ≤ n → n<g → ¬Walk D C z z n :=
    fun z n n1 ng walk => Nat.find_min existsWalk ng ⟨z,n1,walk⟩
  have qg : q<g := by by_contra! le; exact free c g g1 le w
  obtain ⟨F,_,per,arc⟩ := periodic_of_closed (by omega : 2 ≤ g) w
  let H := (range g).image F
  have hc : H ⊆ C := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have := (arc (i+g-1)).1
    rwa [show i+g-1+1=i+g by omega,per] at this
  have hcard : H.card=g := cycle_card arc minimal per (by omega)
  have many (a b : ℕ) : F (a+g*b)=F a := by
    induction b with
    | zero => simp
    | succ b ih => simpa only [Nat.mul_succ,←Nat.add_assoc,per] using ih
  have shift (i d : ℕ) : F (i%g+d)=F (i+d) := by
    have id := Nat.mod_add_div i g
    rw [←many (i%g+d) (i/g),show i%g+d+g*(i/g)=i+d by omega]
  have fh (i : ℕ) : F i ∈ H := by
    refine mem_image.mpr ⟨i%g,mem_range.mpr (Nat.mod_lt _ (by omega)),?_⟩
    simpa using shift i 0
  have window {i n z} (zh : z ∈ H) (road : Walk D C (F i) z n) (n1 : 1 ≤ n) :
      ∃ d, 1 ≤ d ∧ d ≤ n ∧ F (i+d)=z := by
    obtain ⟨j,hj,rep⟩ := mem_image.mp zh
    have same : F (i%g)=F i := by simpa using shift i 0
    obtain ⟨d,d1,dl,eq⟩ := F_reach arc minimal per (Nat.mod_lt i (by omega : 0<g))
      ⟨j,mem_range.mp hj,rep⟩ (same.symm ▸ road) n1
    exact ⟨d,d1,dl,(shift i d).symm.trans eq⟩
  have single (i) (internal : outN D C (F i) ⊆ H) : (outN D C (F i)).card=1 := by
    have sub : outN D C (F i) ⊆ {F (i+1)} := by
      intro z hz
      obtain ⟨d,d1,dl,eq⟩ := window (internal hz) (.step (mem_outN.mp hz).1 (mem_outN.mp hz).2 (.refl _)) le_rfl
      have id : d=1 := by omega
      exact mem_singleton.mpr (id ▸ eq.symm)
    have upper := (card_le_card sub).trans (card_singleton _).le
    exact Nat.le_antisymm upper (pos _ (hc (fh _)))
  have finish (y) (yh : y ∈ H) : ∃ z ∈ C, (outN D C z).card=1 ∧ ∃ n ≤ 2, Walk D C y z n := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp yh
    by_cases good : outN D C (F i) ⊆ H
    · exact ⟨F i,hc (fh i),single i good,0,by decide,.refl _⟩
    obtain ⟨t,ti,th⟩ := not_subset.mp good
    have tc := (mem_outN.mp ti).1
    have rest : C \ H = {t} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨tc,th⟩))
      rw [card_sdiff_of_subset hc,card_singleton,hcard]
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (pos t tc)
    have xh : x ∈ H := by
      by_contra no
      have mem : x ∈ C \ H := mem_sdiff.mpr ⟨(mem_outN.mp hx).1,no⟩
      rw [rest,mem_singleton] at mem
      subst x
      exact free t 1 (by decide) (by omega) (.step tc (mem_outN.mp hx).2 (.refl _))
    have good2 : outN D C (F (i+2)) ⊆ H := by
      intro z hz
      by_contra no
      have mem : z ∈ C \ H := mem_sdiff.mpr ⟨(mem_outN.mp hz).1,no⟩
      rw [rest,mem_singleton] at mem
      subst z
      obtain ⟨d,d1,dl,dx⟩ := window xh (.step tc (mem_outN.mp ti).2
        (.step (mem_outN.mp hx).1 (mem_outN.mp hx).2 (.refl _))) (by decide)
      obtain ⟨e,e1,el,ex⟩ := window xh (.step tc (mem_outN.mp hz).2
        (.step (mem_outN.mp hx).1 (mem_outN.mp hx).2 (.refl _))) (by decide)
      exact F_inj arc minimal (by omega : i+d < i+2+e) (by omega) (dx.trans ex.symm)
    exact ⟨F (i+2),hc (fh _),single _ good2,2,le_rfl,F_walk arc i 2⟩
  by_cases vh : v ∈ H
  · obtain ⟨z,zc,one,n,nb,walk⟩ := finish v vh
    exact ⟨z,zc,one,n,by omega,walk⟩
  obtain ⟨x,hx⟩ := card_pos.mp (pos v vc)
  have xh : x ∈ H := by
    by_contra no
    have rest : C \ H = {v} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨vc,vh⟩))
      rw [card_sdiff_of_subset hc,card_singleton,hcard]
      omega
    have mem : x ∈ C \ H := mem_sdiff.mpr ⟨(mem_outN.mp hx).1,no⟩
    rw [rest,mem_singleton] at mem
    subst x
    exact free v 1 (by decide) (by omega) (.step vc (mem_outN.mp hx).2 (.refl _))
  obtain ⟨z,zc,one,n,nb,walk⟩ := finish x xh
  exact ⟨z,zc,one,n+1,by omega,.step (mem_outN.mp hx).1 (mem_outN.mp hx).2 walk⟩

#print axioms reach_one
end LeanCH.BR.ExtNearCycle

import checkpoints.compromise_eleven_20261201.el_FlagFrame
import checkpoints.compromise_eleven_20261201.el_FlagPattern

namespace CH.CompromiseEleven.Flags
open Finset CH.CompromiseSeven

theorem sorted_four {V : Type*} [DecidableEq V] (T : Finset V) (colour : V → Nat) (size : T.card = 4) :
    ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      colour a ≤ colour b ∧ colour b ≤ colour c ∧ colour c ≤ colour d ∧ T = {a,b,c,d} := by
  obtain ⟨a,ha,amin⟩ := exists_min_image T colour (card_pos.mp (by omega))
  let S := T.erase a
  have s3 : S.card = 3 := by dsimp [S]; rw [card_erase_of_mem ha,size]
  obtain ⟨b,hb,bmin⟩ := exists_min_image S colour (card_pos.mp (by omega))
  let U := S.erase b
  have s2 : U.card = 2 := by dsimp [U]; rw [card_erase_of_mem hb,s3]
  obtain ⟨c,hc,cmin⟩ := exists_min_image U colour (card_pos.mp (by omega))
  have s1 : (U.erase c).card = 1 := by rw [card_erase_of_mem hc,s2]
  obtain ⟨d, hd⟩ := card_eq_one.mp s1
  have hdu : d ∈ U.erase c := hd.symm ▸ mem_singleton_self _
  have hds := (mem_erase.mp (mem_erase.mp hdu).2).2
  have hcs := (mem_erase.mp hc).2
  refine ⟨a,b,c,d,(mem_erase.mp hb).1.symm,(mem_erase.mp hcs).1.symm,(mem_erase.mp hds).1.symm,
    (mem_erase.mp hc).1.symm,(mem_erase.mp (mem_erase.mp hdu).2).1.symm,(mem_erase.mp hdu).1.symm,
    amin b (mem_erase.mp hb).2,bmin c hcs,cmin d (mem_erase.mp hdu).2,?_⟩
  calc T = insert a S := (insert_erase ha).symm
       _ = insert a (insert b U) := by rw [show insert b U = S from insert_erase hb]
       _ = {a,b,c,d} := by rw [←insert_erase hc,hd]

theorem quad_sum {V : Type*} [DecidableEq V] (f : Finset V → V → V → ℤ)
    (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (∑ v ∈ ({a,b,c,d} : Finset V), ∑ u ∈ ({a,b,c,d} : Finset V).erase v,
      f (({a,b,c,d} : Finset V).erase v) u v) =
      f {a,c,d} a b +
      f {a,b,d} a c +
      f {a,b,c} a d +
      f {b,c,d} b a +
      f {a,b,d} b c +
      f {a,b,c} b d +
      f {b,c,d} c a +
      f {a,c,d} c b +
      f {a,b,c} c d +
      f {b,c,d} d a +
      f {a,c,d} d b +
      f {a,b,d} d c := by
  simp [ab,ac,ad,bc,bd,cd,erase_insert_of_ne]
  ring

variable {V : Type} [Fintype V] [DecidableEq V] {adj : V → V → Prop} [DecidableRel adj]

theorem allowed_in_frame (H : Amb11 adj) (y : V) (top : TopFrame adj y) {u v : V}
    (hv : v ∈ population y) (uv : adj u v) : allowedArc (shade adj y u) (shade adj y v) = true := by
  have first (x : V) : shade adj y x = 0 ↔ adj y x := by
    unfold shade; split_ifs <;> simp_all
  have parent (p : shade adj y v = 3) : adj v y := by
    have h := population_partition H y top
    rw [←h] at hv
    rcases mem_union.mp hv with hh | inn
    · rcases mem_union.mp hh with ar | col
      · rcases mem_union.mp ar with row | ret
        · have := (first v).mpr ((mem_outN _ _ _).mp row); omega
        · have z := (mem_filter.mp ret).1
          have r := (mem_filter.mp ret).2
          simp [shade,((mem_second _ _ _).mp z).2.1,z,r] at p
      · have z := (mem_sdiff.mp col).1
        simp [shade,((mem_second _ _ _).mp z).2.1,z] at p
        split_ifs at p <;> omega
    · exact (mem_inN _ _ _).mp inn
  have non (h : shade adj y u = 2) : uu adj y u = 0 := by
    unfold shade at h; split_ifs at h <;> omega
  have ban1 : ¬(shade adj y u = 0 ∧ shade adj y v = 3) :=
    fun h => H.noTri y u v ((first u).mp h.1) uv (parent h.2)
  have ban2 : ¬(shade adj y u = 2 ∧ shade adj y v = 0) := by
    intro h
    have positive : 0 < uu adj y u := card_pos.mpr ⟨v,mem_inter.mpr ⟨(mem_outN _ _ _).mpr uv,
      (mem_outN _ _ _).mpr ((first v).mp h.2)⟩⟩
    have := non h.1
    omega
  simp [allowedArc]
  tauto

theorem legal_mode_triangle (H : Amb11 adj) (u v w : V) :
    noTriangle (mode adj u v) (mode adj u w) (mode adj v w) = true := by
  have one (x y : V) : mode adj x y = 1 ↔ adj x y := by
    unfold mode; split_ifs <;> simp_all
  have two (x y : V) : mode adj x y = 2 ↔ adj y x := by
    unfold mode; split_ifs <;> simp_all [H.noDigon]
  have forward := H.noTri u v w
  have back := H.noTri u w v
  simp [noTriangle,one,two]
  tauto

theorem legal_mode_pair (H : Amb11 adj) (y : V) (top : TopFrame adj y) {u v : V}
    (hu : u ∈ population y) (hv : v ∈ population y) :
    allowedPair (shade adj y u) (shade adj y v) (mode adj u v) = true := by
  by_cases uv : adj u v
  · simp [allowedPair,mode,uv,allowed_in_frame H y top hv uv]
  · by_cases vu : adj v u
    · simp [allowedPair,mode,uv,vu,allowed_in_frame H y top hu vu]
    · simp [allowedPair,mode,uv,vu]

omit [Fintype V] [DecidableEq V] in
theorem mode_self (lo : ∀ x, ¬ adj x x) (u : V) : mode adj u u = 0 := by simp [mode,lo]

def rawTerm (rho : Nat) (colour : V → Nat) (S : Finset V) (u v : V) : ℤ :=
  let w := weights rho (sampleKey adj colour S u)
  constant rho (colour u) w + (∑ x ∈ S, effect w (colour u) (colour x) (mode adj u x)) +
    29*effect w (colour u) (colour v) (mode adj u v)

theorem raw_on_three (H : Amb11 adj) (rho : Nat) (colour : V → Nat) (S : Finset V)
    (u b c v : V) (ub : u ≠ b) (uc : u ≠ c) (bc : b ≠ c) (hs : S = {u,b,c}) :
    rawTerm (adj := adj) rho colour S u v =
      rootedTerm rho (colour u) (colour b) (colour c) (colour v)
        (mode adj u b) (mode adj u c) (mode adj b c) (mode adj u v) := by
  subst S
  have erase : ({u,b,c} : Finset V).erase u = {b,c} := erase_insert (by simp [ub,uc])
  have k := sampleKey_pair H.noDigon colour _ u b c bc erase
  simp [rawTerm,rootedTerm,k,populationKey,mode_self H.loopless,ub,uc,bc]
  ring

theorem score_on_four (H : Amb11 adj) (rho : Nat) (colour : V → Nat)
    (a b c d : V) (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    (∑ v ∈ ({a,b,c,d} : Finset V), ∑ u ∈ ({a,b,c,d} : Finset V).erase v,
      rawTerm (adj := adj) rho colour (({a,b,c,d} : Finset V).erase v) u v) =
    sampleScore rho (colour a) (colour b) (colour c) (colour d)
      (mode adj a b) (mode adj a c) (mode adj a d) (mode adj b c) (mode adj b d) (mode adj c d) := by
  rw [quad_sum _ a b c d ab ac ad bc bd cd]
  have e01 := raw_on_three H rho colour {a,c,d} a c d b ac ad cd rfl
  have e02 := raw_on_three H rho colour {a,b,d} a b d c ab ad bd rfl
  have e03 := raw_on_three H rho colour {a,b,c} a b c d ab ac bc rfl
  have e10 := raw_on_three H rho colour {b,c,d} b c d a bc bd cd rfl
  have e12 := raw_on_three H rho colour {a,b,d} b a d c (ab).symm bd ad (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e13 := raw_on_three H rho colour {a,b,c} b a c d (ab).symm bc ac (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e20 := raw_on_three H rho colour {b,c,d} c b d a (bc).symm cd bd (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e21 := raw_on_three H rho colour {a,c,d} c a d b (ac).symm cd ad (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e23 := raw_on_three H rho colour {a,b,c} c a b d (ac).symm (bc).symm ab (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e30 := raw_on_three H rho colour {b,c,d} d b c a (bd).symm (cd).symm bc (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e31 := raw_on_three H rho colour {a,c,d} d a c b (ad).symm (cd).symm ac (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  have e32 := raw_on_three H rho colour {a,b,d} d a b c (ad).symm (bd).symm ab (by ext x; simp only [mem_insert,mem_singleton]; tauto)
  rw [e01,e02,e03,e10,e12,e13,e20,e21,e23,e30,e31,e32]
  simp only [sampleScore,reverse_mode H.noDigon]

end CH.CompromiseEleven.Flags

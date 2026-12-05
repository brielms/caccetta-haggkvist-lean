import checkpoints.laws_external_20261130.results.ext_fourth_dip
import LeanCH.BR.BRq4All

namespace LeanCH.BR.ExtMarkedPuncture
open Finset BRq2 BRq3
open ExtTightDipAndWindow (bfs bfs_disj bfs_sub bfs_step bfs_depth)

theorem marked_capacity {F : CH.Digraph} {W J : Finset ℕ} {q r d c : ℕ}
    (hq : 1 ≤ q) (growth : Ball q d) (free : QFree F W q) (reg : ∀ v ∈ W, d ≤ (outN F W v).card)
    (sub : J ⊆ W) (high : ∀ v ∈ J, r ≤ (outN F W v).card)
    (size : W.card ≤ d * (q - 1) + 1 + (c + d)) :
    J.card*(r-d) ≤ W.card*c := by
  classical
  have incoming : ∀ z ∈ W, (BR45.inN F W z).card ≤ c+d := by
    intro z hz
    have sub' : BR45.inN F W z ⊆ W \ ball F W z (q-1) := by
      intro x hx
      obtain ⟨xw,xz⟩ := BR45.mem_inN.mp hx
      exact mem_sdiff.mpr ⟨xw,fun xb => no_back_arc free hz xb (by omega) xz⟩
    have h := card_le_card sub'
    rw [card_sdiff_of_subset ball_subset] at h
    have := BR45.ball_of_min growth free reg z hz
    omega
  let surplus := fun v => (outN F W v).card-d
  have hlo : J.card*(r-d) ≤ ∑ v ∈ W, surplus v := by
    calc
      J.card*(r-d) = ∑ _v ∈ J, (r-d) := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ v ∈ J, surplus v := sum_le_sum (fun v hv => Nat.sub_le_sub_right (high v hv) d)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have heq : (∑ v ∈ W, surplus v) + W.card*d = ∑ v ∈ W, (outN F W v).card := by
    have hc : (∑ _v ∈ W, d) = W.card*d := sum_const_nat (fun _ _ => rfl)
    rw [← hc, ← sum_add_distrib]
    exact sum_congr rfl (fun v hv => Nat.sub_add_cancel (reg v hv))
  have hcap : (∑ v ∈ W, (outN F W v).card) ≤ W.card*(c+d) := by
    calc
      _ = ∑ v ∈ W, (BR45.inN F W v).card := Compose.ThinRigid.sum_out_eq_sum_in F W
      _ ≤ ∑ _v ∈ W, (c+d) := sum_le_sum incoming
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have h := show W.card*(c+d) = W.card*c+W.card*d by ring
  omega


/-- If all members of a retained terminal set have positive internal degree, their
individual shortages can be filled while retaining the earlier high rows. -/
theorem marked_completion_cut {D : CH.Digraph} {U S H : Finset ℕ} {q d r t c M : ℕ}
    (hq : 1 ≤ q) (growth : Ball q d) (free : QFree D (U ∪ S) q) (hd : 1 ≤ d) (ht : 1 ≤ t)
    (disj : Disjoint U S) (hs : H ⊆ U)
    (core : ∀ v ∈ U, d ≤ (outN D (U ∪ S) v).card)
    (retained : ∀ z ∈ S, t ≤ (outN D (U ∪ S) z).card)
    (high : ∀ h ∈ H, r ≤ (outN D (U ∪ S) h).card)
    (order : U.card + S.card + S.card * (d - t) ≤ M)
    (ballCap : M ≤ d * (q - 1) + 1 + (c + d))
    (margin : M * c < H.card * (r - d)) : False := by
  classical
  have pos : ∀ v ∈ U ∪ S, 1 ≤ (outN D (U ∪ S) v).card := by
    intro v hv
    rcases mem_union.mp hv with hu | hz
    · exact hd.trans (core v hu)
    · exact ht.trans (retained v hz)
  obtain ⟨F,W,hf,reg,hcard,_,_,_,marked⟩ :=
    BRsGen.exists_deficiency_completion_marked (d := d) free pos
  obtain ⟨J,jw,hJ,hj,_⟩ := marked H r (hs.trans subset_union_left) high
  have zero : ∑ v ∈ U, (d-(outN D (U ∪ S) v).card) = 0 :=
    sum_eq_zero (fun v hv => Nat.sub_eq_zero_of_le (core v hv))
  have cost : ∑ v ∈ S, (d-(outN D (U ∪ S) v).card) ≤ S.card*(d-t) := by
    calc
      _ ≤ ∑ _v ∈ S, (d-t) := sum_le_sum (fun v hv => Nat.sub_le_sub_left (retained v hv) d)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  rw [card_union_of_disjoint disj, sum_union disj, zero, zero_add] at hcard
  have wm : W.card ≤ M := by omega
  have lim := marked_capacity hq growth hf reg jw hj (wm.trans ballCap)
  have a := Nat.mul_le_mul_right (r-d) hJ
  have z := Nat.mul_le_mul_right c wm
  omega

noncomputable def puncture (D : CH.Digraph) (V : Finset ℕ) (u k : ℕ) :=
  (Icc 1 k).biUnion (bfs D V u)

theorem puncture_card {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} :
    (puncture D V u k).card = ∑ i ∈ Icc 1 k, (bfs D V u i).card :=
  card_biUnion (fun a _ b _ hab => bfs_disj a b hab)

theorem puncture_step {D : CH.Digraph} {V : Finset ℕ} {u k q : ℕ}
    (free : QFree D V q) (hu : u ∈ V) (hk : k + 1 ≤ q) {v x : ℕ}
    (hv : v ∈ puncture D V u k) (hx : x ∈ outN D V v) :
    x ∈ puncture D V u (k+1) := by
  obtain ⟨i,hi,iv⟩ := mem_biUnion.mp hv
  obtain ⟨i1,ik⟩ := mem_Icc.mp hi
  obtain ⟨j,hj,xj⟩ := bfs_step free hu i i1 (by omega) v iv x hx
  refine mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨?_,by omega⟩,xj⟩
  by_contra! h
  have e : j=0 := by omega
  subst j
  have eq := BRq3.walk_zero (bfs_depth 0 x xj)
  have w := bfs_depth i v iv
  rw [eq] at w
  exact free x (i+1) (by omega) (by omega) (w.snoc (mem_outN.mp hx).1 (mem_outN.mp hx).2)

theorem puncture_succ {D : CH.Digraph} {V : Finset ℕ} {u k : ℕ} :
    puncture D V u (k+1) = puncture D V u k ∪ bfs D V u (k+1) := by
  ext x
  simp only [puncture, mem_biUnion, mem_Icc, mem_union]
  constructor
  · rintro ⟨i,⟨hi,hk⟩,hx⟩
    by_cases e : i=k+1
    · exact Or.inr (e ▸ hx)
    · exact Or.inl ⟨i,⟨hi,by omega⟩,hx⟩
  · rintro (⟨i,⟨hi,hk⟩,hx⟩ | hx)
    · exact ⟨i,⟨hi,by omega⟩,hx⟩
    · exact ⟨k+1,⟨by omega,le_rfl⟩,hx⟩

/-- Select the last two vertices in a topological order. Only the two sink
existence facts are needed, so no order or orientation is added as a hypothesis. -/
theorem last_pair {D : CH.Digraph} {N : Finset ℕ} {q : ℕ} (free : QFree D N q)
    (two : 2 ≤ N.card) (nq : N.card ≤ q) :
    ∃ S ⊆ N, S.card=2 ∧ ∀ z ∈ S, outN D N z ⊆ S := by
  classical
  obtain ⟨x,xn,hx⟩ := BRq3.exists_sink free (card_pos.mp (by omega)) nq
  have c := card_erase_of_mem xn
  obtain ⟨y,ye,hy⟩ := BRq3.exists_sink (free.mono_set (erase_subset x N))
    (card_pos.mp (by omega)) (by omega)
  have yn := mem_erase.mp ye
  refine ⟨{y,x},insert_subset yn.2 (singleton_subset_iff.mpr xn),?_,?_⟩
  · simp [yn.1]
  · intro z hz w hw
    obtain ⟨wn,zw⟩ := mem_outN.mp hw
    rcases mem_insert.mp hz with e | e
    · subst z
      by_cases wx : w=x
      · simp [wx]
      · exact (hy w (mem_erase.mpr ⟨wx,wn⟩) zw).elim
    · have zx : z=x := mem_singleton.mp e
      subst z
      exact (hx w wn zw).elim

/-- Degree-four instance on the slack-one fifth shell. -/
theorem fifth_dip_leak {D : CH.Digraph} {V : Finset ℕ} {u q r t c : ℕ}
    (hr : 6 ≤ r) (rq : r + 1 ≤ q) (free : QFree D V q) (hu : u ∈ V)
    (deg : ∀ v ∈ V, r ≤ (outN D V v).card)
    (highSize : 3 * r ≤ (puncture D V u 3).card)
    (coreSize : (puncture D V u 4).card ≤ 4 * r + 2)
    (width : (bfs D V u 5).card + 2 = r) (tpos : 1 ≤ t)
    (ccap : 4 * r + 4+2*(4 - t) ≤ 4 * (q - 1) + 1 + (c + 4))
    (trigger : (4 * r + 4+2*(4 - t)) * c < (3 * r) * (r - 4)) :
    ∃ z ∈ bfs D V u 5, (outN D V z \ bfs D V u 6).card < t ∧ r < (bfs D V u 6).card+t := by
  classical
  let H := puncture D V u 3
  let U := puncture D V u 4
  let N := bfs D V u 5
  let T := bfs D V u 6
  have uv : U ⊆ V := by
    intro x hx
    obtain ⟨i,_,ix⟩ := mem_biUnion.mp hx
    exact bfs_sub hu i ix
  have hs : H ⊆ U := by
    change puncture D V u 3 ⊆ puncture D V u (3+1)
    rw [puncture_succ (k := 3)]
    exact subset_union_left
  have nv : N ⊆ V := bfs_sub hu 5
  have un : Disjoint U N := by
    apply disjoint_left.mpr
    intro x xu xn
    obtain ⟨i,hi,ix⟩ := mem_biUnion.mp xu
    have il := (mem_Icc.mp hi).2
    exact disjoint_left.mp (bfs_disj i 5 (by omega)) ix xn
  change N.card+2=r at width
  obtain ⟨S,sn,sc,last⟩ := last_pair (free.mono_set nv) (by omega) (by omega)
  have ds := un.mono_right sn
  have wv : U ∪ S ⊆ V := union_subset uv (sn.trans nv)
  have high : ∀ h ∈ H, r ≤ (outN D (U ∪ S) h).card := by
    intro h hh
    refine (deg h (uv (hs hh))).trans (card_le_card ?_)
    intro x hx
    exact mem_outN.mpr ⟨mem_union_left _ (puncture_step (k := 3) free hu (by omega) hh hx),(mem_outN.mp hx).2⟩
  have core : ∀ v ∈ U, 4 ≤ (outN D (U ∪ S) v).card := by
    intro v vu
    have h : outN D V v \ (N \ S) ⊆ outN D (U ∪ S) v := by
      intro x hx
      obtain ⟨xa,xmiss⟩ := mem_sdiff.mp hx
      have loc := puncture_step (k := 4) free hu (by omega) vu xa
      rw [puncture_succ] at loc
      refine mem_outN.mpr ⟨?_,(mem_outN.mp xa).2⟩
      rcases mem_union.mp loc with a | a
      · exact mem_union_left _ a
      · by_cases xs : x ∈ S
        · exact mem_union_right _ xs
        · exact (xmiss (mem_sdiff.mpr ⟨a,xs⟩)).elim
    have hcap := card_le_card h
    have partition := card_le_card_sdiff_add_card (s := outN D V v) (t := N \ S)
    have size := card_sdiff_add_card_eq_card sn
    have := deg v (uv vu)
    omega
  by_contra! fail
  have tbound : ∀ z ∈ S, t ≤ (outN D (U ∪ S) z).card := by
    intro z zs
    have loc : ∀ x ∈ outN D V z, x ∈ U ∪ N ∪ T := by
      intro x hx
      have zN := sn zs
      have z5 : z ∈ puncture D V u (4+1) := by
        rw [puncture_succ]; exact mem_union_right _ zN
      have h := puncture_step (k := 5) free hu (by omega) z5 hx
      rw [puncture_succ (k := 5), puncture_succ (k := 4)] at h
      exact h
    have kle : outN D V z \ T ⊆ outN D (U ∪ S) z := by
      intro x hx
      obtain ⟨xa,xt⟩ := mem_sdiff.mp hx
      have step := (mem_union.mp (loc x xa)).resolve_right xt
      refine mem_outN.mpr ⟨?_,(mem_outN.mp xa).2⟩
      rcases mem_union.mp step with xU | xN
      · exact mem_union_left _ xU
      · exact mem_union_right _ (last z zs (mem_outN.mpr ⟨xN,(mem_outN.mp xa).2⟩))
    have hle := card_le_card kle
    have dcard := card_le_card_sdiff_add_card (s := outN D V z) (t := T)
    have dmin := deg z (nv (sn zs))
    by_contra! small
    have short : (outN D V z \ T).card < t := by omega
    have f := fail z (sn zs) short
    change T.card+t ≤ r at f
    omega
  have q4 : 4 ≤ q := by omega
  exact marked_completion_cut (d := 4) (M := 4*r+4+2*(4-t)) (c := c) (by omega)
    (BRq4.ball_all4 q q4) (free.mono_set wv) (by decide) tpos ds hs core tbound high
    (by change U.card ≤ 4*r+2 at coreSize; rw [sc]; omega) ccap
    (trigger.trans_le (Nat.mul_le_mul_right (r-4) highSize))

theorem fifth_dip_threshold_two {r : ℕ} (h : 9 ≤ r) :
    (4*r+4+2*(4-2))*3 < (3*r)*(r-4) := by
  have hsq := Nat.mul_le_mul_right r h
  have eq : r-4+4=r := by omega
  nlinarith [congrArg (fun a : ℕ => r*a) eq]

theorem fifth_dip_threshold_one {r : ℕ} (h : 13 ≤ r) :
    (4*r+4+2*(4-1))*5 < (3*r)*(r-4) := by
  have hsq := Nat.mul_le_mul_right r h
  have eq : r-4+4=r := by omega
  nlinarith [congrArg (fun a : ℕ => r*a) eq]

#print axioms fifth_dip_leak
#print axioms fifth_dip_threshold_two
#print axioms fifth_dip_threshold_one

#print axioms marked_completion_cut
#print axioms puncture_step
#print axioms last_pair
end LeanCH.BR.ExtMarkedPuncture

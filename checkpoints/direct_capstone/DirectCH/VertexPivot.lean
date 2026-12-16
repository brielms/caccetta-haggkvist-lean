import checkpoints.direct_capstone.DirectCH.VertexExchange
import checkpoints.direct_capstone.DirectCH.BiSeymour3Free

/-! # Testing a single subset in the two orientations -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.VertexExchange
open Finset
open scoped Classical
noncomputable section

open UnitLoads SquareRate TiedNeighborhoods
variable {V : Type*} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {u v d : V → ℝ} {L : Finset V} {t : ℝ}

/-- The right hand side is the incidence vector of L multiplied by three.
No sign restriction is imposed on the solution. -/
def Response (D : V → V → Prop) [DecidableRel D] (L : Finset V) (d : V → ℝ) : Prop :=
  ∀ i, load D d i = if i ∈ L then 3 else 0

/-- There is just one response for each subset, even off the critical class. -/
theorem unique_response (D : V → V → Prop) [DecidableRel D] (L : Finset V) :
    ∃! d, Response D L d := by
  let A : Matrix V V ℤ := Matrix.of fun i j => if D i j then 1 else 0
  let B := (1 : Matrix V V ℝ) + ((3 : ℕ) : ℝ) • (Int.castRingHom ℝ).mapMatrix A
  let b : V → ℝ := fun i => if i ∈ L then 3 else 0
  have unit : IsUnit B := integer_shift (show 2 ≤ 3 by decide) A
  have eq (d : V → ℝ) : B.mulVec d = b ↔ Response D L d := by
    have eval (i) : Matrix.mulVec ((Int.castRingHom ℝ).mapMatrix A) d i =
        ∑ j ∈ outN D i, d j := by
      simp [Matrix.mulVec,dotProduct,A,RingHom.mapMatrix_apply,outN,sum_filter,ite_mul]
    simp only [B,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,funext_iff,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval,Nat.cast_ofNat,b,Response,load]
  refine ⟨(B⁻¹).mulVec b,(eq _).mp ?_,fun d hd => ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (B.isUnit_iff_isUnit_det.mp unit),
      Matrix.one_mulVec]
  rw [← (eq d).mpr hd, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (B.isUnit_iff_isUnit_det.mp unit),Matrix.one_mulVec]

theorem Response.total (h : Response D L d) (dual : ∀ i, load (revAdj D) v i = 1) :
    (∑ i, d i) = 3 * ∑ i ∈ L, v i := by
  have rev : (∑ i, v i * ∑ j ∈ outN D i, d j) =
      ∑ j, d j * ∑ i ∈ outN (revAdj D) j, v i := by
    change _ = ∑ j, d j * ∑ i ∈ inN D j, v i
    simp only [outN,inN,sum_filter,mul_sum,mul_ite,mul_zero]
    rw [sum_comm]
    simp only [mul_comm]
  have eq : (∑ i, v i * load D d i) = ∑ j, d j * load (revAdj D) v j := by
    simp only [load,mul_add,sum_add_distrib,mul_left_comm _ (3 : ℝ),← mul_sum]
    rw [rev]
    simp only [mul_comm]
  unfold Response at h
  simp only [h,dual,mul_ite,mul_zero,mul_one,sum_ite_mem,univ_inter,← sum_mul] at eq
  rw [← eq,mul_comm]

def remain (u d : V → ℝ) (t : ℝ) (i : V) := u i - t * d i

/-- Test the first point at which an old coordinate vanishes. -/
def Pivot (D : V → V → Prop) [DecidableRel D] (u v : V → ℝ) : Prop :=
  ∃ (L : Finset V) (d : V → ℝ) (t : ℝ), Response D L d ∧
    1 < 3 * (∑ i ∈ L, v i) ∧ 0 < t ∧
    (∀ i, 0 ≤ remain u d t i) ∧ (∃ k, remain u d t k = 0) ∧
    1 ≤ t + 3 * ∑ i ∈ room D (remain u d t), remain u d t i

omit [DecidableEq V] in
theorem first_zero (pos : ∀ i, 0 < u i) (hi : 1 < ∑ i, d i) :
    ∃! t : ℝ, 0 < t ∧ (∀ i, 0 ≤ remain u d t i) ∧ ∃ i, remain u d t i = 0 := by
  let S := univ.filter fun i => 0 < d i
  have live : S.Nonempty := by
    by_contra no
    have bad (i) (_ : i ∈ univ) : d i ≤ 0 :=
      le_of_not_gt fun h => no ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    exact (zero_lt_one.trans hi).not_ge (sum_nonpos bad)
  obtain ⟨k,hk,low⟩ := exists_min_image S (fun i => u i / d i) live
  have dk := (mem_filter.mp hk).2
  let r := u k / d k
  have rp : 0 < r := div_pos (pos k) dk
  have nn (i) : 0 ≤ remain u d r i := by
    apply sub_nonneg.mpr
    by_cases g : 0 < d i
    · exact (le_div_iff₀ g).mp (low i (mem_filter.mpr ⟨mem_univ _,g⟩))
    exact (mul_nonpos_of_nonneg_of_nonpos rp.le (le_of_not_gt g)).trans (pos i).le
  have z : remain u d r k = 0 := sub_eq_zero.mpr (div_mul_cancel₀ _ dk.ne').symm
  refine ⟨r,⟨rp,nn,k,z⟩,?_⟩
  rintro s ⟨sp,sg,i,si⟩
  have di : 0 < d i := pos_of_mul_pos_right ((pos i).trans_eq (sub_eq_zero.mp si)) sp.le
  refine le_antisymm ((le_div_iff₀ dk).mpr (sub_nonneg.mp (sg k))) ?_
  apply le_of_mul_le_mul_right _ di
  exact (sub_nonneg.mp (nn i)).trans_eq (sub_eq_zero.mp si)

theorem Pivot.saves (p : Pivot D u v) (primal : ∀ i, load D u i = 1)
    (dual : ∀ i, load (revAdj D) v i = 1) : Saves D (∑ i, u i) := by
  obtain ⟨L,d,t,h,hi,tp,nn,⟨k,z⟩,win⟩ := p
  refine ⟨remain u d t,t,k,z,⟨nn,tp,?_,win⟩,?_⟩
  · intro i _
    have eq : load D (remain u d t) i = load D u i - t * load D d i := by
      simp only [load,remain,sum_sub_distrib,← mul_sum]
      ring
    rw [eq, primal,h i]
    split <;> linarith only [tp]
  rw [← h.total dual] at hi
  simp only [remain,sum_sub_distrib,← mul_sum]
  linarith only [mul_lt_mul_of_pos_left hi tp]

/-- Choose the least inverse mass at the first order. A proper
three-free extension would improve at the very same weights. -/
theorem minimum [Nonempty V] (first : ShiftFirst D 3) :
    ∃ (G : V → V → Prop) (_ : DecidableRel G), ShiftFirst G 3 ∧ ShortReturnComplete G 3 ∧
      ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass G ≤ mass E := by
  classical
  let S := (univ : Finset (V → V → Prop)).filter fun E => ShiftFirst E 3
  have h : D ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    convert first using 1
  obtain ⟨G,hG,opt⟩ := exists_min_image S (fun E => mass E) ⟨D,h⟩
  have F : ShiftFirst G 3 := (mem_filter.mp hG).2
  have least (E : V → V → Prop) [DecidableRel E] (f : ShiftFirst E 3) : mass G ≤ mass E := by
    have e : E ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      convert f using 1
    convert opt E e using 2
  refine ⟨G,inferInstance,F,?_,least⟩
  obtain ⟨E,sub,hf,sat⟩ := exists_shortReturnComplete G F.free
  suffices E = G by rw [← this]; exact sat
  by_contra diff
  have added : ∃ i j, E i j ∧ ¬G i j := by
    by_contra! no
    exact diff (funext fun i => funext fun j => propext ⟨no i j,sub i j⟩)
  obtain ⟨a,b,ab,miss⟩ := added
  let w := weights G 3
  have pos : ∀ i, 0 < w i := weights_positive F
  have orig (i : V) : w i + ((3 : ℕ) : ℝ) * (∑ j ∈ outN G i, w j) = mass G + 1 := by
    have e : w i + ((3 : ℕ) : ℝ) * (∑ j ∈ outN G i, w j) - mass G = 1 := F.row_sum i
    linarith only [e]
  have inc (i) : outN G i ⊆ outN E i := fun j hj => mem_outN.mpr (sub i j (mem_outN.mp hj))
  have better : Improves E 3 (mass G) := by
    refine ⟨hf,w,pos,rfl,fun i => ?_,a,?_⟩
    · rw [← orig i]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (inc i) (fun j _ _ => (pos j).le)) (by positivity))
    rw [← orig a]
    have extra : insert b (outN G a) ⊆ outN E a :=
      insert_subset (mem_outN.mpr ab) (inc a)
    have gain := sum_le_sum_of_subset_of_nonneg extra (fun j _ _ => (pos j).le)
    rw [sum_insert (fun h => miss (mem_outN.mp h))] at gain
    have g := (lt_add_of_pos_left _ (pos b)).trans_le gain
    exact add_lt_add_right (mul_lt_mul_of_pos_left g (by norm_num : (0 : ℝ) < ((3 : ℕ) : ℝ))) _
  obtain ⟨f,small⟩ := better.cheaper F
  exact small.not_ge (least E f)

def FlatPair (D : V → V → Prop) [DecidableRel D] (u v : V → ℝ) : Prop :=
  ((∀ i, 0 < u i) ∧ ∀ i, load D u i = 1) ∧
  ((∀ i, 0 < v i) ∧ ∀ i, load (revAdj D) v i = 1) ∧ u ≠ v

theorem asymmetric [Nonempty V] (F : ShiftFirst D 3) :
    FlatPair D (norm D) (norm (revAdj D)) := by
  refine ⟨flat F,flat F.reverse,?_⟩
  intro same
  have eq (i) := (flat F.reverse).2 i
  obtain ⟨i,lt⟩ := F.contact_gap rfl
  have h := eq i
  rw [← same] at h
  have f := (flat F).2 i
  have e : (∑ j ∈ inN D i, norm D j) = ∑ j ∈ outN D i, norm D j := by
    change norm D i + 3 * (∑ j ∈ inN D i, norm D j) = 1 at h
    unfold load at f
    linarith only [h,f]
  have big : 0 < mass D := sum_pos (fun j _ => weights_positive F j) univ_nonempty
  simp only [norm, ← sum_div,div_left_inj' (by positivity : mass D + 1 ≠ 0)] at e
  linarith only [lt,e]

/-- Either a vertex exchange or a shared two-step payment suffices.
The two choices may independently use the reverse orientation. -/
def Pass (D : V → V → Prop) [DecidableRel D] (u v : V → ℝ) : Prop :=
  Pivot D u v ∨ ∃ p, SharedPayment.Law p ∧ 0 ≤ SharedPayment.margin D p u

theorem no_pass [Nonempty V] (F : ShiftFirst D 3)
    (least : ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass D ≤ mass E) :
    ¬Pass D (norm D) (norm (revAdj D)) := by
  rintro (p|⟨p,hp,ok⟩)
  · have s := p.saves (flat F).2 (flat F.reverse).2
    rw [total] at s
    obtain ⟨E,_,_,_,g,lt⟩ := cheaper F s
    exact lt.not_ge (least E g)
  obtain ⟨i,le⟩ := SharedPayment.weighted F.free hp (fun j => ((flat F).1 j).le) ok
  have big : 0 < mass D := sum_pos (fun j _ => weights_positive F j) univ_nonempty
  have under : cost D < 1 := (div_lt_one (by positivity : 0 < mass D + 1)).mpr (by linarith)
  exact under.not_ge (((flat F).2 i).symm.trans_le (le.trans_eq (total D)))

theorem no_pair [Nonempty V] (F : ShiftFirst D 3)
    (least : ∀ (E : V → V → Prop) [DecidableRel E], ShiftFirst E 3 → mass D ≤ mass E) :
    ¬ (Pass D (norm D) (norm (revAdj D)) ∨ Pass (revAdj D) (norm (revAdj D)) (norm D)) := by
  rintro (p|p)
  · exact no_pass F least p
  apply no_pass F.reverse _ p
  intro E _ h
  rw [show mass (revAdj D) = mass D from weights_total D 3]
  exact least E h

end
end LeanCH.DirectCapstone.VertexExchange

namespace LeanCH.DirectCapstone
open VertexExchange UnitLoads TiedNeighborhoods

/-- The subset or payment construction can be chosen after seeing
the two distinct positive equalizers on a completed prime graph. -/
theorem literal_CH3_of_vertex_pivot
    (test : ∀ m : ℕ, 0 < m → ∀ (D : Fin m → Fin m → Prop) [DecidableRel D],
      IsQFree D 3 → ShortReturnComplete D 3 → Prime D →
      ∀ u v, FlatPair D u v → Pass D u v ∨ Pass (revAdj D) v u) :
    CaccettaHaggkvistFixedQ 3 := by
  intro n r G hn _ size loop deg
  by_contra bad
  have free : IsQFree (chAdj G n) 3 := ch_noCycle_to_isQFree loop bad
  have fail : ShiftFailure 3 n := by
    refine ⟨hn,chAdj G n,inferInstance,free,fun _ => 1,fun _ => one_pos,?_⟩
    intro i
    have h : n < 1 + 3 * (outN (chAdj G n) i).card := by
      have := ch_minOutdeg_to_finset_card deg i
      omega
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    exact_mod_cast h
  obtain ⟨m,hm,_,_,_,first,_⟩ := PathPrune.first_three fail
  let _ : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨D,_,F,sat,least⟩ := minimum first
  exact no_pair F least (test m hm D F.free sat F.prime _ _ (asymmetric F))

end LeanCH.DirectCapstone

import checkpoints.fisher_ssnc.FisherInduction
import checkpoints.fisher_ssnc.ForkSupport

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

private def response (A : I → I → Prop) (p : I → ℝ) (i : I) : ℝ := ∑ j, p j*skew A i j

private theorem response_eq (A : I → I → Prop) (p : I → ℝ) (i : I) :
    response A p i = weight p (A i) - weight p (fun j => A j i) := by
  simp [response,weight,skew,mul_sub,sum_sub_distrib]

private theorem restricted_fisher (A : I → I → Prop) (S : Finset I) (hs : S.Nonempty) :
    ∃ p ∈ simplex, (∀ i, i ∉ S → p i = 0) ∧ (∀ i ∈ S, 0 ≤ response A p i) ∧
      ∀ i ∈ S, 0 < p i → response A p i = 0 := by
  let : Nonempty S := ⟨⟨hs.choose,hs.choose_spec⟩⟩
  let B := fun x y : S => A x y
  obtain ⟨d,hd,lose⟩ := exists_losing B
  let p := pushWeight ((↑) : S → I) d
  have eval (i : S) : response A p i = response B d i := sum_push _ _ _
  have point (i : S) : p i = d i := by
    simp [p,pushWeight]
  refine ⟨p,pushWeight_mem_simplex _ hd,?_,?_,?_⟩
  · intro i hi
    have ne (j : S) : (j : I) ≠ i := fun e => hi (e ▸ j.2)
    simp [p,pushWeight,ne]
  · intro i hi
    rw [eval ⟨i,hi⟩,response_eq]
    exact sub_nonneg.mpr (lose _)
  · intro i hi pos
    rw [eval ⟨i,hi⟩,response_eq]
    exact sub_eq_zero.mpr (losing_support_balanced hd.1 lose _ ((point ⟨i,hi⟩) ▸ pos))

omit [Fintype I] in
private theorem row_pair_off_leaves {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i) {a b x : I}
    (star : ∀ i j, Missing A i j → i = a ∨ j = a)
    (noParent : ∀ i j, Missing A a j → A i a → ¬ A i j)
    (leaf : Missing A a b) (outside : ¬ Missing A a x) : 0 ≤ skew A a x + skew A b x := by
  by_cases xa : x = a
  · subst x
    simp [skew,bit,leaf.2.1,leaf.2.2]
  have bx : b ≠ x := fun e => outside (e ▸ leaf)
  have ax : A a x ∨ A x a := by
    by_contra! h
    exact outside ⟨Ne.symm xa,h.1,h.2⟩
  have pair : A b x ∨ A x b := by
    by_contra! h
    exact (star b x ⟨bx,h.1,h.2⟩).elim (Ne.symm leaf.1) xa
  rcases ax with ax|xa' <;> rcases pair with e|e
  · simp [skew,bit,ax,e,ori _ _ ax,ori _ _ e]
  · simp [skew,bit,ax,e,ori _ _ ax,ori _ _ e]
  · simp [skew,bit,xa',e,ori _ _ xa',ori _ _ e]
  · exact (noParent x b leaf xa' e).elim

/-- A missing star whose center and each leaf have no common predecessor has
a losing density supported on a tournament. The host may contain directed triangles. -/
theorem clique_fisher_missing_star [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (a : I) (star : ∀ i j, Missing A i j → i = a ∨ j = a)
    (noParent : ∀ i j, Missing A a j → A i a → ¬ A i j) :
    ∃ p ∈ simplex, Losing A p ∧ ∀ i j, 0 < p i → 0 < p j → i ≠ j → A i j ∨ A j i := by
  classical
  let L := univ.filter (Missing A a)
  let U := univ.erase a
  let T := univ \ L
  have leaf (x : I) : x ∈ L ↔ Missing A a x := by simp [L]
  have ua (x : I) : x ∈ U ↔ x ≠ a := by simp [U]
  have tx (x : I) : x ∈ T ↔ x ∉ L := by simp [T]
  have atT : a ∈ T := (tx _).mpr (fun h => ((leaf _).mp h).1 rfl)
  have both {b x : I} (hb : b ∈ L) (hx : x ∉ L) :=
    row_pair_off_leaves ori star noParent ((leaf _).mp hb) (fun h => hx ((leaf _).mpr h))
  have oriented_pair (i j : I) (ne : i ≠ j) (no : ¬ Missing A i j) : A i j ∨ A j i := by
    by_contra! h
    exact no ⟨ne,h.1,h.2⟩
  have cliqueU (i j : I) (hi : i ∈ U) (hj : j ∈ U) (ne : i ≠ j) : A i j ∨ A j i :=
    oriented_pair i j ne (fun m => (star i j m).elim ((ua i).mp hi) ((ua j).mp hj))
  have cliqueT (i j : I) (hi : i ∈ T) (hj : j ∈ T) (ne : i ≠ j) : A i j ∨ A j i := by
    apply oriented_pair i j ne
    intro m
    rcases star i j m with rfl|rfl
    · exact (tx j).mp hj ((leaf j).mpr m)
    · exact (tx i).mp hi ((leaf i).mpr ⟨m.1.symm,m.2.2,m.2.1⟩)
  have finish (S : Finset I) (cl : ∀ i j, i ∈ S → j ∈ S → i ≠ j → A i j ∨ A j i)
      (p : I → ℝ) (zero : ∀ i, i ∉ S → p i = 0)
      (rows : ∀ i, 0 ≤ response A p i) :
      Losing A p ∧ ∀ i j, 0 < p i → 0 < p j → i ≠ j → A i j ∨ A j i := by
    refine ⟨fun i => sub_nonneg.mp ((response_eq A p i) ▸ rows i),?_⟩
    intro i j pi pj
    exact cl i j (by_contra fun h => (ne_of_gt pi) (zero i h))
      (by_contra fun h => (ne_of_gt pj) (zero j h))
  obtain ⟨d,hd,zd,rd,tightd⟩ := restricted_fisher A T ⟨a,atT⟩
  by_cases pass : ∀ b ∈ L, 0 ≤ response A d b
  · exact ⟨d,hd,finish T cliqueT d zd (fun i => by
      by_cases h : i ∈ L
      · exact pass i h
      · exact rd i ((tx i).mpr h))⟩
  push Not at pass
  obtain ⟨b,hb,bad⟩ := pass
  have pairSum (m : I → ℝ) (nn : ∀ i, 0 ≤ m i) (zero : ∀ i ∈ L, m i = 0)
      (j : I) (hj : j ∈ L) : 0 ≤ response A m a + response A m j := by
    unfold response
    rw [← sum_add_distrib]
    apply sum_nonneg
    intro x _
    by_cases h : x ∈ L
    · simp [zero x h]
    · rw [← mul_add]
      exact mul_nonneg (nn _) (both hj h)
  have zdL (i : I) (hi : i ∈ L) : d i = 0 := zd i (fun h => (tx i).mp h hi)
  have da : 0 < response A d a := by linarith only [pairSum d hd.1 zdL b hb,bad]
  have d0 : d a = 0 := by
    rcases (hd.1 a).eq_or_lt with h|h
    · exact h.symm
    · exact ((ne_of_gt da) (tightd a atT h)).elim
  have bU : b ∈ U := (ua _).mpr (Ne.symm ((leaf _).mp hb).1)
  obtain ⟨p,hp,zp,rp,tightp⟩ := restricted_fisher A U ⟨b,bU⟩
  by_cases rowA : 0 ≤ response A p a
  · exact ⟨p,hp,finish U cliqueU p zp (fun i => by
      by_cases h : i = a
      · exact h ▸ rowA
      · exact rp i ((ua i).mpr h))⟩
  have neg := lt_of_not_ge rowA
  have mass : 0 ≤ (∑ j ∈ L, p j)*response A p a := by
    have lower (j : I) (hj : j ∈ L) :
        (∑ x ∈ L, p x*skew A j x) ≤ response A p a + response A p j := by
      unfold response
      rw [show L = univ.filter (fun x => x ∈ L) by ext; simp,sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro x _
      by_cases hx : x ∈ L
      · have m := (leaf _).mp hx
        simp [hx,skew,bit,m.2.1,m.2.2]
      · simp only [hx,ite_false,← mul_add]
        exact mul_nonneg (hp.1 _) (both hj hx)
    have h := sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (lower j hj) (hp.1 j))
    have vanish : (∑ j ∈ L, p j*response A p j) = 0 := by
      apply sum_eq_zero
      intro j hj
      rcases (hp.1 j).eq_or_lt with he|he
      · simp [← he]
      · rw [tightp j ((ua _).mpr (Ne.symm ((leaf _).mp hj).1)) he,mul_zero]
    simpa only [self_skew,mul_add,sum_add_distrib,← sum_mul,vanish,add_zero] using h
  have total : (∑ j ∈ L,p j) ≤ 0 := nonpos_of_mul_nonneg_left mass neg
  have pL (i : I) (hi : i ∈ L) : p i = 0 :=
    le_antisymm ((single_le_sum (fun j _ => hp.1 j) hi).trans total) (hp.1 i)
  let s := response A d a / (response A d a - response A p a)
  have den : 0 < response A d a - response A p a := sub_pos.mpr (neg.trans da)
  have nn : 0 ≤ s := div_nonneg da.le den.le
  have le : s ≤ 1 := (div_le_one den).mpr (by linarith only [neg])
  let m := fun i => s*p i + (1-s)*d i
  have hm : m ∈ simplex := by
    refine ⟨fun i => add_nonneg (mul_nonneg nn (hp.1 i)) (mul_nonneg (sub_nonneg.mpr le) (hd.1 i)),?_⟩
    simp [m,sum_add_distrib,← mul_sum,hp.2,hd.2]
  have lin (i : I) : response A m i = s*response A p i + (1-s)*response A d i := by
    simp only [response,m,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  have ma : response A m a = 0 := by
    rw [lin]
    dsimp only [s]
    field_simp [den.ne']
    ring
  have zm (i : I) (hi : i ∉ U) : m i = 0 := by
    have eq : i = a := not_not.mp (fun h => hi ((ua i).mpr h))
    subst i
    simp [m,d0,zp a hi]
  refine ⟨m,hm,finish U cliqueU m zm (fun i => ?_)⟩
  by_cases il : i ∈ L
  · have h := pairSum m hm.1 (fun j hj => by simp [m,pL j hj,zdL j hj]) i il
    simpa only [ma,zero_add] using h
  by_cases ia : i = a
  · simp [ia,ma]
  rw [lin]
  exact add_nonneg (mul_nonneg nn (rp i ((ua i).mpr ia)))
    (mul_nonneg (sub_nonneg.mpr le) (rd i ((tx i).mpr il)))

/-- Every locally out-tournament with a missing star, including one missing
edge, has a common Fisher density for every nonnegative mixed-law parameter. -/
theorem commonFisher_noOutFork_missing_star [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (a : I) (star : ∀ i j, Missing A i j → i = a ∨ j = a)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u) : CommonFisher A := by
  obtain ⟨p,hp,lose,clique⟩ := clique_fisher_missing_star ori a star (fun i b hb ia ib =>
    (fork i a b ia ib hb.1).elim hb.2.1 hb.2.2)
  refine ⟨p,hp,lose,fun z => ?_⟩
  rw [col_entry]
  simpa using dual_of_clique_support ori hp.1 lose clique z

/-- The whole mixed-law family, including weighted Sullivan at c = 1. -/
theorem law_noOutFork_missing_star [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i) (a : I) (star : ∀ i j, Missing A i j → i = a ∨ j = a)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u) {c : ℝ} (hc : 0 ≤ c) : Law A c :=
  law_of_commonFisher (commonFisher_noOutFork_missing_star ori a star fork) hc

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.clique_fisher_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.clique_fisher_missing_star

/-- info: 'LeanCH.Fisher.commonFisher_noOutFork_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_noOutFork_missing_star

/-- info: 'LeanCH.Fisher.law_noOutFork_missing_star' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_noOutFork_missing_star

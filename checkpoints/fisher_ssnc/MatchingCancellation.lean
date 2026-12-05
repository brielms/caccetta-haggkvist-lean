import checkpoints.fisher_ssnc.ForkMatching

namespace LeanCH.Fisher
open Finset LeanCH.BR.FiniteDual Classical
noncomputable section
variable {I : Type*} [Fintype I]

private def responseM (A : I → I → Prop) (p : I → ℝ) (x : I) := ∑ i, p i * skew A x i

private theorem responseM_eq (A : I → I → Prop) (p : I → ℝ) (x : I) :
    responseM A p x = weight p (A x) - weight p (fun j => A j x) := by
  simp [responseM,skew,weight,mul_sub,sum_sub_distrib]

/-- Bias the skew game towards a specified coordinate. -/
private theorem biased_fisher {A : I → I → Prop} (a : I) (e : ℝ) :
    ∃ p ∈ simplex, ∀ i, e * (bit (i = a) - p a) ≤ responseM A p i := by
  classical
  let : Nonempty I := ⟨a⟩
  let M := fun j i => skew A i j + e * (bit (j=a) - bit (i=a))
  obtain ⟨w,hw,p,hp,h⟩ := exists_saddle M
  have anti (i j : I) : M i j = -M j i := by dsimp [M,skew]; ring
  have symm : payoff M w w = -payoff M w w := by
    calc
      _ = ∑ u, w u * col M w u := payoff_transpose M w w
      _ = _ := ?_
    unfold payoff col row
    simp only [mul_sum,← sum_neg_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    rw [anti j i]
    ring
  have self : payoff M w w = 0 := by linarith
  refine ⟨p,hp,fun i => ?_⟩
  have lo := h (point i) (point_mem i) w hw
  rw [self,payoff_point_left] at lo
  have entry : col M p i = responseM A p i + e * (p a - bit (i=a)) := by
    unfold col M responseM
    simp only [mul_add,sum_add_distrib]
    simp [mul_sub,sum_sub_distrib,bit,mul_ite,mul_comm]
    rw [← mul_sum,hp.2,mul_one]
  rw [entry] at lo
  linarith only [lo]

private def cliqueSet (A : I → I → Prop) : Set (I → ℝ) :=
  {p | p ∈ simplex ∧ ∀ i j, Missing A i j → p i * p j = 0}

private theorem compact_clique (A : I → I → Prop) : IsCompact (cliqueSet A) := by
  apply simplex_compact.of_isClosed_subset _ (fun _ h => h.1)
  have hs : IsClosed (simplex (V := I)) := simplex_compact.isClosed
  have closed : IsClosed {p : I → ℝ | ∀ i j, Missing A i j → p i*p j = 0} := by
    have eq : {p : I → ℝ | ∀ i j, Missing A i j → p i*p j=0} =
        ⋂ i, ⋂ j, ⋂ (_ : Missing A i j), {p : I → ℝ | p i*p j=0} := by ext; simp
    rw [eq]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).mul (continuous_apply j)) continuous_const
  exact hs.inter closed

private theorem exact_of_approx {A : I → I → Prop}
    (approx : ∀ ε : ℝ, 0 < ε → ∃ p ∈ cliqueSet A, ∀ i, -ε ≤ responseM A p i) :
    ∃ p ∈ simplex, Losing A p ∧ ∀ i j, Missing A i j → p i * p j = 0 := by
  classical
  let loss (p : I → ℝ) := ∑ i, max 0 (-responseM A p i)
  have cont : Continuous loss := by
    dsimp [loss,responseM]
    fun_prop
  obtain ⟨x,hx,_⟩ := approx 1 one_pos
  obtain ⟨p,hp,hmin⟩ := (compact_clique A).exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  refine ⟨p,hp.1,fun u => ?_,hp.2⟩
  rw [← sub_nonneg,← responseM_eq]
  by_contra! neg
  have one : max 0 (-responseM A p u) ≤ loss p :=
    single_le_sum (s := univ) (fun i _ => le_max_left 0 (-responseM A p i)) (mem_univ u)
  have pos : 0 < loss p := (lt_of_lt_of_le (neg_pos.mpr neg) (le_max_right _ _)).trans_le one
  let n : ℝ := Fintype.card I
  have hn : 0 < n+1 := by dsimp [n]; positivity
  let e := loss p / (n+1)
  have he : 0 < e := div_pos pos hn
  obtain ⟨y,hy,good⟩ := approx e he
  have bound : loss y ≤ n*e := by
    calc
      _ ≤ ∑ _i : I, e := sum_le_sum (fun i _ => max_le he.le (neg_le.mpr (good i)))
      _ = _ := by simp [n]
  have eq : e*(n+1) = loss p := div_mul_cancel₀ _ hn.ne'
  have hxy : loss p ≤ loss y := hmin hy
  nlinarith only [hxy,bound,eq,he]

omit [Fintype I] in
private theorem pair_column {A : I → I → Prop} (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i j k, Missing A i j → Missing A i k → j = k) {i j : I}
    (m : Missing A i j) (x : I) : skew A x i + skew A x j ≤ 0 := by
  have loop (z : I) : ¬ A z z := fun h => ori _ _ h h
  by_cases xi : x=i
  · subst x; simp [skew,bit,loop,m.2.1,m.2.2]
  by_cases xj : x=j
  · subst x; simp [skew,bit,loop,m.2.1,m.2.2]
  have ai : A x i ∨ A i x := by
    by_contra! h
    exact xj (matching i x j ⟨Ne.symm xi,h.2,h.1⟩ m)
  have aj : A x j ∨ A j x := by
    by_contra! h
    exact xi (matching j x i ⟨Ne.symm xj,h.2,h.1⟩ ⟨m.1.symm,m.2.2,m.2.1⟩)
  rcases ai with e|e <;> rcases aj with h|h
  · exact ((fork x i j e h m.1).elim m.2.1 m.2.2).elim
  all_goals simp [skew,bit,e,h,ori _ _ e,ori _ _ h]

/-- If the nonedges form a matching and a vertex is unmatched, there is an
original Fisher density supported on a tournament. Cancelling equal mass on
each missing pair can only improve responses. A vanishing skew bias at the
unmatched vertex prevents the normalized residual from disappearing. -/
theorem clique_fisher_noOutFork_matching {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i j k, Missing A i j → Missing A i k → j = k)
    (a : I) (anchor : ∀ j, ¬ Missing A a j) :
    ∃ p ∈ simplex, Losing A p ∧ ∀ i j, Missing A i j → p i * p j = 0 := by
  classical
  let f (i : I) := if h : ∃ j, Missing A i j then h.choose else i
  have mate {i j : I} (h : Missing A i j) : f i = j := by
    have ex := Exists.intro j h
    simpa [f,ex] using matching i ex.choose j ex.choose_spec h
  have off {i : I} (h : f i ≠ i) : Missing A i (f i) := by
    by_cases ex : ∃ j, Missing A i j
    · simpa [f,ex] using ex.choose_spec
    · exact (h (by simp [f,ex])).elim
  have inv (i : I) : f (f i) = i := by
    by_cases hi : f i = i
    · rw [hi,hi]
    · have m := off hi
      exact mate ⟨m.1.symm,m.2.2,m.2.1⟩
  have fa : f a = a := by simp [f,show ¬ ∃ j,Missing A a j from fun ⟨j,h⟩ => anchor j h]
  apply exact_of_approx
  intro ε he
  obtain ⟨p,hp,biased⟩ := biased_fisher (A := A) a ε
  let b (i : I) := if f i = i then 0 else min (p i) (p (f i))
  let r (i : I) := p i - b i
  have bn (i : I) : 0 ≤ b i := by dsimp [b]; split <;> simp [hp.1]
  have bi (i : I) : b i ≤ p i := by dsimp [b]; split <;> simp [hp.1]
  have rn (i : I) : 0 ≤ r i := sub_nonneg.mpr (bi i)
  have bf (i : I) : b (f i) = b i := by
    by_cases hi : f i=i
    · rw [hi]
    · simp [b,inv,hi,Ne.symm hi,min_comm]
  have ra : r a = p a := by simp [r,b,fa]
  have cancel (x : I) : responseM A b x ≤ 0 := by
    let perm : Equiv.Perm I := ⟨f,f,inv,inv⟩
    have swap : (∑ i, b i * skew A x (f i)) = responseM A b x := by
      simpa only [perm,Equiv.coe_fn_mk,bf,responseM] using
        Equiv.sum_comp perm (fun i => b i * skew A x i)
    have h : (∑ i, b i*(skew A x i + skew A x (f i))) ≤ 0 := by
      apply sum_nonpos
      intro i _
      by_cases hi : f i=i
      · simp [b,hi]
      · exact mul_nonpos_of_nonneg_of_nonpos (bn i) (pair_column ori fork matching (off hi) x)
    simp only [mul_add,sum_add_distrib,swap] at h
    change responseM A b x + responseM A b x ≤ 0 at h
    linarith
  have better (x : I) : responseM A p x ≤ responseM A r x := by
    have h : responseM A r x = responseM A p x - responseM A b x := by
      simp [r,responseM,sub_mul,sum_sub_distrib]
    linarith only [h,cancel x]
  let mass := ∑ i, r i
  have ra_le : p a ≤ mass := ra ▸ single_le_sum (s := univ) (fun i _ => rn i) (mem_univ a)
  have hm : 0 < mass := by
    by_contra! h
    have zero (i : I) : r i = 0 := le_antisymm
      ((single_le_sum (s := univ) (fun j _ => rn j) (mem_univ i)).trans h) (rn i)
    have ba := (biased a).trans (better a)
    simp only [responseM,zero,zero_mul,sum_const_zero,bit,ite_true] at ba
    rw [← ra,zero] at ba
    linarith
  let q (i : I) := r i / mass
  have qn : q ∈ simplex := ⟨fun i => div_nonneg (rn i) hm.le,by
    simp only [q,← sum_div]; exact div_self hm.ne'⟩
  refine ⟨q,⟨qn,?_⟩,?_⟩
  · intro i j m
    have fi := mate m
    have fj := mate (show Missing A j i from ⟨m.1.symm,m.2.2,m.2.1⟩)
    rcases le_total (p i) (p j) with le|le
    · simp [q,r,b,fi,m.1.symm,min_eq_left le]
    · simp [q,r,b,fj,m.1,min_eq_left le]
  · intro i
    have lin : responseM A q i = responseM A r i / mass := by
      unfold responseM q
      simp only [div_mul_eq_mul_div, sum_div]
    rw [lin,le_div_iff₀ hm]
    have bitnn : 0 ≤ bit (i=a) := by dsimp [bit]; split <;> norm_num
    nlinarith only [(biased i).trans (better i),mul_le_mul_of_nonneg_left ra_le he.le,
      mul_nonneg he.le bitnn]

/-- The nonneighbors may form an arbitrary matching. Vertices on directed
triangles and isolated vertices of the missing-edge graph are allowed. -/
theorem commonFisher_noOutFork_matching [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i j k, Missing A i j → Missing A i k → j = k) : CommonFisher A := by
  by_cases m : ∀ i, ∃ j, Missing A i j
  · apply commonFisher_noOutFork_perfect_matching ori fork
    intro i
    obtain ⟨j,hj⟩ := m i
    exact ⟨j,hj,fun k hk => matching i k j hk hj⟩
  push Not at m
  obtain ⟨a,ha⟩ := m
  obtain ⟨p,hp,lose,h⟩ := clique_fisher_noOutFork_matching ori fork matching a ha
  refine ⟨p,hp,lose,fun z => ?_⟩
  rw [col_entry]
  simp only [zero_mul,add_zero,sub_nonneg]
  apply dual_of_clique_support ori hp.1 lose _ z
  intro i j pi pj ne
  by_contra! miss
  exact (mul_pos pi pj).ne' (h i j ⟨ne,miss.1,miss.2⟩)

theorem law_noOutFork_matching [Nonempty I] {A : I → I → Prop}
    (ori : ∀ i j, A i j → ¬ A j i)
    (fork : ∀ i u v, A i u → A i v → u ≠ v → A u v ∨ A v u)
    (matching : ∀ i j k, Missing A i j → Missing A i k → j = k) {c : ℝ} (hc : 0 ≤ c) : Law A c :=
  law_of_commonFisher (commonFisher_noOutFork_matching ori fork matching) hc

end
end LeanCH.Fisher

/-- info: 'LeanCH.Fisher.clique_fisher_noOutFork_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.clique_fisher_noOutFork_matching

/-- info: 'LeanCH.Fisher.commonFisher_noOutFork_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.commonFisher_noOutFork_matching

/-- info: 'LeanCH.Fisher.law_noOutFork_matching' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanCH.Fisher.law_noOutFork_matching

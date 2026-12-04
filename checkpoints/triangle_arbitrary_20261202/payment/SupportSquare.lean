import checkpoints.triangle_arbitrary_20261202.payment.FourSupport

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- If every mark has a marked parent, and its parents have at least as
much weight as its neutral marks, the marked vertices contain an induced
directed square. Only incidences between two marks enter the hypotheses. -/
theorem induced_square_of_parent_mass (di : ∀ x y,A x y → ¬A y x)
    (tri : ∀ x y z,A x y → A y z → ¬A z x) (S : Finset V) (live : S.Nonempty)
    (p : V → ℝ) (pos : ∀ x∈S,0<p x) (parent : ∀x∈S,∃y∈S,A y x)
    (paid : ∀x∈S,(∑ y∈neutral A x∩S,p y)≤∑ y∈inN A x∩S,p y) :
    ∃ m : Fin 4 → V, Function.Injective m ∧ (∀i,m i∈S) ∧ ∀i j,A (m i) (m j) ↔ i+1=j := by
  classical
  let : Nonempty V := ⟨live.choose⟩
  let closed (K : Finset V) := ∀v∈K,∀u∈S,A u v → u∈K
  let family := univ.filter fun K : Finset V => K.Nonempty ∧ K⊆S ∧ closed K
  have member (K : Finset V) : K∈family ↔ K.Nonempty ∧ K⊆S ∧ closed K := by simp [family]
  obtain ⟨K,hK,least⟩ := family.exists_min_image card
    ⟨S,(member S).mpr ⟨live,Subset.rfl,fun _ _ _ hu _ => hu⟩⟩
  obtain ⟨kn,sub,stay⟩ := (member K).mp hK
  let E (x y : V) := x∈K ∧ y∈K ∧ A y x
  let w (x : V) := if x∈K then p x else 0
  have nonneg (x : V) : 0≤w x := by
    by_cases hx : x∈K
    · simpa [w,hx] using (pos x (sub hx)).le
    · simp [w,hx]
  obtain ⟨k,hk⟩ := kn
  obtain ⟨v,pv,good⟩ := real_good E (fun x y h h' => di _ _ h.2.2 h'.2.2)
    w nonneg ⟨k,by simpa [w,hk] using pos k (sub hk)⟩
  have vk : v∈K := by by_contra no; simp [w,no] at pv
  have vs := sub vk
  have parentsEq : outN E v=inN A v∩S := by
    ext x
    simp only [mem_outN,mem_inter,mem_inN]
    exact ⟨fun h => ⟨h.2.2,sub h.2.1⟩,fun ⟨ax,hx⟩ => ⟨vk,stay v vk x hx ax,ax⟩⟩
  have backSub : second E v⊆neutral A v∩S := by
    intro x hx
    obtain ⟨ne,miss,b,vb,bx⟩ := (mem_second ..).mp hx
    exact mem_inter.mpr ⟨(RowReplacement.neutral_iff ..).mpr
      ⟨ne,fun h => miss ⟨vk,bx.2.1,h⟩,tri _ _ _ bx.2.2 vb.2.2⟩,sub bx.2.1⟩
  have trim (T : Finset V) (incl : T⊆K) : (∑x∈T,w x)=∑x∈T,p x :=
    sum_congr rfl (fun x hx => ite_eq_left (incl hx))
  have reach : (∑x∈inN A v∩S,p x)≤∑x∈second E v,p x := by
    change (∑x∈outN E v,w x)≤∑x∈second E v,w x at good
    rw [trim _ (fun x hx => ((mem_outN ..).mp hx).2.1),
      trim _ (fun x hx => by obtain ⟨_,_,b,_,bx⟩ := (mem_second ..).mp hx; exact bx.2.1),parentsEq] at good
    exact good
  have full {z : V} (hz : z∈neutral A v∩S) : z∈second E v := by
    by_contra miss
    have extSub : insert z (second E v)⊆neutral A v∩S := insert_subset hz backSub
    have bound := sum_le_sum_of_subset_of_nonneg (f:=p) extSub
      (fun x hx _ => (pos x (mem_inter.mp hx).2).le)
    rw [sum_insert miss] at bound
    linarith [paid v vs,pos z (mem_inter.mp hz).2]
  let O := outN A v∩K
  let B := K \ insert v O
  have bm (x : V) : x∈B ↔ x∈K ∧ x≠v ∧ x∉O := by simp [B]
  have om (x : V) : x∈O ↔ A v x ∧ x∈K := by simp [O]
  obtain ⟨q,qs,qv⟩ := parent v vs
  have bn : B.Nonempty := ⟨q,(bm q).mpr ⟨stay v vk q qs qv,fun e => by subst q; exact di _ _ qv qv,
    fun h => di _ _ qv ((om q).mp h).1⟩⟩
  obtain ⟨t,ht,z,hz,tz⟩ : ∃t∈O,∃z∈B,A t z := by
    by_contra! no
    have bk : B⊆K := fun x hx => ((bm x).mp hx).1
    have bc : closed B := by
      intro b hb u us ub
      refine (bm u).mpr ⟨stay b (bk hb) u us ub,?_,fun h => no u h b hb ub⟩
      rintro rfl
      exact ((bm b).mp hb).2.2 ((om b).mpr ⟨ub,bk hb⟩)
    have bound := least B ((member B).mpr ⟨bn,bk.trans sub,bc⟩)
    have eq := eq_of_subset_of_card_le bk bound
    exact ((bm v).mp (eq ▸ vk)).2.1 rfl
  have vt := ((om t).mp ht).1
  obtain ⟨zk,zv,notOut⟩ := (bm z).mp hz
  have neutralZ : z∈neutral A v∩S := mem_inter.mpr
    ⟨(RowReplacement.neutral_iff ..).mpr ⟨zv,tri _ _ _ vt tz,fun h => notOut ((om z).mpr ⟨h,zk⟩)⟩,sub zk⟩
  obtain ⟨_,_,u,vu,uz⟩ := (mem_second ..).mp (full neutralZ)
  have uv : A u v := vu.2.2
  have zu : A z u := uz.2.2
  have marks := And.intro (sub ((om t).mp ht).2) (And.intro (sub zk) (sub vu.2.1))
  let m : Fin 4 → V := ![v,t,z,u]
  refine ⟨m,?_,?_,?_⟩
  · intro i j eq
    fin_cases i <;> fin_cases j <;> simp [m] at eq ⊢ <;> grind
  · intro i
    fin_cases i
    · exact vs
    · exact marks.1
    · exact marks.2.1
    · exact marks.2.2
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [m] <;> grind

/-- At an arbitrary tight-floor irreducible endpoint, four indegree
minimizers form an induced directed square and each reaches its entire
ambient neutral row in two steps. No induction on degree is assumed. -/
theorem induced_square_of_tight_floor [Nonempty V] {d t : ℕ} (g : RowReplacement.Regular A d) (pos : 0<d)
    (order : Fintype.card V+t=3*d) (floor : ∀u,d≤(inN A u).card+t+1)
    (irreducible : ∀K : Finset V,K.Nonempty → (∀v∈K,∀x,A v x → x∈K) → K=univ) :
    ∃ m : Fin 4 → V, Function.Injective m ∧ (∀i j,A (m i) (m j) ↔ i+1=j) ∧
      ∀i,(inN A (m i)).card+t+1=d ∧ second A (m i)=neutral A (m i) := by
  classical
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card+t=3*d := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card≤(outN A u).card := by
    rw [g.degree]; have := parts u; have := floor u; omega
  have sub := second_subset_neutral g.triangle
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A g.digon (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pu : 0<p u) : second A u=neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have tight (u : V) (pu : 0<p u) : (inN A u).card+t+1=d := by
    have e := good u pu; rw [full u pu,g.degree] at e; have := parts u; omega
  obtain ⟨v,_,pv⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
    (show 0<∑ x,p x by rw [hp.2]; norm_num)
  obtain ⟨K,kn,first,_,closed⟩ := supported_heads_closed g.digon g.triangle p hp.1 bal full
    ⟨v,pv,card_pos.mp ((g.degree v).symm ▸ pos)⟩
  have allK := irreducible K kn closed
  let S := univ.filter fun u => 0<p u
  have memS (u : V) : u∈S ↔ 0<p u := by simp [S]
  have parents (x : V) : ∃ u∈S,A u x := by
    obtain ⟨u,pu,ux⟩ := (first x).mp (allK ▸ mem_univ x)
    exact ⟨u,(memS u).mpr pu,ux⟩
  have trim (T : Finset V) : (∑u∈T∩S,p u)=∑u∈T,p u :=
    sum_subset inter_subset_left (fun u hu miss => le_antisymm
      (le_of_not_gt (fun pu => miss (mem_inter.mpr ⟨hu,(memS u).mpr pu⟩))) (hp.1 u))
  have paid (x : V) : (∑u∈neutral A x∩S,p u)≤∑u∈inN A x∩S,p u := by
    rw [trim,trim]
    have symmN (u : V) : x∈neutral A u ↔ u∈neutral A x := by
      simp only [RowReplacement.neutral_iff]; grind
    have equal : incomingMass (outN A) p x=incomingMass (neutral A) p x := by
      rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
      apply sum_congr rfl
      intro u _
      by_cases pu : 0<p u
      · simp [full u pu]
      · have zero := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [zero]
    have cut : univ.filter (fun u => u∈neutral A x)=neutral A x := by ext; simp
    simp only [incomingMass,mem_outN,symmN,cut] at equal
    exact equal.ge
  obtain ⟨m,inj,marked,cycle⟩ := induced_square_of_parent_mass g.digon g.triangle S
    ⟨v,(memS v).mpr pv⟩ p (fun u hu => (memS u).mp hu) (fun u _ => parents u) (fun u _ => paid u)
  exact ⟨m,inj,cycle,fun i => ⟨tight _ ((memS _).mp (marked i)),full _ ((memS _).mp (marked i))⟩⟩

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.induced_square_of_parent_mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.induced_square_of_parent_mass

/-- info: 'CH.TrianglePayment.induced_square_of_tight_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.induced_square_of_tight_floor

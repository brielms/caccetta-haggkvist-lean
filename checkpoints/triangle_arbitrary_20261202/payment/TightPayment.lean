import checkpoints.triangle_arbitrary_20261202.payment.MarkedPayment

namespace CH.TrianglePayment.Alternating
open Finset CH.CompromiseSeven CH.CompromiseWeighted CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.WeightedSeymour CH.CompromiseGame
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {A : V → V → Prop} [DecidableRel A]

omit [Nonempty V] in
/-- Total ambient excess of neutral over outgoing weight. If the two
weights agree on a marked set, the entire excess lies on its complement.
Only the size difference of rows carrying positive weight is used. -/
theorem exterior_excess (S : Finset V) (q : V → ℝ) (hq : q∈simplex) (c : ℝ)
    (rows : ∀x,0<q x → ((neutral A x).card:ℝ) = (inN A x).card+c)
    (eq : ∀x∈S,incomingMass (neutral A) q x = incomingMass (inN A) q x) :
    (∑x∈univ\S,incomingMass (neutral A) q x) =
      (∑x∈univ\S,incomingMass (inN A) q x)+c := by
  have term (x : V) : (neutral A x).card*q x = (inN A x).card*q x+c*q x := by
    by_cases px : 0<q x
    · rw [rows x px,add_mul]
    · have z := le_antisymm (le_of_not_gt px) (hq.1 x); simp [z]
  have all := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => term x)
  simp only [sum_add_distrib,←mul_sum,hq.2,mul_one,←sum_incoming] at all
  have inside := sum_congr (s₁:=S) rfl eq
  linarith [sum_sdiff (f:=incomingMass (neutral A) q) (subset_univ S),
    sum_sdiff (f:=incomingMass (inN A) q) (subset_univ S)]

/-- A tight-floor graph has a marked set consisting of exact, full rows.
On the whole induced set some probability weighting makes every forward
first row equal its strict second row. A single occupied vertex pays the
weighted compromise. The same weighting, extended by zero, balances at
every mark and leaves the entire ambient excess of t+1 outside the set. -/
theorem tight_payment {d t : ℕ} (g : RowReplacement.Regular A d)
    (order : Fintype.card V+t = 3*d) (floor : ∀u,d ≤ (inN A u).card+t+1) :
    ∃S : Finset V,S.Nonempty ∧ (∀x∈S,(inN A x).card+t+1 = d ∧ second A x = neutral A x) ∧
      ∃ q : V → ℝ,q∈simplex ∧ (∀x,x∉S → q x = 0) ∧
        (∀x∈S,incomingMass (neutral A) q x = incomingMass (inN A) q x) ∧
        ((∑x∈univ\S,incomingMass (neutral A) q x) = (∑x∈univ\S,incomingMass (inN A) q x)+((t:ℝ)+1)) ∧
        let E (x y : S) := A x y
        let w (x : S) := q x
        (∀x,secondWeight E w x = outWeight E w x) ∧
          ∃v,0<w v ∧ 2*outWeight E w v ≤ inWeight E w v+secondWeight E w v := by
  classical
  have parts (u : V) : 1+d+(neutral A u).card+(inN A u).card+t = 3*d := by
    obtain ⟨e,f⟩ := partition_sizes (fun x h => g.digon x x h h) g.digon u
    rw [g.degree] at e; omega
  have small (u : V) : (neutral A u).card ≤ (outN A u).card := by
    rw [g.degree]; have := parts u; have := floor u; omega
  have sub := second_subset_neutral g.triangle
  obtain ⟨p,hp,bal,good⟩ := equality_distribution A g.digon (fun u => (card_le_card (sub u)).trans (small u))
  have full (u : V) (pu : 0<p u) : second A u = neutral A u :=
    eq_of_subset_of_card_le (sub u) ((good u pu).symm ▸ small u)
  have tight (u : V) (pu : 0<p u) : (inN A u).card+t+1 = d := by
    have e := good u pu; rw [full u pu,g.degree] at e; have := parts u; omega
  obtain ⟨v,_,pv⟩ := (sum_pos_iff_of_nonneg (s:=(univ:Finset V)) (fun x _ => hp.1 x)).mp
    (show 0<∑x,p x by rw [hp.2]; norm_num)
  let S := univ.filter fun u => 0<p u
  have memS (u : V) : u∈S ↔ 0<p u := by simp [S]
  have offP (x : V) (hx : x∉S) : p x = 0 :=
    le_antisymm (le_of_not_gt (fun px => hx ((memS x).mpr px))) (hp.1 x)
  let : Nonempty S := ⟨⟨v,(memS v).mpr pv⟩⟩
  let E (x y : S) := A x y
  have trim (W : V → ℝ) (off : ∀x,x∉S → W x = 0) (P : V → Prop) [DecidablePred P] :
      (∑u∈univ.filter P,W u) = ∑u : S,if P u then W u else 0 := by
    rw [sum_filter,sum_coe_sort S (fun x => if P x then W x else 0)]
    exact (sum_subset (subset_univ _) (fun x _ hx => by simp [off x hx])).symm
  have nrow (x : S) : neutral E x = univ.filter (fun y : S => x.val∈neutral A y.val) := by
    ext y
    simp only [mem_filter,mem_univ,true_and,RowReplacement.neutral_iff,E,ne_eq,Subtype.ext_iff]
    grind
  have eqP x : incomingMass (outN A) p x = incomingMass (neutral A) p x := by
    rw [bal,incomingMass,incomingMass,sum_filter,sum_filter]
    apply sum_congr rfl
    intro u _
    by_cases pu : 0<p u
    · simp [full u pu]
    · have zero := le_antisymm (le_of_not_gt pu) (hp.1 u); simp [zero]
  have paid (x : S) : mass (fun y : S => p y) (neutral E x) ≤ inWeight E (fun y : S => p y) x := by
    have same := (eqP x.val).ge
    simp only [incomingMass,trim p offP,mem_outN] at same
    simpa only [mass,nrow,sum_filter,inWeight,inN,E] using same
  obtain ⟨q,hq,same,pays⟩ := marked_payment (A:=E) (fun _ _ => g.digon _ _)
    (fun _ _ _ => g.triangle _ _ _) (fun x : S => p x) (fun x => (memS _).mp x.2) paid
  let Q (x : V) := if h : x∈S then q ⟨x,h⟩ else 0
  have qr (x : S) : Q x = q x := by simp [Q,x.2]
  have off (x : V) (hx : x∉S) : Q x = 0 := by simp [Q,hx]
  have hQ : Q∈simplex := by
    refine ⟨fun x => ?_,?_⟩
    · by_cases hx : x∈S
      · exact (qr ⟨x,hx⟩).symm ▸ hq.1 ⟨x,hx⟩
      · rw [off x hx]
    · have total := trim Q off (fun _ => True)
      have unit : (∑x,Q x) = ∑u : S,q u := by
        simpa [qr] using total
      exact unit.trans hq.2
  have eq (x : V) (hx : x∈S) : incomingMass (neutral A) Q x = incomingMass (inN A) Q x := by
    have h := (same ⟨x,hx⟩).1.symm
    simp only [mass,nrow,outWeight,outN,sum_filter,E] at h
    simpa only [incomingMass,trim Q off,mem_inN,qr] using h
  have rows (x : V) (px : 0<Q x) : ((neutral A x).card:ℝ) = (inN A x).card+((t:ℝ)+1) := by
    have hx : x∈S := by by_contra no; rw [off x no] at px; exact (lt_irrefl _ px)
    have near := tight x ((memS x).mp hx)
    have pn := parts x
    exact_mod_cast (show (neutral A x).card = (inN A x).card+(t+1) by omega)
  refine ⟨S,⟨v,(memS v).mpr pv⟩,fun x hx => ⟨tight x ((memS x).mp hx),full x ((memS x).mp hx)⟩,
    Q,hQ,off,eq,exterior_excess S Q hQ ((t:ℝ)+1) rows eq,?_⟩
  change (∀x,secondWeight E (fun y : S => Q y) x = outWeight E (fun y : S => Q y) x) ∧
    ∃v,0<Q v.val ∧ 2*outWeight E (fun y : S => Q y) v ≤ inWeight E (fun y : S => Q y) v+secondWeight E (fun y : S => Q y) v
  simpa only [qr] using And.intro (fun x => (same x).2) pays

end CH.TrianglePayment.Alternating

/-- info: 'CH.TrianglePayment.Alternating.tight_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Alternating.tight_payment

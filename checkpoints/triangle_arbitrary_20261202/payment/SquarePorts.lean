import checkpoints.triangle_arbitrary_20261202.payment.PortCapacity
import Mathlib.Tactic.DeriveFintype

namespace CH.TrianglePayment.Square
open Finset CH.CompromiseSeven

inductive Port where
  | root (i : Fin 4) | single (i : Fin 4) | along (i : Fin 4) | across (i : Fin 4)
  deriving DecidableEq, Fintype

/-- The four roles relative to a marked vertex are incoming from the mark,
outgoing to the mark, neutral, and the mark itself, in that order. -/
def role (t : Port) (j : Fin 4) : Fin 4 :=
  match t with
  | .root i => if j=i then 3 else if j+1=i then 0 else if i+1=j then 1 else 2
  | .single i => if j=i then 0 else if j+1=i then 2 else 1
  | .along i => if j=i ∨ j+1=i then 0 else 2
  | .across i => if j=i ∨ j=i+2 then 0 else 2

def double : Port → Bool | .along _ | .across _ => true | _ => false
def root : Port → Bool | .root _ => true | _ => false
def across : Port → Bool | .across _ => true | _ => false
def external (k : Fin 4) (t : Port) (j : Fin 4) : ℤ := if !root t ∧ role t j=k then 1 else 0
def single (t : Port) (i : Fin 4) : ℤ := if t=.single i then 1 else 0

private theorem port_counts : ∀ t : Port, (∑ j : Fin 4, if role t j=0 then (1:ℕ) else 0)=
    1+(if double t then 1 else 0) := by decide +kernel

/-- Local incidence identity for each of the four possible single-hit classes. -/
private theorem single_bound : ∀ (z : Port) (i : Fin 4),
    4*single z i ≤ external 0 z i-external 0 z (i+1)+external 0 z (i+2)-external 0 z (i+3)+
      external 1 z (i+1)+2*external 1 z (i+2)-external 1 z (i+3)+2*(if across z then 1 else 0) := by decide +kernel

/-- If a double-hit column sends an arc to a column outside its class, its
target must be the unique compatible single-hit class. Opposite hits permit none. -/
private theorem compatible : ∀ t u : Port, double t=true → double u=false → root u=false →
    (∀ j, role t j=0 → role u j≠1) → ∃ i, t=.along i ∧ u=.single i := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

/-- At order 3d−t, opposite double hits must pay for all three units of
internal arc shortage per double-hit vertex. -/
theorem profile_opposite_capacity {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (di : ∀ u v, A u v → ¬A v u)
    (deg : ∀ x, (outN A x).card=d) (f : V → Port)
    (hits : ∀ i, (∑ x, if role (f x) i=0 then 1 else 0)=d)
    (extHead : ∀ i, (∑ x,external 0 (f x) i)=(d:ℤ)-1)
    (extBack : ∀ i, (∑ x,external 1 (f x) i)=(d:ℤ)-t-2)
    (noRoot : ∀ x y, double (f x)=true → root (f y)=true → ¬A x y)
    (noTri : ∀ x y, A x y → ∀ j, role (f x) j=0 → role (f y) j≠1) :
    let F := univ.filter fun x => double (f x)=true
    let E := univ.filter fun x => across (f x)=true
    F.card=d+t ∧ (∀ x∈F, F.card+2≤2*(outN A x∩F).card+E.card) ∧
      E⊆F ∧ (∀ x∈E, outN A x⊆F) ∧ 3*(d+t)+E.card*E.card≤2*E.card*(t+1) := by
  classical
  let F := univ.filter (fun x => double (f x)=true)
  let E := univ.filter (fun x => across (f x)=true)
  let G := F \ E
  let B := d+E.card-(t+2)
  have memF (x : V) : x∈F ↔ double (f x)=true := by simp [F]
  have memE (x : V) : x∈E ↔ across (f x)=true := by simp [E]
  have subEF : E⊆F := by
    intro x hx
    have h := (memE x).mp hx
    apply (memF x).mpr
    cases e : f x <;> simp [e,across,double] at h ⊢
  have size : F.card=d+t := by
    have count := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => port_counts (f x))
    rw [sum_comm] at count
    simp only [hits,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
      sum_boole,mul_one] at count
    change 4*d=Fintype.card V+F.card at count
    omega
  have width (i : Fin 4) : 2*(univ.filter fun x => f x=.single i).card+t+2≤d+E.card := by
    have count := sum_le_sum (s:=(univ:Finset V)) (fun x _ => single_bound (f x) i)
    simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,extHead,extBack,single,sum_boole] at count
    dsimp only [E]; omega
  have Bsize : B+t+2=d+E.card := by have := width 0; dsimp [B]; omega
  have exitClass {x y : V} (hx : x∈F) (hy : y∉F) (xy : A x y) :
      ∃ i, f x=.along i ∧ f y=.single i := by
    apply compatible _ _ ((memF x).mp hx) (Bool.eq_false_iff.mpr (fun h => hy ((memF y).mpr h)))
    · exact Bool.eq_false_iff.mpr (fun h => noRoot x y ((memF x).mp hx) h xy)
    · exact noTri x y xy
  have exits (x : V) (hx : x∈F) : 2*(outN A x \ F).card ≤ if x∈G then B else 0 := by
    by_cases any : (outN A x \ F).Nonempty
    · obtain ⟨y,hy⟩ := any
      obtain ⟨i,kind,_⟩ := exitClass hx (mem_sdiff.mp hy).2 ((mem_outN ..).mp (mem_sdiff.mp hy).1)
      have good : x∈G := mem_sdiff.mpr ⟨hx,fun he => by
        have h := (memE x).mp he; simp [kind,across] at h⟩
      have sub : outN A x \ F ⊆ univ.filter fun y => f y=.single i := by
        intro y hy
        obtain ⟨j,ej,ey⟩ := exitClass hx (mem_sdiff.mp hy).2 ((mem_outN ..).mp (mem_sdiff.mp hy).1)
        have ij : i=j := Port.along.inj (kind.symm.trans ej)
        exact mem_filter.mpr ⟨mem_univ _,ij ▸ ey⟩
      rw [ite_eq_left good]
      have := card_le_card sub; have := width i; omega
    · simp [not_nonempty_iff_eq_empty.mp any]
  have row (x : V) (hx : x∈F) : 2*d ≤ 2*(outN A x∩F).card+(if x∈G then B else 0) := by
    have split := card_sdiff_add_card_inter (outN A x) F
    rw [deg] at split
    have := exits x hx; omega
  have coeff : (∑ x∈F,if x∈G then B else 0)=G.card*B := by
    rw [←sum_filter]
    have eq : F.filter (·∈G)=G := by ext x; simp [G]
    simp [eq,smul_eq_mul]
  have cap := sum_le_sum row
  simp only [sum_const,smul_eq_mul,sum_add_distrib,←mul_sum,coeff] at cap
  have upper := CH.CompromiseEleven.twice_internal_arcs di F
  have raw : F.card*(2*d) ≤ F.card*(F.card-1)+G.card*B := by omega
  have rawZ : (F.card:ℤ)*(2*d) ≤ F.card*((F.card-1:ℕ):ℤ)+G.card*B := by exact_mod_cast raw
  have part : G.card+E.card=F.card := card_sdiff_add_card_eq_card subEF
  have fZ : (F.card:ℤ)=d+t := by exact_mod_cast size
  have fPrev : ((F.card-1:ℕ):ℤ)=d+t-1 := by omega
  have gZ : (G.card:ℤ)=d+t-E.card := by omega
  have bZ : (B:ℤ)=d+E.card-t-2 := by omega
  rw [fPrev,gZ,bZ,fZ] at rawZ
  refine ⟨size,?_,subEF,?_,?_⟩
  · intro x hx
    change F.card+2≤2*(outN A x∩F).card+E.card
    have h := row x hx
    by_cases z : x∈G <;> simp [z] at h <;> omega
  · intro x hx y hy
    by_contra outside
    obtain ⟨i,kind,_⟩ := exitClass (subEF hx) outside ((mem_outN ..).mp hy)
    have h := (memE x).mp hx
    simp [kind,across] at h
  change 3*(d+t)+E.card*E.card≤2*E.card*(t+1)
  zify; nlinarith only [rawZ]

/-- At order 3d−t, opposite double hits must pay for all three units of
internal arc shortage per double-hit vertex. -/
theorem profile_opposite_bound {d t : ℕ} (pos : 0<d) (order : Fintype.card V+t=3*d)
    (di : ∀ u v, A u v → ¬A v u)
    (deg : ∀ x, (outN A x).card=d) (f : V → Port)
    (hits : ∀ i, (∑ x, if role (f x) i=0 then 1 else 0)=d)
    (extHead : ∀ i, (∑ x,external 0 (f x) i)=(d:ℤ)-1)
    (extBack : ∀ i, (∑ x,external 1 (f x) i)=(d:ℤ)-t-2)
    (noRoot : ∀ x y, double (f x)=true → root (f y)=true → ¬A x y)
    (noTri : ∀ x y, A x y → ∀ j, role (f x) j=0 → role (f y) j≠1) :
    let e := (univ.filter fun x => across (f x)=true).card
    3*(d+t)+e*e≤2*e*(t+1) := by
  exact (profile_opposite_capacity pos order di deg f hits extHead extBack noRoot noTri).2.2.2.2

/-- The opposite count can pay at most the square of one plus the order deficit. -/
theorem square_envelope {d t e : ℕ} (h : 3*(d+t)+e*e≤2*e*(t+1)) : 3*(d+t)≤(t+1)^2 := by
  zify at h ⊢; nlinarith only [h,sq_nonneg ((e:ℤ)-(t+1))]

/-- No triangle-free regular graph at critical order admits the balanced
square profile. The mark degrees are arbitrary positive integers. -/
theorem exclude_profile {d : ℕ} (pos : 0<d) (order : Fintype.card V=3*d)
    (di : ∀ u v, A u v → ¬A v u)
    (deg : ∀ x, (outN A x).card=d) (f : V → Port)
    (hits : ∀ i, (∑ x, if role (f x) i=0 then 1 else 0)=d)
    (extHead : ∀ i, (∑ x,external 0 (f x) i)=(d:ℤ)-1)
    (extBack : ∀ i, (∑ x,external 1 (f x) i)=(d:ℤ)-2)
    (noRoot : ∀ x y, double (f x)=true → root (f y)=true → ¬A x y)
    (noTri : ∀ x y, A x y → ∀ j, role (f x) j=0 → role (f y) j≠1) : False := by
  have h := square_envelope (profile_opposite_bound (t:=0) pos (by simpa using order) di deg f hits extHead
    (by simpa using extBack) noRoot noTri)
  omega

end CH.TrianglePayment.Square

/-- info: 'CH.TrianglePayment.Square.exclude_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.exclude_profile

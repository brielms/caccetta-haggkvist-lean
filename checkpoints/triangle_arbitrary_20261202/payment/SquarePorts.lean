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
private theorem single_count : ∀ (t : Port) (i : Fin 4), across t=false →
    4*single t i = external 0 t i-external 0 t (i+1)+external 0 t (i+2)-external 0 t (i+3)+
      external 1 t (i+1)+2*external 1 t (i+2)-external 1 t (i+3) := by decide +kernel

/-- If a double-hit column sends an arc to a column outside its class, its
target must be the unique compatible single-hit class. Opposite hits permit none. -/
private theorem compatible : ∀ t u : Port, double t=true → double u=false → root u=false →
    (∀ j, role t j=0 → role u j≠1) → ∃ i, t=.along i ∧ u=.single i := by decide +kernel

variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A]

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
  classical
  let F := univ.filter (fun x => double (f x)=true)
  have memF (x : V) : x∈F ↔ double (f x)=true := by simp [F]
  have size : F.card=d := by
    have count := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => port_counts (f x))
    rw [sum_comm] at count
    simp only [hits,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_add_distrib,
      sum_boole,mul_one] at count
    change 4*d=Fintype.card V+F.card at count
    omega
  have exitClass {x y : V} (hx : x∈F) (hy : y∉F) (xy : A x y) :
      ∃ i, f x=.along i ∧ f y=.single i := by
    apply compatible _ _ ((memF x).mp hx) (Bool.eq_false_iff.mpr (fun h => hy ((memF y).mpr h)))
    · exact Bool.eq_false_iff.mpr (fun h => noRoot x y ((memF x).mp hx) h xy)
    · exact noTri x y xy
  have noAcross (x : V) : across (f x)=false := by
    cases h : f x with
    | root i => rfl
    | single i => rfl
    | along i => rfl
    | across i =>
      exfalso
      have member : x∈F := (memF x).mpr (by rw [h]; rfl)
      have sub : outN A x⊆F.erase x := by
        intro y hy
        have xy := (mem_outN ..).mp hy
        apply mem_erase.mpr
        refine ⟨fun e => di x x (e ▸ xy) (e ▸ xy),?_⟩
        by_contra ext
        obtain ⟨j,e,_⟩ := exitClass member ext xy
        simp [h] at e
      have bound := card_le_card sub
      rw [deg,card_erase_of_mem member,size] at bound
      omega
  have width (i : Fin 4) : 2*(univ.filter fun x => f x=.single i).card+2=d := by
    have count := sum_congr (s₁:=(univ:Finset V)) rfl (fun x _ => single_count (f x) i (noAcross x))
    simp only [←mul_sum,sum_sub_distrib,sum_add_distrib,extHead,extBack] at count
    simp only [single,sum_boole] at count
    omega
  have row (x : V) (hx : x∈F) : d+2 ≤ 2*(outN A x∩F).card := by
    obtain ⟨i,kind⟩ : ∃ i, f x=.along i := by
      cases h : f x with
      | root i => have := (memF x).mp hx; simp [h,double] at this
      | single i => have := (memF x).mp hx; simp [h,double] at this
      | along i => exact ⟨i,rfl⟩
      | across i => have := noAcross x; simp [h,across] at this
    have sub : outN A x \ F ⊆ univ.filter fun y => f y=.single i := by
      intro y hy
      obtain ⟨j,ej,ey⟩ := exitClass hx (mem_sdiff.mp hy).2 ((mem_outN ..).mp (mem_sdiff.mp hy).1)
      have ij : i=j := Port.along.inj (kind.symm.trans ej)
      exact mem_filter.mpr ⟨mem_univ _,ij ▸ ey⟩
    have bound := card_le_card sub
    have split := card_sdiff_add_card_inter (outN A x) F
    rw [deg] at split
    have := width i; omega
  have cap := sum_le_sum row
  simp only [sum_const,smul_eq_mul,←mul_sum,size] at cap
  have upper := CH.CompromiseEleven.twice_internal_arcs di F
  rw [size] at upper
  have := Nat.le_of_mul_le_mul_left (cap.trans upper) pos
  omega

end CH.TrianglePayment.Square

/-- info: 'CH.TrianglePayment.Square.exclude_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.Square.exclude_profile

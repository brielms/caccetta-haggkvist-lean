import checkpoints.triangle_arbitrary_20261202.payment.SupportSquare

namespace CH.TrianglePayment
open Finset CH.CompromiseSeven CH.CompromiseGeneric CH.CompromiseGeneric.MaxRoot
open CH.CompromiseGeneric.RowReplacement CH.CompromiseGeneric.WeightedSeymour
variable {V : Type*} [Fintype V] [DecidableEq V] {A : V → V → Prop} [DecidableRel A] {d : ℕ}

/-- A missed neutral tail can redirect a prescribed old arc. The deleted
column loses exactly one parent and all outgoing degrees are retained. -/
theorem drop_donor (g : Regular A d) {u b x : V} (old : A u b)
    (neutralX : u∈neutral A x) (miss : u∉second A x) :
    Regular (replace A u b x) d ∧ (inN (replace A u b x) b).card+1 = (inN A b).card := by
  obtain ⟨ux,noUX,noXU⟩ := (neutral_iff ..).mp neutralX
  have short (m : V) (xm : A x m) : ¬A m u := fun mu => miss ((mem_second ..).mpr ⟨ux,noXU,m,xm,mu⟩)
  have bx : b≠x := by rintro rfl; exact noUX old
  have row : inN (replace A u b x) b = (inN A b).erase u := by
    ext y; by_cases yu : y = u <;> simp [replace,yu,bx]
  have pos : 0<(inN A b).card := card_pos.mpr ⟨u,(mem_inN ..).mpr old⟩
  refine ⟨regular_replace g old noUX ux noXU short,?_⟩
  rw [row,card_erase_of_mem ((mem_inN ..).mpr old)]; omega

/-- Either one can lower the global indegree floor by a single row switch,
or every parent of a floor vertex receives a directed two-step path from
each of its neutral vertices. -/
theorem lower_floor_or_reverse_full (g : Regular A d) (h : ℕ) :
    (∃u b x,(inN A b).card = h ∧ A u b ∧ Regular (replace A u b x) d ∧
      (inN (replace A u b x) b).card+1 = h) ∨
    ∀u b,(inN A b).card = h → A u b → ∀x,u∈neutral A x → u∈second A x := by
  classical
  by_cases descend : ∃u b x,(inN A b).card = h ∧ A u b ∧ u∈neutral A x ∧ u∉second A x
  · obtain ⟨u,b,x,bh,ub,n,miss⟩ := descend
    obtain ⟨reg,drop⟩ := drop_donor g ub n miss
    exact Or.inl ⟨u,b,x,bh,ub,reg,drop.trans bh⟩
  · exact Or.inr (fun u b bh ub x n => by by_contra miss; exact descend ⟨u,b,x,bh,ub,n,miss⟩)

/-- At a tight-floor irreducible endpoint, either a single row switch
drops a vertex strictly below the floor, or the four vertices of an
induced directed square are full in both directions against every
ambient neutral vertex. -/
theorem lower_floor_or_ambient_square [Nonempty V] {t : ℕ} (g : Regular A d) (dp : 0<d)
    (order : Fintype.card V+t = 3*d) (floor : ∀u,d ≤ (inN A u).card+t+1)
    (irreducible : ∀K : Finset V,K.Nonempty → (∀v∈K,∀x,A v x → x∈K) → K = univ) :
    (∃u b x,A u b ∧ Regular (replace A u b x) d ∧ (inN (replace A u b x) b).card+t+1<d) ∨
    ∃m : Fin 4 → V,Function.Injective m ∧ (∀i j,A (m i) (m j) ↔ i+1 = j) ∧
      ∀i,(inN A (m i)).card+t+1 = d ∧ second A (m i) = neutral A (m i) ∧
        ∀x,m i∈neutral A x → m i∈second A x := by
  obtain ⟨m,inj,cycle,marks⟩ := induced_square_of_tight_floor g dp order floor irreducible
  rcases lower_floor_or_reverse_full g ((inN A (m 0)).card) with drop|back
  · obtain ⟨u,b,x,_,ub,reg,smaller⟩ := drop
    exact Or.inl ⟨u,b,x,ub,reg,by have := (marks 0).1; omega⟩
  · refine Or.inr ⟨m,inj,cycle,fun i => ⟨(marks i).1,(marks i).2,?_⟩⟩
    apply back _ (m (i+1)) _ ((cycle i (i+1)).mpr rfl)
    have := (marks (i+1)).1; have := (marks 0).1; omega

/-- In the absence of a lowering switch, every two-edge path through a
minimum vertex either has a transitive shortcut or extends to an induced
directed square. Its last new vertex is a strict second neighbor of the
minimum vertex. -/
theorem floor_path_square (di : ∀a b,A a b → ¬A b a)
    (tri : ∀a b c,A a b → A b c → ¬A c a) {u b x : V} (ub : A u b) (bx : A b x)
    (full : ∀v,u∈neutral A v → u∈second A v) :
    A u x ∨ ∃y∈second A b,A x y ∧ A y u := by
  by_cases ux : A u x
  · exact Or.inl ux
  · have ne : u≠x := by rintro rfl; exact di _ _ ub bx
    have n : u∈neutral A x := (neutral_iff ..).mpr ⟨ne,ux,tri _ _ _ ub bx⟩
    obtain ⟨_,_,y,xy,yu⟩ := (mem_second ..).mp (full x n)
    refine Or.inr ⟨y,(mem_second ..).mpr ⟨?_,tri _ _ _ yu ub,x,bx,xy⟩,xy,yu⟩
    intro same; subst y; exact di _ _ bx xy

/-- Count strict two-step targets in any finite collection of reverse-full
marks. If every marked neutral row exceeds its parent row by the same
amount, the excess is multiplied by the number of marks. -/
theorem marked_second_excess {I : Type*} [Fintype I] (m : I → V)
    (tri : ∀a b c,A a b → A b c → ¬A c a)
    (full : ∀i x,m i∈neutral A x → m i∈second A x) (c : ℕ)
    (excess : ∀i,(neutral A (m i)).card = (inN A (m i)).card+c) :
    (∑x,∑i,if m i∈second A x then 1 else 0) =
      (∑x,∑i,if A x (m i) then 1 else 0)+Fintype.card I*c := by
  classical
  have cols (i : I) (x : V) : m i∈second A x ↔ x∈neutral A (m i) := by
    have flip : m i∈neutral A x ↔ x∈neutral A (m i) := by simp only [neutral_iff]; grind
    exact ⟨fun h => flip.mp (second_subset_neutral tri x h),fun h => full i x (flip.mpr h)⟩
  have row (i : I) : (∑x,if m i∈second A x then (1:ℕ) else 0) =
      (∑x,if A x (m i) then 1 else 0)+c := by
    simpa [cols,inN,←sum_filter] using excess i
  have total := sum_congr (s₁:=(univ:Finset I)) rfl (fun i _ => row i)
  rw [sum_comm (f:=fun i x => if m i∈second A x then (1:ℕ) else 0)] at total
  simpa only [sum_add_distrib,sum_comm (f:=fun i x => if A x (m i) then (1:ℕ) else 0),
    sum_const,card_univ,smul_eq_mul] using total

/-- In the two-sided square case the excess of strict second hits is
positive at a vertex outside the marked square. -/
theorem outside_square_excess (tri : ∀a b c,A a b → A b c → ¬A c a)
    (m : Fin 4 → V) (inject : Function.Injective m) (cycle : ∀i j,A (m i) (m j) ↔ i+1=j)
    (full : ∀i x,m i∈neutral A x → m i∈second A x) {c : ℕ} (pos : 0<c)
    (excess : ∀i,(neutral A (m i)).card = (inN A (m i)).card+c) :
    ∃x,(∀i,m i≠x) ∧ (∑i,if A x (m i) then (1:ℕ) else 0) <
      ∑i,if m i∈second A x then 1 else 0 := by
  classical
  have total := marked_second_excess m tri full c excess
  have square (i : Fin 4) : (∑j,if m j∈second A (m i) then (1:ℕ) else 0) =
      ∑j,if A (m i) (m j) then 1 else 0 := by
    have neu (j : Fin 4) : m j∈neutral A (m i) ↔ j=i+2 := by
      rw [neutral_iff,inject.ne_iff,cycle,cycle]; fin_cases i <;> fin_cases j <;> decide
    have hit (j : Fin 4) : m j∈second A (m i) ↔ j=i+2 :=
      ⟨fun h => (neu j).mp (second_subset_neutral tri _ h),fun e => full _ _ ((neu j).mpr e)⟩
    simp [hit,cycle]
  by_contra! no
  have bound := sum_le_sum (s:=(univ:Finset V))
    (f:=fun x => ∑i,if m i∈second A x then (1:ℕ) else 0)
    (g:=fun x => ∑i,if A x (m i) then (1:ℕ) else 0) (fun x _ => by
      by_cases mark : ∃i,m i=x
      · obtain ⟨i,rfl⟩ := mark; exact (square i).le
      · exact no x (fun i e => mark ⟨i,e⟩))
  simp only [Fintype.card_fin] at total
  omega

end CH.TrianglePayment

/-- info: 'CH.TrianglePayment.lower_floor_or_ambient_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.lower_floor_or_ambient_square

/-- info: 'CH.TrianglePayment.outside_square_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CH.TrianglePayment.outside_square_excess

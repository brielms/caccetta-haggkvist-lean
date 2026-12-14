import checkpoints.direct_capstone.DirectCH.FiberJoin

/-! # Realizing nonstationary links as mixtures of walks, without changing any edge test -/
set_option autoImplicit false
namespace LeanCH.DirectCapstone.SquareLift
open Finset
open scoped Classical
noncomputable section

open CH3Capstone

variable {V : Type} [Fintype V] [DecidableEq V] {D : V → V → Prop} [DecidableRel D]
  {k : ℕ}

/-- Each positive atom follows a walk, indexed by the number of steps remaining. -/
structure Sample (D : V → V → Prop) (k : ℕ) (I : Type) where
  q : I → ℝ
  c : I → ℕ → V
  nn : ∀ i, 0 ≤ q i
  valid : ∀ i, 0 < q i → ∀ t < k, D (c i (t + 1)) (c i t)

namespace Links

theorem realize (L : Links D k) (hk : 0 < k) (n : ℕ) (hn : n ≤ k) :
    ∃ (I : Type) (_ : Fintype I) (B : Sample D n I),
      (∀ x, Fiber.mass (fun i => B.c i n) B.q x = L.p n x) ∧
      ∀ t < n, ∀ g : V → V → ℝ,
        (∑ i, B.q i * g (B.c i (t + 1)) (B.c i t)) = ∑ u, ∑ v, L.f t u v * g u v := by
  induction n with
  | zero =>
    have pn (v) : 0 ≤ L.p 0 v := by
      rw [← L.target 0 hk]
      exact sum_nonneg fun i _ => L.nn 0 hk i v
    refine ⟨V,inferInstance,⟨L.p 0,fun v _ => v,pn,by simp⟩,?_,by simp⟩
    intro x
    simp [Fiber.mass, sum_filter]
  | succ n ih =>
    obtain ⟨I,_,B,bm,bt⟩ := ih (by omega)
    let π (i : I) := B.c i n
    let f (x y : V) := L.f n y x
    have nf (x y) : 0 ≤ f x y := L.nn n hn y x
    have same (x) : ∑ y, f x y = Fiber.mass π B.q x := (L.target n hn x).trans (bm x).symm
    let q (z : I × V) := Fiber.join π B.q f z.1 z.2
    let c (z : I × V) (t : ℕ) := if t = n + 1 then z.2 else B.c z.1 t
    have good (z : I × V) (p : 0 < q z) (t : ℕ) (lt : t < n + 1) :
        D (c z (t + 1)) (c z t) := by
      by_cases e : t = n
      · subst t
        simp only [c, ↓reduceIte, Nat.ne_add_one]
        by_contra h
        have zero : f (π z.1) z.2 = 0 := L.along n hn _ _ h
        simp [q,Fiber.join,zero] at p
      have pq : 0 < B.q z.1 := (B.nn _).lt_of_ne fun zero => by
        simp [q,Fiber.join,← zero] at p
      simpa only [c, ite_eq_right (show t + 1 ≠ n + 1 by omega), ite_eq_right (show t ≠ n + 1 by omega)]
        using B.valid z.1 pq t (by omega)
    refine ⟨I × V, inferInstance, ⟨q,c,fun z => Fiber.nonneg B.nn nf π _ _,good⟩,?_,?_⟩
    · intro x
      have eq := Fiber.next_test nf same (fun _ y => if y = x then 1 else 0)
      rw [← L.source n hn x]
      simpa [Fiber.mass, sum_filter, mul_ite, q,c,f] using eq
    intro t ht g
    by_cases e : t = n
    · subst t
      have eq := Fiber.next_test nf same (fun x y => g y x)
      rw [sum_comm (f := fun u v => L.f n u v * g u v)]
      simpa [q,c,π,f] using eq
    have eq := (Fiber.first_test B.nn same (fun i => g (B.c i (t + 1)) (B.c i t))).trans
      (bt t (by omega) g)
    simpa only [q, c, ite_eq_right (show t + 1 ≠ n + 1 by omega), ite_eq_right (show t ≠ n + 1 by omega)]
      using eq

end Links

end
end LeanCH.DirectCapstone.SquareLift

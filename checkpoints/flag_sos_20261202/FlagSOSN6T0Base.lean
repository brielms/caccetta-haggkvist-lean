import checkpoints.flag_sos_20261202.FlagSOSN6T4Base

/-!
# Generic `N = 6`, `t = 0` Symmetrization Collapse (`S_6 = 720 → 10 × 72`)

Provides the certificate-independent bijection `Fin 10 × Bool × Fin 6 × Fin 6 ≃ Perm (Fin 6)`
plus the `t = 0` 3-trit graph code (`0..26`) and `S_3` swap helpers.
-/

namespace LeanCH.FlagSOS

open Finset

/-- Base-3 code in `0..26` for a 3-vertex oriented graph `(a, b, c)`. -/
def code3T0H {N : Nat} (H : FinDigraph N) (a b c : Fin N) : Nat :=
  edgeTritH H a b + 3 * edgeTritH H a c + 9 * edgeTritH H b c

lemma code3T0H_lt {N : Nat} (H : FinDigraph N) (a b c : Fin N) : code3T0H H a b c < 27 := by
  unfold code3T0H
  have h1 := edgeTritH_lt H a b
  have h2 := edgeTritH_lt H a c
  have h3 := edgeTritH_lt H b c
  omega

@[inline] def code3T0Mask (m : Nat) (a b c : Fin 6) : Nat :=
  t4EdgeTritMask m a.val b.val + 3 * t4EdgeTritMask m a.val c.val + 9 * t4EdgeTritMask m b.val c.val

lemma code3T0H_ofMask (m : Nat) (a b c : Fin 6) :
    code3T0H (ofMask 6 m) a b c = code3T0Mask m a b c := rfl

def swap01_t0 (c : Nat) : Nat :=
  flipTrit (c % 3) + 3 * ((c / 9) % 3) + 9 * ((c / 3) % 3)

def swap12_t0 (c : Nat) : Nat :=
  (c / 3) % 3 + 3 * (c % 3) + 9 * flipTrit ((c / 9) % 3)

lemma code3T0H_swap01 {N : Nat} {H : FinDigraph N} (h : H.TriFree) (a b c : Fin N) :
    code3T0H H b a c = swap01_t0 (code3T0H H a b c) := by
  unfold code3T0H swap01_t0
  rw [edgeTritH_symm h a b]
  have h1 := edgeTritH_lt H a b
  have h2 := edgeTritH_lt H a c
  have h3 := edgeTritH_lt H b c
  set s := edgeTritH H a b + 3 * edgeTritH H a c + 9 * edgeTritH H b c
  have d0 : s % 3 = edgeTritH H a b := by omega
  have d1 : s / 3 % 3 = edgeTritH H a c := by omega
  have d2 : s / 9 % 3 = edgeTritH H b c := by omega
  rw [d0, d1, d2]

lemma code3T0H_swap12 {N : Nat} {H : FinDigraph N} (h : H.TriFree) (a b c : Fin N) :
    code3T0H H a c b = swap12_t0 (code3T0H H a b c) := by
  unfold code3T0H swap12_t0
  rw [edgeTritH_symm h b c]
  have h1 := edgeTritH_lt H a b
  have h2 := edgeTritH_lt H a c
  have h3 := edgeTritH_lt H b c
  set s := edgeTritH H a b + 3 * edgeTritH H a c + 9 * edgeTritH H b c
  have d0 : s % 3 = edgeTritH H a b := by omega
  have d1 : s / 3 % 3 = edgeTritH H a c := by omega
  have d2 : s / 9 % 3 = edgeTritH H b c := by omega
  rw [d0, d1, d2]

def splits10Tree : BinTree Tup6 :=
  (.node (.node (.node (.node (.leaf (0, 1, 2, 3, 4, 5)) (.leaf (0, 3, 5, 1, 2, 4))) (.node (.leaf (0, 2, 3, 1, 4, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (0, 1, 4, 2, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (0, 2, 5, 1, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))))) (.node (.node (.node (.leaf (0, 1, 3, 2, 4, 5)) (.leaf (0, 4, 5, 1, 2, 3))) (.node (.leaf (0, 2, 4, 1, 3, 5)) (.leaf (0, 1, 2, 3, 4, 5)))) (.node (.node (.leaf (0, 1, 5, 2, 3, 4)) (.leaf (0, 1, 2, 3, 4, 5))) (.node (.leaf (0, 3, 4, 1, 2, 5)) (.leaf (0, 1, 2, 3, 4, 5))))))

def splits10 (i : Fin 10) : Tup6 := splits10Tree.get i.val

def perm3Tup (a b c : Fin 6) : Fin 6 → Fin 6 × Fin 6 × Fin 6
  | ⟨0, _⟩ => (a, b, c)
  | ⟨1, _⟩ => (a, c, b)
  | ⟨2, _⟩ => (b, a, c)
  | ⟨3, _⟩ => (b, c, a)
  | ⟨4, _⟩ => (c, a, b)
  | ⟨5, _⟩ => (c, b, a)

def perm3TupNat (a b c : Fin 6) : Nat → Fin 6 × Fin 6 × Fin 6
  | 0 => (a, b, c) | 1 => (a, c, b) | 2 => (b, a, c)
  | 3 => (b, c, a) | 4 => (c, a, b) | _ => (c, b, a)

def raw10 (p : Fin 10 × Bool × Fin 6 × Fin 6) : Tup6 :=
  let (a, b, c, d, e, f) := splits10 p.1
  let (x0, x1, x2) := perm3Tup a b c p.2.2.1
  let (y0, y1, y2) := perm3Tup d e f p.2.2.2
  if p.2.1 then (y0, y1, y2, x0, x1, x2) else (x0, x1, x2, y0, y1, y2)

private def raw10Nat (i : Nat) (sw : Bool) (s1 s2 : Nat) : Tup6 :=
  let (a, b, c, d, e, f) := splits10Tree.get i
  let (x0, x1, x2) := perm3TupNat a b c s1
  let (y0, y1, y2) := perm3TupNat d e f s2
  if sw then (y0, y1, y2, x0, x1, x2) else (x0, x1, x2, y0, y1, y2)

private def s3Rank (x y z : Nat) : Nat :=
  let c01 := decide (x < y); let c02 := decide (x < z); let c12 := decide (y < z)
  if c01 && c12 then 0 else if c02 && !c12 then 1 else if !c01 && c02 then 2
  else if c01 && !c02 then 3 else if !c02 && c12 then 4 else 5

private def pair10Rank (a b : Nat) : Nat :=
  match a with
  | 1 => b - 2
  | 2 => 4 + (b - 3)
  | 3 => 7 + (b - 4)
  | _ => 9

def inv10Fun (p0 p1 p2 p3 p4 p5 : Nat) : Nat :=
  let sw := decide (p0 != 0 && p1 != 0 && p2 != 0)
  let (x0, x1, x2, y0, y1, y2) := if sw then (p3, p4, p5, p0, p1, p2) else (p0, p1, p2, p3, p4, p5)
  let s1 := s3Rank x0 x1 x2
  let s2 := s3Rank y0 y1 y2
  let (u, v) := if x0 == 0 then (x1, x2) else if x1 == 0 then (x0, x2) else (x0, x1)
  let a := if u < v then u else v
  let b := if u < v then v else u
  let idx := pair10Rank a b
  ((idx * 2 + (if sw then 1 else 0)) * 6 + s1) * 6 + s2

private lemma raw10_check_bool :
    (List.range 10).all (fun i =>
      [false, true].all (fun sw =>
        (List.range 6).all (fun s1 =>
          (List.range 6).all (fun s2 =>
            let t := raw10Nat i sw s1 s2
            tup6InjBool t &&
            (inv10Fun t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val ==
             ((i * 2 + (if sw then 1 else 0)) * 6 + s1) * 6 + s2))))) = true := by decide

private lemma perm3Tup_eq_nat (a b c : Fin 6) (s : Fin 6) : perm3Tup a b c s = perm3TupNat a b c s.val := by
  rcases s with ⟨sv, hsv⟩; interval_cases sv <;> rfl

lemma raw10_spec (p : Fin 10 × Bool × Fin 6 × Fin 6) :
    tup6InjBool (raw10 p) = true ∧
    inv10Fun (raw10 p).1.val (raw10 p).2.1.val (raw10 p).2.2.1.val
             (raw10 p).2.2.2.1.val (raw10 p).2.2.2.2.1.val (raw10 p).2.2.2.2.2.val =
    ((p.1.val * 2 + (if p.2.1 then 1 else 0)) * 6 + p.2.2.1.val) * 6 + p.2.2.2.val := by
  rcases p with ⟨i, sw, s1, s2⟩
  have hraw : raw10 (i, sw, s1, s2) = raw10Nat i.val sw s1.val s2.val := by
    unfold raw10 raw10Nat splits10
    simp only [perm3Tup_eq_nat]
  rw [hraw]
  have h1 := forall_lt_of_range_all raw10_check_bool i.val i.isLt
  have h2 : (List.range 6).all (fun k1 => (List.range 6).all (fun k2 =>
      let t := raw10Nat i.val sw k1 k2
      tup6InjBool t &&
      (inv10Fun t.1.val t.2.1.val t.2.2.1.val t.2.2.2.1.val t.2.2.2.2.1.val t.2.2.2.2.2.val ==
       ((i.val * 2 + (if sw then 1 else 0)) * 6 + k1) * 6 + k2))) = true := by
    cases sw <;> simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    · exact h1.1
    · exact h1.2
  have h3 := forall_lt_of_range_all (forall_lt_of_range_all h2 s1.val s1.isLt) s2.val s2.isLt
  rw [Bool.and_eq_true] at h3
  exact ⟨h3.1, beq_iff_eq.mp h3.2⟩

noncomputable def mkPerm10 (p : Fin 10 × Bool × Fin 6 × Fin 6) : Equiv.Perm (Fin 6) :=
  Equiv.ofBijective (tup6ToFun (raw10 p)) (bij_of_tup6InjBool (raw10_spec p).1)

private lemma card_perm6_t0 : Fintype.card (Equiv.Perm (Fin 6)) = 720 := by
  simp [Fintype.card_perm, Nat.factorial]

lemma mkPerm10_bij : Function.Bijective mkPerm10 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q hpq => ?_, by simp [card_perm6_t0]⟩
  rcases p with ⟨pi, psw, ps1, ps2⟩; rcases q with ⟨qi, qsw, qs1, qs2⟩
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 6) => inv10Fun (σ 0).val (σ 1).val (σ 2).val (σ 3).val (σ 4).val (σ 5).val) hpq
  change inv10Fun (raw10 (pi, psw, ps1, ps2)).1.val (raw10 (pi, psw, ps1, ps2)).2.1.val (raw10 (pi, psw, ps1, ps2)).2.2.1.val
                  (raw10 (pi, psw, ps1, ps2)).2.2.2.1.val (raw10 (pi, psw, ps1, ps2)).2.2.2.2.1.val (raw10 (pi, psw, ps1, ps2)).2.2.2.2.2.val =
         inv10Fun (raw10 (qi, qsw, qs1, qs2)).1.val (raw10 (qi, qsw, qs1, qs2)).2.1.val (raw10 (qi, qsw, qs1, qs2)).2.2.1.val
                  (raw10 (qi, qsw, qs1, qs2)).2.2.2.1.val (raw10 (qi, qsw, qs1, qs2)).2.2.2.2.1.val (raw10 (qi, qsw, qs1, qs2)).2.2.2.2.2.val at h1
  rw [(raw10_spec (pi, psw, ps1, ps2)).2, (raw10_spec (qi, qsw, qs1, qs2)).2] at h1
  change ((pi.val * 2 + (if psw then 1 else 0)) * 6 + ps1.val) * 6 + ps2.val =
         ((qi.val * 2 + (if qsw then 1 else 0)) * 6 + qs1.val) * 6 + qs2.val at h1
  cases psw <;> cases qsw <;> simp only [↓reduceIte, Bool.false_eq_true] at h1
  all_goals first | omega | (
    have hpi : pi = qi := Fin.ext (by omega)
    have hps1 : ps1 = qs1 := Fin.ext (by omega)
    have hps2 : ps2 = qs2 := Fin.ext (by omega)
    subst hpi; subst hps1; subst hps2; rfl)

end LeanCH.FlagSOS

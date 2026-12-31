module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.calculus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.poly_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_hom
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing

public section

open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR

/-- Pushing `Polynomial.C` through the position sum of the string relation. -/
theorem map_sum_string_C {I B : Type*} [Ring B]
    (C : List (ℕ ×ₗ I) → B) (w : List (ℕ ×ₗ I)) :
    Polynomial.C (∑ r : Fin w.length,
      if (ofLex (w.get r)).1 = 0 then 0 else C (w.set r (lower (w.get r)))) =
    ∑ r : Fin w.length,
      if (ofLex (w.get r)).1 = 0 then (0 : Polynomial B) else
        Polynomial.C (C (w.set r (lower (w.get r)))) := by
  rw [map_sum (Polynomial.C : B →+* Polynomial B)]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hp : (ofLex (w.get r)).1 = 0
  · have hp2 : (ofLex w[r.val]).1 = 0 := by simpa [List.get_eq_getElem] using hp
    simp [hp2]
  · have hp2 : ¬ (ofLex w[r.val]).1 = 0 := by simpa [List.get_eq_getElem] using hp
    simp [hp2]

/-- Pushing `Polynomial.C` through the two-letter pattern match of the string relation. -/
theorem map_match_C_pair {I B : Type*} [Ring B] {g : I → I → B}
    (L : List (ℕ ×ₗ I)) :
    Polynomial.C (match L with
      | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
          then g (ofLex x).2 (ofLex y).2 else 0
      | _ => 0) =
    match L with
      | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
          then Polynomial.C (g (ofLex x).2 (ofLex y).2) else 0
      | _ => 0 := by
  cases L with
  | nil => simp
  | cons x L1 =>
    cases L1 with
    | nil => simp
    | cons y L2 =>
      cases L2 with
      | nil =>
        by_cases hp : (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
        · simp [hp]
        · simp [hp]
      | cons z L3 => simp

/-- Mapping all coefficients of a `WordRelations` datum through `Polynomial.C`. -/
theorem wordRelations_map_C {I B : Type*} [Fintype I] [LinearOrder I] [Ring B]
    [Algebra ℂ B] {one : I} {deg : I → ℕ} {g D : I → I → B}
    {C : List (ℕ ×ₗ I) → B} (hC : WordRelations one deg g D C) :
    WordRelations one deg (fun a b => Polynomial.C (g a b))
      (fun a b => Polynomial.C (D a b)) (fun L => Polynomial.C (C L)) := by
  classical
  refine
    { deg_one := hC.deg_one
      central := ?_
      central_g := ?_
      central_D := ?_
      parity_D := ?_
      symm_D := ?_
      dual := ?_
      symm := ?_
      even := ?_
      string := ?_
      dilaton := ?_
      trr := ?_ }
  · intro w b
    exact C_central (C w) (hC.central w) b
  · intro a c b
    exact C_central (g a c) (hC.central_g a c) b
  · intro a c b
    exact C_central (D a c) (hC.central_D a c) b
  · intro a c hne
    exact hC.parity_D a c (fun h0 => hne (by rw [h0, Polynomial.C_0]))
  · intro a c
    rw [hC.symm_D a c]
    by_cases h : Odd (deg a) ∧ Odd (deg c)
    · simp only [h, if_true]
      exact map_zsmul (Polynomial.C : B →+* Polynomial B) (-1) (D c a)
    · simp only [h, if_false]
      simp
  · intro a b
    calc (∑ c : I, Polynomial.C (g b c) * Polynomial.C (D a c))
        = ∑ c : I, Polynomial.C (g b c * D a c) := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Polynomial.C_mul]
      _ = Polynomial.C (∑ c : I, g b c * D a c) := by
            rw [← map_sum (Polynomial.C : B →+* Polynomial B)]
      _ = Polynomial.C (if a = b then 1 else 0) := by rw [hC.dual a b]
      _ = (if a = b then (1 : Polynomial B) else 0) := by
            by_cases h : a = b <;> simp [h]
  · intro l₁ x y l₂
    rw [hC.symm l₁ x y l₂]
    by_cases h : Odd (letterDeg deg x) ∧ Odd (letterDeg deg y)
    · simp only [h, if_true]
      exact map_zsmul (Polynomial.C : B →+* Polynomial B) (-1)
        (C (l₁ ++ y :: x :: l₂))
    · simp only [h, if_false]
      simp
  · intro w hw
    rw [hC.even w hw, Polynomial.C_0]
  · intro w
    calc Polynomial.C (C (toLex (0, one) :: w))
        = Polynomial.C (-(∑ r : Fin w.length,
              if (ofLex (w.get r)).1 = 0 then 0
              else C (w.set r (lower (w.get r)))) +
            (match w with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
                  then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0)) :=
            congrArg Polynomial.C (hC.string w)
      _ = -(Polynomial.C (∑ r : Fin w.length,
              if (ofLex (w.get r)).1 = 0 then 0
              else C (w.set r (lower (w.get r))))) +
            Polynomial.C (match w with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
                  then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0) :=
            (map_add (Polynomial.C : B →+* Polynomial B) _ _).trans
              (congrArg (fun z => z + Polynomial.C (match w with
                | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
                    then g (ofLex x).2 (ofLex y).2 else 0
                | _ => 0)) (map_neg (Polynomial.C : B →+* Polynomial B) _))
      _ = -(∑ r : Fin w.length,
              if (ofLex (w.get r)).1 = 0 then (0 : Polynomial B)
              else Polynomial.C (C (w.set r (lower (w.get r))))) +
            (match w with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
                  then Polynomial.C (g (ofLex x).2 (ofLex y).2) else 0
              | _ => 0) :=
            (congrArg (fun z => -z + Polynomial.C (match w with
              | [x, y] => if (ofLex x).1 = 0 ∧ (ofLex y).1 = 0
                  then g (ofLex x).2 (ofLex y).2 else 0
              | _ => 0)) (map_sum_string_C C w)).trans
              (congrArg (fun z => -(∑ r : Fin w.length,
                if (ofLex (w.get r)).1 = 0 then (0 : Polynomial B)
                else Polynomial.C (C (w.set r (lower (w.get r))))) + z)
                (map_match_C_pair (g := g) w))
  · intro w
    rw [hC.dilaton w]
    exact map_zsmul (Polynomial.C : B →+* Polynomial B) (2 - (w.length : ℤ)) (C w)
  · intro m w k a x y
    calc Polynomial.C (C (List.ofFn w ++ [toLex (k + 1, a), x, y]))
        = Polynomial.C
            (-∑ S : Finset (Fin m),
              ((-1 : ℤ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
                  oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
                  oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) •
                ∑ e, ∑ f, C (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
                    [toLex (k, a), toLex (0, e)]) * D f e *
                  C (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++
                    [toLex (0, f), x, y])) := by
            rw [hC.trr w k a x y]
      _ = -∑ S : Finset (Fin m),
            ((-1 : ℤ) ^ (inversionCount (letterDeg deg ∘ w) S Sᶜ +
                oddCount (fun i => letterDeg deg (w (S.orderEmbOfFin rfl i))) *
                oddCount (fun i => letterDeg deg (w (Sᶜ.orderEmbOfFin rfl i))))) •
              ∑ e, ∑ f,
                Polynomial.C (C (List.ofFn (fun i => w (S.orderEmbOfFin rfl i)) ++
                    [toLex (k, a), toLex (0, e)])) *
                  Polynomial.C (D f e) *
                  Polynomial.C (C (List.ofFn (fun i => w (Sᶜ.orderEmbOfFin rfl i)) ++
                    [toLex (0, f), x, y])) := by
            rw [map_neg, map_sum (Polynomial.C : B →+* Polynomial B)]
            congr 1
            refine Finset.sum_congr rfl fun S _ => ?_
            rw [map_zsmul, map_sum (Polynomial.C : B →+* Polynomial B)]
            congr 1
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [map_sum (Polynomial.C : B →+* Polynomial B)]
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [map_mul, map_mul]

/-- Moving a polynomial `C a + X * C b` across `X ^ k * C p`. -/
theorem C_add_X_mul_mul_X_pow_C {R : Type*} [Ring R] (a b p : R) (k : ℕ) :
    (Polynomial.C a + Polynomial.X * Polynomial.C b) *
        (Polynomial.X ^ k * Polynomial.C p)
      = Polynomial.X ^ k * Polynomial.C (a * p) +
        Polynomial.X ^ (k + 1) * Polynomial.C (b * p) := by
  have hCX : ∀ c : R, Polynomial.C c * Polynomial.X ^ k =
      Polynomial.X ^ k * Polynomial.C c := fun c =>
    ((Polynomial.commute_X (Polynomial.C c)).symm.pow_right k).eq
  calc
    (Polynomial.C a + Polynomial.X * Polynomial.C b) *
        (Polynomial.X ^ k * Polynomial.C p)
      = Polynomial.C a * (Polynomial.X ^ k * Polynomial.C p) +
          (Polynomial.X * Polynomial.C b) * (Polynomial.X ^ k * Polynomial.C p) := by
          rw [add_mul]
    _ = (Polynomial.C a * Polynomial.X ^ k) * Polynomial.C p +
          Polynomial.X * (Polynomial.C b * (Polynomial.X ^ k * Polynomial.C p)) := by
          rw [← mul_assoc (Polynomial.C a) (Polynomial.X ^ k) (Polynomial.C p),
            mul_assoc Polynomial.X (Polynomial.C b) (Polynomial.X ^ k * Polynomial.C p)]
    _ = (Polynomial.X ^ k * Polynomial.C a) * Polynomial.C p +
          Polynomial.X * ((Polynomial.C b * Polynomial.X ^ k) * Polynomial.C p) := by
          rw [hCX a, ← mul_assoc (Polynomial.C b) (Polynomial.X ^ k) (Polynomial.C p)]
    _ = Polynomial.X ^ k * (Polynomial.C a * Polynomial.C p) +
          Polynomial.X * (Polynomial.X ^ k * (Polynomial.C b * Polynomial.C p)) := by
          rw [hCX b, ← mul_assoc (Polynomial.X ^ k) (Polynomial.C a) (Polynomial.C p),
            ← mul_assoc (Polynomial.X ^ k) (Polynomial.C b) (Polynomial.C p)]
    _ = Polynomial.X ^ k * Polynomial.C (a * p) +
          Polynomial.X ^ (k + 1) * Polynomial.C (b * p) := by
          simp_rw [← Polynomial.C_mul]
          rw [← mul_assoc Polynomial.X (Polynomial.X ^ k) (Polynomial.C (b * p)),
            ← pow_succ']

/-- Expansion of a product of factors `C (t x) + X * C (w x)` over all Boolean choices. -/
theorem prod_tX_eq_sum {I B : Type*} [Ring B] [Algebra ℂ B]
    (t w : ℕ ×ₗ I → B) {m : ℕ} (L : Fin m → ℕ ×ₗ I) :
    (List.ofFn (fun i => Polynomial.C (t (L i)) + Polynomial.X * Polynomial.C (w (L i)))).prod
      = ∑ c : Fin m → Bool,
          Polynomial.X ^ (∑ i : Fin m, if c i then 1 else 0) *
            Polynomial.C
              ((List.ofFn (fun i => if c i then w (L i) else t (L i))).prod) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    let a : ℕ ×ₗ I := L 0
    let L' : Fin m → ℕ ×ₗ I := fun i => L i.succ
    have hsplit : List.ofFn (fun i : Fin (m + 1) =>
        Polynomial.C (t (L i)) + Polynomial.X * Polynomial.C (w (L i)))
        = (Polynomial.C (t a) + Polynomial.X * Polynomial.C (w a)) ::
          List.ofFn (fun i : Fin m =>
            Polynomial.C (t (L' i)) + Polynomial.X * Polynomial.C (w (L' i))) := by
      rw [List.ofFn_succ]
    let F : (Fin (m + 1) → Bool) → Polynomial B := fun d =>
      Polynomial.X ^ (∑ i : Fin (m + 1), if d i then 1 else 0) *
        Polynomial.C ((List.ofFn (fun i => if d i then w (L i) else t (L i))).prod)
    let k : (Fin m → Bool) → ℕ := fun c =>
      ∑ i : Fin m, if c i then 1 else 0
    let p : (Fin m → Bool) → B := fun c =>
      (List.ofFn (fun i : Fin m => if c i then w (L' i) else t (L' i))).prod
    have hR : (∑ d : Fin (m + 1) → Bool, F d)
        = ∑ b : Bool, ∑ c : Fin m → Bool, F (Fin.cons b c) := by
      rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
      rw [Fintype.sum_prod_type]
      rfl
    have hfalse : ∀ c : Fin m → Bool,
        F (Fin.cons false c)
          = Polynomial.X ^ (k c) * Polynomial.C (t a * p c) := by
      intro c
      let d : Fin (m + 1) → Bool := Fin.cons false c
      have hlist : List.ofFn (fun i : Fin (m + 1) =>
          if d i then w (L i) else t (L i))
          = t a :: List.ofFn (fun i : Fin m =>
            if c i then w (L' i) else t (L' i)) := by
        rw [List.ofFn_succ]
        simp [a, L', d]
      have hexp : (∑ i : Fin (m + 1), if d i then 1 else 0) = k c := by
        rw [Fin.sum_univ_succ]
        simp [k, d]
      change Polynomial.X ^ (∑ i : Fin (m + 1), if d i then 1 else 0) *
          Polynomial.C ((List.ofFn (fun i => if d i then w (L i) else t (L i))).prod)
          = Polynomial.X ^ (k c) * Polynomial.C (t a * p c)
      rw [hexp, hlist, List.prod_cons]
    have htrue : ∀ c : Fin m → Bool,
        F (Fin.cons true c)
          = Polynomial.X ^ (k c + 1) * Polynomial.C (w a * p c) := by
      intro c
      let d : Fin (m + 1) → Bool := Fin.cons true c
      have hlist : List.ofFn (fun i : Fin (m + 1) =>
          if d i then w (L i) else t (L i))
          = w a :: List.ofFn (fun i : Fin m =>
            if c i then w (L' i) else t (L' i)) := by
        rw [List.ofFn_succ]
        simp [a, L', d]
      have hexp : (∑ i : Fin (m + 1), if d i then 1 else 0) = k c + 1 := by
        rw [Fin.sum_univ_succ]
        simp [k, d]
        omega
      change Polynomial.X ^ (∑ i : Fin (m + 1), if d i then 1 else 0) *
          Polynomial.C ((List.ofFn (fun i => if d i then w (L i) else t (L i))).prod)
          = Polynomial.X ^ (k c + 1) * Polynomial.C (w a * p c)
      rw [hexp, hlist, List.prod_cons]
    rw [hsplit, List.prod_cons, ih L', Finset.mul_sum]
    change (∑ c : Fin m → Bool,
        (Polynomial.C (t a) + Polynomial.X * Polynomial.C (w a)) *
          (Polynomial.X ^ (k c) * Polynomial.C (p c))) = ∑ d, F d
    rw [hR, Fintype.sum_bool]
    simp_rw [htrue, hfalse]
    calc (∑ c : Fin m → Bool,
        (Polynomial.C (t a) + Polynomial.X * Polynomial.C (w a)) *
          (Polynomial.X ^ (k c) * Polynomial.C (p c)))
        = ∑ c : Fin m → Bool,
            (Polynomial.X ^ (k c) * Polynomial.C (t a * p c) +
              Polynomial.X ^ (k c + 1) * Polynomial.C (w a * p c)) := by
          refine Finset.sum_congr rfl fun c _ => ?_
          exact C_add_X_mul_mul_X_pow_C (t a) (w a) (p c) (k c)
      _ = (∑ c : Fin m → Bool, Polynomial.X ^ (k c) * Polynomial.C (t a * p c)) +
            ∑ c : Fin m → Bool,
              Polynomial.X ^ (k c + 1) * Polynomial.C (w a * p c) :=
          Finset.sum_add_distrib
      _ = (∑ c : Fin m → Bool, Polynomial.X ^ (k c + 1) * Polynomial.C (w a * p c)) +
            ∑ c : Fin m → Bool, Polynomial.X ^ (k c) * Polynomial.C (t a * p c) := by
          exact add_comm _ _

/-- If mixed products of `t` and `w` of length at least `K` vanish then `C t + X C w` is a
`FinitePoint` of length `K` in the polynomial parity structure over `P`. -/
theorem finitePoint_tX {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
    {P : ZMod 2 → AddSubgroup B}
    {P' : ZMod 2 → AddSubgroup (Polynomial B)}
    (hP' : ∀ a (f : Polynomial B), f ∈ P' a ↔ ∀ n, f.coeff n ∈ P a)
    {deg : I → ℕ} {s : Finset (ℕ ×ₗ I)} {K : ℕ} {t w : ℕ ×ₗ I → B}
    (ht : FinitePoint P deg s K t) (hw : ∀ x, w x ∈ P (letterDeg deg x))
    (hws : ∀ x, x ∉ s → w x = 0)
    (hnil : ∀ l : List ((ℕ ×ₗ I) ⊕ (ℕ ×ₗ I)), K ≤ l.length →
      (l.map (Sum.elim t w)).prod = 0) :
    FinitePoint P' deg s K
      (fun x => Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)) := by
  classical
  refine { supp := ?_, mem := ?_, nil := ?_ }
  · intro x hx
    rw [ht.supp x hx, hws x hx]
    simp
  · intro x
    rw [hP']
    intro n
    rw [Polynomial.coeff_add, Polynomial.X_mul_C, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    by_cases h0 : n = 0
    · subst n
      simp [ht.mem x]
    · by_cases h1 : n = 1
      · subst n
        simp [hw x]
      · simp [h0, h1, (P (letterDeg deg x)).zero_mem]
  · intro l hl
    let L : Fin l.length → ℕ ×ₗ I := fun i => l.get i
    have hlist : l = List.ofFn L := (List.ofFn_get l).symm
    rw [hlist]
    have hmap : List.map (fun x => Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x))
        (List.ofFn L) = List.ofFn (fun i => Polynomial.C (t (L i)) +
          Polynomial.X * Polynomial.C (w (L i))) := by
      rw [List.map_ofFn]
      rfl
    rw [hmap, prod_tX_eq_sum t w L]
    have hchoice : ∀ c : Fin l.length → Bool,
        (List.ofFn (fun i => if c i then w (L i) else t (L i))).prod = 0 := by
      intro c
      let mixed : List ((ℕ ×ₗ I) ⊕ (ℕ ×ₗ I)) :=
        List.ofFn (fun i : Fin l.length => if c i then Sum.inr (L i) else Sum.inl (L i))
      have hmixed : K ≤ mixed.length := by
        simp only [mixed, List.length_ofFn]
        simpa using hl
      have hzero := hnil mixed hmixed
      have hmixed_map : mixed.map (Sum.elim t w) =
          List.ofFn (fun i => if c i then w (L i) else t (L i)) := by
        change (List.ofFn (fun i : Fin l.length =>
          if c i then Sum.inr (L i) else Sum.inl (L i))).map (Sum.elim t w) = _
        rw [List.map_ofFn]
        congr 1
        funext i
        by_cases hc : c i <;> simp [hc]
      rwa [hmixed_map] at hzero
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hchoice c, Polynomial.C_0, mul_zero]

/-- Evaluation of an ordinary word series over polynomials through a `ℂ`-algebra homomorphism
that sends `C a` to `a`. -/
theorem wordEval_map_evalNat {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (f : Polynomial B →ₐ[ℂ] B) (tP : ℕ ×ₗ I → Polynomial B) (u : List (ℕ ×ₗ I))
    (hC : ∀ L, f (Polynomial.C (C L)) = C L) :
    f (wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K tP u)
      = wordEval deg C s K (fun x => f (tP x)) u := by
  classical
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let F : ∀ m, (Fin m → ↥s) → Polynomial B :=
    fun _ w => Polynomial.C (C (List.ofFn (fun i => (w i).1) ++ u))
  let tS : ↥s → Polynomial B := fun l => tP l.1
  have hword : wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K tP u
      = wordSeries (Λ := ↥s) dg K F tS := by
    simp [wordEval_def, dg, F, tS]
  rw [hword, QRR.map_wordSeries (S := Polynomial B) (Λ := ↥s) (dg := dg) (f := f) K F tS]
  rw [wordEval_def]
  refine QRR.wordSeries_congr (dg := dg) K
    (fun m w => f (F m w))
    (fun m w => C (List.ofFn (fun i => (w i).1) ++ u))
    (fun l => f (tS l))
    (fun l => f (tP l.1)) ?_ ?_
  · intro m _ w
    exact hC (List.ofFn (fun i => (w i).1) ++ u)
  · intro l
    rfl

/-- Evaluating the polynomial word series for `C t + X C w` at `X = 0`. -/
theorem evalNat_zero_wordEval {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t w : ℕ ×ₗ I → B) (u : List (ℕ ×ₗ I)) :
    QRR.evalNat 0
        (wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K
          (fun x => Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)) u)
      = wordEval deg C s K t u := by
  rw [wordEval_map_evalNat (f := QRR.evalNat 0) (tP := fun x =>
      Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)) (u := u)
      (hC := fun L => QRR.evalNat_C 0 (C L))]
  have hfun : (fun x => QRR.evalNat 0
      (Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x))) = t := by
    funext x
    simp [QRR.evalNat_C, QRR.evalNat_X]
  rw [hfun]

/-- Evaluating the polynomial word series for `C t + X C w` at `X = 1`. -/
theorem evalNat_one_wordEval {I B : Type*} [LinearOrder I] [Ring B] [Algebra ℂ B]
    (deg : I → ℕ) (C : List (ℕ ×ₗ I) → B) (s : Finset (ℕ ×ₗ I)) (K : ℕ)
    (t w : ℕ ×ₗ I → B) (u : List (ℕ ×ₗ I)) :
    QRR.evalNat 1
        (wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K
          (fun x => Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)) u)
      = wordEval deg C s K (t + w) u := by
  rw [wordEval_map_evalNat (f := QRR.evalNat 1) (tP := fun x =>
      Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)) (u := u)
      (hC := fun L => QRR.evalNat_C 1 (C L))]
  have hfun : (fun x => QRR.evalNat 1
      (Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x))) = t + w := by
    funext x
    simp [QRR.evalNat_C, QRR.evalNat_X]
  rw [hfun]

/-- Derivative of a word evaluation over a polynomial ring, assuming the derivative of the
letter vector is known. -/
theorem derivative_wordEval_poly {I B : Type*} [Fintype I] [LinearOrder I] [Ring B]
    [Algebra ℂ B] {one : I} {deg : I → ℕ} {gp Dp : I → I → Polynomial B}
    {C : List (ℕ ×ₗ I) → B} {Pp : ZMod 2 → AddSubgroup (Polynomial B)}
    (hPp : IsSuperParity Pp)
    (hCp : WordRelations one deg gp Dp (fun L => Polynomial.C (C L)))
    {s : Finset (ℕ ×ₗ I)} {K : ℕ} {tP dt : ℕ ×ₗ I → Polynomial B}
    (ht : FinitePoint Pp deg s K tP)
    (hdt_mem : ∀ x, dt x ∈ Pp (letterDeg deg x))
    (hdt_eq : ∀ x, Polynomial.derivative (tP x) = dt x)
    (u : List (ℕ ×ₗ I)) :
    Polynomial.derivative
        (wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K tP u)
      = ∑ x ∈ s, dt x *
          wordEval (B := Polynomial B) deg (fun L => Polynomial.C (C L)) s K tP (x :: u) := by
  classical
  let Cp : List (ℕ ×ₗ I) → Polynomial B := fun L => Polynomial.C (C L)
  let dg : ↥s → ℤ := fun l => letterDeg deg l.1
  let tS : ↥s → Polynomial B := fun l => tP l.1
  let dtS : ↥s → Polynomial B := fun l => dt l.1
  let F : ∀ m, (Fin m → ↥s) → Polynomial B :=
    fun _ w => Cp (List.ofFn (fun i => (w i).1) ++ u)
  have hword : wordEval (B := Polynomial B) deg Cp s K tP u
      = wordSeries (Λ := ↥s) dg K F tS := by
    simp [wordEval_def, Cp, dg, tS, F]
  have hsym : ∀ m, IsSuperSymmetric dg (F m) := by
    intro m
    simpa [dg, F, Cp] using isSuperSymmetric_ofFn (d := letterDeg deg) (C := Cp)
      hCp.symm (val := fun l : ↥s => l.1) (u := u) (m := m)
  let D : Polynomial B →+ Polynomial B :=
    (Polynomial.derivative : Polynomial B →ₗ[B] Polynomial B).toAddMonoidHom
  have hD : ∀ x y : Polynomial B, D (x * y) = D x * y + x * D y := by
    intro x y
    simpa [D] using (Polynomial.derivative_mul (R := B) (f := x) (g := y))
  have hD_smul : ∀ (c : ℂ) (q : Polynomial B), D (c • q) = c • D q := by
    intro c q
    change Polynomial.derivative (c • q) = c • Polynomial.derivative q
    rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_apply,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
  have hFderiv : ∀ (m : ℕ) (w : Fin m → ↥s), D (F m w) = 0 := by
    intro m w
    simp [D, F, Cp]
  have htS_mem : ∀ l : ↥s, tS l ∈ Pp (dg l) := by
    intro l
    simpa [tS, dg] using ht.mem l.1
  have hdtS_mem : ∀ l : ↥s, dtS l ∈ Pp (dg l) := by
    intro l
    simpa [dtS, dg] using hdt_mem l.1
  have hfun : (fun l : ↥s => D (tS l)) = dtS := by
    funext l
    change Polynomial.derivative (tP l.1) = dt l.1
    exact hdt_eq l.1
  have hDtS_mem : ∀ l : ↥s, D (tS l) ∈ Pp (dg l) := by
    intro l
    rw [show D (tS l) = dtS l from congrFun hfun l]
    exact hdtS_mem l
  have hsucc : ∀ n : ℕ, D (wordSum (Λ := ↥s) dg (n + 1) (F (n + 1)) tS)
      = (n + 1) • wordSumInsert dg n (F (n + 1)) tS dtS := by
    intro n
    have h := derivation_wordSum_succ (P := Pp) (dg := dg) hPp D hD
      (F (n + 1)) (hsym (n + 1)) tS htS_mem hDtS_mem
    have hZeroFun : (fun w : Fin (n + 1) → ↥s => D (F (n + 1) w)) = fun _ => 0 := by
      funext w
      exact hFderiv (n + 1) w
    have hzeroSum : wordSum dg (n + 1)
        (fun _ : Fin (n + 1) → ↥s => (0 : Polynomial B)) tS = 0 := by
      simp [wordSum_def]
    rw [h, hZeroFun, hzeroSum, zero_add, hfun]
  have hzero0 : D (wordSum (Λ := ↥s) dg 0 (F 0) tS) = 0 := by
    rw [derivation_wordSum_zero (dg := dg) D (F 0) tS]
    have hZeroFun : (fun w : Fin 0 → ↥s => D (F 0 w)) = fun _ => 0 := by
      funext w
      exact hFderiv 0 w
    rw [hZeroFun]
    simp [wordSum_def]
  have hsum : D (wordSeries (Λ := ↥s) dg K F tS)
      = ∑ m ∈ Finset.range (K + 1),
          ((m.factorial : ℂ)⁻¹) • D (wordSum dg m (F m) tS) := by
    rw [wordSeries_def]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hD_smul]
  have hfac : ∀ n : ℕ,
      (((n + 1).factorial : ℂ)⁻¹) * ((n + 1 : ℕ) : ℂ) = ((n.factorial : ℂ)⁻¹) := by
    intro n
    rw [Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
  have hterm : ∀ n : ℕ,
      (((n + 1).factorial : ℂ)⁻¹) •
          D (wordSum dg (n + 1) (F (n + 1)) tS)
        = ((n.factorial : ℂ)⁻¹) •
            wordSumInsert dg n (F (n + 1)) tS dtS := by
    intro n
    rw [hsucc n, ← Nat.cast_smul_eq_nsmul ℂ (n + 1)
      (wordSumInsert dg n (F (n + 1)) tS dtS), smul_smul, hfac n]
  have hsum' : D (wordEval (B := Polynomial B) deg Cp s K tP u)
      = ∑ n ∈ Finset.range K,
          ((n.factorial : ℂ)⁻¹) • wordSumInsert dg n (F (n + 1)) tS dtS := by
    rw [hword, hsum, Finset.sum_range_succ']
    rw [hzero0]
    simp only [smul_zero, add_zero]
    refine Finset.sum_congr rfl fun n _ => ?_
    exact hterm n
  have hnilS : ∀ l : List ↥s, K ≤ l.length → (l.map tS).prod = 0 := by
    intro l hl
    have h := ht.nil (l.map (fun x : ↥s => x.1)) (by simpa using hl)
    simpa [tS, List.map_map, Function.comp_def] using h
  have hInsert : wordSeriesInsert (Λ := ↥s) dg K F tS dtS
      = ∑ n ∈ Finset.range K,
          ((n.factorial : ℂ)⁻¹) • wordSumInsert dg n (F (n + 1)) tS dtS := by
    rw [wordSeriesInsert_def, Finset.sum_range_succ]
    have hlast : wordSumInsert dg K (F (K + 1)) tS dtS = 0 :=
      wordSumInsert_eq_zero (dg := dg) K tS hnilS K le_rfl (F (K + 1)) dtS
    rw [hlast, smul_zero, add_zero]
  have hInsertEq : wordSeriesInsert (Λ := ↥s) dg K F tS dtS
      = ∑ x ∈ s, dt x *
          wordEval (B := Polynomial B) deg Cp s K tP (x :: u) := by
    have h := wordSeriesInsert_eq_wordEval (deg := deg) (C := Cp)
      hCp.symm s K tP dt u
    simpa [dg, F, tS, dtS, Cp] using h
  change D (wordEval (B := Polynomial B) deg Cp s K tP u) = _
  rw [hsum', ← hInsert, hInsertEq]

section CalculusPath

variable {I B : Type*} [Fintype I] [LinearOrder I] [Ring B] [Algebra ℂ B]
  {P : ZMod 2 → AddSubgroup B} (hP : IsSuperParity P)
  {one : I} {deg : I → ℕ} {g D : I → I → B} {C : List (ℕ ×ₗ I) → B}
  (hC : WordRelations one deg g D C) {s : Finset (ℕ ×ₗ I)} {K : ℕ} {t : ℕ ×ₗ I → B}
  (ht : FinitePoint P deg s K t)
include hP hC ht

/-- The path independence of the two-letter coefficients under replacing `t` by `t + w`
when `w` solves the linearized string equation at `t`. -/
theorem wordEval_path {w : ℕ ×ₗ I → B} (hw : ∀ x, w x ∈ P (letterDeg deg x))
    (hws : ∀ x, x ∉ s → w x = 0)
    (hnil : ∀ l : List ((ℕ ×ₗ I) ⊕ (ℕ ×ₗ I)), K ≤ l.length →
      (l.map (Sum.elim t w)).prod = 0)
    (h0 : ∀ f, w (toLex (0, f)) =
      ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
        w x * lead deg D C s K t (lower x) f)
    (j l : ℕ ×ₗ I) :
    wordEval deg C s K (t + w) [j, l] = wordEval deg C s K t [j, l] := by
  classical
  let P' : ZMod 2 → AddSubgroup (Polynomial B) := fun a =>
    { carrier := {f : Polynomial B | ∀ n, f.coeff n ∈ P a}
      add_mem' := fun {f g} hf hg n => by
        rw [Polynomial.coeff_add]
        exact (P a).add_mem (hf n) (hg n)
      zero_mem' := fun n => (P a).zero_mem
      neg_mem' := fun {f} hf n => by
        rw [Polynomial.coeff_neg]
        exact (P a).neg_mem (hf n) }
  have hP'iff : ∀ a (f : Polynomial B), f ∈ P' a ↔ ∀ n, f.coeff n ∈ P a :=
    fun a f => Iff.rfl
  have hP' : IsSuperParity P' := hP.polynomial P' hP'iff
  let Cp : List (ℕ ×ₗ I) → Polynomial B := fun L => Polynomial.C (C L)
  let gp : I → I → Polynomial B := fun a b => Polynomial.C (g a b)
  let Dp : I → I → Polynomial B := fun a b => Polynomial.C (D a b)
  let tX : ℕ ×ₗ I → Polynomial B := fun x =>
    Polynomial.C (t x) + Polynomial.X * Polynomial.C (w x)
  have hCp : WordRelations one deg gp Dp Cp := by
    simpa [Cp, gp, Dp] using wordRelations_map_C hC
  have htX : FinitePoint P' deg s K tX :=
    finitePoint_tX hP'iff ht hw hws hnil
  have hdtX_eq : ∀ x : ℕ ×ₗ I, Polynomial.derivative (tX x) = Polynomial.C (w x) := by
    intro x
    simp [tX]
  have hC_mem : ∀ (a : ZMod 2) (b : B), b ∈ P a → Polynomial.C b ∈ P' a := by
    intro a b hb
    rw [hP'iff]
    intro n
    rw [Polynomial.coeff_C]
    by_cases hn : n = 0
    · subst n
      simpa using hb
    · simp [hn, (P a).zero_mem]
  have hderivEval : ∀ u : List (ℕ ×ₗ I),
      Polynomial.derivative (wordEval (B := Polynomial B) deg Cp s K tX u)
        = ∑ x ∈ s, Polynomial.C (w x) *
            wordEval (B := Polynomial B) deg Cp s K tX (x :: u) := by
    intro u
    have h := derivative_wordEval_poly (Pp := P') hP' hCp (C := C) htX
      (dt := fun x => Polynomial.C (w x))
      (fun x => hC_mem (letterDeg deg x) (w x) (hw x)) hdtX_eq u
    simpa [Cp] using h
  let O := (ℕ ×ₗ I) × (ℕ ×ₗ I)
  let E : O → Polynomial B := fun o =>
    wordEval (B := Polynomial B) deg Cp s K tX [o.1, o.2] -
      Polynomial.C (wordEval deg C s K t [o.1, o.2])
  let G : O → Polynomial B := fun o =>
    -∑ f : I, ∑ x ∈ s,
      if (ofLex x).1 = 0 then 0 else
        Polynomial.C (w x) *
          (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
          wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), o.1, o.2]
  have hC0 : ∀ f : I,
      Polynomial.C (w (toLex (0, f))) =
        ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
          Polynomial.C (w x) * Polynomial.C (lead deg D C s K t (lower x) f) := by
    intro f
    rw [h0 f]
    rw [map_sum (Polynomial.C : B →+* Polynomial B)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (ofLex x).1 = 0
    · simp [hx]
    · simp only [hx, if_false, Polynomial.C_mul]
  have hLeadDiff : ∀ (f : I) (y : ℕ ×ₗ I),
      lead deg Dp Cp s K tX y f -
          Polynomial.C (lead deg D C s K t y f)
        = ∑ b : I, Polynomial.C (D f b) *
            (wordEval (B := Polynomial B) deg Cp s K tX [y, toLex (0, b)] -
              Polynomial.C (wordEval deg C s K t [y, toLex (0, b)])) := by
    intro f y
    rw [lead_def, lead_def]
    have hCsum : Polynomial.C
          (∑ b : I, D f b * wordEval deg C s K t [y, toLex (0, b)]) =
        ∑ b : I, Polynomial.C (D f b) *
          Polynomial.C (wordEval deg C s K t [y, toLex (0, b)]) := by
      rw [map_sum (Polynomial.C : B →+* Polynomial B)]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.C_mul]
    rw [hCsum]
    simp only [Dp, Cp]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_sub]
  have hderivE : ∀ o : O, Polynomial.derivative (E o) = G o := by
    intro o
    obtain ⟨j0, l0⟩ := o
    have hSsplit : (∑ x ∈ s, Polynomial.C (w x) *
          wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0])
        = (∑ x ∈ s, if (ofLex x).1 = 0 then
              Polynomial.C (w x) *
                wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] else 0) +
          (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) *
                wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0]) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : (ofLex x).1 = 0 <;> simp [hx]
    have hS0 : (∑ x ∈ s, if (ofLex x).1 = 0 then
          Polynomial.C (w x) *
            wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] else 0)
        = ∑ f : I, Polynomial.C (w (toLex (0, f))) *
            wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0] := by
      let s0 := s.filter (fun x : ℕ ×ₗ I => (ofLex x).1 = 0)
      have h1 : (∑ x ∈ s, if (ofLex x).1 = 0 then
            Polynomial.C (w x) *
              wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] else 0)
          = ∑ x ∈ s0, Polynomial.C (w x) *
              wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] := by
        rw [show s0 = s.filter (fun x : ℕ ×ₗ I => (ofLex x).1 = 0) from rfl]
        exact (Finset.sum_filter (s := s)
          (p := fun x : ℕ ×ₗ I => (ofLex x).1 = 0)
          (f := fun x => Polynomial.C (w x) *
            wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0])).symm
      have h2 : (∑ x ∈ s0, Polynomial.C (w x) *
            wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0])
          = ∑ a ∈ s0.image (fun x => (ofLex x).2),
              Polynomial.C (w (toLex (0, a))) *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, a), j0, l0] := by
        refine Finset.sum_bij (fun x _ => (ofLex x).2) ?_ ?_ ?_ ?_
        · intro x hx
          exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
        · intro x hx y hy hxy
          have hx0 : (ofLex x).1 = 0 := (Finset.mem_filter.mp hx).2
          have hy0 : (ofLex y).1 = 0 := (Finset.mem_filter.mp hy).2
          calc x = toLex (ofLex x) := (toLex_ofLex x).symm
            _ = toLex (0, (ofLex x).2) := by
                  rw [show ofLex x = (0, (ofLex x).2) from Prod.ext hx0 rfl]
            _ = toLex (0, (ofLex y).2) := by rw [hxy]
            _ = toLex (ofLex y) := by
                  rw [show ofLex y = (0, (ofLex y).2) from Prod.ext hy0 rfl]
            _ = y := toLex_ofLex y
        · intro a ha
          obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp ha
          exact ⟨x, hx, hxa⟩
        · intro x hx
          have hx0 : (ofLex x).1 = 0 := (Finset.mem_filter.mp hx).2
          have hxeq : x = toLex (0, (ofLex x).2) := by
            calc x = toLex (ofLex x) := (toLex_ofLex x).symm
              _ = toLex (0, (ofLex x).2) := by
                    rw [show ofLex x = (0, (ofLex x).2) from Prod.ext hx0 rfl]
          rw [hxeq]
          simp
      have h3 : (∑ a ∈ s0.image (fun x => (ofLex x).2),
              Polynomial.C (w (toLex (0, a))) *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, a), j0, l0])
          = ∑ a : I, Polynomial.C (w (toLex (0, a))) *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, a), j0, l0] := by
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro a _ ha
        have hnotin : toLex (0, a) ∉ s := by
          intro hs
          have : toLex (0, a) ∈ s0 :=
            Finset.mem_filter.mpr ⟨hs, by simp⟩
          exact ha (Finset.mem_image.mpr ⟨toLex (0, a), this, by simp⟩)
        have hwa : w (toLex (0, a)) = 0 := hws _ hnotin
        simp [hwa]
      exact h1.trans (h2.trans h3)
    have hSpos : (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
          Polynomial.C (w x) *
            wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0])
        = -∑ f : I, ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0] := by
      have hterm : ∀ x : ℕ ×ₗ I, (ofLex x).1 ≠ 0 →
          wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] =
            -∑ f : I, lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0] := by
        intro x hx
        have hn : (ofLex x).1 - 1 + 1 = (ofLex x).1 :=
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hx)
        have hx' : x = toLex ((ofLex x).1 - 1 + 1, (ofLex x).2) := by
          rw [show ((ofLex x).1 - 1 + 1, (ofLex x).2) = ofLex x from Prod.ext hn rfl,
            toLex_ofLex]
        rw [hx']
        have hlower : lower (toLex ((ofLex x).1 - 1 + 1, (ofLex x).2)) =
            toLex ((ofLex x).1 - 1, (ofLex x).2) := by
          rw [lower_toLex]
          have hnat : (ofLex x).1 - 1 + 1 - 1 = (ofLex x).1 - 1 := by omega
          rw [hnat]
        rw [hlower]
        have htrr := wordEval_trr (P := P') (hP := hP') (one := one) (deg := deg)
          (g := gp) (D := Dp) (C := Cp) (hC := hCp) (s := s) (K := K)
          (t := tX) (ht := htX) ((ofLex x).1 - 1) (ofLex x).2 j0 l0
        exact htrr
      have hsumform : (∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) *
              wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0])
          = ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
              -(∑ f : I, Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0]) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : (ofLex x).1 = 0
        · simp [hx]
        · simp only [hx, if_false]
          rw [hterm x hx, mul_neg, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [mul_assoc]
      rw [hsumform]
      have hterm2 : ∀ x : ℕ ×ₗ I,
          (if (ofLex x).1 = 0 then (0 : Polynomial B) else
              -(∑ f : I, Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0]))
          = -∑ f : I, if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0] := by
        intro x
        by_cases hx : (ofLex x).1 = 0
        · simp [hx]
        · simp only [hx, if_false]
      simp_rw [hterm2]
      rw [Finset.sum_neg_distrib, Finset.sum_comm]
    have hL : Polynomial.derivative (E (j0, l0)) =
        ∑ x ∈ s, Polynomial.C (w x) *
          wordEval (B := Polynomial B) deg Cp s K tX [x, j0, l0] := by
      dsimp only [E]
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, sub_zero]
      exact hderivEval [j0, l0]
    have hfirst : (∑ f : I, Polynomial.C (w (toLex (0, f))) *
          wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
        = ∑ f : I, ∑ x ∈ s,
            (if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) * Polynomial.C (lead deg D C s K t (lower x) f)) *
            wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0] := by
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [hC0 f, Finset.sum_mul]
    have hmain : (∑ f : I, ∑ x ∈ s,
          (if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * Polynomial.C (lead deg D C s K t (lower x) f)) *
          wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
        + (-∑ f : I, ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX
                [toLex (0, f), j0, l0])
        = G (j0, l0) := by
      dsimp only [G]
      have hnegB : (-∑ f : I, ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
          = ∑ f : I, -(∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0]) :=
        (Finset.sum_neg_distrib (s := Finset.univ)
          (f := fun f : I => ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])).symm
      have hnegC : (-∑ f : I, ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) *
              (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
          = ∑ f : I, -(∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) *
              (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0]) :=
        (Finset.sum_neg_distrib (s := Finset.univ)
          (f := fun f : I => ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
            Polynomial.C (w x) *
              (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])).symm
      rw [hnegB, hnegC]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      calc (∑ x ∈ s,
            (if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) *
                Polynomial.C (lead deg D C s K t (lower x) f)) *
            wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
            + (-∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0])
          = (∑ x ∈ s,
              (if (ofLex x).1 = 0 then 0 else
                Polynomial.C (w x) *
                  Polynomial.C (lead deg D C s K t (lower x) f)) *
              wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0])
            - ∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
                Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                  wordEval (B := Polynomial B) deg Cp s K tX
                    [toLex (0, f), j0, l0] := by rw [sub_eq_add_neg]
        _ = ∑ x ∈ s,
              ((if (ofLex x).1 = 0 then 0 else
                  Polynomial.C (w x) *
                    Polynomial.C (lead deg D C s K t (lower x) f)) *
                wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0]
              - (if (ofLex x).1 = 0 then 0 else
                  Polynomial.C (w x) * lead deg Dp Cp s K tX (lower x) f *
                    wordEval (B := Polynomial B) deg Cp s K tX
                      [toLex (0, f), j0, l0])) := by
              rw [Finset.sum_sub_distrib]
        _ = ∑ x ∈ s, -(if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) *
                (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0]) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              by_cases hx : (ofLex x).1 = 0
              · simp [hx]
              · simp only [hx, if_false]
                rw [← hLeadDiff f (lower x)]
                noncomm_ring
        _ = -∑ x ∈ s, if (ofLex x).1 = 0 then 0 else
              Polynomial.C (w x) *
                (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))) *
                wordEval (B := Polynomial B) deg Cp s K tX
                  [toLex (0, f), j0, l0] := by
              rw [Finset.sum_neg_distrib]
    rw [hL, hSsplit, hS0, hSpos, hfirst]
    exact hmain
  have hE0 : ∀ o : O, (E o).coeff 0 = 0 := by
    intro o
    obtain ⟨j0, l0⟩ := o
    rw [← QRR.evalNat_zero (E (j0, l0))]
    dsimp only [E]
    rw [map_sub, QRR.evalNat_C]
    have hz : QRR.evalNat 0
        (wordEval (B := Polynomial B) deg Cp s K tX [j0, l0])
        = wordEval deg C s K t [j0, l0] := by
      have h := evalNat_zero_wordEval (I := I) (B := B) deg C s K t w [j0, l0]
      simpa [Cp, tX] using h
    rw [hz, sub_self]
  have hG : ∀ n : ℕ,
      (∀ o : O, ∀ i ≤ n, (E o).coeff i = 0) →
      ∀ o : O, (G o).coeff n = 0 := by
    intro n hn o
    obtain ⟨j0, l0⟩ := o
    dsimp only [G]
    rw [Polynomial.coeff_neg, neg_eq_zero]
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : (ofLex x).1 = 0
    · simp [hx]
    · rw [if_neg hx]
      have hInner : ∀ i ≤ n,
          (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b))).coeff i = 0 := by
        intro i hi
        rw [Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun b _ => ?_
        exact coeff_mul_eq_zero_of_right (n := n) (Polynomial.C (D f b))
          (q := E (lower x, toLex (0, b)))
          (hn (lower x, toLex (0, b))) i hi
      have hLeft : ∀ i ≤ n,
          (Polynomial.C (w x) *
            (∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b)))).coeff i = 0 :=
        fun i hi => coeff_mul_eq_zero_of_right (n := n) (Polynomial.C (w x))
          (q := ∑ b : I, Polynomial.C (D f b) * E (lower x, toLex (0, b)))
          hInner i hi
      exact coeff_mul_eq_zero_of_left (n := n) hLeft
        (wordEval (B := Polynomial B) deg Cp s K tX [toLex (0, f), j0, l0]) n le_rfl
  have hEzero : ∀ o : O, E o = 0 :=
    QRR.eq_zero_of_derivative_vanishing (S := B) (O := O) E G hE0 hderivE hG
  have hE := hEzero (j, l)
  have heval := congrArg (QRR.evalNat 1) hE
  have heval0 : QRR.evalNat 1 (E (j, l)) = 0 := by simpa using heval
  have hval : QRR.evalNat 1 (E (j, l)) =
      wordEval deg C s K (t + w) [j, l] - wordEval deg C s K t [j, l] := by
    dsimp only [E]
    rw [map_sub, QRR.evalNat_C]
    have h1 : QRR.evalNat 1
        (wordEval (B := Polynomial B) deg Cp s K tX [j, l])
        = wordEval deg C s K (t + w) [j, l] := by
      have h := evalNat_one_wordEval (I := I) (B := B) deg C s K t w [j, l]
      simpa [Cp, tX] using h
    rw [h1]
  rw [hval] at heval0
  exact sub_eq_zero.mp heval0

end CalculusPath

end HodgeAtoms.FormalRuling

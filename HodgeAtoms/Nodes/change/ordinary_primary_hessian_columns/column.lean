module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import Mathlib.Order.Prod.Lex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.arity
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.product_relations
import Mathlib.Algebra.Module.LinearMap.End

public noncomputable section

open AlgebraicGeometry
open scoped Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Evaluate the paired column directly on primary words, keeping the signed
last descendant in the rational word evaluation. -/
theorem ordinaryColumn_eq_signed_bulk
    (Y : SmoothProjectiveComplexVariety) {I : Type} [LinearOrder I]
    (ins : I → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ)
    (odd : I → Bool) (d : effectiveNumericalCurveClasses Y.structureMap)
    (m : I →₀ ℕ) (a b : I) (k : ℕ) :
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let D := effectiveNumericalCurveClasses Y.structureMap
    let change := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
    let J := Fin (k + 1) ×ₗ I
    let primary (i : I) : J := (0, i)
    let power (j : J) := j.1.val
    let C (w : List J) := if d = 0 ∧ w.length < 3 then (0 : ℚ) else
      (-1 : ℚ) ^ (w.map power).sum *
        (descendantCorrelators Y w.length (fun i => power (w.get i))).2 d
          (fun i => ins (w.get i).2)
    ∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor →
      B (genusZeroFundamentalSolution B (fun i => change (ins i)) odd cor
        (change (ins a)) (odd a) d m (k + 1)) (change (ins b)) =
      (-1 : ℂ) ^ k * (((-1 : ℚ) ^ (if odd a then m.toMultiset.toList.countP odd else 0) *
        descendantBulkCoefficient odd m
          (fun w => C (primary a :: (w.map primary ++ [toLex (Fin.last k, b)])))) : ℚ) := by
  intro H D change J primary power C B cor hIn
  let last : J := (Fin.last k, b)
  let eval (w : List I) := C (primary a :: (w.map primary ++ [last]))
  let V (w : List I) := cor d k (change (ins a) :: w.map (fun i => change (ins i)))
  have hword (w : List I) : V w (change (ins b)) = (-1 : ℂ) ^ k * (eval w : ℂ) := by
    let xs := ins a :: w.map ins
    let t := primary a :: w.map primary
    let u := t ++ [last]
    let marks := xs ++ [ins b]
    have ht : t.length = xs.length := by simp [t, xs]
    have hu : u.length = marks.length := by simp [u, marks, ht]
    have hv : V w (change (ins b)) =
        ((descendantCorrelators Y marks.length
          (fun i => if i.val = xs.length then k else 0)).2 d marks.get : ℚ) := by
      have hm : change (ins a) :: w.map (fun i => change (ins i)) = xs.map change := by
        simp [xs, Function.comp_def]
      dsimp only [V]
      rw [hm]
      exact hIn.2.2 d k xs (ins b)
    have hpow : (u.map power).sum = k := by
      have h0 : power ∘ primary = fun _ => 0 := rfl
      rw [show u = (a :: w).map primary ++ [last] from rfl, List.map_append,
        List.map_map, h0, List.sum_append, List.sum_map_zero, zero_add,
        List.map_singleton, List.sum_singleton]
      rfl
    have front {A : Type} (f : I → A) (c : A) (j : ℕ) (h : j < (a :: w).length)
        (h' : j < ((a :: w).map f ++ [c]).length) :
        ((a :: w).map f ++ [c])[j] = f ((a :: w)[j]) := by
      rw [List.getElem_append_left (by simpa using h), List.getElem_map]
    have back {A : Type} (l : List A) (c : A) (j : ℕ) (h : j = l.length)
        (h' : j < (l ++ [c]).length) : (l ++ [c])[j] = c := by
      subst j
      rw [List.getElem_append_right (le_refl _)]
      simp
    have hlen : t.length = (a :: w).length := List.length_map (as := a :: w) primary
    have hc : (descendantCorrelators Y u.length (fun i => power (u.get i))).2 d
          (fun i => ins (u.get i).2) =
        (descendantCorrelators Y marks.length
          (fun i => if i.val = xs.length then k else 0)).2 d marks.get := by
      apply descendantCorrelators_snd_cast d hu
      · intro i
        by_cases hi : i.val < t.length
        · rw [ite_eq_right (show i.val ≠ xs.length by omega)]
          have e : u.get i = primary ((a :: w)[i.val]'(lt_of_lt_of_eq hi hlen)) :=
            front primary last i.val (lt_of_lt_of_eq hi hlen) i.isLt
          rw [e]
          rfl
        · have he : i.val = t.length := by
            have h := i.isLt
            simp only [u, List.length_append, List.length_cons, List.length_nil] at h
            omega
          have e : u.get i = last := back t last i.val he i.isLt
          rw [ite_eq_left (he.trans ht), e]
          rfl
      · intro i
        have hi' : i.val < marks.length := lt_of_lt_of_eq i.isLt hu
        by_cases hi : i.val < t.length
        · have e : u.get i = primary ((a :: w)[i.val]'(lt_of_lt_of_eq hi hlen)) :=
            front primary last i.val (lt_of_lt_of_eq hi hlen) i.isLt
          rw [e]
          exact (front ins (ins b) i.val (lt_of_lt_of_eq hi hlen) hi').symm
        · have he : i.val = t.length := by
            have h := i.isLt
            simp only [u, List.length_append, List.length_cons, List.length_nil] at h
            omega
          have e : u.get i = last := back t last i.val he i.isLt
          rw [e]
          exact (back xs (ins b) i.val (he.trans ht) hi').symm
    rw [hv, ← hc]
    change _ = (-1 : ℂ) ^ k * (C u : ℂ)
    dsimp only [C]
    rw [hpow]
    split
    · next h =>
        rw [h.1, descendantCorrelators_two_unstable Y _ h.2]
        simp
    · push_cast
      rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [genusZeroFundamentalSolution_succ]
  split
  · next h =>
      rw [h.2, map_zero, LinearMap.zero_apply, descendantBulkCoefficient_at_zero]
      simp [C, h.1]
  · let ev : Module.Dual ℂ H →ₗ[ℚ] ℂ :=
      (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) (change (ins b))).restrictScalars ℚ
    let L : ℚ →ₗ[ℚ] ℂ :=
      ((LinearMap.mul ℂ ℂ ((-1 : ℂ) ^ k)).restrictScalars ℚ).comp (Algebra.linearMap ℚ ℂ)
    have hm : ev (descendantBulkCoefficient odd m V) = L (descendantBulkCoefficient odd m eval) := by
      rw [descendantBulkCoefficient_map, descendantBulkCoefficient_map]
      exact congrArg (descendantBulkCoefficient odd m) (funext hword)
    rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul]
    change _ * ev (descendantBulkCoefficient odd m V) = _
    rw [hm]
    change _ * ((-1 : ℂ) ^ k * ((descendantBulkCoefficient odd m eval : ℚ) : ℂ)) =
      (-1 : ℂ) ^ k * (((-1 : ℚ) ^ (if odd a then m.toMultiset.toList.countP odd else 0) *
        descendantBulkCoefficient odd m eval : ℚ) : ℂ)
    push_cast
    rw [mul_left_comm]

end HodgeAtoms

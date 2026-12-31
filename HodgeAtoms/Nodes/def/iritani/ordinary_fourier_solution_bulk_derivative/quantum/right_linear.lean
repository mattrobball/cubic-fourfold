module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion
import Mathlib.LinearAlgebra.Multilinear.Basic

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The degreewise sign change is linear over the coefficients. -/
theorem gradedSign_smul_complex {F : ℕ → Type*} [∀ w, AddCommGroup (F w)] [∀ w, Module ℂ (F w)]
    (Q : ℕ → Prop) [DecidablePred Q] (c : ℂ) (y : DirectSum ℕ F) :
    gradedSign Q (c • y) = c • gradedSign Q y := by
  induction y using DirectSum.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | of w x =>
    rw [← DirectSum.of_smul]
    by_cases h : Q w
    · refine (gradedSign_of_pos Q h _).trans ?_
      rw [DirectSum.of_smul, ← smul_neg]
      exact congrArg (c • ·) (gradedSign_of_pos Q h x).symm
    · refine (gradedSign_of_zero Q h _).trans ?_
      rw [DirectSum.of_smul]
      exact congrArg (c • ·) (gradedSign_of_zero Q h x).symm
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

variable (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)

include hIn in
/-- The correlators are linear in the second insertion. -/
theorem bulkCor_second_linear (dd : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (rest : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    (∀ y y', cor dd k (x :: (y + y') :: rest) = cor dd k (x :: y :: rest) + cor dd k (x :: y' :: rest)) ∧
      ∀ (c : ℂ) y, cor dd k (x :: (c • y) :: rest) = c • cor dd k (x :: y :: rest) := by
  obtain ⟨M, hM⟩ := hIn.2.1 dd k (rest.length + 2)
  let xs : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →
      Fin (rest.length + 2) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := fun y =>
    Fin.cons x (Fin.cons y (fun t : Fin rest.length => rest[t.1]'t.isLt))
  have hof : ∀ y, List.ofFn (xs y) = x :: y :: rest := by
    intro y
    simp only [xs, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    congr 2
    exact List.ofFn_getElem
  have hupd : ∀ y, xs y = Function.update (xs 0) 1 y := by
    intro y
    funext j
    refine Fin.cases ?_ (Fin.cases ?_ fun t => ?_) j
    · rw [Function.update_of_ne (by exact Fin.zero_ne_one)]
      rfl
    · exact (Function.update_self (β := fun _ => _) (1 : Fin (rest.length + 2)) y (xs 0)).symm
    · rw [Function.update_of_ne (by exact fun h => Fin.succ_ne_zero t (Fin.succ_injective _ h))]
      rfl
  have hval : ∀ y, cor dd k (x :: y :: rest) = M (Function.update (xs 0) 1 y) := by
    intro y
    rw [← hof y, ← hM, hupd y]
  refine ⟨fun y y' => ?_, fun c y => ?_⟩
  · rw [hval, hval, hval, M.map_update_add]
  · rw [hval, hval, M.map_update_smul]
    rfl

include hIn in
/-- The quantum product coefficient is linear in its second class: it is the sum over the
coordinates of this class. -/
theorem bulkProdOrd_right_sum {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor x xOdd y dd mm =
      ∑ t, b.repr y t • bulkProdOrd Y b odd B cor x xOdd (b t) dd mm := by
  have hadd : ∀ y y', bulkProdOrd Y b odd B cor x xOdd (y + y') dd mm =
      bulkProdOrd Y b odd B cor x xOdd y dd mm + bulkProdOrd Y b odd B cor x xOdd y' dd mm := by
    intro y y'
    rw [bulkProdOrd_def, bulkProdOrd_def, bulkProdOrd_def, ← smul_add, ← map_add,
      ← descendantBulkCoefficient_add]
    congr 3
    funext word
    rw [map_add]
    exact (bulkCor_second_linear Y B cor hIn dd 0 x _).1 _ _
  have hsmul : ∀ (c : ℂ) y, bulkProdOrd Y b odd B cor x xOdd (c • y) dd mm =
      c • bulkProdOrd Y b odd B cor x xOdd y dd mm := by
    intro c y
    rw [bulkProdOrd_def, bulkProdOrd_def]
    refine Eq.trans (congrArg (_ • ·) ?_) (smul_comm _ c _)
    refine Eq.trans (congrArg B.symm ?_) (B.symm.map_smul c _)
    refine Eq.trans ?_ (descendantBulkCoefficient_map
      ((LinearMap.lsmul ℂ (Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) c).restrictScalars
        ℚ) odd mm _).symm
    congr 1
    funext word
    rw [gradedSign_smul_complex]
    exact (bulkCor_second_linear Y B cor hIn dd 0 x _).2 _ _
  let f : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ →ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    { toFun := fun y => bulkProdOrd Y b odd B cor x xOdd y dd mm
      map_add' := hadd
      map_smul' := hsmul }
  have h := congrArg f (b.sum_repr y)
  rw [map_sum] at h
  exact h.symm.trans (Finset.sum_congr rfl fun t _ => f.map_smul _ _)

end HodgeAtoms

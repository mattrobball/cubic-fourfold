module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.weighted_curve_derivation

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The curve derivation with weight `χ` on the curve variables and `w` on the Laurent variable, in
coefficients: the coefficient at the curve class `c`, any bulk monomial and `z^p a^n` is multiplied by
`χ c + n w`. -/
theorem LaurentConeBulkOperators.laurentCoefficient_curveDerivation
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (_ : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (h : A = coneBulkCompletedAlgebra data)
      (χ : C →+ ℂ) (w : ℂ) (c : C) (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (x : A) (p : ℕ) (n : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient data c mb
          ((eqToIso h).toAlgEquiv (ops.curveDerivation χ w x))) =
        (χ c + (n : ℂ) * w) * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient data c mb
          ((eqToIso h).toAlgEquiv x)) := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro A τ z a Q b hc ops h χ w c mb x p n
  calc
    LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient data c mb
        ((eqToIso h).toAlgEquiv (ops.curveDerivation χ w x))) =
        (w * (n : ℂ) + χ c) * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) :=
      coneBulkCoefficient_of_weightedDerivation degA hdegA laur C degC wt d data w
        A τ z a Q b hc χ (ops.curveDerivation χ w)
        (ops.curveDerivation_continuous χ w)
        (fun x y => ops.curveDerivation_mul χ w x y)
        (ops.curveDerivation_z χ w)
        (ops.curveDerivation_a χ w)
        (fun c => ops.curveDerivation_Q χ w c)
        (fun k => ops.curveDerivation_b χ w k)
        h c mb x p n
    _ = (χ c + (n : ℂ) * w) * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb ((eqToIso h).toAlgEquiv x)) := by
      ring

end HodgeAtoms

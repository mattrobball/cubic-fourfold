module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_laurent_series_substitution_public.centerLaurentSeriesSubstitutionSpec
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators Classical TensorProduct DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings

attribute [local irreducible] actualZBulkSeriesRing

/-- A degree-compatible centre substitution sends each curve monomial to a Laurent
monomial of the same total degree, transported to the given coefficient algebra. -/
theorem centerSubstitution_gradedMonomial
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme)
    (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ)
    (wt : C →+ ℝ) (degA : ℤ)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    (tgt : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (π : effectiveNumericalCurveClasses Z.over.hom →+ C)
    (ν : effectiveNumericalCurveClasses Z.over.hom →+ ℤ)
    (T : AlgCat ℂ) (F : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* T)
    (hF : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit d j hj hd
      C degC wt degA laur tgt π ν T F)
    (hT : letI : CommRing laur.1 := laur.2.1
          letI : Algebra ℂ laur.1 := laur.2.2.1
          T = coneBulkCompletedAlgebra tgt)
    (c : effectiveNumericalCurveClasses Z.over.hom)
    (a : ℤ) (ha : degC (π c) + ν c * degA = a) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let eTgt : T ≃ₐ[ℂ] coneBulkCompletedAlgebra tgt := (eqToIso hT).toAlgEquiv
    ∃ (k : C) (n : ℤ),
      F (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c) =
        eTgt.symm (degreewiseCompletionCanonicalMap tgt.quotData
          ((laur.presentation.polynomialMap (LaurentPolynomial.T n)
            ⊗ₜ[ℂ] AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
      degC k + n * degA = a := by
  obtain ⟨_, hf⟩ := centerSubstitution_curveMonomial Z AZ hAZ L φ e hφ hunit d j hj hd
    C degC wt degA laur tgt π ν T F hF c
  exact ⟨π c, ν c, hf, ha⟩

end HodgeAtoms

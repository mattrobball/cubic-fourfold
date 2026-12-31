module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.polynomial_coefficients_proj_comparison

public section

open CategoryTheory AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The forward morphism of `polynomialCoefficientsProjComparison` is `Proj.map` of the graded
ring homomorphism induced by the coefficient ring equivalence. -/
theorem polynomialCoefficientsProjComparison_hom_eq (R S ι : Type u) [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    (polynomialCoefficientsProjComparison R S ι e).hom =
      Proj.map
        ⟨(MvPolynomial.mapEquiv ι e).toRingHom,
          fun h => MvPolynomial.IsHomogeneous.map h e.toRingHom⟩
        (HomogeneousIdeal.irrelevant_le_map_of_surjective _
          (show Function.RightInverse (MvPolynomial.mapEquiv ι e).symm
            (MvPolynomial.mapEquiv ι e) from
            (MvPolynomial.mapEquiv ι e).apply_symm_apply).surjective) := by
  exact Proj.mapIso_hom _ _ _ _

end HodgeAtoms

end

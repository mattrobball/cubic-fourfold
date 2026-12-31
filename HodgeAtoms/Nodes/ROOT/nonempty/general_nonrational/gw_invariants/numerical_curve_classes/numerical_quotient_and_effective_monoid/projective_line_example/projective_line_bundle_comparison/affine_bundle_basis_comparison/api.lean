module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.basis_proj_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The forward morphism of the affine basis-coordinate comparison is the basis `Proj`
comparison followed by the top affine chart inclusion. -/
theorem HodgeAtoms.affineBundleBasisComparison_hom_eq
    {X : Scheme.{u}} [IsAffine X] (F : X.Modules) [F.IsQuasicoherent] (ι : Type u)
    (b : Module.Basis ι Γ(X, ⊤) Γ(F, ⊤)) :
    (HodgeAtoms.affineBundleBasisComparison X F ι b).hom =
      (HodgeAtoms.basisProjComparison.{0, u} Γ(X, ⊤) Γ(F, ⊤) ι
        (gradedRing := (inferInstance :
          GradedRing (SymmetricAlgebra.grading Γ(X, ⊤) Γ(F, ⊤)))) b).hom ≫
        colimit.ι ((projectiveBundleGluingData F).functor) ⟨⊤, isAffineOpen_top X⟩ := by
  rfl

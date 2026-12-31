module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.tangent_determinant

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials (gradingOfCurveMonomials)

/-- For any grading parameter `r`, the curve-monomial grading at zero auxiliary exponents is twice the
numerical degree of the tangent determinant. This is a direct unfolding of
`gradingOfCurveMonomials`. -/
@[blueprint "grading_tangent_det_apply_zero"]
theorem gradingTangentDetApplyZero
    {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (dimX : ℕ)
    [SmoothOfRelativeDimension dimX (X ↘ Spec (.of k))] (r : ℤ)
    (γ : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup X ⧸
      (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing (X ↘ Spec (.of k)) A).ker)) :
    gradingOfCurveMonomials (k := k) (X := X) dimX r (γ, 0) =
      2 * degreeOnNumericalQuotient (X ↘ Spec (.of k))
        (tangentDeterminant (R := k) (X := X) dimX) γ := by
  simp [gradingOfCurveMonomials, tangentDeterminant]

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective

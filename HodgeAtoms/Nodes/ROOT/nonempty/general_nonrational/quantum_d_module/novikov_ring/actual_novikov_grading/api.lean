module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- On an effective numerical curve class, with the three auxiliary monomial coordinates set to
zero, the actual Novikov grading is twice the numerical tangent first-Chern degree. -/
theorem actualNovikovGrading_eq_two_mul_numericalTangentFirstChernDegree
    {k : Type} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    (β : effectiveNumericalCurveClasses X.hom)
    [IsProper (X.left ↘ Spec (.of k))]
    [SmoothOfRelativeDimension N (X.left ↘ Spec (.of k))] :
    novikov_ring.actualNovikovGrading X N β =
      2 * numericalTangentFirstChernDegree (k := k) (X := X.left) N β := by
  unfold novikov_ring.actualNovikovGrading
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
    numericalTangentFirstChernDegree
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  simp only [mul_zero, add_zero]

end HodgeAtoms

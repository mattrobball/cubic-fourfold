module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

/-- Restrict the general curve-monomial grading to effective curve classes and set
the three auxiliary coordinates to zero. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading"]
noncomputable def actualNovikovGrading
    {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom] :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
      X.hom →+ ℤ := by
  letI : IsProper (X.left ↘ Spec (.of k)) := inferInstanceAs (IsProper X.hom)
  letI : SmoothOfRelativeDimension N (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (SmoothOfRelativeDimension N X.hom)
  let grading :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
      (k := k) (X := X.left) N 0
  exact grading.comp
    { toFun := fun β => (β.1, 0)
      map_zero' := by rfl
      map_add' := by
        intro β γ
        rfl }

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

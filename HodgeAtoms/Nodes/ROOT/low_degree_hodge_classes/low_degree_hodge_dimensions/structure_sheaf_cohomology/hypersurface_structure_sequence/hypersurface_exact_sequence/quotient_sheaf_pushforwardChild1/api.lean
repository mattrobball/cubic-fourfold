module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild1

public section

namespace HodgeAtoms

/-- The degree-`n` piece of `ℤ`-grading on the quotient by a homogeneous cubic is the
image of the total-degree piece of degree `n` if `n ≥ 0`, and zero otherwise. -/
theorem quotientAlgebraIntegerGrading_apply
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) (n : ℤ) :
    quotientAlgebraIntegerGrading F hF hhom n =
      if 0 ≤ n then
        TauCeti.GradedAlgebra.quotientPiece
          (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}) n.toNat
      else
        ⊥ := by
  rfl

end HodgeAtoms

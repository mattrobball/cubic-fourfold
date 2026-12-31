module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum

namespace QuasiCoherentGradedAlgebra

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- The grading of `Γ(W, A)` by its homogeneous summands `Γ(W, A_n)`, as `Γ(Y, W)`-submodules:
the library's `CategoryTheory.CommMon.gradedSectionsGrading` at the open `W.1`, kept as a
folded abbreviation for the dependents below (its stated type uses `A.sections W`). The
blueprint node for this description is retired for that library construction. -/
abbrev grading (W : Y.affineOpens) : ℕ → Submodule Γ(Y, W.1) (A.sections W) :=
  A.obj.gradedSectionsGrading W.1

end QuasiCoherentGradedAlgebra

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end

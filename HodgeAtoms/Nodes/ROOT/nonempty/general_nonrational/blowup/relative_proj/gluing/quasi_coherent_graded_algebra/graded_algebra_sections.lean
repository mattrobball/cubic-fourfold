module
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum

namespace QuasiCoherentGradedAlgebra

variable {Y : Scheme.{u}} (A : QuasiCoherentGradedAlgebra Y)

/-- The graded algebra structure on the library's graded section ring `⨁ n, Γ(A.obj.X n, W.1)` —
the domain of `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv`, for the
grading `CategoryTheory.CommMon.gradedSectionsGrading W.1` by the homogeneous sections. Its value
is the library instance from `CategoryTheory.CommMon.gAlgebraSections` on the direct sum of
homogeneous sections, so this is also the replacement of the retired duplicate
`QuasiCoherentGradedAlgebra.gradedAlgebra`. -/
instance gradedAlgebraSections (W : Y.affineOpens) :
    GradedAlgebra (A.obj.gradedSectionsGrading W.1) :=
  inferInstanceAs (GradedAlgebra (A.obj.gradedSectionsGrading W.1))

end QuasiCoherentGradedAlgebra

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end

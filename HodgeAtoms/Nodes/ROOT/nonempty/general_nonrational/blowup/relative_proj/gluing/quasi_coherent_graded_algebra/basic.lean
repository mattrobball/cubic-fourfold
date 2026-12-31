module
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DirectSum

/-- A quasi-coherent nonnegatively graded `𝒪_Y`-algebra: a commutative monoid object in
`ℕ`-graded `𝒪_Y`-modules whose homogeneous components are quasi-coherent. This is the
library's `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y`. Its affine sections
are read through `TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv`,
with restriction and pushout data `res` and `isPushout` below. -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra"]
abbrev QuasiCoherentGradedAlgebra (Y : Scheme.{u}) : Type (u + 1) :=
  TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra Y

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end

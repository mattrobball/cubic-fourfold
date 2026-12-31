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

/-- Compatibility name for the domain of the library's
`TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.gradedSectionsEquiv` on an affine open. -/
abbrev sections (W : Y.affineOpens) : Type u := ⨁ n, Γ(A.obj.X n, W.1)

instance commRing (W : Y.affineOpens) : CommRing ((⨁ n, Γ(A.obj.X n, W.1))) :=
  inferInstanceAs (CommRing (⨁ n, Γ(A.obj.X n, W.1)))

/-- The `Γ(Y, W)`-algebra structure on the direct sum of homogeneous sections,
also written `A.sections W`. It is induced by `CategoryTheory.CommMon.gAlgebraSections`
and sends a regular function to its image under the unit of `A` in degree zero. -/
instance algebraSectionsFolded (W : Y.affineOpens) : Algebra Γ(Y, W.1) ((⨁ n, Γ(A.obj.X n, W.1))) :=
  inferInstanceAs (Algebra Γ(Y, W.1) (⨁ n, Γ(A.obj.X n, W.1)))

end QuasiCoherentGradedAlgebra

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing

end

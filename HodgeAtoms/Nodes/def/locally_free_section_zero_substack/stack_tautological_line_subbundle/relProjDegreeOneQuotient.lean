module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautological

variable {T : Scheme.{u}}

/-- The canonical degree-one quotient `π^* D ⟶ 𝒪(1)` on the relative `Proj` of `Sym(D)`. -/
def relProjDegreeOneQuotient (D : QuasicoherentSheaf T) :
    let A := (gradedSymmetricAlgebra T).obj D
    (Scheme.Modules.pullback A.obj.relativeProjToBase).obj D.obj ⟶
      A.obj.relativeProjTwistingSheaf 1 := by
  letI := D.property
  exact ProjectiveBundles.projectiveBundle.universalQuotient T D.obj

/-- The relative Proj morphism is the projective bundle's universal quotient. -/
theorem relProjDegreeOneQuotient_def (D : QuasicoherentSheaf T) :
    relProjDegreeOneQuotient D =
      @ProjectiveBundles.projectiveBundle.universalQuotient T D.obj D.property := by
  rfl

end SchemeTautological

end HodgeAtoms.Stack

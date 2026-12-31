module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.Concepts

/-- For a universal marked section σ_i:S→U of π:U→M, the marked-section cotangent line is the pullback σ_i^*Ω_(U/M) on M, using the actual relative differential sheaf of the universal curve. -/
@[blueprint "change.cfff5cf5404ce84b46561eed"]
noncomputable def gwMarkedSectionCotangentLine
    {S U M : Scheme.{u}} (π : U ⟶ M) (σ : S ⟶ U) : S.Modules :=
  let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
    ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
      M.sheaf U.sheaf).symm ⟨π.c⟩
  let Ω : U.Modules :=
    (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
  (Scheme.Modules.pullback σ).obj Ω

end HodgeAtoms.Nodes.Concepts

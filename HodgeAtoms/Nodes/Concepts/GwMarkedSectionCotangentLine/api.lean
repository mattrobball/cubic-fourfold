module

public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
import all HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Nodes.Concepts

/-- The marked-section cotangent line is the pullback of the sheafified relative differentials. -/
theorem gwMarkedSectionCotangentLine_eq
    {S U M : Scheme.{u}} (π : U ⟶ M) (σ : S ⟶ U) :
    gwMarkedSectionCotangentLine π σ =
      let α : (TopCat.Sheaf.pullback CommRingCat π.base).obj M.sheaf ⟶ U.sheaf :=
        ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat π.base).homEquiv
          M.sheaf U.sheaf).symm ⟨π.c⟩
      let Ω : U.Modules :=
        (PresheafOfModules.sheafification (𝟙 U.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
      (Scheme.Modules.pullback σ).obj Ω :=
  by rfl

end HodgeAtoms.Nodes.Concepts

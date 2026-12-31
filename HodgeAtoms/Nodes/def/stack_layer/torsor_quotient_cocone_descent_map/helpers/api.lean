module

public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp
import all HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.TorsorCoconeDescent

universe u

variable {S : Scheme.{u}} {G H : Grp (Over S)}
  [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (ρ : H ⟶ G) (X Z : FppfSliceStack S)
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)

/-- Unfolding equation for `coconePost`. -/
theorem coconePost_eq :
    coconePost ρ X Z A c =
      (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor ⋙
      stackActionQuotientTotalMap H
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
          (A := A) (A' := trivialCoherentAction (yonedaGrp.obj G) Z.val) c) := by
  rfl

/-- Unfolding equation for `coconeForgetLabels`. -/
theorem coconeForgetLabels_eq :
    coconeForgetLabels ρ Z =
      grothendieckPrecomp (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
        (forget₂ GrpCat MonCat ⋙ MonCat.toCat)))
        (trivialCoherentAction (yonedaGrp.obj G) Z.val).action ⋙
      grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) Z.val := by
  rfl

end HodgeAtoms.Stack.TorsorCoconeDescent

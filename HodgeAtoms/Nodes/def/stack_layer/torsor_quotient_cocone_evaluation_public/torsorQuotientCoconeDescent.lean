module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
import Mathlib.Data.Fintype.Order
import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.map

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Every restricted equivariant cocone descends, with its identification on
the entire torsor groupoid, by effective fppf descent in the target stack. -/
@[blueprint "torsor_quotient_cocone_descent"]
theorem torsorQuotientCoconeDescent {S : Scheme.{u}} {G H : Grp (Over S)}
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X Z : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action) :
    ∃ d : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1 ⟶ Z.val,
      IsTorsorQuotientCoconeEvaluation ρ X Z A c d :=
  ⟨torsorQuotientCoconeDescentMap ρ X Z A c, torsorQuotientCoconeDescentMap_isEvaluation ρ X Z A c⟩

end HodgeAtoms.Stack

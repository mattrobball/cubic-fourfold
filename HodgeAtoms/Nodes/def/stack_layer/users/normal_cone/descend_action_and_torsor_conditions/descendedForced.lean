module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite

namespace HodgeAtoms.Stack

variable {C : Type u} [Category.{v} C]

/-- The canonical isomorphism from the pullback of the special object `Over.mk (𝟙 Z.left)`
along the structure map of `Z` back to `Z`. -/
private def descendedSpecialIso {U : C} (Z : Over U) :
    (Over.map Z.hom).obj (Over.mk (𝟙 Z.left)) ≅ Z :=
  Over.isoMk (Iso.refl _) rfl

/-- The forced value on the carrier at a covering object: the equivariant conjugate of the
local torsor action via the carrier identification. -/
@[blueprint "descended_forced"]
def descendedForced (J : GrothendieckTopology C) (A : Sheaf J AddCommGrpCat.{w}) {U : C}
    (R : Sieve U) (carrier : Sheaf (J.over U) (Type w))
    (localTorsor : ∀ (f : R.arrows.category),
      Sheaf.Torsor ((abelianSheafToGrpSheaf (J.over f.obj.left)).obj (A.over f.obj.left)))
    (carrierIso : ∀ (f : R.arrows.category),
      (J.overMapPullback (Type w) f.obj.hom).obj carrier ≅ (localTorsor f).sheaf)
    {Z : Over U} (hZ : R.arrows Z.hom)
    (aZ : (A.over Z.left).obj.obj (op (Over.mk (𝟙 Z.left))))
    (pZ : carrier.obj.obj (op Z)) :
    carrier.obj.obj (op Z) :=
  carrier.obj.map ((descendedSpecialIso Z).inv.op)
    ((carrierIso (R.arrows.categoryMk Z.hom hZ)).inv.hom.app (op (Over.mk (𝟙 Z.left)))
      (abelianSheafToGrpSheafObjEquiv (A.over Z.left) (op (Over.mk (𝟙 Z.left)))
          (Multiplicative.ofAdd aZ) •
        (carrierIso (R.arrows.categoryMk Z.hom hZ)).hom.hom.app (op (Over.mk (𝟙 Z.left)))
          (carrier.obj.map ((descendedSpecialIso Z).hom.op) pZ)))

end HodgeAtoms.Stack

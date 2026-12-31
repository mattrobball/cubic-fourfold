module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent
import all HodgeAtoms.Nodes.Concepts.dm_cotangent_action_descent

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X Y : StackOver S}
variable {f : StackInGroupoids.Hom X.X Y.X}
variable {actX : DmStackGroupAction (S := S) (G := G) X.X X.toBase}
variable {actY : DmStackGroupAction (S := S) (G := G) Y.X Y.toBase}
variable (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
variable (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X)
variable (A : RelativeDmCotangentPresentation f) (B : RelativeDmCotangentPresentation m.onProduct)

/-- The comparison in the action descent is the linearization defined by the
projection and action cotangent squares. -/
theorem dmCotangentActionDescent_descentIso (hFlat : Flat G.hom)
    (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase)) :
    (dmCotangentActionDescent m hX hY hGX hGY A B hFlat hTriple).descentIso =
      dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat :=
  by rfl

end HodgeAtoms

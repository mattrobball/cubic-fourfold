module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization_laws
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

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

/-- The quasi-coherent action-groupoid descent on the full relative cotangent complex,
with its comparison constructed from the action and projection Cartesian squares. -/
@[blueprint "dm_cotangent_action_descent"]
noncomputable def dmCotangentActionDescent (hFlat : Flat G.hom)
    (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase)) :
    EquivariantActionGroupoidDescent S G hX actX (A.cotangentObject hX hY)
      hGX (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _) := by
  let α := dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat
  have laws := private_decl% (dmCotangentTorusLinearizationLaws m hX hY hGX hGY A B hFlat hTriple)
  refine
    { quasicoherent := ?_
      descentIso := α
      faceDropAction := (equivariantLinearization_hbq S G actX).symm
      descentCocycle := ?_
      descentUnit := ?_ }
  · obtain ⟨d, _⟩ := laws
    exact d.quasicoherent
  · obtain ⟨d, hd⟩ := laws
    change d.descentIso = α at hd
    rw [← hd]
    exact d.descentCocycle
  · obtain ⟨d, hd⟩ := laws
    change d.descentIso = α at hd
    rw [← hd]
    exact d.descentUnit

end HodgeAtoms

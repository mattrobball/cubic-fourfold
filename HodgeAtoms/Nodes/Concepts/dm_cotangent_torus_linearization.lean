module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos

@[expose] public noncomputable section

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

set_option quotPrecheck false in
local notation "cProjection" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  (groupSchemeActionProjectionPseudofunctor G X) (groupSchemeActionProjectionPseudofunctor G Y)
  (eqToIso m.onProduct_snd.symm) A B).val
set_option quotPrecheck false in
local notation "cAction" => (RelativeDmCotangentDescent hX hGX hY hGY f m.onProduct
  actX.smul actY.smul (eqToIso m.smul_hom) A B).val

include m B hGY

/-- The relative cotangent linearization, in the project's projection-to-action direction. -/
@[blueprint "dm_cotangent_torus_linearization"]
noncomputable def dmCotangentTorusLinearization (hFlat : Flat G.hom) :
    (dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).obj
        (A.cotangentObject hX hY) ≅
      (dmStackDerivedPullback actX.smul hX hGX).obj (A.cotangentObject hX hY) := by
  obtain ⟨hProjection, hAction⟩ := private_decl% (dmCotangentActionSquareIsos m hX hY hGX hGY A B hFlat)
  letI : IsIso cProjection := hProjection
  letI : IsIso cAction := hAction
  exact asIso cProjection ≪≫ (asIso cAction).symm

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_torus_linearization
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos

/-!
# The equation defining the linearization of the relative cotangent complex
-/

public section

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

/-- The linearization followed by the cotangent comparison of the action square is the cotangent
comparison of the projection square. -/
@[blueprint "dm_cotangent_torus_linearization_triangle"]
theorem dmCotangentTorusLinearization_hom_comp (hFlat : Flat G.hom) :
    (dmCotangentTorusLinearization m hX hY hGX hGY A B hFlat).hom ≫ cAction = cProjection := by
  obtain ⟨hp, hd⟩ := dmCotangentActionSquareIsos m hX hY hGX hGY A B hFlat
  let : IsIso cProjection := hp
  let : IsIso cAction := hd
  change (cProjection ≫ inv cAction) ≫ cAction = cProjection
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms

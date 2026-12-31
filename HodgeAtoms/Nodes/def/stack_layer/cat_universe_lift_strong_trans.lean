module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans_laws

/-!
# The universe lift of a strong transformation

For pseudofunctors `F G : B ⥤ᵖ Cat.{v, u}` from any bicategory `B`, a strong transformation
`η : F ⟶ G` gives the strong transformation `liftStrongTrans η : F.comp catULift ⟶ G.comp catULift`
with components `catULift.map (η.app a)`.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w v u w₁ v₁ u₁

/-- The whiskering `F.comp catULift ⟶ G.comp catULift` of a strong transformation `η : F ⟶ G` of
pseudofunctors `B ⥤ᵖ Cat.{v, u}` with the universe lift `catULift`: components
`catULift.map (η.app a)`, naturality isomorphisms
`catULift.mapComp⁻¹ ≪≫ catULift.map₂Iso (η.naturality f) ≪≫ catULift.mapComp`. -/
@[blueprint "def.stack_layer.cat_universe_lift_strong_trans"]
def liftStrongTrans {B : Type u₁} [Bicategory.{w₁, v₁} B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G) :
    F.comp catULift.{w} ⟶ G.comp catULift.{w} where
  app a := catULift.map (η.app a)
  naturality f := (catULift.mapComp _ _).symm ≪≫ catULift.map₂Iso (η.naturality f) ≪≫
    catULift.mapComp _ _
  naturality_naturality θ := (catULift_strongTrans_laws η).1 θ
  naturality_id a := (catULift_strongTrans_laws η).2.1 a
  naturality_comp f g := (catULift_strongTrans_laws η).2.2 f g

end HodgeAtoms.Stack

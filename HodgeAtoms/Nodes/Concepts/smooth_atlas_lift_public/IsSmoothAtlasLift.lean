module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)


/-- The 2-cell over `h` between the atlases induced by a map to the base change. -/
def smoothAtlasLiftCell {B S : StackInGroupoids.{u}} (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U)
    (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k) :
    SchemeMap k ≫ aS.map ≅ aB.map ≫ h :=
  (chartSquareCell r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map) h aS.map aB.map (SchemeMap k)
    (twoFibreProductComm.{u, u + 1} h aS.map) eB eS).symm

/-- The 2-cell `comm` over `h` between the atlases `aB` and `aS` comes from a representable
smooth surjective map from the atlas scheme of `B` to the base change `B ×_S aS`. -/
@[blueprint "smooth_atlas_lift"]
def IsSmoothAtlasLift {B S : StackInGroupoids.{u}} (h : StackInGroupoids.Hom B S)
    (aS : SmoothAtlas S.toSchPseudofunctor) (aB : SmoothAtlas B.toSchPseudofunctor)
    (k : aB.U ⟶ aS.U) (comm : SchemeMap k ≫ aS.map ≅ aB.map ≫ h) : Prop :=
  ∃ (r : StackInGroupoids.Hom (schemeStack aB.U) (twoFibreProductStack h aS.map))
    (eB : r ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aS.map ≅ aB.map)
    (eS : r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aS.map ≅ SchemeMap k),
    smoothAtlasLiftCell h aS aB k r eB eS = comm ∧
    IsRepresentableWith (HoldsViaSome @Smooth) r ∧
    IsRepresentableWith (HoldsViaSome @Surjective) r

end HodgeAtoms.Stack

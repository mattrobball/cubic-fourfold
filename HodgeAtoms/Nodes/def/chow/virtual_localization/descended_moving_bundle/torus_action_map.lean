module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.ambient
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.change_group_comp
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.restricted_action_map

/-!
# The action map of the rank-one torus on torus obstruction data
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The action map of the split torus of rank one on `X`, through the isogeny, is the change of groups
along the isogeny followed by the action map of the original torus. -/
theorem TorusObstructionFixedData.nonempty_actionMapCell {k : Type u} [Field k]
    (D : TorusObstructionFixedData k) :
    Nonempty (Cell((groupSchemeActionProduct (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase D.space.stack)).X,
      (OnBase D.space.stack).X;
      (coherentActionMorphism (X := D.space.stack)
        (D.ambient.action.restrictGroup (yonedaGrp.map (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom))).left,
      (groupSchemeActionProductChangeGroup ((splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom ≫ D.isogeny).hom.hom
        (OnBase D.space.stack)).vcomp D.action.smul)) := by
  let X := D.space.stack
  let q₁ := groupSchemeActionProductChangeGroup (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom.hom.hom (OnBase X)
  let q₂ := groupSchemeActionProductChangeGroup D.isogeny.hom.hom (OnBase X)
  obtain ⟨w₁⟩ := exists_restrictGroup_actionMapCell (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom X D.ambient.action
  obtain ⟨w₂⟩ := exists_restrictGroup_actionMapCell D.isogeny X D.space.action
  obtain ⟨w₃⟩ := D.realizes.nonempty_actionMapCell
  obtain ⟨s⟩ := nonempty_changeGroup_compCell (splitTorusOverSpecIso k (ULift.{u} (Fin 1))).hom.hom.hom D.isogeny.hom.hom (OnBase X)
  exact ⟨w₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q₁
      (w₂ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q₂ w₃) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{u}) q₁ q₂ D.action.smul).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s D.action.smul⟩

end HodgeAtoms

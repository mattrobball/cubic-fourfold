module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_slice_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Xₛ(" F ", " hF ", " hStk ")" => StackOver.ofSlice F hF hStk

set_option quotPrecheck false in
local notation "Mₑ(" F ", " hF ", " hStk ")" =>
  SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "M𝒻(" site ")" =>
  SheafOfModules.{1} (ringCatSheaf (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
/-- The predicate that some derived Picard assignment sends the big flat derived dual morphism to `α`. -/
@[blueprint "derived_dual_picard_map"]
noncomputable def IsDerivedDualPicardMap
    {S : Scheme.{0}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Mₑ(F, hF, hStk)]
    [HasDerivedCategory.{1} M𝒻(site)]
    [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford Xₛ(F, hF, hStk).X)
    (v : Sheaf.RingedToposMorphism
      (structureSheafCommRing Xₛ(F, hF, hStk).X.toSchPseudofunctor)
      (StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site))
    (E L : DerivedCategory Mₑ(F, hF, hStk)) (φ : E ⟶ L) :
    let Pic := dmStackDualPicard F hF hStk site hX v
    (Pic L ⟶ Pic E) → Prop :=
    let dual := DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})
    let DL := forgetAb.mapDerivedCategory.obj (dual.obj (op L))
    let DE := forgetAb.mapDerivedCategory.obj (dual.obj (op E))
    let Q := DerivedCategory.Q (C := Sheaf J𝒻(F, site) AddCommGrpCat.{1})
    let f := (Q.objObjPreimageIso DL).hom ≫
      forgetAb.mapDerivedCategory.map (dual.map φ.op) ≫ (Q.objObjPreimageIso DE).inv
    let J := J𝒻(F, site)
    let H := derivedPicardDiagram J
    let T : CochainComplex (Sheaf J AddCommGrpCat.{1}) ℤ ⥤ Arrow (Sheaf J AddCommGrpCat.{1}) :=
      transportedGoodTruncationArrow (A := Sheaf J AddCommGrpCat.{1}) inferInstance
    let h : ∀ K, (H K).Transition := fun K => by
      change (PicardStackDiagram.ofArrow J _).Transition
      exact quotientPicardRestriction J _
    fun α => ∃ (maps : PicardStackDiagram.LocalizedMaps H h Q.obj)
      (chain : ∀ {K L}, (K ⟶ L) → (H K).Hom (H L) (h K) (h L)),
      IsDerivedPicardAssignment J T Q H h (@maps) (@chain) ∧ HEq α (maps f).toStrongTrans

end HodgeAtoms.Stack

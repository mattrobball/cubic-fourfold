module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_point_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over S))
  (site : @StackBigFlatSite S F (fun T => hF (op T)))

set_option quotPrecheck false in
local notation "J𝒻(" F ", " site ")" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "R𝒻(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E


set_option backward.isDefEq.respectTransparency false in
theorem markedPicardImage (hX : IsDeligneMumford Xₛ)
    {A B : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))}
    (φ : A ⟶ B) (α : Pic(hX, B) ⟶ Pic(hX, A))
    (hα : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) A B φ α) :
    let U : SheafOfModules.{1} (ringCatSheaf R𝒻) ⥤ Sheaf J𝒻 AddCommGrpCat.{1} :=
      SheafOfModules.toSheaf (ringCatSheaf R𝒻)
    let D' := DmStackDualComplex F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)
    let D := D'.obj (op B)
    let Y := D'.obj (op A)
    let q := D'.map φ.op
    let O := U.mapDerivedCategory.obj Y
    let H := DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1
    let η := (U.mapDerivedCategoryCompHomologyFunctorIso 1).inv
    ∀ (hN : IsPicardStackOf (U.mapDerivedCategory.obj D) (Pic(hX, B)))
      (hT : IsPicardStackOf O (Pic(hX, A))) (w : AsSmall.{1} F.CoGrothendieck)
      (m : ((DerivedCategory.homologyFunctor _ 1).obj Y).val.obj (op w))
      (z : (Pic(hX, B)).CoGrothendieck),
      (∃ ρ : z.base ≅ w, picardPointClass _ hT ((Pseudofunctor.CoGrothendieck.map α).obj z) =
        (H.obj O).obj.map ρ.hom.op ((η.app Y).hom.app (op w) m)) ↔
      ∃ (ρ : z.base ≅ w) (u : ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf R𝒻)) 1).obj D).val.obj (op w)),
        picardPointClass _ hN z = (H.obj (U.mapDerivedCategory.obj D)).obj.map ρ.hom.op
          ((η.app D).hom.app (op w) u) ∧
        ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf R𝒻)) 1).map q).val.app (op w) u = m := by
    intro U D' D Y q O H η hN hT w m z
    have eq : picardPointClass _ hT ((Pseudofunctor.CoGrothendieck.map α).obj z) =
        (H.map (U.mapDerivedCategory.map q)).hom.app (op z.base) (picardPointClass _ hN z) := by
      obtain ⟨maps, chain, ha, hmap⟩ := (isDerivedDualPicardMap_iff F hF hStk site
        hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) φ α).mp hα
      rw [picardPointClass_eq, picardPointClass_eq]
      refine derivedPicardStackClass_map (maps := @maps) (chain := @chain)
        (P := U.mapDerivedCategory.obj D) (P' := O) (Pic := Pic(hX, B)) (Pic' := Pic(hX, A)) ha (U.mapDerivedCategory.map q)
        ((isPicardStackOf_iff _ _).mp hN) ((isPicardStackOf_iff _ _).mp hT) α ?_ z.base z.fiber
      set_option backward.isDefEq.respectTransparency true in
        with_reducible exact hmap
    rw [eq]
    refine markedPicardRange (A := ((DerivedCategory.homologyFunctor _ 1).obj D).val.obj (op w)) (B := ((DerivedCategory.homologyFunctor _ 1).obj Y).val.obj (op w)) _ _ (H.map (U.mapDerivedCategory.map q)).hom _
      (fun u => (η.app D).hom.app (op w) u) (fun u => (η.app Y).hom.app (op w) u)
      (ConcreteCategory.bijective_of_isIso ((η.app D).hom.app (op w))).surjective
      (ConcreteCategory.bijective_of_isIso ((η.app Y).hom.app (op w))).injective
      (fun u => ((DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf R𝒻)) 1).map q).val.app (op w) u) ?_ m
    intro u
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg (fun k => k.hom) (η.naturality q).symm) (op w)) u

end HodgeAtoms.Stack

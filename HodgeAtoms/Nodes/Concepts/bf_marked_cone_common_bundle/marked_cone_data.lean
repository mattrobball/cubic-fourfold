module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map.api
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

variable {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B)
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (a : SmoothAtlas B.toSchPseudofunctor) (A : RelativeDmCotangentPresentation p)

set_option backward.isDefEq.respectTransparency false in
theorem markedConeData
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))}
    (φ : K ⟶ A.cotangentObject hX hB)
    (extra : (Ecal : StackInGroupoids.{0}) →
          PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal →
          (Ecal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, K)).CoGrothendieck) → Prop)
    (Rz : RealizesObstructionTheoryConeEmbedding.{0, 0} hB F hF hStk site p hX a A K φ extra) :
    ∃ (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
      (localInclusions : RelativeConeLocalInclusions chartModel)
      (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
      (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB)))
      (C : StackInGroupoids.{0}) (πC : StackInGroupoids.Hom C Xₛ) (ι : StackInGroupoids.Hom C chartModel.normal)
      (actC : HodgeAtoms.Cones.PointedContractingA1Action Xₛ C πC (StackOver.ofSlice F hF hStk).toBase)
      (normalComparison : chartModel.normal.toSchPseudofunctor.CoGrothendieck ≌
        (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
      (Ecal : StackInGroupoids.{0}) (image : PresentationCompatibleClosedSubconeStack (StackOver.ofSlice F hF hStk) Ecal)
      (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (Pic(hX, K)).CoGrothendieck)
      (picardMap : Pic(hX, (A.cotangentObject hX hB)) ⟶ Pic(hX, K))
      (d : StackInGroupoids.Hom chartModel.normal Ecal)
      (e : Bicategory.Equivalence C.toSchPseudofunctor image.subcone.toStack.toSchPseudofunctor),
      IsChosenRepresentativeMap F hF hStk site hX (A.cotangentObject hX hB) Krep representativeMap ∧
      realizesIntrinsicConeDescent.{0, 0} chartModel localInclusions πC ι actC ∧
      (∀ chart : RelativeConeEmbeddingChart p, RealizesConeChartPicardComparison hB F hF hStk site p hX a A chartModel
        chart Krep representativeMap normalComparison.functor) ∧
      Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, K)) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map image.p ⋙ sliceExtensionTotalComparison F) ∧
      IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) K _ φ picardMap ∧
      Nonempty (normalComparison.functor ⋙ Pseudofunctor.CoGrothendieck.map picardMap ≅
        Pseudofunctor.CoGrothendieck.map d ⋙ model.functor) ∧
      Nonempty ((d ≫ image.p : chartModel.normal.toSchPseudofunctor ⟶ (Xₛ).toSchPseudofunctor) ≅ chartModel.projection) ∧
      Nonempty ((e.hom ≫ (ClosedSubstack.inclusionOver ⟨Ecal, image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩
        image.subcone).left : C.toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor) ≅ ι ≫ d) ∧
      IsClosedImmersion ι ∧
      Nonempty (normalComparison.functor ⋙ Pseudofunctor.CoGrothendieck.forget (Pic(hX, (A.cotangentObject hX hB))) ⋙ AsSmall.down ≅
        Pseudofunctor.CoGrothendieck.map chartModel.projection ⋙ sliceExtensionTotalComparison F) ∧
      extra Ecal image model := by
  obtain ⟨Krep, eK, KrepE, eKE, maps, chain, hcan, hassign, representativeMap, coneWithAction,
    localData, ambientEq, modelN, Ecal, image, model, picardMap, dualMap, e, h₁, h₂, h₃, h₄, h₅, h₆, hE, h₈,
    h₉, hm, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₈, hextra⟩ := Rz
  have hr : IsChosenRepresentativeMap F hF hStk site hX (A.cotangentObject hX hB) Krep representativeMap := by
    rw [isChosenRepresentativeMap_iff]
    refine ⟨eK, _, _, @maps, @chain, hcan, hassign, ?_⟩
    -- Keep the two transition functors opaque while matching the same assignment.
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact h₁
  clear h₁ h₂ h₆ hE h₁₃ h₁₄ h₁₇ h₁₈
  obtain ⟨⟨amb, πamb, cmpAmb, C, πC, inc, hinc⟩, act⟩ := coneWithAction
  obtain ⟨chartModel, incl⟩ := localData
  change amb = chartModel.normal at ambientEq
  subst ambientEq
  have h₃' : πamb = chartModel.projection := h₃
  have h₄' : modelN.functor = cmpAmb := h₄
  refine ⟨chartModel, incl, Krep, representativeMap, C, πC, inc, act, modelN, Ecal, image, model, picardMap, dualMap, e,
    hr, h₈, ?_, hm, h₁₁, ?_, ?_, h₁₆, hinc, ?_, hextra⟩
  · rw [h₄']
    exact h₉
  · rw [h₄']
    exact h₁₂
  · exact h₁₅.map fun eq => eq ≪≫ eqToIso h₃'
  · rw [← h₃']
    exact h₅

end HodgeAtoms.Stack

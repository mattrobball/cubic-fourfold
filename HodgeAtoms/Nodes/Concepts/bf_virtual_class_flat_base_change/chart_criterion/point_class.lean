module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.section_value_at_cone_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_section_class
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.quotient_object_class.derived_class_maps.is_picard_stack_of
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.point_criterion

public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory MonoidalClosed
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage DerivedCategory.Q cochainDoubleFunctor instCategoryDerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks CategoryTheory.uliftCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

section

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
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))
set_option quotPrecheck false in
local notation "Xₛ" => (StackOver.ofSlice F hF hStk).X
set_option quotPrecheck false in
local notation "Rₑ" => structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
set_option quotPrecheck false in
local notation "R𝒻" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site
set_option quotPrecheck false in
local notation "J𝒻" => (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
  (StackBigFlatSite.siteTopology site)
set_option quotPrecheck false in
local notation "bC" => sliceExtensionTotalComparison F ⋙ (AsSmall.up : _ ⥤ AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
set_option quotPrecheck false in
local notation "et(" N ")" => (SheafOfModules.restrictScalars (structureSheafComparison (StackOver.ofSlice F hF hStk).X).hom).obj
  (stackFiniteLocallyFree_toEtale N)

variable [GrothendieckTopology.HasSheafCompose J𝒻(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
  [HasSheafify J𝒻(F, site) AddCommGrpCat.{1}] [GrothendieckTopology.WEqualsLocallyBijective J𝒻(F, site) AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R𝒻(site)))]
  [HasDerivedCategory.{1} (Sheaf J𝒻(F, site) AddCommGrpCat.{1})]

set_option quotPrecheck false in
local notation "Pic(" h ", " E ")" => dmStackDualPicard F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h) E

set_option quotPrecheck false in
local notation "dual(" h ", " E ")" => (SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapDerivedCategory.obj
  ((DmStackDualComplex F hF hStk site h (bigFlatToSmallEtaleRingedTopos F hF hStk site h)
    (HodgeAtoms.derivedSheafMonoidalClosedData R𝒻)).obj (op E))

variable {B : StackInGroupoids.{0}} (hB : IsAlgebraicStack B) (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X B)
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) (a : SmoothAtlas B.toSchPseudofunctor) (A : RelativeDmCotangentPresentation p)


set_option backward.isDefEq.respectTransparency false in
/-- The class of the Picard image of a point of the total space of the dual of the conormal module of a chart with a
conormal frame is the class of the negative frame sum. -/
theorem chart_picardPointClass_of_point
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf Rₑ))} (P : GlobalTwoTermPresentation Xₛ hX K)
    (φ : K ⟶ A.cotangentObject hX hB)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf R𝒻)) ℤ)
    (representativeMap : picardStackOfComplex J𝒻 (((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj Krep) ⟶ Pic(hX, (A.cotangentObject hX hB)))
    (hrepr : IsChosenRepresentativeMap F hF hStk site hX _ Krep representativeMap)
    (normalComparison : chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
      (Pic(hX, (A.cotangentObject hX hB))).CoGrothendieck)
    (chart : RelativeConeEmbeddingChart p)
    (h : RealizesConeChartPicardComparison hB F hF hStk site p hX a A chartModel chart Krep representativeMap normalComparison)
    (picardMap : Pic(hX, (A.cotangentObject hX hB)) ⟶ Pic(hX, K))
    (hpic : IsDerivedDualPicardMap F hF hStk site hX (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) K _ φ picardMap)
    (c : ∀ N : StackFiniteLocallyFreeModule Xₛ,
        N.carrier.val.presheaf ⋙ AddCommGrpCat.uliftFunctor.{1} ≅
          (bC).op ⋙ ((SheafOfModules.toSheaf (ringCatSheaf R𝒻)).obj
              ((Sheaf.modulePullback Rₑ R𝒻 (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)).obj et(N))).obj)
    (hc : IsFlatSectionComparison F hF hStk site hX c)
    {N₀ N₁ : StackFiniteLocallyFreeModule Xₛ} (δ : N₀.carrier ⟶ N₁.carrier)
    (b₀ : et(N₀) ≅ P.zero.dual) (b₁ : et(N₁) ≅ P.neg.dual)
    (hb : (SheafOfModules.restrictScalars (structureSheafComparison Xₛ).hom).map (stackFiniteLocallyFree_toEtaleMap δ) ≫
        b₁.hom = b₀.hom ≫ (MonoidalClosed.pre P.differential).app (SheafOfModules.unit (ringCatSheaf Rₑ)))
    {n : ℕ} (w : letI := chart.isClosedImmersion; Fin n → Γ(chart.i.conormal.obj, ⊤))
    (s : Fin n → N₁.carrier.val.obj (op chart.point))
    (hframe : IsConormalFrame hX hB A P.differential (P.iso.hom ≫ φ) N₁ b₁ chart w s)
    {T' : Scheme.{0}} (u : T' ⟶ chart.U)
    (τ : letI := chart.isClosedImmersion
      Over.mk u ⟶ ((relativeSpecSymmetricAlgebraAddGrp chart.U).obj
        (op (⟨(Scheme.Hom.conormal chart.i).obj, chartModel.conormalQC chart⟩ : QuasicoherentSheaf chart.U))).X)
    (hP : IsPicardStackOf dual(hX, K) Pic(hX, K))
    (O : (Pic(hX, K)).CoGrothendieck)
    (hO : letI := chart.isClosedImmersion
      O = (Pseudofunctor.CoGrothendieck.map picardMap).obj (normalComparison.obj ⟨T',
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection chart.toSource).app ⟨op T'⟩).toFunctor.obj
          (((chartModel.equivariant chart).φ.app ⟨op T'⟩).toFunctor.obj
            (((chartModel.atlas chart).app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (τ.left)))))⟩)) :
    letI := chart.isClosedImmersion
    ∃ κ : O.base ≅ (bC).obj (chart.pointAt u),
      ∀ cl : ((DerivedCategory.homologyFunctor (Sheaf J𝒻 AddCommGrpCat.{1}) 1).obj dual(hX, K)).obj.obj (op O.base),
        IsDualSectionClass F hF hStk site hX P O.base cl (flatDualSection F hF hStk site hX c b₁
          (-(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf (Xₛ).toSchPseudofunctor
          (Xₛ).isGroupoid)).obj.obj (op (chart.pointAt u)) from conePointSectionValue chart.i.conormal (Over.mk u) τ (w k)) •
        (show N₁.carrier.val.obj (op (chart.pointAt u)) from N₁.carrier.val.map (chart.pointAtHom u).op (s k)))) κ.hom) →
        picardPointClass dual(hX, K) hP O = cl := by
  let := chart.isClosedImmersion
  refine (chart_picardPointClass_iff_local_lift_of_point F hF hStk site hB p hX a A P φ chartModel Krep
    representativeMap hrepr normalComparison chart h picardMap hpic c hc δ b₀ b₁ hb w s hframe u τ hP O hO).elim
    fun κ hκ => ⟨κ, fun cl hcl => ?_⟩
  refine (hκ _ cl hcl 0 (sub_self _).symm).mpr ⟨⊤, Scheme.fppfTopology.top_mem _, fun _ f _ => ⟨0, ?_⟩⟩
  exact (map_zero _).trans (map_zero _).symm

end

end HodgeAtoms.Stack

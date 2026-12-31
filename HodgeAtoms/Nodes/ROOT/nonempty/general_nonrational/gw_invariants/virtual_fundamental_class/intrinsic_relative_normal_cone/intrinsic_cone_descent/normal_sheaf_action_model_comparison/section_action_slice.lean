module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation


import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_line_site.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_fibre.point_j_equiv
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

open Pseudofunctor.CoGrothendieck (map)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem normalModuleActionOnSlice {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    {Krep : CochainComplex Modules(FlatRing(site)) ℤ}
    (h : NormalModulePresentationAt F hF hStk site S hS p a hX A shared Krep) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let trunc := (goodTruncationArrow Modules(O)).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let M := (moduleQuotient_linearPicard O trunc.hom).choose
    let e := cotangentBigFlatSiteEquivalence F
    let Fbig := (F.comp catULift.{1}).comp catObjectULift.{2}
    let E := sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ e.inverse
    let P := e.functor.op.toPseudofunctor.comp Q
    let L := (linearPicard_siteEquivalence e
      (cotangentBigFlatSiteEquivalence_inducedTopology F site)
      ⟨_, cotangentBigFlatSiteEquivalence_isSheaf F⟩ O
      (cotangentBigFlatSiteEquivalence_ringIso F site) Q M).choose
    let act := shared.action
    ∃ (m : shared.normal.toSchPseudofunctor.CoGrothendieck ≌ (totalStack (X := Fbig) P).CoGrothendieck)
      (C : IntrinsicConeActionComparisonMaps act L E m),
      intrinsicConeScalarUnitZeroComparison C ∧ intrinsicConeScalarMulComparison C ∧
        let n := m.functor ⋙ totalStackComparison P
        let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
        let Qrep := picardStackOfComplex J additiveK
        let Pflat := dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)
        let sq := (goodTruncationArrowMapIso W Krep).hom
        ∀ (g : (PicardStackDiagram.ofArrow J t).Hom
            (PicardStackDiagram.ofArrow J ((goodTruncationArrow _).obj additiveK))
            (quotientPicardRestriction J _) (quotientPicardRestriction J _))
          (g' : Q ⟶ Qrep) (d : Qrep ⟶ Pflat),
          IsAdditiveQuotientPushforward J sq g → HEq g' g.toStrongTrans →
          ∀ chart, RealizesConeChartPicardComparison hS F hF hStk site p hX a A shared chart
            Krep d (n ⋙ coGrothendieckPrecomp e.functor Q ⋙ map g' ⋙ map d) := by
  have := sliceExtensionTotalComparison_comp_AsSmall_up_isEquivalence F
  have he : (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙
      (cotangentBigFlatSiteEquivalence F).inverse).IsEquivalence :=
    Functor.isEquivalence_trans (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1})
      (cotangentBigFlatSiteEquivalence F).inverse
  have result := @normalModuleAction Base (StackOver.ofSlice F hF hStk).X shared.normal
    (StackOver.ofSlice F hF hStk).toBase shared.projection shared.action
    ((F.comp catULift.{1}).comp catObjectULift.{2}) _ _
    (cotangentBigFlatSiteEquivalence_isSheaf F) _ _ he
    (sliceExtensionTotalComparison_overTests F) _ h.presentation
  exact result

end HodgeAtoms.Stack

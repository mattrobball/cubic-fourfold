module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard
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
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
public structure NormalChartPicardTests {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [HasDerivedCategory.{1} Modules(EtaleRing(F, hF, hStk))]
    [HasDerivedCategory.{1} Modules(FlatRing(site))]
    (S : StackOver Base) (hS : IsAlgebraicStack S.X)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (shared : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (Krep : CochainComplex Modules(FlatRing(site)) ℤ) {D : Type 2} (x : D)
    (c : RelativeConeEmbeddingChart p) : Prop where
  realizes :
    let O := site.structureSheafAsSmall.{0, 1, 1}
    let Fl := SheafOfModules.{1} (ringCatSheaf O)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let trunc := (goodTruncationArrow Fl).obj Krep
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let J := FlatTopology(F, site)
    ∀ [_locAdd : HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})],
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let e := cotangentBigFlatSiteEquivalence F
    let P := e.functor.op.toPseudofunctor.comp Q
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    ∀ m : shared.normal.toSchPseudofunctor.CoGrothendieck ≌
      (totalStack (X := Fbig) P).CoGrothendieck, HEq m x →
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
          RealizesConeChartPicardComparison hS F hF hStk site p hX a A shared c
            Krep d (n ⋙ coGrothendieckPrecomp e.functor Q ⋙ map g' ⋙ map d)

end HodgeAtoms.Stack

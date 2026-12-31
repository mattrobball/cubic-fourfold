module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.chart_choices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.chart_iso
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.is_equivalence

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_tie.api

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

theorem normalChartCancel {A B C D : Type*}
    [Category* A] [Category* B] [Category* C] [Category* D]
    (n : A ⥤ B) (n' : A ⥤ D) (g : B ⥤ C) (d : C ⥤ D) (w : D ⥤ B)
    [w.IsEquivalence] (hn : Nonempty (n' ⋙ w ≅ n))
    (hr : Nonempty (g ⋙ d ⋙ w ≅ 𝟭 B)) : Nonempty (n' ≅ n ⋙ g ⋙ d) := by
  let e := w.asEquivalence
  let i : n' ⋙ w ≅ (n ⋙ g ⋙ d) ⋙ w :=
    hn.some ≪≫ (Functor.rightUnitor n).symm ≪≫ Functor.isoWhiskerLeft n hr.some.symm
  exact ⟨(Functor.rightUnitor _).symm ≪≫ Functor.isoWhiskerLeft n' e.unitIso ≪≫
    Functor.isoWhiskerRight i e.inverse ≪≫
    Functor.isoWhiskerLeft (n ⋙ g ⋙ d) e.unitIso.symm ≪≫ Functor.rightUnitor _⟩

set_option cleanup.letToHave false in

theorem normalChartTransfer {Base : Scheme.{0}}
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
    (Pflat : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (hPflat : Pflat = dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS)) :
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let K := (DmStackDualComplex F hF hStk site hX v
      (HodgeAtoms.derivedSheafMonoidalClosedData O)).obj (op (A.cotangentObject hX hS))
    let Krep := (DerivedCategory.Q (C := Modules(O))).objPreimage K
    let trunc := (goodTruncationArrow Modules(O)).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let Q := abelianQuotientStack J t.left t.right t.hom
    let moduleLinear := (moduleQuotient_linearPicard O trunc.hom).choose
    ∀ (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) Pflat)
    (picardModel : PicardStackMorphism Pflat _
      (fun z => linearFlat.monoidal z.as.unop)
      (fun z => moduleLinear.monoidal z.as.unop)
      (fun z => linearFlat.symmetric z.as.unop)
      (fun z => moduleLinear.symmetric z.as.unop)
      (fun f => linearFlat.restrictionMonoidal f)
      (fun f => moduleLinear.restrictionMonoidal f))
    (hPicEquiv : ∀ z : AsSmall.{1} F.CoGrothendieck,
      (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence),
    ∀ (n : shared.normal.toSchPseudofunctor.CoGrothendieck ⥤ Q.CoGrothendieck)
      (n' : shared.normal.toSchPseudofunctor.CoGrothendieck ⥤ Pflat.CoGrothendieck),
      Nonempty (n' ⋙ map picardModel.toStrongTrans ≅ n) →
      (let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
        let Qrep := picardStackOfComplex J additiveK
        let Pflat := dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)
        let sq := (goodTruncationArrowMapIso W Krep).hom
        ∀ (g : (PicardStackDiagram.ofArrow J t).Hom
            (PicardStackDiagram.ofArrow J ((goodTruncationArrow _).obj additiveK))
            (quotientPicardRestriction J _) (quotientPicardRestriction J _))
          (g' : Q ⟶ Qrep) (d : Qrep ⟶ Pflat),
          IsAdditiveQuotientPushforward J sq g → HEq g' g.toStrongTrans →
          ∀ chart, RealizesConeChartPicardComparison hS F hF hStk site p hX a A shared chart
            Krep d (n ⋙ map g' ⋙ map d)) →
      linearPicardComparisonMatchesDerived F hF hStk site hX v (A.cotangentObject hX hS)
        Pflat hPflat trunc rfl moduleLinear rfl linearFlat picardModel →
      ConeChartPicardClause F hF hStk site S hS p hX a A shared K
        (Eq.mp (congrArg (fun P => shared.normal.toSchPseudofunctor.CoGrothendieck ⥤
          P.CoGrothendieck) hPflat) n') := by
  subst Pflat
  intro O J v K Krep trunc W t Q moduleLinear linearFlat picardModel hPicEquiv n n' hn hc ht
  have : ∀ U : AsSmall.{1} F.CoGrothendieck,
      HasWeakSheafify ((FlatTopology(F, site)).over U) (Type 1) := fun U => inferInstance
  have : ∀ U : AsSmall.{1} F.CoGrothendieck,
      ((FlatTopology(F, site)).over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ _
  have hw := coGrothendieckMap_isEquivalence picardModel.toStrongTrans
    (fun z => hPicEquiv z.as.unop)
  have ht' := linearPicardComparisonMatchesDerived.toTie F hF hStk site hX
    (A.cotangentObject hX hS) linearFlat picardModel ht
  let ab := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
  have h := derivedTie_chartChoices O K picardModel.toStrongTrans ht'
    (coneChartT F hF hStk site) (coneChartTransition F hF hStk site)
    (coneChartRepresentativeIso F hF hStk site K)
    t ((goodTruncationArrow _).obj ab) (goodTruncationArrowMapIso W Krep).hom rfl rfl HEq.rfl
    (by delta coneChartT; rfl) (by delta coneChartTransition; rfl)
    (by delta coneChartRepresentativeIso; rfl)
  refine Exists.elim h fun G h₁ => ?_
  refine Exists.elim h₁ fun chain h₂ => ?_
  refine And.casesOn h₂ fun hG h₃ => ?_
  refine Exists.elim h₃ fun g h₄ => ?_
  refine Exists.elim h₄ fun g' h₅ => ?_
  refine Exists.elim h₅ fun d h₆ => ?_
  refine And.casesOn h₆ fun hg h₇ => ?_
  refine And.casesOn h₇ fun hg' h₈ => ?_
  refine And.casesOn h₈ fun hd hr => ?_
  refine Nonempty.intro ?_
  with_reducible
    refine ConeChartPicardData.mk (G := @G) (chain := @chain) (assignment := hG)
      (representativeMap := d) (heq := hd) (charts := fun chart => ?_)
  · with_reducible have hh := hc g g' d hg hg' chart
    let i := normalChartCancel n n' (map g') (map d) (map picardModel.toStrongTrans) hn hr
    exact RealizesConeChartPicardComparison.ofIso hS F hF hStk site p hX a A shared chart
      Krep d _ n' i.some hh

end HodgeAtoms.Stack

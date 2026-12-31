module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_atlas_chart_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_uniqueness
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.comparesIntrinsicConeScalarAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.hasLinearPicardEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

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

universe u v

structure IntrinsicConeDescentSiteData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T))) : Type _ where
  eSite : ((F.comp (catULift.{1})).comp (catObjectULift.{2})).CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck
  hR : Presheaf.IsSheaf ((Pseudofunctor.CoGrothendieck.forget ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).inducedTopology (Scheme.fppfTopology.over Base))
    ((Pseudofunctor.CoGrothendieck.forget ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).op ⋙ (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj)
  rSite : (Pseudofunctor.CoGrothendieck.forget ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).op ⋙ (commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj ≅
    eSite.functor.op ⋙ (FlatRing(site)).obj
  hSite : eSite.functor.inducedTopology
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology) =
    (Pseudofunctor.CoGrothendieck.forget ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).inducedTopology (Scheme.fppfTopology.over Base)
  forgetEq : eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F =
    Pseudofunctor.CoGrothendieck.forget ((F.comp (catULift.{1})).comp (catObjectULift.{2}))

structure IntrinsicConeDescentLinearData {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (siteData : IntrinsicConeDescentSiteData F hF hStk site) : Type _ where
  linearFlat : StructureSheafLinearPicardStack
    ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
    (FlatRing(site))
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS))
  hasDerived : hasDerivedLinearPicardEquivalence F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS)) rfl
    ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData
            (site.structureSheafAsSmall.{0, 1, 1}))).obj
          (op (A.cotangentObject hX hS))))) rfl
    ((moduleQuotient_linearPicard (FlatRing(site))
      ((goodTruncationArrow Modules(FlatRing(site))).obj
        ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
          ((DmStackDualComplex F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (HodgeAtoms.derivedSheafMonoidalClosedData
              (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hX hS))))).hom).choose) rfl linearFlat

structure IntrinsicConeDescentPicardData {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (siteData : IntrinsicConeDescentSiteData F hF hStk site)
    (linearData : IntrinsicConeDescentLinearData F hF hStk site S hS p hX A siteData) : Type _ where
  linearPicard : StructureSheafLinearPicardStack
    ((Pseudofunctor.CoGrothendieck.forget
      ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).inducedTopology
        (Scheme.fppfTopology.over Base))
    ⟨(Pseudofunctor.CoGrothendieck.forget
        ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).op ⋙
        (commRingSheafUniverseLift.{1, 0, 0, 1}
          (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj, siteData.hR⟩
    (siteData.eSite.functor.op.toPseudofunctor.comp
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)))
  linearPicardEq : linearPicard =
    (linearPicard_siteEquivalence siteData.eSite siteData.hSite ⟨_, siteData.hR⟩ (FlatRing(site)) siteData.rSite
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)) linearData.linearFlat).choose

structure IntrinsicConeDescentReindexData {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (siteData : IntrinsicConeDescentSiteData F hF hStk site)
    (linearData : IntrinsicConeDescentLinearData F hF hStk site S hS p hX A siteData)
    (linearPicard : StructureSheafLinearPicardStack
      ((Pseudofunctor.CoGrothendieck.forget
        ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).inducedTopology
          (Scheme.fppfTopology.over Base))
      ⟨(Pseudofunctor.CoGrothendieck.forget
          ((F.comp (catULift.{1})).comp (catObjectULift.{2}))).op ⋙
          (commRingSheafUniverseLift.{1, 0, 0, 1}
            (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj, siteData.hR⟩
      (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS)))) : Type _ where
  reindexTotal : Pseudofunctor.CoGrothendieck
      (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS))) ≌
    Pseudofunctor.CoGrothendieck
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS))
  reindexFunctor : reindexTotal.functor =
    coGrothendieckPrecomp siteData.eSite.functor
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS))
  zeroEq : scalarZeroSection linearPicard ≫
      totalStackProj (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS))) = 𝟙 (((F.comp (catULift.{1})).comp (catObjectULift.{2})))
  scalarEq : (scalarInducedTotalStackAffineLineAction linearPicard).1 ≫
      totalStackProj (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS))) =
    TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd ((commRingSheafUniverseLift.{1, 0, 0, 1} (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj) (((F.comp (catULift.{1})).comp (catObjectULift.{2}))))
      (totalStackProj (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS)))) ≫
      totalStackProj (siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS)))
  stackEq : (totalStack (siteData.eSite.functor.op.toPseudofunctor.comp
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)))).IsStack (Scheme.fppfTopology.over Base)

structure IntrinsicConeDescentSetupData {Base : Scheme.{0}}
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
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p) : Type _ where
  siteData : IntrinsicConeDescentSiteData F hF hStk site
  linear : IntrinsicConeDescentLinearData F hF hStk site S hS p hX A siteData
  picard : IntrinsicConeDescentPicardData F hF hStk site S hS p hX A siteData linear
  reindex : IntrinsicConeDescentReindexData F hF hStk site S hS p hX A siteData linear picard.linearPicard

structure IntrinsicConeDescentConeWitnessData {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)  : Type _ where
  coneWithAction : (Σ cone : RelativeClosedImmersionPackage
      (StackOver.ofSlice F hF hStk).X
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)).CoGrothendieck,
    HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
      cone.cone cone.coneProjection (StackOver.ofSlice F hF hStk).toBase)
  localData : (Σ chartModel : CotangentNormalSheafCharts p
      (StackOver.ofSlice F hF hStk).toBase, RelativeConeLocalInclusions chartModel)

structure IntrinsicConeDescentConeEqData {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (witness : IntrinsicConeDescentConeWitnessData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A) : Type _ where
  canonical : RelativeConeChartsCanonical S p witness.localData.1 witness.localData.2 hS a
  ambientEq : witness.coneWithAction.1.ambient = witness.localData.1.normal
  ambientProjectionEq : (ambientEq ▸ witness.coneWithAction.1.ambientProjection :
      StackInGroupoids.Hom witness.localData.1.normal (StackOver.ofSlice F hF hStk).X) =
    witness.localData.1.projection

structure IntrinsicConeDescentModelData {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (setup : IntrinsicConeDescentSetupData F hF hStk site S hS p hX A)
    (coneWitness : IntrinsicConeDescentConeWitnessData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A)
    (coneEq : IntrinsicConeDescentConeEqData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A coneWitness) : Type _ where
  model : coneWitness.localData.1.normal.toSchPseudofunctor.CoGrothendieck ≌
    (totalStack (setup.siteData.eSite.functor.op.toPseudofunctor.comp
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
        (A.cotangentObject hX hS)))).CoGrothendieck
  ambientComparisonEq : (coneEq.ambientEq ▸ coneWitness.coneWithAction.1.ambientComparison :
      coneWitness.localData.1.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS)).CoGrothendieck) =
    model.functor ⋙ totalStackComparison (X := ((F.comp (catULift.{1})).comp (catObjectULift.{2})))
      (setup.siteData.eSite.functor.op.toPseudofunctor.comp
        (dmStackDualPicard F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (A.cotangentObject hX hS))) ⋙ setup.reindex.reindexTotal.functor
  projectionIso : Nonempty (model.functor ⋙
      Pseudofunctor.CoGrothendieck.map
        (totalStackProj (setup.siteData.eSite.functor.op.toPseudofunctor.comp
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS)))) ⋙
      setup.siteData.eSite.functor ⋙ AsSmall.down ≅
    Pseudofunctor.CoGrothendieck.map coneWitness.localData.1.projection ⋙
      sliceExtensionTotalComparison F)
  isAlgN : IsAlgebraicStack coneWitness.localData.1.normal
  scalarComparison : comparesIntrinsicConeScalarAction coneWitness.localData.1.action setup.picard.linearPicard
    (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ setup.siteData.eSite.inverse) model

structure IntrinsicConeDescentRealizationData.{u₁, u₂} {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (coneWitness : IntrinsicConeDescentConeWitnessData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A)
    (coneEq : IntrinsicConeDescentConeEqData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A coneWitness) : Type _ where
  realizes : realizesIntrinsicConeDescent.{u₁, u₂} coneWitness.localData.1 coneWitness.localData.2
    coneWitness.coneWithAction.1.coneProjection (coneEq.ambientEq ▸ coneWitness.coneWithAction.1.inclusion)
    coneWitness.coneWithAction.2
  chartClause : ConeChartPicardClause F hF hStk site S hS p hX a A coneWitness.localData.1
    ((DmStackDualComplex F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (HodgeAtoms.derivedSheafMonoidalClosedData
        (site.structureSheafAsSmall.{0, 1, 1}))).obj
      (op (A.cotangentObject hX hS)))
    (coneEq.ambientEq ▸ coneWitness.coneWithAction.1.ambientComparison)

structure IntrinsicConeDescentData.{u₁, u₂} {Base : Scheme.{0}}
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
    (S : StackOver Base) (hS : IsAlgebraicStack S.X) (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : p ≫ S.toBase ≅ (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p) (R : SpaceRep c.toSource t) (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p) : Type _ where
  setup : IntrinsicConeDescentSetupData F hF hStk site S hS p hX A
  coneWitness : IntrinsicConeDescentConeWitnessData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A
  coneEq : IntrinsicConeDescentConeEqData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A coneWitness
  model : IntrinsicConeDescentModelData F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A setup coneWitness coneEq
  realization : IntrinsicConeDescentRealizationData.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A coneWitness coneEq

end HodgeAtoms.Stack

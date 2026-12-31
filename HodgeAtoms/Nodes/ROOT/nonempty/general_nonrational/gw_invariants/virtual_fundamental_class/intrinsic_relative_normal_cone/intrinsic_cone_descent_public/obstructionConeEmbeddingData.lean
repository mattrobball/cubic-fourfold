module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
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

section ObstructionTargetSetup

variable {Base : Scheme.{0}}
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
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
  (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)

/-- The algebraic total-stack existence theorem for the derived dual of `E`, stated
without local definitions in its type. -/
noncomputable def obstructionTargetAlgebraic :=
  perfectDualPicardAlgebraicTotal F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
    (HodgeAtoms.Stack.isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos
      F hF hStk site hX) E hE

/-- The underlying groupoid-valued fppf stack of the algebraic total-stack model. -/
noncomputable def obstructionTargetG :
    Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1} :=
  (obstructionTargetAlgebraic F hF hStk site hX E hE).choose

/-- Groupoid-valuedness of `obstructionTargetG`. -/
noncomputable def obstructionTargetHGroupoid :
    ∀ U : (Over Base)ᵒᵖ, IsGroupoid ((obstructionTargetG F hF hStk site hX E hE).obj ⟨U⟩) :=
  (obstructionTargetAlgebraic F hF hStk site hX E hE).choose_spec.choose

/-- The stack property of `obstructionTargetG`. -/
noncomputable def obstructionTargetHStack :
    (obstructionTargetG F hF hStk site hX E hE).IsStack (Scheme.fppfTopology.over Base) :=
  (obstructionTargetAlgebraic F hF hStk site hX E hE).choose_spec.choose_spec.choose

/-- The slice stack associated to the algebraic target model. This is an abbreviation for
the chosen slice stack so that its type reduces definitionally to `StackOver.ofSlice`. -/
noncomputable abbrev obstructionTargetStack : StackOver Base :=
  StackOver.ofSlice (obstructionTargetG F hF hStk site hX E hE)
    (obstructionTargetHGroupoid F hF hStk site hX E hE)
    (obstructionTargetHStack F hF hStk site hX E hE)

/-- The underlying stack in groupoids of `obstructionTargetStack`. This is an abbreviation
so that its underlying pseudofunctor reduces definitionally to `sliceExtension`. -/
noncomputable abbrev obstructionTargetEcal : StackInGroupoids.{0} :=
  (obstructionTargetStack F hF hStk site hX E hE).X

/-- The equivalence from the algebraic target model to the derived-dual Picard stack. -/
noncomputable def obstructionTargetModel :
    (obstructionTargetG F hF hStk site hX E hE).CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck :=
  (obstructionTargetAlgebraic F hF hStk site hX E hE).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- Algebraicity of `obstructionTargetEcal`. -/
noncomputable def obstructionTargetIsAlg :
    IsAlgebraicStack (obstructionTargetEcal F hF hStk site hX E hE) :=
  (obstructionTargetAlgebraic F hF hStk site hX E hE).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2

end ObstructionTargetSetup

/-- The compact data of the derived-dual map from the descended cone to the algebraic
target model.  It packages the conclusion of `obstructionTheoryConeEmbeddingMapData` so
callers work by projections instead of unfolding a long existential. -/
structure ObstructionTheoryConeEmbeddingMapCore.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A) : Type _ where
  model : (obstructionTargetEcal F hF hStk site hX E hE).toSchPseudofunctor.CoGrothendieck ≌
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck
  picardMap : dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS) ⟶
    dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E
  dualMap : StackInGroupoids.Hom descent.coneWitness.coneWithAction.1.ambient
    (obstructionTargetEcal F hF hStk site hX E hE)
  π : (obstructionTargetEcal F hF hStk site hX E hE).toSchPseudofunctor ⟶
    (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
  action : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
    (obstructionTargetEcal F hF hStk site hX E hE) π
    (StackOver.ofSlice F hF hStk).toBase
  embedding : HodgeAtoms.Cones.EquivariantMorphism descent.coneWitness.coneWithAction.2 action
  modelEq : model.functor =
    sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
      (obstructionTargetModel F hF hStk site hX E hE).functor
  derived : IsDerivedDualPicardMap F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E
    (A.cotangentObject hX hS) φ picardMap
  ambientSquare : Nonempty (descent.coneWitness.coneWithAction.1.ambientComparison ⋙
      Pseudofunctor.CoGrothendieck.map picardMap ≅
    Pseudofunctor.CoGrothendieck.map dualMap ⋙
      (sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
        (obstructionTargetModel F hF hStk site hX E hE).functor))
  embeddingEq : embedding.φ =
    Pseudofunctor.StrongTrans.vcomp descent.coneWitness.coneWithAction.1.inclusion dualMap
  closed : Stack.IsClosedImmersion (X := descent.coneWitness.coneWithAction.1.cone)
    (Y := obstructionTargetEcal F hF hStk site hX E hE)
    (Pseudofunctor.StrongTrans.vcomp descent.coneWitness.coneWithAction.1.inclusion dualMap)
  projectionIso : Nonempty (dualMap ≫ π ≅ descent.coneWitness.coneWithAction.1.ambientProjection)
  scalarComp : ComparesDerivedPicardScalarAction F hF hStk site
    ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData
            (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E))))
    (V := obstructionTargetEcal F hF hStk site hX E hE) (π := π) action
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E)
    (dmStackDualPicardZero F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) model

structure ObstructionTheoryConeEmbeddingMapOver.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A)
    (core : ObstructionTheoryConeEmbeddingMapCore.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descent) : Type _ where
  ambientOverEq :
    (⟨descent.coneWitness.coneWithAction.1.ambient, descent.coneWitness.coneWithAction.1.ambientProjection⟩ :
      Σ V : StackInGroupoids.{0}, StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X) =
    ⟨descent.coneWitness.localData.1.normal,
      descent.coneWitness.localData.1.projection⟩
  ambientAction : HodgeAtoms.Cones.PointedContractingA1Action
    (StackOver.ofSlice F hF hStk).X descent.coneWitness.coneWithAction.1.ambient
    descent.coneWitness.coneWithAction.1.ambientProjection (StackOver.ofSlice F hF hStk).toBase :=
    cast (congrArg (fun V =>
      HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        V.1 V.2 (StackOver.ofSlice F hF hStk).toBase) ambientOverEq.symm)
      descent.coneWitness.localData.1.action
  ambientMap : HodgeAtoms.Cones.EquivariantMorphism ambientAction core.action
  ambientMapEq : ambientMap.φ = core.dualMap

structure ObstructionTheoryConeEmbeddingMapData.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A)  : Type _ where
  core : ObstructionTheoryConeEmbeddingMapCore.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descent
  over : ObstructionTheoryConeEmbeddingMapOver.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descent core

/-- The compact data of the closed-subcone embedding of the obstruction-theory cone in
the algebraic target model. -/
structure ObstructionTheoryConeEmbeddingImageCore.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descentData : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A)
    (mapData : ObstructionTheoryConeEmbeddingMapData.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descentData) : Type _ where
  image : PresentationCompatibleClosedSubconeStack
    (StackOver.ofSlice F hF hStk) (obstructionTargetEcal F hF hStk site hX E hE)
  e : Bicategory.Equivalence descentData.coneWitness.coneWithAction.1.cone.toSchPseudofunctor
    image.subcone.toStack.toSchPseudofunctor
  embeddingImage : ∃ embedding' : HodgeAtoms.Cones.EquivariantMorphism
      descentData.coneWitness.coneWithAction.2 image.contractionAction,
    embedding'.φ = Pseudofunctor.StrongTrans.vcomp
      descentData.coneWitness.coneWithAction.1.inclusion mapData.core.dualMap
  imageProjectionIso : Nonempty
    (mapData.core.dualMap ≫ image.p ≅ descentData.coneWitness.coneWithAction.1.ambientProjection)

structure ObstructionTheoryConeEmbeddingImageAux.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descentData : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A)
    (mapData : ObstructionTheoryConeEmbeddingMapData.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descentData)
    (imageCore : ObstructionTheoryConeEmbeddingImageCore.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint a hX A E hE φ descentData mapData) : Type _ where
  eInclIso : Nonempty (imageCore.e.hom ≫
      (ClosedSubstack.inclusionOver
        (⟨obstructionTargetEcal F hF hStk site hX E hE,
          imageCore.image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩ : StackOver Base)
        imageCore.image.subcone).left ≅
    descentData.coneWitness.coneWithAction.1.inclusion ≫ mapData.core.dualMap)
  eProjIso : Nonempty ((imageCore.e.hom ≫
      (ClosedSubstack.inclusionOver
        (⟨obstructionTargetEcal F hF hStk site hX E hE,
          imageCore.image.p.vcomp (StackOver.ofSlice F hF hStk).toBase⟩ : StackOver Base)
        imageCore.image.subcone).left) ≫ imageCore.image.p ≅
    descentData.coneWitness.coneWithAction.1.coneProjection)
  imageScalarComp : ComparesDerivedPicardScalarAction F hF hStk site
    ((goodTruncationArrow Modules(FlatRing(site))).obj
      ((DerivedCategory.Q (C := Modules(FlatRing(site)))).objPreimage
        ((DmStackDualComplex F hF hStk site hX
          (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
          (HodgeAtoms.derivedSheafMonoidalClosedData
            (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E))))
    (V := obstructionTargetEcal F hF hStk site hX E hE) (π := imageCore.image.p)
    imageCore.image.contractionAction
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E)
    (dmStackDualPicardZero F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) mapData.core.model

structure ObstructionTheoryConeEmbeddingData.{u₁, u₂} {Base : Scheme.{0}}
    (S : StackOver Base)
    (hS : IsAlgebraicStack S.X)
    (smoothS : IsSmoothOver S)
    (finiteS : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S)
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
    (p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor)
    (pOver : @Iso
      ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶
        (schemeStack Base).toSchPseudofunctor)
      inferInstance (p ≫ S.toBase) (StackOver.ofSlice F hF hStk).toBase)
    (relativeDM : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) S.X),
      IsDeligneMumford (twoFibreProductStack p t) ∧
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      ⟨(StackOver.ofSlice F hF hStk).X, Pseudofunctor.StrongTrans.vcomp p S.toBase⟩)
    (joint : ∀ (T : Scheme.{0})
      (t : StackInGroupoids.Hom (schemeStack T) (StackOver.ofSlice F hF hStk).X) (x : T),
      ∃ (c : RelativeConeEmbeddingChart p)
        (R : SpaceRep c.toSource t)
        (y : Points R.space),
        Points.map R.toBase y = schemePoint T x)
    (a : SmoothAtlas S.X.toSchPseudofunctor)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (A : RelativeDmCotangentPresentation p)
    (E : DerivedCategory.{1} Modules(EtaleRing(F, hF, hStk)))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descentChoice : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A)  : Type _ where
  descentData : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS p pOver relativeDM finiteX joint a hX A
  descentDataEq : descentData = descentChoice
  mapData : ObstructionTheoryConeEmbeddingMapData.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint hX a A E hE φ descentData
  imageCore : ObstructionTheoryConeEmbeddingImageCore.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint a hX A E hE φ descentData mapData
  imageAux : ObstructionTheoryConeEmbeddingImageAux.{u₁, u₂} S hS smoothS finiteS F hF hStk site p pOver relativeDM finiteX joint a hX A E hE φ descentData mapData imageCore


end HodgeAtoms.Stack

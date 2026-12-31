module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.obstructionConeEmbeddingData
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.realizesIntrinsicConeDescent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.derived_dual_linear_picard_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent_public.intrinsicConeDescentAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_derived_extension
public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp
public import Mathlib.Analysis.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.linear_dual_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_action_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.ambient_equivariant_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.target_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map.exists_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "Modules(" R ")" => SheafOfModules.{1} (ringCatSheaf R)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- The dual of any map from a perfect complex to the cotangent object induces an
equivariant map on the normal sheaf, prior to restricting to the intrinsic cone. -/
theorem obstructionAmbientMap.{u₁, u₂}
    {Base : Scheme.{0}}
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
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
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
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    (hE : PerfectAmplitudeComplex (StackOver.ofSlice F hF hStk).X hX E)
    (φ : E ⟶ A.cotangentObject hX hS)
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A)
    (ambientOverEq : (⟨descent.coneWitness.coneWithAction.1.ambient, descent.coneWitness.coneWithAction.1.ambientProjection⟩ :
      Σ V : StackInGroupoids.{0}, StackInGroupoids.Hom V (StackOver.ofSlice F hF hStk).X) =
    ⟨descent.coneWitness.localData.1.normal,
      descent.coneWitness.localData.1.projection⟩) :
    let ambientAction := cast (congrArg (fun V =>
      HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
        V.1 V.2 (StackOver.ofSlice F hF hStk).toBase) ambientOverEq.symm)
      descent.coneWitness.localData.1.action
    ∃ (model : (obstructionTargetEcal F hF hStk site hX E hE).toSchPseudofunctor.CoGrothendieck ≌
    (dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E).CoGrothendieck)
      (picardMap : dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (A.cotangentObject hX hS) ⟶
    dmStackDualPicard F hF hStk site hX
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E)
      (π : (obstructionTargetEcal F hF hStk site hX E hE).toSchPseudofunctor ⟶
    (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (action : HodgeAtoms.Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X
    (obstructionTargetEcal F hF hStk site hX E hE) π
    (StackOver.ofSlice F hF hStk).toBase)
      (m : HodgeAtoms.Cones.EquivariantMorphism ambientAction action),
      (model.functor =
    sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
      (obstructionTargetModel F hF hStk site hX E hE).functor) ∧
      IsDerivedDualPicardMap F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E
    (A.cotangentObject hX hS) φ picardMap ∧
      Nonempty (descent.coneWitness.coneWithAction.1.ambientComparison ⋙
      Pseudofunctor.CoGrothendieck.map picardMap ≅
    Pseudofunctor.CoGrothendieck.map m.φ ⋙
      (sliceExtensionTotalComparison (obstructionTargetG F hF hStk site hX E hE) ⋙
        (obstructionTargetModel F hF hStk site hX E hE).functor)) ∧
      Nonempty (model.functor ⋙ Pseudofunctor.CoGrothendieck.forget
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
      Pseudofunctor.CoGrothendieck.forget (obstructionTargetEcal F hF hStk site hX E hE).toSchPseudofunctor) ∧
      ComparesDerivedPicardScalarAction F hF hStk site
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
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) E) model := by
  obtain ⟨w, π, hw, ⟨j⟩, ht⟩ := obstructionTargetComparison_over F hF hStk site hX E hE
  obtain ⟨α, hα⟩ := exists_isDerivedDualPicardMap F hF hStk site hX
    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) φ
  obtain ⟨L, hz, hl, hd⟩ := derivedDualLinearPicardBridgeWithZero F hF hStk site hX E
  obtain ⟨M, ⟨hM⟩, ⟨eM⟩⟩ := linear_dual_total F hF hStk site hX E _ φ α hα
    descent.setup.linear.linearFlat L descent.setup.linear.hasDerived hd
  obtain ⟨action, hn⟩ := obstructionTargetActionOnSite F hF hStk site descent.setup.siteData
    _ π _ w L j
  obtain ⟨m, ⟨hm⟩⟩ := obstructionAmbientEquivariantLift S hS smoothS finiteS F hF hStk site
    p pOver relativeDM finiteX joint hX a A descent ambientOverEq _ π _ w L action hn M hM
  refine ⟨w, α, π, action, m, hw, hα, ?_, ht, ?_⟩
  · exact ⟨Functor.isoWhiskerLeft descent.coneWitness.coneWithAction.1.ambientComparison eM.symm ≪≫
      hm ≪≫ Functor.isoWhiskerLeft (Pseudofunctor.CoGrothendieck.map m.φ) (eqToIso hw)⟩
  · rw [comparesDerivedPicardScalarAction_iff]
    refine ⟨L, ?_⟩
    rw [comparesDerivedPicardScalarActionWith_iff]
    exact ⟨descent.setup.siteData.eSite, descent.setup.siteData.hR, descent.setup.siteData.rSite,
      descent.setup.siteData.hSite, descent.setup.siteData.forgetEq, hz, hl, hn⟩

end HodgeAtoms

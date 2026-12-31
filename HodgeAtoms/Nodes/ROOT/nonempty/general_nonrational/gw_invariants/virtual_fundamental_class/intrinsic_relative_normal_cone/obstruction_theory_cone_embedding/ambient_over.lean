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
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_precomp.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import Mathlib.Analysis.Complex.Basic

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
/-- The actual comparison of the descended ambient stack is an equivalence over test schemes. -/
theorem intrinsicAmbientComparison_over.{u₁, u₂}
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
    (descent : IntrinsicConeDescentData.{u₁, u₂} F hF hStk site S hS smoothS finiteS
      p pOver relativeDM finiteX joint a hX A) :
    descent.coneWitness.coneWithAction.1.ambientComparison.IsEquivalence ∧
    Nonempty (descent.coneWitness.coneWithAction.1.ambientComparison ⋙ Pseudofunctor.CoGrothendieck.forget
      (dmStackDualPicard F hF hStk site hX
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX) (A.cotangentObject hX hS)) ⋙ AsSmall.down ⋙
      Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
      Pseudofunctor.CoGrothendieck.forget descent.coneWitness.coneWithAction.1.ambient.toSchPseudofunctor) := by
  have hpre :
      coGrothendieckPrecomp descent.setup.siteData.eSite.functor
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS)) ⋙
        Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS)) =
      Pseudofunctor.CoGrothendieck.forget
        (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS))) ⋙
        descent.setup.siteData.eSite.functor :=
    CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ _ => by
      simp [coGrothendieckPrecomp_map]
      show descent.setup.siteData.eSite.functor.map _ =
        CategoryTheory.eqToHom rfl ≫
          descent.setup.siteData.eSite.functor.map _ ≫ CategoryTheory.eqToHom rfl
      simp)
  have hslice :
      sliceExtensionTotalComparison F ⋙
          Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
        Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
    symm
    refine CategoryTheory.Functor.ext (fun x => x.fiber.2.symm) ?_
    intro x y f
    exact (sliceExtensionTotalComparison_map_base_left F f).symm
  have hN_equiv :
      (descent.coneEq.ambientEq ▸
        descent.coneWitness.coneWithAction.1.ambientComparison).IsEquivalence := by
    rw [descent.model.ambientComparisonEq]
    haveI : descent.model.model.functor.IsEquivalence := inferInstance
    haveI :
        (totalStackComparison
          (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
          (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
            (dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS)))).IsEquivalence :=
      totalStackComparison_isEquivalence _
    haveI : descent.setup.reindex.reindexTotal.functor.IsEquivalence := inferInstance
    infer_instance
  have hcomp :
      (descent.coneEq.ambientEq ▸
          descent.coneWitness.coneWithAction.1.ambientComparison) ⋙
        Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS)) =
      descent.model.model.functor ⋙
        Pseudofunctor.CoGrothendieck.map
          (totalStackProj
            (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
              (dmStackDualPicard F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (A.cotangentObject hX hS)))) ⋙
        descent.setup.siteData.eSite.functor := by
    calc
      (descent.coneEq.ambientEq ▸
          descent.coneWitness.coneWithAction.1.ambientComparison) ⋙
        Pseudofunctor.CoGrothendieck.forget
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS))
          = (descent.model.model.functor ⋙
              totalStackComparison
                (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS))) ⋙
              descent.setup.reindex.reindexTotal.functor) ⋙
            Pseudofunctor.CoGrothendieck.forget
              (dmStackDualPicard F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (A.cotangentObject hX hS)) := by
            rw [descent.model.ambientComparisonEq]
      _ = (descent.model.model.functor ⋙
              totalStackComparison
                (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS))) ⋙
              coGrothendieckPrecomp descent.setup.siteData.eSite.functor
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS))) ⋙
            Pseudofunctor.CoGrothendieck.forget
              (dmStackDualPicard F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (A.cotangentObject hX hS)) := by
            rw [descent.setup.reindex.reindexFunctor]
      _ = descent.model.model.functor ⋙
            totalStackComparison
              (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
              (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS))) ⋙
            (coGrothendieckPrecomp descent.setup.siteData.eSite.functor
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS)) ⋙
              Pseudofunctor.CoGrothendieck.forget
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS))) := rfl
      _ = descent.model.model.functor ⋙
            totalStackComparison
              (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
              (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS))) ⋙
            (Pseudofunctor.CoGrothendieck.forget
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS))) ⋙
              descent.setup.siteData.eSite.functor) := by
            rw [hpre]
      _ = descent.model.model.functor ⋙
            (totalStackComparison
              (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
              (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS))) ⋙
              Pseudofunctor.CoGrothendieck.forget
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS)))) ⋙
            descent.setup.siteData.eSite.functor := rfl
      _ = descent.model.model.functor ⋙
            Pseudofunctor.CoGrothendieck.map
              (totalStackProj
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS)))) ⋙
            descent.setup.siteData.eSite.functor := by
            rw [totalStackComparison_over
              (X := (F.comp (catULift.{1})).comp (catObjectULift.{2}))
              (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS)))]
  have hleft :
      (descent.coneEq.ambientEq ▸
          descent.coneWitness.coneWithAction.1.ambientComparison) ⋙
          Pseudofunctor.CoGrothendieck.forget
            (dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS)) ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
        descent.model.model.functor ⋙
          Pseudofunctor.CoGrothendieck.map
            (totalStackProj
              (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                (dmStackDualPicard F hF hStk site hX
                  (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                  (A.cotangentObject hX hS)))) ⋙
          descent.setup.siteData.eSite.functor ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base := by
    simpa only [Functor.assoc] using
      congrArg (fun K => K ⋙
        (AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base)) hcomp
  have hright :
      Pseudofunctor.CoGrothendieck.map
          descent.coneWitness.localData.1.projection ⋙
        sliceExtensionTotalComparison F ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base =
      Pseudofunctor.CoGrothendieck.forget
        descent.coneWitness.localData.1.normal.toSchPseudofunctor := by
    calc
      Pseudofunctor.CoGrothendieck.map
          descent.coneWitness.localData.1.projection ⋙
        sliceExtensionTotalComparison F ⋙
        Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base
          = Pseudofunctor.CoGrothendieck.map
              descent.coneWitness.localData.1.projection ⋙
              (sliceExtensionTotalComparison F ⋙
                Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) := rfl
      _ = Pseudofunctor.CoGrothendieck.map
              descent.coneWitness.localData.1.projection ⋙
              Pseudofunctor.CoGrothendieck.forget (sliceExtension F) := by
            exact congrArg
              (fun K => Pseudofunctor.CoGrothendieck.map
                descent.coneWitness.localData.1.projection ⋙ K) hslice
      _ = Pseudofunctor.CoGrothendieck.forget
              descent.coneWitness.localData.1.normal.toSchPseudofunctor :=
            Pseudofunctor.CoGrothendieck.map_comp_forget
              descent.coneWitness.localData.1.projection
  have hN_iso :
      Nonempty ((descent.coneEq.ambientEq ▸
          descent.coneWitness.coneWithAction.1.ambientComparison) ⋙
          Pseudofunctor.CoGrothendieck.forget
            (dmStackDualPicard F hF hStk site hX
              (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
              (A.cotangentObject hX hS)) ⋙ AsSmall.down ⋙
          Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
        Pseudofunctor.CoGrothendieck.forget
          descent.coneWitness.localData.1.normal.toSchPseudofunctor) := by
    obtain ⟨hiso⟩ := descent.model.projectionIso
    have hisoW :
        (descent.model.model.functor ⋙
            Pseudofunctor.CoGrothendieck.map
              (totalStackProj
                (descent.setup.siteData.eSite.functor.op.toPseudofunctor.comp
                  (dmStackDualPicard F hF hStk site hX
                    (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                    (A.cotangentObject hX hS)))) ⋙
            descent.setup.siteData.eSite.functor ⋙ AsSmall.down) ⋙
          (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) ≅
        (Pseudofunctor.CoGrothendieck.map
            descent.coneWitness.localData.1.projection ⋙
            sliceExtensionTotalComparison F) ⋙
          (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base) :=
      NatIso.hcomp hiso
        (Iso.refl (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base))
    exact ⟨eqToIso hleft ≪≫ hisoW ≪≫ eqToIso hright⟩
  have transport :
      ∀ {V W : StackInGroupoids.{0}}
        (e : V = W)
        (f : V.toSchPseudofunctor.CoGrothendieck ⥤
          (dmStackDualPicard F hF hStk site hX
            (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
            (A.cotangentObject hX hS)).CoGrothendieck),
        (e ▸ f).IsEquivalence →
        Nonempty ((e ▸ f) ⋙
            Pseudofunctor.CoGrothendieck.forget
              (dmStackDualPicard F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (A.cotangentObject hX hS)) ⋙ AsSmall.down ⋙
            Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
          Pseudofunctor.CoGrothendieck.forget W.toSchPseudofunctor) →
        f.IsEquivalence ∧
        Nonempty (f ⋙
            Pseudofunctor.CoGrothendieck.forget
              (dmStackDualPicard F hF hStk site hX
                (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
                (A.cotangentObject hX hS)) ⋙ AsSmall.down ⋙
            Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget Base ≅
          Pseudofunctor.CoGrothendieck.forget V.toSchPseudofunctor) := by
    intro V W e f h1 h2
    cases e
    exact ⟨h1, h2⟩
  exact transport descent.coneEq.ambientEq
    descent.coneWitness.coneWithAction.1.ambientComparison hN_equiv hN_iso

end HodgeAtoms

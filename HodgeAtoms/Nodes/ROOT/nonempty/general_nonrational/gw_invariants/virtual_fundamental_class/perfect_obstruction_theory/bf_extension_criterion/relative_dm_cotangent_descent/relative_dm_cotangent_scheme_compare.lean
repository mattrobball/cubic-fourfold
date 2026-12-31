module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_augmentation_mate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pullback_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.dmPresentationAugmentationCotangentBaseChange_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme morphism admits a compatible presentation whose descended complex
agrees with its intrinsic cotangent complex on the small étale topoi. -/
@[blueprint "relative_dm_cotangent_scheme_compare"]
theorem relativeDmCotangent_schemeComparison
    {U V : Scheme.{u}} (g : U ⟶ V)
    (hU : IsDeligneMumford (schemeStack U))
    (hV : IsDeligneMumford (schemeStack V))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))] :
    ∃ A : RelativeDmCotangentPresentation (schemeStackMap g),
      Nonempty (A.cotangentObject hU hV.isAlgebraicStack ≅
        dmEtaleCotangentComplex (schemeStackMap g) hU hV) := by
  classical
  obtain ⟨a⟩ := hV.isAlgebraicStack.nonempty_smoothAtlas
  let A := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap g)
    hU hV.isAlgebraicStack a
  refine ⟨A, ?_⟩
  let idT : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := 𝟙 _
  let idT' : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor := 𝟙 _
  let hIdT := stackIdentity_isRepresentable (schemeStack U)
  let hIdT' := stackIdentity_isRepresentable (schemeStack V)
  let η := inducedEtaleRingedToposMorphism (schemeStackMap g) hV hU
  let cell :=
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (schemeStackMap g)).symm
  let d := relativeCechSquareSourceMap hV.isAlgebraicStack hU.isAlgebraicStack
    idT' idT hIdT' hIdT (schemeStackMap g) (schemeStackMap g) cell
    A.base A.source A.chartMap A.chartComm
  let φ := SimplicialSpaceEtaleSite.ringedToposMorphism d
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d)
  let ε := relativeCotangentAugmentation hU.isAlgebraicStack idT hIdT A.source hU
  let ε' := relativeCotangentAugmentation hV.isAlgebraicStack idT' hIdT' A.base hV
  let diagram := strictifyRepresentedDiagram
    (relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u}) idT A.source.map)
    (fun n => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idT hIdT A.source n).1.1)
    (fun n => (relativeCechAlgebraicSpaceModels hU.isAlgebraicStack idT hIdT A.source n).1.2)
  let R := ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf diagram)
  let M := SheafOfModules.{u + 1} R
  letI := derivedSheafLocallySmall R
  letI : HasDerivedCategory.{u + 1} M :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M))
  obtain ⟨qAux, points⟩ := relativeCechSquareSourceMap_hasPoints hV.isAlgebraicStack
    hU.isAlgebraicStack idT' idT hIdT' hIdT (schemeStackMap g) (schemeStackMap g) cell
    A.base A.source A.chartMap A.chartComm
  obtain ⟨δ, hδ⟩ := relativeCechSquareAugmentationComparison_exists hV hU
    hV.isAlgebraicStack hU.isAlgebraicStack idT' idT hIdT' hIdT
    (schemeStackMap g) (schemeStackMap g) cell
    A.base A.source A.chartMap A.chartComm
    points
  let δ' := ringedToposIsoSymm δ
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ ε).derivedAdj
  have hδAlpha : δ'.toGeometricIso.alpha = δ.toGeometricIso.alpha.symm := by
    simpa only [δ'] using ringedToposIsoSymm_alpha δ
  have hbc : IsIso (ringedToposCotangentBaseChange.{u + 1} η φ ε' ε δ') :=
    dmPresentationAugmentationCotangentBaseChange_isIso hU hV (schemeStackMap g)
      A qAux points δ δ' hδAlpha hδ
  have hcounit : IsIso (adj.counit.app (ringedToposCotangentComplex.{u + 1} φ)) :=
    relativeDmCotangentDescent_counit_isIso A hU hV.isAlgebraicStack
  have hrefl : (Sheaf.ringedToposTotalLeftPullback _ _ ε).ReflectsIsomorphisms :=
    relativeDmCotangentPullback_reflectsIsomorphisms hU A.source
  have hm : IsIso (ringedToposCotangentAugmentationMate.{u + 1} η φ ε' ε δ') := by
    let m := ringedToposCotangentAugmentationMate.{u + 1} η φ ε' ε δ'
    have h1 : (adj.homEquiv _ _).symm m =
        ringedToposCotangentBaseChange.{u + 1} η φ ε' ε δ' := by
      show (adj.homEquiv _ _).symm (ringedToposCotangentAugmentationMate.{u + 1} η φ ε' ε δ') = _
      rw [HodgeAtoms.Stack.ringedToposCotangentAugmentationMate_def]
      exact (adj.homEquiv _ _).symm_apply_apply _
    rw [Adjunction.homEquiv_counit] at h1
    -- Keep the concrete derived adjunction folded for the rewrite below:
    -- unfolding it while checking the rewrite motive timed out at whnf.
    clear_value adj
    have h2 : (Sheaf.ringedToposTotalLeftPullback _ _ ε).map m =
        ringedToposCotangentBaseChange.{u + 1} η φ ε' ε δ' ≫
          inv (adj.counit.app (ringedToposCotangentComplex.{u + 1} φ)) := by
      rw [← h1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have : IsIso ((Sheaf.ringedToposTotalLeftPullback _ _ ε).map m) := by
      rw [h2]
      infer_instance
    exact isIso_of_reflects_iso m (Sheaf.ringedToposTotalLeftPullback _ _ ε)
  have e : dmEtaleCotangentComplex (schemeStackMap g) hU hV ≅
      A.cotangentObject hU hV.isAlgebraicStack :=
    @asIso _ _ _ _ (ringedToposCotangentAugmentationMate.{u + 1} η φ ε' ε δ') hm
  exact ⟨e.symm⟩

end HodgeAtoms.Stack

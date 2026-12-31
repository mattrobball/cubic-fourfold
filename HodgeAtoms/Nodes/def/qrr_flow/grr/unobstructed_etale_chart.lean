module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.space_cotangent_homology_lift.restriction_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import Mathlib.Basic.Complex.Basic

public noncomputable section

namespace HodgeAtoms

open Stack CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- Restricting an unobstructed two-term perfect obstruction theory along a representable
étale chart keeps the two ranks and the vanishing of homology in degree -1. -/
theorem qrrUnobstructedEtaleChart {X : StackOver B₀} (hX : IsDeligneMumford X.X)
    (hS : IsAlgebraicStack (schemeStack B₀)) (E : RelativePerfectObstructionTheory X.toBase hX hS)
    (r₁ r₀ : ℕ) (hr : E.HasRanks r₁ r₀) (he : IsZero (E.resolution.homology (-1)))
    (W : Over B₀) (j : StackInGroupoids.Hom (schemeStack W.left) X.X)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (hw : j.vcomp X.toBase = schemeStackMap W.hom) :
    ∃ P : RelativePerfectObstructionTheory (schemeStackMap W.hom)
        (schemeStack_isDeligneMumford W.left) hS,
      P.HasRanks r₁ r₀ ∧ IsZero (P.resolution.homology (-1)) := by
  classical
  let hM : IsDeligneMumford (schemeStack W.left) := schemeStack_isDeligneMumford W.left
  let φ := inducedEtaleRingedToposMorphism j hX hM
  let F := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor) φ
  obtain ⟨hlim, hcolim, -⟩ := etaleModulePullback_exact_and_kInjective j hX hM hj
  haveI : Limits.PreservesFiniteLimits F := hlim
  haveI : Limits.PreservesFiniteColimits F := hcolim
  haveI : F.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  haveI : F.PreservesHomology :=
    ⟨fun {X' Y' f} => inferInstance, fun {X' Y' f} => inferInstance⟩
  let R : CochainComplex (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor))) ℤ :=
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  have hR_ge : R.IsStrictlyGE (-1) := by
    haveI := E.boundedBelow
    infer_instance
  have hR_le : R.IsStrictlyLE 0 := by
    haveI := E.boundedAbove
    infer_instance
  have hR_f1 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor)) (R.X (-1)) := by
    have h := dmModulePullback_preserves_isFiniteLocallyFree j hX hM _
      E.finiteLocallyFreeMinusOne
    rw [dmModulePullback_def] at h
    exact h
  have hR_f0 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor)) (R.X 0) := by
    have h := dmModulePullback_preserves_isFiniteLocallyFree j hX hM _
      E.finiteLocallyFreeZero
    rw [dmModulePullback_def] at h
    exact h
  have hm : IsIso ((Sheaf.ringedToposPullbackCochainComparison _ _ φ).app E.resolution) :=
    isIso_pullbackCochainComparison_of_exact φ E.resolution
  let m : (dmStackDerivedPullback j hX hM).obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj R := by
    rw [dmStackDerivedPullback_eq]
    exact asIso ((Sheaf.ringedToposPullbackCochainComparison _ _ φ).app E.resolution)
  obtain ⟨P, hPres, hrankiff, -⟩ :=
    RelativePerfectObstructionTheory.exists_etaleRestrictionResolution (hM := hM)
      E j hj R hR_ge hR_le hR_f1 hR_f0 m
  have hr1 : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack W.left)).inv).obj (R.X (-1))) r₁ :=
    etaleModuleHasRank_modulePullback hX hM j _ r₁ hr.1
  have hr0 : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack W.left)).inv).obj (R.X 0)) r₀ :=
    etaleModuleHasRank_modulePullback hX hM j _ r₀ hr.2
  have hrP : P.HasRanks r₁ r₀ := (hrankiff r₁ r₀).mp ⟨hr1, hr0⟩
  have hzR : IsZero (R.homology (-1)) := by
    obtain ⟨e⟩ := nonempty_mapHomologicalComplex_homology_iso F E.resolution (-1)
    exact e.isZero_iff.mpr (F.map_isZero he)
  rw [← hw]
  refine ⟨P, hrP, ?_⟩
  rw [hPres]
  exact hzR

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.restriction.presentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry

public noncomputable section

namespace HodgeAtoms

open Stack CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)

/-- The sheaf of relative differentials of the scheme stack of a smooth complex
scheme has constant étale rank equal to the relative dimension. -/
theorem qrrSchemeDifferentialRank (W : Over B₀) (n : ℕ)
    (h : SmoothOfRelativeDimension n W.hom) :
    EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (StackOver.X (schemeOverStack W))).inv).obj
        (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
          (schemeStackMap W.hom))) n := by
  letI : W.left.Over B₀ := ⟨W.hom⟩
  haveI : SmoothOfRelativeDimension n (W.left ↘ B₀) := h
  haveI : Smooth (W.left ↘ B₀) :=
    SmoothOfRelativeDimension.smooth n (W.left ↘ B₀)
  haveI : Smooth W.hom := SmoothOfRelativeDimension.smooth n W.hom
  obtain ⟨qz, hqzlf, hqzrk⟩ := normalChartEtaleModule_frames_of_rank W.left
    (FiniteLocallyFreeSheaf.relativeDifferentials ℂ W.left) n
    (fun x => FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply ℂ n x)
  obtain ⟨qΩ, hqΩlf, hqΩfin⟩ :=
    smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFree W.hom
      (schemeStack_isDeligneMumford W.left) (schemeStack_isDeligneMumford B₀)
  haveI : qΩ.IsLocallyFreeData := hqΩlf
  haveI : ∀ (V : AlgebraicSpaceEtaleObject (schemeStack W.left).toSchPseudofunctor),
      HasWeakSheafify ((etaleTopology (schemeStack W.left).toSchPseudofunctor).over V)
        AddCommGrpCat.{1} := inferInstance
  haveI : ∀ (V : AlgebraicSpaceEtaleObject (schemeStack W.left).toSchPseudofunctor),
      ((etaleTopology (schemeStack W.left).toSchPseudofunctor).over V).WEqualsLocallyBijective
        AddCommGrpCat.{1} := inferInstance
  have hFP : (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
      (schemeStackMap W.hom)).IsFinitePresentation :=
    ⟨(qΩ.quasiCoherentData : SheafOfModules.QuasicoherentData.{1, 1, 1, 1}
      (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
        (schemeStackMap W.hom))),
      ⟨fun i ↦ {
        isFiniteType_generators := ⟨hqΩfin i⟩
        isFiniteType_relations := ⟨inferInstanceAs (Finite (ULift Empty))⟩ }⟩⟩
  haveI hLF : (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
      (schemeStackMap W.hom)).IsLocallyFree := by exact ⟨qΩ, hqΩlf⟩
  have hFLF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor))
      (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
        (schemeStackMap W.hom)) := ⟨hLF, hFP⟩
  have hqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack W.left).toSchPseudofunctor))
      (dmBaseDifferentials (schemeStack_isDeligneMumford W.left)
        (schemeStackMap W.hom)) :=
    isQuasicoherent_of_isFiniteLocallyFree_dm _ hFLF
  obtain ⟨e⟩ := bigJFixed_scheme_cotangent W.left hqc
  obtain ⟨q₃, hq₃, hr₃⟩ := transport_rank_scalars
    (structureSheafComparison (schemeStack W.left)).symm _ n qz hqzlf hqzrk
  have hrankN : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack W.left)).inv).obj
        ((normalChartEtaleModule W.left).obj
          (FiniteLocallyFreeSheaf.relativeDifferentials ℂ W.left).obj)) n :=
    EtaleModuleHasRank.intro q₃ hq₃ hr₃
  exact etaleModuleHasRank_of_iso
    ((SheafOfModules.restrictScalars.{1}
      (structureSheafComparison (schemeStack W.left)).inv).mapIso
      (((normalChartEtaleModule W.left).mapIso
        (eqToIso (FiniteLocallyFreeSheaf.relativeDifferentials_obj ℂ W.left))) ≪≫ e))
    hrankN

end HodgeAtoms

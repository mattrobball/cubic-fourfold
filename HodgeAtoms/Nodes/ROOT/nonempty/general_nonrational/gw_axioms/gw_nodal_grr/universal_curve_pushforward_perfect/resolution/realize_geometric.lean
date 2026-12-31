module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.geometric_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.atlas_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
  HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Local generators data on the module pullback along the induced étale ringed-topos
morphism of the scalar-transported module transports to the ordinary small étale
pullback, preserving local freeness and the rank of the basis index types. -/
theorem projectiveBundleTestEtalePullback_localGeneratorsData_of_modulePullback
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) {U₀ : Scheme.{u}}
    (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y) (ρ : ℕ)
    (q : ((Sheaf.modulePullback _ _
        (inducedEtaleRingedToposMorphism p₀ hY
          (schemeStack_isDeligneMumford U₀))).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        G)).LocalGeneratorsData.{u + 1})
    (hq : q.IsLocallyFreeData)
    (hρ : ∀ i, Nonempty ((q.generators i).I ≃ Fin ρ)) :
    ∃ q' : (projectiveBundleTestEtalePullback hY G p₀).LocalGeneratorsData.{u + 1},
      q'.IsLocallyFreeData ∧ ∀ i, Nonempty ((q'.generators i).I ≃ Fin ρ) := by
  haveI := hq
  exact exists_localGeneratorsData_ofIsIso_rank
    (projectiveBundleTestEtalePullbackIso hY G p₀).inv q ρ hρ
/-- Geometric tests of prescribed rank suffice to realize a finite locally free
étale module by a Cartesian bundle of that rank on a Deligne–Mumford stack. -/
theorem exists_stackFiniteLocallyFreeModule_etaleIso_of_geometric_rank
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (M : DifferentialStackModules Y)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) M)
    (ρ : ℕ)
    (htest : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x : Y.toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
        (N : FiniteLocallyFreeSheaf (Spec (.of K))),
        Nonempty ((normalChartEtaleModule (Spec (.of K))).obj N.obj ≅
          (dmModulePullback (projectiveBundlePoint (Y := Y) ⟨Spec (.of K), x⟩) hY
            (schemeStack_isDeligneMumford (Spec (.of K)))).obj M) →
        ∀ t, N.rank t = ρ) :
    ∃ E : StackFiniteLocallyFreeModule Y,
      (∀ (x : Y.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = ρ)
    ∧
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ M) := by
  classical
  let G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor) :=
    (SheafOfModules.restrictScalars (structureSheafComparison Y).inv).obj M
  have hMqc : M.IsQuasicoherent := by
    have : M.IsLocallyFree := hM.1
    have : M.IsFinitePresentation := hM.2
    infer_instance
  have hGqc : G.IsQuasicoherent :=
    HodgeAtoms.Stack.isQuasicoherent_restrictScalars_of_iso
      (structureSheafComparison Y).symm hMqc
  obtain ⟨E₀, hE₀⟩ :=
    HodgeAtoms.Stack.exists_stackFiniteLocallyFreeModule_of_isFiniteLocallyFree hY M hM
  have hρ := stackFiniteLocallyFree_rank_of_geometric_tests E₀ ρ
    (fun K _ _ x => htest K x (E₀.pullback ⟨Spec (.of K), x⟩) (hE₀ ⟨Spec (.of K), x⟩))
  have hRank : EtaleModuleHasRank G ρ := by
    apply etaleModuleHasRank_of_test_frames hY G ρ hGqc
    intro U₀ p₀
    let fib := (CategoryTheory.Pseudofunctor.yonedaEvaluation Y.toSchPseudofunctor U₀).obj p₀
    let GU : FiniteLocallyFreeSheaf U₀ := E₀.pullback ⟨U₀, fib⟩
    have hGUrank : ∀ p : U₀, GU.rank p = ρ := hρ ⟨U₀, fib⟩
    obtain ⟨qE0, hqE0, hrankE0⟩ := normalChartEtaleModule_frames_of_rank U₀ GU ρ hGUrank
    let e1 := Classical.choice
      (exists_testIso_at_schemePointObject hY p₀ M E₀ hE₀)
    let α := (CategoryTheory.Pseudofunctor.yonedaUnitIsoApp Y.toSchPseudofunctor U₀ p₀).symm
    let e2 := eqToIso (congrArg (fun F => F.obj M)
        (HodgeAtoms.dmModulePullback_def (projectiveBundlePoint ⟨U₀, fib⟩) hY
          (schemeStack_isDeligneMumford U₀))) ≪≫
        (CategoryTheory.Sheaf.modulePullbackTwoIso
          (HodgeAtoms.Stack.etaleRingedToposTwoCellIso hY
            (schemeStack_isDeligneMumford U₀) α)).app M
    let e3 := ((sheafRestrictEquiv (structureSheafComparison Y)).counitIso.app M).symm
    let e3' : M ≅ (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj G := e3
    let eMid := e1 ≪≫ e2 ≪≫
        (Sheaf.modulePullback _ _
          (inducedEtaleRingedToposMorphism p₀ hY
            (schemeStack_isDeligneMumford U₀))).mapIso e3'
    obtain ⟨q', hq', hrankq'⟩ :=
      exists_localGeneratorsData_ofIsIso_rank eMid.hom qE0 ρ hrankE0
    exact projectiveBundleTestEtalePullback_localGeneratorsData_of_modulePullback
      hY G p₀ ρ q' hq' hrankq'
  obtain ⟨E, hE_rank, ⟨eToEtale⟩⟩ :=
    HodgeAtoms.Stack.stackFiniteLocallyFree_ofEtale_hasRank hY G ρ hRank
  refine ⟨E, hE_rank, ⟨?_⟩⟩
  exact (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).mapIso eToEtale ≪≫
    (sheafRestrictEquiv (structureSheafComparison Y)).counitIso.app M

end HodgeAtoms

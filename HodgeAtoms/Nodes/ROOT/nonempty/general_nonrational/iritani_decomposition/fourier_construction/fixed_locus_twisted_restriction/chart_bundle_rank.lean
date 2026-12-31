module
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import Mathlib.Topology.LocallyConstant.Basic
import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_presentation_helpers.connected_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.geometric_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.atlas_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.realize_geometric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.def.chow.equivariant_chern_operations_compatible.rank_bound

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
  HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- A vector bundle on the small étale site of a scheme has a locally constant rank function
on the scheme: its pullback along a map of schemes on which this function is constant has
that constant rank. -/
theorem bigJFixed_chart_bundle_rank {V : Scheme.{0}} (hV : IsDeligneMumford (schemeStack V))
    (M : DifferentialStackModules (schemeStack V))
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M) :
    ∃ ρ : V → ℕ, IsLocallyConstant ρ ∧ ∀ (S : Scheme.{0}) (d : S ⟶ V) (n : ℕ),
      (∀ p : S, ρ (d p) = n) →
      EtaleModuleHasRank ((SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (schemeStack S)).inv).obj
          ((Sheaf.modulePullback (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
            (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism (schemeStackMap d) hV
              (schemeStack_isDeligneMumford S))).obj M)) n := by
  obtain ⟨F, hF⟩ := exists_stackFiniteLocallyFreeModule_of_isFiniteLocallyFree hV M hM
  let yV : (schemeStack V).toSchPseudofunctor.CoGrothendieck :=
    ⟨V, (show ULift.{1} (Discrete (V ⟶ V)) from ⟨⟨𝟙 V⟩⟩)⟩
  refine ⟨⇑(F.pullback yV).rank, (F.pullback yV).rank.isLocallyConstant, ?_⟩
  intro S d n hn
  let fib := (CategoryTheory.Pseudofunctor.yonedaEvaluation
    (schemeStack V).toSchPseudofunctor S).obj (schemeStackMap d)
  let GU : FiniteLocallyFreeSheaf S := F.pullback ⟨S, fib⟩
  have hfib : fib =
      ((schemeStack V).toSchPseudofunctor.map d.op.toLoc).toFunctor.obj yV.fiber := by
    change (⟨⟨𝟙 S ≫ d⟩⟩ : ULift.{1} (Discrete (S ⟶ V))) = ⟨⟨d ≫ 𝟙 V⟩⟩
    rw [Category.id_comp, Category.comp_id]
  let f : (⟨S, fib⟩ : (schemeStack V).toSchPseudofunctor.CoGrothendieck) ⟶ yV :=
    { base := d, fiber := eqToHom hfib }
  have hrank : ∀ p : S, GU.rank p = n := fun p =>
    (stackFiniteLocallyFree_rank_hom F f p).trans (hn p)
  obtain ⟨q, hq, hr⟩ := normalChartEtaleModule_frames_of_rank S GU n hrank
  let e1 := Classical.choice (exists_testIso_at_schemePointObject hV (schemeStackMap d) M F hF)
  let α := (CategoryTheory.Pseudofunctor.yonedaUnitIsoApp
    (schemeStack V).toSchPseudofunctor S (schemeStackMap d)).symm
  let e2 := eqToIso (congrArg (fun G => G.obj M)
      (HodgeAtoms.dmModulePullback_def (projectiveBundlePoint ⟨S, fib⟩) hV
        (schemeStack_isDeligneMumford S))) ≪≫
      (CategoryTheory.Sheaf.modulePullbackTwoIso
        (HodgeAtoms.Stack.etaleRingedToposTwoCellIso hV
          (schemeStack_isDeligneMumford S) α)).app M
  let eMid := e1 ≪≫ e2
  obtain ⟨q', hq', hr'⟩ := exists_localGeneratorsData_ofIsIso_rank eMid.hom q n hr
  obtain ⟨q₃, hq₃, hr₃⟩ :=
    transport_rank_scalars (structureSheafComparison (schemeStack S)).symm _ n q' hq' hr'
  exact EtaleModuleHasRank.intro q₃ hq₃ hr₃

end HodgeAtoms.Stack

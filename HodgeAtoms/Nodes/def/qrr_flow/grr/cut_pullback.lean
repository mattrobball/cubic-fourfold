module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.derived_comparison
public import HodgeAtoms.Nodes.«def».qrr_flow.three.model
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.two_fibre_product_deligne_mumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.two_fibre_product_fst_space_rep

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The pulled universal curve is Deligne–Mumford, and its first projection
has acyclic pushforward data because the geometric fibres are unchanged. -/
theorem qrrFlowGRRCutPullback
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {Q : StackOver (Spec (.of ℂ))} (hQ : IsDeligneMumford Q.X)
    (f : StackOver.Hom Q (stableMapDMRealization Y n β)) (U : StableMapUniversalCurve Y n β) :
    let X := twoFibreProductStack f.left U.proj
    let p : StackInGroupoids.Hom X Q.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} f.left U.proj
    let u : StackInGroupoids.Hom X U.curve := TauCeti.Stack.twoFiberProduct.snd.{1,0} f.left U.proj
    let C : StackOver (Spec (.of ℂ)) := ⟨X,p.vcomp Q.toBase⟩
    let π : StackOver.Hom C Q := StackOver.Hom.mk' p (fun _ _ => rfl)
    ∃ hC : IsDeligneMumford X, Nonempty (StackAcyclicPushforwardData π hC hQ) ∧
      Nonempty (TwoCartesianSquareAt (Y := X.toSchPseudofunctor) U.proj f.left u p) := by
  intro X p u C π
  have hf : IsRepresentableWith (fun _ _ _ => True) U.proj := by
    obtain ⟨a,b,h⟩ := (isRepresentableWith_iff U.proj).mp U.isFlat
    refine (isRepresentableWith_iff U.proj).mpr ⟨a,b,?_⟩
    intro Z z
    obtain ⟨R,_⟩ := h Z z
    exact ⟨R,trivial⟩
  have hC := twoFibreProductStack_isDeligneMumford f.left U.proj hQ
    (stableMapDMRealization_dm Y n β).1.isAlgebraicStack U.isDeligneMumford.isAlgebraicStack hf
  refine ⟨hC, ?_, ?_⟩
  · have hp := (IsProperStack.iff_representable U.proj).mp U.isProper
    apply stackAcyclicPushforwardBaseChange π hC hQ
      ((IsProperStack.iff_representable p).mpr
        (twoFibreProductFst_isRepresentableWith f.left U.proj hp))
      (twoFibreProductFst_isRepresentableWith f.left U.proj U.isFlat)
    intro k _ _ t
    obtain ⟨R,D,d,e,he,hpD,hdim,hzero⟩ :=
      universalCurvePushforwardResolution_fibre Y n β U k (t.vcomp f.left)
    obtain ⟨R',a,ha⟩ := spaceRep_twoFiberProduct_fst f.left U.proj t R
    refine ⟨R',D,d,eqToIso a ≪≫ e,?_,hpD,hdim,hzero⟩
    rw [Iso.trans_hom, Category.assoc, he, ha]
    rfl
  · obtain ⟨sq,a,b,c⟩ := isTwoCartesian_swap
      (stackTwoFibreProductCartesianCell_isTwoCartesian f.left U.proj)
    exact ⟨TwoCartesianSquareAt.mk sq a b c⟩

end HodgeAtoms.Stack

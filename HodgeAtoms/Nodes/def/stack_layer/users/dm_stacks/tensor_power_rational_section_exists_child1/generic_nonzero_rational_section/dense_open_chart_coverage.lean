module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.etale_chart_sieve_of_range

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Coverage step of the generic nonzero rational section: the image of a nonempty scheme
etale chart is a dense open over which the chart covers every etale site object. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.dense_open_chart_coverage"]
theorem denseOpenChartCoverage {B : Scheme.{u}} (X : StackOver B)
    (hX : IntegralSubstack.IntegralClosedSubstack X)
    (_hall : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
      hX.W.objects.prop T x)
    (D : Scheme.{u}) (hD : Nonempty D)
    (t : StackInGroupoids.Hom (schemeStack D) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    ∃ A : {s : Set (dmFiniteTypeProperStacks.points X.X) //
        @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X.X) s ∧
          @Dense _ (dmFiniteTypeProperStacks.pointsTopology X.X) s},
      ∀ Q : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor,
        (∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Q.V) (s : T),
          dmFiniteTypeProperStacks.pointOfScheme X.X T
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Q.v) s ∈ A.1) →
        Sieve.generate (fun {Y : AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor} (_f : Y ⟶ Q) =>
          Nonempty (Y ⟶ (⟨AlgSpace.ofScheme.obj D, t, ht⟩ :
            AlgebraicSpaceEtaleObject X.X.toSchPseudofunctor))) ∈
          etaleTopology X.X.toSchPseudofunctor Q := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let : TopologicalSpace (dmFiniteTypeProperStacks.points hX.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology hX.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points hX.W.toStack) := hX.irreducible
  have htop : hX.W.objects.prop = ⊤ := by
    funext T x
    exact propext ⟨fun _ => trivial, fun _ => _hall T x⟩
  have hsurj : Function.Surjective hX.W.pointsMap :=
    ClosedSubstack.pointsMap_surjective_of_objects_top hX.W htop
  have hcont : Continuous hX.W.pointsMap :=
    (ClosedSubstack.pointsMap_embedding hX.W).continuous
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points X.X) :=
    hsurj.irreducibleSpace hcont
  have hopenTop : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Set.range (StackPoints.ofScheme t)) := by
    have h1 : @IsOpen (StackPoints X.X) (StackPoints.instTopologicalSpace X.X)
        (Set.range (StackPoints.ofScheme t)) := by
      rw [← Set.image_univ]
      exact etaleChart_isOpenMap t ht Set.univ isOpen_univ
    exact h1
  have hdenseTop : @Dense _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Set.range (StackPoints.ofScheme t)) := by
    obtain ⟨d0⟩ := hD
    have hne : (Set.range (StackPoints.ofScheme t)).Nonempty :=
      ⟨StackPoints.ofScheme t d0, ⟨d0, rfl⟩⟩
    exact @IsOpen.dense _ (dmFiniteTypeProperStacks.pointsTopology X.X) _ inferInstance
      hopenTop hne
  refine ⟨⟨Set.range (StackPoints.ofScheme t), hopenTop, hdenseTop⟩, ?_⟩
  exact etaleChart_sieve_of_range hX.isDeligneMumford D t ht

end HodgeAtoms.Stack

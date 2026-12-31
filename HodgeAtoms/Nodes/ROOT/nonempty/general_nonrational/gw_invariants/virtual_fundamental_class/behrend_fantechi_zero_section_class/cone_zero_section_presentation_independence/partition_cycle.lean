module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.compatible_dense_affine_opens
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.etale_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_eq_of_equiv
import HodgeAtoms.Nodes.«def».chow.stack_points_exists_of_scheme_eq_mk

/-! # The fundamental cycle of a stack split into clopen pieces

The fundamental cycle of a separated finite-type Deligne-Mumford stack over `K` with a finite
clopen partition is the sum of the proper pushforwards of the fundamental cycles of the pieces.
-/

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
open HodgeAtoms.Stack.IntegralSubstack
universe u
open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory
variable {K : Type} [Field K]
variable {X : StackOver (Spec (CommRingCat.of K))}

/-- The reduced image `V` of an integral closed substack `w` of one piece of a
clopen partition, under the piece inclusion, lifts back to `w`: the inclusion
of `V` first lifts to the piece (its points are in the closure of the image of
`w`), then to `w` itself. -/
private theorem exists_lift_to_integral_of_dense
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
    (V : IntegralClosedSubstack X)
    (r : StackOver.Hom (w.W.toStackOver ((partition.piece i).toStackOver X))
      (V.W.toStackOver X))
    (hriso : Nonempty (((show w.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ (X).X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      ((show w.W.toStack.toSchPseudofunctor ⟶
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left) ≫
        (show ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          (X).X.toSchPseudofunctor from ((partition.piece i).inclusionOver X).left))))
    (hrdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint w.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    ∃ (s : StackOver.Hom (V.W.toStackOver X)
        (w.W.toStackOver ((partition.piece i).toStackOver X)))
      (φ : StackInGroupoids.Hom V.W.toStack (partition.piece i).toStack),
      Pseudofunctor.StrongTrans.vcomp s.left
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp φ
          ((partition.piece i).inclusionOver X).left =
        (V.W.inclusionOver X).left := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (X).X) :=
    dmFiniteTypeProperStacks.pointsTopology (X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ((partition.piece i).toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology ((partition.piece i).toStackOver X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (partition.piece i).toStack) :=
    dmFiniteTypeProperStacks.pointsTopology (partition.piece i).toStack
  obtain ⟨ιP, hιP_emb, hιP_mk⟩ := (partition.piece i).exists_isClosedEmbedding_points
  obtain ⟨inclVbar, hinclVbar_cont, hinclVbar_mk⟩ :=
    exists_continuous_points_map_mk (V.W.inclusionOver X).left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver X).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ((X).toOver.left)) :=
    dmFiniteTypeProperStacks.pointsTopology ((X).toOver.left)
  have hmemVpiece : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : V.W.toStack.toSchPseudofunctor.obj T),
      (partition.piece i).objects.prop T
        (((V.W.inclusionOver X).left.app T).toFunctor.obj x) := by
    intro T x
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V
      (V.W.inclusionOver X).left (partition.piece i) (fun a => ?_) T x
    have hzmem : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points V.W.toStack) ∈
        closure {y | ∃ b : StackFieldPoint w.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      rw [hrdense.closure_eq]
      exact Set.mem_univ _
    have h2 : inclVbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        closure (inclVbar '' {y | ∃ b : StackFieldPoint
            w.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) :=
      image_closure_subset_closure_image hinclVbar_cont ⟨_, hzmem, rfl⟩
    have hsub : inclVbar '' {y | ∃ b : StackFieldPoint
          w.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨b.S, b.isSpecOfField,
            (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} ⊆
        Set.range ιP := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      have hpt : (Quot.mk _ ⟨v.S, v.isSpecOfField,
            (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x))⟩ :
          dmFiniteTypeProperStacks.points (X).X) =
          Quot.mk _ ⟨v.S, v.isSpecOfField,
            (((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                ⟨op v.S⟩).toFunctor.obj v.x)⟩ := by
        refine Quot.sound ⟨v.S, v.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hiso : (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)) ≅
            ((((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                ⟨op v.S⟩).toFunctor.obj v.x)) := by
          let m : (((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op v.S⟩).toFunctor.obj
                v.x) ⟶
              ((((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.vcomp
                ((partition.piece i).inclusionOver X).left).app
                ⟨op v.S⟩).toFunctor.obj v.x) :=
            (hriso.some.hom.as.app ⟨op v.S⟩).toNatTrans.app v.x
          have hm := ((X).X.isGroupoid v.S).all_isIso m
          exact @asIso _ _ _ _ m hm
        exact ((X).X.toSchPseudofunctor.map (𝟙 v.S).op.toLoc).toFunctor.mapIso hiso
      refine ⟨Quot.mk _ ⟨v.S, v.isSpecOfField,
        (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
          ⟨op v.S⟩).toFunctor.obj v.x)⟩, ?_⟩
      have e1 := hιP_mk ⟨v.S, v.isSpecOfField,
        (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
          ⟨op v.S⟩).toFunctor.obj v.x)⟩
      have e2 := hinclVbar_mk ⟨v.S, v.isSpecOfField,
        ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)⟩
      exact e1.trans (hpt.symm.trans e2.symm)
    have hept : inclVbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range ιP :=
      closure_minimal hsub hιP_emb.isClosed_range h2
    have heq : inclVbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (((V.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ :=
      hinclVbar_mk ⟨a.S, a.isSpecOfField, a.x⟩
    rw [heq] at hept
    obtain ⟨q, hq⟩ := hept
    induction q using Quot.ind with
    | mk va =>
      have hq2 : (Quot.mk _ ⟨va.S, va.isSpecOfField, va.x.obj⟩ :
          dmFiniteTypeProperStacks.points (X).X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (((V.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩ :=
        (hιP_mk va).symm.trans hq
      exact ClosedSubstack.mem_of_points_eq (partition.piece i)
        ⟨a.S, a.isSpecOfField,
          (((V.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩
        ⟨va.S, va.isSpecOfField, va.x.obj⟩ hq2.symm va.x.property
  let φ := (partition.piece i).lift (V.W.inclusionOver X).left hmemVpiece
  have hs2 : φ.vcomp ((partition.piece i).inclusionOver X).left =
      (V.W.inclusionOver X).left :=
    ClosedSubstack.lift_comp_inclusion (partition.piece i)
      (V.W.inclusionOver X).left hmemVpiece
  have hmemVw : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : V.W.toStack.toSchPseudofunctor.obj T),
      w.W.objects.prop T (((φ.app T).toFunctor.obj x)) := by
    intro T x
    refine IntegralClosedSubstack.map_mem_of_fieldPoints V φ w.W (fun a => ?_) T x
    obtain ⟨φbar, hφbar_cont, hφbar_mk⟩ := exists_continuous_points_map_mk φ
    obtain ⟨ιw, hιw_emb, hιw_mk⟩ := w.W.exists_isClosedEmbedding_points
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points w.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w.W.toStack
    have hzmem : (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points V.W.toStack) ∈
        closure {y | ∃ b : StackFieldPoint w.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} := by
      rw [hrdense.closure_eq]
      exact Set.mem_univ _
    have h2 : φbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        closure (φbar '' {y | ∃ b : StackFieldPoint
            w.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨b.S, b.isSpecOfField,
              (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)}) :=
      image_closure_subset_closure_image hφbar_cont ⟨_, hzmem, rfl⟩
    have hsub : φbar '' {y | ∃ b : StackFieldPoint
          w.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨b.S, b.isSpecOfField,
            (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩)} ⊆
        Set.range ιw := by
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      refine ⟨Quot.mk _ ⟨v.S, v.isSpecOfField, v.x⟩, ?_⟩
      have e1 := hιw_mk ⟨v.S, v.isSpecOfField, v.x⟩
      have e2 := hφbar_mk ⟨v.S, v.isSpecOfField,
        ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)⟩
      have hpt : (Quot.mk _ ⟨v.S, v.isSpecOfField,
            (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x))⟩ :
          dmFiniteTypeProperStacks.points (X).X) =
          Quot.mk _ ⟨v.S, v.isSpecOfField,
            (((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                ⟨op v.S⟩).toFunctor.obj v.x)⟩ := by
        refine Quot.sound ⟨v.S, v.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
        have hiso : (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)) ≅
            ((((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
              (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                ⟨op v.S⟩).toFunctor.obj v.x)) := by
          let m : (((r.left.vcomp (V.W.inclusionOver X).left).app ⟨op v.S⟩).toFunctor.obj
                v.x) ⟶
              ((((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.vcomp
                ((partition.piece i).inclusionOver X).left).app
                ⟨op v.S⟩).toFunctor.obj v.x) :=
            (hriso.some.hom.as.app ⟨op v.S⟩).toNatTrans.app v.x
          have hm := ((X).X.isGroupoid v.S).all_isIso m
          exact @asIso _ _ _ _ m hm
        exact ((X).X.toSchPseudofunctor.map (𝟙 v.S).op.toLoc).toFunctor.mapIso hiso
      have hobj : (((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
            (((φ.app ⟨op v.S⟩).toFunctor.obj
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x))) =
          (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
            ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)) :=
        congrArg (fun ψ : StackInGroupoids.Hom V.W.toStack (X).X =>
          ((ψ.app ⟨op v.S⟩).toFunctor.obj
            ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x))) hs2
      have eP1 := hιP_mk ⟨v.S, v.isSpecOfField,
        (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
          ⟨op v.S⟩).toFunctor.obj v.x)⟩
      have eP2 := hιP_mk ⟨v.S, v.isSpecOfField,
        (((φ.app ⟨op v.S⟩).toFunctor.obj
          ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)))⟩
      apply hιP_emb.injective
      calc ιP (ιw (Quot.mk _ ⟨v.S, v.isSpecOfField, v.x⟩))
          = ιP (Quot.mk _ ⟨v.S, v.isSpecOfField,
              (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                ⟨op v.S⟩).toFunctor.obj v.x)⟩) := congrArg ιP e1
        _ = Quot.mk _ ⟨v.S, v.isSpecOfField,
              (((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
                (((w.W.inclusionOver ((partition.piece i).toStackOver X)).left.app
                  ⟨op v.S⟩).toFunctor.obj v.x)⟩ := eP1
        _ = Quot.mk _ ⟨v.S, v.isSpecOfField,
              (((V.W.inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
                ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x))⟩ := hpt.symm
        _ = Quot.mk _ ⟨v.S, v.isSpecOfField,
              (((partition.piece i).inclusionOver X).left.app ⟨op v.S⟩).toFunctor.obj
                (((φ.app ⟨op v.S⟩).toFunctor.obj
                  ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)))⟩ :=
            congrArg (fun x => (Quot.mk _ ⟨v.S, v.isSpecOfField, x⟩ : dmFiniteTypeProperStacks.points (X).X)) hobj.symm
        _ = ιP (Quot.mk _ ⟨v.S, v.isSpecOfField,
              (((φ.app ⟨op v.S⟩).toFunctor.obj
                ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)))⟩) := eP2.symm
        _ = ιP (φbar (Quot.mk _ ⟨v.S, v.isSpecOfField,
              ((r.left.app ⟨op v.S⟩).toFunctor.obj v.x)⟩)) :=
            congrArg ιP e2.symm
    have hept : φbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range ιw :=
      closure_minimal hsub hιw_emb.isClosed_range h2
    have heq : φbar (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (((φ.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ :=
      hφbar_mk ⟨a.S, a.isSpecOfField, a.x⟩
    rw [heq] at hept
    obtain ⟨q, hq⟩ := hept
    induction q using Quot.ind with
    | mk va =>
      have hq2 : (Quot.mk _ ⟨va.S, va.isSpecOfField, va.x.obj⟩ :
          dmFiniteTypeProperStacks.points ((partition.piece i).toStackOver X).X) =
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (((φ.app ⟨op a.S⟩).toFunctor.obj a.x))⟩ :=
        (hιw_mk va).symm.trans hq
      exact ClosedSubstack.mem_of_points_eq w.W
        ⟨a.S, a.isSpecOfField, (((φ.app ⟨op a.S⟩).toFunctor.obj a.x))⟩
        ⟨va.S, va.isSpecOfField, va.x.obj⟩ hq2.symm va.x.property
  let σ := w.W.lift φ hmemVw
  have hs1 : σ.vcomp (w.W.inclusionOver ((partition.piece i).toStackOver X)).left = φ :=
    ClosedSubstack.lift_comp_inclusion w.W φ hmemVw
  refine ⟨Over.homMk σ ?_, φ, hs1, hs2⟩
  have h := congrArg (fun ψ : StackInGroupoids.Hom V.W.toStack (X).X =>
    ψ.vcomp (X).toBase)
    ((congrArg (fun ψ : StackInGroupoids.Hom V.W.toStack
        ((partition.piece i).toStackOver X).X =>
      ψ.vcomp ((partition.piece i).inclusionOver X).left) hs1).trans hs2)
  have hassoc : ∀ {A₁ A₂ A₃ A₄ : StackInGroupoids.{0}}
      (f : A₁.toSchPseudofunctor.StrongTrans A₂.toSchPseudofunctor)
      (g : A₂.toSchPseudofunctor.StrongTrans A₃.toSchPseudofunctor)
      (k : A₃.toSchPseudofunctor.StrongTrans A₄.toSchPseudofunctor),
      f.vcomp (g.vcomp k) = (f.vcomp g).vcomp k := by
    intro A₁ A₂ A₃ A₄ f g k
    cases f; cases g; cases k
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b m
    apply Iso.ext
    ext x
    simp
  rw [← hassoc, ← hassoc] at h
  exact h

/-- Pushforward of one basis cycle along a clopen piece inclusion is the basis
cycle of its reduced image, with coefficient `1`: the coarse degree is `1` (a
quasi-inverse composite) and the generic stabilizer orders agree (the reduced
image map is a fibrewise equivalence). -/
private theorem exists_cyclePushforward_incl_single_eq_single
    (hX : IsDeligneMumford (X).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {ι : Type} [Fintype ι]
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (hProper : ∀ i : ι,
      IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver X))
    (i : ι) (d : ℤ)
    (w : {W : IntegralClosedSubstack ((partition.piece i).toStackOver X) //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) :
    ∃ (V : IntegralClosedSubstack X)
      (hV : V.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d),
      cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d
          (Finsupp.single w 1) = Finsupp.single ⟨V, hV⟩ 1 ∧
      ∃ r : StackOver.Hom (w.1.W.toStackOver ((partition.piece i).toStackOver X))
          (V.W.toStackOver X),
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
            V.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ (X).X.toSchPseudofunctor from
              (V.W.inclusionOver X).left)) ≅
          ((show w.1.W.toStack.toSchPseudofunctor ⟶
              ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
              (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left) ≫
            (show ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
              (X).X.toSchPseudofunctor from ((partition.piece i).inclusionOver X).left))) ∧
        @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  obtain ⟨V, r, dd, hrproper, hriso, hrdense, hdeg, hpush, -⟩ :=
    cyclePushforward_single_spec (hPiece i) hX ((partition.piece i).inclusionOver X)
      (hProper i) d w
  obtain ⟨s, φ, hs1, hs2⟩ :=
    exists_lift_to_integral_of_dense partition i w.1 V r hriso hrdense
  have hA2 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((s.left.vcomp r.left).vcomp (V.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (V.W.inclusionOver X).left)) := by
    letI : Category (Pseudofunctor.StrongTrans V.W.toStack.toSchPseudofunctor
        (X).X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
        s.left r.left (V.W.inclusionOver X).left) ≪≫
      (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ s.left _ _ hriso.some) ≪≫
      (@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
        s.left (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left
        ((partition.piece i).inclusionOver X).left).symm ≪≫
      (@CategoryTheory.Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _
        (eqToIso hs1) ((partition.piece i).inclusionOver X).left) ≪≫
      (eqToIso hs2) ≪≫
      (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{0} _ _ _
        (V.W.inclusionOver X).left).symm
  have hfull : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((((r.left.vcomp s.left).vcomp
        (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
        ((partition.piece i).inclusionOver X).left))
      (((w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
        ((partition.piece i).inclusionOver X).left)) := by
    letI : Category (Pseudofunctor.StrongTrans w.1.W.toStack.toSchPseudofunctor
        (X).X.toSchPseudofunctor) := Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (@CategoryTheory.Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _
        (@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
          r.left s.left
          (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)
        ((partition.piece i).inclusionOver X).left) ≪≫
      (@CategoryTheory.Bicategory.whiskerRightIso SchPseudofunctor.{0} _ _ _ _ _ _
        (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ r.left _ _ (eqToIso hs1)) ((partition.piece i).inclusionOver X).left) ≪≫
      (@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
        r.left φ ((partition.piece i).inclusionOver X).left) ≪≫
      (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _ r.left _ _ (eqToIso hs2)) ≪≫
      hriso.some
  have hA1 : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((r.left.vcomp s.left).vcomp
        (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp
        (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)) := by
    obtain ⟨e⟩ := nonempty_iso_of_vcomp_inclusion_iso (partition.piece i) hfull
    exact ⟨e ≪≫ (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{0} _ _ _
      (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left).symm⟩
  have hrEquiv : r.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso w.1.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA2 T
      exact Functor.IsEquivalence.mk' (s.left.app ⟨op T⟩).toFunctor η1.symm η2
  have hsEquiv : s.left.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff s.left).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso w.1.W hA1 T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso V.W hA2 T
      exact Functor.IsEquivalence.mk' (r.left.app ⟨op T⟩).toFunctor η2.symm η1
  have hexists : ∀ {A₁ B₁ : StackOver (Spec (CommRingCat.of K))}
      {W' : IntegralClosedSubstack A₁} {V' : IntegralClosedSubstack B₁}
      (q : StackOver.Hom (W'.W.toStackOver A₁) (V'.W.toStackOver B₁)),
      IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties A₁ W')
        (closedSubstack_inherits_stack_properties B₁ V') q →
      @Dense (dmFiniteTypeProperStacks.points V'.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V'.W.toStack)
        {y | ∃ a : StackFieldPoint W'.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V'.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
      ∃ d : ℕ, HasCoarseDegree W' V' q d := by
    intro A₁ B₁ W' V' q hp hd
    let D := compatibleDenseAffineOpens W' V' q hp hd
    let U := Classical.choose D
    let Wd := Classical.choose (Classical.choose_spec D)
    let g : U ⟶ Wd := Classical.choose (Classical.choose_spec (Classical.choose_spec D))
    have hU : AlgebraicGeometry.IsIntegral U :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).1
    have hWd : AlgebraicGeometry.IsIntegral Wd :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.1
    have hg : IsDominant g :=
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))).2.2.1
    obtain ⟨_, _, _, f, jA, jB, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, -⟩ :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec D))
    letI := hU
    letI := hWd
    letI := hg
    letI : Algebra Wd.functionField U.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra
    exact ⟨Module.finrank Wd.functionField U.functionField, U, Wd, g, hU, hWd, hg, f, jA, jB,
      c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, rfl⟩
  have hsDense : @Dense (dmFiniteTypeProperStacks.points w.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology w.1.W.toStack)
      {y | ∃ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points w.1.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (s.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points w.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w.1.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro q
    apply subset_closure
    induction q using Quot.ind with
    | mk b =>
      refine ⟨⟨b.S, b.isSpecOfField, (r.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso w.1.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (w.1.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (w.1.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  let t : StackOver.Hom (w.1.W.toStackOver ((partition.piece i).toStackOver X))
      (w.1.W.toStackOver ((partition.piece i).toStackOver X)) :=
    Over.homMk (r.left ≫ s.left) (by rw [Category.assoc, Over.w s, Over.w r])
  have htEquiv : t.left.IsFiberwiseEquiv := hrEquiv.comp hsEquiv
  have htDense : @Dense (dmFiniteTypeProperStacks.points w.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology w.1.W.toStack)
      {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points w.1.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (t.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points w.1.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w.1.W.toStack
    rw [dense_iff_closure_eq]
    apply Set.eq_univ_of_forall
    intro q
    apply subset_closure
    induction q using Quot.ind with
    | mk b =>
      refine ⟨b, ?_⟩
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso w.1.W hA1 b.S
      refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso (w.1.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app b.x ≪≫
        (η1.app b.x).symm ≪≫
        ((Cat.Hom.toNatIso (w.1.W.toStack.toSchPseudofunctor.mapId
          (.mk (op b.S)))).app _).symm
  have hsproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties X V)
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      s :=
    (equiv_isProper_flat_pureDimensionZero (closedSubstack_inherits_stack_properties X V)
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      s hsEquiv).1
  have htproper : IsProperMorphismDMStacks
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      t :=
    (equiv_isProper_flat_pureDimensionZero
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      (closedSubstack_inherits_stack_properties ((partition.piece i).toStackOver X) w.1)
      t htEquiv).1
  obtain ⟨d', hsdeg⟩ := hexists s hsproper hsDense
  obtain ⟨cdeg, htdeg⟩ := hexists t htproper htDense
  have hcomm : Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
        w.1.W.toStack.toSchPseudofunctor from t.left) ≫
        (show w.1.W.toStack.toSchPseudofunctor ⟶
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
          (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)) ≅
      ((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          r.left) ≫ (show V.W.toStack.toSchPseudofunctor ⟶
          w.1.W.toStack.toSchPseudofunctor from s.left) ≫
        (show w.1.W.toStack.toSchPseudofunctor ⟶
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
          (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left))) :=
    ⟨@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
      r.left s.left (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left⟩
  have hmul : cdeg = dd * d' := HasCoarseDegree.comp hcomm hdeg hsdeg htdeg
  have htcomm : Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶
        w.1.W.toStack.toSchPseudofunctor from t.left) ≫
        (show w.1.W.toStack.toSchPseudofunctor ⟶
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
          (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)) ≅
      (show w.1.W.toStack.toSchPseudofunctor ⟶
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
        (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)) := by
    refine ⟨?_⟩
    calc (show w.1.W.toStack.toSchPseudofunctor ⟶
          w.1.W.toStack.toSchPseudofunctor from t.left) ≫
          (show w.1.W.toStack.toSchPseudofunctor ⟶
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
            (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)
        ≅ (show w.1.W.toStack.toSchPseudofunctor ⟶
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
            (r.left.vcomp s.left).vcomp
              (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left) := Iso.refl _
      _ ≅ (show w.1.W.toStack.toSchPseudofunctor ⟶
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
            (Pseudofunctor.StrongTrans.id _).vcomp
              (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left) := hA1.some
      _ ≅ (show w.1.W.toStack.toSchPseudofunctor ⟶
            ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
            (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left) :=
          @CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{0} _ _ _
            (show w.1.W.toStack.toSchPseudofunctor ⟶
              ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
              (w.1.W.inclusionOver ((partition.piece i).toStackOver X)).left)
  have hd1 : dd = 1 := by
    have hc1 : cdeg = 1 := HasCoarseDegree.eq_one_of_comp_inclusion htcomm htdeg
    have hprod : dd * d' = 1 := hmul.symm.trans hc1
    have hdvd : dd ∣ 1 := ⟨d', hprod.symm⟩
    have hdle : dd ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    rcases dd with _ | dd
    · simp at hprod
    · omega
  have hexp : genericStabilizerOrder X V =
      genericStabilizerOrder ((partition.piece i).toStackOver X) w.1 :=
    genericStabilizerOrder_eq_of_equiv w.1 V r s hrEquiv hsEquiv hA2
  have hdimle1 : V.dimension ≤ w.1.dimension :=
    image_dimension_le w.1 V r hrproper hrdense
  have hdimle2 : w.1.dimension ≤ V.dimension :=
    image_dimension_le V w.1 s hsproper hsDense
  have hVdim : V.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d :=
    ⟨(le_antisymm hdimle1 hdimle2).trans w.2.1, w.2.2⟩
  refine ⟨V, hVdim, ?_, r, hriso, hrdense⟩
  rw [hpush hVdim]
  congr 1
  rw [hd1, hexp]
  simp [ne_of_gt (genericStabilizerOrder_pos ((partition.piece i).toStackOver X) w.1)]

/-- A fibrewise equivalence of stacks in groupoids is representable by
algebraic spaces, étale and surjective. -/
private theorem isRepresentableWith_etale_surjective_of_isFiberwiseEquiv
    {A₁ A₂ : StackInGroupoids.{0}} (e : StackInGroupoids.Hom A₁ A₂)
    (he : e.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome @Etale) e ∧
      IsRepresentableWith (HoldsViaSome @Surjective) e := by
    have heApp : ∀ S : Scheme.{0}, (e.app (.mk (op S))).toFunctor.IsEquivalence :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he
    have hIsoOf : ∀ {T : Scheme.{0}}
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans A₂.toSchPseudofunctor)
        (R : SpaceRep e t), IsIso R.toBase := by
      intro T t R
      have hb : ∀ b, IsIso (R.toBase.app b) := fun b => by
        haveI := heApp b.unop
        haveI := R.isEquivalence b
        have h1 : (CategoryTheory.Limits.CategoricalPullback.π₂
            (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).IsEquivalence :=
          CategoryTheory.Limits.CategoricalPullback.isEquivalence_π₂ _ _
        let Q := R.equiv b ⋙ CategoryTheory.Limits.CategoricalPullback.π₂
          (e.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
        have hQ : Q.IsEquivalence := inferInstance
        rw [CategoryTheory.isIso_iff_bijective]
        constructor
        · intro x y hxy
          have heq : Q.obj ⟨⟨x⟩⟩ = Q.obj ⟨⟨y⟩⟩ :=
            congrArg (fun z => (⟨⟨z⟩⟩ :
              ULift.{1} (Discrete ((CategoryTheory.yoneda.obj T).obj b)))) hxy
          exact Discrete.eq_of_hom (Q.preimage (eqToHom heq))
        · intro y
          refine ⟨(Q.objPreimage ⟨⟨y⟩⟩).down.as, ?_⟩
          exact hom_eq (CategoryTheory.yoneda.obj T) (Q.objObjPreimageIso ⟨⟨y⟩⟩).hom
      exact NatIso.isIso_of_isIso_app _
    have hrepEt : IsRepresentableWith (HoldsViaSome @Etale) e := by
      refine ⟨fun S => A₁.isGroupoid S, fun S => A₂.isGroupoid S, fun T t => ?_⟩
      obtain ⟨R, -⟩ := exists_spaceRep_isProperHom e (fun b => heApp b.unop) t
      have hIso : IsIso R.toBase := hIsoOf t R
      exact ⟨R, ⟨T, (asIso R.toBase).inv,
        TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩,
        by simpa using (inferInstance : Etale (𝟙 T))⟩
    have hrepSg : IsRepresentableWith (HoldsViaSome @Surjective) e := by
      refine ⟨fun S => A₁.isGroupoid S, fun S => A₂.isGroupoid S, fun T t => ?_⟩
      obtain ⟨R, -⟩ := exists_spaceRep_isProperHom e (fun b => heApp b.unop) t
      have hIso : IsIso R.toBase := hIsoOf t R
      exact ⟨R, ⟨T, (asIso R.toBase).inv,
        TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _⟩,
        by simpa using (inferInstance : Surjective (𝟙 T))⟩
    exact ⟨hrepEt, hrepSg⟩

/-- The two lifts between an integral closed substack `ζ` of the whole stack
contained in one clopen piece and its scheme-theoretic inverse image along the
piece inclusion, with their fibrewise-equivalence and composite-isomorphism
data. -/
private theorem exists_vcomp_equiv_inverseImage_of_le
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (ζ : IntegralClosedSubstack X) (hζle : ζ.W ≤ partition.piece i) :
    ∃ (σl : StackInGroupoids.Hom ζ.W.toStack (ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).toStack)
      (τl : StackInGroupoids.Hom (ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).toStack ζ.W.toStack)
      (φ : StackInGroupoids.Hom ζ.W.toStack (partition.piece i).toStack),
      σl.IsFiberwiseEquiv ∧ τl.IsFiberwiseEquiv ∧
      Pseudofunctor.StrongTrans.vcomp σl
          ((ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).inclusionOver ((partition.piece i).toStackOver X)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp φ
          ((partition.piece i).inclusionOver X).left =
        (ζ.W.inclusionOver X).left ∧
      Pseudofunctor.StrongTrans.vcomp τl (ζ.W.inclusionOver X).left =
        Pseudofunctor.StrongTrans.vcomp
          ((ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).inclusionOver ((partition.piece i).toStackOver X)).left
          ((partition.piece i).inclusionOver X).left ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((σl.vcomp τl).vcomp (ζ.W.inclusionOver X).left)
        ((Pseudofunctor.StrongTrans.id _).vcomp (ζ.W.inclusionOver X).left)) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((τl.vcomp σl).vcomp
          ((ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).inclusionOver ((partition.piece i).toStackOver X)).left)
        ((Pseudofunctor.StrongTrans.id _).vcomp
          ((ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).inclusionOver ((partition.piece i).toStackOver X)).left)) := by
  classical
  have hmemφ : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : ζ.W.toStack.toSchPseudofunctor.obj T),
      (partition.piece i).objects.prop T
        (((ζ.W.inclusionOver X).left.app T).toFunctor.obj x) := by
    intro T x
    exact (ClosedSubstack.le_iff.mp hζle) T _ x.property
  let φ := (partition.piece i).lift (ζ.W.inclusionOver X).left hmemφ
  have hφ2 : φ.vcomp ((partition.piece i).inclusionOver X).left =
      (ζ.W.inclusionOver X).left :=
    ClosedSubstack.lift_comp_inclusion (partition.piece i)
      (ζ.W.inclusionOver X).left hmemφ
  let wW : ClosedSubstack ((partition.piece i).toStackOver X).X :=
    ζ.W.inverseImage ((partition.piece i).inclusionOver X).left
  have hmemσ : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : ζ.W.toStack.toSchPseudofunctor.obj T),
      wW.objects.prop T (((φ.app T).toFunctor.obj x)) := by
    intro T x
    show (ζ.W.inverseImage ((partition.piece i).inclusionOver X).left).objects.prop T
      (((φ.app T).toFunctor.obj x))
    rw [ClosedSubstack.mem_inverseImage_iff]
    have hobj : (((partition.piece i).inclusionOver X).left.app T).toFunctor.obj
          (((φ.app T).toFunctor.obj x)) =
        (((ζ.W.inclusionOver X).left.app T).toFunctor.obj x) :=
      congrArg (fun ψ : StackInGroupoids.Hom ζ.W.toStack (X).X =>
        ((ψ.app T).toFunctor.obj x)) hφ2
    rw [hobj]
    exact x.property
  let σl := wW.lift φ hmemσ
  have hs1 : σl.vcomp (wW.inclusionOver ((partition.piece i).toStackOver X)).left = φ :=
    ClosedSubstack.lift_comp_inclusion wW φ hmemσ
  have hmemτ : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (x : wW.toStack.toSchPseudofunctor.obj T),
      ζ.W.objects.prop T
        ((((wW.inclusionOver ((partition.piece i).toStackOver X)).left.vcomp
          ((partition.piece i).inclusionOver X).left).app T).toFunctor.obj x) := by
    intro T x
    exact (ClosedSubstack.mem_inverseImage_iff ζ.W
      ((partition.piece i).inclusionOver X).left T _).mp x.property
  let τl := ζ.W.lift
    (((wW.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
      ((partition.piece i).inclusionOver X).left) hmemτ
  have hτ : τl.vcomp (ζ.W.inclusionOver X).left =
      ((wW.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
        ((partition.piece i).inclusionOver X).left :=
    ClosedSubstack.lift_comp_inclusion ζ.W _ hmemτ
  have hassoc : ∀ {A₁ A₂ A₃ A₄ : StackInGroupoids.{0}}
      (f : A₁.toSchPseudofunctor.StrongTrans A₂.toSchPseudofunctor)
      (g : A₂.toSchPseudofunctor.StrongTrans A₃.toSchPseudofunctor)
      (k : A₃.toSchPseudofunctor.StrongTrans A₄.toSchPseudofunctor),
      f.vcomp (g.vcomp k) = (f.vcomp g).vcomp k := by
    intro A₁ A₂ A₃ A₄ f g k
    cases f; cases g; cases k
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b m
    apply Iso.ext
    ext x
    simp
  have hστeq : (σl.vcomp τl).vcomp (ζ.W.inclusionOver X).left =
      (ζ.W.inclusionOver X).left := by
    calc (σl.vcomp τl).vcomp (ζ.W.inclusionOver X).left
        = σl.vcomp (τl.vcomp (ζ.W.inclusionOver X).left) := (hassoc σl τl _).symm
      _ = σl.vcomp (((wW.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
            ((partition.piece i).inclusionOver X).left) := by rw [hτ]
      _ = (σl.vcomp (wW.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
            ((partition.piece i).inclusionOver X).left := hassoc σl _ _
      _ = φ.vcomp ((partition.piece i).inclusionOver X).left := by rw [hs1]
      _ = (ζ.W.inclusionOver X).left := hφ2
  have hτσφ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (τl.vcomp φ)
      ((wW.inclusionOver ((partition.piece i).toStackOver X)).left)) := by
    apply nonempty_iso_of_vcomp_inclusion_iso (partition.piece i)
    refine ⟨eqToIso ?_⟩
    calc (τl.vcomp φ).vcomp ((partition.piece i).inclusionOver X).left
        = τl.vcomp (φ.vcomp ((partition.piece i).inclusionOver X).left) :=
          (hassoc τl φ _).symm
      _ = τl.vcomp (ζ.W.inclusionOver X).left := by rw [hφ2]
      _ = ((wW.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
            ((partition.piece i).inclusionOver X).left := hτ
  have hτσ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((τl.vcomp σl).vcomp (wW.inclusionOver ((partition.piece i).toStackOver X)).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp
        (wW.inclusionOver ((partition.piece i).toStackOver X)).left)) := by
    letI : Category (Pseudofunctor.StrongTrans wW.toStack.toSchPseudofunctor
        ((partition.piece i).toStackOver X).X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (@CategoryTheory.Bicategory.associator SchPseudofunctor.{0} _ _ _ _ _
        τl σl (wW.inclusionOver ((partition.piece i).toStackOver X)).left) ≪≫
      (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{0} _ _ _ _
        τl _ _ (eqToIso hs1)) ≪≫
      hτσφ.some ≪≫
      (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{0} _ _ _
        (wW.inclusionOver ((partition.piece i).toStackOver X)).left).symm
  have hστ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((σl.vcomp τl).vcomp (ζ.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (ζ.W.inclusionOver X).left)) :=
    ⟨(eqToIso hστeq) ≪≫ (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{0} _ _ _
      (ζ.W.inclusionOver X).left).symm⟩
  have hσEquiv : σl.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff σl).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ T
      exact Functor.IsEquivalence.mk' (τl.app ⟨op T⟩).toFunctor η1.symm η2
  have hτEquiv : τl.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff τl).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ T
      exact Functor.IsEquivalence.mk' (σl.app ⟨op T⟩).toFunctor η2.symm η1
  exact ⟨σl, τl, φ, hσEquiv, hτEquiv, hs1, hφ2, hτ, hστ, hτσ⟩

/-- Transport of integrality along fibrewise equivalences: given integral
closed substacks on the two sides related by equivalences `σl`, `τl` whose
composites are isomorphic to identities after the inclusions, the target closed
substack is integral with the same dimension. -/
private theorem exists_integralClosedSubstack_of_equiv
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (hPiece : IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (ζ : IntegralClosedSubstack X)
    (wW : ClosedSubstack ((partition.piece i).toStackOver X).X)
    (σl : StackInGroupoids.Hom ζ.W.toStack wW.toStack)
    (τl : StackInGroupoids.Hom wW.toStack ζ.W.toStack)
    (hσEquiv : σl.IsFiberwiseEquiv) (hτEquiv : τl.IsFiberwiseEquiv)
    (hστ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((σl.vcomp τl).vcomp (ζ.W.inclusionOver X).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (ζ.W.inclusionOver X).left)))
    (hτσ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((τl.vcomp σl).vcomp (wW.inclusionOver ((partition.piece i).toStackOver X)).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp
        (wW.inclusionOver ((partition.piece i).toStackOver X)).left)))
    (φ : StackInGroupoids.Hom ζ.W.toStack (partition.piece i).toStack)
    (hs1 : σl.vcomp (wW.inclusionOver ((partition.piece i).toStackOver X)).left = φ)
    (hφ2 : φ.vcomp ((partition.piece i).inclusionOver X).left =
      (ζ.W.inclusionOver X).left)
    (hτ : τl.vcomp (ζ.W.inclusionOver X).left =
      (wW.inclusionOver ((partition.piece i).toStackOver X)).left.vcomp
        ((partition.piece i).inclusionOver X).left) :
    ∃ (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
      (σ : StackOver.Hom (ζ.W.toStackOver X)
        (w.W.toStackOver ((partition.piece i).toStackOver X)))
      (τ : StackOver.Hom (w.W.toStackOver ((partition.piece i).toStackOver X))
        (ζ.W.toStackOver X)),
      w.W = wW ∧ σ.left.IsFiberwiseEquiv ∧ τ.left.IsFiberwiseEquiv ∧
      Pseudofunctor.StrongTrans.vcomp σ.left
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp τ.left (ζ.W.inclusionOver X).left =
        Pseudofunctor.StrongTrans.vcomp
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left
          ((partition.piece i).inclusionOver X).left ∧
      w.dimension = ζ.dimension := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ζ.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ζ.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points wW.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology wW.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ζ.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (ζ.W.toStackOver X).toOver.left
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (wW.toStackOver ((partition.piece i).toStackOver X)).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology
      (wW.toStackOver ((partition.piece i).toStackOver X)).toOver.left
  obtain ⟨σbar, hσbar_cont, hσbar_mk⟩ := exists_continuous_points_map_mk σl
  obtain ⟨τbar, hτbar_cont, hτbar_mk⟩ := exists_continuous_points_map_mk τl
  have hστpt : ∀ q : dmFiniteTypeProperStacks.points wW.toStack,
      σbar (τbar q) = q := by
    intro q
    induction q using Quot.ind with
    | mk b =>
      obtain ⟨η⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ b.S
      calc σbar (τbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩))
          = Quot.mk _ ⟨b.S, b.isSpecOfField,
              (σl.app ⟨op b.S⟩).toFunctor.obj ((τl.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
            (congrArg σbar (hτbar_mk b)).trans
              (hσbar_mk ⟨b.S, b.isSpecOfField, (τl.app ⟨op b.S⟩).toFunctor.obj b.x⟩)
        _ = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩ := by
            refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (wW.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _ ≪≫
              (η.app b.x) ≪≫
              ((Cat.Hom.toNatIso (wW.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _).symm
  have hτσpt : ∀ q : dmFiniteTypeProperStacks.points ζ.W.toStack,
      τbar (σbar q) = q := by
    intro q
    induction q using Quot.ind with
    | mk b =>
      obtain ⟨η⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ b.S
      calc τbar (σbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩))
          = Quot.mk _ ⟨b.S, b.isSpecOfField,
              (τl.app ⟨op b.S⟩).toFunctor.obj ((σl.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
            (congrArg τbar (hσbar_mk b)).trans
              (hτbar_mk ⟨b.S, b.isSpecOfField, (σl.app ⟨op b.S⟩).toFunctor.obj b.x⟩)
        _ = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩ := by
            refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (ζ.W.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _ ≪≫
              (η.app b.x) ≪≫
              ((Cat.Hom.toNatIso (ζ.W.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _).symm
  have hirr : @IrreducibleSpace (dmFiniteTypeProperStacks.points wW.toStack) _ := by
    letI := ζ.irreducible
    exact Function.Surjective.irreducibleSpace hσbar_cont (fun q => ⟨τbar q, hστpt q⟩)
  have hσbase : σl ≫ ((wW.inclusionOver ((partition.piece i).toStackOver X)).left ≫
        ((partition.piece i).inclusionOver X).left ≫ (X).toBase) =
      (ζ.W.inclusionOver X).left ≫ (X).toBase := by
    rw [← Category.assoc,
      show σl ≫ (wW.inclusionOver ((partition.piece i).toStackOver X)).left = φ from hs1,
      ← Category.assoc,
      show φ ≫ ((partition.piece i).inclusionOver X).left =
        (ζ.W.inclusionOver X).left from hφ2]
  have hτbase : τl ≫ ((ζ.W.inclusionOver X).left ≫ (X).toBase) =
      (wW.inclusionOver ((partition.piece i).toStackOver X)).left ≫
        ((partition.piece i).inclusionOver X).left ≫ (X).toBase := by
    rw [← Category.assoc,
      show τl ≫ (ζ.W.inclusionOver X).left =
        (wW.inclusionOver ((partition.piece i).toStackOver X)).left ≫
          ((partition.piece i).inclusionOver X).left from hτ,
      Category.assoc]
  refine ⟨⟨hPiece.2.1, hPiece.2.2, hPiece.1, wW, hirr, ?_, ?_, ζ.dimension, ?_⟩,
    Over.homMk σl hσbase, Over.homMk τl hτbase, rfl, hσEquiv, hτEquiv, hs1, hτ, rfl⟩
  · obtain ⟨U, p, hpE, hpS⟩ := ζ.etaleAtlas_exists
    exact ⟨U, p.vcomp σl, compositionRepresentableEtale p σl hpE (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv σl hσEquiv).1,
      compositionRepresentableSurjective p σl hpE hpS (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv σl hσEquiv).2⟩
  · intro U p hpE hpS
    exact ζ.etaleAtlases_reduced U (p.vcomp τl)
      (compositionRepresentableEtale p τl hpE (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv τl hτEquiv).1)
      (compositionRepresentableSurjective p τl hpE hpS (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv τl hτEquiv).2)
  · intro U p hpE hpS
    exact ζ.dimension_eq_atlas U (p.vcomp τl)
      (compositionRepresentableEtale p τl hpE (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv τl hτEquiv).1)
      (compositionRepresentableSurjective p τl hpE hpS (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv τl hτEquiv).2)

/-- The strict transform of an integral closed substack `ζ` of the whole stack
contained in one clopen piece, as an integral closed substack of the piece: the
scheme-theoretic inverse image along the piece inclusion, with the two
fibrewise equivalences to `ζ` given by lifting through the piece and through
`ζ` itself. -/
private theorem exists_integralClosedSubstack_inverseImage_of_le
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (hPiece : IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (ζ : IntegralClosedSubstack X) (hζle : ζ.W ≤ partition.piece i) :
    ∃ (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
      (σ : StackOver.Hom (ζ.W.toStackOver X)
        (w.W.toStackOver ((partition.piece i).toStackOver X)))
      (τ : StackOver.Hom (w.W.toStackOver ((partition.piece i).toStackOver X))
        (ζ.W.toStackOver X))
      (φ : StackInGroupoids.Hom ζ.W.toStack (partition.piece i).toStack),
      w.W = ζ.W.inverseImage ((partition.piece i).inclusionOver X).left ∧
      σ.left.IsFiberwiseEquiv ∧ τ.left.IsFiberwiseEquiv ∧
      Pseudofunctor.StrongTrans.vcomp σ.left
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp φ
          ((partition.piece i).inclusionOver X).left =
        (ζ.W.inclusionOver X).left ∧
      Pseudofunctor.StrongTrans.vcomp τ.left (ζ.W.inclusionOver X).left =
        Pseudofunctor.StrongTrans.vcomp
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left
          ((partition.piece i).inclusionOver X).left ∧
      w.dimension = ζ.dimension := by
  classical
  obtain ⟨σl, τl, φ, hσEquiv, hτEquiv, hs1, hφ2, hτ, hστ, hτσ⟩ :=
    exists_vcomp_equiv_inverseImage_of_le partition i ζ hζle
  obtain ⟨w, σ, τ, hwW, hσe, hτe, hs1', hτ', hwdim⟩ :=
    exists_integralClosedSubstack_of_equiv partition i hPiece ζ
      (ζ.W.inverseImage ((partition.piece i).inclusionOver X).left) σl τl hσEquiv hτEquiv
      hστ hτσ φ hs1 hφ2 hτ
  exact ⟨w, σ, τ, φ, hwW, hσe, hτe, hs1', hφ2, hτ', hwdim⟩


private theorem points_map_ofScheme_of_mk {Y Y' : StackInGroupoids.{0}}
    (φ : StackInGroupoids.Hom Y Y')
    (f : dmFiniteTypeProperStacks.points Y → dmFiniteTypeProperStacks.points Y')
    (hf : ∀ a : StackFieldPoint Y.toSchPseudofunctor,
      f (show dmFiniteTypeProperStacks.points Y from Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) =
        (show dmFiniteTypeProperStacks.points Y' from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩))
    (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) Y) (s : T) :
    f (dmFiniteTypeProperStacks.pointOfScheme Y T t s) =
      dmFiniteTypeProperStacks.pointOfScheme Y' T (Pseudofunctor.StrongTrans.vcomp t φ) s := by
  refine (hf ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    _⟩).trans ?_
  refine Quot.sound ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, 𝟙 _, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
    (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
    (Cat.Hom.toNatIso (Y'.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _

private theorem points_map_choose_eq_pointsMap (V : ClosedSubstack X.X) :
    (points_map_continuous (V.inclusionOver X).left).choose = V.pointsMap := by
  funext q
  induction q using Quot.ind with
  | mk a =>
    obtain ⟨t, s, hts⟩ := exists_ofScheme_eq_mk a
    have h1 := (points_map_continuous (V.inclusionOver X).left).choose_spec.2 a.S t s
    have h2 := points_map_ofScheme_of_mk (V.inclusionOver X).left V.pointsMap (fun _ => rfl) a.S t s
    have h := h1.trans h2.symm
    have hts' : dmFiniteTypeProperStacks.pointOfScheme V.toStack a.S t s = Quot.mk _ a := hts
    exact (congrArg _ hts'.symm).trans (h.trans (congrArg _ hts'))

private theorem range_pointsMap_subset_of_le {Y : StackInGroupoids.{0}} {Z V : ClosedSubstack Y}
    (h : Z ≤ V) : Set.range Z.pointsMap ⊆ Set.range V.pointsMap := by
  rintro _ ⟨q, rfl⟩
  induction q using Quot.ind with
  | mk a =>
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
      ⟨a.x.obj, ClosedSubstack.le_iff.mp h _ _ a.x.property⟩⟩, rfl⟩

private theorem isIrreducible_range_pointsMap (Z : IntegralClosedSubstack X) :
    @IsIrreducible _ (dmFiniteTypeProperStacks.pointsTopology X.X) (Set.range Z.W.pointsMap) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points Z.W.toStack) := Z.irreducible
  have h := (IrreducibleSpace.isIrreducible_univ
    (dmFiniteTypeProperStacks.points Z.W.toStack)).image Z.W.pointsMap
      Z.W.pointsMap_embedding.continuous.continuousOn
  rwa [Set.image_univ] at h

private theorem piece_unique_of_le {ι : Type}
    (partition : ConePresentationPartition X ι) (Z : IntegralClosedSubstack X) {i j : ι}
    (hi : Z.W ≤ partition.piece i) (hj : Z.W ≤ partition.piece j) : i = j := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  by_contra hij
  have hd := partition.disjoint hij
  simp only [points_map_choose_eq_pointsMap] at hd
  obtain ⟨z, hz⟩ := (isIrreducible_range_pointsMap Z).nonempty
  exact Set.disjoint_left.mp hd (range_pointsMap_subset_of_le hi hz)
    (range_pointsMap_subset_of_le hj hz)

private theorem exists_le_piece {ι : Type} [Fintype ι]
    (partition : ConePresentationPartition X ι) (Z : IntegralClosedSubstack X) :
    ∃ i, Z.W ≤ partition.piece i := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hd := partition.disjoint
  have hc := partition.covers
  simp only [points_map_choose_eq_pointsMap] at hd hc
  have hirr := isIrreducible_range_pointsMap Z
  obtain ⟨z, hz⟩ := hirr.nonempty
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ z)
  refine ⟨i, integralClosedSubstack_le_of_range_points_subset Z _ ?_⟩
  have hcl : ∀ j, IsClosed (Set.range (partition.piece j).pointsMap) :=
    fun j => (partition.piece j).pointsMap_isClosed_range
  have hcompl : (Set.range (partition.piece i).pointsMap)ᶜ =
      ⋃ j : {j // j ≠ i}, Set.range (partition.piece j.1).pointsMap := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hc.symm ▸ Set.mem_univ y)
      exact Set.mem_iUnion.mpr ⟨⟨j, fun h => hy (h ▸ hj)⟩, hj⟩
    · intro hy hy'
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy
      exact Set.disjoint_left.mp (hd j.2) hj hy'
  have hopen : IsOpen (Set.range (partition.piece i).pointsMap) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun j => hcl j.1
  exact hirr.isPreirreducible.isPreconnected.subset_isClopen ⟨hcl i, hopen⟩ ⟨z, hz, hi⟩

private theorem inclusion_isFiberwiseEquiv_of_forall {Y : StackOver (Spec (CommRingCat.of K))}
    (W : ClosedSubstack Y.X) (hW : ∀ T x, W.objects.prop T x) :
    (W.inclusionOver Y).left.IsFiberwiseEquiv := by
  rw [TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  intro T
  change ((W.objects.prop ⟨op T⟩).ι).IsEquivalence
  exact { essSurj := ⟨fun y => ⟨⟨y, hW _ y⟩, ⟨Iso.refl _⟩⟩⟩ }

private theorem image_prop_iff
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
    (V : IntegralClosedSubstack X)
    (r : StackOver.Hom (w.W.toStackOver ((partition.piece i).toStackOver X))
      (V.W.toStackOver X))
    (hriso : Nonempty (((show w.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from r.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (V.W.inclusionOver X).left)) ≅
      ((show w.W.toStack.toSchPseudofunctor ⟶
          ((partition.piece i).toStackOver X).X.toSchPseudofunctor from
          (w.W.inclusionOver ((partition.piece i).toStackOver X)).left) ≫
        (show ((partition.piece i).toStackOver X).X.toSchPseudofunctor ⟶
          X.X.toSchPseudofunctor from ((partition.piece i).inclusionOver X).left))))
    (hrdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint w.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField,
            (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    V.W ≤ partition.piece i ∧
      w.W = V.W.inverseImage ((partition.piece i).inclusionOver X).left := by
  obtain ⟨s, φ, hs1, hs2⟩ :=
    exists_lift_to_integral_of_dense partition i w V r hriso hrdense
  have hobj : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : V.W.toStack.toSchPseudofunctor.obj T),
      (((s.left.app T).toFunctor.obj y).obj).obj = y.obj := by
    intro T y
    have h1 := congrArg (fun e => (e.app T).toFunctor.obj y) hs1
    have h2 := congrArg (fun e => (e.app T).toFunctor.obj y) hs2
    exact (congrArg (fun z => z.obj) h1).trans h2
  refine ⟨ClosedSubstack.le_iff.mpr fun T y hy => ?_, le_antisymm ?_ ?_⟩
  · have h : (((s.left.app T).toFunctor.obj ⟨y, hy⟩).obj).obj = y := hobj T ⟨y, hy⟩
    exact Eq.mp (congrArg ((partition.piece i).objects.prop T) h)
      (((s.left.app T).toFunctor.obj ⟨y, hy⟩).obj).property
  · refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    rw [ClosedSubstack.mem_inverseImage_iff]
    let m := (hriso.some.hom.as.app T).toNatTrans.app ⟨x, hx⟩
    have hm := (X.X.isGroupoid T.as.unop).all_isIso m
    letI := V.W.isClosedUnderIsomorphisms
    exact (V.W.objects.prop T).prop_of_iso (@asIso _ _ _ _ m hm)
      ((r.left.app T).toFunctor.obj ⟨x, hx⟩).property
  · refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    rw [ClosedSubstack.mem_inverseImage_iff] at hx
    have h := hobj T ⟨_, hx⟩
    have h' : ((s.left.app T).toFunctor.obj ⟨_, hx⟩).obj = x := by
      exact CategoryTheory.ObjectProperty.FullSubcategory.ext h
    exact Eq.mp (congrArg (w.W.objects.prop T) h')
      ((s.left.app T).toFunctor.obj ⟨_, hx⟩).property

private theorem eq_of_inverseImage_eq
    {ι : Type} (partition : ConePresentationPartition X ι) (i : ι)
    (V Z : IntegralClosedSubstack X) (hV : V.W ≤ partition.piece i) (hZ : Z.W ≤ partition.piece i)
    (h : V.W.inverseImage ((partition.piece i).inclusionOver X).left =
      Z.W.inverseImage ((partition.piece i).inclusionOver X).left) : V = Z := by
  apply integralClosedSubstack_eq_of_W_eq
  apply le_antisymm
  · refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
    have h1 := (ClosedSubstack.mem_inverseImage_iff V.W
      ((partition.piece i).inclusionOver X).left T ⟨y, ClosedSubstack.le_iff.mp hV T y hy⟩).mpr hy
    rw [h] at h1
    exact (ClosedSubstack.mem_inverseImage_iff Z.W _ T _).mp h1
  · refine ClosedSubstack.le_iff.mpr fun T y hy => ?_
    have h1 := (ClosedSubstack.mem_inverseImage_iff Z.W
      ((partition.piece i).inclusionOver X).left T ⟨y, ClosedSubstack.le_iff.mp hZ T y hy⟩).mpr hy
    rw [← h] at h1
    exact (ClosedSubstack.mem_inverseImage_iff V.W _ T _).mp h1

section
variable (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {ι : Type} [Fintype ι]
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (hProper : ∀ i : ι,
      IsProperMorphismDMStacks (hPiece i) hX ((partition.piece i).inclusionOver X))

private theorem cyclePushforward_incl_apply (i : ι) (d : ℤ)
    (α : rationalCycleGroupDMStack ((partition.piece i).toStackOver X)
      (hPiece i).1 (hPiece i).2.1 (hPiece i).2.2 d)
    (Z : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (w : {W : IntegralClosedSubstack ((partition.piece i).toStackOver X) //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (hZ : Z.1.W ≤ partition.piece i)
    (hw : w.1.W = Z.1.W.inverseImage ((partition.piece i).inclusionOver X).left) :
    cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d α Z =
      α w := by
  classical
  have key : (Finsupp.lapply (R := ℚ) Z) ∘ₗ
      (cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d) =
      Finsupp.lapply (R := ℚ) w := by
    refine Finsupp.lhom_ext' fun w' => LinearMap.ext_ring ?_
    obtain ⟨V, hV, hpush, r, hriso, hrdense⟩ :=
      exists_cyclePushforward_incl_single_eq_single hX partition hPiece hProper i d w'
    obtain ⟨hVle, hw'⟩ := image_prop_iff partition i w'.1 V r hriso hrdense
    change (cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d
      (Finsupp.single w' 1)) Z = (Finsupp.single w' (1 : ℚ)) w
    rw [hpush, Finsupp.single_apply, Finsupp.single_apply]
    have hiff : ((⟨V, hV⟩ : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) = Z) ↔ w' = w := by
      constructor
      · rintro rfl
        exact Subtype.ext (integralClosedSubstack_eq_of_W_eq (hw'.trans hw.symm))
      · rintro rfl
        exact Subtype.ext (eq_of_inverseImage_eq partition i V Z.1 hVle hZ (hw'.symm.trans hw))
    simp only [hiff]
  exact LinearMap.congr_fun key α

private theorem cyclePushforward_incl_apply_eq_zero (i : ι) (d : ℤ)
    (α : rationalCycleGroupDMStack ((partition.piece i).toStackOver X)
      (hPiece i).1 (hPiece i).2.1 (hPiece i).2.2 d)
    (Z : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (hZ : ¬ Z.1.W ≤ partition.piece i) :
    cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d α Z =
      0 := by
  classical
  have key : (Finsupp.lapply (R := ℚ) Z) ∘ₗ
      (cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d) =
      0 := by
    refine Finsupp.lhom_ext' fun w' => LinearMap.ext_ring ?_
    obtain ⟨V, hV, hpush, r, hriso, hrdense⟩ :=
      exists_cyclePushforward_incl_single_eq_single hX partition hPiece hProper i d w'
    obtain ⟨hVle, -⟩ := image_prop_iff partition i w'.1 V r hriso hrdense
    change (cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X) (hProper i) d
      (Finsupp.single w' 1)) Z = 0
    rw [hpush]
    refine Finsupp.single_eq_of_ne ?_
    rintro rfl
    exact hZ hVle
  exact LinearMap.congr_fun key α

/-- Every cycle is a sum of pushforwards of cycles on the clopen pieces. -/
theorem exists_cycle_eq_sum_cyclePushforward (d : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d) :
    ∃ β : ∀ i, rationalCycleGroupDMStack ((partition.piece i).toStackOver X)
        (hPiece i).1 (hPiece i).2.1 (hPiece i).2.2 d,
      α = ∑ i : ι, cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X)
        (hProper i) d (β i) := by
  classical
  induction α using Finsupp.induction_linear with
  | zero => exact ⟨fun _ => 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    refine ⟨fun i => a' i + b' i, ?_⟩
    simp only [map_add, Finset.sum_add_distrib]
    rw [← ha', ← hb']
  | single Z c =>
    obtain ⟨i, hi⟩ := exists_le_piece partition Z.1
    obtain ⟨w, -, -, -, hw, -, -, -, -, -, hdim⟩ :=
      exists_integralClosedSubstack_inverseImage_of_le partition i (hPiece i) Z.1 hi
    let w' : {W : IntegralClosedSubstack ((partition.piece i).toStackOver X) //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d} := ⟨w, hdim.trans Z.2.1, Z.2.2⟩
    obtain ⟨V, hV, hpush, r, hriso, hrdense⟩ :=
      exists_cyclePushforward_incl_single_eq_single hX partition hPiece hProper i d w'
    obtain ⟨hVle, hw'⟩ := image_prop_iff partition i w'.1 V r hriso hrdense
    have hVZ : (⟨V, hV⟩ : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d}) = Z :=
      Subtype.ext (eq_of_inverseImage_eq partition i V Z.1 hVle hi (hw'.symm.trans hw))
    refine ⟨Pi.single i (Finsupp.single w' c), ?_⟩
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, ← Finsupp.smul_single_one w' c, map_smul, hpush, hVZ,
        Finsupp.smul_single_one]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, map_zero]
    · exact fun h => absurd (Finset.mem_univ i) h

/-- Every rational Chow class is a sum of proper pushforwards from the clopen pieces. -/
theorem exists_chow_eq_sum_pushforward (d : ℤ) (α : rationalChowGroup X.X d) :
    ∃ β : ∀ i, rationalChowGroup ((partition.piece i).toStackOver X).X d,
      α = ∑ i : ι, chowProperPushforward K d (hPiece i) hX
        ((partition.piece i).inclusionOver X) (hProper i) (β i) := by
  let eX := (rationalChowQuotientComparison X hX d).exists.choose
  let e (i : ι) := (rationalChowQuotientComparison _ (hPiece i) d).exists.choose
  obtain ⟨c, hc⟩ := Submodule.mkQ_surjective _ (eX.symm α)
  obtain ⟨b, hb⟩ := exists_cycle_eq_sum_cyclePushforward hX partition hPiece hProper d c
  refine ⟨fun i => e i (Submodule.mkQ _ (b i)), ?_⟩
  have hα : α = eX (Submodule.mkQ _ c) := by rw [hc, LinearEquiv.apply_symm_apply]
  rw [hα, hb, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [chowProperPushforward, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  erw [LinearEquiv.symm_apply_apply]
  rfl

include hX hPiece in
private theorem maximal_iff_of_inverseImage (i : ι)
    (Z : IntegralClosedSubstack X)
    (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
    (hZ : Z.W ≤ partition.piece i)
    (hw : w.W = Z.W.inverseImage ((partition.piece i).inclusionOver X).left) :
    (∀ Y : IntegralClosedSubstack X, Z.W ≤ Y.W → Y.W ≤ Z.W) ↔
      ∀ Y : IntegralClosedSubstack ((partition.piece i).toStackOver X), w.W ≤ Y.W → Y.W ≤ w.W := by
  constructor
  · intro hmax Y hwY
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points
        ((partition.piece i).toStackOver X).X) :=
      dmFiniteTypeProperStacks.pointsTopology ((partition.piece i).toStackOver X).X
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (partition.piece i).toStack) :=
      dmFiniteTypeProperStacks.pointsTopology (partition.piece i).toStack
    have hTirr := (isIrreducible_range_pointsMap Y).image (partition.piece i).pointsMap
      (partition.piece i).pointsMap_embedding.continuous.continuousOn
    have hTcl : IsClosed ((partition.piece i).pointsMap '' Set.range Y.W.pointsMap) :=
      (Topology.IsClosedEmbedding.mk (partition.piece i).pointsMap_embedding
        (partition.piece i).pointsMap_isClosed_range).isClosedMap _ Y.W.pointsMap_isClosed_range
    obtain ⟨V, hV⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX _ hTcl hTirr
    have hZV : Z.W ≤ V.W := by
      refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
      refine IntegralClosedSubstack.map_mem_of_fieldPoints Z (Z.W.inclusionOver X).left V.W
        (fun a => ?_) T ⟨x, hx⟩
      have hap := ClosedSubstack.le_iff.mp hZ _ _ a.x.property
      have haw : w.W.objects.prop ⟨op a.S⟩ ⟨a.x.obj, hap⟩ := by
        rw [hw, ClosedSubstack.mem_inverseImage_iff]
        exact a.x.property
      refine (hV ⟨a.S, a.isSpecOfField, a.x.obj⟩).mpr
        ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x.obj, hap⟩⟩,
          ⟨Quot.mk _ ⟨a.S, a.isSpecOfField,
            ⟨⟨a.x.obj, hap⟩, ClosedSubstack.le_iff.mp hwY _ _ haw⟩⟩, rfl⟩, rfl⟩
    have hVZ := hmax V hZV
    refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    refine IntegralClosedSubstack.map_mem_of_fieldPoints Y
      (Y.W.inclusionOver ((partition.piece i).toStackOver X)).left w.W (fun a => ?_) T ⟨x, hx⟩
    rw [hw, ClosedSubstack.mem_inverseImage_iff]
    refine ClosedSubstack.le_iff.mp hVZ _ _ ((hV ⟨a.S, a.isSpecOfField, a.x.obj.obj⟩).mpr ?_)
    exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩,
      ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩, rfl⟩, rfl⟩
  · intro hmax Y hZY
    obtain ⟨j, hj⟩ := exists_le_piece partition Y
    obtain rfl : j = i := piece_unique_of_le partition Z (le_trans hZY hj) hZ
    obtain ⟨y, -, -, -, hy, -⟩ :=
      exists_integralClosedSubstack_inverseImage_of_le partition j (hPiece j) Y hj
    have hle : w.W ≤ y.W := by
      refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
      rw [hw, ClosedSubstack.mem_inverseImage_iff] at hx
      rw [hy, ClosedSubstack.mem_inverseImage_iff]
      exact ClosedSubstack.le_iff.mp hZY _ _ hx
    have hge := hmax y hle
    refine ClosedSubstack.le_iff.mpr fun T x hx => ?_
    have hxp := ClosedSubstack.le_iff.mp hj T x hx
    have h1 : y.W.objects.prop T ⟨x, hxp⟩ := by
      rw [hy, ClosedSubstack.mem_inverseImage_iff]; exact hx
    have h2 := ClosedSubstack.le_iff.mp hge T _ h1
    rw [hw, ClosedSubstack.mem_inverseImage_iff] at h2
    exact h2

omit [Fintype ι] in
include hPiece in
private theorem atlasLength_eq_of_piece (i : ι)
    (W : ClosedSubstack X.X) (hW : ∀ T x, W.objects.prop T x)
    (Wi : ClosedSubstack ((partition.piece i).toStackOver X).X) (hWi : ∀ T x, Wi.objects.prop T x)
    (Z : IntegralClosedSubstack X)
    (w : IntegralClosedSubstack ((partition.piece i).toStackOver X))
    (hZ : Z.W ≤ partition.piece i)
    (hw : w.W = Z.W.inverseImage ((partition.piece i).inclusionOver X).left)
    (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
    (p : StackInGroupoids.Hom (schemeStack A) W.toStack)
    (hpe : IsRepresentableWith (HoldsViaSome @Etale) p) (a : A) (ha : a ∈ genericPoints A)
    (hImageA : IsSubstackGenericPointImage X.X Z.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) a))
    (C : Scheme.{0}) (hC : IsLocallyNoetherian C)
    (q : StackInGroupoids.Hom (schemeStack C) Wi.toStack)
    (hqe : IsRepresentableWith (HoldsViaSome @Etale) q) (c : C) (hc : c ∈ genericPoints C)
    (hImageC : IsSubstackGenericPointImage ((partition.piece i).toStackOver X).X w.W
      (dmFiniteTypeProperStacks.pointOfScheme ((partition.piece i).toStackOver X).X C
        (q.vcomp (Wi.inclusionOver ((partition.piece i).toStackOver X)).left) c)) :
    ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ) =
      ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle C hC) c : ℚ) := by
  have hincl : IsRepresentableWith (HoldsViaSome @Etale)
      ((partition.piece i).inclusionOver X).left := by
    refine isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion ?_
      (fun p _ => inferInstance)
    refine ⟨(partition.isOpen i).1, (partition.isOpen i).2.1, fun T t => ?_⟩
    obtain ⟨R, U, e, he⟩ := (partition.isOpen i).2.2 T t
    exact ⟨R, U, e.symm, yoneda.preimage (e.inv ≫ R.toBase), (yoneda.map_preimage _).symm, he⟩
  have hxy : StackPoints.ofScheme (p.vcomp (W.inclusionOver X).left) a =
      StackPoints.ofScheme ((q.vcomp (Wi.inclusionOver
        ((partition.piece i).toStackOver X)).left).vcomp
          ((partition.piece i).inclusionOver X).left) c := by
    obtain ⟨T₁, t₁, x₁, hg₁, he₁⟩ := hImageA
    obtain ⟨T₂, t₂, x₂, hg₂, he₂⟩ := hImageC
    obtain ⟨w', -, τ, -, hw', -, -, -, -, hτ, -⟩ :=
      exists_integralClosedSubstack_inverseImage_of_le partition i (hPiece i) Z hZ
    obtain rfl : w' = w := integralClosedSubstack_eq_of_W_eq (hw'.trans hw.symm)
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points w'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology w'.W.toStack
    let τ' : StackInGroupoids.Hom w'.W.toStack Z.W.toStack := τ.left
    obtain ⟨f, hfc, hf⟩ := exists_continuous_points_map_mk τ'
    have hsurj : Function.Surjective f := by
      intro q
      induction q using Quot.ind with
      | mk b =>
        have hbp := ClosedSubstack.le_iff.mp hZ _ _ b.x.property
        have hbw : w'.W.objects.prop ⟨op b.S⟩ ⟨b.x.obj, hbp⟩ := by
          rw [hw', ClosedSubstack.mem_inverseImage_iff]; exact b.x.property
        refine ⟨Quot.mk _ ⟨b.S, b.isSpecOfField, ⟨⟨b.x.obj, hbp⟩, hbw⟩⟩, ?_⟩
        refine (hf ⟨b.S, b.isSpecOfField, ⟨⟨b.x.obj, hbp⟩, hbw⟩⟩).trans ?_
        have hobj : (τ'.app ⟨op b.S⟩).toFunctor.obj ⟨⟨b.x.obj, hbp⟩, hbw⟩ = b.x :=
          CategoryTheory.ObjectProperty.FullSubcategory.ext
            (congrArg (fun e => (e.app ⟨op b.S⟩).toFunctor.obj ⟨⟨b.x.obj, hbp⟩, hbw⟩) hτ)
        rw [hobj]
    have hg₂' : IsGenericPoint (StackPoints.ofScheme (t₂.vcomp τ') x₂)
        (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) := by
      have h := hg₂.image hfc
      rw [Set.image_univ, hsurj.range_eq, closure_univ] at h
      have h3 := points_map_ofScheme_of_mk τ' f hf T₂ t₂ x₂
      rw [h3] at h
      exact h
    have hgen := integralSubstack_genericPoint_eq X Z t₁ x₁ hg₁ (t₂.vcomp τ') x₂ hg₂'
    have hZm := fun (T : Scheme.{0}) t s =>
      points_map_ofScheme_of_mk (Z.W.inclusionOver X).left Z.W.pointsMap (fun _ => rfl) T t s
    have hPm := fun (T : Scheme.{0}) t s =>
      points_map_ofScheme_of_mk ((partition.piece i).inclusionOver X).left
        (partition.piece i).pointsMap (fun _ => rfl) T t s
    have e1 := (he₁.symm.trans (hZm T₁ t₁ x₁).symm).trans
      ((congrArg Z.W.pointsMap hgen).trans (hZm T₂ (t₂.vcomp τ') x₂))
    have e2 := ((congrArg (partition.piece i).pointsMap he₂.symm).trans (hPm T₂ _ x₂)).symm
    have e3 := hPm C (q.vcomp (Wi.inclusionOver ((partition.piece i).toStackOver X)).left) c
    have hassoc : (t₂.vcomp τ').vcomp (Z.W.inclusionOver X).left =
        (t₂.vcomp (w'.W.inclusionOver ((partition.piece i).toStackOver X)).left).vcomp
          ((partition.piece i).inclusionOver X).left :=
      (Category.assoc (obj := StackInGroupoids.{0}) t₂ τ' (Z.W.inclusionOver X).left).trans
        ((congrArg (fun e => CategoryStruct.comp (obj := StackInGroupoids.{0}) t₂ e) hτ).trans
          (Category.assoc (obj := StackInGroupoids.{0}) t₂
            (w'.W.inclusionOver ((partition.piece i).toStackOver X)).left
            ((partition.piece i).inclusionOver X).left).symm)
    rw [hassoc] at e1
    exact e1.trans (e2.trans e3)
  have hWe : IsRepresentableWith (HoldsViaSome @Etale) (W.inclusionOver X).left :=
    (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv _
      (inclusion_isFiberwiseEquiv_of_forall W hW)).1
  have hWie : IsRepresentableWith (HoldsViaSome @Etale)
      (Wi.inclusionOver ((partition.piece i).toStackOver X)).left :=
    (isRepresentableWith_etale_surjective_of_isFiberwiseEquiv _
      (inclusion_isFiberwiseEquiv_of_forall Wi hWi)).1
  obtain ⟨D, u, v, e, -, hue, hve, hue', hve', -, -⟩ :=
    pointedEtaleChartRefinement _ _ (compositionRepresentableEtale _ _ hpe hWe)
      (compositionRepresentableEtale _ _ (compositionRepresentableEtale _ _ hqe hWie) hincl)
      a c hxy
  rw [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A a ha,
    SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply C c hc,
    ← etaleStalkLengthInvariant u hue e a hue', etaleStalkLengthInvariant v hve e c hve']

private theorem fundamentalCycle_apply_eq_of_piece (i : ι) (d : ℤ)
    (W : ClosedSubstack X.X) (hW : ∀ T x, W.objects.prop T x)
    (Wi : ClosedSubstack ((partition.piece i).toStackOver X).X) (hWi : ∀ T x, Wi.objects.prop T x)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (hα : IsClosedSubstackFundamentalCycle X hX W d α)
    (β : rationalCycleGroupDMStack ((partition.piece i).toStackOver X)
      (hPiece i).1 (hPiece i).2.1 (hPiece i).2.2 d)
    (hβ : IsClosedSubstackFundamentalCycle ((partition.piece i).toStackOver X) (hPiece i) Wi d β)
    (Z : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (w : {W : IntegralClosedSubstack ((partition.piece i).toStackOver X) //
      W.dimension = WithBot.some (Int.toNat d : ℕ∞) ∧ 0 ≤ d})
    (hZ : Z.1.W ≤ partition.piece i)
    (hw : w.1.W = Z.1.W.inverseImage ((partition.piece i).inclusionOver X).left) :
    α Z = β w := by
  have leW : ∀ V : ClosedSubstack X.X, V ≤ W :=
    fun V => ClosedSubstack.le_iff.mpr fun T x _ => hW T x
  have leWi : ∀ V : ClosedSubstack ((partition.piece i).toStackOver X).X, V ≤ Wi :=
    fun V => ClosedSubstack.le_iff.mpr fun T x _ => hWi T x
  have hmax := maximal_iff_of_inverseImage hX partition hPiece i Z.1 w.1 hZ hw
  by_cases hM : ∀ Y : IntegralClosedSubstack X, Z.1.W ≤ Y.W → Y.W ≤ Z.1.W
  · obtain ⟨⟨A, hA, p, hpe, hps, a, ha⟩, hlen⟩ := (hα Z).1 ⟨leW _, fun Y _ => hM Y⟩
    obtain ⟨⟨C, hC, q, hqe, hqs, c, hc⟩, hlen'⟩ :=
      (hβ w).1 ⟨leWi _, fun Y _ => hmax.mp hM Y⟩
    rw [hlen A hA p a hpe hps ha, hlen' C hC q c hqe hqs hc]
    exact atlasLength_eq_of_piece partition hPiece i W hW Wi hWi Z.1 w.1 hZ hw A hA p hpe a ha.1 ha.2
      C hC q hqe c hc.1 hc.2
  · rw [(hα Z).2 fun h => hM fun Y => h.2 Y (leW _),
      (hβ w).2 fun h => hM (hmax.mpr fun Y => h.2 Y (leWi _))]

/-- The fundamental cycle of a stack with a finite clopen partition is the sum of the proper
pushforwards of the fundamental cycles of the pieces. -/
@[blueprint "fundamental_cycle_partition_sum"]
theorem fundamentalCycle_eq_sum_cyclePushforward_partition (d : ℤ)
    (W : ClosedSubstack X.X) (hW : ∀ T x, W.objects.prop T x)
    (Wi : ∀ i, ClosedSubstack ((partition.piece i).toStackOver X).X)
    (hWi : ∀ i T x, (Wi i).objects.prop T x)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (hα : IsClosedSubstackFundamentalCycle X hX W d α)
    (β : ∀ i, rationalCycleGroupDMStack ((partition.piece i).toStackOver X)
      (hPiece i).1 (hPiece i).2.1 (hPiece i).2.2 d)
    (hβ : ∀ i, IsClosedSubstackFundamentalCycle ((partition.piece i).toStackOver X) (hPiece i)
      (Wi i) d (β i)) :
    α = ∑ i : ι, cyclePushforward (hPiece i) hX ((partition.piece i).inclusionOver X)
      (hProper i) d (β i) := by
  classical
  ext Z
  obtain ⟨i, hi⟩ := exists_le_piece partition Z.1
  obtain ⟨w, -, -, -, hw, -, -, -, -, -, hdim⟩ :=
    exists_integralClosedSubstack_inverseImage_of_le partition i (hPiece i) Z.1 hi
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · rw [cyclePushforward_incl_apply hX partition hPiece hProper i d (β i) Z
      ⟨w, hdim.trans Z.2.1, Z.2.2⟩ hi hw]
    exact fundamentalCycle_apply_eq_of_piece hX partition hPiece i d W hW (Wi i) (hWi i) α hα
      (β i) (hβ i) Z _ hi hw
  · intro j _ hj
    exact cyclePushforward_incl_apply_eq_zero hX partition hPiece hProper j d (β j) Z
      fun h => hj (piece_unique_of_le partition Z.1 h hi)
  · exact fun h => absurd (Finset.mem_univ i) h

end

end HodgeAtoms.Stack

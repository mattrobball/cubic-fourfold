module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap
import all HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.open_immersion_pushforward_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
public import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.def.chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.def.chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

universe u

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

section api
variable {S : Scheme.{u}} {X : StackOver S} {κ₁ κ₂ : Type}
  (part₁ : ConePresentationPartition X κ₁) (part₂ : ConePresentationPartition X κ₂)

/-- API 1 (proved in overlap_api.lean) -/
theorem overlapPartition_mem_iff (i : κ₁) (j : κ₂) (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (x : ((part₁.piece i).toStackOver X).X.toSchPseudofunctor.obj T) :
    ((overlapPartition part₁ part₂ i).piece j).objects.prop T x ↔
      (part₂.piece j).objects.prop T
        ((((part₁.piece i).inclusionOver X).left.app T).toFunctor.obj x) := by
  exact ClosedSubstack.mem_inverseImage_iff (part₂.piece j) ((part₁.piece i).inclusionOver X).left T x

/-- API 2 (proved in overlap_api.lean) -/
theorem overlapPartition_exists_map (i : κ₁) (j : κ₂) :
    ∃ r : StackOver.Hom (((overlapPartition part₁ part₂ i).piece j).toStackOver
        ((part₁.piece i).toStackOver X)) ((part₂.piece j).toStackOver X),
      IsTwoCartesian r.left (((overlapPartition part₁ part₂ i).piece j).inclusionOver
          ((part₁.piece i).toStackOver X)).left
        ((part₂.piece j).inclusionOver X).left ((part₁.piece i).inclusionOver X).left := by
  obtain ⟨r, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian
    ((part₁.piece i).inclusionOver X) (part₂.piece j)
  exact ⟨r, sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩

/-- The map from an overlap piece to the second piece commutes with the two inclusions into the
ambient stack on the nose, and is a representable open immersion. -/
theorem overlapPartition_exists_open_map (i : κ₁) (j : κ₂) :
    ∃ r : StackOver.Hom (((overlapPartition part₁ part₂ i).piece j).toStackOver
        ((part₁.piece i).toStackOver X)) ((part₂.piece j).toStackOver X),
      CategoryStruct.comp (obj := StackInGroupoids.{u}) r.left
          ((part₂.piece j).inclusionOver X).left =
        CategoryStruct.comp (obj := StackInGroupoids.{u})
          (((overlapPartition part₁ part₂ i).piece j).inclusionOver
            ((part₁.piece i).toStackOver X)).left ((part₁.piece i).inclusionOver X).left ∧
      representableOpenImmersion ((part₂.piece j).toStackOver X).X.toSchPseudofunctor
        (((overlapPartition part₁ part₂ i).piece j).toStackOver
          ((part₁.piece i).toStackOver X)).X.toSchPseudofunctor r.left := by
  have e : CategoryStruct.comp (obj := StackInGroupoids.{u}) (overlapMapToSecond part₁ part₂ i j)
        ((part₂.piece j).inclusionOver X).left =
      CategoryStruct.comp (obj := StackInGroupoids.{u})
        ((overlapSubstack part₁ part₂ i j).inclusionOver ((part₁.piece i).toStackOver X)).left
        ((part₁.piece i).inclusionOver X).left := by
    unfold overlapMapToSecond
    exact ClosedSubstack.lift_comp_inclusion _ _ _
  refine ⟨CategoryTheory.Over.homMk (overlapMapToSecond part₁ part₂ i j) ?_, e,
    overlapMapToSecond_openImmersion part₁ part₂ i j⟩
  exact congrArg (fun q => CategoryStruct.comp (obj := StackInGroupoids.{u}) q X.toBase) e

/-- API 3 (proved in overlap_api.lean) -/
theorem overlapPartition_DM (hPiece₁ : ∀ i : κ₁, DM ((part₁.piece i).toStackOver X))
    (i : κ₁) (j : κ₂) :
    DM (((overlapPartition part₁ part₂ i).piece j).toStackOver
      ((part₁.piece i).toStackOver X)) := by
  exact overlap_DM part₁ part₂ hPiece₁ i j
end api

end HodgeAtoms.Stack

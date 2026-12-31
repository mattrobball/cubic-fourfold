module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_closed_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.separated_of_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.Concepts.piecewise_bf_closed_finite
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms.Stack

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- The overlap of two pieces of (possibly different) clopen partitions, as a closed substack
of the first piece: the inverse image of the second piece along the first inclusion. -/
@[blueprint "piecewise_bf_overlap_substack"]
def overlapSubstack {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂) (i : κ₁) (j : κ₂) :
    ClosedSubstack ((part₁.piece i).toStackOver X).X :=
  (part₂.piece j).inverseImage ((part₁.piece i).inclusionOver X).left

/-- The canonical map from an overlap piece to the second piece: the lift of the composite
inclusion into the ambient stack to the closed substack of the second piece. -/
@[blueprint "piecewise_bf_overlap_map_second"]
def overlapMapToSecond {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂) (i : κ₁) (j : κ₂) :
    StackInGroupoids.Hom (overlapSubstack part₁ part₂ i j).toStack
      ((part₂.piece j).toStack) :=
  letI : (overlapSubstack part₁ part₂ i j).objects.IsClosedUnderMapObj :=
    (overlapSubstack part₁ part₂ i j).isClosedUnderMapObj
  (part₂.piece j).lift
    ((overlapSubstack part₁ part₂ i j).objects.ι.vcomp
      ((part₁.piece i).inclusionOver X).left)
    (fun (T : LocallyDiscrete Schemeᵒᵖ)
      (w : (overlapSubstack part₁ part₂ i j).objects.fullsubcategory.obj T) =>
      (ClosedSubstack.mem_inverseImage_iff (part₂.piece j)
        ((part₁.piece i).inclusionOver X).left T w.obj).mp w.property)


/-- The overlap square (inclusion into the first piece, map to the second piece, the two
inclusions into the ambient stack) is 2-Cartesian. -/
@[blueprint "piecewise_bf_overlap_two_cartesian"]
theorem overlap_isTwoCartesian {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂) (i : κ₁) (j : κ₂) :
    IsTwoCartesian (((overlapSubstack part₁ part₂ i j).inclusionOver
        ((part₁.piece i).toStackOver X)).left)
      (overlapMapToSecond part₁ part₂ i j)
      ((part₁.piece i).inclusionOver X).left ((part₂.piece j).inclusionOver X).left := by
  have h := cartier_inverseImage_lift_isTwoCartesian ((part₁.piece i).inclusionOver X)
    (part₂.piece j)
  exact isTwoCartesian_swap h

/-- The canonical map from an overlap piece to the second piece is a representable open
immersion. -/
@[blueprint "piecewise_bf_overlap_map_second_open_immersion"]
theorem overlapMapToSecond_openImmersion {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂) (i : κ₁) (j : κ₂) :
    representableOpenImmersion ((part₂.piece j).toStackOver X).X.toSchPseudofunctor
      ((overlapSubstack part₁ part₂ i j).toStackOver
        ((part₁.piece i).toStackOver X)).X.toSchPseudofunctor
      (overlapMapToSecond part₁ part₂ i j) :=
  representableOpenImmersion_of_twoCartesian
    (isTwoCartesian_swap (overlap_isTwoCartesian part₁ part₂ i j)) (part₁.isOpen i)

/-- The overlaps of the pieces of a second clopen partition with a fixed piece of the first
form a clopen partition of that piece. -/
@[blueprint "piecewise_bf_overlap_partition"]
def overlapPartition {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂) (i : κ₁) :
    ConePresentationPartition ((part₁.piece i).toStackOver X) κ₂ where
  piece j := overlapSubstack part₁ part₂ i j
  isOpen j := HodgeAtoms.Stack.representableOpenImmersion_of_twoCartesian
    (overlap_isTwoCartesian part₁ part₂ i j) (part₂.isOpen j)
  disjoint := by
    intro j₁ j₂ hj
    rw [Set.disjoint_left]
    rintro y ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
    induction w₁ using Quot.ind with
    | mk a₁ =>
      induction w₂ using Quot.ind with
      | mk a₂ =>
        have h₁ : (points_map_continuous ((part₁.piece i).inclusionOver X).left).choose
            ((points_map_continuous
              (((overlapSubstack part₁ part₂ i j₁).inclusionOver ((part₁.piece i).toStackOver X)).left)).choose
              (Quot.mk _ ⟨a₁.S, a₁.isSpecOfField, a₁.x⟩)) ∈
            Set.range (points_map_continuous ((part₂.piece j₁).inclusionOver X).left).choose := by
          refine ⟨Quot.mk _ ⟨a₁.S, a₁.isSpecOfField,
            ⟨(((part₁.piece i).inclusionOver X).left.app ⟨op a₁.S⟩).toFunctor.obj a₁.x.obj,
              (ClosedSubstack.mem_inverseImage_iff (part₂.piece j₁)
                ((part₁.piece i).inclusionOver X).left ⟨op a₁.S⟩ a₁.x.obj).mp a₁.x.property⟩⟩, ?_⟩
          exact (pointsMap_mk ((part₂.piece j₁).inclusionOver X).left a₁.S a₁.isSpecOfField _).trans
            ((pointsMap_mk ((part₁.piece i).inclusionOver X).left a₁.S a₁.isSpecOfField a₁.x.obj).symm.trans
              (congrArg _ (pointsMap_mk
                (((overlapSubstack part₁ part₂ i j₁).inclusionOver ((part₁.piece i).toStackOver X)).left)
                a₁.S a₁.isSpecOfField a₁.x).symm))
        have h₂ : (points_map_continuous ((part₁.piece i).inclusionOver X).left).choose
            ((points_map_continuous
              (((overlapSubstack part₁ part₂ i j₁).inclusionOver ((part₁.piece i).toStackOver X)).left)).choose
              (Quot.mk _ ⟨a₁.S, a₁.isSpecOfField, a₁.x⟩)) ∈
            Set.range (points_map_continuous ((part₂.piece j₂).inclusionOver X).left).choose := by
          rw [← hw₂]
          refine ⟨Quot.mk _ ⟨a₂.S, a₂.isSpecOfField,
            ⟨(((part₁.piece i).inclusionOver X).left.app ⟨op a₂.S⟩).toFunctor.obj a₂.x.obj,
              (ClosedSubstack.mem_inverseImage_iff (part₂.piece j₂)
                ((part₁.piece i).inclusionOver X).left ⟨op a₂.S⟩ a₂.x.obj).mp a₂.x.property⟩⟩, ?_⟩
          exact (pointsMap_mk ((part₂.piece j₂).inclusionOver X).left a₂.S a₂.isSpecOfField _).trans
            ((pointsMap_mk ((part₁.piece i).inclusionOver X).left a₂.S a₂.isSpecOfField a₂.x.obj).symm.trans
              (congrArg _ (pointsMap_mk
                (((overlapSubstack part₁ part₂ i j₂).inclusionOver ((part₁.piece i).toStackOver X)).left)
                a₂.S a₂.isSpecOfField a₂.x).symm))
        exact Set.disjoint_left.mp (part₂.disjoint hj) h₁ h₂
  covers := by
    apply Set.eq_univ_of_forall
    intro y
    have hyX := Set.eq_univ_iff_forall.mp part₂.covers
      ((points_map_continuous ((part₁.piece i).inclusionOver X).left).choose y)
    obtain ⟨j, z, hz⟩ := Set.mem_iUnion.mp hyX
    induction y using Quot.ind with
    | mk a =>
      induction z using Quot.ind with
      | mk b =>
        have hpt : (Quot.mk _ ⟨a.S, a.isSpecOfField,
            (((part₁.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
            dmFiniteTypeProperStacks.points X.X) =
            Quot.mk _ ⟨b.S, b.isSpecOfField, b.x.obj⟩ :=
          (pointsMap_mk ((part₁.piece i).inclusionOver X).left a.S a.isSpecOfField a.x).symm.trans
            (hz.symm.trans (pointsMap_mk ((part₂.piece j).inclusionOver X).left b.S b.isSpecOfField b.x))
        have hmem : (part₂.piece j).objects.prop ⟨op a.S⟩
            ((((part₁.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x) :=
          ClosedSubstack.mem_of_points_eq (part₂.piece j)
            ⟨a.S, a.isSpecOfField,
              (((part₁.piece i).inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩
            ⟨b.S, b.isSpecOfField, b.x.obj⟩ hpt b.x.property
        refine Set.mem_iUnion.mpr ⟨j, ?_⟩
        refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x,
          (ClosedSubstack.mem_inverseImage_iff (part₂.piece j)
            ((part₁.piece i).inclusionOver X).left ⟨op a.S⟩ a.x).mpr hmem⟩⟩, ?_⟩
        exact pointsMap_mk
          (((overlapSubstack part₁ part₂ i j).inclusionOver ((part₁.piece i).toStackOver X)).left)
          a.S a.isSpecOfField _

/-- An overlap piece, as a stack over the base, is Deligne–Mumford separated of finite type
when the first piece is. -/
@[blueprint "piecewise_bf_overlap_dm"]
theorem overlap_DM {S : Scheme} {X : StackOver S}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂)
    (hPiece₁ : ∀ i : κ₁, DM ((part₁.piece i).toStackOver X))
    (i : κ₁) (j : κ₂) :
    DM ((overlapSubstack part₁ part₂ i j).toStackOver ((part₁.piece i).toStackOver X)) := by
  have hdm := chowLocalizationClosedDM ((part₁.piece i).toStackOver X)
    (overlapSubstack part₁ part₂ i j) (hPiece₁ i).1
  have hsep : dmFiniteTypeProperStacks.IsSeparatedStack
      ((overlapSubstack part₁ part₂ i j).toStackOver ((part₁.piece i).toStackOver X)) :=
    isSeparatedStack_of_fibrewiseFullyFaithful
      (((overlapSubstack part₁ part₂ i j).inclusionOver ((part₁.piece i).toStackOver X)).left)
      (fun b => ObjectProperty.fullyFaithfulι _)
      (hPiece₁ i).2.1 hdm.isAlgebraicStack (fun T x => rfl)
  exact ⟨hdm, hsep, closedSubstackToStackOver_isFiniteType _ (hPiece₁ i).2.2 _ hsep⟩

/-- The inclusion of an overlap into the ambient stack, factored through the first piece,
is proper when the first piece inclusion is proper. -/
@[blueprint "piecewise_bf_overlap_proper"]
theorem overlap_proper {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {κ₁ κ₂ : Type} (part₁ : ConePresentationPartition X κ₁)
    (part₂ : ConePresentationPartition X κ₂)
    (hX : DM X)
    (hPiece₁ : ∀ i : κ₁, DM ((part₁.piece i).toStackOver X))
    (hProper₁ : ∀ i : κ₁,
      IsProperMorphismDMStacks (hPiece₁ i) hX ((part₁.piece i).inclusionOver X))
    (i : κ₁) (j : κ₂)
    (hW : DM ((overlapSubstack part₁ part₂ i j).toStackOver
      ((part₁.piece i).toStackOver X))) :
    IsProperMorphismDMStacks hW hX
      (show ((overlapSubstack part₁ part₂ i j).toStackOver
          ((part₁.piece i).toStackOver X)).toOver ⟶ X.toOver from
        ((overlapSubstack part₁ part₂ i j).inclusionOver
          ((part₁.piece i).toStackOver X)) ≫ ((part₁.piece i).inclusionOver X)) :=
  dmStackProperComposition hW (hPiece₁ i) hX _ _
    (closedSubstack_inclusionOver_isProper (hPiece₁ i) _ hW) (hProper₁ i)

end HodgeAtoms.Stack

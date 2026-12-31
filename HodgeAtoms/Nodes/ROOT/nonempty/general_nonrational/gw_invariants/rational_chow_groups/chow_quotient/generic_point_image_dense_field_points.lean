module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».chow.stack_points.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The image of the generic point of `W` under a morphism `q : W -> V` whose
field-valued points have dense image in the points of `V` is the generic
point of `V`: the point map of `q` is continuous and has dense range. -/
@[blueprint "generic_point_image_dense_field_points"]
theorem genericPoint_image_denseFieldPoints {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U : Scheme.{u})
    (aW : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (F : Type u) [Field F]
    (tW : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) (schemeStack U))
    (hgen : closure {StackPoints.ofScheme (tW.vcomp aW) (IsLocalRing.closedPoint F)} =
      Set.univ) :
    closure {StackPoints.ofScheme ((tW.vcomp aW).vcomp q.left) (IsLocalRing.closedPoint F)} = Set.univ := by
  classical
  obtain ⟨f, hfcont, hfform⟩ := stackPoints_map_continuous q.left
  have hf_eq : f = stackPointsMap q.left := by
    funext x
    obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
    exact (hfform a).trans (stackPointsMap_mk q.left a.S a.isSpecOfField a.x).symm
  have hcont : @Continuous _ _
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (stackPointsMap q.left) := hf_eq ▸ hfcont
  have hpoint : StackPoints.ofScheme ((tW.vcomp aW).vcomp q.left)
        (IsLocalRing.closedPoint F) =
      stackPointsMap q.left
        (StackPoints.ofScheme (tW.vcomp aW) (IsLocalRing.closedPoint F)) :=
    (stackPointsMap_ofScheme_comp (tW.vcomp aW) q.left
      (IsLocalRing.closedPoint F)).symm
  rw [hpoint]
  have hgen' : IsGenericPoint
      (StackPoints.ofScheme (tW.vcomp aW) (IsLocalRing.closedPoint F)) Set.univ :=
    hgen
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have himage := hgen'.image hcont
  have hrange : Set.range (stackPointsMap q.left) =
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := StackPoints.exists_rep x
      exact ⟨a, stackPointsMap_mk q.left a.S a.isSpecOfField a.x⟩
    · rintro ⟨a, rfl⟩
      exact ⟨Quot.mk _ a, stackPointsMap_mk q.left a.S a.isSpecOfField a.x⟩
  have hdense_range : @Dense _
      (dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver X).toOver.left)
      (Set.range (stackPointsMap q.left)) := by
    rw [hrange]
    exact hdense
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (V.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have h2 : @closure _
      (dmFiniteTypeProperStacks.pointsTopology (V.W.toStackOver X).toOver.left)
      (stackPointsMap q.left '' Set.univ) = Set.univ := by
    rw [Set.image_univ]
    exact hdense_range.closure_eq
  exact himage.trans h2

end HodgeAtoms.Stack

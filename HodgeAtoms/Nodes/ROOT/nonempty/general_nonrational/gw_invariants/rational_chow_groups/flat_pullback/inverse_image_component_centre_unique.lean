module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A reduced inverse-image component of a flat morphism has a unique centre: if `Z` is a
reduced irreducible component of the inverse images of both `V` and `V'`, then `V = V'`.
The centre is the reduced closure of the image of the generic point of `Z`, which flat
domination (`flat_components_dominate`) identifies with both `V` and `V'`. -/
@[blueprint "dm_stack_inverse_image_component_centre_unique"]
theorem inverse_image_component_centre_unique {B : Scheme.{u}} [IsLocallyNoetherian B]
    {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (V V' : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) (hZ' : IsInverseImageComponent f V' Z) :
    V = V' := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let φ : StackInGroupoids.Hom Z.W.toStack Y.X := (Z.W.inclusionOver X).left.vcomp f.left
  obtain ⟨g, hgc, hg⟩ := exists_continuous_points_map_mk φ
  obtain ⟨z, hz⟩ := integral_points_generic Z
  -- The reduced closure of the image of the generic point contains the image of Z.
  let C := closure ({g z} : Set (dmFiniteTypeProperStacks.points Y.X))
  have hC : ∀ x, g x ∈ C := by
    intro x
    have h := image_closure_subset_closure_image (s := {z}) hgc
    rw [Set.image_singleton, hz.def] at h
    exact h (Set.mem_image_of_mem g (Set.mem_univ x))
  obtain ⟨W, hW⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible Y hY C
    isClosed_closure isIrreducible_singleton.closure
  have hZW : IsContainedInInverseImage f.left W.W Z.W := by
    refine (isContainedInInverseImage_iff _ _ _).mpr fun T x hx =>
      (inverseImage_prop_iff f.left W.W.objects T x).mpr ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints Z φ W.W (fun a =>
      (hW ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
        (hg a ▸ hC (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T ⟨x, hx⟩
  have key : ∀ (U : IntegralClosedSubstack Y), IsInverseImageComponent f U Z → W.W = U.W := by
    intro U hZU
    let : TopologicalSpace (dmFiniteTypeProperStacks.points U.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hmem : ∀ T (z : Z.W.toStack.toSchPseudofunctor.obj T),
        U.W.objects.prop T ((φ.app T).toFunctor.obj z) :=
      fun T z => isContainedInInverseImage_apply hZU.isContainedInInverseImage T z.obj
        z.property
    let r := Z.W.liftOver U.W f hmem
    have hfac : r.left.vcomp (U.W.inclusionOver Y).left = φ :=
      U.W.lift_comp_inclusion φ hmem
    obtain ⟨i, hi, hi'⟩ := U.W.exists_isClosedEmbedding_points
    obtain ⟨⟨L, hL, a⟩, ha⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from z)
    let b := (r.left.app ⟨op L⟩).toFunctor.obj a
    have hb : b.obj = (φ.app ⟨op L⟩).toFunctor.obj a :=
      congrArg (fun ψ : StackInGroupoids.Hom Z.W.toStack Y.X =>
        (ψ.app ⟨op L⟩).toFunctor.obj a) hfac
    let v : dmFiniteTypeProperStacks.points U.W.toStack := Quot.mk _ ⟨L, hL, b⟩
    have hv : i v = g z := by
      refine (hi' ⟨L, hL, b⟩).trans ?_
      refine Eq.trans ?_ ((hg ⟨L, hL, a⟩).symm.trans (congrArg g ha))
      exact congrArg (fun y => (Quot.mk _ ⟨L, hL, y⟩ : StackPoints Y.X)) hb
    -- The closure is inside the closed image of U, so flat domination gives equality.
    have hCV : C ⊆ Set.range i :=
      closure_minimal (Set.singleton_subset_iff.mpr ⟨v, hv⟩) hi.isClosed_range
    have hWU : W.W ≤ U.W := by
      refine ClosedSubstack.le_iff.mpr fun T x hx =>
        IntegralClosedSubstack.map_mem_of_fieldPoints W (W.W.inclusionOver Y).left U.W
          (fun c => ?_) T ⟨x, hx⟩
      obtain ⟨q, hq⟩ := hCV ((hW ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
      obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints U.W.toStack from q)
      exact U.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S, hS, d.obj⟩
        (hq.symm.trans ((congrArg i hd.symm).trans (hi' ⟨S, hS, d⟩))) d.property
    have hUW := (flat_components_dominate hX hY f hf U Z hZU W.W hWU).resolve_right
      (fun h => h hZW)
    exact le_antisymm hWU hUW
  exact integralClosedSubstack_eq_of_W_eq ((key V hZ).symm.trans (key V' hZ'))

end HodgeAtoms.Stack

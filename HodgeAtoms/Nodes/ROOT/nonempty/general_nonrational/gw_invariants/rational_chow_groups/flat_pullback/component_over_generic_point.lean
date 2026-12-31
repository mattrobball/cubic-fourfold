module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.liftOver
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack contained in the inverse image and dominating `V` has a field
point of the scheme-theoretic inverse image whose X-component class is a witnessed generic point
of the substack and whose V-component class is the given generic point of `V`. -/
@[blueprint "dm_stack_inverse_image_component_over_generic_point"]
theorem inverse_image_component_over_generic_point
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (L₀ : Scheme.{u}) (hL₀ : IsSpecOfField L₀)
    (y : V.W.toStack.toSchPseudofunctor.obj (.mk (op L₀)))
    (hη : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (show dmFiniteTypeProperStacks.points V.W.toStack from
        Quot.mk _ ⟨L₀, hL₀, y⟩) Set.univ)
    (Z : IntegralClosedSubstack X) (hZ : IsContainedInInverseImage f.left V.W Z.W)
    (hZdom : ∀ (W : ClosedSubstack Y.X), W ≤ V.W →
      V.W ≤ W ∨ ¬ IsContainedInInverseImage f.left W Z.W) :
    ∃ (L : Scheme.{u}) (hL : IsSpecOfField L)
      (w : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (V.W.inclusionOver Y).left).obj
        (.mk (op L))),
      (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack) (x : T),
        @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
          (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x) Set.univ ∧
        dmFiniteTypeProperStacks.pointOfScheme X.X T
          (t.vcomp (Z.W.inclusionOver X).left) x =
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨L, hL, w.fst⟩)) ∧
      ((show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨L, hL, w.snd⟩) =
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨L₀, hL₀, y⟩)) := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  let φ : StackInGroupoids.Hom Z.W.toStack Y.X := (Z.W.inclusionOver X).left.vcomp f.left
  have hmem : ∀ T (z : Z.W.toStack.toSchPseudofunctor.obj T),
      V.W.objects.prop T ((φ.app T).toFunctor.obj z) :=
    fun T z => isContainedInInverseImage_apply hZ T z.obj z.property
  let r := Z.W.liftOver V.W f hmem
  have hfac : r.left.vcomp (V.W.inclusionOver Y).left = φ :=
    V.W.lift_comp_inclusion φ hmem
  obtain ⟨g, hgc, hg⟩ := exists_continuous_points_map_mk φ
  obtain ⟨i, hi, hi'⟩ := V.W.exists_isClosedEmbedding_points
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
  obtain ⟨⟨L, hL, a⟩, ha⟩ := Quot.exists_rep (show StackPoints Z.W.toStack from z)
  let b := (r.left.app ⟨op L⟩).toFunctor.obj a
  have hb : b.obj = (φ.app ⟨op L⟩).toFunctor.obj a :=
    congrArg (fun ψ : StackInGroupoids.Hom Z.W.toStack Y.X =>
      (ψ.app ⟨op L⟩).toFunctor.obj a) hfac
  let v : dmFiniteTypeProperStacks.points V.W.toStack := Quot.mk _ ⟨L, hL, b⟩
  have hv : i v = g z := by
    refine (hi' ⟨L, hL, b⟩).trans ?_
    refine Eq.trans ?_ ((hg ⟨L, hL, a⟩).symm.trans (congrArg g ha))
    exact congrArg (fun y => (Quot.mk _ ⟨L, hL, y⟩ : StackPoints Y.X)) hb
  -- The closure is inside the closed image of V, so dominance gives the opposite inclusion.
  have hCV : C ⊆ Set.range i :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨v, hv⟩) hi.isClosed_range
  have hWV : W.W ≤ V.W := by
    refine ClosedSubstack.le_iff.mpr fun T x hx =>
      IntegralClosedSubstack.map_mem_of_fieldPoints W (W.W.inclusionOver Y).left V.W (fun c => ?_) T ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hCV ((hW ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    exact V.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S, hS, d.obj⟩
      (hq.symm.trans ((congrArg i hd.symm).trans (hi' ⟨S, hS, d⟩))) d.property
  have hVW := (hZdom W.W hWV).resolve_right (fun h => h hZW)
  have hvgen : IsGenericPoint v Set.univ := by
    rw [IsGenericPoint, hi.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hv]
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints V.W.toStack from q)
    have hq : i q ∈ C := by
      rw [(congrArg i hd.symm).trans (hi' ⟨S, hS, d⟩)]
      exact (hW ⟨S, hS, d.obj⟩).mp (ClosedSubstack.le_iff.mp hVW _ _ d.property)
    exact hq
  -- Witness the generic point of Z by a scheme point of an atlas.
  obtain ⟨T, t, he, hs⟩ := Z.etaleAtlas_exists
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    refine ⟨he.1, he.2.1, fun U u => ?_⟩
    obtain ⟨R, π, hπ⟩ := he.2.2 U u
    exact ⟨R, π, by have := hπ; infer_instance⟩
  obtain ⟨x, hx⟩ := smoothAtlas_pointOfScheme_surjective Z.W.toStack ⟨T, t, hsm, hs⟩ z
  have hx₀ : dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x = z := hx
  refine ⟨L, hL, ⟨a.obj, b, eqToIso hb.symm⟩, ⟨T, t, x, ?_, ?_⟩, ?_⟩
  · rw [hx₀]
    exact hz
  · have hx' : StackPoints.ofScheme t x = z :=
      (dmFiniteTypeProperStacks_pointOfScheme t x).symm.trans hx
    exact (dmFiniteTypeProperStacks_pointOfScheme _ _).trans
      ((stackPointsMap_ofScheme_comp t (Z.W.inclusionOver X).left x).symm.trans
        ((congrArg (stackPointsMap (Z.W.inclusionOver X).left) (hx'.trans ha.symm)).trans
          (stackPointsMap_mk (Z.W.inclusionOver X).left L hL a)))
  · exact stackPoints_generic_eq_qs_base (V.W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y V) _ _ hvgen hη

end HodgeAtoms.Stack

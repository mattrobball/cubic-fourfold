module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import Mathlib.Topology.Irreducible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A maximal integral closed substack inside `W` is an irreducible component of the point image
of `W`. -/
@[blueprint "dm_closed_substack_maximal_points_component"]
theorem maximalIntegralSubstack_points_component
    {B : Scheme.{u}} {X : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (Z : IntegralClosedSubstack X)
    (hZW : Z.W ≤ W)
    (hmax : ∀ Y : IntegralClosedSubstack X, Y.W ≤ W → Z.W ≤ Y.W → Y.W ≤ Z.W) :
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    ∃ C ∈ irreducibleComponents (Set.range W.pointsMap),
      Set.range Z.W.pointsMap =
        Subtype.val '' C := by
  let : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have hZclosed : IsClosed (Set.range Z.W.pointsMap) := by
    exact ClosedSubstack.pointsMap_isClosed_range Z.W
  have hZirreducible : IsIrreducible (Set.range Z.W.pointsMap) := by
    let : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    have hsource : IsIrreducible
        (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) :=
      Z.irreducible.isIrreducible_univ
    have hcont : Continuous Z.W.pointsMap :=
      (ClosedSubstack.pointsMap_embedding Z.W).continuous
    have hrange : Set.range Z.W.pointsMap = Z.W.pointsMap '' Set.univ := by
      ext x
      simp
    rw [hrange]
    exact hsource.image Z.W.pointsMap hcont.continuousOn
  have hZsubset : Set.range Z.W.pointsMap ⊆ Set.range W.pointsMap := by
    rintro q ⟨p, rfl⟩
    induction p using Quot.ind with
    | _ a =>
      have ha : W.objects.prop ⟨op a.S⟩ a.x.obj :=
        (ClosedSubstack.le_iff.mp hZW) _ _ a.x.property
      refine ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, ⟨a.x.obj, ha⟩⟩, ?_⟩
      rfl
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let f : dmFiniteTypeProperStacks.points Z.W.toStack → Set.range W.pointsMap :=
    fun p => ⟨Z.W.pointsMap p, hZsubset ⟨p, rfl⟩⟩
  have hfcont : Continuous f := by
    exact (ClosedSubstack.pointsMap_embedding Z.W).continuous.subtype_mk
      (fun p => hZsubset ⟨p, rfl⟩)
  let C : Set (Set.range W.pointsMap) := Set.range f
  have hCset : C = Subtype.val ⁻¹' Set.range Z.W.pointsMap := by
    ext q
    constructor
    · rintro ⟨p, hp⟩
      have hp' : Z.W.pointsMap p = q.1 := congrArg Subtype.val hp
      exact ⟨p, hp'⟩
    · rintro ⟨p, hp⟩
      refine ⟨p, ?_⟩
      apply Subtype.ext
      exact hp
  have hCclosed : IsClosed C := by
    rw [hCset]
    exact hZclosed.preimage continuous_subtypeVal
  have hCirr : IsIrreducible C := by
    have hUniv : IsIrreducible
        (Set.univ : Set (dmFiniteTypeProperStacks.points Z.W.toStack)) :=
      Z.irreducible.isIrreducible_univ
    simpa only [Set.image_univ] using hUniv.image f hfcont.continuousOn
  have hCmaximal : Maximal
      (fun s : Set (Set.range W.pointsMap) => IsClosed s ∧ IsIrreducible s) C := by
    refine ⟨⟨hCclosed, hCirr⟩, ?_⟩
    intro D hCD hD
    let T : Set (dmFiniteTypeProperStacks.points X.X) := Subtype.val '' D
    have hWclosed : IsClosed (Set.range W.pointsMap) :=
      ClosedSubstack.pointsMap_isClosed_range W
    have hWembed : Topology.IsClosedEmbedding
        (Subtype.val : Set.range W.pointsMap → dmFiniteTypeProperStacks.points X.X) :=
      hWclosed.isClosedEmbedding_subtypeVal
    have hTclosed : IsClosed T := by
      change IsClosed (Subtype.val '' D)
      exact (hWembed.isClosed_iff_image_isClosed).mp hCD.1
    have hTirr : IsIrreducible T := by
      change IsIrreducible (Subtype.val '' D)
      exact hCD.2.image Subtype.val hWembed.continuous.continuousOn
    have hTsub : T ⊆ Set.range W.pointsMap := by
      rintro x ⟨q, hq, rfl⟩
      exact q.property
    obtain ⟨Y, hYpoints⟩ :=
      HodgeAtoms.Stack.exists_integralClosedSubstack_of_isClosed_of_isIrreducible
        X hX T hTclosed hTirr
    let iY : StackInGroupoids.Hom Y.W.toStack X.X := by
      letI : Y.W.objects.IsClosedUnderMapObj := Y.W.isClosedUnderMapObj
      exact Y.W.objects.ι
    have hfieldY : ∀ a : StackFieldPoint Y.W.toStack.toSchPseudofunctor,
        W.objects.prop ⟨op a.S⟩ ((iY.app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      let aX : StackFieldPoint X.X.toSchPseudofunctor :=
        ⟨a.S, a.isSpecOfField, (iY.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      have haT := (hYpoints aX).mp a.x.property
      obtain ⟨p, hp⟩ := hTsub haT
      revert hp
      induction p using Quot.ind with
      | _ b =>
        intro hp
        let bX : StackFieldPoint X.X.toSchPseudofunctor :=
          ⟨b.S, b.isSpecOfField, b.x.obj⟩
        exact W.mem_of_points_eq aX bX hp.symm b.x.property
    have hYW : Y.W ≤ W := by
      apply ClosedSubstack.le_iff.mpr
      intro S x hx
      simpa [iY] using
        HodgeAtoms.Stack.IntegralClosedSubstack.map_mem_of_fieldPoints
          Y iY W hfieldY S ⟨x, hx⟩
    let iZ : StackInGroupoids.Hom Z.W.toStack X.X := by
      letI : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
      exact Z.W.objects.ι
    have hfieldZ : ∀ a : StackFieldPoint Z.W.toStack.toSchPseudofunctor,
        Y.W.objects.prop ⟨op a.S⟩ ((iZ.app ⟨op a.S⟩).toFunctor.obj a.x) := by
      intro a
      let aX : StackFieldPoint X.X.toSchPseudofunctor :=
        ⟨a.S, a.isSpecOfField, (iZ.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      let p : dmFiniteTypeProperStacks.points Z.W.toStack :=
        Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩
      have hpD : f p ∈ D := hD (Set.mem_range_self p)
      have hpT : (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨aX.S, aX.isSpecOfField, aX.x⟩) ∈ T := by
        exact ⟨f p, hpD, rfl⟩
      exact (hYpoints aX).mpr hpT
    have hZY : Z.W ≤ Y.W := by
      apply ClosedSubstack.le_iff.mpr
      intro S x hx
      simpa [iZ] using
        HodgeAtoms.Stack.IntegralClosedSubstack.map_mem_of_fieldPoints
          Z iZ Y.W hfieldZ S ⟨x, hx⟩
    have hYZ : Y.W ≤ Z.W := hmax Y hYW hZY
    have hDC : D ⊆ C := by
      intro q hq
      rw [hCset]
      change q.1 ∈ Set.range Z.W.pointsMap
      have hqT : q.1 ∈ T := ⟨q, hq, rfl⟩
      revert hqT
      induction q.1 using Quot.ind with
      | _ a =>
        intro hqT
        let aX : StackFieldPoint X.X.toSchPseudofunctor :=
          ⟨a.S, a.isSpecOfField, a.x⟩
        have haT : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨aX.S, aX.isSpecOfField, aX.x⟩) ∈ T := by
          simpa [aX] using hqT
        have haY : Y.W.objects.prop ⟨op aX.S⟩ aX.x :=
          (hYpoints aX).mpr haT
        have haZ : Z.W.objects.prop ⟨op aX.S⟩ aX.x :=
          (ClosedSubstack.le_iff.mp hYZ) _ _ haY
        have hpointZ : (show dmFiniteTypeProperStacks.points X.X from
            Quot.mk _ ⟨aX.S, aX.isSpecOfField, aX.x⟩) ∈ Set.range Z.W.pointsMap := by
          refine ⟨Quot.mk _ ⟨aX.S, aX.isSpecOfField, ⟨aX.x, haZ⟩⟩, ?_⟩
          rfl
        exact hpointZ
    exact hDC
  have hCmem : C ∈ irreducibleComponents (Set.range W.pointsMap) := by
    rw [irreducibleComponents_eq_maximals_closed]
    exact hCmaximal
  have hCeq : Set.range Z.W.pointsMap = Subtype.val '' C := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨f p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [hCset] at hq
      exact hq
  exact ⟨C, hCmem, hCeq⟩

end HodgeAtoms.Stack

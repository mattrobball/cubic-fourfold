module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_delta_dimension_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.IntegralClosedSubspaceMaps
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ClosedSubspaceCyclePushforward

/-!
# Integral closed substacks of one stack correspond to integral closed subspaces of its coarse space

One-stack step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
given a separated finite-type Deligne-Mumford stack `X` over `Spec K`, a dimension situation
`D` over a field with the Jacobson property and dimension function vanishing at closed points,
a good algebraic space `X'` over `D`, and a homeomorphism `eX` of point spaces, the integral
closed substacks of `X` of dimension `k` correspond bijectively to the integral closed
subspaces of `X'` of δ-dimension `k`, the subspace attached to `W` having point set the closure
of the image of `|W|`. The forward map takes the closure of the image (an irreducible closed
point set, since `|W|` is irreducible) to the integral closed subspace on that set; its
δ-dimension is `k` by `space_coarse_delta_dimension_eq`. The inverse takes the preimage of the
point set of a subspace, an irreducible closed subset of `|X|`, to the integral closed
substack on it (`exists_integral_closed_substack_of_isClosed_of_isIrreducible`); the two maps
are inverse because integral closed subspaces, and integral closed substacks via their field
points, are determined by their point sets.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- Integral closed substacks of `X` of dimension `k` correspond to integral closed subspaces
of the good space `X'` of δ-dimension `k`: see the file docstring. -/
@[blueprint "space_coarse_subspace_equiv"]
theorem coarseSubspaceEquiv {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (hX' : D.IsGood sX')
    (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
    (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
      (fun T : Scheme.{u} => JacobsonSpace T))
    (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
        D.delta b = 0)
    (k : ℤ) :
    ∃ ι : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
      {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k},
      ∀ w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (ι w).1.subspace =
          closure (⇑eX '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have halg : Stacks.AlgebraicGeometry.IsAlgebraicSpace D.site D.base D.base_mem X' := hX'.1
  have hdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem X' :=
    D.isDecentSpace_of_isGood sX' hX'
  -- A field point of `X` lies in the range of the inclusion of `V` iff its object lies in `V`.
  have hmem_range : ∀ (V : IntegralClosedSubstack X)
      (a : StackFieldPoint X.X.toSchPseudofunctor),
      ((show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range (HodgeAtoms.Stack.stackPointsMap (V.W.inclusionOver X).left)) ↔
      V.W.objects.prop ⟨op a.S⟩ a.x := by
    intro V a
    constructor
    · rintro ⟨y, hy⟩
      induction y using Quot.ind with
      | _ b =>
        rw [HodgeAtoms.Stack.stackPointsMap_mk] at hy
        exact ClosedSubstack.mem_of_points_eq V.W a ⟨b.S, b.isSpecOfField,
          ((V.W.inclusionOver X).left.app ⟨op b.S⟩).toFunctor.obj b.x⟩ hy.symm
          (show V.W.objects.prop ⟨op b.S⟩ b.x.obj from b.x.property)
    · intro ha
      exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, (⟨a.x, ha⟩ :
          V.W.toStack.toSchPseudofunctor.obj ⟨op a.S⟩)⟩,
        HodgeAtoms.Stack.stackPointsMap_mk _ _ _ _⟩
  -- Two integral closed substacks with the same closed substack are equal.
  have ext_of_W_eq : ∀ {V₁ V₂ : IntegralClosedSubstack X}, V₁.W = V₂.W → V₁ = V₂ := by
    intro V₁ V₂ hW
    obtain ⟨s₁, f₁, d₁, W₁, irr₁, ex₁, red₁, dim₁, hdim₁⟩ := V₁
    obtain ⟨s₂, f₂, d₂, W₂, irr₂, ex₂, red₂, dim₂, hdim₂⟩ := V₂
    simp only at hW
    subst hW
    obtain ⟨U, p, he, hs⟩ := ex₁
    obtain rfl : dim₁ = dim₂ := (hdim₁ U p he hs).symm.trans (hdim₂ U p he hs)
    rfl
  -- The forward map: `W` goes to the subspace on the closure of the image of `|W|`.
  let toSub : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} →
      Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' :=
    fun w => Stacks.AlgebraicGeometry.Space.integralClosedSubspaceOfPoints
      D.site D.base D.base_mem halg hdec
      ⟨closure (⇑eX '' Set.range
        (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)), by
        letI : TopologicalSpace (dmFiniteTypeProperStacks.points w.1.W.toStack) :=
          dmFiniteTypeProperStacks.pointsTopology w.1.W.toStack
        haveI := w.1.irreducible
        have hrange : IsIrreducible (Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) := by
          rw [ClosedSubstack.stackPointsMap_inclusionOver]
          have himg : IsIrreducible (w.1.W.pointsMap '' Set.univ) :=
            (IrreducibleSpace.isIrreducible_univ _).image _
              (ClosedSubstack.pointsMap_embedding w.1.W).continuous.continuousOn
          rwa [Set.image_univ] at himg
        exact (hrange.image _ eX.continuous.continuousOn).closure, isClosed_closure⟩
  have htoSub_pointset : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (toSub w).subspace =
        closure (⇑eX '' Set.range
          (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) := fun w =>
    Stacks.AlgebraicGeometry.Space.subspacePointSet_integralClosedSubspaceOfPoints
      D.site D.base D.base_mem halg hdec _
  have htoSub_delta : ∀ w : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      Stacks.AlgebraicGeometry.Space.deltaDimension D sX' (toSub w) = k := by
    intro w
    obtain ⟨hδnn, hδdim⟩ := spaceCoarseDeltaDimensionEq w.1 D sX' hX' eX hJac hδ0
      (toSub w) (htoSub_pointset w)
    have hnat : (Stacks.AlgebraicGeometry.Space.deltaDimension D sX' (toSub w)).toNat =
        Int.toNat k := by
      have h := hδdim.trans w.2.1
      have h' : ((Stacks.AlgebraicGeometry.Space.deltaDimension D sX' (toSub w)).toNat : ℕ∞) =
          (Int.toNat k : ℕ∞) := WithBot.coe_eq_coe.mp h
      exact_mod_cast h'
    calc Stacks.AlgebraicGeometry.Space.deltaDimension D sX' (toSub w)
        = ((Stacks.AlgebraicGeometry.Space.deltaDimension D sX' (toSub w)).toNat : ℤ) :=
          (Int.toNat_of_nonneg hδnn).symm
      _ = (Int.toNat k : ℤ) := by rw [hnat]
      _ = k := Int.toNat_of_nonneg w.2.2
  -- The inverse map: preimage of the point set of a subspace.
  have hpointset_closed : ∀ Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
      D.site D.base D.base_mem X',
      IsClosed (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
        Z.subspace) :=
    fun Z => Stacks.AlgebraicGeometry.Space.isClosed_range_pointsMap_integralClosedSubspace
      D.site D.base D.base_mem halg Z
  have hpointset_irr : ∀ Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
      D.site D.base D.base_mem X',
      IsIrreducible (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
        Z.subspace) := by
    intro Z
    have h := (Stacks.AlgebraicGeometry.Space.integralClosedSubspaceSupport
      D.site D.base D.base_mem halg Z).isIrreducible
    rwa [Stacks.AlgebraicGeometry.Space.coe_integralClosedSubspaceSupport] at h
  let toStack : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k} →
      IntegralClosedSubstack X :=
    fun z => Classical.choose (exists_integralClosedSubstack_of_isClosed_of_isIrreducible
      X hX _ (eX.symm.isClosedMap _ (hpointset_closed z.1))
      ((hpointset_irr z.1).image _ eX.symm.continuous.continuousOn))
  have htoStack_spec : ∀ (z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k})
      (a : StackFieldPoint X.X.toSchPseudofunctor),
      (toStack z).W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points X.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
          ⇑eX.symm '' Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
            z.1.subspace :=
    fun z => Classical.choose_spec (exists_integralClosedSubstack_of_isClosed_of_isIrreducible
      X hX _ (eX.symm.isClosedMap _ (hpointset_closed z.1))
      ((hpointset_irr z.1).image _ eX.symm.continuous.continuousOn))
  have htoStack_range : ∀ z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k},
      Set.range (HodgeAtoms.Stack.stackPointsMap ((toStack z).W.inclusionOver X).left) =
        ⇑eX.symm '' Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
          z.1.subspace := by
    intro z
    ext y
    induction y using Quot.ind with
    | _ a =>
      exact (hmem_range (toStack z) a).trans (htoStack_spec z a)
  have htoStack_pointset : ∀ z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k},
      Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' z.1.subspace =
        closure (⇑eX '' Set.range
          (HodgeAtoms.Stack.stackPointsMap ((toStack z).W.inclusionOver X).left)) := by
    intro z
    have himg : ⇑eX '' (⇑eX.symm '' Stacks.AlgebraicGeometry.Space.subspacePointSet
        D.site D.base D.base_mem X' z.1.subspace) =
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
          z.1.subspace := by
      ext y
      constructor
      · rintro ⟨x', ⟨t, ht, rfl⟩, rfl⟩
        rwa [eX.apply_symm_apply]
      · intro hy
        exact ⟨eX.symm y, ⟨y, hy, rfl⟩, eX.apply_symm_apply y⟩
    erw [htoStack_range z, himg, (hpointset_closed z.1).closure_eq]
  have htoStack_dim : ∀ z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k},
      (toStack z).dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k := by
    intro z
    obtain ⟨hδnn, hδdim⟩ := spaceCoarseDeltaDimensionEq (toStack z) D sX' hX' eX hJac hδ0
      z.1 (htoStack_pointset z)
    have hk0 : 0 ≤ k := z.2 ▸ hδnn
    refine ⟨?_, hk0⟩
    rw [← hδdim, z.2]
  refine ⟨{ toFun := fun w => ⟨toSub w, htoSub_delta w⟩,
            invFun := fun z => ⟨toStack z, htoStack_dim z⟩,
            left_inv := fun w => ?_,
            right_inv := fun z => ?_ }, htoSub_pointset⟩
  · -- The substack on the preimage of the point set of `toSub w` is `w`: both have the
    -- field points of `w`.
    apply Subtype.ext
    apply ext_of_W_eq
    have hrange_closed : IsClosed (Set.range
        (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) := by
      rw [ClosedSubstack.stackPointsMap_inclusionOver]
      exact ClosedSubstack.pointsMap_isClosed_range w.1.W
    have hT : (⇑eX.symm '' Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
          (toSub w).subspace) =
        Set.range (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left) := by
      have himg2 : ⇑eX.symm '' (⇑eX '' Set.range
          (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) =
          Set.range (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left) := by
        ext y
        constructor
        · rintro ⟨x', ⟨t, ht, rfl⟩, rfl⟩
          rwa [eX.symm_apply_apply]
        · intro hy
          exact ⟨eX y, ⟨y, hy, rfl⟩, eX.symm_apply_apply y⟩
      erw [htoSub_pointset w, eX.symm.image_closure, himg2, hrange_closed.closure_eq]
    apply le_antisymm
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      have h := IntegralClosedSubstack.map_mem_of_fieldPoints (toStack ⟨toSub w, htoSub_delta w⟩)
        ((toStack ⟨toSub w, htoSub_delta w⟩).W.inclusionOver X).left w.1.W (fun a => ?_) T
        ⟨x, hx⟩
      · exact h
      · have h1 : ∀ a : StackFieldPoint ((toStack ⟨toSub w, htoSub_delta w⟩).W.toStack).toSchPseudofunctor,
            ((show dmFiniteTypeProperStacks.points X.X from
              Quot.mk _ ⟨a.S, a.isSpecOfField, a.x.obj⟩) ∈
            Set.range (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)) := by
          intro a
          have h2 := (htoStack_spec ⟨toSub w, htoSub_delta w⟩ ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp
            a.x.property
          rwa [hT] at h2
        exact (hmem_range w.1 ⟨a.S, a.isSpecOfField, a.x.obj⟩).mp (h1 a)
    · rw [ClosedSubstack.le_iff]
      intro T x hx
      have h := IntegralClosedSubstack.map_mem_of_fieldPoints w.1
        (w.1.W.inclusionOver X).left (toStack ⟨toSub w, htoSub_delta w⟩).W (fun a => ?_) T
        ⟨x, hx⟩
      · exact h
      · have h2 := (htoStack_spec ⟨toSub w, htoSub_delta w⟩
          ⟨a.S, a.isSpecOfField, ((w.1.W.inclusionOver X).left.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
          (by rw [hT]; exact ⟨Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩,
            HodgeAtoms.Stack.stackPointsMap_mk _ _ _ _⟩)
        exact h2
  · apply Subtype.ext
    exact Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.eq_of_subspacePointSet_eq D halg
      ((htoSub_pointset ⟨toStack z, htoStack_dim z⟩).trans (htoStack_pointset z).symm)

end HodgeAtoms.Stack

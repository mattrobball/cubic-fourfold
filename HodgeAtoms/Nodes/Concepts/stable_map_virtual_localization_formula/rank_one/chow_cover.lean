module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.reduction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.integral_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.closed_immersion_substack_chow_iso
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.le_of_range_pointsMap_subset
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_kernel_closed_preimage_of_contained
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso

/-!
# Chow classes supported on a finite union of closed substacks

A class pushed forward from a closed substack whose points are covered by finitely many other closed
substacks is a sum of classes pushed forward from those. The cycles are integral, and an integral
substack covered by finitely many closed ones lies in one of them.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An integral closed substack whose points are covered by finitely many closed substacks lies in
one of them. -/
theorem integralClosedSubstack_le_of_finite_cover {B : Scheme.{u}} {Y : StackOver B}
    (V : IntegralClosedSubstack Y) {ι : Type*} [Finite ι] (S : ι → ClosedSubstack Y.X)
    (h : Set.range V.W.pointsMap ⊆ ⋃ i, Set.range (S i).pointsMap) : ∃ i, V.W ≤ S i := by
  classical
  cases nonempty_fintype ι
  let := dmFiniteTypeProperStacks.pointsTopology Y.X
  let := dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
  have hirr : IsIrreducible (Set.range V.W.pointsMap) := by
    have := (IrreducibleSpace.isIrreducible_univ
      (dmFiniteTypeProperStacks.points V.W.toStack)).image V.W.pointsMap
        V.W.pointsMap_embedding.continuous.continuousOn
    rwa [Set.image_univ] at this
  obtain ⟨z, hz, hle⟩ := isIrreducible_iff_sUnion_isClosed.mp hirr
    (Finset.univ.image fun i => Set.range (S i).pointsMap)
    (fun z hz => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
      exact (S i).pointsMap_isClosed_range)
    (fun y hy => by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h hy)
      exact ⟨_, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i)), hi⟩)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
  exact ⟨i, integralClosedSubstack_le_of_range_points_subset V (S i) hle⟩

private theorem mk_eq_of_iso {X : StackInGroupoids.{u}} {S : Scheme.{u}} (hS : IsSpecOfField S)
    {x y : X.toSchPseudofunctor.obj ⟨op S⟩} (e : x ≅ y) :
    (Quot.mk _ ⟨S, hS, x⟩ : StackPoints X) = Quot.mk _ ⟨S, hS, y⟩ := by
  have h := StackPoints.mk_eq_of_pullback_iso (X := X) hS hS hS (𝟙 S) (𝟙 S)
    ((X.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.mapIso e)
  rwa [StackPoints.mk_eq_quot_mk, StackPoints.mk_eq_quot_mk] at h

/-- Let finitely many closed immersions `f i` of separated finite-type Deligne-Mumford stacks into
`Y` cover all points in the image of a closed immersion `g`. Then every rational Chow class pushed
forward along `g` is a sum of classes pushed forward along the `f i`. -/
theorem chowProperPushforward_mem_iSup_range {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (g : StackOver.Hom X Y) (hg : IsClosedImmersion g.left)
    (hgp : IsProperMorphismDMStacks hX hY g) {ι : Type*} [Finite ι]
    {F : ι → StackOver (Spec (CommRingCat.of K))} (hF : ∀ i, IsSeparatedDMFiniteType (F i))
    (f : ∀ i, StackOver.Hom (F i) Y) (hf : ∀ i, IsClosedImmersion (f i).left)
    (hfp : ∀ i, IsProperMorphismDMStacks (hF i) hY (f i))
    (hcov : ∀ x, ∃ i, stackPointsMap g.left x ∈ Set.range (stackPointsMap (f i).left))
    (k : ℤ) (x : rationalChowGroup X.X k) :
    chowProperPushforward K k hX hY g hgp x ∈
      ⨆ i, LinearMap.range (chowProperPushforward K k (hF i) hY (f i) (hfp i)) := by
  classical
  choose S e he eq hS using fun i => closedSubstack_of_stackClosedImmersion (f i) (hf i)
  have hSf := fun i => isSeparatedDMFiniteType_closedSubstack Y hY (S i)
  have hSp := fun i => closedSubstack_inclusionOver_isProper hY (S i) (hSf i)
  have hrange : ∀ i, LinearMap.range (chowProperPushforward K k (hSf i) hY
      ((S i).inclusionOver Y) (hSp i)) ≤
      LinearMap.range (chowProperPushforward K k (hF i) hY (f i) (hfp i)) := by
    intro i
    have pe := (equiv_isProper_flat_pureDimensionZero (hF i) (hSf i) (e i) (he i)).1
    rw [chowProperPushforward_comp_eq_of_iso (hF i) (hSf i) hY (e i) ((S i).inclusionOver Y) (f i)
      pe (hSp i) (hfp i) ⟨eqToIso (congrArg Over.Hom.left (eq i))⟩ k]
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ :=
      (chowProperPushforward_bijective_of_fiberwiseEquiv (hF i) (hSf i) (e i) (he i) k).2 y
    exact ⟨w, rfl⟩
  let R := ⨆ i, LinearMap.range (chowProperPushforward K k (hF i) hY (f i) (hfp i))
  suffices H : R.mkQ ∘ₗ chowProperPushforward K k hX hY g hgp = 0 from
    (Submodule.Quotient.mk_eq_zero R).mp (LinearMap.congr_fun H x)
  refine rationalChowGroup_linearMap_ext hX k _ _ fun T => ?_
  obtain ⟨V, hVd, hV, hpush⟩ := closedPushforward_integral_image hX hY g hg hgp T.1 k T.2
  obtain ⟨c, hc, h1⟩ := closedSubstackFundamentalChowClass_eq_smul_single X hX T.1 k T.2.1 T.2.2
  obtain ⟨c', -, h2⟩ := closedSubstackFundamentalChowClass_eq_smul_single Y hY V k hVd T.2.2
  obtain ⟨i, hi⟩ : ∃ i, V.W ≤ S i := by
    refine integralClosedSubstack_le_of_finite_cover V S ?_
    rintro _ ⟨q, rfl⟩
    induction q using Quot.ind with
    | mk a =>
      obtain ⟨y, -, ⟨ey⟩⟩ := (hV a.S a.x.obj).mp a.x.property
      obtain ⟨i, z, hz⟩ := hcov (Quot.mk _ ⟨a.S, a.isSpecOfField, y⟩)
      induction z using Quot.ind with
      | mk b =>
        refine Set.mem_iUnion.mpr ⟨i, Quot.mk _ ⟨b.S, b.isSpecOfField,
          ⟨((f i).left.app ⟨op b.S⟩).toFunctor.obj b.x, (hS i b.S _).mpr ⟨b.x, ⟨Iso.refl _⟩⟩⟩⟩, ?_⟩
        exact (stackPointsMap_mk (f i).left b.S b.isSpecOfField b.x).symm.trans
          (hz.trans ((stackPointsMap_mk g.left a.S a.isSpecOfField y).trans
            (mk_eq_of_iso a.isSpecOfField ey)))
  rw [h1, map_smul, h2] at hpush
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, ← inv_smul_smul₀ hc (chowProperPushforward K k hX hY g hgp _),
    hpush]
  refine R.smul_mem _ (R.smul_mem _ ?_)
  obtain ⟨hT, hU, hi', hj, hjdim, -, -⟩ := chowLocalizationSequence Y (S i) hY
  obtain ⟨w, hw⟩ := chowLocalizationKernelClosedPreimageOfContained Y (S i) hY hT hU hi' hj hjdim k
    ⟨V, hVd, T.2.2⟩ hi
  refine le_iSup (fun i => LinearMap.range (chowProperPushforward K k (hF i) hY (f i) (hfp i))) i
    (hrange i ⟨(rationalChowQuotientComparison _ hT k).exists.choose
      (Submodule.Quotient.mk (Finsupp.single w 1)), ?_⟩)
  rw [chowProperPushforward_cycleClass, hw]

end HodgeAtoms.Stack

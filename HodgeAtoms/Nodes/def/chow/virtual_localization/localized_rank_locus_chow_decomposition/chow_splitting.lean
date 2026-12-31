module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.algebra
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing
public import HodgeAtoms.Nodes.Concepts.clopen_chern_refinement
public import HodgeAtoms.Nodes.Concepts.clopen_substack_loci
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback_indep_aux
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.zero_section_closed.open_immersion_fibre
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans DirectSum BigOperators

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

/-- For a fully faithful representable open immersion which is also proper, restriction of Chow
groups after proper pushforward is the identity. -/
theorem openChowRestriction_push_self_of_fullyFaithful
    {Z X : StackOver (Spec (CommRingCat.of k))}
    (hZ : IsSeparatedDMFiniteType Z) (hX : IsSeparatedDMFiniteType X) (f : StackOver.Hom Z X)
    (hff : ∀ b, (f.left.app b).toFunctor.Full ∧ (f.left.app b).toFunctor.Faithful)
    (hi : representableOpenImmersion X.X.toSchPseudofunctor Z.X.toSchPseudofunctor f.left)
    (hp : IsProperMorphismDMStacks hZ hX f) (d : ℤ) (z : rationalChowGroup Z.X d) :
    openChowRestriction hZ hX f hi d (chowProperPushforward k d hZ hX f hp z) = z := by
  let v := f.left
  have h0 : IsTwoCartesian (A := Z.X) (B := Z.X) (C := Z.X) (D := Z.X)
      (𝟙 Z.X.toSchPseudofunctor) (𝟙 Z.X.toSchPseudofunctor)
      (𝟙 Z.X.toSchPseudofunctor) (𝟙 Z.X.toSchPseudofunctor) := by
    obtain ⟨sq, h1, h2, h3, -⟩ := (HodgeAtoms.isTwoCartesianWithCell_identity
      (𝟙 Z.X.toSchPseudofunctor : StackInGroupoids.Hom Z.X Z.X)).exists_square
    exact ⟨sq, h1, h2, h3⟩
  have h1 := isTwoCartesian_comp_full (v := v) hff h0
  have e := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) v
  have h2 := isTwoCartesian_of_iso_bottom e h1
  have hsq : IsTwoCartesian (𝟙 Z.toOver : StackOver.Hom Z Z).left
      (𝟙 Z.toOver : StackOver.Hom Z Z).left f.left f.left :=
    isTwoCartesian_of_iso_bottom e (isTwoCartesian_swap h2)
  let idZ : StackOver.Hom Z Z := 𝟙 Z.toOver
  have hid : representableOpenImmersion Z.X.toSchPseudofunctor Z.X.toSchPseudofunctor idZ.left :=
    representableOpenImmersion_of_twoCartesian (X := Z.X) (X' := Z.X) (Y := X.X) (Y' := Z.X) hsq hi
  rw [openChowRestriction_push hX hZ hZ hZ f f idZ idZ hi hid hp (dmStackProperIdentity _ hZ) hsq d z]
  rw [openChowRestriction_apply hZ hZ idZ hid d z]
  obtain ⟨_, _, h⟩ := rationalChowFlatPullback_id Z hZ
  exact (LinearMap.congr_fun (chowProperPushforward_id k d hZ).2 _).trans (h d z)

/-- Given a finite clopen partition of a stack and open proper fully faithful maps whose images
are the pieces, Chow groups admit projections splitting the proper pushforwards. -/
theorem exists_chow_splitting_of_partition {J : Type} [Fintype J]
    {X : StackOver (Spec (CommRingCat.of k))} (hX : IsSeparatedDMFiniteType X)
    (part : ConePresentationPartition X J) (Z : J → StackOver (Spec (CommRingCat.of k)))
    (hZ : ∀ i, IsSeparatedDMFiniteType (Z i)) (f : ∀ i, StackOver.Hom (Z i) X)
    (hff : ∀ i b, ((f i).left.app b).toFunctor.Full ∧ ((f i).left.app b).toFunctor.Faithful)
    (hi : ∀ i, representableOpenImmersion X.X.toSchPseudofunctor (Z i).X.toSchPseudofunctor
      (f i).left)
    (hp : ∀ i, IsProperMorphismDMStacks (hZ i) hX (f i))
    (hmem : ∀ (i : J) (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (∃ w, Nonempty (((f i).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
        (part.piece i).objects.prop ⟨op T⟩ x) (d : ℤ) :
    ∃ p : ∀ i, rationalChowGroup X.X d →ₗ[ℚ] rationalChowGroup (Z i).X d,
      (∀ i z, p i (chowProperPushforward k d (hZ i) hX (f i) (hp i) z) = z) ∧
      (∀ i j, i ≠ j → ∀ z, p i (chowProperPushforward k d (hZ j) hX (f j) (hp j) z) = 0) ∧
      ∀ x, ∑ i, chowProperPushforward k d (hZ i) hX (f i) (hp i) (p i x) = x := by
  classical
  have hW : ∀ i, IsSeparatedDMFiniteType ((part.piece i).toStackOver X) :=
    fun i => isSeparatedDMFiniteType_closedSubstack X hX _
  have hq : ∀ i, IsProperMorphismDMStacks (hW i) hX ((part.piece i).inclusionOver X) :=
    fun i => closedSubstack_inclusionOver_isProper hX _ (hW i)
  have hl : ∀ i (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : (Z i).X.toSchPseudofunctor.obj T),
      (part.piece i).objects.prop T (((f i).left.app T).toFunctor.obj w) :=
    fun i T w => (hmem i T.as.unop _).mp ⟨w, ⟨Iso.refl _⟩⟩
  let e : ∀ i, StackOver.Hom (Z i) ((part.piece i).toStackOver X) :=
    fun i => (part.piece i).liftOverStack (f i) (hl i)
  have he : ∀ i, (e i).left.IsFiberwiseEquiv := fun i =>
    (part.piece i).liftOverStack_isFiberwiseEquiv (f i) (hl i) (fun T => (hff i T).1)
      (fun T => (hff i T).2) (fun T x hx => (hmem i T.as.unop x).mpr hx)
  have hE := fun i => equiv_isProper_flat_pureDimensionZero (hZ i) (hW i) (e i) (he i)
  have hcomp : ∀ i z, chowProperPushforward k d (hZ i) hX (f i) (hp i) z =
      chowProperPushforward k d (hW i) hX ((part.piece i).inclusionOver X) (hq i)
        (chowProperPushforward k d (hZ i) (hW i) (e i) (hE i).1 z) := fun i z =>
    chowProperPushforward_of_comp_eq (hZ i) (hW i) hX d (e i) ((part.piece i).inclusionOver X) (f i)
      (CategoryTheory.Over.OverMorphism.ext
        (ClosedSubstack.liftOverStack_comp (part.piece i) (f i) (hl i))) _ _ _ z
  have hbij : ∀ i, Function.Bijective
      (chowProperPushforward k d (hZ i) (hW i) (e i) (hE i).1) := fun i => by
    refine ⟨fun a b hab => ?_, fun y => ⟨_, chowProperPushforward_flatPullback_of_equiv (hZ i) (hW i)
      (e i) (he i) (hE i).1 (hE i).2.1 (hE i).2.2 d y⟩⟩
    rw [← openChowRestriction_push_self_of_fullyFaithful (hZ i) hX (f i) (hff i) (hi i) (hp i) d a,
      ← openChowRestriction_push_self_of_fullyFaithful (hZ i) hX (f i) (hff i) (hi i) (hp i) d b,
      hcomp, hcomp, hab]
  let E := fun i => LinearEquiv.ofBijective _ (hbij i)
  refine ⟨fun i => (E i).symm.toLinearMap ∘ₗ openChowRestriction (hW i) hX
    ((part.piece i).inclusionOver X) (part.isOpen i) d, fun i z => ?_, fun i j hij z => ?_,
    fun x => ?_⟩
  · rw [hcomp]
    simp only [LinearMap.comp_apply]
    rw [openChowRestriction_push_self hX _ (hW i) (part.isOpen i) (hq i)]
    exact (E i).symm_apply_apply z
  · rw [hcomp]
    simp only [LinearMap.comp_apply]
    rw [openChowRestriction_push_ne hX part hW hq hij, map_zero]
  · refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
      (rationalChow_eq_sum_partition hX part hW hq d x).symm
    rw [hcomp]
    exact congrArg _ ((E i).apply_symm_apply _)

end HodgeAtoms.Stack

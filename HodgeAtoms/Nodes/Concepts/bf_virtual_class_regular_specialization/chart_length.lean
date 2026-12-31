module

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.fiber_cancel
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_length
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.off_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.smooth_length
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed

import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order Opposite
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Read the coefficient of a closed substack on a smooth Cartesian chart. -/
theorem regularSpecialization_chartLength {K : Type} [Field K]
    {X N : StackOver (Spec (.of K))} (hX : IsSeparatedDMFiniteType X) (hN : IsSeparatedDMFiniteType N)
    (p : StackOver.Hom X N) (hp : IsClosedImmersion p.left) (hpr : IsProperMorphismDMStacks hX hN p)
    (F : ClosedSubstack X.X) (d : ℤ) (η : StackPoints N.X)
    (hη : ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d)
    (l : ℤ)
    {U V : Scheme.{0}} [IsLocallyNoetherian V]
    (t : StackInGroupoids.Hom (schemeStack U) N.X)
    (ht : IsRepresentableWith (HoldsViaSome @Smooth) t)
    (v : StackInGroupoids.Hom (schemeStack V) F.toStack) (i : V ⟶ U)
    (sq : IsTwoCartesian v (schemeStackMap i) ((F.inclusionOver X).left.vcomp p.left) t)
    (x : U) (hx : StackPoints.ofScheme t x = η)
    (read : (x ∉ Set.range i ∧ l = 0) ∨ ∃ z : V, z ∈ genericPoints V ∧ i z = x ∧
      l = SchemeFundamentalCyclePreparation.genericComponentLengthCycle V z) :
    ((η ∉ stackPointsMap p.left '' Set.range F.pointsMap ∧ l = 0) ∨
      ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
        (u : StackInGroupoids.Hom (schemeStack A) F.toStack)
        (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
        (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
        (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
        (a : A) (_ : a ∈ genericPoints A),
        letI := hA
        let ξ := StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left) a
        (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = d) ∧
        stackPointsMap p.left ξ = η ∧
        l = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) := by
  rcases read with ⟨ho, hl⟩ | ⟨z, hz, rfl, hl⟩
  · refine Or.inl ⟨?_, hl⟩
    rintro ⟨_, ⟨y, rfl⟩, hy⟩
    let e := Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor
    have h := (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _
      (isTwoCartesian_swap sq) (StackPoints.ofScheme e x)).mp
    have hm := h ⟨y, by
      refine (stackPointsMap_vcomp_apply (F.inclusionOver X).left p.left y).trans ?_
      rw [ClosedSubstack.stackPointsMap_inclusionOver X F]
      exact (hy.trans (hx.symm.trans (stackPointsMap_ofScheme_comp e t x).symm))⟩
    rw [range_stackPointsMap_schemeStackMap] at hm
    obtain ⟨w, hw, he⟩ := hm
    exact ho ((isHomeomorph_stackPointsOfScheme_id U).injective he ▸ hw)
  obtain ⟨A, hA, u, aK, haK, he, hs, a, ha, heq, hlen⟩ :=
    regularSpecialization_smoothLength X hX F V v
      (isRepresentableWith_fst_of_isTwoCartesian sq ht) z hz
  let ξ := StackPoints.ofScheme (u.vcomp (F.inclusionOver X).left) a
  have hm : stackPointsMap p.left ξ = η := by
    obtain ⟨s, ha', hf, hg⟩ := sq
    have h := (TwoCartesianSquareAt.mk s ha' hf hg).comm
    refine (congrArg (stackPointsMap p.left)
      ((stackPointsMap_ofScheme_comp u (F.inclusionOver X).left a).symm.trans
        (congrArg (stackPointsMap (F.inclusionOver X).left) heq))).trans ?_
    refine (stackPointsMap_vcomp_apply (F.inclusionOver X).left p.left
      (StackPoints.ofScheme v z)).symm.trans ?_
    refine (stackPointsMap_ofScheme_comp v _ z).trans ?_
    exact (StackPoints.ofScheme_eq_of_modification (T := V) (Y := N.X)
      (f := v.vcomp ((F.inclusionOver X).left.vcomp p.left))
      (g := (schemeStackMap i).vcomp t) h.hom.as z).trans
      ((StackPoints.ofScheme_precomp t i z).trans hx)
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points N.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.X
  have hc : @Topology.IsClosedEmbedding _ _ (dmFiniteTypeProperStacks.pointsTopology X.X) (dmFiniteTypeProperStacks.pointsTopology N.X) (stackPointsMap p.left) :=
    ⟨stackPointsMap_isEmbedding_of_isClosedImmersion _ hp,
      (by rw [← Set.image_univ]; exact isClosedMap_stackPointsMap_of_isProper hX hN p hpr _ (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology X.X)))⟩
  obtain ⟨n, hn, hd⟩ := hη
  exact Or.inr ⟨A, hA, u, aK, haK, he, hs, a, ha,
    ⟨n, (hc.height_apply_eq_height ξ).symm.trans ((congrArg (fun y : StackPoints N.X => @height _ (specializationPreorder (StackPoints N.X)) y) hm).trans hn), hd⟩, hm, hl.trans hlen.symm⟩

end HodgeAtoms.Stack

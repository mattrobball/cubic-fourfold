module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.constant_rank_ordinary.closed_pushforward_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le

public section

open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The proper inclusion of an integral closed substack sends its whole
fundamental class to its fundamental class in the ambient stack. -/
theorem chowProperPushforward_integral_inclusion_top
    {K : Type u} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (I : IntegralSubstack.IntegralClosedSubstack X)
    (hW : IsSeparatedDMFiniteType (I.W.toStackOver X))
    (hi : IsProperMorphismDMStacks hW hX (I.W.inclusionOver X))
    (d : ℤ) (hd : I.dimension = WithBot.some (d.toNat : ℕ∞) ∧ 0 ≤ d) :
    chowProperPushforward K d hW hX (I.W.inclusionOver X) hi
      (closedSubstackFundamentalChowClass (I.W.toStackOver X) hW (ClosedSubstack.top _) d) =
      closedSubstackFundamentalChowClass X hX I.W d := by
  let J := wholeIntegralClosedSubstack X I
  obtain ⟨V, hV, e, -, ⟨c⟩, hpush⟩ :=
    chowProperPushforward_closedImmersion_integralClass hW hX (I.W.inclusionOver X)
      I.W.isClosedImmersion hi J d hd
  have hle : I.W ≤ V.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T x hx
    let y : (I.W.toStackOver X).X.toSchPseudofunctor.obj T := ⟨x, hx⟩
    let z : J.W.toStack.toSchPseudofunctor.obj T := ⟨y, by
      change (ClosedSubstack.top I.W.toStack).objects.prop T y
      rw [ClosedSubstack.top_objects_prop]
      trivial⟩
    let v := (e.left.app T).toFunctor.obj z
    have iso : v.obj ≅ x :=
      ⟨(c.hom.as.app T).toNatTrans.app z, (c.inv.as.app T).toNatTrans.app z,
        congrArg (fun τ => (τ.as.app T).toNatTrans.app z) c.hom_inv_id,
        congrArg (fun τ => (τ.as.app T).toNatTrans.app z) c.inv_hom_id⟩
    have := V.W.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms T
    exact (V.W.objects.prop T).prop_of_iso iso v.property
  have hfin : V.dimension < ⊤ := by
    rw [hV]
    exact WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top _)
  have eq := closedSubstack_eq_of_le_of_dimension_le I V hle hfin (hV.trans hd.1.symm).le
  rw [← eq] at hpush
  exact hpush

end HodgeAtoms.Stack

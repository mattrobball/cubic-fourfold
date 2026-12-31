module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The coefficients of a closed substack's fundamental cycle, as read on étale scheme
atlases at generic points of maximal integral components. -/
@[blueprint "dm_closed_substack_fundamental_cycle"]
def IsClosedSubstackFundamentalCycle {B : Scheme.{u}} [IsNoetherian B] (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (d : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d) : Prop :=
  ∀ Z,
    let maximal := Z.1.W ≤ W ∧
      ∀ Y : IntegralSubstack.IntegralClosedSubstack X, Y.W ≤ W → Z.1.W ≤ Y.W → Y.W ≤ Z.1.W
    let liesOver (A : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack A) W.toStack) (a : A) :=
      a ∈ genericPoints A ∧
        ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.1.W.toStack) (x : T),
          @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack T t x) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme X.X T (t.vcomp (Z.1.W.inclusionOver X).left) x =
            dmFiniteTypeProperStacks.pointOfScheme X.X A (p.vcomp (W.inclusionOver X).left) a
    (maximal →
      (∃ (A : Scheme.{u}) (_ : IsLocallyNoetherian A)
        (p : StackInGroupoids.Hom (schemeStack A) W.toStack),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
        IsRepresentableWith (HoldsViaSome @Surjective) p ∧ ∃ a, liesOver A p a) ∧
      ∀ (A : Scheme.{u}) (hA : IsLocallyNoetherian A)
        (p : StackInGroupoids.Hom (schemeStack A) W.toStack) (a : A),
        IsRepresentableWith (HoldsViaSome @Etale) p →
        IsRepresentableWith (HoldsViaSome @Surjective) p →
        liesOver A p a →
        α Z = ((@SchemeFundamentalCyclePreparation.genericComponentLengthCycle A hA) a : ℚ)) ∧
    (¬maximal → α Z = 0)

end HodgeAtoms.Stack

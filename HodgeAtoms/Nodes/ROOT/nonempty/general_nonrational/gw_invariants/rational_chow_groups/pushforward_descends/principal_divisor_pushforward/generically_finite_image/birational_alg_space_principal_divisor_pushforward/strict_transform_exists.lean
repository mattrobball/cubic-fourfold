module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The generic point of a target integral substack lying in a common open with an
isomorphism preimage has a dimension-preserving integral strict transform. -/
@[blueprint "birational_alg_space.strict_transform_exists"]
theorem cyclePushforward_strict_transform_exists {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (U : Scheme.{u})
    (i : StackInGroupoids.Hom (schemeStack U) X.X)
    (j : StackInGroupoids.Hom (schemeStack U) Y.X)
    (hi : representableOpenImmersion _ _ i) (hj : representableOpenImmersion _ _ j)
    (hcomm : Nonempty
      (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from j)))
    (hpb : ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j).app ⟨b⟩).toFunctor.IsEquivalence)
    (E : {E : IntegralClosedSubstack Y // E.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (z : U) (hz : IsGenericPoint (StackPoints.ofScheme j z) (Set.range E.1.W.pointsMap)) :
    ∃ D : {D : IntegralClosedSubstack X // D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
      IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.1.W.pointsMap) := by
  obtain ⟨D, hD⟩ :=
    cyclePushforward_strict_transform_substack hX (StackPoints.ofScheme i z)
  have hdim :=
    cyclePushforward_strict_transform_dimension hX hY p k U i j hi hj hcomm hpb E z hz D hD
  exact ⟨⟨D, hdim, E.2.2⟩, hD⟩

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension_height
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The strict transform has the dimension of the target cycle. -/
@[blueprint "birational_alg_space.strict_transform_exists.dimension"]
theorem cyclePushforward_strict_transform_dimension {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (k : ℤ)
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
    (z : U) (hz : IsGenericPoint (StackPoints.ofScheme j z) (Set.range E.1.W.pointsMap))
    (D : IntegralClosedSubstack X)
    (hD : IsGenericPoint (StackPoints.ofScheme i z) (Set.range D.W.pointsMap)) :
    D.dimension = WithBot.some (Int.toNat k : ℕ∞) := by
  -- Step A: D.dimension = height of the image of z in |X|
  have hDdim := strictTransform_dimension_eq_height X hX D (StackPoints.ofScheme i z) hD
  -- Step A: E.dimension = height of the image of z in |Y|
  have hEdim := strictTransform_dimension_eq_height Y hY E.1 (StackPoints.ofScheme j z) hz
  -- Step B: the two heights coincide
  have hheight := strictTransform_birational_height hX hY p U i j hi hj hcomm hpb z
  have hDE : D.dimension = E.1.dimension := hDdim.trans (hheight.trans hEdim.symm)
  exact hDE.trans E.2.1

end HodgeAtoms.Stack

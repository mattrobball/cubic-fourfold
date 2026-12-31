module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.flat_pullback_substack_dimension_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.component_image.reduced_image_in_base_change_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- An image of maximal possible dimension in the pullback of the reduced image is a component. -/
@[blueprint "stack_flat_proper_component_image"]
theorem flatProperBaseChangeComponentImage {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack X)
    (hV : (Classical.choose (reducedImageFactorization hX hY p hp W)).dimension =
      WithBot.some (Int.toNat k : ℕ∞))
    (Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g))
    (hZ : IsContainedInInverseImage g'.left W.W Z.W)
    (hImage : (Classical.choose (reducedImageFactorization hX' hY'
      (StackOver.twoFibreProductSnd p g) hp' Z)).dimension =
        WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞)) :
    IsInverseImageComponent g (Classical.choose (reducedImageFactorization hX hY p hp W))
      (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z)) := by
  let V := Classical.choose (reducedImageFactorization hX hY p hp W)
  let T := Classical.choose (reducedImageFactorization hX' hY'
    (StackOver.twoFibreProductSnd p g) hp' Z)
  have hImage' : T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) := hImage
  refine ⟨?_, ?_⟩
  · exact reducedImageInBaseChangeInverseImage hX hY hY' p hp g g' hg'proj hX' hp' W Z hZ
  · intro T' hT' hTle
    have hDim := flatPullbackSubstackDimensionLe K hY' hY g hg n hgn k V hV hk T' hT'
    have hFinite : T'.dimension < ⊤ :=
      lt_of_le_of_lt hDim (WithBot.coe_lt_coe.mpr (WithTop.coe_lt_top _))
    have hDimLe : T'.dimension ≤ T.dimension := hDim.trans_eq hImage'.symm
    have hEq : T = T' :=
      closedSubstack_eq_of_le_of_dimension_le T T' hTle hFinite hDimLe
    have hWEq : T.W = T'.W := congrArg (fun U : IntegralClosedSubstack Y' => U.W) hEq
    change T'.W ≤ T.W
    rw [← hWEq]

end HodgeAtoms.Stack

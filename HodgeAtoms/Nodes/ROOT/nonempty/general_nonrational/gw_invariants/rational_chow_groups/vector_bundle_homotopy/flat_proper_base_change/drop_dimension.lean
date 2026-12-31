module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.drop_dimension_component_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.drop_dimension_cycle_zero
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If the proper image of a basis cycle drops dimension, the pushforward of its
flat inverse-image cycle vanishes in the base-changed square. -/
@[blueprint "stack_flat_proper_base_change_drop_dimension"]
theorem flatProperBaseChangeDropDimension {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left) (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hDrop : (Classical.choose (reducedImageFactorization hX hY p hp W)).dimension ≠
      W.dimension) :
    cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp' (k + (n : ℤ))
      (flatPullbackCycleMap hX' hX g' hg' n hg'n
        (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n) k
        (Finsupp.single ⟨W, hW, hk⟩ 1)) = 0 := by
  exact flatProperBaseChangeDropDimensionCycleZero hX hY hY' p hp g hg n hgn g' hg'proj hg' hg'n hX' hp' k W hW hk
    (flatProperBaseChangeComponentImageDimensionDrop hX hY hY' p hp g hg n hgn g' hg'proj hg' hg'n hX' hp' k W hW hk hDrop)

end HodgeAtoms.Stack

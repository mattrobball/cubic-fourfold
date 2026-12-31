module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- If every reduced irreducible component of the inverse image of `W` along `g'` has
reduced image under `p'` of dimension different from `k + n`, then the proper pushforward
by `p'` of the flat inverse-image cycle of `[W]` by `g'` vanishes as a rational
`(k + n)`-cycle on `Y'`. -/
@[blueprint "stack_flat_proper_base_change_drop_dimension_cycle_zero"]
theorem flatProperBaseChangeDropDimensionCycleZero {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (_hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (_hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (_hgn : IsPureRelativeDimensionDMStacks g.left n)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (_hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left) (hg'n : IsPureRelativeDimensionDMStacks g'.left n)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (hImage : ∀ Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g),
      IsInverseImageComponent g' W Z →
      (Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z)).dimension ≠
          WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞)) :
    cyclePushforward hX' hY' (StackOver.twoFibreProductSnd p g) hp' (k + (n : ℤ))
      (flatPullbackCycleMap hX' hX g' hg' n hg'n
        (flat_pullback_dimension_over_field K hX' hX g' hg' n hg'n) k
        (Finsupp.single ⟨W, hW, hk⟩ 1)) = 0 := by
  unfold flatPullbackCycleMap
  rw [Finsupp.linearCombination_single, one_smul]
  unfold flatPullbackBasisCycle
  rw [map_sum]
  refine Finset.sum_eq_zero fun Z _ => ?_
  rw [cyclePushforward_eq]
  rw [Finsupp.linearCombination_single]
  dsimp only
  rw [dite_eq_right (fun h => hImage Z.1 Z.2 h.1), smul_zero]

end HodgeAtoms.Stack

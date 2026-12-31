module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Linearity extends vanishing on the principal-divisor generators to their rational span. -/
@[blueprint "first_chern_operation_dm_stacks_vanishes_on_rational_equivalence_of_generators"]
theorem firstChernOperationDMStacks_vanishes_on_rationalEquivalence_of_generators
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ)
    (hGen : ∀ (W : IntegralSubstack.IntegralClosedSubstack Y)
      (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
      (ν : IntegralSubstack.normalizationDatum Y W)
      (f : (substackFunctionField Y W)ˣ),
      firstChernOperationDMStacks Y hY L m
        (cyclePushforward
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩
          hY
          (show ν.source.toOver ⟶ Y.toOver from
            ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          (normalization_pushforward_proper Y W ν)
          m
          (IntegralSubstack.principalDivisor K Y m W hW ν f)) = 0) :
    rationalEquivalenceSubspace K Y hY m ≤
      LinearMap.ker (firstChernOperationDMStacks Y hY L m) := by
  rw [rationalEquivalenceSubspace_eq]
  apply Submodule.span_le.2
  intro z hz
  rcases hz with ⟨W, hW, ν, f, hz⟩
  change firstChernOperationDMStacks Y hY L m z = 0
  rw [hz]
  exact hGen W hW ν f

end HodgeAtoms.Stack

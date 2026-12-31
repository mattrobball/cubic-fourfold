module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The generator case needed to show that the first Chern operation kills rational equivalence. -/
@[blueprint "first_chern_operation_dm_stacks_vanishes_on_principal_divisor_generator"]
theorem firstChernOperationDMStacks_vanishes_on_principal_divisor_generator
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ)
    (W : IntegralSubstack.IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ m + 1 then ((m + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : IntegralSubstack.normalizationDatum Y W)
    (f : (substackFunctionField Y W)ˣ) :
    firstChernOperationDMStacks Y hY L m
      (cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩
        hY
        (show ν.source.toOver ⟶ Y.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        (normalization_pushforward_proper Y W ν)
        m
        (IntegralSubstack.principalDivisor K Y m W hW ν f)) = 0 := by
  rw [firstChernOperationDMStacks_cyclePushforward]
  exact (congrArg _ (firstChernOperationDMStacks_principalDivisor_eq_zero Y m W hW ν _ f
    (hM := isInvertible_rationalSectionPullbackTarget _ _ _ L inferInstance))).trans
    (map_zero _)

end HodgeAtoms.Stack

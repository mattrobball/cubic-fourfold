module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import all HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation

/-! # The first Chern operation on the class of a cycle -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On the rational Chow class of a cycle, the descended first Chern operation is the operation on
cycles. -/
theorem firstChernChowOperation_mk {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) (z : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m) :
    firstChernChowOperation Y hY L m
        ((rationalChowQuotientComparison Y hY m).exists.choose (Submodule.Quotient.mk z)) =
      firstChernOperationDMStacks Y hY L m z := by
  simp only [firstChernChowOperation, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  rfl

end HodgeAtoms.Stack

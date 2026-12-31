module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_operation_iso_dms

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Single-step first Chern operations on rational Chow groups depend only on the isomorphism
class of the invertible sheaf. -/
@[blueprint "first_chern_chow_operation_iso"]
theorem firstChernChowOperation_iso
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) M]
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) N]
    (e : M ≅ N) (m : ℤ) :
    firstChernChowOperation Y hY M m = firstChernChowOperation Y hY N m := by
  unfold firstChernChowOperation
  dsimp only
  simp only [firstChernOperationDMStacks_iso Y hY M N e m]

end HodgeAtoms.Stack

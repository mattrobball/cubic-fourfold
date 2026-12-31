module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_iter_iso_chow
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Isomorphic invertible sheaves give the same iterated first Chern cap operation:
`c₁(L)^e ∩ - = c₁(M)^e ∩ -` whenever `L ≅ M`. -/
@[blueprint "firstChernChowOperationIter_iso_congr"]
theorem firstChernChowOperationIter_iso_congr
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L M : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) M]
    (e : L ≅ M) (n : ℕ) (m : ℤ) :
    firstChernChowOperationIter Y hY L n m = firstChernChowOperationIter Y hY M n m := by
  exact firstChernIter_iso_chow Y hY L M e n m

end HodgeAtoms.Stack

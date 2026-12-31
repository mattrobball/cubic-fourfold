module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- First Chern iterates depend only on the isomorphism class of the invertible sheaf. -/
@[blueprint "first_chern_iter_iso_chow"]
theorem firstChernIter_iso_chow
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (M N : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [instM : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) M]
    [instN : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf Y.X.toSchPseudofunctor) N]
    (e : M ≅ N) (k : ℕ) (m : ℤ) :
    firstChernChowOperationIter Y hY M k m = firstChernChowOperationIter Y hY N k m := by
  have hSingle : ∀ j : ℤ,
      firstChernChowOperation Y hY M j = firstChernChowOperation Y hY N j :=
    fun j => firstChernChowOperation_iso Y hY M N e j
  induction k with
  | zero =>
    rfl
  | succ k ih =>
    simp only [firstChernChowOperationIter]
    rw [hSingle (m - (k : ℤ)), ih]

end HodgeAtoms.Stack

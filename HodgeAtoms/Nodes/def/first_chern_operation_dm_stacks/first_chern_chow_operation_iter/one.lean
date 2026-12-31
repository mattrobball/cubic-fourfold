module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The one-fold iterate of the first Chern operation, written out from the definition: the
first Chern operation in degree `t - 0`, after the degree cast of the input. -/
theorem firstChernChowOperationIter_one {K : Type u} [Field K]
    (Z : StackOver (Spec (CommRingCat.of K)))
    (hZ : IsSeparatedDMFiniteType Z)
    (M : SheafOfModules.{u + 1} (structureSheaf Z.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Z.X.toSchPseudofunctor) M]
    (t : ℤ) (x : rationalChowGroup Z.X t) :
    firstChernChowOperationIter Z hZ M 1 t x =
      cast (congrArg (rationalChowGroup Z.X) (by omega : t - 0 - 1 = t - ((1 : ℕ) : ℤ)))
        (firstChernChowOperation Z hZ M (t - ((0 : ℕ) : ℤ))
          (cast (congrArg (rationalChowGroup Z.X) (by omega : t = t - ((0 : ℕ) : ℤ))) x)) := by
  rw [firstChernChowOperationIter_succ Z hZ M 0 t (by omega) x]
  rw [firstChernChowOperationIter_zero Z hZ M t (by omega) x]

end HodgeAtoms.Stack

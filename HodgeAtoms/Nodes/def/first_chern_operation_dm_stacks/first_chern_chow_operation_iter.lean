module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The `e`-fold iterate `c₁(L)^e ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m - e}(Y)_ℚ` of the first Chern
class cap operation on the rational Chow groups of a separated finite-type Deligne–Mumford stack
`Y` over a field `K`. For `e = 0` it is the identity (after the degree equality `m = m - 0`), and
for `e + 1` it composes `firstChernChowOperation` in degree `m - e` after the `e`-fold iterate. -/
@[blueprint "first_chern_chow_operation_iter"]
def firstChernChowOperationIter
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L] :
    (e : ℕ) → (m : ℤ) →
      rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - (e : ℤ))
  | 0, m =>
      (by simp : m = m - ((0 : ℕ) : ℤ)) ▸ LinearMap.id
  | e + 1, m =>
      let step := firstChernChowOperation Y hY L (m - (e : ℤ))
      let castOut :
          rationalChowGroup Y.X (m - (e : ℤ) - 1) →ₗ[ℚ]
            rationalChowGroup Y.X (m - ((e + 1 : ℕ) : ℤ)) :=
        (by push_cast; omega : m - (e : ℤ) - 1 = m - ((e + 1 : ℕ) : ℤ)) ▸ LinearMap.id
      castOut.comp (step.comp (firstChernChowOperationIter Y hY L e m))

end HodgeAtoms.Stack

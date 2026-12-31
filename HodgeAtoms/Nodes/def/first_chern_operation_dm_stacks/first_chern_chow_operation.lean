module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_vanishes_on_rational_equivalence

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The descended first Chern class cap operation `c₁(L) ∩ - : CH_m(Y)_ℚ →ₗ[ℚ] CH_{m-1}(Y)_ℚ`
on rational Chow groups of a separated finite-type Deligne–Mumford stack `Y` over a field `K`,
obtained by factoring `firstChernOperationDMStacks` through the quotient by
`rationalEquivalenceSubspace` and transporting along `rationalChowQuotientComparison`. -/
@[blueprint "first_chern_chow_operation"]
def firstChernChowOperation
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) :
    rationalChowGroup Y.X m →ₗ[ℚ] rationalChowGroup Y.X (m - 1) :=
  let R := rationalEquivalenceSubspace K Y hY m
  let e := (rationalChowQuotientComparison Y hY m).exists.choose
  (R.liftQ (firstChernOperationDMStacks Y hY L m)
    (private_decl% (firstChernOperationDMStacks_vanishes_on_rational_equivalence Y hY L m))).comp
    e.symm.toLinearMap

end HodgeAtoms.Stack

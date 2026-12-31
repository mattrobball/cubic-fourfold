module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_rational_equivalence_of_generators
import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.vanishes_on_principal_divisor_generator
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernCapGenerator

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a separated finite-type Deligne–Mumford stack `Y` over a field `K`, an invertible
`𝒪_Y`-module `L` on the small étale site, and an integer `m`, the first Chern class cap operation
`firstChernOperationDMStacks Y hY L m : Z_m(Y)_ℚ →ₗ[ℚ] CH_{m-1}(Y)_ℚ` vanishes on the
rational-equivalence subspace `R_m(Y)_ℚ`. -/
@[blueprint "first_chern_vanishes_on_rational_equivalence"]
theorem firstChernOperationDMStacks_vanishes_on_rational_equivalence
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (m : ℤ) :
    rationalEquivalenceSubspace K Y hY m ≤
      LinearMap.ker (firstChernOperationDMStacks Y hY L m) := by
  exact firstChernOperationDMStacks_vanishes_on_rationalEquivalence_of_generators
    Y hY L m (by
      intro W hW ν f
      exact firstChernOperationDMStacks_vanishes_on_principal_divisor_generator
        Y hY L m W hW ν f)

end HodgeAtoms.Stack

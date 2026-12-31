module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open scoped TensorProduct

universe u


namespace HodgeAtoms





/-- The multiplicity profile of a tuple `ℓ`: the number of positions carrying each label. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.profile"]
def bulkProfile {J : Type*} [LinearOrder J] [Fintype J] {m : ℕ} (ℓ : Fin m → J) (j : J) : ℕ :=
  (Finset.univ.filter fun a => ℓ a = j).card




end HodgeAtoms

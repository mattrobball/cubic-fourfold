module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile

@[expose] public section

open scoped TensorProduct

universe u


namespace HodgeAtoms







/-- The coefficient `c_{d,I}` for one fixed `d` (data `a`, `ε` of that `d`): the sum over tuples
`ℓ` of length `|I|` with profile `I` of `ε κ(ℓ) a / |I|!`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness.coefficient"]
noncomputable def bulkCoefficient {J : Type*} [LinearOrder J] [Fintype J] (w : J → ℤ)
    (a : (m : ℕ) → (Fin m → J) → ℂ) (ε : (m : ℕ) → (Fin m → J) → ℤˣ) (I : J → ℕ) : ℂ :=
  ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin (∑ j, I j) → J => bulkProfile ℓ = I),
    ((ε _ ℓ : ℤ) : ℂ) * (bulkKoszulSign w ℓ : ℂ) * a _ ℓ / ((∑ j, I j).factorial : ℂ)


end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.cone_bulk_super_parity_public.ConeBulkSuperPoly
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BilinearShiftsDegree
public import HodgeAtoms.Nodes.change.fb337426221b6cb685b96360.bulk_coefficient_public.BulkIndex
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.RingTheory.PolynomialAlgebra

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.FormalLoop

open EquivariantLoop


open BlowupCoefficientRings

/-- The ordered monomial basis before transporting the natural-number parity indices. -/
@[no_expose] noncomputable def natBulkBasis (d : PNat → ℕ) :
    Module.Basis (BulkIndex d) ℂ (NatBulkSuperPolynomialAlgebra ℂ d) := by
  let b := (MvPolynomial.basisMonomials (ConeBulkEvenIndex d) ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := ConeBulkOddIndex d)).ExteriorAlgebra
  exact b

/-- The ordered monomial basis transported to the cone-bulk algebra. -/
noncomputable def bulkBasis (d : PNat → ℕ) :
    Module.Basis (BulkIndex d) ℂ (ConeBulkSuperPoly ℂ d) :=
  (natBulkBasis d).map (bulkSuperParityAlgEquiv ℂ d).toLinearEquiv

/-- Its coordinates are the native basis coordinates after inverse transport. -/
theorem bulkBasis_coord (d : PNat → ℕ) (μ : BulkIndex d) (x : ConeBulkSuperPoly ℂ d) :
    (bulkBasis d).coord μ x =
      (natBulkBasis d).coord μ ((bulkSuperParityAlgEquiv ℂ d).symm x) := by
  rfl

/-- Applying the inverse parity equivalence recovers the native monomial. -/
theorem bulkBasis_symm_apply (d : PNat → ℕ) (μ : BulkIndex d) :
    (bulkSuperParityAlgEquiv ℂ d).symm (bulkBasis d μ) = natBulkBasis d μ := by
  change (bulkSuperParityAlgEquiv ℂ d).toLinearEquiv.symm
    ((natBulkBasis d).map (bulkSuperParityAlgEquiv ℂ d).toLinearEquiv μ) = _
  rw [Module.Basis.map_apply, LinearEquiv.symm_apply_apply]

/-- The native basis consists of polynomial monomials tensored with ordered exterior wedges. -/
theorem natBulkBasis_eq (d : PNat → ℕ) :
    natBulkBasis d = (MvPolynomial.basisMonomials (ConeBulkEvenIndex d) ℂ).tensorProduct
      (Finsupp.basisSingleOne (R := ℂ) (ι := ConeBulkOddIndex d)).ExteriorAlgebra := by
  rfl

end HodgeAtoms.FormalLoop

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finset.Sort
public import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.Tactic


public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- A unit of the integers acts on any complex algebra through its complex value. -/
theorem bulkIntUnits_smul_eq {T : Type*} [Ring T] [Algebra ℂ T] (u : ℤˣ) (x : T) :
    u • x = (u.val : ℂ) • x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

end HodgeAtoms

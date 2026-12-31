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

/-- Two complex algebra maps from the natural-parity bulk super-polynomial algebra that agree
on all bulk generators are equal. -/
theorem natBulkSuperPoly_algHom_ext {d : Pos → ℕ}
    {T : Type} [Ring T] [Algebra ℂ T] {φ ψ : Bulk[d] →ₐ[ℂ] T}
    (h : ∀ k : Pos, φ (natBulkGenerator ℂ d k) = ψ (natBulkGenerator ℂ d k)) :
    φ = ψ := by
  apply Algebra.TensorProduct.ext
  · apply MvPolynomial.algHom_ext
    intro e
    have hb := h e.1
    rw [natBulkGenerator_of_even ℂ d e.1 e.2] at hb
    exact hb
  · apply ExteriorAlgebra.hom_ext
    refine Finsupp.lhom_ext' fun o => LinearMap.ext_ring ?_
    have hb := h o.1
    rw [natBulkGenerator_of_odd ℂ d o.1 o.2] at hb
    simpa using hb

end HodgeAtoms

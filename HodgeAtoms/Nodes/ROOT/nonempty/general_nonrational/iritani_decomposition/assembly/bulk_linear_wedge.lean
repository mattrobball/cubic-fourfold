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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_units

public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- In the exterior algebra, the coefficient at a finite set `S` of a left multiple of a
generator with index `o` not in `S` vanishes. -/
theorem exteriorAlgebra_coeff_iota_mul_eq_zero {O : Type*} [LinearOrder O]
    (o : O) {S : Finset O} (ho : o ∉ S) (y : ExteriorAlgebra ℂ (O →₀ ℂ)) :
    ((Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra).repr
        (ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) * y) S = 0 := by
  classical
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := O)
  let B := b.ExteriorAlgebra
  have hy : y = ∑ S' ∈ (B.repr y).support, B.repr y S' • B S' := by
    have h1 : y = Finsupp.linearCombination ℂ B (B.repr y) :=
      (Module.Basis.linearCombination_repr (b := B) (x := y)).symm
    conv_lhs => rw [h1]
    exact Finsupp.linearCombination_apply_of_mem_supported (R := ℂ) (v := ⇑B)
      (l := B.repr y) (s := (B.repr y).support)
      (Finsupp.mem_supported_support ℂ (B.repr y))
  have hterm : ∀ S' : Finset O,
      B.repr (ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) * B S') S = 0 := by
    intro S'
    have hbo : b o = Finsupp.single o (1 : ℂ) := by simp [b]
    rw [← hbo, TauCeti.ExteriorAlgebra.ι_mul_basis b o S']
    split_ifs with hoS'
    · rw [map_zero]
      rfl
    · rw [bulkIntUnits_smul_eq, map_smul, Module.Basis.repr_self]
      have hne : insert o S' ≠ S := by
        intro h
        exact ho (h ▸ Finset.mem_insert_self o S')
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
        if_neg hne, mul_zero]
  have hmul : ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) * y =
      ∑ S' ∈ (B.repr y).support,
        B.repr y S' • (ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) * B S') := by
    conv_lhs => rw [hy]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [mul_smul_comm]
  rw [hmul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun S' _ => ?_
  rw [map_smul]
  change B.repr y S' • B.repr (ExteriorAlgebra.ι ℂ (Finsupp.single o (1 : ℂ)) * B S') S = 0
  rw [hterm S', smul_zero]

end HodgeAtoms

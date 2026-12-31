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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_wedge

public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- For an exterior-algebra substitution induced by a linear map that fixes all but finitely
many generators, extracting a fixed coefficient after applying the substitution is a finite
linear combination of coefficient functionals. -/
theorem exteriorAlgebra_coeff_map_finite {O : Type*} [LinearOrder O]
    (F : Finset O) (LO : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ))
    (hfix : ∀ o ∉ F, LO (Finsupp.single o 1) = Finsupp.single o 1)
    (S : Finset O) :
    ∃ (T : Finset (Finset O)) (c : Finset O → ℂ),
      ∀ y : ExteriorAlgebra ℂ (O →₀ ℂ),
        ((Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra).repr
            (ExteriorAlgebra.map LO y) S =
          ∑ S' ∈ T, c S' *
            ((Finsupp.basisSingleOne (R := ℂ) (ι := O)).ExteriorAlgebra).repr y S' := by
  classical
  let b := Finsupp.basisSingleOne (R := ℂ) (ι := O)
  let B := b.ExteriorAlgebra
  let V : Finset O := F ∪ S
  let T : Finset (Finset O) := V.powerset
  have hzero_out : ∀ S' : Finset O, ¬ S' ⊆ V →
      B.repr (ExteriorAlgebra.map LO (B S')) S = 0 := by
    intro S' hsub
    rw [Finset.not_subset] at hsub
    obtain ⟨o, hoS', hoV⟩ := hsub
    have hoF : o ∉ F := fun h => hoV (Finset.mem_union_left S h)
    have hoS : o ∉ S := fun h => hoV (Finset.mem_union_right F h)
    let S'' := S'.erase o
    have hnotin : o ∉ S'' := Finset.notMem_erase o S'
    have hbo : b o = Finsupp.single o 1 := by simp [b]
    have hb := TauCeti.ExteriorAlgebra.ι_mul_basis b o S''
    rw [if_neg hnotin, bulkIntUnits_smul_eq] at hb
    have hins : insert o S'' = S' := Finset.insert_erase hoS'
    have hmap := congrArg (ExteriorAlgebra.map LO) hb
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hbo, hfix o hoF, map_smul] at hmap
    have hc := congrArg (fun z => B.repr z S) hmap
    rw [exteriorAlgebra_coeff_iota_mul_eq_zero o hoS
      (ExteriorAlgebra.map LO (B S''))] at hc
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply] at hc
    have hcoeff_ins : B.repr (ExteriorAlgebra.map LO (B (insert o S''))) S = 0 := by
      have hunit : ∀ u : ℤˣ, ¬ ((u.val : ℤ) : ℂ) = 0 := by
        intro u
        rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> norm_num
      have hz := hc.symm
      exact (smul_eq_zero.mp hz).resolve_left (hunit _)
    simpa [hins] using hcoeff_ins
  have hcoeff_expand : ∀ y : ExteriorAlgebra ℂ (O →₀ ℂ),
      B.repr (ExteriorAlgebra.map LO y) S =
        ∑ S' ∈ (B.repr y).support,
          B.repr y S' * B.repr (ExteriorAlgebra.map LO (B S')) S := by
    intro y
    have hy : y = ∑ S' ∈ (B.repr y).support, B.repr y S' • B S' := by
      have h1 : y = Finsupp.linearCombination ℂ B (B.repr y) :=
        (Module.Basis.linearCombination_repr (b := B) (x := y)).symm
      conv_lhs => rw [h1]
      exact Finsupp.linearCombination_apply_of_mem_supported (R := ℂ) (v := ⇑B)
        (l := B.repr y) (s := (B.repr y).support)
        (Finsupp.mem_supported_support ℂ (B.repr y))
    conv_lhs => rw [hy]
    rw [map_sum]
    simp only [map_smul]
    rw [map_sum]
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [map_smul]
    simp [smul_eq_mul, mul_comm]
  refine ⟨T, fun S' => B.repr (ExteriorAlgebra.map LO (B S')) S, fun y => ?_⟩
  rw [hcoeff_expand y]
  have hzero_extra : ∀ S' ∈ (B.repr y).support, S' ∉ T →
      B.repr y S' * B.repr (ExteriorAlgebra.map LO (B S')) S = 0 := by
    intro S' hS' hT
    have hnot : ¬ S' ⊆ V := by
      intro hsub
      exact hT (Finset.mem_powerset.mpr hsub)
    rw [hzero_out S' hnot, mul_zero]
  calc
    (∑ S' ∈ (B.repr y).support,
        B.repr y S' * B.repr (ExteriorAlgebra.map LO (B S')) S)
        = ∑ S' ∈ (B.repr y).support.filter (fun S' => S' ∈ T),
            B.repr y S' * B.repr (ExteriorAlgebra.map LO (B S')) S := by
          symm
          apply Finset.sum_subset
          · intro S' hS'
            exact (Finset.mem_filter.mp hS').1
          · intro S' hS' hnot
            exact hzero_extra S' hS' (fun hT => hnot (Finset.mem_filter.mpr ⟨hS', hT⟩))
    _ = ∑ S' ∈ T, B.repr (ExteriorAlgebra.map LO (B S')) S * B.repr y S' := by
          rw [show (∑ S' ∈ (B.repr y).support.filter (fun S' => S' ∈ T),
              B.repr y S' * B.repr (ExteriorAlgebra.map LO (B S')) S) =
            ∑ S' ∈ (B.repr y).support.filter (fun S' => S' ∈ T),
              B.repr (ExteriorAlgebra.map LO (B S')) S * B.repr y S' from
            Finset.sum_congr rfl fun S' _ => mul_comm _ _]
          apply Finset.sum_subset
          · intro S' hS'
            exact (Finset.mem_filter.mp hS').2
          · intro S' hT hnot
            have hy0 : B.repr y S' = 0 := by
              by_contra hne
              have hmem : S' ∈ (B.repr y).support := Finsupp.mem_support_iff.mpr hne
              exact hnot (Finset.mem_filter.mpr ⟨hmem, hT⟩)
            rw [hy0, mul_zero]

end HodgeAtoms

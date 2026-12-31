module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import Mathlib.CategoryTheory.EqToHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation

/-!
Elements without bulk variables with a given scalar coefficient at one curve class.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "OddBasis[" d "]" =>
  Module.Basis.ExteriorAlgebra
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))
local notation "BulkBasis[" d "]" =>
  Module.Basis.tensorProduct (MvPolynomial.basisMonomials EvenIdx[d] ℂ) OddBasis[d]
local notation "Raw[" S "," C "," d "]" => ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])

open scoped Classical in
/-- For a scalar `s` and a curve class `c₀` there is an element which all bulk derivatives kill and
whose only nonzero coefficient is `s`, at `c₀` and the empty bulk monomial. -/
theorem exists_bulkFree_monomial
    (r : ℕ) (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {k : ℕ // 0 < k} → ℕ)
    (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 C degC wt d)
    {A : AlgCat.{0} ℂ} (hA : A = coneBulkCompletedAlgebra data)
    {τ : TopologicalSpace A} {z a : A} {Q : C → A} {b : {k : ℕ // 0 < k} → A}
    (hcoords : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then -2 else -1)
      (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b)
    (ops : @LaurentConeBulkOperators A _ _ τ C _ d z a Q b)
    (s : (blowupLaurent ℂ (r : ℤ)).1) (c₀ : C) :
    ∃ x : A, (∀ k, ops.bulkDerivative k x = 0) ∧
      ∀ c ν, coneBulkCoefficient data c ν ((CategoryTheory.eqToIso hA).toAlgEquiv x) =
        if c = c₀ ∧ ν = (0, ∅) then s else 0 := by
  classical
  let canon := degreewiseCompletionCanonicalMap data.quotData
  let p : Raw[(blowupLaurent ℂ (r : ℤ)).1, C, d] :=
    ((s ⊗ₜ[ℂ] (AddMonoidAlgebra.single c₀ (1 : ℂ))) ⊗ₜ[ℂ] (1 : BulkPoly[d]))
  let x : A := (CategoryTheory.eqToIso hA).toAlgEquiv.symm (canon p)
  have hx_apply : (CategoryTheory.eqToIso hA).toAlgEquiv x = canon p := by
    dsimp only [x]
    exact (CategoryTheory.eqToIso hA).toAlgEquiv.apply_symm_apply (canon p)
  have hcoeff : ∀ c ν,
      coneBulkCoefficient data c ν ((CategoryTheory.eqToIso hA).toAlgEquiv x) =
        if c = c₀ ∧ ν = (0, ∅) then s else 0 := by
    intro c ν
    rw [hx_apply]
    have hB : BulkBasis[d] (0, ∅) = (1 : BulkPoly[d]) := by
      rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
      have hfun : (fun s : EvenIdx[d] →₀ ℕ => MvPolynomial.monomial s (1 : ℂ)) 0 =
          MvPolynomial.monomial (0 : EvenIdx[d] →₀ ℕ) (1 : ℂ) := rfl
      rw [hfun, MvPolynomial.monomial_zero', MvPolynomial.C_1]
      have hext : OddBasis[d] ∅ = 1 := by
        rw [ExteriorAlgebra.basis_apply]
        exact ExteriorAlgebra.ιMulti_zero_apply _
      rw [hext]
      exact (Algebra.TensorProduct.one_def (R := ℂ)
        (A := MvPolynomial EvenIdx[d] ℂ)
        (B := ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))).symm
    have hrepr : ∀ ν : BulkIndex[d],
        BulkBasis[d].repr (1 : BulkPoly[d]) ν = if ν = (0, ∅) then 1 else 0 := by
      intro ν
      rw [← hB, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : (0, ∅) = ν
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h)]
    have hcurve : ∀ c : C,
        (AddMonoidAlgebra.single c₀ (1 : ℂ) : AddMonoidAlgebra ℂ C).coeff c =
          if c₀ = c then 1 else 0 := by
      intro c
      by_cases h : c₀ = c
      · subst h
        simp
      · rw [if_neg h]
        simp [h]
    dsimp only [canon, p]
    rw [finiteConeBulkCoefficientCanonical data c ν, coneTensorCoefficient_tmul]
    change (BulkBasis[d].repr (1 : BulkPoly[d]) ν) •
        (((AddMonoidAlgebra.single c₀ (1 : ℂ) : AddMonoidAlgebra ℂ C).coeff c) • s) =
      if c = c₀ ∧ ν = (0, ∅) then s else 0
    rw [hrepr ν, hcurve c]
    by_cases hc : c = c₀ <;> by_cases hν : ν = (0, ∅)
    · subst hc
      subst hν
      simp
    · simp [hc, hν]
    · have hc' : c₀ ≠ c := fun e => hc e.symm
      simp [hc, hc', hν]
    · have hc' : c₀ ≠ c := fun e => hc e.symm
      simp [hc, hc', hν]
  have hderiv : ∀ k, ops.bulkDerivative k x = 0 := by
    intro k
    have hzero : (CategoryTheory.eqToIso hA).toAlgEquiv (ops.bulkDerivative k x) = 0 := by
      refine coneBulkCoefficient_separation data
        ((CategoryTheory.eqToIso hA).toAlgEquiv (ops.bulkDerivative k x)) ?_
      intro c ν
      rw [coneBulkCoefficient_bulkDerivative_eq
        (if Even (r : ℤ) then -2 else -1)
        (by split_ifs <;> omega)
        (blowupLaurent ℂ (r : ℤ)) C degC wt d data A τ z a Q b hcoords ops hA k c ν x]
      by_cases hk : Even (d k)
      · rw [dif_pos hk]
        have hne : (ν.1 + Finsupp.single ⟨k, hk⟩ 1, ν.2) ≠ (0, ∅) := by
          intro hEq
          have h1 : ν.1 + Finsupp.single ⟨k, hk⟩ 1 = 0 := congrArg Prod.fst hEq
          have h2 : ν.1 ⟨k, hk⟩ + 1 = 0 := by
            simpa using congrArg (fun f : EvenIdx[d] →₀ ℕ => f ⟨k, hk⟩) h1
          omega
        rw [hcoeff c _]
        simp [hne]
      · rw [dif_neg hk]
        by_cases hmem : (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ∈ ν.2
        · rw [if_pos hmem]
        · rw [if_neg hmem]
          have hne : (ν.1, insert (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ν.2) ≠ (0, ∅) := by
            intro hEq
            have hm : (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ∈
                (ν.1, insert (⟨k, Nat.not_even_iff_odd.mp hk⟩ : OddIdx[d]) ν.2).2 := by
              simp
            rw [hEq] at hm
            simp at hm
          rw [hcoeff c _]
          simp [hne]
    exact (CategoryTheory.eqToIso hA).toAlgEquiv.injective (by simpa using hzero)
  exact ⟨x, hderiv, hcoeff⟩

end HodgeAtoms

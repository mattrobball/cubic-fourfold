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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_ext

public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- A linear substitution of finitely many bulk coordinates splits into a polynomial-factor
substitution on the even indices and an exterior substitution on the odd indices. -/
theorem linearSubstitution_bulkMap_tensor {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : Bulk[d] →ₐ[ℂ] Bulk[d])
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k) :
    ∃ (gE : EvenIdx[d] → MvPolynomial (EvenIdx[d]) ℂ)
      (LO : (OddIdx[d] →₀ ℂ) →ₗ[ℂ] (OddIdx[d] →₀ ℂ)),
      φ = Algebra.TensorProduct.map (MvPolynomial.aeval gE) (ExteriorAlgebra.map LO) ∧
      (∀ e : EvenIdx[d], MvPolynomial.IsHomogeneous (gE e) 1) ∧
      (∀ e : EvenIdx[d], (¬ ∃ γ : Fin (L + 1), j γ = e.1) → gE e = MvPolynomial.X e) ∧
      (∀ o : OddIdx[d], (¬ ∃ γ : Fin (L + 1), j γ = o.1) →
        LO (Finsupp.single o 1) = Finsupp.single o 1) := by
  classical
  let E := EvenIdx[d]
  let O := OddIdx[d]
  let gE : E → MvPolynomial E ℂ := fun e =>
    if h : ∃ β : Fin (L + 1), j β = e.1 then
      ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
        M h.choose α • (MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ) else 0
    else MvPolynomial.X e
  let od : O → (O →₀ ℂ) := fun o =>
    if h : ∃ β : Fin (L + 1), j β = o.1 then
      ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
        M h.choose α • (Finsupp.single (⟨j α, hα⟩ : O) (1 : ℂ)) else 0
    else Finsupp.single o 1
  let LO : (O →₀ ℂ) →ₗ[ℂ] (O →₀ ℂ) :=
    Finsupp.lsum ℂ (fun o => LinearMap.smulRight (LinearMap.id : ℂ →ₗ[ℂ] ℂ) (od o))
  have hLO_apply : ∀ o : O, LO (Finsupp.single o 1) = od o := by
    intro o
    simp [LO, Finsupp.lsum_single, LinearMap.smulRight_apply]
  have hgE_hom : ∀ e : E, MvPolynomial.IsHomogeneous (gE e) 1 := by
    intro e
    by_cases h : ∃ β : Fin (L + 1), j β = e.1
    · simp only [gE, dif_pos h]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ => ?_
      by_cases hα : Even (d (j α))
      · rw [dif_pos hα, MvPolynomial.smul_eq_C_mul]
        exact (MvPolynomial.isHomogeneous_X (R := ℂ) (σ := E) ⟨j α, hα⟩).C_mul (M h.choose α)
      · rw [dif_neg hα]
        exact MvPolynomial.isHomogeneous_zero (R := ℂ) (σ := E) 1
    · simp only [gE, dif_neg h]
      exact MvPolynomial.isHomogeneous_X (R := ℂ) (σ := E) e
  have hgE_fix : ∀ e : E, (¬ ∃ γ : Fin (L + 1), j γ = e.1) → gE e = MvPolynomial.X e := by
    intro e h
    simp [gE, h]
  have hLO_fix : ∀ o : O, (¬ ∃ γ : Fin (L + 1), j γ = o.1) →
      LO (Finsupp.single o 1) = Finsupp.single o 1 := by
    intro o h
    rw [hLO_apply]
    simp [od, h]
  have hsum_even : ∀ (β₀ : Fin (L + 1)) (k' : Pos) (hk' : Even (d k'))
      (hj₀ : j β₀ = k'),
      (∑ α : Fin (L + 1), M β₀ α • natBulkGenerator ℂ d (j α)) =
        ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
          M β₀ α • ((MvPolynomial.X (⟨j α, hα⟩ : E) : MvPolynomial E ℂ) ⊗ₜ[ℂ]
            (1 : ExteriorAlgebra ℂ (O →₀ ℂ))) else 0 := by
    intro β₀ k' hk' hj₀
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : Even (d (j α))
    · rw [natBulkGenerator_of_even ℂ d (j α) hα, dif_pos hα]
    · have hαo : Odd (d (j α)) := Nat.not_even_iff_odd.mp hα
      rw [natBulkGenerator_of_odd ℂ d (j α) hαo, dif_neg hα]
      have h0 : M β₀ α = 0 := by
        by_contra hne
        have hdeg := hM β₀ α hne
        rw [hj₀] at hdeg
        have hok : Odd (d k') := hdeg.symm ▸ hαo
        exact (Nat.not_even_iff_odd.mpr hok) hk'
      rw [h0, zero_smul]
  have hsum_odd : ∀ (β₀ : Fin (L + 1)) (k' : Pos) (hk' : Odd (d k'))
      (hj₀ : j β₀ = k'),
      (∑ α : Fin (L + 1), M β₀ α • natBulkGenerator ℂ d (j α)) =
        ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
          M β₀ α • ((1 : MvPolynomial E ℂ) ⊗ₜ[ℂ]
            ExteriorAlgebra.ι ℂ (Finsupp.single (⟨j α, hα⟩ : O) (1 : ℂ))) else 0 := by
    intro β₀ k' hk' hj₀
    refine Finset.sum_congr rfl fun α _ => ?_
    by_cases hα : Odd (d (j α))
    · rw [natBulkGenerator_of_odd ℂ d (j α) hα, dif_pos hα]
    · have hαe : Even (d (j α)) := Nat.not_odd_iff_even.mp hα
      rw [natBulkGenerator_of_even ℂ d (j α) hαe, dif_neg hα]
      have h0 : M β₀ α = 0 := by
        by_contra hne
        have hdeg := hM β₀ α hne
        rw [hj₀] at hdeg
        have hok : Even (d k') := hdeg.symm ▸ hαe
        exact (Nat.not_odd_iff_even.mpr hok) hk'
      rw [h0, zero_smul]
  refine ⟨gE, LO, ?_, hgE_hom, hgE_fix, hLO_fix⟩
  apply natBulkSuperPoly_algHom_ext
  intro k
  by_cases hk : Even (d k)
  · have hev_k : gE ⟨k, hk⟩ = if h : ∃ β : Fin (L + 1), j β = k then
        ∑ α : Fin (L + 1), if hα : Even (d (j α)) then
          M h.choose α • (MvPolynomial.X ⟨j α, hα⟩ : MvPolynomial E ℂ) else 0
      else MvPolynomial.X ⟨k, hk⟩ := rfl
    rw [hφ k, natBulkGenerator_of_even ℂ d k hk]
    simp only [Algebra.TensorProduct.map_tmul, map_one, MvPolynomial.aeval_X]
    rw [hev_k]
    by_cases h : ∃ β : Fin (L + 1), j β = k
    · have hRHS : bulkLinearSubstitution (natBulkGenerator ℂ d) j M k =
          ∑ α : Fin (L + 1), M h.choose α • natBulkGenerator ℂ d (j α) := by
        have h1 := bulkLinearSubstitution_apply_of_mem (natBulkGenerator ℂ d) j M hj h.choose
        rw [h.choose_spec] at h1
        exact h1
      rw [dif_pos h, hRHS, hsum_even h.choose k hk h.choose_spec,
        TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : Even (d (j α))
      · rw [dif_pos hα, dif_pos hα, TensorProduct.smul_tmul, TensorProduct.tmul_smul]
      · rw [dif_neg hα, dif_neg hα]
        simp
    · rw [dif_neg h,
        bulkLinearSubstitution_apply_of_not_mem (natBulkGenerator ℂ d) j M k h,
        natBulkGenerator_of_even ℂ d k hk]
  · have hko : Odd (d k) := Nat.not_even_iff_odd.mp hk
    have hod_k : od ⟨k, hko⟩ = if h : ∃ β : Fin (L + 1), j β = k then
        ∑ α : Fin (L + 1), if hα : Odd (d (j α)) then
          M h.choose α • (Finsupp.single ⟨j α, hα⟩ (1 : ℂ) : O →₀ ℂ) else 0
      else Finsupp.single ⟨k, hko⟩ (1 : ℂ) := rfl
    rw [hφ k, natBulkGenerator_of_odd ℂ d k hko]
    simp only [Algebra.TensorProduct.map_tmul, map_one,
      ExteriorAlgebra.map_apply_ι]
    rw [hLO_apply, hod_k]
    by_cases h : ∃ β : Fin (L + 1), j β = k
    · have hRHS : bulkLinearSubstitution (natBulkGenerator ℂ d) j M k =
          ∑ α : Fin (L + 1), M h.choose α • natBulkGenerator ℂ d (j α) := by
        have h1 := bulkLinearSubstitution_apply_of_mem (natBulkGenerator ℂ d) j M hj h.choose
        rw [h.choose_spec] at h1
        exact h1
      rw [dif_pos h, hRHS, hsum_odd h.choose k hko h.choose_spec,
        map_sum, TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      by_cases hα : Odd (d (j α))
      · rw [dif_pos hα, dif_pos hα, map_smul, TensorProduct.tmul_smul]
      · rw [dif_neg hα, dif_neg hα, map_zero, TensorProduct.tmul_zero]
    · rw [dif_neg h,
        bulkLinearSubstitution_apply_of_not_mem (natBulkGenerator ℂ d) j M k h,
        natBulkGenerator_of_odd ℂ d k hko]

end HodgeAtoms

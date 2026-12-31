module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_monomial
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkGenerator

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open QRR

/-- Unfolding equation for `eulerStageMonomial`: the stage class of the monomial with the formal
parameters in increasing order. -/
theorem eulerStageMonomial_def {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ) (d : Γ) (m : J →₀ ℕ) :
    eulerStageMonomial ω degx pos n d m =
      Ideal.Quotient.mk (novikovFiltration ω degx pos n)
        (eulerPolyMonomial Γ degx 0 d *
          ((m.toMultiset.sort (· ≤ ·)).map (eulerPolyVar Γ degx)).prod) := by
  rfl

/-- The Koszul twist of a Novikov monomial `λ^a Q^d` multiplies it by `(-1)^(q * degΓ d)`. -/
theorem eulerKoszulTwist_eulerPolyMonomial {Γ J : Type} [AddCommMonoid Γ]
    (degx : J → ℤ) (degΓ : Γ →+ ℤ) (q : ℤ) (a : ℤ) (d : Γ) :
    eulerKoszulTwist degx degΓ q (eulerPolyMonomial Γ degx a d) =
      ((-1 : ℂ) ^ (q * degΓ d)) • eulerPolyMonomial Γ degx a d := by
  change Algebra.TensorProduct.map _ _
    (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ]
      (1 : BulkSuperPolynomialAlgebra ℂ degx)) = _
  rw [Algebra.TensorProduct.map_tmul, map_one,
    AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AddMonoidAlgebra.toMultiplicativeAlgEquiv_single,
    MonoidAlgebra.charTwist_single, AddMonoidAlgebra.toMultiplicativeAlgEquiv_symm_single]
  simp [eulerPolyMonomial, laurentPolyMonomial]
  show AddMonoidAlgebra.single (a, d) ((-1 : ℂ) ^ (q * degΓ d)) ⊗ₜ[ℂ]
        (1 : BulkSuperPolynomialAlgebra ℂ degx) =
      ((-1 : ℂ) ^ (q * degΓ d)) •
        (AddMonoidAlgebra.single (a, d) (1 : ℂ) ⊗ₜ[ℂ]
          (1 : BulkSuperPolynomialAlgebra ℂ degx))
  simp [TensorProduct.smul_tmul', AddMonoidAlgebra.smul_single]

/-- The Koszul twist of a bulk variable fixes it when its degree is even and multiplies it by
`(-1)^q` when its degree is odd. -/
theorem eulerKoszulTwist_eulerPolyVar {Γ J : Type} [AddCommMonoid Γ]
    (degx : J → ℤ) (degΓ : Γ →+ ℤ) (q : ℤ) (j : J) :
    eulerKoszulTwist degx degΓ q (eulerPolyVar Γ degx j) =
      if Odd (degx j) then ((-1 : ℂ) ^ q) • eulerPolyVar Γ degx j
      else eulerPolyVar Γ degx j := by
  by_cases hodd : Odd (degx j)
  · have heven : ¬ Even (degx j) := fun he => (Int.not_odd_iff_even.mpr he) hodd
    rw [ite_eq_left hodd]
    change Algebra.TensorProduct.map _ _
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_right heven,
      Algebra.TensorProduct.map_tmul, map_one, ExteriorAlgebra.map_apply_ι]
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, TensorProduct.tmul_smul,
      eulerPolyVar, laurentPolyVar, bulkGenerator, dite_eq_right heven]
    rfl
  · have heven : Even (degx j) := Int.not_odd_iff_even.mp hodd
    rw [ite_eq_right hodd]
    change Algebra.TensorProduct.map _ _
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) = _
    rw [Algebra.TensorProduct.map_tmul, map_one, bulkGenerator, dite_eq_left heven,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
    simp only [eulerPolyVar, laurentPolyVar, bulkGenerator, dite_eq_left heven]

/-- Bulk variables supercommute according to their degree parity. -/
theorem eulerPolyVar_mul_anticomm {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (degx : J → ℤ) (i j : J) :
    eulerPolyVar Γ degx i * eulerPolyVar Γ degx j =
      superSwapSign degx i j • (eulerPolyVar Γ degx j * eulerPolyVar Γ degx i) := by
  classical
  have hanti : ∀ (v w : ({a : J // Odd (degx a)} →₀ ℂ)),
      ExteriorAlgebra.ι ℂ v * ExteriorAlgebra.ι ℂ w =
        -(ExteriorAlgebra.ι ℂ w * ExteriorAlgebra.ι ℂ v) := by
    intro v w
    have h0 := ExteriorAlgebra.ι_sq_zero (R := ℂ) (v + w)
    have hι : ExteriorAlgebra.ι ℂ (v + w) = ExteriorAlgebra.ι ℂ v + ExteriorAlgebra.ι ℂ w :=
      map_add (ExteriorAlgebra.ι ℂ) v w
    rw [hι] at h0
    simp only [add_mul, mul_add, ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  change ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx i) *
      ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) =
    superSwapSign degx i j •
      (((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx j) *
        ((1 : AddMonoidAlgebra ℂ (ℤ × Γ)) ⊗ₜ[ℂ] bulkGenerator ℂ degx i))
  rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  simp only [one_mul]
  rw [← TensorProduct.tmul_smul]
  congr 1
  simp only [bulkGenerator]
  by_cases hi : Even (degx i)
  · have hni : ¬ Odd (degx i) := fun ho => (Int.not_odd_iff_even.mpr hi) ho
    by_cases hj : Even (degx j)
    · have hnj : ¬ Odd (degx j) := fun ho => (Int.not_odd_iff_even.mpr hj) ho
      rw [superSwapSign_def, ite_eq_right (fun h => hni h.1),
        dite_eq_left hi, dite_eq_left hj]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_smul, mul_comm]
    · have hjo : Odd (degx j) := Int.not_even_iff_odd.mp hj
      rw [superSwapSign_def, ite_eq_right (fun h => hni h.1),
        dite_eq_left hi, dite_eq_right hj]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_smul]
  · have hio : Odd (degx i) := Int.not_even_iff_odd.mp hi
    by_cases hj : Even (degx j)
    · have hnj : ¬ Odd (degx j) := fun ho => (Int.not_odd_iff_even.mpr hj) ho
      rw [superSwapSign_def, ite_eq_right (fun h => hnj h.2),
        dite_eq_right hi, dite_eq_left hj]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, one_smul]
    · have hjo : Odd (degx j) := Int.not_even_iff_odd.mp hj
      rw [superSwapSign_def, ite_eq_left ⟨hio, hjo⟩,
        dite_eq_right hi, dite_eq_right hj]
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, neg_one_smul]
      have hh : ExteriorAlgebra.ι ℂ
            (Finsupp.single (⟨i, hio⟩ : {a : J // Odd (degx a)}) (1 : ℂ)) *
          ExteriorAlgebra.ι ℂ
            (Finsupp.single (⟨j, hjo⟩ : {a : J // Odd (degx a)}) (1 : ℂ)) =
          -(ExteriorAlgebra.ι ℂ
              (Finsupp.single (⟨j, hjo⟩ : {a : J // Odd (degx a)}) (1 : ℂ)) *
            ExteriorAlgebra.ι ℂ
              (Finsupp.single (⟨i, hio⟩ : {a : J // Odd (degx a)}) (1 : ℂ))) :=
        hanti _ _
      rw [hh]
      simp [TensorProduct.tmul_neg]

end HodgeAtoms


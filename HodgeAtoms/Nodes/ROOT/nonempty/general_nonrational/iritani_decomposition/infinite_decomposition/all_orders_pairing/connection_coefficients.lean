module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct Classical

namespace HodgeAtoms

/-- The class-valued coefficient of an element of `H ⊗ T`: the coefficient is read on the second factor. -/
noncomputable def tensorCoefficient {H T HY : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup HY] [Module ℂ HY]
    (cls : H →ₗ[ℂ] HY) (c : T →ₗ[ℂ] ℂ) : H ⊗[ℂ] T →ₗ[ℂ] HY :=
  (TensorProduct.rid ℂ HY).toLinearMap ∘ₗ TensorProduct.map cls c

theorem tensorCoefficient_tmul {H T HY : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup HY] [Module ℂ HY]
    (cls : H →ₗ[ℂ] HY) (c : T →ₗ[ℂ] ℂ) (x : H) (t : T) :
    tensorCoefficient cls c (x ⊗ₜ[ℂ] t) = c t • cls x := by
  simp [tensorCoefficient]

/-- If an operator on the coefficients multiplies one coefficient by a number and moves it to another
place, so does its extension to `H ⊗ T`. -/
theorem tensorCoefficient_lTensor {H T HY : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup T] [Module ℂ T] [AddCommGroup HY] [Module ℂ HY]
    (cls : H →ₗ[ℂ] HY) (c c' : T →ₗ[ℂ] ℂ) (D : T →ₗ[ℂ] T) (k : ℂ)
    (h : ∀ t, c (D t) = k * c' t) (y : H ⊗[ℂ] T) :
    tensorCoefficient cls c (LinearMap.lTensor H D y) = k • tensorCoefficient cls c' y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x t => rw [LinearMap.lTensor_tmul, tensorCoefficient_tmul, tensorCoefficient_tmul, h, mul_smul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy, smul_add]

section

variable (Y : SmoothProjectiveComplexVariety)
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (d : {k : ℕ // 0 < k} → ℕ) (enum : J ≃ {k : ℕ // 0 < k})
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    {H : Type} [AddCommGroup H] [Module ℂ H] {ι : Type} [Fintype ι]
    (T : AlgCat.{0} ℂ) [TopologicalSpace T] {C : Type} [AddCommMonoid C]
    {z a : T} {Q : C → T} {β : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q β)
    (basis : ι → H) (u : ι → T)
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    {Ξ : Type} (κ : Ξ → H) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ)
    (coeff : ℕ → Λ → (J →₀ ℕ) → T →ₗ[ℂ] ℂ)
    (cls : H →ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hz : ∀ l m t, coeff 0 l m (z * t) = 0)
    (hz' : ∀ n l m t, coeff (n + 1) l m (z * t) = coeff n l m t)
    (hrep : ∀ n l m t, (∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) → coeff n l m t = 0)
    (τ : Λ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (c₀ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m, tensorCoefficient cls (coeff 0 l m) (∑ i, basis i ⊗ₜ[ℂ] u i) =
      τ l m + if (l, m) = 0 then c₀ else 0)
    (y : H ⊗[ℂ] T)
    (v : Λ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m n, (v l m).coeff n = tensorCoefficient cls (coeff n l m) y)

include hz hz' hrep hτ hv in
/-- The coefficient family of the pulled-back connection operator in a bulk direction is the bulk
derivative family of the coefficient family: the operator `z ∂_j + (∂_j u) ⋆` is read in coefficients, where
the star product is given in coefficients and constant terms of the parameter do not matter. -/
theorem parameterPullbackOperators_bulk_coefficients (j : J)
    (hbulk : ∀ n l m t, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      coeff n l m (ops.bulkDerivative (enum j) t) =
        ((fourierLeftBulkCoefficient (fun i => 2 - (d (enum i) : ℤ)) j m : ℤ) : ℂ) *
          coeff n l (m + Finsupp.single j 1) t)
    (hstar : ∀ n l m, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      tensorCoefficient cls (coeff n l m) ((TensorProduct.comm ℂ H T).symm
          (star (TensorProduct.comm ℂ H T (LinearMap.lTensor H (ops.bulkDerivative (enum j))
            (∑ i, basis i ⊗ₜ[ℂ] u i))) (TensorProduct.comm ℂ H T y))) =
        (bulkStarFamily Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ
          (2 - (d (enum j) : ℤ)) (fun l' m' => tensorCoefficient cls (coeff 0 l' m')
            (LinearMap.lTensor H (ops.bulkDerivative (enum j)) (∑ i, basis i ⊗ₜ[ℂ] u i)))
          v l m).coeff n)
    (n : ℕ) (l : Λ) (m : J →₀ ℕ) :
    tensorCoefficient cls (coeff n l m)
        ((parameterPullbackOperators T d ops basis u star κ χ w).1 (enum j) y) =
      (bulkVPrime Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ v j l m).coeff n := by
  by_cases hm : ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j
  · rw [bulkVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hm, Polynomial.coeff_zero]
    have h0 : coeff n l m = 0 := LinearMap.ext fun t => hrep n l m t hm
    simp [tensorCoefficient, h0]
  have hfam : (fun l' m' => tensorCoefficient cls (coeff 0 l' m')
      (LinearMap.lTensor H (ops.bulkDerivative (enum j)) (∑ i, basis i ⊗ₜ[ℂ] u i))) =
      fun l' m' => ((fourierLeftBulkCoefficient (fun i => 2 - (d (enum i) : ℤ)) j m' : ℤ) : ℂ) •
        τ l' (m' + Finsupp.single j 1) := by
    funext l' m'
    by_cases hm' : ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m' j
    · have h0 : coeff 0 l' m' = 0 := LinearMap.ext fun t => hrep 0 l' m' t hm'
      have h1 : fourierLeftBulkCoefficient (fun i => 2 - (d (enum i) : ℤ)) j m' = 0 := by
        obtain ⟨i, hi, hi'⟩ := hm'
        exact fourierLeftBulkCoefficient_eq_zero_of_repeated_odd _ _ _
          ⟨i, hi, lt_of_lt_of_le hi' (Nat.le_add_right _ _)⟩
      simp [tensorCoefficient, h0, h1]
    · rw [tensorCoefficient_lTensor cls _ _ _ _ (fun t => hbulk 0 l' m' t hm'), hτ, if_neg, add_zero]
      intro h
      have h2 := DFunLike.congr_fun (Prod.mk.inj h).2 j
      simp at h2
  rw [bulkVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ hm, Polynomial.coeff_add,
    bulkStarTauV_eq_bulkStarFamily, ← hfam, ← hstar n l m hm]
  unfold parameterPullbackOperators
  dsimp only
  rw [map_add]
  congr 1
  cases n with
  | zero =>
    rw [bulkDerivV1_coeff_zero, tensorCoefficient_lTensor cls _ 0 _ 0 (fun t => ?_), zero_smul]
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hz, zero_mul]
  | succ n =>
    rw [bulkDerivV1_coeff_succ, hv]
    refine tensorCoefficient_lTensor cls _ _ _ _ (fun t => ?_) y
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hz', hbulk n l m t hm]

include hz hz' hrep hτ hv in
/-- The coefficient family of the pulled-back connection operator in a curve direction is the divisor
derivative family of the coefficient family: the operator `z D + (κ + D u) ⋆` is read in coefficients, where
`D` multiplies the coefficient at the exponent `l` by `η l`. -/
theorem parameterPullbackOperators_curve_coefficients (x : Ξ) (η : Λ →+ ℂ)
    (hone : ∀ l m, coeff 0 l m 1 = if (l, m) = 0 then 1 else 0)
    (hcurve : ∀ n l m t, coeff n l m (ops.curveDerivation (χ x) (w x) t) = η l * coeff n l m t)
    (hstar : ∀ n l m, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      tensorCoefficient cls (coeff n l m) ((TensorProduct.comm ℂ H T).symm
          (star (TensorProduct.comm ℂ H T (κ x ⊗ₜ[ℂ] (1 : T) +
            LinearMap.lTensor H (ops.curveDerivation (χ x) (w x)) (∑ i, basis i ⊗ₜ[ℂ] u i)))
            (TensorProduct.comm ℂ H T y))) =
        (bulkStarFamily Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ
          0 (fun l' m' => tensorCoefficient cls (coeff 0 l' m') (κ x ⊗ₜ[ℂ] (1 : T) +
            LinearMap.lTensor H (ops.curveDerivation (χ x) (w x)) (∑ i, basis i ⊗ₜ[ℂ] u i)))
          v l m).coeff n)
    (n : ℕ) (l : Λ) (m : J →₀ ℕ) :
    tensorCoefficient cls (coeff n l m)
        ((parameterPullbackOperators T d ops basis u star κ χ w).2 x y) =
      (divisorVPrime Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor η (cls (κ x))
        τ v l m).coeff n := by
  by_cases hm : ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j
  · have h0 : coeff n l m = 0 := LinearMap.ext fun t => hrep n l m t hm
    rw [divisorVPrime_of_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm, Polynomial.coeff_zero]
    simp [tensorCoefficient, h0]
  have hfam : (fun l' m' => tensorCoefficient cls (coeff 0 l' m') (κ x ⊗ₜ[ℂ] (1 : T) +
      LinearMap.lTensor H (ops.curveDerivation (χ x) (w x)) (∑ i, basis i ⊗ₜ[ℂ] u i))) =
      divisorLetterFamily η (cls (κ x)) τ := by
    funext l' m'
    rw [map_add, tensorCoefficient_tmul, hone,
      tensorCoefficient_lTensor cls _ _ _ _ (fun t => hcurve 0 l' m' t), hτ, divisorLetterFamily_def]
    by_cases h : (l', m') = 0
    · have hl : l' = 0 := (Prod.mk.inj h).1
      rw [if_pos h, if_pos h, if_pos h, hl, map_zero, one_smul, zero_smul, zero_smul, zero_add, add_zero]
    · rw [if_neg h, if_neg h, if_neg h, zero_smul, add_zero, zero_add, add_zero]
  rw [divisorVPrime_of_not_repeated _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm, Polynomial.coeff_add, ← hfam,
    ← hstar n l m hm]
  unfold parameterPullbackOperators
  dsimp only
  rw [map_add]
  congr 1
  cases n with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, tensorCoefficient_lTensor cls _ 0 _ 0 (fun t => ?_), zero_smul]
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hz, zero_mul]
  | succ n =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_smul, hv]
    refine tensorCoefficient_lTensor cls _ _ _ _ (fun t => ?_) y
    rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, hz', hcurve n l m t]

end

end HodgeAtoms

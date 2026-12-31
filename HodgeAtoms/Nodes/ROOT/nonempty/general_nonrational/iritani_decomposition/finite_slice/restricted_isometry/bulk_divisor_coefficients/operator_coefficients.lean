module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct Classical

namespace HodgeAtoms

/-- The coefficientwise formula for the evaluated product `star` on `T ⊗ H`: the coefficient of
`star x y` is the `bulkStarFamily` coefficient at the coefficient family of `x` and the polynomial
family of `y`. This is the shape of the conclusion of `evaluatedProduct_coefficients_general`. -/
def HasProductCoefficientFormula
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (t : ℤ)
    {H T : Type*} [AddCommGroup H] [Module ℂ H] [Ring T] [Algebra ℂ T]
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    (cls : H →ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (coeff : ℕ → L → (J →₀ ℕ) → (T →ₗ[ℂ] ℂ)) : Prop :=
  ∀ (x y : T ⊗[ℂ] H)
    (v_poly : L → (J →₀ ℕ) → Polynomial
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (n : ℕ) (l : L) (m : J →₀ ℕ),
    (∀ l' m' n', (v_poly l' m').coeff n' =
      tensorCoefficient cls (coeff n' l' m')
        ((TensorProduct.comm ℂ H T).symm y)) →
    tensorCoefficient cls (coeff n l m)
        ((TensorProduct.comm ℂ H T).symm (star x y)) =
      (bulkStarFamily Y theta exponent character b deg B cor τ t
        (fun l' m' => tensorCoefficient cls (coeff 0 l' m')
          ((TensorProduct.comm ℂ H T).symm x))
        v_poly l m).coeff n

/-- The product-coefficient formula applied to the first argument `lTensor H D uVec` and the second
argument `y` gives the `hstar` hypothesis of the coefficientwise connection theorems. -/
theorem tensorCoefficient_star_lTensor_of_formula
    {Y : SmoothProjectiveComplexVariety}
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (t : ℤ)
    {H T : Type*} [AddCommGroup H] [Module ℂ H] [Ring T] [Algebra ℂ T]
    (star : (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H) →+ (T ⊗[ℂ] H))
    (cls : H →ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (coeff : ℕ → L → (J →₀ ℕ) → (T →ₗ[ℂ] ℂ))
    (hprod : HasProductCoefficientFormula Y theta exponent character b deg B cor τ t
      star cls coeff)
    (D : T →ₗ[ℂ] T) (uVec : H ⊗[ℂ] T) (y : H ⊗[ℂ] T)
    (v_poly : L → (J →₀ ℕ) → Polynomial
      (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv : ∀ l m n, (v_poly l m).coeff n =
      tensorCoefficient cls (coeff n l m) y)
    (n : ℕ) (l : L) (m : J →₀ ℕ) :
    tensorCoefficient cls (coeff n l m)
        ((TensorProduct.comm ℂ H T).symm
          (star (TensorProduct.comm ℂ H T (LinearMap.lTensor H D uVec))
            (TensorProduct.comm ℂ H T y))) =
      (bulkStarFamily Y theta exponent character b deg B cor τ t
        (fun l' m' => tensorCoefficient cls (coeff 0 l' m')
          (LinearMap.lTensor H D uVec))
        v_poly l m).coeff n := by
  classical
  let x : T ⊗[ℂ] H := TensorProduct.comm ℂ H T
    (LinearMap.lTensor H D uVec)
  let y' : T ⊗[ℂ] H := TensorProduct.comm ℂ H T y
  have hx : (TensorProduct.comm ℂ H T).symm x =
      LinearMap.lTensor H D uVec := by
    dsimp only [x]
    rw [LinearEquiv.symm_apply_apply]
  have hy : (TensorProduct.comm ℂ H T).symm y' = y := by
    dsimp only [y']
    rw [LinearEquiv.symm_apply_apply]
  have hv' : ∀ l' m' n', (v_poly l' m').coeff n' =
      tensorCoefficient cls (coeff n' l' m')
        ((TensorProduct.comm ℂ H T).symm y') := by
    intro l' m' n'
    rw [hy]
    exact hv l' m' n'
  have h := hprod x y' v_poly n l m hv'
  rw [hx] at h
  simpa only [x, y'] using h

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
/-- The coefficientwise bulk connection formula follows from the product-coefficient formula and
the left bulk coefficient law. -/
theorem parameterPullbackOperators_bulk_coefficients_of_product (j : J)
    (hprod : ∀ t : ℤ, HasProductCoefficientFormula Y
      (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ t
      star cls coeff)
    (hbulk : ∀ n l m t, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      coeff n l m (ops.bulkDerivative (enum j) t) =
        ((fourierLeftBulkCoefficient (fun i => 2 - (d (enum i) : ℤ)) j m : ℤ) : ℂ) *
          coeff n l (m + Finsupp.single j 1) t)
    (n : ℕ) (l : Λ) (m : J →₀ ℕ) :
    tensorCoefficient cls (coeff n l m)
        ((parameterPullbackOperators T d ops basis u star κ χ w).1 (enum j) y) =
      (bulkVPrime Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ v j l m).coeff n := by
  have hstar : ∀ n l m, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      tensorCoefficient cls (coeff n l m)
        ((TensorProduct.comm ℂ H T).symm
          (star (TensorProduct.comm ℂ H T (LinearMap.lTensor H (ops.bulkDerivative (enum j))
            (∑ i, basis i ⊗ₜ[ℂ] u i))) (TensorProduct.comm ℂ H T y))) =
      (bulkStarFamily Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ
        (2 - (d (enum j) : ℤ))
        (fun l' m' => tensorCoefficient cls (coeff 0 l' m')
          (LinearMap.lTensor H (ops.bulkDerivative (enum j)) (∑ i, basis i ⊗ₜ[ℂ] u i)))
        v l m).coeff n := by
    intro n l m hm
    exact tensorCoefficient_star_lTensor_of_formula
      (Y := Y) (theta := fun i => 2 - (d (enum i) : ℤ)) exponent character
      b deg B cor τ (2 - (d (enum j) : ℤ)) star cls coeff
      (hprod (2 - (d (enum j) : ℤ))) (ops.bulkDerivative (enum j))
      (∑ i, basis i ⊗ₜ[ℂ] u i) y v hv n l m
  apply parameterPullbackOperators_bulk_coefficients (j := j) (hbulk := hbulk)
    (hstar := hstar) (n := n) (l := l) (m := m)
  all_goals assumption

include hz hz' hrep hτ hv in
/-- The coefficientwise curve connection formula follows from the product-coefficient formula and
the curve derivation coefficient law. -/
theorem parameterPullbackOperators_curve_coefficients_of_product (x : Ξ) (η : Λ →+ ℂ)
    (hprod : ∀ t : ℤ, HasProductCoefficientFormula Y
      (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ t
      star cls coeff)
    (hone : ∀ l m, coeff 0 l m 1 = if (l, m) = 0 then 1 else 0)
    (hcurve : ∀ n l m t, coeff n l m (ops.curveDerivation (χ x) (w x) t) = η l * coeff n l m t)
    (n : ℕ) (l : Λ) (m : J →₀ ℕ) :
    tensorCoefficient cls (coeff n l m)
        ((parameterPullbackOperators T d ops basis u star κ χ w).2 x y) =
      (divisorVPrime Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor η (cls (κ x))
        τ v l m).coeff n := by
  -- the first argument here is the full `κ x + D u` vector, not just `D u`
  have hstarFull : ∀ n l m, (¬ ∃ j, Odd (2 - (d (enum j) : ℤ)) ∧ 1 < m j) →
      tensorCoefficient cls (coeff n l m)
        ((TensorProduct.comm ℂ H T).symm
          (star (TensorProduct.comm ℂ H T (κ x ⊗ₜ[ℂ] (1 : T) +
            LinearMap.lTensor H (ops.curveDerivation (χ x) (w x))
              (∑ i, basis i ⊗ₜ[ℂ] u i))) (TensorProduct.comm ℂ H T y))) =
        (bulkStarFamily Y (fun i => 2 - (d (enum i) : ℤ)) exponent character b deg B cor τ 0
          (fun l' m' => tensorCoefficient cls (coeff 0 l' m') (κ x ⊗ₜ[ℂ] (1 : T) +
            LinearMap.lTensor H (ops.curveDerivation (χ x) (w x))
              (∑ i, basis i ⊗ₜ[ℂ] u i)))
          v l m).coeff n := by
    intro n l m hm
    classical
    let D := ops.curveDerivation (χ x) (w x)
    let uVec := ∑ i, basis i ⊗ₜ[ℂ] u i
    let xH : H ⊗[ℂ] T := κ x ⊗ₜ[ℂ] (1 : T) + LinearMap.lTensor H D uVec
    let x' : T ⊗[ℂ] H := TensorProduct.comm ℂ H T xH
    let y' : T ⊗[ℂ] H := TensorProduct.comm ℂ H T y
    have hx : (TensorProduct.comm ℂ H T).symm x' = xH := by
      dsimp only [x']
      rw [LinearEquiv.symm_apply_apply]
    have hy : (TensorProduct.comm ℂ H T).symm y' = y := by
      dsimp only [y']
      rw [LinearEquiv.symm_apply_apply]
    have hv' : ∀ l' m' n', (v l' m').coeff n' =
        tensorCoefficient cls (coeff n' l' m')
          ((TensorProduct.comm ℂ H T).symm y') := by
      intro l' m' n'
      rw [hy]
      exact hv l' m' n'
    have h := (hprod 0) x' y' v n l m hv'
    rw [hx] at h
    simpa only [x', y', xH, uVec, D] using h
  apply parameterPullbackOperators_curve_coefficients (x := x) (η := η) (hone := hone)
    (hcurve := hcurve) (hstar := hstarFull) (n := n) (l := l) (m := m)
  all_goals assumption

end

end HodgeAtoms

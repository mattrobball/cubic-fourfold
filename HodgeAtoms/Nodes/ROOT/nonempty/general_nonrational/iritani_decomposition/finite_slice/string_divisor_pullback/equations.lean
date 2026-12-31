module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import Mathlib.RingTheory.LaurentSeries

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped AlgebraicGeometry DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

open scoped Classical in
/-- The primary unit-insertion vanishing (`unit_forgetting`) on `X` and `Z`, the same vanishing
for the full translated center unit `-(r - 1) λ_j · 1` with `λ_j = lambdaPhase(r, j) * w⁻¹`
(`w = 𝔮^{-1/(r-1)}`) in the stable range `β ≠ 0 ∨ 3 ≤ n`, and the genus-zero primary Divisor
equation (`divisor_equation`) on `Z`. The codimension satisfies `2 ≤ r`, so `r - 1 ≥ 1`,
`Fin (r - 1)` is nonempty and the Laurent generator `w = 𝔮^{-1/(r-1)}` is defined (the case
`r = 1` is excluded). -/
noncomputable def finiteSliceStringDivisorEquations
    (X Zvar : SmoothProjectiveComplexVariety) (r : ℕ) (_hr : 2 ≤ r) : Prop :=
  -- Primary unit-insertion vanishing of `unit_forgetting` for `Y = X` and `Y = Z`.
  (∀ (Y : SmoothProjectiveComplexVariety), Y = X ∨ Y = Zvar →
    ∀ (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
      (β ≠ 0 ∨ 3 ≤ n) →
      ∀ ins : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
        primaryCorrelator Y (n + 1) β (Fin.cases 1 ins) = 0) ∧
  -- Translated-unit vanishing for `-(r - 1) λ_j · 1` with full `λ_j = lambdaPhase(r, j) * w⁻¹`.
  (∀ (j : Fin (r - 1)) (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Zvar.over)),
      (β ≠ 0 ∨ 3 ≤ n) →
      ∀ (ins : Fin n → OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ) (k : ℤ),
        let wVar : LaurentSeries ℂ := HahnSeries.single (1 : ℤ) (1 : ℂ)
        let lambdaJ : LaurentSeries ℂ := HahnSeries.C (lambdaPhase r j.val) * wVar⁻¹
        let transUnit : LaurentSeries ℂ :=
          -HahnSeries.C (((r - 1 : ℕ) : ℂ)) * lambdaJ
        primaryCorrelator Zvar (n + 1) β
          (Fin.cases ((transUnit.coeff k) •
            (1 : OrdinaryCohomologyRing (ComplexPoint Zvar.over) ℂ)) ins) = 0) ∧
  -- Genus-zero primary Divisor equation on `Z`.
  (∀ (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Zvar.over)),
      β ≠ 0 →
      let TZ : TopCat.{0} := TopCat.of (ComplexPoint Zvar.over)
      let HZ : ℕ → Type := fun q =>
        ↥(TZ.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
      let βℂ : AlgebraicTopology.Singular.Homology ℂ TZ 2 :=
        HodgeAtoms.integralToComplexHomology (ComplexPoint Zvar.over) 2
          (HodgeAtoms.IntegralKronecker.homologyComparison TZ 2 β)
      ∀ (Ddiv : HZ 2) (ins : Fin n → ⨁ q : ℕ, HZ q),
        primaryCorrelator Zvar (n + 1) β (Fin.cases (DirectSum.lof ℂ ℕ HZ 2 Ddiv) ins) =
          (TZ.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 Ddiv).hom βℂ *
            primaryCorrelator Zvar n β ins)

end HodgeAtoms

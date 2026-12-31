module

public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.cohomological_center_chern_gaussian.leading_term
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase

public noncomputable section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- The leading coefficient of the cohomological center Chern-Gaussian
series on a monomial input: the ramified Gaussian rescaling contributes
the factor `lambdaPhase^(l+1)` and the input leading term is preserved. -/
theorem gaussianLeadingCoeff
    (F : Type) [TopologicalSpace F] (r : ℕ) (hr : 2 ≤ r) (j l : Fin (r - 1))
    (ch : Fin r → Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (w : OrdinaryCohomologyRing F ℂ) :
    (cohomologicalCenterChernGaussian F r hr j ch
      (HahnSeries.single (-((l.val : ℤ) + 1))
        (LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • w)))).coeff (-((l.val : ℤ) + 1))
      = (lambdaPhase r j.val) ^ ((l.val : ℤ) + 1) •
        LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • w) := by
  let f : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    HahnSeries.single (-((l.val : ℤ) + 1)) (LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • w))
  have hcast : -(((l.val + 1 : ℕ) : ℤ)) = -((l.val : ℤ) + 1) := by push_cast; ring
  have hcast' : ((l.val + 1 : ℕ) : ℤ) = (l.val : ℤ) + 1 := by push_cast; ring
  have hf : ∀ k < -(((l.val + 1 : ℕ) : ℤ)), f.coeff k = 0 := by
    intro k hk
    rw [hcast] at hk
    exact HahnSeries.coeff_single_of_ne (ne_of_lt hk)
  have h2 := (cohomologicalCenterChernGaussian_leading_term F r hr j ch (l.val + 1) f hf).2
  rw [hcast] at h2
  have hcoeff : f.coeff (-((l.val : ℤ) + 1)) = LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • w) := by
    show (HahnSeries.single (-((l.val : ℤ) + 1)) (LaurentPolynomial.C (((-1 : ℂ) ^ l.val) • w)) :
        LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).coeff (-((l.val : ℤ) + 1)) = _
    exact HahnSeries.coeff_single_same _ _
  change (cohomologicalCenterChernGaussian F r hr j ch f).coeff (-((l.val : ℤ) + 1)) = _
  rw [h2, hcoeff, ← hcast', zpow_natCast]

end HodgeAtoms

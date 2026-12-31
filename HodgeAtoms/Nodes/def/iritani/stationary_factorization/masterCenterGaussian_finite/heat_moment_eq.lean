module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_match
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

/-- `abstractGaussianMoment` specialized to the master center normal first Chern class and
`lambdaPhase r j.val` agrees with `centerGaussianMoment`. -/
theorem abstractGaussianMoment_eq_centerGaussianMoment
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧ ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (j : Fin (r - 1))
    (hρ_comm : ∀ x : OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ,
      Commute x (algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
        ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))))
    (o n : ℤ)
    (y : ℤ → LaurentPolynomial (OrdinaryCohomologyRing
      (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ)) :
    abstractGaussianMoment
      (algebraicBundleChernClass (masterCenterNormalData X I r hr codimension).1.over r
        (masterCenterNormalData X I r hr codimension).2.2.2.2.2.2.1 ℂ
        ((⟨0, by omega⟩ : Fin r).succ.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)))
      hρ_comm r (lambdaPhase r j.val) o n y =
    centerGaussianMoment X I r hr codimension j o n y := by
  rw [abstractGaussianMoment_def, centerGaussianMoment_def]

end HodgeAtoms

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct

namespace HodgeAtoms

open QRR

/-- The defining equations of a point of the inverse-Euler twisted cone. -/
theorem isInverseEulerTwistedConePoint_iff (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {Γ' J : Type} [AddCommMonoid Γ'] [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ)
    (degx : J → ℤ) (pos : J → ℕ) (emb : effectiveNumericalCurveClasses F.over.hom →+ Γ')
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    (deg : ν → ℕ) (f : ∀ n, EulerLoopStage ω' degx pos (CohomologyRing F) n) :
    IsInverseEulerTwistedConePoint F hW V degΓ' ω' degx pos emb φ deg f ↔
      ∃ τ : ∀ n, EulerLoopStage ω' degx pos (CohomologyRing F) n,
        (∀ n, eulerLoopTransition ω' degx pos (CohomologyRing F) n (τ (n + 1)) = τ n) ∧
        (∀ n, τ n ∈ eulerLoopStagePositive ω' degx pos (CohomologyRing F) n) ∧
        τ 0 = 0 ∧
        (∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω' degx pos (CohomologyRing F) n k (τ n) =
          if 0 ≤ k then eulerLoopCoeff ω' degx pos (CohomologyRing F) n k
            (f n - (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω' degx pos n)) ⊗ₜ[ℂ]
              (1 : CohomologyRing F))
          else 0) ∧
        ∀ n, eulerJStage degΓ' ω' degx pos emb (eulerNormalizationTwistedCorrelator F hW V) φ deg
          (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1) n
          (τ n) = f n :=
  Iff.rfl

end HodgeAtoms

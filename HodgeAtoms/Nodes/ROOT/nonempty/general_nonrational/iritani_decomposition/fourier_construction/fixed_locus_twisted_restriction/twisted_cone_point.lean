module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct

namespace HodgeAtoms

open QRR

/-- A compatible family `f` of loop stages lies on the `(V, e_T⁻¹)`-twisted cone of `F` over the
Novikov monoid `Γ'`, with `Q_F^d ↦ Q^(emb d)`: it is the twisted `J`-function of
`τ = [f - z]_+`, and `τ` vanishes at `Q = x = 0`. -/
@[blueprint "is_inverse_euler_twisted_cone_point"]
def IsInverseEulerTwistedConePoint (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {Γ' J : Type} [AddCommMonoid Γ'] [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ)
    (degx : J → ℤ) (pos : J → ℕ) (emb : effectiveNumericalCurveClasses F.over.hom →+ Γ')
    {ν : Type} [Fintype ν] [DecidableEq ν] (φ : Module.Basis ν ℂ (CohomologyRing F))
    (deg : ν → ℕ) (f : ∀ n, EulerLoopStage ω' degx pos (CohomologyRing F) n) : Prop :=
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
      (τ n) = f n

end HodgeAtoms

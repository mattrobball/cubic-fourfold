module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion_public.novikovDegree
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.term_scaling

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- Clause 1 of Euler normalization: at every stage, the Euler-normalized J-stage with the
`(V, e_T⁻¹)`-twisted correlator and dual class, at trivial Novikov weight, equals the J-stage
with the normalized twisted correlator and dual class at the Euler normalization weight. The
input `t` is the same on both sides; the substitution touches only the explicit Novikov factor
of each correlator. -/
theorem eulerNormalization_clauseOne (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (n : ℕ)
    (t : EulerLoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n) :
    eulerJStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id _) (eulerNormalizationTwistedCorrelator F hW V) φ deg
        (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1) n t =
      eulerJStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (AddMonoidHom.id _)
        (fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k)) φ deg
        (fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
        (fun d => eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) n t := by
  have hfactor : ∀ (α : W) (j k : ℤ),
      equivariantEulerFactor (α : ℤ) (j + k) =
        equivariantEulerFactor (α : ℤ) j * equivariantEulerFactor (α : ℤ) k := by
    intro α j k
    have hα : ((α : ℤ) : ℂ) ≠ 0 := by
      exact_mod_cast (show (α : ℤ) ≠ 0 from fun h => hW (h ▸ α.2))
    simp only [equivariantEulerFactor_def, zpow_add₀ hα, map_mul, LaurentPolynomial.T_add]
    ring
  have hfactor0 : ∀ α : W, equivariantEulerFactor (α : ℤ) 0 = 1 := by
    intro α
    simp [equivariantEulerFactor_def]
  have hcc : (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ))) *
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) = 1 := by
    rw [← Finset.prod_mul_distrib]
    have hterm : (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ)) *
        equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) =
        ∏ _α : W, (1 : LaurentPolynomial ℂ) := by
      refine Finset.prod_congr rfl fun α _ => ?_
      rw [← hfactor α (-(bundleRank F (V α) : ℤ)) ((bundleRank F (V α) : ℤ))]
      have hsum : (-(bundleRank F (V α) : ℤ)) + ((bundleRank F (V α) : ℤ)) = 0 := by ring
      rw [hsum, hfactor0]
    rw [hterm]
    simp
  have hcorr : ∀ (m : ℕ) (d : effectiveNumericalCurveClasses F.over.hom)
      (a : Fin m → CohomologyRing F) (k : Fin m → ℕ),
      eulerNormalizationTwistedCorrelator F hW V m d a k =
        (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ))) *
          eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) *
          polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k) :=
    fun m d a k => eulerNormalizationTwistedCorrelator_scaling F hW V m d a k
  have hsmul : ∀ X : LaurentPolynomial ℂ ⊗[ℂ] CohomologyRing F,
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) • X =
        ((∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) ⊗ₜ[ℂ]
          (1 : CohomologyRing F)) * X := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul x y =>
        simp only [TensorProduct.smul_tmul', smul_eq_mul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    | add X Y hX hY => rw [smul_add, mul_add, hX, hY]
  have hdual : ∀ i : I, equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i) =
      ((∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ))) ⊗ₜ[ℂ]
        (1 : CohomologyRing F)) *
        (invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) := by
    intro i
    rw [equivariantEulerClass_def, hsmul, mul_assoc]
  have hterm : ∀ a : Σ m : ℕ, effectiveNumericalCurveClasses F.over.hom × (Fin m → ℕ) × I × ℕ,
      eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (AddMonoidHom.id _) (eulerNormalizationTwistedCorrelator F hW V) φ deg
          (fun i => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i)) (fun _ => 1) n t a =
        eulerJTerm (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
          (AddMonoidHom.id _)
          (fun m d a k => polyInvLambdaToLaurent (twistedCorrelators F hW V m d a k)) φ deg
          (fun i => invTwistCohomologyClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ i))
          (fun d => eulerNormalizationWeight F hW V (Multiplicative.ofAdd d)) n t a := by
    intro a
    exact eulerJTerm_scaling _ _ _ _ _ φ deg _ _ _ _ _
      (∏ α : W, equivariantEulerFactor (α : ℤ) (-(bundleRank F (V α) : ℤ)))
      (∏ α : W, equivariantEulerFactor (α : ℤ) ((bundleRank F (V α) : ℤ)))
      hcc hcorr hdual n t a
  rw [eulerJStage_def, eulerJStage_def]
  congr 1
  exact finsum_mem_congr rfl fun a _ => hterm a

end HodgeAtoms.QRR

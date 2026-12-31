module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- `jTerm` unfolded as a finite sum over the powers of `λ⁻¹`. -/
theorem jTerm_def_degree {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → CohomologyRing F) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ) (φdual : I → CohomologyRing F)
    (N : ℕ) (c : ℕ → CohomologyRing F) (n : ℕ) (t : LoopStage ω degx pos (CohomologyRing F) n)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) :
    jTerm degΓ ω degx pos corr φ deg φdual N c n t ⟨m, d, k, i, k₀⟩ =
      ∑ j ∈ Finset.range (N + 1),
        (HahnSeries.single (-(k₀ : ℤ) - 1) (stageLambda ω degx pos n j *
          stageTwist degΓ ω degx pos (deg i : ℤ) n
            ((((m.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, k j)) •
              Ideal.Quotient.mk (filtration ω degx pos n) (polyMonomial Γ degx 0 d)) *
              stageCorrelator degΓ ω degx pos corr φ deg n d
                (Fin.snoc (α := fun _ => Stage ω degx pos n ⊗[ℂ] CohomologyRing F)
                  (fun j => loopCoeff ω degx pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] φ i))
                (Fin.snoc (α := fun _ => ℕ) k k₀))) :
            LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (c j * φdual i) := by
  rfl

/-- `jStage` unfolded: the dilaton term, the input, and the sum of the `jTerm`s over `JIndex`. -/
theorem jStage_def_degree {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → CohomologyRing F) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ) (φdual : I → CohomologyRing F)
    (N : ℕ) (c : ℕ → CohomologyRing F) (n : ℕ) (t : LoopStage ω degx pos (CohomologyRing F) n) :
    jStage degΓ ω degx pos corr φ deg φdual N c n t =
      (HahnSeries.single 1 1 : LaurentSeries (Stage ω degx pos n)) ⊗ₜ[ℂ] (1 : CohomologyRing F) +
        t + ∑ᶠ a ∈ JIndex Γ I, jTerm degΓ ω degx pos corr φ deg φdual N c n t a := by
  rfl

/-- `jFamily` unfolded: the stage of the twisted J-function is the stage of `jStage` with the
dual vectors, the inverse Euler class coefficients and its degree as parameters. -/
theorem jFamily_def_degree (𝒜 : InvertibleSheaf F.over.left)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (corr : ∀ m : ℕ, effectiveNumericalCurveClasses F.over.hom → (Fin m → CohomologyRing F) →
      (Fin m → ℕ) → Polynomial ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (t : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n) (n : ℕ) :
    jFamily F 𝒜 pos degx hW V corr φ deg t n =
      jStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos corr φ deg
        (dualVectors F φ) (twistCohomologyClass F hW V (-1)).natDegree
        (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t n) := by
  rfl

end HodgeAtoms.QRR

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify
public import Mathlib.Algebra.Module.LinearMap.Rat

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Local `ℚ`-module structure on complex cohomology used to reindex coefficients. -/
local instance ordinaryCohomologyRingRatModule (F : Type) [TopologicalSpace F] :
    Module ℚ (OrdinaryCohomologyRing F ℂ) :=
  Module.compHom _ (algebraMap ℚ ℂ)

local notation "A" => HomogeneousParameterLocalization ℂ

/-- The map from localized rational Betti coordinates with complex scalars to
the native localized Borel loop of a trivial action. It applies the canonical
rational-to-complex map in every cohomological degree, then the existing
trivial-action comparison. -/
@[blueprint "complexify_fixed_borel_coefficients"]
def complexifyFixedBorelCoefficients (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (fixed : ∀ (t : ℂˣ) (x : F), t • x = x) :
    (A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) →ₗ[A] LocalizedBorelLoopCohomology F ℂ :=
  let H := OrdinaryCohomologyRing F ℂ
  letI : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  letI : IsScalarTower ℚ ℂ H :=
    ⟨fun q c x => by
      rw [Algebra.smul_def q c]
      change ((algebraMap ℚ ℂ q) * c) • x = algebraMap ℚ ℂ q • (c • x)
      rw [mul_smul]⟩
  let changeCoeff := (DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap
  (trivialActionLocalizedHom F fixed).toLinearMap.comp
    ((TensorProduct.mapOfCompatibleSMul ℂ ℚ A A H).comp (changeCoeff.baseChange A))

/-- Unfolding equation for `complexifyFixedBorelCoefficients`. -/
theorem complexifyFixedBorelCoefficients_def (F : Type) [TopologicalSpace F]
    [MulAction ℂˣ F] [ContinuousSMul ℂˣ F] (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    complexifyFixedBorelCoefficients F htriv =
      (trivialActionLocalizedHom F htriv).toLinearMap.comp
        ((TensorProduct.mapOfCompatibleSMul ℂ ℚ A A (OrdinaryCohomologyRing F ℂ)).comp
          (((DirectSum.map (rationalToComplexCohomology (TopCat.of F))).toRatLinearMap).baseChange
            A)) := by
  unfold complexifyFixedBorelCoefficients
  rfl

end HodgeAtoms

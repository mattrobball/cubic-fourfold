module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.complexify_fixed_borel_coefficients
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HodgeAtoms

set_option linter.style.haveILetI false

local notation "A" => HomogeneousParameterLocalization ℂ

/-- On a pure tensor, `complexifyFixedBorelCoefficients` applies the degreewise
rational-to-complex cohomology map to the second factor and balances the scalar. -/
theorem complexifyFixedBorelCoefficients_tmul
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (a : A) (u : OrdinaryCohomologyRing F ℚ) :
    complexifyFixedBorelCoefficients F htriv (a ⊗ₜ[ℚ] u) =
      trivialActionLocalizedHom F htriv
        (a ⊗ₜ[ℂ]
          (DirectSum.map (rationalToComplexCohomology (TopCat.of F)) u)) := by
  rw [complexifyFixedBorelCoefficients_def]
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
    TensorProduct.mapOfCompatibleSMul_tmul, AddMonoidHom.coe_toRatLinearMap,
    AlgHom.toLinearMap_apply]

/-- The coefficient-extension map `complexifyFixedBorelCoefficients` preserves products. -/
theorem complexifyFixedBorelCoefficients_mul
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)
    (x y : A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) :
    complexifyFixedBorelCoefficients F htriv (x * y) =
      complexifyFixedBorelCoefficients F htriv x *
        complexifyFixedBorelCoefficients F htriv y := by
  letI : Distrib (A ⊗[ℚ] OrdinaryCohomologyRing F ℚ) := inferInstance
  induction x using TensorProduct.inductionOn with
  | tmul a u =>
      induction y using TensorProduct.inductionOn with
      | tmul b v =>
          rw [Algebra.TensorProduct.tmul_mul_tmul,
            complexifyFixedBorelCoefficients_tmul F htriv (a * b) (u * v),
            complexifyFixedBorelCoefficients_tmul F htriv a u,
            complexifyFixedBorelCoefficients_tmul F htriv b v,
            rationalToComplexMap_mul F u v,
            ← Algebra.TensorProduct.tmul_mul_tmul]
          exact map_mul (trivialActionLocalizedHom F htriv) _ _
      | add y₁ y₂ hy₁ hy₂ =>
          simp only [mul_add, map_add, hy₁, hy₂]
  | add x₁ x₂ hx₁ hx₂ =>
      simp only [add_mul, map_add, hx₁, hx₂]

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin

public noncomputable section


open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)


/-- Integrating against the unit after a parameter-compatible support map
is additive and carries the Borel parameter to the localized scalar. -/
@[blueprint "HodgeAtoms.masterGeometricIntegral_support_linear"]
theorem masterGeometricIntegral_support_linear
    (D : Type) [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D] :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (push : BorelCohomologyRing D ℂ →ₗ[ℂ] BorelCohomologyRing F[X, I] ℂ),
      (∀ a, push (borelLambda D ℂ * a) = borelLambda F[X, I] ℂ * push a) →
      let f := fun a => algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
        ((geometricBorelFundamentalSolutionRealization W[X, I]
          (masterTarget_action_coordinates g)).2.choose (push a) 1))
      (∀ a b, f (a + b) = f a + f b) ∧
      ∀ a, f (borelLambda D ℂ * a) = algebraMap P A (MvPolynomial.X true) * f a := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let H := BorelCohomologyRing F[X, I] ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda F[X, I] ℂ)).toRingHom
  intro push hp f
  constructor
  · intro a b
    unfold f
    rw [map_add, map_add, LinearMap.add_apply, map_add, map_add]
  · intro a
    have he : borelLambda F[X, I] ℂ * push a = (Polynomial.X : Polynomial ℂ) • push a := by
      change _ = Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ) Polynomial.X * push a
      rw [Polynomial.aeval_X]
    unfold f
    rw [hp, he, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul,
      Polynomial.aeval_X, map_mul]

end HodgeAtoms

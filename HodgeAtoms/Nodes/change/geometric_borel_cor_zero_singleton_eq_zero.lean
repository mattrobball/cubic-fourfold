module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The unstable degree-zero covector with a single insertion vanishes, because the geometric
descendant integral is zero there by the finite-stage convention (numerical degree zero with
fewer than three markings). -/
theorem geometricBorel_cor_zero_singleton_eq_zero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (k : ℕ) (x : H), correlator 0 k [x] = 0 := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs k x
  apply LinearMap.ext
  intro t
  have hval := hinputs.2 0 k [x] t
  obtain ⟨⟨stages, mark, compat, hEq⟩, -⟩ := hval
  have haeval : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (correlator 0 k [x] t) = 0 := by
    rw [hEq, geometricBorelDescendantIntegral_eq, representedBorelDescendantAssembly_eq]
    unfold tequivariantGromovWittenDescendantTheory
    apply Finset.sum_eq_zero
    intro q _
    have hv : ∀ (γ : Fin (([x] ++ [t]).length) → DirectSum ℕ
        (fun j => ↥((borelApproximation (ComplexPoint Y.over) q).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)))
        (ψ : Fin (([x] ++ [t]).length) → ℕ),
        finiteBorelDescendantCoefficient (0 : effectiveNumericalCurveClasses Y.structureMap)
          (representedStableMapNumericalFiber Y 0) Prod.fst
          (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
          (mem_representedStableMapNumericalFiber Y 0) (stages q) γ ψ = 0 :=
      fun γ ψ => finiteBorelDescendantCoefficient_eq_zero_of_unstable _ _ _ _ _ _ _ _
        ⟨rfl, by simp⟩
    simp [hv, map_zero]
    exact map_zero _
  show correlator 0 k [x] t = 0
  by_contra hp
  obtain ⟨r, hr⟩ : ∃ r, (correlator 0 k [x] t).coeff r ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hp (Polynomial.ext fun r => by simp [hcon r])
  have hne := aeval_borelLambda_punit_component_ne_zero (correlator 0 k [x] t) r hr
  rw [haeval] at hne
  exact hne (by simp)

end HodgeAtoms

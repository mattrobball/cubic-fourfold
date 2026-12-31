module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.api
import HodgeAtoms.Nodes.change.represented_borel_descendant_assembly.api
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_singleton_eq_zero
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs.two_point_psi
import HodgeAtoms.Nodes.change.«2fa26c7ccf05cd573ed4aa1b».api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- In numerical class zero, with no insertion beyond the unit and x, the covector
with the unit inserted first and cotangent power k+1 at the last mark vanishes
(a class-zero three-point coefficient with a positive cotangent power is zero);
so is the unstable one-point covector with x alone. Hence the string equation
holds for this configuration: the two sides both vanish. -/
@[blueprint "geometric_borel_cor_string_d_zero_nil"]
theorem geometricBorel_cor_string_d_zero_nil
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (correlator : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y pairing correlator →
      ∀ (k : ℕ) (x : H), correlator 0 (k + 1) (1 :: x :: []) = correlator 0 k (x :: []) := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing correlator hinputs k x
  apply LinearMap.ext
  intro t
  have hL : (correlator 0 (k + 1) (1 :: x :: [])) t = 0 := by
    obtain ⟨⟨stages, mark, compat, hEq⟩, -⟩ := hinputs.2 0 (k + 1) (1 :: x :: []) t
    have haeval : Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
        (correlator 0 (k + 1) (1 :: x :: []) t) = 0 := by
      rw [hEq, geometricBorelDescendantIntegral_eq, representedBorelDescendantAssembly_eq]
      unfold tequivariantGromovWittenDescendantTheory
      apply Finset.sum_eq_zero
      intro q _
      have hv : ∀ (γ : Fin ((1 :: x :: []) ++ [t]).length → DirectSum ℕ
          (fun j => ↥((borelApproximation (ComplexPoint Y.over) q).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j)))
          (ψ : Fin ((1 :: x :: []) ++ [t]).length → ℕ),
          0 < ψ ⟨2, by simp [List.length]⟩ →
          finiteBorelDescendantCoefficient (0 : effectiveNumericalCurveClasses Y.structureMap)
            (representedStableMapNumericalFiber Y 0) Prod.fst
            (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
            (mem_representedStableMapNumericalFiber Y 0) (stages q) γ ψ = 0 := by
        intro γ ψ hψ
        exact finiteBorelDescendantCoefficient_class_zero_eq_zero Y q (stages q) (mark q)
          γ ψ ⟨2, by simp⟩ hψ
      dsimp only
      rw [hv _ _ (show 0 < (fun i : Fin ((1 :: x :: []) ++ [t]).length =>
          if i.val = (1 :: x :: []).length then k + 1 else 0)
            ⟨2, by simp⟩ from by simp)]
      simp
      exact map_zero _
    show correlator 0 (k + 1) (1 :: x :: []) t = 0
    by_contra hp
    obtain ⟨r, hr⟩ : ∃ r, (correlator 0 (k + 1) (1 :: x :: []) t).coeff r ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hp (Polynomial.ext fun r => by simp [hcon r])
    have hne := aeval_borelLambda_punit_component_ne_zero
      (correlator 0 (k + 1) (1 :: x :: []) t) r hr
    rw [haeval] at hne
    exact hne (by simp)
  rw [hL]
  have hS2 := geometricBorel_cor_zero_singleton_eq_zero Y pairing correlator hinputs k x
  rw [hS2]
  rfl

end HodgeAtoms

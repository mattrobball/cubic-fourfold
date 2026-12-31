module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.complex_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.derivative_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.orthogonal_to_derivatives

public section

open MvPolynomial TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

namespace SmoothCubicEquation

/-- **Negativity on the parameters killed by the derivatives.** On the Fermat cubic fourfold, a closed
real four-form with nonzero class which is orthogonal to the square of the Kähler form and to the real
and imaginary parts of the derivative forms in all directions has a square with negative integral. -/
@[blueprint "nl_derivative_negative"]
theorem pairing_self_neg_of_derivatives {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ)
    (hspan : ∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
      ∃ D : J → ℂ, ∑ j, D j • P j = G)
    (F₀ : SmoothCubicEquation) (hF : F₀.form = ∑ i, X i ^ 3)
    (R : (J → ℂ) → SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F₀.Points ℂ 4)
    (hR : ∀ D, mextDeriv (R D).val = 0)
    (hRv : ∀ D, HasConeValue (R D) (periodDerivativeLift (∑ i, X i ^ 3) (∑ j, D j • P j)))
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F₀.Points 4)
    (hb : ∀ D, integralTopForm F₀.orientation (SmoothForm.wedge
              (SmoothForm.mapCoeff Complex.reCLM (R D)) b.1).val = 0 ∧
            integralTopForm F₀.orientation (SmoothForm.wedge
              (SmoothForm.mapCoeff Complex.imCLM (R D)) b.1).val = 0)
    (h0 : F₀.pairing b F₀.kahlerSquare = 0) (hne : F₀.realClass 4 b ≠ 0) : F₀.pairing b b < 0 := by
  obtain ⟨S, hS, hSb⟩ := F₀.exists_derivative_family P hspan R hR hRv
  refine F₀.pairing_self_neg b (complexClass_mem_of_orthogonal hF S hS b h0 fun s _ => ?_) hne
  exact ⟨(F₀.pairing_comm _ _).trans (hSb b hb _).1, (F₀.pairing_comm _ _).trans (hSb b hb _).2⟩

end SmoothCubicEquation

end HodgeAtoms

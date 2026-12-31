module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.value
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat

public section

open MvPolynomial Matrix Filter
open scoped Topology

namespace HodgeAtoms

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The Fermat cubic in six variables. -/
local notation "F₀" => (∑ i, X i ^ 3 : MvPolynomial (Fin 6) ℂ)

/-- **The lift of the derivative form of the Fermat cubic on the plane.** -/
theorem periodDerivativeLift_fermatCubic {G : MvPolynomial (Fin 6) ℂ} (hG : G.IsHomogeneous (2 + 1))
    {y : Fin 3 → ℂ} (hy : y ≠ 0) (e f : Fin 3 → ℂ) :
    periodDerivativeLift (n := 4) F₀ G emb(y)
        ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))] =
      -(32 / 27) * (eval emb(y) G * star (y 0 * y 1 * y 2)) *
        ((‖complexDetForm 3 ![y, e, f]‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3 : ℝ) : ℂ) := by
  have hx := exists_pderiv_fermatCubic_ne (planeVector_ne_zero hy)
  have h1 : deriv (fun t : ℝ => periodLift (n := 4) (F₀ + (t : ℂ) • G) emb(y)
      ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))]) 0 = 0 := by
    refine (EventuallyEq.deriv_eq (f := fun _ : ℝ => (0 : ℂ))
      ((eventually_exists_pderiv_add_smul_ne G hx).mono fun t ht => ?_)).trans (deriv_const _ _)
    have hh : (F₀ + (t : ℂ) • G).IsHomogeneous (2 + 1) := by
      refine fermatCubic_isHomogeneous.add ?_
      rw [smul_eq_C_mul]
      simpa using (isHomogeneous_C (Fin 6) (t : ℂ)).mul hG
    have h2 := periodLift_plane_eq_zero hh y ht ![e, Complex.I • e, f, Complex.I • f]
    refine (congrArg _ (funext fun j => ?_)).trans h2
    fin_cases j <;> rfl
  rw [periodDerivativeLift_def, h1, zero_add, neg_smul]
  exact extDeriv_periodLift_fermatCubic hy _ e f

/-- **The complex linear part of the lift for the product of three coordinates.** On the plane, half
of the lift for the direction `X₀ X₂ X₄` minus `i` times the lift for `i X₀ X₂ X₄` is a nonpositive
real number. -/
@[blueprint "nl_period_derivative_lift_plane"]
theorem periodDerivativeLift_fermatCubic_linearPart {y : Fin 3 → ℂ} (hy : y ≠ 0) (e f : Fin 3 → ℂ) :
    (1 / 2 : ℂ) * (periodDerivativeLift (n := 4) F₀ (X 0 * X 2 * X 4) emb(y)
        ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))] -
      Complex.I * periodDerivativeLift (n := 4) F₀ (Complex.I • (X 0 * X 2 * X 4)) emb(y)
        ![emb(e), emb((Complex.I • e)), emb(f), emb((Complex.I • f))]) =
      ((-(32 / 27 * ‖y 0 * y 1 * y 2‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3) *
        ‖complexDetForm 3 ![y, e, f]‖ ^ 2 : ℝ) : ℂ) := by
  have h3 : (X 0 * X 2 * X 4 : MvPolynomial (Fin 6) ℂ).IsHomogeneous (2 + 1) :=
    ((isHomogeneous_X ℂ (0 : Fin 6)).mul (isHomogeneous_X ℂ (2 : Fin 6))).mul
      (isHomogeneous_X ℂ (4 : Fin 6))
  have h4 : (Complex.I • (X 0 * X 2 * X 4) : MvPolynomial (Fin 6) ℂ).IsHomogeneous (2 + 1) := by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin 6) Complex.I).mul h3
  have h5 : eval emb(y) (X 0 * X 2 * X 4 : MvPolynomial (Fin 6) ℂ) = y 0 * y 1 * y 2 := by
    simp
  have h6 : (y 0 * y 1 * y 2) * star (y 0 * y 1 * y 2) = ((‖y 0 * y 1 * y 2‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [periodDerivativeLift_fermatCubic h3 hy, periodDerivativeLift_fermatCubic h4 hy, smul_eval, h5]
  have h7 : Complex.I * (y 0 * y 1 * y 2) * star (y 0 * y 1 * y 2) =
      Complex.I * ((‖y 0 * y 1 * y 2‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, h6]
  rw [h6, h7]
  push_cast
  linear_combination (-(16 / 27 : ℂ) * ((‖y 0 * y 1 * y 2‖ : ℂ) ^ 2) *
    ((‖complexDetForm 3 ![y, e, f]‖ : ℂ) ^ 2 / (∑ i, (‖y i‖ : ℂ) ^ 4) ^ 3)) * (-Complex.I_sq)

end HodgeAtoms

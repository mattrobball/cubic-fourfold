module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.UnitaryGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.plane
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The Fermat cubic in six variables. -/
local notation "F₀" => (∑ i, X i ^ 3 : MvPolynomial (Fin (3 + 1 + 2)) ℂ)

/-- The complex linear part, in the direction `G`, of the lift of the derivative form of the Fermat
cubic: half of the lift for `G` minus `i` times the lift for `i G`. -/
@[blueprint "nl_fermat_derivative_value"]
noncomputable def fermatDerivativeValue (G : MvPolynomial (Fin (3 + 1 + 2)) ℂ)
    (x : Fin (3 + 1 + 2) → ℂ) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ) : ℂ :=
  1 / 2 * periodDerivativeLift F₀ G x v +
    -(Complex.I / 2) * periodDerivativeLift F₀ (Complex.I • G) x v

/-- The formula that defines the complex linear part. -/
theorem fermatDerivativeValue_def (G : MvPolynomial (Fin (3 + 1 + 2)) ℂ)
    (x : Fin (3 + 1 + 2) → ℂ) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ) :
    fermatDerivativeValue G x v = 1 / 2 * periodDerivativeLift F₀ G x v +
      -(Complex.I / 2) * periodDerivativeLift F₀ (Complex.I • G) x v := by
  rw [fermatDerivativeValue]

/-- The complex linear part is complex linear in the direction. -/
theorem fermatDerivativeValue_smul (c : ℂ) (G : MvPolynomial (Fin (3 + 1 + 2)) ℂ)
    {x : Fin (3 + 1 + 2) → ℂ} (hx : x ≠ 0) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ) :
    fermatDerivativeValue (c • G) x v = c * fermatDerivativeValue G x v := by
  have hg := exists_pderiv_fermatCubic_ne hx
  have h1 : c • G = (c.re : ℂ) • G + (c.im : ℂ) • Complex.I • G := by
    rw [smul_smul, ← add_smul, Complex.re_add_im]
  have h2 : Complex.I • c • G = ((-c.im : ℝ) : ℂ) • G + (c.re : ℂ) • Complex.I • G := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    conv_lhs => rw [← Complex.re_add_im c]
    push_cast
    linear_combination (c.im : ℂ) * Complex.I_sq
  rw [fermatDerivativeValue_def, fermatDerivativeValue_def, h2, h1,
    periodDerivativeLift_add_smul F₀ G (Complex.I • G) hg,
    periodDerivativeLift_add_smul F₀ G (Complex.I • G) hg]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination ((c.im : ℂ) / 2 * periodDerivativeLift F₀ (Complex.I • G) x v) *
    Complex.I_sq

/-- **Symmetry of the complex linear part.** For a unitary matrix `A` that keeps the Fermat cubic,
the value in the direction `G` at `A x` on the vectors `A v j` is `det A` times the value in the
direction `G ∘ A` at `x` on the vectors `v j`. -/
theorem fermatDerivativeValue_unitary {A : Matrix (Fin (3 + 1 + 2)) (Fin (3 + 1 + 2)) ℂ}
    (hA : A ∈ unitaryGroup (Fin (3 + 1 + 2)) ℂ) {G : MvPolynomial (Fin (3 + 1 + 2)) ℂ}
    (hG : G.IsHomogeneous (2 + 1)) (hFA : aeval (fun i => ∑ j, C (A i j) * X j) F₀ = F₀)
    {x : Fin (3 + 1 + 2) → ℂ} (hx : A *ᵥ x ≠ 0) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ) :
    fermatDerivativeValue G (A *ᵥ x) (fun j => A *ᵥ v j) =
      A.det * fermatDerivativeValue (aeval (fun i => ∑ j, C (A i j) * X j) G) x v := by
  have hg := exists_pderiv_fermatCubic_ne hx
  have hIG : (Complex.I • G).IsHomogeneous (2 + 1) := by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (Fin (3 + 1 + 2)) Complex.I).mul hG
  rw [fermatDerivativeValue_def, fermatDerivativeValue_def,
    periodDerivativeLift_unitary hA fermatCubic_isHomogeneous hG hFA x hg v,
    periodDerivativeLift_unitary hA fermatCubic_isHomogeneous hIG hFA x hg v, map_smul]
  ring

/-- The value in the direction `X₀ X₂ X₄` on the plane of the vectors `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`
is a nonpositive real number. -/
theorem fermatDerivativeValue_plane {y : Fin 3 → ℂ} (hy : y ≠ 0) (e f : Fin 3 → ℂ) :
    fermatDerivativeValue (X 0 * X 2 * X 4) ![y 0, -y 0, y 1, -y 1, y 2, -y 2]
        ![![e 0, -e 0, e 1, -e 1, e 2, -e 2],
          ![(Complex.I • e) 0, -(Complex.I • e) 0, (Complex.I • e) 1, -(Complex.I • e) 1,
            (Complex.I • e) 2, -(Complex.I • e) 2],
          ![f 0, -f 0, f 1, -f 1, f 2, -f 2],
          ![(Complex.I • f) 0, -(Complex.I • f) 0, (Complex.I • f) 1, -(Complex.I • f) 1,
            (Complex.I • f) 2, -(Complex.I • f) 2]] =
      ((-(32 / 27 * ‖y 0 * y 1 * y 2‖ ^ 2 / (∑ i, ‖y i‖ ^ 4) ^ 3) *
        ‖complexDetForm 3 ![y, e, f]‖ ^ 2 : ℝ) : ℂ) := by
  rw [fermatDerivativeValue_def]
  refine Eq.trans ?_ (periodDerivativeLift_fermatCubic_linearPart hy e f)
  ring

end HodgeAtoms

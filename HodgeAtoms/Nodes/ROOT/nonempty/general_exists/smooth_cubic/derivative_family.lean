module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift.fermat
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

public section

open MvPolynomial TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- If the integrals of the wedge products of the real part and of the imaginary part of a complex
four-form `R` with a closed real four-form `b` are zero, then so is the integral of `L ∘ (c • R)`
with `b`, for a complex number `c` and a real linear function `L` on `ℂ`. -/
theorem integral_wedge_mapCoeff_smul_eq_zero (R : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (b : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℝ 4)
    (hre : integralTopForm F.orientation
      (SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM R) b).val = 0)
    (him : integralTopForm F.orientation
      (SmoothForm.wedge (SmoothForm.mapCoeff Complex.imCLM R) b).val = 0)
    (c : ℂ) (L : ℂ →L[ℝ] ℝ) :
    integralTopForm F.orientation (SmoothForm.wedge (SmoothForm.mapCoeff L (c • R)) b).val = 0 := by
  have h : SmoothForm.mapCoeff L (c • R) = L c • SmoothForm.mapCoeff Complex.reCLM R +
      L (c * Complex.I) • SmoothForm.mapCoeff Complex.imCLM R := by
    refine Subtype.ext (funext fun p => ?_)
    ext v
    have hz (z : ℂ) : L (c * z) = L c * z.re + L (c * Complex.I) * z.im := by
      have hz' : c * z = z.re • c + z.im • (c * Complex.I) := by
        rw [Complex.real_smul, Complex.real_smul]
        conv_lhs => rw [← Complex.re_add_im z]
        ring
      rw [hz', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    have h' := hz (R.val p v)
    simpa [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply] using h'
  rw [← SmoothForm.integralTopFormₗ_apply] at hre him ⊢
  rw [SmoothForm.wedge_def] at hre him ⊢
  rw [h, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, map_add, map_smul, map_smul, hre, him, smul_zero, smul_zero, add_zero]

/-- **The complex linear family of derivative classes.** Let `R D` be closed complex four-forms on a
smooth cubic fourfold whose values on the cone are the lifts of the derivative form of the Fermat
cubic in the directions `∑ D j • P j`, where the `P j` span the cubic forms. Then there are closed
complex four-forms `S G`, for each polynomial `G`, whose values on the cone are the complex linear part
of the lift if `G` is a cubic form, and such that a closed real four-form orthogonal to the real and
imaginary parts of all `R D` is orthogonal to the real and imaginary parts of all `S G`. -/
@[blueprint "nl_derivative_family"]
theorem exists_derivative_family {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ)
    (hspan : ∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
      ∃ D : J → ℂ, ∑ j, D j • P j = G)
    (R : (J → ℂ) → SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4)
    (hR : ∀ D, mextDeriv (R D).val = 0)
    (hRv : ∀ D, HasConeValue (R D) (periodDerivativeLift (∑ i, X i ^ 3) (∑ j, D j • P j))) :
    ∃ S : MvPolynomial (Fin (3 + 1 + 2)) ℂ → (HodgeAtoms.closedForms (Fin 4 → ℂ) F.Points).1 4,
      (∀ G : MvPolynomial (Fin (3 + 1 + 2)) ℂ, G.IsHomogeneous (2 + 1) →
        HasConeValue (S G).1 (fermatDerivativeValue G)) ∧
      ∀ b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
        (∀ D, integralTopForm F.orientation
              (SmoothForm.wedge (SmoothForm.mapCoeff Complex.reCLM (R D)) b.1).val = 0 ∧
            integralTopForm F.orientation
              (SmoothForm.wedge (SmoothForm.mapCoeff Complex.imCLM (R D)) b.1).val = 0) →
        ∀ G, F.pairing (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) (S G)) b = 0 ∧
          F.pairing (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) (S G)) b = 0 := by
  classical
  have hcl (D) : R D ∈ complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 := by
    rw [mem_complexClosedForms]
    exact Subtype.ext (by simpa using hR D)
  let D : MvPolynomial (Fin (3 + 1 + 2)) ℂ → J → ℂ := fun G =>
    if h : G.IsHomogeneous (2 + 1) then Classical.choose (hspan G h) else 0
  have hD (G : MvPolynomial (Fin (3 + 1 + 2)) ℂ) (h : G.IsHomogeneous (2 + 1)) :
      ∑ j, D G j • P j = G := by
    have h' := Classical.choose_spec (hspan G h)
    simpa only [D, dite_eq_left h] using h'
  let S (G : MvPolynomial (Fin (3 + 1 + 2)) ℂ) : complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 :=
    (1 / 2 : ℂ) • ⟨R (D G), hcl _⟩ + (-(Complex.I / 2)) • ⟨R (D (Complex.I • G)), hcl _⟩
  refine ⟨S, fun G hG => ?_, fun b hb G => ?_⟩
  · have h1 := hRv (D G)
    have h2 := hRv (D (Complex.I • G))
    rw [hD G hG] at h1
    rw [hD (Complex.I • G) ((homogeneousSubmodule _ ℂ (2 + 1)).smul_mem Complex.I hG)] at h2
    have h3 := h1.add_smul h2 (1 / 2) (-(Complex.I / 2))
    refine (congrArg (HasConeValue ((1 / 2 : ℂ) • R (D G) +
      (-(Complex.I / 2)) • R (D (Complex.I • G)))) (funext fun x => funext fun v => ?_)).mp h3
    exact (fermatDerivativeValue_def G x v).symm
  · have key (L : ℂ →L[ℝ] ℝ) : integralTopForm F.orientation (SmoothForm.wedge
        (SmoothForm.mapCoeff L ((1 / 2 : ℂ) • R (D G) +
          (-(Complex.I / 2)) • R (D (Complex.I • G)))) b.1).val = 0 := by
      have h1 := F.integral_wedge_mapCoeff_smul_eq_zero _ b.1 (hb (D G)).1 (hb (D G)).2 (1 / 2) L
      have h2 := F.integral_wedge_mapCoeff_smul_eq_zero _ b.1 (hb (D (Complex.I • G))).1
        (hb (D (Complex.I • G))).2 (-(Complex.I / 2)) L
      rw [← SmoothForm.integralTopFormₗ_apply, SmoothForm.wedge_def] at h1 h2 ⊢
      rw [map_add, map_add, LinearMap.add_apply, map_add, h1, h2, add_zero]
    exact ⟨(F.pairing_def _ _).trans ((congrArg (fun T => integralTopForm F.orientation
        (SmoothForm.wedge T b.1).val) (complexClosedForms.coe_re _ (S G))).trans (key Complex.reCLM)),
      (F.pairing_def _ _).trans ((congrArg (fun T => integralTopForm F.orientation
        (SmoothForm.wedge T b.1).val) (complexClosedForms.coe_im _ (S G))).trans (key Complex.imCLM))⟩

end HodgeAtoms.SmoothCubicEquation

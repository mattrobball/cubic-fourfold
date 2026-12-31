module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.family_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.derivative_lift

import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.restricted_form
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod

public section

open MvPolynomial TauCeti Projectivization Filter Topology
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

namespace SmoothCubicEquation

/-- **The derivative form of a family of cubics, on the cone.** For the family `F a = ∑ a j • P j`
and the inclusion of a smooth cubic fourfold in projective space, the contraction of `dW` with the velocity of the
transport in the direction `D` has on the cone the values of the lift of the derivative form of `F a₀`
in the direction `∑ D j • P j`. -/
@[blueprint "nl_velocity_form_cone_value"]
theorem hasConeValue_velocityForm (F : SmoothCubicEquation) {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ) (a₀ : J → ℂ)
    (hgrad : ∀ x : Fin (3 + 1 + 2) → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i (∑ j, a₀ j • P j)) ≠ 0)
    (W : SmoothForm (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ))
      ((J → ℂ) × ℙ ℂ (Fin (3 + 1 + 2) → ℂ)) ℂ (3 + 1))
    (hW : ∀ᶠ a in 𝓝 a₀, ∀ (x : puncturedSpace (Fin (3 + 1 + 2) → ℂ))
        (e : Fin (3 + 1) → J → ℂ) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ),
        W.val (a, mkNonzero ℂ (3 + 1 + 1) x)
            (fun j => (e j, mfderiv 𝓘(ℝ, Fin (3 + 1 + 2) → ℂ) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)
              (mkNonzero ℂ (3 + 1 + 1)) x (v j))) =
          periodLift (∑ j, a j • P j) (x : Fin (3 + 1 + 2) → ℂ) v)
    (Φ : (J → ℂ) × ℙ ℂ (Fin (3 + 1 + 2) → ℂ) → ℙ ℂ (Fin (3 + 1 + 2) → ℂ))
    (hΦ : ContMDiff (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ) ∞ Φ)
    (hΦ0 : ∀ p, Φ (a₀, p) = p)
    (hΦd : ∀ (v : J → ℂ) (x : puncturedSpace (Fin (3 + 1 + 2) → ℂ)),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)
            (fun t : ℝ => Φ (a₀ + t • v, mkNonzero ℂ (3 + 1 + 1) x)) 0 (1 : ℝ) =
          mfderiv 𝓘(ℝ, Fin (3 + 1 + 2) → ℂ) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ) (mkNonzero ℂ (3 + 1 + 1)) x
            (-(eval (x : Fin (3 + 1 + 2) → ℂ) (∑ j, v j • P j)) •
              dualVector (∑ j, a₀ j • P j) (x : Fin (3 + 1 + 2) → ℂ)))
    (D : J → ℂ) :
    HasConeValue (F := F) (velocityForm (lineFamily Φ F.toProjective a₀ D)
        (contMDiff_lineFamily hΦ F.contMDiff_toProjective a₀ D) W 0)
      (periodDerivativeLift (∑ j, a₀ j • P j) (∑ j, D j • P j)) := by
  rw [hasConeValue_iff]
  intro x p v u hx hv
  obtain ⟨d, hd, h⟩ := velocityForm_lineFamily_apply P W a₀ hW Φ hΦ hΦ0 hΦd F.toProjective
    F.contMDiff_toProjective D p x hx (hgrad x (mem_puncturedSpace.1 x.2)) u v hv
  refine h.trans ?_
  rw [periodDerivativeLift_def]
  refine congrArg (· + _) ?_
  rw [← hd.deriv]
  refine congrArg (fun f : ℝ → ℂ => deriv f 0) (funext fun t => ?_)
  refine congrArg (fun G => periodLift G (x : Fin (3 + 1 + 2) → ℂ) v) ?_
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul]
  rfl

/-- The pullback of the family of period forms along the transport to a nearby smooth cubic fourfold
is closed. -/
theorem mextDeriv_transport_eq_zero (F₀ E : SmoothCubicEquation) {J : Type*} [Fintype J]
    (P : J → MvPolynomial (Fin (3 + 1 + 2)) ℂ) (a : J → ℂ) (hE : E.form = ∑ j, a j • P j)
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i E.form) ≠ 0)
    (W : SmoothForm (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ))
      ((J → ℂ) × ℙ ℂ (Fin (3 + 1 + 2) → ℂ)) ℂ (3 + 1))
    (hW : ∀ (x : puncturedSpace (Fin (3 + 1 + 2) → ℂ))
        (e : Fin (3 + 1) → J → ℂ) (v : Fin (3 + 1) → Fin (3 + 1 + 2) → ℂ),
        W.val (a, mkNonzero ℂ (3 + 1 + 1) x)
            (fun j => (e j, mfderiv 𝓘(ℝ, Fin (3 + 1 + 2) → ℂ) 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)
              (mkNonzero ℂ (3 + 1 + 1)) x (v j))) =
          periodLift (∑ j, a j • P j) (x : Fin (3 + 1 + 2) → ℂ) v)
    (ψ : F₀.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ E.Points)
    (f : F₀.Points → (J → ℂ) × ℙ ℂ (Fin (3 + 1 + 2) → ℂ))
    (hf : ContMDiff 𝓘(ℝ, Fin 4 → ℂ) (𝓘(ℝ, J → ℂ).prod 𝓘(ℝ, Fin (3 + 1 + 1) → ℂ)) ∞ f)
    (h : ∀ x, f x = (a, E.toProjective (ψ x))) :
    ∃ Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4,
      (∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ),
        Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
          (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) E.form x v) ∧
      SmoothForm.mpullback f hf W = SmoothForm.mpullback ψ ψ.contMDiff
        (SmoothForm.mpullback E.toProjective E.contMDiff_toProjective Ω) ∧
      mextDeriv (SmoothForm.mpullback f hf W).val = 0 := by
  let Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4 :=
    SmoothForm.mpullback (Prod.mk a) (contMDiff_const.prodMk contMDiff_id) W
  have hΩ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ) :
      Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
        (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) E.form x v := by
    refine (SmoothForm.mpullback_apply _ _ W _ _).trans ?_
    refine Eq.trans ?_ ((hW x (fun _ => 0) v).trans
      (congrArg (fun G => periodLift (n := 4) G (x : Fin (5 + 1) → ℂ) v) hE.symm))
    exact congrArg (W.val (a, mkNonzero ℂ 5 x)) (funext fun j => mfderiv_prodMk_right_apply _)
  have hcl := E.mextDeriv_restrict_eq_zero hgrad Ω hΩ
  have hpb : SmoothForm.mpullback f hf W = SmoothForm.mpullback ψ ψ.contMDiff
      (SmoothForm.mpullback E.toProjective E.contMDiff_toProjective Ω) := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
    exact SmoothForm.mpullback_congr _ _ (funext h) W
  refine ⟨Ω, hΩ, hpb, ?_⟩
  rw [hpb, SmoothForm.coe_mpullback,
    ← mpullback_mextDeriv (ψ.contMDiff.of_le (by simp)) ((isSmoothBundleForm_def 1 _).mpr
      ((SmoothForm.mpullback E.toProjective E.contMDiff_toProjective Ω).contMDiff.of_le (by simp))),
    hcl]
  exact funext fun x => TauCeti.mpullback_apply_eq_zero rfl

end SmoothCubicEquation

end HodgeAtoms

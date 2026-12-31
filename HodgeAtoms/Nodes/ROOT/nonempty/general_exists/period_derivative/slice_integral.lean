module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Product.Coefficient
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens

public section

open TauCeti Bundle SymplecticGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X] [CompactSpace X]

/-- **Derivative of the integrals of the slices.** For a smooth real top-degree form `Ω` on
`ℝ × X`, with `X` compact and oriented, the integral over `X` of the slice of `Ω` at time `t` has
derivative at `t` the integral of the slice of the time derivative of `Ω`. -/
@[blueprint "nl_hasDerivAt_integral_slice"]
theorem hasDerivAt_integralTopForm_slice [IsManifold I 2 X] {m : ℕ}
    (o : Manifold.Orientation I X (Fin m))
    (Ω : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × X) ℝ m) (t : ℝ) :
    HasDerivAt (fun u : ℝ => integralTopForm o
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω).val)
      (integralTopForm o
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          Ω.timeDeriv).val) t := by
  have : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  let β : ℝ → RoughForm I X ℝ m := fun u =>
    (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) Ω).val
  let g : ℝ → ℝ := fun u => integralTopForm o (β u)
  have hβ : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞ (sliceSection β) := by
    simpa only [sliceSection_def] using Ω.contMDiff_mpullback_prodMk
  have hg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) ∞ g := contMDiff_integralTopForm (n := ⊤) o hβ
  have hgd : DifferentiableAt ℝ g t :=
    (contMDiff_iff_contDiff.mp hg).differentiable (by simp) t
  let U : TopologicalSpace.Opens ℝ := ⊤
  let b : U := ⟨t, trivial⟩
  have hβU : ContMDiff (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)) ∞
      (sliceSection fun u : U => β u) := by
    have h := hβ.comp (contMDiff_subtypeVal (U := U) |>.prodMap (contMDiff_id (M := X) (I := I)))
    simp only [sliceSection_def] at h ⊢
    exact h
  have key := mfderiv_integralTopForm_apply (n := ∞) (by simp) o hβU b (1 : ℝ)
  have hleft : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) (fun b' : U => integralTopForm o (β b')) b (1 : ℝ) =
      deriv g t :=
    (mfderiv_modelSpace_comp_subtypeVal_apply (U := U) (f := g) (x := b) (1 : ℝ)).trans
      fderiv_apply_one_eq_deriv
  have hright : (fun y ↦ show E [⋀^Fin m]→L[ℝ] ℝ from
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E [⋀^Fin m]→L[ℝ] ℝ)
          (fun b' : U ↦ show E [⋀^Fin m]→L[ℝ] ℝ from β b' y) b (1 : ℝ)) =
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          Ω.timeDeriv).val := by
    funext y
    let f : ℝ → E [⋀^Fin m]→L[ℝ] ℝ := fun u => β u y
    let f' : E [⋀^Fin m]→L[ℝ] ℝ :=
      (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Ω.timeDeriv).val y
    have hy : HasDerivAt f f' t := Ω.hasDerivAt_mpullback_prodMk_timeDeriv t y
    have h2 : fderiv ℝ f t 1 = f' := fderiv_apply_one_eq_deriv.trans hy.deriv
    exact (mfderiv_modelSpace_comp_subtypeVal_apply (U := U) (f := f) (x := b) (1 : ℝ)).trans h2
  rw [hleft, hright] at key
  rw [← key]
  exact hgd.hasDerivAt

end HodgeAtoms

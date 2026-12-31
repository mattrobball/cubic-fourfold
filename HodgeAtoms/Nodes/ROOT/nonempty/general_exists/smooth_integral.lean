module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.FiberIntegral.Product.Coefficient
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Family

public section

open TauCeti Manifold
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {A E H X F₁ F₂ : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [IsManifold I 1 X]
  [T2Space X] [CompactSpace X]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {k l : ℕ}

/-- Let `T` be a smooth form on `A × X`, for a finite-dimensional real vector space `A` and a compact
oriented manifold `X`, and `β` a smooth form on `X`. The integral over `X` of the restriction of `T` to
`{a} × X`, wedged with `β`, is a smooth function of `a`. -/
@[blueprint "nl_contDiff_integral_slice"]
theorem contDiff_integral_slice_wedgeWith (o : Manifold.Orientation I X (Fin (k + l)))
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ) (T : SmoothForm (𝓘(ℝ, A).prod I) (A × X) F₁ k)
    (β : SmoothForm I X F₂ l) :
    ContDiff ℝ ∞ (fun a : A => integralTopForm o (SmoothForm.wedgeWith μ
      (SmoothForm.mpullback (Prod.mk a) (contMDiff_const.prodMk contMDiff_id) T) β).val) := by
  let S := SmoothForm.wedgeWith μ T
    (SmoothForm.mpullback (Prod.snd : A × X → X) contMDiff_snd β)
  have hS := contMDiff_integralTopForm (K := 𝓘(ℝ, A)) (n := ⊤) o
    (β := fun a => mpullback I (𝓘(ℝ, A).prod I) (Prod.mk a) S.val)
    (by
      rw [SymplecticGeometry.sliceSection_def]
      exact contMDiff_mpullback_prodMk_form S.contMDiff)
  refine (congrArg (ContDiff ℝ ∞) (funext fun a => congrArg (integralTopForm o) ?_)).mp
    (contMDiff_iff_contDiff.mp hS)
  have hslice : SmoothForm.mpullback (Prod.mk a) (contMDiff_const.prodMk contMDiff_id) S =
      SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (Prod.mk a) (contMDiff_const.prodMk contMDiff_id) T) β := by
    have hβ : SmoothForm.mpullback (I' := 𝓘(ℝ, A).prod I) (Prod.mk a)
        (contMDiff_const.prodMk contMDiff_id)
        (SmoothForm.mpullback (Prod.snd : A × X → X) contMDiff_snd β) = β := by
      apply Subtype.ext
      rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
      have hs : MDifferentiable (𝓘(ℝ, A).prod I) I (Prod.snd : A × X → X) :=
        (contMDiff_snd (n := 1)).mdifferentiable (by simp)
      have hm : MDifferentiable I (𝓘(ℝ, A).prod I) (Prod.mk a : X → A × X) :=
        ((contMDiff_const (n := 1)).prodMk contMDiff_id).mdifferentiable (by simp)
      have hid : (Prod.snd : A × X → X) ∘ Prod.mk a = id := rfl
      rw [← mpullback_comp hm hs, hid, mpullback_id]
    rw [SmoothForm.mpullback_wedgeWith, hβ]
  rw [← hslice, SmoothForm.coe_mpullback]

end HodgeAtoms

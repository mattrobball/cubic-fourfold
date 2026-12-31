module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.slice_wedge

public section

open TauCeti Bundle Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [IsManifold I 2 X] [IsManifold I 1 X]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [IsManifold J 2 N] [IsManifold J 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The contraction of the exterior derivative of `W` with the velocity in the time direction of a
smooth family of maps `x ↦ G (t, x)`, as a smooth form on the source. -/
@[blueprint "nl_velocity_form"]
noncomputable def velocityForm (G : ℝ × X → N) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ G)
    (W : SmoothForm J N F (k + 1)) (t : ℝ) : SmoothForm I X F (k + 1) :=
  SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
    (mextDerivₗ (𝓘(ℝ, ℝ).prod I) (k + 1) (SmoothForm.mpullback G hG W)).timeInterior

omit [IsManifold I ∞ X] [IsManifold J ∞ N] in
/-- The value of the contraction with the velocity. -/
theorem velocityForm_apply (G : ℝ × X → N) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ G)
    (W : SmoothForm J N F (k + 1)) (t : ℝ) (x : X) (u : Fin (k + 1) → TangentSpace I x) :
    (velocityForm G hG W t).val x u =
      mextDeriv W.val (G (t, x)) (Matrix.vecCons
        (mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => G (s, x)) t (1 : ℝ))
        (fun j => mfderiv I J (fun y : X => G (t, y)) x (u j))) := by
  have hGd : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) J G (t, x) := hG.mdifferentiable (by simp) _
  have hm : MDifferentiableAt I (𝓘(ℝ, ℝ).prod I) (Prod.mk t : X → ℝ × X) x :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_id
  have hl : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u : ℝ => (u, x)) t :=
    mdifferentiableAt_id.prodMk mdifferentiableAt_const
  have h1 : mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => G (s, x)) t (1 : ℝ) =
      mfderiv (𝓘(ℝ, ℝ).prod I) J G (t, x) ((1 : ℝ), (0 : E)) := by
    have h2 : mfderiv 𝓘(ℝ, ℝ) J (fun u : ℝ => G (u, x)) t =
        (mfderiv (𝓘(ℝ, ℝ).prod I) J G (t, x)).comp
          (mfderiv 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u : ℝ => (u, x)) t) := mfderiv_comp t hGd hl
    rw [h2, mfderiv_prod_left]
    rfl
  have h3 (w : TangentSpace I x) : mfderiv I J (fun y : X => G (t, y)) x w =
      mfderiv (𝓘(ℝ, ℝ).prod I) J G (t, x) (mfderiv I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) x w) := by
    have h4 : mfderiv I J (fun y : X => G (t, y)) x =
        (mfderiv (𝓘(ℝ, ℝ).prod I) J G (t, x)).comp
          (mfderiv I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) x) := mfderiv_comp x hGd hm
    rw [h4]
    rfl
  rw [velocityForm, SmoothForm.coe_mpullback, SmoothForm.coe_timeInterior,
    SmoothForm.mextDerivₗ_mpullback, SmoothForm.coe_mpullback, mextDerivₗ_apply]
  refine (mpullback_apply (I := I) (I' := 𝓘(ℝ, ℝ).prod I) (Prod.mk t) _ x u).trans ?_
  refine (RoughForm.interior_apply _ _ _ _).trans ?_
  refine (mpullback_apply (I := 𝓘(ℝ, ℝ).prod I) (I' := J) G (mextDeriv W.val) (t, x) _).trans ?_
  refine congrArg (mextDeriv W.val (G (t, x))) (funext fun j => ?_)
  refine Fin.cases ?_ (fun i => ?_) j
  · exact h1.symm
  · exact (h3 (u i)).symm

omit [IsManifold J ∞ N] [IsManifold J 2 N] in
/-- **Derivative of the integral of a moving pullback**, with the derivative given by the
contraction with the velocity. -/
theorem hasDerivAt_integral_velocityForm [FiniteDimensional ℝ E] [T2Space X] [CompactSpace X]
    [I.Boundaryless] {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {l : ℕ}
    (o : Manifold.Orientation I X (Fin (k + 1 + l))) (μ : F →L[ℝ] F₂ →L[ℝ] ℝ)
    (G : ℝ × X → N) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ G) (W : SmoothForm J N F (k + 1))
    (β : SmoothForm I X F₂ l) (hβ : mextDeriv β.val = 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => integralTopForm o (SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (fun x => G (u, x))
          (hG.comp (contMDiff_const.prodMk contMDiff_id)) W) β).val)
      (integralTopForm o (SmoothForm.wedgeWith μ (velocityForm G hG W t) β).val) t := by
  have h := hasDerivAt_integral_slice_wedgeWith o μ (SmoothForm.mpullback G hG W) β hβ t
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
  refine congrArg (fun T => integralTopForm o (SmoothForm.wedgeWith μ T β).val) ?_
  exact LinearMap.congr_fun (SmoothForm.mpullback_comp (Prod.mk u) G
    (contMDiff_const.prodMk contMDiff_id) hG) W

omit [IsManifold I ∞ X] [IsManifold J ∞ N] [IsManifold J 2 N] in
/-- If the pullbacks of `W` along the maps `x ↦ G (u, x)` are closed for `u` near `t`, then the
contraction with the velocity at `t` is closed. -/
theorem mextDeriv_velocityForm_eq_zero [I.Boundaryless]
    (G : ℝ × X → N) (hG : ContMDiff (𝓘(ℝ, ℝ).prod I) J ∞ G) (W : SmoothForm J N F (k + 1)) (t : ℝ)
    (h : ∀ᶠ u in 𝓝 t, mextDeriv (SmoothForm.mpullback (fun x => G (u, x))
      (hG.comp (contMDiff_const.prodMk contMDiff_id)) W).val = 0) :
    mextDeriv (velocityForm G hG W t).val = 0 := by
  set T := SmoothForm.mpullback G hG W with hT
  set σ := mextDerivₗ (𝓘(ℝ, ℝ).prod I) (k + 1) T with hσ
  have hcl : σ.IsClosed := SmoothForm.isClosed_mextDerivₗ T
  have h1 (u : ℝ) : SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) σ =
      mextDerivₗ I (k + 1) (SmoothForm.mpullback (fun x => G (u, x))
        (hG.comp (contMDiff_const.prodMk contMDiff_id)) W) := by
    rw [hσ, ← SmoothForm.mextDerivₗ_mpullback]
    exact congrArg _ (LinearMap.congr_fun (SmoothForm.mpullback_comp (Prod.mk u) G
      (contMDiff_const.prodMk contMDiff_id) hG) W).symm
  have h2 : mextDerivₗ I (k + 1) (velocityForm G hG W t) =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) σ.timeDeriv := by
    rw [velocityForm, SmoothForm.mextDerivₗ_mpullback, SmoothForm.mextDerivₗ_timeInterior hcl]
  rw [← mextDerivₗ_apply, h2]
  funext x
  refine (SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv σ t x).unique ?_
  refine (hasDerivAt_const t (0 : E [⋀^Fin (k + 1 + 1)]→L[ℝ] F)).congr_of_eventuallyEq (h.mono fun u hu => ?_)
  refine (congrArg (fun η => η.val x) (h1 u)).trans ?_
  exact (congrFun (mextDerivₗ_apply _ _ _) x).trans (congrFun hu x)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.ExtDeriv
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

public section

open TauCeti Bundle Filter Topology
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- **Exterior derivative in a lift.** Let `f` be a map from a normed space to a manifold and `W` a
smooth form on the manifold whose pullback under `f` is the form `θ` near the point `x`. Then the
pullback under `f` of `dW` at `x` is the exterior derivative of `θ` at `x`. -/
@[blueprint "nl_ext_deriv_lift"]
theorem mextDeriv_apply_of_lift {V E' H' N F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N] [IsManifold J 1 N]
    [J.Boundaryless] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (W : SmoothForm J N F k) {f : V → N} {x : V} (hf : ContMDiffAt 𝓘(ℝ, V) J 2 f x)
    (θ : V → V [⋀^Fin k]→L[ℝ] F)
    (h : ∀ᶠ y in 𝓝 x, ∀ v : Fin k → V,
      W.val (f y) (fun j => mfderiv 𝓘(ℝ, V) J f y (v j)) = θ y v) (v : Fin (k + 1) → V) :
    mextDeriv W.val (f x) (fun j => mfderiv 𝓘(ℝ, V) J f x (v j)) = extDeriv θ x v := by
  have h1 := mpullback_mextDeriv_at (φ := W.val) hf
    ((W.contMDiff.of_le (by simp)) (f x))
  have h2 : mextDeriv (mpullback 𝓘(ℝ, V) J f W.val) x = mextDeriv (I := 𝓘(ℝ, V)) (M := V) θ x := by
    refine mextDeriv_congr_of_eventuallyEq (h.mono fun y hy => ?_)
    ext w
    exact (mpullback_apply _ _ _ _).trans (hy w)
  refine (mpullback_apply f (mextDeriv W.val) x v).symm.trans ?_
  refine (congrArg (fun q : V [⋀^Fin (k + 1)]→L[ℝ] F => q v) (h1.trans h2)).trans ?_
  exact congrArg (fun q : V [⋀^Fin (k + 1)]→L[ℝ] F => q v) (mextDeriv_eq_extDeriv (E := V) θ x)

end HodgeAtoms

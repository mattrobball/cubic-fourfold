module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.family_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_integral
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod

public section

open TauCeti Manifold
open scoped ContDiff Manifold

namespace HodgeAtoms

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] [IsManifold I 2 X] [IsManifold I 1 X] [T2Space X] [CompactSpace X]
  [I.Boundaryless]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J' ∞ N]
  [IsManifold J' 2 N] [IsManifold J' 1 N]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {F F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {k l : ℕ}

omit [IsManifold I ∞ X] [IsManifold I 2 X] [T2Space X] [I.Boundaryless] in
/-- The integral of the wedge product with a fixed form is linear in the other form. -/
theorem exists_integral_wedgeWith_clm (o : Manifold.Orientation I X (Fin (k + l)))
    (μ : F →L[ℝ] F₂ →L[ℝ] ℝ) (T : SmoothForm I X F k) (β : V →ₗ[ℝ] SmoothForm I X F₂ l) :
    ∃ P : V →L[ℝ] ℝ, ∀ v, P v = integralTopForm o (SmoothForm.wedgeWith μ T (β v)).val := by
  let L : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => SmoothForm.integralTopFormₗ o (SmoothForm.wedgeWith μ T (β v))
      map_add' := fun v w => by simp only [map_add]
      map_smul' := fun c v => by simp only [map_smul, RingHom.id_apply] }
  exact ⟨LinearMap.toContinuousLinearMap L, fun v => SmoothForm.integralTopFormₗ_apply o _⟩

omit [IsManifold J' ∞ N] [IsManifold J' 2 N] in
/-- **The period map and its derivative.** Let `Φ : A × N → N` and `ι : X → N` be smooth, `X` a compact
oriented manifold, `W` a smooth form on `A × N`, and `T a` the pullback of `W` along
`x ↦ (a, Φ (a, ι x))`. For finitely many bilinear maps `μ i` and a finite-dimensional space of closed
forms `β v` on `X`, the integrals of `T a ∧ β v` form a smooth family of linear maps, and its derivative
in the direction `D` is given by the contraction of `dW` with the velocity of the family of maps. -/
@[blueprint "nl_period_map"]
theorem exists_periodMap {i : Type*} [Fintype i] (o : Manifold.Orientation I X (Fin (k + 1 + l)))
    (μ : i → F →L[ℝ] F₂ →L[ℝ] ℝ)
    {Φ : A × N → N} (hΦ : ContMDiff (𝓘(ℝ, A).prod J') J' ∞ Φ) {ι : X → N} (hι : ContMDiff I J' ∞ ι)
    (W : SmoothForm (𝓘(ℝ, A).prod J') (A × N) F (k + 1)) (β : V →ₗ[ℝ] SmoothForm I X F₂ l)
    (hβ : ∀ v, mextDeriv (β v).val = 0) :
    ∃ P : A → V →L[ℝ] (i → ℝ), ContDiff ℝ ∞ P ∧
      (∀ a v j, P a v j = integralTopForm o (SmoothForm.wedgeWith (μ j)
        (SmoothForm.mpullback (fun x => (a, Φ (a, ι x)))
          (contMDiff_const.prodMk (hΦ.comp (contMDiff_const.prodMk hι))) W) (β v)).val) ∧
      ∀ a D v j, fderiv ℝ P a D v j = integralTopForm o (SmoothForm.wedgeWith (μ j)
        (velocityForm (lineFamily Φ ι a D) (contMDiff_lineFamily hΦ hι a D) W 0) (β v)).val := by
  choose Q hQ using fun a j => exists_integral_wedgeWith_clm (V := V) o (μ j)
    (SmoothForm.mpullback (fun x => (a, Φ (a, ι x)))
      (contMDiff_const.prodMk (hΦ.comp (contMDiff_const.prodMk hι))) W) β
  let P : A → V →L[ℝ] (i → ℝ) := fun a => ContinuousLinearMap.pi (Q a)
  have hP : ∀ a v j, P a v j = Q a j v := fun a v j => rfl
  have hG : ContMDiff (𝓘(ℝ, A).prod I) (𝓘(ℝ, A).prod J') ∞
      (fun p : A × X => (p.1, Φ (p.1, ι p.2))) :=
    contMDiff_fst.prodMk (hΦ.comp (contMDiff_fst.prodMk (hι.comp contMDiff_snd)))
  have hPs : ContDiff ℝ ∞ P := by
    refine contDiff_clm_apply_iff.mpr fun v => contDiff_pi.mpr fun j => ?_
    refine (congrArg (ContDiff ℝ ∞) (funext fun a => ?_)).mp
      (contDiff_integral_slice_wedgeWith o (μ j) (SmoothForm.mpullback _ hG W) (β v))
    rw [SmoothForm.mpullback_mpullback]
    exact (hQ a j v).symm
  refine ⟨P, hPs, fun a v j => (hP a v j).trans (hQ a j v), fun a D v j => ?_⟩
  have h1 : HasDerivAt (fun t : ℝ => P (a + t • D)) (fderiv ℝ P a D) 0 := by
    have hl : HasDerivAt (fun t : ℝ => a + t • D) D 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const D).const_add a
    have hd : HasFDerivAt P (fderiv ℝ P a) (a + (0 : ℝ) • D) := by
      rw [zero_smul, add_zero]
      exact (hPs.differentiable (by simp) a).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => P (a + t • D) v j) (fderiv ℝ P a D v j) 0 := by
    have h := h1.clm_apply (hasDerivAt_const (0 : ℝ) v)
    simp only [map_zero, add_zero] at h
    exact hasDerivAt_pi.mp h j
  refine h2.unique ((hasDerivAt_integral_velocityForm o (μ j) (lineFamily Φ ι a D)
    (contMDiff_lineFamily hΦ hι a D) W (β v) (hβ v) 0).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_))
  refine ((hP _ v j).trans (hQ _ j v)).trans ?_
  refine congrArg (fun S => integralTopForm o (SmoothForm.wedgeWith (μ j) S (β v)).val) ?_
  exact SmoothForm.mpullback_congr _ _ (funext fun x => (lineFamily_apply Φ ι a D t x).symm) W

end HodgeAtoms

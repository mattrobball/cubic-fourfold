module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Family
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.integral_exact_wedge
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_derivative.slice_integral

public section

open TauCeti Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H X F₁ F₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [IsManifold I 2 X] [IsManifold I 1 X]
  [T2Space X] [CompactSpace X]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {k l : ℕ}

/-- The slice at any time of the pullback to `ℝ × X` of a form `β` on `X` is `β`. -/
theorem slice_mpullback_snd (β : SmoothForm I X F₂ l) (u : ℝ) :
    SmoothForm.mpullback (I' := 𝓘(ℝ, ℝ).prod I) (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β) = β := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  have hs : MDifferentiable (𝓘(ℝ, ℝ).prod I) I (Prod.snd : ℝ × X → X) :=
    (contMDiff_snd (n := 1)).mdifferentiable (by simp)
  have hm : MDifferentiable I (𝓘(ℝ, ℝ).prod I) (Prod.mk u : X → ℝ × X) :=
    ((contMDiff_const (n := 1)).prodMk contMDiff_id).mdifferentiable (by simp)
  have hid : (Prod.snd : ℝ × X → X) ∘ Prod.mk u = id := rfl
  rw [← mpullback_comp hm hs, hid, mpullback_id]

/-- The slice at time `t` of the time derivative of `T ∧ β`, for a form `T` on `ℝ × X` and a form
`β` on `X`, is the wedge of the slice of the time derivative of `T` with `β`. -/
theorem slice_timeDeriv_wedgeWith (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ)
    (T : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × X) F₁ k) (β : SmoothForm I X F₂ l) (t : ℝ) :
    SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (SmoothForm.wedgeWith μ T
          (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β)).timeDeriv =
      SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) T.timeDeriv) β := by
  apply Subtype.ext
  funext x
  apply ContinuousAlternatingMap.ext
  intro v
  have hΩ := SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv (SmoothForm.wedgeWith μ T
      (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β)) t x
  have h1 := (ContinuousAlternatingMap.apply ℝ E ℝ v).hasFDerivAt.comp_hasDerivAt t hΩ
  have hT := SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv T t x
  have hterm (σ : Equiv.Perm (Fin (k + l))) :
      HasDerivAt (fun u : ℝ => Equiv.Perm.sign σ • μ
          ((SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) T).val x
            (fun i => v (σ (Fin.castAdd l i)))) (β.val x (fun j => v (σ (Fin.natAdd k j)))))
        (Equiv.Perm.sign σ • μ
          ((SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
            T.timeDeriv).val x
            (fun i => v (σ (Fin.castAdd l i)))) (β.val x (fun j => v (σ (Fin.natAdd k j))))) t :=
    (((μ.flip (β.val x (fun j => v (σ (Fin.natAdd k j))))).comp
      (ContinuousAlternatingMap.apply ℝ E F₁
        (fun i => v (σ (Fin.castAdd l i))))).hasFDerivAt.comp_hasDerivAt t hT).const_smul
          (Equiv.Perm.sign σ)
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun σ _ => hterm σ).const_smul
    (((k.factorial : ℝ) * (l.factorial : ℝ))⁻¹)
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)) |>.trans ?_
  · change (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.wedgeWith μ T
        (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β))).val x v = _
    rw [SmoothForm.mpullback_wedgeWith, slice_mpullback_snd]
    exact SmoothForm.wedgeWith_apply μ _ β x v
  · exact (SmoothForm.wedgeWith_apply μ _ β x v).symm

/-- **Derivative of the integral of a moving form.** Let `X` be a compact oriented manifold, `T` a
smooth form on `ℝ × X` and `β` a closed form on `X`. Then the integral over `X` of the slice of `T`
at time `t`, wedged with `β`, has derivative at `t` the integral of the slice of `ι_{∂_t} dT`,
wedged with `β`. -/
@[blueprint "nl_hasDerivAt_integral_slice_wedge"]
theorem hasDerivAt_integral_slice_wedgeWith (o : Manifold.Orientation I X (Fin (k + 1 + l)))
    (μ : F₁ →L[ℝ] F₂ →L[ℝ] ℝ) (T : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × X) F₁ (k + 1))
    (β : SmoothForm I X F₂ l) (hβ : mextDeriv β.val = 0) (t : ℝ) :
    HasDerivAt (fun u : ℝ => integralTopForm o (SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) T) β).val)
      (integralTopForm o (SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
          (mextDerivₗ (𝓘(ℝ, ℝ).prod I) (k + 1) T).timeInterior) β).val) t := by
  have hd := hasDerivAt_integralTopForm_slice o (SmoothForm.wedgeWith μ T
      (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β)) t
  have hslice (u : ℝ) : SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id)
      (SmoothForm.wedgeWith μ T (SmoothForm.mpullback (Prod.snd : ℝ × X → X) contMDiff_snd β)) =
      SmoothForm.wedgeWith μ
        (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) T) β := by
    rw [SmoothForm.mpullback_wedgeWith, slice_mpullback_snd]
  simp only [hslice, slice_timeDeriv_wedgeWith] at hd
  refine hd.congr_deriv ?_
  have hsplit : SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        T.timeDeriv =
      SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (mextDerivₗ (𝓘(ℝ, ℝ).prod I) (k + 1) T).timeInterior +
      mextDerivₗ I k (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        T.timeInterior) := by
    rw [SmoothForm.timeDeriv_eq_timeInterior_mextDerivₗ_add, map_add,
      SmoothForm.mextDerivₗ_mpullback]
  have h0 := integralTopForm_mextDeriv_wedgeWith_eq_zero o μ
    (SmoothForm.mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) T.timeInterior) β hβ
  rw [← mextDerivₗ_apply, ← SmoothForm.coe_wedgeWith] at h0
  rw [hsplit, map_add, LinearMap.add_apply, Submodule.coe_add,
    integralTopForm_add_of_compactSpace o
      ((SmoothForm.isSmoothForm _).of_le (by simp)) ((SmoothForm.isSmoothForm _).of_le (by simp)),
    h0, add_zero]

end HodgeAtoms

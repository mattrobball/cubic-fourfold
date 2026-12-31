module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Algebra.SMul

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The exterior derivative of the pointwise `(1,0)` projection of the differential of a
local real potential with complex coefficients has type `(1,1)`. -/
@[blueprint "chern_local_curvature_type"]
theorem mextDeriv_delPotential_isOfType_one_one {n : ℕ} (Y : Type) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [IsManifold 𝓘(ℝ, Fin n → ℂ) ∞ Y]
    {W : Set Y} (_hW : IsOpen W) (φ : Y → ℝ)
    (_hφ : ContMDiffOn 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ W) :
    let J := (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y).toEndomorphism
    let θ : TauCeti.RoughForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 1 := fun y ↦
      ContinuousLinearMap.typeProjection (J y) 1 0
        (TauCeti.mextDeriv
          (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun x ↦ (φ x : ℂ))) y)
    ∀ y ∈ W, ContinuousAlternatingMap.IsOfType (TauCeti.mextDeriv θ y) (J y) 1 1 := by
  have : IsManifold 𝓘(ℂ, Fin n → ℂ) ∞ Y := IsManifold.of_le (n := ω) le_top
  intro J θ y hy
  set J_acs := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) Y
  obtain ⟨ρ, -, hρW⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, Fin n → ℂ)) y).mem_iff.mp (_hW.mem_nhds hy)
  let ψ : Y → ℂ := fun x ↦ ρ x • (φ x : ℂ)
  have hψ : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ ψ := by
    refine contMDiff_of_tsupport fun x hx ↦ ?_
    have hxW : x ∈ W := hρW (tsupport_smul_subset_left _ _ hx)
    have hφx : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℝ) ∞ φ x :=
      (_hφ x hxW).contMDiffAt (_hW.mem_nhds hxW)
    have hφCx : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ (φ z : ℂ)) x :=
      (Complex.ofRealCLM.contDiff (n := ∞)).contMDiff.contMDiffAt.comp x hφx
    exact ρ.contMDiffAt.smul hφCx
  let f : TauCeti.SmoothForm 𝓘(ℝ, Fin n → ℂ) Y ℂ 0 :=
    TauCeti.SmoothForm.ofFunction ⟨ψ, hψ⟩
  have hθ_eq : ∀ᶠ x in nhds y, θ x = (J_acs.del f).val x := by
    filter_upwards [ρ.eventuallyEq_one.eventually_nhds] with x hx
    have hform_eq : ∀ᶠ z in nhds x,
        TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun w ↦ (φ w : ℂ)) z = f.val z := by
      filter_upwards [hx] with z hz
      have hf : f.val = TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) ψ :=
        TauCeti.SmoothForm.coe_ofFunction ⟨ψ, hψ⟩
      have hz1 : ρ z = 1 := hz
      rw [hf]
      ext v
      simp only [TauCeti.RoughForm.ofFunction_apply, ψ, hz1, one_smul]
    have hd_eq :
        TauCeti.mextDeriv
            (TauCeti.RoughForm.ofFunction 𝓘(ℝ, Fin n → ℂ) (fun w ↦ (φ w : ℂ))) x =
          TauCeti.mextDeriv f.val x :=
      TauCeti.mextDeriv_congr_of_eventuallyEq hform_eq
    have hdel : J_acs.del f = J_acs.typeProjection 1 0 (TauCeti.mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 0 f) :=
      (TauCeti.SmoothForm.isOfType_zero_zero f J_acs).del_eq
    rw [hdel]
    simp only [θ, J, J_acs, hd_eq, TauCeti.SmoothAlmostComplexStructure.coe_typeProjection,
      TauCeti.mextDerivₗ_apply]
  have hmext_eq :
      TauCeti.mextDeriv θ y = (TauCeti.mextDerivₗ 𝓘(ℝ, Fin n → ℂ) 1 (J_acs.del f)).val y := by
    rw [TauCeti.mextDeriv_congr_of_eventuallyEq hθ_eq, TauCeti.mextDerivₗ_apply]
  rw [hmext_eq,
    TauCeti.SmoothAlmostComplexStructure.mextDerivₗ_eq_del_add_delBar_ofComplexManifold,
    TauCeti.SmoothAlmostComplexStructure.del_del_ofComplexManifold, zero_add]
  exact ((TauCeti.SmoothForm.isOfType_zero_zero f J_acs).del.delBar).apply y

end HodgeAtoms

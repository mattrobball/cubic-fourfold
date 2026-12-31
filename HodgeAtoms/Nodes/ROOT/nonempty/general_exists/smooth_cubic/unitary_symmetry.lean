module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.diffeomorphism
import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic

public section

open TauCeti Projectivization Matrix MvPolynomial
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms.SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

variable (F : SmoothCubicEquation)

/-- **Unitary symmetries of a cubic fourfold.** A unitary matrix that keeps the equation induces a
diffeomorphism of the cubic fourfold. -/
@[blueprint "nl_unitary_symmetry_diffeomorph"]
theorem exists_unitary_diffeomorph (U : unitaryGroup (Fin (5 + 1)) ℂ)
    (hU : ∀ x : Fin 6 → ℂ, eval (U.1 *ᵥ x) F.form = eval x F.form) :
    ∃ φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points,
      ∀ p, F.toProjective (φ p) = U • F.toProjective p := by
  let Ψ : ℙ ℂ (Fin (5 + 1) → ℂ) ≃ₘ^∞⟮𝓘(ℝ, Fin 5 → ℂ), 𝓘(ℝ, Fin 5 → ℂ)⟯ ℙ ℂ (Fin (5 + 1) → ℂ) :=
    { toEquiv := MulAction.toPerm U
      contMDiff_toFun := contMDiff_const_smul U
      contMDiff_invFun := contMDiff_const_smul U⁻¹ }
  have hsmul (q : ℙ ℂ (Fin (5 + 1) → ℂ))
      (hq : q ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => F.form)) (V : unitaryGroup (Fin (5 + 1)) ℂ)
      (hV : ∀ x : Fin 6 → ℂ, eval (V.1 *ᵥ x) F.form = eval x F.form) :
      V • q ∈ complexProjectiveZeroLocus (fun _ : Fin 1 => F.form) := by
    obtain ⟨x, rfl⟩ := surjective_mkNonzero ℂ 5 q
    rw [mkNonzero_apply, mem_complexProjectiveZeroLocus] at hq
    rw [← mkNonzero_smul, mkNonzero_apply, mem_complexProjectiveZeroLocus]
    intro i w hw
    rw [submodule_mk, Submodule.mem_span_singleton] at hw
    obtain ⟨c, rfl⟩ := hw
    have h1 := hq i (c • (x : Fin 6 → ℂ)) (by
      rw [submodule_mk]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    rw [← hV, mulVec_smul] at h1
    exact h1
  have hinv (x : Fin 6 → ℂ) : eval (U⁻¹.1 *ᵥ x) F.form = eval x F.form := by
    rw [← hU, mulVec_mulVec, ← UnitaryGroup.mul_val, mul_inv_cancel, UnitaryGroup.one_val,
      one_mulVec]
  refine F.exists_diffeomorph F Ψ (Set.Subset.antisymm ?_ fun q hq => ?_)
  · rintro _ ⟨q, hq, rfl⟩
    exact hsmul q hq U hU
  · exact ⟨U⁻¹ • q, hsmul q hq U⁻¹ hinv, smul_inv_smul U q⟩

/-- A symmetry induced by a unitary matrix, on lifts of points and of tangent vectors. -/
theorem lift_unitary_diffeomorph {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p)
    (x : puncturedSpace (Fin (5 + 1) → ℂ)) (p : F.Points) (hx : mkNonzero ℂ 5 x = F.toProjective p)
    (v : Fin (5 + 1) → ℂ) (u : Fin 4 → ℂ)
    (hv : mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x v =
      mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u) :
    mkNonzero ℂ 5 (U • x) = F.toProjective (φ p) ∧
      mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) (U • x) (U.1 *ᵥ v) =
        mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective (φ p)
          (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) φ p u) := by
  have h1 : mkNonzero ℂ 5 (U • x) = F.toProjective (φ p) := by rw [mkNonzero_smul, hx, hφ]
  refine ⟨h1, ?_⟩
  let L : (Fin (5 + 1) → ℂ) →L[ℝ] (Fin (5 + 1) → ℂ) :=
    LinearMap.toContinuousLinearMap (U.1.mulVecLin.restrictScalars ℝ)
  have hL : Function.Injective L := fun a b h => by
    have h2 := congrArg (fun w => U⁻¹.1 *ᵥ w) (show U.1 *ᵥ a = U.1 *ᵥ b from h)
    simpa only [mulVec_mulVec, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
      one_mulVec] using h2
  have hmap (y : puncturedSpace (Fin (5 + 1) → ℂ)) : puncturedSpace.map L hL y = U • y :=
    Subtype.ext (puncturedSpace.coe_map L hL y)
  have hfun : mkNonzero ℂ 5 ∘ puncturedSpace.map L hL = (fun q => U • q) ∘ mkNonzero ℂ 5 :=
    funext fun y => (congrArg _ (hmap y)).trans (mkNonzero_smul U y)
  have hfun' : F.toProjective ∘ φ = (fun q => U • q) ∘ F.toProjective := funext hφ
  have hk (y : puncturedSpace (Fin (5 + 1) → ℂ)) :
      MDifferentiableAt 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) y :=
    (contMDiff_mkNonzero ℂ 5 1).mdifferentiableAt (by simp)
  have hj (q : F.Points) : MDifferentiableAt 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective q :=
    F.isSmoothEmbedding_real_toProjective.contMDiff.mdifferentiableAt (by simp)
  have hs (q : ℙ ℂ (Fin (5 + 1) → ℂ)) :
      MDifferentiableAt 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (fun q => U • q) q :=
    (contMDiff_const_smul (n := 1) U).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin (5 + 1) → ℂ)
      (puncturedSpace.map L hL) x :=
    (puncturedSpace.contMDiff_map (n := 1) L hL).mdifferentiableAt (by simp)
  have e1 := congrArg (fun T => T v) (mfderiv_comp x (hk _) hm)
  have e2 := congrArg (fun T => T v) (mfderiv_comp x (hs _) (hk x))
  have e3 := congrArg (fun T => T u) (mfderiv_comp p (hj _) (φ.contMDiff.mdifferentiableAt (by simp)))
  have e4 := congrArg (fun T => T u) (mfderiv_comp p (hs _) (hj p))
  have e5 : mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin (5 + 1) → ℂ) (puncturedSpace.map L hL) x v =
      U.1 *ᵥ v := puncturedSpace.mfderiv_map_apply L hL x v
  have e6 := congrArg (fun y => (mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) y
    (U.1 *ᵥ v) : Fin 5 → ℂ)) (hmap x)
  have e7 := congrArg (fun q => (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (fun q => U • q) q
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u) : Fin 5 → ℂ)) hx
  have e8 := congrArg (mfderiv 𝓘(ℝ, Fin 5 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (fun q => U • q)
    (mkNonzero ℂ 5 x)) hv
  rw [hfun] at e1
  rw [hfun'] at e3
  refine e6.symm.trans ((congrArg _ e5.symm).trans (e1.symm.trans (e2.trans (e8.trans (e7.trans
    (e4.symm.trans e3))))))

end HodgeAtoms.SmoothCubicEquation

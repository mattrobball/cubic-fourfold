module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.tangent_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.type
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.type_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens

public section

open MvPolynomial TauCeti Projectivization
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- Every tangent vector of projective space at `[x]` is the image of a vector. -/
theorem surjective_mfderiv_mkNonzero {n : ℕ} (x : puncturedSpace (Fin (n + 1) → ℂ)) :
    Function.Surjective (fun v : Fin (n + 1) → ℂ =>
      (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) x v : Fin n → ℂ)) := by
  intro w
  obtain ⟨v, hv⟩ := surjective_mfderivMk (𝕜 := ℂ) (mem_puncturedSpace.1 x.2) w
  exact ⟨v, (mfderiv_mkNonzero_apply x v).trans hv⟩

/-- The exterior derivative of a form on projective space whose pullback to the cone is `θ`. -/
theorem mextDeriv_apply_of_cone {n k : ℕ} (Ω : SmoothForm 𝓘(ℝ, Fin n → ℂ) (ℙ ℂ (Fin (n + 1) → ℂ)) ℂ k)
    (θ : (Fin (n + 1) → ℂ) → (Fin (n + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ)
    (h : ∀ (x : puncturedSpace (Fin (n + 1) → ℂ)) (v : Fin k → Fin (n + 1) → ℂ),
      Ω.val (mkNonzero ℂ n x) (fun j => mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ)
        (mkNonzero ℂ n) x (v j)) = θ x v)
    (x : puncturedSpace (Fin (n + 1) → ℂ)) (v : Fin (k + 1) → Fin (n + 1) → ℂ) :
    mextDeriv Ω.val (mkNonzero ℂ n x) (fun j => mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ)
      (mkNonzero ℂ n) x (v j)) = extDeriv θ x v := by
  have h1 : mpullback 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) Ω.val =
      mpullback 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ)
        (Subtype.val : puncturedSpace (Fin (n + 1) → ℂ) → Fin (n + 1) → ℂ) θ := by
    funext y
    ext w
    refine (mpullback_apply _ _ _ _).trans ((h y w).trans ?_)
    exact congrArg (fun q : (Fin (n + 1) → ℂ) [⋀^Fin k]→L[ℝ] ℂ => q w)
      (mpullback_subtype_val_apply (I := 𝓘(ℝ, Fin (n + 1) → ℂ)) θ y).symm
  have h2 := mpullback_mextDeriv ((contMDiff_mkNonzero ℂ n 2)) (φ := Ω.val)
    ((isSmoothBundleForm_def 1 Ω.val).mpr (Ω.contMDiff.of_le (by simp)))
  rw [h1] at h2
  replace h2 := h2.trans (mpullback_subtypeVal_mextDeriv (I := 𝓘(ℝ, Fin (n + 1) → ℂ))
    (U := puncturedSpace (Fin (n + 1) → ℂ)) θ).symm
  have h3 := congrArg (fun η : RoughForm 𝓘(ℝ, Fin (n + 1) → ℂ) (puncturedSpace (Fin (n + 1) → ℂ)) ℂ
    (k + 1) => η x v) h2
  refine (mpullback_apply (mkNonzero ℂ n) (mextDeriv Ω.val) x v).symm.trans (h3.trans ?_)
  refine (congrArg (fun q : (Fin (n + 1) → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ => q v)
    (mpullback_subtype_val_apply (I := 𝓘(ℝ, Fin (n + 1) → ℂ)) (mextDeriv θ) x)).trans ?_
  exact congrArg (fun q : (Fin (n + 1) → ℂ) [⋀^Fin (k + 1)]→L[ℝ] ℂ => q v)
    (mextDeriv_eq_extDeriv (E := Fin (n + 1) → ℂ) θ x)

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- **The restricted period form is closed.** Let `F` be the equation of a smooth cubic fourfold whose
gradient has no zero except the origin, and `Ω` a four-form on projective space whose pullback to the
cone is the period lift of `F`. Then the restriction of `Ω` to the fourfold is closed. -/
@[blueprint "nl_restricted_period_form_closed"]
theorem mextDeriv_restrict_eq_zero
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i F.form) ≠ 0)
    (Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4)
    (h : ∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ),
      Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
        (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) F.form x v) :
    mextDeriv (SmoothForm.mpullback F.toProjective F.contMDiff_toProjective Ω).val = 0 := by
  rw [SmoothForm.coe_mpullback, ← mpullback_mextDeriv
    (F.contMDiff_toProjective.of_le (by simp))
      ((isSmoothBundleForm_def 1 Ω.val).mpr (Ω.contMDiff.of_le (by simp)))]
  funext p
  ext u
  refine (mpullback_apply _ _ _ _).trans ?_
  obtain ⟨x, hx⟩ := surjective_mkNonzero ℂ 5 (F.toProjective p)
  choose v hv using fun j => surjective_mfderiv_mkNonzero x
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j))
  have h1 := mextDeriv_apply_of_cone Ω (periodLift (n := 4) F.form) h x v
  have h2 : extDeriv (periodLift (n := 4) F.form) (x : Fin (5 + 1) → ℂ) v = 0 :=
    extDeriv_periodLift_eq_zero (d := 2) rfl F.mem_homogeneous _
      (hgrad x (mem_puncturedSpace.1 x.2)) (F.eval_form_eq_zero p x hx) v
      (fun j => F.sum_pderiv_eq_zero_of_tangent p x hx (u j) (v j) (hv j))
  refine Eq.trans ?_ (h1.trans h2)
  refine (congrArg (fun q => (mextDeriv Ω.val q : (Fin 5 → ℂ) [⋀^Fin 5]→L[ℝ] ℂ)
    (fun j => mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (u j))) hx.symm).trans ?_
  exact congrArg (mextDeriv Ω.val (mkNonzero ℂ 5 x) : (Fin 5 → ℂ) [⋀^Fin 5]→L[ℝ] ℂ)
    (funext fun j => (hv j).symm)

/-- The derivative of the map to projective space is complex linear. -/
theorem mfderiv_toProjective_I_smul (p : F.Points) (u : Fin 4 → ℂ) :
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (Complex.I • u) : Fin 5 → ℂ) =
      Complex.I • (show Fin 5 → ℂ from
        mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u) := by
  have h := (F.mdifferentiable_toProjective p).mfderiv_restrictScalars (𝕜 := ℝ)
  rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at h
  rw [h]
  have h2 (w : Fin 4 → ℂ) := congrFun (ContinuousLinearMap.coe_restrictScalarsTangent (𝕜 := ℝ)
    (mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) F.toProjective p)) w
  exact (h2 _).trans (((mfderiv 𝓘(ℂ, Fin 4 → ℂ) 𝓘(ℂ, Fin 5 → ℂ) F.toProjective p).map_smul
    Complex.I u).trans (congrArg (fun w : Fin 5 → ℂ => Complex.I • w) (h2 u).symm))

/-- **The restricted period form has type `(4,0) + (3,1)`.** -/
theorem type_restrict
    (hgrad : ∀ x : Fin 6 → ℂ, x ≠ 0 → ∃ i, eval x (pderiv i F.form) ≠ 0)
    (Ω : SmoothForm 𝓘(ℝ, Fin 5 → ℂ) (ℙ ℂ (Fin (5 + 1) → ℂ)) ℂ 4)
    (h : ∀ (x : puncturedSpace (Fin (5 + 1) → ℂ)) (v : Fin 4 → Fin (5 + 1) → ℂ),
      Ω.val (mkNonzero ℂ 5 x) (fun j => mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ)
        (mkNonzero ℂ 5) x (v j)) = periodLift (n := 4) F.form x v) (p : F.Points) :
    let φ : (Fin 4 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ :=
      (SmoothForm.mpullback F.toProjective F.contMDiff_toProjective Ω).val p
    (Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation φ) =
      (2 * (3 : ℕ) * Complex.I) •
        (Complex.I • ContinuousLinearMap.id ℝ (Fin 4 → ℂ)).alternatingDerivation φ +
        (((3 : ℕ) : ℂ) ^ 2 - 1) • φ := by
  intro φ
  obtain ⟨x, hx⟩ := surjective_mkNonzero ℂ 5 (F.toProjective p)
  let ψ : (Fin 5 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ := Ω.val (F.toProjective p)
  let A : (Fin 4 → ℂ) →L[ℝ] (Fin 5 → ℂ) :=
    mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p
  let B : (Fin (5 + 1) → ℂ) →L[ℝ] (Fin 5 → ℂ) :=
    mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x
  have hB (w : Fin (5 + 1) → ℂ) : B (Complex.I • w) = Complex.I • B w :=
    (mfderiv_mkNonzero_apply x _).trans (((mfderivMk (x : Fin (5 + 1) → ℂ)).map_smul Complex.I w).trans
      (congrArg (Complex.I • ·) (mfderiv_mkNonzero_apply x w).symm))
  have hψ : ψ.compContinuousLinearMap B = periodLift (n := 4) F.form x := by
    ext v
    refine Eq.trans ?_ (h x v)
    exact congrArg (fun q => (Ω.val q : (Fin 5 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ) (fun j => B (v j))) hx.symm
  have h1 := typeEquation_of_comp (φ := ψ) B hB (surjective_mfderiv_mkNonzero x)
    (c := 2 * (3 : ℕ) * Complex.I) (c' := ((3 : ℕ) : ℂ) ^ 2 - 1) (by
      rw [hψ]
      exact alternatingDerivation_periodLift (k := 3) (d := 2) F.mem_homogeneous _
        (hgrad x (mem_puncturedSpace.1 x.2)))
  have hφ : φ = ψ.compContinuousLinearMap A := by
    ext u
    refine (congrArg (fun q : RoughForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4 => q p u)
      (SmoothForm.coe_mpullback F.toProjective F.contMDiff_toProjective Ω)).trans ?_
    exact mpullback_apply _ _ _ _
  rw [hφ]
  exact typeEquation_comp A (F.mfderiv_toProjective_I_smul p) h1

end SmoothCubicEquation

end HodgeAtoms

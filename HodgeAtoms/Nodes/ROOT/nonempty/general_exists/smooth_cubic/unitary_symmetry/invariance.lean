module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.cone_value
public import TauCeti.Geometry.Manifold.DeRham.Map
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.diffeomorphism
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.restricted_form
import SymplecticGeometry.Geometry.Manifold.Projectivization.FubiniStudy.Kahler
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality

public section

open TauCeti Projectivization Matrix MvPolynomial
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms.SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

variable {F : SmoothCubicEquation}

/-- A symmetry induced by a unitary matrix keeps the restricted Fubini-Study form. -/
theorem mpullback_kahlerForm_of_unitary {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) :
    SmoothForm.mpullback φ φ.contMDiff F.kahlerForm = F.kahlerForm := by
  have hU : SmoothForm.mpullback (fun q : ℙ ℂ (Fin (5 + 1) → ℂ) => U • q) (contMDiff_const_smul U)
      (normalizedFubiniStudyForm 5) = normalizedFubiniStudyForm 5 := by
    rw [normalizedFubiniStudyForm_def, SmoothForm.mpullback_smul,
      SymplecticGeometry.mpullback_unitary_smul_fubiniStudyForm]
  rw [kahlerForm_def, SmoothForm.mpullback_mpullback_of_comp_eq _ _ F.contMDiff_toProjective
    (contMDiff_const_smul U) (show F.toProjective ∘ φ = (fun q => U • q) ∘ F.toProjective from
      funext hφ), hU]

/-- **The pairing is invariant under unitary symmetries.** -/
theorem pairing_mpullback_of_unitary {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p)
    (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.pairing (TauCeti.closedForms.mpullback φ φ.contMDiff 4 b)
        (TauCeti.closedForms.mpullback φ φ.contMDiff 4 b') = F.pairing b b' := by
  refine pairing_mpullback φ (congrArg _ (Subtype.ext ?_)) b b'
  refine (TauCeti.closedForms.coe_mpullback _ _ _ _).trans ?_
  rw [coe_closedKahlerForm]
  exact mpullback_kahlerForm_of_unitary hφ

/-- A symmetry induced by a unitary matrix keeps the square of the restricted Fubini-Study form. -/
theorem mpullback_kahlerSquare_of_unitary {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) :
    TauCeti.closedForms.mpullback φ φ.contMDiff 4 F.kahlerSquare = F.kahlerSquare := by
  refine Subtype.ext ((TauCeti.closedForms.coe_mpullback _ _ _ _).trans ?_)
  rw [coe_kahlerSquare]
  refine (SmoothForm.mpullback_wedge (k := 2) (l := 2) φ φ.contMDiff _ _).trans ?_
  rw [mpullback_kahlerForm_of_unitary hφ]

/-- The derivative of a symmetry induced by a unitary matrix is complex linear. -/
theorem mfderiv_unitary_I_smul {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) (p : F.Points) (u : Fin 4 → ℂ) :
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) φ p (Complex.I • u) : Fin 4 → ℂ) =
      Complex.I • (show Fin 4 → ℂ from mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) φ p u) := by
  obtain ⟨x, hx⟩ := surjective_mkNonzero ℂ 5 (F.toProjective p)
  obtain ⟨v, hv⟩ := surjective_mfderiv_mkNonzero x
    (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p u)
  have hI (y : puncturedSpace (Fin (5 + 1) → ℂ)) (w : Fin (5 + 1) → ℂ) :
      (mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) y (Complex.I • w) :
        Fin 5 → ℂ) = Complex.I • (show Fin 5 → ℂ from
          mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) y w) :=
    (mfderiv_mkNonzero_apply y _).trans (((mfderivMk (y : Fin (5 + 1) → ℂ)).map_smul _ _).trans
      (congrArg (Complex.I • ·) (mfderiv_mkNonzero_apply y w).symm))
  have hvI : mfderiv 𝓘(ℝ, Fin (5 + 1) → ℂ) 𝓘(ℝ, Fin 5 → ℂ) (mkNonzero ℂ 5) x (Complex.I • v) =
      mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective p (Complex.I • u) :=
    (hI x v).trans ((congrArg (fun w : Fin 5 → ℂ => Complex.I • w) hv).trans (F.mfderiv_toProjective_I_smul p u).symm)
  have h1 := (F.lift_unitary_diffeomorph hφ x p hx v u hv).2
  have h2 := (F.lift_unitary_diffeomorph hφ x p hx _ _ hvI).2
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 5 → ℂ) F.toProjective (φ p)) :=
    F.isSmoothEmbedding_real_toProjective.isImmersion.mfderiv_injective (by simp) (φ p)
  refine hinj (h2.symm.trans ?_)
  rw [mulVec_smul]
  exact (hI _ _).trans ((congrArg (fun w : Fin 5 → ℂ => Complex.I • w) h1).trans
    (F.mfderiv_toProjective_I_smul (φ p) _).symm)

/-- **Values on the cone and unitary symmetries.** -/
@[blueprint "nl_unitary_symmetry_cone_value"]
theorem HasConeValue.mpullback {S : SmoothForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4}
    {θ : (Fin (5 + 1) → ℂ) → (Fin 4 → Fin (5 + 1) → ℂ) → ℂ} (h : HasConeValue S θ)
    {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) :
    HasConeValue (SmoothForm.mpullback φ φ.contMDiff S)
      fun x v => θ (U.1 *ᵥ x) (fun j => U.1 *ᵥ v j) := by
  rw [hasConeValue_iff] at h ⊢
  intro x p v u hx hv
  have hl (j : Fin 4) := F.lift_unitary_diffeomorph hφ x p hx (v j) (u j) (hv j)
  refine Eq.trans ?_ (h (U • x) (φ p) (fun j => U.1 *ᵥ v j)
    (fun j => mfderiv 𝓘(ℝ, Fin 4 → ℂ) 𝓘(ℝ, Fin 4 → ℂ) φ p (u j)) (hl 0).1 fun j => (hl j).2)
  exact congrArg (fun T : RoughForm 𝓘(ℝ, Fin 4 → ℂ) F.Points ℂ 4 => T p u)
    (SmoothForm.coe_mpullback φ φ.contMDiff S) |>.trans
      (mpullback_apply (I := 𝓘(ℝ, Fin 4 → ℂ)) (I' := 𝓘(ℝ, Fin 4 → ℂ)) φ S.val p u)

end HodgeAtoms.SmoothCubicEquation

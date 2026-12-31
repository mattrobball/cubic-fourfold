module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import Mathlib.Tactic.FinCases

public section

open TauCeti Projectivization Module
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- The complex orientation of the projective plane, on frames of four vectors. -/
noncomputable abbrev planeOrientation :
    Manifold.Orientation 𝓘(ℝ, Fin 2 → ℂ) (ℙ ℂ (Fin (2 + 1) → ℂ)) (Fin (3 + 1)) :=
  (complexManifoldOrientation (Fin 2 → ℂ) (ℙ ℂ (Fin (2 + 1) → ℂ))).reindex
    (finCongr (show 2 * finrank ℂ (Fin 2 → ℂ) = 3 + 1 by simp))

/-- The differential of the projection to the projective plane. -/
local notation "dπ(" x ")" => (mfderiv 𝓘(ℝ, Fin (2 + 1) → ℂ) 𝓘(ℝ, Fin 2 → ℂ) (mkNonzero ℂ 2) x)

/-- A four-form on the projective plane on a positively oriented frame. -/
theorem exists_pos_mul_of_frames (φ : (Fin 2 → ℂ) [⋀^Fin (3 + 1)]→L[ℝ] ℝ)
    (x : puncturedSpace (Fin (2 + 1) → ℂ)) (r : ℝ)
    (h : ∀ e f : Fin (2 + 1) → ℂ, φ ![dπ(x) e, dπ(x) (Complex.I • e), dπ(x) f, dπ(x) (Complex.I • f)] =
      r * ‖complexDetForm (2 + 1) ![(x : Fin (2 + 1) → ℂ), e, f]‖ ^ 2)
    (c : Basis (Fin (3 + 1)) ℝ (Fin 2 → ℂ))
    (hc : c.orientation = Orientation.reindex ℝ (Fin 2 → ℂ)
      (finCongr (show 2 * finrank ℂ (Fin 2 → ℂ) = 3 + 1 by simp)) (complexOrientation (Fin 2 → ℂ))) :
    ∃ s > 0, φ c = s * r := by
  have hx : (x : Fin (2 + 1) → ℂ) ≠ 0 := mem_puncturedSpace.1 x.2
  have hL (v : Fin (2 + 1) → ℂ) : dπ(x) v = mfderivMk (x : Fin (2 + 1) → ℂ) v :=
    mfderiv_mkNonzero_apply x v
  obtain ⟨e, he⟩ := surjective_mfderivMk (𝕜 := ℂ) hx (Pi.basisFun ℂ (Fin 2) 0)
  obtain ⟨f, hf⟩ := surjective_mfderivMk (𝕜 := ℂ) hx (Pi.basisFun ℂ (Fin 2) 1)
  let β := Pi.basisFun ℂ (Fin 2)
  let b : Basis (Fin (3 + 1)) ℝ (Fin 2 → ℂ) := β.complexToReal.reindex (complexRealIndexEquiv 2)
  have hb : ⇑b = ![dπ(x) e, dπ(x) (Complex.I • e), dπ(x) f, dπ(x) (Complex.I • f)] := by
    have hv : ![(Pi.basisFun ℂ (Fin 2) 0 : Fin 2 → ℂ), Complex.I • Pi.basisFun ℂ (Fin 2) 0,
        Pi.basisFun ℂ (Fin 2) 1, Complex.I • Pi.basisFun ℂ (Fin 2) 1] =
        ![dπ(x) e, dπ(x) (Complex.I • e), dπ(x) f, dπ(x) (Complex.I • f)] := by
      have h1 (v : Fin (2 + 1) → ℂ) : (mfderivMk (x : Fin (2 + 1) → ℂ) (Complex.I • v) : Fin 2 → ℂ) =
        Complex.I • mfderivMk (x : Fin (2 + 1) → ℂ) v := map_smul _ _ _
      funext j
      fin_cases j
      · exact ((hL e).trans he).symm
      · exact ((hL _).trans ((h1 e).trans (congrArg (Complex.I • ·) he))).symm
      · exact ((hL f).trans hf).symm
      · exact ((hL _).trans ((h1 f).trans (congrArg (Complex.I • ·) hf))).symm
    refine Eq.trans (funext fun j => ?_) hv
    obtain ⟨⟨i, k⟩, rfl⟩ := (complexRealIndexEquiv 2).surjective j
    refine (Basis.reindex_apply _ _ _).trans ?_
    rw [Equiv.symm_apply_apply, Basis.complexToReal_apply]
    have e0 : complexRealIndexEquiv 2 (0, 0) = 0 := Fin.ext (complexRealIndexEquiv_apply_val 2 0 0)
    have e1 : complexRealIndexEquiv 2 (0, 1) = 1 := Fin.ext (complexRealIndexEquiv_apply_val 2 0 1)
    have e2 : complexRealIndexEquiv 2 (1, 0) = 2 := Fin.ext (complexRealIndexEquiv_apply_val 2 1 0)
    have e3 : complexRealIndexEquiv 2 (1, 1) = 3 := Fin.ext (complexRealIndexEquiv_apply_val 2 1 1)
    fin_cases i <;> fin_cases k
    · refine Eq.trans ?_ (congrArg _ e0).symm; simp [β]
    · refine Eq.trans ?_ (congrArg _ e1).symm; simp [β]
    · refine Eq.trans ?_ (congrArg _ e2).symm; simp [β]
    · refine Eq.trans ?_ (congrArg _ e3).symm; simp [β]
  have hor : b.orientation = c.orientation := by
    refine Eq.trans ?_ hc.symm
    exact (Basis.orientation_reindex β.complexToReal (complexRealIndexEquiv 2)).trans
      (β.complexOrientation_eq_reindex (by simp))
  have hdet : 0 < b.det c := (Basis.orientation_eq_iff_det_pos b c).mp hor
  have hval : φ c = b.det c * φ b := by
    have h1 := congrArg (fun ψ : (Fin 2 → ℂ) [⋀^Fin (3 + 1)]→ₗ[ℝ] ℝ => ψ c)
      (φ.toAlternatingMap.eq_smul_basis_det b)
    exact h1.trans ((smul_eq_mul _ _).trans (mul_comm _ _))
  have hne : complexDetForm (2 + 1) ![(x : Fin (2 + 1) → ℂ), e, f] ≠ 0 := by
    rw [complexDetForm_apply]
    refine ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_row_iff_isUnit.mp ?_)).ne_zero
    have hli : LinearIndependent ℂ ![(x : Fin (2 + 1) → ℂ), e, f] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      rw [Fin.sum_univ_three] at hg
      have h1 := congrArg (mfderivMk (x : Fin (2 + 1) → ℂ)) hg
      have h0 : mfderivMk (x : Fin (2 + 1) → ℂ) (x : Fin (2 + 1) → ℂ) = 0 := by
        have h2 : (x : Fin (2 + 1) → ℂ) ∈ (mfderivMk (x : Fin (2 + 1) → ℂ)).ker := by
          rw [ker_mfderivMk hx]
          exact Submodule.mem_span_singleton_self _
        exact h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_add, map_smul, h0,
        he, hf, smul_zero, zero_add, map_zero] at h1
      have h2 : g 1 = 0 := by simpa using congrFun h1 0
      have h3 : g 2 = 0 := by simpa using congrFun h1 1
      have h4 : g 0 = 0 := by
        simp only [Matrix.cons_val_zero, h2, h3, zero_smul, add_zero] at hg
        exact (smul_eq_zero.mp hg).resolve_right hx
      intro i
      fin_cases i <;> assumption
    exact hli
  refine ⟨b.det c * ‖complexDetForm (2 + 1) ![(x : Fin (2 + 1) → ℂ), e, f]‖ ^ 2,
    mul_pos hdet (by positivity), ?_⟩
  have hφb : φ b = r * ‖complexDetForm (2 + 1) ![(x : Fin (2 + 1) → ℂ), e, f]‖ ^ 2 :=
    (congrArg φ hb).trans (h e f)
  rw [hval, hφb]
  ring

/-- **Integral over the projective plane.** Let `φ` be a smooth real four-form on the projective plane
whose value at `[x]` on the images of `e`, `i e`, `f`, `i f` is a nonpositive number `-ρ x`, not zero
for some `x`, times the squared modulus of the determinant of `x`, `e`, `f`. Then the integral of `φ`
is negative. -/
@[blueprint "nl_projective_plane_integral"]
theorem integral_projectivePlane_neg
    (φ : SmoothForm 𝓘(ℝ, Fin 2 → ℂ) (ℙ ℂ (Fin (2 + 1) → ℂ)) ℝ (3 + 1))
    (ρ : (Fin (2 + 1) → ℂ) → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (x₁ : puncturedSpace (Fin (2 + 1) → ℂ)) (h₁ : 0 < ρ x₁)
    (h : ∀ (x : puncturedSpace (Fin (2 + 1) → ℂ)) (e f : Fin (2 + 1) → ℂ),
      φ.val (mkNonzero ℂ 2 x) ![dπ(x) e, dπ(x) (Complex.I • e), dπ(x) f, dπ(x) (Complex.I • f)] =
        -(ρ x) * ‖complexDetForm (2 + 1) ![(x : Fin (2 + 1) → ℂ), e, f]‖ ^ 2) :
    integralTopForm planeOrientation φ.val < 0 := by
  have key (x : puncturedSpace (Fin (2 + 1) → ℂ))
      (c : Basis (Fin (3 + 1)) ℝ (TangentSpace 𝓘(ℝ, Fin 2 → ℂ) (mkNonzero ℂ 2 x)))
      (hc : c.orientation = planeOrientation.orientationAt (mkNonzero ℂ 2 x)) :
      ∃ s > 0, (-φ).val (mkNonzero ℂ 2 x) c = s * ρ x := by
    obtain ⟨s, hs, hv⟩ := exists_pos_mul_of_frames (φ.val (mkNonzero ℂ 2 x)) x (-(ρ x)) (h x) c
      (hc.trans (orientationAt_reindex_complexManifoldOrientation _ _))
    refine ⟨s, hs, ?_⟩
    have hv' : φ.val (mkNonzero ℂ 2 x) c = s * -(ρ x) := hv
    have hneg : (-φ).val (mkNonzero ℂ 2 x) c = -(φ.val (mkNonzero ℂ 2 x) c) := rfl
    rw [hneg, hv']
    ring
  have hpos : 0 < integralTopForm planeOrientation (-φ).val := by
    refine integralTopForm_pos planeOrientation ((-φ).isSmoothForm.of_le (by simp))
      (isClosed_tsupport _).isCompact (fun p c hc => ?_) ?_
    · obtain ⟨x, rfl⟩ := surjective_mkNonzero ℂ 2 p
      obtain ⟨s, hs, hv⟩ := key x c hc
      rw [hv]
      exact mul_nonneg hs.le (hρ x)
    · let c := (planeOrientation.orientationAt (mkNonzero ℂ 2 x₁)).someBasis
        (planeOrientation.finrank_tangentSpace_eq (mkNonzero ℂ 2 x₁)).symm
      have hc : c.orientation = planeOrientation.orientationAt (mkNonzero ℂ 2 x₁) :=
        Orientation.someBasis_orientation _ _
      obtain ⟨s, hs, hv⟩ := key x₁ c hc
      exact ⟨mkNonzero ℂ 2 x₁, c, hc, hv ▸ mul_pos hs h₁⟩
  have h1 : (-φ).val = (-1 : ℝ) • φ.val := (neg_one_smul ℝ φ.val).symm
  rw [h1, integralTopForm_smul] at hpos
  linarith

end HodgeAtoms

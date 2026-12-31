module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Manifold.Projectivization.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Projectivization.Hopf
import TauCeti.Geometry.Manifold.Submersion.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

public section

open TauCeti Projectivization Set
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace HodgeAtoms

/-- **Local lifts of curves.** A smooth curve `c` in complex projective space is near every time
`s₀` of the form `c s = [y s]` for a smooth curve `y` of nonzero vectors, and the velocity of `c` is
the image of the velocity of `y`. -/
@[blueprint "nl_local_lift"]
theorem exists_local_lift {n : ℕ} {c : ℝ → ℙ ℂ (Fin (n + 1) → ℂ)}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) ∞ c) (s₀ : ℝ) :
    ∃ ε > 0, ∃ y : ℝ → Fin (n + 1) → ℂ, ContDiffOn ℝ ∞ y (Ioo (s₀ - ε) (s₀ + ε)) ∧
      ∀ s ∈ Ioo (s₀ - ε) (s₀ + ε), ∃ hy : y s ≠ 0, c s = mk ℂ (y s) hy ∧
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin n → ℂ) c s (1 : ℝ) = mfderivMk (y s) (deriv y s) := by
  obtain ⟨U, hU, hsU, σ, hσ, hσU⟩ :=
    (isSubmersion_mkNonzero ℂ n).exists_contMDiffOn_section_of_surjective
      (surjective_mkNonzero ℂ n) (c s₀)
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp (hU.preimage hc.continuous) s₀ hsU
  rw [Real.ball_eq_Ioo] at hεU
  have hY : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℂ) ∞ (σ ∘ c) (Ioo (s₀ - ε) (s₀ + ε)) :=
    hσ.comp hc.contMDiffOn hεU
  refine ⟨ε, hε, fun s => (σ (c s) : Fin (n + 1) → ℂ),
    (contMDiff_subtypeVal.comp_contMDiffOn hY).contDiffOn, fun s hs => ?_⟩
  have hnhds : Ioo (s₀ - ε) (s₀ + ε) ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
  have hYd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℂ) (σ ∘ c) s :=
    (hY.contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hπ : MDifferentiableAt 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin n → ℂ) (mkNonzero ℂ n) (σ (c s)) :=
    (contMDiff_mkNonzero ℂ n 1).mdifferentiable (by simp) _
  have hev : c =ᶠ[𝓝 s] mkNonzero ℂ n ∘ (σ ∘ c) := by
    filter_upwards [hnhds] with t ht
    exact (hσU _ (hεU ht)).symm
  have h1 := ((hπ.hasMFDerivAt.comp s hYd.hasMFDerivAt).congr_of_eventuallyEq_abuse hev).mfderiv
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℂ) (σ ∘ c) s (1 : ℝ) =
      deriv (fun s => (σ (c s) : Fin (n + 1) → ℂ)) s := by
    have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℂ) (Subtype.val ∘ (σ ∘ c)) s =
        (mfderiv 𝓘(ℝ, Fin (n + 1) → ℂ) 𝓘(ℝ, Fin (n + 1) → ℂ) Subtype.val (σ (c s))).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (n + 1) → ℂ) (σ ∘ c) s) :=
      mfderiv_comp s (contMDiff_subtypeVal.mdifferentiableAt (n := 1) (by simp)) hYd
    have h4 := congrArg (fun L => L (1 : ℝ)) h3
    rw [mfderiv_eq_fderiv] at h4
    have h5 : fderiv ℝ (fun s => (σ (c s) : Fin (n + 1) → ℂ)) s 1 =
        deriv (fun s => (σ (c s) : Fin (n + 1) → ℂ)) s := fderiv_apply_one_eq_deriv
    exact ((Manifold.mfderiv_subtype_val_apply (σ (c s)) _).symm.trans h4.symm).trans h5
  refine ⟨mem_puncturedSpace.1 (σ (c s)).2, ?_, ?_⟩
  · rw [← mkNonzero_apply]
    exact (hσU _ (hεU hs)).symm
  · have h6 := congrArg (fun L => L (1 : ℝ)) h1
    refine h6.trans ((mfderiv_mkNonzero_apply (σ (c s)) _).trans ?_)
    exact congrArg (mfderivMk (σ (c s) : Fin (n + 1) → ℂ)) h2

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.base_mirror_origin_fixed.borel_eval_helpers
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.affine_tangent.api
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

public noncomputable section

open Manifold
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

/-- Every tangent vector at the zero section of a finite Borel stage is a sum of a horizontal
tangent vector from the affine-chart coordinate and a vertical tangent vector from the fibre. -/
theorem affineSection_tangent_span
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    {d : ℕ} [ChartedSpace (Fin d → ℂ) F] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F]
    (hF : BorelStageComplexManifolds F d) (s : ℕ) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    ∀ (y : F) (v : TangentSpace 𝓘(ℂ, Fin (d + s) → ℂ) (affineSection F s 0 (0, y))),
      ∃ (u : Fin s → ℂ) (w : Fin d → ℂ),
        v = (mfderiv 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ)
              (fun w : Fin s → ℂ => affineSection F s 0 (w, y)) 0 u) +
            (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + s) → ℂ)
              (fun x : F => affineSection F s 0 (0, x)) y w) := by
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  intro y v
  have haff_eq : affineSection F s 0 =
      (fun p : (Fin s → ℂ) × F =>
        let v : Fin (s + 1) → ℂ := (0 : Fin (s + 1)).insertNth 1 p.1
        TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
          ⟨v, by
            intro hv
            have h := congrFun hv (0 : Fin (s + 1))
            simp [v] at h⟩ p.2) := by
    funext p
    rw [affineSection_apply]
  have hA : IsLocalDiffeomorph
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + s) → ℂ) ω (affineSection F s 0) := by
    rw [haff_eq]
    exact (hF s).choose_spec.choose_spec.choose_spec.2 0
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hAdiff : MDifferentiableAt
      ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
      (𝓘(ℂ, Fin (d + s) → ℂ))
      (affineSection F s 0) ((0 : Fin s → ℂ), y) :=
    (hA ((0 : Fin s → ℂ), y)).mdifferentiableAt hn
  let q : TangentSpace ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
      ((0 : Fin s → ℂ), y) :=
    ((hA ((0 : Fin s → ℂ), y)).mfderivToContinuousLinearEquiv hn).symm v
  have hq : mfderiv ((𝓘(ℂ, Fin s → ℂ)).prod (𝓘(ℂ, Fin d → ℂ)))
      𝓘(ℂ, Fin (d + s) → ℂ) (affineSection F s 0) ((0 : Fin s → ℂ), y) q = v :=
    IsLocalDiffeomorphAt.mfderiv_mfderivToContinuousLinearEquiv_symm_apply
      (hA ((0 : Fin s → ℂ), y)) hn v
  let u : Fin s → ℂ := q.1
  let w : Fin d → ℂ := q.2
  refine ⟨u, w, ?_⟩
  rw [← hq]
  have hq_pair : q = (u, w) := rfl
  rw [hq_pair]
  exact mfderiv_prod_eq_add_apply (f := affineSection F s 0)
    (p := ((0 : Fin s → ℂ), y)) hAdiff

end HodgeAtoms

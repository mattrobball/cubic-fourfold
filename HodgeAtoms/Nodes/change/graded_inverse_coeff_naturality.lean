module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.RingTheory.PowerSeries.Inverse
import HodgeAtoms.Nodes.change.power_series_inverse_intertwines
public section
namespace HodgeAtoms
/-- Naturality of homogeneous coefficients passes from a unit series to its inverse. -/
@[blueprint "graded_inverse_coeff_naturality"]
theorem gradedInverseCoeff_naturality
    {R : Type*} [CommRing R] (A : ℤ → Type*) (B : ℤ → Type*)
    [∀ d, AddCommGroup (A d)] [∀ d, Module R (A d)]
    [∀ d, AddCommGroup (B d)] [∀ d, Module R (B d)]
    (s : ∀ i : ℕ, ∀ d : ℤ, A d →ₗ[R] A (d - (i : ℤ)))
    (t : ∀ i : ℕ, ∀ d : ℤ, B d →ₗ[R] B (d - (i : ℤ)))
    (u : (PowerSeries (Module.End R (DirectSum ℤ A)))ˣ)
    (v : (PowerSeries (Module.End R (DirectSum ℤ B)))ˣ)
    (hu : (u : PowerSeries (Module.End R (DirectSum ℤ A))) =
      PowerSeries.mk (fun i => DirectSum.toModule R ℤ _ (fun d =>
        (DirectSum.lof R ℤ A (d - (i : ℤ))).comp (s i d))))
    (hv : (v : PowerSeries (Module.End R (DirectSum ℤ B))) =
      PowerSeries.mk (fun i => DirectSum.toModule R ℤ _ (fun d =>
        (DirectSum.lof R ℤ B (d - (i : ℤ))).comp (t i d))))
    (σ : ℤ → ℤ) (hσ : ∀ d, σ d = d + σ 0)
    (f : ∀ d, A d →ₗ[R] B (σ d))
    (hf : ∀ (d : ℤ) (i : ℕ) (x : A d),
      cast (congrArg B (by rw [hσ (d - (i : ℤ)), hσ d]; omega : σ (d - (i : ℤ)) = σ d - (i : ℤ)))
        (f (d - (i : ℤ)) (s i d x)) = t i (σ d) (f d x))
    (m : ℤ) (j : ℕ) (x : A m) :
    cast (congrArg B (by rw [hσ (m - (j : ℤ)), hσ m]; omega : σ (m - (j : ℤ)) = σ m - (j : ℤ)))
      (f (m - (j : ℤ))
        (DirectSum.component R ℤ A (m - (j : ℤ))
          ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R (DirectSum ℤ A))))
            (DirectSum.lof R ℤ A m x)))) =
      DirectSum.component R ℤ B (σ m - (j : ℤ))
        ((PowerSeries.coeff j (↑v⁻¹ : PowerSeries (Module.End R (DirectSum ℤ B))))
          (DirectSum.lof R ℤ B (σ m) (f m x))) := by
  classical
  let P : (DirectSum ℤ A) →ₗ[R] DirectSum ℤ B :=
    DirectSum.toModule R ℤ _ (fun d => (DirectSum.lof R ℤ B (σ d)).comp (f d))
  have hinter (i : ℕ) :
      P.comp (PowerSeries.coeff i (u : PowerSeries (Module.End R (DirectSum ℤ A)))) =
        (PowerSeries.coeff i (v : PowerSeries (Module.End R (DirectSum ℤ B)))).comp P := by
    rw [hu, hv, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro y
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof, P]
    have hlof {a b : ℤ} (h : a = b) (z : B a) :
        DirectSum.lof R ℤ B a z = DirectSum.lof R ℤ B b (cast (congrArg B h) z) := by
      cases h
      rfl
    exact (hlof (by rw [hσ (d - (i : ℤ)), hσ d]; omega : σ (d - (i : ℤ)) = σ d - (i : ℤ)) _).trans
      (congrArg (DirectSum.lof R ℤ B (σ d - (i : ℤ))) (hf d i y))
  have hinv := powerSeries_inverse_intertwines u v P hinter j
  have hcomponent (d : ℤ) :
      (DirectSum.component R ℤ B (σ d)).comp P =
        (f d).comp (DirectSum.component R ℤ A d) := by
    apply DirectSum.linearMap_ext
    intro k
    apply LinearMap.ext
    intro y
    by_cases h : k = d
    · subst k
      simp [P, LinearMap.comp_apply, DirectSum.toModule_lof]
    · have h' : σ k ≠ σ d := by rw [hσ k, hσ d]; omega
      simp [P, LinearMap.comp_apply, DirectSum.toModule_lof, DirectSum.component.of, h, h']
  have hpoint := congrArg (fun g : (DirectSum ℤ A) →ₗ[R] DirectSum ℤ B =>
    DirectSum.component R ℤ B (σ (m - (j : ℤ))) (g (DirectSum.lof R ℤ A m x))) hinv
  have hleft := LinearMap.congr_fun (hcomponent (m - (j : ℤ)))
    ((PowerSeries.coeff j (↑u⁻¹ : PowerSeries (Module.End R (DirectSum ℤ A))))
      (DirectSum.lof R ℤ A m x))
  have hout {a b : ℤ} (h : a = b) (z : DirectSum ℤ B) :
      cast (congrArg B h) (DirectSum.component R ℤ B a z) =
        DirectSum.component R ℤ B b z := by cases h; rfl
  have h := congrArg (cast (congrArg B
    (by rw [hσ (m - (j : ℤ)), hσ m]; omega : σ (m - (j : ℤ)) = σ m - (j : ℤ)))) (hleft.symm.trans hpoint)
  simp only [LinearMap.comp_apply, P, DirectSum.toModule_lof] at h
  exact h.trans (hout
    (by rw [hσ (m - (j : ℤ)), hσ m]; omega : σ (m - (j : ℤ)) = σ m - (j : ℤ)) _)
end HodgeAtoms

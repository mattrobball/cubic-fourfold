module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Pow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.pointwise_hard_lefschetz
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.kahler_linear_algebra.kahler_top_wedge_trace
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

universe u v

open Bundle
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E]
variable {X : Type v} [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- Wedging with the `k`-th wedge power of a Kähler form `σ` is injective on real smooth forms
of degree `n - k`, by pointwise Hard Lefschetz in each tangent space. -/
@[blueprint "kahler_smooth_wedge_pow_injective"]
theorem kahlerSmoothWedgePow_injective (n : ℕ) (hn : Module.finrank ℂ E = n)
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X))
    (k : ℕ) (hk : k ≤ n) :
    Function.Injective
      (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) (σ.wedgePow k) :
        TauCeti.SmoothForm 𝓘(ℝ, E) X ℝ (n - k) →ₗ[ℝ]
          TauCeti.SmoothForm 𝓘(ℝ, E) X ℝ (2 * k + (n - k))) := by
  intro α β hαβ
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X
  let : Bundle.RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x) :=
    hσ.compatible.riemannianBundle
  have hinner : ∀ (y : X) (u w : TangentSpace 𝓘(ℝ, E) y),
      inner ℝ u w = σ.eval₂ y u (J y w) :=
    fun y u w => hσ.compatible.metric_inner y u w
  have hdim : ∀ x : X, Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = 2 * n := by
    intro x
    have h1 : Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x) = Module.finrank ℝ E := rfl
    rw [h1, finrank_real_of_complex, hn]
  have hfib : ∀ x : X, α.val x = β.val x := by
    intro x
    have hJx : ∀ u w : TangentSpace 𝓘(ℝ, E) x,
        inner ℝ ((J.almostComplexStructureAt x).toLinearMap u)
          ((J.almostComplexStructureAt x).toLinearMap w) = inner ℝ u w := by
      intro u w
      have h := TauCeti.SmoothAlmostComplexStructure.inner_apply_apply_of_inner_eq
        (J := J) (σ := σ) hinner x u w
      rwa [TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply,
        TauCeti.SmoothAlmostComplexStructure.almostComplexStructureAt_apply]
    have hinj := (pointwiseHardLefschetz (F := ℝ) (J.almostComplexStructureAt x) hJx
      (hdim x) k hk).1
    have hω : σ.val x =
        TauCeti.alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) 2
          (J.almostComplexStructureAt x).kahlerForm :=
      TauCeti.SmoothTwoForm.val_eq_alternatingFormEquiv_kahlerForm
        (J := J) (σ := σ) hinner x
    have hsmooth : ∀ (γ : TauCeti.SmoothForm 𝓘(ℝ, E) X ℝ (n - k))
        (w : Fin ((n - k) + 2 * k) → TangentSpace 𝓘(ℝ, E) x),
        (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ) (σ.wedgePow k) γ).val x
            (w ∘ Fin.cast (by omega : 2 * k + (n - k) = (n - k) + 2 * k)) =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            (ContinuousAlternatingMap.wedgePow
              (TauCeti.alternatingFormEquiv (TangentSpace 𝓘(ℝ, E) x) 2
                (J.almostComplexStructureAt x).kahlerForm) k) (γ.val x)
            (w ∘ Fin.cast (by omega : 2 * k + (n - k) = (n - k) + 2 * k)) := by
      intro γ w
      have hval : (TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
            (σ.wedgePow k) γ).val x =
          ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℝ)
            (ContinuousLinearMap.mul ℝ ℝ).continuous₂
            ((σ.wedgePow k).val x) (γ.val x) := by
        ext v
        rw [TauCeti.SmoothForm.wedgeWith_apply, ContinuousAlternatingMap.pairedWedge_apply]
      rw [hval, TauCeti.SmoothForm.wedgePow_apply, hω]
    apply hinj
    ext w
    rw [gradedRaiseIterate_kahlerLefschetzOperator_apply,
      gradedRaiseIterate_kahlerLefschetzOperator_apply, ← hsmooth α w, ← hsmooth β w, hαβ]
  exact Subtype.ext (funext hfib)

end HodgeAtoms

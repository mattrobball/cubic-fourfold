module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import Mathlib.Algebra.Module.Submodule.Range
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.to_tau_ceti_smooth_form
public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Closed complex-valued smooth forms

For a smooth real manifold `M` modelled on a finite-dimensional real normed space `E`, the closed
complex-valued `k`-forms `Z^k(M;ℂ)` are the forms `η` in `A^k(M;ℂ)` with `d η = 0`, where `d` is the
exterior derivative `TauCeti.complexMextDerivₗ`. They are the kernel of the complex-linear map
`d`, and `d ∘ d = 0` puts the image of `d` inside them.
-/

@[expose] public section

open scoped Manifold ContDiff

universe u w

/-- The complex vector spaces `Z^k(M;ℂ)` of closed complex-valued smooth `k`-forms.

`E` is a finite-dimensional real normed space, `M` is a smooth manifold modelled on `E`,
`A^k(M;ℂ)` is `(HodgeAtoms.complexValuedForms 𝓘(ℝ, E) M).1 k` and `d` is the exterior derivative
`TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k`, applied to forms read as Tau Ceti smooth forms by
`HodgeAtoms.toTauCetiSmoothForm` (the identity on pointwise sections). The definition returns the
family `Z k`, indexed by every natural number `k`, of complex subspaces of `A^k(M;ℂ)`; a form is
closed when it belongs to `Z k`. The subtype records:
* membership: `η ∈ Z k` exactly when `d η = 0`;
* `Z k` is the kernel of the complex-linear map `d` on `A^k(M;ℂ)`;
* for every `k`, the image under `d` of `A^k(M;ℂ)` is contained in `Z (k + 1)` (the statement for
  degree `k + 1 ≥ 1`), because `d ∘ d = 0`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.closed_forms"]
noncomputable def HodgeAtoms.closedForms
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type w) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] :
    { Z : ∀ k : ℕ, Submodule ℂ ((HodgeAtoms.complexValuedForms 𝓘(ℝ, E) M).1 k) //
      (∀ (k : ℕ) (η : (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) M).1 k),
        η ∈ Z k ↔ TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k
          (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k η) = 0) ∧
      (∀ k : ℕ, Z k = LinearMap.ker ((TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k).comp
        (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k))) ∧
      ∀ k : ℕ, LinearMap.range ((TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k).comp
          (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k)) ≤
        (Z (k + 1)).map (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M (k + 1)) } := by
  have hzero (k : ℕ) (η : (HodgeAtoms.complexValuedForms 𝓘(ℝ, E) M).1 k) :
      η ∈ (TauCeti.complexClosedForms 𝓘(ℝ, E) M k :
        Submodule ℂ ((HodgeAtoms.complexValuedForms 𝓘(ℝ, E) M).1 k)) ↔
        TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k
          (HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k η) = 0 := by
    let φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k := HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k η
    change φ ∈ TauCeti.complexClosedForms 𝓘(ℝ, E) M k ↔
      TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k φ = 0
    rw [TauCeti.mem_complexClosedForms, TauCeti.complexMextDerivₗ_apply]
  refine ⟨fun k => TauCeti.complexClosedForms 𝓘(ℝ, E) M k,
    hzero, fun k => Submodule.ext fun η => (hzero k η).trans LinearMap.mem_ker.symm, ?_⟩
  rintro k _ ⟨η, rfl⟩
  let φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k := HodgeAtoms.toTauCetiSmoothForm 𝓘(ℝ, E) M k η
  let ψ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ (k + 1) := TauCeti.complexMextDerivₗ 𝓘(ℝ, E) k φ
  have hψ : ψ ∈ TauCeti.complexClosedForms 𝓘(ℝ, E) M (k + 1) := by
    apply TauCeti.complexExactForms_le_complexClosedForms 𝓘(ℝ, E) (M := M) (k + 1)
    rw [TauCeti.complexExactForms_succ]
    exact ⟨φ, rfl⟩
  exact ⟨⟨ψ.1, (HodgeAtoms.mem_complexValuedForms_iff_isSmoothForm 𝓘(ℝ, E) M (k + 1) _).mpr
    ψ.isSmoothForm⟩, hψ, Subtype.ext rfl⟩

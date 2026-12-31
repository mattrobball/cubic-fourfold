module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent.native_chart_complex_structure

/-!
# The underlying real manifold of a complex manifold and its tangent complex structure

A complex manifold `Y` of complex dimension `n` is a charted space over a finite-dimensional
complex normed space `E` with `finrank ℂ E = n`, whose transition maps are holomorphic
(`IsManifold 𝓘(ℂ, E) ω Y`). Mathlib's `IsManifold` is a proposition on top of the charted space, so
"regarding the holomorphic atlas as a real atlas" leaves the topology and the charts unchanged and
only supplies the proof `IsManifold 𝓘(ℝ, E) ∞ Y`, where `E` is viewed as a real normed space.
-/

@[expose] public section

open Set
open scoped Manifold ContDiff

universe u v

/-- The underlying smooth real manifold of a complex manifold `Y` of complex dimension `n`, and the
complex structure on its real tangent spaces.

Regarding the holomorphic atlas of `Y` as a real atlas gives a smooth real manifold structure
`IsManifold 𝓘(ℝ, E) ∞ Y` on the same charted space, modelled on the real space `E` of real dimension
`2 * n`. The definition returns a family `m` of complex vector space structures on the real tangent
spaces `TangentSpace 𝓘(ℝ, E) y`, together with the following facts.

* For every point `y` and holomorphic chart `φ` at `y` (an element of the maximal complex analytic
  atlas whose source contains `y`), `J φ v = (dφ_y)⁻¹ (i • dφ_y v)` is the operator `J_y` of the
  statement (`i` acting on `T_{φ y} E`, which is `E` itself). It is independent of `φ`, satisfies
  `J_y ∘ J_y = -1`, and the complex structure is `(a + i b) v = a v + b J_y v` for real `a, b`,
  where real scalars act on `T_y M` as they do in the real manifold.
* `T_y M` is finite dimensional, of complex dimension `n` and real dimension `2 * n`.
* The differential `dφ_y` of every holomorphic chart, read in the model space `E`, is complex
  linear for this structure. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.complex_form_bundle.underlying_real_tangent"]
noncomputable def HodgeAtoms.underlyingRealTangent
    (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (hn : Module.finrank ℂ E = n)
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y] :
    { m : ∀ y : Y, Module ℂ (TangentSpace 𝓘(ℝ, E) y) //
      IsManifold 𝓘(ℝ, E) ∞ Y ∧ Module.finrank ℝ E = 2 * n ∧
      ∀ y : Y, letI := m y
        let iE : ∀ x : E, TangentSpace 𝓘(ℝ, E) x → TangentSpace 𝓘(ℝ, E) x := fun x w =>
          (NormedSpace.fromTangentSpace x).symm (Complex.I • NormedSpace.fromTangentSpace x w)
        let J : OpenPartialHomeomorph Y E → TangentSpace 𝓘(ℝ, E) y → TangentSpace 𝓘(ℝ, E) y :=
          fun φ v => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y).inverse
            (iE (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v))
        FiniteDimensional ℂ (TangentSpace 𝓘(ℝ, E) y) ∧
        Module.finrank ℂ (TangentSpace 𝓘(ℝ, E) y) = n ∧
        Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) y) = 2 * n ∧
        (∀ (a : ℝ) (v : TangentSpace 𝓘(ℝ, E) y), (a : ℂ) • v = a • v) ∧
        (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ.source →
          ∀ φ' ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ'.source → J φ = J φ') ∧
        (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ.source →
          ∀ v, J φ (J φ v) = -v) ∧
        (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ.source →
          ∀ (a b : ℝ) (v : TangentSpace 𝓘(ℝ, E) y),
            ((a : ℂ) + b * Complex.I) • v = a • v + b • J φ v) ∧
        (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ.source →
          ∀ (c : ℂ) (v : TangentSpace 𝓘(ℝ, E) y),
            NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y (c • v)) =
              c • NormedSpace.fromTangentSpace (φ y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ y v)) } := by
  classical
  letI : IsManifold 𝓘(ℝ, E) ω Y := TauCeti.ComplexManifold.isManifold_real
  have hmani : IsManifold 𝓘(ℝ, E) ∞ Y := IsManifold.of_le (n := ω) le_top
  refine ⟨fun y => inferInstanceAs (Module ℂ E), hmani,
    (finrank_real_of_complex E).trans (by rw [hn]), ?_⟩
  intro y iE J
  let _ : Module ℂ (TangentSpace 𝓘(ℝ, E) y) := inferInstanceAs (Module ℂ E)
  -- `J φ` is multiplication by `i` in the transported complex structure
  have hJ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y, y ∈ φ.source →
      ∀ v : TangentSpace 𝓘(ℝ, E) y, J φ v = Complex.I • v := by
    intro φ hφ hy v
    exact ((HodgeAtoms.underlyingRealTangent_nativeChartComplexStructure y φ hφ hy).1 v).trans
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply y (show E from v))
  refine ⟨inferInstanceAs (FiniteDimensional ℂ E), hn,
    (finrank_real_of_complex E).trans (by rw [hn]), fun a v => Complex.coe_smul a v,
    fun φ hφ hy φ' hφ' hy' => funext fun v => (hJ φ hφ hy v).trans (hJ φ' hφ' hy' v).symm,
    fun φ hφ hy v => ?_, fun φ hφ hy a b v => ?_, fun φ hφ hy => (HodgeAtoms.underlyingRealTangent_nativeChartComplexStructure y φ hφ hy).2⟩
  · rw [hJ φ hφ hy (J φ v), hJ φ hφ hy v, smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  · rw [hJ φ hφ hy v]
    change ((a : ℂ) + b * Complex.I) • (v : E) = a • (v : E) + b • Complex.I • (v : E)
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
    rfl

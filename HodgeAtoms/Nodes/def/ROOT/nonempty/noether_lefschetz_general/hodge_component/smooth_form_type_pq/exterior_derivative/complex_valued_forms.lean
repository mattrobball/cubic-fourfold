module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.Algebra.Monoid
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

/-!
# Complex-valued smooth differential forms

For a smooth real manifold `M` modelled on a finite-dimensional real normed space `E`, the bundle
`L^k` of complex `k`-covectors has fibre `TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ` at `x`. Its local
trivializations are induced from those of the tangent bundle over the charts of `M`: a covector is
carried along by precomposition with the inverse `e.symmL ℝ x` of the chart derivative. A smooth
section is a family of covectors whose local expression in every such trivialization is smooth.
-/

@[expose] public section

open Bundle
open scoped Manifold ContDiff Bundle

universe u v w

/-- The complex vector spaces `A^k(M;ℂ)` of complex-valued smooth differential `k`-forms.

The definition returns the family `A k`, indexed by every natural number `k`, of complex subspaces
of the space of all pointwise assignments `η : ∀ x, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ` under
pointwise addition and complex scalar multiplication. The membership condition is that of a smooth
section of the bundle of complex `k`-covectors: for every local trivialization `e` of the tangent
bundle in its atlas (that is, every chart of `M`), the induced map `x ↦ η x ∘ (dφ_x)⁻¹` from the
chart domain `e.baseSet` into the model fibre `E [⋀^Fin k]→L[ℝ] ℂ` is infinitely differentiable
(`∞`, not analytic). That the smooth sections contain `0` and are closed under addition and complex
scalar multiplication is what makes `A k` a complex vector space; `I` is a model with corners, and a
manifold without boundary modelled on `E` is the case `H = E`, `I = 𝓘(ℝ, E)`.

For `k = 0` a section is smooth exactly when the function `x ↦ η x (∅)` is smooth, and evaluation at
the empty tuple is a complex-linear equivalence from `A 0` onto the complex subspace `S` of
`M → ℂ` of smooth complex-valued functions. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.exterior_derivative.complex_valued_forms"]
noncomputable def HodgeAtoms.complexValuedForms
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type v} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type w) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :
    { A : ∀ k : ℕ, Submodule ℂ (∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) //
      (∀ (k : ℕ) (η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ),
        η ∈ A k ↔ ∀ (e : Trivialization E (π E (TangentSpace I : M → Type u)))
            [MemTrivializationAtlas e],
          ContMDiffOn I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ) ∞
            (fun x => (η x).compContinuousLinearMap (e.symmL ℝ x)) e.baseSet) ∧
      (∀ η : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ,
        η ∈ A 0 ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => η x (fun i => Fin.elim0 i))) ∧
      ∃ (S : Submodule ℂ (M → ℂ)) (φ : A 0 ≃ₗ[ℂ] S),
        (∀ f : M → ℂ, f ∈ S ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ f) ∧
        ∀ (η : A 0) (x : M), (φ η : M → ℂ) x =
          (η : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) x (fun i => Fin.elim0 i) } := by
  let A : ∀ k : ℕ, Submodule ℂ (∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) := fun k =>
    { carrier := TauCeti.smoothBundleForms I ℂ (Bundle.Trivial M ℂ) k
      zero_mem' := (TauCeti.smoothBundleForms I ℂ (Bundle.Trivial M ℂ) k).zero_mem
      add_mem' := (TauCeti.smoothBundleForms I ℂ (Bundle.Trivial M ℂ) k).add_mem
      smul_mem' := fun c η hη => (c • (⟨η, hη⟩ : TauCeti.SmoothForm I M ℂ k)).2 }
  have hchart (k : ℕ) (η : ∀ x : M, TangentSpace I x [⋀^Fin k]→L[ℝ] ℂ) :
      η ∈ A k ↔ ∀ (e : Trivialization E (π E (TangentSpace I : M → Type u)))
          [MemTrivializationAtlas e],
        ContMDiffOn I 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℂ) ∞
          (fun x => (η x).compContinuousLinearMap (e.symmL ℝ x)) e.baseSet := by
    change η ∈ TauCeti.smoothBundleForms I ℂ (Bundle.Trivial M ℂ) k ↔ _
    rw [TauCeti.mem_smoothBundleForms, TauCeti.isSmoothBundleForm_def]
    constructor
    · intro h e _
      have : MemTrivializationAtlas (Bundle.Trivial.trivialization M ℂ) := ⟨Set.mem_singleton _⟩
      have he := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
        (e.continuousAlternatingMap ℝ (Fin k) (Bundle.Trivial.trivialization M ℂ))).1 h.contMDiffOn
      have hb : (e.continuousAlternatingMap ℝ (Fin k)
          (Bundle.Trivial.trivialization M ℂ)).baseSet = e.baseSet := by
        change e.baseSet ∩ Set.univ = e.baseSet
        exact Set.inter_univ _
      rw [hb] at he
      refine he.congr fun x hx => ?_
      simp [Bundle.Trivialization.continuousAlternatingMap_apply]
    · intro h x
      have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
        FiberBundle.mem_baseSet_trivializationAt' x
      have he := (h (trivializationAt E (TangentSpace I) x)).contMDiffAt
        ((trivializationAt E (TangentSpace I) x).open_baseSet.mem_nhds hx)
      rw [contMDiffAt_section_iff]
      simpa only [FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd] using he
  have h0iff (η : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) :
      η ∈ A 0 ↔ ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => η x (fun i => Fin.elim0 i)) := by
    have he (x : M) : (fun i : Fin 0 => Fin.elim0 i) = (0 : Fin 0 → TangentSpace I x) :=
      Subsingleton.elim _ _
    constructor
    · intro h
      simpa only [he] using
        TauCeti.SmoothForm.contMDiff_apply_zero (⟨η, h⟩ : TauCeti.SmoothForm I M ℂ 0)
    · intro h
      change η ∈ TauCeti.smoothBundleForms I ℂ (Bundle.Trivial M ℂ) 0
      have hr : TauCeti.IsSmoothForm I ∞ η := by
        rw [TauCeti.RoughForm.eq_ofFunction η, TauCeti.isSmoothForm_ofFunction_iff]
        simpa only [he] using h
      exact hr.mem_smoothBundleForms
  -- the smooth complex-valued functions form a complex subspace of `M → ℂ`
  let S : Submodule ℂ (M → ℂ) :=
    { carrier := {f | ContMDiff I 𝓘(ℝ, ℂ) ∞ f}
      add_mem' := fun {a b} ha hb => ContMDiff.add ha hb
      zero_mem' := contMDiff_const (c := (0 : ℂ))
      smul_mem' := fun c a ha => (contDiff_const_smul c).contMDiff.comp ha }
  -- evaluation of a `0`-form at the empty tuple
  let ev : A 0 →ₗ[ℂ] (M → ℂ) :=
    { toFun := fun η x =>
        (η : ∀ x : M, TangentSpace I x [⋀^Fin 0]→L[ℝ] ℂ) x (fun i => Fin.elim0 i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hev : ∀ η : A 0, ev η ∈ S := fun η => (h0iff η).mp η.2
  have hinj : Function.Injective (ev.codRestrict S hev) := by
    intro η₁ η₂ h
    apply Subtype.ext
    funext x
    ext v
    have hx := congrFun (congrArg Subtype.val h) x
    rw [Subsingleton.elim v (fun i => Fin.elim0 i)]
    exact hx
  have hsurj : Function.Surjective (ev.codRestrict S hev) := by
    rintro ⟨f, hf⟩
    have hf' : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := hf
    have hφ := (TauCeti.isSmoothForm_ofFunction_iff (I := I)).2 hf'
    refine ⟨⟨TauCeti.RoughForm.ofFunction I f, hφ.mem_smoothBundleForms⟩, ?_⟩
    apply Subtype.ext
    funext x
    exact TauCeti.RoughForm.ofFunction_apply f x _
  exact ⟨A, hchart, h0iff, S,
    LinearEquiv.ofBijective (ev.codRestrict S hev) ⟨hinj, hsurj⟩, fun f => Iff.rfl,
    fun η x => rfl⟩

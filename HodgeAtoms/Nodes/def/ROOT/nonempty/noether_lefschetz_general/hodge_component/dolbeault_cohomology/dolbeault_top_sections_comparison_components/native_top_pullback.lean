module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.ComplexManifold
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens

public section

open TauCeti TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold

universe u

/-- A native type form on the terminal open is carried to the native type form on the
whole manifold by pullback along the inverse of the terminal open inclusion. -/
@[blueprint "dolbeault_top_sections_comparison_components.native_top_pullback"]
theorem HodgeAtoms.dolbeaultTopSectionsComparisonComponents_nativeTopPullback
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (p q : ℕ) :
    let W : Opens Y := ⊤
    ∃ e : (SmoothAlmostComplexStructure.ofComplexManifold E W).typeForms (F := ℂ) p q ≃ₗ[ℂ]
        (SmoothAlmostComplexStructure.ofComplexManifold E Y).typeForms (F := ℂ) p q,
      ∀ (s : (SmoothAlmostComplexStructure.ofComplexManifold E W).typeForms (F := ℂ) p q) (x : Y),
        (e s).val.val x = s.val.val ⟨x, trivial⟩ := by
  let W : Opens Y := ⊤
  let J := SmoothAlmostComplexStructure.ofComplexManifold E Y
  let JW := SmoothAlmostComplexStructure.ofComplexManifold E W
  let i : Y → W := fun x => ⟨x, trivial⟩
  have hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ i :=
    (ContMDiff.subtypeVal_comp_iff _ _).mp contMDiff_id
  have hJi : IsPseudoholomorphic J JW i :=
    isPseudoholomorphic_ofComplexManifold_iff.mpr
      (((ContMDiff.subtypeVal_comp_iff _ i).mp
         (contMDiff_id (I := 𝓘(ℂ, E)) (n := ∞))).mdifferentiable (by simp))
  let A := SmoothAlmostComplexStructure.mpullbackType (F := ℂ) hi hJi p q
  let B := SmoothAlmostComplexStructure.mpullbackType (F := ℂ)
    (contMDiff_subtypeVal (I := 𝓘(ℝ, E)) (U := W))
    (isPseudoholomorphic_ofComplexManifold_subtype_val (E := E) W) p q
  have hBA : B ∘ₗ A = LinearMap.id := by
    dsimp only [A, B]
    rw [← SmoothAlmostComplexStructure.mpullbackType_comp]
    exact SmoothAlmostComplexStructure.mpullbackType_id _ p q
  have hAB : A ∘ₗ B = LinearMap.id := by
    dsimp only [A, B]
    rw [← SmoothAlmostComplexStructure.mpullbackType_comp]
    exact SmoothAlmostComplexStructure.mpullbackType_id _ p q
  let eTop : JW.typeForms (F := ℂ) p q ≃ₗ[ℂ] J.typeForms (F := ℂ) p q :=
    LinearEquiv.ofLinearMap A B hAB hBA
  refine ⟨eTop, ?_⟩
  intro s x
  let t := eTop s
  have h : (eTop.symm t).val.val ⟨x, trivial⟩ = t.val.val x := by
    change (B t).val.val ⟨x, trivial⟩ = t.val.val x
    dsimp only [B]
    rw [SmoothAlmostComplexStructure.coe_mpullbackType]
    exact SmoothForm.coe_mpullback_subtype_val_apply t.val ⟨x, trivial⟩
  change (eTop.symm (eTop s)).val.val ⟨x, trivial⟩ = t.val.val x at h
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

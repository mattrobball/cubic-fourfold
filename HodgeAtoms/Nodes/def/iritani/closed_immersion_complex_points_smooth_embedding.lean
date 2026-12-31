module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ClosedImmersion.AnalyticLeftInverse
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.Complex.Analytic

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A closed immersion between smooth complex schemes of relative dimensions `dZ` and `dX` induces
a holomorphic (`C^ω`) smooth embedding on complex points. -/
@[blueprint "closed_immersion_complex_points_smooth_embedding"]
theorem closedImmersion_complexPoint_isSmoothEmbedding
    {X Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X)
    (dX dZ : ℕ) [SmoothOfRelativeDimension dX X.hom] [SmoothOfRelativeDimension dZ Z.hom]
    [IsClosedImmersion i.left] :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) ω
      (Point.map i : ComplexPoint Z → ComplexPoint X) := by
  have hpt : ∀ z : ComplexPoint Z,
      extChartAt 𝓘(ℂ, Fin dZ → ℂ) z z =
        AlgebraicGeometry.ComplexPoint.localChart Z dZ z z := by
    intro z
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply]
    rfl
  have hwrite : ∀ z : ComplexPoint Z,
      writtenInExtChartAt 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) z (Point.map i) =
        AlgebraicGeometry.ComplexPoint.inclusionInComplexCharts X Z i dZ dX z := by
    intro z
    funext v
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe, extChartAt_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, AlgebraicGeometry.ComplexPoint.inclusionInComplexCharts]
    rfl
  have hmd : ∀ z : ComplexPoint Z,
      MDifferentiableAt 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) (Point.map i) z := by
    intro z
    refine (mdifferentiableAt_iff _ _).mpr ⟨(Point.continuous_map i).continuousAt, ?_⟩
    rw [hwrite z, (modelWithCornersSelf ℂ (Fin dZ → ℂ)).range_eq_univ, hpt z,
      differentiableWithinAt_univ]
    exact (AlgebraicGeometry.ComplexPoint.analyticAt_inclusionInComplexCharts
      X Z i dZ dX z).contDiffAt.differentiableAt (n := 1) one_ne_zero
  have hcont : ContMDiff 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) ω (Point.map i) := by
    have : IsManifold 𝓘(ℂ, Fin dZ → ℂ) 1 (ComplexPoint Z) := IsManifold.of_le le_top
    have : IsManifold 𝓘(ℂ, Fin dX → ℂ) 1 (ComplexPoint X) := IsManifold.of_le le_top
    have hd : MDifferentiableOn 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) (Point.map i) Set.univ :=
      fun x _ => mdifferentiableWithinAt_univ.2 (hmd x)
    have hOn : ContMDiffOn 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) ω (Point.map i) Set.univ :=
      hd.contMDiffOn isOpen_univ
    exact contMDiffOn_univ.mp hOn
  have hinj : ∀ z : ComplexPoint Z,
      Function.Injective (mfderiv 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) (Point.map i) z) := by
    intro z
    obtain ⟨P, hP⟩ :=
      AlgebraicGeometry.ComplexPoint.exists_leftInverse_fderiv_inclusionInComplexCharts
        X Z i dZ dX z
    have hleft : (fderiv ℂ
        (AlgebraicGeometry.ComplexPoint.inclusionInComplexCharts X Z i dZ dX z)
        (AlgebraicGeometry.ComplexPoint.localChart Z dZ z z)).HasLeftInverse :=
      ⟨P, fun w => by
        have h := DFunLike.congr_fun hP w
        simpa using h⟩
    have hBinj := hleft.injective
    rw [(hmd z).mfderiv, hwrite z,
      (modelWithCornersSelf ℂ (Fin dZ → ℂ)).range_eq_univ, fderivWithin_univ, hpt z]
    simp only [ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe]
    exact (ContinuousLinearEquiv.injective
      (tangentSpaceCastModel 𝓘(ℂ, Fin dX → ℂ) (Point.map i z)).symm).comp
      (hBinj.comp (ContinuousLinearEquiv.injective
        (tangentSpaceCastModel 𝓘(ℂ, Fin dZ → ℂ) z)))
  have hImm : Manifold.IsImmersion 𝓘(ℂ, Fin dZ → ℂ) 𝓘(ℂ, Fin dX → ℂ) ω (Point.map i) :=
    hcont.isImmersion_of_injective_mfderiv le_top hinj
  have hEmb : Topology.IsEmbedding (Point.map i : ComplexPoint Z → ComplexPoint X) :=
    AlgebraicGeometry.ComplexPoint.isEmbedding_map_of_closedImmersion i
  exact ⟨hImm, hEmb⟩

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AnalyticMap

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory
open scoped ContDiff Manifold

/-- For every algebraic morphism `f : X → Y` between smooth connected projective varieties
over `ℂ`, the existing map `AlgebraicGeometry.Point.map f : X(ℂ) → Y(ℂ)` is holomorphic
for the complex-manifold structures from the algebraic charts, and in local charts its
coordinate expression is complex analytic. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.complex_point_map_holomorphic"]
theorem complex_point_map_holomorphic
    {X Y : Over (Spec ↧ℂ)} {d e : ℕ}
    [AlgebraicGeometry.IsIntegral X.left] [AlgebraicGeometry.IsIntegral Y.left]
    [IsProjective X.hom] [IsProjective Y.hom]
    [SmoothOfRelativeDimension d X.hom] [SmoothOfRelativeDimension e Y.hom]
    (f : X ⟶ Y) :
    ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω (Point.map f) ∧
      ∀ (z : ComplexPoint X) (w : Fin d → ℂ),
        w ∈ (localChart X d z).target →
        Point.map f ((localChart X d z).symm w) ∈
            (localChart Y e (Point.map f z)).source →
          AnalyticAt ℂ
            (fun v ↦ localChart Y e (Point.map f z)
              (Point.map f ((localChart X d z).symm v))) w := by
  refine ⟨?_, fun z w hw hmap ↦
    analyticAt_localChart_symm_map X Y f d e z hw hmap⟩
  intro z
  refine (contMDiffAt_iff (I := 𝓘(ℂ, Fin d → ℂ))
      (I' := 𝓘(ℂ, Fin e → ℂ))).2 ⟨(Point.continuous_map f).continuousAt, ?_⟩
  have hz : z ∈ (localChart X d z).source := mem_localChart_source X d z
  have ha := analyticAt_localChart_symm_map X Y f d e z
    ((localChart X d z).map_source hz)
    (by
      rw [(localChart X d z).left_inv hz]
      exact mem_localChart_source Y e (Point.map f z))
  have hX : chartAt (Fin d → ℂ) z = localChart X d z := rfl
  have hY : chartAt (Fin e → ℂ) (Point.map f z) = localChart Y e (Point.map f z) := rfl
  convert ha.contDiffAt.contDiffWithinAt
  · rw [extChartAt_coe, extChartAt_coe_symm, hX, hY]
    simp [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
  · rw [extChartAt_coe, hX]
    simp [modelWithCornersSelf_coe]

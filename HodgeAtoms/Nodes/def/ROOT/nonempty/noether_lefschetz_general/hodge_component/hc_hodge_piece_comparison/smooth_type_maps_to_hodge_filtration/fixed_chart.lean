module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicPoincare

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace Opposite
open scoped Manifold

namespace HodgeAtoms

/-- Over an open contained in a single chart, an analytic alternating field has a unique
representative as a holomorphic de Rham presheaf section. -/
@[blueprint "holomorphic_de_rham_fixed_chart"]
theorem holomorphicDeRhamFixedChart
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (U : Opens (TopCat.of (ComplexPoint X))) (z : ComplexPoint X) (a : ℕ)
    (hU : (U : Set (ComplexPoint X)) ⊆
      (extChartAt (modelWithCornersSelf ℂ (Fin d → ℂ)) z).source)
    (ω : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin a]→L[ℂ] ℂ)
    (hω : AnalyticOnNhd ℂ ω (chartSectionDomain X d (op U) z)) :
    ∃! η : HolomorphicForm X d (op U) a,
      ∃ θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a,
        Submodule.Quotient.mk θ = η ∧
          Set.EqOn (chartEvaluation X d (op U) z a θ) ω (chartSectionDomain X d (op U) z) ∧
          ∀ (z' : ComplexPoint X) (y : Fin d → ℂ),
            y ∈ chartSectionDomain X d (op U) z' →
              chartEvaluation X d (op U) z' a θ y =
                (ω (fixedChartTransition X d z z' y)).compContinuousLinearMap
                  (fderiv ℂ (fixedChartTransition X d z z') y) := by
  let θ := formOfAnalyticField X d (op U) z hU a ω hω
  have hθ : Set.EqOn (chartEvaluation X d (op U) z a θ) ω
      (chartSectionDomain X d (op U) z) :=
    chartEvaluation_formOfAnalyticField X d (op U) z hU a ω hω
  refine ⟨Submodule.Quotient.mk θ, ⟨θ, rfl, hθ, ?_⟩, ?_⟩
  · intro z' y hy
    let c := extChartAt (modelWithCornersSelf ℂ (Fin d → ℂ)) z
    let c' := extChartAt (modelWithCornersSelf ℂ (Fin d → ℂ)) z'
    have hs : c'.symm y ∈ c.source := hU hy.2
    have ht : fixedChartTransition X d z z' y ∈ chartSectionDomain X d (op U) z := by
      refine ⟨c.map_source hs, ?_⟩
      change c.symm (c (c'.symm y)) ∈ U
      rw [c.left_inv hs]
      exact hy.2
    rw [chartEvaluation_fixedChartTransition X d (op U) z z' a θ hy hs, hθ ht]
  · rintro η ⟨θ', rfl, hθ', _⟩
    apply (Submodule.Quotient.eq (chartEvaluationKernel X d (op U) a)).2
    apply mem_chartEvaluationKernel_of_chartEvaluation_eq_zero X d (op U) z a hU
    intro y hy
    rw [chartEvaluation_sub, Pi.sub_apply, hθ' hy, hθ hy, sub_self, Pi.zero_apply]

end HodgeAtoms

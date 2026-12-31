module

public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_rank_one.rank_one_condition
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.hodge_rank_one.rank_one_condition

public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- The fixed-cubic Hodge condition unfolded: the rational degree-four classes whose
complexifications lie in `H^{2,2}(Y)` are exactly the rational line spanned by the cup
square of `h`, carried to lifted coefficients by the ULift comparison. -/
theorem fixedCubicHodgeCondition_iff
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (h : TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (TopCat.of Y) 2) :
    fixedCubicHodgeCondition (E := E) Y h ↔
      let W : TopCat.{0} := TopCat.of Y
      let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
      let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
      let β := (rationalToComplexBettiCoefficients W).1.2.2
      let HQ := W.singularCohomology BQ ℚ BQ 4
      let HC := (TauCeti.singularCohomologyFunctor BC ℂ BC 4).obj (Opposite.op W)
      let L : Submodule ℂ ↥HC := hodgeComponentULift (E := E) Y 2 2
      let unlift : W.singularCohomology BQ ℚ BQ 4 ≅
          W.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 :=
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
          (singularCochainULiftIso ℚ W).1
      let S : Submodule ℚ ↥HQ := Submodule.span ℚ (Set.singleton
        (unlift.inv (W.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 rfl h h)))
      {α : ↥HQ | β 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ L} = (S : Set ↥HQ) := by
  rfl

end HodgeAtoms

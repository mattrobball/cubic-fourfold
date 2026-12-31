module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

/-- The Hodge-class condition of the fixed-cubic nonrationality criterion, for a compact
complex manifold `Y` and a class `h ∈ H²(Y, ℚ)`: the rational degree-four classes whose
complexifications lie in `H^{2,2}(Y)` are exactly the rational line `ℚ · h²`. -/
@[blueprint "def.cubic_fourfold.analytic_transport.hodge_rank_one.rank_one_condition"]
noncomputable def fixedCubicHodgeCondition
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y] [CompactSpace Y]
    (h : TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (TopCat.of Y) 2) :
    Prop :=
  let W : TopCat.{0} := TopCat.of Y
  let BQ := ModuleCat.of ℚ (ULift.{0} ℚ)
  let BC := ModuleCat.of ℂ (ULift.{0} ℂ)
  let β := (rationalToComplexBettiCoefficients W).1.2.2
  let HQ := (TauCeti.singularCohomologyFunctor BQ ℚ BQ 4).obj (Opposite.op W)
  let HC := (TauCeti.singularCohomologyFunctor BC ℂ BC 4).obj (Opposite.op W)
  let L : Submodule ℂ ↥HC := hodgeComponentULift (E := E) Y 2 2
  let unlift : TopCat.singularCohomology (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) W 4 ≅
      TopCat.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) W 4 :=
    (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 4).mapIso
      (singularCochainULiftIso ℚ W).1
  {α : ↥HQ | β 4 (α ⊗ₜ[ℚ] (1 : ℂ)) ∈ L} =
    ↑(Submodule.span ℚ (Set.singleton (unlift.inv
      (W.singularCup ℚ (λ_ _).inv (λ_ _).hom 2 2 4 (by ring) h h))) : Submodule ℚ ↥HQ)

end HodgeAtoms

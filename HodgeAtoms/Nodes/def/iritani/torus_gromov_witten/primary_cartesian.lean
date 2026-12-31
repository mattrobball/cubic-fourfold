module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_push
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.base_class
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.single_cycle.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular MonoidalCategory
open scoped ENat

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The two oriented stages fit into a Cartesian square over a closed immersion,
with one rational cohomology class representing both primary evaluation cycles. -/
def IsPrimaryCartesianComparison
    {Y Y' B₀ B₁ : TopCat.{0}}
    {s t n : ℕ}
    (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B₀)
    (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t) Y' B₁)
    (i : B₀ ⟶ B₁) (g : Y ⟶ Y') : Prop :=
    ∃ (B B' : Over S)
    (_inst0 : AlgebraicGeometry.IsIntegral B.left) (_inst1 : IsLocallyNoetherian B.left) (_inst2 : IsProjective B.hom)
    (_inst3 : LocallyOfFiniteType (B.left ↘ S)) (_inst4 : SmoothOfRelativeDimension s B.hom)
    (_inst5 : AlgebraicGeometry.IsIntegral B'.left) (_inst6 : IsLocallyNoetherian B'.left) (_inst7 : IsProjective B'.hom)
    (_inst8 : LocallyOfFiniteType (B'.left ↘ S)) (_inst9 : SmoothOfRelativeDimension t B'.hom)
    (j : B ⟶ B') (_inst10 : IsClosedImmersion j.left) (f : A.P ⟶ A'.P) (p : A.P ⟶ B) (p' : A'.P ⟶ B')
    (_sq : IsPullback f p p' j) (e m m' : ℕ) (_inst11 : SmoothOfRelativeDimension e p'.left)
    (_inst12 : SmoothOfRelativeDimension m A.P.hom) (_inst13 : SmoothOfRelativeDimension m' A'.P.hom)
    (_hm : s + e = m) (_hm' : t + e = m')
    (E : ComplexPoint B ≃ₜ B₀) (E' : ComplexPoint B' ≃ₜ B₁)
    (_hj : ∀ y, E' (Point.map j y) = i (E y))
    (_hp : A.p = TopCat.ofHom (Point.continuousMap p) ≫ TopCat.ofHom ⟨E, E.continuous⟩)
    (_hp' : A'.p = TopCat.ofHom (Point.continuousMap p') ≫ TopCat.ofHom ⟨E', E'.continuous⟩)
    (_hsq : ∀ i, TopCat.ofHom (Point.continuousMap f) ≫ A'.pr i =
      A.pr i ≫ g),
    let k := fun _ : Fin n => (0 : ℕ)
    letI := A.hausdorff
    letI := A.charts
    letI := A.compact
    letI := A'.hausdorff
    letI := A'.charts
    letI := A'.compact
    letI := A.integral
    letI := A'.integral
    letI := A.projective
    letI := A'.projective
    letI : ∀ J : Type, Limits.PreservesColimitsOfShape (Discrete J)
      (tensorLeft (𝟙_ (ModuleCat ℚ))) := fun _ =>
      Limits.preservesColimitsOfShape_of_natIso (leftUnitorNatIso (ModuleCat ℚ)).symm
    homologyMap ℂ (2 * s) (TopCat.ofHom ⟨E, E.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass s B)) =
      coefficientFundamentalClass ℂ (2 * s) B₀ A.orientation ∧
    homologyMap ℂ (2 * t) (TopCat.ofHom ⟨E', E'.continuous⟩) (qToCHomology _ _ (rationalFundamentalClass t B')) =
      coefficientFundamentalClass ℂ (2 * t) B₁ A'.orientation ∧
    (∀ (c r r' : ℕ) (h : 2 * c + 2 * r = 2 * m) (h' : 2 * c + 2 * r' = 2 * m')
      (hr : (stageCappedCycle A PUnit.unit k).1 = (r : ℤ))
      (hr' : (stageCappedCycle A' PUnit.unit k).1 = (r' : ℤ)),
      ∃ u : (TopCat.of (ComplexPoint A'.P)).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (2 * c),
        stageEvaluationCycle A PUnit.unit k r hr =
          ((TopCat.of (ComplexPoint A.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r) (2 * m) h
            ((TopCat.singularCohomologyMap (TopCat.ofHom (Point.continuousMap f)) (2 * c)).hom u)).hom
            (rationalFundamentalClass m A.P) ∧
        stageEvaluationCycle A' PUnit.unit k r' hr' =
          ((TopCat.of (ComplexPoint A'.P)).singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
            (λ_ (ModuleCat.of ℚ ℚ)).hom (2 * c) (2 * r') (2 * m') h' u).hom
            (rationalFundamentalClass m' A'.P))

end HodgeAtoms

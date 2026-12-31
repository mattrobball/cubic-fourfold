module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A smooth projective closed subvariety detects a class in its top degree
by restriction from the ambient variety. -/
theorem baseOrigin_ample_restriction (D X : Over (Spec (.of ℂ))) (d n : ℕ)
    [AlgebraicGeometry.IsIntegral D.left] [IsProjective D.hom]
    [SmoothOfRelativeDimension d D.hom]
    [AlgebraicGeometry.IsIntegral X.left] [IsProjective X.hom]
    [SmoothOfRelativeDimension n X.hom]
    (f : D ⟶ X) [IsClosedImmersion f.left] :
    ∃ a : (TopCat.of (ComplexPoint X)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * d),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap f)) (2 * d)).hom a ≠ 0 := by
  letI : D.left.Over (Spec (.of ℂ)) := ⟨D.hom⟩
  letI : Smooth D.hom := SmoothOfRelativeDimension.smooth d D.hom
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth n X.hom
  letI : LocallyOfFiniteType (D.left ↘ Spec (.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType D.hom)
  letI : IsLocallyNoetherian D.left :=
    (AlgebraicGeometry.isNoetherian_of_isProjective D).toIsLocallyNoetherian
  letI : T2Space (ComplexPoint D) := separated_analytic_points_t2 D
  letI : T2Space (ComplexPoint X) := separated_analytic_points_t2 X
  letI : SecondCountableTopology (ComplexPoint D) :=
    generalAnalyticLineBundle_finite_type_second_countable D
  letI : SecondCountableTopology (ComplexPoint X) :=
    generalAnalyticLineBundle_finite_type_second_countable X
  have hsep : D.left.IsSeparated := by
    rw [Scheme.isSeparated_iff, ← terminal.comp_from D.hom]
    infer_instance
  obtain ⟨L, hL⟩ := Stack.exists_ample_invertibleSheaf_of_smooth_projective X n
  let M := (InvertibleSheaf.pullback f.left).obj L
  have hM : HodgeAtoms.IsAmple D.left M := by
    simpa only [M] using (HodgeAtoms.amplePullbackClosedImmersion f.left L hL)
  let Y := TopCat.of (ComplexPoint D)
  let Z := TopCat.of (ComplexPoint X)
  let j : Y ⟶ Z := TopCat.ofHom (Point.continuousMap f)
  let c := complexIntegralClass Z 2 (algebraicLineBundleFirstChernClass X n L)
  let p := complexIntegralClass Y 2 (algebraicLineBundleFirstChernClass D d M)
  let pull (k : ℕ) := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) j k).hom
  have hp : pull 2 c = p := by
    unfold pull c j
    rw [complexIntegralClass_singularCohomologyMap,
      algebraicLineBundleFirstChernClass_pullback D X d n f L]
  have hpow (i : ℕ) : pull (2 * i) ((singularCohomologyCupPower Z c).1 i) =
      (singularCohomologyCupPower Y p).1 i := by
    induction i with
    | zero =>
      rw [(singularCohomologyCupPower Z c).2.1, (singularCohomologyCupPower Y p).2.1]
      dsimp only [Nat.mul_zero]
      exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle j ℂ
        (𝟙 (ModuleCat.of ℂ ℂ))
    | succ i ih =>
      rw [(singularCohomologyCupPower Z c).2.2.1 i, (singularCohomologyCupPower Y p).2.2.1 i,
        ← ih, ← hp]
      exact (TopCat.singularCup_naturality j ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * i) 2 (2 * (i + 1)) (by omega)
        ((singularCohomologyCupPower Z c).1 i) c).symm
  refine ⟨(singularCohomologyCupPower Z c).1 d, ?_⟩
  change pull (2 * d) _ ≠ 0
  rw [hpow]
  have hp' : p = rationalToComplexCohomology Y 2
      (show Y.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
        rationalAlgebraicLineBundleFirstChernClass D hsep M) := by
    rw [rationalFirstChern_eq_of_constantDimension D d hsep M]
    exact (Stack.rationalToComplexCohomology_integralCoefficientMap' Y 2 _).symm
  rw [hp']
  rcases d with _ | _ | k
  · exact Stack.cupPower_zero_ne_zero D 0 rfl hsep M
  · rw [Stack.cupPower_one_eq]
    exact Stack.c1_ne_zero_of_curve_ample D hsep M hM
  · exact Stack.cupPower_ne_zero_of_dim_ge_two D (k + 2) (by omega) hsep M hM

end HodgeAtoms

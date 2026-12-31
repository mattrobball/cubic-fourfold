module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_lift_line
import HodgeAtoms.Nodes.def.iritani.ordinary_lefschetz
import HodgeAtoms.Nodes.def.iritani.curve_cup
import StacksFrontier.AlgebraicGeometry.FunctorsAndMorphisms.IntegralTransformQcoh.DiagonalSurjection
import HodgeAtoms.Nodes.def.algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.lefschetz_complex_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.top_pairing_nonzero

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The hard Lefschetz class of an ample bundle lifts to a degree-two Borel
class. The exponential-sequence convention introduces a minus sign. -/
theorem exists_borel_lefschetz_class (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (haction : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) [SmoothOfRelativeDimension n Y.over.hom] :
    let Z := ComplexPoint Y.over
    ∃ a : borelRingFamily Z 2,
      let l := borelGlobalRes Z (DirectSum.of (borelRingFamily Z) 2 a)
      ∀ j : ℕ, (j : ℤ) ≤ n → ∀ x : OrdinaryCohomologyRing Z ℂ,
        (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) + j → x i = 0) →
        ∃! y : OrdinaryCohomologyRing Z ℂ,
          (∀ i : ℕ, (i : ℤ) ≠ (n : ℤ) - j → y i = 0) ∧ l ^ j * y = x := by
  intro Z
  let X := TopCat.of Z
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  have : Smooth (Y.scheme ↘ S) := Y.smooth
  have : SmoothOfRelativeDimension n (Over.mk (Y.scheme ↘ S)).hom :=
    inferInstanceAs (SmoothOfRelativeDimension n Y.over.hom)
  have : IsGrothendieckProjective (Y.scheme ↘ S) := projectiveToGrothendieckProjective Y.structureMap
  have : IsProper Y.over.hom := IsGrothendieckProjective.isProper (Y.scheme ↘ S)
  have : T2Space (ComplexPoint Y.over) := separated_analytic_points_t2 Y.over
  have : CompactSpace (ComplexPoint Y.over) := proper_analytic_points_compact Y.over
  have : SecondCountableTopology (ComplexPoint Y.over) :=
    generalAnalyticLineBundle_finite_type_second_countable Y.over
  obtain ⟨A, ha⟩ := Stack.exists_ample_invertibleSheaf_of_smooth_projective Y.over n
  obtain ⟨a, hres⟩ := exists_borel_lift_line Y haction A
  let w : X.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 := (integralCoefficientMap X 2).hom ((cochainModelComparison ℤ X 2).hom
    (algebraicLineBundleFirstChernClass Y.over n A))
  have hw : borelStageRes Z 2 2 (-a) = rationalToComplexCohomology X 2 w := by
    refine (map_neg (borelStageRes Z 2 2) a).trans ?_
    refine (congrArg Neg.neg hres).trans ?_
    exact ((Stack.rationalToComplexCohomology_integralCoefficientMap' X 2
      (algebraicLineBundleFirstChernClass Y.over n A)).trans
      (complexIntegralClass_algebraicLineBundleFirstChernClass Y.over n A)).symm
  refine ⟨-a, ?_⟩
  dsimp only
  rw [borelGlobalRes_of, hw]
  apply ordinaryLefschetz_of_singularCup Z n (rationalToComplexCohomology X 2 w)
  intro j hj0 hj
  by_cases hn : 2 ≤ n
  case neg =>
    obtain rfl : n = 1 := by omega
    obtain rfl : j = 1 := by omega
    have : IsLocallyNoetherian Y.over.left :=
      (AlgebraicGeometry.isNoetherian_of_isProjective Y.over).toIsLocallyNoetherian
    have : LocallyOfFiniteType (Y.over.left ↘ S) :=
      inferInstanceAs (LocallyOfFiniteType Y.over.hom)
    have hsep := Stacks.AlgebraicGeometry.isSeparated_of_isSeparated_hom ℂ Y.over
    have hne := Stack.c1_ne_zero_of_curve_ample Y.over hsep A ha
    rw [rationalFirstChern_eq_of_constantDimension Y.over 1 hsep A] at hne
    rw [Stack.cupPower_one_eq]
    exact curveCup_bijective_of_ne_zero Y (rationalToComplexCohomology X 2 w) hne
  have hb := hardLefschetzAllDegrees Y.scheme n hn A ha (j : ℤ) (by omega) (by omega)
  have hc := complexSingularCup_bijective_of_rational X
    (finiteDimensional_singularHomology_smoothProjectiveComplexPoint Y.over)
    (2 * j) (n - j) (n + j) (by omega) ((singularCohomologyCupPower X w).1 j) hb
  have hp : rationalToComplexCohomology X (2 * j) ((singularCohomologyCupPower X w).1 j) =
      (singularCohomologyCupPower X (rationalToComplexCohomology X 2 w)).1 j := by
    rw [rationalToComplexCohomology_apply, rationalToComplexCohomology_apply]
    exact coefficient_cup_power X w j
  rw [hp] at hc
  exact hc

end HodgeAtoms

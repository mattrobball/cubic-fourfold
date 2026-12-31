module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
public import SymplecticGeometry.Topology.VectorBundle.Complex.ChernClass.ProjectiveSpace
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.ulift_comparison
import HodgeAtoms.Nodes.«def».thom_class.ulift_integral_cohomology_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.rational_projectivization_euler_cap
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_fundamental_coefficient_transport
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.point_integral.projective_zero_unit_integral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serre_one_chern_pairing.integral_kronecker_rational_coefficients
import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
import TauCeti.AlgebraicTopology.Cohomology.Cup.Pairing
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory MonoidalCategory

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace
attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instCompactSpace
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- If capping `α` with `x` gives the push-forward of a degree-zero class `y`, then `α` takes on `x`
the value of the unit class on `y`. -/
private theorem kronecker_of_cap_eq_pushforward {U V : TopCat.{0}} (j : U ⟶ V)
    (α : V.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
    (x : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 2).obj (ModuleCat.of ℚ ℚ)).obj V)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj U)
    (h : (V.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom 2 0 2 rfl α).hom x =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).map j).hom y) :
    (V.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2 α).hom x =
      (U.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (U.singularCohomologyZeroOne (k := ℚ))).hom y := by
  have hK := TopCat.singularCap_comp_singularKronecker V ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv
    2 0 2 rfl α (V.singularCohomologyZeroOne (k := ℚ))
  have hCup := TopCat.singularCup_singularCohomologyZeroOne_right V rfl α
  have hN := TopCat.singularKronecker_naturality (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
    j ℚ 0 (V.singularCohomologyZeroOne (k := ℚ))
  have hU := TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℚ) j
  refine (congrArg (fun b => (V.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) ℚ 2 b).hom x) hCup).symm.trans ?_
  refine (congrArg (fun m => m.hom x) hK).symm.trans ?_
  refine (congrArg (V.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
    (V.singularCohomologyZeroOne (k := ℚ))).hom h).trans ?_
  refine (congrArg (fun m => m.hom y) hN).symm.trans ?_
  exact congrArg (fun b => (U.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) ℚ 0 b).hom y) hU

/-- The unit class pulled back along a map has the same value as on the push-forward. -/
private theorem kronecker_unit_pushforward {U V : TopCat.{0}} (j : U ⟶ V)
    (y : ((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).obj U) :
    (U.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (U.singularCohomologyZeroOne (k := ℚ))).hom y =
      (V.singularKronecker (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 0
        (V.singularCohomologyZeroOne (k := ℚ))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℚ) 0).obj (ModuleCat.of ℚ ℚ)).map j).hom y) := by
  have hN := TopCat.singularKronecker_naturality (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ)
    j ℚ 0 (V.singularCohomologyZeroOne (k := ℚ))
  have hU := TauCeti.singularCohomologyMap_singularCohomologyZeroOne (k := ℚ) j
  exact (congrArg (fun b => (U.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) ℚ 0 b).hom y) hU).symm.trans (congrArg (fun m => m.hom y) hN)

/-- The hyperplane class of the projective line takes the value one on the fundamental class of its
complex orientation. -/
theorem hyperplaneClass_projectiveComplexFundamentalClass :
    (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))).integralKronecker 2
      (Projectivization.hyperplaneClass (Fin 2 → ℂ))
      ((TauCeti.uliftIntHomologyIso (TopCat.of (Projectivization ℂ (Fin 2 → ℂ))) 2).hom
        (projectiveComplexFundamentalClass 1)) = 1 := by
  let X := TopCat.of (Projectivization ℂ (Fin 2 → ℂ))
  let α := X.integralCohomologyEquiv 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ))
  have hα : α = ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℤ X).1).hom
        _ :=
    (congrArg (X.integralCohomologyEquiv 2)
      (Projectivization.complexEulerClass_twistCore_one (n := 1))).symm.trans
      (uliftIntegralCohomologyIso_eq_cochainULiftIso X 2 _)
  have hRat := integralKronecker_rationalCoefficients X 2 α (projectiveComplexFundamentalClass 1)
  have hcoef := (congrArg (integralCoefficientMap X 2).hom hα).trans (integralCoefficientMap_ulift 2 _)
  have hcap := kronecker_of_cap_eq_pushforward _ _ _ _ (projectiveHyperplaneRationalEulerCap 0)
  have hpt := projective_zero_unit_integral
  have htr := projectiveFundamentalCoefficientTransport 0
  apply Int.cast_injective (α := ℚ)
  refine Eq.trans ?_ (Int.cast_one (R := ℚ)).symm
  have hint := TopCat.integralKronecker_apply X 2 (Projectivization.hyperplaneClass (Fin 2 → ℂ))
    ((TauCeti.uliftIntHomologyIso X 2).hom (projectiveComplexFundamentalClass 1))
  rw [TopCat.singularKronecker_instLinear (ModuleCat.of ℤ ℤ) X 2] at hint
  refine (congrArg (Int.cast (R := ℚ)) hint).trans (Eq.trans ?_ (hRat.trans ?_))
  · rfl
  refine (congrArg (fun b => (X.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) ℚ 2 b).hom _) hcoef).trans ?_
  refine hcap.trans ?_
  refine (kronecker_unit_pushforward _ _).trans ((congrArg _ htr).trans ?_)
  exact (congrArg (fun b => (TopCat.singularKronecker (R := ModuleCat.of ℚ ℚ)
    (M := ModuleCat.of ℚ ℚ) _ ℚ 0 b).hom _) (TopCat.singularCohomologyZeroOne_def _)).trans hpt

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Image of an algebraic first Chern class under the rational and complex coefficient maps.
This is an abbreviation, not a new construction: the de Rham normalization goal writes the
same composite inline, and the abbreviation is transparent so the two match. -/
@[blueprint "complex_coefficient_image"]
noncomputable abbrev complexCoefficientImage
    (Y : Over (Spec (CommRingCat.of ℂ))) (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
  ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
        (ComplexShape.up ℕ) 2).mapIso
      (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint Y))).1).inv ≫
    (rationalToComplexBettiCoefficients (TopCat.of (ComplexPoint Y))).1.2.1 2 ≫
    (ModuleCat.restrictScalars.{0} (algebraMap ℚ ℂ)).map
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℂ)
        (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℂ (TopCat.of (ComplexPoint Y))).1).hom).hom
    ((integralCoefficientMap (TopCat.of (ComplexPoint Y)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y)) 2).hom
        (algebraicLineBundleFirstChernClass Y d L))) :
    (TopCat.of (ComplexPoint Y)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)

end HodgeAtoms

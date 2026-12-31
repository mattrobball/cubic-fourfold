module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

/-- The numerical pairing with the complex image of the exponential-sequence first Chern class of
an invertible sheaf `L` is the degree of `L` on a numerical curve class. -/
theorem numericalPairing_complexIntegral_chern
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    (N d : ℕ) [SmoothOfRelativeDimension N Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (y : oneCycleGroup Y.left ⧸
      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left, (oneCyclePairing Y.hom M).ker)) :
    Classical.choose (numericalPairing Y N).2
        (complexIntegralClass (TopCat.of (ComplexPoint Y)) 2
          (algebraicLineBundleFirstChernClass Y d L)) y =
      (degreeOnNumericalQuotient Y.hom L y : ℂ) := by
  have hSm : Smooth Y.hom := SmoothOfRelativeDimension.smooth N Y.hom
  have hSep : Scheme.IsSeparated Y.left := ⟨by
    have h_eq : Limits.terminal.from Y.left =
        Y.hom ≫ Limits.terminal.from (Spec (.of ℂ)) := Subsingleton.elim _ _
    rw [h_eq]
    infer_instance⟩
  have hspec := (Classical.choose_spec (numericalPairing Y N).2).2.1 L
  have hc : complexIntegralClass (TopCat.of (ComplexPoint Y)) 2
        (algebraicLineBundleFirstChernClass Y d L) =
      rationalToComplexCohomology (TopCat.of (ComplexPoint Y)) 2
        (show (TopCat.of (ComplexPoint Y)).singularCohomology
            (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 from
          rationalAlgebraicLineBundleFirstChernClass Y hSep L) := by
    rw [rationalFirstChern_eq_of_constantDimension Y d hSep L]
    erw [complexIntegralClass_eq, rationalToComplexCohomology_apply]
  rw [hc]
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    exact hspec z

/-- The numerical pairing with the raw complex first Chern class of an invertible sheaf `L` is
minus the degree of `L`. -/
theorem numericalPairing_complexFirstChern
    (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [IsLocallyNoetherian Y.left] [IsProjective Y.hom]
    [LocallyOfFiniteType (Y.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    [CompactSpace (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (y : oneCycleGroup Y.left ⧸
      (⨅ M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left, (oneCyclePairing Y.hom M).ker)) :
    Classical.choose (numericalPairing Y N).2 (-algebraicLineBundleComplexFirstChern Y L) y =
      (degreeOnNumericalQuotient Y.hom L y : ℂ) := by
  rw [← complexIntegralClass_algebraicLineBundleFirstChernClass Y N L]
  exact numericalPairing_complexIntegral_chern Y N N L y

end HodgeAtoms

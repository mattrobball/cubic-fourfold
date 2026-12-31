module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_cup_degree.intersection_cup_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped TensorProduct
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open TauCeti.AlgebraicGeometry.Chow

/-- The numerical divisor pairing in the admissible substitution evaluates a
rational class against any representative through the mixed Kronecker pairing. -/
theorem admissibleDivisorPairing_eq_mixed
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (ξ : (TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2) (u : oneCycleGroup X.left) :
    let T := TopCat.of (ComplexPoint X)
    let divisorClass :=
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ T).1 2).hom.hom
        ((complexCoefficients (ComplexPoint X) 2).1.1
          ((HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ T).1 2).inv.hom ξ))
    let degree := oneCyclePairing X.hom
    let K := ⨅ L, (degree L).ker
    let mk := QuotientAddGroup.mk' K
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    (numericalPairing X N).2.choose divisorClass (mk u) =
      mixedKroneckerPairing ℂ T 2 (rationalToComplexCohomology T 2 ξ) (cl u) := by
  intro T divisorClass degree K mk chow rationalize cl
  haveI : Smooth X.hom := AlgebraicGeometry.SmoothOfRelativeDimension.smooth N X.hom
  haveI : IsProper X.hom := AlgebraicGeometry.IsProjective.isProper
  refine ((numericalPairing X N).2.choose_spec.1 divisorClass u).trans ?_
  have hξ := complexCoefficients_actualIso_eq_rationalToComplex X 2 ξ
  rw [actualComplexPointSingularCohomologyULiftIso_eq_mapIso X ℂ 2,
    actualComplexPointSingularCohomologyULiftIso_eq_mapIso X ℚ 2] at hξ
  exact congrArg (fun a => mixedKroneckerPairing ℂ T 2 a (cl u)) hξ

end HodgeAtoms

module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational_curve_step.resolution_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational_curve_step.resolution_pairing
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Data.Finsupp.Interval
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup curveEquivalence)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- Curve step: the rational pairing equals the degree pairing on each curve basis element. -/
@[blueprint "degree_rational_curve_step"]
theorem degreeRationalCurveStep
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [CompactSpace X.left]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let T := TopCat.of (ComplexPoint X)
    let degree := oneCyclePairing X.hom
    let chow := (cycleClass (X := X.left) (k := 1)).comp
      (AddSubgroup.inclusion (show oneCycleGroup X.left ≤ cyclesOfDimension X.left 1 from
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)))
    let rationalize := (TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
    let cl : oneCycleGroup X.left →+ Singular.Homology ℚ T 2 :=
      (projectiveCycleClass X 1).toAddMonoidHom.comp (rationalize.comp chow)
    let c₁Q := fun L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left =>
      (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom (algebraicLineBundleFirstChernClass X N L))
    (∀ (x : {y : X.left // Order.height y = 1}) (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left),
      let e := (curveEquivalence X.left).symm (Finsupp.single x 1)
      mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl e) = (degree L e : ℚ)) := by
  classical
  intro T degree chow rationalize cl c₁Q x L
  obtain ⟨C, hCCurve, hCInt, hCLoc, hCProjective, hCNoetherian, hCDim,
    i, hClosed, hGeneric, Y, hYInt, hYLoc, hYSmooth, hYProjective,
    hYConnected, hYT2, hYSecondCountable, r, hRProjective, hBir,
    hClass, hDegree⟩ := degreeRationalCurveStepResolutionData X x L
  letI : C.left.IsCurveOver ℂ := hCCurve
  letI : IsClosedImmersion i.left := hClosed
  letI : AlgebraicGeometry.IsIntegral Y.left := hYInt
  letI : IsLocallyNoetherian Y.left := hYLoc
  letI : SmoothOfRelativeDimension 1 Y.hom := hYSmooth
  letI : IsProjective Y.hom := hYProjective
  letI : ConnectedSpace Y.left := hYConnected
  letI : T2Space (ComplexPoint Y) := hYT2
  letI : SecondCountableTopology (ComplexPoint Y) := hYSecondCountable
  letI : IsProjective r.left := hRProjective
  letI : Scheme.BirationalOver r.left (𝟙 C.left) := hBir
  letI : Smooth X.hom := SmoothOfRelativeDimension.smooth N X.hom
  letI : QuasiCompact X.hom := inferInstance
  have hXSeparated : Scheme.IsSeparated X.left := by
    rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from X.hom]
    infer_instance
  have hC1 : c₁Q L =
      HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X hXSeparated L := by
    dsimp only [c₁Q]
    exact (HodgeAtoms.rationalFirstChern_eq_of_constantDimension X N hXSeparated L).symm
  have hPair := degreeRationalCurveStepResolutionPairing X N Y hYInt hYSmooth
    hYProjective hYConnected hYT2 hYSecondCountable (r ≫ i) L
  calc
    mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl ((curveEquivalence X.left).symm (Finsupp.single x 1))) =
        mixedKroneckerPairing ℚ T 2 (c₁Q L)
          (Singular.homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap (r ≫ i)))
            (HodgeAtoms.rationalFundamentalClass 1 Y)) := by rw [hClass]
    _ = mixedKroneckerPairing ℚ T 2
        (HodgeAtoms.rationalAlgebraicLineBundleFirstChernClass X hXSeparated L)
        (Singular.homologyMap ℚ 2 (TopCat.ofHom (Point.continuousMap (r ≫ i)))
          (HodgeAtoms.rationalFundamentalClass 1 Y)) := by
      rw [hC1]
    _ = (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
        (r.left ≫ i.left)).obj L).eulerDegree ℂ : ℚ) := hPair
    _ = (degree L ((curveEquivalence X.left).symm (Finsupp.single x 1)) : ℚ) := hDegree.symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

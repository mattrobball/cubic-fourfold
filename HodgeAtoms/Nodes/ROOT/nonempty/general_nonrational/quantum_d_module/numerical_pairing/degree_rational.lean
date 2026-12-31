module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational_additive_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational_curve_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.RingTheory.LocalRing.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open scoped TensorProduct

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open gw_invariants.numerical_curve_classes.stable_map_image_cycle (imageCycle)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

/-- Rational Chern pairing equals the degree pairing on integral one-cycles. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational"]
theorem numericalPairingDegreeRational
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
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
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf X.left)
      (Z : oneCycleGroup X.left),
      mixedKroneckerPairing ℚ T 2 (c₁Q L) (cl Z) = (degree L Z : ℚ)) := by
  haveI : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have hCurve := degreeRationalCurveStep X N
  have hAdd := degreeRationalAdditiveStep X N
  exact hAdd hCurve

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

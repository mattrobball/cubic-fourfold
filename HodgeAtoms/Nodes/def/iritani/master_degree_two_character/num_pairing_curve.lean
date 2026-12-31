module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.smooth_curve_image_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import TauCeti.AlgebraicTopology.Cohomology.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits AlgebraicTopology AlgebraicTopology.Singular
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped TensorProduct MonObj Manifold ContDiff
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- For a smooth projective complex variety `Y` and a curve `f : C → Y`, the numerical pairing of
a degree-two class with the numerical class of `f` is the Kronecker pairing with the complexified
pushforward of the integral fundamental class of `C`. -/
theorem masterNumPair_curve
    (Y : SmoothProjectiveComplexVariety)
    (C : Over S)
    [ConnectedSpace C.left] [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [AlgebraicGeometry.IsNoetherian C.left]
    (f : C ⟶ Y.over)
    (c : Homology ℤ (TopCat.of (ComplexPoint C)) 2)
    (hc : ∀ (x : ComplexPoint C) (φ₀ : OpenPartialHomeomorph (ComplexPoint C) (Fin 1 → ℂ)),
      φ₀ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin 1 → ℂ) ω (ComplexPoint C) →
      ∀ hx : x ∈ φ₀.source,
        (relativeHomologyProjection ℤ (pointComplementPair x) 2).hom c =
          chartLocalClass 1 φ₀ x hx)
    (ξ : (TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 ξ
      (numericalCurveClassOfMap Y.structureMap f.left) =
    (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.of (ComplexPoint Y.over)) ℂ 2 ξ).hom
      (integralToComplexHomology (ComplexPoint Y.over) 2
        ((((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
          (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom (Point.continuousMap f))).hom c)) := by
  classical
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  obtain ⟨hpair, _⟩ := (Classical.choose_spec
    (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2)
  rw [numericalCurveClassOfMap_mk Y.structureMap f.left]
  refine (hpair ξ (stable_map_image_cycle.imageCycle f.left)).trans ?_
  rw [smoothCurveImageCycleClass Y.over C f c hc]
  rw [mixedKroneckerPairing_apply]
  rw [rationalToKHomology_comp_general (TopCat.of (ComplexPoint Y.over)) 2]
  have hnat := IntegralKronecker.homologyComparison_naturality 2
    (TopCat.ofHom (Point.continuousMap f))
    ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)
  rw [hnat, AddEquiv.apply_symm_apply]
  rw [integralToComplexHomology_eq (ComplexPoint Y.over) 2]
  rfl

end HodgeAtoms

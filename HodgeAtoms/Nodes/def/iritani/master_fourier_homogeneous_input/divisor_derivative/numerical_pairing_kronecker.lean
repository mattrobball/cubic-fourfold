module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.smooth_curve_image_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open AlgebraicTopology Singular
open scoped BigOperators TensorProduct
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (numericalCurveClassOfMap numericalCurveClassOfMap_mk)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
  (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
  (oneCycleGroup)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle
  (imageCycle)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

/-- For a smooth projective complex variety `Y` and a complex class `δ` in the second singular
cohomology of its complex points, the chosen numerical pairing of `δ` with an effective
numerical curve class is the complex Kronecker pairing of `δ` with the complexification of
the homological class of any effective integral homology representative of the class.
The proof reduces to the generators (images of smooth projective curves), where the
numerical pairing is the mixed Kronecker pairing with the rational cycle class of the
image cycle, and both sides are additive in the homology class. -/
theorem numericalPairing_projectiveEffectiveCurveHomology
    (Y : SmoothProjectiveComplexVariety)
    (δ : (TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (q : ↥(projectiveEffectiveCurveHomology Y.over)) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 δ
      (integralToNumericalCurveClass Y.over q) =
      (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom
        (integralToComplexHomology (ComplexPoint Y.over) 2
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 q.1)) := by
  classical
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom := inferInstance
  letI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have I : ∀ (x : IntegralSingularHomology 2 (ComplexPoint Y.over))
      (hx : x ∈ AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y.over β}),
      Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 δ
        (integralToNumericalCurveClass Y.over ⟨x, by
          rw [projectiveEffectiveCurveHomology_def]
          exact hx⟩) =
        (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom
          (integralToComplexHomology (ComplexPoint Y.over) 2
            (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2 x)) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨C, hConnected, hSmooth, hProjective, f, c, hc, rfl⟩ :=
        isOrientedProjectiveCurveImage_iff.mp hx
      haveI : ConnectedSpace C.left := hConnected
      haveI : SmoothOfRelativeDimension 1 C.hom := hSmooth
      haveI : IsProjective C.hom := hProjective
      haveI : AlgebraicGeometry.IsNoetherian C.left :=
        TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType C.hom
      have hnum := Classical.choose_spec (numericalPairing Y.over
        (TopologicalSpace.dim Y.over.left)).2
      have hqeff : integralToNumericalCurveClass Y.over
          ⟨IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
              ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c),
            isOrientedProjectiveCurveImage_mem
              (isOrientedProjectiveCurveImage_mk Y.over C hConnected hSmooth hProjective f c hc)⟩ =
          numericalCurveClassOfMap Y.over.hom f.left :=
        integralToNumericalCurveClass_apply_generator Y.over C f c hc
      have hcl := smoothCurveImageCycleClass Y.over C f c hc
      have hincl : oneCycleGroup Y.over.left ≤ cyclesOfDimension Y.over.left 1 :=
        fun _ hZ => mem_cyclesOfDimension_iff.mpr
          (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩)
      rw [hqeff]
      calc Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 δ
            (numericalCurveClassOfMap Y.over.hom f.left)
          = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) 2 δ
              ((projectiveCycleClass Y.over 1).toAddMonoidHom
                ((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom
                  ((cycleClass (X := Y.over.left) (k := 1)).comp
                    (AddSubgroup.inclusion hincl) (imageCycle f.left)))) := by
              rw [numericalCurveClassOfMap_mk]
              exact hnum.1 δ (imageCycle f.left)
        _ = mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) 2 δ
              ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
                (TopCat.of (ComplexPoint Y.over)) 2
                (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
                  (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
                    ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)))) :=
              congrArg (mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint Y.over)) 2 δ) hcl
        _ = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom
              (((generalChainCoefficientChange.1 (Int.castRingHom ℂ)).2.2.2.1
                (TopCat.of (ComplexPoint Y.over)) 2)
                (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
                  (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
                    ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)))) := by
              rw [mixedKroneckerPairing_apply, rationalToKHomology_comp_general]
        _ = (TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
              (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom
              (integralToComplexHomology (ComplexPoint Y.over) 2
                (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2
                  (IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f))
                    ((IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint C)) 2).symm c)))) := by
              rw [← integralToComplexHomology_eq]
    | zero =>
      have h0mem : (0 : IntegralSingularHomology 2 (ComplexPoint Y.over)) ∈
          AddSubmonoid.closure {β | IsOrientedProjectiveCurveImage Y.over β} :=
        AddSubmonoid.zero_mem _
      have h0 : (⟨0, by rw [projectiveEffectiveCurveHomology_def]; exact h0mem⟩ :
          ↥(projectiveEffectiveCurveHomology Y.over)) = 0 := Subtype.ext rfl
      rw [h0]
      rw [map_zero (integralToNumericalCurveClass Y.over)]
      rw [map_zero (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 δ)]
      rw [map_zero (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2)]
      rw [map_zero (integralToComplexHomology (ComplexPoint Y.over) 2)]
      rw [map_zero ((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom)]
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ projectiveEffectiveCurveHomology Y.over := by
        rw [projectiveEffectiveCurveHomology_def]; exact hx
      have hy' : y ∈ projectiveEffectiveCurveHomology Y.over := by
        rw [projectiveEffectiveCurveHomology_def]; exact hy
      have hadd : ∀ p : x + y ∈ projectiveEffectiveCurveHomology Y.over,
          (⟨x + y, p⟩ : ↥(projectiveEffectiveCurveHomology Y.over)) =
            ⟨x, hx'⟩ + ⟨y, hy'⟩ :=
        fun p => Subtype.ext rfl
      rw [hadd]
      rw [map_add (integralToNumericalCurveClass Y.over)]
      rw [map_add (Classical.choose (numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2 δ)]
      rw [map_add (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint Y.over)) 2)]
      rw [map_add (integralToComplexHomology (ComplexPoint Y.over) 2)]
      rw [map_add ((TopCat.singularKronecker (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.of (ComplexPoint Y.over)) ℂ 2 δ).hom)]
      exact congrArg₂ (· + ·) ihx ihy
  obtain ⟨v, hv⟩ := q
  rw [projectiveEffectiveCurveHomology_def] at hv
  exact I v hv

end HodgeAtoms

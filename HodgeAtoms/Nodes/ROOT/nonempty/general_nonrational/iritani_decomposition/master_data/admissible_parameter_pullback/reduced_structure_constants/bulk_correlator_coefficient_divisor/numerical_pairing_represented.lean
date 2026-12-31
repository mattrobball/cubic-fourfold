module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_to_complex_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_change_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing_apply.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped DirectSum

namespace HodgeAtoms

/-- For a represented stable-map class, the numerical pairing equals the singular Kronecker
pairing of the complexified integral homology class. -/
theorem numericalPairing_represented_singularKronecker
    (X : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left]
    [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (d : Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses X.hom)
    (δ : ↥((TopCat.of (ComplexPoint X)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2))
    (β : Singular.IntegralSingularHomology 2 (ComplexPoint X))
    (hβ : β ∈ representedStableMapHomologyClasses X d) :
    ((TopCat.of (ComplexPoint X)).singularKronecker
        (R := ModuleCat.of ℂ ℂ) (M := ModuleCat.of ℂ ℂ) ℂ 2 δ).hom
      (integralToComplexHomology (ComplexPoint X) 2
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2 β)) =
    ((numericalPairing X N).2.choose) δ d.1 := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let T := TopCat.of (ComplexPoint X)
  obtain ⟨n, F, hF⟩ := hβ
  obtain ⟨_, _, hp3⟩ := (numericalPairing X N).2.choose_spec
  let G := F.toStableMap.obj.of.obj
  letI : TauCeti.AlgebraicGeometry.PrestableFamily G.curve.toBase :=
    G.curve.prestableFamily
  letI : AlgebraicGeometry.IsNoetherian G.curve.total :=
    { toIsLocallyNoetherian :=
        @LocallyOfFiniteType.isLocallyNoetherian _ _ G.curve.toBase
          inferInstance
          (inferInstanceAs (IsLocallyNoetherian (Spec (.of ℂ))))
      toCompactSpace :=
        @QuasiCompact.compactSpace_of_compactSpace _ _ G.curve.toBase
          inferInstance
          (inferInstanceAs (CompactSpace (Spec (.of ℂ)))) }
  have hclass : QuotientAddGroup.mk (markedMapPointImageCycle X.hom F.toStableMap.obj) =
      Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
        X.hom (G.map ≫ CategoryTheory.Limits.pullback.fst X.hom (𝟙 (Spec (.of ℂ)))) := by
    rw [Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk]
    rfl
  have hpairval : ((numericalPairing X N).2.choose) δ d.1 =
      mixedKroneckerPairing ℂ T 2 δ
        ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T 2
          (IntegralKronecker.homologyComparison T 2 β)) := by
    rw [← hF, hclass]
    exact hp3 F δ
  rw [hpairval, mixedKroneckerPairing_apply]
  have hcomp := rationalToKHomology_comp_general (TopCat.of (ComplexPoint X)) 2
    (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint X)) 2 β)
  dsimp only [T, integralToComplexHomology]
  rw [← hcomp]

end HodgeAtoms

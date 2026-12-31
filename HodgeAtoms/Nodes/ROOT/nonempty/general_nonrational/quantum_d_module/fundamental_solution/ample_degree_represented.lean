module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.stable_map_cycle_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.degree_rational
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class
public import HodgeAtoms.Nodes.def.iritani.effective_curve_energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.mixedKroneckerPairing.api
import HodgeAtoms.Nodes.«def».ample_numerical_divisor_class.api

public section

open CategoryTheory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing (oneCyclePairing)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group (oneCycleGroup)
open TauCeti.AlgebraicGeometry.Chow (cyclesOfDimension cycleClass mem_cyclesOfDimension_iff mem_pointsOfDimension)
open scoped BigOperators Classical

namespace HodgeAtoms

/-- For an ample invertible sheaf `A` on a smooth projective complex variety `Y`, the
rational Kronecker pairing of `c₁(A)` (read in `H²(Y(C); Q)`) with the rational image of any
integral homology class `β` represented by a genus-zero stable map of numerical class `d`
equals `degreeOnNumericalQuotient Y.structureMap A d.1` as an integer, viewed in `Q`. -/
theorem ampleDegree_represented (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (_hA : IsAmple Y.scheme A)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d) :
    ((TopCat.of (ComplexPoint Y.over)).singularKronecker
      (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left) A)))).hom
      ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y.over)) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint Y.over)) 2 β)) =
      (degreeOnNumericalQuotient Y.structureMap A d.1 : ℚ) := by
  classical
  letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  letI : LocallyOfFiniteType (CategoryTheory.Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  obtain ⟨n, F, hF⟩ := hβ
  have hcl :
      ((projectiveCycleClass Y.over 1).toAddMonoidHom.comp
        (((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom).comp
          ((cycleClass (X := Y.scheme) (k := 1)).comp
            (AddSubgroup.inclusion
              (show oneCycleGroup Y.scheme ≤ cyclesOfDimension Y.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))))
        (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) =
      (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y.over)) 2
        (HodgeAtoms.IntegralKronecker.homologyComparison
          (TopCat.of (ComplexPoint Y.over)) 2 β) :=
    numericalPairingStableMapCycleClass Y.over (TopologicalSpace.dim Y.over.left) F
  have hnd : mixedKroneckerPairing ℚ (TopCat.of (ComplexPoint Y.over)) 2
      ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
        ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
          (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left) A)))
      (((projectiveCycleClass Y.over 1).toAddMonoidHom.comp
        (((TensorProduct.mk ℤ ℚ _ 1).toAddMonoidHom).comp
          ((cycleClass (X := Y.scheme) (k := 1)).comp
            (AddSubgroup.inclusion
              (show oneCycleGroup Y.scheme ≤ cyclesOfDimension Y.scheme 1 from
                fun _ hZ => mem_cyclesOfDimension_iff.mpr
                  (fun x hx => mem_pointsOfDimension.mpr ⟨1, hZ x hx, rfl⟩))))))
        (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)) =
      ((oneCyclePairing Y.structureMap A
        (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) : ℤ) : ℚ) :=
    numericalPairingDegreeRational Y.over (TopologicalSpace.dim Y.over.left) A
      (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)
  rw [hcl] at hnd
  have hkron := mixedKroneckerPairing_rat_apply (TopCat.of (ComplexPoint Y.over)) 2
    ((integralCoefficientMap (TopCat.of (ComplexPoint Y.over)) 2).hom
      ((cochainModelComparison ℤ (TopCat.of (ComplexPoint Y.over)) 2).hom
        (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.over.left) A)))
    ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
      (TopCat.of (ComplexPoint Y.over)) 2
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint Y.over)) 2 β))
  rw [← hkron, hnd]
  have h2 := degreeOnNumericalQuotient_mk Y.structureMap A
    (markedMapPointImageCycle Y.over.hom F.toStableMap.obj)
  have h3 : QuotientAddGroup.mk'
      (⨅ B : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme,
        (oneCyclePairing Y.structureMap B).ker)
      (markedMapPointImageCycle Y.over.hom F.toStableMap.obj) = d.1 :=
    hF
  rw [h3] at h2
  rw [← h2]

/-- For an ample invertible sheaf `A` on `Y`, `degreeOnNumericalQuotient Y.structureMap A`
is nonzero on every nonzero effective numerical curve class. -/
theorem degreeOnNumericalQuotient_ne_zero (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0) :
    degreeOnNumericalQuotient Y.structureMap A d.1 ≠ 0 := by
  intro h0
  have hpos : 0 < ((ampleCurveEnergy Y.structureMap
      { count := 1, count_pos := Nat.one_pos, lineBundle := fun _ => A,
        lineBundle_ample := fun _ => hA, coefficient := fun _ => 1,
        coefficient_pos := fun _ => zero_lt_one }).comp
      (effectiveNumericalCurveClasses Y.structureMap).subtype) d :=
    effectiveCurveEnergy_pos Y _ d hd
  rw [AddMonoidHom.comp_apply] at hpos
  have hsub : (effectiveNumericalCurveClasses Y.structureMap).subtype d = d.1 := rfl
  rw [hsub] at hpos
  have h1 := NumericalDivisorClass.curvePairing_mk_eq_ampleCurveEnergy Y.structureMap A hA d.1
  rw [NumericalDivisorClass.curvePairing_mk, h0, Int.cast_zero] at h1
  rw [← h1] at hpos
  exact lt_irrefl (0 : ℝ) hpos

/-- For an ample invertible sheaf on `Y` and a nonzero effective numerical curve class `d`,
every integral homology class `β` represented by a genus-zero stable map of numerical
class `d` is nonzero. -/
theorem representedStableMapHomologyClasses_ne_zero (Y : SmoothProjectiveComplexVariety)
    (A : InvertibleSheaf Y.scheme) (hA : IsAmple Y.scheme A)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [T2Space (ComplexPoint Y.over)] [SecondCountableTopology (ComplexPoint Y.over)]
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∈ representedStableMapHomologyClasses Y.over d) :
    β ≠ 0 := by
  intro hβ0
  have h1 := ampleDegree_represented Y A hA d β hβ
  rw [hβ0] at h1
  have hβQ0 : (generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
      (TopCat.of (ComplexPoint Y.over)) 2
      (HodgeAtoms.IntegralKronecker.homologyComparison
        (TopCat.of (ComplexPoint Y.over)) 2 0) = 0 := by
    rw [map_zero]
    exact map_zero _
  rw [hβQ0, map_zero] at h1
  exact degreeOnNumericalQuotient_ne_zero Y A hA d hd (by exact_mod_cast h1.symm)

end HodgeAtoms

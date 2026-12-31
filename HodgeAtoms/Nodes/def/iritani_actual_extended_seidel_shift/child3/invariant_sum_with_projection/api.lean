module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.projected_multiple

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_component_sums
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)))

attribute [local instance high] SubMulAction.mulAction

/-- Normalize a representative and degenerate each component before taking its Borel image,
assuming every single rational curve can be degenerated to an invariant curve. -/
theorem seidelSection_invariant_sum_with_projection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    {E : SeidelVariety k Y} {ε : effectiveNumericalCurveClasses E.variety.structureMap}
    {sec : EquivariantNumericalCurveGroup Y.over}
    (hlim : ∀ u : Pline ⟶ E.variety.over,
      letI := E.pointsAction
      stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap u) ∈
        AddSubmonoid.closure {a | ∃ f : Pline ⟶ E.variety.over,
          (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
            ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x) ∧
          a = stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)})
    (h : E.IsSectionClass ε sec) :
    letI := E.pointsAction
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint Y.over) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    ∃ (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val),
    ∃ c ∈ AddSubmonoid.closure {a | ∃ f : Pline ⟶ E.variety.over,
      (∀ (t : Bool → ℂˣ) (x : ComplexPoint Pline),
        ∃ y : ComplexPoint Pline, Point.continuousMap f y = t • Point.continuousMap f x) ∧
      a = stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)},
    ∃ hc : homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c) ∈
        borelGeneratedCurveSubgroup Y.over,
      (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup Y.over) = sec ∧
      ∀ f : Pline ⟶ E.variety.over,
        let d := stableMapHomologyClass E.variety.over Unit (fun _ => Point.continuousMap f)
        ∃ n : ℕ, homologyMap ℤ 2 p
          (homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 d)) =
          n • homologyMap ℤ 2 p
            (homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 c)) := by
  letI := E.pointsAction
  obtain ⟨φ, hφ, c, hmem, hπ, hc, heq⟩ := h
  refine ⟨φ, hφ, c, ?_, hc, heq, fun f => seidelProjectedRationalMultiple E φ hφ f _ hπ⟩
  obtain ⟨n, F, _⟩ := hmem
  obtain ⟨V, hV, u, _, hu⟩ := stableMapPoint_normalizedComponentSums E.variety.over F
  letI := hV
  rw [← hu, stableMapHomologyClass_eq_sum_units]
  exact AddSubmonoid.sum_mem _ fun v _ => hlim (u v)

end HodgeAtoms

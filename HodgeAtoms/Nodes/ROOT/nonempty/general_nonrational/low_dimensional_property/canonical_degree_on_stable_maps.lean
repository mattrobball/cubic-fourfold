module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.homogeneous_euler_entries.numerical_correlator_degree
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The canonical degree is nonpositive on stable-map homology classes when the
canonical class is nef: `c_1(T_S)·β ≤ 0` for every homology class represented by a
genus-zero stable map. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps"]
theorem canonicalDegreeOnStableMaps
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hNef : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S)
    (a : effectiveNumericalCurveClasses S.structureMap)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint S.over))
    (hβ : β ∈ representedStableMapHomologyClasses S.over a) :
    (HodgeAtoms.tangentFirstChernClass S.over 2).2.2 β ≤ 0 := by
  letI : IsProper (S.over.left ↘ Spec ↧ℂ) := inferInstanceAs (IsProper S.structureMap)
  letI : SmoothOfRelativeDimension 2 (S.over.left ↘ Spec ↧ℂ) :=
    inferInstanceAs (SmoothOfRelativeDimension 2 S.structureMap)
  have hEq : (HodgeAtoms.tangentFirstChernClass S.over 2).2.2 β =
      numericalTangentFirstChernDegree (k := ℂ) (X := S.over.left) 2 a :=
    HodgeAtoms.tangentFirstChern_eq_numerical_of_represented S 2 a β hβ
  rw [hEq]
  have h1 : 0 ≤ degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) a :=
    nefEffectiveCanonicalDegreeNonneg S hNef a
  have h2 : (numericalTangentFirstChernDegree (k := ℂ) (X := S.over.left) 2 a) =
      - degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) a :=
    tangentDegreeIsNegCanonicalDegree S a
  linarith

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_numberChild4
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Nefness of the canonical class implies non-negative canonical degree on effective
numerical curve classes. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_degree_on_stable_maps.child1"]
theorem nefEffectiveCanonicalDegreeNonneg
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (hNef : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.curve_intersection_number.canonicalClassNef S)
    (a : effectiveNumericalCurveClasses S.structureMap) :
    0 ≤ degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) a := by
  classical
  have h_basis : ∀ y : {x : S.scheme // Order.height x = 1},
      0 ≤ HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
        S.structureMap (canonicalInvertibleSheaf S.over)
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
          S.scheme).symm (Finsupp.single y 1)) := by
    intro y
    obtain ⟨C, hOver, hCurve, i, hi, hbase, hgen⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative
        S.structureMap y.1 y.2
    letI : C.Over (AlgebraicGeometry.Spec (.of ℂ)) := hOver
    letI : C.IsCurveOver ℂ := hCurve
    letI : IsClosedImmersion i := hi
    have h_eq :
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
          S.structureMap (canonicalInvertibleSheaf S.over)
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence
            S.scheme).symm (Finsupp.single y 1))
          =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj (canonicalInvertibleSheaf S.over)) :=
      HodgeAtoms.oneCyclePairing_single_eq_eulerDegree S.structureMap
        (canonicalInvertibleSheaf S.over) y.1 y.2 C i hbase hgen
    have h_int := TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk ℂ i
      (canonicalInvertibleSheaf S.over)
    rw [h_eq, ← h_int]
    exact hNef C (C ↘ Spec (.of ℂ)) i hbase hCurve.topologicalKrullDim_eq_one
  have hkey : ∀ x, x ∈ effectiveNumericalCurveClasses S.structureMap →
      0 ≤ degreeOnNumericalQuotient S.structureMap (canonicalInvertibleSheaf S.over) x := by
    intro x hx
    rw [effectiveNumericalCurveClasses_eq, effectiveNumericalCurveClassesOverField_def] at hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨y, hy_eq⟩ := hx
      have hy : Order.height y.1 = 1 := by
        obtain ⟨n, hheight, hn⟩ :=
          TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp y.2
        have hn' : n = 1 := Int.ofNat.inj hn
        simpa [hn'] using hheight
      rw [← hy_eq]
      simp [degreeOnNumericalQuotient]
      exact h_basis ⟨y.1, hy⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact add_nonneg hx hy
  exact hkey a.1 a.2

end HodgeAtoms

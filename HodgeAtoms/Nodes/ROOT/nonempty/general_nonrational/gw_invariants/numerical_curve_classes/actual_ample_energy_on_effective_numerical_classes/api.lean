module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.geometry.ample_invertible_sheaf
import HodgeAtoms.Nodes.def.geometry.ample_integral_curve_positive_euler_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.pairing_on_curve
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
import Mathlib.RingTheory.PicardGroup
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.api

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes



/-- For the parent ample line bundle, every nonzero effective numerical curve class has positive
induced degree. The statement uses the native project ampleness predicate and the degree map
constructed from the existing line bundle pairing. -/
@[blueprint "ROOT.nonempty.general_nonrational.coefficient_rings.positive_energy_on_effective_numerical_classes"]
theorem positiveEnergyOnEffectiveNumericalClasses
    (V : SmoothProjectiveComplexVariety)
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme)
    (hProjective : AlgebraicGeometry.IsGrothendieckProjective V.structureMap)
    (hL : HodgeAtoms.IsAmple V.scheme L)
    (β : effectiveNumericalCurveClasses V.structureMap) (hβ : β ≠ 0) :
    0 < energyOnEffectiveNumericalClasses V.structureMap L β := by
  classical
  letI : CompactSpace V.scheme := QuasiCompact.compactSpace_of_compactSpace V.structureMap
  have h_basis : ∀ y : {x : V.scheme // Order.height x = 1},
      0 < HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L
        ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm
          (Finsupp.single y 1)) := by
    intro y
    obtain ⟨C, hOver, hCurve, i, hi, hbase, hgen⟩ :=
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.exists_integral_curve_representative V.structureMap y.1 y.2
    letI : C.Over (AlgebraicGeometry.Spec (.of ℂ)) := hOver
    letI : C.IsCurveOver ℂ := hCurve
    letI : IsClosedImmersion i := hi
    have h_eq :
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L
          ((HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence V.scheme).symm
            (Finsupp.single y 1))
          =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) :=
      HodgeAtoms.oneCyclePairing_single_eq_eulerDegree V.structureMap L y.1 y.2 C i hbase hgen
    have h_pos :
        0 < TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) :=
      HodgeAtoms.eulerDegree_pos_of_isAmple_restrict_integralProjectiveCurve V C i hi hbase L hL
    rw [h_eq]
    exact h_pos
  have hkey : ∀ x, x ∈ effectiveNumericalCurveClasses V.structureMap →
      0 ≤ degreeOnNumericalQuotient V.structureMap L x ∧
      (degreeOnNumericalQuotient V.structureMap L x = 0 → x = 0) := by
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
      have hpos : 0 < degreeOnNumericalQuotient V.structureMap L x := by
        rw [← hy_eq]
        simp [degreeOnNumericalQuotient]
        exact h_basis ⟨y.1, hy⟩
      constructor
      · exact le_of_lt hpos
      · intro h
        exact False.elim ((ne_of_gt hpos) h)
    | zero =>
      constructor
      · simp
      · intro _
        rfl
    | add x y _ _ hx hy =>
      have hDadd : degreeOnNumericalQuotient V.structureMap L (x + y) =
          degreeOnNumericalQuotient V.structureMap L x +
          degreeOnNumericalQuotient V.structureMap L y := map_add _ x y
      constructor
      · rw [hDadd]
        exact add_nonneg hx.1 hy.1
      · intro h
        rw [hDadd] at h
        have hx0 : degreeOnNumericalQuotient V.structureMap L x = 0 := by
          omega
        have hy0 : degreeOnNumericalQuotient V.structureMap L y = 0 := by
          omega
        have hxeq : x = 0 := hx.2 hx0
        have hyeq : y = 0 := hy.2 hy0
        rw [hxeq, hyeq, add_zero]
  have h := hkey β.1 β.2
  have h_int : 0 < degreeOnNumericalQuotient V.structureMap L β.1 := by
    have hβ1 : β.1 ≠ 0 := fun h => hβ (Subtype.ext h)
    have hDne : degreeOnNumericalQuotient V.structureMap L β.1 ≠ 0 := fun hD => hβ1 (h.2 hD)
    omega
  have h_real : (0 : ℝ) < (degreeOnNumericalQuotient V.structureMap L β.1 : ℝ) := by
    exact_mod_cast h_int
  simpa [energyOnEffectiveNumericalClasses] using h_real

/-- Evaluating `degreeOnNumericalQuotient` on a quotient representative `mk' α` gives the
one-cycle pairing of `L` on `α`. -/
theorem degreeOnNumericalQuotient_mk {k : Type u} [Field k] {V : Scheme.{u}}
    (f : V ⟶ Spec (.of k)) [IsProper f]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf V)
    (α : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V) :
    degreeOnNumericalQuotient f L
      (QuotientAddGroup.mk' (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
        (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker) α) =
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f L α := by
  show (QuotientAddGroup.lift _ _
    (iInf_le (fun A : TauCeti.AlgebraicGeometry.InvertibleSheaf V =>
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing f A).ker) L)) _ = _
  exact QuotientAddGroup.lift_mk' _ _ _

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

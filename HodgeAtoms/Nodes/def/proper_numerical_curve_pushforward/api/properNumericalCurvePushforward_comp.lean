module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import TauCeti.AlgebraicGeometry.Curves.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.quotient_projection_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_general_image_cycle_pairing

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- Proper pushforward sends the numerical class of a curve mapping to `V` to the numerical class
of the composite map. -/
theorem properNumericalCurvePushforward_numericalCurveClassOfMap_comp
    {K : Type} [Field K] {V W C : Scheme.{0}}
    {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w] (g : V ⟶ W) [IsProper g] (hbase : g ≫ w = v)
    [C.Over (Spec (CommRingCat.of K))] [C.IsCurveOver K] [AlgebraicGeometry.IsNoetherian C]
    (f : C ⟶ V) (hf : f ≫ v = C ↘ Spec (CommRingCat.of K)) :
    properNumericalCurvePushforward g hbase (numericalCurveClassOfMap v f) =
      numericalCurveClassOfMap w (f ≫ g) := by
  have inj : ∀ a b : oneCycleGroup W ⧸ (⨅ L : InvertibleSheaf W, (oneCyclePairing w L).ker),
      (∀ L, degreeOnNumericalQuotient w L a = degreeOnNumericalQuotient w L b) → a = b := by
    intro a b
    refine QuotientAddGroup.induction_on a fun x => QuotientAddGroup.induction_on b fun y h => ?_
    refine (QuotientAddGroup.eq_iff_sub_mem).2 (AddSubgroup.mem_iInf.mpr fun L => ?_)
    rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
    exact ((degreeOnNumericalQuotient_mk w L x).symm.trans (h L)).trans
      (degreeOnNumericalQuotient_mk w L y)
  let : V.Over (Spec (CommRingCat.of K)) := ⟨v⟩
  let : W.Over (Spec (CommRingCat.of K)) := ⟨w⟩
  have : IsProper (V ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper v)
  have : IsProper (W ↘ Spec (CommRingCat.of K)) := inferInstanceAs (IsProper w)
  have hfg : (f ≫ g) ≫ w = C ↘ Spec (CommRingCat.of K) := by
    rw [Category.assoc, hbase, hf]
  refine inj _ _ fun L => ?_
  rw [← HodgeAtoms.quotientProjectionFormula g hbase L, numericalCurveClassOfMap_mk,
    numericalCurveClassOfMap_mk, degreeOnNumericalQuotient_mk, degreeOnNumericalQuotient_mk]
  refine (BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := K) f hf
    ((InvertibleSheaf.pullback g).obj L)).trans (Eq.trans ?_
      (BlowupCoefficientRings.properCyclePairing_generalImageCyclePairing (k := K)
        (f ≫ g) hfg L).symm)
  rw [← LineBundleClass.eulerDegree_mk, ← LineBundleClass.eulerDegree_mk,
    ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk, ← LineBundleClass.pullback_mk,
    LineBundleClass.pullback_comp]

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

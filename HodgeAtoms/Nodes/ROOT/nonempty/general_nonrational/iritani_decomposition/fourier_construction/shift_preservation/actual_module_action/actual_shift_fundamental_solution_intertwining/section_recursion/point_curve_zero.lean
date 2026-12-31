module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_strict_fiber_pushforward_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms

/-- Every numerical curve class of a scheme with one point is zero. -/
@[blueprint "HodgeAtoms.numericalCurveClass_point"]
theorem numericalCurveClass_point (Q : SmoothProjectiveComplexVariety) [Subsingleton Q.scheme]
    (c : oneCycleGroup Q.scheme ⧸ ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Q.scheme,
      (oneCyclePairing Q.structureMap L).ker) : c = 0 := by
  refine QuotientAddGroup.induction_on c fun z => ?_
  have hz : z = 0 := by
    apply Subtype.ext
    ext x
    by_contra h
    have h1 := (oneCycleGroup_mem_iff z.1).mp z.2 x h
    have h0 : Order.height x = 0 := Order.height_eq_zero.mpr fun y _ => (Subsingleton.elim x y).le
    exact zero_ne_one (h0.symm.trans h1)
  rw [hz]
  rfl

/-- The pushforward of a curve class along a morphism which factors through a point is zero. -/
theorem properNumericalCurvePushforward_through_point {A B Q Y : SmoothProjectiveComplexVariety}
    [Subsingleton Q.scheme] (f : A.over ⟶ B.over) (g : B.over ⟶ Y.over) (a : A.over ⟶ Q.over)
    (b : Q.over ⟶ Y.over) [IsClosedImmersion f.left] [IsProper g.left] [IsProper a.left]
    [IsProper b.left] (h : f ≫ g = a ≫ b)
    (d : effectiveNumericalCurveClasses A.structureMap) :
    properNumericalCurvePushforward g.left (Over.w g)
      (numericalInclusionPushforward f.left (Over.w f) d).val = 0 := by
  rw [BlowupCoefficientRings.numericalInclusionPushforward_coe,
    BlowupCoefficientRings.properNumericalCurvePushforward_comp_apply]
  have hl : f.left ≫ g.left = a.left ≫ b.left := congrArg (fun k => k.left) h
  have e : ∀ (k : A.scheme ⟶ Y.scheme) [IsProper k] (hk : k ≫ Y.structureMap = A.structureMap),
      k = a.left ≫ b.left → properNumericalCurvePushforward k hk d.val = 0 := by
    rintro k _ hk rfl
    rw [← BlowupCoefficientRings.properNumericalCurvePushforward_comp_apply a.left (Over.w a)
      b.left (Over.w b), numericalCurveClass_point Q (properNumericalCurvePushforward a.left (Over.w a) d.val), map_zero]
  exact e _ _ hl

end HodgeAtoms

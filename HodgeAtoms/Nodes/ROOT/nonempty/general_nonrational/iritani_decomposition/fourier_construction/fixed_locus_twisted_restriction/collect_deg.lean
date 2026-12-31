module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_curve_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers

/-- A degree-zero allocation has no cancellation of effective degrees, and a
central class with zero ambient degree is zero. -/
theorem bigJFixed_collect_deg (Y F : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over)
    [IsClosedImmersion i.left] (A : InvertibleSheaf Y.over.left) (hA : IsAmple Y.over.left A) :
    (∀ a b : effectiveNumericalCurveClasses Y.structureMap, a + b = 0 → a = 0 ∧ b = 0) ∧
    (∀ e : effectiveNumericalCurveClasses F.structureMap,
      numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i) e = 0 → e = 0) := by
  constructor
  · intro a b h
    by_cases ha : a = 0
    · exact ⟨ha, by simpa [ha] using h⟩
    by_cases hb : b = 0
    · exact ⟨by simpa [hb] using h,hb⟩
    have hp := positiveEnergyOnEffectiveNumericalClasses Y A
      (smoothProjectiveComplexVariety_isGrothendieckProjective Y) hA
    have he := add_pos (hp a ha) (hp b hb)
    rw [← map_add,h,map_zero] at he
    exact (lt_irrefl _ he).elim
  · exact fun e he => of_not_not fun hn =>
      numericalInclusionPushforward_ne_zero (Z := F) (Y := Y) i.left (Over.w i) e hn he

end HodgeAtoms

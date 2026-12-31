module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_finite_fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.bulk_trr_stable_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite

public section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- A numerical descendant invariant may be summed over the full effective fibre. -/
theorem descendantNumericalCorrelator_eq_sum_fiber
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (xs : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).2 d xs =
      ∑ β ∈ (integralToNumericalCurveClass_finite_fiber Y d).toFinset,
        (descendantCorrelators Y n b).1 β.1 xs := by
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  rw [descendantNumericalCorrelator_eq_sum]
  refine Eq.trans ?_ (Finset.sum_image (f := fun β => (descendantCorrelators Y n b).1 β xs)
    (g := fun β : ↥(projectiveEffectiveCurveHomology Y.over) => β.1)
    (s := (integralToNumericalCurveClass_finite_fiber Y d).toFinset)
    (fun _ _ _ _ h => Subtype.ext h))
  apply Finset.sum_subset
  · intro β hβ
    obtain ⟨m, F, hF⟩ := (representedStableMapHomologyClasses_finite Y d).mem_toFinset.mp hβ
    exact Finset.mem_image.mpr ⟨⟨β, stableMap_mem_projectiveEffectiveCurveHomology Y F⟩,
      (integralToNumericalCurveClass_finite_fiber Y d).mem_toFinset.mpr
        ((integralToNumericalCurveClass_of_stableMap Y F).trans hF), rfl⟩
  · intro β hβ hn
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hβ
    by_contra hne
    obtain ⟨F⟩ := exists_stableMap_of_correlator_ne_zero Y n b x.1 xs hne
    exact hn ((representedStableMapHomologyClasses_finite Y d).mem_toFinset.mpr
      ⟨n, F, (integralToNumericalCurveClass_of_stableMap Y F).symm.trans
        ((integralToNumericalCurveClass_finite_fiber Y d).mem_toFinset.mp hx)⟩)

end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.primary_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes.at_arity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- With three insertions and the unit first, the numerical primary correlator
vanishes in every nonzero numerical curve class. -/
theorem numericalPrimaryCorrelator_first_unit_eq_zero_of_ne_zero
    (Y : SmoothProjectiveComplexVariety)
    (d : effectiveNumericalCurveClasses Y.structureMap) (hd : d ≠ 0)
    (γ : Fin 2 → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    numericalPrimaryCorrelator Y 3 d (Fin.cases 1 γ) = 0 := by
  rw [numericalPrimaryCorrelator_eq_sum Y 3 d
    (representedStableMapHomologyClasses_finite Y d).toFinset
    (fun β => Set.Finite.mem_toFinset _)]
  apply Finset.sum_eq_zero
  intro β hβ
  have hβne : β ≠ 0 := by
    intro hβ0
    obtain ⟨m, F, hF⟩ := (Set.Finite.mem_toFinset _).mp hβ
    subst hβ0
    have h0mem : (0 : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) ∈
        representedStableMapHomologyClasses Y.over
          (0 : effectiveNumericalCurveClasses Y.structureMap) := by
      have hmem : (0 : Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) ∈
          (representedStableMapHomologyClasses_finite Y
            (0 : effectiveNumericalCurveClasses Y.structureMap)).toFinset := by
        rw [fiber_zero Y]
        simp
      exact (Set.Finite.mem_toFinset _).mp hmem
    obtain ⟨m0, F0, hF0⟩ := h0mem
    have hnum := stableMap_point_numericalClass_eq_of_same_homology Y m m0 0 F F0
    exact hd (Subtype.ext (hF.symm.trans (hnum.trans hF0)))
  exact primaryCorrelator_first_unit Y 2 β (.inl hβne) γ

end HodgeAtoms

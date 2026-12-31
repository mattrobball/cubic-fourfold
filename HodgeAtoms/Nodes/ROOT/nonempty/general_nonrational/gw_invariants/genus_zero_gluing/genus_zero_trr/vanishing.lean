module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.support_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- A fixed-class rational descendant correlator vanishes when its homology class is not an
effective projective curve class: a nonzero correlator would produce a stable map over the
complex point, whose class is effective. -/
theorem descendantCorrelators_one_eq_zero_of_not_mem_projectiveEffective
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (b : Fin n → ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ∉ projectiveEffectiveCurveHomology Y.over)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).1 β α = 0 := by
  by_contra h
  obtain ⟨F⟩ := exists_stableMap_of_correlator_ne_zero Y n b β α h
  exact hβ (stableMap_mem_projectiveEffectiveCurveHomology Y F)

/-- A fixed-class rational descendant correlator vanishes in degree zero when the number of
markings is less than three: the stable-map stack `M_{0,n}(Y, 0)` is empty. -/
theorem descendantCorrelators_one_eq_zero_of_unstable_degree_zero
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (hn : n < 3) (b : Fin n → ℕ)
    (α : Fin n → ⨁ r : ℕ, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) r)) :
    (descendantCorrelators Y n b).1 0 α = 0 := by
  apply descendantCorrelators_fst_eq_zero_of_isEmpty Y n b 0 α
  exact stableMap_points_empty_of_no_complex_family Y n 0
    (degreeZero_unstable_no_complex_family Y n hn)

end HodgeAtoms

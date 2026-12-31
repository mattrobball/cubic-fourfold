module

import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import HodgeAtoms.Nodes.change.represented_stable_map_numerical_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_image_cycle_pairing

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
namespace HodgeAtoms

/-- If the sum of represented homology classes is realized by a stable map, its
numerical degree is the sum of the numerical degrees of the pieces. -/
theorem bigJFixed_represented_sum (Y : SmoothProjectiveComplexVariety)
    {ι : Type} [Fintype ι] (d : ι → effectiveNumericalCurveClasses Y.structureMap)
    (β : ι → IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : ∀ i, β i ∈ representedStableMapHomologyClasses Y.over (d i))
    (n : ℕ) :
    letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
      inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
    ∀ (_g : Stack.GenusZeroStableMap Y.over n (∑ i, β i) (Over.mk (𝟙 (Spec (.of ℂ))))),
    (∑ i, β i) ∈ representedStableMapHomologyClasses Y.over (∑ i, d i) := by
  classical
  intro g
  have : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  choose k f hf using hβ
  refine ⟨n, g, ?_⟩
  rw [AddSubmonoid.coe_finsetSum]
  simp_rw [← hf]
  rw [← QuotientAddGroup.mk_sum, ← sub_eq_zero, ← QuotientAddGroup.mk_sub]
  apply QuotientAddGroup.mk_eq_zero_iff.mpr
  refine AddSubgroup.mem_iInf.mpr fun L => ?_
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero, map_sum]
  have := ComplexPoint.secondCountableTopology Y.over
  simp_rw [stableMapPointImageCycle_pairing Y.over (TopologicalSpace.dim Y.over.left) L, map_sum]


end HodgeAtoms

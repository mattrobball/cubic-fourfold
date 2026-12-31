module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory
namespace HodgeAtoms

/-- The expected dimension of the maps cut at one node, compared with that of the maps from the glued
curves. -/
theorem OneNodeCut.dim_eq {Y : SmoothProjectiveComplexVariety}
    {β₁ β₂ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (hβ : β₁ + β₂ = β) (n₁ n₂ k : ℕ) :
    OneNodeCut.dim Y β₁ β₂ n₁ n₂ =
      descendantCycleDim Y k (fun _ => 0) β - k + n₁ + n₂ - 3 := by
  subst hβ
  have : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hdim : TopologicalSpace.dim Y.over.left =
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose :=
    SmoothOfRelativeDimension.dim_eq Y.structureMap _
  have hadd := map_add (tangentFirstChernClass Y.over
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β₁ β₂
  rw [OneNodeCut.dim, descendantCycleDim_eq, descendantCycleDim_eq, descendantCycleDim_eq]
  dsimp only
  rw [hdim, hadd]
  simp only [Nat.cast_zero, Finset.sum_const_zero]
  ring

end HodgeAtoms

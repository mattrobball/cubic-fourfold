module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_class
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

/-- The expected dimension of the stable maps cut at one node is one less than that of all stable maps. -/
theorem OneNodeCut.dim_add_one (Y : SmoothProjectiveComplexVariety) (β δ : H₂(Y)) {n₁ n₂ k : ℕ}
    (h : n₁ + n₂ = k + 2) :
    OneNodeCut.dim Y δ (β - δ) n₁ n₂ + 1 = descendantCycleDim Y k (fun _ => 0) β := by
  have h' : (n₁ : ℤ) + n₂ = k + 2 := by exact_mod_cast h
  have : SmoothOfRelativeDimension
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
  have hdim : (TopologicalSpace.dim Y.over.left : ℤ) =
      ((Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose : ℤ) :=
    congrArg Nat.cast (SmoothOfRelativeDimension.dim_eq Y.structureMap
      (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose)
  have hsub := map_sub (tangentFirstChernClass Y.over
    (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose).2.2 β δ
  change descendantCycleDim Y n₁ (fun _ => 0) δ + descendantCycleDim Y n₂ (fun _ => 0) (β - δ) -
    (TopologicalSpace.dim Y.over.left : ℤ) + 1 = _
  rw [descendantCycleDim_eq, descendantCycleDim_eq, descendantCycleDim_eq, hdim]
  simp only [Nat.cast_zero, Finset.sum_const_zero, sub_zero]
  rw [hsub]
  linarith

/-- The virtual class vanishes outside the expected dimension. -/
theorem virtualFundamentalClass_eq_zero_of_ne (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) (m : ℤ)
    (h : m ≠ descendantCycleDim Y n (fun _ => 0) β) : virtualFundamentalClass Y n β m = 0 := by
  rw [descendantCycleDim_eq] at h
  exact virtualFundamentalClass_expectedSupport Y n β m (by simpa using h)

end HodgeAtoms

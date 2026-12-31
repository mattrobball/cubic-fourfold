module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_vanishing.expected_support
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry HodgeAtoms.Stack

/-- The degree-zero three-point virtual class has no components away from the target dimension. -/
@[blueprint "degree_zero_three_point_class_vanishing.virtual_support"]
theorem degreeZero_threePoint_virtualClassVanishing (Y : SmoothProjectiveComplexVariety) :
    let hd := Smooth.exists_smoothOfRelativeDimension Y.structureMap
    let d := hd.choose
    ∀ k, k ≠ (d : ℤ) → virtualFundamentalClass Y 3 0 k = 0 := by
  intro hd d k hk
  letI : SmoothOfRelativeDimension d Y.structureMap := hd.choose_spec
  have hSupport : ∀ j : ℤ,
      j ≠ (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2
        (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) + 3 - 3 →
      virtualFundamentalClass Y 3 0 j = 0 := virtualFundamentalClass_expectedSupport Y 3 0
  have hDegree :
      (d : ℤ) + (HodgeAtoms.tangentFirstChernClass Y.over d).2.2
        (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) + 3 - 3 =
        (d : ℤ) := by
    have hpair :
        (HodgeAtoms.tangentFirstChernClass Y.over d).2.2
          (0 : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) = 0 :=
      map_zero _
    rw [hpair]
    ring
  have hSupport' : ∀ j : ℤ, j ≠ (d : ℤ) → virtualFundamentalClass Y 3 0 j = 0 := by
    intro j hj
    apply hSupport j
    rw [hDegree]
    exact hj
  exact hSupport' k hk

end HodgeAtoms

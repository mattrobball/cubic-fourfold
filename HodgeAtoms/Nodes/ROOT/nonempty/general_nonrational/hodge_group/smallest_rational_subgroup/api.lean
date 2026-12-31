module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory MonObj TensorProduct

universe u

namespace HodgeAtoms.Offline

/-- In the scalar-extended basis, the real circle point is represented by the matrix
of the Hodge circle action. -/
theorem schemePointsMulEquiv_circleActionRealSchemePoint (H : Type u)
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (n : ℕ) (b : Module.Basis (Fin n) ℚ H) (D : RationalHodgeStructure H) (z : Circle) :
    TauCeti.GeneralLinear.schemePointsMulEquiv (R := ℚ) (n := n) (A := ℝ)
        (circleActionRealSchemePoint H n b D z) =
      (Algebra.TensorProduct.basis ℝ b).toGL (CircleAction.circle_action D z) := by
  exact MulEquiv.apply_symm_apply _ _

/-- Circle image containment can be checked by lifting each circle point. -/
theorem circleImageContained_iff (H : Type u)
    [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (n : ℕ) (b : Module.Basis (Fin n) ℚ H) (D : RationalHodgeStructure H)
    (P : TauCeti.ClosedSubgroupScheme (TauCeti.GeneralLinear.groupScheme ℚ n)) :
    circleImageContained H n b D P ↔
      ∀ z : Circle, ∃ p : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Subobject.underlying.obj P.1).X,
        p ≫ (Subobject.arrow P.1).hom.hom = circleActionRealSchemePoint H n b D z := by
  constructor
  · intro h z
    exact h _ (Set.mem_range_self z)
  · intro h c hc
    obtain ⟨z, rfl⟩ := hc
    exact h z

end HodgeAtoms.Offline

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- Fiber classes are compatible with pullback along morphisms of complex schemes. -/
@[blueprint "complex_fiber_class_pullback"]
theorem complexFiberClass_pullback
    (Y S S' : Over B) (n : ℕ) (g : S' ⟶ S)
    (ξ : Stack.MarkedMapObject Y.hom S.hom n) (s' : ComplexPoint S') :
    complexFiberClass Y S' n ((Stack.markedMapPull Y.hom n g).obj ξ) s' =
      complexFiberClass Y S n ξ (s' ≫ g) := by
  exact complexFiberClass_eq_of_fiber_iso Y n s' (s' ≫ g)
    ((Stack.markedMapPullComp Y.hom n g s').symm.app ξ)

end HodgeAtoms

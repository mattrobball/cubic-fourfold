module
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- The fixing cell is invariant under identification of the target
stack, its action, and the equivariant arrow. -/
theorem bigJFixed_fixingCell_congr {S : Scheme.{0}} (T : Grp (Over S))
    (F X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (a : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (b : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ B.action)
    (e : X = Y) (h : HEq A B) (k : HEq a b) :
    HEq (coherentFixingCell T F X A a) (coherentFixingCell T F Y B b) := by
  subst Y
  cases eq_of_heq h
  cases eq_of_heq k
  rfl

end HodgeAtoms

module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_intersection
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
namespace HodgeAtoms
open Stack Stack.MarkedCurveSections

/-- Two pairs of branch vectors with equal images in the glued curve are identical
as soon as their projections to the base agree. -/
theorem bigJFixed_branch_intersection {S T : Scheme.{0}} {m n k : ℕ}
    {i : Fin m} {j : Fin n} {e : OneNodeMarks i j ≃ Fin k}
    {X : MarkedCurveFamily S m} {Y : MarkedCurveFamily S n} {Z : MarkedCurveFamily S k}
    (G : OneNodeCurveGlued i j e X Y Z)
    {x x' : X.space.left.obj.obj (op T)} {y y' : Y.space.left.obj.obj (op T)}
    (h : G.left.left.hom.app (op T) x = G.right.left.hom.app (op T) y)
    (h' : G.left.left.hom.app (op T) x' = G.right.left.hom.app (op T) y')
    (hb : X.space.hom.hom.app (op T) x = X.space.hom.hom.app (op T) x') :
    x = x' ∧ y = y' := by
  have hp := G.intersection.app (op T)
  obtain ⟨u, rfl, rfl⟩ := Types.exists_of_isPullback hp x y h
  obtain ⟨v, rfl, rfl⟩ := Types.exists_of_isPullback hp x' y' h'
  have sec : (X.marking i).hom ≫ X.space.hom.hom = 𝟙 _ :=
    congrArg (fun m => m.hom) (X.marking_comp_hom i)
  change ((X.marking i).hom ≫ X.space.hom.hom).app (op T) u =
    ((X.marking i).hom ≫ X.space.hom.hom).app (op T) v at hb
  rw [sec] at hb
  change u = v at hb
  subst v
  exact ⟨rfl, rfl⟩

end HodgeAtoms

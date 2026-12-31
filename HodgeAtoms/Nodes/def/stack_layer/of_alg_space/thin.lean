module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- Any two 2-cells between maps of algebraic spaces are equal. -/
theorem rcspbAlgSpaceThin {P Q : AlgSpace.{u}}
    {h k : (ofAlgSpace P).toSchPseudofunctor ⟶ (ofAlgSpace Q).toSchPseudofunctor}
    (x y : h ⟶ k) : x = y := by
  ext
  exact Subsingleton.elim _ _

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_points_generalizing

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every generalization of an image point under an étale map to a decent algebraic space lifts to a generalization of its source point. -/
@[blueprint "HodgeAtoms.Stack.decentEtale_points_generalizing"]
theorem decentEtale_points_generalizing (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) (W : Scheme.{u})
    (a : yoneda.obj W ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a) :
    GeneralizingMap (fun y : W => Points.map a (schemePoint W y)) := by
  exact etale_points_generalizing M hDecent W a ha

end HodgeAtoms.Stack

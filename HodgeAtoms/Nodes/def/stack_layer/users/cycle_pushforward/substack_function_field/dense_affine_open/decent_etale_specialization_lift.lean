module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_points_generalizing

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Generalizations lift along an étale morphism from a scheme over a decent algebraic space
(Stacks Project, Lemma 68.12.2, Tag 03IL, via Lemma 68.7.3, Tag 03K2): if x is a specialization
of x' in |M|, then every lift u of x to a scheme étale over M has a generalization u' of u
above x'. -/
@[blueprint "decent_etale_specialization_lift"]
theorem decent_etale_specialization_lift (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) {U : Scheme.{u}}
    (a : yoneda.obj U ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a)
    {x x' : Points M.obj} (hx : Specializes x' x) {u : U}
    (hu : Points.map a (schemePoint U u) = x) :
    ∃ u' : U, Specializes u' u ∧ Points.map a (schemePoint U u') = x' := by
  subst hu
  exact etale_points_generalizing M hDecent U a ha hx

end HodgeAtoms.Stack

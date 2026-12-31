module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.etale_generic_point_backward.decent_etale_same_fiber_specialization_eq

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Two points of a scheme étale over a decent algebraic space that map to the same point and are
related by specialization coincide (Stacks Project, Lemma 68.12.1, Tag 03K5, via the tower
argument of Lemma 68.7.1, Tag 03IM, using that the fibres of |U| -> |X| are finite when X is
decent). -/
@[blueprint "decent_etale_fibre_specialization_eq"]
theorem decent_etale_fibre_specialization_eq (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) {W : Scheme.{u}}
    (a : yoneda.obj W ⟶ M.obj) (ha : MorphismProperty.presheaf @Etale a)
    {u u' : W} (hu : Points.map a (schemePoint W u) = Points.map a (schemePoint W u'))
    (hsp : Specializes u' u) :
    u' = u :=
  decentEtale_sameFiber_specialization_eq M hDecent W a ha hsp hu.symm

end HodgeAtoms.Stack

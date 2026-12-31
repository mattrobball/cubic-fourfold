module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- A marked map has degree `β` if its degree-`β` open is the whole base. -/
@[blueprint "marked_map_degree_object_property"]
noncomputable def markedMapDegreeObjectProperty
    {Y : Scheme.{0}} (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))) :
    (markedMapSlicePseudofunctor sY n).ObjectProperty where
  prop T ξ := markedMapDescendedDegreeOpen sY n T.as.unop ξ β = ⊤

end HodgeAtoms.Stack

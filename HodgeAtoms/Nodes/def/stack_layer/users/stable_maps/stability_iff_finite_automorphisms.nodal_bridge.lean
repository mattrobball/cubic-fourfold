module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
public import StacksFrontier.AlgebraicGeometry.Curves.IsNode
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import StacksFrontier.AlgebraicGeometry.Quot.StableReduction.StableFamilySemistable

/-!
# Nodal bridge: Tau Ceti at-worst-nodal over a field gives Stacks at-worst-nodal singularities

Over a field, Tau Ceti's `AtWorstNodalOfRelativeDimensionOne` agrees with the Stacks notion
(`HodgeAtoms.Stack.atWorstNodal_spec_iff`, on main), and Stacks-frontier's
`Stacks.Models.hasAtWorstNodalSingularities_of_isAtWorstNodal` turns the Stacks notion over a
field into `Stacks.Curves.HasAtWorstNodalSingularities`. Composing the two gives the bridge
needed in the converse direction of assessment #392 for
`def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms`.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- Over an algebraically closed field `K`, a scheme `X` over `Spec K` that is locally of
finite type, of topological Krull dimension one, and at worst nodal of relative dimension one
in Tau Ceti's sense has at worst nodal singularities in the Stacks sense. -/
theorem hasAtWorstNodalSingularities_of_tauCetiAtWorstNodal {K : Type u} [Field K]
    [IsAlgClosed K] {X : Scheme.{u}} [X.Over (Spec (.of K))]
    [LocallyOfFiniteType (X ↘ Spec (.of K))] (_hdim : topologicalKrullDim X = 1)
    (h : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne (X ↘ Spec (.of K))) :
    Stacks.Curves.HasAtWorstNodalSingularities K X :=
  Stacks.Models.hasAtWorstNodalSingularities_of_isAtWorstNodal (X ↘ Spec (.of K))
    ((atWorstNodal_spec_iff (X ↘ Spec (.of K))).mp h)

end

end HodgeAtoms.Stack

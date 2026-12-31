module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericChartIntegralNbhdRank_exists`: the map
`StackPoints.ofScheme a : U ⟶ |X|` induced by a morphism of stacks from a
scheme is continuous for the stack-points topology (which is defined as the
supremum of the topologies coinduced by all such maps,
`StackPoints.instTopologicalSpace`), hence preserves specialisation. -/
@[blueprint "stack_point_of_scheme_specializes"]
theorem stackPoint_ofScheme_specializes {X : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) X) {η x : U} (h : η ⤳ x) :
    StackPoints.ofScheme a η ⤳ StackPoints.ofScheme a x := by
  have hcont : Continuous (StackPoints.ofScheme a) := by
    rw [continuous_iff_coinduced_le]
    refine le_iSup_of_le U ?_
    exact le_iSup (fun q : StackInGroupoids.Hom (schemeStack U) X =>
      TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) a
  exact h.map hcont

end HodgeAtoms.Stack

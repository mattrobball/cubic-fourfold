module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u

/-- The full inverse image of the closure of a stack point on a scheme chart. -/
noncomputable def ordAtlasSupport {X : StackInGroupoids.{u}} (ξ : StackPoints X) {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) X) : TopologicalSpace.Closeds U := by
  have hp : Continuous (StackPoints.ofScheme p) := by
    rw [continuous_iff_coinduced_le]
    refine le_iSup_of_le U ?_
    exact le_iSup (fun q : StackInGroupoids.Hom (schemeStack U) X =>
      TopologicalSpace.coinduced (StackPoints.ofScheme q) inferInstance) p
  exact (TopologicalSpace.Closeds.closure ({ξ} : Set (StackPoints X))).preimage hp






end HodgeAtoms.Stack

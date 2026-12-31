module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homotopy.Basic

public section

namespace HodgeAtoms

/-- A strong deformation retraction of a neighborhood of a subspace `N` of a
topological space `X`: an open neighborhood `U` of `N`, a continuous inclusion
`i : N → U`, and a continuous retraction `r : U → N` that restricts to the
identity on `N`, together with a homotopy in `U` from `i ∘ r` to the identity
map of `U` that fixes `N` at all times. The neighborhood is an open set `U` in
the ambient space with `N ⊆ U`. The inclusion `i` is the set inclusion, so on
underlying points of the ambient space it is the identity. Unlike
`HomotopyRetractionData`, the homotopy is relative to the points of `U` lying
in `N`, so it descends to a contraction of the image of `U` in the pair
quotient `X / N`. -/
@[blueprint "neighborhood_deformation_retraction"]
structure NeighborhoodDeformationRetractionData (X : Type*) [TopologicalSpace X]
    (N : Set X) where
  U : Set X
  hU_open : IsOpen U
  hNU : N ⊆ U
  i : C(↥N, ↥U)
  hi_inclusion : ∀ x : ↥N, ((i x : ↥U) : X) = (x : X)
  r : C(↥U, ↥N)
  hr_retract : ∀ x : ↥N, r (i x) = x
  H_rel : (i.comp r).HomotopyRel (ContinuousMap.id ↥U) {x : ↥U | (x : X) ∈ N}


end HodgeAtoms

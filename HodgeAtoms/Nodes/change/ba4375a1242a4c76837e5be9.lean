module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homotopy.Basic

public section

namespace HodgeAtoms

/-- A homotopy retraction (Hatcher, Algebraic Topology, Section 0.3): a neighborhood `U` of a
subspace `N`, a continuous inclusion `i : N → U`, and a continuous retraction `r : U → N` that
restricts to the identity on `N`, together with a homotopy in `U` from the identity map of `U` to
`i ∘ r`. The homotopy is unrestricted, so it need not fix `N` at intermediate times; in particular
it is `ContinuousMap.Homotopy`, not `ContinuousMap.HomotopyRel`. The neighborhood is an open set
`U` in the ambient space with `N ⊆ U`. The inclusion `i` is the set inclusion, so on underlying
points of the ambient space it is the identity. -/
@[blueprint "change.ba4375a1242a4c76837e5be9"]
structure HomotopyRetractionData (X : Type*) [TopologicalSpace X] (N : Set X) where
  U : Set X
  hU_open : IsOpen U
  hNU : N ⊆ U
  i : C(↥N, ↥U)
  hi_inclusion : ∀ x : ↥N, ((i x : ↥U) : X) = (x : X)
  r : C(↥U, ↥N)
  hr_retract : ∀ x : ↥N, r (i x) = x
  H : ContinuousMap.Homotopy (ContinuousMap.id ↥U) (i.comp r)

end HodgeAtoms

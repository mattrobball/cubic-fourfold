module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- A proper surjection with geometrically connected fibres preserves geometric
connectedness under composition, without an openness assumption. -/
theorem geometricallyConnected_comp_of_isProper {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [GeometricallyConnected f] [GeometricallyConnected g]
    [IsProper f] : GeometricallyConnected (f ≫ g) := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ x => ?_⟩
  rw [← (pullbackRightPullbackFstIso g x f).hom.homeomorph.connectedSpace_iff]
  let p := pullback.snd f (pullback.fst g x)
  have hc : ConnectedSpace ↥(pullback g x : Scheme.{u}) :=
    GeometricallyConnected.geometrically_connectedSpace (f := g) x _ _ (.of_hasPullback g x)
  have hq := (p.isClosedMap.isQuotientMap p.continuous p.surjective).isCoinducing
  have h := Topology.IsCoinducing.isConnected_preimage_of_isClosed
    p.isConnected_preimage_singleton hq isClosed_univ isConnected_univ
  rw [Set.preimage_univ] at h
  exact (connectedSpace_iff_univ.mpr h)

end HodgeAtoms.Stack

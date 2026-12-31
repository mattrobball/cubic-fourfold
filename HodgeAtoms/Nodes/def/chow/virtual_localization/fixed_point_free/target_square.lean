module

public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.GroupScheme.Pullback
import StacksFrontier.AlgebraicGeometry.Groupoids.OpenIdentityUnramifiedSource
import StacksFrontier.AlgebraicGeometry.Groupoids.OverField.Morphisms.ReducedClosureGroupoid

public section

open CategoryTheory AlgebraicGeometry Stacks.Groupoids

namespace HodgeAtoms.Stack

universe u

/-- Inverting arrows transports a Cartesian source square to the target square. -/
theorem isPullback_target_of_source {S : Scheme.{u}} {H G : GroupoidScheme S} (p : H.Hom G)
    (h : IsPullback p.mapArrows H.source G.source p.mapObjects) :
    IsPullback p.mapArrows H.target G.target p.mapObjects := by
  have := H.isIso_inverse
  have := G.isIso_inverse
  exact h.of_iso (asIso H.inverse) (asIso G.inverse) (Iso.refl _) (Iso.refl _)
    p.map_inverse (by simp [H.target_inverse]) (by simp [G.target_inverse]) (by simp)

end HodgeAtoms.Stack

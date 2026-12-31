module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
import Hironaka.Scheme.ProjectiveBundle.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact

@[expose] public section

open AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- The inverse image of an affine open under a projective morphism is quasi-compact. -/
@[blueprint "relative_serre_affine_preimage_compact"]
theorem relativeSerreAffinePreimageCompact
    (S Y : Scheme.{u}) (g : Y ⟶ S) [IsGrothendieckProjective g]
    (U : S.Opens) (hU : IsAffineOpen U) :
    CompactSpace ↥(g ⁻¹ᵁ U).toScheme := by
  have hUc : IsCompact (U : Set S) := hU.isCompact
  have hpre : IsCompact ((g ⁻¹ᵁ U : Y.Opens) : Set Y) := by
    exact AlgebraicGeometry.QuasiCompact.isCompact_preimage
      (f := g) (U := (U : Set S)) U.2 hUc
  exact isCompact_iff_compactSpace.mp hpre

end HodgeAtoms

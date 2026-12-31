module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ThickeningAffineFirstOrder

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A nilpotent thickening of an affine scheme is affine. -/
@[blueprint "affine_of_nilpotent_closed_immersion"]
theorem affine_of_nilpotent_closed_immersion {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (hni : IsNilpotent (Scheme.Hom.ker i)) [IsAffine X] : IsAffine Y := by
  obtain ⟨n, hn⟩ := hni
  have hle : (Scheme.Hom.ker i) ^ (n + 1) ≤ (Scheme.Hom.ker i) ^ n :=
    (Scheme.Hom.ker i).pow_le_pow_right (Nat.le_succ n)
  have hthick : Stacks.Thickenings.IsFiniteOrderThickening i :=
    ⟨inferInstance, ⟨n, le_bot_iff.mp (hle.trans hn.le)⟩⟩
  exact Stacks.Thickenings.isAffine_of_isFiniteOrderThickening hthick

end HodgeAtoms

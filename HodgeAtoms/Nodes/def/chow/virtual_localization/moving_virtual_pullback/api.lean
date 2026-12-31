module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {D : TorusObstructionFixedData k}

/-- The moving pullback commutes with the coefficient action. -/
theorem movingVirtualPullback_cap (R : MovingBundleResolution D)
    (a : EquivariantChowCoefficients.{u} 1) (x : equivariantChowTotalModule D.ambient) :
    movingVirtualPullback R (equivariantOpCap D.ambient (equivariantChowCoefficientMap D.ambient a) x) =
      equivariantOpCap D.fixed (equivariantChowCoefficientMap D.fixed a) (movingVirtualPullback R x) := by
  exact conormalSurjectionTotalPullback_cap D.equivariantInclusion D.inclusion.closed
    (descendedMovingBundleChoice R).conormal a x

/-- The localized pullback extends the total pullback on pure tensors. -/
theorem localizedMovingVirtualPullback_tmul (R : MovingBundleResolution D)
    (b : Localization (equivariantChowDenominators.{u} 1))
    (x : equivariantChowTotalModule D.ambient) :
    localizedMovingVirtualPullback R (LocalizedEquivariantChow.tmul D.ambient b x) =
      LocalizedEquivariantChow.tmul D.fixed b (movingVirtualPullback R x) := by
  change localizedConormalSurjectionPullback D.equivariantInclusion D.inclusion.closed
      (descendedMovingBundleChoice R).conormal (LocalizedEquivariantChow.tmul D.ambient b x) =
    LocalizedEquivariantChow.tmul D.fixed b
      (conormalSurjectionTotalPullback D.equivariantInclusion D.inclusion.closed
        (descendedMovingBundleChoice R).conormal x)
  rw [localizedConormalSurjectionPullback_eq_baseChange]
  exact LocalizedEquivariantChow.baseChange_tmul D.ambient D.fixed _ b x

/-- The moving pullback is the conormal pullback for the chosen descent. -/
theorem movingVirtualPullback_eq_conormal (R : MovingBundleResolution D) :
    movingVirtualPullback R =
      conormalSurjectionTotalPullback D.equivariantInclusion D.inclusion.closed
        (descendedMovingBundleChoice R).conormal := by
  rfl

end HodgeAtoms

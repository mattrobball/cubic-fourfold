module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Defs
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import Hironaka.Scheme.BlowUp.Glue.Global
import TauCeti.Algebra.Regular.SMul

public section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The exceptional divisor of the blowup of any scheme `X` along an ideal sheaf `I` is an
effective Cartier divisor. -/
@[blueprint "blowup_exceptional_divisor_is_effective_cartier"]
theorem blowupExceptionalDivisor_isEffectiveCartier {X : Scheme.{u}} (I : X.IdealSheafData) :
    I.exceptionalDivisor.IsEffectiveCartier := by
  rw [Scheme.IdealSheafData.isEffectiveCartier_iff]
  intro x
  obtain ⟨U, hxU, g, hg, hspan⟩ := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I x
  exact ⟨U, hxU, g, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors g).2 hg, hspan⟩

end HodgeAtoms

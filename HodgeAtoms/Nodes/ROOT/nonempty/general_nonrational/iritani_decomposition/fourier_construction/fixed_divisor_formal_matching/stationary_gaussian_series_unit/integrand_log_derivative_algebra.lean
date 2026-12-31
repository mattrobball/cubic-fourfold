module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The algebraic cancellation between the r- and u-logarithmic derivatives, stated for
atoms in a commutative ring: granted the substitution relations and the log-remainder
identities, the r-logarithmic derivative equals `t * Eu` times the bracket
`-t + (u-logarithmic derivative) - u/z`. -/
@[blueprint "stationary_gaussian_series_unit.integrand_log_derivative_algebra"]
theorem weightedStationaryIntegrand_logDeriv_algebra {A : Type*} [CommRing A]
    (t u Eu resE phaseU a Y invY Lsub Lpsub logY corrSub σhat xE zinvC rC wC wInvC zC
      halfC eC : A)
    (R1 : (1 + Y) * invY = 1)
    (R2 : σhat = zC * a * invY)
    (R3 : Y = rC * a)
    (R4 : a = t ^ 2 * Eu)
    (R5 : xE = wC * a)
    (R6 : wC * wInvC = 1)
    (R9 : 2 * halfC = -1)
    (R11 : eC = -halfC - rC * zinvC)
    (hL1 : Lsub + Y * Lpsub = logY)
    (hL2 : (1 + Y) * logY - Y = Y * Lsub)
    (hEu : Eu * resE = 1)
    (hphase : phaseU = u * resE - u) :
    (-((zinvC) * u * t) + ((-(zinvC)) * Lsub + (-((rC * zinvC))) * Lpsub * a +
          halfC * invY * a +
          (-(corrSub)) * (-(σhat * a * invY)))) =
      t * Eu * (-t + ((-(zinvC)) * phaseU + eC * t -
          t * xE * ((-(( rC * zinvC))) * Lpsub * (rC * wInvC) +
          halfC * invY * (rC * wInvC) +
          (-(corrSub)) * (zC * wInvC * invY +
            zC * a * (-(invY * invY) * (rC * wInvC))))) - zinvC * u) := by
  have hL : Lsub = Y - (1 + Y) * Y * Lpsub := by linear_combination hL2 + (1 + Y) * hL1
  subst hL
  subst R3
  subst R4
  subst R2 R5 R11 hphase
  linear_combination (zinvC * u * t) * hEu +
    ((t ^ 2 * Eu) ^ 2 * (-(rC ^ 2 * zinvC * Lpsub) + halfC * rC * invY - corrSub * zC * invY +
      corrSub * zC * (t ^ 2 * Eu) * rC * invY ^ 2)) * R6 +
    (halfC * (t ^ 2 * Eu) + corrSub * zC * (t ^ 2 * Eu) ^ 2 * invY) * R1 + (t ^ 2 * Eu) * R9

end HodgeAtoms

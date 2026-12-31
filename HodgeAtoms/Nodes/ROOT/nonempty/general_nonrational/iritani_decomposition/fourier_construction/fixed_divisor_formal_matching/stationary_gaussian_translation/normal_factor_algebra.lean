module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- The algebraic cancellation between the root-derivative and the
series-derivative logarithmic derivatives of a one-root normal factor, stated
for atoms in a commutative ring: granted the substitution relations and the
log-remainder key identity `L + y(1+y)L' = y`, the weighted sum of the two
logarithmic derivatives is `-x (rho/z - half)`, where `half` is the constant
series with value `-1/2`. -/
@[blueprint "stationary_gaussian_translation.normal_factor_algebra"]
theorem stationaryGaussianTranslation_normalFactor_algebra {A : Type*} [CommRing A]
    (x rC wC wInvC zC zinvC halfC aInv y invY σ Lsub Lpsub corrSub : A)
    (h1 : wC * aInv = x)
    (h2 : rC * wInvC * x = y)
    (h3 : rC * x = wC * y)
    (Ha2 : aInv = wInvC * x)
    (Hσ : σ = zC * aInv * invY)
    (Hinv : (1 + y) * invY = 1)
    (HL : Lsub + y * (1 + y) * Lpsub = y) :
    wC * ((-zinvC) * Lsub + (-(rC * zinvC)) * Lpsub * aInv +
          halfC * invY * aInv +
          (-corrSub) * (-(σ * aInv * invY))) +
        x ^ 2 * ((-(rC * zinvC)) * Lpsub * (rC * wInvC) +
          halfC * invY * (rC * wInvC) +
          (-corrSub) * (zC * wInvC * invY +
            zC * aInv * (-(invY * invY) * (rC * wInvC)))) =
      -x * (rC * zinvC - halfC) := by
  linear_combination
    (-wC * zinvC) * HL +
    (halfC * x + corrSub * σ * x) * Hinv +
    (zinvC - zinvC * Lpsub * (1 + y)) * h3 +
    (-zinvC * Lpsub * rC + halfC * invY + corrSub * σ * invY) * h1 +
    (-zinvC * Lpsub * rC * x + halfC * invY * x + corrSub * σ * invY * x) * h2 +
    (corrSub * x * (1 - invY * (rC * wInvC * x))) * Hσ +
    (corrSub * zC * invY * x) * Ha2

end HodgeAtoms

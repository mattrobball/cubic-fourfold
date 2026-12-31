module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public noncomputable section

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The inverse selected by the two-sided substitution and origin conditions. -/
@[blueprint "iritani_coordinate_inverse"]
def iritaniCoordinateInverse
    {K D L : Type} [LinearOrder K] [AddCommMonoid D] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ) (f : K → 𝒮(p,e,L))
    (h : ∃! F, IsAdmissibleCoordinateInverse p e f F) : K → 𝒮(p,e,L) :=
  Classical.choose h.exists

/-- Both admissible compositions hold for the chosen inverse. -/
theorem iritaniCoordinateInverse_spec
    {K D L : Type} [LinearOrder K] [AddCommMonoid D] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ) (f : K → 𝒮(p,e,L))
    (h : ∃! F, IsAdmissibleCoordinateInverse p e f F) :
    IsAdmissibleCoordinateInverse p e f (iritaniCoordinateInverse p e f h) :=
  Classical.choose_spec h.exists

end HodgeAtoms

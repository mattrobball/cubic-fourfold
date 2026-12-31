module
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
import all HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public noncomputable section

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient description of IsAdmissibleCoordinateInverse. -/
theorem isAdmissibleCoordinateInverse_iff
    {K D L : Type} [LinearOrder K] [AddCommMonoid D] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ) (f F : K → 𝒮(p,e,L)) :
    IsAdmissibleCoordinateInverse p e f F ↔
    ∀ i, ((F i).coeff 0).coeff 0 = 0 ∧
    let x : 𝒮(p,e,L) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)
    NovikovSuperSubstitution p e F (f i) x ∧ NovikovSuperSubstitution p e f (F i) x := by rfl

end HodgeAtoms

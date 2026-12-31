module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries

public noncomputable section

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- For a family of signed bulk series over a commutative coefficient ring with additive Novikov energy, F is its admissible inverse if both ordered substitutions give each coordinate generator and the joint zero-curve, zero-bulk coefficient of F vanishes. This allows positive-energy constant terms. -/
@[blueprint "iritani_admissible_coordinate_inverse"]
def IsAdmissibleCoordinateInverse
    {K D L : Type} [LinearOrder K] [AddCommMonoid D] [CommRing L]
    (p : K → ZMod 2) (e : D →+ ℝ) (f F : K → 𝒮(p,e,L)) : Prop :=
  ∀ i, ((F i).coeff 0).coeff 0 = 0 ∧
    let x : 𝒮(p,e,L) := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X p (AlgHom.id L L) i)
    NovikovSuperSubstitution p e F (f i) x ∧ NovikovSuperSubstitution p e f (F i) x

end HodgeAtoms

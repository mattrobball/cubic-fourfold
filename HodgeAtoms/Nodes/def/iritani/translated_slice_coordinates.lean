module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse
public import Mathlib.RingTheory.LaurentSeries

public noncomputable section

open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Given a commutative coefficient ring `R` and the restricted master mirror and target
coordinate families `T` and `target` with coefficients in `LaurentSeries R` on the same
finite signed slice, compose the target coordinates with the two-sided inverse of `T`,
restrict to the ordinary curve indices, reindex the Laurent exponents by the ramification
stride, and subtract the full origin series. This predicate specifies every coefficient of
the resulting translated family `f`. -/
@[blueprint "iritani_translated_slice_coordinates"]
def IsTranslatedSliceCoordinateFamily
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    (p : K → ZMod 2) (e : D →+ ℝ) (eW : W →+ ℝ)
    (curve : D → W) (stride : ℕ)
    (T target : K → 𝒮(p,eW,LaurentSeries R))
    (coords f : K → 𝒮(p,e,LaurentSeries R)) : Prop :=
  ∃ (V targetAtU : K → 𝒮(p,eW,LaurentSeries R)),
    IsAdmissibleCoordinateInverse p eW T V ∧
    (∀ i, NovikovSuperSubstitution p eW V (target i) (targetAtU i)) ∧
    (∀ i d m k, (((coords i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((targetAtU i).coeff (curve d)).coeff m).coeff (k / stride)
      else 0) ∧
    ∀ i, f i = coords i - TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((coords i).coeff 0).coeff 0))

end HodgeAtoms

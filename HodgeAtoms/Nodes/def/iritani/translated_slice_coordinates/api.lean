module
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
import all HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public noncomputable section

open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient description of IsTranslatedSliceCoordinateFamily. -/
theorem isTranslatedSliceCoordinateFamily_iff
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    (p : K → ZMod 2) (e : D →+ ℝ) (eW : W →+ ℝ)
    (curve : D → W) (stride : ℕ)
    (T target : K → 𝒮(p,eW,LaurentSeries R))
    (coords f : K → 𝒮(p,e,LaurentSeries R)) :
    IsTranslatedSliceCoordinateFamily p e eW curve stride T target coords f ↔
    ∃ (V targetAtU : K → 𝒮(p,eW,LaurentSeries R)),
    IsAdmissibleCoordinateInverse p eW T V ∧
    (∀ i, NovikovSuperSubstitution p eW V (target i) (targetAtU i)) ∧
    (∀ i d m k, (((coords i).coeff d).coeff m).coeff k =
      if (stride : ℤ) ∣ k then (((targetAtU i).coeff (curve d)).coeff m).coeff (k / stride)
      else 0) ∧
    ∀ i, f i = coords i - TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ (((coords i).coeff 0).coeff 0)) := by rfl

end HodgeAtoms

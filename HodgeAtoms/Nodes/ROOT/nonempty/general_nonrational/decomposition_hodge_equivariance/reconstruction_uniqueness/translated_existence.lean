module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.slice_ramification
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Construct the translated slice by substitution on the full cone before projection. -/
theorem exists_translatedSliceCoordinates
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    (p : K → ZMod 2) (e : D →+ ℝ) (eW : W →+ ℝ)
    (hfin : ∀ c : ℝ, {d : D | e d < c}.Finite)
    (curve : D → W) (stride : ℕ) (hs : 0 < stride)
    (T target V : K → 𝒮(p,eW,LaurentSeries R))
    (hinv : IsAdmissibleCoordinateInverse p eW T V)
    (hsub : ∀ x, ∃ y, NovikovSuperSubstitution p eW V x y) :
    ∃ coords : K → 𝒮(p,e,LaurentSeries R),
      IsTranslatedSliceCoordinateFamily p e eW curve stride T target coords
        (fun i => coords i - NovikovSeries.single 0
          (SuperMvPowerSeries.C p _ (((coords i).coeff 0).coeff 0))) := by
  choose U hU using fun i => hsub (target i)
  choose coords hc using fun i => novikovSuper_ramify_curve p e eW hfin curve stride hs (U i)
  exact ⟨coords, (isTranslatedSliceCoordinateFamily_iff p e eW curve stride T target coords _).mpr
    ⟨V, U, hinv, hU, hc, fun _ => rfl⟩⟩

end HodgeAtoms

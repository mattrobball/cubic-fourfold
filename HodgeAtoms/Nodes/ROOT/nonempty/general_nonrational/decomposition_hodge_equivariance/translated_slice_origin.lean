module

public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates.api
import HodgeAtoms.Nodes.«def».iritani.admissible_coordinate_inverse.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.origin

public noncomputable section

namespace HodgeAtoms
open TauCeti

local notation "Slice[" p "," e "," R "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id (LaurentSeries R) (LaurentSeries R))) _ e

/-- At the joint origin, inverse coordinate substitution disappears and only the Laurent
exponent reindexing remains in the coordinates before subtraction. -/
theorem IsTranslatedSliceCoordinateFamily.origin_coeff
    {R K D W : Type} [CommRing R] [LinearOrder K] [AddCommMonoid D] [AddCommMonoid W]
    {p : K → ZMod 2} {e : D →+ ℝ} {eW : W →+ ℝ} {curve : D → W} {stride : ℕ}
    {T target : K → Slice[p, eW, R]} {coords f : K → Slice[p, e, R]}
    (h : IsTranslatedSliceCoordinateFamily p e eW curve stride T target coords f)
    (hpos : ∀ d, d ≠ 0 → 0 < eW d) (hc : curve 0 = 0) (i : K) (k : ℤ) :
    (((coords i).coeff 0).coeff 0).coeff k =
      if (stride : ℤ) ∣ k then (((target i).coeff 0).coeff 0).coeff (k / stride) else 0 := by
  obtain ⟨V, U, hV, hsub, hcoeff, -⟩ :=
    (isTranslatedSliceCoordinateFamily_iff p e eW curve stride T target coords f).mp h
  have hzero := (isAdmissibleCoordinateInverse_iff p eW T V).mp hV
  have horigin := novikovSuperSubstitution_origin hpos (fun a => (hzero a).1) (hsub i)
  rw [hcoeff i 0 0 k, hc, horigin]

end HodgeAtoms

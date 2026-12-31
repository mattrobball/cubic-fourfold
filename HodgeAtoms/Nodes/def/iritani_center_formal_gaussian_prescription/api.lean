module
public import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
import all HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription
public section
namespace HodgeAtoms
/-- The center formal Gaussian prescription is its prefactor times the weighted
stationary Gaussian series with weights `1` and `r` copies of `-1`. -/
theorem iritaniCenterFormalGaussianPrescription_eq {R : Type*} [CommRing R]
    [Algebra ℚ R] (r : ℕ) (hr : 2 ≤ r) (z : Rˣ) (roots : Fin r → R)
    (prefactor f : LaurentSeries R)
    (hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0) :
    iritaniCenterFormalGaussianPrescription r hr z roots prefactor f =
      prefactor * weightedStationaryGaussianSeries
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 roots) hc z f := by
  rfl
end HodgeAtoms

module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import Mathlib.RingTheory.LaurentSeries

public section

namespace HodgeAtoms

/-- Iritani's center stationary transform of a restricted coefficient, in the local
ramified parameter `t = 1 / √(c_Z λ_j)`. The input is a Laurent series in `1 / λ`.
The output includes the specified branch prefactor; use `1` for the normalized
series. Taking the Gaussian moments at each degree in `t` evaluates only a polynomial in `u`. -/
@[blueprint "def.iritani_center_formal_gaussian_prescription"]
noncomputable def iritaniCenterFormalGaussianPrescription
    {R : Type*} [CommRing R] [Algebra ℚ R] (r : ℕ) (hr : 2 ≤ r)
    (z : Rˣ) (roots : Fin r → R) (prefactor f : LaurentSeries R) : LaurentSeries R := by
  let weights : Option (Fin r) → ℚˣ := fun i => i.elim 1 (fun _ => -1)
  have hc : (∑ i, (weights i : ℚ)) ≠ 0 := by
    simp [Fintype.sum_option, weights]
    have hrQ : (2 : ℚ) ≤ r := by exact_mod_cast hr
    linarith
  exact prefactor * weightedStationaryGaussianSeries weights (fun i => i.elim 0 roots) hc z f

end HodgeAtoms

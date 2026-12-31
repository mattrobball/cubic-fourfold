module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
public import Mathlib.RingTheory.Nilpotent.Exp

@[expose] public section

namespace HodgeAtoms

/-- Iritani's branch-zero stationary transform for a fixed divisor. An exceptional
divisor class selects the blowup component. The base at infinity has weight −1.
The polynomial variable is log S_Y and the Laurent variable is S_Y^(−1/c_Y). -/
@[blueprint "def.iritani_formal_gaussian_stationary_transform"]
noncomputable def iritaniFormalGaussianStationaryTransform
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : Rˣ)
    (exceptional : Option {D : R // IsNilpotent D}) (f : LaurentSeries R) :
    Polynomial (LaurentSeries R) := by
  let series (w : ℚˣ) (ρ : R) := LaurentSeries.contract 2
    (weightedStationaryGaussianSeries (fun _ : Unit => w) (fun _ => ρ)
      (by simp) z f) 0
  match exceptional with
  | none => exact -Polynomial.C (series (-1) 0)
  | some D =>
    let exponent := Polynomial.C (algebraMap R (LaurentSeries R) (D.val * (↑(z⁻¹) : R))) *
      Polynomial.X
    exact IsNilpotent.exp exponent * Polynomial.C (series 1 (-D.val))

end HodgeAtoms

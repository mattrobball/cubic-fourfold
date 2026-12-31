module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.RingTheory.NovikovSeries.Basic
import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import Mathlib.RingTheory.HahnSeries.Basic
public noncomputable section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)

/-- Two loop series with all equal loop coefficients are equal. -/
theorem loopCoeffHom_ext {K D : Type} [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    {a b : 𝒮(p,e,A∞)} (h : ∀ z : ℤ, loopCoeffHom p e z a = loopCoeffHom p e z b) : a = b := by
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  apply HahnSeries.ext
  funext k
  apply LaurentPolynomial.ext
  intro z
  have hz := congrArg (fun s : 𝒮(p,e,LaurentSeries ℂ) => ((s.coeff d).coeff m).coeff k) (h z)
  rwa [loopCoeffHom_coeff, loopCoeffHom_coeff] at hz

end HodgeAtoms

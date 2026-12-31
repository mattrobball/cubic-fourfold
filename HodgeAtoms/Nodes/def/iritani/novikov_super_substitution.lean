module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public noncomputable section

namespace HodgeAtoms

/-- Coefficientwise admissible substitution in the native Novikov/signed-series
ring. Each coefficient sum must have finite nonzero support before summation. -/
@[blueprint "novikov_super_substitution"]
def NovikovSuperSubstitution
    {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (f out : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy) : Prop :=
  ∀ d n,
    let term (t : D × (K →₀ ℕ)) : L :=
      (f.coeff t.1).coeff t.2 *
        (((TauCeti.NovikovSeries.single t.1 1) *
          (((t.2.support.sort).map fun i => V i ^ t.2 i).prod)).coeff d).coeff n
    (Function.support term).Finite ∧ (out.coeff d).coeff n = ∑ᶠ t, term t

end HodgeAtoms

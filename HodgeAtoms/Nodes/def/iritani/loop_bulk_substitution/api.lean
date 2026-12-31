module
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
import all HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public noncomputable section

open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Coefficient description of IsLoopBulkSubstitution. -/
theorem isLoopBulkSubstitution_iff
    {K D R : Type} [LinearOrder K] [AddCommMonoid D] [CommRing R]
    (p : K → ZMod 2) (e : D →+ ℝ) (u : K → 𝒮(p,e,LaurentSeries R))
    (a b : 𝒮(p,e,LaurentSeries (LaurentPolynomial R))) :
    IsLoopBulkSubstitution p e u a b ↔
    ∀ z : ℤ, ∃ az bz : 𝒮(p,e,LaurentSeries R),
    (∀ d m k, ((az.coeff d).coeff m).coeff k = (((a.coeff d).coeff m).coeff k).coeff z ∧
      ((bz.coeff d).coeff m).coeff k = (((b.coeff d).coeff m).coeff k).coeff z) ∧
    NovikovSuperSubstitution p e u az bz := by rfl

end HodgeAtoms

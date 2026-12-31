module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent

public noncomputable section

open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Let `R` be a commutative ring. Admissible bulk substitution over `R` into an
energy-completed series of ramified Laurent series of loop Laurent polynomials over `R`,
with scalar bulk arguments over `R`. At each integer loop degree the input and output
coefficients are the corresponding scalar series over `R` and satisfy the ordered signed
Novikov substitution formula. -/
@[blueprint "iritani_loop_substitution"]
def IsLoopBulkSubstitution
    {K D R : Type} [LinearOrder K] [AddCommMonoid D] [CommRing R]
    (p : K → ZMod 2) (e : D →+ ℝ) (u : K → 𝒮(p,e,LaurentSeries R))
    (a b : 𝒮(p,e,LaurentSeries (LaurentPolynomial R))) : Prop :=
  ∀ z : ℤ, ∃ az bz : 𝒮(p,e,LaurentSeries R),
    (∀ d m k, ((az.coeff d).coeff m).coeff k = (((a.coeff d).coeff m).coeff k).coeff z ∧
      ((bz.coeff d).coeff m).coeff k = (((b.coeff d).coeff m).coeff k).coeff z) ∧
    NovikovSuperSubstitution p e u az bz

end HodgeAtoms

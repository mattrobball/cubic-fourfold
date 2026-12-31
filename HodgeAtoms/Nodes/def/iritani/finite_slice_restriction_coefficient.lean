module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Finsupp
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finsupp.Weight

public noncomputable section

namespace HodgeAtoms

/-- Restrict a coefficient family along a finite linear slice. The products are
ordered in the source frame and computed in TauCeti's signed series algebra. -/
@[blueprint "finite_slice_restriction_coefficient"]
def finiteSliceRestrictionCoefficient
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (parity : K → ZMod 2) (c : K → J →₀ ℂ)
    (f : (J →₀ ℕ) → M) (n : K →₀ ℕ) : M := by
  classical
  let support := Finset.univ.biUnion fun α => (c α).support
  let linear (j : J) : TauCeti.SuperMvPowerSeries parity (AlgHom.id ℂ ℂ) :=
    ∑ α, (c α j) • TauCeti.SuperMvPowerSeries.X parity (AlgHom.id ℂ ℂ) α
  exact ∑ m ∈ (support.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n),
    (((m.support.sort).map fun j => linear j ^ m j).prod).coeff n • f m

end HodgeAtoms

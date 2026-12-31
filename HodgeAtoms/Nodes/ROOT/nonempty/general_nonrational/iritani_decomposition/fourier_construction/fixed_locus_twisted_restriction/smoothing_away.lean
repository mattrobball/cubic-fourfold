module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Algebra.Regular.SMul
import Hironaka.Algebra.Local.Regular
import StacksFrontier.RingTheory.Localization.AwayToAtPrime

public section
namespace HodgeAtoms

/-- On a regular base, a smoothing parameter with nonzero germ is regular
on some principal neighbourhood of the specified prime. -/
theorem bigJFixed_smoothing_away {R : Type*} [CommRing R] [IsRegularRing R]
    (t : R) (P : Ideal R) [P.IsPrime] (h : algebraMap R (Localization.AtPrime P) t ≠ 0) :
    ∃ f : R, f ∉ P ∧ IsSMulRegular (Localization.Away f)
      (algebraMap R (Localization.Away f) t) := by
  obtain ⟨f,hf,hj⟩ :=
    Stacks.exists_injective_localizationAwayToAtPrime_of_isNoetherianRing P
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    IsRegularRing.isRegularLocalRing_localization P
  have : IsDomain (Localization.AtPrime P) := IsLocalRing.isDomain_of_isRegularLocalRing _
  have : IsDomain (Localization.Away f) :=
    Function.Injective.isDomain (Stacks.localizationAwayToAtPrime f P hf) hj
  refine ⟨f,hf,(isRegular_iff_ne_zero.mpr ?_).isSMulRegular⟩
  intro he
  obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f)
    (Localization.Away f) t).mp he
  exact h ((IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P) t).mpr
    ⟨⟨s, Submonoid.powers_le.mpr (show f ∈ P.primeCompl from hf) s.property⟩,hs⟩)

end HodgeAtoms

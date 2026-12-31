module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.RingTheory.Localization.Module

public section

namespace HodgeAtoms

universe u

/-- Every element of the localization of a module at a submonoid `S` (shrunk to
universe `u`) is a scalar multiple, over the localization ring, of a fraction
with denominator `1`. Used to build a trivialization of a localized invertible
module and to pin down a localized functional. -/
theorem weaklyRegularTopExtLocalizedFamily_localizedGeneration
    {A : Type u} [CommRing A] (S : Submonoid A)
    {M : Type u} [AddCommGroup M] [Module A M] :
    ∀ z : Shrink.{u} (LocalizedModule S M), ∃ (q : M) (a : Localization S),
      z = a • (Shrink.linearEquiv (Localization S) (LocalizedModule S M)).symm
        (LocalizedModule.mk q 1) := by
  intro z
  obtain ⟨q, s, hs⟩ : ∃ (q : M) (s : S),
      LocalizedModule.mk q s =
        (Shrink.linearEquiv (Localization S) (LocalizedModule S M)) z :=
    LocalizedModule.induction_on (β := fun zz => ∃ (q : M) (s : S),
      LocalizedModule.mk q s = zz) (fun q s => ⟨q, s, rfl⟩) _
  have hunit : IsUnit (algebraMap A (Localization S) (s : A)) :=
    (IsLocalization.algebraMap_isUnit_iff S).mpr ⟨(s : A), s.property, dvd_refl _⟩
  obtain ⟨u, hu⟩ := hunit
  refine ⟨q, ((u⁻¹ : (Localization S)ˣ) : Localization S), ?_⟩
  apply (Shrink.linearEquiv (Localization S) (LocalizedModule S M)).injective
  rw [map_smul, LinearEquiv.apply_symm_apply, ← hs]
  have hsmul : (algebraMap A (Localization S) (s : A)) •
      LocalizedModule.mk q s = LocalizedModule.mk q 1 := by
    rw [IsScalarTower.algebraMap_smul, LocalizedModule.smul'_mk]
    exact LocalizedModule.mk_cancel s q
  rw [← hu] at hsmul
  rw [← hsmul, smul_smul]
  simp

end HodgeAtoms

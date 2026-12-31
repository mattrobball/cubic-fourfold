module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Localization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.NonvanishingGradedHom

public section

namespace HodgeAtoms

universe u

/-- Descent of equality of two module elements through localization at powers of
`g`: if their images under `LocalizedModule.mk · 1` agree, some power of `g`
kills their difference. Extracted from muse-1216-8ffi uniqueness. -/
theorem weaklyRegularTopExtLocalizedFamily_localizedEqZero
    {A : Type u} [CommRing A] (g : A) {M : Type u} [AddCommGroup M] [Module A M]
    (a b : M)
    (hEq : LocalizedModule.mk a (1 : Submonoid.powers g) =
      LocalizedModule.mk b (1 : Submonoid.powers g)) :
    ∃ k : ℕ, g ^ k • (a + (-1 : A) • b) = 0 := by
  set S : Submonoid A := Submonoid.powers g
  have hz0 : LocalizedModule.mk (a + (-1 : A) • b) (1 : S) = 0 := by
    change (LocalizedModule.mkLinearMap S M) (a + (-1 : A) • b) = 0
    have hEq' : (LocalizedModule.mkLinearMap S M) a =
        (LocalizedModule.mkLinearMap S M) b := hEq
    rw [map_add, map_smul, hEq', neg_one_smul A, add_neg_cancel]
  obtain ⟨k, hk⟩ :=
    (Stacks.SheafOfModules.localizedModule_mk_eq_zero_iff _ _ _).mp hz0
  exact ⟨k, hk⟩

end HodgeAtoms

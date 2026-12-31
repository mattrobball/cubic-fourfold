module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass

public section

open CategoryTheory

namespace HodgeAtoms

/-- Tau Ceti's isomorphism from singular homology with coefficients `ULift ℤ` to singular homology
with coefficients `ℤ` is the one induced by the `ℤ`-linear isomorphism `ULift ℤ ≃ ℤ`. -/
@[blueprint "ulift_int_homology_iso_eq_map_iso"]
theorem uliftIntHomologyIso_eq_mapIso (X : TopCat.{0}) (n : ℕ) :
    TauCeti.uliftIntHomologyIso X n =
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso
        (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso).app X := by
  have h : TauCeti.uliftIntIso.hom = (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso.hom := by
    ext x
    exact TauCeti.uliftIntIso_hom_apply x
  apply Iso.ext
  rw [TauCeti.uliftIntHomologyIso_hom, h]
  rfl

end HodgeAtoms

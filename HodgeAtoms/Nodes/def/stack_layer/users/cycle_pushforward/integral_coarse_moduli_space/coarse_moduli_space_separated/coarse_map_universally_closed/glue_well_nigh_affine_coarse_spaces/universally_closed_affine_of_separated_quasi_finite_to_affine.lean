module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A universally closed morphism to any scheme is affine when the source also has a
separated, locally of finite type, locally quasi-finite morphism to an affine scheme:
the graph in the product is proper and locally quasi-finite, hence finite, and the
given morphism is its composite with the first projection. -/
@[blueprint "universally_closed_affine_of_separated_quasi_finite_to_affine"]
theorem universallyClosed_isAffineHom_of_isSeparated_locallyQuasiFinite_to_affine
    {S M V : Scheme.{u}} {σ : S ⟶ M} {g : S ⟶ V}
    [UniversallyClosed σ] [IsSeparated g] [LocallyOfFiniteType g]
    [LocallyQuasiFinite g] (hV : IsAffine V) :
    IsAffineHom σ := by
  haveI : IsAffine V := hV
  let δ : S ⟶ M ⨯ V := prod.lift σ g
  have hδσ : δ ≫ prod.fst = σ := prod.lift_fst σ g
  have hδg : δ ≫ prod.snd = g := prod.lift_snd σ g
  haveI : IsAffineHom (prod.fst : M ⨯ V ⟶ M) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasBinaryProduct' M V).flip (by infer_instance)
  haveI : UniversallyClosed (δ ≫ prod.fst) := by
    rw [hδσ]; infer_instance
  haveI : UniversallyClosed δ := UniversallyClosed.of_comp_of_isSeparated δ prod.fst
  haveI : IsSeparated (δ ≫ prod.snd) := by
    rw [hδg]; infer_instance
  haveI : IsSeparated δ := IsSeparated.of_comp δ prod.snd
  haveI : LocallyOfFiniteType (δ ≫ prod.snd) := by
    rw [hδg]; infer_instance
  haveI : LocallyOfFiniteType δ := locallyOfFiniteType_of_comp δ prod.snd
  haveI : LocallyQuasiFinite (δ ≫ prod.snd) := by
    rw [hδg]; infer_instance
  haveI : LocallyQuasiFinite δ := LocallyQuasiFinite.of_comp δ prod.snd
  haveI : IsProper δ := ⟨⟩
  haveI : IsFinite δ := IsFinite.of_isProper_of_locallyQuasiFinite δ
  haveI : IsAffineHom (δ ≫ prod.fst) := by infer_instance
  rwa [hδσ] at this

end HodgeAtoms.Stack

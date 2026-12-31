module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism

/-! # A universally closed surjective monomorphism of schemes into an affine scheme has affine source

A monomorphism of schemes is universally injective (its diagonal is an isomorphism, so the two
projections of the self product agree); with surjectivity and universal closedness it is a
universal homeomorphism. Universal homeomorphisms are affine, so the source of a universally
closed surjective monomorphism into an affine scheme is affine. (Stacks Project,
Morphisms, Lemma 29.46.5, used in the uniqueness paragraph of Tag 0DUR.)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A universally closed surjective monomorphism of schemes into an affine scheme has affine source. -/
@[blueprint "well_nigh_affine_coarse_spaces_surj_mono_affine"]
theorem wellNighAffine_coarse_spaces_surj_mono_affine (E U : Scheme.{u}) (ι : E ⟶ U)
    (hMono : CategoryTheory.Mono ι) (hsurj : Surjective ι)
    (hclosed : UniversallyClosed ι) (hU : IsAffine U) :
    IsAffine E := by
  have : CategoryTheory.Mono ι := hMono
  have : UniversallyClosed ι := hclosed
  have : Surjective ι := hsurj
  have : IsAffine U := hU
  have : TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism ι :=
    (TauCeti.AlgebraicGeometry.isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective ι).mpr
      ⟨inferInstance, inferInstance, inferInstance⟩
  exact isAffine_of_isAffineHom ι

end HodgeAtoms.Stack

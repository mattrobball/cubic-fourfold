module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

@[expose] public section

namespace HodgeAtoms

universe u

/-- Let `A` be an `ℕ`-graded algebra over a commutative ring `K`, and let `I` and `J` be equal
homogeneous ideals of `A`. Then the graded quotients `A/J` and `A/I` are identified by mutually
inverse graded ring homomorphisms sending the class of `r` to the class of `r`, and both maps
satisfy the irrelevant-ideal condition needed to induce morphisms on `Proj`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.graded_quotient_inverse"]
theorem exists_gradedQuotient_inverse {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] (I J : Ideal A)
    (hI : Ideal.IsHomogeneous 𝒜 I) (hJ : Ideal.IsHomogeneous 𝒜 J) (hJI : J = I) :
    letI : GradedRing (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    letI : GradedRing (TauCeti.GradedAlgebra.quotientPiece 𝒜 J) :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ
    ∃ (α : TauCeti.GradedAlgebra.quotientPiece 𝒜 J →+*ᵍ
          TauCeti.GradedAlgebra.quotientPiece 𝒜 I)
      (β : TauCeti.GradedAlgebra.quotientPiece 𝒜 I →+*ᵍ
          TauCeti.GradedAlgebra.quotientPiece 𝒜 J)
      (_ : HomogeneousIdeal.irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) ≤
        (HomogeneousIdeal.irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 J)).map α)
      (_ : HomogeneousIdeal.irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 J) ≤
        (HomogeneousIdeal.irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 I)).map β),
      (∀ r : A, α.toRingHom (Ideal.Quotient.mk J r) = Ideal.Quotient.mk I r) ∧
      (∀ r : A, β.toRingHom (Ideal.Quotient.mk I r) = Ideal.Quotient.mk J r) ∧
      α.comp β = GradedRingHom.id _ ∧ β.comp α = GradedRingHom.id _ := by
  subst hJI
  exact ⟨GradedRingHom.id _, GradedRingHom.id _, by simp, by simp,
    fun _ => rfl, fun _ => rfl, rfl, rfl⟩

end HodgeAtoms

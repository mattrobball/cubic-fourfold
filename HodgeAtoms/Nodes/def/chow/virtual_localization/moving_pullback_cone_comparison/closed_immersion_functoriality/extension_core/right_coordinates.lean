module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.initial_form
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.double_division

public import Mathlib.Algebra.MvPolynomial.CommRing
public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- The right graded conormal chart agrees with the restriction of the two families of divided coordinates along the corresponding axis quotient. -/
theorem coneSpecialization_rightCoordinates {R G P σ τ : Type} [CommRing R] [CommRing G] [CommRing P]
    (I J : Ideal R) (α : σ → R) (β : τ → R)
    (ha : ∀ i, α i ∈ J) :
    let B := (nestedIdeal I J).extendedReesAlgebra
    let u := tInv (nestedIdeal I J)
    let v := algebraMap I.extendedReesAlgebra B (tInv I)
    let ι := (algebraMap I.extendedReesAlgebra B).comp (algebraMap R I.extendedReesAlgebra)
    let L : Ideal B := Ideal.span {u,v}
    let Q := MvPolynomial (σ ⊕ τ) (R ⧸ J)
    ∀ (x : σ → B) (y : τ → B) (t : Q →+* (B ⧸ L)),
      (∀ i, v * (u * x i) = ι (α i)) →
      (∀ j, u * y j = ι (β j)) →
      (∀ r, t (MvPolynomial.C (Ideal.Quotient.mk J r)) = Ideal.Quotient.mk L (ι r)) →
      (∀ i, t (MvPolynomial.X (.inl i)) = Ideal.Quotient.mk L (x i)) →
      (∀ j, t (MvPolynomial.X (.inr j)) = Ideal.Quotient.mk L (y j)) →
    ∀ (e : B ≃+* (initialIdeal I J).extendedReesAlgebra),
      (∀ r, e (ι r) = algebraMap J.extendedReesAlgebra _ (algebraMap R J.extendedReesAlgebra r)) →
      e v = tInv (initialIdeal I J) →
      e u = algebraMap J.extendedReesAlgebra _ (tInv J) →
    ∀ (π : J.extendedReesAlgebra →+* G) (A : Ideal G)
      (φ : (initialIdeal I J).extendedReesAlgebra →+* A.extendedReesAlgebra),
      (∀ a, φ (algebraMap J.extendedReesAlgebra _ a) = algebraMap G _ (π a)) →
      φ (tInv (initialIdeal I J)) = tInv A →
    ∀ (d : (B ⧸ L) →+* A.AssociatedGraded),
      (∀ z, d (Ideal.Quotient.mk L z) = toAssociatedGraded A (φ (e z))) →
    ∀ (K : Ideal P) (f : P →+* G) (hf : K ≤ A.comap f) (c : Q →+* K.AssociatedGraded),
      (∀ r, ∃ b : P, f b = π (algebraMap R J.extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk J r)) = algebraMap P K.AssociatedGraded b) →
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv J * z = algebraMap R J.extendedReesAlgebra (α i) → f b = π z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) →
      (∀ j, β j ∈ J) →
      (∀ j, ∃ b : P, (∀ z, tInv J * z = algebraMap R J.extendedReesAlgebra (β j) → f b = π z) ∧
        c (MvPolynomial.X (.inr j)) = algebraMap P K.AssociatedGraded b) →
      (Ideal.AssociatedGraded.map f hf).comp c = d.comp t := by
  intro B u v ι L Q x y t hx hy tc tx ty e ec ev eu π A φ hc ht d hd K f hf c cc cx hb cy
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, fb, cb⟩ := cc r
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, tc, hd, Ideal.AssociatedGraded.map_algebraMap,
      fb, ec, hc, AlgHom.commutes]
  rintro (i | j)
  · obtain ⟨b, mb, fb, cb⟩ := cx i
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, tx, hd, Ideal.AssociatedGraded.map_mk]
    have ex := congrArg e (hx i)
    rw [map_mul, map_mul, eu, ev, ec, mul_left_comm] at ex
    obtain ⟨z, hz, ez⟩ := coneSpecialization_doubleDivision J (initialIdeal I J) A π φ hc
      (α i) (ha i) _ ex
    have hh : tInv A * φ (e (x i)) = algebraMap G _ (f b) := by
      rw [← ht, ← map_mul, ez, fb z hz]
    exact (coneSpecialization_initialForm A (f b) (hf mb) _ hh).symm
  · obtain ⟨b, fb, cb⟩ := cy j
    have ey := congrArg e (hy j)
    rw [map_mul, eu, ec] at ey
    obtain ⟨z, hz, ez⟩ := coneSpecialization_doubleDivision J (initialIdeal I J) A π φ hc
      (β j) (hb j) _ ey
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, ty, hd, Ideal.AssociatedGraded.map_algebraMap,
      ez, fb z hz, AlgHom.commutes]

end HodgeAtoms.Stack

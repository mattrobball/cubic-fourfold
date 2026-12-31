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

/-- The left graded conormal chart agrees with the restriction of the two families of divided coordinates along the corresponding axis quotient. -/
theorem coneSpecialization_leftCoordinates {R G P σ τ : Type} [CommRing R] [CommRing G] [CommRing P]
    (I J : Ideal R) (α : σ → R) (β : τ → R)
    (ha : ∀ i, α i ∈ I) :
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
    ∀ (π : I.extendedReesAlgebra →+* G) (A : Ideal G)
      (φ : (nestedIdeal I J).extendedReesAlgebra →+* A.extendedReesAlgebra),
      (∀ a, φ (algebraMap I.extendedReesAlgebra _ a) = algebraMap G _ (π a)) →
      φ (tInv (nestedIdeal I J)) = tInv A →
    ∀ (d : (B ⧸ L) →+* A.AssociatedGraded),
      (∀ z, d (Ideal.Quotient.mk L z) = toAssociatedGraded A (φ z)) →
    ∀ (K : Ideal P) (f : P →+* G) (hf : K ≤ A.comap f) (c : Q →+* K.AssociatedGraded),
      (∀ r, ∃ b : P, f b = π (algebraMap R I.extendedReesAlgebra r) ∧
        c (MvPolynomial.C (Ideal.Quotient.mk J r)) = algebraMap P K.AssociatedGraded b) →
      (∀ i, ∃ (b : P) (_hb : b ∈ K), (∀ z, tInv I * z = algebraMap R I.extendedReesAlgebra (α i) → f b = π z) ∧
        c (MvPolynomial.X (.inl i)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) →
      (∀ j, ∃ (b : P) (_hb : b ∈ K), f b = π (algebraMap R I.extendedReesAlgebra (β j)) ∧
        c (MvPolynomial.X (.inr j)) = Ideal.AssociatedGraded.mk K 1 ⟨b, by simpa using _hb⟩) →
      (Ideal.AssociatedGraded.map f hf).comp c = d.comp t := by
  intro B u v ι L Q x y t hx hy tc tx ty π A φ hc ht d hd K f hf c cc cx cy
  apply MvPolynomial.ringHom_ext
  · intro a
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨b, fb, cb⟩ := cc r
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, tc, hd, Ideal.AssociatedGraded.map_algebraMap,
      fb, RingHom.comp_apply, hc, AlgHom.commutes]
  rintro (i | j)
  · obtain ⟨b, mb, fb, cb⟩ := cx i
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, tx, hd, Ideal.AssociatedGraded.map_mk]
    obtain ⟨z, hz, ez⟩ := coneSpecialization_doubleDivision I (nestedIdeal I J) A π φ hc
      (α i) (ha i) _ (hx i)
    have hh : tInv A * φ (x i) = algebraMap G _ (f b) := by
      rw [← ht, ← map_mul, ez, fb z hz]
    exact (coneSpecialization_initialForm A (f b) (hf mb) _ hh).symm
  · obtain ⟨b, mb, fb, cb⟩ := cy j
    rw [RingHom.comp_apply, RingHom.comp_apply, cb, ty, hd, Ideal.AssociatedGraded.map_mk]
    have hh : tInv A * φ (y j) = algebraMap G _ (f b) := by
      change φ u = _ at ht
      rw [← ht, ← map_mul, hy, RingHom.comp_apply, hc, fb]
    exact (coneSpecialization_initialForm A (f b) (hf mb) _ hh).symm

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Smooth coordinates with the same divisors differ by units

Let `V` be an affine integral scheme with two smooth morphisms `a`, `a'` to affine space over a
domain. If, for each coordinate, the two pulled back coordinate functions vanish at the same
points, then they differ by a unit of `Γ(V)`.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- In a domain, two elements generating radical ideals with the same zero locus are associated. -/
private lemma associated_of_isRadical {A : Type*} [CommRing A] [IsDomain A] {f g : A}
    (hf : (Ideal.span {f}).IsRadical) (hg : (Ideal.span {g}).IsRadical)
    (h : PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen g) : Associated f g := by
  rw [← Ideal.span_singleton_eq_span_singleton]
  apply le_antisymm
  · rw [Ideal.span_singleton_le_iff_mem, ← hg.radical]
    exact (PrimeSpectrum.basicOpen_le_basicOpen_iff f g).1 h.le
  · rw [Ideal.span_singleton_le_iff_mem, ← hf.radical]
    exact (PrimeSpectrum.basicOpen_le_basicOpen_iff g f).1 h.ge

/-- The pullback of a coordinate under a smooth morphism from an affine scheme to affine space over
a domain generates a radical ideal. -/
private lemma isRadical_span_coord {n R : Type} [CommRing R] [IsDomain R] {V : Scheme.{0}}
    [IsAffine V] (a : V ⟶ 𝔸(n; Spec (.of R))) [Smooth a] (r : n) :
    (Ideal.span {a.appTop (AffineSpace.coord _ r)}).IsRadical := by
  let b : V ⟶ Spec (.of (MvPolynomial n R)) := a ≫ (AffineSpace.SpecIso n (.of R)).hom
  have hb : Smooth b := inferInstance
  let φ : MvPolynomial n R →+* Γ(V, ⊤) := ((Scheme.ΓSpecIso _).inv ≫ b.appTop).hom
  have hφ : φ.Smooth := by
    have h1 : (b.appTop).hom.Smooth := (HasRingHomProperty.iff_of_isAffine (P := @Smooth)).1 hb
    exact (RingHom.Smooth.respectsIso.2 b.appTop.hom
      (Scheme.ΓSpecIso (.of (MvPolynomial n R))).symm.commRingCatIsoToRingEquiv h1)
  have hX : φ (MvPolynomial.X r) = a.appTop (AffineSpace.coord _ r) := by
    show b.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X r)) = _
    rw [← AffineSpace.SpecIso_inv_appTop_coord (n := n) (.of R) r, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop]
    simp [b]
  let := φ.toAlgebra
  have : Algebra.Smooth (MvPolynomial n R) Γ(V, ⊤) := hφ.toAlgebra
  have : (Ideal.span {(MvPolynomial.X r : MvPolynomial n R)}).IsPrime :=
    (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero r)).2 MvPolynomial.prime_X
  have h := TauCeti.isReduced_quotient_map_of_smooth (MvPolynomial n R) Γ(V, ⊤)
    (Ideal.span {(MvPolynomial.X r : MvPolynomial n R)})
  rw [Ideal.map_span, Set.image_singleton, ← Ideal.isRadical_iff_quotient_reduced] at h
  rw [← hX]
  exact h

/-- Let `a` and `a'` be smooth morphisms from an affine integral scheme to affine spaces over a
domain. If a coordinate of `a` and a coordinate of `a'` vanish at the same points, they differ by a
unit. -/
theorem associated_coord_of_zeroLocus {n n' R : Type} [CommRing R] [IsDomain R] {V : Scheme.{0}}
    [IsAffine V] [IsIntegral V] (a : V ⟶ 𝔸(n; Spec (.of R))) (a' : V ⟶ 𝔸(n'; Spec (.of R)))
    [Smooth a] [Smooth a'] {r : n} {r' : n'}
    (h : ∀ x : V, a x ∈ (𝔸(n; Spec (.of R))).zeroLocus (U := ⊤) {AffineSpace.coord _ r} ↔
      a' x ∈ (𝔸(n'; Spec (.of R))).zeroLocus (U := ⊤) {AffineSpace.coord _ r'}) :
    Associated (a.appTop (AffineSpace.coord _ r)) (a'.appTop (AffineSpace.coord _ r')) := by
  apply associated_of_isRadical (isRadical_span_coord a r) (isRadical_span_coord a' r')
  have hV : V.basicOpen (a.appTop (AffineSpace.coord _ r)) =
      V.basicOpen (a'.appTop (AffineSpace.coord _ r')) := by
    have h1 := Scheme.preimage_basicOpen a (AffineSpace.coord (Spec (.of R)) r)
    have h2 := Scheme.preimage_basicOpen a' (AffineSpace.coord (Spec (.of R)) r')
    refine h1.symm.trans (Eq.trans ?_ h2)
    ext x
    have := h x
    rw [Scheme.zeroLocus_singleton, Scheme.zeroLocus_singleton] at this
    exact not_iff_not.1 this
  have hs : Function.Surjective V.toSpecΓ := V.isoSpec.hom.homeomorph.surjective
  ext y
  obtain ⟨x, rfl⟩ := hs y
  have h1 := congrArg (x ∈ ·) (V.toSpecΓ_preimage_basicOpen (a.appTop (AffineSpace.coord _ r)))
  have h2 := congrArg (x ∈ ·) (V.toSpecΓ_preimage_basicOpen (a'.appTop (AffineSpace.coord _ r')))
  exact (iff_of_eq h1).trans ((iff_of_eq (congrArg (x ∈ ·) hV)).trans (iff_of_eq h2).symm)

/-- Two smooth morphisms from an affine integral scheme to affine space over a domain, whose
coordinates vanish at the same points, have coordinates that differ by units. -/
theorem exists_units_coord_of_zeroLocus {n R : Type} [CommRing R] [IsDomain R] {V : Scheme.{0}}
    [IsAffine V] [IsIntegral V] (a a' : V ⟶ 𝔸(n; Spec (.of R))) [Smooth a] [Smooth a']
    (h : ∀ (r : n) (x : V),
      a x ∈ (𝔸(n; Spec (.of R))).zeroLocus (U := ⊤) {AffineSpace.coord _ r} ↔
        a' x ∈ (𝔸(n; Spec (.of R))).zeroLocus (U := ⊤) {AffineSpace.coord _ r}) :
    ∃ u : n → Γ(V, ⊤)ˣ, ∀ r,
      a'.appTop (AffineSpace.coord _ r) = u r * a.appTop (AffineSpace.coord _ r) := by
  choose u hu using fun r => associated_coord_of_zeroLocus a a' (h r)
  exact ⟨u, fun r => by rw [← hu r, mul_comm]⟩

end HodgeAtoms

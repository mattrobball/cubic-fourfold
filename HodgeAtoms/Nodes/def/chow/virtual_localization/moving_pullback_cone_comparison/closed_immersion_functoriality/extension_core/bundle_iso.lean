module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.MvPolynomial.CommRing

public section
open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The affine isomorphism defined by polynomial coordinates lies over
the chosen base isomorphism and evaluates all coordinates by pullback. -/
theorem coneSpecialization_bundleIso {R σ : Type} [CommRing R]
    {U Y : Scheme.{0}} [IsAffine U] [IsAffine Y] (p : Y ⟶ U) (k : R ≃+* Γ(U, ⊤)) :
    letI := (p.appTop.hom.comp k.toRingHom).toAlgebra
    ∀ (e : MvPolynomial σ R ≃ₐ[R] Γ(Y, ⊤)),
      let h := Spec.map (CommRingCat.ofHom k.symm.toRingHom) ≫ U.isoSpec.inv
      let a := Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ Y.isoSpec.inv
      let π := Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := σ) (R := R)))
      IsIso h ∧ IsIso a ∧ IsPullback a π p h ∧
      ∀ (T : Scheme.{0}) (y : T ⟶ Spec (.of (MvPolynomial σ R))) (q : MvPolynomial σ R),
        (y ≫ a).appTop (e q) = y.appTop ((Scheme.ΓSpecIso _).inv q) := by
  let := (p.appTop.hom.comp k.toRingHom).toAlgebra
  intro e h a π
  have hi : IsIso h := by
    have : IsIso (CommRingCat.ofHom k.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr k.symm.bijective
    unfold h
    infer_instance
  have ai : IsIso a := by
    have : IsIso (CommRingCat.ofHom e.symm.toRingHom) :=
      (ConcreteCategory.isIso_iff_bijective _).mpr e.symm.bijective
    unfold a
    infer_instance
  refine ⟨hi, ai, IsPullback.of_horiz_isIso ⟨?_⟩, ?_⟩
  · unfold a π h
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
      ← Spec.map_comp, ← Category.assoc, ← Spec.map_comp]
    apply congrArg (· ≫ U.isoSpec.inv)
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    change e.symm (p.appTop r) = MvPolynomial.C (k.symm r)
    apply e.symm_apply_eq.mpr
    change p.appTop r = e (algebraMap R _ (k.symm r))
    rw [e.commutes]
    change p.appTop r = p.appTop (k (k.symm r))
    rw [k.apply_symm_apply]
  · intro T y q
    have hh : Y.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(Y, ⊤)).inv := by
      rw [← cancel_mono Y.isoSpec.hom.appTop, ← Scheme.Hom.comp_appTop, Iso.hom_inv_id]
      change Scheme.Hom.appTop (𝟙 Y) = _ ≫ Y.toSpecΓ.appTop
      rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      rfl
    unfold a
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, hh, ← Scheme.ΓSpecIso_inv_naturality]
    change y.appTop ((Scheme.ΓSpecIso _).inv (e.symm (e q))) = _
    rw [e.symm_apply_apply]
end HodgeAtoms.Stack

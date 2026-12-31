module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Scaling
import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.projectiveLine

namespace HodgeAtoms

universe u

variable (R : Type u) [CommRing R]

/-- Over an `R`-algebra `A`, the Laurent scaling family at the parameter given by
`f : R[t,t⁻¹] →+* A` is the scaling by the unit `f t` of the projective line over `A`. -/
theorem scaling_lift_baseChange (A : Type u) [CommRing A] [Algebra R A]
    (f : LaurentPolynomial R →+* A)
    (hf : f.comp (algebraMap R (LaurentPolynomial R)) = algebraMap R A)
    (t : Aˣ) (ht : (t : A) = f (LaurentPolynomial.T 1))
    (h : baseChangeProjection R A ≫ (projectiveLine R ↘ Spec (.of R)) =
      ((projectiveLine A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom f)) ≫
        scalingToBase R) :
    pullback.lift (baseChangeProjection R A)
        ((projectiveLine A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom f)) h ≫
          scaling R =
      (scalingBy A t).hom ≫ baseChangeProjection R A := by
  apply TauCeti.ext_of_isSchemeTheoreticallyDominant (polynomialChartι A 1)
    (projectiveLine R ↘ Spec (.of R))
  · rw [Category.assoc, scaling_over, pullback.lift_fst_assoc, Category.assoc,
      (isPullback_baseChangeProjection R A).w, scalingBy_hom_over_assoc]
  · have hC : (Polynomial.C.comp f).comp (algebraMap R (LaurentPolynomial R)) =
        (Polynomial.C : A →+* A[X]).comp (algebraMap R A) := by
      rw [RingHom.comp_assoc, hf]
    have hlift : polynomialChartι A 1 ≫
          pullback.lift (baseChangeProjection R A)
            ((projectiveLine A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom f)) h =
        pullback.lift
          (polynomialPoint R
            ((Polynomial.C.comp f).comp (algebraMap R (LaurentPolynomial R))) 1 Polynomial.X)
          (Spec.map (CommRingCat.ofHom (Polynomial.C.comp f)))
          (by rw [polynomialPoint_over, ← Spec.map_comp]; rfl) := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hC,
          ← polynomialPoint_comp_baseChangeProjection, polynomialPoint_X]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd,
          polynomialChartι_over_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          Polynomial.algebraMap_eq]
    rw [← Category.assoc, hlift, polynomialPoint_scaling, ← Category.assoc,
      ← polynomialPoint_X (R := A), polynomialPoint_comp_scalingBy,
      polynomialPoint_comp_baseChangeProjection, hC, RingHom.comp_apply, ← ht]

/-- A morphism from a scheme `Z` to an affine scheme is `Z ⟶ Spec Γ(Z, ⊤)` followed by
`Spec` of its global-sections map. -/
theorem eq_toSpecΓ_comp_specMap_appTop {Z : Scheme.{u}} {B : CommRingCat.{u}}
    (g : Z ⟶ Spec B) :
    g = Z.toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso B).inv ≫ g.appTop) := by
  rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
    toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- Lifting data for the scaling family at a `Z`-point: the point of the projective line
is a point over `Γ(Z, ⊤)`, on which the family is scaling by the pulled back parameter. -/
theorem exists_scaling_lift_eq_scalingBy {Z : Scheme.{u}} [Algebra R Γ(Z, ⊤)]
    (p : Z ⟶ projectiveLine R)
    (hp : p ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))))
    (g : Z ⟶ scalingBase R) (h : p ≫ (projectiveLine R ↘ Spec (.of R)) = g ≫ scalingToBase R)
    (t : Γ(Z, ⊤)ˣ)
    (ht : (t : Γ(Z, ⊤)) =
      g.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv (LaurentPolynomial.T 1))) :
    ∃ q : Z ⟶ projectiveLine Γ(Z, ⊤),
      q ≫ baseChangeProjection R Γ(Z, ⊤) = p ∧
      q ≫ (projectiveLine Γ(Z, ⊤) ↘ Spec (.of Γ(Z, ⊤))) = Z.toSpecΓ ∧
      pullback.lift p g h ≫ scaling R =
        q ≫ (scalingBy Γ(Z, ⊤) t).hom ≫ baseChangeProjection R Γ(Z, ⊤) := by
  let H := isPullback_baseChangeProjection R Γ(Z, ⊤)
  refine ⟨H.lift p Z.toSpecΓ hp, H.lift_fst _ _ _, H.lift_snd _ _ _, ?_⟩
  set f : LaurentPolynomial R →+* Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv ≫ g.appTop).hom with hfdef
  have hg : g = Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom f) :=
    eq_toSpecΓ_comp_specMap_appTop g
  have hf : f.comp (algebraMap R (LaurentPolynomial R)) = algebraMap R Γ(Z, ⊤) := by
    have h1 : Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (f.comp (algebraMap R (LaurentPolynomial R)))) =
        Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) := by
      rw [← hp, h, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, ← hg]
    have h2 := congrArg (fun k : Z ⟶ Spec (.of R) =>
      (Scheme.ΓSpecIso (.of R)).inv ≫ k.appTop) h1
    simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at h2
    exact congrArg CommRingCat.Hom.hom h2
  have hc : baseChangeProjection R Γ(Z, ⊤) ≫ (projectiveLine R ↘ Spec (.of R)) =
      ((projectiveLine Γ(Z, ⊤) ↘ Spec (.of Γ(Z, ⊤))) ≫ Spec.map (CommRingCat.ofHom f)) ≫
        scalingToBase R := by
    rw [H.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hf]
  have hlift : pullback.lift p g h =
      H.lift p Z.toSpecΓ hp ≫ pullback.lift (baseChangeProjection R Γ(Z, ⊤))
        ((projectiveLine Γ(Z, ⊤) ↘ Spec (.of Γ(Z, ⊤))) ≫ Spec.map (CommRingCat.ofHom f))
          hc := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, H.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, H.lift_snd_assoc, ← hg]
  rw [hlift, Category.assoc, scaling_lift_baseChange R Γ(Z, ⊤) f hf t ht]

/-- The scaling family composes by multiplying parameters: acting by `g₁` and then by `g₂`
is acting by any `g₃` whose parameter is the product of theirs. -/
theorem scaling_lift_comp {Z : Scheme.{u}} (p : Z ⟶ projectiveLine R)
    (g₁ g₂ g₃ : Z ⟶ scalingBase R)
    (h₁ : p ≫ (projectiveLine R ↘ Spec (.of R)) = g₁ ≫ scalingToBase R)
    (h₂ : (pullback.lift p g₁ h₁ ≫ scaling R) ≫ (projectiveLine R ↘ Spec (.of R)) =
      g₂ ≫ scalingToBase R)
    (h₃ : p ≫ (projectiveLine R ↘ Spec (.of R)) = g₃ ≫ scalingToBase R)
    (hm : g₃.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
          (LaurentPolynomial.T 1)) =
        g₁.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
          (LaurentPolynomial.T 1)) *
        g₂.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
          (LaurentPolynomial.T 1))) :
    pullback.lift (pullback.lift p g₁ h₁ ≫ scaling R) g₂ h₂ ≫ scaling R =
      pullback.lift p g₃ h₃ ≫ scaling R := by
  set φ : R →+* Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (p ≫ (projectiveLine R ↘ Spec (.of R))).appTop).hom
  let : Algebra R Γ(Z, ⊤) := φ.toAlgebra
  have hp : p ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) :=
    eq_toSpecΓ_comp_specMap_appTop _
  have hT : IsUnit ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
      (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T (R := R) 1).map _
  obtain ⟨t₁, ht₁⟩ := hT.map g₁.appTop.hom
  obtain ⟨t₂, ht₂⟩ := hT.map g₂.appTop.hom
  obtain ⟨q, hq, hqs, e₁⟩ := exists_scaling_lift_eq_scalingBy R p hp g₁ h₁ t₁ ht₁
  have hq₂ : (q ≫ (scalingBy Γ(Z, ⊤) t₁).hom) ≫ baseChangeProjection R Γ(Z, ⊤) =
      pullback.lift p g₁ h₁ ≫ scaling R := by
    rw [Category.assoc, e₁]
  have hp₂ : (pullback.lift p g₁ h₁ ≫ scaling R) ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) := by
    rw [Category.assoc, scaling_over, pullback.lift_fst_assoc, hp]
  obtain ⟨q', hq', hqs', e₂⟩ :=
    exists_scaling_lift_eq_scalingBy R _ hp₂ g₂ h₂ t₂ ht₂
  have hqq : q' = q ≫ (scalingBy Γ(Z, ⊤) t₁).hom := by
    apply (isPullback_baseChangeProjection R Γ(Z, ⊤)).hom_ext
    · rw [hq', hq₂]
    · rw [hqs', Category.assoc, scalingBy_hom_over, hqs]
  obtain ⟨q₃, hq₃, hqs₃, e₃⟩ :=
    exists_scaling_lift_eq_scalingBy R p hp g₃ h₃ (t₁ * t₂) (by
      rw [Units.val_mul, ht₁, ht₂, hm])
  have hq₃q : q₃ = q := by
    apply (isPullback_baseChangeProjection R Γ(Z, ⊤)).hom_ext
    · rw [hq₃, hq]
    · rw [hqs₃, hqs]
  rw [e₂, e₃, hq₃q, hqq, scalingBy_mul, Iso.trans_hom, Category.assoc, Category.assoc]

/-- A point of the scaling parameter with value `1` acts as the identity. -/
theorem scaling_lift_one {Z : Scheme.{u}} (p : Z ⟶ projectiveLine R)
    (g : Z ⟶ scalingBase R)
    (h : p ≫ (projectiveLine R ↘ Spec (.of R)) = g ≫ scalingToBase R)
    (hg : g.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
        (LaurentPolynomial.T 1)) = 1) :
    pullback.lift p g h ≫ scaling R = p := by
  set φ : R →+* Γ(Z, ⊤) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (p ≫ (projectiveLine R ↘ Spec (.of R))).appTop).hom
  let : Algebra R Γ(Z, ⊤) := φ.toAlgebra
  have hp : p ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) :=
    eq_toSpecΓ_comp_specMap_appTop _
  obtain ⟨q, hq, -, e⟩ := exists_scaling_lift_eq_scalingBy R p hp g h 1 (by
    rw [Units.val_one, hg])
  rw [e, scalingBy_one, Iso.refl_hom, Category.id_comp, hq]

/-- On the second polynomial chart, the scaling family multiplies the coordinate of a
`Z`-point by its parameter. -/
theorem scaling_lift_polynomialPoint {Z : Scheme.{u}} (φ : R →+* Γ(Z, ⊤)) (c : Γ(Z, ⊤))
    (g : Z ⟶ scalingBase R)
    (h : (Z.toSpecΓ ≫ polynomialPoint R φ 1 c) ≫ (projectiveLine R ↘ Spec (.of R)) =
      g ≫ scalingToBase R) :
    pullback.lift (Z.toSpecΓ ≫ polynomialPoint R φ 1 c) g h ≫ scaling R =
      Z.toSpecΓ ≫ polynomialPoint R φ 1
        (g.appTop ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
          (LaurentPolynomial.T 1)) * c) := by
  let : Algebra R Γ(Z, ⊤) := φ.toAlgebra
  have hp : (Z.toSpecΓ ≫ polynomialPoint R φ 1 c) ≫ (projectiveLine R ↘ Spec (.of R)) =
      Z.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap R Γ(Z, ⊤))) := by
    rw [Category.assoc, polynomialPoint_over]
  have hT : IsUnit ((Scheme.ΓSpecIso (.of (LaurentPolynomial R))).inv
      (LaurentPolynomial.T 1)) :=
    (LaurentPolynomial.isUnit_T (R := R) 1).map _
  obtain ⟨t, ht⟩ := hT.map g.appTop.hom
  obtain ⟨q, hq, hqs, e⟩ := exists_scaling_lift_eq_scalingBy R _ hp g h t ht
  have hq' : q = Z.toSpecΓ ≫ polynomialPoint Γ(Z, ⊤) (RingHom.id Γ(Z, ⊤)) 1 c := by
    apply (isPullback_baseChangeProjection R Γ(Z, ⊤)).hom_ext
    · rw [hq, Category.assoc, polynomialPoint_comp_baseChangeProjection, RingHom.id_comp]
      rfl
    · rw [hqs, Category.assoc, polynomialPoint_over, CommRingCat.ofHom_id, Spec.map_id]
      exact (Category.comp_id _).symm
  rw [e, hq', Category.assoc, ← Category.assoc (polynomialPoint _ _ _ _),
    polynomialPoint_comp_scalingBy, polynomialPoint_comp_baseChangeProjection, ht]
  rfl

end HodgeAtoms

end

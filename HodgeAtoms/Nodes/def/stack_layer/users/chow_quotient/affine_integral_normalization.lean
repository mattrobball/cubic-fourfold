module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Normalization.Finite
public import TauCeti.AlgebraicGeometry.Normalization.Normal

/-!
# Normalization of an integral affine scheme of finite type over a field

Generalisation to any field `K` and any universe `u` of the old lemma `affine_integral_normalization`
(stated there over `ℂ` at universe 0; its proof uses only that a field is universally Japanese).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.Ring

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The normalization of an integral affine scheme locally of finite type over a field `K`, taken
in its function field, is finite and dominant, and its source is a normal integral scheme. -/
@[blueprint "def.stack_layer.users.chow_quotient.affine_integral_normalization"]
theorem affine_integral_normalization (K : Type u) [Field K]
    (Y : Scheme.{u}) [IsAffine Y] [AlgebraicGeometry.IsIntegral Y]
    (ρ : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType ρ] :
    IsFinite (Y.fromSpecStalk (genericPoint Y)).fromNormalization ∧
      IsNormalScheme (Y.fromSpecStalk (genericPoint Y)).normalization ∧
      IsDominant (Y.fromSpecStalk (genericPoint Y)).fromNormalization ∧
      AlgebraicGeometry.IsIntegral (Y.fromSpecStalk (genericPoint Y)).normalization := by
  have : IsUniversallyJapanese K := IsUniversallyJapanese.of_field K
  set f := Y.fromSpecStalk (genericPoint Y)
  have hFin : IsFinite f.fromNormalization := by
    -- Sections of every nonempty affine open are finite type over `ℂ`, hence Nagata, hence N-1.
    rw [isFinite_fromNormalization_fromSpecStalk_genericPoint_iff (Y := Y)]
    intro U hU hNe
    have : Nonempty U := hNe
    have : IsDomain Γ(Y, U) := IsIntegral.component_integral (X := Y) U
    have hLT : LocallyOfFiniteType (hU.fromSpec ≫ ρ) := inferInstance
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (hU.fromSpec ≫ ρ)
    have hLTφ : LocallyOfFiniteType (Spec.map φ) := hφ ▸ hLT
    have hFT : φ.hom.FiniteType := HasRingHomProperty.Spec_iff.mp hLTφ
    algebraize [φ.hom]
    have : Algebra.FiniteType K Γ(Y, U) := by
      simpa [RingHom.FiniteType] using hFT
    have : IsNagata Γ(Y, U) :=
      IsUniversallyJapanese.isNagata_of_finiteType K Γ(Y, U)
    infer_instance
  refine ⟨hFin, ?_, ?_, ?_⟩
  · -- `Spec` of the function field is normal and affine, so the relative normalization is normal.
    have : IsAffineHom f := inferInstance
    have : IsLocallyNoetherian (Spec Y.functionField) := inferInstance
    have : IsNormalScheme (Spec Y.functionField) := inferInstance
    exact Scheme.Hom.isNormalScheme_normalization f
  · have hcomp : IsDominant (f.toNormalization ≫ f.fromNormalization) := by
      simpa only [Scheme.Hom.toNormalization_fromNormalization] using
        (isDominant_fromSpecStalk_genericPoint (X := Y))
    exact IsDominant.of_comp f.toNormalization f.fromNormalization
  · -- `Y` affine ⇒ `N` is affine and its global sections are an integral closure in `k(Y)`.
    have : IsFinite f.fromNormalization := hFin
    have : IsAffine f.normalization := isAffine_of_isAffineHom (f := f.fromNormalization)
    have hpre : f.fromNormalization ⁻¹ᵁ ⊤ = ⊤ := by simp
    let _ := (f.app ⊤).hom.toAlgebra
    have : IsDomain Γ(Spec Y.functionField, ⊤) :=
      MulEquiv.isDomain Y.functionField
        (Scheme.ΓSpecIso Y.functionField).commRingCatIsoToRingEquiv.toMulEquiv
    have hDomClosure :
        IsDomain (integralClosure Γ(Y, ⊤) Γ(Spec Y.functionField, f ⁻¹ᵁ ⊤)) := by
      infer_instance
    have e := f.normalizationObjIso (isAffineOpen_top (X := Y))
    have : IsDomain Γ(f.normalization, ⊤) := by
      have e' : Γ(f.normalization, ⊤) ≅
          CommRingCat.of (integralClosure Γ(Y, ⊤) Γ(Spec Y.functionField, f ⁻¹ᵁ ⊤)) := by
        simpa [hpre] using e
      exact MulEquiv.isDomain
        (integralClosure Γ(Y, ⊤) Γ(Spec Y.functionField, f ⁻¹ᵁ ⊤))
        e'.commRingCatIsoToRingEquiv.toMulEquiv
    have : Nonempty f.normalization :=
      ⟨f.toNormalization (IsLocalRing.closedPoint (Y.functionField))⟩
    exact isIntegral_of_isAffine_of_isDomain (X := f.normalization)

end HodgeAtoms.Stack.IntegralSubstack

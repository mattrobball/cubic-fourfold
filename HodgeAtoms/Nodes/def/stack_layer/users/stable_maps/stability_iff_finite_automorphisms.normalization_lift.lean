module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.ResidueField
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.RelativeSmoothBaseChange

/-!
# Lifting an automorphism fixing a point to a relative normalization

Step of `def.stack_layer.users.stable_maps.stability_iff_finite_automorphisms` (assessment
#392, step 3): an automorphism of a scheme fixing a point `x` lifts to the relative
normalization of `Spec κ(x) ⟶ X`. This module is kept separate from the main stability file
(which imports TauCeti) so that the StacksFrontier canonical morphism of normalizations can
be used without the name clash between the two `normalizationMap` definitions.
-/

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

noncomputable section

universe u

/-- **An automorphism fixing `x` lifts to the normalization of `Spec κ(x) ⟶ X`.** Let `X` be a
scheme, `x : X` a point, and `σ : X ≅ X` an isomorphism with `σ.hom x = x`. For
`f = X.fromSpecResidueField x`, there is an isomorphism `L` of `f.normalization` lying over
`σ.hom`: `L.hom ≫ f.fromNormalization = f.fromNormalization ≫ σ.hom`. -/
theorem exists_normalizationIso_fromSpecResidueField_of_hom_apply_eq {X : Scheme.{u}} (x : X)
    (σ : X ≅ X) (hfix : σ.hom x = x) :
    ∃ L : (X.fromSpecResidueField x).normalization ≅
        (X.fromSpecResidueField x).normalization,
      L.hom ≫ (X.fromSpecResidueField x).fromNormalization =
        (X.fromSpecResidueField x).fromNormalization ≫ σ.hom := by
  -- Transport 1: a composite `fromSpecResidueField x ≫ τ.hom` with `τ` fixing `x` factors
  -- through `fromSpecResidueField x` via `Spec.map` of a residue-field endomorphism.
  have hfact : ∀ τ : X ≅ X, τ.hom x = x →
      ∃ ρ : X.residueField x ⟶ X.residueField x,
        Spec.map ρ ≫ X.fromSpecResidueField x = X.fromSpecResidueField x ≫ τ.hom := by
    intro τ hτ
    let e := Scheme.SpecToEquivOfField ↥(X.residueField x) X
      (X.fromSpecResidueField x ≫ τ.hom)
    have he : e.1 = x := by
      rw [Scheme.SpecToEquivOfField_apply_fst]
      exact (congrArg τ.hom (Scheme.fromSpecResidueField_apply x
        (IsLocalRing.closedPoint ↥(X.residueField x)))).trans hτ
    refine ⟨(X.residueFieldCongr he).inv ≫ e.2, ?_⟩
    have hg_eq : Spec.map e.2 ≫ X.fromSpecResidueField e.1 =
        X.fromSpecResidueField x ≫ τ.hom := by
      have h := Equiv.symm_apply_apply
        (Scheme.SpecToEquivOfField ↥(X.residueField x) X)
        (X.fromSpecResidueField x ≫ τ.hom)
      rw [Scheme.SpecToEquivOfField_symm_apply] at h
      exact h
    rw [← hg_eq, Spec.map_comp]
    simp only [Category.assoc]
    congr 1
    simp
  obtain ⟨ρ, hρ⟩ := hfact σ hfix
  have hfix_inv : σ.inv x = x := by
    calc σ.inv x = σ.inv (σ.hom x) := congrArg _ hfix.symm
      _ = x := by simp
  obtain ⟨ρ', hρ'⟩ := hfact σ.symm hfix_inv
  -- Transport 2: the two residue-field endomorphisms are inverse, by cancellation along
  -- the monomorphism `fromSpecResidueField x`.
  have hsrc1 : Spec.map ρ ≫ Spec.map ρ' = 𝟙 _ := by
    apply (cancel_mono (X.fromSpecResidueField x)).mp
    calc (Spec.map ρ ≫ Spec.map ρ') ≫ X.fromSpecResidueField x
        = Spec.map ρ ≫ (X.fromSpecResidueField x ≫ σ.symm.hom) := by
          rw [Category.assoc, hρ']
      _ = X.fromSpecResidueField x ≫ σ.hom ≫ σ.symm.hom := by
          simp only [← Category.assoc, hρ]
      _ = X.fromSpecResidueField x := by simp
      _ = 𝟙 _ ≫ X.fromSpecResidueField x := by simp
  have hsrc2 : Spec.map ρ' ≫ Spec.map ρ = 𝟙 _ := by
    apply (cancel_mono (X.fromSpecResidueField x)).mp
    calc (Spec.map ρ' ≫ Spec.map ρ) ≫ X.fromSpecResidueField x
        = Spec.map ρ' ≫ (X.fromSpecResidueField x ≫ σ.hom) := by
          rw [Category.assoc, hρ]
      _ = X.fromSpecResidueField x ≫ σ.symm.hom ≫ σ.hom := by
          simp only [← Category.assoc, hρ']
      _ = X.fromSpecResidueField x := by simp
      _ = 𝟙 _ ≫ X.fromSpecResidueField x := by simp
  haveI : IsIso (Spec.map ρ) := ⟨Spec.map ρ', hsrc1, hsrc2⟩
  -- The canonical morphism of normalizations for the square is an isomorphism.
  haveI : IsIso (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap
      (X.fromSpecResidueField x) (X.fromSpecResidueField x) (Spec.map ρ) σ.hom hρ) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.isIso_normalizationMap _ _ _ _ hρ
  refine ⟨asIso (Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap
    (X.fromSpecResidueField x) (X.fromSpecResidueField x) (Spec.map ρ) σ.hom hρ), ?_⟩
  rw [asIso_hom]
  exact Stacks.AlgebraicGeometry.Scheme.Hom.normalizationMap_fromNormalization _ _ _ _ hρ

end

end HodgeAtoms.Stack

module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import Mathlib.AlgebraicGeometry.QuasiAffine

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A proper integral curve over a field is not quasi-affine. -/
@[blueprint "curve_not_quasi_affine"]
theorem curve_not_quasi_affine
    {K : Type u} [Field K] (C : AlgebraicGeometry.Scheme.{u})
    [C.Over (AlgebraicGeometry.Spec (.of K))] [C.IsCurveOver K] : ¬ C.IsQuasiAffine := by
  intro hqa
  open CategoryTheory in
  have hfac : C.toSpecΓ ≫ (Spec.map (C ↘ Spec (.of K)).appTop ≫ (Spec (.of K)).isoSpec.inv) =
      (C ↘ Spec (.of K)) := by
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      ← Scheme.isoSpec_hom, Iso.hom_inv_id, Category.comp_id]
  have hproper_toSpecΓ : IsProper C.toSpecΓ := by
    have : IsProper (C.toSpecΓ ≫
        (Spec.map (C ↘ Spec (.of K)).appTop ≫ (Spec (.of K)).isoSpec.inv)) := by
      rw [hfac]
      exact inferInstance
    exact IsProper.of_comp C.toSpecΓ
      (Spec.map (C ↘ Spec (.of K)).appTop ≫ (Spec (.of K)).isoSpec.inv)
  have hclosed : IsClosed (Set.range C.toSpecΓ) := by
    rw [← Set.image_univ]
    exact (Scheme.Hom.isClosedMap C.toSpecΓ) Set.univ isClosed_univ
  have hopen : IsOpen (Set.range C.toSpecΓ) := C.toSpecΓ.isOpenEmbedding.isOpen_range
  have hne : (Set.range C.toSpecΓ).Nonempty := Set.range_nonempty _
  have hconn : ConnectedSpace (Spec Γ(C, ⊤)) := by
    have : IsDomain Γ(C, ⊤) := inferInstance
    infer_instance
  have hsurj : Surjective C.toSpecΓ := by
    have huniv : Set.range C.toSpecΓ = Set.univ :=
      IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
    exact ⟨fun y ↦ by
      have hy : y ∈ Set.range C.toSpecΓ := huniv.symm ▸ Set.mem_univ y
      exact hy⟩
  have hiso : IsIso C.toSpecΓ :=
    (isIso_iff_isOpenImmersion_and_surjective C.toSpecΓ).mpr ⟨inferInstance, hsurj⟩
  have : IsAffine C := IsAffine.of_isIso C.toSpecΓ
  have : IsFinite (C ↘ Spec (.of K)) :=
    IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
  have hfin : RingHom.Finite ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appTop).hom := by
    have h1 : Spec.map (C ↘ Spec (.of K)).appTop =
        C.isoSpec.inv ≫ (C ↘ Spec (.of K)) ≫ (Spec (.of K)).isoSpec.hom := by
      rw [Iso.eq_inv_comp, Scheme.isoSpec_hom_naturality]
    have h2 : IsFinite (Spec.map (C ↘ Spec (.of K)).appTop) := by
      rw [h1]
      infer_instance
    have h3 : IsFinite (Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appTop)) := by
      rw [Spec.map_comp]
      infer_instance
    exact (IsFinite.SpecMap_iff _).mp h3
  have hfield : IsField Γ(C, ⊤) := by
    let : Algebra K Γ(C, ⊤) :=
      ((Scheme.ΓSpecIso (.of K)).inv ≫ (C ↘ Spec (.of K)).appTop).hom.toAlgebra
    have : Module.Finite K Γ(C, ⊤) := hfin
    exact (Algebra.IsIntegral.isField_iff_isField (R := K) (S := Γ(C, ⊤))
      (RingHom.injective (algebraMap K Γ(C, ⊤)))).mp (Field.toIsField K)
  have hsubSpec : Subsingleton (Spec Γ(C, ⊤)) := by
    let : Field Γ(C, ⊤) := hfield.toField
    have hbot (x : PrimeSpectrum Γ(C, ⊤)) : x.asIdeal = ⊥ :=
      eq_bot_iff.mpr fun a ha ↦ by_contra fun ha0 ↦
        x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (isUnit_iff_ne_zero.mpr ha0))
    exact ⟨fun x y ↦ PrimeSpectrum.ext ((hbot x).trans (hbot y).symm)⟩
  have hsubC : Subsingleton C :=
    Function.Injective.subsingleton C.toSpecΓ.isOpenEmbedding.injective
  have hle : ⨆ y : C, (Order.coheight y : WithBot ℕ∞) ≤ 0 := iSup_le fun y ↦ by
    have hmax : IsMax y := fun z _ ↦ le_of_eq (Subsingleton.elim z y)
    rw [Order.coheight_eq_zero.mpr hmax]
    rfl
  rw [← TauCeti.topologicalKrullDim_eq_iSup_coheight,
    Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := C) K] at hle
  exact absurd hle (by decide)

end HodgeAtoms

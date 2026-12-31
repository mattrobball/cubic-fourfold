module

public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective.structure_sheaf_projective_bundle_is_iso.structure_sheaf_projective_bundle_projection_is_iso.affine_free_rank_one_projection_is_iso

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective.structure_sheaf_projective_bundle_is_iso.structure_sheaf_projective_bundle_projection_is_iso"]
theorem structure_sheaf_projective_bundle_projection_is_iso (Y : Scheme.{u}) :
    let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    ∃ hqc : SheafOfModules.IsQuasicoherent.{u} F,
      letI : SheafOfModules.IsQuasicoherent.{u} F := hqc
      IsIso (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ F) := by
  let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  have hqc : SheafOfModules.IsQuasicoherent.{u} F := by
    let hMon : @CategoryTheory.ObjectProperty.IsMonoidal
        (SheafOfModules Y.ringCatSheaf) _
        (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.isMonoidal_isQuasicoherent
    exact @CategoryTheory.ObjectProperty.ContainsUnit.prop_unit
      (SheafOfModules Y.ringCatSheaf) _
      (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
      (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
      (@CategoryTheory.ObjectProperty.IsMonoidal.toContainsUnit
        (SheafOfModules Y.ringCatSheaf) _
        (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
        (SheafOfModules.isQuasicoherent Y.ringCatSheaf) hMon)
  refine ⟨hqc, ?_⟩
  change IsIso F.projectiveBundleπ
  change MorphismProperty.isomorphisms Scheme F.projectiveBundleπ
  rw [IsZariskiLocalAtTarget.iff_of_iSup_eq_top
    (P := .isomorphisms Scheme) (fun U : Y.affineOpens => U.1)
    (iSup_affineOpens_eq_top Y)]
  intro U
  let G := projectiveBundleGluingData F
  have h₁ : IsPullback (G.natTrans.app U)
      (CategoryTheory.Limits.colimit.ι G.functor U) U.1.ι
      F.projectiveBundleπ := G.isPullback_natTrans_ι_toBase U
  have h₂ := isPullback_morphismRestrict F.projectiveBundleπ U.1
  have hloc : IsIso (G.natTrans.app U) := by
    change IsIso (affineProjectiveBundle.π Γ(Y, U) Γ(F, U) ≫
      (affineOpens_isAffineOpen U).isoSpec.inv)
    exact IsIso.comp_isIso' (affine_free_rank_one_projection_is_iso (Γ(Y, U)))
      (by infer_instance)
  exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (Arrow.isoMk (h₁.flip.isoIsPullback _ _ h₂.flip) (Iso.refl _)
      ((h₁.flip.isoIsPullback_hom_snd _ _ h₂.flip).trans (Category.comp_id _).symm))).mp hloc

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective.structure_sheaf_projective_bundle_is_iso"]
theorem structure_sheaf_projective_bundle_is_iso (Y : Scheme.{u}) :
    let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
    ∃ hqc : SheafOfModules.IsQuasicoherent.{u} F,
      ∃ hft : SheafOfModules.IsFiniteType.{u} F,
        letI : SheafOfModules.IsQuasicoherent.{u} F := hqc
        letI : SheafOfModules.IsFiniteType.{u} F := hft
        IsIso (AlgebraicGeometry.Scheme.Modules.projectiveBundleπ F) := by
  let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  obtain ⟨hqc, hπ⟩ := structure_sheaf_projective_bundle_projection_is_iso Y
  have hfp : SheafOfModules.IsFinitePresentation.{u} F := by
    let hMon : @CategoryTheory.ObjectProperty.IsMonoidal
        (SheafOfModules Y.ringCatSheaf) _
        (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
        (SheafOfModules.isFinitePresentation Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.isMonoidal_isFinitePresentation
    exact @CategoryTheory.ObjectProperty.ContainsUnit.prop_unit
      (SheafOfModules Y.ringCatSheaf) _
      (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
      (SheafOfModules.isFinitePresentation Y.ringCatSheaf)
      (@CategoryTheory.ObjectProperty.IsMonoidal.toContainsUnit
        (SheafOfModules Y.ringCatSheaf) _
        (AlgebraicGeometry.Scheme.Modules.instMonoidalCategory Y)
        (SheafOfModules.isFinitePresentation Y.ringCatSheaf) hMon)
  have hft : SheafOfModules.IsFiniteType.{u} F :=
    @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ F hfp
  exact ⟨hqc, hft, hπ⟩

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective"]
theorem «ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective»
    (X Y : Scheme.{u}) (i : X ⟶ Y) [IsClosedImmersion i] :
    IsGrothendieckProjective i := by
  let F : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  obtain ⟨hqc, hft, hπ⟩ := structure_sheaf_projective_bundle_is_iso Y
  let π : F.projectiveBundle ⟶ Y :=
    @AlgebraicGeometry.Scheme.Modules.projectiveBundleπ Y F hqc
  obtain ⟨πinv, hπ1, hπ2⟩ := hπ.out
  let e : F.projectiveBundle ≅ Y :=
    { hom := π, inv := πinv, hom_inv_id := hπ1, inv_hom_id := hπ2 }
  let j := i ≫ e.inv
  have hearr : Arrow.mk j ≅ Arrow.mk i :=
    Arrow.isoMk (Iso.refl X) e (by simp [j])
  have hj : IsClosedImmersion j :=
    (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion hearr).mpr inferInstance
  exact ⟨F, hqc, hft, j, hj, by
    change i ≫ (πinv ≫ π) = i
    rw [hπ2, Category.comp_id]
  ⟩

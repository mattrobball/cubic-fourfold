module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sigma_bridge_prep_hinvA
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square.api
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- The Hironaka classifying composite equals TauCeti's `classifyingMap`. -/
@[blueprint "sections_map_pulls_O1_g_eq_classifying"]
theorem sectionsMapPullsO1_g_eq_classifying {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : Y.Modules) [F.IsQuasicoherent] (L : InvertibleSheaf X)
    [IsIso L.obj.projectiveBundleπ]
    (ψ : (Scheme.Modules.pullback c).obj F ⟶ L.obj) [Epi ψ] :
    let Fq : QuasicoherentSheaf Y := ⟨F, inferInstance⟩
    let hpb : ((QuasicoherentSheaf.pullback c).obj Fq).obj = (Scheme.Modules.pullback c).obj F :=
      QuasicoherentSheaf.pullback_obj_obj c Fq
    let ψQ : ((QuasicoherentSheaf.pullback c).obj Fq).obj ⟶ L.obj := (eqToIso hpb).hom ≫ ψ
    let _hEpiψQ : Epi ψQ :=
      epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (eqToIso hpb))) ‹Epi ψ›
    inv L.obj.projectiveBundleπ ≫
        Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
          (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom =
      @classifyingMap Y X c Fq L ψQ _hEpiψQ := by
  classical
  -- Follow the route of `projectiveBundleMap_relativeProj_square`, then apply sigmaBridge.
  let Fq : QuasicoherentSheaf Y := ⟨F, inferInstance⟩
  set Fp : QuasicoherentSheaf X := (QuasicoherentSheaf.pullback c).obj Fq with hFpdef
  have hα : Fp.obj = (Scheme.Modules.pullback c).obj F :=
    QuasicoherentSheaf.pullback_obj_obj c Fq
  let ψQ : Fp.obj ⟶ L.obj := eqToHom hα ≫ ψ
  have hEpiψQ : Epi ψQ :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (eqToIso hα))) ‹Epi ψ›
  haveI := hEpiψQ
  have hθepi : Epi (eqToHom hα.symm) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα.symm).isIso_hom)
  haveI := hθepi
  have hθeq : eqToHom hα.symm ≫ eqToHom hα = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  -- Module map over id corresponding to ψQ
  let φ : (Scheme.Modules.pullback (𝟙 X)).obj Fp.obj ⟶ L.obj :=
    (Scheme.Modules.pullbackId X).hom.app Fp.obj ≫ ψQ
  have hφepi : Epi φ := by
    have h1 : Epi ((Scheme.Modules.pullbackId X).hom.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId X).app Fp.obj))
    exact epi_comp' h1 hEpiψQ
  haveI := hφepi
  have hψ : (Scheme.Modules.pullbackId X).inv.app Fp.obj ≫ φ = ψQ := by
    show (Scheme.Modules.pullbackId X).inv.app Fp.obj ≫
        ((Scheme.Modules.pullbackId X).hom.app Fp.obj ≫ ψQ) = ψQ
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψQ) (Iso.inv_hom_id_app _ _)).trans (Category.id_comp _))
  have hT := Stack.projectiveBundleMap_relativeProjMap_transport Fp
    ⟨L.obj, inferInstance⟩ φ
  have hψepi : Epi ((Scheme.Modules.pullbackId X).inv.app Fp.obj ≫ φ) := by
    have h1 : Epi ((Scheme.Modules.pullbackId X).inv.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId X).app Fp.obj))
    exact epi_comp' h1 hφepi
  haveI := hψepi
  have hmap :
      @mapOfEpi X Fp ⟨L.obj, inferInstance⟩
        ((Scheme.Modules.pullbackId X).inv.app Fp.obj ≫ φ) hψepi =
      @mapOfEpi X Fp ⟨L.obj, inferInstance⟩ ψQ hEpiψQ := by
    congr 1
  have hT2 :
      (Stack.projectiveBundleIsoRelativeProj ⟨L.obj, inferInstance⟩).hom ≫
          @mapOfEpi X Fp ⟨L.obj, inferInstance⟩ ψQ hEpiψQ =
        Scheme.Modules.projectiveBundleMap (𝟙 X) Fp.obj L.obj φ ≫
          (Stack.projectiveBundleIsoRelativeProj Fp).hom :=
    (congrArg ((Stack.projectiveBundleIsoRelativeProj ⟨L.obj, inferInstance⟩).hom ≫ ·) hmap).symm.trans
      hT
  -- Square: base-change compatibility
  have hB := Stack.projectiveBundleMap_relativeProj_square_baseChange c Fq
  -- Composition of the two Hironaka maps
  have hθcompEpi : Epi ((Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
      (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫ φ) := by
    haveI : IsIso (eqToHom hα.symm) := (eqToIso hα.symm).isIso_hom
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _
        (Iso.isIso_inv ((Scheme.Modules.pullbackComp (𝟙 X) c).app F)))
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _
        (((Scheme.Modules.pullback (𝟙 X)).mapIso (eqToIso hα.symm)).isIso_hom)) hφepi)
  haveI := hθcompEpi
  have hcomp :=
    @projectiveBundleMap_comp_pullback_universe Y X X (𝟙 X) c F Fp.obj L.obj
      inferInstance inferInstance inferInstance (eqToHom hα.symm) φ hθepi hφepi hθcompEpi
  have hcompId :
      (Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
          (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback c).obj F) =
        (Scheme.Modules.pullbackCongr (Category.id_comp c)).hom.app F := by
    exact (Category.comp_id _).symm.trans (congrArg (fun α => α.app F)
      (Scheme.Modules.pseudofunctor_right_unitality c))
  have hcongr :
      (Scheme.Modules.pullbackCongr (Category.id_comp c)).hom.app F ≫ ψ =
        (Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
          (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫ φ := by
    have hnat :
        (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫
            (Scheme.Modules.pullbackId X).hom.app Fp.obj =
          (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback c).obj F) ≫
            eqToHom hα.symm := by
      exact (Scheme.Modules.pullbackId X).hom.naturality (eqToHom hα.symm)
    have hnat' :
        (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫
            (Scheme.Modules.pullbackId X).hom.app Fp.obj ≫ eqToHom hα ≫ ψ =
          (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback c).obj F) ≫
            eqToHom hα.symm ≫ eqToHom hα ≫ ψ :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (eqToHom hα ≫ ψ)) hnat)).trans (Category.assoc _ _ _)
    have hθeq' : eqToHom hα.symm ≫ eqToHom hα ≫ ψ = ψ :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ψ) hθeq).trans (Category.id_comp ψ))
    show (Scheme.Modules.pullbackCongr (Category.id_comp c)).hom.app F ≫ ψ =
      (Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
        (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫
        (Scheme.Modules.pullbackId X).hom.app Fp.obj ≫ eqToHom hα ≫ ψ
    exact (congrArg (· ≫ ψ) hcompId.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
            (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback c).obj F) ≫ ·)
          hθeq'.symm).trans
          (congrArg ((Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫ ·) hnat'.symm)))
  have hPBM :
      Scheme.Modules.projectiveBundleMap c F L.obj ψ =
        Scheme.Modules.projectiveBundleMap (𝟙 X ≫ c) F L.obj
          ((Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
            (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫ φ) :=
    projectiveBundleMap_congr_pullback_universe (Category.id_comp c) ψ
      ((Scheme.Modules.pullbackComp (𝟙 X) c).inv.app F ≫
        (Scheme.Modules.pullback (𝟙 X)).map (eqToHom hα.symm) ≫ φ) hcongr
  -- sigmaBridge: inv π ≫ iso_L = rankOne.inv
  have hrank :
      inv L.obj.projectiveBundleπ ≫
          (Stack.projectiveBundleIsoRelativeProj ⟨L.obj, inferInstance⟩).hom =
        (rankOne (⟨L.obj, inferInstance⟩ : InvertibleSheaf X)).inv :=
    sigmaBridge_prepHinvA L.obj ‹_› L.property
  have hrankL :
      (rankOne (⟨L.obj, inferInstance⟩ : InvertibleSheaf X)).inv = (rankOne L).inv := rfl
  -- Unfold classifyingMap on the goal
  change
      inv L.obj.projectiveBundleπ ≫
          Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
            (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom =
        classifyingMap c Fq L ψQ
  rw [classifyingMap_def, sectionOfQuotient_def, Category.assoc]
  -- Core equality without inv π (same shape as projectiveBundleMap_relativeProj_square).
  -- `Fq = ⟨F, _⟩`, so the relative-Proj comparisons match definitionally.
  have hcore :
      Scheme.Modules.projectiveBundleMap c F L.obj ψ ≫
          (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom =
        (Stack.projectiveBundleIsoRelativeProj ⟨L.obj, inferInstance⟩).hom ≫
          mapOfEpi (G := ⟨L.obj, inferInstance⟩) ψQ ≫ pullbackHom c Fq :=
    (congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj ⟨F, inferInstance⟩).hom)
      (hPBM.trans hcomp.symm)).trans
      (((Category.assoc _ _ _).trans
        (congrArg (Scheme.Modules.projectiveBundleMap (𝟙 X) Fp.obj L.obj φ ≫ ·)
          hB.symm)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ pullbackHom c Fq) hT2.symm)).trans
          (Category.assoc _ _ _)))
  -- Prepend inv π and apply sigmaBridge.
  exact
    (congrArg (inv L.obj.projectiveBundleπ ≫ ·) hcore).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun t => t ≫ mapOfEpi (G := ⟨L.obj, inferInstance⟩) ψQ ≫ pullbackHom c Fq)
          (hrank.trans hrankL)))

end HodgeAtoms

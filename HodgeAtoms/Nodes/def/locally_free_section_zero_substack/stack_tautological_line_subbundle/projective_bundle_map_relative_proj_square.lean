module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u

/-- The two projective-bundle constructions give the same map under chart comparison. -/
@[blueprint "projective_bundle_map_relative_proj_square"]
theorem projectiveBundleMap_relativeProj_square {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (e : (Scheme.Modules.pullback g).obj D.obj ≅ D'.obj) :
    ∃ (φ : ((QuasicoherentSheaf.pullback g).obj D).obj ⟶ D'.obj) (hφ : Epi φ),
      letI := hφ
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ φ = e.hom ∧
      ∃ k : ((gradedSymmetricAlgebra T').obj D').obj.relativeProj ⟶
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProj,
        k = projectiveBundle.mapOfEpi φ ≫ projectiveBundle.pullbackHom g D ∧
        @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
            e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)) ≫
            (projectiveBundleIsoRelativeProj D).hom =
          (projectiveBundleIsoRelativeProj D').hom ≫ k := by
  classical
  set Fp : QuasicoherentSheaf T' := (QuasicoherentSheaf.pullback g).obj D with hFpdef
  have hα : Fp.obj = (Scheme.Modules.pullback g).obj D.obj :=
    QuasicoherentSheaf.pullback_obj_obj g D
  haveI : IsIso e.hom := Iso.isIso_hom e
  have hφepi : Epi (eqToHom hα ≫ e.hom) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα).isIso_hom))
      (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom e))
  haveI := hφepi
  have hθepi : Epi (eqToHom hα.symm) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα.symm).isIso_hom)
  haveI := hθepi
  have hθeq : eqToHom hα.symm ≫ eqToHom hα = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  -- The module map over the identity of `T'` corresponding to `φ`.
  let φ' : (Scheme.Modules.pullback (𝟙 T')).obj Fp.obj ⟶ D'.obj :=
    (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ (eqToHom hα ≫ e.hom)
  have hφ'epi : Epi φ' := by
    have h1 : Epi ((Scheme.Modules.pullbackId T').hom.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T').app Fp.obj))
    exact epi_comp' h1 hφepi
  haveI := hφ'epi
  have hψ : (Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ' = eqToHom hα ≫ e.hom := by
    show (Scheme.Modules.pullbackId T').inv.app Fp.obj ≫
        ((Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ (eqToHom hα ≫ e.hom)) =
      eqToHom hα ≫ e.hom
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (eqToHom hα ≫ e.hom)) (Iso.inv_hom_id_app _ _)).trans
        (Category.id_comp _))
  have hT := projectiveBundleMap_relativeProjMap_transport Fp D' φ'
  have hψepi : Epi ((Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ') := by
    have h1 : Epi ((Scheme.Modules.pullbackId T').inv.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T').app Fp.obj))
    exact epi_comp' h1 hφ'epi
  haveI := hψepi
  have hmap : @projectiveBundle.mapOfEpi T' Fp D'
        ((Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ') hψepi =
      @projectiveBundle.mapOfEpi T' Fp D' (eqToHom hα ≫ e.hom) hφepi := by
    congr 1
  have hT2 : (projectiveBundleIsoRelativeProj D').hom ≫
        @projectiveBundle.mapOfEpi T' Fp D' (eqToHom hα ≫ e.hom) hφepi =
      Scheme.Modules.projectiveBundleMap (𝟙 T') Fp.obj D'.obj φ' ≫
        (projectiveBundleIsoRelativeProj Fp).hom :=
    (congrArg ((projectiveBundleIsoRelativeProj D').hom ≫ ·) hmap).symm.trans hT
  -- Square B: base change compatibility for the identity module map.
  have hB : (projectiveBundleIsoRelativeProj Fp).hom ≫
        projectiveBundle.pullbackHom g D =
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
          (eqToHom hα.symm) hθepi ≫
        (projectiveBundleIsoRelativeProj D).hom :=
    projectiveBundleMap_relativeProj_square_baseChange g D
  -- Composition of the two Hironaka projective-bundle maps.
  have hθcompEpi : Epi ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
      (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫ φ') := by
    haveI : IsIso (eqToHom hα.symm) := (eqToIso hα.symm).isIso_hom
    exact epi_comp' (@IsIso.epi_of_iso _ _ _ _ _
        (Iso.isIso_inv ((Scheme.Modules.pullbackComp (𝟙 T') g).app D.obj)))
      (epi_comp' (@IsIso.epi_of_iso _ _ _ _ _
        (((Scheme.Modules.pullback (𝟙 T')).mapIso (eqToIso hα.symm)).isIso_hom)) hφ'epi)
  haveI := hθcompEpi
  have hcomp := @HodgeAtoms.projectiveBundleMap_comp_pullback_universe T T' T' (𝟙 T') g
    D.obj Fp.obj D'.obj _ _ _ (eqToHom hα.symm) φ' hθepi hφ'epi hθcompEpi
  have hcompId : (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
        (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) =
      (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D.obj := by
    exact (Category.comp_id _).symm.trans (congrArg (fun α => α.app D.obj)
      (Scheme.Modules.pseudofunctor_right_unitality g))
  have hcongr : (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D.obj ≫ e.hom =
      (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
        (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫ φ' := by
    have hnat : (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
        (Scheme.Modules.pullbackId T').hom.app Fp.obj =
      (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
        eqToHom hα.symm := by
      have hn := (Scheme.Modules.pullbackId T').hom.naturality (eqToHom hα.symm)
      exact hn
    have hnat' : (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
          (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ eqToHom hα ≫ e.hom =
        (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
          eqToHom hα.symm ≫ eqToHom hα ≫ e.hom :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (eqToHom hα ≫ e.hom)) hnat)).trans (Category.assoc _ _ _)
    have hθeq' : eqToHom hα.symm ≫ eqToHom hα ≫ e.hom = e.hom :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ e.hom) hθeq).trans (Category.id_comp e.hom))
    show (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D.obj ≫ e.hom =
      (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
        (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
        (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ eqToHom hα ≫ e.hom
    exact (congrArg (· ≫ e.hom) hcompId.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
            (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫ ·)
          hθeq'.symm).trans
          (congrArg ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫ ·) hnat'.symm)))
  have hPBM : @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property
        D'.property e.hom (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)) =
      @Scheme.Modules.projectiveBundleMap.{u} T T' ((𝟙 T') ≫ g) D.obj D'.obj D.property
        D'.property
        ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
          (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫ φ') hθcompEpi :=
    @HodgeAtoms.projectiveBundleMap_congr_pullback_universe T T' g ((𝟙 T') ≫ g)
      (Category.id_comp g) D.obj D'.obj _ _ e.hom _ 
      (@IsIso.epi_of_iso _ _ _ _ e.hom (Iso.isIso_hom e)) hθcompEpi hcongr
  refine ⟨eqToHom hα ≫ e.hom, hφepi, ?_, projectiveBundle.mapOfEpi (eqToHom hα ≫ e.hom) ≫
    projectiveBundle.pullbackHom g D, rfl, ?_⟩
  · show eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ (eqToHom hα ≫ e.hom) = e.hom
    have h1 : eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ eqToHom hα = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.hom) h1).trans (Category.id_comp e.hom))
  · exact (congrArg (· ≫ (projectiveBundleIsoRelativeProj D).hom) (hPBM.trans hcomp.symm)).trans
      (((Category.assoc _ _ _).trans
        (congrArg (Scheme.Modules.projectiveBundleMap (𝟙 T') Fp.obj D'.obj φ' ≫ ·) hB.symm)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ projectiveBundle.pullbackHom g D) hT2.symm)).trans
          (Category.assoc _ _ _)))

end HodgeAtoms.Stack

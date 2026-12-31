module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relative_proj_degree_one_quotient_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projective_bundle_map_relative_proj_square.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.Groupoids.DescentIso
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open TauCeti.AlgebraicGeometry.ProjectiveBundles
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section SchemeTautologicalEpi

/-- The two projective-bundle constructions give the same map under chart comparison, for an
arbitrary epimorphism `m : g^* D ⟶ D'` (not only an isomorphism). -/
theorem projectiveBundleMap_relativeProj_square_epi {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (m : (Scheme.Modules.pullback g).obj D.obj ⟶ D'.obj) [hm : Epi m] :
    ∃ (φ : ((QuasicoherentSheaf.pullback g).obj D).obj ⟶ D'.obj) (hφ : Epi φ),
      letI := hφ
      eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ φ = m ∧
      ∃ k : ((gradedSymmetricAlgebra T').obj D').obj.relativeProj ⟶
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProj,
        k = projectiveBundle.mapOfEpi φ ≫ projectiveBundle.pullbackHom g D ∧
        @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property D'.property
            m hm ≫
            (projectiveBundleIsoRelativeProj D).hom =
          (projectiveBundleIsoRelativeProj D').hom ≫ k := by
  classical
  set Fp : QuasicoherentSheaf T' := (QuasicoherentSheaf.pullback g).obj D with hFpdef
  have hα : Fp.obj = (Scheme.Modules.pullback g).obj D.obj :=
    QuasicoherentSheaf.pullback_obj_obj g D
  have hφepi : Epi (eqToHom hα ≫ m) :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα).isIso_hom))
      (hm)
  haveI := hφepi
  have hθepi : Epi (eqToHom hα.symm) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα.symm).isIso_hom)
  haveI := hθepi
  have hθeq : eqToHom hα.symm ≫ eqToHom hα = 𝟙 _ :=
    (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  -- The module map over the identity of `T'` corresponding to `φ`.
  let φ' : (Scheme.Modules.pullback (𝟙 T')).obj Fp.obj ⟶ D'.obj :=
    (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ (eqToHom hα ≫ m)
  have hφ'epi : Epi φ' := by
    have h1 : Epi ((Scheme.Modules.pullbackId T').hom.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackId T').app Fp.obj))
    exact epi_comp' h1 hφepi
  haveI := hφ'epi
  have hψ : (Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ' = eqToHom hα ≫ m := by
    show (Scheme.Modules.pullbackId T').inv.app Fp.obj ≫
        ((Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ (eqToHom hα ≫ m)) =
      eqToHom hα ≫ m
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (eqToHom hα ≫ m)) (Iso.inv_hom_id_app _ _)).trans
        (Category.id_comp _))
  have hT := projectiveBundleMap_relativeProjMap_transport Fp D' φ'
  have hψepi : Epi ((Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ') := by
    have h1 : Epi ((Scheme.Modules.pullbackId T').inv.app Fp.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackId T').app Fp.obj))
    exact epi_comp' h1 hφ'epi
  haveI := hψepi
  have hmap : @projectiveBundle.mapOfEpi T' Fp D'
        ((Scheme.Modules.pullbackId T').inv.app Fp.obj ≫ φ') hψepi =
      @projectiveBundle.mapOfEpi T' Fp D' (eqToHom hα ≫ m) hφepi := by
    congr 1
  have hT2 : (projectiveBundleIsoRelativeProj D').hom ≫
        @projectiveBundle.mapOfEpi T' Fp D' (eqToHom hα ≫ m) hφepi =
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
  have hcongr : (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D.obj ≫ m =
      (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
        (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫ φ' := by
    have hnat : (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
        (Scheme.Modules.pullbackId T').hom.app Fp.obj =
      (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
        eqToHom hα.symm := by
      have hn := (Scheme.Modules.pullbackId T').hom.naturality (eqToHom hα.symm)
      exact hn
    have hnat' : (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
          (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ eqToHom hα ≫ m =
        (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫
          eqToHom hα.symm ≫ eqToHom hα ≫ m :=
      ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (eqToHom hα ≫ m)) hnat)).trans (Category.assoc _ _ _)
    have hθeq' : eqToHom hα.symm ≫ eqToHom hα ≫ m = m :=
      (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ m) hθeq).trans (Category.id_comp m))
    show (Scheme.Modules.pullbackCongr (Category.id_comp g)).hom.app D.obj ≫ m =
      (Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
        (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫
        (Scheme.Modules.pullbackId T').hom.app Fp.obj ≫ eqToHom hα ≫ m
    exact (congrArg (· ≫ m) hcompId.symm).trans
      ((Category.assoc _ _ _).trans
        ((congrArg ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
            (Scheme.Modules.pullbackId T').hom.app ((Scheme.Modules.pullback g).obj D.obj) ≫ ·)
          hθeq'.symm).trans
          (congrArg ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫ ·) hnat'.symm)))
  have hPBM : @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj D'.obj D.property
        D'.property m hm =
      @Scheme.Modules.projectiveBundleMap.{u} T T' ((𝟙 T') ≫ g) D.obj D'.obj D.property
        D'.property
        ((Scheme.Modules.pullbackComp (𝟙 T') g).inv.app D.obj ≫
          (Scheme.Modules.pullback (𝟙 T')).map (eqToHom hα.symm) ≫ φ') hθcompEpi :=
    @HodgeAtoms.projectiveBundleMap_congr_pullback_universe T T' g ((𝟙 T') ≫ g)
      (Category.id_comp g) D.obj D'.obj _ _ m _ 
      hm hθcompEpi hcongr
  refine ⟨eqToHom hα ≫ m, hφepi, ?_, projectiveBundle.mapOfEpi (eqToHom hα ≫ m) ≫
    projectiveBundle.pullbackHom g D, rfl, ?_⟩
  · show eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ (eqToHom hα ≫ m) = m
    have h1 : eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm ≫ eqToHom hα = 𝟙 _ :=
      (eqToHom_trans _ _).trans (eqToHom_refl _ _)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m) h1).trans (Category.id_comp m))
  · exact (congrArg (· ≫ (projectiveBundleIsoRelativeProj D).hom) (hPBM.trans hcomp.symm)).trans
      (((Category.assoc _ _ _).trans
        (congrArg (Scheme.Modules.projectiveBundleMap (𝟙 T') Fp.obj D'.obj φ' ≫ ·) hB.symm)).trans
        (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ projectiveBundle.pullbackHom g D) hT2.symm)).trans
          (Category.assoc _ _ _)))


/-- For an epimorphism `m : g^* D ⟶ D'`, there is a unique isomorphism
`f^* 𝒪_{P(D)}(1) ≅ 𝒪_{P(D')}(1)` intertwining the canonical degree-one quotients, where
`f : P(D') ⟶ P(D)` is the projective-bundle map of `m`. -/
theorem schemeTautologicalO1_epiBaseChange_exists {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) (D' : QuasicoherentSheaf T')
    (m : (Scheme.Modules.pullback g).obj D.obj ⟶ D'.obj) [hm : Epi m] :
    let f : Scheme.Modules.projectiveBundle (D'.obj : T'.Modules) ⟶
        Scheme.Modules.projectiveBundle (D.obj : T.Modules) :=
      @Scheme.Modules.projectiveBundleMap.{u} T T' g
        D.obj D'.obj D.property D'.property m hm
    let π := Scheme.Modules.projectiveBundleπ (D.obj : T.Modules)
    let π' := Scheme.Modules.projectiveBundleπ (D'.obj : T'.Modules)
    let hsq : f ≫ π = π' ≫ g :=
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ g D.obj D'.obj m
    ∃! ι : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
        schemeTautologicalO1 D',
      (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
        (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
        (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
        eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm ≫
        ι.hom.hom =
      (Scheme.Modules.pullback π').map m ≫ schemeQuasicoherentDegreeOneQuotient D' := by
  intro f π π' hsq
  classical
  let q := (Scheme.Modules.pullbackComp π' g).hom.app D.obj ≫
    (Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj ≫
    (Scheme.Modules.pullbackComp f π).inv.app D.obj ≫
    (Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D) ≫
    eqToHom (InvertibleSheaf.pullback_obj_obj f (schemeTautologicalO1 D)).symm
  let q' := (Scheme.Modules.pullback π').map m ≫ schemeQuasicoherentDegreeOneQuotient D'
  change ∃! ι : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
    schemeTautologicalO1 D', q ≫ ι.hom.hom = q'
  have := schemeTautologicalQuotient_epi D
  have := schemeTautologicalQuotient_epi D'
  have : (Scheme.Modules.pullback f).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction f)
  have : (Scheme.Modules.pullback π').PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_adjunction (Scheme.Modules.pullbackPushforwardAdjunction π')
  have : Epi ((Scheme.Modules.pullback f).map (schemeQuasicoherentDegreeOneQuotient D)) :=
    Functor.map_epi _ _
  have : Epi ((Scheme.Modules.pullback π').map m) := Functor.map_epi _ _
  have : Epi q := by
    dsimp only [q]
    have h₁ : Epi ((Scheme.Modules.pullbackComp π' g).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackComp π' g).app D.obj))
    have h₂ : Epi ((Scheme.Modules.pullbackCongr hsq.symm).hom.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom ((Scheme.Modules.pullbackCongr hsq.symm).app D.obj))
    have h₃ : Epi ((Scheme.Modules.pullbackComp f π).inv.app D.obj) :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv ((Scheme.Modules.pullbackComp f π).app D.obj))
    exact epi_comp' h₁ (epi_comp' h₂ (epi_comp' h₃
      (epi_comp' inferInstance (IsIso.epi_of_iso _))))
  have hq'epi : Epi q' := epi_comp' inferInstance (schemeTautologicalQuotient_epi D')
  obtain ⟨φ, hφepi, hφm, k, hk, hsqr⟩ := projectiveBundleMap_relativeProj_square_epi g D D' m
  obtain ⟨w, ψ, hψ⟩ := relativeProj_degreeOneQuotient_pullback g D D' φ m hφm k hk
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).obj ⟶
      (schemeTautologicalO1 D').obj, q ≫ Ψ = q' :=
    tautologicalQuotient_factorization_transport g D D' m f hsq k hsqr w ψ hψ
  have : Epi Ψ := epi_of_epi_fac hΨ
  have := ((InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D)).property
  have := (schemeTautologicalO1 D').property
  have : IsIso Ψ := Scheme.Modules.Hom.isIso_of_epi_of_isInvertible Ψ
  let φ' : (InvertibleSheaf.pullback f).obj (schemeTautologicalO1 D) ≅
      schemeTautologicalO1 D' := ObjectProperty.isoMk _ (asIso Ψ)
  have hφ' : q ≫ φ'.hom.hom = q' := hΨ
  refine ⟨φ', hφ', ?_⟩
  intro ψ' hψ'
  apply Iso.ext
  apply (ObjectProperty.ι _).map_injective
  exact (cancel_epi q).mp (hψ'.trans hφ'.symm)

end SchemeTautologicalEpi

end HodgeAtoms.Stack

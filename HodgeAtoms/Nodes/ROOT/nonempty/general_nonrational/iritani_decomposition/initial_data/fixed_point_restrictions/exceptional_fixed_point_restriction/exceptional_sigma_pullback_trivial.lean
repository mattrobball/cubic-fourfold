module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.chern_operator_one.helpers
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalO1
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
public import TauCeti.AlgebraicGeometry.Modules.Biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fixed_point_restrictions.exceptional_fixed_point_restriction.exceptional_sigma_pullback_o1_conjugate

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bundle
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Bundle

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

set_option backward.isDefEq.respectTransparency.types false in
/-- The section `σ` is the zero section of `g`, and the exceptional hyperplane line
pulled back along it to the centre is the trivial line: it is isomorphic to the
structure sheaf. -/
@[blueprint "exceptional_sigma_pullback_trivial"]
theorem exceptionalSigmaPullbackTrivial
    {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (σ : Z[X,I] ⟶ D̂[X,I])
    (hσ : σ ≫ masterBlowupExceptionalι X I = g.centerComponent) :
    Nonempty ((Scheme.Modules.pullback σ.left).obj
      (((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
        g.deformationCartier.toInvertibleSheaf).obj) ≅ 𝟙_ I.subscheme.Modules) := by
  let Fq : QuasicoherentSheaf I.subscheme := ⟨_, g.sumQC⟩
  have hσleft : σ.left ≫ (E[X,I]).subschemeι = g.zeroSection ≫ (E[X,I]).subschemeι := by
    have h1 : σ.left ≫ (masterBlowupExceptionalι X I).left = g.centerComponent.left :=
      congrArg (fun φ => φ.left) hσ
    rw [masterBlowupExceptionalι_left] at h1
    have h2 := congrArg (· ≫ eqToHom (masterBlowup_left X I)) h1
    simp only [Category.assoc] at h2 ⊢
    rw [eqToHom_trans] at h2
    simp only [eqToHom_refl, Category.comp_id] at h2
    rw [h2]
    exact g.center_eq
  have hσeq : σ.left = g.zeroSection :=
    (cancel_mono (E[X,I]).subschemeι).mp hσleft
  have eT : (((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
        g.deformationCartier.toInvertibleSheaf).obj)
      ≅ (((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
        (Stack.schemeTautologicalO1
          Fq)).obj) :=
    ⟨g.deformationTautologicalIso.inv.hom, g.deformationTautologicalIso.hom.hom,
      ObjectProperty.isoInv_hom_id_hom _, ObjectProperty.isoHom_inv_id_hom _⟩
  have hiso1 : (Scheme.Modules.pullback σ.left).obj
        (((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
          g.deformationCartier.toInvertibleSheaf).obj)
      ≅ (Scheme.Modules.pullback (g.zeroSection ≫ g.deformationExceptional.hom)).obj
        (Stack.schemeTautologicalO1
          Fq).obj := by
    rw [hσeq]
    calc (Scheme.Modules.pullback g.zeroSection).obj
          (((InvertibleSheaf.pullback (E[X,I]).subschemeι).obj
            g.deformationCartier.toInvertibleSheaf).obj)
        ≅ (Scheme.Modules.pullback g.zeroSection).obj
          ((Scheme.Modules.pullback (E[X,I]).subschemeι).obj
            g.deformationCartier.toInvertibleSheaf.obj) :=
          eqToIso (congrArg _ (InvertibleSheaf.pullback_obj_obj _ _))
      _ ≅ (Scheme.Modules.pullback g.zeroSection).obj
          (((InvertibleSheaf.pullback g.deformationExceptional.hom).obj
            (Stack.schemeTautologicalO1
              Fq)).obj) :=
          (Scheme.Modules.pullback g.zeroSection).mapIso eT
      _ ≅ (Scheme.Modules.pullback g.zeroSection).obj
          ((Scheme.Modules.pullback g.deformationExceptional.hom).obj
            (Stack.schemeTautologicalO1
              Fq).obj) :=
          eqToIso (congrArg _ (InvertibleSheaf.pullback_obj_obj _ _).symm)
      _ ≅ (Scheme.Modules.pullback (g.zeroSection ≫ g.deformationExceptional.hom)).obj
          (Stack.schemeTautologicalO1
            Fq).obj :=
          (Scheme.Modules.pullbackComp g.zeroSection
            g.deformationExceptional.hom).app _
  -- Now identify the bundle map in `g.zeroSection_trivial_summand` with the
  -- conjugate projective-bundle map of the proved `O(1)` pullback lemma.
  let Oq : QuasicoherentSheaf I.subscheme := ⟨𝟙_ I.subscheme.Modules, g.unitQC⟩
  haveI : (𝟙_ I.subscheme.Modules).IsQuasicoherent := g.unitQC
  haveI : IsIso (𝟙_ I.subscheme.Modules).projectiveBundleπ := g.unitProjectiveBundle
  let φfield : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj Fq.obj ⟶ Oq.obj :=
    (Scheme.Modules.pullbackId I.subscheme).hom.app Fq.obj ≫ biprod.snd
  have hφepi : Epi φfield := by
    show Epi ((Scheme.Modules.pullbackId I.subscheme).hom.app Fq.obj ≫ biprod.snd)
    infer_instance
  let qmap : Fq.obj ⟶ Oq.obj :=
    (Scheme.Modules.pullbackId I.subscheme).inv.app Fq.obj ≫ φfield
  have hqepi : Epi qmap :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _
      (Iso.isIso_inv ((Scheme.Modules.pullbackId I.subscheme).app Fq.obj))) hφepi
  haveI : Epi φfield := hφepi
  have htr := @Stack.projectiveBundleMap_relativeProjMap_transport I.subscheme Fq Oq
    φfield hφepi
  haveI : Epi qmap := hqepi
  have hbmap : @Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj
        Fq.property Oq.property φfield hφepi =
      (Stack.projectiveBundleIsoRelativeProj Oq).hom ≫
        @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi I.subscheme Fq Oq qmap hqepi ≫
        (Stack.projectiveBundleIsoRelativeProj Fq).inv := by
    calc @Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj
            Fq.property Oq.property φfield hφepi
        = (@Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj
            Fq.property Oq.property φfield hφepi ≫
            (Stack.projectiveBundleIsoRelativeProj Fq).hom) ≫
            (Stack.projectiveBundleIsoRelativeProj Fq).inv := by
          rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = ((Stack.projectiveBundleIsoRelativeProj Oq).hom ≫
            @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi I.subscheme Fq Oq qmap hqepi) ≫
            (Stack.projectiveBundleIsoRelativeProj Fq).inv :=
          congrArg (· ≫ (Stack.projectiveBundleIsoRelativeProj Fq).inv) htr.symm
      _ = (Stack.projectiveBundleIsoRelativeProj Oq).hom ≫
            @TauCeti.AlgebraicGeometry.ProjectiveBundles.projectiveBundle.mapOfEpi I.subscheme Fq Oq qmap hqepi ≫
            (Stack.projectiveBundleIsoRelativeProj Fq).inv :=
          Category.assoc _ _ _
  have hzs : g.zeroSection ≫ g.deformationExceptional.hom =
      CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ ≫
        @Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi :=
    g.zeroSection_trivial_summand
  haveI : Epi qmap := hqepi
  obtain ⟨eInv⟩ := exceptionalSigmaPullbackO1Conjugate Fq Oq qmap
  have eMod : (Scheme.Modules.pullback
        (@Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).obj
        (Stack.schemeTautologicalO1 Fq).obj ≅
      (Stack.schemeTautologicalO1 Oq).obj :=
    eqToIso (congrArg (fun f => (Scheme.Modules.pullback f).obj
        (Stack.schemeTautologicalO1 Fq).obj) hbmap) ≪≫
      eqToIso (InvertibleSheaf.pullback_obj_obj _ _).symm ≪≫
      ⟨eInv.hom.hom, eInv.inv.hom, ObjectProperty.isoHom_inv_id_hom _,
        ObjectProperty.isoInv_hom_id_hom _⟩
  have hpiso : IsIso ((gradedSymmetricAlgebra I.subscheme).obj Oq).obj.relativeProjToBase := by
    have hcomp : IsIso ((Stack.projectiveBundleIsoRelativeProj Oq).hom ≫
        ((gradedSymmetricAlgebra I.subscheme).obj Oq).obj.relativeProjToBase) := by
      rw [Stack.projectiveBundleIsoRelativeProj_toBase Oq]
      exact g.unitProjectiveBundle
    exact IsIso.of_isIso_comp_left (Stack.projectiveBundleIsoRelativeProj Oq).hom _
  have hOinv : SheafOfModules.isInvertible I.subscheme Oq.obj :=
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_unit I.subscheme
  obtain ⟨eO1⟩ := ChernOpOne.pullback_O1_iso_of_invertible I.subscheme Oq hOinv hpiso
  have eO1' : (Scheme.Modules.pullback
        (𝟙_ I.subscheme.Modules).projectiveBundleπ).obj (𝟙_ I.subscheme.Modules) ≅
      (Stack.schemeTautologicalO1 Oq).obj := eO1
  have step1 : (Scheme.Modules.pullback
        (g.zeroSection ≫ g.deformationExceptional.hom)).obj
        (Stack.schemeTautologicalO1 Fq).obj ≅
      (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ ≫
          @Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).obj
        (Stack.schemeTautologicalO1 Fq).obj :=
    (Scheme.Modules.pullbackCongr hzs).app _
  have step2 : (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ ≫
          @Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).obj
        (Stack.schemeTautologicalO1 Fq).obj ≅
      (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        ((Scheme.Modules.pullback
          (@Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).obj
          (Stack.schemeTautologicalO1 Fq).obj) :=
    (Scheme.Modules.pullbackComp
      (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)
      (@Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).symm.app _
  have step3 : (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        ((Scheme.Modules.pullback
          (@Scheme.Modules.projectiveBundleMap _ _ (𝟙 I.subscheme) Fq.obj Oq.obj Fq.property Oq.property φfield hφepi)).obj
          (Stack.schemeTautologicalO1 Fq).obj) ≅
      (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        (Stack.schemeTautologicalO1 Oq).obj :=
    (Scheme.Modules.pullback
      (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).mapIso eMod
  have step4 : (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        (Stack.schemeTautologicalO1 Oq).obj ≅
      (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        ((Scheme.Modules.pullback
          (𝟙_ I.subscheme.Modules).projectiveBundleπ).obj
          (𝟙_ I.subscheme.Modules)) :=
    (Scheme.Modules.pullback
      (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).mapIso eO1'.symm
  have step5 : (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        ((Scheme.Modules.pullback
          (𝟙_ I.subscheme.Modules).projectiveBundleπ).obj
          (𝟙_ I.subscheme.Modules)) ≅
      (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ ≫
          (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        (𝟙_ I.subscheme.Modules) :=
    (Scheme.Modules.pullbackComp
      (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ)
      (𝟙_ I.subscheme.Modules).projectiveBundleπ).app _
  have step6 : (Scheme.Modules.pullback
        (CategoryTheory.inv (𝟙_ I.subscheme.Modules).projectiveBundleπ ≫
          (𝟙_ I.subscheme.Modules).projectiveBundleπ)).obj
        (𝟙_ I.subscheme.Modules) ≅
      (Scheme.Modules.pullback (𝟙 I.subscheme)).obj (𝟙_ I.subscheme.Modules) :=
    (Scheme.Modules.pullbackCongr
      (CategoryTheory.IsIso.inv_hom_id
        (𝟙_ I.subscheme.Modules).projectiveBundleπ)).app _
  have step7 : (Scheme.Modules.pullback (𝟙 I.subscheme)).obj
        (𝟙_ I.subscheme.Modules) ≅ 𝟙_ I.subscheme.Modules :=
    (Scheme.Modules.pullbackId I.subscheme).app _
  exact ⟨hiso1 ≪≫ step1 ≪≫ step2 ≪≫ step3 ≪≫ step4 ≪≫ step5 ≪≫ step6 ≪≫ step7⟩

end HodgeAtoms

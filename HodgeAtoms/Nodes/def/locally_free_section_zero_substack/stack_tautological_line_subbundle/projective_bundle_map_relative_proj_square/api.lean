module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import all TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import all TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
import all TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Basic
import all TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
import all TauCeti.AlgebraicGeometry.RelativeProj.Map
import all TauCeti.AlgebraicGeometry.RelativeProj.BaseChange.Basic
import all TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms.Stack

universe u


/-- Base-change compatibility of the canonical projective-bundle to relative-`Proj`
isomorphism for the pullback module: the isomorphism for `g^* D` followed by
`pullbackHom g D` is the Hironaka projective-bundle map of the canonical identification
of `(pullback g).obj D.obj` with the underlying module of `g^* D`, followed by the
isomorphism for `D`. -/
@[blueprint "projective_bundle_map_relative_proj_square_base_change"]
theorem projectiveBundleMap_relativeProj_square_baseChange {T' T : Scheme.{u}} (g : T' ⟶ T)
    (D : QuasicoherentSheaf T) :
    (projectiveBundleIsoRelativeProj ((QuasicoherentSheaf.pullback g).obj D)).hom ≫
        projectiveBundle.pullbackHom g D =
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj
          ((QuasicoherentSheaf.pullback g).obj D).obj D.property
          ((QuasicoherentSheaf.pullback g).obj D).property
          (eqToHom (QuasicoherentSheaf.pullback_obj_obj g D).symm)
          (@IsIso.epi_of_iso _ _ _ _ _
            ((eqToIso (QuasicoherentSheaf.pullback_obj_obj g D).symm).isIso_hom)) ≫
        (projectiveBundleIsoRelativeProj D).hom := by
  set Fp : QuasicoherentSheaf T' := (QuasicoherentSheaf.pullback g).obj D with hFpdef
  have hα : Fp.obj = (Scheme.Modules.pullback g).obj D.obj :=
    QuasicoherentSheaf.pullback_obj_obj g D
  have hθepi : Epi (eqToHom hα.symm) :=
    @IsIso.epi_of_iso _ _ _ _ _ ((eqToIso hα.symm).isIso_hom)
  haveI := hθepi
  have equiv_ι : ∀ {S : Scheme.{u}} (E : QuasicoherentSheaf S) (W : S.affineOpens)
      (t : Γ(E.obj, W.1)),
      gradedSymmetricAlgebraSectionsEquiv E W.2
          (SymmetricAlgebra.ι Γ(S, W.1) ((Scheme.Modules.sectionsFunctor W.1).obj E.obj) t) =
        DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso E).inv.app W.1 t) := by
    intro S E W t
    exact (congrArg (gradedSymmetricAlgebraSectionsEquiv E W.2) (gradedSymmetricAlgebraSectionsEquiv_symm_of_one E W t).symm).trans
      (AlgEquiv.apply_symm_apply _ _)
  have hB2 : GradedQuasicoherentAlgebra.relativeProjPullbackHom
        ((gradedSymmetricAlgebra T).obj D) g =
      (projectiveBundle.relativeProjPullbackIso g D).inv ≫
        (projectiveBundleIsoRelativeProj Fp).inv ≫
        @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
          (eqToHom hα.symm) hθepi ≫
        (projectiveBundleIsoRelativeProj D).hom := by
    apply GradedQuasicoherentAlgebra.relativeProj_pullback_hom_ext
    intro V U hVU
    set V' : T'.affineOpens := ⟨V.1, V.2⟩ with hV'def
    set U' : T.affineOpens := ⟨U.1, U.2⟩ with hU'def
    have hVU' : (V' : T'.Opens) ≤ g ⁻¹ᵁ (U' : T.Opens) := hVU
    obtain ⟨m, hm, hs, h3⟩ := @Scheme.Modules.projectiveBundleMap_chart T T' g D.obj Fp.obj
      _ _ (eqToHom hα.symm) hθepi U' V' hVU'
    haveI : ∀ n, (((ObjectProperty.ι _).obj
        ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra T).obj D))).X n).IsQuasicoherent :=
      fun n => (inferInstance : (((GradedQuasicoherentAlgebra.pullback g).obj
        ((gradedSymmetricAlgebra T).obj D)).obj.X n).IsQuasicoherent)
    haveI : ∀ n, (((ObjectProperty.ι _).obj
        ((gradedSymmetricAlgebra T').obj Fp)).X n).IsQuasicoherent :=
      fun n => (inferInstance : ((((gradedSymmetricAlgebra T').obj Fp).obj).X
        n).IsQuasicoherent)
    letI : Module Γ(T, (U' : T.Opens)) Γ(D.obj, (U' : T.Opens)) := ModuleCat.isModule _
    letI : Module Γ(T', (V' : T'.Opens)) Γ(Fp.obj, (V' : T'.Opens)) := ModuleCat.isModule _
    have h1 : ((GradedQuasicoherentAlgebra.pullback g).obj
          ((gradedSymmetricAlgebra T).obj D)).obj.relativeProjCover.f V ≫
        (projectiveBundle.relativeProjPullbackIso g D).inv =
        Proj.map (CommMon.gradedSectionsGradedHom
          ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv V.toOpens)
          (CommMon.irrelevant_le_map_of_isIso _ _) ≫
          ((gradedSymmetricAlgebra T').obj Fp).obj.relativeProjCover.f V := by
      have hinv : (projectiveBundle.relativeProjPullbackIso g D).inv =
          CommMon.relativeProjMap
            ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv
            (fun U _ => CommMon.irrelevant_le_map_of_isIso _ U) := by
        have hrel : projectiveBundle.relativeProjPullbackIso g D =
            CommMon.relativeProjMapIso
              ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)) := rfl
        rw [hrel]
        exact CommMon.relativeProjMapIso_inv
          ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D))
      rw [hinv]
      exact (CommMon.relativeProjCover_f_relativeProjMap _ _ V).trans
        (congrArg (· ≫ _) (CommMon.relativeProjFunctorMap_app _ _ V))
    have h2 : ((gradedSymmetricAlgebra T').obj Fp).obj.relativeProjCover.f V ≫
          (projectiveBundleIsoRelativeProj Fp).inv =
        projectiveBundleChartFromRelProj Fp V ≫
          colimit.ι (projectiveBundleGluingData (Fp.obj : T'.Modules)).functor V' :=
      colimit.ι_desc _ _
    have hr1 : ((GradedQuasicoherentAlgebra.pullback g).obj
            ((gradedSymmetricAlgebra T).obj D)).obj.relativeProjCover.f V ≫
          (projectiveBundle.relativeProjPullbackIso g D).inv ≫
          (projectiveBundleIsoRelativeProj Fp).inv ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
            (eqToHom hα.symm) hθepi ≫
          (projectiveBundleIsoRelativeProj D).hom =
        Proj.map (CommMon.gradedSectionsGradedHom
            ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv V.toOpens)
            (CommMon.irrelevant_le_map_of_isIso _ _) ≫
          ((gradedSymmetricAlgebra T').obj Fp).obj.relativeProjCover.f V ≫
          (projectiveBundleIsoRelativeProj Fp).inv ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
            (eqToHom hα.symm) hθepi ≫
          (projectiveBundleIsoRelativeProj D).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1)).trans (Category.assoc _ _ _)
    have hr2 : ((gradedSymmetricAlgebra T').obj Fp).obj.relativeProjCover.f V ≫
          (projectiveBundleIsoRelativeProj Fp).inv ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
            (eqToHom hα.symm) hθepi ≫
          (projectiveBundleIsoRelativeProj D).hom =
        projectiveBundleChartFromRelProj Fp V ≫
          colimit.ι (projectiveBundleGluingData (Fp.obj : T'.Modules)).functor V' ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
            (eqToHom hα.symm) hθepi ≫
          (projectiveBundleIsoRelativeProj D).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h2)).trans (Category.assoc _ _ _)
    have hr3 : colimit.ι (projectiveBundleGluingData (Fp.obj : T'.Modules)).functor
            V' ≫
          @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
            (eqToHom hα.symm) hθepi ≫
          (projectiveBundleIsoRelativeProj D).hom =
        affineProjectiveBundle.mapHom
            (CommRingCat.ofHom
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom)) m hs ≫
          colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor U' ≫
          (projectiveBundleIsoRelativeProj D).hom :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h3)).trans (Category.assoc _ _ _)
    have hr4 : colimit.ι (projectiveBundleGluingData (D.obj : T.Modules)).functor
            U' ≫
          (projectiveBundleIsoRelativeProj D).hom =
        projectiveBundleChartToRelProj D U' ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
            U' :=
      colimit.ι_desc _ _
    refine (GradedQuasicoherentAlgebra.relativeProjCover_f_relativeProjPullbackHom
      ((gradedSymmetricAlgebra T).obj D) g V U hVU).trans ?_
    erw [hr1, hr2, hr3, congrArg (affineProjectiveBundle.mapHom
      (CommRingCat.ofHom ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom)) m hs ≫ ·)
      hr4]
    show Proj.map (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom g
            ((gradedSymmetricAlgebra T).obj D) hVU) _ ≫
          ((gradedSymmetricAlgebra T).obj D).obj.relativeProjCover.f U =
        Proj.map (CommMon.gradedSectionsGradedHom
            ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv V.toOpens) _ ≫
          Proj.map (symmetricAlgebraSectionsGradedHom Fp V.toOpens V.property) _ ≫
          Proj.map (SymmetricAlgebra.hironakaGradedMap
            ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom) m) _ ≫
          Proj.map (symmetricAlgebraSectionsGradedHomInv D U.toOpens U.property) _ ≫
          colimit.ι ((gradedSymmetricAlgebra T).obj D).obj.relativeProjGluingData.functor
            ⟨U.1, U.2⟩
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (Proj.map_comp _ _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (Proj.map_comp _ _ _ _))
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ _) (Proj.map_comp _ _ _ _))
    congr 1
    apply Proj.map_congr
    apply GradedRingHom.ext
    intro a
    have hψ' : ((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv =
        (ObjectProperty.ι _).map (symmetricAlgebraPullbackToPullback g D) := by
      simp
    show GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom g
          ((gradedSymmetricAlgebra T).obj D) hVU a =
        CommMon.gradedSectionsGradedHom
          (((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso g D)).inv) V.toOpens
          (symmetricAlgebraSectionsGradedHom Fp V.toOpens V.property
            (SymmetricAlgebra.hironakaGradedMap
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom) m
              (symmetricAlgebraSectionsGradedHomInv D U.toOpens U.property a)))
    rw [hψ']
    simp only [CommMon.gradedSectionsGradedHom_apply]
    have hinvD : ∀ x, symmetricAlgebraSectionsGradedHomInv D U.toOpens U.property x =
        (gradedSymmetricAlgebraSectionsEquiv D U.property).symm x := fun _ => rfl
    have hsymmFp : ∀ x, symmetricAlgebraSectionsGradedHom Fp V.toOpens V.property x =
        gradedSymmetricAlgebraSectionsEquiv Fp V.property x := fun _ => rfl
    erw [hinvD, hsymmFp]
    generalize hb : (gradedSymmetricAlgebraSectionsEquiv D U.property).symm a = b
    have ha : a = gradedSymmetricAlgebraSectionsEquiv D U.property b := by
      rw [← hb]
      exact (AlgEquiv.apply_symm_apply _ _).symm
    rw [ha]
    clear ha hb a
    induction b using SymmetricAlgebra.induction with
    | algebraMap r =>
        have hσ : ∀ r' : Γ(T, U.toOpens),
            ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom) r' =
              g.appLE U.toOpens V.toOpens hVU r' := fun r' => rfl
        have hhir : SymmetricAlgebra.hironakaGradedMap
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom) m
              (algebraMap Γ(T, U.toOpens)
                (SymmetricAlgebra Γ(T, U.toOpens) ((Scheme.Modules.sectionsFunctor U.toOpens).obj D.obj)) r) =
            algebraMap Γ(T', V.toOpens)
              (SymmetricAlgebra Γ(T', V.toOpens) ((Scheme.Modules.sectionsFunctor V.toOpens).obj Fp.obj))
             (((T'.presheaf.map (homOfLE hVU').op).hom.comp
                (g.app (U' : T.Opens)).hom) r) := by
          letI : Algebra Γ(T, U.toOpens)
              (SymmetricAlgebra Γ(T', V.toOpens) ((Scheme.Modules.sectionsFunctor V.toOpens).obj Fp.obj)) :=
            _root_.SymmetricAlgebra.algebraOfRingHom
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom)
          change @SymmetricAlgebra.lift _ _ _ _ _ _ _
              (_root_.SymmetricAlgebra.algebraOfRingHom
                ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom))
              (SymmetricAlgebra.ιₛₗ _ m)
              ((algebraMap _ _) r) = _
          exact @AlgHom.commutes _ _ _ _ _ _ _
            (_root_.SymmetricAlgebra.algebraOfRingHom
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom)) _ r
        rw [(gradedSymmetricAlgebraSectionsEquiv D U.property).commutes r, hhir,
          (gradedSymmetricAlgebraSectionsEquiv Fp V.property).commutes]
        rw [GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
          GradedQuasicoherentAlgebra.pullbackGradedSections_algebraMap]
        erw [AlgHom.commutes]
        exact congrArg _ (hσ r).symm
    | ι s =>
        have hhirι : SymmetricAlgebra.hironakaGradedMap
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom) m
              (SymmetricAlgebra.ι Γ(T, U.toOpens) ((Scheme.Modules.sectionsFunctor U.toOpens).obj D.obj) s) =
            SymmetricAlgebra.ι Γ(T', V.toOpens) ((Scheme.Modules.sectionsFunctor V.toOpens).obj Fp.obj) (m s) := by
          letI : Algebra Γ(T, (U' : T.Opens))
              (SymmetricAlgebra Γ(T', (V' : T'.Opens)) Γ(Fp.obj, (V' : T'.Opens))) :=
            _root_.SymmetricAlgebra.algebraOfRingHom
              ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom)
          change @SymmetricAlgebra.lift _ _ _ _ _ _ _
              (_root_.SymmetricAlgebra.algebraOfRingHom
                ((T'.presheaf.map (homOfLE hVU').op).hom.comp (g.app (U' : T.Opens)).hom))
              (SymmetricAlgebra.ιₛₗ _ m)
              (SymmetricAlgebra.ι _ _ s) = _
          exact SymmetricAlgebra.lift_ι_apply (SymmetricAlgebra.ιₛₗ _ m) s
        rw [hhirι, equiv_ι D ⟨U.toOpens, U.property⟩ s,
          equiv_ι Fp ⟨V.toOpens, V.property⟩ (m s)]
        erw [CommMon.gradedSectionsMap_of]
        apply DirectSum.ext
        intro n
        by_cases hn : n = 1
        · subst hn
          have hdeg0 := congrArg (fun φ => Scheme.Modules.Hom.app φ V.toOpens (m s))
            (congrArg (fun φ => φ.hom) (symmetricAlgebraPullbackToPullback_degreeOne g D))
          simp only [ObjectProperty.FullSubcategory.comp_hom, Scheme.Modules.Hom.comp_app,
            ConcreteCategory.comp_apply] at hdeg0
          have e1app : ∀ {S : Scheme.{u}} (E : QuasicoherentSheaf S) (W : S.Opens)
              (x : Γ(E.obj, W)),
              Scheme.Modules.Hom.app ((gradedSymmetricAlgebraDegreeOneIso S).inv.app E).hom W x =
                Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso E).inv W x := by
            intro S E W x
            simp only [gradedSymmetricAlgebraDegreeOneIso_inv_app_hom,
              gradedSymmetricAlgebraXOneIso_inv, Scheme.Modules.Hom.comp_app,
              ConcreteCategory.comp_apply]
            congr 1
          have hR : Scheme.Modules.Hom.app (((ObjectProperty.ι _).map
                (symmetricAlgebraPullbackToPullback g D)).hom.hom 1) V.toOpens
                (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso Fp).inv V.toOpens (m s)) =
              Scheme.Modules.Hom.app (pullbackDegreeOneSymmetricAlgebra g D).hom V.toOpens (m s) := by
            have e2app : ∀ (W : T'.Opens)
                (x : Γ(((gradedSymmetricAlgebra T').obj Fp).obj.X 1, W)),
                Scheme.Modules.Hom.app (((ObjectProperty.ι _).map
                      (symmetricAlgebraPullbackToPullback g D)).hom.hom 1) W x =
                  Scheme.Modules.Hom.app (GradedQuasicoherentAlgebra.degreeOne.map
                    (symmetricAlgebraPullbackToPullback g D)).hom W x :=
              fun W x => rfl
            rw [e2app, ← e1app Fp V.toOpens (m s)]
            exact hdeg0
          rw [GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
            GradedQuasicoherentAlgebra.pullbackGradedSections_apply]
          rw [DirectSum.of_eq_same]
          erw [DirectSum.of_eq_same]
          rw [hR]
          simp only [pullbackDegreeOneSymmetricAlgebra, ObjectProperty.FullSubcategory.comp_hom,
            Scheme.Modules.Hom.comp_app,
            ConcreteCategory.comp_apply, QuasicoherentSheaf.pullback_map_hom,
            GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom]
          erw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
            Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
          have hθapp : Scheme.Modules.Hom.app (eqToHom hα.symm) (V' : T'.Opens)
              (g.pullbackSectionsLE D.obj (U' : T.Opens) (V' : T'.Opens) hVU' s) =
            g.pullbackSectionsLE D.obj (U' : T.Opens) (V' : T'.Opens) hVU' s := rfl
          rw [hm s]
          have hnat := Scheme.Hom.pullbackSectionsLE_naturality g D.obj U.toOpens V.toOpens hVU
            ((gradedSymmetricAlgebraDegreeOneIso T).inv.app D).hom s
          rw [e1app D U.toOpens s] at hnat
          exact congrArg _ hnat.symm
        · rw [GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
            GradedQuasicoherentAlgebra.pullbackGradedSections_apply]
          rw [DirectSum.of_eq_of_ne 1 n _ hn]
          simp only [map_zero]
          exact (@DirectSum.of_eq_of_ne _ (fun i =>
            Γ(((ObjectProperty.ι _).obj ((GradedQuasicoherentAlgebra.pullback g).obj
              ((gradedSymmetricAlgebra T).obj D))).X i, V.toOpens)) _ _ 1 n
            (Scheme.Modules.Hom.app (((ObjectProperty.ι _).map
                (symmetricAlgebraPullbackToPullback g D)).hom.hom 1) V.toOpens
              (Scheme.Modules.Hom.app (gradedSymmetricAlgebraXOneIso Fp).inv V.toOpens
                (m s))) hn).symm
    | mul x y hx hy =>
        refine Eq.trans (congrArg _ (map_mul _ _ _)) ?_
        refine Eq.trans (map_mul _ _ _) ?_
        refine Eq.trans (congrArg₂ (· * ·) hx hy) ?_
        refine Eq.trans (map_mul _ _ _).symm ?_
        refine Eq.trans (congrArg _ (map_mul _ _ _)).symm ?_
        exact (congrArg _ (congrArg _ (map_mul _ _ _))).symm
    | add x y hx hy =>
        refine Eq.trans (congrArg _ (map_add _ _ _)) ?_
        refine Eq.trans (map_add _ _ _) ?_
        refine Eq.trans (congrArg₂ (· + ·) hx hy) ?_
        refine Eq.trans (map_add _ _ _).symm ?_
        refine Eq.trans (congrArg _ (map_add _ _ _)).symm ?_
        exact (congrArg _ (congrArg _ (map_add _ _ _))).symm
  have h1 : projectiveBundle.pullbackHom g D = (projectiveBundleIsoRelativeProj Fp).inv ≫
      @Scheme.Modules.projectiveBundleMap.{u} T T' g D.obj Fp.obj D.property Fp.property
        (eqToHom hα.symm) hθepi ≫
      (projectiveBundleIsoRelativeProj D).hom := by
    haveI : Epi (projectiveBundle.relativeProjPullbackIso g D).inv :=
      @IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv (projectiveBundle.relativeProjPullbackIso g D))
    refine (cancel_epi (projectiveBundle.relativeProjPullbackIso g D).inv).mp ?_
    rw [projectiveBundle.relativeProjPullbackIso_inv_pullbackHom]
    exact hB2
  exact (congrArg ((projectiveBundleIsoRelativeProj Fp).hom ≫ ·) h1).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (projectiveBundleIsoRelativeProj Fp).hom_inv_id).trans
        (Category.id_comp _)))

end HodgeAtoms.Stack

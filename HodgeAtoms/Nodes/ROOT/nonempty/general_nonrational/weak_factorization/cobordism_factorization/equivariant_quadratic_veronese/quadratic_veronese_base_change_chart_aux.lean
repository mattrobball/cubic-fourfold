module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.symmetricAlgebraSectionsGradedHomInv
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.GradedPullback
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Pullback

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The pullback symmetric-power comparison on the pullback of a sheafified symmetric tensor
of sections over an open is the sheafified image of that tensor under pullback of sections. -/
theorem quadraticVeroneseBaseChangeChart_unit
    {Y X : Scheme} (g : Y ⟶ X) (d : ℕ) (N : X.Modules) (U : X.Opens)
    (x : (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (Opposite.op U)).symmetricPower d) :
    ((Scheme.Modules.pullbackSymmetricPowerComparison g d).app N).val.app (Opposite.op (g ⁻¹ᵁ U))
        (g.pullbackSections ((SheafOfModules.symmetricPower X.sheaf d).obj N) U
          (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
            (SheafOfModules.symmetricPowerUnit d N) (Opposite.op U) x)) =
      PresheafOfModules.Hom.app' (R := Y.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d ((Scheme.Modules.pullback g).obj N)) (Opposite.op (g ⁻¹ᵁ U))
        (TauCeti.SymmetricAlgebra.homogeneousSubmoduleMapₛₗ
          ((ModuleCat.semilinearMapAddEquiv
            ((TauCeti.SheafOfModules.commRingCatHom g.toRingCatSheafHom).app (Opposite.op U)).hom
            (PresheafOfModulesOfCommRing.obj (R := X.sheaf.obj) N.val (Opposite.op U))
            (PresheafOfModulesOfCommRing.obj (R := Y.sheaf.obj) ((Scheme.Modules.pullback g).obj N).val
              (Opposite.op (g ⁻¹ᵁ U)))).symm
            (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (Opposite.op U))) d x) := by
  rw [Scheme.Modules.pullbackSymmetricPowerComparison_eq]
  exact (congrArg (fun t ↦ ((SheafOfModules.pullbackSymmetricPowerComparison
      (Scheme.Modules.pullbackPushforwardAdjunction g) d).app N).val.app (Opposite.op (g ⁻¹ᵁ U)) t)
    ((Scheme.Hom.pullbackSections_apply g ((SheafOfModules.symmetricPower X.sheaf d).obj N) U
      (PresheafOfModules.Hom.app' (R := X.sheaf.obj)
        (SheafOfModules.symmetricPowerUnit d N) (Opposite.op U) x)).trans
      (congrArg (fun t ↦ Scheme.Modules.Hom.app ((Scheme.Modules.pullbackPushforwardAdjunction
          g).unit.app ((SheafOfModules.symmetricPower X.sheaf d).obj N)) U t)
        (SheafOfModules.symmetricPowerUnit_app (R := X.sheaf) d N (Opposite.op U) x)))).trans
    ((SheafOfModules.pullbackSymmetricPowerComparison_app_val_app_unit
      (Scheme.Modules.pullbackPushforwardAdjunction g) d N (Opposite.op U) x).trans
      (SheafOfModules.symmetricPowerUnit_app (R := Y.sheaf) d
        ((Scheme.Modules.pullback g).obj N) (Opposite.op (g ⁻¹ᵁ U)) _).symm)

/-- Degree-one component of `symmetricAlgebraPullbackToPullback`, variant d. -/
private theorem aux_key_d {X Y : Scheme} (f : Y ⟶ X) (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback f).obj F)).inv ≫
        (symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1 ≫
        eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1) =
      eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
        (Scheme.Modules.pullback f).map (gradedSymmetricAlgebraXOneIso F).inv := by
  have hdeg0 := symmetricAlgebraPullbackToPullback_degreeOne f F
  have hdeg := congrArg (fun φ : ((QuasicoherentSheaf.pullback f).obj F) ⟶
      GradedQuasicoherentAlgebra.degreeOne.obj
        ((GradedQuasicoherentAlgebra.pullback f).obj
          ((gradedSymmetricAlgebra X).obj F)) => φ.hom) hdeg0
  simp only [ObjectProperty.FullSubcategory.comp_hom, GradedQuasicoherentAlgebra.degree_map_hom,
    gradedSymmetricAlgebraDegreeOneIso_inv_app_hom, pullbackDegreeOneSymmetricAlgebra,
    QuasicoherentSheaf.pullback_map_hom, GradedQuasicoherentAlgebra.pullbackDegreeIso_inv_app_hom,
    CategoryTheory.Category.assoc] at hdeg
  have h2 := congrArg (· ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
      ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1) ≫
    eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
      ((gradedSymmetricAlgebra X).obj F) 1)) hdeg
  have keyL {P Q1 Q2 Q3 R1 R2 R3 : Y.Modules} (a : P ⟶ Q1) (e₁ : Q1 = Q3) (e₂ : Q1 = Q2)
      (e₃ : Q2 = Q3) (m : Q3 ⟶ R1) (e₄ : R1 = R2) (e₅ : R2 = R1) (e₆ : R1 = R3) :
      a ≫ eqToHom e₁ ≫ m ≫ eqToHom e₆ =
        (a ≫ eqToHom e₂ ≫ eqToHom e₃ ≫ m ≫ eqToHom e₄) ≫ (eqToHom e₅ ≫ eqToHom e₆) := by
    subst_vars
    simp only [eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  have keyR {P Q1 Q2 Q2' Q2'' Q2''' R1 R3 : Y.Modules} (a : P ⟶ Q1) (b : Q1 ⟶ Q2)
      (e₁ : Q2 = R3) (e₂ : Q2 = Q2') (e₃ : Q2' = Q2'') (e₄ : Q2'' = Q2''') (e₅ : Q2''' = R1)
      (e₆ : R1 = R3) :
      a ≫ b ≫ eqToHom e₁ =
        ((a ≫ (b ≫ eqToHom e₂) ≫ eqToHom e₃) ≫ eqToHom e₄) ≫ (eqToHom e₅ ≫ eqToHom e₆) := by
    subst_vars
    simp only [eqToHom_refl, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  have hL : (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback f).obj F)).inv ≫
        (symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1 ≫
        eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1) =
      ((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app
          ((QuasicoherentSheaf.pullback f).obj F).obj ≫
        eqToHom (degree_obj_gradedSymmetricAlgebra_obj
          ((QuasicoherentSheaf.pullback f).obj F) 1).symm ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)) 1) ≫
        (symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1 ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1).symm) ≫
      (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1) ≫
        eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1)) := by
    rw [gradedSymmetricAlgebraXOneIso_inv]
    erw [CategoryTheory.Category.assoc]
    exact keyL _ _ _ _ _ _ _ _
  rw [hL, gradedSymmetricAlgebraXOneIso_inv]
  erw [Functor.map_comp, eqToHom_map]
  have h2' : (((SheafOfModules.symmetricPowerOneIso Y.sheaf).inv.app
          ((QuasicoherentSheaf.pullback f).obj F).obj ≫
        eqToHom (degree_obj_gradedSymmetricAlgebra_obj
          ((QuasicoherentSheaf.pullback f).obj F) 1).symm ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)) 1) ≫
        (symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1 ≫
        eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1).symm) ≫
      (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
          ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1) ≫
        eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1))) =
      ((eqToHom (QuasicoherentSheaf.pullback_obj_obj f F) ≫
          (((Scheme.Modules.pullback f).map
            ((SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F.obj)) ≫
            eqToHom (congrArg (Scheme.Modules.pullback f).obj
              (degree_obj_gradedSymmetricAlgebra_obj F 1).symm)) ≫
            eqToHom ((QuasicoherentSheaf.pullback_obj_obj f
              (GradedQuasicoherentAlgebra.degreeOne.obj
                ((gradedSymmetricAlgebra X).obj F))).symm) ≫
          eqToHom (((QuasicoherentSheaf.pullback_obj_obj f _).trans
            (congrArg _ (GradedQuasicoherentAlgebra.degree_obj_obj
              ((gradedSymmetricAlgebra X).obj F) 1))).trans
            ((GradedQuasicoherentAlgebra.degree_obj_obj _ 1).trans
              (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj F) 1)).symm)) ≫
        (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj
            ((GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F)) 1) ≫
          eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj F) 1))) := by
    rw [h2]
    erw [Functor.map_comp, eqToHom_map]
    rfl
  exact h2'.trans (keyR _ _ _ _ _ _ _ _).symm

/-- Degree-one component of the pullback graded symmetric algebra isomorphism on sections,
composed with the map induced by an isomorphism of the pulled-back module. -/
theorem quadraticVeroneseBaseChangeChart_pullback_degreeOne {X Y : Scheme} (f : Y ⟶ X)
    (F : QuasicoherentSheaf X) (Ff : QuasicoherentSheaf Y)
    (e : (Scheme.Modules.pullback f).obj F.obj ≅ Ff.obj)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (s : Γ(F.obj, (U : X.Opens))) :
    ((((ObjectProperty.ι _).mapIso (pullbackGradedSymmetricAlgebraIso f F ≪≫
        (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _
          (eqToIso (QuasicoherentSheaf.pullback_obj_obj f F) ≪≫ e)))).hom.hom.hom 1).app
        (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj F) 1).symm).app (V : Y.Opens)
          (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
            (U : X.Opens) (V : Y.Opens) hVU
            ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)))) =
      (gradedSymmetricAlgebraXOneIso Ff).inv.app (V : Y.Opens)
        (e.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) := by
  set t : (GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj F) ≅
      (gradedSymmetricAlgebra Y).obj Ff :=
    pullbackGradedSymmetricAlgebraIso f F ≪≫
      (gradedSymmetricAlgebra Y).mapIso (ObjectProperty.isoMk _
        (eqToIso (QuasicoherentSheaf.pullback_obj_obj f F) ≪≫ e)) with ht
  set φe : ((QuasicoherentSheaf.pullback f).obj F) ≅ Ff :=
    ObjectProperty.isoMk _ (eqToIso (QuasicoherentSheaf.pullback_obj_obj f F) ≪≫ e) with hφe
  have hlift : Scheme.Modules.Hom.app
        ((symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1) (V : Y.Opens)
        ((gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback f).obj F)).inv.app
          (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
            (V : Y.Opens)
            (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s))) =
      Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
        (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
          (U : X.Opens) (V : Y.Opens) hVU
          ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)) := by
    have h3 := congrArg (fun φ => Scheme.Modules.Hom.app φ (V : Y.Opens)
      (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
        (V : Y.Opens)
        (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s))) (aux_key_d f F)
    have h5 := congrArg (Scheme.Modules.Hom.app
      (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
        ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)) h3
    have hc2 : Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F))
          (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
            (V : Y.Opens)
            (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) =
        f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s :=
      Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _
    have hc1 : ∀ z : Γ(((GradedQuasicoherentAlgebra.pullback f).obj
          ((gradedSymmetricAlgebra X).obj F)).obj.X 1, (V : Y.Opens)),
        Scheme.Modules.Hom.app
            (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
              ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
            (Scheme.Modules.Hom.app
              (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj F) 1)) (V : Y.Opens) z) = z :=
      fun z => Scheme.Modules.eqToHom_app_eqToHom_symm_app _ _ _
    refine (hc1 _).symm.trans ?_
    refine h5.trans ?_
    change Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullback f).map
            (gradedSymmetricAlgebraXOneIso F).inv) (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F))
            (V : Y.Opens)
            (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
              (V : Y.Opens)
              (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)))) = _
    rw [hc2]
    exact congrArg _ (Scheme.Hom.pullbackSectionsLE_naturality _ _ _ _ _ _ _)
  have hinv : (((ObjectProperty.ι _).mapIso t).inv.hom.hom 1).app (V : Y.Opens)
        ((gradedSymmetricAlgebraXOneIso Ff).inv.app (V : Y.Opens)
          (e.hom.app (V : Y.Opens)
            (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s))) =
      Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
        (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
          (U : X.Opens) (V : Y.Opens) hVU
          ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)) := by
    have hcomp : (((ObjectProperty.ι _).mapIso t).inv.hom.hom 1) =
        ((gradedSymmetricAlgebra Y).map φe.inv).hom.hom.hom 1 ≫
          (symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1 := by
      simp only [ht, hφe, Functor.mapIso_inv, Iso.trans_inv, Functor.map_comp,
        pullbackGradedSymmetricAlgebraIso_inv, ObjectProperty.FullSubcategory.comp_hom] <;> rfl
    rw [hcomp]
    have hφhom : φe.inv.hom = e.inv ≫
        eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm := by
      have key : ∀ {G : QuasicoherentSheaf Y} {B : Y.Modules} (h : G.obj = B) (e0 : B ≅ Ff.obj),
          (ObjectProperty.isoMk _ (eqToIso h ≪≫ e0)).inv.hom = e0.inv ≫ eqToHom h.symm := by
        intro G B h e0
        cases h
        simp only [ObjectProperty.isoMk_inv, ObjectProperty.homMk_hom]
        erw [eqToIso_refl, Iso.refl_trans, eqToHom_refl, CategoryTheory.Category.comp_id]
      exact key _ e
    have hnat := congrArg (fun ψ : Ff.obj ⟶
        ((gradedSymmetricAlgebra Y).obj ((QuasicoherentSheaf.pullback f).obj F)).obj.X 1 =>
      Scheme.Modules.Hom.app ψ (V : Y.Opens)
        (e.hom.app (V : Y.Opens)
          (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)))
      (gradedSymmetricAlgebraXOneIso_inv_naturality φe.inv)
    have hφapp : Scheme.Modules.Hom.app φe.inv.hom (V : Y.Opens)
          (e.hom.app (V : Y.Opens)
            (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) =
        Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
          (V : Y.Opens)
          (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s) := by
      have h1 : e.inv.app (V : Y.Opens)
            (e.hom.app (V : Y.Opens)
              (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) =
          f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s := by
        have h2 := congrArg (fun ψ : (Scheme.Modules.pullback f).obj F.obj ⟶
            (Scheme.Modules.pullback f).obj F.obj => ψ.app (V : Y.Opens)
          (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) e.hom_inv_id
        exact h2
      rw [hφhom]
      simp only [Scheme.Modules.Hom.comp_app]
      exact congrArg _ h1
    have hstep : (((gradedSymmetricAlgebra Y).map φe.inv).hom.hom.hom 1).app (V : Y.Opens)
          ((gradedSymmetricAlgebraXOneIso Ff).inv.app (V : Y.Opens)
            (e.hom.app (V : Y.Opens)
              (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s))) =
        (gradedSymmetricAlgebraXOneIso ((QuasicoherentSheaf.pullback f).obj F)).inv.app
          (V : Y.Opens)
          (Scheme.Modules.Hom.app (eqToHom (QuasicoherentSheaf.pullback_obj_obj f F).symm)
            (V : Y.Opens)
            (f.pullbackSectionsLE F.obj (U : X.Opens) (V : Y.Opens) hVU s)) := by
      rw [← hφapp]
      exact hnat
    exact (congrArg (Scheme.Modules.Hom.app
      ((symmetricAlgebraPullbackToPullback f F).hom.hom.hom 1) (V : Y.Opens)) hstep).trans hlift
  have hcomp1 : (((ObjectProperty.ι _).mapIso t).hom.hom.hom 1) ≫
      (((ObjectProperty.ι _).mapIso t).inv.hom.hom 1) =
      𝟙 (((ObjectProperty.ι _).obj
        ((GradedQuasicoherentAlgebra.pullback f).obj
          ((gradedSymmetricAlgebra X).obj F))).toMon.X 1) :=
    congrArg (fun φ => φ.hom.hom 1) (((ObjectProperty.ι _).mapIso t).hom_inv_id)
  have hcomp2 : (((ObjectProperty.ι _).mapIso t).inv.hom.hom 1).app (V : Y.Opens)
        ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
          (Scheme.Modules.Hom.app
            (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
              ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
            (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
              (U : X.Opens) (V : Y.Opens) hVU
              ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)))) =
      Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
        (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
          (U : X.Opens) (V : Y.Opens) hVU
          ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)) := by
    have h3 := congrArg (fun φ => φ.app (V : Y.Opens)
      (Scheme.Modules.Hom.app
        (eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
          ((gradedSymmetricAlgebra X).obj F) 1).symm) (V : Y.Opens)
        (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj F).obj.X 1)
          (U : X.Opens) (V : Y.Opens) hVU
          ((gradedSymmetricAlgebraXOneIso F).inv.app (U : X.Opens) s)))) hcomp1
    exact h3
  have hbij : Function.Bijective
      ((((ObjectProperty.ι _).mapIso t).inv.hom.hom 1).app (V : Y.Opens)) :=
    ConcreteCategory.bijective_of_isIso _
  exact hbij.1 (hcomp2.trans hinv.symm)

/-- The graded pullback map for a symmetric algebra, conjugated by the affine sections
equivalences, is the Hironaka graded map of its degree-one part. -/
theorem quadraticVeroneseBaseChangeChart_general {X Y : Scheme} (f : Y ⟶ X)
    (E : QuasicoherentSheaf X) (Ef : QuasicoherentSheaf Y)
    (t : (GradedQuasicoherentAlgebra.pullback f).obj ((gradedSymmetricAlgebra X).obj E) ≅
      (gradedSymmetricAlgebra Y).obj Ef)
    (U : X.affineOpens) (V : Y.affineOpens) (hVU : (V : Y.Opens) ≤ f ⁻¹ᵁ (U : X.Opens))
    (m0 : ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj) →ₛₗ[
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)]
      ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj))
    (hm0 : ∀ s, m0 s = (gradedSymmetricAlgebraXOneIso Ef).hom.app (V : Y.Opens)
      ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
          (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
            (U : X.Opens) (V : Y.Opens) hVU
            ((gradedSymmetricAlgebraXOneIso E).inv.app (U : X.Opens) s))))) :
    (Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2).comp
        ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
          (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj E) hVU)) =
      (SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0).comp
        (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2) := by
  have hι : ∀ {T : Scheme} (G : QuasicoherentSheaf T) (W : T.affineOpens)
      (s : Γ(G.obj, (W : T.Opens))),
      gradedSymmetricAlgebraSectionsEquiv G W.2
          (SymmetricAlgebra.ι Γ(T, (W : T.Opens))
            ((Scheme.Modules.sectionsFunctor (W : T.Opens)).obj G.obj) s) =
        DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso G).inv.app (W : T.Opens) s) := by
    intro T G W s
    rw [← Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one G W s]
    exact (gradedSymmetricAlgebraSectionsEquiv G W.2).apply_symm_apply _
  have hP1 : ∀ y : Γ(((gradedSymmetricAlgebra X).obj E).obj.X 1, (U : X.Opens)),
      ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
          (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj E) hVU)) (DirectSum.of _ 1 y) =
        DirectSum.of _ 1
          ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
                (U : X.Opens) (V : Y.Opens) hVU y))) := by
    intro y
    simp only [GradedRingHom.comp_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
      GradedQuasicoherentAlgebra.pullbackGradedSections_of,
      CommMon.gradedSectionsGradedHom_apply]
    exact CommMon.gradedSectionsMap_of _ _ _ _
  have hm0fact : ∀ s : Γ(E.obj, (U : X.Opens)),
      ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
        ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
            ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
          (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
            (U : X.Opens) (V : Y.Opens) hVU
            ((gradedSymmetricAlgebraXOneIso E).inv.app (U : X.Opens) s)))) =
        (gradedSymmetricAlgebraXOneIso Ef).inv.app (V : Y.Opens) (m0 s) := by
    intro s
    have h2 : (gradedSymmetricAlgebraXOneIso Ef).inv.app (V : Y.Opens)
          ((gradedSymmetricAlgebraXOneIso Ef).hom.app (V : Y.Opens)
            ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
              ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                  ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
                (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
                  (U : X.Opens) (V : Y.Opens) hVU
                  ((gradedSymmetricAlgebraXOneIso E).inv.app (U : X.Opens) s))))) =
        ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
          ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
              ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
            (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
              (U : X.Opens) (V : Y.Opens) hVU
              ((gradedSymmetricAlgebraXOneIso E).inv.app (U : X.Opens) s)))) := by
      have h3 := congrArg (fun ψ : ((gradedSymmetricAlgebra Y).obj Ef).obj.X 1 ⟶
            ((gradedSymmetricAlgebra Y).obj Ef).obj.X 1 =>
        ψ.app (V : Y.Opens)
          ((((ObjectProperty.ι _).mapIso t).hom.hom.hom 1).app (V : Y.Opens)
            ((eqToHom (GradedQuasicoherentAlgebra.pullback_obj_obj_X f
                ((gradedSymmetricAlgebra X).obj E) 1).symm).app (V : Y.Opens)
              (f.pullbackSectionsLE (((gradedSymmetricAlgebra X).obj E).obj.X 1)
                (U : X.Opens) (V : Y.Opens) hVU
                ((gradedSymmetricAlgebraXOneIso E).inv.app (U : X.Opens) s)))))
        (gradedSymmetricAlgebraXOneIso Ef).hom_inv_id
      exact h3
    rw [← h2, hm0 s]
  have hhir : ∀ x, (SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0) x =
      SymmetricAlgebra.mapₛₗ m0 x := by
    have hmap : (SymmetricAlgebra.hironakaGradedMap
          ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0).toRingHom =
        SymmetricAlgebra.mapₛₗ m0 := by
      let _ := SymmetricAlgebra.algebraOfRingHom
        (N := ((Scheme.Modules.sectionsFunctor (V : Y.Opens)).obj Ef.obj))
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom)
      refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r => ?_) fun m => ?_
      · exact ((SymmetricAlgebra.lift (SymmetricAlgebra.ιₛₗ
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0)).commutes r).trans
          (SymmetricAlgebra.mapₛₗ_algebraMap _ r).symm
      · exact (SymmetricAlgebra.lift_ι_apply _ m).trans
          (SymmetricAlgebra.mapₛₗ_ι _ m).symm
    intro x
    exact DFunLike.congr_fun hmap x
  have hring : ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
          (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj E) hVU)).toRingHom.comp
        (gradedSymmetricAlgebraSectionsEquiv E U.2).toRingHom =
      (gradedSymmetricAlgebraSectionsEquiv Ef V.2).toRingHom.comp
        (SymmetricAlgebra.hironakaGradedMap
          ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0).toRingHom := by
    refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun r => ?_) fun m => ?_
    · show ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
            (V : Y.Opens)).comp
            (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
              ((gradedSymmetricAlgebra X).obj E) hVU))
          (gradedSymmetricAlgebraSectionsEquiv E U.2
            (algebraMap Γ(X, (U : X.Opens))
              (SymmetricAlgebra Γ(X, (U : X.Opens))
                ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj)) r)) =
        gradedSymmetricAlgebraSectionsEquiv Ef V.2
          ((SymmetricAlgebra.hironakaGradedMap
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0)
            (algebraMap Γ(X, (U : X.Opens))
              (SymmetricAlgebra Γ(X, (U : X.Opens))
                ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj)) r))
      rw [AlgEquiv.commutes, hhir, SymmetricAlgebra.mapₛₗ_algebraMap, AlgEquiv.commutes,
        GradedRingHom.comp_apply,
        GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom_apply,
        GradedQuasicoherentAlgebra.pullbackGradedSections_algebraMap,
        CommMon.gradedSectionsGradedHom_apply]
      exact (CommMon.gradedSectionsMap _ _).commutes _
    · show ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
            (V : Y.Opens)).comp
            (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
              ((gradedSymmetricAlgebra X).obj E) hVU))
          (gradedSymmetricAlgebraSectionsEquiv E U.2
            (SymmetricAlgebra.ι Γ(X, (U : X.Opens))
              ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj) m)) =
        gradedSymmetricAlgebraSectionsEquiv Ef V.2
          ((SymmetricAlgebra.hironakaGradedMap
            ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0)
            (SymmetricAlgebra.ι Γ(X, (U : X.Opens))
              ((Scheme.Modules.sectionsFunctor (U : X.Opens)).obj E.obj) m))
      rw [hι E U m, hP1, hhir, SymmetricAlgebra.mapₛₗ_ι]
      erw [hm0fact]
      exact (hι Ef V (m0 m)).symm
  apply GradedRingHom.ext
  intro b
  have e1 : ((Stack.symmetricAlgebraSectionsGradedHomInv Ef (V : Y.Opens) V.2).comp
        ((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
          (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj E) hVU))) b =
      (gradedSymmetricAlgebraSectionsEquiv Ef V.2).symm
        (((CommMon.gradedSectionsGradedHom ((ObjectProperty.ι _).mapIso t).hom
          (V : Y.Opens)).comp
          (GradedQuasicoherentAlgebra.pullbackGradedSectionsGradedHom f
            ((gradedSymmetricAlgebra X).obj E) hVU)) b) := rfl
  have e2 : ((SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0).comp
        (Stack.symmetricAlgebraSectionsGradedHomInv E (U : X.Opens) U.2)) b =
      (SymmetricAlgebra.hironakaGradedMap
        ((Y.presheaf.map (homOfLE hVU).op).hom.comp (f.app (U : X.Opens)).hom) m0)
        ((gradedSymmetricAlgebraSectionsEquiv E U.2).symm b) := rfl
  rw [e1, e2]
  apply EquivLike.injective (gradedSymmetricAlgebraSectionsEquiv Ef V.2)
  rw [(gradedSymmetricAlgebraSectionsEquiv Ef V.2).apply_symm_apply]
  nth_rewrite 1 [← (gradedSymmetricAlgebraSectionsEquiv E U.2).apply_symm_apply b]
  exact DFunLike.congr_fun hring _

end HodgeAtoms

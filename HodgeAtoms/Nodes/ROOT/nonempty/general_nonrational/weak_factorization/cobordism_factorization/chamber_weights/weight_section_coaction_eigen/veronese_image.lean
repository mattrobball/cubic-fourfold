module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Sections
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Veronese
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.equivariant_quadratic_veronese.quadratic_veronese_algebra_hom.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.graded_symmetric_algebra_sections_equiv_symm_of_one
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.SymmetricAlgebra.Adjunction
import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

public section

open AlgebraicGeometry CategoryTheory Opposite
open AlgebraicGeometry.Scheme.Modules MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

/-- The sections equivalence of the Veronese image of a symmetric-algebra element is
its image under the quadratic Veronese on sections: the affine sections identification
intertwines the symmetric-algebra lift of the degree-two inclusion with the sheaf-level
quadratic Veronese followed by the Veronese on graded sections. -/
theorem gradedSectionsEquiv_veronese_lift {Y : Scheme} (E : Y.Modules) [E.IsQuasicoherent]
    (W : Y.AffineZariskiSite) :
    letI : Module Γ(Y, W.toOpens)
        Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens) :=
      AlgebraicGeometry.Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
    ∀ x : SymmetricAlgebra Γ(Y, W.toOpens)
      Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens),
    (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
        (SymmetricAlgebra.lift
          (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
            Γ(E, W.toOpens) 2).subtype).comp
            (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) x)
      = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          (CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) x)) := by
  letI : Module Γ(Y, W.toOpens)
      Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens) :=
    AlgebraicGeometry.Scheme.Modules.instModuleCarrierObjOppositeOpensCarrierCarrierCommRingCatPresheafOpOpensCarrierAbPresheaf
  intro x
  obtain ⟨h, hhom, -⟩ := quadraticVeroneseAlgebraHom_eq_lift_eqToHom
    (⟨E, inferInstance⟩ : QuasicoherentSheaf Y)
  have happ : ∀ {Z : Scheme} {M N K : Z.Modules} {U : Z.Opens} (φ : M ⟶ N) (ψ : N ⟶ K)
      (y : Γ(M, U)), Scheme.Modules.Hom.app (φ ≫ ψ) U y =
        Scheme.Modules.Hom.app ψ U (Scheme.Modules.Hom.app φ U y) := by
    intro Z M N K U φ ψ y
    simp only [Scheme.Modules.Hom.app_apply]
    rfl
  have hgraded : ∀ b : Γ(Y, W.toOpens),
      CommMon.gradedSectionsGradedHom
          (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens
          (algebraMap Γ(Y, W.toOpens)
            (DirectSum ℕ fun n => Γ(((gradedSymmetricAlgebra Y).obj ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).obj.X n, W.toOpens)) b)
        = algebraMap Γ(Y, W.toOpens)
            (DirectSum ℕ fun n => Γ((veroneseGradedAlgebra
              ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2).obj.X n,
              W.toOpens)) b := by
    intro b
    refine Eq.trans
      (DFunLike.congr_fun (CommMon.gradedSectionsGradedHom_toRingHom _ W.toOpens) _) ?_
    exact AlgHom.commutes _ b
  induction x using SymmetricAlgebra.induction with
  | algebraMap b =>
    calc (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom)
            (algebraMap Γ(Y, W.toOpens) _ b))
        = algebraMap Γ(Y, W.toOpens) _ b :=
        (congrArg _ (AlgHom.commutes _ b)).trans (AlgEquiv.commutes _ b)
      _ = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
            2 W.toOpens
            ((CommMon.gradedSectionsGradedHom
              (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
              ((gradedSymmetricAlgebraSectionsEquiv ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ W.property)
                (algebraMap Γ(Y, W.toOpens) _ b))) :=
        (((congrArg (fun z => (((gradedSymmetricAlgebra Y).obj
              ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom 2 W.toOpens
            ((CommMon.gradedSectionsGradedHom
              (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens) z))
            (AlgEquiv.commutes _ b)).trans
          (congrArg _ (hgraded b))).trans (AlgHom.commutes _ b)).symm
  | «ι» n =>
    have hD2 : (gradedSymmetricAlgebraSectionsEquiv
          ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ W.property)
        (SymmetricAlgebra.ι Γ(Y, W.toOpens)
          Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens) n)
      = DirectSum.of _ 1
          ((gradedSymmetricAlgebraXOneIso
            ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv.app
            W.toOpens n) := by
      have h1 := HodgeAtoms.Stack.gradedSymmetricAlgebraSectionsEquiv_symm_of_one
        (⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ :
          QuasicoherentSheaf Y) ⟨W.toOpens, W.property⟩ n
      calc (gradedSymmetricAlgebraSectionsEquiv
            ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ W.property)
            (SymmetricAlgebra.ι Γ(Y, W.toOpens)
              Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens) n)
          = (gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ W.property)
              ((gradedSymmetricAlgebraSectionsEquiv
                ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
                W.property).symm
                (DirectSum.of _ 1
                  ((gradedSymmetricAlgebraXOneIso
                    ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E,
                      inferInstance⟩).inv.app W.toOpens n))) :=
            congrArg _ h1.symm
        _ = DirectSum.of _ 1
              ((gradedSymmetricAlgebraXOneIso
                ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E,
                  inferInstance⟩).inv.app W.toOpens n) :=
            AlgEquiv.apply_symm_apply _ _
    have hcomp1 : ((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1).app
          W.toOpens
          ((gradedSymmetricAlgebraXOneIso
            ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv.app W.toOpens n)
        = Scheme.Modules.Hom.app ((eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1)) W.toOpens n := by
      have hinv : ((gradedSymmetricAlgebraDegreeOneIso Y).inv.app ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).hom =
          (gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj ((gradedSymmetricAlgebra Y).obj ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩) 1).symm := by
        refine (gradedSymmetricAlgebraDegreeOneIso_inv_app_hom _).trans ?_
        rw [gradedSymmetricAlgebraXOneIso_inv]
        refine Eq.trans ?_ (CategoryTheory.Category.assoc _ _ _).symm
        congr 1
        exact (eqToHom_trans _ _).symm
      have hmor : (gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫
            ((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1) =
          (eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1) := by
        have key := congrArg (·.hom)
          (gradedSymmetricAlgebraDegreeOneIso_inv_app_comp_degreeOne_map_lift ((ObjectProperty.homMk (eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj)) :
            ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩ ⟶ GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)))
        rw [← hhom] at key
        simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom]
          at key
        rw [hinv, GradedQuasicoherentAlgebra.degree_map_hom] at key
        have key2 : ((gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj ((gradedSymmetricAlgebra Y).obj ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩) 1).symm) ≫
              (eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj ((gradedSymmetricAlgebra Y).obj ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩) 1) ≫ ((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1).symm) =
            (gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫ (((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1).symm) := by
          refine (CategoryTheory.Category.assoc _ _ _).trans ?_
          refine congrArg ((gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫ ·) ?_
          refine Eq.trans (CategoryTheory.Category.assoc _ _ _).symm ?_
          refine Eq.trans (congrArg (· ≫ (((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1).symm)) ?_)
            (CategoryTheory.Category.id_comp _)
          exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
        have h3 : (((gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv ≫ ((quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom.hom.hom 1)) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1).symm) = (eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj) :=
          (CategoryTheory.Category.assoc _ _ _).trans (key2.symm.trans key)
        refine Eq.trans ?_ (congrArg (· ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1)) h3)
        exact (((CategoryTheory.Category.assoc _ _ _).trans
          (congrArg _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))).trans
          (CategoryTheory.Category.comp_id _)).symm
      have happkey := congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens n) hmor
      exact (happ _ _ n).symm.trans happkey
    have hLHS : (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
        (SymmetricAlgebra.lift
          (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
            Γ(E, W.toOpens) 2).subtype).comp
            (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom)
          (SymmetricAlgebra.ι Γ(Y, W.toOpens)
            Γ(((SheafOfModules.symmetricPower Y.sheaf 2).obj E), W.toOpens) n))
      = DirectSum.of _ 2
          (((Scheme.Modules.sectionsFunctor W.toOpens).map
            (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2).symm)) n) := by
      rw [← AlgEquiv.apply_symm_apply
        (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
        (DirectSum.of _ 2 (((Scheme.Modules.sectionsFunctor W.toOpens).map
          (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2).symm)) n))]
      congr 1
      refine Eq.trans ?_ (gradedSymmetricAlgebraSectionsEquiv_symm_of ⟨E, inferInstance⟩ W.property 2 _).symm
      have hcan : (((Scheme.Modules.sectionsFunctor W.toOpens).map
            (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2)))
          (((Scheme.Modules.sectionsFunctor W.toOpens).map
            (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2).symm)) n)) = n := by
        show Scheme.Modules.Hom.app
            (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2)) W.toOpens
            (Scheme.Modules.Hom.app
              (eqToHom (gradedSymmetricAlgebra_obj_obj_X ⟨E, inferInstance⟩ 2).symm)
              W.toOpens n) = n
        exact (happ _ _ n).symm.trans
          (congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens n)
            ((eqToHom_trans _ _).trans (eqToHom_refl _ _)))
      rw [hcan]
      exact SymmetricAlgebra.lift_ι_apply
        (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
          Γ(E, W.toOpens) 2).subtype).comp
          (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) n
    have hmid : CommMon.gradedSectionsGradedHom
          (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens
          (DirectSum.of _ 1
            ((gradedSymmetricAlgebraXOneIso
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv.app
              W.toOpens n))
        = DirectSum.of _ 1
            (Scheme.Modules.Hom.app ((eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj) ≫ eqToHom (GradedQuasicoherentAlgebra.degree_obj_obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2) 1)) W.toOpens n) := by
      have h1 : CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens
            (DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv.app W.toOpens n)) =
          CommMon.gradedSectionsMap
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens
            (DirectSum.of _ 1 ((gradedSymmetricAlgebraXOneIso ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩).inv.app W.toOpens n)) :=
        DFunLike.congr_fun (CommMon.gradedSectionsGradedHom_toRingHom _ W.toOpens) _
      rw [h1, CommMon.gradedSectionsMap_of, hcomp1]
    rw [hD2, hmid, hLHS]
    refine Eq.trans ?_ (CommMon.veroneseSectionsAlgHom_of _ _ _ _ _).symm
    show DirectSum.of _ 2 _ = DirectSum.of _ 2 _
    congr 1
    exact ((happ _ _ n).symm.trans
      (congrArg (fun φ => Scheme.Modules.Hom.app φ W.toOpens n)
        ((CategoryTheory.Category.assoc _ _ _).trans
          ((congrArg ((eqToHom h : ((SheafOfModules.symmetricPower Y.sheaf 2).obj E) ⟶ (GradedQuasicoherentAlgebra.degreeOne.obj (veroneseGradedAlgebra ((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩) 2)).obj) ≫ ·) (eqToHom_trans _ _)).trans
            (eqToHom_trans _ _))))).symm
  | mul u v ihu ihv =>
    calc (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) (u * v))
        = (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) u) * (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) v) :=
        (congrArg _ (map_mul _ _ _)).trans (map_mul _ _ _)
      _ = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) u)) * (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) v)) :=
        congrArg₂ (· * ·) ihu ihv
      _ = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) (u * v))) :=
        ((congrArg (fun z => (((gradedSymmetricAlgebra Y).obj
              ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom 2 W.toOpens
            ((CommMon.gradedSectionsGradedHom
              (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens) z))
          (map_mul _ _ _)).trans
          ((congrArg _ (map_mul _ _ _)).trans (map_mul _ _ _))).symm
  | add u v ihu ihv =>
    calc (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) (u + v))
        = (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) u) + (gradedSymmetricAlgebraSectionsEquiv ⟨E, inferInstance⟩ W.property)
          (SymmetricAlgebra.lift
            (((TauCeti.SymmetricAlgebra.homogeneousSubmodule Γ(Y, W.toOpens)
              Γ(E, W.toOpens) 2).subtype).comp
              (Scheme.Modules.symmetricPowerSectionsIso E W.property 2).inv.hom) v) :=
        (congrArg _ (map_add _ _ _)).trans (map_add _ _ _)
      _ = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) u)) + (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) v)) :=
        congrArg₂ (· + ·) ihu ihv
      _ = (((gradedSymmetricAlgebra Y).obj ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom
          2 W.toOpens
          ((CommMon.gradedSectionsGradedHom
            (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens)
            ((gradedSymmetricAlgebraSectionsEquiv
              ⟨(SheafOfModules.symmetricPower Y.sheaf 2).obj E, inferInstance⟩
              W.property) (u + v))) :=
        ((congrArg (fun z => (((gradedSymmetricAlgebra Y).obj
              ⟨E, inferInstance⟩).obj).veroneseSectionsAlgHom 2 W.toOpens
            ((CommMon.gradedSectionsGradedHom
              (quadraticVeroneseAlgebraHom ⟨E, inferInstance⟩).hom W.toOpens) z))
          (map_add _ _ _)).trans
          ((congrArg _ (map_add _ _ _)).trans (map_add _ _ _))).symm

end HodgeAtoms
